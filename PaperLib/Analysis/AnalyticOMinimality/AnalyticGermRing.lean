/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Analytic.Germ

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.RingTheory.Ideal.Quotient.Finite

/-!
# Local Noetherianity and Denef–van den Dries Germ Decomposition for Real-Analytic Germs

Develops the commutative-algebraic and local real-analytic germ machinery needed for
Denef–van den Dries quantifier elimination of restricted real-analytic functions:

1. Local ring and integral domain structure of `TauCeti.analyticGerms ℝ a`.
2. Real-analytic Noetherianity of `TauCeti.analyticGerms ℝ a` for `a : Fin n → ℝ` via induction
   on `n`, general-position linear coordinate change, real Weierstrass preparation/division,
   and `Ideal.fg_of_le_of_finite_quotient`.
3. Parametric Hadamard factorization in the `y`-variables (`Real.exists_parametricHadamard`)
   via `AnalyticAt.intervalIntegral_comp`, yielding unique `y`-Taylor coefficients and remainders
   in powers of the `y`-coordinate ideal.
4. The Denef–van den Dries germ decomposition (`Real.exists_denefDries_germ_decomp`) via
   Noetherianity of `𝒪_n` and Krull's intersection theorem in `𝒪_{n, m}`, plus common nonsingular
   direction selection (`Real.exists_common_nonsingular_equiv`) for finite analytic families.

## Main declarations

* `Real.analyticGerms_isLocalRing`, `Real.analyticGerms_isDomain`,
  `Real.analyticGerms_isNoetherianRing`.
* `Real.exists_parametricHadamard`.
* `Real.exists_denefDries_germ_decomp`.
* `Real.exists_common_nonsingular_equiv`.

## References

* J. Denef and L. van den Dries, *p-adic and real subanalytic sets*, Ann. of Math. (2) 128
  (1988), 79–138, §4.2.
-/

@[expose] public section

open Filter Metric Topology
open scoped BigOperators

namespace Real

/-! ### 1. Evaluation Homomorphism, Local Ring, and Integral Domain Structure -/

section LocalAndDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ofAnalyticAt_eq_zero_iff {a : E} {f : E → ℝ} {hf : AnalyticAt ℝ f a} :
    TauCeti.analyticGerms.ofAnalyticAt f hf = 0 ↔ f =ᶠ[𝓝 a] 0 := by
  rw [Subtype.ext_iff, TauCeti.analyticGerms.coe_ofAnalyticAt, Subring.coe_zero,
    ← Germ.coe_zero, Germ.coe_eq]

private lemma ofAnalyticAt_eq_one_iff {a : E} {f : E → ℝ} {hf : AnalyticAt ℝ f a} :
    TauCeti.analyticGerms.ofAnalyticAt f hf = 1 ↔ f =ᶠ[𝓝 a] 1 := by
  rw [Subtype.ext_iff, TauCeti.analyticGerms.coe_ofAnalyticAt, Subring.coe_one,
    ← Germ.coe_one, Germ.coe_eq]

private lemma analyticAt_finset_sum' {ι : Type*} (s : Finset ι) {a : E}
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) a) :
    AnalyticAt ℝ (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := a)
  | insert i t hi ih =>
    have hi' : AnalyticAt ℝ (f i) a := hf i (Finset.mem_insert_self i t)
    have ht' : AnalyticAt ℝ (fun x ↦ ∑ j ∈ t, f j x) a :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (hi'.add ht').congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert hi])

private lemma analyticAt_finset_prod' {ι : Type*} (s : Finset ι) {a : E}
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) a) :
    AnalyticAt ℝ (fun x ↦ ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const (𝕜 := ℝ) (v := (1 : ℝ)) (x := a)
  | insert i t hi ih =>
    have hi' : AnalyticAt ℝ (f i) a := hf i (Finset.mem_insert_self i t)
    have ht' : AnalyticAt ℝ (fun x ↦ ∏ j ∈ t, f j x) a :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (hi'.mul ht').congr (Eventually.of_forall fun x ↦ by simp [Finset.prod_insert hi])

private lemma finset_sum_ofAnalyticAt {ι : Type*} (s : Finset ι) {a : E}
    (f : ι → E → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) a) :
    (∑ i ∈ s, TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i)) =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ ∑ i ∈ s, f i x)
        (analyticAt_finset_sum' s f fun i _ ↦ hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (ofAnalyticAt_eq_zero_iff.mpr (Eventually.of_forall fun _ ↦ by simp)).symm
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, ih, ← TauCeti.analyticGerms.ofAnalyticAt_add]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun x ↦ by
      simp [Finset.sum_insert hi])

private lemma finset_prod_ofAnalyticAt {ι : Type*} (s : Finset ι) {a : E}
    (f : ι → E → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) a) :
    (∏ i ∈ s, TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i)) =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ ∏ i ∈ s, f i x)
        (analyticAt_finset_prod' s f fun i _ ↦ hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (ofAnalyticAt_eq_one_iff.mpr (Eventually.of_forall fun _ ↦ by simp)).symm
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, ih, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun x ↦ by
      simp [Finset.prod_insert hi])

/-- Evaluation at the base point `a` on the ring of real-analytic germs `TauCeti.analyticGerms ℝ a`.
-/
noncomputable def analyticGermsEval (a : E) : TauCeti.analyticGerms ℝ a →+* ℝ where
  toFun φ := (TauCeti.analyticGerms.exists_ofAnalyticAt φ).choose a
  map_one' := by
    have hspec := (TauCeti.analyticGerms.exists_ofAnalyticAt
      (1 : TauCeti.analyticGerms ℝ a)).choose_spec
    exact (ofAnalyticAt_eq_one_iff.mp hspec.choose_spec).self_of_nhds
  map_mul' φ ψ := by
    obtain ⟨f, hf, hφ⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    obtain ⟨g, hg, hψ⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    have hval : ∀ {h : E → ℝ} {hh : AnalyticAt ℝ h a} {η : TauCeti.analyticGerms ℝ a},
        TauCeti.analyticGerms.ofAnalyticAt h hh = η →
        (TauCeti.analyticGerms.exists_ofAnalyticAt η).choose a = h a := by
      intro h hh η hη
      have hs := (TauCeti.analyticGerms.exists_ofAnalyticAt η).choose_spec
      exact (TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp
        (hs.choose_spec.trans hη.symm)).self_of_nhds
    have hfg : TauCeti.analyticGerms.ofAnalyticAt (f * g) (hf.mul hg) = φ * ψ := by
      rw [TauCeti.analyticGerms.ofAnalyticAt_mul f g hf hg, hφ, hψ]
    rw [hval hfg, hval hφ, hval hψ, Pi.mul_apply]
  map_zero' := by
    have hspec := (TauCeti.analyticGerms.exists_ofAnalyticAt
      (0 : TauCeti.analyticGerms ℝ a)).choose_spec
    exact (ofAnalyticAt_eq_zero_iff.mp hspec.choose_spec).self_of_nhds
  map_add' φ ψ := by
    obtain ⟨f, hf, hφ⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    obtain ⟨g, hg, hψ⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    have hval : ∀ {h : E → ℝ} {hh : AnalyticAt ℝ h a} {η : TauCeti.analyticGerms ℝ a},
        TauCeti.analyticGerms.ofAnalyticAt h hh = η →
        (TauCeti.analyticGerms.exists_ofAnalyticAt η).choose a = h a := by
      intro h hh η hη
      have hs := (TauCeti.analyticGerms.exists_ofAnalyticAt η).choose_spec
      exact (TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp
        (hs.choose_spec.trans hη.symm)).self_of_nhds
    have hfg : TauCeti.analyticGerms.ofAnalyticAt (f + g) (hf.add hg) = φ + ψ := by
      rw [TauCeti.analyticGerms.ofAnalyticAt_add f g hf hg, hφ, hψ]
    rw [hval hfg, hval hφ, hval hψ, Pi.add_apply]

@[simp]
theorem analyticGermsEval_ofAnalyticAt {a : E} (f : E → ℝ) (hf : AnalyticAt ℝ f a) :
    analyticGermsEval a (TauCeti.analyticGerms.ofAnalyticAt f hf) = f a := by
  have hs := (TauCeti.analyticGerms.exists_ofAnalyticAt
    (TauCeti.analyticGerms.ofAnalyticAt f hf)).choose_spec
  exact (TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp hs.choose_spec).self_of_nhds

theorem isUnit_analyticGerms_iff {a : E} {φ : TauCeti.analyticGerms ℝ a} :
    IsUnit φ ↔ analyticGermsEval a φ ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg (analyticGermsEval a) u.val_inv
    simp only [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hne
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    rw [analyticGermsEval_ofAnalyticAt] at hne
    have hfinv : AnalyticAt ℝ f⁻¹ a := hf.inv hne
    refine isUnit_iff_exists_inv.mpr ⟨TauCeti.analyticGerms.ofAnalyticAt f⁻¹ hfinv, ?_⟩
    rw [← TauCeti.analyticGerms.ofAnalyticAt_mul, ofAnalyticAt_eq_one_iff]
    filter_upwards [hf.continuousAt.eventually_ne hne] with x hx
    exact mul_inv_cancel₀ hx

/-- `TauCeti.analyticGerms ℝ a` is a local ring whose maximal ideal consists of germs vanishing
at `a`. -/
theorem analyticGerms_isLocalRing (a : E) : IsLocalRing (TauCeti.analyticGerms ℝ a) := by
  have _ : Nontrivial (TauCeti.analyticGerms ℝ a) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrArg (analyticGermsEval a) h)⟩⟩
  refine IsLocalRing.of_nonunits_add fun {φ ψ} hφ hψ hsum ↦ ?_
  rw [mem_nonunits_iff, isUnit_analyticGerms_iff, not_not] at hφ hψ
  rw [isUnit_analyticGerms_iff, map_add, hφ, hψ, add_zero] at hsum
  exact hsum rfl

/-- `TauCeti.analyticGerms ℝ a` is an integral domain. -/
theorem analyticGerms_isDomain (a : E) : IsDomain (TauCeti.analyticGerms ℝ a) := by
  have _ : Nontrivial (TauCeti.analyticGerms ℝ a) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrArg (analyticGermsEval a) h)⟩⟩
  have _ : NoZeroDivisors (TauCeti.analyticGerms ℝ a) := ⟨fun {φ ψ} hmul ↦ by
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hf0, hg0⟩
    rw [← TauCeti.analyticGerms.ofAnalyticAt_mul, ofAnalyticAt_eq_zero_iff] at hmul
    obtain ⟨r₁, hr₁, hfr₁⟩ := hf.exists_ball_analyticOnNhd
    obtain ⟨r₂, hr₂, hgr₂⟩ := hg.exists_ball_analyticOnNhd
    obtain ⟨r₃, hr₃, hmul₃⟩ := Metric.eventually_nhds_iff_ball.mp hmul
    let r := min r₁ (min r₂ r₃)
    have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
    have hfB : AnalyticOnNhd ℝ f (ball a r) := hfr₁.mono (ball_subset_ball (min_le_left _ _))
    have hgB : AnalyticOnNhd ℝ g (ball a r) :=
      hgr₂.mono (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
    have hmulB : ∀ x ∈ ball a r, f x * g x = 0 := fun x hx ↦
      hmul₃ x (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)
    have hex : ∃ b ∈ ball a r, f b ≠ 0 := by
      by_contra! hall
      exact hf0 (ofAnalyticAt_eq_zero_iff.mpr (Filter.eventually_of_mem (ball_mem_nhds a hr) hall))
    obtain ⟨b, hb, hfb⟩ := hex
    have hg_ev : g =ᶠ[𝓝 b] 0 := by
      filter_upwards [(hfB b hb).continuousAt.eventually_ne hfb, isOpen_ball.mem_nhds hb] with
        x hfx hx
      exact (mul_eq_zero.mp (hmulB x hx)).resolve_left hfx
    have hg_zero : Set.EqOn g 0 (ball a r) :=
      hgB.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected hb hg_ev
    exact hg0 (ofAnalyticAt_eq_zero_iff.mpr
      (Filter.eventually_of_mem (ball_mem_nhds a hr) hg_zero))⟩
  exact NoZeroDivisors.to_isDomain _

end LocalAndDomain

/-! ### 2. Real-Analytic Noetherianity via Weierstrass Preparation and Division -/

section Noetherian

/-- Canonical continuous linear equivalence splitting `(Fin (n + 1) → ℝ)` into `(Fin n → ℝ) × ℝ`.
-/
noncomputable def finSuccEquivProd (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin n → ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (Fin.init x, x (Fin.last n))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      map_add' := fun x y ↦ by ext i <;> simp [Fin.init]
      map_smul' := fun c x ↦ by ext i <;> simp [Fin.init]
      left_inv := fun x ↦ Fin.snoc_init_self x
      right_inv := fun ⟨x, t⟩ ↦ Prod.ext (by simp) (by simp) }

private theorem isNoetherianRing_analyticGerms_zero (a : Fin 0 → ℝ) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ a) := by
  have heq : Function.Bijective (analyticGermsEval a) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_, fun r ↦
      ⟨TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ r) analyticAt_const, by simp⟩⟩
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    rw [analyticGermsEval_ofAnalyticAt] at hφ
    exact ofAnalyticAt_eq_zero_iff.mpr
      (Eventually.of_forall fun x ↦ by rw [Subsingleton.elim x a, hφ]; rfl)
  exact isNoetherianRing_of_ringEquiv ℝ (RingEquiv.ofBijective _ heq).symm

private theorem isNoetherianRing_analyticGerms_prod {n : ℕ}
    (ih : ∀ x : Fin n → ℝ, IsNoetherianRing (TauCeti.analyticGerms ℝ x))
    (p : (Fin n → ℝ) × ℝ) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ p) := by
  classical
  refine (isNoetherianRing_iff_ideal_fg _).2 fun I ↦ ?_
  rcases eq_or_ne I ⊥ with rfl | hI0
  · exact Submodule.fg_bot
  obtain ⟨φ, hφI, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
  have hf_ne : ¬ f =ᶠ[𝓝 p] 0 := fun h ↦ hφ0 (ofAnalyticAt_eq_zero_iff.mpr h)
  obtain ⟨L, ⟨x₀, t₀⟩, rfl, hslice⟩ := hf.exists_continuousLinearEquiv_analyticOrderAt_ne_top hf_ne
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hslice
  let σ : TauCeti.analyticGerms ℝ (L (x₀, t₀)) ≃+* TauCeti.analyticGerms ℝ (x₀, t₀) :=
    TauCeti.analyticGerms.equivOfInverse L L.symm (L.analyticAt _) (L.symm.analyticAt _) rfl
      (Filter.EventuallyEq.of_eq (funext fun q ↦ L.symm_apply_apply q))
      (Filter.EventuallyEq.of_eq (funext fun q ↦ L.apply_symm_apply q))
  have hfL : AnalyticAt ℝ (f ∘ L) (x₀, t₀) := hf.comp_of_eq (L.analyticAt (x₀, t₀)) rfl
  obtain ⟨c, u, hc, hc0, hu, hu0, hfac⟩ := hfL.exists_weierstrassPreparation_real hd.symm
  let W : (Fin n → ℝ) × ℝ → ℝ :=
    fun q ↦ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i q.1)).eval (q.2 - t₀)
  have hsub : AnalyticAt ℝ (fun q : (Fin n → ℝ) × ℝ ↦ q.2 - t₀) (x₀, t₀) :=
    analyticAt_snd.sub analyticAt_const
  have hW_an : AnalyticAt ℝ W (x₀, t₀) := by
    have hfun : W = fun q ↦ (q.2 - t₀) ^ d + ∑ i : Fin d, c i q.1 * (q.2 - t₀) ^ (i : ℕ) := by
      ext q; exact TauCeti.Polynomial.eval_monicOfCoeff (fun i ↦ c i q.1) (q.2 - t₀)
    rw [hfun]
    refine (hsub.pow d).add (analyticAt_finset_sum' Finset.univ _ fun i _ ↦ ?_)
    exact ((hc i).comp_of_eq analyticAt_fst rfl).mul (hsub.pow (i : ℕ))
  let Wg : TauCeti.analyticGerms ℝ (x₀, t₀) := TauCeti.analyticGerms.ofAnalyticAt W hW_an
  let ug : TauCeti.analyticGerms ℝ (x₀, t₀) := TauCeti.analyticGerms.ofAnalyticAt u hu
  have hug_unit : IsUnit ug := isUnit_analyticGerms_iff.mpr (by simpa [ug] using hu0)
  have hσφ : σ (TauCeti.analyticGerms.ofAnalyticAt f hf) = Wg * ug := by
    have hσ_eq : σ (TauCeti.analyticGerms.ofAnalyticAt f hf) =
        TauCeti.analyticGerms.pullback L (L.analyticAt (x₀, t₀)) rfl
          (TauCeti.analyticGerms.ofAnalyticAt f hf) :=
      TauCeti.analyticGerms.equivOfInverse_apply L L.symm (L.analyticAt _) (L.symm.analyticAt _) rfl
        (Filter.EventuallyEq.of_eq (funext fun q ↦ L.symm_apply_apply q))
        (Filter.EventuallyEq.of_eq (funext fun q ↦ L.apply_symm_apply q)) _
    rw [hσ_eq, TauCeti.analyticGerms.pullback_ofAnalyticAt,
      ← TauCeti.analyticGerms.ofAnalyticAt_mul,
      TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
    exact hfac
  have hspan_eq : Ideal.span {Wg} = Ideal.span {σ (TauCeti.analyticGerms.ofAnalyticAt f hf)} := by
    rw [hσφ]
    exact (Ideal.span_singleton_mul_right_unit hug_unit Wg).symm
  let fstHom : TauCeti.analyticGerms ℝ x₀ →+* TauCeti.analyticGerms ℝ (x₀, t₀) :=
    TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl
  let _ : Algebra (TauCeti.analyticGerms ℝ x₀) (TauCeti.analyticGerms ℝ (x₀, t₀)) :=
    fstHom.toAlgebra
  have _ : IsNoetherianRing (TauCeti.analyticGerms ℝ x₀) := ih x₀
  let T : TauCeti.analyticGerms ℝ (x₀, t₀) :=
    TauCeti.analyticGerms.ofAnalyticAt (fun q ↦ q.2 - t₀) hsub
  have hfin : Module.Finite (TauCeti.analyticGerms ℝ x₀)
      (TauCeti.analyticGerms ℝ (x₀, t₀) ⧸ Ideal.span {Wg}) := by
    refine Module.Finite.of_fg_top ?_
    refine ⟨Finset.image (fun i : Fin d ↦ Ideal.Quotient.mk (Ideal.span {Wg}) (T ^ (i : ℕ)))
      Finset.univ, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨η, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt η
    obtain ⟨q, r, hq, hr, hdiv⟩ := hg.exists_weierstrassDivision_monicOfCoeff_real hc hc0
    have hge : TauCeti.analyticGerms.ofAnalyticAt g hg =
        Wg * TauCeti.analyticGerms.ofAnalyticAt q hq +
          ∑ i : Fin d, fstHom (TauCeti.analyticGerms.ofAnalyticAt (r i) (hr i)) * T ^ (i : ℕ) := by
      have hpow : ∀ (k : ℕ), T ^ k =
          TauCeti.analyticGerms.ofAnalyticAt (fun q : (Fin n → ℝ) × ℝ ↦ (q.2 - t₀) ^ k)
            (hsub.pow k) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero]
          exact (ofAnalyticAt_eq_one_iff.mpr (Eventually.of_forall fun _ ↦ pow_zero _)).symm
        | succ k ihk =>
          rw [pow_succ, ihk]
          exact (TauCeti.analyticGerms.ofAnalyticAt_mul _ _ _ _).symm.trans
            (TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ by
              simp [pow_succ]))
      have hterm : ∀ i : Fin d,
          fstHom (TauCeti.analyticGerms.ofAnalyticAt (r i) (hr i)) * T ^ (i : ℕ) =
            TauCeti.analyticGerms.ofAnalyticAt
              (fun p : (Fin n → ℝ) × ℝ ↦ r i p.1 * (p.2 - t₀) ^ (i : ℕ))
              (((hr i).comp_of_eq analyticAt_fst rfl).mul (hsub.pow (i : ℕ))) := fun i ↦ by
        rw [hpow, TauCeti.analyticGerms.pullback_ofAnalyticAt,
          ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        rfl
      have hsum_eq : (∑ i : Fin d, fstHom (TauCeti.analyticGerms.ofAnalyticAt (r i) (hr i)) *
          T ^ (i : ℕ)) = TauCeti.analyticGerms.ofAnalyticAt
            (fun p : (Fin n → ℝ) × ℝ ↦ ∑ i : Fin d, r i p.1 * (p.2 - t₀) ^ (i : ℕ))
            (analyticAt_finset_sum' Finset.univ _ fun i _ ↦
              ((hr i).comp_of_eq analyticAt_fst rfl).mul (hsub.pow (i : ℕ))) := by
        simp_rw [hterm]
        exact finset_sum_ofAnalyticAt Finset.univ _ _
      rw [hsum_eq, ← TauCeti.analyticGerms.ofAnalyticAt_mul,
        ← TauCeti.analyticGerms.ofAnalyticAt_add,
        TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
      exact hdiv
    rw [hge, map_add,
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))),
      zero_add, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_mul]
    change (TauCeti.analyticGerms.ofAnalyticAt (r i) (hr i)) •
        Ideal.Quotient.mk (Ideal.span {Wg}) (T ^ (i : ℕ)) ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  have hσI_fg : (I.map σ.toRingHom).FG := by
    refine Ideal.fg_of_le_of_finite_quotient (A := TauCeti.analyticGerms ℝ x₀)
      (Submodule.fg_span_singleton Wg) ?_
    change Ideal.span {Wg} ≤ _
    rw [hspan_eq, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem σ.toRingHom hφI
  simpa only [RingEquiv.toRingHom_eq_coe, Ideal.map_of_equiv] using hσI_fg.map σ.symm.toRingHom

/-- The ring of real-analytic function germs `TauCeti.analyticGerms ℝ a` on `Fin n → ℝ` is
Noetherian. -/
theorem analyticGerms_isNoetherianRing :
    ∀ {n : ℕ} (a : Fin n → ℝ), IsNoetherianRing (TauCeti.analyticGerms ℝ a)
  | 0, a => isNoetherianRing_analyticGerms_zero a
  | n + 1, a => by
    let e := finSuccEquivProd n
    let σ : TauCeti.analyticGerms ℝ (e a) ≃+* TauCeti.analyticGerms ℝ a :=
      TauCeti.analyticGerms.equivOfInverse e e.symm (e.analyticAt a) (e.symm.analyticAt (e a)) rfl
        (Eventually.of_forall fun x ↦ e.symm_apply_apply x)
        (Eventually.of_forall fun y ↦ e.apply_symm_apply y)
    have _ : IsNoetherianRing (TauCeti.analyticGerms ℝ (e a)) :=
      isNoetherianRing_analyticGerms_prod (fun x ↦ analyticGerms_isNoetherianRing x) (e a)
    exact isNoetherianRing_of_ringEquiv _ σ

/-- The ring of real-analytic function germs on `(Fin n → ℝ) × (Fin m → ℝ)` is Noetherian. -/
theorem analyticGerms_prod_isNoetherianRing {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ p) := by
  let e : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ] (Fin (n + m) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun q ↦ Fin.append q.1 q.2
        invFun := fun z ↦ (z ∘ Fin.castAdd m, z ∘ Fin.natAdd n)
        map_add' := fun q₁ q₂ ↦ by
          ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
        map_smul' := fun c q ↦ by
          ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
        left_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext (Fin.append_left x y))
          (funext (Fin.append_right x y))
        right_inv := fun z ↦ by
          ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp }
  let σ : TauCeti.analyticGerms ℝ (e p) ≃+* TauCeti.analyticGerms ℝ p :=
    TauCeti.analyticGerms.equivOfInverse e e.symm (e.analyticAt p) (e.symm.analyticAt (e p)) rfl
      (Eventually.of_forall fun x ↦ e.symm_apply_apply x)
      (Eventually.of_forall fun y ↦ e.apply_symm_apply y)
  have _ : IsNoetherianRing (TauCeti.analyticGerms ℝ (e p)) :=
    analyticGerms_isNoetherianRing (e p)
  exact isNoetherianRing_of_ringEquiv _ σ

end Noetherian

/-! ### 3. Parametric Hadamard Lemma and `y`-Taylor Expansion in `𝒪_{n, m}` -/

section ParametricHadamard

/-- **Parametric Hadamard's lemma** for real-analytic functions: near `(0, 0)`,
`f (x, y) - f (x, 0) = ∑ j, y j * g j (x, y)` with each `g j` real-analytic at `(0, 0)`. -/
theorem exists_parametricHadamard {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) :
    ∃ g : Fin m → (Fin n → ℝ) × (Fin m → ℝ) → ℝ,
      (∀ j, AnalyticAt ℝ (g j) (0, 0)) ∧
      ∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
        f p - f (p.1, 0) = ∑ j : Fin m, p.2 j * g j p := by
  let P₁ : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
  let P₂ : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))
  let L : ℝ → ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun t ↦ P₁ + t • P₂
  have hL_apply : ∀ (t : ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)), L t p = (p.1, t • p.2) :=
    fun _ _ ↦ by simp [L, P₁, P₂]
  have hL_cont : Continuous L := by fun_prop
  have hL_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖L t‖ ≤ 1 := fun t ht ↦
    (L t).opNorm_le_bound zero_le_one fun p ↦ by
      rw [one_mul, hL_apply, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact max_le_max_left _ (mul_le_of_le_one_left (norm_nonneg p.2) ht.2)
  let g : Fin m → (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun j p ↦
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (L t p) ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))
  refine ⟨g, fun j ↦ ?_, ?_⟩
  · let ev : (((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))
    have hfd_an : AnalyticAt ℝ
        (fun p ↦ fderiv ℝ f p ((0 : Fin n → ℝ), Pi.single j (1 : ℝ))) 0 :=
      (ev.analyticAt _).comp (by simpa [Prod.zero_eq_mk] using hf.fderiv)
    have hint := hfd_an.intervalIntegral_comp (a := (0 : ℝ)) (b := 1)
      hL_cont.aestronglyMeasurable (.of_forall fun t ht ↦
        hL_norm t <| Set.Ioc_subset_Icc_self <| by rwa [Set.uIoc_of_le zero_le_one] at ht)
    refine hint.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    congr 1; ext t; simp
  · obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
    filter_upwards [ball_mem_nhds ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) hρ] with p hp
    have hp_norm : ‖p‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm, ← Prod.zero_eq_mk] using hp
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (p.1, t • p.2) ∈ ball ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) ρ :=
      fun t ht ↦ by
        rw [Metric.mem_ball, dist_eq_norm, ← Prod.zero_eq_mk, sub_zero]
        calc ‖(p.1, t • p.2)‖ = ‖L t p‖ := by rw [hL_apply]
          _ ≤ ‖L t‖ * ‖p‖ := (L t).le_opNorm p
          _ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right (hL_norm t ht) (norm_nonneg p)
          _ < ρ := by simpa using hp_norm
    have hcont_fd : ContinuousOn (fun t : ℝ ↦ fderiv ℝ f (p.1, t • p.2)) (Set.Icc 0 1) :=
      fun t ht ↦ ((hball _ (hmem t ht)).fderiv.continuousAt.comp
        (f := fun s : ℝ ↦ (p.1, s • p.2)) (by fun_prop)).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (p.1, s • p.2))
          (fderiv ℝ f (p.1, t • p.2) (0, p.2)) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (p.1, s • p.2)) ((0 : Fin n → ℝ), p.2) t :=
        HasDerivAt.prodMk (hasDerivAt_const t p.1)
          (by simpa using HasDerivAt.smul_const (hasDerivAt_id t) p.2)
      exact (hball _ (hmem t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hlin
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ f (p.1, s • p.2))
      (f' := fun s : ℝ ↦ fderiv ℝ f (p.1, s • p.2) (0, p.2))
      (a := (0 : ℝ)) (b := 1)
      (fun t ht ↦ hderiv t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
      ((hcont_fd.clm_apply (continuousOn_const (c := ((0 : Fin n → ℝ), p.2))))
        |>.intervalIntegrable_of_Icc zero_le_one)
    have hint_fd : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (p.1, t • p.2))
        MeasureTheory.volume 0 1 :=
      hcont_fd.intervalIntegrable_of_Icc zero_le_one
    have hdecom : ((0 : Fin n → ℝ), p.2) =
        ∑ j : Fin m, p.2 j • ((0 : Fin n → ℝ), Pi.single j (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; simp
      · ext k; rw [Prod.snd_sum, Finset.sum_apply]; simp [Pi.single_apply]
    have h1 : f p - f (p.1, 0) =
        (∫ t in (0 : ℝ)..1, fderiv ℝ f (p.1, t • p.2)) ((0 : Fin n → ℝ), p.2) := by
      rw [ContinuousLinearMap.intervalIntegral_apply hint_fd]
      simpa using hFTC.symm
    rw [h1, hdecom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.intervalIntegral_apply hint_fd]
    dsimp only [g]; simp_rw [hL_apply]

private noncomputable abbrev GermBase (n : ℕ) := TauCeti.analyticGerms ℝ (0 : Fin n → ℝ)

private noncomputable abbrev GermProd (n m : ℕ) :=
  TauCeti.analyticGerms ℝ ((0 : Fin n → ℝ), (0 : Fin m → ℝ))

private noncomputable def germFst (n m : ℕ) : GermBase n →+* GermProd n m :=
  TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl

private lemma analyticAt_snd_proj (n m : ℕ) (j : Fin m) :
    AnalyticAt ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j) (0, 0) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))).analyticAt (0, 0)

private noncomputable def germCoordY (n m : ℕ) (j : Fin m) : GermProd n m :=
  TauCeti.analyticGerms.ofAnalyticAt (fun p ↦ p.2 j) (analyticAt_snd_proj n m j)

private noncomputable def germMonomialY {n m : ℕ} (ν : Fin m → ℕ) : GermProd n m :=
  ∏ j : Fin m, (germCoordY n m j) ^ (ν j)

private def multiDeg {m : ℕ} (ν : Fin m → ℕ) : ℕ := ∑ j : Fin m, ν j

private def degFinset (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun ν ↦ multiDeg ν = k

private def degLeFinset (m N : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (N + 1)).filter fun ν ↦ multiDeg ν ≤ N

private lemma mem_degFinset {m k : ℕ} {ν : Fin m → ℕ} :
    ν ∈ degFinset m k ↔ multiDeg ν = k := by
  simp only [degFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have hle : ν j ≤ multiDeg ν := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma mem_degLeFinset {m N : ℕ} {ν : Fin m → ℕ} :
    ν ∈ degLeFinset m N ↔ multiDeg ν ≤ N := by
  simp only [degLeFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have hle : ν j ≤ multiDeg ν := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private noncomputable def idealY (n m : ℕ) : Ideal (GermProd n m) :=
  Ideal.span (Set.range (germCoordY n m))

private lemma idealY_le_maximal (n m : ℕ) :
    idealY n m ≠ ⊤ := by
  intro htop
  have h1 : (1 : GermProd n m) ∈ idealY n m := htop.symm ▸ Submodule.mem_top
  have hle : idealY n m ≤ RingHom.ker (analyticGermsEval ((0 : Fin n → ℝ), (0 : Fin m → ℝ))) := by
    rw [idealY, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, germCoordY]
  have h0 := hle h1
  simp [RingHom.mem_ker] at h0

private lemma germMonomialY_ofAnalyticAt {n m : ℕ} (ν : Fin m → ℕ) :
    germMonomialY (n := n) ν =
      TauCeti.analyticGerms.ofAnalyticAt
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ ∏ j, (p.2 j) ^ (ν j))
        (analyticAt_finset_prod' Finset.univ _ fun j _ ↦
          (analyticAt_snd_proj n m j).pow (ν j)) := by
  have hpow : ∀ (j : Fin m) (k : ℕ), (germCoordY n m j) ^ k =
      TauCeti.analyticGerms.ofAnalyticAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (p.2 j) ^ k)
        ((analyticAt_snd_proj n m j).pow k) := by
    intro j k
    induction k with
    | zero =>
      rw [pow_zero]
      exact (ofAnalyticAt_eq_one_iff.mpr (Eventually.of_forall fun _ ↦ pow_zero _)).symm
    | succ k ihk =>
      rw [pow_succ, ihk]
      exact (TauCeti.analyticGerms.ofAnalyticAt_mul _ _ _ _).symm.trans
        (TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ by
          simp [pow_succ]))
  dsimp only [germMonomialY]
  simp_rw [hpow]
  exact finset_prod_ofAnalyticAt Finset.univ _ _

private lemma germMonomialY_mul_coord {n m : ℕ} (ν : Fin m → ℕ) (j : Fin m) :
    germMonomialY (n := n) ν * germCoordY n m j =
      germMonomialY (n := n) (Function.update ν j (ν j + 1)) := by
  rw [germMonomialY_ofAnalyticAt, germMonomialY_ofAnalyticAt, germCoordY,
    ← TauCeti.analyticGerms.ofAnalyticAt_mul,
    TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
  refine Eventually.of_forall fun p ↦ ?_
  simp only [Pi.mul_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ p.2 i ^ Function.update ν j (ν j + 1) i)
      (Finset.mem_univ j), Function.update_self, pow_succ]
  have heq : ∏ i ∈ Finset.univ.erase j, p.2 i ^ ν i =
      ∏ i ∈ Finset.univ.erase j, p.2 i ^ Function.update ν j (ν j + 1) i :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq]; ring

private lemma idealY_pow_eq_span (n m : ℕ) :
    ∀ k : ℕ, idealY n m ^ k = Ideal.span ((germMonomialY (n := n) : (Fin m → ℕ) → _) ''
      (degFinset m k : Set (Fin m → ℕ)))
  | 0 => by
    rw [pow_zero, Ideal.one_eq_top]
    symm
    rw [Ideal.eq_top_iff_one]
    have h0 : (0 : Fin m → ℕ) ∈ degFinset m 0 := mem_degFinset.mpr (by simp [multiDeg])
    have hm0 : germMonomialY (n := n) (0 : Fin m → ℕ) = 1 := by simp [germMonomialY]
    rw [← hm0]
    exact Ideal.subset_span ⟨0, h0, rfl⟩
  | k + 1 => by
    rw [pow_succ, idealY_pow_eq_span n m k, idealY, Ideal.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨a, ⟨ν, hν, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
      refine ⟨Function.update ν j (ν j + 1), ?_, (germMonomialY_mul_coord ν j).symm⟩
      rw [Finset.mem_coe, mem_degFinset] at hν ⊢
      simp only [multiDeg] at hν ⊢
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      have hsum : ∑ i ∈ Finset.univ.erase j, Function.update ν j (ν j + 1) i =
          ∑ i ∈ Finset.univ.erase j, ν i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [hsum]
      have horig := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ j)
      omega
    · rintro ⟨μ, hμ, rfl⟩
      rw [Finset.mem_coe, mem_degFinset] at hμ
      have hex : ∃ j : Fin m, 0 < μ j := by
        by_contra! h0
        have hsum0 : multiDeg μ = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (h0 j)
        omega
      obtain ⟨j, hj⟩ := hex
      let ν : Fin m → ℕ := Function.update μ j (μ j - 1)
      have hupd : Function.update ν j (ν j + 1) = μ := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [ν]; omega
        · simp [ν, Function.update_of_ne hij]
      have hν_deg : ν ∈ degFinset m k := by
        rw [mem_degFinset]
        simp only [multiDeg] at hμ ⊢
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hsum : ∑ i ∈ Finset.univ.erase j, ν i = ∑ i ∈ Finset.univ.erase j, μ i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [hsum]
        have horig := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j)
        have hνj : ν j = μ j - 1 := Function.update_self j (μ j - 1) μ
        omega
      refine ⟨germMonomialY ν, ⟨ν, hν_deg, rfl⟩, germCoordY n m j, ⟨j, rfl⟩, ?_⟩
      change germMonomialY ν * germCoordY n m j = germMonomialY μ
      rw [germMonomialY_mul_coord, hupd]

private lemma germMonomialY_mem_idealY_pow {n m : ℕ} {ν : Fin m → ℕ} {k : ℕ}
    (hk : k ≤ multiDeg ν) : germMonomialY (n := n) ν ∈ idealY n m ^ k := by
  have hmem : germMonomialY (n := n) ν ∈ idealY n m ^ multiDeg ν := by
    rw [idealY_pow_eq_span]
    exact Ideal.subset_span ⟨ν, mem_degFinset.mpr rfl, rfl⟩
  exact Ideal.pow_le_pow_right hk hmem

private lemma exists_mem_idealY_pow_sum {n m : ℕ} {k : ℕ} {r : GermProd n m}
    (hr : r ∈ idealY n m ^ k) :
    ∃ ψ : (Fin m → ℕ) → GermProd n m,
      r = ∑ ν ∈ degFinset m k, ψ ν * germMonomialY ν := by
  rw [idealY_pow_eq_span] at hr
  obtain ⟨c, hc_supp, hc_eq⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination (R := GermProd n m)).mp hr
  refine ⟨fun ν ↦ if ν ∈ degFinset m k then c ν else 0, ?_⟩
  rw [← hc_eq, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ (fun ν hν ↦ Finset.mem_coe.mp (hc_supp hν)) _
    (fun _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun ν hν ↦ by simp [hν, smul_eq_mul]

private lemma degLeFinset_zero (m : ℕ) : degLeFinset m 0 = {0} := by
  ext ν
  simp only [mem_degLeFinset, Finset.mem_singleton, Nat.le_zero]
  constructor
  · intro h
    ext j
    have hle : ν j ≤ multiDeg ν :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h0 : ν j = 0 := by omega
    simpa using h0
  · rintro rfl; simp [multiDeg]

private lemma exists_yTaylor_decomp {n m : ℕ} (φ : GermProd n m) :
    ∀ N : ℕ, ∃ c : (Fin m → ℕ) → GermBase n,
      φ - ∑ ν ∈ degLeFinset m N, germFst n m (c ν) * germMonomialY ν ∈ idealY n m ^ (N + 1)
  | 0 => by
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    obtain ⟨g, hg, hhad⟩ := exists_parametricHadamard hf
    have hf0 : AnalyticAt ℝ (fun x : Fin n → ℝ ↦ f (x, 0)) 0 :=
      hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    refine ⟨fun _ ↦ TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ f (x, 0)) hf0, ?_⟩
    rw [degLeFinset_zero, Finset.sum_singleton, show germMonomialY (n := n) (0 : Fin m → ℕ) = 1 by
      simp [germMonomialY], mul_one, pow_one]
    have hsub : TauCeti.analyticGerms.ofAnalyticAt f hf -
        germFst n m (TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ f (x, 0)) hf0) =
        ∑ j : Fin m, TauCeti.analyticGerms.ofAnalyticAt (g j) (hg j) * germCoordY n m j := by
      have hterm : ∀ j : Fin m,
          TauCeti.analyticGerms.ofAnalyticAt (g j) (hg j) * germCoordY n m j =
            TauCeti.analyticGerms.ofAnalyticAt (fun p ↦ p.2 j * g j p)
              ((analyticAt_snd_proj n m j).mul (hg j)) := fun j ↦ by
        rw [germCoordY, ← TauCeti.analyticGerms.ofAnalyticAt_mul,
          TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
        exact Eventually.of_forall fun p ↦ mul_comm _ _
      have hsum_eq : (∑ j : Fin m,
          TauCeti.analyticGerms.ofAnalyticAt (g j) (hg j) * germCoordY n m j) =
          TauCeti.analyticGerms.ofAnalyticAt (fun p ↦ ∑ j : Fin m, p.2 j * g j p)
            (analyticAt_finset_sum' Finset.univ _ fun j _ ↦
              (analyticAt_snd_proj n m j).mul (hg j)) := by
        simp_rw [hterm]
        exact finset_sum_ofAnalyticAt Finset.univ _ _
      rw [hsum_eq, germFst, TauCeti.analyticGerms.pullback_ofAnalyticAt,
        ← TauCeti.analyticGerms.ofAnalyticAt_sub,
        TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
      exact hhad
    rw [hsub]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  | N + 1 => by
    obtain ⟨c, hc⟩ := exists_yTaylor_decomp φ N
    obtain ⟨ψ, hψ⟩ := exists_mem_idealY_pow_sum hc
    have h0 : ∀ μ, ∃ d : GermBase n, ψ μ - germFst n m d ∈ idealY n m := fun μ ↦ by
      obtain ⟨c', hc'⟩ := exists_yTaylor_decomp (ψ μ) 0
      rw [degLeFinset_zero, Finset.sum_singleton, show germMonomialY (n := n) (0 : Fin m → ℕ) = 1 by
        simp [germMonomialY], mul_one, pow_one] at hc'
      exact ⟨c' 0, hc'⟩
    choose d hd using h0
    refine ⟨fun ν ↦ if multiDeg ν ≤ N then c ν else d ν, ?_⟩
    have hsplit : degLeFinset m (N + 1) = degLeFinset m N ∪ degFinset m (N + 1) := by
      ext ν; simp only [mem_degLeFinset, Finset.mem_union, mem_degFinset]; omega
    have hdisj : Disjoint (degLeFinset m N) (degFinset m (N + 1)) := by
      rw [Finset.disjoint_left]
      intro ν h1 h2
      rw [mem_degLeFinset] at h1
      rw [mem_degFinset] at h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hs1 : (∑ ν ∈ degLeFinset m N,
        germFst n m (if multiDeg ν ≤ N then c ν else d ν) * germMonomialY ν) =
        ∑ ν ∈ degLeFinset m N, germFst n m (c ν) * germMonomialY ν :=
      Finset.sum_congr rfl fun ν hν ↦ by simp [mem_degLeFinset.mp hν]
    have hs2 : (∑ ν ∈ degFinset m (N + 1),
        germFst n m (if multiDeg ν ≤ N then c ν else d ν) * germMonomialY ν) =
        ∑ ν ∈ degFinset m (N + 1), germFst n m (d ν) * germMonomialY ν :=
      Finset.sum_congr rfl fun ν hν ↦ by
        have hnot : ¬ multiDeg ν ≤ N := by rw [mem_degFinset] at hν; omega
        simp [hnot]
    rw [hs1, hs2, ← sub_sub, hψ, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun μ hμ ↦ ?_
    rw [← sub_mul, pow_succ']
    exact Ideal.mul_mem_mul (hd μ) (germMonomialY_mem_idealY_pow (mem_degFinset.mp hμ).ge)

private lemma poly_vanish_of_bigO {m N : ℕ} {d : (Fin m → ℕ) → ℝ} {C ρ : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ y : Fin m → ℝ, ‖y‖ < ρ →
      |∑ ν ∈ degLeFinset m N, d ν * ∏ j : Fin m, (y j) ^ (ν j)| ≤ C * ‖y‖ ^ (N + 1)) :
    ∀ ν ∈ degLeFinset m N, d ν = 0 := by
  let P : MvPolynomial (Fin m) ℝ :=
    ∑ ν ∈ degLeFinset m N, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (d ν)
  have hPeval : ∀ y : Fin m → ℝ, MvPolynomial.eval y P =
      ∑ ν ∈ degLeFinset m N, d ν * ∏ j : Fin m, (y j) ^ (ν j) := fun y ↦ by
    simp only [P, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  have hP0 : ∀ v : Fin m → ℝ, MvPolynomial.eval v P = 0 := by
    intro v
    let c : ℕ → ℝ := fun k ↦
      ∑ ν ∈ degFinset m k, d ν * ∏ j : Fin m, (v j) ^ (ν j)
    have hPscale : ∀ t : ℝ,
        MvPolynomial.eval (t • v) P = ∑ k ∈ Finset.range (N + 1), c k * t ^ k := by
      intro t
      rw [hPeval]
      have hterm : ∀ ν : Fin m → ℕ,
          d ν * ∏ j : Fin m, ((t • v) j) ^ (ν j) =
            (d ν * ∏ j : Fin m, (v j) ^ (ν j)) * t ^ multiDeg ν := fun ν ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, multiDeg]
        ring
      simp_rw [hterm]
      have hpart : degLeFinset m N = (Finset.range (N + 1)).biUnion (degFinset m) := by
        ext ν
        simp only [Finset.mem_biUnion, Finset.mem_range, mem_degFinset, mem_degLeFinset]
        exact ⟨fun h ↦ ⟨multiDeg ν, by omega, rfl⟩, fun ⟨k, hk, hdeg⟩ ↦ by omega⟩
      rw [hpart, Finset.sum_biUnion]
      · simp_rw [c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ν hν ↦ ?_
        rw [mem_degFinset.mp hν]
      · intro k₁ _ k₂ _ hne
        change Disjoint (degFinset m k₁) (degFinset m k₂)
        rw [Finset.disjoint_left]
        intro ν h1 h2
        exact hne ((mem_degFinset.mp h1).symm.trans (mem_degFinset.mp h2))
    have hc0 : ∀ k ≤ N, c k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hlim : Filter.Tendsto
            (fun t : ℝ ↦ (∑ j ∈ Finset.range (N + 1), c j * t ^ j) / t ^ k)
            (𝓝[>] (0 : ℝ)) (𝓝 (c k)) := by
          have hfn : (fun t : ℝ ↦ (∑ j ∈ Finset.range (N + 1), c j * t ^ j) / t ^ k) =ᶠ[𝓝[>] 0]
              (fun t : ℝ ↦ c k + ∑ j ∈ Finset.Ico (k + 1) (N + 1), c j * t ^ (j - k)) := by
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            have htk : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
            have hsplit : Finset.range (N + 1) =
                Finset.range k ∪ ({k} ∪ Finset.Ico (k + 1) (N + 1)) := by
              ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_Ico]; omega
            rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
            · have hlow : ∑ j ∈ Finset.range k, c j * t ^ j = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  have hjk : j < k := Finset.mem_range.mp hj
                  rw [ih j hjk (by omega), zero_mul]
              rw [hlow, zero_add, add_div, mul_div_cancel_right₀ _ htk, Finset.sum_div]
              congr 1
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hkj : k ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
              rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ t ht.ne' hkj]
            · rw [Finset.disjoint_singleton_left]; simp
            · rw [Finset.disjoint_left]; intro j hj1 hj2
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_Ico] at hj1 hj2
              omega
          have hcont_fun : Continuous
              (fun t : ℝ ↦ c k + ∑ j ∈ Finset.Ico (k + 1) (N + 1), c j * t ^ (j - k)) := by
            fun_prop
          have hcont : Filter.Tendsto
              (fun t : ℝ ↦ c k + ∑ j ∈ Finset.Ico (k + 1) (N + 1), c j * t ^ (j - k))
              (𝓝[>] (0 : ℝ))
              (𝓝 (c k + ∑ j ∈ Finset.Ico (k + 1) (N + 1), c j * (0 : ℝ) ^ (j - k))) :=
            tendsto_nhdsWithin_of_tendsto_nhds (hcont_fun.tendsto 0)
          have hsum0 : ∑ j ∈ Finset.Ico (k + 1) (N + 1), c j * (0 : ℝ) ^ (j - k) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hpos : 0 < j - k := by have := (Finset.mem_Ico.mp hj).1; omega
              rw [zero_pow hpos.ne', mul_zero]
          rw [hsum0, add_zero] at hcont
          exact hcont.congr' hfn.symm
        have hlim0 : Filter.Tendsto
            (fun t : ℝ ↦ (∑ j ∈ Finset.range (N + 1), c j * t ^ j) / t ^ k)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun t : ℝ ↦ (|C| * ‖v‖ ^ (N + 1)) * t ^ (N + 1 - k)) ?_ ?_
          · have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ < ρ := by
              have h0 : Filter.Tendsto (fun t : ℝ ↦ t * ‖v‖) (𝓝[>] 0) (𝓝 (0 * ‖v‖)) :=
                (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds
              rw [zero_mul] at h0
              exact h0.eventually (gt_mem_nhds hρ)
            filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) htv
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht k), ← hPscale t]
            have hnorm : ‖t • v‖ < ρ := by
              rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
            have hb := hbound (t • v) hnorm
            rw [← hPeval (t • v), norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] at hb
            have hpow : t ^ (N + 1) / t ^ k = t ^ (N + 1 - k) := by
              rw [div_eq_mul_inv, ← pow_sub₀ t ht.ne' (by omega)]
            calc |MvPolynomial.eval (t • v) P| / t ^ k
                ≤ (C * (t ^ (N + 1) * ‖v‖ ^ (N + 1))) / t ^ k :=
                  div_le_div_of_nonneg_right hb (pow_pos ht k).le
              _ ≤ (|C| * (t ^ (N + 1) * ‖v‖ ^ (N + 1))) / t ^ k := by
                  gcongr; exact le_abs_self C
              _ = (|C| * ‖v‖ ^ (N + 1)) * (t ^ (N + 1) / t ^ k) := by ring
              _ = (|C| * ‖v‖ ^ (N + 1)) * t ^ (N + 1 - k) := by rw [hpow]
          · have hpos : 0 < N + 1 - k := by omega
            simpa [zero_pow hpos.ne'] using
              (tendsto_const_nhds (x := |C| * ‖v‖ ^ (N + 1))).mul
                (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow (N + 1 - k)).tendsto 0))
        exact tendsto_nhds_unique hlim hlim0
    have h1 := hPscale 1
    simp only [one_smul, one_pow, mul_one] at h1
    rw [h1]
    exact Finset.sum_eq_zero fun k hk ↦ hc0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hPeq0 : P = 0 := MvPolynomial.funext fun v ↦ by rw [hP0 v, map_zero]
  intro ν hν
  have hcoeff := congrArg (MvPolynomial.lcoeff ℝ (Finsupp.equivFunOnFinite.symm ν)) hPeq0
  simp only [P, map_sum, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, map_zero] at hcoeff
  rw [Finset.sum_eq_single ν] at hcoeff
  · simpa using hcoeff
  · intro μ _ hμν
    exact ite_eq_right fun h ↦ hμν (Finsupp.equivFunOnFinite.symm.injective h)
  · intro hnot; exact (hnot hν).elim

private lemma yTaylor_unique {n m N : ℕ} {d : (Fin m → ℕ) → GermBase n}
    (hmem : ∑ ν ∈ degLeFinset m N, germFst n m (d ν) * germMonomialY ν ∈ idealY n m ^ (N + 1)) :
    ∀ ν ∈ degLeFinset m N, d ν = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_mem_idealY_pow_sum hmem
  choose f hf hfd using fun ν ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (d ν)
  choose g hg hgψ using fun μ ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (ψ μ)
  have hEq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        ∑ ν ∈ degLeFinset m N, f ν p.1 * ∏ j, (p.2 j) ^ (ν j)) =ᶠ[𝓝 (0, 0)]
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        ∑ μ ∈ degFinset m (N + 1), g μ p * ∏ j, (p.2 j) ^ (μ j)) := by
    have hL : (∑ ν ∈ degLeFinset m N, germFst n m (d ν) * germMonomialY ν) =
        TauCeti.analyticGerms.ofAnalyticAt
          (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
            ∑ ν ∈ degLeFinset m N, f ν p.1 * ∏ j, (p.2 j) ^ (ν j))
          (analyticAt_finset_sum' (degLeFinset m N) _ fun ν _ ↦
            ((hf ν).comp_of_eq analyticAt_fst rfl).mul
              (analyticAt_finset_prod' Finset.univ _ fun j _ ↦
                (analyticAt_snd_proj n m j).pow (ν j))) := by
      have hterm : ∀ ν, germFst n m (d ν) * germMonomialY ν =
          TauCeti.analyticGerms.ofAnalyticAt
            (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f ν p.1 * ∏ j, (p.2 j) ^ (ν j))
            (((hf ν).comp_of_eq analyticAt_fst rfl).mul
              (analyticAt_finset_prod' Finset.univ _ fun j _ ↦
                (analyticAt_snd_proj n m j).pow (ν j))) := fun ν ↦ by
        rw [← hfd ν, germFst, TauCeti.analyticGerms.pullback_ofAnalyticAt,
          germMonomialY_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        rfl
      simp_rw [hterm]
      exact finset_sum_ofAnalyticAt (degLeFinset m N) _ _
    have hR : (∑ μ ∈ degFinset m (N + 1), ψ μ * germMonomialY μ) =
        TauCeti.analyticGerms.ofAnalyticAt
          (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
            ∑ μ ∈ degFinset m (N + 1), g μ p * ∏ j, (p.2 j) ^ (μ j))
          (analyticAt_finset_sum' (degFinset m (N + 1)) _ fun μ _ ↦
            (hg μ).mul
              (analyticAt_finset_prod' Finset.univ _ fun j _ ↦
                (analyticAt_snd_proj n m j).pow (μ j))) := by
      have hterm : ∀ μ, ψ μ * germMonomialY μ =
          TauCeti.analyticGerms.ofAnalyticAt
            (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g μ p * ∏ j, (p.2 j) ^ (μ j))
            ((hg μ).mul
              (analyticAt_finset_prod' Finset.univ _ fun j _ ↦
                (analyticAt_snd_proj n m j).pow (μ j))) := fun μ ↦ by
        rw [← hgψ μ, germMonomialY_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        rfl
      simp_rw [hterm]
      exact finset_sum_ofAnalyticAt (degFinset m (N + 1)) _ _
    exact TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp (hL.symm.trans (hψ.trans hR))
  have hbd : ∀ μ : Fin m → ℕ, ∃ M : ℝ, ∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
      |g μ p| ≤ M := fun μ ↦
    ⟨|g μ (0, 0)| + 1, ((hg μ).continuousAt.abs.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le⟩
  choose M hM using hbd
  have hall : ∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
      (∑ ν ∈ degLeFinset m N, f ν p.1 * ∏ j, (p.2 j) ^ (ν j)) =
        (∑ μ ∈ degFinset m (N + 1), g μ p * ∏ j, (p.2 j) ^ (μ j)) ∧
      ∀ μ ∈ degFinset m (N + 1), |g μ p| ≤ M μ := by
    have hMall : ∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
        ∀ μ ∈ degFinset m (N + 1), |g μ p| ≤ M μ :=
      (degFinset m (N + 1)).eventually_all.mpr fun μ _ ↦ hM μ
    filter_upwards [hEq, hMall] with p hp1 hp2 using ⟨hp1, hp2⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let C : ℝ := ∑ μ ∈ degFinset m (N + 1), max (M μ) 0
  have hf_zero : ∀ x : Fin n → ℝ, ‖x‖ < ρ → ∀ ν ∈ degLeFinset m N, f ν x = 0 := by
    intro x hx
    refine poly_vanish_of_bigO (C := C) hρ fun y hy ↦ ?_
    have hp : (x, y) ∈ ball ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Prod.zero_eq_mk, sub_zero, Prod.norm_def]
      exact max_lt hx hy
    obtain ⟨heq_p, hM_p⟩ := hball (x, y) hp
    rw [heq_p]
    calc |∑ μ ∈ degFinset m (N + 1), g μ (x, y) * ∏ j, (y j) ^ (μ j)|
        ≤ ∑ μ ∈ degFinset m (N + 1), |g μ (x, y) * ∏ j, (y j) ^ (μ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ μ ∈ degFinset m (N + 1), |g μ (x, y)| * ∏ j, |y j| ^ (μ j) := by
          refine Finset.sum_congr rfl fun μ _ ↦ by
            rw [abs_mul, Finset.abs_prod]
            congr 1; exact Finset.prod_congr rfl fun j _ ↦ abs_pow _ _
      _ ≤ ∑ μ ∈ degFinset m (N + 1), max (M μ) 0 * ‖y‖ ^ (N + 1) := by
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          have hprod : ∏ j : Fin m, |y j| ^ (μ j) ≤ ‖y‖ ^ (N + 1) := by
            calc ∏ j : Fin m, |y j| ^ (μ j)
                ≤ ∏ j : Fin m, ‖y‖ ^ (μ j) := by
                  gcongr
                  exact norm_le_pi_norm y _
              _ = ‖y‖ ^ multiDeg μ := Finset.prod_pow_eq_pow_sum _ _ _
              _ = ‖y‖ ^ (N + 1) := by rw [mem_degFinset.mp hμ]
          exact mul_le_mul ((hM_p μ hμ).trans (le_max_left _ _)) hprod
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg (y j)) _) (le_max_right _ _)
      _ = C * ‖y‖ ^ (N + 1) := by rw [← Finset.sum_mul]
  intro ν hν
  rw [← hfd ν, ofAnalyticAt_eq_zero_iff]
  filter_upwards [ball_mem_nhds (0 : Fin n → ℝ) hρ] with x hx
  exact hf_zero x (by simpa [mem_ball_zero_iff] using hx) ν hν

/-- Unique `y`-Taylor coefficient of a germ `φ ∈ 𝒪_{n, m}` at multi-index `ν : Fin m → ℕ`. -/
private noncomputable def yTaylorCoeff {n m : ℕ} (φ : GermProd n m) (ν : Fin m → ℕ) : GermBase n :=
  (exists_yTaylor_decomp φ (multiDeg ν)).choose ν

private lemma yTaylorCoeff_spec {n m : ℕ} (φ : GermProd n m) (N : ℕ) :
    φ - ∑ ν ∈ degLeFinset m N, germFst n m (yTaylorCoeff φ ν) * germMonomialY ν ∈
      idealY n m ^ (N + 1) := by
  obtain ⟨c, hc⟩ := exists_yTaylor_decomp φ N
  have hagree : ∀ ν ∈ degLeFinset m N, yTaylorCoeff φ ν = c ν := by
    intro ν hν
    let d := (exists_yTaylor_decomp φ (multiDeg ν)).choose
    have hd := (exists_yTaylor_decomp φ (multiDeg ν)).choose_spec
    have hle : multiDeg ν ≤ N := mem_degLeFinset.mp hν
    have hc_trunc : φ - ∑ μ ∈ degLeFinset m (multiDeg ν), germFst n m (c μ) * germMonomialY μ ∈
        idealY n m ^ (multiDeg ν + 1) := by
      have hsub : degLeFinset m (multiDeg ν) ⊆ degLeFinset m N := fun μ hμ ↦
        mem_degLeFinset.mpr ((mem_degLeFinset.mp hμ).trans hle)
      have hdiff_eq :
          (φ - ∑ μ ∈ degLeFinset m (multiDeg ν), germFst n m (c μ) * germMonomialY μ) =
            (φ - ∑ μ ∈ degLeFinset m N, germFst n m (c μ) * germMonomialY μ) +
              ∑ μ ∈ degLeFinset m N \ degLeFinset m (multiDeg ν),
                germFst n m (c μ) * germMonomialY μ := by
        rw [← Finset.sum_sdiff hsub]; ring
      rw [hdiff_eq]
      refine Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.succ_le_succ hle) hc) ?_
      refine Ideal.sum_mem _ fun μ hμ ↦ ?_
      have hgt : multiDeg ν + 1 ≤ multiDeg μ := by
        have hnot := (Finset.mem_sdiff.mp hμ).2
        rw [mem_degLeFinset] at hnot
        omega
      exact Ideal.mul_mem_left _ _ (germMonomialY_mem_idealY_pow hgt)
    have hsub_mem : ∑ μ ∈ degLeFinset m (multiDeg ν),
        germFst n m (d μ - c μ) * germMonomialY μ ∈ idealY n m ^ (multiDeg ν + 1) := by
      have heq : (∑ μ ∈ degLeFinset m (multiDeg ν), germFst n m (d μ - c μ) * germMonomialY μ) =
          (φ - ∑ μ ∈ degLeFinset m (multiDeg ν), germFst n m (c μ) * germMonomialY μ) -
            (φ - ∑ μ ∈ degLeFinset m (multiDeg ν), germFst n m (d μ) * germMonomialY μ) := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
      rw [heq]
      exact Ideal.sub_mem _ hc_trunc hd
    exact sub_eq_zero.mp (yTaylor_unique hsub_mem ν (mem_degLeFinset.mpr le_rfl))
  have hsum_eq :
      (∑ ν ∈ degLeFinset m N, germFst n m (yTaylorCoeff φ ν) * germMonomialY ν) =
        ∑ ν ∈ degLeFinset m N, germFst n m (c ν) * germMonomialY ν :=
    Finset.sum_congr rfl fun ν hν ↦ by rw [hagree ν hν]
  rwa [hsum_eq]

/-! ### 4. Denef–van den Dries Germ Decomposition and Common Nonsingular Directions -/

/-- **Denef–van den Dries Germ Decomposition Lemma** (Denef–van den Dries 1988, §4.2):
Any nonzero real-analytic function `f (x, y)` at `(0, 0)` factors near `(0, 0)` as
`f (x, y) = ∑ k, a k x * u k (x, y)` with `K > 0`, `a k` analytic at `0`, `u k` analytic at
`(0, 0)`, such that for every `l : Fin K` and every `z : Fin K → ℝ` with `z l = 1`, the slice
`y ↦ ∑ k, z k * u k (0, y)` does not vanish identically near `0`. -/
theorem exists_denefDries_germ_decomp {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (0, 0))
    (hf0 : ¬ f =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ))] 0) :
    ∃ (K : ℕ) (_ : 0 < K) (a : Fin K → (Fin n → ℝ) → ℝ)
      (u : Fin K → (Fin n → ℝ) × (Fin m → ℝ) → ℝ),
      (∀ k, AnalyticAt ℝ (a k) 0) ∧
      (∀ k, AnalyticAt ℝ (u k) (0, 0)) ∧
      (∀ᶠ p in 𝓝 ((0 : Fin n → ℝ), (0 : Fin m → ℝ)),
        f p = ∑ k : Fin K, a k p.1 * u k p) ∧
      (∀ (l : Fin K) (z : Fin K → ℝ), z l = 1 →
        ¬ (fun y : Fin m → ℝ ↦ ∑ k : Fin K, z k * u k (0, y)) =ᶠ[𝓝 (0 : Fin m → ℝ)] 0) := by
  classical
  let φ : GermProd n m := TauCeti.analyticGerms.ofAnalyticAt f hf
  have hφ0 : φ ≠ 0 := fun h ↦ hf0 (ofAnalyticAt_eq_zero_iff.mp h)
  have _ : IsNoetherianRing (GermBase n) := analyticGerms_isNoetherianRing 0
  have _ : IsNoetherianRing (GermProd n m) := analyticGerms_prod_isNoetherianRing (0, 0)
  have _ : IsLocalRing (GermProd n m) := analyticGerms_isLocalRing (0, 0)
  let I : Ideal (GermBase n) := Ideal.span (Set.range (yTaylorCoeff φ))
  have hI_fg : I.FG := IsNoetherian.noetherian I
  obtain ⟨T, hT⟩ := hI_fg
  have hT_sub : ∀ t ∈ T, ∃ S_t : Finset (Fin m → ℕ),
      t ∈ Ideal.span ((yTaylorCoeff φ) '' (S_t : Set (Fin m → ℕ))) := fun t ht ↦ by
    have htI : t ∈ I := hT ▸ Ideal.subset_span (Finset.mem_coe.mpr ht)
    obtain ⟨c', hc'⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp htI
    refine ⟨c'.support, ?_⟩
    rw [← hc', Finsupp.sum]
    exact Ideal.sum_mem _ fun ν hν ↦
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ν, Finset.mem_coe.mpr hν, rfl⟩)
  choose S_t hS_t using hT_sub
  let S : Finset (Fin m → ℕ) := T.attach.biUnion fun t ↦ S_t t.1 t.2
  have hI_eq : I = Ideal.span ((yTaylorCoeff φ) '' (S : Set (Fin m → ℕ))) := by
    refine le_antisymm ?_ (Ideal.span_mono (Set.image_subset_range _ _))
    rw [← hT, Ideal.span_le]
    intro t ht
    refine Ideal.span_mono ?_ (hS_t t ht)
    exact Set.image_mono fun ν hν ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, hν⟩)
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hI_bot : I = ⊥ := by rw [hI_eq, hS_empty]; simp
    have hcoeff0 : ∀ ν, yTaylorCoeff φ ν = 0 := fun ν ↦
      Ideal.mem_bot.mp (hI_bot ▸ Ideal.subset_span ⟨ν, rfl⟩)
    have hφ_pow : ∀ k : ℕ, φ ∈ idealY n m ^ k := fun k ↦ by
      cases k with
      | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
      | succ k =>
        have hs := yTaylorCoeff_spec φ k
        simp only [hcoeff0, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] at hs
        exact hs
    have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (idealY n m) (idealY_le_maximal n m)
    exact hφ0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_iInf.mpr hφ_pow))
  let D : ℕ := S.sup multiDeg
  let R : GermProd n m :=
    φ - ∑ ν ∈ degLeFinset m D, germFst n m (yTaylorCoeff φ ν) * germMonomialY ν
  let L : Ideal (GermProd n m) := I.map (germFst n m) * idealY n m ^ (D + 1)
  have hR_in_L : R ∈ L := by
    have hR_mod : ∀ k : ℕ, R ∈ L + idealY n m ^ k := by
      intro k
      let N : ℕ := max D k
      have hDN : D ≤ N := le_max_left D k
      have hkN : k ≤ N + 1 := (le_max_right D k).trans (Nat.le_succ N)
      have hsub : degLeFinset m D ⊆ degLeFinset m N := fun ν hν ↦
        mem_degLeFinset.mpr ((mem_degLeFinset.mp hν).trans hDN)
      have hR_eq : R = (∑ ν ∈ degLeFinset m N \ degLeFinset m D,
            germFst n m (yTaylorCoeff φ ν) * germMonomialY ν) +
          (φ - ∑ ν ∈ degLeFinset m N, germFst n m (yTaylorCoeff φ ν) * germMonomialY ν) := by
        dsimp only [R]
        rw [← Finset.sum_sdiff hsub]; ring
      rw [hR_eq]
      refine Submodule.add_mem_sup ?_ (Ideal.pow_le_pow_right hkN (yTaylorCoeff_spec φ N))
      refine Ideal.sum_mem _ fun ν hν ↦ ?_
      have hgt : D + 1 ≤ multiDeg ν := by
        have hnot := (Finset.mem_sdiff.mp hν).2
        rw [mem_degLeFinset] at hnot
        omega
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨ν, rfl⟩))
        (germMonomialY_mem_idealY_pow hgt)
    have hq_mem : Ideal.Quotient.mk L R ∈
        (⨅ k : ℕ, idealY n m ^ k • (⊤ : Submodule (GermProd n m) (GermProd n m ⧸ L))) := by
      rw [Submodule.mem_iInf]
      intro k
      obtain ⟨l, hl, y, hy, hly⟩ := Submodule.mem_sup.mp (hR_mod k)
      rw [← hly, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hl, zero_add]
      have : Ideal.Quotient.mk L y = y • (1 : GermProd n m ⧸ L) := by
        change Ideal.Quotient.mk L y = Ideal.Quotient.mk L (y * 1)
        rw [mul_one]
      rw [this]
      exact Submodule.smul_mem_smul hy Submodule.mem_top
    have hkrull := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
      (M := GermProd n m ⧸ L) (idealY n m) (idealY_le_maximal n m)
    rw [hkrull, Submodule.mem_bot] at hq_mem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq_mem
  have hL_span : L = Ideal.span {x | ∃ ν ∈ S, ∃ r ∈ idealY n m ^ (D + 1),
      x = germFst n m (yTaylorCoeff φ ν) * r} := by
    have hImap : I.map (germFst n m) =
        Ideal.span ((fun ν ↦ germFst n m (yTaylorCoeff φ ν)) '' (S : Set (Fin m → ℕ))) := by
      rw [hI_eq, Ideal.map_span, ← Set.image_comp]; rfl
    have hJspan : idealY n m ^ (D + 1) =
        Ideal.span ((idealY n m ^ (D + 1) : Ideal (GermProd n m)) : Set (GermProd n m)) :=
      (Ideal.span_eq _).symm
    dsimp only [L]
    conv_lhs => rw [hImap, hJspan, Ideal.span_mul_span]
    congr 1; ext x
    constructor
    · rintro ⟨_, ⟨ν, hν, rfl⟩, r, hr, rfl⟩; exact ⟨ν, hν, r, hr, rfl⟩
    · rintro ⟨ν, hν, r, hr, rfl⟩; exact ⟨_, ⟨ν, hν, rfl⟩, r, hr, rfl⟩
  have hR_decomp : ∃ v : (Fin m → ℕ) → GermProd n m,
      (∀ ν ∈ S, v ν ∈ idealY n m ^ (D + 1)) ∧
      R = ∑ ν ∈ S, germFst n m (yTaylorCoeff φ ν) * v ν := by
    have hmem : R ∈ Ideal.span {x | ∃ ν ∈ S, ∃ r ∈ idealY n m ^ (D + 1),
        x = germFst n m (yTaylorCoeff φ ν) * r} := hL_span ▸ hR_in_L
    refine Submodule.span_induction (p := fun x _ ↦ ∃ v : (Fin m → ℕ) → GermProd n m,
      (∀ ν ∈ S, v ν ∈ idealY n m ^ (D + 1)) ∧
      x = ∑ ν ∈ S, germFst n m (yTaylorCoeff φ ν) * v ν) ?_ ?_ ?_ ?_ hmem
    · rintro x ⟨ν, hν, r, hr, rfl⟩
      refine ⟨fun μ ↦ if μ = ν then r else 0, fun μ _ ↦ by
        dsimp only
        split_ifs
        · exact hr
        · exact Ideal.zero_mem _, ?_⟩
      rw [Finset.sum_eq_single ν]
      · simp
      · intro μ _ hμν; simp [hμν]
      · intro hnot; exact (hnot hν).elim
    · exact ⟨fun _ ↦ 0, fun _ _ ↦ Ideal.zero_mem _, by simp⟩
    · rintro x y _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
      refine ⟨fun ν ↦ v₁ ν + v₂ ν, fun ν hν ↦ Ideal.add_mem _ (hv₁ ν hν) (hv₂ ν hν), ?_⟩
      simp only [mul_add, Finset.sum_add_distrib]
    · rintro a x _ ⟨v, hv, rfl⟩
      refine ⟨fun ν ↦ a * v ν, fun ν hν ↦ Ideal.mul_mem_left _ a (hv ν hν), ?_⟩
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ by ring
  obtain ⟨v, hv_mem, hR_eq⟩ := hR_decomp
  have hB : ∀ μ ∈ degLeFinset m D \ S, ∃ b : (Fin m → ℕ) → GermBase n,
      yTaylorCoeff φ μ = ∑ ν ∈ S, b ν * yTaylorCoeff φ ν := fun μ _ ↦ by
    have hμI : yTaylorCoeff φ μ ∈ Ideal.span ((yTaylorCoeff φ) '' (S : Set (Fin m → ℕ))) :=
      hI_eq ▸ Ideal.subset_span ⟨μ, rfl⟩
    obtain ⟨c, hc_supp, hc_eq⟩ :=
      (Finsupp.mem_span_image_iff_linearCombination (R := GermBase n)).mp hμI
    refine ⟨fun ν ↦ if ν ∈ S then c ν else 0, ?_⟩
    rw [← hc_eq, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (fun ν hν ↦ Finset.mem_coe.mp (hc_supp hν)) _
      (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun ν hν ↦ by simp [hν, smul_eq_mul]
  choose b hb using hB
  let u_germ : (Fin m → ℕ) → GermProd n m := fun ν ↦
    germMonomialY ν +
      (∑ μ ∈ (degLeFinset m D \ S).attach, germFst n m (b μ.1 μ.2 ν) * germMonomialY μ.1) + v ν
  have hS_sub : S ⊆ degLeFinset m D := fun ν hν ↦
    mem_degLeFinset.mpr (Finset.le_sup (f := multiDeg) hν)
  have hφ_decomp : φ = ∑ ν ∈ S, germFst n m (yTaylorCoeff φ ν) * u_germ ν := by
    have hphi : φ = (∑ ν ∈ degLeFinset m D, germFst n m (yTaylorCoeff φ ν) * germMonomialY ν) +
        R := by dsimp only [R]; ring
    have hlow : (∑ μ ∈ degLeFinset m D \ S, germFst n m (yTaylorCoeff φ μ) * germMonomialY μ) =
        ∑ ν ∈ S, germFst n m (yTaylorCoeff φ ν) *
          (∑ μ ∈ (degLeFinset m D \ S).attach, germFst n m (b μ.1 μ.2 ν) * germMonomialY μ.1) := by
      rw [← Finset.sum_attach (degLeFinset m D \ S)]
      have h1 : ∀ μ : {x // x ∈ degLeFinset m D \ S},
          germFst n m (yTaylorCoeff φ μ.1) * germMonomialY μ.1 =
            ∑ ν ∈ S, germFst n m (yTaylorCoeff φ ν) *
              (germFst n m (b μ.1 μ.2 ν) * germMonomialY μ.1) := fun μ ↦ by
        rw [hb μ.1 μ.2, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ ↦ by rw [map_mul]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ (Finset.mul_sum _ _ _).symm
    conv_lhs => rw [hphi, ← Finset.sum_sdiff hS_sub, hR_eq, hlow]
    simp only [u_germ, mul_add, Finset.sum_add_distrib]
    ring
  let eS : Fin S.card ≃ S := S.equivFin.symm
  have hK_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  choose a_fun ha_an ha_eq using fun k : Fin S.card ↦
    TauCeti.analyticGerms.exists_ofAnalyticAt (yTaylorCoeff φ (eS k).1)
  choose u_fun hu_an hu_eq using fun k : Fin S.card ↦
    TauCeti.analyticGerms.exists_ofAnalyticAt (u_germ (eS k).1)
  refine ⟨S.card, hK_pos, a_fun, u_fun, ha_an, hu_an, ?_, ?_⟩
  · have hsum_germ : φ = TauCeti.analyticGerms.ofAnalyticAt
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ ∑ k : Fin S.card, a_fun k p.1 * u_fun k p)
        (analyticAt_finset_sum' Finset.univ _ fun k _ ↦
          ((ha_an k).comp_of_eq analyticAt_fst rfl).mul (hu_an k)) := by
      rw [hφ_decomp, ← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
      have hterm : ∀ k : Fin S.card,
          germFst n m (yTaylorCoeff φ (eS k).1) * u_germ (eS k).1 =
            TauCeti.analyticGerms.ofAnalyticAt
              (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ a_fun k p.1 * u_fun k p)
              (((ha_an k).comp_of_eq analyticAt_fst rfl).mul (hu_an k)) := fun k ↦ by
        rw [← ha_eq k, ← hu_eq k, germFst, TauCeti.analyticGerms.pullback_ofAnalyticAt,
          ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        rfl
      simp_rw [hterm]
      exact finset_sum_ofAnalyticAt Finset.univ _ _
    exact TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp hsum_germ
  · intro l z hzl hvan
    let eval0 : GermProd n m →+* GermProd 0 m :=
      TauCeti.analyticGerms.pullback (fun p : (Fin 0 → ℝ) × (Fin m → ℝ) ↦ ((0 : Fin n → ℝ), p.2))
        (analyticAt_const.prod analyticAt_snd) rfl
    have heval0_fst : ∀ η : GermBase n, eval0 (germFst n m η) =
        germFst 0 m (TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ analyticGermsEval 0 η)
          analyticAt_const) := fun η ↦ by
      obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt η
      simp only [eval0, germFst, TauCeti.analyticGerms.pullback_ofAnalyticAt,
        analyticGermsEval_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
    have heval0_coord : ∀ j : Fin m, eval0 (germCoordY n m j) = germCoordY 0 m j := fun j ↦ by
      simp only [eval0, germCoordY, TauCeti.analyticGerms.pullback_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
    have heval0_mon : ∀ ν : Fin m → ℕ, eval0 (germMonomialY (n := n) ν) =
        germMonomialY (n := 0) ν := fun ν ↦ by
      simp only [germMonomialY, map_prod, map_pow, heval0_coord]
    have heval0_idealY : ∀ {k : ℕ} {x : GermProd n m}, x ∈ idealY n m ^ k →
        eval0 x ∈ idealY 0 m ^ k := by
      intro k x hx
      obtain ⟨ψ, rfl⟩ := exists_mem_idealY_pow_sum hx
      rw [map_sum]
      refine Ideal.sum_mem _ fun ν hν ↦ ?_
      rw [map_mul, heval0_mon]
      exact Ideal.mul_mem_left _ _ (germMonomialY_mem_idealY_pow (mem_degFinset.mp hν).ge)
    let coeff0 : (Fin m → ℕ) → ℝ := fun μ ↦
      if hμ : μ ∈ S then z (eS.symm ⟨μ, hμ⟩)
      else if hμ' : μ ∈ degLeFinset m D \ S then
        ∑ k : Fin S.card, z k * analyticGermsEval 0 (b μ hμ' (eS k).1)
      else 0
    have hcoeff_sum_mem :
        (∑ μ ∈ degLeFinset m D,
          germFst 0 m (TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ coeff0 μ) analyticAt_const) *
            germMonomialY (n := 0) μ) ∈ idealY 0 m ^ (D + 1) := by
      let z_germ : Fin S.card → GermProd 0 m := fun k ↦
        germFst 0 m (TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ z k) analyticAt_const)
      have hvan0 : ∑ k : Fin S.card, z_germ k * eval0 (u_germ (eS k).1) = 0 := by
        have hterm : ∀ k : Fin S.card,
            z_germ k * eval0 (u_germ (eS k).1) =
              TauCeti.analyticGerms.ofAnalyticAt
                (fun p : (Fin 0 → ℝ) × (Fin m → ℝ) ↦ z k * u_fun k (0, p.2))
                (analyticAt_const.mul ((hu_an k).comp_of_eq (analyticAt_const.prod analyticAt_snd)
                  rfl)) := fun k ↦ by
          rw [← hu_eq k]
          simp only [z_germ, germFst, eval0, TauCeti.analyticGerms.pullback_ofAnalyticAt,
            ← TauCeti.analyticGerms.ofAnalyticAt_mul]
          rfl
        have hsum_eq : (∑ k : Fin S.card, z_germ k * eval0 (u_germ (eS k).1)) =
            TauCeti.analyticGerms.ofAnalyticAt
              (fun p : (Fin 0 → ℝ) × (Fin m → ℝ) ↦ ∑ k : Fin S.card, z k * u_fun k (0, p.2))
              (analyticAt_finset_sum' Finset.univ _ fun k _ ↦
                analyticAt_const.mul ((hu_an k).comp_of_eq (analyticAt_const.prod analyticAt_snd)
                  rfl)) := by
          simp_rw [hterm]
          exact finset_sum_ofAnalyticAt Finset.univ _ _
        rw [hsum_eq, ofAnalyticAt_eq_zero_iff]
        exact (continuous_snd.tendsto ((0 : Fin 0 → ℝ), (0 : Fin m → ℝ))).eventually hvan
      have hdecomp_eval :
          (∑ μ ∈ degLeFinset m D,
            germFst 0 m (TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ coeff0 μ) analyticAt_const) *
              germMonomialY (n := 0) μ) =
          (∑ k : Fin S.card, z_germ k * eval0 (u_germ (eS k).1)) -
            ∑ k : Fin S.card, z_germ k * eval0 (v (eS k).1) := by
        rw [← Finset.sum_sdiff hS_sub]
        have hpartS :
            (∑ μ ∈ S,
              germFst 0 m (TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ coeff0 μ) analyticAt_const) *
                germMonomialY (n := 0) μ) =
            ∑ k : Fin S.card, z_germ k * germMonomialY (n := 0) (eS k).1 := by
          rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hc : coeff0 (eS k).1 = z k := by simp [coeff0, (eS k).2]
          simp only [hc, z_germ]
        have hpartDiff :
            (∑ μ ∈ degLeFinset m D \ S,
              germFst 0 m (TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ coeff0 μ) analyticAt_const) *
                germMonomialY (n := 0) μ) =
            ∑ k : Fin S.card, z_germ k *
              (∑ μ ∈ (degLeFinset m D \ S).attach,
                eval0 (germFst n m (b μ.1 μ.2 (eS k).1)) * germMonomialY (n := 0) μ.1) := by
          rw [← Finset.sum_attach (degLeFinset m D \ S)]
          have h1 : ∀ μ : {x // x ∈ degLeFinset m D \ S},
              germFst 0 m (TauCeti.analyticGerms.ofAnalyticAt
                  (fun _ ↦ coeff0 μ.1) analyticAt_const) *
                germMonomialY (n := 0) μ.1 =
              ∑ k : Fin S.card, z_germ k *
                (eval0 (germFst n m (b μ.1 μ.2 (eS k).1)) * germMonomialY (n := 0) μ.1) := by
            intro μ
            have hnotS : μ.1 ∉ S := (Finset.mem_sdiff.mp μ.2).2
            have hc : coeff0 μ.1 =
                ∑ k : Fin S.card, z k * analyticGermsEval 0 (b μ.1 μ.2 (eS k).1) := by
              dsimp only [coeff0]
              rw [dite_eq_right hnotS, dite_eq_left μ.2]
            have hconst_sum : TauCeti.analyticGerms.ofAnalyticAt (a := (0 : Fin 0 → ℝ))
                (fun _ ↦ coeff0 μ.1) analyticAt_const =
                ∑ k : Fin S.card,
                  TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ z k) analyticAt_const *
                  TauCeti.analyticGerms.ofAnalyticAt
                    (fun _ ↦ analyticGermsEval 0 (b μ.1 μ.2 (eS k).1)) analyticAt_const := by
              rw [hc]
              have htk : ∀ k : Fin S.card,
                  TauCeti.analyticGerms.ofAnalyticAt (a := (0 : Fin 0 → ℝ))
                      (fun _ ↦ z k) analyticAt_const *
                    TauCeti.analyticGerms.ofAnalyticAt (a := (0 : Fin 0 → ℝ))
                      (fun _ ↦ analyticGermsEval 0 (b μ.1 μ.2 (eS k).1)) analyticAt_const =
                    TauCeti.analyticGerms.ofAnalyticAt (a := (0 : Fin 0 → ℝ))
                      (fun _ ↦ z k * analyticGermsEval 0 (b μ.1 μ.2 (eS k).1)) analyticAt_const :=
                fun k ↦ (TauCeti.analyticGerms.ofAnalyticAt_mul _ _ _ _).symm
              simp_rw [htk]
              exact (finset_sum_ofAnalyticAt Finset.univ _ _).symm
            rw [hconst_sum, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, heval0_fst]
            dsimp only [z_germ]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hpartS, hpartDiff]
        have hu_eval : ∀ k : Fin S.card,
            eval0 (u_germ (eS k).1) =
              germMonomialY (n := 0) (eS k).1 +
                (∑ μ ∈ (degLeFinset m D \ S).attach,
                  eval0 (germFst n m (b μ.1 μ.2 (eS k).1)) * germMonomialY (n := 0) μ.1) +
                eval0 (v (eS k).1) := fun k ↦ by
          dsimp only [u_germ]
          simp only [map_add, map_sum, map_mul, heval0_mon]
        simp_rw [hu_eval, mul_add, Finset.sum_add_distrib]
        ring
      rw [hdecomp_eval, hvan0, zero_sub]
      exact Submodule.neg_mem _ (Ideal.sum_mem _ fun k _ ↦
        Ideal.mul_mem_left _ _ (heval0_idealY (hv_mem (eS k).1 (eS k).2)))
    have hcoeff_l := yTaylor_unique hcoeff_sum_mem (eS l).1 (hS_sub (eS l).2)
    have h1 : coeff0 (eS l).1 = 0 := by
      simpa using congrArg (analyticGermsEval (0 : Fin 0 → ℝ)) hcoeff_l
    have h2 : coeff0 (eS l).1 = 1 := by simp [coeff0, (eS l).2, hzl]
    linarith

/-- **Common nonsingular direction** for a finite family of nonzero real-analytic functions at `0`
on `Fin (m + 1) → ℝ`: there is a continuous linear automorphism `A` making every vertical slice
`t ↦ h α (A (Fin.snoc 0 t))` have finite analytic order at `0`. -/
theorem exists_common_nonsingular_equiv {m : ℕ} {ι : Type*} [Finite ι]
    {h : ι → (Fin (m + 1) → ℝ) → ℝ} (hh : ∀ α, AnalyticAt ℝ (h α) 0)
    (hh0 : ∀ α, ¬ h α =ᶠ[𝓝 (0 : Fin (m + 1) → ℝ)] 0) :
    ∃ A : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ),
      ∀ α, ∃ d : ℕ, analyticOrderAt (fun t : ℝ ↦ h α (A (Fin.snoc 0 t))) 0 = d := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : IsDomain (TauCeti.analyticGerms ℝ (0 : Fin (m + 1) → ℝ)) := analyticGerms_isDomain 0
  let H : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ ∏ α : ι, h α y
  have hH_an : AnalyticAt ℝ H 0 := analyticAt_finset_prod' Finset.univ h fun α _ ↦ hh α
  have hH_ne : ¬ H =ᶠ[𝓝 (0 : Fin (m + 1) → ℝ)] 0 := by
    intro h0
    have hprod0 : (∏ α : ι, TauCeti.analyticGerms.ofAnalyticAt (h α) (hh α)) = 0 := by
      rw [finset_prod_ofAnalyticAt Finset.univ h hh]
      exact ofAnalyticAt_eq_zero_iff.mpr h0
    obtain ⟨α, _, hα0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact hh0 α (ofAnalyticAt_eq_zero_iff.mp hα0)
  let e := finSuccEquivProd m
  have hHe_an : AnalyticAt ℝ (H ∘ e.symm) (0, 0) :=
    hH_an.comp_of_eq (e.symm.analyticAt (0, 0)) (map_zero e.symm)
  have hHe_ne : ¬ (H ∘ e.symm) =ᶠ[𝓝 ((0 : Fin m → ℝ), (0 : ℝ))] 0 := fun h0 ↦
    hH_ne (by
      have ht : Tendsto e (𝓝 (0 : Fin (m + 1) → ℝ)) (𝓝 ((0 : Fin m → ℝ), (0 : ℝ))) := by
        simpa only [map_zero, Prod.zero_eq_mk] using e.continuous.tendsto 0
      filter_upwards [ht.eventually h0] with y hy
      simpa [e.symm_apply_apply] using hy)
  obtain ⟨L, q, hLq, hord⟩ := hHe_an.exists_continuousLinearEquiv_analyticOrderAt_ne_top hHe_ne
  have hq0 : q = (0, 0) := L.injective (hLq.trans (map_zero L).symm)
  subst hq0
  let A : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := e.trans (L.trans e.symm)
  refine ⟨A, fun α ↦ ?_⟩
  have hslice_ne : analyticOrderAt (fun t : ℝ ↦ h α (A (Fin.snoc 0 t))) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro hα_van
    apply hord
    rw [analyticOrderAt_eq_top]
    filter_upwards [hα_van] with t ht
    have hAt : e.symm (L (0, t)) = A (Fin.snoc 0 t) := by
      have he_snoc : e (Fin.snoc (0 : Fin m → ℝ) t) = (0, t) :=
        Prod.ext (by simp [e, finSuccEquivProd]) (by simp [e, finSuccEquivProd])
      simp [A, he_snoc]
    change (∏ β : ι, h β (e.symm (L (0, t)))) = 0
    rw [hAt]
    exact Finset.prod_eq_zero (Finset.mem_univ α) ht
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hslice_ne
  exact ⟨d, hd.symm⟩

end ParametricHadamard

end Real
