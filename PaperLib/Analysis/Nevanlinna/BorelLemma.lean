module

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Meromorphic.Derivation
public import TauCeti.RingTheory.Derivation.Wronskian.Basic

import PaperLib.Analysis.Complex.HadamardQuotient
import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Meromorphic.Order

/-!
# Borel's Exponential Sum Linear Independence Theorem

This module establishes Borel's theorem on the linear independence of exponentials of entire
functions of arbitrary (finite or infinite) Nevanlinna order over rings of entire coefficients of
strictly smaller Nevanlinna order, together with its canonical polynomial-exponential and
linear-exponential corollaries and sharpness witnesses:

1. **Differential kernel of punctured meromorphic germs** (`eq_algebraMap_of_derivation_eq_zero`):
   the kernel of `TauCeti.meromorphicGerms.derivation` at any `a : ℂ` consists precisely of
   constant germs, enabling Wronskian detection of `ℂ`-linear independence.
2. **Logarithmic-derivative pole multiplicity and counting bounds**
   (`poleMultiplicity_iteratedDeriv_div_le`, `logCounting_iteratedDeriv_div_le`): for any
   meromorphic `u`, `z ↦ iteratedDeriv i u z / u z` has pole multiplicity at most `i` at every
   point and vanishes wherever `u` is analytic and nonzero, yielding linear counting bounds in
   terms of the zero divisors of numerator and denominator.
3. **Borel's exponential sum theorems** (`borel_sum_eq_zero`,
   `borel_homogeneous_sum_eq_zero_of_nevanlinnaOrder_sub_lt`, `borel_homogeneous_sum_eq_zero`):
   by strong induction on the number of exponential terms, any linear relation among `exp ∘ g_j`
   with entire coefficients `f_j` of strictly smaller Nevanlinna order than every `exp ∘ g_k`
   and every ratio `exp ∘ (g_h - g_k)` (`h ≠ k`) forces all `f_j = 0`.
4. **Polynomial-exponential corollaries and sharpness** (`nevanlinnaOrder_cexp_polynomial_eval`,
   `cexp_polynomial_eq_cexp_polynomial_iff`, `sum_cexp_polynomial_eq_zero_of_order_lt_one`,
   `sum_cexp_polynomial_eq_zero_iff`, `sum_cexp_linear_eq_zero_iff`,
   `sum_const_mul_cexp_eq_zero_iff`), plus explicit counterexamples showing that both the
   non-constant difference degree condition `1 ≤ (P i - P j).natDegree` and the strict order
   inequality `<` are sharp.

## Main declarations

* `ValueDistribution.eq_algebraMap_of_derivation_eq_zero`
* `ValueDistribution.poleMultiplicity_iteratedDeriv_div_le`,
  `ValueDistribution.logCounting_iteratedDeriv_div_le`
* `ValueDistribution.borel_sum_eq_zero`,
  `ValueDistribution.borel_homogeneous_sum_eq_zero_of_nevanlinnaOrder_sub_lt`,
  `ValueDistribution.borel_homogeneous_sum_eq_zero`
* `ValueDistribution.nevanlinnaOrder_cexp_polynomial_eval`,
  `ValueDistribution.cexp_polynomial_eq_cexp_polynomial_iff`,
  `ValueDistribution.sum_cexp_polynomial_eq_zero_of_order_lt_one`,
  `ValueDistribution.sum_cexp_polynomial_eq_zero_iff`,
  `ValueDistribution.sum_cexp_linear_eq_zero_iff`,
  `ValueDistribution.sum_const_mul_cexp_eq_zero_iff`,
  `ValueDistribution.cexp_linear_independent_pair`,
  `ValueDistribution.exists_cexp_polynomial_sum_eq_zero_of_diff_natDegree_zero`,
  `ValueDistribution.exists_sum_eq_zero_of_nevanlinnaOrder_eq`
-/

public section

open Asymptotics Bornology Filter Function MeasureTheory MeromorphicOn Metric Polynomial Real
  Set Topology
open scoped ENNReal NNReal

namespace ValueDistribution

/-! ### Section 1: Differential Kernel of Punctured Meromorphic Germs and Wronskians -/

section GermKernel

/-- Every punctured meromorphic germ in `TauCeti.meromorphicGerms ℂ a` killed by
`TauCeti.meromorphicGerms.derivation` is the germ of a constant function. -/
theorem eq_algebraMap_of_derivation_eq_zero {a : ℂ} {y : TauCeti.meromorphicGerms ℂ a}
    (hy : TauCeti.meromorphicGerms.derivation y = 0) :
    ∃ c : ℂ, algebraMap ℂ (TauCeti.meromorphicGerms ℂ a) c = y := by
  obtain ⟨f, hf, rfl⟩ := TauCeti.meromorphicGerms.exists_mk y
  rw [TauCeti.meromorphicGerms.derivation_mk, ← TauCeti.meromorphicGerms.mk_zero,
    TauCeti.meromorphicGerms.mk_eq_mk_iff] at hy
  by_cases htop : meromorphicOrderAt f a = ⊤
  · refine ⟨0, ?_⟩
    rw [← TauCeti.meromorphicGerms.mk_const, TauCeti.meromorphicGerms.mk_eq_mk_iff]
    exact EventuallyEq.symm (meromorphicOrderAt_eq_top_iff.mp htop)
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hn0 : n = 0 := by
      by_contra hne
      have hderiv_ord : meromorphicOrderAt (deriv f) a = ↑(n - 1) :=
        meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hne) hn.symm
      have hderiv_top : meromorphicOrderAt (deriv f) a = ⊤ :=
        meromorphicOrderAt_eq_top_iff.mpr hy
      rw [hderiv_top] at hderiv_ord
      exact WithTop.top_ne_coe hderiv_ord
    subst hn0
    obtain ⟨g, hg_an, _, hfg⟩ :=
      (meromorphicOrderAt_eq_int_iff (n := 0) hf).1 (by simpa using hn.symm)
    have hfg' : f =ᶠ[𝓝[≠] a] g := by filter_upwards [hfg] with z hz; simpa using hz
    have hdg_ne' : deriv g =ᶠ[𝓝[≠] a] fun _ ↦ (0 : ℂ) :=
      (Filter.EventuallyEq.nhdsNE_deriv hfg').symm.trans hy
    have hdg_nhds : deriv g =ᶠ[𝓝 a] fun _ ↦ (0 : ℂ) :=
      (hg_an.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        continuousAt_const).mp hdg_ne'
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hg_an.eventually_analyticAt.and hdg_nhds)
    obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball a r).isPreconnected
      (fun z hz ↦ (hr_ball z hz).1.differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hr_ball z hz).2)
    refine ⟨c, ?_⟩
    rw [← TauCeti.meromorphicGerms.mk_const, TauCeti.meromorphicGerms.mk_eq_mk_iff]
    have hgc : g =ᶠ[𝓝[≠] a] fun _ ↦ c := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr_pos))] with z hz
      exact hc z hz
    exact (hfg'.trans hgc).symm

private lemma meromorphicAt_iteratedDeriv {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a) (k : ℕ) :
    MeromorphicAt (iteratedDeriv k f) a := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterated_deriv

private lemma iterate_derivation_mk {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a) (k : ℕ) :
    (TauCeti.meromorphicGerms.derivation :
        TauCeti.meromorphicGerms ℂ a → TauCeti.meromorphicGerms ℂ a)^[k]
      (TauCeti.meromorphicGerms.mk f hf) =
      TauCeti.meromorphicGerms.mk (iteratedDeriv k f) (meromorphicAt_iteratedDeriv hf k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, TauCeti.meromorphicGerms.derivation_mk]
    congr 1
    exact (iteratedDeriv_succ (f := f) (n := k)).symm

private lemma meromorphic_matrix_det {n : ℕ} {M : Fin n → Fin n → ℂ → ℂ}
    (hM : ∀ i j, Meromorphic (M i j)) :
    Meromorphic (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) := by
  intro z
  have hdet : (fun w ↦ (Matrix.of fun i j ↦ M i j w).det) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i w := by
    ext w
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply]
  rw [hdet]
  exact MeromorphicAt.fun_sum fun σ _ ↦
    (MeromorphicAt.const _ z).mul (MeromorphicAt.fun_prod fun i _ ↦ hM (σ i) i z)

private noncomputable def germCoeRingHom (a : ℂ) : (ℂ → ℂ) →+* Germ (𝓝[≠] a) ℂ where
  toFun f := (f : Germ (𝓝[≠] a) ℂ)
  map_one' := Germ.coe_one
  map_mul' := Germ.coe_mul
  map_zero' := Germ.coe_zero
  map_add' := Germ.coe_add

private lemma mk_matrix_det {n : ℕ} {M : Fin n → Fin n → ℂ → ℂ} {a : ℂ}
    (hM : ∀ i j, MeromorphicAt (M i j) a)
    (hdet : MeromorphicAt (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) a) :
    TauCeti.meromorphicGerms.mk (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) hdet =
      (Matrix.of fun i j ↦ TauCeti.meromorphicGerms.mk (M i j) (hM i j)).det := by
  apply Subtype.ext
  have hfun : (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) =
      (Matrix.of fun i j ↦ M i j).det := by
    ext z
    exact (RingHom.map_det (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) (Matrix.of fun i j ↦ M i j)).symm
  have h1 : ((TauCeti.meromorphicGerms.mk (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) hdet :
      TauCeti.meromorphicGerms ℂ a) : Germ (𝓝[≠] a) ℂ) =
      ((germCoeRingHom a).mapMatrix (Matrix.of fun i j ↦ M i j)).det := by
    rw [TauCeti.meromorphicGerms.coe_mk, hfun]
    exact RingHom.map_det (germCoeRingHom a) (Matrix.of fun i j ↦ M i j)
  have h2 : (((Matrix.of fun i j ↦ TauCeti.meromorphicGerms.mk (M i j) (hM i j)).det :
      TauCeti.meromorphicGerms ℂ a) : Germ (𝓝[≠] a) ℂ) =
      ((TauCeti.meromorphicGerms ℂ a).subtype.mapMatrix
        (Matrix.of fun i j ↦ TauCeti.meromorphicGerms.mk (M i j) (hM i j))).det :=
    RingHom.map_det (TauCeti.meromorphicGerms ℂ a).subtype _
  have hmat : (germCoeRingHom a).mapMatrix (Matrix.of fun i j ↦ M i j) =
      (TauCeti.meromorphicGerms ℂ a).subtype.mapMatrix
        (Matrix.of fun i j ↦ TauCeti.meromorphicGerms.mk (M i j) (hM i j)) := by
    ext i j
    simp [germCoeRingHom, TauCeti.meromorphicGerms.coe_mk]
  rw [h1, h2, hmat]

private lemma wronskian_ne_zero_codiscrete {n : ℕ} {u : Fin n → ℂ → ℂ}
    (hu : ∀ j, Meromorphic (u j))
    (hlin : LinearIndependent ℂ (fun j ↦ TauCeti.meromorphicGerms.mk (u j) (hu j 0))) :
    ∀ᶠ z in codiscrete ℂ,
      (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (u j) z).det ≠ 0 := by
  let W : ℂ → ℂ := fun z ↦ (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (u j) z).det
  have hW_mero : Meromorphic W :=
    meromorphic_matrix_det fun i j ↦ meromorphic_iteratedDeriv (hu j) i.val
  have hW_germ : TauCeti.meromorphicGerms.mk W (hW_mero 0) ≠ 0 := by
    have hmk := mk_matrix_det (M := fun (i j : Fin n) z ↦ iteratedDeriv i.val (u j) z)
      (fun i j ↦ meromorphicAt_iteratedDeriv (hu j 0) i.val) (hW_mero 0)
    have hwr : TauCeti.meromorphicGerms.derivation.wronskian
        (fun j ↦ TauCeti.meromorphicGerms.mk (u j) (hu j 0)) =
        TauCeti.meromorphicGerms.mk W (hW_mero 0) := by
      rw [Derivation.wronskian_def, hmk]
      congr 1; funext i j; exact iterate_derivation_mk (hu j 0) i.val
    rw [← hwr]
    exact TauCeti.meromorphicGerms.derivation.wronskian_ne_zero_of_linearIndependent
      (fun _ hy ↦ eq_algebraMap_of_derivation_eq_zero hy) hlin
  have hW_nhds : ∀ᶠ z in 𝓝[≠] 0, W z ≠ 0 := by
    rw [← (hW_mero 0).germ_ne_zero_iff, ← TauCeti.meromorphicGerms.coe_mk W (hW_mero 0)]
    intro hcoe
    exact hW_germ (Subtype.ext (hcoe.trans (TauCeti.meromorphicGerms ℂ 0).coe_zero.symm))
  have hW_ord : ∀ z : ℂ, meromorphicOrderAt W z ≠ ⊤ := fun z htop ↦ by
    have hW0 : W =ᶠ[codiscrete ℂ] 0 :=
      hW_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
    have hW0' : W =ᶠ[𝓝[≠] 0] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hW0 0
    exact (hW_nhds.and hW0').exists.elim fun w ⟨hne, h0⟩ ↦ hne h0
  exact hW_mero.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hW_ord z

end GermKernel

/-! ### Section 2: Pole Multiplicity and Counting Bounds for Logarithmic Derivatives -/

section PoleMultiplicity

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ℕ) :
    AnalyticAt ℂ (iteratedDeriv i f) z := by
  induction i with
  | zero => simpa using hf
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma eventuallyEq_nhdsNE_iteratedDeriv {f g : ℂ → ℂ} {z : ℂ}
    (hfg : f =ᶠ[𝓝[≠] z] g) (i : ℕ) :
    iteratedDeriv i f =ᶠ[𝓝[≠] z] iteratedDeriv i g := by
  induction i with
  | zero => simpa using hfg
  | succ i ih => rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact ih.nhdsNE_deriv

private lemma poleMultiplicity_eq_zero_of_codiscrete_zero {f : ℂ → ℂ}
    (hf : f =ᶠ[codiscrete ℂ] 0) (z : ℂ) : poleMultiplicity f z = 0 := by
  have hdiv : divisor f univ = divisor (0 : ℂ → ℂ) univ :=
    divisor_congr_codiscreteWithin hf isOpen_univ
  simp [poleMultiplicity_def, hdiv]

private lemma poleMultiplicity_le_of_meromorphicOrderAt_ge_neg {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} {i : ℕ} (hle : -(i : WithTop ℤ) ≤ meromorphicOrderAt f z) :
    poleMultiplicity f z ≤ i := by
  rw [poleMultiplicity_def, hf.meromorphicOn.divisor_apply (mem_univ z)]
  cases hord : meromorphicOrderAt f z with
  | top => simp
  | coe k =>
    rw [hord] at hle
    have hk : -(i : ℤ) ≤ k := by
      exact_mod_cast (show ((-(i : ℤ) : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ) from hle)
    simp only [WithTop.untop₀_coe]; omega

/-- For any meromorphic function `u : ℂ → ℂ`, `i : ℕ`, and `z : ℂ`, the pole multiplicity of the
`i`-th logarithmic derivative `w ↦ iteratedDeriv i u w / u w` at `z` is at most `i`, and vanishes
whenever `u` is analytic and nonzero at `z`. -/
theorem poleMultiplicity_iteratedDeriv_div_le {u : ℂ → ℂ} (hu : Meromorphic u) (i : ℕ) (z : ℂ) :
    poleMultiplicity (fun w ↦ iteratedDeriv i u w / u w) z ≤ i ∧
      (AnalyticAt ℂ u z → u z ≠ 0 →
        poleMultiplicity (fun w ↦ iteratedDeriv i u w / u w) z = 0) := by
  let L : ℂ → ℂ := fun w ↦ iteratedDeriv i u w / u w
  refine ⟨?_, fun huz_an huz_ne ↦ poleMultiplicity_eq_zero_of_analyticAt
    ((analyticAt_iteratedDeriv huz_an i).div huz_an huz_ne)⟩
  by_cases htop : meromorphicOrderAt u z = ⊤
  · have hu0 : u =ᶠ[codiscrete ℂ] 0 :=
      hu.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
    have hL0 : L =ᶠ[codiscrete ℂ] 0 := hu0.mono fun w hw ↦ by simp [L, hw]
    rw [poleMultiplicity_eq_zero_of_codiscrete_zero hL0 z]; exact Nat.zero_le i
  · have hL_mero : Meromorphic L := (meromorphic_iteratedDeriv hu i).div hu
    refine poleMultiplicity_le_of_meromorphicOrderAt_ge_neg hL_mero ?_
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    change -(i : WithTop ℤ) ≤ meromorphicOrderAt (iteratedDeriv i u / u) z
    rw [meromorphicOrderAt_div (meromorphic_iteratedDeriv hu i z) (hu z), ← hn]
    rcases lt_or_ge n 0 with hn_neg | hn_nn
    · have hderiv_ord : ∀ j : ℕ, meromorphicOrderAt (iteratedDeriv j u) z =
          ((n - (j : ℤ) : ℤ) : WithTop ℤ) := fun j ↦ by
        induction j with
        | zero => simpa using hn.symm
        | succ j ih =>
          rw [iteratedDeriv_succ]
          have hj_ne : ((n - (j : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          refine (meromorphicOrderAt_deriv_eq_sub_one hj_ne ih).trans ?_
          congr 1; omega
      rw [hderiv_ord i, sub_eq_add_neg]
      change ((-(i : ℤ) : ℤ) : WithTop ℤ) ≤
        ((n - (i : ℤ) : ℤ) : WithTop ℤ) + ((-(n : ℤ) : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · lift n to ℕ using hn_nn with m
      obtain ⟨g, hg_an, hg_ne, hfg⟩ :=
        (meromorphicOrderAt_eq_int_iff (n := (m : ℤ)) (hu z)).1 hn.symm
      let h : ℂ → ℂ := fun w ↦ (w - z) ^ m * g w
      have hh_an : AnalyticAt ℂ h z := by fun_prop
      have huh : u =ᶠ[𝓝[≠] z] h := by
        filter_upwards [hfg] with w hw
        simpa [h, zpow_natCast, smul_eq_mul] using hw
      have hderiv_congr : meromorphicOrderAt (iteratedDeriv i u) z =
          meromorphicOrderAt (iteratedDeriv i h) z :=
        meromorphicOrderAt_congr (eventuallyEq_nhdsNE_iteratedDeriv huh i)
      rw [hderiv_congr, (analyticAt_iteratedDeriv hh_an i).meromorphicOrderAt_eq]
      rcases le_or_gt m i with hmi | him
      · cases hord : analyticOrderAt (iteratedDeriv i h) z with
        | top => simp [ENat.map_top]
        | coe k =>
          rw [ENat.map_natCast, sub_eq_add_neg]
          change ((-(i : ℤ) : ℤ) : WithTop ℤ) ≤
            ((k : ℤ) : WithTop ℤ) + ((-(m : ℤ) : ℤ) : WithTop ℤ)
          rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
      · have hh_ord : (m : ℕ∞) = analyticOrderAt h z :=
          ((AnalyticAt.analyticOrderAt_eq_natCast hh_an).2
            ⟨g, hg_an, hg_ne, EventuallyEq.rfl⟩).symm
        have hiter_ord : analyticOrderAt (iteratedDeriv i h) z = ((m - i : ℕ) : ℕ∞) := by
          rw [iteratedDeriv_eq_iterate]
          exact analyticOrderAt_iterated_deriv hh_ord him.le
        rw [hiter_ord, ENat.map_natCast, sub_eq_add_neg]
        change ((-(i : ℤ) : ℤ) : WithTop ℤ) ≤
          (((m - i : ℕ) : ℤ) : WithTop ℤ) + ((-(m : ℤ) : ℤ) : WithTop ℤ)
        rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega

private lemma one_le_zeroMultiplicity_of_eq_zero {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (hne : h ≠ 0) {z : ℂ} (hz : h z = 0) : 1 ≤ zeroMultiplicity h z := by
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
  have han : AnalyticOnNhd ℂ h univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hord_ntop : meromorphicOrderAt h z ≠ ⊤ :=
    han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨w, mem_univ w, hw⟩ (mem_univ z)
  have ha_ntop : analyticOrderAt h z ≠ ⊤ := by
    intro htop
    rw [(hd.analyticAt z).meromorphicOrderAt_eq, htop, ENat.map_top] at hord_ntop
    exact hord_ntop rfl
  have ha_ne0 : analyticOrderAt h z ≠ 0 := (hd.analyticAt z).analyticOrderAt_ne_zero.mpr hz
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ha_ntop
  have hk0 : k ≠ 0 := by rintro rfl; exact ha_ne0 hk.symm
  have hdiv : divisor h univ z = (meromorphicOrderAt h z).untop₀ :=
    han.meromorphicOn.divisor_apply (mem_univ z)
  have hord_eq : meromorphicOrderAt h z = ((k : ℤ) : WithTop ℤ) := by
    rw [(hd.analyticAt z).meromorphicOrderAt_eq, ← hk]
    rfl
  rw [zeroMultiplicity_def, hdiv, hord_eq, WithTop.untop₀_coe, Int.toNat_natCast]
  exact Nat.pos_of_ne_zero hk0

/-- For nonzero entire functions `f, fₙ : ℂ → ℂ`, an entire function `g : ℂ → ℂ`, and
`u z := f z * Complex.exp (g z) / fₙ z`, the pole counting function of
`z ↦ iteratedDeriv i u z / u z` is bounded by `i * (logCounting f 0 r + logCounting fₙ 0 r)`
for all `1 ≤ r`. -/
theorem logCounting_iteratedDeriv_div_le {f fₙ g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0)
    (hfn : Differentiable ℂ fₙ) (hfn0 : fₙ ≠ 0)
    (hg : Differentiable ℂ g) (i : ℕ) {r : ℝ} (hr1 : 1 ≤ r) :
    logCounting (fun z ↦ iteratedDeriv i (fun w ↦ f w * Complex.exp (g w) / fₙ w) z /
        (f z * Complex.exp (g z) / fₙ z)) ⊤ r ≤
      i * (logCounting f 0 r + logCounting fₙ 0 r) := by
  let u : ℂ → ℂ := fun w ↦ f w * Complex.exp (g w) / fₙ w
  let L : ℂ → ℂ := fun z ↦ iteratedDeriv i u z / u z
  have hu_mero : Meromorphic u := fun z ↦
    ((hf.analyticAt z).meromorphicAt.mul
      ((Complex.differentiable_exp.comp hg).analyticAt z).meromorphicAt).div
      (hfn.analyticAt z).meromorphicAt
  have hpt : ∀ z : ℂ,
      poleMultiplicity L z ≤ i * (zeroMultiplicity f z + zeroMultiplicity fₙ z) := by
    intro z
    obtain ⟨hle, hzero⟩ := poleMultiplicity_iteratedDeriv_div_le hu_mero i z
    by_cases hfz : f z = 0
    · have h1 : 1 ≤ zeroMultiplicity f z + zeroMultiplicity fₙ z :=
        le_add_of_le_of_nonneg (one_le_zeroMultiplicity_of_eq_zero hf hf0 hfz) (Nat.zero_le _)
      exact hle.trans (by simpa using Nat.mul_le_mul_left i h1)
    · by_cases hfnz : fₙ z = 0
      · have h1 : 1 ≤ zeroMultiplicity f z + zeroMultiplicity fₙ z :=
          le_add_of_nonneg_of_le (Nat.zero_le _) (one_le_zeroMultiplicity_of_eq_zero hfn hfn0 hfnz)
        exact hle.trans (by simpa using Nat.mul_le_mul_left i h1)
      · have hu_an : AnalyticAt ℂ u z :=
          ((hf.analyticAt z).mul ((Complex.differentiable_exp.comp hg).analyticAt z)).div
            (hfn.analyticAt z) hfnz
        have hu_ne : u z ≠ 0 := div_ne_zero (mul_ne_zero hfz (Complex.exp_ne_zero _)) hfnz
        rw [hzero hu_an hu_ne]
        exact Nat.zero_le _
  have hdiv_le : (divisor L univ)⁻ ≤ i • ((divisor f univ)⁺ + (divisor fₙ univ)⁺) := by
    intro z
    change max (-divisor L univ z) 0 ≤
      (i : ℤ) * (max (divisor f univ z) 0 + max (divisor fₙ univ z) 0)
    rw [← Int.ofNat_toNat, ← Int.ofNat_toNat, ← Int.ofNat_toNat]
    exact_mod_cast hpt z
  have hcount := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
  rw [map_nsmul, map_add] at hcount
  simpa only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, ← logCounting_top, ← logCounting_zero]
    using hcount

private lemma logCounting_zero_le_characteristic_add {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (r : ℝ) :
    logCounting h 0 r ≤
      characteristic h ⊤ r + max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖| := by
  have hm : Meromorphic h := fun z ↦ (hd.analyticAt z).meromorphicAt
  have h1 : logCounting h 0 r ≤ characteristic h⁻¹ ⊤ r := by
    rw [← logCounting_inv]
    exact le_add_of_nonneg_left (proximity_nonneg r)
  have h2 : characteristic h⁻¹ ⊤ r - characteristic h ⊤ r ≤
      max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖| := by
    have habs := characteristic_sub_characteristic_inv_le hm (R := r)
    rw [abs_sub_comm] at habs
    exact (abs_le.mp habs).2
  linarith

end PoleMultiplicity

/-! ### Section 3: Borel's Exponential Sum Linear Independence Theorem -/

section BorelMain

private lemma nevanlinnaOrder_const_mul_le (c : ℂ) {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    nevanlinnaOrder (fun z ↦ c * h z) ≤ nevanlinnaOrder h := by
  have hm_c : Meromorphic (fun _ : ℂ ↦ c) := fun _ ↦ analyticAt_const.meromorphicAt
  have hm_h : Meromorphic h := fun z ↦ (hh.analyticAt z).meromorphicAt
  have hord_c : nevanlinnaOrder (fun _ : ℂ ↦ c) = 0 := by
    refine nevanlinnaOrder_eq_zero_of_isBigO_log ?_
    rw [characteristic_const]
    exact (isLittleO_const_left.mpr (.inr
      (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))).isBigO
  have hmul : (fun z ↦ c * h z) = (fun _ ↦ c) * h := rfl
  rw [hmul]
  exact (nevanlinnaOrder_mul_le hm_c hm_h).trans (by simp [hord_c])

private lemma characteristic_prod_top_le {α : Type*} (s : Finset α) (F : α → ℂ → ℂ)
    (hF : ∀ a ∈ s, Meromorphic (F a)) {r : ℝ} (hr1 : 1 ≤ r) :
    characteristic (fun z ↦ ∏ a ∈ s, F a z) ⊤ r ≤ ∑ a ∈ s, characteristic (F a) ⊤ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hprod : (fun z ↦ ∏ x ∈ insert a s, F x z) = F a * fun z ↦ ∏ x ∈ s, F x z := by
      ext z; simp [Finset.prod_insert ha]
    have hFa : Meromorphic (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : Meromorphic (fun z ↦ ∏ x ∈ s, F x z) := fun z ↦
      MeromorphicAt.fun_prod fun x hx ↦ hF x (Finset.mem_insert_of_mem hx) z
    rw [hprod, Finset.sum_insert ha]
    exact (characteristic_mul_top_le_add hFa hFs hr1).trans
      (add_le_add le_rfl (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)))

private lemma characteristic_matrix_det_le {n : ℕ} (M : Fin n → Fin n → ℂ → ℂ)
    (hM : ∀ i j, Meromorphic (M i j)) {r : ℝ} (hr1 : 1 ≤ r) :
    characteristic (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) ⊤ r ≤
      (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, characteristic (M (σ i) i) ⊤ r) +
        Real.log (Nat.factorial n) := by
  let T : Equiv.Perm (Fin n) → ℂ → ℂ :=
    fun σ z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z
  have hdet : (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) = ∑ σ : Equiv.Perm (Fin n), T σ := by
    ext z
    rw [Matrix.det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [T, Matrix.of_apply]
  have hT_mero : ∀ σ : Equiv.Perm (Fin n), Meromorphic (T σ) := fun σ z ↦
    (MeromorphicAt.const _ z).mul (MeromorphicAt.fun_prod fun i _ ↦ hM (σ i) i z)
  have hsum := characteristic_sum_top_le Finset.univ T (fun σ _ ↦ hT_mero σ) hr1
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ) = Nat.factorial n := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hdet, Finset.sum_apply, hcard] at hsum
  refine hsum.trans (add_le_add ?_ le_rfl)
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hT_char : characteristic (T σ) ⊤ r =
      characteristic (fun z ↦ ∏ i : Fin n, M (σ i) i z) ⊤ r := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · have heq : T σ = fun z ↦ ∏ i : Fin n, M (σ i) i z := by ext z; simp [T, hσ]
      rw [heq]
    · have hneg : T σ = - fun z ↦ ∏ i : Fin n, M (σ i) i z := by ext z; simp [T, hσ]
      rw [hneg, characteristic_neg]
  rw [hT_char]
  exact characteristic_prod_top_le Finset.univ (fun i ↦ M (σ i) i)
    (fun i _ ↦ hM (σ i) i) hr1

private lemma log_le_inv_mul_rpow {r τ : ℝ} (hr1 : 1 ≤ r) (hτ : 0 < τ) :
    Real.log r ≤ (1 / τ) * r ^ τ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have h1 : Real.log r = (1 / τ) * Real.log (r ^ τ) := by
    rw [Real.log_rpow hr_pos τ]; field_simp [hτ.ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr_pos τ)])
    (one_div_pos.mpr hτ).le

private lemma mul_posLog_le_half_add {B x : ℝ} (hB : 1 ≤ B) (hx : 0 ≤ x) :
    B * log⁺ x ≤ (1 / 2) * x + B * log⁺ (2 * B) := by
  rcases le_or_gt x (2 * B) with hle | hgt
  · have hmul := mul_le_mul_of_nonneg_left (posLog_le_posLog (by linarith) hle)
      (by positivity : 0 ≤ B)
    linarith
  · have h2B_gt1 : 1 < 2 * B := by linarith
    have hx_pos : 0 < x := by linarith
    have h2B_pos : 0 < 2 * B := by linarith
    rw [posLog_eq_log (by rw [abs_of_pos hx_pos]; linarith),
      posLog_eq_log (by rw [abs_of_pos h2B_pos]; exact h2B_gt1.le)]
    have hlog_sub : Real.log x - Real.log (2 * B) ≤ x / (2 * B) := by
      rw [← Real.log_div hx_pos.ne' h2B_pos.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hx_pos h2B_pos)]
    have hmul := mul_le_mul_of_nonneg_left hlog_sub (by linarith : 0 ≤ B)
    have hcancel : B * (x / (2 * B)) = (1 / 2) * x := by field_simp [show B ≠ 0 by linarith]
    linarith

private lemma posLog_add_le' (x y : ℝ) : log⁺ (x + y) ≤ log⁺ x + log⁺ y + Real.log 2 := by
  simpa [Fin.sum_univ_two, add_assoc, add_comm, add_left_comm] using posLog_sum Finset.univ ![x, y]

private lemma iteratedDeriv_const_succ (c : ℂ) (m : ℕ) :
    iteratedDeriv (m + 1) (fun _ : ℂ ↦ c) = 0 := by
  induction m with
  | zero => ext z; simp
  | succ m ih => rw [iteratedDeriv_succ, ih]; ext z; simp

private lemma ne_zero_codiscrete_of_differentiable {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (hne : h ≠ 0) : ∀ᶠ z in codiscrete ℂ, h z ≠ 0 := by
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
  have hm : Meromorphic h := fun z ↦ (hd.analyticAt z).meromorphicAt
  have hord : ∀ z : ℂ, meromorphicOrderAt h z ≠ ⊤ := fun z ↦
    (hd.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero
      isConnected_univ ⟨w, mem_univ w, hw⟩ (mem_univ z)
  exact hm.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hord z

private lemma exists_bound_characteristic_of_hasOrderLE {h : ℂ → ℂ} {σ τ : ℝ}
    (hord : HasOrderLE h σ) (hστ : σ < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in atTop, characteristic h ⊤ r ≤ C * r ^ τ := by
  obtain ⟨C, hC_pos, hC⟩ := (hord τ hστ).exists_pos
  refine ⟨C, hC_pos.le, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hC.bound] with r hr1 hrC
  rwa [Real.norm_of_nonneg (characteristic_nonneg hr1),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) τ)] at hrC

private lemma exists_uniform_bound_characteristic {m : ℕ} (hm : 1 ≤ m)
    {f : Fin m → ℂ → ℂ} {σ τ : ℝ} (hord : ∀ j, HasOrderLE (f j) σ) (hστ : σ < τ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ r ≥ R, ∀ j : Fin m, characteristic (f j) ⊤ r ≤ C * r ^ τ := by
  classical
  choose C_f hC_nn hC_ev using fun j ↦ exists_bound_characteristic_of_hasOrderLE (hord j) hστ
  choose R_f hR_f using fun j ↦ eventually_atTop.mp (hC_ev j)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩, Finset.mem_univ _⟩
  refine ⟨∑ j : Fin m, C_f j, max 1 (Finset.univ.sup' hne R_f),
    Finset.sum_nonneg fun j _ ↦ hC_nn j, le_max_left _ _, fun r hr j ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrj : R_f j ≤ r :=
    (Finset.le_sup' R_f (Finset.mem_univ j)).trans ((le_max_right _ _).trans hr)
  exact (hR_f j r hrj).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ hC_nn i) (Finset.mem_univ j))
    (Real.rpow_nonneg (zero_le_one.trans hr1) τ))

private def BorelInhom (n : ℕ) : Prop :=
  ∀ {f : Fin (n + 1) → ℂ → ℂ} {g : Fin n → ℂ → ℂ},
    (∀ j : Fin (n + 1), Differentiable ℂ (f j)) →
    (∀ k : Fin n, Differentiable ℂ (g k)) →
    (∀ z : ℂ, (∑ j : Fin n, f j.castSucc z * Complex.exp (g j z)) = f (Fin.last n) z) →
    (∀ (j : Fin (n + 1)) (k : Fin n),
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g k z))) →
    (∀ (j : Fin (n + 1)) {h k : Fin n}, h ≠ k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z))) →
    ∀ j : Fin (n + 1), f j = 0

private def BorelHom (n : ℕ) : Prop :=
  ∀ {f : Fin n → ℂ → ℂ} {g : Fin n → ℂ → ℂ},
    (∀ j : Fin n, Differentiable ℂ (f j)) →
    (∀ k : Fin n, Differentiable ℂ (g k)) →
    (∀ z : ℂ, (∑ j : Fin n, f j z * Complex.exp (g j z)) = 0) →
    (∀ (j k : Fin n),
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g k z))) →
    (∀ (j : Fin n) {h k : Fin n}, h ≠ k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z))) →
    ∀ j : Fin n, f j = 0

private lemma linearIndependent_quotient_germs {n : ℕ}
    {f : Fin (n + 1) → ℂ → ℂ} {g : Fin n → ℂ → ℂ}
    (hf : ∀ j : Fin (n + 1), Differentiable ℂ (f j))
    (hg : ∀ k : Fin n, Differentiable ℂ (g k))
    (hf_ne : ∀ j : Fin (n + 1), f j ≠ 0)
    (hhom : BorelHom n)
    (hord₁ : ∀ (j : Fin (n + 1)) (k : Fin n),
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g k z)))
    (hord₂ : ∀ (j : Fin (n + 1)) {h k : Fin n}, h ≠ k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z)))
    (hu_mero : ∀ j : Fin n,
      Meromorphic (fun z ↦ f j.castSucc z * Complex.exp (g j z) / f (Fin.last n) z)) :
    LinearIndependent ℂ (fun j : Fin n ↦
      TauCeti.meromorphicGerms.mk
        (fun z ↦ f j.castSucc z * Complex.exp (g j z) / f (Fin.last n) z) (hu_mero j 0)) := by
  by_contra hnot
  obtain ⟨c, hsum_germ, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let u : Fin n → ℂ → ℂ := fun j z ↦ f j.castSucc z * Complex.exp (g j z) / f (Fin.last n) z
  have hu0 : (fun z ↦ ∑ j : Fin n, c j * u j z) =ᶠ[𝓝[≠] 0] 0 := by
    have hcoe := congrArg (TauCeti.meromorphicGerms ℂ 0).subtype hsum_germ
    rw [map_zero, ← Germ.coe_zero] at hcoe
    have hsum_coe : (TauCeti.meromorphicGerms ℂ 0).subtype
        (∑ j : Fin n, c j • TauCeti.meromorphicGerms.mk (u j) (hu_mero j 0)) =
        germCoeRingHom (0 : ℂ) (fun z ↦ ∑ j : Fin n, c j * u j z) := by
      rw [map_sum]
      have hsub : ∀ s : Finset (Fin n),
          (∑ j ∈ s, (TauCeti.meromorphicGerms ℂ 0).subtype
            (c j • TauCeti.meromorphicGerms.mk (u j) (hu_mero j 0))) =
            germCoeRingHom (0 : ℂ) (fun z ↦ ∑ j ∈ s, c j * u j z) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact (map_zero (germCoeRingHom (0 : ℂ))).symm
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih]
          have hterm : (TauCeti.meromorphicGerms ℂ 0).subtype
              (c a • TauCeti.meromorphicGerms.mk (u a) (hu_mero a 0)) =
              germCoeRingHom (0 : ℂ) (fun z ↦ c a * u a z) := by
            change (c a • TauCeti.meromorphicGerms.mk (u a) (hu_mero a 0)).1 = _
            rw [TauCeti.meromorphicGerms.coe_smul, TauCeti.meromorphicGerms.coe_mk]
            exact (Germ.coe_smul (l := 𝓝[≠] (0 : ℂ)) (c a) (u a)).symm
          rw [hterm, ← map_add]
          refine congrArg (germCoeRingHom (0 : ℂ)) (funext fun z ↦ ?_)
          simp [Finset.sum_insert ha]
      exact hsub Finset.univ
    exact Germ.coe_eq.mp (hsum_coe.symm.trans hcoe)
  obtain ⟨w, hw⟩ := Function.ne_iff.mp (hf_ne (Fin.last n))
  have hfn_ord : meromorphicOrderAt (f (Fin.last n)) 0 ≠ ⊤ :=
    ((hf (Fin.last n)).differentiableOn.analyticOnNhd
      isOpen_univ).meromorphicOrderAt_ne_top_of_exists_ne_zero
      isConnected_univ ⟨w, mem_univ w, hw⟩ (mem_univ 0)
  have hfn_ne : ∀ᶠ z in 𝓝[≠] 0, f (Fin.last n) z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      ((hf (Fin.last n)).analyticAt 0).meromorphicAt).mp hfn_ord
  let H : ℂ → ℂ := fun z ↦ ∑ j : Fin n, (c j * f j.castSucc z) * Complex.exp (g j z)
  have hH_nhdsNE : H =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [hu0, hfn_ne] with z hz0 hz_ne
    have hmul_eq : H z = f (Fin.last n) z * ∑ j : Fin n, c j * u j z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u]; field_simp [hz_ne]
    rw [hmul_eq, hz0]; simp
  have hH_an : AnalyticOnNhd ℂ H univ :=
    (show Differentiable ℂ H by dsimp only [H]; fun_prop).differentiableOn.analyticOnNhd isOpen_univ
  have hH_zero : ∀ z : ℂ, H z = 0 :=
    congrFun (hH_an.eq_of_frequently_eq analyticOnNhd_const hH_nhdsNE.frequently)
  have hF_zero : ∀ j : Fin n, (fun z ↦ c j * f j.castSucc z) = 0 :=
    hhom (fun j ↦ (hf j.castSucc).const_mul (c j)) hg hH_zero
      (fun j k ↦ (nevanlinnaOrder_const_mul_le (c j) (hf j.castSucc)).trans_lt
        (hord₁ j.castSucc k))
      (fun j h k hhk ↦ (nevanlinnaOrder_const_mul_le (c j) (hf j.castSucc)).trans_lt
        (hord₂ j.castSucc hhk))
  exact hf_ne j₀.castSucc
    (funext fun z ↦ (mul_eq_zero.mp (congrFun (hF_zero j₀) z)).resolve_left hj₀)

private lemma borelHom_of_borelInhom_lt (n : ℕ) (hn : 1 ≤ n)
    (ih : ∀ m < n, 1 ≤ m → BorelInhom m) : BorelHom n := by
  intro f g hf hg hsum hord₁ hord₂
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · intro j; fin_cases j; ext z; have hz := hsum z; rw [Fin.sum_univ_one] at hz
    exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    let f' : Fin (m + 1) → ℂ → ℂ :=
      Fin.lastCases (-f (Fin.last m)) (fun j : Fin m ↦ f j.castSucc)
    let g' : Fin m → ℂ → ℂ := fun j z ↦ g j.castSucc z - g (Fin.last m) z
    have hf' : ∀ j : Fin (m + 1), Differentiable ℂ (f' j) :=
      Fin.lastCases (by simpa [f'] using (hf (Fin.last m)).neg)
        (fun i ↦ by simpa [f'] using hf i.castSucc)
    have hg' : ∀ k : Fin m, Differentiable ℂ (g' k) := fun k ↦ (hg k.castSucc).sub (hg (Fin.last m))
    have hsum' : ∀ z : ℂ, (∑ j : Fin m, f' j.castSucc z * Complex.exp (g' j z)) =
        f' (Fin.last m) z := by
      intro z; have hz := hsum z; rw [Fin.sum_univ_castSucc] at hz
      have hdiv : ((∑ j : Fin m, f j.castSucc z * Complex.exp (g j.castSucc z)) +
          f (Fin.last m) z * Complex.exp (g (Fin.last m) z)) /
          Complex.exp (g (Fin.last m) z) = 0 := by rw [hz, zero_div]
      rw [add_div, Finset.sum_div, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] at hdiv
      have hrew : (∑ j : Fin m, f' j.castSucc z * Complex.exp (g' j z)) =
          ∑ j : Fin m, f j.castSucc z * Complex.exp (g j.castSucc z) /
            Complex.exp (g (Fin.last m) z) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [f', g', Complex.exp_sub, mul_div_assoc]
      rw [hrew]; dsimp only [f']; rw [Fin.lastCases_last, Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_left hdiv
    have hord_eq : ∀ j : Fin (m + 1), ∃ j₀ : Fin (m + 1), nevanlinnaOrder (f' j) =
        nevanlinnaOrder (f j₀) :=
      Fin.lastCases ⟨Fin.last m, by simp [f']⟩ (fun i ↦ ⟨i.castSucc, by simp [f']⟩)
    have hord₁' : ∀ (j : Fin (m + 1)) (k : Fin m),
        nevanlinnaOrder (f' j) < nevanlinnaOrder (fun z ↦ Complex.exp (g' k z)) := fun j k ↦ by
      obtain ⟨j₀, hj₀⟩ := hord_eq j; rw [hj₀]; exact hord₂ j₀ (Fin.castSucc_ne_last k)
    have hord₂' : ∀ (j : Fin (m + 1)) {h k : Fin m}, h ≠ k →
        nevanlinnaOrder (f' j) < nevanlinnaOrder (fun z ↦ Complex.exp (g' h z - g' k z)) :=
      fun j h k hhk ↦ by
        obtain ⟨j₀, hj₀⟩ := hord_eq j; rw [hj₀]
        have hsub : (fun z ↦ Complex.exp (g' h z - g' k z)) =
            fun z ↦ Complex.exp (g h.castSucc z - g k.castSucc z) := by
          ext z; dsimp only [g']; ring_nf
        rw [hsub]; exact hord₂ j₀ (fun heq ↦ hhk (Fin.castSucc_injective m heq))
    have hres := ih m (Nat.lt_succ_self m) hm1 hf' hg' hsum' hord₁' hord₂'
    exact Fin.lastCases (by have h := hres (Fin.last m); dsimp only [f'] at h; simpa using h)
      (fun i ↦ by simpa [f'] using hres i.castSucc)

private lemma borelInhom_contradiction {n : ℕ} (hn : 1 ≤ n)
    {f : Fin (n + 1) → ℂ → ℂ} {g : Fin n → ℂ → ℂ}
    (hf : ∀ j : Fin (n + 1), Differentiable ℂ (f j))
    (hg : ∀ k : Fin n, Differentiable ℂ (g k))
    (hsum : ∀ z : ℂ, (∑ j : Fin n, f j.castSucc z * Complex.exp (g j z)) = f (Fin.last n) z)
    (hord₁ : ∀ (j : Fin (n + 1)) (k : Fin n),
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g k z)))
    (hord₂ : ∀ (j : Fin (n + 1)) {h k : Fin n}, h ≠ k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z)))
    (hf_ne : ∀ j : Fin (n + 1), f j ≠ 0)
    (hhom : BorelHom n) : False := by
  classical
  let k₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  let u : Fin n → ℂ → ℂ := fun j z ↦ f j.castSucc z * Complex.exp (g j z) / f (Fin.last n) z
  let L : Fin n → Fin n → ℂ → ℂ := fun i j z ↦ iteratedDeriv i.val (u j) z / u j z
  let L_mat : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ Matrix.of (fun i j ↦ L i j z)
  let detL : ℂ → ℂ := fun z ↦ Matrix.det (L_mat z)
  let cramerK : Fin n → ℂ → ℂ :=
    fun k z ↦ Matrix.det (Matrix.updateCol (L_mat z) k (Pi.single k₀ 1))
  let C_entry : Fin n → Fin n → Fin n → ℂ → ℂ :=
    fun k i j z ↦ if j = k then Pi.single (M := fun _ : Fin n ↦ ℂ) k₀ (1 : ℂ) i else L i j z
  have hcramerK_eq : ∀ k z, cramerK k z = (Matrix.of fun i j ↦ C_entry k i j z).det := fun k z ↦
    congrArg Matrix.det <| Matrix.ext fun i j ↦ by
      by_cases hjk : j = k <;> simp [C_entry, L_mat, hjk]
  have hu_mero : ∀ j : Fin n, Meromorphic (u j) := fun j z ↦
    ((hf j.castSucc).analyticAt z |>.meromorphicAt.mul
      ((Complex.differentiable_exp.comp (hg j)).analyticAt z).meromorphicAt).div
      ((hf (Fin.last n)).analyticAt z).meromorphicAt
  have hL_mero : ∀ i j, Meromorphic (L i j) := fun i j ↦
    (meromorphic_iteratedDeriv (hu_mero j) i.val).div (hu_mero j)
  have hdetL_mero : Meromorphic detL := meromorphic_matrix_det hL_mero
  have hC_mero : ∀ k i j, Meromorphic (C_entry k i j) := fun k i j ↦ by
    by_cases hjk : j = k
    · simp only [C_entry, ite_eq_left hjk]; exact fun _ ↦ analyticAt_const.meromorphicAt
    · simp only [C_entry, ite_eq_right hjk]; exact hL_mero i j
  have hcramerK_mero : ∀ k, Meromorphic (cramerK k) := fun k ↦ by
    have hfun : cramerK k = fun z ↦ (Matrix.of fun i j ↦ C_entry k i j z).det :=
      funext (hcramerK_eq k)
    rw [hfun]; exact meromorphic_matrix_det (hC_mero k)
  have hf_last_ne : ∀ᶠ z in codiscrete ℂ, f (Fin.last n) z ≠ 0 :=
    ne_zero_codiscrete_of_differentiable (hf (Fin.last n)) (hf_ne (Fin.last n))
  have hf_cast_ne : ∀ᶠ z in codiscrete ℂ, ∀ j : Fin n, f j.castSucc z ≠ 0 :=
    eventually_all.mpr fun j ↦
      ne_zero_codiscrete_of_differentiable (hf j.castSucc) (hf_ne j.castSucc)
  have hu_ne : ∀ᶠ z in codiscrete ℂ, ∀ j : Fin n, u j z ≠ 0 := by
    filter_upwards [hf_last_ne, hf_cast_ne] with z hfn_z hfc_z j
    exact div_ne_zero (mul_ne_zero (hfc_z j) (Complex.exp_ne_zero _)) hfn_z
  have hlin := linearIndependent_quotient_germs hf hg hf_ne hhom hord₁ hord₂ hu_mero
  have hW_ne := wronskian_ne_zero_codiscrete hu_mero hlin
  have hexp_cod : ∀ᶠ z in codiscrete ℂ, ∀ k : Fin n,
      cramerK k z ≠ 0 ∧
        Complex.exp (-g k z) = (f k.castSucc z / f (Fin.last n) z) * (detL z / cramerK k z) := by
    filter_upwards [hW_ne, hu_ne, hf_last_ne, hf_cast_ne] with z hW_z hu_z hfn_z hfc_z
    have hW_mat_eq : (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (u j) z) =
        L_mat z * Matrix.diagonal (fun j ↦ u j z) := by
      ext i j; simp [L_mat, L, Matrix.mul_diagonal, div_mul_cancel₀ _ (hu_z j)]
    have hW_eq : (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (u j) z).det =
        detL z * ∏ j : Fin n, u j z := by
      rw [hW_mat_eq, Matrix.det_mul, Matrix.det_diagonal]
    have hdetL_ne : detL z ≠ 0 := left_ne_zero_of_mul (hW_eq ▸ hW_z)
    have hsum_nhds : (fun w ↦ ∑ j : Fin n, u j w) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [(hf (Fin.last n)).continuous.continuousAt.eventually_ne hfn_z] with w hw
      dsimp only [u]; rw [← Finset.sum_div, hsum w, div_self hw]
    have hu_an : ∀ j : Fin n, AnalyticAt ℂ (u j) z := fun j ↦
      ((hf j.castSucc).analyticAt z |>.mul
        ((Complex.differentiable_exp.comp (hg j)).analyticAt z)).div
        ((hf (Fin.last n)).analyticAt z) hfn_z
    have hmulVec : Matrix.mulVec (L_mat z) (fun j ↦ u j z) = Pi.single k₀ 1 := by
      ext i; rw [Matrix.mulVec, dotProduct]
      have hterm : ∑ j : Fin n, L_mat z i j * u j z = ∑ j : Fin n, iteratedDeriv i.val (u j) z :=
        Finset.sum_congr rfl fun j _ ↦ by simp [L_mat, L, div_mul_cancel₀ _ (hu_z j)]
      rw [hterm, ← iteratedDeriv_fun_sum (fun j _ ↦ (hu_an j).contDiffAt),
        (hsum_nhds.iteratedDeriv i.val).eq_of_nhds]
      by_cases hik : i = k₀
      · subst hik; have hi0 : k₀.val = 0 := rfl; simp [hi0]
      · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hik (Fin.ext h0)
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        rw [hm, iteratedDeriv_const_succ 1 m, Pi.zero_apply, Pi.single_eq_of_ne hik]
    have hcram : Matrix.cramer (L_mat z) (Pi.single k₀ 1) = detL z • (fun j ↦ u j z) := by
      rw [Matrix.cramer_eq_adjugate_mulVec, ← hmulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    intro k
    have hk_eq : cramerK k z = detL z * u k z := by
      simpa [cramerK, detL, Matrix.cramer_apply] using congrFun hcram k
    refine ⟨hk_eq ▸ mul_ne_zero hdetL_ne (hu_z k), ?_⟩
    rw [hk_eq]; dsimp only [u]; rw [Complex.exp_neg]
    field_simp [hdetL_ne, hfn_z, hfc_z k, Complex.exp_ne_zero (g k z)]
  let ρ_f : ℝ≥0∞ := Finset.univ.sup fun j : Fin (n + 1) ↦ nevanlinnaOrder (f j)
  have hρ_lt₁ : ∀ k : Fin n, ρ_f < nevanlinnaOrder (fun z ↦ Complex.exp (g k z)) := fun k ↦
    (Finset.sup_lt_iff (bot_le.trans_lt (hord₁ (Fin.last n) k))).mpr fun j _ ↦ hord₁ j k
  lift ρ_f to ℝ≥0 using ((hρ_lt₁ k₀).trans_le le_top).ne with σ_f hσ_f
  have hord_f : ∀ j : Fin (n + 1), HasOrderLE (f j) (σ_f : ℝ) := fun j ↦
    nevanlinnaOrder_le_coe_iff.mp
      ((Finset.le_sup (f := fun i : Fin (n + 1) ↦ nevanlinnaOrder (f i))
        (Finset.mem_univ j)).trans_eq hσ_f.symm)
  suffices hord_k₀ : HasOrderLE (fun z ↦ Complex.exp (g k₀ z)) (σ_f : ℝ) from
    not_lt_of_ge (nevanlinnaOrder_le_coe_iff.mpr hord_k₀) (hσ_f ▸ hρ_lt₁ k₀)
  intro τ hστ
  have hτ_pos : 0 < τ := σ_f.coe_nonneg.trans_lt hστ
  obtain ⟨C_f, R_f, hCf_nn, hRf_ge1, hCf_bound⟩ :=
    exists_uniform_bound_characteristic (Nat.le_add_left 1 n) hord_f hστ
  choose E_p _ hE_vol _ C_p hCp_ge1 hCp_bound using fun p : Fin n × Fin n ↦
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le (hu_mero p.2) p.1.val
  let E : Set ℝ := ⋃ p : Fin n × Fin n, E_p p
  have hvol_E : volume E ≤ ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
    calc volume E
        ≤ ∑ p : Fin n × Fin n, volume (E_p p) :=
          (measure_iUnion_le E_p).trans_eq (tsum_fintype _)
      _ ≤ ∑ _p : Fin n × Fin n, (2 : ℝ≥0∞) := Finset.sum_le_sum fun p _ ↦ hE_vol p
      _ = ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring
  let C_prox : ℝ := ∑ p : Fin n × Fin n, C_p p
  have hCprox_nn : 0 ≤ C_prox := Finset.sum_nonneg fun p _ ↦ zero_le_one.trans (hCp_ge1 p)
  let K_f : Fin (n + 1) → ℝ := fun j ↦
    max |Real.log ‖f j 0‖| |Real.log ‖meromorphicTrailingCoeffAt (f j) 0‖|
  have hKf_nn : ∀ j, 0 ≤ K_f j := fun j ↦ le_max_of_le_left (abs_nonneg _)
  let K_fn : ℝ := K_f (Fin.last n)
  let K_u : ℝ := 2 * C_f + K_fn + 1
  have hKu_ge1 : 1 ≤ K_u := by dsimp only [K_u]; linarith [hKf_nn (Fin.last n)]
  let Φ : ℝ → ℝ := fun r ↦ ∑ k : Fin n, characteristic (fun z ↦ Complex.exp (g k z)) ⊤ r
  have hΦ_mono : MonotoneOn Φ (Ioi 0) := fun x hx y hy hxy ↦
    Finset.sum_le_sum fun k _ ↦ characteristic_monotoneOn
      (fun z ↦ ((Complex.differentiable_exp.comp (hg k)).analyticAt z).meromorphicAt) hx hy hxy
  let A_log : ℝ := Real.log K_u + τ * (1 / τ) + Real.log 2 + (1 / τ + 1)
  let A_L : ℝ := C_prox * A_log + (n : ℝ) * (2 * C_f + K_fn + ∑ j : Fin n, K_f j.castSucc)
  have hAL_nn : 0 ≤ A_L := by
    have hlogKu := Real.log_nonneg hKu_ge1
    have hlog2 := Real.log_nonneg one_le_two
    have hsum_K : 0 ≤ ∑ j : Fin n, K_f j.castSucc := Finset.sum_nonneg fun j _ ↦ hKf_nn _
    positivity
  have hL_bound : ∀ ⦃r : ℝ⦄, R_f ≤ r → r ∉ E → ∀ i j : Fin n,
      characteristic (L i j) ⊤ r ≤ C_prox * log⁺ (Φ r) + A_L * r ^ τ := by
    intro r hr hnE i j
    have hr1 : 1 ≤ r := hRf_ge1.trans hr
    have hrpow_ge1 : 1 ≤ r ^ τ := Real.one_le_rpow hr1 hτ_pos.le
    have hu_char : characteristic (u j) ⊤ r ≤ Φ r + K_u * r ^ τ := by
      have hm1 : Meromorphic (f j.castSucc) := fun z ↦ ((hf j.castSucc).analyticAt z).meromorphicAt
      have hm2 : Meromorphic (fun z ↦ Complex.exp (g j z)) := fun z ↦
        ((Complex.differentiable_exp.comp (hg j)).analyticAt z).meromorphicAt
      have hm3 : Meromorphic (f (Fin.last n)) :=
        fun z ↦ ((hf (Fin.last n)).analyticAt z).meromorphicAt
      have hmul1 : characteristic (u j) ⊤ r ≤
          characteristic (f j.castSucc) ⊤ r + characteristic (fun z ↦ Complex.exp (g j z)) ⊤ r +
            characteristic (f (Fin.last n))⁻¹ ⊤ r :=
        (characteristic_mul_top_le_add (hm1.mul hm2) hm3.inv hr1).trans
          (add_le_add (characteristic_mul_top_le_add hm1 hm2 hr1) le_rfl)
      have hinv : characteristic (f (Fin.last n))⁻¹ ⊤ r ≤
          characteristic (f (Fin.last n)) ⊤ r + K_fn := by
        have habs := characteristic_sub_characteristic_inv_le hm3 (R := r)
        rw [abs_sub_comm] at habs; linarith [(abs_le.mp habs).2]
      have hexp_le : characteristic (fun z ↦ Complex.exp (g j z)) ⊤ r ≤ Φ r :=
        Finset.single_le_sum (f := fun k ↦ characteristic (fun z ↦ Complex.exp (g k z)) ⊤ r)
          (fun k _ ↦ characteristic_nonneg hr1) (Finset.mem_univ j)
      have hKfn_le := le_mul_of_one_le_right (hKf_nn (Fin.last n)) hrpow_ge1
      dsimp only [K_u]
      linarith [hCf_bound r hr j.castSucc, hCf_bound r hr (Fin.last n)]
    have hposLog_u : log⁺ (characteristic (u j) ⊤ r) + Real.log r + 1 ≤
        log⁺ (Φ r) + A_log * r ^ τ := by
      have hKu_rpow_ge1 : 1 ≤ K_u * r ^ τ := one_le_mul_of_one_le_of_one_le hKu_ge1 hrpow_ge1
      have hpl1 := (posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1))
        hu_char).trans (posLog_add_le' (Φ r) (K_u * r ^ τ))
      have hpl2 : log⁺ (K_u * r ^ τ) = Real.log K_u + τ * Real.log r := by
        rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hKu_rpow_ge1),
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr1) τ).ne',
          Real.log_rpow (zero_lt_one.trans_le hr1) τ]
      dsimp only [A_log]
      nlinarith [log_le_inv_mul_rpow hr1 hτ_pos, Real.log_nonneg hKu_ge1,
        Real.log_nonneg one_le_two]
    have hp_not_mem : r ∉ E_p (i, j) := fun hmem ↦ hnE (Set.mem_iUnion.mpr ⟨(i, j), hmem⟩)
    have hprox_L : proximity (L i j) ⊤ r ≤ C_prox * log⁺ (Φ r) + C_prox * A_log * r ^ τ := by
      have hCp_le := Finset.single_le_sum (fun p _ ↦ zero_le_one.trans (hCp_ge1 p))
        (Finset.mem_univ (i, j))
      have hnonneg : 0 ≤ log⁺ (characteristic (u j) ⊤ r) + Real.log r + 1 :=
        add_nonneg (add_nonneg posLog_nonneg (Real.log_nonneg hr1)) zero_le_one
      have h1 := (hCp_bound (i, j) hr1 hp_not_mem).1.trans
        (mul_le_mul_of_nonneg_right hCp_le hnonneg)
      have h2 := mul_le_mul_of_nonneg_left hposLog_u hCprox_nn
      linarith
    have hcount_L : logCounting (L i j) ⊤ r ≤
        (n : ℝ) * (2 * C_f + K_fn + ∑ j' : Fin n, K_f j'.castSucc) * r ^ τ := by
      have hc1 := logCounting_iteratedDeriv_div_le (hf j.castSucc) (hf_ne j.castSucc)
        (hf (Fin.last n)) (hf_ne (Fin.last n)) (hg j) i.val hr1
      have hc2 := logCounting_zero_le_characteristic_add (hf j.castSucc) r
      have hc3 := logCounting_zero_le_characteristic_add (hf (Fin.last n)) r
      have hKj_le := Finset.single_le_sum (fun j' _ ↦ hKf_nn j'.castSucc) (Finset.mem_univ j)
      have h1 := hc1.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast i.isLt.le : (i.val : ℝ) ≤ n)
        (add_nonneg (logCounting_nonneg hr1) (logCounting_nonneg hr1)))
      have h2 : logCounting (f j.castSucc) 0 r + logCounting (f (Fin.last n)) 0 r ≤
          (2 * C_f + K_fn + ∑ j' : Fin n, K_f j'.castSucc) * r ^ τ := by
        have hconst_le := le_mul_of_one_le_right
          (add_nonneg (hKf_nn (Fin.last n))
            (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
              fun j' _ ↦ hKf_nn j'.castSucc)) hrpow_ge1
        dsimp only [K_fn, K_f] at hc2 hc3 hKj_le hconst_le ⊢
        linarith [hCf_bound r hr j.castSucc, hCf_bound r hr (Fin.last n)]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)).trans_eq (by ring))
    rw [characteristic, Pi.add_apply]; dsimp only [A_L]; linarith
  let N_fac : ℝ := (Nat.factorial n * n : ℕ)
  let A_det : ℝ := N_fac * A_L + Real.log (Nat.factorial n)
  have hmat_det_bound : ∀ {M : Fin n → Fin n → ℂ → ℂ},
      (∀ i j, Meromorphic (M i j)) →
      (∀ ⦃r : ℝ⦄, R_f ≤ r → r ∉ E → ∀ i j : Fin n,
        characteristic (M i j) ⊤ r ≤ C_prox * log⁺ (Φ r) + A_L * r ^ τ) →
      ∀ ⦃r : ℝ⦄, R_f ≤ r → r ∉ E →
        characteristic (fun z ↦ (Matrix.of fun i j ↦ M i j z).det) ⊤ r ≤
          N_fac * C_prox * log⁺ (Φ r) + A_det * r ^ τ := by
    intro M hM_mero hM_bound r hr hnE
    have hr1 : 1 ≤ r := hRf_ge1.trans hr
    have hmat := characteristic_matrix_det_le M hM_mero hr1
    have hsum_le : (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, characteristic (M (σ i) i) ⊤ r) ≤
        N_fac * (C_prox * log⁺ (Φ r) + A_L * r ^ τ) := by
      calc (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, characteristic (M (σ i) i) ⊤ r)
          ≤ ∑ _σ : Equiv.Perm (Fin n), ∑ _i : Fin n, (C_prox * log⁺ (Φ r) + A_L * r ^ τ) :=
            Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun i _ ↦ hM_bound hr hnE (σ i) i
        _ = N_fac * (C_prox * log⁺ (Φ r) + A_L * r ^ τ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, N_fac, Nat.cast_mul]; ring
    have hfac_ge1 : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    have hlog_fac := le_mul_of_one_le_right (Real.log_nonneg hfac_ge1)
      (Real.one_le_rpow hr1 hτ_pos.le)
    dsimp only [A_det]; linarith
  have hcram_bound : ∀ ⦃r : ℝ⦄, R_f ≤ r → r ∉ E → ∀ k : Fin n,
      characteristic (cramerK k) ⊤ r ≤ N_fac * C_prox * log⁺ (Φ r) + A_det * r ^ τ := by
    intro r hr hnE k
    have hfun : cramerK k = fun z ↦ (Matrix.of fun i j ↦ C_entry k i j z).det :=
      funext (hcramerK_eq k)
    rw [hfun]
    refine hmat_det_bound (hC_mero k) (fun r' hr' hnE' i j ↦ ?_) hr hnE
    by_cases hjk : j = k
    · have hconst : C_entry k i j = fun _ ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) k₀ (1 : ℂ) i := by
        ext z; simp [C_entry, hjk]
      rw [hconst, characteristic_const]
      have hpl0 : log⁺ ‖Pi.single (M := fun _ : Fin n ↦ ℂ) k₀ (1 : ℂ) i‖ = 0 := by
        by_cases hik : i = k₀ <;> simp [hik]
      rw [hpl0]; exact (characteristic_nonneg (hRf_ge1.trans hr')).trans (hL_bound hr' hnE' i j)
    · have heq : C_entry k i j = L i j := by ext z; simp [C_entry, hjk]
      rw [heq]; exact hL_bound hr' hnE' i j
  let K_exp : Fin n → ℝ := fun k ↦
    max |Real.log ‖Complex.exp (-g k 0)‖|
      |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ Complex.exp (-g k z)) 0‖|
  let K_cram : Fin n → ℝ := fun k ↦
    max |Real.log ‖cramerK k 0‖| |Real.log ‖meromorphicTrailingCoeffAt (cramerK k) 0‖|
  let K_sum : ℝ := ∑ k : Fin n, (K_exp k + K_cram k + K_fn)
  have hKsum_nn : 0 ≤ K_sum := Finset.sum_nonneg fun k _ ↦
    add_nonneg (add_nonneg (le_max_of_le_left (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _)))
      (hKf_nn (Fin.last n))
  let A_Φ : ℝ := (n : ℝ) * (2 * C_f + 2 * A_det)
  let B_Φ : ℝ := max ((n : ℝ) * (2 * N_fac * C_prox) + K_sum) 1
  have hBΦ_ge1 : 1 ≤ B_Φ := le_max_right _ _
  have hΦ_ineq : ∀ ⦃r : ℝ⦄, R_f ≤ r → r ∉ E → Φ r ≤ A_Φ * r ^ τ + B_Φ * log⁺ (Φ r) + B_Φ := by
    intro r hr hnE
    have hr1 : 1 ≤ r := hRf_ge1.trans hr
    have hterm : ∀ k : Fin n, characteristic (fun z ↦ Complex.exp (g k z)) ⊤ r ≤
        (2 * N_fac * C_prox) * log⁺ (Φ r) + (2 * C_f + 2 * A_det) * r ^ τ +
          (K_exp k + K_cram k + K_fn) := by
      intro k
      have hm_neg : Meromorphic (fun z ↦ Complex.exp (-g k z)) := fun z ↦
        ((Complex.differentiable_exp.comp (hg k).neg).analyticAt z).meromorphicAt
      have hinv1 : characteristic (fun z ↦ Complex.exp (g k z)) ⊤ r ≤
          characteristic (fun z ↦ Complex.exp (-g k z)) ⊤ r + K_exp k := by
        have heq_inv : (fun z ↦ Complex.exp (g k z)) = (fun z ↦ Complex.exp (-g k z))⁻¹ := by
          ext z; simp [Complex.exp_neg]
        have habs := characteristic_sub_characteristic_inv_le hm_neg (R := r)
        rw [abs_sub_comm] at habs; rw [heq_inv]; linarith [(abs_le.mp habs).2]
      have hcod_k : (fun z ↦ Complex.exp (-g k z)) =ᶠ[codiscrete ℂ]
          (f k.castSucc * (f (Fin.last n))⁻¹) * (detL * (cramerK k)⁻¹) := by
        filter_upwards [hexp_cod] with z hz
        simpa [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv] using (hz k).2
      have hm_fk : Meromorphic (f k.castSucc) :=
        fun z ↦ ((hf k.castSucc).analyticAt z).meromorphicAt
      have hm_fn : Meromorphic (f (Fin.last n)) :=
        fun z ↦ ((hf (Fin.last n)).analyticAt z).meromorphicAt
      have hcongr_k : characteristic (fun z ↦ Complex.exp (-g k z)) ⊤ r ≤
          characteristic (f k.castSucc) ⊤ r + characteristic (f (Fin.last n))⁻¹ ⊤ r +
            characteristic detL ⊤ r + characteristic (cramerK k)⁻¹ ⊤ r := by
        rw [characteristic_congr_codiscrete hcod_k (zero_lt_one.trans_le hr1).ne']
        have h1 := characteristic_mul_top_le_add (hm_fk.mul hm_fn.inv)
          (hdetL_mero.mul (hcramerK_mero k).inv) hr1
        have h2 := characteristic_mul_top_le_add hm_fk hm_fn.inv hr1
        have h3 := characteristic_mul_top_le_add hdetL_mero (hcramerK_mero k).inv hr1
        linarith
      have hinv_fn : characteristic (f (Fin.last n))⁻¹ ⊤ r ≤
          characteristic (f (Fin.last n)) ⊤ r + K_fn := by
        have habs := characteristic_sub_characteristic_inv_le hm_fn (R := r)
        rw [abs_sub_comm] at habs; linarith [(abs_le.mp habs).2]
      have hinv_cram : characteristic (cramerK k)⁻¹ ⊤ r ≤
          characteristic (cramerK k) ⊤ r + K_cram k := by
        have habs := characteristic_sub_characteristic_inv_le (hcramerK_mero k) (R := r)
        rw [abs_sub_comm] at habs; linarith [(abs_le.mp habs).2]
      linarith [hCf_bound r hr k.castSucc, hCf_bound r hr (Fin.last n),
        hmat_det_bound hL_mero hL_bound hr hnE, hcram_bound hr hnE k]
    have hsum_Φ : Φ r ≤ ∑ k : Fin n, ((2 * N_fac * C_prox) * log⁺ (Φ r) +
        (2 * C_f + 2 * A_det) * r ^ τ + (K_exp k + K_cram k + K_fn)) :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum_Φ
    have hB_left : (n : ℝ) * (2 * N_fac * C_prox) ≤ B_Φ :=
      (le_add_of_nonneg_right hKsum_nn).trans (le_max_left _ _)
    have hB_right : K_sum ≤ B_Φ := (le_add_of_nonneg_left (by positivity)).trans (le_max_left _ _)
    dsimp only [A_Φ, K_sum]; nlinarith [posLog_nonneg (x := Φ r)]
  let C_tot : ℝ := 2 * (A_Φ + B_Φ * log⁺ (2 * B_Φ) + B_Φ)
  have hCtot_nn : 0 ≤ C_tot := by have hpl : 0 ≤ log⁺ (2 * B_Φ) := posLog_nonneg; positivity
  have hΦ_clean : ∀ ⦃r : ℝ⦄, R_f ≤ r → r ∉ E → Φ r ≤ C_tot * r ^ τ := by
    intro r hr hnE
    have hr1 : 1 ≤ r := hRf_ge1.trans hr
    have habs := mul_posLog_le_half_add hBΦ_ge1 (x := Φ r)
      (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) fun k _ ↦
        characteristic_nonneg (f := fun z ↦ Complex.exp (g k z)) (a := ⊤) hr1)
    have hconst_le : B_Φ * log⁺ (2 * B_Φ) + B_Φ ≤ (B_Φ * log⁺ (2 * B_Φ) + B_Φ) * r ^ τ :=
      le_mul_of_one_le_right
        (add_nonneg (mul_nonneg (zero_le_one.trans hBΦ_ge1) posLog_nonneg)
          (zero_le_one.trans hBΦ_ge1))
        (Real.one_le_rpow hr1 hτ_pos.le)
    dsimp only [C_tot]; linarith [hΦ_ineq hr hnE]
  let M : ℝ := 2 * (n : ℝ) ^ 2 + 1
  refine IsBigO.of_bound (C_tot * 2 ^ τ) ?_
  filter_upwards [eventually_ge_atTop (max R_f M)] with R hR
  have hR_Rf : R_f ≤ R := (le_max_left _ _).trans hR
  have hR_M : M ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := hRf_ge1.trans hR_Rf
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hex_r : ∃ r ∈ Icc R (R + M), r ∉ E := by
    by_contra hsub; push Not at hsub
    have hvol_le : volume (Icc R (R + M)) ≤ volume E := measure_mono hsub
    rw [Real.volume_Icc, add_sub_cancel_left] at hvol_le
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hvol_le.trans hvol_E)]
  obtain ⟨r, hr_mem, hr_not_mem⟩ := hex_r
  have hr_pos : 0 < r := hR_pos.trans_le hr_mem.1
  rw [Real.norm_of_nonneg (characteristic_nonneg hR1),
    Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le τ)]
  calc characteristic (fun z ↦ Complex.exp (g k₀ z)) ⊤ R
      ≤ Φ R := Finset.single_le_sum (f := fun k ↦ characteristic (fun z ↦ Complex.exp (g k z)) ⊤ R)
        (fun k _ ↦ characteristic_nonneg hR1) (Finset.mem_univ k₀)
    _ ≤ Φ r := hΦ_mono hR_pos hr_pos hr_mem.1
    _ ≤ C_tot * r ^ τ := hΦ_clean (hR_Rf.trans hr_mem.1) hr_not_mem
    _ ≤ C_tot * (2 * R) ^ τ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr_pos.le (by linarith [hr_mem.2]) hτ_pos.le) hCtot_nn
    _ = (C_tot * 2 ^ τ) * R ^ τ := by rw [Real.mul_rpow zero_le_two hR_pos.le]; ring

private lemma borelInhom_step (n : ℕ) (hn : 1 ≤ n)
    (ih : ∀ m < n, 1 ≤ m → BorelInhom m) (hhom : BorelHom n) : BorelInhom n := by
  intro f g hf hg hsum hord₁ hord₂
  by_cases hf_last : f (Fin.last n) = 0
  · have hsum0 : ∀ z : ℂ, (∑ j : Fin n, f j.castSucc z * Complex.exp (g j z)) = 0 := by
      intro z; rw [hsum z, hf_last, Pi.zero_apply]
    have hcast0 := hhom (fun j ↦ hf j.castSucc) hg hsum0
      (fun j k ↦ hord₁ j.castSucc k) (fun j h k hhk ↦ hord₂ j.castSucc hhk)
    exact Fin.lastCases hf_last hcast0
  · by_cases hex0 : ∃ j₀ : Fin n, f j₀.castSucc = 0
    · obtain ⟨j₀, hj₀⟩ := hex0
      rcases eq_or_lt_of_le hn with rfl | hn_gt
      · obtain rfl : j₀ = 0 := Subsingleton.elim j₀ 0
        have hlast0 : f (Fin.last 1) = 0 := by
          ext z; have hz := hsum z; rw [Fin.sum_univ_one] at hz
          rw [← hz, hj₀, Pi.zero_apply, zero_mul]
        exact absurd hlast0 hf_last
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm1 : 1 ≤ m := by omega
        let f' : Fin (m + 1) → ℂ → ℂ :=
          Fin.lastCases (f (Fin.last (m + 1))) (fun i : Fin m ↦ f (j₀.succAbove i).castSucc)
        let g' : Fin m → ℂ → ℂ := fun i ↦ g (j₀.succAbove i)
        have hf' : ∀ j : Fin (m + 1), Differentiable ℂ (f' j) := fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [f'] using hf (Fin.last (m + 1))
          · simpa [f'] using hf (j₀.succAbove i).castSucc
        have hg' : ∀ k : Fin m, Differentiable ℂ (g' k) := fun k ↦ hg (j₀.succAbove k)
        have hsum' : ∀ z : ℂ, (∑ i : Fin m, f' i.castSucc z * Complex.exp (g' i z)) =
            f' (Fin.last m) z := by
          intro z; have hz := hsum z
          rw [Fin.sum_univ_succAbove _ j₀, hj₀, Pi.zero_apply, zero_mul, zero_add] at hz
          simpa [f', g'] using hz
        have hord_eq : ∀ j : Fin (m + 1), ∃ j₁ : Fin (m + 2), nevanlinnaOrder (f' j) =
            nevanlinnaOrder (f j₁) := fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · exact ⟨Fin.last (m + 1), by simp [f']⟩
          · exact ⟨(j₀.succAbove i).castSucc, by simp [f']⟩
        have hord₁' : ∀ (j : Fin (m + 1)) (k : Fin m),
            nevanlinnaOrder (f' j) < nevanlinnaOrder (fun z ↦ Complex.exp (g' k z)) := by
          intro j k; obtain ⟨j₁, hj₁⟩ := hord_eq j; rw [hj₁]; exact hord₁ j₁ (j₀.succAbove k)
        have hord₂' : ∀ (j : Fin (m + 1)) {h k : Fin m}, h ≠ k →
            nevanlinnaOrder (f' j) < nevanlinnaOrder (fun z ↦ Complex.exp (g' h z - g' k z)) := by
          intro j h k hhk; obtain ⟨j₁, hj₁⟩ := hord_eq j; rw [hj₁]
          exact hord₂ j₁ (fun heq ↦ hhk ((Fin.strictMono_succAbove j₀).injective heq))
        have hres := ih m (Nat.lt_succ_self m) hm1 hf' hg' hsum' hord₁' hord₂'
        have hlast := hres (Fin.last m)
        dsimp only [f'] at hlast; rw [Fin.lastCases_last] at hlast
        exact absurd hlast hf_last
    · push Not at hex0
      have hf_ne : ∀ j : Fin (n + 1), f j ≠ 0 := Fin.lastCases hf_last hex0
      exact absurd (borelInhom_contradiction hn hf hg hsum hord₁ hord₂ hf_ne hhom) id

private lemma borelInhom_and_borelHom : ∀ n : ℕ, 1 ≤ n → BorelInhom n ∧ BorelHom n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hhom : BorelHom n := borelHom_of_borelInhom_lt n hn fun m hm hn_m ↦ (ih m hm hn_m).1
    exact ⟨borelInhom_step n hn (fun m hm hn_m ↦ (ih m hm hn_m).1) hhom, hhom⟩

/-- **Borel's Exponential Sum Linear Independence Theorem (inhomogeneous form)**:
for any `1 ≤ n`, entire functions `f : Fin (n + 1) → ℂ → ℂ` and `g : Fin n → ℂ → ℂ` satisfying
`∑ j : Fin n, f j.castSucc z * Complex.exp (g j z) = f (Fin.last n) z` for all `z : ℂ`, if
every `f j` has Nevanlinna order strictly smaller than every `Complex.exp ∘ g k` and every
difference exponential `z ↦ Complex.exp (g h z - g k z)` (`h ≠ k`), then `f j = 0` for all `j`. -/
theorem borel_sum_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : Fin (n + 1) → ℂ → ℂ} {g : Fin n → ℂ → ℂ}
    (hf : ∀ j : Fin (n + 1), Differentiable ℂ (f j))
    (hg : ∀ k : Fin n, Differentiable ℂ (g k))
    (hsum : ∀ z : ℂ, (∑ j : Fin n, f j.castSucc z * Complex.exp (g j z)) = f (Fin.last n) z)
    (hord₁ : ∀ (j : Fin (n + 1)) (k : Fin n),
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g k z)))
    (hord₂ : ∀ (j : Fin (n + 1)) {h k : Fin n}, h ≠ k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z))) :
    ∀ j : Fin (n + 1), f j = 0 :=
  (borelInhom_and_borelHom n hn).1 hf hg hsum hord₁ hord₂

/-- **Borel's Exponential Sum Linear Independence Theorem (pairwise-difference homogeneous form)**:
for `2 ≤ m`, entire functions `f, g : Fin m → ℂ → ℂ` satisfying
`∑ j : Fin m, f j z * Complex.exp (g j z) = 0` for all `z : ℂ`, if every `f j` has Nevanlinna
order strictly smaller than every pairwise difference exponential
`z ↦ Complex.exp (g h z - g k z)` (`h ≠ k`), then `f j = 0` for all `j` (allowing one exponent
`g k₀` to be constant). -/
theorem borel_homogeneous_sum_eq_zero_of_nevanlinnaOrder_sub_lt {m : ℕ} (hm : 2 ≤ m)
    {f g : Fin m → ℂ → ℂ}
    (hf : ∀ j : Fin m, Differentiable ℂ (f j))
    (hg : ∀ k : Fin m, Differentiable ℂ (g k))
    (hsum : ∀ z : ℂ, (∑ j : Fin m, f j z * Complex.exp (g j z)) = 0)
    (hord₂ : ∀ (j : Fin m) {h k : Fin m}, h ≠ k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z))) :
    ∀ j : Fin m, f j = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  let f' : Fin (n + 1) → ℂ → ℂ := Fin.lastCases (-f 0) (fun i : Fin n ↦ f i.succ)
  let g' : Fin n → ℂ → ℂ := fun i z ↦ g i.succ z - g 0 z
  have hf' : ∀ j : Fin (n + 1), Differentiable ℂ (f' j) := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [f'] using (hf 0).neg
    · simpa [f'] using hf i.succ
  have hg' : ∀ k : Fin n, Differentiable ℂ (g' k) := fun k ↦ (hg k.succ).sub (hg 0)
  have hsum' : ∀ z : ℂ, (∑ i : Fin n, f' i.castSucc z * Complex.exp (g' i z)) =
      f' (Fin.last n) z := by
    intro z; have hz := hsum z; rw [Fin.sum_univ_succ] at hz
    have hdiv : (f 0 z * Complex.exp (g 0 z) +
        ∑ i : Fin n, f i.succ z * Complex.exp (g i.succ z)) / Complex.exp (g 0 z) = 0 := by
      rw [hz, zero_div]
    rw [add_div, Finset.sum_div, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] at hdiv
    have hrew : (∑ i : Fin n, f' i.castSucc z * Complex.exp (g' i z)) =
        ∑ i : Fin n, f i.succ z * Complex.exp (g i.succ z) / Complex.exp (g 0 z) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [f', g', Complex.exp_sub, mul_div_assoc]
    rw [hrew]; dsimp only [f']; rw [Fin.lastCases_last, Pi.neg_apply]
    exact eq_neg_of_add_eq_zero_right hdiv
  have hord_eq : ∀ j : Fin (n + 1), ∃ j₀ : Fin (n + 1), nevanlinnaOrder (f' j) =
      nevanlinnaOrder (f j₀) := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact ⟨0, by simp [f']⟩
    · exact ⟨i.succ, by simp [f']⟩
  have hord₁' : ∀ (j : Fin (n + 1)) (k : Fin n),
      nevanlinnaOrder (f' j) < nevanlinnaOrder (fun z ↦ Complex.exp (g' k z)) := by
    intro j k; obtain ⟨j₀, hj₀⟩ := hord_eq j; rw [hj₀]; exact hord₂ j₀ (Fin.succ_ne_zero k)
  have hord₂' : ∀ (j : Fin (n + 1)) {h k : Fin n}, h ≠ k →
      nevanlinnaOrder (f' j) < nevanlinnaOrder (fun z ↦ Complex.exp (g' h z - g' k z)) := by
    intro j h k hhk; obtain ⟨j₀, hj₀⟩ := hord_eq j; rw [hj₀]
    have hsub : (fun z ↦ Complex.exp (g' h z - g' k z)) =
        fun z ↦ Complex.exp (g h.succ z - g k.succ z) := by ext z; dsimp only [g']; ring_nf
    rw [hsub]; exact hord₂ j₀ (fun heq ↦ hhk (Fin.succ_injective n heq))
  have hres := borel_sum_eq_zero hn1 hf' hg' hsum' hord₁' hord₂'
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have hlast := hres (Fin.last n)
    dsimp only [f'] at hlast; rw [Fin.lastCases_last, neg_eq_zero] at hlast; exact hlast
  · simpa [f'] using hres i.castSucc

/-- **Borel's Exponential Sum Linear Independence Theorem (homogeneous form)**:
for any `1 ≤ m`, entire functions `f, g : Fin m → ℂ → ℂ` satisfying
`∑ j : Fin m, f j z * Complex.exp (g j z) = 0` for all `z : ℂ`, if every `f j` has Nevanlinna
order strictly smaller than every `Complex.exp ∘ g k` and every difference exponential
`z ↦ Complex.exp (g h z - g k z)` (`h ≠ k`), then `f j = 0` for all `j`. -/
theorem borel_homogeneous_sum_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {f g : Fin m → ℂ → ℂ}
    (hf : ∀ j : Fin m, Differentiable ℂ (f j))
    (hg : ∀ k : Fin m, Differentiable ℂ (g k))
    (hsum : ∀ z : ℂ, (∑ j : Fin m, f j z * Complex.exp (g j z)) = 0)
    (hord₁ : ∀ (j k : Fin m),
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g k z)))
    (hord₂ : ∀ (j : Fin m) {h k : Fin m}, h ≠ k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z))) :
    ∀ j : Fin m, f j = 0 :=
  (borelInhom_and_borelHom m hm).2 hf hg hsum hord₁ hord₂

end BorelMain

/-! ### Section 4: Polynomial-Exponential Corollaries and Sharpness Witnesses -/

section PolynomialExponential

private lemma differentiable_poly_eval (P : Polynomial ℂ) : Differentiable ℂ P.eval := by
  have h : P.eval = fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i :=
    funext fun z ↦ P.eval_eq_sum_range z
  rw [h]; fun_prop

/-- For every complex polynomial `P : Polynomial ℂ`, the entire function
`z ↦ Complex.exp (P.eval z)` has Nevanlinna order equal to `P.natDegree`. -/
@[simp]
theorem nevanlinnaOrder_cexp_polynomial_eval (P : Polynomial ℂ) :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (P.eval z)) = P.natDegree := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp (P.eval z)
  have hF_diff : Differentiable ℂ F := Complex.differentiable_exp.comp (differentiable_poly_eval P)
  by_cases hn : P.natDegree = 0
  · rw [hn, Nat.cast_zero]
    have hP_const : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hF_const : F = fun _ ↦ Complex.exp (P.coeff 0) := by
      ext z; dsimp only [F]; conv_lhs => rw [hP_const]; simp
    refine nevanlinnaOrder_eq_zero_of_isBigO_log ?_
    change characteristic F ⊤ =O[atTop] Real.log
    rw [hF_const, characteristic_const]
    exact (isLittleO_const_left.mpr (.inr
      (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))).isBigO
  · set n : ℕ := P.natDegree
    have hle : nevanlinnaOrder F ≤ n := by
      have h1 : ((n : ℝ≥0) : ℝ≥0∞) = (n : ℝ≥0∞) := by simp
      rw [← h1, nevanlinnaOrder_le_coe_iff, NNReal.coe_natCast,
        hasOrderLE_iff_orderLE hF_diff (Nat.cast_nonneg n)]
      exact Complex.orderLE_cexp_polynomial_eval P
    refine le_antisymm hle ?_
    lift nevanlinnaOrder F to ℝ≥0 using (hle.trans_lt (ENNReal.natCast_lt_top n)).ne with σ hσ
    have hord : TauCeti.OrderLE F (σ : ℝ) :=
      (hasOrderLE_iff_orderLE hF_diff σ.coe_nonneg).mp (nevanlinnaOrder_le_coe_iff.mp hσ.ge)
    suffices hle_real : (n : ℝ) ≤ (σ : ℝ) by
      change ((n : ℝ≥0) : ℝ≥0∞) ≤ nevanlinnaOrder F
      rw [← hσ, ENNReal.coe_le_coe]; exact_mod_cast hle_real
    by_contra! hσ_lt
    let A' : ℝ := ((σ : ℝ) + n) / 2
    have hσA' : (σ : ℝ) < A' := by dsimp only [A']; linarith
    have hA'n : A' < n := by dsimp only [A']; linarith
    have hA'_pos : 0 < A' := by dsimp only [A']; linarith [σ.coe_nonneg]
    let a : ℂ := P.leadingCoeff
    have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun hP0 ↦ hn (by simp [n, hP0]))
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let u : ℂ := Complex.exp ((- (Complex.arg a : ℂ) / (n : ℂ)) * Complex.I)
    have hu_norm : ‖u‖ = 1 := by
      rw [Complex.norm_exp, show ((- (Complex.arg a : ℂ) / (n : ℂ)) * Complex.I).re = 0 by simp,
        Real.exp_zero]
    have ha_un : a * u ^ n = (‖a‖ : ℂ) := by
      dsimp only [u]; rw [← Complex.exp_nat_mul]
      have hexp_eq : (n : ℂ) * ((- (Complex.arg a : ℂ) / (n : ℂ)) * Complex.I) =
          - ((Complex.arg a : ℂ) * Complex.I) := by field_simp [Nat.cast_ne_zero.mpr hn]
      rw [hexp_eq, Complex.exp_neg]; conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I a]
      rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
    let M : ℝ := ∑ i ∈ Finset.range n, ‖P.coeff i‖
    have hray_tend : Tendsto (fun x : ℝ ↦ (x : ℂ) * u) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine (tendsto_id.congr' ?_).mono_right le_rfl
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, hu_norm, mul_one]; rfl
    have hO : (fun x : ℝ ↦ Real.exp ((‖a‖ / 2) * x ^ n)) =O[atTop]
        fun x : ℝ ↦ Real.exp (x ^ A') := by
      have h1 : (fun x : ℝ ↦ Real.exp ((‖a‖ / 2) * x ^ n)) =O[atTop]
          fun x : ℝ ↦ F ((x : ℂ) * u) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (max 1 (2 * M / ‖a‖ + 1))] with x hx
        have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
        have hx0 : 0 ≤ x := zero_le_one.trans hx1
        have hx_M : 2 * M / ‖a‖ + 1 ≤ x := (le_max_right _ _).trans hx
        have hP_eq : P.eval ((x : ℂ) * u) =
            (∑ i ∈ Finset.range n, P.coeff i * ((x : ℂ) * u) ^ i) +
              ((‖a‖ * x ^ n : ℝ) : ℂ) := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]; congr 1
          have hlead : P.coeff n = a := rfl
          rw [hlead, mul_pow, mul_comm ((x : ℂ) ^ n) (u ^ n), ← mul_assoc, ha_un]; push_cast; ring
        have hre_eq : (P.eval ((x : ℂ) * u)).re =
            (∑ i ∈ Finset.range n, P.coeff i * ((x : ℂ) * u) ^ i).re + ‖a‖ * x ^ n := by
          rw [hP_eq, Complex.add_re, Complex.ofReal_re]
        have hsum_norm : ‖∑ i ∈ Finset.range n, P.coeff i * ((x : ℂ) * u) ^ i‖ ≤
            M * x ^ (n - 1) := by
          calc ‖∑ i ∈ Finset.range n, P.coeff i * ((x : ℂ) * u) ^ i‖
              ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * ((x : ℂ) * u) ^ i‖ := norm_sum_le _ _
            _ = ∑ i ∈ Finset.range n, ‖P.coeff i‖ * x ^ i := Finset.sum_congr rfl fun i _ ↦ by
              rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0,
                hu_norm, mul_one]
            _ ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * x ^ (n - 1) :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hx1 (Nat.le_pred_of_lt (Finset.mem_range.mp hi)))
                (norm_nonneg _)
            _ = M * x ^ (n - 1) := by rw [← Finset.sum_mul]
        have hre_sum : -(M * x ^ (n - 1)) ≤
            (∑ i ∈ Finset.range n, P.coeff i * ((x : ℂ) * u) ^ i).re := by
          have habs := Complex.abs_re_le_norm (∑ i ∈ Finset.range n, P.coeff i * ((x : ℂ) * u) ^ i)
          linarith [(abs_le.mp (habs.trans hsum_norm)).1]
        have hM_le : M * x ^ (n - 1) ≤ (‖a‖ / 2) * x ^ n := by
          have hpow_succ : x ^ n = x ^ (n - 1) * x := by
            conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), pow_succ]
          rw [div_add_one ha_pos.ne'] at hx_M
          have h1' : 2 * M + ‖a‖ ≤ x * ‖a‖ := (div_le_iff₀ ha_pos).mp hx_M
          rw [hpow_succ]; nlinarith [pow_nonneg hx0 (n - 1)]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        change Real.exp ((‖a‖ / 2) * x ^ n) ≤ ‖Complex.exp (P.eval ((x : ℂ) * u))‖
        rw [Complex.norm_exp, Real.exp_le_exp]; linarith
      have h2 : (fun x : ℝ ↦ F ((x : ℂ) * u)) =O[atTop] fun x : ℝ ↦ Real.exp (x ^ A') := by
        refine ((TauCeti.orderLE_def.mp hord A' hσA').comp_tendsto hray_tend).trans_eventuallyEq ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx0
        dsimp only [Function.comp_apply]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0, hu_norm, mul_one]
      exact h1.trans h2
    rw [Real.isBigO_exp_comp_exp_comp] at hO
    have htend : Tendsto (fun x : ℝ ↦ (‖a‖ / 2) * x ^ n - x ^ A') atTop atTop := by
      have hfactor : (fun x : ℝ ↦ (‖a‖ / 2) * x ^ n - x ^ A') =ᶠ[atTop]
          fun x : ℝ ↦ x ^ A' * ((‖a‖ / 2) * x ^ ((n : ℝ) - A') - 1) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
        have hpow_eq : x ^ n = x ^ A' * x ^ ((n : ℝ) - A') := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hx1), add_sub_cancel, Real.rpow_natCast]
        rw [hpow_eq]; ring
      have hinner : Tendsto (fun x : ℝ ↦ (‖a‖ / 2) * x ^ ((n : ℝ) - A') - 1) atTop atTop := by
        have hbase : Tendsto (fun x : ℝ ↦ (‖a‖ / 2) * x ^ ((n : ℝ) - A')) atTop atTop :=
          (tendsto_rpow_atTop (sub_pos.mpr hA'n)).const_mul_atTop (half_pos ha_pos)
        rw [Filter.tendsto_atTop] at hbase ⊢; intro b
        filter_upwards [hbase (b + 1)] with x hx; linarith
      exact Tendsto.congr' hfactor.symm ((tendsto_rpow_atTop hA'_pos).atTop_mul_atTop₀ hinner)
    exact not_isBoundedUnder_of_tendsto_atTop htend hO

/-- Two complex polynomials `P, Q : Polynomial ℂ` have identical exponentials everywhere on `ℂ`
if and only if `P - Q` is an integer multiple of `2 * π * I`. -/
theorem cexp_polynomial_eq_cexp_polynomial_iff {P Q : Polynomial ℂ} :
    (∀ z : ℂ, Complex.exp (P.eval z) = Complex.exp (Q.eval z)) ↔
      ∃ k : ℤ, P = Q + Polynomial.C (2 * k * Real.pi * Complex.I) := by
  constructor
  · intro h; let R : Polynomial ℂ := P - Q
    have hR_one : (fun z : ℂ ↦ Complex.exp (R.eval z)) = fun _ : ℂ ↦ (1 : ℂ) := by
      ext z; simp only [R, Polynomial.eval_sub, Complex.exp_sub, h z,
        div_self (Complex.exp_ne_zero _)]
    have hord0 : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (R.eval z)) = 0 := by
      rw [hR_one]; refine nevanlinnaOrder_eq_zero_of_isBigO_log ?_
      rw [characteristic_const]; simp only [norm_one, posLog_one]; exact isBigO_zero _ _
    rw [nevanlinnaOrder_cexp_polynomial_eval R, Nat.cast_eq_zero] at hord0
    have hR_const : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hord0
    have hexp0 : Complex.exp (R.coeff 0) = 1 := by
      have hz : Complex.exp (R.eval 0) = 1 := congrFun hR_one 0
      rw [hR_const] at hz; simpa using hz
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp0
    refine ⟨k, eq_add_of_sub_eq' ?_⟩; change R = _; rw [hR_const, hk]; congr 1; ring
  · rintro ⟨k, rfl⟩ z; simp only [Polynomial.eval_add, Polynomial.eval_C]
    rw [Complex.exp_add,
      show (2 : ℂ) * k * Real.pi * Complex.I = k * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Polynomial-exponential independence for entire functions of order `< 1`**: if
`P : Fin m → Polynomial ℂ` has pairwise non-constant differences `1 ≤ (P i - P j).natDegree`,
and `f : Fin m → ℂ → ℂ` are entire functions with `nevanlinnaOrder (f j) < 1` satisfying
`∑ j : Fin m, f j z * Complex.exp ((P j).eval z) = 0` for all `z : ℂ`, then `f j = 0` for all `j`.
-/
theorem sum_cexp_polynomial_eq_zero_of_order_lt_one {m : ℕ} {P : Fin m → Polynomial ℂ}
    (hP : Pairwise fun i j ↦ 1 ≤ (P i - P j).natDegree)
    {f : Fin m → ℂ → ℂ} (hf : ∀ j, Differentiable ℂ (f j))
    (hord : ∀ j, nevanlinnaOrder (f j) < 1)
    (hsum : ∀ z : ℂ, (∑ j : Fin m, f j z * Complex.exp ((P j).eval z)) = 0) :
    ∀ j : Fin m, f j = 0 := by
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    exact fun j ↦ j.elim0
  · intro j; fin_cases j; ext z; have hz := hsum z; rw [Fin.sum_univ_one] at hz
    exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
  · refine borel_homogeneous_sum_eq_zero_of_nevanlinnaOrder_sub_lt hm2 hf
      (fun k ↦ differentiable_poly_eval (P k)) hsum fun j h k hhk ↦ ?_
    have hsub : (fun z ↦ Complex.exp ((P h).eval z - (P k).eval z)) =
        fun z ↦ Complex.exp ((P h - P k).eval z) := funext fun z ↦ by simp
    rw [hsub, nevanlinnaOrder_cexp_polynomial_eval]
    exact (hord j).trans_le (by exact_mod_cast hP hhk)

/-- **Polynomial-exponential linear independence**: if `P : Fin m → Polynomial ℂ` has pairwise
non-constant differences `1 ≤ (P i - P j).natDegree`, then a finite sum
`∑ j : Fin m, (f j).eval z * Complex.exp ((P j).eval z)` with `f : Fin m → Polynomial ℂ` vanishes
identically on `ℂ` if and only if `f j = 0` for all `j`. -/
theorem sum_cexp_polynomial_eq_zero_iff {m : ℕ} {P : Fin m → Polynomial ℂ}
    (hP : Pairwise fun i j ↦ 1 ≤ (P i - P j).natDegree) {f : Fin m → Polynomial ℂ} :
    (∀ z : ℂ, (∑ j : Fin m, (f j).eval z * Complex.exp ((P j).eval z)) = 0) ↔
      ∀ j : Fin m, f j = 0 := by
  refine ⟨fun hsum j ↦ ?_, fun h0 z ↦ by simp [h0]⟩
  have hord : ∀ i : Fin m, nevanlinnaOrder (f i).eval < 1 := fun i ↦ by
    rw [nevanlinnaOrder_polynomial_eval]; exact zero_lt_one
  have heval0 := sum_cexp_polynomial_eq_zero_of_order_lt_one hP
    (fun i ↦ differentiable_poly_eval (f i)) hord hsum j
  exact Polynomial.funext fun z ↦ by simpa using congrFun heval0 z

/-- **Linear-exponential independence with polynomial coefficients**: for pairwise distinct
frequencies `μ : Fin m → ℂ` and arbitrary shifts `ν : Fin m → ℂ`, a finite exponential sum
`∑ j : Fin m, (f j).eval z * Complex.exp (μ j * z + ν j)` with `f : Fin m → Polynomial ℂ`
vanishes identically on `ℂ` if and only if `f j = 0` for all `j`. -/
theorem sum_cexp_linear_eq_zero_iff {m : ℕ} {μ ν : Fin m → ℂ}
    (hμ : Pairwise fun i j ↦ μ i ≠ μ j) {f : Fin m → Polynomial ℂ} :
    (∀ z : ℂ, (∑ j : Fin m, (f j).eval z * Complex.exp (μ j * z + ν j)) = 0) ↔
      ∀ j : Fin m, f j = 0 := by
  let P : Fin m → Polynomial ℂ := fun j ↦ Polynomial.C (μ j) * Polynomial.X + Polynomial.C (ν j)
  have hP : Pairwise fun i j ↦ 1 ≤ (P i - P j).natDegree := fun i j hij ↦ by
    have hsub : P i - P j = Polynomial.C (μ i - μ j) * Polynomial.X + Polynomial.C (ν i - ν j) := by
      dsimp only [P]; simp only [map_sub]; ring
    dsimp only; rw [hsub, Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X _ (sub_ne_zero.mpr (hμ hij))]
  simpa [P] using sum_cexp_polynomial_eq_zero_iff hP (f := f)

/-- **Linear independence of distinct complex exponentials**: for pairwise distinct frequencies
`μ : Fin m → ℂ`, a finite linear combination `∑ j : Fin m, c j * Complex.exp (μ j * z)` with
`c : Fin m → ℂ` vanishes identically on `ℂ` if and only if `c j = 0` for all `j`. -/
theorem sum_const_mul_cexp_eq_zero_iff {m : ℕ} {μ : Fin m → ℂ}
    (hμ : Pairwise fun i j ↦ μ i ≠ μ j) {c : Fin m → ℂ} :
    (∀ z : ℂ, (∑ j : Fin m, c j * Complex.exp (μ j * z)) = 0) ↔ ∀ j : Fin m, c j = 0 := by
  simpa using sum_cexp_linear_eq_zero_iff (ν := 0) hμ (f := fun j ↦ Polynomial.C (c j))

/-! #### Benchmark and Sharpness Witnesses -/

/-- Two-term polynomial-exponential independence benchmark: for distinct `μ₁ ≠ μ₂` and
`f₁, f₂ : Polynomial ℂ`,
`(∀ z, f₁.eval z * Complex.exp (μ₁ * z) + f₂.eval z * Complex.exp (μ₂ * z) = 0)`
implies `f₁ = 0` and `f₂ = 0`. -/
theorem cexp_linear_independent_pair {μ₁ μ₂ : ℂ} (hμ : μ₁ ≠ μ₂) {f₁ f₂ : Polynomial ℂ}
    (h : ∀ z : ℂ, f₁.eval z * Complex.exp (μ₁ * z) + f₂.eval z * Complex.exp (μ₂ * z) = 0) :
    f₁ = 0 ∧ f₂ = 0 := by
  have hp : Pairwise fun i j : Fin 2 ↦ ![μ₁, μ₂] i ≠ ![μ₁, μ₂] j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hμ.symm]
  have hsum : ∀ z : ℂ,
      (∑ j : Fin 2, (![f₁, f₂] j).eval z * Complex.exp (![μ₁, μ₂] j * z + ![0, 0] j)) = 0 := by
    intro z; simpa [Fin.sum_univ_two] using h z
  have hall := (sum_cexp_linear_eq_zero_iff hp).mp hsum
  exact ⟨by simpa using hall 0, by simpa using hall 1⟩

/-- Sharpness witness for the degree hypothesis `1 ≤ (P i - P j).natDegree`: taking
`P₀ = 0` and `P₁ = Polynomial.C (2 * Real.pi * Complex.I)` gives `P₀ ≠ P₁` with
`(P₀ - P₁).natDegree = 0`, yet
`1 * Complex.exp (P₀.eval z) + (-1) * Complex.exp (P₁.eval z) = 0` for all `z : ℂ`. -/
theorem exists_cexp_polynomial_sum_eq_zero_of_diff_natDegree_zero :
    ∃ (P : Fin 2 → Polynomial ℂ) (f : Fin 2 → Polynomial ℂ),
      P 0 ≠ P 1 ∧ (P 0 - P 1).natDegree = 0 ∧
      (∀ z : ℂ, (∑ j : Fin 2, (f j).eval z * Complex.exp ((P j).eval z)) = 0) ∧
      f 0 ≠ 0 := by
  let P : Fin 2 → Polynomial ℂ := ![0, Polynomial.C (2 * Real.pi * Complex.I)]
  let f : Fin 2 → Polynomial ℂ := ![1, -1]
  refine ⟨P, f, ?_, ?_, ?_, ?_⟩
  · intro h01; have heval := congrArg (fun Q : Polynomial ℂ ↦ Q.eval 0) h01
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_zero,
      Polynomial.eval_C] at heval
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero heval.symm
  · change (0 - Polynomial.C (2 * (Real.pi : ℂ) * Complex.I)).natDegree = 0
    rw [zero_sub, Polynomial.natDegree_neg, Polynomial.natDegree_C]
  · intro z; rw [Fin.sum_univ_two]
    simp only [P, f, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_zero,
      Polynomial.eval_one, Polynomial.eval_neg, Polynomial.eval_C, Complex.exp_zero,
      Complex.exp_two_pi_mul_I]; ring
  · simp only [f, Matrix.cons_val_zero, ne_eq, one_ne_zero, not_false_eq_true]

/-- Sharpness witness for the strict Nevanlinna order inequality `<` in `borel_sum_eq_zero`:
taking `f 0 = Complex.exp`, `g 0 = fun z ↦ -z`, and `f 1 = fun _ ↦ 1` satisfies
`f 0 z * Complex.exp (g 0 z) = f 1 z` everywhere on `ℂ` and `nevanlinnaOrder (f j) ≤
nevanlinnaOrder (fun z ↦ Complex.exp (g 0 z)) = 1` for all `j : Fin 2`, yet `f 1 ≠ 0`. -/
theorem exists_sum_eq_zero_of_nevanlinnaOrder_eq :
    ∃ (f : Fin 2 → ℂ → ℂ) (g : Fin 1 → ℂ → ℂ),
      (∀ j, Differentiable ℂ (f j)) ∧ (∀ k, Differentiable ℂ (g k)) ∧
      (∀ z : ℂ, (∑ j : Fin 1, f j.castSucc z * Complex.exp (g j z)) = f (Fin.last 1) z) ∧
      (∀ (j : Fin 2) (k : Fin 1),
        nevanlinnaOrder (f j) ≤ nevanlinnaOrder (fun z ↦ Complex.exp (g k z))) ∧
      f (Fin.last 1) ≠ 0 := by
  let f : Fin 2 → ℂ → ℂ := ![Complex.exp, fun _ ↦ 1]
  let g : Fin 1 → ℂ → ℂ := ![fun z ↦ -z]
  have hord_exp_neg : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (-z)) = 1 := by
    have heq : (fun z : ℂ ↦ Complex.exp (-z)) = Complex.exp⁻¹ := by ext z; simp [Complex.exp_neg]
    rw [heq, nevanlinnaOrder_inv (fun z ↦ Complex.differentiable_exp.analyticAt z |>.meromorphicAt),
      nevanlinnaOrder_cexp]
  refine ⟨f, g, fun j ↦ ?_, fun k ↦ ?_, fun z ↦ by simp [f, g, ← Complex.exp_add],
    fun j k ↦ ?_, fun h0 ↦ by simpa [f] using congrFun h0 0⟩
  · fin_cases j <;> [exact Complex.differentiable_exp; exact differentiable_const (1 : ℂ)]
  · fin_cases k; exact differentiable_neg
  · fin_cases k; change nevanlinnaOrder (f j) ≤ nevanlinnaOrder (fun z ↦ Complex.exp (-z))
    rw [hord_exp_neg]; fin_cases j
    · simp [f]
    · have h1 : (fun _ : ℂ ↦ (1 : ℂ)) = (Polynomial.C (1 : ℂ)).eval := funext fun _ ↦ by simp
      change nevanlinnaOrder (fun _ : ℂ ↦ (1 : ℂ)) ≤ 1
      rw [h1, nevanlinnaOrder_polynomial_eval]; exact zero_le_one

end PolynomialExponential

end ValueDistribution
