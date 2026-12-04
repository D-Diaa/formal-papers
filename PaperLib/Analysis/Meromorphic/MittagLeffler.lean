module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.Analysis.Meromorphic.PrincipalPart

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Meromorphic.Continuation

/-!
# Normal-Form Polar Tails, Rational Partial Fractions, and Mittag-Leffler Synthesis on `ℂ`

Let `𝕜` be a nontrivially normed field. Evaluating a polynomial `P : 𝕜[X]` without constant term at
`(z - a)⁻¹` defines the global polar tail `TauCeti.polarTail a P`, which takes the canonical value
`P.eval 0 = 0` at the pole `z = a` and is therefore automatically in meromorphic normal form on all
of `𝕜`, analytic away from `a`, vanishing along the cobounded filter, and realizing the prescribed
principal part `P` at `a` (and `0` elsewhere).

Over `ℂ`, combining global polar tails with Liouville's polynomial-growth theorem yields the unique
global partial-fraction decomposition of any meromorphic function on `ℂ` with finitely many poles
and polynomial growth at infinity into a polynomial plus its polar tails. Subtracting adaptive
Cauchy–Taylor polynomial compensators `TauCeti.taylorCompensator` at the origin produces
Mittag-Leffler summands `TauCeti.mittagLefflerTerm` whose geometric Cauchy tail bounds assemble
along any closed discrete set `S ⊆ ℂ` into a whole-plane normal-form meromorphic function realizing
arbitrary prescribed principal parts, unique up to an entire function.

## Main declarations

- `TauCeti.polarTail`: global polar tail `z ↦ P.eval (z - a)⁻¹` over a nontrivially normed field.
- `TauCeti.meromorphicNFAt_polarTail`, `TauCeti.meromorphicNFOn_polarTail`,
  `TauCeti.tendsto_polarTail_cobounded`, `TauCeti.principalPart_mk_polarTail_self`,
  `TauCeti.principalPart_mk_polarTail_of_ne`: normal-form, cobounded decay, and principal-part
  calculus of global polar tails.
- `TauCeti.existsUnique_polynomial_polarTail_decomposition`,
  `TauCeti.eq_of_polarTail_decomposition_codiscrete`: global higher-order partial-fraction
  decomposition and full uniqueness of polynomial and polar parts on `ℂ`.
- `TauCeti.taylorCompensator`, `TauCeti.mittagLefflerTerm`,
  `TauCeti.exists_norm_mittagLefflerTerm_le`: Cauchy–Taylor polynomial compensator, Mittag-Leffler
  summand, and geometric Cauchy remainder estimate on `‖z‖ ≤ ‖a‖ / 4`.
- `TauCeti.exists_meromorphicNFOn_principalPart_eq`,
  `TauCeti.meromorphic_principalPart_eq_iff_exists_entire`,
  `TauCeti.eq_toMeromorphicNFOn_add_of_meromorphicNFOn_of_codiscrete`,
  `TauCeti.eq_add_of_meromorphicNFOn_of_codiscrete_of_eq_zero`: Mittag-Leffler's theorem on
  `ℂ` and classification of solutions up to entire functions.
- `TauCeti.exists_meromorphicNFOn_simplePoles_intCast`: non-vacuity witness realizing prescribed
  simple poles at every rational integer along `ℤ ⊆ ℂ`.
-/

public section

open Asymptotics Bornology Filter Function Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace TauCeti

/-! ### Global Polar Tails over a Nontrivially Normed Field -/

section PolarTail

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The global polar tail at `a : 𝕜` associated to `P : 𝕜[X]`, defined by evaluating `P` at
`(z - a)⁻¹` (taking the value `P.eval 0` at `z = a`). -/
noncomputable def polarTail (a : 𝕜) (P : 𝕜[X]) (z : 𝕜) : 𝕜 :=
  P.eval (z - a)⁻¹

/-- Definitional unfolding of `TauCeti.polarTail`. -/
theorem polarTail_def (a : 𝕜) (P : 𝕜[X]) :
    polarTail a P = fun z ↦ P.eval (z - a)⁻¹ :=
  (rfl)

/-- Pointwise evaluation of `polarTail a P` at `z` yields `P.eval (z - a)⁻¹`. -/
@[simp, grind =]
theorem polarTail_apply (a : 𝕜) (P : 𝕜[X]) (z : 𝕜) :
    polarTail a P z = P.eval (z - a)⁻¹ :=
  (rfl)

/-- The global polar tail of the zero polynomial vanishes identically. -/
@[simp]
theorem polarTail_zero (a : 𝕜) : polarTail a (0 : 𝕜[X]) = 0 := by
  ext z
  simp

/-- Global polar tails depend additively on the polynomial `P`. -/
theorem polarTail_add (a : 𝕜) (P Q : 𝕜[X]) :
    polarTail a (P + Q) = polarTail a P + polarTail a Q := by
  ext z
  simp

/-- Global polar tails commute with scalar multiplication on `𝕜[X]`. -/
theorem polarTail_smul (a : 𝕜) (c : 𝕜) (P : 𝕜[X]) :
    polarTail a (c • P) = c • polarTail a P := by
  ext z
  simp [Polynomial.smul_eq_C_mul]

/-- Off the centre `a`, `polarTail a P` is analytic. -/
theorem analyticAt_polarTail_of_ne {a x : 𝕜} (P : 𝕜[X]) (h : x ≠ a) :
    AnalyticAt 𝕜 (polarTail a P) x :=
  (AnalyticOnNhd.eval_polynomial (𝕜 := 𝕜) P (x - a)⁻¹ (mem_univ _)).comp
    (f := fun z ↦ (z - a)⁻¹) ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h))

/-- Every global polar tail `polarTail a P` is meromorphic on the whole field `𝕜`. -/
theorem meromorphic_polarTail (a : 𝕜) (P : 𝕜[X]) :
    Meromorphic (polarTail a P) := by
  intro x
  by_cases hx : x = a
  · subst hx
    rw [polarTail_def]
    exact Polynomial.meromorphicAt_eval_inv_sub P x
  · exact (analyticAt_polarTail_of_ne P hx).meromorphicAt

/-- When `P.coeff 0 = 0`, `polarTail a P` is in meromorphic normal form at every point `x : 𝕜`. -/
theorem meromorphicNFAt_polarTail {a : 𝕜} {P : 𝕜[X]} (hP : P.coeff 0 = 0) (x : 𝕜) :
    MeromorphicNFAt (polarTail a P) x := by
  by_cases hx : x = a
  · subst hx
    by_cases hP0 : P = 0
    · subst hP0
      rw [polarTail_zero]
      exact analyticAt_const.meromorphicNFAt
    · rw [meromorphicNFAt_iff_analyticAt_or]
      right
      refine ⟨meromorphic_polarTail x P x, ?_, ?_⟩
      · rw [polarTail_def, meromorphicOrderAt_eval_inv_sub hP0 x]
        have hd : 0 < P.natDegree := Nat.pos_of_ne_zero fun hd0 ↦ hP0 <| by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hP, C_0]
        exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr hd)
      · rw [polarTail_apply, sub_self, inv_zero, ← coeff_zero_eq_eval_zero, hP]
  · exact (analyticAt_polarTail_of_ne P hx).meromorphicNFAt

/-- When `P.coeff 0 = 0`, `polarTail a P` is in meromorphic normal form on any set `U : Set 𝕜`. -/
theorem meromorphicNFOn_polarTail {a : 𝕜} {P : 𝕜[X]} (hP : P.coeff 0 = 0) (U : Set 𝕜) :
    MeromorphicNFOn (polarTail a P) U :=
  fun x _ ↦ meromorphicNFAt_polarTail hP x

/-- When `P.coeff 0 = 0`, `polarTail a P` tends to `0` along the cobounded filter of `𝕜`. -/
theorem tendsto_polarTail_cobounded {a : 𝕜} {P : 𝕜[X]} (hP : P.coeff 0 = 0) :
    Tendsto (polarTail a P) (cobounded 𝕜) (𝓝 0) := by
  have h1 : Tendsto (fun z : 𝕜 ↦ (z - a)⁻¹) (cobounded 𝕜) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded a)
  have h2 : Tendsto (fun w : 𝕜 ↦ P.eval w) (𝓝 0) (𝓝 0) := by
    simpa only [← coeff_zero_eq_eval_zero, hP] using
      (AnalyticOnNhd.eval_polynomial (𝕜 := 𝕜) P 0 (mem_univ 0)).continuousAt.tendsto
  exact h2.comp h1

/-- The punctured meromorphic germ of `polarTail a P` at `a` equals `evalInvSub a P`. -/
theorem mk_polarTail_self (a : 𝕜) (P : 𝕜[X]) :
    meromorphicGerms.mk (polarTail a P) (meromorphic_polarTail a P a) =
      meromorphicGerms.evalInvSub a P := by
  apply Subtype.ext
  rw [meromorphicGerms.coe_mk, Polynomial.coe_evalInvSub, polarTail_def]

/-- When `P.coeff 0 = 0`, the principal part of `polarTail a P` at `a` is `P`. -/
theorem principalPart_mk_polarTail_self {a : 𝕜} {P : 𝕜[X]} (hP : P.coeff 0 = 0) :
    meromorphicGerms.principalPart
      (meromorphicGerms.mk (polarTail a P) (meromorphic_polarTail a P a)) = P := by
  rw [mk_polarTail_self, meromorphicGerms.principalPart_evalInvSub_of_coeff_zero hP]

/-- At any point `b ≠ a`, the principal part of `polarTail a P` vanishes. -/
theorem principalPart_mk_polarTail_of_ne {a b : 𝕜} (P : 𝕜[X]) (hba : b ≠ a) :
    meromorphicGerms.principalPart
      (meromorphicGerms.mk (polarTail a P) (meromorphic_polarTail a P b)) = 0 := by
  rw [meromorphicGerms.principalPart_mk_eq_zero_iff]
  exact (analyticAt_polarTail_of_ne P hba).meromorphicOrderAt_nonneg

end PolarTail

/-! ### Global Higher-Order Partial-Fraction Decomposition on `ℂ` -/

section PartialFractions

private lemma mk_finset_sum {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}
    (S : Finset ι) (g : ι → 𝕜 → 𝕜) (hg : ∀ s, MeromorphicAt (g s) a) :
    meromorphicGerms.mk (fun z ↦ ∑ s ∈ S, g s z)
      (MeromorphicAt.fun_sum fun s _ ↦ hg s) =
      ∑ s ∈ S, meromorphicGerms.mk (g s) (hg s) := by
  apply Subtype.ext
  have hsum : (fun z ↦ ∑ s ∈ S, g s z) = ∑ s ∈ S, g s :=
    funext fun z ↦ (Finset.sum_apply z S g).symm
  rw [meromorphicGerms.coe_mk, hsum]
  push_cast
  simpa only [meromorphicGerms.coe_mk, Germ.coe_coeRingHom] using
    map_sum (Germ.coeRingHom (𝓝[≠] a)) g S

private lemma mk_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}
    {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    meromorphicGerms.mk (f - g) (hf.sub hg) =
      meromorphicGerms.mk f hf - meromorphicGerms.mk g hg := by
  apply Subtype.ext
  simp only [meromorphicGerms.coe_mk, AddSubgroupClass.coe_sub, Germ.coe_sub]

private lemma principalPart_sum_polarTail_mem {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (S : Finset 𝕜) (P : 𝕜 → 𝕜[X]) (hP : ∀ s ∈ S, (P s).coeff 0 = 0) {a : 𝕜} (ha : a ∈ S) :
    meromorphicGerms.principalPart
      (meromorphicGerms.mk (fun z ↦ ∑ s ∈ S, polarTail s (P s) z)
        (MeromorphicAt.fun_sum fun s _ ↦ meromorphic_polarTail s (P s) a)) = P a := by
  rw [mk_finset_sum S (fun s ↦ polarTail s (P s)) (fun s ↦ meromorphic_polarTail s (P s) a),
    map_sum, Finset.sum_eq_single a]
  · exact principalPart_mk_polarTail_self (hP a ha)
  · intro s _ hsa
    exact principalPart_mk_polarTail_of_ne (P s) hsa.symm
  · intro ha'
    exact absurd ha ha'

private lemma principalPart_sum_polarTail_notMem {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (S : Finset 𝕜) (P : 𝕜 → 𝕜[X]) {a : 𝕜} (ha : a ∉ S) :
    meromorphicGerms.principalPart
      (meromorphicGerms.mk (fun z ↦ ∑ s ∈ S, polarTail s (P s) z)
        (MeromorphicAt.fun_sum fun s _ ↦ meromorphic_polarTail s (P s) a)) = 0 := by
  rw [mk_finset_sum S (fun s ↦ polarTail s (P s)) (fun s ↦ meromorphic_polarTail s (P s) a),
    map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  exact principalPart_mk_polarTail_of_ne (P s) (fun h ↦ ha (h ▸ hs))

/-- **Uniqueness of global partial-fraction decompositions on `ℂ`.** If two sums of a polynomial
and constant-term-free polar tails over `S : Finset ℂ` agree along the codiscrete filter of `ℂ`,
then both the polynomials at infinity and all polar-tail polynomials on `S` coincide. -/
theorem eq_of_polarTail_decomposition_codiscrete {S : Finset ℂ}
    {Q₁ Q₂ : ℂ[X]} {P₁ P₂ : ℂ → ℂ[X]}
    (hP₁ : ∀ s ∈ S, (P₁ s).coeff 0 = 0) (hP₂ : ∀ s ∈ S, (P₂ s).coeff 0 = 0)
    (heq : (fun z ↦ Q₁.eval z + ∑ s ∈ S, polarTail s (P₁ s) z) =ᶠ[Filter.codiscrete ℂ]
      (fun z ↦ Q₂.eval z + ∑ s ∈ S, polarTail s (P₂ s) z)) :
    Q₁ = Q₂ ∧ ∀ s ∈ S, P₁ s = P₂ s := by
  have hP_eq : ∀ s ∈ S, P₁ s = P₂ s := by
    intro s hs
    have hnhds : ((fun z ↦ Q₁.eval z) + fun z ↦ ∑ t ∈ S, polarTail t (P₁ t) z) =ᶠ[𝓝[≠] s]
        ((fun z ↦ Q₂.eval z) + fun z ↦ ∑ t ∈ S, polarTail t (P₂ t) z) :=
      eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp heq s
    have hQ1 : AnalyticAt ℂ (fun z ↦ Q₁.eval z) s :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q₁ s (mem_univ s)
    have hQ2 : AnalyticAt ℂ (fun z ↦ Q₂.eval z) s :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q₂ s (mem_univ s)
    have hm1 : MeromorphicAt (fun z ↦ ∑ t ∈ S, polarTail t (P₁ t) z) s :=
      MeromorphicAt.fun_sum fun t _ ↦ meromorphic_polarTail t (P₁ t) s
    have hm2 : MeromorphicAt (fun z ↦ ∑ t ∈ S, polarTail t (P₂ t) z) s :=
      MeromorphicAt.fun_sum fun t _ ↦ meromorphic_polarTail t (P₂ t) s
    have hmk := (meromorphicGerms.mk_eq_mk_iff (hf := hQ1.meromorphicAt.add hm1)
      (hg := hQ2.meromorphicAt.add hm2)).mpr hnhds
    have hpp := congrArg meromorphicGerms.principalPart hmk
    have hppQ1 : meromorphicGerms.principalPart (meromorphicGerms.mk _ hQ1.meromorphicAt) = 0 :=
      (meromorphicGerms.principalPart_mk_eq_zero_iff hQ1.meromorphicAt).mpr
        hQ1.meromorphicOrderAt_nonneg
    have hppQ2 : meromorphicGerms.principalPart (meromorphicGerms.mk _ hQ2.meromorphicAt) = 0 :=
      (meromorphicGerms.principalPart_mk_eq_zero_iff hQ2.meromorphicAt).mpr
        hQ2.meromorphicOrderAt_nonneg
    rw [meromorphicGerms.mk_add hQ1.meromorphicAt hm1,
      meromorphicGerms.mk_add hQ2.meromorphicAt hm2, map_add, map_add,
      hppQ1, hppQ2, zero_add, zero_add,
      principalPart_sum_polarTail_mem S P₁ hP₁ hs,
      principalPart_sum_polarTail_mem S P₂ hP₂ hs] at hpp
    exact hpp
  refine ⟨?_, hP_eq⟩
  have hsum_eq : ∀ z, ∑ s ∈ S, polarTail s (P₁ s) z = ∑ s ∈ S, polarTail s (P₂ s) z :=
    fun z ↦ Finset.sum_congr rfl fun s hs ↦ by rw [hP_eq s hs]
  have hQ_codisc : (fun z ↦ Q₁.eval z) =ᶠ[Filter.codiscrete ℂ] (fun z ↦ Q₂.eval z) := by
    filter_upwards [heq] with z hz
    rw [hsum_eq z] at hz
    exact add_right_cancel hz
  have hQ_nhds : (fun z ↦ Q₁.eval z) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z ↦ Q₂.eval z) :=
    eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hQ_codisc 0
  apply Polynomial.funext
  intro z
  exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q₁).meromorphicNFOn.eqOn_of_isPreconnected
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q₂).meromorphicNFOn
    isPreconnected_univ (mem_univ 0) hQ_nhds (mem_univ z)

/-- **Global higher-order partial-fraction decomposition on `ℂ`.** If `f : ℂ → ℂ` is meromorphic on
`ℂ`, analytic off a finite set `S : Finset ℂ`, and satisfies `f =O[cobounded ℂ] (· ^ N)`, then
there exists a unique polynomial `Q : ℂ[X]` such that the normal form of `f` decomposes
codiscretely on `ℂ` and pointwise off `S` into `Q.eval z + ∑ s ∈ S, polarTail s (P s) z` where
`P s` is the principal part of `f` at `s`, with `Q.degree ≤ N`, `Q.natDegree ≤ N`, and `Q = 0`
whenever `f` tends to `0` at infinity. -/
theorem existsUnique_polynomial_polarTail_decomposition
    (S : Finset ℂ) {f : ℂ → ℂ} (hf : Meromorphic f)
    (han : AnalyticOnNhd ℂ f (↑S : Set ℂ)ᶜ) {N : ℕ}
    (hgrowth : f =O[cobounded ℂ] (· ^ N)) :
    let P := fun s : ℂ ↦ meromorphicGerms.principalPart (meromorphicGerms.mk f (hf s))
    ∃! Q : ℂ[X],
      toMeromorphicNFOn f univ =ᶠ[Filter.codiscrete ℂ]
        (fun z ↦ Q.eval z + ∑ s ∈ S, polarTail s (P s) z) ∧
      (∀ z ∉ S, toMeromorphicNFOn f univ z = Q.eval z + ∑ s ∈ S, polarTail s (P s) z) ∧
      Q.degree ≤ (N : WithBot ℕ) ∧ Q.natDegree ≤ N ∧
      (Tendsto f (cobounded ℂ) (𝓝 0) → Q = 0) := by
  intro P
  have hP0 : ∀ s ∈ S, (P s).coeff 0 = 0 :=
    fun s _ ↦ meromorphicGerms.coeff_zero_principalPart _
  let g : ℂ → ℂ := fun z ↦ ∑ s ∈ S, polarTail s (P s) z
  have hg : Meromorphic g := fun z ↦ MeromorphicAt.fun_sum fun s _ ↦ meromorphic_polarTail s (P s) z
  have hfg_mero : Meromorphic (f - g) := hf.sub hg
  let H : ℂ → ℂ := toMeromorphicNFOn (f - g) univ
  have hH_nf : MeromorphicNFOn H univ := meromorphicNFOn_toMeromorphicNFOn (f - g) univ
  have hH_an : AnalyticOnNhd ℂ H univ := by
    intro z _
    rw [← (hH_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hfg_mero.meromorphicOn (mem_univ z),
      ← meromorphicGerms.principalPart_mk_eq_zero_iff (hfg_mero z),
      mk_sub (hf z) (hg z), map_sub]
    by_cases hz : z ∈ S
    · change P z - meromorphicGerms.principalPart (meromorphicGerms.mk g (hg z)) = 0
      rw [principalPart_sum_polarTail_mem S P hP0 hz, sub_self]
    · have hfz : AnalyticAt ℂ f z := han z hz
      have hpp_f : P z = 0 :=
        (meromorphicGerms.principalPart_mk_eq_zero_iff (hf z)).mpr hfz.meromorphicOrderAt_nonneg
      change P z - meromorphicGerms.principalPart (meromorphicGerms.mk g (hg z)) = 0
      rw [hpp_f, principalPart_sum_polarTail_notMem S P hz, sub_self]
  have hH_diff : Differentiable ℂ H := Complex.analyticOnNhd_univ_iff_differentiable.mp hH_an
  have hg_an_off : ∀ z ∉ S, AnalyticAt ℂ g z := fun z hz ↦
    Finset.analyticAt_fun_sum S fun s hs ↦
      analyticAt_polarTail_of_ne (P s) (fun h ↦ hz (h ▸ hs))
  have hH_eq_off : ∀ z ∉ S, H z = f z - g z := fun z hz ↦
    toMeromorphicNFOn_apply_of_analyticAt hfg_mero ((han z hz).sub (hg_an_off z hz))
  have hev_notMem : ∀ᶠ z in cobounded ℂ, z ∉ S :=
    Bornology.le_cofinite ℂ S.finite_toSet.compl_mem_cofinite
  have hg_tendsto : Tendsto g (cobounded ℂ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum S fun s hs ↦ tendsto_polarTail_cobounded (hP0 s hs)
  have hg_bigO : g =O[cobounded ℂ] (· ^ N) := by
    have h1 : g =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) :=
      ((isLittleO_one_iff ℂ).mpr hg_tendsto).isBigO
    refine h1.trans ?_
    simpa using isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le N)
  have hH_bigO : H =O[cobounded ℂ] (· ^ N) := by
    refine (hgrowth.sub hg_bigO).congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_notMem] with z hz using (hH_eq_off z hz).symm
  obtain ⟨Q, hQ_ndeg, hHQ⟩ := hH_diff.exists_eq_polynomial_eval_of_isBigO_pow hH_bigO
  have hQ_codisc : toMeromorphicNFOn f univ =ᶠ[Filter.codiscrete ℂ]
      (fun z ↦ Q.eval z + ∑ s ∈ S, polarTail s (P s) z) := by
    rw [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE]
    intro z
    filter_upwards [hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z),
      hfg_mero.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)] with w hwf hwfg
    have hHw : Q.eval w = f w - g w := (congrFun hHQ w).symm.trans hwfg
    change toMeromorphicNFOn f univ w = Q.eval w + g w
    rw [hwf, hHw, sub_add_cancel]
  have hQ_off : ∀ z ∉ S, toMeromorphicNFOn f univ z = Q.eval z + ∑ s ∈ S, polarTail s (P s) z := by
    intro z hz
    rw [toMeromorphicNFOn_apply_of_analyticAt hf (han z hz)]
    change f z = Q.eval z + g z
    rw [← congrFun hHQ z, hH_eq_off z hz, sub_add_cancel]
  refine ⟨Q, ⟨hQ_codisc, hQ_off, Polynomial.degree_le_of_natDegree_le hQ_ndeg, hQ_ndeg, ?_⟩, ?_⟩
  · intro hf0
    have hfg0 : Tendsto (f - g) (cobounded ℂ) (𝓝 0) := by
      change Tendsto (fun z ↦ f z - g z) (cobounded ℂ) (𝓝 0)
      simpa only [sub_self] using hf0.sub hg_tendsto
    have hH0 : Tendsto H (cobounded ℂ) (𝓝 0) :=
      hfg0.congr' (by filter_upwards [hev_notMem] with z hz using (hH_eq_off z hz).symm)
    have hH_cocompact : Tendsto H (cocompact ℂ) (𝓝 0) := by
      rwa [← Metric.cobounded_eq_cocompact]
    have hH_zero := hH_diff.eq_const_of_tendsto_cocompact hH_cocompact
    apply Polynomial.funext
    intro z
    rw [← congrFun hHQ z, congrFun hH_zero z, Function.const_apply, eval_zero]
  · intro Q' hQ'
    exact (eq_of_polarTail_decomposition_codiscrete hP0 hP0 (hQ'.1.symm.trans hQ_codisc)).1

end PartialFractions

/-! ### Cauchy–Taylor Compensators and Mittag-Leffler Synthesis on `ℂ` -/

section MittagLeffler

/-- The degree-`d` Taylor polynomial compensator at `0` for `polarTail a P` over `ℂ`, defined to be
`0` when `a = 0` and `∑ j ∈ range d, C (iteratedDeriv j (polarTail a P) 0 / j!) * X ^ j` when
`a ≠ 0`. -/
noncomputable def taylorCompensator (a : ℂ) (P : ℂ[X]) (d : ℕ) : ℂ[X] := by
  classical
  exact if a = 0 then 0
    else ∑ j ∈ Finset.range d,
      Polynomial.C (iteratedDeriv j (polarTail a P) 0 / (j.factorial : ℂ)) * Polynomial.X ^ j

/-- Definitional unfolding of `TauCeti.taylorCompensator`. -/
theorem taylorCompensator_def (a : ℂ) (P : ℂ[X]) (d : ℕ) :
    taylorCompensator a P d =
      (by classical exact if a = 0 then 0
        else ∑ j ∈ Finset.range d,
          Polynomial.C (iteratedDeriv j (polarTail a P) 0 / (j.factorial : ℂ)) *
            Polynomial.X ^ j) :=
  (rfl)

/-- The Taylor compensator vanishes identically when the pole centre is at the origin `a = 0`. -/
@[simp]
theorem taylorCompensator_zero_left (P : ℂ[X]) (d : ℕ) :
    taylorCompensator 0 P d = 0 := by
  classical
  simp [taylorCompensator_def]

/-- Explicit Taylor sum formula for `taylorCompensator a P d` when `a ≠ 0`. -/
theorem taylorCompensator_of_ne_zero {a : ℂ} (ha : a ≠ 0) (P : ℂ[X]) (d : ℕ) :
    taylorCompensator a P d =
      ∑ j ∈ Finset.range d,
        Polynomial.C (iteratedDeriv j (polarTail a P) 0 / (j.factorial : ℂ)) *
          Polynomial.X ^ j := by
  classical
  simp [taylorCompensator_def, ha]

/-- The degree-`d` Mittag-Leffler summand at `a : ℂ` for `P : ℂ[X]`, obtained by subtracting the
evaluation of `taylorCompensator a P d` from `polarTail a P`. -/
noncomputable def mittagLefflerTerm (a : ℂ) (P : ℂ[X]) (d : ℕ) (z : ℂ) : ℂ :=
  polarTail a P z - (taylorCompensator a P d).eval z

/-- Definitional unfolding of `TauCeti.mittagLefflerTerm`. -/
theorem mittagLefflerTerm_def (a : ℂ) (P : ℂ[X]) (d : ℕ) :
    mittagLefflerTerm a P d = fun z ↦ polarTail a P z - (taylorCompensator a P d).eval z :=
  (rfl)

/-- Pointwise evaluation of `mittagLefflerTerm a P d` at `z`. -/
@[simp, grind =]
theorem mittagLefflerTerm_apply (a : ℂ) (P : ℂ[X]) (d : ℕ) (z : ℂ) :
    mittagLefflerTerm a P d z = polarTail a P z - (taylorCompensator a P d).eval z :=
  (rfl)

/-- At pole centre `a = 0`, `mittagLefflerTerm 0 P d` reduces to `polarTail 0 P`. -/
@[simp]
theorem mittagLefflerTerm_zero_left (P : ℂ[X]) (d : ℕ) :
    mittagLefflerTerm 0 P d = polarTail 0 P := by
  ext z
  simp

/-- Off the pole centre `a`, `mittagLefflerTerm a P d` is analytic. -/
theorem analyticAt_mittagLefflerTerm_of_ne {a z : ℂ} (P : ℂ[X]) (d : ℕ) (hz : z ≠ a) :
    AnalyticAt ℂ (mittagLefflerTerm a P d) z :=
  (analyticAt_polarTail_of_ne P hz).sub
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (taylorCompensator a P d) z (mem_univ z))

/-- Every Mittag-Leffler summand `mittagLefflerTerm a P d` is meromorphic on `ℂ`. -/
theorem meromorphic_mittagLefflerTerm (a : ℂ) (P : ℂ[X]) (d : ℕ) :
    Meromorphic (mittagLefflerTerm a P d) := fun z ↦
  (meromorphic_polarTail a P z).sub
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (taylorCompensator a P d) z (mem_univ z)).meromorphicAt

/-- Subtracting `taylorCompensator a P d` preserves the principal part `P` at `a` whenever
`P.coeff 0 = 0`. -/
theorem principalPart_mk_mittagLefflerTerm_self {a : ℂ} {P : ℂ[X]} (hP : P.coeff 0 = 0) (d : ℕ) :
    meromorphicGerms.principalPart
      (meromorphicGerms.mk (mittagLefflerTerm a P d) (meromorphic_mittagLefflerTerm a P d a)) =
      P := by
  have han : AnalyticAt ℂ (fun z ↦ (taylorCompensator a P d).eval z) a :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (taylorCompensator a P d) a (mem_univ a)
  have hmk : meromorphicGerms.mk (mittagLefflerTerm a P d)
      (meromorphic_mittagLefflerTerm a P d a) =
      meromorphicGerms.mk (polarTail a P) (meromorphic_polarTail a P a) -
        meromorphicGerms.mk (fun z ↦ (taylorCompensator a P d).eval z) han.meromorphicAt :=
    mk_sub (meromorphic_polarTail a P a) han.meromorphicAt
  rw [hmk, map_sub, principalPart_mk_polarTail_self hP,
    (meromorphicGerms.principalPart_mk_eq_zero_iff han.meromorphicAt).mpr
      han.meromorphicOrderAt_nonneg, sub_zero]

/-- At every point `b ≠ a`, the principal part of `mittagLefflerTerm a P d` vanishes. -/
theorem principalPart_mk_mittagLefflerTerm_of_ne {a b : ℂ} (P : ℂ[X]) (d : ℕ) (hba : b ≠ a) :
    meromorphicGerms.principalPart
      (meromorphicGerms.mk (mittagLefflerTerm a P d) (meromorphic_mittagLefflerTerm a P d b)) =
      0 := by
  rw [meromorphicGerms.principalPart_mk_eq_zero_iff]
  exact (analyticAt_mittagLefflerTerm_of_ne P d hba).meromorphicOrderAt_nonneg

/-- **Cauchy–Taylor geometric remainder bound for Mittag-Leffler summands.** For any nonzero pole
centre `a ≠ 0` and polynomial `P : ℂ[X]`, there exists `M ≥ 0` (independent of `d` and `z`) such
that `‖mittagLefflerTerm a P d z‖ ≤ 2 * M * (1 / 2) ^ d` for all `d : ℕ` and all `z : ℂ` with
`‖z‖ ≤ ‖a‖ / 4`. -/
theorem exists_norm_mittagLefflerTerm_le {a : ℂ} (ha : a ≠ 0) (P : ℂ[X]) :
    ∃ M ≥ (0 : ℝ), ∀ (d : ℕ) {z : ℂ}, ‖z‖ ≤ ‖a‖ / 4 →
      ‖mittagLefflerTerm a P d z‖ ≤ 2 * M * (1 / 2 : ℝ) ^ d := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let r : ℝ := ‖a‖ / 2
  have hr_pos : 0 < r := half_pos ha_pos
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hr_nn_pos : 0 < r_nn := hr_pos
  have hdiff_cb : DifferentiableOn ℂ (polarTail a P) (closedBall 0 r_nn) := by
    intro w hw
    have hw_ne : w ≠ a := by
      intro hwa
      rw [mem_closedBall_zero_iff, hwa] at hw
      change ‖a‖ ≤ ‖a‖ / 2 at hw
      linarith
    exact (analyticAt_polarTail_of_ne P hw_ne).differentiableAt.differentiableWithinAt
  let p := cauchyPowerSeries (polarTail a P) 0 r
  have hp_ball : HasFPowerSeriesOnBall (polarTail a P) p 0 r_nn :=
    hdiff_cb.hasFPowerSeriesOnBall hr_nn_pos
  let M : ℝ := (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖polarTail a P (circleMap 0 r θ)‖
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)
  refine ⟨M, hM_nonneg, fun d {z} hz ↦ ?_⟩
  have hz_lt_r : ‖z‖ < (r_nn : ℝ) := hz.trans_lt (by change ‖a‖ / 4 < ‖a‖ / 2; linarith)
  have hz_eball : z ∈ Metric.eball (0 : ℂ) (r_nn : ℝ≥0∞) := by
    rw [Metric.eball_coe]
    exact mem_ball_zero_iff.mpr hz_lt_r
  have hhasSum : HasSum (fun j : ℕ ↦ p j fun _ ↦ z) (polarTail a P z) := by
    simpa only [zero_add] using hp_ball.hasSum hz_eball
  have hp_term : ∀ j : ℕ, (p j fun _ ↦ z) =
      (iteratedDeriv j (polarTail a P) 0 / (j.factorial : ℂ)) * z ^ j := by
    intro j
    have hfact := hp_ball.factorial_smul 1 j
    rw [← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at hfact
    have hp1 : p.coeff j = iteratedDeriv j (polarTail a P) 0 / (j.factorial : ℂ) := by
      rw [FormalMultilinearSeries.coeff, eq_div_iff (Nat.cast_ne_zero.mpr j.factorial_ne_zero),
        mul_comm]
      exact hfact
    rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, hp1, mul_comm]
  have hcomp_eval : (taylorCompensator a P d).eval z = ∑ j ∈ Finset.range d, (p j fun _ ↦ z) := by
    rw [taylorCompensator_of_ne_zero ha P d, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, hp_term j]
  have hrem_hasSum : HasSum (fun k : ℕ ↦ p (k + d) fun _ ↦ z) (mittagLefflerTerm a P d z) := by
    rw [mittagLefflerTerm_apply, hcomp_eval]
    exact (hasSum_nat_add_iff' d).mpr hhasSum
  have hterm_norm : ∀ k : ℕ, ‖p (k + d) fun _ ↦ z‖ ≤ M * (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k := by
    intro k
    have hle1 : ‖p (k + d) fun _ ↦ z‖ ≤ ‖p (k + d)‖ * ‖z‖ ^ (k + d) := by
      simpa using (p (k + d)).le_opNorm (fun _ ↦ z)
    have hle2 : ‖p (k + d)‖ ≤ M * |r|⁻¹ ^ (k + d) := norm_cauchyPowerSeries_le _ 0 r (k + d)
    have hzr : ‖z‖ ≤ r * (1 / 2 : ℝ) := by change ‖z‖ ≤ ‖a‖ / 2 * (1 / 2); linarith
    have hr_abs : |r| = r := abs_of_pos hr_pos
    calc ‖p (k + d) fun _ ↦ z‖
        ≤ ‖p (k + d)‖ * ‖z‖ ^ (k + d) := hle1
      _ ≤ (M * |r|⁻¹ ^ (k + d)) * (r * (1 / 2 : ℝ)) ^ (k + d) := by gcongr
      _ = M * (r⁻¹ * (r * (1 / 2 : ℝ))) ^ (k + d) := by rw [hr_abs, mul_assoc, ← mul_pow]
      _ = M * (1 / 2 : ℝ) ^ (k + d) := by rw [inv_mul_cancel_left₀ hr_pos.ne']
      _ = M * (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k := by rw [pow_add]; ring
  have hgeom : HasSum (fun k : ℕ ↦ M * (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k)
      (2 * M * (1 / 2 : ℝ) ^ d) := by
    convert hasSum_geometric_two.mul_left (M * (1 / 2 : ℝ) ^ d) using 1
    ring
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖p (k + d) fun _ ↦ z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hgeom.summable
  calc ‖mittagLefflerTerm a P d z‖
      = ‖∑' k : ℕ, p (k + d) fun _ ↦ z‖ := by rw [hrem_hasSum.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖p (k + d) fun _ ↦ z‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (M * (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k) :=
        hnorm_sum.tsum_le_tsum hterm_norm hgeom.summable
    _ = 2 * M * (1 / 2 : ℝ) ^ d := hgeom.tsum_eq

/-- **Mittag-Leffler's Theorem on `ℂ`.** Given a closed discrete subset `S ⊆ ℂ` and
constant-term-free polynomials `P a : ℂ[X]` vanishing outside `S`, there exists a whole-plane
meromorphic function `f` in normal form that is analytic outside `S` and realizes the principal
part `P a` at every `a : ℂ`.
-/
theorem exists_meromorphicNFOn_principalPart_eq
    {S : Set ℂ} (hSc : IsClosed S) (hSd : IsDiscrete S)
    {P : ℂ → ℂ[X]} (hP0 : ∀ a, (P a).coeff 0 = 0) (hPS : ∀ a ∉ S, P a = 0) :
    ∃ f : ℂ → ℂ, ∃ hf : MeromorphicNFOn f univ,
      (∀ z ∉ S, AnalyticAt ℂ f z) ∧
      ∀ a : ℂ, meromorphicGerms.principalPart
        (meromorphicGerms.mk f ((meromorphicOn_univ.mp hf.meromorphicOn) a)) = P a := by
  classical
  have : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp hSd
  have : Countable S := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨ν, hν_inj⟩ := exists_injective_nat S
  have hdeg_ex : ∀ s : S, ∃ d : ℕ,
      (s.1 ≠ 0 → ∀ {z : ℂ}, ‖z‖ ≤ ‖s.1‖ / 4 →
        ‖mittagLefflerTerm s.1 (P s.1) d z‖ ≤ (1 / 2 : ℝ) ^ ν s) := by
    intro s
    by_cases hs0 : s.1 = 0
    · exact ⟨0, fun hne ↦ absurd hs0 hne⟩
    · obtain ⟨M, _, hM⟩ := exists_norm_mittagLefflerTerm_le hs0 (P s.1)
      have hp0 : Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) ^ d) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlim : Tendsto (fun d : ℕ ↦ 2 * M * (1 / 2 : ℝ) ^ d) atTop (𝓝 0) := by
        simpa using hp0.const_mul (2 * M)
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ ν s := by positivity
      obtain ⟨d, hd⟩ := (hlim.eventually (ge_mem_nhds hpos)).exists
      exact ⟨d, fun _ {z} hz ↦ (hM d hz).trans hd⟩
  choose d hd using hdeg_ex
  let term : S → ℂ → ℂ := fun s ↦ mittagLefflerTerm s.1 (P s.1) (d s)
  let F : ℂ → ℂ := fun z ↦ ∑' s : S, term s z
  have hS_fin_ball : ∀ R : ℝ, {s : S | ‖s.1‖ ≤ 4 * R + 1}.Finite := by
    intro R
    have htc : Tendsto ((↑) : S → ℂ) cofinite (cocompact ℂ) :=
      hSc.tendsto_coe_cofinite_of_isDiscrete hSd
    have hK : IsCompact (closedBall (0 : ℂ) (4 * R + 1)) := isCompact_closedBall 0 (4 * R + 1)
    have hfin := tendsto_cofinite_cocompact_iff.mp htc _ hK
    exact hfin.subset fun s hs ↦ by simpa [mem_closedBall_zero_iff] using hs
  have hu_summable : Summable (fun s : S ↦ (1 / 2 : ℝ) ^ ν s) :=
    summable_geometric_two.comp_injective hν_inj
  have hlocal : ∀ R : ℝ, 0 < R →
      ∃ T : Finset S,
        (∀ s : S, s ∉ T → 4 * R + 1 < ‖s.1‖) ∧
        DifferentiableOn ℂ (fun z ↦ ∑' s : {x : S // x ∉ T}, term s.1 z) (ball 0 R) ∧
        ∀ z ∈ ball (0 : ℂ) R,
          F z = (∑ s ∈ T, term s z) + ∑' s : {x : S // x ∉ T}, term s.1 z := by
    intro R hR
    let T : Finset S := (hS_fin_ball R).toFinset
    have hT_out : ∀ s : S, s ∉ T → 4 * R + 1 < ‖s.1‖ := by
      intro s hs
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hs
      exact hs
    have htail_bound : ∀ (s : {x : S // x ∉ T}) (w : ℂ), w ∈ ball 0 R →
        ‖term s.1 w‖ ≤ (1 / 2 : ℝ) ^ ν s.1 := by
      intro s w hw
      have hs_norm : 4 * R + 1 < ‖s.1.1‖ := hT_out s.1 s.2
      have hs_ne0 : s.1.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hs_norm; linarith [hR]
      have hw_le : ‖w‖ ≤ ‖s.1.1‖ / 4 := by rw [mem_ball_zero_iff] at hw; linarith
      exact hd s.1 hs_ne0 hw_le
    have htail_summable_u : Summable (fun s : {x : S // x ∉ T} ↦ (1 / 2 : ℝ) ^ ν s.1) :=
      hu_summable.subtype _
    have htail_diff_each : ∀ s : {x : S // x ∉ T}, DifferentiableOn ℂ (term s.1) (ball 0 R) := by
      intro s w hw
      have hs_norm : 4 * R + 1 < ‖s.1.1‖ := hT_out s.1 s.2
      have hw_ne : w ≠ s.1.1 := by intro hws; rw [mem_ball_zero_iff, hws] at hw; linarith
      exact (analyticAt_mittagLefflerTerm_of_ne (P s.1.1) (d s.1) hw_ne
        ).differentiableAt.differentiableWithinAt
    have htail_diff : DifferentiableOn ℂ (fun z ↦ ∑' s : {x : S // x ∉ T}, term s.1 z) (ball 0 R) :=
      Complex.differentiableOn_tsum_of_summable_norm htail_summable_u htail_diff_each isOpen_ball
        htail_bound
    have hsplit : ∀ z ∈ ball (0 : ℂ) R,
        F z = (∑ s ∈ T, term s z) + ∑' s : {x : S // x ∉ T}, term s.1 z := by
      intro z hz
      have hsum_tail : Summable (fun s : ↑(↑T : Set S)ᶜ ↦ term s.1 z) :=
        Summable.of_norm_bounded htail_summable_u (fun s ↦ htail_bound s z hz)
      have hsum_fin : Summable (fun s : (↑T : Set S) ↦ term s.1 z) := (hasSum_fintype _).summable
      have hsum_all : Summable (fun s : S ↦ term s z) :=
        summable_subtype_and_compl.mp ⟨hsum_fin, hsum_tail⟩
      exact (hsum_all.sum_add_tsum_subtype_compl T).symm
    exact ⟨T, hT_out, htail_diff, hsplit⟩
  have hF_mero : Meromorphic F := by
    intro a
    obtain ⟨T, _, htail_diff, hsplit⟩ := hlocal (‖a‖ + 1) (by positivity)
    have ha_mem : a ∈ ball (0 : ℂ) (‖a‖ + 1) := by rw [mem_ball_zero_iff]; linarith
    have hev : F =ᶠ[𝓝 a] fun z ↦ (∑ s ∈ T, term s z) + ∑' s : {x : S // x ∉ T}, term s.1 z := by
      filter_upwards [isOpen_ball.mem_nhds ha_mem] with z hz using hsplit z hz
    have htail_an : AnalyticAt ℂ (fun z ↦ ∑' s : {x : S // x ∉ T}, term s.1 z) a :=
      htail_diff.analyticAt (isOpen_ball.mem_nhds ha_mem)
    have hsum_mero : MeromorphicAt (fun z ↦ ∑ s ∈ T, term s z) a :=
      MeromorphicAt.fun_sum fun s _ ↦ meromorphic_mittagLefflerTerm s.1 (P s.1) (d s) a
    exact (hsum_mero.add htail_an.meromorphicAt).congr (hev.filter_mono nhdsWithin_le_nhds).symm
  have hF_an_off : ∀ z ∉ S, AnalyticAt ℂ F z := by
    intro z hz
    obtain ⟨T, _, htail_diff, hsplit⟩ := hlocal (‖z‖ + 1) (by positivity)
    have hz_mem : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by rw [mem_ball_zero_iff]; linarith
    have hev : F =ᶠ[𝓝 z] fun w ↦ (∑ s ∈ T, term s w) + ∑' s : {x : S // x ∉ T}, term s.1 w := by
      filter_upwards [isOpen_ball.mem_nhds hz_mem] with w hw using hsplit w hw
    have htail_an : AnalyticAt ℂ (fun w ↦ ∑' s : {x : S // x ∉ T}, term s.1 w) z :=
      htail_diff.analyticAt (isOpen_ball.mem_nhds hz_mem)
    have hsum_an : AnalyticAt ℂ (fun w ↦ ∑ s ∈ T, term s w) z :=
      Finset.analyticAt_fun_sum T fun s _ ↦
        analyticAt_mittagLefflerTerm_of_ne (P s.1) (d s) (fun h ↦ hz (h ▸ s.2))
    exact (analyticAt_congr hev).mpr (hsum_an.add htail_an)
  let f : ℂ → ℂ := toMeromorphicNFOn F univ
  have hf_nf : MeromorphicNFOn f univ := meromorphicNFOn_toMeromorphicNFOn F univ
  refine ⟨f, hf_nf, ?_, ?_⟩
  · intro z hz
    rw [← (hf_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hF_mero.meromorphicOn (mem_univ z)]
    exact (hF_an_off z hz).meromorphicOrderAt_nonneg
  · intro a
    have hmk_fF : meromorphicGerms.mk f ((meromorphicOn_univ.mp hf_nf.meromorphicOn) a) =
        meromorphicGerms.mk F (hF_mero a) :=
      meromorphicGerms.mk_eq_mk_iff.mpr
        (hF_mero.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ a))
    rw [hmk_fF]
    by_cases haS : a ∈ S
    · obtain ⟨T, hT_out, htail_diff, hsplit⟩ := hlocal (‖a‖ + 1) (by positivity)
      have ha_mem : a ∈ ball (0 : ℂ) (‖a‖ + 1) := by rw [mem_ball_zero_iff]; linarith
      have hev : F =ᶠ[𝓝[≠] a]
          ((fun z ↦ ∑ s ∈ T, term s z) + fun z ↦ ∑' s : {x : S // x ∉ T}, term s.1 z) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha_mem)] with z hz
          using hsplit z hz
      have htail_an : AnalyticAt ℂ (fun z ↦ ∑' s : {x : S // x ∉ T}, term s.1 z) a :=
        htail_diff.analyticAt (isOpen_ball.mem_nhds ha_mem)
      have hsum_mero : MeromorphicAt (fun z ↦ ∑ s ∈ T, term s z) a :=
        MeromorphicAt.fun_sum fun s _ ↦ meromorphic_mittagLefflerTerm s.1 (P s.1) (d s) a
      have hmk_eq : meromorphicGerms.mk F (hF_mero a) =
          meromorphicGerms.mk _ hsum_mero + meromorphicGerms.mk _ htail_an.meromorphicAt := by
        rw [← meromorphicGerms.mk_add hsum_mero htail_an.meromorphicAt]
        exact meromorphicGerms.mk_eq_mk_iff.mpr hev
      rw [hmk_eq, map_add,
        (meromorphicGerms.principalPart_mk_eq_zero_iff htail_an.meromorphicAt).mpr
          htail_an.meromorphicOrderAt_nonneg, add_zero,
        mk_finset_sum T term (fun s ↦ meromorphic_mittagLefflerTerm s.1 (P s.1) (d s) a),
        map_sum, Finset.sum_eq_single ⟨a, haS⟩]
      · exact principalPart_mk_mittagLefflerTerm_self (hP0 a) (d ⟨a, haS⟩)
      · intro s _ hsa
        exact principalPart_mk_mittagLefflerTerm_of_ne (P s.1) (d s)
          (fun h ↦ hsa (Subtype.ext h.symm))
      · intro haT'
        have := hT_out ⟨a, haS⟩ haT'
        linarith [norm_nonneg a]
    · rw [hPS a haS, meromorphicGerms.principalPart_mk_eq_zero_iff]
      exact (hF_an_off a haS).meromorphicOrderAt_nonneg

/-- **Classification of meromorphic functions with prescribed principal parts on `ℂ`.** Given `f`
meromorphic on `ℂ` with principal parts `P a`, a second meromorphic function `g : ℂ → ℂ` realizes
the same principal parts at every point of `ℂ` if and only if `g` agrees codiscretely with `f + h`
for some entire function `h : ℂ → ℂ`. -/
theorem meromorphic_principalPart_eq_iff_exists_entire
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    {P : ℂ → ℂ[X]}
    (hfP : ∀ a : ℂ, meromorphicGerms.principalPart (meromorphicGerms.mk f (hf a)) = P a) :
    (∀ a : ℂ, meromorphicGerms.principalPart (meromorphicGerms.mk g (hg a)) = P a) ↔
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ g =ᶠ[Filter.codiscrete ℂ] f + h := by
  refine ⟨fun hgP ↦ ?_, ?_⟩
  · have hgf : Meromorphic (g - f) := hg.sub hf
    let h : ℂ → ℂ := toMeromorphicNFOn (g - f) univ
    have hh_nf : MeromorphicNFOn h univ := meromorphicNFOn_toMeromorphicNFOn (g - f) univ
    have hh_an : AnalyticOnNhd ℂ h univ := by
      intro a _
      rw [← (hh_nf (mem_univ a)).meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hgf.meromorphicOn (mem_univ a),
        ← meromorphicGerms.principalPart_mk_eq_zero_iff (hgf a),
        mk_sub (hg a) (hf a), map_sub, hgP a, hfP a, sub_self]
    have hh_diff : Differentiable ℂ h := Complex.analyticOnNhd_univ_iff_differentiable.mp hh_an
    refine ⟨h, hh_diff, ?_⟩
    rw [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE]
    intro a
    filter_upwards [hgf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ a)] with z hz
    have hz' : h z = g z - f z := hz
    change g z = f z + h z
    rw [hz', add_sub_cancel]
  · rintro ⟨h, hh_diff, hcodisc⟩ a
    have hh_an : AnalyticAt ℂ h a := hh_diff.analyticAt a
    have hnhds : g =ᶠ[𝓝[≠] a] f + h :=
      eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hcodisc a
    have hmk : meromorphicGerms.mk g (hg a) =
        meromorphicGerms.mk f (hf a) + meromorphicGerms.mk h hh_an.meromorphicAt := by
      rw [← meromorphicGerms.mk_add (hf a) hh_an.meromorphicAt]
      exact meromorphicGerms.mk_eq_mk_iff.mpr hnhds
    rw [hmk, map_add, hfP a,
      (meromorphicGerms.principalPart_mk_eq_zero_iff hh_an.meromorphicAt).mpr
        hh_an.meromorphicOrderAt_nonneg, add_zero]

/-- **Normal-form refinement of principal-part uniqueness on `ℂ`.** When `f` and `g` are both in
meromorphic normal form on `ℂ` and `g =ᶠ[codiscrete ℂ] f + h` with `h` entire, `g` equals
`toMeromorphicNFOn (f + h) univ` everywhere on `ℂ`, and satisfies `g z = f z + h z` at every point
`z` where `f` has vanishing principal part (and at every pole as well, where both `f z = 0` and
`g z = 0`). -/
theorem eq_toMeromorphicNFOn_add_of_meromorphicNFOn_of_codiscrete
    {f g h : ℂ → ℂ} (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (hh : Differentiable ℂ h) (hcodisc : g =ᶠ[Filter.codiscrete ℂ] f + h) :
    g = toMeromorphicNFOn (f + h) univ ∧
      ∀ z : ℂ, meromorphicGerms.principalPart
        (meromorphicGerms.mk f ((meromorphicOn_univ.mp hf.meromorphicOn) z)) = 0 →
        g z = f z + h z := by
  have hf_m : Meromorphic f := meromorphicOn_univ.mp hf.meromorphicOn
  have hfh_m : Meromorphic (f + h) := hf_m.add fun z ↦ (hh.analyticAt z).meromorphicAt
  have hnf_fh : MeromorphicNFOn (toMeromorphicNFOn (f + h) univ) univ :=
    meromorphicNFOn_toMeromorphicNFOn (f + h) univ
  have hg_eq : g = toMeromorphicNFOn (f + h) univ := by
    have h0_g : g =ᶠ[𝓝[≠] (0 : ℂ)] f + h :=
      eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hcodisc 0
    have h0_nf : toMeromorphicNFOn (f + h) univ =ᶠ[𝓝[≠] (0 : ℂ)] f + h :=
      hfh_m.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ 0)
    exact funext fun z ↦ hg.eqOn_of_isPreconnected hnf_fh isPreconnected_univ (mem_univ 0)
      (h0_g.trans h0_nf.symm) (mem_univ z)
  refine ⟨hg_eq, fun z hPz ↦ ?_⟩
  have hfz_ord : 0 ≤ meromorphicOrderAt f z :=
    (meromorphicGerms.principalPart_mk_eq_zero_iff (hf_m z)).mp hPz
  have hfz_an : AnalyticAt ℂ f z :=
    (hf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hfz_ord
  rw [hg_eq, toMeromorphicNFOn_apply_of_analyticAt hfh_m (hfz_an.add (hh.analyticAt z))]
  rfl

/-- If both `f` and `g` are in meromorphic normal form on `ℂ`, `g =ᶠ[codiscrete ℂ] f + h` with `h`
entire, and `h` vanishes at every pole of `f`, then `g = f + h` pointwise everywhere on `ℂ`. -/
theorem eq_add_of_meromorphicNFOn_of_codiscrete_of_eq_zero
    {f g h : ℂ → ℂ} (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (hh : Differentiable ℂ h) (hcodisc : g =ᶠ[Filter.codiscrete ℂ] f + h)
    (hh0 : ∀ z : ℂ, meromorphicGerms.principalPart
      (meromorphicGerms.mk f ((meromorphicOn_univ.mp hf.meromorphicOn) z)) ≠ 0 → h z = 0) :
    g = f + h := by
  have hpart := eq_toMeromorphicNFOn_add_of_meromorphicNFOn_of_codiscrete hf hg hh hcodisc
  ext z
  by_cases hPz : meromorphicGerms.principalPart
      (meromorphicGerms.mk f ((meromorphicOn_univ.mp hf.meromorphicOn) z)) = 0
  · exact hpart.2 z hPz
  · have hf_m : Meromorphic f := meromorphicOn_univ.mp hf.meromorphicOn
    have hg_m : Meromorphic g := meromorphicOn_univ.mp hg.meromorphicOn
    have hgPz : meromorphicGerms.principalPart (meromorphicGerms.mk g (hg_m z)) ≠ 0 := by
      have heq := (meromorphic_principalPart_eq_iff_exists_entire hf_m hg_m (fun _ ↦ rfl)).mpr
        ⟨h, hh, hcodisc⟩ z
      rwa [heq]
    have hfz_neg : meromorphicOrderAt f z < 0 :=
      lt_of_not_ge fun hge ↦ hPz ((meromorphicGerms.principalPart_mk_eq_zero_iff (hf_m z)).mpr hge)
    have hgz_neg : meromorphicOrderAt g z < 0 :=
      lt_of_not_ge fun hge ↦ hgPz ((meromorphicGerms.principalPart_mk_eq_zero_iff (hg_m z)).mpr hge)
    have hfz0 : f z = 0 := by
      rcases meromorphicNFAt_iff_analyticAt_or.mp (hf (mem_univ z)) with han | ⟨_, _, h0⟩
      · exact absurd han.meromorphicOrderAt_nonneg (not_le_of_gt hfz_neg)
      · exact h0
    have hgz0 : g z = 0 := by
      rcases meromorphicNFAt_iff_analyticAt_or.mp (hg (mem_univ z)) with han | ⟨_, _, h0⟩
      · exact absurd han.meromorphicOrderAt_nonneg (not_le_of_gt hgz_neg)
      · exact h0
    change g z = f z + h z
    rw [hfz0, hgz0, hh0 z hPz, add_zero]

/-! ### Non-Vacuity Witnesses: Simple Poles Along `ℤ ⊆ ℂ` -/

/-- Non-vacuity witness for `exists_meromorphicNFOn_principalPart_eq`: there exists a whole-plane
normal-form meromorphic function on `ℂ` that is analytic outside `ℤ` and has simple-pole principal
part `X` (i.e. `(z - n)⁻¹`) at every integer `n : ℤ`. -/
theorem exists_meromorphicNFOn_simplePoles_intCast :
    ∃ f : ℂ → ℂ, ∃ hf : MeromorphicNFOn f univ,
      (∀ z ∉ Set.range (Int.cast : ℤ → ℂ), AnalyticAt ℂ f z) ∧
      ∀ n : ℤ, meromorphicGerms.principalPart
        (meromorphicGerms.mk f ((meromorphicOn_univ.mp hf.meromorphicOn) (n : ℂ))) =
        Polynomial.X := by
  classical
  let S : Set ℂ := Set.range (Int.cast : ℤ → ℂ)
  let P : ℂ → ℂ[X] := fun a ↦ if a ∈ S then Polynomial.X else 0
  have hP0 : ∀ a, (P a).coeff 0 = 0 := by
    intro a
    by_cases ha : a ∈ S <;> simp [P, ha]
  have hPS : ∀ a ∉ S, P a = 0 := fun a ha ↦ by simp [P, ha]
  obtain ⟨f, hf, han, hpp⟩ := exists_meromorphicNFOn_principalPart_eq
    Complex.isClosed_range_intCast
    Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range hP0 hPS
  refine ⟨f, hf, han, fun n ↦ ?_⟩
  have hn : (n : ℂ) ∈ S := ⟨n, rfl⟩
  simpa [P, hn] using hpp (n : ℂ)

end MittagLeffler

end TauCeti
