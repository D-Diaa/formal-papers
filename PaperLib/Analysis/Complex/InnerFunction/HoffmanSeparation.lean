module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Quantitative Hoffman Separation Lemma and Blaschke Subproduct Estimates

This module develops quantitative separation and derivative factorization estimates for finite
and infinite Blaschke products on the open unit disc $B(0, 1) \subset \mathbb{C}$, proving
Hoffman's separation lemma in quantitative Cima–Mortini form:

1. **Normalized Blaschke factor derivatives and finite subproducts**:
   - `Complex.norm_deriv_normalizedBlaschkeFactor` and
     `Complex.norm_deriv_normalizedBlaschkeFactor_self`: the hyperbolic derivative identity
     $(1 - \|w\|^2) \|(b_a^{\mathrm{norm}})'(w)\| = 1 - \rho_{\mathrm{ph}}(w, a)^2$ and its unit
     specialization at $w = a$.
   - `Complex.blaschkeSeqMap_eq_finset_prod_mul` and
     `Complex.exists_finite_subproduct_of_isBlaschkeSeq`: extraction of an arbitrary finite
     subproduct over $s$ from `Complex.blaschkeSeqMap u z`, leaving a bounded holomorphic
     remainder of modulus at most $1$ that vanishes nowhere away from $\{z_j : j \notin s\}$.
   - `Complex.norm_deriv_blaschkeSeqMap_mul_one_sub_sq` and
     `Complex.isUniformlySeparatedSeq_of_deriv`:
     $(1 - \|z_k\|^2) \|B'_{u, z}(z_k)\| = \prod_{j \ne k} \rho_{\mathrm{ph}}(z_k, z_j)$, equating
     Carleson separation with a uniform lower bound on the hyperbolic derivative at the zeros.
2. **Hoffman's separation lemma**:
   - `Complex.hoffman_constants_bounds`: elementary algebraic bounds relating $\delta \in (0, 1)$,
     $\eta < (1 - \sqrt{1 - \delta^2}) / \delta$, and $\varepsilon < \eta (\delta - \eta) /
     (1 - \delta \eta)$.
   - `Complex.hoffman_lower_bound` and `Complex.hoffman_separation`: pairwise disjointness of
     the pseudohyperbolic discs $\{w \in B(0, 1) : \rho_{\mathrm{ph}}(w, z_k) < \eta\}$ and the
     two-sided sublevel containment
     $\{\|B_{u,z}\| < \varepsilon\} \subseteq \bigcup_k \{\rho_{\mathrm{ph}}(\cdot, z_k) < \eta\}
     \subseteq \{\|B_{u,z}\| < \eta\}$, proved via Schwarz–Pick contraction on deleted finite
     subproducts and the maximum modulus principle on reciprocals.
   - `Complex.hoffman_separation_of_deriv` and `Complex.hoffman_separation_finset`: hyperbolic
     derivative formulation and finite `Finset ℂ` Blaschke-product wrapper.
3. **Non-vacuity and sharpness witnesses**: concrete infinite (`dyadicBlaschkeSeq`), finite
   rational, empty-index, and double-zero witnesses under standard Lean axioms.

## Main declarations and source correspondence

- `\label{hoffman:prop-normalized-factor-deriv}`: `Complex.norm_deriv_normalizedBlaschkeFactor`,
  `Complex.norm_deriv_normalizedBlaschkeFactor_self`
- `\label{hoffman:prop-finite-subproduct}`:
  `Complex.norm_blaschkeSeqMap_le_one_of_isBlaschkeSeq`,
  `Complex.blaschkeSeqMap_ne_zero_of_forall_ne`, `Complex.blaschkeSeqMap_eq_finset_prod_mul`,
  `Complex.exists_finite_subproduct_of_isBlaschkeSeq`
- `\label{hoffman:thm-blaschke-deriv-product}`:
  `Complex.norm_deriv_blaschkeSeqMap_mul_one_sub_sq`, `Complex.isUniformlySeparatedSeq_of_deriv`
- `\label{hoffman:lem-constants}`: `Complex.hoffman_constants_bounds`
- `\label{hoffman:thm-hoffman-separation}`: `Complex.hoffman_lower_bound`,
  `Complex.hoffman_separation`, `Complex.hoffman_separation_of_deriv`,
  `Complex.hoffman_separation_finset`
- `\label{hoffman:prop-witnesses}`: `Complex.hoffman_separation_dyadicBlaschkeSeq_witness`,
  `Complex.hoffman_separation_twoPoint_witness`, `Complex.hoffman_separation_empty_witness`,
  `Complex.norm_deriv_blaschkeSeqMap_pair_zero_eq_zero`
-/

@[expose] public section

open Set Metric Filter Function
open scoped ComplexConjugate Topology

namespace Complex

section NormalizedBlaschkeAndSubproducts

private lemma differentiableOn_normalizedBlaschkeFactor_of_mem {a : ℂ} :
    DifferentiableOn ℂ (normalizedBlaschkeFactor a)
      {w : ℂ | 1 - starRingEnd ℂ a * w ≠ 0} := by
  by_cases ha0 : a = 0
  · rw [show normalizedBlaschkeFactor a = id from funext fun z ↦ by
      simp [normalizedBlaschkeFactor_def, ha0]]
    exact differentiableOn_id
  · rw [show normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) from
      funext fun _ ↦ by
        rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]]
    exact (differentiableOn_const _).mul
      (((differentiableOn_const a).sub differentiableOn_id).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        fun _ hw ↦ hw)

private lemma tprod_le_single_of_nonneg_of_le_one {α : Type*} {f : α → ℝ}
    (hm : Multipliable f) (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) (k : α) :
    ∏' j : α, f j ≤ f k := by
  classical
  have hle : (∏' j : α, f j) ≤ ∏ j ∈ ({k} : Finset α), f j := by
    refine le_of_tendsto hm.hasProd ?_
    filter_upwards [Filter.eventually_ge_atTop ({k} : Finset α)] with t hkt
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hkt (fun j _ ↦ hf0 j) (fun j _ _ ↦ hf1 j)
  simpa using hle

private lemma tprod_le_finset_prod_of_nonneg_of_le_one {α : Type*} {f : α → ℝ}
    (hm : Multipliable f) (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) (s : Finset α) :
    ∏' j : α, f j ≤ ∏ j ∈ s, f j := by
  refine le_of_tendsto hm.hasProd ?_
  filter_upwards [Filter.eventually_ge_atTop s] with t hst
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun j _ ↦ hf0 j) (fun j _ _ ↦ hf1 j)

/-- Hyperbolic derivative identity for a normalized Blaschke factor on the open unit disc:
$(1 - \|w\|^2) \|(b_a^{\mathrm{norm}})'(w)\| = 1 - \rho_{\mathrm{ph}}(w, a)^2$ for
$a, w \in B(0, 1)$. -/
theorem norm_deriv_normalizedBlaschkeFactor {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    (1 - ‖w‖ ^ 2) * ‖deriv (normalizedBlaschkeFactor a) w‖ =
      1 - TauCeti.pseudoHyperbolicExpr w a ^ 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    have hfun : normalizedBlaschkeFactor 0 = id := funext normalizedBlaschkeFactor_zero
    rw [hfun, deriv_id, norm_one, mul_one, TauCeti.pseudoHyperbolicExpr_zero_right]
  · have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le ha
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
    have hfun : normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) :=
      funext fun _ ↦ by
        rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    have hd_num : HasDerivAt (fun z : ℂ ↦ a - z) (-1) w :=
      (hasDerivAt_id w).const_sub a
    have hd_den : HasDerivAt (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) (-(starRingEnd ℂ a)) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - starRingEnd ℂ a * z)
          (0 - starRingEnd ℂ a * 1) w :=
        (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul (starRingEnd ℂ a))
      simpa only [zero_sub, mul_one] using h1
    have hd_quot : HasDerivAt (fun z : ℂ ↦ (a - z) / (1 - starRingEnd ℂ a * z))
        (((-1) * (1 - starRingEnd ℂ a * w) - (a - w) * (-(starRingEnd ℂ a))) /
          (1 - starRingEnd ℂ a * w) ^ 2) w := hd_num.div hd_den hden
    have hd_all : HasDerivAt
        (fun z : ℂ ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)))
        ((starRingEnd ℂ a / (‖a‖ : ℂ)) *
          (((-1) * (1 - starRingEnd ℂ a * w) - (a - w) * (-(starRingEnd ℂ a))) /
            (1 - starRingEnd ℂ a * w) ^ 2)) w :=
      hd_quot.const_mul (starRingEnd ℂ a / (‖a‖ : ℂ))
    have hnum_simp : (-1) * (1 - starRingEnd ℂ a * w) - (a - w) * (-(starRingEnd ℂ a)) =
        -(((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) := by
      have hca : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
      push_cast; linear_combination hca
    have hph_sq : 1 - TauCeti.pseudoHyperbolicExpr w a ^ 2 =
        (1 - ‖w‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * w‖ ^ 2 := by
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
        one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden))]
      congr 1
      exact TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w a
    rw [hfun, hd_all.deriv, hnum_simp, norm_mul, hunit, one_mul, norm_div, norm_neg,
      Complex.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le, norm_pow,
      hph_sq, mul_div_assoc]

/-- Evaluation of the hyperbolic derivative of `normalizedBlaschkeFactor a` at its own zero
$a \in B(0, 1)$: $(1 - \|a\|^2) \|(b_a^{\mathrm{norm}})'(a)\| = 1$. -/
theorem norm_deriv_normalizedBlaschkeFactor_self {a : ℂ} (ha : ‖a‖ < 1) :
    (1 - ‖a‖ ^ 2) * ‖deriv (normalizedBlaschkeFactor a) a‖ = 1 := by
  rw [norm_deriv_normalizedBlaschkeFactor ha ha, TauCeti.pseudoHyperbolicExpr_self,
    sq, mul_zero, sub_zero]

/-- Modulus bound $\|B_{u, z}(w)\| \le 1$ on $B(0, 1)$ for any Blaschke sequence $z$. -/
theorem norm_blaschkeSeqMap_le_one_of_isBlaschkeSeq {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖blaschkeSeqMap u z w‖ ≤ 1 := by
  change ‖(blaschkeSeqHInfty u hz).1 ⟨w, hw⟩‖ ≤ 1
  exact (BoundedContinuousFunction.norm_coe_le_norm (blaschkeSeqHInfty u hz).1 ⟨w, hw⟩).trans
    (norm_blaschkeSeqHInfty_le_one u hz)

/-- Nonvanishing of `blaschkeSeqMap u z` at points $w \in B(0, 1)$ distinct from every zero
$z_k$. -/
theorem blaschkeSeqMap_ne_zero_of_forall_ne {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hne : ∀ k : ι, w ≠ z k) :
    blaschkeSeqMap u z w ≠ 0 := by
  change (blaschkeSeqHInfty u hz).1 ⟨w, hw⟩ ≠ 0
  rw [ne_eq, coe_blaschkeSeqHInfty_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact hne k hk

/-- Finite subproduct factorization of `blaschkeSeqMap u z`: for any finite index subset
$s \subseteq \iota$ and $w \in B(0, 1)$,
$B_{u, z}(w) = \bigl(\prod_{k \in s} b_{z_k}^{\mathrm{norm}}(w)\bigr) \cdot
B_{u, z|_{\iota \setminus s}}(w)$. -/
theorem blaschkeSeqMap_eq_finset_prod_mul {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (s : Finset ι) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    blaschkeSeqMap u z w =
      (∏ k ∈ s, normalizedBlaschkeFactor (z k) w) *
        blaschkeSeqMap u (fun j : {j : ι // j ∉ s} ↦ z j.1) w := by
  classical
  have hcomp := blaschkeSubProd_compl 1 hz (s : Set ι)
  have happ := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.1 ⟨w, hw⟩) hcomp
  change blaschkeSeqMap 1 z w =
    (blaschkeSubProd 1 hz (s : Set ι)).1 ⟨w, hw⟩ *
      (blaschkeSubProd 1 hz (s : Set ι)ᶜ).1 ⟨w, hw⟩ at happ
  have hfin : (blaschkeSubProd 1 hz (s : Set ι)).1 ⟨w, hw⟩ =
      ∏ k ∈ s, normalizedBlaschkeFactor (z k) w := by
    simp only [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
      Circle.coe_one, one_mul, tprod_fintype]
    exact Finset.prod_coe_sort s (fun k ↦ normalizedBlaschkeFactor (z k) w)
  have hrem : (blaschkeSubProd 1 hz (s : Set ι)ᶜ).1 ⟨w, hw⟩ =
      blaschkeSeqMap 1 (fun j : {j : ι // j ∉ s} ↦ z j.1) w := by
    simp only [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def]
    congr 1
  have hu_all : blaschkeSeqMap u z w = (u : ℂ) * blaschkeSeqMap 1 z w := by
    simp [blaschkeSeqMap_def]
  have hu_rem : blaschkeSeqMap u (fun j : {j : ι // j ∉ s} ↦ z j.1) w =
      (u : ℂ) * blaschkeSeqMap 1 (fun j : {j : ι // j ∉ s} ↦ z j.1) w := by
    simp [blaschkeSeqMap_def]
  rw [hu_all, happ, hfin, hrem, hu_rem]
  ring

/-- Existence of a bounded holomorphic finite-subproduct remainder for any Blaschke sequence
$z : \iota \to \mathbb{C}$ and finite index set $s$: factoring out
$\prod_{k \in s} b_{z_k}^{\mathrm{norm}}$ yields a bounded holomorphic remainder $R$ on
$B(0, 1)$ with $\|R(w)\| = \prod'_{j \notin s} \rho_{\mathrm{ph}}(w, z_j) \le 1$ and $R(w) \ne 0$
whenever $w \ne z_j$ for all $j \notin s$. -/
theorem exists_finite_subproduct_of_isBlaschkeSeq {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (s : Finset ι) :
    ∃ R : ℂ → ℂ,
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) R ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖R w‖ ≤ 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        blaschkeSeqMap u z w = (∏ k ∈ s, normalizedBlaschkeFactor (z k) w) * R w) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (∀ j : ι, j ∉ s → w ≠ z j) → R w ≠ 0) ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        ‖R w‖ = ∏' j : {j : ι // j ∉ s}, TauCeti.pseudoHyperbolicExpr w (z j.1)) := by
  let z' : {j : ι // j ∉ s} → ℂ := fun j ↦ z j.1
  have hz' : IsBlaschkeSeq z' := hz.subtype {j : ι | j ∉ s}
  refine ⟨blaschkeSeqMap u z', isBoundedHolomorphicOn_blaschkeSeqMap u hz',
    fun w hw ↦ norm_blaschkeSeqMap_le_one_of_isBlaschkeSeq u hz' hw,
    fun w hw ↦ blaschkeSeqMap_eq_finset_prod_mul u hz s hw,
    fun w hw hne ↦ blaschkeSeqMap_ne_zero_of_forall_ne u hz' hw fun j ↦ hne j.1 j.2,
    fun w hw ↦ norm_blaschkeSeqMap_eq_tprod u hz' hw⟩

/-- Hyperbolic derivative of an infinite Blaschke product at each of its zeros:
$(1 - \|z_k\|^2) \|B'_{u, z}(z_k)\| = \prod'_{j \ne k} \rho_{\mathrm{ph}}(z_k, z_j)$. -/
theorem norm_deriv_blaschkeSeqMap_mul_one_sub_sq {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (k : ι) :
    (1 - ‖z k‖ ^ 2) * ‖deriv (blaschkeSeqMap u z) (z k)‖ =
      ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1) := by
  classical
  let s : Finset ι := {k}
  let g : ℂ → ℂ := blaschkeSeqMap u (fun j : {j : ι // j ∉ s} ↦ z j.1)
  have hz' : IsBlaschkeSeq (fun j : {j : ι // j ∉ s} ↦ z j.1) := hz.subtype {j : ι | j ∉ s}
  have hev : blaschkeSeqMap u z =ᶠ[𝓝 (z k)] fun w ↦ normalizedBlaschkeFactor (z k) w * g w := by
    filter_upwards [isOpen_ball.mem_nhds (hz.1 k)] with w hw
    simpa [s, g] using blaschkeSeqMap_eq_finset_prod_mul u hz s hw
  have hzk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
  have hfac_diff : DifferentiableAt ℂ (normalizedBlaschkeFactor (z k)) (z k) := by
    have hmem : z k ∈ {w : ℂ | 1 - starRingEnd ℂ (z k) * w ≠ 0} :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hzk.le hzk
    have hopen : IsOpen {w : ℂ | 1 - starRingEnd ℂ (z k) * w ≠ 0} :=
      (isClosed_eq (continuous_const.sub (continuous_const.mul continuous_id))
        continuous_const).isOpen_compl
    exact differentiableOn_normalizedBlaschkeFactor_of_mem.differentiableAt
      (hopen.mem_nhds hmem)
  have hg_diff : DifferentiableAt ℂ g (z k) :=
    (isBoundedHolomorphicOn_blaschkeSeqMap u hz').1.differentiableAt
      (isOpen_ball.mem_nhds (hz.1 k))
  have hmul_deriv : HasDerivAt (fun w ↦ normalizedBlaschkeFactor (z k) w * g w)
      (deriv (normalizedBlaschkeFactor (z k)) (z k) * g (z k) +
        normalizedBlaschkeFactor (z k) (z k) * deriv g (z k)) (z k) :=
    hfac_diff.hasDerivAt.mul hg_diff.hasDerivAt
  have hfac_zero : normalizedBlaschkeFactor (z k) (z k) = 0 := by
    by_cases hk0 : z k = 0
    · simp [hk0]
    · rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, sub_self,
        zero_div, mul_zero]
  have hderiv_eq : deriv (blaschkeSeqMap u z) (z k) =
      deriv (normalizedBlaschkeFactor (z k)) (z k) * g (z k) := by
    rw [hev.deriv_eq, hmul_deriv.deriv, hfac_zero, zero_mul, add_zero]
  have hg_norm : ‖g (z k)‖ =
      ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1) := by
    rw [norm_blaschkeSeqMap_eq_tprod u hz' (hz.1 k)]
    let e : {j : ι // j ≠ k} ≃ {j : ι // j ∉ s} :=
      Equiv.subtypeEquivRight fun j ↦ by simp [s]
    exact e.symm.tprod_eq fun j ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.1)
  rw [hderiv_eq, norm_mul, ← mul_assoc, norm_deriv_normalizedBlaschkeFactor_self hzk, one_mul,
    hg_norm]

/-- Any Blaschke sequence whose associated Blaschke product satisfies a uniform positive
hyperbolic derivative lower bound at every zero is uniformly separated. -/
theorem isUniformlySeparatedSeq_of_deriv {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ k : ι, δ ≤ (1 - ‖z k‖ ^ 2) * ‖deriv (blaschkeSeqMap u z) (z k)‖) :
    IsUniformlySeparatedSeq z := by
  refine ⟨hz.1, δ, hδ, fun k ↦ ?_⟩
  have hm_sym : Multipliable fun j : {j : ι // j ≠ k} ↦
      TauCeti.pseudoHyperbolicExpr (z k) (z j.1) :=
    multipliable_pseudoHyperbolicExpr (hz.subtype {j : ι | j ≠ k}) (hz.1 k)
  have hcomm : (fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) =
      (fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.1)) := by
    ext j; exact TauCeti.pseudoHyperbolicExpr_comm _ _
  rw [hcomm]
  refine ⟨hm_sym, ?_⟩
  rw [← norm_deriv_blaschkeSeqMap_mul_one_sub_sq u hz k]
  exact hderiv k

end NormalizedBlaschkeAndSubproducts

section HoffmanSeparationLemma

/-- Algebraic inequalities for Hoffman's separation parameters: if $0 < \delta < 1$ and
$0 < \eta < (1 - \sqrt{1 - \delta^2}) / \delta$, then $\eta < \delta < 1$,
$0 < 1 - \delta \eta$, $2\eta / (1 + \eta^2) < \delta$, and
$\eta < (\delta - \eta) / (1 - \delta \eta) < 1$. -/
theorem hoffman_constants_bounds {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ) :
    η < δ ∧ η < 1 ∧ 0 < 1 - δ * η ∧ 2 * η / (1 + η ^ 2) < δ ∧
      η < (δ - η) / (1 - δ * η) ∧ (δ - η) / (1 - δ * η) < 1 := by
  have h1mδ2_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have h1mδ2_lt1 : 1 - δ ^ 2 < 1 := by nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - δ ^ 2) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt h1mδ2_pos.le
  have h1mδ2_lt_sqrt : 1 - δ ^ 2 < Real.sqrt (1 - δ ^ 2) := by
    have hlt : (1 - δ ^ 2) ^ 2 < Real.sqrt (1 - δ ^ 2) ^ 2 := by
      rw [hsqrt_sq]; nlinarith
    exact (sq_lt_sq₀ h1mδ2_pos.le hsqrt_nn).mp hlt
  have hδη_lt : δ * η < 1 - Real.sqrt (1 - δ ^ 2) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hδ0).mp hη1
  have hη_lt_δ : η < δ := by
    have h1 : δ * η < δ ^ 2 := by linarith
    have h2 : δ * η < δ * δ := by nlinarith
    exact lt_of_mul_lt_mul_left h2 hδ0.le
  have hη_lt1 : η < 1 := hη_lt_δ.trans hδ1
  have hsqrt_lt : Real.sqrt (1 - δ ^ 2) < 1 - δ * η := by linarith
  have h1mδη_pos : 0 < 1 - δ * η := by linarith
  have hsq_lt : 1 - δ ^ 2 < (1 - δ * η) ^ 2 := by
    rw [← hsqrt_sq]
    exact pow_lt_pow_left₀ hsqrt_lt hsqrt_nn two_ne_zero
  have h2η_lt : 2 * η < δ * (1 + η ^ 2) := by
    have hmul : 2 * δ * η < δ ^ 2 * (1 + η ^ 2) := by nlinarith
    have hmul' : δ * (2 * η) < δ * (δ * (1 + η ^ 2)) := by linarith
    exact lt_of_mul_lt_mul_left hmul' hδ0.le
  have hdouble_lt : 2 * η / (1 + η ^ 2) < δ :=
    (div_lt_iff₀ (by positivity : 0 < 1 + η ^ 2)).mpr h2η_lt
  have hη_lt_quot : η < (δ - η) / (1 - δ * η) := by
    rw [lt_div_iff₀ h1mδη_pos]
    nlinarith
  have hquot_lt1 : (δ - η) / (1 - δ * η) < 1 := by
    rw [div_lt_one h1mδη_pos]
    nlinarith
  exact ⟨hη_lt_δ, hη_lt1, h1mδη_pos, hdouble_lt, hη_lt_quot, hquot_lt1⟩

private lemma pair_pseudoHyperbolic_gt_of_sep {ι : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ)
    (hsep : ∀ k : ι,
      δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k))
    {j k : ι} (hjk : j ≠ k) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ¬ (TauCeti.pseudoHyperbolicExpr w (z j) ≤ η ∧ TauCeti.pseudoHyperbolicExpr w (z k) ≤ η) := by
  rintro ⟨hj_le, hk_le⟩
  obtain ⟨_, hη_lt1, _, hdouble_lt, _, _⟩ := hoffman_constants_bounds hδ0 hδ1 hη0 hη1
  have hzw : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzj : ‖z j‖ < 1 := mem_ball_zero_iff.mp (hz.1 j)
  have hzk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
  have htri := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul hzj hzk hzw
  have hwj : TauCeti.pseudoHyperbolicExpr (z j) w ≤ η := by
    rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hj_le
  set a : ℝ := TauCeti.pseudoHyperbolicExpr (z j) w
  set b : ℝ := TauCeti.pseudoHyperbolicExpr w (z k)
  have ha0 : 0 ≤ a := TauCeti.pseudoHyperbolicExpr_nonneg _ _
  have hb0 : 0 ≤ b := TauCeti.pseudoHyperbolicExpr_nonneg _ _
  have h1ab : 0 < 1 + a * b := by positivity
  have h1η2 : 0 < 1 + η ^ 2 := by positivity
  have hfrac_le : (a + b) / (1 + a * b) ≤ 2 * η / (1 + η ^ 2) := by
    rw [div_le_div_iff₀ h1ab h1η2]
    have hdiff : (2 * η) * (1 + a * b) - (a + b) * (1 + η ^ 2) =
        (η - a) * (1 - η * b) + (η - b) * (1 - η * a) := by ring
    have h1 : 0 ≤ (η - a) * (1 - η * b) := mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 ≤ (η - b) * (1 - η * a) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hjk_lt : TauCeti.pseudoHyperbolicExpr (z j) (z k) < δ :=
    (htri.trans hfrac_le).trans_lt hdouble_lt
  rcases hz.2 with ⟨_, _, hsep_hz⟩
  have hm_k := (hsep_hz k).1
  have hle_single :
      ∏' m : {m : ι // m ≠ k}, TauCeti.pseudoHyperbolicExpr (z m.1) (z k) ≤
        TauCeti.pseudoHyperbolicExpr (z j) (z k) :=
    tprod_le_single_of_nonneg_of_le_one hm_k
      (fun m ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (fun m ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (hz.1 m.1)) hzk).le)
      ⟨j, hjk⟩
  have hδ_le := (hsep k).trans hle_single
  linarith

private lemma finset_subprod_lower_bound {ι : Type*} [DecidableEq ι] (u : Circle) {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ)
    (hsep : ∀ k : ι,
      δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k))
    {t : Finset ι} {k : ι} {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1)
    (hclose : TauCeti.pseudoHyperbolicExpr ζ (z k) ≤ η) :
    (δ - η) / (1 - δ * η) ≤
      ‖(u : ℂ) * ∏ j ∈ t.erase k, normalizedBlaschkeFactor (z j) ζ‖ := by
  obtain ⟨_, hη_lt1, h1mδη_pos, _, _, hquot_lt1⟩ := hoffman_constants_bounds hδ0 hδ1 hη0 hη1
  let B_k : ℂ → ℂ := fun ξ ↦ (u : ℂ) * ∏ j ∈ t.erase k, normalizedBlaschkeFactor (z j) ξ
  change (δ - η) / (1 - δ * η) ≤ ‖B_k ζ‖
  rcases (t.erase k).eq_empty_or_nonempty with h_emp | h_ne
  · have hnorm1 : ‖B_k ζ‖ = 1 := by simp [B_k, h_emp, Circle.norm_coe]
    rw [hnorm1]
    exact hquot_lt1.le
  · have hBk_norm : ∀ ξ : ℂ,
        ‖B_k ξ‖ = ∏ j ∈ t.erase k, TauCeti.pseudoHyperbolicExpr ξ (z j) := fun ξ ↦ by
      dsimp only [B_k]
      rw [norm_mul, Circle.norm_coe, one_mul, norm_prod]
      exact Finset.prod_congr rfl fun j _ ↦
        norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr _ _
    have hBk_maps : MapsTo B_k (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro ξ hξ
      rw [mem_ball_zero_iff, hBk_norm]
      obtain ⟨j₀, hj₀⟩ := h_ne
      rw [← Finset.mul_prod_erase (t.erase k) _ hj₀]
      have hj₀_lt : TauCeti.pseudoHyperbolicExpr ξ (z j₀) < 1 :=
        TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hξ (hz.1 j₀)
      have hprod_le : ∏ j ∈ (t.erase k).erase j₀, TauCeti.pseudoHyperbolicExpr ξ (z j) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          fun j _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hξ (hz.1 j)).le
      nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg ξ (z j₀),
        Finset.prod_nonneg (s := (t.erase k).erase j₀)
          (f := fun j ↦ TauCeti.pseudoHyperbolicExpr ξ (z j))
          fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _]
    have hBk_diff : DifferentiableOn ℂ B_k (ball (0 : ℂ) 1) := by
      refine (differentiableOn_const (u : ℂ)).mul ?_
      refine DifferentiableOn.fun_finsetProd fun j _ ↦ ?_
      refine differentiableOn_normalizedBlaschkeFactor_of_mem.mono fun ξ hξ ↦ ?_
      exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hξ (hz.1 j)
    have hsp : TauCeti.pseudoHyperbolicExpr (B_k ζ) (B_k (z k)) ≤
        TauCeti.pseudoHyperbolicExpr ζ (z k) :=
      TauCeti.pseudoHyperbolicExpr_map_le hBk_diff hBk_maps hζ (hz.1 k)
    have hsp_η : TauCeti.pseudoHyperbolicExpr (B_k ζ) (B_k (z k)) ≤ η := hsp.trans hclose
    have hBk_zk_ge : δ ≤ ‖B_k (z k)‖ := by
      rw [hBk_norm]
      rcases hz.2 with ⟨_, _, hsep_hz⟩
      have hm_k := (hsep_hz k).1
      let t' : Finset {j : ι // j ≠ k} := (t.erase k).subtype (fun j ↦ j ≠ k)
      have hfilter : (t.erase k).filter (fun j ↦ j ≠ k) = t.erase k :=
        Finset.filter_true_of_mem fun j hj ↦ Finset.ne_of_mem_erase hj
      have hprod_eq : ∏ j ∈ t.erase k, TauCeti.pseudoHyperbolicExpr (z k) (z j) =
          ∏ j ∈ t', TauCeti.pseudoHyperbolicExpr (z j.1) (z k) := by
        rw [← hfilter, ← Finset.prod_subtype_eq_prod_filter]
        exact Finset.prod_congr rfl fun j _ ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
      rw [hprod_eq]
      exact (hsep k).trans (tprod_le_finset_prod_of_nonneg_of_le_one hm_k
        (fun j ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz.1 j.1) (hz.1 k)).le) t')
    have hζ_lt1 : ‖B_k ζ‖ < 1 := mem_ball_zero_iff.mp (hBk_maps hζ)
    have hzk_lt1 : ‖B_k (z k)‖ < 1 := mem_ball_zero_iff.mp (hBk_maps (hz.1 k))
    have hrev :=
      TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one hζ_lt1 hzk_lt1
    have hden_pos : 0 < 1 - ‖B_k ζ‖ * ‖B_k (z k)‖ := by
      nlinarith [norm_nonneg (B_k ζ), norm_nonneg (B_k (z k))]
    have hle_abs : ‖B_k (z k)‖ - ‖B_k ζ‖ ≤ η * (1 - ‖B_k ζ‖ * ‖B_k (z k)‖) := by
      have h1 : |‖B_k ζ‖ - ‖B_k (z k)‖| ≤ η * (1 - ‖B_k ζ‖ * ‖B_k (z k)‖) :=
        (div_le_iff₀ hden_pos).mp (hrev.trans hsp_η)
      have h2 : ‖B_k (z k)‖ - ‖B_k ζ‖ ≤ |‖B_k ζ‖ - ‖B_k (z k)‖| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact h2.trans h1
    have hden_a : 0 < 1 - ‖B_k (z k)‖ * η := by nlinarith [norm_nonneg (B_k (z k))]
    have h_a_bound : (‖B_k (z k)‖ - η) / (1 - ‖B_k (z k)‖ * η) ≤ ‖B_k ζ‖ := by
      rw [div_le_iff₀ hden_a]
      linarith
    have hmono : (δ - η) / (1 - δ * η) ≤ (‖B_k (z k)‖ - η) / (1 - ‖B_k (z k)‖ * η) := by
      rw [div_le_div_iff₀ h1mδη_pos hden_a]
      have hdiff : (‖B_k (z k)‖ - η) * (1 - δ * η) - (δ - η) * (1 - ‖B_k (z k)‖ * η) =
          (‖B_k (z k)‖ - δ) * (1 - η ^ 2) := by ring
      have hpos : 0 ≤ (‖B_k (z k)‖ - δ) * (1 - η ^ 2) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    exact hmono.trans h_a_bound

/-- Quantitative lower bound outside the Hoffman discs: if $z$ is uniformly separated with lower
bound $\delta \in (0, 1)$, $0 < \eta < (1 - \sqrt{1 - \delta^2}) / \delta$, and $w \in B(0, 1)$
satisfies $\rho_{\mathrm{ph}}(w, z_k) \ge \eta$ for all $k$, then
$\|B_{u, z}(w)\| \ge \eta (\delta - \eta) / (1 - \delta \eta)$. -/
theorem hoffman_lower_bound {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsUniformlySeparatedSeq z)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ)
    (hsep : ∀ k : ι,
      δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hfar : ∀ k : ι, η ≤ TauCeti.pseudoHyperbolicExpr w (z k)) :
    η * ((δ - η) / (1 - δ * η)) ≤ ‖blaschkeSeqMap u z w‖ := by
  classical
  obtain ⟨hη_lt_δ, hη_lt1, h1mδη_pos, _, _, hquot_lt1⟩ :=
    hoffman_constants_bounds hδ0 hδ1 hη0 hη1
  set m : ℝ := η * ((δ - η) / (1 - δ * η))
  have hquot_pos : 0 < (δ - η) / (1 - δ * η) := div_pos (by linarith) h1mδη_pos
  have hm_pos : 0 < m := mul_pos hη0 hquot_pos
  have hm_le1 : m ≤ 1 := by
    have hm_lt1 : m < 1 := by nlinarith
    exact hm_lt1.le
  have hmult : Multipliable fun k : ι ↦ TauCeti.pseudoHyperbolicExpr w (z k) :=
    multipliable_pseudoHyperbolicExpr hz.isBlaschkeSeq hw
  rw [norm_blaschkeSeqMap_eq_tprod u hz.isBlaschkeSeq hw]
  refine ge_of_tendsto hmult.hasProd (Eventually.of_forall fun s ↦ ?_)
  let B_s : ℂ → ℂ := fun ξ ↦ (u : ℂ) * ∏ k ∈ s, normalizedBlaschkeFactor (z k) ξ
  have hBs_norm : ∀ ξ : ℂ, ‖B_s ξ‖ = ∏ k ∈ s, TauCeti.pseudoHyperbolicExpr ξ (z k) := fun ξ ↦ by
    dsimp only [B_s]
    rw [norm_mul, Circle.norm_coe, one_mul, norm_prod]
    exact Finset.prod_congr rfl fun k _ ↦
      norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr _ _
  have hBs_erase : ∀ (ξ : ℂ) {k : ι}, k ∈ s →
      ‖B_s ξ‖ = TauCeti.pseudoHyperbolicExpr ξ (z k) *
        ‖(u : ℂ) * ∏ j ∈ s.erase k, normalizedBlaschkeFactor (z j) ξ‖ := fun ξ _ hks ↦ by
    rw [hBs_norm, ← Finset.mul_prod_erase s _ hks]
    congr 1
    rw [norm_mul, Circle.norm_coe, one_mul, norm_prod]
    exact Finset.prod_congr rfl fun j _ ↦
      (norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr _ _).symm
  rw [← hBs_norm w]
  rcases s.eq_empty_or_nonempty with rfl | _hs_ne
  · simp only [B_s, Finset.prod_empty, mul_one, Circle.norm_coe]
    exact hm_le1
  · by_cases h_eq : ∃ k ∈ s, TauCeti.pseudoHyperbolicExpr w (z k) = η
    · obtain ⟨k, hks, hwk⟩ := h_eq
      have hsub_ge := finset_subprod_lower_bound u hz hδ0 hδ1 hη0 hη1 hsep (t := s) hw (hwk.le)
      rw [hBs_erase w hks, hwk]
      exact mul_le_mul_of_nonneg_left hsub_ge hη0.le
    · have hw_gt : ∀ k ∈ s, η < TauCeti.pseudoHyperbolicExpr w (z k) := fun k hk ↦
        lt_of_le_of_ne (hfar k) (fun h ↦ h_eq ⟨k, hk, h.symm⟩)
      let D : ι → Set ℂ := fun k ↦
        {ξ ∈ closedBall (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr ξ (z k) ≤ η}
      let O : ι → Set ℂ := fun k ↦
        {ξ ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr ξ (z k) < η}
      let K : Set ℂ := ⋃ k ∈ s, D k
      let U : Set ℂ := ball (0 : ℂ) 1 \ K
      have hph_cont : ∀ k : ι,
          ContinuousOn (fun ξ : ℂ ↦ TauCeti.pseudoHyperbolicExpr ξ (z k))
            (closedBall (0 : ℂ) 1) := fun k ↦ by
        refine ContinuousOn.congr ?_ fun ξ _ ↦ TauCeti.pseudoHyperbolicExpr_def ξ (z k)
        refine (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun ξ hξ ↦ ?_).norm
        exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hξ) (mem_ball_zero_iff.mp (hz.1 k))
      have hD_closed : ∀ k : ι, IsClosed (D k) := fun k ↦
        (hph_cont k).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
      have hO_open : ∀ k : ι, IsOpen (O k) := fun k ↦
        ((hph_cont k).mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Iio
      have hK_closed : IsClosed K := isClosed_biUnion_finset fun k _ ↦ hD_closed k
      have hU_open : IsOpen U := isOpen_ball.sdiff hK_closed
      have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset Set.sdiff_subset
      have hw_mem_U : w ∈ U := by
        refine ⟨hw, ?_⟩
        simp only [K, Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro k hks hD
        exact (hw_gt k hks).not_ge hD.2
      have hcl_sub_closedBall : closure U ⊆ closedBall (0 : ℂ) 1 :=
        (closure_mono Set.sdiff_subset).trans (closure_ball (0 : ℂ) one_ne_zero).le
      have hcl_ge : ∀ ξ ∈ closure U, ∀ k ∈ s, η ≤ TauCeti.pseudoHyperbolicExpr ξ (z k) := by
        intro ξ hξ k hks
        have hξ_cb : ξ ∈ closedBall (0 : ℂ) 1 := hcl_sub_closedBall hξ
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hξ_cb) with hlt | heq
        · have hO_disj : U ⊆ (O k)ᶜ := by
            intro y hy hyO
            exact hy.2 (Set.mem_biUnion hks ⟨ball_subset_closedBall hyO.1, hyO.2.le⟩)
          have hcl_notO : closure U ⊆ (O k)ᶜ :=
            closure_minimal hO_disj (hO_open k).isClosed_compl
          have hξ_notO : ξ ∉ O k := hcl_notO hξ
          by_contra hlt_η
          exact hξ_notO ⟨mem_ball_zero_iff.mpr hlt, not_le.mp hlt_η⟩
        · have hph1 : TauCeti.pseudoHyperbolicExpr ξ (z k) = 1 := by
            rw [← norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
            exact norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
              (mem_ball_zero_iff.mp (hz.1 k)) heq
          rw [hph1]
          exact hη_lt1.le
      have hBs_ne : ∀ ξ ∈ closure U, B_s ξ ≠ 0 := by
        intro ξ hξ h0
        have hnorm0 : ‖B_s ξ‖ = 0 := by rw [h0, norm_zero]
        rw [hBs_norm, Finset.prod_eq_zero_iff] at hnorm0
        rcases hnorm0 with ⟨k, hks, hpk⟩
        have := hcl_ge ξ hξ k hks
        linarith
      let Ω_s : Set ℂ := {ξ : ℂ | ∀ k ∈ s, 1 - starRingEnd ℂ (z k) * ξ ≠ 0}
      have hΩ_open : IsOpen Ω_s := by
        have hΩ_eq : Ω_s = ⋂ k ∈ s, {ξ : ℂ | 1 - starRingEnd ℂ (z k) * ξ ≠ 0} := by
          ext ξ; simp [Ω_s]
        rw [hΩ_eq]
        refine isOpen_biInter_finset fun k _ ↦ ?_
        exact (isClosed_eq (continuous_const.sub (continuous_const.mul continuous_id))
          continuous_const).isOpen_compl
      have hcb_sub_Ω : closedBall (0 : ℂ) 1 ⊆ Ω_s := fun ξ hξ k _ ↦
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hξ) (mem_ball_zero_iff.mp (hz.1 k))
      have hBs_diff_Ω : DifferentiableOn ℂ B_s Ω_s := by
        refine (differentiableOn_const (u : ℂ)).mul ?_
        refine DifferentiableOn.fun_finsetProd fun k hk ↦ ?_
        exact differentiableOn_normalizedBlaschkeFactor_of_mem.mono fun ξ hξ ↦ hξ k hk
      have hinv_diff_cl : DiffContOnCl ℂ (fun ξ ↦ (B_s ξ)⁻¹) U := by
        refine ⟨?_, ?_⟩
        · have hU_sub_Ω : U ⊆ Ω_s :=
            Set.sdiff_subset.trans (ball_subset_closedBall.trans hcb_sub_Ω)
          exact (hBs_diff_Ω.mono hU_sub_Ω).inv fun ξ hξ ↦ hBs_ne ξ (subset_closure hξ)
        · have hcl_sub_Ω : closure U ⊆ Ω_s := hcl_sub_closedBall.trans hcb_sub_Ω
          exact (hBs_diff_Ω.continuousOn.mono hcl_sub_Ω).inv₀ hBs_ne
      have hfront_le : ∀ ξ ∈ frontier U, ‖(B_s ξ)⁻¹‖ ≤ m⁻¹ := by
        intro ξ hξ
        have hξ_mem : ξ ∈ closure U ∧ ξ ∉ U := ⟨hξ.1, hU_open.interior_eq ▸ hξ.2⟩
        have hξ_cb : ξ ∈ closedBall (0 : ℂ) 1 := hcl_sub_closedBall hξ_mem.1
        have hm_le_norm : m ≤ ‖B_s ξ‖ := by
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hξ_cb) with hlt | heq
          · have hξ_ball : ξ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
            have hξ_K : ξ ∈ K := by
              by_contra hnot
              exact hξ_mem.2 ⟨hξ_ball, hnot⟩
            obtain ⟨k, hks, hξ_D⟩ := Set.mem_iUnion₂.mp hξ_K
            have hsub_ge :=
              finset_subprod_lower_bound u hz hδ0 hδ1 hη0 hη1 hsep (t := s) hξ_ball hξ_D.2
            rw [hBs_erase ξ hks]
            exact mul_le_mul (hcl_ge ξ hξ_mem.1 k hks) hsub_ge hquot_pos.le
              (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          · have hnorm1 : ‖B_s ξ‖ = 1 := by
              rw [hBs_norm]
              exact Finset.prod_eq_one fun k _ ↦ by
                rw [← norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
                exact norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
                  (mem_ball_zero_iff.mp (hz.1 k)) heq
            rw [hnorm1]
            exact hm_le1
        rw [norm_inv]
        exact inv_anti₀ hm_pos hm_le_norm
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hinv_diff_cl hfront_le
        (subset_closure hw_mem_U)
      rw [norm_inv] at hmax
      have hBs_w_pos : 0 < ‖B_s w‖ := norm_pos_iff.mpr (hBs_ne w (subset_closure hw_mem_U))
      calc m = m * (‖B_s w‖⁻¹ * ‖B_s w‖) := by field_simp [hBs_w_pos.ne']
        _ ≤ m * (m⁻¹ * ‖B_s w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax hBs_w_pos.le) hm_pos.le
        _ = ‖B_s w‖ := by field_simp [hm_pos.ne']

/-- **Hoffman's separation lemma (quantitative Cima–Mortini form)**: for a uniformly separated
sequence $z : \iota \to B(0, 1)$ with lower separation product $\delta \in (0, 1)$,
$0 < \eta < (1 - \sqrt{1 - \delta^2}) / \delta$, and $0 < \varepsilon < \eta (\delta - \eta) /
(1 - \delta \eta)$:
1. the pseudohyperbolic discs $\{w \in B(0, 1) : \rho_{\mathrm{ph}}(w, z_k) < \eta\}$ are
   pairwise disjoint;
2. $\{w \in B(0, 1) : \|B_{u, z}(w)\| < \varepsilon\} \subseteq
   \bigcup_{k \in \iota} \{w \in B(0, 1) : \rho_{\mathrm{ph}}(w, z_k) < \eta\}$;
3. $\bigcup_{k \in \iota} \{w \in B(0, 1) : \rho_{\mathrm{ph}}(w, z_k) < \eta\} \subseteq
   \{w \in B(0, 1) : \|B_{u, z}(w)\| < \eta\}$. -/
theorem hoffman_separation {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsUniformlySeparatedSeq z)
    {δ η ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ) (hε0 : 0 < ε)
    (hε1 : ε < η * ((δ - η) / (1 - δ * η)))
    (hsep : ∀ k : ι,
      δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) :
    (Pairwise fun j k ↦
      Disjoint {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z j) < η}
        {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z k) < η}) ∧
      ({w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u z w‖ < ε} ⊆
        ⋃ k : ι, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z k) < η}) ∧
      ((⋃ k : ι, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z k) < η}) ⊆
        {w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u z w‖ < η}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro w ⟨hw, hj_lt⟩ ⟨_, hk_lt⟩
    exact pair_pseudoHyperbolic_gt_of_sep hz hδ0 hδ1 hη0 hη1 hsep hjk hw ⟨hj_lt.le, hk_lt.le⟩
  · intro w hw
    rcases hw with ⟨hw_ball, hw_lt⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    have hfar : ∀ k : ι, η ≤ TauCeti.pseudoHyperbolicExpr w (z k) := fun k ↦ hnot k hw_ball
    have hlb := hoffman_lower_bound u hz hδ0 hδ1 hη0 hη1 hsep hw_ball hfar
    have h1 : 1 < (η * ((δ - η) / (1 - δ * η))) / ε := (one_lt_div hε0).mpr hε1
    have h2 : (η * ((δ - η) / (1 - δ * η))) / ε ≤ ‖blaschkeSeqMap u z w‖ / ε :=
      div_le_div_of_nonneg_right hlb hε0.le
    have h3 : ‖blaschkeSeqMap u z w‖ / ε < 1 := (div_lt_one hε0).mpr hw_lt
    exact (h1.trans_le h2).not_gt h3
  · intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨k, hw_ball, hk_lt⟩
    refine ⟨hw_ball, ?_⟩
    rw [norm_blaschkeSeqMap_eq_tprod u hz.isBlaschkeSeq hw_ball]
    have hmult := multipliable_pseudoHyperbolicExpr hz.isBlaschkeSeq hw_ball
    have hle := tprod_le_single_of_nonneg_of_le_one hmult
      (fun j ↦ TauCeti.pseudoHyperbolicExpr_nonneg w (z j))
      (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw_ball (hz.1 j)).le) k
    exact hle.trans_lt hk_lt

/-- Hyperbolic-derivative formulation of Hoffman's separation lemma: for a Blaschke sequence $z$
satisfying $(1 - \|z_k\|^2) \|B'_{u, z}(z_k)\| \ge \delta \in (0, 1)$ for every $k \in \iota$,
the three separation and sublevel containment conclusions of `Complex.hoffman_separation` hold. -/
theorem hoffman_separation_of_deriv {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    {δ η ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ) (hε0 : 0 < ε)
    (hε1 : ε < η * ((δ - η) / (1 - δ * η)))
    (hderiv : ∀ k : ι, δ ≤ (1 - ‖z k‖ ^ 2) * ‖deriv (blaschkeSeqMap u z) (z k)‖) :
    (Pairwise fun j k ↦
      Disjoint {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z j) < η}
        {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z k) < η}) ∧
      ({w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u z w‖ < ε} ⊆
        ⋃ k : ι, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z k) < η}) ∧
      ((⋃ k : ι, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (z k) < η}) ⊆
        {w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u z w‖ < η}) := by
  have hz_sep : IsUniformlySeparatedSeq z := isUniformlySeparatedSeq_of_deriv u hz hδ0 hderiv
  have hsep : ∀ k : ι,
      δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k) := fun k ↦ by
    have h1 := (hderiv k).trans_eq (norm_deriv_blaschkeSeqMap_mul_one_sub_sq u hz k)
    have hcomm : (fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) =
        (fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.1)) := by
      ext j; exact TauCeti.pseudoHyperbolicExpr_comm _ _
    rwa [hcomm]
  exact hoffman_separation u hz_sep hδ0 hδ1 hη0 hη1 hε0 hε1 hsep

/-- Finite `Finset ℂ` Blaschke-product wrapper for Hoffman's separation lemma: for any finite
set $s \subset B(0, 1)$ satisfying $\prod_{b \in s \setminus \{a\}} \rho_{\mathrm{ph}}(b, a)
\ge \delta$ at every $a \in s$, the pseudohyperbolic discs
$\{w \in B(0, 1) : \rho_{\mathrm{ph}}(w, a) < \eta\}$ are pairwise disjoint on $s$ and bracket the
sublevel set $\{w \in B(0, 1) : \|B_{u, s}(w)\| < \varepsilon\}$. -/
theorem hoffman_separation_finset (u : Circle) {s : Finset ℂ} (hs : ∀ a ∈ s, a ∈ ball (0 : ℂ) 1)
    {δ η ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ) (hε0 : 0 < ε)
    (hε1 : ε < η * ((δ - η) / (1 - δ * η)))
    (hsep : ∀ a ∈ s, δ ≤ ∏ b ∈ s.erase a, TauCeti.pseudoHyperbolicExpr b a) :
    ((s : Set ℂ).Pairwise fun a b ↦
      Disjoint {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w a < η}
        {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w b < η}) ∧
      ({w ∈ ball (0 : ℂ) 1 | ‖blaschkeProduct u s.val w‖ < ε} ⊆
        ⋃ a ∈ s, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w a < η}) ∧
      ((⋃ a ∈ s, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w a < η}) ⊆
        {w ∈ ball (0 : ℂ) 1 | ‖blaschkeProduct u s.val w‖ < η}) := by
  classical
  let ι : Type := {a : ℂ // a ∈ s}
  let z : ι → ℂ := Subtype.val
  have hz_ball : ∀ k : ι, z k ∈ ball (0 : ℂ) 1 := fun k ↦ hs k.1 k.2
  have hz_sep : IsUniformlySeparatedSeq z :=
    isUniformlySeparatedSeq_of_finite_of_injective hz_ball Subtype.val_injective
  have hsep_ι : ∀ k : ι,
      δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k) := by
    intro k
    rw [tprod_fintype]
    let e : {j : ι // j ≠ k} ≃ {b : ℂ // b ∈ s.erase k.1} :=
      { toFun := fun j ↦ ⟨j.1.1, Finset.mem_erase.mpr
          ⟨fun h ↦ j.2 (Subtype.ext h), j.1.2⟩⟩
        invFun := fun b ↦ ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩,
          fun h ↦ (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun j ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun b ↦ Subtype.ext rfl }
    have hprod_eq : ∏ j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k) =
        ∏ b ∈ s.erase k.1, TauCeti.pseudoHyperbolicExpr b k.1 := by
      rw [← Finset.prod_coe_sort (s.erase k.1) (fun b ↦ TauCeti.pseudoHyperbolicExpr b k.1)]
      exact Fintype.prod_equiv e _ _ fun j ↦ rfl
    rw [hprod_eq]
    exact hsep k.1 k.2
  obtain ⟨hdisj, hsub1, hsub2⟩ := hoffman_separation u hz_sep hδ0 hδ1 hη0 hη1 hε0 hε1 hsep_ι
  have hnorm_eq : ∀ w : ℂ, ‖blaschkeProduct u s.val w‖ = ‖blaschkeSeqMap u z w‖ := fun w ↦ by
    rw [blaschkeProduct_def, norm_mul, Circle.norm_coe, one_mul, blaschkeSeqMap_def, norm_mul,
      Circle.norm_coe, one_mul, tprod_fintype]
    have hprod_left : ‖(s.val.map fun a ↦ blaschkeFactor a w).prod‖ =
        ∏ a ∈ s, TauCeti.pseudoHyperbolicExpr w a := by
      have h1 : (s.val.map fun a ↦ blaschkeFactor a w).prod = ∏ a ∈ s, blaschkeFactor a w := rfl
      rw [h1, norm_prod]
      exact Finset.prod_congr rfl fun a _ ↦ norm_blaschkeFactor_eq_pseudoHyperbolicExpr a w
    have hprod_right : ‖∏ k : ι, normalizedBlaschkeFactor (z k) w‖ =
        ∏ a ∈ s, TauCeti.pseudoHyperbolicExpr w a := by
      rw [norm_prod]
      simp_rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
      exact Finset.prod_coe_sort s (fun a ↦ TauCeti.pseudoHyperbolicExpr w a)
    rw [hprod_left, hprod_right]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact hdisj (fun h ↦ hab (congrArg Subtype.val h) : (⟨a, ha⟩ : ι) ≠ ⟨b, hb⟩)
  · intro w hw
    have hw' : w ∈ {w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u z w‖ < ε} :=
      ⟨hw.1, by rw [← hnorm_eq w]; exact hw.2⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub1 hw')
    exact Set.mem_iUnion₂.mpr ⟨k.1, k.2, hk⟩
  · intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨a, ha, hwa⟩
    have hmem := hsub2 (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hwa⟩)
    exact ⟨hmem.1, by rw [hnorm_eq w]; exact hmem.2⟩

end HoffmanSeparationLemma

section HoffmanSeparationWitnesses

/-- Infinite non-vacuity witness: the dyadic interpolating sequence `dyadicBlaschkeSeq` satisfies
`Complex.hoffman_separation` for suitable separation parameters `δ, η, ε > 0`. -/
theorem hoffman_separation_dyadicBlaschkeSeq_witness (u : Circle) :
    ∃ (δ η ε : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < (1 - Real.sqrt (1 - δ ^ 2)) / δ ∧
      0 < ε ∧ ε < η * ((δ - η) / (1 - δ * η)) ∧
      (Pairwise fun j k ↦
        Disjoint
          {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (dyadicBlaschkeSeq j) < η}
          {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (dyadicBlaschkeSeq k) < η}) ∧
      ({w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u dyadicBlaschkeSeq w‖ < ε} ⊆
        ⋃ k : ℕ,
          {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (dyadicBlaschkeSeq k) < η}) ∧
      ((⋃ k : ℕ,
          {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w (dyadicBlaschkeSeq k) < η}) ⊆
        {w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u dyadicBlaschkeSeq w‖ < η}) := by
  obtain ⟨_, δ', hδ', hsep'⟩ := isUniformlySeparatedSeq_dyadicBlaschkeSeq
  let δ : ℝ := min δ' (1 / 2)
  have hδ0 : 0 < δ := lt_min hδ' (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsqrt_lt1 : Real.sqrt (1 - δ ^ 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  let η : ℝ := (1 - Real.sqrt (1 - δ ^ 2)) / (2 * δ)
  have hη0 : 0 < η := div_pos (sub_pos.mpr hsqrt_lt1) (by positivity)
  have hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ := by
    dsimp only [η]
    rw [div_lt_div_iff₀ (by positivity) hδ0]
    nlinarith [sub_pos.mpr hsqrt_lt1]
  obtain ⟨_, _, _, _, hη_lt_q, _⟩ := hoffman_constants_bounds hδ0 hδ1 hη0 hη1
  let ε : ℝ := (1 / 2) * (η * ((δ - η) / (1 - δ * η)))
  have hm_pos : 0 < η * ((δ - η) / (1 - δ * η)) := mul_pos hη0 (hη0.trans hη_lt_q)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < η * ((δ - η) / (1 - δ * η)) := by dsimp only [ε]; linarith
  have hsep : ∀ k : ℕ,
      δ ≤ ∏' j : {j : ℕ // j ≠ k},
        TauCeti.pseudoHyperbolicExpr (dyadicBlaschkeSeq j.1) (dyadicBlaschkeSeq k) :=
    fun k ↦ (min_le_left _ _).trans (hsep' k).2
  exact ⟨δ, η, ε, hδ0, hδ1, hη0, hη1, hε0, hε1,
    hoffman_separation u isUniformlySeparatedSeq_dyadicBlaschkeSeq hδ0 hδ1 hη0 hη1 hε0 hε1 hsep⟩

/-- Concrete rational two-point witness for `Complex.hoffman_separation_finset` on
$s = \{0, 1/2\}$ with $\delta = 1/2$, $\eta = 1/8$, and $\varepsilon = 1/32$. -/
theorem hoffman_separation_twoPoint_witness (u : Circle) :
    let s : Finset ℂ := {0, (1 / 2 : ℂ)}
    ((s : Set ℂ).Pairwise fun a b ↦
      Disjoint {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w a < 1 / 8}
        {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w b < 1 / 8}) ∧
      ({w ∈ ball (0 : ℂ) 1 | ‖blaschkeProduct u s.val w‖ < 1 / 32} ⊆
        ⋃ a ∈ s, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w a < 1 / 8}) ∧
      ((⋃ a ∈ s, {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w a < 1 / 8}) ⊆
        {w ∈ ball (0 : ℂ) 1 | ‖blaschkeProduct u s.val w‖ < 1 / 8}) := by
  intro s
  have hs : ∀ a ∈ s, a ∈ ball (0 : ℂ) 1 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · exact mem_ball_self zero_lt_one
    · rw [Finset.mem_singleton.mp ha1, mem_ball_zero_iff]
      norm_num
  have hη1 : (1 / 8 : ℝ) < (1 - Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2) := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < 15 / 16 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hε1 : (1 / 32 : ℝ) < (1 / 8) * (((1 / 2 : ℝ) - 1 / 8) / (1 - (1 / 2) * (1 / 8))) := by
    norm_num
  have hsep : ∀ a ∈ s, (1 / 2 : ℝ) ≤ ∏ b ∈ s.erase a, TauCeti.pseudoHyperbolicExpr b a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · have her : s.erase (0 : ℂ) = {(1 / 2 : ℂ)} :=
        Finset.erase_insert (by norm_num : (0 : ℂ) ∉ ({(1 / 2 : ℂ)} : Finset ℂ))
      rw [her, Finset.prod_singleton, TauCeti.pseudoHyperbolicExpr_zero_right]
      norm_num
    · rcases Finset.mem_singleton.mp ha1 with rfl
      have her : s.erase (1 / 2 : ℂ) = {(0 : ℂ)} := by
        rw [show s = insert (1 / 2 : ℂ) {(0 : ℂ)} from Finset.pair_comm 0 (1 / 2 : ℂ)]
        exact Finset.erase_insert (by norm_num : (1 / 2 : ℂ) ∉ ({(0 : ℂ)} : Finset ℂ))
      rw [her, Finset.prod_singleton, TauCeti.pseudoHyperbolicExpr_zero_left]
      norm_num
  exact hoffman_separation_finset u hs (by norm_num) (by norm_num) (by norm_num) hη1
    (by norm_num) hε1 hsep

/-- Empty-index witness: for `ι = Empty`, the sublevel set
$\{w \in B(0, 1) : \|B_{u, \mathrm{Empty.elim}}(w)\| < \varepsilon\}$ is empty whenever
$\varepsilon < \eta (\delta - \eta) / (1 - \delta \eta)$. -/
theorem hoffman_separation_empty_witness (u : Circle) {δ η ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hη1 : η < (1 - Real.sqrt (1 - δ ^ 2)) / δ) (hε0 : 0 < ε)
    (hε1 : ε < η * ((δ - η) / (1 - δ * η))) :
    {w ∈ ball (0 : ℂ) 1 | ‖blaschkeSeqMap u Empty.elim w‖ < ε} = ∅ := by
  have hz : IsUniformlySeparatedSeq (Empty.elim : Empty → ℂ) :=
    isUniformlySeparatedSeq_of_finite_of_injective (z := Empty.elim)
      (fun k ↦ isEmptyElim k) (fun k ↦ isEmptyElim k)
  have hsub :=
    (hoffman_separation u hz hδ0 hδ1 hη0 hη1 hε0 hε1 (fun k ↦ isEmptyElim k)).2.1
  rw [Set.iUnion_of_empty] at hsub
  exact Set.subset_empty_iff.mp hsub

/-- Sharpness witness for colliding zeros: for the constant sequence $z : \mathrm{Fin}\, 2 \to
\mathbb{C}$ taking value $0$ twice, $z$ is a Blaschke sequence yet
$(1 - \|z_0\|^2) \|B'_{u, z}(z_0)\| = 0$ and $z$ is not uniformly separated. -/
theorem norm_deriv_blaschkeSeqMap_pair_zero_eq_zero (u : Circle) :
    let z : Fin 2 → ℂ := fun _ ↦ 0
    IsBlaschkeSeq z ∧
      (1 - ‖z 0‖ ^ 2) * ‖deriv (blaschkeSeqMap u z) (z 0)‖ = 0 ∧
      ¬ IsUniformlySeparatedSeq z := by
  intro z
  have hz : IsBlaschkeSeq z := isBlaschkeSeq_of_finite fun _ ↦ mem_ball_self zero_lt_one
  refine ⟨hz, ?_, fun hsep ↦ ?_⟩
  · rw [norm_deriv_blaschkeSeqMap_mul_one_sub_sq u hz 0]
    exact tprod_of_exists_eq_zero ⟨⟨1, by decide⟩, by simp [z]⟩
  · have h01 : (0 : Fin 2) = 1 := hsep.injective (rfl : z 0 = z 1)
    exact absurd h01 (by decide)

end HoffmanSeparationWitnesses

end Complex
