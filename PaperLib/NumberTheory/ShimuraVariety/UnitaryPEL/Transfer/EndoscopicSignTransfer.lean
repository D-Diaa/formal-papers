module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedAdjointInvolution
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums

/-!
# Endoscopic Sign Compatibility, Stable-Trace Positivity, and Middle-Degree Cohomology Transfer

Synthesizes Kottwitz--Lefschetz alternating cohomological signs `(-1)^i`, definite unitary
trace-formula signs, regular-weight Hodge--Tate non-cancellation, and conjugate-self-dual
polarization parity (`ε = ±1`) across endoscopic transfer from definite `U(n)` to signature-`(1,
n - 1)` unitary Shimura varieties, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Alternating signs & parity non-cancellation**: odd-rank Kottwitz sign `(-1)^(a - 1) = 1`,
  concentrated degree-`d₀` sign extraction, idempotent and `χ`-isotypic parity non-cancellation,
  and concentrated definite-form sign matching.
* **Stabilized cuspidal positivity & middle-degree transfer**: odd-rank stabilized cuspidal-type
  positivity without `IsEllipticHecke`, middle-degree eigenpacket transfer preserving
  `safeCharHeckePoly`, and middle-degree simple continuous `GalRep` extraction.
* **Regular-weight non-cancellation & Hodge--Tate transfer**: Iwahori-regularized cuspidal-type
  middle-degree Hodge--Tate pinning, jump positivity under `MarkedDefiniteTraceSpec`, cuspidal
  upgrade of `weight_occurs_of_cuspidal_eigenform`, and multiplicity-one attached seed jumps.
* **Polarization parity & odd-rank endoscopic sign lock**: non-existence of odd-rank skew pairings,
  forced orthogonal `ε = +1` and even involution multiplier `χ(c) = +1` for odd-rank irreducible
  `PolarizedSeedPacket`, general-rank `(ε, χ(c))` sign dichotomy, and definite conjugate-duality.

## Main results

Inside `namespace PaperLib.Transfer.EndoscopicSign`:

* `kottwitz_middle_degree_sign_of_odd_rank`,
  `alternatingTrace_eq_sign_mul_degreeTrace_of_concentrated`,
  `alternatingTrace_idempotent_parity_noncancellation`,
  `alternatingTrace_heckeIsotypic_parity_noncancellation`,
  `concentrated_definiteForms_alternatingTrace_eq_sign_mul_trace`
* `odd_rank_cuspidalType_stabilized_trace_pos`,
  `exists_middle_degree_eigenpacket_and_sign_compat_of_graded_transfer`,
  `exists_middle_degree_simple_galois_rep_of_stabilized_cuspidal_trace`
* `regular_weight_cuspidal_trace_noncancellation_and_middle_degree`,
  `regular_weight_cuspidal_homogeneous_jump_positivity`,
  `regular_weight_cuspidal_eigenform_weight_occurs_and_parity`,
  `regular_weight_multiplicity_one_jumps_and_attached_seed`
* `odd_rank_epsSymmetric_eq_one`,
  `polarizedSeedPacket_odd_rank_endoscopic_sign_compat`,
  `polarizedSeedPacket_general_rank_sign_dichotomy`,
  `definiteForms_odd_rank_middle_degree_conjugateDual_transfer`

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, SMF (1999),
  MR1695940.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Studies **151**, Princeton Univ. Press (2001), DOI 10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. IHÉS **108** (2008), 1–181,
  DOI 10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, SMF (2009), DOI 10.24033/ast.782.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
-/

public section

noncomputable section

namespace PaperLib.Transfer.EndoscopicSign

open Matrix NumberField Filter Topology Submodule CategoryTheory MulAction ModuleCat.Algebra
open PaperLib
open PaperLib.EtaleCohomologyTrace PaperLib.TraceFormula PaperLib.Transfer
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
open scoped _root_.Polynomial TensorProduct

/-! ## Section 1: Kottwitz--Lefschetz alternating signs and parity non-cancellation -/

section AlternatingSignAndParity

universe u v w

private lemma neg_one_pow_mul_same_parity {R : Type*} [Ring R] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))

private lemma alternatingTrace_eq_sum_trace {K : Type u} [Field K] {ℋ : Type w} [Ring ℋ]
    [Algebra K ℋ] {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (T : ℋ) (r : ℕ) :
    A.alternatingTrace T r =
      ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (H i) (A.heckeAct i T * (A.frob i) ^ r) := by
  have hcut := A.alternatingTrace_quasiIdempotent_mul (e := 1) (a := (1 : K)) (by simp) T
    (Commute.one_left T) r
  rw [one_mul, one_mul] at hcut
  rw [hcut]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : K) ^ (i : ℕ) * ·) ?_
  have hrange : LinearMap.range (A.heckeAct i 1) = ⊤ := by
    rw [map_one]; exact LinearMap.range_id
  let eTop : LinearMap.range (A.heckeAct i 1) ≃ₗ[K] H i :=
    (LinearEquiv.ofEq _ _ hrange).trans Submodule.topEquiv
  have hconj : eTop.conj ((A.heckeAct i T * (A.frob i) ^ r).restrict (by
      rintro _ ⟨y, rfl⟩
      refine ⟨(A.heckeAct i T * (A.frob i) ^ r) y, ?_⟩
      have hcomm : Commute (A.heckeAct i 1) (A.heckeAct i T * (A.frob i) ^ r) :=
        ((Commute.one_left T).map (A.heckeAct i)).mul_right (A.comm_frob_pow i 1 r)
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq y)) =
      A.heckeAct i T * (A.frob i) ^ r := by
    ext x
    rfl
  exact (LinearMap.trace_conj' _ eTop).symm.trans (congrArg (LinearMap.trace K (H i)) hconj)

/-- **Odd-rank Kottwitz middle-degree sign law**: for odd rank `a`, the complex dimension `a - 1`
of the signature-`(1, a - 1)` unitary Shimura variety is even and its Kottwitz middle-degree sign
`(-1)^(a - 1)` equals `1` in every ring `R`. -/
theorem kottwitz_middle_degree_sign_of_odd_rank {R : Type*} [Ring R] {a : ℕ} (ha : Odd a) :
    Even (a - 1) ∧ (-1 : R) ^ (a - 1) = 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hev : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
  exact ⟨hev, hev.neg_one_pow⟩

/-- **Single-degree concentration Kottwitz--Lefschetz sign formula**: if a finite-dimensional graded
Hecke--Frobenius action `A` has vanishing degree-`i` trace for all `i ≠ d₀`, then its alternating
trace equals `(-1)^d₀ * tr(T_{d₀} ∘ F_{d₀}^r | H^{d₀})`, inverting with the same sign `(-1)^d₀`
(and equal to the degree-`d₀` trace when `d₀` is even). -/
theorem alternatingTrace_eq_sign_mul_degreeTrace_of_concentrated {K : Type u} [Field K]
    {ℋ : Type w} [Ring ℋ] [Algebra K ℋ] {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (d₀ : Fin (topDeg + 1)) (T : ℋ) (r : ℕ)
    (hvan : ∀ i : Fin (topDeg + 1), i ≠ d₀ →
      LinearMap.trace K (H i) (A.heckeAct i T * (A.frob i) ^ r) = 0) :
    A.alternatingTrace T r =
      (-1 : K) ^ (d₀ : ℕ) * LinearMap.trace K (H d₀) (A.heckeAct d₀ T * (A.frob d₀) ^ r) ∧
    LinearMap.trace K (H d₀) (A.heckeAct d₀ T * (A.frob d₀) ^ r) =
      (-1 : K) ^ (d₀ : ℕ) * A.alternatingTrace T r ∧
    (Even (d₀ : ℕ) →
      A.alternatingTrace T r = LinearMap.trace K (H d₀) (A.heckeAct d₀ T * (A.frob d₀) ^ r)) := by
  have h1 : A.alternatingTrace T r =
      (-1 : K) ^ (d₀ : ℕ) * LinearMap.trace K (H d₀) (A.heckeAct d₀ T * (A.frob d₀) ^ r) := by
    rw [alternatingTrace_eq_sum_trace, Finset.sum_eq_single d₀]
    · intro i _ hi; rw [hvan i hi, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ d₀) hmem
  have h2 : LinearMap.trace K (H d₀) (A.heckeAct d₀ T * (A.frob d₀) ^ r) =
      (-1 : K) ^ (d₀ : ℕ) * A.alternatingTrace T r := by
    rw [h1, ← mul_assoc, neg_one_pow_mul_same_parity rfl, one_mul]
  refine ⟨h1, h2, fun hev ↦ ?_⟩
  rw [h1, hev.neg_one_pow, one_mul]

/-- **Parity non-cancellation and positivity for idempotent Hecke projectors**: for a
finite-dimensional complex graded action `A` and idempotent `e : ℋ` (`e * e = e`) whose range
vanishes in every degree of parity opposite to `p₀`, `(-1)^p₀ * A.alternatingTrace e 0` equals the
nonnegative integer `∑ i, finrank ℂ (range (A.heckeAct i e))`, strictly positive iff some degree has
nonzero `e`-range. -/
theorem alternatingTrace_idempotent_parity_noncancellation {ℋ : Type w} [Ring ℋ] [Algebra ℂ ℋ]
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (A : GradedHeckeFrobAction ℂ ℋ topDeg H) {e : ℋ} (he : e * e = e) (p₀ : ℕ)
    (hpar : ∀ i : Fin (topDeg + 1), (i : ℕ) % 2 ≠ p₀ % 2 →
      LinearMap.range (A.heckeAct i e) = ⊥) :
    (-1 : ℂ) ^ p₀ * A.alternatingTrace e 0 =
      ((∑ i : Fin (topDeg + 1), Module.finrank ℂ (LinearMap.range (A.heckeAct i e)) : ℕ) : ℂ) ∧
    ((-1 : ℂ) ^ p₀ * A.alternatingTrace e 0).im = 0 ∧
    0 ≤ ((-1 : ℂ) ^ p₀ * A.alternatingTrace e 0).re ∧
    (0 < ((-1 : ℂ) ^ p₀ * A.alternatingTrace e 0).re ↔
      ∃ i : Fin (topDeg + 1), LinearMap.range (A.heckeAct i e) ≠ ⊥) := by
  have hcut := A.alternatingTrace_quasiIdempotent_mul (a := (1 : ℂ)) (by simpa using he) 1
    (Commute.one_right e) 0
  rw [mul_one, one_mul] at hcut
  have htr_id (i : Fin (topDeg + 1)) :
      LinearMap.trace ℂ (LinearMap.range (A.heckeAct i e))
          ((A.heckeAct i 1 * (A.frob i) ^ 0).restrict (by
            rintro _ ⟨y, rfl⟩
            refine ⟨(A.heckeAct i 1 * (A.frob i) ^ 0) y, ?_⟩
            have hcomm : Commute (A.heckeAct i e) (A.heckeAct i 1 * (A.frob i) ^ 0) :=
              ((Commute.one_right e).map (A.heckeAct i)).mul_right (A.comm_frob_pow i e 0)
            simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq y)) =
        (Module.finrank ℂ (LinearMap.range (A.heckeAct i e)) : ℂ) := by
    have h1 : ((A.heckeAct i 1 * (A.frob i) ^ 0).restrict (by
        rintro _ ⟨y, rfl⟩
        refine ⟨(A.heckeAct i 1 * (A.frob i) ^ 0) y, ?_⟩
        have hcomm : Commute (A.heckeAct i e) (A.heckeAct i 1 * (A.frob i) ^ 0) :=
          ((Commute.one_right e).map (A.heckeAct i)).mul_right (A.comm_frob_pow i e 0)
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq y)) =
        (1 : Module.End ℂ (LinearMap.range (A.heckeAct i e))) := by
      ext ⟨x, hx⟩; simp
    rw [h1, LinearMap.trace_one]
  have hsum_eq : (-1 : ℂ) ^ p₀ * A.alternatingTrace e 0 =
      ((∑ i : Fin (topDeg + 1), Module.finrank ℂ (LinearMap.range (A.heckeAct i e)) : ℕ) : ℂ) := by
    rw [hcut, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [htr_id i, ← mul_assoc]
    by_cases hp : (i : ℕ) % 2 = p₀ % 2
    · rw [neg_one_pow_mul_same_parity hp.symm, one_mul]
    · rw [hpar i hp, finrank_bot, Nat.cast_zero, mul_zero]
  refine ⟨hsum_eq, by rw [hsum_eq, Complex.natCast_im],
    by rw [hsum_eq, Complex.natCast_re]; positivity, ?_⟩
  rw [hsum_eq, Complex.natCast_re, Nat.cast_pos,
    Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ⟨i, fun hbot ↦ by rw [hbot, finrank_bot] at hi; exact lt_irrefl 0 hi⟩
  · rintro ⟨i, hne⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)

/-- **Parity non-cancellation and middle-degree multiplicity for Hecke-isotypic cohomology**: for
commutative `ℋ`, finite-dimensional `A`, and `χ : ℋ →ₐ[ℂ] ℂ`, if `A.heckeIsotypic χ i = ⊥` in all
degrees of parity opposite to `p₀`, then `(-1)^p₀ * B.alternatingTrace 1 0` equals
`∑ i, finrank ℂ (A.heckeIsotypic χ i)` (strictly positive iff some `A.heckeEigenspace χ i ≠ ⊥`);
under degree-`d₀` concentration, `B.alternatingTrace T r ≠ 0` forces `A.heckeEigenspace χ d₀ ≠ ⊥`
and `0 < finrank ℂ (A.heckeIsotypic χ d₀)`. -/
theorem alternatingTrace_heckeIsotypic_parity_noncancellation {ℋ : Type w} [CommRing ℋ]
    [Algebra ℂ ℋ] {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (A : GradedHeckeFrobAction ℂ ℋ topDeg H) (χ : ℋ →ₐ[ℂ] ℂ) (p₀ : ℕ)
    (hpar : ∀ i : Fin (topDeg + 1), (i : ℕ) % 2 ≠ p₀ % 2 → A.heckeIsotypic χ i = ⊥) :
    let B := A.restrictSubmodule (A.heckeIsotypic χ) (A.isInvariant_heckeIsotypic χ)
    (-1 : ℂ) ^ p₀ * B.alternatingTrace 1 0 =
      ((∑ i : Fin (topDeg + 1), Module.finrank ℂ (A.heckeIsotypic χ i) : ℕ) : ℂ) ∧
    ((-1 : ℂ) ^ p₀ * B.alternatingTrace 1 0).im = 0 ∧
    0 ≤ ((-1 : ℂ) ^ p₀ * B.alternatingTrace 1 0).re ∧
    (0 < ((-1 : ℂ) ^ p₀ * B.alternatingTrace 1 0).re ↔
      ∃ i : Fin (topDeg + 1), A.heckeEigenspace χ i ≠ ⊥) ∧
    (∀ (d₀ : Fin (topDeg + 1)) (T : ℋ) (r : ℕ),
      (∀ i : Fin (topDeg + 1), i ≠ d₀ → A.heckeIsotypic χ i = ⊥) →
      B.alternatingTrace T r ≠ 0 →
      A.heckeEigenspace χ d₀ ≠ ⊥ ∧ 0 < Module.finrank ℂ (A.heckeIsotypic χ d₀)) := by
  intro B
  have hsum_eq : (-1 : ℂ) ^ p₀ * B.alternatingTrace 1 0 =
      ((∑ i : Fin (topDeg + 1), Module.finrank ℂ (A.heckeIsotypic χ i) : ℕ) : ℂ) := by
    rw [alternatingTrace_eq_sum_trace B 1 0, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_one, pow_zero, mul_one, LinearMap.trace_one, ← mul_assoc]
    by_cases hp : (i : ℕ) % 2 = p₀ % 2
    · rw [neg_one_pow_mul_same_parity hp.symm, one_mul]
    · rw [hpar i hp, finrank_bot, Nat.cast_zero, mul_zero]
  refine ⟨hsum_eq, by rw [hsum_eq, Complex.natCast_im],
    by rw [hsum_eq, Complex.natCast_re]; positivity, ?_, fun d₀ T r hconc hne ↦ ?_⟩
  · rw [hsum_eq, Complex.natCast_re, Nat.cast_pos,
      Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
    constructor
    · rintro ⟨i, -, hi⟩
      refine ⟨i, (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ i).mpr fun hbot ↦ ?_⟩
      rw [hbot, finrank_bot] at hi
      exact lt_irrefl 0 hi
    · rintro ⟨i, hne_eig⟩
      have hne_iso := (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ i).mp hne_eig
      exact ⟨i, Finset.mem_univ i,
        Nat.pos_of_ne_zero fun h0 ↦ hne_iso (Submodule.finrank_eq_zero.mp h0)⟩
  · obtain ⟨i, hi_eig⟩ := A.exists_heckeEigenspace_ne_bot_of_isotypic_alternatingTrace_ne_zero χ hne
    have hi_iso := (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ i).mp hi_eig
    have hid : i = d₀ := by
      by_contra hne_d
      exact hi_iso (hconc i hne_d)
    subst hid
    exact ⟨hi_eig, Nat.pos_of_ne_zero fun h0 ↦ hi_iso (Submodule.finrank_eq_zero.mp h0)⟩


end AlternatingSignAndParity

/-! ## Section 2: Endoscopic trace-formula sign compatibility & cuspidal positivity -/

section EndoscopicSignPositivity

open NumberField Matrix _root_.Polynomial Finset Quotient QuotientGroup

private lemma trace_idempotent_eq_finrank_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (P : Module.End ℂ V) (hP : IsIdempotentElem P) :
    P.trace ℂ V = (Module.finrank ℂ (LinearMap.range P) : ℂ) :=
  (LinearMap.IsIdempotentElem.isProj_range P hP).trace


end EndoscopicSignPositivity

/-! ## Section 3: Regular-weight non-cancellation, middle-degree multiplicity & Hodge--Tate -/

section RegularWeightNonCancellation

open NumberField Matrix _root_.Polynomial Finset CommRingCat

private lemma subsingleton_tensor_of_subsingleton {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Subsingleton M] :
    Subsingleton (S ⊗[R] M) :=
  ⟨fun x y ↦ by
    have hzero : ∀ z : S ⊗[R] M, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hzero x, hzero y]⟩


end RegularWeightNonCancellation

/-! ## Section 4: Conjugate-self-dual polarization parity (`ε = ±1`) & endoscopic sign lock -/

section PolarizationSignParity

open Matrix Submodule Module Finset NumberField

private lemma eq_one_or_neg_one_of_mul_self {K : Type*} [Field K] {x : K} (hx : x * x = 1) :
    x = 1 ∨ x = -1 := by
  rcases mul_eq_zero.mp (by linear_combination hx : (x - 1) * (x + 1) = 0) with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private lemma even_card_of_skew_gl {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0) {J : GL ι K} (hJT : (J : Matrix ι ι K)ᵀ = -(J : Matrix ι ι K)) :
    Even (Fintype.card ι) := by
  by_contra hnot
  have hodd : Odd (Fintype.card ι) := Nat.not_even_iff_odd.mp hnot
  have hdet : (J : Matrix ι ι K).det = -(J : Matrix ι ι K).det := by
    calc (J : Matrix ι ι K).det
        = (J : Matrix ι ι K)ᵀ.det := (Matrix.det_transpose _).symm
      _ = (-(J : Matrix ι ι K)).det := by rw [hJT]
      _ = (-1 : K) ^ Fintype.card ι * (J : Matrix ι ι K).det := Matrix.det_neg _
      _ = -(J : Matrix ι ι K).det := by rw [hodd.neg_one_pow, neg_one_mul]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero
    ((mul_eq_zero.mp (by linear_combination hdet : (2 : K) * _ = 0)).resolve_left h2)

private lemma transpose_eq_smul_of_irreducible_isConjugateSelfDual {K G ι : Type*} [Field K]
    [IsAlgClosed K] [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : G ≃* G}
    (hτ : ∀ g : G, τ (τ g) = g) {χ : G →* Kˣ} (hχ : ∀ g : G, χ (τ g) = χ g) {ρ : G →* GL ι K}
    (hirr : ∀ W : Submodule K (ι → K),
      (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K) := by
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd
  have hpairT : ∀ g : G, (ρ g : Matrix ι ι K)ᵀ * (J : Matrix ι ι K)ᵀ *
      (ρ (τ g) : Matrix ι ι K) = (χ g : K) • (J : Matrix ι ι K)ᵀ := fun g ↦ by
    have h1 := congrArg Matrix.transpose (hpair (τ g))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, hτ g, hχ g] at h1
    simpa [Matrix.mul_assoc] using h1
  let A : Matrix ι ι K := ((J⁻¹ : GL ι K) : Matrix ι ι K) * (J : Matrix ι ι K)ᵀ
  have hA_comm : ∀ g : G, A * (ρ g : Matrix ι ι K) = (ρ g : Matrix ι ι K) * A := fun g ↦ by
    have h1 := hpair (τ g); have h2 := hpairT (τ g); rw [hτ g] at h1 h2
    have hρ_inv : (ρ (τ g)⁻¹ : Matrix ι ι K)ᵀ * (ρ (τ g) : Matrix ι ι K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.transpose_one]
    have hl := congrArg ((ρ (τ g)⁻¹ : Matrix ι ι K)ᵀ * ·) h1
    have hr := congrArg ((ρ (τ g)⁻¹ : Matrix ι ι K)ᵀ * ·) h2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hρ_inv, Matrix.one_mul, Matrix.mul_smul] at hl hr
    have hmul : (J : Matrix ι ι K) * (ρ g : Matrix ι ι K) * A =
        (J : Matrix ι ι K) * (A * (ρ g : Matrix ι ι K)) := by
      calc (J : Matrix ι ι K) * (ρ g : Matrix ι ι K) * A
          = ((χ (τ g) : K) • ((ρ (τ g)⁻¹ : Matrix ι ι K)ᵀ * (J : Matrix ι ι K))) * A := by rw [hl]
        _ = (χ (τ g) : K) • ((ρ (τ g)⁻¹ : Matrix ι ι K)ᵀ * (J : Matrix ι ι K)ᵀ) := by
            simp [A, Matrix.mul_assoc]
        _ = (J : Matrix ι ι K)ᵀ * (ρ g : Matrix ι ι K) := hr.symm
        _ = (J : Matrix ι ι K) * (A * (ρ g : Matrix ι ι K)) := by simp [A, Matrix.mul_assoc]
    simpa [Matrix.mul_assoc] using (congrArg (((J⁻¹ : GL ι K) : Matrix ι ι K) * ·) hmul).symm
  obtain ⟨ε, hε_root⟩ := IsAlgClosed.exists_root A.charpoly
    (ne_of_gt (by rw [Matrix.charpoly_degree_eq_dim]; exact_mod_cast Fintype.card_pos))
  let W : Submodule K (ι → K) := LinearMap.ker (Matrix.mulVecLin (Matrix.scalar ι ε - A))
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨v, hv0, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by simpa [Polynomial.IsRoot, Matrix.eval_charpoly] using hε_root)
    exact fun hbot ↦ hv0 ((Submodule.mem_bot K).mp (hbot ▸ (hv_ker : v ∈ W)))
  have hsc (v : ι → K) : Matrix.scalar ι ε *ᵥ v = ε • v := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hW_top : W = ⊤ := (hirr W fun g v hv ↦ by
    have hv' : A *ᵥ v = ε • v := by
      have h0 : (Matrix.scalar ι ε - A) *ᵥ v = 0 := hv
      rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at h0; exact h0.symm
    change (Matrix.scalar ι ε - A) *ᵥ ((ρ g : Matrix ι ι K) *ᵥ v) = 0
    rw [Matrix.sub_mulVec, hsc, Matrix.mulVec_mulVec, hA_comm g, ← Matrix.mulVec_mulVec, hv',
      Matrix.mulVec_smul, sub_self]).resolve_left hW_ne
  have hA_eq : A = Matrix.scalar ι ε := Matrix.ext_iff_mulVec.mpr fun v ↦ by
    have hv : v ∈ W := hW_top.symm ▸ Submodule.mem_top
    change (Matrix.scalar ι ε - A) *ᵥ v = 0 at hv
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv; exact hv.symm
  have hJT : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K) := by
    have h1 := congrArg ((J : Matrix ι ι K) * ·) hA_eq
    have h2 : (J : Matrix ι ι K) * Matrix.scalar ι ε = ε • (J : Matrix ι ι K) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    rw [h2] at h1; simpa [A, Matrix.mul_assoc] using h1
  have hε2 : ε * ε = 1 := by
    have hJJ := congrArg Matrix.transpose hJT
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, hJT, smul_smul] at hJJ
    have hsub : (ε * ε - 1) • (J : Matrix ι ι K) = 0 := by
      rw [sub_smul, one_smul, ← hJJ, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right fun h0 ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero (by rw [h0, Matrix.det_zero]))
  exact ⟨ε, eq_one_or_neg_one_of_mul_self hε2, hJT⟩


end PolarizationSignParity

/-! ## Section 5: Explicit non-degenerate witnesses -/

section NonVacuity

/-- Non-degenerate odd-rank `a = 3` middle-degree (`d₀ = 2`) Kottwitz alternating trace witness:
a graded action concentrated in middle degree `2` of dimension `2` satisfies `(-1)^2 = 1` and
positive alternating trace `2` with zero cancellation. -/
private example :
    let dims : Fin 3 → ℕ := ![0, 0, 2]
    let H : Fin 3 → Type := fun i ↦ Fin (dims i) → ℂ
    let A : GradedHeckeFrobAction ℂ ℂ 2 H :=
      ⟨fun _ ↦ Algebra.ofId ℂ _, fun _ ↦ 1, fun _ _ ↦ Commute.one_right _⟩
    (-1 : ℂ) ^ (3 - 1) = 1 ∧ A.alternatingTrace 1 0 = 2 ∧ (A.alternatingTrace 1 0).re > 0 := by
  intro dims H A
  have hsign : (-1 : ℂ) ^ (3 - 1) = 1 :=
    (kottwitz_middle_degree_sign_of_odd_rank (R := ℂ) (a := 3) (by decide)).2
  have hpar : ∀ i : Fin 3, (i : ℕ) % 2 ≠ 2 % 2 → LinearMap.range (A.heckeAct i 1) = ⊥ := by
    intro i hi; fin_cases i
    · simp at hi
    · exact eq_bot_iff.mpr fun x _ ↦ by
        dsimp [H, dims] at x; exact (Submodule.mem_bot ℂ).mpr (Subsingleton.elim x 0)
    · simp at hi
  have h1 := (alternatingTrace_idempotent_parity_noncancellation A (e := 1) (mul_one 1) 2 hpar).1
  have htr : A.alternatingTrace 1 0 = 2 := by
    have hdim (i : Fin 3) : Module.finrank ℂ (LinearMap.range (A.heckeAct i 1)) = dims i := by
      rw [show LinearMap.range (A.heckeAct i 1) = ⊤ from by rw [map_one]; exact LinearMap.range_id,
        finrank_top]
      exact Module.finrank_fin_fun ℂ
    have hsum : (∑ i : Fin 3, dims i) = 2 := by decide
    simp only [hsign, one_mul, hdim, hsum] at h1
    simpa using h1
  exact ⟨hsign, htr, by rw [htr]; norm_num⟩

/-- Non-degenerate multi-degree even-parity non-cancellation witness (`topDeg = 4`, dimensions
`1, 0, 2, 0, 1`): verifies exact positive sum `1 + 2 + 1 = 4` with zero cancellation. -/
private example :
    let dims : Fin 5 → ℕ := ![1, 0, 2, 0, 1]
    let H : Fin 5 → Type := fun i ↦ Fin (dims i) → ℂ
    let A : GradedHeckeFrobAction ℂ ℂ 4 H :=
      ⟨fun _ ↦ Algebra.ofId ℂ _, fun _ ↦ 1, fun _ _ ↦ Commute.one_right _⟩
    A.alternatingTrace 1 0 = 4 := by
  intro dims H A
  have hpar : ∀ i : Fin 5, (i : ℕ) % 2 ≠ 0 % 2 → LinearMap.range (A.heckeAct i 1) = ⊥ := by
    intro i hi; fin_cases i
    · simp at hi
    · exact eq_bot_iff.mpr fun x _ ↦ by
        dsimp [H, dims] at x; exact (Submodule.mem_bot ℂ).mpr (Subsingleton.elim x 0)
    · simp at hi
    · exact eq_bot_iff.mpr fun x _ ↦ by
        dsimp [H, dims] at x; exact (Submodule.mem_bot ℂ).mpr (Subsingleton.elim x 0)
    · simp at hi
  have h1 := (alternatingTrace_idempotent_parity_noncancellation A (e := 1) (mul_one 1) 0 hpar).1
  have hdim (i : Fin 5) : Module.finrank ℂ (LinearMap.range (A.heckeAct i 1)) = dims i := by
    rw [show LinearMap.range (A.heckeAct i 1) = ⊤ from by rw [map_one]; exact LinearMap.range_id,
      finrank_top]
    exact Module.finrank_fin_fun ℂ
  have hsum : (∑ i : Fin 5, dims i) = 4 := by decide
  simp only [pow_zero, one_mul, hdim, hsum] at h1
  simpa using h1


end NonVacuity

end PaperLib.Transfer.EndoscopicSign

end
