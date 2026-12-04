module

public import PaperLib.RingTheory.GradedAlgebra.HilbertPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous Prime Hilbert Degree and Bézout's Inequality

Building on `PaperLib.RingTheory.GradedAlgebra.HilbertPolynomial`, this module proves:

1. **Exact Hilbert degree and positivity for homogeneous primes**
   (`hilbertPoly_natDegree_and_deg_of_isPrime`): for every homogeneous prime ideal `𝔭` in
   `S = MvPolynomial (Fin (m + 1)) F` with `X 0 ∉ 𝔭`, letting `d = (Algebra.trdeg F (S ⧸ 𝔭)).toNat`,
   we have `1 ≤ d`, `hilbertPoly 𝔭 ≠ 0`, `(hilbertPoly 𝔭).natDegree + 1 = d`, and
   `1 ≤ hilbertDegQ 𝔭` (with `hilbertDegQ ⊥ = 1`).
2. **Homogeneous minimal primes and exact dimension drop**
   (`isHomogeneous_of_mem_minimalPrimes`,
   `trdeg_quotient_add_one_eq_of_mem_minimalPrimes_sup_span`):
   every minimal prime `𝔮` of `𝔭 ⊔ Ideal.span {f}` (`f ∉ 𝔭` homogeneous) is homogeneous and
   satisfies `(Algebra.trdeg F (S ⧸ 𝔮)).toNat + 1 = (Algebra.trdeg F (S ⧸ 𝔭)).toNat`.
3. **Homogeneous Bézout inequality** (`homogeneous_bezout_inequality`): for any finite set `Q` of
   minimal primes of `𝔭 ⊔ Ideal.span {f}` (`f ∉ 𝔭` homogeneous of degree `Δ ≥ 1`) avoiding `X 0`,
   `∑ 𝔮 ∈ Q, hilbertDegQ 𝔮 ≤ (Δ : ℚ) * hilbertDegQ 𝔭`.

## Main results

- `PaperLib.GradedAlgebra.hilbertPoly_natDegree_and_deg_of_isPrime`
- `PaperLib.GradedAlgebra.hilbertDegQ_bot`
- `PaperLib.GradedAlgebra.isHomogeneous_of_mem_minimalPrimes`
- `PaperLib.GradedAlgebra.trdeg_quotient_add_one_eq_of_mem_minimalPrimes_sup_span`
- `PaperLib.GradedAlgebra.homogeneous_bezout_inequality`

## References

- W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, Section 8.4 (Bézout's Theorem).
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, Chapter 12 and Section 13.1.
- J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*,
  Theoret. Comput. Sci. 24(3) (1983), 239–277, doi:10.1016/0304-3975(83)90002-6.
-/

public section

namespace PaperLib.GradedAlgebra

open Finset MvPolynomial

universe u

/-! ### 1. Exact Hilbert Degree and Projective Degree of Homogeneous Primes -/

section HomogeneousPrimes

variable {F : Type u} [Field F] {m : ℕ}

private theorem hilbertFn_ge_choose_of_isPrime
    {𝔭 : Ideal (MvPolynomial (Fin (m + 1)) F)} [𝔭.IsPrime]
    (h𝔭 : IsHomogeneousIdeal 𝔭)
    (hX0 : (X 0 : MvPolynomial (Fin (m + 1)) F) ∉ 𝔭) :
    let d := (Algebra.trdeg F (MvPolynomial (Fin (m + 1)) F ⧸ 𝔭)).toNat
    1 ≤ d ∧ ∀ t : ℕ, (t + d - 1).choose (d - 1) ≤ hilbertFn 𝔭 t := by
  classical
  let S := MvPolynomial (Fin (m + 1)) F
  let A := S ⧸ 𝔭
  let d := (Algebra.trdeg F A).toNat
  change 1 ≤ d ∧ ∀ t : ℕ, (t + d - 1).choose (d - 1) ≤ hilbertFn 𝔭 t
  have : IsDomain A := Ideal.Quotient.isDomain 𝔭
  have : Algebra.FiniteType F A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F 𝔭) Ideal.Quotient.mk_surjective
  have : FaithfulSMul F A := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact (algebraMap F A).injective
  let gen : Set A := Set.range (fun i : Fin (m + 1) ↦ Ideal.Quotient.mkₐ F 𝔭 (X i))
  have hadjoin_top : Algebra.adjoin F gen = ⊤ := by
    rw [eq_top_iff]
    suffices ∀ p : S, Ideal.Quotient.mkₐ F 𝔭 p ∈ Algebra.adjoin F gen by
      intro y _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact this p
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin F gen) A := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ Algebra.adjoin F gen := hadjoin_top.symm ▸ trivial
    refine ⟨Polynomial.X - Polynomial.C ⟨x, hx⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self x
  obtain ⟨T, hTsub, hTbasis⟩ := exists_isTranscendenceBasis_subset (R := F) (A := A) gen
  have hTfin : T.Finite := (Set.finite_range _).subset hTsub
  let : Fintype T := hTfin.fintype
  have hcardT : Fintype.card T = d := by
    have h1 : (Fintype.card T : Cardinal) = Algebra.trdeg F A := by
      simpa [Cardinal.mk_fintype] using hTbasis.cardinalMk_eq_trdeg
    have h2 : (Fintype.card T : Cardinal).toNat = d := congrArg Cardinal.toNat h1
    simpa using h2
  have hidx_ex : ∀ x : T, ∃ i : Fin (m + 1), Ideal.Quotient.mkₐ F 𝔭 (X i) = x.1 := fun x ↦
    hTsub x.2
  choose idx hidx using hidx_ex
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let B : Finset (Fin (m + 1)) := Finset.univ.image idx
  have hBcard : B.card = d := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hcardT]
  have hd_pos : 1 ≤ d := by
    have hkrull : ringKrullDim A = (d : WithBot ℕ∞) :=
      TauCeti.ringKrullDim_eq_toNat_trdeg (k := F) A
    have hne_top : 𝔭 ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    let 𝔪 : Ideal S := RingHom.ker (MvPolynomial.eval (0 : Fin (m + 1) → F))
    have hlt_max : 𝔭 < 𝔪 := by
      refine lt_of_le_of_ne (homogeneous_le_ker_eval_zero h𝔭 hne_top) fun heq ↦ ?_
      apply hX0
      rw [heq, RingHom.mem_ker, eval_X, Pi.zero_apply]
    have : 𝔪.IsPrime := RingHom.ker_isPrime _
    have h1 : ringKrullDim (S ⧸ 𝔪) + 1 ≤ ringKrullDim A :=
      TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt_max
    have h𝔪_ne : 𝔪 ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    have : Nontrivial (S ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.mpr h𝔪_ne
    have h0le : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ 𝔪) := ringKrullDim_nonneg_of_nontrivial
    have h1le : ((1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      rw [← hkrull]
      calc ((1 : ℕ) : WithBot ℕ∞) = 0 + 1 := by simp
        _ ≤ ringKrullDim (S ⧸ 𝔪) + 1 := by gcongr
        _ ≤ ringKrullDim A := h1
    exact_mod_cast h1le
  refine ⟨hd_pos, fun t ↦ ?_⟩
  have := finite_gradedQuotientPiece 𝔭 t
  let ι := {e : Fin (m + 1) →₀ ℕ // e ∈ B.finsuppAntidiag t}
  let v : ι → gradedQuotientPiece 𝔭 t := fun e ↦
    ⟨Ideal.Quotient.mkₐ F 𝔭 (monomial e.1 (1 : F)),
      mk_mem_gradedQuotientPiece 𝔭
        (isHomogeneous_monomial 1 (by
          rw [Finsupp.degree_apply]
          exact (Finset.mem_finsuppAntidiag'.mp e.2).1))⟩
  have hv_lin : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e₀
    let q : MvPolynomial T F :=
      ∑ e : ι, monomial (Finsupp.equivFunOnFinite.symm fun x : T ↦ e.1 (idx x)) (g e)
    have hq_aeval : MvPolynomial.aeval (Subtype.val : T → A) q = 0 := by
      have hg_val : (∑ e : ι, g e • (v e : A)) = 0 := by
        have := congrArg Subtype.val hg
        simpa using this
      rw [← hg_val]
      simp only [q, map_sum, aeval_monomial]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have he_supp : e.1.support ⊆ B := (Finset.mem_finsuppAntidiag'.mp e.2).2
      have hprod : (Finsupp.equivFunOnFinite.symm fun x : T ↦ e.1 (idx x)).prod
          (fun x k ↦ (x.1 : A) ^ k) =
          Ideal.Quotient.mkₐ F 𝔭 (monomial e.1 (1 : F)) := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, monomial_eq, map_one, one_mul,
          Finsupp.prod, map_prod, map_pow]
        conv_rhs =>
          rw [Finset.prod_subset he_supp fun j _ hj ↦ by
            rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]
          rw [Finset.prod_image (fun x _ y _ hxy ↦ hidx_inj hxy)]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [hidx x]
      rw [hprod, ← Algebra.smul_def]
    have hq_zero : q = 0 := hTbasis.1 (hq_aeval.trans (map_zero _).symm)
    have hcoeff := congrArg (fun p : MvPolynomial T F ↦
      p.coeff (Finsupp.equivFunOnFinite.symm fun x : T ↦ e₀.1 (idx x))) hq_zero
    simp only [q, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hsingle : ∀ e : ι,
        (if (Finsupp.equivFunOnFinite.symm fun x : T ↦ e.1 (idx x)) =
            (Finsupp.equivFunOnFinite.symm fun x : T ↦ e₀.1 (idx x)) then g e else 0) =
          if e = e₀ then g e else 0 := by
      intro e
      by_cases hee : e = e₀
      · subst hee; simp
      · have hne : (Finsupp.equivFunOnFinite.symm fun x : T ↦ e.1 (idx x)) ≠
            (Finsupp.equivFunOnFinite.symm fun x : T ↦ e₀.1 (idx x)) := by
          intro heq
          apply hee
          apply Subtype.ext
          ext j
          by_cases hj : j ∈ B
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
            have := congrArg (fun f : T →₀ ℕ ↦ f x) heq
            simpa using this
          · have h1 : j ∉ e.1.support := fun hm ↦ hj ((Finset.mem_finsuppAntidiag'.mp e.2).2 hm)
            have h2 : j ∉ e₀.1.support := fun hm ↦ hj ((Finset.mem_finsuppAntidiag'.mp e₀.2).2 hm)
            rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
        simp [hee, hne]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hcoeff
  have hcard_le : Fintype.card ι ≤ hilbertFn 𝔭 t := by
    rw [hilbertFn_eq_finrank]
    exact hv_lin.fintype_card_le_finrank
  have hcard_eq : Fintype.card ι = (t + d - 1).choose (d - 1) := by
    rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, hBcard]
    have hsymm : d + t - 1 = t + d - 1 := by omega
    rw [hsymm, ← Nat.choose_symm (by omega : t ≤ t + d - 1)]
    congr 1
    omega
  omega

/-- Exact Hilbert polynomial degree and normalized projective degree lower bound for a homogeneous
prime ideal `𝔭` with `X 0 ∉ 𝔭`. -/
public theorem hilbertPoly_natDegree_and_deg_of_isPrime
    {𝔭 : Ideal (MvPolynomial (Fin (m + 1)) F)} [𝔭.IsPrime]
    (h𝔭 : IsHomogeneousIdeal 𝔭)
    (hX0 : (X 0 : MvPolynomial (Fin (m + 1)) F) ∉ 𝔭) :
    let d := (Algebra.trdeg F (MvPolynomial (Fin (m + 1)) F ⧸ 𝔭)).toNat
    1 ≤ d ∧ hilbertPoly 𝔭 ≠ 0 ∧ (hilbertPoly 𝔭).natDegree + 1 = d ∧ 1 ≤ hilbertDegQ 𝔭 := by
  let S := MvPolynomial (Fin (m + 1)) F
  let A := S ⧸ 𝔭
  let d := (Algebra.trdeg F A).toNat
  change 1 ≤ d ∧ hilbertPoly 𝔭 ≠ 0 ∧ (hilbertPoly 𝔭).natDegree + 1 = d ∧ 1 ≤ hilbertDegQ 𝔭
  have : IsDomain A := Ideal.Quotient.isDomain 𝔭
  have : Algebra.FiniteType F A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F 𝔭) Ideal.Quotient.mk_surjective
  obtain ⟨hd_pos, hchoose⟩ := hilbertFn_ge_choose_of_isPrime h𝔭 hX0
  obtain ⟨t₀, ht₀⟩ := hasHilbertPoly_iff.mp (hasHilbertPoly_hilbertPoly h𝔭)
  let r := d - 1
  let Q_lo : Polynomial ℚ := Polynomial.C ((r.factorial : ℚ)⁻¹) * Polynomial.X ^ r
  have hfac_inv : ((r.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hQ_lo_ne : Q_lo ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hfac_inv) (pow_ne_zero r Polynomial.X_ne_zero)
  have hQ_lo_deg : Q_lo.natDegree = r := by
    rw [Polynomial.natDegree_C_mul hfac_inv, Polynomial.natDegree_X_pow]
  have hQ_lo_lc : Q_lo.leadingCoeff = (r.factorial : ℚ)⁻¹ := by
    rw [Polynomial.leadingCoeff, hQ_lo_deg, Polynomial.coeff_C_mul_X_pow]
    simp
  have hQ_lo_pos : 0 < Q_lo.leadingCoeff := by
    rw [hQ_lo_lc]; positivity
  have hle_ev : ∀ t ≥ t₀, Q_lo.eval (t : ℚ) ≤ (hilbertPoly 𝔭).eval (t : ℚ) := by
    intro t ht
    rw [← ht₀ t ht]
    simp only [Q_lo, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hfac_pos : (0 : ℚ) < (r.factorial : ℚ) := by positivity
    rw [inv_mul_le_iff₀ hfac_pos]
    have hnat : t ^ r ≤ r.factorial * (t + r).choose r := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      have hprod : ∀ k : ℕ, t ^ k ≤ (t + k).descFactorial k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show t + (k + 1) = (t + k) + 1 by omega, Nat.succ_descFactorial_succ, pow_succ,
            mul_comm (t ^ k)]
          exact Nat.mul_le_mul (by omega) ih
      exact hprod r
    have hch : (t + r).choose r ≤ hilbertFn 𝔭 t := by
      have hd_pos' : 1 ≤ d := hd_pos
      have h : (t + d - 1).choose (d - 1) ≤ hilbertFn 𝔭 t := hchoose t
      have heq : t + d - 1 = t + r := by omega
      rwa [heq] at h
    have hnat' : t ^ r ≤ r.factorial * hilbertFn 𝔭 t :=
      hnat.trans (Nat.mul_le_mul_left r.factorial hch)
    exact_mod_cast hnat'
  obtain ⟨hP_ne, hdeg_ge, hlc_ge⟩ :=
    poly_leading_le_of_eventually_le ⟨t₀, hle_ev⟩ hQ_lo_ne hQ_lo_pos
  have hdim_up := hilbertPoly_natDegree_add_one_le_ringKrullDim h𝔭 hP_ne
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg (k := F) A] at hdim_up
  have hdeg_le : (hilbertPoly 𝔭).natDegree + 1 ≤ d := by exact_mod_cast hdim_up
  have hdeg_eq : (hilbertPoly 𝔭).natDegree + 1 = d := by
    rw [hQ_lo_deg] at hdeg_ge
    omega
  have hdegQ : 1 ≤ hilbertDegQ 𝔭 := by
    have hdeq : Q_lo.natDegree = (hilbertPoly 𝔭).natDegree := by
      rw [hQ_lo_deg]; omega
    have hlc := hlc_ge hdeq
    rw [hQ_lo_lc] at hlc
    rw [hilbertDegQ_eq_factorial_mul_leadingCoeff]
    rw [show (hilbertPoly 𝔭).natDegree = r by omega]
    have hfac_pos : (0 : ℚ) < (r.factorial : ℚ) := by positivity
    calc (1 : ℚ) = (r.factorial : ℚ) * (r.factorial : ℚ)⁻¹ := by field_simp
      _ ≤ (r.factorial : ℚ) * (hilbertPoly 𝔭).leadingCoeff :=
        mul_le_mul_of_nonneg_left hlc (le_of_lt hfac_pos)
  exact ⟨hd_pos, hP_ne, hdeg_eq, hdegQ⟩

/-- The zero ideal `⊥` in `MvPolynomial (Fin (m + 1)) F` has normalized projective degree `1`. -/
public theorem hilbertDegQ_bot :
    hilbertDegQ (⊥ : Ideal (MvPolynomial (Fin (m + 1)) F)) = 1 := by
  let S := MvPolynomial (Fin (m + 1)) F
  have hfn : ∀ t : ℕ, hilbertFn (⊥ : Ideal S) t = (t + m).choose m := by
    intro t
    have hinj : Function.Injective (Ideal.Quotient.mkₐ F (⊥ : Ideal S)).toLinearMap := by
      intro a b hab
      have h0 : Ideal.Quotient.mk (⊥ : Ideal S) (a - b) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hab
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h0
      exact sub_eq_zero.mp h0
    have hfr : hilbertFn (⊥ : Ideal S) t =
        Module.finrank F (homogeneousSubmodule (Fin (m + 1)) F t) := by
      rw [hilbertFn_eq_finrank, gradedQuotientPiece_eq_map]
      exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm
    rw [hfr, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq]
    have h1 : m + 1 + t - 1 = t + m := by omega
    rw [h1, ← Nat.choose_symm (by omega : t ≤ t + m)]
    congr 1; omega
  let P_bot : Polynomial ℚ :=
    Polynomial.C ((m.factorial : ℚ)⁻¹) *
      ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ))
  have hP_has : HasHilbertPoly (⊥ : Ideal S) P_bot := by
    rw [hasHilbertPoly_iff]
    refine ⟨0, fun t _ ↦ ?_⟩
    rw [hfn t]
    simp only [P_bot, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X]
    have hfac_ne : (m.factorial : ℚ) ≠ 0 := by positivity
    rw [eq_inv_mul_iff_mul_eq₀ hfac_ne]
    have hprod_nat : m.factorial * (t + m).choose m = ∏ j ∈ Finset.range m, (t + (j + 1)) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      clear hfn P_bot hfac_ne
      induction m with
      | zero => simp
      | succ k ih =>
        rw [show t + (k + 1) = (t + k) + 1 by omega, Nat.succ_descFactorial_succ,
          Finset.prod_range_succ, ih]
        ring
    exact_mod_cast hprod_nat
  have hP_eq : hilbertPoly (⊥ : Ideal S) = P_bot :=
    hilbertPoly_eq_of_hasHilbertPoly isHomogeneousIdeal_bot hP_has
  have hmon : (∏ j ∈ Finset.range m,
      (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _
  have hdeg_prod : (∏ j ∈ Finset.range m,
      (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hfac_ne : ((m.factorial : ℚ)⁻¹) ≠ 0 := by positivity
  have hdeg : P_bot.natDegree = m := by
    rw [Polynomial.natDegree_C_mul hfac_ne, hdeg_prod]
  have hlc : P_bot.leadingCoeff = (m.factorial : ℚ)⁻¹ := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
  rw [hilbertDegQ_eq_factorial_mul_leadingCoeff, hP_eq, hdeg, hlc]
  field_simp

end HomogeneousPrimes

/-! ### 2. Homogeneous Minimal Primes and Bézout's Inequality -/

section BezoutInequality

variable {F : Type u} [Field F] {m : ℕ}

/-- Homogeneous core of an ideal `𝔮`: all elements whose homogeneous components all lie in `𝔮`. -/
private def homCoreIdeal (𝔮 : Ideal (MvPolynomial (Fin (m + 1)) F)) :
    Ideal (MvPolynomial (Fin (m + 1)) F) where
  carrier := {p | ∀ d : ℕ, homogeneousComponent d p ∈ 𝔮}
  add_mem' ha hb d := by rw [map_add]; exact 𝔮.add_mem (ha d) (hb d)
  zero_mem' d := by rw [map_zero]; exact 𝔮.zero_mem
  smul_mem' c x hx d := by
    change homogeneousComponent d (c * x) ∈ 𝔮
    rw [← MvPolynomial.sum_homogeneousComponent_of_totalDegree_le (le_refl c.totalDegree),
      Finset.sum_mul, map_sum]
    refine Ideal.sum_mem 𝔮 fun k _ ↦ ?_
    rw [mul_comm, (homogeneousComponent_isHomogeneous k c).homogeneousComponent_mul_right x d]
    split_ifs
    · exact 𝔮.mul_mem_right _ (hx _)
    · exact 𝔮.zero_mem

private lemma homCoreIdeal_le (𝔮 : Ideal (MvPolynomial (Fin (m + 1)) F)) :
    homCoreIdeal 𝔮 ≤ 𝔮 := by
  intro p hp
  rw [← MvPolynomial.sum_homogeneousComponent_of_totalDegree_le (le_refl p.totalDegree)]
  exact Ideal.sum_mem 𝔮 fun k _ ↦ hp k

private lemma homCoreIdeal_isHomogeneous (𝔮 : Ideal (MvPolynomial (Fin (m + 1)) F)) :
    IsHomogeneousIdeal (homCoreIdeal 𝔮) := by
  rw [isHomogeneousIdeal_iff]
  intro p hp d k
  have heq : homogeneousComponent k (homogeneousComponent d p) =
      if k = d then homogeneousComponent d p else 0 := by
    ext s
    by_cases hk : k = d
    · subst hk
      simp only [↓reduceIte, coeff_homogeneousComponent]
      split_ifs <;> rfl
    · simp only [hk, ↓reduceIte, coeff_homogeneousComponent]
      change (if s.degree = k then if s.degree = d then p.coeff s else 0 else 0) = 0
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hk
      · rfl
      · rfl
  rw [heq]
  split_ifs
  · exact hp d
  · exact 𝔮.zero_mem

private lemma homCoreIdeal_isPrime (𝔮 : Ideal (MvPolynomial (Fin (m + 1)) F)) [𝔮.IsPrime] :
    (homCoreIdeal 𝔮).IsPrime := by
  classical
  refine ⟨fun htop ↦ Ideal.IsPrime.ne_top inferInstance (top_le_iff.mp (htop ▸ homCoreIdeal_le 𝔮)),
    fun {a b} hab ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  have hcomp_zero_of_gt : ∀ (p : MvPolynomial (Fin (m + 1)) F) (k : ℕ),
      p.totalDegree < k → homogeneousComponent k p = 0 := by
    intro p k hk
    ext s
    rw [coeff_homogeneousComponent]
    change (if s.degree = k then p.coeff s else 0) = 0
    split_ifs with hsk
    · by_contra hne
      have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)
      have hdeg : s.sum (fun _ e ↦ e) = k := by
        rw [Finsupp.sum, ← Finsupp.degree_apply]; exact hsk
      omega
    · rfl
  have hA_nonempty : ((Finset.range (a.totalDegree + 1)).filter
      fun k ↦ homogeneousComponent k a ∉ 𝔮).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply ha
    intro d
    by_cases hd : d ≤ a.totalDegree
    · by_contra hmem
      have : d ∈ (Finset.range (a.totalDegree + 1)).filter fun k ↦ homogeneousComponent k a ∉ 𝔮 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
      rw [hemp] at this; exact Finset.notMem_empty d this
    · rw [hcomp_zero_of_gt a d (by omega)]; exact 𝔮.zero_mem
  have hB_nonempty : ((Finset.range (b.totalDegree + 1)).filter
      fun k ↦ homogeneousComponent k b ∉ 𝔮).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hb
    intro d
    by_cases hd : d ≤ b.totalDegree
    · by_contra hmem
      have : d ∈ (Finset.range (b.totalDegree + 1)).filter fun k ↦ homogeneousComponent k b ∉ 𝔮 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
      rw [hemp] at this; exact Finset.notMem_empty d this
    · rw [hcomp_zero_of_gt b d (by omega)]; exact 𝔮.zero_mem
  set r := ((Finset.range (a.totalDegree + 1)).filter
    fun k ↦ homogeneousComponent k a ∉ 𝔮).max' hA_nonempty
  set s := ((Finset.range (b.totalDegree + 1)).filter
    fun k ↦ homogeneousComponent k b ∉ 𝔮).max' hB_nonempty
  have hr_mem : r ∈ Finset.range (a.totalDegree + 1) ∧ homogeneousComponent r a ∉ 𝔮 :=
    Finset.mem_filter.mp (Finset.max'_mem _ hA_nonempty)
  have hs_mem : s ∈ Finset.range (b.totalDegree + 1) ∧ homogeneousComponent s b ∉ 𝔮 :=
    Finset.mem_filter.mp (Finset.max'_mem _ hB_nonempty)
  have hr_gt : ∀ k > r, homogeneousComponent k a ∈ 𝔮 := by
    intro k hk
    by_cases hle : k ≤ a.totalDegree
    · by_contra hnotm
      have hk_in : k ∈ (Finset.range (a.totalDegree + 1)).filter
          fun j ↦ homogeneousComponent j a ∉ 𝔮 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnotm⟩
      have := Finset.le_max' _ k hk_in
      omega
    · rw [hcomp_zero_of_gt a k (by omega)]; exact 𝔮.zero_mem
  have hs_gt : ∀ k > s, homogeneousComponent k b ∈ 𝔮 := by
    intro k hk
    by_cases hle : k ≤ b.totalDegree
    · by_contra hnotm
      have hk_in : k ∈ (Finset.range (b.totalDegree + 1)).filter
          fun j ↦ homogeneousComponent j b ∉ 𝔮 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnotm⟩
      have := Finset.le_max' _ k hk_in
      omega
    · rw [hcomp_zero_of_gt b k (by omega)]; exact 𝔮.zero_mem
  have hab_rs : homogeneousComponent (r + s) (a * b) ∈ 𝔮 := hab (r + s)
  have hexpand : homogeneousComponent (r + s) (a * b) =
      ∑ k ∈ Finset.range (a.totalDegree + 1),
        if k ≤ r + s then homogeneousComponent (r + s - k) b * homogeneousComponent k a else 0 := by
    conv_lhs =>
      rw [← MvPolynomial.sum_homogeneousComponent_of_totalDegree_le (le_refl a.totalDegree)]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, (homogeneousComponent_isHomogeneous k a).homogeneousComponent_mul_right b (r + s)]
  rw [hexpand] at hab_rs
  have hrest : ∑ k ∈ (Finset.range (a.totalDegree + 1)).erase r,
      (if k ≤ r + s then homogeneousComponent (r + s - k) b * homogeneousComponent k a
        else 0) ∈ 𝔮 := by
    refine Ideal.sum_mem 𝔮 fun k hk ↦ ?_
    have hkne : k ≠ r := (Finset.mem_erase.mp hk).1
    split_ifs with hkle
    · by_cases hgt : r < k
      · exact 𝔮.mul_mem_left _ (hr_gt k hgt)
      · exact 𝔮.mul_mem_right _ (hs_gt (r + s - k) (by omega))
    · exact 𝔮.zero_mem
  have hsplit := Finset.add_sum_erase (Finset.range (a.totalDegree + 1))
    (fun k ↦ if k ≤ r + s then homogeneousComponent (r + s - k) b * homogeneousComponent k a else 0)
    hr_mem.1
  rw [← hsplit] at hab_rs
  have hterm_mem : (if r ≤ r + s then
      homogeneousComponent (r + s - r) b * homogeneousComponent r a else 0) ∈ 𝔮 := by
    have hsub := 𝔮.sub_mem hab_rs hrest
    simpa using hsub
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left] at hterm_mem
  rcases Ideal.IsPrime.mem_or_mem inferInstance hterm_mem with hbs | har
  · exact hs_mem.2 hbs
  · exact hr_mem.2 har

/-- Every minimal prime of a homogeneous ideal is homogeneous. -/
public theorem isHomogeneous_of_mem_minimalPrimes
    {I 𝔮 : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I)
    (h𝔮 : 𝔮 ∈ I.minimalPrimes) : IsHomogeneousIdeal 𝔮 := by
  have : 𝔮.IsPrime := h𝔮.1.1
  have hcore_prime : (homCoreIdeal 𝔮).IsPrime := homCoreIdeal_isPrime 𝔮
  have hI_le_core : I ≤ homCoreIdeal 𝔮 := fun p hp d ↦ h𝔮.1.2 (hI.homogeneousComponent_mem hp d)
  have hcore_le : homCoreIdeal 𝔮 ≤ 𝔮 := homCoreIdeal_le 𝔮
  have h𝔮_le_core : 𝔮 ≤ homCoreIdeal 𝔮 := h𝔮.2 ⟨hcore_prime, hI_le_core⟩ hcore_le
  have heq : 𝔮 = homCoreIdeal 𝔮 := le_antisymm h𝔮_le_core hcore_le
  rw [heq]
  exact homCoreIdeal_isHomogeneous 𝔮

/-- Exact dimension drop by `1` for every minimal prime of `𝔭 ⊔ Ideal.span {f}` when `𝔭` is prime
and `f ∉ 𝔭`. -/
public theorem trdeg_quotient_add_one_eq_of_mem_minimalPrimes_sup_span
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin (m + 1)) F)} [𝔭.IsPrime]
    {f : MvPolynomial (Fin (m + 1)) F} (hf : f ∉ 𝔭)
    (h𝔮 : 𝔮 ∈ (𝔭 ⊔ Ideal.span {f}).minimalPrimes) :
    (Algebra.trdeg F (MvPolynomial (Fin (m + 1)) F ⧸ 𝔮)).toNat + 1 =
      (Algebra.trdeg F (MvPolynomial (Fin (m + 1)) F ⧸ 𝔭)).toNat := by
  let S := MvPolynomial (Fin (m + 1)) F
  let A := S ⧸ 𝔭
  have : IsDomain A := Ideal.Quotient.isDomain 𝔭
  have : Algebra.FiniteType F A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F 𝔭) Ideal.Quotient.mk_surjective
  have : 𝔮.IsPrime := h𝔮.1.1
  have : IsDomain (S ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
  have : Algebra.FiniteType F (S ⧸ 𝔮) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F 𝔮) Ideal.Quotient.mk_surjective
  let 𝔮' : Ideal A := 𝔮.map (Ideal.Quotient.mk 𝔭)
  have h𝔭_le_𝔮 : 𝔭 ≤ 𝔮 := le_trans le_sup_left h𝔮.1.2
  have : 𝔮'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rw [Ideal.mk_ker]; exact h𝔭_le_𝔮)
  have hht_le : 𝔮'.height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes h𝔮
  have h𝔮'_ne_bot : 𝔮' ≠ ⊥ := by
    intro hbot
    have hf𝔮 : f ∈ 𝔮 := h𝔮.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hmk : Ideal.Quotient.mk 𝔭 f ∈ 𝔮' := Ideal.mem_map_of_mem _ hf𝔮
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmk
    exact hf hmk
  have hht_pos : 1 ≤ 𝔮'.height := by
    by_contra hlt
    have h0 : 𝔮'.height = 0 := by
      cases h : 𝔮'.height with
      | top => rw [h] at hlt; exact absurd le_top hlt
      | coe k =>
        cases k with
        | zero => rfl
        | succ k =>
          rw [h] at hlt
          exact absurd (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) hlt
    have hmin : 𝔮' ∈ minimalPrimes A := Ideal.height_eq_zero_iff.mp h0
    have hbot_min : 𝔮' = ⊥ := by
      have hsub := Ideal.minimalPrimes_eq_subsingleton_self (I := (⊥ : Ideal A))
      exact Set.mem_singleton_iff.mp (hsub ▸ hmin)
    exact h𝔮'_ne_bot hbot_min
  have hht_eq : 𝔮'.height = 1 := le_antisymm hht_le hht_pos
  have hadd := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := F) 𝔮'
  have hequiv : A ⧸ 𝔮' ≃+* S ⧸ 𝔮 :=
    DoubleQuot.quotQuotEquivQuotOfLE h𝔭_le_𝔮
  rw [hht_eq, ringKrullDim_eq_of_ringEquiv hequiv,
    TauCeti.ringKrullDim_eq_toNat_trdeg (k := F) A,
    TauCeti.ringKrullDim_eq_toNat_trdeg (k := F) (S ⧸ 𝔮)] at hadd
  have hadd' : ((1 + (Algebra.trdeg F (S ⧸ 𝔮)).toNat : ℕ) : WithBot ℕ∞) =
      ((Algebra.trdeg F A).toNat : WithBot ℕ∞) := by
    simpa [Nat.cast_add, Nat.cast_one] using hadd
  have hnat : 1 + (Algebra.trdeg F (MvPolynomial (Fin (m + 1)) F ⧸ 𝔮)).toNat =
      (Algebra.trdeg F (MvPolynomial (Fin (m + 1)) F ⧸ 𝔭)).toNat := by
    exact_mod_cast hadd'
  omega

/-- **Homogeneous Bézout Inequality**: cutting a homogeneous prime ideal `𝔭` (`X 0 ∉ 𝔭`) by a
homogeneous polynomial `f ∉ 𝔭` of degree `Δ ≥ 1` produces finitely many homogeneous minimal primes
`𝔮` of `𝔭 ⊔ Ideal.span {f}` with `X 0 ∉ 𝔮`, and the sum of their normalized projective degrees is
at most `Δ * hilbertDegQ 𝔭`. -/
public theorem homogeneous_bezout_inequality
    {𝔭 : Ideal (MvPolynomial (Fin (m + 1)) F)} [𝔭.IsPrime]
    (h𝔭 : IsHomogeneousIdeal 𝔭)
    (hX0 : (X 0 : MvPolynomial (Fin (m + 1)) F) ∉ 𝔭)
    {f : MvPolynomial (Fin (m + 1)) F} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hf : f.IsHomogeneous Δ) (hf𝔭 : f ∉ 𝔭)
    (Q : Finset (Ideal (MvPolynomial (Fin (m + 1)) F)))
    (hQ : ∀ 𝔮 ∈ Q, 𝔮 ∈ (𝔭 ⊔ Ideal.span {f}).minimalPrimes ∧
      (X 0 : MvPolynomial (Fin (m + 1)) F) ∉ 𝔮) :
    ∑ 𝔮 ∈ Q, hilbertDegQ 𝔮 ≤ (Δ : ℚ) * hilbertDegQ 𝔭 := by
  classical
  let S := MvPolynomial (Fin (m + 1)) F
  let J : Ideal S := 𝔭 ⊔ Ideal.span {f}
  obtain ⟨hd_pos, hP𝔭_ne, hP𝔭_deg, hdeg𝔭_pos⟩ :=
    hilbertPoly_natDegree_and_deg_of_isPrime h𝔭 hX0
  set d := (Algebra.trdeg F (S ⧸ 𝔭)).toNat
  by_cases hQ_empty : Q = ∅
  · subst hQ_empty
    simp only [Finset.sum_empty]
    have hΔpos : (0 : ℚ) ≤ (Δ : ℚ) := by positivity
    linarith [mul_nonneg hΔpos (le_trans zero_le_one hdeg𝔭_pos)]
  obtain ⟨𝔮₀, h𝔮₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQ_empty
  have h𝔮₀_hom : IsHomogeneousIdeal 𝔮₀ :=
    isHomogeneous_of_mem_minimalPrimes (isHomogeneousIdeal_sup_span_singleton h𝔭 hf) (hQ 𝔮₀ h𝔮₀).1
  have : 𝔮₀.IsPrime := (hQ 𝔮₀ h𝔮₀).1.1.1
  have h𝔮₀_dim_pos : 1 ≤ (Algebra.trdeg F (S ⧸ 𝔮₀)).toNat :=
    (hilbertPoly_natDegree_and_deg_of_isPrime h𝔮₀_hom (hQ 𝔮₀ h𝔮₀).2).1
  have h𝔮₀_drop : (Algebra.trdeg F (S ⧸ 𝔮₀)).toNat + 1 = d :=
    trdeg_quotient_add_one_eq_of_mem_minimalPrimes_sup_span hf𝔭 (hQ 𝔮₀ h𝔮₀).1
  have hd_ge2 : 2 ≤ d := by omega
  set r := d - 1
  have hr_pos : 1 ≤ r := by omega
  have hP𝔭_natDeg : (hilbertPoly 𝔭).natDegree = r := by
    have hP𝔭_deg' : (hilbertPoly 𝔭).natDegree + 1 = d := hP𝔭_deg
    omega
  have hsep_ex : ∀ 𝔮 ∈ Q, ∃ (D : ℕ) (g : S),
      g.IsHomogeneous D ∧ g ∉ 𝔮 ∧ ∀ 𝔮' ∈ Q, 𝔮' ≠ 𝔮 → g ∈ 𝔮' := by
    intro 𝔮 h𝔮
    have : 𝔮.IsPrime := (hQ 𝔮 h𝔮).1.1.1
    have hpair : ∀ 𝔮' ∈ Q.erase 𝔮, ∃ (D' : ℕ) (a : S), a.IsHomogeneous D' ∧ a ∈ 𝔮' ∧ a ∉ 𝔮 := by
      intro 𝔮' h𝔮'
      have hne : 𝔮' ≠ 𝔮 := (Finset.mem_erase.mp h𝔮').1
      have hmem' : 𝔮' ∈ Q := (Finset.mem_erase.mp h𝔮').2
      have hnotle : ¬ 𝔮' ≤ 𝔮 := by
        intro hle
        exact hne (le_antisymm hle ((hQ 𝔮 h𝔮).1.2 (hQ 𝔮' hmem').1.1 hle))
      obtain ⟨x, hx', hx⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
      have h𝔮'_hom := isHomogeneous_of_mem_minimalPrimes
        (isHomogeneousIdeal_sup_span_singleton h𝔭 hf) (hQ 𝔮' hmem').1
      have hcomp_ex : ∃ D', homogeneousComponent D' x ∉ 𝔮 := by
        by_contra hall
        push Not at hall
        apply hx
        rw [← MvPolynomial.sum_homogeneousComponent_of_totalDegree_le (le_refl x.totalDegree)]
        exact Ideal.sum_mem 𝔮 fun k _ ↦ hall k
      obtain ⟨D', hD'⟩ := hcomp_ex
      exact ⟨D', homogeneousComponent D' x, homogeneousComponent_isHomogeneous D' x,
        h𝔮'_hom.homogeneousComponent_mem hx' D', hD'⟩
    choose Dfn afn hDfn_hom hDfn_mem hDfn_notmem using hpair
    refine ⟨∑ 𝔮' ∈ (Q.erase 𝔮).attach, Dfn 𝔮'.1 𝔮'.2,
      ∏ 𝔮' ∈ (Q.erase 𝔮).attach, afn 𝔮'.1 𝔮'.2, ?_, ?_, ?_⟩
    · exact MvPolynomial.IsHomogeneous.prod _ _ _ fun x _ ↦ hDfn_hom x.1 x.2
    · intro hmem
      have hex : ∀ s : Finset {x // x ∈ Q.erase 𝔮},
          (∏ x ∈ s, afn x.1 x.2) ∈ 𝔮 → ∃ x ∈ s, afn x.1 x.2 ∈ 𝔮 := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro h1
          simp only [Finset.prod_empty] at h1
          exact absurd ((Ideal.eq_top_iff_one 𝔮).mpr h1) (Ideal.IsPrime.ne_top inferInstance)
        | @insert x s hx ih =>
          intro hprod
          rw [Finset.prod_insert hx] at hprod
          rcases Ideal.IsPrime.mem_or_mem inferInstance hprod with h1 | h2
          · exact ⟨x, Finset.mem_insert_self _ _, h1⟩
          · obtain ⟨y, hy, hy𝔮⟩ := ih h2
            exact ⟨y, Finset.mem_insert_of_mem hy, hy𝔮⟩
      rcases hex _ hmem with ⟨x, _, hx⟩
      exact hDfn_notmem x.1 x.2 hx
    · intro 𝔮' h𝔮' hne
      have hmem : 𝔮' ∈ Q.erase 𝔮 := Finset.mem_erase.mpr ⟨hne, h𝔮'⟩
      have hdvd : afn 𝔮' hmem ∣ ∏ x ∈ (Q.erase 𝔮).attach, afn x.1 x.2 :=
        Finset.dvd_prod_of_mem (fun x : {x // x ∈ Q.erase 𝔮} ↦ afn x.1 x.2)
          (Finset.mem_attach _ ⟨𝔮', hmem⟩)
      rcases hdvd with ⟨q, hq⟩
      rw [hq]
      exact 𝔮'.mul_mem_right q (hDfn_mem 𝔮' hmem)
  choose Dg g hg_hom hg_notmem hg_mem using hsep_ex
  let Dmax : ℕ := Q.attach.sup fun x ↦ Dg x.1 x.2
  have hsum_le_J : ∀ t : ℕ, Dmax ≤ t →
      ∑ x ∈ Q.attach, hilbertFn x.1 (t - Dg x.1 x.2) ≤ hilbertFn J t := by
    intro t ht
    have := finite_gradedQuotientPiece J t
    have : ∀ x : {x // x ∈ Q}, Module.Finite F (gradedQuotientPiece x.1 t) :=
      fun x ↦ finite_gradedQuotientPiece x.1 t
    have : ∀ x : {x // x ∈ Q}, Module.Finite F (gradedQuotientPiece x.1 (t - Dg x.1 x.2)) :=
      fun x ↦ finite_gradedQuotientPiece x.1 (t - Dg x.1 x.2)
    let target := ∀ x : {x // x ∈ Q}, gradedQuotientPiece x.1 t
    let projPi : gradedQuotientPiece J t →ₗ[F] target :=
      LinearMap.pi fun x ↦
        (Ideal.Quotient.factorₐ F (hQ x.1 x.2).1.1.2).toLinearMap.restrict (by
          intro y hy
          obtain ⟨p, hp, rfl⟩ := mem_gradedQuotientPiece_iff.mp hy
          exact mk_mem_gradedQuotientPiece x.1 hp)
    let mulCoord (x : {x // x ∈ Q}) :
        gradedQuotientPiece x.1 (t - Dg x.1 x.2) →ₗ[F] gradedQuotientPiece x.1 t :=
      ((Submodule.liftQ x.1 ((Submodule.mkQ x.1).comp (LinearMap.mulRight S (g x.1 x.2)))
        (fun q hq ↦ by
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk x.1 (q * g x.1 x.2) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (x.1.mul_mem_right _ hq))).restrictScalars
        F).restrict
        (fun y hy ↦ by
          have hDx : Dg x.1 x.2 ≤ t :=
            le_trans (Finset.le_sup (f := fun z : {z // z ∈ Q} ↦ Dg z.1 z.2)
              (Finset.mem_attach _ x)) ht
          obtain ⟨q, hq, rfl⟩ := mem_gradedQuotientPiece_iff.mp hy
          have hqg := hq.mul (hg_hom x.1 x.2)
          rw [Nat.sub_add_cancel hDx] at hqg
          exact mk_mem_gradedQuotientPiece x.1 hqg)
    have hmulCoord_inj : ∀ x : {x // x ∈ Q}, Function.Injective (mulCoord x) := by
      intro x a b hab
      have : x.1.IsPrime := (hQ x.1 x.2).1.1.1
      have hdiff : mulCoord x (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hval : ((a - b : gradedQuotientPiece x.1 (t - Dg x.1 x.2)) : S ⧸ x.1) = 0 := by
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (a - b : S ⧸ x.1)
        rw [Submodule.coe_sub, ← hq]
        have h0 : Ideal.Quotient.mk x.1 (q * g x.1 x.2) = 0 := by
          have h1 : (mulCoord x (a - b)).1 = 0 := congrArg Subtype.val hdiff
          have h2 : (mulCoord x (a - b)).1 = Ideal.Quotient.mk x.1 (q * g x.1 x.2) := by
            simp only [mulCoord, LinearMap.restrict_apply, LinearMap.coe_restrictScalars,
              Submodule.coe_sub, ← hq]
            rfl
          rw [← h2, h1]
        rw [Ideal.Quotient.eq_zero_iff_mem] at h0 ⊢
        exact (Ideal.IsPrime.mem_or_mem inferInstance h0).resolve_right (hg_notmem x.1 x.2)
      exact sub_eq_zero.mp (Subtype.ext hval)
    let ι : (∀ x : {x // x ∈ Q}, gradedQuotientPiece x.1 (t - Dg x.1 x.2)) →ₗ[F] target :=
      LinearMap.pi fun x ↦ (mulCoord x).comp (LinearMap.proj x)
    have hι_inj : Function.Injective ι := by
      intro a b hab
      ext x
      have hx : mulCoord x (a x) = mulCoord x (b x) := congrFun hab x
      exact congrArg Subtype.val (hmulCoord_inj x hx)
    have hrange_le : LinearMap.range ι ≤ LinearMap.range projPi := by
      rintro y ⟨a, rfl⟩
      have hrep : ∀ x : {x // x ∈ Q},
          ∃ q : S, q.IsHomogeneous (t - Dg x.1 x.2) ∧
            Ideal.Quotient.mk x.1 q = (a x).1 := by
        intro x
        obtain ⟨q, hq, hqe⟩ := mem_gradedQuotientPiece_iff.mp (a x).2
        exact ⟨q, hq, hqe⟩
      choose qfn hqfn_hom hqfn_eq using hrep
      let p : S := ∑ x ∈ Q.attach, qfn x * g x.1 x.2
      have hp_hom : p.IsHomogeneous t := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ ↦ ?_
        have hDx : Dg x.1 x.2 ≤ t :=
          le_trans (Finset.le_sup (f := fun z : {z // z ∈ Q} ↦ Dg z.1 z.2)
            (Finset.mem_attach _ x)) ht
        have hmul := (hqfn_hom x).mul (hg_hom x.1 x.2)
        rwa [Nat.sub_add_cancel hDx] at hmul
      refine ⟨⟨Ideal.Quotient.mkₐ F J p, mk_mem_gradedQuotientPiece J hp_hom⟩, ?_⟩
      ext x
      change Ideal.Quotient.mk x.1 p = (mulCoord x (a x)).1
      simp only [p, map_sum]
      rw [Finset.sum_eq_single x]
      · have hax : (a x).1 = Ideal.Quotient.mk x.1 (qfn x) := (hqfn_eq x).symm
        change Ideal.Quotient.mk x.1 (qfn x * g x.1 x.2) = _
        have hmul_val : (mulCoord x (a x)).1 = Ideal.Quotient.mk x.1 (qfn x * g x.1 x.2) := by
          simp only [mulCoord, LinearMap.restrict_apply, LinearMap.coe_restrictScalars, hax]
          rfl
        exact hmul_val.symm
      · intro z _ hzx
        have hne : x.1 ≠ z.1 := fun h ↦ hzx (Subtype.ext h.symm)
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact x.1.mul_mem_left _ (hg_mem z.1 z.2 x.1 x.2 hne)
      · intro hx; exact absurd (Finset.mem_attach _ x) hx
    have hdim_le1 :
        Module.finrank F (LinearMap.range ι) ≤ Module.finrank F (LinearMap.range projPi) :=
      Submodule.finrank_mono hrange_le
    have hdim_le2 : Module.finrank F (LinearMap.range projPi) ≤ hilbertFn J t := by
      rw [hilbertFn_eq_finrank]
      exact LinearMap.finrank_range_le projPi
    have hdim_eq : Module.finrank F (LinearMap.range ι) =
        ∑ x ∈ Q.attach, hilbertFn x.1 (t - Dg x.1 x.2) := by
      rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective ι hι_inj), Module.finrank_pi_fintype]
      change ∑ x ∈ Q.attach, Module.finrank F (gradedQuotientPiece x.1 (t - Dg x.1 x.2)) = _
      refine Finset.sum_congr rfl fun x _ ↦ (hilbertFn_eq_finrank _ _).symm
    omega
  let P_lhs : Polynomial ℚ :=
    ∑ x ∈ Q.attach, (hilbertPoly x.1).comp (Polynomial.X - Polynomial.C (Dg x.1 x.2 : ℚ))
  let P_rhs : Polynomial ℚ := polyDiff Δ (hilbertPoly 𝔭)
  have hcolon_eq : 𝔭.colon ({f} : Set S) = 𝔭 := by
    refine le_antisymm ?_ Ideal.le_colon
    intro q hq
    have hqf : q * f ∈ 𝔭 := Submodule.mem_colon_singleton.mp hq
    exact (Ideal.IsPrime.mem_or_mem inferInstance hqf).resolve_right hf𝔭
  have hP_ev : ∃ t₀ : ℕ, ∀ t ≥ t₀, P_lhs.eval (t : ℚ) ≤ P_rhs.eval (t : ℚ) := by
    obtain ⟨t𝔭, ht𝔭⟩ := hasHilbertPoly_iff.mp (hasHilbertPoly_hilbertPoly h𝔭)
    have hq_ev : ∀ x : {x // x ∈ Q},
        ∃ tx : ℕ, ∀ t ≥ tx, (hilbertFn x.1 t : ℚ) = (hilbertPoly x.1).eval (t : ℚ) := by
      intro x
      exact hasHilbertPoly_iff.mp (hasHilbertPoly_hilbertPoly
        (isHomogeneous_of_mem_minimalPrimes
          (isHomogeneousIdeal_sup_span_singleton h𝔭 hf) (hQ x.1 x.2).1))
    choose tq htq using hq_ev
    let t₀ : ℕ := max (max (t𝔭 + Δ) Dmax) (Q.attach.sup fun x ↦ tq x + Dg x.1 x.2)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have htΔ : Δ ≤ t := by
      have : t𝔭 + Δ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
      omega
    have htD : Dmax ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have hJ_eq : hilbertFn 𝔭 t = hilbertFn 𝔭 (t - Δ) + hilbertFn J t := by
      have h := hilbertFn_eq_colon_add_sup h𝔭 hf htΔ
      rwa [hcolon_eq] at h
    have hsum_t := hsum_le_J t htD
    have hle_nat : (∑ x ∈ Q.attach, hilbertFn x.1 (t - Dg x.1 x.2)) + hilbertFn 𝔭 (t - Δ) ≤
        hilbertFn 𝔭 t := by omega
    have hle_q : (∑ x ∈ Q.attach, (hilbertFn x.1 (t - Dg x.1 x.2) : ℚ)) ≤
        (hilbertFn 𝔭 t : ℚ) - (hilbertFn 𝔭 (t - Δ) : ℚ) := by
      have : (∑ x ∈ Q.attach, (hilbertFn x.1 (t - Dg x.1 x.2) : ℚ)) +
          (hilbertFn 𝔭 (t - Δ) : ℚ) ≤ (hilbertFn 𝔭 t : ℚ) := by
        exact_mod_cast hle_nat
      linarith
    have hrhs_eq : P_rhs.eval (t : ℚ) =
        (hilbertFn 𝔭 t : ℚ) - (hilbertFn 𝔭 (t - Δ) : ℚ) := by
      have ht1 : t𝔭 ≤ t := by
        have : t𝔭 + Δ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
        omega
      have ht2 : t𝔭 ≤ t - Δ := by
        have : t𝔭 + Δ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
        omega
      rw [polyDiff_eval, ← Nat.cast_sub htΔ, ← ht𝔭 t ht1, ← ht𝔭 (t - Δ) ht2]
    have hlhs_eq : P_lhs.eval (t : ℚ) =
        ∑ x ∈ Q.attach, (hilbertFn x.1 (t - Dg x.1 x.2) : ℚ) := by
      change (Polynomial.evalRingHom (t : ℚ)) P_lhs = _
      simp only [P_lhs, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_le : tq x + Dg x.1 x.2 ≤ t :=
        le_trans (Finset.le_sup (f := fun z : {z // z ∈ Q} ↦ tq z + Dg z.1 z.2)
          (Finset.mem_attach _ x)) (le_trans (le_max_right _ _) ht)
      have hDx : Dg x.1 x.2 ≤ t := by omega
      rw [← Nat.cast_sub hDx, ← htq x (t - Dg x.1 x.2) (by omega)]
    rw [hlhs_eq, hrhs_eq]
    exact hle_q
  have hterm_props : ∀ x : {x // x ∈ Q},
      (hilbertPoly x.1).natDegree = r - 1 ∧ 0 < (hilbertPoly x.1).leadingCoeff := by
    intro x
    have hxhom := isHomogeneous_of_mem_minimalPrimes
      (isHomogeneousIdeal_sup_span_singleton h𝔭 hf) (hQ x.1 x.2).1
    have : x.1.IsPrime := (hQ x.1 x.2).1.1.1
    obtain ⟨_, _, hxdeg, hxdegQ⟩ := hilbertPoly_natDegree_and_deg_of_isPrime hxhom (hQ x.1 x.2).2
    have hdrop : (Algebra.trdeg F (S ⧸ x.1)).toNat + 1 = d :=
      trdeg_quotient_add_one_eq_of_mem_minimalPrimes_sup_span hf𝔭 (hQ x.1 x.2).1
    have hxdeg' : (hilbertPoly x.1).natDegree + 1 = (Algebra.trdeg F (S ⧸ x.1)).toNat := hxdeg
    have hnd : (hilbertPoly x.1).natDegree = r - 1 := by omega
    have hlc_pos : 0 < (hilbertPoly x.1).leadingCoeff := by
      have hfac_pos : (0 : ℚ) < ((hilbertPoly x.1).natDegree.factorial : ℚ) := by positivity
      have h1 : (0 : ℚ) < hilbertDegQ x.1 := lt_of_lt_of_le zero_lt_one hxdegQ
      rw [hilbertDegQ_eq_factorial_mul_leadingCoeff] at h1
      exact (mul_pos_iff_of_pos_left hfac_pos).mp h1
    exact ⟨hnd, hlc_pos⟩
  have hPlhs_coeff_gt : ∀ j : ℕ, r - 1 < j → P_lhs.coeff j = 0 := by
    intro j hj
    simp only [P_lhs, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, (hterm_props x).1]
    exact hj
  have hPlhs_coeff_top : P_lhs.coeff (r - 1) = ∑ x ∈ Q.attach, (hilbertPoly x.1).leadingCoeff := by
    simp only [P_lhs, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdeg_x :
        ((hilbertPoly x.1).comp (Polynomial.X - Polynomial.C (Dg x.1 x.2 : ℚ))).natDegree =
        r - 1 := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, (hterm_props x).1]
    rw [← hdeg_x, ← Polynomial.leadingCoeff,
      Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_sub_C]; omega),
      (Polynomial.monic_X_sub_C _).leadingCoeff, one_pow, mul_one]
  have hPlhs_lc_pos : 0 < P_lhs.coeff (r - 1) := by
    rw [hPlhs_coeff_top]
    exact Finset.sum_pos (fun x _ ↦ (hterm_props x).2)
      ⟨⟨𝔮₀, h𝔮₀⟩, Finset.mem_attach _ _⟩
  have hPlhs_ne : P_lhs ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hPlhs_lc_pos; exact lt_irrefl _ hPlhs_lc_pos
  have hPlhs_deg : P_lhs.natDegree = r - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hPlhs_lc_pos))
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hPlhs_coeff_gt
  have hPlhs_lc : P_lhs.leadingCoeff = ∑ x ∈ Q.attach, (hilbertPoly x.1).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hPlhs_deg, hPlhs_coeff_top]
  obtain ⟨hPrhs_deg, hPrhs_lc⟩ :=
    natDegree_polyDiff_eq Δ hΔ (hilbertPoly 𝔭) (by omega)
  have hle_lc : P_lhs.leadingCoeff ≤ P_rhs.leadingCoeff := by
    have hres := poly_leading_le_of_eventually_le hP_ev hPlhs_ne
      (by rw [hPlhs_lc]; simpa [hPlhs_coeff_top] using hPlhs_lc_pos)
    exact hres.2.2 (by rw [hPlhs_deg, hPrhs_deg, hP𝔭_natDeg])
  rw [hPlhs_lc, hPrhs_lc, hP𝔭_natDeg] at hle_lc
  have hfac_eq : ((r - 1).factorial : ℚ) * (r : ℚ) = (r.factorial : ℚ) := by
    have hnat : (r - 1).factorial * r = r.factorial := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, hk⟩
      rw [hk]
      simp [Nat.factorial_succ, mul_comm]
    exact_mod_cast hnat
  have hsum_degQ : ∑ 𝔮 ∈ Q, hilbertDegQ 𝔮 =
      ((r - 1).factorial : ℚ) * ∑ x ∈ Q.attach, (hilbertPoly x.1).leadingCoeff := by
    rw [← Finset.sum_attach Q hilbertDegQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hilbertDegQ_eq_factorial_mul_leadingCoeff, (hterm_props x).1]
  rw [hsum_degQ]
  have hfac_nonneg : (0 : ℚ) ≤ ((r - 1).factorial : ℚ) := by positivity
  calc ((r - 1).factorial : ℚ) * ∑ x ∈ Q.attach, (hilbertPoly x.1).leadingCoeff
      ≤ ((r - 1).factorial : ℚ) * ((Δ : ℚ) * (r : ℚ) * (hilbertPoly 𝔭).leadingCoeff) :=
        mul_le_mul_of_nonneg_left hle_lc hfac_nonneg
    _ = (Δ : ℚ) * (((r - 1).factorial : ℚ) * (r : ℚ) * (hilbertPoly 𝔭).leadingCoeff) := by ring
    _ = (Δ : ℚ) * ((r.factorial : ℚ) * (hilbertPoly 𝔭).leadingCoeff) := by rw [hfac_eq]
    _ = (Δ : ℚ) * hilbertDegQ 𝔭 := by
      rw [hilbertDegQ_eq_factorial_mul_leadingCoeff, hP𝔭_natDeg]

end BezoutInequality

/-! ### 3. Non-Degenerate Sanity Witness -/

section Witnesses

private example : hilbertDegQ (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)) = 1 :=
  hilbertDegQ_bot

end Witnesses

end PaperLib.GradedAlgebra
