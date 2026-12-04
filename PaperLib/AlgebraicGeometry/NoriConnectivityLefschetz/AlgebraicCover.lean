/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SmoothAvoidance
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Differentiable Covers of Real Algebraic Varieties and Rational Images

This module proves that real affine algebraic sets of transcendence degree at most `d`, and hence
closures of images of real rational maps from open subsets of `ℝ^m`, are covered by countably many
images of differentiable maps from `ℝ^d` (`AlgebraicGeometry.CoveredByDiff`).

## Main declarations

* `AlgebraicGeometry.polyZeroLocus`, `mem_polyZeroLocus`, `polyZeroLocus_bot`,
  `polyZeroLocus_top`, `polyZeroLocus_antitone`, `isClosed_polyZeroLocus`: common real zero locus
  of an ideal in `MvPolynomial (Fin n) ℝ` and its basic API.
* `AlgebraicGeometry.coveredByDiff_polyZeroLocus_of_trdeg_le`: if `𝔭` is a prime ideal with
  `Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) ≤ d`, then `CoveredByDiff (polyZeroLocus 𝔭) d`,
  proved by strong induction on `d` using minimal-degree algebraic relations over a transcendence
  basis, the inverse function theorem on the nonsingular locus, and finite minimal-prime
  decomposition of the singular locus.
* `AlgebraicGeometry.coveredByDiff_closure_real_rational_image` and
  `AlgebraicGeometry.coveredByDiff_closure_real_rational_image_equiv`: for any polynomial numerator
  tuple `P : Fin n → MvPolynomial (Fin m) ℝ` and denominator `Q : MvPolynomial (Fin m) ℝ`, the
  closure of the image of `{u | aeval u Q ≠ 0}` under `u ↦ (aeval u (P j) / aeval u Q)_j` satisfies
  `CoveredByDiff _ m`, and transfers across continuous linear equivalences `(Fin n → ℝ) ≃L[ℝ] E`.
-/

public section

noncomputable section

open Cardinal MvPolynomial

namespace AlgebraicGeometry

section PolyZeroLocus

/-- The common real zero locus of an ideal `𝔭` in `MvPolynomial (Fin n) ℝ`. -/
def polyZeroLocus {n : ℕ} (𝔭 : Ideal (MvPolynomial (Fin n) ℝ)) : Set (Fin n → ℝ) :=
  { x | ∀ f ∈ 𝔭, MvPolynomial.aeval x f = 0 }

/-- Membership in `polyZeroLocus 𝔭` holds iff every polynomial in `𝔭` vanishes at the point. -/
@[simp]
lemma mem_polyZeroLocus {n : ℕ} {𝔭 : Ideal (MvPolynomial (Fin n) ℝ)} {x : Fin n → ℝ} :
    x ∈ polyZeroLocus 𝔭 ↔ ∀ f ∈ 𝔭, MvPolynomial.aeval x f = 0 := Iff.rfl

/-- The real zero locus of the zero ideal `⊥` is the entire space `Set.univ`. -/
@[simp]
lemma polyZeroLocus_bot (n : ℕ) :
    polyZeroLocus (⊥ : Ideal (MvPolynomial (Fin n) ℝ)) = Set.univ := by
  ext x
  simp only [mem_polyZeroLocus, Ideal.mem_bot, Set.mem_univ, iff_true]
  rintro _ rfl
  exact map_zero _

/-- The real zero locus of the unit ideal `⊤` is empty. -/
@[simp]
lemma polyZeroLocus_top (n : ℕ) :
    polyZeroLocus (⊤ : Ideal (MvPolynomial (Fin n) ℝ)) = ∅ := by
  ext x
  simp only [mem_polyZeroLocus, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h1 : MvPolynomial.aeval x (1 : MvPolynomial (Fin n) ℝ) = 0 := hx 1 trivial
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Larger ideals have smaller real zero loci. -/
lemma polyZeroLocus_antitone {n : ℕ} {𝔭 𝔮 : Ideal (MvPolynomial (Fin n) ℝ)} (h : 𝔭 ≤ 𝔮) :
    polyZeroLocus 𝔮 ⊆ polyZeroLocus 𝔭 :=
  fun _ hx f hf ↦ hx f (h hf)

/-- Every real polynomial evaluation `x ↦ aeval x f` is strictly Fréchet differentiable with
derivative `v ↦ ∑ i, (aeval a (pderiv i f)) * v i`. -/
private lemma hasStrictFDerivAt_aeval {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ) :
    HasStrictFDerivAt (fun x : Fin n → ℝ ↦ MvPolynomial.aeval x f)
      (∑ i : Fin n, (MvPolynomial.aeval a (pderiv i f)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h0 : (∑ i : Fin n, (MvPolynomial.aeval a (pderiv i (C r))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) = 0 := by
      simp
    rw [h0]
    simpa [aeval_C] using hasStrictFDerivAt_const (𝕜 := ℝ) (E := Fin n → ℝ) r a
  | add p q hp hq =>
    have hfun : (fun x : Fin n → ℝ ↦ MvPolynomial.aeval x (p + q)) =
        (fun x ↦ MvPolynomial.aeval x p + MvPolynomial.aeval x q) := by
      ext x; exact map_add _ p q
    have hsum : (∑ i : Fin n, (MvPolynomial.aeval a (pderiv i (p + q))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) =
        (∑ i : Fin n, (MvPolynomial.aeval a (pderiv i p)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) +
        (∑ i : Fin n, (MvPolynomial.aeval a (pderiv i q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) := by
      simp [map_add, add_smul, Finset.sum_add_distrib]
    rw [hfun, hsum]
    exact hp.add hq
  | mul_X p j hp =>
    have hfun : (fun x : Fin n → ℝ ↦ MvPolynomial.aeval x (p * X j)) =
        (fun x ↦ MvPolynomial.aeval x p * x j) := by
      ext x; simp [map_mul, aeval_X]
    have hmul := hp.mul (hasStrictFDerivAt_apply (𝕜 := ℝ) j a)
    have hsum : (∑ i : Fin n, (MvPolynomial.aeval a (pderiv i (p * X j))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) =
        (MvPolynomial.aeval a p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j +
        (a j) • (∑ i : Fin n, (MvPolynomial.aeval a (pderiv i p)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) := by
      ext v
      simp only [FunLike.coe_sum, FunLike.coe_smul, add_apply, ContinuousLinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      classical
      have hterm : ∀ i : Fin n, MvPolynomial.aeval a (pderiv i (p * X j)) * v i =
          (a j) * (MvPolynomial.aeval a (pderiv i p) * v i) +
            (if i = j then MvPolynomial.aeval a p * v i else 0) := by
        intro i
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X,
          pderiv_X]
        by_cases hij : i = j
        · subst hij; simp [Pi.single_eq_same]; ring
        · simp [hij]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hfun, hsum]
    exact hmul

/-- The real zero locus of any ideal in `MvPolynomial (Fin n) ℝ` is closed in `Fin n → ℝ`. -/
lemma isClosed_polyZeroLocus {n : ℕ} (𝔭 : Ideal (MvPolynomial (Fin n) ℝ)) :
    IsClosed (polyZeroLocus 𝔭) := by
  have heq : polyZeroLocus 𝔭 = ⋂ f ∈ 𝔭, { x : Fin n → ℝ | MvPolynomial.aeval x f = 0 } := by
    ext x; simp only [mem_polyZeroLocus, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun f _ ↦ isClosed_eq
    (continuous_iff_continuousAt.2 fun a ↦ (hasStrictFDerivAt_aeval f a).continuousAt)
    continuous_const

/-- The quotient `MvPolynomial (Fin n) ℝ ⧸ 𝔭` is generated as an `ℝ`-algebra by the images of
the coordinate variables `X i`. -/
private lemma adjoin_range_mk_X_eq_top {n : ℕ} (𝔭 : Ideal (MvPolynomial (Fin n) ℝ)) :
    Algebra.adjoin ℝ (Set.range (fun i : Fin n ↦ Ideal.Quotient.mk 𝔭 (X i))) = ⊤ := by
  have hmem : ∀ f : MvPolynomial (Fin n) ℝ,
      Ideal.Quotient.mk 𝔭 f ∈
        Algebra.adjoin ℝ (Set.range (fun i : Fin n ↦ Ideal.Quotient.mk 𝔭 (X i))) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r =>
      change algebraMap ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) r ∈ _
      exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hmem f

/-- Every prime ideal `𝔭` of `MvPolynomial (Fin n) ℝ` admits a coordinate transcendence basis
`I : Finset (Fin n)` of cardinality equal to `Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭)`. -/
private lemma exists_coord_trdeg_basis {n : ℕ} (𝔭 : Ideal (MvPolynomial (Fin n) ℝ)) [𝔭.IsPrime] :
    ∃ I : Finset (Fin n),
      IsTranscendenceBasis ℝ (fun i : ↥I ↦ Ideal.Quotient.mk 𝔭 (X i.1)) ∧
      (I.card : Cardinal) = Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) := by
  classical
  let A := MvPolynomial (Fin n) ℝ ⧸ 𝔭
  let s : Set A := Set.range (fun i : Fin n ↦ Ideal.Quotient.mk 𝔭 (X i))
  have htop : Algebra.adjoin ℝ s = ⊤ := adjoin_range_mk_X_eq_top 𝔭
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ s) A :=
    ⟨fun a ↦ isAlgebraic_algebraMap (R := Algebra.adjoin ℝ s)
      (⟨a, by rw [htop]; trivial⟩ : Algebra.adjoin ℝ s)⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℝ) (A := A) s
  have hfin : t.Finite := (Set.finite_range _).subset hts
  have hpick : ∀ y : ↥t, ∃ i : Fin n, Ideal.Quotient.mk 𝔭 (X i) = y.1 := fun y ↦ hts y.2
  choose σ hσ using hpick
  have hσ_inj : Function.Injective σ := fun y₁ y₂ h ↦ Subtype.ext (by rw [← hσ y₁, ← hσ y₂, h])
  let I : Finset (Fin n) := hfin.toFinset.attach.image (fun y ↦ σ ⟨y.1, hfin.mem_toFinset.1 y.2⟩)
  let eI : ↥t ≃ ↥I :=
    { toFun := fun y ↦ ⟨σ y, Finset.mem_image.2
        ⟨⟨y.1, hfin.mem_toFinset.2 y.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun i ↦ ⟨Ideal.Quotient.mk 𝔭 (X i.1), by
        rcases Finset.mem_image.1 i.2 with ⟨y, _, hy⟩
        rw [← hy, hσ]; exact hfin.mem_toFinset.1 y.2⟩
      left_inv := fun y ↦ Subtype.ext (hσ y)
      right_inv := fun i ↦ by
        rcases Finset.mem_image.1 i.2 with ⟨y, _, hy⟩
        apply Subtype.ext
        change σ ⟨Ideal.Quotient.mk 𝔭 (X i.1), _⟩ = i.1
        have heq : (⟨Ideal.Quotient.mk 𝔭 (X i.1), by
            rw [← hy, hσ]; exact hfin.mem_toFinset.1 y.2⟩ : ↥t) =
            ⟨y.1, hfin.mem_toFinset.1 y.2⟩ := by
          apply Subtype.ext
          change Ideal.Quotient.mk 𝔭 (X i.1) = y.1
          rw [← hy, hσ]
        rw [heq, hy] }
  have hcomp : (fun i : ↥I ↦ Ideal.Quotient.mk 𝔭 (X i.1)) ∘ eI = ((↑) : ↥t → A) := by
    ext y; exact hσ y
  have hI_tb : IsTranscendenceBasis ℝ (fun i : ↥I ↦ Ideal.Quotient.mk 𝔭 (X i.1)) := by
    have h1 := ht.comp_equiv eI.symm
    have hfun : ((↑) : ↥t → A) ∘ eI.symm = (fun i : ↥I ↦ Ideal.Quotient.mk 𝔭 (X i.1)) := by
      ext i
      have := congrArg (fun f ↦ f (eI.symm i)) hcomp
      simpa using this.symm
    rwa [hfun] at h1
  refine ⟨I, hI_tb, ?_⟩
  rw [← hI_tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_coe]

/-- Strict inclusion of prime ideals strictly lowers the transcendence degree of the quotient. -/
private lemma trdeg_quotient_lt_of_lt {n : ℕ}
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin n) ℝ)} [𝔭.IsPrime] [𝔮.IsPrime] (hlt : 𝔭 < 𝔮) :
    Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔮) <
      Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) := by
  classical
  let A := MvPolynomial (Fin n) ℝ ⧸ 𝔭
  let B := MvPolynomial (Fin n) ℝ ⧸ 𝔮
  let π : A →ₐ[ℝ] B := Ideal.Quotient.liftₐ 𝔭 (Ideal.Quotient.mkₐ ℝ 𝔮)
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hlt.le ha)
  have hπ_mk : ∀ f : MvPolynomial (Fin n) ℝ,
      π (Ideal.Quotient.mk 𝔭 f) = Ideal.Quotient.mk 𝔮 f := fun _ ↦ rfl
  obtain ⟨g, hgq, hgp⟩ : ∃ g ∈ 𝔮, g ∉ 𝔭 := by
    by_contra hall
    push Not at hall
    exact hlt.ne (le_antisymm hlt.le fun a ha ↦ hall a ha)
  let u : A := Ideal.Quotient.mk 𝔭 g
  have hu0 : u ≠ 0 := by
    intro h0; exact hgp (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hπu : π u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hgq
  obtain ⟨I, hI_tb, hI_card⟩ := exists_coord_trdeg_basis 𝔮
  let xA : ↥I → A := fun i ↦ Ideal.Quotient.mk 𝔭 (X i.1)
  have hπx : (fun i : ↥I ↦ π (xA i)) = fun i : ↥I ↦ Ideal.Quotient.mk 𝔮 (X i.1) := rfl
  have hxA_indep : AlgebraicIndependent ℝ xA :=
    hI_tb.1.of_comp (f := π)
  let S := Algebra.adjoin ℝ (Set.range xA)
  have hπS_inj : ∀ s : S, π s.1 = 0 → s = 0 := by
    intro s hs
    have hmem : s.1 ∈ Algebra.adjoin ℝ (Set.range xA) := s.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    change MvPolynomial.aeval xA Q = s.1 at hQ
    have hQB : MvPolynomial.aeval (fun i : ↥I ↦ Ideal.Quotient.mk 𝔮 (X i.1)) Q = 0 := by
      have h1 : π (MvPolynomial.aeval xA Q) =
          MvPolynomial.aeval (fun i : ↥I ↦ π (xA i)) Q :=
        MvPolynomial.comp_aeval_apply xA π Q
      rw [← hπx, ← h1, hQ, hs]
    have hQ0 : Q = 0 := hI_tb.1 (hQB.trans (map_zero _).symm)
    apply Subtype.ext
    change s.1 = 0
    rw [← hQ, hQ0, map_zero]
  have hu_trans : Transcendental S u := by
    intro halg
    obtain ⟨P, hP0, hPu⟩ := halg
    have hmin : ∃ d : ℕ, ∃ Q : Polynomial S, Q ≠ 0 ∧ Q.natDegree = d ∧
        Polynomial.aeval u Q = 0 := ⟨P.natDegree, P, hP0, rfl, hPu⟩
    let d := Nat.find hmin
    obtain ⟨Q, hQ0, hQd, hQu⟩ := Nat.find_spec hmin
    have hcoeff0 : Q.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.2 hc0
      have hR0 : R ≠ 0 := fun h0 ↦ hQ0 (by rw [hR, h0, mul_zero])
      have hRu : Polynomial.aeval u R = 0 := by
        have hmul : u * Polynomial.aeval u R = 0 := by
          simpa [hR, map_mul, Polynomial.aeval_X] using hQu
        exact (mul_eq_zero.1 hmul).resolve_left hu0
      have hdeg : R.natDegree < d := by
        change R.natDegree < Nat.find hmin
        rw [← hQd, hR, Polynomial.natDegree_X_mul hR0]; omega
      exact Nat.find_min hmin hdeg ⟨R, hR0, rfl, hRu⟩
    have hπQ : π (Polynomial.aeval u Q) = π (Q.coeff 0).1 := by
      rw [Polynomial.aeval_eq_sum_range, map_sum]
      rw [Finset.sum_eq_single 0]
      · rw [pow_zero, Algebra.smul_def, mul_one]; rfl
      · intro k _ hk0
        rw [Algebra.smul_def, map_mul, map_pow, hπu, zero_pow hk0, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
    rw [hQu, map_zero] at hπQ
    exact hcoeff0 (hπS_inj (Q.coeff 0) hπQ.symm)
  have hopt_indep : AlgebraicIndependent ℝ (Option.elim' u xA) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp := hxA_indep.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin u
    have hopt : Option.elim' u xA = fun o ↦ o.elim u xA := by ext o; cases o <;> rfl
    have heq : (MvPolynomial.aeval (Option.elim' u xA) : MvPolynomial (Option ↥I) ℝ → A) =
        (Polynomial.aeval u : Polynomial S → A) ∘
          hxA_indep.mvPolynomialOptionEquivPolynomialAdjoin := by
      ext p
      rw [hopt]
      have := congrArg (fun f ↦ f p) hcomp
      simpa using this.symm
    rw [heq]
    exact (transcendental_iff_injective.1 hu_trans).comp
      hxA_indep.mvPolynomialOptionEquivPolynomialAdjoin.injective
  have hle : #(Option ↥I) ≤ Algebra.trdeg ℝ A := hopt_indep.cardinalMk_le_trdeg
  rw [Cardinal.mk_option, Cardinal.mk_fintype, Fintype.card_coe, hI_card] at hle
  have hlt1 : Algebra.trdeg ℝ B < Algebra.trdeg ℝ B + 1 := by
    rw [← hI_card]
    exact_mod_cast Nat.lt_succ_self I.card
  exact lt_of_lt_of_le hlt1 hle

/-- Embedding `Polynomial (MvPolynomial ↥I ℝ)` into `MvPolynomial (Fin n) ℝ` by sending the
univariate indeterminate to `X j` and coefficients via `rename Subtype.val`. -/
private def liftPolyToMv {n : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    Polynomial (MvPolynomial ↥I ℝ) →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  ((Polynomial.aeval (R := MvPolynomial (Fin n) ℝ) (X j)).restrictScalars ℝ).comp
    (Polynomial.mapAlgHom (rename (Subtype.val : ↥I → Fin n)))

private lemma liftPolyToMv_C {n : ℕ} (I : Finset (Fin n)) (j : Fin n)
    (q : MvPolynomial ↥I ℝ) :
    liftPolyToMv I j (Polynomial.C q) = rename Subtype.val q := by
  simp [liftPolyToMv]

private lemma liftPolyToMv_X {n : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    liftPolyToMv I j Polynomial.X = X j := by
  simp [liftPolyToMv]

private lemma pderiv_liftPolyToMv_self {n : ℕ} {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I)
    (P : Polynomial (MvPolynomial ↥I ℝ)) :
    pderiv j (liftPolyToMv I j P) = liftPolyToMv I j P.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial k q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftPolyToMv_C, liftPolyToMv_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hq0 : pderiv j (rename (Subtype.val : ↥I → Fin n) q) = 0 := by
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, mul_zero,
          add_zero, pderiv_X, Pi.single_eq_of_ne (fun h : i.1 = j ↦ hj (h ▸ i.2)), mul_zero]
    rw [hq0, mul_zero, add_zero, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_monomial]
    cases k with
    | zero =>
      simp
    | succ m =>
      rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftPolyToMv_C, liftPolyToMv_X,
        map_mul, map_natCast]
      ring

private lemma pderiv_liftPolyToMv_of_notMem {n : ℕ} {I : Finset (Fin n)} {j k : Fin n}
    (hkI : k ∉ I) (hkj : k ≠ j) (P : Polynomial (MvPolynomial ↥I ℝ)) :
    pderiv k (liftPolyToMv I j P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial m q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftPolyToMv_C, liftPolyToMv_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hq0 : pderiv k (rename (Subtype.val : ↥I → Fin n) q) = 0 := by
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, mul_zero,
          add_zero, pderiv_X, Pi.single_eq_of_ne (fun h : i.1 = k ↦ hkI (h ▸ i.2)), mul_zero]
    have hX0 : pderiv k ((X j : MvPolynomial (Fin n) ℝ) ^ m) = 0 := by
      rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne (Ne.symm hkj), smul_zero, smul_zero]
    rw [hq0, hX0, mul_zero, mul_zero, add_zero]

/-- For every non-basis coordinate `j ∉ I`, there exists a polynomial `F ∈ 𝔭` depending only on
`I ∪ {j}` whose `j`-th partial derivative does not lie in `𝔭`. -/
private lemma exists_minimal_rel {n : ℕ} {𝔭 : Ideal (MvPolynomial (Fin n) ℝ)}
    {I : Finset (Fin n)}
    (hI : IsTranscendenceBasis ℝ (fun i : ↥I ↦ Ideal.Quotient.mk 𝔭 (X i.1)))
    {j : Fin n} (hj : j ∉ I) :
    ∃ F : MvPolynomial (Fin n) ℝ,
      F ∈ 𝔭 ∧ pderiv j F ∉ 𝔭 ∧ ∀ k : Fin n, k ∉ I → k ≠ j → pderiv k F = 0 := by
  classical
  let A := MvPolynomial (Fin n) ℝ ⧸ 𝔭
  let xI : ↥I → A := fun i ↦ Ideal.Quotient.mk 𝔭 (X i.1)
  have halg : IsAlgebraic (Algebra.adjoin ℝ (Set.range xI)) (Ideal.Quotient.mk 𝔭 (X j)) :=
    hI.isAlgebraic.isAlgebraic _
  obtain ⟨P₀, hP₀0, hP₀eval⟩ := halg
  let eS : MvPolynomial ↥I ℝ ≃ₐ[ℝ] Algebra.adjoin ℝ (Set.range xI) :=
    hI.1.aevalEquiv
  let Q₀ : Polynomial (MvPolynomial ↥I ℝ) := P₀.map eS.symm.toRingHom
  have hcomp_id : eS.toRingHom.comp eS.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ eS.apply_symm_apply x
  have hQ₀0 : Q₀ ≠ 0 := by
    intro h0
    apply hP₀0
    have h1 := congrArg (Polynomial.map eS.toRingHom) h0
    rw [Polynomial.map_map, hcomp_id, Polynomial.map_id, Polynomial.map_zero] at h1
    exact h1
  have hmk_lift : ∀ Q : Polynomial (MvPolynomial ↥I ℝ),
      Ideal.Quotient.mk 𝔭 (liftPolyToMv I j Q) =
        Polynomial.aeval (Ideal.Quotient.mk 𝔭 (X j)) (Q.map eS.toRingHom) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial m q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftPolyToMv_C, liftPolyToMv_X,
        map_mul, map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1
      change Ideal.Quotient.mk 𝔭 (rename Subtype.val q) = MvPolynomial.aeval xI q
      have hmk_rename : ∀ r : MvPolynomial ↥I ℝ,
          Ideal.Quotient.mk 𝔭 (rename Subtype.val r) = MvPolynomial.aeval xI r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => rw [rename_C, aeval_C]; rfl
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, rename_X, map_mul, map_mul, aeval_X, ha]
      exact hmk_rename q
  have hQ₀_mem : liftPolyToMv I j Q₀ ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_lift]
    have hmap : Q₀.map eS.toRingHom = P₀ := by
      rw [Polynomial.map_map, hcomp_id, Polynomial.map_id]
    rw [hmap]
    exact hP₀eval
  have hex : ∃ d : ℕ, ∃ Q : Polynomial (MvPolynomial ↥I ℝ),
      Q ≠ 0 ∧ Q.natDegree = d ∧ liftPolyToMv I j Q ∈ 𝔭 := ⟨Q₀.natDegree, Q₀, hQ₀0, rfl, hQ₀_mem⟩
  let d := Nat.find hex
  obtain ⟨Q, hQ0, hQd, hQmem⟩ := Nat.find_spec hex
  have hd_pos : 0 < Q.natDegree := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : Q.coeff 0 ≠ 0 := fun h ↦ hQ0 (by rw [hQc, h, map_zero])
    have hmem : MvPolynomial.aeval xI (Q.coeff 0) = 0 := by
      have h1 := hmk_lift Q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hQmem, hQc, Polynomial.map_C,
        Polynomial.aeval_C] at h1
      exact h1.symm
    exact hc0 (hI.1 (hmem.trans (map_zero _).symm))
  have hder0 : Q.derivative ≠ 0 := by
    intro h0
    have hlc : Q.derivative.coeff (Q.natDegree - 1) = 0 := by rw [h0]; rfl
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hd_pos,
      Polynomial.coeff_natDegree] at hlc
    have hnat0 : ((Q.natDegree : ℕ) : MvPolynomial ↥I ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
    exact absurd hlc (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hQ0) hnat0)
  have hder_notMem : liftPolyToMv I j Q.derivative ∉ 𝔭 := by
    intro hmem
    have hlt : Q.derivative.natDegree < d := by
      change Q.derivative.natDegree < Nat.find hex
      rw [← hQd]
      exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le Q) (Nat.pred_lt hd_pos.ne')
    exact Nat.find_min hex hlt ⟨Q.derivative, hder0, rfl, hmem⟩
  refine ⟨liftPolyToMv I j Q, hQmem, ?_, fun k hkI hkj ↦ pderiv_liftPolyToMv_of_notMem hkI hkj Q⟩
  rwa [pderiv_liftPolyToMv_self hj Q]

/-- Explicit block-lower-triangular `ContinuousLinearEquiv` inverse for the Jacobian of
`x ↦ (if k ∈ I then x k else aeval x (F k))` at a point where `aeval a (pderiv k (F k)) ≠ 0`
for all `k ∉ I`. -/
private def blockLowerCLE {n : ℕ} (I : Finset (Fin n)) (F : Fin n → MvPolynomial (Fin n) ℝ)
    (a : Fin n → ℝ) (hzero : ∀ k, k ∉ I → ∀ i, i ∉ I → i ≠ k → pderiv i (F k) = 0)
    (hnz : ∀ k, k ∉ I → MvPolynomial.aeval a (pderiv k (F k)) ≠ 0) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v k ↦
        if k ∈ I then v k else ∑ i : Fin n, MvPolynomial.aeval a (pderiv i (F k)) * v i
      map_add' := fun v w ↦ by
        ext k; by_cases hk : k ∈ I <;> simp [hk, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext k
        by_cases hk : k ∈ I
        · simp [hk]
        · simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
  let Linv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w k ↦
        if k ∈ I then w k
        else (MvPolynomial.aeval a (pderiv k (F k)))⁻¹ *
          (w k - ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) * w i)
      map_add' := fun v w ↦ by
        ext k
        by_cases hk : k ∈ I
        · simp [hk]
        · simp only [hk, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c v ↦ by
        ext k
        by_cases hk : k ∈ I
        · simp [hk]
        · simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsum : ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) * (c * v i) =
              c * ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) * v i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          rw [hsum]; ring }
  have hsplit : ∀ (v : Fin n → ℝ) (k : Fin n), k ∉ I →
      ∑ i : Fin n, MvPolynomial.aeval a (pderiv i (F k)) * v i =
        MvPolynomial.aeval a (pderiv k (F k)) * v k +
          ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) * v i := by
    intro v k hk
    have hsub : (∑ i ∈ insert k I, MvPolynomial.aeval a (pderiv i (F k)) * v i) =
        ∑ i : Fin n, MvPolynomial.aeval a (pderiv i (F k)) * v i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hiI : i ∉ I := fun h ↦ hi (Finset.mem_insert_of_mem h)
      have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self k I)
      rw [hzero k hk i hiI hik, map_zero, zero_mul]
    rw [← hsub, Finset.sum_insert hk]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := L
      invFun := Linv
      left_inv := fun v ↦ by
        ext k
        by_cases hk : k ∈ I
        · simp [L, Linv, hk]
        · simp only [L, Linv, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceIte]
          rw [hsplit v k hk]
          have hIeq : ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) *
              (if i ∈ I then v i else ∑ j, MvPolynomial.aeval a (pderiv j (F i)) * v j) =
              ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) * v i :=
            Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          rw [hIeq, add_sub_cancel_right, inv_mul_cancel_left₀ (hnz k hk)]
      right_inv := fun w ↦ by
        ext k
        by_cases hk : k ∈ I
        · simp [L, Linv, hk]
        · simp only [L, hk, ↓reduceIte]
          rw [hsplit (Linv w) k hk]
          have hIeq : ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) * Linv w i =
              ∑ i ∈ I, MvPolynomial.aeval a (pderiv i (F k)) * w i :=
            Finset.sum_congr rfl fun i hi ↦ by simp [Linv, hi]
          rw [hIeq]
          simp only [Linv, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceIte,
            mul_inv_cancel_left₀ (hnz k hk), sub_add_cancel] }
  exact e.toContinuousLinearEquiv

/-- **Real algebraic cover theorem**: if `𝔭` is a prime ideal of `MvPolynomial (Fin n) ℝ` with
`Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) ≤ d`, then its real zero locus `polyZeroLocus 𝔭`
is covered by countably many images of differentiable maps from `Fin d → ℝ`. -/
theorem coveredByDiff_polyZeroLocus_of_trdeg_le {n : ℕ} :
    ∀ (d : ℕ) (𝔭 : Ideal (MvPolynomial (Fin n) ℝ)) [𝔭.IsPrime],
      Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) ≤ (d : Cardinal) →
      CoveredByDiff (polyZeroLocus 𝔭) d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro 𝔭 h𝔭 htr
    classical
    obtain ⟨I, hI_tb, hI_card⟩ := exists_coord_trdeg_basis 𝔭
    have hI_le : I.card ≤ d := by
      have : (I.card : Cardinal) ≤ (d : Cardinal) := hI_card.trans_le htr
      exact_mod_cast this
    have hF_ex : ∀ j : Fin n, ∃ F : MvPolynomial (Fin n) ℝ,
        j ∉ I → F ∈ 𝔭 ∧ pderiv j F ∉ 𝔭 ∧ ∀ k : Fin n, k ∉ I → k ≠ j → pderiv k F = 0 := by
      intro j
      by_cases hj : j ∈ I
      · exact ⟨0, fun h ↦ absurd hj h⟩
      · obtain ⟨F, h1, h2, h3⟩ := exists_minimal_rel hI_tb hj
        exact ⟨F, fun _ ↦ ⟨h1, h2, h3⟩⟩
    choose F hF using hF_ex
    let G : MvPolynomial (Fin n) ℝ := ∏ j ∈ Finset.univ \ I, pderiv j (F j)
    have hG_notMem : G ∉ 𝔭 := by
      intro hmem
      have hprod := h𝔭.prod_mem_iff.1 hmem
      obtain ⟨j, hj, hjp⟩ := hprod
      exact (hF j (Finset.mem_sdiff.1 hj).2).2.1 hjp
    let Z₁ : Set (Fin n → ℝ) := { x ∈ polyZeroLocus 𝔭 | MvPolynomial.aeval x G = 0 }
    let Z₂ : Set (Fin n → ℝ) := { x ∈ polyZeroLocus 𝔭 | MvPolynomial.aeval x G ≠ 0 }
    have hcov_split : polyZeroLocus 𝔭 ⊆ Z₁ ∪ Z₂ := fun x hx ↦ by
      by_cases hG0 : MvPolynomial.aeval x G = 0
      · exact Or.inl ⟨hx, hG0⟩
      · exact Or.inr ⟨hx, hG0⟩
    have hcov₁ : CoveredByDiff Z₁ d := by
      let J : Ideal (MvPolynomial (Fin n) ℝ) := 𝔭 ⊔ Ideal.span {G}
      have hfin : J.minimalPrimes.Finite := J.finite_minimalPrimes_of_isNoetherianRing
      have hsub₁ : Z₁ ⊆ ⋃ 𝔮 ∈ J.minimalPrimes, polyZeroLocus 𝔮 := by
        intro x ⟨hx𝔭, hxG⟩
        let 𝔪 : Ideal (MvPolynomial (Fin n) ℝ) := RingHom.ker (MvPolynomial.aeval x).toRingHom
        have h𝔪_prime : 𝔪.IsPrime := RingHom.ker_isPrime _
        have hJle : J ≤ 𝔪 :=
          sup_le (fun f hf ↦ hx𝔭 f hf) ((Ideal.span_singleton_le_iff_mem 𝔪).2 hxG)
        obtain ⟨𝔮, h𝔮min, h𝔮le⟩ := Ideal.exists_minimalPrimes_le hJle
        exact Set.mem_biUnion h𝔮min fun f hf ↦ h𝔮le hf
      have hcov_min : CoveredByDiff (⋃ 𝔮 : ↥J.minimalPrimes, polyZeroLocus 𝔮.1) d := by
        have : Countable ↥J.minimalPrimes := hfin.countable.to_subtype
        refine CoveredByDiff.iUnion fun ⟨𝔮, h𝔮min⟩ ↦ ?_
        have h𝔮prime : 𝔮.IsPrime := h𝔮min.1.1
        have h𝔭le : 𝔭 ≤ 𝔮 := le_sup_left.trans h𝔮min.1.2
        have hG𝔮 : G ∈ 𝔮 := h𝔮min.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
        have hlt : 𝔭 < 𝔮 := lt_of_le_of_ne h𝔭le fun heq ↦ hG_notMem (heq ▸ hG𝔮)
        have htr_lt : Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔮) <
            Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) := trdeg_quotient_lt_of_lt hlt
        obtain ⟨I', _, hI'_card⟩ := exists_coord_trdeg_basis 𝔮
        have hI'_lt : I'.card < d := by
          have h1 : (I'.card : Cardinal) < (d : Cardinal) :=
            lt_of_lt_of_le (hI'_card.trans_lt htr_lt) htr
          exact_mod_cast h1
        exact (ih I'.card hI'_lt 𝔮 hI'_card.symm.le).mono_dim hI'_lt.le
      refine hcov_min.mono (hsub₁.trans ?_)
      rintro x hx
      rcases Set.mem_iUnion₂.1 hx with ⟨𝔮, h𝔮, hx𝔮⟩
      exact Set.mem_iUnion.2 ⟨⟨𝔮, h𝔮⟩, hx𝔮⟩
    have hcov₂ : CoveredByDiff Z₂ d := by
      let Ω : Set (Fin n → ℝ) := { x | MvPolynomial.aeval x G ≠ 0 }
      have hΩ_open : IsOpen Ω := isClosed_eq
        (continuous_iff_continuousAt.2 fun a ↦ (hasStrictFDerivAt_aeval G a).continuousAt)
        continuous_const |>.isOpen_compl
      have hnz_of_Ω : ∀ x ∈ Ω, ∀ j : Fin n, j ∉ I →
          MvPolynomial.aeval x (pderiv j (F j)) ≠ 0 := by
        intro x hx j hj h0
        apply hx
        change MvPolynomial.aeval x (∏ k ∈ Finset.univ \ I, pderiv k (F k)) = 0
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩) h0
      let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x k ↦
        if k ∈ I then x k else MvPolynomial.aeval x (F k)
      have hΦ_deriv : ∀ (a : Fin n → ℝ) (ha : a ∈ Ω), HasStrictFDerivAt Φ
          (blockLowerCLE I F a (fun k hk i hi hik ↦ (hF k hk).2.2 i hi hik)
            (hnz_of_Ω a ha) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) a := by
        intro a ha
        refine hasStrictFDerivAt_pi'' fun k ↦ ?_
        by_cases hk : k ∈ I
        · have hfun : (fun x : Fin n → ℝ ↦ Φ x k) = fun x ↦ x k := by
            ext x; simp [Φ, hk]
          have hlin : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
              (blockLowerCLE I F a (fun k hk i hi hik ↦ (hF k hk).2.2 i hi hik)
                (hnz_of_Ω a ha) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k := by
            ext v; simp [blockLowerCLE, hk]
          rw [hfun, hlin]
          exact hasStrictFDerivAt_apply k a
        · have hfun : (fun x : Fin n → ℝ ↦ Φ x k) = fun x ↦ MvPolynomial.aeval x (F k) := by
            ext x; simp [Φ, hk]
          have hlin : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
              (blockLowerCLE I F a (fun k hk i hi hik ↦ (hF k hk).2.2 i hi hik)
                (hnz_of_Ω a ha) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
              ∑ i : Fin n, (MvPolynomial.aeval a (pderiv i (F k))) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
            ext v; simp [blockLowerCLE, hk]
          rw [hfun, hlin]
          exact hasStrictFDerivAt_aeval (F k) a
      let eI : ↥I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
      let ιI : (Fin I.card → ℝ) →L[ℝ] (Fin n → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun u k ↦ if hk : k ∈ I then u (eI ⟨k, hk⟩) else 0
            map_add' := fun u v ↦ by ext k; by_cases hk : k ∈ I <;> simp [hk]
            map_smul' := fun c u ↦ by ext k; by_cases hk : k ∈ I <;> simp [hk] }
      let U : ↥Z₂ → Set (Fin n → ℝ) := fun a ↦
        ((hΦ_deriv a.1 a.2.2).toOpenPartialHomeomorph Φ).source ∩ Ω
      have hU_open : ∀ a : ↥Z₂, IsOpen (U a) := fun a ↦
        ((hΦ_deriv a.1 a.2.2).toOpenPartialHomeomorph Φ).open_source.inter hΩ_open
      obtain ⟨s, hs_cnt, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
      have hZ₂_sub : Z₂ ⊆ ⋃ a ∈ s, Z₂ ∩ U a := by
        intro x hx
        have hmem : x ∈ ⋃ a : ↥Z₂, U a := Set.mem_iUnion.2
          ⟨⟨x, hx⟩, (hΦ_deriv x hx.2).mem_toOpenPartialHomeomorph_source, hx.2⟩
        rw [← hs_eq] at hmem
        rcases Set.mem_iUnion₂.1 hmem with ⟨a, has, hxa⟩
        exact Set.mem_iUnion₂.2 ⟨a, has, hx, hxa⟩
      have hpiece : ∀ a : ↥Z₂, CoveredByDiff (Z₂ ∩ U a) d := by
        intro a
        let e := (hΦ_deriv a.1 a.2.2).toOpenPartialHomeomorph Φ
        let V : Set (Fin I.card → ℝ) := ιI ⁻¹' (e.target ∩ e.symm ⁻¹' Ω)
        have hdiff : DifferentiableOn ℝ (e.symm ∘ ιI) V := by
          intro u hu
          have htar : ιI u ∈ e.target := hu.1
          have hΩy : e.symm (ιI u) ∈ Ω := hu.2
          have hsymm_diff : DifferentiableAt ℝ e.symm (ιI u) :=
            (e.hasFDerivAt_symm htar (hΦ_deriv (e.symm (ιI u)) hΩy).hasFDerivAt).differentiableAt
          exact (hsymm_diff.comp u ιI.differentiableAt).differentiableWithinAt
        have hsub : Z₂ ∩ U a ⊆ (e.symm ∘ ιI) '' V := by
          intro x ⟨hxZ₂, hxsrc, hxΩ⟩
          let u : Fin I.card → ℝ := fun r ↦ x (eI.symm r).1
          have hΦx : Φ x = ιI u := by
            ext k
            by_cases hk : k ∈ I
            · simp only [Φ, ιI, hk, ↓reduceDIte, ↓reduceIte, LinearMap.coe_toContinuousLinearMap',
                LinearMap.coe_mk, AddHom.coe_mk, u]
              rw [Equiv.symm_apply_apply]
            · simp only [Φ, ιI, hk, ↓reduceDIte, ↓reduceIte, LinearMap.coe_toContinuousLinearMap',
                LinearMap.coe_mk, AddHom.coe_mk]
              exact hxZ₂.1 (F k) (hF k hk).1
          have hex : e x = ιI u := hΦx
          have htar : ιI u ∈ e.target := hex ▸ e.map_source hxsrc
          have hsymm : e.symm (ιI u) = x := by rw [← hex, e.left_inv hxsrc]
          exact ⟨u, ⟨htar, by rw [Set.mem_preimage, hsymm]; exact hxΩ⟩, hsymm⟩
        have hfinI : Module.finrank ℝ (Fin I.card → ℝ) ≤ d := by
          rw [Module.finrank_fin_fun]; exact hI_le
        exact (CoveredByDiff.of_differentiableOn hdiff hfinI).mono hsub
      have hcov_s : CoveredByDiff (⋃ a : ↥s, Z₂ ∩ U a.1) d := by
        have : Countable ↥s := hs_cnt.to_subtype
        exact CoveredByDiff.iUnion fun a ↦ hpiece a.1
      refine hcov_s.mono (hZ₂_sub.trans ?_)
      rintro x hx
      rcases Set.mem_iUnion₂.1 hx with ⟨a, has, hxa⟩
      exact Set.mem_iUnion.2 ⟨⟨a, has⟩, hxa⟩
    exact (hcov₁.union hcov₂).mono hcov_split

/-- Clearing denominators for a multivariate polynomial evaluated at a rational tuple `P / Q`. -/
private lemma aeval_div_eq_zero_of_ker {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin m) ℝ) (Q : MvPolynomial (Fin m) ℝ) (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin n) ℝ)
    (hf : MvPolynomial.aeval
      (fun j ↦ algebraMap (MvPolynomial (Fin m) ℝ) (FractionRing (MvPolynomial (Fin m) ℝ)) (P j) /
        algebraMap (MvPolynomial (Fin m) ℝ) (FractionRing (MvPolynomial (Fin m) ℝ)) Q) f = 0)
    (u : Fin m → ℝ) (hu : MvPolynomial.aeval u Q ≠ 0) :
    MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q) f = 0 := by
  classical
  let K := FractionRing (MvPolynomial (Fin m) ℝ)
  let ιK := algebraMap (MvPolynomial (Fin m) ℝ) K
  let D := f.totalDegree
  let g : MvPolynomial (Fin m) ℝ :=
    ∑ s ∈ f.support, C (f.coeff s) * Q ^ (D - s.sum (fun _ e ↦ e)) * ∏ j : Fin n, P j ^ s j
  have hQ_ne_K : ιK Q ≠ 0 := by
    intro h0
    exact hQ (IsFractionRing.injective (MvPolynomial (Fin m) ℝ) K
      (h0.trans (map_zero ιK).symm))
  have hgK : ιK g = (ιK Q) ^ D * MvPolynomial.aeval (fun j ↦ ιK (P j) / ιK Q) f := by
    conv_rhs => rw [aeval_def, eval₂_eq']
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hle : s.sum (fun _ e ↦ e) ≤ D :=
      Finset.le_sup (f := fun t : Fin n →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
    have hsum_fin : ∑ j : Fin n, s j = s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hprod : (∏ j : Fin n, (ιK (P j) / ιK Q) ^ s j) =
        (∏ j : Fin n, ιK (P j) ^ s j) / (ιK Q) ^ (s.sum fun _ e ↦ e) := by
      have h1 : (∏ j : Fin n, (ιK (P j) / ιK Q) ^ s j) =
          (∏ j : Fin n, ιK (P j) ^ s j) / (∏ j : Fin n, (ιK Q) ^ s j) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ div_pow _ _ _
      rw [h1, Finset.prod_pow_eq_pow_sum, hsum_fin]
    rw [hprod, map_mul, map_mul, map_pow, map_prod]
    simp only [map_pow, ιK] at *
    have hC : algebraMap (MvPolynomial (Fin m) ℝ) K (C (f.coeff s)) =
        algebraMap ℝ K (f.coeff s) := by
      change algebraMap (MvPolynomial (Fin m) ℝ) K
        (algebraMap ℝ (MvPolynomial (Fin m) ℝ) (f.coeff s)) = algebraMap ℝ K (f.coeff s)
      rw [← IsScalarTower.algebraMap_apply]
    rw [hC]
    field_simp [hQ_ne_K]
    have hpow : (algebraMap (MvPolynomial (Fin m) ℝ) K Q) ^ (D - s.sum fun _ e ↦ e) *
        (algebraMap (MvPolynomial (Fin m) ℝ) K Q) ^ (s.sum fun _ e ↦ e) =
        (algebraMap (MvPolynomial (Fin m) ℝ) K Q) ^ D := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [← hpow]
    ring
  rw [hf, mul_zero] at hgK
  have hg0 : g = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin m) ℝ) K (hgK.trans (map_zero ιK).symm)
  have hgu : MvPolynomial.aeval u g = (MvPolynomial.aeval u Q) ^ D *
      MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q) f := by
    conv_rhs => arg 2; rw [aeval_def, eval₂_eq']
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hle : s.sum (fun _ e ↦ e) ≤ D :=
      Finset.le_sup (f := fun t : Fin n →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
    have hsum_fin : ∑ j : Fin n, s j = s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hprod : (∏ j : Fin n, (MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q) ^ s j) =
        (∏ j : Fin n, MvPolynomial.aeval u (P j) ^ s j) /
          (MvPolynomial.aeval u Q) ^ (s.sum fun _ e ↦ e) := by
      have h1 : (∏ j : Fin n, (MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q) ^ s j) =
          (∏ j : Fin n, MvPolynomial.aeval u (P j) ^ s j) /
            (∏ j : Fin n, (MvPolynomial.aeval u Q) ^ s j) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ div_pow _ _ _
      rw [h1, Finset.prod_pow_eq_pow_sum, hsum_fin]
    rw [hprod, map_mul, map_mul, map_pow, map_prod, aeval_C]
    simp only [map_pow, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp [hu]
    have hpow : (MvPolynomial.aeval u Q) ^ (D - s.sum fun _ e ↦ e) *
        (MvPolynomial.aeval u Q) ^ (s.sum fun _ e ↦ e) = (MvPolynomial.aeval u Q) ^ D := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [← hpow]
    ring
  rw [hg0, map_zero] at hgu
  exact (mul_eq_zero.1 hgu.symm).resolve_left (pow_ne_zero D hu)

/-- **Closure of a real rational image**: the closure of the image of `{u | aeval u Q ≠ 0}` under
`u ↦ (aeval u (P j) / aeval u Q)_j : (Fin m → ℝ) → (Fin n → ℝ)` is covered by countably many
images of differentiable maps from `Fin m → ℝ`. -/
theorem coveredByDiff_closure_real_rational_image {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin m) ℝ) (Q : MvPolynomial (Fin m) ℝ) :
    CoveredByDiff
      (closure ((fun u : Fin m → ℝ ↦
          fun j : Fin n ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q) ''
        { u : Fin m → ℝ | MvPolynomial.aeval u Q ≠ 0 })) m := by
  by_cases hQ : Q = 0
  · subst hQ
    have hempty :
        { u : Fin m → ℝ | MvPolynomial.aeval u (0 : MvPolynomial (Fin m) ℝ) ≠ 0 } = ∅ := by
      ext u; simp
    rw [hempty, Set.image_empty, closure_empty]
    exact coveredByDiff_empty _ m
  · let K := FractionRing (MvPolynomial (Fin m) ℝ)
    let ψ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] K :=
      MvPolynomial.aeval (fun j ↦ algebraMap (MvPolynomial (Fin m) ℝ) K (P j) /
        algebraMap (MvPolynomial (Fin m) ℝ) K Q)
    let 𝔭 : Ideal (MvPolynomial (Fin n) ℝ) := RingHom.ker ψ.toRingHom
    have : 𝔭.IsPrime := RingHom.ker_isPrime _
    let φ : (MvPolynomial (Fin n) ℝ ⧸ 𝔭) →ₐ[ℝ] K :=
      Ideal.Quotient.liftₐ 𝔭 ψ (fun _ h ↦ h)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq]
      change ψ (a - b) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    have htr1 : Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ 𝔭) ≤ Algebra.trdeg ℝ K :=
      trdeg_le_of_injective φ hφ_inj
    have htr_alg : Algebra.trdeg (MvPolynomial (Fin m) ℝ) K = 0 := by
      have : Algebra.IsAlgebraic (MvPolynomial (Fin m) ℝ) K :=
        IsLocalization.isAlgebraic (S := K) (nonZeroDivisors (MvPolynomial (Fin m) ℝ))
      exact trdeg_eq_zero
    have htrK : Algebra.trdeg ℝ K = (m : Cardinal) := by
      have hadd := trdeg_add_eq (A := K) ℝ (MvPolynomial (Fin m) ℝ)
      rw [htr_alg, add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
        Cardinal.mk_fintype, Fintype.card_fin] at hadd
      exact hadd.symm
    have hsub : ((fun u : Fin m → ℝ ↦
          fun j : Fin n ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q) ''
        { u : Fin m → ℝ | MvPolynomial.aeval u Q ≠ 0 }) ⊆ polyZeroLocus 𝔭 := by
      rintro _ ⟨u, hu, rfl⟩ f hf
      exact aeval_div_eq_zero_of_ker P Q hQ f hf u hu
    have hcl : closure _ ⊆ polyZeroLocus 𝔭 :=
      closure_minimal hsub (isClosed_polyZeroLocus 𝔭)
    exact (coveredByDiff_polyZeroLocus_of_trdeg_le m 𝔭 (htr1.trans_eq htrK)).mono hcl

/-- Transfer of `coveredByDiff_closure_real_rational_image` across any continuous linear equivalence
`(Fin n → ℝ) ≃L[ℝ] E`. -/
theorem coveredByDiff_closure_real_rational_image_equiv {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] E)
    (P : Fin n → MvPolynomial (Fin m) ℝ) (Q : MvPolynomial (Fin m) ℝ) :
    CoveredByDiff
      (closure ((fun u : Fin m → ℝ ↦
          e (fun j : Fin n ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q)) ''
        { u : Fin m → ℝ | MvPolynomial.aeval u Q ≠ 0 })) m := by
  let S : Set (Fin n → ℝ) := (fun u : Fin m → ℝ ↦
    fun j : Fin n ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q) ''
    { u : Fin m → ℝ | MvPolynomial.aeval u Q ≠ 0 }
  have himg : ((fun u : Fin m → ℝ ↦
      e (fun j : Fin n ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q)) ''
      { u : Fin m → ℝ | MvPolynomial.aeval u Q ≠ 0 }) = e.toHomeomorph '' S := by
    ext y; simp [S]
  rw [himg, ← e.toHomeomorph.image_closure S]
  exact (coveredByDiff_closure_real_rational_image P Q).image_continuousLinearMap
    e.toContinuousLinearMap

end PolyZeroLocus

end AlgebraicGeometry

end
