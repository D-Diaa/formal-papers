/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Intersection Algebra of Two Ideals

For a commutative semiring `R` and ideals `I, J : Ideal R`, the **intersection algebra**
`ℬ_R(I, J) = ⨁_{r, s ∈ ℕ} (I ^ r ⊓ J ^ s) U ^ r V ^ s` is realized as an `R`-subalgebra of
`MvPolynomial (Fin 2) R` (`U = MvPolynomial.X 0`, `V = MvPolynomial.X 1`), following Fields (2002),
Malec (2014), Enescu–Malec (2014), and Enescu–Spiroff (2018).

## Main declarations

* `PaperLib.Ideal.intersectionAlgebra`, `PaperLib.Ideal.intersectionAlgebra_def`,
  `PaperLib.Ideal.mem_intersectionAlgebra_iff`,
  `PaperLib.Ideal.mem_intersectionAlgebra_iff_support`,
  `PaperLib.Ideal.monomial_mem_intersectionAlgebra_iff`,
  `PaperLib.Ideal.C_mem_intersectionAlgebra`,
  `PaperLib.Ideal.intersectionAlgebra_algebraMap_apply`,
  `PaperLib.Ideal.intersectionAlgebra_as_sum_support`.
* `PaperLib.Ideal.intersectionAlgebraPiece`,
  `PaperLib.Ideal.mem_intersectionAlgebraPiece_iff`,
  `PaperLib.Ideal.intersectionAlgebraPieceEquiv`,
  `PaperLib.Ideal.isInternal_intersectionAlgebraPiece`,
  `PaperLib.Ideal.instGradedAlgebraIntersectionAlgebra`,
  `PaperLib.Ideal.coe_decompose_intersectionAlgebraPiece`.
* `PaperLib.Ideal.intersectionAlgebra_mono`, `PaperLib.Ideal.intersectionAlgebraSymmAlgEquiv`,
  `PaperLib.Ideal.intersectionAlgebra_top_top`, `PaperLib.Ideal.intersectionAlgebraTopTopEquiv`,
  `PaperLib.Ideal.intersectionAlgebra_bot_left`, `PaperLib.Ideal.intersectionAlgebra_bot_right`,
  `PaperLib.Ideal.intersectionAlgebra_bot_bot`, `PaperLib.Ideal.intersectionAlgebraBotBotEquiv`.
* `PaperLib.Ideal.instNontrivialIntersectionAlgebra`,
  `PaperLib.Ideal.nontrivial_intersectionAlgebra_iff`,
  `PaperLib.Ideal.instIsDomainIntersectionAlgebra`,
  `PaperLib.Ideal.isDomain_intersectionAlgebra_iff`,
  `PaperLib.Ideal.instIsReducedIntersectionAlgebra`,
  `PaperLib.Ideal.isReduced_intersectionAlgebra_iff`,
  `PaperLib.Ideal.expChar_intersectionAlgebra`.
* `PaperLib.Ideal.intersectionAlgebraMap`,
  `PaperLib.Ideal.intersectionAlgebraEquivOfRingEquiv`,
  `PaperLib.Ideal.intersectionAlgebraAlgEquivOfAlgEquiv`.
* `PaperLib.Ideal.intersectionAlgebraEvalZeroHom`,
  `PaperLib.Ideal.intersectionAlgebraEvalZeroAlgHom`,
  `PaperLib.Ideal.intersectionAlgebraAugIdeal`,
  `PaperLib.Ideal.mem_intersectionAlgebraAugIdeal_iff`,
  `PaperLib.Ideal.intersectionAlgebraQuotientAugIdealEquiv`,
  `PaperLib.Ideal.isMaximal_intersectionAlgebraAugIdeal`,
  `PaperLib.Ideal.isMaximal_intersectionAlgebraAugIdeal_iff`,
  `PaperLib.Ideal.intersectionAlgebraHomogeneousIdeal`,
  `PaperLib.Ideal.mem_intersectionAlgebraHomogeneousIdeal_iff`,
  `PaperLib.Ideal.intersectionAlgebraQuotientHomogeneousIdealEquiv`,
  `PaperLib.Ideal.isMaximal_intersectionAlgebraHomogeneousIdeal`.

## References

* J. Bruce Fields, *Lengths of Tors Determined by Killing Powers of Ideals in a Local Ring*,
  Journal of Algebra (2002), DOI: 10.1006/jabr.2001.9020.
* Sara Malec, *On the Intersection Algebra of Principal Ideals*,
  Communications in Algebra (2014), DOI: 10.1080/00927872.2013.804528.
* Florian Enescu and Sara Malec, *Intersection algebras for principal monomial ideals in
  polynomial rings*, Journal of Algebra and Its Applications (2014),
  DOI: 10.1142/s021949881550108x.
* Florian Enescu and Sandra Spiroff, *Computing the invariants of intersection algebras of
  principal monomial ideals*, International Journal of Algebra and Computation (2018),
  DOI: 10.1142/s0218196719500036.
-/

public section

open DirectSum

namespace PaperLib.Ideal

private noncomputable abbrev bideg (rs : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2

private lemma bideg_zero_apply (r s : ℕ) : (bideg (r, s)) 0 = r := by simp [bideg]

private lemma bideg_one_apply (r s : ℕ) : (bideg (r, s)) 1 = s := by simp [bideg]

private lemma bideg_eta (d : Fin 2 →₀ ℕ) : bideg (d 0, d 1) = d := by
  ext i; fin_cases i <;> simp [bideg]

private lemma bideg_eq_iff (rs : ℕ × ℕ) (d : Fin 2 →₀ ℕ) : d = bideg rs ↔ (d 0, d 1) = rs :=
  ⟨fun h ↦ by subst h; simp [bideg], fun h ↦ by subst h; exact (bideg_eta d).symm⟩

private lemma bideg_add (rs pq : ℕ × ℕ) : bideg rs + bideg pq = bideg (rs + pq) := by
  ext i; fin_cases i <;> simp [bideg]

/-! ### Core definition and basic API -/

section Core
variable {R : Type*} [CommSemiring R]

/-- The intersection algebra `ℬ_R(I, J) = ⨁_{r, s ∈ ℕ} (I ^ r ⊓ J ^ s) U ^ r V ^ s` of two ideals
`I` and `J` of a commutative semiring `R`, realized inside `MvPolynomial (Fin 2) R`. -/
def intersectionAlgebra (I J : Ideal R) : Subalgebra R (MvPolynomial (Fin 2) R) where
  carrier := {f : MvPolynomial (Fin 2) R | ∀ d : Fin 2 →₀ ℕ, f.coeff d ∈ I ^ d 0 ⊓ J ^ d 1}
  mul_mem' {f g} hf hg d := by
    rw [MvPolynomial.coeff_mul]
    refine Ideal.sum_mem _ fun x hx ↦ ?_
    have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    have h0 : d 0 = x.1 0 + x.2 0 := by rw [← hsum, Finsupp.add_apply]
    have h1 : d 1 = x.1 1 + x.2 1 := by rw [← hsum, Finsupp.add_apply]
    exact ⟨by rw [h0, pow_add]; exact Ideal.mul_mem_mul (hf x.1).1 (hg x.2).1,
      by rw [h1, pow_add]; exact Ideal.mul_mem_mul (hf x.1).2 (hg x.2).2⟩
  add_mem' {f g} hf hg d := by simpa [AddMonoidAlgebra.coeff_add] using add_mem (hf d) (hg d)
  algebraMap_mem' r d := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]; split_ifs with h
    · subst h; simp [Ideal.one_eq_top]
    · exact zero_mem _

/-- Defining carrier identity for `intersectionAlgebra I J`. -/
theorem intersectionAlgebra_def (I J : Ideal R) :
    (intersectionAlgebra I J : Set (MvPolynomial (Fin 2) R)) =
      {f : MvPolynomial (Fin 2) R | ∀ d : Fin 2 →₀ ℕ, f.coeff d ∈ I ^ d 0 ⊓ J ^ d 1} := (rfl)

@[grind =] theorem mem_intersectionAlgebra_iff {I J : Ideal R} {f : MvPolynomial (Fin 2) R} :
    f ∈ intersectionAlgebra I J ↔ ∀ d : Fin 2 →₀ ℕ, f.coeff d ∈ I ^ d 0 ⊓ J ^ d 1 := Iff.rfl

/-- Membership in `intersectionAlgebra I J` depends only on exponents in `f.support`. -/
theorem mem_intersectionAlgebra_iff_support {I J : Ideal R} {f : MvPolynomial (Fin 2) R} :
    f ∈ intersectionAlgebra I J ↔ ∀ d ∈ f.support, f.coeff d ∈ I ^ d 0 ⊓ J ^ d 1 := by
  refine ⟨fun h d _ ↦ h d, fun h d ↦ ?_⟩
  by_cases hd : d ∈ f.support
  · exact h d hd
  · rw [MvPolynomial.notMem_support_iff.mp hd]; exact zero_mem _

/-- A monomial `r U ^ (d 0) V ^ (d 1)` lies in `intersectionAlgebra I J` iff
`r ∈ I ^ d 0 ⊓ J ^ d 1`. -/
@[grind =] theorem monomial_mem_intersectionAlgebra_iff {I J : Ideal R}
    {d : Fin 2 →₀ ℕ} {r : R} :
    MvPolynomial.monomial d r ∈ intersectionAlgebra I J ↔ r ∈ I ^ d 0 ⊓ J ^ d 1 := by
  classical
  refine ⟨fun h ↦ by simpa [MvPolynomial.coeff_monomial] using h d, fun hr e ↦ ?_⟩
  rw [MvPolynomial.coeff_monomial]; split_ifs with h
  · exact h ▸ hr
  · exact zero_mem _

/-- Every constant polynomial `MvPolynomial.C r` belongs to `intersectionAlgebra I J`. -/
theorem C_mem_intersectionAlgebra (I J : Ideal R) (r : R) :
    MvPolynomial.C r ∈ intersectionAlgebra I J := (intersectionAlgebra I J).algebraMap_mem r

/-- Under `intersectionAlgebra I J ↪ MvPolynomial (Fin 2) R`, `algebraMap` sends `r` to `C r`. -/
theorem intersectionAlgebra_algebraMap_apply (I J : Ideal R) (r : R) :
    (algebraMap R (intersectionAlgebra I J) r : MvPolynomial (Fin 2) R) = MvPolynomial.C r := by
  rw [Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq]

/-- The monomial formed by any single coefficient of `f` lies in `intersectionAlgebra I J`. -/
theorem intersectionAlgebra_monomial_coeff_mem {I J : Ideal R} (f : intersectionAlgebra I J)
    (d : Fin 2 →₀ ℕ) :
    MvPolynomial.monomial d ((f : MvPolynomial (Fin 2) R).coeff d) ∈ intersectionAlgebra I J :=
  monomial_mem_intersectionAlgebra_iff.mpr (f.2 d)

/-- Support decomposition of an element of `intersectionAlgebra I J` into its monomial terms. -/
theorem intersectionAlgebra_as_sum_support {I J : Ideal R} (f : intersectionAlgebra I J) :
    f = ∑ d ∈ (f : MvPolynomial (Fin 2) R).support,
      ⟨MvPolynomial.monomial d ((f : MvPolynomial (Fin 2) R).coeff d),
        intersectionAlgebra_monomial_coeff_mem f d⟩ := by
  ext1; rw [AddSubmonoidClass.coe_finsetSum]; exact (f : MvPolynomial (Fin 2) R).as_sum

/-- The canonical scalar map `algebraMap R (intersectionAlgebra I J)` is injective. -/
theorem intersectionAlgebra_algebraMap_injective (I J : Ideal R) :
    Function.Injective (algebraMap R (intersectionAlgebra I J)) := fun _ _ hrs ↦ by
  have h := congr_arg (fun f : intersectionAlgebra I J ↦
    MvPolynomial.constantCoeff (f : MvPolynomial (Fin 2) R)) hrs
  simpa only [intersectionAlgebra_algebraMap_apply, MvPolynomial.constantCoeff_C] using h

end Core

/-! ### `ℕ × ℕ`-graded structure -/

section Grading
variable {R : Type*} [CommSemiring R]

/-- The `(r, s)`-th bidegree piece of `intersectionAlgebra I J`, supported on
`{Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2}`. -/
def intersectionAlgebraPiece (I J : Ideal R) (rs : ℕ × ℕ) :
    Submodule R (intersectionAlgebra I J) where
  carrier := {f : intersectionAlgebra I J |
    ∀ d : Fin 2 →₀ ℕ, d ≠ Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2 →
      (f : MvPolynomial (Fin 2) R).coeff d = 0}
  add_mem' {f g} hf hg d hd := by
    rw [Subalgebra.coe_add]; simp [AddMonoidAlgebra.coeff_add, hf d hd, hg d hd]
  zero_mem' d _ := by simp
  smul_mem' c {f} hf d hd := by rw [SetLike.val_smul, MvPolynomial.coeff_smul, hf d hd, smul_zero]

theorem intersectionAlgebraPiece_def (I J : Ideal R) (rs : ℕ × ℕ) :
    (intersectionAlgebraPiece I J rs : Set (intersectionAlgebra I J)) =
      {f : intersectionAlgebra I J |
        ∀ d : Fin 2 →₀ ℕ, d ≠ Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2 →
          (f : MvPolynomial (Fin 2) R).coeff d = 0} := (rfl)

@[grind =] theorem mem_intersectionAlgebraPiece_iff {I J : Ideal R} {rs : ℕ × ℕ}
    {f : intersectionAlgebra I J} :
    f ∈ intersectionAlgebraPiece I J rs ↔
      ∀ d : Fin 2 →₀ ℕ, d ≠ Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2 →
        (f : MvPolynomial (Fin 2) R).coeff d = 0 := Iff.rfl

/-- An element lies in `intersectionAlgebraPiece I J rs` iff its ambient support is contained in
`{Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2}`. -/
theorem mem_intersectionAlgebraPiece_iff_support {I J : Ideal R} {rs : ℕ × ℕ}
    {f : intersectionAlgebra I J} :
    f ∈ intersectionAlgebraPiece I J rs ↔
      (f : MvPolynomial (Fin 2) R).support ⊆ {Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2} := by
  rw [Finset.subset_singleton_iff']
  exact ⟨fun hf d hd ↦ by_contra fun hne ↦ MvPolynomial.mem_support_iff.mp hd (hf d hne),
    fun hf d hne ↦ by_contra fun hnz ↦ hne (hf d (MvPolynomial.mem_support_iff.mpr hnz))⟩

/-- An element lies in `intersectionAlgebraPiece I J rs` iff it equals `r U ^ rs.1 V ^ rs.2` for
some `r ∈ I ^ rs.1 ⊓ J ^ rs.2`. -/
theorem mem_intersectionAlgebraPiece_iff_exists {I J : Ideal R} {rs : ℕ × ℕ}
    {f : intersectionAlgebra I J} :
    f ∈ intersectionAlgebraPiece I J rs ↔
      ∃ r ∈ I ^ rs.1 ⊓ J ^ rs.2,
        MvPolynomial.monomial (Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2) r =
          (f : MvPolynomial (Fin 2) R) := by
  classical
  refine ⟨fun hf ↦ ⟨(f : MvPolynomial (Fin 2) R).coeff (bideg rs), ?_, ?_⟩, ?_⟩
  · have h := f.2 (bideg rs); rwa [bideg_zero_apply, bideg_one_apply] at h
  · ext d; rw [MvPolynomial.coeff_monomial]; split_ifs with h
    · exact h ▸ rfl
    · exact (hf d (Ne.symm h)).symm
  · rintro ⟨r, _, hrf⟩ d hne; rw [← hrf, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]

private lemma mem_piece_iff_monomial_coeff {I J : Ideal R} {rs : ℕ × ℕ}
    {f : intersectionAlgebra I J} :
    f ∈ intersectionAlgebraPiece I J rs ↔
      MvPolynomial.monomial (bideg rs) ((f : MvPolynomial (Fin 2) R).coeff (bideg rs)) = f := by
  classical
  refine ⟨fun hf ↦ ?_,
    fun h d hne ↦ by rw [← h, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]⟩
  obtain ⟨r, _, hrf⟩ := mem_intersectionAlgebraPiece_iff_exists.mp hf
  rw [← hrf, MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- Canonical `R`-linear equivalence `(I ^ rs.1 ⊓ J ^ rs.2) ≃ₗ[R] intersectionAlgebraPiece I J rs`
sending `r ↦ r U ^ rs.1 V ^ rs.2`. -/
noncomputable def intersectionAlgebraPieceEquiv (I J : Ideal R) (rs : ℕ × ℕ) :
    (I ^ rs.1 ⊓ J ^ rs.2 : Submodule R R) ≃ₗ[R] intersectionAlgebraPiece I J rs where
  toFun r := ⟨⟨MvPolynomial.monomial (bideg rs) r.1,
    monomial_mem_intersectionAlgebra_iff.mpr
      (by rw [bideg_zero_apply, bideg_one_apply]; exact r.2)⟩,
    mem_intersectionAlgebraPiece_iff_exists.mpr ⟨r.1, r.2, rfl⟩⟩
  invFun f := ⟨(f.1 : MvPolynomial (Fin 2) R).coeff (bideg rs), by
    have h := f.1.2 (bideg rs); rwa [bideg_zero_apply, bideg_one_apply] at h⟩
  left_inv r := by
    classical
    ext1; change (MvPolynomial.monomial _ r.1).coeff _ = r.1
    rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
  right_inv f := by ext1; ext1; exact mem_piece_iff_monomial_coeff.mp f.2
  map_add' r s := by ext1; ext1; exact map_add (MvPolynomial.monomial _) r.1 s.1
  map_smul' c r := by ext1; ext1; exact (MvPolynomial.smul_monomial c).symm

@[simp, grind =] theorem coe_intersectionAlgebraPieceEquiv_apply (I J : Ideal R) (rs : ℕ × ℕ)
    (r : (I ^ rs.1 ⊓ J ^ rs.2 : Submodule R R)) :
    ((intersectionAlgebraPieceEquiv I J rs r : intersectionAlgebra I J) : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2) r.1 := (rfl)

@[simp, grind =] theorem coe_intersectionAlgebraPieceEquiv_symm_apply (I J : Ideal R) (rs : ℕ × ℕ)
    (f : intersectionAlgebraPiece I J rs) :
    ((intersectionAlgebraPieceEquiv I J rs).symm f : R) =
      ((f : intersectionAlgebra I J) : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2) := (rfl)

/-- The bidegree pieces `intersectionAlgebraPiece I J` form a `SetLike.GradedMonoid` indexed by
`ℕ × ℕ`. -/
instance instGradedMonoidIntersectionAlgebraPiece (I J : Ideal R) :
    SetLike.GradedMonoid (intersectionAlgebraPiece I J) where
  one_mem := mem_intersectionAlgebraPiece_iff_exists.mpr ⟨1, by simp [Ideal.one_eq_top], by simp⟩
  mul_mem rs pq f g hf hg := by
    obtain ⟨a, ha, haf⟩ := mem_intersectionAlgebraPiece_iff_exists.mp hf
    obtain ⟨b, hb, hbg⟩ := mem_intersectionAlgebraPiece_iff_exists.mp hg
    exact mem_intersectionAlgebraPiece_iff_exists.mpr ⟨a * b,
      ⟨by rw [Prod.fst_add, pow_add]; exact Ideal.mul_mem_mul ha.1 hb.1,
       by rw [Prod.snd_add, pow_add]; exact Ideal.mul_mem_mul ha.2 hb.2⟩,
      by rw [Subalgebra.coe_mul, ← haf, ← hbg, MvPolynomial.monomial_mul_monomial, bideg_add]⟩

private noncomputable def pieceComp (I J : Ideal R) (rs : ℕ × ℕ)
    (f : intersectionAlgebra I J) : intersectionAlgebraPiece I J rs :=
  ⟨⟨MvPolynomial.monomial (bideg rs) ((f : MvPolynomial (Fin 2) R).coeff (bideg rs)),
    intersectionAlgebra_monomial_coeff_mem f _⟩,
    mem_intersectionAlgebraPiece_iff_exists.mpr ⟨_, by
      have h := f.2 (bideg rs); rwa [bideg_zero_apply, bideg_one_apply] at h, rfl⟩⟩

private noncomputable def decomposeAux (I J : Ideal R) (f : intersectionAlgebra I J) :
    ⨁ rs : ℕ × ℕ, intersectionAlgebraPiece I J rs :=
  ∑ d ∈ (f : MvPolynomial (Fin 2) R).support,
    DirectSum.of (fun rs ↦ intersectionAlgebraPiece I J rs) (d 0, d 1)
      (pieceComp I J (d 0, d 1) f)

private lemma decomposeAux_apply (I J : Ideal R) (f : intersectionAlgebra I J) (rs : ℕ × ℕ) :
    decomposeAux I J f rs = pieceComp I J rs f := by
  classical
  rw [decomposeAux, DFinsupp.finsetSum_apply]; simp_rw [DirectSum.of_apply]
  have hsingle : ∀ d : Fin 2 →₀ ℕ,
      (if h : (d 0, d 1) = rs then h ▸ pieceComp I J (d 0, d 1) f else 0) =
        if d = bideg rs then pieceComp I J rs f else 0 := fun d ↦ by
    by_cases h : (d 0, d 1) = rs
    · rw [dite_eq_left h, ite_eq_left ((bideg_eq_iff rs d).mpr h)]; cases h; rfl
    · rw [dite_eq_right h, ite_eq_right fun heq ↦ h ((bideg_eq_iff rs d).mp heq)]
  simp_rw [hsingle, Finset.sum_ite_eq']; split_ifs with hmem
  · rfl
  · ext1; ext1; simp [pieceComp, MvPolynomial.notMem_support_iff.mp hmem]

private lemma coe_decomposeAux (I J : Ideal R) (f : intersectionAlgebra I J) :
    DirectSum.coeAddMonoidHom (fun rs ↦ intersectionAlgebraPiece I J rs) (decomposeAux I J f) =
      f := by
  rw [decomposeAux, map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]
  ext1; rw [AddSubmonoidClass.coe_finsetSum]
  conv_rhs => rw [(f : MvPolynomial (Fin 2) R).as_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp only [pieceComp, bideg_eta]

private lemma decomposeAux_coe (I J : Ideal R)
    (x : ⨁ rs : ℕ × ℕ, intersectionAlgebraPiece I J rs) :
    decomposeAux I J (DirectSum.coeAddMonoidHom (fun rs ↦ intersectionAlgebraPiece I J rs) x) =
      x := by
  ext rs : 1; rw [decomposeAux_apply]
  induction x using DirectSum.induction_on with
  | zero => ext1; ext1; simp [pieceComp]
  | of pq y =>
    rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_apply]; split_ifs with h
    · subst h; exact Subtype.ext (Subtype.ext (mem_piece_iff_monomial_coeff.mp y.2))
    · ext1; ext1
      have hne : bideg rs ≠ bideg pq := fun heq ↦ h <| Prod.ext
        (by simpa [bideg] using congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) heq.symm)
        (by simpa [bideg] using congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) heq.symm)
      simp [pieceComp, mem_intersectionAlgebraPiece_iff.mp y.2 _ hne]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, ← hx, ← hy]
    ext1; ext1; simp [pieceComp, AddMonoidAlgebra.coeff_add, map_add]

/-- `intersectionAlgebra I J` is the internal `ℕ × ℕ`-graded direct sum of its
bidegree pieces. -/
theorem isInternal_intersectionAlgebraPiece (I J : Ideal R) :
    DirectSum.IsInternal (intersectionAlgebraPiece I J) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨decomposeAux I J, decomposeAux_coe I J, coe_decomposeAux I J⟩

/-- The canonical `ℕ × ℕ`-graded algebra structure on `intersectionAlgebra I J`. -/
noncomputable instance instGradedAlgebraIntersectionAlgebra (I J : Ideal R) :
    GradedAlgebra (intersectionAlgebraPiece I J) :=
  (isInternal_intersectionAlgebraPiece I J).gradedAlgebra

/-- The `(r, s)`-th homogeneous component of `f` is the monomial
`f.coeff (single 0 r + single 1 s) • U ^ r V ^ s`. -/
@[simp] theorem coe_decompose_intersectionAlgebraPiece {I J : Ideal R}
    (f : intersectionAlgebra I J) (rs : ℕ × ℕ) :
    ((DirectSum.decompose (intersectionAlgebraPiece I J) f rs : intersectionAlgebra I J) :
        MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2)
        ((f : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2)) := by
  have h : DirectSum.decompose (intersectionAlgebraPiece I J) f = decomposeAux I J f :=
    (isInternal_intersectionAlgebraPiece I J).1 <| by
      rw [coe_decomposeAux]
      exact (DirectSum.decompose (intersectionAlgebraPiece I J)).symm_apply_apply f
  rw [h, decomposeAux_apply]; rfl

end Grading

/-! ### Monotonicity, symmetry, boundary cases, permanence, and `ExpChar` -/

section SymmetryBoundaryPermanence
variable {R : Type*} [CommSemiring R]

/-- Ideal inclusions induce inclusion of intersection algebras inside `MvPolynomial (Fin 2) R`. -/
theorem intersectionAlgebra_mono {I₁ I₂ J₁ J₂ : Ideal R} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    intersectionAlgebra I₁ J₁ ≤ intersectionAlgebra I₂ J₂ := fun _ hf d ↦
  ⟨Ideal.pow_right_mono hI (d 0) (hf d).1, Ideal.pow_right_mono hJ (d 1) (hf d).2⟩

private lemma swap_comp_swap :
    (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
  ext i; fin_cases i <;> decide

private lemma rename_swap_mem_intersectionAlgebra {I J : Ideal R} (f : intersectionAlgebra I J) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f : MvPolynomial (Fin 2) R) ∈
      intersectionAlgebra J I := fun d ↦ by
  have hinv : (d.mapDomain (Equiv.swap (0 : Fin 2) 1)).mapDomain (Equiv.swap 0 1) = d := by
    rw [← Finsupp.mapDomain_comp, swap_comp_swap, Finsupp.mapDomain_id]
  have hcoeff :
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f : MvPolynomial (Fin 2) R)).coeff d =
        (f : MvPolynomial (Fin 2) R).coeff (d.mapDomain (Equiv.swap (0 : Fin 2) 1)) := by
    conv_lhs => rw [← hinv]
    exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective _ _
  have h0 : d.mapDomain (Equiv.swap (0 : Fin 2) 1) 0 = d 1 := by
    simpa only [Equiv.swap_apply_right] using
      Finsupp.mapDomain_apply_of_injective (Equiv.swap (0 : Fin 2) 1).injective d 1
  have h1 : d.mapDomain (Equiv.swap (0 : Fin 2) 1) 1 = d 0 := by
    simpa only [Equiv.swap_apply_left] using
      Finsupp.mapDomain_apply_of_injective (Equiv.swap (0 : Fin 2) 1).injective d 0
  rw [hcoeff]; have hmem := f.2 (d.mapDomain (Equiv.swap (0 : Fin 2) 1))
  rw [h0, h1] at hmem; exact ⟨hmem.2, hmem.1⟩

/-- Symmetry `R`-algebra isomorphism `intersectionAlgebra I J ≃ₐ[R] intersectionAlgebra J I`
induced by swapping `U ↔ V` via `MvPolynomial.rename (Equiv.swap 0 1)`. -/
noncomputable def intersectionAlgebraSymmAlgEquiv (I J : Ideal R) :
    intersectionAlgebra I J ≃ₐ[R] intersectionAlgebra J I where
  toFun f := ⟨MvPolynomial.rename (Equiv.swap 0 1) f.1, rename_swap_mem_intersectionAlgebra f⟩
  invFun g := ⟨MvPolynomial.rename (Equiv.swap 0 1) g.1, rename_swap_mem_intersectionAlgebra g⟩
  left_inv f := Subtype.ext <| by
    change MvPolynomial.rename _ (MvPolynomial.rename _ f.1) = f.1
    rw [MvPolynomial.rename_rename, swap_comp_swap, MvPolynomial.rename_id_apply]
  right_inv g := Subtype.ext <| by
    change MvPolynomial.rename _ (MvPolynomial.rename _ g.1) = g.1
    rw [MvPolynomial.rename_rename, swap_comp_swap, MvPolynomial.rename_id_apply]
  map_mul' f g := Subtype.ext (map_mul (MvPolynomial.rename (Equiv.swap 0 1)) f.1 g.1)
  map_add' f g := Subtype.ext (map_add (MvPolynomial.rename (Equiv.swap 0 1)) f.1 g.1)
  commutes' r := Subtype.ext <| by
    simp only [intersectionAlgebra_algebraMap_apply, MvPolynomial.rename_C]

@[simp, grind =] theorem coe_intersectionAlgebraSymmAlgEquiv_apply (I J : Ideal R)
    (f : intersectionAlgebra I J) :
    (intersectionAlgebraSymmAlgEquiv I J f : MvPolynomial (Fin 2) R) =
      MvPolynomial.rename (Equiv.swap 0 1) (f : MvPolynomial (Fin 2) R) := (rfl)

@[grind =] theorem coe_intersectionAlgebraSymmAlgEquiv_symm_apply (I J : Ideal R)
    (g : intersectionAlgebra J I) :
    ((intersectionAlgebraSymmAlgEquiv I J).symm g : MvPolynomial (Fin 2) R) =
      MvPolynomial.rename (Equiv.swap 0 1) (g : MvPolynomial (Fin 2) R) := (rfl)

@[simp] theorem intersectionAlgebraSymmAlgEquiv_symm (I J : Ideal R) :
    (intersectionAlgebraSymmAlgEquiv I J).symm = intersectionAlgebraSymmAlgEquiv J I := (rfl)

/-- The intersection algebra of `(⊤, ⊤)` is the full polynomial algebra `⊤`. -/
@[simp] theorem intersectionAlgebra_top_top : intersectionAlgebra (⊤ : Ideal R) ⊤ = ⊤ := by
  ext f; simp only [mem_intersectionAlgebra_iff, Algebra.mem_top, iff_true]
  intro d; rw [← Ideal.one_eq_top, one_pow, one_pow, Ideal.one_eq_top, inf_idem]
  exact Submodule.mem_top

variable (R) in
/-- Canonical isomorphism `(intersectionAlgebra (⊤ : Ideal R) ⊤) ≃ₐ[R] MvPolynomial (Fin 2) R`. -/
noncomputable def intersectionAlgebraTopTopEquiv :
    (intersectionAlgebra (⊤ : Ideal R) ⊤) ≃ₐ[R] MvPolynomial (Fin 2) R where
  toFun f := (f : MvPolynomial (Fin 2) R)
  invFun p := ⟨p, (intersectionAlgebra_top_top (R := R)).symm ▸ Algebra.mem_top⟩
  left_inv f := Subtype.ext (rfl : (f : MvPolynomial (Fin 2) R) = f)
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp, grind =] theorem intersectionAlgebraTopTopEquiv_apply
    (f : intersectionAlgebra (⊤ : Ideal R) ⊤) :
    intersectionAlgebraTopTopEquiv R f = (f : MvPolynomial (Fin 2) R) := (rfl)

@[simp, grind =]
theorem coe_intersectionAlgebraTopTopEquiv_symm_apply (p : MvPolynomial (Fin 2) R) :
    ((intersectionAlgebraTopTopEquiv R).symm p : MvPolynomial (Fin 2) R) = p := (rfl)

/-- Membership in `intersectionAlgebra (⊥ : Ideal R) J`: coefficients with `d 0 ≠ 0` vanish and
coefficients at `Finsupp.single 1 n` lie in `J ^ n`. -/
theorem intersectionAlgebra_bot_left (J : Ideal R) (f : MvPolynomial (Fin 2) R) :
    f ∈ intersectionAlgebra (⊥ : Ideal R) J ↔
      (∀ d : Fin 2 →₀ ℕ, d 0 ≠ 0 → f.coeff d = 0) ∧
        ∀ n : ℕ, f.coeff (Finsupp.single 1 n) ∈ J ^ n := by
  refine ⟨fun hf ↦ ⟨fun d hd0 ↦ ?_, fun n ↦ by simpa using (hf (Finsupp.single 1 n)).2⟩,
    fun ⟨hvan, hJ⟩ d ↦ ?_⟩
  · have hmem := (hf d).1; rw [Ideal.zero_eq_bot.symm, zero_pow hd0] at hmem
    exact Ideal.mem_bot.mp hmem
  · by_cases hd0 : d 0 = 0
    · refine ⟨by rw [hd0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, ?_⟩
      have hd : Finsupp.single (1 : Fin 2) (d 1) = d := by ext i; fin_cases i <;> simp [hd0]
      have h := hJ (d 1); rwa [hd] at h
    · rw [hvan d hd0]; exact zero_mem _

/-- Membership in `intersectionAlgebra I (⊥ : Ideal R)`: coefficients with `d 1 ≠ 0` vanish and
coefficients at `Finsupp.single 0 n` lie in `I ^ n`. -/
theorem intersectionAlgebra_bot_right (I : Ideal R) (f : MvPolynomial (Fin 2) R) :
    f ∈ intersectionAlgebra I ⊥ ↔
      (∀ d : Fin 2 →₀ ℕ, d 1 ≠ 0 → f.coeff d = 0) ∧
        ∀ n : ℕ, f.coeff (Finsupp.single 0 n) ∈ I ^ n := by
  refine ⟨fun hf ↦ ⟨fun d hd1 ↦ ?_, fun n ↦ by simpa using (hf (Finsupp.single 0 n)).1⟩,
    fun ⟨hvan, hI⟩ d ↦ ?_⟩
  · have hmem := (hf d).2; rw [Ideal.zero_eq_bot.symm, zero_pow hd1] at hmem
    exact Ideal.mem_bot.mp hmem
  · by_cases hd1 : d 1 = 0
    · refine ⟨?_, by rw [hd1, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
      have hd : Finsupp.single (0 : Fin 2) (d 0) = d := by ext i; fin_cases i <;> simp [hd1]
      have h := hI (d 0); rwa [hd] at h
    · rw [hvan d hd1]; exact zero_mem _

private lemma coeff_eq_zero_of_mem_bot_bot {f : intersectionAlgebra (⊥ : Ideal R) ⊥}
    {d : Fin 2 →₀ ℕ} (hd : d ≠ 0) : (f : MvPolynomial (Fin 2) R).coeff d = 0 := by
  by_cases h0 : d 0 ≠ 0
  · exact ((intersectionAlgebra_bot_left (⊥ : Ideal R) f.1).mp f.2).1 d h0
  · push Not at h0
    have h1 : d 1 ≠ 0 := fun h1 ↦ hd (by rw [← bideg_eta d, h0, h1]; simp [bideg])
    exact ((intersectionAlgebra_bot_right (⊥ : Ideal R) f.1).mp f.2).1 d h1

/-- The intersection algebra of `(⊥, ⊥)` is the bottom scalar subalgebra `⊥`. -/
@[simp] theorem intersectionAlgebra_bot_bot : intersectionAlgebra (⊥ : Ideal R) ⊥ = ⊥ := by
  refine le_antisymm (fun f hf ↦ Algebra.mem_bot.mpr ⟨f.coeff 0, ?_⟩) bot_le
  ext d; rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]; split_ifs with hd
  · subst hd; rfl
  · exact (coeff_eq_zero_of_mem_bot_bot (f := ⟨f, hf⟩) (Ne.symm hd)).symm

variable (R) in
/-- Canonical `R`-algebra isomorphism `(intersectionAlgebra (⊥ : Ideal R) ⊥) ≃ₐ[R] R`. -/
noncomputable def intersectionAlgebraBotBotEquiv :
    (intersectionAlgebra (⊥ : Ideal R) ⊥) ≃ₐ[R] R where
  toFun f := (f : MvPolynomial (Fin 2) R).coeff 0
  invFun r := algebraMap R (intersectionAlgebra (⊥ : Ideal R) ⊥) r
  left_inv f := Subtype.ext <| by
    ext d; change (algebraMap R (MvPolynomial (Fin 2) R) _).coeff d = _
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]; split_ifs with hd
    · subst hd; rfl
    · exact (coeff_eq_zero_of_mem_bot_bot (Ne.symm hd)).symm
  right_inv r := by
    change MvPolynomial.constantCoeff (algebraMap R (MvPolynomial (Fin 2) R) r) = r
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C]
  map_mul' f g := by
    rw [Subalgebra.coe_mul, ← MvPolynomial.constantCoeff_eq, map_mul,
      MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq]
  map_add' f g := by rw [Subalgebra.coe_add]; simp [AddMonoidAlgebra.coeff_add]
  commutes' r := by
    rw [← MvPolynomial.constantCoeff_eq, intersectionAlgebra_algebraMap_apply,
      MvPolynomial.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]

@[simp, grind =] theorem intersectionAlgebraBotBotEquiv_apply
    (f : intersectionAlgebra (⊥ : Ideal R) ⊥) :
    intersectionAlgebraBotBotEquiv R f = (f : MvPolynomial (Fin 2) R).coeff 0 := (rfl)

@[simp, grind =] theorem intersectionAlgebraBotBotEquiv_symm_apply (r : R) :
    (intersectionAlgebraBotBotEquiv R).symm r =
      algebraMap R (intersectionAlgebra (⊥ : Ideal R) ⊥) r := (rfl)

/-- Over a nontrivial commutative semiring `R`, `intersectionAlgebra I J` is nontrivial. -/
instance instNontrivialIntersectionAlgebra [Nontrivial R] (I J : Ideal R) :
    Nontrivial (intersectionAlgebra I J) :=
  (intersectionAlgebra_algebraMap_injective I J).nontrivial

/-- `intersectionAlgebra I J` is nontrivial iff the base semiring `R` is nontrivial. -/
theorem nontrivial_intersectionAlgebra_iff (I J : Ideal R) :
    Nontrivial (intersectionAlgebra I J) ↔ Nontrivial R :=
  ⟨fun _ ↦ ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := intersectionAlgebra I J) <| by
    rw [← map_zero (algebraMap R (intersectionAlgebra I J)),
      ← map_one (algebraMap R (intersectionAlgebra I J)), h01]⟩⟩, fun _ ↦ inferInstance⟩

private lemma isCancelMulZero_of_injective {A B : Type*} [Semiring A] [Semiring B]
    [IsCancelMulZero B] (φ : A →+* B) (hφ : Function.Injective φ) : IsCancelMulZero A where
  mul_left_cancel_of_ne_zero {a} ha b c h := hφ <| mul_left_cancel₀
    (fun h0 ↦ ha (hφ (h0.trans (map_zero φ).symm)))
    (by rw [← map_mul, ← map_mul]; exact congr_arg φ h)
  mul_right_cancel_of_ne_zero {a} ha b c h := hφ <| mul_right_cancel₀
    (fun h0 ↦ ha (hφ (h0.trans (map_zero φ).symm)))
    (by rw [← map_mul, ← map_mul]; exact congr_arg φ h)

/-- Over a cancellative domain `R`, `intersectionAlgebra I J` is a domain. -/
instance instIsDomainIntersectionAlgebra [IsCancelAdd R] [IsDomain R] (I J : Ideal R) :
    IsDomain (intersectionAlgebra I J) :=
  let _ : IsCancelMulZero (intersectionAlgebra I J) :=
    isCancelMulZero_of_injective (intersectionAlgebra I J).val.toRingHom Subtype.val_injective
  {}

/-- Over an additively cancellative commutative semiring `R`, `intersectionAlgebra I J` is a
domain iff `R` is a domain. -/
theorem isDomain_intersectionAlgebra_iff [IsCancelAdd R] (I J : Ideal R) :
    IsDomain (intersectionAlgebra I J) ↔ IsDomain R :=
  ⟨fun _ ↦
    let _ : Nontrivial R := (nontrivial_intersectionAlgebra_iff I J).mp inferInstance
    let _ : IsCancelMulZero R := isCancelMulZero_of_injective
      (algebraMap R (intersectionAlgebra I J)) (intersectionAlgebra_algebraMap_injective I J)
    {}, fun _ ↦ inferInstance⟩

/-- Exponential characteristic passes from `R` to `intersectionAlgebra I J`. -/
theorem expChar_intersectionAlgebra (I J : Ideal R) (p : ℕ) [ExpChar R p] :
    ExpChar (intersectionAlgebra I J) p :=
  expChar_of_injective_algebraMap (intersectionAlgebra_algebraMap_injective I J) p

end SymmetryBoundaryPermanence

section ReducedPermanence
variable {R : Type*} [CommRing R]

/-- Over a reduced commutative ring `R`, `intersectionAlgebra I J` is reduced. -/
instance instIsReducedIntersectionAlgebra [IsReduced R] (I J : Ideal R) :
    IsReduced (intersectionAlgebra I J) :=
  ⟨fun _ ⟨n, hn⟩ ↦ Subtype.ext <| IsReduced.eq_zero _
    ⟨n, by rw [← Subalgebra.coe_pow, hn, ZeroMemClass.coe_zero]⟩⟩

/-- `intersectionAlgebra I J` is reduced iff the base ring `R` is reduced. -/
theorem isReduced_intersectionAlgebra_iff (I J : Ideal R) :
    IsReduced (intersectionAlgebra I J) ↔ IsReduced R := by
  refine ⟨fun h ↦ ⟨fun r ⟨n, hrn⟩ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hpow : (algebraMap R (intersectionAlgebra I J) r) ^ n = 0 := by rw [← map_pow, hrn, map_zero]
  exact intersectionAlgebra_algebraMap_injective I J
    ((h.eq_zero _ ⟨n, hpow⟩).trans (map_zero _).symm)

end ReducedPermanence

/-! ### Functoriality along ring and algebra homomorphisms -/

section Functoriality
variable {R S : Type*} [CommSemiring R] [CommSemiring S] {I J : Ideal R} {I' J' : Ideal S}

private lemma map_pow_mem_of_map_le (f : R →+* S) (hI : I.map f ≤ I') {n : ℕ} {a : R}
    (ha : a ∈ I ^ n) : f a ∈ I' ^ n :=
  (Ideal.map_pow f I n ▸ Ideal.pow_right_mono hI n) (Ideal.mem_map_of_mem f ha)

/-- Coefficientwise mapping along `f : R →+* S` carries `intersectionAlgebra I J` into
`intersectionAlgebra I' J'` whenever `I.map f ≤ I'` and `J.map f ≤ J'`. -/
theorem map_mem_intersectionAlgebra (f : R →+* S) (hI : I.map f ≤ I') (hJ : J.map f ≤ J')
    (p : intersectionAlgebra I J) :
    MvPolynomial.map f (p : MvPolynomial (Fin 2) R) ∈ intersectionAlgebra I' J' := fun d ↦ by
  rw [MvPolynomial.coeff_map]
  exact ⟨map_pow_mem_of_map_le f hI (p.2 d).1, map_pow_mem_of_map_le f hJ (p.2 d).2⟩

/-- Ring homomorphism `intersectionAlgebra I J →+* intersectionAlgebra I' J'` induced by
`f : R →+* S` with `I.map f ≤ I'` and `J.map f ≤ J'`. -/
noncomputable def intersectionAlgebraMap (f : R →+* S) (hI : I.map f ≤ I') (hJ : J.map f ≤ J') :
    intersectionAlgebra I J →+* intersectionAlgebra I' J' :=
  ((MvPolynomial.map f).comp (intersectionAlgebra I J).val.toRingHom).codRestrict
    (intersectionAlgebra I' J').toSubsemiring (map_mem_intersectionAlgebra f hI hJ)

theorem intersectionAlgebraMap_def (f : R →+* S) (hI : I.map f ≤ I') (hJ : J.map f ≤ J') :
    intersectionAlgebraMap f hI hJ =
      ((MvPolynomial.map f).comp (intersectionAlgebra I J).val.toRingHom).codRestrict
        (intersectionAlgebra I' J').toSubsemiring (map_mem_intersectionAlgebra f hI hJ) := (rfl)

@[simp, grind =] theorem coe_intersectionAlgebraMap_apply (f : R →+* S) (hI : I.map f ≤ I')
    (hJ : J.map f ≤ J') (p : intersectionAlgebra I J) :
    (intersectionAlgebraMap f hI hJ p : MvPolynomial (Fin 2) S) =
      MvPolynomial.map f (p : MvPolynomial (Fin 2) R) := (rfl)

@[simp] theorem intersectionAlgebraMap_algebraMap (f : R →+* S) (hI : I.map f ≤ I')
    (hJ : J.map f ≤ J') (r : R) :
    intersectionAlgebraMap f hI hJ (algebraMap R (intersectionAlgebra I J) r) =
      algebraMap S (intersectionAlgebra I' J') (f r) := by
  ext1; rw [coe_intersectionAlgebraMap_apply, intersectionAlgebra_algebraMap_apply,
    intersectionAlgebra_algebraMap_apply, MvPolynomial.map_C]

/-- `intersectionAlgebraMap` preserves every `ℕ × ℕ` bidegree piece. -/
theorem intersectionAlgebraMap_mem_piece (f : R →+* S) (hI : I.map f ≤ I') (hJ : J.map f ≤ J')
    {rs : ℕ × ℕ} {p : intersectionAlgebra I J} (hp : p ∈ intersectionAlgebraPiece I J rs) :
    intersectionAlgebraMap f hI hJ p ∈ intersectionAlgebraPiece I' J' rs := fun d hne ↦ by
  rw [coe_intersectionAlgebraMap_apply, MvPolynomial.coeff_map, hp d hne, map_zero]

/-- Functorial identity law for `intersectionAlgebraMap`. -/
@[simp] theorem intersectionAlgebraMap_id (hI : I.map (RingHom.id R) ≤ I := (Ideal.map_id I).le)
    (hJ : J.map (RingHom.id R) ≤ J := (Ideal.map_id J).le) :
    intersectionAlgebraMap (RingHom.id R) hI hJ = RingHom.id (intersectionAlgebra I J) :=
  RingHom.ext fun _ ↦ Subtype.ext (MvPolynomial.map_id _)

/-- Functorial composition law for `intersectionAlgebraMap`. -/
theorem intersectionAlgebraMap_comp {T : Type*} [CommSemiring T] {I'' J'' : Ideal T}
    (f : R →+* S) (hI : I.map f ≤ I') (hJ : J.map f ≤ J')
    (g : S →+* T) (hI' : I'.map g ≤ I'') (hJ' : J'.map g ≤ J'')
    (hI'' : I.map (g.comp f) ≤ I'' := by
      rw [← Ideal.map_map]; exact (Ideal.map_mono hI).trans hI')
    (hJ'' : J.map (g.comp f) ≤ J'' := by
      rw [← Ideal.map_map]; exact (Ideal.map_mono hJ).trans hJ') :
    (intersectionAlgebraMap g hI' hJ').comp (intersectionAlgebraMap f hI hJ) =
      intersectionAlgebraMap (g.comp f) hI'' hJ'' :=
  RingHom.ext fun _ ↦ Subtype.ext <| by
    rw [RingHom.comp_apply, coe_intersectionAlgebraMap_apply, coe_intersectionAlgebraMap_apply,
      coe_intersectionAlgebraMap_apply, MvPolynomial.map_map]

/-- If `f : R →+* S` is injective, then `intersectionAlgebraMap f hI hJ` is injective. -/
theorem intersectionAlgebraMap_injective {f : R →+* S} (hI : I.map f ≤ I') (hJ : J.map f ≤ J')
    (hf : Function.Injective f) : Function.Injective (intersectionAlgebraMap f hI hJ) :=
  fun _ _ hpq ↦ Subtype.ext (MvPolynomial.map_injective f hf (congr_arg Subtype.val hpq))

private lemma map_symm_le_of_map_eq (e : R ≃+* S) (h : I.map (e : R →+* S) = I') :
    I'.map (e.symm : S →+* R) ≤ I := by
  rw [← h, Ideal.map_map,
    (RingHom.ext e.symm_apply_apply : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R),
    Ideal.map_id]

/-- Ring isomorphism `intersectionAlgebra I J ≃+* intersectionAlgebra I' J'` induced by
`e : R ≃+* S` with `I.map e = I'` and `J.map e = J'`. -/
noncomputable def intersectionAlgebraEquivOfRingEquiv (e : R ≃+* S) (hI : I.map (e : R →+* S) = I')
    (hJ : J.map (e : R →+* S) = J') : intersectionAlgebra I J ≃+* intersectionAlgebra I' J' :=
  RingEquiv.ofRingHom (intersectionAlgebraMap (e : R →+* S) hI.le hJ.le)
    (intersectionAlgebraMap (e.symm : S →+* R) (map_symm_le_of_map_eq e hI)
      (map_symm_le_of_map_eq e hJ))
    (RingHom.ext fun _ ↦ Subtype.ext <| by
      rw [RingHom.comp_apply, coe_intersectionAlgebraMap_apply, coe_intersectionAlgebraMap_apply,
        MvPolynomial.map_map, RingHom.id_apply,
        (RingHom.ext e.apply_symm_apply : (e : R →+* S).comp (e.symm : S →+* R) = RingHom.id S),
        MvPolynomial.map_id])
    (RingHom.ext fun _ ↦ Subtype.ext <| by
      rw [RingHom.comp_apply, coe_intersectionAlgebraMap_apply, coe_intersectionAlgebraMap_apply,
        MvPolynomial.map_map, RingHom.id_apply,
        (RingHom.ext e.symm_apply_apply : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R),
        MvPolynomial.map_id])

theorem intersectionAlgebraEquivOfRingEquiv_def (e : R ≃+* S) (hI : I.map (e : R →+* S) = I')
    (hJ : J.map (e : R →+* S) = J') :
    (intersectionAlgebraEquivOfRingEquiv e hI hJ :
        intersectionAlgebra I J →+* intersectionAlgebra I' J') =
      intersectionAlgebraMap (e : R →+* S) hI.le hJ.le := (rfl)

@[simp, grind =] theorem coe_intersectionAlgebraEquivOfRingEquiv_apply (e : R ≃+* S)
    (hI : I.map (e : R →+* S) = I') (hJ : J.map (e : R →+* S) = J')
    (p : intersectionAlgebra I J) :
    (intersectionAlgebraEquivOfRingEquiv e hI hJ p : MvPolynomial (Fin 2) S) =
      MvPolynomial.map (e : R →+* S) (p : MvPolynomial (Fin 2) R) := (rfl)

@[simp, grind =] theorem coe_intersectionAlgebraEquivOfRingEquiv_symm_apply (e : R ≃+* S)
    (hI : I.map (e : R →+* S) = I') (hJ : J.map (e : R →+* S) = J')
    (q : intersectionAlgebra I' J') :
    ((intersectionAlgebraEquivOfRingEquiv e hI hJ).symm q : MvPolynomial (Fin 2) R) =
      MvPolynomial.map (e.symm : S →+* R) (q : MvPolynomial (Fin 2) S) := (rfl)

@[simp] theorem intersectionAlgebraEquivOfRingEquiv_refl (I J : Ideal R) :
    intersectionAlgebraEquivOfRingEquiv (RingEquiv.refl R) (Ideal.map_id I) (Ideal.map_id J) =
      RingEquiv.refl (intersectionAlgebra I J) :=
  RingEquiv.ext fun _ ↦ Subtype.ext (MvPolynomial.map_id _)

/-- `k`-algebra isomorphism `intersectionAlgebra I J ≃ₐ[k] intersectionAlgebra I' J'` induced by
`e : R ≃ₐ[k] S` sending `(I, J)` to `(I', J')`. -/
noncomputable def intersectionAlgebraAlgEquivOfAlgEquiv {k : Type*} [CommSemiring k]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) (hI : I.map (e.toRingEquiv : R →+* S) = I')
    (hJ : J.map (e.toRingEquiv : R →+* S) = J') :
    intersectionAlgebra I J ≃ₐ[k] intersectionAlgebra I' J' where
  __ := intersectionAlgebraEquivOfRingEquiv e.toRingEquiv hI hJ
  commutes' c := Subtype.ext <| by
    change MvPolynomial.map (e.toRingEquiv : R →+* S)
        (algebraMap k (MvPolynomial (Fin 2) R) c) = algebraMap k (MvPolynomial (Fin 2) S) c
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, MvPolynomial.map_C]
    exact congr_arg MvPolynomial.C (e.commutes c)

@[simp, grind =] theorem coe_intersectionAlgebraAlgEquivOfAlgEquiv_apply {k : Type*}
    [CommSemiring k] [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S)
    (hI : I.map (e.toRingEquiv : R →+* S) = I') (hJ : J.map (e.toRingEquiv : R →+* S) = J')
    (p : intersectionAlgebra I J) :
    (intersectionAlgebraAlgEquivOfAlgEquiv e hI hJ p : MvPolynomial (Fin 2) S) =
      MvPolynomial.map (e.toRingEquiv : R →+* S) (p : MvPolynomial (Fin 2) R) := (rfl)

@[simp, grind =] theorem coe_intersectionAlgebraAlgEquivOfAlgEquiv_symm_apply {k : Type*}
    [CommSemiring k] [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S)
    (hI : I.map (e.toRingEquiv : R →+* S) = I') (hJ : J.map (e.toRingEquiv : R →+* S) = J')
    (q : intersectionAlgebra I' J') :
    ((intersectionAlgebraAlgEquivOfAlgEquiv e hI hJ).symm q : MvPolynomial (Fin 2) R) =
      MvPolynomial.map (e.symm.toRingEquiv : S →+* R) (q : MvPolynomial (Fin 2) S) := (rfl)

end Functoriality

/-! ### Augmentation homomorphism and homogeneous maximal ideals -/

section Augmentation
variable {R : Type*} [CommSemiring R]

/-- Constant-term augmentation ring homomorphism `intersectionAlgebra I J →+* R`. -/
noncomputable def intersectionAlgebraEvalZeroHom (I J : Ideal R) :
    intersectionAlgebra I J →+* R :=
  MvPolynomial.constantCoeff.comp (intersectionAlgebra I J).val.toRingHom

theorem intersectionAlgebraEvalZeroHom_def (I J : Ideal R) :
    intersectionAlgebraEvalZeroHom I J =
      MvPolynomial.constantCoeff.comp (intersectionAlgebra I J).val.toRingHom := (rfl)

@[simp, grind =] theorem intersectionAlgebraEvalZeroHom_apply (I J : Ideal R)
    (f : intersectionAlgebra I J) :
    intersectionAlgebraEvalZeroHom I J f = (f : MvPolynomial (Fin 2) R).coeff 0 := (rfl)

/-- Constant-term augmentation `R`-algebra homomorphism `intersectionAlgebra I J →ₐ[R] R`. -/
noncomputable def intersectionAlgebraEvalZeroAlgHom (I J : Ideal R) :
    intersectionAlgebra I J →ₐ[R] R where
  __ := intersectionAlgebraEvalZeroHom I J
  commutes' r := by
    change MvPolynomial.constantCoeff (algebraMap R (MvPolynomial (Fin 2) R) r) = r
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C]

theorem intersectionAlgebraEvalZeroAlgHom_def (I J : Ideal R) :
    (intersectionAlgebraEvalZeroAlgHom I J).toRingHom = intersectionAlgebraEvalZeroHom I J := (rfl)

@[simp, grind =] theorem intersectionAlgebraEvalZeroAlgHom_apply (I J : Ideal R)
    (f : intersectionAlgebra I J) :
    intersectionAlgebraEvalZeroAlgHom I J f = (f : MvPolynomial (Fin 2) R).coeff 0 := (rfl)

/-- The augmentation homomorphism `intersectionAlgebraEvalZeroHom I J` is surjective. -/
theorem intersectionAlgebraEvalZeroHom_surjective (I J : Ideal R) :
    Function.Surjective (intersectionAlgebraEvalZeroHom I J) := fun r ↦
  ⟨algebraMap R (intersectionAlgebra I J) r, by
    change MvPolynomial.constantCoeff (algebraMap R (MvPolynomial (Fin 2) R) r) = r
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C]⟩

/-- The augmentation ideal of `intersectionAlgebra I J` lying over `𝔪 : Ideal R`, defined as
`𝔪.comap (intersectionAlgebraEvalZeroHom I J)`. -/
noncomputable def intersectionAlgebraAugIdeal (I J 𝔪 : Ideal R) :
    Ideal (intersectionAlgebra I J) := 𝔪.comap (intersectionAlgebraEvalZeroHom I J)

theorem intersectionAlgebraAugIdeal_def (I J 𝔪 : Ideal R) :
    intersectionAlgebraAugIdeal I J 𝔪 = 𝔪.comap (intersectionAlgebraEvalZeroHom I J) := (rfl)

@[simp, grind =] theorem mem_intersectionAlgebraAugIdeal_iff {I J 𝔪 : Ideal R}
    {f : intersectionAlgebra I J} :
    f ∈ intersectionAlgebraAugIdeal I J 𝔪 ↔ (f : MvPolynomial (Fin 2) R).coeff 0 ∈ 𝔪 := Iff.rfl

/-- Pullback augmentation ideals are monotone in `𝔪`. -/
theorem intersectionAlgebraAugIdeal_mono {I J 𝔪₁ 𝔪₂ : Ideal R} (h : 𝔪₁ ≤ 𝔪₂) :
    intersectionAlgebraAugIdeal I J 𝔪₁ ≤ intersectionAlgebraAugIdeal I J 𝔪₂ :=
  Ideal.comap_mono h

end Augmentation

section AugmentationQuotient
variable {R : Type*} [CommRing R]

/-- Canonical ring isomorphism
`(intersectionAlgebra I J ⧸ intersectionAlgebraAugIdeal I J 𝔪) ≃+* (R ⧸ 𝔪)`. -/
noncomputable def intersectionAlgebraQuotientAugIdealEquiv (I J 𝔪 : Ideal R) :
    (intersectionAlgebra I J ⧸ intersectionAlgebraAugIdeal I J 𝔪) ≃+* (R ⧸ 𝔪) :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (intersectionAlgebraAugIdeal I J 𝔪)
      ((Ideal.Quotient.mk 𝔪).comp (intersectionAlgebraEvalZeroHom I J))
      fun _ hf ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr hf)
    (Ideal.Quotient.lift 𝔪
      ((Ideal.Quotient.mk (intersectionAlgebraAugIdeal I J 𝔪)).comp
        (algebraMap R (intersectionAlgebra I J)))
      fun _ hr ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_intersectionAlgebraAugIdeal_iff,
          ← MvPolynomial.constantCoeff_eq, intersectionAlgebra_algebraMap_apply,
          MvPolynomial.constantCoeff_C]
        exact hr)
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun r ↦ by
      change Ideal.Quotient.mk 𝔪
          (MvPolynomial.constantCoeff (algebraMap R (MvPolynomial (Fin 2) R) r)) =
        Ideal.Quotient.mk 𝔪 r
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C])
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun f ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.id_apply]
      rw [Ideal.Quotient.eq, mem_intersectionAlgebraAugIdeal_iff, Subalgebra.coe_sub,
        ← MvPolynomial.constantCoeff_eq, map_sub, intersectionAlgebra_algebraMap_apply,
        MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_eq,
        intersectionAlgebraEvalZeroHom_apply, sub_self]
      exact 𝔪.zero_mem)

@[simp, grind =] theorem intersectionAlgebraQuotientAugIdealEquiv_mk (I J 𝔪 : Ideal R)
    (f : intersectionAlgebra I J) :
    intersectionAlgebraQuotientAugIdealEquiv I J 𝔪
        (Ideal.Quotient.mk (intersectionAlgebraAugIdeal I J 𝔪) f) =
      Ideal.Quotient.mk 𝔪 ((f : MvPolynomial (Fin 2) R).coeff 0) := (rfl)

@[simp, grind =] theorem intersectionAlgebraQuotientAugIdealEquiv_symm_mk (I J 𝔪 : Ideal R)
    (r : R) :
    (intersectionAlgebraQuotientAugIdealEquiv I J 𝔪).symm (Ideal.Quotient.mk 𝔪 r) =
      Ideal.Quotient.mk (intersectionAlgebraAugIdeal I J 𝔪)
        (algebraMap R (intersectionAlgebra I J) r) := (rfl)

/-- `intersectionAlgebraAugIdeal I J 𝔪` is maximal if and only if `𝔪` is maximal in `R`. -/
theorem isMaximal_intersectionAlgebraAugIdeal_iff (I J 𝔪 : Ideal R) :
    (intersectionAlgebraAugIdeal I J 𝔪).IsMaximal ↔ 𝔪.IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact ⟨fun h ↦ (intersectionAlgebraQuotientAugIdealEquiv I J 𝔪).symm.isField h,
    fun h ↦ (intersectionAlgebraQuotientAugIdealEquiv I J 𝔪).isField h⟩

/-- If `𝔪` is a maximal ideal of `R`, then `intersectionAlgebraAugIdeal I J 𝔪` is maximal. -/
theorem isMaximal_intersectionAlgebraAugIdeal (I J 𝔪 : Ideal R) [𝔪.IsMaximal] :
    (intersectionAlgebraAugIdeal I J 𝔪).IsMaximal :=
  (isMaximal_intersectionAlgebraAugIdeal_iff I J 𝔪).mpr inferInstance

end AugmentationQuotient

/-! ### Homogeneous maximal ideal over polynomial rings -/

section HomogeneousIdeal
variable {σ k : Type*}

/-- For `R = MvPolynomial σ k`, the canonical homogeneous ideal of `intersectionAlgebra I J`
obtained by pulling back `RingHom.ker MvPolynomial.constantCoeff`. -/
noncomputable def intersectionAlgebraHomogeneousIdeal [CommSemiring k]
    (I J : Ideal (MvPolynomial σ k)) : Ideal (intersectionAlgebra I J) :=
  intersectionAlgebraAugIdeal I J (RingHom.ker MvPolynomial.constantCoeff)

theorem intersectionAlgebraHomogeneousIdeal_def [CommSemiring k]
    (I J : Ideal (MvPolynomial σ k)) :
    intersectionAlgebraHomogeneousIdeal I J =
      intersectionAlgebraAugIdeal I J (RingHom.ker MvPolynomial.constantCoeff) := (rfl)

@[simp, grind =] theorem mem_intersectionAlgebraHomogeneousIdeal_iff [CommSemiring k]
    {I J : Ideal (MvPolynomial σ k)} {f : intersectionAlgebra I J} :
    f ∈ intersectionAlgebraHomogeneousIdeal I J ↔
      MvPolynomial.constantCoeff ((f : MvPolynomial (Fin 2) (MvPolynomial σ k)).coeff 0) = 0 :=
  Iff.rfl

private lemma double_constantCoeff_algebraMap [CommSemiring k] (c : k) :
    MvPolynomial.constantCoeff (MvPolynomial.constantCoeff
      (algebraMap k (MvPolynomial (Fin 2) (MvPolynomial σ k)) c)) = c := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.constantCoeff_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C]

/-- Local `CommRing` instance on `intersectionAlgebra I J` for `R = MvPolynomial σ k`, helping
typeclass synthesis resolve quotients without deep pending-instance chains. -/
noncomputable local instance instCommRingIntersectionAlgebraMvPoly [CommRing k]
    (I J : Ideal (MvPolynomial σ k)) : CommRing (intersectionAlgebra I J) :=
  Subalgebra.toCommRing (intersectionAlgebra I J)

/-- For `R = MvPolynomial σ k` over a commutative ring `k`, the quotient of
`intersectionAlgebra I J` by `intersectionAlgebraHomogeneousIdeal I J` is `≃ₐ[k] k`. -/
noncomputable def intersectionAlgebraQuotientHomogeneousIdealEquiv [CommRing k]
    (I J : Ideal (MvPolynomial σ k)) :
    (intersectionAlgebra I J ⧸ intersectionAlgebraHomogeneousIdeal I J) ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (intersectionAlgebraHomogeneousIdeal I J)
      { toRingHom := MvPolynomial.constantCoeff.comp (intersectionAlgebraEvalZeroHom I J)
        commutes' := double_constantCoeff_algebraMap } fun _ hf ↦ hf)
    (Algebra.ofId k (intersectionAlgebra I J ⧸ intersectionAlgebraHomogeneousIdeal I J))
    (AlgHom.ext fun c ↦ double_constantCoeff_algebraMap c)
    (AlgHom.ext fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
      change Ideal.Quotient.mk (intersectionAlgebraHomogeneousIdeal I J)
          (algebraMap k (intersectionAlgebra I J)
            (MvPolynomial.constantCoeff ((f : MvPolynomial (Fin 2) (MvPolynomial σ k)).coeff 0))) =
        Ideal.Quotient.mk (intersectionAlgebraHomogeneousIdeal I J) f
      rw [Ideal.Quotient.eq, mem_intersectionAlgebraHomogeneousIdeal_iff, Subalgebra.coe_sub,
        ← MvPolynomial.constantCoeff_eq, map_sub, map_sub]
      change MvPolynomial.constantCoeff (MvPolynomial.constantCoeff
          (algebraMap k (MvPolynomial (Fin 2) (MvPolynomial σ k)) _)) - _ = 0
      rw [double_constantCoeff_algebraMap]
      simp only [MvPolynomial.constantCoeff_eq, sub_self])

@[simp, grind =] theorem intersectionAlgebraQuotientHomogeneousIdealEquiv_mk [CommRing k]
    (I J : Ideal (MvPolynomial σ k)) (f : intersectionAlgebra I J) :
    intersectionAlgebraQuotientHomogeneousIdealEquiv I J
        (Ideal.Quotient.mk (intersectionAlgebraHomogeneousIdeal I J) f) =
      MvPolynomial.constantCoeff ((f : MvPolynomial (Fin 2) (MvPolynomial σ k)).coeff 0) := (rfl)

@[simp, grind =] theorem intersectionAlgebraQuotientHomogeneousIdealEquiv_symm_apply [CommRing k]
    (I J : Ideal (MvPolynomial σ k)) (c : k) :
    (intersectionAlgebraQuotientHomogeneousIdealEquiv I J).symm c =
      algebraMap k (intersectionAlgebra I J ⧸ intersectionAlgebraHomogeneousIdeal I J) c := (rfl)

/-- Over a field `k`, `intersectionAlgebraHomogeneousIdeal I J` is a maximal ideal of
`intersectionAlgebra I J`. -/
theorem isMaximal_intersectionAlgebraHomogeneousIdeal [Field k]
    (I J : Ideal (MvPolynomial σ k)) : (intersectionAlgebraHomogeneousIdeal I J).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (intersectionAlgebraQuotientHomogeneousIdealEquiv I J).toRingEquiv.isField
    (Field.toIsField k)

end HomogeneousIdeal

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive membership witness on `MvPolynomial (Fin 1) ℤ`: `X 0 · U V` lies in
`intersectionAlgebra (span {X 0}) (span {X 0})`. -/
private theorem witness_mem_intersectionAlgebra_int :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ∈
      intersectionAlgebra (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ)))
        (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ))) := by
  rw [monomial_mem_intersectionAlgebra_iff, bideg_zero_apply, bideg_one_apply, pow_one, inf_idem]
  exact Ideal.subset_span rfl

/-- Negative membership witness on `MvPolynomial (Fin 1) ℤ`: `1 · U V` does not lie in
`intersectionAlgebra (span {X 0}) (span {X 0})`. -/
private theorem witness_notMem_intersectionAlgebra_int :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
        (1 : MvPolynomial (Fin 1) ℤ) ∉
      intersectionAlgebra (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ)))
        (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ))) := by
  rw [monomial_mem_intersectionAlgebra_iff, bideg_zero_apply, bideg_one_apply, pow_one, inf_idem]
  intro h1; obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
  have hc := congr_arg MvPolynomial.constantCoeff hq; simp at hc

/-- Strict power witness on `MvPolynomial (Fin 1) ℤ`: `X 0 ^ 2 · U ^ 2 V` belongs to
`intersectionAlgebra (span {X 0}) (span {X 0})` while `X 0 · U ^ 2 V` does not. -/
private theorem witness_power_sharpness_int :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1)
        (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) ∈
      intersectionAlgebra (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ)))
        (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ))) ∧
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1)
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ∉
      intersectionAlgebra (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ)))
        (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℤ))) := by
  set I : Ideal (MvPolynomial (Fin 1) ℤ) := Ideal.span {MvPolynomial.X 0}
  refine ⟨?_, ?_⟩
  · rw [monomial_mem_intersectionAlgebra_iff, bideg_zero_apply, bideg_one_apply, pow_one]
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ∈ I := Ideal.subset_span rfl
    exact ⟨Ideal.pow_mem_pow hX 2, by rw [sq]; exact I.mul_mem_left _ hX⟩
  · rw [monomial_mem_intersectionAlgebra_iff, bideg_zero_apply, bideg_one_apply]
    intro hmem
    have hsq : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ∈
        Ideal.span ({MvPolynomial.X 0 ^ 2} : Set (MvPolynomial (Fin 1) ℤ)) := by
      rw [← Ideal.span_singleton_pow]; exact hmem.1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsq
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ).coeff (Finsupp.single 0 1) = 1 := by
      simp [MvPolynomial.coeff_X]
    rw [hq, sq, mul_assoc] at h1
    have h2 : (MvPolynomial.X 0 * (MvPolynomial.X 0 * q)).coeff (Finsupp.single 0 1 + 0) =
        (MvPolynomial.X 0 * q).coeff 0 := MvPolynomial.coeff_X_mul _ _ _
    rw [add_zero] at h2
    rw [h2, ← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_X, zero_mul] at h1
    exact zero_ne_one h1

/-- Non-vacuity witness for `intersectionAlgebraHomogeneousIdeal` over `MvPolynomial (Fin 1) ℚ`:
`1` lies outside the ideal while `algebraMap _ _ (X 0)` belongs to it. -/
private theorem witness_homogeneousIdeal_rat (I J : Ideal (MvPolynomial (Fin 1) ℚ)) :
    (1 : intersectionAlgebra I J) ∉ intersectionAlgebraHomogeneousIdeal I J ∧
      algebraMap (MvPolynomial (Fin 1) ℚ) (intersectionAlgebra I J) (MvPolynomial.X 0) ∈
        intersectionAlgebraHomogeneousIdeal I J := by
  refine ⟨?_, ?_⟩
  · rw [mem_intersectionAlgebraHomogeneousIdeal_iff, OneMemClass.coe_one,
      ← MvPolynomial.constantCoeff_eq, map_one, map_one]
    exact one_ne_zero
  · rw [mem_intersectionAlgebraHomogeneousIdeal_iff, ← MvPolynomial.constantCoeff_eq,
      intersectionAlgebra_algebraMap_apply, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]

end Witnesses

end PaperLib.Ideal
