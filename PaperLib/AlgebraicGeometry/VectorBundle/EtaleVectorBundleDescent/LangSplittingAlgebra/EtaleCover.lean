/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.LangSplittingAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Affine Lang–Frobenius Matrix Splitting Algebras: Finiteness, Étaleness, and Covers

Building on the affine Lang–Frobenius matrix splitting algebra $\mathcal{A}_{\mathrm{LF}}(R, A, q)$
and its determinant localization $\mathcal{A}_{\mathrm{LF}}^\times(R, A, q)$, this module
establishes module finiteness, explicit submersive standard étale presentations, faithful flatness,
projectivity, idempotent direct-factor decomposition of
$\mathcal{A}_{\mathrm{LF}}^\times(R, A, p^n)$, non-unit and nontriviality results, and
scheme-level finite étale cover properties over $\mathrm{Spec}(R)$. All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.boundedMonomial`: the bounded
  monomials $\prod_{i, j} \bar{X}_{i, j}^{d(i, j)}$ ($0 \le d(i, j) < q$) spanning
  $\mathcal{A}_{\mathrm{LF}}(R, A, q)$ for $2 \le q$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.submersivePresentation`: explicit
  submersive presentation of $\mathcal{A}_{\mathrm{LF}}(R, A, q)$ over $R$ of relative dimension
  $0$ whenever $(q : R) = 0$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.detIdempotent`: the determinant
  idempotent $e = \det(A)^{-1} \det(\bar{X})^{p^n - 1} \in \mathcal{A}_{\mathrm{LF}}(R, A, p^n)$.
* `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.quotientOneSubDetIdempotentAlgEquiv`:
  the $\mathcal{A}_{\mathrm{LF}}(R, A, p^n)$-algebra isomorphism between
  $\mathcal{A}_{\mathrm{LF}}^\times(R, A, p^n)$ and
  $\mathcal{A}_{\mathrm{LF}}(R, A, p^n) / (1 - e)$ when $p \cdot 1_R = 0$ and $n > 0$.

## Main results

* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.span_range_boundedMonomial_eq_top`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.moduleFinite`: module spanning and
  finiteness of $\mathcal{A}_{\mathrm{LF}}(R, A, q)$ for $2 \le q$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.etale`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.flat`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.faithfullyFlat`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.projective`: étaleness, flatness,
  faithful flatness, and projectivity of $\mathcal{A}_{\mathrm{LF}}(R, A, q)$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.isStandardSmoothOfRelativeDimension_zero`
  shows standard smoothness of relative dimension $0$ whenever $(q : R) = 0$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.genericDet_pow_eq`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.detIdempotent_mul_genericDet`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.isIdempotentElem_detIdempotent`:
  determinant Frobenius relation and idempotence in prime characteristic.
* `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.etale`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.moduleFinite`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.faithfullyFlat`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.projective`: finiteness, étaleness,
  faithful flatness (via Lang–Steinberg surjectivity), and projectivity of
  $\mathcal{A}_{\mathrm{LF}}^\times(R, A, p^n)$.
* `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.not_isUnit_genericDet`,
  `PaperLib.Matrix.GeneralLinearGroup.LangSplittingAlgebra.nontrivial`,
  `PaperLib.Matrix.GeneralLinearGroup.InvLangSplittingAlgebra.nontrivial`: non-unit determinant and
  nontriviality results (with rank-$1$ and rank-$2$ realizations over `ZMod p`).
* `PaperLib.AlgebraicGeometry.isFinite_and_etale_and_surjective_SpecMap_langSplittingAlgebra`,
  `PaperLib.AlgebraicGeometry.isFinite_and_etale_and_surjective_SpecMap_invLangSplittingAlgebra`:
  finite étale cover properties on `Spec`.

## References

* [H. Lange and U. Stuhler, *Vektorbündel auf Kurven und Darstellungen der algebraischen
  Fundamentalgruppe*][lange_stuhler_1977], Mathematische Zeitschrift **156** (1977), §1.
* [S. Lang, *Algebraic groups over finite fields*][lang_1956], American Journal of Mathematics
  **78** (1956), 555–563.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften **166**,
  Springer-Verlag New York, ISBN 978-3-540-05113-8.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  ISBN 9781139171762, doi:10.1017/CBO9781139171762.
* [D. Eisenbud, *Commutative Algebra*][eisenbud-1995] (1995), Graduate Texts in Mathematics,
  Springer, New York, NY, ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018),
  `https://stacks.math.columbia.edu`, Tags 02GI, 02L4, 00U0.
-/

public section

noncomputable section

universe u

open _root_.Matrix

namespace PaperLib

namespace Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (frobeniusEnd coe_mul coe_one)

/-! ### Module finiteness, standard étale presentation, and finite étale cover ($2 \le q$) -/

section FinitenessAndEtale

variable {R : Type u} [CommRing R] {r : ℕ}

namespace LangSplittingAlgebra

/-- `LangSplittingAlgebra A q` is finitely presented over $R$ for every $q \in \mathbb{N}$. -/
instance instFinitePresentation (A : GL (Fin r) R) (q : ℕ) :
    Algebra.FinitePresentation R (LangSplittingAlgebra A q) :=
  (Algebra.Presentation.naive (R := R)
    (v := langSplittingRelPoly A q)).finitePresentation_of_isFinite

/-- The bounded monomial $\prod_{i, j} \bar{X}_{i, j}^{d(i, j)} \in
\mathcal{A}_{\mathrm{LF}}(R, A, q)$ for $d : \mathrm{Fin}\,r \times \mathrm{Fin}\,r \to
\mathrm{Fin}\,q$. -/
@[expose]
def boundedMonomial (A : GL (Fin r) R) (q : ℕ) (d : Fin r × Fin r → Fin q) :
    LangSplittingAlgebra A q :=
  ∏ ij : Fin r × Fin r, (genericMatrix A q ij.1 ij.2) ^ (d ij : ℕ)

private lemma mkAlgHom_monomial_one (A : GL (Fin r) R) (q : ℕ) (s : (Fin r × Fin r) →₀ ℕ) :
    mkAlgHom A q (MvPolynomial.monomial s 1) =
      ∏ ij : Fin r × Fin r, (genericMatrix A q ij.1 ij.2) ^ (s ij) := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), map_prod]
  simp only [map_pow, mkAlgHom_X]

private lemma mkAlgHom_monomial_one_mem_span (A : GL (Fin r) R) {q : ℕ} (hq : 2 ≤ q) :
    ∀ D : ℕ, ∀ s : (Fin r × Fin r) →₀ ℕ,
      s.sum (fun _ e ↦ e) = D →
        mkAlgHom A q (MvPolynomial.monomial s 1) ∈
          Submodule.span R (Set.range (boundedMonomial A q)) := fun D ↦
  Nat.strong_induction_on D fun D ih s hs ↦ by
    classical
    by_cases hlt : ∀ ij : Fin r × Fin r, s ij < q
    · exact Submodule.subset_span ⟨fun ij ↦ ⟨s ij, hlt ij⟩, by
        rw [mkAlgHom_monomial_one]; rfl⟩
    · -- Step 1: Isolate an entry `(ij₀)` with exponent `s ij₀ ≥ q` and peel off `X ij₀ ^ q`.
      push Not at hlt
      rcases hlt with ⟨ij₀, hij₀⟩
      let s₀ : (Fin r × Fin r) →₀ ℕ := s - Finsupp.single ij₀ q
      have hs_eq : s₀ + Finsupp.single ij₀ q = s := by
        ext kl
        simp only [s₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hkl
        · subst hkl; omega
        · omega
      have hD_eq : s₀.sum (fun _ e ↦ e) + q = D := by
        rw [← hs, ← hs_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      have hmon_split : MvPolynomial.monomial s (1 : R) =
          MvPolynomial.monomial s₀ 1 * MvPolynomial.X ij₀ ^ q := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, hs_eq, mul_one]
      -- Step 2: Rewrite `X̄ ij₀ ^ q` via the Lang–Frobenius relation to drop degree strictly.
      rw [hmon_split, map_mul, map_pow, mkAlgHom_X, genericMatrix_pow_eq_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun l _ ↦ ?_
      have hterm : mkAlgHom A q (MvPolynomial.monomial s₀ 1) *
          (algebraMap R (LangSplittingAlgebra A q) ((A : _root_.Matrix (Fin r) (Fin r) R) ij₀.1 l) *
            genericMatrix A q l ij₀.2) =
          ((A : _root_.Matrix (Fin r) (Fin r) R) ij₀.1 l) •
            mkAlgHom A q (MvPolynomial.monomial (s₀ + Finsupp.single (l, ij₀.2) 1) 1) := by
        rw [Algebra.smul_def, ← mul_assoc,
          mul_comm (mkAlgHom A q (MvPolynomial.monomial s₀ 1)), mul_assoc]
        congr 1
        rw [← mkAlgHom_X A q (l, ij₀.2), ← pow_one (MvPolynomial.X (l, ij₀.2)),
          MvPolynomial.X_pow_eq_monomial, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hterm]
      refine Submodule.smul_mem _ _ (ih (s₀.sum (fun _ e ↦ e) + 1) (by omega) _ ?_)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

/-- For $2 \le q$, `LangSplittingAlgebra A q` is spanned over $R$ by `boundedMonomial A q`. -/
theorem span_range_boundedMonomial_eq_top (A : GL (Fin r) R) {q : ℕ} (hq : 2 ≤ q) :
    Submodule.span R (Set.range (boundedMonomial A q)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  rcases mkAlgHom_surjective A q x with ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [show MvPolynomial.monomial s a = a • MvPolynomial.monomial s (1 : R) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Submodule.smul_mem _ a (mkAlgHom_monomial_one_mem_span A hq _ s rfl)
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact Submodule.add_mem _ hp₁ hp₂

/-- For $2 \le q$, `LangSplittingAlgebra A q` is a finite $R$-module. -/
theorem moduleFinite (A : GL (Fin r) R) {q : ℕ} (hq : 2 ≤ q) :
    Module.Finite R (LangSplittingAlgebra A q) := by
  classical
  rw [Module.finite_def]
  exact ⟨Finset.univ.image (boundedMonomial A q), by
    simpa using span_range_boundedMonomial_eq_top A hq⟩

/-- Partial derivatives of `langSplittingRelPoly A q ij` when $(q : R) = 0$. -/
lemma pderiv_langSplittingRelPoly (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0)
    (kl ij : Fin r × Fin r) :
    MvPolynomial.pderiv kl (langSplittingRelPoly A q ij) =
      if kl.2 = ij.2 then
        -MvPolynomial.C ((A : _root_.Matrix (Fin r) (Fin r) R) ij.1 kl.1)
      else 0 := by
  classical
  have hpow : MvPolynomial.pderiv kl
      ((MvPolynomial.X ij : MvPolynomial (Fin r × Fin r) R) ^ q) = 0 := by
    rcases q with _ | m
    · simp
    · rw [Derivation.leibniz_pow, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, hqR, map_zero,
        zero_mul]
  rw [langSplittingRelPoly_def, map_sub, hpow, zero_sub, map_sum]
  simp_rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply, Prod.ext_iff]
  by_cases h2 : kl.2 = ij.2
  · simp [h2]
  · simp [h2, Ne.symm h2]

private lemma isUnit_jacobian_naive (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0) :
    IsUnit (Algebra.PreSubmersivePresentation.naive (R := R) (v := langSplittingRelPoly A q)
      (id : Fin r × Fin r → Fin r × Fin r) Function.injective_id).jacobian := by
  let P₀ := Algebra.PreSubmersivePresentation.naive (R := R) (v := langSplittingRelPoly A q)
    (id : Fin r × Fin r → Fin r × Fin r) Function.injective_id
  let Jinv : _root_.Matrix (Fin r × Fin r) (Fin r × Fin r) (MvPolynomial (Fin r × Fin r) R) :=
    _root_.Matrix.of fun kl ij ↦
      if kl.2 = ij.2 then
        -MvPolynomial.C ((↑A⁻¹ : _root_.Matrix (Fin r) (Fin r) R) ij.1 kl.1)
      else 0
  have hmul : P₀.jacobiMatrix * Jinv = 1 := by
    ext ⟨k, l⟩ ⟨m, n⟩
    rw [_root_.Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [P₀, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, id_eq,
      pderiv_langSplittingRelPoly A hqR, Jinv, _root_.Matrix.of_apply]
    by_cases hln : l = n
    · subst hln
      have hinner : ∀ i : Fin r,
          (∑ j : Fin r,
            (if l = j then
              -MvPolynomial.C ((A : _root_.Matrix (Fin r) (Fin r) R) i k) else 0) *
              (if j = l then
                -MvPolynomial.C ((↑A⁻¹ : _root_.Matrix (Fin r) (Fin r) R) m i) else 0)) =
            (MvPolynomial.C (((↑A⁻¹ : _root_.Matrix (Fin r) (Fin r) R) m i) *
              ((A : _root_.Matrix (Fin r) (Fin r) R) i k)) :
              MvPolynomial (Fin r × Fin r) R) := fun i ↦ by
        rw [Finset.sum_eq_single l]
        · simp [mul_comm]
        · intro j _ hjl; simp [Ne.symm hjl]
        · intro hl; exact False.elim (hl (Finset.mem_univ l))
      simp_rw [hinner, ← map_sum]
      have hentry : (∑ i : Fin r,
          (↑A⁻¹ : _root_.Matrix (Fin r) (Fin r) R) m i *
            (A : _root_.Matrix (Fin r) (Fin r) R) i k) =
            (1 : _root_.Matrix (Fin r) (Fin r) R) m k := by
        rw [← _root_.Matrix.mul_apply, ← coe_mul, inv_mul_cancel, coe_one]
      rw [hentry]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm, Ne.symm hkm]
    · have hzero : ∀ i j : Fin r,
          (if l = j then
            -MvPolynomial.C ((A : _root_.Matrix (Fin r) (Fin r) R) i k) else 0) *
            (if j = n then
              -MvPolynomial.C ((↑A⁻¹ : _root_.Matrix (Fin r) (Fin r) R) m i) else
                (0 : MvPolynomial (Fin r × Fin r) R)) = 0 := fun i j ↦ by
        by_cases hlj : l = j
        · have hjn : j ≠ n := fun h ↦ hln (hlj.trans h)
          simp [hlj, hjn]
        · simp [hlj]
      simp_rw [hzero]
      simp [hln]
  have hdet : P₀.jacobiMatrix.det * Jinv.det = 1 := by
    rw [← _root_.Matrix.det_mul, hmul, _root_.Matrix.det_one]
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  exact RingHom.isUnit_map _ (IsUnit.of_mul_eq_one Jinv.det hdet)

/-- Explicit submersive presentation of `LangSplittingAlgebra A q` over $R$ with `map = id` and
relative dimension $0$ whenever $(q : R) = 0$. -/
def submersivePresentation (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0) :
    Algebra.SubmersivePresentation R (LangSplittingAlgebra A q)
      (Fin r × Fin r) (Fin r × Fin r) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.naive (R := R) (v := langSplittingRelPoly A q)
      (id : Fin r × Fin r → Fin r × Fin r) Function.injective_id
  jacobian_isUnit := isUnit_jacobian_naive A hqR

/-- The index map of `submersivePresentation A hqR` is `id`. -/
@[simp, grind =] lemma submersivePresentation_map (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0) :
    (submersivePresentation A hqR).map = id := by rfl

/-- The relative dimension of `submersivePresentation A hqR` is `0`. -/
@[simp, grind =] lemma submersivePresentation_dimension (A : GL (Fin r) R) {q : ℕ}
    (hqR : (q : R) = 0) : (submersivePresentation A hqR).dimension = 0 := Nat.sub_self _

/-- When $(q : R) = 0$, `LangSplittingAlgebra A q` is standard smooth of relative dimension $0$. -/
theorem isStandardSmoothOfRelativeDimension_zero (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0) :
    Algebra.IsStandardSmoothOfRelativeDimension 0 R (LangSplittingAlgebra A q) :=
  (submersivePresentation A hqR).isStandardSmoothOfRelativeDimension
    (submersivePresentation_dimension A hqR)

/-- When $(q : R) = 0$, `LangSplittingAlgebra A q` is étale over $R$. -/
theorem etale (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0) :
    Algebra.Etale R (LangSplittingAlgebra A q) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R (LangSplittingAlgebra A q) :=
    isStandardSmoothOfRelativeDimension_zero A hqR
  infer_instance

/-- When $(q : R) = 0$, `LangSplittingAlgebra A q` is flat over $R$. -/
theorem flat (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0) :
    Module.Flat R (LangSplittingAlgebra A q) := by
  have : Algebra.Etale R (LangSplittingAlgebra A q) := etale A hqR
  exact Algebra.Smooth.flat R (LangSplittingAlgebra A q)

/-- For $1 \le q$, `PrimeSpectrum.comap` along `algebraMap R (LangSplittingAlgebra A q)` is
surjective via `zeroAugmentation`. -/
theorem surjective_comap_algebraMap (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (LangSplittingAlgebra A q))) :=
  fun 𝕮 ↦ ⟨PrimeSpectrum.comap (zeroAugmentation A hq).toRingHom 𝕮, by
    ext x
    change x ∈ Ideal.comap (((zeroAugmentation A hq).toRingHom).comp
      (algebraMap R (LangSplittingAlgebra A q))) 𝕮.asIdeal ↔ x ∈ 𝕮.asIdeal
    rw [zeroAugmentation_comp_algebraMap, Ideal.comap_id]⟩

/-- For $1 \le q$ and $(q : R) = 0$, `LangSplittingAlgebra A q` is faithfully flat over $R$. -/
theorem faithfullyFlat (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) (hqR : (q : R) = 0) :
    Module.FaithfullyFlat R (LangSplittingAlgebra A q) := by
  have : Module.Flat R (LangSplittingAlgebra A q) := flat A hqR
  exact Module.FaithfullyFlat.of_comap_surjective (surjective_comap_algebraMap A hq)

/-- For $2 \le q$ and $(q : R) = 0$, `LangSplittingAlgebra A q` is projective over $R$. -/
theorem projective (A : GL (Fin r) R) {q : ℕ} (hq : 2 ≤ q) (hqR : (q : R) = 0) :
    Module.Projective R (LangSplittingAlgebra A q) := by
  have : Module.Finite R (LangSplittingAlgebra A q) := moduleFinite A hq
  have : Module.Flat R (LangSplittingAlgebra A q) := flat A hqR
  have : Module.FinitePresentation R (LangSplittingAlgebra A q) :=
    Module.FinitePresentation.of_finite_of_finitePresentation R (LangSplittingAlgebra A q)
  exact Module.Flat.projective_of_finitePresentation

end LangSplittingAlgebra

end FinitenessAndEtale

/-! ### Idempotent splitting and finite étale surjectivity of `InvLangSplittingAlgebra` -/

section IdempotentAndInvEtale

variable {R : Type u} [CommRing R] {r : ℕ}

private lemma pow_pred_eq_mul_pow_sub_two {S : Type*} [Monoid S] {p n : ℕ} [Fact p.Prime]
    (hn : 0 < n) (s : S) : s ^ (p ^ n - 1) = s * s ^ (p ^ n - 2) := by
  have htwo : 2 ≤ p ^ n := two_le_prime_pow hn
  rw [← pow_succ']
  congr 1
  omega

namespace LangSplittingAlgebra

/-- When $p \cdot 1_R = 0$, $\det(\bar{X})^{p^n} = \det(A) \det(\bar{X})$ in
`LangSplittingAlgebra A (p ^ n)`. -/
theorem genericDet_pow_eq (A : GL (Fin r) R) {p : ℕ} [Fact p.Prime] (n : ℕ) (hpR : (p : R) = 0) :
    (genericDet A (p ^ n)) ^ (p ^ n) =
      algebraMap R (LangSplittingAlgebra A (p ^ n))
        ((A : _root_.Matrix (Fin r) (Fin r) R).det) * genericDet A (p ^ n) := by
  let S₀ := LangSplittingAlgebra A (p ^ n)
  have hpS₀ : (p : S₀) = 0 := by rw [← map_natCast (algebraMap R S₀), hpR, map_zero]
  let σ : S₀ →+* S₀ := TauCeti.powRingHom S₀ p hpS₀ ^ n
  rw [genericDet_def, ← powRingHom_pow_apply hpS₀ n, RingHom.map_det]
  have hmat : σ.mapMatrix (genericMatrix A (p ^ n)) =
      ((A : _root_.Matrix (Fin r) (Fin r) R).map (algebraMap R S₀)) *
        genericMatrix A (p ^ n) := by
    ext i j
    change (TauCeti.powRingHom S₀ p hpS₀ ^ n) (genericMatrix A (p ^ n) i j) = _
    rw [powRingHom_pow_apply]
    exact genericMatrix_pow_eq A (p ^ n) i j
  rw [hmat, _root_.Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- The determinant idempotent $e = \det(A)^{-1} \det(\bar{X})^{p^n - 1} \in
\mathcal{A}_{\mathrm{LF}}(R, A, p^n)$. -/
@[expose]
def detIdempotent (A : GL (Fin r) R) (p n : ℕ) : LangSplittingAlgebra A (p ^ n) :=
  algebraMap R (LangSplittingAlgebra A (p ^ n)) (↑(A.det⁻¹) : R) *
    (genericDet A (p ^ n)) ^ (p ^ n - 1)

private lemma inv_det_mul_det (A : GL (Fin r) R) :
    (↑(A.det⁻¹) : R) * ((A : _root_.Matrix (Fin r) (Fin r) R).det) = 1 := by
  change (↑(A.det⁻¹ * A.det) : R) = 1
  simp

/-- Absorption identity $e \cdot \det(\bar{X}) = \det(\bar{X})$ when $p \cdot 1_R = 0$. -/
theorem detIdempotent_mul_genericDet (A : GL (Fin r) R) {p : ℕ} [Fact p.Prime] (n : ℕ)
    (hpR : (p : R) = 0) :
    detIdempotent A p n * genericDet A (p ^ n) = genericDet A (p ^ n) := by
  have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
  rw [detIdempotent, mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos,
    genericDet_pow_eq A n hpR, ← mul_assoc, ← map_mul, inv_det_mul_det, map_one, one_mul]

/-- For prime $p$, $n > 0$, and $p \cdot 1_R = 0$, `detIdempotent A p n` is idempotent. -/
theorem isIdempotentElem_detIdempotent (A : GL (Fin r) R) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n) (hpR : (p : R) = 0) : IsIdempotentElem (detIdempotent A p n) := by
  have hsplit : (genericDet A (p ^ n)) ^ (p ^ n - 1) =
      genericDet A (p ^ n) * (genericDet A (p ^ n)) ^ (p ^ n - 2) :=
    pow_pred_eq_mul_pow_sub_two hn (genericDet A (p ^ n))
  have hsq : detIdempotent A p n = algebraMap R _ (↑(A.det⁻¹) : R) *
      (genericDet A (p ^ n) * (genericDet A (p ^ n)) ^ (p ^ n - 2)) := by
    rw [detIdempotent, hsplit]
  rw [IsIdempotentElem]
  calc
    detIdempotent A p n * detIdempotent A p n
      = detIdempotent A p n * (algebraMap R _ (↑(A.det⁻¹) : R) *
          (genericDet A (p ^ n) * (genericDet A (p ^ n)) ^ (p ^ n - 2))) := by
        rw [← hsq]
    _ = algebraMap R _ (↑(A.det⁻¹) : R) *
          ((detIdempotent A p n * genericDet A (p ^ n)) *
            (genericDet A (p ^ n)) ^ (p ^ n - 2)) := by ring
    _ = detIdempotent A p n := by
        rw [detIdempotent_mul_genericDet A n hpR, ← hsq]

end LangSplittingAlgebra

namespace InvLangSplittingAlgebra

/-- `InvLangSplittingAlgebra A q` is finitely presented over $R$ for every $q \in \mathbb{N}$. -/
instance instFinitePresentation (A : GL (Fin r) R) (q : ℕ) :
    Algebra.FinitePresentation R (InvLangSplittingAlgebra A q) := by
  have : Algebra.FinitePresentation (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q) :=
    IsLocalization.Away.finitePresentation (LangSplittingAlgebra.genericDet A q)
  exact Algebra.FinitePresentation.trans R (LangSplittingAlgebra A q) (InvLangSplittingAlgebra A q)

/-- Whenever $(q : R) = 0$, `InvLangSplittingAlgebra A q` is étale over $R$. -/
theorem etale_of_natCast_eq_zero (A : GL (Fin r) R) {q : ℕ} (hqR : (q : R) = 0) :
    Algebra.Etale R (InvLangSplittingAlgebra A q) := by
  have : Algebra.Etale R (LangSplittingAlgebra A q) := LangSplittingAlgebra.etale A hqR
  exact inferInstanceAs (Algebra.Etale R
    (Localization.Away (LangSplittingAlgebra.genericDet A q)))

/-- For $n > 0$ and $(p : R) = 0$, `InvLangSplittingAlgebra A (p ^ n)` is étale over $R$. -/
theorem etale (A : GL (Fin r) R) {p n : ℕ} (hn : 0 < n) (hpR : (p : R) = 0) :
    Algebra.Etale R (InvLangSplittingAlgebra A (p ^ n)) :=
  etale_of_natCast_eq_zero A (by rw [Nat.cast_pow, hpR, zero_pow hn.ne'])

/-- For $n > 0$ and $(p : R) = 0$, `InvLangSplittingAlgebra A (p ^ n)` is flat over $R$. -/
theorem flat (A : GL (Fin r) R) {p n : ℕ} (hn : 0 < n) (hpR : (p : R) = 0) :
    Module.Flat R (InvLangSplittingAlgebra A (p ^ n)) := by
  have : Algebra.Etale R (InvLangSplittingAlgebra A (p ^ n)) := etale A hn hpR
  exact Algebra.Smooth.flat R (InvLangSplittingAlgebra A (p ^ n))

section PrimePow

variable (A : GL (Fin r) R) {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma isUnit_quotientMk_genericDet (hn : 0 < n) :
    IsUnit ((Ideal.Quotient.mkₐ (LangSplittingAlgebra A (p ^ n))
      (Ideal.span {1 - LangSplittingAlgebra.detIdempotent A p n}))
      (LangSplittingAlgebra.genericDet A (p ^ n))) := by
  let e := LangSplittingAlgebra.detIdempotent A p n
  let s := LangSplittingAlgebra.genericDet A (p ^ n)
  have hs_pow : s ^ (p ^ n - 1) = s * s ^ (p ^ n - 2) := pow_pred_eq_mul_pow_sub_two hn s
  have hzero : Ideal.Quotient.mk (Ideal.span {1 - e}) (1 - e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_one, sub_eq_zero] at hzero
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mkₐ (LangSplittingAlgebra A (p ^ n))
    (Ideal.span {1 - e}) (algebraMap R _ (↑(A.det⁻¹) : R) * s ^ (p ^ n - 2))) ?_
  rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk,
    show s * (algebraMap R _ (↑(A.det⁻¹) : R) * s ^ (p ^ n - 2)) = e by
      dsimp only [e, LangSplittingAlgebra.detIdempotent]
      rw [hs_pow]
      ring]
  exact hzero.symm

private lemma one_sub_detIdempotent_mem_ker (hpR : (p : R) = 0) :
    Ideal.span ({1 - LangSplittingAlgebra.detIdempotent A p n} :
        Set (LangSplittingAlgebra A (p ^ n))) ≤
      RingHom.ker (algebraMap (LangSplittingAlgebra A (p ^ n))
        (InvLangSplittingAlgebra A (p ^ n))) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  refine (isUnit_algebraMap_genericDet A (p ^ n)).mul_left_eq_zero.mp ?_
  rw [← map_mul, sub_mul, one_mul,
    LangSplittingAlgebra.detIdempotent_mul_genericDet A n hpR, sub_self, map_zero]

/-- Explicit `LangSplittingAlgebra A (p ^ n)`-algebra isomorphism between
`InvLangSplittingAlgebra A (p ^ n)` and
`LangSplittingAlgebra A (p ^ n) ⧸ Ideal.span {1 - detIdempotent A p n}`. -/
def quotientOneSubDetIdempotentAlgEquiv (hn : 0 < n) (hpR : (p : R) = 0) :
    InvLangSplittingAlgebra A (p ^ n) ≃ₐ[LangSplittingAlgebra A (p ^ n)]
      (LangSplittingAlgebra A (p ^ n) ⧸
        Ideal.span ({1 - LangSplittingAlgebra.detIdempotent A p n} :
          Set (LangSplittingAlgebra A (p ^ n)))) :=
  AlgEquiv.ofAlgHom
    (IsLocalization.Away.liftAlgHom
      (LangSplittingAlgebra.genericDet A (p ^ n))
      (f := Ideal.Quotient.mkₐ (LangSplittingAlgebra A (p ^ n))
        (Ideal.span {1 - LangSplittingAlgebra.detIdempotent A p n}))
      (isUnit_quotientMk_genericDet A hn))
    (Ideal.Quotient.liftₐ (Ideal.span {1 - LangSplittingAlgebra.detIdempotent A p n})
      (Algebra.ofId (LangSplittingAlgebra A (p ^ n)) (InvLangSplittingAlgebra A (p ^ n)))
      (fun _ hx ↦ one_sub_detIdempotent_mem_ker A hpR hx))
    (AlgHom.ext fun y ↦ by
      rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
      exact AlgHom.commutes _ x)
    (IsLocalization.algHom_ext
      (Submonoid.powers (LangSplittingAlgebra.genericDet A (p ^ n)))
      (AlgHom.ext fun x ↦ AlgHom.commutes _ x))

/-- Compatibility of `quotientOneSubDetIdempotentAlgEquiv` with `algebraMap` from
`LangSplittingAlgebra`. -/
lemma quotientOneSubDetIdempotentAlgEquiv_algebraMap (hn : 0 < n)
    (hpR : (p : R) = 0) (x : LangSplittingAlgebra A (p ^ n)) :
    quotientOneSubDetIdempotentAlgEquiv A hn hpR
      (algebraMap (LangSplittingAlgebra A (p ^ n)) (InvLangSplittingAlgebra A (p ^ n)) x) =
        Ideal.Quotient.mk (Ideal.span {1 - LangSplittingAlgebra.detIdempotent A p n}) x := by
  simp [quotientOneSubDetIdempotentAlgEquiv]

/-- Inverse action of `quotientOneSubDetIdempotentAlgEquiv` on quotient representatives. -/
@[simp, grind =] lemma quotientOneSubDetIdempotentAlgEquiv_symm_mk (hn : 0 < n)
    (hpR : (p : R) = 0) (x : LangSplittingAlgebra A (p ^ n)) :
    (quotientOneSubDetIdempotentAlgEquiv A hn hpR).symm
      (Ideal.Quotient.mk (Ideal.span {1 - LangSplittingAlgebra.detIdempotent A p n}) x) =
        algebraMap (LangSplittingAlgebra A (p ^ n)) (InvLangSplittingAlgebra A (p ^ n)) x := by
  rw [← quotientOneSubDetIdempotentAlgEquiv_algebraMap A hn hpR x, AlgEquiv.symm_apply_apply]

/-- Surjectivity of `LangSplittingAlgebra A (p ^ n) → InvLangSplittingAlgebra A (p ^ n)`. -/
theorem algebraMap_surjective (hn : 0 < n) (hpR : (p : R) = 0) :
    Function.Surjective
      (algebraMap (LangSplittingAlgebra A (p ^ n)) (InvLangSplittingAlgebra A (p ^ n))) :=
  fun y ↦ by
    rcases Ideal.Quotient.mk_surjective (quotientOneSubDetIdempotentAlgEquiv A hn hpR y) with
      ⟨x, hx⟩
    exact ⟨x, by
      rw [← quotientOneSubDetIdempotentAlgEquiv_symm_mk A hn hpR x, hx,
        AlgEquiv.symm_apply_apply]⟩

/-- For prime $p$, $n > 0$, and $p \cdot 1_R = 0$, `InvLangSplittingAlgebra A (p ^ n)` is a finite
$R$-module. -/
theorem moduleFinite (hn : 0 < n) (hpR : (p : R) = 0) :
    Module.Finite R (InvLangSplittingAlgebra A (p ^ n)) := by
  let S₀ := LangSplittingAlgebra A (p ^ n)
  have : Module.Finite R S₀ := LangSplittingAlgebra.moduleFinite A (two_le_prime_pow hn)
  have : Module.Finite S₀ (InvLangSplittingAlgebra A (p ^ n)) :=
    Module.Finite.of_surjective (Algebra.linearMap S₀ (InvLangSplittingAlgebra A (p ^ n)))
      (algebraMap_surjective A hn hpR)
  exact Module.Finite.trans S₀ (InvLangSplittingAlgebra A (p ^ n))

/-- By Lang–Steinberg over `AlgebraicClosure 𝕮.asIdeal.ResidueField`, `PrimeSpectrum.comap` along
`algebraMap R (InvLangSplittingAlgebra A (p ^ n))` is surjective. -/
theorem surjective_comap_algebraMap (hn : 0 < n) (hpR : (p : R) = 0) :
    Function.Surjective
      (PrimeSpectrum.comap (algebraMap R (InvLangSplittingAlgebra A (p ^ n)))) := fun 𝕮 ↦ by
  -- Step 1: Pass to an algebraic closure `K` of the residue field at `𝕮` and solve Lang's eq.
  have : 𝕮.asIdeal.IsPrime := 𝕮.isPrime
  let κ := 𝕮.asIdeal.ResidueField
  let K := AlgebraicClosure κ
  let fRK : R →+* K := (algebraMap κ K).comp (algebraMap R κ)
  let : Algebra R K := fRK.toAlgebra
  have hpK : (p : K) = 0 := by rw [← map_natCast fRK, hpR, map_zero]
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpK
  rcases _root_.Matrix.GeneralLinearGroup.exists_mul_frobeniusEnd_eq_self_fin p hn r
      (_root_.Matrix.GeneralLinearGroup.map fRK A⁻¹) with ⟨M, hM⟩
  have hM_eq : frobeniusEnd (Fin r) K p n M = _root_.Matrix.GeneralLinearGroup.map fRK A * M := by
    calc
      frobeniusEnd (Fin r) K p n M = _root_.Matrix.GeneralLinearGroup.map fRK A *
          (_root_.Matrix.GeneralLinearGroup.map fRK A⁻¹ * frobeniusEnd (Fin r) K p n M) := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      _ = _root_.Matrix.GeneralLinearGroup.map fRK A * M := by rw [hM]
  -- Step 2: Lift `M` to an `R`-algebra map into `K` and pull back the zero prime ideal.
  let φ : InvLangSplittingAlgebra A (p ^ n) →ₐ[R] K := lift A (p ^ n) M fun i j ↦ by
    simpa [RingHom.algebraMap_toAlgebra] using (_root_.Matrix.GeneralLinearGroup.ext_iff _ _).mp
      hM_eq i j
  refine ⟨PrimeSpectrum.comap φ.toRingHom ⟨⊥, inferInstance⟩, ?_⟩
  ext x
  change φ (algebraMap R (InvLangSplittingAlgebra A (p ^ n)) x) = 0 ↔ x ∈ 𝕮.asIdeal
  rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
  simp only [fRK, RingHom.comp_apply, map_eq_zero]
  exact Ideal.algebraMap_residueField_eq_zero

/-- For prime $p$, $n > 0$, and $p \cdot 1_R = 0$, `InvLangSplittingAlgebra A (p ^ n)` is
faithfully flat over $R$. -/
theorem faithfullyFlat (hn : 0 < n) (hpR : (p : R) = 0) :
    Module.FaithfullyFlat R (InvLangSplittingAlgebra A (p ^ n)) := by
  have : Module.Flat R (InvLangSplittingAlgebra A (p ^ n)) := flat A hn hpR
  exact Module.FaithfullyFlat.of_comap_surjective (surjective_comap_algebraMap A hn hpR)

/-- For prime $p$, $n > 0$, and $p \cdot 1_R = 0$, `InvLangSplittingAlgebra A (p ^ n)` is
projective over $R$. -/
theorem projective (hn : 0 < n) (hpR : (p : R) = 0) :
    Module.Projective R (InvLangSplittingAlgebra A (p ^ n)) := by
  have : Module.Finite R (InvLangSplittingAlgebra A (p ^ n)) := moduleFinite A hn hpR
  have : Module.Flat R (InvLangSplittingAlgebra A (p ^ n)) := flat A hn hpR
  have : Module.FinitePresentation R (InvLangSplittingAlgebra A (p ^ n)) :=
    Module.FinitePresentation.of_finite_of_finitePresentation R
      (InvLangSplittingAlgebra A (p ^ n))
  exact Module.Flat.projective_of_finitePresentation

end PrimePow

end InvLangSplittingAlgebra

end IdempotentAndInvEtale

/-! ### Non-unit and nontriviality witnesses -/

section Witnesses

/-- Over any nontrivial commutative ring $R$, for $0 < r$ and $1 \le q$, `genericDet A q` is not a
unit in `LangSplittingAlgebra A q`. -/
theorem LangSplittingAlgebra.not_isUnit_genericDet {R : Type u} [CommRing R] [Nontrivial R]
    {r : ℕ} (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) (hr : 0 < r) :
    ¬ IsUnit (LangSplittingAlgebra.genericDet A q) := fun hu ↦ by
  have h0 : IsUnit (LangSplittingAlgebra.zeroAugmentation A hq
      (LangSplittingAlgebra.genericDet A q)) :=
    hu.map (LangSplittingAlgebra.zeroAugmentation A hq)
  rw [LangSplittingAlgebra.zeroAugmentation_genericDet A hq hr] at h0
  exact not_isUnit_zero h0

/-- Rank-$1$ witness over `ZMod p`: `genericDet (1 : GL (Fin 1) (ZMod p)) p` is not a unit. -/
theorem LangSplittingAlgebra.not_isUnit_genericDet_zmod_fin_one (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (LangSplittingAlgebra.genericDet (1 : GL (Fin 1) (ZMod p)) p) :=
  LangSplittingAlgebra.not_isUnit_genericDet (1 : GL (Fin 1) (ZMod p))
    (Fact.out : p.Prime).one_lt.le Nat.one_pos

/-- Rank-$2$ witness over `ZMod p`: `genericDet (1 : GL (Fin 2) (ZMod p)) p` is not a unit. -/
theorem LangSplittingAlgebra.not_isUnit_genericDet_zmod_fin_two (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (LangSplittingAlgebra.genericDet (1 : GL (Fin 2) (ZMod p)) p) :=
  LangSplittingAlgebra.not_isUnit_genericDet (1 : GL (Fin 2) (ZMod p))
    (Fact.out : p.Prime).one_lt.le (by decide)

/-- Over any nontrivial commutative ring $R$ and $1 \le q$, `LangSplittingAlgebra A q` is
nontrivial. -/
theorem LangSplittingAlgebra.nontrivial {R : Type u} [CommRing R] [Nontrivial R] {r : ℕ}
    (A : GL (Fin r) R) {q : ℕ} (hq : 1 ≤ q) : Nontrivial (LangSplittingAlgebra A q) :=
  (LangSplittingAlgebra.zeroAugmentation A hq).toRingHom.domain_nontrivial

/-- Over any nontrivial $R$ with $p \cdot 1_R = 0$, $p$ prime, and $n > 0$,
`InvLangSplittingAlgebra A (p ^ n)` is nontrivial. -/
theorem InvLangSplittingAlgebra.nontrivial {R : Type u} [CommRing R] [Nontrivial R] {r : ℕ}
    (A : GL (Fin r) R) {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (hpR : (p : R) = 0) :
    Nontrivial (InvLangSplittingAlgebra A (p ^ n)) := by
  have : Module.FaithfullyFlat R (InvLangSplittingAlgebra A (p ^ n)) :=
    InvLangSplittingAlgebra.faithfullyFlat A hn hpR
  exact (FaithfulSMul.algebraMap_injective R (InvLangSplittingAlgebra A (p ^ n))).nontrivial

/-- Concrete `Nontrivial` instance on `InvLangSplittingAlgebra (1 : GL (Fin 1) (ZMod p)) p`. -/
instance InvLangSplittingAlgebra.instNontrivialZModFinOne (p : ℕ) [Fact p.Prime] :
    Nontrivial (InvLangSplittingAlgebra (1 : GL (Fin 1) (ZMod p)) p) := by
  simpa [pow_one] using InvLangSplittingAlgebra.nontrivial (1 : GL (Fin 1) (ZMod p)) (p := p)
    Nat.one_pos (CharP.cast_eq_zero (ZMod p) p)

/-- Concrete rank-$2$ `Nontrivial` instance on
`InvLangSplittingAlgebra (1 : GL (Fin 2) (ZMod p)) p`. -/
instance InvLangSplittingAlgebra.instNontrivialZModFinTwo (p : ℕ) [Fact p.Prime] :
    Nontrivial (InvLangSplittingAlgebra (1 : GL (Fin 2) (ZMod p)) p) := by
  simpa [pow_one] using InvLangSplittingAlgebra.nontrivial (1 : GL (Fin 2) (ZMod p)) (p := p)
    Nat.one_pos (CharP.cast_eq_zero (ZMod p) p)

end Witnesses

end Matrix.GeneralLinearGroup

/-! ### Scheme-level finite étale cover properties on `Spec` -/

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.Matrix.GeneralLinearGroup

section LangSplittingSpec

variable {R : Type u} [CommRing R] {r : ℕ} (A : GL (Fin r) R)

/-- For $2 \le q$, $\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}(R, A, q)) \to \mathrm{Spec}(R)$ is
finite. -/
theorem isFinite_SpecMap_langSplittingAlgebra {q : ℕ} (hq : 2 ≤ q) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (LangSplittingAlgebra A q)))) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  exact LangSplittingAlgebra.moduleFinite A hq

/-- When $(q : R) = 0$, $\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}(R, A, q)) \to \mathrm{Spec}(R)$ is
étale. -/
theorem etale_SpecMap_langSplittingAlgebra {q : ℕ} (hqR : (q : R) = 0) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R (LangSplittingAlgebra A q)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  exact LangSplittingAlgebra.etale A hqR

/-- For $1 \le q$, $\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}(R, A, q)) \to \mathrm{Spec}(R)$ is
surjective. -/
theorem surjective_SpecMap_langSplittingAlgebra {q : ℕ} (hq : 1 ≤ q) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (LangSplittingAlgebra A q)))) := by
  rw [surjective_iff, funext (Spec.map_apply (CommRingCat.ofHom (algebraMap R _))),
    CommRingCat.hom_ofHom]
  exact LangSplittingAlgebra.surjective_comap_algebraMap A hq

/-- For $2 \le q$ and $(q : R) = 0$,
$\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}(R, A, q)) \to \mathrm{Spec}(R)$ is a finite étale
cover. -/
theorem isFinite_and_etale_and_surjective_SpecMap_langSplittingAlgebra {q : ℕ} (hq : 2 ≤ q)
    (hqR : (q : R) = 0) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (LangSplittingAlgebra A q)))) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R (LangSplittingAlgebra A q)))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (LangSplittingAlgebra A q)))) :=
  ⟨isFinite_SpecMap_langSplittingAlgebra A hq, etale_SpecMap_langSplittingAlgebra A hqR,
    surjective_SpecMap_langSplittingAlgebra A (Nat.one_le_of_lt hq)⟩

/-- Whenever $(q : R) = 0$,
$\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}^\times(R, A, q)) \to \mathrm{Spec}(R)$ is étale. -/
theorem etale_SpecMap_invLangSplittingAlgebra_of_natCast_eq_zero {q : ℕ} (hqR : (q : R) = 0) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R (InvLangSplittingAlgebra A q)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  exact InvLangSplittingAlgebra.etale_of_natCast_eq_zero A hqR

/-- For prime $p$, $n > 0$, and $p \cdot 1_R = 0$,
$\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}^\times(R, A, p^n)) \to \mathrm{Spec}(R)$ is finite. -/
theorem isFinite_SpecMap_invLangSplittingAlgebra {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (hpR : (p : R) = 0) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (InvLangSplittingAlgebra A (p ^ n))))) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  exact InvLangSplittingAlgebra.moduleFinite A hn hpR

/-- For $n > 0$ and $(p : R) = 0$,
$\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}^\times(R, A, p^n)) \to \mathrm{Spec}(R)$ is étale. -/
theorem etale_SpecMap_invLangSplittingAlgebra {p n : ℕ} (hn : 0 < n) (hpR : (p : R) = 0) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R (InvLangSplittingAlgebra A (p ^ n))))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  exact InvLangSplittingAlgebra.etale A hn hpR

/-- For prime $p$, $n > 0$, and $p \cdot 1_R = 0$,
$\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}^\times(R, A, p^n)) \to \mathrm{Spec}(R)$ is surjective. -/
theorem surjective_SpecMap_invLangSplittingAlgebra {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (hpR : (p : R) = 0) :
    Surjective
      (Spec.map (CommRingCat.ofHom (algebraMap R (InvLangSplittingAlgebra A (p ^ n))))) := by
  rw [surjective_iff, funext (Spec.map_apply (CommRingCat.ofHom (algebraMap R _))),
    CommRingCat.hom_ofHom]
  exact InvLangSplittingAlgebra.surjective_comap_algebraMap A hn hpR

/-- For prime $p$, $n > 0$, and $p \cdot 1_R = 0$,
$\mathrm{Spec}(\mathcal{A}_{\mathrm{LF}}^\times(R, A, p^n)) \to \mathrm{Spec}(R)$ is a finite étale
cover. -/
theorem isFinite_and_etale_and_surjective_SpecMap_invLangSplittingAlgebra {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : 0 < n) (hpR : (p : R) = 0) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (InvLangSplittingAlgebra A (p ^ n))))) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R (InvLangSplittingAlgebra A (p ^ n))))) ∧
      Surjective
        (Spec.map (CommRingCat.ofHom (algebraMap R (InvLangSplittingAlgebra A (p ^ n))))) :=
  ⟨isFinite_SpecMap_invLangSplittingAlgebra A hn hpR,
    etale_SpecMap_invLangSplittingAlgebra A hn hpR,
    surjective_SpecMap_invLangSplittingAlgebra A hn hpR⟩

end LangSplittingSpec

end AlgebraicGeometry

end PaperLib

end
