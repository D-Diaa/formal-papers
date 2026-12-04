module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Affine-Chart Regularity Obstructions and Jacobian Criteria for Blowups

This module connects affine blowup charts `Spec R[I/a] ⟶ Proj (reesAlgebra.grade I)` to scheme
regularity, relative smoothness, dehomogenized polynomial presentations, and Kunz's Jacobian
regularity criterion over perfect fields.

## Main declarations

* `TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_affineBlowupι_iff`: stalk regularity of
  `Proj (reesAlgebra.grade I)` at a chart point `affineBlowupι S ha p` is equivalent to regularity
  of the local ring `Localization.AtPrime p.asIdeal` of the affine blowup algebra `R[I/a]`.
* `TauCeti.AlgebraicGeometry.not_isRegular_proj_reesAlgebra_of_not_isRegularLocalRing_affineBlowup`:
  an irregular localization on any affine blowup chart obstructs regularity of
  `Proj (reesAlgebra.grade I)`.
* `TauCeti.AlgebraicGeometry.not_smooth_of_not_isRegular`: an irregular scheme admits no smooth
  morphism to a regular base scheme (in particular to `Spec (.of K)` for any regular ring `K`).
* `TauCeti.AlgebraicGeometry.blowupToSpecBase`: canonical structure morphism
  `Proj (reesAlgebra.grade I) ⟶ Spec (.of K)` for an ideal `I` of a `K`-algebra `R`.
* `TauCeti.AlgebraicGeometry.reesEval`, `TauCeti.AlgebraicGeometry.dehomBlowupAlgHom`,
  `TauCeti.AlgebraicGeometry.dehomSubst`: the Rees presentation map, dehomogenized chart
  presentation `K[σ ⊕ {i ≠ i₀}] →ₐ[K] I.affineBlowup (s i₀) (Localization.Away (s i₀))`, and
  dehomogenization substitution `T_{i₀} ↦ 1`.
* `TauCeti.AlgebraicGeometry.dehomBlowupAlgHom_surjective`,
  `TauCeti.AlgebraicGeometry.ker_dehomBlowupAlgHom_eq_map`,
  `TauCeti.AlgebraicGeometry.ringKrullDim_affineBlowup_mvPolynomial`,
  `TauCeti.AlgebraicGeometry.height_ker_dehomBlowupAlgHom`: surjectivity, kernel-dehomogenization
  correspondence, Krull dimension, and presentation kernel height for polynomial blowup charts.
* `TauCeti.AlgebraicGeometry.not_isRegular_and_not_smooth_proj_reesAlgebra_of_jacobianCols_subset`:
  one-shot Jacobian active-column criterion certifying irregularity and non-smoothness of the
  blowup of a polynomial ideal over a perfect field.
* `TauCeti.AlgebraicGeometry.squareAxesIdeal`,
  `TauCeti.AlgebraicGeometry.not_isRegular_and_not_smooth_blowup_squareAxesIdeal`,
  `TauCeti.AlgebraicGeometry.isRegular_proj_reesAlgebra_span_X_zero`: concrete non-vacuity and
  contrast witnesses on `𝔸²_K`.
-/

public section

open CategoryTheory AlgebraicGeometry reesAlgebra TauCeti.Localization

namespace TauCeti.AlgebraicGeometry

universe u

section ChartIrregularityObstruction

/-- Regularity of the stalk of `Proj (reesAlgebra.grade I)` at a point of an affine blowup chart
`Spec R[I/a] ⟶ Proj (reesAlgebra.grade I)` is equivalent to regularity of the corresponding
localized ring `Localization.AtPrime p.asIdeal`. -/
theorem isRegularLocalRing_stalk_affineBlowupι_iff {R : Type u} [CommRing R] {I : Ideal R}
    {a : R} (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away a S]
    (ha : a ∈ I) (p : PrimeSpectrum (I.affineBlowup a S)) :
    IsRegularLocalRing ((Proj (reesAlgebra.grade I)).presheaf.stalk (affineBlowupι S ha p)) ↔
      IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
  (isRegularLocalRing_stalk_iff_of_isOpenImmersion (affineBlowupι S ha) p).trans
    (isRegularLocalRing_stalk_Spec_iff (.of (I.affineBlowup a S)) p)

/-- If some affine blowup chart `R[I/a]` (`a ∈ I`) has a prime `p` whose localization is not a
regular local ring, then the blowup scheme `Proj (reesAlgebra.grade I)` is not regular. -/
theorem not_isRegular_proj_reesAlgebra_of_not_isRegularLocalRing_affineBlowup
    {R : Type u} [CommRing R] {I : Ideal R} {a : R} (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.Away a S] (ha : a ∈ I) (p : PrimeSpectrum (I.affineBlowup a S))
    (hp : ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal)) :
    ¬ IsRegular (Proj (reesAlgebra.grade I)) :=
  fun hreg ↦ hp <|
    (isRegularLocalRing_stalk_affineBlowupι_iff S ha p).mp
      (hreg.isRegularLocalRing_stalk (affineBlowupι S ha p))

/-- No morphism from a non-regular scheme to a regular base scheme (in particular to `Spec (.of K)`
for a regular ring or field `K`) is smooth. -/
theorem not_smooth_of_not_isRegular {X Y : Scheme.{u}} (f : X ⟶ Y) [IsRegular Y]
    (hX : ¬ IsRegular X) : ¬ AlgebraicGeometry.Smooth f :=
  fun _ ↦ hX (.of_smooth f)

/-- The canonical structure morphism `Proj (reesAlgebra.grade I) ⟶ Spec (.of K)` induced by a
`K`-algebra structure on `R` and the degree-zero identification `R ≃+* reesAlgebra.grade I 0`. -/
noncomputable def blowupToSpecBase (K : Type u) [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] (I : Ideal R) : Proj (reesAlgebra.grade I) ⟶ Spec (.of K) :=
  Proj.toSpecZero (reesAlgebra.grade I) ≫
    Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap K R))

theorem blowupToSpecBase_def (K : Type u) [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] (I : Ideal R) :
    blowupToSpecBase K I =
      Proj.toSpecZero (reesAlgebra.grade I) ≫
        Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap K R)) := (rfl)

/-- Restricting `blowupToSpecBase K I` to an affine blowup chart `affineBlowupι S ha` recovers the
spectrum of the `K`-algebra structure map `K → R[I/a]`. -/
@[reassoc]
theorem affineBlowupι_blowupToSpecBase (K : Type u) [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] {I : Ideal R} {a : R} (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.Away a S] (ha : a ∈ I) :
    affineBlowupι S ha ≫ blowupToSpecBase K I =
      Spec.map (CommRingCat.ofHom ((algebraMap R (I.affineBlowup a S)).comp (algebraMap K R))) := by
  rw [blowupToSpecBase_def, affineBlowupι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

end ChartIrregularityObstruction

section DehomogenizationPresentation

section AlgHoms

variable {K σ Λ : Type*} [CommRing K] {I : Ideal (MvPolynomial σ K)}

/-- The `K`-algebra Rees presentation homomorphism `K[σ ⊕ Λ] →ₐ[K] reesAlgebra I` sending
`Sum.inl j ↦ X j` and `Sum.inr i ↦ s i · t`. -/
noncomputable def reesEval (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) :
    MvPolynomial (σ ⊕ Λ) K →ₐ[K] reesAlgebra I :=
  MvPolynomial.aeval <| Sum.elim
    (fun j ↦ algebraMap (MvPolynomial σ K) (reesAlgebra I) (MvPolynomial.X j))
    (fun i ↦ reesAlgebra.monomialDegreeOne (hs i))

theorem reesEval_def (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) :
    reesEval s hs = MvPolynomial.aeval (Sum.elim
      (fun j ↦ algebraMap (MvPolynomial σ K) (reesAlgebra I) (MvPolynomial.X j))
      (fun i ↦ reesAlgebra.monomialDegreeOne (hs i))) := (rfl)

@[simp, grind =]
theorem reesEval_X_inl (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (j : σ) :
    reesEval s hs (MvPolynomial.X (Sum.inl j)) =
      algebraMap (MvPolynomial σ K) (reesAlgebra I) (MvPolynomial.X j) := by
  simp [reesEval_def]

@[simp, grind =]
theorem reesEval_X_inr (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (i : Λ) :
    reesEval s hs (MvPolynomial.X (Sum.inr i)) = reesAlgebra.monomialDegreeOne (hs i) := by
  simp [reesEval_def]

@[simp, grind =]
theorem reesEval_rename_inl (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (p : MvPolynomial σ K) :
    reesEval s hs (MvPolynomial.rename Sum.inl p) =
      algebraMap (MvPolynomial σ K) (reesAlgebra I) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (MvPolynomial σ K)]
    rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- The `K`-algebra dehomogenized chart presentation
`K[σ ⊕ {i : Λ // i ≠ i₀}] →ₐ[K] I.affineBlowup (s i₀) (Localization.Away (s i₀))` sending
`Sum.inl j ↦ X j` and `Sum.inr ⟨i, _⟩ ↦ s i / s i₀`. -/
noncomputable def dehomBlowupAlgHom (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (i₀ : Λ) :
    MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K →ₐ[K]
      I.affineBlowup (s i₀) (Localization.Away (s i₀)) :=
  MvPolynomial.aeval <| Sum.elim
    (fun j ↦ algebraMap (MvPolynomial σ K)
      (I.affineBlowup (s i₀) (Localization.Away (s i₀))) (MvPolynomial.X j))
    (fun i ↦ ⟨divBy (s i.1) (s i₀), Ideal.divBy_mem_affineBlowup (hs i.1)⟩)

theorem dehomBlowupAlgHom_def (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (i₀ : Λ) :
    dehomBlowupAlgHom s hs i₀ = MvPolynomial.aeval (Sum.elim
      (fun j ↦ algebraMap (MvPolynomial σ K)
        (I.affineBlowup (s i₀) (Localization.Away (s i₀))) (MvPolynomial.X j))
      (fun i ↦ ⟨divBy (s i.1) (s i₀), Ideal.divBy_mem_affineBlowup (hs i.1)⟩)) := (rfl)

@[simp, grind =]
theorem dehomBlowupAlgHom_X_inl (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (i₀ : Λ) (j : σ) :
    dehomBlowupAlgHom s hs i₀ (MvPolynomial.X (Sum.inl j)) =
      algebraMap (MvPolynomial σ K)
        (I.affineBlowup (s i₀) (Localization.Away (s i₀))) (MvPolynomial.X j) := by
  simp [dehomBlowupAlgHom_def]

@[simp, grind =]
theorem dehomBlowupAlgHom_X_inr (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (i₀ : Λ)
    (i : {i : Λ // i ≠ i₀}) :
    dehomBlowupAlgHom s hs i₀ (MvPolynomial.X (Sum.inr i)) =
      ⟨divBy (s i.1) (s i₀), Ideal.divBy_mem_affineBlowup (hs i.1)⟩ := by
  simp [dehomBlowupAlgHom_def]

@[simp, grind =]
theorem dehomBlowupAlgHom_rename_inl (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (i₀ : Λ)
    (p : MvPolynomial σ K) :
    dehomBlowupAlgHom s hs i₀ (MvPolynomial.rename Sum.inl p) =
      algebraMap (MvPolynomial σ K) (I.affineBlowup (s i₀) (Localization.Away (s i₀))) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (MvPolynomial σ K)]
    rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- Dehomogenization substitution `K[σ ⊕ Λ] →ₐ[K] K[σ ⊕ {i : Λ // i ≠ i₀}]` setting
`X (Sum.inr i₀) ↦ 1` and preserving all other variables. -/
noncomputable def dehomSubst (i₀ : Λ) [DecidableEq Λ] :
    MvPolynomial (σ ⊕ Λ) K →ₐ[K] MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K :=
  MvPolynomial.aeval <| Sum.elim
    (fun j ↦ MvPolynomial.X (Sum.inl j))
    (fun i ↦ if h : i = i₀ then 1 else MvPolynomial.X (Sum.inr ⟨i, h⟩))

theorem dehomSubst_def (i₀ : Λ) [DecidableEq Λ] :
    (dehomSubst i₀ : MvPolynomial (σ ⊕ Λ) K →ₐ[K] MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K) =
      MvPolynomial.aeval (Sum.elim
        (fun j ↦ MvPolynomial.X (Sum.inl j))
        (fun i ↦ if h : i = i₀ then 1 else MvPolynomial.X (Sum.inr ⟨i, h⟩))) := (rfl)

@[simp, grind =]
theorem dehomSubst_X_inl (i₀ : Λ) [DecidableEq Λ] (j : σ) :
    (dehomSubst i₀ : MvPolynomial (σ ⊕ Λ) K →ₐ[K] MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)
      (MvPolynomial.X (Sum.inl j)) = MvPolynomial.X (Sum.inl j) := by
  simp [dehomSubst_def]

@[simp, grind =]
theorem dehomSubst_X_inr_self (i₀ : Λ) [DecidableEq Λ] :
    (dehomSubst i₀ : MvPolynomial (σ ⊕ Λ) K →ₐ[K] MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)
      (MvPolynomial.X (Sum.inr i₀)) = 1 := by
  simp [dehomSubst_def]

@[simp, grind =]
theorem dehomSubst_X_inr_ne (i₀ : Λ) [DecidableEq Λ] {i : Λ} (hi : i ≠ i₀) :
    (dehomSubst i₀ : MvPolynomial (σ ⊕ Λ) K →ₐ[K] MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)
      (MvPolynomial.X (Sum.inr i)) = MvPolynomial.X (Sum.inr ⟨i, hi⟩) := by
  simp [dehomSubst_def, hi]

/-- If `s : Λ → MvPolynomial σ K` generates `I`, then `dehomBlowupAlgHom s hs i₀` is
surjective onto the affine blowup algebra `I.affineBlowup (s i₀) (Localization.Away (s i₀))`. -/
theorem dehomBlowupAlgHom_surjective (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) (i₀ : Λ) :
    Function.Surjective (dehomBlowupAlgHom s hs i₀) := by
  classical
  have hmem_range : ∀ z : Localization.Away (s i₀),
      z ∈ I.affineBlowup (s i₀) (Localization.Away (s i₀)) →
        ∃ p, ((dehomBlowupAlgHom s hs i₀ p :
          I.affineBlowup (s i₀) (Localization.Away (s i₀))) : Localization.Away (s i₀)) = z := by
    intro z hz
    rw [Ideal.affineBlowup_eq_adjoin_of_span_eq hspan] at hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i = i₀
      · subst hi; exact ⟨1, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inr ⟨i, hi⟩), by simp⟩
    · intro r; exact ⟨MvPolynomial.rename Sum.inl r, by simp⟩
    · rintro x y _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p + q, by simp [hp, hq]⟩
    · rintro x y _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p * q, by simp [hp, hq]⟩
  intro y
  obtain ⟨p, hp⟩ := hmem_range y.1 y.2
  exact ⟨p, Subtype.ext hp⟩

end AlgHoms

section KernelDehomogenization

private noncomputable def reesEvalInv {R : Type*} [CommRing R] (I : Ideal R) (a : R) :
    reesAlgebra I →ₐ[R] Localization.Away a :=
  (Polynomial.aeval (IsLocalization.Away.invSelf a)).comp (reesAlgebra I).val

private theorem reesEvalInv_of_mem_grade {R : Type*} [CommRing R] {I : Ideal R} {a : R}
    {d : ℕ} {x : reesAlgebra I} (hx : x ∈ reesAlgebra.grade I d) :
    algebraMap R (Localization.Away a) a ^ d * reesEvalInv I a x =
      algebraMap R (Localization.Away a) ((x : Polynomial R).coeff d) := by
  have hev : reesEvalInv I a x =
      algebraMap R (Localization.Away a) ((x : Polynomial R).coeff d) *
        IsLocalization.Away.invSelf a ^ d := by
    simpa [reesEvalInv] using
      congrArg (Polynomial.aeval (IsLocalization.Away.invSelf a))
        (reesAlgebra.mem_grade_iff_monomial_coeff.mp hx).symm
  rw [hev, mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private theorem eq_zero_of_mem_grade_of_reesEvalInv_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} {a : R} (ha : a ≠ 0) {d : ℕ} {x : reesAlgebra I}
    (hx : x ∈ reesAlgebra.grade I d) (h0 : reesEvalInv I a x = 0) : x = 0 := by
  have hmap : algebraMap R (Localization.Away a) ((x : Polynomial R).coeff d) = 0 := by
    rw [← reesEvalInv_of_mem_grade (a := a) hx, h0, mul_zero]
  have hinj : Function.Injective (algebraMap R (Localization.Away a)) :=
    IsLocalization.injective (Localization.Away a) (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  have hcoeff0 : ((x : Polynomial R).coeff d) = 0 := hinj (hmap.trans (map_zero _).symm)
  apply Subtype.ext
  rw [← reesAlgebra.mem_grade_iff_monomial_coeff.mp hx, hcoeff0, map_zero]
  exact (ZeroMemClass.coe_zero _).symm

private theorem val_dehomBlowupAlgHom_comp_dehomSubst {K σ Λ : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (i₀ : Λ) [DecidableEq Λ] (G : MvPolynomial (σ ⊕ Λ) K) :
    ((dehomBlowupAlgHom s hs i₀ (dehomSubst i₀ G) :
        I.affineBlowup (s i₀) (Localization.Away (s i₀))) : Localization.Away (s i₀)) =
      reesEvalInv I (s i₀) (reesEval s hs G) := by
  let S := Localization.Away (s i₀)
  let lhs : MvPolynomial (σ ⊕ Λ) K →ₐ[K] S :=
    ((I.affineBlowup (s i₀) S).val.restrictScalars K).comp
      ((dehomBlowupAlgHom s hs i₀).comp (dehomSubst i₀))
  let rhs : MvPolynomial (σ ⊕ Λ) K →ₐ[K] S :=
    ((reesEvalInv I (s i₀)).restrictScalars K).comp (reesEval s hs)
  change lhs G = rhs G
  suffices lhs = rhs by rw [this]
  refine MvPolynomial.algHom_ext fun v ↦ ?_
  rcases v with j | i
  · simp [lhs, rhs, AlgHom.commutes]
  · by_cases hi : i = i₀
    · subst hi; simp [lhs, rhs, reesEvalInv, IsLocalization.Away.mul_invSelf]
    · simp [lhs, rhs, hi, reesEvalInv, Polynomial.aeval_monomial, algebraMap_mul_invSelf]

private def inrDegree {σ α : Type*} (m : (σ ⊕ α) →₀ ℕ) : ℕ :=
  m.sum fun v e ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ e) v

private theorem inrDegree_single_inr {σ α : Type*} (i : α) (e : ℕ) :
    inrDegree (Finsupp.single (Sum.inr i : σ ⊕ α) e) = e := by
  rw [inrDegree, Finsupp.sum_single_index (by rfl)]; rfl

private theorem inrDegree_add {σ α : Type*} (a b : (σ ⊕ α) →₀ ℕ) :
    inrDegree (a + b) = inrDegree a + inrDegree b :=
  Finsupp.sum_add_index' (fun v ↦ by cases v <;> rfl) (fun v _ _ ↦ by cases v <;> simp)

private theorem reesEval_monomial_mem_grade {K σ Λ : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (μ : (σ ⊕ Λ) →₀ ℕ) (c : K) :
    reesEval s hs (MvPolynomial.monomial μ c) ∈ reesAlgebra.grade I (inrDegree μ) := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hc : algebraMap K (reesAlgebra I) c ∈ reesAlgebra.grade I 0 := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (reesAlgebra I)]
    exact reesAlgebra.mem_grade_iff.mpr ⟨MvPolynomial.C c, by simp, by simp⟩
  have hprod : (Finsupp.prod μ fun v e ↦ (reesEval s hs (MvPolynomial.X v)) ^ e) ∈
      reesAlgebra.grade I (inrDegree μ) := by
    rw [Finsupp.prod, inrDegree, Finsupp.sum]
    induction μ.support using Finset.induction_on with
    | empty => simpa using (SetLike.GradedOne.one_mem : (1 : reesAlgebra I) ∈ reesAlgebra.grade I 0)
    | @insert v t hvt ih =>
      rw [Finset.prod_insert hvt, Finset.sum_insert hvt]
      have hv : (reesEval s hs (MvPolynomial.X v)) ^ μ v ∈
          reesAlgebra.grade I (Sum.elim (fun _ ↦ 0) (fun _ ↦ μ v) v) := by
        rcases v with j | i
        · simp only [Sum.elim_inl, reesEval_X_inl, ← map_pow]
          exact reesAlgebra.mem_grade_iff.mpr ⟨MvPolynomial.X j ^ μ (Sum.inl j), by simp, by simp⟩
        · simp only [Sum.elim_inr, reesEval_X_inr]
          simpa using SetLike.pow_mem_graded (μ (Sum.inr i))
            (reesAlgebra.monomialDegreeOne_mem_grade (hs i))
      exact SetLike.GradedMul.mul_mem hv ih
  simpa [map_finsuppProd] using SetLike.GradedMul.mul_mem hc hprod

private theorem dehomSubst_monomial_lift {K σ Λ : Type*} [CommRing K] (i₀ : Λ) [DecidableEq Λ]
    (m : (σ ⊕ {i : Λ // i ≠ i₀}) →₀ ℕ) (k : ℕ) (c : K) :
    (dehomSubst i₀ : MvPolynomial (σ ⊕ Λ) K →ₐ[K] MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)
      (MvPolynomial.monomial
        (m.mapDomain (Sum.map id Subtype.val) + Finsupp.single (Sum.inr i₀) k) c) =
      MvPolynomial.monomial m c := by
  let ι : σ ⊕ {i : Λ // i ≠ i₀} → σ ⊕ Λ := Sum.map id Subtype.val
  have hmap : MvPolynomial.monomial (m.mapDomain ι + Finsupp.single (Sum.inr i₀) k) c =
      MvPolynomial.rename ι (MvPolynomial.monomial m c) *
        (MvPolynomial.X (Sum.inr i₀) : MvPolynomial (σ ⊕ Λ) K) ^ k := by
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmap, map_mul, map_pow, dehomSubst_X_inr_self, one_pow, mul_one]
  have hcomp : (dehomSubst i₀).comp (MvPolynomial.rename ι) =
      AlgHom.id K (MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    rcases v with j | ⟨i, hi⟩
    · simp [ι]
    · simp [ι, hi]
  exact AlgHom.congr_fun hcomp (MvPolynomial.monomial m c)

private theorem inrDegree_mapDomain_add_single {σ Λ : Type*} (i₀ : Λ)
    (m : (σ ⊕ {i : Λ // i ≠ i₀}) →₀ ℕ) (k : ℕ) :
    inrDegree (m.mapDomain (Sum.map id Subtype.val) + Finsupp.single (Sum.inr i₀) k) =
      inrDegree m + k := by
  classical
  rw [inrDegree_add, inrDegree_single_inr]
  congr 1
  unfold inrDegree
  rw [Finsupp.sum_mapDomain_index (fun v ↦ by cases v <;> rfl)
    (fun v _ _ ↦ by cases v <;> simp)]
  exact Finsupp.sum_congr fun v _ ↦ by cases v <;> rfl

private theorem reesEval_monomial_mem_grade_of_eq {K σ Λ : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (μ : (σ ⊕ Λ) →₀ ℕ) (c : K) {d : ℕ} (hd : inrDegree μ = d) :
    reesEval s hs (MvPolynomial.monomial μ c) ∈ reesAlgebra.grade I d :=
  hd ▸ reesEval_monomial_mem_grade s hs μ c

/-- **Kernel of the dehomogenized chart presentation.** Over an integral domain `K`, whenever
`s i₀ ≠ 0`, the kernel of `dehomBlowupAlgHom s hs i₀` is the image of `RingHom.ker (reesEval s hs)`
under the dehomogenization substitution `dehomSubst i₀` (`T_{i₀} ↦ 1`). -/
theorem ker_dehomBlowupAlgHom_eq_map {K σ Λ : Type*} [CommRing K] [IsDomain K]
    {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (i₀ : Λ) [DecidableEq Λ] (hs₀ : s i₀ ≠ 0) :
    RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom =
      (RingHom.ker (reesEval s hs).toRingHom).map (dehomSubst i₀).toRingHom := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hg
    let d : ℕ := g.support.sup inrDegree
    let G : MvPolynomial (σ ⊕ Λ) K :=
      ∑ m ∈ g.support, MvPolynomial.monomial
        (m.mapDomain (Sum.map id Subtype.val) + Finsupp.single (Sum.inr i₀) (d - inrDegree m))
        (g.coeff m)
    have hG_dehom : dehomSubst i₀ G = g := by
      simp only [G, map_sum, dehomSubst_monomial_lift]
      exact (MvPolynomial.as_sum g).symm
    have hG_grade : reesEval s hs G ∈ reesAlgebra.grade I d := by
      simp only [G, map_sum]
      refine Submodule.sum_mem _ fun m hm ↦ reesEval_monomial_mem_grade_of_eq s hs _ _ ?_
      rw [inrDegree_mapDomain_add_single, Nat.add_sub_of_le (Finset.le_sup hm)]
    have hev0 : reesEvalInv I (s i₀) (reesEval s hs G) = 0 := by
      rw [← val_dehomBlowupAlgHom_comp_dehomSubst s hs i₀ G, hG_dehom, hg]
      exact ZeroMemClass.coe_zero _
    have hG_ker : G ∈ RingHom.ker (reesEval s hs).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      exact eq_zero_of_mem_grade_of_reesEvalInv_eq_zero hs₀ hG_grade hev0
    rw [← hG_dehom]
    exact Ideal.mem_map_of_mem (dehomSubst i₀).toRingHom hG_ker
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hG
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    refine Subtype.ext ((val_dehomBlowupAlgHom_comp_dehomSubst s hs i₀ G).trans ?_)
    rw [hG, map_zero]
    exact (ZeroMemClass.coe_zero _).symm

end KernelDehomogenization

section DimensionAndHeight

/-- For any ideal `I` of a polynomial ring `MvPolynomial σ K` over a field `K` (`σ` finite) and any
nonzero `a : MvPolynomial σ K`, the affine blowup algebra `I.affineBlowup a (Localization.Away a)`
has Krull dimension `Fintype.card σ`. -/
theorem ringKrullDim_affineBlowup_mvPolynomial {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) {a : MvPolynomial σ K} (ha : a ≠ 0) :
    ringKrullDim (I.affineBlowup a (Localization.Away a)) = Fintype.card σ := by
  classical
  let R := MvPolynomial σ K
  let S := Localization.Away a
  let A := I.affineBlowup a S
  have hle : Submonoid.powers a ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have hinjS : Function.Injective (algebraMap R S) := IsLocalization.injective S hle
  have : IsDomain S := IsLocalization.isDomain_localization hle
  have : IsDomain A := Subalgebra.isDomain A
  have hinjA : Function.Injective (algebraMap R A) := fun x y hxy ↦
    hinjS (congrArg Subtype.val hxy)
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinjA
  have hS_alg : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S (Submonoid.powers a)
  have : Algebra.IsAlgebraic R A := ⟨fun x ↦ by
    obtain ⟨p, hp0, hpx⟩ := hS_alg.isAlgebraic x.1
    refine ⟨p, hp0, Subtype.ext ?_⟩
    simpa [Polynomial.aeval_algHom_apply] using hpx⟩
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian I
  have hA_fg_R : Algebra.FiniteType R A :=
    ⟨(Subalgebra.fg_top A).mpr ⟨T.image (fun y ↦ (divBy y a : S)), by
      rw [Finset.coe_image, ← Ideal.affineBlowup_eq_adjoin_of_span_eq hT]⟩⟩
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K R) hA_fg_R
  rw [← TauCeti.ringKrullDim_eq_of_isAlgebraic K R A,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]

/-- The presentation kernel `RingHom.ker (dehomBlowupAlgHom s hs i₀)` is a prime ideal of height
`Fintype.card Λ - 1` whenever `s : Λ → MvPolynomial σ K` generates `I` and `s i₀ ≠ 0`. -/
theorem height_ker_dehomBlowupAlgHom {K σ Λ : Type*} [Field K] [Finite σ] [Fintype Λ]
    {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) (i₀ : Λ) (hs₀ : s i₀ ≠ 0) :
    (RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom).height =
      ((Fintype.card Λ - 1 : ℕ) : ℕ∞) := by
  classical
  cases nonempty_fintype σ
  let R := MvPolynomial σ K
  let S := Localization.Away (s i₀)
  let A := I.affineBlowup (s i₀) S
  let P := MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K
  let J := RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom
  have hle : Submonoid.powers (s i₀) ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hs₀
  have : IsDomain S := IsLocalization.isDomain_localization hle
  have : IsDomain A := Subalgebra.isDomain A
  have : J.IsPrime := RingHom.ker_isPrime (dehomBlowupAlgHom s hs i₀).toRingHom
  let e : (P ⧸ J) ≃ₐ[K] A :=
    Ideal.quotientKerAlgEquivOfSurjective (dehomBlowupAlgHom_surjective s hs hspan i₀)
  have hdim_quot : ringKrullDim (P ⧸ J) = Fintype.card σ := by
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    exact ringKrullDim_affineBlowup_mvPolynomial I hs₀
  have hdim_P : ringKrullDim P = Fintype.card (σ ⊕ {i : Λ // i ≠ i₀}) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]
  have hcard_ne : Fintype.card {i : Λ // i ≠ i₀} = Fintype.card Λ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K J
  rw [hdim_quot, hdim_P, Fintype.card_sum, hcard_ne] at hsum
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := J))
  rw [← hh] at hsum ⊢
  have hsum_nat : h + Fintype.card σ = Fintype.card σ + (Fintype.card Λ - 1) := by
    have h1 : ((h + Fintype.card σ : ℕ) : WithBot ℕ∞) =
        ((Fintype.card σ + (Fintype.card Λ - 1) : ℕ) : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hsum
    exact Nat.cast_injective (WithBot.coe_injective h1)
  have hh_eq : h = Fintype.card Λ - 1 := by omega
  rw [hh_eq]

end DimensionAndHeight

end DehomogenizationPresentation

section JacobianNonSmoothnessCriterion

private theorem dehomSubst_monomial_eq {K σ Λ : Type*} [CommRing K] (i₀ : Λ) [DecidableEq Λ]
    (μ : (σ ⊕ Λ) →₀ ℕ) (c : K) :
    (dehomSubst i₀ : MvPolynomial (σ ⊕ Λ) K →ₐ[K] MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)
      (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial
        (μ.comapDomain (Sum.map id Subtype.val)
          (Function.Injective.sumMap Function.injective_id Subtype.val_injective).injOn) c := by
  let ι : σ ⊕ {i : Λ // i ≠ i₀} → σ ⊕ Λ := Sum.map id Subtype.val
  have hι_inj : Function.Injective ι :=
    Function.Injective.sumMap Function.injective_id Subtype.val_injective
  have hdecomp : μ = (μ.comapDomain ι hι_inj.injOn).mapDomain ι +
      Finsupp.single (Sum.inr i₀) (μ (Sum.inr i₀)) := by
    ext v
    rcases v with j | i
    · have hmem : Sum.inl j = ι (Sum.inl j) := rfl
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), add_zero, hmem,
        Finsupp.mapDomain_apply_of_injective hι_inj, Finsupp.comapDomain_apply]
    · by_cases hi : i = i₀
      · subst i
        have hnot : Sum.inr i₀ ∉ Set.range ι := by
          rintro ⟨j | ⟨k, hk⟩, h⟩
          · cases h
          · exact hk (Sum.inr.inj h)
        rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, zero_add,
          Finsupp.single_eq_same]
      · have hmem : Sum.inr i = ι (Sum.inr ⟨i, hi⟩) := rfl
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp [hi]), add_zero, hmem,
          Finsupp.mapDomain_apply_of_injective hι_inj, Finsupp.comapDomain_apply]
  conv_lhs => rw [hdecomp]
  exact dehomSubst_monomial_lift i₀ (μ.comapDomain ι hι_inj.injOn) (μ (Sum.inr i₀)) c

private theorem exists_coeff_of_dehomSubst_coeff_single_ne_zero {K σ Λ : Type*} [CommRing K]
    (i₀ : Λ) [DecidableEq Λ] (G : MvPolynomial (σ ⊕ Λ) K) (v : σ ⊕ {i : Λ // i ≠ i₀})
    (hcoeff : (dehomSubst i₀ G).coeff (Finsupp.single v 1) ≠ 0) :
    ∃ l : ℕ, G.coeff
      (Finsupp.single (Sum.map id Subtype.val v) 1 + l • Finsupp.single (Sum.inr i₀) 1) ≠ 0 := by
  classical
  let ι : σ ⊕ {i : Λ // i ≠ i₀} → σ ⊕ Λ := Sum.map id Subtype.val
  have hι_inj : Function.Injective ι :=
    Function.Injective.sumMap Function.injective_id Subtype.val_injective
  have hsum : (dehomSubst i₀ G).coeff (Finsupp.single v 1) =
      ∑ μ ∈ G.support,
        (MvPolynomial.monomial (μ.comapDomain ι hι_inj.injOn) (G.coeff μ)).coeff
          (Finsupp.single v 1) := by
    conv_lhs => rw [MvPolynomial.as_sum G, map_sum]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [dehomSubst_monomial_eq i₀ μ (G.coeff μ)]
  rw [hsum] at hcoeff
  obtain ⟨μ, hμ_supp, hμ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [MvPolynomial.coeff_monomial] at hμ_ne
  split_ifs at hμ_ne with heq
  · refine ⟨μ (Sum.inr i₀), ?_⟩
    have hμ_eq : μ = Finsupp.single (ι v) 1 + μ (Sum.inr i₀) • Finsupp.single (Sum.inr i₀) 1 := by
      ext w
      rcases w with j | i
      · have hw : Sum.inl j = ι (Sum.inl j) := rfl
        have hc := Finsupp.ext_iff.mp heq (Sum.inl j)
        rw [Finsupp.comapDomain_apply] at hc
        rw [hw, hc]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        have hne_i0 : (Sum.inr i₀ : σ ⊕ Λ) ≠ ι (Sum.inl j) := by simp [ι]
        by_cases h : v = Sum.inl j
        · subst h; simp [hne_i0]
        · simp [h, hι_inj.ne h, hne_i0]
      · by_cases hi : i = i₀
        · subst i
          have hne : ι v ≠ Sum.inr i₀ := by
            rcases v with j | ⟨k, hk⟩
            · simp [ι]
            · simp [ι, hk]
          simp [hne]
        · have hw : Sum.inr i = ι (Sum.inr ⟨i, hi⟩) := rfl
          have hc := Finsupp.ext_iff.mp heq (Sum.inr ⟨i, hi⟩)
          rw [Finsupp.comapDomain_apply] at hc
          rw [hw, hc]
          simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          have hne_i0 : (Sum.inr i₀ : σ ⊕ Λ) ≠ ι (Sum.inr ⟨i, hi⟩) := by simp [ι, Ne.symm hi]
          by_cases h : v = Sum.inr ⟨i, hi⟩
          · subst h; simp [hne_i0]
          · simp [h, hι_inj.ne h, hne_i0]
    rw [← hμ_eq]
    exact MvPolynomial.mem_support_iff.mp hμ_supp
  · exact (hμ_ne rfl).elim

private theorem dehomSubst_map_coordPrimeIdeal_le {K σ Λ : Type*} [CommRing K]
    (i₀ : Λ) [DecidableEq Λ] :
    (MvPolynomial.coordPrimeIdeal K ({Sum.inr i₀}ᶜ : Set (σ ⊕ Λ))).map
        (dehomSubst i₀).toRingHom ≤
      MvPolynomial.coordPrimeIdeal K (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀})) := by
  rw [MvPolynomial.coordPrimeIdeal_def, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
  rcases ζ with j | i
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, dehomSubst_X_inl,
      MvPolynomial.coordPrimeIdeal_def]
    exact Ideal.subset_span (Set.mem_image_of_mem MvPolynomial.X (Set.mem_univ (Sum.inl j)))
  · have hi : i ≠ i₀ := fun h ↦ hζ (by simp [h])
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, dehomSubst_X_inr_ne i₀ hi,
      MvPolynomial.coordPrimeIdeal_def]
    exact Ideal.subset_span
      (Set.mem_image_of_mem MvPolynomial.X (Set.mem_univ (Sum.inr (⟨i, hi⟩ : {i : Λ // i ≠ i₀}))))

private theorem not_isRegularLocalRing_of_ringEquiv_quotient {P A : Type*} [CommRing P]
    [CommRing A] {J p₀ : Ideal P} [p₀.IsPrime] (hJp₀ : J ≤ p₀) (e : (P ⧸ J) ≃+* A)
    (hnot : ¬ IsRegularLocalRing
      (Localization.AtPrime p₀ ⧸ J.map (algebraMap P (Localization.AtPrime p₀)))) :
    ∃ q : PrimeSpectrum A, ¬ IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  have : (p₀.map (Ideal.Quotient.mk J)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJp₀
  have hnot_quot : ¬ IsRegularLocalRing (Localization.AtPrime (p₀.map (Ideal.Quotient.mk J))) :=
    fun h ↦ hnot ((Ideal.isRegularLocalRing_localization_quotient_iff J p₀ hJp₀).mp h)
  let qI : Ideal A := (p₀.map (Ideal.Quotient.mk J)).map e.toRingHom
  have : qI.IsPrime := Ideal.map_isPrime_of_equiv e
  refine ⟨⟨qI, inferInstance⟩, fun h ↦ ?_⟩
  have hmap : (Ideal.primeCompl (p₀.map (Ideal.Quotient.mk J))).map e.toMonoidHom =
      qI.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      change e.toRingHom x ∈ qI at hy
      have hx' : x ∈ qI.comap e.toRingHom := Ideal.mem_comap.mpr hy
      rw [show qI.comap e.toRingHom = p₀.map (Ideal.Quotient.mk J) from
        Ideal.comap_map_of_bijective _ e.bijective] at hx'
      exact hx hx'
    · intro hy
      refine ⟨e.symm y, fun hx ↦ hy ?_, e.apply_symm_apply y⟩
      simpa [qI] using Ideal.mem_map_of_mem e.toRingHom hx
  let eloc : Localization.AtPrime (p₀.map (Ideal.Quotient.mk J)) ≃+*
      Localization.AtPrime qI :=
    IsLocalization.ringEquivOfRingEquiv _ _ e hmap
  exact hnot_quot (.of_ringEquiv eloc.symm)

private theorem dehom_jacobianCols_eq_zero {K σ Λ m : Type*} [CommRing K] [IsDomain K]
    (i₀ : Λ) [DecidableEq Λ] (F : m → MvPolynomial (σ ⊕ Λ) K)
    (hfp₀ : Ideal.span (Set.range fun k ↦ dehomSubst i₀ (F k)) ≤
      MvPolynomial.coordPrimeIdeal K (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀})))
    (T : Finset (σ ⊕ Λ))
    (hT : ∀ ζ : σ ⊕ Λ, ζ ≠ Sum.inr i₀ →
      (∃ (k : m) (l : ℕ),
        (F k).coeff (Finsupp.single ζ 1 + l • Finsupp.single (Sum.inr i₀) 1) ≠ 0) →
      ζ ∈ T) :
    let ι : σ ⊕ {i : Λ // i ≠ i₀} → σ ⊕ Λ := Sum.map id Subtype.val
    let hι_inj : Function.Injective ι :=
      Function.Injective.sumMap Function.injective_id Subtype.val_injective
    ∀ v ∉ T.preimage ι hι_inj.injOn, ∀ k : m,
      MvPolynomial.jacobianMatrixOver
        (MvPolynomial.coordPrimeIdeal K (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀}))).ResidueField
        (fun k ↦ dehomSubst i₀ (F k)) k v = 0 := by
  intro ι hι_inj v hv
  by_contra hne
  have hcol : (fun k ↦ MvPolynomial.jacobianMatrixOver
      (MvPolynomial.coordPrimeIdeal K (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀}))).ResidueField
      (fun k ↦ dehomSubst i₀ (F k)) k v) ≠ 0 :=
    fun h0 ↦ hne fun k ↦ congrFun h0 k
  obtain ⟨-, k, u, hu, hcoeff⟩ :=
    (MvPolynomial.jacobianCol_coordPrimeIdeal_ne_zero_iff hfp₀ v).mp hcol
  have hu0 : u = 0 := by ext w; exact hu w (Set.mem_univ w)
  rw [hu0, zero_add] at hcoeff
  obtain ⟨l, hl⟩ := exists_coeff_of_dehomSubst_coeff_single_ne_zero i₀ (F k) v hcoeff
  have hι_ne : ι v ≠ Sum.inr i₀ := by
    rcases v with j | ⟨i, hi⟩
    · simp [ι]
    · simp [ι, hi]
  exact hv (Finset.mem_preimage.mpr (hT (ι v) hι_ne ⟨k, l, hl⟩))

/-- **One-shot Jacobian non-smoothness criterion for blowups of polynomial ideals over perfect
fields.** Let `K` be a perfect field, `I = Ideal.span (Set.range s)` in `MvPolynomial σ K` with
`s i₀ ≠ 0`, and `F : m → MvPolynomial (σ ⊕ Λ) K` a finite generating family of the Rees ideal
`E = RingHom.ker (reesEval s hs)`. Suppose:
1. `E ≤ MvPolynomial.coordPrimeIdeal K {Sum.inr i₀}ᶜ` (the dehomogenized chart passes through the
   origin `p₀ = (X_j, T_i / T_{i₀})_{i ≠ i₀}`), and
2. a finset `T : Finset (σ ⊕ Λ)` of cardinality strictly less than `Fintype.card Λ - 1` contains
   every variable `ζ ≠ Sum.inr i₀` appearing linearly times a power of `T_{i₀}` in some `F k`.

Then the localized quotient at `p₀` is not a regular local ring, the blowup scheme
`Proj (reesAlgebra.grade I)` is not regular, and `blowupToSpecBase K I` is not smooth. -/
theorem not_isRegular_and_not_smooth_proj_reesAlgebra_of_jacobianCols_subset
    {K σ : Type u} {Λ m : Type*} [Field K] [PerfectField K]
    [Finite σ] [Fintype Λ] [Finite m]
    {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) (i₀ : Λ) (hs₀ : s i₀ ≠ 0)
    (F : m → MvPolynomial (σ ⊕ Λ) K)
    (hF : Ideal.span (Set.range F) = RingHom.ker (reesEval s hs).toRingHom)
    (hE : RingHom.ker (reesEval s hs).toRingHom ≤
      MvPolynomial.coordPrimeIdeal K ({Sum.inr i₀}ᶜ : Set (σ ⊕ Λ)))
    (T : Finset (σ ⊕ Λ)) (hTcard : T.card < Fintype.card Λ - 1)
    (hT : ∀ ζ : σ ⊕ Λ, ζ ≠ Sum.inr i₀ →
      (∃ (k : m) (l : ℕ),
        (F k).coeff (Finsupp.single ζ 1 + l • Finsupp.single (Sum.inr i₀) 1) ≠ 0) →
      ζ ∈ T) :
    ¬ IsRegularLocalRing
        (Localization.AtPrime (MvPolynomial.coordPrimeIdeal K
            (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀}))) ⧸
          (RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom).map
            (algebraMap (MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)
              (Localization.AtPrime (MvPolynomial.coordPrimeIdeal K
                (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀})))))) ∧
      ¬ IsRegular (Proj (reesAlgebra.grade I)) ∧
      ¬ AlgebraicGeometry.Smooth (blowupToSpecBase K I) := by
  classical
  let f : m → MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K := fun k ↦ dehomSubst i₀ (F k)
  let ι : σ ⊕ {i : Λ // i ≠ i₀} → σ ⊕ Λ := Sum.map id Subtype.val
  have hι_inj : Function.Injective ι :=
    Function.Injective.sumMap Function.injective_id Subtype.val_injective
  have hker_eq := ker_dehomBlowupAlgHom_eq_map s hs i₀ hs₀
  have hJ_eq_span : RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom =
      Ideal.span (Set.range f) := by
    rw [hker_eq, ← hF, Ideal.map_span]
    congr 1; ext x; simp [f]
  have hJp₀ : RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom ≤
      MvPolynomial.coordPrimeIdeal K (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀})) :=
    hker_eq ▸ (Ideal.map_mono hE).trans (dehomSubst_map_coordPrimeIdeal_le i₀)
  have hfp₀ := hJ_eq_span ▸ hJp₀
  let T' : Finset (σ ⊕ {i : Λ // i ≠ i₀}) := T.preimage ι hι_inj.injOn
  have hT'_card : T'.card ≤ T.card :=
    Finset.card_le_card_of_injOn ι (fun v hv ↦ Finset.mem_preimage.mp hv) hι_inj.injOn
  have hcols := dehom_jacobianCols_eq_zero i₀ F hfp₀ T hT
  have : IsDomain (Localization.Away (s i₀)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs₀)
  have : IsDomain (I.affineBlowup (s i₀) (Localization.Away (s i₀))) := Subalgebra.isDomain _
  have : (RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom).IsPrime :=
    RingHom.ker_isPrime (dehomBlowupAlgHom s hs i₀).toRingHom
  have hdisj : Disjoint
      ((MvPolynomial.coordPrimeIdeal K (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀}))).primeCompl :
        Set (MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K))
      (RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom :
        Set (MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)) :=
    Set.disjoint_left.mpr fun x hx hxJ ↦ hx (hJp₀ hxJ)
  have hcard : (T'.card : ℕ∞) <
      ((RingHom.ker (dehomBlowupAlgHom s hs i₀).toRingHom).map
        (algebraMap (MvPolynomial (σ ⊕ {i : Λ // i ≠ i₀}) K)
          (Localization.AtPrime (MvPolynomial.coordPrimeIdeal K
            (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀})))))).height := by
    rw [IsLocalization.height_map_of_disjoint _ _ hdisj,
      height_ker_dehomBlowupAlgHom s hs hspan i₀ hs₀]
    exact Nat.cast_lt.mpr (lt_of_le_of_lt hT'_card hTcard)
  have hnot_loc := MvPolynomial.not_isRegularLocalRing_quotient_of_jacobianCols_subset
    (MvPolynomial.coordPrimeIdeal K (Set.univ : Set (σ ⊕ {i : Λ // i ≠ i₀})))
    f hfp₀ hJp₀ (by rw [hJ_eq_span]) T' hcols hcard
  let e := (Ideal.quotientKerAlgEquivOfSurjective
    (dehomBlowupAlgHom_surjective s hs hspan i₀)).toRingEquiv
  obtain ⟨q, hnot_A⟩ := not_isRegularLocalRing_of_ringEquiv_quotient hJp₀ e hnot_loc
  have hnot_reg : ¬ IsRegular (Proj (reesAlgebra.grade I)) :=
    not_isRegular_proj_reesAlgebra_of_not_isRegularLocalRing_affineBlowup
      (Localization.Away (s i₀)) (hs i₀) q hnot_A
  exact ⟨hnot_loc, hnot_reg, not_smooth_of_not_isRegular (blowupToSpecBase K I) hnot_reg⟩

end JacobianNonSmoothnessCriterion

section Witnesses

/-- The ideal `(X₀², X₁²) ⊆ K[X₀, X₁]`, whose blowup has a Whitney-umbrella singularity on its
coordinate charts. -/
noncomputable def squareAxesIdeal (K : Type u) [CommRing K] : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2, MvPolynomial.X 1 ^ 2}

theorem squareAxesIdeal_def (K : Type u) [CommRing K] :
    squareAxesIdeal K =
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2, MvPolynomial.X 1 ^ 2} := (rfl)

private noncomputable def squareAxesGen (K : Type u) [CommRing K] :
    Fin 2 → MvPolynomial (Fin 2) K :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]

private theorem squareAxesGen_mem (K : Type u) [CommRing K] (i : Fin 2) :
    squareAxesGen K i ∈ squareAxesIdeal K := by
  fin_cases i
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private noncomputable def squareAxesRel (K : Type u) [CommRing K] :
    MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  MvPolynomial.X (Sum.inl (1 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr (0 : Fin 2)) -
    MvPolynomial.X (Sum.inl (0 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr (1 : Fin 2))

private theorem reesEval_squareAxesRel {K : Type u} [CommRing K] :
    reesEval (squareAxesGen K) (squareAxesGen_mem K) (squareAxesRel K) = 0 := by
  apply Subtype.ext
  simp only [squareAxesRel, map_sub, map_mul, map_pow, reesEval_X_inl, reesEval_X_inr,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
    reesAlgebra.coe_monomialDegreeOne, Polynomial.algebraMap_eq, ZeroMemClass.coe_zero]
  rw [← Polynomial.C_pow, ← Polynomial.C_pow, Polynomial.C_mul_monomial,
    Polynomial.C_mul_monomial]
  simp [squareAxesGen, mul_comm]

private theorem prime_squareAxesRel {K : Type u} [Field K] :
    Prime (squareAxesRel K) := by
  classical
  let equivIdx : Fin 2 ⊕ Fin 2 ≃ Option (Fin 3) :=
    { toFun := Sum.elim (fun j ↦ match j with | 0 => some 0 | 1 => some 1)
        (fun i ↦ match i with | 0 => none | 1 => some 2)
      invFun := fun o ↦ match o with
        | none => Sum.inr 0 | some 0 => Sum.inl 0 | some 1 => Sum.inl 1 | some 2 => Sum.inr 1
      left_inv := fun v ↦ by
        rcases v with j | i
        · fin_cases j <;> rfl
        · fin_cases i <;> rfl
      right_inv := fun o ↦ by
        rcases o with _ | i
        · rfl
        · fin_cases i <;> rfl }
  let e : MvPolynomial (Fin 2 ⊕ Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 3) K) :=
    (MvPolynomial.renameEquiv K equivIdx).trans (MvPolynomial.optionEquivLeft K (Fin 3))
  suffices hirr : Irreducible (e (squareAxesRel K)) by
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
      ((MulEquiv.irreducible_iff (f := e.toRingEquiv.toMulEquiv)).mp hirr)
  let a : MvPolynomial (Fin 3) K := MvPolynomial.X 1 ^ 2
  let b : MvPolynomial (Fin 3) K := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2
  have he : e (squareAxesRel K) = Polynomial.C a * Polynomial.X - Polynomial.C b := by
    simp [e, squareAxesRel, equivIdx, a, b]
  have ha0 : a ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 1)
  have hdeg1 : (e (squareAxesRel K)).natDegree = 1 := by
    rw [he, sub_eq_add_neg, ← map_neg]
    have hlt : (Polynomial.C (-b)).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X a ha0]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_C_mul_X a ha0]
  have hprimeX1 : Prime (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) := by
    rw [← Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 1)]
    have hEq : Ideal.span {(MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K)} =
        MvPolynomial.coordPrimeIdeal K {1} := by
      rw [MvPolynomial.coordPrimeIdeal_def, Set.image_singleton]
    rw [hEq]; infer_instance
  have hunit_of_dvd : ∀ c : MvPolynomial (Fin 3) K, c ∣ a → c ∣ b → IsUnit c := by
    intro c hca hcb
    by_contra hnu
    have hc0 : c ≠ 0 := fun h0 ↦ ha0 (zero_dvd_iff.mp (h0 ▸ hca))
    obtain ⟨π, hπ_irr, hπc⟩ := WfDvdMonoid.exists_irreducible_factor hnu hc0
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    have hπX1 : π ∣ MvPolynomial.X (1 : Fin 3) := hπ_prime.dvd_of_dvd_pow (hπc.trans hca)
    obtain ⟨u, hu⟩ := hπX1
    have hu_unit : IsUnit u :=
      (hprimeX1.irreducible.isUnit_or_isUnit hu).resolve_left hπ_prime.not_isUnit
    have hX1π : MvPolynomial.X (1 : Fin 3) ∣ π := by
      obtain ⟨v, hv⟩ := hu_unit.exists_right_inv
      exact ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
    obtain ⟨d, hd⟩ := hX1π.trans (hπc.trans hcb)
    have hev := congrArg (MvPolynomial.eval (![1, 0, 1] : Fin 3 → K)) hd
    simp [b] at hev
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  have hne0 : e (squareAxesRel K) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg1; omega
  have hp0 : p ≠ 0 := fun h0 ↦ hne0 (hpq.trans (by simp [h0]))
  have hq0 : q ≠ 0 := fun h0 ↦ hne0 (hpq.trans (by simp [h0]))
  have hsum : p.natDegree + q.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg1]
  have hcase : ∀ u v : Polynomial (MvPolynomial (Fin 3) K),
      e (squareAxesRel K) = u * v → u.natDegree = 0 → IsUnit u := by
    intro u v huv hu0
    have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu0
    rw [huC] at huv
    have hc1 : (u.coeff 0) ∣ a := ⟨v.coeff 1, by
      have := congrArg (fun r ↦ r.coeff 1) huv
      simpa [he] using this⟩
    have hc0 : (u.coeff 0) ∣ b := ⟨-(v.coeff 0), by
      have := congrArg (fun r ↦ r.coeff 0) huv
      simp [he] at this
      linear_combination -this⟩
    rw [huC]
    exact (hunit_of_dvd _ hc1 hc0).map Polynomial.C
  rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
  · exact Or.inl (hcase p q hpq hp)
  · exact Or.inr (hcase q p (hpq.trans (mul_comm p q)) (by omega))

private theorem reesEval_surjective {K σ Λ : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) :
    Function.Surjective (reesEval s hs) := by
  have hdeg1 : ∀ r ∈ I, ∃ p : MvPolynomial (σ ⊕ Λ) K,
      ((reesEval s hs p : reesAlgebra I) : Polynomial (MvPolynomial σ K)) =
        Polynomial.monomial 1 r := by
    intro r hr
    rw [← hspan] at hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact ⟨MvPolynomial.X (Sum.inr i), by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨p, hp⟩; rcases hy with ⟨q, hq⟩
      exact ⟨p + q, by simp [hp, hq]⟩
    | smul c x _ hx =>
      rcases hx with ⟨p, hp⟩
      refine ⟨MvPolynomial.rename Sum.inl c * p, ?_⟩
      simp [hp, Polynomial.algebraMap_eq, Polynomial.C_mul_monomial]
  have hmon : ∀ (n : ℕ) (r : MvPolynomial σ K), r ∈ I ^ n → ∃ p : MvPolynomial (σ ⊕ Λ) K,
      ((reesEval s hs p : reesAlgebra I) : Polynomial (MvPolynomial σ K)) =
        Polynomial.monomial n r := by
    intro n
    induction n with
    | zero =>
      intro r _
      exact ⟨MvPolynomial.rename Sum.inl r, by
        simp [Polynomial.algebraMap_eq, Polynomial.monomial_zero_left]⟩
    | succ n ih =>
      intro r hr
      rw [pow_succ'] at hr
      refine Submodule.mul_induction_on' ?_ ?_ hr
      · intro a ha b hb
        obtain ⟨p₁, hp₁⟩ := hdeg1 a ha
        obtain ⟨q, hq⟩ := ih b hb
        refine ⟨p₁ * q, ?_⟩
        simp only [map_mul, Subalgebra.coe_mul, hp₁, hq, Polynomial.monomial_mul_monomial,
          add_comm 1 n]
      · rintro _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, by simp [hp, hq]⟩
  intro y
  have hsum : ∀ (S : Finset ℕ),
      (∀ n ∈ S, y.1.coeff n ∈ I ^ n) →
      ∃ p : MvPolynomial (σ ⊕ Λ) K,
        ((reesEval s hs p : reesAlgebra I) : Polynomial (MvPolynomial σ K)) =
          ∑ n ∈ S, Polynomial.monomial n (y.1.coeff n) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert k S hk ih =>
      intro hmem
      obtain ⟨p, hp⟩ := hmon k (y.1.coeff k) (hmem k (Finset.mem_insert_self k S))
      obtain ⟨q, hq⟩ := ih fun n hn ↦ hmem n (Finset.mem_insert_of_mem hn)
      exact ⟨p + q, by rw [Finset.sum_insert hk, map_add, Subalgebra.coe_add, hp, hq]⟩
  obtain ⟨p, hp⟩ := hsum y.1.support fun n _ ↦ (mem_reesAlgebra_iff I y.1).mp y.2 n
  exact ⟨p, Subtype.ext (hp.trans (Polynomial.as_sum_support y.1).symm)⟩

private theorem span_range_squareAxesGen (K : Type u) [CommRing K] :
    Ideal.span (Set.range (squareAxesGen K)) = squareAxesIdeal K := by
  rw [squareAxesIdeal_def]; congr 1; ext x
  simp only [squareAxesGen, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem ringKrullDim_reesAlgebra_squareAxes {K : Type u} [Field K] :
    ringKrullDim (reesAlgebra (squareAxesIdeal K)) = 3 := by
  let A := reesAlgebra (squareAxesIdeal K)
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (reesEval (squareAxesGen K) (squareAxesGen_mem K))
      (reesEval_surjective (squareAxesGen K) (squareAxesGen_mem K) (span_range_squareAxesGen K))
  have : Algebra.FiniteType K (Polynomial (MvPolynomial (Fin 2) K)) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K (MvPolynomial (Fin 2) K))
      inferInstance
  have : FaithfulSMul A (Polynomial (MvPolynomial (Fin 2) K)) :=
    (faithfulSMul_iff_algebraMap_injective A _).mpr Subtype.val_injective
  have hX_alg : IsAlgebraic A (Polynomial.X : Polynomial (MvPolynomial (Fin 2) K)) := by
    let c₀ : A := algebraMap (MvPolynomial (Fin 2) K) A (MvPolynomial.X 0 ^ 2)
    let c₁ : A := reesAlgebra.monomialDegreeOne (squareAxesGen_mem K 0)
    refine ⟨Polynomial.C c₀ * Polynomial.X - Polynomial.C c₁, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial A ↦ p.coeff 1) h0
      have hc0_ne : c₀ ≠ 0 := fun h ↦ by
        have := congrArg (fun x : A ↦ (x : Polynomial (MvPolynomial (Fin 2) K)).coeff 0) h
        simp only [c₀, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq,
          Polynomial.coeff_C_zero, ZeroMemClass.coe_zero, Polynomial.coeff_zero] at this
        exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)) this
      simp [hc0_ne] at hc
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
      change (c₀ : Polynomial (MvPolynomial (Fin 2) K)) * Polynomial.X -
        (c₁ : Polynomial (MvPolynomial (Fin 2) K)) = 0
      have hc₀ : (c₀ : Polynomial (MvPolynomial (Fin 2) K)) =
          Polynomial.C (MvPolynomial.X 0 ^ 2) := by
        simp [c₀, Polynomial.algebraMap_eq]
      have hc₁ : (c₁ : Polynomial (MvPolynomial (Fin 2) K)) =
          Polynomial.monomial 1 (MvPolynomial.X 0 ^ 2) := by
        simp [c₁, squareAxesGen]
      rw [hc₀, hc₁, ← pow_one (Polynomial.X : Polynomial (MvPolynomial (Fin 2) K)),
        Polynomial.C_mul_X_pow_eq_monomial, sub_self]
  have : Algebra.IsAlgebraic A (Polynomial (MvPolynomial (Fin 2) K)) := ⟨fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hr : IsAlgebraic A (Polynomial.C r) :=
        isAlgebraic_algebraMap (R := A) (algebraMap (MvPolynomial (Fin 2) K) A r)
      exact hr.mul (hX_alg.pow n)⟩
  rw [TauCeti.ringKrullDim_eq_of_isAlgebraic K A (Polynomial (MvPolynomial (Fin 2) K)),
    Polynomial.ringKrullDim_of_isNoetherianRing,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]
  norm_num

private theorem ker_reesEval_squareAxes {K : Type u} [Field K] :
    Ideal.span (Set.range fun _ : Fin 1 ↦ squareAxesRel K) =
      RingHom.ker (reesEval (squareAxesGen K) (squareAxesGen_mem K)).toRingHom := by
  let s := squareAxesGen K
  let hs := squareAxesGen_mem K
  let P := MvPolynomial (Fin 2 ⊕ Fin 2) K
  let J : Ideal P := Ideal.span (Set.range fun _ : Fin 1 ↦ squareAxesRel K)
  let E : Ideal P := RingHom.ker (reesEval s hs).toRingHom
  have hJ_eq : J = Ideal.span {squareAxesRel K} := by
    simp only [J, Set.range_const]; rfl
  have hJE : J ≤ E := by
    rw [Ideal.span_le]
    rintro _ ⟨_, rfl⟩
    exact reesEval_squareAxesRel
  have hJ_prime : J.IsPrime := by
    rw [hJ_eq]
    exact (Ideal.span_singleton_prime prime_squareAxesRel.ne_zero).mpr prime_squareAxesRel
  have : IsDomain (reesAlgebra (squareAxesIdeal K)) := Subalgebra.isDomain _
  have hE_prime : E.IsPrime := RingHom.ker_isPrime (reesEval s hs).toRingHom
  have hsurj : Function.Surjective (reesEval s hs) :=
    reesEval_surjective s hs (span_range_squareAxesGen K)
  have hE_ht : E.height = 1 := by
    let eQ : (P ⧸ E) ≃ₐ[K] reesAlgebra (squareAxesIdeal K) :=
      Ideal.quotientKerAlgEquivOfSurjective hsurj
    have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K E
    rw [ringKrullDim_eq_of_ringEquiv eQ.toRingEquiv, ringKrullDim_reesAlgebra_squareAxes,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add] at hsum
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := E))
    rw [← hh] at hsum ⊢
    have hcard : Nat.card (Fin 2 ⊕ Fin 2) = 4 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hcard] at hsum
    have h1 : ((h + 3 : ℕ) : WithBot ℕ∞) = ((4 : ℕ) : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hsum
    have hnat : h + 3 = 4 := Nat.cast_injective (WithBot.coe_injective h1)
    have hh1 : h = 1 := by omega
    rw [hh1]; rfl
  have hJ_ht : J.height = 1 := by
    rw [hJ_eq]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero prime_squareAxesRel.ne_zero) prime_squareAxesRel.not_isUnit
  refine le_antisymm hJE ?_
  by_contra hnot
  have hlt : J < E := lt_of_le_of_ne hJE (fun h ↦ hnot h.ge)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hJ_ht, hE_ht] at h2
  simp [one_add_one_eq_two] at h2

private theorem squareAxesRel_coeff_linear_eq_zero {K : Type u} [CommRing K]
    (ζ : Fin 2 ⊕ Fin 2) (l : ℕ) :
    (squareAxesRel K).coeff (Finsupp.single ζ 1 + l • Finsupp.single (Sum.inr 0) 1) = 0 := by
  have hF_mon : squareAxesRel K =
      MvPolynomial.monomial (Finsupp.single (Sum.inl 1) 2 + Finsupp.single (Sum.inr 0) 1) 1 -
        MvPolynomial.monomial (Finsupp.single (Sum.inl 0) 2 + Finsupp.single (Sum.inr 1) 1) 1 := by
    simp only [squareAxesRel, MvPolynomial.X_pow_eq_monomial]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hF_mon, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have hne1 : Finsupp.single (Sum.inl (1 : Fin 2)) 2 + Finsupp.single (Sum.inr (0 : Fin 2)) 1 ≠
      Finsupp.single ζ 1 + l • Finsupp.single (Sum.inr 0) 1 := fun h ↦ by
    have h1 := Finsupp.ext_iff.mp h (Sum.inl 1)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h1
    by_cases hζ1 : ζ = Sum.inl 1 <;> simp [hζ1] at h1
  have hne2 : Finsupp.single (Sum.inl (0 : Fin 2)) 2 + Finsupp.single (Sum.inr (1 : Fin 2)) 1 ≠
      Finsupp.single ζ 1 + l • Finsupp.single (Sum.inr 0) 1 := fun h ↦ by
    have h1 := Finsupp.ext_iff.mp h (Sum.inl 0)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h1
    by_cases hζ0 : ζ = Sum.inl 0 <;> simp [hζ0] at h1
  rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim), sub_self]

/-- **Singular blowup witness on `𝔸²_K`.** Over any perfect field `K`, blowing up `𝔸²_K` along
`squareAxesIdeal K = (X₀², X₁²)` yields a non-regular scheme whose structure morphism to `Spec K`
is not smooth. -/
theorem not_isRegular_and_not_smooth_blowup_squareAxesIdeal (K : Type) [Field K]
    [PerfectField K] :
    ¬ IsRegular (Proj (reesAlgebra.grade (squareAxesIdeal K))) ∧
      ¬ AlgebraicGeometry.Smooth (blowupToSpecBase K (squareAxesIdeal K)) := by
  have hs₀ : squareAxesGen K 0 ≠ 0 := by
    simp only [squareAxesGen, Matrix.cons_val_zero]
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
  have hE : RingHom.ker (reesEval (squareAxesGen K) (squareAxesGen_mem K)).toRingHom ≤
      MvPolynomial.coordPrimeIdeal K ({Sum.inr (0 : Fin 2)}ᶜ : Set (Fin 2 ⊕ Fin 2)) := by
    rw [← ker_reesEval_squareAxes, Ideal.span_le]
    rintro _ ⟨_, rfl⟩
    rw [MvPolynomial.coordPrimeIdeal_def]
    refine Ideal.sub_mem _ ?_ ?_
    · refine Ideal.mul_mem_right _ _ ?_
      rw [sq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inl 1, by simp, rfl⟩)
    · refine Ideal.mul_mem_right _ _ ?_
      rw [sq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inl 0, by simp, rfl⟩)
  have hT : ∀ ζ : Fin 2 ⊕ Fin 2, ζ ≠ Sum.inr 0 →
      (∃ (k : Fin 1) (l : ℕ),
        ((fun _ : Fin 1 ↦ squareAxesRel K) k).coeff
          (Finsupp.single ζ 1 + l • Finsupp.single (Sum.inr 0) 1) ≠ 0) →
      ζ ∈ (∅ : Finset (Fin 2 ⊕ Fin 2)) := by
    rintro ζ _ ⟨_, l, hcoeff⟩
    exact (hcoeff (squareAxesRel_coeff_linear_eq_zero ζ l)).elim
  have hres := not_isRegular_and_not_smooth_proj_reesAlgebra_of_jacobianCols_subset
    (squareAxesGen K) (squareAxesGen_mem K) (span_range_squareAxesGen K) 0 hs₀
    (fun _ : Fin 1 ↦ squareAxesRel K) ker_reesEval_squareAxes hE ∅ (by simp) hT
  exact ⟨hres.2.1, hres.2.2⟩

/-- **Regular blowup contrast witness on `𝔸²_K`.** Over any field `K`, blowing up `𝔸²_K` along the
principal coordinate ideal `(X₀)` produces a regular scheme (canonically isomorphic to `𝔸²_K`). -/
theorem isRegular_proj_reesAlgebra_span_X_zero (K : Type u) [Field K] :
    IsRegular (Proj (reesAlgebra.grade
      (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) K)}))) := by
  let R := MvPolynomial (Fin 2) K
  let I : Ideal R := Ideal.span {MvPolynomial.X 0}
  let a : R := MvPolynomial.X 0
  have ha : a ∈ I := Ideal.subset_span rfl
  let S := Localization.Away a
  have hspan : Ideal.span (Set.range fun _ : Fin 1 ↦ a) = I := by congr 1; ext x; simp [a]
  have hcov : (affineBlowupι S ha).opensRange = ⊤ := by
    simpa using iSup_opensRange_affineBlowupι hspan
  have hiso : IsIso (affineBlowupι S ha) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top (affineBlowupι S ha) hcov
  have hinj : Function.Injective (algebraMap R (I.affineBlowup a S)) := fun x y hxy ↦
    IsLocalization.injective S
      (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero 0))
      (congrArg Subtype.val hxy)
  have hsurj : Function.Surjective (algebraMap R (I.affineBlowup a S)) := by
    intro y
    have hy : y.1 ∈ Algebra.adjoin R ((fun z ↦ (divBy z a : S)) '' {a}) := by
      rw [← Ideal.affineBlowup_eq_adjoin_of_span_eq rfl]; exact y.2
    have hmem : ∀ z ∈ Algebra.adjoin R ((fun w ↦ (divBy w a : S)) '' {a}),
        ∃ r : R, algebraMap R S r = z := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨_, rfl, rfl⟩; exact ⟨1, by simp⟩
      · intro r; exact ⟨r, rfl⟩
      · rintro _ _ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩; exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
      · rintro _ _ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩; exact ⟨r₁ * r₂, by rw [map_mul, hr₁, hr₂]⟩
    obtain ⟨r, hr⟩ := hmem y.1 hy
    exact ⟨r, Subtype.ext hr⟩
  let e : R ≃+* I.affineBlowup a S := RingEquiv.ofBijective _ ⟨hinj, hsurj⟩
  have : IsRegularRing (I.affineBlowup a S) := .of_ringEquiv e
  have : IsRegular (Spec (.of (I.affineBlowup a S))) := inferInstance
  exact .of_isOpenImmersion (inv (affineBlowupι S ha))

end Witnesses

end TauCeti.AlgebraicGeometry
