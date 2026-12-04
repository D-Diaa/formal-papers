module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.ProjectiveCompleteIntersection.HilbertDegree
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic

import PaperLib.FieldTheory.IsAlgClosed.Projective
import PaperLib.LinearAlgebra.Projectivization.SegreVeronese
import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Segre Cylinder Degree and Projected Projective Eigenvalue Bézout Bounds

This module develops Segre-cylinder degree computation and finite multi-hypersurface Bézout bounds
leading to the projected projective eigenvalue cardinality bound under standard Lean axioms:

1. **Segre cylinder ideal and degree**: constructs `segreCylinderHom I`, `segreCylinderIdeal I` on
   `σ × Fin 2`, and its flattened `Fin (M * 2)` model `segreCylinderIdealFin I`; proves homogeneity,
   primality, relevance, `hilbertFunction (segreCylinderIdeal I) t = (t + 1) * hilbertFunction I t`,
   and `HasHilbertDimDeg (segreCylinderIdeal I) (d + 1) ((d + 1) * deg)`.
2. **Multi-hypersurface finite Bézout bounds**: establishes
   `ncard_idealZeroLocus_inter_forms_open_le` and `ncard_idealZeroLocus_inter_forms_le` for finite
   intersections of a relevant homogeneous prime ideal of Hilbert dimension `r` and degree `D` with
   `r` homogeneous hypersurfaces over an algebraically closed field.
3. **Projected projective eigenvalue bound**: defines `projectedEigenSolutions V H S` and proves
   `(projectedEigenSolutions V H S).ncard ≤ (d + 1) * projIdealDegree I_V` whenever `S.card = d + 1`
   and the solution set is finite.
4. **Concrete witnesses**: Segre cylinder degree `6` for the smooth quadric in `ℙ^3` and a diagonal
   eigenvalue witness on `ℙ^1` over `ℂ`.

## Main declarations

* `segreCylinderHom`, `segreCylinderHom_def`, `segreCylinderHom_X`,
  `segreCylinderIdeal`, `segreCylinderIdeal_def`, `segreCylinderIdealFin`,
  `segreCylinderIdealFin_def`, `isHomogeneous_segreCylinderIdeal`, `isPrime_segreCylinderIdeal`,
  `exists_X_notMem_segreCylinderIdeal`, `hilbertFunction_segreCylinderIdeal`,
  `hasHilbertDimDeg_segreCylinderIdeal`, `hasHilbertDimDeg_segreCylinderIdealFin`,
  `ncard_idealZeroLocus_inter_forms_open_le`, `ncard_idealZeroLocus_inter_forms_le`,
  `projectedEigenSolutions`, `projectedEigenSolutions_def`, `mem_projectedEigenSolutions_iff`,
  `mem_projectedEigenSolutions_mk_iff`, `ncard_projectedEigenSolutions_le`,
  `projectedEigenSolutions_witness_complex`.

## References

* W. Fulton, *Intersection Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-1700-8`.
* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics **128**,
  AMS, 2011. DOI: `10.1090/gsm/128`.
* D. Cartwright and B. Sturmfels, *The number of eigenvalues of a tensor*, Linear Algebra Appl.
  **438** (2013), no. 2, 942–952. DOI: `10.1016/j.laa.2011.05.040`.
* L. Qi, *Eigenvalues of a real supersymmetric tensor*, J. Symbolic Comput. **40** (2005), no. 6,
  1302–1324. DOI: `10.1016/j.jsc.2005.05.007`.
-/

public section

open Filter Topology MvPolynomial Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Segre cylinder ideal, Hilbert function, and degree -/

section SegreCylinder

variable {K : Type*} [Field K]

/-- Segre cylinder algebra homomorphism `K[Z_(i, b)] →ₐ[K] (K[X] ⧸ I)[U_0, U_1]` sending
`X (i, b)` to `C (Ideal.Quotient.mk I (X i)) * X b`. -/
noncomputable def segreCylinderHom {σ : Type*} (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial (σ × Fin 2) K →ₐ[K] MvPolynomial (Fin 2) (MvPolynomial σ K ⧸ I) :=
  MvPolynomial.aeval fun p : σ × Fin 2 ↦
    MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X p.1)) * MvPolynomial.X p.2

/-- Unfolding equation for `segreCylinderHom`. -/
theorem segreCylinderHom_def {σ : Type*} (I : Ideal (MvPolynomial σ K)) :
    segreCylinderHom I = MvPolynomial.aeval (fun p : σ × Fin 2 ↦
      MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X p.1)) * MvPolynomial.X p.2) := by rfl

/-- Evaluating `segreCylinderHom I` on a variable `X (i, b)`. -/
@[simp]
theorem segreCylinderHom_X {σ : Type*} (I : Ideal (MvPolynomial σ K)) (i : σ) (b : Fin 2) :
    segreCylinderHom I (MvPolynomial.X (i, b)) =
      MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i)) * MvPolynomial.X b := by
  simp [segreCylinderHom_def]

/-- The homogeneous Segre cylinder ideal `I(V × ℙ^1) ⊆ K[Z_(i, b)]`, defined as the kernel of
`segreCylinderHom I`. -/
noncomputable def segreCylinderIdeal {σ : Type*} (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial (σ × Fin 2) K) :=
  RingHom.ker (segreCylinderHom I).toRingHom

/-- Unfolding equation for `segreCylinderIdeal`. -/
theorem segreCylinderIdeal_def {σ : Type*} (I : Ideal (MvPolynomial σ K)) :
    segreCylinderIdeal I = RingHom.ker (segreCylinderHom I).toRingHom := by rfl

/-- Flattened `Fin (M * 2)` version of `segreCylinderIdeal I` via `finProdFinEquiv`. -/
noncomputable def segreCylinderIdealFin {M : ℕ} (I : Ideal (MvPolynomial (Fin M) K)) :
    Ideal (MvPolynomial (Fin (M * 2)) K) :=
  (segreCylinderIdeal I).map
    (MvPolynomial.renameEquiv K (finProdFinEquiv (m := M) (n := 2))).toRingHom

/-- Unfolding equation for `segreCylinderIdealFin`. -/
theorem segreCylinderIdealFin_def {M : ℕ} (I : Ideal (MvPolynomial (Fin M) K)) :
    segreCylinderIdealFin I = (segreCylinderIdeal I).map
      (MvPolynomial.renameEquiv K (finProdFinEquiv (m := M) (n := 2))).toRingHom := by rfl

private noncomputable def segreCylLift {σ : Type*} :
    MvPolynomial (σ × Fin 2) K →ₐ[K] MvPolynomial (Fin 2) (MvPolynomial σ K) :=
  MvPolynomial.aeval fun p : σ × Fin 2 ↦ MvPolynomial.C (MvPolynomial.X p.1) * MvPolynomial.X p.2

private lemma segreCylinderHom_eq_map_lift {σ : Type*} (I : Ideal (MvPolynomial σ K))
    (f : MvPolynomial (σ × Fin 2) K) :
    segreCylinderHom I f = MvPolynomial.map (Ideal.Quotient.mk I) (segreCylLift f) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun ⟨i, b⟩ ↦ by
    change segreCylinderHom I (X (i, b)) =
      ((MvPolynomial.mapAlgHom (Ideal.Quotient.mkₐ K I)).comp segreCylLift) (X (i, b))
    simp [segreCylLift, segreCylinderHom_X]) f

private lemma finsupp_degree_mapDomain {α β : Type*} (f : α → β) (d : α →₀ ℕ) :
    (Finsupp.mapDomain f d).degree = d.degree :=
  Finsupp.sum_mapDomain_index (h := fun _ n ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma segreCylLift_monomial {σ : Type*} (d : σ × Fin 2 →₀ ℕ) (c : K) :
    segreCylLift (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (Finsupp.mapDomain Prod.snd d)
        (MvPolynomial.monomial (Finsupp.mapDomain Prod.fst d) c) := by
  rw [MvPolynomial.monomial_eq, map_mul,
    show segreCylLift (C c : MvPolynomial (σ × Fin 2) K) = C (C c) by
      simp [segreCylLift, MvPolynomial.algebraMap_eq]]
  have hprod : segreCylLift
      (∏ x ∈ d.support, (MvPolynomial.X x : MvPolynomial (σ × Fin 2) K) ^ d x) =
      ∏ x ∈ d.support,
        (MvPolynomial.C (MvPolynomial.X x.1) ^ d x * MvPolynomial.X x.2 ^ d x) := by
    rw [map_prod]; exact Finset.prod_congr rfl fun x _ ↦ by simp [segreCylLift, mul_pow]
  have h1 : MvPolynomial.C c * ∏ x ∈ d.support, MvPolynomial.X x.1 ^ d x =
      MvPolynomial.monomial (Finsupp.mapDomain Prod.fst d) c := by
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ ↦ pow_add _ _ _)]
    rfl
  have h2 : (∏ x ∈ d.support, (MvPolynomial.X x.2 : MvPolynomial (Fin 2)
      (MvPolynomial σ K)) ^ d x) = MvPolynomial.monomial (Finsupp.mapDomain Prod.snd d) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ ↦ pow_add _ _ _)]
    rfl
  have hCprod : (∏ x ∈ d.support, (MvPolynomial.C (MvPolynomial.X x.1) :
      MvPolynomial (Fin 2) (MvPolynomial σ K)) ^ d x) =
      MvPolynomial.C (∏ x ∈ d.support, MvPolynomial.X x.1 ^ d x) := by
    rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ (map_pow _ _ _).symm
  rw [Finsupp.prod, hprod, Finset.prod_mul_distrib, hCprod, ← mul_assoc, ← map_mul, h1, h2,
    MvPolynomial.C_mul_monomial, mul_one]

private lemma coeff_segreCylLift {σ : Type*} (f : MvPolynomial (σ × Fin 2) K) (β : Fin 2 →₀ ℕ) :
    (segreCylLift f).coeff β = ∑ d ∈ f.support, if Finsupp.mapDomain Prod.snd d = β then
      MvPolynomial.monomial (Finsupp.mapDomain Prod.fst d) (f.coeff d) else 0 := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [segreCylLift_monomial, MvPolynomial.coeff_monomial]

private lemma coeff_segreCylLift_homogeneousComponent {σ : Type*}
    (f : MvPolynomial (σ × Fin 2) K) (t : ℕ) (β : Fin 2 →₀ ℕ) :
    (segreCylLift (homogeneousComponent t f)).coeff β =
      if β.degree = t then (segreCylLift f).coeff β else 0 := by
  classical
  rw [coeff_segreCylLift, coeff_segreCylLift]
  split_ifs with hβ
  · refine (Finset.sum_subset (fun d hd ↦ by
      rw [mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
      split_ifs at hd with hdt
      · exact mem_support_iff.mpr hd
      · exact (hd rfl).elim) (fun d _ hd ↦ ?_)).trans (Finset.sum_congr rfl fun d _ ↦ ?_)
    · split_ifs with hde
      · rw [mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
        have hdt : d.degree = t := by rw [← finsupp_degree_mapDomain Prod.snd d, hde, hβ]
        simp only [hdt, ↓reduceIte, not_not] at hd
        simp [MvPolynomial.coeff_homogeneousComponent, hd]
      · rfl
    · split_ifs with hde
      · have hdt : d.degree = t := by rw [← finsupp_degree_mapDomain Prod.snd d, hde, hβ]
        rw [MvPolynomial.coeff_homogeneousComponent,
          ite_eq_left_iff.mpr fun hne ↦ (hne hdt).elim]
      · rfl
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    split_ifs with hde
    · rw [mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
      split_ifs at hd with hdt
      · exact (hβ (by rw [← hde, finsupp_degree_mapDomain, hdt])).elim
      · exact (hd rfl).elim
    · rfl

private lemma isHomogeneous_ideal_iff_homogeneousComponent {σ : Type*}
    {I : Ideal (MvPolynomial σ K)} :
    I.IsHomogeneous (homogeneousSubmodule σ K) ↔ ∀ (t : ℕ) {f : MvPolynomial σ K},
      f ∈ I → homogeneousComponent t f ∈ I :=
  ⟨fun h t _ hf ↦ homogeneousComponent_mem_of_mem h hf t, fun h t f hf ↦ by
    have hproj : (DirectSum.decompose (homogeneousSubmodule σ K) f t : MvPolynomial σ K) =
        homogeneousComponent t f := MvPolynomial.decomposition.decompose'_apply f t
    rw [hproj]; exact h t hf⟩

/-- `segreCylinderIdeal I` is always a homogeneous ideal in `K[Z_(i, b)]`. -/
theorem isHomogeneous_segreCylinderIdeal {σ : Type*} (I : Ideal (MvPolynomial σ K)) :
    (segreCylinderIdeal I).IsHomogeneous (homogeneousSubmodule (σ × Fin 2) K) := by
  rw [isHomogeneous_ideal_iff_homogeneousComponent]
  intro t f hf
  rw [segreCylinderIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf ⊢
  ext β
  have h0 : (segreCylinderHom I f).coeff β = 0 := by rw [hf]; simp
  rw [segreCylinderHom_eq_map_lift, MvPolynomial.coeff_map] at h0 ⊢
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, coeff_segreCylLift_homogeneousComponent]
  split_ifs
  · exact h0
  · simp

/-- When `I` is prime, `segreCylinderIdeal I` is prime. -/
theorem isPrime_segreCylinderIdeal {σ : Type*} {I : Ideal (MvPolynomial σ K)} (hI : I.IsPrime) :
    (segreCylinderIdeal I).IsPrime := by
  have : IsDomain (MvPolynomial σ K ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr hI
  exact RingHom.ker_isPrime (segreCylinderHom I).toRingHom

/-- When `I` is relevant (`∃ i, X i ∉ I`), `segreCylinderIdeal I` is relevant. -/
theorem exists_X_notMem_segreCylinderIdeal {σ : Type*} {I : Ideal (MvPolynomial σ K)}
    (hRel : ∃ i : σ, MvPolynomial.X i ∉ I) :
    ∃ p : σ × Fin 2, MvPolynomial.X p ∉ segreCylinderIdeal I := by
  obtain ⟨i, hi⟩ := hRel
  refine ⟨(i, 0), fun hmem ↦ hi ?_⟩
  rw [segreCylinderIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    segreCylinderHom_X] at hmem
  have hc := congrArg (fun p : MvPolynomial (Fin 2) (MvPolynomial σ K ⧸ I) ↦
    p.coeff (Finsupp.single (0 : Fin 2) 1)) hmem
  simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Ideal.Quotient.eq_zero_iff_mem] using hc

private lemma isHomogeneous_degree_eq {σ : Type*} {t : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous t) {d : σ →₀ ℕ} (hd : d ∈ f.support) : d.degree = t := by
  rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hd)

private lemma coeff_segreCylLift_isHomogeneous {σ : Type*} {t : ℕ}
    {f : MvPolynomial (σ × Fin 2) K} (hf : f.IsHomogeneous t) (β : Fin 2 →₀ ℕ) :
    ((segreCylLift f).coeff β).IsHomogeneous t := by
  classical
  rw [coeff_segreCylLift]
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  split_ifs
  · exact isHomogeneous_monomial _
      (by rw [finsupp_degree_mapDomain]; exact isHomogeneous_degree_eq hf hd)
  · exact isHomogeneous_zero σ K t

private lemma exists_preimage_segreCylLift_monomial {σ : Type*} {t : ℕ} (k : Fin (t + 1))
    (e : σ →₀ ℕ) (he : e.degree = t) :
    ∃ f : MvPolynomial (σ × Fin 2) K, f.IsHomogeneous t ∧
      segreCylLift f = MvPolynomial.monomial
        (Finsupp.single 0 k.val + Finsupp.single 1 (t - k.val)) (MvPolynomial.monomial e 1) := by
  have hex : ∀ (n : ℕ) (e : σ →₀ ℕ), e.degree = n → ∀ r ≤ n,
      ∃ d : σ × Fin 2 →₀ ℕ, Finsupp.mapDomain Prod.fst d = e ∧
        Finsupp.mapDomain Prod.snd d = Finsupp.single 0 r + Finsupp.single 1 (n - r) := by
    intro n; induction n with
    | zero =>
      intro e he r hr
      have he0 : e = 0 := Finsupp.ext fun i ↦ by
        by_contra h0
        have : 1 ≤ e.degree := le_trans (Nat.one_le_iff_ne_zero.mpr h0)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0))
        omega
      exact ⟨0, by simp [he0], by simp [show r = 0 by omega]⟩
    | succ n ih =>
      intro e he r hr
      have hne : e.support.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : e.degree = 0 := by
          rw [Finsupp.degree_apply]; change ∑ i ∈ e.support, e i = 0; rw [h, Finset.sum_empty]
        omega
      obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_pos : 1 ≤ e i₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀)
      let e' : σ →₀ ℕ := e - Finsupp.single i₀ 1
      have he_eq : e' + Finsupp.single i₀ 1 = e := Finsupp.ext fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [e']; omega
        · simp [e', hi]
      have he'_deg : e'.degree = n := by
        have hadd := congrArg Finsupp.degree he_eq
        rw [map_add, Finsupp.degree_single, he] at hadd; omega
      by_cases hr0 : r = 0
      · obtain ⟨d', hd1, hd2⟩ := ih e' he'_deg 0 (Nat.zero_le n)
        exact ⟨d' + Finsupp.single (i₀, 1) 1,
          by rw [Finsupp.mapDomain_add, hd1, Finsupp.mapDomain_single]; exact he_eq,
          by rw [Finsupp.mapDomain_add, hd2, Finsupp.mapDomain_single, hr0]
             ext b; fin_cases b <;> simp⟩
      · obtain ⟨d', hd1, hd2⟩ := ih e' he'_deg (r - 1) (by omega)
        exact ⟨d' + Finsupp.single (i₀, 0) 1,
          by rw [Finsupp.mapDomain_add, hd1, Finsupp.mapDomain_single]; exact he_eq,
          by rw [Finsupp.mapDomain_add, hd2, Finsupp.mapDomain_single]
             ext b; fin_cases b <;> simp <;> omega⟩
  obtain ⟨d, hd1, hd2⟩ := hex t e he k.val (Nat.le_of_lt_succ k.isLt)
  refine ⟨MvPolynomial.monomial d 1, isHomogeneous_monomial 1 ?_,
    by rw [segreCylLift_monomial, hd1, hd2]⟩
  rw [← he, ← hd1, finsupp_degree_mapDomain]

/-- **Segre Cylinder Hilbert Function Formula**: for any ideal `I ⊆ K[X_i : i ∈ σ]` and every
degree `t : ℕ`, `hilbertFunction (segreCylinderIdeal I) t = (t + 1) * hilbertFunction I t`. -/
theorem hilbertFunction_segreCylinderIdeal {σ : Type*} [Finite σ] (I : Ideal (MvPolynomial σ K))
    (t : ℕ) :
    MvPolynomial.hilbertFunction (segreCylinderIdeal I) t =
      (t + 1) * MvPolynomial.hilbertFunction I t := by
  let βOf : Fin (t + 1) → (Fin 2 →₀ ℕ) := fun k ↦
    Finsupp.single 0 k.val + Finsupp.single 1 (t - k.val)
  let φ : homogeneousSubmodule (σ × Fin 2) K t →ₗ[K]
      (Fin (t + 1) → MvPolynomial.GradedQuotient I t) :=
    { toFun := fun p k ↦ MvPolynomial.mkGradedQuotient I t
        ⟨(segreCylLift p.1).coeff (βOf k), coeff_segreCylLift_isHomogeneous p.2 (βOf k)⟩
      map_add' := fun a b ↦ funext fun k ↦ by
        rw [Pi.add_apply, ← map_add]; congr 1; apply Subtype.ext
        change (segreCylLift (a.1 + b.1)).coeff (βOf k) =
          (segreCylLift a.1).coeff (βOf k) + (segreCylLift b.1).coeff (βOf k)
        rw [map_add segreCylLift, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun c a ↦ funext fun k ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]; congr 1; apply Subtype.ext
        change (segreCylLift (c • a.1)).coeff (βOf k) = c • (segreCylLift a.1).coeff (βOf k)
        rw [map_smul, MvPolynomial.coeff_smul] }
  have hsurj : Function.Surjective φ := fun target ↦ by
    choose rep hrep using fun k : Fin (t + 1) ↦
      MvPolynomial.mkGradedQuotient_surjective I t (target k)
    have hex_k : ∀ k : Fin (t + 1), ∃ f : homogeneousSubmodule (σ × Fin 2) K t,
        segreCylLift f.1 = MvPolynomial.monomial (βOf k) (rep k).1 := fun k ↦ by
      classical
      have hterm : ∀ e ∈ (rep k).1.support, ∃ f : homogeneousSubmodule (σ × Fin 2) K t,
          segreCylLift f.1 = MvPolynomial.monomial (βOf k)
            (MvPolynomial.monomial e ((rep k).1.coeff e)) := fun e he ↦ by
        obtain ⟨g, hg_hom, hg_eq⟩ := exists_preimage_segreCylLift_monomial (K := K) k e
          (isHomogeneous_degree_eq (rep k).2 he)
        refine ⟨⟨(rep k).1.coeff e • g,
          Submodule.smul_mem _ _ ((mem_homogeneousSubmodule t _).mpr hg_hom)⟩, ?_⟩
        rw [map_smul, hg_eq, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
          mul_one]
      choose fk hfk using hterm
      refine ⟨∑ e ∈ (rep k).1.support.attach, fk e.1 e.2, ?_⟩
      rw [Submodule.coe_sum, map_sum]
      conv_rhs => rw [(rep k).1.as_sum, map_sum (MvPolynomial.monomial (βOf k))]
      rw [← Finset.sum_attach (rep k).1.support]
      exact Finset.sum_congr rfl fun e _ ↦ hfk e.1 e.2
    choose fk hfk using hex_k
    refine ⟨∑ k : Fin (t + 1), fk k, funext fun j ↦ ?_⟩
    simp only [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · change MvPolynomial.mkGradedQuotient I t
        ⟨(segreCylLift (fk j).1).coeff (βOf j), _⟩ = target j
      have h1 : (segreCylLift (fk j).1).coeff (βOf j) = (rep j).1 := by
        rw [hfk j, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact (congrArg (MvPolynomial.mkGradedQuotient I t) (Subtype.ext h1)).trans (hrep j)
    · intro k _ hkj
      have hne : βOf k ≠ βOf j := fun heq ↦ hkj (Fin.ext (by
        have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) heq; simpa [βOf] using h0))
      change MvPolynomial.mkGradedQuotient I t ⟨(segreCylLift (fk k).1).coeff (βOf j), _⟩ = 0
      rw [MvPolynomial.mkGradedQuotient_eq_zero_iff]
      simp [hfk k, MvPolynomial.coeff_monomial, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hker : LinearMap.ker φ =
      MvPolynomial.idealHomogeneousSubmodule (segreCylinderIdeal I) t := by
    ext ⟨p, hp⟩
    rw [LinearMap.mem_ker, _root_.funext_iff, MvPolynomial.mem_idealHomogeneousSubmodule_iff,
      segreCylinderIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      segreCylinderHom_eq_map_lift, MvPolynomial.ext_iff]
    simp only [Pi.zero_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
      MvPolynomial.mkGradedQuotient_eq_zero_iff, MvPolynomial.coeff_map,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun h β ↦ ?_, fun h k ↦ h (βOf k)⟩
    have hcomp := coeff_segreCylLift_homogeneousComponent p t β
    rw [MvPolynomial.homogeneousComponent_eq_self hp] at hcomp
    by_cases hsum : β.degree = t
    · have hβ0 : β 0 + β 1 = t := by
        rw [Finsupp.degree_apply] at hsum
        rw [Finset.sum_subset (Finset.subset_univ β.support)
          (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_two] at hsum
        exact hsum
      have hβeq : β = βOf ⟨β 0, by omega⟩ := Finsupp.ext fun b ↦ by
        fin_cases b <;> simp [βOf]; omega
      rw [hβeq]; exact h ⟨β 0, by omega⟩
    · rw [hcomp, ite_eq_right_iff.mpr fun h' ↦ (hsum h').elim]; exact Ideal.zero_mem I
  rw [MvPolynomial.hilbertFunction_def, MvPolynomial.hilbertFunction_def]
  have hdim := ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj)).finrank_eq
  have : Module.Finite K (MvPolynomial.GradedQuotient I t) :=
    Module.Finite.of_surjective (MvPolynomial.mkGradedQuotient I t)
      (MvPolynomial.mkGradedQuotient_surjective I t)
  rw [hdim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **Segre Cylinder Degree Theorem**: if an ideal `I ⊆ K[X_i : i ∈ σ]` satisfies
`HasHilbertDimDeg I d deg`, then `segreCylinderIdeal I` satisfies
`HasHilbertDimDeg (segreCylinderIdeal I) (d + 1) ((d + 1) * deg)`. -/
theorem hasHilbertDimDeg_segreCylinderIdeal {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ K)} {d deg : ℕ}
    (hIDim : MvPolynomial.HasHilbertDimDeg I d deg) :
    MvPolynomial.HasHilbertDimDeg (segreCylinderIdeal I) (d + 1) ((d + 1) * deg) := by
  rw [MvPolynomial.hasHilbertDimDeg_iff]
  refine ⟨Nat.mul_pos (Nat.succ_pos d) hIDim.one_le_deg, ?_⟩
  have hratio : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) / (t : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    (show Tendsto (fun t : ℕ ↦ (1 : ℝ) + (t : ℝ)⁻¹) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [add_div, div_self ht0, one_div])
  have hprod := (hratio.const_mul ((d + 1 : ℕ) : ℝ)).mul hIDim.tendsto
  simp only [mul_one, ← Nat.cast_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t _
  rw [hilbertFunction_segreCylinderIdeal I t, Nat.factorial_succ, pow_succ]
  push_cast; ring

/-- Flattened `Fin (M * 2)` version of `hasHilbertDimDeg_segreCylinderIdeal`. -/
theorem hasHilbertDimDeg_segreCylinderIdealFin {M d deg : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIDim : MvPolynomial.HasHilbertDimDeg I d deg) :
    MvPolynomial.HasHilbertDimDeg (segreCylinderIdealFin I) (d + 1) ((d + 1) * deg) :=
  (hasHilbertDimDeg_map_renameEquiv (finProdFinEquiv (m := M) (n := 2))
    (segreCylinderIdeal I) (d + 1) ((d + 1) * deg)).mpr
    (hasHilbertDimDeg_segreCylinderIdeal hIDim)

end SegreCylinder

/-! ### 2. Multi-hypersurface finite Bézout cardinality bounds -/

section BezoutAndEigenvalue

variable {K : Type*} [Field K]

private lemma infinite_of_isAlgClosed [IsAlgClosed K] : Infinite K :=
  Infinite.of_not_fintype fun _ ↦ by
    classical
    let p : Polynomial K := (∏ a : K, (Polynomial.X - Polynomial.C a)) + 1
    have hp_deg : p.degree ≠ 0 := by
      have hnd : (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ ↦ Polynomial.monic_X_sub_C a)]; simp
      have hdeg_add : p.natDegree = Fintype.card K := by
        dsimp only [p]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [hnd]; simpa using Fintype.card_pos), hnd]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have := Fintype.card_pos (α := K); omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
    have h0 : (∏ a : K, (Polynomial.X - Polynomial.C a)).eval r = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
    simp [p, h0] at hr

private lemma aeval_line_hom {M m : ℕ} (v : Fin M → K) {f : MvPolynomial (Fin M) K}
    (hf : f.IsHomogeneous m) :
    MvPolynomial.aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) f =
      Polynomial.C (eval v f) * Polynomial.X ^ m := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, eval_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, show MvPolynomial.aeval
      (fun i ↦ Polynomial.C (v i) * Polynomial.X) (C (f.coeff d)) = Polynomial.C (f.coeff d) by
    simp [Polynomial.algebraMap_eq], Finsupp.prod, map_prod, map_mul]
  have hprod : ∏ i ∈ d.support,
      (MvPolynomial.aeval fun j ↦ Polynomial.C (v j) * Polynomial.X)
        ((X i : MvPolynomial (Fin M) K) ^ d i) =
      Polynomial.C (∏ i ∈ d.support, v i ^ d i) * Polynomial.X ^ d.degree := by
    simp_rw [map_pow, aeval_X, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      Finset.prod_pow_eq_pow_sum]; rfl
  rw [hprod, isHomogeneous_degree_eq hf hd, ← mul_assoc,
    Finset.prod_subset (Finset.subset_univ d.support)
      (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]

private lemma exists_linearForm_sep {M : ℕ} {P : Ideal (MvPolynomial (Fin M) K)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    {p₁ p₂ : ℙ K (Fin M → K)} (hp₂ : p₂ ∈ Projectivization.idealZeroLocus P) (hne : p₁ ≠ p₂) :
    ∃ L : MvPolynomial (Fin M) K, L.IsHomogeneous 1 ∧ eval p₁.rep L = 0 ∧ L ∉ P := by
  have hmem : p₂.rep ∉ Submodule.span K ({p₁.rep} : Set (Fin M → K)) := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    exact hne (by rw [← p₁.mk_rep, ← p₂.mk_rep]
                  exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, hc⟩).symm)
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hmem
  let L : MvPolynomial (Fin M) K := ∑ i : Fin M, C (φ (Pi.single i 1)) * X i
  have hL_hom : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa using (isHomogeneous_C (Fin M) _).mul (isHomogeneous_X K i)
  have hL_ev : ∀ v : Fin M → K, eval v L = φ v := fun v ↦ by
    have hexp : v = ∑ i : Fin M, v i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hexp, map_sum]
    simp [L, map_sum, map_smul, smul_eq_mul, mul_comm]
  exact ⟨L, hL_hom, by rw [hL_ev]; exact hφ_ker (Submodule.subset_span rfl), fun hLP ↦ hφ_ne (by
    rw [← hL_ev]; exact (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p₂).mp hp₂ L hLP)⟩

private lemma subsingleton_idealZeroLocus_of_hilbertDim_zero {M deg : ℕ}
    {P : Ideal (MvPolynomial (Fin M) K)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hPPrime : P.IsPrime) (hPRel : ∃ i : Fin M, X i ∉ P)
    (hPDim : MvPolynomial.HasHilbertDimDeg P 0 deg) :
    (Projectivization.idealZeroLocus P).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂; by_contra hne
  obtain ⟨L, hL_hom, hL_ev1, hL_notP⟩ := exists_linearForm_sep hPHom hp₂ hne
  let evT : MvPolynomial (Fin M) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval fun i ↦ Polynomial.C (p₁.rep i) * Polynomial.X
  let Q : Ideal (MvPolynomial (Fin M) K) := RingHom.ker evT.toRingHom
  have hQ_prime : Q.IsPrime := RingHom.ker_isPrime _
  have hPQ : P ≤ Q := fun f hf ↦ by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← MvPolynomial.sum_homogeneousComponent (φ := f), map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    change evT (homogeneousComponent m f) = 0
    rw [aeval_line_hom p₁.rep (homogeneousComponent_isHomogeneous m f),
      (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p₁).mp hp₁ _
        (homogeneousComponent_mem_of_mem hPHom hf m), map_zero, zero_mul]
  have hLQ : L ∈ Q := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_line_hom p₁.rep hL_hom, hL_ev1, map_zero, zero_mul]
  have hP_lt_Q : P < Q := lt_of_le_of_ne hPQ fun heq ↦ hL_notP (heq ▸ hLQ)
  have hQ_lt_𝔪 : Q < idealOfVars (Fin M) K := by
    refine lt_of_le_of_ne (fun f hf ↦ ?_) fun heq ↦ p₁.rep_ne_zero (funext fun i ↦ ?_)
    · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
      rw [← ker_constantCoeff, RingHom.mem_ker]
      have h0 := congrArg (Polynomial.eval 0) hf
      have hcomp : (Polynomial.aeval (0 : K)).comp evT = MvPolynomial.aeval (0 : Fin M → K) :=
        MvPolynomial.algHom_ext fun i ↦ by simp [evT]
      have hev0 : (evT f).eval 0 = constantCoeff f := by
        rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, hcomp, aeval_zero]; rfl
      rwa [hev0, Polynomial.eval_zero] at h0
    · have hXi : X i ∈ Q := heq ▸ (by rw [idealOfVars]; exact Ideal.subset_span ⟨i, rfl⟩)
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hXi
      simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1)
        (show Polynomial.C (p₁.rep i) * Polynomial.X = 0 by simpa [evT] using hXi)
  have hdim_ge2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin M) K ⧸ P) := by
    rw [ringKrullDim_quotient]
    exact Order.LTSeries.length_le_krullDim
      ({ length := 2
         toFun := ![⟨⟨P, hPPrime⟩, (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl⟩,
           ⟨⟨Q, hQ_prime⟩, (PrimeSpectrum.mem_zeroLocus _ _).mpr hPQ⟩,
           ⟨⟨idealOfVars (Fin M) K, (isMaximal_idealOfVars (Fin M) K).isPrime⟩,
             (PrimeSpectrum.mem_zeroLocus _ _).mpr (hPQ.trans hQ_lt_𝔪.le)⟩]
         step := fun i ↦ by fin_cases i; exacts [hP_lt_Q, hQ_lt_𝔪] } :
        LTSeries (PrimeSpectrum.zeroLocus (P : Set (MvPolynomial (Fin M) K))))
  rw [MvPolynomial.ringKrullDim_quotient_eq_hilbertDim_add_one
    hPHom hPPrime hPRel hPDim] at hdim_ge2
  have : (2 : ℕ) ≤ 1 := by exact_mod_cast hdim_ge2
  omega

private lemma not_finite_idealZeroLocus_of_hilbertDim_pos [IsAlgClosed K] {M m deg : ℕ}
    {P : Ideal (MvPolynomial (Fin M) K)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hPPrime : P.IsPrime) (hPRel : ∃ i : Fin M, X i ∉ P)
    (hPDim : MvPolynomial.HasHilbertDimDeg P m deg) (hm : 1 ≤ m) :
    ¬ (Projectivization.idealZeroLocus P).Finite := by
  intro hfin; classical
  have : Infinite K := infinite_of_isAlgClosed
  have hexL : ∃ a : Fin M → K, ∀ p ∈ Projectivization.idealZeroLocus P,
      ∑ i : Fin M, a i * p.rep i ≠ 0 := by
    let bad : hfin.toFinset → _root_.Subspace K (Fin M → K) := fun p ↦
      LinearMap.ker ({ toFun := fun a : Fin M → K ↦ ∑ i : Fin M, a i * p.1.rep i
                       map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
                       map_smul' := fun _ _ ↦ by
                         simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum] } : (Fin M → K) →ₗ[K] K)
    have hnot_univ : (⋃ p : hfin.toFinset, (bad p : Set (Fin M → K))) ≠ Set.univ := fun huniv ↦ by
      obtain ⟨p, htop⟩ := _root_.Subspace.exists_eq_top_of_iUnion_eq_univ huniv
      have hne0 : ∃ i : Fin M, p.1.rep i ≠ 0 := by
        by_contra hall; push Not at hall; exact p.1.rep_ne_zero (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne0
      have hmem : (Pi.single i₀ (1 : K) : Fin M → K) ∈ bad p := htop.symm ▸ Submodule.mem_top
      change ∑ i : Fin M, (Pi.single i₀ (1 : K) : Fin M → K) i * p.1.rep i = 0 at hmem
      simp [Pi.single_apply, hi₀] at hmem
    obtain ⟨a, -, ha⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hnot_univ)
    exact ⟨a, fun p hp hzero ↦ ha (Set.mem_iUnion.mpr ⟨⟨p, hfin.mem_toFinset.mpr hp⟩, hzero⟩)⟩
  obtain ⟨a, ha⟩ := hexL
  let L : MvPolynomial (Fin M) K := ∑ i : Fin M, C (a i) * X i
  have hL_hom : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa using (isHomogeneous_C (Fin M) (a i)).mul (isHomogeneous_X K i)
  have hPL_zero : MvPolynomial.zeroLocus K (P ⊔ Ideal.span {L}) ⊆ {0} := by
    intro x hx; rw [Set.mem_singleton_iff]; by_contra hx0
    have hpx : Projectivization.mk K x hx0 ∈ Projectivization.idealZeroLocus P :=
      (Projectivization.mem_idealZeroLocus_mk_iff hPHom hx0).mpr fun f hf ↦
        (MvPolynomial.mem_zeroLocus_iff.mp hx) f (Ideal.mem_sup_left hf)
    have hLx : eval x L = 0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hx) L (Ideal.mem_sup_right (Ideal.subset_span rfl))
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K x hx0
    have hLrep : eval (Projectivization.mk K x hx0).rep L = 0 := by
      rw [← hc, Units.smul_def, hL_hom.eval_smul, hLx, mul_zero]
    exact ha _ hpx (by simpa [L, map_sum] using hLrep)
  by_cases hLP : L ∈ P
  · have hP0 : MvPolynomial.zeroLocus K P ⊆ {0} := by
      rwa [sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLP))] at hPL_zero
    have hrad : idealOfVars (Fin M) K ≤ P.radical := by
      by_contra hnot
      obtain ⟨x, hxP, hx0⟩ :=
        (MvPolynomial.exists_ne_zero_mem_zeroLocus_iff_not_le_radical (K := K) P).mpr hnot
      exact hx0 (hP0 hxP)
    rw [hPPrime.radical] at hrad
    obtain ⟨i, hi⟩ := hPRel
    exact hi (hrad (by rw [idealOfVars]; exact Ideal.subset_span ⟨i, rfl⟩))
  · obtain ⟨Pset, _, _, hmin_mem, hP_props, _, _⟩ :=
      MvPolynomial.exists_minimalPrimes_bezout_decomp hPHom hPPrime hPRel hPDim hm hL_hom hLP
    have hrad : idealOfVars (Fin M) K ≤ (P ⊔ Ideal.span {L}).radical := by
      by_contra hnot
      obtain ⟨x, hxPL, hx0⟩ :=
        (MvPolynomial.exists_ne_zero_mem_zeroLocus_iff_not_le_radical (K := K)
          (P ⊔ Ideal.span {L})).mpr hnot
      exact hx0 (hPL_zero hxPL)
    have hPL_le_𝔪 : P ⊔ Ideal.span {L} ≤ idealOfVars (Fin M) K := sup_le
      (fun f hf ↦ by
        rw [← ker_constantCoeff, RingHom.mem_ker]; by_contra hc
        have h0 : C (constantCoeff f) ∈ P := by
          have hcomp := homogeneousComponent_mem_of_mem hPHom hf 0
          rwa [homogeneousComponent_zero, ← constantCoeff_eq] at hcomp
        exact hPPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h0 ((IsUnit.mk0 _ hc).map C)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        rw [SetLike.mem_coe, ← ker_constantCoeff, RingHom.mem_ker]
        exact hL_hom.constantCoeff_eq_zero (by omega))))
    obtain ⟨Q, hQmin, hQ_le_𝔪⟩ :=
      Ideal.exists_minimalPrimes_le (J := idealOfVars (Fin M) K) hPL_le_𝔪
    have hQ_eq_𝔪 : Q = idealOfVars (Fin M) K :=
      le_antisymm hQ_le_𝔪 (hrad.trans (hQmin.1.1.isRadical.radical_le_iff.mpr hQmin.1.2))
    obtain ⟨_, _, ⟨i, hi⟩, _, _, _⟩ := hP_props Q (hmin_mem Q hQmin)
    exact hi (hQ_eq_𝔪 ▸ (by rw [idealOfVars]; exact Ideal.subset_span ⟨i, rfl⟩))

/-- **Multi-Hypersurface Finite Bézout Cardinality Bound (Zariski-Open Version)**: over an
algebraically closed field `K`, let `Q ⊆ K[X_0, ..., X_{M-1}]` be a relevant homogeneous prime
ideal with `HasHilbertDimDeg Q r D`, let `F : Fin r → K[X_0, ..., X_{M-1}]` be homogeneous
polynomials of positive degrees `e : Fin r → ℕ` (`∀ k, 1 ≤ e k`), and let
`U = {p | ∃ a, eval p.rep (G a) ≠ 0}` for a family `G` of homogeneous polynomials. If
`Z = idealZeroLocus Q ∩ {p | ∀ k, eval p.rep (F k) = 0} ∩ U` is finite, then
`Z.ncard ≤ D * ∏ k, e k`. -/
theorem ncard_idealZeroLocus_inter_forms_open_le [IsAlgClosed K] {M r D : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)}
    (hQHom : Q.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hQPrime : Q.IsPrime) (hQRel : ∃ i : Fin M, X i ∉ Q)
    (hQDim : MvPolynomial.HasHilbertDimDeg Q r D)
    {e : Fin r → ℕ} (he : ∀ k, 1 ≤ e k)
    {F : Fin r → MvPolynomial (Fin M) K} (hF : ∀ k, (F k).IsHomogeneous (e k))
    {ι : Type*} {dG : ι → ℕ} {G : ι → MvPolynomial (Fin M) K}
    (hG : ∀ a, (G a).IsHomogeneous (dG a))
    (hfin : (Projectivization.idealZeroLocus Q ∩
      {p : ℙ K (Fin M → K) | ∀ k : Fin r, eval p.rep (F k) = 0} ∩
      {p : ℙ K (Fin M → K) | ∃ a : ι, eval p.rep (G a) ≠ 0}).Finite) :
    (Projectivization.idealZeroLocus Q ∩
      {p : ℙ K (Fin M → K) | ∀ k : Fin r, eval p.rep (F k) = 0} ∩
      {p : ℙ K (Fin M → K) | ∃ a : ι, eval p.rep (G a) ≠ 0}).ncard ≤
      D * ∏ k : Fin r, e k := by
  classical
  have hstep : ∀ (t : ℕ) (ht : t ≤ r),
      ∃ (Pset : Finset (Ideal (MvPolynomial (Fin M) K)))
        (dimOf degOf : Ideal (MvPolynomial (Fin M) K) → ℕ),
        (∀ P ∈ Pset, P.IsHomogeneous (homogeneousSubmodule (Fin M) K) ∧ P.IsPrime ∧
          (∃ i : Fin M, X i ∉ P) ∧ Q ≤ P ∧ (∀ j : Fin r, j.val < t → F j ∈ P) ∧
          r - t ≤ dimOf P ∧ MvPolynomial.HasHilbertDimDeg P (dimOf P) (degOf P)) ∧
        (∑ P ∈ Pset, degOf P) ≤
          D * ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < t), e j ∧
        (∀ p : ℙ K (Fin M → K), p ∈ Projectivization.idealZeroLocus Q →
          (∀ j : Fin r, j.val < t → eval p.rep (F j) = 0) →
          ∃ P ∈ Pset, p ∈ Projectivization.idealZeroLocus P) := by
    intro t; induction t with
    | zero =>
      intro _; refine ⟨{Q}, fun _ ↦ r, fun _ ↦ D, ?_, by simp, fun p hp _ ↦ ⟨Q, by simp, hp⟩⟩
      intro P hP; rw [Finset.mem_singleton.mp hP]
      exact ⟨hQHom, hQPrime, hQRel, le_rfl, fun j hj ↦ by omega, le_rfl, hQDim⟩
    | succ t ih =>
      intro ht
      obtain ⟨Pset, dimOf, degOf, hP_props, hsum, hcov⟩ := ih (Nat.le_of_succ_le ht)
      let jt : Fin r := ⟨t, by omega⟩
      have hex_branch : ∀ P ∈ Pset,
          ∃ (S : Finset (Ideal (MvPolynomial (Fin M) K)))
            (dS gS : Ideal (MvPolynomial (Fin M) K) → ℕ),
            (∀ R ∈ S, R.IsHomogeneous (homogeneousSubmodule (Fin M) K) ∧ R.IsPrime ∧
              (∃ i : Fin M, X i ∉ R) ∧ Q ≤ R ∧ (∀ j : Fin r, j.val < t + 1 → F j ∈ R) ∧
              r - (t + 1) ≤ dS R ∧ MvPolynomial.HasHilbertDimDeg R (dS R) (gS R)) ∧
            (∑ R ∈ S, gS R) ≤ degOf P * e jt ∧
            (∀ p : ℙ K (Fin M → K), p ∈ Projectivization.idealZeroLocus P →
              eval p.rep (F jt) = 0 → ∃ R ∈ S, p ∈ Projectivization.idealZeroLocus R) := by
        intro P hP
        obtain ⟨hPHom, hPPrime, hPRel, hQP, hPF, hdim_lb, hPDim⟩ := hP_props P hP
        by_cases hFP : F jt ∈ P
        · refine ⟨{P}, fun _ ↦ dimOf P, fun _ ↦ degOf P, ?_,
            by simpa using Nat.mul_le_mul_left (degOf P) (he jt), fun p hp _ ↦ ⟨P, by simp, hp⟩⟩
          intro R hR; rw [Finset.mem_singleton.mp hR]
          refine ⟨hPHom, hPPrime, hPRel, hQP, fun j hj ↦ ?_,
            le_trans (Nat.sub_le_sub_left (Nat.le_succ t) r) hdim_lb, hPDim⟩
          by_cases hj' : j.val < t
          · exact hPF j hj'
          · exact (show j = jt from Fin.ext (by dsimp [jt]; omega)) ▸ hFP
        · obtain ⟨S, gS, -, -, hS_props, hS_sum, hS_cov⟩ :=
            MvPolynomial.exists_minimalPrimes_bezout_decomp hPHom hPPrime hPRel hPDim
              (by omega) (hF jt) hFP
          refine ⟨S, fun _ ↦ dimOf P - 1, gS, fun R hR ↦ ?_, hS_sum, hS_cov⟩
          obtain ⟨hRHom, hRPrime, hRRel, hPR, hFR, hRDim⟩ := hS_props R hR
          refine ⟨hRHom, hRPrime, hRRel, hQP.trans hPR, fun j hj ↦ ?_, by dsimp only; omega, hRDim⟩
          by_cases hj' : j.val < t
          · exact hPR (hPF j hj')
          · exact (show j = jt from Fin.ext (by dsimp [jt]; omega)) ▸ hFR
      choose S dS gS hS_props hS_sum hS_cov using hex_branch
      let Pset' := Pset.attach.biUnion fun P ↦ S P.1 P.2
      have huniq : ∀ R ∈ Pset', ∃ P : {x // x ∈ Pset}, R ∈ S P.1 P.2 := fun R hR ↦ by
        simpa [Pset'] using hR
      let dimOf' : Ideal (MvPolynomial (Fin M) K) → ℕ := fun R ↦
        if hR : R ∈ Pset' then dS (huniq R hR).choose.1 (huniq R hR).choose.2 R else 0
      let degOf' : Ideal (MvPolynomial (Fin M) K) → ℕ := fun R ↦
        if hR : R ∈ Pset' then gS (huniq R hR).choose.1 (huniq R hR).choose.2 R else 0
      refine ⟨Pset', dimOf', degOf', fun R hR ↦ by
        simp only [dimOf', degOf', hR, ↓reduceDIte]
        exact hS_props _ _ R (huniq R hR).choose_spec, ?_, fun p hp hFval ↦ by
        obtain ⟨P, hP, hpP⟩ := hcov p hp fun j hj ↦ hFval j (Nat.lt_succ_of_lt hj)
        obtain ⟨R, hR, hpR⟩ := hS_cov P hP p hpP (hFval jt (Nat.lt_succ_self t))
        exact ⟨R, Finset.mem_biUnion.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, hR⟩, hpR⟩⟩
      have hfilt : Finset.univ.filter (fun j : Fin r ↦ j.val < t + 1) =
          insert jt (Finset.univ.filter (fun j : Fin r ↦ j.val < t)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hj ↦ if hlt : j.val < t then Or.inr hlt
          else Or.inl (Fin.ext (by dsimp [jt]; omega)),
          by rintro (rfl | hlt); exacts [Nat.lt_succ_self t, Nat.lt_succ_of_lt hlt]⟩
      have hdeg_eq : ∀ (P : {x // x ∈ Pset}) (R : Ideal (MvPolynomial (Fin M) K)),
          R ∈ S P.1 P.2 → degOf' R = gS P.1 P.2 R := fun P R hRP ↦ by
        have hR' : R ∈ Pset' := Finset.mem_biUnion.mpr ⟨P, Finset.mem_attach _ P, hRP⟩
        simp only [degOf', hR', ↓reduceDIte]
        exact (hS_props _ _ R (huniq R hR').choose_spec).2.2.2.2.2.2.deg_eq
          (hS_props P.1 P.2 R hRP).2.2.2.2.2.2
      have hbi : ∑ R ∈ Pset', degOf' R ≤ ∑ P ∈ Pset.attach, ∑ R ∈ S P.1 P.2, degOf' R := by
        have hgen : ∀ (A : Finset {x // x ∈ Pset}),
            ∑ R ∈ A.biUnion (fun P ↦ S P.1 P.2), degOf' R ≤
              ∑ P ∈ A, ∑ R ∈ S P.1 P.2, degOf' R := fun A ↦ by
          induction A using Finset.induction_on with
          | empty => simp
          | @insert a A ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have h := Finset.sum_union_inter (s₁ := S a.1 a.2)
              (s₂ := A.biUnion fun P ↦ S P.1 P.2) (f := degOf')
            omega
        exact hgen Pset.attach
      have hbi2 : ∑ P ∈ Pset.attach, ∑ R ∈ S P.1 P.2, degOf' R ≤
          ∑ P ∈ Pset.attach, degOf P.1 * e jt :=
        (Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun R hR ↦ hdeg_eq P R hR).le.trans
          (Finset.sum_le_sum fun P _ ↦ hS_sum P.1 P.2)
      rw [hfilt, Finset.prod_insert (by simp [jt])]
      calc ∑ R ∈ Pset', degOf' R ≤ ∑ P ∈ Pset.attach, degOf P.1 * e jt := hbi.trans hbi2
        _ = (∑ P ∈ Pset, degOf P) * e jt := by
          rw [← Finset.sum_mul, Finset.sum_attach Pset degOf]
        _ ≤ (D * ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < t), e j) * e jt :=
          Nat.mul_le_mul_right _ hsum
        _ = D * (e jt * ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < t), e j) := by ring
  obtain ⟨Pset, dimOf, degOf, hP_props, hsum, hcov⟩ := hstep r le_rfl
  let U : Set (ℙ K (Fin M → K)) := {p | ∃ a : ι, eval p.rep (G a) ≠ 0}
  let Z := Projectivization.idealZeroLocus Q ∩
    {p : ℙ K (Fin M → K) | ∀ k : Fin r, eval p.rep (F k) = 0} ∩ U
  let PsetU := Pset.filter fun P ↦ (Projectivization.idealZeroLocus P ∩ U).Nonempty
  have hZ_sub : Z ⊆ ⋃ P ∈ PsetU, Projectivization.idealZeroLocus P ∩ U := by
    rintro p ⟨⟨hpQ, hpF⟩, hpU⟩
    obtain ⟨P, hP, hpP⟩ := hcov p hpQ fun j _ ↦ hpF j
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hP, ⟨p, hpP, hpU⟩⟩) ⟨hpP, hpU⟩
  have hP_sub_Z : ∀ P ∈ Pset, Projectivization.idealZeroLocus P ∩ U ⊆ Z :=
    fun P hP p ⟨hpP, hpU⟩ ↦
      let ⟨hPHom, _, _, hQP, hPF, _, _⟩ := hP_props P hP
      ⟨⟨Projectivization.idealZeroLocus_anti hQP hpP, fun k ↦
        (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p).mp hpP (F k) (hPF k k.isLt)⟩,
        hpU⟩
  have hP_dim0 : ∀ P ∈ PsetU, dimOf P = 0 := fun P hPU ↦ by
    have hP : P ∈ Pset := (Finset.mem_filter.mp hPU).1
    obtain ⟨p₀, hp₀P, a₀, ha₀⟩ := (Finset.mem_filter.mp hPU).2
    obtain ⟨hPHom, hPPrime, hPRel, _, _, _, hPDim⟩ := hP_props P hP
    by_contra hne0
    have hG_notP : G a₀ ∉ P := fun hGP ↦
      ha₀ ((Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p₀).mp hp₀P (G a₀) hGP)
    have hfinPU : (Projectivization.idealZeroLocus P ∩ U).Finite := hfin.subset (hP_sub_Z P hP)
    have hexLp : ∀ p ∈ hfinPU.toFinset, ∃ L : MvPolynomial (Fin M) K,
        L.IsHomogeneous 1 ∧ eval p.rep L = 0 ∧ L ∉ P := fun p _ ↦ by
      have hinfP := not_finite_idealZeroLocus_of_hilbertDim_pos hPHom hPPrime hPRel hPDim
        (Nat.pos_of_ne_zero hne0)
      have hne_sub : ∃ q ∈ Projectivization.idealZeroLocus P, q ≠ p := by
        by_contra hall; push Not at hall
        exact hinfP ((Set.finite_singleton p).subset fun q hq ↦
          Set.mem_singleton_iff.mpr (hall q hq))
      obtain ⟨q, hqP, hqp⟩ := hne_sub
      exact exists_linearForm_sep hPHom hqP hqp.symm
    choose Lp hLp_hom hLp_ev hLp_notP using hexLp
    let Hpoly : MvPolynomial (Fin M) K := G a₀ * ∏ p ∈ hfinPU.toFinset.attach, Lp p.1 p.2
    have hH_mem : Hpoly ∈ P.radical := by
      have hne_cone : (MvPolynomial.zeroLocus K P \ {0}).Nonempty :=
        ⟨p₀.rep, MvPolynomial.mem_zeroLocus_iff.mpr fun f hf ↦
          (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p₀).mp hp₀P f hf, p₀.rep_ne_zero⟩
      rw [MvPolynomial.mem_radical_iff_forall_ne_zero_zeroLocus (K := K) hPHom hne_cone]
      intro x hx hx0; rw [aeval_eq_eval]
      have hpx : Projectivization.mk K x hx0 ∈ Projectivization.idealZeroLocus P :=
        (Projectivization.mem_idealZeroLocus_mk_iff hPHom hx0).mpr fun f hf ↦
          (MvPolynomial.mem_zeroLocus_iff.mp hx) f hf
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K x hx0
      by_cases hU : Projectivization.mk K x hx0 ∈ U
      · have hmemS : Projectivization.mk K x hx0 ∈ hfinPU.toFinset :=
          hfinPU.mem_toFinset.mpr ⟨hpx, hU⟩
        have hzero : eval x (Lp _ hmemS) = 0 := by
          have h1 := hLp_ev _ hmemS
          rw [← hc, Units.smul_def, (hLp_hom _ hmemS).eval_smul, pow_one] at h1
          exact (mul_eq_zero.mp h1).resolve_left c.ne_zero
        simp only [Hpoly, map_mul, map_prod]
        rw [Finset.prod_eq_zero (Finset.mem_attach _ ⟨_, hmemS⟩) hzero, mul_zero]
      · have hGa0 : eval (Projectivization.mk K x hx0).rep (G a₀) = 0 := by
          by_contra hne; exact hU ⟨a₀, hne⟩
        rw [← hc, Units.smul_def, (hG a₀).eval_smul] at hGa0
        simp [Hpoly, (mul_eq_zero.mp hGa0).resolve_left (pow_ne_zero _ c.ne_zero)]
    rw [hPPrime.radical] at hH_mem
    rcases hPPrime.mem_or_mem hH_mem with hGP | hprodP
    · exact hG_notP hGP
    · obtain ⟨p, _, hpP⟩ := hPPrime.prod_mem_iff.mp hprodP; exact hLp_notP p.1 p.2 hpP
  have hP_ncard : ∀ P ∈ PsetU, (Projectivization.idealZeroLocus P ∩ U).ncard ≤ degOf P := by
    intro P hPU
    obtain ⟨hPHom, hPPrime, hPRel, _, _, _, hPDim⟩ := hP_props P (Finset.mem_filter.mp hPU).1
    rw [hP_dim0 P hPU] at hPDim
    have hsubP : (Projectivization.idealZeroLocus P ∩ U).Subsingleton :=
      (subsingleton_idealZeroLocus_of_hilbertDim_zero hPHom hPPrime hPRel hPDim).anti
        Set.inter_subset_left
    have : Finite (Projectivization.idealZeroLocus P ∩ U : Set (ℙ K (Fin M → K))) :=
      (hfin.subset (hP_sub_Z P (Finset.mem_filter.mp hPU).1)).to_subtype
    exact ((Set.ncard_le_one_iff_subsingleton).mpr hsubP).trans hPDim.one_le_deg
  have hZ_le : Z.ncard ≤ ∑ P ∈ PsetU, (Projectivization.idealZeroLocus P ∩ U).ncard := by
    refine (Set.ncard_le_ncard hZ_sub (PsetU.finite_toSet.biUnion fun P hPU ↦
      hfin.subset (hP_sub_Z P (Finset.mem_filter.mp hPU).1))).trans ?_
    have hgen : ∀ S : Finset (Ideal (MvPolynomial (Fin M) K)),
        (⋃ P ∈ S, Projectivization.idealZeroLocus P ∩ U).ncard ≤
          ∑ P ∈ S, (Projectivization.idealZeroLocus P ∩ U).ncard := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert P S hPS ih =>
        rw [Finset.sum_insert hPS, Finset.set_biUnion_insert]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    exact hgen PsetU
  have hfilt_univ : Finset.univ.filter (fun j : Fin r ↦ j.val < r) = Finset.univ := by
    ext j; simp
  rw [hfilt_univ] at hsum
  exact hZ_le.trans ((Finset.sum_le_sum hP_ncard).trans
    ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum))

/-- **Multi-Hypersurface Finite Bézout Cardinality Bound**: over an algebraically closed field `K`,
let `Q ⊆ K[X_0, ..., X_{M-1}]` be a relevant homogeneous prime ideal with `HasHilbertDimDeg Q r D`,
and let `F : Fin r → K[X_0, ..., X_{M-1}]` be homogeneous polynomials of positive degrees
`e : Fin r → ℕ` (`∀ k, 1 ≤ e k`). If the projective intersection
`Z = idealZeroLocus Q ∩ {p | ∀ k, eval p.rep (F k) = 0}` is finite, then
`Z.ncard ≤ D * ∏ k, e k`. -/
theorem ncard_idealZeroLocus_inter_forms_le [IsAlgClosed K] {M r D : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)}
    (hQHom : Q.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hQPrime : Q.IsPrime) (hQRel : ∃ i : Fin M, X i ∉ Q)
    (hQDim : MvPolynomial.HasHilbertDimDeg Q r D)
    {e : Fin r → ℕ} (he : ∀ k, 1 ≤ e k)
    {F : Fin r → MvPolynomial (Fin M) K} (hF : ∀ k, (F k).IsHomogeneous (e k))
    (hfin : (Projectivization.idealZeroLocus Q ∩
      {p : ℙ K (Fin M → K) | ∀ k : Fin r, eval p.rep (F k) = 0}).Finite) :
    (Projectivization.idealZeroLocus Q ∩
      {p : ℙ K (Fin M → K) | ∀ k : Fin r, eval p.rep (F k) = 0}).ncard ≤
      D * ∏ k : Fin r, e k := by
  have huniv : {p : ℙ K (Fin M → K) | ∃ _ : Unit, eval p.rep (1 : MvPolynomial (Fin M) K) ≠ 0} =
      Set.univ := by ext p; simp
  simpa [huniv] using ncard_idealZeroLocus_inter_forms_open_le hQHom hQPrime hQRel hQDim he hF
    (G := fun _ : Unit ↦ (1 : MvPolynomial (Fin M) K)) (dG := fun _ ↦ 0)
    (fun _ ↦ isHomogeneous_one (Fin M) K) (by simpa [huniv] using hfin)

/-! ### 3. Projected projective eigenvalue solution set and cardinality bound -/

/-- Projected projective eigenvalue solution set for a variety `V ⊆ ℙ K (Fin M → K)`, an operator
`H : Matrix (Fin M) (Fin M) K`, and a projection index set `S : Finset (Fin M)`. -/
def projectedEigenSolutions {M : ℕ} (V : Set (ℙ K (Fin M → K)))
    (H : Matrix (Fin M) (Fin M) K) (S : Finset (Fin M)) : Set (ℙ K (Fin M → K) × K) :=
  {q | q.1 ∈ V ∧ ∀ i ∈ S, (H.mulVec q.1.rep) i = q.2 * q.1.rep i}

/-- Unfolding equation for `projectedEigenSolutions`. -/
theorem projectedEigenSolutions_def {M : ℕ} (V : Set (ℙ K (Fin M → K)))
    (H : Matrix (Fin M) (Fin M) K) (S : Finset (Fin M)) :
    projectedEigenSolutions V H S =
      {q | q.1 ∈ V ∧ ∀ i ∈ S, (H.mulVec q.1.rep) i = q.2 * q.1.rep i} := by rfl

/-- Membership characterization of `projectedEigenSolutions`. -/
@[grind =]
theorem mem_projectedEigenSolutions_iff {M : ℕ} {V : Set (ℙ K (Fin M → K))}
    {H : Matrix (Fin M) (Fin M) K} {S : Finset (Fin M)} {q : ℙ K (Fin M → K) × K} :
    q ∈ projectedEigenSolutions V H S ↔
      q.1 ∈ V ∧ ∀ i ∈ S, (H.mulVec q.1.rep) i = q.2 * q.1.rep i := Iff.rfl

/-- Representative-independence of the projected eigenvalue condition. -/
theorem mem_projectedEigenSolutions_mk_iff {M : ℕ} {V : Set (ℙ K (Fin M → K))}
    {H : Matrix (Fin M) (Fin M) K} {S : Finset (Fin M)}
    {v : Fin M → K} (hv : v ≠ 0) (lam : K) :
    (Projectivization.mk K v hv, lam) ∈ projectedEigenSolutions V H S ↔
      Projectivization.mk K v hv ∈ V ∧ ∀ i ∈ S, (H.mulVec v) i = lam * v i := by
  rw [mem_projectedEigenSolutions_iff]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [← hc, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, Units.smul_def, Units.smul_def,
    smul_eq_mul, smul_eq_mul]
  change (c : K) * H.mulVec v i = lam * ((c : K) * v i) ↔ _
  rw [← mul_assoc, mul_comm lam (c : K), mul_assoc]
  exact mul_right_inj' c.ne_zero

private lemma ideal_map_renameEquiv_eq_comap {σ τ : Type*} (e : σ ≃ τ)
    (I : Ideal (MvPolynomial σ K)) :
    I.map (MvPolynomial.renameEquiv K e).toRingHom =
      I.comap (MvPolynomial.renameEquiv K e.symm).toRingHom := by
  ext g; rw [Ideal.mem_comap]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have h1 := Ideal.mem_map_of_mem (MvPolynomial.renameEquiv K e.symm).toRingHom hg
    have hcomp : (MvPolynomial.renameEquiv K e.symm).toRingHom.comp
        (MvPolynomial.renameEquiv K e).toRingHom = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    rwa [Ideal.map_map, hcomp, Ideal.map_id] at h1
  · simpa [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename] using
      Ideal.mem_map_of_mem (MvPolynomial.renameEquiv K e).toRingHom hg

private lemma isHomogeneous_vanishingIdeal_affineCone [Infinite K] {M : ℕ}
    (V : Set (ℙ K (Fin M → K))) :
    (MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)).IsHomogeneous
      (homogeneousSubmodule (Fin M) K) := by
  rw [isHomogeneous_ideal_iff_homogeneousComponent]
  intro t f hf; rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢; intro v hv
  let pT : Polynomial K := MvPolynomial.aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) f
  have hpT : pT = 0 := Polynomial.funext fun c ↦ by
    rw [Polynomial.eval_zero, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply]
    have hcomp : (Polynomial.aeval c).comp
        (MvPolynomial.aeval fun i ↦ Polynomial.C (v i) * Polynomial.X) =
        MvPolynomial.aeval (c • v) := MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, aeval_X]
      change v i * c = c * v i; exact mul_comm _ _
    rw [hcomp, aeval_eq_eval]; exact hf (c • v) (Projectivization.smul_mem_affineCone c hv)
  have hdecomp : pT = ∑ m ∈ Finset.range (f.totalDegree + 1),
      Polynomial.C (eval v (homogeneousComponent m f)) * Polynomial.X ^ m := by
    dsimp only [pT]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := f)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ aeval_line_hom v (homogeneousComponent_isHomogeneous m f)
  have hcoeff : pT.coeff t = eval v (homogeneousComponent t f) := by
    rw [hdecomp, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq]
    split_ifs with ht
    · rfl
    · rw [MvPolynomial.homogeneousComponent_eq_zero (n := t) (φ := f)
        (by rw [Finset.mem_range] at ht; omega), map_zero]
  rw [aeval_eq_eval, ← hcoeff, hpT, Polynomial.coeff_zero]

/-- **Projective Eigenvalue Bézout Bound**: over an algebraically closed field `K`, let
`V ⊆ ℙ K (Fin M → K)` be a Zariski-closed projective variety (`V = idealZeroLocus I_V`) whose
vanishing ideal `I_V = vanishingIdeal K (affineCone V)` is prime and relevant with
`HasHilbertDimDeg I_V d deg`. For any matrix `H : Matrix (Fin M) (Fin M) K` and any
`S : Finset (Fin M)` with `S.card = d + 1`, if `projectedEigenSolutions V H S` is finite, then
`(projectedEigenSolutions V H S).ncard ≤ (d + 1) * projIdealDegree I_V`. -/
theorem ncard_projectedEigenSolutions_le [IsAlgClosed K] {M d deg : ℕ}
    {V : Set (ℙ K (Fin M → K))}
    (hV_closed : Projectivization.idealZeroLocus
      (MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)) = V)
    (hV_prime : (MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)).IsPrime)
    (hV_rel : ∃ i : Fin M, X i ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone V))
    (hV_dim : MvPolynomial.HasHilbertDimDeg
      (MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)) d deg)
    (H : Matrix (Fin M) (Fin M) K) (S : Finset (Fin M)) (hS : S.card = d + 1)
    (hfin : (projectedEigenSolutions V H S).Finite) :
    (projectedEigenSolutions V H S).ncard ≤
      (d + 1) *
        projIdealDegree (MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)) := by
  classical
  have : Infinite K := infinite_of_isAlgClosed
  let I_V := MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)
  have hI_hom : I_V.IsHomogeneous (homogeneousSubmodule (Fin M) K) :=
    isHomogeneous_vanishingIdeal_affineCone V
  let eProd : Fin M × Fin 2 ≃ Fin (M * 2) := finProdFinEquiv (m := M) (n := 2)
  let Q := segreCylinderIdealFin I_V
  have hQ_hom : Q.IsHomogeneous (homogeneousSubmodule (Fin (M * 2)) K) := by
    rw [isHomogeneous_ideal_iff_homogeneousComponent]
    intro t f hf
    change f ∈ segreCylinderIdealFin I_V at hf
    change homogeneousComponent t f ∈ segreCylinderIdealFin I_V
    rw [segreCylinderIdealFin_def, ideal_map_renameEquiv_eq_comap, Ideal.mem_comap] at hf ⊢
    change MvPolynomial.renameEquiv K eProd.symm f ∈ segreCylinderIdeal I_V at hf
    change MvPolynomial.renameEquiv K eProd.symm (homogeneousComponent t f) ∈
      segreCylinderIdeal I_V
    rw [show MvPolynomial.renameEquiv K eProd.symm (homogeneousComponent t f) =
        homogeneousComponent t (MvPolynomial.renameEquiv K eProd.symm f) by
      simpa [MvPolynomial.renameEquiv_apply] using
        MvPolynomial.rename_homogeneousComponent (φ := eProd.symm) t f]
    exact homogeneousComponent_mem_of_mem (isHomogeneous_segreCylinderIdeal I_V) hf t
  have hQ_prime : Q.IsPrime := by
    dsimp only [Q]; rw [segreCylinderIdealFin_def, ideal_map_renameEquiv_eq_comap]
    exact (isPrime_segreCylinderIdeal hV_prime).comap _
  have hQ_rel : ∃ k : Fin (M * 2), X k ∉ Q := by
    obtain ⟨p, hp⟩ := exists_X_notMem_segreCylinderIdeal hV_rel
    refine ⟨eProd p, fun hmem ↦ hp ?_⟩
    change X (eProd p) ∈ segreCylinderIdealFin I_V at hmem
    rw [segreCylinderIdealFin_def, ideal_map_renameEquiv_eq_comap, Ideal.mem_comap] at hmem
    change rename eProd.symm (X (eProd p)) ∈ segreCylinderIdeal I_V at hmem
    rwa [rename_X, Equiv.symm_apply_apply] at hmem
  have hQ_dim : MvPolynomial.HasHilbertDimDeg Q (d + 1) ((d + 1) * deg) :=
    hasHilbertDimDeg_segreCylinderIdealFin hV_dim
  let eS : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let F : Fin (d + 1) → MvPolynomial (Fin (M * 2)) K := fun k ↦
    (∑ j : Fin M, C (H (eS k).1 j) * X (eProd (j, 0))) - X (eProd ((eS k).1, 1))
  have hF_hom : ∀ k : Fin (d + 1), (F k).IsHomogeneous 1 := fun k ↦
    (IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (isHomogeneous_C (Fin (M * 2)) (H (eS k).1 j)).mul
        (isHomogeneous_X K (eProd (j, 0)))).sub (isHomogeneous_X K _)
  let G : Fin M → MvPolynomial (Fin (M * 2)) K := fun i ↦ X (eProd (i, 0))
  have hG_hom : ∀ i : Fin M, (G i).IsHomogeneous 1 := fun i ↦ isHomogeneous_X K _
  let flatLin : (Fin M × Fin 2 → K) ≃ₗ[K] (Fin (M * 2) → K) :=
    LinearEquiv.funCongrLeft K K eProd.symm
  let emb : ℙ K (Fin M → K) × K → ℙ K (Fin (M * 2) → K) := fun q ↦
    Projectivization.map flatLin.toLinearMap flatLin.injective
      (Projectivization.segre K (q.1, Projectivization.mk K ![1, q.2] (by
        intro h0; exact one_ne_zero (congrFun h0 0))))
  have hemb_inj : Function.Injective emb := fun q₁ q₂ heq ↦ by
    have h2 := Projectivization.segre_injective (K := K)
      (Projectivization.map_injective flatLin.toLinearMap flatLin.injective heq)
    obtain ⟨hp1, hp2⟩ := Prod.ext_iff.mp h2
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hp2
    have hc1 : c = 1 := by simpa using congrFun hc 0
    exact Prod.ext hp1 (by simpa [hc1] using (congrFun hc 1).symm)
  let ZU := Projectivization.idealZeroLocus Q ∩
    {p : ℙ K (Fin (M * 2) → K) | ∀ k : Fin (d + 1), eval p.rep (F k) = 0} ∩
    {p : ℙ K (Fin (M * 2) → K) | ∃ i : Fin M, eval p.rep (G i) ≠ 0}
  have himg_eq : emb '' projectedEigenSolutions V H S = ZU := by
    ext z; constructor
    · rintro ⟨⟨p, lam⟩, ⟨hpV, hpEig⟩, rfl⟩
      have hv_ne : flatLin (Projectivization.segreVec K p.rep ![1, lam]) ≠ 0 := fun h0 ↦
        Projectivization.segreVec_ne_zero p.rep_ne_zero
          (fun h ↦ one_ne_zero (congrFun h 0))
          (flatLin.injective (h0.trans (map_zero flatLin).symm))
      have hemb_mk : emb (p, lam) =
          Projectivization.mk K (flatLin (Projectivization.segreVec K p.rep ![1, lam])) hv_ne := by
        dsimp only [emb]
        conv_lhs => rw [← p.mk_rep, Projectivization.segre_mk, Projectivization.map_mk]
        rfl
      have hseg_eval : ∀ g ∈ segreCylinderIdeal I_V,
          eval (Projectivization.segreVec K p.rep ![1, lam]) g = 0 := fun g hg ↦ by
        rw [segreCylinderIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          segreCylinderHom_eq_map_lift] at hg
        let liftEv : MvPolynomial (Fin 2) (MvPolynomial (Fin M) K) →ₐ[K] K :=
          (MvPolynomial.aeval (![1, lam] : Fin 2 → K)).comp
            (MvPolynomial.mapAlgHom (MvPolynomial.aeval p.rep))
        have hcomp : liftEv.comp segreCylLift =
            MvPolynomial.aeval (Projectivization.segreVec K p.rep ![1, lam]) :=
          MvPolynomial.algHom_ext fun ⟨i, b⟩ ↦ by
            simp [liftEv, segreCylLift, Projectivization.segreVec_apply]
        rw [← aeval_eq_eval, ← AlgHom.congr_fun hcomp g, AlgHom.comp_apply]
        have hmap0 : MvPolynomial.map (MvPolynomial.aeval p.rep).toRingHom
            (segreCylLift g) = 0 := by
          ext β; rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero]
          have hβ0 : (MvPolynomial.map (Ideal.Quotient.mk I_V) (segreCylLift g)).coeff β = 0 := by
            rw [hg]; simp
          rw [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hβ0
          exact hβ0 p.rep (Projectivization.rep_mem_affineCone_iff.mpr hpV)
        change MvPolynomial.aeval ![1, lam]
          (MvPolynomial.map (MvPolynomial.aeval p.rep).toRingHom (segreCylLift g)) = 0
        rw [hmap0, map_zero]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hemb_mk, Projectivization.mem_idealZeroLocus_mk_iff hQ_hom hv_ne]
        intro g hg
        change g ∈ segreCylinderIdealFin I_V at hg
        rw [segreCylinderIdealFin_def, ideal_map_renameEquiv_eq_comap, Ideal.mem_comap] at hg
        rw [show eval (flatLin (Projectivization.segreVec K p.rep ![1, lam])) g =
            eval (Projectivization.segreVec K p.rep ![1, lam])
              (MvPolynomial.renameEquiv K eProd.symm g) by
          rw [MvPolynomial.renameEquiv_apply, eval_rename]; rfl]
        exact hseg_eval _ hg
      · intro k
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K _ hv_ne
        rw [hemb_mk, ← hc, Units.smul_def, (hF_hom k).eval_smul]
        have hv0 : eval (flatLin (Projectivization.segreVec K p.rep ![1, lam])) (F k) = 0 := by
          have hflat : ∀ (i : Fin M) (b : Fin 2),
              flatLin (Projectivization.segreVec K p.rep ![1, lam]) (eProd (i, b)) =
                p.rep i * (![1, lam] : Fin 2 → K) b := fun i b ↦ by
            simp [flatLin, Projectivization.segreVec_apply]
          simp only [F, map_sub, map_sum, map_mul, eval_C, eval_X, hflat, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one]
          have heig := hpEig (eS k).1 (eS k).2
          simp only [Matrix.mulVec, dotProduct] at heig; rw [heig, mul_comm]; exact sub_self _
        rw [hv0, mul_zero]
      · have hne0 : ∃ i : Fin M, p.rep i ≠ 0 := by
          by_contra hall; push Not at hall; exact p.rep_ne_zero (funext hall)
        obtain ⟨i₀, hi₀⟩ := hne0
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K _ hv_ne
        refine ⟨i₀, ?_⟩
        rw [hemb_mk, ← hc, Units.smul_def, (hG_hom i₀).eval_smul, pow_one]
        exact mul_ne_zero c.ne_zero (by simp [G, flatLin, Projectivization.segreVec_apply, hi₀])
    · rintro ⟨⟨hzQ, hzF⟩, ⟨i₀, hi₀⟩⟩
      let v : Fin M → K := fun i ↦ z.rep (eProd (i, 0))
      have hv0 : v ≠ 0 := fun h0 ↦ hi₀ (by simpa [G, v] using congrFun h0 i₀)
      have hvi₀ : v i₀ ≠ 0 := by simpa [G, v] using hi₀
      let lam : K := z.rep (eProd (i₀, 1)) / v i₀
      have hminor : ∀ i : Fin M, z.rep (eProd (i, 1)) = lam * v i := fun i ↦ by
        have hmin_mem : X (eProd (i, 1)) * X (eProd (i₀, 0)) -
            X (eProd (i, 0)) * X (eProd (i₀, 1)) ∈ Q := by
          change _ ∈ segreCylinderIdealFin I_V
          rw [segreCylinderIdealFin_def, ideal_map_renameEquiv_eq_comap, Ideal.mem_comap,
            segreCylinderIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          change segreCylinderHom I_V (rename eProd.symm
            (X (eProd (i, 1)) * X (eProd (i₀, 0)) - X (eProd (i, 0)) * X (eProd (i₀, 1)))) = 0
          simp only [map_sub, map_mul, rename_X, Equiv.symm_apply_apply, segreCylinderHom_X]; ring
        have hev := (Projectivization.mem_idealZeroLocus_iff_eval_rep hQ_hom z).mp hzQ _ hmin_mem
        simp only [map_sub, map_mul, eval_X] at hev
        have hmul : z.rep (eProd (i, 1)) * v i₀ = v i * z.rep (eProd (i₀, 1)) := sub_eq_zero.mp hev
        dsimp only [lam]
        rw [div_mul_eq_mul_div, mul_comm (z.rep (eProd (i₀, 1))) (v i), ← hmul,
          mul_div_cancel_right₀ _ hvi₀]
      have hpV : Projectivization.mk K v hv0 ∈ V := by
        rw [← hV_closed, Projectivization.mem_idealZeroLocus_mk_iff hI_hom hv0]
        intro f hf
        let f0 : MvPolynomial (Fin (M * 2)) K := rename (fun i : Fin M ↦ eProd (i, 0)) f
        have hf0_Q : f0 ∈ Q := by
          change f0 ∈ segreCylinderIdealFin I_V
          rw [segreCylinderIdealFin_def, ideal_map_renameEquiv_eq_comap, Ideal.mem_comap,
            segreCylinderIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          have hren : (MvPolynomial.renameEquiv K eProd.symm).toRingHom f0 =
              rename (fun i : Fin M ↦ (i, (0 : Fin 2))) f := by
            change rename eProd.symm (rename (fun i ↦ eProd (i, 0)) f) = _
            rw [rename_rename]
            exact congrFun (congrArg (fun g : Fin M → Fin M × Fin 2 ↦ (rename g : _ → _))
              (funext fun i ↦ eProd.symm_apply_apply (i, 0))) f
          change segreCylinderHom I_V ((MvPolynomial.renameEquiv K eProd.symm).toRingHom f0) = 0
          rw [hren, ← MvPolynomial.sum_homogeneousComponent (φ := f), map_sum, map_sum]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          let fm := homogeneousComponent m f
          have hfm_hom : fm.IsHomogeneous m := homogeneousComponent_isHomogeneous m f
          have heval_seg : segreCylinderHom I_V (rename (fun i : Fin M ↦ (i, (0 : Fin 2))) fm) =
              MvPolynomial.C (Ideal.Quotient.mk I_V fm) * MvPolynomial.X (0 : Fin 2) ^ m := by
            conv_lhs => rw [fm.as_sum]
            rw [map_sum, map_sum]
            have hsum_eq : ∑ d ∈ fm.support, segreCylinderHom I_V
                (rename (fun i : Fin M ↦ (i, (0 : Fin 2)))
                  (MvPolynomial.monomial d (fm.coeff d))) =
                ∑ d ∈ fm.support, MvPolynomial.C (Ideal.Quotient.mk I_V
                  (MvPolynomial.monomial d (fm.coeff d))) * MvPolynomial.X 0 ^ m := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              rw [MvPolynomial.monomial_eq, map_mul, map_mul, rename_C,
                show segreCylinderHom I_V (C (fm.coeff d)) =
                  C (Ideal.Quotient.mk I_V (C (fm.coeff d))) by
                  rw [segreCylinderHom_def, aeval_C]; rfl,
                Finsupp.prod, map_prod, map_prod]
              have hprod : ∏ i ∈ d.support, segreCylinderHom I_V
                  (rename (fun j : Fin M ↦ (j, (0 : Fin 2))) (X i ^ d i)) =
                  MvPolynomial.C (Ideal.Quotient.mk I_V (∏ i ∈ d.support, X i ^ d i)) *
                    MvPolynomial.X 0 ^ d.degree := by
                have hstep1 : ∀ i ∈ d.support, segreCylinderHom I_V
                    (rename (fun j : Fin M ↦ (j, (0 : Fin 2))) (X i ^ d i)) =
                    (MvPolynomial.C (Ideal.Quotient.mk I_V (X i)) ^ d i) *
                      (MvPolynomial.X (0 : Fin 2) ^ d i) := fun i _ ↦ by
                  rw [map_pow, map_pow, rename_X, segreCylinderHom_X, mul_pow]
                rw [Finset.prod_congr rfl hstep1, Finset.prod_mul_distrib,
                  Finset.prod_pow_eq_pow_sum]
                congr 1; rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by
                  rw [map_pow, map_pow]
              rw [hprod, isHomogeneous_degree_eq hfm_hom hd, ← mul_assoc, ← map_mul, ← map_mul]
            rw [hsum_eq, ← Finset.sum_mul, ← map_sum, ← map_sum, ← fm.as_sum]
          change segreCylinderHom I_V (rename (fun i : Fin M ↦ (i, (0 : Fin 2))) fm) = 0
          rw [heval_seg,
            Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hI_hom hf m),
            map_zero, zero_mul]
        have hev := (Projectivization.mem_idealZeroLocus_iff_eval_rep hQ_hom z).mp hzQ f0 hf0_Q
        rwa [show eval z.rep f0 = eval v f by rw [eval_rename]; rfl] at hev
      refine ⟨(Projectivization.mk K v hv0, lam), ?_, ?_⟩
      · rw [mem_projectedEigenSolutions_mk_iff hv0 lam]
        refine ⟨hpV, fun i hi ↦ ?_⟩
        have hFk := hzF (eS.symm ⟨i, hi⟩)
        simp only [F, map_sub, map_sum, map_mul, eval_C, eval_X, Equiv.apply_symm_apply] at hFk
        have hsub0 : ∑ j : Fin M, H i j * v j = z.rep (eProd (i, 1)) := sub_eq_zero.mp hFk
        rwa [hminor i] at hsub0
      · dsimp only [emb]; rw [Projectivization.segre_mk, Projectivization.map_mk]
        conv_rhs => rw [← z.mk_rep]
        refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
        rw [one_smul]; funext idx
        have hpair : idx = eProd (eProd.symm idx) := (Equiv.apply_symm_apply eProd idx).symm
        rcases h : eProd.symm idx with ⟨i, b⟩
        rw [hpair, h]; fin_cases b
        · simp [flatLin, Projectivization.segreVec_apply, v]
        · simp [flatLin, Projectivization.segreVec_apply, hminor i, mul_comm]
  have hZU_fin : ZU.Finite := himg_eq ▸ hfin.image emb
  rw [projIdealDegree_eq_of_hasHilbertDimDeg hV_dim,
    show (projectedEigenSolutions V H S).ncard = ZU.ncard by
      rw [← himg_eq, Set.ncard_image_of_injective _ hemb_inj]]
  simpa [Finset.prod_const, Fintype.card_fin] using
    ncard_idealZeroLocus_inter_forms_open_le hQ_hom hQ_prime hQ_rel hQ_dim (fun _ ↦ le_rfl) hF_hom
      hG_hom hZU_fin

end BezoutAndEigenvalue

/-! ### 4. Concrete witnesses -/

section ConcreteWitnesses

/-- Concrete Segre cylinder degree witness for the smooth quadric `Q = X 0 * X 3 - X 1 * X 2` in
`ℙ^3` over any field `K`: its Segre cylinder ideal has Hilbert dimension `3` and degree `6`. -/
private theorem segreCylinderIdeal_smoothQuadric_witness (K : Type*) [Field K] :
    let Q : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2
    let I : Ideal (MvPolynomial (Fin 4) K) := Ideal.ofList [Q]
    MvPolynomial.HasHilbertDimDeg (segreCylinderIdeal I) 3 6 := by
  intro Q I
  have hQ_hom : Q.IsHomogeneous 2 :=
    ((isHomogeneous_X K (0 : Fin 4)).mul (isHomogeneous_X K 3)).sub
      ((isHomogeneous_X K 1).mul (isHomogeneous_X K 2))
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (eval (![1, 0, 0, 1] : Fin 4 → K)) h0; simp [Q] at h1
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 4) K)
      (List.ofFn fun _ : Fin 1 ↦ Q) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_iff_Fin]
    intro i; fin_cases i
    have hbot : Ideal.ofList (List.take (0 : ℕ) [Q]) •
        (⊤ : Ideal (MvPolynomial (Fin 4) K)) = ⊥ := by simp
    change IsSMulRegular (MvPolynomial (Fin 4) K ⧸
      Ideal.ofList (List.take (0 : ℕ) [Q]) • (⊤ : Ideal (MvPolynomial (Fin 4) K))) Q
    rw [((Submodule.quotEquivOfEqBot _ hbot).isSMulRegular_congr _)]
    exact IsSMulRegular.of_ne_zero hQ_ne
  have hI_eq : Ideal.ofList (List.ofFn fun _ : Fin 1 ↦ Q) = I := by simp [I]
  have hdim : MvPolynomial.HasHilbertDimDeg I 2 2 := by
    rw [← hI_eq]
    simpa using hasHilbertDimDeg_completeIntersection_quadrics (N := 3) (s := 1) (by omega)
      hreg (fun _ ↦ hQ_hom)
  exact hasHilbertDimDeg_segreCylinderIdeal hdim

/-- Concrete projected projective eigenvalue Bézout witness over `ℂ`: for `ℙ^1`, `H = diag(1, 2)`,
and `S = {0, 1}`, the solution set has `ncard ≤ 2` and contains `([e_0], 1)` and `([e_1], 2)`. -/
theorem projectedEigenSolutions_witness_complex :
    let V : Set (ℙ ℂ (Fin 2 → ℂ)) := Set.univ
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let S : Finset (Fin 2) := Finset.univ
    (projectedEigenSolutions V H S).ncard ≤ 2 ∧
      (Projectivization.mk ℂ ![1, 0] (by intro h; exact one_ne_zero (congrFun h 0)), (1 : ℂ)) ∈
        projectedEigenSolutions V H S ∧
      (Projectivization.mk ℂ ![0, 1] (by intro h; exact one_ne_zero (congrFun h 1)), (2 : ℂ)) ∈
        projectedEigenSolutions V H S := by
  intro V H S
  have hI_bot : MvPolynomial.vanishingIdeal ℂ (Projectivization.affineCone V) = ⊥ := by
    rw [eq_bot_iff]; intro f hf
    exact MvPolynomial.funext fun v ↦ by
      rw [map_zero]
      exact hf v (by
        rw [Projectivization.mem_affineCone_iff]
        by_cases hv : v = 0
        · exact Or.inl hv
        · exact Or.inr ⟨hv, trivial⟩)
  have hclosed : Projectivization.idealZeroLocus
      (MvPolynomial.vanishingIdeal ℂ (Projectivization.affineCone V)) = V := by
    rw [hI_bot, Projectivization.idealZeroLocus_bot]
  have hprime : (MvPolynomial.vanishingIdeal ℂ (Projectivization.affineCone V)).IsPrime := by
    rw [hI_bot]; exact Ideal.isPrime_bot
  have hrel : ∃ i : Fin 2, X i ∉ MvPolynomial.vanishingIdeal ℂ (Projectivization.affineCone V) :=
    ⟨0, by rw [hI_bot]; simp⟩
  have hdim : MvPolynomial.HasHilbertDimDeg
      (MvPolynomial.vanishingIdeal ℂ (Projectivization.affineCone V)) 1 1 := by
    rw [hI_bot]; exact MvPolynomial.hasHilbertDimDeg_bot_fin ℂ (M := 2) (by omega)
  let e0 : ℙ ℂ (Fin 2 → ℂ) :=
    Projectivization.mk ℂ ![1, 0] (by intro h; exact one_ne_zero (congrFun h 0))
  let e1 : ℙ ℂ (Fin 2 → ℂ) :=
    Projectivization.mk ℂ ![0, 1] (by intro h; exact one_ne_zero (congrFun h 1))
  have hsub : projectedEigenSolutions V H S ⊆ {(e0, 1), (e1, 2)} := by
    rintro ⟨p, lam⟩ ⟨_, heig⟩
    have h0 : p.rep 0 = lam * p.rep 0 := by
      have := heig 0 (Finset.mem_univ 0); simpa [H, Matrix.mulVec_diagonal] using this
    have h1 : 2 * p.rep 1 = lam * p.rep 1 := by
      have := heig 1 (Finset.mem_univ 1); simpa [H, Matrix.mulVec_diagonal] using this
    by_cases hp0 : p.rep 0 = 0
    · have hp1 : p.rep 1 ≠ 0 := fun h1' ↦
        p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      have hlam : lam = 2 := mul_right_cancel₀ hp1 h1.symm
      refine Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Prod.ext ?_ hlam))
      rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨p.rep 1, by
        ext i; fin_cases i <;> simp [hp0]⟩
    · have hlam : lam = 1 := mul_right_cancel₀ hp0 (by simpa using h0.symm)
      have hp1 : p.rep 1 = 0 := by rw [hlam, one_mul] at h1; linear_combination h1
      refine Set.mem_insert_iff.mpr (Or.inl (Prod.ext ?_ hlam))
      rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨p.rep 0, by
        ext i; fin_cases i <;> simp [hp1]⟩
  have hfin : (projectedEigenSolutions V H S).Finite :=
    ((Set.finite_singleton _).insert _).subset hsub
  have hbound := ncard_projectedEigenSolutions_le hclosed hprime hrel hdim H S (by simp [S]) hfin
  rw [projIdealDegree_eq_of_hasHilbertDimDeg hdim] at hbound
  refine ⟨by simpa using hbound, ?_, ?_⟩
  · rw [mem_projectedEigenSolutions_mk_iff]
    exact ⟨trivial, fun i _ ↦ by fin_cases i <;> simp [H, Matrix.mulVec_diagonal]⟩
  · rw [mem_projectedEigenSolutions_mk_iff]
    exact ⟨trivial, fun i _ ↦ by fin_cases i <;> simp [H, Matrix.mulVec_diagonal]⟩

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry
