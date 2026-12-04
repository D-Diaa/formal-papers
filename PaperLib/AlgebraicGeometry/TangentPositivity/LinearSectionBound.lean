module

public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Trivialization
public import PaperLib.AlgebraicGeometry.TangentPositivity.LinearSectionAlgebra
public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperPositivity
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym
import PaperLib.AlgebraicGeometry.TangentPositivity.ConeElimination
import PaperLib.AlgebraicGeometry.TangentPositivity.SectionCutting
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.Constructible.Jacobson

/-!
# Linear Section Degree Bound for Ample Line Bundles

For a linearly independent family of `k + 1` global sections `s : Fin (k + 1) → Γ(L, ⊤)` of an
ample line bundle `L` on an `n`-dimensional integral proper variety `X` over an algebraically
closed field `K`, this module bounds the codimension of the image of the induced rational map
`X ⇢ ℙ^k_K` in terms of the top self-intersection number `Δ_{L, …, L}(𝒪_X)`:

* `isDomain_globalSectionRing`: if `L` has a nonzero global section on an integral scheme `X`,
  then `L.globalSectionRing` is an integral domain.
* `globalSectionRingEvalGradedHom` and `globalSectionRingKer`: the graded evaluation homomorphism
  `K[X_0, …, X_k] →+*ᵍ L.globalSectionRing` and its homogeneous prime kernel `I`.
* `exists_dim_le_of_globalSectionRingKer`: `∃ r ≤ k, dim (K[X] / I) = r + 1`.
* `codim_succ_le_snapperDiff_of_linearIndependent`: `k - r + 1 ≤ Δ_{L, …, L}(𝒪_X)`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace Topology TauCeti.AlgebraicGeometry
open HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

universe u

section GenericNonvanishing

private lemma genericPoint_notMem_support_effectiveCartier {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    genericPoint X ∉ (I.support : Set X) := by
  intro hmem
  obtain ⟨U, hxU, a, ha, hIa⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI (genericPoint X)
  let hU : IsAffineOpen U.1 := U.2
  have _ : Nonempty (Spec Γ(X, U)) := ⟨hU.isoSpec.hom ⟨genericPoint X, hxU⟩⟩
  have _ : IsIntegral (Spec Γ(X, U)) := isIntegral_of_isOpenImmersion hU.fromSpec
  let a' : Γ(Spec Γ(X, U), ⊤) := (Scheme.ΓSpecIso Γ(X, U)).inv a
  have ha'0 : a' ≠ 0 := by
    intro h0
    have h0' : a = 0 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).1
      (by simpa [a'] using h0)
    let x₀ : Spec Γ(X, U) := hU.primeIdealOf ⟨genericPoint X, hxU⟩
    have _ : Nontrivial Γ(X, U) :=
      ⟨⟨0, 1, fun h01 ↦ x₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (h01 ▸ x₀.asIdeal.zero_mem) isUnit_one)⟩⟩
    exact zero_ne_one (ha (by simp [h0'] : a • (0 : Γ(X, U)) = a • (1 : Γ(X, U))))
  let g' : Spec Γ(X, U) := hU.primeIdealOf ⟨genericPoint X, hxU⟩
  have hg'_eq : g' = genericPoint (Spec Γ(X, U)) := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    rw [← Order.coheight_eq_zero, ← coheight_eq_of_isOpenImmersion hU.fromSpec,
      hU.fromSpec_primeIdealOf ⟨genericPoint X, hxU⟩, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hg'_zero : genericPoint (Spec Γ(X, U)) ∈ (Spec Γ(X, U)).zeroLocus {a'} := by
    rw [← hg'_eq, Scheme.mem_zeroLocus_iff]
    intro f hf hmem'
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [← hU.fromSpec_preimage_basicOpen'] at hmem'
    have hmemU : hU.fromSpec g' ∈ U.1 := by
      rw [hU.fromSpec_primeIdealOf ⟨genericPoint X, hxU⟩]
      exact hxU
    have hsup := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hmemU).mp
      (by rwa [hU.fromSpec_primeIdealOf ⟨genericPoint X, hxU⟩])
    rw [hIa, Scheme.mem_zeroLocus_iff] at hsup
    exact hsup a (Ideal.mem_span_singleton_self a) hmem'
  exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_notMem_zeroLocus ha'0 hg'_zero

private lemma genericPoint_mem_nonvanishingLocus_of_ne_zero {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    genericPoint X ∈ L.obj.nonvanishingLocus s := by
  have hreg : L.IsRegularSection s := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hs
  have hnot := genericPoint_notMem_support_effectiveCartier
    hreg.isEffectiveCartier_zeroLocusIdealSheaf
  have hcompl := congrArg SetLike.coe (L.compl_support_zeroLocusIdealSheaf s)
  change genericPoint X ∈ (L.obj.nonvanishingLocus s : Set X)
  rw [← hcompl]
  exact hnot

private lemma restrictGradedSections_injective_of_nonempty {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) {U : X.Opens} [Nonempty U] :
    Function.Injective (L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop) := by
  have hcomp : ∀ (x : L.globalSectionRing) (d : ℕ),
      (L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop x) d =
        (L.gradedSymmetricAlgebra.obj.X d).presheaf.map U.leTop.op (x d) := by
    intro x
    refine DirectSum.induction_on x (fun d ↦ by simp) (fun n a d ↦ ?_) (fun x y ihx ihy d ↦ ?_)
    · rw [CategoryTheory.CommMon.restrictGradedSections_of]
      by_cases hnd : n = d
      · subst hnd
        rw [DirectSum.of_eq_same (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)),
          DirectSum.of_eq_same (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, ⊤))]
      · rw [DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) _ _ _
            (Ne.symm hnd),
          DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, ⊤)) _ _ _
            (Ne.symm hnd), map_zero]
    · rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ihx d, ihy d, map_add]
  intro x y hxy
  ext d
  let Ld : InvertibleSheaf X := ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
  apply InvertibleSheaf.map_injective_of_isIntegral Ld U.leTop
  have h1 := congrArg (· d) hxy
  rwa [hcomp x d, hcomp y d] at h1

/-- If an invertible sheaf `L` on an integral scheme `X` has a nonzero global section, then its
global graded section ring `L.globalSectionRing` is an integral domain. -/
theorem isDomain_globalSectionRing {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    IsDomain L.globalSectionRing := by
  let V₀ : X.Opens := L.obj.nonvanishingLocus s
  have _ : Nonempty V₀ := ⟨⟨genericPoint X, genericPoint_mem_nonvanishingLocus_of_ne_zero L hs⟩⟩
  let e₀ : Γ(L.obj, V₀) := L.obj.presheaf.map V₀.leTop.op s
  have he₀ : L.obj.nonvanishingLocus e₀ = V₀ := by
    dsimp only [e₀]
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact inf_idem V₀
  let Φ : Polynomial Γ(X, V₀) ≃ₐ[Γ(X, V₀)] L.gradedSectionRing V₀ :=
    L.polynomialGradedSectionRingAlgEquiv e₀ he₀
  have _ : IsDomain (L.gradedSectionRing V₀) := Φ.symm.injective.isDomain Φ.symm.toRingHom
  exact (restrictGradedSections_injective_of_nonempty L (U := V₀)).isDomain
    (L.gradedSymmetricAlgebra.obj.restrictGradedSections V₀.leTop)

end GenericNonvanishing

section GradedEvaluation

variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

private lemma eq_sum_C_mul_X_of_hom_one {k : ℕ} {p : MvPolynomial (Fin (k + 1)) K}
    (hp : p.IsHomogeneous 1) :
    p = ∑ i : Fin (k + 1), MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m.sum (fun _ e ↦ e) = 1
  · have hmsum : ∑ i ∈ m.support, m i = 1 := hm
    obtain ⟨i, hi⟩ : ∃ i ∈ m.support, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact absurd (Finset.sum_eq_zero fun i hi ↦ hall i hi) (by omega)
    have hcard : m = Finsupp.single i 1 := by
      refine Finsupp.ext fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        have hle : m j ≤ m.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi.1
        have hpos : 0 < m j := Nat.pos_of_ne_zero hi.2
        rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]
        by_contra hmj
        have h2 := Finset.add_le_sum (f := fun t ↦ m t) (fun _ _ ↦ Nat.zero_le _)
          hi.1 (Finsupp.mem_support_iff.mpr hmj) (Ne.symm hji)
        have hpi : 0 < m i := Nat.pos_of_ne_zero hi.2
        have hpj : 0 < m j := Nat.pos_of_ne_zero hmj
        omega
    rw [hcard, Finset.sum_eq_single i]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro j _ hji
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦
        hji (by simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] using
          congrArg (· j) h)
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  · have h0 : p.coeff m = 0 := by
      by_contra hne
      have hw : m.sum (fun _ e ↦ e) = 1 := by
        simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using hp hne
      exact hm hw
    rw [h0, Eq.comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : Finsupp.single i 1 ≠ m := fun heq ↦
      hm (by rw [← heq, Finsupp.sum_single_index rfl])
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]

private lemma eval₂Hom_mem_globalSectionRingGrading (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) {d : ℕ} {f : MvPolynomial (Fin (k + 1)) K}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d) :
    MvPolynomial.eval₂Hom
        ((algebraMap Γ(X, ⊤) L.globalSectionRing).comp
          (Scheme.Modules.baseRingToGlobalSections K X))
        (fun i ↦ L.toGlobalDegreeOneSection (s i)) f ∈
      L.globalSectionRingGrading d := by
  let α : K →+* L.globalSectionRing :=
    (algebraMap Γ(X, ⊤) L.globalSectionRing).comp (Scheme.Modules.baseRingToGlobalSections K X)
  let g : Fin (k + 1) → L.globalSectionRing := fun i ↦ L.toGlobalDegreeOneSection (s i)
  have hf_hom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).mp hf
  rw [MvPolynomial.as_sum f, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have hmd : m.sum (fun _ e ↦ e) = d := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      hf_hom (MvPolynomial.mem_support_iff.mp hm)
  have hα : α (f.coeff m) ∈ L.globalSectionRingGrading 0 := by
    change algebraMap Γ(X, ⊤) L.globalSectionRing _ ∈ L.globalSectionRingGrading 0
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (SetLike.one_mem_graded L.globalSectionRingGrading)
  have hprod : m.prod (fun i e ↦ g i ^ e) ∈ L.globalSectionRingGrading d := by
    rw [Finsupp.prod]
    have hmem := SetLike.prod_mem_graded (A := L.globalSectionRingGrading)
      (F := m.support) (i := fun j ↦ m j) (g := fun j ↦ g j ^ m j) (fun j _ ↦ by
        have h1 := SetLike.pow_mem_graded (m j) (L.toGlobalDegreeOneSection_mem_grade_one (s j))
        rwa [smul_eq_mul, mul_one] at h1)
    have hsum : ∑ i ∈ m.support, m i = d := by simpa only [Finsupp.sum] using hmd
    rwa [hsum] at hmem
  have hmul := SetLike.mul_mem_graded hα hprod
  rwa [zero_add] at hmul

/-- The graded ring homomorphism `K[X_0, …, X_k] →+*ᵍ L.globalSectionRing` sending `X_i` to the
degree-one global section `s i`. -/
def globalSectionRingEvalGradedHom (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) :
    MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K →+*ᵍ L.globalSectionRingGrading where
  toRingHom := MvPolynomial.eval₂Hom
    ((algebraMap Γ(X, ⊤) L.globalSectionRing).comp
      (Scheme.Modules.baseRingToGlobalSections K X))
    (fun i ↦ L.toGlobalDegreeOneSection (s i))
  map_mem hx := eval₂Hom_mem_globalSectionRingGrading K L s hx

@[simp]
theorem globalSectionRingEvalGradedHom_C (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (c : K) :
    globalSectionRingEvalGradedHom K L s (MvPolynomial.C c) =
      algebraMap Γ(X, ⊤) L.globalSectionRing (Scheme.Modules.baseRingToGlobalSections K X c) := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = _
  exact MvPolynomial.eval₂Hom_C _ _ c

@[simp]
theorem globalSectionRingEvalGradedHom_X (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (i : Fin (k + 1)) :
    globalSectionRingEvalGradedHom K L s (MvPolynomial.X i) = L.toGlobalDegreeOneSection (s i) := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i) = _
  exact MvPolynomial.eval₂Hom_X' _ _ i

private lemma ker_isHomogeneous_of_gradedRingHom {A B : Type u} [CommRing A] [CommRing B]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R A] [Algebra S B]
    {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (F : 𝒜 →+*ᵍ ℬ) :
    (RingHom.ker F.toRingHom).IsHomogeneous 𝒜 := by
  classical
  intro i f hf
  change F f = 0 at hf
  change F (DirectSum.decompose 𝒜 f i : A) = 0
  have hdec : DirectSum.decompose ℬ (F f) =
      ∑ j ∈ (DirectSum.decompose 𝒜 f).support,
        DirectSum.of (fun n ↦ ℬ n) j ⟨F (DirectSum.decompose 𝒜 f j : A),
          F.map_mem (DirectSum.decompose 𝒜 f j).2⟩ := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 f, map_sum, DirectSum.decompose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact DirectSum.decompose_of_mem ℬ (F.map_mem (DirectSum.decompose 𝒜 f j).2)
  have hzero : (DirectSum.decompose ℬ (F f) i : B) = 0 := by
    rw [hf, DirectSum.decompose_zero]; rfl
  rw [hdec, DirectSum.sum_apply] at hzero
  by_cases hi : i ∈ (DirectSum.decompose 𝒜 f).support
  · rw [Finset.sum_eq_single i] at hzero
    · simpa only [DirectSum.of_eq_same] using hzero
    · intro j _ hji
      rw [DirectSum.of_eq_of_ne (β := fun n ↦ ℬ n) _ _ _ (Ne.symm hji)]
    · intro h; exact absurd hi h
  · have h0 : DirectSum.decompose 𝒜 f i = 0 := DFinsupp.notMem_support_iff.mp hi
    have h0' : (DirectSum.decompose 𝒜 f i : A) = 0 := congrArg Subtype.val h0
    rw [h0', map_zero]

/-- The homogeneous kernel of `globalSectionRingEvalGradedHom K L s` in `K[X_0, …, X_k]`. -/
def globalSectionRingKer (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) :=
  ⟨RingHom.ker (globalSectionRingEvalGradedHom K L s).toRingHom,
    ker_isHomogeneous_of_gradedRingHom (globalSectionRingEvalGradedHom K L s)⟩

/-- Membership in `(globalSectionRingKer K L s).toIdeal` is vanishing under
`globalSectionRingEvalGradedHom K L s`. -/
theorem mem_globalSectionRingKer_iff (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (f : MvPolynomial (Fin (k + 1)) K) :
    f ∈ (globalSectionRingKer K L s).toIdeal ↔
      globalSectionRingEvalGradedHom K L s f = 0 := by rfl

/-- When `X` is integral and `s 0 ≠ 0`, the kernel `globalSectionRingKer K L s` is prime. -/
theorem isPrime_globalSectionRingKer [IsIntegral X] (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (hs0 : s 0 ≠ 0) :
    (globalSectionRingKer K L s).toIdeal.IsPrime := by
  have _ : IsDomain L.globalSectionRing := isDomain_globalSectionRing L hs0
  exact RingHom.ker_isPrime (globalSectionRingEvalGradedHom K L s).toRingHom

private lemma toGlobalDegreeOneSection_injective (L : InvertibleSheaf X) :
    Function.Injective L.toGlobalDegreeOneSection := by
  intro a b hab
  rw [InvertibleSheaf.toGlobalDegreeOneSection_apply,
    InvertibleSheaf.toGlobalDegreeOneSection_apply,
    InvertibleSheaf.toDegreeOneSection_apply,
    InvertibleSheaf.toDegreeOneSection_apply] at hab
  have h1 := DirectSum.of_injective 1 hab
  rw [← Scheme.Modules.sectionsLinearEquiv_apply,
    ← Scheme.Modules.sectionsLinearEquiv_apply] at h1
  exact (Scheme.Modules.sectionsLinearEquiv L.degreeOneComponentIso ⊤).injective h1

/-- If `s : Fin (k + 1) → Γ(L.obj, ⊤)` is `K`-linearly independent, then
`globalSectionRingKer K L s` contains no nonzero linear form. -/
theorem globalSectionRingKer_degree_one_eq_zero (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (hs : LinearIndependent K s) :
    ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1,
      p ∈ (globalSectionRingKer K L s).toIdeal → p = 0 := by
  intro p hp hpker
  have hp_eq := eq_sum_C_mul_X_of_hom_one K ((MvPolynomial.mem_homogeneousSubmodule 1 p).mp hp)
  have hev : globalSectionRingEvalGradedHom K L s p = 0 :=
    (mem_globalSectionRingKer_iff K L s p).mp hpker
  rw [hp_eq, map_sum] at hev
  have hsum_eq : ∑ i : Fin (k + 1),
      globalSectionRingEvalGradedHom K L s
        (MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i) =
      L.toGlobalDegreeOneSection
        (∑ i : Fin (k + 1), p.coeff (Finsupp.single i 1) • s i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, globalSectionRingEvalGradedHom_C, globalSectionRingEvalGradedHom_X,
      ← Algebra.smul_def, ← LinearMap.map_smul, Scheme.Modules.base_smul_globalSections]
  rw [hsum_eq] at hev
  have hlin0 : ∑ i : Fin (k + 1), p.coeff (Finsupp.single i 1) • s i = 0 :=
    toGlobalDegreeOneSection_injective L (hev.trans (map_zero _).symm)
  have hcoeff0 : ∀ i : Fin (k + 1), p.coeff (Finsupp.single i 1) = 0 :=
    Fintype.linearIndependent_iff.mp hs _ hlin0
  rw [hp_eq]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff0 i, map_zero, zero_mul]

private lemma eq_C_of_isHomogeneous_zero {k : ℕ} {f : MvPolynomial (Fin (k + 1)) K}
    (hf : f.IsHomogeneous 0) : f = MvPolynomial.C (f.coeff 0) := by
  ext m
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp only [MvPolynomial.coeff_C, Ne.symm hm0, ↓reduceIte]
    by_contra hne
    have h0 : m.sum (fun _ e ↦ e) = 0 := by
      simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using hf hne
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    have hle : m i ≤ m.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr (by simpa using hi))
    exact hi (by simpa using Nat.le_zero.mp (hle.trans_eq h0))

/-- The quotient `K[X_0, …, X_k] / globalSectionRingKer K L s` has Krull dimension `r + 1` for
some `r ≤ k`. -/
theorem exists_dim_le_of_globalSectionRingKer [IsIntegral X] (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (hs : LinearIndependent K s) :
    ∃ r ≤ k, ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸
        (globalSectionRingKer K L s).toIdeal) = ((r + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  let I := globalSectionRingKer K L s
  have _ : I.toIdeal.IsPrime := isPrime_globalSectionRingKer K L s (hs.ne_zero 0)
  have hdimI := Ideal.height_add_ringKrullDim_quotient_of_finiteType K I.toIdeal
  have hfull : ringKrullDim (MvPolynomial (Fin (k + 1)) K) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  rw [hfull] at hdimI
  have hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) := by
    let M : Ideal (MvPolynomial (Fin (k + 1)) K) :=
      RingHom.ker (MvPolynomial.eval (0 : Fin (k + 1) → K))
    have hM_max : M.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
    have hIM : I.toIdeal ≤ M := by
      intro f hf
      rw [← DirectSum.sum_support_decompose
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f]
      refine Ideal.sum_mem M fun d _ ↦ ?_
      set fd : MvPolynomial (Fin (k + 1)) K :=
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f d :
          MvPolynomial (Fin (k + 1)) K)
      have hfd_hom : fd.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d fd).mp
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f d).2
      have hfd_I : fd ∈ I.toIdeal := I.isHomogeneous d hf
      cases d with
      | zero =>
        rw [eq_C_of_isHomogeneous_zero K hfd_hom] at hfd_I ⊢
        by_cases hc : fd.coeff 0 = 0
        · rw [hc, map_zero]; exact M.zero_mem
        · exfalso
          have hu : IsUnit (MvPolynomial.C (fd.coeff 0) : MvPolynomial (Fin (k + 1)) K) :=
            (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
          exact (inferInstance : I.toIdeal.IsPrime).ne_top (I.toIdeal.eq_top_of_isUnit_mem hfd_I hu)
      | succ d' =>
        change MvPolynomial.eval (0 : Fin (k + 1) → K) fd = 0
        rw [MvPolynomial.as_sum fd, map_sum]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmd : m.sum (fun _ e ↦ e) = d' + 1 := by
          simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
            hfd_hom (MvPolynomial.mem_support_iff.mp hm)
        have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hmd
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
        rw [MvPolynomial.eval_monomial]
        have hprod0 : m.prod (fun j e ↦ (0 : K) ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by simpa using hi))
            (zero_pow (by simpa using hi))
        simp only [Pi.zero_apply]
        rw [hprod0, mul_zero]
    let P₀ : PrimeSpectrum (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) := ⟨⊥, Ideal.isPrime_bot⟩
    let P₁ : PrimeSpectrum (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) :=
      ⟨Ideal.map (Ideal.Quotient.mk I.toIdeal) M,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
    have hlt : P₀ < P₁ := by
      refine lt_of_le_of_ne bot_le fun heq ↦ ?_
      have hX0_in_P1 : Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 0) ∈ P₁.asIdeal :=
        Ideal.mem_map_of_mem _ (show MvPolynomial.eval (0 : Fin (k + 1) → K) (MvPolynomial.X 0) = 0
          from by simp)
      rw [← heq] at hX0_in_P1
      have hX0_in_I : MvPolynomial.X (0 : Fin (k + 1)) ∈ I.toIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp hX0_in_P1
      exact MvPolynomial.X_ne_zero (0 : Fin (k + 1)) (globalSectionRingKer_degree_one_eq_zero K L s
        hs (MvPolynomial.X 0)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K 0))
        hX0_in_I)
    let seq : LTSeries (PrimeSpectrum (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal)) :=
      RelSeries.fromListIsChain [P₀, P₁] (List.cons_ne_nil _ _) (by simp [hlt])
    rw [ringKrullDim]
    simpa [seq] using Order.LTSeries.length_le_krullDim seq
  cases hval : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) with
  | bot => rw [hval] at hpos; exact absurd hpos (by simp)
  | coe e =>
    cases e with
    | top =>
      rw [hval] at hdimI
      cases hht : I.toIdeal.height with
      | top =>
        rw [hht] at hdimI
        have htop : (⊤ : ℕ∞) + ⊤ = ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hdimI
        rw [top_add] at htop; exact absurd htop (ENat.top_ne_natCast (k + 1))
      | coe m =>
        rw [hht] at hdimI
        have htop : (m : ℕ∞) + ⊤ = ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hdimI
        rw [add_top] at htop; exact absurd htop (ENat.top_ne_natCast (k + 1))
    | coe d =>
      rw [hval] at hpos hdimI
      have hd_pos : 1 ≤ d := by exact_mod_cast hpos
      have hd_le : d ≤ k + 1 := by
        cases hht : I.toIdeal.height with
        | top =>
          rw [hht] at hdimI
          have htop : (⊤ : ℕ∞) + (d : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hdimI
          rw [top_add] at htop; exact absurd htop (ENat.top_ne_natCast (k + 1))
        | coe m =>
          rw [hht] at hdimI
          have hm : m + d = k + 1 := by exact_mod_cast hdimI
          omega
      refine ⟨d - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hd_pos]
      rfl

end GradedEvaluation

section RationalMapHelpers

private lemma exists_open_inter_closure_subset_of_isConstructible {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} (hS : IsConstructible S) {y : Y} (hy : y ∈ S) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ W ∩ closure ({y} : Set Y) ⊆ S := by
  induction S, hS using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun _ hs _ ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun _ hs _ ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    refine ⟨U, hU.1, hy.1, fun z hz ↦ ⟨hz.1, fun hzV ↦ ?_⟩⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz.2 V hV.1 hzV
    exact hy.2 (Set.mem_singleton_iff.mp hw2 ▸ hw1)
  | sup s _ t _ ihs iht =>
    rcases hy with hy | hy
    · obtain ⟨W, hWo, hyW, hWsub⟩ := ihs hy
      exact ⟨W, hWo, hyW, hWsub.trans Set.subset_union_left⟩
    · obtain ⟨W, hWo, hyW, hWsub⟩ := iht hy
      exact ⟨W, hWo, hyW, hWsub.trans Set.subset_union_right⟩

private lemma eval₂Hom_C_mul_X_of_isHomogeneous {K R : Type u} [CommRing K] [CommRing R]
    {k d : ℕ} (α : K →+* R) (r : Fin (k + 1) → R)
    {f : MvPolynomial (Fin (k + 1)) K} (hf : f.IsHomogeneous d) :
    MvPolynomial.eval₂Hom (Polynomial.C.comp α) (fun i ↦ Polynomial.C (r i) * Polynomial.X) f =
      Polynomial.C (MvPolynomial.eval₂Hom α r f) * Polynomial.X ^ d := by
  rw [MvPolynomial.as_sum f, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m.sum (fun _ e ↦ e) = d := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
    Finsupp.prod, Finsupp.prod]
  have hprod : ∏ i ∈ m.support, (Polynomial.C (r i) * Polynomial.X) ^ m i =
      Polynomial.C (∏ i ∈ m.support, r i ^ m i) * Polynomial.X ^ (∑ i ∈ m.support, m i) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, show ∑ i ∈ m.support, m i = d from hmd, map_mul, mul_assoc]

private lemma lineEvalPoly_coeff_eq {K : Type u} [Field K] {k : ℕ} (w : Fin (k + 1) → K)
    (f : MvPolynomial (Fin (k + 1)) K) (d : ℕ) :
    (MvPolynomial.eval₂Hom (Polynomial.C : K →+* Polynomial K)
      (fun i ↦ Polynomial.C (w i) * Polynomial.X) f).coeff d =
      MvPolynomial.eval w (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f d :
          MvPolynomial (Fin (k + 1)) K) := by
  classical
  let ψ : MvPolynomial (Fin (k + 1)) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (w i) * Polynomial.X)
  have hterm (n : ℕ) : ψ (DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f n :
        MvPolynomial (Fin (k + 1)) K) =
      Polynomial.C (MvPolynomial.eval w (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f n :
          MvPolynomial (Fin (k + 1)) K)) * Polynomial.X ^ n := by
    have h1 := eval₂Hom_C_mul_X_of_isHomogeneous (RingHom.id K) w
      ((MvPolynomial.mem_homogeneousSubmodule n _).mp
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f n).2)
    rw [RingHom.comp_id] at h1
    exact h1
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f,
      map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  by_cases hd : d ∈ (DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f).support
  · rw [Finset.sum_eq_single d]
    · rw [hterm d, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro n _ hnd
      rw [hterm n, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp only [Ne.symm hnd, ↓reduceIte, mul_zero]
    · intro h; exact absurd hd h
  · have h0 : DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f d = 0 :=
      DFinsupp.notMem_support_iff.mp hd
    have h0' : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f d :
        MvPolynomial (Fin (k + 1)) K) = 0 := congrArg Subtype.val h0
    rw [h0', map_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnd : n ≠ d := fun h ↦ hd (h ▸ hn)
    rw [hterm n, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [Ne.symm hnd, ↓reduceIte, mul_zero]

private def lineHomIdeal {K : Type u} [Field K] {k : ℕ} (w : Fin (k + 1) → K) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) :=
  ⟨RingHom.ker (MvPolynomial.eval₂Hom (Polynomial.C : K →+* Polynomial K)
      (fun i ↦ Polynomial.C (w i) * Polynomial.X)), by
    intro i f hf
    change MvPolynomial.eval₂Hom _ _ _ = 0 at hf ⊢
    ext d
    rw [lineEvalPoly_coeff_eq]
    have hfi : MvPolynomial.eval w (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f i :
          MvPolynomial (Fin (k + 1)) K) = 0 := by
      rw [← lineEvalPoly_coeff_eq, hf, Polynomial.coeff_zero]
    have hmem := (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f i).2
    by_cases hdi : d = i
    · subst hdi
      rw [DirectSum.decompose_of_mem_same _ hmem, hfi, Polynomial.coeff_zero]
    · rw [DirectSum.decompose_of_mem_ne _ hmem (Ne.symm hdi), map_zero, Polynomial.coeff_zero]⟩

private lemma isPrime_lineHomIdeal {K : Type u} [Field K] {k : ℕ} (w : Fin (k + 1) → K) :
    (lineHomIdeal w).toIdeal.IsPrime :=
  RingHom.ker_isPrime _

private lemma mem_lineHomIdeal_of_isHomogeneous {K : Type u} [Field K] {k d : ℕ}
    (w : Fin (k + 1) → K) {f : MvPolynomial (Fin (k + 1)) K} (hf : f.IsHomogeneous d) :
    f ∈ (lineHomIdeal w).toIdeal ↔ MvPolynomial.eval w f = 0 := by
  change MvPolynomial.eval₂Hom _ _ f = 0 ↔ _
  have h2 := eval₂Hom_C_mul_X_of_isHomogeneous (RingHom.id K) w hf
  rw [RingHom.comp_id] at h2
  rw [h2, mul_eq_zero, Polynomial.C_eq_zero, pow_eq_zero_iff',
    or_iff_left (fun h ↦ Polynomial.X_ne_zero h.1)]
  rfl

private def comapHomIdealEquiv {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {𝒜 : ℕ → Submodule K A} {ℬ : ℕ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : A ≃ₐ[K] B)
    (he : ∀ d x, x ∈ 𝒜 d → e x ∈ ℬ d) (J : HomogeneousIdeal ℬ) : HomogeneousIdeal 𝒜 :=
  ⟨J.toIdeal.comap e.toRingHom, by
    classical
    intro d a ha
    change e (DirectSum.decompose 𝒜 a d : A) ∈ J.toIdeal
    have hcomp : e (DirectSum.decompose 𝒜 a d : A) = (DirectSum.decompose ℬ (e a) d : B) := by
      have hdec : DirectSum.decompose ℬ (e a) =
          ∑ j ∈ (DirectSum.decompose 𝒜 a).support,
            DirectSum.of (fun n ↦ ℬ n) j
              ⟨e (DirectSum.decompose 𝒜 a j : A), he j _ (DirectSum.decompose 𝒜 a j).2⟩ := by
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum, DirectSum.decompose_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact DirectSum.decompose_of_mem ℬ (he j _ (DirectSum.decompose 𝒜 a j).2)
      rw [hdec, DirectSum.sum_apply]
      by_cases hd : d ∈ (DirectSum.decompose 𝒜 a).support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro j _ hjd; rw [DirectSum.of_eq_of_ne (β := fun n ↦ ℬ n) _ _ _ (Ne.symm hjd)]
        · intro h; exact absurd hd h
      · have h0 : DirectSum.decompose 𝒜 a d = 0 := DFinsupp.notMem_support_iff.mp hd
        have h0' : (DirectSum.decompose 𝒜 a d : A) = 0 := congrArg Subtype.val h0
        rw [h0', map_zero, Eq.comm]
        change (∑ j ∈ _, _ : ℬ d).1 = 0
        rw [Submodule.coe_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ d := fun h ↦ hd (h ▸ hj)
        rw [DirectSum.of_eq_of_ne (β := fun n ↦ ℬ n) _ _ _ (Ne.symm hne)]
        rfl
    rw [hcomp]
    exact J.isHomogeneous d ha⟩

private lemma symPointOfVec_spec {K : Type u} [Field K] {k : ℕ} (w : Fin (k + 1) → K)
    (hw : w ≠ 0) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (k + 1) → K)
    let eSym := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (k + 1)))
    ∃ y : Proj 𝒜, ∀ g : SymmetricAlgebra K (Fin (k + 1) → K),
      g ∈ y.asHomogeneousIdeal ↔ eSym g ∈ (lineHomIdeal w).toIdeal := by
  intro 𝒜 eSym
  let J : HomogeneousIdeal 𝒜 :=
    comapHomIdealEquiv eSym (fun d x hx ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr
      ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K _
        (Pi.basisFun K (Fin (k + 1))) d x).mpr hx)) (lineHomIdeal w)
  have _ : (lineHomIdeal w).toIdeal.IsPrime := isPrime_lineHomIdeal w
  have hJ_prime : J.toIdeal.IsPrime := Ideal.IsPrime.comap eSym.toRingHom
  have hJ_irr : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ J := by
    intro hle
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), w i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    have hmem_irr : SymmetricAlgebra.ι K (Fin (k + 1) → K) (Pi.single i₀ 1) ∈
        HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (k + 1) → K)
        (Pi.single i₀ 1)
      exact congrArg Subtype.val
        (Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 h1 (by omega)) :
          DirectSum.decompose 𝒜 (SymmetricAlgebra.ι K (Fin (k + 1) → K) (Pi.single i₀ 1)) 0 = 0)
    have hmem_J : SymmetricAlgebra.ι K (Fin (k + 1) → K) (Pi.single i₀ 1) ∈ J.toIdeal :=
      hle hmem_irr
    have heq_X : eSym (SymmetricAlgebra.ι K (Fin (k + 1) → K) (Pi.single i₀ 1)) =
        MvPolynomial.X i₀ := by
      dsimp only [eSym]
      rw [SymmetricAlgebra.equivMvPolynomial_ι, ← Pi.basisFun_apply K (Fin (k + 1)) i₀,
        Module.Basis.constr_basis]
    change eSym _ ∈ (lineHomIdeal w).toIdeal at hmem_J
    rw [heq_X, mem_lineHomIdeal_of_isHomogeneous w (MvPolynomial.isHomogeneous_X K i₀),
      MvPolynomial.eval_X] at hmem_J
    exact hi₀ hmem_J
  exact ⟨⟨J, hJ_prime, hJ_irr⟩, fun _ ↦ Iff.rfl⟩

end RationalMapHelpers

section MainBound

/-- **Linear Section Degree Bound**: for a linearly independent family of `k + 1` global sections
of an ample line bundle `L` on an `n`-dimensional integral proper variety `X` over an algebraically
closed field `K`, if the homogeneous kernel `I ⊂ K[X_0, …, X_k]` has quotient Krull dimension
`r + 1` (`r ≤ k`), then `k - r + 1 ≤ Δ_{L, …, L}(𝒪_X)`. -/
theorem codim_succ_le_snapperDiff_of_linearIndependent
    (K : Type u) [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsIntegral X]
    {n : ℕ} (hdimX : topologicalKrullDim X = (n : WithBot ℕ∞))
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    {k r : ℕ} (s : Fin (k + 1) → Γ(L.obj, ⊤)) (hs : LinearIndependent K s)
    (hrk : r ≤ k)
    (hdimI : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸
        (globalSectionRingKer K L s).toIdeal) = ((r + 1 : ℕ) : WithBot ℕ∞)) :
    ((k - r + 1 : ℕ) : ℤ) ≤ snapperDiff K (List.replicate n L) (𝟙_ X.Modules) := by
  let I := globalSectionRingKer K L s
  have _ : I.toIdeal.IsPrime := isPrime_globalSectionRingKer K L s (hs.ne_zero 0)
  have hI1 := globalSectionRingKer_degree_one_eq_zero K L s hs
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (k + 1) → K)
  let b := Pi.basisFun K (Fin (k + 1))
  let eSym : SymmetricAlgebra K (Fin (k + 1) → K) ≃ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    SymmetricAlgebra.equivMvPolynomial b
  have heSym_inv_hom : ∀ d f, f ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d →
      eSym.symm f ∈ 𝒜 d := fun d f hf ↦
    (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K _ b d _).mp (by
      rw [AlgEquiv.apply_symm_apply]
      exact (MvPolynomial.mem_homogeneousSubmodule d f).mp hf)
  -- Step 1: Open domain `U = ⋃_i X_{s_i}` and morphism `φ : U ⟶ Proj (Sym_K K^{k+1})`.
  let V₀ : X.Opens := L.obj.nonvanishingLocus (s 0)
  have hgenV₀ : genericPoint X ∈ V₀ :=
    genericPoint_mem_nonvanishingLocus_of_ne_zero L (hs.ne_zero 0)
  have _ : Nonempty V₀ := ⟨⟨genericPoint X, hgenV₀⟩⟩
  let U : X.Opens := ⨆ i : Fin (k + 1), L.obj.nonvanishingLocus (s i)
  have hV₀U : V₀ ≤ U := le_iSup (fun i ↦ L.obj.nonvanishingLocus (s i)) 0
  have hgenU : genericPoint X ∈ U := hV₀U hgenV₀
  have _ : Nonempty U := ⟨⟨genericPoint X, hgenU⟩⟩
  have _ : Nonempty U.toScheme := ⟨⟨genericPoint X, hgenU⟩⟩
  have _ : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let L_U : InvertibleSheaf U.toScheme := (InvertibleSheaf.pullback U.ι).obj L
  let v₀ : (Fin (k + 1) → K) →ₗ[K] Γ(L.obj, ⊤) := b.constr K s
  let v : (Fin (k + 1) → K) →ₗ[K] Γ(L_U.obj, ⊤) :=
    (InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := K) U.ι L).comp v₀
  have hv₀_single (i : Fin (k + 1)) : v₀ (Pi.single i 1) = s i := by
    simpa only [b, Pi.basisFun_apply] using Module.Basis.constr_basis b K s i
  have hv_nonvan (c : Fin (k + 1) → K) :
      L_U.obj.nonvanishingLocus (v c) = U.ι ⁻¹ᵁ L.obj.nonvanishingLocus (v₀ c) :=
    InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection U.ι L (v₀ c)
  have hv : L_U.IsGeneratingLinearMap K v := by
    rw [InvertibleSheaf.isGeneratingLinearMap_iff_forall]
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
    refine ⟨Pi.single i 1, ?_⟩
    rw [hv_nonvan, hv₀_single]
    exact hi
  let φ : U.toScheme ⟶ Proj 𝒜 := L_U.toProjSym K v hv
  have _ : φ.IsOver (Spec (.of K)) := inferInstance
  -- Step 2: Identify the kernel of `y_gen = φ (genericPoint U)` with `I`.
  let η_U : U.toScheme := genericPoint U.toScheme
  have hη_U_eq : U.ι η_U = genericPoint X := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    rw [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion U.ι, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  let y_gen : Proj 𝒜 := φ η_U
  let U₀ : U.toScheme.Opens := L_U.obj.nonvanishingLocus (v (Pi.single 0 1))
  have hU₀_eq : U₀ = U.ι ⁻¹ᵁ V₀ := by
    dsimp only [U₀, V₀]; rw [hv_nonvan, hv₀_single]
  have hη_U₀ : η_U ∈ U₀ := by
    rw [hU₀_eq]; change U.ι η_U ∈ V₀; rwa [hη_U_eq]
  have _ : Nonempty U₀ := ⟨⟨η_U, hη_U₀⟩⟩
  have _ : IsIntegral U₀.toScheme := isIntegral_of_isOpenImmersion U₀.ι
  let η₀ : U₀.toScheme := genericPoint U₀.toScheme
  have hη₀_eq : U₀.ι η₀ = η_U := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    rw [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion U₀.ι, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  let e₀ : Γ(L.obj, V₀) := L.obj.presheaf.map V₀.leTop.op (s 0)
  have he₀ : L.obj.nonvanishingLocus e₀ = V₀ := by
    dsimp only [e₀]; rw [Scheme.Modules.nonvanishingLocus_map]; exact inf_idem V₀
  let Φ : Polynomial Γ(X, V₀) ≃ₐ[Γ(X, V₀)] L.gradedSectionRing V₀ :=
    L.polynomialGradedSectionRingAlgEquiv e₀ he₀
  let r_sec : Fin (k + 1) → Γ(X, V₀) := fun i ↦ InvertibleSheaf.sectionRatio L (s 0) (s i) le_rfl
  let σ : MvPolynomial (Fin (k + 1)) K →+* Γ(X, V₀) :=
    MvPolynomial.eval₂Hom (((X.baseRingToStructurePresheaf K).app (op V₀)).hom) r_sec
  have hρ_eval (d : ℕ) (f : MvPolynomial (Fin (k + 1)) K) (hf : f.IsHomogeneous d) :
      L.gradedSymmetricAlgebra.obj.restrictGradedSections V₀.leTop
          (globalSectionRingEvalGradedHom K L s f) =
        Φ (Polynomial.C (σ f) * Polynomial.X ^ d) := by
    let ψ_poly : MvPolynomial (Fin (k + 1)) K →+* Polynomial Γ(X, V₀) :=
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp ((X.baseRingToStructurePresheaf K).app (op V₀)).hom)
        (fun i ↦ Polynomial.C (r_sec i) * Polynomial.X)
    have hcomp_eq : (L.gradedSymmetricAlgebra.obj.restrictGradedSections V₀.leTop).comp
          (globalSectionRingEvalGradedHom K L s).toRingHom =
        Φ.toRingHom.comp ψ_poly := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
      · simp only [RingHom.comp_apply, ψ_poly, MvPolynomial.eval₂Hom_C]
        change L.gradedSymmetricAlgebra.obj.restrictGradedSections V₀.leTop
            (globalSectionRingEvalGradedHom K L s (MvPolynomial.C c)) =
          Φ (Polynomial.C (((X.baseRingToStructurePresheaf K).app (op V₀)).hom c))
        rw [globalSectionRingEvalGradedHom_C,
          CategoryTheory.CommMon.restrictGradedSections_algebraMap,
          InvertibleSheaf.polynomialGradedSectionRingAlgEquiv_apply, Polynomial.aeval_C,
          Scheme.baseRingToStructurePresheaf_app]
        rfl
      · simp only [RingHom.comp_apply, ψ_poly, MvPolynomial.eval₂Hom_X']
        change L.gradedSymmetricAlgebra.obj.restrictGradedSections V₀.leTop
            (globalSectionRingEvalGradedHom K L s (MvPolynomial.X i)) =
          Φ (Polynomial.C (r_sec i) * Polynomial.X)
        rw [globalSectionRingEvalGradedHom_X, InvertibleSheaf.toGlobalDegreeOneSection_apply,
          L.restrictGradedSections_toDegreeOneSection V₀.leTop (s i),
          ← InvertibleSheaf.sectionRatio_smul L (s 0) (s i) le_rfl, LinearMap.map_smul,
          InvertibleSheaf.polynomialGradedSectionRingAlgEquiv_apply, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, Algebra.smul_def]
    have h1 := congrArg (fun h : MvPolynomial (Fin (k + 1)) K →+* L.gradedSectionRing V₀ ↦ h f)
      hcomp_eq
    change L.gradedSymmetricAlgebra.obj.restrictGradedSections V₀.leTop
        (globalSectionRingEvalGradedHom K L s f) = Φ (ψ_poly f) at h1
    rw [h1, eval₂Hom_C_mul_X_of_isHomogeneous _ _ hf]
  have happLE_iso : IsIso (U.ι.appLE V₀ U₀ hU₀_eq.le) := by
    have _ : IsIso (U.ι.app V₀) := U.ι.isIso_app V₀ (by rwa [Scheme.Opens.opensRange_ι])
    have heq : U.ι.appLE V₀ U₀ hU₀_eq.le =
        U.ι.app V₀ ≫ U.toScheme.presheaf.map (eqToHom hU₀_eq).op := by
      rw [Scheme.Hom.appLE]; rfl
    rw [heq]; infer_instance
  have hratio_pull (i : Fin (k + 1)) :
      (U.ι.appLE V₀ U₀ hU₀_eq.le).hom (r_sec i) =
        InvertibleSheaf.sectionRatio L_U (v (Pi.single 0 1)) (v (Pi.single i 1)) le_rfl := by
    refine InvertibleSheaf.eq_sectionRatio_of_smul_eq L_U _ _ le_rfl ?_
    have hnat (u : Γ(L.obj, ⊤)) :
        ((Scheme.Modules.pullback U.ι).obj L.obj).presheaf.map U₀.leTop.op
            (U.ι.pullbackSectionsLE L.obj ⊤ ⊤ U.ι.preimage_top.ge u) =
          U.ι.pullbackSectionsLE L.obj V₀ U₀ hU₀_eq.le (L.obj.presheaf.map V₀.leTop.op u) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have h2 := U.ι.pullbackSectionsLE_map L.obj ⊤ U₀ (le_trans le_top U.ι.preimage_top.ge)
        V₀.leTop hU₀_eq.le u
      rw [h2, Scheme.Hom.pullbackSectionsLE_apply]
      congr 2
    change (U.ι.appLE V₀ U₀ hU₀_eq.le).hom (r_sec i) •
        ((Scheme.Modules.pullback U.ι).obj L.obj).presheaf.map U₀.leTop.op
          (U.ι.pullbackSectionsLE L.obj ⊤ ⊤ U.ι.preimage_top.ge (v₀ (Pi.single 0 1))) =
      ((Scheme.Modules.pullback U.ι).obj L.obj).presheaf.map U₀.leTop.op
        (U.ι.pullbackSectionsLE L.obj ⊤ ⊤ U.ι.preimage_top.ge (v₀ (Pi.single i 1)))
    rw [hv₀_single 0, hv₀_single i, hnat (s 0), hnat (s i),
      ← map_smulₛₗ (U.ι.pullbackSectionsLE L.obj V₀ U₀ hU₀_eq.le),
      InvertibleSheaf.sectionRatio_smul L (s 0) (s i) le_rfl]
  have hchart_comp (f : MvPolynomial (Fin (k + 1)) K) :
      InvertibleSheaf.chartSymRingHom K L_U v (Pi.single 0 1) (eSym.symm f) =
        (U.ι.appLE V₀ U₀ hU₀_eq.le).hom (σ f) := by
    have hring : (InvertibleSheaf.chartSymRingHom K L_U v (Pi.single 0 1)).comp
          eSym.symm.toRingHom =
        (U.ι.appLE V₀ U₀ hU₀_eq.le).hom.comp σ := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
      · simp only [RingHom.comp_apply, σ, MvPolynomial.eval₂Hom_C]
        change InvertibleSheaf.chartSymRingHom K L_U v (Pi.single 0 1)
            (eSym.symm (MvPolynomial.C c)) = _
        rw [← MvPolynomial.algebraMap_eq, eSym.symm.commutes c,
          InvertibleSheaf.chartSymRingHom_algebraMap]
        have hnat := Scheme.Modules.app_baseRingToStructurePresheaf K U.ι V₀ c
        have hres := ConcreteCategory.congr_hom
          ((U.toScheme.baseRingToStructurePresheaf K).naturality (homOfLE hU₀_eq.le).op) c
        simp only [Functor.const_obj_map, CommRingCat.comp_apply] at hres
        change ((U.toScheme.baseRingToStructurePresheaf K).app (op U₀)).hom c =
          (U.ι.app V₀ ≫ U.toScheme.presheaf.map (homOfLE hU₀_eq.le).op).hom
            (((X.baseRingToStructurePresheaf K).app (op V₀)).hom c)
        rw [CommRingCat.hom_comp, RingHom.comp_apply, hnat]
        exact hres
      · simp only [RingHom.comp_apply, σ, MvPolynomial.eval₂Hom_X']
        change InvertibleSheaf.chartSymRingHom K L_U v (Pi.single 0 1)
            (eSym.symm (MvPolynomial.X i)) = _
        have hX : eSym.symm (MvPolynomial.X i) =
            SymmetricAlgebra.ι K (Fin (k + 1) → K) (Pi.single i 1) := by
          apply eSym.injective
          rw [AlgEquiv.apply_symm_apply]
          dsimp only [eSym]
          rw [SymmetricAlgebra.equivMvPolynomial_ι, ← Pi.basisFun_apply K (Fin (k + 1)) i,
            Module.Basis.constr_basis]
        rw [hX, InvertibleSheaf.chartSymRingHom_ι, hratio_pull i]
    exact congrArg (fun h : MvPolynomial (Fin (k + 1)) K →+* Γ(U.toScheme, U₀) ↦ h f) hring
  have hI_eq_ygen : ∀ f : MvPolynomial (Fin (k + 1)) K,
      f ∈ I.toIdeal ↔ eSym.symm f ∈ y_gen.asHomogeneousIdeal := by
    let I_ygen : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) :=
      comapHomIdealEquiv eSym.symm heSym_inv_hom y_gen.asHomogeneousIdeal
    have _ : y_gen.asHomogeneousIdeal.toIdeal.IsPrime := y_gen.isPrime
    have _ : I_ygen.toIdeal.IsPrime := Ideal.IsPrime.comap eSym.symm.toRingHom
    have hhom_iff (d : ℕ) (f : MvPolynomial (Fin (k + 1)) K) (hf : f.IsHomogeneous d) :
        f ∈ I.toIdeal ↔ f ∈ I_ygen.toIdeal := by
      cases d with
      | zero =>
        rw [eq_C_of_isHomogeneous_zero K hf]
        by_cases hc : f.coeff 0 = 0
        · simp [hc]
        · have hu : IsUnit (MvPolynomial.C (f.coeff 0) : MvPolynomial (Fin (k + 1)) K) :=
            (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
          exact ⟨fun h ↦ ((inferInstance : I.toIdeal.IsPrime).ne_top
              (I.toIdeal.eq_top_of_isUnit_mem h hu)).elim,
            fun h ↦ ((inferInstance : I_ygen.toIdeal.IsPrime).ne_top
              (I_ygen.toIdeal.eq_top_of_isUnit_mem h hu)).elim⟩
      | succ d' =>
        have hg_mem : eSym.symm f ∈ 𝒜 (d' + 1) :=
          heSym_inv_hom (d' + 1) f ((MvPolynomial.mem_homogeneousSubmodule (d' + 1) f).mpr hf)
        have hm0 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (k + 1) → K)
          (Pi.single 0 1)
        have hy_not_iff : eSym.symm f ∉ y_gen.asHomogeneousIdeal ↔
            InvertibleSheaf.chartSymRingHom K L_U v (Pi.single 0 1) (eSym.symm f) ≠ 0 := by
          have hy_eq : y_gen = InvertibleSheaf.chartMorphism K L_U v (Pi.single 0 1) η₀ := by
            have h1 := congrArg (fun g : U₀.toScheme ⟶ Proj 𝒜 ↦ g η₀)
              (L_U.ι_toProjSym v hv (Pi.single 0 1))
            change φ (U₀.ι η₀) = InvertibleSheaf.chartMorphism K L_U v (Pi.single 0 1) η₀ at h1
            rw [hη₀_eq] at h1
            exact h1
          have hmem_open : eSym.symm f ∉ y_gen.asHomogeneousIdeal ↔
              η₀ ∈ InvertibleSheaf.chartMorphism K L_U v (Pi.single 0 1) ⁻¹ᵁ
                Proj.basicOpen 𝒜 (eSym.symm f) := by
            change _ ↔ InvertibleSheaf.chartMorphism K L_U v (Pi.single 0 1) η₀ ∈
              Proj.basicOpen 𝒜 (eSym.symm f)
            rw [← hy_eq]; exact Iff.rfl
          rw [hmem_open, InvertibleSheaf.chartMorphism_def, Scheme.Hom.comp_preimage,
            Scheme.Hom.comp_preimage,
            Proj.awayι_preimage_basicOpen 𝒜 hm0 Nat.one_pos hg_mem (Nat.succ_pos d'),
            SpecMap_preimage_basicOpen]
          have helem : Away.isLocalizationElem hm0 hg_mem =
              Away.mk 𝒜 hm0 (d' + 1) (eSym.symm f) (by simpa using hg_mem) :=
            HomogeneousLocalization.val_injective _ (by
              rw [Away.val_mk, Away.val_mk]; simp only [pow_one])
          change η₀ ∈ U₀.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen
              (InvertibleSheaf.chartAwayHom K L_U v (Pi.single 0 1)
                (Away.isLocalizationElem hm0 hg_mem)) ↔ _
          rw [helem, InvertibleSheaf.chartAwayHom_mk]
          let a_sec : Γ(U.toScheme, U₀) :=
            InvertibleSheaf.chartSymRingHom K L_U v (Pi.single 0 1) (eSym.symm f)
          have hpre_eq : U₀.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen a_sec =
              U₀.toScheme.basicOpen (U₀.topIso.inv a_sec) := by
            have hto : U₀.toSpecΓ = U₀.toScheme.toSpecΓ ≫ Spec.map U₀.topIso.inv := rfl
            rw [hto]
            exact (Scheme.Hom.comp_preimage U₀.toScheme.toSpecΓ (Spec.map U₀.topIso.inv)
              (PrimeSpectrum.basicOpen a_sec)).trans
              (by rw [SpecMap_preimage_basicOpen, Scheme.toSpecΓ_preimage_basicOpen])
          rw [hpre_eq]
          constructor
          · intro hmem h0
            change a_sec = 0 at h0
            rw [h0, map_zero, Scheme.basicOpen_zero] at hmem
            exact hmem
          · intro hne
            have hne' : U₀.topIso.inv a_sec ≠ 0 := fun h0 ↦ hne
              ((ConcreteCategory.bijective_of_isIso U₀.topIso.inv).1 (h0.trans (map_zero _).symm))
            exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem_basicOpen hne'
        have hf_not_iff : f ∉ I.toIdeal ↔ σ f ≠ 0 := by
          rw [mem_globalSectionRingKer_iff]
          constructor
          · intro hne hσ0
            apply hne
            apply restrictGradedSections_injective_of_nonempty L (U := V₀)
            rw [hρ_eval (d' + 1) f hf, hσ0, map_zero, zero_mul, map_zero, map_zero]
          · intro hσne hf0
            have h1 := hρ_eval (d' + 1) f hf
            rw [hf0, map_zero] at h1
            have h2 : Polynomial.C (σ f) * Polynomial.X ^ (d' + 1) = 0 :=
              Φ.injective (h1.symm.trans (map_zero Φ).symm)
            rw [mul_eq_zero, Polynomial.C_eq_zero, pow_eq_zero_iff',
              or_iff_left (fun h ↦ Polynomial.X_ne_zero h.1)] at h2
            exact hσne h2
        have hchart_ne_iff :
            InvertibleSheaf.chartSymRingHom K L_U v (Pi.single 0 1) (eSym.symm f) ≠ 0 ↔
              σ f ≠ 0 := by
          rw [hchart_comp f]
          exact ⟨fun hne h0 ↦ hne (by rw [h0, map_zero]),
            fun hne h0 ↦ hne ((ConcreteCategory.bijective_of_isIso
              (U.ι.appLE V₀ U₀ hU₀_eq.le)).1 (h0.trans (map_zero _).symm))⟩
        rw [← not_iff_not]
        exact hf_not_iff.trans (hchart_ne_iff.symm.trans hy_not_iff.symm)
    intro f
    have hiff_all : f ∈ I.toIdeal ↔ f ∈ I_ygen.toIdeal := by
      classical
      constructor
      · intro hf
        rw [← DirectSum.sum_support_decompose
          (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f]
        refine Ideal.sum_mem _ fun d _ ↦ (hhom_iff d _ ?_).mp (I.isHomogeneous d hf)
        exact (MvPolynomial.mem_homogeneousSubmodule d _).mp
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f d).2
      · intro hf
        rw [← DirectSum.sum_support_decompose
          (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f]
        refine Ideal.sum_mem _ fun d _ ↦ (hhom_iff d _ ?_).mpr (I_ygen.isHomogeneous d hf)
        exact (MvPolynomial.mem_homogeneousSubmodule d _).mp
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) f d).2
    exact hiff_all
  -- Step 3: Chevalley's theorem yields a homogeneous `H ∉ I` whose basic open on `closure {y_gen}`
  -- lies inside `Set.range φ.base`.
  have _ : IsNoetherian (Spec (.of K)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have _ : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isEmbedding.noetherianSpace
  have _ : CompactSpace U.toScheme := inferInstance
  have _ : IsProper (Proj 𝒜 ↘ Spec (.of K)) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]; infer_instance
  have _ : LocallyOfFiniteType (Proj 𝒜 ↘ Spec (.of K)) := inferInstance
  have _ : IsLocallyNoetherian (Proj 𝒜) :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj 𝒜 ↘ Spec (.of K))
  have _ : LocallyOfFiniteType (φ ≫ (Proj 𝒜 ↘ Spec (.of K))) := by
    rw [(inferInstance : φ.IsOver (Spec (.of K))).comp_over]
    change LocallyOfFiniteType (U.ι ≫ (X ↘ Spec (.of K)))
    infer_instance
  have _ : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ (Proj 𝒜 ↘ Spec (.of K))
  have hrange_cons : IsConstructible (Set.range φ.base) := by
    simpa only [Set.image_univ] using φ.isConstructible_image IsConstructible.univ
  obtain ⟨W, hWo, hy_W, hW_sub⟩ :=
    exists_open_inter_closure_subset_of_isConstructible hrange_cons ⟨η_U, rfl⟩
  obtain ⟨_, ⟨f_sym, rfl⟩, hy_fsym, hfsym_sub⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).exists_subset_of_mem_open hy_W hWo
  have hy_union : y_gen ∈ ⨆ d : ℕ, ProjectiveSpectrum.basicOpen 𝒜 (GradedRing.proj 𝒜 d f_sym) := by
    rwa [← ProjectiveSpectrum.basicOpen_eq_union_of_projection 𝒜 f_sym]
  obtain ⟨dH, hy_dH⟩ := Opens.mem_iSup.mp hy_union
  let h_sym : SymmetricAlgebra K (Fin (k + 1) → K) := GradedRing.proj 𝒜 dH f_sym
  let H : MvPolynomial (Fin (k + 1)) K := eSym h_sym
  have hh_mem : h_sym ∈ 𝒜 dH := (DirectSum.decompose 𝒜 f_sym dH).2
  have hH_hom : H.IsHomogeneous dH :=
    (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K _ b dH h_sym).mpr hh_mem
  have hHI : H ∉ I.toIdeal := by
    rw [hI_eq_ygen H]
    change eSym.symm (eSym h_sym) ∉ y_gen.asHomogeneousIdeal
    rw [AlgEquiv.symm_apply_apply]
    exact hy_dH
  have hbasic_sub_W : (Proj.basicOpen 𝒜 h_sym : Set (Proj 𝒜)) ⊆ W := by
    refine Set.Subset.trans ?_ hfsym_sub
    have hle : ProjectiveSpectrum.basicOpen 𝒜 h_sym ≤ ProjectiveSpectrum.basicOpen 𝒜 f_sym := by
      rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection 𝒜 f_sym]
      exact le_iSup (fun d ↦ ProjectiveSpectrum.basicOpen 𝒜 (GradedRing.proj 𝒜 d f_sym)) dH
    exact hle
  -- Step 4: Apply the algebraic linear section theorem to `(I, H)`.
  obtain ⟨ℓ, w, hℓ_hom, hw_ne, hw_I, hw_H, hw_ℓ, hw_nprop, hcond⟩ :=
    exists_linear_section_avoiding_homogeneous (k - r) rfl hrk I hI1 hdimI hH_hom hHI
  -- Step 5: Construct points `y a ∈ Set.range φ.base` and lift them to `p a ∈ U ⊆ X`.
  have hy_exists : ∀ a : Fin (k - r + 1), ∃ y : Proj 𝒜,
      (∀ g, g ∈ y.asHomogeneousIdeal ↔ eSym g ∈ (lineHomIdeal (w a)).toIdeal) ∧
      y ∈ Set.range φ.base := by
    intro a
    obtain ⟨y, hy_spec⟩ := symPointOfVec_spec (w a) (hw_ne a)
    refine ⟨y, hy_spec, hW_sub ⟨hbasic_sub_W ?_, ?_⟩⟩
    · change h_sym ∉ y.asHomogeneousIdeal
      rw [hy_spec, mem_lineHomIdeal_of_isHomogeneous (w a) hH_hom]
      exact hw_H a
    · classical
      refine (ProjectiveSpectrum.le_iff_mem_closure 𝒜 y_gen y).mp fun g hg ↦ ?_
      rw [hy_spec]
      have hfI : eSym g ∈ I.toIdeal := by
        rw [hI_eq_ygen (eSym g), AlgEquiv.symm_apply_apply]; exact hg
      rw [← DirectSum.sum_support_decompose
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) (eSym g)]
      refine Ideal.sum_mem _ fun d _ ↦ ?_
      have hd_hom := (MvPolynomial.mem_homogeneousSubmodule d _).mp
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) (eSym g) d).2
      rw [mem_lineHomIdeal_of_isHomogeneous (w a) hd_hom]
      exact hw_I a _ (I.isHomogeneous d hfI)
  choose y hy_spec hy_range using hy_exists
  choose x_U hx_U using hy_range
  let p : Fin (k - r + 1) → X := fun a ↦ U.ι (x_U a)
  let c_lin : Fin r → (Fin (k + 1) → K) := fun j i ↦ (ℓ j).coeff (Finsupp.single i 1)
  let t : Fin r → Γ(L.obj, ⊤) := fun j ↦ v₀ (c_lin j)
  have heSym_ℓ (j : Fin r) :
      eSym.symm (ℓ j) = SymmetricAlgebra.ι K (Fin (k + 1) → K) (c_lin j) := by
    apply eSym.injective
    rw [AlgEquiv.apply_symm_apply]
    dsimp only [eSym]
    rw [SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_apply_fintype,
      eq_sum_C_mul_X_of_hom_one K (hℓ_hom j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b, c_lin, MvPolynomial.smul_eq_C_mul]
  have hpre_ℓ (j : Fin r) :
      φ ⁻¹ᵁ Proj.basicOpen 𝒜 (eSym.symm (ℓ j)) = U.ι ⁻¹ᵁ L.obj.nonvanishingLocus (t j) := by
    rw [heSym_ℓ j]
    exact (L_U.toProjSym_preimage_basicOpen_ι v hv (c_lin j)).trans (hv_nonvan (c_lin j))
  have hp_van : ∀ a j, p a ∉ L.obj.nonvanishingLocus (t j) := by
    intro a j hmem
    have hmemU : x_U a ∈ φ ⁻¹ᵁ Proj.basicOpen 𝒜 (eSym.symm (ℓ j)) := by
      rw [hpre_ℓ j]; exact hmem
    change φ (x_U a) ∈ Proj.basicOpen 𝒜 (eSym.symm (ℓ j)) at hmemU
    rw [hx_U a] at hmemU
    have hnot : eSym.symm (ℓ j) ∉ (y a).asHomogeneousIdeal := hmemU
    apply hnot
    rw [hy_spec a, AlgEquiv.apply_symm_apply, mem_lineHomIdeal_of_isHomogeneous (w a) (hℓ_hom j)]
    exact hw_ℓ a j
  -- Step 6: Cutting induction on `t_0, …, t_{r-1}`.
  obtain ⟨S, hS_sum, hS_van, hS_cov⟩ := exists_cut_finset K hdimX L hL t p hp_van r le_rfl
  choose η hηS hηp using hS_cov
  -- Step 7: Show `a ↦ η a` is injective by verifying `φ (η' a) = y a`.
  have hη_in_U (a : Fin (k - r + 1)) : η a ∈ U := (hηp a).mem_open U.isOpen (x_U a).2
  let η' : Fin (k - r + 1) → U.toScheme := fun a ↦ ⟨η a, hη_in_U a⟩
  have hφ_η' (a : Fin (k - r + 1)) : φ (η' a) = y a := by
    let z := φ (η' a)
    have hsp1 : y_gen ⤳ z := (genericPoint_specializes (η' a)).map φ.continuous
    have hη'_sp : η' a ⤳ x_U a := U.ι.isOpenEmbedding.isInducing.specializes_iff.mp (hηp a)
    have hsp2 : z ⤳ y a := hx_U a ▸ hη'_sp.map φ.continuous
    let P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) :=
      comapHomIdealEquiv eSym.symm heSym_inv_hom z.asHomogeneousIdeal
    have _ : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime
    have _ : P.toIdeal.IsPrime := Ideal.IsPrime.comap eSym.symm.toRingHom
    have _ : (lineHomIdeal (w a)).toIdeal.IsPrime := isPrime_lineHomIdeal (w a)
    have hIP : I.toIdeal ≤ P.toIdeal := fun f hf ↦
      (ProjectiveSpectrum.le_iff_mem_closure 𝒜 y_gen z).mpr
        (specializes_iff_mem_closure.mp hsp1) ((hI_eq_ygen f).mp hf)
    have hPQ : P.toIdeal ≤ (lineHomIdeal (w a)).toIdeal := fun f hf ↦ by
      have hf1 : eSym.symm f ∈ (y a).asHomogeneousIdeal :=
        (ProjectiveSpectrum.le_iff_mem_closure 𝒜 z (y a)).mpr
          (specializes_iff_mem_closure.mp hsp2) hf
      have hf2 := (hy_spec a (eSym.symm f)).mp hf1
      rwa [AlgEquiv.apply_symm_apply] at hf2
    have hℓP : ∀ j : Fin r, ℓ j ∈ P.toIdeal := by
      intro j
      by_contra hnot
      have hmem : η' a ∈ φ ⁻¹ᵁ Proj.basicOpen 𝒜 (eSym.symm (ℓ j)) := hnot
      rw [hpre_ℓ j] at hmem
      exact hS_van (η a) (hηS a) j j.2 hmem
    have hQ_nv : ∃ i : Fin (k + 1), MvPolynomial.X i ∉ (lineHomIdeal (w a)).toIdeal := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), w a i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne a (funext hall)
      refine ⟨i₀, ?_⟩
      rw [mem_lineHomIdeal_of_isHomogeneous (w a) (MvPolynomial.isHomogeneous_X K i₀),
        MvPolynomial.eval_X]
      exact hi₀
    have hP_nv : ∃ i : Fin (k + 1), MvPolynomial.X i ∉ P.toIdeal :=
      hQ_nv.imp fun i hi hmem ↦ hi (hPQ hmem)
    have hdimP := (hcond P hIP hℓP hP_nv).2
    have hdimQ := (hcond (lineHomIdeal (w a)) (hIP.trans hPQ) (fun j ↦ hPQ (hℓP j)) hQ_nv).2
    have hP_eq_Q : P.toIdeal = (lineHomIdeal (w a)).toIdeal :=
      eq_of_le_prime_of_ringKrullDim_quotient_eq_one hPQ hdimP hdimQ
    change (z : ProjectiveSpectrum 𝒜) = (y a : ProjectiveSpectrum 𝒜)
    apply ProjectiveSpectrum.ext
    ext g
    have h1 : g ∈ z.asHomogeneousIdeal.toIdeal ↔ eSym g ∈ P.toIdeal := by
      change g ∈ z.asHomogeneousIdeal.toIdeal ↔ eSym.symm (eSym g) ∈ z.asHomogeneousIdeal.toIdeal
      rw [AlgEquiv.symm_apply_apply]
    rw [h1, hP_eq_Q]
    exact (hy_spec a g).symm
  have hη_inj : Function.Injective η := by
    intro a b hab
    by_contra hne
    have hη'_eq : η' a = η' b := Subtype.ext hab
    have hy_eq : y a = y b := (hφ_η' a).symm.trans ((congrArg φ hη'_eq).trans (hφ_η' b))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), w b i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne b (funext hall)
    apply hw_nprop a b hne (w a i₀ * (w b i₀)⁻¹)
    ext i
    let lin : MvPolynomial (Fin (k + 1)) K :=
      MvPolynomial.C (w b i₀) * MvPolynomial.X i - MvPolynomial.C (w b i) * MvPolynomial.X i₀
    have h1_hom : (MvPolynomial.C (w b i₀) * MvPolynomial.X i).IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K i)
    have h2_hom : (MvPolynomial.C (w b i) * MvPolynomial.X i₀).IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K i₀)
    have hlin_hom : lin.IsHomogeneous 1 := h1_hom.sub h2_hom
    have hlin_b : lin ∈ (lineHomIdeal (w b)).toIdeal := by
      rw [mem_lineHomIdeal_of_isHomogeneous (w b) hlin_hom]; simp [lin, mul_comm]
    have hlin_a : lin ∈ (lineHomIdeal (w a)).toIdeal := by
      have h1 : eSym.symm lin ∈ (y b).asHomogeneousIdeal := by
        rw [hy_spec b, AlgEquiv.apply_symm_apply]; exact hlin_b
      rw [← hy_eq, hy_spec a, AlgEquiv.apply_symm_apply] at h1
      exact h1
    rw [mem_lineHomIdeal_of_isHomogeneous (w a) hlin_hom] at hlin_a
    simp only [lin, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_eq_zero] at hlin_a
    simp only [Pi.smul_apply, smul_eq_mul]
    calc w a i = (w b i₀)⁻¹ * (w b i₀ * w a i) := by rw [inv_mul_cancel_left₀ hi₀]
      _ = (w b i₀)⁻¹ * (w b i * w a i₀) := by rw [hlin_a]
      _ = w a i₀ * (w b i₀)⁻¹ * w b i := by ring
  -- Step 8: Sum `1 ≤ pointDeg K L (η a)` over `a : Fin (k - r + 1)`.
  classical
  have hsub : Finset.univ.image η ⊆ S := by
    intro ξ hξ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hξ
    exact hηS a
  calc ((k - r + 1 : ℕ) : ℤ)
      = ∑ _a : Fin (k - r + 1), (1 : ℤ) := by simp
    _ ≤ ∑ a : Fin (k - r + 1), pointDeg K L (η a) :=
        Finset.sum_le_sum fun a _ ↦ by have := pointDeg_pos K L hL (η a); omega
    _ = ∑ ξ ∈ Finset.univ.image η, pointDeg K L ξ :=
        (Finset.sum_image (fun a _ b _ hab ↦ hη_inj hab)).symm
    _ ≤ ∑ ξ ∈ S, pointDeg K L ξ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ξ _ _ ↦ le_of_lt (pointDeg_pos K L hL ξ)
    _ ≤ snapperDiff K (List.replicate n L) (𝟙_ X.Modules) := hS_sum

end MainBound

end AlgebraicGeometry

end
