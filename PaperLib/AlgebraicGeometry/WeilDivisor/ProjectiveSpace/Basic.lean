module

public import PaperLib.AlgebraicGeometry.Threefold.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
import PaperLib.AlgebraicGeometry.WeilDivisor.PolynomialHomotopy
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Weil Divisor Class Group and Picard Group of Projective Space

Over any field $K$ and integer $n \ge 1$, gluing along the standard affine chart $D_+(Z_0) \cong
\mathbb{A}^n_K$ of projective $n$-space $\mathbb{P}^n_K$ identifies $H_0 = V_+(Z_0)$ as the unique
codimension-one point outside $D_+(Z_0)$ and establishes the canonical degree isomorphisms
$\mathbb{Z} \simeq_+ \mathrm{Cl}(\mathbb{P}^n_K)$, $\mathrm{Cl}(\mathbb{P}^n_K) \simeq_+
\mathbb{Z}$, and $\mathrm{Pic}(\mathbb{P}^n_K) \simeq_+ \mathbb{Z}$. This module also provides the
standard affine chart dehomogenization helpers and the hypersurface point / open complement
constructions $H_F = V_+(F)$ and $D_+(F) = \mathbb{P}^n_K \setminus V_+(F)$.

## Main declarations

- `AlgebraicGeometry.instNonemptyProjectiveSpaceBasicOpen`,
  `AlgebraicGeometry.projectiveSpaceChartAwayEquiv`,
  `AlgebraicGeometry.projectiveSpaceChartFromSpec`,
  `AlgebraicGeometry.exists_projectiveSpaceChartFromSpec_eq`,
  `AlgebraicGeometry.mem_asHomogeneousIdeal_projectiveSpaceChartFromSpec`
- `AlgebraicGeometry.projectiveSpaceHypersurfacePoint`,
  `AlgebraicGeometry.projectiveSpaceChartFromSpec_span_dehomogenize`,
  `AlgebraicGeometry.asHomogeneousIdeal_projectiveSpaceHypersurfacePoint`,
  `AlgebraicGeometry.projectiveSpaceHypersurfaceCompl`,
  `AlgebraicGeometry.nonempty_projectiveSpaceHypersurfaceCompl`,
  `AlgebraicGeometry.codimensionOnePoint_notMem_hypersurfaceCompl_eq_singleton`
- `AlgebraicGeometry.projectiveSpaceHyperplane`,
  `AlgebraicGeometry.codimensionOnePoint_notMem_basicOpen_zero_eq_singleton`,
  `AlgebraicGeometry.projectiveSpaceHyperplaneClass`,
  `AlgebraicGeometry.zsmul_projectiveSpaceHyperplaneClass_eq_zero_iff`,
  `AlgebraicGeometry.zsmul_projectiveSpaceHyperplaneClass_surjective`,
  `AlgebraicGeometry.projectiveSpaceIntToWeilClassGroupHom`,
  `AlgebraicGeometry.projectiveSpaceIntEquivWeilClassGroup`,
  `AlgebraicGeometry.projectiveSpaceWeilDegreeEquiv`,
  `AlgebraicGeometry.instUniqueFactorizationMonoidStalkProjectiveSpace`,
  `AlgebraicGeometry.projectiveSpacePicardEquivInt`,
  `AlgebraicGeometry.instNontrivialWeilClassGroupProjectiveSpace`,
  `AlgebraicGeometry.instNontrivialPicardProjectiveSpace`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization IsLocalRing MvPolynomial Order
  Polynomial TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

noncomputable section

section ProjectiveChartHelpers

private lemma exists_coord_not_dvd {K : Type u} [Field K] {n : ℕ} [NeZero n]
    {F : MvPolynomial (Fin (n + 1)) K} (hirr : Irreducible F) :
    ∃ i : Fin (n + 1), ¬ MvPolynomial.X i ∣ F := by
  by_contra! h
  let i0 : Fin (n + 1) := 0
  let i1 : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  have h0 := (MvPolynomial.prime_X (R := K) (i := i0)).irreducible.associated_of_dvd hirr (h i0)
  have h1 := (MvPolynomial.prime_X (R := K) (i := i1)).irreducible.associated_of_dvd hirr (h i1)
  obtain ⟨u, hu⟩ := h0.trans h1.symm
  have hev := congrArg (MvPolynomial.eval fun k : Fin (n + 1) ↦ if k = i1 then (0 : K) else 1) hu
  have hu0 : MvPolynomial.eval (fun k ↦ if k = i1 then (0 : K) else 1)
      (u : MvPolynomial (Fin (n + 1)) K) ≠ 0 :=
    (IsUnit.map (MvPolynomial.eval _).toMonoidHom u.isUnit).ne_zero
  exact hu0 (by simpa [i0, i1] using hev)

/-- Over any nontrivial commutative ring $R$, every standard affine chart $D_+(Z_i)$ of
$\mathbb{P}^n_R$ is nonempty. -/
instance instNonemptyProjectiveSpaceBasicOpen (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ)
    (i : Fin (n + 1)) : Nonempty (projectiveSpaceBasicOpen R n i) :=
  .map (projectiveSpaceChartIsoSpec R n i).inv.base inferInstance

/-- Dehomogenization $R$-algebra isomorphism between the degree-zero homogeneous localization at
$Z_i$ and the polynomial ring $R[Y_0, \dots, Y_{n-1}]$ over a commutative ring $R$. -/
def projectiveSpaceChartAwayEquiv (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    Away (botHomIdeal R n).quotientGrading
      (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) ≃ₐ[R]
      MvPolynomial (Fin n) R :=
  ((botHomIdeal R n).awayEquivDehomogenize i).trans
    ((_root_.Ideal.quotientEquivAlgOfEq R
      (show (botHomIdeal R n).toIdeal.map (TauCeti.dehomogenize i) = ⊥ from
        _root_.Ideal.map_bot)).trans
      (AlgEquiv.quotientBot R (MvPolynomial (Fin n) R)))

/-- Definitional unfolding of `projectiveSpaceChartAwayEquiv`. -/
theorem projectiveSpaceChartAwayEquiv_def (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    projectiveSpaceChartAwayEquiv R n i =
      ((botHomIdeal R n).awayEquivDehomogenize i).trans
        ((_root_.Ideal.quotientEquivAlgOfEq R
          (show (botHomIdeal R n).toIdeal.map (TauCeti.dehomogenize i) = ⊥ from
            _root_.Ideal.map_bot)).trans
          (AlgEquiv.quotientBot R (MvPolynomial (Fin n) R))) := rfl

/-- Evaluation of `projectiveSpaceChartAwayEquiv` on a homogeneous fraction $p / Z_i^m$. -/
@[grind =]
theorem projectiveSpaceChartAwayEquiv_mk (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) {m : ℕ}
    {p : MvPolynomial (Fin (n + 1)) R}
    (hp : _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal p ∈
      (botHomIdeal R n).quotientGrading (m • 1)) :
    projectiveSpaceChartAwayEquiv R n i
        (Away.mk _ ((botHomIdeal R n).mk_X_mem_quotientGrading i) m _ hp) =
      TauCeti.dehomogenize i p := by
  simp only [projectiveSpaceChartAwayEquiv, AlgEquiv.trans_apply,
    HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize i p)

/-- The inverse of `projectiveSpaceChartAwayEquiv` sends the $j$-th affine coordinate $Y_j$ to the
homogeneous fraction $Z_{i.\mathrm{succAbove}\,j} / Z_i$. -/
@[grind =]
theorem projectiveSpaceChartAwayEquiv_symm_X (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1))
    (j : Fin n) :
    (projectiveSpaceChartAwayEquiv R n i).symm (MvPolynomial.X j) =
      Away.mk (botHomIdeal R n).quotientGrading ((botHomIdeal R n).mk_X_mem_quotientGrading i) 1
        (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X (i.succAbove j)))
        (by simpa using (botHomIdeal R n).mk_X_mem_quotientGrading (i.succAbove j)) := by
  apply (projectiveSpaceChartAwayEquiv R n i).injective
  rw [AlgEquiv.apply_symm_apply, projectiveSpaceChartAwayEquiv_mk, TauCeti.dehomogenize_X,
    Fin.insertNth_apply_succAbove]

private def chartSpecIso (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    Spec (.of (MvPolynomial (Fin n) R)) ≅
      Spec (.of (Away (botHomIdeal R n).quotientGrading
        (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)))) where
  hom := Spec.map (CommRingCat.ofHom (projectiveSpaceChartAwayEquiv R n i).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (projectiveSpaceChartAwayEquiv R n i).symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (projectiveSpaceChartAwayEquiv R n i).toRingHom.comp
        (projectiveSpaceChartAwayEquiv R n i).symm.toRingHom = RingHom.id _ :=
      RingHom.ext (projectiveSpaceChartAwayEquiv R n i).apply_symm_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (projectiveSpaceChartAwayEquiv R n i).symm.toRingHom.comp
        (projectiveSpaceChartAwayEquiv R n i).toRingHom = RingHom.id _ :=
      RingHom.ext (projectiveSpaceChartAwayEquiv R n i).symm_apply_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- Standard open immersion $\mathrm{Spec}(R[Y_0, \dots, Y_{n-1}]) \hookrightarrow \mathbb{P}^n_R$
onto the $i$-th affine chart $D_+(Z_i)$ over a commutative ring $R$. -/
def projectiveSpaceChartFromSpec (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    Spec (.of (MvPolynomial (Fin n) R)) ⟶ projectiveSpace R n :=
  Spec.map (CommRingCat.ofHom (projectiveSpaceChartAwayEquiv R n i).toRingHom) ≫
    Proj.awayι (botHomIdeal R n).quotientGrading
      (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))
      ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos

/-- Definitional unfolding of `projectiveSpaceChartFromSpec`. -/
theorem projectiveSpaceChartFromSpec_def (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    projectiveSpaceChartFromSpec R n i =
      Spec.map (CommRingCat.ofHom (projectiveSpaceChartAwayEquiv R n i).toRingHom) ≫
        Proj.awayι (botHomIdeal R n).quotientGrading
          (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))
          ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos := rfl

/-- Over any commutative ring $R$, the standard affine chart morphism
`projectiveSpaceChartFromSpec` is an open immersion. -/
instance instIsOpenImmersionProjectiveSpaceChartFromSpec (R : Type u) [CommRing R] (n : ℕ)
    (i : Fin (n + 1)) : IsOpenImmersion (projectiveSpaceChartFromSpec R n i) :=
  inferInstanceAs (IsOpenImmersion ((chartSpecIso R n i).hom ≫
    Proj.awayι (botHomIdeal R n).quotientGrading _
      ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos))

/-- Over any integral domain $R$, the standard affine chart morphism
`projectiveSpaceChartFromSpec` is dominant. -/
instance instIsDominantProjectiveSpaceChartFromSpec (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
    (i : Fin (n + 1)) : IsDominant (projectiveSpaceChartFromSpec R n i) :=
  isDominant_iff_genericPoint_eq.mpr
    (genericPoint_eq_of_isOpenImmersion (projectiveSpaceChartFromSpec R n i))

/-- Over any commutative ring $R$, every point of the $i$-th standard affine open $D_+(Z_i)$ lies
in the image of `projectiveSpaceChartFromSpec`. -/
theorem exists_projectiveSpaceChartFromSpec_eq {R : Type u} [CommRing R] {n : ℕ} {i : Fin (n + 1)}
    {x : projectiveSpace R n} (hx : x ∈ projectiveSpaceBasicOpen R n i) :
    ∃ q : Spec (.of (MvPolynomial (Fin n) R)), projectiveSpaceChartFromSpec R n i q = x := by
  have hx' : x ∈ (Proj.awayι (botHomIdeal R n).quotientGrading
      (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))
      ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos).opensRange := by
    rwa [Proj.opensRange_awayι]
  obtain ⟨z, rfl⟩ := hx'
  refine ⟨(chartSpecIso R n i).inv z, ?_⟩
  have h1 : (chartSpecIso R n i).hom ((chartSpecIso R n i).inv z) = z := by simp
  exact congrArg (Proj.awayι (botHomIdeal R n).quotientGrading _ _ _) h1

/-- Over any commutative ring $R$, membership of a homogeneous polynomial in the homogeneous prime
ideal of a chart image point agrees with membership of its dehomogenization in the corresponding
affine prime ideal. -/
theorem mem_asHomogeneousIdeal_projectiveSpaceChartFromSpec (R : Type u) [CommRing R] (n : ℕ)
    (i : Fin (n + 1)) (q : Spec (.of (MvPolynomial (Fin n) R))) {m : ℕ}
    {p : MvPolynomial (Fin (n + 1)) R} (hp : p.IsHomogeneous m) :
    _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal p ∈
        (projectiveSpaceChartFromSpec R n i q).asHomogeneousIdeal ↔
      TauCeti.dehomogenize i p ∈ q.asIdeal := by
  have hXi_notMem : _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i) ∉
      (projectiveSpaceChartFromSpec R n i q).asHomogeneousIdeal := by
    have hmem : projectiveSpaceChartFromSpec R n i q ∈
        Proj.basicOpen (botHomIdeal R n).quotientGrading
          (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) := by
      rw [← Proj.opensRange_awayι (botHomIdeal R n).quotientGrading
        (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))
        ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos]
      exact ⟨(chartSpecIso R n i).hom q, rfl⟩
    exact hmem
  have hmul : _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal p ∈
      (projectiveSpaceChartFromSpec R n i q).asHomogeneousIdeal ↔
      _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (p * MvPolynomial.X i) ∈
        (projectiveSpaceChartFromSpec R n i q).asHomogeneousIdeal := by
    rw [map_mul]
    refine ⟨fun hp_mem ↦ _root_.Ideal.mul_mem_right _ _ hp_mem, fun hpm_mem ↦ ?_⟩
    exact ((projectiveSpaceChartFromSpec R n i q).isPrime.mem_or_mem hpm_mem).resolve_right
      hXi_notMem
  rw [hmul]
  have hpX : (p * MvPolynomial.X i).IsHomogeneous (m + 1) :=
    hp.mul (MvPolynomial.isHomogeneous_X R i)
  have hpX_mem : _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (p * MvPolynomial.X i) ∈
      (botHomIdeal R n).quotientGrading ((m + 1) • 1) := by
    simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal R n).toIdeal
      ((MvPolynomial.mem_homogeneousSubmodule (m + 1) _).mpr hpX)
  have hpX_mem_deg : _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (p * MvPolynomial.X i) ∈
      (botHomIdeal R n).quotientGrading (m + 1) := by
    simpa using hpX_mem
  have hpre := Scheme.Hom.comp_preimage (chartSpecIso R n i).hom
    (Proj.awayι (botHomIdeal R n).quotientGrading _
      ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos)
    (Proj.basicOpen (botHomIdeal R n).quotientGrading
      (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (p * MvPolynomial.X i)))
  rw [Proj.awayι_preimage_basicOpen (botHomIdeal R n).quotientGrading
    ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos hpX_mem_deg
    (Nat.succ_pos m)] at hpre
  have h1 : projectiveSpaceChartFromSpec R n i q ∈
      Proj.basicOpen (botHomIdeal R n).quotientGrading
        (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (p * MvPolynomial.X i)) ↔
      q ∈ PrimeSpectrum.basicOpen (TauCeti.dehomogenize i p) := by
    have hmem_pre : projectiveSpaceChartFromSpec R n i q ∈
        Proj.basicOpen (botHomIdeal R n).quotientGrading
          (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (p * MvPolynomial.X i)) ↔
        q ∈ ((chartSpecIso R n i).hom ≫
          Proj.awayι (botHomIdeal R n).quotientGrading _
            ((botHomIdeal R n).mk_X_mem_quotientGrading i) Nat.one_pos) ⁻¹ᵁ
          Proj.basicOpen (botHomIdeal R n).quotientGrading
            (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (p * MvPolynomial.X i)) := Iff.rfl
    rw [hmem_pre, hpre, chartSpecIso, SpecMap_preimage_basicOpen]
    have hdeh : TauCeti.dehomogenize i (p * MvPolynomial.X i) = TauCeti.dehomogenize i p := by
      rw [map_mul, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, mul_one]
    have helem : projectiveSpaceChartAwayEquiv R n i
        (Away.isLocalizationElem ((botHomIdeal R n).mk_X_mem_quotientGrading i) hpX_mem_deg) =
        TauCeti.dehomogenize i p := by
      rw [← hdeh]
      simpa [Away.isLocalizationElem] using projectiveSpaceChartAwayEquiv_mk R n i hpX_mem
    change q ∈ PrimeSpectrum.basicOpen (projectiveSpaceChartAwayEquiv R n i _) ↔ _
    rw [helem]
  exact not_iff_not.mp h1

private lemma mkBot_injective (R : Type u) [CommRing R] (n : ℕ) :
    Function.Injective (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal) := by
  intro a b hab
  have hsub : _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (_root_.Ideal.mem_bot.mp (_root_.Ideal.Quotient.eq_zero_iff_mem.mp hsub))

private def mkBotRingEquiv (R : Type u) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃+*
      (MvPolynomial (Fin (n + 1)) R ⧸ (botHomIdeal R n).toIdeal) :=
  RingEquiv.ofBijective (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal)
    ⟨mkBot_injective R n, _root_.Ideal.Quotient.mk_surjective⟩

private def hypersurfaceRawPoint (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) (hirr : Irreducible F) :
    projectiveSpace K n :=
  let I := botHomIdeal K n
  let mkI := _root_.Ideal.Quotient.mk I.toIdeal
  have hF_prime : Prime (mkI F) := by
    have : mkI F = (mkBotRingEquiv K n).toMulEquiv F := rfl
    rw [this]
    exact (MulEquiv.prime_iff (mkBotRingEquiv K n).toMulEquiv).mpr hirr.prime
  have hhom_span : (_root_.Ideal.span {mkI F}).IsHomogeneous I.quotientGrading :=
    _root_.Ideal.homogeneous_span _ _ (by
      rintro _ ⟨rfl⟩
      exact ⟨d, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal
        ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF)⟩)
  ⟨⟨_root_.Ideal.span {mkI F}, hhom_span⟩,
    (_root_.Ideal.span_singleton_prime hF_prime.ne_zero).mpr hF_prime,
    fun hle ↦ by
      obtain ⟨i, hndvd⟩ := exists_coord_not_dvd hirr
      have hXi_irrel : mkI (MvPolynomial.X i) ∈ HomogeneousIdeal.irrelevant I.quotientGrading :=
        HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (I.mk_X_mem_quotientGrading i)
      obtain ⟨qbar, hqbar⟩ := _root_.Ideal.mem_span_singleton.mp (hle hXi_irrel)
      obtain ⟨q, rfl⟩ := _root_.Ideal.Quotient.mk_surjective qbar
      rw [← map_mul] at hqbar
      have hdvd_F_Xi : F ∣ MvPolynomial.X i := ⟨q, mkBot_injective K n hqbar⟩
      exact hndvd
        (hirr.associated_of_dvd MvPolynomial.prime_X.irreducible hdvd_F_Xi).symm.dvd⟩

private lemma chartFromSpec_span_dehomogenize_eq_raw (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) (hirr : Irreducible F)
    (i : Fin (n + 1)) (hndvd : ¬ MvPolynomial.X i ∣ F)
    (q : Spec (.of (MvPolynomial (Fin n) K)))
    (hq : q.asIdeal = _root_.Ideal.span {TauCeti.dehomogenize i F}) :
    projectiveSpaceChartFromSpec K n i q = hypersurfaceRawPoint K hF hirr := by
  apply ProjectiveSpectrum.ext_of_mem_pos
  intro m hm s hs
  obtain ⟨p, hp_sub, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hs
  have hp : p.IsHomogeneous m := (MvPolynomial.mem_homogeneousSubmodule m p).mp hp_sub
  rw [mem_asHomogeneousIdeal_projectiveSpaceChartFromSpec K n i q hp, hq]
  have hraw : (_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal p ∈
      (hypersurfaceRawPoint K hF hirr).asHomogeneousIdeal) ↔
      _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal p ∈
        _root_.Ideal.span {_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F} :=
    Iff.rfl
  rw [hraw]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨g, hg⟩ := _root_.Ideal.mem_span_singleton.mp hmem
    by_cases hp0 : p = 0; · simp [hp0]
    let dg := g.totalDegree
    obtain ⟨G, hG_hom, hG_deh⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (le_refl dg)
    have hFG_deh : TauCeti.dehomogenize i (F * G) = TauCeti.dehomogenize i p := by
      rw [map_mul, hG_deh, hg]
    let N := max m (d + dg)
    have hpN : (p * MvPolynomial.X i ^ (N - m)).IsHomogeneous N := by
      have := hp.mul (MvPolynomial.isHomogeneous_X_pow i (N - m))
      rwa [show m + (N - m) = N by omega] at this
    have hFGN : (F * G * MvPolynomial.X i ^ (N - (d + dg))).IsHomogeneous N := by
      have := (hF.mul hG_hom).mul (MvPolynomial.isHomogeneous_X_pow i (N - (d + dg)))
      rwa [show d + dg + (N - (d + dg)) = N by omega] at this
    have heqN : p * MvPolynomial.X i ^ (N - m) = F * G * MvPolynomial.X i ^ (N - (d + dg)) := by
      apply TauCeti.dehomogenize_injOn i N hpN hFGN
      simp only [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow,
        mul_one]
      rw [← map_mul]; exact hFG_deh.symm
    have hdvd_p : F ∣ p := by
      rcases hirr.prime.dvd_or_dvd
        ⟨G * MvPolynomial.X i ^ (N - (d + dg)), by rw [heqN, mul_assoc]⟩ with hFp | hFXpow
      · exact hFp
      · exfalso
        have hassoc := hirr.associated_of_dvd MvPolynomial.prime_X.irreducible
          (hirr.prime.dvd_of_dvd_pow hFXpow)
        exact hndvd hassoc.symm.dvd
    obtain ⟨q0, hq0⟩ := hdvd_p
    rw [hq0, map_mul]; exact _root_.Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · obtain ⟨qbar, hqbar⟩ := _root_.Ideal.mem_span_singleton.mp hmem
    obtain ⟨q0, rfl⟩ := _root_.Ideal.Quotient.mk_surjective qbar
    rw [← map_mul] at hqbar
    have hp_eq : p = F * q0 := mkBot_injective K n hqbar
    rw [hp_eq, map_mul]; exact _root_.Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

end ProjectiveChartHelpers

section ProjectiveSpaceClassGroup

/-- **Projective hypersurface codimension-one point $H_F = V_+(F) \in (\mathbb{P}^n_K)^{(1)}$.** -/
@[no_expose]
def projectiveSpaceHypersurfacePoint (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F) :
    CodimensionOnePoint (projectiveSpace K n) :=
  ⟨hypersurfaceRawPoint K hF hirr, by
    obtain ⟨i, hndvd⟩ := exists_coord_not_dvd hirr
    let hf : Irreducible (TauCeti.dehomogenize i F) :=
      (MvPolynomial.irreducible_dehomogenize_iff hF hndvd).mpr hirr
    let q : Spec (.of (MvPolynomial (Fin n) K)) :=
      ⟨_root_.Ideal.span {TauCeti.dehomogenize i F},
        (_root_.Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime⟩
    have hchart : projectiveSpaceChartFromSpec K n i q = hypersurfaceRawPoint K hF hirr :=
      chartFromSpec_span_dehomogenize_eq_raw K hF hirr i hndvd q rfl
    change coheight (hypersurfaceRawPoint K hF hirr) = 1
    rw [← hchart, coheight_eq_of_isOpenImmersion (projectiveSpaceChartFromSpec K n i),
      ← idealHeight_eq_coheight (.of (MvPolynomial (Fin n) K)) q]
    exact _root_.Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hf.ne_zero) hf.not_isUnit⟩

/-- On any standard affine chart $D_+(Z_i)$ not containing $V_+(F)$, the chart image of the
point with principal prime ideal $(\mathrm{dehom}_i(F))$ is the hypersurface point $H_F$. -/
theorem projectiveSpaceChartFromSpec_span_dehomogenize (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) (hirr : Irreducible F)
    (i : Fin (n + 1)) (hndvd : ¬ MvPolynomial.X i ∣ F)
    (q : Spec (.of (MvPolynomial (Fin n) K)))
    (hq : q.asIdeal = _root_.Ideal.span {TauCeti.dehomogenize i F}) :
    projectiveSpaceChartFromSpec K n i q =
      (projectiveSpaceHypersurfacePoint K F hF hirr : projectiveSpace K n) := by
  rw [projectiveSpaceHypersurfacePoint]
  exact chartFromSpec_span_dehomogenize_eq_raw K hF hirr i hndvd q hq

/-- Underlying homogeneous prime ideal of `projectiveSpaceHypersurfacePoint`. -/
theorem asHomogeneousIdeal_projectiveSpaceHypersurfacePoint (K : Type u) [Field K] {n d : ℕ}
    [NeZero n] (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hirr : Irreducible F) :
    ((projectiveSpaceHypersurfacePoint K F hF hirr :
      projectiveSpace K n).asHomogeneousIdeal).toIdeal =
      _root_.Ideal.span {_root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F} := by
  rw [projectiveSpaceHypersurfacePoint]
  rfl

/-- **Open hypersurface complement $D_+(F) = \mathbb{P}^n_R \setminus V_+(F)$** over a commutative
ring $R$. -/
def projectiveSpaceHypersurfaceCompl (R : Type u) [CommRing R] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) R) : (projectiveSpace R n).Opens :=
  Proj.basicOpen (botHomIdeal R n).quotientGrading
    (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal F)

/-- Definitional unfolding of `projectiveSpaceHypersurfaceCompl`. -/
theorem projectiveSpaceHypersurfaceCompl_def (R : Type u) [CommRing R] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) R) :
    projectiveSpaceHypersurfaceCompl R F =
      Proj.basicOpen (botHomIdeal R n).quotientGrading
        (_root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal F) := rfl

/-- Membership in the open hypersurface complement $D_+(F) = \mathbb{P}^n_R \setminus V_+(F)$:
a point $x \in \mathbb{P}^n_R$ lies in $D_+(F)$ iff the class of $F$ does not lie in its
homogeneous prime ideal. -/
@[simp, grind =]
theorem mem_projectiveSpaceHypersurfaceCompl_iff {R : Type u} [CommRing R] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) R) (x : projectiveSpace R n) :
    x ∈ projectiveSpaceHypersurfaceCompl R F ↔
      _root_.Ideal.Quotient.mk (botHomIdeal R n).toIdeal F ∉ x.asHomogeneousIdeal :=
  Iff.rfl

/-- The hypersurface complement of a coordinate variable $Z_i$ is the standard affine open
$D_+(Z_i)$. -/
@[simp, grind =]
theorem projectiveSpaceHypersurfaceCompl_X (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    projectiveSpaceHypersurfaceCompl R (MvPolynomial.X i) =
      projectiveSpaceBasicOpen R n i := rfl

/-- Over an integral domain $R$, every nonzero polynomial $F \in R[Z_0, \dots, Z_n]$ defines a
nonempty open complement $D_+(F) \subseteq \mathbb{P}^n_R$. -/
theorem nonempty_projectiveSpaceHypersurfaceCompl (R : Type u) [CommRing R] [IsDomain R] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) R) (hF0 : F ≠ 0) :
    Nonempty (projectiveSpaceHypersurfaceCompl R F) := by
  let I := botHomIdeal R n
  have : IsDomain (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) :=
    Function.Injective.isDomain _ (mkBotRingEquiv R n).symm.injective
  have hbot_not_irrel : ¬ HomogeneousIdeal.irrelevant I.quotientGrading ≤ ⊥ := fun hle ↦ by
    have h0 : _root_.Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (0 : Fin (n + 1))) = 0 :=
      _root_.Ideal.mem_bot.mp (hle (HomogeneousIdeal.mem_irrelevant_of_mem I.quotientGrading
        Nat.one_pos (I.mk_X_mem_quotientGrading 0)))
    exact MvPolynomial.X_ne_zero (0 : Fin (n + 1))
      (mkBot_injective R n (h0.trans (map_zero _).symm))
  exact ⟨⟨⟨⊥, _root_.Ideal.isPrime_bot, hbot_not_irrel⟩, fun hmem ↦
    hF0 (mkBot_injective R n ((_root_.Ideal.mem_bot.mp hmem).trans (map_zero _).symm))⟩⟩

/-- **Unique codimension-one point outside $D_+(F)$:** $(\mathbb{P}^n_K)^{(1)} \setminus D_+(F) =
\{H_F\}$. -/
theorem codimensionOnePoint_notMem_hypersurfaceCompl_eq_singleton (K : Type u) [Field K]
    {n d : ℕ} [NeZero n] (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hirr : Irreducible F) :
    {y : CodimensionOnePoint (projectiveSpace K n) |
      (y : projectiveSpace K n) ∉ projectiveSpaceHypersurfaceCompl K F} =
      {projectiveSpaceHypersurfacePoint K F hF hirr} := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hEq ↦ ?_⟩
  · have hmem : _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∈
        (y : projectiveSpace K n).asHomogeneousIdeal := by
      by_contra hnot; exact hy hnot
    have hle : (projectiveSpaceHypersurfacePoint K F hF hirr :
        projectiveSpace K n).asHomogeneousIdeal ≤ (y : projectiveSpace K n).asHomogeneousIdeal := by
      change (projectiveSpaceHypersurfacePoint K F hF hirr :
        projectiveSpace K n).asHomogeneousIdeal.toIdeal ≤
        (y : projectiveSpace K n).asHomogeneousIdeal.toIdeal
      rw [asHomogeneousIdeal_projectiveSpaceHypersurfacePoint]
      exact (_root_.Ideal.span_singleton_le_iff_mem _).mpr hmem
    exact (CodimensionOnePoint.eq_of_specializes (specializes_iff_mem_closure.mpr
      ((ProjectiveSpectrum.le_iff_mem_closure (botHomIdeal K n).quotientGrading _ _).mp hle))).symm
  · rw [hEq]
    intro hmem
    change ¬ _root_.Ideal.Quotient.mk (botHomIdeal K n).toIdeal F ∈
      ((projectiveSpaceHypersurfacePoint K F hF hirr :
        projectiveSpace K n).asHomogeneousIdeal).toIdeal at hmem
    rw [asHomogeneousIdeal_projectiveSpaceHypersurfacePoint] at hmem
    exact hmem (_root_.Ideal.mem_span_singleton_self _)

/-- **Zeroth coordinate hyperplane $H_0 = V_+(Z_0) \in (\mathbb{P}^n_K)^{(1)}$** ($n \ge 1$). -/
def projectiveSpaceHyperplane (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    CodimensionOnePoint (projectiveSpace K n) :=
  projectiveSpaceHypersurfacePoint K (MvPolynomial.X (0 : Fin (n + 1)))
    (MvPolynomial.isHomogeneous_X K (0 : Fin (n + 1))) MvPolynomial.prime_X.irreducible

/-- Definitional unfolding of `projectiveSpaceHyperplane`. -/
theorem projectiveSpaceHyperplane_def (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    projectiveSpaceHyperplane K n =
      projectiveSpaceHypersurfacePoint K (MvPolynomial.X (0 : Fin (n + 1)))
        (MvPolynomial.isHomogeneous_X K (0 : Fin (n + 1))) MvPolynomial.prime_X.irreducible := rfl

/-- **Unique codimension-one point outside $U_0 = D_+(Z_0)$:** $(\mathbb{P}^n_K)^{(1)} \setminus
U_0 = \{H_0\}$. -/
theorem codimensionOnePoint_notMem_basicOpen_zero_eq_singleton (K : Type u) [Field K] (n : ℕ)
    [NeZero n] :
    {y : CodimensionOnePoint (projectiveSpace K n) |
      (y : projectiveSpace K n) ∉ projectiveSpaceBasicOpen K n 0} =
      {projectiveSpaceHyperplane K n} :=
  codimensionOnePoint_notMem_hypersurfaceCompl_eq_singleton K (MvPolynomial.X (0 : Fin (n + 1)))
    (MvPolynomial.isHomogeneous_X K (0 : Fin (n + 1))) MvPolynomial.prime_X.irreducible

/-- **Hyperplane Weil divisor class $[H_0] \in \mathrm{Cl}(\mathbb{P}^n_K)$** ($n \ge 1$). -/
def projectiveSpaceHyperplaneClass (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup :=
  (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).divisorClass
    (WeilDivisor.ofPoint (projectiveSpaceHyperplane K n))

/-- Definitional unfolding of `projectiveSpaceHyperplaneClass`. -/
theorem projectiveSpaceHyperplaneClass_def (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    projectiveSpaceHyperplaneClass K n =
      (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).divisorClass
        (WeilDivisor.ofPoint (projectiveSpaceHyperplane K n)) := rfl

/-- The hyperplane class $[H_0]$ on $\mathbb{P}^n_K$ is $\mathbb{Z}$-torsion-free. -/
@[simp, grind =]
theorem zsmul_projectiveSpaceHyperplaneClass_eq_zero_iff (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (m : ℤ) : m • projectiveSpaceHyperplaneClass K n = 0 ↔ m = 0 :=
  Scheme.zsmul_divisorClass_ofPoint_eq_zero_iff K (projectiveSpaceHyperplane K n) m

/-- Surjectivity of $m \mapsto m \cdot [H_0] : \mathbb{Z} \twoheadrightarrow
\mathrm{Cl}(\mathbb{P}^n_K)$. -/
theorem zsmul_projectiveSpaceHyperplaneClass_surjective (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    Function.Surjective
      (fun m : ℤ ↦ m • projectiveSpaceHyperplaneClass K n) := by
  intro c
  have hsub : Subsingleton
      (WeilDivisor.OrderSystem.ofScheme (projectiveSpaceBasicOpen K n 0)).ClassGroup :=
    (SchemeWeilDivisor.isoWeilClassGroupEquiv (projectiveSpaceChartIsoSpec K n 0)).toEquiv
      |>.subsingleton
  have hker : c ∈ (SchemeWeilDivisor.restrictClassGroup (projectiveSpaceBasicOpen K n 0)).ker :=
    AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ 0)
  rw [SchemeWeilDivisor.ker_restrictClassGroup_eq_closure,
    codimensionOnePoint_notMem_basicOpen_zero_eq_singleton, Set.image_singleton,
    Function.comp_apply, ← projectiveSpaceHyperplaneClass_def,
    ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff] at hker
  exact hker

/-- Additive homomorphism $\mathbb{Z} \to \mathrm{Cl}(\mathbb{P}^n_K)$ sending $m \mapsto m \cdot
[H_0]$. -/
def projectiveSpaceIntToWeilClassGroupHom (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    ℤ →+ (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup where
  toFun m := m • projectiveSpaceHyperplaneClass K n
  map_zero' := zero_zsmul (projectiveSpaceHyperplaneClass K n)
  map_add' a b := add_zsmul (projectiveSpaceHyperplaneClass K n) a b

/-- Definitional unfolding of `projectiveSpaceIntToWeilClassGroupHom`. -/
theorem projectiveSpaceIntToWeilClassGroupHom_def (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (m : ℤ) :
    projectiveSpaceIntToWeilClassGroupHom K n m = m • projectiveSpaceHyperplaneClass K n := rfl

/-- Evaluation of `projectiveSpaceIntToWeilClassGroupHom`. -/
@[simp, grind =]
theorem projectiveSpaceIntToWeilClassGroupHom_apply (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (m : ℤ) :
    projectiveSpaceIntToWeilClassGroupHom K n m = m • projectiveSpaceHyperplaneClass K n := rfl

/-- **Canonical isomorphism $\mathbb{Z} \simeq_+ \mathrm{Cl}(\mathbb{P}^n_K)$** ($n \ge 1$) sending
$m \mapsto m \cdot [H_0]$. -/
def projectiveSpaceIntEquivWeilClassGroup (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    ℤ ≃+ (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup :=
  AddEquiv.ofBijective (projectiveSpaceIntToWeilClassGroupHom K n)
    ⟨(injective_iff_map_eq_zero _).mpr fun m hm ↦
        (zsmul_projectiveSpaceHyperplaneClass_eq_zero_iff K n m).mp hm,
      zsmul_projectiveSpaceHyperplaneClass_surjective K n⟩

/-- Definitional unfolding of `projectiveSpaceIntEquivWeilClassGroup`. -/
theorem projectiveSpaceIntEquivWeilClassGroup_def (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (m : ℤ) :
    projectiveSpaceIntEquivWeilClassGroup K n m = m • projectiveSpaceHyperplaneClass K n := rfl

/-- Forward evaluation of `projectiveSpaceIntEquivWeilClassGroup` sends $m \in \mathbb{Z}$ to
$m \cdot [H_0]$. -/
@[simp, grind =]
lemma projectiveSpaceIntEquivWeilClassGroup_apply (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (m : ℤ) :
    projectiveSpaceIntEquivWeilClassGroup K n m = m • projectiveSpaceHyperplaneClass K n := rfl

/-- **Projective degree isomorphism $\deg : \mathrm{Cl}(\mathbb{P}^n_K) \simeq_+ \mathbb{Z}$**
($n \ge 1$), inverse to `projectiveSpaceIntEquivWeilClassGroup`. -/
def projectiveSpaceWeilDegreeEquiv (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup ≃+ ℤ :=
  (projectiveSpaceIntEquivWeilClassGroup K n).symm

/-- Definitional unfolding of `projectiveSpaceWeilDegreeEquiv`. -/
theorem projectiveSpaceWeilDegreeEquiv_def (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    projectiveSpaceWeilDegreeEquiv K n = (projectiveSpaceIntEquivWeilClassGroup K n).symm := rfl

/-- The hyperplane class $[H_0]$ has degree $1$ under `projectiveSpaceWeilDegreeEquiv`. -/
@[simp, grind =]
lemma projectiveSpaceWeilDegreeEquiv_hyperplaneClass (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    projectiveSpaceWeilDegreeEquiv K n (projectiveSpaceHyperplaneClass K n) = 1 :=
  (projectiveSpaceIntEquivWeilClassGroup K n).injective <| by
    rw [projectiveSpaceWeilDegreeEquiv_def, AddEquiv.apply_symm_apply,
      projectiveSpaceIntEquivWeilClassGroup_apply, one_smul]

/-- Inverse evaluation of `projectiveSpaceWeilDegreeEquiv` sends $m \in \mathbb{Z}$ to
$m \cdot [H_0]$. -/
@[simp, grind =]
lemma projectiveSpaceWeilDegreeEquiv_symm_apply (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (m : ℤ) :
    (projectiveSpaceWeilDegreeEquiv K n).symm m = m • projectiveSpaceHyperplaneClass K n := rfl

/-- Every stalk of $\mathbb{P}^n_K$ over a field $K$ is a unique factorization domain. -/
instance instUniqueFactorizationMonoidStalkProjectiveSpace (K : Type u) [Field K] (n : ℕ)
    (x : projectiveSpace K n) :
    UniqueFactorizationMonoid ((projectiveSpace K n).presheaf.stalk x) :=
  IsRegularLocalRing.uniqueFactorizationMonoid ((projectiveSpace K n).presheaf.stalk x)

/-- **Picard group degree isomorphism $\mathrm{Pic}(\mathbb{P}^n_K) \simeq_+ \mathbb{Z}$**
($n \ge 1$), obtained by composing the Weil–Picard isomorphism on regular schemes with
`projectiveSpaceWeilDegreeEquiv`. -/
def projectiveSpacePicardEquivInt (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    Additive (LineBundleClass (projectiveSpace K n)) ≃+ ℤ :=
  (Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass (projectiveSpace K n)).symm.trans
    (projectiveSpaceWeilDegreeEquiv K n)

/-- Definitional unfolding of `projectiveSpacePicardEquivInt`. -/
theorem projectiveSpacePicardEquivInt_def (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (L : Additive (LineBundleClass (projectiveSpace K n))) :
    projectiveSpacePicardEquivInt K n L =
      projectiveSpaceWeilDegreeEquiv K n
        ((Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass
          (projectiveSpace K n)).symm L) := rfl

/-- Inverse evaluation of `projectiveSpacePicardEquivInt` sends $m \in \mathbb{Z}$ to the line
bundle class corresponding to $m \cdot [H_0]$. -/
@[simp, grind =]
lemma projectiveSpacePicardEquivInt_symm_apply (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (m : ℤ) :
    (projectiveSpacePicardEquivInt K n).symm m =
      Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass (projectiveSpace K n)
        (m • projectiveSpaceHyperplaneClass K n) := rfl

/-- Forward evaluation of `projectiveSpacePicardEquivInt` on the line bundle class of a Weil
divisor class equals its projective degree. -/
@[simp, grind =]
lemma projectiveSpacePicardEquivInt_weilClassGroupEquivLineBundleClass (K : Type u) [Field K]
    (n : ℕ) [NeZero n]
    (c : (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup) :
    projectiveSpacePicardEquivInt K n
        (Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass (projectiveSpace K n) c) =
      projectiveSpaceWeilDegreeEquiv K n c := by
  rw [projectiveSpacePicardEquivInt_def, AddEquiv.symm_apply_apply]

/-- Over any field $K$ and $n \ge 1$, the Weil divisor class group $\mathrm{Cl}(\mathbb{P}^n_K)$ is
nontrivial. -/
instance instNontrivialWeilClassGroupProjectiveSpace (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    Nontrivial (WeilDivisor.OrderSystem.ofScheme (projectiveSpace K n)).ClassGroup :=
  (projectiveSpaceWeilDegreeEquiv K n).toEquiv.nontrivial

/-- Over any field $K$ and $n \ge 1$, the Picard group $\mathrm{Pic}(\mathbb{P}^n_K)$ is
nontrivial. -/
instance instNontrivialPicardProjectiveSpace (K : Type u) [Field K] (n : ℕ) [NeZero n] :
    Nontrivial (Additive (LineBundleClass (projectiveSpace K n))) :=
  (projectiveSpacePicardEquivInt K n).toEquiv.nontrivial

end ProjectiveSpaceClassGroup

end

end AlgebraicGeometry
