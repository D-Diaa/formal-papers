module

public import PaperLib.AlgebraicGeometry.LineBundle.SectionRing.Ratio

/-!
# Homogeneous Localization Isomorphism for Line-Bundle Section Rings

Let $X$ be a quasi-compact and quasi-separated scheme and let $\mathcal{L}$ be an invertible
$\mathcal{O}_X$-module with global graded section ring
$R(X, \mathcal{L}) = \bigoplus_{n \ge 0} \Gamma(X, \mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L}))$.

This module establishes the homogeneous localization ring isomorphism part of
Theorem:

* for any homogeneous global section $t \in R(X, \mathcal{L})_d$ of degree $d \ge 0$ on an
  arbitrary scheme $X$, sending $a / t^k$ to its unique local ratio on $X_t$ defines a canonical
  ring homomorphism $R(X, \mathcal{L})_{(t)} \to \Gamma(X_t, \mathcal{O}_X)$
  (`InvertibleSheaf.homogeneousLocalizationAwayToSections`);
* when $X$ is quasi-compact and quasi-separated, this homomorphism is a ring isomorphism
  $R(X, \mathcal{L})_{(t)} \simeq+* \Gamma(X_t, \mathcal{O}_X)$
  (`InvertibleSheaf.homogeneousLocalizationAwayRingEquiv`);
* specializing to degree one ($t = \tilde{s}$ for $s \in \Gamma(X, \mathcal{L})$) gives the ring
  isomorphism
  $\Psi_{\mathcal{L}, s} : R(X, \mathcal{L})_{(\tilde{s})} \simeq+* \Gamma(X_s, \mathcal{O}_X)$
  sending $a / \tilde{s}^k \mapsto q_{a,s}$ (`InvertibleSheaf.sectionLocalizationRingEquiv`).

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousLocalizationAwayToSections`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousLocalizationAwayToSections_mk`: canonical
  ring homomorphism $R(X, \mathcal{L})_{(t)} \to \Gamma(X_t, \mathcal{O}_X)$ on any scheme.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousLocalizationAwayRingEquiv`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousLocalizationAwayRingEquiv_apply`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousLocalizationAwayRingEquiv_mk`: homogeneous
  localization ring isomorphism $R(X, \mathcal{L})_{(t)} \simeq+* \Gamma(X_t, \mathcal{O}_X)$ on a
  quasi-compact quasi-separated scheme.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionLocalizationRingEquiv`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionLocalizationRingEquiv_mk`: degree-one
  localization isomorphism
  $\Psi_{\mathcal{L}, s} : R(X, \mathcal{L})_{(\tilde{s})} \simeq+* \Gamma(X_s, \mathcal{O}_X)$.
-/

public section

open CategoryTheory Opposite MonoidalCategory DirectSum
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

/-! ### Homogeneous localization isomorphism on quasi-compact quasi-separated schemes -/

section HomogeneousLocalizationIso

variable {X : Scheme.{u}}

private noncomputable def homogeneousLocalizationAwayToSectionsFun (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d)
    (z : HomogeneousLocalization.Away L.globalSectionRingGrading t) :
    Γ(X, L.homogeneousNonvanishingLocus d t) :=
  let spec := HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht z
  L.homogeneousSectionRatio ht spec.choose spec.choose_spec.choose_spec.choose

private lemma homogeneousLocalizationAwayToSectionsFun_mk (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ)
    (a : L.globalSectionRing) (ha : a ∈ L.globalSectionRingGrading (k • d)) :
    homogeneousLocalizationAwayToSectionsFun L ht
        (HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k a ha) =
      L.homogeneousSectionRatio ht k ha := by
  let z := HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k a ha
  let spec := HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht z
  exact L.homogeneousSectionRatio_eq_of_mk_eq ht _ ha spec.choose_spec.choose_spec.choose_spec

private lemma away_mk_mul_mk (L : InvertibleSheaf X) {d : ℕ} {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d) (k₁ k₂ : ℕ) (a₁ a₂ : L.globalSectionRing)
    (ha₁ : a₁ ∈ L.globalSectionRingGrading (k₁ • d))
    (ha₂ : a₂ ∈ L.globalSectionRingGrading (k₂ • d)) :
    HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k₁ a₁ ha₁ *
      HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k₂ a₂ ha₂ =
    HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht (k₁ + k₂) (a₁ * a₂)
      (by rw [add_nsmul]; exact SetLike.mul_mem_graded ha₁ ha₂) := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers t)
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul]
  exact congrArg (Localization.mk (a₁ * a₂))
    (Subtype.ext (show t ^ k₁ * t ^ k₂ = t ^ (k₁ + k₂) from (pow_add t k₁ k₂).symm))

private lemma away_mk_add_mk (L : InvertibleSheaf X) {d : ℕ} {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d) (k₁ k₂ : ℕ) (a₁ a₂ : L.globalSectionRing)
    (ha₁ : a₁ ∈ L.globalSectionRingGrading (k₁ • d))
    (ha₂ : a₂ ∈ L.globalSectionRingGrading (k₂ • d)) :
    HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k₁ a₁ ha₁ +
      HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k₂ a₂ ha₂ =
    HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht (k₁ + k₂)
      (t ^ k₁ * a₂ + t ^ k₂ * a₁)
      (Submodule.add_mem _
        (by rw [add_nsmul]; exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k₁ ht) ha₂)
        (by rw [add_comm k₁ k₂, add_nsmul]
            exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k₂ ht) ha₁)) := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers t)
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.add_mk]
  exact congrArg (Localization.mk (t ^ k₁ * a₂ + t ^ k₂ * a₁))
    (Subtype.ext (show t ^ k₁ * t ^ k₂ = t ^ (k₁ + k₂) from (pow_add t k₁ k₂).symm))

private lemma homogeneousLocalizationAwayToSectionsFun_add (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d)
    (z₁ z₂ : HomogeneousLocalization.Away L.globalSectionRingGrading t) :
    homogeneousLocalizationAwayToSectionsFun L ht (z₁ + z₂) =
      homogeneousLocalizationAwayToSectionsFun L ht z₁ +
        homogeneousLocalizationAwayToSectionsFun L ht z₂ := by
  obtain ⟨k₁, a₁, ha₁, hz₁⟩ :=
    HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht z₁
  obtain ⟨k₂, a₂, ha₂, hz₂⟩ :=
    HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht z₂
  rw [← hz₁, ← hz₂, away_mk_add_mk, homogeneousLocalizationAwayToSectionsFun_mk,
    homogeneousLocalizationAwayToSectionsFun_mk, homogeneousLocalizationAwayToSectionsFun_mk]
  symm
  apply L.eq_homogeneousSectionRatio_of_smul_pow_eq ht
  let res := L.gradedSymmetricAlgebra.obj.restrictGradedSections
    (L.homogeneousNonvanishingLocus d t).leTop
  let r₁ := L.homogeneousSectionRatio ht k₁ ha₁
  let r₂ := L.homogeneousSectionRatio ht k₂ ha₂
  have hr₁ : r₁ • res t ^ k₁ = res a₁ := L.homogeneousSectionRatio_smul_pow ht k₁ ha₁
  have hr₂ : r₂ • res t ^ k₂ = res a₂ := L.homogeneousSectionRatio_smul_pow ht k₂ ha₂
  change res (t ^ k₁ * a₂ + t ^ k₂ * a₁) = (r₁ + r₂) • res t ^ (k₁ + k₂)
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hr₁, ← hr₂,
    mul_smul_comm, mul_smul_comm, ← pow_add, ← pow_add, add_comm k₂ k₁, add_smul, add_comm]

/-- Canonical ring homomorphism `R(X, L)_{(t)} →+* Γ(X, X_t)` sending `a / t^k` to
`L.homogeneousSectionRatio ht k ha`, defined on an arbitrary scheme `X`. -/
noncomputable def homogeneousLocalizationAwayToSections (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) :
    HomogeneousLocalization.Away L.globalSectionRingGrading t →+*
      Γ(X, L.homogeneousNonvanishingLocus d t) where
  toFun := homogeneousLocalizationAwayToSectionsFun L ht
  map_one' := by
    have hone : (1 : HomogeneousLocalization.Away L.globalSectionRingGrading t) =
        HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht 0 1
          (by rw [zero_nsmul]; exact SetLike.one_mem_graded L.globalSectionRingGrading) := by
      apply HomogeneousLocalization.val_injective (Submonoid.powers t)
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
      change (1 : Localization (Submonoid.powers t)) = Localization.mk 1 ⟨t ^ 0, _⟩
      simp only [pow_zero]
      exact Localization.mk_one.symm
    rw [hone, homogeneousLocalizationAwayToSectionsFun_mk]
    symm
    apply L.eq_homogeneousSectionRatio_of_smul_pow_eq ht
    rw [pow_zero, map_one, one_smul]
  map_mul' z₁ z₂ := by
    obtain ⟨k₁, a₁, ha₁, hz₁⟩ :=
      HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht z₁
    obtain ⟨k₂, a₂, ha₂, hz₂⟩ :=
      HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht z₂
    rw [← hz₁, ← hz₂, away_mk_mul_mk, homogeneousLocalizationAwayToSectionsFun_mk,
      homogeneousLocalizationAwayToSectionsFun_mk, homogeneousLocalizationAwayToSectionsFun_mk]
    symm
    apply L.eq_homogeneousSectionRatio_of_smul_pow_eq ht
    let res := L.gradedSymmetricAlgebra.obj.restrictGradedSections
      (L.homogeneousNonvanishingLocus d t).leTop
    change res (a₁ * a₂) =
      (L.homogeneousSectionRatio ht k₁ ha₁ * L.homogeneousSectionRatio ht k₂ ha₂) •
        res t ^ (k₁ + k₂)
    rw [map_mul, ← L.homogeneousSectionRatio_smul_pow ht k₁ ha₁,
      ← L.homogeneousSectionRatio_smul_pow ht k₂ ha₂, smul_mul_smul_comm, ← pow_add]
  map_zero' := by
    have hzero : (0 : HomogeneousLocalization.Away L.globalSectionRingGrading t) =
        HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht 0 0
          (Submodule.zero_mem _) := by
      apply HomogeneousLocalization.val_injective (Submonoid.powers t)
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero]
      change (0 : Localization (Submonoid.powers t)) = Localization.mk 0 ⟨t ^ 0, _⟩
      exact (Localization.mk_zero _).symm
    rw [hzero, homogeneousLocalizationAwayToSectionsFun_mk]
    symm
    apply L.eq_homogeneousSectionRatio_of_smul_pow_eq ht
    rw [map_zero, zero_smul]
  map_add' := homogeneousLocalizationAwayToSectionsFun_add L ht

/-- `homogeneousLocalizationAwayToSections` evaluates on `Away.mk` to `homogeneousSectionRatio`. -/
@[simp, grind =]
theorem homogeneousLocalizationAwayToSections_mk (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ)
    (a : L.globalSectionRing) (ha : a ∈ L.globalSectionRingGrading (k • d)) :
    homogeneousLocalizationAwayToSections L ht
        (HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k a ha) =
      L.homogeneousSectionRatio ht k ha :=
  homogeneousLocalizationAwayToSectionsFun_mk L ht k a ha

/-- Canonical isomorphism `(tensorPowLeft L_d O k).obj ≅ A.X (k • d)` sending pure-tensor powers of
`t₀ ∈ Γ(A.X d, U)` times `1 ∈ Γ(𝒪_X, U)` to the `k`-th graded power of `t₀`. -/
private noncomputable def tensorPowLeftUnitHomGrade (L : InvertibleSheaf X) (d : ℕ) :
    (k : ℕ) →
      (tensorPowLeft ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
        (InvertibleSheaf.trivial X) k).obj ⟶
        L.gradedSymmetricAlgebra.obj.X (k • d)
  | 0 => (InvertibleSheaf.trivialObjIsoUnit X).hom ≫
      (L.gradedSymmetricAlgebra.obj.toMon.one :
        𝟙_ X.Modules ⟶ L.gradedSymmetricAlgebra.obj.X 0) ≫
      eqToHom (congrArg L.gradedSymmetricAlgebra.obj.X (zero_nsmul d).symm)
  | k + 1 =>
      (InvertibleSheaf.tensorProductObjIso
        ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
        (tensorPowLeft ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
          (InvertibleSheaf.trivial X) k)).hom ≫
        (𝟙 (L.gradedSymmetricAlgebra.obj.X d) ⊗ₘ tensorPowLeftUnitHomGrade L d k) ≫
        (L.gradedSymmetricAlgebra.obj.toMon.mul d (k • d) :
          L.gradedSymmetricAlgebra.obj.X d ⊗ L.gradedSymmetricAlgebra.obj.X (k • d) ⟶
            L.gradedSymmetricAlgebra.obj.X (d + k • d)) ≫
        eqToHom (congrArg L.gradedSymmetricAlgebra.obj.X ((add_comm d (k • d)).trans
          (succ_nsmul d k).symm))

private lemma of_tensorPowLeftUnitHomGrade_app (L : InvertibleSheaf X) (d : ℕ)
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ) (U : X.Opens) :
    DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) (k • d)
      (Scheme.Modules.Hom.app (tensorPowLeftUnitHomGrade L d k) U
        (tensorPowLeftSection ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
          (InvertibleSheaf.trivial X) k U
          ((L.gradedSymmetricAlgebra.obj.X d).presheaf.map U.leTop.op (t d))
          ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))))) =
      (L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop t) ^ k := by
  obtain ⟨t₀, rfl⟩ := DirectSum.mem_summand.mp ht
  have ht₀ : DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀ d = t₀ :=
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀
  rw [ht₀]
  let oneTriv : Γ((InvertibleSheaf.trivial X).obj, U) :=
    (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))
  induction k with
  | zero =>
    rw [pow_zero]
    have hdeg0 : 0 = 0 • d := (zero_nsmul d).symm
    let oneUnit : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
    have h1 : Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) (1 : Γ(X, U)) = oneUnit := by
      rw [Scheme.Modules.sectionsFunctor_ε]
      rfl
    have htriv : (InvertibleSheaf.trivialObjIsoUnit X).hom.app U oneTriv = oneUnit :=
      congr($((InvertibleSheaf.trivialObjIsoUnit X).inv_hom_id).app U (1 : Γ(X, U)))
    have happ0 : Scheme.Modules.Hom.app (tensorPowLeftUnitHomGrade L d 0) U
        (tensorPowLeftSection ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
          (InvertibleSheaf.trivial X) 0 U
          ((L.gradedSymmetricAlgebra.obj.X d).presheaf.map U.leTop.op t₀) oneTriv) =
        Scheme.Modules.Hom.app
          (eqToHom (congrArg L.gradedSymmetricAlgebra.obj.X (zero_nsmul d).symm)) U
          (Scheme.Modules.Hom.app
            (L.gradedSymmetricAlgebra.obj.toMon.one :
              𝟙_ X.Modules ⟶ L.gradedSymmetricAlgebra.obj.X 0) U
            (Scheme.Modules.Hom.app (InvertibleSheaf.trivialObjIsoUnit X).hom U oneTriv)) := by
      rw [tensorPowLeftSection_zero]; rfl
    rw [happ0, htriv, ← h1, ← CommMon.sections_gOne_def, DirectSum.one_def]
    have hcast : ∀ (a b : ℕ) (hab : a = b) (x : Γ(L.gradedSymmetricAlgebra.obj.X a, U)),
        DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) b
          ((eqToHom (congrArg L.gradedSymmetricAlgebra.obj.X hab)).app U x) =
        DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) a x := by
      rintro a _ rfl x; simp
    exact hcast 0 (0 • d) hdeg0 _
  | succ k ih =>
    rw [pow_succ', ← ih]
    let L_d : InvertibleSheaf X := ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
    let xU : Γ(L.gradedSymmetricAlgebra.obj.X d, U) :=
      (L.gradedSymmetricAlgebra.obj.X d).presheaf.map U.leTop.op t₀
    let yk := tensorPowLeftSection L_d (InvertibleSheaf.trivial X) k U xU oneTriv
    have happ_succ : Scheme.Modules.Hom.app (tensorPowLeftUnitHomGrade L d (k + 1)) U
        (tensorPowLeftSection L_d (InvertibleSheaf.trivial X) (k + 1) U xU oneTriv) =
        Scheme.Modules.Hom.app
          (eqToHom (congrArg L.gradedSymmetricAlgebra.obj.X ((add_comm d (k • d)).trans
            (succ_nsmul d k).symm))) U
          (Scheme.Modules.Hom.app
            (L.gradedSymmetricAlgebra.obj.toMon.mul d (k • d) :
              L.gradedSymmetricAlgebra.obj.X d ⊗ L.gradedSymmetricAlgebra.obj.X (k • d) ⟶
                L.gradedSymmetricAlgebra.obj.X (d + k • d)) U
            (Scheme.Modules.Hom.app
              (𝟙 (L.gradedSymmetricAlgebra.obj.X d) ⊗ₘ tensorPowLeftUnitHomGrade L d k) U
              (Scheme.Modules.Hom.app
                (InvertibleSheaf.tensorProductObjIso L_d
                  (tensorPowLeft L_d (InvertibleSheaf.trivial X) k)).hom U
                (tmulSection L_d (tensorPowLeft L_d (InvertibleSheaf.trivial X) k) U xU yk)))) := by
      rw [tensorPowLeftSection_succ]; rfl
    rw [happ_succ, tensorProductObjIso_hom_app_tmulSection]
    let zk : Γ(L.gradedSymmetricAlgebra.obj.X (k • d), U) :=
      (tensorPowLeftUnitHomGrade L d k).app U yk
    have hμ_nat := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U)
        (𝟙 (L.gradedSymmetricAlgebra.obj.X d)) (tensorPowLeftUnitHomGrade L d k))
      (xU ⊗ₜ yk)
    have hμ_eq : Scheme.Modules.Hom.app
          (L.gradedSymmetricAlgebra.obj.toMon.mul d (k • d) :
            L.gradedSymmetricAlgebra.obj.X d ⊗ L.gradedSymmetricAlgebra.obj.X (k • d) ⟶
              L.gradedSymmetricAlgebra.obj.X (d + k • d)) U
          (((𝟙 (L.gradedSymmetricAlgebra.obj.X d)) ⊗ₘ
            tensorPowLeftUnitHomGrade L d k).app U
              (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _ (xU ⊗ₜ yk))) =
        GradedMonoid.GMul.mul (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) xU zk := by
      rw [CommMon.sections_gMul_def]
      exact congrArg (Scheme.Modules.Hom.app (L.gradedSymmetricAlgebra.obj.toMon.mul d (k • d)) U)
        (hμ_nat.symm.trans rfl)
    rw [hμ_eq, CommMon.restrictGradedSections_of, DirectSum.of_mul_of]
    have hdeg : d + k • d = (k + 1) • d := (add_comm d (k • d)).trans (succ_nsmul d k).symm
    refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext hdeg.symm ?_)
    have hheq : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (w : Γ(L.gradedSymmetricAlgebra.obj.X m₁, U)),
        HEq (Scheme.Modules.Hom.app
          (eqToHom (congrArg L.gradedSymmetricAlgebra.obj.X hm)) U w) w := by
      rintro m₁ _ rfl w
      exact HEq.rfl
    exact hheq _ _ hdeg _

private theorem homogeneousLocalizationAwayToSections_injective [CompactSpace X]
    (L : InvertibleSheaf X) {d : ℕ} {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d) :
    Function.Injective (homogeneousLocalizationAwayToSections L ht) := by
  let Ut := L.homogeneousNonvanishingLocus d t
  intro z₁ z₂ hz
  rw [← sub_eq_zero] at hz ⊢
  rw [← map_sub] at hz
  obtain ⟨k, a, ha, hza⟩ :=
    HomogeneousLocalization.Away.mk_surjective L.globalSectionRingGrading ht (z₁ - z₂)
  rw [← hza] at hz ⊢
  rw [homogeneousLocalizationAwayToSections_mk] at hz
  have ha_res : L.gradedSymmetricAlgebra.obj.restrictGradedSections Ut.leTop a = 0 := by
    rw [← L.homogeneousSectionRatio_smul_pow ht k ha, hz, zero_smul]
  obtain ⟨ak, rfl⟩ := DirectSum.mem_summand.mp ha
  have hak_res : (L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf.map Ut.leTop.op ak = 0 := by
    have h1 := congrArg (· (k • d)) ha_res
    rwa [CommMon.restrictGradedSections_of, DirectSum.zero_apply,
      DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, Ut))] at h1
  obtain ⟨t₀, rfl⟩ := DirectSum.mem_summand.mp ht
  have ht₀_eq : DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀ d = t₀ :=
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀
  have hUt_eq : Ut = (L.gradedSymmetricAlgebra.obj.X d).nonvanishingLocus t₀ := by
    dsimp only [Ut]
    rw [homogeneousNonvanishingLocus_def, ht₀_eq]
  have hchart (x : X) : ∃ W : X.affineOpens, x ∈ W.1 ∧
      ∃ (T : X.Opens) (_ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over T) PUnit ≅
        (L.gradedSymmetricAlgebra.obj.X d).over T), W.1 ≤ T := by
    obtain ⟨T, tr, hxT⟩ :=
      Scheme.Modules.exists_mem_trivialization (L.gradedSymmetricAlgebra.obj.X d) x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWT⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
    exact ⟨⟨W, hW⟩, hxW, T, tr, hWT⟩
  choose W hxW T tr hWT using hchart
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((W x).1 : Set X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hex_r (i : F) : ∃ r : ℕ,
      L.gradedSymmetricAlgebra.obj.restrictGradedSections (W i.1).1.leTop
        ((DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀) ^ r *
          DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) (k • d) ak) = 0 := by
    let Wi := (W i.1).1
    let ei : Γ(L.gradedSymmetricAlgebra.obj.X d, Wi) :=
      (L.gradedSymmetricAlgebra.obj.X d).presheaf.map (homOfLE (hWT i.1)).op
        (Scheme.Modules.trivializationGenerator (L.gradedSymmetricAlgebra.obj.X d) (tr i.1))
    let fi : Γ(X, Wi) :=
      Scheme.Modules.trivializationCoordinate (L.gradedSymmetricAlgebra.obj.X d) (tr i.1)
        (homOfLE (hWT i.1)) ((L.gradedSymmetricAlgebra.obj.X d).presheaf.map Wi.leTop.op t₀)
    have ht_fi : (L.gradedSymmetricAlgebra.obj.X d).presheaf.map Wi.leTop.op t₀ = fi • ei :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator _ (tr i.1)
        (homOfLE (hWT i.1)) _
    have hbasic : X.basicOpen fi = Wi ⊓ Ut := by
      rw [hUt_eq, ← Scheme.Modules.nonvanishingLocus_eq_basicOpen (tr i.1) (homOfLE (hWT i.1)),
        Scheme.Modules.nonvanishingLocus_map]
    have hvan : (L.gradedSymmetricAlgebra.obj.X (k • d)).basicOpenRestrict fi
        ((L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf.map Wi.leTop.op ak) = 0 := by
      rw [Scheme.Modules.basicOpenRestrict_apply,
        ← Functor.map_comp_apply (L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf, ← op_comp,
        Subsingleton.elim (homOfLE (X.basicOpen_le fi) ≫ Wi.leTop)
          (homOfLE (hbasic.le.trans inf_le_right) ≫ Ut.leTop),
        op_comp, Functor.map_comp_apply, hak_res, map_zero]
    have : (L.gradedSymmetricAlgebra.obj.X (k • d)).IsQuasicoherent := inferInstance
    obtain ⟨r, hr⟩ :=
      (L.gradedSymmetricAlgebra.obj.X (k • d)).exists_pow_smul_eq_zero_of_isCompact
        (W i.1).2.isCompact fi
        ((L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf.map Wi.leTop.op ak) hvan
    refine ⟨r, ?_⟩
    rw [map_mul, map_pow, CommMon.restrictGradedSections_of, CommMon.restrictGradedSections_of,
      ht_fi, DirectSum.of_smul, smul_pow, smul_mul_assoc, mul_comm, ← smul_mul_assoc,
      ← DirectSum.of_smul, hr, map_zero, zero_mul]
  choose r_i hr_i using hex_r
  let r : ℕ := Finset.univ.sup r_i
  have hprod_zero : (DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀) ^ r *
      DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) (k • d) ak = 0 := by
    refine DFinsupp.ext fun n ↦ ?_
    rw [DirectSum.zero_apply]
    refine TopCat.Presheaf.section_ext
      (⟨(L.gradedSymmetricAlgebra.obj.X n).presheaf,
        (L.gradedSymmetricAlgebra.obj.X n).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      ⊤ _ 0 fun x _ ↦ ?_
    obtain ⟨w, hwF, hxw⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    let idx : F := ⟨w, hwF⟩
    have hle : r_i idx ≤ r := Finset.le_sup (Finset.mem_univ idx)
    have hres_idx : L.gradedSymmetricAlgebra.obj.restrictGradedSections (W idx.1).1.leTop
        ((DirectSum.of _ d t₀) ^ r * DirectSum.of _ (k • d) ak) = 0 := by
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, hr_i idx, mul_zero]
    have hn_idx := congrArg (· n) hres_idx
    rw [CommMon.restrictGradedSections_apply, DirectSum.zero_apply] at hn_idx
    rw [map_zero,
      ← TopCat.Presheaf.germ_res_apply (L.gradedSymmetricAlgebra.obj.X n).presheaf
        (W idx.1).1.leTop x hxw _,
      hn_idx, map_zero]
  apply HomogeneousLocalization.val_injective (Submonoid.powers _)
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    ← Localization.mk_zero 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨⟨(DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀) ^ r,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) r⟩, ?_⟩
  change (DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀) ^ r *
      ((1 : L.globalSectionRing) *
        DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) (k • d) ak) =
    (DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀) ^ r *
      ((DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d t₀) ^ k * 0)
  rw [one_mul, mul_zero, mul_zero, hprod_zero]

private theorem homogeneousLocalizationAwayToSections_surjective
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d) :
    Function.Surjective (homogeneousLocalizationAwayToSections L ht) := by
  let Ut := L.homogeneousNonvanishingLocus d t
  intro g
  let L_d : InvertibleSheaf X := ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
  let O_X : InvertibleSheaf X := InvertibleSheaf.trivial X
  let oneTriv : Γ(O_X.obj, Ut) := (InvertibleSheaf.trivialObjIsoUnit X).inv.app Ut (1 : Γ(X, Ut))
  let g_mod : Γ(O_X.obj, L_d.obj.nonvanishingLocus (t d)) := g • oneTriv
  obtain ⟨k, _, u, hu_res, -⟩ :=
    exists_tensorPowLeftSection_nonvanishingLocus_eq L_d O_X (t d) g_mod
  let u' : Γ(L.gradedSymmetricAlgebra.obj.X (k • d), ⊤) :=
    (tensorPowLeftUnitHomGrade L d k).app ⊤ u
  let a : L.globalSectionRing :=
    DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) (k • d) u'
  have ha : a ∈ L.globalSectionRingGrading (k • d) :=
    L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading (k • d) u'
  refine ⟨HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k a ha, ?_⟩
  rw [homogeneousLocalizationAwayToSections_mk]
  symm
  apply L.eq_homogeneousSectionRatio_of_smul_pow_eq ht ha
  have hu'_res : (L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf.map Ut.leTop.op u' =
      g • (tensorPowLeftUnitHomGrade L d k).app Ut
        (tensorPowLeftSection L_d O_X k Ut
          (L_d.obj.presheaf.map Ut.leTop.op (t d)) oneTriv) := by
    dsimp only [u']
    have hnat := NatTrans.naturality_apply (tensorPowLeftUnitHomGrade L d k).mapPresheaf
      Ut.leTop.op u
    refine hnat.symm.trans ?_
    have hu_res' : (tensorPowLeft L_d O_X k).obj.presheaf.map Ut.leTop.op u =
        tensorPowLeftSection L_d O_X k Ut (L_d.obj.presheaf.map Ut.leTop.op (t d)) (g • oneTriv) :=
      hu_res
    change (tensorPowLeftUnitHomGrade L d k).app Ut
      ((tensorPowLeft L_d O_X k).obj.presheaf.map Ut.leTop.op u) = _
    rw [hu_res', tensorPowLeftSection_smul_right, Scheme.Modules.Hom.app_smul]
  dsimp only [a]
  rw [CommMon.restrictGradedSections_of, hu'_res, DirectSum.of_smul,
    of_tensorPowLeftUnitHomGrade_app L d ht k Ut]

/-- **Homogeneous localization of the global section ring (`thm:lb-section-ring-localization`(a) at
arbitrary degree `d`)**: on a quasi-compact and quasi-separated scheme `X`, for any `d : ℕ` and
homogeneous global section `t ∈ L.globalSectionRingGrading d`,
`homogeneousLocalizationAwayToSections L ht` is a ring isomorphism
$R(X, \mathcal{L})_{(t)} \simeq+* \Gamma(X_t, \mathcal{O}_X)$. -/
noncomputable def homogeneousLocalizationAwayRingEquiv [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d) :
    HomogeneousLocalization.Away L.globalSectionRingGrading t ≃+*
      Γ(X, L.homogeneousNonvanishingLocus d t) :=
  RingEquiv.ofBijective (homogeneousLocalizationAwayToSections L ht)
    ⟨homogeneousLocalizationAwayToSections_injective L ht,
      homogeneousLocalizationAwayToSections_surjective L ht⟩

/-- Definitional expansion of `homogeneousLocalizationAwayRingEquiv` on elements. -/
theorem homogeneousLocalizationAwayRingEquiv_apply [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d)
    (z : HomogeneousLocalization.Away L.globalSectionRingGrading t) :
    homogeneousLocalizationAwayRingEquiv L ht z =
      homogeneousLocalizationAwayToSections L ht z :=
  RingEquiv.ofBijective_apply _ _ z

/-- On homogeneous fractions `a / t^k`, `homogeneousLocalizationAwayRingEquiv` evaluates to
`homogeneousSectionRatio`. -/
@[simp, grind =]
theorem homogeneousLocalizationAwayRingEquiv_mk [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {d : ℕ} {t : L.globalSectionRing}
    (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ) (a : L.globalSectionRing)
    (ha : a ∈ L.globalSectionRingGrading (k • d)) :
    homogeneousLocalizationAwayRingEquiv L ht
        (HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k a ha) =
      L.homogeneousSectionRatio ht k ha := by
  rw [homogeneousLocalizationAwayRingEquiv_apply, homogeneousLocalizationAwayToSections_mk]

/-- **Homogeneous localization of the global section ring at a degree-one section
(`thm:lb-section-ring-localization`(a))**: on a quasi-compact and quasi-separated scheme `X`, for
any global section `s ∈ Γ(L.obj, ⊤)` with degree-one image `s̃ = L.toGlobalDegreeOneSection s`,
sending `a / s̃^k ↦ q_{a,s}` defines a ring isomorphism
$\Psi_{\mathcal{L}, s} : R(X, \mathcal{L})_{(\tilde{s})} \simeq+* \Gamma(X_s, \mathcal{O}_X)$. -/
@[expose]
noncomputable def sectionLocalizationRingEquiv [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    HomogeneousLocalization.Away L.globalSectionRingGrading (L.toGlobalDegreeOneSection s) ≃+*
      Γ(X, L.obj.nonvanishingLocus s) :=
  (homogeneousLocalizationAwayRingEquiv L (L.toGlobalDegreeOneSection_mem_grade_one s)).trans
    (X.presheaf.mapIso
      (eqToIso (L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm).op
      ).commRingCatIsoToRingEquiv

/-- On homogeneous fractions `a / s̃^k`, `sectionLocalizationRingEquiv` evaluates to
`sectionPowerRatio L s k ha`. -/
theorem sectionLocalizationRingEquiv_mk [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (k : ℕ) (a : L.globalSectionRing)
    (ha : a ∈ L.globalSectionRingGrading (k • (1 : ℕ))) :
    L.sectionLocalizationRingEquiv s
        (HomogeneousLocalization.Away.mk L.globalSectionRingGrading
          (L.toGlobalDegreeOneSection_mem_grade_one s) k a ha) =
      sectionPowerRatio L s k (show a ∈ L.globalSectionRingGrading k by
        have h : k • (1 : ℕ) = k := nsmul_one k; exact h ▸ ha) := by
  refine L.eq_sectionPowerRatio_of_smul_pow_eq s
    (show a ∈ L.globalSectionRingGrading k by
      have h : k • (1 : ℕ) = k := nsmul_one k; exact h ▸ ha) ?_
  have h1 := L.homogeneousSectionRatio_smul_pow (L.toGlobalDegreeOneSection_mem_grade_one s) k ha
  have heqU := L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s
  dsimp only [sectionLocalizationRingEquiv]
  rw [RingEquiv.trans_apply, homogeneousLocalizationAwayRingEquiv_mk]
  have hcast : ∀ {U₁ U₂ : X.Opens} (hU : U₁ = U₂) (q : Γ(X, U₁)),
      ((X.presheaf.mapIso (eqToIso hU.symm).op).commRingCatIsoToRingEquiv q) •
        (L.gradedSymmetricAlgebra.obj.restrictGradedSections U₂.leTop
          (L.toGlobalDegreeOneSection s)) ^ k =
      L.gradedSymmetricAlgebra.obj.restrictGradedSections (homOfLE hU.ge)
        (q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections U₁.leTop
          (L.toGlobalDegreeOneSection s)) ^ k) := by
    rintro U₁ _ rfl q
    change (X.presheaf.map (𝟙 (op U₁)) q) • _ =
      L.gradedSymmetricAlgebra.obj.restrictGradedSections (𝟙 U₁) (q • _)
    rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
      CommMon.restrictGradedSections_id, RingHom.id_apply]
  rw [hcast heqU, h1, ← RingHom.comp_apply, ← CommMon.restrictGradedSections_comp,
    Subsingleton.elim (homOfLE heqU.ge ≫ _) (L.obj.nonvanishingLocus s).leTop]

end HomogeneousLocalizationIso

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
