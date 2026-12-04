module

public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Basic
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Trivialization

/-!
# Homogeneous Nonvanishing Loci and Unique Local Section Ratios

Let $X$ be a scheme and let $\mathcal{L}$ be an invertible $\mathcal{O}_X$-module with global
graded section ring
$R(X, \mathcal{L}) = \bigoplus_{n \ge 0} \Gamma(X, \mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L}))$.

This module establishes the nonvanishing-locus and unique local ratio foundations for
Theorem:

* for any homogeneous global section $t \in R(X, \mathcal{L})_d$ of degree $d \ge 0$, its
  nonvanishing locus $X_t \subseteq X$ (`InvertibleSheaf.homogeneousNonvanishingLocus`) satisfies
  $X_{\tilde{s}} = X_s$ at degree one and $X_{t_1 t_2} = X_{t_1} \cap X_{t_2}$;
* every homogeneous global section $a \in R(X, \mathcal{L})_{k d}$ restricts on $X_t$ to a unique
  regular-function multiple $a|_{X_t} = q \cdot (t|_{X_t})^k$
  (`InvertibleSheaf.existsUnique_restrict_eq_smul_pow_of_mem_grade`,
  `InvertibleSheaf.homogeneousSectionRatio`), and this ratio depends only on the homogeneous
  fraction $a / t^k \in R(X, \mathcal{L})_{(t)}$
  (`InvertibleSheaf.homogeneousSectionRatio_eq_of_mk_eq`);
* specializing to degree one ($t = \tilde{s}$ for $s \in \Gamma(X, \mathcal{L})$) gives the unique
  local section ratio $q_{a,s} \in \Gamma(X_s, \mathcal{O}_X)$ satisfying
  $a|_{X_s} = q_{a,s} \cdot (\tilde{s}|_{X_s})^k$
  (`InvertibleSheaf.existsUnique_restrict_eq_smul_pow`, `InvertibleSheaf.sectionPowerRatio`).

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousNonvanishingLocus`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousNonvanishingLocus_def`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousNonvanishingLocus_zero`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousNonvanishingLocus_toGlobalDegreeOneSection`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousNonvanishingLocus_mul`: nonvanishing loci of
  homogeneous global sections and their multiplicativity.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.existsUnique_restrict_eq_smul_pow_of_mem_grade`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousSectionRatio`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousSectionRatio_smul_pow`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_homogeneousSectionRatio_of_smul_pow_eq`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousSectionRatio_zero`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.homogeneousSectionRatio_eq_of_mk_eq`: unique regular
  quotient functions on $X_t$ and invariance under fraction equivalence.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.existsUnique_restrict_eq_smul_pow`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionPowerRatio`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionPowerRatio_smul_pow`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_sectionPowerRatio_of_smul_pow_eq`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionPowerRatio_zero`: degree-one specialization for
  global sections $s \in \Gamma(X, \mathcal{L})$.
-/

public section

open CategoryTheory Opposite DirectSum

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

/-! ### Homogeneous nonvanishing loci and unique local section ratios -/

section Ratios

variable {X : Scheme.{u}}

/-- The nonvanishing locus $X_t \subseteq X$ of the degree-`d` component `t d` of an element
`t : L.globalSectionRing`. -/
@[expose]
noncomputable def homogeneousNonvanishingLocus (L : InvertibleSheaf X) (d : ℕ)
    (t : L.globalSectionRing) : X.Opens :=
  (L.gradedSymmetricAlgebra.obj.X d).nonvanishingLocus (t d)

/-- Definitional expansion of `InvertibleSheaf.homogeneousNonvanishingLocus`. -/
theorem homogeneousNonvanishingLocus_def (L : InvertibleSheaf X) (d : ℕ)
    (t : L.globalSectionRing) :
    L.homogeneousNonvanishingLocus d t =
      (L.gradedSymmetricAlgebra.obj.X d).nonvanishingLocus (t d) := rfl

/-- The homogeneous nonvanishing locus of `0` in any degree `d` is `⊥`. -/
@[simp, grind =]
theorem homogeneousNonvanishingLocus_zero (L : InvertibleSheaf X) (d : ℕ) :
    L.homogeneousNonvanishingLocus d 0 = ⊥ := by
  rw [homogeneousNonvanishingLocus_def, DirectSum.zero_apply]
  exact Scheme.Modules.nonvanishingLocus_zero ⊤

/-- For a global section `s ∈ Γ(L.obj, ⊤)`, the homogeneous nonvanishing locus of its degree-one
image `L.toGlobalDegreeOneSection s` equals `L.obj.nonvanishingLocus s`. -/
theorem homogeneousNonvanishingLocus_toGlobalDegreeOneSection (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    L.homogeneousNonvanishingLocus 1 (L.toGlobalDegreeOneSection s) =
      L.obj.nonvanishingLocus s := by
  rw [homogeneousNonvanishingLocus_def, toGlobalDegreeOneSection_apply, toDegreeOneSection_apply,
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤))]
  exact Scheme.Modules.nonvanishingLocus_hom_app L.degreeOneComponentIso s

/-- The nonvanishing locus of the product of two homogeneous global sections `t₁ ∈ R_{d₁}` and
`t₂ ∈ R_{d₂}` is the intersection `X_{t₁} ⊓ X_{t₂}`. -/
theorem homogeneousNonvanishingLocus_mul (L : InvertibleSheaf X) {d₁ d₂ : ℕ}
    {t₁ t₂ : L.globalSectionRing} (ht₁ : t₁ ∈ L.globalSectionRingGrading d₁)
    (ht₂ : t₂ ∈ L.globalSectionRingGrading d₂) :
    L.homogeneousNonvanishingLocus (d₁ + d₂) (t₁ * t₂) =
      L.homogeneousNonvanishingLocus d₁ t₁ ⊓ L.homogeneousNonvanishingLocus d₂ t₂ := by
  obtain ⟨x₁, rfl⟩ := DirectSum.mem_summand.mp ht₁
  obtain ⟨x₂, rfl⟩ := DirectSum.mem_summand.mp ht₂
  rw [homogeneousNonvanishingLocus_def, homogeneousNonvanishingLocus_def,
    homogeneousNonvanishingLocus_def, DirectSum.of_mul_of,
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)),
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)),
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤))]
  exact L.nonvanishingLocus_gMul_gradedSectionRing ⊤ x₁ x₂

/-- Over `X_t = L.homogeneousNonvanishingLocus d t`, for any `k : ℕ` and any homogeneous element
`a ∈ L.globalSectionRingGrading (k • d)`, there exists a unique regular function
`q ∈ Γ(X, X_t)` such that `a|_{X_t} = q • (t|_{X_t}) ^ k` in `L.gradedSectionRing X_t`. -/
theorem existsUnique_restrict_eq_smul_pow_of_mem_grade (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ)
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading (k • d)) :
    ∃! q : Γ(X, L.homogeneousNonvanishingLocus d t),
      L.gradedSymmetricAlgebra.obj.restrictGradedSections
          (L.homogeneousNonvanishingLocus d t).leTop a =
        q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections
          (L.homogeneousNonvanishingLocus d t).leTop t) ^ k := by
  let Ut := L.homogeneousNonvanishingLocus d t
  let t_res : L.gradedSectionRing Ut :=
    L.gradedSymmetricAlgebra.obj.restrictGradedSections Ut.leTop t
  have ht_res : t_res ∈ L.gradedSectionRingGrading Ut d := by
    dsimp only [t_res]
    rw [← CommMon.restrictGradedSectionsGradedHom_apply, gradedSectionRingGrading_def]
    exact (L.gradedSymmetricAlgebra.obj.restrictGradedSectionsGradedHom Ut.leTop).map_mem ht
  obtain ⟨tk, htk_pow, htk_nv⟩ :=
    L.nonvanishingLocus_pow_of_mem_gradedSectionRingGrading Ut ht_res k
  have htk_eq_Ut : (L.gradedSymmetricAlgebra.obj.X (k • d)).nonvanishingLocus tk = Ut := by
    rw [htk_nv]
    split_ifs with hk0
    · rfl
    · dsimp only [t_res]
      rw [CommMon.restrictGradedSections_apply, Scheme.Modules.nonvanishingLocus_map]
      exact inf_idem _
  have hbij : Function.Bijective fun q : Γ(X, Ut) ↦ q • tk := by
    have h := (Scheme.Modules.le_nonvanishingLocus_iff tk (𝟙 Ut)).mp htk_eq_Ut.symm.le Ut (𝟙 Ut)
    have hmap : ∀ r : Γ(X, Ut),
        r • (L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf.map (𝟙 Ut ≫ 𝟙 Ut).op tk =
          r • tk := fun r ↦ by
      rw [Category.comp_id, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    exact (funext hmap) ▸ h
  obtain ⟨ak, rfl⟩ := DirectSum.mem_summand.mp ha
  let ak_res : Γ(L.gradedSymmetricAlgebra.obj.X (k • d), Ut) :=
    (L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf.map Ut.leTop.op ak
  obtain ⟨q, hq⟩ := hbij.2 ak_res
  have hq'0 : q • tk = ak_res := hq
  refine ⟨q, ?_, fun q' hq' ↦ hbij.1 ?_⟩
  · change L.gradedSymmetricAlgebra.obj.restrictGradedSections Ut.leTop
        (DirectSum.of _ (k • d) ak) = q • t_res ^ k
    rw [CommMon.restrictGradedSections_of, htk_pow, ← DirectSum.of_smul, hq'0]
  · have h1 := congrArg (· (k • d)) hq'
    change L.gradedSymmetricAlgebra.obj.restrictGradedSections Ut.leTop
        (DirectSum.of _ (k • d) ak) (k • d) = (q' • t_res ^ k) (k • d) at h1
    rw [CommMon.restrictGradedSections_of, htk_pow, ← DirectSum.of_smul,
      DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, Ut)),
      DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, Ut))] at h1
    exact h1.symm.trans hq'0.symm

/-- On `X_t`, multiplication by `(t|_{X_t}) ^ k` on regular functions `q • (t|_{X_t}) ^ k` is
injective for every `k : ℕ`. -/
private lemma smul_restrict_pow_injective (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ)
    {q₁ q₂ : Γ(X, L.homogeneousNonvanishingLocus d t)}
    (h : q₁ • (L.gradedSymmetricAlgebra.obj.restrictGradedSections
            (L.homogeneousNonvanishingLocus d t).leTop t) ^ k =
          q₂ • (L.gradedSymmetricAlgebra.obj.restrictGradedSections
            (L.homogeneousNonvanishingLocus d t).leTop t) ^ k) :
    q₁ = q₂ := by
  let Ut := L.homogeneousNonvanishingLocus d t
  let t_res : L.gradedSectionRing Ut :=
    L.gradedSymmetricAlgebra.obj.restrictGradedSections Ut.leTop t
  have ht_res : t_res ∈ L.gradedSectionRingGrading Ut d := by
    dsimp only [t_res]
    rw [← CommMon.restrictGradedSectionsGradedHom_apply, gradedSectionRingGrading_def]
    exact (L.gradedSymmetricAlgebra.obj.restrictGradedSectionsGradedHom Ut.leTop).map_mem ht
  obtain ⟨tk, htk_pow, htk_nv⟩ :=
    L.nonvanishingLocus_pow_of_mem_gradedSectionRingGrading Ut ht_res k
  have htk_eq_Ut : (L.gradedSymmetricAlgebra.obj.X (k • d)).nonvanishingLocus tk = Ut := by
    rw [htk_nv]
    split_ifs with hk0
    · rfl
    · dsimp only [t_res]
      rw [CommMon.restrictGradedSections_apply, Scheme.Modules.nonvanishingLocus_map]
      exact inf_idem _
  have hinj : Function.Injective fun q : Γ(X, Ut) ↦ q • tk := by
    have hb := (Scheme.Modules.le_nonvanishingLocus_iff tk (𝟙 Ut)).mp htk_eq_Ut.symm.le Ut (𝟙 Ut)
    have hmap : ∀ r : Γ(X, Ut),
        r • (L.gradedSymmetricAlgebra.obj.X (k • d)).presheaf.map (𝟙 Ut ≫ 𝟙 Ut).op tk =
          r • tk := fun r ↦ by
      rw [Category.comp_id, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    exact ((funext hmap) ▸ hb).1
  have hcomp := congrArg (· (k • d)) h
  change (q₁ • t_res ^ k) (k • d) = (q₂ • t_res ^ k) (k • d) at hcomp
  rw [htk_pow, ← DirectSum.of_smul, ← DirectSum.of_smul,
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, Ut)),
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, Ut))] at hcomp
  exact hinj hcomp

/-- The unique regular function `q ∈ Γ(X, X_t)` satisfying `a|_{X_t} = q • (t|_{X_t}) ^ k` for
`t ∈ R(X, L)_d` and `a ∈ R(X, L)_{k • d}`. -/
@[expose]
noncomputable def homogeneousSectionRatio (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ)
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading (k • d)) :
    Γ(X, L.homogeneousNonvanishingLocus d t) :=
  (L.existsUnique_restrict_eq_smul_pow_of_mem_grade ht k ha).choose

/-- Defining identity of `homogeneousSectionRatio`: `a|_{X_t} = q • (t|_{X_t}) ^ k`. -/
theorem homogeneousSectionRatio_smul_pow (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ)
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading (k • d)) :
    (L.homogeneousSectionRatio ht k ha) •
        (L.gradedSymmetricAlgebra.obj.restrictGradedSections
          (L.homogeneousNonvanishingLocus d t).leTop t) ^ k =
      L.gradedSymmetricAlgebra.obj.restrictGradedSections
        (L.homogeneousNonvanishingLocus d t).leTop a :=
  (L.existsUnique_restrict_eq_smul_pow_of_mem_grade ht k ha).choose_spec.1.symm

/-- Uniqueness of `homogeneousSectionRatio`. -/
theorem eq_homogeneousSectionRatio_of_smul_pow_eq (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) {k : ℕ}
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading (k • d))
    {q : Γ(X, L.homogeneousNonvanishingLocus d t)}
    (hq : L.gradedSymmetricAlgebra.obj.restrictGradedSections
        (L.homogeneousNonvanishingLocus d t).leTop a =
      q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections
        (L.homogeneousNonvanishingLocus d t).leTop t) ^ k) :
    q = L.homogeneousSectionRatio ht k ha :=
  (L.existsUnique_restrict_eq_smul_pow_of_mem_grade ht k ha).choose_spec.2 q hq

/-- The homogeneous section ratio of `0` over `X_t` is `0`. -/
@[simp, grind =]
theorem homogeneousSectionRatio_zero (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) (k : ℕ) :
    L.homogeneousSectionRatio ht k (Submodule.zero_mem _) = 0 :=
  (L.eq_homogeneousSectionRatio_of_smul_pow_eq ht (Submodule.zero_mem _)
    (by rw [map_zero, zero_smul])).symm

/-- Two homogeneous fractions `a₁ / t^{k₁}` and `a₂ / t^{k₂}` that are equal in
`HomogeneousLocalization.Away L.globalSectionRingGrading t` have equal section ratios on `X_t`. -/
theorem homogeneousSectionRatio_eq_of_mk_eq (L : InvertibleSheaf X) {d : ℕ}
    {t : L.globalSectionRing} (ht : t ∈ L.globalSectionRingGrading d) {k₁ k₂ : ℕ}
    {a₁ a₂ : L.globalSectionRing}
    (ha₁ : a₁ ∈ L.globalSectionRingGrading (k₁ • d))
    (ha₂ : a₂ ∈ L.globalSectionRingGrading (k₂ • d))
    (heq : HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k₁ a₁ ha₁ =
      HomogeneousLocalization.Away.mk L.globalSectionRingGrading ht k₂ a₂ ha₂) :
    L.homogeneousSectionRatio ht k₁ ha₁ = L.homogeneousSectionRatio ht k₂ ha₂ := by
  let Ut := L.homogeneousNonvanishingLocus d t
  let res := L.gradedSymmetricAlgebra.obj.restrictGradedSections Ut.leTop
  have hval := congrArg HomogeneousLocalization.val heq
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk] at hval
  change Localization.mk a₁ ⟨t ^ k₁, Submonoid.pow_mem _ (Submonoid.mem_powers t) k₁⟩ =
    Localization.mk a₂ ⟨t ^ k₂, Submonoid.pow_mem _ (Submonoid.mem_powers t) k₂⟩ at hval
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hval
  have hres := congrArg res hm
  simp only [map_mul, map_pow] at hres
  let q₁ := L.homogeneousSectionRatio ht k₁ ha₁
  let q₂ := L.homogeneousSectionRatio ht k₂ ha₂
  have hq₁ : q₁ • res t ^ k₁ = res a₁ := L.homogeneousSectionRatio_smul_pow ht k₁ ha₁
  have hq₂ : q₂ • res t ^ k₂ = res a₂ := L.homogeneousSectionRatio_smul_pow ht k₂ ha₂
  have hlhs : res t ^ m * (res t ^ k₂ * res a₁) = q₁ • res t ^ (m + (k₂ + k₁)) := by
    rw [← hq₁, mul_smul_comm, mul_smul_comm, ← pow_add, ← pow_add]
  have hrhs : res t ^ m * (res t ^ k₁ * res a₂) = q₂ • res t ^ (m + (k₂ + k₁)) := by
    rw [← hq₂, mul_smul_comm, mul_smul_comm, ← pow_add, ← pow_add, add_comm k₁ k₂]
  rw [hlhs, hrhs] at hres
  exact L.smul_restrict_pow_injective ht (m + (k₂ + k₁)) hres

/-- Degree-one specialization (`thm:lb-section-ring-localization`(a)): for `s ∈ Γ(L.obj, ⊤)`,
`k : ℕ`, and `a ∈ L.globalSectionRingGrading k`, there exists a unique regular function
`q ∈ Γ(X, L.obj.nonvanishingLocus s)` such that `a|_{X_s} = q • (s̃|_{X_s}) ^ k`. -/
theorem existsUnique_restrict_eq_smul_pow (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (k : ℕ)
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading k) :
    ∃! q : Γ(X, L.obj.nonvanishingLocus s),
      L.gradedSymmetricAlgebra.obj.restrictGradedSections (L.obj.nonvanishingLocus s).leTop a =
        q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections
          (L.obj.nonvanishingLocus s).leTop (L.toGlobalDegreeOneSection s)) ^ k := by
  let Us := L.obj.nonvanishingLocus s
  obtain ⟨sk, hsk_pow, hsk_nv⟩ := L.exists_pow_toDegreeOneSection Us
    (L.obj.presheaf.map Us.leTop.op s) k
  have hsk_eq_Us : (L.gradedSymmetricAlgebra.obj.X k).nonvanishingLocus sk = Us := by
    rw [hsk_nv]
    split_ifs with hk0
    · rfl
    · rw [Scheme.Modules.nonvanishingLocus_map]
      exact inf_idem _
  have hbij : Function.Bijective fun q : Γ(X, Us) ↦ q • sk := by
    have h := (Scheme.Modules.le_nonvanishingLocus_iff sk (𝟙 Us)).mp hsk_eq_Us.symm.le Us (𝟙 Us)
    have hmap : ∀ r : Γ(X, Us),
        r • (L.gradedSymmetricAlgebra.obj.X k).presheaf.map (𝟙 Us ≫ 𝟙 Us).op sk =
          r • sk := fun r ↦ by
      rw [Category.comp_id, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    exact (funext hmap) ▸ h
  have hres_s : L.gradedSymmetricAlgebra.obj.restrictGradedSections Us.leTop
      (L.toGlobalDegreeOneSection s) = L.toDegreeOneSection Us (L.obj.presheaf.map Us.leTop.op s) :=
    L.restrictGradedSections_toDegreeOneSection Us.leTop s
  obtain ⟨ak, rfl⟩ := DirectSum.mem_summand.mp ha
  obtain ⟨q, hq⟩ := hbij.2 ((L.gradedSymmetricAlgebra.obj.X k).presheaf.map Us.leTop.op ak)
  have hq'0 : q • sk = (L.gradedSymmetricAlgebra.obj.X k).presheaf.map Us.leTop.op ak := hq
  refine ⟨q, ?_, fun q' hq' ↦ hbij.1 ?_⟩
  · change L.gradedSymmetricAlgebra.obj.restrictGradedSections Us.leTop (DirectSum.of _ k ak) =
      q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections Us.leTop
        (L.toGlobalDegreeOneSection s)) ^ k
    rw [CommMon.restrictGradedSections_of, hres_s, hsk_pow, ← DirectSum.of_smul, hq'0]
  · have h1 := congrArg (· k) hq'
    change L.gradedSymmetricAlgebra.obj.restrictGradedSections Us.leTop (DirectSum.of _ k ak) k =
      (q' • (L.gradedSymmetricAlgebra.obj.restrictGradedSections Us.leTop
        (L.toGlobalDegreeOneSection s)) ^ k) k at h1
    rw [CommMon.restrictGradedSections_of, hres_s, hsk_pow, ← DirectSum.of_smul,
      DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, Us)),
      DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, Us))] at h1
    exact h1.symm.trans hq'0.symm

/-- The unique regular function $q_{a,s} \in \Gamma(X_s, \mathcal{O}_X)$ satisfying
$a|_{X_s} = q_{a,s} \cdot (\tilde{s}|_{X_s})^k$ for `s ∈ Γ(L.obj, ⊤)` and
`a ∈ L.globalSectionRingGrading k`. -/
@[expose]
noncomputable def sectionPowerRatio (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (k : ℕ)
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading k) :
    Γ(X, L.obj.nonvanishingLocus s) :=
  (L.existsUnique_restrict_eq_smul_pow s k ha).choose

/-- Defining identity of `InvertibleSheaf.sectionPowerRatio`. -/
theorem sectionPowerRatio_smul_pow (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (k : ℕ)
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading k) :
    (sectionPowerRatio L s k ha) •
        (L.gradedSymmetricAlgebra.obj.restrictGradedSections
          (L.obj.nonvanishingLocus s).leTop (L.toGlobalDegreeOneSection s)) ^ k =
      L.gradedSymmetricAlgebra.obj.restrictGradedSections (L.obj.nonvanishingLocus s).leTop a :=
  (L.existsUnique_restrict_eq_smul_pow s k ha).choose_spec.1.symm

/-- Uniqueness characterization of `InvertibleSheaf.sectionPowerRatio`. -/
theorem eq_sectionPowerRatio_of_smul_pow_eq (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) {k : ℕ}
    {a : L.globalSectionRing} (ha : a ∈ L.globalSectionRingGrading k)
    {q : Γ(X, L.obj.nonvanishingLocus s)}
    (hq : L.gradedSymmetricAlgebra.obj.restrictGradedSections (L.obj.nonvanishingLocus s).leTop a =
      q • (L.gradedSymmetricAlgebra.obj.restrictGradedSections
        (L.obj.nonvanishingLocus s).leTop (L.toGlobalDegreeOneSection s)) ^ k) :
    q = sectionPowerRatio L s k ha :=
  (L.existsUnique_restrict_eq_smul_pow s k ha).choose_spec.2 q hq

/-- The degree-one section power ratio of `0` over `X_s` is `0`. -/
@[simp, grind =]
theorem sectionPowerRatio_zero (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (k : ℕ) :
    L.sectionPowerRatio s k (Submodule.zero_mem _) = 0 :=
  (L.eq_sectionPowerRatio_of_smul_pow_eq s (Submodule.zero_mem _)
    (by rw [map_zero, zero_smul])).symm

end Ratios

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
