module

public import PaperLib.LinearAlgebra.Projectivization.HyperbolicQuadricExt

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Ovoids, Secant Dichotomy, and Orthogonal Sections of Hyperbolic Quadrics

This module develops quadric ovoids, secant–isotropic intersection dichotomies, and orthogonal
hyperbolic sections over arbitrary fields `K` (including characteristic `2`), building on
`PaperLib.LinearAlgebra.Projectivization.HyperbolicQuadric`:

1. **Quadric ovoids and maximal partial ovoids**:
   `Projectivization.IsQuadricOvoid`, transport under unit similitudes and `GO(Q)`, and the
   implication that in any finite-dimensional neutral quadratic space, every quadric ovoid is a
   maximal partial ovoid (`IsQuadricOvoid.isPartialOvoid`, `IsQuadricOvoid.isMaximalPartialOvoid`).
2. **Secant intersections, the one-or-all axiom, and orthogonal hyperbolic sections**:
   `Projectivization.joinLine_inter_projectiveQuadric_of_not_arePolarOrthogonal`,
   `Projectivization.one_or_all_polarOrthogonal_of_finrank_eq_two`,
   `Projectivization.sup_span_singleton_subset_projectiveQuadric_of_arePolarOrthogonal`,
   `Projectivization.isNeutral_restrict_joinLine_of_not_arePolarOrthogonal`,
   `Projectivization.exists_compl_polarOrthogonal_isometryEquiv_hyperbolicSpace`, and
   `Projectivization.isNeutral_restrict_compl_of_isTotallyIsotropic`.
3. **Concrete non-vacuity witnesses**: positive and negative witnesses for `IsQuadricOvoid` on
   `QuadraticForm.hyperbolicSpace ℚ 1`.

## Main declarations

* `Projectivization.IsQuadricOvoid`, `Projectivization.isQuadricOvoid_def`,
  `Projectivization.isQuadricOvoid_iff`, `Projectivization.IsQuadricOvoid.subset_projectiveQuadric`,
  `Projectivization.IsQuadricOvoid.image_mapEquiv_of_isSimilitudeWith`,
  `Projectivization.IsQuadricOvoid.image_goProjMap`,
  `Projectivization.IsQuadricOvoid.isPartialOvoid`,
  `Projectivization.IsQuadricOvoid.isMaximalPartialOvoid`.
* `Projectivization.joinLine_inter_projectiveQuadric_of_not_arePolarOrthogonal`,
  `Projectivization.one_or_all_polarOrthogonal_of_finrank_eq_two`,
  `Projectivization.sup_span_singleton_subset_projectiveQuadric_of_arePolarOrthogonal`,
  `Projectivization.isNeutral_restrict_joinLine_of_not_arePolarOrthogonal`,
  `Projectivization.exists_compl_polarOrthogonal_isometryEquiv_hyperbolicSpace`,
  `Projectivization.apply_add_eq_of_mem_submodule_polarOrthogonal`,
  `Projectivization.isNeutral_restrict_compl_of_isTotallyIsotropic`,
  `Projectivization.exists_totallyIsotropic_compl_isometryEquiv_hyperbolicSpace`.
* `Projectivization.exists_isQuadricOvoid_and_not_rat`.
-/

public section

open scoped LinearAlgebra.Projectivization
open QuadraticMap

namespace Projectivization

/-! ### 1. Quadric ovoids and maximal partial ovoids -/

section QuadricOvoids

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subset `O ⊆ ℙ K V` is an *ovoid* of `projectiveQuadric Q` if `O ⊆ projectiveQuadric Q` and
every generator `G` of `projectiveQuadric Q` intersects `O` in a unique point. -/
def IsQuadricOvoid (Q : QuadraticForm K V) (O : Set (ℙ K V)) : Prop :=
  O ⊆ projectiveQuadric Q ∧ ∀ G : Subspace K V, IsQuadricGenerator Q G → ∃! p : ℙ K V, p ∈ G ∧ p ∈ O

/-- Definitional unfolding of `Projectivization.IsQuadricOvoid`. -/
theorem isQuadricOvoid_def (Q : QuadraticForm K V) (O : Set (ℙ K V)) :
    IsQuadricOvoid Q O =
      (O ⊆ projectiveQuadric Q ∧
        ∀ G : Subspace K V, IsQuadricGenerator Q G → ∃! p : ℙ K V, p ∈ G ∧ p ∈ O) := by rfl

/-- Characterization of `Projectivization.IsQuadricOvoid`. -/
@[grind =]
theorem isQuadricOvoid_iff {Q : QuadraticForm K V} {O : Set (ℙ K V)} :
    IsQuadricOvoid Q O ↔
      O ⊆ projectiveQuadric Q ∧
        ∀ G : Subspace K V, IsQuadricGenerator Q G → ∃! p : ℙ K V, p ∈ G ∧ p ∈ O :=
  Iff.rfl

/-- Every ovoid of `projectiveQuadric Q` is a subset of `projectiveQuadric Q`. -/
theorem IsQuadricOvoid.subset_projectiveQuadric {Q : QuadraticForm K V} {O : Set (ℙ K V)}
    (hO : IsQuadricOvoid Q O) : O ⊆ projectiveQuadric Q :=
  hO.1

/-- Unit-multiplier linear-equivalence similitudes transport `IsQuadricOvoid`. -/
theorem IsQuadricOvoid.image_mapEquiv_of_isSimilitudeWith {W : Type*} [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} {e : V ≃ₗ[K] W} {u : Kˣ}
    (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap)
    {O : Set (ℙ K V)} (hO : IsQuadricOvoid Q₁ O) : IsQuadricOvoid Q₂ (mapEquiv e '' O) := by
  refine ⟨?_, fun G₂ hG₂ ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he p).mpr (hO.1 hp)
  · let G₁ : Subspace K V := Subspace.comap e.toLinearMap e.injective G₂
    have hmap : Subspace.map e.toLinearMap e.injective G₁ = G₂ := by
      ext q
      change q ∈ Subspace.map e.toLinearMap e.injective G₁ ↔ q ∈ G₂
      rw [Subspace.mem_map_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (Subspace.mem_comap_iff e.toLinearMap e.injective G₂).mp hp
      · intro hq
        refine ⟨(mapEquiv e).symm q, (Subspace.mem_comap_iff e.toLinearMap e.injective G₂).mpr ?_,
          (mapEquiv e).apply_symm_apply q⟩
        have hcomp : Projectivization.map e.toLinearMap e.injective ((mapEquiv e).symm q) = q :=
          (mapEquiv e).apply_symm_apply q
        rwa [hcomp]
    have hG₁ : IsQuadricGenerator Q₁ G₁ :=
      (isQuadricGenerator_map_of_isSimilitudeWith_iff he G₁).mp (hmap ▸ hG₂)
    obtain ⟨p, ⟨hpG₁, hpO⟩, huniq⟩ := hO.2 G₁ hG₁
    refine ⟨mapEquiv e p, ⟨?_, ⟨p, hpO, rfl⟩⟩, ?_⟩
    · rw [← hmap, Subspace.mem_map_iff]
      exact ⟨p, hpG₁, rfl⟩
    · rintro q ⟨hqG₂, r, hrO, rfl⟩
      have hrG₁ : r ∈ G₁ :=
        (Subspace.mem_comap_iff e.toLinearMap e.injective G₂).mpr hqG₂
      exact congrArg (mapEquiv e) (huniq r ⟨hrG₁, hrO⟩)

/-- Every element of `GO(Q)` maps an ovoid to an ovoid. -/
theorem IsQuadricOvoid.image_goProjMap {Q : QuadraticForm K V} {O : Set (ℙ K V)}
    (hO : IsQuadricOvoid Q O) (g : QuadraticMap.generalOrthogonalGroup Q) :
    IsQuadricOvoid Q (goProjMap g '' O) :=
  hO.image_mapEquiv_of_isSimilitudeWith g.2

/-- In a finite-dimensional neutral quadratic space, every ovoid is a partial ovoid. -/
theorem IsQuadricOvoid.isPartialOvoid [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hN : Q.IsNeutral) {O : Set (ℙ K V)} (hO : IsQuadricOvoid Q O) : IsPartialOvoid Q O := by
  refine ⟨hO.1, fun p hp r hr hne hpol ↦ hne ?_⟩
  have hsub := (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal (hO.1 hp) (hO.1 hr)).mpr
    hpol
  obtain ⟨G, hjoinG, hG⟩ := exists_isQuadricGenerator_le_of_subset hN hsub
  obtain ⟨q, _, huniq⟩ := hO.2 G hG
  exact (huniq p ⟨hjoinG (mem_joinLine_left p r), hp⟩).trans
    (huniq r ⟨hjoinG (mem_joinLine_right p r), hr⟩).symm

/-- In a finite-dimensional neutral quadratic space, every ovoid is a maximal partial ovoid. -/
theorem IsQuadricOvoid.isMaximalPartialOvoid [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hN : Q.IsNeutral) {O : Set (ℙ K V)} (hO : IsQuadricOvoid Q O) :
    IsMaximalPartialOvoid Q O := by
  rw [isMaximalPartialOvoid_iff_forall_mem_exists_arePolarOrthogonal]
  refine ⟨hO.isPartialOvoid hN, fun p hpQ _ ↦ ?_⟩
  have hTI : Q.IsTotallyIsotropic (Subspace.span {p}).submodule := by
    rw [Subspace.submodule_span_singleton, isTotallyIsotropic_iff]
    exact fun v hv ↦ hpQ v hv
  obtain ⟨G, hpG, hG⟩ := exists_isQuadricGenerator_le_of_isTotallyIsotropic hN hTI
  obtain ⟨r, ⟨hrG, hrO⟩, _⟩ := hO.2 G hG
  have hp_mem : p ∈ G := hpG (Subspace.subset_span {p} rfl)
  have hjoin : (joinLine p r : Set (ℙ K V)) ⊆ projectiveQuadric Q :=
    (SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨hp_mem, hrG⟩)).trans
      hG.subset_projectiveQuadric
  exact ⟨r, hrO, (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hpQ (hO.1 hrO)).mp hjoin⟩

end QuadricOvoids

/-! ### 2. Secant intersection, one-or-all property, and orthogonal sections -/

section DichotomyAndSections

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A secant line `joinLine p r` determined by non-orthogonal points `p, r ∈ projectiveQuadric Q`
intersects `projectiveQuadric Q` in precisely `{p, r}`. -/
theorem joinLine_inter_projectiveQuadric_of_not_arePolarOrthogonal {Q : QuadraticForm K V}
    {p r : ℙ K V} (hp : p ∈ projectiveQuadric Q) (hr : r ∈ projectiveQuadric Q)
    (hpr : ¬ ArePolarOrthogonal Q p r) :
    (joinLine p r : Set (ℙ K V)) ∩ projectiveQuadric Q = {p, r} := by
  ext q
  constructor
  · rintro ⟨hqJ, hqQ⟩
    induction p using ind with | h u hu =>
    induction r using ind with | h v hv =>
    induction q using ind with | h w hw =>
    have hQu : Q u = 0 := (mk_mem_projectiveQuadric_iff hu).mp hp
    have hQv : Q v = 0 := (mk_mem_projectiveQuadric_iff hv).mp hr
    have hpol : QuadraticMap.polar Q u v ≠ 0 := by
      simpa [arePolarOrthogonal_mk_iff hu hv] using hpr
    have hw_mem : w ∈ (K ∙ u) ⊔ (K ∙ v) := by
      simpa only [submodule_joinLine, submodule_mk] using (Subspace.mem_submodule_iff _ hw).mpr hqJ
    obtain ⟨_, hua, _, hvb, hw_eq⟩ := Submodule.mem_sup.mp hw_mem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hua
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hvb
    have hQw : Q w = 0 := (mk_mem_projectiveQuadric_iff hw).mp hqQ
    rw [← hw_eq, QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, hQu, hQv, smul_zero, smul_zero,
      zero_add, zero_add, polar_smul_left, polar_smul_right, smul_eq_mul, smul_eq_mul] at hQw
    rcases mul_eq_zero.mp hQw with ha0 | hbp
    · refine Or.inr ?_
      have hb0 : b ≠ 0 := fun hb ↦ hw (by rw [← hw_eq, ha0, hb, zero_smul, zero_smul, add_zero])
      exact (mk_eq_mk_iff' K w v hw hv).mpr ⟨b, by rw [← hw_eq, ha0, zero_smul, zero_add]⟩
    · refine Or.inl ?_
      have hb0 : b = 0 := (mul_eq_zero.mp hbp).resolve_right hpol
      have ha0 : a ≠ 0 := fun ha ↦ hw (by rw [← hw_eq, ha, hb0, zero_smul, zero_smul, add_zero])
      exact (mk_eq_mk_iff' K w u hw hu).mpr ⟨a, by rw [← hw_eq, hb0, zero_smul, add_zero]⟩
  · rintro (hq | hq)
    · rw [hq]; exact ⟨mem_joinLine_left p r, hp⟩
    · rw [hq]; exact ⟨mem_joinLine_right p r, hr⟩

/-- **One-or-all dichotomy**: given a projective line `L` (`Module.finrank K L.submodule = 2`) and
any point `p : ℙ K V`, either `p` is polar-orthogonal to every point of `L`, or `p` is
polar-orthogonal to a unique point of `L`. -/
theorem one_or_all_polarOrthogonal_of_finrank_eq_two {Q : QuadraticForm K V} {L : Subspace K V}
    (hL : Module.finrank K L.submodule = 2) (p : ℙ K V) :
    (∀ r ∈ L, ArePolarOrthogonal Q p r) ∨ ∃! r : ℙ K V, r ∈ L ∧ ArePolarOrthogonal Q p r := by
  have : FiniteDimensional K L.submodule := Module.finite_of_finrank_pos (by omega)
  let φ : L.submodule →ₗ[K] K := (Q.polarBilin p.rep).comp L.submodule.subtype
  have hrank : Module.finrank K (LinearMap.range φ) + Module.finrank K (LinearMap.ker φ) = 2 := by
    simpa [hL] using LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank K (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hker_cases :
      Module.finrank K (LinearMap.ker φ) = 2 ∨ Module.finrank K (LinearMap.ker φ) = 1 := by
    omega
  rcases hker_cases with h2 | h1
  · left
    have hker_top : LinearMap.ker φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [h2, hL])
    intro r hrL
    rw [← p.mk_rep, ← r.mk_rep, arePolarOrthogonal_mk_iff p.rep_ne_zero r.rep_ne_zero]
    have hr_sub : r.rep ∈ L.submodule := (Subspace.mem_submodule_iff L r.rep_ne_zero).mpr (by
      rwa [r.mk_rep])
    have hker_mem : (⟨r.rep, hr_sub⟩ : L.submodule) ∈ LinearMap.ker φ :=
      hker_top ▸ Submodule.mem_top
    simpa [φ, LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] using hker_mem
  · right
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker φ)
      fun hb ↦ by rw [hb, _root_.finrank_bot] at h1; omega
    have hv_val0 : (v : V) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    let r₀ : ℙ K V := mk K v.1 hv_val0
    have hr₀L : r₀ ∈ L := (Subspace.mem_submodule_iff L hv_val0).mp v.2
    have hr₀_pol : ArePolarOrthogonal Q p r₀ := by
      rw [← p.mk_rep, arePolarOrthogonal_mk_iff p.rep_ne_zero hv_val0]
      simpa [φ, LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] using hv_mem
    refine ⟨r₀, ⟨hr₀L, hr₀_pol⟩, fun r ⟨hrL, hr_pol⟩ ↦ ?_⟩
    have hspan_eq : K ∙ v = LinearMap.ker φ := by
      refine Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v _).mpr hv_mem) ?_
      rw [finrank_span_singleton hv0, h1]
    have hr_sub : r.rep ∈ L.submodule := (Subspace.mem_submodule_iff L r.rep_ne_zero).mpr (by
      rwa [r.mk_rep])
    have hr_ker : (⟨r.rep, hr_sub⟩ : L.submodule) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      change polar Q p.rep r.rep = 0
      exact arePolarOrthogonal_iff_rep.mp hr_pol
    rw [← hspan_eq] at hr_ker
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hr_ker
    rw [← r.mk_rep]
    exact (mk_eq_mk_iff' K r.rep v.1 r.rep_ne_zero hv_val0).mpr ⟨c, congrArg Subtype.val hc⟩

/-- If `L ⊆ projectiveQuadric Q`, `p ∈ projectiveQuadric Q`, and `p` is polar-orthogonal to every
point of `L`, then the join `L ⊔ Subspace.span {p}` is contained in `projectiveQuadric Q`. -/
theorem sup_span_singleton_subset_projectiveQuadric_of_arePolarOrthogonal {Q : QuadraticForm K V}
    {L : Subspace K V} (hLQ : (L : Set (ℙ K V)) ⊆ projectiveQuadric Q) {p : ℙ K V}
    (hpQ : p ∈ projectiveQuadric Q) (hall : ∀ r ∈ L, ArePolarOrthogonal Q p r) :
    ((L ⊔ Subspace.span {p} : Subspace K V) : Set (ℙ K V)) ⊆ projectiveQuadric Q := by
  have hsup : (L ⊔ Subspace.span {p}).submodule = L.submodule ⊔ (Subspace.span {p}).submodule :=
    map_sup Subspace.submodule L (Subspace.span {p})
  rw [subset_projectiveQuadric_iff_isTotallyIsotropic, hsup,
    Subspace.submodule_span_singleton, isTotallyIsotropic_iff]
  have hL_TI : Q.IsTotallyIsotropic L.submodule :=
    (subset_projectiveQuadric_iff_isTotallyIsotropic L).mp hLQ
  intro z hz
  obtain ⟨u, huL, v, hvp, rfl⟩ := Submodule.mem_sup.mp hz
  have hQu : Q u = 0 := hL_TI.apply_eq_zero huL
  have hQv : Q v = 0 := hpQ v hvp
  have hpol : polar Q u v = 0 := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [polar_comm]
      exact hall (mk K u hu0) ((Subspace.mem_submodule_iff L hu0).mp huL) v hvp u
        (Submodule.mem_span_singleton_self u)
  rw [QuadraticMap.map_add Q, hQu, hQv, hpol, add_zero, add_zero]

/-- Two non-orthogonal points `p, r ∈ projectiveQuadric Q` are distinct and span a neutral
hyperbolic plane `Q.restrict (joinLine p r).submodule`. -/
theorem isNeutral_restrict_joinLine_of_not_arePolarOrthogonal {Q : QuadraticForm K V}
    {p r : ℙ K V} (hp : p ∈ projectiveQuadric Q) (hr : r ∈ projectiveQuadric Q)
    (hpr : ¬ ArePolarOrthogonal Q p r) :
    p ≠ r ∧ (Q.restrict (joinLine p r).submodule).IsNeutral := by
  have hp_self := arePolarOrthogonal_self_of_mem_projectiveQuadric hp
  refine ⟨fun h ↦ hpr (h ▸ hp_self), ?_⟩
  let u := p.rep
  let v := r.rep
  have hu0 : u ≠ 0 := p.rep_ne_zero
  have hv0 : v ≠ 0 := r.rep_ne_zero
  have huQ : Q u = 0 := mem_projectiveQuadric_iff_rep.mp hp
  have hvQ : Q v = 0 := mem_projectiveQuadric_iff_rep.mp hr
  have hc0 : polar Q u v ≠ 0 := by simpa [arePolarOrthogonal_iff_rep] using hpr
  let w := (polar Q u v)⁻¹ • v
  have hwQ : Q w = 0 := by rw [Q.map_smul, hvQ, smul_zero]
  have huw : polar Q u w = 1 := by
    rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hc0]
  have hspan : Submodule.span K ({u, w} : Set V) = (joinLine p r).submodule := by
    rw [submodule_joinLine, ← p.mk_rep, ← r.mk_rep, submodule_mk, submodule_mk,
      ← Set.singleton_union, Submodule.span_union]
    congr 1
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hc0)) v
  let e := QuadraticForm.polarHyperbolicPairIsometryEquiv Q huQ hwQ huw
  have hneut : (Q.restrict (Submodule.span K ({u, w} : Set V))).IsNeutral :=
    e.isNeutral_iff.mp (QuadraticForm.isNeutral_polarHyperbolicPlane K)
  rwa [hspan] at hneut

/-- **Orthogonal hyperbolic section (nondegenerate/neutral subspace)**: in a finite-dimensional
neutral quadratic space `(V, Q)` of dimension `2 * m`, if `L : Subspace K V` has neutral
restriction of dimension `2 * k`, then `L.submodule` and `(polarOrthogonal Q L).submodule` are
complementary, `Q.restrict (polarOrthogonal Q L).submodule` is neutral, and it is isometric to
`QuadraticForm.hyperbolicSpace K (m - k)`. -/
theorem exists_compl_polarOrthogonal_isometryEquiv_hyperbolicSpace [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) {m k : ℕ} (hdim : Module.finrank K V = 2 * m)
    {L : Subspace K V} (hLN : (Q.restrict L.submodule).IsNeutral)
    (hLdim : Module.finrank K L.submodule = 2 * k) :
    IsCompl L.submodule (polarOrthogonal Q L).submodule ∧
      (Q.restrict (polarOrthogonal Q L).submodule).IsNeutral ∧
      Nonempty ((Q.restrict (polarOrthogonal Q L).submodule).IsometryEquiv
        (QuadraticForm.hyperbolicSpace K (m - k))) := by
  have hL_nd : (LinearMap.BilinForm.restrict Q.polarBilin L.submodule).Nondegenerate := by
    change (Q.polarBilin.domRestrict₁₂ L.submodule L.submodule).Nondegenerate
    rw [← QuadraticMap.polarBilin_restrict, ← isPolarRegular_iff]
    exact hLN.1
  have hcompl_orth :
      IsCompl L.submodule (LinearMap.BilinForm.orthogonal Q.polarBilin L.submodule) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
      Q.isSymm_polarBilin.isRefl hL_nd
  have hcompl : IsCompl L.submodule (polarOrthogonal Q L).submodule := by
    simpa [submodule_polarOrthogonal] using hcompl_orth
  have hP_reg : (Q.restrict (polarOrthogonal Q L).submodule).IsPolarRegular := by
    rw [isPolarRegular_iff, QuadraticMap.polarBilin_restrict, submodule_polarOrthogonal]
    exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
      Q.isSymm_polarBilin.isRefl hN.1 hcompl_orth
  have heq :
      ((Q.restrict L.submodule).prod (Q.restrict (polarOrthogonal Q L).submodule)).IsNeutral := by
    rw [submodule_polarOrthogonal]
    exact (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q L.submodule
      hcompl_orth).isNeutral_iff.mpr hN
  have hP_neut : (Q.restrict (polarOrthogonal Q L).submodule).IsNeutral :=
    (QuadraticForm.isNeutral_prod_iff_of_isNeutral_left hLN hP_reg).mp heq
  have hsum := finrank_submodule_add_finrank_polarOrthogonal hN.1 L
  have hP_dim : Module.finrank K (polarOrthogonal Q L).submodule = 2 * (m - k) := by omega
  exact ⟨hcompl, hP_neut, exists_isometryEquiv_hyperbolicSpace_of_isNeutral hP_neut hP_dim⟩

/-- Adding a vector from a totally isotropic subspace `S` to a polar-orthogonal vector
`c ∈ (polarOrthogonal Q S).submodule` preserves the value of `Q`. -/
theorem apply_add_eq_of_mem_submodule_polarOrthogonal {Q : QuadraticForm K V} {S : Subspace K V}
    (hS : Q.IsTotallyIsotropic S.submodule) {s c : V} (hs : s ∈ S.submodule)
    (hc : c ∈ (polarOrthogonal Q S).submodule) :
    Q (s + c) = Q c := by
  have hQs : Q s = 0 := hS.apply_eq_zero hs
  have hpol : polar Q s c = 0 := by
    rw [submodule_polarOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff] at hc
    rw [← polarBilin_apply_apply]
    exact hc s hs
  rw [QuadraticMap.map_add Q, hQs, zero_add, hpol, add_zero]

/-- **Cone-basis hyperbolic section (totally isotropic subspace)**: in a finite-dimensional neutral
quadratic space `(V, Q)` of dimension `2 * m`, for any totally isotropic subspace `S` of
`finrank = k` and any complement `C ≤ polarOrthogonal Q S` (`Disjoint S.submodule C.submodule`,
`S.submodule ⊔ C.submodule = (polarOrthogonal Q S).submodule`), `Q.restrict C.submodule` is
neutral of dimension `2 * (m - k)` and isometric to `QuadraticForm.hyperbolicSpace K (m - k)`. -/
theorem isNeutral_restrict_compl_of_isTotallyIsotropic [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) {m k : ℕ} (hdim : Module.finrank K V = 2 * m)
    {S C : Subspace K V} (hS : Q.IsTotallyIsotropic S.submodule)
    (hSdim : Module.finrank K S.submodule = k) (hC_le : C ≤ polarOrthogonal Q S)
    (hSC_disj : Disjoint S.submodule C.submodule)
    (hSC_sup : S.submodule ⊔ C.submodule = (polarOrthogonal Q S).submodule) :
    (Q.restrict C.submodule).IsNeutral ∧ Module.finrank K C.submodule = 2 * (m - k) ∧
      Nonempty ((Q.restrict C.submodule).IsometryEquiv
        (QuadraticForm.hyperbolicSpace K (m - k))) := by
  have hk_le : k ≤ m := by
    have := two_mul_finrank_le_of_isTotallyIsotropic hN.1 hS
    omega
  have hS_perp := finrank_submodule_add_finrank_polarOrthogonal hN.1 S
  have hSC_dim := Submodule.finrank_sup_add_finrank_inf_eq S.submodule C.submodule
  rw [hSC_sup, hSC_disj.eq_bot, _root_.finrank_bot, add_zero] at hSC_dim
  have hCdim : Module.finrank K C.submodule = 2 * (m - k) := by omega
  have hC_reg : (Q.restrict C.submodule).IsPolarRegular := by
    rw [isPolarRegular_iff, QuadraticMap.polarBilin_restrict]
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      ((Q.restrict C.submodule).isSymm_polarBilin.isRefl)).mpr fun c hc ↦ ?_
    have hc_Sperp : c.1 ∈ (polarOrthogonal Q S).submodule :=
      (Subspace.submodule.monotone hC_le) c.2
    have hc_orth_SC : ∀ z ∈ S.submodule ⊔ C.submodule, Q.polarBilin z c.1 = 0 := by
      intro z hz
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      have hsc : Q.polarBilin s c.1 = 0 := by
        rw [submodule_polarOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff] at hc_Sperp
        exact hc_Sperp s hs
      have hwc : Q.polarBilin w c.1 = 0 := by
        have hcw := hc ⟨w, hw⟩
        change Q.polarBilin c.1 w = 0 at hcw
        rwa [Q.isSymm_polarBilin.isRefl]
      simp [map_add, hsc, hwc]
    have hc_Sperp2 : c.1 ∈ (polarOrthogonal Q (polarOrthogonal Q S)).submodule := by
      rw [submodule_polarOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff, ← hSC_sup]
      exact hc_orth_SC
    rw [polarOrthogonal_polarOrthogonal hN.1 S] at hc_Sperp2
    exact Subtype.ext (Submodule.disjoint_def.mp hSC_disj c.1 hc_Sperp2 c.2)
  obtain ⟨G, hSG, hG⟩ := exists_isQuadricGenerator_le_of_isTotallyIsotropic hN hS
  have hG_TI : Q.IsTotallyIsotropic G.submodule := (isQuadricGenerator_iff.mp hG).1
  have hGdim : Module.finrank K G.submodule = m :=
    ((isQuadricGenerator_iff_finrank_eq hN hdim).mp hG).2
  have hSG_sub : S.submodule ≤ G.submodule := Subspace.submodule.monotone hSG
  have hG_le_Sperp : G.submodule ≤ (polarOrthogonal Q S).submodule := by
    rw [submodule_polarOrthogonal]
    intro g hg s hs
    exact hG_TI.polar_eq_zero (hSG_sub hs) hg
  have hG_split : S.submodule ⊔ (G.submodule ⊓ C.submodule) = G.submodule := by
    apply le_antisymm
    · exact sup_le hSG_sub inf_le_left
    · intro g hg
      have hg_sup : g ∈ S.submodule ⊔ C.submodule := hSC_sup ▸ hG_le_Sperp hg
      obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.mp hg_sup
      have hcG : c ∈ G.submodule := by
        simpa using G.submodule.sub_mem hg (hSG_sub hs)
      exact Submodule.add_mem_sup hs ⟨hcG, hc⟩
  have hGC_dim : Module.finrank K ↥(G.submodule ⊓ C.submodule) = m - k := by
    have hdisj : Disjoint S.submodule (G.submodule ⊓ C.submodule) :=
      hSC_disj.mono_right inf_le_right
    have hdim_GC := Submodule.finrank_sup_add_finrank_inf_eq S.submodule (G.submodule ⊓ C.submodule)
    rw [hG_split, hdisj.eq_bot, _root_.finrank_bot, add_zero] at hdim_GC
    omega
  let L_C : Submodule K C.submodule := (G.submodule ⊓ C.submodule).comap C.submodule.subtype
  have hLC_map : L_C.map C.submodule.subtype = G.submodule ⊓ C.submodule :=
    Submodule.map_comap_eq_of_le (by simp)
  have hLC_dim : Module.finrank K L_C = m - k := by
    have hrank := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective C.submodule.subtype C.submodule.injective_subtype L_C)
    rw [hLC_map] at hrank
    omega
  have hLC_TI : (Q.restrict C.submodule).IsTotallyIsotropic L_C :=
    isTotallyIsotropic_iff.mpr fun x hx ↦
      hG_TI.apply_eq_zero ((show (x : V) ∈ G.submodule ⊓ C.submodule from hx).1)
  have hLC_iso :
      PaperLib.LinearMap.BilinForm.IsIsotropic (Q.restrict C.submodule).polarBilin L_C :=
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mpr fun _ hx _ hy ↦
      hLC_TI.polar_eq_zero hx hy
  have hC_neut : (Q.restrict C.submodule).IsNeutral :=
    ⟨hC_reg, L_C, hLC_TI, hLC_iso.isLagrangian_of_two_mul_finrank_eq hC_reg (by omega)⟩
  exact ⟨hC_neut, hCdim, exists_isometryEquiv_hyperbolicSpace_of_isNeutral hC_neut hCdim⟩

/-- Existence of a complement `C ≤ polarOrthogonal Q S` of a totally isotropic subspace `S` on
which `Q` restricts to a neutral form isometric to `hyperbolicSpace K (m - k)`. -/
theorem exists_totallyIsotropic_compl_isometryEquiv_hyperbolicSpace [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) {m k : ℕ} (hdim : Module.finrank K V = 2 * m)
    {S : Subspace K V} (hS : Q.IsTotallyIsotropic S.submodule)
    (hSdim : Module.finrank K S.submodule = k) :
    ∃ C : Subspace K V, C ≤ polarOrthogonal Q S ∧ Disjoint S.submodule C.submodule ∧
      S.submodule ⊔ C.submodule = (polarOrthogonal Q S).submodule ∧
      (Q.restrict C.submodule).IsNeutral ∧ Module.finrank K C.submodule = 2 * (m - k) ∧
      Nonempty ((Q.restrict C.submodule).IsometryEquiv
        (QuadraticForm.hyperbolicSpace K (m - k))) := by
  let W := (polarOrthogonal Q S).submodule
  have hSW : S.submodule ≤ W := by
    dsimp only [W]
    rw [submodule_polarOrthogonal]
    intro s hs s' hs'
    exact hS.polar_eq_zero hs' hs
  let S_W : Submodule K W := S.submodule.comap W.subtype
  obtain ⟨C_W, hC_W⟩ := Submodule.exists_isCompl S_W
  let C : Subspace K V := (C_W.map W.subtype).projectivization
  have hCsub : C.submodule = C_W.map W.subtype := Subspace.submodule.apply_symm_apply _
  have hS_W_map : S_W.map W.subtype = S.submodule :=
    Submodule.map_comap_eq_of_le (by simpa using hSW)
  have hC_le : C ≤ polarOrthogonal Q S := by
    rw [← Subspace.submodule.map_rel_iff, hCsub]
    exact Submodule.map_subtype_le W C_W
  have hSC_disj : Disjoint S.submodule C.submodule := by
    rw [hCsub, ← hS_W_map, Submodule.disjoint_def]
    rintro x ⟨⟨w, hw⟩, hws, rfl⟩ ⟨⟨w', hw'⟩, hwc, hw_eq⟩
    have hww' : (⟨w, hw⟩ : W) = ⟨w', hw'⟩ := Subtype.ext hw_eq.symm
    have h0 : (⟨w, hw⟩ : W) = 0 :=
      Submodule.disjoint_def.mp hC_W.disjoint _ hws (hww' ▸ hwc)
    exact congrArg Subtype.val h0
  have hSC_sup : S.submodule ⊔ C.submodule = W := by
    rw [hCsub, ← hS_W_map, ← Submodule.map_sup, hC_W.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨hneut, hdimC, heq⟩ := isNeutral_restrict_compl_of_isTotallyIsotropic
    hN hdim hS hSdim hC_le hSC_disj hSC_sup
  exact ⟨C, hC_le, hSC_disj, hSC_sup, hneut, hdimC, heq⟩

end DichotomyAndSections

/-! ### 3. Concrete non-vacuity witness -/

section OvoidWitnesses

/-- Positive and negative witnesses for `IsQuadricOvoid` on `hyperbolicSpace ℚ 1`:
the two isotropic points `{[(1, 0)], [(0, 1)]}` form an ovoid whereas `{[(1, 0)]}` does not. -/
theorem exists_isQuadricOvoid_and_not_rat :
    ∃ O₁ O₂ : Set (ℙ ℚ ((Fin 1 → ℚ) × (Fin 1 → ℚ))),
      IsQuadricOvoid (QuadraticForm.hyperbolicSpace ℚ 1) O₁ ∧
      O₂ ⊆ projectiveQuadric (QuadraticForm.hyperbolicSpace ℚ 1) ∧
      ¬ IsQuadricOvoid (QuadraticForm.hyperbolicSpace ℚ 1) O₂ := by
  let v₁ : (Fin 1 → ℚ) × (Fin 1 → ℚ) := (fun _ ↦ 1, 0)
  let v₂ : (Fin 1 → ℚ) × (Fin 1 → ℚ) := (0, fun _ ↦ 1)
  have hv₁0 : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0)
  have hv₂0 : v₂ ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Prod.snd h) 0)
  let p₁ : ℙ ℚ ((Fin 1 → ℚ) × (Fin 1 → ℚ)) := mk ℚ v₁ hv₁0
  let p₂ : ℙ ℚ ((Fin 1 → ℚ) × (Fin 1 → ℚ)) := mk ℚ v₂ hv₂0
  have hp₁Q : p₁ ∈ projectiveQuadric (QuadraticForm.hyperbolicSpace ℚ 1) := by
    rw [mk_mem_projectiveQuadric_iff, QuadraticForm.hyperbolicSpace_apply]; simp [v₁]
  have hp₂Q : p₂ ∈ projectiveQuadric (QuadraticForm.hyperbolicSpace ℚ 1) := by
    rw [mk_mem_projectiveQuadric_iff, QuadraticForm.hyperbolicSpace_apply]; simp [v₂]
  refine ⟨{p₁, p₂}, {p₁}, ⟨Set.pair_subset hp₁Q hp₂Q, fun G hG ↦ ?_⟩,
    Set.singleton_subset_iff.mpr hp₁Q, fun hO₂ ↦ ?_⟩
  · have hG_prop := (isQuadricGenerator_iff_finrank_eq (isNeutral_hyperbolicSpace ℚ 1)
      (m := 1) (by simp [Module.finrank_prod])).mp hG
    obtain ⟨w, hwG, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := G.submodule)
      fun hb ↦ by rw [hb, _root_.finrank_bot] at hG_prop; omega
    have hQw : (QuadraticForm.hyperbolicSpace ℚ 1) w = 0 := hG_prop.1.apply_eq_zero hwG
    rw [QuadraticForm.hyperbolicSpace_apply, Fin.sum_univ_one, mul_eq_zero] at hQw
    have hspan_w : ℚ ∙ w = G.submodule := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem w _).mpr hwG) (by
        rw [finrank_span_singleton hw0, hG_prop.2])
    rcases hQw with hw1 | hw2
    · have hw_eq : w = w.2 0 • v₂ := Prod.ext (funext fun i ↦ by fin_cases i; simp [v₂, hw1])
        (funext fun i ↦ by fin_cases i; simp [v₂])
      have hw20 : w.2 0 ≠ 0 := fun h ↦ hw0 (by rw [hw_eq, h, zero_smul])
      have hp₂G : p₂ ∈ G := (Subspace.mem_submodule_iff G hv₂0).mp (by
        rw [← hspan_w, Submodule.mem_span_singleton]
        refine ⟨(w.2 0)⁻¹, ?_⟩
        calc (w.2 0)⁻¹ • w = (w.2 0)⁻¹ • (w.2 0 • v₂) := congrArg _ hw_eq
          _ = v₂ := by rw [smul_smul, inv_mul_cancel₀ hw20, one_smul])
      have hp₁nG : p₁ ∉ G := fun h ↦ by
        have hv₁_mem := (Subspace.mem_submodule_iff G hv₁0).mpr h
        rw [← hspan_w, Submodule.mem_span_singleton] at hv₁_mem
        obtain ⟨c, hc⟩ := hv₁_mem
        have h0 := congrFun (congrArg Prod.fst hc) 0
        simp [v₁, hw1] at h0
      refine ⟨p₂, ⟨hp₂G, Set.mem_insert_of_mem p₁ rfl⟩, ?_⟩
      rintro q ⟨hqG, rfl | hq2⟩
      · exact absurd hqG hp₁nG
      · exact hq2
    · have hw_eq : w = w.1 0 • v₁ := Prod.ext (funext fun i ↦ by fin_cases i; simp [v₁])
        (funext fun i ↦ by fin_cases i; simp [v₁, hw2])
      have hw10 : w.1 0 ≠ 0 := fun h ↦ hw0 (by rw [hw_eq, h, zero_smul])
      have hp₁G : p₁ ∈ G := (Subspace.mem_submodule_iff G hv₁0).mp (by
        rw [← hspan_w, Submodule.mem_span_singleton]
        refine ⟨(w.1 0)⁻¹, ?_⟩
        calc (w.1 0)⁻¹ • w = (w.1 0)⁻¹ • (w.1 0 • v₁) := congrArg _ hw_eq
          _ = v₁ := by rw [smul_smul, inv_mul_cancel₀ hw10, one_smul])
      have hp₂nG : p₂ ∉ G := fun h ↦ by
        have hv₂_mem := (Subspace.mem_submodule_iff G hv₂0).mpr h
        rw [← hspan_w, Submodule.mem_span_singleton] at hv₂_mem
        obtain ⟨c, hc⟩ := hv₂_mem
        have h0 := congrFun (congrArg Prod.snd hc) 0
        simp [v₂, hw2] at h0
      refine ⟨p₁, ⟨hp₁G, Set.mem_insert p₁ {p₂}⟩, ?_⟩
      rintro q ⟨hqG, rfl | hq2⟩
      · rfl
      · exact absurd (Set.mem_singleton_iff.mp hq2 ▸ hqG) hp₂nG
  · let G₂ : Subspace ℚ ((Fin 1 → ℚ) × (Fin 1 → ℚ)) := (ℚ ∙ v₂).projectivization
    have hG₂ : IsQuadricGenerator (QuadraticForm.hyperbolicSpace ℚ 1) G₂ := by
      rw [isQuadricGenerator_iff_finrank_eq (isNeutral_hyperbolicSpace ℚ 1)
        (m := 1) (by simp [Module.finrank_prod]), Subspace.submodule.apply_symm_apply]
      refine ⟨isTotallyIsotropic_span_singleton_iff.mpr ?_, finrank_span_singleton hv₂0⟩
      rw [QuadraticForm.hyperbolicSpace_apply]; simp [v₂]
    obtain ⟨q, ⟨hqG₂, hqp₁⟩, _⟩ := hO₂.2 G₂ hG₂
    rw [Set.mem_singleton_iff] at hqp₁
    subst hqp₁
    have hv₁_mem : v₁ ∈ ℚ ∙ v₂ := by
      rw [← Subspace.submodule.apply_symm_apply (ℚ ∙ v₂)]
      exact (Subspace.mem_submodule_iff G₂ hv₁0).mpr hqG₂
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₁_mem
    have h0 := congrFun (congrArg Prod.fst hc) 0
    simp [v₁, v₂] at h0

end OvoidWitnesses

end Projectivization
