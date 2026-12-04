module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichAnalytification
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Berkovich Hausdorff Separation and Radon Regularity

Under standard Lean axioms, topological and measure-theoretic foundations for Berkovich
analytifications:

1. **Hausdorff separation**: `t2Space_berkovichAnalytification` proves that
   `X.BerkovichAnalytification K` is Hausdorff (`T2Space`) whenever `X ↘ Spec K` is separated.
2. **Radon regularity and Riesz–Markov uniqueness**:
   `measure_regular_map_of_continuous` proves that the pushforward of a finite regular Borel
   measure along a continuous map into a Hausdorff space is regular, and
   `measure_eq_of_testAgainstNN_eq` proves that two finite regular Borel measures on a compact
   Hausdorff space assigning the same Lebesgue integral to every nonnegative bounded continuous
   function are equal.
-/

public section

universe u

open CategoryTheory Limits MeasureTheory Opposite TopologicalSpace
open scoped Topology ENNReal NNReal TensorProduct CompactlySupported

namespace AlgebraicGeometry

/-! ### Part 1: Hausdorff Separation of Berkovich Analytifications -/

section BerkovichT2

variable {K : Type u} [NormedField K]

private lemma evalNorm_list_sum_le {X : Scheme.{u}} [X.Over (Spec (.of K))] {α : Type*}
    (U : X.Opens) (l : List α) (f : α → Γ(X, U)) (p : X.BerkovichAnalytification K)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ l, X.evalNorm K U (f x) p ≤ B) :
    X.evalNorm K U (l.map f).sum p ≤ B := by
  induction l with
  | nil => simpa [Scheme.evalNorm_zero] using hB0
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    refine (Scheme.evalNorm_add_le_max U (f a) (t.map f).sum p).trans (max_le ?_ ?_)
    · exact hB a List.mem_cons_self
    · exact ih fun x hx ↦ hB x (List.mem_cons_of_mem a hx)

private lemma exists_evaluation_div_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (a : X.residueField x) :
    ∃ r s : Γ(X, U), X.evaluation U x hx s ≠ 0 ∧
      a = X.evaluation U x hx r / X.evaluation U x hx s := by
  let q : Spec Γ(X, U) := hU.isoSpec.hom ⟨x, hx⟩
  let _ : q.asIdeal.IsPrime := q.isPrime
  have hpt : hU.fromSpec q = x := by
    have hcomp : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := hU.isoSpec_hom_fromSpec
    exact congrArg (fun g : U.toScheme ⟶ X ↦ g ⟨x, hx⟩) hcomp
  let e1 : (Spec Γ(X, U)).residueField q ≅ X.residueField x :=
    (asIso (hU.fromSpec.residueFieldMap q)).symm ≪≫ X.residueFieldCongr hpt
  let e2 : CommRingCat.of q.asIdeal.ResidueField ≅ X.residueField x :=
    (Scheme.Spec.residueFieldIso Γ(X, U) q).symm ≪≫ e1
  have hcongr : ∀ {y z : X} (hyz : y = z) (hy : y ∈ U) (hz : z ∈ U) (g : Γ(X, U)),
      (X.residueFieldCongr hyz).hom (X.evaluation U y hy g) = X.evaluation U z hz g := by
    rintro y _ rfl _ _ g; simp
  have hcomp : ∀ g : Γ(X, U),
      e2.hom (algebraMap Γ(X, U) q.asIdeal.ResidueField g) = X.evaluation U x hx g := by
    intro g
    have h1 := ConcreteCategory.congr_hom (Scheme.Spec.algebraMap_residueFieldIso_inv Γ(X, U) q) g
    have h2 : (Spec Γ(X, U)).Γevaluation q ((Scheme.ΓSpecIso Γ(X, U)).inv g) =
        (Scheme.Spec.residueFieldIso Γ(X, U) q).inv
          (algebraMap Γ(X, U) q.asIdeal.ResidueField g) := by
      simpa only [Scheme.Γevaluation, Scheme.evaluation, ConcreteCategory.comp_apply,
        CommRingCat.hom_ofHom] using h1.symm
    have hq_mem : q ∈ hU.fromSpec ⁻¹ᵁ U := by
      change hU.fromSpec q ∈ U; rw [hpt]; exact hx
    have h3 : (Spec Γ(X, U)).Γevaluation q ((Scheme.ΓSpecIso Γ(X, U)).inv g) =
        hU.fromSpec.residueFieldMap q (X.evaluation U (hU.fromSpec q) hq_mem g) := by
      have happ := hU.fromSpec_app_of_le U le_rfl
      have hnat := Scheme.evaluation_naturality_apply hU.fromSpec q hq_mem g
      have hres : (Spec Γ(X, U)).Γevaluation q ((Scheme.ΓSpecIso Γ(X, U)).inv g) =
          (Spec Γ(X, U)).evaluation (hU.fromSpec ⁻¹ᵁ U) q hq_mem (hU.fromSpec.app U g) := by
        rw [happ]
        simp only [Scheme.Γevaluation, Scheme.evaluation, CommRingCat.hom_comp, RingHom.comp_apply,
          homOfLE_refl, op_id, X.presheaf.map_id, CommRingCat.hom_id, RingHom.id_apply]
        congr 1
        exact (TopCat.Presheaf.germ_res_apply (Spec Γ(X, U)).presheaf
          (homOfLE le_top : hU.fromSpec ⁻¹ᵁ U ⟶ ⊤) q hq_mem _).symm
      exact hres.trans hnat.symm
    have h4 : e1.hom ((Spec Γ(X, U)).Γevaluation q ((Scheme.ΓSpecIso Γ(X, U)).inv g)) =
        X.evaluation U x hx g := by
      rw [h3]
      change (X.residueFieldCongr hpt).hom ((asIso (hU.fromSpec.residueFieldMap q)).inv
        (hU.fromSpec.residueFieldMap q (X.evaluation U (hU.fromSpec q) hq_mem g))) = _
      have hinv : (asIso (hU.fromSpec.residueFieldMap q)).inv
          (hU.fromSpec.residueFieldMap q (X.evaluation U (hU.fromSpec q) hq_mem g)) =
          X.evaluation U (hU.fromSpec q) hq_mem g :=
        ConcreteCategory.congr_hom (asIso (hU.fromSpec.residueFieldMap q)).hom_inv_id _
      rw [hinv]
      exact hcongr hpt hq_mem hx g
    simpa only [e2, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply, h2] using h4
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (e2.inv a)
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj q.asIdeal.primeCompl y
  have hs0 : X.evaluation U x hx s.1 ≠ 0 := by
    intro h0
    have h1 : algebraMap Γ(X, U) q.asIdeal.ResidueField s.1 = 0 :=
      (ConcreteCategory.bijective_of_isIso e2.hom).1
        ((hcomp s.1).trans (h0.trans (map_zero e2.hom.hom).symm))
    exact s.2 (Ideal.algebraMap_residueField_eq_zero.mp h1)
  have hmul : e2.inv a * algebraMap Γ(X, U) q.asIdeal.ResidueField s.1 =
      algebraMap Γ(X, U) q.asIdeal.ResidueField r := by
    rw [← hy, IsScalarTower.algebraMap_apply Γ(X, U) (Localization.AtPrime q.asIdeal),
      IsScalarTower.algebraMap_apply Γ(X, U) (Localization.AtPrime q.asIdeal),
      IsLocalRing.ResidueField.algebraMap_eq, ← map_mul]
    exact congrArg (IsLocalRing.residue (Localization.AtPrime q.asIdeal)) hrs
  have hmul' := congrArg e2.hom hmul
  rw [map_mul, hcomp, hcomp] at hmul'
  have hinv_a : e2.hom (e2.inv a) = a := ConcreteCategory.congr_hom e2.inv_hom_id a
  rw [hinv_a] at hmul'
  exact ⟨r, s.1, hs0, eq_div_of_mul_eq hs0 hmul'⟩

private lemma exists_evalNorm_ne_of_mem_affineOpen {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {U : X.Opens} (hU : IsAffineOpen U) {p₁ p₂ : X.BerkovichAnalytification K}
    (h1 : p₁.point ∈ U) (h2 : p₂.point ∈ U) (hne : p₁ ≠ p₂) :
    ∃ f : Γ(X, U), X.evalNorm K U f p₁ ≠ X.evalNorm K U f p₂ := by
  by_contra hall
  push Not at hall
  have hpt : p₁.point = p₂.point := by
    let e := hU.isoSpec
    have hpt_of : ∀ (x : X) (hx : x ∈ U), x = hU.fromSpec (e.hom ⟨x, hx⟩) := fun x hx ↦
      (congrArg (fun g : U.toScheme ⟶ X ↦ g ⟨x, hx⟩) hU.isoSpec_hom_fromSpec).symm
    rw [hpt_of p₁.point h1, hpt_of p₂.point h2]; congr 1
    apply PrimeSpectrum.ext
    ext f
    have hmem : ∀ (p : X.BerkovichAnalytification K) (hp : p.point ∈ U),
        f ∈ (e.hom ⟨p.point, hp⟩).asIdeal ↔ X.evalNorm K U f p = 0 := fun p hp ↦ by
      have hbo : p.point ∈ X.basicOpen f ↔ f ∉ (e.hom ⟨p.point, hp⟩).asIdeal := by
        have hpre : hU.fromSpec ⁻¹ᵁ X.basicOpen f = PrimeSpectrum.basicOpen f :=
          hU.fromSpec_preimage_basicOpen f
        have hpt' : hU.fromSpec (e.hom ⟨p.point, hp⟩) = p.point := (hpt_of p.point hp).symm
        have hiff := (congrArg (fun S : (Spec Γ(X, U)).Opens ↦ e.hom ⟨p.point, hp⟩ ∈ S) hpre).to_iff
        rw [Scheme.Hom.mem_preimage, hpt'] at hiff
        exact hiff.trans (PrimeSpectrum.mem_basicOpen f _)
      have hiff0 : p.point ∈ X.basicOpen f ↔ X.evalNorm K U f p ≠ 0 := by
        rw [← X.evalNorm_pos_iff (K := K) f p]
        exact ⟨fun hpos ↦ hpos.ne', fun hne0 ↦
          lt_of_le_of_ne (X.evalNorm_nonneg U f p) hne0.symm⟩
      have hneg := hbo.symm.trans hiff0
      tauto
    rw [hmem p₁ h1, hmem p₂ h2, hall f]
  apply hne
  apply Scheme.BerkovichAnalytification.ext hpt
  intro a
  obtain ⟨r, s, hs0, rfl⟩ := exists_evaluation_div_eq hU h1 a
  have h1r := hall r
  have h1s := hall s
  rw [Scheme.evalNorm_of_mem r h1, Scheme.evalNorm_of_mem r h2] at h1r
  rw [Scheme.evalNorm_of_mem s h1, Scheme.evalNorm_of_mem s h2] at h1s
  have hcongr : ∀ {x y : X} (hxy : x = y) (hx : x ∈ U) (hy : y ∈ U) (g : Γ(X, U)),
      (X.residueFieldCongr hxy).hom (X.evaluation U x hx g) = X.evaluation U y hy g := by
    rintro x _ rfl hx _ g; simp
  have hdiv : ∀ (p : X.BerkovichAnalytification K) (x y : X.residueField p.point),
      y ≠ 0 → p.seminorm (x / y) = p.seminorm x / p.seminorm y := fun p x y hy ↦ by
    have hp : p.seminorm y ≠ 0 := (p.seminorm_pos_iff.mpr hy).ne'
    rw [eq_div_iff hp, ← map_mul, div_mul_cancel₀ _ hy]
  have hs0' : X.evaluation U p₂.point h2 s ≠ 0 := by
    rw [← hcongr hpt h1 h2 s]
    exact fun h0 ↦ hs0 ((ConcreteCategory.bijective_of_isIso (X.residueFieldCongr hpt).hom).1
      (h0.trans (map_zero _).symm))
  rw [hdiv p₁ _ _ hs0, map_div₀, hcongr hpt h1 h2 r, hcongr hpt h1 h2 s,
    hdiv p₂ _ _ hs0', h1r, h1s]

private lemma surjective_tensor_to_inter_of_isSeparated {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
    {U₁ U₂ : X.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) :
    ∀ c : Γ(X, U₁ ⊓ U₂), ∃ l : List (Γ(X, U₁) × Γ(X, U₂)),
      c = (l.map fun ab ↦
        X.presheaf.map (homOfLE inf_le_left : U₁ ⊓ U₂ ⟶ U₁).op ab.1 *
        X.presheaf.map (homOfLE inf_le_right : U₁ ⊓ U₂ ⟶ U₂).op ab.2).sum := by
  let _ : IsAffine U₁ := hU₁
  let _ : IsAffine U₂ := hU₂
  let _ : X.IsSeparated := ⟨by
    rw [← terminal.comp_from (X ↘ Spec (.of K))]
    infer_instance⟩
  have hU12 : IsAffineOpen (U₁ ⊓ U₂) := hU₁.inf hU₂
  let _ : IsAffine (U₁ ⊓ U₂ : X.Opens) := hU12
  let f₁ : U₁.toScheme ⟶ Spec (.of K) := U₁.ι ≫ (X ↘ Spec (.of K))
  let f₂ : U₂.toScheme ⟶ Spec (.of K) := U₂.ι ≫ (X ↘ Spec (.of K))
  let δ : (U₁ ⊓ U₂).toScheme ⟶ pullback f₁ f₂ :=
    pullback.lift (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) (by
      simp only [f₁, f₂, Scheme.homOfLE_ι_assoc])
  let ι₁₂ : pullback f₁ f₂ ⟶ pullback (X ↘ Spec (.of K)) (X ↘ Spec (.of K)) :=
    pullback.map f₁ f₂ (X ↘ Spec (.of K)) (X ↘ Spec (.of K)) U₁.ι U₂.ι (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)
  have hcomm_sq : δ ≫ ι₁₂ = (U₁ ⊓ U₂).ι ≫ pullback.diagonal (X ↘ Spec (.of K)) := by
    apply pullback.hom_ext
    · simp [δ, ι₁₂]
    · simp [δ, ι₁₂]
  have hsq : IsPullback δ (U₁ ⊓ U₂).ι ι₁₂ (pullback.diagonal (X ↘ Spec (.of K))) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk δ (U₁ ⊓ U₂).ι hcomm_sq) fun s ↦ ?_)
    have h1 : s.snd = s.fst ≫ pullback.fst f₁ f₂ ≫ U₁.ι := by
      have hf := congrArg (· ≫ pullback.fst (X ↘ Spec (.of K)) (X ↘ Spec (.of K))) s.condition
      simpa [ι₁₂] using hf.symm
    have h2 : s.snd = s.fst ≫ pullback.snd f₁ f₂ ≫ U₂.ι := by
      have hs := congrArg (· ≫ pullback.snd (X ↘ Spec (.of K)) (X ↘ Spec (.of K))) s.condition
      simpa [ι₁₂] using hs.symm
    have hrange : Set.range s.snd ⊆ Set.range (U₁ ⊓ U₂).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      refine ⟨?_, ?_⟩
      · change s.snd z ∈ U₁
        rw [h1]
        exact (pullback.fst f₁ f₂ (s.fst z)).2
      · change s.snd z ∈ U₂
        rw [h2]
        exact (pullback.snd f₁ f₂ (s.fst z)).2
    refine ⟨IsOpenImmersion.lift (U₁ ⊓ U₂).ι s.snd hrange, ?_, ?_, ?_⟩
    · apply pullback.hom_ext
      · dsimp only [PullbackCone.mk_fst, δ]
        rw [Category.assoc, pullback.lift_fst]
        rw [← cancel_mono U₁.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, h1,
          Category.assoc]
      · dsimp only [PullbackCone.mk_fst, δ]
        rw [Category.assoc, pullback.lift_snd]
        rw [← cancel_mono U₂.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, h2,
          Category.assoc]
    · exact IsOpenImmersion.lift_fac _ _ _
    · intro m _ hm2
      dsimp only [PullbackCone.mk_snd] at hm2
      rw [← cancel_mono (U₁ ⊓ U₂).ι, hm2, IsOpenImmersion.lift_fac]
  have hcl : IsClosedImmersion δ := MorphismProperty.of_isPullback hsq.flip inferInstance
  let _ : Algebra K Γ(X, U₁) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f₁.appTop ≫ U₁.topIso.hom).hom.toAlgebra
  let _ : Algebra K Γ(X, U₂) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f₂.appTop ≫ U₂.topIso.hom).hom.toAlgebra
  have hfac_spec : ∀ (U : X.Opens) (hU : IsAffineOpen U) (f : U.toScheme ⟶ Spec (.of K)),
      let _ : Algebra K Γ(X, U) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ U.topIso.hom).hom.toAlgebra
      hU.isoSpec.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) := by
    intro U hU f
    let _ : Algebra K Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ U.topIso.hom).hom.toAlgebra
    refine ext_to_Spec ?_
    change (Scheme.ΓSpecIso (.of K)).inv ≫ (hU.isoSpec.inv ≫ f).appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U)))).appTop
    rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop hU,
      ← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, ← Category.assoc]
    rfl
  have hf₁ := hfac_spec U₁ hU₁ f₁
  have hf₂ := hfac_spec U₂ hU₂ f₂
  let g₁ : Spec Γ(X, U₁) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U₁)))
  let g₂ : Spec Γ(X, U₂) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U₂)))
  let e1 : pullback f₁ f₂ ≅ pullback g₁ g₂ :=
    { hom := pullback.map f₁ f₂ g₁ g₂ hU₁.isoSpec.hom hU₂.isoSpec.hom (𝟙 _)
        (by rw [Category.comp_id, ← Iso.inv_comp_eq]; exact hf₁)
        (by rw [Category.comp_id, ← Iso.inv_comp_eq]; exact hf₂)
      inv := pullback.map g₁ g₂ f₁ f₂ hU₁.isoSpec.inv hU₂.isoSpec.inv (𝟙 _)
        (by rw [Category.comp_id]; exact hf₁.symm)
        (by rw [Category.comp_id]; exact hf₂.symm)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let e : pullback f₁ f₂ ≅ Spec (.of (Γ(X, U₁) ⊗[K] Γ(X, U₂))) :=
    e1 ≪≫ pullbackSpecIso K Γ(X, U₁) Γ(X, U₂)
  let δ' : (U₁ ⊓ U₂).toScheme ⟶ Spec (.of (Γ(X, U₁) ⊗[K] Γ(X, U₂))) := δ ≫ e.hom
  have hcl' : IsClosedImmersion δ' := inferInstance
  let φ : Γ(X, U₁) ⊗[K] Γ(X, U₂) →+* Γ(X, U₁ ⊓ U₂) :=
    ((Scheme.ΓSpecIso (.of (Γ(X, U₁) ⊗[K] Γ(X, U₂)))).inv ≫ δ'.app ⊤ ≫
      (U₁ ⊓ U₂).topIso.hom).hom
  have hφ_surj : Function.Surjective φ := by
    have h1 := δ'.app_surjective ⊤ (isAffineOpen_top _)
    have h2 := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (Γ(X, U₁) ⊗[K] Γ(X, U₂)))).inv).2
    have h3 := (ConcreteCategory.bijective_of_isIso (U₁ ⊓ U₂).topIso.hom).2
    exact (h3.comp h1).comp h2
  have htop_hom : ∀ (U : X.Opens) (hU : IsAffineOpen U),
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ hU.isoSpec.hom.appTop = U.topIso.inv := fun U hU ↦ by
    rw [IsAffineOpen.isoSpec_hom_appTop hU, Iso.inv_hom_id_assoc]
  have hφ_left : ∀ a : Γ(X, U₁),
      φ (a ⊗ₜ[K] 1) = X.presheaf.map (homOfLE inf_le_left : U₁ ⊓ U₂ ⟶ U₁).op a := by
    intro a
    have hcomp : δ' ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        X.homOfLE inf_le_left ≫ hU₁.isoSpec.hom := by
      dsimp only [δ', e, e1, δ, g₁, g₂, pullback.map]
      rw [Category.assoc, Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst,
        pullback.lift_fst, pullback.lift_fst_assoc]
    have happ := congrArg (fun g : (U₁ ⊓ U₂).toScheme ⟶ Spec Γ(X, U₁) ↦
      (Scheme.ΓSpecIso Γ(X, U₁)).inv ≫ g.appTop ≫ (U₁ ⊓ U₂).topIso.hom) hcomp
    have hlhs : ((Scheme.ΓSpecIso Γ(X, U₁)).inv ≫
        (δ' ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop ≫
        (U₁ ⊓ U₂).topIso.hom) a = φ (a ⊗ₜ[K] 1) := by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    have hrhs : ((Scheme.ΓSpecIso Γ(X, U₁)).inv ≫
        (X.homOfLE inf_le_left ≫ hU₁.isoSpec.hom).appTop ≫
        (U₁ ⊓ U₂).topIso.hom) a =
        X.presheaf.map (homOfLE inf_le_left : U₁ ⊓ U₂ ⟶ U₁).op a := by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc, htop_hom U₁ hU₁,
        Category.assoc]
      have hnat : (X.homOfLE inf_le_left).appTop ≫ (U₁ ⊓ U₂).topIso.hom =
          U₁.topIso.hom ≫ X.presheaf.map (homOfLE inf_le_left : U₁ ⊓ U₂ ⟶ U₁).op :=
        X.restrictFunctorΓ.hom.naturality (homOfLE inf_le_left : U₁ ⊓ U₂ ⟶ U₁).op
      rw [hnat, Iso.inv_hom_id_assoc]
    exact hlhs.symm.trans ((congrArg (fun f ↦ f a) happ).trans hrhs)
  have hφ_right : ∀ b : Γ(X, U₂),
      φ (1 ⊗ₜ[K] b) = X.presheaf.map (homOfLE inf_le_right : U₁ ⊓ U₂ ⟶ U₂).op b := by
    intro b
    have hcomp : δ' ≫ Spec.map (CommRingCat.ofHom
        ↑(Algebra.TensorProduct.includeRight (R := K) (A := Γ(X, U₁)) (B := Γ(X, U₂)))) =
        X.homOfLE inf_le_right ≫ hU₂.isoSpec.hom := by
      dsimp only [δ', e, e1, δ, g₁, g₂, pullback.map]
      rw [Category.assoc, Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_snd,
        pullback.lift_snd, pullback.lift_snd_assoc]
    have happ := congrArg (fun g : (U₁ ⊓ U₂).toScheme ⟶ Spec Γ(X, U₂) ↦
      (Scheme.ΓSpecIso Γ(X, U₂)).inv ≫ g.appTop ≫ (U₁ ⊓ U₂).topIso.hom) hcomp
    have hlhs : ((Scheme.ΓSpecIso Γ(X, U₂)).inv ≫
        (δ' ≫ Spec.map (CommRingCat.ofHom
          ↑(Algebra.TensorProduct.includeRight (R := K) (A := Γ(X, U₁))
            (B := Γ(X, U₂))))).appTop ≫
        (U₁ ⊓ U₂).topIso.hom) b = φ (1 ⊗ₜ[K] b) := by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    have hrhs : ((Scheme.ΓSpecIso Γ(X, U₂)).inv ≫
        (X.homOfLE inf_le_right ≫ hU₂.isoSpec.hom).appTop ≫
        (U₁ ⊓ U₂).topIso.hom) b =
        X.presheaf.map (homOfLE inf_le_right : U₁ ⊓ U₂ ⟶ U₂).op b := by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc, htop_hom U₂ hU₂,
        Category.assoc]
      have hnat : (X.homOfLE inf_le_right).appTop ≫ (U₁ ⊓ U₂).topIso.hom =
          U₂.topIso.hom ≫ X.presheaf.map (homOfLE inf_le_right : U₁ ⊓ U₂ ⟶ U₂).op :=
        X.restrictFunctorΓ.hom.naturality (homOfLE inf_le_right : U₁ ⊓ U₂ ⟶ U₂).op
      rw [hnat, Iso.inv_hom_id_assoc]
    exact hlhs.symm.trans ((congrArg (fun f ↦ f b) happ).trans hrhs)
  intro c
  obtain ⟨t, rfl⟩ := hφ_surj c
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨[(a, b)], ?_⟩
    have hmul : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : Γ(X, U₂))) * ((1 : Γ(X, U₁)) ⊗ₜ[K] b) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, map_mul, hφ_left a, hφ_right b, List.map_singleton, List.sum_singleton]
  | add x y hx hy =>
    obtain ⟨lx, hlx⟩ := hx
    obtain ⟨ly, hly⟩ := hy
    exact ⟨lx ++ ly, by rw [map_add, hlx, hly, List.map_append, List.sum_append]⟩

/-- **Hausdorff Separation of Berkovich Analytifications**: for any separated `K`-scheme `X`,
`X.BerkovichAnalytification K` is a Hausdorff (`T2Space`) topological space. -/
theorem t2Space_berkovichAnalytification {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsSeparated (X ↘ Spec (.of K))] : T2Space (X.BerkovichAnalytification K) := by
  refine ⟨fun p₁ p₂ hne ↦ ?_⟩
  by_cases hcomm : ∃ U : X.Opens, IsAffineOpen U ∧ p₁.point ∈ U ∧ p₂.point ∈ U
  · obtain ⟨U, hU, h1, h2⟩ := hcomm
    obtain ⟨f, hf⟩ := exists_evalNorm_ne_of_mem_affineOpen hU h1 h2 hne
    obtain ⟨V₁, V₂, hV₁, hV₂, hm₁, hm₂, hdisj⟩ := t2_separation hf
    refine ⟨{p | p.point ∈ U ∧ X.evalNorm K U f p ∈ V₁},
      {p | p.point ∈ U ∧ X.evalNorm K U f p ∈ V₂},
      TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨U, f, V₁, hV₁, rfl⟩),
      TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨U, f, V₂, hV₂, rfl⟩),
      ⟨h1, hm₁⟩, ⟨h2, hm₂⟩, ?_⟩
    rw [Set.disjoint_left]
    intro p ⟨_, hp₁⟩ ⟨_, hp₂⟩
    exact Set.disjoint_left.mp hdisj hp₁ hp₂
  · push Not at hcomm
    obtain ⟨_, ⟨U₁', hU₁, rfl⟩, h1, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p₁.point) isOpen_univ
    obtain ⟨_, ⟨U₂', hU₂, rfl⟩, h2, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p₂.point) isOpen_univ
    let U₁ : X.Opens := U₁'
    let U₂ : X.Opens := U₂'
    have h1not2 : p₁.point ∉ U₂ := fun h12 ↦ hcomm U₂ hU₂ h12 h2
    let _ : X.IsSeparated := ⟨by
      rw [← terminal.comp_from (X ↘ Spec (.of K))]
      infer_instance⟩
    have hU12 : IsAffineOpen (U₁ ⊓ U₂) := hU₁.inf hU₂
    let _ : IsAffine U₁ := hU₁
    let G := {g : Γ(X, U₁) // X.basicOpen g ≤ U₁ ⊓ U₂}
    have hcov : (U₁ ⊓ U₂ : Set X) ⊆ ⋃ g : G, (X.basicOpen g.1 : Set X) := by
      intro x hx
      obtain ⟨g, hgle, hxg⟩ := hU₁.exists_basicOpen_le (V := U₁ ⊓ U₂) ⟨x, hx⟩ hx.1
      exact Set.mem_iUnion.mpr ⟨⟨g, hgle⟩, hxg⟩
    obtain ⟨F, hF⟩ := hU12.isCompact.elim_finite_subcover
      (fun g : G ↦ (X.basicOpen g.1 : Set X)) (fun g ↦ (X.basicOpen g.1).isOpen) hcov
    let res₁ : Γ(X, U₁) →+* Γ(X, U₁ ⊓ U₂) :=
      (X.presheaf.map (homOfLE inf_le_left : U₁ ⊓ U₂ ⟶ U₁).op).hom
    let res₂ : Γ(X, U₂) →+* Γ(X, U₁ ⊓ U₂) :=
      (X.presheaf.map (homOfLE inf_le_right : U₁ ⊓ U₂ ⟶ U₂).op).hom
    have hspan : Ideal.span (Set.range fun g : F ↦ res₁ g.1.1) = ⊤ := by
      by_contra hne_top
      obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
      let q : PrimeSpectrum Γ(X, U₁ ⊓ U₂) := ⟨𝔪, h𝔪_max.isPrime⟩
      let x : X := hU12.fromSpec q
      have hx12 : x ∈ U₁ ⊓ U₂ := by
        rw [← SetLike.mem_coe, ← hU12.range_fromSpec]
        exact Set.mem_range_self q
      obtain ⟨g, hgF, hxg⟩ := Set.mem_iUnion₂.mp (hF hx12)
      have hnotmem : res₁ g.1 ∉ 𝔪 := by
        have hbo : x ∈ X.basicOpen (res₁ g.1) := by
          have heq : X.basicOpen (res₁ g.1) = (U₁ ⊓ U₂) ⊓ X.basicOpen g.1 := by simp [res₁]
          exact heq.symm ▸ ⟨hx12, hxg⟩
        have hpre : hU12.fromSpec ⁻¹ᵁ X.basicOpen (res₁ g.1) =
            PrimeSpectrum.basicOpen (res₁ g.1) := hU12.fromSpec_preimage_basicOpen (res₁ g.1)
        have hiff := (congrArg (fun S : (Spec Γ(X, U₁ ⊓ U₂)).Opens ↦ q ∈ S) hpre).to_iff
        exact (PrimeSpectrum.mem_basicOpen (res₁ g.1) q).mp (hiff.mp hbo)
      exact hnotmem (hle (Ideal.subset_span ⟨⟨g, hgF⟩, rfl⟩))
    have h1_mem : (1 : Γ(X, U₁ ⊓ U₂)) ∈ Ideal.span (Set.range fun g : F ↦ res₁ g.1.1) := by
      rw [hspan]; trivial
    rw [Ideal.mem_span_range_iff_exists_fun] at h1_mem
    obtain ⟨c_fun, hc_sum⟩ := h1_mem
    have hfac : ∀ g : F, ∃ l : List (Γ(X, U₁) × Γ(X, U₂)),
        c_fun g = (l.map fun ab ↦ res₁ ab.1 * res₂ ab.2).sum := fun g ↦
      surjective_tensor_to_inter_of_isSeparated (K := K) hU₁ hU₂ (c_fun g)
    choose l_fun hl_fun using hfac
    let pairs : List (Γ(X, U₁) × Γ(X, U₂)) :=
      (Finset.univ : Finset F).toList.flatMap fun g ↦
        (l_fun g).map fun ab ↦ (ab.1 * g.1.1, ab.2)
    have hpairs_sum : (pairs.map fun fe ↦ res₁ fe.1 * res₂ fe.2).sum = 1 := by
      have hsum_flatMap : ∀ (l : List F) (f : F → List Γ(X, U₁ ⊓ U₂)),
          (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := fun l f ↦ by
        induction l with
        | nil => simp
        | cons a t ih => simp [ih]
      have hsum_mul : ∀ (l : List Γ(X, U₁ ⊓ U₂)) (r : Γ(X, U₁ ⊓ U₂)),
          l.sum * r = (l.map (· * r)).sum := fun l r ↦ by
        induction l with
        | nil => simp
        | cons a t ih => simp [add_mul, ih]
      have h1 : (pairs.map fun fe ↦ res₁ fe.1 * res₂ fe.2).sum =
          ∑ g : F, c_fun g * res₁ g.1.1 := by
        dsimp only [pairs]
        rw [List.map_flatMap, hsum_flatMap]
        trans ((Finset.univ : Finset F).toList.map fun g ↦ c_fun g * res₁ g.1.1).sum
        · congr 1
          refine List.map_congr_left fun g _ ↦ ?_
          rw [hl_fun g, hsum_mul, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun ab _ ↦ ?_
          simp only [Function.comp_apply, map_mul]
          ring
        · rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
      rw [h1]
      simpa only [smul_eq_mul] using hc_sum
    have hpairs_zero : ∀ fe ∈ pairs, X.evalNorm K U₁ fe.1 p₁ = 0 := by
      intro fe hfe
      rw [List.mem_flatMap] at hfe
      obtain ⟨g, _, hmem⟩ := hfe
      rw [List.mem_map] at hmem
      obtain ⟨ab, _, rfl⟩ := hmem
      rw [X.evalNorm_mul U₁ ab.1 g.1.1 p₁]
      have hg0 : X.evalNorm K U₁ g.1.1 p₁ = 0 :=
        X.evalNorm_eq_zero_of_notMem_basicOpen g.1.1 fun hmem ↦ h1not2 (g.1.2 hmem).2
      rw [hg0, mul_zero]
    let M : ℝ := 1 + (pairs.map fun fe ↦ X.evalNorm K U₂ fe.2 p₂).sum
    have hM_ge : 1 ≤ M := by
      have hnn : 0 ≤ (pairs.map fun fe ↦ X.evalNorm K U₂ fe.2 p₂).sum :=
        List.sum_nonneg fun r hr ↦ by
          rw [List.mem_map] at hr
          obtain ⟨fe, _, rfl⟩ := hr
          exact X.evalNorm_nonneg U₂ fe.2 p₂
      linarith
    have hM_pos : 0 < M := by linarith
    have he_lt : ∀ fe ∈ pairs, X.evalNorm K U₂ fe.2 p₂ < M := by
      intro fe hfe
      have hle : X.evalNorm K U₂ fe.2 p₂ ≤ (pairs.map fun fe ↦ X.evalNorm K U₂ fe.2 p₂).sum :=
        List.single_le_sum (fun r hr ↦ by
          rw [List.mem_map] at hr; obtain ⟨xy, _, rfl⟩ := hr
          exact X.evalNorm_nonneg U₂ xy.2 p₂) _ (List.mem_map_of_mem hfe)
      linarith
    let W₁ : Set (X.BerkovichAnalytification K) :=
      {p | p.point ∈ U₁} ∩ ⋂ fe ∈ pairs, {p | p.point ∈ U₁ ∧ X.evalNorm K U₁ fe.1 p < (2 * M)⁻¹}
    let W₂ : Set (X.BerkovichAnalytification K) :=
      {p | p.point ∈ U₂} ∩ ⋂ fe ∈ pairs, {p | p.point ∈ U₂ ∧ X.evalNorm K U₂ fe.2 p < M}
    have hW₁_open : IsOpen W₁ :=
      (Scheme.BerkovichAnalytification.isOpen_preimage_point U₁).inter
        (pairs.finite_toSet.isOpen_biInter fun fe _ ↦
          TopologicalSpace.isOpen_generateFrom_of_mem
            (Or.inr ⟨U₁, fe.1, Set.Iio (2 * M)⁻¹, isOpen_Iio, rfl⟩))
    have hW₂_open : IsOpen W₂ :=
      (Scheme.BerkovichAnalytification.isOpen_preimage_point U₂).inter
        (pairs.finite_toSet.isOpen_biInter fun fe _ ↦
          TopologicalSpace.isOpen_generateFrom_of_mem
            (Or.inr ⟨U₂, fe.2, Set.Iio M, isOpen_Iio, rfl⟩))
    have hp₁W₁ : p₁ ∈ W₁ := by
      refine ⟨h1, Set.mem_iInter₂.mpr fun fe hfe ↦ ⟨h1, ?_⟩⟩
      rw [hpairs_zero fe hfe]
      positivity
    have hp₂W₂ : p₂ ∈ W₂ :=
      ⟨h2, Set.mem_iInter₂.mpr fun fe hfe ↦ ⟨h2, he_lt fe hfe⟩⟩
    refine ⟨W₁, W₂, hW₁_open, hW₂_open, hp₁W₁, hp₂W₂, ?_⟩
    rw [Set.disjoint_left]
    intro p ⟨hpU₁, hp1⟩ ⟨hpU₂, hp2⟩
    have hp12 : p.point ∈ U₁ ⊓ U₂ := ⟨hpU₁, hpU₂⟩
    have hle_half : X.evalNorm K (U₁ ⊓ U₂) 1 p ≤ (2 : ℝ)⁻¹ := by
      rw [← hpairs_sum]
      refine evalNorm_list_sum_le (U₁ ⊓ U₂) pairs (fun fe ↦ res₁ fe.1 * res₂ fe.2) p
        (by positivity) fun fe hfe ↦ ?_
      rw [X.evalNorm_mul (U₁ ⊓ U₂)]
      have h1res : X.evalNorm K (U₁ ⊓ U₂) (res₁ fe.1) p = X.evalNorm K U₁ fe.1 p :=
        X.evalNorm_res (inf_le_left : U₁ ⊓ U₂ ≤ U₁) fe.1 hp12
      have h2res : X.evalNorm K (U₁ ⊓ U₂) (res₂ fe.2) p = X.evalNorm K U₂ fe.2 p :=
        X.evalNorm_res (inf_le_right : U₁ ⊓ U₂ ≤ U₂) fe.2 hp12
      rw [h1res, h2res]
      have hlt1 : X.evalNorm K U₁ fe.1 p < (2 * M)⁻¹ := (Set.mem_iInter₂.mp hp1 fe hfe).2
      have hlt2 : X.evalNorm K U₂ fe.2 p < M := (Set.mem_iInter₂.mp hp2 fe hfe).2
      calc X.evalNorm K U₁ fe.1 p * X.evalNorm K U₂ fe.2 p
          ≤ (2 * M)⁻¹ * M :=
            mul_le_mul hlt1.le hlt2.le (X.evalNorm_nonneg U₂ fe.2 p) (by positivity)
        _ = (2 : ℝ)⁻¹ := by field_simp
    rw [X.evalNorm_one hp12] at hle_half
    linarith

end BerkovichT2

/-! ### Part 2: Radon Regularity of Pushforwards and Riesz–Markov Uniqueness -/

section MeasureRegularity

/-- Pushforward of a finite regular Borel measure along a continuous map into a Hausdorff space
is regular. -/
theorem measure_regular_map_of_continuous {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] [μ.Regular] {f : α → β} (hf : Continuous f) :
    (Measure.map f μ).Regular := by
  have _ : IsFiniteMeasure (Measure.map f μ) := Measure.isFiniteMeasure_map μ f
  have _ : μ.InnerRegular := by
    refine ⟨fun s hs r hr ↦ ?_⟩
    exact hs.exists_lt_isCompact_of_ne_top (measure_ne_top μ s) hr
  have hIR : (Measure.map f μ).InnerRegular := Measure.InnerRegular.map_of_continuous hf
  have hOR : (Measure.map f μ).OuterRegular := by
    refine ⟨fun A hA r hr ↦ ?_⟩
    set ν := Measure.map f μ
    by_cases htop : r = ∞
    · exact ⟨Set.univ, Set.subset_univ A, isOpen_univ, htop ▸ measure_lt_top ν Set.univ⟩
    by_cases h0 : ν Aᶜ = 0
    · refine ⟨Set.univ, Set.subset_univ A, isOpen_univ, ?_⟩
      rwa [← measure_add_measure_compl hA, h0, add_zero]
    have hε : 0 < r - ν A := tsub_pos_of_lt hr
    have hlt_compl : ν Aᶜ - (r - ν A) < ν Aᶜ :=
      ENNReal.sub_lt_self (measure_ne_top ν Aᶜ) h0 hε.ne'
    obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ := hIR.innerRegular hA.compl _ hlt_compl
    refine ⟨Kᶜ, Set.subset_compl_comm.mp hK_sub, hK_comp.isClosed.isOpen_compl, ?_⟩
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have h1 : ν Kᶜ + ν K = ν A + ν Aᶜ := by
      rw [add_comm, measure_add_measure_compl hK_meas, measure_add_measure_compl hA]
    have hK_add : ν Aᶜ < ν K + (r - ν A) := by
      rcases le_or_gt (r - ν A) (ν Aᶜ) with hle | hlt
      · have hadd : (ν Aᶜ - (r - ν A)) + (r - ν A) < ν K + (r - ν A) :=
          ENNReal.add_lt_add_right (ENNReal.sub_ne_top htop) hK_lt
        rwa [tsub_add_cancel_of_le hle] at hadd
      · exact hlt.trans_le le_add_self
    have hK_fin : ν K ≠ ∞ := measure_ne_top ν K
    have hA_fin : ν A ≠ ∞ := measure_ne_top ν A
    have hsum_lt : ν Kᶜ + ν K < r + ν K := by
      calc ν Kᶜ + ν K
          = ν A + ν Aᶜ := h1
        _ < ν A + (ν K + (r - ν A)) := ENNReal.add_lt_add_left hA_fin hK_add
        _ = (ν A + (r - ν A)) + ν K := by ring
        _ = r + ν K := by rw [add_tsub_cancel_of_le hr.le]
    exact (ENNReal.add_lt_add_iff_right hK_fin).mp hsum_lt
  exact ⟨fun U hU r hr ↦ hIR.innerRegular hU.measurableSet r hr⟩

/-- On a compact Hausdorff space, two finite regular Borel measures that assign the same Lebesgue
integral to every nonnegative bounded continuous function are equal. -/
theorem measure_eq_of_testAgainstNN_eq {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] [MeasurableSpace α] [BorelSpace α] {μ ν : Measure α}
    [μ.Regular] [ν.Regular]
    (h : ∀ f : BoundedContinuousFunction α ℝ≥0,
      ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ x, (f x : ℝ≥0∞) ∂ν) : μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  let g : BoundedContinuousFunction α ℝ≥0 := BoundedContinuousFunction.mkOfCompact f.toContinuousMap
  have hlint := h g
  have h1 : (∫ x, (f x : ℝ) ∂μ) = (∫⁻ x, (g x : ℝ≥0∞) ∂μ).toReal := by
    have hint : Integrable (fun x ↦ (f x : ℝ)) μ :=
      (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ NNReal.coe_nonneg _)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    simp [g, ENNReal.ofReal_coe_nnreal]
  have h2 : (∫ x, (f x : ℝ) ∂ν) = (∫⁻ x, (g x : ℝ≥0∞) ∂ν).toReal := by
    have hint : Integrable (fun x ↦ (f x : ℝ)) ν :=
      (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ NNReal.coe_nonneg _)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    simp [g, ENNReal.ofReal_coe_nnreal]
  rw [h1, h2, hlint]

end MeasureRegularity

end AlgebraicGeometry
