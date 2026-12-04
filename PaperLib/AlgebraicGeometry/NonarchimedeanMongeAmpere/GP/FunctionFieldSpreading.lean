module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.FiniteType
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Function-Field Separation and Spreading-Out over Noetherian Subrings

Given an integral proper `K`-variety `X` over a nontrivially normed ultrametric field `K`, this
module constructs:

1. For any two distinct Berkovich points `p₁ ≠ p₂ ∈ X^{\mathrm{an}}` lying over `genericPoint X`,
   a nonzero rational function `f ∈ K(X)` with `p₁(f) < 1 < p₂(f)`.
2. For any rational function `f ∈ K(X)`, a Noetherian subring `R₀' ⊆ K°` and an integral separated
   quasi-compact locally finite-type `Spec R₀'`-scheme `X₁'` spreading out `X` (i.e. `X` is the
   base change of `X₁'` to `Spec K°`) such that `f` lies in the image of `K(X₁') ⟶ K(X)`.

## Main results

- `AlgebraicGeometry.isPullback_of_mono_fac`
- `AlgebraicGeometry.isNoetherianRing_closure_union_finset`
- `AlgebraicGeometry.eval_base_seminorm`
- `AlgebraicGeometry.exists_functionField_lt_one_lt`
- `AlgebraicGeometry.exists_spreadingOut_with_functionField_elem`
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section FunctionFieldSpreading

/-- If `ι : Z ⟶ P` is a monomorphism and `g : X ⟶ P` factors as `gZ ≫ ι`, then a pullback
square along `fP : P ⟶ S` remains a pullback square after restricting along `ι`. -/
theorem isPullback_of_mono_fac {X Z P T S : Scheme.{u}}
    {g : X ⟶ P} {fX : X ⟶ T} {fP : P ⟶ S} {h : T ⟶ S}
    (hpb : IsPullback g fX fP h) {ι : Z ⟶ P} [Mono ι]
    (gZ : X ⟶ Z) (hg : gZ ≫ ι = g) :
    IsPullback gZ fX (ι ≫ fP) h := by
  have hw : gZ ≫ (ι ≫ fP) = fX ≫ h := by rw [← Category.assoc, hg, hpb.w]
  let Q := pullback (ι ≫ fP) h
  let s : X ⟶ Q := pullback.lift gZ fX hw
  let r : Q ⟶ X := hpb.lift (pullback.fst (ι ≫ fP) h ≫ ι) (pullback.snd (ι ≫ fP) h)
    (by rw [Category.assoc, pullback.condition])
  have hsr : s ≫ r = 𝟙 X := by
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, ← Category.assoc, pullback.lift_fst, hg, Category.id_comp]
    · rw [Category.assoc, hpb.lift_snd, pullback.lift_snd, Category.id_comp]
  have hrs : r ≫ s = 𝟙 Q := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (cancel_mono ι).mp
      rw [Category.assoc, hg, hpb.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, hpb.lift_snd, Category.id_comp]
  have _ : IsIso s := ⟨⟨r, hsr, hrs⟩⟩
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso s) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

/-- Adjoining a finite subset `S` of `R` to a Noetherian subring `R₀ ⊆ R` yields a Noetherian
subring `R₀' ⊆ R` containing `R₀` and `S`. -/
theorem isNoetherianRing_closure_union_finset {R : Type u} [CommRing R]
    (R₀ : Subring R) [IsNoetherianRing R₀] (S : Finset R) :
    let R₀' : Subring R := Subring.closure ((R₀ : Set R) ∪ (S : Set R))
    R₀ ≤ R₀' ∧ (S : Set R) ⊆ R₀' ∧ IsNoetherianRing R₀' := by
  classical
  let R₀' : Subring R := Subring.closure ((R₀ : Set R) ∪ (S : Set R))
  have hle : R₀ ≤ R₀' := fun x hx ↦ Subring.subset_closure (Or.inl hx)
  have hS : (S : Set R) ⊆ R₀' := fun x hx ↦ Subring.subset_closure (Or.inr hx)
  let _ : Algebra R₀ R₀' := (Subring.inclusion hle).toAlgebra
  have hft : Algebra.FiniteType R₀ R₀' := by
    refine ⟨⟨S.attach.image fun x ↦ ⟨x.1, hS x.2⟩, ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    let T : Subring R := (Algebra.adjoin R₀
      ((S.attach.image fun x ↦ (⟨x.1, hS x.2⟩ : R₀') : Finset R₀') : Set R₀')).toSubring.map
      R₀'.subtype
    have hR₀T : (R₀ : Set R) ⊆ T := by
      intro r hr
      refine ⟨algebraMap R₀ R₀' ⟨r, hr⟩, Subalgebra.algebraMap_mem _ _, rfl⟩
    have hST : (S : Set R) ⊆ T := by
      intro s hs
      refine ⟨⟨s, hS hs⟩, Algebra.subset_adjoin ?_, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    have hcl : R₀' ≤ T := Subring.closure_le.mpr (Set.union_subset hR₀T hST)
    obtain ⟨b, hb, hba⟩ := hcl a.2
    have heq : b = a := Subtype.ext hba
    rwa [← heq]
  exact ⟨hle, hS, Algebra.FiniteType.isNoetherianRing R₀ R₀'⟩

/-- Every element of `B ⊗[R₀] R` comes from `B ⊗[R₀] R₀'` for some finite subset `S ⊆ R` adjoined
to `R₀`. -/
private lemma exists_finset_mem_range_tensor_map {R : Type u} [CommRing R]
    (R₀ : Subring R) (B : Type u) [CommRing B] [Algebra R₀ B] (z : B ⊗[R₀] R) :
    ∃ S : Finset R, ∀ (R₀' : Subring R) (hR₀ : R₀ ≤ R₀'), (S : Set R) ⊆ R₀' →
      let _ : Algebra R₀ R₀' := (Subring.inclusion hR₀).toAlgebra
      let _ : IsScalarTower R₀ R₀' R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      z ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id R₀ B)
        (IsScalarTower.toAlgHom R₀ R₀' R)) := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul b r =>
    refine ⟨{r}, fun R₀' hR₀ hS ↦ ?_⟩
    let _ : Algebra R₀ R₀' := (Subring.inclusion hR₀).toAlgebra
    let _ : IsScalarTower R₀ R₀' R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hr : r ∈ R₀' := hS (by simp)
    refine ⟨b ⊗ₜ[R₀] ⟨r, hr⟩, ?_⟩
    simp
    rfl
  | add x y hx hy =>
    obtain ⟨Sx, hSx⟩ := hx
    obtain ⟨Sy, hSy⟩ := hy
    refine ⟨Sx ∪ Sy, fun R₀' hR₀ hS ↦ ?_⟩
    let _ : Algebra R₀ R₀' := (Subring.inclusion hR₀).toAlgebra
    let _ : IsScalarTower R₀ R₀' R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨x', hx'⟩ := hSx R₀' hR₀ (fun t ht ↦ hS (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_coe.mp ht))))
    obtain ⟨y', hy'⟩ := hSy R₀' hR₀ (fun t ht ↦ hS (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_coe.mp ht))))
    exact ⟨x' + y', by rw [map_add, hx', hy']⟩

private lemma residueFieldFromBase_eq_algebraMap {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] (x : X) (c : K) :
    X.residueFieldFromBase K x c = algebraMap K (X.residueField x) c := by
  rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X x, Algebra.compHom_algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
  rfl

/-- Evaluating a generic Berkovich point `p` at `algebraMap K X.functionField c` gives `‖c‖`. -/
theorem eval_base_seminorm {K : Type u} [NormedField K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    (p : X.BerkovichAnalytification K) (hp : p.point = genericPoint X) (c : K) :
    p.seminorm ((X.residueFieldCongr hp.symm).hom
      ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c))) = ‖c‖ := by
  have hresK : (X.residue (genericPoint X)).hom (algebraMap K X.functionField c) =
      algebraMap K (X.residueField (genericPoint X)) c := by
    change (X.residue (genericPoint X)) (algebraMap K X.functionField c) = _
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_apply,
      Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
      RingHom.comp_apply, Scheme.residue_baseRingToStalk]
    rfl
  have hmap : (X.residueFieldCongr hp.symm).hom
      ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c)) =
      X.residueFieldFromBase K p.point c := by
    rw [hresK, residueFieldFromBase_eq_algebraMap]
    have hgen : ∀ {x y : X} (h : x = y),
        (X.residueFieldCongr h).hom (algebraMap K (X.residueField x) c) =
          algebraMap K (X.residueField y) c := by
      rintro x _ rfl; simp
    exact hgen hp.symm
  rw [hmap]
  exact p.extends_norm c

/-- Given two distinct Berkovich points `p₁ ≠ p₂ ∈ X^{\mathrm{an}}` both over `genericPoint X`,
there is a nonzero rational function `f ∈ K(X)` with `p₁(f) < 1 < p₂(f)`. -/
theorem exists_functionField_lt_one_lt {K : Type u} [NontriviallyNormedField K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    {p₁ p₂ : X.BerkovichAnalytification K} (hne : p₁ ≠ p₂)
    (h₁ : p₁.point = genericPoint X) (h₂ : p₂.point = genericPoint X) :
    let v₁ : MulRingSeminorm X.functionField :=
      p₁.seminorm.comp (((X.residueFieldCongr h₁.symm).hom).hom.comp
        (X.residue (genericPoint X)).hom)
    let v₂ : MulRingSeminorm X.functionField :=
      p₂.seminorm.comp (((X.residueFieldCongr h₂.symm).hom).hom.comp
        (X.residue (genericPoint X)).hom)
    ∃ f : X.functionField, f ≠ 0 ∧ v₁ f < 1 ∧ 1 < v₂ f := by
  let v₁ : MulRingSeminorm X.functionField :=
    p₁.seminorm.comp (((X.residueFieldCongr h₁.symm).hom).hom.comp
      (X.residue (genericPoint X)).hom)
  let v₂ : MulRingSeminorm X.functionField :=
    p₂.seminorm.comp (((X.residueFieldCongr h₂.symm).hom).hom.comp
      (X.residue (genericPoint X)).hom)
  have hne_v : ∃ a : X.functionField, v₁ a ≠ v₂ a := by
    by_contra hall
    push Not at hall
    apply hne
    refine Scheme.BerkovichAnalytification.ext (h₁.trans h₂.symm) fun x ↦ ?_
    let g₁ : X.functionField →+* X.residueField p₁.point :=
      ((X.residueFieldCongr h₁.symm).hom).hom.comp (X.residue (genericPoint X)).hom
    have hg₁_surj : Function.Surjective g₁ :=
      (ConcreteCategory.bijective_of_isIso (X.residueFieldCongr h₁.symm).hom).surjective.comp
        Ideal.Quotient.mk_surjective
    obtain ⟨b, rfl⟩ := hg₁_surj x
    refine (hall b).trans ?_
    change p₂.seminorm _ = p₂.seminorm _
    congr 1
    have hcongr : ∀ {x y z : X} (hxy : x = y) (hyz : y = z) (u : X.residueField x),
        (X.residueFieldCongr (hxy.trans hyz)).hom u =
          (X.residueFieldCongr hyz).hom ((X.residueFieldCongr hxy).hom u) := by
      rintro x _ _ rfl rfl u; simp
    simpa [g₁] using hcongr h₁.symm (h₁.trans h₂.symm) ((X.residue (genericPoint X)).hom b)
  obtain ⟨a₀, ha₀_ne⟩ := hne_v
  have hv_pos : ∀ (v : MulRingSeminorm X.functionField) {z : X.functionField},
      z ≠ 0 → 0 < v z := by
    intro v z hz
    have hmul : v z * v z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    have hne0 : v z ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact lt_of_le_of_ne (apply_nonneg v z) hne0.symm
  have hv_inv : ∀ (v : MulRingSeminorm X.functionField) {z : X.functionField},
      z ≠ 0 → v z⁻¹ = (v z)⁻¹ := by
    intro v z hz
    have hmul : v z * v z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hex_lt : ∃ a : X.functionField, a ≠ 0 ∧ v₁ a < v₂ a := by
    have ha₀0 : a₀ ≠ 0 := fun h ↦ ha₀_ne (by simp [h])
    rcases lt_or_gt_of_ne ha₀_ne with hlt | hgt
    · exact ⟨a₀, ha₀0, hlt⟩
    · refine ⟨a₀⁻¹, inv_ne_zero ha₀0, ?_⟩
      rw [hv_inv v₁ ha₀0, hv_inv v₂ ha₀0]
      exact inv_strictAnti₀ (hv_pos v₂ ha₀0) hgt
  obtain ⟨a, ha0, hlt⟩ := hex_lt
  have hv₁a : 0 < v₁ a := hv_pos v₁ ha0
  have hv₂a : 0 < v₂ a := hv_pos v₂ ha0
  obtain ⟨x, hx1⟩ := NormedField.exists_one_lt_norm K
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx1; linarith
  have hnx0 : 0 < ‖x‖ := by linarith
  have hratio : 1 < v₂ a / v₁ a := (one_lt_div hv₁a).mpr hlt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖x‖ hratio
  let k : ℤ := ⌊Real.logb ‖x‖ (v₁ a ^ N)⌋ + 1
  have hpow1_pos : 0 < v₁ a ^ N := pow_pos hv₁a N
  have hlog_lt : Real.logb ‖x‖ (v₁ a ^ N) < (k : ℝ) := by
    exact_mod_cast Int.lt_floor_add_one (Real.logb ‖x‖ (v₁ a ^ N))
  have hk_le : (k : ℝ) ≤ Real.logb ‖x‖ (v₁ a ^ N) + 1 := by
    have := Int.floor_le (Real.logb ‖x‖ (v₁ a ^ N))
    push_cast [k]
    linarith
  have hbase : ‖x‖ ^ Real.logb ‖x‖ (v₁ a ^ N) = v₁ a ^ N :=
    Real.rpow_logb hnx0 (ne_of_gt hx1) hpow1_pos
  have hlt1 : v₁ a ^ N < ‖x‖ ^ (k : ℝ) := by
    rw [← hbase]
    exact Real.rpow_lt_rpow_of_exponent_lt hx1 hlog_lt
  have hlt2 : ‖x‖ ^ (k : ℝ) < v₂ a ^ N := by
    calc ‖x‖ ^ (k : ℝ)
        ≤ ‖x‖ ^ (Real.logb ‖x‖ (v₁ a ^ N) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le hk_le
      _ = ‖x‖ ^ Real.logb ‖x‖ (v₁ a ^ N) * ‖x‖ := by
          rw [Real.rpow_add hnx0, Real.rpow_one]
      _ = v₁ a ^ N * ‖x‖ := by rw [hbase]
      _ < v₁ a ^ N * (v₂ a / v₁ a) ^ N := mul_lt_mul_of_pos_left hN hpow1_pos
      _ = v₂ a ^ N := by
          rw [div_pow, mul_div_cancel₀ _ (ne_of_gt hpow1_pos)]
  have hnorm_zpow : ‖x ^ (-k)‖ = (‖x‖ ^ (k : ℝ))⁻¹ := by
    rw [norm_zpow, zpow_neg, Real.rpow_intCast]
  let f : X.functionField := algebraMap K X.functionField (x ^ (-k)) * a ^ N
  have hf0 : f ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr (zpow_ne_zero _ hx0))
      (pow_ne_zero N ha0)
  have hck_pos : 0 < ‖x‖ ^ (k : ℝ) := Real.rpow_pos_of_pos hnx0 _
  have hv₁f : v₁ f < 1 := by
    change v₁ (algebraMap K X.functionField (x ^ (-k)) * a ^ N) < 1
    rw [map_mul, map_pow,
      show v₁ (algebraMap K X.functionField (x ^ (-k))) = ‖x ^ (-k)‖ from
        eval_base_seminorm p₁ h₁ (x ^ (-k)),
      hnorm_zpow, inv_mul_lt_iff₀ hck_pos, mul_one]
    exact hlt1
  have hv₂f : 1 < v₂ f := by
    change 1 < v₂ (algebraMap K X.functionField (x ^ (-k)) * a ^ N)
    rw [map_mul, map_pow,
      show v₂ (algebraMap K X.functionField (x ^ (-k))) = ‖x ^ (-k)‖ from
        eval_base_seminorm p₂ h₂ (x ^ (-k)),
      hnorm_zpow, lt_inv_mul_iff₀ hck_pos, mul_one]
    exact hlt2
  exact ⟨f, hf0, hv₁f, hv₂f⟩

/-- Enlarging the Noetherian base subring `R₀ ⊆ K°` to `R₀' ≥ R₀`: if `X` is the base change of an
integral separated quasi-compact locally finite-type `Spec R₀`-scheme `X₁`, taking the
scheme-theoretic image of `X` in `X₁ ×_{Spec R₀} Spec R₀'` produces an integral separated
quasi-compact locally finite-type `Spec R₀'`-scheme `X₁'` whose base change is still `X`. -/
private lemma exists_spreadingOut_of_subring_le {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {R₀ R₀' : Subring (NormedField.valuationSubring K)} (hle : R₀ ≤ R₀')
    [IsNoetherianRing R₀']
    {X₁ : Scheme.{u}}
    (f₀ : X₁ ⟶ Spec (.of R₀)) [IsSeparated f₀] [QuasiCompact f₀] [LocallyOfFiniteType f₀]
    (g : X ⟶ X₁)
    (hpb : IsPullback g ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
      f₀ (Spec.map (CommRingCat.ofHom R₀.subtype))) :
    ∃ (X₁' : Scheme.{u}) (_ : IsIntegral X₁')
      (f₀' : X₁' ⟶ Spec (.of R₀')) (_ : IsSeparated f₀') (_ : QuasiCompact f₀')
      (_ : LocallyOfFiniteType f₀') (q : X₁' ⟶ X₁) (g' : X ⟶ X₁')
      (_ : IsSchemeTheoreticallyDominant g'),
      g' ≫ q = g ∧
      q ≫ f₀ = f₀' ≫ Spec.map (CommRingCat.ofHom (Subring.inclusion hle)) ∧
      IsPullback g' ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
        f₀' (Spec.map (CommRingCat.ofHom R₀'.subtype)) := by
  let R := NormedField.valuationSubring K
  let i₀ : Spec (.of R) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom R₀.subtype)
  let i₀' : Spec (.of R) ⟶ Spec (.of R₀') := Spec.map (CommRingCat.ofHom R₀'.subtype)
  let i₀₁ : Spec (.of R₀') ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (Subring.inclusion hle))
  have hi_comp : i₀' ≫ i₀₁ = i₀ := by
    dsimp only [i₀, i₀', i₀₁]
    rw [← Spec.map_comp]
    congr 1
  let P := pullback f₀ i₀₁
  let gP : X ⟶ P := pullback.lift g (((X ↘ Spec (.of K)) ≫
    NormedField.specValuationSubringMap K) ≫ i₀') (by rw [Category.assoc, hi_comp]; exact hpb.w)
  have hpbP : IsPullback gP ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
      (pullback.snd f₀ i₀₁) i₀' := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f₀ i₀₁) (h₂₂ := i₀₁) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f₀ i₀₁)
    simpa only [gP, pullback.lift_fst, hi_comp] using hpb
  have _ : IsSeparated (pullback.snd f₀ i₀₁) := inferInstance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have _ : P.IsSeparated := Scheme.IsSeparated.of_isSeparated (pullback.snd f₀ i₀₁)
  have _ : QuasiCompact gP := quasiCompact_of_compactSpace gP
  let X₁' : Scheme.{u} := gP.image
  let ι' : X₁' ⟶ P := gP.imageι
  let g' : X ⟶ X₁' := gP.toImage
  have hInt' : IsIntegral X₁' := isIntegral_of_isSchemeTheoreticallyDominant g'
  let f₀' : X₁' ⟶ Spec (.of R₀') := ι' ≫ pullback.snd f₀ i₀₁
  let q : X₁' ⟶ X₁ := ι' ≫ pullback.fst f₀ i₀₁
  have hpb' : IsPullback g' ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
      f₀' i₀' := isPullback_of_mono_fac hpbP g' (Scheme.Hom.toImage_imageι gP)
  have hgq : g' ≫ q = g := by
    dsimp only [q]
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, pullback.lift_fst]
  have hqf : q ≫ f₀ = f₀' ≫ i₀₁ := by
    dsimp only [q, f₀']
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact ⟨X₁', hInt', f₀', inferInstance, inferInstance, inferInstance, q, g', inferInstance,
    hgq, hqf, hpb'⟩

/-- Helper matching `g'.appLE` with the tensor-product base-change map on an affine open `U₁'`. -/
private lemma appLE_eq_tensor_map {R : Type u} [CommRing R] {R₀ R₀' : Subring R}
    (hle : R₀ ≤ R₀') {X X₁ X₁' : Scheme.{u}}
    {f₀ : X₁ ⟶ Spec (.of R₀)} {f₀' : X₁' ⟶ Spec (.of R₀')}
    {g : X ⟶ X₁} {q : X₁' ⟶ X₁} {g' : X ⟶ X₁'}
    {fX : X ⟶ Spec (.of R)} (hgq : g' ≫ q = g)
    (hqf : q ≫ f₀ = f₀' ≫ Spec.map (CommRingCat.ofHom (Subring.inclusion hle)))
    (hpb' : IsPullback g' fX f₀' (Spec.map (CommRingCat.ofHom R₀'.subtype)))
    {U₁ : X₁.Opens} (hU₁ : IsAffineOpen U₁) {U : X.Opens} (hU : U = g ⁻¹ᵁ U₁)
    {φ₁ : CommRingCat.of R₀ ⟶ Γ(X₁, U₁)} (hφ₁ : Spec.map φ₁ = hU₁.fromSpec ≫ f₀)
    (eU : let _ : Algebra R₀ Γ(X₁, U₁) := φ₁.hom.toAlgebra
          U.toScheme ≅ Spec (.of (Γ(X₁, U₁) ⊗[R₀] R)))
    (heU_fst : let _ : Algebra R₀ Γ(X₁, U₁) := φ₁.hom.toAlgebra
               eU.hom ≫ Spec.map (CommRingCat.ofHom
                 (Algebra.TensorProduct.includeLeftRingHom
                   (R := R₀) (A := Γ(X₁, U₁)) (B := R))) =
                 (X.isoOfEq hU).hom ≫ (g ∣_ U₁) ≫ hU₁.isoSpec.hom)
    (heU_snd : let _ : Algebra R₀ Γ(X₁, U₁) := φ₁.hom.toAlgebra
               eU.hom ≫ Spec.map (CommRingCat.ofHom
                 (AlgHom.toRingHom (Algebra.TensorProduct.includeRight
                   (R := R₀) (A := Γ(X₁, U₁)) (B := R)))) =
                 U.ι ≫ fX) :
    let _ : Algebra R₀ Γ(X₁, U₁) := φ₁.hom.toAlgebra
    let _ : Algebra R₀ R₀' := (Subring.inclusion hle).toAlgebra
    let _ : IsScalarTower R₀ R₀' R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let U₁' : X₁'.Opens := q ⁻¹ᵁ U₁
    let hU_eq : g' ⁻¹ᵁ U₁' = U := by
      change g' ⁻¹ᵁ (q ⁻¹ᵁ U₁) = U
      rw [← Scheme.Hom.comp_preimage, hgq, hU]
    let eΓ : Γ(X, U) ≅ CommRingCat.of (Γ(X₁, U₁) ⊗[R₀] R) :=
      U.topIso.symm ≪≫ (Scheme.Γ.mapIso eU.op).symm ≪≫
        Scheme.ΓSpecIso (.of (Γ(X₁, U₁) ⊗[R₀] R))
    ∃ toU₁' : CommRingCat.of (Γ(X₁, U₁) ⊗[R₀] R₀') ⟶ Γ(X₁', U₁'),
      ∀ z : Γ(X₁, U₁) ⊗[R₀] R₀',
        g'.appLE U₁' U (le_of_eq hU_eq.symm) (toU₁' z) =
          eΓ.inv (Algebra.TensorProduct.map (AlgHom.id R₀ Γ(X₁, U₁))
            (IsScalarTower.toAlgHom R₀ R₀' R) z) := by
  let _ : Algebra R₀ Γ(X₁, U₁) := φ₁.hom.toAlgebra
  let _ : Algebra R₀ R₀' := (Subring.inclusion hle).toAlgebra
  let _ : IsScalarTower R₀ R₀' R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let U₁' : X₁'.Opens := q ⁻¹ᵁ U₁
  have hU_eq : g' ⁻¹ᵁ U₁' = U := by
    change g' ⁻¹ᵁ (q ⁻¹ᵁ U₁) = U
    rw [← Scheme.Hom.comp_preimage, hgq, hU]
  let eΓ : Γ(X, U) ≅ CommRingCat.of (Γ(X₁, U₁) ⊗[R₀] R) :=
    U.topIso.symm ≪≫ (Scheme.Γ.mapIso eU.op).symm ≪≫ Scheme.ΓSpecIso (.of (Γ(X₁, U₁) ⊗[R₀] R))
  let map_t : Γ(X₁, U₁) ⊗[R₀] R₀' →+* Γ(X₁, U₁) ⊗[R₀] R :=
    (Algebra.TensorProduct.map (AlgHom.id R₀ Γ(X₁, U₁)) (IsScalarTower.toAlgHom R₀ R₀' R)).toRingHom
  let hqU : U₁'.toScheme ⟶ Spec (.of (Γ(X₁, U₁) ⊗[R₀] R₀')) :=
    pullback.lift ((q ∣_ U₁) ≫ hU₁.isoSpec.hom) (U₁'.ι ≫ f₀') (by
      rw [Category.assoc]
      change (q ∣_ U₁) ≫ hU₁.isoSpec.hom ≫ Spec.map φ₁ =
        (U₁'.ι ≫ f₀') ≫ Spec.map (CommRingCat.ofHom (Subring.inclusion hle))
      rw [hφ₁, Category.assoc, hU₁.isoSpec_hom_fromSpec_assoc,
        morphismRestrict_ι_assoc, hqf]) ≫
      (pullbackSpecIso R₀ Γ(X₁, U₁) R₀').hom
  have hcomm_tensor : (g' ∣_ U₁') ≫ hqU =
      (X.isoOfEq hU_eq).hom ≫ eU.hom ≫ Spec.map (CommRingCat.ofHom map_t) := by
    apply (cancel_mono (pullbackSpecIso R₀ Γ(X₁, U₁) R₀').inv).mp
    simp only [hqU, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [pullback.lift_fst, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      have hL : (g' ∣_ U₁') ≫ (q ∣_ U₁) = (X.isoOfEq hU_eq).hom ≫ (X.isoOfEq hU).hom ≫
          (g ∣_ U₁) := by
        apply (cancel_mono U₁.ι).mp
        simp only [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
        change g' ∣_ U₁' ≫ U₁'.ι ≫ q = (g' ⁻¹ᵁ U₁').ι ≫ g
        rw [morphismRestrict_ι_assoc, hgq]
      rw [← Category.assoc, hL, Category.assoc, Category.assoc, ← heU_fst]
      congr 2
    · simp only [Category.assoc]
      rw [pullback.lift_snd, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      have hR_snd : (g' ∣_ U₁') ≫ U₁'.ι ≫ f₀' =
          (X.isoOfEq hU_eq).hom ≫ (U.ι ≫ fX) ≫ Spec.map (CommRingCat.ofHom R₀'.subtype) := by
        rw [morphismRestrict_ι_assoc, Category.assoc, hpb'.w, Scheme.isoOfEq_hom_ι_assoc]
      rw [hR_snd, ← heU_snd, Category.assoc, ← Spec.map_comp]
      congr 3
  let toU₁' : CommRingCat.of (Γ(X₁, U₁) ⊗[R₀] R₀') ⟶ Γ(X₁', U₁') :=
    (Scheme.ΓSpecIso (.of (Γ(X₁, U₁) ⊗[R₀] R₀'))).inv ≫ hqU.appTop ≫ U₁'.topIso.hom
  refine ⟨toU₁', fun z ↦ ?_⟩
  have h1 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hcomm_tensor)
    ((Scheme.ΓSpecIso (.of (Γ(X₁, U₁) ⊗[R₀] R₀'))).inv z)
  rw [Scheme.Hom.comp_appTop (g' ∣_ U₁') hqU,
    Scheme.Hom.comp_appTop (X.isoOfEq hU_eq).hom (eU.hom ≫ Spec.map (CommRingCat.ofHom map_t)),
    Scheme.Hom.comp_appTop eU.hom (Spec.map (CommRingCat.ofHom map_t))] at h1
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom map_t)).symm z
  have h2 : (g' ∣_ U₁').appTop (hqU.appTop ((Scheme.ΓSpecIso (.of (Γ(X₁, U₁) ⊗[R₀] R₀'))).inv z)) =
      (X.isoOfEq hU_eq).hom.appTop (eU.hom.appTop
        ((Scheme.ΓSpecIso (.of (Γ(X₁, U₁) ⊗[R₀] R))).inv (map_t z))) := by
    simp only [ConcreteCategory.comp_apply] at h1 hnat
    rw [h1, hnat]
    rfl
  have hres : U₁'.topIso.hom ≫ g'.appLE U₁' U (le_of_eq hU_eq.symm) =
      (g' ∣_ U₁').appTop ≫ (X.isoOfEq hU_eq).inv.appTop ≫ U.topIso.hom := by
    have hresLE : g'.resLE U₁' U (le_of_eq hU_eq.symm) = (X.isoOfEq hU_eq).inv ≫ (g' ∣_ U₁') := by
      apply (cancel_mono U₁'.ι).mp
      rw [Scheme.Hom.resLE_comp_ι, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]
    have h1 := congrArg Scheme.Hom.appTop hresLE
    rw [Scheme.Hom.comp_appTop] at h1
    change (g'.resLE U₁' U (le_of_eq hU_eq.symm)).app ⊤ = _ at h1
    rw [Scheme.Hom.resLE_app_top] at h1
    rw [← Category.assoc]
    calc U₁'.topIso.hom ≫ g'.appLE U₁' U (le_of_eq hU_eq.symm)
        = (U₁'.topIso.hom ≫ g'.appLE U₁' U (le_of_eq hU_eq.symm) ≫ U.topIso.inv) ≫
            U.topIso.hom := by
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = ((g' ∣_ U₁').appTop ≫ (X.isoOfEq hU_eq).inv.appTop) ≫ U.topIso.hom := by
          rw [← h1]
  have h3 : g'.appLE U₁' U (le_of_eq hU_eq.symm) (toU₁' z) =
      U.topIso.hom ((X.isoOfEq hU_eq).inv.appTop
        ((g' ∣_ U₁').appTop (hqU.appTop ((Scheme.ΓSpecIso _).inv z)))) :=
    ConcreteCategory.congr_hom hres (hqU.appTop ((Scheme.ΓSpecIso _).inv z))
  rw [h3, h2]
  have hinv_hom : (X.isoOfEq hU_eq).hom.appTop ≫ (X.isoOfEq hU_eq).inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  have hcancel := ConcreteCategory.congr_hom hinv_hom
    (eU.hom.appTop ((Scheme.ΓSpecIso (.of (Γ(X₁, U₁) ⊗[R₀] R))).inv (map_t z)))
  simp only [CommRingCat.comp_apply, CommRingCat.id_apply] at hcancel
  rw [hcancel]
  rfl

/-- Every rational function `f ∈ K(X)` descends to a Noetherian spreading-out `X₁' ⟶ Spec R₀'`
of `X` over a Noetherian subring `R₀' ⊆ K°`. -/
theorem exists_spreadingOut_with_functionField_elem (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))] (f : X.functionField) :
    ∃ (R₀' : Subring (NormedField.valuationSubring K)) (_ : IsNoetherianRing R₀')
      (X₁' : Scheme.{u}) (_ : IsIntegral X₁')
      (f₀' : X₁' ⟶ Spec (.of R₀')) (_ : IsSeparated f₀') (_ : QuasiCompact f₀')
      (_ : LocallyOfFiniteType f₀') (g' : X ⟶ X₁') (_ : IsDominant g'),
      IsPullback g' ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
        f₀' (Spec.map (CommRingCat.ofHom R₀'.subtype)) ∧
      ∃ f₁ : X₁'.functionField, g'.functionFieldMap f₁ = f := by
  classical
  let R := NormedField.valuationSubring K
  obtain ⟨R₀, _, X₁, _, f₀, _, _, _, g, hpb₀⟩ :=
    exists_spreadingOut_over_noetherian_subring K X
  obtain ⟨_, ⟨U₁_raw, hU₁_raw, rfl⟩, hgenU₁, -⟩ :=
    (Scheme.isBasis_affineOpens X₁).exists_subset_of_mem_open (Set.mem_univ (g (genericPoint X)))
      isOpen_univ
  let U₁ : X₁.Opens := U₁_raw
  have hU₁ : IsAffineOpen U₁ := hU₁_raw
  let U : X.Opens := g ⁻¹ᵁ U₁
  have hgenU : genericPoint X ∈ U := hgenU₁
  have _ : Nonempty U := ⟨⟨genericPoint X, hgenU⟩⟩
  let B₁ := Γ(X₁, U₁)
  obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective (hU₁.fromSpec ≫ f₀)
  let _ : Algebra R₀ B₁ := φ₁.hom.toAlgebra
  have hpbU₁ : IsPullback (g ∣_ U₁) (U.ι ≫ (X ↘ Spec (.of K)) ≫
      NormedField.specValuationSubringMap K) (U₁.ι ≫ f₀)
      (Spec.map (CommRingCat.ofHom R₀.subtype)) :=
    (isPullback_morphismRestrict g U₁).paste_vert hpb₀
  have hU_pb : IsPullback ((g ∣_ U₁) ≫ hU₁.isoSpec.hom)
      (U.ι ≫ (X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ B₁)))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ R))) := by
    refine hpbU₁.of_iso (Iso.refl _) hU₁.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
    rw [Iso.refl_hom, Category.comp_id]
    symm
    change hU₁.isoSpec.hom ≫ Spec.map φ₁ = U₁.ι ≫ f₀
    rw [hφ₁, ← Category.assoc, hU₁.isoSpec_hom_fromSpec]
  let eU : U.toScheme ≅ Spec (.of (B₁ ⊗[R₀] R)) :=
    hU_pb.isoPullback ≪≫ pullbackSpecIso R₀ B₁ R
  have hU_aff : IsAffineOpen U := IsAffine.of_isIso eU.hom
  have _ : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU_aff
  obtain ⟨⟨N, D⟩, hfND⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, U)) f
  let eΓ : Γ(X, U) ≅ CommRingCat.of (B₁ ⊗[R₀] R) :=
    U.topIso.symm ≪≫ (Scheme.Γ.mapIso eU.op).symm ≪≫ Scheme.ΓSpecIso (.of (B₁ ⊗[R₀] R))
  obtain ⟨SN, hSN⟩ := exists_finset_mem_range_tensor_map R₀ B₁ (eΓ.hom N)
  obtain ⟨SD, hSD⟩ := exists_finset_mem_range_tensor_map R₀ B₁ (eΓ.hom D.1)
  obtain ⟨hle, hS_sub, _⟩ := isNoetherianRing_closure_union_finset R₀ (SN ∪ SD)
  let R₀' : Subring R := Subring.closure ((R₀ : Set R) ∪ ((SN ∪ SD : Finset R) : Set R))
  obtain ⟨X₁', _, f₀', _, _, _, q, g', _, hgq, hqf, hpb'⟩ :=
    exists_spreadingOut_of_subring_le hle f₀ g hpb₀
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have _ : X₁'.IsSeparated := Scheme.IsSeparated.of_isSeparated f₀'
  have _ : QuasiCompact g' := quasiCompact_of_compactSpace g'
  let U₁' : X₁'.Opens := q ⁻¹ᵁ U₁
  have hU_eq : g' ⁻¹ᵁ U₁' = U := by
    change g' ⁻¹ᵁ (q ⁻¹ᵁ U₁) = g ⁻¹ᵁ U₁
    rw [← Scheme.Hom.comp_preimage, hgq]
  have hgenU₁' : g' (genericPoint X) ∈ U₁' := by
    change q (g' (genericPoint X)) ∈ U₁
    rw [← Scheme.Hom.comp_apply, hgq]
    exact hgenU₁
  have heU_fst : eU.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := R₀) (A := B₁) (B := R))) =
      (X.isoOfEq (rfl : U = g ⁻¹ᵁ U₁)).hom ≫ (g ∣_ U₁) ≫ hU₁.isoSpec.hom := by
    simp only [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp, eU, Iso.trans_hom,
      Category.assoc, pullbackSpecIso_hom_fst]
    exact hU_pb.isoPullback_hom_fst
  have heU_snd : eU.hom ≫ Spec.map (CommRingCat.ofHom
      (AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := R₀) (A := B₁) (B := R)))) =
      U.ι ≫ (X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K := by
    simp only [eU, Iso.trans_hom, Category.assoc]
    exact (congrArg (hU_pb.isoPullback.hom ≫ ·) (pullbackSpecIso_hom_snd R₀ B₁ R)).trans
      hU_pb.isoPullback_hom_snd
  obtain ⟨toU₁', happ_eq⟩ := appLE_eq_tensor_map hle hgq hqf hpb' hU₁ rfl hφ₁ eU heU_fst heU_snd
  obtain ⟨N₀, hN₀⟩ := hSN R₀' hle (fun t ht ↦ hS_sub (Finset.mem_coe.mpr
    (Finset.mem_union_left _ (Finset.mem_coe.mp ht))))
  obtain ⟨D₀, hD₀⟩ := hSD R₀' hle (fun t ht ↦ hS_sub (Finset.mem_coe.mpr
    (Finset.mem_union_right _ (Finset.mem_coe.mp ht))))
  let N₁ : Γ(X₁', U₁') := toU₁' N₀
  let D₁ : Γ(X₁', U₁') := toU₁' D₀
  have hN_eq : g'.appLE U₁' U (le_of_eq hU_eq.symm) N₁ = N :=
    (happ_eq N₀).trans ((congrArg eΓ.inv hN₀).trans (ConcreteCategory.congr_hom eΓ.hom_inv_id N))
  have hD_eq : g'.appLE U₁' U (le_of_eq hU_eq.symm) D₁ = D.1 :=
    (happ_eq D₀).trans ((congrArg eΓ.inv hD₀).trans (ConcreteCategory.congr_hom eΓ.hom_inv_id D.1))
  have _ : Nonempty U₁' := ⟨⟨g' (genericPoint X), hgenU₁'⟩⟩
  let f₁ : X₁'.functionField :=
    X₁'.germToFunctionField U₁' N₁ / X₁'.germToFunctionField U₁' D₁
  have hgf₁ : g'.functionFieldMap f₁ = f := by
    have hg_germ : ∀ s : Γ(X₁', U₁'),
        g'.functionFieldMap (X₁'.germToFunctionField U₁' s) =
          X.germToFunctionField U (g'.appLE U₁' U (le_of_eq hU_eq.symm) s) := by
      intro s
      have hcomm : X₁'.germToFunctionField U₁' ≫ g'.functionFieldMap =
          g'.appLE U₁' U (le_of_eq hU_eq.symm) ≫ X.germToFunctionField U := by
        rw [Scheme.Hom.germToFunctionField_functionFieldMap g' U₁']
        simp [Scheme.germToFunctionField, Scheme.Hom.appLE]
      exact ConcreteCategory.congr_hom hcomm s
    have hD_ne : (X.germToFunctionField U D.1 : X.functionField) ≠ 0 := by
      have h0 : D.1 ≠ 0 := nonZeroDivisors.ne_zero D.2
      exact fun h ↦ h0 (X.germToFunctionField_injective U (h.trans (map_zero _).symm))
    dsimp only [f₁]
    rw [map_div₀, hg_germ N₁, hg_germ D₁, hN_eq, hD_eq]
    exact (div_eq_iff hD_ne).mpr hfND.symm
  exact ⟨R₀', inferInstance, X₁', inferInstance, f₀', inferInstance, inferInstance, inferInstance,
    g', inferInstance, hpb', f₁, hgf₁⟩

end FunctionFieldSpreading

end AlgebraicGeometry
