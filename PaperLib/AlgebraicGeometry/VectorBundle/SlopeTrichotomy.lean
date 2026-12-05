module

public import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle

import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FixedRankBundle
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Module.LocalizedModule.Exact

/-!
# Extended Mumford Slopes, Stability Trichotomy, and Morphism Rigidity

On a scheme `X` over a field `k`, this module extends `FixedRank.mumfordSlope` to `WithTop ℚ`
(`⊤` at rank zero), introduces strict Mumford semistability, Mumford instability, and locally free
kernel--image factorizations in `X.Modules`, and establishes rank-zero vanishing, short-exact rank
additivity on nonempty schemes, determinant/rational/extended seesaw laws, the three-way stability
trichotomy, coprime exclusion, twist invariance, quotient slope inequalities, Hom-vanishing, Schur
rank rigidity, even-degree rank-two line-bundle extensions, and `projectiveLine k` witnesses.

## Main declarations

- `InvertibleSheaf.selfTensorDualIsoUnit`, `InvertibleSheaf.dualTensorSelfIsoUnit`,
  `InvertibleSheaf.exists_unit_hom_dual_ne_zero`, `FixedRank.extendedMumfordSlope`,
  `FixedRank.IsStrictlyMumfordSemistable`, `FixedRank.IsMumfordUnstable`,
  `FixedRank.IsKernelImageFactorization`, `FixedRank.isZero_obj_of_rank_eq_zero`,
  `FixedRank.shortExact_rank_eq`.
- `FixedRank.mumfordSlopeDet_shortExact_eq_of_isCurveOver`,
  `FixedRank.extendedMumfordSlope_shortExact_seesaw_iff`,
  `FixedRank.not_extendedMumfordSlope_seesaw_at_rank_zero`,
  `FixedRank.mumfordStability_trichotomy`, `FixedRank.not_isStrictlyMumfordSemistable_of_coprime`.
- `FixedRank.IsKernelImageFactorization.hom_eq_zero_of_isMumfordSemistable_of_lt`,
  `FixedRank.IsKernelImageFactorization.schur_rigidity_of_isMumfordStable_of_eq`,
  `FixedRank.even_degree_rank_two_extension`,
  `projectiveLine.mumfordStability_trichotomy_witnesses`,
  `projectiveLine.exists_isKernelImageFactorization_witnesses`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Order Scheme.Modules Module Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
universe u

noncomputable section

private lemma nonempty_of_isCurveOver (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k] : Nonempty X := by
  have := ((Scheme.isCurveOver_iff (k := k) (X := X)).mp ‹_›).1; infer_instance

private lemma finrank_eq_add_of_exact {R : Type u} [CommRing R] [StrongRankCondition R]
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Free R M₃] [Module.Finite R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : finrank R M₂ = finrank R M₁ + finrank R M₃ := by
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (ModuleCat.hom_ext (LinearMap.ext hex.apply_apply_eq_zero))
  exact ModuleCat.free_shortExact_finrank_add
    { mono_f := (ModuleCat.mono_iff_injective S.f).mpr hf
      epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hg
      exact := (ShortComplex.moduleCat_exact_iff S).mpr fun x hx ↦ (hex x).mp hx } rfl rfl

private lemma biprod_shortExact {X : Scheme.{u}} {r₁ r₂ : ℕ}
    (E₁ : FiniteLocallyFreeSheaf.FixedRank X r₁) (E₂ : FiniteLocallyFreeSheaf.FixedRank X r₂) :
    have := preservesBinaryBiproducts_of_preservesBinaryProducts
      (Scheme.Modules.isFiniteLocallyFree X).ι
    let e := FiniteLocallyFreeSheaf.FixedRank.biprodObjIso E₁ E₂
    ∃ hzero : (Limits.biprod.inl ≫ e.inv) ≫ (e.hom ≫ Limits.biprod.snd) = 0,
      (ShortComplex.mk (Limits.biprod.inl ≫ e.inv)
        (e.hom ≫ Limits.biprod.snd) hzero).ShortExact := by
  have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  let e := FiniteLocallyFreeSheaf.FixedRank.biprodObjIso E₁ E₂
  have hzero : (Limits.biprod.inl ≫ e.inv) ≫ (e.hom ≫ Limits.biprod.snd) = 0 := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_snd]
  let S₀ := ShortComplex.mk (Limits.biprod.inl : E₁.obj.obj ⟶ E₁.obj.obj ⊞ E₂.obj.obj)
    (Limits.biprod.snd : E₁.obj.obj ⊞ E₂.obj.obj ⟶ E₂.obj.obj) Limits.biprod.inl_snd
  refine ⟨hzero, ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := S₀) (Iso.refl _) e.symm (Iso.refl _)
      (by dsimp only [S₀]; rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom])
      (by dsimp only [S₀]; rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id]))
    (ShortComplex.Splitting.ofHasBinaryBiproduct E₁.obj.obj E₂.obj.obj).shortExact⟩

private lemma nontrivial_projectiveLine_of_field (k : Type u) [Field k] :
    Nontrivial (projectiveLine k) :=
  ⟨⟨projectiveLine.infinity k, (projectiveLine.polynomialChartι k 0).base (genericPoint _),
    fun h ↦ projectiveLine.infinity_notMem_range_polynomialChartι k ⟨genericPoint _, h.symm⟩⟩⟩

namespace InvertibleSheaf

private def cancelWhiskerRightIso_st {X : Scheme.{u}} {A B : X.Modules} (e : A ⊗ B ≅ 𝟙_ X.Modules)
    (P : X.Modules) : (P ⊗ A) ⊗ B ≅ P := α_ P A B ≪≫ whiskerLeftIso P e ≪≫ ρ_ P

private lemma cancelWhiskerRightIso_nat_st {X : Scheme.{u}} {A B : X.Modules}
    (e : A ⊗ B ≅ 𝟙_ X.Modules) {M N : X.Modules} (f : M ⟶ N) :
    ((f ▷ A) ▷ B) ≫ (cancelWhiskerRightIso_st e N).hom =
      (cancelWhiskerRightIso_st e M).hom ≫ f := by
  simp only [cancelWhiskerRightIso_st, Iso.trans_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, MonoidalCategory.associator_naturality_left, Category.assoc,
    ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]
  simp only [Category.assoc]

/-- Canonical evaluation isomorphism `L ⊗ L^∨ ≅ 𝟙_ X.Modules` in `X.Modules`. -/
@[no_expose] def selfTensorDualIsoUnit {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj ⊗ (InvertibleSheaf.dual L).obj ≅ 𝟙_ X.Modules :=
  (InvertibleSheaf.tensorProductObjIso L (InvertibleSheaf.dual L)).symm ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.tensorDualIso L) ≪≫
    InvertibleSheaf.trivialObjIsoUnit X

/-- Canonical evaluation isomorphism `L^∨ ⊗ L ≅ 𝟙_ X.Modules` in `X.Modules`. -/
@[no_expose] def dualTensorSelfIsoUnit {X : Scheme.{u}} (L : InvertibleSheaf X) :
    (InvertibleSheaf.dual L).obj ⊗ L.obj ≅ 𝟙_ X.Modules :=
  (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.dual L) L).symm ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso
      (InvertibleSheaf.tensorProductComm (InvertibleSheaf.dual L) L ≪≫
        InvertibleSheaf.tensorDualIso L) ≪≫ InvertibleSheaf.trivialObjIsoUnit X

/-- Any nonzero morphism `φ : L.obj ⟶ 𝟙_ X.Modules` induces a nonzero global section
`𝟙_ X.Modules ⟶ (L^∨).obj` of the dual invertible sheaf. -/
theorem exists_unit_hom_dual_ne_zero {X : Scheme.{u}} (L : InvertibleSheaf X)
    {φ : L.obj ⟶ 𝟙_ X.Modules} (hφ : φ ≠ 0) :
    ∃ ψ : 𝟙_ X.Modules ⟶ (InvertibleSheaf.dual L).obj, ψ ≠ 0 := by
  let selfDual := InvertibleSheaf.selfTensorDualIsoUnit L
  let dualSelf := InvertibleSheaf.dualTensorSelfIsoUnit L
  refine ⟨selfDual.inv ≫ (φ ▷ (InvertibleSheaf.dual L).obj) ≫ (λ_ _).hom, fun hz ↦ ?_⟩
  have hw₁ : φ ▷ (InvertibleSheaf.dual L).obj = 0 := (cancel_mono (λ_ _).hom).mp
    (((cancel_epi selfDual.inv).mp (hz.trans Limits.comp_zero.symm)).trans Limits.zero_comp.symm)
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have hnat := cancelWhiskerRightIso_nat_st dualSelf φ
  rw [hw₁, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hnat
  exact hφ ((cancel_epi _).mp (hnat.symm.trans Limits.comp_zero.symm))

end InvertibleSheaf

namespace FiniteLocallyFreeSheaf.FixedRank

/-! ### 1. Extended Mumford Slope, Strict Semistability, Instability, and Factorizations -/

section Defs
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Extended Mumford slope `μ̂_k(E) ∈ WithTop ℚ` of `E : FixedRank X r`, equal to `⊤` at `r = 0`. -/
def extendedMumfordSlope {r : ℕ} (E : FixedRank X r) : WithTop ℚ :=
  if r = 0 then ⊤ else (mumfordSlope k E : WithTop ℚ)

/-- Definitional unfolding of `extendedMumfordSlope`. -/
lemma extendedMumfordSlope_def {r : ℕ} (E : FixedRank X r) :
    extendedMumfordSlope k E = if r = 0 then ⊤ else (mumfordSlope k E : WithTop ℚ) := rfl

/-- The extended Mumford slope of a rank-zero bundle equals `⊤`. -/
@[simp, grind =] lemma extendedMumfordSlope_zero (E : FixedRank X 0) :
    extendedMumfordSlope k E = ⊤ := rfl

/-- When `0 < r`, `extendedMumfordSlope k E` coerces `mumfordSlope k E`. -/
lemma extendedMumfordSlope_of_pos {r : ℕ} (hr : 0 < r) (E : FixedRank X r) :
    extendedMumfordSlope k E = (mumfordSlope k E : WithTop ℚ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne'

/-- Extended Mumford slope is invariant under isomorphism of underlying `𝒪_X`-modules. -/
lemma extendedMumfordSlope_congr {r : ℕ} {E F : FixedRank X r} (e : E.obj.obj ≅ F.obj.obj) :
    extendedMumfordSlope k E = extendedMumfordSlope k F := by
  rw [extendedMumfordSlope_def, extendedMumfordSlope_def, mumfordSlope_congr k e]

/-- `E : FixedRank X r` is *strictly Mumford semistable* over `k` if semistable and not stable. -/
def IsStrictlyMumfordSemistable {r : ℕ} (E : FixedRank X r) : Prop :=
  IsMumfordSemistable k E ∧ ¬ IsMumfordStable k E

/-- Definitional unfolding of `IsStrictlyMumfordSemistable`. -/
lemma isStrictlyMumfordSemistable_def {r : ℕ} (E : FixedRank X r) :
    IsStrictlyMumfordSemistable k E = (IsMumfordSemistable k E ∧ ¬ IsMumfordStable k E) := rfl

/-- Strict Mumford semistability is invariant under isomorphism of underlying `𝒪_X`-modules. -/
lemma isStrictlyMumfordSemistable_congr {r : ℕ} {E₁ E₂ : FixedRank X r}
    (e : E₁.obj.obj ≅ E₂.obj.obj) :
    IsStrictlyMumfordSemistable k E₁ ↔ IsStrictlyMumfordSemistable k E₂ := by
  rw [isStrictlyMumfordSemistable_def, isStrictlyMumfordSemistable_def,
    isMumfordSemistable_congr k e, isMumfordStable_congr k e]

/-- `E : FixedRank X r` is *Mumford unstable* over `k` if `0 < r` and not Mumford semistable. -/
def IsMumfordUnstable {r : ℕ} (E : FixedRank X r) : Prop := 0 < r ∧ ¬ IsMumfordSemistable k E

/-- Definitional unfolding of `IsMumfordUnstable`. -/
lemma isMumfordUnstable_def {r : ℕ} (E : FixedRank X r) :
    IsMumfordUnstable k E = (0 < r ∧ ¬ IsMumfordSemistable k E) := rfl

/-- Mumford instability is invariant under isomorphism of underlying `𝒪_X`-modules. -/
lemma isMumfordUnstable_congr {r : ℕ} {E₁ E₂ : FixedRank X r} (e : E₁.obj.obj ≅ E₂.obj.obj) :
    IsMumfordUnstable k E₁ ↔ IsMumfordUnstable k E₂ := by
  rw [isMumfordUnstable_def, isMumfordUnstable_def, isMumfordSemistable_congr k e]

section ImplicitField
variable {k} {r : ℕ} {E : FixedRank X r}

/-- The extended Mumford slope of `E : FixedRank X r` equals `⊤` iff `r = 0`. -/
@[simp, grind =] lemma extendedMumfordSlope_eq_top_iff : extendedMumfordSlope k E = ⊤ ↔ r = 0 := by
  rw [extendedMumfordSlope_def]; split_ifs with hr <;> simp [hr]

/-- The extended Mumford slope of `E : FixedRank X r` is strictly below `⊤` iff `0 < r`. -/
@[simp, grind =] lemma extendedMumfordSlope_lt_top_iff : extendedMumfordSlope k E < ⊤ ↔ 0 < r := by
  rw [WithTop.lt_top_iff_ne_top, ne_eq, extendedMumfordSlope_eq_top_iff, Nat.pos_iff_ne_zero]

/-- Logical unfolding of `IsStrictlyMumfordSemistable k E`. -/
@[simp, grind =] lemma isStrictlyMumfordSemistable_iff :
    IsStrictlyMumfordSemistable k E ↔ IsMumfordSemistable k E ∧ ¬ IsMumfordStable k E := Iff.rfl

/-- Logical unfolding of `IsMumfordUnstable k E`. -/
@[simp, grind =] lemma isMumfordUnstable_iff :
    IsMumfordUnstable k E ↔ 0 < r ∧ ¬ IsMumfordSemistable k E := Iff.rfl

/-- A strictly Mumford semistable bundle is Mumford semistable. -/
lemma IsStrictlyMumfordSemistable.isMumfordSemistable (h : IsStrictlyMumfordSemistable k E) :
    IsMumfordSemistable k E := h.1

/-- A strictly Mumford semistable bundle is not Mumford stable. -/
lemma IsStrictlyMumfordSemistable.not_isMumfordStable (h : IsStrictlyMumfordSemistable k E) :
    ¬ IsMumfordStable k E := h.2

/-- Every strictly Mumford semistable bundle has strictly positive rank. -/
lemma IsStrictlyMumfordSemistable.rank_pos (h : IsStrictlyMumfordSemistable k E) : 0 < r :=
  h.1.rank_pos

/-- Every Mumford unstable bundle has strictly positive rank. -/
lemma IsMumfordUnstable.rank_pos (h : IsMumfordUnstable k E) : 0 < r := h.1

/-- A Mumford unstable bundle is not Mumford semistable. -/
lemma IsMumfordUnstable.not_isMumfordSemistable (h : IsMumfordUnstable k E) :
    ¬ IsMumfordSemistable k E := h.2

end ImplicitField
end Defs

section KernelImageFactorization
variable {X : Scheme.{u}} {r₁ r₂ rK rI : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂}

/-- A *locally free kernel--image factorization* of `φ : E₁ ⟶ E₂` consists of short exact
`0 → K → E₁ → I → 0` and `Mono j` (`I ⟶ E₂`) in `X.Modules` with `π ≫ j = φ`. -/
def IsKernelImageFactorization (φ : E₁.obj.obj ⟶ E₂.obj.obj) (K : FixedRank X rK)
    (I : FixedRank X rI) (ι : K.obj.obj ⟶ E₁.obj.obj) (π : E₁.obj.obj ⟶ I.obj.obj)
    (j : I.obj.obj ⟶ E₂.obj.obj) : Prop :=
  ∃ hzero : ι ≫ π = 0, (ShortComplex.mk ι π hzero).ShortExact ∧ Mono j ∧ π ≫ j = φ

/-- Definitional unfolding of `IsKernelImageFactorization`. -/
lemma isKernelImageFactorization_def (φ : E₁.obj.obj ⟶ E₂.obj.obj) (K : FixedRank X rK)
    (I : FixedRank X rI) (ι : K.obj.obj ⟶ E₁.obj.obj) (π : E₁.obj.obj ⟶ I.obj.obj)
    (j : I.obj.obj ⟶ E₂.obj.obj) : IsKernelImageFactorization φ K I ι π j =
      (∃ hzero : ι ≫ π = 0, (ShortComplex.mk ι π hzero).ShortExact ∧ Mono j ∧ π ≫ j = φ) := rfl

/-- Logical equivalence unfolding `IsKernelImageFactorization`. -/
@[grind =] lemma isKernelImageFactorization_iff {φ : E₁.obj.obj ⟶ E₂.obj.obj}
    {K : FixedRank X rK} {I : FixedRank X rI} {ι : K.obj.obj ⟶ E₁.obj.obj}
    {π : E₁.obj.obj ⟶ I.obj.obj} {j : I.obj.obj ⟶ E₂.obj.obj} :
    IsKernelImageFactorization φ K I ι π j ↔
      ∃ hzero : ι ≫ π = 0, (ShortComplex.mk ι π hzero).ShortExact ∧ Mono j ∧ π ≫ j = φ := Iff.rfl

end KernelImageFactorization

/-! ### 2. Rank-Zero Vanishing, Short-Exact Rank Additivity, and Extended Seesaw Laws -/

/-- Any `E : FixedRank X r` of rank `r = 0` on any scheme `X` is a zero object of `X.Modules`. -/
theorem isZero_obj_of_rank_eq_zero {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r) (hr : r = 0) :
    Limits.IsZero E.obj.obj := by
  subst hr
  exact PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isZero_obj_of_rank_zero E

/-- On a nonempty scheme `X`, any `E : FixedRank X r` with `IsZero E.obj.obj` has `r = 0`. -/
theorem rank_eq_zero_of_isZero {X : Scheme.{u}} [Nonempty X] {r : ℕ} (E : FixedRank X r)
    (h : Limits.IsZero E.obj.obj) : r = 0 := by
  let z : E.obj.obj ⟶ (FixedRank.free X 0).obj.obj := 0
  have : Mono z := ⟨fun g₁ g₂ _ ↦ (h.eq_of_tgt g₁ 0).trans (h.eq_of_tgt g₂ 0).symm⟩
  exact Nat.eq_zero_of_le_zero (mono_rank_le z)

/-- On a nonempty scheme `X`, `E : FixedRank X r` is a zero object of `X.Modules` iff `r = 0`. -/
@[simp, grind =] theorem isZero_obj_iff_rank_eq_zero {X : Scheme.{u}} [Nonempty X] {r : ℕ}
    (E : FixedRank X r) : Limits.IsZero E.obj.obj ↔ r = 0 :=
  ⟨rank_eq_zero_of_isZero E, isZero_obj_of_rank_eq_zero E⟩

/-- **Unconditional short-exact rank additivity**: for any short exact sequence
`0 → E₁ → E₂ → E₃ → 0` of constant-rank bundles on a nonempty scheme `X`, `r₂ = r₁ + r₃`. -/
theorem shortExact_rank_eq {X : Scheme.{u}} [Nonempty X] {r₁ r₂ r₃ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} {E₃ : FixedRank X r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) : r₂ = r₁ + r₃ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R : CommRingCat.{u} := Γ(X, U); have := hU.isOpenImmersion_fromSpec
  let p : Spec R := hU.primeIdealOf ⟨x, hxU⟩; let q : PrimeSpectrum R := p
  let F := Scheme.Modules.restrictFunctor hU.fromSpec
  let S_res : ShortComplex (Spec R).Modules := ShortComplex.mk (F.map f) (F.map g)
    (by rw [← Functor.map_comp, hfg, Functor.map_zero])
  have hS_mod := shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent (S := S_res)
    (hS.map_of_exact F)
  obtain ⟨_, _, hrk₁⟩ := free_finite_finrank_localized_restrict hU E₁ p
  obtain ⟨_, _, hrk₂⟩ := free_finite_finrank_localized_restrict hU E₂ p
  obtain ⟨_, _, hrk₃⟩ := free_finite_finrank_localized_restrict hU E₃ p
  let S_mod := S_res.map (moduleSpecΓFunctor (R := R))
  have hfₚ : Function.Injective (LocalizedModule.map q.asIdeal.primeCompl S_mod.f.hom) :=
    LocalizedModule.map_injective _ _ ((ModuleCat.mono_iff_injective S_mod.f).mp hS_mod.mono_f)
  have hgₚ : Function.Surjective (LocalizedModule.map q.asIdeal.primeCompl S_mod.g.hom) :=
    LocalizedModule.map_surjective _ _ ((ModuleCat.epi_iff_surjective S_mod.g).mp hS_mod.epi_g)
  have hex : Function.Exact S_mod.f.hom S_mod.g.hom := fun m ↦ by
    rw [Set.mem_range]; exact ⟨(ShortComplex.moduleCat_exact_iff S_mod).mp hS_mod.exact m,
      fun ⟨n, hn⟩ ↦ by rw [← hn]; exact ConcreteCategory.congr_hom S_mod.zero n⟩
  rw [← hrk₁, ← hrk₂, ← hrk₃]
  exact finrank_eq_add_of_exact hfₚ hgₚ
    (LocalizedModule.map_exact q.asIdeal.primeCompl S_mod.f.hom S_mod.g.hom hex)

section ExtendedSlopeCalculus
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- For any positive rank `0 < r`, the trivial bundle `𝒪_X^{\oplus r}` has extended Mumford slope
`0`. -/
@[simp, grind =] lemma extendedMumfordSlope_free_of_pos {r : ℕ} (hr : 0 < r) :
    extendedMumfordSlope k (FixedRank.free X r) = 0 := by
  rw [extendedMumfordSlope_of_pos k hr, mumfordSlope_free, WithTop.coe_zero]

section ImplicitField
variable {k}

section PosOrder
variable {s r : ℕ} {F : FixedRank X s} {E : FixedRank X r}

/-- For positive-rank bundles `F, E`, `μ̂_k(F) ≤ μ̂_k(E)` iff `μ_k(F) ≤ μ_k(E)`. -/
@[simp, grind =] theorem extendedMumfordSlope_le_iff_mumfordSlope_le (hs : 0 < s) (hr : 0 < r) :
    extendedMumfordSlope k F ≤ extendedMumfordSlope k E ↔ mumfordSlope k F ≤ mumfordSlope k E := by
  rw [extendedMumfordSlope_of_pos k hs, extendedMumfordSlope_of_pos k hr, WithTop.coe_le_coe]

/-- For positive-rank bundles `F, E`, `μ̂_k(F) ≤ μ̂_k(E)` iff `Δ_k(F, E) ≤ 0`. -/
theorem extendedMumfordSlope_le_iff_mumfordSlopeDet_nonpos (hs : 0 < s) (hr : 0 < r) :
    extendedMumfordSlope k F ≤ extendedMumfordSlope k E ↔ mumfordSlopeDet k F E ≤ 0 :=
  (extendedMumfordSlope_le_iff_mumfordSlope_le hs hr).trans
    (mumfordSlope_le_iff_mumfordSlopeDet_nonpos hs hr)

/-- For positive-rank bundles `F, E`, `μ̂_k(F) < μ̂_k(E)` iff `μ_k(F) < μ_k(E)`. -/
@[simp, grind =] theorem extendedMumfordSlope_lt_iff_mumfordSlope_lt (hs : 0 < s) (hr : 0 < r) :
    extendedMumfordSlope k F < extendedMumfordSlope k E ↔ mumfordSlope k F < mumfordSlope k E := by
  rw [extendedMumfordSlope_of_pos k hs, extendedMumfordSlope_of_pos k hr, WithTop.coe_lt_coe]

/-- For positive-rank bundles `F, E`, `μ̂_k(F) < μ̂_k(E)` iff `Δ_k(F, E) < 0`. -/
theorem extendedMumfordSlope_lt_iff_mumfordSlopeDet_neg (hs : 0 < s) (hr : 0 < r) :
    extendedMumfordSlope k F < extendedMumfordSlope k E ↔ mumfordSlopeDet k F E < 0 :=
  (extendedMumfordSlope_lt_iff_mumfordSlope_lt hs hr).trans
    (mumfordSlope_lt_iff_mumfordSlopeDet_neg hs hr)

/-- For positive-rank bundles `F, E`, `μ̂_k(F) = μ̂_k(E)` iff `μ_k(F) = μ_k(E)`. -/
@[simp, grind =] theorem extendedMumfordSlope_eq_iff_mumfordSlope_eq (hs : 0 < s) (hr : 0 < r) :
    extendedMumfordSlope k F = extendedMumfordSlope k E ↔ mumfordSlope k F = mumfordSlope k E := by
  rw [extendedMumfordSlope_of_pos k hs, extendedMumfordSlope_of_pos k hr, WithTop.coe_inj]

/-- For positive-rank bundles `F, E`, `μ̂_k(F) = μ̂_k(E)` iff `Δ_k(F, E) = 0`. -/
theorem extendedMumfordSlope_eq_iff_mumfordSlopeDet_eq_zero (hs : 0 < s) (hr : 0 < r) :
    extendedMumfordSlope k F = extendedMumfordSlope k E ↔ mumfordSlopeDet k F E = 0 :=
  (extendedMumfordSlope_eq_iff_mumfordSlope_eq hs hr).trans
    (mumfordSlope_eq_iff_mumfordSlopeDet_eq_zero hs hr)

end PosOrder

/-- In `0 → E₁ → E₂ → E₃ → 0` on a nonempty scheme `X`, `μ̂_k(E₂) < μ̂_k(E₁) → 0 < r₃ ∧ r₁ < r₂`. -/
theorem rank_pos_and_lt_of_shortExact_of_extendedMumfordSlope_lt [Nonempty X]
    {r₁ r₂ r₃ : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} {E₃ : FixedRank X r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hlt : extendedMumfordSlope k E₂ < extendedMumfordSlope k E₁) : 0 < r₃ ∧ r₁ < r₂ := by
  have hr : r₂ = r₁ + r₃ := shortExact_rank_eq hS
  rcases Nat.eq_zero_or_pos r₃ with rfl | hr₃
  · exfalso; have hr₂ : r₂ = r₁ := by omega
    subst hr₂; have hIso : IsIso f := hS.isIso_f_iff.mpr (isZero_obj_of_rank_eq_zero E₃ rfl)
    rw [extendedMumfordSlope_congr k (asIso f)] at hlt; exact lt_irrefl _ hlt
  · exact ⟨hr₃, by omega⟩

end ImplicitField

/-- On a proper integral scheme of relative dimension `≤ 1` with finite-dimensional `H⁰, H¹` of
`𝒪_X` and `E`, twisting `E : FixedRank X r` by `L` shifts `μ̂_k` by `deg_k(L)`. -/
theorem extendedMumfordSlope_twist [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)] {r : ℕ}
    (E : FixedRank X r) [FiniteDimensional k (Cohomology E.obj.obj 0)]
    [FiniteDimensional k (Cohomology E.obj.obj 1)] (L : InvertibleSheaf X) :
    extendedMumfordSlope k (E.twist L) = extendedMumfordSlope k E + (L.eulerDegree k : ℚ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [extendedMumfordSlope_zero, extendedMumfordSlope_zero, WithTop.top_add]
  · rw [extendedMumfordSlope_of_pos k hr, extendedMumfordSlope_of_pos k hr,
      mumfordSlope_twist k hr E L, WithTop.coe_add]

/-- On a curve `X` with DVR codimension-one stalks, twisting shifts `μ̂_k` by `deg_k(L)`. -/
@[simp, grind =] theorem extendedMumfordSlope_twist_of_isCurveOver [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] {r : ℕ}
    (E : FixedRank X r) (L : InvertibleSheaf X) :
    extendedMumfordSlope k (E.twist L) = extendedMumfordSlope k E + (L.eulerDegree k : ℚ) := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 1
  have := finiteDimensional_cohomology_of_isCurveOver k E.obj.obj 0
  have := finiteDimensional_cohomology_of_isCurveOver k E.obj.obj 1
  exact extendedMumfordSlope_twist k E L

section CurveSeesaw
variable [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {r₁ r₂ r₃ : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} {E₃ : FixedRank X r₃}
  {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {hfg : f ≫ g = 0}

/-- **Unconditional short-exact determinant seesaw**: `Δ_k(E₁, E₂) = Δ_k(E₁, E₃) = Δ_k(E₂, E₃)`. -/
theorem mumfordSlopeDet_shortExact_eq_of_isCurveOver (hS : (ShortComplex.mk f g hfg).ShortExact) :
    mumfordSlopeDet k E₁ E₂ = mumfordSlopeDet k E₁ E₃ ∧
      mumfordSlopeDet k E₂ E₃ = mumfordSlopeDet k E₁ E₃ := by
  have := nonempty_of_isCurveOver k (X := X)
  exact mumfordSlopeDet_shortExact_of_isCurveOver k hS (shortExact_rank_eq hS)

/-- Full weak rational seesaw equivalences on a curve when `0 < r₁` and `0 < r₃`. -/
theorem mumfordSlope_le_seesaw_iff_of_isCurveOver (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    (mumfordSlope k E₁ ≤ mumfordSlope k E₂ ↔ mumfordSlope k E₂ ≤ mumfordSlope k E₃) ∧
      (mumfordSlope k E₂ ≤ mumfordSlope k E₃ ↔ mumfordSlope k E₁ ≤ mumfordSlope k E₃) := by
  have := nonempty_of_isCurveOver k (X := X)
  exact mumfordSlope_shortExact_seesaw k hS (shortExact_rank_eq hS) hr₁ hr₃

/-- Full strict rational seesaw equivalences on a curve when `0 < r₁` and `0 < r₃`. -/
theorem mumfordSlope_lt_seesaw_iff_of_isCurveOver (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    (mumfordSlope k E₁ < mumfordSlope k E₂ ↔ mumfordSlope k E₂ < mumfordSlope k E₃) ∧
      (mumfordSlope k E₂ < mumfordSlope k E₃ ↔ mumfordSlope k E₁ < mumfordSlope k E₃) := by
  have := nonempty_of_isCurveOver k (X := X); have hr : r₂ = r₁ + r₃ := shortExact_rank_eq hS
  obtain ⟨h₁, h₂⟩ := mumfordSlopeDet_shortExact_eq_of_isCurveOver k hS
  rw [mumfordSlope_lt_iff_mumfordSlopeDet_neg hr₁ (by omega),
    mumfordSlope_lt_iff_mumfordSlopeDet_neg (by omega) hr₃,
    mumfordSlope_lt_iff_mumfordSlopeDet_neg hr₁ hr₃, h₁, h₂]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- Full rational slope equality seesaw equivalences on a curve when `0 < r₁` and `0 < r₃`. -/
theorem mumfordSlope_eq_seesaw_iff_of_isCurveOver (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    (mumfordSlope k E₁ = mumfordSlope k E₂ ↔ mumfordSlope k E₂ = mumfordSlope k E₃) ∧
      (mumfordSlope k E₂ = mumfordSlope k E₃ ↔ mumfordSlope k E₁ = mumfordSlope k E₃) := by
  have := nonempty_of_isCurveOver k (X := X); have hr : r₂ = r₁ + r₃ := shortExact_rank_eq hS
  obtain ⟨h₁, h₂⟩ := mumfordSlopeDet_shortExact_eq_of_isCurveOver k hS
  rw [mumfordSlope_eq_iff_mumfordSlopeDet_eq_zero hr₁ (by omega),
    mumfordSlope_eq_iff_mumfordSlopeDet_eq_zero (by omega) hr₃,
    mumfordSlope_eq_iff_mumfordSlopeDet_eq_zero hr₁ hr₃, h₁, h₂]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- Lower seesaw bracketing `min(μ_k(E₁), μ_k(E₃)) ≤ μ_k(E₂)` when `0 < r₁` and `0 < r₃`. -/
theorem min_mumfordSlope_le_of_shortExact_of_isCurveOver
    (hS : (ShortComplex.mk f g hfg).ShortExact) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    min (mumfordSlope k E₁) (mumfordSlope k E₃) ≤ mumfordSlope k E₂ := by
  rcases le_or_gt (mumfordSlope k E₁) (mumfordSlope k E₂) with hle | hgt
  · exact le_trans (min_le_left _ _) hle
  · refine le_trans (min_le_right _ _) (le_of_not_ge fun hle' ↦ hgt.not_ge ?_)
    exact (mumfordSlope_le_seesaw_iff_of_isCurveOver k hS hr₁ hr₃).1.mpr hle'

/-- Upper seesaw bracketing `μ_k(E₂) ≤ max(μ_k(E₁), μ_k(E₃))` when `0 < r₁` and `0 < r₃`. -/
theorem mumfordSlope_le_max_of_shortExact_of_isCurveOver
    (hS : (ShortComplex.mk f g hfg).ShortExact) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) :
    mumfordSlope k E₂ ≤ max (mumfordSlope k E₁) (mumfordSlope k E₃) := by
  rcases le_or_gt (mumfordSlope k E₁) (mumfordSlope k E₂) with hle | hgt
  · exact le_trans ((mumfordSlope_le_seesaw_iff_of_isCurveOver k hS hr₁ hr₃).1.mp hle)
      (le_max_right _ _)
  · exact le_trans hgt.le (le_max_left _ _)

/-- **Unconditional forward extended seesaw**: `μ̂_k(E₁) ≤ μ̂_k(E₂) → μ̂_k(E₂) ≤ μ̂_k(E₃)`. -/
theorem extendedMumfordSlope_le_of_shortExact (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hle : extendedMumfordSlope k E₁ ≤ extendedMumfordSlope k E₂) :
    extendedMumfordSlope k E₂ ≤ extendedMumfordSlope k E₃ := by
  have := nonempty_of_isCurveOver k (X := X); have hr : r₂ = r₁ + r₃ := shortExact_rank_eq hS
  rcases Nat.eq_zero_or_pos r₃ with rfl | hr₃
  · rw [extendedMumfordSlope_zero]; exact le_top
  · rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
    · rw [extendedMumfordSlope_zero, top_le_iff, extendedMumfordSlope_eq_top_iff] at hle; omega
    · rw [extendedMumfordSlope_le_iff_mumfordSlope_le hr₁ (by omega)] at hle
      rw [extendedMumfordSlope_le_iff_mumfordSlope_le (by omega) hr₃]
      exact (mumfordSlope_le_seesaw_iff_of_isCurveOver k hS hr₁ hr₃).1.mp hle

/-- **Positive-subbundle extended seesaw**: `μ̂_k(E₁) ≤ μ̂_k(E₂) ↔ μ̂_k(E₂) ≤ μ̂_k(E₃)` when
`0 < r₁`. -/
theorem extendedMumfordSlope_shortExact_seesaw_of_pos (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hr₁ : 0 < r₁) : extendedMumfordSlope k E₁ ≤ extendedMumfordSlope k E₂ ↔
      extendedMumfordSlope k E₂ ≤ extendedMumfordSlope k E₃ := by
  have := nonempty_of_isCurveOver k (X := X); have hr : r₂ = r₁ + r₃ := shortExact_rank_eq hS
  refine ⟨extendedMumfordSlope_le_of_shortExact k hS, fun hle ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r₃ with rfl | hr₃
  · have hr₂ : r₂ = r₁ := by omega
    subst hr₂; have hIso : IsIso f := hS.isIso_f_iff.mpr (isZero_obj_of_rank_eq_zero E₃ rfl)
    rw [extendedMumfordSlope_congr k (asIso f)]
  · rw [extendedMumfordSlope_le_iff_mumfordSlope_le (by omega) hr₃] at hle
    rw [extendedMumfordSlope_le_iff_mumfordSlope_le hr₁ (by omega)]
    exact (mumfordSlope_le_seesaw_iff_of_isCurveOver k hS hr₁ hr₃).1.mpr hle

/-- **Sharp extended seesaw criterion**: `(μ̂_k(E₁) ≤ μ̂_k(E₂) ↔ μ̂_k(E₂) ≤ μ̂_k(E₃)) ↔
(0 < r₁ ∨ r₃ = 0)` for arbitrary `r₁, r₂, r₃ : ℕ`. -/
theorem extendedMumfordSlope_shortExact_seesaw_iff (hS : (ShortComplex.mk f g hfg).ShortExact) :
    (extendedMumfordSlope k E₁ ≤ extendedMumfordSlope k E₂ ↔
      extendedMumfordSlope k E₂ ≤ extendedMumfordSlope k E₃) ↔ (0 < r₁ ∨ r₃ = 0) := by
  have := nonempty_of_isCurveOver k (X := X); have hr : r₂ = r₁ + r₃ := shortExact_rank_eq hS
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · rcases Nat.eq_zero_or_pos r₃ with rfl | hr₃
    · subst hr; simp
    · have hr₂ : r₂ = r₃ := by omega
      subst hr₂; have hIso : IsIso g := hS.isIso_g_iff.mpr (isZero_obj_of_rank_eq_zero E₁ rfl)
      rw [extendedMumfordSlope_zero, top_le_iff, extendedMumfordSlope_eq_top_iff,
        extendedMumfordSlope_congr k (asIso g)]; simp [hr₃.ne']
  · exact iff_of_true (extendedMumfordSlope_shortExact_seesaw_of_pos k hS hr₁) (Or.inl hr₁)

end CurveSeesaw
end ExtendedSlopeCalculus

/-! ### 3. Stability Trichotomy, Coprime Exclusion, Twisting, and Quotient Slope Criteria -/

section Trichotomy
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section ImplicitField
variable {k} {r : ℕ} {E : FixedRank X r}

/-- Determinant subbundle characterization of strict Mumford semistability on any scheme `X`. -/
theorem isStrictlyMumfordSemistable_iff_exists_mumfordSlopeDet_eq_zero :
    IsStrictlyMumfordSemistable k E ↔ IsMumfordSemistable k E ∧
      ∃ (s : ℕ), 0 < s ∧ s < r ∧ ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj),
        Mono i ∧ mumfordSlopeDet k F E = 0 := by
  rw [isStrictlyMumfordSemistable_iff, isMumfordStable_iff]
  refine ⟨fun ⟨hss, hnst⟩ ↦ ⟨hss, ?_⟩, fun ⟨hss, s, hs, hsr, F, i, hi, heq⟩ ↦
    ⟨hss, fun hst ↦ (hst.2 s hs hsr F i).ne heq⟩⟩
  have hex : ¬ ∀ (s : ℕ), 0 < s → s < r →
      ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i], mumfordSlopeDet k F E < 0 :=
    fun hall ↦ hnst ⟨hss, hall⟩
  push Not at hex; obtain ⟨s, hs, hsr, F, i, hi, hnonneg⟩ := hex
  exact ⟨s, hs, hsr, F, i, hi, le_antisymm (hss.2 s hs F i) hnonneg⟩

/-- Rational-slope subbundle characterization of strict Mumford semistability on any scheme `X`. -/
theorem isStrictlyMumfordSemistable_iff_exists_eq :
    IsStrictlyMumfordSemistable k E ↔ IsMumfordSemistable k E ∧
      ∃ (s : ℕ), 0 < s ∧ s < r ∧ ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj),
        Mono i ∧ mumfordSlope k F = mumfordSlope k E := by
  rw [isStrictlyMumfordSemistable_iff_exists_mumfordSlopeDet_eq_zero]
  refine and_congr_right fun hss ↦ exists_congr fun s ↦ and_congr_right fun hs ↦
    and_congr_right fun _ ↦ exists_congr fun F ↦ exists_congr fun i ↦ and_congr_right fun _ ↦
      (mumfordSlope_eq_iff_mumfordSlopeDet_eq_zero hs hss.rank_pos).symm

/-- Determinant subbundle characterization of Mumford instability on any scheme `X`. -/
theorem isMumfordUnstable_iff_exists_mumfordSlopeDet_pos :
    IsMumfordUnstable k E ↔ 0 < r ∧
      ∃ (s : ℕ), 0 < s ∧ ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj),
        Mono i ∧ 0 < mumfordSlopeDet k F E := by
  rw [isMumfordUnstable_iff, isMumfordSemistable_iff]
  refine ⟨fun ⟨hr, hnss⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, s, hs, F, i, hi, hpos⟩ ↦
    ⟨hr, fun hss ↦ (hss.2 s hs F i).not_gt hpos⟩⟩
  have hex : ¬ ∀ (s : ℕ), 0 < s →
      ∀ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) [Mono i], mumfordSlopeDet k F E ≤ 0 :=
    fun hall ↦ hnss ⟨hr, hall⟩
  push Not at hex; exact hex

/-- Rational-slope subbundle characterization of Mumford instability on any scheme `X`. -/
theorem isMumfordUnstable_iff_exists_lt :
    IsMumfordUnstable k E ↔ 0 < r ∧
      ∃ (s : ℕ), 0 < s ∧ ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj),
        Mono i ∧ mumfordSlope k E < mumfordSlope k F := by
  rw [isMumfordUnstable_iff_exists_mumfordSlopeDet_pos]
  refine and_congr_right fun hr ↦ exists_congr fun s ↦ and_congr_right fun hs ↦
    exists_congr fun F ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [mumfordSlope_lt_iff_mumfordSlopeDet_neg hr hs, mumfordSlopeDet_swap k E F, neg_lt_zero]

/-- Mumford stability excludes strict Mumford semistability. -/
theorem IsMumfordStable.not_isStrictlyMumfordSemistable (h : IsMumfordStable k E) :
    ¬ IsStrictlyMumfordSemistable k E := fun hss ↦ hss.2 h

/-- Mumford stability excludes Mumford instability. -/
theorem IsMumfordStable.not_isMumfordUnstable (h : IsMumfordStable k E) :
    ¬ IsMumfordUnstable k E := fun hu ↦ hu.2 h.1

/-- Strict Mumford semistability excludes Mumford instability. -/
theorem IsStrictlyMumfordSemistable.not_isMumfordUnstable (h : IsStrictlyMumfordSemistable k E) :
    ¬ IsMumfordUnstable k E := fun hu ↦ hu.2 h.1

/-- **Three-way Mumford stability trichotomy**: every `E : FixedRank X r` (`0 < r`) is Mumford
stable, strictly Mumford semistable, or Mumford unstable over `k`, mutually exclusively. -/
theorem mumfordStability_trichotomy (hr : 0 < r) :
    (IsMumfordStable k E ∨ IsStrictlyMumfordSemistable k E ∨ IsMumfordUnstable k E) ∧
      ¬ (IsMumfordStable k E ∧ IsStrictlyMumfordSemistable k E) ∧
      ¬ (IsMumfordStable k E ∧ IsMumfordUnstable k E) ∧
      ¬ (IsStrictlyMumfordSemistable k E ∧ IsMumfordUnstable k E) := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ h₁.not_isStrictlyMumfordSemistable h₂,
    fun ⟨h₁, h₂⟩ ↦ h₁.not_isMumfordUnstable h₂, fun ⟨h₁, h₂⟩ ↦ h₁.not_isMumfordUnstable h₂⟩
  by_cases hss : IsMumfordSemistable k E
  · exact (em (IsMumfordStable k E)).elim Or.inl fun hst ↦ Or.inr (Or.inl ⟨hss, hst⟩)
  · exact Or.inr (Or.inr ⟨hr, hss⟩)

/-- `E : FixedRank X r` is Mumford semistable iff Mumford stable or strictly Mumford semistable. -/
theorem isMumfordSemistable_iff_stable_or_strictlySemistable :
    IsMumfordSemistable k E ↔ IsMumfordStable k E ∨ IsStrictlyMumfordSemistable k E :=
  ⟨fun hss ↦ (em (IsMumfordStable k E)).elim Or.inl fun hst ↦ Or.inr ⟨hss, hst⟩,
    fun h ↦ h.elim (·.isMumfordSemistable) (·.isMumfordSemistable)⟩

/-- **Coprime exclusion**: when `gcd(r, |deg_k(E)|) = 1`, `E` is never strictly semistable. -/
theorem not_isStrictlyMumfordSemistable_of_coprime
    (hcop : Nat.Coprime r (vectorBundleDegree k E).natAbs) : ¬ IsStrictlyMumfordSemistable k E :=
  fun ⟨hss, hnst⟩ ↦ hnst ((isMumfordSemistable_iff_isMumfordStable_of_coprime k hcop).mp hss)

/-- When `0 < r` and `gcd(r, |deg_k(E)|) = 1`, `E` is either Mumford stable or Mumford unstable. -/
theorem isMumfordStable_or_isMumfordUnstable_of_coprime (hr : 0 < r)
    (hcop : Nat.Coprime r (vectorBundleDegree k E).natAbs) :
    IsMumfordStable k E ∨ IsMumfordUnstable k E := by
  rcases (mumfordStability_trichotomy (k := k) (E := E) hr).1 with hst | hsss | hu
  · exact Or.inl hst
  · exact absurd hsss (not_isStrictlyMumfordSemistable_of_coprime hcop)
  · exact Or.inr hu

end ImplicitField

section TwistInvariance
variable [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

/-- **Twisting invariance of strict Mumford semistability** under finite-dimensional `H⁰, H¹`. -/
theorem isStrictlyMumfordSemistable_twist_iff (hfin : ∀ {s : ℕ} (F : FixedRank X s),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) :
    IsStrictlyMumfordSemistable k (E.twist L) ↔ IsStrictlyMumfordSemistable k E := by
  rw [isStrictlyMumfordSemistable_iff, isStrictlyMumfordSemistable_iff,
    isMumfordSemistable_twist_iff k hfin E L, isMumfordStable_twist_iff k hfin E L]

/-- **Twisting invariance of Mumford instability** under finite-dimensional `H⁰, H¹`. -/
theorem isMumfordUnstable_twist_iff (hfin : ∀ {s : ℕ} (F : FixedRank X s),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) :
    IsMumfordUnstable k (E.twist L) ↔ IsMumfordUnstable k E := by
  rw [isMumfordUnstable_iff, isMumfordUnstable_iff, isMumfordSemistable_twist_iff k hfin E L]

end TwistInvariance

section CurveQuotientAndTwist
variable [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- **Twisting invariance of strict Mumford semistability on a curve** with DVR stalks. -/
@[grind =] theorem isStrictlyMumfordSemistable_twist_iff_of_isCurveOver {r : ℕ}
    (E : FixedRank X r) (L : InvertibleSheaf X) :
    IsStrictlyMumfordSemistable k (E.twist L) ↔ IsStrictlyMumfordSemistable k E := by
  rw [isStrictlyMumfordSemistable_iff, isStrictlyMumfordSemistable_iff,
    isMumfordSemistable_twist_iff_of_isCurveOver k E L,
    isMumfordStable_twist_iff_of_isCurveOver k E L]

/-- **Twisting invariance of Mumford instability on a curve** with DVR stalks. -/
@[grind =] theorem isMumfordUnstable_twist_iff_of_isCurveOver {r : ℕ} (E : FixedRank X r)
    (L : InvertibleSheaf X) : IsMumfordUnstable k (E.twist L) ↔ IsMumfordUnstable k E := by
  rw [isMumfordUnstable_iff, isMumfordUnstable_iff,
    isMumfordSemistable_twist_iff_of_isCurveOver k E L]

section ImplicitField
variable {k} {s r q : ℕ} {F : FixedRank X s} {E : FixedRank X r} {Q : FixedRank X q}
  {f : F.obj.obj ⟶ E.obj.obj} {g : E.obj.obj ⟶ Q.obj.obj} {hfg : f ≫ g = 0}

/-- **Quotient slope inequality for Mumford semistable bundles**: in `0 → F → E → Q → 0` on `X`
with `0 < s` and `0 < q`, `IsMumfordSemistable k E` implies `μ_k(E) ≤ μ_k(Q)`. -/
theorem IsMumfordSemistable.mumfordSlope_le_quotient (hE : IsMumfordSemistable k E)
    (hS : (ShortComplex.mk f g hfg).ShortExact) (hs : 0 < s) (hq : 0 < q) :
    mumfordSlope k E ≤ mumfordSlope k Q := by
  have := hS.mono_f
  exact (mumfordSlope_le_seesaw_iff_of_isCurveOver k hS hs hq).1.mp
    (hE.mumfordSlope_le_of_mono hs f)

/-- **Strict quotient slope inequality for Mumford stable bundles**: in `0 → F → E → Q → 0` on `X`
with `0 < s` and `0 < q`, `IsMumfordStable k E` implies `μ_k(E) < μ_k(Q)`. -/
theorem IsMumfordStable.mumfordSlope_lt_quotient (hE : IsMumfordStable k E)
    (hS : (ShortComplex.mk f g hfg).ShortExact) (hs : 0 < s) (hq : 0 < q) :
    mumfordSlope k E < mumfordSlope k Q := by
  have := nonempty_of_isCurveOver k (X := X)
  have hr : r = s + q := shortExact_rank_eq hS; have := hS.mono_f
  exact (mumfordSlope_lt_seesaw_iff_of_isCurveOver k hS hs hq).1.mp
    (hE.mumfordSlope_lt_of_mono hs (by omega) f)

end ImplicitField
end CurveQuotientAndTwist
end Trichotomy

/-! ### 4. Hom-Vanishing, Schur Rigidity, and Even-Degree Rank-Two Extensions -/

/-- On any nonempty scheme `X`, a locally free kernel--image factorization has `rI ≤ r₂`. -/
theorem IsKernelImageFactorization.rank_image_le {X : Scheme.{u}} [Nonempty X]
    {r₁ r₂ rK rI : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} {φ : E₁.obj.obj ⟶ E₂.obj.obj}
    {K : FixedRank X rK} {I : FixedRank X rI} {ι : K.obj.obj ⟶ E₁.obj.obj}
    {π : E₁.obj.obj ⟶ I.obj.obj} {j : I.obj.obj ⟶ E₂.obj.obj}
    (hfac : IsKernelImageFactorization φ K I ι π j) : rI ≤ r₂ := by
  obtain ⟨_, _, hj, _⟩ := hfac; exact mono_rank_le j

section CurveMorphismRigidity
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

section FactorizationRigidity
variable {r₁ r₂ rK rI : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂}
  {φ : E₁.obj.obj ⟶ E₂.obj.obj} {K : FixedRank X rK} {I : FixedRank X rI}
  {ι : K.obj.obj ⟶ E₁.obj.obj} {π : E₁.obj.obj ⟶ I.obj.obj} {j : I.obj.obj ⟶ E₂.obj.obj}

/-- **Image slope sandwich**: for semistable `E₁, E₂` and `0 < rI`,
`μ_k(E₁) ≤ μ_k(I) ∧ μ_k(I) ≤ μ_k(E₂)`. -/
theorem IsKernelImageFactorization.mumfordSlope_bounds_of_isMumfordSemistable
    (hfac : IsKernelImageFactorization φ K I ι π j) (h₁ : IsMumfordSemistable k E₁)
    (h₂ : IsMumfordSemistable k E₂) (hrI : 0 < rI) :
    mumfordSlope k E₁ ≤ mumfordSlope k I ∧ mumfordSlope k I ≤ mumfordSlope k E₂ := by
  have := nonempty_of_isCurveOver k (X := X); obtain ⟨hzero, hS, hj, _⟩ := hfac
  refine ⟨?_, h₂.mumfordSlope_le_of_mono hrI j⟩
  rcases Nat.eq_zero_or_pos rK with rfl | hrK
  · have hr₁ : r₁ = rI := by have := shortExact_rank_eq hS; omega
    subst hr₁; have hIso : IsIso π := hS.isIso_g_iff.mpr (isZero_obj_of_rank_eq_zero K rfl)
    exact (mumfordSlope_congr k (asIso π)).le
  · exact h₁.mumfordSlope_le_quotient hS hrK hrI

/-- **Hom-vanishing**: for semistable `E₁, E₂` with `μ_k(E₂) < μ_k(E₁)`, any factorized `φ` has
`rI = 0`, `IsZero I.obj.obj`, and `φ = 0`. -/
theorem IsKernelImageFactorization.hom_eq_zero_of_isMumfordSemistable_of_lt
    (hfac : IsKernelImageFactorization φ K I ι π j) (h₁ : IsMumfordSemistable k E₁)
    (h₂ : IsMumfordSemistable k E₂) (hlt : mumfordSlope k E₂ < mumfordSlope k E₁) :
    rI = 0 ∧ Limits.IsZero I.obj.obj ∧ φ = 0 := by
  have hrI : rI = 0 := by
    by_contra hne
    obtain ⟨hle₁, hle₂⟩ :=
      hfac.mumfordSlope_bounds_of_isMumfordSemistable h₁ h₂ (Nat.pos_of_ne_zero hne)
    exact hlt.not_ge (hle₁.trans hle₂)
  have hZI : Limits.IsZero I.obj.obj := isZero_obj_of_rank_eq_zero I hrI
  obtain ⟨_, _, _, rfl⟩ := hfac; exact ⟨hrI, hZI, by rw [hZI.eq_of_tgt π 0, Limits.zero_comp]⟩

/-- **Schur rank rigidity**: for stable `E₁, E₂` with `μ_k(E₁) = μ_k(E₂)` and `0 < rI`, `rK = 0`,
`ι = 0`, `IsIso π`, and `r₁ = rI ∧ rI = r₂`. -/
theorem IsKernelImageFactorization.schur_rigidity_of_isMumfordStable_of_eq
    (hfac : IsKernelImageFactorization φ K I ι π j) (h₁ : IsMumfordStable k E₁)
    (h₂ : IsMumfordStable k E₂) (heq : mumfordSlope k E₁ = mumfordSlope k E₂) (hrI : 0 < rI) :
    rK = 0 ∧ ι = 0 ∧ IsIso π ∧ r₁ = rI ∧ rI = r₂ := by
  have := nonempty_of_isCurveOver k (X := X)
  obtain ⟨hle₁, hle₂⟩ := hfac.mumfordSlope_bounds_of_isMumfordSemistable h₁.isMumfordSemistable
    h₂.isMumfordSemistable hrI
  have hle_image : rI ≤ r₂ := hfac.rank_image_le; obtain ⟨hzero, hS, hj, _⟩ := hfac
  have hrK : rK = 0 := by
    by_contra hne
    exact ((h₁.mumfordSlope_lt_quotient hS (Nat.pos_of_ne_zero hne) hrI).trans_le hle₂).ne heq
  have hZK : Limits.IsZero K.obj.obj := isZero_obj_of_rank_eq_zero K hrK
  have hr₁_eq : r₁ = rI := by have := shortExact_rank_eq hS; omega
  have hrI_eq : rI = r₂ := by
    rcases lt_or_eq_of_le hle_image with hlt | hrk
    · exact absurd heq (hle₁.trans_lt (h₂.mumfordSlope_lt_of_mono hrI hlt j)).ne
    · exact hrk
  exact ⟨hrK, hZK.eq_of_src ι 0, hS.isIso_g_iff.mpr hZK, hr₁_eq, hrI_eq⟩

end FactorizationRigidity

section RankTwoExtensions
variable (k) {E : FixedRank X 2} {L₁ L₂ : FixedRank X 1} {f : L₁.obj.obj ⟶ E.obj.obj}
  {g : E.obj.obj ⟶ L₂.obj.obj} {hfg : f ≫ g = 0}

/-- **Even-degree rank-two extensions on curves**: if `deg_k(E) = 2 * m` and `0 → L₁ → E → L₂ → 0`
with `deg_k(L₂) ≤ deg_k(L₁)`, then `m ≤ deg_k(L₁)`, `μ_k(E) ≤ μ_k(L₁)`, `¬ IsMumfordStable k E`,
and `IsMumfordSemistable k E → IsStrictlyMumfordSemistable k E ∧ deg_k(L₁) = m ∧ deg_k(L₂) = m`. -/
theorem even_degree_rank_two_extension (hS : (ShortComplex.mk f g hfg).ShortExact) {m : ℤ}
    (hdegE : vectorBundleDegree k E = 2 * m)
    (hdegL : vectorBundleDegree k L₂ ≤ vectorBundleDegree k L₁) :
    m ≤ vectorBundleDegree k L₁ ∧ mumfordSlope k E ≤ mumfordSlope k L₁ ∧ ¬ IsMumfordStable k E ∧
      (IsMumfordSemistable k E → IsStrictlyMumfordSemistable k E ∧
        vectorBundleDegree k L₁ = m ∧ vectorBundleDegree k L₂ = m) := by
  have hadd : vectorBundleDegree k E = vectorBundleDegree k L₁ + vectorBundleDegree k L₂ :=
    vectorBundleDegree_add_of_shortExact_of_isCurveOver k hS rfl
  have hm : m ≤ vectorBundleDegree k L₁ := by omega
  have hdet_nonpos : mumfordSlopeDet k E L₁ ≤ 0 := by
    rw [mumfordSlopeDet_def, hdegE]; push_cast; omega
  have hslope : mumfordSlope k E ≤ mumfordSlope k L₁ :=
    (mumfordSlope_le_iff_mumfordSlopeDet_nonpos Nat.zero_lt_two Nat.zero_lt_one).mpr hdet_nonpos
  have := hS.mono_f
  have hnst : ¬ IsMumfordStable k E := fun hst ↦
    (hst.mumfordSlope_lt_of_mono Nat.zero_lt_one Nat.one_lt_two f).not_ge hslope
  refine ⟨hm, hslope, hnst, fun hss ↦ ⟨⟨hss, hnst⟩, ?_⟩⟩
  have hdet_le : mumfordSlopeDet k L₁ E ≤ 0 := hss.2 1 Nat.zero_lt_one L₁ f
  rw [mumfordSlopeDet_def, hdegE] at hdet_le; push_cast at hdet_le; omega

/-- **Atiyah self-extension specialization**: when `deg_k(E) = 2 * m` and `L₁.obj.obj ≅ L₂.obj.obj`
in `0 → L₁ → E → L₂ → 0`, `deg_k(L₁) = m`, `deg_k(L₂) = m`, `μ_k(E) = μ_k(L₁)`,
`¬ IsMumfordStable k E`, and `IsMumfordSemistable k E → IsStrictlyMumfordSemistable k E`. -/
theorem even_degree_rank_two_selfExtension (hS : (ShortComplex.mk f g hfg).ShortExact) {m : ℤ}
    (hdegE : vectorBundleDegree k E = 2 * m)
    (hiso : Nonempty (L₁.obj.obj ≅ L₂.obj.obj)) :
    vectorBundleDegree k L₁ = m ∧ vectorBundleDegree k L₂ = m ∧
      mumfordSlope k E = mumfordSlope k L₁ ∧ ¬ IsMumfordStable k E ∧
      (IsMumfordSemistable k E → IsStrictlyMumfordSemistable k E) := by
  obtain ⟨e⟩ := hiso
  have heqL : vectorBundleDegree k L₁ = vectorBundleDegree k L₂ := vectorBundleDegree_congr k e
  have hadd : vectorBundleDegree k E = vectorBundleDegree k L₁ + vectorBundleDegree k L₂ :=
    vectorBundleDegree_add_of_shortExact_of_isCurveOver k hS rfl
  have hL₁ : vectorBundleDegree k L₁ = m := by omega
  obtain ⟨_, _, hnst, hss_imp⟩ := even_degree_rank_two_extension k hS hdegE heqL.symm.le
  have hslope_eq : mumfordSlope k E = mumfordSlope k L₁ := by
    refine (mumfordSlope_eq_iff_mumfordSlopeDet_eq_zero Nat.zero_lt_two Nat.zero_lt_one).mpr ?_
    rw [mumfordSlopeDet_def, hdegE, hL₁]; push_cast; ring
  exact ⟨hL₁, by omega, hslope_eq, hnst, fun hss ↦ (hss_imp hss).1⟩

end RankTwoExtensions
end CurveMorphismRigidity

/-! ### 5. Rank-Zero Boundary Witness and Projective-Line Trichotomy & Factorization Witnesses -/

/-- Boundary witness on `projectiveLine k` showing that `μ̂_k(E₁) ≤ μ̂_k(E₂) ↔
μ̂_k(E₂) ≤ μ̂_k(E₃)` fails at `r₁ = 0`, `r₃ = 1` (`0 → 0 → 𝒪_{ℙ¹_k} → 𝒪_{ℙ¹_k} → 0`). -/
theorem not_extendedMumfordSlope_seesaw_at_rank_zero (k : Type u) [Field k] :
    ∃ (E₁ : FixedRank (projectiveLine k) 0) (E₂ E₃ : FixedRank (projectiveLine k) 1)
      (f : E₁.obj.obj ⟶ E₂.obj.obj) (g : E₂.obj.obj ⟶ E₃.obj.obj) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact ∧
      ¬ (extendedMumfordSlope k E₁ ≤ extendedMumfordSlope k E₂ ↔
        extendedMumfordSlope k E₂ ≤ extendedMumfordSlope k E₃) := by
  have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree (projectiveLine k)).ι :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  let E₁ : FixedRank (projectiveLine k) 0 := FixedRank.free (projectiveLine k) 0
  let E₂ : FixedRank (projectiveLine k) 1 := projectiveLine.twistingFixedRankOne k 0
  obtain ⟨hzero₀, hS⟩ := biprod_shortExact E₁ E₂
  have hr₂ : 0 + 1 = 1 := zero_add 1
  let E₂' : FixedRank (projectiveLine k) 1 := hr₂ ▸ E₁.biprod E₂
  have hobj : E₂'.obj.obj = (E₁.biprod E₂).obj.obj := by cases hr₂; rfl
  let f' : E₁.obj.obj ⟶ E₂'.obj.obj :=
    (Limits.biprod.inl ≫ (biprodObjIso E₁ E₂).inv) ≫ eqToHom hobj.symm
  let g' : E₂'.obj.obj ⟶ E₂.obj.obj := eqToHom hobj ≫ (biprodObjIso E₁ E₂).hom ≫ Limits.biprod.snd
  have hfg' : f' ≫ g' = 0 := by
    dsimp only [f', g']
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hzero₀]
  have hS' : (ShortComplex.mk f' g' hfg').ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ hzero₀)
        (Iso.refl _) (eqToIso hobj.symm) (Iso.refl _)
        (by dsimp only [f']; rw [Iso.refl_hom, Category.id_comp, eqToIso.hom])
        (by dsimp only [g']; rw [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.refl_hom, Category.comp_id])) hS
  exact ⟨E₁, E₂', E₂, f', g', hfg', hS',
    mt (extendedMumfordSlope_shortExact_seesaw_iff k hS').mp (by omega)⟩

end FiniteLocallyFreeSheaf.FixedRank

namespace projectiveLine
open FiniteLocallyFreeSheaf FiniteLocallyFreeSheaf.FixedRank

section Witnesses
variable (k : Type u) [Field k]

/-- Every twisting rank-one bundle `𝒪_{ℙ¹_k}(n)` (`n : ℤ`) on `projectiveLine k` is stable. -/
theorem isMumfordStable_twistingFixedRankOne (n : ℤ) :
    IsMumfordStable k (twistingFixedRankOne k n) := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := projectiveLine k)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := projectiveLine k) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := projectiveLine k) 1
  exact isMumfordStable_one k (twistingFixedRankOne k n)

/-- Every balanced sum `𝒪_{ℙ¹_k}(n) ⊕ 𝒪_{ℙ¹_k}(n)` (`n : ℤ`) is strictly Mumford semistable. -/
theorem isStrictlyMumfordSemistable_biprodLine_self (n : ℤ) :
    IsStrictlyMumfordSemistable k
      (biprodLine (twistingInvertibleSheaf k n) (twistingInvertibleSheaf k n)) :=
  ⟨(isMumfordSemistable_biprodLine_iff k _ _).mpr rfl,
    not_isMumfordStable_biprodLine_of_isCurveOver k _ _⟩

/-- Every unbalanced sum `𝒪_{ℙ¹_k}(n + 1) ⊕ 𝒪_{ℙ¹_k}(n)` (`n : ℤ`) is Mumford unstable. -/
theorem isMumfordUnstable_biprodLine_succ (n : ℤ) :
    IsMumfordUnstable k
      (biprodLine (twistingInvertibleSheaf k (n + 1)) (twistingInvertibleSheaf k n)) :=
  ⟨Nat.zero_lt_two, mt (isMumfordSemistable_biprodLine_iff k _ _).mp
    (by simp [eulerDegree_twistingInvertibleSheaf])⟩

/-- **Projective-line trichotomy witnesses**: `projectiveLine k` is nontrivial, and for all `n : ℤ`,
`𝒪(n)` is stable, `𝒪(n) ⊕ 𝒪(n)` is strictly semistable, and `𝒪(n + 1) ⊕ 𝒪(n)` is unstable. -/
theorem mumfordStability_trichotomy_witnesses : Nontrivial (projectiveLine k) ∧
      (∀ n : ℤ, IsMumfordStable k (twistingFixedRankOne k n)) ∧
      (∀ n : ℤ, IsStrictlyMumfordSemistable k
        (biprodLine (twistingInvertibleSheaf k n) (twistingInvertibleSheaf k n))) ∧
      (∀ n : ℤ, IsMumfordUnstable k
        (biprodLine (twistingInvertibleSheaf k (n + 1)) (twistingInvertibleSheaf k n))) :=
  ⟨nontrivial_projectiveLine_of_field k, isMumfordStable_twistingFixedRankOne k,
    isStrictlyMumfordSemistable_biprodLine_self k, isMumfordUnstable_biprodLine_succ k⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsStrictlyMumfordSemistable` on `ℙ¹_k`. -/
theorem exists_isStrictlyMumfordSemistable_witnesses :
    Nontrivial (projectiveLine k) ∧
      (∃ E : FixedRank (projectiveLine k) 2, IsStrictlyMumfordSemistable k E) ∧
      (∃ E : FixedRank (projectiveLine k) 1, ¬ IsStrictlyMumfordSemistable k E) :=
  ⟨nontrivial_projectiveLine_of_field k,
    ⟨biprodLine (twistingInvertibleSheaf k 0) (twistingInvertibleSheaf k 0),
      isStrictlyMumfordSemistable_biprodLine_self k 0⟩,
    ⟨twistingFixedRankOne k 0,
      (isMumfordStable_twistingFixedRankOne k 0).not_isStrictlyMumfordSemistable⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsMumfordUnstable` on `ℙ¹_k`. -/
theorem exists_isMumfordUnstable_witnesses :
    Nontrivial (projectiveLine k) ∧
      (∃ E : FixedRank (projectiveLine k) 2, IsMumfordUnstable k E) ∧
      (∃ E : FixedRank (projectiveLine k) 1, ¬ IsMumfordUnstable k E) :=
  ⟨nontrivial_projectiveLine_of_field k,
    ⟨biprodLine (twistingInvertibleSheaf k 1) (twistingInvertibleSheaf k 0),
      isMumfordUnstable_biprodLine_succ k 0⟩,
    ⟨twistingFixedRankOne k 0,
      (isMumfordStable_twistingFixedRankOne k 0).not_isMumfordUnstable⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsKernelImageFactorization` on `ℙ¹_k`. -/
theorem exists_isKernelImageFactorization_witnesses :
    Nontrivial (projectiveLine k) ∧
      (∃ (E₁ : FixedRank (projectiveLine k) 2) (E₂ K I : FixedRank (projectiveLine k) 1)
          (φ : E₁.obj.obj ⟶ E₂.obj.obj) (ι : K.obj.obj ⟶ E₁.obj.obj)
          (π : E₁.obj.obj ⟶ I.obj.obj) (j : I.obj.obj ⟶ E₂.obj.obj),
          IsKernelImageFactorization φ K I ι π j) ∧
      (∃ (E₁ E₂ K I : FixedRank (projectiveLine k) 1) (φ : E₁.obj.obj ⟶ E₂.obj.obj)
          (ι : K.obj.obj ⟶ E₁.obj.obj) (π : E₁.obj.obj ⟶ I.obj.obj) (j : I.obj.obj ⟶ E₂.obj.obj),
          ¬ IsKernelImageFactorization φ K I ι π j) := by
  let L := twistingFixedRankOne k 0; obtain ⟨hzero, hS⟩ := biprod_shortExact L L
  refine ⟨nontrivial_projectiveLine_of_field k,
    ⟨L.biprod L, L, L, L, _, _, _, 𝟙 L.obj.obj, hzero, hS, inferInstance, Category.comp_id _⟩,
    ⟨L, L, L, L, 𝟙 L.obj.obj, 0, 0, 𝟙 L.obj.obj, ?_⟩⟩
  rintro ⟨_, hS', _, _⟩
  have := nonempty_of_isCurveOver k (X := projectiveLine k)
  have hr : (1 : ℕ) = 1 + 1 := shortExact_rank_eq hS'; omega

end Witnesses
end projectiveLine
end
end TauCeti.AlgebraicGeometry
