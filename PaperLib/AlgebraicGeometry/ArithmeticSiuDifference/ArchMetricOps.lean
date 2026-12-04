module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.ArchContinuousMetric
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Tensor Products, Duals, Powers, and Pullbacks of Continuous Archimedean Metrics

This module constructs the canonical algebraic and functorial operations on `ArchContinuousMetric`
from `PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.ArchContinuousMetric`:

1. **Tensor product (`ArchContinuousMetric.tensorProduct`)**: continuous metric on
   `L₁.tensorProduct L₂` characterized by `‖s₁ ⊗ s₂‖ = ‖s₁‖ · ‖s₂‖`, additive relative potentials,
   and monotonicity.
2. **Dual (`ArchContinuousMetric.dual`)**: continuous metric on `L.dual` characterized on pure
   tensors by `‖s ⊗ t‖_{m ⊗ m^∨} = ‖⟨s, t⟩‖_{ev}` (`tensorProduct_dual_norm_tmulSection`), making
   `m ⊗ m^∨` independent of `m` (`tensorProduct_dual_eq`) and negating relative potentials.
3. **Powers (`ArchContinuousMetric.pow`, `ArchContinuousMetric.zpow`)**: natural and integer tensor
   powers `L^{⊗ k}` with multiplicative section norms and linear relative potentials.
4. **Pullback (`ArchContinuousMetric.pullback`)**: functorial pullback along `K`-morphisms
   `φ : Y ⟶ X` together with compatibility isomorphisms `pullbackTrivialIso` and
   `pullbackTensorProductIso`.

## Main declarations

- `AlgebraicGeometry.ArchContinuousMetric.tensorProduct`,
  `AlgebraicGeometry.ArchContinuousMetric.dualPairScalar`,
  `AlgebraicGeometry.ArchContinuousMetric.dual`.
- `AlgebraicGeometry.ArchContinuousMetric.pow`,
  `AlgebraicGeometry.ArchContinuousMetric.zpow`.
- `AlgebraicGeometry.ArchContinuousMetric.pullback`,
  `AlgebraicGeometry.ArchContinuousMetric.pullbackTrivialIso`,
  `AlgebraicGeometry.ArchContinuousMetric.pullbackTensorProductIso`.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

namespace ArchContinuousMetric

section Operations

variable {K : Type u} [NormedField K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
  {L L₁ L₂ : InvertibleSheaf X}

private abbrev LocalFrame {Y : Scheme.{u}} (M : InvertibleSheaf Y) :=
  Σ (V : Y.Opens), {e : Γ(M.obj, V) // V ≤ M.obj.nonvanishingLocus e}

private lemma le_nonvanishingLocus_res {Y : Scheme.{u}} (M : InvertibleSheaf Y) {V W : Y.Opens}
    (h : W ≤ V) {g : Γ(M.obj, V)} (hg : V ≤ M.obj.nonvanishingLocus g) :
    W ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map (homOfLE h).op g) := by
  rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (h.trans hg)

private lemma eqToIso_inv_hom_app_obj_eq {A B : InvertibleSheaf X} (h : A = B) (U : X.Opens)
    (x : Γ(B.obj, U)) :
    (eqToIso h.symm).inv.hom.app U
        ((eqToIso (congrArg ObjectProperty.FullSubcategory.obj h.symm)).hom.app U x) = x := by
  subst h; rfl

/-- Tensor product `m₁.tensorProduct m₂` of continuous metrics on `L₁.tensorProduct L₂`. -/
noncomputable def tensorProduct (m₁ : ArchContinuousMetric K L₁)
    (m₂ : ArchContinuousMetric K L₂) : ArchContinuousMetric K (L₁.tensorProduct L₂) :=
  ofLocalBasis (L₁.tensorProduct L₂) (ι := LocalFrame L₁ × LocalFrame L₂) (fun i ↦ i.1.1 ⊓ i.2.1)
    (fun x ↦ by
      obtain ⟨V₁, e₁, hx₁, h₁⟩ := exists_local_nonvanishing_section L₁ x
      obtain ⟨V₂, e₂, hx₂, h₂⟩ := exists_local_nonvanishing_section L₂ x
      exact ⟨(⟨V₁, e₁, h₁⟩, ⟨V₂, e₂, h₂⟩), hx₁, hx₂⟩)
    (fun i ↦ InvertibleSheaf.tmulSection L₁ L₂ (i.1.1 ⊓ i.2.1)
      (L₁.obj.presheaf.map (homOfLE inf_le_left).op i.1.2.1)
      (L₂.obj.presheaf.map (homOfLE inf_le_right).op i.2.2.1))
    (fun i _ hx ↦ by
      rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
      exact ⟨le_nonvanishingLocus_res L₁ inf_le_left i.1.2.2 hx,
        le_nonvanishingLocus_res L₂ inf_le_right i.2.2.2 hx⟩)
    (fun i p ↦ m₁.norm i.1.1 i.1.2.1 p * m₂.norm i.2.1 i.2.2.1 p)
    (fun i p hp ↦ mul_pos (m₁.norm_pos_of_mem_nonvanishingLocus _ _ p (i.1.2.2 hp.1))
      (m₂.norm_pos_of_mem_nonvanishingLocus _ _ p (i.2.2.2 hp.2)))
    (fun i ↦ ((m₁.continuousOn_norm i.1.1 i.1.2.1).mono
        (fun _ (hq : _ ∈ {p : X.Analytification K | p.toScheme ∈ i.1.1 ⊓ i.2.1}) ↦ hq.1)).mul
      ((m₂.continuousOn_norm i.2.1 i.2.2.1).mono
        (fun _ (hq : _ ∈ {p : X.Analytification K | p.toScheme ∈ i.1.1 ⊓ i.2.1}) ↦ hq.2)))
    (fun i j W hi hj u p hpW hu ↦ by
      have hi₁ : W ≤ i.1.1 := hi.trans inf_le_left; have hi₂ : W ≤ i.2.1 := hi.trans inf_le_right
      have hj₁ : W ≤ j.1.1 := hj.trans inf_le_left; have hj₂ : W ≤ j.2.1 := hj.trans inf_le_right
      obtain ⟨a₁, ha₁⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res L₁ hi₁ i.1.2.2) (L₁.obj.presheaf.map (homOfLE hj₁).op j.1.2.1)
      obtain ⟨a₂, ha₂⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res L₂ hi₂ i.2.2.2) (L₂.obj.presheaf.map (homOfLE hj₂).op j.2.2.1)
      dsimp only at ha₁ ha₂
      have hua : a₁ * a₂ = u := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          (le_nonvanishingLocus_res (L₁.tensorProduct L₂) hi fun _ hx ↦ by
            rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
            exact ⟨le_nonvanishingLocus_res L₁ inf_le_left i.1.2.2 hx,
              le_nonvanishingLocus_res L₂ inf_le_right i.2.2.2 hx⟩)
        dsimp only; rw [hu, InvertibleSheaf.map_tmulSection, InvertibleSheaf.map_tmulSection]
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        rw [mul_smul, ← InvertibleSheaf.tmulSection_smul_right L₁ L₂ W a₂,
          ← InvertibleSheaf.tmulSection_smul_left L₁ L₂ W a₁, ha₁, ha₂]
      rw [← m₁.norm_res hj₁ _ p hpW, ← m₂.norm_res hj₂ _ p hpW, ← ha₁, ← ha₂, m₁.norm_smul,
        m₂.norm_smul, m₁.norm_res hi₁ _ p hpW, m₂.norm_res hi₂ _ p hpW, ← hua,
        Scheme.Analytification.evalNorm_mul]
      ring)

/-- On pure tensor sections `tmulSection`, `(m₁.tensorProduct m₂).norm` factors as
`m₁.norm * m₂.norm`. -/
theorem tensorProduct_norm_tmulSection (m₁ : ArchContinuousMetric K L₁)
    (m₂ : ArchContinuousMetric K L₂) (U : X.Opens) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U))
    (p : X.Analytification K) :
    (m₁.tensorProduct m₂).norm U (InvertibleSheaf.tmulSection L₁ L₂ U s₁ s₂) p =
      m₁.norm U s₁ p * m₂.norm U s₂ p := by
  by_cases hpU : p.toScheme ∈ U
  · by_cases h₁ : p.toScheme ∈ L₁.obj.nonvanishingLocus s₁
    · by_cases h₂ : p.toScheme ∈ L₂.obj.nonvanishingLocus s₂
      · let W₁ := L₁.obj.nonvanishingLocus s₁; let W₂ := L₂.obj.nonvanishingLocus s₂
        let e₁ := L₁.obj.presheaf.map (homOfLE (L₁.obj.nonvanishingLocus_le s₁)).op s₁
        let e₂ := L₂.obj.presheaf.map (homOfLE (L₂.obj.nonvanishingLocus_le s₂)).op s₂
        have he₁ : W₁ ≤ L₁.obj.nonvanishingLocus e₁ := by
          rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
        have he₂ : W₂ ≤ L₂.obj.nonvanishingLocus e₂ := by
          rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
        have hW : W₁ ⊓ W₂ ≤ U := inf_le_left.trans (L₁.obj.nonvanishingLocus_le s₁)
        have hres : (L₁.tensorProduct L₂).obj.presheaf.map (homOfLE hW).op
            (InvertibleSheaf.tmulSection L₁ L₂ U s₁ s₂) =
            InvertibleSheaf.tmulSection L₁ L₂ (W₁ ⊓ W₂)
              (L₁.obj.presheaf.map (homOfLE inf_le_left).op e₁)
              (L₂.obj.presheaf.map (homOfLE inf_le_right).op e₂) := by
          rw [InvertibleSheaf.map_tmulSection]
          simp only [e₁, e₂, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
        have h12 : p.toScheme ∈ W₁ ⊓ W₂ := ⟨h₁, h₂⟩
        let idx : LocalFrame L₁ × LocalFrame L₂ := (⟨W₁, e₁, he₁⟩, ⟨W₂, e₂, he₂⟩)
        rw [← (m₁.tensorProduct m₂).norm_res hW _ p h12, hres, tensorProduct,
          ofLocalBasis_norm_apply _ _ _ _ _ _ _ _ _ idx h12,
          m₁.norm_res (L₁.obj.nonvanishingLocus_le s₁) s₁ p h₁,
          m₂.norm_res (L₂.obj.nonvanishingLocus_le s₂) s₂ p h₂]
      · obtain ⟨V, r, g, hpV, hr, hres⟩ := exists_vanishing_coord h₂
        rw [m₂.norm_eq_zero_of_notMem_nonvanishingLocus h₂, mul_zero,
          ← (m₁.tensorProduct m₂).norm_res (inf_le_left : U ⊓ V ≤ U) _ p ⟨hpU, hpV⟩,
          InvertibleSheaf.map_tmulSection, hres,
          InvertibleSheaf.tmulSection_smul_right L₁ L₂ _,
          (m₁.tensorProduct m₂).norm_smul,
          Scheme.Analytification.evalNorm_eq_zero_of_notMem_basicOpen r hr, zero_mul]
    · obtain ⟨V, r, g, hpV, hr, hres⟩ := exists_vanishing_coord h₁
      rw [m₁.norm_eq_zero_of_notMem_nonvanishingLocus h₁, zero_mul,
        ← (m₁.tensorProduct m₂).norm_res (inf_le_left : U ⊓ V ≤ U) _ p ⟨hpU, hpV⟩,
        InvertibleSheaf.map_tmulSection, hres,
        InvertibleSheaf.tmulSection_smul_left L₁ L₂ _,
        (m₁.tensorProduct m₂).norm_smul,
        Scheme.Analytification.evalNorm_eq_zero_of_notMem_basicOpen r hr, zero_mul]
  · rw [(m₁.tensorProduct m₂).norm_of_notMem U _ p hpU, m₁.norm_of_notMem U s₁ p hpU, zero_mul]

/-- Relative potentials add under `tensorProduct`. -/
theorem relPotential_tensorProduct (m₁ m₁' : ArchContinuousMetric K L₁)
    (m₂ m₂' : ArchContinuousMetric K L₂) :
    (m₁.tensorProduct m₂).relPotential (m₁'.tensorProduct m₂') =
      m₁.relPotential m₁' + m₂.relPotential m₂' := by
  ext p
  obtain ⟨V₁, s₁, hp₁, hs₁⟩ := exists_local_nonvanishing_section L₁ p.toScheme
  obtain ⟨V₂, s₂, hp₂, hs₂⟩ := exists_local_nonvanishing_section L₂ p.toScheme
  have he₁ := le_nonvanishingLocus_res L₁ (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hs₁ ⟨hp₁, hp₂⟩
  have he₂ := le_nonvanishingLocus_res L₂ (inf_le_right : V₁ ⊓ V₂ ≤ V₂) hs₂ ⟨hp₁, hp₂⟩
  have he12 : p.toScheme ∈ (L₁.tensorProduct L₂).obj.nonvanishingLocus
      (InvertibleSheaf.tmulSection L₁ L₂ (V₁ ⊓ V₂)
        (L₁.obj.presheaf.map (homOfLE inf_le_left).op s₁)
        (L₂.obj.presheaf.map (homOfLE inf_le_right).op s₂)) := by
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection]; exact ⟨he₁, he₂⟩
  rw [relPotential_apply_of_mem_nonvanishingLocus _ _ he12,
    ContinuousMap.add_apply, relPotential_apply_of_mem_nonvanishingLocus _ _ he₁,
    relPotential_apply_of_mem_nonvanishingLocus _ _ he₂, tensorProduct_norm_tmulSection,
    tensorProduct_norm_tmulSection, mul_div_mul_comm, Real.log_mul
      (div_pos (m₁.norm_pos_of_mem_nonvanishingLocus _ _ p he₁)
        (m₁'.norm_pos_of_mem_nonvanishingLocus _ _ p he₁)).ne'
      (div_pos (m₂.norm_pos_of_mem_nonvanishingLocus _ _ p he₂)
        (m₂'.norm_pos_of_mem_nonvanishingLocus _ _ p he₂)).ne']

/-- Tensor product of continuous metrics is monotone in each factor. -/
theorem tensorProduct_mono {m₁ m₁' : ArchContinuousMetric K L₁} {m₂ m₂' : ArchContinuousMetric K L₂}
    (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') : m₁.tensorProduct m₂ ≤ m₁'.tensorProduct m₂' := fun p ↦ by
  have h := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_tensorProduct m₁ m₁' m₂ m₂')
  simp only [ContinuousMap.add_apply] at h; rw [h]; exact add_nonneg (h₁ p) (h₂ p)

/-- Canonical scalar pairing `Γ(L, U) × Γ(L^∨, U) → Γ(X, U)` induced by internal-Hom evaluation
`ihom.ev L.obj` on pure tensors `InvertibleSheaf.tmulSection L L.dual U s t`. -/
@[expose] noncomputable def dualPairScalar (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U))
    (t : Γ(L.dual.obj, U)) : Γ(X, U) :=
  ((InvertibleSheaf.tensorProductObjIso L L.dual).hom ≫
    (L.obj ◁ eqToHom (InvertibleSheaf.dual_obj L)) ≫
    (ihom.ev L.obj).app (𝟙_ X.Modules)).app U (InvertibleSheaf.tmulSection L L.dual U s t)

/-- Definitional unfolding of `dualPairScalar`. -/
theorem dualPairScalar_def (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U))
    (t : Γ(L.dual.obj, U)) :
    dualPairScalar L U s t =
      ((InvertibleSheaf.tensorProductObjIso L L.dual).hom ≫
        (L.obj ◁ eqToHom (InvertibleSheaf.dual_obj L)) ≫
        (ihom.ev L.obj).app (𝟙_ X.Modules)).app U
        (InvertibleSheaf.tmulSection L L.dual U s t) := rfl

/-- Restriction compatibility for `dualPairScalar`. -/
@[simp, grind =] theorem dualPairScalar_res (L : InvertibleSheaf X) {U W : X.Opens} (h : W ≤ U)
    (s : Γ(L.obj, U)) (t : Γ(L.dual.obj, U)) :
    X.presheaf.map (homOfLE h).op (dualPairScalar L U s t) =
      dualPairScalar L W (L.obj.presheaf.map (homOfLE h).op s)
        (L.dual.obj.presheaf.map (homOfLE h).op t) := by
  dsimp only [dualPairScalar]
  rw [← InvertibleSheaf.map_tmulSection]
  let φ : (L.tensorProduct L.dual).obj ⟶ 𝟙_ X.Modules :=
    (InvertibleSheaf.tensorProductObjIso L L.dual).hom ≫
      (L.obj ◁ eqToHom (InvertibleSheaf.dual_obj L)) ≫
      (ihom.ev L.obj).app (𝟙_ X.Modules)
  have hnat := φ.mapPresheaf.naturality_apply (homOfLE h).op
    (InvertibleSheaf.tmulSection L L.dual U s t)
  exact hnat.symm

/-- Left `Γ(X, U)`-linearity of `dualPairScalar`. -/
@[simp] theorem dualPairScalar_smul_left (L : InvertibleSheaf X) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(L.obj, U)) (t : Γ(L.dual.obj, U)) :
    dualPairScalar L U (r • s) t = r * dualPairScalar L U s t := by
  dsimp only [dualPairScalar]
  rw [InvertibleSheaf.tmulSection_smul_left, Scheme.Modules.Hom.app_smul]
  rfl

/-- Right `Γ(X, U)`-linearity of `dualPairScalar`. -/
@[simp] theorem dualPairScalar_smul_right (L : InvertibleSheaf X) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(L.obj, U)) (t : Γ(L.dual.obj, U)) :
    dualPairScalar L U s (r • t) = r * dualPairScalar L U s t := by
  dsimp only [dualPairScalar]
  rw [InvertibleSheaf.tmulSection_smul_right, Scheme.Modules.Hom.app_smul]
  rfl

private lemma basicOpen_dualPairScalar (L : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(L.dual.obj, U)) :
    X.basicOpen (dualPairScalar L U s t) =
      L.obj.nonvanishingLocus s ⊓ L.dual.obj.nonvanishingLocus t := by
  let evIso : L.obj ⊗ (L.obj.dual : X.Modules) ≅ 𝟙_ X.Modules :=
    InvertibleSheaf.evaluationDualIsoSheaf L
  let eDual : (L.tensorProduct L.dual).obj ≅ 𝟙_ X.Modules :=
    InvertibleSheaf.tensorProductObjIso L L.dual ≪≫
      whiskerLeftIso L.obj (eqToIso (InvertibleSheaf.dual_obj L)) ≪≫ evIso
  have hhom : eDual.hom =
      (InvertibleSheaf.tensorProductObjIso L L.dual).hom ≫
        (L.obj ◁ eqToHom (InvertibleSheaf.dual_obj L)) ≫
        (ihom.ev L.obj).app (𝟙_ X.Modules) := by
    change (InvertibleSheaf.tensorProductObjIso L L.dual).hom ≫
        (L.obj ◁ eqToHom (InvertibleSheaf.dual_obj L)) ≫ evIso.hom = _
    rw [show evIso.hom = (ihom.ev L.obj).app (𝟙_ X.Modules) from
      InvertibleSheaf.evaluationDualIsoSheaf_hom L]
  calc X.basicOpen (dualPairScalar L U s t)
      = (𝟙_ X.Modules).nonvanishingLocus
          (eDual.hom.app U (InvertibleSheaf.tmulSection L L.dual U s t)) := by
        rw [dualPairScalar_def, ← hhom]
        exact (Scheme.Modules.nonvanishingLocus_unit (X := X) (U := U) _).symm
    _ = (L.tensorProduct L.dual).obj.nonvanishingLocus
          (InvertibleSheaf.tmulSection L L.dual U s t) :=
        Scheme.Modules.nonvanishingLocus_hom_app eDual _
    _ = L.obj.nonvanishingLocus s ⊓ L.dual.obj.nonvanishingLocus t :=
        InvertibleSheaf.nonvanishingLocus_tmulSection L L.dual U s t

/-- Pairing nonvanishing sections gives a nonvanishing regular function. -/
theorem mem_basicOpen_dualPairScalar (L : InvertibleSheaf X) {U : X.Opens}
    {s : Γ(L.obj, U)} {t : Γ(L.dual.obj, U)} {x : X}
    (hs : x ∈ L.obj.nonvanishingLocus s) (ht : x ∈ L.dual.obj.nonvanishingLocus t) :
    x ∈ X.basicOpen (dualPairScalar L U s t) := by
  rw [basicOpen_dualPairScalar]; exact ⟨hs, ht⟩

/-- Dual continuous metric `m.dual` on `L.dual`, characterized by
`‖s‖_m · ‖t‖_{m^∨} = ‖dualPairScalar L U s t‖_{ev}` on all local sections. -/
noncomputable def dual (m : ArchContinuousMetric K L) : ArchContinuousMetric K L.dual :=
  ofLocalBasis L.dual (ι := LocalFrame L × LocalFrame L.dual) (fun i ↦ i.1.1 ⊓ i.2.1)
    (fun x ↦ by
      obtain ⟨V₁, e, hx₁, he⟩ := exists_local_nonvanishing_section L x
      obtain ⟨V₂, f, hx₂, hf⟩ := exists_local_nonvanishing_section L.dual x
      exact ⟨(⟨V₁, e, he⟩, ⟨V₂, f, hf⟩), hx₁, hx₂⟩)
    (fun i ↦ L.dual.obj.presheaf.map (homOfLE inf_le_right).op i.2.2.1)
    (fun i _ hx ↦ le_nonvanishingLocus_res L.dual inf_le_right i.2.2.2 hx)
    (fun i p ↦
      p.evalNorm (i.1.1 ⊓ i.2.1)
        (dualPairScalar L (i.1.1 ⊓ i.2.1)
          (L.obj.presheaf.map (homOfLE inf_le_left).op i.1.2.1)
          (L.dual.obj.presheaf.map (homOfLE inf_le_right).op i.2.2.1)) /
      m.norm i.1.1 i.1.2.1 p)
    (fun i p hp ↦ div_pos
      (Scheme.Analytification.evalNorm_pos_of_mem_basicOpen _
        (mem_basicOpen_dualPairScalar L
          (le_nonvanishingLocus_res L inf_le_left i.1.2.2 hp)
          (le_nonvanishingLocus_res L.dual inf_le_right i.2.2.2 hp)))
      (m.norm_pos_of_mem_nonvanishingLocus _ _ p (i.1.2.2 hp.1)))
    (fun i ↦
      ((Scheme.Analytification.continuousOn_evalNorm (i.1.1 ⊓ i.2.1) _).div
        ((m.continuousOn_norm i.1.1 i.1.2.1).mono
          (fun _ (hq : _ ∈ {p : X.Analytification K | p.toScheme ∈ i.1.1 ⊓ i.2.1}) ↦ hq.1))
        fun _ hq ↦ (m.norm_pos_of_mem_nonvanishingLocus _ _ _ (i.1.2.2 hq.1)).ne'))
    (fun i j W hi hj u p hpW hu ↦ by
      have hi₁ : W ≤ i.1.1 := hi.trans inf_le_left; have hi₂ : W ≤ i.2.1 := hi.trans inf_le_right
      have hj₁ : W ≤ j.1.1 := hj.trans inf_le_left; have hj₂ : W ≤ j.2.1 := hj.trans inf_le_right
      obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res L hi₁ i.1.2.2) (L.obj.presheaf.map (homOfLE hj₁).op j.1.2.1)
      dsimp only at ha
      have hu' : u • L.dual.obj.presheaf.map (homOfLE hi₂).op i.2.2.1 =
          L.dual.obj.presheaf.map (homOfLE hj₂).op j.2.2.1 := by
        simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
          using hu
      have hpair : X.presheaf.map (homOfLE hj).op (dualPairScalar L (j.1.1 ⊓ j.2.1)
            (L.obj.presheaf.map (homOfLE inf_le_left).op j.1.2.1)
            (L.dual.obj.presheaf.map (homOfLE inf_le_right).op j.2.2.1)) =
          (a * u) * X.presheaf.map (homOfLE hi).op (dualPairScalar L (i.1.1 ⊓ i.2.1)
            (L.obj.presheaf.map (homOfLE inf_le_left).op i.1.2.1)
            (L.dual.obj.presheaf.map (homOfLE inf_le_right).op i.2.2.1)) := by
        rw [dualPairScalar_res, dualPairScalar_res]
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        rw [← ha, ← hu', dualPairScalar_smul_left, dualPairScalar_smul_right]; ring
      have ha_pos : 0 < p.evalNorm W a := by
        have hm : p.toScheme ∈ L.obj.nonvanishingLocus
            (L.obj.presheaf.map (homOfLE hj₁).op j.1.2.1) :=
          le_nonvanishingLocus_res L hj₁ j.1.2.2 hpW
        rw [← ha, Scheme.Modules.nonvanishingLocus_smul] at hm
        exact Scheme.Analytification.evalNorm_pos_of_mem_basicOpen _ hm.1
      have hmi_pos : 0 < m.norm i.1.1 i.1.2.1 p :=
        m.norm_pos_of_mem_nonvanishingLocus _ _ p (i.1.2.2 (hi₁ hpW))
      rw [← Scheme.Analytification.evalNorm_res hj _ hpW, hpair,
        Scheme.Analytification.evalNorm_mul, Scheme.Analytification.evalNorm_mul,
        Scheme.Analytification.evalNorm_res hi _ hpW,
        ← m.norm_res hj₁ _ p hpW, ← ha, m.norm_smul, m.norm_res hi₁ _ p hpW]
      field_simp [ha_pos.ne', hmi_pos.ne'])

/-- Evaluation of `(m.tensorProduct m.dual)` on pure tensors `InvertibleSheaf.tmulSection` equals
the evaluation norm of `dualPairScalar L U s t`. -/
theorem tensorProduct_dual_norm_tmulSection (m : ArchContinuousMetric K L) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(L.dual.obj, U)) (p : X.Analytification K) :
    (m.tensorProduct m.dual).norm U (InvertibleSheaf.tmulSection L L.dual U s t) p =
      p.evalNorm U (dualPairScalar L U s t) := by
  by_cases hpU : p.toScheme ∈ U
  · by_cases hs : p.toScheme ∈ L.obj.nonvanishingLocus s
    · by_cases ht : p.toScheme ∈ L.dual.obj.nonvanishingLocus t
      · obtain ⟨V₁, e, hp₁, he⟩ := exists_local_nonvanishing_section L p.toScheme
        obtain ⟨V₂, f, hp₂, hf⟩ := exists_local_nonvanishing_section L.dual p.toScheme
        let W : X.Opens := U ⊓ (V₁ ⊓ V₂)
        have hWU : W ≤ U := inf_le_left
        have hWV₁ : W ≤ V₁ := inf_le_right.trans inf_le_left
        have hWV₂ : W ≤ V₂ := inf_le_right.trans inf_le_right
        have hpW : p.toScheme ∈ W := ⟨hpU, hp₁, hp₂⟩
        have hV : p.toScheme ∈ V₁ ⊓ V₂ := ⟨hp₁, hp₂⟩
        let e' := L.obj.presheaf.map (homOfLE inf_le_left : V₁ ⊓ V₂ ⟶ V₁).op e
        let f' := L.dual.obj.presheaf.map (homOfLE inf_le_right : V₁ ⊓ V₂ ⟶ V₂).op f
        have heW : W ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map (homOfLE hWV₁).op e) :=
          le_nonvanishingLocus_res L hWV₁ he
        have hfW : W ≤ L.dual.obj.nonvanishingLocus (L.dual.obj.presheaf.map (homOfLE hWV₂).op f) :=
          le_nonvanishingLocus_res L.dual hWV₂ hf
        obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus heW
          (L.obj.presheaf.map (homOfLE hWU).op s)
        obtain ⟨b, hb⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hfW
          (L.dual.obj.presheaf.map (homOfLE hWU).op t)
        dsimp only at ha hb
        let idx : LocalFrame L × LocalFrame L.dual := (⟨V₁, e, he⟩, ⟨V₂, f, hf⟩)
        have hm_dual : m.dual.norm (V₁ ⊓ V₂) f' p =
            p.evalNorm (V₁ ⊓ V₂) (dualPairScalar L (V₁ ⊓ V₂) e' f') / m.norm V₁ e p := by
          dsimp only [dual]
          exact ofLocalBasis_norm_apply _ _ _ _ _ _ _ _ _ idx hV
        have hm_ne : m.norm V₁ e p ≠ 0 :=
          (m.norm_pos_of_mem_nonvanishingLocus V₁ e p (he hp₁)).ne'
        have he'_res : L.obj.presheaf.map (homOfLE (inf_le_right : W ≤ V₁ ⊓ V₂)).op e' =
            L.obj.presheaf.map (homOfLE hWV₁).op e := by
          simp only [e', ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
            homOfLE_comp]
        have hf'_res : L.dual.obj.presheaf.map (homOfLE (inf_le_right : W ≤ V₁ ⊓ V₂)).op f' =
            L.dual.obj.presheaf.map (homOfLE hWV₂).op f := by
          simp only [f', ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
            homOfLE_comp]
        have hres_s : m.norm U s p = p.evalNorm W a * m.norm V₁ e p := by
          rw [← m.norm_res hWU s p hpW, ← ha, m.norm_smul, m.norm_res hWV₁ e p hpW]
        have hres_t : m.dual.norm U t p = p.evalNorm W b * m.dual.norm (V₁ ⊓ V₂) f' p := by
          rw [← m.dual.norm_res hWU t p hpW, ← hb, m.dual.norm_smul,
            ← m.dual.norm_res (inf_le_right : W ≤ V₁ ⊓ V₂) f' p hpW, hf'_res]
        have hpair : p.evalNorm U (dualPairScalar L U s t) =
            (p.evalNorm W a * p.evalNorm W b) * p.evalNorm (V₁ ⊓ V₂)
              (dualPairScalar L (V₁ ⊓ V₂) e' f') := by
          rw [← p.evalNorm_res hWU _ hpW, dualPairScalar_res, ← ha, ← hb,
            dualPairScalar_smul_left, dualPairScalar_smul_right,
            p.evalNorm_mul, p.evalNorm_mul, ← mul_assoc]
          congr 1
          rw [← p.evalNorm_res (inf_le_right : W ≤ V₁ ⊓ V₂) _ hpW, dualPairScalar_res,
            he'_res, hf'_res]
        rw [tensorProduct_norm_tmulSection, hres_s, hres_t, hm_dual, hpair]
        field_simp [hm_ne]
      · have hnot : p.toScheme ∉ X.basicOpen (dualPairScalar L U s t) := by
          rw [basicOpen_dualPairScalar]; exact fun h ↦ ht h.2
        rw [tensorProduct_norm_tmulSection, m.dual.norm_eq_zero_of_notMem_nonvanishingLocus ht,
          mul_zero, Scheme.Analytification.evalNorm_eq_zero_of_notMem_basicOpen _ hnot]
    · have hnot : p.toScheme ∉ X.basicOpen (dualPairScalar L U s t) := by
        rw [basicOpen_dualPairScalar]; exact fun h ↦ hs h.1
      rw [tensorProduct_norm_tmulSection, m.norm_eq_zero_of_notMem_nonvanishingLocus hs, zero_mul,
        Scheme.Analytification.evalNorm_eq_zero_of_notMem_basicOpen _ hnot]
  · rw [(m.tensorProduct m.dual).norm_of_notMem U _ p hpU,
      Scheme.Analytification.evalNorm_of_notMem _ hpU]

/-- The tensor-product metric `m.tensorProduct m.dual` on `L ⊗ L^∨` is independent of `m`. -/
theorem tensorProduct_dual_eq (m₁ m₂ : ArchContinuousMetric K L) :
    m₁.tensorProduct m₁.dual = m₂.tensorProduct m₂.dual := by
  refine eq_of_exists_norm_eq fun p ↦ ?_
  obtain ⟨V₁, e, hp₁, he⟩ := exists_local_nonvanishing_section L p.toScheme
  obtain ⟨V₂, f, hp₂, hf⟩ := exists_local_nonvanishing_section L.dual p.toScheme
  let V := V₁ ⊓ V₂
  let e' := L.obj.presheaf.map (homOfLE inf_le_left : V ⟶ V₁).op e
  let f' := L.dual.obj.presheaf.map (homOfLE inf_le_right : V ⟶ V₂).op f
  have he' : V ≤ L.obj.nonvanishingLocus e' := le_nonvanishingLocus_res L inf_le_left he
  have hf' : V ≤ L.dual.obj.nonvanishingLocus f' := le_nonvanishingLocus_res L.dual inf_le_right hf
  refine ⟨V, InvertibleSheaf.tmulSection L L.dual V e' f', ?_, ?_⟩
  · rw [InvertibleSheaf.nonvanishingLocus_tmulSection]; exact ⟨he' ⟨hp₁, hp₂⟩, hf' ⟨hp₁, hp₂⟩⟩
  · rw [tensorProduct_dual_norm_tmulSection, tensorProduct_dual_norm_tmulSection]

/-- Relative potentials negate under `ArchContinuousMetric.dual`. -/
theorem relPotential_dual (m₁ m₂ : ArchContinuousMetric K L) :
    m₁.dual.relPotential m₂.dual = -m₁.relPotential m₂ := by
  have h1 : (m₁.tensorProduct m₁.dual).relPotential (m₂.tensorProduct m₂.dual) = 0 := by
    rw [tensorProduct_dual_eq m₁ m₂, relPotential_self]
  rw [relPotential_tensorProduct] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- Tensor power `m.pow n` on `L.tensorPow n`. -/
@[expose] noncomputable def pow (m : ArchContinuousMetric K L) :
    ∀ n : ℕ, ArchContinuousMetric K (L.tensorPow n)
  | 0 => (trivialMetric K X).ofIso (eqToIso L.tensorPow_zero.symm)
  | n + 1 => ((m.pow n).tensorProduct m).ofIso (eqToIso (L.tensorPow_succ n).symm)

/-- `m.pow 0` equals `trivialMetric` under `L.tensorPow_zero`. -/
@[simp, grind =] theorem pow_zero (m : ArchContinuousMetric K L) :
    m.pow 0 = (trivialMetric K X).ofIso (eqToIso L.tensorPow_zero.symm) := rfl

/-- `m.pow (n + 1)` equals
`((m.pow n).tensorProduct m).ofIso (eqToIso (L.tensorPow_succ n).symm)`. -/
@[simp, grind =] theorem pow_succ (m : ArchContinuousMetric K L) (n : ℕ) :
    m.pow (n + 1) = ((m.pow n).tensorProduct m).ofIso (eqToIso (L.tensorPow_succ n).symm) := rfl

/-- On `invertibleTensorPowSection L n U s`, `(m.pow n).norm` equals `m.norm U s p ^ n`. -/
theorem pow_norm_invertibleTensorPowSection (m : ArchContinuousMetric K L) (n : ℕ) {U : X.Opens}
    (s : Γ(L.obj, U)) {p : X.Analytification K} (hp : p.toScheme ∈ U) :
    (m.pow n).norm U (invertibleTensorPowSection L n U s) p = m.norm U s p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, invertibleTensorPowSection_zero, _root_.pow_zero, ofIso_norm,
      eqToIso_inv_hom_app_obj_eq L.tensorPow_zero, trivialMetric_norm]
    have h1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app U
        ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))) = (1 : Γ(X, U)) := by
      have hcomp := congrArg (fun φ : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ φ.app U (1 : Γ(X, U)))
        (InvertibleSheaf.trivialObjIsoUnit X).inv_hom_id
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hcomp
      exact hcomp
    rw [h1, Scheme.Analytification.evalNorm_one hp]
  | succ n ih =>
    rw [pow_succ, invertibleTensorPowSection_succ, ofIso_norm,
      eqToIso_inv_hom_app_obj_eq (L.tensorPow_succ n), tensorProduct_norm_tmulSection, ih,
      _root_.pow_succ]

/-- Relative potentials scale linearly under `m.pow n`. -/
theorem relPotential_pow (m₁ m₂ : ArchContinuousMetric K L) (n : ℕ) :
    (m₁.pow n).relPotential (m₂.pow n) = n • m₁.relPotential m₂ := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, zero_smul, relPotential_ofIso, relPotential_self]
  | succ n ih =>
    rw [pow_succ, pow_succ, relPotential_ofIso, relPotential_tensorProduct, ih, succ_nsmul]

/-- Tensor power `m.pow n` is monotone in `m`. -/
theorem pow_mono {m₁ m₂ : ArchContinuousMetric K L} (h : m₁ ≤ m₂) (n : ℕ) :
    m₁.pow n ≤ m₂.pow n := fun p ↦ by
  have hrel := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_pow m₁ m₂ n)
  rw [hrel, ContinuousMap.nsmul_apply, nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg n) (h p)

/-- Integer tensor power `m.zpow k` on `invertibleZPow L k`. -/
@[expose] noncomputable def zpow (m : ArchContinuousMetric K L) (k : ℤ) :
    ArchContinuousMetric K (invertibleZPow L k) :=
  Int.casesOn k (fun n ↦ m.pow n) (fun n ↦ m.dual.pow (n + 1))

/-- Relative potentials scale linearly under `m.zpow k`. -/
theorem relPotential_zpow (m₁ m₂ : ArchContinuousMetric K L) (k : ℤ) :
    (m₁.zpow k).relPotential (m₂.zpow k) = k • m₁.relPotential m₂ := by
  cases k with
  | ofNat n =>
    change (m₁.pow n).relPotential (m₂.pow n) = (n : ℤ) • m₁.relPotential m₂
    rw [relPotential_pow, natCast_zsmul]
  | negSucc n =>
    change (m₁.dual.pow (n + 1)).relPotential (m₂.dual.pow (n + 1)) = _
    rw [relPotential_pow, relPotential_dual, smul_neg, Int.negSucc_eq, neg_smul,
      ← natCast_zsmul, Nat.cast_succ]

/-- Functorial pullback `m.pullback φ` of a continuous metric along a `K`-morphism `φ : Y ⟶ X`. -/
noncomputable def pullback {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] (m : ArchContinuousMetric K L) :
    ArchContinuousMetric K ((InvertibleSheaf.pullback φ).obj L) :=
  ofLocalBasis ((InvertibleSheaf.pullback φ).obj L) (ι := LocalFrame L) (fun i ↦ φ ⁻¹ᵁ i.1)
    (fun y ↦ by
      obtain ⟨V, e, hφy, he⟩ := exists_local_nonvanishing_section L (φ y)
      exact ⟨⟨V, e, he⟩, hφy⟩)
    (fun i ↦ invertiblePullbackSection φ L i.1 i.2.1)
    (fun i _ hy ↦ by rw [nonvanishingLocus_invertiblePullbackSection]; exact i.2.2 hy)
    (fun i p ↦ m.norm i.1 i.2.1 (φ.analytificationMap p))
    (fun i p hp ↦ m.norm_pos_of_mem_nonvanishingLocus _ _ (φ.analytificationMap p)
      (by rw [Scheme.Analytification.toScheme_analytificationMap]; exact i.2.2 hp))
    (fun i ↦ (m.continuousOn_norm i.1 i.2.1).comp
      (φ.analytificationContinuousMap (K := K)).continuous.continuousOn
      fun p hq ↦ by
        have h : (φ.analytificationMap p).toScheme ∈ i.1 := by
          rw [Scheme.Analytification.toScheme_analytificationMap]; exact hq
        exact h)
    (fun i j W hi hj u p hpW hu ↦ by
      let Vij := i.1 ⊓ j.1; have hW_Vij : W ≤ φ ⁻¹ᵁ Vij := le_inf hi hj
      obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res L (inf_le_left : Vij ≤ i.1) i.2.2)
        (L.obj.presheaf.map (homOfLE inf_le_right : Vij ⟶ j.1).op j.2.1)
      dsimp only at ha
      have hua : φ.appLE Vij W hW_Vij a = u := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          (le_nonvanishingLocus_res ((InvertibleSheaf.pullback φ).obj L) hi
            fun _ hy ↦ by rw [nonvanishingLocus_invertiblePullbackSection]; exact i.2.2 hy)
        dsimp only
        have hpba := congrArg (invertiblePullbackSectionLE φ L Vij W hW_Vij) ha
        rw [invertiblePullbackSectionLE_smul,
          invertiblePullbackSectionLE_map φ L i.1 W hi (homOfLE inf_le_left) hW_Vij i.2.1,
          invertiblePullbackSectionLE_map φ L j.1 W hj (homOfLE inf_le_right) hW_Vij j.2.1,
          invertiblePullbackSectionLE_eq_res, invertiblePullbackSectionLE_eq_res] at hpba
        exact hpba.trans hu.symm
      have hφp : (φ.analytificationMap p).toScheme ∈ Vij := by
        rw [Scheme.Analytification.toScheme_analytificationMap]; exact ⟨hi hpW, hj hpW⟩
      rw [← m.norm_res (inf_le_right : Vij ≤ j.1) _ _ hφp, ← ha, m.norm_smul,
        m.norm_res (inf_le_left : Vij ≤ i.1) _ _ hφp,
        Scheme.Analytification.evalNorm_analytificationMap,
        ← p.evalNorm_res hW_Vij (φ.app Vij a) hpW]
      change p.evalNorm W (φ.appLE Vij W hW_Vij a) * _ = _; rw [hua])

/-- Evaluation of `(m.pullback φ).norm` on `invertiblePullbackSection φ L V s` for every local
section `s : Γ(L.obj, V)` and `p` with `φ p.toScheme ∈ V`. -/
theorem pullback_norm_invertiblePullbackSection {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
    (φ : Y ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of K))] (m : ArchContinuousMetric K L) {V : X.Opens}
    (s : Γ(L.obj, V)) {p : Y.Analytification K} (hp : φ p.toScheme ∈ V) :
    (m.pullback φ).norm (φ ⁻¹ᵁ V) (invertiblePullbackSection φ L V s) p =
      m.norm V s (φ.analytificationMap p) := by
  let q := φ.analytificationMap p
  obtain ⟨W, e, hφpW, he⟩ := exists_local_nonvanishing_section L (φ p.toScheme)
  let U : X.Opens := V ⊓ W
  let eU : Γ(L.obj, U) := L.obj.presheaf.map (homOfLE inf_le_right : U ⟶ W).op e
  have heU : U ≤ L.obj.nonvanishingLocus eU := le_nonvanishingLocus_res L inf_le_right he
  have hUV_pre : φ ⁻¹ᵁ U ≤ φ ⁻¹ᵁ V := fun _ h ↦ h.1
  have hpU : p.toScheme ∈ φ ⁻¹ᵁ U := ⟨hp, hφpW⟩
  have hqU : q.toScheme ∈ U := by
    change (φ.analytificationMap p).toScheme ∈ U
    rw [Scheme.Analytification.toScheme_analytificationMap]
    exact ⟨hp, hφpW⟩
  obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus heU
    (L.obj.presheaf.map (homOfLE inf_le_left : U ⟶ V).op s)
  dsimp only at hr
  have hr_pb : ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map (homOfLE hUV_pre).op
      (invertiblePullbackSection φ L V s) =
      φ.app U r • invertiblePullbackSection φ L U eU := by
    calc ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map (homOfLE hUV_pre).op
          (invertiblePullbackSection φ L V s)
      _ = invertiblePullbackSectionLE φ L V (φ ⁻¹ᵁ U) hUV_pre s :=
          (invertiblePullbackSectionLE_eq_res φ L V (φ ⁻¹ᵁ U) hUV_pre s).symm
      _ = invertiblePullbackSectionLE φ L U (φ ⁻¹ᵁ U) le_rfl
            (L.obj.presheaf.map (homOfLE inf_le_left : U ⟶ V).op s) :=
          (invertiblePullbackSectionLE_map φ L V (φ ⁻¹ᵁ U) hUV_pre (homOfLE inf_le_left)
            le_rfl s).symm
      _ = φ.app U r • invertiblePullbackSection φ L U eU := by
          rw [← hr, invertiblePullbackSectionLE_smul, invertiblePullbackSectionLE_eq_res,
            Scheme.Hom.appLE_eq_app]
          simp
  have heU_norm : (m.pullback φ).norm (φ ⁻¹ᵁ U) (invertiblePullbackSection φ L U eU) p =
      m.norm U eU (φ.analytificationMap p) := by
    dsimp only [pullback]
    exact ofLocalBasis_norm_apply _ _ _ _ _ _ _ _ _ (⟨U, eU, heU⟩ : LocalFrame L) hpU
  rw [← (m.pullback φ).norm_res hUV_pre _ p hpU, hr_pb, (m.pullback φ).norm_smul, heU_norm,
    ← m.norm_res (inf_le_left : U ≤ V) s q hqU, ← hr, m.norm_smul,
    Scheme.Analytification.evalNorm_analytificationMap]

/-- Evaluation of `(m.pullback φ).norm` on a pulled-back global section
`invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge s`. -/
@[simp, grind =] theorem pullback_norm_invertiblePullbackSectionLE_top {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of K))]
    (m : ArchContinuousMetric K L) (s : Γ(L.obj, ⊤)) (p : Y.Analytification K) :
    (m.pullback φ).norm ⊤ (invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge s) p =
      m.norm ⊤ s (φ.analytificationMap p) := by
  let s' := invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge s
  let q := φ.analytificationMap p
  by_cases hq : q.toScheme ∈ L.obj.nonvanishingLocus s
  · obtain ⟨V, e, hqV, he⟩ := exists_local_nonvanishing_section L q.toScheme
    have hpV : p.toScheme ∈ φ ⁻¹ᵁ V := by
      change φ p.toScheme ∈ V
      rwa [← Scheme.Analytification.toScheme_analytificationMap φ p]
    obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he
      (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s)
    dsimp only at hr
    have hr_pb : ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map
        (homOfLE (le_top : φ ⁻¹ᵁ V ≤ ⊤)).op s' =
        φ.app V r • invertiblePullbackSection φ L V e := by
      calc ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map
            (homOfLE (le_top : φ ⁻¹ᵁ V ≤ ⊤)).op s'
        _ = invertiblePullbackSectionLE φ L ⊤ (φ ⁻¹ᵁ V) (le_top.trans φ.preimage_top.ge) s := by
            dsimp only [s']
            rw [invertiblePullbackSectionLE_eq_res, invertiblePullbackSectionLE_eq_res,
              ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
            congr 2
        _ = invertiblePullbackSectionLE φ L V (φ ⁻¹ᵁ V) le_rfl
              (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) :=
            (invertiblePullbackSectionLE_map φ L ⊤ (φ ⁻¹ᵁ V) (le_top.trans φ.preimage_top.ge)
              (homOfLE le_top) le_rfl s).symm
        _ = φ.app V r • invertiblePullbackSection φ L V e := by
            rw [← hr, invertiblePullbackSectionLE_smul, invertiblePullbackSectionLE_eq_res,
              Scheme.Hom.appLE_eq_app]
            simp
    rw [← (m.pullback φ).norm_res (le_top : φ ⁻¹ᵁ V ≤ ⊤) s' p hpV, hr_pb,
      (m.pullback φ).norm_smul, pullback_norm_invertiblePullbackSection φ m e hpV,
      ← m.norm_res (le_top : V ≤ ⊤) s q hqV, ← hr, m.norm_smul,
      Scheme.Analytification.evalNorm_analytificationMap]
  · have hp_not : p.toScheme ∉ ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus s' := by
      dsimp only [s']
      rw [nonvanishingLocus_invertiblePullbackSectionLE]
      rintro ⟨_, h⟩
      exact hq (by rw [Scheme.Analytification.toScheme_analytificationMap φ p]; exact h)
    rw [(m.pullback φ).norm_eq_zero_of_notMem_nonvanishingLocus hp_not,
      m.norm_eq_zero_of_notMem_nonvanishingLocus hq]

/-- Relative potentials pull back functorially along `φ.analytificationMap`. -/
theorem relPotential_pullback {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] (m₁ m₂ : ArchContinuousMetric K L) :
    (m₁.pullback φ).relPotential (m₂.pullback φ) =
      (m₁.relPotential m₂).comp (φ.analytificationContinuousMap (K := K)) := by
  ext p; obtain ⟨V, e, hφpV, he⟩ := exists_local_nonvanishing_section L (φ p.toScheme)
  have hpV : φ p.toScheme ∈ V := hφpV
  have hnv1 : p.toScheme ∈ ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus
      (invertiblePullbackSection φ L V e) := by
    rw [nonvanishingLocus_invertiblePullbackSection]; exact he hpV
  have hnv2 : (φ.analytificationMap p).toScheme ∈ L.obj.nonvanishingLocus e := by
    rw [Scheme.Analytification.toScheme_analytificationMap]; exact he hpV
  change (m₁.pullback φ).relPotential (m₂.pullback φ) p = _
  rw [relPotential_apply_of_mem_nonvanishingLocus _ _ hnv1, ContinuousMap.comp_apply]
  change _ = (m₁.relPotential m₂) (φ.analytificationMap p)
  rw [relPotential_apply_of_mem_nonvanishingLocus _ _ hnv2,
    pullback_norm_invertiblePullbackSection φ m₁ e hpV,
    pullback_norm_invertiblePullbackSection φ m₂ e hpV]

/-- Pullback respects the metric order. -/
theorem pullback_mono {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] {m₁ m₂ : ArchContinuousMetric K L} (h : m₁ ≤ m₂) :
    m₁.pullback φ ≤ m₂.pullback φ := fun p ↦ by
  have hrel := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_pullback φ m₁ m₂)
  rw [hrel]; exact h (φ.analytificationMap p)

end Operations

/-! #### Canonical Pullback-Tensor Compatibility Isomorphisms -/

section PullbackCompatibility

variable {X Y : Scheme.{u}} (φ : Y ⟶ X)

/-- Canonical isomorphism `(InvertibleSheaf.pullback φ).obj (trivial X) ≅ trivial Y`. -/
noncomputable def pullbackTrivialIso :
    (InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial X) ≅ InvertibleSheaf.trivial Y :=
  ObjectProperty.isoMk
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y)
    (eqToIso (InvertibleSheaf.pullback_obj_obj φ _) ≪≫
      (Scheme.Modules.pullback φ).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
      Scheme.Modules.pullbackObjUnitIso φ ≪≫
      (InvertibleSheaf.trivialObjIsoUnit Y).symm)

/-- Explicit underlying morphism formula for `(pullbackTrivialIso φ).hom.hom`. -/
theorem pullbackTrivialIso_hom_hom :
    (pullbackTrivialIso φ).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj φ _) ≫
        (Scheme.Modules.pullback φ).map (InvertibleSheaf.trivialObjIsoUnit X).hom ≫
        (Scheme.Modules.pullbackObjUnitIso φ).hom ≫
        (InvertibleSheaf.trivialObjIsoUnit Y).inv := by rfl

/-- Canonical monoidal isomorphism `(pullback φ).obj (L₁.tensorProduct L₂) ≅
((pullback φ).obj L₁).tensorProduct ((pullback φ).obj L₂)`. -/
noncomputable def pullbackTensorProductIso (L₁ L₂ : InvertibleSheaf X) :
    (InvertibleSheaf.pullback φ).obj (L₁.tensorProduct L₂) ≅
      ((InvertibleSheaf.pullback φ).obj L₁).tensorProduct ((InvertibleSheaf.pullback φ).obj L₂) :=
  ObjectProperty.isoMk
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y)
    (eqToIso (InvertibleSheaf.pullback_obj_obj φ _) ≪≫
      (Scheme.Modules.pullback φ).mapIso (InvertibleSheaf.tensorProductObjIso L₁ L₂) ≪≫
      (Scheme.Modules.pullbackTensorLeftIso φ L₁.obj).app L₂.obj ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ L₁).symm ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj φ L₂).symm) ≪≫
      (InvertibleSheaf.tensorProductObjIso ((InvertibleSheaf.pullback φ).obj L₁)
        ((InvertibleSheaf.pullback φ).obj L₂)).symm)

/-- Explicit underlying morphism formula for `(pullbackTensorProductIso φ L₁ L₂).hom.hom`. -/
theorem pullbackTensorProductIso_hom_hom (L₁ L₂ : InvertibleSheaf X) :
    (pullbackTensorProductIso φ L₁ L₂).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj φ _) ≫
        (Scheme.Modules.pullback φ).map (InvertibleSheaf.tensorProductObjIso L₁ L₂).hom ≫
        (Scheme.Modules.pullbackTensorLeftIso φ L₁.obj).hom.app L₂.obj ≫
        (eqToHom (InvertibleSheaf.pullback_obj_obj φ L₁).symm ⊗ₘ
          eqToHom (InvertibleSheaf.pullback_obj_obj φ L₂).symm) ≫
        (InvertibleSheaf.tensorProductObjIso ((InvertibleSheaf.pullback φ).obj L₁)
          ((InvertibleSheaf.pullback φ).obj L₂)).inv := by rfl

/-- Pulling back `tmulSection` agrees with `tmulSection` of pullbacks under
`pullbackTensorProductIso`. -/
theorem pullbackTensorProductIso_hom_app_invertiblePullbackSectionLE (L₁ L₂ : InvertibleSheaf X)
    (s₁ : Γ(L₁.obj, ⊤)) (s₂ : Γ(L₂.obj, ⊤)) :
    (pullbackTensorProductIso φ L₁ L₂).hom.hom.app ⊤
        (invertiblePullbackSectionLE φ (L₁.tensorProduct L₂) ⊤ ⊤ φ.preimage_top.ge
          (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂)) =
      InvertibleSheaf.tmulSection ((InvertibleSheaf.pullback φ).obj L₁)
        ((InvertibleSheaf.pullback φ).obj L₂) ⊤
        (invertiblePullbackSectionLE φ L₁ ⊤ ⊤ φ.preimage_top.ge s₁)
        (invertiblePullbackSectionLE φ L₂ ⊤ ⊤ φ.preimage_top.ge s₂) := by
  let e₀ := pullbackTensorProductIso φ L₁ L₂
  change e₀.hom.hom.app ⊤ _ = _
  rw [invertiblePullbackSectionLE_eq_res, invertiblePullbackSectionLE_eq_res,
    invertiblePullbackSectionLE_eq_res]
  have hnat_res := (e₀.hom.hom.mapPresheaf.naturality_apply (homOfLE φ.preimage_top.ge).op
    (invertiblePullbackSection φ (L₁.tensorProduct L₂) ⊤
      (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂))).symm
  simp only [Scheme.Modules.mapPresheaf_app] at hnat_res
  rw [← hnat_res, ← InvertibleSheaf.map_tmulSection]
  congr 1
  have hhom : e₀.hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj φ _) ≫
        (Scheme.Modules.pullback φ).map (InvertibleSheaf.tensorProductObjIso L₁ L₂).hom ≫
        (Scheme.Modules.pullbackTensorLeftIso φ L₁.obj).hom.app L₂.obj ≫
        (eqToHom (InvertibleSheaf.pullback_obj_obj φ L₁).symm ⊗ₘ
          eqToHom (InvertibleSheaf.pullback_obj_obj φ L₂).symm) ≫
        (InvertibleSheaf.tensorProductObjIso ((InvertibleSheaf.pullback φ).obj L₁)
          ((InvertibleSheaf.pullback φ).obj L₂)).inv := rfl
  rw [hhom, Scheme.Modules.pullbackTensorLeftIso_hom_app]
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, invertiblePullbackSection_def]
  have hcancel : (eqToHom (InvertibleSheaf.pullback_obj_obj φ (L₁.tensorProduct L₂))).app (φ ⁻¹ᵁ ⊤)
      ((eqToIso (InvertibleSheaf.pullback_obj_obj φ (L₁.tensorProduct L₂))).inv.app (φ ⁻¹ᵁ ⊤)
        (φ.pullbackSections (L₁.tensorProduct L₂).obj ⊤
          (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂))) =
      φ.pullbackSections (L₁.tensorProduct L₂).obj ⊤
        (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂) := by
    let iso₀ := eqToIso (InvertibleSheaf.pullback_obj_obj φ (L₁.tensorProduct L₂))
    change (iso₀.inv.app (φ ⁻¹ᵁ ⊤) ≫ iso₀.hom.app (φ ⁻¹ᵁ ⊤)) _ = _
    rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  change ((InvertibleSheaf.tensorProductObjIso _ _).inv.app (φ ⁻¹ᵁ ⊤))
    ((eqToHom (InvertibleSheaf.pullback_obj_obj φ L₁).symm ⊗ₘ
        eqToHom (InvertibleSheaf.pullback_obj_obj φ L₂).symm).app (φ ⁻¹ᵁ ⊤)
      ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) L₁.obj L₂.obj).app (φ ⁻¹ᵁ ⊤)
        (((Scheme.Modules.pullback φ).map (InvertibleSheaf.tensorProductObjIso L₁ L₂).hom).app
          (φ ⁻¹ᵁ ⊤)
          ((eqToHom (InvertibleSheaf.pullback_obj_obj φ (L₁.tensorProduct L₂))).app (φ ⁻¹ᵁ ⊤)
            ((eqToIso (InvertibleSheaf.pullback_obj_obj φ (L₁.tensorProduct L₂))).inv.app
              (φ ⁻¹ᵁ ⊤)
              (φ.pullbackSections (L₁.tensorProduct L₂).obj ⊤
                (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂))))))) = _
  rw [hcancel, Scheme.Hom.pullbackSections_naturality,
    InvertibleSheaf.tensorProductObjIso_hom_app_tmulSection,
    Scheme.Hom.δ_app_pullbackSections_μ]
  have hμ := (congrArg (fun f ↦ f.hom
      (φ.pullbackSections L₁.obj ⊤ s₁ ⊗ₜ φ.pullbackSections L₂.obj ⊤ s₂))
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor (φ ⁻¹ᵁ ⊤))
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ L₁)).inv
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ L₂)).inv)).symm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hμ
  rw [InvertibleSheaf.tmulSection_def]
  refine congrArg ((InvertibleSheaf.tensorProductObjIso _ _).inv.app (φ ⁻¹ᵁ ⊤)) ?_
  refine (hμ.trans (congrArg (Functor.LaxMonoidal.μ
    (Scheme.Modules.sectionsFunctor (φ ⁻¹ᵁ ⊤)) _ _) ?_))
  exact ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _

end PullbackCompatibility

end ArchContinuousMetric

end AlgebraicGeometry
