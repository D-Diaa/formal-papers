/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicHodge.BanachColmez
public import Mathlib.CategoryTheory.Abelian.Subcategory

import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Quasi-Banach–Colmez (`qBC`) Envelopes in Ambient Abelian Categories

Reusable categorical theory of quasi-Banach–Colmez (`qBC`) envelopes relative to a Banach–Colmez
abelian subcategory `BC` and a torsion subcategory `Tors` inside an ambient abelian category `𝒱`.

## Main declarations

* **Predicates & invariants**: `PadicHodge.IsQBC`, `PadicHodge.isQBC_of_bc`,
  `PadicHodge.isQBC_of_tors`, `PadicHodge.isQBC_congr`, `PadicHodge.isQBC_biprod`,
  `PadicHodge.qbcHt`, `PadicHodge.qbcHasNonposCurvature`, `PadicHodge.qbcHasNonnegCurvature`,
  `PadicHodge.qbcIsZeroCurvature`, `PadicHodge.HasQuasiBanachColmez`.
* **Well-definedness & curvature API**: `PadicHodge.qbcHt_eq_of_shortExact`,
  `PadicHodge.qbcHt_of_bc`, `PadicHodge.qbcHt_of_tors`, `PadicHodge.qbcHt_congr`,
  `PadicHodge.qbcHasNonposCurvature_iff_of_shortExact`, `PadicHodge.qbcHasNonposCurvature_congr`,
  `PadicHodge.qbcHasNonnegCurvature_iff_of_shortExact`, `PadicHodge.qbcHasNonnegCurvature_congr`,
  `PadicHodge.qbcIsZeroCurvature_iff_of_shortExact`, `PadicHodge.qbcIsZeroCurvature_congr`,
  `PadicHodge.qbcIsZeroCurvature_iff_nonpos_and_nonneg`,
  `PadicHodge.qbcHt_eq_zero_of_zeroCurvature`, `PadicHodge.qbcHt_nonneg_of_nonposCurvature`,
  `PadicHodge.qbcIsZeroCurvature_of_nonpos_of_ht_zero`, `PadicHodge.qbcIsZeroCurvature_of_tors`,
  `PadicHodge.qbcIsZeroCurvature_of_bc`.
* **Presentations & abelian closure**: `PadicHodge.isQBC_of_presentation`,
  `PadicHodge.qbcHt_of_presentation`, `PadicHodge.exists_compatible_tors_sub`,
  `PadicHodge.isQBC_kernel`, `PadicHodge.isQBC_cokernel`, `PadicHodge.isQBC_image`,
  `PadicHodge.exists_tors_sub_shortExact`, `PadicHodge.qbcHt_shortExact`,
  `PadicHodge.qbcHt_kernel_add_image`, `PadicHodge.qbcHt_biprod`,
  `PadicHodge.qbcHasNonposCurvature_of_mono`, `PadicHodge.qbcHasNonnegCurvature_of_epi`,
  `PadicHodge.qbcHasNonposCurvature_of_shortExact`,
  `PadicHodge.qbcHasNonnegCurvature_of_shortExact`,
  `PadicHodge.qbcIsZeroCurvature_of_shortExact`, `PadicHodge.qbcHasNonposCurvature_biprod`,
  `PadicHodge.qbcIsZeroCurvature_biprod`.
* **Categorified height on `qBC`**: `PadicHodge.shortExact_h_of_qbc_nonposCurvature`,
  `PadicHodge.qbc_finrank_h_of_nonposCurvature`, `PadicHodge.qbc_isZero_h_of_zeroCurvature`,
  `PadicHodge.exact_h_of_qbc_exact_nonpos`, `PadicHodge.qbc_ht_eq_of_fiveLemma_h`.
* **Witness**: `PadicHodge.gradedQBC_witness`.
-/

@[expose] public section

namespace PadicHodge

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w v u

/-! ### 1. Quasi-Banach–Colmez objects, invariants, and axiomatic interface -/

section QuasiBC

variable {𝒱 : Type u} [Category.{v} 𝒱] [Abelian 𝒱]

private lemma isZero_of_id_eq_zero {W : 𝒱} (h : (𝟙 W : W ⟶ W) = 0) : IsZero W :=
  (IsZero.iff_id_eq_zero W).mpr h

private lemma shortExact_cokernel' {A B : 𝒱} (i : A ⟶ B) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

private lemma shortExact_kernel' {A B : 𝒱} (p : A ⟶ B) [Epi p] :
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance

private lemma shortExact_kernel_factorThruImage' {W₁ W₂ : 𝒱} (f : W₁ ⟶ W₂) :
    (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f) (by
      rw [← cancel_mono (Limits.image.ι f), Category.assoc, Limits.image.fac,
        kernel.condition, zero_comp])).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun k hk ↦ kernel.lift f k (by rw [← Limits.image.fac f, ← Category.assoc, hk, zero_comp]))
    (fun k hk ↦ kernel.lift_ι f k _) (fun k hk b hb ↦ by
      rw [← cancel_mono (kernel.ι f), hb, kernel.lift_ι]))) inferInstance inferInstance

private lemma shortExact_image_cokernel' {W₁ W₂ : 𝒱} (f : W₁ ⟶ W₂) :
    (ShortComplex.mk (Limits.image.ι f) (cokernel.π f) (by
      rw [← cancel_epi (Limits.factorThruImage f), Limits.image.fac_assoc,
        cokernel.condition, comp_zero])).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ
    _ _ (fun k hk ↦ cokernel.desc f k (by rw [← Limits.image.fac f, Category.assoc, hk, comp_zero]))
    (fun k hk ↦ cokernel.π_desc f k _) (fun k hk b hb ↦ by
      rw [← cancel_epi (cokernel.π f), hb, cokernel.π_desc]))) inferInstance inferInstance

private lemma shortExact_cokernels_of_comp' {A B C : 𝒱} (f : A ⟶ B) (g : B ⟶ C) [Mono g] :
    ∃ (ι : cokernel f ⟶ cokernel (f ≫ g)) (π : cokernel (f ≫ g) ⟶ cokernel g)
      (h : ι ≫ π = 0), (ShortComplex.mk ι π h).ShortExact ∧
      cokernel.π f ≫ ι = g ≫ cokernel.π (f ≫ g) ∧ cokernel.π (f ≫ g) ≫ π = cokernel.π g := by
  let S := CategoryTheory.kernelCokernelCompSequence f g
  have hex : S.Exact := CategoryTheory.kernelCokernelCompSequence_exact f g
  have hker_g : IsZero (kernel g) := isZero_of_id_eq_zero
    ((cancel_mono (kernel.ι g)).mp (by rw [Category.id_comp, zero_comp, ← cancel_mono g]; simp))
  have hMono : Mono (hex.sc 3).f :=
    ((hex.sc 2).exact_iff_mono (hker_g.eq_of_src _ _)).mp (hex.exact 2)
  have hEpi : Epi (hex.sc 3).g := inferInstanceAs (Epi (cokernel.map (f ≫ g) g f (𝟙 _) (by simp)))
  exact ⟨(hex.sc 3).f, (hex.sc 3).g, (hex.sc 3).zero,
    ShortComplex.ShortExact.mk' (hex.exact 3) hMono hEpi, by simp [S], by simp [S]⟩

private lemma biprod_map_comp_zero {S₁ S₂ : ShortComplex 𝒱} :
    biprod.map S₁.f S₂.f ≫ biprod.map S₁.g S₂.g = 0 := by
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [S₁.zero, S₂.zero]

private lemma shortExact_biprod_map {S₁ S₂ : ShortComplex 𝒱}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) :
    (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
      biprod_map_comp_zero).ShortExact := by
  have := hS₁.mono_f; have := hS₂.mono_f; have := hS₁.epi_g; have := hS₂.epi_g
  have hM : Mono (biprod.map S₁.f S₂.f) := ⟨fun a b h ↦ biprod.hom_ext _ _
    ((cancel_mono S₁.f).mp (by simpa using congr_arg (· ≫ biprod.fst) h))
    ((cancel_mono S₂.f).mp (by simpa using congr_arg (· ≫ biprod.snd) h))⟩
  have hE : Epi (biprod.map S₁.g S₂.g) := ⟨fun a b h ↦ biprod.hom_ext' _ _
    ((cancel_epi S₁.g).mp (by simpa using congr_arg (biprod.inl ≫ ·) h))
    ((cancel_epi S₂.g).mp (by simpa using congr_arg (biprod.inr ≫ ·) h))⟩
  have hEx : (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
      biprod_map_comp_zero).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ biprod.lift
        (hS₁.exact.lift (k ≫ biprod.fst) (by simpa using congr_arg (· ≫ biprod.fst) hk))
        (hS₂.exact.lift (k ≫ biprod.snd) (by simpa using congr_arg (· ≫ biprod.snd) hk)))
      (fun k hk ↦ biprod.hom_ext _ _ (by simp [hS₁.exact.lift_f]) (by simp [hS₂.exact.lift_f]))
      (fun k hk b hb ↦ biprod.hom_ext _ _
        ((cancel_mono S₁.f).mp (by simpa [hS₁.exact.lift_f] using congr_arg (· ≫ biprod.fst) hb))
        ((cancel_mono S₂.f).mp (by simpa [hS₂.exact.lift_f] using congr_arg (· ≫ biprod.snd) hb))))
  exact ShortComplex.ShortExact.mk' hEx hM hE

private lemma shortExact_zero_left {Z M : 𝒱} (hZ : IsZero Z) :
    (ShortComplex.mk (0 : Z ⟶ M) (𝟙 M) (by simp)).ShortExact :=
  have : Mono (0 : Z ⟶ M) := ⟨fun _ _ _ ↦ hZ.eq_of_tgt _ _⟩
  ShortComplex.ShortExact.mk'
    (((ShortComplex.mk (0 : Z ⟶ M) (𝟙 M) (by simp)).exact_iff_mono (hZ.eq_of_src _ 0)).mpr
      inferInstance) inferInstance inferInstance

private lemma shortExact_zero_right {T Z : 𝒱} (hZ : IsZero Z) :
    (ShortComplex.mk (𝟙 T) (0 : T ⟶ Z) (by simp)).ShortExact :=
  have : Epi (0 : T ⟶ Z) := ⟨fun _ _ _ ↦ hZ.eq_of_src _ _⟩
  ShortComplex.ShortExact.mk'
    (((ShortComplex.mk (𝟙 T) (0 : T ⟶ Z) (by simp)).exact_iff_epi (hZ.eq_of_tgt _ 0)).mpr
      inferInstance) inferInstance inferInstance

private lemma shortExact_transport_X₂ {S : ShortComplex 𝒱} (hS : S.ShortExact)
    {W : 𝒱} (e : S.X₂ ≅ W) :
    (ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp [S.zero])).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
    (S₁ := S) (S₂ := ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp [S.zero]))
    (Iso.refl S.X₁) e (Iso.refl S.X₃) (by simp) (by simp))).mp hS

/-- An object `W : 𝒱` is quasi-Banach–Colmez (`qBC`) relative to `(BC, Tors)` if it fits in a
short exact sequence `0 → W₀ → W → M → 0` with `Tors W₀` and `BC M`. -/
def IsQBC (BC Tors : ObjectProperty 𝒱) (W : 𝒱) : Prop :=
  ∃ (S : ShortComplex 𝒱), S.ShortExact ∧ S.X₂ = W ∧ Tors S.X₁ ∧ BC S.X₃

/-- Definitional expansion of `PadicHodge.IsQBC`. -/
theorem isQBC_def (BC Tors : ObjectProperty 𝒱) (W : 𝒱) :
    IsQBC BC Tors W = ∃ (S : ShortComplex 𝒱), S.ShortExact ∧ S.X₂ = W ∧ Tors S.X₁ ∧ BC S.X₃ :=
  (rfl)

/-- Every `BC` object is `qBC`. -/
theorem isQBC_of_bc (BC Tors : ObjectProperty 𝒱) [Tors.ContainsZero] {M : 𝒱} (hM : BC M) :
    IsQBC BC Tors M := by
  obtain ⟨Z, hZ, hTZ⟩ := Tors.exists_prop_of_containsZero
  exact ⟨_, shortExact_zero_left hZ, rfl, hTZ, hM⟩

/-- Every `Tors` object is `qBC`. -/
theorem isQBC_of_tors (BC Tors : ObjectProperty 𝒱) [BC.ContainsZero] {T : 𝒱} (hT : Tors T) :
    IsQBC BC Tors T := by
  obtain ⟨Z, hZ, hBZ⟩ := BC.exists_prop_of_containsZero
  exact ⟨_, shortExact_zero_right hZ, rfl, hT, hBZ⟩

/-- `IsQBC` is invariant under isomorphism. -/
theorem isQBC_congr (BC Tors : ObjectProperty 𝒱) {W₁ W₂ : 𝒱} (e : W₁ ≅ W₂) :
    IsQBC BC Tors W₁ ↔ IsQBC BC Tors W₂ := by
  have step : ∀ {A B : 𝒱}, (A ≅ B) → IsQBC BC Tors A → IsQBC BC Tors B := by
    rintro A B e ⟨S, hS, rfl, hT, hB⟩
    exact ⟨_, shortExact_transport_X₂ hS e, rfl, hT, hB⟩
  exact ⟨step e, step e.symm⟩

/-- Binary biproducts of `qBC` objects are `qBC` when `BC` and `Tors` are closed under
extensions. -/
theorem isQBC_biprod (BC Tors : ObjectProperty 𝒱)
    [BC.IsClosedUnderExtensions] [Tors.IsClosedUnderExtensions]
    {W₁ W₂ : 𝒱} (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) :
    IsQBC BC Tors (W₁ ⊞ W₂) := by
  obtain ⟨S₁, hS₁, rfl, hT₁, hB₁⟩ := h₁
  obtain ⟨S₂, hS₂, rfl, hT₂, hB₂⟩ := h₂
  exact ⟨_, shortExact_biprod_map hS₁ hS₂, rfl, Tors.prop_biprod hT₁ hT₂, BC.prop_biprod hB₁ hB₂⟩

/-- Height of a `qBC` object `W`, defined as `ht (W / W₀)` for a presentation
`0 → W₀ → W → M → 0` with `Tors W₀` and `BC M`. -/
noncomputable def qbcHt {BC Tors : ObjectProperty 𝒱} (ht : BC.FullSubcategory → ℤ)
    {W : 𝒱} (hW : IsQBC BC Tors W) : ℤ :=
  ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩

/-- Definitional expansion of `PadicHodge.qbcHt`. -/
theorem qbcHt_def {BC Tors : ObjectProperty 𝒱} (ht : BC.FullSubcategory → ℤ)
    {W : 𝒱} (hW : IsQBC BC Tors W) :
    qbcHt ht hW = ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩ := (rfl)

section BasicCurvatureDefs

variable {BC Tors : ObjectProperty 𝒱}
  [BC.ContainsZero] [BC.IsClosedUnderSubobjects] [BC.IsClosedUnderQuotients]
  [BC.IsClosedUnderFiniteProducts]
  (dim : BC.FullSubcategory → ℕ) (ht : BC.FullSubcategory → ℤ)
  [IsBanachColmezDimHt dim ht] [HasCurvatureStructure dim ht]

/-- A `qBC` object `W` has curvature `≤ 0` if `W / W₀` has curvature `≤ 0` for a presentation
`0 → W₀ → W → M → 0` with `Tors W₀` and `BC M`. -/
def qbcHasNonposCurvature {W : 𝒱} (hW : IsQBC BC Tors W) : Prop :=
  HasNonposCurvature dim ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩

/-- Definitional expansion of `PadicHodge.qbcHasNonposCurvature`. -/
theorem qbcHasNonposCurvature_def {W : 𝒱} (hW : IsQBC BC Tors W) :
    qbcHasNonposCurvature dim ht hW =
      HasNonposCurvature dim ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩ :=
  (rfl)

/-- A `qBC` object `W` has curvature `≥ 0` if `W / W₀` has curvature `≥ 0` for a presentation
`0 → W₀ → W → M → 0` with `Tors W₀` and `BC M`. -/
def qbcHasNonnegCurvature {W : 𝒱} (hW : IsQBC BC Tors W) : Prop :=
  HasNonnegCurvature dim ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩

/-- Definitional expansion of `PadicHodge.qbcHasNonnegCurvature`. -/
theorem qbcHasNonnegCurvature_def {W : 𝒱} (hW : IsQBC BC Tors W) :
    qbcHasNonnegCurvature dim ht hW =
      HasNonnegCurvature dim ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩ :=
  (rfl)

/-- A `qBC` object `W` has curvature `0` if `W / W₀` has curvature `0` for a presentation
`0 → W₀ → W → M → 0` with `Tors W₀` and `BC M`. -/
def qbcIsZeroCurvature {W : 𝒱} (hW : IsQBC BC Tors W) : Prop :=
  IsZeroCurvature dim ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩

/-- Definitional expansion of `PadicHodge.qbcIsZeroCurvature`. -/
theorem qbcIsZeroCurvature_def {W : 𝒱} (hW : IsQBC BC Tors W) :
    qbcIsZeroCurvature dim ht hW =
      IsZeroCurvature dim ht ⟨(Classical.choose hW).X₃, (Classical.choose_spec hW).2.2.2⟩ := (rfl)

/-- A `qBC` object has curvature `0` if and only if it has curvature `≤ 0` and `≥ 0`. -/
@[simp, grind =] theorem qbcIsZeroCurvature_iff_nonpos_and_nonneg {W : 𝒱} (hW : IsQBC BC Tors W) :
    qbcIsZeroCurvature dim ht hW ↔
      qbcHasNonposCurvature dim ht hW ∧ qbcHasNonnegCurvature dim ht hW :=
  isZeroCurvature_iff_nonpos_and_nonneg dim ht _

/-- Curvature `0` `qBC` objects have height `0`. -/
theorem qbcHt_eq_zero_of_zeroCurvature {W : 𝒱} (hW : IsQBC BC Tors W)
    (hz : qbcIsZeroCurvature dim ht hW) : qbcHt ht hW = 0 :=
  ht_eq_zero_of_zeroCurvature dim ht hz

/-- Curvature `≤ 0` `qBC` objects have nonnegative height. -/
theorem qbcHt_nonneg_of_nonposCurvature {W : 𝒱} (hW : IsQBC BC Tors W)
    (hnp : qbcHasNonposCurvature dim ht hW) : 0 ≤ qbcHt ht hW :=
  ht_nonneg_of_nonposCurvature dim ht hnp

/-- A curvature `≤ 0` `qBC` object of height `0` has curvature `0`. -/
theorem qbcIsZeroCurvature_of_nonpos_of_ht_zero {W : 𝒱} (hW : IsQBC BC Tors W)
    (hnp : qbcHasNonposCurvature dim ht hW) (hht : qbcHt ht hW = 0) :
    qbcIsZeroCurvature dim ht hW :=
  isZeroCurvature_of_nonpos_of_ht_zero dim ht hnp hht

end BasicCurvatureDefs

/-- Axiomatic interface for a quasi-Banach–Colmez (`qBC`) envelope inside an ambient abelian
category `𝒱`: curvature-zero intersection `BC ∩ Tors`, compatible torsion kernels for maps
`Tors → BC`, and split `BC ∩ Tors` quotients for monomorphisms `BC ↣ Tors`. -/
class HasQuasiBanachColmez (BC Tors : ObjectProperty 𝒱)
    [BC.ContainsZero] [BC.IsClosedUnderSubobjects] [BC.IsClosedUnderQuotients]
    [BC.IsClosedUnderFiniteProducts]
    (dim : BC.FullSubcategory → ℕ) (ht : BC.FullSubcategory → ℤ)
    [IsBanachColmezDimHt dim ht] [HasCurvatureStructure dim ht] : Prop where
  /-- Objects in `BC ∩ Tors` have curvature `0`. -/
  isZeroCurvature_of_bc_of_tors :
    ∀ ⦃M : 𝒱⦄ (hbc : BC M), Tors M → IsZeroCurvature dim ht ⟨M, hbc⟩
  /-- Any morphism `π : T ⟶ M` (`Tors T`, `BC M`) vanishes on a subobject `T₀ ↣ T` with
  `Tors T₀` and `BC (T / T₀)`. -/
  exists_tors_sub_of_hom_tors_bc : ∀ ⦃T M : 𝒱⦄ (π : T ⟶ M), Tors T → BC M →
    ∃ (T₀ : 𝒱) (i : T₀ ⟶ T) (Q : 𝒱) (p : T ⟶ Q) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ Tors T₀ ∧ BC Q ∧ i ≫ π = 0
  /-- Any monomorphism `V ↣ Y` (`BC V`, `Tors Y`) factors through a split quotient `M` of `Y`
  lying in `BC ∩ Tors`. -/
  exists_tors_splitting_of_mono_bc : ∀ ⦃V Y : 𝒱⦄ (i : V ⟶ Y) [Mono i], BC V → Tors Y →
    ∃ (T₀ M : 𝒱) (f : T₀ ⟶ Y) (g : Y ⟶ M) (w : f ≫ g = 0) (s : M ⟶ Y) (j : V ⟶ M),
      (ShortComplex.mk f g w).ShortExact ∧ Tors T₀ ∧ BC M ∧ Tors M ∧
      s ≫ g = 𝟙 M ∧ j ≫ s = i

private noncomputable def mkBCShortComplex (BC : ObjectProperty 𝒱)
    {S : ShortComplex 𝒱} (h₁ : BC S.X₁) (h₂ : BC S.X₂) (h₃ : BC S.X₃) :
    ShortComplex BC.FullSubcategory :=
  ShortComplex.mk (BC.homMk S.f : ⟨S.X₁, h₁⟩ ⟶ ⟨S.X₂, h₂⟩)
    (BC.homMk S.g : ⟨S.X₂, h₂⟩ ⟶ ⟨S.X₃, h₃⟩) (by ext; exact S.zero)

private lemma mkBCShortComplex_shortExact (BC : ObjectProperty 𝒱)
    [BC.ContainsZero] [BC.IsClosedUnderSubobjects] [BC.IsClosedUnderQuotients]
    [BC.IsClosedUnderFiniteProducts] {S : ShortComplex 𝒱} (hS : S.ShortExact)
    (h₁ : BC S.X₁) (h₂ : BC S.X₂) (h₃ : BC S.X₃) :
    (mkBCShortComplex BC h₁ h₂ h₃).ShortExact := by
  have := hS.mono_f; have := hS.epi_g
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ BC.homMk (hS.exact.lift (BC.ι.map k) (congr_arg (BC.ι.map) hk)))
      (fun _ _ ↦ by ext; exact hS.exact.lift_f _ _)
      (fun _ _ b hb ↦ by
        have hb' := congr_arg (BC.ι.map) hb
        dsimp [mkBCShortComplex] at hb'
        ext; exact (cancel_mono S.f).mp (hb'.trans (hS.exact.lift_f _ _).symm))))
    (Functor.mono_of_mono_map BC.ι hS.mono_f) (Functor.epi_of_epi_map BC.ι hS.epi_g)

private lemma qbc_h_isIso_of_tors {Tors : ObjectProperty 𝒱} {K : Type w} [Field K]
    (h : 𝒱ᵒᵖ ⥤ ModuleCat.{w'} K) [h.PreservesZeroMorphisms]
    (h_tors : ∀ ⦃T : 𝒱⦄, Tors T → IsZero (h.obj (op T)))
    (h_leftExact : ∀ ⦃S : ShortComplex 𝒱⦄, S.ShortExact → Mono (S.op.map h).f ∧ (S.op.map h).Exact)
    {A : ShortComplex 𝒱} (hA : A.ShortExact) (hTA : Tors A.X₁) :
    IsIso (h.map A.g.op) := by
  obtain ⟨hm, he⟩ := h_leftExact hA
  exact @isIso_of_mono_of_epi _ _ _ _ _ (h.map A.g.op) hm (he.epi_f ((h_tors hTA).eq_of_tgt _ _))

/-! ### 2. Well-definedness, presentations, abelian closure, and curvature API -/

section WithQBC

variable {BC Tors : ObjectProperty 𝒱}
  [BC.ContainsZero] [BC.IsClosedUnderSubobjects] [BC.IsClosedUnderQuotients]
  [BC.IsClosedUnderFiniteProducts] [BC.IsClosedUnderExtensions]
  (dim : BC.FullSubcategory → ℕ) (ht : BC.FullSubcategory → ℤ)
  [IsBanachColmezDimHt dim ht] [HasCurvatureStructure dim ht]
  [HasQuasiBanachColmez BC Tors dim ht]

section WithTorsQuot
variable [Tors.IsClosedUnderQuotients]

private lemma qbc_presentation_invar {W : 𝒱}
    {S₁ S₂ : ShortComplex 𝒱} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (hW₁ : S₁.X₂ = W) (hW₂ : S₂.X₂ = W)
    (hT₁ : Tors S₁.X₁) (hT₂ : Tors S₂.X₁) (hB₁ : BC S₁.X₃) (hB₂ : BC S₂.X₃) :
    ht ⟨S₁.X₃, hB₁⟩ = ht ⟨S₂.X₃, hB₂⟩ ∧
      (HasNonposCurvature dim ht ⟨S₁.X₃, hB₁⟩ ↔ HasNonposCurvature dim ht ⟨S₂.X₃, hB₂⟩) ∧
      (HasNonnegCurvature dim ht ⟨S₁.X₃, hB₁⟩ ↔ HasNonnegCurvature dim ht ⟨S₂.X₃, hB₂⟩) := by
  let hb₁ : S₁.X₁ ⟶ W := S₁.f ≫ eqToHom hW₁
  let hb₂ : S₂.X₁ ⟶ W := S₂.f ≫ eqToHom hW₂
  have := hS₁.mono_f; have := hS₂.mono_f
  have : Mono hb₁ := mono_comp _ _; have : Mono hb₂ := mono_comp _ _
  let j₁ : pullback hb₁ hb₂ ⟶ S₁.X₁ := pullback.fst hb₁ hb₂
  let j₂ : pullback hb₁ hb₂ ⟶ S₂.X₁ := pullback.snd hb₁ hb₂
  have step : ∀ {A B : ShortComplex 𝒱} (hA : A.ShortExact) (hB : B.ShortExact)
      {hAW : A.X₂ = W} {hBW : B.X₂ = W} (a : A.X₁ ⟶ W) (b : B.X₁ ⟶ W)
      [Mono a] [Mono b] (ha : a = A.f ≫ eqToHom hAW) (hb : b = B.f ≫ eqToHom hBW)
      (hTA : Tors A.X₁) (hBA : BC A.X₃) (hBB : BC B.X₃)
      {Z : 𝒱} (k : Z ⟶ A.X₁) [Mono k] (l : Z ⟶ B.X₁) (hkl : k ≫ a = l ≫ b)
      (hlift : ∀ {T : 𝒱} (t : T ⟶ A.X₁) (u : T ⟶ B.X₁), t ≫ a = u ≫ b →
        ∃ m : T ⟶ Z, m ≫ k = t),
      ∃ (hBC : BC (cokernel (k ≫ a))),
        ht ⟨A.X₃, hBA⟩ = ht ⟨cokernel (k ≫ a), hBC⟩ ∧
        (HasNonposCurvature dim ht ⟨A.X₃, hBA⟩ ↔
          HasNonposCurvature dim ht ⟨cokernel (k ≫ a), hBC⟩) ∧
        (HasNonnegCurvature dim ht ⟨A.X₃, hBA⟩ ↔
          HasNonnegCurvature dim ht ⟨cokernel (k ≫ a), hBC⟩) := by
    intro A B hA hB hAW hBW a b _ _ ha hb hTA hBA hBB Z k _ l hkl hlift
    have := hB.mono_f
    have hw : k ≫ (a ≫ eqToHom hBW.symm ≫ B.g) = 0 := by
      rw [← Category.assoc, hkl, Category.assoc, hb, Category.assoc, ← Category.assoc (eqToHom hBW),
        eqToHom_trans, eqToHom_refl, Category.id_comp, B.zero, comp_zero]
    have hlift' : ∀ {T : 𝒱} (t : T ⟶ A.X₁),
        t ≫ a ≫ eqToHom hBW.symm ≫ B.g = 0 → ∃ m : T ⟶ Z, m ≫ k = t := by
      intro T t ht0
      have ht0' : (t ≫ a ≫ eqToHom hBW.symm) ≫ B.g = 0 := by simpa [Category.assoc] using ht0
      refine hlift t (hB.exact.lift _ ht0') ?_
      have h := congr_arg (· ≫ eqToHom hBW) (hB.exact.lift_f _ ht0')
      rw [hb, ← Category.assoc, h]; simp [Category.assoc]
    have hex_k : (ShortComplex.mk k (a ≫ eqToHom hBW.symm ≫ B.g) hw).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
        (fun t ht ↦ Classical.choose (hlift' t ht))
        (fun t ht ↦ Classical.choose_spec (hlift' t ht))
        (fun t ht m hm ↦ (cancel_mono k).mp (hm.trans (Classical.choose_spec (hlift' t ht)).symm)))
    have hMonoDesc : Mono (cokernel.desc k _ hw) := hex_k.mono_cokernelDesc
    have hBC_k : BC (cokernel k) := BC.prop_of_mono (cokernel.desc k _ hw) hBB
    have hZC_k : IsZeroCurvature dim ht ⟨cokernel k, hBC_k⟩ :=
      HasQuasiBanachColmez.isZeroCurvature_of_bc_of_tors hBC_k (Tors.prop_of_epi (cokernel.π k) hTA)
    obtain ⟨ι, π, hcomp, hS_coker, _, _⟩ := shortExact_cokernels_of_comp' k a
    have eA : cokernel a ≅ A.X₃ := (cokernel.mapIso A.f a (Iso.refl _) (eqToIso hAW)
      (by simp [ha])).symm ≪≫
        (hA.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel A.f)).symm
    have hBC_a : BC (cokernel a) := BC.prop_of_iso eA.symm hBA
    have hBC_ka : BC (cokernel (k ≫ a)) := BC.prop_X₂_of_shortExact hS_coker hBC_k hBC_a
    have hS_BC := mkBCShortComplex_shortExact BC hS_coker hBC_k hBC_ka hBC_a
    have hht := ht_shortExact dim ht hS_BC; dsimp [mkBCShortComplex] at hht
    rw [ht_eq_zero_of_zeroCurvature dim ht hZC_k, zero_add] at hht
    let eA_BC := BC.fullyFaithfulι.preimageIso (X := ⟨cokernel a, hBC_a⟩) (Y := ⟨A.X₃, hBA⟩) eA
    exact ⟨hBC_ka, (ht_congr dim ht eA_BC).symm.trans hht.symm,
      (hasNonposCurvature_congr dim ht eA_BC).symm.trans
        (hasNonposCurvature_iff_of_shortExact_zeroCurvature dim ht hS_BC hZC_k).symm,
      (hasNonnegCurvature_congr dim ht eA_BC).symm.trans
        (hasNonnegCurvature_iff_of_shortExact_zeroCurvature dim ht hS_BC hZC_k).symm⟩
  obtain ⟨hBC₁, hht₁, hnp₁, hnn₁⟩ := step hS₁ hS₂ hb₁ hb₂ rfl rfl hT₁ hB₁ hB₂ j₁ j₂
    pullback.condition (fun t u htu ↦ ⟨pullback.lift t u htu, pullback.lift_fst _ _ _⟩)
  obtain ⟨hBC₂, hht₂, hnp₂, hnn₂⟩ := step hS₂ hS₁ hb₂ hb₁ rfl rfl hT₂ hB₂ hB₁ j₂ j₁
    pullback.condition.symm (fun t u htu ↦ ⟨pullback.lift u t htu.symm, pullback.lift_snd _ _ _⟩)
  have he : (⟨cokernel (j₁ ≫ hb₁), hBC₁⟩ : BC.FullSubcategory) ≅ ⟨cokernel (j₂ ≫ hb₂), hBC₂⟩ :=
    BC.fullyFaithfulι.preimageIso (eqToIso
      (show cokernel (j₁ ≫ hb₁) = cokernel (j₂ ≫ hb₂) by congr 1; exact pullback.condition))
  exact ⟨hht₁.trans ((ht_congr dim ht he).trans hht₂.symm),
    hnp₁.trans ((hasNonposCurvature_congr dim ht he).trans hnp₂.symm),
    hnn₁.trans ((hasNonnegCurvature_congr dim ht he).trans hnn₂.symm)⟩

include dim ht in
/-- `qbcHt` is independent of the choice of torsion subobject presentation. -/
theorem qbcHt_eq_of_shortExact {W : 𝒱} (hW : IsQBC BC Tors W)
    {S : ShortComplex 𝒱} (hS : S.ShortExact) (h2 : S.X₂ = W) (h1 : Tors S.X₁) (h3 : BC S.X₃) :
    qbcHt ht hW = ht ⟨S.X₃, h3⟩ := by
  obtain ⟨hS₀, h2₀, h1₀, h3₀⟩ := Classical.choose_spec hW
  exact (qbc_presentation_invar dim ht hS₀ hS h2₀ h2 h1₀ h1 h3₀ h3).1

include dim ht in
/-- For a `BC` object `M`, `qbcHt M = ht M`. -/
theorem qbcHt_of_bc [Tors.ContainsZero] {M : 𝒱} (hM : BC M) :
    qbcHt ht (isQBC_of_bc BC Tors hM) = ht ⟨M, hM⟩ := by
  obtain ⟨Z, hZ, hTZ⟩ := Tors.exists_prop_of_containsZero
  exact qbcHt_eq_of_shortExact dim ht _ (shortExact_zero_left hZ) rfl hTZ hM

include dim ht in
/-- Every `Tors` object has `qbcHt = 0`. -/
theorem qbcHt_of_tors {T : 𝒱} (hT : Tors T) :
    qbcHt ht (isQBC_of_tors BC Tors hT) = 0 := by
  obtain ⟨Z, hZ, hBZ⟩ := BC.exists_prop_of_containsZero
  rw [qbcHt_eq_of_shortExact dim ht _ (shortExact_zero_right hZ) rfl hT hBZ]
  exact ht_eq_zero_of_isZero dim ht
    ((IsZero.iff_id_eq_zero _).mpr (ObjectProperty.hom_ext _ (hZ.eq_of_src _ _)))

include dim ht in
/-- `qbcHt` is invariant under isomorphism. -/
theorem qbcHt_congr {W₁ W₂ : 𝒱} (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) (e : W₁ ≅ W₂) :
    qbcHt ht h₁ = qbcHt ht h₂ := by
  have h₁' := h₁; obtain ⟨S, hS, h2, hT, hB⟩ := h₁'
  have eq₁ : qbcHt ht h₁ = ht ⟨S.X₃, hB⟩ := qbcHt_eq_of_shortExact dim ht h₁ hS h2 hT hB
  subst h2
  rw [eq₁, qbcHt_eq_of_shortExact dim ht h₂ (shortExact_transport_X₂ hS e) rfl hT hB]

/-- `qbcHasNonposCurvature` is independent of the choice of presentation. -/
theorem qbcHasNonposCurvature_iff_of_shortExact {W : 𝒱} (hW : IsQBC BC Tors W)
    {S : ShortComplex 𝒱} (hS : S.ShortExact) (h2 : S.X₂ = W) (h1 : Tors S.X₁) (h3 : BC S.X₃) :
    qbcHasNonposCurvature dim ht hW ↔ HasNonposCurvature dim ht ⟨S.X₃, h3⟩ := by
  obtain ⟨hS₀, h2₀, h1₀, h3₀⟩ := Classical.choose_spec hW
  exact (qbc_presentation_invar dim ht hS₀ hS h2₀ h2 h1₀ h1 h3₀ h3).2.1

/-- `qbcHasNonnegCurvature` is independent of the choice of presentation. -/
theorem qbcHasNonnegCurvature_iff_of_shortExact {W : 𝒱} (hW : IsQBC BC Tors W)
    {S : ShortComplex 𝒱} (hS : S.ShortExact) (h2 : S.X₂ = W) (h1 : Tors S.X₁) (h3 : BC S.X₃) :
    qbcHasNonnegCurvature dim ht hW ↔ HasNonnegCurvature dim ht ⟨S.X₃, h3⟩ := by
  obtain ⟨hS₀, h2₀, h1₀, h3₀⟩ := Classical.choose_spec hW
  exact (qbc_presentation_invar dim ht hS₀ hS h2₀ h2 h1₀ h1 h3₀ h3).2.2

/-- `qbcIsZeroCurvature` is independent of the choice of presentation. -/
theorem qbcIsZeroCurvature_iff_of_shortExact {W : 𝒱} (hW : IsQBC BC Tors W)
    {S : ShortComplex 𝒱} (hS : S.ShortExact) (h2 : S.X₂ = W) (h1 : Tors S.X₁) (h3 : BC S.X₃) :
    qbcIsZeroCurvature dim ht hW ↔ IsZeroCurvature dim ht ⟨S.X₃, h3⟩ := by
  rw [qbcIsZeroCurvature_iff_nonpos_and_nonneg, isZeroCurvature_iff_nonpos_and_nonneg,
    qbcHasNonposCurvature_iff_of_shortExact dim ht hW hS h2 h1 h3,
    qbcHasNonnegCurvature_iff_of_shortExact dim ht hW hS h2 h1 h3]

/-- `qbcHasNonposCurvature` is invariant under isomorphism. -/
theorem qbcHasNonposCurvature_congr {W₁ W₂ : 𝒱}
    (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) (e : W₁ ≅ W₂) :
    qbcHasNonposCurvature dim ht h₁ ↔ qbcHasNonposCurvature dim ht h₂ := by
  have h₁' := h₁; obtain ⟨S, hS, h2, hT, hB⟩ := h₁'; subst h2
  rw [qbcHasNonposCurvature_iff_of_shortExact dim ht h₁ hS rfl hT hB,
    qbcHasNonposCurvature_iff_of_shortExact dim ht h₂ (shortExact_transport_X₂ hS e) rfl hT hB]

/-- `qbcHasNonnegCurvature` is invariant under isomorphism. -/
theorem qbcHasNonnegCurvature_congr {W₁ W₂ : 𝒱}
    (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) (e : W₁ ≅ W₂) :
    qbcHasNonnegCurvature dim ht h₁ ↔ qbcHasNonnegCurvature dim ht h₂ := by
  have h₁' := h₁; obtain ⟨S, hS, h2, hT, hB⟩ := h₁'; subst h2
  rw [qbcHasNonnegCurvature_iff_of_shortExact dim ht h₁ hS rfl hT hB,
    qbcHasNonnegCurvature_iff_of_shortExact dim ht h₂ (shortExact_transport_X₂ hS e) rfl hT hB]

/-- `qbcIsZeroCurvature` is invariant under isomorphism. -/
theorem qbcIsZeroCurvature_congr {W₁ W₂ : 𝒱}
    (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) (e : W₁ ≅ W₂) :
    qbcIsZeroCurvature dim ht h₁ ↔ qbcIsZeroCurvature dim ht h₂ := by
  rw [qbcIsZeroCurvature_iff_nonpos_and_nonneg, qbcIsZeroCurvature_iff_nonpos_and_nonneg,
    qbcHasNonposCurvature_congr dim ht h₁ h₂ e, qbcHasNonnegCurvature_congr dim ht h₁ h₂ e]

/-- Every `Tors` object has `qBC` curvature `0`. -/
theorem qbcIsZeroCurvature_of_tors {T : 𝒱} (hT : Tors T) :
    qbcIsZeroCurvature dim ht (isQBC_of_tors BC Tors hT) := by
  obtain ⟨Z, hZ, hBZ⟩ := BC.exists_prop_of_containsZero
  rw [qbcIsZeroCurvature_iff_of_shortExact dim ht _ (shortExact_zero_right hZ) rfl hT hBZ]
  exact isZeroCurvature_of_isZero dim ht
    ((IsZero.iff_id_eq_zero _).mpr (ObjectProperty.hom_ext _ (hZ.eq_of_src _ _)))

/-- Equivalence of `qbcHasNonposCurvature` and `HasNonposCurvature` on `BC` objects. -/
@[simp] theorem qbcHasNonposCurvature_of_bc_iff [Tors.ContainsZero] {M : 𝒱} (hM : BC M) :
    qbcHasNonposCurvature dim ht (isQBC_of_bc BC Tors hM) ↔ HasNonposCurvature dim ht ⟨M, hM⟩ := by
  obtain ⟨Z, hZ, hTZ⟩ := Tors.exists_prop_of_containsZero
  exact qbcHasNonposCurvature_iff_of_shortExact dim ht _ (shortExact_zero_left hZ) rfl hTZ hM

/-- Equivalence of `qbcHasNonnegCurvature` and `HasNonnegCurvature` on `BC` objects. -/
@[simp] theorem qbcHasNonnegCurvature_of_bc_iff [Tors.ContainsZero] {M : 𝒱} (hM : BC M) :
    qbcHasNonnegCurvature dim ht (isQBC_of_bc BC Tors hM) ↔ HasNonnegCurvature dim ht ⟨M, hM⟩ := by
  obtain ⟨Z, hZ, hTZ⟩ := Tors.exists_prop_of_containsZero
  exact qbcHasNonnegCurvature_iff_of_shortExact dim ht _ (shortExact_zero_left hZ) rfl hTZ hM

/-- Equivalence of `qbcIsZeroCurvature` and `IsZeroCurvature` on `BC` objects. -/
theorem qbcIsZeroCurvature_of_bc_iff [Tors.ContainsZero] {M : 𝒱} (hM : BC M) :
    qbcIsZeroCurvature dim ht (isQBC_of_bc BC Tors hM) ↔ IsZeroCurvature dim ht ⟨M, hM⟩ := by
  rw [qbcIsZeroCurvature_iff_nonpos_and_nonneg, isZeroCurvature_iff_nonpos_and_nonneg,
    qbcHasNonposCurvature_of_bc_iff, qbcHasNonnegCurvature_of_bc_iff]

/-- Every curvature `0` object in `BC` has `qBC` curvature `0`. -/
theorem qbcIsZeroCurvature_of_bc [Tors.ContainsZero] {M : 𝒱} (hM : BC M)
    (hz : IsZeroCurvature dim ht ⟨M, hM⟩) :
    qbcIsZeroCurvature dim ht (isQBC_of_bc BC Tors hM) :=
  (qbcIsZeroCurvature_of_bc_iff dim ht hM).mpr hz

end WithTorsQuot

include dim ht in
private lemma qbc_presentation_aux {W W' V₁ V₂ Y : 𝒱} {S₁ S₂ : ShortComplex 𝒱}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h11 : S₁.X₁ = W') (h12 : S₁.X₂ = W) (h13 : S₁.X₃ = V₁)
    (h21 : S₂.X₁ = V₂) (h22 : S₂.X₂ = Y) (h23 : S₂.X₃ = W')
    (hV₁ : BC V₁) (hV₂ : BC V₂) (hY : Tors Y) :
    ∃ (S : ShortComplex 𝒱) (hB : BC S.X₃),
      S.ShortExact ∧ S.X₂ = W ∧ Tors S.X₁ ∧
      ht ⟨S.X₃, hB⟩ = ht ⟨V₁, hV₁⟩ - ht ⟨V₂, hV₂⟩ := by
  subst h11 h12 h13 h21 h22
  have := hS₁.mono_f; have := hS₂.mono_f; have := hS₂.epi_g
  obtain ⟨T₀, M, f₀, g₀, w₀, s, j, hSp, hT_W0, hBC_M, hT_M, hs, hj⟩ :=
    HasQuasiBanachColmez.exists_tors_splitting_of_mono_bc (BC := BC) (Tors := Tors)
      (dim := dim) (ht := ht) S₂.f hV₂ hY
  have hMono_j : Mono j := mono_of_mono_fac hj
  have := hSp.mono_f; have := hSp.epi_g
  let k : T₀ ⟶ S₂.X₃ := f₀ ≫ S₂.g
  have hMono_k : Mono k := ⟨fun {T} a b hab ↦ by
    have h0 : ((a - b) ≫ f₀) ≫ S₂.g = 0 := by
      simpa [k, Preadditive.sub_comp, Category.assoc] using sub_eq_zero.mpr hab
    let v := hS₂.exact.lift _ h0; have hv : v ≫ S₂.f = (a - b) ≫ f₀ := hS₂.exact.lift_f _ h0
    have hvj : v ≫ j = 0 := by simpa [Category.assoc, ← hj, hs, w₀] using congr_arg (· ≫ g₀) hv
    have hv0 : v = 0 := (cancel_mono j).mp (by simpa using hvj)
    rw [hv0, zero_comp] at hv
    exact sub_eq_zero.mp ((cancel_mono f₀).mp (by simpa using hv.symm))⟩
  let p_sub := CokernelCofork.IsColimit.desc' hS₂.gIsCokernel (g₀ ≫ cokernel.π j) (by
    rw [← Category.assoc, ← hj]; simp [Category.assoc, hs, cokernel.condition])
  let p : S₂.X₃ ⟶ cokernel j := p_sub.1
  have hp_fac : S₂.g ≫ p = g₀ ≫ cokernel.π j := p_sub.2
  have hkp : k ≫ p = 0 := by dsimp [k]; rw [Category.assoc, hp_fac, ← Category.assoc, w₀, zero_comp]
  have hS_W' : (ShortComplex.mk k p hkp).ShortExact := ShortComplex.ShortExact.mk' (by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]; intro A₀ x hx
    obtain ⟨A₁, π₁, hπ₁, y, hy⟩ := surjective_up_to_refinements_of_epi S₂.g x
    have hy0 : (y ≫ g₀) ≫ cokernel.π j = 0 := by
      rw [Category.assoc, ← hp_fac, ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    let v := (shortExact_cokernel' j).exact.lift _ hy0
    have hv : v ≫ j = y ≫ g₀ := (shortExact_cokernel' j).exact.lift_f _ hy0
    have hy' : (y - v ≫ S₂.f) ≫ g₀ = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← hj, Category.assoc, hs, Category.comp_id,
        ← hv, sub_self]
    let w' := hSp.exact.lift (y - v ≫ S₂.f) hy'
    exact ⟨A₁, π₁, hπ₁, w', by
      dsimp [k]; rw [← Category.assoc, hSp.exact.lift_f _ hy', Preadditive.sub_comp,
        Category.assoc, S₂.zero, comp_zero, sub_zero, hy]⟩) hMono_k (epi_of_epi_fac hp_fac)
  let k' : T₀ ⟶ S₁.X₁ := k ≫ eqToHom h23
  have : Mono k' := mono_comp _ _; have : Mono (eqToHom h23 ≫ S₁.f) := mono_comp _ _
  obtain ⟨_, _, _, hS_comp, _, _⟩ := shortExact_cokernels_of_comp' k' S₁.f
  have e_cok_k : cokernel k' ≅ cokernel j :=
    (cokernel.mapIso k k' (Iso.refl _) (eqToIso h23) (by simp [k'])).symm ≪≫
      (hS_W'.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel k)).symm
  have e_cok_f : cokernel S₁.f ≅ S₁.X₃ :=
    (hS₁.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel S₁.f)).symm
  have hBC_cj : BC (cokernel j) := BC.prop_of_epi (cokernel.π j) hBC_M
  have hBC_ck : BC (cokernel k') := BC.prop_of_iso e_cok_k.symm hBC_cj
  have hBC_cf : BC (cokernel S₁.f) := BC.prop_of_iso e_cok_f.symm hV₁
  have hBC_comp : BC (cokernel (k' ≫ S₁.f)) := BC.prop_X₂_of_shortExact hS_comp hBC_ck hBC_cf
  refine ⟨ShortComplex.mk (k' ≫ S₁.f) (cokernel.π (k' ≫ S₁.f)) (cokernel.condition _), hBC_comp,
    shortExact_cokernel' (k' ≫ S₁.f), rfl, hT_W0, ?_⟩
  have hht_comp := ht_shortExact dim ht
    (mkBCShortComplex_shortExact BC hS_comp hBC_ck hBC_comp hBC_cf)
  have hht_j := ht_shortExact dim ht
    (mkBCShortComplex_shortExact BC (shortExact_cokernel' j) hV₂ hBC_M hBC_cj)
  dsimp [mkBCShortComplex] at hht_comp hht_j
  rw [ht_eq_zero_of_zeroCurvature dim ht
    (HasQuasiBanachColmez.isZeroCurvature_of_bc_of_tors hBC_M hT_M)] at hht_j
  rw [hht_comp, ht_congr dim ht (BC.fullyFaithfulι.preimageIso (X := ⟨cokernel k', hBC_ck⟩)
      (Y := ⟨cokernel j, hBC_cj⟩) e_cok_k),
    ht_congr dim ht (BC.fullyFaithfulι.preimageIso (X := ⟨cokernel S₁.f, hBC_cf⟩)
      (Y := ⟨S₁.X₃, hV₁⟩) e_cok_f)]
  omega

include dim ht in
/-- Presentation criterion for `qBC`: if `0 → W' → W → V₁ → 0` and `0 → V₂ → Y → W' → 0` are short
exact with `BC V₁`, `BC V₂`, and `Tors Y`, then `W` is `qBC`. -/
theorem isQBC_of_presentation {W W' V₁ V₂ Y : 𝒱}
    {S₁ S₂ : ShortComplex 𝒱} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h11 : S₁.X₁ = W') (h12 : S₁.X₂ = W) (h13 : S₁.X₃ = V₁)
    (h21 : S₂.X₁ = V₂) (h22 : S₂.X₂ = Y) (h23 : S₂.X₃ = W')
    (hV₁ : BC V₁) (hV₂ : BC V₂) (hY : Tors Y) : IsQBC BC Tors W := by
  obtain ⟨S, hB, hS, h2, hT, _⟩ :=
    qbc_presentation_aux dim ht hS₁ hS₂ h11 h12 h13 h21 h22 h23 hV₁ hV₂ hY
  exact ⟨S, hS, h2, hT, hB⟩

include dim ht in
/-- Height formula for presentations: `qbcHt W = ht V₁ - ht V₂`. -/
theorem qbcHt_of_presentation [Tors.IsClosedUnderQuotients] {W W' V₁ V₂ Y : 𝒱}
    {S₁ S₂ : ShortComplex 𝒱} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h11 : S₁.X₁ = W') (h12 : S₁.X₂ = W) (h13 : S₁.X₃ = V₁)
    (h21 : S₂.X₁ = V₂) (h22 : S₂.X₂ = Y) (h23 : S₂.X₃ = W')
    (hV₁ : BC V₁) (hV₂ : BC V₂) (hY : Tors Y)
    (hW : IsQBC BC Tors W) : qbcHt ht hW = ht ⟨V₁, hV₁⟩ - ht ⟨V₂, hV₂⟩ := by
  obtain ⟨S, hB, hS, h2, hT, hht⟩ :=
    qbc_presentation_aux dim ht hS₁ hS₂ h11 h12 h13 h21 h22 h23 hV₁ hV₂ hY
  rw [qbcHt_eq_of_shortExact dim ht hW hS h2 hT hB, hht]

include dim ht in
/-- Compatible torsion subobject lemma: given a morphism `π : W ⟶ W'` from a `qBC` object `W` to
a presented `qBC` object `W'`, there exists a presentation `0 → T → W → M → 0` such that `T` maps
into the chosen torsion subobject of `W'`. -/
theorem exists_compatible_tors_sub {W W' : 𝒱} (hW : IsQBC BC Tors W)
    {S' : ShortComplex 𝒱} (hS' : S'.ShortExact) (h2' : S'.X₂ = W')
    (h3' : BC S'.X₃) (π : W ⟶ W') :
    ∃ (T : 𝒱) (i : T ⟶ W) (M : 𝒱) (p : W ⟶ M) (w : i ≫ p = 0) (π₀ : T ⟶ S'.X₁),
      (ShortComplex.mk i p w).ShortExact ∧ Tors T ∧ BC M ∧
      π₀ ≫ S'.f = i ≫ π ≫ eqToHom h2'.symm := by
  obtain ⟨S₁, hS₁, h2₁, hT₁, hB₁⟩ := hW; subst h2₁
  obtain ⟨T₀, i₀, Q, p₀, w₀, hS₀, hT₀, hQ, h0⟩ :=
    HasQuasiBanachColmez.exists_tors_sub_of_hom_tors_bc
      (BC := BC) (Tors := Tors) (dim := dim) (ht := ht)
      (S₁.f ≫ π ≫ eqToHom h2'.symm ≫ S'.g) hT₁ h3'
  have := hS₁.mono_f; have := hS₀.mono_f; have := hS'.mono_f
  let i : T₀ ⟶ S₁.X₂ := i₀ ≫ S₁.f
  have hcomp0 : (i ≫ π ≫ eqToHom h2'.symm) ≫ S'.g = 0 := by simpa [i, Category.assoc] using h0
  let π₀ := hS'.exact.lift (i ≫ π ≫ eqToHom h2'.symm) hcomp0
  obtain ⟨_, _, _, hS_coker, _, _⟩ := shortExact_cokernels_of_comp' i₀ S₁.f
  have e₀ : cokernel i₀ ≅ Q :=
    (hS₀.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel i₀)).symm
  have e₁ : cokernel S₁.f ≅ S₁.X₃ :=
    (hS₁.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel S₁.f)).symm
  have hBC_i : BC (cokernel i) := BC.prop_X₂_of_shortExact hS_coker
    (BC.prop_of_iso e₀.symm hQ) (BC.prop_of_iso e₁.symm hB₁)
  exact ⟨T₀, i, cokernel i, cokernel.π i, cokernel.condition i, π₀,
    shortExact_cokernel' i, hT₀, hBC_i, hS'.exact.lift_f _ hcomp0⟩

private noncomputable def snakeKernelComplex {S S' : ShortComplex 𝒱} (π : S ⟶ S') :
    ShortComplex 𝒱 :=
  ShortComplex.mk
    (kernel.lift π.τ₂ (kernel.ι π.τ₁ ≫ S.f) (by
      rw [Category.assoc, ← π.comm₁₂, ← Category.assoc, kernel.condition, zero_comp]))
    (kernel.lift π.τ₃ (kernel.ι π.τ₂ ≫ S.g) (by
      rw [Category.assoc, ← π.comm₂₃, ← Category.assoc, kernel.condition, zero_comp]))
    (by rw [← cancel_mono (kernel.ι π.τ₃), Category.assoc, kernel.lift_ι,
      kernel.lift_ι_assoc, Category.assoc, S.zero, comp_zero, zero_comp])

private noncomputable def snakeCokernelComplex {S S' : ShortComplex 𝒱} (π : S ⟶ S') :
    ShortComplex 𝒱 :=
  ShortComplex.mk
    (cokernel.desc π.τ₁ (S'.f ≫ cokernel.π π.τ₂) (by
      rw [← Category.assoc, π.comm₁₂, Category.assoc, cokernel.condition, comp_zero]))
    (cokernel.desc π.τ₂ (S'.g ≫ cokernel.π π.τ₃) (by
      rw [← Category.assoc, π.comm₂₃, Category.assoc, cokernel.condition, comp_zero]))
    (by rw [← cancel_epi (cokernel.π π.τ₁), ← Category.assoc, cokernel.π_desc, Category.assoc,
      cokernel.π_desc, ← Category.assoc, S'.zero, zero_comp, comp_zero])

private noncomputable def mkSnakeInput {S S' : ShortComplex 𝒱}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (π : S ⟶ S') : ShortComplex.SnakeInput 𝒱 :=
  let v₀₁ : snakeKernelComplex π ⟶ S := ⟨kernel.ι π.τ₁, kernel.ι π.τ₂, kernel.ι π.τ₃,
    (kernel.lift_ι _ _ _).symm, (kernel.lift_ι _ _ _).symm⟩
  let v₂₃ : S' ⟶ snakeCokernelComplex π := ⟨cokernel.π π.τ₁, cokernel.π π.τ₂, cokernel.π π.τ₃,
    cokernel.π_desc _ _ _, cokernel.π_desc _ _ _⟩
  have w₀₂ : v₀₁ ≫ π = 0 := by ext <;> exact kernel.condition _
  have w₁₃ : π ≫ v₂₃ = 0 := by ext <;> exact cokernel.condition _
  { L₀ := snakeKernelComplex π, L₁ := S, L₂ := S', L₃ := snakeCokernelComplex π,
    v₀₁, v₁₂ := π, v₂₃, w₀₂, w₁₃,
    h₀ := KernelFork.IsLimit.ofι _ w₀₂
      (fun m hm ↦
        have h1 : m.τ₁ ≫ π.τ₁ = 0 := by simpa using congr_arg ShortComplex.Hom.τ₁ hm
        have h2 : m.τ₂ ≫ π.τ₂ = 0 := by simpa using congr_arg ShortComplex.Hom.τ₂ hm
        have h3 : m.τ₃ ≫ π.τ₃ = 0 := by simpa using congr_arg ShortComplex.Hom.τ₃ hm
        ⟨kernel.lift π.τ₁ m.τ₁ h1, kernel.lift π.τ₂ m.τ₂ h2, kernel.lift π.τ₃ m.τ₃ h3,
          by dsimp [snakeKernelComplex]; rw [← cancel_mono (kernel.ι π.τ₂)]; simp [m.comm₁₂],
          by dsimp [snakeKernelComplex]; rw [← cancel_mono (kernel.ι π.τ₃)]; simp [m.comm₂₃]⟩)
      (fun _ _ ↦ by ext <;> exact kernel.lift_ι _ _ _)
      (fun _ _ _ hb ↦ by
        ext
        · exact (cancel_mono (kernel.ι π.τ₁)).mp
            ((congr_arg ShortComplex.Hom.τ₁ hb).trans (kernel.lift_ι _ _ _).symm)
        · exact (cancel_mono (kernel.ι π.τ₂)).mp
            ((congr_arg ShortComplex.Hom.τ₂ hb).trans (kernel.lift_ι _ _ _).symm)
        · exact (cancel_mono (kernel.ι π.τ₃)).mp
            ((congr_arg ShortComplex.Hom.τ₃ hb).trans (kernel.lift_ι _ _ _).symm)),
    h₃ := CokernelCofork.IsColimit.ofπ _ w₁₃
      (fun m hm ↦
        have h1 : π.τ₁ ≫ m.τ₁ = 0 := by simpa using congr_arg ShortComplex.Hom.τ₁ hm
        have h2 : π.τ₂ ≫ m.τ₂ = 0 := by simpa using congr_arg ShortComplex.Hom.τ₂ hm
        have h3 : π.τ₃ ≫ m.τ₃ = 0 := by simpa using congr_arg ShortComplex.Hom.τ₃ hm
        ⟨cokernel.desc π.τ₁ m.τ₁ h1, cokernel.desc π.τ₂ m.τ₂ h2, cokernel.desc π.τ₃ m.τ₃ h3,
          by dsimp [snakeCokernelComplex]; rw [← cancel_epi (cokernel.π π.τ₁)]; simp [m.comm₁₂],
          by dsimp [snakeCokernelComplex]; rw [← cancel_epi (cokernel.π π.τ₂)]; simp [m.comm₂₃]⟩)
      (fun _ _ ↦ by ext <;> exact cokernel.π_desc _ _ _)
      (fun _ _ _ hb ↦ by
        ext
        · exact (cancel_epi (cokernel.π π.τ₁)).mp
            ((congr_arg ShortComplex.Hom.τ₁ hb).trans (cokernel.π_desc _ _ _).symm)
        · exact (cancel_epi (cokernel.π π.τ₂)).mp
            ((congr_arg ShortComplex.Hom.τ₂ hb).trans (cokernel.π_desc _ _ _).symm)
        · exact (cancel_epi (cokernel.π π.τ₃)).mp
            ((congr_arg ShortComplex.Hom.τ₃ hb).trans (cokernel.π_desc _ _ _).symm)),
    L₁_exact := hS.exact, epi_L₁_g := hS.epi_g, L₂_exact := hS'.exact, mono_L₂_f := hS'.mono_f }

include dim ht in
private lemma exists_compatible_snake_of_qbc {W W' : 𝒱}
    (hW : IsQBC BC Tors W) (hW' : IsQBC BC Tors W') (π : W ⟶ W') :
    ∃ (S S' : ShortComplex 𝒱) (φ : S ⟶ S') (h2 : S.X₂ = W) (h2' : S'.X₂ = W'),
      S.ShortExact ∧ S'.ShortExact ∧ φ.τ₂ = eqToHom h2 ≫ π ≫ eqToHom h2'.symm ∧
      Tors S.X₁ ∧ Tors S'.X₁ ∧ BC S.X₃ ∧ BC S'.X₃ := by
  obtain ⟨S', hS', rfl, hT', hB'⟩ := hW'
  obtain ⟨T, i, M, p, w, π₀, hS, hT, hB, hπ₀⟩ :=
    exists_compatible_tors_sub dim ht hW hS' rfl hB' π
  let S := ShortComplex.mk i p w
  let π_bar : M ⟶ S'.X₃ := (CokernelCofork.IsColimit.desc' hS.gIsCokernel (π ≫ S'.g) (by
    rw [← Category.assoc, ← (by simpa using hπ₀ : π₀ ≫ S'.f = i ≫ π), Category.assoc,
      S'.zero, comp_zero])).1
  have hπ_bar : p ≫ π_bar = π ≫ S'.g := (CokernelCofork.IsColimit.desc' hS.gIsCokernel _ _).2
  exact ⟨S, S', ⟨π₀, π, π_bar, by simpa using hπ₀, hπ_bar.symm⟩, rfl, rfl, hS, hS', by simp,
    hT, hT', hB, hB'⟩

include dim ht in
/-- Kernels of morphisms between `qBC` objects are `qBC`. -/
theorem isQBC_kernel [Tors.IsClosedUnderSubobjects] {W W' : 𝒱}
    (hW : IsQBC BC Tors W) (hW' : IsQBC BC Tors W') (π : W ⟶ W') :
    IsQBC BC Tors (kernel π) := by
  obtain ⟨S, S', φ, rfl, rfl, hS, hS', hφ, hT, hT', hB, hB'⟩ :=
    exists_compatible_snake_of_qbc dim ht hW hW' π
  have hπ : φ.τ₂ = π := by simpa using hφ
  let SI := mkSnakeInput hS hS' φ
  have : Mono SI.L₁.f := hS.mono_f
  have hMono_f : Mono SI.L₀.f := ShortComplex.SnakeInput.mono_L₀_f SI
  have hzero_im : SI.L₀.f ≫ Limits.factorThruImage SI.L₀.g = 0 := by
    rw [← cancel_mono (Limits.image.ι SI.L₀.g), Category.assoc, Limits.image.fac, SI.L₀.zero,
      zero_comp]
  have hSK : (ShortComplex.mk SI.L₀.f (Limits.factorThruImage SI.L₀.g) hzero_im).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ SI.L₀_exact.lift k (by
        rw [← Limits.image.fac SI.L₀.g, ← Category.assoc, hk, zero_comp]))
      (fun _ _ ↦ SI.L₀_exact.lift_f _ _) (fun _ _ _ hb ↦ by
        rw [← cancel_mono SI.L₀.f, hb, SI.L₀_exact.lift_f]))) hMono_f inferInstance
  have hBC_im : BC (Limits.image SI.L₀.g) :=
    BC.prop_of_mono (Limits.image.ι SI.L₀.g) (BC.prop_kernel φ.τ₃ hB hB')
  have hT_X1 : Tors SI.L₀.X₁ := Tors.prop_kernel φ.τ₁ hT hT'
  exact ⟨ShortComplex.mk SI.L₀.f (Limits.factorThruImage SI.L₀.g) hzero_im, hSK, by
    change kernel φ.τ₂ = kernel π; rw [hπ], hT_X1, hBC_im⟩

variable [Tors.IsClosedUnderQuotients]

include dim ht in
/-- Cokernels of morphisms between `qBC` objects are `qBC`. -/
theorem isQBC_cokernel {W W' : 𝒱} (hW : IsQBC BC Tors W) (hW' : IsQBC BC Tors W') (π : W ⟶ W') :
    IsQBC BC Tors (cokernel π) := by
  obtain ⟨S, S', φ, rfl, rfl, hS, hS', hφ, hT, hT', hB, hB'⟩ :=
    exists_compatible_snake_of_qbc dim ht hW hW' π
  have hπ : φ.τ₂ = π := by simpa using hφ
  let SI := mkSnakeInput hS hS' φ
  have : Epi SI.L₂.g := hS'.epi_g
  have hEpi_g : Epi SI.L₃.g := ShortComplex.SnakeInput.epi_L₃_g SI
  let q : SI.L₃.X₁ ⟶ kernel SI.L₃.g := kernel.lift SI.L₃.g SI.L₃.f SI.L₃.zero
  have hzero_q : Limits.image.ι SI.δ ≫ q = 0 := by
    rw [← cancel_epi (Limits.factorThruImage SI.δ), ← cancel_mono (kernel.ι SI.L₃.g),
      Category.assoc, Category.assoc, kernel.lift_ι, Limits.image.fac_assoc, SI.δ_L₃_f,
      comp_zero, zero_comp]
  have hExact_q : (ShortComplex.mk (Limits.image.ι SI.δ) q hzero_q).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    have hx' : x ≫ SI.L₂'.g = 0 := by
      change x ≫ SI.L₃.f = 0; simpa [q] using congr_arg (· ≫ kernel.ι SI.L₃.g) hx
    obtain ⟨A', p', hp', y, hy⟩ := SI.L₂'_exact.exact_up_to_refinements x hx'
    let y' : A' ⟶ SI.L₀.X₃ := y
    exact ⟨A', p', hp', y' ≫ Limits.factorThruImage SI.δ, by
      dsimp; rw [Category.assoc, Limits.image.fac]; exact hy⟩
  have hS_q : (ShortComplex.mk (Limits.image.ι SI.δ) q hzero_q).ShortExact :=
    ShortComplex.ShortExact.mk' hExact_q inferInstance SI.L₃_exact.epi_kernelLift
  have hBC_im : BC (Limits.image SI.δ) :=
    BC.prop_of_epi (Limits.factorThruImage SI.δ) (BC.prop_kernel φ.τ₃ hB hB')
  exact isQBC_of_presentation dim ht (shortExact_kernel' SI.L₃.g) hS_q rfl
    (by change cokernel φ.τ₂ = cokernel π; rw [hπ]) rfl rfl rfl rfl
    (BC.prop_cokernel φ.τ₃ hB hB') hBC_im (Tors.prop_cokernel φ.τ₁ hT hT')

include dim ht in
/-- Images of morphisms between `qBC` objects are `qBC`. -/
theorem isQBC_image [Tors.IsClosedUnderSubobjects] {W W' : 𝒱}
    (hW : IsQBC BC Tors W) (hW' : IsQBC BC Tors W') (π : W ⟶ W') :
    IsQBC BC Tors (Limits.image π) := by
  have e : cokernel (kernel.ι π) ≅ Limits.image π :=
    (cokernelIsCokernel (kernel.ι π)).coconePointUniqueUpToIso
      (shortExact_kernel_factorThruImage' π).gIsCokernel
  exact (isQBC_congr BC Tors e).mp
    (isQBC_cokernel dim ht (isQBC_kernel dim ht hW hW' π) hW (kernel.ι π))

include dim ht in
/-- Simultaneous torsion subobjects for a short exact sequence of `qBC` objects. -/
theorem exists_tors_sub_shortExact [Tors.IsClosedUnderSubobjects] {S : ShortComplex 𝒱}
    (hS : S.ShortExact) (h₂ : IsQBC BC Tors S.X₂) (h₃ : IsQBC BC Tors S.X₃) :
    ∃ (T₁ T₂ T₃ M₁ M₂ M₃ : 𝒱)
      (i₁ : T₁ ⟶ S.X₁) (i₂ : T₂ ⟶ S.X₂) (i₃ : T₃ ⟶ S.X₃)
      (p₁ : S.X₁ ⟶ M₁) (p₂ : S.X₂ ⟶ M₂) (p₃ : S.X₃ ⟶ M₃)
      (w₁ : i₁ ≫ p₁ = 0) (w₂ : i₂ ≫ p₂ = 0) (w₃ : i₃ ≫ p₃ = 0)
      (fT : T₁ ⟶ T₂) (gT : T₂ ⟶ T₃) (wT : fT ≫ gT = 0)
      (fM : M₁ ⟶ M₂) (gM : M₂ ⟶ M₃) (wM : fM ≫ gM = 0),
      (ShortComplex.mk i₁ p₁ w₁).ShortExact ∧ (ShortComplex.mk i₂ p₂ w₂).ShortExact ∧
      (ShortComplex.mk i₃ p₃ w₃).ShortExact ∧ (ShortComplex.mk fT gT wT).ShortExact ∧
      (ShortComplex.mk fM gM wM).ShortExact ∧
      Tors T₁ ∧ Tors T₂ ∧ Tors T₃ ∧ BC M₁ ∧ BC M₂ ∧ BC M₃ ∧
      fT ≫ i₂ = i₁ ≫ S.f ∧ gT ≫ i₃ = i₂ ≫ S.g ∧
      p₁ ≫ fM = S.f ≫ p₂ ∧ p₂ ≫ gM = S.g ≫ p₃ := by
  obtain ⟨S₃'', hS₃'', h3'', _, hB₃''⟩ := h₃
  obtain ⟨T₂, i₂, M₂, p₂, w₂, g', hS₂', hT₂', hB₂', hg'⟩ :=
    exists_compatible_tors_sub dim ht h₂ hS₃'' h3'' hB₃'' S.g
  have := hS.mono_f; have := hS₂'.mono_f; have := hS₃''.mono_f
  let T₃ := Limits.image g'; let p' : T₂ ⟶ T₃ := Limits.factorThruImage g'
  let j₃ : T₃ ⟶ S.X₃ := Limits.image.ι g' ≫ S₃''.f ≫ eqToHom h3''
  have : Mono (S₃''.f ≫ eqToHom h3'') := mono_comp _ _; have : Mono j₃ := mono_comp _ _
  let T₁ := kernel g'; let f' : T₁ ⟶ T₂ := kernel.ι g'
  have hg'_eq : g' ≫ S₃''.f ≫ eqToHom h3'' = i₂ ≫ S.g := by
    simpa [Category.assoc] using congr_arg (· ≫ eqToHom h3'') hg'
  have hpj : p' ≫ j₃ = i₂ ≫ S.g := by dsimp [p', j₃]; rw [← Category.assoc, image.fac, hg'_eq]
  have hwT : f' ≫ p' = 0 := by
    rw [← cancel_mono (Limits.image.ι g'), Category.assoc, Limits.image.fac,
      kernel.condition, zero_comp]
  let ST := ShortComplex.mk f' p' hwT
  have hST : ST.ShortExact := shortExact_kernel_factorThruImage' g'
  have hcomp0 : (f' ≫ i₂) ≫ S.g = 0 := by
    rw [Category.assoc, ← hpj, ← Category.assoc, hwT, zero_comp]
  let i₁ : T₁ ⟶ S.X₁ := hS.exact.lift (f' ≫ i₂) hcomp0
  have hi₁ : i₁ ≫ S.f = f' ≫ i₂ := hS.exact.lift_f _ hcomp0
  have : Mono i₁ := mono_of_mono_fac hi₁
  let SI := mkSnakeInput hST hS ⟨i₁, i₂, j₃, hi₁, hpj.symm⟩
  have hK₃ : IsZero SI.L₀.X₃ := by
    change IsZero (kernel j₃)
    have h0 : kernel.ι j₃ = 0 := (cancel_mono j₃).mp (by simp)
    exact isZero_of_id_eq_zero ((cancel_mono (kernel.ι j₃)).mp (by rw [h0]; simp))
  have : Epi SI.L₂.g := hS.epi_g
  have hSM : SI.L₃.ShortExact := ShortComplex.ShortExact.mk' SI.L₃_exact
    ((SI.L₂'.exact_iff_mono (hK₃.eq_of_src _ _)).mp SI.L₂'_exact)
    (ShortComplex.SnakeInput.epi_L₃_g SI)
  have e₂ : cokernel i₂ ≅ M₂ :=
    (hS₂'.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel i₂)).symm
  have hBC₂ : BC SI.L₃.X₂ := BC.prop_of_iso e₂.symm hB₂'
  exact ⟨T₁, T₂, T₃, SI.L₃.X₁, SI.L₃.X₂, SI.L₃.X₃,
    i₁, i₂, j₃, cokernel.π i₁, cokernel.π i₂, cokernel.π j₃,
    cokernel.condition i₁, cokernel.condition i₂, cokernel.condition j₃,
    f', p', hwT, SI.L₃.f, SI.L₃.g, SI.L₃.zero,
    shortExact_cokernel' i₁, shortExact_cokernel' i₂, shortExact_cokernel' j₃, hST, hSM,
    Tors.prop_of_mono f' hT₂', hT₂', Tors.prop_of_epi p' hT₂',
    BC.prop_X₁_of_shortExact hSM hBC₂, hBC₂, BC.prop_X₃_of_shortExact hSM hBC₂, hi₁.symm, hpj,
    cokernel.π_desc i₁ (S.f ≫ cokernel.π i₂) _, cokernel.π_desc i₂ (S.g ≫ cokernel.π j₃) _⟩

include dim ht in
/-- Height is additive on short exact sequences of `qBC` objects. -/
theorem qbcHt_shortExact [Tors.IsClosedUnderSubobjects] {S : ShortComplex 𝒱} (hS : S.ShortExact)
    (h₁ : IsQBC BC Tors S.X₁) (h₂ : IsQBC BC Tors S.X₂) (h₃ : IsQBC BC Tors S.X₃) :
    qbcHt ht h₂ = qbcHt ht h₁ + qbcHt ht h₃ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hS₁, hS₂, hS₃, _, hSM, hT₁, hT₂, hT₃, hB₁, hB₂, hB₃, _, _, _, _⟩ :=
    exists_tors_sub_shortExact dim ht hS h₂ h₃
  rw [qbcHt_eq_of_shortExact dim ht h₁ hS₁ rfl hT₁ hB₁,
    qbcHt_eq_of_shortExact dim ht h₂ hS₂ rfl hT₂ hB₂,
    qbcHt_eq_of_shortExact dim ht h₃ hS₃ rfl hT₃ hB₃]
  exact ht_shortExact dim ht (mkBCShortComplex_shortExact BC hSM hB₁ hB₂ hB₃)

include dim ht in
/-- Height additivity `qbcHt W = qbcHt (ker π) + qbcHt (im π)` for any morphism of `qBC`s. -/
theorem qbcHt_kernel_add_image [Tors.IsClosedUnderSubobjects] {W W' : 𝒱}
    (hW : IsQBC BC Tors W) (hW' : IsQBC BC Tors W') (π : W ⟶ W') :
    qbcHt ht hW =
      qbcHt ht (isQBC_kernel dim ht hW hW' π) +
      qbcHt ht (isQBC_image dim ht hW hW' π) :=
  qbcHt_shortExact dim ht (shortExact_kernel_factorThruImage' π)
    (isQBC_kernel dim ht hW hW' π) hW (isQBC_image dim ht hW hW' π)

include dim ht in
/-- Height is additive on binary biproducts of `qBC` objects. -/
theorem qbcHt_biprod [Tors.IsClosedUnderSubobjects] {W₁ W₂ : 𝒱}
    (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) (h₁₂ : IsQBC BC Tors (W₁ ⊞ W₂)) :
    qbcHt ht h₁₂ = qbcHt ht h₁ + qbcHt ht h₂ :=
  qbcHt_shortExact dim ht (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact h₁ h₁₂ h₂

/-- `qBC` subobjects of curvature `≤ 0` `qBC` objects have curvature `≤ 0`. -/
theorem qbcHasNonposCurvature_of_mono [Tors.IsClosedUnderSubobjects] {U W : 𝒱}
    (i : U ⟶ W) [Mono i] (hU : IsQBC BC Tors U) (hW : IsQBC BC Tors W)
    (hnp : qbcHasNonposCurvature dim ht hW) : qbcHasNonposCurvature dim ht hU := by
  have hcok : IsQBC BC Tors (cokernel i) := isQBC_cokernel dim ht hU hW i
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fM, gM, wM,
    hS₁, hS₂, _, _, hSM, hT₁, hT₂, _, hB₁, hB₂, hB₃, _, _, _, _⟩ :=
    exists_tors_sub_shortExact dim ht (shortExact_cokernel' i) hW hcok
  let SM := ShortComplex.mk fM gM wM
  have hSM_BC := mkBCShortComplex_shortExact BC (S := SM) hSM hB₁ hB₂ hB₃
  let fBC := (mkBCShortComplex BC (S := SM) hB₁ hB₂ hB₃).f
  have hMf : Mono fBC := hSM_BC.mono_f
  rw [qbcHasNonposCurvature_iff_of_shortExact dim ht hU hS₁ rfl hT₁ hB₁]
  exact @hasNonposCurvature_of_mono _ _ _ dim ht _ _ _ _ fBC hMf
    ((qbcHasNonposCurvature_iff_of_shortExact dim ht hW hS₂ rfl hT₂ hB₂).mp hnp)

/-- `qBC` quotients of curvature `≥ 0` `qBC` objects have curvature `≥ 0`. -/
theorem qbcHasNonnegCurvature_of_epi [Tors.IsClosedUnderSubobjects] {W Q : 𝒱}
    (p : W ⟶ Q) [Epi p] (hW : IsQBC BC Tors W) (hQ : IsQBC BC Tors Q)
    (hnn : qbcHasNonnegCurvature dim ht hW) : qbcHasNonnegCurvature dim ht hQ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fM, gM, wM,
    _, hS₂, hS₃, _, hSM, _, hT₂, hT₃, hB₁, hB₂, hB₃, _, _, _, _⟩ :=
    exists_tors_sub_shortExact dim ht (shortExact_kernel' p) hW hQ
  let SM := ShortComplex.mk fM gM wM
  have hSM_BC := mkBCShortComplex_shortExact BC (S := SM) hSM hB₁ hB₂ hB₃
  let gBC := (mkBCShortComplex BC (S := SM) hB₁ hB₂ hB₃).g
  have hEg : Epi gBC := hSM_BC.epi_g
  rw [qbcHasNonnegCurvature_iff_of_shortExact dim ht hQ hS₃ rfl hT₃ hB₃]
  exact @hasNonnegCurvature_of_epi _ _ _ dim ht _ _ _ _ gBC hEg
    ((qbcHasNonnegCurvature_iff_of_shortExact dim ht hW hS₂ rfl hT₂ hB₂).mp hnn)

/-- `qBC` curvature `≤ 0` is closed under extensions. -/
theorem qbcHasNonposCurvature_of_shortExact [Tors.IsClosedUnderSubobjects]
    {S : ShortComplex 𝒱} (hS : S.ShortExact)
    (h₁ : IsQBC BC Tors S.X₁) (h₂ : IsQBC BC Tors S.X₂) (h₃ : IsQBC BC Tors S.X₃)
    (hnp₁ : qbcHasNonposCurvature dim ht h₁) (hnp₃ : qbcHasNonposCurvature dim ht h₃) :
    qbcHasNonposCurvature dim ht h₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hS₁, hS₂, hS₃, _, hSM, hT₁, hT₂, hT₃, hB₁, hB₂, hB₃, _, _, _, _⟩ :=
    exists_tors_sub_shortExact dim ht hS h₂ h₃
  rw [qbcHasNonposCurvature_iff_of_shortExact dim ht h₂ hS₂ rfl hT₂ hB₂]
  exact hasNonposCurvature_of_shortExact dim ht (mkBCShortComplex_shortExact BC hSM hB₁ hB₂ hB₃)
    ((qbcHasNonposCurvature_iff_of_shortExact dim ht h₁ hS₁ rfl hT₁ hB₁).mp hnp₁)
    ((qbcHasNonposCurvature_iff_of_shortExact dim ht h₃ hS₃ rfl hT₃ hB₃).mp hnp₃)

/-- `qBC` curvature `≥ 0` is closed under extensions. -/
theorem qbcHasNonnegCurvature_of_shortExact [Tors.IsClosedUnderSubobjects]
    {S : ShortComplex 𝒱} (hS : S.ShortExact)
    (h₁ : IsQBC BC Tors S.X₁) (h₂ : IsQBC BC Tors S.X₂) (h₃ : IsQBC BC Tors S.X₃)
    (hnn₁ : qbcHasNonnegCurvature dim ht h₁) (hnn₃ : qbcHasNonnegCurvature dim ht h₃) :
    qbcHasNonnegCurvature dim ht h₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hS₁, hS₂, hS₃, _, hSM, hT₁, hT₂, hT₃, hB₁, hB₂, hB₃, _, _, _, _⟩ :=
    exists_tors_sub_shortExact dim ht hS h₂ h₃
  rw [qbcHasNonnegCurvature_iff_of_shortExact dim ht h₂ hS₂ rfl hT₂ hB₂]
  exact hasNonnegCurvature_of_shortExact dim ht (mkBCShortComplex_shortExact BC hSM hB₁ hB₂ hB₃)
    ((qbcHasNonnegCurvature_iff_of_shortExact dim ht h₁ hS₁ rfl hT₁ hB₁).mp hnn₁)
    ((qbcHasNonnegCurvature_iff_of_shortExact dim ht h₃ hS₃ rfl hT₃ hB₃).mp hnn₃)

/-- `qBC` curvature `0` is closed under extensions. -/
theorem qbcIsZeroCurvature_of_shortExact [Tors.IsClosedUnderSubobjects]
    {S : ShortComplex 𝒱} (hS : S.ShortExact)
    (h₁ : IsQBC BC Tors S.X₁) (h₂ : IsQBC BC Tors S.X₂) (h₃ : IsQBC BC Tors S.X₃)
    (hz₁ : qbcIsZeroCurvature dim ht h₁) (hz₃ : qbcIsZeroCurvature dim ht h₃) :
    qbcIsZeroCurvature dim ht h₂ :=
  (qbcIsZeroCurvature_iff_nonpos_and_nonneg dim ht h₂).mpr
    ⟨qbcHasNonposCurvature_of_shortExact dim ht hS h₁ h₂ h₃
        ((qbcIsZeroCurvature_iff_nonpos_and_nonneg dim ht h₁).mp hz₁).1
        ((qbcIsZeroCurvature_iff_nonpos_and_nonneg dim ht h₃).mp hz₃).1,
      qbcHasNonnegCurvature_of_shortExact dim ht hS h₁ h₂ h₃
        ((qbcIsZeroCurvature_iff_nonpos_and_nonneg dim ht h₁).mp hz₁).2
        ((qbcIsZeroCurvature_iff_nonpos_and_nonneg dim ht h₃).mp hz₃).2⟩

/-- Binary biproducts of curvature `≤ 0` `qBC` objects have curvature `≤ 0`. -/
theorem qbcHasNonposCurvature_biprod [Tors.IsClosedUnderSubobjects] {W₁ W₂ : 𝒱}
    (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) (h₁₂ : IsQBC BC Tors (W₁ ⊞ W₂))
    (hnp₁ : qbcHasNonposCurvature dim ht h₁) (hnp₂ : qbcHasNonposCurvature dim ht h₂) :
    qbcHasNonposCurvature dim ht h₁₂ :=
  qbcHasNonposCurvature_of_shortExact dim ht
    (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact h₁ h₁₂ h₂ hnp₁ hnp₂

/-- Binary biproducts of curvature `0` `qBC` objects have curvature `0`. -/
theorem qbcIsZeroCurvature_biprod [Tors.IsClosedUnderSubobjects] {W₁ W₂ : 𝒱}
    (h₁ : IsQBC BC Tors W₁) (h₂ : IsQBC BC Tors W₂) (h₁₂ : IsQBC BC Tors (W₁ ⊞ W₂))
    (hz₁ : qbcIsZeroCurvature dim ht h₁) (hz₂ : qbcIsZeroCurvature dim ht h₂) :
    qbcIsZeroCurvature dim ht h₁₂ :=
  qbcIsZeroCurvature_of_shortExact dim ht
    (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact h₁ h₁₂ h₂ hz₁ hz₂

/-! ### 3. Categorified height functors on `qBC` objects -/

section WithHeight

variable {K : Type w} [Field K]
  (h : 𝒱ᵒᵖ ⥤ ModuleCat.{w'} K) [h.PreservesZeroMorphisms]
  (ext1 : BC.FullSubcategoryᵒᵖ ⥤ ModuleCat.{w'} K) [ext1.PreservesZeroMorphisms]
  [IsCategorifiedHeightFunctor dim ht (BC.ι.op ⋙ h) ext1]
  (h_tors : ∀ ⦃T : 𝒱⦄, Tors T → IsZero (h.obj (op T)))
  (h_leftExact : ∀ ⦃S : ShortComplex 𝒱⦄, S.ShortExact → Mono (S.op.map h).f ∧ (S.op.map h).Exact)

include ext1 h_tors h_leftExact

/-- Exactness of `0 → h(W₃) → h(W₂) → h(W₁) → 0` for any short exact sequence of `qBC` objects
when `W₃` has curvature `≤ 0`. -/
theorem shortExact_h_of_qbc_nonposCurvature [Tors.IsClosedUnderSubobjects]
    {S : ShortComplex 𝒱} (hS : S.ShortExact)
    (h₂ : IsQBC BC Tors S.X₂) (h₃ : IsQBC BC Tors S.X₃)
    (hnp₃ : qbcHasNonposCurvature dim ht h₃) : (S.op.map h).ShortExact := by
  obtain ⟨_, _, _, _, _, _, _, _, _, p₁, p₂, p₃, _, _, _, _, _, _, fM, gM, wM,
    hS₁, hS₂, hS₃, _, hSM, hT₁, hT₂, hT₃, hB₁, hB₂, hB₃, _, _, hc1, hc2⟩ :=
    exists_tors_sub_shortExact dim ht hS h₂ h₃
  let SM := ShortComplex.mk fM gM wM
  have hSM_BC := mkBCShortComplex_shortExact BC (S := SM) hSM hB₁ hB₂ hB₃
  have hnp3_BC : HasNonposCurvature dim ht ⟨_, hB₃⟩ :=
    (qbcHasNonposCurvature_iff_of_shortExact dim ht h₃ hS₃ rfl hT₃ hB₃).mp hnp₃
  have hEx_BC := shortExact_h_of_nonposCurvature (BC.ι.op ⋙ h) ext1 hSM_BC hnp3_BC
  have hI1 : IsIso (h.map p₁.op) := qbc_h_isIso_of_tors h h_tors h_leftExact hS₁ hT₁
  have hI2 : IsIso (h.map p₂.op) := qbc_h_isIso_of_tors h h_tors h_leftExact hS₂ hT₂
  have hI3 : IsIso (h.map p₃.op) := qbc_h_isIso_of_tors h h_tors h_leftExact hS₃ hT₃
  let e : ((mkBCShortComplex BC (S := SM) hB₁ hB₂ hB₃).op.map (BC.ι.op ⋙ h)) ≅ (S.op.map h) :=
    ShortComplex.isoMk (@asIso _ _ _ _ _ hI3) (@asIso _ _ _ _ _ hI2) (@asIso _ _ _ _ _ hI1)
      (by
        change h.map p₃.op ≫ h.map S.g.op = h.map gM.op ≫ h.map p₂.op
        rw [← h.map_comp, ← h.map_comp, ← op_comp, ← op_comp, hc2])
      (by
        change h.map p₂.op ≫ h.map S.f.op = h.map fM.op ≫ h.map p₁.op
        rw [← h.map_comp, ← h.map_comp, ← op_comp, ← op_comp, hc1])
  exact (ShortComplex.shortExact_iff_of_iso e).mp hEx_BC

/-- Rank formula `finrank (h W) = qbcHt W` for any curvature `≤ 0` `qBC` object `W`. -/
theorem qbc_finrank_h_of_nonposCurvature {W : 𝒱} (hW : IsQBC BC Tors W)
    (hnp : qbcHasNonposCurvature dim ht hW) :
    Module.Finite K (h.obj (op W)) ∧ (Module.finrank K (h.obj (op W)) : ℤ) = qbcHt ht hW := by
  have hW' := hW; obtain ⟨S, hS, h2, hT, hB⟩ := hW'; subst h2
  have : IsIso (h.map S.g.op) := qbc_h_isIso_of_tors h h_tors h_leftExact hS hT
  have hnp_BC : HasNonposCurvature dim ht ⟨S.X₃, hB⟩ :=
    (qbcHasNonposCurvature_iff_of_shortExact dim ht hW hS rfl hT hB).mp hnp
  obtain ⟨hfin, hrk⟩ := finrank_h_of_nonposCurvature (BC.ι.op ⋙ h) ext1 hnp_BC
  have : Module.Finite K (h.obj (op S.X₃)) := hfin
  have eLin := (asIso (h.map S.g.op)).toLinearEquiv
  refine ⟨Module.Finite.equiv eLin, ?_⟩
  rw [← eLin.finrank_eq, qbcHt_eq_of_shortExact dim ht hW hS rfl hT hB]; exact hrk

/-- Vanishing of `h(W)` for any curvature `0` `qBC` object `W`. -/
theorem qbc_isZero_h_of_zeroCurvature {W : 𝒱} (hW : IsQBC BC Tors W)
    (hz : qbcIsZeroCurvature dim ht hW) : IsZero (h.obj (op W)) := by
  have hW' := hW; obtain ⟨S, hS, h2, hT, hB⟩ := hW'; subst h2
  have : IsIso (h.map S.g.op) := qbc_h_isIso_of_tors h h_tors h_leftExact hS hT
  have hz_BC : IsZeroCurvature dim ht ⟨S.X₃, hB⟩ :=
    (qbcIsZeroCurvature_iff_of_shortExact dim ht hW hS rfl hT hB).mp hz
  exact (isZero_h_of_zeroCurvature (BC.ι.op ⋙ h) ext1 hz_BC).of_iso (asIso (h.map S.g.op)).symm

/-- Exactness of `h(Z) → h(Y) → h(X)` for an exact sequence `X → Y → Z` of `qBC` objects when
`Y`, `Z`, and `cokernel g` have curvature `≤ 0`. -/
theorem exact_h_of_qbc_exact_nonpos [Tors.IsClosedUnderSubobjects]
    {X Y Z : 𝒱} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).Exact)
    (hX : IsQBC BC Tors X) (hY : IsQBC BC Tors Y) (hZ : IsQBC BC Tors Z)
    (hYnp : qbcHasNonposCurvature dim ht hY) (hZnp : qbcHasNonposCurvature dim ht hZ)
    (hcok : qbcHasNonposCurvature dim ht (isQBC_cokernel dim ht hY hZ g)) :
    (ShortComplex.mk (h.map g.op) (h.map f.op)
      (by rw [← h.map_comp, ← op_comp, hfg, op_zero, h.map_zero])).Exact := by
  have hS_im := shortExact_h_of_qbc_nonposCurvature dim ht h ext1 h_tors h_leftExact
    (shortExact_image_cokernel' g) hZ (isQBC_cokernel dim ht hY hZ g) hcok
  have hS_ker := shortExact_h_of_qbc_nonposCurvature dim ht h ext1 h_tors h_leftExact
    (shortExact_kernel_factorThruImage' g) hY (isQBC_image dim ht hY hZ g)
    (qbcHasNonposCurvature_of_mono dim ht (Limits.image.ι g) (isQBC_image dim ht hY hZ g) hZ hZnp)
  have := hex.epi_kernelLift
  have hS_lift := shortExact_h_of_qbc_nonposCurvature dim ht h ext1 h_tors h_leftExact
    (shortExact_kernel' (kernel.lift g f hfg)) hX (isQBC_kernel dim ht hY hZ g)
    (qbcHasNonposCurvature_of_mono dim ht (kernel.ι g) (isQBC_kernel dim ht hY hZ g) hY hYnp)
  have hrange : LinearMap.range (h.map g.op).hom =
      LinearMap.range (h.map (Limits.factorThruImage g).op).hom := by
    rw [show h.map g.op = h.map (Limits.image.ι g).op ≫ h.map (Limits.factorThruImage g).op by
      rw [← h.map_comp, ← op_comp, Limits.image.fac]]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp hS_im.epi_g))
  have hker : LinearMap.ker (h.map f.op).hom = LinearMap.ker (h.map (kernel.ι g).op).hom := by
    rw [show h.map f.op = h.map (kernel.ι g).op ≫ h.map (kernel.lift g f hfg).op by
      rw [← h.map_comp, ← op_comp, kernel.lift_ι]]
    exact LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp hS_lift.mono_f))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; dsimp
  rw [hrange, hker]; exact hS_ker.exact.moduleCat_range_eq_ker

/-- Five-lemma height deduction for `qBC` objects: given a morphism `φ : A ⟶ B` of exact
five-term sequences of curvature `≤ 0` `qBC` objects (with curvature `≤ 0` final cokernels)
whose outer four `h`-maps are isomorphisms, `qbcHt (A.obj 2) = qbcHt (B.obj 2)`. -/
theorem qbc_ht_eq_of_fiveLemma_h [Tors.IsClosedUnderSubobjects]
    {A B : ComposableArrows 𝒱 4} (hA : A.Exact) (hB : B.Exact) (φ : A ⟶ B)
    (hAqbc : ∀ i, IsQBC BC Tors (A.obj i)) (hBqbc : ∀ i, IsQBC BC Tors (B.obj i))
    (hAnp : ∀ i, qbcHasNonposCurvature dim ht (hAqbc i))
    (hBnp : ∀ i, qbcHasNonposCurvature dim ht (hBqbc i))
    (hAcok : qbcHasNonposCurvature dim ht (isQBC_cokernel dim ht (hAqbc 3) (hAqbc 4) (A.map' 3 4)))
    (hBcok : qbcHasNonposCurvature dim ht (isQBC_cokernel dim ht (hBqbc 3) (hBqbc 4) (B.map' 3 4)))
    (h0 : IsIso (h.map (φ.app 0).op)) (h1 : IsIso (h.map (φ.app 1).op))
    (h3 : IsIso (h.map (φ.app 3).op)) (h4 : IsIso (h.map (φ.app 4).op)) :
    qbcHt ht (hAqbc 2) = qbcHt ht (hBqbc 2) := by
  let revH (X : ComposableArrows 𝒱 4) : ComposableArrows (ModuleCat.{w'} K) 4 :=
    ComposableArrows.mk₄ (h.map (X.map' 3 4).op) (h.map (X.map' 2 3).op)
      (h.map (X.map' 1 2).op) (h.map (X.map' 0 1).op)
  have hex_rev (X : ComposableArrows 𝒱 4) (hX : X.Exact)
      (hXqbc : ∀ i, IsQBC BC Tors (X.obj i)) (hXnp : ∀ i, qbcHasNonposCurvature dim ht (hXqbc i))
      (hXcok : qbcHasNonposCurvature dim ht
        (isQBC_cokernel dim ht (hXqbc 3) (hXqbc 4) (X.map' 3 4))) : (revH X).Exact := by
    have hck (k : ℕ) (hk : k + 2 < 5) : qbcHasNonposCurvature dim ht
        (isQBC_cokernel dim ht (hXqbc ⟨k, by omega⟩) (hXqbc ⟨k + 1, by omega⟩)
          (X.map' k (k + 1))) :=
      let f := X.map' k (k + 1) (by omega) (by omega)
      let g := X.map' (k + 1) (k + 2) (by omega) (by omega)
      have : Mono (cokernel.desc f g (hX.toIsComplex.zero k)) := (hX.exact k).mono_cokernelDesc
      qbcHasNonposCurvature_of_mono dim ht (cokernel.desc f g (hX.toIsComplex.zero k))
        (isQBC_cokernel dim ht (hXqbc ⟨k, by omega⟩) (hXqbc ⟨k + 1, by omega⟩) f)
        (hXqbc ⟨k + 2, hk⟩) (hXnp ⟨k + 2, hk⟩)
    refine ⟨⟨fun i hi ↦ by
      rcases i with _ | _ | _ | i
      · change h.map (X.map' 3 4).op ≫ h.map (X.map' 2 3).op = 0
        rw [← h.map_comp, ← op_comp, hX.toIsComplex.zero 2, op_zero, h.map_zero]
      · change h.map (X.map' 2 3).op ≫ h.map (X.map' 1 2).op = 0
        rw [← h.map_comp, ← op_comp, hX.toIsComplex.zero 1, op_zero, h.map_zero]
      · change h.map (X.map' 1 2).op ≫ h.map (X.map' 0 1).op = 0
        rw [← h.map_comp, ← op_comp, hX.toIsComplex.zero 0, op_zero, h.map_zero]
      · omega⟩, fun i hi ↦ by
      rcases i with _ | _ | _ | i
      · exact exact_h_of_qbc_exact_nonpos dim ht h ext1 h_tors h_leftExact _ _
          (hX.toIsComplex.zero 2) (hX.exact 2) (hXqbc 2) (hXqbc 3) (hXqbc 4) (hXnp 3) (hXnp 4) hXcok
      · exact exact_h_of_qbc_exact_nonpos dim ht h ext1 h_tors h_leftExact _ _
          (hX.toIsComplex.zero 1) (hX.exact 1) (hXqbc 1) (hXqbc 2) (hXqbc 3) (hXnp 2) (hXnp 3)
          (hck 2 (by omega))
      · exact exact_h_of_qbc_exact_nonpos dim ht h ext1 h_tors h_leftExact _ _
          (hX.toIsComplex.zero 0) (hX.exact 0) (hXqbc 0) (hXqbc 1) (hXqbc 2) (hXnp 1) (hXnp 2)
          (hck 1 (by omega))
      · omega⟩
  have hnat (i j : Fin 5) (hij : i ≤ j) :
      h.map (B.map' i j).op ≫ h.map (φ.app i).op = h.map (φ.app j).op ≫ h.map (A.map' i j).op := by
    rw [← h.map_comp, ← h.map_comp, ← op_comp, ← op_comp]
    congr 2; exact (φ.naturality (homOfLE hij)).symm
  let ψ : revH B ⟶ revH A := ComposableArrows.homMk₄ (h.map (φ.app 4).op)
    (h.map (φ.app 3).op) (h.map (φ.app 2).op) (h.map (φ.app 1).op) (h.map (φ.app 0).op)
    (hnat 3 4 (by decide)) (hnat 2 3 (by decide)) (hnat 1 2 (by decide)) (hnat 0 1 (by decide))
  have h2 : IsIso (h.map (φ.app 2).op) := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (hex_rev B hB hBqbc hBnp hBcok) (hex_rev A hA hAqbc hAnp hAcok) ψ
    (by dsimp [ψ]; exact IsIso.epi_of_iso _) h3 h1 (by dsimp [ψ]; exact IsIso.mono_of_iso _)
  obtain ⟨_, hrkA⟩ := qbc_finrank_h_of_nonposCurvature dim ht h ext1 h_tors h_leftExact
    (hAqbc 2) (hAnp 2)
  obtain ⟨_, hrkB⟩ := qbc_finrank_h_of_nonposCurvature dim ht h ext1 h_tors h_leftExact
    (hBqbc 2) (hBnp 2)
  rw [← hrkA, ← hrkB, (asIso (h.map (φ.app 2).op)).toLinearEquiv.finrank_eq]

end WithHeight

end WithQBC

end QuasiBC

/-! ### 4. Concrete nontrivial `qBC` witness -/

section Witness

open ZeroObject

private lemma fgRat_finrank_shortExact' {S : ShortComplex (FGModuleCat.{0} ℚ)}
    (hS : S.ShortExact) :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  have := hS.mono_f; have := hS.epi_g
  let Sm := S.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
  have : Module.Finite ℚ Sm.X₂ := S.X₂.property
  have hSm : Sm.ShortExact := hS.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
  have hinj := (ModuleCat.mono_iff_injective Sm.f).mp hSm.mono_f
  have hsurj := (ModuleCat.epi_iff_surjective Sm.g).mp hSm.epi_g
  have hsum := LinearMap.finrank_range_add_finrank_ker Sm.g.hom
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hSm.exact.moduleCat_range_eq_ker,
    LinearMap.finrank_range_of_inj hinj] at hsum
  exact hsum.symm.trans (add_comm _ _)

private lemma fgRat_isZero_of_finrank_zero {V : FGModuleCat.{0} ℚ}
    (h : Module.finrank ℚ V = 0) : IsZero V :=
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  (IsZero.iff_id_eq_zero V).mpr (by ext x; exact Subsingleton.elim _ _)

private lemma fgRat_finrank_zero_of_isZero {V : FGModuleCat.{0} ℚ} (hV : IsZero V) :
    Module.finrank ℚ V = 0 :=
  have : Subsingleton V := ⟨fun a b ↦ by
    have hid : (𝟙 V : V ⟶ V) = 0 := (IsZero.iff_id_eq_zero V).mp hV
    simpa using (congr_arg (fun f : V ⟶ V ↦ f.hom a) hid).trans
      (congr_arg (fun f : V ⟶ V ↦ f.hom b) hid).symm⟩
  Module.finrank_zero_of_subsingleton

private lemma fgRat_not_isZero : ¬ IsZero (FGModuleCat.of ℚ ℚ) := fun h ↦
  have h1 : (𝟙 (FGModuleCat.of ℚ ℚ) : FGModuleCat.of ℚ ℚ ⟶ _) = 0 := (IsZero.iff_id_eq_zero _).mp h
  have h2 : (1 : ℚ) = 0 := by
    simpa using congr_arg (fun f : FGModuleCat.of ℚ ℚ ⟶ _ ↦ f.hom (1 : ℚ)) h1
  one_ne_zero h2

private lemma fgRat_isIso_of_isZero {A B : FGModuleCat.{0} ℚ}
    (hA : IsZero A) (hB : IsZero B) (f : A ⟶ B) : IsIso f :=
  ⟨⟨0, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

private lemma graded3_isZero_iff (X : GradedObject (Fin 3) (FGModuleCat.{0} ℚ)) :
    IsZero X ↔ ∀ i, IsZero (X i) := by
  simp only [IsZero.iff_id_eq_zero]; exact ⟨fun h i ↦ congr_fun h i, fun h ↦ funext h⟩

private abbrev mkGraded3 (A B C : FGModuleCat.{0} ℚ) : GradedObject (Fin 3) (FGModuleCat.{0} ℚ)
  | 0 => A | 1 => B | 2 => C

private lemma graded3_shortExact_split {X A B : GradedObject (Fin 3) (FGModuleCat.{0} ℚ)}
    (f : A ⟶ X) (g : X ⟶ B) (hfg : f ≫ g = 0)
    (h0 : (IsZero (A 0) ∧ IsIso (g 0)) ∨ (IsIso (f 0) ∧ IsZero (B 0)))
    (h1 : (IsZero (A 1) ∧ IsIso (g 1)) ∨ (IsIso (f 1) ∧ IsZero (B 1)))
    (h2 : (IsZero (A 2) ∧ IsIso (g 2)) ∨ (IsIso (f 2) ∧ IsZero (B 2))) :
    (ShortComplex.mk f g hfg).ShortExact := by
  classical
  have hdeg : ∀ i : Fin 3, (IsZero (A i) ∧ IsIso (g i)) ∨ (IsIso (f i) ∧ IsZero (B i)) := by
    intro i; fin_cases i; exacts [h0, h1, h2]
  have hMf : Mono f := GradedObject.mono_of_mono_apply f fun i ↦ by
    rcases hdeg i with ⟨hA, _⟩ | ⟨_, _⟩
    · exact ⟨fun _ _ _ ↦ hA.eq_of_tgt _ _⟩
    · infer_instance
  have hEg : Epi g := ⟨fun _ _ h ↦ funext fun i ↦ by
    rcases hdeg i with ⟨_, _⟩ | ⟨_, hB⟩
    · exact (cancel_epi (g i)).mp (congr_fun h i)
    · exact hB.eq_of_src _ _⟩
  have hEx : (ShortComplex.mk f g hfg).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun k _ i ↦ if hf : IsIso (f i) then k i ≫ inv (f i) else 0)
      (fun k hk ↦ funext fun i ↦ by
        by_cases hf : IsIso (f i)
        · change (if hf : IsIso (f i) then k i ≫ inv (f i) else 0) ≫ f i = k i; simp [hf]
        · rcases hdeg i with ⟨_, hg⟩ | ⟨hf', _⟩
          · have hk0 : k i = 0 := (cancel_mono (g i)).mp (by simpa using congr_fun hk i)
            change (if hf : IsIso (f i) then k i ≫ inv (f i) else 0) ≫ f i = k i; simp [hf, hk0]
          · exact (hf hf').elim)
      (fun _ _ b hb ↦ funext fun i ↦ by
        by_cases hf : IsIso (f i)
        · have hbi : b i ≫ f i = _ := congr_fun hb i
          change b i = if hf : IsIso (f i) then _ ≫ inv (f i) else 0
          simp only [hf, ↓reduceDIte, ← hbi, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        · rcases hdeg i with ⟨hA, _⟩ | ⟨hf', _⟩
          · exact hA.eq_of_tgt _ _
          · exact (hf hf').elim))
  exact ShortComplex.ShortExact.mk' hEx hMf hEg

/-- Concrete nontrivial witness of `HasQuasiBanachColmez` on the abelian category
`GradedObject (Fin 3) (FGModuleCat ℚ)`, where degree `0` carries pure `BC` height, degree `1`
carries `BC ∩ Tors` (curvature `0`), and degree `2` carries pure `Tors`, exhibiting a genuinely
nontrivial object `W` in `qBC \ (BC ∪ Tors)` with `qbcHt W = 1` and curvature `≤ 0`. -/
theorem gradedQBC_witness :
    ∃ (BC Tors : ObjectProperty (GradedObject (Fin 3) (FGModuleCat.{0} ℚ)))
      (_ : BC.ContainsZero) (_ : BC.IsClosedUnderSubobjects) (_ : BC.IsClosedUnderQuotients)
      (_ : BC.IsClosedUnderFiniteProducts) (_ : BC.IsClosedUnderExtensions)
      (_ : Tors.ContainsZero) (_ : Tors.IsClosedUnderSubobjects) (_ : Tors.IsClosedUnderQuotients)
      (dim : BC.FullSubcategory → ℕ) (ht : BC.FullSubcategory → ℤ)
      (_ : IsBanachColmezDimHt dim ht) (_ : HasCurvatureStructure dim ht)
      (_ : HasQuasiBanachColmez BC Tors dim ht)
      (W : GradedObject (Fin 3) (FGModuleCat.{0} ℚ)) (hW : IsQBC BC Tors W),
      ¬ BC W ∧ ¬ Tors W ∧ qbcHt ht hW = 1 ∧ qbcHasNonposCurvature dim ht hW := by
  let 𝒱 := GradedObject (Fin 3) (FGModuleCat.{0} ℚ)
  let BC : ObjectProperty 𝒱 := fun X ↦ IsZero (X 2)
  let Tors : ObjectProperty 𝒱 := fun X ↦ IsZero (X 0)
  have hBC0 : BC.ContainsZero := ⟨0, isZero_zero _, (graded3_isZero_iff 0).mp (isZero_zero _) 2⟩
  have hT0 : Tors.ContainsZero := ⟨0, isZero_zero _, (graded3_isZero_iff 0).mp (isZero_zero _) 0⟩
  have hBCSub : BC.IsClosedUnderSubobjects :=
    ⟨fun i _ h ↦ have : Mono (i 2) := (GradedObject.eval 2).map_mono i; IsZero.of_mono (i 2) h⟩
  have hBCQuot : BC.IsClosedUnderQuotients :=
    ⟨fun p _ h ↦ have : Epi (p 2) := (GradedObject.eval 2).map_epi p; IsZero.of_epi (p 2) h⟩
  have hBCProd : BC.IsClosedUnderFiniteProducts :=
    ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape.{0} fun J _ ↦
      ⟨fun X ⟨p⟩ ↦
        have hLim := isLimitOfPreserves (GradedObject.eval 2) p.isLimit
        isZero_of_id_eq_zero (hLim.hom_ext fun j ↦ (p.prop_diag_obj j).eq_of_tgt _ _)⟩
  have hBCExt : BC.IsClosedUnderExtensions :=
    ⟨fun hS h₁ h₃ ↦ have := hS.mono_f; have := hS.epi_g
      (hS.map (GradedObject.eval 2)).exact.isZero_of_both_isZero h₁ h₃⟩
  have hTSub : Tors.IsClosedUnderSubobjects :=
    ⟨fun i _ h ↦ have : Mono (i 0) := (GradedObject.eval 0).map_mono i; IsZero.of_mono (i 0) h⟩
  have hTQuot : Tors.IsClosedUnderQuotients :=
    ⟨fun p _ h ↦ have : Epi (p 0) := (GradedObject.eval 0).map_epi p; IsZero.of_epi (p 0) h⟩
  have := BC.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have := BC.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have hιShortExact : ∀ {S : ShortComplex BC.FullSubcategory},
      S.ShortExact → (S.map BC.ι).ShortExact := fun {S} hS ↦ by
    have := hS.mono_f; have := hS.epi_g; have := BC.preservesKernels_ι S.g
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
      ((KernelFork.isLimitMapConeEquiv _ _) (isLimitOfPreserves BC.ι hS.fIsKernel)))
      (BC.ι.map_mono S.f) (BC.ι.map_epi S.g)
  let dim : BC.FullSubcategory → ℕ := fun X ↦ Module.finrank ℚ (X.obj 1)
  let ht : BC.FullSubcategory → ℤ := fun X ↦ (Module.finrank ℚ (X.obj 0) : ℤ)
  have hBC_isZero : ∀ (X : BC.FullSubcategory), IsZero X ↔ IsZero X.obj := fun X ↦ by
    simp only [IsZero.iff_id_eq_zero]
    exact ⟨fun h ↦ congr_arg BC.ι.map h, fun h ↦ ObjectProperty.hom_ext _ h⟩
  have hDimHt : IsBanachColmezDimHt dim ht :=
    { rk_congr := fun _ _ e ↦
        (FGModuleCat.isoToLinearEquiv ((GradedObject.eval 1).mapIso (BC.ι.mapIso e))).finrank_eq
      deg_congr := fun _ _ e ↦ congr_arg Nat.cast
        (FGModuleCat.isoToLinearEquiv ((GradedObject.eval 0).mapIso (BC.ι.mapIso e))).finrank_eq
      rk_shortExact := fun _ hS ↦
        have hS' := hιShortExact hS; have := hS'.mono_f; have := hS'.epi_g
        fgRat_finrank_shortExact' (hS'.map (GradedObject.eval 1))
      deg_shortExact := fun _ hS ↦ by
        have hS' := hιShortExact hS; have := hS'.mono_f; have := hS'.epi_g
        dsimp [ht]; exact_mod_cast fgRat_finrank_shortExact' (hS'.map (GradedObject.eval 0))
      deg_pos_of_rk_eq_zero := fun X hdim hnz ↦ by
        have h1 : IsZero (X.obj 1) := fgRat_isZero_of_finrank_zero hdim
        have h0 : ¬ IsZero (X.obj 0) := fun hz0 ↦ hnz ((hBC_isZero X).mpr
          ((graded3_isZero_iff X.obj).mpr fun i ↦ by fin_cases i; exacts [hz0, h1, X.property]))
        have hne : Module.finrank ℚ (X.obj 0) ≠ 0 := fun h ↦ h0 (fgRat_isZero_of_finrank_zero h)
        dsimp [ht]; exact_mod_cast Nat.pos_of_ne_zero hne }
  let hCurv : HasCurvatureStructure dim ht :=
    { hasPosCurvature := fun X ↦ IsZero X
      isZeroCurvature := fun X ↦ IsZero (X.obj 0)
      hasNegCurvature := fun X ↦ IsZero (X.obj 1)
      hasNonposCurvature := fun _ ↦ True
      hasNonnegCurvature := fun X ↦ IsZero (X.obj 0)
      hasNonnegCurvature_of_pos := fun X h ↦ (graded3_isZero_iff X.obj).mp ((hBC_isZero X).mp h) 0
      hasNonposCurvature_of_zero := fun _ _ ↦ trivial
      hasNonnegCurvature_of_zero := fun _ h ↦ h
      hasNonposCurvature_of_neg := fun _ _ ↦ trivial
      isZeroCurvature_congr := fun _ _ e ↦
        ⟨fun h ↦ h.of_iso ((GradedObject.eval 0).mapIso (BC.ι.mapIso e)).symm,
          fun h ↦ h.of_iso ((GradedObject.eval 0).mapIso (BC.ι.mapIso e))⟩
      hom_eq_zero_of_pos_of_nonpos := fun _ _ h _ f ↦ h.eq_of_src f 0
      hom_eq_zero_of_nonneg_of_neg := fun X Y h0 h1 f ↦ ObjectProperty.hom_ext _ (funext fun i ↦ by
        fin_cases i; exacts [h0.eq_of_src _ _, h1.eq_of_tgt _ _, X.property.eq_of_src _ _])
      hasNonposCurvature_of_mono := fun _ _ _ _ _ ↦ trivial
      hasNegCurvature_of_mono := fun _ _ i _ hW ↦
        have : Mono (BC.ι.map i) := BC.ι.map_mono i
        have : Mono (i.hom 1) := (GradedObject.eval 1).map_mono (BC.ι.map i)
        IsZero.of_mono (i.hom 1) hW
      hasNonnegCurvature_of_epi := fun _ _ p _ hW ↦
        have : Epi (BC.ι.map p) := BC.ι.map_epi p
        have : Epi (p.hom 0) := (GradedObject.eval 0).map_epi (BC.ι.map p)
        IsZero.of_epi (p.hom 0) hW
      hasPosCurvature_of_epi := fun _ _ p _ hW ↦ IsZero.of_epi p hW
      hasNonposCurvature_of_shortExact := fun _ _ _ _ ↦ trivial
      hasNonnegCurvature_of_shortExact := fun _ hS h₁ h₃ ↦
        have hS' := hιShortExact hS; have := hS'.mono_f; have := hS'.epi_g
        (hS'.map (GradedObject.eval 0)).exact.isZero_of_both_isZero h₁ h₃
      isZeroCurvature_cokernel_of_mono := fun _ _ i _ _ hP ↦
        have : Epi (BC.ι.map (cokernel.π i)) := BC.ι.map_epi (cokernel.π i)
        have : Epi ((cokernel.π i).hom 0) := (GradedObject.eval 0).map_epi (BC.ι.map (cokernel.π i))
        IsZero.of_epi ((cokernel.π i).hom 0) hP
      ht_eq_zero_of_zeroCurvature := fun _ hW ↦ by
        dsimp [ht]; exact_mod_cast fgRat_finrank_zero_of_isZero hW
      ht_pos_of_negCurvature := fun X h1 hnz ↦ by
        have h0 : ¬ IsZero (X.obj 0) := fun hz0 ↦ hnz ((hBC_isZero X).mpr
          ((graded3_isZero_iff X.obj).mpr fun i ↦ by fin_cases i; exacts [hz0, h1, X.property]))
        have hne : Module.finrank ℚ (X.obj 0) ≠ 0 := fun h ↦ h0 (fgRat_isZero_of_finrank_zero h)
        dsimp [ht]; exact_mod_cast Nat.pos_of_ne_zero hne
      ht_nonpos_of_posCurvature := fun X hW ↦ by
        have h0 : Module.finrank ℚ (X.obj 0) = 0 :=
          fgRat_finrank_zero_of_isZero ((graded3_isZero_iff X.obj).mp ((hBC_isZero X).mp hW) 0)
        dsimp [ht]; exact le_of_eq (by exact_mod_cast h0)
      exists_canonicalFiltration := fun W ↦ by
        let W_pos : BC.FullSubcategory := ⟨0, (graded3_isZero_iff 0).mp (isZero_zero _) 2⟩
        let W_nn : BC.FullSubcategory := ⟨mkGraded3 0 (W.obj 1) 0, isZero_zero _⟩
        let i_pos : W_pos ⟶ W_nn := 0
        let i_nn : W_nn ⟶ W := BC.homMk (fun | 0 => 0 | 1 => 𝟙 (W.obj 1) | 2 => 0)
        have hZp : IsZero W_pos := (hBC_isZero W_pos).mpr (isZero_zero _)
        have hM1 : Mono i_pos := ⟨fun _ _ _ ↦ hZp.eq_of_tgt _ _⟩
        have hM2_v : Mono (BC.ι.map i_nn) := GradedObject.mono_of_mono_apply (BC.ι.map i_nn) fun
          | 0 => ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
          | 1 => show Mono (𝟙 (W.obj 1)) from inferInstance
          | 2 => ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
        have hcok1 : IsZero ((cokernel i_pos).obj 0) :=
          have : Epi (BC.ι.map (cokernel.π i_pos)) := BC.ι.map_epi (cokernel.π i_pos)
          have : Epi ((cokernel.π i_pos).hom 0) := (GradedObject.eval 0).map_epi (BC.ι.map _)
          IsZero.of_epi ((cokernel.π i_pos).hom 0) (isZero_zero _)
        have hcok2 : IsZero ((cokernel i_nn).obj 1) := by
          have hπ1 : (cokernel.π i_nn).hom 1 = 0 := by
            have h := congr_fun (congr_arg BC.ι.map (cokernel.condition i_nn)) 1
            change 𝟙 (W.obj 1) ≫ (cokernel.π i_nn).hom 1 = 0 at h; simpa using h
          have : Epi (BC.ι.map (cokernel.π i_nn)) := BC.ι.map_epi (cokernel.π i_nn)
          have : Epi ((cokernel.π i_nn).hom 1) := (GradedObject.eval 1).map_epi (BC.ι.map _)
          exact (IsZero.iff_id_eq_zero _).mpr
            ((cancel_epi ((cokernel.π i_nn).hom 1)).mp (by simp [hπ1]))
        exact ⟨W_pos, W_nn, i_pos, i_nn, hM1, Functor.mono_of_mono_map BC.ι hM2_v,
          hZp, hcok1, hcok2⟩
      exists_shortExact_of_hasNonposCurvature := fun W _ ↦ by
        let f : mkGraded3 (W.obj 0) 0 0 ⟶ W.obj := fun | 0 => 𝟙 (W.obj 0) | 1 => 0 | 2 => 0
        let g : W.obj ⟶ mkGraded3 0 (W.obj 1) 0 := fun | 0 => 0 | 1 => 𝟙 (W.obj 1) | 2 => 0
        have hfg : f ≫ g = 0 := funext fun k ↦ by
          change f k ≫ g k = 0; fin_cases k <;> dsimp [f, g, mkGraded3] <;> simp
        have hS_v := graded3_shortExact_split f g hfg
          (Or.inr ⟨show IsIso (𝟙 (W.obj 0)) from inferInstance, isZero_zero _⟩)
          (Or.inl ⟨isZero_zero _, show IsIso (𝟙 (W.obj 1)) from inferInstance⟩)
          (Or.inl ⟨isZero_zero _, fgRat_isIso_of_isZero W.property (isZero_zero _) _⟩)
        exact ⟨_, mkBCShortComplex_shortExact BC hS_v (isZero_zero _) W.property (isZero_zero _),
          rfl, fgRat_finrank_zero_of_isZero (isZero_zero _), isZero_zero _⟩ }
  have hQBC : @HasQuasiBanachColmez _ _ _ BC Tors _ _ _ _ dim ht hDimHt hCurv :=
    { isZeroCurvature_of_bc_of_tors := fun _ _ hT ↦ hT
      exists_tors_sub_of_hom_tors_bc := fun T M π hT hM ↦ by
        let i : mkGraded3 0 0 (T 2) ⟶ T := fun | 0 => 0 | 1 => 0 | 2 => 𝟙 (T 2)
        let p : T ⟶ mkGraded3 0 (T 1) 0 := fun | 0 => 0 | 1 => 𝟙 (T 1) | 2 => 0
        have wip : i ≫ p = 0 := funext fun k ↦ by
          change i k ≫ p k = 0; fin_cases k <;> dsimp [i, p, mkGraded3] <;> simp
        have hS := graded3_shortExact_split i p wip
          (Or.inl ⟨isZero_zero _, fgRat_isIso_of_isZero hT (isZero_zero _) _⟩)
          (Or.inl ⟨isZero_zero _, show IsIso (𝟙 (T 1)) from inferInstance⟩)
          (Or.inr ⟨show IsIso (𝟙 (T 2)) from inferInstance, isZero_zero _⟩)
        have hiπ : i ≫ π = 0 := funext fun k ↦ by
          fin_cases k
          exacts [(isZero_zero _).eq_of_src _ _, (isZero_zero _).eq_of_src _ _, hM.eq_of_tgt _ _]
        exact ⟨_, i, _, p, wip, hS, isZero_zero _, isZero_zero _, hiπ⟩
      exists_tors_splitting_of_mono_bc := fun V Y i _ hV hY ↦ by
        let f : mkGraded3 0 0 (Y 2) ⟶ Y := fun | 0 => 0 | 1 => 0 | 2 => 𝟙 (Y 2)
        let g : Y ⟶ mkGraded3 0 (Y 1) 0 := fun | 0 => 0 | 1 => 𝟙 (Y 1) | 2 => 0
        let s : mkGraded3 0 (Y 1) 0 ⟶ Y := fun | 0 => 0 | 1 => 𝟙 (Y 1) | 2 => 0
        let j : V ⟶ mkGraded3 0 (Y 1) 0 := fun | 0 => 0 | 1 => i 1 | 2 => 0
        have wfg : f ≫ g = 0 := funext fun k ↦ by
          change f k ≫ g k = 0; fin_cases k <;> dsimp [f, g, mkGraded3] <;> simp
        have hS := graded3_shortExact_split f g wfg
          (Or.inl ⟨isZero_zero _, fgRat_isIso_of_isZero hY (isZero_zero _) _⟩)
          (Or.inl ⟨isZero_zero _, show IsIso (𝟙 (Y 1)) from inferInstance⟩)
          (Or.inr ⟨show IsIso (𝟙 (Y 2)) from inferInstance, isZero_zero _⟩)
        have hsg : s ≫ g = 𝟙 _ := funext fun k ↦ by
          fin_cases k; exacts [(isZero_zero _).eq_of_src _ _,
            by change 𝟙 (Y 1) ≫ 𝟙 (Y 1) = 𝟙 (Y 1); simp, (isZero_zero _).eq_of_src _ _]
        have hjs : j ≫ s = i := funext fun k ↦ by
          fin_cases k; exacts [hY.eq_of_tgt _ _,
            by change i 1 ≫ 𝟙 (Y 1) = i 1; simp, hV.eq_of_src _ _]
        exact ⟨_, _, f, g, wfg, s, j, hS, isZero_zero _, isZero_zero _, isZero_zero _, hsg, hjs⟩ }
  let Q : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let W : 𝒱 := mkGraded3 Q 0 Q
  let fW : mkGraded3 0 0 Q ⟶ W := fun | 0 => 0 | 1 => 0 | 2 => 𝟙 Q
  let gW : W ⟶ mkGraded3 Q 0 0 := fun | 0 => 𝟙 Q | 1 => 0 | 2 => 0
  have wW : fW ≫ gW = 0 := funext fun k ↦ by
    change fW k ≫ gW k = 0; fin_cases k <;> dsimp [fW, gW, W, mkGraded3] <;> simp
  have hSW := graded3_shortExact_split fW gW wW
    (Or.inl ⟨isZero_zero _, show IsIso (𝟙 Q) from inferInstance⟩)
    (Or.inl ⟨isZero_zero _, fgRat_isIso_of_isZero (isZero_zero _) (isZero_zero _) _⟩)
    (Or.inr ⟨show IsIso (𝟙 Q) from inferInstance, isZero_zero _⟩)
  have hW : IsQBC BC Tors W := ⟨ShortComplex.mk fW gW wW, hSW, rfl, isZero_zero _, isZero_zero _⟩
  have hhtW : qbcHt ht hW = 1 := by
    rw [qbcHt_eq_of_shortExact dim ht hW hSW rfl (isZero_zero _) (isZero_zero _)]
    change (Module.finrank ℚ ℚ : ℤ) = 1; simp [Module.finrank_self]
  exact ⟨BC, Tors, hBC0, hBCSub, hBCQuot, hBCProd, hBCExt, hT0, hTSub, hTQuot,
    dim, ht, hDimHt, hCurv, hQBC, W, hW, fgRat_not_isZero, fgRat_not_isZero, hhtW, trivial⟩

end Witness

end PadicHodge
