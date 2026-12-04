/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.DelDelBar

/-!
# Global $\partial\bar{\partial}$-Manifolds, Hodge Decomposition, and the Real $(0, 1)$-Isomorphism

On a complex manifold $M$ modelled on a complex normed space $E$, this module introduces the global
$\partial\bar{\partial}$-lemma class `TauCeti.IsDdbarManifold E M` and establishes its cohomological
consequences:

1. **Global $\partial\bar{\partial}$-class**: equivalence of $d$-, $\partial$-, $\bar{\partial}$-,
   and $\partial\bar{\partial}$-exactness on $d$-closed $(p, q)$-forms (`tfae_exact`), implying
   $Z^{p, q}_{\mathrm{BC}} \cap B^{p, q}_{\mathrm{A}} = B^{p, q}_{\mathrm{BC}}$ and both adjacent
   $\partial\bar{\partial}$-inclusions.
2. **Comparison isomorphisms, Dolbeault injection, conjugation, and unconditional Hodge
   decomposition**: $H^{p, q}_{\mathrm{BC}} \simeq H^{p, q}_{\bar{\partial}} \simeq
   H^{p, q}_{\mathrm{A}}$, the canonical injection `TauCeti.dolbeaultToComplexDeRham`, Dolbeault
   conjugation symmetry `TauCeti.dolbeaultCohomology.conjEquiv`, independence and unconditional
   spanning (`iSup_hodgePiece_eq_top`, DGMS [5.21]) of `hodgePiece E M k`, the unconditional
   effective pure weight-$k$ Hodge decomposition and Hodge structure on
   $H^k_{\mathrm{dR}}(M; \mathbb{C})$, and the Hodge-number identity
   $\sum_{p+q=k} h^{p, q} = b_k$ in the finite-dimensional case.
3. **The $(0, k)$-projection and real $(0, 1)$-isomorphism**:
   `TauCeti.complexDeRhamCohomology.toDolbeaultZero` descends $\Pi^{0, k}$ to
   $H^{0, k}_{\bar{\partial}}(M; \mathbb{C})$, and `TauCeti.deRhamToDolbeaultOne` yields the
   unconditional isomorphism
   $H^1_{\mathrm{dR}}(M; \mathbb{R}) \simeq_{\mathbb{R}} H^{0, 1}_{\bar{\partial}}(M; \mathbb{C})$
   on any $\partial\bar{\partial}$-manifold.
4. **Nontrivial witnesses**: every $0$-dimensional complex manifold (witnessed by `Bool` modelled
   on `Fin 0 → ℂ`) satisfies `IsDdbarManifold`, while $\mathbb{C}$ does not.

## Main declarations

- `TauCeti.IsDdbarManifold`, `TauCeti.isDdbarManifold_iff`, `TauCeti.IsDdbarManifold.tfae_exact`,
  `TauCeti.IsDdbarManifold.closedForms_inf_aeppliExactForms_eq`.
- `TauCeti.bottChernCohomology.equivDolbeault`, `TauCeti.dolbeaultCohomology.equivAeppli`,
  `TauCeti.bottChernCohomology.equivAeppli`, `TauCeti.dolbeaultToComplexDeRham`,
  `TauCeti.dolbeaultCohomology.conjEquiv`.
- `TauCeti.complexDeRhamCohomology.iSupIndep_hodgePiece`,
  `TauCeti.complexDeRhamCohomology.iSup_hodgePiece_eq_top`,
  `TauCeti.complexDeRhamCohomology.isHodgeDecomposition_of_ddbar`,
  `TauCeti.complexDeRhamCohomology.hodgeStructureOfIsDdbarManifold`,
  `TauCeti.complexDeRhamCohomology.sum_finrank_dolbeault_eq_complexDeRham`.
- `TauCeti.complexDeRhamCohomology.toDolbeaultZero`, `TauCeti.deRhamToDolbeaultOne`,
  `TauCeti.deRhamCohomologyOneEquivDolbeault`,
  `TauCeti.finrank_deRhamCohomology_one_eq_finrank_real_dolbeault`.
- `TauCeti.isDdbarManifold_of_subsingleton`, `TauCeti.isDdbarManifold_bool`,
  `TauCeti.not_isDdbarManifold_complex`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate TensorProduct DirectSum
  TauCeti.ComplexManifold

namespace TauCeti

/-! ### 1. Global $\partial\bar{\partial}$-manifolds and exactness equivalences -/

section DdbarManifoldClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

private theorem castForm_complex_eq_real {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ := by
  subst h; rfl

private def typeFormCast {p q k : ℕ} (hpq : p + q = k) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  ((LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq.symm).toLinearMap ∘ₗ
      (ofComplexManifold E M).typeProjection (F := ℂ) p q).codRestrict _ fun φ ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, castForm_complex_eq_real,
      (ofComplexManifold E M).mem_typeForms]
    exact ((ofComplexManifold E M).isOfType_typeProjection hpq φ).cast hpq.symm

private theorem coe_typeFormCast {p q k : ℕ} (hpq : p + q = k) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (typeFormCast (E := E) (M := M) hpq φ).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq.symm
        ((ofComplexManifold E M).typeProjection p q φ) :=
  castForm_complex_eq_real hpq.symm _

/-- Every Bott–Chern coboundary is `∂`-exact. -/
theorem BottChern.exactForms_le_delExactForms {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p q : ℕ) : BottChern.exactForms E M F p q ≤ Aeppli.delExactForms E M F p q := by
  cases p with
  | zero => simp
  | succ p =>
    cases q with
    | zero => simp
    | succ q =>
      rw [BottChern.exactForms_succ_succ, Aeppli.delExactForms_succ]
      rintro φ ⟨ψ, rfl⟩
      exact ⟨(ofComplexManifold E M).delBarType p q ψ,
        by rw [delDelBarType_def, LinearMap.comp_apply]⟩

/-- Every Bott–Chern coboundary is `∂bar`-exact (`Aeppli.delBarExactForms`). -/
theorem BottChern.exactForms_le_delBarExactForms {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (p q : ℕ) :
    BottChern.exactForms E M F p q ≤ Aeppli.delBarExactForms E M F p q := by
  rw [Aeppli.delBarExactForms_def]; exact BottChern.exactForms_le_dolbeaultExactForms p q

/-- Every `∂`-exact `(p, q)`-form is `∂`-closed. -/
theorem Aeppli.delExactForms_le_ker_delType {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p q : ℕ) :
    Aeppli.delExactForms E M F p q ≤
      LinearMap.ker ((ofComplexManifold E M).delType (F := F) p q) := by
  cases p with
  | zero => simp
  | succ p =>
    rw [Aeppli.delExactForms_succ, LinearMap.range_le_ker_iff]
    exact SmoothAlmostComplexStructure.delType_comp_delType p q

/-- Every `∂bar`-exact `(p, q)`-form is `∂bar`-closed. -/
theorem Aeppli.delBarExactForms_le_ker_delBarType {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (p q : ℕ) :
    Aeppli.delBarExactForms E M F p q ≤
      LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) p q) := by
  intro φ hφ
  rw [Aeppli.delBarExactForms_def] at hφ
  rw [LinearMap.mem_ker]
  exact Subtype.ext <| by
    rw [coe_delBarType, Submodule.coe_zero]
    exact (Dolbeault.mem_closedForms p q φ).mp (Dolbeault.exactForms_le_closedForms p q hφ)

private theorem typeFormCast_mem_aeppliExactForms {p q k : ℕ} (hpq : p + q = k)
    {η : SmoothForm 𝓘(ℝ, E) M ℂ k} (hη : η ∈ complexExactForms 𝓘(ℝ, E) M k) :
    typeFormCast (E := E) (M := M) hpq η ∈ Aeppli.exactForms E M ℂ p q := by
  cases k with
  | zero =>
    rw [complexExactForms_zero, Submodule.mem_bot] at hη
    rw [hη, map_zero]; exact zero_mem _
  | succ m =>
    rw [complexExactForms_succ, LinearMap.mem_range] at hη
    obtain ⟨β, rfl⟩ := hη
    rw [complexMextDerivₗ_apply, mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add,
      Aeppli.exactForms_def]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · cases p with
      | zero =>
        rw [Aeppli.delExactForms_zero, Submodule.mem_bot]
        exact Subtype.ext <| by rw [coe_typeFormCast, typeProjection_zero_left_del_eq_zero,
          map_zero, Submodule.coe_zero]
      | succ p =>
        rw [Aeppli.mem_delExactForms_succ]
        refine ⟨typeFormCast (by omega : p + q = m) β, Subtype.ext ?_⟩
        rw [coe_delType, coe_typeFormCast, coe_typeFormCast, del_cast, SmoothForm.cast_cast,
          typeProjection_del]
    · cases q with
      | zero =>
        rw [Aeppli.delBarExactForms_zero, Submodule.mem_bot]
        exact Subtype.ext <| by rw [coe_typeFormCast, typeProjection_zero_right_delBar_eq_zero,
          map_zero, Submodule.coe_zero]
      | succ q =>
        rw [Aeppli.mem_delBarExactForms_succ]
        refine ⟨typeFormCast (by omega : p + q = m) β, Subtype.ext ?_⟩
        rw [coe_delBarType, coe_typeFormCast, coe_typeFormCast, delBar_cast,
          typeProjection_delBar]

private theorem closedForms_inf_aeppliExactForms_eq_of_del_delBar {p q : ℕ}
    (hdel : BottChern.closedForms E M ℂ p q ⊓ Aeppli.delExactForms E M ℂ p q =
      BottChern.exactForms E M ℂ p q)
    (hbar : BottChern.closedForms E M ℂ p q ⊓ Aeppli.delBarExactForms E M ℂ p q =
      BottChern.exactForms E M ℂ p q) :
    BottChern.closedForms E M ℂ p q ⊓ Aeppli.exactForms E M ℂ p q =
      BottChern.exactForms E M ℂ p q := by
  refine le_antisymm (fun η hη ↦ ?_)
    (le_inf (BottChern.exactForms_le_closedForms p q)
      (Aeppli.bottChernExactForms_le_exactForms p q))
  rw [Submodule.mem_inf] at hη
  rcases hη with ⟨hbc, haep⟩
  rw [Aeppli.exactForms_def, Submodule.mem_sup] at haep
  obtain ⟨α, hα, β, hβ, rfl⟩ := haep
  rw [BottChern.closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hbc
  have hdel_α : (ofComplexManifold E M).delType p q α = 0 :=
    Aeppli.delExactForms_le_ker_delType p q hα
  have hbar_β : (ofComplexManifold E M).delBarType p q β = 0 :=
    Aeppli.delBarExactForms_le_ker_delBarType p q hβ
  have hdel_β : (ofComplexManifold E M).delType p q β = 0 := by
    have h1 := hbc.1; rw [map_add, hdel_α, zero_add] at h1; exact h1
  have hbar_α : (ofComplexManifold E M).delBarType p q α = 0 := by
    have h2 := hbc.2; rw [map_add, hbar_β, add_zero] at h2; exact h2
  refine add_mem ?_ ?_
  · rw [← hdel, Submodule.mem_inf, BottChern.closedForms_def, Submodule.mem_inf]
    exact ⟨⟨hdel_α, hbar_α⟩, hα⟩
  · rw [← hbar, Submodule.mem_inf, BottChern.closedForms_def, Submodule.mem_inf]
    exact ⟨⟨hdel_β, hbar_β⟩, hβ⟩

variable (E M) in
/-- A complex manifold `M` modelled on `E` satisfies the global `∂∂bar`-lemma (`IsDdbarManifold`)
if in every bidegree `(p, q)`, every `d`-closed `(p, q)`-form that is `d`-exact, `∂`-exact, or
`∂bar`-exact is already `∂∂bar`-exact. -/
class IsDdbarManifold : Prop where
  /-- Every `d`-exact Bott–Chern `(p, q)`-cocycle is `∂∂bar`-exact. -/
  closedForms_inf_complexExactForms_eq (p q : ℕ) :
    BottChern.closedForms E M ℂ p q ⊓
        (complexExactForms 𝓘(ℝ, E) M (p + q)).comap
          ((ofComplexManifold E M).typeForms (F := ℂ) p q).subtype =
      BottChern.exactForms E M ℂ p q
  /-- Every `∂`-exact Bott–Chern `(p, q)`-cocycle is `∂∂bar`-exact. -/
  closedForms_inf_delExactForms_eq (p q : ℕ) :
    BottChern.closedForms E M ℂ p q ⊓ Aeppli.delExactForms E M ℂ p q =
      BottChern.exactForms E M ℂ p q
  /-- Every `∂bar`-exact Bott–Chern `(p, q)`-cocycle is `∂∂bar`-exact. -/
  closedForms_inf_delBarExactForms_eq (p q : ℕ) :
    BottChern.closedForms E M ℂ p q ⊓ Aeppli.delBarExactForms E M ℂ p q =
      BottChern.exactForms E M ℂ p q

@[simp, grind =]
theorem isDdbarManifold_iff :
    IsDdbarManifold E M ↔
      (∀ p q : ℕ,
        BottChern.closedForms E M ℂ p q ⊓
            (complexExactForms 𝓘(ℝ, E) M (p + q)).comap
              ((ofComplexManifold E M).typeForms (F := ℂ) p q).subtype =
          BottChern.exactForms E M ℂ p q) ∧
      (∀ p q : ℕ,
        BottChern.closedForms E M ℂ p q ⊓ Aeppli.delExactForms E M ℂ p q =
          BottChern.exactForms E M ℂ p q) ∧
      (∀ p q : ℕ,
        BottChern.closedForms E M ℂ p q ⊓ Aeppli.delBarExactForms E M ℂ p q =
          BottChern.exactForms E M ℂ p q) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- On a `∂∂bar`-manifold, for every `d`-closed `(p, q)`-form, `d`-, `∂`-, `∂bar`-, and
`∂∂bar`-exactness are mutually equivalent. -/
theorem IsDdbarManifold.tfae_exact [IsDdbarManifold E M] {p q : ℕ}
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ BottChern.closedForms E M ℂ p q) :
    [φ.1 ∈ complexExactForms 𝓘(ℝ, E) M (p + q),
     φ ∈ Aeppli.delExactForms E M ℂ p q,
     φ ∈ Aeppli.delBarExactForms E M ℂ p q,
     φ ∈ BottChern.exactForms E M ℂ p q].TFAE := by
  tfae_have 1 → 4 := fun h ↦ by
    rw [← IsDdbarManifold.closedForms_inf_complexExactForms_eq (E := E) (M := M) p q]; exact ⟨hφ, h⟩
  tfae_have 2 → 4 := fun h ↦ by
    rw [← IsDdbarManifold.closedForms_inf_delExactForms_eq (E := E) (M := M) p q]; exact ⟨hφ, h⟩
  tfae_have 3 → 4 := fun h ↦ by
    rw [← IsDdbarManifold.closedForms_inf_delBarExactForms_eq (E := E) (M := M) p q]; exact ⟨hφ, h⟩
  tfae_have 4 → 1 := fun h ↦ BottChern.exactForms_toComplexExactForms p q h
  tfae_have 4 → 2 := fun h ↦ BottChern.exactForms_le_delExactForms p q h
  tfae_have 4 → 3 := fun h ↦ BottChern.exactForms_le_delBarExactForms p q h
  tfae_finish

/-- Equivalence between `IsDdbarManifold` and elementwise TFAE exactness on `d`-closed forms. -/
theorem isDdbarManifold_iff_tfae :
    IsDdbarManifold E M ↔
      ∀ (p q : ℕ) (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q),
        φ ∈ BottChern.closedForms E M ℂ p q →
          [φ.1 ∈ complexExactForms 𝓘(ℝ, E) M (p + q),
           φ ∈ Aeppli.delExactForms E M ℂ p q,
           φ ∈ Aeppli.delBarExactForms E M ℂ p q,
           φ ∈ BottChern.exactForms E M ℂ p q].TFAE := by
  refine ⟨fun _ _ _ _ hφ ↦ IsDdbarManifold.tfae_exact hφ, fun h ↦ ?_⟩
  rw [isDdbarManifold_iff]
  refine ⟨fun p q ↦ le_antisymm (fun φ hφ ↦ by
      rw [Submodule.mem_inf] at hφ; exact ((h p q φ hφ.1).out 1 4).mp hφ.2)
      (le_inf (BottChern.exactForms_le_closedForms p q)
        fun _ hφ ↦ BottChern.exactForms_toComplexExactForms p q hφ),
    fun p q ↦ le_antisymm (fun φ hφ ↦ by
      rw [Submodule.mem_inf] at hφ; exact ((h p q φ hφ.1).out 2 4).mp hφ.2)
      (le_inf (BottChern.exactForms_le_closedForms p q)
        (BottChern.exactForms_le_delExactForms p q)),
    fun p q ↦ le_antisymm (fun φ hφ ↦ by
      rw [Submodule.mem_inf] at hφ; exact ((h p q φ hφ.1).out 3 4).mp hφ.2)
      (le_inf (BottChern.exactForms_le_closedForms p q)
        (BottChern.exactForms_le_delBarExactForms p q))⟩

/-- On a `∂∂bar`-manifold, `Z^{p, q}_BC ⊓ B^{p, q}_A = B^{p, q}_BC`. -/
theorem IsDdbarManifold.closedForms_inf_aeppliExactForms_eq [IsDdbarManifold E M] (p q : ℕ) :
    BottChern.closedForms E M ℂ p q ⊓ Aeppli.exactForms E M ℂ p q =
      BottChern.exactForms E M ℂ p q :=
  closedForms_inf_aeppliExactForms_eq_of_del_delBar
    (IsDdbarManifold.closedForms_inf_delExactForms_eq p q)
    (IsDdbarManifold.closedForms_inf_delBarExactForms_eq p q)

/-- Constructor for `IsDdbarManifold` from the `∂`-exact and `∂bar`-exact equalities alone. -/
theorem IsDdbarManifold.of_delExact_delBarExact
    (hdel : ∀ p q : ℕ,
      BottChern.closedForms E M ℂ p q ⊓ Aeppli.delExactForms E M ℂ p q =
        BottChern.exactForms E M ℂ p q)
    (hbar : ∀ p q : ℕ,
      BottChern.closedForms E M ℂ p q ⊓ Aeppli.delBarExactForms E M ℂ p q =
        BottChern.exactForms E M ℂ p q) :
    IsDdbarManifold E M where
  closedForms_inf_delExactForms_eq := hdel
  closedForms_inf_delBarExactForms_eq := hbar
  closedForms_inf_complexExactForms_eq p q := by
    refine le_antisymm (fun φ hφ ↦ ?_)
      (le_inf (BottChern.exactForms_le_closedForms p q)
        fun _ h ↦ BottChern.exactForms_toComplexExactForms p q h)
    have hself : typeFormCast (E := E) (M := M) (rfl : p + q = p + q) φ.1 = φ :=
      Subtype.ext <| by
        rw [coe_typeFormCast]
        exact (((ofComplexManifold E M).mem_typeForms p q φ.1).mp φ.2).typeProjection_self
    rw [← closedForms_inf_aeppliExactForms_eq_of_del_delBar (hdel p q) (hbar p q)]
    exact ⟨hφ.1, hself ▸ typeFormCast_mem_aeppliExactForms (rfl : p + q = p + q) hφ.2⟩

/-- Adjacent `(p + 1, q)` `∂∂bar`-inclusion on a `∂∂bar`-manifold. -/
theorem IsDdbarManifold.ker_delBarType_inf_delExactForms_le [IsDdbarManifold E M] (p q : ℕ) :
    LinearMap.ker ((ofComplexManifold E M).delBarType (F := ℂ) (p + 1) q) ⊓
        Aeppli.delExactForms E M ℂ (p + 1) q ≤
      BottChern.exactForms E M ℂ (p + 1) q := by
  intro φ hφ
  rw [Submodule.mem_inf] at hφ
  rw [← IsDdbarManifold.closedForms_inf_delExactForms_eq (E := E) (M := M) (p + 1) q,
    Submodule.mem_inf, BottChern.closedForms_def, Submodule.mem_inf]
  exact ⟨⟨Aeppli.delExactForms_le_ker_delType (p + 1) q hφ.2, hφ.1⟩, hφ.2⟩

/-- Adjacent `(p, q + 1)` `∂∂bar`-inclusion on a `∂∂bar`-manifold. -/
theorem IsDdbarManifold.ker_delType_inf_delBarExactForms_le [IsDdbarManifold E M] (p q : ℕ) :
    LinearMap.ker ((ofComplexManifold E M).delType (F := ℂ) p (q + 1)) ⊓
        Aeppli.delBarExactForms E M ℂ p (q + 1) ≤
      BottChern.exactForms E M ℂ p (q + 1) := by
  intro φ hφ
  rw [Submodule.mem_inf] at hφ
  rw [← IsDdbarManifold.closedForms_inf_delBarExactForms_eq (E := E) (M := M) p (q + 1),
    Submodule.mem_inf, BottChern.closedForms_def, Submodule.mem_inf]
  exact ⟨⟨hφ.1, Aeppli.delBarExactForms_le_ker_delBarType p (q + 1) hφ.2⟩, hφ.2⟩

end DdbarManifoldClass

/-! ### 2. Comparison equivalences, Dolbeault injection, conjugation, and Hodge decomposition -/

section DdbarDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

section DdbarComparison

variable [IsDdbarManifold E M]

/-- On a `∂∂bar`-manifold, `H^{p, q}_BC(M; ℂ) ≃ₗ[ℂ] H^{p, q}_{∂bar}(M; ℂ)`. -/
def bottChernCohomology.equivDolbeault (p q : ℕ) :
    bottChernCohomology E M ℂ p q ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q :=
  equivDolbeaultOfDdbar
    (IsDdbarManifold.ker_delBarType_inf_delExactForms_le p q)
    (IsDdbarManifold.closedForms_inf_aeppliExactForms_eq p q)

@[simp]
theorem bottChernCohomology.equivDolbeault_apply (p q : ℕ) (x : bottChernCohomology E M ℂ p q) :
    equivDolbeault (E := E) (M := M) p q x = toDolbeault p q x :=
  equivDolbeaultOfDdbar_apply _ _ x

/-- On a `∂∂bar`-manifold, `H^{p, q}_{∂bar}(M; ℂ) ≃ₗ[ℂ] H^{p, q}_A(M; ℂ)`. -/
def dolbeaultCohomology.equivAeppli (p q : ℕ) :
    dolbeaultCohomology E M ℂ p q ≃ₗ[ℂ] aeppliCohomology E M ℂ p q :=
  equivAeppliOfDdbar
    (IsDdbarManifold.ker_delBarType_inf_delExactForms_le p q)
    (IsDdbarManifold.ker_delType_inf_delBarExactForms_le p q)
    (IsDdbarManifold.closedForms_inf_aeppliExactForms_eq p q)

@[simp]
theorem dolbeaultCohomology.equivAeppli_apply (p q : ℕ) (x : dolbeaultCohomology E M ℂ p q) :
    equivAeppli (E := E) (M := M) p q x = toAeppli p q x :=
  equivAeppliOfDdbar_apply _ _ _ x

/-- On a `∂∂bar`-manifold, `H^{p, q}_BC(M; ℂ) ≃ₗ[ℂ] H^{p, q}_A(M; ℂ)`. -/
def bottChernCohomology.equivAeppli (p q : ℕ) :
    bottChernCohomology E M ℂ p q ≃ₗ[ℂ] aeppliCohomology E M ℂ p q :=
  equivDolbeault p q ≪≫ₗ dolbeaultCohomology.equivAeppli p q

@[simp]
theorem bottChernCohomology.equivAeppli_apply (p q : ℕ) (x : bottChernCohomology E M ℂ p q) :
    equivAeppli (E := E) (M := M) p q x = toAeppli p q x := by
  rw [equivAeppli, LinearEquiv.trans_apply, equivDolbeault_apply,
    dolbeaultCohomology.equivAeppli_apply, ← LinearMap.comp_apply,
    dolbeaultCohomology.toAeppli_comp_toDolbeault]

/-- On a `∂∂bar`-manifold, `bottChernCohomology.toComplexDeRham p q` is injective. -/
theorem bottChernCohomology.toComplexDeRham_injective (p q : ℕ) :
    Function.Injective (bottChernCohomology.toComplexDeRham (E := E) (M := M) p q) :=
  (toComplexDeRham_injective_iff p q).mpr
    (IsDdbarManifold.closedForms_inf_complexExactForms_eq p q)

variable (E M) in
/-- On a `∂∂bar`-manifold, the canonical `ℂ`-linear injection
`ι^{p, q} : H^{p, q}_{∂bar}(M; ℂ) → H^{p + q}_dR(M; ℂ)`. -/
def dolbeaultToComplexDeRham (p q : ℕ) :
    dolbeaultCohomology E M ℂ p q →ₗ[ℂ] complexDeRhamCohomology 𝓘(ℝ, E) M (p + q) :=
  bottChernCohomology.toComplexDeRham p q ∘ₗ
    (bottChernCohomology.equivDolbeault (E := E) (M := M) p q).symm.toLinearMap

theorem dolbeaultToComplexDeRham_def (p q : ℕ) :
    dolbeaultToComplexDeRham E M p q =
      bottChernCohomology.toComplexDeRham p q ∘ₗ
        (bottChernCohomology.equivDolbeault (E := E) (M := M) p q).symm.toLinearMap := by rfl

/-- On a `∂∂bar`-manifold, `dolbeaultToComplexDeRham E M p q` is injective. -/
theorem dolbeaultToComplexDeRham_injective (p q : ℕ) :
    Function.Injective (dolbeaultToComplexDeRham E M p q) :=
  (bottChernCohomology.toComplexDeRham_injective p q).comp
    (bottChernCohomology.equivDolbeault (E := E) (M := M) p q).symm.injective

@[simp, grind =]
theorem dolbeaultToComplexDeRham_toDolbeault (p q : ℕ) (x : bottChernCohomology E M ℂ p q) :
    dolbeaultToComplexDeRham E M p q (bottChernCohomology.toDolbeault p q x) =
      bottChernCohomology.toComplexDeRham p q x := by
  rw [dolbeaultToComplexDeRham_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← bottChernCohomology.equivDolbeault_apply, LinearEquiv.symm_apply_apply]

/-- Commutative diagram `Z^{p, q}_BC → Z^{p + q}_dR` / `H^{p, q}_{∂bar} → H^{p + q}_dR`. -/
@[simp, grind =]
theorem dolbeaultToComplexDeRham_mk_of_bottChern (p q : ℕ) (φ : BottChern.closedForms E M ℂ p q) :
    dolbeaultToComplexDeRham E M p q
      (dolbeaultCohomology.mk p q
        (Submodule.inclusion (BottChern.closedForms_le_dolbeaultClosedForms p q) φ)) =
      complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) (BottChern.toComplexClosedForms p q φ) := by
  rw [← bottChernCohomology.toDolbeault_mk, dolbeaultToComplexDeRham_toDolbeault,
    bottChernCohomology.toComplexDeRham_mk]

/-- On a `∂∂bar`-manifold, every Dolbeault `(p, q)`-class lifts to a Bott–Chern cocycle. -/
theorem dolbeaultCohomology.mk_comp_bottChernInclusion_surjective (p q : ℕ) :
    Function.Surjective
      (dolbeaultCohomology.mk (E := E) (M := M) (F := ℂ) p q ∘ₗ
        Submodule.inclusion (BottChern.closedForms_le_dolbeaultClosedForms p q)) := by
  intro c
  obtain ⟨x, rfl⟩ := (bottChernCohomology.equivDolbeault (E := E) (M := M) p q).surjective c
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective p q x
  exact ⟨φ, by rw [LinearMap.comp_apply, ← bottChernCohomology.toDolbeault_mk,
    bottChernCohomology.equivDolbeault_apply]⟩

/-- The ranges of `dolbeaultToComplexDeRham` and `bottChernCohomology.toComplexDeRham` coincide. -/
theorem range_dolbeaultToComplexDeRham (p q : ℕ) :
    LinearMap.range (dolbeaultToComplexDeRham E M p q) =
      LinearMap.range (bottChernCohomology.toComplexDeRham (E := E) (M := M) p q) := by
  rw [dolbeaultToComplexDeRham_def, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- On a `∂∂bar`-manifold, the involutive `ℝ`-linear (and `ℂ`-antilinear) Dolbeault conjugation
equivalence `H^{p, q}_{∂bar}(M; ℂ) ≃ₗ[ℝ] H^{q, p}_{∂bar}(M; ℂ)`. -/
def dolbeaultCohomology.conjEquiv (p q : ℕ) :
    dolbeaultCohomology E M ℂ p q ≃ₗ[ℝ] dolbeaultCohomology E M ℂ q p :=
  ((bottChernCohomology.equivDolbeault (E := E) (M := M) p q).symm.restrictScalars ℝ) ≪≫ₗ
    bottChernCohomology.conjEquiv p q ≪≫ₗ
    (bottChernCohomology.equivDolbeault (E := E) (M := M) q p).restrictScalars ℝ

@[simp]
theorem dolbeaultCohomology.conjEquiv_toDolbeault (p q : ℕ) (x : bottChernCohomology E M ℂ p q) :
    conjEquiv (E := E) (M := M) p q (bottChernCohomology.toDolbeault p q x) =
      bottChernCohomology.toDolbeault q p (bottChernCohomology.conjEquiv p q x) := by
  rw [conjEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply,
    ← bottChernCohomology.equivDolbeault_apply, LinearEquiv.symm_apply_apply,
    bottChernCohomology.equivDolbeault_apply]

@[simp]
theorem dolbeaultCohomology.conjEquiv_symm (p q : ℕ) :
    (conjEquiv (E := E) (M := M) p q).symm = conjEquiv (E := E) (M := M) q p := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (bottChernCohomology.equivDolbeault (E := E) (M := M) q p).surjective x
  apply (conjEquiv (E := E) (M := M) p q).injective
  rw [LinearEquiv.apply_symm_apply, bottChernCohomology.equivDolbeault_apply,
    conjEquiv_toDolbeault, conjEquiv_toDolbeault, bottChernCohomology.conjEquiv_conjEquiv]

@[simp]
theorem dolbeaultCohomology.conjEquiv_conjEquiv (p q : ℕ) (x : dolbeaultCohomology E M ℂ p q) :
    conjEquiv (E := E) (M := M) q p (conjEquiv (E := E) (M := M) p q x) = x := by
  rw [← conjEquiv_symm, LinearEquiv.symm_apply_apply]

/-- Conjugate-linearity of `dolbeaultCohomology.conjEquiv` over `ℂ`. -/
theorem dolbeaultCohomology.conjEquiv_smul (p q : ℕ) (c : ℂ) (x : dolbeaultCohomology E M ℂ p q) :
    conjEquiv (E := E) (M := M) p q (c • x) = conj c • conjEquiv (E := E) (M := M) p q x := by
  obtain ⟨y, rfl⟩ := (bottChernCohomology.equivDolbeault (E := E) (M := M) p q).surjective x
  rw [bottChernCohomology.equivDolbeault_apply, ← map_smul, conjEquiv_toDolbeault,
    conjEquiv_toDolbeault, bottChernCohomology.conjEquiv_smul, map_smul]

/-- Hodge symmetry `dim_ℂ H^{p, q}_{∂bar}(M; ℂ) = dim_ℂ H^{q, p}_{∂bar}(M; ℂ)`. -/
theorem dolbeaultCohomology.finrank_symm (p q : ℕ) :
    Module.finrank ℂ (dolbeaultCohomology E M ℂ p q) =
      Module.finrank ℂ (dolbeaultCohomology E M ℂ q p) := by
  rw [← (bottChernCohomology.equivDolbeault (E := E) (M := M) p q).finrank_eq,
    ← (bottChernCohomology.equivDolbeault (E := E) (M := M) q p).finrank_eq]
  exact bottChernCohomology.finrank_symm p q

end DdbarComparison

namespace complexDeRhamCohomology

private theorem castEquiv_rfl {k : ℕ} (x : complexDeRhamCohomology 𝓘(ℝ, E) M k) :
    castEquiv (E := E) (M := M) rfl x = x := by
  obtain ⟨φ, rfl⟩ := mk_surjective 𝓘(ℝ, E) k x; rw [castEquiv_mk]; rfl

private theorem hodgePiece_eq_bot_of_not_mem {k : ℕ} {p : ℤ} (hp : ¬ (0 ≤ p ∧ p ≤ k)) :
    hodgePiece E M k p = ⊥ := by
  rcases lt_or_ge p 0 with hlt | hge
  · exact hodgePiece_of_neg hlt
  · exact hodgePiece_of_gt (by omega)

private theorem conjugation_castEquiv_toComplexDeRham {p q k : ℕ} (hpq : p + q = k)
    (hqp : q + p = k) (x : bottChernCohomology E M ℂ p q) :
    (conjugation 𝓘(ℝ, E) M k).toEquiv (castEquiv hpq (bottChernCohomology.toComplexDeRham p q x)) =
      castEquiv hqp
        (bottChernCohomology.toComplexDeRham q p (bottChernCohomology.conjEquiv p q x)) := by
  subst hpq
  rw [castEquiv_rfl, show hqp = Nat.add_comm q p from Subsingleton.elim _ _]
  exact conjugation_toComplexDeRham p q x

/-- For `p + q = k`, `hodgePiece E M k p` is the range of `castEquiv hpq ∘ ι^{p, q}`. -/
theorem hodgePiece_nat_eq_range_dolbeault [IsDdbarManifold E M] {p q k : ℕ} (hpq : p + q = k) :
    hodgePiece E M k p =
      LinearMap.range ((castEquiv hpq).toLinearMap ∘ₗ dolbeaultToComplexDeRham E M p q) := by
  rw [hodgePiece_nat hpq, ← range_dolbeaultToComplexDeRham, LinearMap.range_comp]

/-- For `p + q = k`, `dim_ℂ H^{p, q}(M) = dim_ℂ H^{p, q}_{∂bar}(M; ℂ)`. -/
theorem finrank_hodgePiece_nat [IsDdbarManifold E M] {p q k : ℕ} (hpq : p + q = k) :
    Module.finrank ℂ (hodgePiece E M k p) = Module.finrank ℂ (dolbeaultCohomology E M ℂ p q) := by
  rw [hodgePiece_nat_eq_range_dolbeault hpq]
  exact (LinearEquiv.ofInjective ((castEquiv hpq).toLinearMap ∘ₗ dolbeaultToComplexDeRham E M p q)
    ((castEquiv hpq).injective.comp (dolbeaultToComplexDeRham_injective p q))).finrank_eq.symm

/-- Conjugation maps `hodgePiece E M k p` onto `hodgePiece E M k (k - p)`. -/
theorem map_conjugation_hodgePiece (k : ℕ) (p : ℤ) :
    (hodgePiece E M k p).map (conjugation 𝓘(ℝ, E) M k).toEquiv.toLinearMap =
      hodgePiece E M k ((k : ℤ) - p) := by
  by_cases hp : 0 ≤ p ∧ p ≤ k
  · obtain ⟨p₀, hp₀⟩ := Int.eq_ofNat_of_zero_le hp.1
    have hpq : p₀ + (k - p₀) = k := Nat.add_sub_of_le (by omega)
    have hqp : (k - p₀) + p₀ = k := Nat.add_comm p₀ (k - p₀) ▸ hpq
    rw [show (k : ℤ) - p = ↑(k - p₀) by omega, hp₀, hodgePiece_nat hpq, hodgePiece_nat hqp]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap, conjugation_castEquiv_toComplexDeRham hpq hqp x]
      exact ⟨_, ⟨bottChernCohomology.conjEquiv p₀ (k - p₀) x, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨castEquiv hpq (bottChernCohomology.toComplexDeRham p₀ (k - p₀)
          (bottChernCohomology.conjEquiv (k - p₀) p₀ y)),
        ⟨_, ⟨bottChernCohomology.conjEquiv (k - p₀) p₀ y, rfl⟩, rfl⟩, ?_⟩
      simp only [LinearEquiv.coe_toLinearMap, conjugation_castEquiv_toComplexDeRham hpq hqp,
        bottChernCohomology.conjEquiv_conjEquiv]
  · rw [hodgePiece_eq_bot_of_not_mem hp, hodgePiece_eq_bot_of_not_mem (by omega), Submodule.map_bot]

private def castClosedForm {a b k : ℕ} (hab : a + b = k) :
    BottChern.closedForms E M ℂ a b →ₗ[ℂ] complexClosedForms 𝓘(ℝ, E) M k where
  toFun α := ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hab α.1.1, by
    subst hab
    exact (mem_complexClosedForms 𝓘(ℝ, E) _).mpr
      ((BottChern.mem_closedForms_iff_mextDerivₗ_eq_zero a b α.1).mp α.2)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (by subst hab; rfl)

private theorem mk_castClosedForm {a b k : ℕ} (hab : a + b = k)
    (α : BottChern.closedForms E M ℂ a b) :
    castEquiv hab (bottChernCohomology.toComplexDeRham a b (bottChernCohomology.mk a b α)) =
      mk 𝓘(ℝ, E) k (castClosedForm hab α) := by
  subst hab
  rw [castEquiv_rfl, bottChernCohomology.toComplexDeRham_mk]
  exact congrArg (mk 𝓘(ℝ, E) _) (Subtype.ext <| by rw [BottChern.coe_toComplexClosedForms]; rfl)

/-- On a `∂∂bar`-manifold, the sum of the Hodge pieces `hodgePiece E M k p` (`p : ℤ`) is direct. -/
theorem iSupIndep_hodgePiece [IsDdbarManifold E M] (k : ℕ) :
    iSupIndep (hodgePiece E M k) := by
  classical
  intro p
  by_cases hp : 0 ≤ p ∧ p ≤ k
  · obtain ⟨p₀, rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
    set q₀ := k - p₀
    have hpq₀ : p₀ + q₀ = k := Nat.add_sub_of_le (by omega)
    rw [Submodule.disjoint_def]
    intro c hc₁ hc₂
    let Fset : Finset (ℕ × ℕ) := (Finset.antidiagonal k).filter (fun pq ↦ pq.1 ≠ p₀)
    have hc₂' : c ∈ ⨆ pq : Fset, hodgePiece E M k pq.1.1 := by
      have hle : (⨆ r : ℤ, ⨆ (_ : r ≠ (p₀ : ℤ)), hodgePiece E M k r) ≤
          ⨆ pq : Fset, hodgePiece E M k pq.1.1 := iSup₂_le fun r hr ↦ by
        by_cases hr' : 0 ≤ r ∧ r ≤ k
        · obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le hr'.1
          exact le_iSup_of_le ⟨(r₀, k - r₀), Finset.mem_filter.mpr
            ⟨Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (by omega)),
              fun heq ↦ hr (congrArg Nat.cast heq)⟩⟩ le_rfl
        · rw [hodgePiece_eq_bot_of_not_mem hr']; exact bot_le
      exact hle hc₂
    rw [hodgePiece_nat hpq₀] at hc₁
    obtain ⟨_, ⟨x₀, rfl⟩, rfl⟩ := hc₁
    obtain ⟨φ₀, rfl⟩ := bottChernCohomology.mk_surjective p₀ q₀ x₀
    have hexists : ∃ ψ : (pq : Fset) → BottChern.closedForms E M ℂ pq.1.1 pq.1.2,
        castEquiv hpq₀
          (bottChernCohomology.toComplexDeRham p₀ q₀ (bottChernCohomology.mk p₀ q₀ φ₀)) =
          mk 𝓘(ℝ, E) k (∑ pq : Fset,
            castClosedForm (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq)) := by
      refine Submodule.iSup_induction (fun pq : Fset ↦ hodgePiece E M k pq.1.1)
        (motive := fun d ↦ ∃ ψ : (pq : Fset) → BottChern.closedForms E M ℂ pq.1.1 pq.1.2,
          d = mk 𝓘(ℝ, E) k (∑ pq : Fset,
            castClosedForm (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq)))
        hc₂' ?_ ⟨0, by simp⟩ ?_
      · rintro pq y hy
        have hpq_eq := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1
        rw [hodgePiece_nat hpq_eq] at hy
        obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hy
        obtain ⟨α, rfl⟩ := bottChernCohomology.mk_surjective pq.1.1 pq.1.2 z
        refine ⟨Pi.single pq α, ?_⟩
        rw [LinearEquiv.coe_toLinearMap, mk_castClosedForm hpq_eq α, Fintype.sum_eq_single pq]
        · simp
        · intro pq' hpq'; simp [Pi.single_eq_of_ne hpq']
      · rintro _ _ ⟨ψ₁, rfl⟩ ⟨ψ₂, rfl⟩
        refine ⟨ψ₁ + ψ₂, ?_⟩
        rw [← map_add, ← Finset.sum_add_distrib]
        exact congrArg (mk 𝓘(ℝ, E) k) (Finset.sum_congr rfl fun pq _ ↦ by simp [map_add])
    obtain ⟨ψ, hψ⟩ := hexists
    rw [mk_castClosedForm hpq₀ φ₀, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff] at hψ
    set η : SmoothForm 𝓘(ℝ, E) M ℂ k := (castClosedForm hpq₀ φ₀ -
      ∑ pq : Fset,
        castClosedForm (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq)).1
    have hproj : typeFormCast (E := E) (M := M) hpq₀ η = φ₀.1 := by
      apply Subtype.ext
      rw [coe_typeFormCast]
      simp only [η, Submodule.coe_sub, Submodule.coe_sum, map_sub, map_sum, castClosedForm,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hself := ((((ofComplexManifold E M).mem_typeForms p₀ q₀ _).mp
        φ₀.1.2).cast hpq₀).typeProjection_self
      have hother : ∑ pq : Fset, (ofComplexManifold E M).typeProjection p₀ q₀
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
            (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq).1.1) = 0 :=
        Finset.sum_eq_zero fun pq _ ↦
          ((((ofComplexManifold E M).mem_typeForms pq.1.1 pq.1.2 _).mp (ψ pq).1.2).cast
            (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1)).typeProjection_of_ne
            (fun h ↦ (Finset.mem_filter.mp pq.2).2 (Prod.mk.inj h).1.symm)
      rw [hself, ← map_sum, hother, map_zero, sub_zero, SmoothForm.cast_cast]; rfl
    have hφ₀_exact : φ₀.1 ∈ BottChern.exactForms E M ℂ p₀ q₀ := by
      rw [← IsDdbarManifold.closedForms_inf_aeppliExactForms_eq (E := E) (M := M) p₀ q₀]
      exact ⟨φ₀.2, hproj ▸ typeFormCast_mem_aeppliExactForms hpq₀ hψ⟩
    rw [(bottChernCohomology.mk_eq_zero_iff p₀ q₀ φ₀).mpr hφ₀_exact, map_zero, map_zero]
  · rw [hodgePiece_eq_bot_of_not_mem hp]; exact disjoint_bot_left

private theorem mk_castClosedForm_mem_iSup_hodgePiece {a b k : ℕ} (hab : a + b = k)
    (α : BottChern.closedForms E M ℂ a b) :
    mk 𝓘(ℝ, E) k (castClosedForm hab α) ∈ ⨆ p : ℤ, hodgePiece E M k p := by
  rw [← mk_castClosedForm hab α]
  refine Submodule.mem_iSup_of_mem (a : ℤ) ?_
  rw [hodgePiece_nat hab]
  exact ⟨_, ⟨bottChernCohomology.mk a b α, rfl⟩, rfl⟩

private theorem cast_mextDerivₗ_mem_complexExactForms {n k : ℕ} (h : n + 1 = k)
    (β : SmoothForm 𝓘(ℝ, E) M ℂ n) :
    LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h
      (mextDerivₗ 𝓘(ℝ, E) n β) ∈ complexExactForms 𝓘(ℝ, E) M k := by
  subst h
  rw [complexExactForms_succ, LinearMap.mem_range]
  exact ⟨β, by simp [complexMextDerivₗ_apply]⟩

private theorem castClosedForm_add_delType_coe {m' q k : ℕ}
    (hmq : m' + 1 + q = k) (hmq_d : m' + q + 1 = k)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) m' q) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq
        (typeFormCast (E := E) (M := M) hmq φ +
          (ofComplexManifold E M).delType m' q β).1 =
      (ofComplexManifold E M).typeProjection (m' + 1) q φ +
        LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
          ((ofComplexManifold E M).del β.1) := by
  rw [Submodule.coe_add, map_add, coe_typeFormCast, coe_delType, SmoothForm.cast_cast,
    SmoothForm.cast_cast]
  rfl

private theorem typeProjection_succ_step_eq_zero {m' q k : ℕ}
    (hmq : m' + 1 + q = k) (hmq_d : m' + q + 1 = k)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) m' q)
    (hφ : ∀ p r : ℕ, p + r = k → m' + 2 ≤ p →
      (ofComplexManifold E M).typeProjection p r φ = 0) :
    ∀ p r : ℕ, p + r = k → m' + 1 ≤ p →
      (ofComplexManifold E M).typeProjection p r
        (φ + LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
          (mextDerivₗ 𝓘(ℝ, E) (m' + q) β.1) -
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq
            (typeFormCast (E := E) (M := M) hmq φ +
              (ofComplexManifold E M).delType m' q β).1) = 0 := by
  have hβ_type : β.1.IsOfType (ofComplexManifold E M) m' q :=
    ((ofComplexManifold E M).mem_typeForms m' q _).mp β.2
  have hdelβ_type :
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
        ((ofComplexManifold E M).del β.1)).IsOfType (ofComplexManifold E M) (m' + 1) q :=
    hβ_type.del.cast hmq_d
  have hdelBarβ_type :
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
        ((ofComplexManifold E M).delBar β.1)).IsOfType (ofComplexManifold E M) m' (q + 1) :=
    hβ_type.delBar.cast hmq_d
  have hdβ_split :
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
        (mextDerivₗ 𝓘(ℝ, E) (m' + q) β.1) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
        ((ofComplexManifold E M).del β.1) +
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
        ((ofComplexManifold E M).delBar β.1) := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add]
  have hα₀'_val := castClosedForm_add_delType_coe hmq hmq_d φ β
  have hα₀'_type :
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq
        (typeFormCast (E := E) (M := M) hmq φ +
          (ofComplexManifold E M).delType m' q β).1).IsOfType
        (ofComplexManifold E M) (m' + 1) q := by
    rw [hα₀'_val]
    exact ((ofComplexManifold E M).isOfType_typeProjection hmq φ).add hdelβ_type
  intro p r hpr hmp
  rw [map_sub, map_add, hdβ_split, map_add]
  rcases eq_or_lt_of_le hmp with rfl | hlt
  · have hrq : r = q := by omega
    rw [hrq, hdelβ_type.typeProjection_self,
      hdelBarβ_type.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega),
      add_zero, hα₀'_type.typeProjection_self, hα₀'_val, sub_self]
  · rw [hφ p r hpr (by omega),
      hdelβ_type.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega),
      hdelBarβ_type.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega),
      hα₀'_type.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega),
      zero_add, add_zero, sub_zero]

private theorem iSup_hodgePiece_eq_top_aux [IsDdbarManifold E M] (k : ℕ) :
    ∀ m : ℕ, ∀ φ : complexClosedForms 𝓘(ℝ, E) M k,
      (∀ p q : ℕ, p + q = k → m ≤ p → (ofComplexManifold E M).typeProjection p q φ.1 = 0) →
        mk 𝓘(ℝ, E) k φ ∈ ⨆ p : ℤ, hodgePiece E M k p := by
  intro m
  induction m with
  | zero =>
    intro φ hφ
    have hφ0 : φ = 0 := Subtype.ext <| by
      rw [Submodule.coe_zero, ← (ofComplexManifold E M).sum_typeProjection φ.1]
      exact Finset.sum_eq_zero fun pq hpq ↦
        hφ pq.1 pq.2 (Finset.mem_antidiagonal.mp hpq) (Nat.zero_le _)
    rw [hφ0, map_zero]
    exact zero_mem _
  | succ m ih =>
    intro φ hφ
    by_cases hmk : m ≤ k
    · obtain ⟨q, hmq⟩ : ∃ q, m + q = k := ⟨k - m, Nat.add_sub_of_le hmk⟩
      let α₀ : (ofComplexManifold E M).typeForms (F := ℂ) m q :=
        typeFormCast (E := E) (M := M) hmq φ.1
      have hdel_proj :
          (ofComplexManifold E M).del ((ofComplexManifold E M).typeProjection m q φ.1) = 0 := by
        have hd : (ofComplexManifold E M).del φ.1 + (ofComplexManifold E M).delBar φ.1 = 0 := by
          rw [← mextDerivₗ_eq_del_add_delBar_ofComplexManifold]
          exact (mem_complexClosedForms 𝓘(ℝ, E) φ.1).mp φ.2
        have hproj := congrArg ((ofComplexManifold E M).typeProjection (m + 1) q) hd
        rw [map_add, map_zero, typeProjection_del] at hproj
        have hbar_zero :
            (ofComplexManifold E M).typeProjection (m + 1) q
              ((ofComplexManifold E M).delBar φ.1) = 0 := by
          cases q with
          | zero =>
            exact (ofComplexManifold E M).typeProjection_zero_right_delBar_eq_zero (m + 1) φ.1
          | succ q' =>
            rw [typeProjection_delBar, hφ (m + 1) q' (by omega) le_rfl, map_zero]
        rwa [hbar_zero, add_zero] at hproj
      have hdel_α₀_val : (ofComplexManifold E M).del α₀.1 = 0 := by
        rw [coe_typeFormCast, del_cast, hdel_proj, map_zero]
      have hdel_α₀ : (ofComplexManifold E M).delType m q α₀ = 0 :=
        Subtype.ext <| by rw [coe_delType, hdel_α₀_val, map_zero, Submodule.coe_zero]
      let γ := (ofComplexManifold E M).delBarType m q α₀
      have hγ_bc : γ ∈ BottChern.closedForms E M ℂ m (q + 1) := by
        rw [BottChern.closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
        refine ⟨Subtype.ext ?_, ?_⟩
        · have hneg : (ofComplexManifold E M).del ((ofComplexManifold E M).delBar α₀.1) =
              -(ofComplexManifold E M).delBar ((ofComplexManifold E M).del α₀.1) := by
            rw [delBar_del_ofComplexManifold, _root_.neg_neg]
          rw [coe_delType, coe_delBarType, hneg, hdel_α₀_val, map_zero, neg_zero, map_zero,
            Submodule.coe_zero]
        · exact LinearMap.congr_fun
            (delBarType_comp_delBarType (E := E) (M := M) (F := ℂ) m q) α₀
      have hγ_exact : γ ∈ BottChern.exactForms E M ℂ m (q + 1) := by
        rw [← IsDdbarManifold.closedForms_inf_delBarExactForms_eq (E := E) (M := M) m (q + 1),
          Submodule.mem_inf]
        exact ⟨hγ_bc, (Aeppli.mem_delBarExactForms_succ m q γ).mpr ⟨α₀, rfl⟩⟩
      cases m with
      | zero =>
        rw [BottChern.exactForms_zero_left, Submodule.mem_bot] at hγ_exact
        have hα₀_bc : α₀ ∈ BottChern.closedForms E M ℂ 0 q := by
          rw [BottChern.closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
          exact ⟨hdel_α₀, hγ_exact⟩
        have hφ_eq : φ = castClosedForm hmq ⟨α₀, hα₀_bc⟩ := Subtype.ext <| by
          change φ.1 = LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq α₀.1
          rw [coe_typeFormCast, SmoothForm.cast_cast]
          conv_lhs => rw [← (ofComplexManifold E M).sum_typeProjection φ.1]
          rw [Finset.sum_eq_single (0, q)]
          · rfl
          · intro pq hpq hne
            have hsum := Finset.mem_antidiagonal.mp hpq
            exact hφ pq.1 pq.2 hsum (by
              by_contra hlt
              exact hne (Prod.ext (by omega) (by omega)))
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hmq) hnot
        rw [hφ_eq]
        exact mk_castClosedForm_mem_iSup_hodgePiece hmq ⟨α₀, hα₀_bc⟩
      | succ m' =>
        rw [BottChern.mem_exactForms_succ_succ] at hγ_exact
        obtain ⟨β, hβ⟩ := hγ_exact
        let α₀' : (ofComplexManifold E M).typeForms (F := ℂ) (m' + 1) q :=
          α₀ + (ofComplexManifold E M).delType m' q β
        have hα₀'_bc : α₀' ∈ BottChern.closedForms E M ℂ (m' + 1) q := by
          rw [BottChern.closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
          refine ⟨?_, Subtype.ext ?_⟩
          · rw [map_add, hdel_α₀, zero_add]
            exact LinearMap.congr_fun
              (delType_comp_delType (E := E) (M := M) (F := ℂ) m' q) β
          · rw [map_add, Submodule.coe_add, Submodule.coe_zero]
            have h1 : ((ofComplexManifold E M).delBarType (m' + 1) q α₀).1 =
                -LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
                  (by omega : m' + q + 1 + 1 = m' + 1 + (q + 1))
                  ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del β.1)) := by
              change γ.1 = _
              rw [← hβ, coe_delDelBarType_eq_neg_delBar_del]
            have h2 : ((ofComplexManifold E M).delBarType (m' + 1) q
                ((ofComplexManifold E M).delType m' q β)).1 =
                LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
                  (by omega : m' + q + 1 + 1 = m' + 1 + (q + 1))
                  ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del β.1)) := by
              rw [coe_delBarType, coe_delType, delBar_cast]
            rw [h1, h2, neg_add_cancel]
        have hmq_d : m' + q + 1 = k := by omega
        have hη_exact :
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
              (mextDerivₗ 𝓘(ℝ, E) (m' + q) β.1) ∈ complexExactForms 𝓘(ℝ, E) M k :=
          cast_mextDerivₗ_mem_complexExactForms hmq_d β.1
        let dβ : complexClosedForms 𝓘(ℝ, E) M k :=
          ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hmq_d
            (mextDerivₗ 𝓘(ℝ, E) (m' + q) β.1),
            complexExactForms_le_complexClosedForms 𝓘(ℝ, E) k hη_exact⟩
        have hdβ_mk : mk 𝓘(ℝ, E) k dβ = 0 := (mk_eq_zero_iff 𝓘(ℝ, E) k dβ).mpr hη_exact
        let α₀'_closed : complexClosedForms 𝓘(ℝ, E) M k := castClosedForm hmq ⟨α₀', hα₀'_bc⟩
        let φ_next : complexClosedForms 𝓘(ℝ, E) M k := φ + dβ - α₀'_closed
        have hmk_eq : mk 𝓘(ℝ, E) k φ = mk 𝓘(ℝ, E) k φ_next + mk 𝓘(ℝ, E) k α₀'_closed := by
          simp [φ_next, hdβ_mk]
        have hφ_next : ∀ p r : ℕ, p + r = k → m' + 1 ≤ p →
            (ofComplexManifold E M).typeProjection p r φ_next.1 = 0 :=
          typeProjection_succ_step_eq_zero hmq hmq_d φ.1 β hφ
        rw [hmk_eq]
        exact add_mem (ih φ_next hφ_next) (mk_castClosedForm_mem_iSup_hodgePiece hmq ⟨α₀', hα₀'_bc⟩)
    · exact ih φ (fun p q hpq hmp ↦ by omega)

/-- On any `∂∂bar`-manifold, the Hodge pieces `hodgePiece E M k p` (`p : ℤ`) unconditionally span
`H^k_dR(M; ℂ)` (Deligne–Griffiths–Morgan–Sullivan [5.21]). -/
theorem iSup_hodgePiece_eq_top [IsDdbarManifold E M] (k : ℕ) :
    ⨆ p : ℤ, hodgePiece E M k p = ⊤ := by
  rw [eq_top_iff]
  intro c _
  obtain ⟨φ, rfl⟩ := mk_surjective 𝓘(ℝ, E) k c
  exact iSup_hodgePiece_eq_top_aux k (k + 1) φ (fun p q hpq hm ↦ by omega)

/-- Unconditional weight-`k` Hodge decomposition on `H^k_dR(M; ℂ)` for any `∂∂bar`-manifold. -/
theorem isHodgeDecomposition_of_ddbar [IsDdbarManifold E M] (k : ℕ) :
    Hodge.IsHodgeDecomposition (conjugation 𝓘(ℝ, E) M k) k (hodgePiece E M k) where
  exists_forall_lt_eq_bot := ⟨0, fun _ hp ↦ hodgePiece_of_neg hp⟩
  map_conj := map_conjugation_hodgePiece k
  isInternal :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_hodgePiece k) (iSup_hodgePiece_eq_top k)

/-- Unconditional effective pure weight-`k` Hodge structure on `H^k_dR(M; ℂ)` for any
`∂∂bar`-manifold. -/
def hodgeStructureOfIsDdbarManifold [IsDdbarManifold E M] (k : ℕ) :
    Hodge.HodgeStructureOn (complexDeRhamCohomology 𝓘(ℝ, E) M k) (conjugation 𝓘(ℝ, E) M k) k :=
  Hodge.HodgeStructureOn.ofDecomposition (isHodgeDecomposition_of_ddbar k)

@[simp]
theorem hodgeStructureOfIsDdbarManifold_piece [IsDdbarManifold E M] (k : ℕ) (p : ℤ) :
    (hodgeStructureOfIsDdbarManifold (E := E) (M := M) k).piece p = hodgePiece E M k p :=
  Hodge.HodgeStructureOn.ofDecomposition_piece _ p

/-- The pure weight-`k` Hodge structure `hodgeStructureOfIsDdbarManifold` is effective. -/
theorem isEffective_hodgeStructureOfIsDdbarManifold [IsDdbarManifold E M] (k : ℕ) :
    (hodgeStructureOfIsDdbarManifold (E := E) (M := M) k).IsEffective :=
  (Hodge.HodgeStructureOn.ofDecomposition_isEffective_iff _).mpr fun _ hp ↦ hodgePiece_of_neg hp

/-- On a `∂∂bar`-manifold with finite-dimensional `H^k_dR(M; ℂ)`, the Dolbeault Hodge numbers sum
to the Betti number `dim_ℂ H^k_dR(M; ℂ)`. -/
theorem sum_finrank_dolbeault_eq_complexDeRham [IsDdbarManifold E M] (k : ℕ)
    [FiniteDimensional ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k)] :
    ∑ pq ∈ Finset.antidiagonal k, Module.finrank ℂ (dolbeaultCohomology E M ℂ pq.1 pq.2) =
      Module.finrank ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) := by
  classical
  have hsup_eq : (⨆ p : ℤ, hodgePiece E M k p) =
      ⨆ pq : Finset.antidiagonal k, hodgePiece E M k pq.1.1 := by
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun pq ↦ le_iSup _ (pq.1.1 : ℤ))
    by_cases hp : 0 ≤ p ∧ p ≤ k
    · obtain ⟨p₀, rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
      exact le_iSup_of_le ⟨(p₀, k - p₀), Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (by omega))⟩
        le_rfl
    · rw [hodgePiece_eq_bot_of_not_mem hp]; exact bot_le
  have hindep_anti : iSupIndep (fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.1.1) :=
    (iSupIndep_hodgePiece (E := E) (M := M) k).comp fun a b hab ↦ Subtype.ext <|
      Prod.ext (Int.ofNat.inj hab) (by
        have ha := Finset.mem_antidiagonal.mp a.2
        have hb := Finset.mem_antidiagonal.mp b.2
        have := Int.ofNat.inj hab; omega)
  have hrange : LinearMap.range
      (DirectSum.coeLinearMap (fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.1.1)) =
      ⨆ pq : Finset.antidiagonal k, hodgePiece E M k pq.1.1 := by
    refine le_antisymm ?_ (iSup_le fun pq x hx ↦
      ⟨DirectSum.of (fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.1.1) pq ⟨x, hx⟩, by simp⟩)
    rintro _ ⟨f, rfl⟩
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum]
    exact Submodule.sum_mem _ fun pq _ ↦ Submodule.mem_iSup_of_mem pq (f pq).2
  have hequiv : (⨁ pq : Finset.antidiagonal k, hodgePiece E M k pq.1.1) ≃ₗ[ℂ]
      complexDeRhamCohomology 𝓘(ℝ, E) M k :=
    ((LinearEquiv.ofInjective
        (DirectSum.coeLinearMap (fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.1.1))
        hindep_anti.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (hrange.trans (hsup_eq.symm.trans (iSup_hodgePiece_eq_top k))))).trans
      Submodule.topEquiv
  rw [← hequiv.finrank_eq, Module.finrank_directSum,
    ← Finset.sum_coe_sort (Finset.antidiagonal k)]
  exact Finset.sum_congr rfl fun pq _ ↦
    (finrank_hodgePiece_nat (Finset.mem_antidiagonal.mp pq.2)).symm

end complexDeRhamCohomology

end DdbarDecomposition

/-! ### 3. The $(0, k)$-projection on complex de Rham cohomology -/

section ToDolbeaultZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

namespace complexDeRhamCohomology

/-- Restriction of the `(0, k)`-projection from `d`-closed `k`-forms to `∂bar`-closed
`(0, k)`-forms. -/
def closedFormsToDolbeaultZero (k : ℕ) :
    complexClosedForms 𝓘(ℝ, E) M k →ₗ[ℂ] Dolbeault.closedForms E M ℂ 0 k where
  toFun φ :=
    ⟨⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.zero_add k).symm
        ((ofComplexManifold E M).typeProjection 0 k φ.1),
      ((ofComplexManifold E M).mem_typeForms 0 k _).mpr
        (((ofComplexManifold E M).isOfType_typeProjection (Nat.zero_add k) φ.1).cast _)⟩, by
      rw [Dolbeault.mem_closedForms, delBar_cast]
      have hd : (ofComplexManifold E M).del φ.1 + (ofComplexManifold E M).delBar φ.1 = 0 := by
        rw [← mextDerivₗ_eq_del_add_delBar_ofComplexManifold]
        exact (mem_complexClosedForms 𝓘(ℝ, E) φ.1).mp φ.2
      have hproj := congrArg ((ofComplexManifold E M).typeProjection 0 (k + 1)) hd
      rw [map_add, map_zero, typeProjection_zero_left_del_eq_zero, typeProjection_delBar, zero_add]
        at hproj
      rw [hproj, map_zero]⟩
  map_add' φ ψ := Subtype.ext <| Subtype.ext <| by simp [map_add]
  map_smul' c φ := Subtype.ext <| Subtype.ext <| by
    change LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.zero_add k).symm
      ((ofComplexManifold E M).typeProjection 0 k (c • φ.1)) = _
    rw [map_smul, ← castForm_complex_eq_real, map_smul, castForm_complex_eq_real]; rfl

@[simp]
theorem coe_closedFormsToDolbeaultZero (k : ℕ) (φ : complexClosedForms 𝓘(ℝ, E) M k) :
    (closedFormsToDolbeaultZero (E := E) (M := M) k φ).1.1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.zero_add k).symm
        ((ofComplexManifold E M).typeProjection 0 k φ.1) := by rfl

/-- `closedFormsToDolbeaultZero` sends `d`-exact `k`-forms to `∂bar`-exact `(0, k)`-forms. -/
theorem closedFormsToDolbeaultZero_mem_exactForms (k : ℕ) (φ : complexClosedForms 𝓘(ℝ, E) M k)
    (hφ : φ.1 ∈ complexExactForms 𝓘(ℝ, E) M k) :
    (closedFormsToDolbeaultZero (E := E) (M := M) k φ).1 ∈ Dolbeault.exactForms E M ℂ 0 k := by
  have haep := typeFormCast_mem_aeppliExactForms (E := E) (M := M) (Nat.zero_add k) hφ
  rw [Aeppli.exactForms_def, Aeppli.delExactForms_zero, bot_sup_eq, Aeppli.delBarExactForms_def]
    at haep
  have heq : (closedFormsToDolbeaultZero (E := E) (M := M) k φ).1 =
      typeFormCast (E := E) (M := M) (Nat.zero_add k) φ.1 :=
    Subtype.ext (coe_typeFormCast (Nat.zero_add k) φ.1).symm
  exact heq.symm ▸ haep

variable (E M) in
/-- Canonical `ℂ`-linear map `H^k_dR(M; ℂ) → H^{0, k}_{∂bar}(M; ℂ)` induced by `Π^{0, k}`. -/
def toDolbeaultZero (k : ℕ) :
    complexDeRhamCohomology 𝓘(ℝ, E) M k →ₗ[ℂ] dolbeaultCohomology E M ℂ 0 k :=
  LinearMap.liftOfSurjective (R := ℂ)
    (M := complexClosedForms 𝓘(ℝ, E) M k)
    (M₂ := complexDeRhamCohomology 𝓘(ℝ, E) M k)
    (M₃ := dolbeaultCohomology E M ℂ 0 k)
    (f := mk 𝓘(ℝ, E) (M := M) k) (mk_surjective 𝓘(ℝ, E) k)
    ⟨dolbeaultCohomology.mk 0 k ∘ₗ closedFormsToDolbeaultZero k, fun φ hφ ↦ by
      rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, dolbeaultCohomology.mk_eq_zero_iff]
      exact closedFormsToDolbeaultZero_mem_exactForms k φ hφ⟩

@[simp, grind =]
theorem toDolbeaultZero_mk (k : ℕ) (φ : complexClosedForms 𝓘(ℝ, E) M k) :
    toDolbeaultZero E M k (mk 𝓘(ℝ, E) k φ) =
      dolbeaultCohomology.mk 0 k (closedFormsToDolbeaultZero k φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- `toDolbeaultZero k` annihilates the de Rham image of every Bott–Chern `(p, q)`-class with
`p > 0`. -/
theorem toDolbeaultZero_castEquiv_toComplexDeRham_of_pos {p q k : ℕ} (hp : 0 < p)
    (hpq : p + q = k) (x : bottChernCohomology E M ℂ p q) :
    toDolbeaultZero E M k (castEquiv hpq (bottChernCohomology.toComplexDeRham p q x)) = 0 := by
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective p q x
  rw [bottChernCohomology.toComplexDeRham_mk, castEquiv_mk, toDolbeaultZero_mk]
  have h0 : closedFormsToDolbeaultZero (E := E) (M := M) k
      ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq
        (BottChern.toComplexClosedForms p q φ).1,
        by subst hpq; exact (BottChern.toComplexClosedForms p q φ).2⟩ = 0 := by
    apply Subtype.ext; apply Subtype.ext
    rw [coe_closedFormsToDolbeaultZero]
    dsimp only
    rw [BottChern.coe_toComplexClosedForms]
    have htype := (((ofComplexManifold E M).mem_typeForms p q _).mp φ.1.2).cast hpq
    rw [htype.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega), map_zero]; rfl
  rw [h0, map_zero]

/-- On `p = 0`, `toDolbeaultZero k` recovers `bottChernCohomology.toDolbeault 0 k`. -/
theorem toDolbeaultZero_castEquiv_toComplexDeRham_zero (k : ℕ)
    (x : bottChernCohomology E M ℂ 0 k) :
    toDolbeaultZero E M k
        (castEquiv (Nat.zero_add k) (bottChernCohomology.toComplexDeRham 0 k x)) =
      bottChernCohomology.toDolbeault 0 k x := by
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective 0 k x
  rw [bottChernCohomology.toComplexDeRham_mk, castEquiv_mk, toDolbeaultZero_mk,
    bottChernCohomology.toDolbeault_mk]
  refine congrArg (dolbeaultCohomology.mk 0 k) (Subtype.ext (Subtype.ext ?_))
  rw [coe_closedFormsToDolbeaultZero]
  dsimp only
  rw [BottChern.coe_toComplexClosedForms]
  have htype := (((ofComplexManifold E M).mem_typeForms 0 k _).mp φ.1.2).cast (Nat.zero_add k)
  rw [htype.typeProjection_self, SmoothForm.cast_cast]; rfl

/-- `toDolbeaultZero k` annihilates every Hodge piece `hodgePiece E M k p` with `p ≠ 0`. -/
theorem toDolbeaultZero_eq_zero_of_mem_hodgePiece {k : ℕ} {p : ℤ} (hp : p ≠ 0)
    {c : complexDeRhamCohomology 𝓘(ℝ, E) M k} (hc : c ∈ hodgePiece E M k p) :
    toDolbeaultZero E M k c = 0 := by
  by_cases hrange : 0 ≤ p ∧ p ≤ k
  · obtain ⟨p₀, rfl⟩ := Int.eq_ofNat_of_zero_le hrange.1
    have hpq : p₀ + (k - p₀) = k := Nat.add_sub_of_le (by omega)
    rw [hodgePiece_nat hpq] at hc
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hc
    exact toDolbeaultZero_castEquiv_toComplexDeRham_of_pos (by omega) hpq x
  · rw [hodgePiece_eq_bot_of_not_mem hrange, Submodule.mem_bot] at hc; rw [hc, map_zero]

/-- On a `∂∂bar`-manifold, `toDolbeaultZero k` is a left inverse to `castEquiv ∘ ι^{0, k}`. -/
@[simp, grind =]
theorem toDolbeaultZero_castEquiv_dolbeaultToComplexDeRham_zero [IsDdbarManifold E M] (k : ℕ)
    (y : dolbeaultCohomology E M ℂ 0 k) :
    toDolbeaultZero E M k
      (castEquiv (Nat.zero_add k) (dolbeaultToComplexDeRham E M 0 k y)) = y := by
  obtain ⟨x, rfl⟩ := (bottChernCohomology.equivDolbeault (E := E) (M := M) 0 k).surjective y
  rw [bottChernCohomology.equivDolbeault_apply, dolbeaultToComplexDeRham_toDolbeault,
    toDolbeaultZero_castEquiv_toComplexDeRham_zero]

end complexDeRhamCohomology

end ToDolbeaultZero

/-! ### 4. The real $(0, 1)$-isomorphism $H^1_{\mathrm{dR}}(M; \mathbb{R}) \simeq H^{0, 1}$ -/

section RealDegreeOneIso

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem ofReal_injective (k : ℕ) :
    Function.Injective (complexDeRhamCohomology.ofReal 𝓘(ℝ, E) (M := M) k) := by
  intro a b hab
  have hten : (1 : ℂ) ⊗ₜ[ℝ] a = (1 : ℂ) ⊗ₜ[ℝ] b :=
    (complexDeRhamCohomology.complexificationEquiv 𝓘(ℝ, E) (M := M) k).injective (by simp [hab])
  let retract : ℂ ⊗[ℝ] deRhamCohomology 𝓘(ℝ, E) M k →ₗ[ℝ] deRhamCohomology 𝓘(ℝ, E) M k :=
    (TensorProduct.lid ℝ _).toLinearMap ∘ₗ
      LinearMap.rTensor (deRhamCohomology 𝓘(ℝ, E) M k) Complex.reCLM.toLinearMap
  simpa [retract] using congrArg retract hten

private theorem exists_ofReal_of_conjugation_eq_self (k : ℕ)
    {c : complexDeRhamCohomology 𝓘(ℝ, E) M k}
    (hc : (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv c = c) :
    ∃ a : deRhamCohomology 𝓘(ℝ, E) M k, complexDeRhamCohomology.ofReal 𝓘(ℝ, E) k a = c := by
  obtain ⟨a, b, hab⟩ := exists_one_tmul_add_I_tmul
    ((complexDeRhamCohomology.complexificationEquiv 𝓘(ℝ, E) (M := M) k).symm c)
  set x := complexDeRhamCohomology.ofReal 𝓘(ℝ, E) k a
  set y := Complex.I • complexDeRhamCohomology.ofReal 𝓘(ℝ, E) k b
  have hc_eq : c = x + y := by
    simpa [x, y, LinearEquiv.apply_symm_apply] using
      congrArg (complexDeRhamCohomology.complexificationEquiv 𝓘(ℝ, E) (M := M) k) hab
  have hconj : (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv c = x + (-y) := by
    rw [hc_eq, map_add]
    have hx : (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv x = x := by
      simpa [x] using complexDeRhamCohomology.conjugation_toEquiv_tmul 𝓘(ℝ, E) k 1 a
    have hy : (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv y = -y := by
      rw [complexDeRhamCohomology.conjugation_toEquiv_tmul, Complex.conj_I, neg_smul]
    rw [hx, hy]
  have hneg : -y = y := add_left_cancel (a := x) (by rw [← hconj, hc, ← hc_eq])
  have hy0 : y = 0 := (smul_eq_zero.mp (show (2 : ℂ) • y = 0 by
    rw [two_smul]; conv_lhs => rhs; rw [← hneg]
    exact add_neg_cancel y)).resolve_left (by norm_num)
  exact ⟨a, by rw [hc_eq, hy0, add_zero]⟩

variable (E M) in
/-- Canonical `ℝ`-linear map `H^1_dR(M; ℝ) → H^{0, 1}_{∂bar}(M; ℂ)`. -/
def deRhamToDolbeaultOne :
    deRhamCohomology 𝓘(ℝ, E) M 1 →ₗ[ℝ] dolbeaultCohomology E M ℂ 0 1 :=
  (complexDeRhamCohomology.toDolbeaultZero E M 1).restrictScalars ℝ ∘ₗ
    complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 1

theorem deRhamToDolbeaultOne_def :
    deRhamToDolbeaultOne E M =
      (complexDeRhamCohomology.toDolbeaultZero E M 1).restrictScalars ℝ ∘ₗ
        complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 1 := by rfl

@[simp, grind =]
theorem deRhamToDolbeaultOne_apply (a : deRhamCohomology 𝓘(ℝ, E) M 1) :
    deRhamToDolbeaultOne E M a =
      complexDeRhamCohomology.toDolbeaultZero E M 1
        (complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 1 a) := by rfl

section RealIsoDdbar

variable [IsDdbarManifold E M]

/-- On any `∂∂bar`-manifold, `deRhamToDolbeaultOne E M` is surjective. -/
theorem deRhamToDolbeaultOne_surjective : Function.Surjective (deRhamToDolbeaultOne E M) := by
  intro y
  let c₀ : complexDeRhamCohomology 𝓘(ℝ, E) M 1 :=
    complexDeRhamCohomology.castEquiv (Nat.zero_add 1) (dolbeaultToComplexDeRham E M 0 1 y)
  let c₁ := (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M 1).toEquiv c₀
  have hc₀_mem : c₀ ∈ complexDeRhamCohomology.hodgePiece E M 1 0 := by
    have h := complexDeRhamCohomology.hodgePiece_nat_eq_range_dolbeault (E := E) (M := M)
      (Nat.zero_add 1)
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h; rw [h]; exact ⟨y, rfl⟩
  have hc₁_mem : c₁ ∈ complexDeRhamCohomology.hodgePiece E M 1 1 := by
    have hmap := complexDeRhamCohomology.map_conjugation_hodgePiece (E := E) (M := M) 1 0
    rw [show ((1 : ℕ) : ℤ) - 0 = 1 from rfl] at hmap; rw [← hmap]; exact ⟨c₀, hc₀_mem, rfl⟩
  have hfixed : (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M 1).toEquiv (c₀ + c₁) = c₀ + c₁ := by
    rw [map_add, (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M 1).involutive c₀, add_comm]
  obtain ⟨a, ha⟩ := exists_ofReal_of_conjugation_eq_self (E := E) (M := M) 1 hfixed
  refine ⟨a, ?_⟩
  rw [deRhamToDolbeaultOne_apply, ha, map_add,
    complexDeRhamCohomology.toDolbeaultZero_castEquiv_dolbeaultToComplexDeRham_zero,
    complexDeRhamCohomology.toDolbeaultZero_eq_zero_of_mem_hodgePiece (p := 1) one_ne_zero hc₁_mem,
    add_zero]

/-- On any `∂∂bar`-manifold, `deRhamToDolbeaultOne E M` is injective. -/
theorem deRhamToDolbeaultOne_injective :
    Function.Injective (deRhamToDolbeaultOne E M) := by
  have hdecomp := complexDeRhamCohomology.isHodgeDecomposition_of_ddbar (E := E) (M := M) 1
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro a ha
  rw [LinearMap.mem_ker, deRhamToDolbeaultOne_apply] at ha
  set c := complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 1 a
  have hsup : complexDeRhamCohomology.hodgePiece E M 1 0 ⊔
      complexDeRhamCohomology.hodgePiece E M 1 1 = ⊤ := by
    rw [← hdecomp.iSup_eq_top]
    refine le_antisymm (sup_le (le_iSup _ (0 : ℤ)) (le_iSup _ (1 : ℤ))) (iSup_le fun p ↦ ?_)
    by_cases hp0 : p = 0
    · subst hp0; exact le_sup_left
    · by_cases hp1 : p = 1
      · subst hp1; exact le_sup_right
      · rw [complexDeRhamCohomology.hodgePiece_eq_bot_of_not_mem (by omega)]; exact bot_le
  obtain ⟨c₀, hc₀, c₁, hc₁, hc_eq⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : c ∈ _)
  have h0 := complexDeRhamCohomology.hodgePiece_nat_eq_range_dolbeault (E := E) (M := M)
    (Nat.zero_add 1)
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0; rw [h0] at hc₀
  obtain ⟨y, rfl⟩ := hc₀
  have hy : y = 0 := by
    have h := ha
    rw [← hc_eq, map_add, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      complexDeRhamCohomology.toDolbeaultZero_castEquiv_dolbeaultToComplexDeRham_zero,
      complexDeRhamCohomology.toDolbeaultZero_eq_zero_of_mem_hodgePiece (p := 1) one_ne_zero hc₁,
      add_zero] at h
    exact h
  have hc_in_one : c ∈ complexDeRhamCohomology.hodgePiece E M 1 1 := by
    rw [← hc_eq, hy, map_zero, zero_add]; exact hc₁
  have hc_in_zero : c ∈ complexDeRhamCohomology.hodgePiece E M 1 0 := by
    have hconj_c : (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M 1).toEquiv c = c := by
      simpa [c] using complexDeRhamCohomology.conjugation_toEquiv_tmul 𝓘(ℝ, E) 1 1 a
    have h := hdecomp.conj_mem hc_in_one
    rw [show ((1 : ℕ) : ℤ) - 1 = 0 from rfl, hconj_c] at h; exact h
  have hc_zero : c = 0 :=
    (Submodule.disjoint_def.mp (hdecomp.iSupIndep.pairwiseDisjoint (by decide : (1 : ℤ) ≠ 0)))
      c hc_in_one hc_in_zero
  rw [Submodule.mem_bot]
  exact ofReal_injective (E := E) (M := M) 1 (by simpa [c] using hc_zero)

variable (E M) in
/-- Canonical `ℝ`-linear isomorphism `H^1_dR(M; ℝ) ≃ₗ[ℝ] H^{0, 1}_{∂bar}(M; ℂ)` on any
`∂∂bar`-manifold. -/
def deRhamCohomologyOneEquivDolbeault :
    deRhamCohomology 𝓘(ℝ, E) M 1 ≃ₗ[ℝ] dolbeaultCohomology E M ℂ 0 1 :=
  LinearEquiv.ofBijective (deRhamToDolbeaultOne E M)
    ⟨deRhamToDolbeaultOne_injective, deRhamToDolbeaultOne_surjective⟩

@[simp]
theorem deRhamCohomologyOneEquivDolbeault_apply (a : deRhamCohomology 𝓘(ℝ, E) M 1) :
    deRhamCohomologyOneEquivDolbeault E M a = deRhamToDolbeaultOne E M a := by rfl

/-- On a `∂∂bar`-manifold, the real dimensions satisfy
`dim_ℝ H^1_dR(M; ℝ) = dim_ℝ H^{0, 1}_{∂bar}(M; ℂ)`. -/
theorem finrank_deRhamCohomology_one_eq_finrank_real_dolbeault :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M 1) =
      Module.finrank ℝ (dolbeaultCohomology E M ℂ 0 1) :=
  (deRhamCohomologyOneEquivDolbeault E M).finrank_eq

end RealIsoDdbar

end RealDegreeOneIso

/-! ### 5. Positive and negative nontrivial witnesses -/

section Witnesses

private theorem smoothForm_eq_zero_of_subsingleton {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Subsingleton E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {k : ℕ} (hk : 0 < k) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    φ = 0 := by
  ext x v
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact (φ.1 x).map_coord_zero 0 (@Subsingleton.elim E _ (v 0) 0)

/-- Every `0`-dimensional complex manifold (modelled on a `Subsingleton` space `E`) satisfies the
global `∂∂bar`-lemma. -/
theorem isDdbarManifold_of_subsingleton {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Subsingleton E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    IsDdbarManifold E M := by
  refine IsDdbarManifold.of_delExact_delBarExact (fun p q ↦ ?_) (fun p q ↦ ?_)
  · cases p with
    | zero => simp
    | succ p =>
      exact le_antisymm
        (fun φ _ ↦ by
          have h0 : φ = 0 := Subtype.ext (smoothForm_eq_zero_of_subsingleton (by omega) φ.1)
          rw [h0]; exact zero_mem _)
        (le_inf (BottChern.exactForms_le_closedForms _ _)
          (BottChern.exactForms_le_delExactForms _ _))
  · cases q with
    | zero => simp
    | succ q =>
      exact le_antisymm
        (fun φ _ ↦ by
          have h0 : φ = 0 := Subtype.ext (smoothForm_eq_zero_of_subsingleton (by omega) φ.1)
          rw [h0]; exact zero_mem _)
        (le_inf (BottChern.exactForms_le_closedForms _ _)
          (BottChern.exactForms_le_delBarExactForms _ _))

/-- Concrete `[Nontrivial]` compact `0`-dimensional witness: `Bool` modelled on `Fin 0 → ℂ`
satisfies `IsDdbarManifold`. -/
theorem isDdbarManifold_bool :
    ∃ (_ : ChartedSpace (Fin 0 → ℂ) Bool) (_ : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ Bool),
      IsDdbarManifold (Fin 0 → ℂ) Bool := by
  let hchart : ChartedSpace (Fin 0 → ℂ) Bool := ChartedSpace.ofDiscreteTopology
  have hman : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ Bool := IsManifold.of_discreteTopology ∞
  exact ⟨hchart, hman, isDdbarManifold_of_subsingleton⟩

/-- Concrete `[Nontrivial]` negative witness: `ℂ` does not satisfy `IsDdbarManifold`. -/
theorem not_isDdbarManifold_complex : ¬ IsDdbarManifold ℂ ℂ := fun _ ↦
  not_surjective_toDolbeault_complex_zero_zero fun c ↦ by
    obtain ⟨x, hx⟩ := (bottChernCohomology.equivDolbeault (E := ℂ) (M := ℂ) 0 0).surjective c
    exact ⟨x, by simpa only [bottChernCohomology.equivDolbeault_apply] using hx⟩

end Witnesses

end TauCeti
