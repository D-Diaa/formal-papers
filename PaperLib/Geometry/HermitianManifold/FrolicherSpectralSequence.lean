/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SpectralSequence.FilteredComplex
public import PaperLib.Geometry.Hodge.DdbarDecomposition
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Hodge Filtration and the Frölicher Spectral Sequence

On a smooth complex manifold `M` modelled without boundary on a complex normed space `E`, this
module constructs the Hodge decreasing filtration of the complex de Rham cochain complex and
develops the resulting Frölicher spectral sequence under standard Lean axioms:

1. **Hodge filtration on complex forms and the `ℤ`-indexed de Rham complex**:
   - `HermitianManifold.hodgeFormFiltration E M p k` is the `ℂ`-subspace `F^p Ω^k(M; ℂ)` of forms
     whose `(r, s)`-type projections vanish for all `r < p` (`r + s = k`).
   - `HermitianManifold.complexDeRhamCochainComplex E M` extends `complexDeRhamComplex 𝓘(ℝ, E) M`
     along `ComplexShape.embeddingUpNat` to a `ℤ`-indexed cochain complex, equipped with the
     decreasing filtration `HermitianManifold.hodgeCochainFiltration E M`
     (`CochainComplex.IsCochainFiltration`) and the induced cohomology filtration
     `HermitianManifold.hodgeCohomologyFiltration E M p k` on `H^k_dR(M; ℂ)`.
2. **Frölicher spectral sequence pages and `E_0` / `E_1` identifications**:
   - `HermitianManifold.frolicherPage E M r p q` (`E_r^{p, q}(M)`) and
     `HermitianManifold.frolicherDiff E M r p q`
     (`d_r : E_r^{p, q}(M) →ₗ[ℂ] E_r^{p + r, q - r + 1}(M)`).
   - `HermitianManifold.frolicherPageZeroEquiv`: canonical `ℂ`-linear isomorphism
     `E_0^{p, q}(M) ≃ₗ[ℂ] Ω^{p, q}(M; ℂ)` intertwining `d_0` with `∂̄_{p, q}`.
   - `HermitianManifold.frolicherPageOneEquiv`: canonical `ℂ`-linear isomorphism
     `E_1^{p, q}(M) ≃ₗ[ℂ] H^{p, q}_{∂bar}(M; ℂ)` intertwining `d_1` with
     `HermitianManifold.dolbeaultDelMap` (`[φ]_{∂bar} ↦ [∂ φ]_{∂bar}`).
3. **Degeneration on `∂∂̄`-manifolds (`[IsDdbarManifold E M]`)**:
   - `HermitianManifold.frolicherDiff_eq_zero_of_ddbar`: every higher Frölicher differential `d_r`
     (`1 ≤ r`) vanishes identically on any `∂∂̄`-manifold, and `dolbeaultDelMap = 0`.
   - Concrete nontrivial positive witness (`Bool` modelled on `Fin 0 → ℂ`, `d_r = 0` for `r ≥ 1`
     while `E_1^{0, 0} ≠ 0`) and negative non-degeneration witness (`ℂ` has `∂_{0, 0} ≠ 0`, hence
     `d_1 ≠ 0` on `E_1^{0, 0}`).

## Main declarations

- `HermitianManifold.hodgeFormFiltration`, `HermitianManifold.hodgeFormFiltration_eq_biSup`,
  `HermitianManifold.mextDerivₗ_mem_hodgeFormFiltration`
- `HermitianManifold.complexDeRhamCochainComplex`, `HermitianManifold.hodgeCochainFiltration`,
  `HermitianManifold.instIsCochainFiltrationHodge`, `HermitianManifold.hodgeCohomologyFiltration`,
  `HermitianManifold.mem_hodgeCohomologyFiltration_iff`
- `HermitianManifold.frolicherPage`, `HermitianManifold.frolicherDiff`,
  `HermitianManifold.frolicherPageCongr`, `HermitianManifold.dolbeaultDelMap`
- `HermitianManifold.frolicherPageZeroEquiv`,
  `HermitianManifold.frolicherPageZeroEquiv_frolicherDiff`
- `HermitianManifold.frolicherPageOneEquiv`,
  `HermitianManifold.frolicherPageOneEquiv_frolicherDiff`
- `HermitianManifold.frolicherDiff_eq_zero_of_ddbar`,
  `HermitianManifold.dolbeaultDelMap_eq_zero_of_ddbar`,
  `HermitianManifold.exists_ddbar_frolicher_degenerate_nontrivial`,
  `HermitianManifold.frolicherDiff_one_complex_ne_zero`
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace HermitianManifold

open CochainComplex SmoothAlmostComplexStructure

section HodgeFiltration

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The stage-`p` Hodge filtration submodule `F^p Ω^k(M; ℂ) ⊆ Ω^k(M; ℂ)`, consisting of smooth
`ℂ`-valued `k`-forms whose `(r, s)`-projections vanish for all `r < p` (`r + s = k`). -/
def hodgeFormFiltration (p : ℤ) (k : ℕ) : Submodule ℂ (SmoothForm 𝓘(ℝ, E) M ℂ k) where
  carrier := {φ | ∀ r s : ℕ, r + s = k → (r : ℤ) < p →
    (ofComplexManifold E M).typeProjection (F := ℂ) r s φ = 0}
  zero_mem' _ _ _ _ := map_zero _
  add_mem' h₁ h₂ r s hrs hrp := by rw [map_add, h₁ r s hrs hrp, h₂ r s hrs hrp, add_zero]
  smul_mem' c _ h r s hrs hrp := by rw [map_smul, h r s hrs hrp, smul_zero]

variable {E M}

/-- Membership criterion for `HermitianManifold.hodgeFormFiltration`. -/
@[simp, grind =]
theorem mem_hodgeFormFiltration {p : ℤ} {k : ℕ} {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} :
    φ ∈ hodgeFormFiltration E M p k ↔
      ∀ r s : ℕ, r + s = k → (r : ℤ) < p →
        (ofComplexManifold E M).typeProjection (F := ℂ) r s φ = 0 := Iff.rfl

/-- Antitonicity of `HermitianManifold.hodgeFormFiltration` in the filtration index `p`. -/
theorem hodgeFormFiltration_anti {p p' : ℤ} (hp : p ≤ p') (k : ℕ) :
    hodgeFormFiltration E M p' k ≤ hodgeFormFiltration E M p k :=
  fun _ hφ r s hrs hrp ↦ hφ r s hrs (lt_of_lt_of_le hrp hp)

/-- For `p ≤ 0`, `F^p Ω^k(M; ℂ) = ⊤`. -/
theorem hodgeFormFiltration_of_nonpos {p : ℤ} (hp : p ≤ 0) (k : ℕ) :
    hodgeFormFiltration E M p k = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ hrp ↦ absurd hrp (by omega)

/-- For `p > k`, `F^p Ω^k(M; ℂ) = ⊥`. -/
theorem hodgeFormFiltration_of_gt {p : ℤ} {k : ℕ} (hp : (k : ℤ) < p) :
    hodgeFormFiltration E M p k = ⊥ :=
  eq_bot_iff.mpr fun φ hφ ↦ by
    rw [Submodule.mem_bot, ← (ofComplexManifold E M).sum_typeProjection φ]
    exact Finset.sum_eq_zero fun pq hpq ↦ by
      have hpq' := Finset.mem_antidiagonal.mp hpq
      exact hφ pq.1 pq.2 hpq' (by omega)

/-- `F^p Ω^k(M; ℂ)` equals the direct supremum `⨆_{r + s = k, p ≤ r} im(Π^{r, s})`. -/
theorem hodgeFormFiltration_eq_biSup (p : ℤ) (k : ℕ) :
    hodgeFormFiltration E M p k =
      ⨆ rs ∈ (Finset.antidiagonal k).filter (fun rs ↦ p ≤ (rs.1 : ℤ)),
        LinearMap.range ((ofComplexManifold E M).typeProjection (F := ℂ) rs.1 rs.2) := by
  refine le_antisymm (fun φ hφ ↦ ?_) (iSup₂_le fun rs hrs _ ⟨ψ, hψ⟩ ↦ ?_)
  · rw [← (ofComplexManifold E M).sum_typeProjection φ]
    refine Submodule.sum_mem _ fun rs hrs ↦ ?_
    by_cases hp : p ≤ (rs.1 : ℤ)
    · have hmem : rs ∈ (Finset.antidiagonal k).filter (fun rs ↦ p ≤ (rs.1 : ℤ)) :=
        Finset.mem_filter.mpr ⟨hrs, hp⟩
      exact Submodule.mem_iSup_of_mem rs (Submodule.mem_iSup_of_mem hmem ⟨φ, rfl⟩)
    · rw [hφ rs.1 rs.2 (Finset.mem_antidiagonal.mp hrs) (not_le.mp hp)]; exact zero_mem _
  · rw [← hψ]; intro r s hrs' hrp
    obtain ⟨hrs_ad, hrs_p⟩ := Finset.mem_filter.mp hrs
    have htype : ((ofComplexManifold E M).typeProjection (F := ℂ) rs.1 rs.2 ψ).IsOfType
        (ofComplexManifold E M) rs.1 rs.2 :=
      (ofComplexManifold E M).isOfType_typeProjection (Finset.mem_antidiagonal.mp hrs_ad) ψ
    exact htype.typeProjection_of_ne fun heq ↦ by
      have h1 := (Prod.mk.inj heq).1; omega

/-- A pure `(p, q)`-form lies in `hodgeFormFiltration E M p (p + q)`. -/
theorem mem_hodgeFormFiltration_of_isOfType {p q k : ℕ} {φ : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    φ ∈ hodgeFormFiltration E M p k := fun r s _ hrp ↦
  hφ.typeProjection_of_ne fun heq ↦ by have h1 := (Prod.mk.inj heq).1; omega

/-- `hodgeFormFiltration E M (p + 1) (p + q)` is the kernel of `Π^{p, q}` inside
`hodgeFormFiltration E M p (p + q)`. -/
theorem mem_hodgeFormFiltration_succ_iff {p q : ℕ} {φ : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)} :
    φ ∈ hodgeFormFiltration E M (p + 1) (p + q) ↔
      φ ∈ hodgeFormFiltration E M p (p + q) ∧
        (ofComplexManifold E M).typeProjection (F := ℂ) p q φ = 0 := by
  refine ⟨fun h ↦ ⟨hodgeFormFiltration_anti (by omega) _ h, h p q rfl (by omega)⟩,
    fun ⟨hp, hpq⟩ r s hrs hr ↦ ?_⟩
  rcases eq_or_lt_of_le (Int.lt_add_one_iff.mp hr) with hrp | hrlt
  · obtain rfl : r = p := Int.ofNat.inj hrp
    obtain rfl : s = q := by omega
    exact hpq
  · exact hp r s hrs hrlt

/-- Differential stability of the Hodge filtration: `d(F^p Ω^k) ⊆ F^p Ω^{k+1}`. -/
theorem mextDerivₗ_mem_hodgeFormFiltration {p : ℤ} {k : ℕ} {φ : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ ∈ hodgeFormFiltration E M p k) :
    mextDerivₗ 𝓘(ℝ, E) k φ ∈ hodgeFormFiltration E M p (k + 1) := by
  intro r s hrs hrp
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add]
  have h1 : (ofComplexManifold E M).typeProjection (F := ℂ) r s
      ((ofComplexManifold E M).del φ) = 0 := by
    cases r with
    | zero => exact (ofComplexManifold E M).typeProjection_zero_left_del_eq_zero s φ
    | succ r' =>
      rw [typeProjection_del, hφ r' s (by omega) (by omega), map_zero]
  have h2 : (ofComplexManifold E M).typeProjection (F := ℂ) r s
      ((ofComplexManifold E M).delBar φ) = 0 := by
    cases s with
    | zero => exact (ofComplexManifold E M).typeProjection_zero_right_delBar_eq_zero r φ
    | succ s' =>
      rw [typeProjection_delBar, hφ r s' (by omega) hrp, map_zero]
  rw [h1, h2, add_zero]

private lemma castForm_complex_eq_real {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ := by
  subst h; rfl

private lemma mextDerivₗ_castForm {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    mextDerivₗ 𝓘(ℝ, E) l
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by omega)
        (mextDerivₗ 𝓘(ℝ, E) k φ) := by
  subst h; rfl

private lemma mem_hodgeFormFiltration_cast {p : ℤ} {k l : ℕ} (h : k = l)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ ∈
        hodgeFormFiltration E M p l ↔
      φ ∈ hodgeFormFiltration E M p k := by
  subst h; rfl

private lemma delBar_cast' {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).delBar
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by omega)
        ((ofComplexManifold E M).delBar φ) := by
  subst h; rfl

private lemma typeProjection_cast' {r s k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).typeProjection (F := ℂ) r s
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h
        ((ofComplexManifold E M).typeProjection (F := ℂ) r s φ) := by
  subst h; rfl

private def typeFormCast' {p q k : ℕ} (hpq : p + q = k) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  ((LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq.symm).toLinearMap ∘ₗ
      (ofComplexManifold E M).typeProjection (F := ℂ) p q).codRestrict _ fun φ ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, castForm_complex_eq_real,
      (ofComplexManifold E M).mem_typeForms]
    exact ((ofComplexManifold E M).isOfType_typeProjection hpq φ).cast hpq.symm

@[simp]
private lemma coe_typeFormCast' {p q k : ℕ} (hpq : p + q = k) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (typeFormCast' (E := E) (M := M) hpq φ).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq.symm
        ((ofComplexManifold E M).typeProjection (F := ℂ) p q φ) :=
  castForm_complex_eq_real hpq.symm _

end HodgeFiltration

section FrolicherComplex

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The `ℤ`-indexed complex de Rham cochain complex of `M`, obtained by extending
`complexDeRhamComplex 𝓘(ℝ, E) M` along `ComplexShape.embeddingUpNat`. -/
def complexDeRhamCochainComplex : CochainComplex (ModuleCat ℂ) ℤ :=
  (complexDeRhamComplex 𝓘(ℝ, E) M).extend ComplexShape.embeddingUpNat

/-- Canonical isomorphism `(complexDeRhamCochainComplex E M).X k ≅ ModuleCat.of ℂ (Ω^k(M; ℂ))`
in nonnegative degrees `k : ℕ`. -/
def complexDeRhamCochainComplexXIso (k : ℕ) :
    (complexDeRhamCochainComplex E M).X (k : ℤ) ≅ ModuleCat.of ℂ (SmoothForm 𝓘(ℝ, E) M ℂ k) :=
  ((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat rfl) ≪≫
    complexDeRhamComplexXIso 𝓘(ℝ, E) k

/-- Linear identification `(complexDeRhamCochainComplex E M).X n ≃ₗ[ℂ] Ω^k(M; ℂ)` whenever
`(k : ℤ) = n`. -/
def complexDeRhamCochainEquiv {k : ℕ} {n : ℤ} (h : (k : ℤ) = n) :
    ↥((complexDeRhamCochainComplex E M).X n) ≃ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k :=
  (((complexDeRhamCochainComplex E M).XIsoOfEq h.symm) ≪≫
    complexDeRhamCochainComplexXIso E M k).toLinearEquiv

variable {E M}

/-- Compatibility of `complexDeRhamCochainEquiv` with degree reindexing `XIsoOfEq`. -/
theorem complexDeRhamCochainEquiv_XIsoOfEq {k l : ℕ} {n m : ℤ} (hn : (k : ℤ) = n)
    (hm : (l : ℤ) = m) (hnm : n = m) (x : (complexDeRhamCochainComplex E M).X n) :
    complexDeRhamCochainEquiv E M hm (((complexDeRhamCochainComplex E M).XIsoOfEq hnm).hom x) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by omega)
        (complexDeRhamCochainEquiv E M hn x) := by
  subst hn hm; obtain rfl : k = l := Int.ofNat.inj hnm; simp

/-- `complexDeRhamCochainEquiv` intertwines the cochain differential `d` with `mextDerivₗ`. -/
theorem complexDeRhamCochainEquiv_d {k : ℕ} {n m : ℤ} (hn : (k : ℤ) = n)
    (hm : ((k + 1 : ℕ) : ℤ) = m) (x : (complexDeRhamCochainComplex E M).X n) :
    complexDeRhamCochainEquiv E M hm (((complexDeRhamCochainComplex E M).d n m).hom x) =
      mextDerivₗ 𝓘(ℝ, E) k (complexDeRhamCochainEquiv E M hn x) := by
  subst hn hm
  let K0 := complexDeRhamComplex 𝓘(ℝ, E) M
  let extK := HomologicalComplex.extendXIso K0 ComplexShape.embeddingUpNat
    (i := k) (i' := (k : ℤ)) rfl
  let extK1 := HomologicalComplex.extendXIso K0 ComplexShape.embeddingUpNat
    (i := k + 1) (i' := ((k + 1 : ℕ) : ℤ)) rfl
  have hd : ((complexDeRhamComplex 𝓘(ℝ, E) M).extend ComplexShape.embeddingUpNat).d
        (k : ℤ) ((k + 1 : ℕ) : ℤ) =
      extK.hom ≫ K0.d k (k + 1) ≫ extK1.inv :=
    K0.extend_d_eq ComplexShape.embeddingUpNat rfl rfl
  have hcomm : ((complexDeRhamComplex 𝓘(ℝ, E) M).extend ComplexShape.embeddingUpNat).d
        (k : ℤ) ((k + 1 : ℕ) : ℤ) ≫ extK1.hom =
      extK.hom ≫ K0.d k (k + 1) := by
    rw [hd, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcomm_full : (complexDeRhamCochainComplex E M).d (k : ℤ) ((k + 1 : ℕ) : ℤ) ≫
      (complexDeRhamCochainComplexXIso E M (k + 1)).hom =
      (complexDeRhamCochainComplexXIso E M k).hom ≫
        ModuleCat.ofHom (complexMextDerivₗ 𝓘(ℝ, E) k) := by
    change ((complexDeRhamComplex 𝓘(ℝ, E) M).extend ComplexShape.embeddingUpNat).d
        (k : ℤ) ((k + 1 : ℕ) : ℤ) ≫
        (extK1.hom ≫ (complexDeRhamComplexXIso 𝓘(ℝ, E) (k + 1)).hom) =
      (extK.hom ≫ (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom) ≫
        ModuleCat.ofHom (complexMextDerivₗ 𝓘(ℝ, E) k)
    rw [← Category.assoc, hcomm, Category.assoc, complexDeRhamComplex_d 𝓘(ℝ, E) k, ← Category.assoc]
  have happ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm_full) x
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    complexMextDerivₗ_apply] at happ
  have h1 : (complexDeRhamCochainEquiv E M (rfl : ((k + 1 : ℕ) : ℤ) = ↑(k + 1)))
      (((complexDeRhamCochainComplex E M).d (k : ℤ) ((k + 1 : ℕ) : ℤ)).hom x) =
      (complexDeRhamCochainComplexXIso E M (k + 1)).hom
        (((complexDeRhamCochainComplex E M).d (k : ℤ) ((k + 1 : ℕ) : ℤ)).hom x) := by
    simp [complexDeRhamCochainEquiv]; rfl
  have h2 : (complexDeRhamCochainEquiv E M (rfl : (k : ℤ) = k)) x =
      (complexDeRhamCochainComplexXIso E M k).hom x := by
    simp [complexDeRhamCochainEquiv]; rfl
  rw [h1, h2]; exact happ

private lemma subsingleton_complexDeRhamCochainComplex_of_neg {n : ℤ} (hn : n < 0) :
    Subsingleton ((complexDeRhamCochainComplex E M).X n) := by
  have hz : Limits.IsZero ((complexDeRhamCochainComplex E M).X n) :=
    HomologicalComplex.isZero_extend_X (complexDeRhamComplex 𝓘(ℝ, E) M)
      ComplexShape.embeddingUpNat n fun i ↦ by rw [ComplexShape.embeddingUpNat_f]; omega
  exact ModuleCat.isZero_iff_subsingleton.mp hz

private lemma d_XIsoOfEq_hom_apply {n n' : ℤ} (hn : n = n') (m : ℤ)
    (x : (complexDeRhamCochainComplex E M).X n) :
    ((complexDeRhamCochainComplex E M).d n' m).hom
        (((complexDeRhamCochainComplex E M).XIsoOfEq hn).hom.hom x) =
      ((complexDeRhamCochainComplex E M).d n m).hom x := by
  subst hn; simp

variable (E M)

/-- Decreasing Hodge filtration `F^p K^n` on `complexDeRhamCochainComplex E M`. -/
def hodgeCochainFiltration (p n : ℤ) :
    Submodule ℂ ((complexDeRhamCochainComplex E M).X n) :=
  if hn : 0 ≤ n then
    (hodgeFormFiltration E M p n.toNat).comap
      (complexDeRhamCochainEquiv E M (Int.toNat_of_nonneg hn)).toLinearMap
  else ⊥

variable {E M}

/-- Membership criterion for `HermitianManifold.hodgeCochainFiltration` in degree `n = k`. -/
theorem mem_hodgeCochainFiltration_iff {p : ℤ} {k : ℕ} {n : ℤ} (h : (k : ℤ) = n)
    {x : (complexDeRhamCochainComplex E M).X n} :
    x ∈ hodgeCochainFiltration E M p n ↔
      complexDeRhamCochainEquiv E M h x ∈ hodgeFormFiltration E M p k := by
  subst h
  have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  simp only [hodgeCochainFiltration, hk, ↓reduceDIte, Submodule.mem_comap, LinearEquiv.coe_coe]
  rfl

private lemma mem_hodgeCochainFiltration_XIsoOfEq {p a b : ℤ} (h : a = b)
    {x : (complexDeRhamCochainComplex E M).X a} :
    ((complexDeRhamCochainComplex E M).XIsoOfEq h).hom x ∈ hodgeCochainFiltration E M p b ↔
      x ∈ hodgeCochainFiltration E M p a := by
  subst h; simp

/-- For `p ≤ 0`, `hodgeCochainFiltration E M p n = ⊤`. -/
theorem hodgeCochainFiltration_of_nonpos {p : ℤ} (hp : p ≤ 0) (n : ℤ) :
    hodgeCochainFiltration E M p n = ⊤ := by
  by_cases hn : 0 ≤ n
  · simp [hodgeCochainFiltration, hn, hodgeFormFiltration_of_nonpos hp]
  · have := subsingleton_complexDeRhamCochainComplex_of_neg (E := E) (M := M) (not_le.mp hn)
    exact Subsingleton.elim _ _

/-- `hodgeCochainFiltration E M` is a decreasing differential-stable filtration of
`complexDeRhamCochainComplex E M`. -/
instance instIsCochainFiltrationHodge :
    IsCochainFiltration (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) where
  anti {p p'} hp n := by
    by_cases hn : 0 ≤ n
    · simp only [hodgeCochainFiltration, hn, ↓reduceDIte]
      exact Submodule.comap_mono (hodgeFormFiltration_anti hp _)
    · simp [hodgeCochainFiltration, hn]
  d_mem p n m {x} hx := by
    by_cases hnm : (ComplexShape.up ℤ).Rel n m
    · have hnm' : n + 1 = m := hnm
      by_cases hn : 0 ≤ n
      · have hm : ((n.toNat + 1 : ℕ) : ℤ) = m := by push_cast; omega
        rw [mem_hodgeCochainFiltration_iff hm,
          complexDeRhamCochainEquiv_d (Int.toNat_of_nonneg hn) hm]
        exact mextDerivₗ_mem_hodgeFormFiltration
          ((mem_hodgeCochainFiltration_iff (Int.toNat_of_nonneg hn)).mp hx)
      · have := subsingleton_complexDeRhamCochainComplex_of_neg
          (E := E) (M := M) (not_le.mp hn)
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, map_zero]; exact zero_mem _
    · rw [(complexDeRhamCochainComplex E M).shape n m hnm, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact zero_mem _

variable (E M)

/-- The `(p, q)`-term `E_r^{p, q}(M)` of the Frölicher spectral sequence of `(M, E)`. -/
abbrev frolicherPage (r p q : ℤ) : Type _ :=
  cochainSpectralPage (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) r p q

/-- The Frölicher spectral sequence differential `d_r : E_r^{p, q}(M) →ₗ[ℂ] E_r^{p+r, q-r+1}(M)`. -/
abbrev frolicherDiff (r p q : ℤ) :
    frolicherPage E M r p q →ₗ[ℂ] frolicherPage E M r (p + r) (q - r + 1) :=
  cochainSpectralPageDiff (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) r p q

/-- Linear isomorphism between Frölicher spectral sequence pages along equal indices. -/
def frolicherPageCongr {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p') (hq : q = q') :
    frolicherPage E M r p q ≃ₗ[ℂ] frolicherPage E M r' p' q' := by
  subst hr hp hq; exact LinearEquiv.refl ℂ _

/-- Action of `frolicherPageCongr` on spectral sequence page classes. -/
@[simp]
theorem frolicherPageCongr_mk {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p') (hq : q = q')
    (x : approxCocycle (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) r p q) :
    frolicherPageCongr E M hr hp hq (cochainSpectralPageMk _ _ r p q x) =
      cochainSpectralPageMk _ _ r' p' q'
        ⟨((complexDeRhamCochainComplex E M).XIsoOfEq (by subst hp hq; rfl)).hom.hom x.1,
          by subst hr hp hq; simp [x.2]⟩ := by
  subst hr hp hq; rfl

private theorem mem_complexClosedForms_iff_d_eq_zero (k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    φ ∈ complexClosedForms 𝓘(ℝ, E) M k ↔
      (complexDeRhamComplex 𝓘(ℝ, E) M).d k (k + 1)
        ((complexDeRhamComplexXIso 𝓘(ℝ, E) k).inv φ) = 0 := by
  rw [(complexDeRhamComplex 𝓘(ℝ, E) M).moduleCat_d_inv_eq_zero_iff
    (complexMextDerivₗ 𝓘(ℝ, E) (M := M)) (complexDeRhamComplex_d 𝓘(ℝ, E) (M := M)),
    mem_complexClosedForms, complexMextDerivₗ_apply]

private theorem mem_complexExactForms_iff_exists_d_eq (k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    φ ∈ complexExactForms 𝓘(ℝ, E) M k ↔
      ∃ y : (complexDeRhamComplex 𝓘(ℝ, E) M).X ((ComplexShape.up ℕ).prev k),
        (complexDeRhamComplex 𝓘(ℝ, E) M).d ((ComplexShape.up ℕ).prev k) k y =
          (complexDeRhamComplexXIso 𝓘(ℝ, E) k).inv φ :=
  (complexDeRhamComplex 𝓘(ℝ, E) M).moduleCat_mem_iff_exists_d_eq_inv
    (complexExactForms 𝓘(ℝ, E) M) (complexMextDerivₗ 𝓘(ℝ, E) (M := M))
    (complexDeRhamComplex_d 𝓘(ℝ, E) (M := M)) (complexExactForms_zero 𝓘(ℝ, E))
    (complexExactForms_succ 𝓘(ℝ, E)) k φ

private def complexDeRhamClassOfIso (k : ℕ) :
    complexClosedForms 𝓘(ℝ, E) M k →ₗ[ℂ] (complexDeRhamComplex 𝓘(ℝ, E) M).homology k :=
  (complexDeRhamComplex 𝓘(ℝ, E) M).moduleCatCohomologyClassOfIso
    (fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) (complexClosedForms 𝓘(ℝ, E) M)
    (complexDeRhamComplexXIso 𝓘(ℝ, E)) (mem_complexClosedForms_iff_d_eq_zero E M) k

private theorem ker_complexDeRhamClassOfIso_eq_ker_mk (k : ℕ) :
    LinearMap.ker (complexDeRhamClassOfIso E M k) =
      LinearMap.ker (complexDeRhamCohomology.mk 𝓘(ℝ, E) (M := M) k) := by
  ext φ
  rw [LinearMap.mem_ker, LinearMap.mem_ker, complexDeRhamCohomology.mk_eq_zero_iff]
  exact (complexDeRhamComplex 𝓘(ℝ, E) M).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) (complexClosedForms 𝓘(ℝ, E) M)
    (complexExactForms 𝓘(ℝ, E) M) (complexDeRhamComplexXIso 𝓘(ℝ, E))
    (mem_complexClosedForms_iff_d_eq_zero E M)
    (mem_complexExactForms_iff_exists_d_eq E M) k φ

private def complexDeRhamHomologyToMkEquiv (k : ℕ) :
    (complexDeRhamComplex 𝓘(ℝ, E) M).homology k ≃ₗ[ℂ]
      complexDeRhamCohomology 𝓘(ℝ, E) M k :=
  ((complexDeRhamClassOfIso E M k).quotKerEquivOfSurjective
      ((complexDeRhamComplex 𝓘(ℝ, E) M).moduleCatCohomologyClassOfIso_surjective
        (fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) (complexClosedForms 𝓘(ℝ, E) M)
        (complexDeRhamComplexXIso 𝓘(ℝ, E)) (mem_complexClosedForms_iff_d_eq_zero E M) k)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_complexDeRhamClassOfIso_eq_ker_mk E M k)).trans
      ((complexDeRhamCohomology.mk 𝓘(ℝ, E) (M := M) k).quotKerEquivOfSurjective
        (complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) k)))

private theorem complexDeRhamHomologyToMkEquiv_apply_classOfIso (k : ℕ)
    (φ : complexClosedForms 𝓘(ℝ, E) M k) :
    complexDeRhamHomologyToMkEquiv E M k (complexDeRhamClassOfIso E M k φ) =
      complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ := by
  let e₁ := (complexDeRhamClassOfIso E M k).quotKerEquivOfSurjective
    ((complexDeRhamComplex 𝓘(ℝ, E) M).moduleCatCohomologyClassOfIso_surjective
      (fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) (complexClosedForms 𝓘(ℝ, E) M)
      (complexDeRhamComplexXIso 𝓘(ℝ, E)) (mem_complexClosedForms_iff_d_eq_zero E M) k)
  change (complexDeRhamCohomology.mk 𝓘(ℝ, E) (M := M) k).quotKerEquivOfSurjective
      (complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) k)
      (Submodule.quotEquivOfEq _ _ (ker_complexDeRhamClassOfIso_eq_ker_mk E M k)
        (e₁.symm (e₁ (Submodule.Quotient.mk φ)))) =
    complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ
  rw [e₁.symm_apply_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- The induced decreasing Hodge filtration `F^p H^k_dR(M; ℂ) ⊆ H^k_dR(M; ℂ)`. -/
def hodgeCohomologyFiltration (p : ℤ) (k : ℕ) :
    Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) :=
  (cohomologyFiltration (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) p k).map
    ((complexDeRhamHomologyToMkEquiv E M k).toLinearMap ∘ₗ
      ((complexDeRhamComplex 𝓘(ℝ, E) M).extendHomologyIso ComplexShape.embeddingUpNat
        (j := k) (j' := (k : ℤ)) rfl).hom.hom)

/-- Antitonicity of the Hodge filtration on complex de Rham cohomology: `F^{p'} ≤ F^p` when
`p ≤ p'`. -/
theorem hodgeCohomologyFiltration_anti {p p' : ℤ} (hp : p ≤ p') (k : ℕ) :
    hodgeCohomologyFiltration E M p' k ≤ hodgeCohomologyFiltration E M p k :=
  Submodule.map_mono (cohomologyFiltration_anti _ _ hp _)

/-- Characterization of `F^p H^k_dR(M; ℂ)`: classes represented by closed forms in `F^p Ω^k`. -/
theorem mem_hodgeCohomologyFiltration_iff {p : ℤ} {k : ℕ}
    {c : complexDeRhamCohomology 𝓘(ℝ, E) M k} :
    c ∈ hodgeCohomologyFiltration E M p k ↔
      ∃ φ : complexClosedForms 𝓘(ℝ, E) M k,
        φ.1 ∈ hodgeFormFiltration E M p k ∧ complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ = c := by
  let K := complexDeRhamCochainComplex E M
  let F := hodgeCochainFiltration E M
  let S := cochainSubcomplex K F p
  let isoH := (complexDeRhamComplex 𝓘(ℝ, E) M).extendHomologyIso ComplexShape.embeddingUpNat
    (j := k) (j' := (k : ℤ)) rfl
  let eMk := complexDeRhamHomologyToMkEquiv E M k
  let e_k : ↥(K.X (k : ℤ)) ≃ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k := complexDeRhamCochainEquiv E M rfl
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    obtain ⟨⟨x, hdx⟩, rfl⟩ := S.moduleCatKerHomologyClass_surjective (CochainComplex.next ℤ k) w
    have hdK : (K.d (k : ℤ) ((k : ℤ) + 1)).hom x.1 = 0 := congrArg Subtype.val hdx
    let φv : SmoothForm 𝓘(ℝ, E) M ℂ k := e_k x.1
    have hφ_cl : φv ∈ complexClosedForms 𝓘(ℝ, E) M k := by
      rw [mem_complexClosedForms,
        ← complexDeRhamCochainEquiv_d (E := E) (M := M) rfl (by push_cast; rfl) x.1,
        hdK, map_zero]
    refine ⟨⟨φv, hφ_cl⟩, (mem_hodgeCochainFiltration_iff (E := E) (M := M) rfl).mp x.2, ?_⟩
    have h1 := HomologicalComplex.homologyMap_moduleCatKerHomologyClass (K := S) (L := K)
      (hm := CochainComplex.next ℤ k) (cochainSubcomplexι K F p) ⟨x, hdx⟩
    let zK := K.moduleCatCyclesMk x.1 ((k : ℤ) + 1) (CochainComplex.next ℤ k) hdK
    let cyc := ((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso ComplexShape.embeddingUpNat
      (j := k) (j' := (k : ℤ)) rfl).hom zK
    have hcyc : (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
        ((complexDeRhamComplex 𝓘(ℝ, E) M).iCycles k cyc) = φv := by
      have hc := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom
          ((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso_hom_iCycles
            ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl)) zK
      change (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
        (((complexDeRhamComplex 𝓘(ℝ, E) M).iCycles k).hom
          (((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso ComplexShape.embeddingUpNat
            (j := k) (j' := (k : ℤ)) rfl).hom.hom zK)) = φv
      rw [show ((complexDeRhamComplex 𝓘(ℝ, E) M).iCycles k).hom
          (((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso ComplexShape.embeddingUpNat
            (j := k) (j' := (k : ℤ)) rfl).hom.hom zK) =
          ((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat
            (i := k) (i' := (k : ℤ)) rfl).hom.hom ((K.iCycles (k : ℤ)).hom zK) from hc]
      have hcy : ((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat
          (i := k) (i' := (k : ℤ)) rfl).hom.hom ((K.iCycles (k : ℤ)).hom zK) =
          ((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat
            (i := k) (i' := (k : ℤ)) rfl).hom x.1 :=
        congrArg _
          (K.iCycles_moduleCatCyclesMk (k : ℤ) x.1 ((k : ℤ) + 1) (CochainComplex.next ℤ k) hdK)
      calc (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
            (((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat rfl).hom.hom
              ((K.iCycles (k : ℤ)).hom zK))
          = (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
              (((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat rfl).hom
                x.1) :=
            congrArg (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom.hom hcy
        _ = e_k x.1 := by
          simp [e_k, complexDeRhamCochainEquiv, complexDeRhamCochainComplexXIso]; rfl
    have hmk : complexDeRhamClassOfIso E M k ⟨φv, hφ_cl⟩ =
        (complexDeRhamComplex 𝓘(ℝ, E) M).homologyπ k cyc :=
      HomologicalComplex.moduleCatCohomologyClassOfIso_eq_homologyπ
        (complexDeRhamComplex 𝓘(ℝ, E) M) (fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
        (complexClosedForms 𝓘(ℝ, E) M) (complexDeRhamComplexXIso 𝓘(ℝ, E))
        (mem_complexClosedForms_iff_d_eq_zero E M) ⟨φv, hφ_cl⟩ cyc hcyc
    have hz_ker : K.moduleCatKerHomologyClass (CochainComplex.next ℤ k) ⟨x.1, hdK⟩ =
        K.homologyπ (k : ℤ) zK := by
      rw [← K.moduleCatKerHomologyClass_moduleCatCyclesToKer (CochainComplex.next ℤ k) zK]
      congr 1; ext1
      exact ((K.coe_moduleCatCyclesToKer (k : ℤ) ((k : ℤ) + 1) zK).trans
        (K.iCycles_moduleCatCyclesMk (k : ℤ) x.1 ((k : ℤ) + 1) (CochainComplex.next ℤ k) hdK)).symm
    have hiso : (complexDeRhamComplex 𝓘(ℝ, E) M).homologyπ k cyc =
        isoH.hom ((HomologicalComplex.homologyMap (cochainSubcomplexι K F p) (k : ℤ)).hom
          (S.moduleCatKerHomologyClass (CochainComplex.next ℤ k) ⟨x, hdx⟩)) := by
      rw [h1]
      change (complexDeRhamComplex 𝓘(ℝ, E) M).homologyπ k cyc =
        isoH.hom (K.moduleCatKerHomologyClass (CochainComplex.next ℤ k) ⟨x.1, hdK⟩)
      rw [hz_ker]
      exact (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom
          ((complexDeRhamComplex 𝓘(ℝ, E) M).homologyπ_extendHomologyIso_hom
            ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl)) zK).symm
    rw [← complexDeRhamHomologyToMkEquiv_apply_classOfIso E M k ⟨φv, hφ_cl⟩, hmk, hiso]
    rfl
  · rintro ⟨φ, hφ_fil, rfl⟩
    let x : K.X (k : ℤ) := e_k.symm φ.1
    have hx_fil : x ∈ F p (k : ℤ) :=
      (mem_hodgeCochainFiltration_iff (E := E) (M := M) rfl).mpr
        (by simpa [x, e_k] using hφ_fil)
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    have hdx : (K.d (k : ℤ) ((k : ℤ) + 1)).hom x = 0 := by
      apply (complexDeRhamCochainEquiv E M hk1).injective
      rw [complexDeRhamCochainEquiv_d (E := E) (M := M) rfl hk1,
        LinearEquiv.apply_symm_apply, map_zero]
      exact (mem_complexClosedForms 𝓘(ℝ, E) φ.1).mp φ.2
    let z : K.cycles (k : ℤ) := K.moduleCatCyclesMk x ((k : ℤ) + 1) (CochainComplex.next ℤ k) hdx
    let w := S.moduleCatKerHomologyClass (CochainComplex.next ℤ k) ⟨⟨x, hx_fil⟩, Subtype.ext hdx⟩
    refine ⟨(HomologicalComplex.homologyMap (cochainSubcomplexι K F p) (k : ℤ)).hom w,
      ⟨w, rfl⟩, ?_⟩
    have h1 := HomologicalComplex.homologyMap_moduleCatKerHomologyClass (K := S) (L := K)
      (hm := CochainComplex.next ℤ k) (cochainSubcomplexι K F p) ⟨⟨x, hx_fil⟩, Subtype.ext hdx⟩
    have hz_ker : K.moduleCatKerHomologyClass (CochainComplex.next ℤ k) ⟨x, hdx⟩ =
        K.homologyπ (k : ℤ) z := by
      rw [← K.moduleCatKerHomologyClass_moduleCatCyclesToKer (CochainComplex.next ℤ k) z]
      congr 1; ext1
      exact ((K.coe_moduleCatCyclesToKer (k : ℤ) ((k : ℤ) + 1) z).trans
        (K.iCycles_moduleCatCyclesMk (k : ℤ) x ((k : ℤ) + 1) (CochainComplex.next ℤ k) hdx)).symm
    let cyc := ((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso ComplexShape.embeddingUpNat
      (j := k) (j' := (k : ℤ)) rfl).hom z
    have hcyc : (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
        ((complexDeRhamComplex 𝓘(ℝ, E) M).iCycles k cyc) = φ.1 := by
      have hc := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom
          ((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso_hom_iCycles
            ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl)) z
      change (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
        (((complexDeRhamComplex 𝓘(ℝ, E) M).iCycles k).hom
          (((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso ComplexShape.embeddingUpNat
            (j := k) (j' := (k : ℤ)) rfl).hom.hom z)) = φ.1
      rw [show ((complexDeRhamComplex 𝓘(ℝ, E) M).iCycles k).hom
          (((complexDeRhamComplex 𝓘(ℝ, E) M).extendCyclesIso ComplexShape.embeddingUpNat
            (j := k) (j' := (k : ℤ)) rfl).hom.hom z) =
          ((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat
            (i := k) (i' := (k : ℤ)) rfl).hom.hom ((K.iCycles (k : ℤ)).hom z) from hc]
      have hcy : ((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat
          (i := k) (i' := (k : ℤ)) rfl).hom.hom ((K.iCycles (k : ℤ)).hom z) =
          ((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat
            (i := k) (i' := (k : ℤ)) rfl).hom x :=
        congrArg _
          (K.iCycles_moduleCatCyclesMk (k : ℤ) x ((k : ℤ) + 1) (CochainComplex.next ℤ k) hdx)
      calc (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
            (((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat rfl).hom.hom
              ((K.iCycles (k : ℤ)).hom z))
          = (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom
              (((complexDeRhamComplex 𝓘(ℝ, E) M).extendXIso ComplexShape.embeddingUpNat rfl).hom
                x) :=
            congrArg (complexDeRhamComplexXIso 𝓘(ℝ, E) k).hom.hom hcy
        _ = e_k x := by
          simp [e_k, complexDeRhamCochainEquiv, complexDeRhamCochainComplexXIso]; rfl
        _ = φ.1 := e_k.apply_symm_apply φ.1
    have hmk : complexDeRhamClassOfIso E M k φ =
        (complexDeRhamComplex 𝓘(ℝ, E) M).homologyπ k cyc :=
      HomologicalComplex.moduleCatCohomologyClassOfIso_eq_homologyπ
        (complexDeRhamComplex 𝓘(ℝ, E) M) (fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
        (complexClosedForms 𝓘(ℝ, E) M) (complexDeRhamComplexXIso 𝓘(ℝ, E))
        (mem_complexClosedForms_iff_d_eq_zero E M) φ cyc hcyc
    have hiso : isoH.hom ((HomologicalComplex.homologyMap (cochainSubcomplexι K F p) (k : ℤ)).hom
        w) = complexDeRhamClassOfIso E M k φ := by
      rw [h1, hmk]
      change isoH.hom (K.moduleCatKerHomologyClass (CochainComplex.next ℤ k) ⟨x, hdx⟩) = _
      rw [hz_ker]
      exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom
          ((complexDeRhamComplex 𝓘(ℝ, E) M).homologyπ_extendHomologyIso_hom
            ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl)) z
    exact (congrArg eMk hiso).trans (complexDeRhamHomologyToMkEquiv_apply_classOfIso E M k φ)

end FrolicherComplex

section PageZeroAndOne

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma approxCoboundaryDenom_zero_eq (p q : ℤ) :
    approxCoboundaryDenom (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) 0 p q =
      hodgeCochainFiltration E M (p + 1) (p + q) := by
  let K := complexDeRhamCochainComplex E M
  let F := hodgeCochainFiltration E M
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hyF : y ∈ F (p + 1) ((p + 1) + (q - 1)) := (mem_approxCocycle_iff K F).mp hy |>.1
    exact (mem_hodgeCochainFiltration_XIsoOfEq (E := E) (M := M) _).mpr hyF
  · rintro _ ⟨w, hw, rfl⟩
    have hwF : w ∈ F (p + 1) ((p - 0 + 1) + (q + 0 - 2)) := by
      simpa using (mem_approxCocycle_iff K F).mp hw |>.1
    exact IsCochainFiltration.d_mem (p + 1) _ _ hwF
  · intro x hx
    have hx' : (K.XIsoOfEq (by lia : p + q = (p + 1) + (q - 1))).hom x ∈
        F (p + 1) ((p + 1) + (q - 1)) :=
      (mem_hodgeCochainFiltration_XIsoOfEq (E := E) (M := M) _).mpr hx
    refine Submodule.mem_sup_left ⟨(K.XIsoOfEq (by lia : p + q = (p + 1) + (q - 1))).hom x,
      ⟨hx', ?_⟩, ?_⟩
    · exact IsCochainFiltration.anti (by lia : (p + 1) + (0 - 1) ≤ p + 1) _
        (IsCochainFiltration.d_mem (p + 1) _ _ hx')
    · exact (ConcreteCategory.congr_hom
        (HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom K _ _) x).trans (by simp)

/-- **Part (1) of the Frölicher theorem**: canonical `ℂ`-linear isomorphism
`E_0^{p, q}(M) ≃ₗ[ℂ] Ω^{p, q}(M; ℂ)` for `p, q : ℕ`. -/
def frolicherPageZeroEquiv (p q : ℕ) :
    frolicherPage E M 0 p q ≃ₗ[ℂ] (ofComplexManifold E M).typeForms (F := ℂ) p q := by
  let K := complexDeRhamCochainComplex E M
  let F := hodgeCochainFiltration E M
  let e : ↥(K.X ((p : ℤ) + (q : ℤ))) ≃ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ (p + q) :=
    complexDeRhamCochainEquiv E M (Nat.cast_add p q)
  let Z0 := approxCocycle K F 0 (p : ℤ) (q : ℤ)
  let Φ : Z0 →ₗ[ℂ] (ofComplexManifold E M).typeForms (F := ℂ) p q :=
    (typeFormCast' (E := E) (M := M) (rfl : p + q = p + q)).comp (e.toLinearMap.comp Z0.subtype)
  have hΦ_surj : Function.Surjective Φ := fun ψ ↦ by
    have hψ_fil : ψ.1 ∈ hodgeFormFiltration E M p (p + q) :=
      mem_hodgeFormFiltration_of_isOfType (((ofComplexManifold E M).mem_typeForms p q _).mp ψ.2)
    have hxZ : e.symm ψ.1 ∈ Z0 := by
      change e.symm ψ.1 ∈ K.approxCocycle F 0 (p : ℤ) (q : ℤ)
      rw [approxCocycle_zero]
      exact (mem_hodgeCochainFiltration_iff (E := E) (M := M) (Nat.cast_add p q)).mpr
        (by simpa [e] using hψ_fil)
    refine ⟨⟨e.symm ψ.1, hxZ⟩, Subtype.ext ?_⟩
    simp only [Φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, coe_typeFormCast']
    have hψt : ψ.1.IsOfType (ofComplexManifold E M) p q :=
      ((ofComplexManifold E M).mem_typeForms p q _).mp ψ.2
    simpa using hψt.typeProjection_self
  have hΦ_ker : LinearMap.ker Φ =
      (approxCoboundaryDenom K F 0 (p : ℤ) (q : ℤ)).comap Z0.subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      approxCoboundaryDenom_zero_eq,
      mem_hodgeCochainFiltration_iff (E := E) (M := M) (Nat.cast_add p q)]
    have hxF : e x ∈ hodgeFormFiltration E M p (p + q) := by
      have hx' : x ∈ K.approxCocycle F 0 (p : ℤ) (q : ℤ) := hx
      rw [approxCocycle_zero] at hx'
      exact (mem_hodgeCochainFiltration_iff (E := E) (M := M) (Nat.cast_add p q)).mp hx'
    have hproj_iff : Φ ⟨x, hx⟩ = 0 ↔
        (ofComplexManifold E M).typeProjection (F := ℂ) p q (e x) = 0 := by
      simp only [Φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
        Subtype.ext_iff, Submodule.coe_zero, coe_typeFormCast']
      exact ⟨fun h ↦ by simpa using h, fun h ↦ by simp [h]⟩
    rw [hproj_iff]
    exact ⟨fun h ↦ mem_hodgeFormFiltration_succ_iff.mpr ⟨hxF, h⟩,
      fun h ↦ (mem_hodgeFormFiltration_succ_iff.mp h).2⟩
  exact (Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)

/-- Coercion of `frolicherPageZeroEquiv E M p q` on a quotient class in `E_0^{p, q}(M)`. -/
@[simp]
theorem coe_frolicherPageZeroEquiv_mk (p q : ℕ)
    (x : approxCocycle (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) 0 p q) :
    (frolicherPageZeroEquiv E M p q (cochainSpectralPageMk _ _ 0 p q x)).1 =
      (ofComplexManifold E M).typeProjection (F := ℂ) p q
        (complexDeRhamCochainEquiv E M (Nat.cast_add p q) x.1) := by
  change (typeFormCast' (E := E) (M := M) (rfl : p + q = p + q) _).1 = _
  rw [coe_typeFormCast']; rfl

/-- Under `frolicherPageZeroEquiv`, `d_0 : E_0^{p, q}(M) → E_0^{p, q+1}(M)` corresponds to
`∂̄_{p, q} : Ω^{p, q}(M; ℂ) → Ω^{p, q+1}(M; ℂ)`. -/
theorem frolicherPageZeroEquiv_frolicherDiff (p q : ℕ) (z : frolicherPage E M 0 p q) :
    frolicherPageZeroEquiv E M p (q + 1)
      (frolicherPageCongr E M rfl (Int.add_zero p) (by omega : (q : ℤ) - 0 + 1 = (q + 1 : ℕ))
        (frolicherDiff E M 0 p q z)) =
      (ofComplexManifold E M).delBarType p q (frolicherPageZeroEquiv E M p q z) := by
  let φ := frolicherPageZeroEquiv E M p q z
  let e_pq := complexDeRhamCochainEquiv E M (Nat.cast_add p q)
  have hxZ : e_pq.symm φ.1 ∈
      approxCocycle (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) 0 p q := by
    rw [approxCocycle_zero]
    exact (mem_hodgeCochainFiltration_iff (E := E) (M := M) (Nat.cast_add p q)).mpr
      (by simpa [e_pq] using
        mem_hodgeFormFiltration_of_isOfType (((ofComplexManifold E M).mem_typeForms p q _).mp φ.2))
  have hz_eq : z = cochainSpectralPageMk _ _ 0 p q ⟨e_pq.symm φ.1, hxZ⟩ := by
    apply (frolicherPageZeroEquiv E M p q).injective
    ext1
    change φ.1 = _
    rw [coe_frolicherPageZeroEquiv_mk]
    simp only [LinearEquiv.apply_symm_apply, e_pq]
    exact (((ofComplexManifold E M).mem_typeForms p q _).mp φ.2).typeProjection_self.symm
  rw [hz_eq, cochainSpectralPageDiff_mk, frolicherPageCongr_mk]
  ext1
  have h1 : ((p + q + 1 : ℕ) : ℤ) = (p : ℤ) + 0 + (q - 0 + 1) := by push_cast; omega
  have hφt : φ.1.IsOfType (ofComplexManifold E M) p q :=
    ((ofComplexManifold E M).mem_typeForms p q _).mp φ.2
  rw [coe_frolicherPageZeroEquiv_mk, complexDeRhamCochainEquiv_XIsoOfEq
    h1 (Nat.cast_add p (q + 1)) (by omega),
    complexDeRhamCochainEquiv_d (Nat.cast_add p q) h1,
    LinearEquiv.apply_symm_apply, coe_delBarType, coe_frolicherPageZeroEquiv_mk,
    typeProjection_cast']
  change (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
      (by omega : p + q + 1 = p + (q + 1)))
      ((ofComplexManifold E M).typeProjection p (q + 1) ((mextDerivₗ 𝓘(ℝ, E) (p + q)) φ.1)) =
    (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
      (by omega : p + q + 1 = p + (q + 1)))
      ((ofComplexManifold E M).delBar ((ofComplexManifold E M).typeProjection p q
        (e_pq (e_pq.symm φ.1))))
  rw [e_pq.apply_symm_apply, hφt.typeProjection_self,
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, map_add,
    hφt.del.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega),
    map_zero, zero_add, hφt.delBar.typeProjection_self]

/-- `∂_{p, q}` descends to a `ℂ`-linear differential `H^{p, q}_{∂bar}(M; ℂ) →ₗ[ℂ]
H^{p+1, q}_{∂bar}(M; ℂ)` via `∂̄ ∂ = - ∂ ∂̄`. -/
def dolbeaultDelMap (p q : ℕ) :
    dolbeaultCohomology E M ℂ p q →ₗ[ℂ] dolbeaultCohomology E M ℂ (p + 1) q :=
  (dolbeaultCohomology.mk (E := E) (M := M) (F := ℂ) p q).liftOfSurjective
    (dolbeaultCohomology.mk_surjective p q)
    ⟨(dolbeaultCohomology.mk (p + 1) q).comp
      (((ofComplexManifold E M).delType (F := ℂ) p q ∘ₗ
          (Dolbeault.closedForms E M ℂ p q).subtype).codRestrict
        (Dolbeault.closedForms E M ℂ (p + 1) q) fun φ ↦ by
          rw [Dolbeault.mem_closedForms, LinearMap.comp_apply, Submodule.coe_subtype, coe_delType]
          have hbar : (ofComplexManifold E M).delBar φ.1.1 = 0 :=
            (Dolbeault.mem_closedForms p q φ.1).mp φ.2
          rw [delBar_cast', delBar_del_ofComplexManifold, hbar, map_zero, neg_zero, map_zero]),
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, dolbeaultCohomology.mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, dolbeaultCohomology.mk_eq_zero_iff]
        change (ofComplexManifold E M).delType (F := ℂ) p q φ.1 ∈
          Dolbeault.exactForms E M ℂ (p + 1) q
        cases q with
        | zero =>
          rw [Dolbeault.exactForms_zero, Submodule.mem_bot] at hφ
          rw [hφ, map_zero]; exact zero_mem _
        | succ q' =>
          rw [Dolbeault.mem_exactForms_succ] at hφ ⊢
          obtain ⟨ψ, hψ⟩ := hφ
          refine ⟨-((ofComplexManifold E M).delType p q' ψ), ?_⟩
          rw [Submodule.coe_neg, map_neg, coe_delType, coe_delType, delBar_cast',
            delBar_del_ofComplexManifold, hψ, map_neg, InvolutiveNeg.neg_neg]⟩

/-- Evaluation of `dolbeaultDelMap E M p q` on a Dolbeault cohomology class `[φ]_{∂bar}`. -/
@[simp, grind =]
theorem dolbeaultDelMap_mk (p q : ℕ) (φ : Dolbeault.closedForms E M ℂ p q) :
    dolbeaultDelMap E M p q (dolbeaultCohomology.mk p q φ) =
      dolbeaultCohomology.mk (p + 1) q
        ⟨(ofComplexManifold E M).delType p q φ.1, by
          rw [Dolbeault.mem_closedForms, coe_delType, delBar_cast', delBar_del_ofComplexManifold,
            (Dolbeault.mem_closedForms p q φ.1).mp φ.2, map_zero, neg_zero, map_zero]⟩ := by
  rw [dolbeaultDelMap]
  exact LinearMap.equivOfSurjective_apply
    (dolbeaultCohomology.mk_surjective p q) _

variable {E M}

private lemma typeProjection_delBar_of_mem_hodgeFormFiltration {p q : ℕ}
    {η : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)} (hη : η ∈ hodgeFormFiltration E M p (p + q)) :
    (ofComplexManifold E M).typeProjection (F := ℂ) p (q + 1) (mextDerivₗ 𝓘(ℝ, E) (p + q) η) =
      (ofComplexManifold E M).delBar
        ((ofComplexManifold E M).typeProjection (F := ℂ) p q η) := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, typeProjection_delBar]
  have h1 : (ofComplexManifold E M).typeProjection (F := ℂ) p (q + 1)
      ((ofComplexManifold E M).del η) = 0 := by
    cases p with
    | zero => exact (ofComplexManifold E M).typeProjection_zero_left_del_eq_zero (q + 1) η
    | succ p' => rw [typeProjection_del, hη p' (q + 1) (by omega) (by omega), map_zero]
  rw [h1, zero_add]

private lemma mem_approxCocycle_one_iff {p q : ℕ}
    {x : (complexDeRhamCochainComplex E M).X ((p : ℤ) + (q : ℤ))} :
    x ∈ approxCocycle (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) 1 p q ↔
      complexDeRhamCochainEquiv E M (Nat.cast_add p q) x ∈ hodgeFormFiltration E M p (p + q) ∧
        (ofComplexManifold E M).delBar
          ((ofComplexManifold E M).typeProjection (F := ℂ) p q
            (complexDeRhamCochainEquiv E M (Nat.cast_add p q) x)) = 0 := by
  rw [mem_approxCocycle_iff, mem_hodgeCochainFiltration_iff (Nat.cast_add p q),
    mem_hodgeCochainFiltration_iff (by push_cast; rfl : ((p + q + 1 : ℕ) : ℤ) = (p : ℤ) + q + 1),
    complexDeRhamCochainEquiv_d (Nat.cast_add p q) (by push_cast; rfl)]
  refine and_congr_right fun hxF ↦ ⟨fun hd ↦ ?_, fun hbar r s hrs hrp ↦ ?_⟩
  · have h0 := hd p (q + 1) (by omega) (by omega)
    rwa [typeProjection_delBar_of_mem_hodgeFormFiltration hxF] at h0
  · rcases eq_or_lt_of_le (Int.lt_add_one_iff.mp hrp) with hrp' | hrlt
    · obtain rfl : r = p := Int.ofNat.inj hrp'
      cases s with
      | zero => exact absurd hrs (by omega)
      | succ s' =>
        obtain rfl : s' = q := by omega
        rwa [typeProjection_delBar_of_mem_hodgeFormFiltration hxF]
    · exact mextDerivₗ_mem_hodgeFormFiltration hxF r s hrs hrlt

private lemma mem_approxCoboundaryDenom_one_iff {p q : ℕ}
    {x : (complexDeRhamCochainComplex E M).X ((p : ℤ) + (q : ℤ))} :
    x ∈ approxCoboundaryDenom (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M)
        1 p q ↔
      (∃ y ∈ hodgeFormFiltration E M (p + 1) (p + q),
        ∃ w ∈ hodgeFormFiltration E M p (p + q - 1),
          complexDeRhamCochainEquiv E M (Nat.cast_add p q) x =
            if hq : q = 0 then y else y + LinearEquiv.cast (R := ℝ)
              (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by have := Nat.pos_of_ne_zero hq; omega)
              (mextDerivₗ 𝓘(ℝ, E) (p + q - 1) w)) := by
  let K := complexDeRhamCochainComplex E M
  let F := hodgeCochainFiltration E M
  let e := complexDeRhamCochainEquiv E M (Nat.cast_add p q)
  constructor
  · intro hx
    rw [approxCoboundaryDenom_def, Submodule.mem_sup] at hx
    rcases hx with ⟨y', ⟨y, hy, rfl⟩, w', ⟨w, hw, rfl⟩, hyw⟩
    have hyF : (K.XIsoOfEq (by lia : (p + 1 : ℤ) + (q - 1) = p + q)).hom y ∈ F (p + 1) _ :=
      (mem_hodgeCochainFiltration_XIsoOfEq (E := E) (M := M) _).mpr
        (by simpa using (mem_approxCocycle_iff K F).mp hy |>.1)
    have hyF' : e ((K.XIsoOfEq (by lia : (p + 1 : ℤ) + (q - 1) = p + q)).hom y) ∈
        hodgeFormFiltration E M (p + 1) (p + q) :=
      (mem_hodgeCochainFiltration_iff (Nat.cast_add p q)).mp hyF
    have hwF : w ∈ F p ((p : ℤ) - 1 + 1 + ((q : ℤ) + 1 - 2)) := by
      simpa using (mem_approxCocycle_iff K F).mp hw |>.1
    by_cases hq : q = 0
    · subst hq
      have hw0 : w = 0 := by
        by_cases hp : p = 0
        · subst hp
          have := subsingleton_complexDeRhamCochainComplex_of_neg (E := E) (M := M)
            (n := (0 : ℤ) - 1 + 1 + ((0 : ℤ) + 1 - 2)) (by omega)
          exact Subsingleton.elim w 0
        · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
          have hpn : ((p' : ℕ) : ℤ) = (p' + 1 : ℤ) - 1 + 1 + ((0 : ℤ) + 1 - 2) := by
            push_cast; omega
          have hwF' := (mem_hodgeCochainFiltration_iff hpn).mp hwF
          rw [hodgeFormFiltration_of_gt (by omega), Submodule.mem_bot] at hwF'
          exact (complexDeRhamCochainEquiv E M hpn).injective (hwF'.trans (map_zero _).symm)
      refine ⟨e ((K.XIsoOfEq _).hom y), hyF', 0, zero_mem _, ?_⟩
      simp only [↓reduceDIte]
      change e x = e ((K.XIsoOfEq _).hom y)
      congr 1
      rw [← hyw, hw0, map_zero, add_zero]
    · have hmn : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) - 1 + 1 + ((q : ℤ) + 1 - 2) := by omega
      have hmn1 : ((p + q - 1 + 1 : ℕ) : ℤ) = (p : ℤ) + q := by omega
      refine ⟨e ((K.XIsoOfEq _).hom y), hyF',
        complexDeRhamCochainEquiv E M hmn w,
        (mem_hodgeCochainFiltration_iff hmn).mp hwF, ?_⟩
      simp only [hq, ↓reduceDIte, ← hyw, map_add]
      congr 1
      have hxi : (K.XIsoOfEq (rfl : (p : ℤ) + q = p + q)).hom ((K.d _ ((p : ℤ) + q)).hom w) =
          (K.d _ ((p : ℤ) + q)).hom w := by simp
      change e ((K.d _ ((p : ℤ) + q)).hom w) = _
      rw [← hxi, complexDeRhamCochainEquiv_XIsoOfEq hmn1 (Nat.cast_add p q) rfl,
        complexDeRhamCochainEquiv_d hmn hmn1]
  · rintro ⟨y, hy, w, hw, hx⟩
    have hy' : e.symm y ∈
        (approxCocycle K F 0 ((p : ℤ) + 1) ((q : ℤ) - 1)).map
          (K.XIsoOfEq (by omega)).hom.hom := by
      refine ⟨(K.XIsoOfEq (by omega : (p : ℤ) + q = ((p : ℤ) + 1) + ((q : ℤ) - 1))).hom
        (e.symm y), ?_, ?_⟩
      · rw [approxCocycle_zero]
        exact (mem_hodgeCochainFiltration_XIsoOfEq (E := E) (M := M) _).mpr
          ((mem_hodgeCochainFiltration_iff (Nat.cast_add p q)).mpr (by simpa [e] using hy))
      · exact (LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom K _ _))
          (e.symm y)).trans (by simp)
    by_cases hq : q = 0
    · simp only [hq, ↓reduceDIte] at hx
      have hxy : x = e.symm y := e.injective (by simpa [e] using hx)
      rw [hxy]; exact Submodule.mem_sup_left hy'
    · simp only [hq, ↓reduceDIte] at hx
      have hmn : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) - 1 + 1 + ((q : ℤ) + 1 - 2) := by omega
      have hmn1 : ((p + q - 1 + 1 : ℕ) : ℤ) = (p : ℤ) + q := by omega
      let wK := (complexDeRhamCochainEquiv E M hmn).symm w
      have hwZ : wK ∈ approxCocycle K F 0 ((p : ℤ) - 1 + 1) ((q : ℤ) + 1 - 2) := by
        rw [approxCocycle_zero]
        exact (mem_hodgeCochainFiltration_iff hmn).mpr (by simpa [wK] using hw)
      have hdw : e ((K.d _ ((p : ℤ) + q)).hom wK) =
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by omega)
            (mextDerivₗ 𝓘(ℝ, E) (p + q - 1) w) := by
        have hxi : (K.XIsoOfEq (rfl : (p : ℤ) + q = p + q)).hom ((K.d _ _).hom wK) =
            (K.d _ _).hom wK := by simp
        rw [← hxi, complexDeRhamCochainEquiv_XIsoOfEq hmn1 (Nat.cast_add p q) rfl,
          complexDeRhamCochainEquiv_d hmn hmn1, LinearEquiv.apply_symm_apply]
      have hxy : x = e.symm y + (K.d _ ((p : ℤ) + q)).hom wK := by
        apply e.injective
        rw [map_add, LinearEquiv.apply_symm_apply, hdw, hx]
      rw [hxy]
      exact Submodule.add_mem_sup hy' ⟨wK, hwZ, rfl⟩

variable (E M)

/-- **Part (2) of the Frölicher theorem**: canonical `ℂ`-linear isomorphism
`E_1^{p, q}(M) ≃ₗ[ℂ] H^{p, q}_{∂bar}(M; ℂ)` for `p, q : ℕ`. -/
def frolicherPageOneEquiv (p q : ℕ) :
    frolicherPage E M 1 p q ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q := by
  let K := complexDeRhamCochainComplex E M
  let F := hodgeCochainFiltration E M
  let e := complexDeRhamCochainEquiv E M (Nat.cast_add p q)
  let Z1 := approxCocycle K F 1 (p : ℤ) (q : ℤ)
  let proj : Z1 →ₗ[ℂ] Dolbeault.closedForms E M ℂ p q :=
    { toFun x := ⟨typeFormCast' (E := E) (M := M) (rfl : p + q = p + q) (e x.1), by
        rw [Dolbeault.mem_closedForms, coe_typeFormCast', delBar_cast']
        have := (mem_approxCocycle_one_iff (E := E) (M := M)).mp x.2 |>.2
        simp [e, this]⟩
      map_add' x₁ x₂ := by ext1; simp [map_add]
      map_smul' c x := by ext1; simp [map_smul] }
  let Φ : Z1 →ₗ[ℂ] dolbeaultCohomology E M ℂ p q :=
    (dolbeaultCohomology.mk (E := E) (M := M) (F := ℂ) p q).comp proj
  have hΦ_surj : Function.Surjective Φ := fun c ↦ by
    obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective (E := E) (M := M) (F := ℂ) p q c
    have hxF : φ.1.1 ∈ hodgeFormFiltration E M p (p + q) :=
      mem_hodgeFormFiltration_of_isOfType (((ofComplexManifold E M).mem_typeForms p q _).mp φ.1.2)
    have hbar : (ofComplexManifold E M).delBar
        ((ofComplexManifold E M).typeProjection (F := ℂ) p q φ.1.1) = 0 := by
      have hφt : φ.1.1.IsOfType (ofComplexManifold E M) p q :=
        ((ofComplexManifold E M).mem_typeForms p q _).mp φ.1.2
      rw [hφt.typeProjection_self]
      exact (Dolbeault.mem_closedForms p q φ.1).mp φ.2
    have hxZ : e.symm φ.1.1 ∈ Z1 := (mem_approxCocycle_one_iff (E := E) (M := M)).mpr
      ⟨by simpa [e] using hxF, by simpa [e] using hbar⟩
    refine ⟨⟨e.symm φ.1.1, hxZ⟩, ?_⟩
    change dolbeaultCohomology.mk p q _ = dolbeaultCohomology.mk p q φ
    congr 1; ext1; ext1
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    have hself := (((ofComplexManifold E M).mem_typeForms p q _).mp φ.1.2).typeProjection_self
    change (typeFormCast' (E := E) (M := M) (rfl : p + q = p + q) φ.1.1).1 = φ.1.1
    rw [coe_typeFormCast', hself]; rfl
  have hΦ_ker : LinearMap.ker Φ =
      (approxCoboundaryDenom K F 1 (p : ℤ) (q : ℤ)).comap Z1.subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.comp_apply,
      dolbeaultCohomology.mk_eq_zero_iff, mem_approxCoboundaryDenom_one_iff]
    have hx1 := (mem_approxCocycle_one_iff (E := E) (M := M)).mp hx
    constructor
    · intro hEx
      cases q with
      | zero =>
        rw [Dolbeault.exactForms_zero, Submodule.mem_bot] at hEx
        have hproj0 : (ofComplexManifold E M).typeProjection (F := ℂ) p 0 (e x) = 0 := by
          have := congrArg (fun g : (ofComplexManifold E M).typeForms (F := ℂ) p 0 ↦ g.1) hEx
          change (typeFormCast' (E := E) (M := M) (rfl : p + 0 = p + 0) (e x)).1 = 0 at this
          rw [coe_typeFormCast'] at this
          exact (LinearEquiv.cast (R := ℝ)
            (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) rfl).injective (this.trans (map_zero _).symm)
        exact ⟨e x, mem_hodgeFormFiltration_succ_iff.mpr ⟨hx1.1, hproj0⟩, 0, zero_mem _, rfl⟩
      | succ q' =>
        rw [Dolbeault.mem_exactForms_succ] at hEx
        obtain ⟨ψ, hψ⟩ := hEx
        let ξ : SmoothForm 𝓘(ℝ, E) M ℂ (p + (q' + 1) - 1) :=
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by omega) ψ.1
        have hξ_type : ξ.IsOfType (ofComplexManifold E M) p q' :=
          (((ofComplexManifold E M).mem_typeForms p q' _).mp ψ.2).cast (by omega)
        have hξF : ξ ∈ hodgeFormFiltration E M p (p + (q' + 1) - 1) :=
          mem_hodgeFormFiltration_of_isOfType hξ_type
        let dξ : SmoothForm 𝓘(ℝ, E) M ℂ (p + (q' + 1)) :=
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by omega)
            (mextDerivₗ 𝓘(ℝ, E) (p + (q' + 1) - 1) ξ)
        have hyF : e x - dξ ∈ hodgeFormFiltration E M (p + 1) (p + (q' + 1)) := by
          refine mem_hodgeFormFiltration_succ_iff.mpr ⟨sub_mem hx1.1 ?_, ?_⟩
          · rw [mem_hodgeFormFiltration_cast]; exact mextDerivₗ_mem_hodgeFormFiltration hξF
          · have hdξ : dξ =
                (ofComplexManifold E M).del ψ.1 + (ofComplexManifold E M).delBar ψ.1 := by
              simp only [dξ, ξ]
              rw [mextDerivₗ_castForm, SmoothForm.cast_cast,
                mextDerivₗ_eq_del_add_delBar_ofComplexManifold]
              cases (show p + (q' + 1) - 1 = p + q' from by omega) with
              | refl => simp
            have hψt : ψ.1.IsOfType (ofComplexManifold E M) p q' :=
              ((ofComplexManifold E M).mem_typeForms p q' _).mp ψ.2
            have hdel0 : (ofComplexManifold E M).typeProjection (F := ℂ) p (q' + 1)
                ((ofComplexManifold E M).del ψ.1) = 0 :=
              hψt.del.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega)
            have hbar_eq : (ofComplexManifold E M).typeProjection (F := ℂ) p (q' + 1)
                ((ofComplexManifold E M).delBar ψ.1) = (ofComplexManifold E M).delBar ψ.1 :=
              hψt.delBar.typeProjection_self
            have hη_eq : (ofComplexManifold E M).typeProjection (F := ℂ) p (q' + 1) (e x) =
                (ofComplexManifold E M).delBar ψ.1 := by
              simpa [proj, coe_typeFormCast', coe_delBarType] using hψ.symm
            rw [map_sub, hdξ, map_add, hdel0, hbar_eq, zero_add, hη_eq, sub_self]
        refine ⟨e x - dξ, hyF, ξ, hξF, ?_⟩
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        abel
    · rintro ⟨y, hyF, w, hwF, hxy⟩
      cases q with
      | zero =>
        simp only [↓reduceDIte] at hxy
        rw [Dolbeault.exactForms_zero, Submodule.mem_bot]
        ext1
        have heq : e x = y := hxy
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, coe_typeFormCast', Submodule.coe_zero,
          heq, hyF p 0 rfl (by omega), map_zero]
      | succ q' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte] at hxy
        rw [Dolbeault.mem_exactForms_succ]
        let w' : SmoothForm 𝓘(ℝ, E) M ℂ (p + q') :=
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (by omega) w
        have hw'F : w' ∈ hodgeFormFiltration E M p (p + q') := by
          simpa [w', mem_hodgeFormFiltration_cast] using hwF
        refine ⟨typeFormCast' (E := E) (M := M) (rfl : p + q' = p + q') w', ?_⟩
        have hdw : LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
            (by omega : p + (q' + 1) - 1 + 1 = p + (q' + 1))
            (mextDerivₗ 𝓘(ℝ, E) (p + (q' + 1) - 1) w) = mextDerivₗ 𝓘(ℝ, E) (p + q') w' := by
          simp only [w']
          rw [mextDerivₗ_castForm]
        have heq : e x = y + mextDerivₗ 𝓘(ℝ, E) (p + q') w' := by
          change e x = y + _ at hxy
          rw [hdw] at hxy
          exact hxy
        change (ofComplexManifold E M).delBar
            (typeFormCast' (E := E) (M := M) (rfl : p + q' = p + q') w').1 =
          (typeFormCast' (E := E) (M := M) (rfl : p + (q' + 1) = p + (q' + 1)) (e x)).1
        rw [coe_typeFormCast', coe_typeFormCast', delBar_cast', heq, map_add,
          hyF p (q' + 1) rfl (by omega), zero_add,
          typeProjection_delBar_of_mem_hodgeFormFiltration hw'F]
  exact (Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)

/-- Evaluation of `frolicherPageOneEquiv E M p q` on a quotient class in `E_1^{p, q}(M)`. -/
@[simp]
theorem frolicherPageOneEquiv_mk (p q : ℕ)
    (x : approxCocycle (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) 1 p q) :
    frolicherPageOneEquiv E M p q (cochainSpectralPageMk _ _ 1 p q x) =
      dolbeaultCohomology.mk p q
        ⟨⟨(ofComplexManifold E M).typeProjection (F := ℂ) p q
            (complexDeRhamCochainEquiv E M (Nat.cast_add p q) x.1),
          ((ofComplexManifold E M).mem_typeForms p q _).mpr
            ((ofComplexManifold E M).isOfType_typeProjection rfl _)⟩, by
          rw [Dolbeault.mem_closedForms]
          exact (mem_approxCocycle_one_iff (E := E) (M := M)).mp x.2 |>.2⟩ := by
  change dolbeaultCohomology.mk p q _ = dolbeaultCohomology.mk p q _
  congr 1

/-- Under `frolicherPageOneEquiv`, `d_1 : E_1^{p, q}(M) → E_1^{p+1, q}(M)` corresponds to
`dolbeaultDelMap E M p q` (`[φ]_{∂bar} ↦ [∂ φ]_{∂bar}`). -/
theorem frolicherPageOneEquiv_frolicherDiff (p q : ℕ) (z : frolicherPage E M 1 p q) :
    frolicherPageOneEquiv E M (p + 1) q
      (frolicherPageCongr E M rfl (by omega : (p : ℤ) + 1 = (p + 1 : ℕ))
        (by omega : (q : ℤ) - 1 + 1 = q) (frolicherDiff E M 1 p q z)) =
      dolbeaultDelMap E M p q (frolicherPageOneEquiv E M p q z) := by
  obtain ⟨φ, hφ⟩ :=
    dolbeaultCohomology.mk_surjective (E := E) (M := M) (F := ℂ) p q
      (frolicherPageOneEquiv E M p q z)
  rw [← hφ]
  let e_pq := complexDeRhamCochainEquiv E M (Nat.cast_add p q)
  have hφt : φ.1.1.IsOfType (ofComplexManifold E M) p q :=
    ((ofComplexManifold E M).mem_typeForms p q _).mp φ.1.2
  have hbar : (ofComplexManifold E M).delBar φ.1.1 = 0 :=
    (Dolbeault.mem_closedForms p q φ.1).mp φ.2
  have hxZ : e_pq.symm φ.1.1 ∈
      approxCocycle (complexDeRhamCochainComplex E M) (hodgeCochainFiltration E M) 1 p q :=
    (mem_approxCocycle_one_iff (E := E) (M := M)).mpr
      ⟨by simpa [e_pq] using mem_hodgeFormFiltration_of_isOfType hφt,
        by simpa [e_pq, hφt.typeProjection_self] using hbar⟩
  have hz_eq : z = cochainSpectralPageMk _ _ 1 p q ⟨e_pq.symm φ.1.1, hxZ⟩ := by
    apply (frolicherPageOneEquiv E M p q).injective
    rw [← hφ, frolicherPageOneEquiv_mk]
    congr 1; ext1; ext1
    change φ.1.1 = (ofComplexManifold E M).typeProjection (F := ℂ) p q
      (e_pq (e_pq.symm φ.1.1))
    rw [e_pq.apply_symm_apply, hφt.typeProjection_self]
  rw [hz_eq, cochainSpectralPageDiff_mk, frolicherPageCongr_mk, frolicherPageOneEquiv_mk,
    dolbeaultDelMap_mk]
  congr 1; ext1; ext1
  have h1 : ((p + q + 1 : ℕ) : ℤ) = (p : ℤ) + 1 + (q - 1 + 1) := by push_cast; omega
  change (ofComplexManifold E M).typeProjection (F := ℂ) (p + 1) q _ =
    ((ofComplexManifold E M).delType (F := ℂ) p q φ.1).1
  rw [complexDeRhamCochainEquiv_XIsoOfEq h1 (Nat.cast_add (p + 1) q) (by omega),
    typeProjection_cast',
    complexDeRhamCochainEquiv_d (Nat.cast_add p q) h1,
    LinearEquiv.apply_symm_apply, coe_delType]
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hbar, add_zero, hφt.del.typeProjection_self]

end PageZeroAndOne

section DdbarDegeneration

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma delType_typeFormCast_mem_bottChern_exactForms [IsDdbarManifold E M]
    (p₀ q₀ : ℕ) {r : ℤ} (hr : 1 ≤ r) {η : SmoothForm 𝓘(ℝ, E) M ℂ (p₀ + q₀)}
    (hηF : η ∈ hodgeFormFiltration E M p₀ (p₀ + q₀))
    (hdηF : mextDerivₗ 𝓘(ℝ, E) (p₀ + q₀) η ∈
      hodgeFormFiltration E M ((p₀ : ℤ) + r) (p₀ + q₀ + 1)) :
    (ofComplexManifold E M).delBar
        (typeFormCast' (E := E) (M := M) (rfl : p₀ + q₀ = p₀ + q₀) η).1 = 0 ∧
      (ofComplexManifold E M).delType p₀ q₀
        (typeFormCast' (E := E) (M := M) (rfl : p₀ + q₀ = p₀ + q₀) η) ∈
        BottChern.exactForms E M ℂ (p₀ + 1) q₀ := by
  let α₀ : (ofComplexManifold E M).typeForms (F := ℂ) p₀ q₀ :=
    typeFormCast' (E := E) (M := M) (rfl : p₀ + q₀ = p₀ + q₀) η
  have hbar_α₀ : (ofComplexManifold E M).delBar α₀.1 = 0 := by
    have h0 := hdηF p₀ (q₀ + 1) (by omega) (by omega)
    rw [typeProjection_delBar_of_mem_hodgeFormFiltration (E := E) (M := M) hηF] at h0
    simpa [α₀, coe_typeFormCast'] using h0
  let γ := (ofComplexManifold E M).delType p₀ q₀ α₀
  have hγ_bc : γ ∈ BottChern.closedForms E M ℂ (p₀ + 1) q₀ := by
    rw [BottChern.closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    refine ⟨LinearMap.congr_fun
      (delType_comp_delType (E := E) (M := M) (F := ℂ) p₀ q₀) α₀, Subtype.ext ?_⟩
    rw [coe_delBarType, coe_delType, delBar_cast, delBar_del_ofComplexManifold,
      hbar_α₀, map_zero, neg_zero, map_zero, Submodule.coe_zero]
  refine ⟨hbar_α₀, ?_⟩
  rw [← IsDdbarManifold.closedForms_inf_delExactForms_eq (E := E) (M := M) (p₀ + 1) q₀,
    Submodule.mem_inf]
  exact ⟨hγ_bc, (Aeppli.mem_delExactForms_succ p₀ q₀ γ).mpr ⟨α₀, rfl⟩⟩

private lemma exists_mem_hodgeFormFiltration_succ_mextDeriv_eq [IsDdbarManifold E M]
    (p₀ q₀ : ℕ) {r : ℤ} (hr : 1 ≤ r) {η : SmoothForm 𝓘(ℝ, E) M ℂ (p₀ + q₀)}
    (hηF : η ∈ hodgeFormFiltration E M p₀ (p₀ + q₀))
    (hdηF : mextDerivₗ 𝓘(ℝ, E) (p₀ + q₀) η ∈
      hodgeFormFiltration E M ((p₀ : ℤ) + r) (p₀ + q₀ + 1)) :
    ∃ η_rem ∈ hodgeFormFiltration E M ((p₀ : ℤ) + 1) (p₀ + q₀),
      mextDerivₗ 𝓘(ℝ, E) (p₀ + q₀) η_rem = mextDerivₗ 𝓘(ℝ, E) (p₀ + q₀) η := by
  rcases q₀ with _ | q'
  · obtain ⟨hbar_α₀, hγ0⟩ :=
      delType_typeFormCast_mem_bottChern_exactForms p₀ 0 hr hηF hdηF
    let α₀ : (ofComplexManifold E M).typeForms (F := ℂ) p₀ 0 :=
      typeFormCast' (E := E) (M := M) (rfl : p₀ + 0 = p₀ + 0) η
    rw [BottChern.exactForms_zero_right, Submodule.mem_bot] at hγ0
    have hdel_α₀ : (ofComplexManifold E M).del α₀.1 = 0 := by
      have h0 : ((ofComplexManifold E M).delType p₀ 0 α₀ :
          SmoothForm 𝓘(ℝ, E) M ℂ (p₀ + 1 + 0)) = 0 := congrArg Subtype.val hγ0
      rw [coe_delType] at h0
      exact (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
        (by omega : p₀ + 0 + 1 = p₀ + 1 + 0)).injective (h0.trans (map_zero _).symm)
    have hbar_α₀' : (ofComplexManifold E M).delBar α₀.1 = 0 := hbar_α₀
    have hd_α₀ : mextDerivₗ 𝓘(ℝ, E) (p₀ + 0) α₀.1 = 0 := by
      rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hdel_α₀, hbar_α₀']
      exact add_zero 0
    refine ⟨η - α₀.1, mem_hodgeFormFiltration_succ_iff.mpr ⟨sub_mem hηF ?_, ?_⟩, ?_⟩
    · exact mem_hodgeFormFiltration_of_isOfType
        (((ofComplexManifold E M).mem_typeForms p₀ 0 _).mp α₀.2)
    · have hαt : α₀.1.IsOfType (ofComplexManifold E M) p₀ 0 :=
        ((ofComplexManifold E M).mem_typeForms p₀ 0 _).mp α₀.2
      have hα₀_eq : (ofComplexManifold E M).typeProjection (F := ℂ) p₀ 0 η = α₀.1 := by
        dsimp only [α₀]
        rw [coe_typeFormCast']
        rfl
      rw [map_sub, hαt.typeProjection_self, hα₀_eq, sub_self]
    · rw [map_sub, hd_α₀, sub_zero]
  · let α₀ : (ofComplexManifold E M).typeForms (F := ℂ) p₀ (q' + 1) :=
      typeFormCast' (E := E) (M := M) (rfl : p₀ + (q' + 1) = p₀ + (q' + 1)) η
    obtain ⟨hbar_α₀, hγ_exact⟩ :=
      delType_typeFormCast_mem_bottChern_exactForms p₀ (q' + 1) hr hηF hdηF
    obtain ⟨β, hβ'⟩ := (BottChern.mem_exactForms_succ_succ p₀ q' _).mp hγ_exact
    let α₀' : (ofComplexManifold E M).typeForms (F := ℂ) p₀ (q' + 1) :=
      α₀ - (ofComplexManifold E M).delBarType p₀ q' β
    have hdel_α₀' : (ofComplexManifold E M).del α₀'.1 = 0 := by
      rw [Submodule.coe_sub, map_sub, coe_delBarType]
      have hval := congrArg (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
        (by omega : p₀ + 1 + (q' + 1) = p₀ + (q' + 1) + 1)) (congrArg Subtype.val hβ')
      have hβeq : (ofComplexManifold E M).del ((ofComplexManifold E M).delBar β.1) =
          (ofComplexManifold E M).del α₀.1 := by
        simpa [α₀, coe_delDelBarType, coe_delType, SmoothForm.cast_cast] using hval
      rw [hβeq, sub_self]
    have hbar_α₀' : (ofComplexManifold E M).delBar α₀'.1 = 0 := by
      rw [Submodule.coe_sub, map_sub, hbar_α₀, zero_sub, neg_eq_zero,
        coe_delBarType, delBar_delBar_ofComplexManifold]
    have hd_α₀' : mextDerivₗ 𝓘(ℝ, E) (p₀ + (q' + 1)) α₀'.1 = 0 := by
      rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hdel_α₀', hbar_α₀', add_zero]
    let dβ : SmoothForm 𝓘(ℝ, E) M ℂ (p₀ + (q' + 1)) := mextDerivₗ 𝓘(ℝ, E) (p₀ + q') β.1
    have hd_dβ : mextDerivₗ 𝓘(ℝ, E) (p₀ + (q' + 1)) dβ = 0 :=
      (LinearMap.comp_apply _ _ β.1).symm.trans
        (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, E) (M := M) (F := ℂ) (p₀ + q')) β.1)
    have hrem_mem : η - α₀'.1 - dβ ∈
        hodgeFormFiltration E M ((p₀ : ℤ) + 1) (p₀ + (q' + 1)) := by
      refine mem_hodgeFormFiltration_succ_iff.mpr ⟨sub_mem (sub_mem hηF ?_) ?_, ?_⟩
      · exact mem_hodgeFormFiltration_of_isOfType
          (((ofComplexManifold E M).mem_typeForms p₀ (q' + 1) _).mp α₀'.2)
      · exact mextDerivₗ_mem_hodgeFormFiltration (mem_hodgeFormFiltration_of_isOfType
          (((ofComplexManifold E M).mem_typeForms p₀ q' _).mp β.2))
      · have hβt : β.1.IsOfType (ofComplexManifold E M) p₀ q' :=
          ((ofComplexManifold E M).mem_typeForms p₀ q' _).mp β.2
        have hdβ_eq : dβ = (ofComplexManifold E M).del β.1 +
            (ofComplexManifold E M).delBar β.1 :=
          mextDerivₗ_eq_del_add_delBar_ofComplexManifold (E := E) (M := M) (F := ℂ) β.1
        have hdelβ0 : (ofComplexManifold E M).typeProjection (F := ℂ) p₀ (q' + 1)
            ((ofComplexManifold E M).del β.1) = 0 :=
          hβt.del.typeProjection_of_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega)
        have hbarβ_eq : (ofComplexManifold E M).typeProjection (F := ℂ) p₀ (q' + 1)
            ((ofComplexManifold E M).delBar β.1) =
            ((ofComplexManifold E M).delBarType p₀ q' β).1 := by
          rw [coe_delBarType]
          exact hβt.delBar.typeProjection_self
        have hα₀'_t : α₀'.1.IsOfType (ofComplexManifold E M) p₀ (q' + 1) :=
          ((ofComplexManifold E M).mem_typeForms p₀ (q' + 1) _).mp α₀'.2
        have hα₀_eq : (ofComplexManifold E M).typeProjection (F := ℂ) p₀ (q' + 1) η = α₀.1 := by
          simp [α₀, coe_typeFormCast']
        rw [map_sub, map_sub, hα₀'_t.typeProjection_self, hdβ_eq, map_add, hdelβ0,
          zero_add, hbarβ_eq, hα₀_eq]
        simp [α₀']
    refine ⟨η - α₀'.1 - dβ, hrem_mem, ?_⟩
    rw [map_sub, map_sub, hd_α₀', hd_dβ, sub_zero, sub_zero]

variable (E M)

/-- **Part (3) of the Frölicher theorem**: on any manifold satisfying the global `∂∂̄`-lemma
(`[IsDdbarManifold E M]`), every Frölicher differential `d_r` with `1 ≤ r` vanishes identically,
so the Frölicher spectral sequence degenerates at `E_1`. -/
theorem frolicherDiff_eq_zero_of_ddbar [IsDdbarManifold E M] {r : ℤ} (hr : 1 ≤ r) (p q : ℤ) :
    frolicherDiff E M r p q = 0 := by
  let K := complexDeRhamCochainComplex E M
  let F := hodgeCochainFiltration E M
  ext z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change cochainSpectralPageDiff K F r p q (cochainSpectralPageMk K F r p q ⟨x, hx⟩) = 0
  rw [cochainSpectralPageDiff_mk, cochainSpectralPageMk_eq_zero_iff]
  by_cases hpq : p + q < 0
  · have := subsingleton_complexDeRhamCochainComplex_of_neg (E := E) (M := M) hpq
    have hx0 : x = 0 := Subsingleton.elim x 0
    change (K.d (p + q) ((p + r) + (q - r + 1))).hom x ∈
      approxCoboundaryDenom K F r (p + r) (q - r + 1)
    rw [hx0, map_zero]; exact zero_mem _
  · have hpq_nonneg : 0 ≤ p + q := not_lt.mp hpq
    by_cases hp : p < 0
    · let y : K.X (((p + r) - r + 1) + ((q - r + 1) + r - 2)) :=
        (K.XIsoOfEq (by lia : p + q = ((p + r) - r + 1) + ((q - r + 1) + r - 2))).hom x
      have hy1 : y ∈ F ((p + r) - r + 1) (((p + r) - r + 1) + ((q - r + 1) + r - 2)) := by
        have hp1 : (p + r) - r + 1 ≤ 0 := by omega
        change y ∈ hodgeCochainFiltration E M ((p + r) - r + 1) _
        rw [hodgeCochainFiltration_of_nonpos hp1]; trivial
      have hy2 : (K.d (((p + r) - r + 1) + ((q - r + 1) + r - 2))
            (((p + r) - r + 1) + ((q - r + 1) + r - 2) + 1)).hom y ∈
          F (((p + r) - r + 1) + (r - 1)) (((p + r) - r + 1) + ((q - r + 1) + r - 2) + 1) := by
        have hdx := (mem_approxCocycle_iff K F).mp hx |>.2
        have hd_eq : (K.d (((p + r) - r + 1) + ((q - r + 1) + r - 2))
              (((p + r) - r + 1) + ((q - r + 1) + r - 2) + 1)).hom y =
            (K.XIsoOfEq (by lia : p + q + 1 =
              ((p + r) - r + 1) + ((q - r + 1) + r - 2) + 1)).hom
              ((K.d (p + q) (p + q + 1)).hom x) := by
          rw [d_XIsoOfEq_hom_apply]
          have hcomp : K.d (p + q) (((p + r) - r + 1) + ((q - r + 1) + r - 2) + 1) =
              K.d (p + q) (p + q + 1) ≫
                (K.XIsoOfEq (by lia : p + q + 1 =
                  ((p + r) - r + 1) + ((q - r + 1) + r - 2) + 1)).hom := by
            rw [HomologicalComplex.d_comp_XIsoOfEq_hom]
          exact ConcreteCategory.congr_hom hcomp x
        rw [hd_eq, show ((p + r) - r + 1) + (r - 1) = p + r by omega,
          mem_hodgeCochainFiltration_XIsoOfEq]
        exact hdx
      refine Submodule.mem_sup_right ⟨y, (mem_approxCocycle_iff K F).mpr ⟨hy1, hy2⟩, ?_⟩
      exact d_XIsoOfEq_hom_apply _ _ x
    · have hp_nonneg : 0 ≤ p := not_lt.mp hp
      by_cases hq : q < 0
      · have hk_lt : ((p + q).toNat : ℤ) < p := by omega
        have hxF := (mem_hodgeCochainFiltration_iff (E := E) (M := M)
          (Int.toNat_of_nonneg hpq_nonneg)).mp ((mem_approxCocycle_iff K F).mp hx).1
        rw [hodgeFormFiltration_of_gt hk_lt, Submodule.mem_bot] at hxF
        have hx0 : x = 0 := (complexDeRhamCochainEquiv E M
          (Int.toNat_of_nonneg hpq_nonneg)).injective (hxF.trans (map_zero _).symm)
        change (K.d (p + q) ((p + r) + (q - r + 1))).hom x ∈
          approxCoboundaryDenom K F r (p + r) (q - r + 1)
        rw [hx0, map_zero]; exact zero_mem _
      · have hq_nonneg : 0 ≤ q := not_lt.mp hq
        let p₀ : ℕ := p.toNat
        let q₀ : ℕ := q.toNat
        have hp₀ : (p₀ : ℤ) = p := Int.toNat_of_nonneg hp_nonneg
        have hq₀ : (q₀ : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
        have hpq₀ : ((p₀ + q₀ : ℕ) : ℤ) = p + q := by push_cast; omega
        have hpq1 : ((p₀ + q₀ + 1 : ℕ) : ℤ) = (p + r) + (q - r + 1) := by push_cast; omega
        let e := complexDeRhamCochainEquiv E M hpq₀
        let η : SmoothForm 𝓘(ℝ, E) M ℂ (p₀ + q₀) := e x
        have hηF : η ∈ hodgeFormFiltration E M p₀ (p₀ + q₀) := by
          simpa [η, e, hp₀] using (mem_hodgeCochainFiltration_iff hpq₀).mp
            ((mem_approxCocycle_iff K F).mp hx).1
        have hdηF : mextDerivₗ 𝓘(ℝ, E) (p₀ + q₀) η ∈
            hodgeFormFiltration E M ((p₀ : ℤ) + r) (p₀ + q₀ + 1) := by
          have hd_mem := ((mem_approxCocycle_iff K F).mp hx).2
          have hm1 : ((p₀ + q₀ + 1 : ℕ) : ℤ) = p + q + 1 := by push_cast; omega
          rw [hp₀, ← complexDeRhamCochainEquiv_d hpq₀ hm1 x]
          exact (mem_hodgeCochainFiltration_iff hm1).mp hd_mem
        obtain ⟨η_rem, hη_rem_F, hd_rem⟩ :=
          exists_mem_hodgeFormFiltration_succ_mextDeriv_eq p₀ q₀ hr hηF hdηF
        have hpn : ((p₀ + q₀ : ℕ) : ℤ) = (p + r) - r + 1 + (q - r + 1 + r - 2) := by
          push_cast; omega
        have hpn' : p + q = (p + r) - r + 1 + (q - r + 1 + r - 2) := by omega
        let y : K.X ((p + r) - r + 1 + (q - r + 1 + r - 2)) :=
          (K.XIsoOfEq hpn').hom ((complexDeRhamCochainEquiv E M hpq₀).symm η_rem)
        have hy_F : y ∈ F ((p + r) - r + 1) ((p + r) - r + 1 + (q - r + 1 + r - 2)) := by
          have hp_eq : (p + r) - r + 1 = (p₀ : ℤ) + 1 := by omega
          change y ∈ hodgeCochainFiltration E M ((p + r) - r + 1)
            ((p + r) - r + 1 + (q - r + 1 + r - 2))
          rw [mem_hodgeCochainFiltration_iff (E := E) (M := M) hpn]
          have hEq : complexDeRhamCochainEquiv E M hpn y = η_rem := by
            simpa [y] using (complexDeRhamCochainEquiv_XIsoOfEq (E := E) (M := M) hpq₀ hpn hpn'
              ((complexDeRhamCochainEquiv E M hpq₀).symm η_rem)).trans (by simp)
          rw [hEq, hp_eq]
          exact hη_rem_F
        have hdy_F : (K.d ((p + r) - r + 1 + (q - r + 1 + r - 2))
              ((p + r) - r + 1 + (q - r + 1 + r - 2) + 1)).hom y ∈
            F ((p + r) - r + 1 + (r - 1))
              ((p + r) - r + 1 + (q - r + 1 + r - 2) + 1) := by
          have hm2 : ((p₀ + q₀ + 1 : ℕ) : ℤ) =
              ((p + r) - r + 1 + (q - r + 1 + r - 2) + 1) := by push_cast; omega
          change (K.d ((p + r) - r + 1 + (q - r + 1 + r - 2))
              ((p + r) - r + 1 + (q - r + 1 + r - 2) + 1)).hom y ∈
            hodgeCochainFiltration E M ((p + r) - r + 1 + (r - 1))
              ((p + r) - r + 1 + (q - r + 1 + r - 2) + 1)
          rw [show (p + r) - r + 1 + (r - 1) = (p₀ : ℤ) + r by omega,
            mem_hodgeCochainFiltration_iff hm2, complexDeRhamCochainEquiv_d hpn hm2]
          have hEq : complexDeRhamCochainEquiv E M hpn y = η_rem := by
            simpa [y] using (complexDeRhamCochainEquiv_XIsoOfEq (E := E) (M := M) hpq₀ hpn hpn'
              ((complexDeRhamCochainEquiv E M hpq₀).symm η_rem)).trans (by simp)
          rw [hEq, hd_rem]
          exact hdηF
        have hdx_eq_dy : (K.d (p + q) ((p + r) + (q - r + 1))).hom x =
            (K.d ((p + r) - r + 1 + (q - r + 1 + r - 2)) ((p + r) + (q - r + 1))).hom y := by
          have hxi : (K.d _ ((p + r) + (q - r + 1))).hom y =
              (K.d (p + q) ((p + r) + (q - r + 1))).hom (e.symm η_rem) := by
            simpa [y] using d_XIsoOfEq_hom_apply hpn' ((p + r) + (q - r + 1)) (e.symm η_rem)
          rw [hxi]
          apply (complexDeRhamCochainEquiv E M hpq1).injective
          rw [complexDeRhamCochainEquiv_d hpq₀ hpq1, complexDeRhamCochainEquiv_d hpq₀ hpq1,
            LinearEquiv.apply_symm_apply, hd_rem]
        change (K.d (p + q) ((p + r) + (q - r + 1))).hom x ∈
          approxCoboundaryDenom K F r (p + r) (q - r + 1)
        rw [hdx_eq_dy]
        exact Submodule.mem_sup_right ⟨y, (mem_approxCocycle_iff K F).mpr ⟨hy_F, hdy_F⟩, rfl⟩

/-- On any `∂∂̄`-manifold, the `d_1` map `dolbeaultDelMap E M p q` on Dolbeault cohomology
vanishes identically. -/
theorem dolbeaultDelMap_eq_zero_of_ddbar [IsDdbarManifold E M] (p q : ℕ) :
    dolbeaultDelMap E M p q = 0 := by
  ext c
  obtain ⟨z, hz⟩ := (frolicherPageOneEquiv E M p q).surjective c
  rw [← hz]
  have hf := congrArg (frolicherPageOneEquiv E M (p + 1) q) <|
    congrArg (frolicherPageCongr E M rfl (by omega : (p : ℤ) + 1 = (p + 1 : ℕ))
      (by omega : (q : ℤ) - 1 + 1 = q)) <|
    LinearMap.congr_fun (frolicherDiff_eq_zero_of_ddbar E M le_rfl (p : ℤ) (q : ℤ)) z
  rw [frolicherPageOneEquiv_frolicherDiff, LinearMap.zero_apply, map_zero, map_zero] at hf
  exact hf

end DdbarDegeneration

section FrolicherWitnesses

/-- Concrete `[Nontrivial]` positive witness: `Bool` modelled on `Fin 0 → ℂ` satisfies
`IsDdbarManifold`, hence degenerates at `E_1` (`d_r = 0` for `r ≥ 1`), while `E_1^{0, 0} ≠ 0`. -/
theorem exists_ddbar_frolicher_degenerate_nontrivial :
    ∃ (_hchart : ChartedSpace (Fin 0 → ℂ) Bool) (_ : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ Bool)
      (_ : IsDdbarManifold (Fin 0 → ℂ) Bool),
      Nontrivial (frolicherPage (Fin 0 → ℂ) Bool 1 0 0) ∧
        ∀ {r : ℤ}, 1 ≤ r → ∀ p q : ℤ, frolicherDiff (Fin 0 → ℂ) Bool r p q = 0 := by
  obtain ⟨_hchart, hman, hdd⟩ := isDdbarManifold_bool
  refine ⟨_hchart, hman, hdd, ?_,
    fun hr p q ↦ frolicherDiff_eq_zero_of_ddbar (Fin 0 → ℂ) Bool hr p q⟩
  let e : frolicherPage (Fin 0 → ℂ) Bool 1 0 0 ≃ₗ[ℂ]
      dolbeaultCohomology (Fin 0 → ℂ) Bool ℂ 0 0 :=
    frolicherPageOneEquiv (Fin 0 → ℂ) Bool 0 0
  have : Nontrivial (dolbeaultCohomology (Fin 0 → ℂ) Bool ℂ 0 0) := by
    let f : SmoothForm 𝓘(ℝ, Fin 0 → ℂ) Bool ℂ 0 :=
      ⟨RoughForm.ofFunction 𝓘(ℝ, Fin 0 → ℂ) (fun b ↦ if b then (1 : ℂ) else 0),
        (isSmoothForm_ofFunction_iff.mpr contMDiff_of_discreteTopology).mem_smoothBundleForms⟩
    have hft : f.IsOfType (ofComplexManifold (Fin 0 → ℂ) Bool) 0 0 :=
      SmoothForm.isOfType_zero_zero f (ofComplexManifold (Fin 0 → ℂ) Bool)
    let f0 : (ofComplexManifold (Fin 0 → ℂ) Bool).typeForms (F := ℂ) 0 0 :=
      ⟨f, ((ofComplexManifold (Fin 0 → ℂ) Bool).mem_typeForms 0 0 _).mpr hft⟩
    have hcl : f0 ∈ Dolbeault.closedForms (Fin 0 → ℂ) Bool ℂ 0 0 := by
      rw [Dolbeault.mem_closedForms]
      ext x v
      let _ : Subsingleton (TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :=
        inferInstanceAs (Subsingleton (Fin 0 → ℂ))
      exact ((ofComplexManifold (Fin 0 → ℂ) Bool).delBar f0.1).1 x |>.map_coord_zero 0
        (Subsingleton.elim _ _)
    let c := dolbeaultCohomology.mk 0 0 (⟨f0, hcl⟩ : Dolbeault.closedForms (Fin 0 → ℂ) Bool ℂ 0 0)
    refine ⟨⟨c, 0, fun hc0 ↦ ?_⟩⟩
    rw [dolbeaultCohomology.mk_eq_zero_iff, Dolbeault.exactForms_zero, Submodule.mem_bot] at hc0
    have hval := congrArg (fun g : (ofComplexManifold (Fin 0 → ℂ) Bool).typeForms (F := ℂ) 0 0 ↦
      g.1.1 true 0) hc0
    simp [f0, f] at hval
  exact e.symm.injective.nontrivial

/-- Concrete `[Nontrivial]` non-degeneration witness: on `ℂ`, the Frölicher `d_1` differential
`d_1 : E_1^{0, 0}(ℂ) → E_1^{1, 0}(ℂ)` is nonzero (`z ↦ ∂z = dz` represents a nonzero class in
`H^{1, 0}_{∂bar}(ℂ)` while `z ∈ H^{0, 0}_{∂bar}(ℂ)`). -/
theorem frolicherDiff_one_complex_ne_zero :
    frolicherDiff ℂ ℂ 1 0 0 ≠ 0 := fun h0 ↦ by
  have hdel : dolbeaultDelMap ℂ ℂ 0 0 = 0 := by
    ext c
    obtain ⟨z, hz⟩ := (frolicherPageOneEquiv ℂ ℂ 0 0).surjective c
    rw [← hz]
    have h0' : frolicherDiff ℂ ℂ 1 (0 : ℕ) (0 : ℕ) z = 0 := LinearMap.congr_fun h0 z
    have hf' : (frolicherPageOneEquiv ℂ ℂ (0 + 1) 0)
        ((frolicherPageCongr ℂ ℂ rfl (by omega : ((0 : ℕ) : ℤ) + 1 = (0 + 1 : ℕ))
          (by omega : ((0 : ℕ) : ℤ) - 1 + 1 = (0 : ℕ))
          (frolicherDiff ℂ ℂ 1 (0 : ℕ) (0 : ℕ) z))) = 0 := by
      rw [h0', map_zero, map_zero]
    rw [← frolicherPageOneEquiv_frolicherDiff ℂ ℂ 0 0 z, hf', LinearMap.zero_apply]
  obtain ⟨φ, hφ⟩ := dolbeaultCohomology.mk_surjective (E := ℂ) (M := ℂ) (F := ℂ) 0 0
    complexCoordDolbeaultClass
  have happ := congrArg (fun L ↦ L (dolbeaultCohomology.mk 0 0 φ)) hdel
  rw [LinearMap.zero_apply, dolbeaultDelMap_mk, dolbeaultCohomology.mk_eq_zero_iff,
    Dolbeault.exactForms_zero, Submodule.mem_bot] at happ
  have hbc : φ.1 ∈ BottChern.closedForms ℂ ℂ ℂ 0 0 := by
    rw [BottChern.closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    refine ⟨by simpa using happ, Subtype.ext ?_⟩
    rw [coe_delBarType, (Dolbeault.mem_closedForms 0 0 φ.1).mp φ.2, Submodule.coe_zero]
  refine complexCoordDolbeaultClass_notMem_range_toDolbeault
    ⟨bottChernCohomology.mk 0 0 ⟨φ.1, hbc⟩, ?_⟩
  rw [bottChernCohomology.toDolbeault_mk, ← hφ]
  rfl

end FrolicherWitnesses

end HermitianManifold

end
