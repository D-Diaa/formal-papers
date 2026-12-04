module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.LinearProjection

import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Order.Filter.ENNReal
import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.Morphisms.Finite.FlatDegree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Volume Scaling for Finite Dominant Morphisms and Mumford's Degree Theorem

This module proves the volume-scaling pillar for Mumford's multiplication-by-`n` degree theorem
(`isIsogeny_and_degree_mulBy`):

1. **Volume scaling for finite dominant morphisms**
   (`ennrealVolume_pullback_of_isFinite_of_isDominant`):
   for any finite dominant `K`-morphism `f : X ⟶ Y` of integral `K`-schemes and any ample class
   `a ∈ Pic(Y)` with `FiniteCohomology K 0` on all positive powers `a^m`, every positive power
   `(f^* a)^m` has `FiniteCohomology K 0` and
   `vol^∞_{K, d}(X, f^* a) = [K(X) : f^* K(Y)] · vol^∞_{K, d}(Y, a)`.
2. **Mumford's degree theorem from an ample cube-satisfying bundle**
   (`isIsogeny_and_degree_mulBy_of_isAmple_of_satisfiesCubeIdentity`): over an algebraically closed
   field `K`, any abelian variety `A` admitting an ample line-bundle class `L` satisfying
   `SatisfiesCubeIdentity A L` has `IsIsogeny (mulBy A n)` and `degree (mulBy A n) = |n|^{2g}` for
   every `n ≠ 0`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory Filter
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass
open scoped ENNReal NNReal Topology

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

section VolumeScaling

variable {K : Type u} [Field K]

/-- For a finite extension of domains `R → S` with fraction fields `F` and `L`, `L` is
finite-dimensional over `F` and spanned over `F` by any `R`-generating set of `S`. -/
private lemma finiteDimensional_fractionField_of_finite {R S F L : Type u}
    [CommRing R] [CommRing S] [IsDomain S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [Algebra S L] [Algebra R L] [Algebra F L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [IsFractionRing S L] [Module.Finite R S] :
    FiniteDimensional F L := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := S)
  let W : Submodule F L := Submodule.span F (algebraMap S L '' (G : Set S))
  have _ : FiniteDimensional F W :=
    FiniteDimensional.span_of_finite F (G.finite_toSet.image (algebraMap S L))
  have hS_mem : ∀ s : S, algebraMap S L s ∈ W := fun s ↦ by
    have hs : s ∈ Submodule.span R (G : Set S) := hG.symm ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L,
        IsScalarTower.algebraMap_apply R F L, ← Algebra.smul_def]
      exact W.smul_mem _ hx
  have hmul_mem : ∀ s : S, ∀ w ∈ W, algebraMap S L s * w ∈ W := fun s w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, -, rfl⟩ := hx
      rw [← map_mul]; exact hS_mem (s * g)
    | zero => rw [mul_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact W.smul_mem c hx
  have hW_top : W = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have hs0 : algebraMap S L s ≠ 0 := by
      intro h0
      have hs_eq : s = 0 := IsFractionRing.injective S L (h0.trans (map_zero _).symm)
      exact nonZeroDivisors.ne_zero hs hs_eq
    let μ : W →ₗ[F] W :=
      { toFun := fun w ↦ ⟨algebraMap S L s * w.1, hmul_mem s w.1 w.2⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext (mul_add _ _ _)
        map_smul' := fun c w ↦ Subtype.ext (mul_smul_comm c _ _) }
    have hμ_inj : Function.Injective μ := fun w₁ w₂ h ↦ Subtype.ext <|
      mul_left_cancel₀ hs0 (congrArg Subtype.val h)
    have hμ_surj : Function.Surjective μ := LinearMap.surjective_of_injective hμ_inj
    obtain ⟨w, hw⟩ := hμ_surj ⟨1, by simpa only [map_one] using hS_mem 1⟩
    have hinv : (algebraMap S L s)⁻¹ = w.1 :=
      inv_eq_of_mul_eq_one_right (congrArg Subtype.val hw)
    rw [div_eq_mul_inv, hinv]
    exact hmul_mem x w.1 w.2
  exact Module.Finite.equiv
    ((Submodule.topEquiv).symm.trans (LinearEquiv.ofEq ⊤ W hW_top.symm)).symm

/-- For a finite dominant morphism `f : X ⟶ Y` of integral schemes, on any nonempty affine open
`U ⊆ Y` there is a `Y.functionField`-basis of `X.functionField` of cardinality
`e = [K(X) : f^* K(Y)]` consisting of regular functions in `Γ(X, f ⁻¹ᵁ U)`. -/
private lemma exists_functionField_basis_in_sections {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    let e := Module.finrank f.functionFieldMap.hom.fieldRange X.functionField
    0 < e ∧
      ∃ (b : Fin e → Γ(X, f ⁻¹ᵁ U)),
        let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
        ∃ (β : Module.Basis (Fin e) Y.functionField X.functionField),
          ∀ i : Fin e, β i = X.germToFunctionField (f ⁻¹ᵁ U) (b i) := by
  classical
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have _ : Nonempty (f ⁻¹ᵁ U) := inferInstance
  let φ := f.appLE U (f ⁻¹ᵁ U) le_rfl
  have H : IsPullback (Spec.map φ) hV.fromSpec hU.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hfin : IsFinite (Spec.map φ) := MorphismProperty.of_isPullback H.flip ‹_›
  have _ := functionField_isFractionRing_of_isAffineOpen (X := Y) U hU
  have _ := functionField_isFractionRing_of_isAffineOpen (X := X) (f ⁻¹ᵁ U) hV
  algebraize [φ.hom, f.functionFieldMap.hom]
  let _ : Algebra Γ(Y, U) X.functionField :=
    ((X.germToFunctionField (f ⁻¹ᵁ U)).hom.comp φ.hom).toAlgebra
  have _ : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Γ(Y, U) Y.functionField X.functionField := .of_algebraMap_eq fun a ↦ by
    have := congr($(f.germToFunctionField_functionFieldMap U).hom a)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.app_eq_appLE] at this
    exact this.symm
  have _ : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := by rwa [IsFinite.SpecMap_iff] at hfin
  have _ : FiniteDimensional Y.functionField X.functionField :=
    finiteDimensional_fractionField_of_finite (R := Γ(Y, U)) (S := Γ(X, f ⁻¹ᵁ U))
      (F := Y.functionField) (L := X.functionField)
  have he_eq : Module.finrank f.functionFieldMap.hom.fieldRange X.functionField =
      Module.finrank Y.functionField X.functionField := by
    symm
    exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
      (.refl _) (by ext; simp [Subfield.algebraMap_ofSubfield, RingHom.algebraMap_toAlgebra])
  have he_pos : 0 < Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
    rw [he_eq]; exact Module.finrank_pos
  have hspan : Submodule.span Y.functionField
      (Set.range (X.germToFunctionField (f ⁻¹ᵁ U))) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    let W := Submodule.span Y.functionField (Set.range (X.germToFunctionField (f ⁻¹ᵁ U)))
    have hmul : ∀ s : Γ(X, f ⁻¹ᵁ U), ∀ w ∈ W,
        X.germToFunctionField (f ⁻¹ᵁ U) s * w ∈ W := fun s w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        rw [← map_mul]; exact Submodule.subset_span ⟨s * t, rfl⟩
      | zero => rw [mul_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact W.smul_mem c hx
    obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, f ⁻¹ᵁ U)) z
    have hs0 : X.germToFunctionField (f ⁻¹ᵁ U) s ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero hs (X.germToFunctionField_injective (f ⁻¹ᵁ U)
        (h0.trans (map_zero _).symm))
    let μ : W →ₗ[Y.functionField] W :=
      { toFun := fun w ↦ ⟨X.germToFunctionField (f ⁻¹ᵁ U) s * w.1, hmul s w.1 w.2⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext (mul_add _ _ _)
        map_smul' := fun c w ↦ Subtype.ext (mul_smul_comm c _ _) }
    have hμ_surj : Function.Surjective μ := LinearMap.surjective_of_injective
      fun w₁ w₂ h ↦ Subtype.ext (mul_left_cancel₀ hs0 (congrArg Subtype.val h))
    obtain ⟨w, hw⟩ := hμ_surj ⟨1, Submodule.subset_span ⟨1, map_one _⟩⟩
    have hinv : (X.germToFunctionField (f ⁻¹ᵁ U) s)⁻¹ = w.1 :=
      inv_eq_of_mul_eq_one_right (congrArg Subtype.val hw)
    change algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField x /
        algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField s ∈ W
    rw [div_eq_mul_inv]
    change X.germToFunctionField (f ⁻¹ᵁ U) x * (X.germToFunctionField (f ⁻¹ᵁ U) s)⁻¹ ∈ W
    rw [hinv]
    exact hmul x w.1 w.2
  obtain ⟨T, hT_sub, hT_span, hT_li⟩ :=
    exists_linearIndependent Y.functionField (Set.range (X.germToFunctionField (f ⁻¹ᵁ U)))
  have hT_top : Submodule.span Y.functionField T = ⊤ := hT_span.trans hspan
  let β₀ : Module.Basis T Y.functionField X.functionField :=
    Module.Basis.mk hT_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hT_top])
  have _ : Finite T := Module.Finite.finite_basis β₀
  let _ : Fintype T := Fintype.ofFinite T
  have hcard :
      Fintype.card T = Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
    rw [he_eq, ← Module.finrank_eq_card_basis β₀]
  let idxEquiv := (Fintype.equivFin T).trans (finCongr hcard)
  let β := β₀.reindex idxEquiv
  let b (i : Fin (Module.finrank f.functionFieldMap.hom.fieldRange X.functionField)) :
      Γ(X, f ⁻¹ᵁ U) := (hT_sub (idxEquiv.symm i).2).choose
  refine ⟨he_pos, b, β, fun i ↦ ?_⟩
  simp only [β, β₀, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact (hT_sub (idxEquiv.symm i).2).choose_spec.symm

/-- Extending a finite family of regular functions on `U = L.obj.nonvanishingLocus s` to a common
positive tensor power `E = tensorPowLeft L O R`. -/
private lemma exists_common_tensorPow_extension {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) {e : ℕ}
    (b : Fin e → Γ(X, L.obj.nonvanishingLocus s)) :
    ∃ (R : ℕ) (_ : 1 ≤ R) (E : InvertibleSheaf X)
      (_ : LineBundleClass.mk E = LineBundleClass.mk L ^ R)
      (sR : Γ(E.obj, ⊤)) (w : Fin e → Γ(E.obj, ⊤)),
      E.obj.nonvanishingLocus sR = L.obj.nonvanishingLocus s ∧
      ∀ i : Fin e, E.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op (w i) =
        b i • E.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op sR := by
  classical
  let O : InvertibleSheaf X := ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩
  have hO : LineBundleClass.mk O = 1 := LineBundleClass.mk_eq_one_iff.mpr ⟨Iso.refl _⟩
  let U := L.obj.nonvanishingLocus s
  have hext (i : Fin e) :=
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq L O s (b i)
  choose r hr u hu _ using hext
  let R : ℕ := Finset.univ.sup r + 1
  have hR_pos : 1 ≤ R := Nat.succ_le_succ (Nat.zero_le _)
  let E : InvertibleSheaf X := InvertibleSheaf.tensorPowLeft L O R
  have hE : LineBundleClass.mk E = LineBundleClass.mk L ^ R := by
    rw [InvertibleSheaf.mk_tensorPowLeft, hO, mul_one]
  let oneO : Γ(O.obj, ⊤) := (1 : Γ(X, ⊤))
  let sR : Γ(E.obj, ⊤) := InvertibleSheaf.tensorPowLeftSection L O R ⊤ s oneO
  have hsR_nv : E.obj.nonvanishingLocus sR = U := by
    rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos L O hR_pos,
      Scheme.Modules.nonvanishingLocus_unit, X.basicOpen_one, inf_top_eq]
  have hlift (k d : ℕ) (w : Γ((InvertibleSheaf.tensorPowLeft L O k).obj, ⊤)) (g : Γ(O.obj, U))
      (hw : (InvertibleSheaf.tensorPowLeft L O k).obj.presheaf.map U.leTop.op w =
        InvertibleSheaf.tensorPowLeftSection L O k U (L.obj.presheaf.map U.leTop.op s) g) :
      ∃ w' : Γ((InvertibleSheaf.tensorPowLeft L O (k + d)).obj, ⊤),
        (InvertibleSheaf.tensorPowLeft L O (k + d)).obj.presheaf.map U.leTop.op w' =
          InvertibleSheaf.tensorPowLeftSection L O (k + d) U
            (L.obj.presheaf.map U.leTop.op s) g := by
    induction d with
    | zero => exact ⟨w, hw⟩
    | succ d ih =>
      obtain ⟨wd, hwd⟩ := ih
      refine ⟨InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L O (k + d)) ⊤ s wd, ?_⟩
      change (InvertibleSheaf.tensorProduct L
          (InvertibleSheaf.tensorPowLeft L O (k + d))).obj.presheaf.map U.leTop.op
          (InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L O (k + d)) ⊤ s wd) = _
      rw [InvertibleSheaf.map_tmulSection, hwd]
      exact (InvertibleSheaf.tensorPowLeftSection_succ L O (k + d) U _ g).symm
  have hstep (i : Fin e) : ∃ wi : Γ(E.obj, ⊤),
      E.obj.presheaf.map U.leTop.op wi = b i • E.obj.presheaf.map U.leTop.op sR := by
    have hle : r i ≤ R :=
      (Finset.le_sup (f := r) (Finset.mem_univ i)).trans (Nat.le_succ _)
    have h1 := hlift (r i) (R - r i) (u i) (b i) (hu i)
    rw [Nat.add_sub_cancel' hle] at h1
    obtain ⟨wi, hwi⟩ := h1
    refine ⟨wi, ?_⟩
    rw [hwi, InvertibleSheaf.map_tensorPowLeftSection,
      ← InvertibleSheaf.tensorPowLeftSection_smul_right L O R U (b i)]
    congr 1
    change b i = b i • X.presheaf.map U.leTop.op (1 : Γ(X, ⊤))
    rw [map_one, smul_eq_mul, mul_one]
  choose w hw using hstep
  exact ⟨R, hR_pos, E, hE, sR, w, hsR_nv, hw⟩

/-- Product of global clearing sections across a finite affine cover `W_j = D(t_j)`: produces a
positive tensor power `E₂` of `E₀` and a nonzero global section `δ` whose restriction to each `W_j`
is a multiple of `den j` times a nowhere-vanishing generator `τ_j` of `E₂` on `W_j`. -/
private lemma exists_global_clearing_section {Y : Scheme.{u}} [IsIntegral Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (E₀ : InvertibleSheaf Y)
    {q : ℕ} (t : Fin q → Γ(E₀.obj, ⊤))
    (den : ∀ j : Fin q, Γ(Y, E₀.obj.nonvanishingLocus (t j)))
    (hden : ∀ j : Fin q, den j ≠ 0) :
    ∃ (R₂ : ℕ) (E₂ : InvertibleSheaf Y)
      (_ : LineBundleClass.mk E₂ = LineBundleClass.mk E₀ ^ R₂)
      (δ : Γ(E₂.obj, ⊤)),
      δ ≠ 0 ∧
      ∀ j : Fin q, ∃ (τ : Γ(E₂.obj, E₀.obj.nonvanishingLocus (t j)))
        (u : Γ(Y, E₀.obj.nonvanishingLocus (t j))),
        E₂.obj.nonvanishingLocus τ = E₀.obj.nonvanishingLocus (t j) ∧
        E₂.obj.presheaf.map (E₀.obj.nonvanishingLocus (t j)).leTop.op δ = (den j * u) • τ := by
  classical
  let O : InvertibleSheaf Y := ⟨SheafOfModules.unit Y.ringCatSheaf, inferInstance⟩
  have hO : LineBundleClass.mk O = 1 := LineBundleClass.mk_eq_one_iff.mpr ⟨Iso.refl _⟩
  let oneO : Γ(O.obj, ⊤) := (1 : Γ(Y, ⊤))
  have h1ne : oneO ≠ 0 := fun h0 ↦ one_ne_zero (α := Γ(Y, ⊤)) h0
  have hind : ∀ k : ℕ, k ≤ q →
      ∃ (R : ℕ) (E : InvertibleSheaf Y) (_ : LineBundleClass.mk E = LineBundleClass.mk E₀ ^ R)
        (δ : Γ(E.obj, ⊤)),
        δ ≠ 0 ∧
        (∀ j : Fin q, ∃ ρ : Γ(E.obj, E₀.obj.nonvanishingLocus (t j)),
          E.obj.nonvanishingLocus ρ = E₀.obj.nonvanishingLocus (t j)) ∧
        (∀ j : Fin q, j.1 < k →
          ∃ (τ : Γ(E.obj, E₀.obj.nonvanishingLocus (t j)))
            (u : Γ(Y, E₀.obj.nonvanishingLocus (t j))),
            E.obj.nonvanishingLocus τ = E₀.obj.nonvanishingLocus (t j) ∧
            E.obj.presheaf.map (E₀.obj.nonvanishingLocus (t j)).leTop.op δ =
              (den j * u) • τ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, O, by rw [pow_zero, hO], oneO, h1ne, fun j ↦ ?_,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      refine ⟨(1 : Γ(Y, E₀.obj.nonvanishingLocus (t j))), ?_⟩
      rw [Scheme.Modules.nonvanishingLocus_unit, Y.basicOpen_one]
    | succ k ih =>
      intro hk
      obtain ⟨R, E, hE, δ, hδ, hρ, hdiv⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin q := ⟨k, hk⟩
      let Wk := E₀.obj.nonvanishingLocus (t jk)
      obtain ⟨rk, hrk, δk, hδk_res, hδk_nv⟩ :=
        InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq E₀ O (t jk) (den jk)
      let F := InvertibleSheaf.tensorPowLeft E₀ O rk
      have hF : LineBundleClass.mk F = LineBundleClass.mk E₀ ^ rk := by
        rw [InvertibleSheaf.mk_tensorPowLeft, hO, mul_one]
      let oneO_Wk : Γ(O.obj, Wk) := (1 : Γ(Y, Wk))
      have hδk_ne : δk ≠ 0 := by
        intro h0
        have hres0 : F.obj.presheaf.map Wk.leTop.op δk = 0 := by rw [h0, map_zero]
        rw [hδk_res] at hres0
        have h1 : den jk • InvertibleSheaf.tensorPowLeftSection E₀ O rk Wk
            (E₀.obj.presheaf.map Wk.leTop.op (t jk)) oneO_Wk = 0 := by
          rw [← InvertibleSheaf.tensorPowLeftSection_smul_right E₀ O rk Wk (den jk) _ oneO_Wk]
          have hsm : den jk • oneO_Wk = den jk := mul_one (den jk)
          rw [hsm]
          exact hres0
        have hnv1 : F.obj.nonvanishingLocus (InvertibleSheaf.tensorPowLeftSection E₀ O rk Wk
            (E₀.obj.presheaf.map Wk.leTop.op (t jk)) oneO_Wk) = Wk := by
          rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos E₀ O hrk,
            Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_unit,
            Y.basicOpen_one, inf_idem, inf_idem]
        exact hden jk (Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv1.ge
          (h1.trans (zero_smul _ _).symm))
      let E' := InvertibleSheaf.tensorProduct E F
      let δ' : Γ(E'.obj, ⊤) := InvertibleSheaf.tmulSection E F ⊤ δ δk
      have hnv_gen (M : InvertibleSheaf Y) (s : Γ(M.obj, ⊤)) (hs : s ≠ 0) :
          genericPoint Y ∈ M.obj.nonvanishingLocus s := by
        obtain ⟨U, hηU, -, ⟨e⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization M.obj
        let _ : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
        let sU := M.obj.presheaf.map U.leTop.op s
        let r := M.obj.trivializationCoordinate e (𝟙 U) sU
        have hsU : sU ≠ 0 := fun h ↦ hs
          (M.map_injective_of_isIntegral U.leTop (h.trans (map_zero _).symm))
        have hr : r ≠ 0 := fun h ↦ hsU ((M.obj.trivializationCoordinate e (𝟙 U)).injective
          (h.trans (map_zero _).symm))
        have hgerm : Y.presheaf.germ U (genericPoint Y) hηU r ≠ 0 := fun h ↦ hr <| by
          apply Y.germToFunctionField_injective U
          rw [map_zero, ← Y.algebraMap_germ_eq_germToFunctionField hηU, h, map_zero]
        have hf := isField_stalk_of_closure_mem_irreducibleComponents Y (genericPoint Y)
          (by simp [irreducibleComponents_eq_singleton])
        obtain ⟨inv_g, hinv⟩ := hf.mul_inv_cancel hgerm
        have hmem : genericPoint Y ∈ Y.basicOpen r :=
          (Y.mem_basicOpen r (genericPoint Y) hηU).mpr
            ⟨⟨_, inv_g, hinv, mul_comm _ inv_g ▸ hinv⟩, rfl⟩
        rw [← M.obj.nonvanishingLocus_eq_basicOpen e (𝟙 U) sU,
          Scheme.Modules.nonvanishingLocus_map] at hmem
        exact hmem.2
      have hδ'_ne : δ' ≠ 0 := by
        intro h0
        have hmem : genericPoint Y ∈ E'.obj.nonvanishingLocus δ' := by
          rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
          exact ⟨hnv_gen E δ hδ, hnv_gen F δk hδk_ne⟩
        rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hmem
        exact hmem
      have hF_gen (j : Fin q) : ∃ σ : Γ(F.obj, E₀.obj.nonvanishingLocus (t j)),
          F.obj.nonvanishingLocus σ = E₀.obj.nonvanishingLocus (t j) := by
        let Wj := E₀.obj.nonvanishingLocus (t j)
        let oneO_Wj : Γ(O.obj, Wj) := (1 : Γ(Y, Wj))
        refine ⟨InvertibleSheaf.tensorPowLeftSection E₀ O rk Wj
          (E₀.obj.presheaf.map Wj.leTop.op (t j)) oneO_Wj, ?_⟩
        rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos E₀ O hrk,
          Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_unit,
          Y.basicOpen_one, inf_idem, inf_idem]
      refine ⟨R + rk, E', by rw [LineBundleClass.mk_tensorProduct, hE, hF, pow_add], δ', hδ'_ne,
        fun j ↦ ?_, fun j hj ↦ ?_⟩
      · obtain ⟨ρ, hρ_nv⟩ := hρ j
        obtain ⟨σ, hσ_nv⟩ := hF_gen j
        exact ⟨InvertibleSheaf.tmulSection E F _ ρ σ, by
          rw [InvertibleSheaf.nonvanishingLocus_tmulSection, hρ_nv, hσ_nv, inf_idem]⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · obtain ⟨τ, u, hτ_nv, hτ_eq⟩ := hdiv j hlt
          obtain ⟨σ, hσ_nv⟩ := hF_gen j
          obtain ⟨c, hc⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hσ_nv.ge
            (F.obj.presheaf.map (E₀.obj.nonvanishingLocus (t j)).leTop.op δk)
          refine ⟨InvertibleSheaf.tmulSection E F _ τ σ, u * c, ?_, ?_⟩
          · rw [InvertibleSheaf.nonvanishingLocus_tmulSection, hτ_nv, hσ_nv, inf_idem]
          · change (InvertibleSheaf.tensorProduct E F).obj.presheaf.map _
                (InvertibleSheaf.tmulSection E F ⊤ δ δk) = _
            rw [InvertibleSheaf.map_tmulSection, hτ_eq, ← hc,
              InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
              smul_smul, mul_assoc]
        · have hjk : j = jk := Fin.ext heq
          rcases hjk with rfl
          obtain ⟨ρ, hρ_nv⟩ := hρ jk
          obtain ⟨c, hc⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hρ_nv.ge
            (E.obj.presheaf.map Wk.leTop.op δ)
          let σk : Γ(F.obj, Wk) := InvertibleSheaf.tensorPowLeftSection E₀ O rk Wk
            (E₀.obj.presheaf.map Wk.leTop.op (t jk)) oneO_Wk
          have hσk_nv : F.obj.nonvanishingLocus σk = Wk := by
            rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos E₀ O hrk,
              Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_unit,
              Y.basicOpen_one, inf_idem, inf_idem]
          refine ⟨InvertibleSheaf.tmulSection E F Wk ρ σk, c, ?_, ?_⟩
          · rw [InvertibleSheaf.nonvanishingLocus_tmulSection, hρ_nv, hσk_nv, inf_idem]
          · change (InvertibleSheaf.tensorProduct E F).obj.presheaf.map Wk.leTop.op
                (InvertibleSheaf.tmulSection E F ⊤ δ δk) = _
            rw [InvertibleSheaf.map_tmulSection, ← hc, hδk_res]
            have hdk : InvertibleSheaf.tensorPowLeftSection E₀ O rk Wk
                (E₀.obj.presheaf.map Wk.leTop.op (t jk)) (den jk) = den jk • σk := by
              dsimp only [σk]
              rw [← InvertibleSheaf.tensorPowLeftSection_smul_right E₀ O rk Wk (den jk) _ oneO_Wk]
              have hsm : den jk • oneO_Wk = den jk := mul_one (den jk)
              rw [hsm]
            rw [hdk, InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
              smul_smul, mul_comm c (den jk)]
  obtain ⟨R, E, hE, δ, hδ, -, hdiv⟩ := hind q le_rfl
  exact ⟨R, E, hE, δ, hδ, fun j ↦ hdiv j j.2⟩

/-- Shift invariance of `Filter.limsup` in `ℝ≥0∞` under `m ↦ m + N`. -/
private lemma limsup_add_nat_ennreal (w : ℕ → ℝ≥0∞) (N : ℕ) :
    Filter.limsup (fun m : ℕ ↦ w (m + N)) Filter.atTop = Filter.limsup w Filter.atTop := by
  refine le_antisymm ?_ ?_
  · exact Filter.limsup_le_limsup_of_le (Filter.tendsto_add_atTop_nat N)
      (by isBoundedDefault) (by isBoundedDefault)
  · have hsub : Filter.limsup (fun m : ℕ ↦ w ((m - N) + N)) Filter.atTop ≤
        Filter.limsup (fun m : ℕ ↦ w (m + N)) Filter.atTop :=
      Filter.limsup_le_limsup_of_le (u := fun m : ℕ ↦ w (m + N))
        (Filter.tendsto_sub_atTop_nat N) (by isBoundedDefault) (by isBoundedDefault)
    have hcongr : ∀ᶠ m : ℕ in Filter.atTop, w ((m - N) + N) = w m :=
      (eventually_ge_atTop N).mono fun m hm ↦ by rw [Nat.sub_add_cancel hm]
    rwa [Filter.limsup_congr hcongr] at hsub

/-- Multiplying an `ℝ≥0∞`-valued sequence by a sequence tending to `1` does not change `limsup`. -/
private lemma limsup_mul_tendsto_one_ennreal {g w : ℕ → ℝ≥0∞}
    (hg : Filter.Tendsto g Filter.atTop (𝓝 (1 : ℝ≥0∞))) :
    Filter.limsup (fun m ↦ g m * w m) Filter.atTop = Filter.limsup w Filter.atTop := by
  refine le_antisymm ?_ ?_
  · by_cases htop : Filter.limsup w Filter.atTop = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hmul : ∀ s : ℝ≥0, 1 < s →
        Filter.limsup (fun m ↦ g m * w m) Filter.atTop ≤
          (s : ℝ≥0∞) * Filter.limsup w Filter.atTop := by
      intro s hs
      have hlt : (1 : ℝ≥0∞) < (s : ℝ≥0∞) := by exact_mod_cast hs
      have hev : ∀ᶠ m in Filter.atTop, g m * w m ≤ (s : ℝ≥0∞) * w m :=
        (hg.eventually (Iio_mem_nhds hlt)).mono fun m hm ↦ mul_le_mul_left hm.le (w m)
      exact (Filter.limsup_le_limsup hev).trans_eq
        (ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top)
    rcases eq_or_ne (Filter.limsup w Filter.atTop) 0 with h0 | hne0
    · have h2 := hmul 2 one_lt_two
      rw [h0, mul_zero] at h2
      exact h2.trans zero_le
    · let W : ℝ≥0 := (Filter.limsup w Filter.atTop).toNNReal
      have hW_eq : Filter.limsup w Filter.atTop = (W : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
      have hW_pos : 0 < W := pos_iff_ne_zero.mpr fun h0 ↦ hne0 (by rw [hW_eq, h0]; rfl)
      let s : ℝ≥0 := 1 + ε / W
      have hs : 1 < s := lt_add_of_pos_right 1 (div_pos hε hW_pos)
      calc Filter.limsup (fun m ↦ g m * w m) Filter.atTop
          ≤ (s : ℝ≥0∞) * (W : ℝ≥0∞) := hW_eq ▸ hmul s hs
        _ = ((s * W : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul s W).symm
        _ = ((W + ε : ℝ≥0) : ℝ≥0∞) := by
          congr 1; dsimp only [s]; rw [add_mul, one_mul, div_mul_cancel₀ _ hW_pos.ne']
        _ = Filter.limsup w Filter.atTop + (ε : ℝ≥0∞) := by rw [ENNReal.coe_add, hW_eq]
  · have hmul : ∀ t : ℝ≥0, 0 < t → t < 1 →
        (t : ℝ≥0∞) * Filter.limsup w Filter.atTop ≤
          Filter.limsup (fun m ↦ g m * w m) Filter.atTop := by
      intro t _ ht
      have hlt : (t : ℝ≥0∞) < (1 : ℝ≥0∞) := by exact_mod_cast ht
      have hev : ∀ᶠ m in Filter.atTop, (t : ℝ≥0∞) * w m ≤ g m * w m :=
        (hg.eventually (Ioi_mem_nhds hlt)).mono fun m hm ↦ mul_le_mul_left hm.le (w m)
      exact (ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top).symm.trans_le
        (Filter.limsup_le_limsup hev)
    by_contra hlt
    push Not at hlt
    have hfin_lhs : Filter.limsup (fun m ↦ g m * w m) Filter.atTop ≠ ⊤ := hlt.ne_top
    by_cases htop : Filter.limsup w Filter.atTop = ⊤
    · have hhalf := hmul (1 / 2) (by norm_num) (by norm_num)
      rw [htop, ENNReal.mul_top (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0)] at hhalf
      exact hfin_lhs (top_unique hhalf)
    · let L : ℝ≥0 := (Filter.limsup (fun m ↦ g m * w m) Filter.atTop).toNNReal
      let W : ℝ≥0 := (Filter.limsup w Filter.atTop).toNNReal
      have hL_eq : Filter.limsup (fun m ↦ g m * w m) Filter.atTop = (L : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hfin_lhs).symm
      have hW_eq : Filter.limsup w Filter.atTop = (W : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal htop).symm
      have hLW : L < W := by exact_mod_cast (hL_eq ▸ hW_eq ▸ hlt)
      have hW_pos : 0 < W := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ L) hLW
      let t : ℝ≥0 := (L / W + 1) / 2
      have hLW_lt1 : L / W < 1 := (div_lt_one hW_pos).mpr hLW
      have hLW_lt1_R : ((L / W : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hLW_lt1
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have ht_lt1 : t < 1 := NNReal.coe_lt_coe.mp (by
        dsimp only [t]; push_cast at hLW_lt1_R ⊢; linarith)
      have ht_gt : L / W < t := NNReal.coe_lt_coe.mp (by
        dsimp only [t]; push_cast at hLW_lt1_R ⊢; linarith)
      have hle := hmul t ht_pos ht_lt1
      rw [hL_eq, hW_eq, ← ENNReal.coe_mul] at hle
      have hle_nn : t * W ≤ L := ENNReal.coe_le_coe.mp hle
      have hgt_nn : L < t * W := (div_lt_iff₀ hW_pos).mp ht_gt
      exact not_lt_of_ge hle_nn hgt_nn

/-- Ratio `(m / (m + N)) ^ d` tends to `1` in `ℝ≥0∞`. -/
private lemma tendsto_div_add_pow_one_ennreal (N d : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ≥0∞) / ((m + N : ℕ) : ℝ≥0∞)) ^ d) Filter.atTop (𝓝 1) := by
  have hreal : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m + N : ℕ) : ℝ)) ^ d)
      Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + (N : ℝ) / (m : ℝ))
        Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    have h2 : Filter.Tendsto (fun m : ℕ ↦ ((1 : ℝ) + (N : ℝ) / (m : ℝ))⁻¹)
        Filter.atTop (𝓝 1) := by
      simpa using h1.inv₀ one_ne_zero
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        ((m : ℝ) / ((m + N : ℕ) : ℝ)) = ((1 : ℝ) + (N : ℝ) / (m : ℝ))⁻¹ :=
      (eventually_ge_atTop 1).mono fun m hm ↦ by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
    simpa using (h2.congr' (hev.mono fun m hm ↦ hm.symm)).pow d
  have hnn : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ≥0) / ((m + N : ℕ) : ℝ≥0)) ^ d)
      Filter.atTop (𝓝 1) :=
    NNReal.tendsto_coe.mp (by simpa using hreal)
  have henn := ENNReal.tendsto_coe.mpr hnn
  refine henn.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hmn0 : ((m + N : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ENNReal.coe_pow, ENNReal.coe_div hmn0, ENNReal.coe_natCast]

/-- Ratio `((m + N) / m) ^ d` tends to `1` in `ℝ≥0∞`. -/
private lemma tendsto_add_div_pow_one_ennreal (N d : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ (((m + N : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)) ^ d) Filter.atTop (𝓝 1) := by
  have hreal : Filter.Tendsto (fun m : ℕ ↦ (((m + N : ℕ) : ℝ) / (m : ℝ)) ^ d)
      Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + (N : ℝ) / (m : ℝ))
        Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (((m + N : ℕ) : ℝ) / (m : ℝ)) = (1 : ℝ) + (N : ℝ) / (m : ℝ) :=
      (eventually_ge_atTop 1).mono fun m hm ↦ by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
    simpa using (h1.congr' (hev.mono fun m hm ↦ hm.symm)).pow d
  have hnn : Filter.Tendsto (fun m : ℕ ↦ (((m + N : ℕ) : ℝ≥0) / (m : ℝ≥0)) ^ d)
      Filter.atTop (𝓝 1) :=
    NNReal.tendsto_coe.mp (by simpa using hreal)
  have henn := ENNReal.tendsto_coe.mpr hnn
  refine henn.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ENNReal.coe_pow, ENNReal.coe_div hm0, ENNReal.coe_natCast]

/-- Step A (Lower bound): there exists `N₁` such that
`[K(X) : f^* K(Y)] · h⁰(Y, a^m) ≤ h⁰(X, (f^* a)^{m + N₁})` whenever both spaces are finite. -/
private lemma exists_volume_lower_bound {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsFinite f] [IsDominant f]
    {a : LineBundleClass Y} (ha : a.IsAmple)
    (hfinY : ∀ m : ℕ, 0 < m → FiniteCohomology K 0 (a ^ m)) :
    ∃ N₁ : ℕ, ∀ m : ℕ, 0 < m →
      FiniteCohomology K 0 ((LineBundleClass.pullback f a) ^ (m + N₁)) →
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField *
          cohomologyFinrank K 0 (a ^ m) ≤
        cohomologyFinrank K 0 ((LineBundleClass.pullback f a) ^ (m + N₁)) := by
  classical
  have _ : CompactSpace Y := ha.compactSpace
  have _ : QuasiSeparatedSpace Y := ha.quasiSeparatedSpace
  have hfa : (LineBundleClass.pullback f a).IsAmple := ha.pullback_of_isFinite f
  have _ : CompactSpace X := hfa.compactSpace
  have _ : QuasiSeparatedSpace X := hfa.quasiSeparatedSpace
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a
  let e : ℕ := Module.finrank f.functionFieldMap.hom.fieldRange X.functionField
  obtain ⟨k₁, hk₁, L₁, hL₁, s₁, hηU₁, -, hU₁_aff⟩ :=
    ha.exists_mem_nonvanishingLocus_le (U := ⊤) (Opens.mem_top (genericPoint Y))
  let U₁ : Y.Opens := L₁.obj.nonvanishingLocus s₁
  have _ : Nonempty U₁ := ⟨⟨genericPoint Y, hηU₁⟩⟩
  have hV₁_aff : IsAffineOpen (f ⁻¹ᵁ U₁) := hU₁_aff.preimage f
  have _ : Nonempty (f ⁻¹ᵁ U₁) := inferInstance
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  obtain ⟨_, b, β, hβ⟩ := exists_functionField_basis_in_sections f hU₁_aff
  let fL₁ := (InvertibleSheaf.pullback f).obj L₁
  let fs₁ : Γ(fL₁.obj, ⊤) := f.pullbackSectionsLE L₁.obj ⊤ ⊤ f.preimage_top.ge s₁
  have hfs₁_nv : fL₁.obj.nonvanishingLocus fs₁ = f ⁻¹ᵁ U₁ := by
    dsimp only [fs₁]
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    change ((Scheme.Modules.pullback f).obj L₁.obj).nonvanishingLocus _ = _
    rw [Scheme.Modules.nonvanishingLocus_map, top_inf_eq]
    exact InvertibleSheaf.nonvanishingLocus_pullbackSections f L₁ ⊤ s₁
  obtain ⟨R₁, hR₁, E₁, hE₁, sR₁, w, hsR₁_nv, hw⟩ :=
    exists_common_tensorPow_extension fL₁ fs₁
      (fun i ↦ X.presheaf.map (eqToHom hfs₁_nv).op (b i))
  let N₁ : ℕ := k₁ * R₁
  have hE₁_cls : LineBundleClass.mk E₁ = (LineBundleClass.pullback f a) ^ N₁ := by
    rw [hE₁, ← LineBundleClass.pullback_mk, hL₁, ← LineBundleClass.pullbackHom_apply, map_pow,
      LineBundleClass.pullbackHom_apply, ← pow_mul]
  have hlower (m : ℕ) (hm : 0 < m)
      (hfinX_m : FiniteCohomology K 0 ((LineBundleClass.pullback f a) ^ (m + N₁))) :
      e * cohomologyFinrank K 0 (a ^ m) ≤
        cohomologyFinrank K 0 ((LineBundleClass.pullback f a) ^ (m + N₁)) := by
    let Lm := InvertibleSheaf.npow L m
    have hLm : LineBundleClass.mk Lm = a ^ m := by rw [InvertibleSheaf.mk_npow, hL]
    let fLm := (InvertibleSheaf.pullback f).obj Lm
    let Mm := InvertibleSheaf.tensorProduct fLm E₁
    have hMm : LineBundleClass.mk Mm = (LineBundleClass.pullback f a) ^ (m + N₁) := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk, hLm, hE₁_cls,
        ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply, ← pow_add]
    have hfinY_m : FiniteCohomology K 0 (LineBundleClass.mk Lm) := hLm ▸ hfinY m hm
    rw [finiteCohomology_zero_mk_iff] at hfinY_m
    rw [← hMm, finiteCohomology_zero_mk_iff] at hfinX_m
    rw [← hLm, ← hMm, cohomologyFinrank_zero_mk_eq_finrank_globalSections,
      cohomologyFinrank_zero_mk_eq_finrank_globalSections]
    let Ψ : (Fin e → Γ(Lm.obj, ⊤)) →ₗ[K] Γ(Mm.obj, ⊤) :=
      { toFun := fun σ ↦ ∑ i : Fin e,
          InvertibleSheaf.tmulSection fLm E₁ ⊤
            (f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge (σ i)) (w i)
        map_add' := fun σ₁ σ₂ ↦ by
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
          have hadd : f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge (σ₁ i + σ₂ i) =
              f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge (σ₁ i) +
                f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge (σ₂ i) :=
            map_add (f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge) (σ₁ i) (σ₂ i)
          rw [Pi.add_apply, hadd]
          exact InvertibleSheaf.tmulSection_add_left fLm E₁ ⊤ _ _ (w i)
        map_smul' := fun c σ ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
            Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
          have hsm : f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge
              ((Y.baseRingToStructurePresheaf K).app (op ⊤) c • σ i) =
              (X.baseRingToStructurePresheaf K).app (op ⊤) c •
                f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge (σ i) := by
            rw [map_smulₛₗ]
            congr 1
            change X.presheaf.map (homOfLE f.preimage_top.ge).op
                (f.app ⊤ ((Y.baseRingToStructurePresheaf K).app (op ⊤) c)) = _
            rw [Scheme.Modules.app_baseRingToStructurePresheaf K f ⊤ c]
            exact (ConcreteCategory.congr_hom
              ((X.baseRingToStructurePresheaf K).naturality (homOfLE f.preimage_top.ge).op) c).symm
          rw [hsm]
          exact InvertibleSheaf.tmulSection_smul_left fLm E₁ ⊤ _ _ (w i) }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro σ hσ
      obtain ⟨T, hηT, -, ⟨tr⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization Lm.obj
      let U' : Y.Opens := U₁ ⊓ T
      have hηU' : genericPoint Y ∈ U' := ⟨hηU₁, hηT⟩
      have _ : Nonempty U' := ⟨⟨genericPoint Y, hηU'⟩⟩
      let V' : X.Opens := f ⁻¹ᵁ U'
      have _ : Nonempty V' := inferInstance
      let em : Γ(Lm.obj, U') := Lm.obj.presheaf.map (homOfLE inf_le_right).op
        (Scheme.Modules.trivializationGenerator Lm.obj tr)
      have hem_nv : Lm.obj.nonvanishingLocus em = U' := by
        rw [Scheme.Modules.nonvanishingLocus_map,
          Scheme.Modules.nonvanishingLocus_trivializationGenerator]
        exact inf_eq_left.mpr inf_le_right
      let g (i : Fin e) : Γ(Y, U') :=
        Classical.choose (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hem_nv.ge
          (Lm.obj.presheaf.map U'.leTop.op (σ i)))
      have hg (i : Fin e) : g i • em = Lm.obj.presheaf.map U'.leTop.op (σ i) :=
        Classical.choose_spec (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hem_nv.ge
          (Lm.obj.presheaf.map U'.leTop.op (σ i)))
      have hV'le : V' ≤ fL₁.obj.nonvanishingLocus fs₁ := by
        rw [hfs₁_nv]; exact Scheme.Hom.preimage_mono f inf_le_left
      let fem : Γ(fLm.obj, V') := f.pullbackSections Lm.obj U' em
      let sR' : Γ(E₁.obj, V') := E₁.obj.presheaf.map V'.leTop.op sR₁
      have hfem_nv : fLm.obj.nonvanishingLocus fem = V' := by
        rw [InvertibleSheaf.nonvanishingLocus_pullbackSections, hem_nv]
      have hsR'_nv : E₁.obj.nonvanishingLocus sR' = V' := by
        rw [Scheme.Modules.nonvanishingLocus_map, hsR₁_nv]
        exact inf_eq_left.mpr hV'le
      have hres0 : Mm.obj.presheaf.map V'.leTop.op (Ψ σ) = 0 := by rw [hσ, map_zero]
      have hlin_zero : (∑ i : Fin e, f.app U' (g i) *
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono f inf_le_left : V' ≤ f ⁻¹ᵁ U₁)).op
            (b i)) •
            InvertibleSheaf.tmulSection fLm E₁ V' fem sR' = 0 := by
        rw [Finset.sum_smul]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (by
          dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at hres0
          rwa [map_sum] at hres0)
        let fσi : Γ(fLm.obj, ⊤) := f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge (σ i)
        change _ = (InvertibleSheaf.tensorProduct fLm E₁).obj.presheaf.map V'.leTop.op
          (InvertibleSheaf.tmulSection fLm E₁ ⊤ fσi (w i))
        rw [InvertibleSheaf.map_tmulSection]
        have hfσ : fLm.obj.presheaf.map V'.leTop.op fσi = f.app U' (g i) • fem := by
          change ((Scheme.Modules.pullback f).obj Lm.obj).presheaf.map V'.leTop.op
            (f.pullbackSectionsLE Lm.obj ⊤ ⊤ f.preimage_top.ge (σ i)) =
            f.app U' (g i) • f.pullbackSections Lm.obj U' em
          rw [Scheme.Hom.pullbackSectionsLE_apply, ← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (V'.leTop ≫ homOfLE f.preimage_top.ge)
              ((Opens.map f.base).map U'.leTop),
            Scheme.Hom.pullbackSections_restrict f Lm.obj ⊤ U'.leTop (σ i), ← hg i, map_smulₛₗ]
        have hwi : E₁.obj.presheaf.map V'.leTop.op (w i) =
            X.presheaf.map
              (homOfLE (Scheme.Hom.preimage_mono f inf_le_left : V' ≤ f ⁻¹ᵁ U₁)).op (b i) •
              sR' := by
          have h1 := congrArg (E₁.obj.presheaf.map (homOfLE hV'le).op) (hw i)
          rw [← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (homOfLE hV'le ≫ (fL₁.obj.nonvanishingLocus fs₁).leTop) V'.leTop,
            E₁.obj.map_smul, ← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (homOfLE hV'le ≫ eqToHom hfs₁_nv)
              (homOfLE (Scheme.Hom.preimage_mono f inf_le_left)),
            ← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (homOfLE hV'le ≫ (fL₁.obj.nonvanishingLocus fs₁).leTop) V'.leTop]
            at h1
          exact h1
        rw [hfσ, hwi, InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
          smul_smul, mul_comm]
      have hnv_tmul : Mm.obj.nonvanishingLocus
          (InvertibleSheaf.tmulSection fLm E₁ V' fem sR') = V' := by
        rw [InvertibleSheaf.nonvanishingLocus_tmulSection, hfem_nv, hsR'_nv, inf_idem]
      have hsum0 : ∑ i : Fin e, f.app U' (g i) *
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono f inf_le_left : V' ≤ f ⁻¹ᵁ U₁)).op
            (b i) = 0 :=
        Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv_tmul.ge
          (hlin_zero.trans (zero_smul _ _).symm)
      have hff0 : ∑ i : Fin e, Y.germToFunctionField U' (g i) • β i = 0 := by
        have h1 := congrArg (X.germToFunctionField V') hsum0
        rw [map_zero, map_sum] at h1
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
        rw [map_mul, hβ i, Algebra.smul_def]
        congr 1
        · exact ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U') (g i)
        · exact (X.presheaf.germ_res_apply
            (homOfLE (Scheme.Hom.preimage_mono f inf_le_left : V' ≤ f ⁻¹ᵁ U₁))
            (genericPoint X) _ (b i)).symm
      ext i
      have hgi_ff : Y.germToFunctionField U' (g i) = 0 :=
        Fintype.linearIndependent_iff.mp β.linearIndependent
          (fun j ↦ Y.germToFunctionField U' (g j)) hff0 i
      have hgi0 : g i = 0 :=
        Y.germToFunctionField_injective U' (hgi_ff.trans (map_zero _).symm)
      have hσiU' : Lm.obj.presheaf.map U'.leTop.op (σ i) = 0 := by
        rw [← hg i, hgi0, zero_smul]
      exact Lm.map_injective_of_isIntegral U'.leTop (hσiU'.trans (map_zero _).symm)
    have hcard_le := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hcard_le
  exact ⟨N₁, hlower⟩

/-- Step B (Upper bound): there exists `N₂` such that `h⁰(X, (f^* a)^m)` is finite and bounded by
`[K(X) : f^* K(Y)] · h⁰(Y, a^{m + N₂})` whenever `h⁰(Y, a^{m + N₂})` is finite. -/
private lemma exists_volume_upper_bound {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsFinite f] [IsDominant f]
    {a : LineBundleClass Y} (ha : a.IsAmple) :
    ∃ N₂ : ℕ, ∀ m : ℕ, FiniteCohomology K 0 (a ^ (m + N₂)) →
      FiniteCohomology K 0 ((LineBundleClass.pullback f a) ^ m) ∧
        cohomologyFinrank K 0 ((LineBundleClass.pullback f a) ^ m) ≤
          Module.finrank f.functionFieldMap.hom.fieldRange X.functionField *
            cohomologyFinrank K 0 (a ^ (m + N₂)) := by
  classical
  have _ : CompactSpace Y := ha.compactSpace
  have _ : QuasiSeparatedSpace Y := ha.quasiSeparatedSpace
  have hfa : (LineBundleClass.pullback f a).IsAmple := ha.pullback_of_isFinite f
  have _ : CompactSpace X := hfa.compactSpace
  have _ : QuasiSeparatedSpace X := hfa.quasiSeparatedSpace
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a
  let e : ℕ := Module.finrank f.functionFieldMap.hom.fieldRange X.functionField
  obtain ⟨_, _, L₁, -, s₁, hηU₁, -, hU₁_aff⟩ :=
    ha.exists_mem_nonvanishingLocus_le (U := ⊤) (Opens.mem_top (genericPoint Y))
  let U₁ : Y.Opens := L₁.obj.nonvanishingLocus s₁
  have _ : Nonempty U₁ := ⟨⟨genericPoint Y, hηU₁⟩⟩
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  obtain ⟨_, _, β, _⟩ := exists_functionField_basis_in_sections f hU₁_aff
  have hpt (y : Y) : ∃ (p : ℕ) (_ : 0 < p) (Mp : InvertibleSheaf Y)
      (_ : LineBundleClass.mk Mp = a ^ p) (t : Γ(Mp.obj, ⊤)),
      y ∈ Mp.obj.nonvanishingLocus t ∧ IsAffineOpen (Mp.obj.nonvanishingLocus t) ∧
      ∃ (T : Y.Opens)
        (_ : SheafOfModules.free (R := Y.ringCatSheaf.over T) PUnit ≅ L.obj.over T),
        Mp.obj.nonvanishingLocus t ≤ T := by
    obtain ⟨T, tr, hyT⟩ := Scheme.Modules.exists_mem_trivialization L.obj y
    obtain ⟨p, hp, Mp, hMp, t, hyt, htT, htaff⟩ := ha.exists_mem_nonvanishingLocus_le hyT
    exact ⟨p, hp, Mp, hMp, t, hyt, htaff, T, tr, htT⟩
  choose py hpy Mpy hMpy ty hyty hty_aff Ty try_ htyTy using hpt
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Y ↦ ((Mpy y).obj.nonvanishingLocus (ty y) : Set Y))
    (fun y ↦ ((Mpy y).obj.nonvanishingLocus (ty y)).isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyty y⟩)
  have hFne : F.Nonempty := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    obtain ⟨z, hzF, -⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y₀))
    exact ⟨z, hzF⟩
  let q : ℕ := F.card
  have hq_pos : 0 < q := Finset.card_pos.mpr hFne
  have hcardF : Fintype.card F = q := Fintype.card_coe F
  let yOf (j : Fin q) : Y := ((Fintype.equivFin F).symm (finCongr hcardF.symm j)).1
  let k₂ : ℕ := ∏ j : Fin q, py (yOf j)
  have hk₂_pos : 0 < k₂ := Finset.prod_pos fun j _ ↦ hpy (yOf j)
  obtain ⟨E₀, hE₀⟩ := LineBundleClass.mk_surjective (a ^ k₂)
  have ht_exists (j : Fin q) : ∃ tj : Γ(E₀.obj, ⊤),
      E₀.obj.nonvanishingLocus tj = (Mpy (yOf j)).obj.nonvanishingLocus (ty (yOf j)) := by
    have hdvd : py (yOf j) ∣ k₂ := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    let c : ℕ := k₂ / py (yOf j)
    have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hk₂_pos hdvd) (hpy (yOf j))
    let Mpow := InvertibleSheaf.npow (Mpy (yOf j)) c
    have hMpow : LineBundleClass.mk Mpow = LineBundleClass.mk E₀ := by
      rw [InvertibleSheaf.mk_npow, hMpy, ← pow_mul, Nat.mul_div_cancel' hdvd, hE₀]
    obtain ⟨iso⟩ := LineBundleClass.mk_eq_mk_iff.mp hMpow
    let tj := iso.hom.app ⊤ (InvertibleSheaf.npowSection (Mpy (yOf j)) c ⊤ (ty (yOf j)))
    refine ⟨tj, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_hom_app iso,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos _ hc_pos]
  choose t ht_nv using ht_exists
  let W (j : Fin q) : Y.Opens := E₀.obj.nonvanishingLocus (t j)
  have hW_aff (j : Fin q) : IsAffineOpen (W j) := by
    dsimp only [W]; rw [ht_nv j]; exact hty_aff (yOf j)
  have hW_ne (j : Fin q) : Nonempty (W j) :=
    ⟨⟨yOf j, by dsimp only [W]; rw [ht_nv j]; exact hyty (yOf j)⟩⟩
  have hW_cov : (⊤ : Y.Opens) ≤ ⨆ j : Fin q, W j := fun y _ ↦ by
    obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
    let j : Fin q := finCongr hcardF (Fintype.equivFin F ⟨z, hzF⟩)
    refine Opens.mem_iSup.mpr ⟨j, ?_⟩
    dsimp only [W]
    rw [ht_nv j]
    have hyOf : yOf j = z := by
      dsimp only [yOf, j]
      have hidx : finCongr hcardF.symm (finCongr hcardF (Fintype.equivFin F ⟨z, hzF⟩)) =
          Fintype.equivFin F ⟨z, hzF⟩ := by ext; simp
      rw [hidx, Equiv.symm_apply_apply]
    rw [hyOf]
    exact SetLike.mem_coe.mp hyz
  let eL (j : Fin q) : Γ(L.obj, W j) :=
    L.obj.presheaf.map (homOfLE (by dsimp only [W]; rw [ht_nv j]; exact htyTy (yOf j))).op
      (Scheme.Modules.trivializationGenerator L.obj (try_ (yOf j)))
  have heL_nv (j : Fin q) : L.obj.nonvanishingLocus (eL j) = W j := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact inf_eq_left.mpr (by dsimp only [W]; rw [ht_nv j]; exact htyTy (yOf j))
  have hden_exists (j : Fin q) : ∃ dj : Γ(Y, W j), dj ≠ 0 ∧
      ∀ (i : Fin e) (s : Γ(X, f ⁻¹ᵁ W j)),
        ∃ p : Γ(Y, W j), Y.germToFunctionField (W j) p =
          Y.germToFunctionField (W j) dj *
            β.repr (X.germToFunctionField (f ⁻¹ᵁ W j) s) i := by
    have _ : Nonempty (W j) := hW_ne j
    have hVj_aff : IsAffineOpen (f ⁻¹ᵁ W j) := (hW_aff j).preimage f
    have _ : Nonempty (f ⁻¹ᵁ W j) := inferInstance
    let φj := f.appLE (W j) (f ⁻¹ᵁ W j) le_rfl
    have H : IsPullback (Spec.map φj) hVj_aff.fromSpec (hW_aff j).fromSpec f :=
      IsOpenImmersion.isPullback _ _ _ _
        (IsAffineOpen.SpecMap_appLE_fromSpec f (hW_aff j) hVj_aff le_rfl).symm
        (by rw [(hW_aff j).opensRange_fromSpec, hVj_aff.opensRange_fromSpec])
    have hfinj : IsFinite (Spec.map φj) := MorphismProperty.of_isPullback H.flip ‹_›
    have _ := functionField_isFractionRing_of_isAffineOpen (X := Y) (W j) (hW_aff j)
    algebraize [φj.hom]
    have hmod_fin : Module.Finite Γ(Y, W j) Γ(X, f ⁻¹ᵁ W j) := by
      rwa [IsFinite.SpecMap_iff] at hfinj
    obtain ⟨G, hG⟩ := hmod_fin.fg_top
    have hpair (x : G × Fin e) : ∃ (num den : Γ(Y, W j)), den ≠ 0 ∧
        Y.germToFunctionField (W j) num =
          Y.germToFunctionField (W j) den *
            β.repr (X.germToFunctionField (f ⁻¹ᵁ W j) x.1.1) x.2 := by
      obtain ⟨num, den, hden, hfrac⟩ :=
        IsFractionRing.div_surjective (A := Γ(Y, W j))
          (β.repr (X.germToFunctionField (f ⁻¹ᵁ W j) x.1.1) x.2)
      have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
      have hden_ff : algebraMap Γ(Y, W j) Y.functionField den ≠ 0 := fun h0 ↦
        hden0 (Y.germToFunctionField_injective (W j) (h0.trans (map_zero _).symm))
      refine ⟨num, den, hden0, ?_⟩
      change algebraMap Γ(Y, W j) Y.functionField num =
        algebraMap Γ(Y, W j) Y.functionField den * _
      rw [← hfrac, mul_div_cancel₀ _ hden_ff]
    choose num den hden0 hden_eq using hpair
    let dj : Γ(Y, W j) := ∏ x : G × Fin e, den x
    have hdj0 : dj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hden0 x
    refine ⟨dj, hdj0, fun i s ↦ ?_⟩
    have hs : s ∈ Submodule.span Γ(Y, W j) (G : Set Γ(X, f ⁻¹ᵁ W j)) :=
      hG.symm ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem g hg =>
      let x₀ : G × Fin e := (⟨g, hg⟩, i)
      let rest : Γ(Y, W j) := ∏ x ∈ Finset.univ.erase x₀, den x
      have hdj_split : dj = rest * den x₀ :=
        (Finset.prod_erase_mul Finset.univ den (Finset.mem_univ x₀)).symm
      refine ⟨rest * num x₀, ?_⟩
      rw [map_mul, hden_eq x₀, ← mul_assoc, ← map_mul, ← hdj_split]
    | zero =>
      refine ⟨0, by simp⟩
    | add s₁ s₂ _ _ ih₁ ih₂ =>
      obtain ⟨p₁, hp₁⟩ := ih₁
      obtain ⟨p₂, hp₂⟩ := ih₂
      exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂, map_add, map_add, Finsupp.add_apply, mul_add]⟩
    | smul r s₁ _ ih =>
      obtain ⟨p₁, hp₁⟩ := ih
      refine ⟨r * p₁, ?_⟩
      have hff_smul : X.germToFunctionField (f ⁻¹ᵁ W j) (r • s₁) =
          Y.germToFunctionField (W j) r • X.germToFunctionField (f ⁻¹ᵁ W j) s₁ := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        congr 1
        change X.germToFunctionField (f ⁻¹ᵁ W j) (φj r) =
          f.functionFieldMap (Y.germToFunctionField (W j) r)
        have h1 : φj r = f.app (W j) r :=
          (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE f (U := W j)) r).symm
        rw [h1]
        exact (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap (W j)) r).symm
      rw [map_mul, hp₁, hff_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring
  choose den hden0 hden_clear using hden_exists
  obtain ⟨R₂, E₂, hE₂, δ, hδ_ne, hδ_div⟩ := exists_global_clearing_section E₀ t den hden0
  choose τ u hτ_nv hδ_eq using hδ_div
  let N₂ : ℕ := k₂ * R₂
  have hE₂_cls : LineBundleClass.mk E₂ = a ^ N₂ := by
    rw [hE₂, hE₀, ← pow_mul]
  have hupper (m : ℕ) (hfinY_m : FiniteCohomology K 0 (a ^ (m + N₂))) :
      FiniteCohomology K 0 ((LineBundleClass.pullback f a) ^ m) ∧
        cohomologyFinrank K 0 ((LineBundleClass.pullback f a) ^ m) ≤
          e * cohomologyFinrank K 0 (a ^ (m + N₂)) := by
    let Lm := InvertibleSheaf.npow L m
    have hLm : LineBundleClass.mk Lm = a ^ m := by rw [InvertibleSheaf.mk_npow, hL]
    let fLm := (InvertibleSheaf.pullback f).obj Lm
    have hfLm : LineBundleClass.mk fLm = (LineBundleClass.pullback f a) ^ m := by
      rw [← LineBundleClass.pullback_mk, hLm, ← LineBundleClass.pullbackHom_apply, map_pow,
        LineBundleClass.pullbackHom_apply]
    let Pm := InvertibleSheaf.tensorProduct Lm E₂
    have hPm : LineBundleClass.mk Pm = a ^ (m + N₂) := by
      rw [LineBundleClass.mk_tensorProduct, hLm, hE₂_cls, ← pow_add]
    rw [← hPm, finiteCohomology_zero_mk_iff] at hfinY_m
    let eLm (j : Fin q) : Γ(Lm.obj, W j) := InvertibleSheaf.npowSection L m (W j) (eL j)
    have heLm_nv (j : Fin q) : Lm.obj.nonvanishingLocus (eLm j) = W j := by
      rcases m.eq_zero_or_pos with rfl | hm_pos
      · exact InvertibleSheaf.nonvanishingLocus_npowSection_zero L (W j) (eL j)
      · rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hm_pos, heL_nv j]
    let feLm (j : Fin q) : Γ(fLm.obj, f ⁻¹ᵁ W j) := f.pullbackSections Lm.obj (W j) (eLm j)
    have hfeLm_nv (j : Fin q) : fLm.obj.nonvanishingLocus (feLm j) = f ⁻¹ᵁ W j := by
      rw [InvertibleSheaf.nonvanishingLocus_pullbackSections, heLm_nv j]
    let coord (σ : Γ(fLm.obj, ⊤)) (j : Fin q) : Γ(X, f ⁻¹ᵁ W j) :=
      Classical.choose (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hfeLm_nv j).ge
        (fLm.obj.presheaf.map (f ⁻¹ᵁ W j).leTop.op σ))
    have hcoord (σ : Γ(fLm.obj, ⊤)) (j : Fin q) :
        coord σ j • feLm j = fLm.obj.presheaf.map (f ⁻¹ᵁ W j).leTop.op σ :=
      Classical.choose_spec (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hfeLm_nv j).ge
        (fLm.obj.presheaf.map (f ⁻¹ᵁ W j).leTop.op σ))
    let pCoord (σ : Γ(fLm.obj, ⊤)) (i : Fin e) (j : Fin q) : Γ(Y, W j) :=
      Classical.choose (hden_clear j i (coord σ j))
    have hpCoord (σ : Γ(fLm.obj, ⊤)) (i : Fin e) (j : Fin q) :
        Y.germToFunctionField (W j) (pCoord σ i j) =
          Y.germToFunctionField (W j) (den j) *
            β.repr (X.germToFunctionField (f ⁻¹ᵁ W j) (coord σ j)) i :=
      Classical.choose_spec (hden_clear j i (coord σ j))
    let locSec (σ : Γ(fLm.obj, ⊤)) (i : Fin e) (j : Fin q) : Γ(Pm.obj, W j) :=
      (u j * pCoord σ i j) • InvertibleSheaf.tmulSection Lm E₂ (W j) (eLm j) (τ j)
    have hcompat (σ : Γ(fLm.obj, ⊤)) (i : Fin e) :
        TopCat.Presheaf.IsCompatible Pm.obj.presheaf W (locSec σ i) := by
      intro j₁ j₂
      let O12 : Y.Opens := W j₁ ⊓ W j₂
      have hη1 : genericPoint Y ∈ W j₁ :=
        ((genericPoint_spec Y).mem_open_set_iff (W j₁).isOpen).mpr (by simpa using hW_ne j₁)
      have hη2 : genericPoint Y ∈ W j₂ :=
        ((genericPoint_spec Y).mem_open_set_iff (W j₂).isOpen).mpr (by simpa using hW_ne j₂)
      have _ : Nonempty O12 := ⟨⟨genericPoint Y, hη1, hη2⟩⟩
      let V12 : X.Opens := f ⁻¹ᵁ O12
      have _ : Nonempty V12 := inferInstance
      let i₁ : O12 ⟶ W j₁ := homOfLE inf_le_left
      let i₂ : O12 ⟶ W j₂ := homOfLE inf_le_right
      let vi₁ : V12 ⟶ f ⁻¹ᵁ W j₁ := homOfLE (Scheme.Hom.preimage_mono f inf_le_left)
      let vi₂ : V12 ⟶ f ⁻¹ᵁ W j₂ := homOfLE (Scheme.Hom.preimage_mono f inf_le_right)
      have he1_nv : Lm.obj.nonvanishingLocus (Lm.obj.presheaf.map i₁.op (eLm j₁)) = O12 := by
        rw [Scheme.Modules.nonvanishingLocus_map, heLm_nv j₁]; exact inf_eq_left.mpr inf_le_left
      have hτ1_nv : E₂.obj.nonvanishingLocus (E₂.obj.presheaf.map i₁.op (τ j₁)) = O12 := by
        rw [Scheme.Modules.nonvanishingLocus_map, hτ_nv j₁]; exact inf_eq_left.mpr inf_le_left
      obtain ⟨α, hα⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he1_nv.ge
        (Lm.obj.presheaf.map i₂.op (eLm j₂))
      obtain ⟨γ, hγ⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hτ1_nv.ge
        (E₂.obj.presheaf.map i₂.op (τ j₂))
      have hcoord_rel : X.presheaf.map vi₁.op (coord σ j₁) =
          X.presheaf.map vi₂.op (coord σ j₂) * f.app O12 α := by
        have hfe1_nv : fLm.obj.nonvanishingLocus
            (fLm.obj.presheaf.map vi₁.op (feLm j₁)) = V12 := by
          rw [Scheme.Modules.nonvanishingLocus_map, hfeLm_nv j₁]
          exact inf_eq_left.mpr vi₁.le
        refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hfe1_nv.ge ?_
        dsimp only
        have hres1 : X.presheaf.map vi₁.op (coord σ j₁) • fLm.obj.presheaf.map vi₁.op (feLm j₁) =
            fLm.obj.presheaf.map V12.leTop.op σ := by
          rw [← fLm.obj.map_smul, hcoord σ j₁, ← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (vi₁ ≫ (f ⁻¹ᵁ W j₁).leTop) V12.leTop]
        have hres2 : X.presheaf.map vi₂.op (coord σ j₂) • fLm.obj.presheaf.map vi₂.op (feLm j₂) =
            fLm.obj.presheaf.map V12.leTop.op σ := by
          rw [← fLm.obj.map_smul, hcoord σ j₂, ← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (vi₂ ≫ (f ⁻¹ᵁ W j₂).leTop) V12.leTop]
        have hfe2 : fLm.obj.presheaf.map vi₂.op (feLm j₂) =
            f.app O12 α • fLm.obj.presheaf.map vi₁.op (feLm j₁) := by
          have h1 : fLm.obj.presheaf.map vi₁.op (feLm j₁) =
              f.pullbackSections Lm.obj O12 (Lm.obj.presheaf.map i₁.op (eLm j₁)) :=
            Scheme.Hom.pullbackSections_restrict f Lm.obj (W j₁) i₁ (eLm j₁)
          have h2 : fLm.obj.presheaf.map vi₂.op (feLm j₂) =
              f.pullbackSections Lm.obj O12 (Lm.obj.presheaf.map i₂.op (eLm j₂)) :=
            Scheme.Hom.pullbackSections_restrict f Lm.obj (W j₂) i₂ (eLm j₂)
          rw [h1, h2, ← hα, map_smulₛₗ]
          rfl
        rw [hres1, ← hres2, hfe2, smul_smul]
      have hdu_rel : Y.presheaf.map i₁.op (den j₁ * u j₁) =
          Y.presheaf.map i₂.op (den j₂ * u j₂) * γ := by
        refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hτ1_nv.ge ?_
        dsimp only
        have h1 : Y.presheaf.map i₁.op (den j₁ * u j₁) • E₂.obj.presheaf.map i₁.op (τ j₁) =
            E₂.obj.presheaf.map O12.leTop.op δ := by
          rw [← E₂.obj.map_smul, ← hδ_eq j₁, ← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (i₁ ≫ (W j₁).leTop) O12.leTop]
        have h2 : Y.presheaf.map i₂.op (den j₂ * u j₂) • E₂.obj.presheaf.map i₂.op (τ j₂) =
            E₂.obj.presheaf.map O12.leTop.op δ := by
          rw [← E₂.obj.map_smul, ← hδ_eq j₂, ← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (i₂ ≫ (W j₂).leTop) O12.leTop]
        rw [h1, ← h2, ← hγ, smul_smul]
      have hcoeff_eq : Y.presheaf.map i₁.op (u j₁ * pCoord σ i j₁) =
          Y.presheaf.map i₂.op (u j₂ * pCoord σ i j₂) * (α * γ) := by
        apply Y.germToFunctionField_injective O12
        have hβ_rel : β.repr (X.germToFunctionField (f ⁻¹ᵁ W j₁) (coord σ j₁)) i =
            Y.germToFunctionField O12 α *
              β.repr (X.germToFunctionField (f ⁻¹ᵁ W j₂) (coord σ j₂)) i := by
          have hff := congrArg (X.germToFunctionField V12) hcoord_rel
          have hα_ff : X.germToFunctionField V12 (f.app O12 α) =
              f.functionFieldMap (Y.germToFunctionField O12 α) :=
            (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap O12) α).symm
          rw [X.presheaf.germ_res_apply vi₁ (genericPoint X) _ (coord σ j₁), map_mul,
            X.presheaf.germ_res_apply vi₂ (genericPoint X) _ (coord σ j₂),
            hα_ff, mul_comm] at hff
          change _ = _
          rw [hff]
          have hsm : f.functionFieldMap (Y.germToFunctionField O12 α) *
              X.germToFunctionField (f ⁻¹ᵁ W j₂) (coord σ j₂) =
              Y.germToFunctionField O12 α •
                X.germToFunctionField (f ⁻¹ᵁ W j₂) (coord σ j₂) := rfl
          rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have hdu_ff := congrArg (Y.germToFunctionField O12) hdu_rel
        rw [Y.presheaf.germ_res_apply i₁ (genericPoint Y) _,
          map_mul, map_mul, Y.presheaf.germ_res_apply i₂ (genericPoint Y) _,
          map_mul] at hdu_ff
        rw [Y.presheaf.germ_res_apply i₁ (genericPoint Y) _,
          map_mul, map_mul, Y.presheaf.germ_res_apply i₂ (genericPoint Y) _,
          map_mul, map_mul, hpCoord σ i j₁, hpCoord σ i j₂, hβ_rel]
        linear_combination (β.repr (X.germToFunctionField (f ⁻¹ᵁ W j₂) (coord σ j₂)) i *
          Y.germToFunctionField O12 α) * hdu_ff
      change Pm.obj.presheaf.map i₁.op (locSec σ i j₁) = Pm.obj.presheaf.map i₂.op (locSec σ i j₂)
      dsimp only [locSec]
      rw [Pm.obj.map_smul, Pm.obj.map_smul, InvertibleSheaf.map_tmulSection,
        InvertibleSheaf.map_tmulSection, hcoeff_eq, ← hα, ← hγ,
        InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
        smul_smul, smul_smul]
      congr 1; ring
    let S_sheaf : TopCat.Sheaf AddCommGrpCat Y := ⟨Pm.obj.presheaf, Pm.obj.isSheaf⟩
    have hglue (σ : Γ(fLm.obj, ⊤)) (i : Fin e) :=
      S_sheaf.existsUnique_gluing' W ⊤ (fun j ↦ (W j).leTop) hW_cov (locSec σ i) (hcompat σ i)
    let Φ_fun (σ : Γ(fLm.obj, ⊤)) (i : Fin e) : Γ(Pm.obj, ⊤) := (hglue σ i).choose
    have hΦ_res (σ : Γ(fLm.obj, ⊤)) (i : Fin e) (j : Fin q) :
        Pm.obj.presheaf.map (W j).leTop.op (Φ_fun σ i) = locSec σ i j :=
      (hglue σ i).choose_spec.1 j
    have hΦ_add (σ₁ σ₂ : Γ(fLm.obj, ⊤)) : Φ_fun (σ₁ + σ₂) = Φ_fun σ₁ + Φ_fun σ₂ := by
      ext i
      refine TopCat.Sheaf.eq_of_locally_eq' S_sheaf W ⊤ (fun j ↦ (W j).leTop) hW_cov _ _ fun j ↦ ?_
      change Pm.obj.presheaf.map (W j).leTop.op (Φ_fun (σ₁ + σ₂) i) =
        Pm.obj.presheaf.map (W j).leTop.op (Φ_fun σ₁ i + Φ_fun σ₂ i)
      rw [map_add, hΦ_res, hΦ_res, hΦ_res]
      dsimp only [locSec]
      rw [← add_smul, ← mul_add]
      congr 2
      have _ : Nonempty (W j) := hW_ne j
      have _ : Nonempty (f ⁻¹ᵁ W j) := inferInstance
      apply Y.germToFunctionField_injective (W j)
      have hc_add : coord (σ₁ + σ₂) j = coord σ₁ j + coord σ₂ j :=
        Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hfeLm_nv j).ge (by
          dsimp only; rw [hcoord, map_add, add_smul, hcoord, hcoord])
      rw [map_add, hpCoord, hpCoord, hpCoord, hc_add, map_add, map_add, Finsupp.add_apply, mul_add]
    have hΦ_smul (c : K) (σ : Γ(fLm.obj, ⊤)) : Φ_fun (c • σ) = c • Φ_fun σ := by
      ext i
      refine TopCat.Sheaf.eq_of_locally_eq' S_sheaf W ⊤ (fun j ↦ (W j).leTop) hW_cov _ _ fun j ↦ ?_
      change Pm.obj.presheaf.map (W j).leTop.op (Φ_fun (c • σ) i) =
        Pm.obj.presheaf.map (W j).leTop.op (c • Φ_fun σ i)
      rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
            K Y Pm.obj c (Φ_fun σ i),
        Pm.obj.map_smul, hΦ_res, hΦ_res]
      dsimp only [locSec]
      rw [smul_smul]
      congr 1
      have _ : Nonempty (W j) := hW_ne j
      have _ : Nonempty (f ⁻¹ᵁ W j) := inferInstance
      let cY : Γ(Y, W j) := Y.presheaf.map (W j).leTop.op
        ((Y.baseRingToStructurePresheaf K).app (op ⊤) c)
      change u j * pCoord (c • σ) i j = cY * (u j * pCoord σ i j)
      have hpc : pCoord (c • σ) i j = cY * pCoord σ i j := by
        apply Y.germToFunctionField_injective (W j)
        have hc_smul : coord (c • σ) j = f.app (W j) cY • coord σ j := by
          refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hfeLm_nv j).ge ?_
          dsimp only
          rw [hcoord, Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
            fLm.obj.map_smul, smul_eq_mul, mul_smul, hcoord]
          congr 1
          have h1 : X.presheaf.map (f ⁻¹ᵁ W j).leTop.op
              ((X.baseRingToStructurePresheaf K).app (op ⊤) c) =
              (X.baseRingToStructurePresheaf K).app (op (f ⁻¹ᵁ W j)) c :=
            (ConcreteCategory.congr_hom
              ((X.baseRingToStructurePresheaf K).naturality (f ⁻¹ᵁ W j).leTop.op) c).symm
          have h2 : Y.presheaf.map (W j).leTop.op
              ((Y.baseRingToStructurePresheaf K).app (op ⊤) c) =
              (Y.baseRingToStructurePresheaf K).app (op (W j)) c :=
            (ConcreteCategory.congr_hom
              ((Y.baseRingToStructurePresheaf K).naturality (W j).leTop.op) c).symm
          have h3 := Scheme.Modules.app_baseRingToStructurePresheaf K f (W j) c
          change X.presheaf.map (f ⁻¹ᵁ W j).leTop.op
              ((X.baseRingToStructurePresheaf K).app (op ⊤) c) = f.app (W j) cY
          dsimp only [cY]
          rw [h1, h2, h3]
        have hff_c : X.germToFunctionField (f ⁻¹ᵁ W j) (coord (c • σ) j) =
            Y.germToFunctionField (W j) cY • X.germToFunctionField (f ⁻¹ᵁ W j) (coord σ j) := by
          have hff_cY : X.germToFunctionField (f ⁻¹ᵁ W j) (f.app (W j) cY) =
              f.functionFieldMap (Y.germToFunctionField (W j) cY) :=
            (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap (W j)) cY).symm
          rw [hc_smul, smul_eq_mul, map_mul, hff_cY]
          rfl
        rw [hpCoord, map_mul, hpCoord, hff_c, map_smul, Finsupp.smul_apply, smul_eq_mul]
        ring
      rw [hpc]; ring
    let Φ : Γ(fLm.obj, ⊤) →ₗ[K] (Fin e → Γ(Pm.obj, ⊤)) :=
      { toFun := Φ_fun, map_add' := hΦ_add, map_smul' := hΦ_smul }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro σ hσ
      let j₀ : Fin q := ⟨0, hq_pos⟩
      have _ : Nonempty (W j₀) := hW_ne j₀
      have _ : Nonempty (f ⁻¹ᵁ W j₀) := inferInstance
      have hu0 : u j₀ ≠ 0 := by
        intro hu_zero
        have hδ0 : E₂.obj.presheaf.map (W j₀).leTop.op δ = 0 := by
          rw [hδ_eq j₀, hu_zero, mul_zero, zero_smul]
        exact hδ_ne (E₂.map_injective_of_isIntegral (W j₀).leTop (hδ0.trans (map_zero _).symm))
      have hcoord0 : coord σ j₀ = 0 := by
        apply X.germToFunctionField_injective (f ⁻¹ᵁ W j₀)
        rw [map_zero]
        apply β.repr.injective
        ext i
        rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
        have hres0 : locSec σ i j₀ = 0 := by
          have := congrArg (fun g : Fin e → Γ(Pm.obj, ⊤) ↦
            Pm.obj.presheaf.map (W j₀).leTop.op (g i)) hσ
          simpa only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hΦ_res, Pi.zero_apply, map_zero] using
            this
        have hnv_tmul : Pm.obj.nonvanishingLocus
            (InvertibleSheaf.tmulSection Lm E₂ (W j₀) (eLm j₀) (τ j₀)) = W j₀ := by
          rw [InvertibleSheaf.nonvanishingLocus_tmulSection, heLm_nv j₀, hτ_nv j₀, inf_idem]
        have hup0 : u j₀ * pCoord σ i j₀ = 0 :=
          Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv_tmul.ge
            (hres0.trans (zero_smul _ _).symm)
        have hp0 : pCoord σ i j₀ = 0 := (mul_eq_zero.mp hup0).resolve_left hu0
        have hdp0 : Y.germToFunctionField (W j₀) (den j₀) *
            β.repr (X.germToFunctionField (f ⁻¹ᵁ W j₀) (coord σ j₀)) i = 0 := by
          rw [← hpCoord σ i j₀, hp0, map_zero]
        have hden_ff : Y.germToFunctionField (W j₀) (den j₀) ≠ 0 := fun h0 ↦
          hden0 j₀ (Y.germToFunctionField_injective (W j₀) (h0.trans (map_zero _).symm))
        exact (mul_eq_zero.mp hdp0).resolve_left hden_ff
      have hσ_res : fLm.obj.presheaf.map (f ⁻¹ᵁ W j₀).leTop.op σ = 0 := by
        rw [← hcoord σ j₀, hcoord0, zero_smul]
      exact fLm.map_injective_of_isIntegral (f ⁻¹ᵁ W j₀).leTop (hσ_res.trans (map_zero _).symm)
    have hfinX : FiniteDimensional K Γ(fLm.obj, ⊤) := Module.Finite.of_injective Φ hΦ_inj
    have hrk_le := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hrk_le
    refine ⟨?_, ?_⟩
    · rwa [← hfLm, finiteCohomology_zero_mk_iff]
    · rw [← hfLm, ← hPm, cohomologyFinrank_zero_mk_eq_finrank_globalSections,
        cohomologyFinrank_zero_mk_eq_finrank_globalSections]
      exact hrk_le
  exact ⟨N₂, hupper⟩

/-- For a finite dominant `K`-morphism `f : X ⟶ Y` between integral `K`-schemes and an ample line
bundle class `a` on `Y` with finite `H⁰(Y, a^m)` for all `m > 0`, the pullback `f^* a` also has
finite `H⁰(X, (f^* a)^m)` for all `m > 0`, and its `d`-dimensional volume scales by
`[K(X) : f^* K(Y)]`. -/
public theorem ennrealVolume_pullback_of_isFinite_of_isDominant {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsFinite f] [IsDominant f]
    {a : LineBundleClass Y} (ha : a.IsAmple) (d : ℕ)
    (hfinY : ∀ m : ℕ, 0 < m → FiniteCohomology K 0 (a ^ m)) :
    (∀ m : ℕ, 0 < m → FiniteCohomology K 0 ((LineBundleClass.pullback f a) ^ m)) ∧
      ennrealVolume K d (LineBundleClass.pullback f a) =
        (Module.finrank f.functionFieldMap.hom.fieldRange X.functionField : ℝ≥0∞) *
          ennrealVolume K d a := by
  obtain ⟨N₁, hlower⟩ := exists_volume_lower_bound f ha hfinY
  obtain ⟨N₂, hupper⟩ := exists_volume_upper_bound (K := K) f ha
  let e : ℕ := Module.finrank f.functionFieldMap.hom.fieldRange X.functionField
  -- Combine Step A and Step B to transfer `FiniteCohomology K 0` and compute `ennrealVolume`.
  have hfinX : ∀ m : ℕ, 0 < m → FiniteCohomology K 0 ((LineBundleClass.pullback f a) ^ m) :=
    fun m hm ↦ (hupper m (hfinY (m + N₂) (Nat.add_pos_left hm N₂))).1
  refine ⟨hfinX, ?_⟩
  let uY (m : ℕ) : ℝ≥0∞ :=
    (cohomologyFinrank K 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)
  let uX (m : ℕ) : ℝ≥0∞ :=
    (cohomologyFinrank K 0 ((LineBundleClass.pullback f a) ^ m) : ℝ≥0∞) *
      (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)
  rw [ennrealVolume_def, ennrealVolume_def]
  change Filter.limsup uX Filter.atTop = (e : ℝ≥0∞) * Filter.limsup uY Filter.atTop
  have hdiv_pow (p₁ p₂ : ℕ) (hp₂ : p₂ ≠ 0) :
      ((p₁ : ℝ≥0∞) / (p₂ : ℝ≥0∞)) ^ d = (p₁ : ℝ≥0∞) ^ d / (p₂ : ℝ≥0∞) ^ d := by
    have hp₂' : (p₂ : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp₂
    have hp₂d' : (p₂ : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d hp₂'
    rw [← ENNReal.coe_natCast p₁, ← ENNReal.coe_natCast p₂, ← ENNReal.coe_div hp₂',
      ← ENNReal.coe_pow, div_pow, ENNReal.coe_div hp₂d', ENNReal.coe_pow, ENNReal.coe_pow]
  refine le_antisymm ?_ ?_
  · have hev : ∀ᶠ m : ℕ in Filter.atTop,
        uX m ≤ (e : ℝ≥0∞) * ((((m + N₂ : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)) ^ d * uY (m + N₂)) := by
      refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
      have hrk : (cohomologyFinrank K 0 ((LineBundleClass.pullback f a) ^ m) : ℝ≥0∞) ≤
          (e : ℝ≥0∞) * (cohomologyFinrank K 0 (a ^ (m + N₂)) : ℝ≥0∞) := by
        exact_mod_cast (hupper m (hfinY (m + N₂) (by omega))).2
      have hmn0 : (((m + N₂ : ℕ) : ℝ≥0∞) ^ d) ≠ 0 :=
        pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      have hmn_top : (((m + N₂ : ℕ) : ℝ≥0∞) ^ d) ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
      have hdiv_cancel :
          ((((m + N₂ : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)) ^ d) *
            ((cohomologyFinrank K 0 (a ^ (m + N₂)) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) /
              (((m + N₂ : ℕ) : ℝ≥0∞) ^ d)) =
          (cohomologyFinrank K 0 (a ^ (m + N₂)) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ d) := by
        rw [hdiv_pow (m + N₂) m (by omega), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc ((m + N₂ : ℕ) : ℝ≥0∞) ^ d * ((m : ℝ≥0∞) ^ d)⁻¹ *
              ((cohomologyFinrank K 0 (a ^ (m + N₂)) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) *
                (((m + N₂ : ℕ) : ℝ≥0∞) ^ d)⁻¹)
            = (((m + N₂ : ℕ) : ℝ≥0∞) ^ d * (((m + N₂ : ℕ) : ℝ≥0∞) ^ d)⁻¹) *
                ((cohomologyFinrank K 0 (a ^ (m + N₂)) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) *
                  ((m : ℝ≥0∞) ^ d)⁻¹) := by ring
          _ = 1 * _ := by rw [ENNReal.mul_inv_cancel hmn0 hmn_top]
          _ = _ := one_mul _
      dsimp only [uX, uY]
      rw [hdiv_cancel, ← mul_div_assoc, ← mul_assoc]
      gcongr
    calc Filter.limsup uX Filter.atTop
        ≤ Filter.limsup (fun m : ℕ ↦ (e : ℝ≥0∞) *
            ((((m + N₂ : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)) ^ d * uY (m + N₂))) Filter.atTop :=
          Filter.limsup_le_limsup hev
      _ = (e : ℝ≥0∞) * Filter.limsup (fun m : ℕ ↦
            (((m + N₂ : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)) ^ d * uY (m + N₂)) Filter.atTop :=
          ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top e)
      _ = (e : ℝ≥0∞) * Filter.limsup (fun m : ℕ ↦ uY (m + N₂)) Filter.atTop := by
          rw [limsup_mul_tendsto_one_ennreal (tendsto_add_div_pow_one_ennreal N₂ d)]
      _ = (e : ℝ≥0∞) * Filter.limsup uY Filter.atTop := by
          rw [limsup_add_nat_ennreal uY N₂]
  · have hev : ∀ᶠ m : ℕ in Filter.atTop,
        (e : ℝ≥0∞) * (((m : ℝ≥0∞) / ((m + N₁ : ℕ) : ℝ≥0∞)) ^ d * uY m) ≤ uX (m + N₁) := by
      refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
      have hrk : (e : ℝ≥0∞) * (cohomologyFinrank K 0 (a ^ m) : ℝ≥0∞) ≤
          (cohomologyFinrank K 0 ((LineBundleClass.pullback f a) ^ (m + N₁)) : ℝ≥0∞) := by
        exact_mod_cast hlower m (by omega) (hfinX (m + N₁) (by omega))
      have hm0 : ((m : ℝ≥0∞) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      have hm_top : ((m : ℝ≥0∞) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
      have hdiv_cancel :
          (((m : ℝ≥0∞) / ((m + N₁ : ℕ) : ℝ≥0∞)) ^ d) *
            ((cohomologyFinrank K 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)) =
          (cohomologyFinrank K 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) /
            (((m + N₁ : ℕ) : ℝ≥0∞) ^ d) := by
        rw [hdiv_pow m (m + N₁) (by omega), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc (m : ℝ≥0∞) ^ d * (((m + N₁ : ℕ) : ℝ≥0∞) ^ d)⁻¹ *
              ((cohomologyFinrank K 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) * ((m : ℝ≥0∞) ^ d)⁻¹)
            = ((m : ℝ≥0∞) ^ d * ((m : ℝ≥0∞) ^ d)⁻¹) *
                ((cohomologyFinrank K 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) *
                  (((m + N₁ : ℕ) : ℝ≥0∞) ^ d)⁻¹) := by ring
          _ = 1 * _ := by rw [ENNReal.mul_inv_cancel hm0 hm_top]
          _ = _ := one_mul _
      dsimp only [uX, uY]
      rw [hdiv_cancel, ← mul_div_assoc, ← mul_assoc]
      gcongr
    calc (e : ℝ≥0∞) * Filter.limsup uY Filter.atTop
        = (e : ℝ≥0∞) * Filter.limsup (fun m : ℕ ↦
            ((m : ℝ≥0∞) / ((m + N₁ : ℕ) : ℝ≥0∞)) ^ d * uY m) Filter.atTop := by
          rw [limsup_mul_tendsto_one_ennreal (tendsto_div_add_pow_one_ennreal N₁ d)]
      _ = Filter.limsup (fun m : ℕ ↦ (e : ℝ≥0∞) *
            (((m : ℝ≥0∞) / ((m + N₁ : ℕ) : ℝ≥0∞)) ^ d * uY m)) Filter.atTop :=
          (ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top e)).symm
      _ ≤ Filter.limsup (fun m : ℕ ↦ uX (m + N₁)) Filter.atTop := Filter.limsup_le_limsup hev
      _ = Filter.limsup uX Filter.atTop := limsup_add_nat_ennreal uX N₁

/-- **Mumford's degree theorem from an ample cube-satisfying bundle.** Over an algebraically closed
field `K`, if an abelian variety `A` admits an ample line-bundle class `L` satisfying the cube
identity, then for every `n ≠ 0`, `mulBy A n` is an isogeny of degree `|n|^{2g}`. -/
theorem isIsogeny_and_degree_mulBy_of_isAmple_of_satisfiesCubeIdentity [IsAlgClosed K]
    (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0)
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) (hcube : SatisfiesCubeIdentity A L) :
    IsIsogeny (mulBy A n) ∧
      PaperLib.AlgebraicGeometry.AbelianVariety.degree (mulBy A n) =
        n.natAbs ^ (2 * Module.finrank K A.TangentSpace) := by
  let g : ℕ := Module.finrank K A.TangentSpace
  have hdimA : A.dim = (g : ℕ) := by rw [← finrank_tangentSpace_eq_dim]
  rcases g.eq_zero_or_pos with hg0 | hg_pos
  · have hdim0 : A.dim = 0 := by rw [hdimA, hg0]; rfl
    rw [mulBy_eq_id_of_dim_eq_zero hdim0 n]
    exact ⟨isIsogeny_id A, by
      rw [PaperLib.AlgebraicGeometry.AbelianVariety.degree_id]
      change 1 = n.natAbs ^ (2 * g)
      rw [hg0]
      simp⟩
  · let M := L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L
    have hM : M.IsAmple := hL.mul (isAmple_pullback_mulBy_neg_one hL)
    have hM_cube : SatisfiesCubeIdentity A M := hcube.mul_pullback_neg_one
    have hM_sym : IsSymmetricLineBundle A M := isSymmetricLineBundle_mul_pullback_neg_one A L
    -- Step 1: `mulBy A n` is an isogeny via kernel quasi-affineness and properness.
    have hisog : IsIsogeny (mulBy A n) := by
      rw [PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isFinite_kernel_and_dim_eq]
      refine ⟨?_, rfl⟩
      let gN := PaperLib.AlgebraicGeometry.AbelianVariety.Hom.toGrpHom (mulBy A n)
      let ιKer := (kernel.ι gN).hom.hom.left
      have hpb := (GroupScheme.isPullback_kernel_left gN).flip
      have _ : IsClosedImmersion ιKer := MorphismProperty.of_isPullback hpb inferInstance
      have hker_comp : ιKer ≫ Hom.toSchemeHom (mulBy A n) =
          (kernel gN).X.hom ≫ A.zeroSection := by
        rw [← PaperLib.AlgebraicGeometry.AbelianVariety.Hom.toGrpHom_hom_hom_left (mulBy A n)]
        exact hpb.w.symm
      have _ : (kernel gN).X.left.IsQuasiAffine :=
        isQuasiAffine_of_isAffineHom_of_comp_mulBy_eq_zeroSection hL hcube hn ιKer
          ⟨(kernel gN).X.hom, hker_comp⟩
      exact PaperLib.AlgebraicGeometry.isFinite_of_isProper_of_isQuasiAffine (kernel gN).X.hom
    refine ⟨hisog, ?_⟩
    -- Step 2: Project `A` finitely and surjectively onto `ℙ^g_K` to establish `0 < vol(M) < ∞`
    -- and `FiniteCohomology K 0` for all `M ^ m` (`m ≥ 1`).
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    have _ : IsProper (A.toScheme ↘ Spec (.of K)) := (inferInstance : IsProper A.toOver.hom)
    have hdim_scheme : topologicalKrullDim A.toScheme = (g : ℕ) := by
      rw [← A.dim_def, hdimA]
    obtain ⟨k₀, hk₀, ψ, hψ_over, hψ_fin, hψ_surj, hψ_pull⟩ :=
      exists_isFinite_surjective_to_proj (K := K) (X := A.toScheme) hdim_scheme hM
    have _ : ψ.IsOver (Spec (.of K)) := hψ_over
    have _ : IsFinite ψ := hψ_fin
    have _ : Surjective ψ := hψ_surj
    have _ : IsDominant ψ := inferInstance
    let P := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (g + 1) → K))
    let O1 := projTwistingClass K (Fin (g + 1) → K) 1
    have hO1_ample : O1.IsAmple := by
      dsimp only [O1]
      rw [projTwistingClass_def]
      exact TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (Fin (g + 1) → K) one_pos
    have hO1_fin : ∀ m : ℕ, 0 < m → FiniteCohomology K 0 (O1 ^ m) := fun m _ ↦ by
      rw [projTwistingClass_pow]
      exact finiteCohomology_zero_projTwistingClass K
        (Pi.basisFun K (Fin (g + 1))) hg_pos (by simp) _
    have hO1_vol : ennrealVolume K g O1 = 1 := by
      have h := ennrealVolume_projTwistingClass K
        (Pi.basisFun K (Fin (g + 1))) hg_pos (by simp) 1
      simpa [O1] using h
    obtain ⟨hMk₀_fin, hMk₀_vol⟩ :=
      ennrealVolume_pullback_of_isFinite_of_isDominant ψ hO1_ample g hO1_fin
    rw [hψ_pull] at hMk₀_fin hMk₀_vol
    rw [hO1_vol, mul_one] at hMk₀_vol
    obtain ⟨N₀, -, hgenM⟩ :=
      hM.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial A.toScheme)
    have hsecM : ∀ r ≥ N₀, ∃ E : InvertibleSheaf A.toScheme,
        LineBundleClass.mk E = M ^ r ∧ ∃ s : Γ(E.obj, ⊤), s ≠ 0 := by
      intro r hr
      obtain ⟨E, hE⟩ := LineBundleClass.mk_surjective (M ^ r)
      obtain ⟨s, hx, -⟩ := (hgenM r hr E (by rw [LineBundleClass.mk_trivial, mul_one, hE])).2
        A.zeroPoint
      refine ⟨E, hE, s, fun hs0 ↦ ?_⟩
      rw [hs0, Scheme.Modules.nonvanishingLocus_zero] at hx
      exact hx
    have hM_fin : ∀ m : ℕ, 0 < m → FiniteCohomology K 0 (M ^ m) := fun m hm ↦ by
      let q := m + N₀ + 1
      have hq_pos : 0 < q := by omega
      have hle : m + N₀ ≤ q * k₀ := by dsimp only [q]; nlinarith
      let r := q * k₀ - m
      have hmul_eq : M ^ m * M ^ r = (M ^ k₀) ^ q := by
        rw [← pow_add, show m + r = q * k₀ by dsimp only [r]; omega, mul_comm q k₀, pow_mul]
      have hfin_prod : FiniteCohomology K 0 (M ^ m * M ^ r) := hmul_eq ▸ hMk₀_fin q hq_pos
      exact finiteCohomology_zero_of_mul_exists_ne_zero K
        (hsecM r (by omega)) hfin_prod
    have hpow_k₀ : ennrealVolume K g (M ^ k₀) = (k₀ : ℝ≥0∞) ^ g * ennrealVolume K g M :=
      ennrealVolume_pow K g M hk₀
        (Or.inr ⟨(eventually_ge_atTop 1).mono fun m hm ↦ hM_fin m hm, N₀, hsecM⟩)
    obtain ⟨_, _, L₀, -, s₀, hη₀, -, hU₀_aff⟩ :=
      hO1_ample.exists_mem_nonvanishingLocus_le (U := ⊤) (Opens.mem_top (genericPoint P))
    let U₀ : P.Opens := L₀.obj.nonvanishingLocus s₀
    have _ : Nonempty U₀ := ⟨⟨genericPoint P, hη₀⟩⟩
    have heψ_pos :
        0 < Module.finrank ψ.functionFieldMap.hom.fieldRange A.toScheme.functionField :=
      (exists_functionField_basis_in_sections ψ hU₀_aff).1
    have hvolM_ne0 : ennrealVolume K g M ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpow_k₀
      rw [hpow_k₀] at hMk₀_vol
      have : (Module.finrank ψ.functionFieldMap.hom.fieldRange A.toScheme.functionField : ℝ≥0∞) =
          0 := hMk₀_vol.symm
      exact heψ_pos.ne' (Nat.cast_eq_zero.mp this)
    have hvolM_neTop : ennrealVolume K g M ≠ ⊤ := by
      intro htop
      have hk₀_ne0 : ((k₀ : ℝ≥0∞) ^ g) ≠ 0 := pow_ne_zero g (Nat.cast_ne_zero.mpr (by omega))
      rw [htop, ENNReal.mul_top hk₀_ne0] at hpow_k₀
      rw [hpow_k₀] at hMk₀_vol
      exact ENNReal.natCast_ne_top _ hMk₀_vol.symm
    -- Step 3: Apply volume scaling to `mulBy A n` on `M` and cancel `vol(M)`.
    let fn := Hom.toSchemeHom (mulBy A n)
    have _ : fn.IsOver (Spec (.of K)) := ⟨(Hom.toOverHom (mulBy A n)).w⟩
    have _ : IsFinite fn := hisog.isFinite
    have _ : IsDominant fn := PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.isDominant hisog
    have hvol_fn := (ennrealVolume_pullback_of_isFinite_of_isDominant fn hM g hM_fin).2
    have hquad : LineBundleClass.pullback fn M = M ^ (n.natAbs ^ 2) := by
      have h1 := hM_cube.pullback_mulBy_of_isSymmetricLineBundle hM_sym n
      rwa [show M ^ (n ^ 2) = M ^ (n.natAbs ^ 2) by
        rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq]] at h1
    have hnsq_pos : 0 < n.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hn) 2
    have hvol_pow : ennrealVolume K g (M ^ (n.natAbs ^ 2)) =
        ((n.natAbs ^ (2 * g) : ℕ) : ℝ≥0∞) * ennrealVolume K g M := by
      rw [ennrealVolume_pow K g M hnsq_pos
        (Or.inr ⟨(eventually_ge_atTop 1).mono fun m hm ↦ hM_fin m hm, N₀, hsecM⟩)]
      congr 1
      rw [← Nat.cast_pow, ← pow_mul]
    rw [hquad, hvol_pow,
      ← PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.degree_eq_finrank_functionField hisog]
      at hvol_fn
    have hcast :
        ((n.natAbs ^ (2 * g) : ℕ) : ℝ≥0∞) =
          ((PaperLib.AlgebraicGeometry.AbelianVariety.degree (mulBy A n) : ℕ) : ℝ≥0∞) :=
      (ENNReal.mul_left_inj hvolM_ne0 hvolM_neTop).mp hvol_fn
    exact (Nat.cast_inj (R := ℝ≥0∞)).mp hcast.symm

end VolumeScaling

end

end TauCeti.AlgebraicGeometry.AbelianVariety
