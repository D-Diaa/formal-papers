module

public import PaperLib.AlgebraicGeometry.Foliation.Ekedahl.Correspondence

import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward

/-!
# Height-One Purely Inseparable Factorization Over Perfect Fields

Over a perfect field `k` of prime characteristic `p`, this module establishes the height-one
factorization of arbitrary purely inseparable `k`-morphisms between normal `k`-varieties
(`\ref{factorisation}`), together with the induced strong-induction principle on function-field
degree and a negative witness showing that `F_X ≫ F_X` on `𝔸¹_{𝔽_p}` is purely inseparable
without being of height one:

1. **Height-one factorization and induction (`\ref{factorisation}`)**:
   - `exists_heightOne_factorization`: every non-separable purely inseparable `k`-morphism
     `f : X ⟶ Y` between normal `k`-varieties factors through the height-one quotient
     `g = quotientHom p hX (morphismFoliation (Spec (.of k)) f)` and a purely inseparable
     `k`-morphism `f₂ : X / ℱ ⟶ Y` of strictly smaller degree
     `[K(X/ℱ) : K(Y)] < [K(X) : K(Y)]`.
   - `IsPurelyInseparableMorphism.induction_heightOne`: any property of `k`-morphisms between
     normal `k`-varieties that holds on height-one purely inseparable `k`-morphisms and is closed
     under composition holds for every purely inseparable `k`-morphism between normal
     `k`-varieties.
2. **Negative `[Nontrivial]` witness**:
   - `not_isHeightOne_frobenius_sq_affineLine`: on `𝔸¹_{𝔽_p}`, the iterated Frobenius
     `X.frobenius p hX ≫ X.frobenius p hX` is purely inseparable yet not height-one purely
     inseparable.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.exists_heightOne_factorization`
* `AlgebraicGeometry.Scheme.Hom.IsPurelyInseparableMorphism.induction_heightOne`
* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.not_isHeightOne_frobenius_sq_affineLine`
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-! ### 1. Height-one factorization of purely inseparable morphisms (`\ref{factorisation}`) -/

namespace Hom

section HeightOneFactorization

/-- **Factorisation into height-one purely inseparable morphisms**: any non-separable purely
inseparable `k`-morphism `f : X ⟶ Y` between normal `k`-varieties factors through the height-one
quotient `g := quotientHom p hX (morphismFoliation (Spec (.of k)) f)` and a purely inseparable
`k`-morphism `f₂ : Z ⟶ Y` of strictly smaller function-field degree. -/
theorem exists_heightOne_factorization {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] [IsVarietyOver (X := X) k]
    [IsIntegral X] [IsIntegral Y] [IsNormalScheme X] [IsNormalScheme Y] (hX : (p : Γ(X, ⊤)) = 0)
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (hf : f.IsPurelyInseparableMorphism)
    (hnsep : have _ := hf.isDominant; ¬ f.IsSeparableMorphism) :
    let ℱ := TangentSubsheaf.morphismFoliation (Spec (.of k)) f
    let Z := TangentSubsheaf.quotientScheme p hX ℱ
    let g := TangentSubsheaf.quotientHom p hX ℱ
    ∃ (f₂ : Z ⟶ Y) (_ : f₂.IsOver (Spec (.of k))),
      g ≫ f₂ = f ∧ f₂.IsPurelyInseparableMorphism ∧ ¬ g.IsSeparableMorphism ∧
      let _ : IsDominant f := hf.isDominant
      let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
      ∀ (_ : IsDominant f₂),
        let _ : Algebra Y.functionField Z.functionField := f₂.functionFieldAlgebra
        Module.finrank Y.functionField Z.functionField <
          Module.finrank Y.functionField X.functionField := by
  intro ℱ Z g
  have _ : IsFinite f := hf.1
  have _ : Surjective f := hf.2.1
  have _ : IsDominant f := hf.isDominant
  obtain ⟨f₂, hgf₂, hf₂_over⟩ :=
    TangentSubsheaf.exists_factorThrough_quotientScheme (k := k) p hX f
  have _ : Surjective g :=
    (TangentSubsheaf.isHeightOnePurelyInseparable_quotientHom p hX ℱ).1.2.1
  have _ : IsDominant g :=
    (TangentSubsheaf.isHeightOnePurelyInseparable_quotientHom p hX ℱ).1.isDominant
  have _ : LocallyOfFiniteType (f₂ ≫ (Y ↘ Spec (.of k))) := by
    rw [(Scheme.Hom.isOver_iff (S := Spec (.of k))).mp hf₂_over]; infer_instance
  have _ : IsSeparated (f₂ ≫ (Y ↘ Spec (.of k))) := by
    rw [(Scheme.Hom.isOver_iff (S := Spec (.of k))).mp hf₂_over]; infer_instance
  have hf₂_fin : IsFinite f₂ :=
    TangentSubsheaf.isFinite_right_of_comp g f₂ f (Y ↘ Spec (.of k)) hgf₂
  have hf₂_surj : Surjective f₂ :=
    ⟨Function.Surjective.of_comp (f := f₂.base) (g := g.base) (by
      rw [← TopCat.coe_comp, ← Scheme.Hom.comp_base, hgf₂]; exact f.surjective)⟩
  have hf₂_dom : IsDominant f₂ := ⟨hf₂_surj.1.denseRange⟩
  let _ : IsDominant f₂ := hf₂_dom
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let _ : Algebra Y.functionField Z.functionField := f₂.functionFieldAlgebra
  let _ : Algebra Z.functionField X.functionField := g.functionFieldAlgebra
  have _ : IsScalarTower Y.functionField Z.functionField X.functionField := .of_algebraMap_eq
    fun y ↦ by
      change f.functionFieldMap y = g.functionFieldMap (f₂.functionFieldMap y)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
        Scheme.Hom.functionFieldMap_congr hgf₂]
  have hf₂_insep : f₂.IsPurelyInseparableMorphism := ⟨hf₂_fin, hf₂_surj, fun {_} ↦ by
    have _ : IsPurelyInseparable Y.functionField X.functionField := hf.2.2
    exact IsPurelyInseparable.tower_bot Y.functionField Z.functionField X.functionField⟩
  have hg_nsep : ¬ g.IsSeparableMorphism := fun hsep ↦ hnsep <|
    (TangentSubsheaf.morphismFoliation_eq_bot_iff_isSeparableMorphism k f).mp <| by
      rw [← TangentSubsheaf.morphismFoliation_quotientHom p hX
        (TangentSubsheaf.isFoliation_morphismFoliation k f)
        (TangentSubsheaf.isPClosed_morphismFoliation (Spec (.of k)) f p hX)]
      exact (TangentSubsheaf.morphismFoliation_eq_bot_iff_isSeparableMorphism k g).mpr hsep
  have _ := f.finiteDimensional_functionField
  have _ := f₂.finiteDimensional_functionField
  have _ := g.finiteDimensional_functionField
  have hmul := Module.finrank_mul_finrank Y.functionField Z.functionField X.functionField
  have h1_lt : 1 < Module.finrank Z.functionField X.functionField := by
    rw [TangentSubsheaf.finrank_quotientScheme p hX
      (TangentSubsheaf.isFoliation_morphismFoliation k f)
      (TangentSubsheaf.isPClosed_morphismFoliation (Spec (.of k)) f p hX)]
    exact Nat.one_lt_pow (Nat.pos_of_ne_zero fun hr0 ↦ hnsep
      ((TangentSubsheaf.rank_morphismFoliation_eq_zero_iff_isSeparableMorphism k f).mp hr0)).ne'
      hp.out.one_lt
  refine ⟨f₂, hf₂_over, hgf₂, hf₂_insep, hg_nsep, fun _ ↦ ?_⟩
  exact hmul ▸ lt_mul_of_one_lt_right Module.finrank_pos h1_lt

/-- **Height-one induction principle for purely inseparable `k`-morphisms**: any property `P` of
`k`-morphisms between normal `k`-varieties that holds on height-one purely inseparable
`k`-morphisms and is closed under composition holds for every purely inseparable `k`-morphism
between normal `k`-varieties. -/
theorem IsPurelyInseparableMorphism.induction_heightOne {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (P : ∀ {A B : Scheme.{u}} [Scheme.Over A (Spec (.of k))] [Scheme.Over B (Spec (.of k))]
      [IsVarietyOver (X := A) k] [IsVarietyOver (X := B) k] [IsIntegral A] [IsIntegral B]
      [IsNormalScheme A] [IsNormalScheme B], (A ⟶ B) → Prop)
    (h_heightOne : ∀ {A B : Scheme.{u}} [Scheme.Over A (Spec (.of k))]
      [Scheme.Over B (Spec (.of k))] [IsVarietyOver (X := A) k] [IsVarietyOver (X := B) k]
      [IsIntegral A] [IsIntegral B] [IsNormalScheme A] [IsNormalScheme B]
      (hA : (p : Γ(A, ⊤)) = 0) (g : A ⟶ B) [g.IsOver (Spec (.of k))],
      g.IsHeightOnePurelyInseparable p hA → P g)
    (h_comp : ∀ {A B C : Scheme.{u}} [Scheme.Over A (Spec (.of k))] [Scheme.Over B (Spec (.of k))]
      [Scheme.Over C (Spec (.of k))] [IsVarietyOver (X := A) k] [IsVarietyOver (X := B) k]
      [IsVarietyOver (X := C) k] [IsIntegral A] [IsIntegral B] [IsIntegral C]
      [IsNormalScheme A] [IsNormalScheme B] [IsNormalScheme C]
      {g : A ⟶ B} {f₂ : B ⟶ C} [g.IsOver (Spec (.of k))] [f₂.IsOver (Spec (.of k))],
      P g → P f₂ → P (g ≫ f₂))
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsVarietyOver (X := X) k] [IsVarietyOver (X := Y) k] [IsIntegral X] [IsIntegral Y]
    [IsNormalScheme X] [IsNormalScheme Y] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (hf : f.IsPurelyInseparableMorphism) : P f := by
  have _ : (Spec (.of k)).IsPerfect p := inferInstance
  have hmain : ∀ n : ℕ, ∀ {A B : Scheme.{u}} [Scheme.Over A (Spec (.of k))]
      [Scheme.Over B (Spec (.of k))] [IsVarietyOver (X := A) k] [IsVarietyOver (X := B) k]
      [IsIntegral A] [IsIntegral B] [IsNormalScheme A] [IsNormalScheme B]
      (φ : A ⟶ B) [φ.IsOver (Spec (.of k))] [IsDominant φ]
      (hφ : φ.IsPurelyInseparableMorphism),
      (let _ : Algebra B.functionField A.functionField := φ.functionFieldAlgebra
       Module.finrank B.functionField A.functionField = n) → P φ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A B _ _ _ _ _ _ _ _ φ _ _ hφ hn
      have hA : (p : Γ(A, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom (A ↘ Spec (.of k))
        (IsPerfect.natCast_eq_zero (X := Spec (.of k)) (p := p))
      by_cases hsep : φ.IsSeparableMorphism
      · have _ := isIso_of_isPurelyInseparableMorphism_of_isSeparableMorphism φ hφ hsep
        exact h_heightOne hA φ (.of_isIso p hA φ)
      · obtain ⟨f₂, hf₂_over, hgf₂, hf₂_insep, _, hlt⟩ :=
          exists_heightOne_factorization (k := k) p hA φ hφ hsep
        let _ := hf₂_over
        have _ : IsDominant f₂ := hf₂_insep.isDominant
        have hPg := h_heightOne hA _
          (TangentSubsheaf.isHeightOnePurelyInseparable_quotientHom p hA
            (TangentSubsheaf.morphismFoliation (Spec (.of k)) φ))
        exact hgf₂ ▸ h_comp hPg (ih _ (hn ▸ hlt inferInstance) f₂ hf₂_insep rfl)
  have _ : IsDominant f := hf.isDominant
  exact hmain _ f hf rfl

end HeightOneFactorization

end Hom

/-! ### 2. Negative `[Nontrivial]` height-one witness on `𝔸¹` over `𝔽_p` -/

namespace Hom.TangentSubsheaf

section Witnesses

open scoped Polynomial

private lemma natCast_spec_top_eq_zero {R : Type u} [CommRing R] (p : ℕ) [CharP R p] :
    (p : Γ(Spec (.of R), ⊤)) = 0 := by
  simpa only [map_natCast, map_zero] using
    congrArg (Scheme.ΓSpecIso (.of R)).inv.hom (CharP.cast_eq_zero R p)

/-- Negative `[Nontrivial]` height-one witness on `𝔸¹_{𝔽_p}`: the square of the absolute
Frobenius `X.frobenius p hX ≫ X.frobenius p hX` is a purely inseparable `(ZMod p)`-morphism,
yet is not height-one purely inseparable. -/
theorem not_isHeightOne_frobenius_sq_affineLine (p : ℕ) [hp : Fact p.Prime] :
    let X : Scheme.{0} := Spec (.of (ZMod p)[X])
    ∃ (hX : (p : Γ(X, ⊤)) = 0),
      let g := X.frobenius p hX ≫ X.frobenius p hX
      g.IsPurelyInseparableMorphism ∧ ¬ g.IsHeightOnePurelyInseparable p hX := by
  let X : Scheme.{0} := Spec (.of (ZMod p)[X])
  have hX : (p : Γ(X, ⊤)) = 0 := natCast_spec_top_eq_zero p
  let π := Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))
  have _ : LocallyOfFiniteType π := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have _ : IsFrobCover (X.frobenius p hX) := X.isFrobCover_frobenius π hX
  refine ⟨hX, .comp (.of_isFrobCover _) (.of_isFrobCover _), fun ⟨_, h, hgh⟩ ↦ ?_⟩
  let e : Γ(X, ⊤) ≃+* (ZMod p)[X] :=
    (Scheme.ΓSpecIso (.of (ZMod p)[X])).commRingCatIsoToRingEquiv
  let q₀ : (ZMod p)[X] := e (h.appTop (e.symm Polynomial.X))
  have hpow : q₀ ^ (p ^ 2) = (Polynomial.X : (ZMod p)[X]) ^ p := by
    have happ := ConcreteCategory.congr_hom (congrArg (fun φ : X ⟶ X ↦ φ.appTop) hgh)
      (e.symm Polynomial.X)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, Scheme.frobenius_appTop_apply, Scheme.frobenius_appTop_apply,
      Scheme.frobenius_appTop_apply, ← pow_mul] at happ
    have he := congrArg e happ
    rw [map_pow, map_pow, RingEquiv.apply_symm_apply] at he; simpa [q₀, sq] using he
  have hdeg := congrArg Polynomial.natDegree hpow
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one,
    sq, mul_assoc] at hdeg
  exact Nat.Prime.not_dvd_one hp.out ⟨q₀.natDegree,
    (Nat.eq_of_mul_eq_mul_left hp.out.pos (hdeg.trans (mul_one p).symm)).symm⟩

end Witnesses

end Hom.TangentSubsheaf

end AlgebraicGeometry.Scheme
