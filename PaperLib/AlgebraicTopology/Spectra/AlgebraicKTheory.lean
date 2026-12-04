/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.KTheory.Determinant.Basic
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.NygaardWitt
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.PlusConstruction
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.WaldhausenCategory.Extension
public import PaperLib.AlgebraicTopology.Spectra.ChainSpectrum
public import PaperLib.RingTheory.CyclicCohomology.HochschildHomology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi

/-!
# Algebraic `K`-Theory: Waldhausen Additivity, Symplectic `KSp₁`, and Cyclotomic Trace `TC_*(𝔽_p)`

Under standard Lean axioms, this module develops structural theorems in algebraic, Hermitian, and
trace-method `K`-theory extending `CategoryTheory.WaldhausenCategory`, `TauCeti.AlgebraicK1`,
`TauCeti.GLSymplectic`, `PaperLib.AlgebraicTopology.Spectra.ChainSpectrum`, and
`PaperLib.AlgebraicTopology.HigherKTheoryChromatic.NygaardWitt`:

1. **Waldhausen Additivity on `K₀(E(C))`, Dévissage Surjectivity, and Localization Vanishing**:
   exact subobject and quotient embedding functors `ExtensionObj.inclSub` and
   `ExtensionObj.inclQuot`, the canonical extension cofiber sequence
   `inclSub(E.sub) ↣ E ↠ inclQuot(E.quot)`, the **Waldhausen Additivity Theorem**
   `waldhausenAdditivityEquiv : GrothendieckGroup (ExtensionObj C) ≃+ GrothendieckGroup C ×
   GrothendieckGroup C`, Quillen–Waldhausen dévissage surjectivity for finite cofibration
   filtrations, and localization composite vanishing on `GrothendieckGroup`.
2. **Low-Degree Algebraic `K`-Groups `K₀, K₁, K₂` and Determinant Direct-Sum Splitting**:
   unified low-degree family `AlgebraicKLowDegree`, the rank isomorphism on `ℤ`, the canonical
   split-exact decomposition `AlgebraicK1 C ≃* Cˣ × SpecialK1 C` over any commutative ring `C`, and
   the Steinberg central-extension kernel bridge to `AlgebraicK2 R`.
3. **Symplectic / Hermitian Algebraic `K`-Theory (`StableSymplecticGroup`, `SymplecticK1`)**:
   interleaved block stabilization `stabilizeSymplectic R (h : m ≤ n) : GLSymplectic (Fin m) R →*
   GLSymplectic (Fin n) R`, directed-limit group `StableSymplecticGroup R = Sp_∞(R)`, abelianized
   `SymplecticK1 R = KSp₁(R)`, forgetful stabilization into `StableGeneralLinearGroup R` and
   `AlgebraicK1 R` with trivial determinant, and the hyperbolic homomorphism
   `hyperbolicK1Hom R : AlgebraicK1 R →* SymplecticK1 R` induced by `TauCeti.GLSymplectic.leviHom`
   (`A ↦ diag(A, (A⁻¹)ᵀ)`).
4. **Hochschild `ChainSpectrum` and Hesselholt–Madsen / Nikolaus–Scholze `TC_*(𝔽_p)`**:
   the `Ω`-fibrant Eilenberg–MacLane chain spectrum `hochschildHomologyChainSpectrum k A` realizing
   `HH_*(A/k)`, the Nikolaus–Scholze even-concentrated equalizer fiber homology
   `evenCyclotomicFiberHomology`, and the complete `ℤ`-graded calculation of `tcHomologyZMod p`:
   `TC₀(𝔽_p) ≃ₗ[𝕎(𝔽_p)] 𝕎(𝔽_p)`, `TC₋₁(𝔽_p) ≃ₗ[𝕎(𝔽_p)] 𝕎(𝔽_p)`, nontriviality in degrees `0` and
   `-1`, and vanishing (`Subsingleton`) in all degrees `n ∉ {0, -1}`.

## Main declarations

* `PaperLib.CategoryTheory.WaldhausenCategory.ExtensionObj.inclSub`,
  `PaperLib.CategoryTheory.WaldhausenCategory.ExtensionObj.inclQuot`,
  `PaperLib.CategoryTheory.WaldhausenCategory.ExtensionObj.instIsExactFunctorInclSub`,
  `PaperLib.CategoryTheory.WaldhausenCategory.ExtensionObj.instIsExactFunctorInclQuot`,
  `PaperLib.CategoryTheory.WaldhausenCategory.ExtensionObj.inclSubInl`,
  `PaperLib.CategoryTheory.WaldhausenCategory.ExtensionObj.inclQuotInr`,
  `PaperLib.CategoryTheory.WaldhausenCategory.waldhausenAdditivityEquiv`,
  `PaperLib.CategoryTheory.WaldhausenCategory.waldhausenAdditivityEquiv_classOf`,
  `PaperLib.CategoryTheory.WaldhausenCategory.grothendieckGroup_map_surjective_of_devissage`,
  `PaperLib.CategoryTheory.WaldhausenCategory.grothendieckGroup_localization_comp_zero`, and
  `PaperLib.CategoryTheory.WaldhausenCategory.ExtensionObj.isCofiberSequence_inclSubInl_inclQuotInr`
  (extension additivity, dévissage, and localization vanishing).
* `PaperLib.AlgebraicTopology.AlgebraicKLowDegree`,
  `PaperLib.AlgebraicTopology.instAddCommGroupAlgebraicKLowDegree`,
  `PaperLib.AlgebraicTopology.algebraicKLowDegreeZeroIntEquiv`,
  `PaperLib.AlgebraicTopology.algebraicK1DetMulEquiv`,
  `PaperLib.AlgebraicTopology.algebraicK1DetAddEquiv`,
  `PaperLib.AlgebraicTopology.algebraicK2CenterEquiv`.
* `PaperLib.AlgebraicTopology.interleaveFin`,
  `PaperLib.AlgebraicTopology.stabilizeSymplectic`,
  `PaperLib.AlgebraicTopology.coe_stabilizeSymplectic`,
  `PaperLib.AlgebraicTopology.stabilizeSymplectic_refl`,
  `PaperLib.AlgebraicTopology.stabilizeSymplectic_comp`,
  `PaperLib.AlgebraicTopology.instDirectedSystemStabilizeSymplectic`,
  `PaperLib.AlgebraicTopology.StableSymplecticGroup`,
  `PaperLib.AlgebraicTopology.StableSymplecticGroup.of`,
  `PaperLib.AlgebraicTopology.SymplecticK1`,
  `PaperLib.AlgebraicTopology.SymplecticK1.mk`,
  `PaperLib.AlgebraicTopology.forgetSymplecticToStableGL`,
  `PaperLib.AlgebraicTopology.forgetSymplecticK1Hom`,
  `PaperLib.AlgebraicTopology.det_forgetSymplecticK1Hom`,
  `PaperLib.AlgebraicTopology.hyperbolicStableHom`,
  `PaperLib.AlgebraicTopology.hyperbolicK1Hom`.
* `PaperLib.AlgebraicTopology.hochschildHomologyChainSpectrum`,
  `PaperLib.AlgebraicTopology.instIsOmegaFibrantHochschildChainSpectrum`,
  `PaperLib.AlgebraicTopology.hochschildHomologyChainSpectrumEquiv`,
  `PaperLib.AlgebraicTopology.subsingleton_hochschildChainSpectrum_neg`,
  `PaperLib.AlgebraicTopology.evenCyclotomicFiberModule`,
  `PaperLib.AlgebraicTopology.evenCyclotomicFiberHomology`,
  `PaperLib.AlgebraicTopology.tcHomologyZMod`,
  `PaperLib.AlgebraicTopology.tcHomologyZModZeroEquiv`,
  `PaperLib.AlgebraicTopology.tcHomologyZModNegOneEquiv`,
  `PaperLib.AlgebraicTopology.instNontrivialTcHomologyZModZero`,
  `PaperLib.AlgebraicTopology.instNontrivialTcHomologyZModNegOne`,
  `PaperLib.AlgebraicTopology.subsingleton_tcHomologyZMod_of_ne`.

## References

* F. Waldhausen, *Algebraic K-theory of spaces*, Lecture Notes in Mathematics **1126**,
  Springer, 1985, pp. 318–419, `doi:10.1007/bfb0074449`.
* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics **341**, Springer,
  1973, pp. 85–147, `doi:10.1007/bfb0067053`.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-theory*, American Mathematical
  Society, 2013.
* M. Bökstedt, W. C. Hsiang, and I. Madsen, *The cyclotomic trace and algebraic K-theory of
  spaces*, *Inventiones Mathematicae* **111** (1993), 465–539, `doi:10.1007/bf01231296`.
* L. Hesselholt and I. Madsen, *On the K-theory of finite algebras over Witt vectors of perfect
  fields*, *Topology* **36** (1997), 29–101, `doi:10.1016/0040-9383(96)00003-1`.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, *Acta Mathematica* **221** (2018),
  no. 2, 203–409, `doi:10.4310/acta.2018.v221.n2.a1`.
-/

public section

open PaperLib.Algebra.KTheory

noncomputable section

open CategoryTheory Category Limits ZeroObject Matrix TauCeti
open PaperLib.Algebra.KTheory (SpecialK1 mem_specialK1_iff)

universe u v u' v' u'' v''

/-! ### 1. Waldhausen Additivity on `K₀(E(C))`, Dévissage, and Localization -/

section WaldhausenAdditivityScope

open CategoryTheory.WaldhausenCategory CategoryTheory.CategoryWithCofibrations
  CategoryTheory.WaldhausenCategory.ExtensionObj

namespace PaperLib.CategoryTheory.WaldhausenCategory

section WaldhausenAdditivity

variable {C : Type u} [Category.{v} C]

namespace ExtensionObj

variable (C) in
/-- Subobject section functor `A ↦ (A = A ↠ 0)` into Waldhausen's exact-sequence category
`ExtensionObj C`. -/
abbrev inclSub [CategoryWithCofibrations C] : C ⥤ ExtensionObj C where
  obj A :=
    { sub := A
      total := A
      quot := 0
      inl := 𝟙 A
      inr := (isZero_zero C).from_ A
      isCofiberSequence := by
        let h0 := isZero_zero C
        have : IsIso (h0.to_ (0 : C)) := h0.isIso h0 _
        exact ⟨cofibration_id A, IsPushout.of_horiz_isIso ⟨h0.eq_of_tgt _ _⟩⟩ }
  map f :=
    { subHom := f
      totalHom := f
      quotHom := 𝟙 (0 : C)
      comm_inl := by simp
      comm_inr := (isZero_zero C).eq_of_tgt _ _ }
  map_id _ := ExtensionHom.ext rfl rfl ((isZero_zero C).eq_of_src _ _)
  map_comp _ _ := ExtensionHom.ext rfl rfl ((isZero_zero C).eq_of_src _ _)

variable (C) in
/-- Quotient section functor `Q ↦ (0 ↣ Q = Q)` into Waldhausen's exact-sequence category
`ExtensionObj C`. -/
abbrev inclQuot [CategoryWithCofibrations C] : C ⥤ ExtensionObj C where
  obj Q :=
    { sub := 0
      total := Q
      quot := Q
      inl := (isZero_zero C).to_ Q
      inr := 𝟙 Q
      isCofiberSequence := by
        let h0 := isZero_zero C
        have : IsIso (h0.from_ (0 : C)) := h0.isIso h0 _
        exact ⟨cofibration_of_isZero h0 (h0.to_ Q),
          IsPushout.of_vert_isIso ⟨h0.eq_of_src _ _⟩⟩ }
  map f :=
    { subHom := 𝟙 (0 : C)
      totalHom := f
      quotHom := f
      comm_inl := (isZero_zero C).eq_of_src _ _
      comm_inr := by simp }
  map_id _ := ExtensionHom.ext ((isZero_zero C).eq_of_src _ _) rfl rfl
  map_comp _ _ := ExtensionHom.ext ((isZero_zero C).eq_of_src _ _) rfl rfl

/-- `ExtensionObj.inclSub C` is an exact functor of Waldhausen categories. -/
instance instIsExactFunctorInclSub [WaldhausenCategory C] :
    IsExactFunctor (inclSub C) where
  map_isZero {Z} hZ :=
    let h0 := isZero_zero C
    ⟨fun Y ↦ ⟨⟨⟨⟨hZ.to_ Y.sub, hZ.to_ Y.total, h0.to_ Y.quot,
        hZ.eq_of_src _ _, hZ.eq_of_src _ _⟩⟩,
      fun _ ↦ ExtensionHom.ext (hZ.eq_of_src _ _) (hZ.eq_of_src _ _) (h0.eq_of_src _ _)⟩⟩,
     fun Y ↦ ⟨⟨⟨⟨hZ.from_ Y.sub, hZ.from_ Y.total, h0.from_ Y.quot,
        hZ.eq_of_tgt _ _, h0.eq_of_tgt _ _⟩⟩,
      fun _ ↦ ExtensionHom.ext (hZ.eq_of_tgt _ _) (hZ.eq_of_tgt _ _) (h0.eq_of_tgt _ _)⟩⟩⟩
  map_cofibration {A B} f hf :=
    ⟨hf, (IsPushoutCornerCofibration.of_isIso (a := 𝟙 A) (b := 𝟙 B)
      (by change f ≫ 𝟙 B = 𝟙 A ≫ f; simp)).symm⟩
  map_weakEquivalence _ hf := ⟨hf, hf, weakEquivalence_of_isIso (𝟙 (0 : C))⟩
  map_isPushout {A B X P i g inl inr} _ sq :=
    let h0 := isZero_zero C
    { w := ExtensionHom.ext sq.w sq.w (h0.eq_of_src _ _)
      isColimit' := ⟨PushoutCocone.IsColimit.mk _
        (fun s ↦
          let dS := sq.desc s.inl.subHom s.inr.subHom (congrArg ExtensionHom.subHom s.condition)
          let dT := sq.desc s.inl.totalHom s.inr.totalHom
            (congrArg ExtensionHom.totalHom s.condition)
          { subHom := dS
            totalHom := dT
            quotHom := h0.to_ s.pt.quot
            comm_inl := sq.hom_ext
              (by
                have hc := s.inl.comm_inl
                rw [id_comp] at hc
                rw [id_comp, sq.inl_desc, ← assoc, sq.inl_desc, hc])
              (by
                have hc := s.inr.comm_inl
                rw [id_comp] at hc
                rw [id_comp, sq.inr_desc, ← assoc, sq.inr_desc, hc])
            comm_inr := sq.hom_ext
              (by
                have hc := s.inl.comm_inr
                rw [sq.inl_desc_assoc, ← hc]
                have h1 : inl ≫ h0.from_ P = h0.from_ B := h0.eq_of_tgt _ _
                have h2 : h0.to_ s.pt.quot = s.inl.quotHom := h0.eq_of_src _ _
                rw [← assoc, h1, h2])
              (by
                have hc := s.inr.comm_inr
                rw [sq.inr_desc_assoc, ← hc]
                have h1 : inr ≫ h0.from_ P = h0.from_ X := h0.eq_of_tgt _ _
                have h2 : h0.to_ s.pt.quot = s.inr.quotHom := h0.eq_of_src _ _
                rw [← assoc, h1, h2]) })
        (fun _ ↦ ExtensionHom.ext (sq.inl_desc _ _ _) (sq.inl_desc _ _ _) (h0.eq_of_src _ _))
        (fun _ ↦ ExtensionHom.ext (sq.inr_desc _ _ _) (sq.inr_desc _ _ _) (h0.eq_of_src _ _))
        (fun _ _ h₁ h₂ ↦ ExtensionHom.ext
          (sq.hom_ext ((congrArg ExtensionHom.subHom h₁).trans (sq.inl_desc _ _ _).symm)
            ((congrArg ExtensionHom.subHom h₂).trans (sq.inr_desc _ _ _).symm))
          (sq.hom_ext ((congrArg ExtensionHom.totalHom h₁).trans (sq.inl_desc _ _ _).symm)
            ((congrArg ExtensionHom.totalHom h₂).trans (sq.inr_desc _ _ _).symm))
          (h0.eq_of_src _ _))⟩ }

/-- `ExtensionObj.inclQuot C` is an exact functor of Waldhausen categories. -/
instance instIsExactFunctorInclQuot [WaldhausenCategory C] :
    IsExactFunctor (inclQuot C) where
  map_isZero {Z} hZ :=
    let h0 := isZero_zero C
    ⟨fun Y ↦ ⟨⟨⟨⟨h0.to_ Y.sub, hZ.to_ Y.total, hZ.to_ Y.quot,
        h0.eq_of_src _ _, hZ.eq_of_src _ _⟩⟩,
      fun _ ↦ ExtensionHom.ext (h0.eq_of_src _ _) (hZ.eq_of_src _ _) (hZ.eq_of_src _ _)⟩⟩,
     fun Y ↦ ⟨⟨⟨⟨h0.from_ Y.sub, hZ.from_ Y.total, hZ.from_ Y.quot,
        hZ.eq_of_tgt _ _, hZ.eq_of_tgt _ _⟩⟩,
      fun _ ↦ ExtensionHom.ext (h0.eq_of_tgt _ _) (hZ.eq_of_tgt _ _) (hZ.eq_of_tgt _ _)⟩⟩⟩
  map_cofibration {A B} f hf :=
    ⟨cofibration_id (0 : C),
      (IsPushoutCornerCofibration.of_isZero_top (a := ((inclQuot C).obj A).inl)
        (b := ((inclQuot C).obj B).inl) (isZero_zero C) (isZero_zero C) hf).symm⟩
  map_weakEquivalence _ hf := ⟨weakEquivalence_of_isIso (𝟙 (0 : C)), hf, hf⟩
  map_isPushout {A B X P i g inl inr} _ sq :=
    let h0 := isZero_zero C
    { w := ExtensionHom.ext (h0.eq_of_src _ _) sq.w sq.w
      isColimit' := ⟨PushoutCocone.IsColimit.mk _
        (fun s ↦
          let dT := sq.desc s.inl.totalHom s.inr.totalHom
            (congrArg ExtensionHom.totalHom s.condition)
          let dQ := sq.desc s.inl.quotHom s.inr.quotHom
            (congrArg ExtensionHom.quotHom s.condition)
          { subHom := h0.to_ s.pt.sub
            totalHom := dT
            quotHom := dQ
            comm_inl := h0.eq_of_src _ _
            comm_inr := sq.hom_ext
              (by
                have hc := s.inl.comm_inr
                rw [id_comp] at hc
                rw [id_comp, sq.inl_desc, ← assoc, sq.inl_desc, hc])
              (by
                have hc := s.inr.comm_inr
                rw [id_comp] at hc
                rw [id_comp, sq.inr_desc, ← assoc, sq.inr_desc, hc]) })
        (fun _ ↦ ExtensionHom.ext (h0.eq_of_src _ _) (sq.inl_desc _ _ _) (sq.inl_desc _ _ _))
        (fun _ ↦ ExtensionHom.ext (h0.eq_of_src _ _) (sq.inr_desc _ _ _) (sq.inr_desc _ _ _))
        (fun _ _ h₁ h₂ ↦ ExtensionHom.ext
          (h0.eq_of_src _ _)
          (sq.hom_ext ((congrArg ExtensionHom.totalHom h₁).trans (sq.inl_desc _ _ _).symm)
            ((congrArg ExtensionHom.totalHom h₂).trans (sq.inr_desc _ _ _).symm))
          (sq.hom_ext ((congrArg ExtensionHom.quotHom h₁).trans (sq.inl_desc _ _ _).symm)
            ((congrArg ExtensionHom.quotHom h₂).trans (sq.inr_desc _ _ _).symm)))⟩ }

/-- Canonical cofibration `(E.sub = E.sub ↠ 0) ↣ E` in `ExtensionObj C`. -/
abbrev inclSubInl [CategoryWithCofibrations C] (E : ExtensionObj C) :
    (inclSub C).obj E.sub ⟶ E where
  subHom := 𝟙 E.sub
  totalHom := E.inl
  quotHom := (isZero_zero C).to_ E.quot
  comm_inl := rfl
  comm_inr := E.isCofiberSequence.2.w.symm

/-- Canonical quotient morphism `E ↠ (0 ↣ E.quot = E.quot)` in `ExtensionObj C`. -/
abbrev inclQuotInr [CategoryWithCofibrations C] (E : ExtensionObj C) :
    E ⟶ (inclQuot C).obj E.quot where
  subHom := (isZero_zero C).from_ E.sub
  totalHom := E.inr
  quotHom := 𝟙 E.quot
  comm_inl := E.isCofiberSequence.2.w
  comm_inr := rfl

/-- Fundamental extension decomposition: every object `E` in `ExtensionObj C` sits in a canonical
cofiber sequence `(inclSub C).obj E.sub ↣ E ↠ (inclQuot C).obj E.quot`. -/
theorem isCofiberSequence_inclSubInl_inclQuotInr [CategoryWithCofibrations C]
    (E : ExtensionObj C) :
    IsCofiberSequence (inclSubInl E) (inclQuotInr E) := by
  let h0 := isZero_zero C
  let h0E := isZero_zero (ExtensionObj C)
  have hcof : cofibrations (inclSubInl E) := by
    let sq0 : IsPushout (𝟙 E.sub) (𝟙 E.sub) (𝟙 E.sub) (𝟙 E.sub) := IsPushout.of_horiz_isIso ⟨rfl⟩
    have hd : sq0.desc E.inl E.inl rfl = E.inl := by
      have h := sq0.inl_desc E.inl E.inl rfl
      rwa [id_comp] at h
    exact ⟨cofibration_id E.sub,
      isPushoutCornerCofibration_of_desc rfl sq0 (hd.symm ▸ E.isCofiberSequence.1)⟩
  refine ⟨hcof, ?_⟩
  have hZsub : IsZero (0 : ExtensionObj C).sub :=
    h0.of_iso ((subFunctor C).mapIso (h0E.iso (isZero_zeroObj C)))
  have hZtot : IsZero (0 : ExtensionObj C).total :=
    h0.of_iso ((totalFunctor C).mapIso (h0E.iso (isZero_zeroObj C)))
  have hfacSub : ∀ {X Y : C} (u : X ⟶ (0 : ExtensionObj C).sub)
      (v : (0 : ExtensionObj C).sub ⟶ Y), u ≫ v = h0.from_ X ≫ h0.to_ Y := fun u v ↦ by
    rw [hZsub.eq_of_tgt u (h0.from_ _ ≫ h0.to_ _), assoc, h0.eq_of_src (h0.to_ _ ≫ v) (h0.to_ _)]
  have hfacTot : ∀ {X Y : C} (u : X ⟶ (0 : ExtensionObj C).total)
      (v : (0 : ExtensionObj C).total ⟶ Y), u ≫ v = h0.from_ X ≫ h0.to_ Y := fun u v ↦ by
    rw [hZtot.eq_of_tgt u (h0.from_ _ ≫ h0.to_ _), assoc, h0.eq_of_src (h0.to_ _ ≫ v) (h0.to_ _)]
  refine
    { w := ExtensionHom.ext
        (h0.eq_of_tgt _ _)
        (E.isCofiberSequence.2.w.trans
          (hfacTot (h0E.from_ ((inclSub C).obj E.sub)).totalHom
            (h0E.to_ ((inclQuot C).obj E.quot)).totalHom).symm)
        (h0.eq_of_src _ _)
      isColimit' := ⟨PushoutCocone.IsColimit.mk _
        (fun s ↦
          have hcondT : E.inl ≫ s.inl.totalHom = h0.from_ E.sub ≫ h0.to_ s.pt.total :=
            (congrArg ExtensionHom.totalHom s.condition).trans
              (hfacTot (h0E.from_ ((inclSub C).obj E.sub)).totalHom s.inr.totalHom)
          let dT : E.quot ⟶ s.pt.total :=
            E.isCofiberSequence.2.desc s.inl.totalHom (h0.to_ s.pt.total) hcondT
          { subHom := h0.to_ s.pt.sub
            totalHom := dT
            quotHom := s.inl.quotHom
            comm_inl := h0.eq_of_src _ _
            comm_inr := E.isCofiberSequence.2.hom_ext
              (by
                have hc := s.inl.comm_inr
                rw [id_comp, ← assoc, E.isCofiberSequence.2.inl_desc, hc])
              (h0.eq_of_src _ _) })
        (fun s ↦ ExtensionHom.ext
          (by
            have hcs := congrArg ExtensionHom.subHom s.condition
            change 𝟙 E.sub ≫ s.inl.subHom =
              (h0E.from_ ((inclSub C).obj E.sub)).subHom ≫ s.inr.subHom at hcs
            rw [id_comp] at hcs
            exact (hfacSub _ _).symm.trans hcs.symm)
          (E.isCofiberSequence.2.inl_desc _ _ _) (id_comp _))
        (fun s ↦ h0E.eq_of_src _ _)
        (fun s m h₁ _ ↦ ExtensionHom.ext
          (h0.eq_of_src _ _)
          (E.isCofiberSequence.2.hom_ext
            ((congrArg ExtensionHom.totalHom h₁).trans
              (E.isCofiberSequence.2.inl_desc _ _ _).symm)
            (h0.eq_of_src _ _))
          (by
            have hq := congrArg ExtensionHom.quotHom h₁
            change 𝟙 E.quot ≫ m.quotHom = s.inl.quotHom at hq
            rwa [id_comp] at hq))⟩ }

end ExtensionObj

variable (C) in
/-- **Waldhausen Additivity on `K₀`**: for every Waldhausen category `C`, the exact subobject and
quotient functors induce a canonical isomorphism
`K₀(E(C)) ≃+ K₀(C) × K₀(C)` with inverse `([A], [Q]) ↦ [inclSub A] + [inclQuot Q]`. -/
def waldhausenAdditivityEquiv [WaldhausenCategory C] :
    GrothendieckGroup (ExtensionObj C) ≃+ GrothendieckGroup C × GrothendieckGroup C :=
  AddMonoidHom.toAddEquiv
    ((GrothendieckGroup.map (ExtensionObj.subFunctor C)).prod
      (GrothendieckGroup.map (ExtensionObj.quotFunctor C)))
    ((GrothendieckGroup.map (ExtensionObj.inclSub C)).coprod
      (GrothendieckGroup.map (ExtensionObj.inclQuot C)))
    (GrothendieckGroup.hom_ext fun E ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, AddMonoidHom.coprod_apply,
        GrothendieckGroup.map_classOf, ExtensionObj.subFunctor_obj, ExtensionObj.quotFunctor_obj,
        AddMonoidHom.id_apply]
      exact (GrothendieckGroup.classOf_eq_of_isCofiberSequence
        (ExtensionObj.isCofiberSequence_inclSubInl_inclQuotInr E)).symm)
    (AddMonoidHom.ext fun ⟨x, y⟩ ↦ by
      have hx : ∀ z : GrothendieckGroup C,
          ((GrothendieckGroup.map (ExtensionObj.subFunctor C)).prod
            (GrothendieckGroup.map (ExtensionObj.quotFunctor C)))
            (GrothendieckGroup.map (ExtensionObj.inclSub C) z) = (z, 0) :=
        fun z ↦ DFunLike.congr_fun (GrothendieckGroup.hom_ext (G := GrothendieckGroup C ×
          GrothendieckGroup C) (φ := ((GrothendieckGroup.map (ExtensionObj.subFunctor C)).prod
            (GrothendieckGroup.map (ExtensionObj.quotFunctor C))).comp
              (GrothendieckGroup.map (ExtensionObj.inclSub C)))
          (ψ := AddMonoidHom.inl (GrothendieckGroup C) (GrothendieckGroup C)) fun A ↦ by
            simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply,
              GrothendieckGroup.map_classOf, ExtensionObj.subFunctor_obj,
              ExtensionObj.quotFunctor_obj, AddMonoidHom.inl_apply, Prod.mk.injEq]
            exact ⟨trivial, GrothendieckGroup.classOf_zero⟩) z
      have hy : ∀ z : GrothendieckGroup C,
          ((GrothendieckGroup.map (ExtensionObj.subFunctor C)).prod
            (GrothendieckGroup.map (ExtensionObj.quotFunctor C)))
            (GrothendieckGroup.map (ExtensionObj.inclQuot C) z) = (0, z) :=
        fun z ↦ DFunLike.congr_fun (GrothendieckGroup.hom_ext (G := GrothendieckGroup C ×
          GrothendieckGroup C) (φ := ((GrothendieckGroup.map (ExtensionObj.subFunctor C)).prod
            (GrothendieckGroup.map (ExtensionObj.quotFunctor C))).comp
              (GrothendieckGroup.map (ExtensionObj.inclQuot C)))
          (ψ := AddMonoidHom.inr (GrothendieckGroup C) (GrothendieckGroup C)) fun Q ↦ by
            simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply,
              GrothendieckGroup.map_classOf, ExtensionObj.subFunctor_obj,
              ExtensionObj.quotFunctor_obj, AddMonoidHom.inr_apply, Prod.mk.injEq]
            exact ⟨GrothendieckGroup.classOf_zero, trivial⟩) z
      simp [AddMonoidHom.coprod_apply, map_add, hx x, hy y])

/-- Evaluation of `waldhausenAdditivityEquiv C` on `[E]` returns `([E.sub], [E.quot])`. -/
@[simp]
theorem waldhausenAdditivityEquiv_classOf [WaldhausenCategory C] (E : ExtensionObj C) :
    waldhausenAdditivityEquiv C (GrothendieckGroup.classOf E) =
      (GrothendieckGroup.classOf E.sub, GrothendieckGroup.classOf E.quot) := by
  simp [waldhausenAdditivityEquiv]

/-- **Quillen–Waldhausen Dévissage Surjectivity on `K₀`**: if `F : D ⥤ C` is an exact functor such
that every object `X : C` admits a finite cofibration filtration starting at a zero object whose
top stage is weakly equivalent to `X` and whose successive cofibers receive weak equivalences from
objects in the image of `F`, then `GrothendieckGroup.map F` is surjective. -/
theorem grothendieckGroup_map_surjective_of_devissage
    {D : Type u'} [Category.{v'} D] [WaldhausenCategory D] [WaldhausenCategory C]
    (F : D ⥤ C) [IsExactFunctor F]
    (hdev : ∀ X : C, ∃ (r : ℕ) (B : Fin (r + 1) → C) (i : ∀ j : Fin r, B j.castSucc ⟶ B j.succ)
      (hi : ∀ j : Fin r, cofibrations (i j)), IsZero (B 0) ∧
        (∃ w : B (Fin.last r) ⟶ X, weakEquivalences w) ∧
        ∀ j : Fin r, ∃ (Y : D) (v : F.obj Y ⟶ cofiberObj (i j) (hi j)), weakEquivalences v) :
    Function.Surjective (GrothendieckGroup.map F) := by
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  have hq : QuotientAddGroup.mk' (GrothendieckGroup.map F).range = 0 :=
    GrothendieckGroup.hom_ext fun X ↦ by
      simp only [AddMonoidHom.zero_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      obtain ⟨r, B, i, hi, hB0, ⟨w, hw⟩, hY⟩ := hdev X
      choose Y v hv using hY
      refine ⟨∑ j : Fin r, GrothendieckGroup.classOf (Y j), ?_⟩
      rw [map_sum, ← GrothendieckGroup.classOf_eq_of_weakEquivalence hw,
        grothendieckGroup_classOf_last_eq_sum_cofiberObj B i hi hB0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [GrothendieckGroup.map_classOf]
      exact GrothendieckGroup.classOf_eq_of_weakEquivalence (hv j)
  intro z _
  exact (QuotientAddGroup.eq_zero_iff z).mp (DFunLike.congr_fun hq z)

/-- **Waldhausen Localization Vanishing on `K₀`**: for exact functors `I : A ⥤ B` and `P : B ⥤ C`,
if every object `X : A` maps to a zero object in `C`, then `K₀(P) ∘ K₀(I) = 0`. -/
theorem grothendieckGroup_localization_comp_zero
    {A : Type u'} [Category.{v'} A] [WaldhausenCategory A]
    {B : Type u''} [Category.{v''} B] [WaldhausenCategory B]
    [WaldhausenCategory C] (I : A ⥤ B) (P : B ⥤ C) [IsExactFunctor I] [IsExactFunctor P]
    (hzero : ∀ X : A, IsZero (P.obj (I.obj X))) :
    (GrothendieckGroup.map P).comp (GrothendieckGroup.map I) = 0 :=
  GrothendieckGroup.hom_ext fun X ↦ by
    simp only [AddMonoidHom.comp_apply, GrothendieckGroup.map_classOf, AddMonoidHom.zero_apply]
    exact GrothendieckGroup.classOf_of_isZero (hzero X)

end WaldhausenAdditivity

end PaperLib.CategoryTheory.WaldhausenCategory

end WaldhausenAdditivityScope

/-! ### 2. Low-Degree Algebraic `K`-Groups `K₀, K₁, K₂` and Determinant Splitting -/

namespace PaperLib.AlgebraicTopology

/-- Unified low-degree algebraic `K`-group family `n ↦ K_n(R)` (`n ∈ {0, 1, 2}`) of an associative
unital ring `R`, packaging projective `ExactK0`, `Additive (AlgebraicK1 R)`, and
`Additive (AlgebraicK2 R)`. -/
@[expose] def AlgebraicKLowDegree (R : Type u) [Ring R] : Fin 3 → Type u
  | ⟨0, _⟩ => ExactK0.{u} (finiteProjectiveModulesExactStructure R)
  | ⟨1, _⟩ => Additive (AlgebraicK1 R)
  | ⟨2, _⟩ => Additive (AlgebraicK2 R)
  | ⟨k + 3, hk⟩ => absurd hk (by omega)

/-- Canonical abelian group structure on `AlgebraicKLowDegree R n` for each `n : Fin 3`. -/
instance instAddCommGroupAlgebraicKLowDegree (R : Type u) [Ring R] :
    ∀ n : Fin 3, AddCommGroup (AlgebraicKLowDegree R n)
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (ExactK0.{u} (finiteProjectiveModulesExactStructure R)))
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup (Additive (AlgebraicK1 R)))
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup (Additive (AlgebraicK2 R)))
  | ⟨k + 3, hk⟩ => absurd hk (by omega)

/-- Canonical rank isomorphism `K₀(ℤ) ≃+ ℤ` on `AlgebraicKLowDegree ℤ 0`. -/
def algebraicKLowDegreeZeroIntEquiv : AlgebraicKLowDegree ℤ 0 ≃+ ℤ :=
  intProjectiveK0Equiv

/-- **Determinant Direct-Sum Decomposition of `K₁`**: for every commutative ring `C`, the
stabilized determinant `det : K₁(C) →* Cˣ` and `1 × 1` unit inclusion `ofUnits : Cˣ →* K₁(C)`
induce a canonical isomorphism `K₁(C) ≃* Cˣ × SK₁(C)`. -/
def algebraicK1DetMulEquiv (C : Type u) [CommRing C] :
    AlgebraicK1 C ≃* Cˣ × SpecialK1 C where
  toFun x :=
    (PaperLib.Algebra.KTheory.AlgebraicK1.det C x,
      ⟨x * (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C x))⁻¹, by
        rw [mem_specialK1_iff, map_mul, map_inv,
          PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits, mul_inv_cancel]⟩)
  invFun p := AlgebraicK1.ofUnits C p.1 * p.2.1
  left_inv x := by
    dsimp
    rw [mul_comm (AlgebraicK1.ofUnits C (PaperLib.Algebra.KTheory.AlgebraicK1.det C x)),
      mul_assoc, inv_mul_cancel, mul_one]
  right_inv := fun ⟨u, ⟨s, hs⟩⟩ ↦ by
    have hdet : PaperLib.Algebra.KTheory.AlgebraicK1.det C s = 1 := mem_specialK1_iff.mp hs
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp
      rw [map_mul, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits, hdet, mul_one]
    · dsimp
      rw [map_mul, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits, hdet, mul_one,
        mul_comm (AlgebraicK1.ofUnits C u), mul_assoc, mul_inv_cancel, mul_one]
  map_mul' x y := by
    refine Prod.ext (map_mul (PaperLib.Algebra.KTheory.AlgebraicK1.det C) x y) (Subtype.ext ?_)
    dsimp
    rw [map_mul, map_mul, _root_.mul_inv_rev]
    ac_rfl

/-- Additive formulation `Additive (K₁(C)) ≃+ Additive Cˣ × Additive (SK₁(C))` of the determinant
splitting over a commutative ring `C`. -/
def algebraicK1DetAddEquiv (C : Type u) [CommRing C] :
    AlgebraicKLowDegree C 1 ≃+ Additive Cˣ × Additive (SpecialK1 C) :=
  (MulEquiv.toAdditive (algebraicK1DetMulEquiv C)).trans
    { toFun := fun x ↦ (Additive.ofMul (Additive.toMul x).1, Additive.ofMul (Additive.toMul x).2)
      invFun := fun p ↦ Additive.ofMul (Additive.toMul p.1, Additive.toMul p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Central-extension kernel identification `ker(St(R) →* E_∞(R)) ≃* K₂(R)` for any associative
unital ring `R`. -/
def algebraicK2CenterEquiv (R : Type u) [Ring R] :
    (SteinbergGroup.toElementarySubgroup R).ker ≃* AlgebraicK2 R :=
  SteinbergGroup.kerToElementarySubgroupMulEquivK2 R

/-! ### 3. Symplectic / Hermitian Algebraic `K`-Theory (`StableSymplecticGroup`, `KSp₁`) -/

section SymplecticKTheory

/-- Interleaving bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` sending `inl i ↦ 2i` and `inr i ↦ 2i + 1`
so block stabilization aligns strictly with `TauCeti.stabilizeGL`. -/
@[expose] def interleaveFin (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩
  invFun k :=
    if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp
    · simp [Fin.ext_iff]
      omega
  right_inv k := by
    dsimp
    split_ifs <;> simp [Fin.ext_iff] <;> omega

private lemma interleaveFin_inl_val {m : ℕ} (i : Fin m) :
    (interleaveFin m (Sum.inl i)).1 = 2 * i.1 := by
  unfold interleaveFin; rfl

private lemma interleaveFin_inr_val {m : ℕ} (i : Fin m) :
    (interleaveFin m (Sum.inr i)).1 = 2 * i.1 + 1 := by
  unfold interleaveFin; rfl

private def blockSymplecticPerm {m n : ℕ} (h : m ≤ n) :
    (Fin m ⊕ Fin m) ⊕ (Fin (n - m) ⊕ Fin (n - m)) ≃ Fin n ⊕ Fin n :=
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))
  (Equiv.sumSumSumComm (Fin m) (Fin m) (Fin (n - m)) (Fin (n - m))).trans (Equiv.sumCongr e e)

private lemma interleave_blockSymplecticPerm_inl {m n : ℕ} (h : m ≤ n) (u : Fin m ⊕ Fin m) :
    (interleaveFin n (blockSymplecticPerm h (Sum.inl u))).1 = (interleaveFin m u).1 := by
  rcases u with i | i <;> simp [blockSymplecticPerm, interleaveFin]

private lemma two_mul_le_interleave_blockSymplecticPerm_inr {m n : ℕ} (h : m ≤ n)
    (v : Fin (n - m) ⊕ Fin (n - m)) :
    2 * m ≤ (interleaveFin n (blockSymplecticPerm h (Sum.inr v))).1 := by
  rcases v with i | i
  · simp [blockSymplecticPerm, interleaveFin]
  · simp [blockSymplecticPerm, interleaveFin]
    omega

private lemma j_submatrix_blockSymplecticPerm {m n : ℕ} (h : m ≤ n) (R : Type u) [CommRing R] :
    (Matrix.J (Fin n) R).submatrix (blockSymplecticPerm h) (blockSymplecticPerm h) =
      Matrix.fromBlocks (Matrix.J (Fin m) R) 0 0 (Matrix.J (Fin (n - m)) R) := by
  ext x y
  rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp [blockSymplecticPerm, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Fin.ext_iff] <;>
    omega

private lemma blockStabilize_eq_interleave {R : Type u} [CommRing R] {m n : ℕ} (h : m ≤ n)
    (M : GL (Fin m ⊕ Fin m) R) :
    (blockSymplecticPerm h).reindexGL R (fromBlocksGL (M, 1)) =
      ((interleaveFin n).reindexGL R).symm
        (stabilizeGL R (Nat.mul_le_mul_left 2 h) ((interleaveFin m).reindexGL R M)) := by
  apply ((interleaveFin n).reindexGL R).injective
  rw [MulEquiv.apply_symm_apply]
  refine Units.ext (Matrix.ext fun p q ↦ ?_)
  obtain ⟨x, rfl⟩ := (interleaveFin n).surjective p
  obtain ⟨y, rfl⟩ := (interleaveFin n).surjective q
  obtain ⟨x', rfl⟩ := (blockSymplecticPerm h).surjective x
  obtain ⟨y', rfl⟩ := (blockSymplecticPerm h).surjective y
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, Equiv.symm_apply_apply, coe_fromBlocksGL]
  rw [coe_stabilizeGL_apply]
  rcases x' with u | u <;> rcases y' with v | v
  · have hu := interleave_blockSymplecticPerm_inl h u
    have hv := interleave_blockSymplecticPerm_inl h v
    split_ifs with hlt
    · have hfu : (⟨(interleaveFin n (blockSymplecticPerm h (Sum.inl u))).1, hlt.1⟩ : Fin (2 * m)) =
          interleaveFin m u := Fin.ext hu
      have hfv : (⟨(interleaveFin n (blockSymplecticPerm h (Sum.inl v))).1, hlt.2⟩ : Fin (2 * m)) =
          interleaveFin m v := Fin.ext hv
      simp [hfu, hfv, Equiv.coe_reindexGL]
    · exact absurd ⟨hu ▸ (interleaveFin m u).isLt, hv ▸ (interleaveFin m v).isLt⟩ hlt
  · have hv := two_mul_le_interleave_blockSymplecticPerm_inr h v
    split_ifs with hlt
    · omega
    · have hne : interleaveFin n (blockSymplecticPerm h (Sum.inl u)) ≠
          interleaveFin n (blockSymplecticPerm h (Sum.inr v)) := fun heq ↦
        Sum.inl_ne_inr ((blockSymplecticPerm h).injective ((interleaveFin n).injective heq))
      simp [hne]
  · have hu := two_mul_le_interleave_blockSymplecticPerm_inr h u
    split_ifs with hlt
    · omega
    · have hne : interleaveFin n (blockSymplecticPerm h (Sum.inr u)) ≠
          interleaveFin n (blockSymplecticPerm h (Sum.inl v)) := fun heq ↦
        Sum.inr_ne_inl ((blockSymplecticPerm h).injective ((interleaveFin n).injective heq))
      simp [hne]
  · have hu := two_mul_le_interleave_blockSymplecticPerm_inr h u
    split_ifs with hlt
    · omega
    · have hinj : (interleaveFin n (blockSymplecticPerm h (Sum.inr u)) =
          interleaveFin n (blockSymplecticPerm h (Sum.inr v))) ↔ u = v :=
        ⟨fun heq ↦
          Sum.inr.inj ((blockSymplecticPerm h).injective ((interleaveFin n).injective heq)),
         fun heq ↦ heq ▸ rfl⟩
      simp [Matrix.one_apply, hinj]

/-- Symplectic block stabilization homomorphism `Sp_{2m}(R) →* Sp_{2n}(R)` for `m ≤ n`, extending
a symplectic matrix by the identity on the complementary hyperbolic summand. -/
def stabilizeSymplectic (R : Type u) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    GLSymplectic (Fin m) R →* GLSymplectic (Fin n) R :=
  let φ : GLSymplectic (Fin m) R →* GL (Fin n ⊕ Fin n) R :=
    (((interleaveFin n).reindexGL R).symm.toMonoidHom.comp
      (stabilizeGL R (Nat.mul_le_mul_left 2 h))).comp
      (((interleaveFin m).reindexGL R).toMonoidHom.comp (GLSymplectic (Fin m) R).subtype)
  φ.codRestrict (GLSymplectic (Fin n) R) fun M ↦ by
    change ((interleaveFin n).reindexGL R).symm
      (stabilizeGL R (Nat.mul_le_mul_left 2 h) ((interleaveFin m).reindexGL R M.1)) ∈
        GLSymplectic (Fin n) R
    rw [← blockStabilize_eq_interleave h M.1, GLSymplectic.mem_iff]
    let σ := blockSymplecticPerm h
    have hJ : (Matrix.J (Fin n) R).submatrix σ σ =
        Matrix.fromBlocks (Matrix.J (Fin m) R) 0 0 (Matrix.J (Fin (n - m)) R) :=
      j_submatrix_blockSymplecticPerm h R
    have hM : (M.1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) * Matrix.J (Fin m) R *
        (M.1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ = Matrix.J (Fin m) R :=
      GLSymplectic.mem_iff.mp M.2
    have hprod :
        ((fromBlocksGL (M.1, (1 : GL (Fin (n - m) ⊕ Fin (n - m)) R)) : GL _ R) : Matrix _ _ R) *
        ((Matrix.J (Fin n) R).submatrix σ σ) *
        ((fromBlocksGL (M.1, (1 : GL (Fin (n - m) ⊕ Fin (n - m)) R)) : GL _ R) : Matrix _ _ R)ᵀ =
        (Matrix.J (Fin n) R).submatrix σ σ := by
      rw [hJ, coe_fromBlocksGL, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp [hM]
    have hsub := congrArg (fun X ↦ X.submatrix σ.symm σ.symm) hprod
    rw [← Matrix.submatrix_mul_equiv (e₂ := σ.symm),
      ← Matrix.submatrix_mul_equiv (e₂ := σ.symm)] at hsub
    simpa [σ, Equiv.coe_reindexGL, Matrix.transpose_submatrix, Matrix.submatrix_submatrix]
      using hsub

/-- Underlying general-linear matrix of `stabilizeSymplectic R h M`. -/
@[simp]
theorem coe_stabilizeSymplectic (R : Type u) [CommRing R] {m n : ℕ} (h : m ≤ n)
    (M : GLSymplectic (Fin m) R) :
    ((stabilizeSymplectic R h M : GLSymplectic (Fin n) R) : GL (Fin n ⊕ Fin n) R) =
      ((interleaveFin n).reindexGL R).symm
        (stabilizeGL R (Nat.mul_le_mul_left 2 h) ((interleaveFin m).reindexGL R M.1)) := by
  unfold stabilizeSymplectic
  rfl

/-- Symplectic stabilization at `m = n` is the identity homomorphism. -/
@[simp]
theorem stabilizeSymplectic_refl (R : Type u) [CommRing R] (n : ℕ) :
    stabilizeSymplectic R (le_refl n) = MonoidHom.id (GLSymplectic (Fin n) R) := by
  ext M : 2
  rw [coe_stabilizeSymplectic, stabilizeGL_refl, MonoidHom.id_apply, MulEquiv.symm_apply_apply,
    MonoidHom.id_apply]

/-- Symplectic stabilizations compose across `k ≤ m ≤ n`. -/
@[simp]
theorem stabilizeSymplectic_comp (R : Type u) [CommRing R] {k m n : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) (M : GLSymplectic (Fin k) R) :
    stabilizeSymplectic R hmn (stabilizeSymplectic R hkm M) =
      stabilizeSymplectic R (hkm.trans hmn) M := by
  apply Subtype.ext
  rw [coe_stabilizeSymplectic, coe_stabilizeSymplectic, coe_stabilizeSymplectic,
    MulEquiv.apply_symm_apply, stabilizeGL_stabilizeGL]

/-- Directed system instance on `n ↦ GLSymplectic (Fin n) R` along `stabilizeSymplectic`. -/
instance instDirectedSystemStabilizeSymplectic (R : Type u) [CommRing R] :
    DirectedSystem (fun n : ℕ ↦ GLSymplectic (Fin n) R)
      (fun _ _ h ↦ stabilizeSymplectic R h) where
  map_self M := by simp
  map_map _ _ _ hkm hmn M := stabilizeSymplectic_comp R hkm hmn M

/-- The **stable symplectic group** `Sp_∞(R)` over a commutative ring `R`, defined as the direct
limit of `GLSymplectic (Fin n) R` along block stabilization. -/
abbrev StableSymplecticGroup (R : Type u) [CommRing R] : Type u :=
  DirectLimit (fun n : ℕ ↦ GLSymplectic (Fin n) R) (fun _ _ h ↦ stabilizeSymplectic R h)

/-- Canonical insertion `Sp_{2n}(R) →* Sp_∞(R)` at finite rank `n`. -/
def StableSymplecticGroup.of (R : Type u) [CommRing R] (n : ℕ) :
    GLSymplectic (Fin n) R →* StableSymplecticGroup R :=
  DirectLimit.Monoid.of (fun m : ℕ ↦ GLSymplectic (Fin m) R)
    (fun _ _ h ↦ stabilizeSymplectic R h) n

/-- **Symplectic (Hermitian) `K₁` group** `KSp₁(R) := Sp_∞(R)^ab` of a commutative ring `R`. -/
abbrev SymplecticK1 (R : Type u) [CommRing R] : Type u :=
  Group.Abelianization (StableSymplecticGroup R)

/-- Class constructor `Sp_{2n}(R) →* KSp₁(R)` at finite rank `n`. -/
def SymplecticK1.mk (R : Type u) [CommRing R] (n : ℕ) :
    GLSymplectic (Fin n) R →* SymplecticK1 R :=
  (Group.Abelianization.of : StableSymplecticGroup R →* SymplecticK1 R).comp
    (StableSymplecticGroup.of R n)

/-- Forgetful stabilization `Sp_∞(R) →* GL_∞(R)` induced by the interleaved embedding
`Sp_{2n}(R) ↪ GL_{2n}(R)`. -/
def forgetSymplecticToStableGL (R : Type u) [CommRing R] :
    StableSymplecticGroup R →* StableGeneralLinearGroup R :=
  DirectLimit.Monoid.lift (fun n : ℕ ↦ GLSymplectic (Fin n) R)
    (fun _ _ h ↦ stabilizeSymplectic R h)
    (fun n ↦ (StableGeneralLinearGroup.of R (2 * n)).comp
      (((interleaveFin n).reindexGL R).toMonoidHom.comp (GLSymplectic (Fin n) R).subtype))
    fun m n h M ↦ by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        coe_stabilizeSymplectic, MulEquiv.apply_symm_apply,
        StableGeneralLinearGroup.of_stabilizeGL]

/-- Forgetful homomorphism `KSp₁(R) →* K₁(R)` induced on abelianizations by the interleaved
embedding `Sp_{2n}(R) ↪ GL_{2n}(R)`. -/
def forgetSymplecticK1Hom (R : Type u) [CommRing R] :
    SymplecticK1 R →* AlgebraicK1 R :=
  Group.Abelianization.lift <|
    DirectLimit.Monoid.lift (fun n : ℕ ↦ GLSymplectic (Fin n) R)
      (fun _ _ h ↦ stabilizeSymplectic R h)
      (fun n ↦ (AlgebraicK1.mk R (2 * n)).comp
        (((interleaveFin n).reindexGL R).toMonoidHom.comp (GLSymplectic (Fin n) R).subtype))
      fun m n h M ↦ by
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
          coe_stabilizeSymplectic, MulEquiv.apply_symm_apply, AlgebraicK1.mk_stabilizeGL]

/-- Every symplectic `K₁`-class in `KSp₁(R)` has trivial determinant in `Rˣ` (hence lands in
`SK₁(R)`). -/
theorem det_forgetSymplecticK1Hom (R : Type u) [CommRing R] :
    (PaperLib.Algebra.KTheory.AlgebraicK1.det R).comp (forgetSymplecticK1Hom R) = 1 := by
  apply Group.Abelianization.hom_ext
  apply DirectLimit.Monoid.hom_ext
  intro n
  ext M : 1
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply, forgetSymplecticK1Hom,
    Group.Abelianization.lift_apply_of]
  have hdet : ((M.1 : GL (Fin n ⊕ Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).det = 1 :=
    SymplecticGroup.det_eq_one (GLSymplectic.mem_iff_mem_symplecticGroup.mp M.2)
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, Equiv.coe_reindexGL,
    Matrix.det_submatrix_equiv_self, hdet]

/-- Stabilized hyperbolic (Levi) homomorphism `GL_∞(R) →* Sp_∞(R)` induced by
`TauCeti.GLSymplectic.leviHom` (`A ↦ diag(A, (A⁻¹)ᵀ)`). -/
def hyperbolicStableHom (R : Type u) [CommRing R] :
    StableGeneralLinearGroup R →* StableSymplecticGroup R :=
  StableGeneralLinearGroup.lift (fun n ↦ (StableSymplecticGroup.of R n).comp
    GLSymplectic.leviHom) fun m n h A ↦ by
      simp only [MonoidHom.comp_apply]
      have hcomm : stabilizeSymplectic R h (GLSymplectic.leviHom A) =
          GLSymplectic.leviHom (stabilizeGL R h A) := by
        apply Subtype.ext
        apply ((interleaveFin n).reindexGL R).injective
        rw [coe_stabilizeSymplectic, MulEquiv.apply_symm_apply]
        have hinv : ((stabilizeGL R h A)⁻¹ : GL (Fin n) R) = stabilizeGL R h A⁻¹ :=
          (map_inv (stabilizeGL R h) A).symm
        refine Units.ext (Matrix.ext fun p q ↦ ?_)
        obtain ⟨x, rfl⟩ := (interleaveFin n).surjective p
        obtain ⟨y, rfl⟩ := (interleaveFin n).surjective q
        simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          GLSymplectic.coe_leviHom, hinv]
        rw [coe_stabilizeGL_apply]
        rcases x with i | i <;> rcases y with j | j
        · rw [Matrix.fromBlocks_apply₁₁, coe_stabilizeGL_apply]
          split_ifs with hpq hij hij2
          · have hfi : (⟨(interleaveFin n (Sum.inl i)).1, hpq.1⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inl ⟨i.1, hij.1⟩) := Fin.ext (interleaveFin_inl_val i)
            have hfj : (⟨(interleaveFin n (Sum.inl j)).1, hpq.2⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inl ⟨j.1, hij.2⟩) := Fin.ext (interleaveFin_inl_val j)
            simp [hfi, hfj, Equiv.coe_reindexGL]
          · rw [interleaveFin_inl_val, interleaveFin_inl_val] at hpq
            omega
          · rw [interleaveFin_inl_val, interleaveFin_inl_val] at hpq
            omega
          · have heq : (interleaveFin n (Sum.inl i) = interleaveFin n (Sum.inl j)) ↔ i = j :=
              ⟨fun h' ↦ Sum.inl.inj ((interleaveFin n).injective h'), fun h' ↦ h' ▸ rfl⟩
            simp [Matrix.one_apply, heq]
        · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          split_ifs with hpq
          · have h1 := hpq.1
            have h2 := hpq.2
            rw [interleaveFin_inl_val] at h1
            rw [interleaveFin_inr_val] at h2
            have hi' : i.1 < m := by omega
            have hj' : j.1 < m := by omega
            have hfi : (⟨(interleaveFin n (Sum.inl i)).1, hpq.1⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inl ⟨i.1, hi'⟩) := Fin.ext (interleaveFin_inl_val i)
            have hfj : (⟨(interleaveFin n (Sum.inr j)).1, hpq.2⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inr ⟨j.1, hj'⟩) := Fin.ext (interleaveFin_inr_val j)
            simp [hfi, hfj, Equiv.coe_reindexGL]
          · have hne : interleaveFin n (Sum.inl i) ≠ interleaveFin n (Sum.inr j) := fun heq ↦
              Sum.inl_ne_inr ((interleaveFin n).injective heq)
            simp [hne]
        · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          split_ifs with hpq
          · have h1 := hpq.1
            have h2 := hpq.2
            rw [interleaveFin_inr_val] at h1
            rw [interleaveFin_inl_val] at h2
            have hi' : i.1 < m := by omega
            have hj' : j.1 < m := by omega
            have hfi : (⟨(interleaveFin n (Sum.inr i)).1, hpq.1⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inr ⟨i.1, hi'⟩) := Fin.ext (interleaveFin_inr_val i)
            have hfj : (⟨(interleaveFin n (Sum.inl j)).1, hpq.2⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inl ⟨j.1, hj'⟩) := Fin.ext (interleaveFin_inl_val j)
            simp [hfi, hfj, Equiv.coe_reindexGL]
          · have hne : interleaveFin n (Sum.inr i) ≠ interleaveFin n (Sum.inl j) := fun heq ↦
              Sum.inr_ne_inl ((interleaveFin n).injective heq)
            simp [hne]
        · rw [Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, coe_stabilizeGL_apply]
          split_ifs with hpq hji hji2
          · have hfi : (⟨(interleaveFin n (Sum.inr i)).1, hpq.1⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inr ⟨i.1, hji.2⟩) := Fin.ext (interleaveFin_inr_val i)
            have hfj : (⟨(interleaveFin n (Sum.inr j)).1, hpq.2⟩ : Fin (2 * m)) =
                interleaveFin m (Sum.inr ⟨j.1, hji.1⟩) := Fin.ext (interleaveFin_inr_val j)
            simp [hfi, hfj, Equiv.coe_reindexGL]
          · rw [interleaveFin_inr_val, interleaveFin_inr_val] at hpq
            omega
          · rw [interleaveFin_inr_val, interleaveFin_inr_val] at hpq
            omega
          · have heq : (interleaveFin n (Sum.inr i) = interleaveFin n (Sum.inr j)) ↔ j = i :=
              ⟨fun h' ↦ (Sum.inr.inj ((interleaveFin n).injective h')).symm,
               fun h' ↦ h' ▸ rfl⟩
            simp [Matrix.one_apply, heq]
      rw [← hcomm]
      exact DirectLimit.Monoid.of_f
        (G := fun k : ℕ ↦ GLSymplectic (Fin k) R)
        (f := fun _ _ h' ↦ stabilizeSymplectic R h') h (GLSymplectic.leviHom A)

/-- Hyperbolic homomorphism `K₁(R) →* KSp₁(R)` induced on abelianizations by `A ↦ diag(A, (A⁻¹)ᵀ)`.
-/
def hyperbolicK1Hom (R : Type u) [CommRing R] :
    AlgebraicK1 R →* SymplecticK1 R :=
  Group.Abelianization.map (hyperbolicStableHom R)

end SymplecticKTheory

/-! ### 4. Hochschild `ChainSpectrum` and Nikolaus–Scholze `TC_*(𝔽_p)` Fiber Homology -/

section TraceAndTC

/-- Connective `Ω`-fibrant sequential chain spectrum over a commutative ring `k` whose `ℤ`-graded
stable homology realizes the Hochschild homology `HH_*(A/k)` in degrees `≥ 0` and `0` in negative
degrees. -/
@[expose] def hochschildHomologyChainSpectrum (k A : Type u) [CommRing k] [Ring A] [Algebra k A] :
    ChainSpectrum.{u} k :=
  ChainSpectrum.eilenbergMacLane fun n : ℤ ↦
    if 0 ≤ n then ModuleCat.of k (hochschildHomology k A n.toNat)
    else ModuleCat.of k ↥(⊥ : Submodule k k)

/-- `hochschildHomologyChainSpectrum k A` is `Ω`-fibrant. -/
instance instIsOmegaFibrantHochschildChainSpectrum (k A : Type u) [CommRing k] [Ring A]
    [Algebra k A] : (hochschildHomologyChainSpectrum k A).IsOmegaFibrant :=
  ChainSpectrum.instIsOmegaFibrantEilenbergMacLane _

/-- In every nonnegative degree `n : ℕ`, the `n`-th stable homology of
`hochschildHomologyChainSpectrum k A` is `k`-linearly isomorphic to `hochschildHomology k A n`. -/
def hochschildHomologyChainSpectrumEquiv (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) :
    (hochschildHomologyChainSpectrum k A).stableHomology (n : ℤ) ≃ₗ[k]
      hochschildHomology k A n :=
  have heq : (if 0 ≤ (n : ℤ) then ModuleCat.of k (hochschildHomology k A (n : ℤ).toNat)
      else ModuleCat.of k ↥(⊥ : Submodule k k)) = ModuleCat.of k (hochschildHomology k A n) := by
    simp
  (ChainSpectrum.eilenbergMacLaneStableHomologyEquiv _ (n : ℤ)).trans
    (Iso.toLinearEquiv (eqToIso heq))

/-- In every negative degree `t < 0`, the `t`-th stable homology of
`hochschildHomologyChainSpectrum k A` vanishes (`Subsingleton`). -/
theorem subsingleton_hochschildChainSpectrum_neg (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
    {t : ℤ} (ht : t < 0) :
    Subsingleton ((hochschildHomologyChainSpectrum k A).stableHomology t) := by
  have hneg : ¬ (0 ≤ t) := not_le.mpr ht
  have heq : (if 0 ≤ t then ModuleCat.of k (hochschildHomology k A t.toNat)
      else ModuleCat.of k ↥(⊥ : Submodule k k)) = ModuleCat.of k ↥(⊥ : Submodule k k) := by
    simp [hneg]
  let e := (ChainSpectrum.eilenbergMacLaneStableHomologyEquiv
    (fun n : ℤ ↦ if 0 ≤ n then ModuleCat.of k (hochschildHomology k A n.toNat)
      else ModuleCat.of k ↥(⊥ : Submodule k k)) t).trans
    (Iso.toLinearEquiv (eqToIso heq))
  exact e.toEquiv.subsingleton

/-- Bundled `ModuleCat W` object realizing the Nikolaus–Scholze even-concentrated equalizer fiber
homology in degree `n : ℤ`. -/
@[expose] def evenCyclotomicFiberModule (W : Type u) [CommRing W] {N P : ℤ → Type v}
    [∀ m, AddCommGroup (N m)] [∀ m, Module W (N m)]
    [∀ m, AddCommGroup (P m)] [∀ m, Module W (P m)]
    (D : ∀ m : ℤ, N m →ₗ[W] P m) (n : ℤ) : ModuleCat.{v} W :=
  if Even n then ModuleCat.of W ↥(LinearMap.ker (D (n / 2)))
  else ModuleCat.of W (P ((n + 1) / 2) ⧸ LinearMap.range (D ((n + 1) / 2)))

/-- **Nikolaus–Scholze Even-Concentrated Equalizer Fiber Homology**: given `W`-linear difference
operators `D m : N m →ₗ[W] P m` in even degrees `2m` (modeling `φ - can : TC⁻_{2m} → TP_{2m}` when
odd degrees of `TC⁻` and `TP` vanish), the homotopy-fiber long exact sequence yields
`TC_{2m} = ker(D_m)` and `TC_{2m-1} = P_m ⧸ range(D_m)`. -/
abbrev evenCyclotomicFiberHomology (W : Type u) [CommRing W] {N P : ℤ → Type v}
    [∀ m, AddCommGroup (N m)] [∀ m, Module W (N m)]
    [∀ m, AddCommGroup (P m)] [∀ m, Module W (P m)]
    (D : ∀ m : ℤ, N m →ₗ[W] P m) (n : ℤ) : Type v :=
  ↥(evenCyclotomicFiberModule W D n)

/-- Graded topological cyclic homology `TC_n(𝔽_p)` (`n ∈ ℤ`) over `𝕎(𝔽_p) = WittVector p (ZMod p)`
defined via the Nikolaus–Scholze fiber of `NygaardWitt.nygaardDiffHomZMod p`. -/
abbrev tcHomologyZMod (p : ℕ) [Fact (Nat.Prime p)] (n : ℤ) : Type :=
  evenCyclotomicFiberHomology (WittVector p (ZMod p))
    (fun m : ℤ ↦ NygaardWitt.nygaardDiffHomZMod p (2 * m)) n

/-- **Hesselholt–Madsen / Nikolaus–Scholze Calculation in Degree `0`**:
`TC₀(𝔽_p) ≃ₗ[𝕎(𝔽_p)] 𝕎(𝔽_p)`. -/
def tcHomologyZModZeroEquiv (p : ℕ) [Fact (Nat.Prime p)] :
    tcHomologyZMod p 0 ≃ₗ[WittVector p (ZMod p)] WittVector p (ZMod p) :=
  have heq : evenCyclotomicFiberModule (WittVector p (ZMod p))
      (fun m : ℤ ↦ NygaardWitt.nygaardDiffHomZMod p (2 * m)) 0 =
      ModuleCat.of (WittVector p (ZMod p))
        ↥(LinearMap.ker (NygaardWitt.nygaardDiffHomZMod p (2 * 0))) := by
    simp [evenCyclotomicFiberModule]
  have hker : LinearMap.ker (NygaardWitt.nygaardDiffHomZMod p (2 * 0)) = ⊤ := by simp
  (((eqToIso heq).toLinearEquiv.trans (LinearEquiv.ofEq _ _ hker)).trans Submodule.topEquiv).trans
    (NygaardWitt.nygaardEvenLinearEquiv p (ZMod p) 0).symm

/-- **Hesselholt–Madsen / Nikolaus–Scholze Calculation in Degree `-1`**:
`TC₋₁(𝔽_p) ≃ₗ[𝕎(𝔽_p)] 𝕎(𝔽_p)`. -/
def tcHomologyZModNegOneEquiv (p : ℕ) [Fact (Nat.Prime p)] :
    tcHomologyZMod p (-1) ≃ₗ[WittVector p (ZMod p)] WittVector p (ZMod p) :=
  have hne : ¬ Even (-1 : ℤ) := by decide
  have heq : evenCyclotomicFiberModule (WittVector p (ZMod p))
      (fun m : ℤ ↦ NygaardWitt.nygaardDiffHomZMod p (2 * m)) (-1) =
      ModuleCat.of (WittVector p (ZMod p))
        (NygaardWitt.periodicGradedSubmodule p (ZMod p) (2 * 0) ⧸
          LinearMap.range (NygaardWitt.nygaardDiffHomZMod p (2 * 0))) := by
    simp [evenCyclotomicFiberModule, hne]
  have hran : LinearMap.range (NygaardWitt.nygaardDiffHomZMod p (2 * 0)) = ⊥ := by simp
  (((eqToIso heq).toLinearEquiv).trans (Submodule.quotEquivOfEqBot _ hran)).trans
    (NygaardWitt.periodicEvenLinearEquiv p (ZMod p) 0).symm

/-- Non-degeneracy witness: `TC₀(𝔽_p)` is nontrivial for every prime `p`. -/
instance instNontrivialTcHomologyZModZero (p : ℕ) [Fact (Nat.Prime p)] :
    Nontrivial (tcHomologyZMod p 0) :=
  have hnt : Nontrivial (WittVector p (ZMod p)) :=
    RingHom.domain_nontrivial (WittVector.constantCoeff (p := p) (R := ZMod p))
  @Equiv.nontrivial _ _ (tcHomologyZModZeroEquiv p).toEquiv hnt

/-- Non-degeneracy witness: `TC₋₁(𝔽_p)` is nontrivial for every prime `p`. -/
instance instNontrivialTcHomologyZModNegOne (p : ℕ) [Fact (Nat.Prime p)] :
    Nontrivial (tcHomologyZMod p (-1)) :=
  have hnt : Nontrivial (WittVector p (ZMod p)) :=
    RingHom.domain_nontrivial (WittVector.constantCoeff (p := p) (R := ZMod p))
  @Equiv.nontrivial _ _ (tcHomologyZModNegOneEquiv p).toEquiv hnt

/-- **Outside Degrees `0` and `-1`, `TC_n(𝔽_p)` Vanishes**: for every prime `p` and integer `n`
with `n ≠ 0` and `n ≠ -1`, `tcHomologyZMod p n` is trivial (`Subsingleton`). -/
theorem subsingleton_tcHomologyZMod_of_ne (p : ℕ) [Fact (Nat.Prime p)] {n : ℤ}
    (h0 : n ≠ 0) (h1 : n ≠ -1) :
    Subsingleton (tcHomologyZMod p n) := by
  by_cases hev : Even n
  · have heq : evenCyclotomicFiberModule (WittVector p (ZMod p))
        (fun m : ℤ ↦ NygaardWitt.nygaardDiffHomZMod p (2 * m)) n =
        ModuleCat.of (WittVector p (ZMod p))
          ↥(LinearMap.ker (NygaardWitt.nygaardDiffHomZMod p (2 * (n / 2)))) := by
      simp [evenCyclotomicFiberModule, hev]
    obtain ⟨k, rfl⟩ := hev
    have hm : 2 * ((k + k) / 2) ≠ 0 := by omega
    have hker := NygaardWitt.ker_nygaardDiffHomZMod_of_ne_zero p hm
    exact ((eqToIso heq).toLinearEquiv.trans (LinearEquiv.ofEq _ _ hker)).toEquiv.subsingleton
  · have heq : evenCyclotomicFiberModule (WittVector p (ZMod p))
        (fun m : ℤ ↦ NygaardWitt.nygaardDiffHomZMod p (2 * m)) n =
        ModuleCat.of (WittVector p (ZMod p))
          (NygaardWitt.periodicGradedSubmodule p (ZMod p) (2 * ((n + 1) / 2)) ⧸
            LinearMap.range (NygaardWitt.nygaardDiffHomZMod p (2 * ((n + 1) / 2)))) := by
      simp [evenCyclotomicFiberModule, hev]
    have hodd : Odd n := Int.not_even_iff_odd.mp hev
    obtain ⟨k, rfl⟩ := hodd
    have hm : 2 * ((2 * k + 1 + 1) / 2) ≠ 0 := by omega
    have hran := NygaardWitt.range_nygaardDiffHomZMod_of_ne_zero p hm
    have hsub : Subsingleton
        (NygaardWitt.periodicGradedSubmodule p (ZMod p) (2 * ((2 * k + 1 + 1) / 2)) ⧸
          LinearMap.range (NygaardWitt.nygaardDiffHomZMod p (2 * ((2 * k + 1 + 1) / 2)))) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have hx : x ∈ LinearMap.range (NygaardWitt.nygaardDiffHomZMod p
          (2 * ((2 * k + 1 + 1) / 2))) := hran ▸ Submodule.mem_top
      have hy : y ∈ LinearMap.range (NygaardWitt.nygaardDiffHomZMod p
          (2 * ((2 * k + 1 + 1) / 2))) := hran ▸ Submodule.mem_top
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hx, (Submodule.Quotient.mk_eq_zero _).mpr hy]
    exact @Equiv.subsingleton _ _ (eqToIso heq).toLinearEquiv.toEquiv hsub

end TraceAndTC

end PaperLib.AlgebraicTopology
