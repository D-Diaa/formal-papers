module

public import PaperLib.Algebra.KTheory.Devissage.DedekindResidue
public import PaperLib.Algebra.KTheory.MatsumotoPresentation
public import PaperLib.Algebra.KTheory.QuillenFiniteness.DedekindGrothendieckRank
public import PaperLib.Algebra.KTheory.QuillenLocalization
public import PaperLib.NumberTheory.Iwasawa.GarlandTameFiniteness
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.KummerRamification
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.FinitenessSynthesis
public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.SequenceSynthesis

import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Quillen–Bass–Tate Localization, Hermite–Minkowski Filtration, and Rational Rank Vanishing

Following D. Quillen (*Lecture Notes in Math.* **341** (1973), 85–147 and 179–198), H. Bass and
J. Tate (*Lecture Notes in Math.* **342** (1973), 349–446), H. Garland (*Ann. of Math.* (2) **94**
(1971), 534–548), and A. Borel (*Ann. Sci. Éc. Norm. Supér.* (4) **7** (1974), 235–272), this
module establishes on canonical algebraic $K$-theory, Dedekind domain, and ideal class group
carriers under standard Lean axioms alone:

1. **Matsumoto–Quillen $K_2$ Localization Exact Sequence**: over any field $F$, Bruhat–Matsumoto
   symbol descent yields the canonical additive isomorphism
   `algebraicK2FieldAddEquivMilnor : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ≃+
   TauCeti.MilnorKGroup F 2`
   and `algebraicK2FieldAddEquivChromaticMilnor` onto `MilnorKTheory.MilnorKGroup F 2`. Over any
   Dedekind domain $R$ with fraction field $F$, residue $K_2(\mathcal{O}_F / \mathfrak{p}_v)$
   vanishes for every number field $F$, and the tame boundary homomorphisms
   `algebraicK2LocalTameHom`, `algebraicK2GlobalTameBoundary`, `algebraicK2STameBoundary`, and
   `algebraicK2RelTameBoundary` assemble into exact localization sequences on
   `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` annihilating every Steinberg symbol lifted
   from $R^\times$
   and $S$-units $S.\mathrm{unit}\,F$.
2. **Dedekind Divisor–Class Group Tail and Hermite–Minkowski $S$-Unit Filtration**: the divisor map
   `unitDivisorHom` and class projection `divisorToClassGroupHom` fit into the exact sequence
   $R^\times \to (\mathrm{Frac}\,R)^\times \to (\mathrm{Spec}^{(1)}(R) \to_0 \mathbb{Z}) \to
   \mathrm{Cl}(R) \to 0$. Over any number field $F$, a finite set of primes trivializes the
   $S$-class group $\mathrm{Cl}_S(\mathcal{O}_F)$, every $S$-unit symbol subgroup
   `algebraicK2SUnitSubgroup F S` and Hermite–Minkowski norm-filtration stage
   `algebraicK2NormFiltration F M` is finitely generated, and both finite generation and finiteness
   of `algebraicK2STameKernel (𝓞 F) F S` are invariant across all finite prime sets $S$.
3. **Residue Torsionness and Vanishing of Higher Rational Rank**: for every number field $F$, the
   global residue unit direct sum $\bigoplus_v (\mathcal{O}_F / \mathfrak{p}_v)^\times$ is a
   $\mathbb{Z}$-torsion group, whence tensoring with $\mathbb{Q}$ yields canonical $\mathbb{Q}$-
   linear isomorphisms `ratTensorAlgebraicK2TameKernelEquiv` and
   `ratTensorAlgebraicK2STameKernelEquiv` identifying $\mathbb{Q} \otimes_{\mathbb{Z}}
   K_2^{\mathrm{tame}}(\mathcal{O}_F)$, $\mathbb{Q} \otimes_{\mathbb{Z}}
   K_2^{\mathrm{tame}}(\mathcal{O}_{F, S})$, and $\mathbb{Q} \otimes_{\mathbb{Z}} K_2(F)$.
4. **Unconditional Ground Producers and Transcendental Function-Field Sharpness**: explicit
   tame-kernel generators over $\mathbb{Q}$, exact tame-kernel orders over $\mathbb{Z}$,
   $\mathbb{Z}[i]$, and $\mathbb{Z}[\omega]$, unconditional torsionness and rational-rank vanishing
   of $K_2(\mathbb{Q})$ despite `Infinite (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)`, and
   non-torsionness of
   $K_2(\mathbb{Q}(T))$.

## Main declarations

* `Iwasawa.QuillenChernSurjection.algebraicK2ToMilnorGroupHom`,
  `Iwasawa.QuillenChernSurjection.algebraicK2FieldAddEquivMilnor`,
  `Iwasawa.QuillenChernSurjection.algebraicK2FieldAddEquivChromaticMilnor`,
  `Iwasawa.QuillenChernSurjection.subsingleton_directSum_residue_algebraicK2`.
* `Iwasawa.QuillenChernSurjection.algebraicK2LocalTameHom`,
  `Iwasawa.QuillenChernSurjection.algebraicK2GlobalTameBoundary`,
  `Iwasawa.QuillenChernSurjection.algebraicK2STameBoundary`,
  `Iwasawa.QuillenChernSurjection.algebraicK2TameKernel`,
  `Iwasawa.QuillenChernSurjection.algebraicK2STameKernel`,
  `Iwasawa.QuillenChernSurjection.algebraicK2RelTameBoundary`,
  `Iwasawa.QuillenChernSurjection.algebraicK2IntegralMap`.
* `Iwasawa.QuillenChernSurjection.unitDivisorHom`,
  `Iwasawa.QuillenChernSurjection.divisorToClassGroupHom`,
  `Iwasawa.QuillenChernSurjection.exists_finset_sClassGroup_subsingleton`,
  `Iwasawa.QuillenChernSurjection.algebraicK2SUnitSubgroup`,
  `Iwasawa.QuillenChernSurjection.algebraicK2NormFiltration`.
* `Iwasawa.QuillenChernSurjection.ratTensorAlgebraicK2TameKernelEquiv`,
  `Iwasawa.QuillenChernSurjection.ratTensorAlgebraicK2STameKernelEquiv`,
  `Iwasawa.QuillenChernSurjection.rationalRank_algebraicK2TameKernel_eq_field`,
  `Iwasawa.QuillenChernSurjection.isTorsion_and_infinite_algebraicK2_rat`,
  `Iwasawa.QuillenChernSurjection.not_isTorsion_and_not_fg_algebraicK2_ratFunc_rat`.
-/

public section

open PaperLib.Algebra.KTheory
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open PaperLib PaperLib.Algebra.KTheory PaperLib.Algebra.KTheory.QuillenLocalization
open PaperLib.Iwasawa PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open scoped DirectSum NumberField nonZeroDivisors TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection

universe u v

/-! ### 1. Matsumoto Field $K_2$ Isomorphism and Quillen–Bass–Tate Tame Boundary -/

section MatsumotoAndTameBoundary

private theorem milnorSym_eq_steinbergSymbolBridge (R : Type u) [CommRing R] (a b : Rˣ) :
    Algebra.KTheory.milnorSym a b = SteinbergSymbolBridge.steinbergK2Symbol R a b := by
  apply Subtype.ext
  simp only [Algebra.KTheory.coe_milnorSym, SteinbergSymbolBridge.coe_steinbergK2Symbol,
    Algebra.KTheory.steinbergTorus_def, Algebra.KTheory.steinbergWeyl_def,
    SteinbergSymbolBridge.diagElem_def, SteinbergSymbolBridge.weylElem_def]

/-- `TauCeti.milnorSymbolTwo F` viewed multiplicatively satisfies
`Algebra.KTheory.IsSteinbergSymbol` (`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
theorem isK2SteinbergSymbol_milnorSymbolTwo (F : Type u) [Field F] :
    Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (TauCeti.milnorSymbolTwo F a b)) where
  map_mul_left u₁ u₂ b := by
    rw [TauCeti.milnorSymbolTwo_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by
    rw [TauCeti.milnorSymbolTwo_mul_right, ofAdd_add]
  steinberg a ha := by
    rw [TauCeti.milnorSymbolTwo_steinberg F a ha, ofAdd_zero]

/-- Extensionality for additive homomorphisms out of `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)` over a
field `F` via Steinberg symbols `milnorSym a b` (`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
theorem additiveAlgebraicK2_hom_ext {F : Type u} {B : Type v} [Field F] [AddCommGroup B]
    {f g : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ B}
    (h : ∀ a b : Fˣ,
      f (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
        g (Additive.ofMul (Algebra.KTheory.milnorSym a b))) :
    f = g := by
  let fMul : PaperLib.Algebra.KTheory.AlgebraicK2 F →* Multiplicative B :=
    { toFun := fun z ↦ Multiplicative.ofAdd (f (Additive.ofMul z))
      map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  let gMul : PaperLib.Algebra.KTheory.AlgebraicK2 F →* Multiplicative B :=
    { toFun := fun z ↦ Multiplicative.ofAdd (g (Additive.ofMul z))
      map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  have hMul : fMul = gMul :=
    Algebra.KTheory.AlgebraicK2.hom_ext fun a b ↦ congrArg Multiplicative.ofAdd (h a b)
  ext z
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun hMul (Additive.toMul z))

/-- Canonical Bruhat–Matsumoto homomorphism from `Additive (PaperLib.Algebra.KTheory.AlgebraicK2
F)` to Milnor's
symbol group `TauCeti.MilnorKGroup F 2` over any field `F`
(`\label{def:qcs-tkl-matsumoto-equiv}`). -/
@[expose]
def algebraicK2ToMilnorGroupHom (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup F 2 where
  toFun z := Multiplicative.toAdd
    (Algebra.KTheory.k2SymbolLift (isK2SteinbergSymbol_milnorSymbolTwo F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

/-- Evaluation of `algebraicK2ToMilnorGroupHom F` on a Steinberg symbol `milnorSym a b`
(`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
@[scoped simp]
theorem algebraicK2ToMilnorGroupHom_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2ToMilnorGroupHom F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      TauCeti.milnorSymbolTwo F a b := by
  dsimp only [algebraicK2ToMilnorGroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]

/-- **Matsumoto's Field $K_2$ Additive Isomorphism**: over any field `F`, `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)` is canonically isomorphic to `TauCeti.MilnorKGroup F 2`
(`\label{def:qcs-tkl-matsumoto-equiv}`). -/
@[expose]
def algebraicK2FieldAddEquivMilnor (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ≃+ TauCeti.MilnorKGroup F 2 :=
  AddMonoidHom.toAddEquiv
    (algebraicK2ToMilnorGroupHom F)
    (SteinbergSymbolBridge.milnorToAlgebraicK2Hom F)
    (additiveAlgebraicK2_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, algebraicK2ToMilnorGroupHom_milnorSym,
        SteinbergSymbolBridge.milnorToAlgebraicK2Hom_milnorSymbolTwo,
        ← milnorSym_eq_steinbergSymbolBridge, AddMonoidHom.id_apply])
    (SteinbergSymbolBridge.milnorKTwo_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply,
        SteinbergSymbolBridge.milnorToAlgebraicK2Hom_milnorSymbolTwo,
        ← milnorSym_eq_steinbergSymbolBridge, algebraicK2ToMilnorGroupHom_milnorSym,
        AddMonoidHom.id_apply])

/-- Forward evaluation of `algebraicK2FieldAddEquivMilnor F` on `milnorSym a b`
(`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
@[scoped simp]
theorem algebraicK2FieldAddEquivMilnor_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2FieldAddEquivMilnor F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      TauCeti.milnorSymbolTwo F a b :=
  algebraicK2ToMilnorGroupHom_milnorSym F a b

/-- Inverse evaluation of `algebraicK2FieldAddEquivMilnor F` on `milnorSymbolTwo F a b`
(`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
@[scoped simp]
theorem algebraicK2FieldAddEquivMilnor_symm_milnorSymbolTwo (F : Type u) [Field F] (a b : Fˣ) :
    (algebraicK2FieldAddEquivMilnor F).symm (TauCeti.milnorSymbolTwo F a b) =
      Additive.ofMul (Algebra.KTheory.milnorSym a b) := by
  change SteinbergSymbolBridge.milnorToAlgebraicK2Hom F (TauCeti.milnorSymbolTwo F a b) =
    Additive.ofMul (Algebra.KTheory.milnorSym a b)
  rw [SteinbergSymbolBridge.milnorToAlgebraicK2Hom_milnorSymbolTwo,
    milnorSym_eq_steinbergSymbolBridge]

/-- `MilnorKTheory.symbol₂` viewed multiplicatively satisfies
`Algebra.KTheory.IsSteinbergSymbol` (`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
theorem isK2SteinbergSymbol_chromaticSymbol₂ (F : Type u) [Field F] :
    Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) where
  map_mul_left u₁ u₂ b := by rw [MilnorKTheory.symbol₂_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by rw [MilnorKTheory.symbol₂_mul_right, ofAdd_add]
  steinberg a ha := by
    have hsum : (a : F) + (Units.mk0 (1 - (a : F)) ha : F) = 1 := by
      rw [Units.val_mk0, add_sub_cancel]
    rw [MilnorKTheory.symbol₂_eq_zero_of_add_eq_one hsum, ofAdd_zero]

/-- Canonical Bruhat–Matsumoto homomorphism from `Additive (PaperLib.Algebra.KTheory.AlgebraicK2
F)` to
`MilnorKTheory.MilnorKGroup F 2` over any field `F` (`\label{def:qcs-tkl-matsumoto-equiv}`). -/
@[expose]
def algebraicK2ToChromaticMilnorHom (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ MilnorKTheory.MilnorKGroup F 2 where
  toFun z := Multiplicative.toAdd
    (Algebra.KTheory.k2SymbolLift (isK2SteinbergSymbol_chromaticSymbol₂ F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

/-- Canonical Matsumoto additive isomorphism between `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)` and
`MilnorKTheory.MilnorKGroup F 2` over any field `F`
(`\label{def:qcs-tkl-matsumoto-equiv}`). -/
@[expose]
def algebraicK2FieldAddEquivChromaticMilnor (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ≃+ MilnorKTheory.MilnorKGroup F 2 :=
  let hs2 : TauCeti.IsSteinbergSymbol
      (fun a b : Fˣ ↦
        Multiplicative.ofAdd (Additive.ofMul (Algebra.KTheory.milnorSym a b))) :=
    TauCeti.isSteinbergSymbol_iff.mpr
      ⟨fun a₁ a₂ b ↦ by rw [Algebra.KTheory.milnorSym_mul_left, ofMul_mul, ofAdd_add],
       fun a b₁ b₂ ↦ by rw [Algebra.KTheory.milnorSym_mul_right, ofMul_mul, ofAdd_add],
       fun a ha ↦ by
         rw [Algebra.KTheory.isSteinbergSymbol_milnorSym.steinberg a ha, ofMul_one, ofAdd_zero]⟩
  let bwd : MilnorKTheory.MilnorKGroup F 2 →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
    (MilnorKTheory.steinbergSymbolAddEquiv F (Additive (AlgebraicK2 F))).symm
      ⟨fun a b ↦ Multiplicative.ofAdd (Additive.ofMul (Algebra.KTheory.milnorSym a b)), hs2⟩
  AddMonoidHom.toAddEquiv (algebraicK2ToChromaticMilnorHom F) bwd
    (additiveAlgebraicK2_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      have hfwd : algebraicK2ToChromaticMilnorHom F
          (Additive.ofMul (Algebra.KTheory.milnorSym a b)) = MilnorKTheory.symbol₂ a b := by
        dsimp only [algebraicK2ToChromaticMilnorHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]
      rw [hfwd]
      dsimp only [bwd]
      rw [MilnorKTheory.steinbergSymbolAddEquiv_symm_apply_symbol₂, toAdd_ofAdd])
    (MilnorKTheory.hom_ext_symbol₂ fun a b ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      have hbwd : bwd (MilnorKTheory.symbol₂ a b) =
          Additive.ofMul (Algebra.KTheory.milnorSym a b) := by
        dsimp only [bwd]
        rw [MilnorKTheory.steinbergSymbolAddEquiv_symm_apply_symbol₂, toAdd_ofAdd]
      rw [hbwd]
      dsimp only [algebraicK2ToChromaticMilnorHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd])

/-- Forward evaluation of `algebraicK2FieldAddEquivChromaticMilnor F` on `milnorSym a b`
(`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
@[scoped simp]
theorem algebraicK2FieldAddEquivChromaticMilnor_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2FieldAddEquivChromaticMilnor F
        (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      MilnorKTheory.symbol₂ a b := by
  change algebraicK2ToChromaticMilnorHom F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
    MilnorKTheory.symbol₂ a b
  dsimp only [algebraicK2ToChromaticMilnorHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]

/-- Naturality of `algebraicK2FieldAddEquivMilnor` along any field homomorphism `φ : F →+* L`
(`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
theorem algebraicK2FieldAddEquivMilnor_map {F : Type u} {L : Type v} [Field F] [Field L]
    (φ : F →+* L) (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    algebraicK2FieldAddEquivMilnor L (MonoidHom.toAdditive (AlgebraicK2.map φ) z) =
      SteinbergSymbolBridge.milnorKTwoMap φ (algebraicK2FieldAddEquivMilnor F z) := by
  let lhs : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup L 2 :=
    (algebraicK2FieldAddEquivMilnor L).toAddMonoidHom.comp
      (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map φ))
  let rhs : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup L 2 :=
    (SteinbergSymbolBridge.milnorKTwoMap φ).comp
      (algebraicK2FieldAddEquivMilnor F).toAddMonoidHom
  have heq : lhs = rhs := additiveAlgebraicK2_hom_ext fun a b ↦ by
    change algebraicK2FieldAddEquivMilnor L
        (Additive.ofMul (AlgebraicK2.map φ (Algebra.KTheory.milnorSym a b))) =
      SteinbergSymbolBridge.milnorKTwoMap φ
        (algebraicK2FieldAddEquivMilnor F (Additive.ofMul (Algebra.KTheory.milnorSym a b)))
    rw [milnorSym_eq_steinbergSymbolBridge, SteinbergSymbolBridge.map_steinbergK2Symbol,
      ← milnorSym_eq_steinbergSymbolBridge, algebraicK2FieldAddEquivMilnor_milnorSym,
      ← milnorSym_eq_steinbergSymbolBridge, algebraicK2FieldAddEquivMilnor_milnorSym,
      SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo]
  exact DFunLike.congr_fun heq z

/-- **Steinberg Vanishing of Residue $K_2$ Direct Sum**: for every number field `F`, the direct sum
$\bigoplus_{v \in \mathrm{Spec}^{(1)}(\mathcal{O}_F)} K_2(\mathcal{O}_F / \mathfrak{p}_v)$ in
Quillen's localization sequence is trivial (`\label{thm:qcs-tkl-matsumoto-equiv}`). -/
theorem subsingleton_directSum_residue_algebraicK2 (F : Type u) [Field F] [NumberField F] :
    Subsingleton
      (⨁ v : HeightOneSpectrum (𝓞 F), Additive (AlgebraicK2 (𝓞 F ⧸ v.asIdeal))) := by
  refine Subsingleton.intro fun x y ↦ DirectSum.ext fun v ↦ ?_
  have hmax : v.asIdeal.IsMaximal := v.isMaximal
  let fInst : Field (𝓞 F ⧸ v.asIdeal) := @Ideal.Quotient.field _ _ v.asIdeal hmax
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  have hsub : Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F ⧸ v.asIdeal)) :=
    @Algebra.KTheory.subsingleton_algebraicK2_of_finite (𝓞 F ⧸ v.asIdeal) fInst hfin
  exact Additive.toMul.injective (@Subsingleton.elim _ hsub _ _)

/-- Canonical additive equivalence identifying the localization residue unit group at a height-one
prime `v` with `Additive (R ⧸ v.asIdeal)ˣ` (`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def quotientUnitsEquivDvrResidueUnits (R : Type u) [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) :
    Additive (R ⧸ v.asIdeal)ˣ ≃+
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ :=
  (Units.mapEquiv (LocalizationInvariance.quotientEquivResidueField R v).toMulEquiv).toAdditive

/-- Local tame boundary homomorphism $\partial_v : \mathrm{Additive}(K_2(F)) \to
\mathrm{Additive}((R / \mathfrak{p}_v)^\times)$ at a height-one prime $v$ of a Dedekind domain $R$
(`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2LocalTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ Additive (R ⧸ v.asIdeal)ˣ :=
  (quotientUnitsEquivDvrResidueUnits R v).symm.toAddMonoidHom.comp
    ((DedekindBoundary.heightOneTameHom R F v).comp
      (algebraicK2FieldAddEquivMilnor F).toAddMonoidHom)

/-- Evaluation of `algebraicK2LocalTameHom` via `DedekindBoundary.heightOneTameHom`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem algebraicK2LocalTameHom_eq_symm_heightOneTameHom (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    algebraicK2LocalTameHom R F v z =
      (quotientUnitsEquivDvrResidueUnits R v).symm
        (DedekindBoundary.heightOneTameHom R F v (algebraicK2FieldAddEquivMilnor F z)) :=
  rfl

/-- Every local tame boundary `algebraicK2LocalTameHom R F v` is surjective
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem surjective_algebraicK2LocalTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) :
    Function.Surjective (algebraicK2LocalTameHom R F v) :=
  (quotientUnitsEquivDvrResidueUnits R v).symm.surjective.comp
    ((DedekindBoundary.heightOneTameHom_surjective R F v).comp
      (algebraicK2FieldAddEquivMilnor F).surjective)

/-- For every `z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)`, `algebraicK2LocalTameHom R F
v z` is nonzero
at only finitely many height-one primes `v` (`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem finite_support_algebraicK2LocalTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    {v : HeightOneSpectrum R | algebraicK2LocalTameHom R F v z ≠ 0}.Finite := by
  refine (DedekindBoundary.finite_support_heightOneTameHom R F
    (algebraicK2FieldAddEquivMilnor F z)).subset fun v hv h0 ↦ hv ?_
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom, h0, map_zero]

/-- Global Quillen–Bass–Tate tame boundary homomorphism
$\bigoplus_v \partial_v : \mathrm{Additive}(K_2(F)) \to \bigoplus_v
\mathrm{Additive}((R / \mathfrak{p}_v)^\times)$ (`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2GlobalTameBoundary (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+
      ⨁ v : HeightOneSpectrum R, Additive (R ⧸ v.asIdeal)ˣ :=
  DedekindBoundary.directSumOfFiniteSupport
    (HeightOneSpectrum R)
    (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))
    (fun v ↦ Additive (R ⧸ v.asIdeal)ˣ)
    (algebraicK2LocalTameHom R F)
    (finite_support_algebraicK2LocalTameHom R F)

/-- Coordinate evaluation of `algebraicK2GlobalTameBoundary` at `v`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
@[scoped simp]
theorem algebraicK2GlobalTameBoundary_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) (v : HeightOneSpectrum R) :
    algebraicK2GlobalTameBoundary R F z v = algebraicK2LocalTameHom R F v z :=
  DedekindBoundary.directSumOfFiniteSupport_apply _ _ _ _ _ z v

/-- $S$-restricted tame boundary homomorphism outside a set `S` of height-one primes
(`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2STameBoundary (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+
      ⨁ v : {v : HeightOneSpectrum R // v ∉ S}, Additive (R ⧸ v.1.asIdeal)ˣ :=
  DedekindBoundary.directSumOfFiniteSupport
    {v : HeightOneSpectrum R // v ∉ S}
    (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))
    (fun v ↦ Additive (R ⧸ v.1.asIdeal)ˣ)
    (fun v ↦ algebraicK2LocalTameHom R F v.1)
    (fun z ↦ (finite_support_algebraicK2LocalTameHom R F z).preimage
      (fun _ _ _ _ h ↦ Subtype.ext h))

/-- Coordinate evaluation of `algebraicK2STameBoundary` outside `S`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
@[scoped simp]
theorem algebraicK2STameBoundary_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))
    (v : {v : HeightOneSpectrum R // v ∉ S}) :
    algebraicK2STameBoundary R F S z v = algebraicK2LocalTameHom R F v.1 z :=
  DedekindBoundary.directSumOfFiniteSupport_apply
    {v : HeightOneSpectrum R // v ∉ S}
    (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))
    (fun v ↦ Additive (R ⧸ v.1.asIdeal)ˣ)
    (fun v ↦ algebraicK2LocalTameHom R F v.1)
    _ z v

/-- The integral tame kernel $K_2^{\mathrm{tame}}(R) := \ker(\bigoplus_v \partial_v)$ inside
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` (`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2TameKernel (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] :
    AddSubgroup (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
  (algebraicK2GlobalTameBoundary R F).ker

/-- The $S$-integral tame kernel $K_2^{\mathrm{tame}}(R_S) := \ker(\bigoplus_{v \notin S}
\partial_v)$ inside `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)`
(`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2STameKernel (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    AddSubgroup (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
  (algebraicK2STameBoundary R F S).ker

/-- Placewise membership criterion for `algebraicK2TameKernel R F`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem mem_algebraicK2TameKernel_iff {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)} :
    z ∈ algebraicK2TameKernel R F ↔
      ∀ v : HeightOneSpectrum R, algebraicK2LocalTameHom R F v z = 0 := by
  rw [algebraicK2TameKernel, AddMonoidHom.mem_ker, DirectSum.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [algebraicK2GlobalTameBoundary_apply, DirectSum.zero_apply]

/-- Placewise membership criterion for `algebraicK2STameKernel R F S`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem mem_algebraicK2STameKernel_iff {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {S : Set (HeightOneSpectrum R)} {z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)} :
    z ∈ algebraicK2STameKernel R F S ↔
      ∀ v : HeightOneSpectrum R, v ∉ S → algebraicK2LocalTameHom R F v z = 0 := by
  rw [algebraicK2STameKernel, AddMonoidHom.mem_ker, DirectSum.ext_iff]
  constructor
  · intro h v hv
    simpa [algebraicK2STameBoundary_apply] using h ⟨v, hv⟩
  · rintro h ⟨v, hv⟩
    simpa [algebraicK2STameBoundary_apply] using h v hv

/-- At `S = ∅`, `algebraicK2STameKernel R F ∅` coincides with `algebraicK2TameKernel R F`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
@[scoped simp]
theorem algebraicK2STameKernel_empty (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] :
    algebraicK2STameKernel R F ∅ = algebraicK2TameKernel R F := by
  ext z
  simp [mem_algebraicK2STameKernel_iff, mem_algebraicK2TameKernel_iff]

/-- Monotonicity of `algebraicK2STameKernel R F S` in `S`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem algebraicK2STameKernel_mono (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) :
    algebraicK2STameKernel R F S ≤ algebraicK2STameKernel R F T := fun _ hz ↦
  (mem_algebraicK2STameKernel_iff.mpr fun v hvT ↦
    mem_algebraicK2STameKernel_iff.mp hz v fun hvS ↦ hvT (hST hvS))

/-- Inclusion of `algebraicK2TameKernel R F` in `algebraicK2STameKernel R F S`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem algebraicK2TameKernel_le_sTameKernel (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    algebraicK2TameKernel R F ≤ algebraicK2STameKernel R F S := by
  rw [← algebraicK2STameKernel_empty R F]
  exact algebraicK2STameKernel_mono R F (Set.empty_subset S)

/-- Canonical Matsumoto additive equivalence between `algebraicK2STameKernel R F S` and
`DedekindBoundary.tameKernel R F S` (`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2STameKernelEquivMilnor (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    algebraicK2STameKernel R F S ≃+ DedekindBoundary.tameKernel R F S where
  toFun z := ⟨algebraicK2FieldAddEquivMilnor F z.1, by
    rw [DedekindBoundary.mem_tameKernel_iff R F]
    intro v hv
    have hz := mem_algebraicK2STameKernel_iff.mp z.2 v hv
    rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom] at hz
    exact (quotientUnitsEquivDvrResidueUnits R v).symm.injective (hz.trans (map_zero _).symm)⟩
  invFun w := ⟨(algebraicK2FieldAddEquivMilnor F).symm w.1, by
    rw [mem_algebraicK2STameKernel_iff]
    intro v hv
    rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom, AddEquiv.apply_symm_apply,
      (DedekindBoundary.mem_tameKernel_iff R F).mp w.2 v hv, map_zero]⟩
  left_inv z := Subtype.ext ((algebraicK2FieldAddEquivMilnor F).symm_apply_apply z.1)
  right_inv w := Subtype.ext ((algebraicK2FieldAddEquivMilnor F).apply_symm_apply w.1)
  map_add' x y := Subtype.ext (map_add (algebraicK2FieldAddEquivMilnor F) x.1 y.1)

/-- Canonical Matsumoto additive equivalence between `algebraicK2TameKernel R F` and
`DedekindBoundary.integralTameKernel R F` (`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2TameKernelEquivMilnor (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] :
    algebraicK2TameKernel R F ≃+ DedekindBoundary.integralTameKernel R F :=
  (AddEquiv.addSubgroupCongr (algebraicK2STameKernel_empty R F).symm).trans
    ((algebraicK2STameKernelEquivMilnor R F ∅).trans
      (AddEquiv.addSubgroupCongr (DedekindBoundary.tameKernel_empty_eq_integralTameKernel R F)))

/-- Relative tame localization boundary on `algebraicK2STameKernel R F T` along `T \ S`
(`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2RelTameBoundary (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S T : Set (HeightOneSpectrum R)) :
    algebraicK2STameKernel R F T →+
      ⨁ v : {v : HeightOneSpectrum R // v ∈ T \ S}, Additive (R ⧸ v.1.asIdeal)ˣ :=
  DedekindBoundary.directSumOfFiniteSupport
    {v : HeightOneSpectrum R // v ∈ T \ S}
    (algebraicK2STameKernel R F T)
    (fun v ↦ Additive (R ⧸ v.1.asIdeal)ˣ)
    (fun v ↦ (algebraicK2LocalTameHom R F v.1).comp (algebraicK2STameKernel R F T).subtype)
    (fun z ↦ (finite_support_algebraicK2LocalTameHom R F z.1).preimage
      (fun _ _ _ _ h ↦ Subtype.ext h))

/-- Coordinate evaluation of `algebraicK2RelTameBoundary`
(`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
@[scoped simp]
theorem algebraicK2RelTameBoundary_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S T : Set (HeightOneSpectrum R)) (z : algebraicK2STameKernel R F T)
    (v : {v : HeightOneSpectrum R // v ∈ T \ S}) :
    algebraicK2RelTameBoundary R F S T z v = algebraicK2LocalTameHom R F v.1 z.1 :=
  DedekindBoundary.directSumOfFiniteSupport_apply
    {v : HeightOneSpectrum R // v ∈ T \ S}
    (algebraicK2STameKernel R F T)
    (fun v ↦ Additive (R ⧸ v.1.asIdeal)ˣ)
    (fun v ↦ (algebraicK2LocalTameHom R F v.1).comp (algebraicK2STameKernel R F T).subtype)
    _ z v

/-- **Exactness of Relative Tame Localization on `PaperLib.Algebra.KTheory.AlgebraicK2`**: for $S
\subseteq T$,
$\mathrm{im}(K_2^{\mathrm{tame}}(R_S) \hookrightarrow K_2^{\mathrm{tame}}(R_T)) =
\ker(\bigoplus_{v \in T \setminus S} \partial_v)$ (`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem exact_inclusion_algebraicK2RelTameBoundary (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) :
    Function.Exact
      (AddSubgroup.inclusion (algebraicK2STameKernel_mono R F hST))
      (algebraicK2RelTameBoundary R F S T) := by
  intro z
  rw [DirectSum.ext_iff]
  constructor
  · intro hz
    have hmemS : z.1 ∈ algebraicK2STameKernel R F S := by
      rw [mem_algebraicK2STameKernel_iff]
      intro v hvS
      by_cases hvT : v ∈ T
      · simpa [algebraicK2RelTameBoundary_apply] using hz ⟨v, hvT, hvS⟩
      · exact mem_algebraicK2STameKernel_iff.mp z.2 v hvT
    exact ⟨⟨z.1, hmemS⟩, rfl⟩
  · rintro ⟨x, rfl⟩ ⟨v, _, hvS⟩
    simpa [algebraicK2RelTameBoundary_apply] using mem_algebraicK2STameKernel_iff.mp x.2 v hvS

/-- Additive localization homomorphism $K_2(R) \to K_2(F)$ induced by `algebraMap R F`
(`\label{def:qcs-tkl-tame-boundary}`). -/
@[expose]
def algebraicK2IntegralMap (R : Type u) [CommRing R]
    (F : Type v) [Field F] [Algebra R F] :
    Additive (AlgebraicK2 R) →+ Additive (AlgebraicK2 F) :=
  MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap R F))

/-- Every integral Steinberg symbol lifted along `algebraicK2IntegralMap R F` lies in
`algebraicK2TameKernel R F` (`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem algebraicK2IntegralMap_milnorSym_mem_tameKernel (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (u w : Rˣ) :
    algebraicK2IntegralMap R F (Additive.ofMul (Algebra.KTheory.milnorSym u w)) ∈
      algebraicK2TameKernel R F := by
  change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap R F)
    (Algebra.KTheory.milnorSym u w)) ∈ algebraicK2TameKernel R F
  rw [milnorSym_eq_steinbergSymbolBridge, SteinbergSymbolBridge.map_steinbergK2Symbol,
    ← milnorSym_eq_steinbergSymbolBridge, mem_algebraicK2TameKernel_iff]
  intro v
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom, algebraicK2FieldAddEquivMilnor_milnorSym,
    DedekindBoundary.heightOneTameHom_algebraMap_units R F v u w, map_zero]

/-- Every $S$-unit Steinberg symbol `milnorSym (u : Fˣ) (w : Fˣ)` lies in
`algebraicK2STameKernel R F S` (`\label{thm:qcs-tkl-tame-boundary-exact}`). -/
theorem sUnit_milnorSym_mem_algebraicK2STameKernel (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (u w : S.unit F) :
    Additive.ofMul (Algebra.KTheory.milnorSym (u : Fˣ) (w : Fˣ)) ∈
      algebraicK2STameKernel R F S := by
  rw [mem_algebraicK2STameKernel_iff]
  intro v hv
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom, algebraicK2FieldAddEquivMilnor_milnorSym,
    DedekindBoundary.heightOneTameHom_eq_zero_of_mem_unit R F u.2 w.2 hv, map_zero]

end MatsumotoAndTameBoundary

/-! ### 2. Dedekind Divisor–Class Group Tail and Hermite–Minkowski $S$-Unit Filtration -/

section DivisorClassGroupAndFiltration

/-- Principal divisor homomorphism $\mathrm{div}_R : \mathrm{Additive}((\mathrm{Frac}\,R)^\times)
\to (\mathrm{HeightOneSpectrum}\,R \to_0 \mathbb{Z})$ of a Dedekind domain $R$
(`\label{def:qcs-tkl-divisor-class}`). -/
@[expose]
def unitDivisorHom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Additive (FractionRing R)ˣ →+ (HeightOneSpectrum R →₀ ℤ) :=
  (FractionalIdeal.unitsMulEquivSubmodule.trans
      (DedekindResidue.fractionalIdealUnitsEquivDivisor R)).toAdditive.toAddMonoidHom.comp
    (MonoidHom.toAdditive (toPrincipalIdeal R (FractionRing R)))

/-- Coordinate evaluation of `unitDivisorHom R` at a height-one prime `v` via
`FractionalIdeal.count` (`\label{thm:qcs-tkl-divisor-class-exact}`). -/
@[scoped simp]
theorem unitDivisorHom_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (u : (FractionRing R)ˣ) (v : HeightOneSpectrum R) :
    unitDivisorHom R (Additive.ofMul u) v =
      FractionalIdeal.count (FractionRing R) v
        (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R)) := by
  change Multiplicative.toAdd
    (DedekindResidue.fractionalIdealUnitsEquivDivisor R
      (FractionalIdeal.unitsMulEquivSubmodule (toPrincipalIdeal R (FractionRing R) u))) v = _
  rw [DedekindResidue.toAdd_fractionalIdealUnitsEquivDivisor_apply, MulEquiv.symm_apply_apply,
    coe_toPrincipalIdeal]

/-- Divisor-to-class-group homomorphism $(\mathrm{HeightOneSpectrum}\,R \to_0 \mathbb{Z}) \to
\mathrm{Additive}(\mathrm{ClassGroup}\,R)$, induced by unique prime-ideal factorization modulo
principal fractional ideals (`\label{def:qcs-tkl-divisor-class}`). -/
@[expose]
def divisorToClassGroupHom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    (HeightOneSpectrum R →₀ ℤ) →+ Additive (ClassGroup R) :=
  (MonoidHom.toAdditive (QuotientGroup.mk' (toPrincipalIdeal R (FractionRing R)).range)).comp
    (FractionalIdeal.unitsMulEquivSubmodule.trans
      (DedekindResidue.fractionalIdealUnitsEquivDivisor R)).symm.toAdditive.toAddMonoidHom

/-- **Exactness and Surjectivity of the Dedekind Divisor–Class Group Localization Tail**:
$R^\times \to (\mathrm{Frac}\,R)^\times \xrightarrow{\mathrm{div}_R} (\mathrm{Spec}^{(1)}(R)
\to_0 \mathbb{Z}) \to \mathrm{Cl}(R) \to 0$ is exact at $(\mathrm{Frac}\,R)^\times$, exact at
$(\mathrm{Spec}^{(1)}(R) \to_0 \mathbb{Z})$, and surjective onto $\mathrm{Cl}(R)$
(`\label{thm:qcs-tkl-divisor-class-exact}`). -/
theorem exact_and_surjective_divisorToClassGroupHom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Function.Exact
      (MonoidHom.toAdditive (Units.map (algebraMap R (FractionRing R)).toMonoidHom))
      (unitDivisorHom R) ∧
    Function.Exact (unitDivisorHom R) (divisorToClassGroupHom R) ∧
    Function.Surjective (divisorToClassGroupHom R) := by
  let eDiv : (FractionalIdeal R⁰ (FractionRing R))ˣ ≃*
      Multiplicative (HeightOneSpectrum R →₀ ℤ) :=
    FractionalIdeal.unitsMulEquivSubmodule.trans
      (DedekindResidue.fractionalIdealUnitsEquivDivisor R)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    let u : (FractionRing R)ˣ := Additive.toMul x
    have hker : unitDivisorHom R x = 0 ↔ toPrincipalIdeal R (FractionRing R) u = 1 := by
      change Multiplicative.toAdd (eDiv (toPrincipalIdeal R (FractionRing R) u)) = 0 ↔ _
      rw [toAdd_eq_zero, map_eq_one_iff _ (MulEquiv.injective _)]
    rw [hker]
    constructor
    · intro hu
      have hspan : FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) = 1 :=
        (toPrincipalIdeal_eq_iff.mp hu).trans Units.val_one
      have hu_inv : toPrincipalIdeal R (FractionRing R) u⁻¹ = 1 := by
        rw [map_inv, hu, inv_one]
      have hspan_inv : FractionalIdeal.spanSingleton R⁰ (↑u⁻¹ : FractionRing R) = 1 :=
        (toPrincipalIdeal_eq_iff.mp hu_inv).trans Units.val_one
      have hmem1 : (u : FractionRing R) ∈ (1 : FractionalIdeal R⁰ (FractionRing R)) := by
        rw [← hspan]
        exact FractionalIdeal.mem_spanSingleton_self R⁰ (u : FractionRing R)
      have hmem2 : (↑u⁻¹ : FractionRing R) ∈ (1 : FractionalIdeal R⁰ (FractionRing R)) := by
        rw [← hspan_inv]
        exact FractionalIdeal.mem_spanSingleton_self R⁰ (↑u⁻¹ : FractionRing R)
      rw [FractionalIdeal.mem_one_iff] at hmem1 hmem2
      obtain ⟨r, hr⟩ := hmem1
      obtain ⟨s, hs⟩ := hmem2
      have hrs : r * s = 1 := by
        apply IsFractionRing.injective R (FractionRing R)
        rw [map_mul, map_one, hr, hs, u.mul_inv]
      have hsr : s * r = 1 := by rw [mul_comm, hrs]
      refine ⟨Additive.ofMul ⟨r, s, hrs, hsr⟩, ?_⟩
      apply Additive.toMul.injective
      exact Units.ext hr
    · rintro ⟨w, hw⟩
      let w' : Rˣ := Additive.toMul w
      have hu_eq : Units.map (algebraMap R (FractionRing R)).toMonoidHom w' = u :=
        congrArg Additive.toMul hw
      rw [← hu_eq, toPrincipalIdeal_eq_iff, Units.val_one]
      apply FractionalIdeal.coeToSubmodule_injective
      dsimp only
      rw [FractionalIdeal.coeToSubmodule_spanSingleton, FractionalIdeal.coeToSubmodule_one]
      ext k
      rw [Submodule.mem_span_singleton, Submodule.mem_one]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c * (w' : R), ?_⟩
        rw [map_mul, Algebra.smul_def]
        rfl
      · rintro ⟨c, rfl⟩
        refine ⟨c * (↑w'⁻¹ : R), ?_⟩
        have hcoe : ((Units.map (algebraMap R (FractionRing R)).toMonoidHom w' :
            (FractionRing R)ˣ) : FractionRing R) = algebraMap R (FractionRing R) (w' : R) := rfl
        rw [Algebra.smul_def, hcoe, map_mul, mul_assoc, ← map_mul, w'.inv_mul, map_one, mul_one]
  · intro d
    have hker : divisorToClassGroupHom R d = 0 ↔
        eDiv.symm (Multiplicative.ofAdd d) ∈ (toPrincipalIdeal R (FractionRing R)).range := by
      change Additive.ofMul
        (QuotientGroup.mk' (toPrincipalIdeal R (FractionRing R)).range
          (eDiv.symm (Multiplicative.ofAdd d))) = 0 ↔ _
      rw [ofMul_eq_zero, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    rw [hker, MonoidHom.mem_range]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, ?_⟩
      change Multiplicative.toAdd (eDiv (toPrincipalIdeal R (FractionRing R) u)) = d
      rw [hu, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    · rintro ⟨x, rfl⟩
      refine ⟨Additive.toMul x, ?_⟩
      change toPrincipalIdeal R (FractionRing R) (Additive.toMul x) =
        eDiv.symm (Multiplicative.ofAdd
          (Multiplicative.toAdd (eDiv (toPrincipalIdeal R (FractionRing R) (Additive.toMul x)))))
      rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
  · intro c
    obtain ⟨I, hI⟩ := QuotientGroup.mk'_surjective
      (toPrincipalIdeal R (FractionRing R)).range (Additive.toMul c)
    refine ⟨Multiplicative.toAdd (eDiv I), ?_⟩
    apply Additive.toMul.injective
    change QuotientGroup.mk' (toPrincipalIdeal R (FractionRing R)).range
      (eDiv.symm (Multiplicative.ofAdd (Multiplicative.toAdd (eDiv I)))) = Additive.toMul c
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
    exact hI

/-- **Hermite–Minkowski Finite Prime Trivialization of the $S$-Class Group**: for every number
field `F`, there exists a finite set `S` of height-one primes of `𝓞 F` such that the $S$-class
group `KummerRamification.sClassGroup (𝓞 F) S` is trivial (`\label{thm:qcs-tkl-filtration-fg}`). -/
theorem exists_finset_sClassGroup_subsingleton (F : Type u) [Field F] [NumberField F] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      Subsingleton (KummerRamification.sClassGroup (𝓞 F) (S : Set (HeightOneSpectrum (𝓞 F)))) := by
  classical
  obtain ⟨T, hT, hgen⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 F)
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hT.toFinset
  have hcoe : (S : Set (HeightOneSpectrum (𝓞 F))) = T := Set.Finite.coe_toFinset hT
  have hsub : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    (IsDedekindDomain.subsingleton_integer_classGroup_iff F
      (S : Set (HeightOneSpectrum (𝓞 F)))).mpr (hcoe.symm ▸ hgen)
  exact ⟨S, @Equiv.subsingleton _ _
    (KummerRamification.sClassGroupEquivIntegerClassGroup (𝓞 F) F
      (S : Set (HeightOneSpectrum (𝓞 F)))).symm.toEquiv hsub⟩

/-- The subgroup of `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` generated by Steinberg
symbols of $S$-units
for a finite prime set `S` of a number field `F` (`\label{def:qcs-tkl-filtration}`). -/
@[expose]
def algebraicK2SUnitSubgroup (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    AddSubgroup (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
  (NormFiltration.sUnitSymbolSubgroup F S).comap
    (algebraicK2FieldAddEquivMilnor F).toAddMonoidHom

/-- The $M$-th Hermite–Minkowski norm-filtration stage on `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)`
(`\label{def:qcs-tkl-filtration}`). -/
@[expose]
def algebraicK2NormFiltration (F : Type u) [Field F] [NumberField F] (M : ℕ) :
    AddSubgroup (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
  (NormFiltration.nfNormFiltration F M).comap
    (algebraicK2FieldAddEquivMilnor F).toAddMonoidHom

/-- Every $S$-unit symbol subgroup `algebraicK2SUnitSubgroup F S` is finitely generated
(`\label{thm:qcs-tkl-filtration-fg}`). -/
theorem fg_algebraicK2SUnitSubgroup (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    AddGroup.FG (algebraicK2SUnitSubgroup F S) := by
  have hfg : AddGroup.FG (NormFiltration.sUnitSymbolSubgroup F S) :=
    NormFiltration.fg_sUnitSymbolSubgroup F S
  let e : algebraicK2SUnitSubgroup F S ≃+ NormFiltration.sUnitSymbolSubgroup F S :=
    { toFun := fun x ↦ ⟨algebraicK2FieldAddEquivMilnor F x.1, x.2⟩
      invFun := fun y ↦ ⟨(algebraicK2FieldAddEquivMilnor F).symm y.1, by
        change algebraicK2FieldAddEquivMilnor F ((algebraicK2FieldAddEquivMilnor F).symm y.1) ∈
          NormFiltration.sUnitSymbolSubgroup F S
        rw [AddEquiv.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext ((algebraicK2FieldAddEquivMilnor F).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((algebraicK2FieldAddEquivMilnor F).apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (algebraicK2FieldAddEquivMilnor F) x.1 y.1) }
  exact @AddGroup.fg_of_surjective _ _ _ _ hfg e.symm.toAddMonoidHom e.symm.surjective

/-- Every Hermite–Minkowski norm-filtration stage `algebraicK2NormFiltration F M` is finitely
generated (`\label{thm:qcs-tkl-filtration-fg}`). -/
theorem fg_algebraicK2NormFiltration (F : Type u) [Field F] [NumberField F] (M : ℕ) :
    AddGroup.FG (algebraicK2NormFiltration F M) := by
  have hfg : AddGroup.FG (NormFiltration.nfNormFiltration F M) :=
    TameKernelFinite.fg_of_le_nfNormFiltration (le_refl _)
  let e : algebraicK2NormFiltration F M ≃+ NormFiltration.nfNormFiltration F M :=
    { toFun := fun x ↦ ⟨algebraicK2FieldAddEquivMilnor F x.1, x.2⟩
      invFun := fun y ↦ ⟨(algebraicK2FieldAddEquivMilnor F).symm y.1, by
        change algebraicK2FieldAddEquivMilnor F ((algebraicK2FieldAddEquivMilnor F).symm y.1) ∈
          NormFiltration.nfNormFiltration F M
        rw [AddEquiv.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext ((algebraicK2FieldAddEquivMilnor F).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((algebraicK2FieldAddEquivMilnor F).apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (algebraicK2FieldAddEquivMilnor F) x.1 y.1) }
  exact @AddGroup.fg_of_surjective _ _ _ _ hfg e.symm.toAddMonoidHom e.symm.surjective

/-- The ascending Hermite–Minkowski norm filtration exhausts `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)`
(`\label{thm:qcs-tkl-filtration-fg}`). -/
theorem iSup_algebraicK2NormFiltration_eq_top (F : Type u) [Field F] [NumberField F] :
    (⨆ M : ℕ, algebraicK2NormFiltration F M) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨M, hM⟩ := TameKernelSequence.exists_mem_nfNormFiltration F
    (algebraicK2FieldAddEquivMilnor F z)
  exact AddSubgroup.mem_iSup_of_mem M hM

/-- Every filtration stage `algebraicK2NormFiltration F M` lies inside `algebraicK2STameKernel` for
a finite prime set `S` (`\label{thm:qcs-tkl-filtration-fg}`). -/
theorem exists_finset_algebraicK2NormFiltration_le_sTameKernel (F : Type u) [Field F]
    [NumberField F] (M : ℕ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      algebraicK2NormFiltration F M ≤
        algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F))) := by
  obtain ⟨S, hS⟩ := TameKernelSequence.exists_finset_nfNormFiltration_le_tameKernel F M
  refine ⟨S, fun z hz ↦ ?_⟩
  have hmem : algebraicK2FieldAddEquivMilnor F z ∈
      DedekindBoundary.tameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F))) := hS hz
  rw [mem_algebraicK2STameKernel_iff]
  intro v hv
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
    (DedekindBoundary.mem_tameKernel_iff (𝓞 F) F).mp hmem v hv, map_zero]

/-- **Finite-Set Invariance of Finite Generation and Finiteness**: for every number field `F` and
finite prime set `S`, `algebraicK2STameKernel (𝓞 F) F S` is finitely generated (resp. finite) if
and only if `algebraicK2TameKernel (𝓞 F) F` is (`\label{thm:qcs-tkl-filtration-fg}`). -/
theorem fg_and_finite_algebraicK2STameKernel_iff (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (AddGroup.FG (algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) ↔
      AddGroup.FG (algebraicK2TameKernel (𝓞 F) F)) ∧
    (Finite (algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) ↔
      Finite (algebraicK2TameKernel (𝓞 F) F)) := by
  let eS := algebraicK2STameKernelEquivMilnor (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))
  let e0 := algebraicK2TameKernelEquivMilnor (𝓞 F) F
  have hfgS : AddGroup.FG (algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) ↔
      AddGroup.FG (DedekindBoundary.tameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) :=
    ⟨fun h ↦ @AddGroup.fg_of_surjective _ _ _ _ h eS.toAddMonoidHom eS.surjective,
     fun h ↦ @AddGroup.fg_of_surjective _ _ _ _ h eS.symm.toAddMonoidHom eS.symm.surjective⟩
  have hfg0 : AddGroup.FG (algebraicK2TameKernel (𝓞 F) F) ↔
      AddGroup.FG (DedekindBoundary.integralTameKernel (𝓞 F) F) :=
    ⟨fun h ↦ @AddGroup.fg_of_surjective _ _ _ _ h e0.toAddMonoidHom e0.surjective,
     fun h ↦ @AddGroup.fg_of_surjective _ _ _ _ h e0.symm.toAddMonoidHom e0.symm.surjective⟩
  refine ⟨hfgS.trans
      ((TameKernelFinite.fg_numberField_tameKernel_iff_integral (F := F) S).trans hfg0.symm),
    eS.toEquiv.finite_iff.trans
      ((TameKernelFinite.finite_numberField_tameKernel_iff_integral (F := F) S).trans
        e0.toEquiv.finite_iff.symm)⟩

end DivisorClassGroupAndFiltration

/-! ### 3. Residue Torsionness and Vanishing of Higher Rational Rank -/

section RationalRankVanishing

/-- For every number field `F`, the global residue unit direct sum
$\bigoplus_v \mathrm{Additive}((\mathcal{O}_F / \mathfrak{p}_v)^\times)$ is a $\mathbb{Z}$-torsion
group (`\label{thm:qcs-tkl-rational-rank}`). -/
theorem isTorsion_directSum_residueUnits (F : Type u) [Field F] [NumberField F] :
    Module.IsTorsion ℤ (⨁ v : HeightOneSpectrum (𝓞 F), Additive (𝓞 F ⧸ v.asIdeal)ˣ) := by
  classical
  rw [← DedekindRank.subsingleton_ratTensor_iff_isTorsion]
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  refine TensorProduct.inductionOn t (fun q w ↦ ?_) (fun s₁ s₂ hs₁ hs₂ ↦ ?_)
  · induction w using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero]
    | of v x =>
      let f : Additive (𝓞 F ⧸ v.asIdeal)ˣ →+
          ⨁ v : HeightOneSpectrum (𝓞 F), Additive (𝓞 F ⧸ v.asIdeal)ˣ :=
        DirectSum.of (fun v ↦ Additive (𝓞 F ⧸ v.asIdeal)ˣ) v
      have hfinDvr : Finite (Additive (IsLocalRing.ResidueField
          (Localization.AtPrime v.asIdeal))ˣ) :=
        MinkowskiReduction.finite_additive_units_residueField F v
      have hfinU : Finite (Additive (𝓞 F ⧸ v.asIdeal)ˣ) :=
        (quotientUnitsEquivDvrResidueUnits (𝓞 F) v).toEquiv.finite_iff.mpr hfinDvr
      have hsub : Subsingleton (TensorProduct ℤ ℚ (Additive (𝓞 F ⧸ v.asIdeal)ˣ)) :=
        @DedekindRank.subsingleton_ratTensor_of_finite _ _ hfinU
      change LinearMap.lTensor ℚ f.toIntLinearMap (q ⊗ₜ[ℤ] x) = 0
      rw [@Subsingleton.elim _ hsub (q ⊗ₜ[ℤ] x) 0, map_zero]
    | add a b ha hb => rw [TensorProduct.tmul_add, ha, hb, add_zero]
  · rw [hs₁, hs₂, add_zero]

/-- Every element of `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` over a number field `F`
has a positive
integer multiple lying in `algebraicK2TameKernel (𝓞 F) F` (`\label{thm:qcs-tkl-rational-rank}`). -/
theorem exists_pos_nsmul_mem_algebraicK2TameKernel (F : Type u) [Field F] [NumberField F]
    (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    ∃ n : ℕ, 0 < n ∧ n • z ∈ algebraicK2TameKernel (𝓞 F) F := by
  have htors := isTorsion_directSum_residueUnits F
  obtain ⟨m, hm⟩ := @htors (algebraicK2GlobalTameBoundary (𝓞 F) F z)
  have hm0 : (m : ℤ) ≠ 0 := nonZeroDivisors.ne_zero m.2
  have hpos : 0 < (m : ℤ).natAbs := Int.natAbs_pos.mpr hm0
  refine ⟨(m : ℤ).natAbs, hpos, ?_⟩
  rw [algebraicK2TameKernel, AddMonoidHom.mem_ker, map_nsmul]
  have hzsmul : (m : ℤ) • algebraicK2GlobalTameBoundary (𝓞 F) F z = 0 := hm
  rcases Int.natAbs_eq (m : ℤ) with hEq | hEq
  · rw [← natCast_zsmul, ← hEq]
    exact hzsmul
  · have hneg : ((m : ℤ).natAbs : ℤ) = -(m : ℤ) := by omega
    rw [← natCast_zsmul, hneg, neg_zsmul, hzsmul, neg_zero]

/-- The quotient `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ⧸ algebraicK2TameKernel (𝓞 F)
F` over any
number field `F` is a $\mathbb{Z}$-torsion group (`\label{thm:qcs-tkl-rational-rank}`). -/
theorem isTorsion_quotient_algebraicK2TameKernel (F : Type u) [Field F] [NumberField F] :
    Module.IsTorsion ℤ (Additive (AlgebraicK2 F) ⧸ algebraicK2TameKernel (𝓞 F) F) := by
  intro q
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨n, hn_pos, hnz⟩ := exists_pos_nsmul_mem_algebraicK2TameKernel F z
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn_pos.ne')⟩, ?_⟩
  change (n : ℤ) • (QuotientAddGroup.mk z :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ⧸ algebraicK2TameKernel (𝓞 F) F) = 0
  rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact hnz

/-- Exactness of `H.subtype` and `QuotientAddGroup.mk' H` for any additive subgroup `H`
(`\label{thm:qcs-tkl-rational-rank}`). -/
theorem exact_subtype_quotientMk {A : Type u} [AddCommGroup A] (H : AddSubgroup A) :
    Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
  intro x
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- **Canonical Rational Localization Isomorphism** ($K_2^{\mathrm{tame}}(\mathcal{O}_F) \to
K_2(F)$): over any number field `F`, the inclusion `algebraicK2TameKernel (𝓞 F) F ↪ Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)` becomes a $\mathbb{Q}$-linear isomorphism after tensoring
with $\mathbb{Q}$
(`\label{def:qcs-tkl-rat-tensor}`). -/
@[expose]
def ratTensorAlgebraicK2TameKernelEquiv (F : Type u) [Field F] [NumberField F] :
    TensorProduct ℤ ℚ (algebraicK2TameKernel (𝓞 F) F) ≃ₗ[ℚ]
      TensorProduct ℤ ℚ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) := by
  let incl := (algebraicK2TameKernel (𝓞 F) F).subtype
  let proj := QuotientAddGroup.mk' (algebraicK2TameKernel (𝓞 F) F)
  have hinj : Function.Injective (DedekindRank.ratTensorMap incl) :=
    DedekindRank.ratTensorMap_injective (AddSubgroup.subtype_injective _)
  have hexact : Function.Exact (DedekindRank.ratTensorMap incl) (DedekindRank.ratTensorMap proj) :=
    DedekindRank.ratTensorMap_exact (exact_subtype_quotientMk (algebraicK2TameKernel (𝓞 F) F))
  have hsub : Subsingleton
      (TensorProduct ℤ ℚ (Additive (AlgebraicK2 F) ⧸ algebraicK2TameKernel (𝓞 F) F)) :=
    (DedekindRank.subsingleton_ratTensor_iff_isTorsion _).mpr
      (isTorsion_quotient_algebraicK2TameKernel F)
  have hsurj : Function.Surjective (DedekindRank.ratTensorMap incl) := fun y ↦
    (hexact y).mp (@Subsingleton.elim _ hsub _ _)
  exact LinearEquiv.ofBijective (DedekindRank.ratTensorMap incl) ⟨hinj, hsurj⟩

/-- **Canonical Rational $S$-Localization Isomorphism**: for every number field `F` and finite
prime set `S`, `algebraicK2TameKernel (𝓞 F) F ↪ algebraicK2STameKernel (𝓞 F) F S` becomes a
$\mathbb{Q}$-linear isomorphism after tensoring with $\mathbb{Q}$
(`\label{def:qcs-tkl-rat-tensor}`). -/
@[expose]
def ratTensorAlgebraicK2STameKernelEquiv (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    TensorProduct ℤ ℚ (algebraicK2TameKernel (𝓞 F) F) ≃ₗ[ℚ]
      TensorProduct ℤ ℚ (algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) := by
  let KS := algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))
  let inclS := KS.subtype
  let projS := QuotientAddGroup.mk' KS
  have hinjS : Function.Injective (DedekindRank.ratTensorMap inclS) :=
    DedekindRank.ratTensorMap_injective (AddSubgroup.subtype_injective _)
  have hexS : Function.Exact (DedekindRank.ratTensorMap inclS) (DedekindRank.ratTensorMap projS) :=
    DedekindRank.ratTensorMap_exact (exact_subtype_quotientMk KS)
  have htorsS : Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ⧸ KS) := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, hn_pos, hnz⟩ := exists_pos_nsmul_mem_algebraicK2TameKernel F z
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn_pos.ne')⟩, ?_⟩
    change (n : ℤ) • (QuotientAddGroup.mk z : Additive (AlgebraicK2 F) ⧸ KS) = 0
    rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact algebraicK2TameKernel_le_sTameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F))) hnz
  have hsubS : Subsingleton (TensorProduct ℤ ℚ (Additive (AlgebraicK2 F) ⧸ KS)) :=
    (DedekindRank.subsingleton_ratTensor_iff_isTorsion _).mpr htorsS
  have hsurjS : Function.Surjective (DedekindRank.ratTensorMap inclS) := fun y ↦
    (hexS y).mp (@Subsingleton.elim _ hsubS _ _)
  exact (ratTensorAlgebraicK2TameKernelEquiv F).trans
    (LinearEquiv.ofBijective (DedekindRank.ratTensorMap inclS) ⟨hinjS, hsurjS⟩).symm

/-- **Rational-Rank Localization Invariance**: for every number field `F` and finite prime set `S`,
`DedekindRank.rationalRank` coincides on `algebraicK2TameKernel (𝓞 F) F`,
`algebraicK2STameKernel (𝓞 F) F S`, and `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)`
(`\label{thm:qcs-tkl-rational-rank}`). -/
theorem rationalRank_algebraicK2TameKernel_eq_field (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    DedekindRank.rationalRank (algebraicK2TameKernel (𝓞 F) F) =
      DedekindRank.rationalRank (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) ∧
    DedekindRank.rationalRank
        (algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) =
      DedekindRank.rationalRank (algebraicK2TameKernel (𝓞 F) F) := by
  simp only [DedekindRank.rationalRank_def]
  exact ⟨(ratTensorAlgebraicK2TameKernelEquiv F).finrank_eq,
    (ratTensorAlgebraicK2STameKernelEquiv F S).symm.finrank_eq⟩

/-- For every number field `F`, `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` is
$\mathbb{Z}$-torsion if and
only if `algebraicK2TameKernel (𝓞 F) F` is $\mathbb{Z}$-torsion
(`\label{thm:qcs-tkl-rational-rank}`). -/
theorem isTorsion_algebraicK2_iff_tameKernel (F : Type u) [Field F] [NumberField F] :
    Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) ↔
      Module.IsTorsion ℤ (algebraicK2TameKernel (𝓞 F) F) := by
  rw [← DedekindRank.subsingleton_ratTensor_iff_isTorsion,
    ← DedekindRank.subsingleton_ratTensor_iff_isTorsion]
  exact (ratTensorAlgebraicK2TameKernelEquiv F).symm.toEquiv.subsingleton_congr


end RationalRankVanishing

/-! ### 4. Unconditional Ground Producers and Function-Field Sharpness -/

section ProducersAndSharpness

/-- Explicit real-Hilbert Steinberg generator $\{-1, -1\} \in K_2^{\mathrm{tame}}(\mathbb{Z})$
inside `algebraicK2TameKernel ℤ ℚ` (`\label{def:qcs-tkl-producers}`). -/
@[expose]
def ratRealSteinbergGenerator : algebraicK2TameKernel ℤ ℚ :=
  ⟨algebraicK2IntegralMap ℤ ℚ (Additive.ofMul (Algebra.KTheory.milnorSym (-1 : ℤˣ) (-1 : ℤˣ))),
    algebraicK2IntegralMap_milnorSym_mem_tameKernel ℤ ℚ (-1 : ℤˣ) (-1 : ℤˣ)⟩

/-- Explicit $3$-integral Steinberg producer $\{2, 3\} \in K_2^{\mathrm{tame}}(\mathbb{Z}[1/3])$
inside `algebraicK2STameKernel ℤ ℚ {intHeightOneThree}` (`\label{def:qcs-tkl-producers}`). -/
@[expose]
def ratTwoThreeSTameProducer :
    algebraicK2STameKernel ℤ ℚ {DedekindBoundary.intHeightOneThree} :=
  (algebraicK2STameKernelEquivMilnor ℤ ℚ {DedekindBoundary.intHeightOneThree}).symm
    ⟨TauCeti.milnorSymbolTwo ℚ (Units.mk0 2 (by norm_num)) (Units.mk0 3 (by norm_num)),
      DedekindBoundary.milnorSymbolTwo_rat_two_three_mem_tameKernel_three⟩

/-- `ratRealSteinbergGenerator` is nonzero of exact additive order `2`, while
`ratTwoThreeSTameProducer` lies outside `algebraicK2TameKernel ℤ ℚ`
(`\label{thm:qcs-tkl-producers}`). -/
theorem ratRealSteinbergGenerator_ne_zero_and_twoThree_notMem :
    ratRealSteinbergGenerator ≠ 0 ∧
      2 • ratRealSteinbergGenerator = 0 ∧
      (ratTwoThreeSTameProducer : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) ∉
        algebraicK2TameKernel ℤ ℚ := by
  have hval : (ratRealSteinbergGenerator : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) =
      Additive.ofMul (Algebra.KTheory.milnorSym (-1 : ℚˣ) (-1 : ℚˣ)) := by
    change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap ℤ ℚ)
      (Algebra.KTheory.milnorSym (-1 : ℤˣ) (-1 : ℤˣ))) = _
    rw [milnorSym_eq_steinbergSymbolBridge, SteinbergSymbolBridge.map_steinbergK2Symbol,
      ← milnorSym_eq_steinbergSymbolBridge]
    have hu : Units.map (algebraMap ℤ ℚ : ℤ →* ℚ) (-1 : ℤˣ) = (-1 : ℚˣ) := by
      ext
      simp
    rw [hu]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hval0 : (ratRealSteinbergGenerator : Additive (AlgebraicK2 ℚ)) = 0 :=
      congrArg Subtype.val h0
    rw [hval] at hval0
    exact Algebra.KTheory.milnorSym_neg_one_rat_ne_one (ofMul_eq_zero.mp hval0)
  · apply Subtype.ext
    change 2 • (ratRealSteinbergGenerator : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) = 0
    rw [hval, ← ofMul_pow, ← Algebra.KTheory.milnorSym_pow_left, neg_one_sq,
      Algebra.KTheory.milnorSym_one_left, ofMul_one]
  · intro hmem
    have hmilnor : algebraicK2FieldAddEquivMilnor ℚ ratTwoThreeSTameProducer.1 ∈
        DedekindBoundary.integralTameKernel ℤ ℚ :=
      ((algebraicK2TameKernelEquivMilnor ℤ ℚ) ⟨ratTwoThreeSTameProducer.1, hmem⟩).2
    have heval : algebraicK2FieldAddEquivMilnor ℚ ratTwoThreeSTameProducer.1 =
        TauCeti.milnorSymbolTwo ℚ (Units.mk0 2 (by norm_num)) (Units.mk0 3 (by norm_num)) :=
      (algebraicK2FieldAddEquivMilnor ℚ).apply_symm_apply _
    rw [heval] at hmilnor
    exact DedekindBoundary.milnorSymbolTwo_rat_two_three_notMem_integralTameKernel hmilnor

/-- Exact orders of `algebraicK2TameKernel` over $\mathbb{Z}$ ($= 2$), `GaussianInt` ($= 1$), and
`EisensteinInt` ($= 1$) (`\label{thm:qcs-tkl-producers}`). -/
theorem natCard_algebraicK2TameKernel_rat_gaussian_eisenstein :
    Nat.card (algebraicK2TameKernel ℤ ℚ) = 2 ∧
      Nat.card (algebraicK2TameKernel GaussianInt (FractionRing GaussianInt)) = 1 ∧
      Nat.card (algebraicK2TameKernel
        EisensteinDivision.EisensteinInt EisensteinDivision.EisensteinFrac) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr (algebraicK2TameKernelEquivMilnor ℤ ℚ).toEquiv,
      TameKernelFinite.card_integralTameKernel_int_rat]
  · rw [Nat.card_congr
      (algebraicK2TameKernelEquivMilnor GaussianInt (FractionRing GaussianInt)).toEquiv,
      TameKernelFinite.card_integralTameKernel_gaussianInt]
  · rw [Nat.card_congr
      (algebraicK2TameKernelEquivMilnor
        EisensteinDivision.EisensteinInt EisensteinDivision.EisensteinFrac).toEquiv,
      TameKernelFinite.card_integralTameKernel_eisensteinInt]

/-- **Unconditional Torsionness and Rational-Rank Vanishing of $K_2(\mathbb{Q})$**:
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)` is $\mathbb{Z}$-torsion with `rationalRank =
0`, even though
`PaperLib.Algebra.KTheory.AlgebraicK2 ℚ` is infinite (`\label{thm:qcs-tkl-producers}`). -/
theorem isTorsion_and_infinite_algebraicK2_rat :
    Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) ∧
      DedekindRank.rationalRank (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) = 0 ∧
      Infinite (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ) := by
  have hfin0 : Finite (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    (algebraicK2TameKernelEquivMilnor (𝓞 ℚ) ℚ).toEquiv.finite_iff.mpr
      TameKernelFinite.finite_integralTameKernel_ringOfIntegers_rat
  have htors0 : Module.IsTorsion ℤ (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    @DedekindRank.isTorsion_of_finite _ _ hfin0
  have htorsQ : Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) :=
    (isTorsion_algebraicK2_iff_tameKernel ℚ).mpr htors0
  have hinfCh : Infinite (MilnorKTheory.MilnorKGroup ℚ 2) := Iwasawa.infinite_milnorK2_rat
  have hinfAdd : Infinite (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) :=
    (algebraicK2FieldAddEquivChromaticMilnor ℚ).toEquiv.infinite_iff.mpr hinfCh
  have hinfK : Infinite (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ) :=
    Additive.toMul.infinite_iff.mp hinfAdd
  exact ⟨htorsQ, DedekindRank.rationalRank_eq_zero_of_isTorsion htorsQ, hinfK⟩

/-- **Transcendental Function-Field Sharpness**: unlike number fields such as $\mathbb{Q}$,
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (RatFunc ℚ))` is neither $\mathbb{Z}$-torsion nor
finitely generated
(`\label{thm:qcs-tkl-sharpness}`). -/
theorem not_isTorsion_and_not_fg_algebraicK2_ratFunc_rat :
    ¬ Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (RatFunc ℚ))) ∧
      ¬ AddGroup.FG (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (RatFunc ℚ))) := by
  refine ⟨?_, ?_⟩
  · intro htors
    let sym0 : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (RatFunc ℚ)) :=
      (algebraicK2FieldAddEquivChromaticMilnor (RatFunc ℚ)).symm (Iwasawa.ratFuncPlaceSymbol 0)
    obtain ⟨m, hm⟩ := @htors sym0
    have hm0 : (m : ℤ) ≠ 0 := nonZeroDivisors.ne_zero m.2
    have hcoord := congrArg (fun x ↦ Iwasawa.ratFuncPlaceCoordHom 0
      (algebraicK2FieldAddEquivChromaticMilnor (RatFunc ℚ) x)) (show (m : ℤ) • sym0 = 0 from hm)
    dsimp only [sym0] at hcoord
    rw [map_zsmul, map_zero, map_zsmul, map_zero, AddEquiv.apply_symm_apply,
      Iwasawa.ratFuncPlaceCoordHom_placeSymbol] at hcoord
    simp only [↓reduceIte, zsmul_eq_mul, mul_one] at hcoord
    exact hm0 hcoord
  · intro hfg
    exact Iwasawa.not_fg_milnorK2_ratFunc_rat
      (@AddGroup.fg_of_surjective _ _ _ _ hfg
        (algebraicK2FieldAddEquivChromaticMilnor (RatFunc ℚ)).toAddMonoidHom
        (algebraicK2FieldAddEquivChromaticMilnor (RatFunc ℚ)).surjective)

end ProducersAndSharpness

end PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
