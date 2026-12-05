module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.PadicGL.AntiDiagSymplectic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.SmoothAdmissible.MatrixCoefficient
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PadicGLPrimitives
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Tensor.External

import PaperLib.RepresentationTheory.SmoothAdmissible.DiscreteBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-!
# Smooth Representation Theory Definitions for `p`-Adic General Linear Groups

Foundational (under standard Lean axioms) definitions and composable API for the smooth
representation theory of
$\mathrm{GL}_r(F)$ over a non-Archimedean local field $F$: complex determinant twists
`nuComplexChar` and `nuTwist`, anti-diagonal `#`-twists `dualizeRep`, two- and three-block
parabolic subgroups with modular characters (`twoBlockModularChar`, `twoBlockModularSqrtUnit`,
`threeBlockParabolic`, `threeBlockLeviProj`, `threeBlockUnipotent`), normalized parabolic
induction (`parabolicInd`) and Jacquet modules (`normJacquet`, `normJacquetThree`) built on
`Representation.smoothParabolicInd` and `Representation.jacquet`, twisted coinvariants
$\pi_{U,\chi}$ (`twistedCoinvariants`, `twistedCoinvariantsHomEquiv`, `twistedCoinvariantsAction`),
$(H, \chi)$-distinction (`HomSpace`, `IsDistinguished`, `IsTrivDistinguished`), Whittaker spaces
and genericity (`genericUnipotentChar`, `WhittakerSpace`, `IsGeneric`), smooth unitarity,
supercuspidality, square-integrability, temperedness, Hilbert completions, the tempered dual
`TemperedDual`, and the Whittaker--Schwartz space `whittakerSchwartzSubmodule`.

## Main declarations

* `PadicGL.nuChar_pos`, `PadicGL.nuChar_antiDiagInvTranspose`, `PadicGL.isOpen_ker_nuChar`,
  `PadicGL.nuComplexChar`, `PadicGL.nuComplexChar_zero`, `PadicGL.nuComplexChar_add`,
  `PadicGL.nuComplexChar_antiDiagInvTranspose`, `PadicGL.isOpen_ker_nuComplexChar`,
  `PadicGL.nuTwist`, `PadicGL.nuTwist_zero`, `PadicGL.nuTwist_nuTwist`,
  `PadicGL.IsSmooth.nuTwist`, `PadicGL.isIrreducible_nuTwist_iff`.
* `PadicGL.dualizeRep`, `PadicGL.dualizeRep_dualizeRep`, `PadicGL.IsSmooth.dualizeRep`,
  `PadicGL.isIrreducible_dualizeRep_iff`.
* `PadicGL.twoBlockModularChar`, `PadicGL.twoBlockModularSqrtUnit`,
  `PadicGL.twoBlockParabolicModularChar`, `PadicGL.extTensor`, `PadicGL.parabolicInd`,
  `PadicGL.isSmooth_parabolicInd`, `PadicGL.normJacquet`.
* `PadicGL.threeBlockPartition`, `PadicGL.threeBlockParabolic`, `PadicGL.threeBlockLeviProj`,
  `PadicGL.threeBlockUnipotent`, `PadicGL.threeBlockLeviProj_surjective`,
  `PadicGL.threeBlockModularChar`, `PadicGL.threeBlockModularSqrtUnit`,
  `PadicGL.normJacquetThree`.
* `PadicGL.charRep`, `PadicGL.HomSpace`, `PadicGL.IsDistinguished`, `PadicGL.IsTrivDistinguished`,
  `PadicGL.isDistinguished_congr`, `PadicGL.twistedCoinvariantsSubmodule`,
  `PadicGL.twistedCoinvariants`, `PadicGL.twistedCoinvariantsHomEquiv`,
  `PadicGL.twistedCoinvariantsAction`, `PadicGL.genericUnipotentChar`, `PadicGL.WhittakerSpace`,
  `PadicGL.IsGeneric`, `PadicGL.isGeneric_congr`.
* `PadicGL.IsUnitarySmooth`, `PadicGL.isUnitarySmooth_congr`, `PadicGL.IsSupercuspidal`,
  `PadicGL.isSupercuspidal_congr`, `PadicGL.isSupercuspidal_iff_jacquet_eq_zero`,
  `PadicGL.IsEssentiallySquareIntegrable`, `PadicGL.IsSquareIntegrable`, `PadicGL.IsTempered`,
  `PadicGL.IsHilbertCompletionOf`, `PadicGL.GLRep`, `PadicGL.SmoothGLRep`, `PadicGL.TemperedDual`.
* `PadicGL.glIntCompactSubgroup`, `PadicGL.diagLogHeight`, `PadicGL.borelModularChar`,
  `PadicGL.whittakerSchwartzSubmodule`.
* `[Nontrivial]` witnesses: `PadicGL.exists_isDistinguished_and_not`,
  `PadicGL.exists_isUnitarySmooth_and_not`, `PadicGL.exists_isGeneric_gl1`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter ValuativeRel
open scoped NNReal ENNReal TensorProduct Topology

namespace PadicGL

open PaperLib.ZelevinskyLanglands (embedBlockDiag embedBlockDiag_apply twoBlockParabolic
  twoBlockLeviProj twoBlockLeviProj_surjective nuChar nuChar_apply continuous_nuChar)
open scoped PaperLib.ZelevinskyLanglands

universe u

/-! ### Section 1: Complex character twists, `#`-duality, and modular characters -/

section NuTwistAndDual
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The normalized determinant character `nuChar F r g` is strictly positive. -/
theorem nuChar_pos (r : ℕ) (g : GL (Fin r) F) : (0 : ℝ) < (nuChar F r g : ℝ) := by
  have hq : (0 : ℚ≥0) < TauCeti.normalizedAbsoluteValue F (g.det : F) :=
    (TauCeti.normalizedAbsoluteValue F).pos g.det.ne_zero
  have hnn : (0 : ℝ≥0) < nuChar F r g := by rw [nuChar_apply]; exact_mod_cast hq
  exact_mod_cast hnn

/-- The normalized determinant character is inverted by `#`. -/
theorem nuChar_antiDiagInvTranspose {r : ℕ} (g : GL (Fin r) F) :
    nuChar F r (antiDiagInvTranspose g) = (nuChar F r g)⁻¹ := by
  rw [nuChar_apply, nuChar_apply, det_antiDiagInvTranspose, Units.val_inv_eq_inv_val,
    map_inv₀, NNRat.cast_inv]

/-- The kernel of `nuChar F r` is open in `GL (Fin r) F`. -/
theorem isOpen_ker_nuChar (r : ℕ) : IsOpen ((nuChar F r).ker : Set (GL (Fin r) F)) := by
  have hset : ((nuChar F r).ker : Set (GL (Fin r) F)) =
      (fun g : GL (Fin r) F ↦ (nuChar F r g : ℝ)) ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) := by
    ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_Ioo]
    refine ⟨fun hg ↦ by rw [hg, NNReal.coe_one]; norm_num, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    have hq : 1 < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
    have hq2 : (2 : ℝ) ≤ (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
    let m : ℤ := -(TauCeti.normalizedValuation F g.det).toAdd
    have hval : (nuChar F r g : ℝ) = (Nat.card 𝓀[F] : ℝ) ^ m := by
      rw [nuChar_apply, TauCeti.normalizedAbsoluteValue_coe]; push_cast; rfl
    rw [hval] at hlo hhi
    have hm0 : m = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := zpow_le_zpow_right₀ hq.le (show m ≤ -1 by omega)
        have hinv : (Nat.card 𝓀[F] : ℝ) ^ (-1 : ℤ) ≤ 1 / 2 := by
          rw [_root_.zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hq2
        linarith
      · have := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ m by omega)
        rw [zpow_one] at this; linarith
    exact NNReal.coe_injective (by rw [hval, hm0, zpow_zero, NNReal.coe_one])
  rw [hset]; exact isOpen_Ioo.preimage (NNReal.continuous_coe.comp (continuous_nuChar F r))

variable (F) in
/-- Complex determinant power character $\nu^s(g) = |\det g|_F^s \in \mathbb{C}^\times$. -/
noncomputable def nuComplexChar (r : ℕ) (s : ℂ) : GL (Fin r) F →* ℂˣ where
  toFun g := Units.mk0 (Complex.exp (s * (Real.log (nuChar F r g : ℝ) : ℂ))) (Complex.exp_ne_zero _)
  map_one' := Units.ext <| by simp
  map_mul' g₁ g₂ := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul, map_mul, NNReal.coe_mul]
    rw [Real.log_mul (nuChar_pos r g₁).ne' (nuChar_pos r g₂).ne', Complex.ofReal_add, mul_add,
      Complex.exp_add]

variable (F) in
@[simp, grind =] lemma coe_nuComplexChar (r : ℕ) (s : ℂ) (g : GL (Fin r) F) :
    (nuComplexChar F r s g : ℂ) = Complex.exp (s * (Real.log (nuChar F r g : ℝ) : ℂ)) := rfl

variable (F) in
@[simp, grind =] theorem nuComplexChar_zero (r : ℕ) : nuComplexChar F r 0 = 1 := by ext g; simp

variable (F) in
/-- Additivity in the exponent: $\nu^{s + t} = \nu^s \cdot \nu^t$. -/
theorem nuComplexChar_add (r : ℕ) (s t : ℂ) :
    nuComplexChar F r (s + t) = nuComplexChar F r s * nuComplexChar F r t := by
  ext g; simp [add_mul, Complex.exp_add]

variable (F) in
@[simp, grind =] theorem nuComplexChar_neg (r : ℕ) (s : ℂ) :
    nuComplexChar F r (-s) = (nuComplexChar F r s)⁻¹ := by ext g; simp [Complex.exp_neg]

variable (F) in
@[simp, grind =] theorem nuComplexChar_antiDiagInvTranspose (r : ℕ) (s : ℂ) (g : GL (Fin r) F) :
    nuComplexChar F r s (antiDiagInvTranspose g) = nuComplexChar F r (-s) g :=
  Units.ext <| by simp [Real.log_inv, Complex.exp_neg]

variable (F) in
/-- The complex character $\nu^s$ has open kernel in $\mathrm{GL}_r(F)$. -/
theorem isOpen_ker_nuComplexChar (r : ℕ) (s : ℂ) :
    IsOpen ((nuComplexChar F r s).ker : Set (GL (Fin r) F)) := by
  refine (nuComplexChar F r s).ker.isOpen_of_openSubgroup
    (U := ⟨(nuChar F r).ker, isOpen_ker_nuChar r⟩) fun g hg ↦ ?_
  have hg1 : nuChar F r g = 1 := hg
  exact MonoidHom.mem_ker.mpr (Units.ext <| by simp [hg1])

variable (F) in
/-- On real exponents $x \in \mathbb{R}$, $\nu^{(x : \mathbb{C})}(g) = |\det g|_F^x$. -/
theorem coe_nuComplexChar_ofReal (r : ℕ) (x : ℝ) (g : GL (Fin r) F) :
    (nuComplexChar F r (x : ℂ) g : ℂ) = (((nuChar F r g : ℝ) ^ x : ℝ) : ℂ) := by
  rw [coe_nuComplexChar, Real.rpow_def_of_pos (nuChar_pos r g), Complex.ofReal_exp,
    Complex.ofReal_mul, mul_comm]

section NuTwist
variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The $\nu^s$-twist $(\nu^s \pi)(g) = |\det g|_F^s \cdot \pi(g)$ via `charTwist`. -/
noncomputable def nuTwist (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    Representation ℂ (GL (Fin r) F) V := π.charTwist (nuComplexChar F r s)

lemma nuTwist_def (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    nuTwist s π = π.charTwist (nuComplexChar F r s) := rfl

@[simp, grind =] lemma nuTwist_apply (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V)
    (g : GL (Fin r) F) : nuTwist s π g = (nuComplexChar F r s g : ℂ) • π g :=
  Representation.charTwist_apply (nuComplexChar F r s) π g

@[simp, grind =] theorem nuTwist_zero (π : Representation ℂ (GL (Fin r) F) V) :
    nuTwist (0 : ℂ) π = π := by
  rw [nuTwist_def, nuComplexChar_zero, Representation.charTwist_one]

@[simp, grind =] theorem nuTwist_nuTwist (s t : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    nuTwist s (nuTwist t π) = nuTwist (s + t) π := by
  rw [nuTwist_def, nuTwist_def, nuTwist_def, Representation.charTwist_charTwist, nuComplexChar_add]

/-- Twisting by $\nu^s$ preserves smoothness. -/
theorem IsSmooth.nuTwist {π : Representation ℂ (GL (Fin r) F) V} (hπ : π.IsSmooth) (s : ℂ) :
    (nuTwist s π).IsSmooth :=
  (Representation.isSmooth_charTwist_iff_of_isOpen_ker π (isOpen_ker_nuComplexChar F r s)).mpr hπ

@[simp] theorem isIrreducible_nuTwist_iff (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    (nuTwist s π).IsIrreducible ↔ π.IsIrreducible :=
  Representation.isIrreducible_charTwist_iff (nuComplexChar F r s) π

/-- Twisting by $\nu^s$ preserves irreducibility. -/
theorem IsIrreducible.nuTwist {π : Representation ℂ (GL (Fin r) F) V} (hπ : π.IsIrreducible)
    (s : ℂ) : (nuTwist s π).IsIrreducible := (isIrreducible_nuTwist_iff s π).mpr hπ
end NuTwist
end NuTwistAndDual

section DualizeRep
variable {R : Type*} [CommRing R] {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The `#`-twisted representation $\pi^\#(g) = \pi(g^\#)$ via `antiDiagInvTranspose`. -/
def dualizeRep (π : Representation ℂ (GL (Fin r) R) V) : Representation ℂ (GL (Fin r) R) V :=
  π.comp antiDiagInvTranspose.toMonoidHom

lemma dualizeRep_def (π : Representation ℂ (GL (Fin r) R) V) :
    dualizeRep π = π.comp antiDiagInvTranspose.toMonoidHom := rfl

@[simp, grind =] lemma dualizeRep_apply (π : Representation ℂ (GL (Fin r) R) V) (g : GL (Fin r) R) :
    dualizeRep π g = π (antiDiagInvTranspose g) := rfl

@[simp, grind =] theorem dualizeRep_dualizeRep (π : Representation ℂ (GL (Fin r) R) V) :
    dualizeRep (dualizeRep π) = π := by ext g v; simp

/-- The `#`-twist preserves smoothness over any topological commutative ring $R$. -/
theorem IsSmooth.dualizeRep [TopologicalSpace R] [IsTopologicalRing R]
    {π : Representation ℂ (GL (Fin r) R) V} (hπ : π.IsSmooth) : (dualizeRep π).IsSmooth := by
  rw [Representation.isSmooth_iff] at hπ ⊢; intro v; obtain ⟨U, hU⟩ := hπ v
  exact ⟨U.comap antiDiagInvTranspose.toMonoidHom continuous_antiDiagInvTranspose,
    fun g hg ↦ hU (antiDiagInvTranspose g) hg⟩

/-- Subrepresentations of $\pi^\#$ correspond identically to subrepresentations of $\pi$. -/
def subrepresentationDualizeRepOrderIso (π : Representation ℂ (GL (Fin r) R) V) :
    Subrepresentation (dualizeRep π) ≃o Subrepresentation π where
  toFun W := ⟨W.toSubmodule, fun g _ hv ↦ by
    simpa [dualizeRep_apply] using W.apply_mem_toSubmodule (antiDiagInvTranspose g) hv⟩
  invFun W := ⟨W.toSubmodule, fun g _ hv ↦ W.apply_mem_toSubmodule (antiDiagInvTranspose g) hv⟩
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem isIrreducible_dualizeRep_iff (π : Representation ℂ (GL (Fin r) R) V) :
    (dualizeRep π).IsIrreducible ↔ π.IsIrreducible :=
  OrderIso.isSimpleOrder_iff (subrepresentationDualizeRepOrderIso π)
end DualizeRep

/-! ### Section 2: Modular characters, external tensor, parabolic induction, and Jacquet modules -/

section TwoBlockParabolicReps
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- Modular character $\delta_{P_{a,b}}(g_1, g_2) = |\det g_1|_F^b |\det g_2|_F^{-a}$. -/
noncomputable def twoBlockModularChar (a b : ℕ) : GL (Fin a) F × GL (Fin b) F →* ℝ≥0 where
  toFun p := (nuChar F a p.1) ^ b * (nuChar F b p.2)⁻¹ ^ a
  map_one' := by simp
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv, mul_pow]; ring

variable (F) in
@[simp, grind =] lemma twoBlockModularChar_apply (a b : ℕ) (p : GL (Fin a) F × GL (Fin b) F) :
    twoBlockModularChar F a b p = (nuChar F a p.1) ^ b * (nuChar F b p.2)⁻¹ ^ a := rfl

variable (F) in
/-- Square-root modular character $\delta_{P_{a,b}}^{1/2}(g_1, g_2) \in \mathbb{C}^\times$. -/
noncomputable def twoBlockModularSqrtUnit (a b : ℕ) : GL (Fin a) F × GL (Fin b) F →* ℂˣ :=
  ((nuComplexChar F a ((b : ℂ) / 2)).comp (MonoidHom.fst _ _)) *
    ((nuComplexChar F b (-(a : ℂ) / 2)).comp (MonoidHom.snd _ _))

variable (F) in
@[simp, grind =] lemma twoBlockModularSqrtUnit_apply (a b : ℕ) (p : GL (Fin a) F × GL (Fin b) F) :
    twoBlockModularSqrtUnit F a b p =
      nuComplexChar F a ((b : ℂ) / 2) p.1 * nuComplexChar F b (-(a : ℂ) / 2) p.2 := rfl

variable (F) in
/-- The square of `twoBlockModularSqrtUnit` equals the complexified `twoBlockModularChar`. -/
theorem twoBlockModularSqrtUnit_sq (a b : ℕ) (p : GL (Fin a) F × GL (Fin b) F) :
    ((twoBlockModularSqrtUnit F a b p : ℂ) ^ 2) = ((twoBlockModularChar F a b p : ℝ) : ℂ) := by
  rw [twoBlockModularSqrtUnit_apply, Units.val_mul, mul_pow, sq, sq, ← Units.val_mul,
    ← Units.val_mul]
  have h1 : nuComplexChar F a ((b : ℂ) / 2) p.1 * nuComplexChar F a ((b : ℂ) / 2) p.1 =
      nuComplexChar F a (b : ℂ) p.1 := by
    simpa [add_halves] using
      (congrArg (fun φ : GL (Fin a) F →* ℂˣ ↦ φ p.1)
        (nuComplexChar_add F a ((b : ℂ) / 2) ((b : ℂ) / 2))).symm
  have h2 : nuComplexChar F b (-(a : ℂ) / 2) p.2 * nuComplexChar F b (-(a : ℂ) / 2) p.2 =
      nuComplexChar F b (-(a : ℂ)) p.2 := by
    have hb := congrArg (fun φ : GL (Fin b) F →* ℂˣ ↦ φ p.2)
      (nuComplexChar_add F b (-(a : ℂ) / 2) (-(a : ℂ) / 2))
    rw [show (-(a : ℂ) / 2) + (-(a : ℂ) / 2) = -(a : ℂ) by ring] at hb; exact hb.symm
  rw [h1, h2, show (b : ℂ) = ((b : ℝ) : ℂ) from by norm_cast,
    show -(a : ℂ) = ((-(a : ℝ) : ℝ) : ℂ) from by push_cast; rfl,
    coe_nuComplexChar_ofReal, coe_nuComplexChar_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [twoBlockModularChar_apply, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_inv,
    Real.rpow_natCast, Real.rpow_neg (NNReal.coe_nonneg _), Real.rpow_natCast, inv_pow]

variable (F) in
/-- The kernel of `twoBlockModularSqrtUnit F a b` is open. -/
theorem isOpen_ker_twoBlockModularSqrtUnit (a b : ℕ) :
    IsOpen ((twoBlockModularSqrtUnit F a b).ker : Set (GL (Fin a) F × GL (Fin b) F)) := by
  let U : OpenSubgroup (GL (Fin a) F × GL (Fin b) F) :=
    (⟨(nuComplexChar F a ((b : ℂ) / 2)).ker, isOpen_ker_nuComplexChar F a _⟩ :
      OpenSubgroup (GL (Fin a) F)).prod
      ⟨(nuComplexChar F b (-(a : ℂ) / 2)).ker, isOpen_ker_nuComplexChar F b _⟩
  refine (twoBlockModularSqrtUnit F a b).ker.isOpen_of_openSubgroup (U := U) fun p hp ↦ ?_
  have h1 : nuComplexChar F a ((b : ℂ) / 2) p.1 = 1 := hp.1
  have h2 : nuComplexChar F b (-(a : ℂ) / 2) p.2 = 1 := hp.2
  rw [MonoidHom.mem_ker, twoBlockModularSqrtUnit_apply, h1, h2, mul_one]

variable (F) in
/-- Modular character $\delta_{P_{a,b}} \colon P_{a,b}(F) \to \mathbb{R}_{\ge 0}$. -/
noncomputable def twoBlockParabolicModularChar (a b : ℕ) : twoBlockParabolic F a b →* ℝ≥0 :=
  (twoBlockModularChar F a b).comp (twoBlockLeviProj F a b)

variable (F) in
@[simp, grind =] lemma twoBlockParabolicModularChar_apply (a b : ℕ) (p : twoBlockParabolic F a b) :
    twoBlockParabolicModularChar F a b p = twoBlockModularChar F a b (twoBlockLeviProj F a b p) :=
  rfl

/-- External tensor product $\sigma_1 \boxtimes \sigma_2$, reusing
`Representation.externalTensor`. -/
noncomputable abbrev extTensor {G₁ G₂ V₁ V₂ : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ G₁ V₁) (σ₂ : Representation ℂ G₂ V₂) :
    Representation ℂ (G₁ × G₂) (V₁ ⊗[ℂ] V₂) := σ₁.externalTensor σ₂

section ParabolicInd
variable {a b : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- Normalized smooth parabolic induction $\sigma_1 \times \sigma_2$, built directly on
`Representation.smoothParabolicInd`. -/
noncomputable def parabolicInd (σ₁ : Representation ℂ (GL (Fin a) F) V₁)
    (σ₂ : Representation ℂ (GL (Fin b) F) V₂) :
    Representation ℂ (GL (Fin (a + b)) F)
      (Representation.smoothParabolicIndSubmodule (twoBlockParabolic F a b)
        (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)) :=
  Representation.smoothParabolicInd (twoBlockParabolic F a b)
    (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)

lemma parabolicInd_def (σ₁ : Representation ℂ (GL (Fin a) F) V₁)
    (σ₂ : Representation ℂ (GL (Fin b) F) V₂) :
    parabolicInd σ₁ σ₂ =
      Representation.smoothParabolicInd (twoBlockParabolic F a b)
        (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) := rfl

@[simp, grind =] lemma coe_parabolicInd_apply (σ₁ : Representation ℂ (GL (Fin a) F) V₁)
    (σ₂ : Representation ℂ (GL (Fin b) F) V₂) (g₀ : GL (Fin (a + b)) F)
    (f : Representation.smoothParabolicIndSubmodule (twoBlockParabolic F a b)
      (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂))
    (g : GL (Fin (a + b)) F) :
    (parabolicInd σ₁ σ₂ g₀ f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) g =
      (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) (g * g₀) := rfl

/-- Normalized smooth parabolic induction `parabolicInd σ₁ σ₂` is always smooth. -/
theorem isSmooth_parabolicInd (σ₁ : Representation ℂ (GL (Fin a) F) V₁)
    (σ₂ : Representation ℂ (GL (Fin b) F) V₂) : (parabolicInd σ₁ σ₂).IsSmooth :=
  Representation.isSmooth_smoothParabolicInd (twoBlockParabolic F a b)
    (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)
end ParabolicInd

section NormJacquet
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Normalized Jacquet module $\mathrm{Jac}_{P_{a,b}}(\pi)$, built on `Representation.jacquet`. -/
noncomputable def normJacquet (a b : ℕ) (π : Representation ℂ (GL (Fin (a + b)) F) V) :
    Representation ℂ (GL (Fin a) F × GL (Fin b) F)
      (Representation.Coinvariants
        (π.comp (Representation.unipotentRad (twoBlockParabolic F a b)
          (twoBlockLeviProj F a b)).subtype)) :=
  Representation.jacquet (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
    (twoBlockLeviProj_surjective F a b) (twoBlockModularSqrtUnit F a b) π

lemma normJacquet_def (a b : ℕ) (π : Representation ℂ (GL (Fin (a + b)) F) V) :
    normJacquet a b π =
      Representation.jacquet (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
        (twoBlockLeviProj_surjective F a b) (twoBlockModularSqrtUnit F a b) π := rfl

@[simp, grind =] lemma normJacquet_apply_mk (a b : ℕ)
    (π : Representation ℂ (GL (Fin (a + b)) F) V) (p : twoBlockParabolic F a b) (v : V) :
    normJacquet a b π (twoBlockLeviProj F a b p)
        (Representation.Coinvariants.mk
          (π.comp (Representation.unipotentRad (twoBlockParabolic F a b)
            (twoBlockLeviProj F a b)).subtype) v) =
      ((twoBlockModularSqrtUnit F a b (twoBlockLeviProj F a b p))⁻¹ : ℂˣ) •
        Representation.Coinvariants.mk
          (π.comp (Representation.unipotentRad (twoBlockParabolic F a b)
            (twoBlockLeviProj F a b)).subtype) (π (p : GL (Fin (a + b)) F) v) :=
  Representation.jacquet_apply_mk (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
    (twoBlockLeviProj_surjective F a b) (twoBlockModularSqrtUnit F a b) π p v
end NormJacquet
end TwoBlockParabolicReps

/-! ### Section 3: Three-block parabolics $P_{a,b,c}$ and normalized Jacquet modules -/

section ThreeBlockParabolic
variable (R : Type*) [CommRing R]

/-- Three-block partition of `Fin (a + b + c)` into blocks of sizes `a`, `b`, `c`. -/
def threeBlockPartition (a b c : ℕ) : AutomorphicForm.ParabolicBlockPartition (a + b + c) :=
  ⟨3, fun i ↦ if i.1 < a then 0 else if i.1 < a + b then 1 else 2⟩

@[simp, grind =] lemma threeBlockPartition_blockOf_val (a b c : ℕ) (i : Fin (a + b + c)) :
    ((threeBlockPartition a b c).blockOf i).1 =
      if i.1 < a then 0 else if i.1 < a + b then 1 else 2 := by
  change (if i.1 < a then (0 : Fin 3) else if i.1 < a + b then 1 else 2).1 = _
  split_ifs <;> rfl

/-- Standard three-block upper parabolic subgroup $P_{a,b,c}(R) \le \mathrm{GL}_{a+b+c}(R)$. -/
def threeBlockParabolic (a b c : ℕ) : Subgroup (GL (Fin (a + b + c)) R) :=
  AutomorphicForm.blockParabolicSubgroup (threeBlockPartition a b c) R

lemma threeBlockParabolic_def (a b c : ℕ) :
    threeBlockParabolic R a b c =
      AutomorphicForm.blockParabolicSubgroup (threeBlockPartition a b c) R := rfl

@[simp, grind =] lemma mem_threeBlockParabolic_iff {a b c : ℕ} {g : GL (Fin (a + b + c)) R} :
    g ∈ threeBlockParabolic R a b c ↔
      (∀ i j : Fin (a + b + c),
        (threeBlockPartition a b c).blockOf j < (threeBlockPartition a b c).blockOf i →
          g.val i j = 0) ∧
      (∀ i j : Fin (a + b + c),
        (threeBlockPartition a b c).blockOf j < (threeBlockPartition a b c).blockOf i →
          g.inv i j = 0) :=
  AutomorphicForm.mem_blockParabolicSubgroup_iff (threeBlockPartition a b c)

/-- Block-index injection for the first diagonal block `Fin a ↪ Fin (a + b + c)`. -/
def threeBlockIdx1 (a b c : ℕ) (i : Fin a) : Fin (a + b + c) := ⟨i.1, by omega⟩

/-- Block-index injection for the second diagonal block `Fin b ↪ Fin (a + b + c)`. -/
def threeBlockIdx2 (a b c : ℕ) (i : Fin b) : Fin (a + b + c) := ⟨a + i.1, by omega⟩

/-- Block-index injection for the third diagonal block `Fin c ↪ Fin (a + b + c)`. -/
def threeBlockIdx3 (a b c : ℕ) (i : Fin c) : Fin (a + b + c) := ⟨a + b + i.1, by omega⟩

private lemma threeBlock_mul_block {a b c d : ℕ} (idx : Fin d → Fin (a + b + c)) (blk : ℕ)
    (hblk : ∀ i, ((threeBlockPartition a b c).blockOf (idx i)).1 = blk)
    (hinj : Function.Injective idx)
    (hsurj : ∀ k : Fin (a + b + c), ((threeBlockPartition a b c).blockOf k).1 = blk →
      ∃ i : Fin d, idx i = k)
    {M₁ M₂ : Matrix (Fin (a + b + c)) (Fin (a + b + c)) R}
    (h₁ : ∀ i j, (threeBlockPartition a b c).blockOf j <
      (threeBlockPartition a b c).blockOf i → M₁ i j = 0)
    (h₂ : ∀ i j, (threeBlockPartition a b c).blockOf j <
      (threeBlockPartition a b c).blockOf i → M₂ i j = 0) :
    (M₁ * M₂).submatrix idx idx = M₁.submatrix idx idx * M₂.submatrix idx idx := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hzero : ∀ k : Fin (a + b + c), ((threeBlockPartition a b c).blockOf k).1 ≠ blk →
      M₁ (idx i) k * M₂ k (idx j) = 0 := by
    intro k hk; rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [h₁ (idx i) k (Fin.lt_def.mpr (by rw [hblk i]; exact hlt)), zero_mul]
    · rw [h₂ k (idx j) (Fin.lt_def.mpr (by rw [hblk j]; exact hgt)), mul_zero]
  classical
  have hsub : ∑ k ∈ Finset.image idx Finset.univ, M₁ (idx i) k * M₂ k (idx j) =
      ∑ k : Fin (a + b + c), M₁ (idx i) k * M₂ k (idx j) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hzero k fun hkb ↦ hk ?_
    obtain ⟨m, rfl⟩ := hsurj k hkb; exact Finset.mem_image_of_mem idx (Finset.mem_univ m)
  rw [← hsub, Finset.sum_image (fun x _ y _ h ↦ hinj h)]

private lemma threeBlock_one_submatrix {a b c d : ℕ} (idx : Fin d → Fin (a + b + c))
    (hinj : Function.Injective idx) :
    (1 : Matrix (Fin (a + b + c)) (Fin (a + b + c)) R).submatrix idx idx = 1 := by
  ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, hinj.eq_iff]

lemma threeBlock_block1_data (a b c : ℕ) :
    (∀ i : Fin a, ((threeBlockPartition a b c).blockOf (threeBlockIdx1 a b c i)).1 = 0) ∧
    Function.Injective (threeBlockIdx1 a b c) ∧
    (∀ k : Fin (a + b + c), ((threeBlockPartition a b c).blockOf k).1 = 0 →
      ∃ i : Fin a, threeBlockIdx1 a b c i = k) := by
  refine ⟨fun i ↦ by simp [threeBlockIdx1, i.2],
    fun _ _ h ↦ Fin.ext (by simpa [threeBlockIdx1] using congrArg Fin.val h), fun k hk ↦ ?_⟩
  rw [threeBlockPartition_blockOf_val] at hk
  exact ⟨⟨k.1, by by_contra h; split_ifs at hk⟩, Fin.ext rfl⟩

lemma threeBlock_block2_data (a b c : ℕ) :
    (∀ i : Fin b, ((threeBlockPartition a b c).blockOf (threeBlockIdx2 a b c i)).1 = 1) ∧
    Function.Injective (threeBlockIdx2 a b c) ∧
    (∀ k : Fin (a + b + c), ((threeBlockPartition a b c).blockOf k).1 = 1 →
      ∃ i : Fin b, threeBlockIdx2 a b c i = k) := by
  refine ⟨fun i ↦ by
      simp only [threeBlockPartition_blockOf_val, threeBlockIdx2]; split_ifs <;> omega,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [threeBlockIdx2] at this; omega),
    fun k hk ↦ ?_⟩
  rw [threeBlockPartition_blockOf_val] at hk
  have hk' : ¬ k.1 < a ∧ k.1 < a + b := by split_ifs at hk with h1 h2 <;> simp_all
  exact ⟨⟨k.1 - a, by omega⟩, Fin.ext (by dsimp [threeBlockIdx2]; omega)⟩

lemma threeBlock_block3_data (a b c : ℕ) :
    (∀ i : Fin c, ((threeBlockPartition a b c).blockOf (threeBlockIdx3 a b c i)).1 = 2) ∧
    Function.Injective (threeBlockIdx3 a b c) ∧
    (∀ k : Fin (a + b + c), ((threeBlockPartition a b c).blockOf k).1 = 2 →
      ∃ i : Fin c, threeBlockIdx3 a b c i = k) := by
  refine ⟨fun i ↦ by
      simp only [threeBlockPartition_blockOf_val, threeBlockIdx3]; split_ifs <;> omega,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [threeBlockIdx3] at this; omega),
    fun k hk ↦ ?_⟩
  rw [threeBlockPartition_blockOf_val] at hk
  have hk' : ¬ k.1 < a + b := by split_ifs at hk with h1 h2 <;> simp_all
  exact ⟨⟨k.1 - (a + b), by omega⟩, Fin.ext (by dsimp [threeBlockIdx3]; omega)⟩

/-- Extract a diagonal block of $p \in P_{a,b,c}(R)$ as a unit in $\mathrm{GL}_d(R)$. -/
def threeBlockDiagUnit {a b c d : ℕ} (idx : Fin d → Fin (a + b + c)) (blk : ℕ)
    (hdata : (∀ i, ((threeBlockPartition a b c).blockOf (idx i)).1 = blk) ∧
      Function.Injective idx ∧
      (∀ k, ((threeBlockPartition a b c).blockOf k).1 = blk → ∃ i, idx i = k))
    (p : threeBlockParabolic R a b c) : GL (Fin d) R where
  val := p.1.val.submatrix idx idx
  inv := p.1.inv.submatrix idx idx
  val_inv := by
    have hp := (mem_threeBlockParabolic_iff R).mp p.2
    rw [← threeBlock_mul_block R idx blk hdata.1 hdata.2.1 hdata.2.2 hp.1 hp.2, p.1.val_inv,
      threeBlock_one_submatrix R idx hdata.2.1]
  inv_val := by
    have hp := (mem_threeBlockParabolic_iff R).mp p.2
    rw [← threeBlock_mul_block R idx blk hdata.1 hdata.2.1 hdata.2.2 hp.2 hp.1, p.1.inv_val,
      threeBlock_one_submatrix R idx hdata.2.1]

/-- The Levi projection $P_{a,b,c}(R) \to \mathrm{GL}_a(R) \times \mathrm{GL}_b(R) \times
\mathrm{GL}_c(R)$. -/
def threeBlockLeviProj (a b c : ℕ) :
    threeBlockParabolic R a b c →* GL (Fin a) R × GL (Fin b) R × GL (Fin c) R where
  toFun p :=
    (threeBlockDiagUnit R (threeBlockIdx1 a b c) 0 (threeBlock_block1_data a b c) p,
     threeBlockDiagUnit R (threeBlockIdx2 a b c) 1 (threeBlock_block2_data a b c) p,
     threeBlockDiagUnit R (threeBlockIdx3 a b c) 2 (threeBlock_block3_data a b c) p)
  map_one' := by
    exact Prod.ext
      (Units.ext (threeBlock_one_submatrix R _ (threeBlock_block1_data a b c).2.1))
      (Prod.ext (Units.ext (threeBlock_one_submatrix R _ (threeBlock_block2_data a b c).2.1))
        (Units.ext (threeBlock_one_submatrix R _ (threeBlock_block3_data a b c).2.1)))
  map_mul' p q := by
    obtain ⟨hb1, hi1, hs1⟩ := threeBlock_block1_data a b c
    obtain ⟨hb2, hi2, hs2⟩ := threeBlock_block2_data a b c
    obtain ⟨hb3, hi3, hs3⟩ := threeBlock_block3_data a b c
    exact Prod.ext (Units.ext (threeBlock_mul_block R _ 0 hb1 hi1 hs1 p.2.1 q.2.1))
      (Prod.ext (Units.ext (threeBlock_mul_block R _ 1 hb2 hi2 hs2 p.2.1 q.2.1))
        (Units.ext (threeBlock_mul_block R _ 2 hb3 hi3 hs3 p.2.1 q.2.1)))

lemma threeBlockLeviProj_def {a b c : ℕ} (p : threeBlockParabolic R a b c) :
    (threeBlockLeviProj R a b c p).1.val =
      p.1.val.submatrix (threeBlockIdx1 a b c) (threeBlockIdx1 a b c) ∧
    (threeBlockLeviProj R a b c p).2.1.val =
      p.1.val.submatrix (threeBlockIdx2 a b c) (threeBlockIdx2 a b c) ∧
    (threeBlockLeviProj R a b c p).2.2.val =
      p.1.val.submatrix (threeBlockIdx3 a b c) (threeBlockIdx3 a b c) := ⟨rfl, rfl, rfl⟩

/-- The unipotent radical $U_{a,b,c}(R) = \ker(\mathrm{threeBlockLeviProj})$. -/
def threeBlockUnipotent (a b c : ℕ) : Subgroup (GL (Fin (a + b + c)) R) :=
  (threeBlockLeviProj R a b c).ker.map (threeBlockParabolic R a b c).subtype

lemma threeBlockUnipotent_def (a b c : ℕ) :
    threeBlockUnipotent R a b c =
      (threeBlockLeviProj R a b c).ker.map (threeBlockParabolic R a b c).subtype := rfl

@[simp, grind =] lemma mem_threeBlockUnipotent_iff {a b c : ℕ} {u : GL (Fin (a + b + c)) R} :
    u ∈ threeBlockUnipotent R a b c ↔
      ∃ hu : u ∈ threeBlockParabolic R a b c, threeBlockLeviProj R a b c ⟨u, hu⟩ = 1 := by
  simp only [threeBlockUnipotent, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  exact ⟨fun ⟨⟨v, hv⟩, hker, hveq⟩ ↦ by subst hveq; exact ⟨hv, hker⟩,
    fun ⟨hu, hker⟩ ↦ ⟨⟨u, hu⟩, hker, rfl⟩⟩

/-- The Levi projection `threeBlockLeviProj R a b c` is surjective. -/
theorem threeBlockLeviProj_surjective (a b c : ℕ) :
    Function.Surjective (threeBlockLeviProj R a b c) := by
  rintro ⟨g₁, g₂, g₃⟩
  let g : GL (Fin (a + b + c)) R := embedBlockDiag (a + b) c (embedBlockDiag a b (g₁, g₂), g₃)
  have hzero : ∀ (h₁ : GL (Fin a) R) (h₂ : GL (Fin b) R) (h₃ : GL (Fin c) R)
      (i j : Fin (a + b + c)),
      (threeBlockPartition a b c).blockOf j < (threeBlockPartition a b c).blockOf i →
      (embedBlockDiag (a + b) c (embedBlockDiag a b (h₁, h₂), h₃)).val i j = 0 := by
    intro h₁ h₂ h₃ i j hlt
    rw [Fin.lt_def, threeBlockPartition_blockOf_val, threeBlockPartition_blockOf_val] at hlt
    rw [embedBlockDiag_apply]
    by_cases hi : i.1 < a + b <;> by_cases hj : j.1 < a + b
    · simp only [hi, hj, ↓reduceDIte, embedBlockDiag_apply]
      have hia : ¬ i.1 < a := by split_ifs at hlt <;> omega
      have hja : j.1 < a := by split_ifs at hlt <;> omega
      simp [hia, hja]
    · split_ifs at hlt <;> omega
    · simp [hi, hj]
    · split_ifs at hlt <;> omega
  have hg_mem : g ∈ threeBlockParabolic R a b c := by
    rw [mem_threeBlockParabolic_iff]
    refine ⟨hzero g₁ g₂ g₃, fun i j hlt ↦ ?_⟩
    change g⁻¹.val i j = 0
    have hinv : g⁻¹ = embedBlockDiag (a + b) c (embedBlockDiag a b (g₁⁻¹, g₂⁻¹), g₃⁻¹) := by
      dsimp only [g]
      rw [← map_inv (embedBlockDiag (a + b) c), Prod.inv_mk, ← map_inv (embedBlockDiag a b),
        Prod.inv_mk]
    rw [hinv]; exact hzero g₁⁻¹ g₂⁻¹ g₃⁻¹ i j hlt
  refine ⟨⟨g, hg_mem⟩, Prod.ext (Units.ext <| Matrix.ext fun i j ↦ ?_)
    (Prod.ext (Units.ext <| Matrix.ext fun i j ↦ ?_) (Units.ext <| Matrix.ext fun i j ↦ ?_))⟩
  · change g.val (threeBlockIdx1 a b c i) (threeBlockIdx1 a b c j) = g₁.val i j
    have hi : i.1 < a + b := by omega
    have hj : j.1 < a + b := by omega
    simp [g, embedBlockDiag_apply, threeBlockIdx1, hi, hj, i.2, j.2]
  · change g.val (threeBlockIdx2 a b c i) (threeBlockIdx2 a b c j) = g₂.val i j
    simp [g, embedBlockDiag_apply, threeBlockIdx2]
  · change g.val (threeBlockIdx3 a b c i) (threeBlockIdx3 a b c j) = g₃.val i j
    simp [g, embedBlockDiag_apply, threeBlockIdx3]
end ThreeBlockParabolic

section ThreeBlockJacquet
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- Modular character $\delta_{P_{a,b,c}}(g_1, g_2, g_3)$. -/
noncomputable def threeBlockModularChar (a b c : ℕ) :
    GL (Fin a) F × GL (Fin b) F × GL (Fin c) F →* ℝ≥0 where
  toFun p := (nuChar F a p.1) ^ (b + c) * (nuChar F b p.2.1) ^ c *
    (nuChar F b p.2.1)⁻¹ ^ a * (nuChar F c p.2.2)⁻¹ ^ (a + b)
  map_one' := by simp
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv, mul_pow]; ring

variable (F) in
@[simp, grind =] lemma threeBlockModularChar_apply (a b c : ℕ)
    (p : GL (Fin a) F × GL (Fin b) F × GL (Fin c) F) :
    threeBlockModularChar F a b c p = (nuChar F a p.1) ^ (b + c) * (nuChar F b p.2.1) ^ c *
      (nuChar F b p.2.1)⁻¹ ^ a * (nuChar F c p.2.2)⁻¹ ^ (a + b) := rfl

variable (F) in
/-- Square-root modular character $\delta_{P_{a,b,c}}^{1/2} \in \mathbb{C}^\times$. -/
noncomputable def threeBlockModularSqrtUnit (a b c : ℕ) :
    GL (Fin a) F × GL (Fin b) F × GL (Fin c) F →* ℂˣ where
  toFun p :=
    nuComplexChar F a (((b : ℂ) + (c : ℂ)) / 2) p.1 *
    nuComplexChar F b (((c : ℂ) - (a : ℂ)) / 2) p.2.1 *
    nuComplexChar F c (-((a : ℂ) + (b : ℂ)) / 2) p.2.2
  map_one' := by simp
  map_mul' p q := Units.ext <| by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul]; ring

variable (F) in
@[simp, grind =] lemma threeBlockModularSqrtUnit_apply (a b c : ℕ)
    (p : GL (Fin a) F × GL (Fin b) F × GL (Fin c) F) :
    threeBlockModularSqrtUnit F a b c p =
      nuComplexChar F a (((b : ℂ) + (c : ℂ)) / 2) p.1 *
      nuComplexChar F b (((c : ℂ) - (a : ℂ)) / 2) p.2.1 *
      nuComplexChar F c (-((a : ℂ) + (b : ℂ)) / 2) p.2.2 := rfl

/-- Normalized Jacquet module $\mathrm{Jac}_{P_{a,b,c}}(\pi)$ built on `Representation.jacquet`. -/
noncomputable def normJacquetThree (a b c : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (a + b + c)) F) V) :
    Representation ℂ (GL (Fin a) F × GL (Fin b) F × GL (Fin c) F)
      (Representation.Coinvariants
        (π.comp (Representation.unipotentRad (threeBlockParabolic F a b c)
          (threeBlockLeviProj F a b c)).subtype)) :=
  Representation.jacquet (threeBlockParabolic F a b c) (threeBlockLeviProj F a b c)
    (threeBlockLeviProj_surjective F a b c) (threeBlockModularSqrtUnit F a b c) π

lemma normJacquetThree_def (a b c : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (a + b + c)) F) V) :
    normJacquetThree a b c π =
      Representation.jacquet (threeBlockParabolic F a b c) (threeBlockLeviProj F a b c)
        (threeBlockLeviProj_surjective F a b c) (threeBlockModularSqrtUnit F a b c) π := rfl
end ThreeBlockJacquet

/-! ### Section 4: Characters, Hom spaces, distinction, twisted coinvariants, and Whittaker -/

section DistinctionAndCoinvariants
variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- One-dimensional complex representation associated to $\chi \colon G \to \mathbb{C}$. -/
def charRep (χ : G →* ℂ) : Representation ℂ G ℂ where
  toFun g := χ g • LinearMap.id
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by ext; simp [mul_comm]

lemma charRep_def (χ : G →* ℂ) (g : G) : charRep χ g = χ g • LinearMap.id := rfl

@[simp, grind =] lemma charRep_apply (χ : G →* ℂ) (g : G) (z : ℂ) : charRep χ g z = χ g * z := rfl

@[simp, grind =] theorem charRep_one : charRep (1 : G →* ℂ) = Representation.trivial ℂ G ℂ := by
  ext g; simp

/-- The space $\mathrm{Hom}_H(\pi, \chi)$ of $H$-equivariant $\mathbb{C}$-linear functionals. -/
abbrev HomSpace (H : Subgroup G) (π : Representation ℂ G V) (χ : H →* ℂ) : Type _ :=
  Representation.IntertwiningMap (π.comp H.subtype) (charRep χ)

/-- A representation $\pi$ is **$(H, \chi)$-distinguished** if
$\mathrm{Hom}_H(\pi, \chi) \neq 0$. -/
def IsDistinguished (H : Subgroup G) (χ : H →* ℂ) (π : Representation ℂ G V) : Prop :=
  Nontrivial (HomSpace H π χ)

@[simp, grind =] theorem isDistinguished_iff (H : Subgroup G) (χ : H →* ℂ)
    (π : Representation ℂ G V) : IsDistinguished H χ π ↔ Nontrivial (HomSpace H π χ) := Iff.rfl

/-- Characterization of $(H, \chi)$-distinction via existence of a nonzero functional. -/
theorem isDistinguished_iff_exists_ne_zero (H : Subgroup G) (χ : H →* ℂ)
    (π : Representation ℂ G V) : IsDistinguished H χ π ↔ ∃ f : HomSpace H π χ, f ≠ 0 := by
  rw [isDistinguished_iff, nontrivial_iff_exists_ne (0 : HomSpace H π χ)]

/-- A representation $\pi$ is **$H$-distinguished** if
$\mathrm{Hom}_H(\pi, \mathbf{1}_H) \neq 0$. -/
def IsTrivDistinguished (H : Subgroup G) (π : Representation ℂ G V) : Prop :=
  IsDistinguished H 1 π

@[simp, grind =] theorem isTrivDistinguished_iff (H : Subgroup G) (π : Representation ℂ G V) :
    IsTrivDistinguished H π ↔ IsDistinguished H 1 π := Iff.rfl

/-- Representation equivalence induces a linear equivalence on $(H, \chi)$-Hom spaces. -/
def homSpaceEquivOfEquiv (H : Subgroup G) (χ : H →* ℂ)
    {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W} (e : π₁.Equiv π₂) :
    HomSpace H π₂ χ ≃ₗ[ℂ] HomSpace H π₁ χ where
  toFun f := f.comp (e.toIntertwiningMap.res H.subtype)
  invFun f := f.comp (e.symm.toIntertwiningMap.res H.subtype)
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  left_inv f := by apply Representation.IntertwiningMap.ext; ext w; simp [e.apply_symm_apply]
  right_inv f := by apply Representation.IntertwiningMap.ext; ext v; simp [e.symm_apply_apply]

/-- $(H, \chi)$-distinction is invariant under representation equivalences. -/
theorem isDistinguished_congr (H : Subgroup G) (χ : H →* ℂ)
    {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W} (e : π₁.Equiv π₂) :
    IsDistinguished H χ π₁ ↔ IsDistinguished H χ π₂ :=
  (homSpaceEquivOfEquiv H χ e).symm.toEquiv.nontrivial_congr

/-- Twisted coinvariant kernel $V(U, \chi) = \mathrm{Span}_{\mathbb{C}}\{\pi(u)v - \chi(u)v\}$. -/
def twistedCoinvariantsSubmodule (U : Subgroup G) (χ : U →* ℂ)
    (π : Representation ℂ G V) : Submodule ℂ V :=
  Submodule.span ℂ {w : V | ∃ (u : U) (v : V), w = π (u : G) v - χ u • v}

lemma twistedCoinvariantsSubmodule_def (U : Subgroup G) (χ : U →* ℂ)
    (π : Representation ℂ G V) :
    twistedCoinvariantsSubmodule U χ π =
      Submodule.span ℂ {w : V | ∃ (u : U) (v : V), w = π (u : G) v - χ u • v} := rfl

/-- Every generator $\pi(u)v - \chi(u)v$ lies in `twistedCoinvariantsSubmodule U χ π`. -/
theorem sub_mem_twistedCoinvariantsSubmodule (U : Subgroup G) (χ : U →* ℂ)
    (π : Representation ℂ G V) (u : U) (v : V) :
    π (u : G) v - χ u • v ∈ twistedCoinvariantsSubmodule U χ π :=
  Submodule.subset_span ⟨u, v, rfl⟩

/-- The twisted coinvariant quotient space $\pi_{U,\chi} = V / V(U, \chi)$. -/
abbrev twistedCoinvariants (U : Subgroup G) (χ : U →* ℂ) (π : Representation ℂ G V) : Type _ :=
  V ⧸ twistedCoinvariantsSubmodule U χ π

/-- Canonical quotient projection $V \to \pi_{U,\chi}$. -/
def twistedCoinvariantsMk (U : Subgroup G) (χ : U →* ℂ) (π : Representation ℂ G V) :
    V →ₗ[ℂ] twistedCoinvariants U χ π := (twistedCoinvariantsSubmodule U χ π).mkQ

/-- Universal property of twisted coinvariants:
$(\pi_{U,\chi})^\vee \simeq_{\mathbb{C}} \mathrm{Hom}_U(\pi, \chi)$. -/
def twistedCoinvariantsHomEquiv (U : Subgroup G) (χ : U →* ℂ) (π : Representation ℂ G V) :
    (twistedCoinvariants U χ π →ₗ[ℂ] ℂ) ≃ₗ[ℂ] HomSpace U π χ where
  toFun ℓ :=
    { toLinearMap := ℓ.comp (twistedCoinvariantsSubmodule U χ π).mkQ
      isIntertwining' u := LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply]
        have hzero : (twistedCoinvariantsSubmodule U χ π).mkQ (π (u : G) v - χ u • v) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (sub_mem_twistedCoinvariantsSubmodule U χ π u v)
        exact sub_eq_zero.mp (by simpa [map_sub, map_smul, smul_eq_mul] using congrArg ℓ hzero) }
  invFun f :=
    (twistedCoinvariantsSubmodule U χ π).liftQ f.toLinearMap <| by
      rw [twistedCoinvariantsSubmodule_def, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul]
      have hf := Representation.IntertwiningMap.isIntertwining (π.comp U.subtype) (charRep χ) f u v
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply,
        Representation.IntertwiningMap.toLinearMap_apply] at hf ⊢
      rw [hf, smul_eq_mul, sub_self]
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext v; rfl
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext v; rfl
  left_inv _ := by apply Submodule.linearMap_qext; ext v; rfl
  right_inv _ := by apply Representation.IntertwiningMap.ext; ext v; rfl

@[simp, grind =] lemma twistedCoinvariantsHomEquiv_apply (U : Subgroup G) (χ : U →* ℂ)
    (π : Representation ℂ G V) (ℓ : twistedCoinvariants U χ π →ₗ[ℂ] ℂ) (v : V) :
    twistedCoinvariantsHomEquiv U χ π ℓ v = ℓ (Submodule.Quotient.mk v) := rfl

@[simp, grind =] lemma twistedCoinvariantsHomEquiv_symm_apply (U : Subgroup G) (χ : U →* ℂ)
    (π : Representation ℂ G V) (f : HomSpace U π χ) (v : V) :
    (twistedCoinvariantsHomEquiv U χ π).symm f (Submodule.Quotient.mk v) =
      f v := rfl

/-- The stabilizer subgroup $\mathrm{Stab}_{N_G(U)}(\chi) \le G$ normalizing $U$ and fixing
$\chi$ under conjugation. -/
def charStabilizerSubgroup (U : Subgroup G) (χ : U →* ℂ) : Subgroup G where
  carrier := {g : G | (∀ u : U, g * (u : G) * g⁻¹ ∈ U) ∧ (∀ u : U, g⁻¹ * (u : G) * g ∈ U) ∧
    ∀ u : U, ∀ hu : g * (u : G) * g⁻¹ ∈ U, χ ⟨g * (u : G) * g⁻¹, hu⟩ = χ u}
  mul_mem' {a b} ha hb := by
    refine ⟨fun u ↦ by simpa [mul_assoc] using ha.1 ⟨b * (u : G) * b⁻¹, hb.1 u⟩,
      fun u ↦ by simpa [mul_assoc] using hb.2.1 ⟨a⁻¹ * (u : G) * a, ha.2.1 u⟩, fun u hu ↦ ?_⟩
    have h1 := hb.1 u; have h2 := ha.1 ⟨b * (u : G) * b⁻¹, h1⟩
    rw [show (⟨(a * b) * (u : G) * (a * b)⁻¹, hu⟩ : U) =
        ⟨a * (b * (u : G) * b⁻¹) * a⁻¹, h2⟩ from Subtype.ext (by group),
      ha.2.2 ⟨b * (u : G) * b⁻¹, h1⟩ h2, hb.2.2 u h1]
  one_mem' := ⟨fun u ↦ by simp, fun u ↦ by simp,
    fun u _ ↦ by congr 1; exact Subtype.ext (by group)⟩
  inv_mem' {g} hg := by
    refine ⟨fun u ↦ by simpa using hg.2.1 u, fun u ↦ by simpa using hg.1 u, fun u hu ↦ ?_⟩
    have hu' : g⁻¹ * (u : G) * g ∈ U := by simpa using hu
    have hconj := hg.1 ⟨g⁻¹ * (u : G) * g, hu'⟩
    have h := hg.2.2 ⟨g⁻¹ * (u : G) * g, hu'⟩ hconj
    rw [show (⟨g * (g⁻¹ * (u : G) * g) * g⁻¹, hconj⟩ : U) = u from Subtype.ext (by group)] at h
    rw [show (⟨g⁻¹ * (u : G) * g⁻¹⁻¹, hu⟩ : U) = ⟨g⁻¹ * (u : G) * g, hu'⟩ from
      Subtype.ext (by simp)]; exact h.symm

lemma charStabilizerSubgroup_def (U : Subgroup G) (χ : U →* ℂ) :
    (charStabilizerSubgroup U χ : Set G) =
      {g : G | (∀ u : U, g * (u : G) * g⁻¹ ∈ U) ∧ (∀ u : U, g⁻¹ * (u : G) * g ∈ U) ∧
        ∀ u : U, ∀ hu : g * (u : G) * g⁻¹ ∈ U, χ ⟨g * (u : G) * g⁻¹, hu⟩ = χ u} := rfl

/-- Induced action of $\mathrm{Stab}_{N_G(U)}(\chi)$ on $\pi_{U,\chi}$. -/
def twistedCoinvariantsAction (U : Subgroup G) (χ : U →* ℂ) (π : Representation ℂ G V) :
    Representation ℂ (charStabilizerSubgroup U χ) (twistedCoinvariants U χ π) :=
  Representation.quotient (π.comp (charStabilizerSubgroup U χ).subtype)
    (twistedCoinvariantsSubmodule U χ π) fun g ↦ by
      rw [twistedCoinvariantsSubmodule_def, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
        map_sub, map_smul]
      have hconj : (g : G) * (u : G) * (g : G)⁻¹ ∈ U := g.2.1 u
      have hact : π (g : G) (π (u : G) v) = π ((g : G) * (u : G) * (g : G)⁻¹) (π (g : G) v) := by
        rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply]
      rw [hact, ← g.2.2.2 u hconj]
      exact sub_mem_twistedCoinvariantsSubmodule U χ π ⟨_, hconj⟩ (π (g : G) v)

@[simp, grind =] lemma twistedCoinvariantsAction_mk (U : Subgroup G) (χ : U →* ℂ)
    (π : Representation ℂ G V) (g : charStabilizerSubgroup U χ) (v : V) :
    twistedCoinvariantsAction U χ π g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (π (g : G) v) := rfl
end DistinctionAndCoinvariants

section Whittaker
variable (R : Type*) [CommRing R]

/-- Standard generic unipotent character $\psi_r \colon N_r(R) \to \mathbb{C}$,
$u \mapsto \psi(\sum_{i=1}^{r-1} u_{i,i+1})$. -/
def genericUnipotentChar (r : ℕ) (ψ : AddChar R ℂ) :
    AutomorphicForm.maxUnipotentSubgroup R r →* ℂ where
  toFun u := ψ (AutomorphicForm.superdiagSum u.1.val)
  map_one' := by
    change ψ (AutomorphicForm.superdiagSum (1 : Matrix (Fin r) (Fin r) R)) = 1
    rw [AutomorphicForm.superdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by
    change ψ (AutomorphicForm.superdiagSum (u * v).1.val) =
      ψ (AutomorphicForm.superdiagSum u.1.val) * ψ (AutomorphicForm.superdiagSum v.1.val)
    rw [AutomorphicForm.superdiagSum_mul, AddChar.map_add_eq_mul]

@[simp, grind =] lemma genericUnipotentChar_apply (r : ℕ) (ψ : AddChar R ℂ)
    (u : AutomorphicForm.maxUnipotentSubgroup R r) :
    genericUnipotentChar R r ψ u = ψ (AutomorphicForm.superdiagSum u.1.val) := rfl

variable {R} {r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
/-- The Whittaker space $\mathrm{Wh}_{\psi_r}(\pi) = \mathrm{Hom}_{N_r}(\pi, \psi_r)$. -/
abbrev WhittakerSpace (ψ : AddChar R ℂ) (π : Representation ℂ (GL (Fin r) R) V) : Type _ :=
  HomSpace (AutomorphicForm.maxUnipotentSubgroup R r) π (genericUnipotentChar R r ψ)

/-- A representation $\pi$ of $\mathrm{GL}_r(R)$ is **$\psi$-generic** if
$\mathrm{Wh}_{\psi_r}(\pi)$ is nontrivial. -/
def IsGeneric (ψ : AddChar R ℂ) (π : Representation ℂ (GL (Fin r) R) V) : Prop :=
  Nontrivial (WhittakerSpace ψ π)

@[simp, grind =] theorem isGeneric_iff (ψ : AddChar R ℂ) (π : Representation ℂ (GL (Fin r) R) V) :
    IsGeneric ψ π ↔ Nontrivial (WhittakerSpace ψ π) := Iff.rfl

/-- Genericity is invariant under equivalences of representations. -/
theorem isGeneric_congr (ψ : AddChar R ℂ) {π₁ : Representation ℂ (GL (Fin r) R) V}
    {π₂ : Representation ℂ (GL (Fin r) R) W} (e : π₁.Equiv π₂) :
    IsGeneric ψ π₁ ↔ IsGeneric ψ π₂ :=
  isDistinguished_congr (AutomorphicForm.maxUnipotentSubgroup R r) (genericUnipotentChar R r ψ) e
end Whittaker

/-! ### Section 5: Unitarity, supercuspidality, square-integrability, temperedness, completions -/

section CanonicalPredicates

section UnitaryAndCompletion
variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A representation $\pi$ of $G$ on $V$ is **unitarizable** if $V$ admits a $G$-invariant
positive-definite Hermitian inner product (`InnerProductSpace.Core ℂ V`). -/
def IsUnitarySmooth (π : Representation ℂ G V) : Prop :=
  ∃ core : InnerProductSpace.Core ℂ V, ∀ (g : G) (v w : V),
    core.inner (π g v) (π g w) = core.inner v w

@[simp, grind =] theorem isUnitarySmooth_iff (π : Representation ℂ G V) :
    IsUnitarySmooth π ↔
      ∃ core : InnerProductSpace.Core ℂ V, ∀ (g : G) (v w : V),
        core.inner (π g v) (π g w) = core.inner v w := Iff.rfl

private theorem isUnitarySmooth_of_equiv {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W}
    (e : π₁.Equiv π₂) (h : IsUnitarySmooth π₁) : IsUnitarySmooth π₂ := by
  obtain ⟨core, hinv⟩ := h
  refine ⟨{
    inner := fun x y ↦ core.inner (e.symm x) (e.symm y)
    conj_inner_symm := fun _ _ ↦ core.conj_inner_symm _ _
    re_inner_nonneg := fun _ ↦ core.re_inner_nonneg _
    add_left := fun _ _ _ ↦ by rw [map_add]; exact core.add_left _ _ _
    smul_left := fun _ _ _ ↦ by rw [map_smul]; exact core.smul_left _ _ _
    definite := fun _ hx ↦ e.symm.injective (by rw [map_zero]; exact core.definite _ hx) },
    fun g x y ↦ ?_⟩
  change core.inner (e.symm (π₂ g x)) (e.symm (π₂ g y)) = core.inner (e.symm x) (e.symm y)
  have h1 : e.symm (π₂ g x) = π₁ g (e.symm x) :=
    Representation.IntertwiningMap.isIntertwining π₂ π₁ e.symm.toIntertwiningMap g x
  have h2 : e.symm (π₂ g y) = π₁ g (e.symm y) :=
    Representation.IntertwiningMap.isIntertwining π₂ π₁ e.symm.toIntertwiningMap g y
  rw [h1, h2]; exact hinv g (e.symm x) (e.symm y)

/-- Unitarizability transfers along representation equivalences. -/
theorem isUnitarySmooth_congr {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W}
    (e : π₁.Equiv π₂) : IsUnitarySmooth π₁ ↔ IsUnitarySmooth π₂ :=
  ⟨isUnitarySmooth_of_equiv e, isUnitarySmooth_of_equiv e.symm⟩

/-- A continuous unitary representation $\pi_{\mathcal{H}}$ of $G$ on a Hilbert space $\mathcal{H}$
is a **Hilbert completion** of $\pi$ on $V$ if there is a dense $G$-equivariant embedding
$\iota \colon V \hookrightarrow \mathcal{H}$. -/
def IsHilbertCompletionOf
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Representation ℂ G V) (πH : ContRepresentation ℂ G H) : Prop :=
  πH.IsUnitary ∧ ∃ ι : V →ₗ[ℂ] H, Function.Injective ι ∧ Dense (Set.range ι) ∧
    ∀ (g : G) (v : V), πH g (ι v) = ι (π g v)

@[simp, grind =] theorem isHilbertCompletionOf_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Representation ℂ G V) (πH : ContRepresentation ℂ G H) :
    IsHilbertCompletionOf π πH ↔
      πH.IsUnitary ∧ ∃ ι : V →ₗ[ℂ] H, Function.Injective ι ∧ Dense (Set.range ι) ∧
        ∀ (g : G) (v : V), πH g (ι v) = ι (π g v) := Iff.rfl
end UnitaryAndCompletion

section TopFieldPredicates
variable {F : Type u} [Field F] [TopologicalSpace F]
variable {r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Group equivalence $\mathrm{GL}_m(F) \simeq^* \mathrm{GL}_n(F)$ induced by `h : m = n`. -/
def glCastEquiv {m n : ℕ} (h : m = n) : GL (Fin m) F ≃* GL (Fin n) F :=
  Equiv.reindexGL (finCongr h) F

/-- A smooth representation $\pi$ of $\mathrm{GL}_r(F)$ is **supercuspidal** if all proper
standard two-block normalized Jacquet modules vanish. -/
def IsSupercuspidal (π : Representation ℂ (GL (Fin r) F) V) : Prop :=
  π.IsSmooth ∧ ∀ (a b : ℕ), 0 < a → 0 < b → ∀ (h : a + b = r),
    Representation.IsSupercuspidalAlong (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
      (π.comp (glCastEquiv h).toMonoidHom)

@[simp, grind =] theorem isSupercuspidal_iff (π : Representation ℂ (GL (Fin r) F) V) :
    IsSupercuspidal π ↔
      π.IsSmooth ∧ ∀ (a b : ℕ), 0 < a → 0 < b → ∀ (h : a + b = r),
        Representation.IsSupercuspidalAlong (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
          (π.comp (glCastEquiv h).toMonoidHom) := Iff.rfl

/-- Characterization of `IsSupercuspidal` via vanishing (`Subsingleton`) of proper Jacquet
modules. -/
theorem isSupercuspidal_iff_jacquet_eq_zero (π : Representation ℂ (GL (Fin r) F) V) :
    IsSupercuspidal π ↔
      π.IsSmooth ∧ ∀ (a b : ℕ), 0 < a → 0 < b → (h : a + b = r) →
        Subsingleton (Representation.Coinvariants
          ((π.comp (glCastEquiv h).toMonoidHom).comp
            (Representation.unipotentRad (twoBlockParabolic F a b)
              (twoBlockLeviProj F a b)).subtype)) := by
  simp only [isSupercuspidal_iff, Representation.isSupercuspidalAlong_iff]

/-- Supercuspidality is invariant under representation equivalences. -/
theorem isSupercuspidal_congr {π₁ : Representation ℂ (GL (Fin r) F) V}
    {π₂ : Representation ℂ (GL (Fin r) F) W} (e : π₁.Equiv π₂) :
    IsSupercuspidal π₁ ↔ IsSupercuspidal π₂ := by
  rw [isSupercuspidal_iff, isSupercuspidal_iff, e.isSmooth_iff]
  exact and_congr_right fun _ ↦ forall₅_congr fun a b _ _ h ↦
    (e.res (glCastEquiv h).toMonoidHom).isSupercuspidalAlong_iff

/-- All smooth matrix coefficients of $\pi$ have modulus descending to an $L^p$-function on
$\mathrm{GL}_r(F) / Z(\mathrm{GL}_r(F))$ with respect to a Haar measure. -/
def MatrixCoeffModCenterLp (π : Representation ℂ (GL (Fin r) F) V) (p : ℝ≥0∞) : Prop :=
  let _ : MeasurableSpace (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) := borel _
  ∃ μ : Measure (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)),
    μ.IsHaarMeasure ∧
    ∀ (v : V) (φ : π.dual.smoothSubmodule),
      ∃ f : (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) → ℝ,
        (∀ g : GL (Fin r) F, f (QuotientGroup.mk g) = ‖Representation.smoothMatrixCoeff π v φ g‖) ∧
        MeasureTheory.MemLp f p μ

lemma matrixCoeffModCenterLp_def (π : Representation ℂ (GL (Fin r) F) V) (p : ℝ≥0∞) :
    MatrixCoeffModCenterLp π p =
      (let _ : MeasurableSpace (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) := borel _
       ∃ μ : Measure (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)),
         μ.IsHaarMeasure ∧
         ∀ (v : V) (φ : π.dual.smoothSubmodule),
           ∃ f : (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) → ℝ,
             (∀ g : GL (Fin r) F,
               f (QuotientGroup.mk g) = ‖Representation.smoothMatrixCoeff π v φ g‖) ∧
             MeasureTheory.MemLp f p μ) := rfl

private theorem matrixCoeffModCenterLp_of_equiv [IsTopologicalRing F]
    {π₁ : Representation ℂ (GL (Fin r) F) V} {π₂ : Representation ℂ (GL (Fin r) F) W}
    (e : π₁.Equiv π₂) (p : ℝ≥0∞) (h : MatrixCoeffModCenterLp π₁ p) :
    MatrixCoeffModCenterLp π₂ p := by
  obtain ⟨μ, hμ, hlp⟩ := h
  refine ⟨μ, hμ, fun w ψ ↦ ?_⟩
  obtain ⟨f, hf, hmem⟩ := hlp (e.symm w) (e.toIntertwiningMap.smoothDualMap ψ)
  refine ⟨f, fun g ↦ ?_, hmem⟩
  have hmc := congrFun
    (Representation.smoothMatrixCoeff_intertwiningMap e.toIntertwiningMap (e.symm w) ψ) g
  rw [show e.toIntertwiningMap (e.symm w) = w from e.apply_symm_apply w] at hmc
  rw [hf g, hmc]

/-- `MatrixCoeffModCenterLp` is invariant under equivalences of representations. -/
theorem matrixCoeffModCenterLp_congr [IsTopologicalRing F]
    {π₁ : Representation ℂ (GL (Fin r) F) V} {π₂ : Representation ℂ (GL (Fin r) F) W}
    (e : π₁.Equiv π₂) (p : ℝ≥0∞) :
    MatrixCoeffModCenterLp π₁ p ↔ MatrixCoeffModCenterLp π₂ p :=
  ⟨matrixCoeffModCenterLp_of_equiv e p, matrixCoeffModCenterLp_of_equiv e.symm p⟩

/-- A smooth representation $\pi$ of $\mathrm{GL}_r(F)$ is **square-integrable** (discrete
series) if it is smooth, irreducible, unitarizable, and its matrix coefficients lie in $L^2$. -/
def IsSquareIntegrable (π : Representation ℂ (GL (Fin r) F) V) : Prop :=
  π.IsSmooth ∧ π.IsIrreducible ∧ IsUnitarySmooth π ∧ MatrixCoeffModCenterLp π 2

@[simp, grind =] theorem isSquareIntegrable_iff (π : Representation ℂ (GL (Fin r) F) V) :
    IsSquareIntegrable π ↔
      π.IsSmooth ∧ π.IsIrreducible ∧ IsUnitarySmooth π ∧ MatrixCoeffModCenterLp π 2 := Iff.rfl

/-- Every square-integrable representation is unitarizable. -/
theorem IsSquareIntegrable.isUnitarySmooth {π : Representation ℂ (GL (Fin r) F) V}
    (h : IsSquareIntegrable π) : IsUnitarySmooth π := h.2.2.1

/-- A smooth representation $\pi$ of $\mathrm{GL}_r(F)$ is **tempered** if it is smooth,
irreducible, unitarizable, and its matrix coefficients lie in $L^{2+\varepsilon}$ for every
$\varepsilon > 0$. -/
def IsTempered (π : Representation ℂ (GL (Fin r) F) V) : Prop :=
  π.IsSmooth ∧ π.IsIrreducible ∧ IsUnitarySmooth π ∧
    ∀ ε : ℝ≥0, 0 < ε → MatrixCoeffModCenterLp π (2 + (ε : ℝ≥0∞))

@[simp, grind =] theorem isTempered_iff (π : Representation ℂ (GL (Fin r) F) V) :
    IsTempered π ↔
      π.IsSmooth ∧ π.IsIrreducible ∧ IsUnitarySmooth π ∧
        ∀ ε : ℝ≥0, 0 < ε → MatrixCoeffModCenterLp π (2 + (ε : ℝ≥0∞)) := Iff.rfl

/-- Every tempered representation is unitarizable. -/
theorem IsTempered.isUnitarySmooth {π : Representation ℂ (GL (Fin r) F) V}
    (h : IsTempered π) : IsUnitarySmooth π := h.2.2.1

/-- Temperedness is invariant under equivalences of representations. -/
theorem isTempered_congr [IsTopologicalRing F] {π₁ : Representation ℂ (GL (Fin r) F) V}
    {π₂ : Representation ℂ (GL (Fin r) F) W} (e : π₁.Equiv π₂) :
    IsTempered π₁ ↔ IsTempered π₂ := by
  rw [isTempered_iff, isTempered_iff, e.isSmooth_iff, isUnitarySmooth_congr e]
  have hirr : π₁.IsIrreducible ↔ π₂.IsIrreducible := by
    let iso : Subrepresentation π₁ ≃o Subrepresentation π₂ :=
      { toFun W := ⟨W.toSubmodule.map e.toLinearMap, fun g _ ↦ by
          rintro ⟨v, hv, rfl⟩
          exact ⟨π₁ g v, W.apply_mem_toSubmodule g hv,
            Representation.IntertwiningMap.isIntertwining π₁ π₂ e.toIntertwiningMap g v⟩⟩
        invFun W := ⟨W.toSubmodule.map e.symm.toLinearMap, fun g _ ↦ by
          rintro ⟨w, hw, rfl⟩
          exact ⟨π₂ g w, W.apply_mem_toSubmodule g hw,
            Representation.IntertwiningMap.isIntertwining π₂ π₁ e.symm.toIntertwiningMap g w⟩⟩
        left_inv W := Subrepresentation.toSubmodule_injective <| by ext v; simp [Submodule.mem_map]
        right_inv W := Subrepresentation.toSubmodule_injective <| by ext w; simp [Submodule.mem_map]
        map_rel_iff' := fun {W₁ W₂} ↦
          ⟨fun hle v hv ↦ by obtain ⟨v', hv', heq⟩ := hle ⟨v, hv, rfl⟩
                             exact (e.injective heq) ▸ hv', Submodule.map_mono⟩ }
    exact OrderIso.isSimpleOrder_iff iso
  rw [hirr]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ε _ ↦ matrixCoeffModCenterLp_congr e (2 + (ε : ℝ≥0∞))
end TopFieldPredicates

section LocalFieldPredicates
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An irreducible smooth representation $\pi$ of $\mathrm{GL}_r(F)$ is **essentially
square-integrable** if some real twist $\nu^s \pi$ has $L^2$ matrix coefficients modulo center. -/
def IsEssentiallySquareIntegrable (π : Representation ℂ (GL (Fin r) F) V) : Prop :=
  π.IsSmooth ∧ π.IsIrreducible ∧ ∃ s : ℝ, MatrixCoeffModCenterLp (nuTwist (s : ℂ) π) 2

@[simp, grind =] theorem isEssentiallySquareIntegrable_iff (π : Representation ℂ (GL (Fin r) F) V) :
    IsEssentiallySquareIntegrable π ↔
      π.IsSmooth ∧ π.IsIrreducible ∧ ∃ s : ℝ, MatrixCoeffModCenterLp (nuTwist (s : ℂ) π) 2 :=
  Iff.rfl

/-- Every square-integrable representation is essentially square-integrable ($s = 0$). -/
theorem IsSquareIntegrable.isEssentiallySquareIntegrable {π : Representation ℂ (GL (Fin r) F) V}
    (h : IsSquareIntegrable π) : IsEssentiallySquareIntegrable π :=
  ⟨h.1, h.2.1, 0, by simpa using h.2.2.2⟩
end LocalFieldPredicates

section BundledDual
/-- Universe-bundled representation of $\mathrm{GL}_r(F)$ on a carrier in `Type u`. -/
structure GLRep (F : Type u) [Field F] (r : ℕ) where
  /-- Underlying complex vector space carrier. -/
  Carrier : Type u
  /-- Additive commutative group structure on `Carrier`. -/
  addCommGroup : AddCommGroup Carrier
  /-- Complex vector space structure on `Carrier`. -/
  module : Module ℂ Carrier
  /-- Group representation $\mathrm{GL}_r(F) \to \mathrm{Aut}_{\mathbb{C}}(\mathrm{Carrier})$. -/
  rep : Representation ℂ (GL (Fin r) F) Carrier

attribute [instance] GLRep.addCommGroup GLRep.module

/-- Bundled smooth representation of $\mathrm{GL}_r(F)$ as a subtype of `GLRep F r`. -/
abbrev SmoothGLRep (F : Type u) [Field F] [TopologicalSpace F] (r : ℕ) : Type (u + 1) :=
  { π : GLRep F r // π.rep.IsSmooth }

/-- Equivalence relation of representation isomorphism on bundled tempered representations. -/
def temperedSetoid (F : Type u) [Field F] [TopologicalSpace F] (r : ℕ) :
    Setoid { π : SmoothGLRep F r // π.1.rep.IsIrreducible ∧ IsTempered π.1.rep } where
  r π₁ π₂ := Nonempty (π₁.1.1.rep.Equiv π₂.1.1.rep)
  iseqv := ⟨fun π ↦ ⟨Representation.Equiv.refl π.1.1.rep⟩,
    fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The tempered dual $\Pi_{\mathrm{temp}}(\mathrm{GL}_r(F))$: isomorphism classes of irreducible
tempered smooth representations of $\mathrm{GL}_r(F)$. -/
def TemperedDual (F : Type u) [Field F] [TopologicalSpace F] (r : ℕ) : Type (u + 1) :=
  Quotient (temperedSetoid F r)

/-- Canonical quotient map to `TemperedDual F r`. -/
def TemperedDual.mk {F : Type u} [Field F] [TopologicalSpace F] {r : ℕ}
    (π : { π : SmoothGLRep F r // π.1.rep.IsIrreducible ∧ IsTempered π.1.rep }) :
    TemperedDual F r := Quotient.mk (temperedSetoid F r) π

/-- Two representatives define the same class in `TemperedDual F r` iff they are equivalent. -/
theorem TemperedDual.mk_eq_iff {F : Type u} [Field F] [TopologicalSpace F] {r : ℕ}
    (π₁ π₂ : { π : SmoothGLRep F r // π.1.rep.IsIrreducible ∧ IsTempered π.1.rep }) :
    TemperedDual.mk π₁ = TemperedDual.mk π₂ ↔ Nonempty (π₁.1.1.rep.Equiv π₂.1.1.rep) :=
  Quotient.eq (r := temperedSetoid F r)
end BundledDual
end CanonicalPredicates

/-! ### Section 6: Whittaker--Schwartz space $\mathcal{C}_r$ -/

section WhittakerSchwartz

/-- Diagonal matrix constructor $\mathrm{diag}(a_1, \dots, a_r) \in \mathrm{GL}_r(R)$. -/
def diagUnit {R : Type*} [CommRing R] {r : ℕ} (a : Fin r → Rˣ) : GL (Fin r) R where
  val := Matrix.diagonal fun i ↦ (a i : R)
  inv := Matrix.diagonal fun i ↦ (((a i)⁻¹ : Rˣ) : R)
  val_inv := by
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  inv_val := by
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp

lemma diagUnit_def {R : Type*} [CommRing R] {r : ℕ} (a : Fin r → Rˣ) :
    (diagUnit a).val = Matrix.diagonal fun i ↦ (a i : R) := rfl

section GLInt
variable (F : Type u) [Field F] [ValuativeRel F]

/-- Maximal compact open subgroup $K_r = \mathrm{GL}_r(\mathcal{O}_F) \le \mathrm{GL}_r(F)$. -/
def glIntCompactSubgroup (r : ℕ) : Subgroup (GL (Fin r) F) where
  carrier := {k : GL (Fin r) F | (∀ i j, k.val i j ∈ 𝒪[F]) ∧ ∀ i j, k.inv i j ∈ 𝒪[F]}
  mul_mem' {a b} ha hb := ⟨fun i j ↦ by
      change (a.val * b.val) i j ∈ 𝒪[F]
      rw [Matrix.mul_apply]; exact sum_mem fun m _ ↦ mul_mem (ha.1 i m) (hb.1 m j),
    fun i j ↦ by
      change (b.inv * a.inv) i j ∈ 𝒪[F]
      rw [Matrix.mul_apply]; exact sum_mem fun m _ ↦ mul_mem (hb.2 i m) (ha.2 m j)⟩
  one_mem' := ⟨fun i j ↦ by by_cases h : i = j <;> simp [h],
    fun i j ↦ by by_cases h : i = j <;> simp [h]⟩
  inv_mem' {k} hk := ⟨hk.2, hk.1⟩

variable {F} in
@[simp, grind =] lemma mem_glIntCompactSubgroup_iff {r : ℕ} {k : GL (Fin r) F} :
    k ∈ glIntCompactSubgroup F r ↔
      (∀ i j, k.val i j ∈ 𝒪[F]) ∧ ∀ i j, k.inv i j ∈ 𝒪[F] := Iff.rfl
end GLInt

section LocalFieldSchwartz
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The maximal compact subgroup `glIntCompactSubgroup F r` is open in `GL (Fin r) F`. -/
theorem isOpen_glIntCompactSubgroup (r : ℕ) :
    IsOpen ((glIntCompactSubgroup F r : Subgroup (GL (Fin r) F)) : Set (GL (Fin r) F)) := by
  have hset : (glIntCompactSubgroup F r : Set (GL (Fin r) F)) =
      (⋂ i : Fin r, ⋂ j : Fin r, (fun g : GL (Fin r) F ↦ g.val i j) ⁻¹' (𝒪[F] : Set F)) ∩
      (⋂ i : Fin r, ⋂ j : Fin r, (fun g : GL (Fin r) F ↦ g.inv i j) ⁻¹' (𝒪[F] : Set F)) := by
    ext g; simp [mem_glIntCompactSubgroup_iff]
  rw [hset]
  refine IsOpen.inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      Valuation.isOpen_integer.preimage ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val : Continuous fun g : GL (Fin r) F ↦ g.val))))
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      Valuation.isOpen_integer.preimage ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_coe_inv : Continuous fun g : GL (Fin r) F ↦ g.inv))))

/-- The maximal compact subgroup `glIntCompactSubgroup F r` is compact in `GL (Fin r) F`. -/
theorem isCompact_glIntCompactSubgroup (r : ℕ) :
    IsCompact ((glIntCompactSubgroup F r : Subgroup (GL (Fin r) F)) : Set (GL (Fin r) F)) := by
  have hcomp_O : IsCompact (𝒪[F] : Set F) := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have hcomp_M : IsCompact {M : Matrix (Fin r) (Fin r) F | ∀ i j, M i j ∈ 𝒪[F]} := by
    have heq : {M : Matrix (Fin r) (Fin r) F | ∀ i j, M i j ∈ 𝒪[F]} =
        Set.pi Set.univ fun _ : Fin r ↦ Set.pi Set.univ fun _ : Fin r ↦ (𝒪[F] : Set F) := by
      ext M; exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i (Set.mem_univ i) j (Set.mem_univ j)⟩
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hcomp_O
  have hsub : (glIntCompactSubgroup F r : Set (GL (Fin r) F)) =
      Units.embedProduct (Matrix (Fin r) (Fin r) F) ⁻¹'
        ({M | ∀ i j, M i j ∈ 𝒪[F]} ×ˢ (MulOpposite.op '' {M | ∀ i j, M i j ∈ 𝒪[F]})) := by
    ext g
    simp only [SetLike.mem_coe, mem_glIntCompactSubgroup_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_image, Units.embedProduct_apply]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨g.inv, h, rfl⟩, fun ⟨M, hM, hop⟩ ↦ ?_⟩
    have hMeq : M = g.inv := MulOpposite.op_injective hop; exact hMeq ▸ hM
  rw [hsub]
  exact Units.isClosedEmbedding_embedProduct.isProperMap.isCompact_preimage
    (hcomp_M.prod (hcomp_M.image MulOpposite.continuous_op))

/-- Logarithmic height $\ell(a) = \sum_{i=1}^r |\log |a_i|_F|$ on the diagonal torus $A_r$. -/
noncomputable def diagLogHeight {r : ℕ} (a : Fin r → Fˣ) : ℝ :=
  ∑ i : Fin r, |Real.log ((TauCeti.normalizedAbsoluteValue F (a i : F) : ℚ≥0) : ℝ)|

lemma diagLogHeight_def {r : ℕ} (a : Fin r → Fˣ) :
    diagLogHeight F a =
      ∑ i : Fin r, |Real.log ((TauCeti.normalizedAbsoluteValue F (a i : F) : ℚ≥0) : ℝ)| := rfl

/-- Nonnegativity of `diagLogHeight`. -/
theorem diagLogHeight_nonneg {r : ℕ} (a : Fin r → Fˣ) : 0 ≤ diagLogHeight F a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Borel modular character $\delta_r(a) = \prod_{1 \le i < j \le r} |a_i / a_j|_F$. -/
noncomputable def borelModularChar {r : ℕ} (a : Fin r → Fˣ) : ℝ≥0 :=
  ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
    ((TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) : ℚ≥0) : ℝ≥0)

lemma borelModularChar_def {r : ℕ} (a : Fin r → Fˣ) :
    borelModularChar F a =
      ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        ((TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) : ℚ≥0) : ℝ≥0) := rfl

/-- Positivity of `borelModularChar`. -/
theorem borelModularChar_pos {r : ℕ} (a : Fin r → Fˣ) : (0 : ℝ) < (borelModularChar F a : ℝ) := by
  rw [borelModularChar_def, NNReal.coe_prod]
  refine Finset.prod_pos fun i _ ↦ ?_; rw [NNReal.coe_prod]; refine Finset.prod_pos fun j _ ↦ ?_
  have hq : (0 : ℚ≥0) < TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) :=
    (TauCeti.normalizedAbsoluteValue F).pos (div_ne_zero (a i).ne_zero (a j).ne_zero)
  have hnn : (0 : ℝ≥0) <
      ((TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) : ℚ≥0) : ℝ≥0) := by
    exact_mod_cast hq
  exact_mod_cast hnn

/-- Delorme's Whittaker--Schwartz space $\mathcal{C}_r = \mathcal{C}(N_r \backslash
\mathrm{GL}_r(F), \psi_r)$ of right compact-open invariant, $(N_r, \psi_r)$-equivariant
functions satisfying all rapid-decay seminorm bounds. -/
noncomputable def whittakerSchwartzSubmodule (r : ℕ) (ψ : AddChar F ℂ) :
    Submodule ℂ (GL (Fin r) F → ℂ) where
  carrier :=
    {f : GL (Fin r) F → ℂ |
      (∃ K : OpenSubgroup (GL (Fin r) F), IsCompact (K : Set (GL (Fin r) F)) ∧
        ∀ x ∈ K, ∀ g : GL (Fin r) F, f (g * x) = f g) ∧
      (∀ (u : AutomorphicForm.maxUnipotentSubgroup F r) (g : GL (Fin r) F),
        f ((u : GL (Fin r) F) * g) = genericUnipotentChar F r ψ u * f g) ∧
      ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (a : Fin r → Fˣ) (k : glIntCompactSubgroup F r),
          (Real.sqrt (borelModularChar F a : ℝ))⁻¹ *
            (1 + diagLogHeight F a) ^ d * ‖f (diagUnit a * (k : GL (Fin r) F))‖ ≤ C}
  zero_mem' :=
    ⟨⟨⟨glIntCompactSubgroup F r, isOpen_glIntCompactSubgroup F r⟩,
      isCompact_glIntCompactSubgroup F r, fun _ _ _ ↦ rfl⟩,
     fun _ _ ↦ by simp, fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩
  add_mem' := by
    rintro f₁ f₂ ⟨⟨K₁, hK₁, hR₁⟩, hL₁, hB₁⟩ ⟨⟨K₂, hK₂, hR₂⟩, hL₂, hB₂⟩
    refine ⟨⟨K₁ ⊓ K₂, hK₁.of_isClosed_subset (K₁ ⊓ K₂).isClosed (fun _ hx ↦ hx.1),
      fun x hx g ↦ by simp only [Pi.add_apply, hR₁ x hx.1 g, hR₂ x hx.2 g]⟩,
      fun u g ↦ by simp only [Pi.add_apply, hL₁ u g, hL₂ u g, mul_add], fun d ↦ ?_⟩
    obtain ⟨C₁, hC₁, hb₁⟩ := hB₁ d; obtain ⟨C₂, hC₂, hb₂⟩ := hB₂ d
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun a k ↦ ?_⟩
    have hw : 0 ≤ (Real.sqrt (borelModularChar F a : ℝ))⁻¹ * (1 + diagLogHeight F a) ^ d :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (pow_nonneg (by linarith [diagLogHeight_nonneg F a]) d)
    have hle := mul_le_mul_of_nonneg_left
      (norm_add_le (f₁ (diagUnit a * (k : GL (Fin r) F))) (f₂ (diagUnit a * (k : GL (Fin r) F)))) hw
    rw [mul_add] at hle; exact hle.trans (add_le_add (hb₁ a k) (hb₂ a k))
  smul_mem' := by
    rintro c f ⟨⟨K, hK, hR⟩, hL, hB⟩
    refine ⟨⟨K, hK, fun x hx g ↦ by simp only [Pi.smul_apply, hR x hx g]⟩,
      fun u g ↦ by simp only [Pi.smul_apply, smul_eq_mul, hL u g]; ring, fun d ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := hB d
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun a k ↦ ?_⟩
    rw [show ‖(c • f) (diagUnit a * (k : GL (Fin r) F))‖ =
        ‖c‖ * ‖f (diagUnit a * (k : GL (Fin r) F))‖ from norm_smul c _]
    calc _ = ‖c‖ * ((Real.sqrt (borelModularChar F a : ℝ))⁻¹ * (1 + diagLogHeight F a) ^ d *
            ‖f (diagUnit a * (k : GL (Fin r) F))‖) := by ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hb a k) (norm_nonneg c)

variable {F} in
@[simp, grind =] theorem mem_whittakerSchwartzSubmodule_iff {r : ℕ} {ψ : AddChar F ℂ}
    {f : GL (Fin r) F → ℂ} :
    f ∈ whittakerSchwartzSubmodule F r ψ ↔
      (∃ K : OpenSubgroup (GL (Fin r) F), IsCompact (K : Set (GL (Fin r) F)) ∧
        ∀ x ∈ K, ∀ g : GL (Fin r) F, f (g * x) = f g) ∧
      (∀ (u : AutomorphicForm.maxUnipotentSubgroup F r) (g : GL (Fin r) F),
        f ((u : GL (Fin r) F) * g) = genericUnipotentChar F r ψ u * f g) ∧
      ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (a : Fin r → Fˣ) (k : glIntCompactSubgroup F r),
          (Real.sqrt (borelModularChar F a : ℝ))⁻¹ *
            (1 + diagLogHeight F a) ^ d * ‖f (diagUnit a * (k : GL (Fin r) F))‖ ≤ C := Iff.rfl
end LocalFieldSchwartz
end WhittakerSchwartz

/-! ### Section 7: Nontriviality and separation witnesses -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses for `IsDistinguished` on `Multiplicative ℤ`:
the trivial character is `(⊤, 1)`-distinguished, whereas the sign character is not. -/
theorem exists_isDistinguished_and_not :
    IsDistinguished (⊤ : Subgroup (Multiplicative ℤ)) 1 (charRep (1 : Multiplicative ℤ →* ℂ)) ∧
    ¬ IsDistinguished (⊤ : Subgroup (Multiplicative ℤ)) 1
      (charRep ({ toFun := fun n ↦ ((-1 : ℂ) ^ (Multiplicative.toAdd n))
                  map_one' := by simp
                  map_mul' := fun a b ↦ by simp [zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)] } :
        Multiplicative ℤ →* ℂ)) := by
  constructor
  · rw [isDistinguished_iff_exists_ne_zero]
    refine ⟨{ toLinearMap := LinearMap.id
              isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ by simp }, fun h ↦ ?_⟩
    have h1 := congrArg (fun f : HomSpace (⊤ : Subgroup (Multiplicative ℤ))
      (charRep (1 : Multiplicative ℤ →* ℂ)) 1 ↦ f 1) h; simp at h1
  · rw [isDistinguished_iff_exists_ne_zero]
    rintro ⟨f, hf⟩; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro z
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ f
      (⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_top _⟩ : (⊤ : Subgroup (Multiplicative ℤ))) z
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, zpow_one, neg_mul, one_mul, MonoidHom.one_apply, map_neg] at h1
    have hfz : f z = 0 :=
      (mul_eq_zero.mp (show (2 : ℂ) * f z = 0 by linear_combination -h1)).resolve_left (by norm_num)
    simpa [Representation.IntertwiningMap.coe_zero] using hfz

/-- Positive and negative `[Nontrivial]` witnesses for `IsUnitarySmooth` on `Multiplicative ℤ`:
the trivial character is unitarizable, whereas $n \mapsto 2^n$ is not. -/
theorem exists_isUnitarySmooth_and_not :
    IsUnitarySmooth (charRep (1 : Multiplicative ℤ →* ℂ)) ∧
    ¬ IsUnitarySmooth (charRep ({ toFun := fun n ↦ ((2 : ℂ) ^ (Multiplicative.toAdd n))
                                  map_one' := by simp
                                  map_mul' := fun a b ↦ by
                                    simp [zpow_add₀ (show (2 : ℂ) ≠ 0 by norm_num)] } :
        Multiplicative ℤ →* ℂ)) := by
  constructor
  · refine ⟨{
      inner := fun x y ↦ starRingEnd ℂ x * y
      conj_inner_symm := fun x y ↦ by simp [mul_comm]
      re_inner_nonneg := fun x ↦ by rw [mul_comm, Complex.mul_conj]; exact Complex.normSq_nonneg x
      add_left := fun x y z ↦ by simp [add_mul]
      smul_left := fun x y c ↦ by simp [mul_assoc]
      definite := fun x hx ↦ by
        rw [mul_comm, Complex.mul_conj] at hx
        exact Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hx) }, fun _ _ _ ↦ by simp⟩
  · rintro ⟨core, hinv⟩
    have h1 := hinv (Multiplicative.ofAdd (1 : ℤ)) 1 1
    simp only [charRep_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one, mul_one] at h1
    have hsmul : core.inner (2 : ℂ) (2 : ℂ) = 4 * core.inner 1 1 := by
      have hL := core.smul_left (1 : ℂ) 2 2
      have hR : core.inner 1 ((2 : ℂ) • (1 : ℂ)) = (2 : ℂ) * core.inner 1 1 := by
        have hsym := core.conj_inner_symm ((2 : ℂ) • (1 : ℂ)) 1
        rw [core.smul_left 1 1 2] at hsym
        have hconj := congrArg (starRingEnd ℂ) hsym
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_ofNat] at hconj
        rw [core.conj_inner_symm] at hconj; exact hconj
      simp only [smul_eq_mul, mul_one, map_ofNat] at hL hR; rw [hL, hR]; ring
    rw [hsmul] at h1
    exact one_ne_zero (core.definite 1
      ((mul_eq_zero.mp (show (3 : ℂ) * core.inner 1 1 = 0 by linear_combination h1)).resolve_left
        (by norm_num)))

/-- Concrete `[Nontrivial]` witness for `IsGeneric`: on $\mathrm{GL}_1(\mathbb{Q})$, every
one-dimensional character `charRep χ` is $\psi$-generic for every additive character $\psi$. -/
theorem exists_isGeneric_gl1 (ψ : AddChar ℚ ℂ) (χ : GL (Fin 1) ℚ →* ℂ) :
    IsGeneric ψ (charRep χ) := by
  rw [isGeneric_iff, nontrivial_iff_exists_ne 0]
  refine ⟨{ toLinearMap := LinearMap.id
            isIntertwining' := fun u ↦ LinearMap.ext fun z ↦ ?_ }, fun h ↦ ?_⟩
  · have hu1 : u.1 = 1 := by
      apply Units.ext; ext i j; fin_cases i; fin_cases j; exact u.2.1 0 0 rfl
    simp only [LinearMap.comp_apply, LinearMap.id_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype, charRep_apply, hu1, map_one, genericUnipotentChar_apply]
    rw [show AutomorphicForm.superdiagSum ((1 : GL (Fin 1) ℚ).val) = 0 from
      AutomorphicForm.superdiagSum_one ℚ 1, AddChar.map_zero_eq_one, one_mul]; rfl
  · have h1 := congrArg (fun f : WhittakerSpace ψ (charRep χ) ↦ f 1) h; simp at h1
end Witnesses

end PadicGL
