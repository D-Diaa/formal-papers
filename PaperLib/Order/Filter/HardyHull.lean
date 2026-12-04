module

public import PaperLib.Order.Filter.HardySubfield
public import PaperLib.RingTheory.Valuation.OmegaFree

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexified Germ Rings, Hardy Valuations, Perfect Hulls, and Iterated Logarithms

Building on `PaperLib.Order.Filter.HardySubfield` and
`PaperLib.RingTheory.Valuation.OmegaFree`, this module develops the germ-level infrastructure for
Hardy fields and second-order linear differential equations at $+\infty$:

1. **Complexified germ subrings, complex exponentials, and germ dominance**
   (`eventuallyContSubring`, `germRe`, `germIm`, `germOfReal`, `germImagI`, `germAbs`,
   `complexGermDeriv`, `complexGermExp`, `complexifyGermSubring`, `GermAsympLE`, `GermAsympLT`,
   `GermAsympEquiv`, `GermAsympSim`, `RealGermAsympLE`, `RealGermAsympLT`, `RealGermAsympEquiv`,
   `RealGermAsympSim`): complex decomposition $z = \Re z + (\Im z)\mathrm{i}$, Euler's identity for
   $\mathrm{e}^{\phi\mathrm{i}}$, and field inversion in $H[\mathrm{i}]$.
2. **Canonical valuation, Rosenlicht's $H$-asymptoticity theorem, and Bourbaki's $H$-field theorem**
   (`germDeriv_eq_zero_iff_mem_constHardySubring`, `IsHardySubfield.hasSmallDerivation`,
   `IsHardySubfield.isHAsymptoticField`, `IsHardyField.constantSubfield_eq_range`,
   `IsHardyField.isHField`, `IsHardySubfield.realGermAsympLE_iff_asympLE`): every Rosenlicht Hardy
   subfield is $H$-asymptotic with small derivation under `ValuationSubring.archimedean`, and every
   Bourbaki Hardy field containing $\mathbb{R}$ is an $H$-field with constant subfield $\mathbb{R}$.
3. **Hardian germs, perfect and $\mathrm{d}$-perfect hulls, iterated logarithms, and shifts**
   (`IsHardian`, `IsHHardian`, `IsPerfectlyHHardian`, `IsPerfectlyHardian`, `hardySubfieldGen`,
   `hardyAdjoin`, `perfectHull`, `IsDiffAlgebraicOver`, `dPerfectHull`, `IsPerfectHardySubfield`,
   `IsDPerfectHardySubfield`, `hardyAdjoinReal`, `hardyRealClosure`,
   `IsLiouvilleClosedHardyField`, `hardyLiouvilleClosure`, `ratFuncHardySubring`,
   `leHardySubring`, `iteratedLogGerm`, `iteratedLogGamma`, `iteratedLogLambda`,
   `iteratedLogOmega`, `germShift`, `hardyShift`): Zorn characterization of $\mathrm{E}(H)$,
   $\omega(\lambda_n) = \omega_n = \sum_{k=0}^n \gamma_k^2$, and shift invariance $H \circ (x + d)$.

## Main declarations

- `Filter.Germ.eventuallyContSubring`, `Filter.Germ.germRe`, `Filter.Germ.germIm`,
  `Filter.Germ.germOfReal`, `Filter.Germ.germImagI`, `Filter.Germ.germAbs`,
  `Filter.Germ.complexGermDeriv`, `Filter.Germ.complexGermExp`,
  `Filter.Germ.complexifyGermSubring`, `Filter.Germ.GermAsympLE`, `Filter.Germ.GermAsympLT`,
  `Filter.Germ.GermAsympEquiv`, `Filter.Germ.GermAsympSim`, `Filter.Germ.RealGermAsympLE`,
  `Filter.Germ.RealGermAsympLT`, `Filter.Germ.RealGermAsympEquiv`, `Filter.Germ.RealGermAsympSim`.
- `Filter.Germ.germDeriv_eq_zero_iff_mem_constHardySubring`,
  `Filter.Germ.IsHardySubfield.hasSmallDerivation`,
  `Filter.Germ.IsHardySubfield.isHAsymptoticField`,
  `Filter.Germ.IsHardyField.constantSubfield_eq_range`, `Filter.Germ.IsHardyField.isHField`,
  `Filter.Germ.IsHardySubfield.realGermAsympLE_iff_asympLE`.
- `Filter.Germ.IsHardian`, `Filter.Germ.IsHHardian`, `Filter.Germ.IsPerfectlyHHardian`,
  `Filter.Germ.IsPerfectlyHardian`, `Filter.Germ.hardySubfieldGen`, `Filter.Germ.hardyAdjoin`,
  `Filter.Germ.perfectHull`, `Filter.Germ.IsDiffAlgebraicOver`, `Filter.Germ.dPerfectHull`,
  `Filter.Germ.IsPerfectHardySubfield`, `Filter.Germ.IsDPerfectHardySubfield`,
  `Filter.Germ.hardyAdjoinReal`, `Filter.Germ.hardyRealClosure`,
  `Filter.Germ.IsLiouvilleClosedHardyField`, `Filter.Germ.hardyLiouvilleClosure`,
  `Filter.Germ.ratFuncHardySubring`, `Filter.Germ.leHardySubring`.
- `Filter.Germ.iteratedLogGerm`, `Filter.Germ.iteratedLogGamma`, `Filter.Germ.iteratedLogLambda`,
  `Filter.Germ.iteratedLogOmega`, `Filter.Germ.omega_iteratedLogLambda_eq`,
  `Filter.Germ.germShift`, `Filter.Germ.hardyShift`,
  `Filter.Germ.IsHardySubfield.isHardySubfield_hardyShift`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace Filter.Germ

/-! ### 1. Complexified germ rings, complex exponentials, and germ dominance -/

/-- The subring $\mathcal{C} := \mathcal{C}^0$ of eventually continuous real germs at $+\infty$. -/
abbrev eventuallyContSubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  eventuallyContDiffOrderSubring 0

/-- Real-part additive homomorphism $\Re : \mathrm{Germ}(\mathrm{atTop}, \mathbb{C}) \to+
\mathrm{Germ}(\mathrm{atTop}, \mathbb{R})$. -/
def germRe : Germ (α := ℝ) atTop ℂ →+ Germ (α := ℝ) atTop ℝ where
  toFun z := z.map Complex.re
  map_zero' := by
    have h0 : (0 : Germ (α := ℝ) atTop ℂ) = ↑(0 : ℂ) := rfl
    rw [h0, Germ.map_const, Complex.zero_re]; rfl
  map_add' z w := by
    induction z, w using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_add, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.add_re (f t) (g t))

/-- Imaginary-part additive homomorphism $\Im : \mathrm{Germ}(\mathrm{atTop}, \mathbb{C}) \to+
\mathrm{Germ}(\mathrm{atTop}, \mathbb{R})$. -/
def germIm : Germ (α := ℝ) atTop ℂ →+ Germ (α := ℝ) atTop ℝ where
  toFun z := z.map Complex.im
  map_zero' := by
    have h0 : (0 : Germ (α := ℝ) atTop ℂ) = ↑(0 : ℂ) := rfl
    rw [h0, Germ.map_const, Complex.zero_im]; rfl
  map_add' z w := by
    induction z, w using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_add, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.add_im (f t) (g t))

/-- Canonical ring embedding $\iota_{\mathbb{R}} : \mathrm{Germ}(\mathrm{atTop}, \mathbb{R}) \to+*
\mathrm{Germ}(\mathrm{atTop}, \mathbb{C})$. -/
def germOfReal : Germ (α := ℝ) atTop ℝ →+* Germ (α := ℝ) atTop ℂ where
  toFun x := x.map Complex.ofReal
  map_one' := by
    have h1 : (1 : Germ (α := ℝ) atTop ℝ) = ↑(1 : ℝ) := rfl
    rw [h1, Germ.map_const, Complex.ofReal_one]; rfl
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_mul, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.ofReal_mul (f t) (g t))
  map_zero' := by
    have h0 : (0 : Germ (α := ℝ) atTop ℝ) = ↑(0 : ℝ) := rfl
    rw [h0, Germ.map_const, Complex.ofReal_zero]; rfl
  map_add' x y := by
    induction x, y using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_add, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.ofReal_add (f t) (g t))

/-- The imaginary unit germ $\mathrm{i} \in \mathrm{Germ}(\mathrm{atTop}, \mathbb{C})$. -/
def germImagI : Germ (α := ℝ) atTop ℂ :=
  (↑Complex.I : Germ (α := ℝ) atTop ℂ)

/-- Modulus map $|z| : \mathrm{Germ}(\mathrm{atTop}, \mathbb{C}) \to
\mathrm{Germ}(\mathrm{atTop}, \mathbb{R})$. -/
noncomputable def germAbs (z : Germ (α := ℝ) atTop ℂ) : Germ (α := ℝ) atTop ℝ :=
  z.map norm

/-- Pointwise derivative on complex germs $\mathrm{Germ}(\mathrm{atTop}, \mathbb{C})$. -/
noncomputable def complexGermDeriv (z : Germ (α := ℝ) atTop ℂ) : Germ (α := ℝ) atTop ℂ :=
  z.map' deriv fun _ _ hfg ↦
    (eventually_eventuallyEq_nhds_of_eventuallyEq_atTop hfg).mono fun _ ht ↦ ht.deriv_eq

/-- Pointwise complex exponential $\mathrm{e}^z$ on $\mathrm{Germ}(\mathrm{atTop}, \mathbb{C})$. -/
noncomputable def complexGermExp (z : Germ (α := ℝ) atTop ℂ) : Germ (α := ℝ) atTop ℂ :=
  z.map Complex.exp

@[simp] theorem germRe_coe (f : ℝ → ℂ) :
    germRe (f : Germ (α := ℝ) atTop ℂ) = ((Complex.re ∘ f) : Germ (α := ℝ) atTop ℝ) :=
  Germ.map_coe Complex.re f

@[simp] theorem germIm_coe (f : ℝ → ℂ) :
    germIm (f : Germ (α := ℝ) atTop ℂ) = ((Complex.im ∘ f) : Germ (α := ℝ) atTop ℝ) :=
  Germ.map_coe Complex.im f

@[simp] theorem germOfReal_coe (f : ℝ → ℝ) :
    germOfReal (f : Germ (α := ℝ) atTop ℝ) = ((Complex.ofReal ∘ f) : Germ (α := ℝ) atTop ℂ) :=
  Germ.map_coe Complex.ofReal f

@[simp] theorem germAbs_coe (f : ℝ → ℂ) :
    germAbs (f : Germ (α := ℝ) atTop ℂ) = ((norm ∘ f) : Germ (α := ℝ) atTop ℝ) :=
  Germ.map_coe norm f

@[simp] theorem complexGermExp_coe (f : ℝ → ℂ) :
    complexGermExp (f : Germ (α := ℝ) atTop ℂ) =
      ((Complex.exp ∘ f) : Germ (α := ℝ) atTop ℂ) :=
  Germ.map_coe Complex.exp f

@[simp] theorem germRe_ofReal (x : Germ (α := ℝ) atTop ℝ) : germRe (germOfReal x) = x := by
  induction x using Germ.inductionOn with
  | h f =>
    rw [germOfReal_coe, germRe_coe]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.ofReal_re (f t))

@[simp] theorem germIm_ofReal (x : Germ (α := ℝ) atTop ℝ) : germIm (germOfReal x) = 0 := by
  induction x using Germ.inductionOn with
  | h f =>
    rw [germOfReal_coe, germIm_coe]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.ofReal_im (f t))

@[simp] theorem germRe_imagI : germRe germImagI = 0 := by
  change (↑Complex.I : Germ (α := ℝ) atTop ℂ).map Complex.re = 0
  rw [Germ.map_const, Complex.I_re]
  rfl

@[simp] theorem germIm_imagI : germIm germImagI = 1 := by
  change (↑Complex.I : Germ (α := ℝ) atTop ℂ).map Complex.im = 1
  rw [Germ.map_const, Complex.I_im]
  rfl

@[simp] theorem germImagI_sq : germImagI ^ 2 = -1 := by
  have hI : germImagI = ((fun _ : ℝ ↦ Complex.I) : Germ (α := ℝ) atTop ℂ) := rfl
  rw [sq, hI, ← Germ.coe_mul]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Complex.I_mul_I)

private lemma germRe_ofReal_mul_I (x : Germ (α := ℝ) atTop ℝ) :
    germRe (germOfReal x * germImagI) = 0 := by
  induction x using Germ.inductionOn with
  | h f =>
    have hI : germImagI = ((fun _ : ℝ ↦ Complex.I) : Germ (α := ℝ) atTop ℂ) := rfl
    rw [germOfReal_coe, hI, ← Germ.coe_mul, germRe_coe]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ by simp)

private lemma germIm_ofReal_mul_I (x : Germ (α := ℝ) atTop ℝ) :
    germIm (germOfReal x * germImagI) = x := by
  induction x using Germ.inductionOn with
  | h f =>
    have hI : germImagI = ((fun _ : ℝ ↦ Complex.I) : Germ (α := ℝ) atTop ℂ) := rfl
    rw [germOfReal_coe, hI, ← Germ.coe_mul, germIm_coe]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ by simp)

/-- Cartesian decomposition $z = \iota_{\mathbb{R}}(\Re z) + \iota_{\mathbb{R}}(\Im z)\mathrm{i}$
in $\mathrm{Germ}(\mathrm{atTop}, \mathbb{C})$. -/
theorem germOfReal_re_add_im_mul_I (z : Germ (α := ℝ) atTop ℂ) :
    germOfReal (germRe z) + germOfReal (germIm z) * germImagI = z := by
  induction z using Germ.inductionOn with
  | h f =>
    have hI : germImagI = ((fun _ : ℝ ↦ Complex.I) : Germ (α := ℝ) atTop ℂ) := rfl
    rw [germRe_coe, germIm_coe, germOfReal_coe, germOfReal_coe, hI, ← Germ.coe_mul,
      ← Germ.coe_add]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.re_add_im (f t))

@[simp] theorem complexGermExp_zero : complexGermExp 0 = 1 := by
  have h0 : (0 : Germ (α := ℝ) atTop ℂ) = ↑(0 : ℂ) := rfl
  rw [h0, complexGermExp, Germ.map_const, Complex.exp_zero]
  rfl

theorem complexGermExp_add (z w : Germ (α := ℝ) atTop ℂ) :
    complexGermExp (z + w) = complexGermExp z * complexGermExp w := by
  induction z, w using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add, complexGermExp_coe, complexGermExp_coe, complexGermExp_coe,
      ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.exp_add (f t) (g t))

theorem isUnit_complexGermExp (z : Germ (α := ℝ) atTop ℂ) : IsUnit (complexGermExp z) :=
  ⟨⟨complexGermExp z, complexGermExp (-z),
    (complexGermExp_add z (-z)).symm.trans (by rw [add_neg_cancel, complexGermExp_zero]),
    (complexGermExp_add (-z) z).symm.trans (by rw [neg_add_cancel, complexGermExp_zero])⟩, rfl⟩

/-- Euler's formula $\mathrm{e}^{\phi\mathrm{i}} = \cos\phi + (\sin\phi)\mathrm{i}$ on germs. -/
theorem complexGermExp_mul_I (φ : Germ (α := ℝ) atTop ℝ) :
    complexGermExp (germOfReal φ * germImagI) =
      germOfReal (φ.map Real.cos) + germOfReal (φ.map Real.sin) * germImagI := by
  induction φ using Germ.inductionOn with
  | h f =>
    have hI : germImagI = ((fun _ : ℝ ↦ Complex.I) : Germ (α := ℝ) atTop ℂ) := rfl
    rw [germOfReal_coe, hI, ← Germ.coe_mul, complexGermExp_coe, Germ.map_coe, Germ.map_coe,
      germOfReal_coe, germOfReal_coe, ← Germ.coe_mul, ← Germ.coe_add]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply]
      rw [Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.exp_mul_I (f t))

/-- Complexified subring $S[\mathrm{i}] := \{z \mid \Re z \in S \wedge \Im z \in S\} \subseteq
\mathrm{Germ}(\mathrm{atTop}, \mathbb{C})$ associated with a real germ subring $S$. -/
def complexifyGermSubring (S : Subring (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℂ) where
  carrier := {z | germRe z ∈ S ∧ germIm z ∈ S}
  zero_mem' := ⟨by rw [map_zero]; exact S.zero_mem, by rw [map_zero]; exact S.zero_mem⟩
  one_mem' := by
    have h1 : (1 : Germ (α := ℝ) atTop ℂ) = germOfReal 1 := (map_one germOfReal).symm
    change germRe 1 ∈ S ∧ germIm 1 ∈ S
    rw [h1, germRe_ofReal, germIm_ofReal]
    exact ⟨S.one_mem, S.zero_mem⟩
  add_mem' {z w} hz hw := ⟨by rw [map_add]; exact S.add_mem hz.1 hw.1,
    by rw [map_add]; exact S.add_mem hz.2 hw.2⟩
  neg_mem' {z} hz := ⟨by rw [map_neg]; exact S.neg_mem hz.1,
    by rw [map_neg]; exact S.neg_mem hz.2⟩
  mul_mem' {z w} hz hw := by
    have hre : germRe (z * w) = germRe z * germRe w - germIm z * germIm w := by
      induction z, w using Germ.inductionOn₂ with
      | h f g =>
        rw [← Germ.coe_mul, germRe_coe, germRe_coe, germRe_coe, germIm_coe, germIm_coe,
          ← Germ.coe_mul, ← Germ.coe_mul, ← Germ.coe_sub]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.mul_re (f t) (g t))
    have him : germIm (z * w) = germRe z * germIm w + germIm z * germRe w := by
      induction z, w using Germ.inductionOn₂ with
      | h f g =>
        rw [← Germ.coe_mul, germIm_coe, germRe_coe, germIm_coe, germIm_coe, germRe_coe,
          ← Germ.coe_mul, ← Germ.coe_mul, ← Germ.coe_add]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ Complex.mul_im (f t) (g t))
    exact ⟨hre ▸ S.sub_mem (S.mul_mem hz.1 hw.1) (S.mul_mem hz.2 hw.2),
      him ▸ S.add_mem (S.mul_mem hz.1 hw.2) (S.mul_mem hz.2 hw.1)⟩

@[simp] theorem mem_complexifyGermSubring_iff {S : Subring (Germ (α := ℝ) atTop ℝ)}
    {z : Germ (α := ℝ) atTop ℂ} :
    z ∈ complexifyGermSubring S ↔ germRe z ∈ S ∧ germIm z ∈ S :=
  Iff.rfl

/-- If $H$ is a Rosenlicht Hardy subfield, then $H[\mathrm{i}]$ is closed under multiplicative
inversion of nonzero complex germs (`z * w = 1` for some `w ∈ H[i]`). -/
theorem IsHardySubfield.inv_mem_complexify {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) {z : Germ (α := ℝ) atTop ℂ}
    (hz : z ∈ complexifyGermSubring H) (hne : z ≠ 0) :
    ∃ w ∈ complexifyGermSubring H, z * w = 1 := by
  let _ : Field H := hH.toField
  let _ : LinearOrder H := hH.toLinearOrder
  let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
  let a : H := ⟨germRe z, hz.1⟩
  let b : H := ⟨germIm z, hz.2⟩
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    apply hne
    rw [← germOfReal_re_add_im_mul_I z]
    have ha0 : germRe z = 0 := congrArg Subtype.val h0.1
    have hb0 : germIm z = 0 := congrArg Subtype.val h0.2
    rw [ha0, hb0, map_zero, zero_mul, add_zero]
  have hnorm_pos : (0 : H) < a ^ 2 + b ^ 2 := by
    rcases hab_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  let r : Germ (α := ℝ) atTop ℝ := ((a ^ 2 + b ^ 2 : H) : Germ (α := ℝ) atTop ℝ)⁻¹
  have hr_mem : r ∈ H := hH.inv_mem (a ^ 2 + b ^ 2).2
  have hr_mul : (germRe z ^ 2 + germIm z ^ 2) * r = 1 :=
    hH.mul_inv_cancel (a ^ 2 + b ^ 2).2 (Subtype.coe_ne_coe.mpr hnorm_pos.ne')
  let w : Germ (α := ℝ) atTop ℂ :=
    germOfReal (germRe z * r) - germOfReal (germIm z * r) * germImagI
  refine ⟨w, ?_, ?_⟩
  · have hre_w : germRe w = germRe z * r := by
      dsimp only [w]
      rw [map_sub, germRe_ofReal, germRe_ofReal_mul_I, sub_zero]
    have him_w : germIm w = -(germIm z * r) := by
      dsimp only [w]
      rw [map_sub, germIm_ofReal, germIm_ofReal_mul_I, zero_sub]
    exact ⟨hre_w ▸ H.mul_mem hz.1 hr_mem, him_w ▸ H.neg_mem (H.mul_mem hz.2 hr_mem)⟩
  · conv_lhs => rw [← germOfReal_re_add_im_mul_I z]
    dsimp only [w]
    have hprod_alg :
        (germOfReal (germRe z) + germOfReal (germIm z) * germImagI) *
            (germOfReal (germRe z * r) - germOfReal (germIm z * r) * germImagI) =
          (germOfReal (germRe z) * germOfReal (germRe z * r) -
              germOfReal (germIm z) * germOfReal (germIm z * r) * germImagI ^ 2) +
            (germOfReal (germIm z) * germOfReal (germRe z * r) -
              germOfReal (germRe z) * germOfReal (germIm z * r)) * germImagI := by
      ring
    rw [hprod_alg, germImagI_sq]
    have h1 :
        germOfReal (germRe z) * germOfReal (germRe z * r) -
            germOfReal (germIm z) * germOfReal (germIm z * r) * -1 +
          (germOfReal (germIm z) * germOfReal (germRe z * r) -
            germOfReal (germRe z) * germOfReal (germIm z * r)) * germImagI =
          germOfReal ((germRe z ^ 2 + germIm z ^ 2) * r) := by
      simp only [map_mul, map_add, map_pow]
      ring
    rw [h1, hr_mul, map_one]

/-- Complex germ dominance $f \preceq g$: $|f| \le c |g|$ for some $c \in \mathbb{R}^{>0}$. -/
def GermAsympLE (f g : Germ (α := ℝ) atTop ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ germAbs f ≤ ↑c * germAbs g

/-- Strict complex germ dominance $f \prec g$: $g$ is a unit and $|f| \le c |g|$ for all $c > 0$.
-/
def GermAsympLT (f g : Germ (α := ℝ) atTop ℂ) : Prop :=
  IsUnit g ∧ ∀ c : ℝ, 0 < c → germAbs f ≤ ↑c * germAbs g

/-- Complex germ asymptotic equivalence $f \asymp g$. -/
def GermAsympEquiv (f g : Germ (α := ℝ) atTop ℂ) : Prop :=
  GermAsympLE f g ∧ GermAsympLE g f

/-- Strong complex germ asymptoticity $f \sim g$ ($f - g \prec g$). -/
def GermAsympSim (f g : Germ (α := ℝ) atTop ℂ) : Prop :=
  GermAsympLT (f - g) g

/-- Real germ dominance $f \preceq g$. -/
def RealGermAsympLE (f g : Germ (α := ℝ) atTop ℝ) : Prop :=
  GermAsympLE (germOfReal f) (germOfReal g)

/-- Strict real germ dominance $f \prec g$. -/
def RealGermAsympLT (f g : Germ (α := ℝ) atTop ℝ) : Prop :=
  GermAsympLT (germOfReal f) (germOfReal g)

/-- Real germ asymptotic equivalence $f \asymp g$. -/
def RealGermAsympEquiv (f g : Germ (α := ℝ) atTop ℝ) : Prop :=
  GermAsympEquiv (germOfReal f) (germOfReal g)

/-- Strong real germ asymptoticity $f \sim g$. -/
def RealGermAsympSim (f g : Germ (α := ℝ) atTop ℝ) : Prop :=
  GermAsympSim (germOfReal f) (germOfReal g)

/-! ### 2. Canonical Hardy valuation, Rosenlicht's theorem, and $H$-field structure -/

/-- A germ $f \in \mathcal{C}^{<\infty}$ satisfies `germDeriv f = 0` iff $f \in \mathbb{R}$
(`constHardySubring`). -/
theorem germDeriv_eq_zero_iff_mem_constHardySubring {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) :
    germDeriv f = 0 ↔ f ∈ constHardySubring := by
  refine ⟨fun hd0 ↦ ?_, ?_⟩
  · induction f using Germ.inductionOn with
    | h g =>
      obtain ⟨a, ha⟩ := (coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi.mp hf) 1
      obtain ⟨b, hb⟩ := eventually_atTop.mp (Germ.coe_eq.mp hd0)
      let M : ℝ := max a b + 1
      have hMa : a < M := by dsimp [M]; linarith [le_max_left a b]
      have hMb : b ≤ M := by dsimp [M]; linarith [le_max_right a b]
      have hconst : ∀ t ≥ M, g t = g M := by
        intro t ht
        have hsub : Icc M t ⊆ Ioi a := fun s hs ↦ lt_of_lt_of_le hMa hs.1
        have hdiff : ∀ s ∈ Icc M t, HasDerivWithinAt g 0 (Icc M t) s := by
          intro s hs
          have hda : DifferentiableAt ℝ g s :=
            (ha.contDiffAt (Ioi_mem_nhds (hsub hs))).differentiableAt one_ne_zero
          have hd_zero : deriv g s = 0 := hb s (le_trans hMb hs.1)
          exact (hda.hasDerivAt.congr_deriv hd_zero).hasDerivWithinAt
        have hnorm := (convex_Icc M t).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
          (C := 0) (fun _ _ ↦ norm_zero.le) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
        exact hnorm
      exact ⟨g M, Germ.coe_eq.mpr (eventually_atTop.mpr ⟨M, fun t ht ↦ (hconst t ht).symm⟩)⟩
  · rintro ⟨c, rfl⟩
    exact germDeriv_const c

private lemma hardy_asympLT_one_iff_forall_nat_inv {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) {x : H} :
    let _ : Field H := hH.toField
    let _ : LinearOrder H := hH.toLinearOrder
    let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
    AsymptoticValuedField.AsympLT (ValuationSubring.archimedean H) x 1 ↔
      ∀ n : ℕ, n ≠ 0 → |x| < (n : H)⁻¹ := by
  let _ : Field H := hH.toField
  let _ : LinearOrder H := hH.toLinearOrder
  let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
  change AsymptoticValuedField.AsympLT (ValuationSubring.archimedean H) x 1 ↔
    ∀ n : ℕ, n ≠ 0 → |x| < (n : H)⁻¹
  rw [AsymptoticValuedField.asympLT_one_iff]
  refine ⟨fun ⟨_, hm⟩ ↦ ValuationSubring.mem_maximalIdeal_archimedean_iff.mp hm, fun h ↦ ?_⟩
  have hx : x ∈ ValuationSubring.archimedean H := ⟨1, by simpa using (h 1 one_ne_zero).le⟩
  exact ⟨hx, ValuationSubring.mem_maximalIdeal_archimedean_iff.mpr h⟩

/-- Every Rosenlicht Hardy subfield $H$ has small derivation with respect to
`ValuationSubring.archimedean H`. -/
theorem IsHardySubfield.hasSmallDerivation {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) :
    let _ : Field H := hH.toField
    let _ : LinearOrder H := hH.toLinearOrder
    let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
    AsymptoticValuedField.HasSmallDerivation (ValuationSubring.archimedean H)
      hH.toDifferential.deriv := by
  let _ : Field H := hH.toField
  let _ : LinearOrder H := hH.toLinearOrder
  let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
  change AsymptoticValuedField.HasSmallDerivation (ValuationSubring.archimedean H)
    hH.toDifferential.deriv
  let 𝒪 := ValuationSubring.archimedean H
  let d := hH.toDifferential.deriv
  rw [AsymptoticValuedField.hasSmallDerivation_iff]
  intro x hx
  have hx_bound : |x| < (1 : H) := by
    simpa using (hardy_asympLT_one_iff_forall_nat_inv hH).mp hx 1 one_ne_zero
  refine (hardy_asympLT_one_iff_forall_nat_inv hH).mpr ?_
  intro m hm0
  by_contra hnot_lt
  push Not at hnot_lt
  have hcase : (m : H)⁻¹ ≤ d x ∨ (m : H)⁻¹ ≤ d (-x) := by
    rcases _root_.le_total (0 : H) (d x) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at hnot_lt
    · right; rw [map_neg]; rwa [abs_of_nonpos h0] at hnot_lt
  have bound_contra : ∀ z : H, |z| < 1 → (m : H)⁻¹ ≤ d z → False := by
    rintro ⟨z, hz_mem⟩ hz_lt hdz_ge
    induction z using Germ.inductionOn with
    | h g =>
      obtain ⟨a, ha⟩ := (coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi.mp
        (hH.le_eventuallySmooth hz_mem)) 1
      have h1_lt : (g : Germ (α := ℝ) atTop ℝ) < 1 := (abs_lt.mp hz_lt).2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hcast : (((m : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = ↑((m : ℝ)⁻¹) := by
        change ((m : H) : Germ (α := ℝ) atTop ℝ)⁻¹ = ↑((m : ℝ)⁻¹)
        have hm_cast : ((m : H) : Germ (α := ℝ) atTop ℝ) = ↑(m : ℝ) := by simp
        rw [hm_cast, Germ.const_inv]
      have hderiv_ev : ∀ᶠ t in atTop, (m : ℝ)⁻¹ ≤ deriv g t := by
        have hval : (↑((m : ℝ)⁻¹) : Germ (α := ℝ) atTop ℝ) ≤
            germDeriv (g : Germ (α := ℝ) atTop ℝ) := by
          rwa [← hcast]
        rcases eq_or_lt_of_le hdz_ge with heq | hlt
        · have heq' : (↑((m : ℝ)⁻¹) : Germ (α := ℝ) atTop ℝ) =
              (deriv g : Germ (α := ℝ) atTop ℝ) :=
            hcast.symm.trans (congrArg Subtype.val heq)
          exact (Germ.coe_eq.mp heq').mono fun _ ht ↦ ht.le
        · have hcast_mem : (↑((m : ℝ)⁻¹) : Germ (α := ℝ) atTop ℝ) ∈ H :=
            hcast ▸ ((m : H)⁻¹ : H).2
          exact ((hH.coe_lt_coe_iff hcast_mem (hH.germDeriv_mem hz_mem)).mp
            (lt_of_le_of_ne hval (by
              intro h; apply hlt.ne; ext; exact hcast.trans h))).mono fun _ ht ↦ ht.le
      have hg_lt1 : ∀ᶠ t in atTop, g t < 1 :=
        (hH.coe_lt_coe_iff hz_mem H.one_mem).mp h1_lt
      obtain ⟨b, hb⟩ := eventually_atTop.mp (hderiv_ev.and hg_lt1)
      let T : ℝ := max a b + 1
      have hTa : a < T := by dsimp [T]; linarith [le_max_left a b]
      have hTb : b ≤ T := by dsimp [T]; linarith [le_max_right a b]
      let u : ℝ → ℝ := fun s ↦ g s - (m : ℝ)⁻¹ * s
      have hu_cont : ContinuousOn u (Ici T) := by
        refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
        exact ha.continuousOn.mono fun s hs ↦ lt_of_lt_of_le hTa hs
      have hu_diff : DifferentiableOn ℝ u (interior (Ici T)) := by
        rw [interior_Ici]
        intro s hs
        have hda : DifferentiableAt ℝ g s :=
          (ha.contDiffAt (Ioi_mem_nhds (lt_trans hTa hs))).differentiableAt one_ne_zero
        exact (hda.sub (differentiableAt_id.const_mul (m : ℝ)⁻¹)).differentiableWithinAt
      have hu_deriv : ∀ s ∈ interior (Ici T), 0 ≤ deriv u s := by
        rw [interior_Ici]
        intro s hs
        have hda : DifferentiableAt ℝ g s :=
          (ha.contDiffAt (Ioi_mem_nhds (lt_trans hTa hs))).differentiableAt one_ne_zero
        have hd_eq : deriv u s = deriv g s - (m : ℝ)⁻¹ :=
          ((hda.hasDerivAt.sub ((hasDerivAt_id s).const_mul (m : ℝ)⁻¹)).congr_deriv
            (by ring)).deriv
        rw [hd_eq]
        linarith [(hb s (le_trans hTb hs.le)).1]
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici T) hu_cont hu_diff hu_deriv
      let t₁ : ℝ := T + m * (2 + |g T|)
      have ht₁_ge : T ≤ t₁ := by
        dsimp [t₁]
        have : 0 ≤ (m : ℝ) * (2 + |g T|) := mul_nonneg hm_pos.le (by positivity)
        linarith
      have hle_u : u T ≤ u t₁ := hmono (le_rfl : T ∈ Ici T) ht₁_ge ht₁_ge
      have hgt1_lt : g t₁ < 1 := (hb t₁ (le_trans hTb ht₁_ge)).2
      have hcancel : (m : ℝ)⁻¹ * (t₁ - T) = 2 + |g T| := by
        dsimp [t₁]
        rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      have hgt_ge : g T + (2 + |g T|) ≤ g t₁ := by
        rw [mul_sub] at hcancel
        dsimp [u] at hle_u
        linarith
      have habs_gT : -|g T| ≤ g T := neg_abs_le (g T)
      linarith
  rcases hcase with h1 | h2
  · exact bound_contra x hx_bound h1
  · exact bound_contra (-x) (by rwa [abs_neg]) h2

private lemma cast_nat_inv_germ {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardySubfield H)
    (n : ℕ) :
    let _ : Field H := hH.toField
    (((n : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = ↑((n : ℝ)⁻¹) := by
  let _ : Field H := hH.toField
  change ((n : H) : Germ (α := ℝ) atTop ℝ)⁻¹ = ↑((n : ℝ)⁻¹)
  have hn : ((n : H) : Germ (α := ℝ) atTop ℝ) = ↑(n : ℝ) := by simp
  rw [hn, Germ.const_inv]

private lemma deriv_neg_of_pos_asympLT_one_hardy {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) :
    let _ : Field H := hH.toField
    let _ : LinearOrder H := hH.toLinearOrder
    let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
    ∀ x : H, 0 < x →
      AsymptoticValuedField.AsympLT (ValuationSubring.archimedean H) x 1 →
        hH.toDifferential.deriv x < 0 := by
  let _ : Field H := hH.toField
  let _ : LinearOrder H := hH.toLinearOrder
  let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
  change ∀ x : H, 0 < x →
    AsymptoticValuedField.AsympLT (ValuationSubring.archimedean H) x 1 →
      hH.toDifferential.deriv x < 0
  rintro ⟨x, hx_mem⟩ hx_pos hx_lt
  have hx_inf := (hardy_asympLT_one_iff_forall_nat_inv hH).mp hx_lt
  by_contra hge
  push Not at hge
  induction x using Germ.inductionOn with
  | h g =>
    obtain ⟨a, ha⟩ := (coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi.mp
      (hH.le_eventuallySmooth hx_mem)) 1
    have hg_pos : ∀ᶠ t in atTop, 0 < g t := (hH.coe_lt_coe_iff H.zero_mem hx_mem).mp hx_pos
    have hd_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv g t := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact (Germ.coe_eq.mp (congrArg Subtype.val heq.symm)).mono fun _ ht ↦ ht.ge
      · exact ((hH.coe_lt_coe_iff H.zero_mem (hH.germDeriv_mem hx_mem)).mp hlt).mono
          fun _ ht ↦ ht.le
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hg_pos.and hd_nonneg)
    let T : ℝ := max a b + 1
    have hTa : a < T := by dsimp [T]; linarith [le_max_left a b]
    have hTb : b ≤ T := by dsimp [T]; linarith [le_max_right a b]
    have hcont : ContinuousOn g (Ici T) := ha.continuousOn.mono fun s hs ↦ lt_of_lt_of_le hTa hs
    have hdiff : DifferentiableOn ℝ g (interior (Ici T)) := by
      rw [interior_Ici]
      intro s hs
      exact ((ha.contDiffAt (Ioi_mem_nhds (lt_trans hTa hs))).differentiableAt
        one_ne_zero).differentiableWithinAt
    have hder_ge : ∀ s ∈ interior (Ici T), 0 ≤ deriv g s := by
      rw [interior_Ici]; exact fun s hs ↦ (hb s (le_trans hTb hs.le)).2
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici T) hcont hdiff hder_ge
    have hgT_pos : 0 < g T := (hb T hTb).1
    obtain ⟨n, hn⟩ := exists_nat_gt (g T)⁻¹
    have hn_pos_real : (0 : ℝ) < n := lt_trans (inv_pos.mpr hgT_pos) hn
    have hn0 : n ≠ 0 := by exact_mod_cast hn_pos_real.ne'
    have hinv_lt : (n : ℝ)⁻¹ < g T := inv_lt_of_inv_lt₀ hgT_pos hn
    have hlt_n := (abs_lt.mp (hx_inf n hn0)).2
    have hcast_eq : (((n : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = ↑((n : ℝ)⁻¹) :=
      cast_nat_inv_germ hH n
    have hcast_mem : (↑((n : ℝ)⁻¹) : Germ (α := ℝ) atTop ℝ) ∈ H := hcast_eq ▸ ((n : H)⁻¹).2
    have hlt_ev : ∀ᶠ t in atTop, g t < (n : ℝ)⁻¹ :=
      (hH.coe_lt_coe_iff hx_mem hcast_mem).mp (by
        have hsub : (⟨↑((n : ℝ)⁻¹), hcast_mem⟩ : H) = (n : H)⁻¹ := Subtype.ext hcast_eq.symm
        exact Subtype.mk_lt_mk.mp (hsub.symm ▸ hlt_n))
    obtain ⟨t₁, ht₁T, ht₁_lt⟩ := (eventually_ge_atTop T |>.and hlt_ev).exists
    have hge_T : g T ≤ g t₁ := hmono (le_rfl : T ∈ Ici T) ht₁T ht₁T
    linarith

/-- **Rosenlicht's Theorem**: every Rosenlicht Hardy subfield $H$ is an $H$-asymptotic field under
`ValuationSubring.archimedean H`. -/
theorem IsHardySubfield.isHAsymptoticField {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) :
    let _ : Field H := hH.toField
    let _ : LinearOrder H := hH.toLinearOrder
    let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
    AsymptoticValuedField.IsHAsymptoticField (ValuationSubring.archimedean H)
      hH.toDifferential.deriv := by
  let _ : Field H := hH.toField
  let _ : LinearOrder H := hH.toLinearOrder
  let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
  change AsymptoticValuedField.IsHAsymptoticField (ValuationSubring.archimedean H)
    hH.toDifferential.deriv
  let 𝒪 := ValuationSubring.archimedean H
  let d := hH.toDifferential.deriv
  have hasymp_pos : ∀ x y : H, 0 < x → 0 < y →
      AsymptoticValuedField.AsympLT 𝒪 x 1 → AsymptoticValuedField.AsympLT 𝒪 y 1 →
        (AsymptoticValuedField.AsympLT 𝒪 x y ↔ AsymptoticValuedField.AsympLT 𝒪 (d x) (d y)) := by
    intro x y hx_pos hy_pos hx1 hy1
    have hdx_neg : d x < 0 := deriv_neg_of_pos_asympLT_one_hardy hH x hx_pos hx1
    have hdy_neg : d y < 0 := deriv_neg_of_pos_asympLT_one_hardy hH y hy_pos hy1
    have hdiv_lt_iff : ∀ u v : H, v ≠ 0 →
        (AsymptoticValuedField.AsympLT 𝒪 u v ↔
          ∀ n : ℕ, n ≠ 0 → |u / v| < (n : H)⁻¹) := by
      intro u v hv0
      rw [AsymptoticValuedField.asympLT_iff,
        ← div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hv0), ← map_div₀, ← map_one 𝒪.valuation,
        ← AsymptoticValuedField.asympLT_iff]
      exact hardy_asympLT_one_iff_forall_nat_inv hH
    have hderiv_two_inv : ∀ k : ℕ,
        d (x - (2 * k : H)⁻¹ * y) = d x - (2 * k : H)⁻¹ * d y := fun k ↦ by
      rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hc0 : d (2 * k : H)⁻¹ = 0 := by
        have hkc : (((2 * k : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = ↑((2 * (k : ℝ))⁻¹) := by
          simpa [Nat.cast_mul] using (cast_nat_inv_germ hH (2 * k) :
            ((((2 * k : ℕ) : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = ↑(((2 * k : ℕ) : ℝ)⁻¹))
        ext
        change germDeriv (((2 * k : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = 0
        rw [hkc, germDeriv_const]
      rw [hc0, mul_zero, add_zero]
    have htwo_inv_mul_lt : ∀ k : ℕ, k ≠ 0 →
        AsymptoticValuedField.AsympLT 𝒪 ((2 * k : H)⁻¹ * y) 1 := fun k hk0 ↦ by
      have hk_pos : (0 : H) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hk_mem : (2 * k : H)⁻¹ ∈ 𝒪 := ⟨1, by
        rw [abs_of_pos (inv_pos.mpr (by linarith : (0 : H) < 2 * k)), Nat.cast_one]
        exact inv_le_one_of_one_le₀ (by
          have h1k : (1 : H) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
          linarith)⟩
      rw [AsymptoticValuedField.asympLT_iff, map_one, map_mul]
      have hv_le : 𝒪.valuation (2 * k : H)⁻¹ ≤ 1 := (𝒪.valuation_le_one_iff _).mpr hk_mem
      exact (mul_le_mul_of_nonneg_right hv_le zero_le).trans_lt <| by
        rw [one_mul]; exact (AsymptoticValuedField.asympLT_iff.mp hy1).trans_eq (map_one _)
    refine ⟨fun hxy ↦ ?_, fun hdxy ↦ ?_⟩
    · by_contra hnot
      rw [hdiv_lt_iff (d x) (d y) hdy_neg.ne] at hnot
      push Not at hnot
      obtain ⟨m, hm0, hm_le⟩ := hnot
      have hq_pos : 0 < d x / d y := div_pos_of_neg_of_neg hdx_neg hdy_neg
      rw [abs_of_pos hq_pos] at hm_le
      have hm_pos : (0 : H) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hlin_le : d (x - (2 * m : H)⁻¹ * y) < 0 := by
        rw [hderiv_two_inv m]
        have h1 : (2 * m : H)⁻¹ < (m : H)⁻¹ :=
          inv_strictAnti₀ hm_pos (by linarith : (m : H) < 2 * m)
        have h3 := mul_lt_mul_of_neg_right (lt_of_lt_of_le h1 hm_le) hdy_neg
        rw [div_mul_cancel₀ _ hdy_neg.ne] at h3
        linarith
      have hdiff_lt1 : AsymptoticValuedField.AsympLT 𝒪 ((2 * m : H)⁻¹ * y - x) 1 :=
        (htwo_inv_mul_lt m hm0).sub hx1
      have hneg_diff : ¬ (0 < (2 * m : H)⁻¹ * y - x) := by
        intro hpos_diff
        have hd_neg := deriv_neg_of_pos_asympLT_one_hardy hH _ hpos_diff hdiff_lt1
        rw [map_sub] at hd_neg hlin_le
        linarith
      push Not at hneg_diff
      have hxy_ge : (2 * m : H)⁻¹ ≤ x / y := (le_div_iff₀ hy_pos).mpr (sub_nonpos.mp hneg_diff)
      have hxy_lt := (hdiv_lt_iff x y hy_pos.ne').mp hxy (2 * m) (mul_ne_zero two_ne_zero hm0)
      rw [abs_of_pos (div_pos hx_pos hy_pos), Nat.cast_mul, Nat.cast_ofNat] at hxy_lt
      exact not_lt_of_ge hxy_ge hxy_lt
    · rw [hdiv_lt_iff x y hy_pos.ne']
      intro n hn0
      have hd_bound := (hdiv_lt_iff (d x) (d y) hdy_neg.ne).mp hdxy (2 * n)
        (mul_ne_zero two_ne_zero hn0)
      rw [abs_of_pos (div_pos_of_neg_of_neg hdx_neg hdy_neg), Nat.cast_mul,
        Nat.cast_ofNat] at hd_bound
      have hn_pos : (0 : H) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hdiff_pos_deriv : 0 < d (x - (2 * n : H)⁻¹ * y) := by
        rw [hderiv_two_inv n]
        have hmul := mul_lt_mul_of_neg_right hd_bound hdy_neg
        rw [div_mul_cancel₀ _ hdy_neg.ne] at hmul
        linarith
      have hdiff_lt1 : AsymptoticValuedField.AsympLT 𝒪 (x - (2 * n : H)⁻¹ * y) 1 :=
        hx1.sub (htwo_inv_mul_lt n hn0)
      have hx_le : x ≤ (2 * n : H)⁻¹ * y := by
        by_contra hgt
        push Not at hgt
        have hd_neg := deriv_neg_of_pos_asympLT_one_hardy hH _ (sub_pos.mpr hgt) hdiff_lt1
        linarith
      rw [abs_of_pos (div_pos hx_pos hy_pos)]
      exact lt_of_le_of_lt ((div_le_iff₀ hy_pos).mpr hx_le)
        (inv_strictAnti₀ hn_pos (by linarith : (n : H) < 2 * n))
  have hasymp : AsymptoticValuedField.IsAsymptoticField 𝒪 d := by
    rw [AsymptoticValuedField.isAsymptoticField_iff]
    intro f g hf0 hg0 hf1 hg1
    have hvf : 𝒪.valuation |f| = 𝒪.valuation f := by
      rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    have hvg : 𝒪.valuation |g| = 𝒪.valuation g := by
      rcases abs_cases g with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    have hvdf : 𝒪.valuation (d |f|) = 𝒪.valuation (d f) := by
      rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    have hvdg : 𝒪.valuation (d |g|) = 𝒪.valuation (d g) := by
      rcases abs_cases g with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    have hiff := hasymp_pos |f| |g| (abs_pos.mpr hf0) (abs_pos.mpr hg0)
      (by rw [AsymptoticValuedField.asympLT_iff, hvf]
          exact AsymptoticValuedField.asympLT_iff.mp hf1)
      (by rw [AsymptoticValuedField.asympLT_iff, hvg]
          exact AsymptoticValuedField.asympLT_iff.mp hg1)
    simpa only [AsymptoticValuedField.asympLT_iff, hvf, hvg, hvdf, hvdg] using hiff
  rw [AsymptoticValuedField.isHAsymptoticField_iff]
  refine ⟨hasymp, fun f g hf0 hfg hg1 ↦ ?_⟩
  have hg0 : g ≠ 0 := by rintro rfl; exact AsymptoticValuedField.not_asympLT_zero 𝒪 f hfg
  have hlog_abs : ∀ z : H, d |z| / |z| = d z / z := fun z ↦ by
    rcases abs_cases z with ⟨heq, -⟩ | ⟨heq, -⟩
    · rw [heq]
    · rw [heq, map_neg, neg_div_neg_eq]
  have hvf : 𝒪.valuation |f| = 𝒪.valuation f := by
    rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
  have hvg : 𝒪.valuation |g| = 𝒪.valuation g := by
    rcases abs_cases g with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
  rw [← hlog_abs f, ← hlog_abs g]
  have hf_pos : 0 < |f| := abs_pos.mpr hf0
  have hg_pos : 0 < |g| := abs_pos.mpr hg0
  have hquot_lt : AsymptoticValuedField.AsympLT 𝒪 (|f| / |g|) 1 := by
    rw [AsymptoticValuedField.asympLT_iff, map_one, map_div₀, hvf, hvg]
    exact (div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hg0)).mpr
      (AsymptoticValuedField.asympLT_iff.mp hfg)
  have hd_quot_neg : d (|f| / |g|) < 0 :=
    deriv_neg_of_pos_asympLT_one_hardy hH (|f| / |g|) (div_pos hf_pos hg_pos) hquot_lt
  have hquot_id : |g| * d (|f| / |g|) + |f| / |g| * d |g| = d |f| := by
    have hmul := congrArg d (div_mul_cancel₀ |f| hg_pos.ne')
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hmul
    linear_combination hmul
  have hd_diff_neg : d |f| / |f| - d |g| / |g| < 0 := by
    have h1 : (|f| / |g|) * (d |f| / |f| - d |g| / |g|) = d (|f| / |g|) := by
      have hf_ne := hf_pos.ne'
      have hg_ne := hg_pos.ne'
      field_simp [hf_ne, hg_ne] at hquot_id ⊢
      linear_combination -hquot_id
    have hge_pos : 0 < |g| / |f| := div_pos hg_pos hf_pos
    have hm := mul_lt_mul_of_pos_left (h1 ▸ hd_quot_neg) hge_pos
    have hcancel : (|g| / |f|) * (|f| / |g|) = 1 := by field_simp [hf_pos.ne', hg_pos.ne']
    rwa [mul_zero, ← mul_assoc, hcancel, one_mul] at hm
  have hg1' : AsymptoticValuedField.AsympLT 𝒪 |g| 1 := by
    rw [AsymptoticValuedField.asympLT_iff, hvg]; exact AsymptoticValuedField.asympLT_iff.mp hg1
  have hdg_neg : d |g| / |g| < 0 :=
    div_neg_of_neg_of_pos (deriv_neg_of_pos_asympLT_one_hardy hH |g| hg_pos hg1') hg_pos
  have hdf_neg : d |f| / |f| < 0 := by linarith
  have habs_le : abs (d |g| / |g|) ≤ abs (d |f| / |f|) := by
    rw [abs_of_neg hdg_neg, abs_of_neg hdf_neg]; linarith
  have hdiv_mem : (d |g| / |g|) / (d |f| / |f|) ∈ 𝒪 := by
    have hle1 : abs ((d |g| / |g|) / (d |f| / |f|)) ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hdf_neg.ne)).mpr habs_le
    exact ⟨1, by simpa using hle1⟩
  rw [AsymptoticValuedField.asympLE_iff,
    ← div_le_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hdf_neg.ne), ← map_div₀]
  exact (𝒪.valuation_le_one_iff _).mpr hdiv_mem

/-- In any Bourbaki Hardy field $H \supseteq \mathbb{R}$, the constant subfield of the canonical
derivation equals the range of `IsHardyField.constRingHom` ($\mathbb{R}$). -/
theorem IsHardyField.constantSubfield_eq_range {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) :
    let _ : Field H := hH.toField
    (AsymptoticValuedField.constantSubfield hH.isHardySubfield.toDifferential.deriv : Set H) =
      Set.range hH.constRingHom := by
  let _ : Field H := hH.toField
  change (AsymptoticValuedField.constantSubfield
    hH.isHardySubfield.toDifferential.deriv : Set H) = Set.range hH.constRingHom
  ext x
  simp only [SetLike.mem_coe, AsymptoticValuedField.mem_constantSubfield_iff, Set.mem_range]
  constructor
  · intro hx0
    have hg0 : germDeriv x.1 = 0 := congrArg Subtype.val hx0
    obtain ⟨c, hc⟩ :=
      (germDeriv_eq_zero_iff_mem_constHardySubring (hH.le_eventuallySmooth x.2)).mp hg0
    exact ⟨c, Subtype.ext hc⟩
  · rintro ⟨c, rfl⟩
    ext
    exact germDeriv_const c

/-- **Bourbaki Hardy Fields are $H$-Fields**: every Bourbaki Hardy field $H \supseteq \mathbb{R}$ is
an $H$-field under `ValuationSubring.archimedean H`. -/
theorem IsHardyField.isHField {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H) :
    let _ : Field H := hH.toField
    let _ : LinearOrder H := hH.toLinearOrder
    let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
    AsymptoticValuedField.IsHField (ValuationSubring.archimedean H)
      hH.isHardySubfield.toDifferential.deriv := by
  let _ : Field H := hH.toField
  let _ : LinearOrder H := hH.toLinearOrder
  let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
  change AsymptoticValuedField.IsHField (ValuationSubring.archimedean H)
    hH.isHardySubfield.toDifferential.deriv
  let 𝒪 := ValuationSubring.archimedean H
  let d := hH.isHardySubfield.toDifferential.deriv
  rw [AsymptoticValuedField.isHField_iff]
  refine ⟨ValuationSubring.isOrderConvex_archimedean H, ?_, ?_, ?_⟩
  · intro c hc
    have hmem : c ∈ Set.range hH.constRingHom := by
      have hrange : (AsymptoticValuedField.constantSubfield d : Set H) =
          Set.range hH.constRingHom := hH.constantSubfield_eq_range
      rwa [← hrange]
    rcases hmem with ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |r|
    refine ⟨n, ?_⟩
    have habs : (|hH.constRingHom r| : H) = hH.constRingHom |r| := by
      rcases _root_.le_total (0 : ℝ) r with hr | hr
      · have h0 : (0 : H) ≤ hH.constRingHom r :=
          Subtype.mk_le_mk.mpr (Germ.const_le hr)
        rw [abs_of_nonneg h0, abs_of_nonneg hr]
      · have h0 : hH.constRingHom r ≤ 0 :=
          Subtype.mk_le_mk.mpr (Germ.const_le hr)
        rw [abs_of_nonpos h0, abs_of_nonpos hr, map_neg]
    rw [habs]
    exact Subtype.mk_le_mk.mpr (Germ.const_le hn)
  · have mono_lim : ∀ y : H, y ∈ 𝒪 → 0 ≤ d y →
        ∃ c ∈ AsymptoticValuedField.constantSubfield d,
          AsymptoticValuedField.AsympLT 𝒪 (y - c) 1 := by
      rintro ⟨y, hy_mem⟩ ⟨N, hN⟩ hdy_nonneg
      induction y using Germ.inductionOn with
      | h g =>
        obtain ⟨a, ha⟩ := (coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi.mp
          (hH.le_eventuallySmooth hy_mem)) 1
        have hbound : ∀ᶠ t in atTop, g t ≤ N := by
          have hle_N : (⟨(g : Germ (α := ℝ) atTop ℝ), hy_mem⟩ : H) ≤ (N : H) := (abs_le.mp hN).2
          have hN_cast : ((N : H) : Germ (α := ℝ) atTop ℝ) = ↑(N : ℝ) := by simp
          rcases eq_or_lt_of_le hle_N with heq | hlt
          · have heq' : (g : Germ (α := ℝ) atTop ℝ) = ↑(N : ℝ) :=
              (congrArg Subtype.val heq).trans hN_cast
            exact (Germ.coe_eq.mp heq').mono fun _ ht ↦ ht.le
          · have hsub : (⟨↑(N : ℝ), hH.const_mem N⟩ : H) = (N : H) :=
              Subtype.ext hN_cast.symm
            exact ((hH.coe_lt_coe_iff hy_mem (hH.const_mem N)).mp
              (Subtype.mk_lt_mk.mp (hsub.symm ▸ hlt))).mono fun _ ht ↦ ht.le
        have hd_ev : ∀ᶠ t in atTop, 0 ≤ deriv g t := by
          rcases eq_or_lt_of_le hdy_nonneg with heq | hlt
          · exact (Germ.coe_eq.mp (congrArg Subtype.val heq.symm)).mono fun _ ht ↦ ht.ge
          · exact ((hH.coe_lt_coe_iff H.zero_mem (hH.germDeriv_mem hy_mem)).mp hlt).mono
              fun _ ht ↦ ht.le
        obtain ⟨b, hb⟩ := eventually_atTop.mp (hbound.and hd_ev)
        let T : ℝ := max a b + 1
        have hTa : a < T := by dsimp [T]; linarith [le_max_left a b]
        have hTb : b ≤ T := by dsimp [T]; linarith [le_max_right a b]
        have hcont : ContinuousOn g (Ici T) :=
          ha.continuousOn.mono fun s hs ↦ lt_of_lt_of_le hTa hs
        have hdiff : DifferentiableOn ℝ g (interior (Ici T)) := by
          rw [interior_Ici]
          intro s hs
          exact ((ha.contDiffAt (Ioi_mem_nhds (lt_trans hTa hs))).differentiableAt
            one_ne_zero).differentiableWithinAt
        have hder_ge : ∀ s ∈ interior (Ici T), 0 ≤ deriv g s := by
          rw [interior_Ici]; exact fun s hs ↦ (hb s (le_trans hTb hs.le)).2
        have hmono := monotoneOn_of_deriv_nonneg (convex_Ici T) hcont hdiff hder_ge
        have hne_img : (g '' Ici T).Nonempty := ⟨g T, T, (le_rfl : T ∈ Ici T), rfl⟩
        have hbdd_img : BddAbove (g '' Ici T) :=
          ⟨N, by rintro _ ⟨s, hs, rfl⟩; exact (hb s (le_trans hTb hs)).1⟩
        let L : ℝ := sSup (g '' Ici T)
        refine ⟨hH.constRingHom L,
          AsymptoticValuedField.mem_constantSubfield_iff.mpr (Subtype.ext (germDeriv_const L)),
          (hardy_asympLT_one_iff_forall_nat_inv hH.isHardySubfield).mpr fun n hn0 ↦ ?_⟩
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hlt_sup : L - (2 * n : ℝ)⁻¹ < L := by
          have : (0 : ℝ) < (2 * n : ℝ)⁻¹ := inv_pos.mpr (by linarith); linarith
        obtain ⟨_, ⟨t₁, ht₁T, rfl⟩, ht₁_gt⟩ := exists_lt_of_lt_csSup hne_img hlt_sup
        have hcast_eq : (((n : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = ↑((n : ℝ)⁻¹) :=
          cast_nat_inv_germ hH.isHardySubfield n
        have hcast_mem : (↑((n : ℝ)⁻¹) : Germ (α := ℝ) atTop ℝ) ∈ H := hcast_eq ▸ ((n : H)⁻¹).2
        have h2 : (⟨(g : Germ (α := ℝ) atTop ℝ), hy_mem⟩ - hH.constRingHom L : H) =
            ⟨((fun s ↦ g s - L) : Germ (α := ℝ) atTop ℝ),
              H.sub_mem hy_mem (hH.const_mem L)⟩ := Subtype.ext rfl
        rw [abs_lt, h2]
        refine ⟨?_, ?_⟩
        · have hev : ∀ᶠ s in atTop, -(n : ℝ)⁻¹ < g s - L := by
            refine (eventually_ge_atTop (max T t₁)).mono fun s hs ↦ ?_
            have hgs_ge := hmono ht₁T ((le_max_left T t₁).trans hs) ((le_max_right T t₁).trans hs)
            have hhalf := neg_lt_neg (inv_strictAnti₀ hn_pos (by linarith : (n : ℝ) < 2 * n))
            linarith
          have h1 : (-(n : H)⁻¹ : H) = ⟨-(↑((n : ℝ)⁻¹) : Germ (α := ℝ) atTop ℝ),
              H.neg_mem hcast_mem⟩ := Subtype.ext (by
            change -(((n : H)⁻¹ : H) : Germ (α := ℝ) atTop ℝ) = _; rw [hcast_eq])
          rw [h1]
          exact Subtype.mk_lt_mk.mpr ((hH.coe_lt_coe_iff (H.neg_mem hcast_mem)
            (H.sub_mem hy_mem (hH.const_mem L))).mpr hev)
        · have hev : ∀ᶠ s in atTop, g s - L < (n : ℝ)⁻¹ :=
            (eventually_ge_atTop T).mono fun s hs ↦ by
              have := le_csSup hbdd_img ⟨s, hs, rfl⟩; have := inv_pos.mpr hn_pos; linarith
          have h1 : ((n : H)⁻¹ : H) = ⟨↑((n : ℝ)⁻¹), hcast_mem⟩ := Subtype.ext hcast_eq
          rw [h1]
          exact Subtype.mk_lt_mk.mpr ((hH.coe_lt_coe_iff
            (H.sub_mem hy_mem (hH.const_mem L)) hcast_mem).mpr hev)
    intro x hx
    rcases _root_.le_total (0 : H) (d x) with h0 | h0
    · exact mono_lim x hx h0
    · obtain ⟨c, hc, hlt⟩ := mono_lim (-x) (neg_mem hx) (by rw [map_neg]; exact neg_nonneg.mpr h0)
      refine ⟨-c, (AsymptoticValuedField.constantSubfield d).neg_mem hc, ?_⟩
      have hneg_eq : x - -c = -(-x - c) := by ring
      rw [hneg_eq, AsymptoticValuedField.asympLT_neg_left]
      exact hlt
  · intro f hf_pos hf_gt
    have hf_inv_lt : AsymptoticValuedField.AsympLT 𝒪 f⁻¹ 1 := by
      rw [AsymptoticValuedField.asympLT_iff, map_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hf_gt
    have hd_inv_neg : d f⁻¹ < 0 :=
      deriv_neg_of_pos_asympLT_one_hardy hH.isHardySubfield f⁻¹ (inv_pos.mpr hf_pos) hf_inv_lt
    have hmul := congrArg d (mul_inv_cancel₀ hf_pos.ne')
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.map_one_eq_zero] at hmul
    have hprod_pos : 0 < f⁻¹ * d f := by
      have : f⁻¹ * d f = -(f * d f⁻¹) := eq_neg_of_add_eq_zero_right hmul
      rw [this]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hf_pos hd_inv_neg)
    have hm := mul_lt_mul_of_pos_left hprod_pos hf_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hf_pos.ne', one_mul] at hm

/-- For elements $x, y$ of a Rosenlicht Hardy subfield $H$, real germ dominance
`RealGermAsympLE x.1 y.1` agrees with valuation dominance `AsympLE (archimedean H) x y`. -/
theorem IsHardySubfield.realGermAsympLE_iff_asympLE {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) (x y : H) :
    let _ : Field H := hH.toField
    let _ : LinearOrder H := hH.toLinearOrder
    let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
    RealGermAsympLE x.1 y.1 ↔
      AsymptoticValuedField.AsympLE (ValuationSubring.archimedean H) x y := by
  let _ : Field H := hH.toField
  let _ : LinearOrder H := hH.toLinearOrder
  let _ : IsStrictOrderedRing H := hH.isStrictOrderedRing
  change RealGermAsympLE x.1 y.1 ↔
    AsymptoticValuedField.AsympLE (ValuationSubring.archimedean H) x y
  let 𝒪 := ValuationSubring.archimedean H
  have habs_real : ∀ z : Germ (α := ℝ) atTop ℝ, germAbs (germOfReal z) = |z| := by
    intro z
    induction z using Germ.inductionOn with
    | h f =>
      rw [germOfReal_coe, germAbs_coe]
      refine le_antisymm ?_ (sup_le
        (Germ.coe_le.mpr (Eventually.of_forall fun t ↦ by simp [le_abs_self]))
        (by rw [← Germ.coe_neg]
            exact Germ.coe_le.mpr (Eventually.of_forall fun t ↦ by simp [neg_le_abs])))
      have h1 : (f : Germ (α := ℝ) atTop ℝ) ≤ |(f : Germ (α := ℝ) atTop ℝ)| := le_sup_left
      have h2 : -(f : Germ (α := ℝ) atTop ℝ) ≤ |(f : Germ (α := ℝ) atTop ℝ)| := le_sup_right
      generalize |(f : Germ (α := ℝ) atTop ℝ)| = w at h1 h2 ⊢
      induction w using Germ.inductionOn with
      | h gw =>
        rw [← Germ.coe_neg] at h2
        exact Germ.coe_le.mpr (((Germ.coe_le.mp h1).and (Germ.coe_le.mp h2)).mono
          fun t ⟨ht1, ht2⟩ ↦ by
            rw [Function.comp_apply, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
            exact abs_le.mpr ⟨by dsimp at ht2; linarith, ht1⟩)
  have habs_sub : ∀ z : H, (|z| : H).1 = |z.1| := by
    intro z
    rcases _root_.le_total (0 : H) z with hz | hz
    · have hz' : (0 : Germ (α := ℝ) atTop ℝ) ≤ z.1 := hz
      rw [abs_of_nonneg hz, abs_of_nonneg hz']
    · have hz' : z.1 ≤ 0 := hz
      rw [abs_of_nonpos hz, abs_of_nonpos hz', Subring.coe_neg]
  by_cases hy0 : y = 0
  · subst hy0
    rw [AsymptoticValuedField.asympLE_zero_iff]
    refine ⟨fun ⟨c, _, hc⟩ ↦ ?_, fun hx0 ↦ ?_⟩
    · rw [Subring.coe_zero, habs_real, habs_real, abs_zero, mul_zero] at hc
      have hx0 : |x| ≤ 0 := by
        change (|x| : H).1 ≤ 0
        rwa [habs_sub]
      exact abs_nonpos_iff.mp hx0
    · subst hx0
      refine ⟨1, zero_lt_one, ?_⟩
      change germAbs (germOfReal (0 : H).1) ≤ ↑(1 : ℝ) * germAbs (germOfReal (0 : H).1)
      rw [Subring.coe_zero, habs_real, abs_zero, mul_zero]
  · have hvy_pos : 0 < 𝒪.valuation y := (Valuation.pos_iff 𝒪.valuation).mpr hy0
    rw [AsymptoticValuedField.asympLE_iff, ← div_le_one₀ hvy_pos, ← map_div₀,
      𝒪.valuation_le_one_iff, ValuationSubring.mem_archimedean_iff]
    refine ⟨fun ⟨c, _, hc⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt c
      refine ⟨n, ?_⟩
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hy0)]
      change ((|x| : H) : Germ (α := ℝ) atTop ℝ) ≤ ((n : H) * |y| : H).1
      rw [Subring.coe_mul, habs_sub, habs_sub]
      have hn_cast : ((n : H) : Germ (α := ℝ) atTop ℝ) = ↑(n : ℝ) := by simp
      rw [hn_cast]
      rw [habs_real, habs_real] at hc
      refine hc.trans ?_
      rcases y with ⟨y₁, _⟩
      induction y₁ using Germ.inductionOn with
      | h gy =>
        exact Germ.coe_le.mpr (Eventually.of_forall fun t ↦
          mul_le_mul_of_nonneg_right hn.le (abs_nonneg (gy t)))
    · refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
      rw [habs_real, habs_real]
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hy0)] at hn
      have hn' : |x.1| ≤ ((n : H) : Germ (α := ℝ) atTop ℝ) * |y.1| := by
        rw [← habs_sub, ← habs_sub]
        exact hn
      have hn_cast : ((n : H) : Germ (α := ℝ) atTop ℝ) = ↑(n : ℝ) := by simp
      rw [hn_cast] at hn'
      refine hn'.trans ?_
      rcases y with ⟨y₁, _⟩
      induction y₁ using Germ.inductionOn with
      | h gy =>
        exact Germ.coe_le.mpr (Eventually.of_forall fun t ↦
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (gy t)))

/-! ### 3. Hardian germs, perfect and $\mathrm{d}$-perfect hulls, iterated logarithms, and shifts -/

/-- A real germ $y$ is *hardian* if it belongs to some Rosenlicht Hardy subfield. -/
def IsHardian (y : Germ (α := ℝ) atTop ℝ) : Prop :=
  ∃ H : Subring (Germ (α := ℝ) atTop ℝ), IsHardySubfield H ∧ y ∈ H

/-- A real germ $y$ is *$H$-hardian* if it belongs to some Hardy subfield extending $H$. -/
def IsHHardian (H : Subring (Germ (α := ℝ) atTop ℝ)) (y : Germ (α := ℝ) atTop ℝ) : Prop :=
  ∃ E : Subring (Germ (α := ℝ) atTop ℝ), IsHardySubfield E ∧ H ≤ E ∧ y ∈ E

/-- A real germ $y$ is *perfectly $H$-hardian* if $y$ is $E$-hardian for every Hardy subfield
$E \supseteq H$. -/
def IsPerfectlyHHardian (H : Subring (Germ (α := ℝ) atTop ℝ)) (y : Germ (α := ℝ) atTop ℝ) : Prop :=
  ∀ E : Subring (Germ (α := ℝ) atTop ℝ), IsHardySubfield E → H ≤ E → IsHHardian E y

/-- A real germ $y$ is *perfectly hardian* if it is perfectly $\mathbb{Q}$-hardian. -/
def IsPerfectlyHardian (y : Germ (α := ℝ) atTop ℝ) : Prop :=
  IsPerfectlyHHardian ratHardySubring y

/-- A germ $y$ is hardian if and only if it is $\mathbb{Q}$-hardian. -/
theorem isHardian_iff_isHHardian_rat {y : Germ (α := ℝ) atTop ℝ} :
    IsHardian y ↔ IsHHardian ratHardySubring y :=
  ⟨fun ⟨E, hE, hy⟩ ↦ ⟨E, hE, ratHardySubring_le hE, hy⟩,
    fun ⟨E, hE, _, hy⟩ ↦ ⟨E, hE, hy⟩⟩

/-- The intersection of any nonempty family of Rosenlicht Hardy subfields is a Rosenlicht Hardy
subfield. -/
theorem isHardySubfield_sInf {S : Set (Subring (Germ (α := ℝ) atTop ℝ))} (hne : S.Nonempty)
    (hS : ∀ E ∈ S, IsHardySubfield E) : IsHardySubfield (sInf S) := by
  obtain ⟨E₀, hE₀⟩ := hne
  rw [isHardySubfield_iff]
  refine ⟨(sInf_le hE₀).trans (hS E₀ hE₀).le_eventuallySmooth, ?_, ?_⟩
  · intro f hf
    rw [Subring.mem_sInf] at hf ⊢
    exact fun E hE ↦ (hS E hE).germDeriv_mem (hf E hE)
  · intro f hf hne0
    rw [Subring.mem_sInf] at hf ⊢
    exact ⟨fun E hE ↦ (hS E hE).inv_mem (hf E hE),
      (hS E₀ hE₀).mul_inv_cancel (hf E₀ hE₀) hne0⟩

/-- Smallest subring generated by intersecting all Hardy subfields containing $S$. -/
noncomputable def hardySubfieldGen (S : Set (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℝ) :=
  sInf {E | IsHardySubfield E ∧ S ⊆ E}

/-- Hardy subfield adjunction $H\langle S \rangle$ generated by $H \cup S$. -/
noncomputable def hardyAdjoin (H : Subring (Germ (α := ℝ) atTop ℝ))
    (S : Set (Germ (α := ℝ) atTop ℝ)) : Subring (Germ (α := ℝ) atTop ℝ) :=
  hardySubfieldGen ((H : Set (Germ (α := ℝ) atTop ℝ)) ∪ S)

/-- The *perfect hull* $\mathrm{E}(H)$ of $H$, defined as the intersection of all maximal Hardy
subfields containing $H$. -/
noncomputable def perfectHull (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℝ) :=
  sInf {M | H ≤ M ∧ IsMaximalHardySubfield M}

/-- For a Hardy subfield $H$, a germ $y$ belongs to $\mathrm{E}(H)$ iff $y$ is perfectly
$H$-hardian. -/
theorem IsHardySubfield.mem_perfectHull_iff_isPerfectlyHHardian
    {H : Subring (Germ (α := ℝ) atTop ℝ)} (_hH : IsHardySubfield H)
    {y : Germ (α := ℝ) atTop ℝ} :
    y ∈ perfectHull H ↔ IsPerfectlyHHardian H y := by
  rw [perfectHull, Subring.mem_sInf]
  constructor
  · intro hall E hE hHE
    obtain ⟨M, hEM, hM_max⟩ := exists_le_isMaximalHardySubfield hE
    exact ⟨M, (isMaximalHardySubfield_iff.mp hM_max).1, hEM, hall M ⟨hHE.trans hEM, hM_max⟩⟩
  · intro hperf M ⟨hHM, hM_max⟩
    rcases isMaximalHardySubfield_iff.mp hM_max with ⟨hM, hmax⟩
    obtain ⟨E, hE, hME, hyE⟩ := hperf M hM hHM
    exact hmax hE hME hyE

/-- For any Hardy subfield $H$, $\mathrm{E}(H)$ is a Hardy subfield containing $H$. -/
theorem IsHardySubfield.isHardySubfield_perfectHull {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : IsHardySubfield (perfectHull H) := by
  obtain ⟨M, hHM, hM_max⟩ := exists_le_isMaximalHardySubfield hH
  exact isHardySubfield_sInf ⟨M, hHM, hM_max⟩ fun E hE ↦ (isMaximalHardySubfield_iff.mp hE.2).1

theorem IsHardySubfield.le_perfectHull {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (_hH : IsHardySubfield H) : H ≤ perfectHull H :=
  le_sInf fun _ hM ↦ hM.1

/-- An element $y \in \mathrm{Germ}(\mathrm{atTop}, \mathbb{R})$ is *$\mathrm{d}$-algebraic over
$H$* if it annihilates a nonzero univariate differential polynomial $P \in H\{Y\}$. -/
def IsDiffAlgebraicOver (H : Subring (Germ (α := ℝ) atTop ℝ)) (y : Germ (α := ℝ) atTop ℝ) : Prop :=
  ∃ P : DifferentialJet.UnivariateDiffPoly H, P ≠ 0 ∧
    MvPolynomial.eval₂ H.subtype (fun v ↦ (germDeriv)^[v.2] y) P = 0

/-- The *$\mathrm{d}$-perfect hull* $\mathrm{D}(H)$ of $H$, generated as a Hardy subfield inside
$\mathrm{E}(H)$ by all germs in $\mathrm{E}(H)$ that are $\mathrm{d}$-algebraic over $H$. -/
noncomputable def dPerfectHull (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℝ) :=
  hardySubfieldGen {f ∈ perfectHull H | IsDiffAlgebraicOver H f}

/-- A Hardy subfield $H$ is *perfect* if $H = \mathrm{E}(H)$. -/
def IsPerfectHardySubfield (H : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  IsHardySubfield H ∧ perfectHull H = H

/-- A Hardy subfield $H$ is *$\mathrm{d}$-perfect* if $H = \mathrm{D}(H)$. -/
def IsDPerfectHardySubfield (H : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  IsHardySubfield H ∧ dPerfectHull H = H

theorem IsHardySubfield.isHardySubfield_dPerfectHull {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : IsHardySubfield (dPerfectHull H) :=
  isHardySubfield_sInf ⟨perfectHull H, hH.isHardySubfield_perfectHull, fun _ hf ↦ hf.1⟩
    fun _ hE ↦ hE.1

theorem IsHardySubfield.dPerfectHull_le_perfectHull {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : dPerfectHull H ≤ perfectHull H :=
  sInf_le ⟨hH.isHardySubfield_perfectHull, fun _ hf ↦ hf.1⟩

theorem IsHardySubfield.le_dPerfectHull {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) : H ≤ dPerfectHull H := by
  intro a ha
  rw [dPerfectHull, hardySubfieldGen, Subring.mem_sInf]
  intro E ⟨_, hsub⟩
  apply hsub
  refine ⟨hH.le_perfectHull ha, ?_⟩
  let P : DifferentialJet.UnivariateDiffPoly H :=
    DifferentialJet.jetVar H 0 - MvPolynomial.C ⟨a, ha⟩
  have hP0 : P ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (⟨a, ha⟩ : H) + 1)) h0
    simp [P, DifferentialJet.jetVar_def] at hev
  refine ⟨P, hP0, ?_⟩
  change MvPolynomial.eval₂Hom H.subtype (fun v ↦ germDeriv^[v.2] a) P = 0
  simp only [P, DifferentialJet.jetVar_def, map_sub, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, Function.iterate_zero, id_eq]
  exact sub_self a

/-- Constant-adjoined Hardy subfield $H(\mathbb{R}) := H\langle \mathbb{R} \rangle$. -/
noncomputable def hardyAdjoinReal (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℝ) :=
  hardyAdjoin H (constHardySubring : Set (Germ (α := ℝ) atTop ℝ))

/-- Relative algebraic closure $H^{\mathrm{rc}}$ of $H$ inside $\mathrm{D}(H)$. -/
noncomputable def hardyRealClosure (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℝ) :=
  hardySubfieldGen {f ∈ dPerfectHull H | IsAlgebraic H f}

/-- Predicate stating that a Bourbaki Hardy field $L \supseteq \mathbb{R}$ is a Liouville-closed
$H$-field under its canonical Archimedean valuation. -/
def IsLiouvilleClosedHardyField (L : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  ∃ hL : IsHardyField L,
    let _ : Field L := hL.toField
    let _ : LinearOrder L := hL.toLinearOrder
    let _ : IsStrictOrderedRing L := hL.isStrictOrderedRing
    AsymptoticValuedField.IsLiouvilleClosedHField (ValuationSubring.archimedean L)
      hL.isHardySubfield.toDifferential.deriv

/-- The Hardy–Liouville closure $\mathrm{Li}(H)$, defined as the intersection of all
Liouville-closed Hardy fields between $H$ and $\mathrm{E}(H)$. -/
noncomputable def hardyLiouvilleClosure (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℝ) :=
  sInf {L | H ≤ L ∧ L ≤ perfectHull H ∧ IsLiouvilleClosedHardyField L}

/-- Rational-function Hardy field $\mathbb{R}(x) := \mathbb{R}\langle \{x\} \rangle$. -/
noncomputable def ratFuncHardySubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  hardyAdjoin constHardySubring {identGerm}

/-- Logarithmic-exponential Hardy field $H_{\mathrm{LE}}$, defined as the smallest Hardy field
extending $\mathbb{R}(x)$ closed under `Real.exp` and positive `Real.log`. -/
noncomputable def leHardySubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  sInf {E | IsHardyField E ∧ identGerm ∈ E ∧
    (∀ f ∈ E, f.map Real.exp ∈ E) ∧
    (∀ f ∈ E, 0 < f → f.map Real.log ∈ E)}

/-- Iterated logarithm germs $\ell_n$ at $+\infty$: $\ell_0 = x$ and $\ell_{n+1} = \log \ell_n$. -/
noncomputable def iteratedLogGerm : ℕ → Germ (α := ℝ) atTop ℝ
  | 0 => identGerm
  | n + 1 => (iteratedLogGerm n).map Real.log

@[simp] theorem iteratedLogGerm_zero : iteratedLogGerm 0 = identGerm := rfl

@[simp] theorem iteratedLogGerm_succ (n : ℕ) :
    iteratedLogGerm (n + 1) = (iteratedLogGerm n).map Real.log := rfl

/-- Iterated logarithmic derivative scale $\gamma_n := (\prod_{k=0}^n \ell_k)^{-1}$. -/
noncomputable def iteratedLogGamma (n : ℕ) : Germ (α := ℝ) atTop ℝ :=
  (∏ k ∈ Finset.range (n + 1), iteratedLogGerm k)⁻¹

/-- Iterated second logarithmic derivative scale $\lambda_n := \sum_{k=0}^n \gamma_k$. -/
noncomputable def iteratedLogLambda (n : ℕ) : Germ (α := ℝ) atTop ℝ :=
  ∑ k ∈ Finset.range (n + 1), iteratedLogGamma k

/-- Iterated Kneser–Hartman critical oscillation scale $\omega_n := \sum_{k=0}^n \gamma_k^2$. -/
noncomputable def iteratedLogOmega (n : ℕ) : Germ (α := ℝ) atTop ℝ :=
  ∑ k ∈ Finset.range (n + 1), iteratedLogGamma k ^ 2

private lemma germ_mul_inv (x y : Germ (α := ℝ) atTop ℝ) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  induction x, y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_mul, ← Germ.coe_inv, ← Germ.coe_inv, ← Germ.coe_inv, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ mul_inv (f t) (g t))

@[simp] theorem iteratedLogGamma_succ (n : ℕ) :
    iteratedLogGamma (n + 1) = iteratedLogGamma n * (iteratedLogGerm (n + 1))⁻¹ := by
  rw [iteratedLogGamma, Finset.prod_range_succ, germ_mul_inv]
  rfl

@[simp] theorem iteratedLogLambda_succ (n : ℕ) :
    iteratedLogLambda (n + 1) = iteratedLogLambda n + iteratedLogGamma (n + 1) :=
  Finset.sum_range_succ _ (n + 1)

@[simp] theorem iteratedLogOmega_succ (n : ℕ) :
    iteratedLogOmega (n + 1) = iteratedLogOmega n + iteratedLogGamma (n + 1) ^ 2 :=
  Finset.sum_range_succ _ (n + 1)

/-- Every iterated logarithm $\ell_n$ tends to $+\infty$ at $+\infty$. -/
theorem tendsto_iteratedLogGerm (n : ℕ) : (iteratedLogGerm n).Tendsto atTop := by
  induction n with
  | zero =>
    rw [iteratedLogGerm_zero, identGerm_def]
    exact Germ.coe_tendsto.mpr tendsto_id
  | succ n ih =>
    rw [iteratedLogGerm_succ]
    generalize iteratedLogGerm n = z at ih ⊢
    induction z using Germ.inductionOn with
    | h g =>
      rw [Germ.map_coe]
      exact Germ.coe_tendsto.mpr (Real.tendsto_log_atTop.comp (Germ.coe_tendsto.mp ih))

/-- Every iterated logarithm $\ell_n$ strictly exceeds every real constant germ $\uparrow c$. -/
theorem const_lt_iteratedLogGerm (n : ℕ) (c : ℝ) :
    (↑c : Germ (α := ℝ) atTop ℝ) < iteratedLogGerm n := by
  have ht := tendsto_iteratedLogGerm n
  generalize iteratedLogGerm n = z at ht ⊢
  induction z using Germ.inductionOn with
  | h g =>
    have hg : Filter.Tendsto g atTop atTop := Germ.coe_tendsto.mp ht
    have hgt : ∀ᶠ t in atTop, c < g t := hg.eventually_gt_atTop c
    refine lt_of_le_of_ne (Germ.coe_le.mpr (hgt.mono fun _ h ↦ h.le)) fun heq ↦ ?_
    obtain ⟨t, ht1, ht2⟩ := (hgt.and (Germ.coe_eq.mp heq)).exists
    exact ht1.ne ht2

/-- Every iterated logarithm $\ell_n$ belongs to the real-analytic germ subring
$\mathcal{C}^\omega$. -/
theorem iteratedLogGerm_mem_eventuallyAnalyticSubring (n : ℕ) :
    iteratedLogGerm n ∈ eventuallyAnalyticSubring := by
  induction n with
  | zero => exact identGerm_mem_eventuallyAnalyticSubring
  | succ n ih =>
    rw [iteratedLogGerm_succ]
    have ht := tendsto_iteratedLogGerm n
    generalize iteratedLogGerm n = z at ih ht ⊢
    induction z using Germ.inductionOn with
    | h g =>
      rw [Germ.map_coe, coe_mem_eventuallyAnalyticSubring_iff_analyticAt]
      have hga := coe_mem_eventuallyAnalyticSubring_iff_analyticAt.mp ih
      have hpos : ∀ᶠ t in atTop, 0 < g t := (Germ.coe_tendsto.mp ht).eventually_gt_atTop 0
      filter_upwards [hga, hpos] with t h_an h_pos
      exact (analyticAt_log h_pos).comp h_an

theorem iteratedLogGerm_mul_inv (n : ℕ) :
    iteratedLogGerm n * (iteratedLogGerm n)⁻¹ = 1 := by
  have ht := tendsto_iteratedLogGerm n
  generalize iteratedLogGerm n = z at ht ⊢
  induction z using Germ.inductionOn with
  | h g =>
    have hpos : ∀ᶠ t in atTop, 0 < g t := (Germ.coe_tendsto.mp ht).eventually_gt_atTop 0
    rw [← Germ.coe_inv, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (hpos.mono fun _ h ↦ mul_inv_cancel₀ h.ne')

private lemma iteratedLogGerm_sm (m : ℕ) : iteratedLogGerm m ∈ eventuallySmoothSubring :=
  eventuallyCInftySubring_le_eventuallySmoothSubring
    (eventuallyAnalyticSubring_le_eventuallyCInftySubring
      (iteratedLogGerm_mem_eventuallyAnalyticSubring m))

private lemma iteratedLogGerm_inv_sm (m : ℕ) : (iteratedLogGerm m)⁻¹ ∈ eventuallySmoothSubring := by
  have ht := tendsto_iteratedLogGerm m
  have hsm := iteratedLogGerm_sm m
  generalize iteratedLogGerm m = z at ht hsm ⊢
  induction z using Germ.inductionOn with
  | h g =>
    exact inv_mem_eventuallySmoothSubring hsm
      ((Germ.coe_tendsto.mp ht).eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')

/-- Derivative identity $\ell_n' = \ell_n \gamma_n$ for every $n \in \mathbb{N}$. -/
theorem germDeriv_iteratedLogGerm (n : ℕ) :
    germDeriv (iteratedLogGerm n) = iteratedLogGerm n * iteratedLogGamma n := by
  induction n with
  | zero =>
    rw [iteratedLogGerm_zero, germDeriv_identGerm, iteratedLogGamma, Finset.range_one,
      Finset.prod_singleton, ← iteratedLogGerm_zero, iteratedLogGerm_mul_inv 0]
  | succ n ih =>
    have ht := tendsto_iteratedLogGerm n
    have hsm := iteratedLogGerm_sm n
    have hlog_deriv :
        germDeriv ((iteratedLogGerm n).map Real.log) =
          germDeriv (iteratedLogGerm n) * (iteratedLogGerm n)⁻¹ := by
      generalize iteratedLogGerm n = z at ht hsm ⊢
      induction z using Germ.inductionOn with
      | h g =>
        have hpos : ∀ᶠ t in atTop, 0 < g t := (Germ.coe_tendsto.mp ht).eventually_gt_atTop 0
        have hdiff := eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hsm
        rw [Germ.map_coe, germDeriv_coe, germDeriv_coe, ← Germ.coe_inv, ← Germ.coe_mul]
        apply Germ.coe_eq.mpr
        filter_upwards [hpos, hdiff] with t hgt hgd
        change deriv (fun s ↦ Real.log (g s)) t = deriv g t * (g t)⁻¹
        rw [(hgd.hasDerivAt.log hgt.ne').deriv, div_eq_mul_inv]
    rw [iteratedLogGerm_succ, hlog_deriv, ih, mul_right_comm, iteratedLogGerm_mul_inv n, one_mul,
      ← iteratedLogGerm_succ, iteratedLogGamma_succ, ← mul_assoc,
      mul_comm (iteratedLogGerm (n + 1)) (iteratedLogGamma n), mul_assoc,
      iteratedLogGerm_mul_inv (n + 1), mul_one]

private lemma iteratedLogGamma_mem_eventuallySmoothSubring (m : ℕ) :
    iteratedLogGamma m ∈ eventuallySmoothSubring := by
  induction m with
  | zero =>
    rw [iteratedLogGamma, Finset.range_one, Finset.prod_singleton]
    exact iteratedLogGerm_inv_sm 0
  | succ m ihm =>
    rw [iteratedLogGamma_succ]
    exact eventuallySmoothSubring.mul_mem ihm (iteratedLogGerm_inv_sm (m + 1))

/-- Derivative identity $\gamma_n' = -\gamma_n \lambda_n$ for every $n \in \mathbb{N}$. -/
theorem germDeriv_iteratedLogGamma (n : ℕ) :
    germDeriv (iteratedLogGamma n) = -iteratedLogGamma n * iteratedLogLambda n := by
  have inv_deriv : ∀ m : ℕ,
      germDeriv (iteratedLogGerm m)⁻¹ = -(iteratedLogGerm m)⁻¹ * iteratedLogGamma m := by
    intro m
    have h1 := congrArg germDeriv (iteratedLogGerm_mul_inv m)
    rw [germDeriv_mul (iteratedLogGerm_sm m) (iteratedLogGerm_inv_sm m), germDeriv_one,
      germDeriv_iteratedLogGerm m] at h1
    have h2 : (iteratedLogGerm m * germDeriv (iteratedLogGerm m)⁻¹ +
        (iteratedLogGerm m)⁻¹ * (iteratedLogGerm m * iteratedLogGamma m)) *
          (iteratedLogGerm m)⁻¹ = 0 * (iteratedLogGerm m)⁻¹ :=
      congrArg (· * (iteratedLogGerm m)⁻¹) h1
    rw [zero_mul, add_mul, mul_right_comm (iteratedLogGerm m) _ (iteratedLogGerm m)⁻¹,
      iteratedLogGerm_mul_inv m, one_mul, mul_assoc] at h2
    have hcancel : iteratedLogGerm m * iteratedLogGamma m * (iteratedLogGerm m)⁻¹ =
        iteratedLogGamma m := by
      rw [mul_right_comm, iteratedLogGerm_mul_inv m, one_mul]
    rw [hcancel] at h2
    linear_combination h2
  induction n with
  | zero =>
    rw [iteratedLogLambda, Finset.range_one, Finset.sum_singleton]
    have hg0 : iteratedLogGamma 0 = (iteratedLogGerm 0)⁻¹ := by
      rw [iteratedLogGamma, Finset.range_one, Finset.prod_singleton]
    rw [hg0, inv_deriv 0, ← hg0]
  | succ n ih =>
    conv_lhs => rw [iteratedLogGamma_succ]
    rw [germDeriv_mul (iteratedLogGamma_mem_eventuallySmoothSubring n)
      (iteratedLogGerm_inv_sm (n + 1)), ih, inv_deriv (n + 1), iteratedLogLambda_succ,
      iteratedLogGamma_succ]
    ring

/-- Riccati identity $-(2 \lambda_n' + \lambda_n^2) = \omega_n = \sum_{k=0}^n \gamma_k^2$ for the
iterated logarithmic scales. -/
theorem omega_iteratedLogLambda_eq (n : ℕ) :
    -(2 * germDeriv (iteratedLogLambda n) + iteratedLogLambda n ^ 2) = iteratedLogOmega n := by
  have lambda_smooth : ∀ m : ℕ, iteratedLogLambda m ∈ eventuallySmoothSubring := fun m ↦
    eventuallySmoothSubring.sum_mem fun k _ ↦ iteratedLogGamma_mem_eventuallySmoothSubring k
  induction n with
  | zero =>
    rw [iteratedLogLambda, iteratedLogOmega, Finset.range_one, Finset.sum_singleton,
      Finset.sum_singleton, germDeriv_iteratedLogGamma 0, iteratedLogLambda, Finset.range_one,
      Finset.sum_singleton]
    ring
  | succ n ih =>
    have hgam_d := germDeriv_iteratedLogGamma (n + 1)
    rw [iteratedLogLambda_succ] at hgam_d
    rw [iteratedLogLambda_succ, iteratedLogOmega_succ, ← ih,
      germDeriv_add (lambda_smooth n) (iteratedLogGamma_mem_eventuallySmoothSubring (n + 1)),
      hgam_d]
    ring

/-- Shift ring endomorphism $\tau_d([f]) := [t \mapsto f(t + d)]$ on
$\mathrm{Germ}(\mathrm{atTop}, \mathbb{R})$. -/
noncomputable def germShift (d : ℝ) : Germ (α := ℝ) atTop ℝ →+* Germ (α := ℝ) atTop ℝ :=
  compTendstoRingHom (fun t : ℝ ↦ t + d) (tendsto_atTop_add_const_right atTop d tendsto_id)

@[simp] theorem germShift_coe (d : ℝ) (f : ℝ → ℝ) :
    germShift d (f : Germ (α := ℝ) atTop ℝ) = ((fun t ↦ f (t + d)) : Germ (α := ℝ) atTop ℝ) := by
  rw [germShift, compTendstoRingHom_apply, Germ.coe_compTendsto]
  rfl

/-- Shifted subring $H \circ (x + d) := \tau_d(H)$ of
$\mathrm{Germ}(\mathrm{atTop}, \mathbb{R})$. -/
noncomputable def hardyShift (d : ℝ) (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    Subring (Germ (α := ℝ) atTop ℝ) :=
  H.map (germShift d)

/-- The shift endomorphism $\tau_d$ commutes with `germDeriv` on $\mathcal{C}^{<\infty}$. -/
theorem germDeriv_germShift (d : ℝ) {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) :
    germDeriv (germShift d f) = germShift d (germDeriv f) := by
  induction f using Germ.inductionOn with
  | h g =>
    rw [germShift_coe, germDeriv_coe, germDeriv_coe, germShift_coe]
    apply Germ.coe_eq.mpr
    have htd : Filter.Tendsto (fun t : ℝ ↦ t + d) atTop atTop :=
      tendsto_atTop_add_const_right atTop d tendsto_id
    filter_upwards [htd.eventually
      (eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hf)] with t hgt
    have hd : HasDerivAt (fun s : ℝ ↦ g (s + d)) (deriv g (t + d) * 1) t :=
      hgt.hasDerivAt.comp t ((hasDerivAt_id t).add_const d)
    simpa only [mul_one] using hd.deriv

/-- Translation invariance of Hardy subfields: if $H$ is a Rosenlicht Hardy subfield, then so is
$H \circ (x + d)$, and $\mathcal{C}^\infty$ / $\mathcal{C}^\omega$ regularity is preserved. -/
theorem IsHardySubfield.isHardySubfield_hardyShift {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardySubfield H) (d : ℝ) :
    IsHardySubfield (hardyShift d H) ∧
      (H ≤ eventuallyCInftySubring → hardyShift d H ≤ eventuallyCInftySubring) ∧
      (H ≤ eventuallyAnalyticSubring → hardyShift d H ≤ eventuallyAnalyticSubring) := by
  have htd : Filter.Tendsto (fun t : ℝ ↦ t + d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d tendsto_id
  refine ⟨isHardySubfield_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hf_sm := hH.le_eventuallySmooth hf
    induction f using Germ.inductionOn with
    | h g =>
      rw [germShift_coe]
      intro k
      filter_upwards [htd.eventually (hf_sm k)] with t hgt
      exact hgt.comp t (contDiffAt_id.add contDiffAt_const)
  · rintro _ ⟨f, hf, rfl⟩
    rw [germDeriv_germShift d (hH.le_eventuallySmooth hf)]
    exact ⟨germDeriv f, hH.germDeriv_mem hf, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩ hne
    have hf0 : f ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
    have hmul : germShift d f * germShift d f⁻¹ = 1 := by
      rw [← map_mul, hH.mul_inv_cancel hf hf0, map_one]
    have hinv_eq : (germShift d f)⁻¹ = germShift d f⁻¹ := by
      induction f using Germ.inductionOn with
      | h g =>
        rw [← Germ.coe_inv, germShift_coe, germShift_coe, ← Germ.coe_inv]
        rfl
    exact ⟨⟨f⁻¹, hH.inv_mem hf, hinv_eq.symm⟩, hinv_eq ▸ hmul⟩
  · rintro hinf _ ⟨f, hf, rfl⟩
    have hf_inf := hinf hf
    induction f using Germ.inductionOn with
    | h g =>
      rw [germShift_coe, mem_eventuallyCInftySubring_iff, isEventuallyContDiffOrder_coe]
      have hg_ev := (isEventuallyContDiffOrder_coe ∞).mp (mem_eventuallyCInftySubring_iff.mp hf_inf)
      filter_upwards [htd.eventually hg_ev] with t hgt
      have had : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s + d) t := contDiffAt_id.add contDiffAt_const
      exact hgt.comp t had
  · rintro han _ ⟨f, hf, rfl⟩
    have hf_an := han hf
    induction f using Germ.inductionOn with
    | h g =>
      rw [germShift_coe, mem_eventuallyAnalyticSubring_iff, isEventuallyContDiffOrder_coe]
      have hg_ev := (isEventuallyContDiffOrder_coe ω).mp
        (mem_eventuallyAnalyticSubring_iff.mp hf_an)
      filter_upwards [htd.eventually hg_ev] with t hgt
      exact hgt.comp t (contDiffAt_id.add contDiffAt_const)

end Filter.Germ
