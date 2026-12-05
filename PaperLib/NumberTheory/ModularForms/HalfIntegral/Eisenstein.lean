module

public import PaperLib.NumberTheory.ModularForms.HalfIntegral.ThetaWitness
public import TauCeti.LinearAlgebra.IntegralLattice.Level
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
public import TauCeti.NumberTheory.IntegralLattice.ClassNumber
public import TauCeti.NumberTheory.IntegralLattice.Mass
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import TauCeti.NumberTheory.ModularForms.ThetaSeries.BoundedAtCusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.SqrtTwoCubic

/-! # Half-Integral Weight Modular Forms, Petersson Orthogonality, and Ternary Genus Theta Series
This module develops the general space $M_{k+1/2}(\Gamma_0(4N), \chi)$ of half-integral weight
modular forms with Dirichlet character $\chi$, its cusp subspace $S_{k+1/2}(\Gamma_0(4N), \chi)$,
the half-integral Petersson pairing over fundamental domains of $\Gamma_0(4N)$, the
Petersson-orthogonal Eisenstein subspace $\mathcal{E}_{k+1/2}(\Gamma_0(4N), \chi)$, and the
genus-averaged theta series of a positive definite ternary integral lattice.

## Main declarations
- `PaperLib.HalfIntegralModular.HalfIntegralModularForm`: bundled space
  $M_{k+1/2}(\Gamma_0(4N), \chi)$ with `FunLike`, `AddCommGroup`, and `Module ℂ` instances.
- `PaperLib.HalfIntegralModular.HalfIntegralCuspFormWithChar`: bundled cusp form space
  $S_{k+1/2}(\Gamma_0(4N), \chi)$ with inclusion `toModularForm` into
  `HalfIntegralModularForm N k χ`.
- `PaperLib.HalfIntegralModular.gamma0FundamentalDomain`,
  `PaperLib.HalfIntegralModular.peterssonHalfIntegrand`,
  `PaperLib.HalfIntegralModular.peterssonInnerHalf`: half-integral weight Petersson pairing over a
  fundamental domain for $\Gamma_0(4N)$.
- `PaperLib.HalfIntegralModular.eisensteinSubspace`: the $\mathbb{C}$-submodule
  $\mathcal{E}_{k+1/2}(\Gamma_0(4N), \chi) \le M_{k+1/2}(\Gamma_0(4N), \chi)$ orthogonal to
  all cusp forms in $S_{k+1/2}(\Gamma_0(4N), \chi)$.
- `PaperLib.HalfIntegralModular.ternaryGenusThetaFun`: the genus-averaged theta series of a positive
  definite ternary integral lattice on $\mathbb{H}$, with `summable_ternaryGenusThetaFun`
  and `ternaryGenusThetaFun_coeff_zero_eq_mass`.
- `PaperLib.HalfIntegralModular.jacobiThetaTwoMulCubed`,
  `PaperLib.HalfIntegralModular.jacobiThetaTwoMulCubed_ne_zero`: proved under standard Lean axioms,
  base-case witness $\theta(2z)^3 \in M_{3/2}(\Gamma_0(4), 1) \setminus \{0\}$.
- `PaperLib.HalfIntegralModular.jacobiTheta_six_mul_cubed_not_mem_one`,
  `PaperLib.HalfIntegralModular.jacobiTheta_six_mul_cubed_not_slash_legendreThree`,
  `PaperLib.HalfIntegralModular.jacobiTheta_six_mul_cubed_not_gamma0_four`: sharpness
  counterexamples in Lean with standard axioms for level and character shifts of $\theta(2z)^3$ at
  $l = 3$. -/

public section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Topology
open UpperHalfPlane
open scoped ComplexConjugate Manifold MatrixGroups ModularForm Pointwise Real

namespace PaperLib.HalfIntegralModular

/-! ### 1. Half-integral weight modular forms and cusp forms with character -/

/-- A modular form of half-integral weight $k + 1/2$, level $4N$, and Dirichlet character $\chi$
modulo $4N$. -/
structure HalfIntegralModularForm (N k : ℕ) (χ : DirichletCharacter ℂ (4 * N)) where
  /-- Underlying complex-valued function on the upper half-plane $\mathbb{H}$. -/
  toFun : ℍ → ℂ
  /-- Holomorphy of `toFun` on $\mathbb{H}$. -/
  holo' : MDiff toFun
  /-- Weight-$(k + 1/2)$ transformation law under $\Gamma_0(4N)$ with character $\chi$ and
  Shimura's multiplier. -/
  slash_eq' : ∀ γ ∈ CongruenceSubgroup.Gamma0 (4 * N), ∀ z : ℍ,
    toFun (γ • z) = χ (γ 1 1) * shimuraJ γ z ^ (2 * k + 1) * toFun z
  /-- Boundedness of $f|_{k+1/2}\gamma$ as $\mathrm{im}\, z \to \infty$ at every cusp
  $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
  bounded_at_cusps' : ∀ γ : SL(2, ℤ),
    UpperHalfPlane.IsBoundedAtImInfty (halfSlash k toFun (metaplecticOfSL γ))

private lemma isBoundedAtImInfty_zero : UpperHalfPlane.IsBoundedAtImInfty (0 : ℍ → ℂ) :=
  (UpperHalfPlane.isBoundedAtImInfty_iff).mpr ⟨0, 0, fun _ _ ↦ by simp⟩

private lemma isBoundedAtImInfty_add {f g : ℍ → ℂ} (hf : UpperHalfPlane.IsBoundedAtImInfty f)
    (hg : UpperHalfPlane.IsBoundedAtImInfty g) : UpperHalfPlane.IsBoundedAtImInfty (f + g) := by
  obtain ⟨Cf, Mf, hCf⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf
  obtain ⟨Cg, Mg, hCg⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hg
  exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨Cf + Cg, max Mf Mg, fun z hz ↦
    (norm_add_le _ _).trans
      (add_le_add (hCf z (le_trans (le_max_left _ _) hz)) (hCg z (le_trans (le_max_right _ _) hz)))⟩

private lemma isBoundedAtImInfty_neg {f : ℍ → ℂ} (hf : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.IsBoundedAtImInfty (-f) := by
  obtain ⟨C, M, hC⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf
  exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨C, M, fun z hz ↦ by simpa using hC z hz⟩

private lemma isBoundedAtImInfty_sub {f g : ℍ → ℂ} (hf : UpperHalfPlane.IsBoundedAtImInfty f)
    (hg : UpperHalfPlane.IsBoundedAtImInfty g) : UpperHalfPlane.IsBoundedAtImInfty (f - g) := by
  simpa [sub_eq_add_neg] using isBoundedAtImInfty_add hf (isBoundedAtImInfty_neg hg)

private lemma isBoundedAtImInfty_smul {f : ℍ → ℂ} (c : ℂ)
    (hf : UpperHalfPlane.IsBoundedAtImInfty f) : UpperHalfPlane.IsBoundedAtImInfty (c • f) := by
  obtain ⟨C, M, hC⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf
  exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨‖c‖ * C, M, fun z hz ↦ by
    simpa [norm_mul] using mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c)⟩

namespace HalfIntegralModularForm

variable {N k : ℕ} {χ : DirichletCharacter ℂ (4 * N)}

/-- Function coercion on `HalfIntegralModularForm N k χ`. -/
instance instFunLike : FunLike (HalfIntegralModularForm N k χ) ℍ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for half-integral weight modular forms. -/
@[ext] lemma ext {f g : HalfIntegralModularForm N k χ} (h : ∀ z : ℍ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Every half-integral weight modular form is holomorphic on $\mathbb{H}$. -/
lemma holo (f : HalfIntegralModularForm N k χ) : MDiff f := f.holo'

/-- Weight-$(k + 1/2)$ transformation equation of `f` under $\gamma \in \Gamma_0(4N)$. -/
lemma slash_eq (f : HalfIntegralModularForm N k χ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * N)) (z : ℍ) :
    f (γ • z) = χ (γ 1 1) * shimuraJ γ z ^ (2 * k + 1) * f z :=
  f.slash_eq' γ hγ z

/-- Boundedness of $f|_{k+1/2}\gamma$ at $i\infty$ for any $\gamma \in \mathrm{SL}_2(\mathbb{Z})$.
-/
lemma bounded_at_cusps (f : HalfIntegralModularForm N k χ) (γ : SL(2, ℤ)) :
    UpperHalfPlane.IsBoundedAtImInfty (halfSlash k f (metaplecticOfSL γ)) :=
  f.bounded_at_cusps' γ

/-- The zero half-integral weight modular form. -/
instance instZero : Zero (HalfIntegralModularForm N k χ) where
  zero := ⟨0, mdifferentiable_const, fun _ _ _ ↦ by simp, fun γ ↦ by
    simpa [show halfSlash k (0 : ℍ → ℂ) (metaplecticOfSL γ) = 0 from by
      ext z; simp [halfSlash_def]] using isBoundedAtImInfty_zero⟩

/-- `HalfIntegralModularForm N k χ` is inhabited by `0`. -/
instance instInhabited : Inhabited (HalfIntegralModularForm N k χ) := ⟨0⟩

/-- Pointwise addition of half-integral weight modular forms. -/
instance instAdd : Add (HalfIntegralModularForm N k χ) where
  add f g := ⟨f + g, f.holo.add g.holo,
    fun γ hγ z ↦ by simp only [Pi.add_apply, f.slash_eq hγ z, g.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_add] using
      isBoundedAtImInfty_add (f.bounded_at_cusps γ) (g.bounded_at_cusps γ)⟩

/-- Pointwise negation of half-integral weight modular forms. -/
instance instNeg : Neg (HalfIntegralModularForm N k χ) where
  neg f := ⟨-f, f.holo.neg, fun γ hγ z ↦ by simp only [Pi.neg_apply, f.slash_eq hγ z]; ring,
    fun γ ↦ by
      simpa [show halfSlash k (-f) (metaplecticOfSL γ) =
          -halfSlash k f (metaplecticOfSL γ) from by ext z; simp [halfSlash_def]] using
        isBoundedAtImInfty_neg (f.bounded_at_cusps γ)⟩

/-- Pointwise subtraction of half-integral weight modular forms. -/
instance instSub : Sub (HalfIntegralModularForm N k χ) where
  sub f g := ⟨f - g, f.holo.sub g.holo,
    fun γ hγ z ↦ by simp only [Pi.sub_apply, f.slash_eq hγ z, g.slash_eq hγ z]; ring,
    fun γ ↦ by
      simpa [show halfSlash k (f - g) (metaplecticOfSL γ) =
          halfSlash k f (metaplecticOfSL γ) - halfSlash k g (metaplecticOfSL γ) from by
        ext z; simp [halfSlash_def, sub_mul]] using
        isBoundedAtImInfty_sub (f.bounded_at_cusps γ) (g.bounded_at_cusps γ)⟩

/-- Pointwise complex scalar multiplication on half-integral weight modular forms. -/
instance instSMulComplex : SMul ℂ (HalfIntegralModularForm N k χ) where
  smul c f := ⟨c • ⇑f, mdifferentiable_const.mul f.holo,
    fun γ hγ z ↦ by simp only [Pi.smul_apply, smul_eq_mul, f.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_smul] using isBoundedAtImInfty_smul c (f.bounded_at_cusps γ)⟩

@[simp] lemma coe_zero : ((0 : HalfIntegralModularForm N k χ) : ℍ → ℂ) = 0 := rfl

@[simp, grind =] lemma zero_apply (z : ℍ) : (0 : HalfIntegralModularForm N k χ) z = 0 := rfl

@[simp] lemma coe_add (f g : HalfIntegralModularForm N k χ) :
    ((f + g : HalfIntegralModularForm N k χ) : ℍ → ℂ) = f + g := rfl

@[simp, grind =] lemma add_apply (f g : HalfIntegralModularForm N k χ) (z : ℍ) :
    (f + g) z = f z + g z := rfl

@[simp] lemma coe_neg (f : HalfIntegralModularForm N k χ) :
    ((-f : HalfIntegralModularForm N k χ) : ℍ → ℂ) = -f := rfl

@[simp, grind =] lemma neg_apply (f : HalfIntegralModularForm N k χ) (z : ℍ) : (-f) z = -f z := rfl

@[simp] lemma coe_sub (f g : HalfIntegralModularForm N k χ) :
    ((f - g : HalfIntegralModularForm N k χ) : ℍ → ℂ) = f - g := rfl

@[simp, grind =] lemma sub_apply (f g : HalfIntegralModularForm N k χ) (z : ℍ) :
    (f - g) z = f z - g z := rfl

@[simp] lemma coe_smul (c : ℂ) (f : HalfIntegralModularForm N k χ) :
    ((c • f : HalfIntegralModularForm N k χ) : ℍ → ℂ) = c • ⇑f := rfl

@[simp, grind =] lemma smul_apply (c : ℂ) (f : HalfIntegralModularForm N k χ) (z : ℍ) :
    (c • f) z = c * f z := rfl

/-- Additive abelian group structure on $M_{k+1/2}(\Gamma_0(4N), \chi)$. -/
instance instAddCommGroup : AddCommGroup (HalfIntegralModularForm N k χ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- Complex vector space structure on $M_{k+1/2}(\Gamma_0(4N), \chi)$. -/
instance instModule : Module ℂ (HalfIntegralModularForm N k χ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

end HalfIntegralModularForm

/-- A cusp form of half-integral weight $k + 1/2$, level $4N$, and Dirichlet character $\chi$
modulo $4N$. -/
structure HalfIntegralCuspFormWithChar (N k : ℕ) (χ : DirichletCharacter ℂ (4 * N)) where
  /-- Underlying complex-valued function on the upper half-plane $\mathbb{H}$. -/
  toFun : ℍ → ℂ
  /-- Holomorphy of `toFun` on $\mathbb{H}$. -/
  holo' : MDiff toFun
  /-- Weight-$(k + 1/2)$ transformation law under $\Gamma_0(4N)$ with character $\chi$ and
  Shimura's multiplier. -/
  slash_eq' : ∀ γ ∈ CongruenceSubgroup.Gamma0 (4 * N), ∀ z : ℍ,
    toFun (γ • z) = χ (γ 1 1) * shimuraJ γ z ^ (2 * k + 1) * toFun z
  /-- Vanishing of $f|_{k+1/2}\gamma$ as $\mathrm{im}\, z \to \infty$ at every cusp
  $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
  zero_at_cusps' : ∀ γ : SL(2, ℤ),
    Filter.Tendsto (fun z : ℍ ↦ halfSlash k toFun (metaplecticOfSL γ) z)
      UpperHalfPlane.atImInfty (𝓝 0)

namespace HalfIntegralCuspFormWithChar

variable {N k : ℕ} {χ : DirichletCharacter ℂ (4 * N)}

/-- Function coercion on `HalfIntegralCuspFormWithChar N k χ`. -/
instance instFunLike : FunLike (HalfIntegralCuspFormWithChar N k χ) ℍ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for half-integral weight cusp forms with character. -/
@[ext] lemma ext {f g : HalfIntegralCuspFormWithChar N k χ} (h : ∀ z : ℍ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Every half-integral weight cusp form with character is holomorphic on $\mathbb{H}$. -/
lemma holo (f : HalfIntegralCuspFormWithChar N k χ) : MDiff f := f.holo'

/-- Weight-$(k + 1/2)$ transformation equation of `f` under $\gamma \in \Gamma_0(4N)$. -/
lemma slash_eq (f : HalfIntegralCuspFormWithChar N k χ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * N)) (z : ℍ) :
    f (γ • z) = χ (γ 1 1) * shimuraJ γ z ^ (2 * k + 1) * f z :=
  f.slash_eq' γ hγ z

/-- Vanishing of $f|_{k+1/2}\gamma$ at $i\infty$ for any $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
lemma zero_at_cusps (f : HalfIntegralCuspFormWithChar N k χ) (γ : SL(2, ℤ)) :
    Filter.Tendsto (fun z : ℍ ↦ halfSlash k f (metaplecticOfSL γ) z)
      UpperHalfPlane.atImInfty (𝓝 0) :=
  f.zero_at_cusps' γ

/-- The zero half-integral weight cusp form with character. -/
instance instZero : Zero (HalfIntegralCuspFormWithChar N k χ) where
  zero := ⟨0, mdifferentiable_const, fun _ _ _ ↦ by simp, fun _ ↦ by simp [halfSlash_def]⟩

/-- `HalfIntegralCuspFormWithChar N k χ` is inhabited by `0`. -/
instance instInhabited : Inhabited (HalfIntegralCuspFormWithChar N k χ) := ⟨0⟩

/-- Pointwise addition of half-integral weight cusp forms with character. -/
instance instAdd : Add (HalfIntegralCuspFormWithChar N k χ) where
  add f g := ⟨f + g, f.holo.add g.holo,
    fun γ hγ z ↦ by simp only [Pi.add_apply, f.slash_eq hγ z, g.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_add] using (f.zero_at_cusps γ).add (g.zero_at_cusps γ)⟩

/-- Pointwise negation of half-integral weight cusp forms with character. -/
instance instNeg : Neg (HalfIntegralCuspFormWithChar N k χ) where
  neg f := ⟨-f, f.holo.neg,
    fun γ hγ z ↦ by simp only [Pi.neg_apply, f.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_def] using (f.zero_at_cusps γ).neg⟩

/-- Pointwise subtraction of half-integral weight cusp forms with character. -/
instance instSub : Sub (HalfIntegralCuspFormWithChar N k χ) where
  sub f g := ⟨f - g, f.holo.sub g.holo,
    fun γ hγ z ↦ by simp only [Pi.sub_apply, f.slash_eq hγ z, g.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_def, sub_mul] using (f.zero_at_cusps γ).sub (g.zero_at_cusps γ)⟩

/-- Pointwise complex scalar multiplication on half-integral weight cusp forms with character. -/
instance instSMulComplex : SMul ℂ (HalfIntegralCuspFormWithChar N k χ) where
  smul c f := ⟨c • ⇑f, mdifferentiable_const.mul f.holo,
    fun γ hγ z ↦ by simp only [Pi.smul_apply, smul_eq_mul, f.slash_eq hγ z]; ring,
    fun γ ↦ by simpa [halfSlash_smul] using tendsto_const_nhds.mul (f.zero_at_cusps γ)⟩

@[simp] lemma coe_zero : ((0 : HalfIntegralCuspFormWithChar N k χ) : ℍ → ℂ) = 0 := rfl

@[simp, grind =] lemma zero_apply (z : ℍ) : (0 : HalfIntegralCuspFormWithChar N k χ) z = 0 := rfl

@[simp] lemma coe_add (f g : HalfIntegralCuspFormWithChar N k χ) :
    ((f + g : HalfIntegralCuspFormWithChar N k χ) : ℍ → ℂ) = f + g := rfl

@[simp, grind =] lemma add_apply (f g : HalfIntegralCuspFormWithChar N k χ) (z : ℍ) :
    (f + g) z = f z + g z := rfl

@[simp] lemma coe_neg (f : HalfIntegralCuspFormWithChar N k χ) :
    ((-f : HalfIntegralCuspFormWithChar N k χ) : ℍ → ℂ) = -f := rfl

@[simp, grind =] lemma neg_apply (f : HalfIntegralCuspFormWithChar N k χ) (z : ℍ) :
    (-f) z = -f z := rfl

@[simp] lemma coe_sub (f g : HalfIntegralCuspFormWithChar N k χ) :
    ((f - g : HalfIntegralCuspFormWithChar N k χ) : ℍ → ℂ) = f - g := rfl

@[simp, grind =] lemma sub_apply (f g : HalfIntegralCuspFormWithChar N k χ) (z : ℍ) :
    (f - g) z = f z - g z := rfl

@[simp] lemma coe_smul (c : ℂ) (f : HalfIntegralCuspFormWithChar N k χ) :
    ((c • f : HalfIntegralCuspFormWithChar N k χ) : ℍ → ℂ) = c • ⇑f := rfl

@[simp, grind =] lemma smul_apply (c : ℂ) (f : HalfIntegralCuspFormWithChar N k χ) (z : ℍ) :
    (c • f) z = c * f z := rfl

/-- Additive abelian group structure on $S_{k+1/2}(\Gamma_0(4N), \chi)$. -/
instance instAddCommGroup : AddCommGroup (HalfIntegralCuspFormWithChar N k χ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- Complex vector space structure on $S_{k+1/2}(\Gamma_0(4N), \chi)$. -/
instance instModule : Module ℂ (HalfIntegralCuspFormWithChar N k χ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

/-- Canonical inclusion of a cusp form $S_{k+1/2}(\Gamma_0(4N), \chi)$ into
$M_{k+1/2}(\Gamma_0(4N), \chi)$ as a $\mathbb{C}$-linear map. -/
@[expose]
def toModularForm : HalfIntegralCuspFormWithChar N k χ →ₗ[ℂ] HalfIntegralModularForm N k χ where
  toFun f :=
    { toFun := f
      holo' := f.holo
      slash_eq' := f.slash_eq'
      bounded_at_cusps' := fun γ ↦
        UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty (f.zero_at_cusps γ) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma toModularForm_apply (f : HalfIntegralCuspFormWithChar N k χ) (z : ℍ) :
    f.toModularForm z = f z := rfl

/-- The inclusion `toModularForm` is injective. -/
lemma toModularForm_injective :
    Function.Injective (toModularForm (N := N) (k := k) (χ := χ)) :=
  fun _ _ h ↦ ext fun z ↦ DFunLike.congr_fun h z

/-- Coercion from `HalfIntegralCuspFormWithChar N k χ` to `HalfIntegralModularForm N k χ`. -/
instance instCoeModularForm :
    Coe (HalfIntegralCuspFormWithChar N k χ) (HalfIntegralModularForm N k χ) :=
  ⟨toModularForm⟩

end HalfIntegralCuspFormWithChar

/-! ### 2. Half-integral Petersson pairing and Eisenstein subspace -/

private lemma mem_gamma0_iff (N : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma sl_det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe; rwa [Matrix.det_fin_two] at h

private lemma isUnit_gamma0_one_one {N : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) : IsUnit ((γ 1 1 : ℤ) : ZMod N) := by
  obtain ⟨c₀, hc₀⟩ := (mem_gamma0_iff N γ).mp hγ
  have hdet := sl_det_eq_one γ
  refine isUnit_iff_exists_inv.mpr ⟨((γ 0 0 : ℤ) : ZMod N), ?_⟩
  rw [← Int.cast_mul, mul_comm, show γ 0 0 * γ 1 1 = 1 + γ 0 1 * γ 1 0 by
    linear_combination hdet, hc₀]
  push_cast
  simp

private lemma norm_dirichletChar_gamma0_one_one {N : ℕ} (χ : DirichletCharacter ℂ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) : ‖χ (γ 1 1)‖ = 1 := by
  obtain ⟨u, hu⟩ := isUnit_gamma0_one_one hγ
  rw [← hu]
  rcases eq_or_ne N 0 with rfl | hN
  · have hdet : γ 1 0 = 0 := by simpa using (mem_gamma0_iff 0 γ).mp hγ
    have hmul := sl_det_eq_one γ; rw [hdet, mul_zero, sub_zero] at hmul
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨_, hd⟩ | ⟨_, hd⟩
    · have hu1 : u = 1 := Units.ext (by simpa [hd] using hu)
      simp [hu1]
    · have hsq : χ (-1 : ZMod 0) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
      have hnsq : ‖χ (-1 : ZMod 0)‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
      have h1 : ‖χ (-1 : ZMod 0)‖ = 1 := by nlinarith [norm_nonneg (χ (-1 : ZMod 0))]
      rw [show (u : ZMod 0) = -1 by simpa [hd] using hu, h1]
  · have : NeZero N := ⟨hN⟩
    obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
    have hpow : χ (u : ZMod N) ^ m = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hm, Units.val_one, map_one]
    have hn : ‖χ (u : ZMod N)‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_one₀ (norm_nonneg (χ (u : ZMod N))) hlt hmpos.ne']
    · linarith [one_lt_pow₀ hgt hmpos.ne']

/-- Canonical fundamental domain for $\Gamma_0(4N)$ acting on $\mathbb{H}$, built by coset
tiling of the open standard fundamental domain $\mathcal{D}^\circ$. -/
@[expose] noncomputable def gamma0FundamentalDomain (N : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 (4 * N)).withCenter,
    ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)

/-- `gamma0FundamentalDomain N` is a measure-theoretic fundamental domain for the image of
$\Gamma_0(4N)$ in $\mathrm{PSL}_2(\mathbb{Z})$. -/
lemma isFundamentalDomain_gamma0FundamentalDomain (N : ℕ) :
    MeasureTheory.IsFundamentalDomain
      ((CongruenceSubgroup.Gamma0 (4 * N)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      (gamma0FundamentalDomain N) MeasureTheory.volume :=
  ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter
    (CongruenceSubgroup.Gamma0 (4 * N))

/-- The weight-$(k + 1/2)$ Petersson integrand
$\overline{f(\tau)} \, g(\tau) \, (\mathrm{im}\, \tau)^{k + 1/2}$ on $\mathbb{H}$. -/
@[expose] noncomputable def peterssonHalfIntegrand (k : ℕ) (f g : ℍ → ℂ) (τ : ℍ) : ℂ :=
  starRingEnd ℂ (f τ) * g τ * ((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ)

/-- Definitional equation for `peterssonHalfIntegrand`. -/
lemma peterssonHalfIntegrand_def (k : ℕ) (f g : ℍ → ℂ) (τ : ℍ) :
    peterssonHalfIntegrand k f g τ =
      starRingEnd ℂ (f τ) * g τ * ((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) := rfl

lemma peterssonHalfIntegrand_eq_petersson (k : ℕ) (f g : ℍ → ℂ) (τ : ℍ) :
    peterssonHalfIntegrand k f g τ =
      UpperHalfPlane.petersson (k : ℤ) (fun z ↦ f z * ((z.im ^ (1 / 4 : ℝ) : ℝ) : ℂ))
        (fun z ↦ g z * ((z.im ^ (1 / 4 : ℝ) : ℝ) : ℂ)) τ := by
  have hreal : (τ.im : ℝ) ^ (1 / 4 : ℝ) * (τ.im : ℝ) ^ (1 / 4 : ℝ) * (τ.im : ℝ) ^ (k : ℤ) =
      (τ.im : ℝ) ^ ((k : ℝ) + 1 / 2) := by
    rw [← Real.rpow_add τ.im_pos, ← Real.rpow_intCast, ← Real.rpow_add τ.im_pos]
    congr 1; push_cast; ring
  simp only [peterssonHalfIntegrand_def, UpperHalfPlane.petersson, map_mul, Complex.conj_ofReal]
  calc starRingEnd ℂ (f τ) * g τ * ((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ)
      = starRingEnd ℂ (f τ) * g τ *
          (((τ.im ^ (1 / 4 : ℝ) * τ.im ^ (1 / 4 : ℝ) * τ.im ^ (k : ℤ) : ℝ) : ℂ)) := by rw [hreal]
    _ = starRingEnd ℂ (f τ) * ((τ.im ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          (g τ * ((τ.im ^ (1 / 4 : ℝ) : ℝ) : ℂ)) * (τ.im : ℂ) ^ (k : ℤ) := by push_cast; ring

/-- Half-integral weight-$(k + 1/2)$ Petersson inner product of $f$ and $g$ over
`gamma0FundamentalDomain N`, expressed via `UpperHalfPlane.peterssonInner`. -/
@[expose] noncomputable def peterssonInnerHalf (N k : ℕ) (f g : ℍ → ℂ) : ℂ :=
  UpperHalfPlane.peterssonInner (k : ℤ) (gamma0FundamentalDomain N)
    (fun z ↦ f z * ((z.im ^ (1 / 4 : ℝ) : ℝ) : ℂ))
    (fun z ↦ g z * ((z.im ^ (1 / 4 : ℝ) : ℝ) : ℂ))

/-- Definitional equation for `peterssonInnerHalf` in terms of `UpperHalfPlane.peterssonInner`. -/
lemma peterssonInnerHalf_def (N k : ℕ) (f g : ℍ → ℂ) :
    peterssonInnerHalf N k f g = UpperHalfPlane.peterssonInner (k : ℤ) (gamma0FundamentalDomain N)
      (fun z ↦ f z * ((z.im ^ (1 / 4 : ℝ) : ℝ) : ℂ))
      (fun z ↦ g z * ((z.im ^ (1 / 4 : ℝ) : ℝ) : ℂ)) := rfl

lemma peterssonInnerHalf_eq_integral (N k : ℕ) (f g : ℍ → ℂ) :
    peterssonInnerHalf N k f g =
      ∫ τ in gamma0FundamentalDomain N, peterssonHalfIntegrand k f g τ := by
  rw [peterssonInnerHalf_def, UpperHalfPlane.peterssonInner_def]
  exact MeasureTheory.integral_congr_ae
    (Eventually.of_forall fun τ ↦ (peterssonHalfIntegrand_eq_petersson k f g τ).symm)

private lemma mem_gamma0_four_of_dvd {N : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * N)) : γ ∈ CongruenceSubgroup.Gamma0 4 :=
  (mem_gamma0_iff 4 γ).mpr
    (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right 4 N)) ((mem_gamma0_iff (4 * N) γ).mp hγ))

private lemma sl_im_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / ‖UpperHalfPlane.denom γ z‖ ^ 2 := by
  rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.det_mapGL]

private lemma peterssonHalfIntegrand_smul_gamma0 {N k : ℕ} {χ : DirichletCharacter ℂ (4 * N)}
    (f : HalfIntegralModularForm N k χ) (g : HalfIntegralCuspFormWithChar N k χ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * N)) (τ : ℍ) :
    peterssonHalfIntegrand k f g (γ • τ) = peterssonHalfIntegrand k f g τ := by
  have hγ4 := mem_gamma0_four_of_dvd hγ
  have hden_pos : 0 < ‖UpperHalfPlane.denom γ τ‖ :=
    norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
  have hχ_norm : starRingEnd ℂ (χ ((γ 1 1 : ℤ) : ZMod (4 * N))) *
      χ ((γ 1 1 : ℤ) : ZMod (4 * N)) = 1 := by
    rw [Complex.conj_mul', norm_dirichletChar_gamma0_one_one χ hγ]; norm_num
  have hj_sq : starRingEnd ℂ (shimuraJ γ τ ^ (2 * k + 1)) * (shimuraJ γ τ ^ (2 * k + 1)) =
      ((‖UpperHalfPlane.denom γ τ‖ ^ (2 * k + 1 : ℕ) : ℝ) : ℂ) := by
    rw [Complex.conj_mul', norm_pow, norm_shimuraJ_of_mem_gamma0 hγ4 τ, ← Complex.ofReal_pow,
      ← pow_mul, mul_comm, pow_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have him : ((γ • τ).im ^ ((k : ℝ) + 1 / 2) : ℝ) =
      τ.im ^ ((k : ℝ) + 1 / 2) / ‖UpperHalfPlane.denom γ τ‖ ^ (2 * k + 1) := by
    rw [sl_im_smul_eq, Real.div_rpow τ.im_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hden_pos.le,
      show (2 : ℕ) * ((k : ℝ) + 1 / 2) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [peterssonHalfIntegrand_def, f.slash_eq hγ τ, g.slash_eq hγ τ, him, peterssonHalfIntegrand_def]
  have hden_pow_ne : ((‖UpperHalfPlane.denom γ τ‖ ^ (2 * k + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hden_pos (2 * k + 1)).ne'
  simp only [map_mul, Complex.ofReal_div]
  rw [show (starRingEnd ℂ (χ (γ 1 1)) * starRingEnd ℂ (shimuraJ γ τ ^ (2 * k + 1)) *
      starRingEnd ℂ (f τ)) * (χ (γ 1 1) * shimuraJ γ τ ^ (2 * k + 1) * g τ) *
      (((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) /
        ((‖UpperHalfPlane.denom γ τ‖ ^ (2 * k + 1) : ℝ) : ℂ)) =
      (starRingEnd ℂ (χ ((γ 1 1 : ℤ) : ZMod (4 * N))) * χ ((γ 1 1 : ℤ) : ZMod (4 * N))) *
      (starRingEnd ℂ (shimuraJ γ τ ^ (2 * k + 1)) * shimuraJ γ τ ^ (2 * k + 1)) *
      (starRingEnd ℂ (f τ) * g τ) * (((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) /
        ((‖UpperHalfPlane.denom γ τ‖ ^ (2 * k + 1) : ℝ) : ℂ)) by ring,
    hχ_norm, one_mul, hj_sq]
  field_simp [hden_pow_ne]

private lemma peterssonHalfIntegrand_psl_smul {N k : ℕ} {χ : DirichletCharacter ℂ (4 * N)}
    (f : HalfIntegralModularForm N k χ) (g : HalfIntegralCuspFormWithChar N k χ)
    (h : (CongruenceSubgroup.Gamma0 (4 * N)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
    (τ : ℍ) :
    peterssonHalfIntegrand k f g ((h : PSL(2, ℤ)) • τ) = peterssonHalfIntegrand k f g τ := by
  obtain ⟨γ, hγ, hg⟩ := h.2
  rw [← hg, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul]
  exact peterssonHalfIntegrand_smul_gamma0 f g hγ τ

private lemma peterssonHalfIntegrand_smul_sl (k : ℕ) (f g : ℍ → ℂ) (δ : SL(2, ℤ)) (τ : ℍ) :
    peterssonHalfIntegrand k f g (δ • τ) =
      peterssonHalfIntegrand k (halfSlash k f (metaplecticOfSL δ))
        (halfSlash k g (metaplecticOfSL δ)) τ := by
  have hden_pos : 0 < ‖UpperHalfPlane.denom δ τ‖ :=
    norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero δ τ)
  have hnorm_fac : ‖(metaplecticOfSL δ).factor τ‖ = ‖UpperHalfPlane.denom δ τ‖ ^ (1 / 2 : ℝ) := by
    have h := (metaplecticOfSL δ).norm_factor τ
    have hdet : (metaplecticOfSL δ).mat.val.det = 1 := by
      rw [metaplecticOfSL_mat, ← Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.SpecialLinearGroup.det_mapGL]; rfl
    rw [hdet, Real.one_rpow, one_mul] at h
    simpa [metaplecticOfSL_mat, UpperHalfPlane.denom,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h
  have hnorm : ‖((metaplecticOfSL δ).factor τ) ^ (-(2 * k + 1 : ℤ))‖ =
      ‖UpperHalfPlane.denom δ τ‖ ^ (-((k : ℝ) + 1 / 2)) := by
    rw [norm_zpow, hnorm_fac, ← Real.rpow_intCast, ← Real.rpow_mul hden_pos.le]
    congr 1; push_cast; ring
  have hfac_sq : starRingEnd ℂ (((metaplecticOfSL δ).factor τ) ^ (-(2 * k + 1 : ℤ))) *
      (((metaplecticOfSL δ).factor τ) ^ (-(2 * k + 1 : ℤ))) =
      ((‖UpperHalfPlane.denom δ τ‖ ^ (-(2 * k + 1 : ℤ)) : ℝ) : ℂ) := by
    rw [Complex.conj_mul', hnorm, ← Complex.ofReal_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hden_pos.le,
      show (-((k : ℝ) + 1 / 2)) * (2 : ℕ) = ((-(2 * (k : ℤ) + 1) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
  have him : ((δ • τ).im ^ ((k : ℝ) + 1 / 2) : ℝ) =
      τ.im ^ ((k : ℝ) + 1 / 2) * ‖UpperHalfPlane.denom δ τ‖ ^ (-(2 * k + 1 : ℤ)) := by
    rw [sl_im_smul_eq, Real.div_rpow τ.im_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hden_pos.le,
      show (2 : ℕ) * ((k : ℝ) + 1 / 2) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, div_eq_mul_inv,
      show (-(2 * k + 1 : ℤ)) = -((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl,
      _root_.zpow_neg, zpow_natCast]
  simp only [peterssonHalfIntegrand_def, halfSlash_def, metaplecticOfSL_mat]
  change starRingEnd ℂ (f (δ • τ)) * g (δ • τ) * (((δ • τ).im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) = _
  rw [him, Complex.ofReal_mul]
  rw [show starRingEnd ℂ (f (δ • τ)) * g (δ • τ) *
      (((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
        ((‖UpperHalfPlane.denom δ τ‖ ^ (-(2 * k + 1 : ℤ)) : ℝ) : ℂ)) =
      starRingEnd ℂ (f (δ • τ) * (metaplecticOfSL δ).factor τ ^ (-(2 * k + 1 : ℤ))) *
        (g (δ • τ) * (metaplecticOfSL δ).factor τ ^ (-(2 * k + 1 : ℤ))) *
        ((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) by rw [← hfac_sq]; simp only [map_mul]; ring]; rfl

private lemma conj_T_zpow_entries (γ : SL(2, ℤ)) (N : ℕ) :
    (γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹) 1 0 = -((4 * N : ℤ) * γ 1 0 ^ 2) ∧
      (γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹) 1 1 = 1 + 4 * N * γ 1 0 * γ 0 0 := by
  have hinv : (γ⁻¹ : SL(2, ℤ)) 0 0 = γ 1 1 ∧ (γ⁻¹ : SL(2, ℤ)) 1 0 = -γ 1 0 ∧
      (γ⁻¹ : SL(2, ℤ)) 0 1 = -γ 0 1 ∧ (γ⁻¹ : SL(2, ℤ)) 1 1 = γ 0 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_T_zpow, hinv]
  exact ⟨by simp; ring, by simp; linear_combination sl_det_eq_one γ⟩

private lemma kroneckerSym_sq_one_of_sl (δ : SL(2, ℤ)) :
    (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) ^ 2 = 1 := by
  have hcop : (δ 1 0).gcd (δ 1 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-δ 0 1, δ 0 0, by linear_combination sl_det_eq_one δ⟩
  rcases TauCeti.kroneckerSym_trichotomy (δ 1 0) (δ 1 1) with h | h | h
  · exact absurd (TauCeti.kroneckerSym_eq_zero_iff.mp h) (not_not.mpr hcop)
  all_goals simp [h]

private lemma cpow_half_div_eq_of_same_im_sign {w₁ w₂ : ℂ}
    (h : (0 < w₁.im ∧ 0 < w₂.im) ∨ (w₁.im < 0 ∧ w₂.im < 0)) :
    (w₁ / w₂) ^ (1 / 2 : ℂ) = w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ) := by
  have hw₁ : w₁ ≠ 0 := fun e ↦ by rcases h with ⟨a, _⟩ | ⟨a, _⟩ <;> simp [e] at a
  have hw₂ : w₂ ≠ 0 := fun e ↦ by rcases h with ⟨_, b⟩ | ⟨_, b⟩ <;> simp [e] at b
  have arg_pos {w : ℂ} (hw : 0 < w.im) : w.arg ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le)
        fun e ↦ by have := Complex.arg_eq_zero_iff.mp e.symm; linarith,
      Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')⟩
  have arg_neg {w : ℂ} (hw : w.im < 0) : w.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.mpr hw⟩
  have harg : -Real.pi < w₁.arg - w₂.arg ∧ w₁.arg - w₂.arg < Real.pi := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 := arg_pos h1; have a2 := arg_pos h2
      exact ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
    · have a1 := arg_neg h1; have a2 := arg_neg h2
      exact ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  have hsq : (w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ)) ^ 2 = w₁ / w₂ := by
    rw [div_pow, sq, ← Complex.cpow_add _ _ hw₁, sq, ← Complex.cpow_add _ _ hw₂]; norm_num
  have hre : 0 < (w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hw₁, Complex.cpow_def_of_ne_zero hw₂, ← Complex.exp_sub,
      ← sub_mul, Complex.exp_re, show ((Complex.log w₁ - Complex.log w₂) * (1 / 2 : ℂ)).im =
        (w₁.arg - w₂.arg) / 2 by simp [Complex.log_im]; ring]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  rw [← hsq, one_div]; exact Complex.sq_cpow_two_inv (by simpa [one_div] using hre)

private lemma periodic_halfSlash_char_eight_mul {N k : ℕ} {χ : DirichletCharacter ℂ (4 * N)}
    (f : HalfIntegralCuspFormWithChar N k χ) (γ : SL(2, ℤ)) (z : ℍ) :
    halfSlash k f (metaplecticOfSL γ) (((8 * N : ℕ) : ℝ) +ᵥ z) =
      halfSlash k f (metaplecticOfSL γ) z := by
  let δ := γ * ModularGroup.T ^ (4 * N : ℤ) * γ⁻¹
  have hconj (w : ℍ) :
      halfSlash k f (metaplecticOfSL γ) (((4 * N : ℕ) : ℝ) +ᵥ w) =
        (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) *
          halfSlash k f (metaplecticOfSL γ) w := by
    let w' : ℍ := ((4 * N : ℕ) : ℝ) +ᵥ w
    let u := (UpperHalfPlane.denom γ w') ^ (1 / 2 : ℂ)
    let v := (UpperHalfPlane.denom γ w) ^ (1 / 2 : ℂ)
    obtain ⟨hδ10, hδ11_eq⟩ := conj_T_zpow_entries γ N
    have hδ : δ ∈ CongruenceSubgroup.Gamma0 (4 * N) :=
      (mem_gamma0_iff _ _).mpr (hδ10 ▸ dvd_neg.mpr (dvd_mul_right _ _))
    have hδ11 : δ 1 1 % 4 = 1 := by
      rw [show δ 1 1 = 1 + 4 * (N * γ 1 0 * γ 0 0) by linear_combination hδ11_eq]; omega
    have hχ1 : χ (δ 1 1) = 1 := by
      rw [show ((δ 1 1 : ℤ) : ZMod (4 * N)) = 1 by
          rw [show δ 1 1 = 1 + ((4 * N : ℕ) : ℤ) * (γ 1 0 * γ 0 0) by
              push_cast; linear_combination hδ11_eq,
            Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast,
            ZMod.natCast_self, zero_mul, add_zero],
        map_one]
    have hTsmul : ModularGroup.T ^ (4 * N : ℤ) • w = w' := by
      rw [UpperHalfPlane.modular_T_zpow_smul]; simp [w']
    have hγT : γ • w' = δ • (γ • w) := by
      rw [← hTsmul, ← mul_smul, ← mul_smul]; congr 1; simp [δ]
    have hden_rel : UpperHalfPlane.denom δ ((γ • w : ℍ) : ℂ) =
        UpperHalfPlane.denom γ w' / UpperHalfPlane.denom γ w := by
      have sl_denom_mul (g₁ g₂ : SL(2, ℤ)) (x : ℍ) :
          UpperHalfPlane.denom (g₁ * g₂ : SL(2, ℤ)) x =
            UpperHalfPlane.denom g₁ ((g₂ • x : ℍ) : ℂ) * UpperHalfPlane.denom g₂ x := by
        have h := UpperHalfPlane.denom_cocycle_σ (Matrix.SpecialLinearGroup.mapGL ℝ g₁)
          (Matrix.SpecialLinearGroup.mapGL ℝ g₂) x
        have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ g₂) =
            ContinuousAlgEquiv.refl ℝ ℂ := by simp [UpperHalfPlane.σ]
        rw [hσ, ContinuousAlgEquiv.refl_apply] at h
        change UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (g₁ * g₂)) x = _
        rw [map_mul]; exact h
      have h1 := sl_denom_mul δ γ w
      have h2 := sl_denom_mul γ (ModularGroup.T ^ (4 * N : ℤ)) w
      have hdenT : UpperHalfPlane.denom (ModularGroup.T ^ (4 * N : ℤ) : SL(2, ℤ)) w = 1 := by
        rw [ModularGroup.denom_apply]; simp [ModularGroup.coe_T_zpow]
      rw [show δ * γ = γ * ModularGroup.T ^ (4 * N : ℤ) from by simp [δ]] at h1
      rw [hTsmul, hdenT, mul_one] at h2
      rw [eq_div_iff (UpperHalfPlane.denom_ne_zero γ w), ← h1]; exact h2
    have hsqrt : (UpperHalfPlane.denom δ ((γ • w : ℍ) : ℂ)) ^ (1 / 2 : ℂ) = u / v := by
      rw [hden_rel]
      by_cases hc : γ 1 0 = 0
      · have h11_ne : (γ 1 1 : ℂ) ≠ 0 := fun h0 ↦ by
          have hdet := sl_det_eq_one γ; rw [Int.cast_eq_zero] at h0; simp [hc, h0] at hdet
        simp only [u, v, ModularGroup.denom_apply, hc, Int.cast_zero, zero_mul, zero_add]
        rw [div_self h11_ne, Complex.one_cpow,
          div_self ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr h11_ne)]
      · have him1 : (UpperHalfPlane.denom γ w').im = (γ 1 0 : ℝ) * w.im := by
          rw [ModularGroup.denom_apply, UpperHalfPlane.coe_vadd]; simp
        have him2 : (UpperHalfPlane.denom γ w).im = (γ 1 0 : ℝ) * w.im := by
          simp [ModularGroup.denom_apply]
        refine cpow_half_div_eq_of_same_im_sign ?_
        rcases lt_or_gt_of_ne hc with hc' | hc'
        · exact Or.inr ⟨him1 ▸ mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc') w.im_pos,
            him2 ▸ mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc') w.im_pos⟩
        · exact Or.inl ⟨him1 ▸ mul_pos (Int.cast_pos.mpr hc') w.im_pos,
            him2 ▸ mul_pos (Int.cast_pos.mpr hc') w.im_pos⟩
    have hj : shimuraJ δ (γ • w) ^ (2 * k + 1) =
        (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) * u ^ (2 * k + 1 : ℤ) *
          v ^ (-(2 * k + 1 : ℤ)) := by
      rw [shimuraJ_def, shimuraEps_of_emod_four_eq_one hδ11, inv_one, mul_one, mul_pow, hsqrt,
        div_pow, show (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) ^ (2 * k + 1) =
          TauCeti.kroneckerSym (δ 1 0) (δ 1 1) by
            rw [pow_add, pow_mul, kroneckerSym_sq_one_of_sl δ, one_pow, one_mul, pow_one],
        div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg]
      push_cast; ring
    have hcancel : u ^ (2 * k + 1 : ℤ) * u ^ (-(2 * k + 1 : ℤ)) = 1 := by
      rw [← zpow_add₀ ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
        (UpperHalfPlane.denom_ne_zero _ _)), add_neg_cancel, zpow_zero]
    change f (γ • w') * u ^ (-(2 * k + 1 : ℤ)) =
      (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) * (f (γ • w) * v ^ (-(2 * k + 1 : ℤ)))
    rw [hγT, f.slash_eq hδ (γ • w), hχ1, one_mul, hj]
    rw [show (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) * u ^ (2 * k + 1 : ℤ) *
        v ^ (-(2 * k + 1 : ℤ)) * f (γ • w) * u ^ (-(2 * k + 1 : ℤ)) =
        (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) * (f (γ • w) * v ^ (-(2 * k + 1 : ℤ))) *
        (u ^ (2 * k + 1 : ℤ) * u ^ (-(2 * k + 1 : ℤ))) by ring, hcancel, mul_one]
  have hv : (((8 * N : ℕ) : ℝ) +ᵥ z) = ((4 * N : ℕ) : ℝ) +ᵥ (((4 * N : ℕ) : ℝ) +ᵥ z) := by
    ext; simp; ring
  rw [hv, hconj (((4 * N : ℕ) : ℝ) +ᵥ z), hconj z, ← mul_assoc, ← sq,
    kroneckerSym_sq_one_of_sl δ, one_mul]

private lemma periodic_comp_ofComplex_of_vadd {g : ℍ → ℂ} {h : ℝ}
    (hg : ∀ z : ℍ, g (h +ᵥ z) = g z) : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) h := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + h).im := by simpa using hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw']
    rw [show (⟨w + h, hw'⟩ : ℍ) = h +ᵥ ⟨w, hw⟩ from by ext; simp [add_comm], hg]
  · have hw' : (w + h).im ≤ 0 := by simpa using not_lt.mp hw
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hw']

private lemma peterssonHalfIntegrand_bounded {N k : ℕ} (hN : 1 ≤ N)
    {χ : DirichletCharacter ℂ (4 * N)} (f : HalfIntegralModularForm N k χ)
    (g : HalfIntegralCuspFormWithChar N k χ) :
    ∃ C : ℝ, ∀ τ : ℍ, ‖peterssonHalfIntegrand k f g τ‖ ≤ C := by
  have : NeZero (4 * N) := ⟨by omega⟩
  let φ := peterssonHalfIntegrand k f g
  have hφ_cont : Continuous φ :=
    ((Complex.continuous_conj.comp f.holo.continuous).mul g.holo.continuous).mul
      (Complex.continuous_ofReal.comp
        (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ Or.inl τ.im_ne_zero))
  have hφ_cusp : ∀ γ : SL(2, ℤ),
      (fun τ : ℍ ↦ φ (γ • τ)) =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := by
    intro γ
    let fγ := halfSlash k f (metaplecticOfSL γ)
    let gγ := halfSlash k g (metaplecticOfSL γ)
    have hg_zero : UpperHalfPlane.IsZeroAtImInfty gγ := g.zero_at_cusps γ
    have hg_exp := hg_zero.exp_decay_atImInfty (by positivity : 0 < ((8 * N : ℕ) : ℝ))
      (periodic_comp_ofComplex_of_vadd (periodic_halfSlash_char_eight_mul g γ))
      (halfSlash_mdiff k g.holo (metaplecticOfSL γ)) hg_zero.isBoundedAtImInfty
    have htend : Filter.Tendsto (fun τ : ℍ ↦ Real.exp (-2 * Real.pi * τ.im / ((8 * N : ℕ) : ℝ)) *
        τ.im ^ ((k : ℝ) + 1 / 2)) UpperHalfPlane.atImInfty (𝓝 0) := by
      have hlimb := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) + 1 / 2)
        (2 * Real.pi / ((8 * N : ℕ) : ℝ)) (by positivity)
      have hcomp : Filter.Tendsto (fun τ : ℍ ↦ τ.im) UpperHalfPlane.atImInfty Filter.atTop := by
        simpa [UpperHalfPlane.atImInfty] using Filter.tendsto_comap
      refine (hlimb.comp hcomp).congr fun τ ↦ ?_; simp only [Function.comp_apply]; ring_nf
    have hprod_big : (fun τ : ℍ ↦ φ (γ • τ)) =O[UpperHalfPlane.atImInfty]
        fun τ : ℍ ↦ Real.exp (-2 * Real.pi * τ.im / ((8 * N : ℕ) : ℝ)) *
          τ.im ^ ((k : ℝ) + 1 / 2) := by
      have hf_big : (fun τ : ℍ ↦ starRingEnd ℂ (fγ τ)) =O[UpperHalfPlane.atImInfty]
          fun _ ↦ (1 : ℝ) := by
        obtain ⟨C, M, hCM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (f.bounded_at_cusps γ)
        exact Asymptotics.IsBigO.of_bound C (Filter.eventually_iff_exists_mem.mpr
          ⟨{τ : ℍ | M ≤ τ.im}, (UpperHalfPlane.atImInfty_mem _).mpr ⟨M, fun _ h ↦ h⟩,
            fun τ hτ ↦ by simpa using hCM τ hτ⟩)
      have hpow_big :
          (fun τ : ℍ ↦ ((τ.im ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ)) =O[UpperHalfPlane.atImInfty]
            fun τ : ℍ ↦ τ.im ^ ((k : ℝ) + 1 / 2) :=
        Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ by
          rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)])
      refine ((hf_big.mul hg_exp).mul hpow_big).congr'
        (Eventually.of_forall fun τ ↦ (peterssonHalfIntegrand_smul_sl k f g γ τ).symm)
        (Eventually.of_forall fun τ ↦ by simp [mul_assoc])
    simpa [Real.rpow_zero] using (hprod_big.trans_tendsto htend).isBigO_one ℝ
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO hφ_cont le_rfl
    hφ_cusp (Γ := CongruenceSubgroup.Gamma0 (4 * N))
    (fun γ hγ τ ↦ peterssonHalfIntegrand_smul_gamma0 f g hγ τ)
  exact ⟨C, fun τ ↦ by simpa [Real.rpow_zero] using hC τ⟩

private lemma volume_gamma0FundamentalDomain_lt_top {N : ℕ} (hN : 1 ≤ N) :
    (MeasureTheory.volume : MeasureTheory.Measure ℍ) (gamma0FundamentalDomain N) < ⊤ := by
  have : NeZero (4 * N) := ⟨by omega⟩
  have hfi : Fintype (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 (4 * N)).withCenter) :=
    Subgroup.fintypeQuotientWithCenter
  rw [gamma0FundamentalDomain]
  refine lt_of_le_of_lt (MeasureTheory.measure_iUnion_le _) ?_
  rw [tsum_fintype, ENNReal.sum_lt_top]
  intro q _
  have hsmul : (MeasureTheory.volume : MeasureTheory.Measure ℍ)
      (((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) =
      (MeasureTheory.volume : MeasureTheory.Measure ℍ) (ModularGroup.fdo : Set ℍ) := by
    rw [show ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ) =
        (fun x : ℍ ↦ Matrix.SpecialLinearGroup.mapGL ℝ (q.out : SL(2, ℤ)) • x) ⁻¹'
          (ModularGroup.fdo : Set ℍ) from by ext x; rw [Set.mem_inv_smul_set_iff]; rfl]
    exact (MeasureTheory.measurePreserving_smul
      (Matrix.SpecialLinearGroup.mapGL ℝ (q.out : SL(2, ℤ)))
      (MeasureTheory.volume : MeasureTheory.Measure ℍ)).measure_preimage
      ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
  rw [hsmul]
  exact lt_of_le_of_lt (MeasureTheory.measure_mono ModularGroup.fdo_subset_fd)
    ModularGroup.volume_fd_lt_top

/-- When $1 \le N$, the weight-$(k + 1/2)$ Petersson integrand of
$f \in M_{k+1/2}(\Gamma_0(4N), \chi)$ against $g \in S_{k+1/2}(\Gamma_0(4N), \chi)$ is integrable
over any fundamental domain $D$ for $\Gamma_0(4N)$. -/
lemma integrableOn_peterssonHalfIntegrand_of_isFundamentalDomain {N k : ℕ} (hN : 1 ≤ N)
    {χ : DirichletCharacter ℂ (4 * N)} (f : HalfIntegralModularForm N k χ)
    (g : HalfIntegralCuspFormWithChar N k χ) {D : Set ℍ}
    (hD : MeasureTheory.IsFundamentalDomain
      ((CongruenceSubgroup.Gamma0 (4 * N)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      D MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (peterssonHalfIntegrand k f g) D MeasureTheory.volume := by
  have hint0 : MeasureTheory.IntegrableOn (peterssonHalfIntegrand k f g)
      (gamma0FundamentalDomain N) MeasureTheory.volume := by
    obtain ⟨C, hC⟩ := peterssonHalfIntegrand_bounded hN f g
    have hcont : Continuous (peterssonHalfIntegrand k f g) :=
      ((Complex.continuous_conj.comp f.holo.continuous).mul g.holo.continuous).mul
        (Complex.continuous_ofReal.comp
          (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ Or.inl τ.im_ne_zero))
    exact MeasureTheory.IntegrableOn.of_bound (volume_gamma0FundamentalDomain_lt_top hN)
      hcont.aestronglyMeasurable.restrict C (Eventually.of_forall hC)
  exact ((isFundamentalDomain_gamma0FundamentalDomain N).integrableOn_iff hD
    (fun h τ ↦ peterssonHalfIntegrand_psl_smul f g h τ)).mp hint0

/-- For $1 \le N$, the Petersson pairing of $f \in M_{k+1/2}(\Gamma_0(4N), \chi)$ and
$g \in S_{k+1/2}(\Gamma_0(4N), \chi)$ is independent of the choice of fundamental domain $D$ for
$\Gamma_0(4N)$ in $\mathrm{PSL}_2(\mathbb{Z})$. -/
lemma peterssonInnerHalf_eq_setIntegral_of_isFundamentalDomain {N k : ℕ}
    {χ : DirichletCharacter ℂ (4 * N)} (f : HalfIntegralModularForm N k χ)
    (g : HalfIntegralCuspFormWithChar N k χ) {D : Set ℍ}
    (hD : MeasureTheory.IsFundamentalDomain
      ((CongruenceSubgroup.Gamma0 (4 * N)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      D MeasureTheory.volume) :
    peterssonInnerHalf N k f g = ∫ τ in D, peterssonHalfIntegrand k f g τ := by
  rw [peterssonInnerHalf_eq_integral]
  exact (isFundamentalDomain_gamma0FundamentalDomain N).setIntegral_eq hD
    (fun h τ ↦ peterssonHalfIntegrand_psl_smul f g h τ)

/-- The **Eisenstein subspace** $\mathcal{E}_{k+1/2}(\Gamma_0(4N), \chi) \le
M_{k+1/2}(\Gamma_0(4N), \chi)$: the $\mathbb{C}$-submodule of modular forms orthogonal under the
weight-$(k + 1/2)$ Petersson pairing over fundamental domains of $\Gamma_0(4N)$ to every cusp form
in $S_{k+1/2}(\Gamma_0(4N), \chi)$. -/
@[expose] noncomputable def eisensteinSubspace (N k : ℕ) (χ : DirichletCharacter ℂ (4 * N)) :
    Submodule ℂ (HalfIntegralModularForm N k χ) where
  carrier := {f | ∀ (g : HalfIntegralCuspFormWithChar N k χ) (D : Set ℍ),
    MeasureTheory.IsFundamentalDomain
      ((CongruenceSubgroup.Gamma0 (4 * N)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      D MeasureTheory.volume →
    MeasureTheory.IntegrableOn (peterssonHalfIntegrand k f g) D MeasureTheory.volume ∧
      ∫ τ in D, peterssonHalfIntegrand k f g τ = 0}
  zero_mem' g D _ := by
    have h0 : peterssonHalfIntegrand k (⇑(0 : HalfIntegralModularForm N k χ)) g = 0 := by
      ext τ; simp [peterssonHalfIntegrand_def]
    rw [h0]; exact ⟨MeasureTheory.integrableOn_zero, by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ g D hD := by
    obtain ⟨hi₁, hz₁⟩ := hf₁ g D hD; obtain ⟨hi₂, hz₂⟩ := hf₂ g D hD
    have hadd : peterssonHalfIntegrand k (⇑(f₁ + f₂)) g =
        peterssonHalfIntegrand k f₁ g + peterssonHalfIntegrand k f₂ g := by
      ext τ; simp only [peterssonHalfIntegrand_def, HalfIntegralModularForm.add_apply,
        Pi.add_apply, map_add]; ring
    refine ⟨by rw [hadd]; exact hi₁.add hi₂, ?_⟩
    simp_rw [hadd, Pi.add_apply]; rw [MeasureTheory.integral_add hi₁ hi₂, hz₁, hz₂, add_zero]
  smul_mem' c {f} hf g D hD := by
    obtain ⟨hi, hz⟩ := hf g D hD
    have hsmul : peterssonHalfIntegrand k (⇑(c • f)) g =
        (starRingEnd ℂ c) • peterssonHalfIntegrand k f g := by
      ext τ; simp only [peterssonHalfIntegrand_def, HalfIntegralModularForm.smul_apply,
        Pi.smul_apply, smul_eq_mul, map_mul]; ring
    refine ⟨by rw [hsmul]; exact hi.smul _, ?_⟩
    simp_rw [hsmul, Pi.smul_apply]; rw [MeasureTheory.integral_smul, hz, smul_zero]

/-- For $1 \le N$, membership in `eisensteinSubspace N k χ` is equivalent to vanishing of
`peterssonInnerHalf N k f g` for all cusp forms $g \in S_{k+1/2}(\Gamma_0(4N), \chi)$. -/
theorem mem_eisensteinSubspace_iff {N k : ℕ} (hN : 1 ≤ N)
    {χ : DirichletCharacter ℂ (4 * N)} (f : HalfIntegralModularForm N k χ) :
    f ∈ eisensteinSubspace N k χ ↔
      ∀ g : HalfIntegralCuspFormWithChar N k χ, peterssonInnerHalf N k f g = 0 := by
  refine ⟨fun hf g ↦ ?_, fun hf g D hD ↦ ?_⟩
  · rw [peterssonInnerHalf_eq_integral]
    exact (hf g _ (isFundamentalDomain_gamma0FundamentalDomain N)).2
  · refine ⟨integrableOn_peterssonHalfIntegrand_of_isFundamentalDomain hN f g hD, ?_⟩
    rw [← peterssonInnerHalf_eq_setIntegral_of_isFundamentalDomain f g hD]; exact hf g

/-- For $1 \le N$, membership in `eisensteinSubspace N k χ` is equivalent to orthogonality against
every cusp form over every fundamental domain $D$ for $\Gamma_0(4N)$ in
$\mathrm{PSL}_2(\mathbb{Z})$. -/
theorem mem_eisensteinSubspace_iff_forall_isFundamentalDomain {N k : ℕ} (hN : 1 ≤ N)
    {χ : DirichletCharacter ℂ (4 * N)} (f : HalfIntegralModularForm N k χ) :
    f ∈ eisensteinSubspace N k χ ↔
      ∀ (g : HalfIntegralCuspFormWithChar N k χ) (D : Set ℍ),
        MeasureTheory.IsFundamentalDomain
          ((CongruenceSubgroup.Gamma0 (4 * N)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
          D MeasureTheory.volume →
        ∫ τ in D, peterssonHalfIntegrand k f g τ = 0 := by
  rw [mem_eisensteinSubspace_iff hN]
  refine ⟨fun h g D hD ↦ ?_, fun h g ↦ ?_⟩
  · rw [← peterssonInnerHalf_eq_setIntegral_of_isFundamentalDomain f g hD]; exact h g
  · rw [peterssonInnerHalf_eq_integral]; exact h g _ (isFundamentalDomain_gamma0FundamentalDomain N)

/-! ### 3. Ternary genus-averaged theta series -/

/-- For a positive definite integral lattice $M$ and rational $r$, the set
$\{v \in M \mid M.\mathrm{norm}\, v = r\}$ is finite. -/
lemma finite_vectors_norm_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {M : TauCeti.IntegralLattice V} (hM : M.IsPosDef) (r : ℚ) :
    Finite {v : M // M.norm v = r} := by
  have hfin := (hM.finite_vectorsOfNorm r).to_subtype
  exact @Finite.of_equiv _ _ hfin
    ⟨fun v ↦ ⟨v.1, TauCeti.IntegralLattice.mem_vectorsOfNorm.mp v.2⟩,
      fun v ↦ ⟨v.1, TauCeti.IntegralLattice.mem_vectorsOfNorm.mpr v.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- The genus-averaged theta series of a ternary integral lattice $L \subset \mathbb{Q}^3$
evaluated at $z \in \mathbb{H}$:
$$\Theta_{\mathrm{gen}(L)}(z) = \sum_{n=0}^{\infty} \left( \sum_{[M] \in \mathrm{gen}(L)}
\frac{\#\{v \in M : \mathrm{norm}(v) = 2n\}}{|\mathrm{O}(M)|} \right) e^{2\pi i n z}.$$ -/
@[expose]
noncomputable def ternaryGenusThetaFun (L : TauCeti.IntegralLattice (Fin 3 → ℚ)) (z : ℍ) : ℂ :=
  ∑' n : ℕ, (∑ᶠ c ∈ L.genusClasses,
    ((Nat.card {v : c.out // c.out.norm v = (2 * n : ℚ)} : ℂ) /
      (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))) *
    Complex.exp (2 * Real.pi * Complex.I * n * z)

/-- Definitional equation for `ternaryGenusThetaFun`. -/
lemma ternaryGenusThetaFun_def (L : TauCeti.IntegralLattice (Fin 3 → ℚ)) (z : ℍ) :
    ternaryGenusThetaFun L z = ∑' n : ℕ, (∑ᶠ c ∈ L.genusClasses,
      ((Nat.card {v : c.out // c.out.norm v = (2 * n : ℚ)} : ℂ) /
        (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * n * z) := rfl

/-- The number of vectors of norm $2n$ in $M$ equals `M.representationNumber (2 * n)`. -/
lemma natCard_norm_eq_representationNumber {V : Type*} [AddCommGroup V] [Module ℚ V]
    (M : TauCeti.IntegralLattice V) (n : ℕ) :
    Nat.card {v : M // M.norm v = (2 * n : ℚ)} = M.representationNumber (2 * n : ℚ) := by
  rw [TauCeti.IntegralLattice.representationNumber_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    ⟨fun v ↦ ⟨v.1, TauCeti.IntegralLattice.mem_vectorsOfNorm.mpr v.2⟩,
      fun v ↦ ⟨v.1, TauCeti.IntegralLattice.mem_vectorsOfNorm.mp v.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma exists_poly_bound_natCard_vectors_norm {V : Type*} [AddCommGroup V] [Module ℚ V]
    {M : TauCeti.IntegralLattice V} (hM : M.IsPosDef) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ n : ℕ,
      (Nat.card {v : M // M.norm v = (2 * n : ℚ)} : ℝ) ≤ A * ((n : ℝ) + 1) ^ d := by
  let b := Module.Free.chooseBasis ℤ M
  let ι := Module.Free.ChooseBasisIndex ℤ M
  let q : QuadraticForm ℤ M := M.integralNorm
  let B : LinearMap.BilinForm ℤ M := q.polarBilin
  have hpos_int : q.PosDef := hM.posDef_integralNorm
  have hBself (x : M) : B x x = 2 * q x := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul]; ring
  have hBnonneg (x : M) : 0 ≤ B x x := by
    rw [hBself]; exact mul_nonneg (by norm_num) (hpos_int.nonneg x)
  have hsymm : LinearMap.IsSymm B :=
    LinearMap.BilinForm.isSymm_iff.mp <| LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_comm]
  let T : M →ₗ[ℤ] (ι → ℤ) := LinearMap.pi fun i ↦ B.flip (b i)
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx ↦ hpos_int.anisotropic x ?_
    have hzero : B x = 0 := b.ext fun i ↦ by
      simpa [T, LinearMap.pi_apply, LinearMap.BilinForm.flip_apply] using congrFun hx i
    have hxx : B x x = 0 := by rw [hzero, LinearMap.zero_apply]
    rw [hBself] at hxx; omega
  let R : ι → ℕ := fun i ↦ (4 * (1 + 2 * q (b i))).toNat
  have hR_val (i : ι) : (R i : ℤ) = 4 * (1 + 2 * q (b i)) :=
    Int.toNat_of_nonneg (by have := hpos_int.nonneg (b i); positivity)
  refine ⟨(∏ i : ι, (2 * R i + 1 : ℕ) : ℝ), Fintype.card ι, by positivity, fun n ↦ ?_⟩
  let box : ι → Finset ℤ := fun i ↦ Finset.Icc (-((R i : ℤ) * (n + 1))) ((R i : ℤ) * (n + 1))
  have hmem (v : {v : M // M.norm v = (2 * n : ℚ)}) (i : ι) : T v.1 i ∈ box i := by
    have hvq : q v.1 = 2 * (n : ℤ) := by
      exact_mod_cast (by rw [M.integralNorm_cast v.1, v.2]; push_cast; rfl :
        (q v.1 : ℚ) = (2 * (n : ℤ) : ℚ))
    have hcs : (T v.1 i) ^ 2 ≤ B v.1 v.1 * B (b i) (b i) := by
      simpa [T, LinearMap.pi_apply, LinearMap.BilinForm.flip_apply] using
        B.apply_sq_le_of_symm hBnonneg hsymm v.1 (b i)
    have hsq_le : (T v.1 i) ^ 2 ≤ ((R i : ℤ) * ((n : ℤ) + 1)) ^ 2 := by
      have hqbi : 0 ≤ q (b i) := hpos_int.nonneg (b i)
      have h1 : B v.1 v.1 * B (b i) (b i) = 4 * (n : ℤ) * (2 * q (b i)) := by
        rw [hBself, hBself, hvq]; ring
      rw [hR_val]
      exact hcs.trans (h1 ▸ by nlinarith [Int.natCast_nonneg n])
    simpa [box, Finset.mem_Icc] using abs_le_of_sq_le_sq' hsq_le (by positivity)
  let φ : {v : M // M.norm v = (2 * n : ℚ)} → ∀ i : ι, {k : ℤ // k ∈ box i} :=
    fun v i ↦ ⟨T v.1 i, hmem v i⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    Subtype.ext (hTinj (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
  have hcard : Nat.card {v : M // M.norm v = (2 * n : ℚ)} ≤ ∏ i : ι, (2 * R i * (n + 1) + 1) := by
    calc Nat.card {v : M // M.norm v = (2 * n : ℚ)}
        ≤ Nat.card (∀ i : ι, {k : ℤ // k ∈ box i}) := Nat.card_le_card_of_injective φ hφ_inj
      _ = ∏ i : ι, (box i).card := by
          simp_rw [Nat.card_pi, Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = ∏ i : ι, (2 * R i * (n + 1) + 1) := Finset.prod_congr rfl fun i _ ↦ by
          rw [Int.card_Icc, show (R i : ℤ) * ((n : ℤ) + 1) + 1 - -((R i : ℤ) * ((n : ℤ) + 1)) =
            ((2 * R i * (n + 1) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hnat_le : ∏ i : ι, (2 * R i * (n + 1) + 1) ≤
      (∏ i : ι, (2 * R i + 1)) * (n + 1) ^ Fintype.card ι :=
    (Finset.prod_le_prod (g := fun i ↦ (2 * R i + 1) * (n + 1)) fun i _ ↦ by nlinarith).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ])
  exact_mod_cast hcard.trans hnat_le

private lemma exists_poly_bound_genusCoeff {L : TauCeti.IntegralLattice (Fin 3 → ℚ)}
    (hL : L.IsPosDef) :
    ∃ (A : ℝ) (D : ℕ), 0 ≤ A ∧ ∀ n : ℕ,
      ‖∑ᶠ c ∈ L.genusClasses,
        ((Nat.card {v : c.out // c.out.norm v = (2 * n : ℚ)} : ℂ) /
          (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))‖ ≤
        A * ((n : ℝ) + 1) ^ D := by
  classical
  let S : Finset (TauCeti.IntegralLattice.IsometryQuotient (Fin 3 → ℚ)) :=
    hL.finite_genusClasses.toFinset
  have hpos_out : ∀ c ∈ S, c.out.IsPosDef := fun c hc ↦
    (TauCeti.IntegralLattice.mem_genusClasses_iff.mp
      (hL.finite_genusClasses.mem_toFinset.mp hc)).isPosDef_iff.mp hL
  choose A_fun D_fun hA_nonneg hbound using fun (c : S) ↦
    exists_poly_bound_natCard_vectors_norm (hpos_out c.1 c.2)
  let D : ℕ := Finset.univ.sup fun c : S ↦ D_fun c
  let A : ℝ := ∑ c : S, A_fun c
  refine ⟨A, D, Finset.sum_nonneg fun c _ ↦ hA_nonneg c, fun n ↦ ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hL.finite_genusClasses, ← Finset.sum_coe_sort S _]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c : S, ‖(Nat.card {v : c.1.out // c.1.out.norm v = (2 * n : ℚ)} : ℂ) /
          (Nat.card (TauCeti.IntegralLattice.Isometry c.1.out c.1.out) : ℂ)‖
      ≤ ∑ c : S, (Nat.card {v : c.1.out // c.1.out.norm v = (2 * n : ℚ)} : ℝ) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
        rcases Nat.eq_zero_or_pos (Nat.card (TauCeti.IntegralLattice.Isometry c.1.out c.1.out))
          with h0 | hm
        · simp [h0]
        · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hm)
    _ ≤ ∑ c : S, A_fun c * ((n : ℝ) + 1) ^ D := Finset.sum_le_sum fun c _ ↦
        (hbound c n).trans (mul_le_mul_of_nonneg_left (pow_right_mono₀
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Finset.le_sup (Finset.mem_univ c)))
          (hA_nonneg c))
    _ = A * ((n : ℝ) + 1) ^ D := by rw [← Finset.sum_mul]

private lemma norm_cexp_two_pi_I_nat_mul (z : ℍ) (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * z)‖ = (Real.exp (-2 * Real.pi * z.im)) ^ n := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    Complex.natCast_re, Complex.natCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring

private lemma summable_poly_mul_exp (D : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * r ^ n) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ D * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one D (by simpa [Real.norm_of_nonneg hr0.le] using hr1)
  have hs_shift : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * r ^ (n + 1)) :=
    (hs.comp_injective Nat.succ_injective).congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
  refine (hs_shift.mul_left r⁻¹).congr fun n ↦ ?_; rw [pow_succ]; field_simp [hr0.ne']

/-- When $L \subset \mathbb{Q}^3$ is positive definite, the series defining
`ternaryGenusThetaFun L z` is absolutely convergent for every $z \in \mathbb{H}$. -/
theorem summable_ternaryGenusThetaFun {L : TauCeti.IntegralLattice (Fin 3 → ℚ)}
    (hL : L.IsPosDef) (z : ℍ) :
    Summable (fun n : ℕ ↦ (∑ᶠ c ∈ L.genusClasses,
      ((Nat.card {v : c.out // c.out.norm v = (2 * n : ℚ)} : ℂ) /
        (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * n * z)) := by
  obtain ⟨A, D, _, hA⟩ := exists_poly_bound_genusCoeff hL
  let r : ℝ := Real.exp (-2 * Real.pi * z.im)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])
  refine Summable.of_norm_bounded ((summable_poly_mul_exp D hr0 hr1).mul_left A) fun n ↦ ?_
  rw [norm_mul, norm_cexp_two_pi_I_nat_mul z n]
  exact (mul_le_mul_of_nonneg_right (hA n) (pow_nonneg hr0.le _)).trans_eq (mul_assoc _ _ _)

/-- The $q^0$-coefficient of the genus theta series `ternaryGenusThetaFun L` equals the genus
mass `L.mass`. -/
theorem ternaryGenusThetaFun_coeff_zero_eq_mass {L : TauCeti.IntegralLattice (Fin 3 → ℚ)}
    (hL : L.IsPosDef) :
    (∑ᶠ c ∈ L.genusClasses, ((Nat.card {v : c.out // c.out.norm v = (0 : ℚ)} : ℂ) /
      (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))) = (L.mass : ℂ) := by
  rw [TauCeti.IntegralLattice.mass_def]
  have hcast : ((∑ᶠ c ∈ L.genusClasses,
      ((Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℚ))⁻¹ : ℚ) : ℂ) =
      ∑ᶠ c ∈ L.genusClasses,
        ((Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))⁻¹ := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hL.finite_genusClasses,
      finsum_mem_eq_finite_toFinset_sum _ hL.finite_genusClasses, Rat.cast_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by simp
  rw [hcast]
  refine finsum_mem_congr rfl fun c hc ↦ ?_
  have hc_pos : c.out.IsPosDef :=
    (TauCeti.IntegralLattice.mem_genusClasses_iff.mp hc).isPosDef_iff.mp hL
  have hcard : Nat.card {v : c.out // c.out.norm v = (0 : ℚ)} = 1 := by
    have heq : {v : c.out // c.out.norm v = (0 : ℚ)} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨0, by simp⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (Submodule.coe_eq_zero.mp
        (hc_pos.anisotropic (v : Fin 3 → ℚ)
          (by simpa [TauCeti.IntegralLattice.norm_apply] using hv))).symm,
        fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_unique]
  rw [hcard, Nat.cast_one, one_div]

/-- As $\mathrm{im}\, z \to \infty$, `ternaryGenusThetaFun L z` converges to the genus mass
`L.mass`. -/
theorem tendsto_ternaryGenusThetaFun_atImInfty {L : TauCeti.IntegralLattice (Fin 3 → ℚ)}
    (hL : L.IsPosDef) :
    Filter.Tendsto (ternaryGenusThetaFun L) UpperHalfPlane.atImInfty (𝓝 (L.mass : ℂ)) := by
  obtain ⟨A, D, _, hA⟩ := exists_poly_bound_genusCoeff hL
  let r₀ : ℝ := Real.exp (-2 * Real.pi)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  let S₀ : ℝ := ∑' n : ℕ, A * ((n + 1 : ℕ) + 1 : ℝ) ^ D * r₀ ^ n
  have hS₀_sum : Summable (fun n : ℕ ↦ A * ((n + 1 : ℕ) + 1 : ℝ) ^ D * r₀ ^ n) := by
    have hs :=
      ((summable_poly_mul_exp D hr₀_pos hr₀_lt).comp_injective Nat.succ_injective).mul_left
        (A * r₀⁻¹)
    refine hs.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ, pow_succ]; field_simp [hr₀_pos.ne']
  have htend_exp : Filter.Tendsto (fun z : ℍ ↦ S₀ * Real.exp (-2 * Real.pi * z.im))
      UpperHalfPlane.atImInfty (𝓝 0) := by
    have hcomp : Filter.Tendsto (fun z : ℍ ↦ z.im) UpperHalfPlane.atImInfty Filter.atTop := by
      simpa [UpperHalfPlane.atImInfty] using Filter.tendsto_comap
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (hcomp.const_mul_atTop_of_neg (r := -2 * Real.pi) (by linarith [Real.pi_pos])))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_exp
  filter_upwards [(UpperHalfPlane.atImInfty_mem {z : ℍ | 1 ≤ z.im}).mpr ⟨1, fun _ h ↦ h⟩]
    with z hz
  change 1 ≤ z.im at hz
  have hsplit : ternaryGenusThetaFun L z - (L.mass : ℂ) =
      ∑' n : ℕ, (∑ᶠ c ∈ L.genusClasses,
        ((Nat.card {v : c.out // c.out.norm v = (2 * ((n + 1 : ℕ) : ℚ))} : ℂ) /
          (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) := by
    rw [ternaryGenusThetaFun_def, (summable_ternaryGenusThetaFun hL z).tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      ternaryGenusThetaFun_coeff_zero_eq_mass hL, add_sub_cancel_left]
  rw [hsplit]
  have hs_shift : Summable (fun n : ℕ ↦ ‖(∑ᶠ c ∈ L.genusClasses,
      ((Nat.card {v : c.out // c.out.norm v = (2 * ((n + 1 : ℕ) : ℚ))} : ℂ) /
        (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖) :=
    ((summable_ternaryGenusThetaFun hL z).norm.comp_injective Nat.succ_injective).congr
      fun _ ↦ rfl
  refine (norm_tsum_le_tsum_norm hs_shift).trans ?_
  have hle_term (n : ℕ) : ‖(∑ᶠ c ∈ L.genusClasses,
      ((Nat.card {v : c.out // c.out.norm v = (2 * ((n + 1 : ℕ) : ℚ))} : ℂ) /
        (Nat.card (TauCeti.IntegralLattice.Isometry c.out c.out) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖ ≤
      Real.exp (-2 * Real.pi * z.im) * (A * ((n + 1 : ℕ) + 1 : ℝ) ^ D * r₀ ^ n) := by
    rw [norm_mul, norm_cexp_two_pi_I_nat_mul z (n + 1), pow_succ']
    have hpow_le : (Real.exp (-2 * Real.pi * z.im)) ^ n ≤ r₀ ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) n
    calc ‖∑ᶠ c ∈ L.genusClasses, _‖ *
            (Real.exp (-2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) ^ n)
        ≤ (A * ((n + 1 : ℕ) + 1 : ℝ) ^ D) * (Real.exp (-2 * Real.pi * z.im) * r₀ ^ n) :=
          mul_le_mul (by simpa using hA (n + 1))
            (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = Real.exp (-2 * Real.pi * z.im) * (A * ((n + 1 : ℕ) + 1 : ℝ) ^ D * r₀ ^ n) := by ring
  refine (hs_shift.tsum_mono (hS₀_sum.mul_left (Real.exp (-2 * Real.pi * z.im)))
    hle_term).trans_eq ?_
  rw [tsum_mul_left, mul_comm]

/-! ### 4. Base-case (under standard Lean axioms) witness $\theta(2z)^3 \in M_{3/2}(\Gamma_0(4), 1)
\setminus \{0\}$ -/

private lemma mdiff_jacobiTheta_two_mul : MDiff (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ))) := by
  intro z; rw [UpperHalfPlane.mdifferentiableAt_iff]
  refine ((differentiableAt_jacobiTheta (by simpa using mul_pos two_pos z.im_pos)).comp (z : ℂ)
    (differentiableAt_id.const_mul 2)).congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma isBoundedAtImInfty_jacobiTheta_two_mul_slash (γ : SL(2, ℤ)) :
    UpperHalfPlane.IsBoundedAtImInfty (fun z : ℍ ↦ jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) *
      ((UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have := b.toBasis.finiteDimensional_of_finite
  borelize (EuclideanSpace ℝ (Fin 2))
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Real.sqrt 2 • Submodule.span ℤ (Set.range b)
  have hL : ZLattice.IsEven L := ZLattice.isEven_sqrt_two_smul_span_orthonormalBasis b
  have : NeZero (Real.sqrt 2) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩
  let hθ : ℍ → ℂ := fun z ↦
    jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) * ((UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ)
  have hhθ_sq (z : ℍ) : hθ z ^ 2 = (ZLattice.thetaSeries L ∣[(1 : ℤ)] γ) z := by
    rw [ModularForm.SL_slash_apply]
    have hts := ZLattice.thetaSeries_smul_span_orthonormalBasis b
      (Real.sqrt_ne_zero'.mpr two_pos) (γ • z)
    simp only [Fintype.card_fin, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat] at hts
    change hθ z ^ 2 = ZLattice.thetaSeries L (γ • z) * UpperHalfPlane.denom γ z ^ (-1 : ℤ)
    rw [hts]; simp only [hθ, mul_pow, _root_.zpow_neg_one, inv_pow]
    rw [show ((UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) ^ 2 = UpperHalfPlane.denom γ z by
      rw [sq, ← Complex.cpow_add _ _ (UpperHalfPlane.denom_ne_zero γ z)]; norm_num]
  obtain ⟨C, M, hCM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
    (hL.isBoundedAtImInfty_thetaSeries_slash (k := 1) (by simp) γ)
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨Real.sqrt (max C 0), M, fun z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [← norm_pow, hhθ_sq z]; exact (hCM z hz).trans (le_max_left _ _)

/-- Explicit nonzero half-integral weight modular form
$\theta(2z)^3 \in M_{3/2}(\Gamma_0(4), 1)$. -/
@[expose] noncomputable def jacobiThetaTwoMulCubed : HalfIntegralModularForm 1 1 1 where
  toFun z := jacobiTheta (2 * (z : ℂ)) ^ 3
  holo' := by
    have hpow : (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ 3) =
        (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ))) * (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ))) *
          (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ))) := by ext z; simp [pow_three, mul_assoc]
    rw [hpow]
    exact (mdiff_jacobiTheta_two_mul.mul mdiff_jacobiTheta_two_mul).mul mdiff_jacobiTheta_two_mul
  slash_eq' γ hγ z := by
    have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by simpa using hγ
    rw [MulChar.one_apply (isUnit_gamma0_one_one hγ), one_mul, show 2 * 1 + 1 = 3 by norm_num,
      jacobiTheta_two_mul_slash hγ4 z, mul_pow]
  bounded_at_cusps' γ := by
    obtain ⟨C, M, hCM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (isBoundedAtImInfty_jacobiTheta_two_mul_slash γ)
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨C ^ 3, M, fun z hz ↦ ?_⟩
    have hfac : halfSlash 1 (fun w : ℍ ↦ jacobiTheta (2 * (w : ℂ)) ^ 3) (metaplecticOfSL γ) z =
        (jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) *
          ((UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ)) ^ 3 := by
      simp only [halfSlash_def, metaplecticOfSL_mat, metaplecticOfSL_factor,
        show (-(2 * (1 : ℕ) + 1 : ℤ)) = (-1 : ℤ) * (3 : ℕ) by norm_num, _root_.zpow_mul,
        zpow_natCast]
      change jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) ^ 3 * _ = _; rw [mul_pow]
    rw [hfac, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hCM z hz) 3

/-- Definitional equation for `jacobiThetaTwoMulCubed` evaluated at `z : ℍ`. -/
lemma jacobiThetaTwoMulCubed_def (z : ℍ) :
    jacobiThetaTwoMulCubed z = jacobiTheta (2 * (z : ℂ)) ^ 3 := rfl

/-- Evaluation of `jacobiThetaTwoMulCubed` at `z : ℍ`. -/
@[simp, grind =] lemma jacobiThetaTwoMulCubed_apply (z : ℍ) :
    jacobiThetaTwoMulCubed z = jacobiTheta (2 * (z : ℂ)) ^ 3 := rfl

private lemma jacobiTheta_I_mul_re_ge_one {y : ℝ} (hy : 0 < y) :
    1 ≤ (jacobiTheta (Complex.I * y)).re := by
  rw [jacobiTheta_eq_tsum_nat (by simpa using hy)]
  have hterm (n : ℕ) : Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * y)) =
      ((Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    rw [show (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (y : ℂ)) =
        (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (y : ℂ) * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]; ring
  simp_rw [hterm, ← Complex.ofReal_tsum]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
    Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, zero_mul, sub_zero]
  have hnn : (0 : ℝ) ≤ ∑' n : ℕ, Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * y)) :=
    tsum_nonneg fun n ↦ (Real.exp_pos _).le
  linarith

private lemma jacobiTheta_I_ne_zero : jacobiTheta Complex.I ≠ 0 := by
  have hge := jacobiTheta_I_mul_re_ge_one one_pos; rw [Complex.ofReal_one, mul_one] at hge
  intro h0; rw [h0, Complex.zero_re] at hge; linarith

/-- Base case (under standard Lean axioms): $\theta(2z)^3$ is a nonzero element of
$M_{3/2}(\Gamma_0(4), 1)$,
so $\dim M_{3/2}(\Gamma_0(4), 1) \ge 1$. -/
theorem jacobiThetaTwoMulCubed_ne_zero : jacobiThetaTwoMulCubed ≠ 0 := fun h0 ↦ by
  have hz := congrArg (fun f : HalfIntegralModularForm 1 1 1 ↦ f ⟨Complex.I / 2, by norm_num⟩) h0
  simp only [jacobiThetaTwoMulCubed_apply, HalfIntegralModularForm.zero_apply] at hz
  rw [show (2 : ℂ) * (Complex.I / 2) = Complex.I by ring] at hz
  exact jacobiTheta_I_ne_zero (eq_zero_of_pow_eq_zero hz)

/-- Under standard Lean axioms, witness that `jacobiThetaTwoMulCubed` is not a cusp form. -/
theorem jacobiThetaTwoMulCubed_not_cuspForm :
    ¬ ∃ g : HalfIntegralCuspFormWithChar 1 1 1, (g : ℍ → ℂ) = jacobiThetaTwoMulCubed := by
  rintro ⟨g, hg⟩
  have htend_theta : Filter.Tendsto (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ 3)
      UpperHalfPlane.atImInfty (𝓝 1) := by
    simpa using (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp <| Filter.tendsto_comap_iff.mpr <|
      by simpa [UpperHalfPlane.atImInfty, Function.comp_def] using
        Filter.tendsto_comap.const_mul_atTop zero_lt_two).pow 3
  have htend_zero : Filter.Tendsto (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ 3)
      UpperHalfPlane.atImInfty (𝓝 0) := by
    have h1 := g.zero_at_cusps 1
    rw [(MetaplecticElem.ext_of_mat_factor (by simp) (by ext w; simp) : metaplecticOfSL 1 = 1),
      halfSlash_one] at h1
    exact h1.congr fun z ↦ congrFun hg z
  exact one_ne_zero (tendsto_nhds_unique htend_theta htend_zero)

/-! ### 5. Sharpness counterexamples (under standard Lean axioms) for $\theta(6z)^3$ ($N = 3, l =
  3$)
-/

private lemma jacobiTheta_six_mul_cubed_slash {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 12) (z : ℍ) :
    jacobiTheta (2 * (3 * ((γ • z : ℍ) : ℂ))) ^ 3 =
      (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) * shimuraJ γ z ^ 3 *
        jacobiTheta (2 * (3 * (z : ℂ))) ^ 3 := by
  obtain ⟨k₁₂, hk₁₂⟩ := (mem_gamma0_iff 12 γ).mp hγ
  let c₀ : ℤ := 4 * k₁₂
  have hc₀_eq : 3 * c₀ = γ 1 0 := by simp [c₀, hk₁₂]; ring
  let γ' : SL(2, ℤ) :=
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => γ 0 0 | 0, 1 => 3 * γ 0 1 | 1, 0 => c₀ | 1, 1 => γ 1 1, by
      simp only [Matrix.det_fin_two, Matrix.of_apply]
      linear_combination sl_det_eq_one γ + γ 0 1 * hc₀_eq.symm⟩
  have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 4 := (mem_gamma0_iff 4 γ').mpr ⟨k₁₂, rfl⟩
  let z₃ : ℍ := ⟨3 * (z : ℂ), by simpa using mul_pos three_pos z.im_pos⟩
  have hden'_eq : UpperHalfPlane.denom γ' z₃ = UpperHalfPlane.denom γ z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
    change (c₀ : ℂ) * (3 * (z : ℂ)) + γ 1 1 = (γ 1 0 : ℂ) * z + γ 1 1
    rw [show (γ 1 0 : ℂ) = 3 * (c₀ : ℂ) by exact_mod_cast hc₀_eq.symm]; ring
  have hsmul_eq : 3 * ((γ • z : ℍ) : ℂ) = ((γ' • z₃ : ℍ) : ℂ) := by
    simp only [UpperHalfPlane.coe_specialLinearGroup_apply, eq_intCast, Complex.ofReal_intCast]
    have hden_ne : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := by
      simpa [ModularGroup.denom_apply] using UpperHalfPlane.denom_ne_zero γ z
    rw [show (γ' 1 0 : ℂ) * (z₃ : ℂ) + γ' 1 1 = (γ 1 0 : ℂ) * z + γ 1 1 by
      simpa [ModularGroup.denom_apply] using hden'_eq]
    change 3 * (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / _) =
      ((γ 0 0 : ℂ) * (3 * (z : ℂ)) + ((3 * γ 0 1 : ℤ) : ℂ)) / _
    push_cast; field_simp [hden_ne]
  have hk3_sq : (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) ^ 2 = 1 := by
    have hcop3 : (3 : ℤ).gcd (γ 1 1) = 1 := Int.isCoprime_iff_gcd_eq_one.mp
      ⟨-(γ 0 1 * c₀), γ 0 0, by linear_combination sl_det_eq_one γ + γ 0 1 * hc₀_eq.symm⟩
    rcases TauCeti.kroneckerSym_trichotomy 3 (γ 1 1) with h | h | h
    · exact absurd (TauCeti.kroneckerSym_eq_zero_iff.mp h) (not_not.mpr hcop3)
    all_goals simp [h]
  have hkron_eq : (TauCeti.kroneckerSym (γ' 1 0) (γ' 1 1) : ℂ) =
      (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) * (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) := by
    change (TauCeti.kroneckerSym c₀ (γ 1 1) : ℂ) = _
    by_cases hc0 : c₀ = 0
    · have h10 : γ 1 0 = 0 := by rw [← hc₀_eq, hc0, mul_zero]
      have hdet := sl_det_eq_one γ; rw [h10, mul_zero, sub_zero] at hdet
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
        simp [hc0, h10, hd]
    · have hmul : (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) =
          (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) * (TauCeti.kroneckerSym c₀ (γ 1 1) : ℂ) := by
        exact_mod_cast (hc₀_eq ▸ TauCeti.kroneckerSym_mul_left (by norm_num) hc0 (γ 1 1))
      rw [hmul, ← mul_assoc, ← sq, hk3_sq, one_mul]
  have hJ3 : shimuraJ γ' z₃ ^ 3 = (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) * shimuraJ γ z ^ 3 := by
    rw [show shimuraJ γ' z₃ = (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) * shimuraJ γ z by
        rw [shimuraJ_def, shimuraJ_def, hkron_eq, show γ' 1 1 = γ 1 1 from rfl, hden'_eq]; ring,
      mul_pow, show (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) ^ 3 =
        (TauCeti.kroneckerSym 3 (γ 1 1) : ℂ) by rw [pow_succ, hk3_sq, one_mul]]
  have hslash := jacobiTheta_two_mul_slash hγ' z₃
  rw [← hsmul_eq] at hslash
  change jacobiTheta (2 * (3 * ((γ • z : ℍ) : ℂ))) =
    shimuraJ γ' z₃ * jacobiTheta (2 * (3 * (z : ℂ))) at hslash
  rw [hslash, mul_pow, hJ3]

/-- Sharpness (under standard Lean axioms) counterexample (trivial character fails for $l = 3$):
$\theta(6z)^3$ is not invariant under $\Gamma_0(12)$ with trivial character `1`, witnessed by
$\gamma = \begin{pmatrix} 5 & 2 \\ 12 & 5 \end{pmatrix} \in \Gamma_0(12)$ where
$(3/5) = -1 \neq 1$. -/
theorem jacobiTheta_six_mul_cubed_not_mem_one :
    ¬ ∃ f : HalfIntegralModularForm 3 1 1, ∀ z : ℍ, f z = jacobiTheta (2 * (3 * (z : ℂ))) ^ 3 := by
  rintro ⟨f, hf⟩
  let γ₀ : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 5 | 0, 1 => 2 | 1, 0 => 12 | 1, 1 => 5, by simp [Matrix.det_fin_two]⟩
  have hγ₀ : γ₀ ∈ CongruenceSubgroup.Gamma0 12 := (mem_gamma0_iff 12 γ₀).mpr ⟨1, rfl⟩
  let z₀ : ℍ := ⟨Complex.I / 6, by norm_num⟩
  have hslash := f.slash_eq hγ₀ z₀
  rw [hf (γ₀ • z₀), hf z₀, jacobiTheta_six_mul_cubed_slash hγ₀ z₀] at hslash
  have hk35 : TauCeti.kroneckerSym 3 5 = -1 := by
    change TauCeti.kroneckerSym 3 ((5 : ℕ) : ℤ) = -1
    rw [TauCeti.kroneckerSym_eq_jacobiSym 3 (by decide : Odd 5)]
    change jacobiSym ((3 : ℕ) : ℤ) 5 = -1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) (by decide), jacobiSym.mod_left,
      show ((5 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 2 by decide, jacobiSym.at_two (by decide : Odd 3)]
    norm_num
  have hθ_ne : jacobiTheta (2 * (3 * (z₀ : ℂ))) ^ 3 ≠ 0 := by
    rw [show (2 : ℂ) * (3 * (z₀ : ℂ)) = Complex.I by simp [z₀]; ring]
    exact pow_ne_zero 3 jacobiTheta_I_ne_zero
  have hJ_ne : shimuraJ γ₀ z₀ ^ 3 ≠ 0 := pow_ne_zero 3 (shimuraJ_ne_zero_of_mem_gamma0
    (mem_gamma0_four_of_dvd (by simpa using hγ₀ : γ₀ ∈ CongruenceSubgroup.Gamma0 (4 * 3))) z₀)
  have hneq : (TauCeti.kroneckerSym 3 (γ₀ 1 1) : ℂ) = (1 : DirichletCharacter ℂ (4 * 3)) (γ₀ 1 1) :=
    mul_right_cancel₀ (mul_ne_zero hJ_ne hθ_ne) (by linear_combination hslash)
  rw [MulChar.one_apply (isUnit_gamma0_one_one hγ₀), show γ₀ 1 1 = 5 from rfl, hk35] at hneq
  norm_num at hneq

/-- Sharpness (under standard Lean axioms) counterexample (character convention $(\cdot / l)$ vs
$(l / \cdot)$): $\theta(6z)^3$ is not invariant under $\Gamma_0(12)$ with the Legendre character
$k \mapsto (k / 3)$ (as erroneously written in Theorem 7.2 for $l = 3 \equiv 3 \pmod 4$),
witnessed by $\gamma = \begin{pmatrix} 7 & 4 \\ 12 & 7 \end{pmatrix} \in \Gamma_0(12)$ where
$(7/3) = 1 \neq -1 = (3/7)$. -/
theorem jacobiTheta_six_mul_cubed_not_slash_legendreThree
    (χ : DirichletCharacter ℂ (4 * 3))
    (hχ : ∀ k : ℤ, IsCoprime k (4 * 3) → χ k = (TauCeti.kroneckerSym k 3 : ℂ)) :
    ¬ ∃ f : HalfIntegralModularForm 3 1 χ, ∀ z : ℍ, f z = jacobiTheta (2 * (3 * (z : ℂ))) ^ 3 := by
  rintro ⟨f, hf⟩
  let γ₁ : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 7 | 0, 1 => 4 | 1, 0 => 12 | 1, 1 => 7, by simp [Matrix.det_fin_two]⟩
  have hγ₁ : γ₁ ∈ CongruenceSubgroup.Gamma0 12 := (mem_gamma0_iff 12 γ₁).mpr ⟨1, rfl⟩
  let z₀ : ℍ := ⟨Complex.I / 6, by norm_num⟩
  have hslash := f.slash_eq hγ₁ z₀
  rw [hf (γ₁ • z₀), hf z₀, jacobiTheta_six_mul_cubed_slash hγ₁ z₀] at hslash
  have hk37 : TauCeti.kroneckerSym 3 7 = -1 := by
    change TauCeti.kroneckerSym 3 ((7 : ℕ) : ℤ) = -1
    rw [TauCeti.kroneckerSym_eq_jacobiSym 3 (by decide : Odd 7)]
    change jacobiSym ((3 : ℕ) : ℤ) 7 = -1
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide) (by decide), jacobiSym.mod_left]
    simp [show (7 : ℤ) % 3 = 1 by decide]
  have hk73 : TauCeti.kroneckerSym 7 3 = 1 := by
    change TauCeti.kroneckerSym 7 ((3 : ℕ) : ℤ) = 1
    rw [TauCeti.kroneckerSym_eq_jacobiSym 7 (by decide : Odd 3), jacobiSym.mod_left]
    simp [show (7 : ℤ) % 3 = 1 by decide]
  have hθ_ne : jacobiTheta (2 * (3 * (z₀ : ℂ))) ^ 3 ≠ 0 := by
    rw [show (2 : ℂ) * (3 * (z₀ : ℂ)) = Complex.I by simp [z₀]; ring]
    exact pow_ne_zero 3 jacobiTheta_I_ne_zero
  have hJ_ne : shimuraJ γ₁ z₀ ^ 3 ≠ 0 := pow_ne_zero 3 (shimuraJ_ne_zero_of_mem_gamma0
    (mem_gamma0_four_of_dvd (by simpa using hγ₁ : γ₁ ∈ CongruenceSubgroup.Gamma0 (4 * 3))) z₀)
  have hneq : (TauCeti.kroneckerSym 3 (γ₁ 1 1) : ℂ) = χ (γ₁ 1 1) :=
    mul_right_cancel₀ (mul_ne_zero hJ_ne hθ_ne) (by linear_combination hslash)
  rw [show γ₁ 1 1 = 7 from rfl, hk37, hχ 7 ⟨-5, 3, by norm_num⟩, hk73] at hneq; norm_num at hneq

/-- Sharpness (under standard Lean axioms) counterexample (level $4N = 12$ vs $4$):
$\theta(6z)^3$ does not transform under $\Gamma_0(4)$ for any Dirichlet character $\chi$ modulo $4$,
witnessed by $\gamma = \begin{pmatrix} 1 & 0 \\ 4 & 1 \end{pmatrix} \in \Gamma_0(4)$ at
$z = -1/3 + i/36$. -/
theorem jacobiTheta_six_mul_cubed_not_gamma0_four (χ : DirichletCharacter ℂ 4) :
    ¬ ∃ f : HalfIntegralModularForm 1 1 χ, ∀ z : ℍ, f z = jacobiTheta (2 * (3 * (z : ℂ))) ^ 3 := by
  rintro ⟨f, hf⟩
  let γ₂ : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 4 | 1, 1 => 1, by simp [Matrix.det_fin_two]⟩
  have hγ₂ : γ₂ ∈ CongruenceSubgroup.Gamma0 4 := (mem_gamma0_iff 4 γ₂).mpr ⟨1, rfl⟩
  let z₁ : ℍ := ⟨-1 / 3 + Complex.I / 36, by norm_num⟩
  have hslash := f.slash_eq hγ₂ z₁
  rw [hf (γ₂ • z₁), hf z₁, show (2 * 1 + 1 : ℕ) = 3 by norm_num,
    show γ₂ 1 1 = 1 from rfl, Int.cast_one, map_one, one_mul] at hslash
  have hden_eq :
      UpperHalfPlane.denom γ₂ z₁ = ((-1 / 3 : ℝ) : ℂ) + ((1 / 9 : ℝ) : ℂ) * Complex.I := by
    rw [ModularGroup.denom_apply]; simp only [γ₂, z₁, Matrix.of_apply, Int.cast_ofNat, Int.cast_one]
    push_cast; ring
  have hden_norm_sq : ‖UpperHalfPlane.denom γ₂ z₁‖ ^ 2 = 10 / 81 := by
    rw [hden_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; norm_num
  have hθ_z₁ : jacobiTheta (2 * (3 * (z₁ : ℂ))) =
      ((Real.sqrt 6 : ℝ) : ℂ) * jacobiTheta (Complex.I * 6) := by
    have h6 : 2 * (3 * (z₁ : ℂ)) = -2 + Complex.I * ((1 / 6 : ℝ) : ℂ) := by
      simp only [z₁]; push_cast; ring
    have hI6 := TauCeti.jacobiTheta_I_mul (y := 1 / 6)
    rw [show Complex.I / ((1 / 6 : ℝ) : ℂ) = Complex.I * 6 by push_cast; ring,
      show Real.sqrt (1 / 6 : ℝ) = (Real.sqrt 6)⁻¹ by rw [one_div, Real.sqrt_inv]] at hI6
    have hper := jacobiTheta_two_add (-2 + Complex.I * ((1 / 6 : ℝ) : ℂ))
    rw [show (2 : ℂ) + (-2 + Complex.I * ((1 / 6 : ℝ) : ℂ)) =
      Complex.I * ((1 / 6 : ℝ) : ℂ) by ring] at hper
    rw [h6, ← hper, hI6, Complex.ofReal_inv, div_inv_eq_mul, mul_comm]
  have hnorm_θ_z₁ : 6 ≤ ‖jacobiTheta (2 * (3 * (z₁ : ℂ)))‖ ^ 2 := by
    rw [hθ_z₁, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
    have hnorm1 : 1 ≤ ‖jacobiTheta (Complex.I * 6)‖ :=
      (jacobiTheta_I_mul_re_ge_one (by norm_num)).trans (Complex.re_le_norm _)
    nlinarith [sq_nonneg ‖jacobiTheta (Complex.I * 6)‖]
  have hRHS_lb : 87 < ‖shimuraJ γ₂ z₁ ^ 3 * jacobiTheta (2 * (3 * (z₁ : ℂ))) ^ 3‖ ^ 4 := by
    rw [norm_mul, norm_pow, norm_pow, norm_shimuraJ_of_mem_gamma0 hγ₂ z₁,
      mul_pow, ← pow_mul, ← pow_mul]
    have hJ12 : (‖UpperHalfPlane.denom γ₂ z₁‖ ^ (1 / 2 : ℝ)) ^ 12 = (10 / 81 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul (norm_nonneg _),
        show (1 / 2 : ℝ) * (12 : ℕ) = (2 * 3 : ℕ) by norm_num, Real.rpow_natCast, pow_mul,
        hden_norm_sq]
    have hθ12 : (6 : ℝ) ^ 6 ≤ ‖jacobiTheta (2 * (3 * (z₁ : ℂ)))‖ ^ 12 := by
      rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hnorm_θ_z₁ 6
    rw [hJ12]; exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul_of_nonneg_left (a := (10 / 81 : ℝ) ^ 3) hθ12 (by positivity))
  let w : ℂ := 2 * (3 * ((γ₂ • z₁ : ℍ) : ℂ))
  have hw_im : w.im = 27 / 20 := by
    have him_smul : (γ₂ • z₁).im = 9 / 40 := by
      rw [sl_im_smul_eq, hden_norm_sq]; simp [z₁]; norm_num
    rw [show w = (6 : ℂ) * ((γ₂ • z₁ : ℍ) : ℂ) from by simp only [w]; ring, Complex.mul_im]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      UpperHalfPlane.coe_im, him_smul]; norm_num
  have hLHS_ub : ‖jacobiTheta w‖ ≤ 51 / 49 := by
    have hts := (hasSum_nat_jacobiTheta (by rw [hw_im]; norm_num : 0 < w.im)).tsum_eq
    have hθ_eq : jacobiTheta w = 1 + 2 * ∑' n : ℕ,
        Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w) := by linear_combination -2 * hts
    let r : ℝ := Real.exp (-Real.pi * (27 / 20))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_ub : r < 1 / 50 := by
      have hexp4 : (50 : ℝ) < Real.exp 4 := by
        have h4 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (27 / 10 : ℝ) < Real.exp 1)
          (by norm_num) (show 4 ≠ 0 by norm_num)
        rw [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] at h4; linarith
      calc r = (Real.exp (Real.pi * (27 / 20)))⁻¹ := by dsimp [r]; rw [← Real.exp_neg]; ring_nf
        _ < (Real.exp 4)⁻¹ := inv_strictAnti₀ (Real.exp_pos _)
            (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three]))
        _ < 1 / 50 := (inv_strictAnti₀ (by norm_num) hexp4).trans_eq (by norm_num)
    have hnorm_term (n : ℕ) :
        ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w)‖ ≤ r * r ^ n := by
      have hre : (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w).re =
          -(Real.pi * ((n : ℝ) + 1) ^ 2 * (27 / 20)) := by
        rw [show ((n : ℂ) + 1) ^ 2 = ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; ring]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero, add_zero, hw_im]; ring
      rw [Complex.norm_exp, hre, ← pow_succ', ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hsq_ge : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast; nlinarith [Real.pi_pos]
    have hs_r : Summable (fun n : ℕ ↦ r * r ^ n) :=
      (summable_geometric_of_lt_one hr_pos.le (lt_trans hr_ub (by norm_num))).mul_left r
    have hs_norm : Summable (fun n : ℕ ↦
        ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_term hs_r
    have hsum_ub : ∑' n : ℕ, ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w)‖ ≤ 1 / 49 :=
      calc ∑' n : ℕ, ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w)‖
          ≤ ∑' n : ℕ, r * r ^ n := hs_norm.tsum_le_tsum hnorm_term hs_r
        _ = r * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (lt_trans hr_ub (by norm_num))]
        _ ≤ (1 / 50) * (1 - (1 / 50 : ℝ))⁻¹ :=
          mul_le_mul hr_ub.le (inv_anti₀ (by norm_num) (by linarith))
            (inv_nonneg.mpr (by linarith)) (by norm_num)
        _ = 1 / 49 := by norm_num
    rw [hθ_eq]
    calc ‖1 + 2 * ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w)‖
        ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * ∑' n : ℕ, _‖ := norm_add_le _ _
      _ ≤ 1 + 2 * ∑' n : ℕ, ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w)‖ := by
          rw [norm_one, norm_mul, Complex.norm_ofNat]; gcongr; exact norm_tsum_le_tsum_norm hs_norm
      _ ≤ 51 / 49 := by linarith
  have hLHS_ub4 : ‖jacobiTheta w ^ 3‖ ^ 4 < 87 := by
    rw [norm_pow, ← pow_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hLHS_ub 12).trans_lt (by norm_num)
  change ‖jacobiTheta w ^ 3‖ ^ 4 < 87 at hLHS_ub4
  rw [hslash] at hLHS_ub4; linarith

end PaperLib.HalfIntegralModular
