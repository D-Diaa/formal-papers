module

public import PaperLib.Optimization.ScaledRelativeGraph.Classes
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Scaled Relative Graphs of Convex Subdifferential Classes

Scaled Relative Graph (SRG) theory for subdifferentials of proper, convex, lower-semicontinuous
functionals (`VariationalAnalysis.InGamma0`) across real Hilbert spaces (`HilbertOperator.{u}`):

1. **Subdifferential operator classes**: `convexSubdiffClass` ($\partial \mathcal{F}_{0, \infty}$),
   `stronglyConvexSubdiffClass` ($\partial \mathcal{F}_{\mu, \infty}$),
   `smoothConvexSubdiffClass` ($\partial \mathcal{F}_{0, L}$), and
   `stronglyConvexSmoothSubdiffClass` ($\partial \mathcal{F}_{\mu, L}$), with inclusions into
   maximal monotone, monotone, strongly monotone, cocoercive, and Lipschitz operator classes.
2. **Algebraic class identities and Baillon–Haddad duality**: Fenchel–Moreau inversion,
   identity-shift decompositions, Moreau's proximal resolvent identity, Rockafellar–Brezis
   intersection decomposition, and the two-way Baillon–Haddad cocoercivity equivalence.
3. **Exact Scaled Relative Graphs**: exact extended-complex and finite SRG formulas for all four
   subdifferential classes via $f(x_1, x_2) = |x_1|$ on $\mathbb{R}^2$ and class transformations.
4. **Symmetry of linear subdifferentials and non-SRG-fullness**: self-adjointness of continuous
   linear subdifferentials, skew-symmetric planar rotation witnesses, and refutation of
   `IsSRGFull` for all four subdifferential classes.
5. **Strict SRG containment and class hierarchy**: strict containment
   $\mathcal{G}(\partial \mathcal{F}_{\mu, \infty} \cap \partial \mathcal{F}_{0, L}) \subsetneq
   \mathcal{G}(\partial \mathcal{F}_{\mu, \infty}) \cap \mathcal{G}(\partial \mathcal{F}_{0, L})$
   for $0 < \mu < L$, equality at $\mu = 0$, strict class inclusions, and sharp quadratic moduli.

## Main declarations

- `MonotoneOperator.convexSubdiffClass`, `MonotoneOperator.stronglyConvexSubdiffClass`,
  `MonotoneOperator.smoothConvexSubdiffClass`, `MonotoneOperator.stronglyConvexSmoothSubdiffClass`
- `MonotoneOperator.isStronglySmoothWith_iff_isSetCocoercive_subdifferential`,
  `MonotoneOperator.classInv_convexSubdiffClass`,
  `MonotoneOperator.stronglyConvexSubdiffClass_eq_classShiftId`,
  `MonotoneOperator.smoothConvexSubdiffClass_eq_classInv`,
  `MonotoneOperator.stronglyConvexSmoothSubdiffClass_eq_classShiftId`,
  `MonotoneOperator.stronglyConvexSmoothSubdiffClass_eq_inter`,
  `MonotoneOperator.classResolvent_convexSubdiffClass`
- `MonotoneOperator.classSRG_convexSubdiffClass`,
  `MonotoneOperator.classSRG_stronglyConvexSubdiffClass`,
  `MonotoneOperator.classSRG_smoothConvexSubdiffClass`,
  `MonotoneOperator.classSRG_stronglyConvexSmoothSubdiffClass`
- `MonotoneOperator.inner_apply_eq_of_ofFun_eq_subdifferential`,
  `MonotoneOperator.exists_linear_srg_subset_notMem_convexSubdiffClass`,
  `MonotoneOperator.exists_linear_srg_subset_notMem_stronglyConvexSmoothSubdiffClass`,
  `MonotoneOperator.not_isSRGFull_convexSubdiffClass`,
  `MonotoneOperator.not_isSRGFull_stronglyConvexSubdiffClass`,
  `MonotoneOperator.not_isSRGFull_smoothConvexSubdiffClass`,
  `MonotoneOperator.not_isSRGFull_stronglyConvexSmoothSubdiffClass`
- `MonotoneOperator.classSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter`,
  `MonotoneOperator.classSRG_inter_subdiffClass_ssubset_inter_classSRG`,
  `MonotoneOperator.exists_mem_stronglyConvexSmoothSubdiffClass_sharp_moduli`
-/

@[expose] public section

open ComplexConjugate Set
open scoped InnerProductSpace Real

namespace MonotoneOperator

universe u

/-! ### 1. Subdifferential Operator Classes and Canonical Inclusions -/

/-- Class $\partial \mathcal{F}_{0, \infty}$ of subdifferentials of proper, convex,
lower-semicontinuous functionals $f \in \Gamma_0(H)$ across real Hilbert spaces in universe `u`. -/
def convexSubdiffClass : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem convexSubdiffClass_def :
    convexSubdiffClass.{u} = {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
      A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_convexSubdiffClass_iff {A : HilbertOperator.{u}} :
    A ∈ convexSubdiffClass.{u} ↔ ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
      A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_convexSubdiffClass_iff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {B : H → Set H} :
    B ∈ onSpace H convexSubdiffClass.{u} ↔
      ∃ f : H → EReal, VariationalAnalysis.InGamma0 f ∧
        B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

/-- Class $\partial \mathcal{F}_{\mu, \infty}$ of subdifferentials of $\mu$-strongly convex
functionals $f \in \Gamma_0(H)$ across real Hilbert spaces in universe `u`. -/
def stronglyConvexSubdiffClass (μ : ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
    VariationalAnalysis.IsStronglyConvexWith μ f ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem stronglyConvexSubdiffClass_def (μ : ℝ) :
    stronglyConvexSubdiffClass.{u} μ =
      {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_stronglyConvexSubdiffClass_iff {μ : ℝ}
    {A : HilbertOperator.{u}} :
    A ∈ stronglyConvexSubdiffClass.{u} μ ↔
      ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_stronglyConvexSubdiffClass_iff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ : ℝ} {B : H → Set H} :
    B ∈ onSpace H (stronglyConvexSubdiffClass.{u} μ) ↔
      ∃ f : H → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

/-- At $\mu = 0$, `stronglyConvexSubdiffClass 0` coincides with `convexSubdiffClass`. -/
@[simp] theorem stronglyConvexSubdiffClass_zero :
    stronglyConvexSubdiffClass.{u} 0 = convexSubdiffClass.{u} := by
  ext A; simp only [mem_stronglyConvexSubdiffClass_iff, mem_convexSubdiffClass_iff]
  exact ⟨fun ⟨f, hf, _, hA⟩ ↦ ⟨f, hf, hA⟩, fun ⟨f, hf, hA⟩ ↦
    ⟨f, hf, VariationalAnalysis.isStronglyConvexWith_zero_iff.mpr hf.convex_epigraph, hA⟩⟩

/-- Every $\mu$-strongly convex subdifferential class is contained in `convexSubdiffClass`. -/
theorem stronglyConvexSubdiffClass_subset_convexSubdiffClass (μ : ℝ) :
    stronglyConvexSubdiffClass.{u} μ ⊆ convexSubdiffClass.{u} :=
  fun _ ⟨f, hf, _, hA⟩ ↦ ⟨f, hf, hA⟩

/-- Antitonicity of `stronglyConvexSubdiffClass` in the strong-convexity modulus $\mu$. -/
theorem stronglyConvexSubdiffClass_anti {μ₁ μ₂ : ℝ} (h : μ₁ ≤ μ₂) :
    stronglyConvexSubdiffClass.{u} μ₂ ⊆ stronglyConvexSubdiffClass.{u} μ₁ :=
  fun _ ⟨f, hf, hsc, hA⟩ ↦ ⟨f, hf, hsc.mono h, hA⟩

/-- Class $\partial \mathcal{F}_{0, L}$ of subdifferentials of $L$-strongly smooth functionals
$f \in \Gamma_0(H)$ across real Hilbert spaces in universe `u`. -/
def smoothConvexSubdiffClass (L : ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
    VariationalAnalysis.IsStronglySmoothWith L f ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem smoothConvexSubdiffClass_def (L : ℝ) :
    smoothConvexSubdiffClass.{u} L =
      {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglySmoothWith L f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_smoothConvexSubdiffClass_iff {L : ℝ}
    {A : HilbertOperator.{u}} :
    A ∈ smoothConvexSubdiffClass.{u} L ↔
      ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglySmoothWith L f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_smoothConvexSubdiffClass_iff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {B : H → Set H} :
    B ∈ onSpace H (smoothConvexSubdiffClass.{u} L) ↔
      ∃ f : H → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglySmoothWith L f ∧
        B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

/-- Every $L$-smooth convex subdifferential class is contained in `convexSubdiffClass`. -/
theorem smoothConvexSubdiffClass_subset_convexSubdiffClass (L : ℝ) :
    smoothConvexSubdiffClass.{u} L ⊆ convexSubdiffClass.{u} :=
  fun _ ⟨f, hf, _, hA⟩ ↦ ⟨f, hf, hA⟩

/-- Monotonicity of `smoothConvexSubdiffClass` in the smoothness modulus $L$. -/
theorem smoothConvexSubdiffClass_mono {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    smoothConvexSubdiffClass.{u} L₁ ⊆ smoothConvexSubdiffClass.{u} L₂ :=
  fun _ ⟨f, hf, hsm, hA⟩ ↦ ⟨f, hf, hsm.mono h, hA⟩

/-- Class $\partial \mathcal{F}_{\mu, L}$ of subdifferentials of functionals $f \in \Gamma_0(H)$
that are simultaneously $\mu$-strongly convex and $L$-strongly smooth across real Hilbert spaces
in universe `u`. -/
def stronglyConvexSmoothSubdiffClass (μ L : ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
    VariationalAnalysis.IsStronglyConvexWith μ f ∧
    VariationalAnalysis.IsStronglySmoothWith L f ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem stronglyConvexSmoothSubdiffClass_def (μ L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} μ L =
      {A | ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        VariationalAnalysis.IsStronglySmoothWith L f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_stronglyConvexSmoothSubdiffClass_iff {μ L : ℝ}
    {A : HilbertOperator.{u}} :
    A ∈ stronglyConvexSmoothSubdiffClass.{u} μ L ↔
      ∃ f : A.Space → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        VariationalAnalysis.IsStronglySmoothWith L f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_stronglyConvexSmoothSubdiffClass_iff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L : ℝ} {B : H → Set H} :
    B ∈ onSpace H (stronglyConvexSmoothSubdiffClass.{u} μ L) ↔
      ∃ f : H → EReal, VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        VariationalAnalysis.IsStronglySmoothWith L f ∧
        B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

/-- At $\mu = 0$, `stronglyConvexSmoothSubdiffClass 0 L` coincides with
`smoothConvexSubdiffClass L`. -/
@[simp] theorem stronglyConvexSmoothSubdiffClass_zero_left (L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} 0 L = smoothConvexSubdiffClass.{u} L := by
  ext A; simp only [mem_stronglyConvexSmoothSubdiffClass_iff, mem_smoothConvexSubdiffClass_iff]
  exact ⟨fun ⟨f, hf, _, hsm, hA⟩ ↦ ⟨f, hf, hsm, hA⟩, fun ⟨f, hf, hsm, hA⟩ ↦
    ⟨f, hf, VariationalAnalysis.isStronglyConvexWith_zero_iff.mpr hf.convex_epigraph, hsm, hA⟩⟩

/-- Every operator in `convexSubdiffClass` is maximally monotone (Minty–Rockafellar). -/
theorem convexSubdiffClass_subset_maximalMonotone :
    convexSubdiffClass.{u} ⊆ {A : HilbertOperator.{u} | IsMaximalMonotone A.op} := by
  rintro A ⟨f, hf, hA⟩; change IsMaximalMonotone A.op; rw [hA]
  exact isMaximalMonotone_subdifferential hf.isProperPotential hf.convex_epigraph
    hf.lowerSemicontinuous

/-- Every operator in `convexSubdiffClass` is monotone: $\partial \mathcal{F}_{0, \infty} \subseteq
\mathcal{M}$. -/
theorem convexSubdiffClass_subset_monotoneClass :
    convexSubdiffClass.{u} ⊆ monotoneClass.{u} := by
  rintro A ⟨f, _, hA⟩; rw [mem_monotoneClass_iff, hA]; exact isSetMonotone_subdifferential f

/-- Every operator in `stronglyConvexSubdiffClass μ` is $\mu$-strongly monotone:
$\partial \mathcal{F}_{\mu, \infty} \subseteq \mathcal{M}_\mu$. -/
theorem stronglyConvexSubdiffClass_subset_stronglyMonotoneClass (μ : ℝ) :
    stronglyConvexSubdiffClass.{u} μ ⊆ stronglyMonotoneClass.{u} μ := by
  rintro A ⟨f, _, hsc, hA⟩; rw [mem_stronglyMonotoneClass_iff, hA]
  exact hsc.isSetStronglyMonotone_subdifferential

/-! ### 2. Algebraic Class Identities and Baillon–Haddad Duality -/

section PotentialHelpers

private lemma coe_mul_halfNormSq_eq {H : Type*} [Norm H] (c : ℝ) (z : H) :
    (c : EReal) * VariationalAnalysis.halfNormSq z = (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]; congr 1; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inGamma0_sub_half_mul_norm_sq {f : H → EReal} {μ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hsc : VariationalAnalysis.IsStronglyConvexWith μ f) :
    VariationalAnalysis.InGamma0 (fun z ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have heq : (fun z : H ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ f z + ((-((μ / 2) * ‖z‖ ^ 2) : ℝ) : EReal) := by
    funext z; rw [sub_eq_add_neg, EReal.coe_neg]
  refine ⟨⟨fun z ↦ ?_, z₀, ?_⟩, ?_, VariationalAnalysis.isStronglyConvexWith_iff.mp hsc⟩
  · rw [heq]; exact EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot z, EReal.coe_ne_bot _⟩
  · rw [heq]; exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)
  · rw [heq]
    have hg : LowerSemicontinuous (fun z : H ↦ ((-((μ / 2) * ‖z‖ ^ 2) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.pow 2)).neg).lowerSemicontinuous
    exact hf.lowerSemicontinuous.add' hg fun z ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hf.ne_bot z))

private lemma isStronglyConvexWith_add_coe_mul_halfNormSq {g : H → EReal} {μ : ℝ}
    (hg : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    VariationalAnalysis.IsStronglyConvexWith μ
      (fun z ↦ g z + (μ : EReal) * VariationalAnalysis.halfNormSq z) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]; convert hg using 1; ext ⟨z, r⟩
  simp only [Set.mem_ofPred_eq, coe_mul_halfNormSq_eq, EReal.add_sub_cancel_right]

private lemma isStronglyConvexWith_add_const {f : H → EReal} {μ : ℝ}
    (hf : VariationalAnalysis.IsStronglyConvexWith μ f) (ρ : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ f z + (ρ : EReal)) := by
  have hiff : ∀ (a : EReal) (q t : ℝ),
      a + (ρ : EReal) - (q : EReal) ≤ (t : EReal) ↔ a - (q : EReal) ≤ ((t - ρ : ℝ) : EReal) := by
    intro a q t; induction a with
    | bot => simp
    | top =>
      rw [EReal.top_add_coe, EReal.top_sub (EReal.coe_ne_top q)]
      simp only [top_le_iff, EReal.coe_ne_top]
    | coe s =>
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hf ⊢
  intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hiff] at h₁ h₂ ⊢
  have hc := hf (x := (x₁, t₁ - ρ)) (y := (x₂, t₂ - ρ)) h₁ h₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [show a * (t₁ - ρ) + b * (t₂ - ρ) = a * t₁ + b * t₂ - ρ by
    linear_combination ρ * hab.symm] at hc

private lemma subdifferential_add_coe_mul_halfNormSq_eq {g : H → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.subdifferential (innerₗ H)
        (fun z ↦ g z + (μ : EReal) * VariationalAnalysis.halfNormSq z) =
      opAdd (opSmul μ (ofFun id)) (TauCeti.subdifferential (innerₗ H) g) := by
  funext x; ext y
  rw [VariationalAnalysis.mem_subdifferential_add_coe_mul_halfNormSq_iff hg_bot hg_conv hμ,
    mem_opAdd_iff]; simp only [mem_opSmul_iff, mem_ofFun_iff, id_eq]
  refine ⟨fun h ↦ ⟨μ • x, ⟨x, rfl, rfl⟩, y - μ • x, h, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨_, ⟨_, rfl, rfl⟩, w, hw, rfl⟩; simpa [add_sub_cancel_left] using hw

private lemma opInv_subdifferential_inGamma0 [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) :
    opInv (TauCeti.subdifferential (innerₗ H) f) =
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) := by
  have h := congrArg opInv (VariationalAnalysis.opInv_subdifferential_fenchelConjugate
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous)
  rw [opInv_opInv] at h; exact h.symm

end PotentialHelpers

/-- **Baillon–Haddad theorem** for $\Gamma_0(H)$: on a complete real Hilbert space, a functional
$f \in \Gamma_0(H)$ is $L$-strongly smooth ($L > 0$) if and only if its subdifferential
$\partial f$ is set-valued $L^{-1}$-cocoercive. -/
theorem isStronglySmoothWith_iff_isSetCocoercive_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f) {L : ℝ} (hL : 0 < L) :
    VariationalAnalysis.IsStronglySmoothWith L f ↔
      IsSetCocoercive L⁻¹ (TauCeti.subdifferential (innerₗ H) f) := by
  have hconj := hf.fenchelConjugate
  have hL_inv : 0 < L⁻¹ := inv_pos.mpr hL
  rw [isSetCocoercive_iff_isSetStronglyMonotone_opInv, opInv_subdifferential_inGamma0 hf,
    ← VariationalAnalysis.isStronglyConvexWith_iff_isSetStronglyMonotone_subdifferential
      hconj.isProperPotential hconj.convex_epigraph hconj.lowerSemicontinuous hL_inv.le,
    VariationalAnalysis.isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate
      hconj.isProperPotential hconj.convex_epigraph hconj.lowerSemicontinuous hL_inv,
    inv_inv, hf.biconjugate_eq]

/-- Relational inversion fixes `convexSubdiffClass`:
$(\partial \mathcal{F}_{0, \infty})^{-1} = \partial \mathcal{F}_{0, \infty}$. -/
@[simp] theorem classInv_convexSubdiffClass :
    classInv convexSubdiffClass.{u} = convexSubdiffClass.{u} := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (classInv convexSubdiffClass.{u}) ↔ B ∈ onSpace H convexSubdiffClass.{u}
  rw [mem_onSpace_classInv_iff, mem_onSpace_convexSubdiffClass_iff,
    mem_onSpace_convexSubdiffClass_iff]
  refine ⟨fun ⟨f, hf, hB⟩ ↦ ⟨TauCeti.fenchelConjugate (innerₗ H) f, hf.fenchelConjugate, ?_⟩,
    fun ⟨f, hf, hB⟩ ↦ ⟨TauCeti.fenchelConjugate (innerₗ H) f, hf.fenchelConjugate, ?_⟩⟩
  · rw [← opInv_subdifferential_inGamma0 hf, ← hB, opInv_opInv]
  · rw [hB, opInv_subdifferential_inGamma0 hf]

/-- Positive scalar multiplication fixes `convexSubdiffClass`: for $\alpha > 0$,
$\alpha\,\partial \mathcal{F}_{0, \infty} = \partial \mathcal{F}_{0, \infty}$. -/
theorem classSmul_convexSubdiffClass_pos {α : ℝ} (hα : 0 < α) :
    classSmul α convexSubdiffClass.{u} = convexSubdiffClass.{u} := by
  have hsmul_sub : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {c : ℝ} (hc : 0 < c) {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f),
      opSmul c (TauCeti.subdifferential (innerₗ H) f) =
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (c : EReal) * f x) := by
    intro H _ _ c hc f hf; funext x; ext y
    have hcf : VariationalAnalysis.InGamma0 (fun z ↦ (c : EReal) * f z) := hf.smul_pos hc
    rw [mem_opSmul_iff]
    have hsmul_iff : (∃ u ∈ TauCeti.subdifferential (innerₗ H) f x, c • u = y) ↔
        c⁻¹ • y ∈ TauCeti.subdifferential (innerₗ H) f x :=
      ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [← heq, inv_smul_smul₀ hc.ne'],
       fun hy ↦ ⟨c⁻¹ • y, hy, smul_inv_smul₀ hc.ne' y⟩⟩
    rw [hsmul_iff]
    by_cases hx : f x = ⊤
    · have hcx : (c : EReal) * f x = ⊤ := by rw [hx]; exact EReal.coe_mul_top_of_pos hc
      have h1 : TauCeti.subdifferential (innerₗ H) f x = ∅ :=
        TauCeti.subdifferential_eq_empty_of_eq_top _ hx
      have h2 : TauCeti.subdifferential (innerₗ H) (fun x ↦ (c : EReal) * f x) x = ∅ :=
        TauCeti.subdifferential_eq_empty_of_eq_top _ hcx
      simp [h1, h2]
    · have hcx : (c : EReal) * f x ≠ ⊤ := by
        induction hfx : f x with
        | bot => exact absurd hfx (hf.ne_bot x)
        | top => exact absurd hfx hx
        | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
      rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.ne_bot hx,
        TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hcf.ne_bot hcx]
      refine ⟨fun h x' hx' ↦ ?_, fun h x' hx' ↦ ?_⟩
      · have hx'_top : f x' ≠ ⊤ := fun ht ↦ hx' (by rw [ht]; exact EReal.coe_mul_top_of_pos hc)
        have hle := mul_le_mul_of_nonneg_left (h x' hx'_top) hc.le
        rw [EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe, innerₗ_apply_apply]
        rw [innerₗ_apply_apply, real_inner_smul_right] at hle
        linarith [mul_inv_cancel_left₀ hc.ne' ⟪x' - x, y⟫_ℝ]
      · have hcx' : (c : EReal) * f x' ≠ ⊤ := by
          induction hfx' : f x' with
          | bot => exact absurd hfx' (hf.ne_bot x')
          | top => exact absurd hfx' hx'
          | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
        have hle := mul_le_mul_of_nonneg_left (h x' hcx') (inv_pos.mpr hc).le
        rw [EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe, innerₗ_apply_apply] at hle
        rw [innerₗ_apply_apply, real_inner_smul_right]
        linarith [inv_mul_cancel_left₀ hc.ne' (f x).toReal,
          inv_mul_cancel_left₀ hc.ne' (f x').toReal]
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (classSmul α convexSubdiffClass.{u}) ↔ B ∈ onSpace H convexSubdiffClass.{u}
  rw [mem_onSpace_classSmul_iff, mem_onSpace_convexSubdiffClass_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨f, hf, hAf⟩ := (mem_onSpace_convexSubdiffClass_iff).mp hA
    refine ⟨fun x ↦ (α : EReal) * f x, hf.smul_pos hα, ?_⟩
    rw [hAf, hsmul_sub hα hf]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨TauCeti.subdifferential (innerₗ H) (fun x ↦ ((α⁻¹ : ℝ) : EReal) * f x),
      (mem_onSpace_convexSubdiffClass_iff).mpr ⟨_, hf.smul_pos (inv_pos.mpr hα), rfl⟩, ?_⟩
    rw [hsmul_sub hα (hf.smul_pos (inv_pos.mpr hα))]
    congr 1; funext x
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα.ne', EReal.coe_one, one_mul]

/-- Identity-shift decomposition of strongly convex subdifferentials: for $\mu \ge 0$,
$\partial \mathcal{F}_{\mu, \infty} = \mu\,\mathrm{Id} + \partial \mathcal{F}_{0, \infty}$. -/
theorem stronglyConvexSubdiffClass_eq_classShiftId {μ : ℝ} (hμ : 0 ≤ μ) :
    stronglyConvexSubdiffClass.{u} μ = classShiftId μ convexSubdiffClass.{u} := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (stronglyConvexSubdiffClass.{u} μ) ↔
    B ∈ onSpace H (classShiftId μ convexSubdiffClass.{u})
  rw [mem_onSpace_stronglyConvexSubdiffClass_iff, mem_onSpace_classShiftId_iff]
  constructor
  · rintro ⟨f, hf, hsc, rfl⟩
    let g : H → EReal := fun z ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    have hg : VariationalAnalysis.InGamma0 g := inGamma0_sub_half_mul_norm_sq hf hsc
    have hfg : (fun z ↦ g z + (μ : EReal) * VariationalAnalysis.halfNormSq z) = f := by
      funext z; dsimp only [g]; rw [coe_mul_halfNormSq_eq, EReal.sub_add_cancel]
    refine ⟨TauCeti.subdifferential (innerₗ H) g,
      (mem_onSpace_convexSubdiffClass_iff).mpr ⟨g, hg, rfl⟩, ?_⟩
    rw [← subdifferential_add_coe_mul_halfNormSq_eq hg.ne_bot hg.convex_epigraph hμ, hfg]
  · rintro ⟨A, hA, hB⟩
    obtain ⟨g, hg, hAg⟩ := (mem_onSpace_convexSubdiffClass_iff).mp hA
    refine ⟨fun z ↦ g z + (μ : EReal) * VariationalAnalysis.halfNormSq z,
      hg.add_coe_mul_halfNormSq hμ,
      isStronglyConvexWith_add_coe_mul_halfNormSq hg.convex_epigraph, ?_⟩
    rw [← hB, hAg, subdifferential_add_coe_mul_halfNormSq_eq hg.ne_bot hg.convex_epigraph hμ]

/-- Within `convexSubdiffClass`, $\mu$-strong convexity ($\mu \ge 0$) is equivalent to
$\mu$-strong monotonicity: $\partial \mathcal{F}_{\mu, \infty} = \partial \mathcal{F}_{0, \infty}
\cap \mathcal{M}_\mu$. -/
theorem stronglyConvexSubdiffClass_eq_inter_stronglyMonotoneClass {μ : ℝ}
    (hμ : 0 ≤ μ) :
    stronglyConvexSubdiffClass.{u} μ = convexSubdiffClass.{u} ∩ stronglyMonotoneClass.{u} μ := by
  refine Set.Subset.antisymm (Set.subset_inter
    (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ)
    (stronglyConvexSubdiffClass_subset_stronglyMonotoneClass μ)) ?_
  rintro A ⟨⟨f, hf, hA⟩, hsm⟩
  rw [mem_stronglyMonotoneClass_iff, hA] at hsm
  exact ⟨f, hf, (VariationalAnalysis.isStronglyConvexWith_iff_isSetStronglyMonotone_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hμ).mpr hsm, hA⟩

/-- Relational-inversion duality between $L$-smooth and $L^{-1}$-strongly convex subdifferential
classes ($L > 0$): $\partial \mathcal{F}_{0, L} = (\partial \mathcal{F}_{1/L, \infty})^{-1}$. -/
theorem smoothConvexSubdiffClass_eq_classInv {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L = classInv (stronglyConvexSubdiffClass.{u} L⁻¹) := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (smoothConvexSubdiffClass.{u} L) ↔
    B ∈ onSpace H (classInv (stronglyConvexSubdiffClass.{u} L⁻¹))
  rw [mem_onSpace_smoothConvexSubdiffClass_iff, mem_onSpace_classInv_iff,
    mem_onSpace_stronglyConvexSubdiffClass_iff]
  constructor
  · rintro ⟨f, hf, hsm, rfl⟩
    exact ⟨TauCeti.fenchelConjugate (innerₗ H) f, hf.fenchelConjugate,
      VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_of_isStronglySmoothWith hL hsm,
      opInv_subdifferential_inGamma0 hf⟩
  · rintro ⟨g, hg, hsc, hB⟩
    refine ⟨TauCeti.fenchelConjugate (innerₗ H) g, hg.fenchelConjugate, ?_, ?_⟩
    · have h := (VariationalAnalysis.isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate
        hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous (inv_pos.mpr hL)).mp hsc
      rwa [inv_inv] at h
    · rw [← opInv_subdifferential_inGamma0 hg, ← hB, opInv_opInv]

/-- Combined inversion–shift formula for $L$-smooth convex subdifferentials ($L > 0$):
$\partial \mathcal{F}_{0, L} = ((1/L)\,\mathrm{Id} + \partial \mathcal{F}_{0, \infty})^{-1}$. -/
theorem smoothConvexSubdiffClass_eq_classInv_classShiftId {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L = classInv (classShiftId L⁻¹ convexSubdiffClass.{u}) := by
  rw [smoothConvexSubdiffClass_eq_classInv hL,
    stronglyConvexSubdiffClass_eq_classShiftId (inv_nonneg.mpr hL.le)]

/-- Moreau's proximal characterization: for every $\alpha > 0$, the resolvent class
$J_{\alpha\,\partial \mathcal{F}_{0, \infty}}$ of convex subdifferentials equals the $1$-smooth
convex gradient class $\partial \mathcal{F}_{0, 1}$. -/
theorem classResolvent_convexSubdiffClass {α : ℝ} (hα : 0 < α) :
    classResolvent α convexSubdiffClass.{u} = smoothConvexSubdiffClass.{u} 1 := by
  rw [classResolvent_eq, classSmul_convexSubdiffClass_pos hα,
    smoothConvexSubdiffClass_eq_classInv_classShiftId zero_lt_one, inv_one]

/-- Every operator in `smoothConvexSubdiffClass L` ($L > 0$) is $L^{-1}$-cocoercive:
$\partial \mathcal{F}_{0, L} \subseteq \mathcal{C}_{1/L}$. -/
theorem smoothConvexSubdiffClass_subset_cocoerciveClass {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L ⊆ cocoerciveClass.{u} L⁻¹ := by
  rw [smoothConvexSubdiffClass_eq_classInv hL, cocoerciveClass_eq_classInv_stronglyMonotoneClass]
  rintro A ⟨B, hB, rfl⟩
  exact ⟨B, stronglyConvexSubdiffClass_subset_stronglyMonotoneClass L⁻¹ hB, rfl⟩

/-- Within `convexSubdiffClass`, $L$-strong smoothness ($L > 0$) is equivalent to
$L^{-1}$-cocoercivity: $\partial \mathcal{F}_{0, L} = \partial \mathcal{F}_{0, \infty} \cap
\mathcal{C}_{1/L}$. -/
theorem smoothConvexSubdiffClass_eq_inter_cocoerciveClass {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L = convexSubdiffClass.{u} ∩ cocoerciveClass.{u} L⁻¹ := by
  refine Set.Subset.antisymm (Set.subset_inter
    (smoothConvexSubdiffClass_subset_convexSubdiffClass L)
    (smoothConvexSubdiffClass_subset_cocoerciveClass hL)) ?_
  rintro A ⟨⟨f, hf, hA⟩, hcoc⟩
  rw [mem_cocoerciveClass_iff, hA] at hcoc
  exact ⟨f, hf, (isStronglySmoothWith_iff_isSetCocoercive_subdifferential hf hL).mpr hcoc, hA⟩

/-- Every operator in `smoothConvexSubdiffClass L` ($L \ge 0$) is set-valued $L$-Lipschitz:
$\partial \mathcal{F}_{0, L} \subseteq \mathcal{L}_L$. -/
theorem smoothConvexSubdiffClass_subset_lipschitzClass {L : ℝ} (hL : 0 ≤ L) :
    smoothConvexSubdiffClass.{u} L ⊆ lipschitzClass.{u} L := by
  rcases hL.eq_or_lt with rfl | hpos
  · rintro A ⟨f, hf, hsm, hA⟩
    rw [mem_lipschitzClass_iff, hA]
    obtain ⟨c, d, heq⟩ := (VariationalAnalysis.isStronglySmoothWith_zero_iff_affine
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous).mp hsm
    have hsub : TauCeti.subdifferential (innerₗ A.Space) f = ofFun (fun _ ↦ c) := by
      funext x; ext w
      rw [show f = fun z : A.Space ↦ ((⟪c, z⟫_ℝ + d : ℝ) : EReal) from funext heq]
      have hcv : ConvexOn ℝ Set.univ (fun z : A.Space ↦ ⟪c, z⟫_ℝ + d) :=
        ((innerSL ℝ c).toLinearMap.convexOn convex_univ).add (convexOn_const d convex_univ)
      simpa using TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ c) hcv
        (by simpa using (innerSL ℝ c).hasFDerivAt.add_const d)
    rw [hsub]; rintro x y _ _ rfl rfl; simp
  · intro A hA
    have hcoc := smoothConvexSubdiffClass_subset_cocoerciveClass hpos hA
    rw [mem_cocoerciveClass_iff] at hcoc
    rw [mem_lipschitzClass_iff]
    simpa only [inv_inv] using hcoc.isSetLipschitz (inv_pos.mpr hpos)

/-- Identity-shift decomposition of $(\mu, L)$-strongly convex and smooth subdifferentials: for
$\mu \ge 0$ and any $L \in \mathbb{R}$,
$\partial \mathcal{F}_{\mu, L} = \mu\,\mathrm{Id} + \partial \mathcal{F}_{0, L - \mu}$. -/
theorem stronglyConvexSmoothSubdiffClass_eq_classShiftId {μ : ℝ} (hμ : 0 ≤ μ)
    (L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} μ L =
      classShiftId μ (smoothConvexSubdiffClass.{u} (L - μ)) := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (stronglyConvexSmoothSubdiffClass.{u} μ L) ↔
    B ∈ onSpace H (classShiftId μ (smoothConvexSubdiffClass.{u} (L - μ)))
  rw [mem_onSpace_stronglyConvexSmoothSubdiffClass_iff, mem_onSpace_classShiftId_iff]
  constructor
  · rintro ⟨f, hf, hsc, hsm, rfl⟩
    let g : H → EReal := fun z ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    have hg : VariationalAnalysis.InGamma0 g := inGamma0_sub_half_mul_norm_sq hf hsc
    have hfg : (fun z ↦ g z + (μ : EReal) * VariationalAnalysis.halfNormSq z) = f := by
      funext z; dsimp only [g]; rw [coe_mul_halfNormSq_eq, EReal.sub_add_cancel]
    have hg_sm : VariationalAnalysis.IsStronglySmoothWith (L - μ) g := by
      refine ⟨fun z ↦ ⟨hg.ne_bot z, ?_⟩, ?_⟩
      · dsimp only [g]; rw [sub_eq_add_neg, ← EReal.coe_neg]
        exact EReal.add_ne_top (hsm.ne_top z) (EReal.coe_ne_top _)
      · convert (VariationalAnalysis.isStronglySmoothWith_iff.mp hsm).2 using 1
        ext z; dsimp only [g]
        have hfz : ((f z).toReal : EReal) = f z := EReal.coe_toReal (hsm.ne_top z) (hsm.ne_bot z)
        have hfsub : (f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)).toReal =
            (f z).toReal - (μ / 2) * ‖z‖ ^ 2 := by
          conv_lhs => rw [← hfz]
          rw [← EReal.coe_sub, EReal.toReal_coe]
        rw [hfsub]; ring
    refine ⟨TauCeti.subdifferential (innerₗ H) g,
      (mem_onSpace_smoothConvexSubdiffClass_iff).mpr ⟨g, hg, hg_sm, rfl⟩, ?_⟩
    rw [← subdifferential_add_coe_mul_halfNormSq_eq hg.ne_bot hg.convex_epigraph hμ, hfg]
  · rintro ⟨A, hA, hB⟩
    obtain ⟨g, hg, hg_sm, hAg⟩ := (mem_onSpace_smoothConvexSubdiffClass_iff).mp hA
    let f : H → EReal := fun z ↦ g z + (μ : EReal) * VariationalAnalysis.halfNormSq z
    have hf_sm : VariationalAnalysis.IsStronglySmoothWith L f := by
      refine ⟨fun z ↦ ?_, ?_⟩
      · dsimp only [f]; rw [coe_mul_halfNormSq_eq,
          ← EReal.coe_toReal (hg_sm.ne_top z) (hg_sm.ne_bot z), ← EReal.coe_add]
        exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
      · convert (VariationalAnalysis.isStronglySmoothWith_iff.mp hg_sm).2 using 1
        ext z; dsimp only [f]
        have hgz : ((g z).toReal : EReal) = g z :=
          EReal.coe_toReal (hg_sm.ne_top z) (hg_sm.ne_bot z)
        have hgadd : (g z + (μ : EReal) * VariationalAnalysis.halfNormSq z).toReal =
            (g z).toReal + (μ / 2) * ‖z‖ ^ 2 := by
          conv_lhs => rw [← hgz]
          rw [coe_mul_halfNormSq_eq, ← EReal.coe_add, EReal.toReal_coe]
        rw [hgadd]; ring
    refine ⟨f, hg.add_coe_mul_halfNormSq hμ,
      isStronglyConvexWith_add_coe_mul_halfNormSq hg.convex_epigraph, hf_sm, ?_⟩
    rw [← hB, hAg, subdifferential_add_coe_mul_halfNormSq_eq hg.ne_bot hg.convex_epigraph hμ]

/-- Exact intersection decomposition via Rockafellar–Brezis subdifferential integration: for all
$\mu, L \in \mathbb{R}$,
$\partial \mathcal{F}_{\mu, L} = \partial \mathcal{F}_{\mu, \infty} \cap
\partial \mathcal{F}_{0, L}$. -/
theorem stronglyConvexSmoothSubdiffClass_eq_inter (μ L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} μ L =
      stronglyConvexSubdiffClass.{u} μ ∩ smoothConvexSubdiffClass.{u} L := by
  refine Set.Subset.antisymm
    (fun A ⟨f, hf, hsc, hsm, hA⟩ ↦ ⟨⟨f, hf, hsc, hA⟩, ⟨f, hf, hsm, hA⟩⟩) ?_
  rintro A ⟨⟨f₁, hf₁, hsc₁, hA₁⟩, ⟨f₂, hf₂, hsm₂, hA₂⟩⟩
  obtain ⟨ρ, hρ⟩ := hf₁.exists_eq_add_const_of_subdifferential_eq hf₂ (hA₁.symm.trans hA₂)
  refine ⟨f₂, hf₂, ?_, hsm₂, hA₂⟩
  rw [show f₂ = fun x ↦ f₁ x + (ρ : EReal) from funext hρ]
  exact isStronglyConvexWith_add_const hsc₁ ρ

/-- Every operator in `stronglyConvexSmoothSubdiffClass μ L` ($L > 0$) is both $\mu$-strongly
monotone and $L^{-1}$-cocoercive. -/
theorem stronglyConvexSmoothSubdiffClass_subset_inter {μ L : ℝ} (hL : 0 < L) :
    stronglyConvexSmoothSubdiffClass.{u} μ L ⊆
      stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} L⁻¹ := by
  rw [stronglyConvexSmoothSubdiffClass_eq_inter]
  exact Set.inter_subset_inter (stronglyConvexSubdiffClass_subset_stronglyMonotoneClass μ)
    (smoothConvexSubdiffClass_subset_cocoerciveClass hL)

/-! ### 3. Exact Scaled Relative Graphs of Subdifferential Classes -/

section TwoDimSubdiffModel

private abbrev E2 := EuclideanSpace ℝ (ULift.{u} (Fin 2))

private noncomputable def vec2 (a b : ℝ) : E2.{u} :=
  WithLp.toLp 2 fun i ↦ if i.down = 0 then a else b

private lemma vec2_eq_of_any (x : E2.{u}) :
    x = vec2 (x.ofLp (ULift.up 0)) (x.ofLp (ULift.up 1)) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma vec2_zero : vec2.{u} 0 0 = 0 := by
  apply (WithLp.ofLp_injective 2); funext i; simp [vec2]

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2.{u} a₁ b₁ - vec2.{u} a₂ b₂ = vec2.{u} (a₁ - a₂) (b₁ - b₂) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2.{u} a₁ b₁, vec2.{u} a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  have huniv : (Finset.univ : Finset (ULift.{u} (Fin 2))) = {ULift.up 0, ULift.up 1} := by
    ext ⟨j⟩; fin_cases j <;> simp
  have hne : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1 := fun h ↦
    Fin.zero_ne_one (congrArg ULift.down h)
  rw [PiLp.inner_apply, huniv, Finset.sum_pair hne]; simp [vec2, mul_comm]

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2.{u} a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring

private lemma vec2_one_zero_ne_zero : vec2.{u} 1 0 ≠ 0 := fun h ↦ by
  have hn := congrArg (fun v : E2.{u} ↦ ‖v‖ ^ 2) h; norm_num [norm_sq_vec2] at hn

private lemma norm_vec2_one_zero : ‖vec2.{u} 1 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec2]; ring)

private instance instNontrivialE2 : Nontrivial E2.{u} := ⟨⟨vec2 1 0, 0, vec2_one_zero_ne_zero⟩⟩

/-- The two-dimensional absolute-first-coordinate potential $f(x_1, x_2) = |x_1|$ on `E2`. -/
private noncomputable def absFstFun (p : E2.{u}) : EReal :=
  ((|p.ofLp (ULift.up 0)| : ℝ) : EReal)

private lemma inGamma0_absFstFun : VariationalAnalysis.InGamma0 absFstFun.{u} := by
  have hcont : Continuous (fun p : E2.{u} ↦ |p.ofLp (ULift.up 0)|) :=
    continuous_abs.comp ((continuous_apply (ULift.up 0)).comp (PiLp.continuous_ofLp 2 _))
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  intro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab
  simp only [absFstFun, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply] at h₁ h₂ ⊢
  calc |a * p₁.ofLp (ULift.up 0) + b * p₂.ofLp (ULift.up 0)|
      ≤ |a * p₁.ofLp (ULift.up 0)| + |b * p₂.ofLp (ULift.up 0)| := abs_add_le _ _
    _ = a * |p₁.ofLp (ULift.up 0)| + b * |p₂.ofLp (ULift.up 0)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * t₁ + b * t₂ := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
        (mul_le_mul_of_nonneg_left h₂ hb)

private lemma zero_mem_subdifferential_absFstFun :
    (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u} 0 := by
  change (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u})
    (fun p : E2.{u} ↦ ((|p.ofLp (ULift.up 0)| : ℝ) : EReal)) 0
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro p; simp

private lemma vec2_one_zero_mem_subdifferential_absFstFun {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    vec2.{u} 1 0 ∈ TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u} (vec2 x y) := by
  change vec2.{u} 1 0 ∈ TauCeti.subdifferential (innerₗ E2.{u})
    (fun p : E2.{u} ↦ ((|p.ofLp (ULift.up 0)| : ℝ) : EReal)) (vec2 x y)
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro p
  have hp := vec2_eq_of_any p
  conv_lhs => rw [hp]
  rw [vec2_sub, innerₗ_apply_apply, inner_vec2]
  have hx0 : (vec2.{u} x y).ofLp (ULift.up 0) = x := by simp [vec2]
  rw [hx0, abs_of_nonneg hx]
  linarith [le_abs_self (p.ofLp (ULift.up 0))]

private lemma srg_subdifferential_absFstFun :
    srg (TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u}) =
      ((↑) '' {z : ℂ | 0 ≤ z.re}) ∪ {OnePoint.infty} := by
  let A := TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u}
  have hmem_mon : HilbertOperator.of A ∈ monotoneClass.{u} :=
    convexSubdiffClass_subset_monotoneClass ⟨absFstFun.{u}, inGamma0_absFstFun, rfl⟩
  refine Set.Subset.antisymm ?_ ?_
  · rw [← classSRG_monotoneClass.{u}, ← srg_hilbertOperator_of]
    exact srg_subset_classSRG hmem_mon
  · rintro ζ (⟨z, hz, rfl⟩ | rfl)
    · rcases eq_or_ne z 0 with rfl | hzne
      · have h1 : vec2.{u} 1 0 ∈ A (vec2 1 0) :=
          vec2_one_zero_mem_subdifferential_absFstFun zero_le_one 0
        have h2 : vec2.{u} 1 0 ∈ A (vec2 2 0) :=
          vec2_one_zero_mem_subdifferential_absFstFun (by norm_num) 0
        have hne : vec2.{u} 1 0 ≠ vec2 2 0 := fun h ↦ by
          have := congrArg (fun p : E2.{u} ↦ p.ofLp (ULift.up 0)) h; simp [vec2] at this
        exact coe_mem_srg_iff.mpr ⟨vec2 1 0, vec2 2 0, vec2 1 0, vec2 1 0, true, h1, h2, hne,
          (srgPoint_same_val _ _ _ true).symm⟩
      · have hnsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzne)
        let x₁ : E2.{u} := vec2 (z.re / ‖z‖ ^ 2) (z.im / ‖z‖ ^ 2)
        have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z
        have hx₁_sq : ‖x₁‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by
          dsimp only [x₁]; rw [norm_sq_vec2, div_pow, div_pow, ← add_div, hz_sq]
          rw [sq (‖z‖ ^ 2), div_self_mul_self']
        have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hx₁_sq
          exact (inv_pos.mpr hnsq_pos).ne' hx₁_sq.symm
        have hu₁ : vec2.{u} 1 0 ∈ A x₁ :=
          vec2_one_zero_mem_subdifferential_absFstFun (div_nonneg hz hnsq_pos.le) _
        have hu₂ : (0 : E2.{u}) ∈ A 0 := zero_mem_subdifferential_absFstFun
        let p : ℂ := srgPoint (vec2.{u} 1 0) 0 x₁ 0 true
        have hp_re : p.re = z.re := by
          dsimp only [p, x₁]
          rw [srgPoint_re _ _ hx₁_ne, sub_zero, sub_zero, inner_vec2, hx₁_sq]
          field_simp [hnsq_pos.ne']; ring
        have hp_nsq : ‖p‖ ^ 2 = ‖z‖ ^ 2 := by
          dsimp only [p]
          rw [norm_srgPoint, div_pow, sub_zero, sub_zero, norm_vec2_one_zero, one_pow, hx₁_sq,
            one_div, inv_inv]
        have hp_im_sq : p.im ^ 2 = z.im ^ 2 := by
          have hp_id : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
            simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq p
          linarith [hp_id, hz_sq, hp_nsq, show p.re ^ 2 = z.re ^ 2 by rw [hp_re]]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp_im_sq with him | him
        · exact coe_mem_srg_iff.mpr ⟨x₁, 0, vec2 1 0, 0, true, hu₁, hu₂, hx₁_ne,
            (Complex.ext hp_re him).symm⟩
        · have hp_false : srgPoint (vec2.{u} 1 0) 0 x₁ 0 false = z := by
            have hconj : conj p = srgPoint (vec2.{u} 1 0) 0 x₁ 0 false := by
              simpa using conj_srgPoint (vec2.{u} 1 0) 0 x₁ 0 true
            rw [← hconj]
            exact Complex.ext (by simp [hp_re]) (by simp [him])
          exact coe_mem_srg_iff.mpr ⟨x₁, 0, vec2 1 0, 0, false, hu₁, hu₂, hx₁_ne, hp_false.symm⟩
    · rw [infty_mem_srg_iff, isAtMostSingleValued_iff]
      push Not
      exact ⟨0, vec2 1 0, by simpa [vec2_zero] using
        vec2_one_zero_mem_subdifferential_absFstFun le_rfl 0,
        0, zero_mem_subdifferential_absFstFun, vec2_one_zero_ne_zero⟩

/-! #### Exact SRG Theorems -/

/-- Exact Scaled Relative Graph of `convexSubdiffClass`:
$\mathcal{G}(\partial \mathcal{F}_{0, \infty}) = \{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}
\cup \{\infty\}$. -/
theorem classSRG_convexSubdiffClass :
    classSRG convexSubdiffClass.{u} = ((↑) '' {z : ℂ | 0 ≤ z.re}) ∪ {OnePoint.infty} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← classSRG_monotoneClass.{u}]
    exact classSRG_mono convexSubdiffClass_subset_monotoneClass
  · rw [← srg_subdifferential_absFstFun.{u},
      ← srg_hilbertOperator_of (TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u})]
    exact srg_subset_classSRG ⟨absFstFun.{u}, inGamma0_absFstFun, rfl⟩

/-- Finite SRG of `convexSubdiffClass`:
$\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{0, \infty}) = \{z \in \mathbb{C} \mid
0 \le \mathrm{Re}\,z\}$. -/
theorem finiteClassSRG_convexSubdiffClass :
    finiteClassSRG convexSubdiffClass.{u} = {z : ℂ | 0 ≤ z.re} := by
  ext z; simp [finiteClassSRG_def, classSRG_convexSubdiffClass]

/-- Exact Scaled Relative Graph of `stronglyConvexSubdiffClass μ` for $\mu \ge 0$:
$\mathcal{G}(\partial \mathcal{F}_{\mu, \infty}) = \{z \in \mathbb{C} \mid \mu \le \mathrm{Re}\,z\}
\cup \{\infty\}$. -/
theorem classSRG_stronglyConvexSubdiffClass {μ : ℝ} (hμ : 0 ≤ μ) :
    classSRG (stronglyConvexSubdiffClass.{u} μ) =
      ((↑) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty} := by
  rw [stronglyConvexSubdiffClass_eq_classShiftId hμ, classSRG_classShiftId,
    classSRG_convexSubdiffClass, ← classSRG_monotoneClass.{u}, ← stronglyMonotoneClass_zero.{u},
    ← classSRG_classShiftId, classShiftId_stronglyMonotoneClass.{u}, add_zero,
    classSRG_stronglyMonotoneClass.{u}]

/-- Finite SRG of `stronglyConvexSubdiffClass μ` for $\mu \ge 0$:
$\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{\mu, \infty}) = \{z \in \mathbb{C} \mid
\mu \le \mathrm{Re}\,z\}$. -/
theorem finiteClassSRG_stronglyConvexSubdiffClass {μ : ℝ} (hμ : 0 ≤ μ) :
    finiteClassSRG (stronglyConvexSubdiffClass.{u} μ) = {z : ℂ | μ ≤ z.re} := by
  ext z; simp [finiteClassSRG_def, classSRG_stronglyConvexSubdiffClass hμ]

/-- Exact Scaled Relative Graph of `smoothConvexSubdiffClass L` for $L \ge 0$:
$\mathcal{G}(\partial \mathcal{F}_{0, L}) = \mathrm{Disk}(L / 2, L / 2)$. -/
theorem classSRG_smoothConvexSubdiffClass {L : ℝ} (hL : 0 ≤ L) :
    classSRG (smoothConvexSubdiffClass.{u} L) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((L / 2 : ℝ) : ℂ) (L / 2) := by
  rcases hL.eq_or_lt with rfl | hpos
  · refine Set.Subset.antisymm ?_ ?_
    · have hsub := classSRG_mono (smoothConvexSubdiffClass_subset_lipschitzClass.{u} le_rfl)
      simpa [classSRG_lipschitzClass.{u} le_rfl] using hsub
    · simp only [zero_div, Complex.ofReal_zero, Metric.closedBall_zero, Set.image_singleton,
        Set.singleton_subset_iff]
      let f0 : E2.{u} → EReal := fun _ ↦ ((0 : ℝ) : EReal)
      have hf0_conv : Convex ℝ {p : E2.{u} × ℝ | f0 p.1 ≤ (p.2 : EReal)} := by
        convert (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := E2.{u}))).convex_epigraph
          using 1
        ext ⟨z, r⟩; simp [f0]
      have hf0 : VariationalAnalysis.InGamma0 f0 :=
        ⟨⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, lowerSemicontinuous_const, hf0_conv⟩
      have hf0_sm : VariationalAnalysis.IsStronglySmoothWith 0 f0 :=
        VariationalAnalysis.isStronglySmoothWith_zero_iff.mpr
          ⟨fun _ ↦ ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩, concaveOn_const 0 convex_univ⟩
      have h0_mem : ∀ z : E2.{u}, (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u}) f0 z := by
        intro z
        change (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u})
          (fun _ : E2.{u} ↦ ((0 : ℝ) : EReal)) z
        rw [TauCeti.mem_subdifferential_coe_iff]; simp
      refine mem_classSRG_iff.mpr
        ⟨HilbertOperator.of (TauCeti.subdifferential (innerₗ E2.{u}) f0), ⟨f0, hf0, hf0_sm, rfl⟩,
          coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, 0, 0, true, h0_mem _, h0_mem _, vec2_one_zero_ne_zero,
            (srgPoint_same_val _ _ _ true).symm⟩⟩
  · have hinv : 0 < L⁻¹ := inv_pos.mpr hpos
    rw [smoothConvexSubdiffClass_eq_classInv hpos, classSRG_classInv,
      classSRG_stronglyConvexSubdiffClass hinv.le, ← classSRG_stronglyMonotoneClass.{u},
      ← classSRG_classInv, ← cocoerciveClass_eq_classInv_stronglyMonotoneClass.{u},
      classSRG_cocoerciveClass.{u} hinv]
    have hrad : (2 * L⁻¹)⁻¹ = L / 2 := by field_simp [hpos.ne']
    rw [hrad]

/-- Finite SRG of `smoothConvexSubdiffClass L` for $L \ge 0$:
$\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{0, L}) = \mathrm{Disk}(L / 2, L / 2)$. -/
theorem finiteClassSRG_smoothConvexSubdiffClass {L : ℝ} (hL : 0 ≤ L) :
    finiteClassSRG (smoothConvexSubdiffClass.{u} L) =
      Metric.closedBall ((L / 2 : ℝ) : ℂ) (L / 2) := by
  ext z; simp [finiteClassSRG_def, classSRG_smoothConvexSubdiffClass hL]

/-- Algebraic inequality characterizing $\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{0, L})$
for $L \ge 0$: $z \in \mathrm{Disk}(L / 2, L / 2) \iff \|z\|^2 \le L\,\mathrm{Re}\,z$. -/
theorem mem_finiteClassSRG_smoothConvexSubdiffClass_iff {L : ℝ} (hL : 0 ≤ L)
    {z : ℂ} :
    z ∈ finiteClassSRG (smoothConvexSubdiffClass.{u} L) ↔ ‖z‖ ^ 2 ≤ L * z.re := by
  rw [finiteClassSRG_smoothConvexSubdiffClass hL, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ L / 2), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Exact Scaled Relative Graph of `stronglyConvexSmoothSubdiffClass μ L` for $0 \le \mu \le L$:
$\mathcal{G}(\partial \mathcal{F}_{\mu, L}) =
\mathrm{Disk}\!\left(\frac{\mu + L}{2}, \frac{L - \mu}{2}\right)$. -/
theorem classSRG_stronglyConvexSmoothSubdiffClass {μ L : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) :
    classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (((μ + L) / 2 : ℝ) : ℂ) ((L - μ) / 2) := by
  rw [stronglyConvexSmoothSubdiffClass_eq_classShiftId hμ L, classSRG_classShiftId,
    classSRG_smoothConvexSubdiffClass (sub_nonneg.mpr hμL)]
  ext ζ; induction ζ using OnePoint.rec with
  | infty => simp
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_eq_norm]
    have heq : w - (μ : ℂ) - (((L - μ) / 2 : ℝ) : ℂ) = w - (((μ + L) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]

/-- Finite SRG of `stronglyConvexSmoothSubdiffClass μ L` for $0 \le \mu \le L$:
$\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{\mu, L}) =
\mathrm{Disk}\!\left(\frac{\mu + L}{2}, \frac{L - \mu}{2}\right)$. -/
theorem finiteClassSRG_stronglyConvexSmoothSubdiffClass {μ L : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) :
    finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) =
      Metric.closedBall (((μ + L) / 2 : ℝ) : ℂ) ((L - μ) / 2) := by
  ext z; simp [finiteClassSRG_def, classSRG_stronglyConvexSmoothSubdiffClass hμ hμL]

/-- Algebraic inequality characterizing
$\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{\mu, L})$ for $0 \le \mu \le L$:
$z \in \mathrm{Disk}\!\left(\frac{\mu + L}{2}, \frac{L - \mu}{2}\right) \iff
\|z\|^2 + \mu L \le (\mu + L)\,\mathrm{Re}\,z$. -/
theorem mem_finiteClassSRG_stronglyConvexSmoothSubdiffClass_iff {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) {z : ℂ} :
    z ∈ finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ↔
      ‖z‖ ^ 2 + μ * L ≤ (μ + L) * z.re := by
  rw [finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ hμL, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hμL) zero_le_two),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-! ### 4. Symmetry of Linear Subdifferentials and Non-SRG-Fullness -/

/-- Every continuous linear operator $T : H \toL[\mathbb{R}] H$ whose graph coincides with the
subdifferential $\partial f$ of an extended-real functional $f : H \to \overline{\mathbb{R}}$ is
symmetric: $\langle T x, y \rangle = \langle x, T y \rangle$ for all $x, y \in H$. -/
theorem inner_apply_eq_of_ofFun_eq_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {f : H → EReal}
    (hTf : ofFun T = TauCeti.subdifferential (innerₗ H) f) (x y : H) :
    ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
  have hmem : ∀ z : H, T z ∈ TauCeti.subdifferential (innerₗ H) f z := fun z ↦ by
    rw [← hTf]; rfl
  have hlip : ∀ y₁ y₂ : H, ‖T y₁ - T y₂‖ ≤ ‖T‖ * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    rw [← map_sub]; exact T.le_opNorm (y₁ - y₂)
  obtain ⟨_, hgrad⟩ := VariationalAnalysis.hasLipschitzGrad_of_mem_subdifferential_lipschitz
    (norm_nonneg T) hmem hlip
  set φ : H → ℝ := fun z ↦ (f z).toReal
  have hquad : ∀ z : H, φ z = φ 0 + (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ := fun z ↦ by
    let ψ : ℝ → ℝ := fun t ↦ φ (t • z) - (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ * t ^ 2
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
      have ht_path : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
        simpa using (hasDerivAt_id t).smul_const z
      have hφ_t : HasDerivAt (fun s : ℝ ↦ φ (s • z)) ⟪T (t • z), z⟫_ℝ t := by
        have hcomp := (hgrad.hasFDerivAt (t • z)).comp_hasDerivAt t ht_path
        simpa [Function.comp_def, innerSL_apply_apply, real_inner_smul_left, map_smul] using hcomp
      have hq_t : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ * s ^ 2)
          (t * ⟪T z, z⟫_ℝ) t := by
        convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * ⟪T z, z⟫_ℝ)) using 1; ring
      have hd := hφ_t.sub hq_t
      rw [map_smul, real_inner_smul_left, sub_self] at hd
      exact hd
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hψ_deriv t).differentiableAt)
      (fun t ↦ (hψ_deriv t).deriv) 1 0
    simp only [ψ, one_smul, zero_smul] at hconst; linarith
  let γ : ℝ → ℝ := fun t ↦ φ (x + t • y)
  have hγ₁ : HasDerivAt γ ⟪T x, y⟫_ℝ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    have hcomp := (hgrad.hasFDerivAt (x + (0 : ℝ) • y)).comp_hasDerivAt (0 : ℝ) hpath
    simpa [γ, Function.comp_def, zero_smul, add_zero, innerSL_apply_apply] using hcomp
  have hγ_eq : γ = fun t ↦ (φ 0 + (1 / 2 : ℝ) * ⟪T x, x⟫_ℝ) +
      ((1 / 2 : ℝ) * (⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ)) * t + ((1 / 2 : ℝ) * ⟪T y, y⟫_ℝ) * t ^ 2 := by
    funext t; dsimp only [γ]; rw [hquad (x + t • y)]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hγ₂ : HasDerivAt γ ((1 / 2 : ℝ) * (⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ)) 0 := by
    rw [hγ_eq]
    have hd1 := (hasDerivAt_id (0 : ℝ)).const_mul ((1 / 2 : ℝ) * (⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ))
    have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * ⟪T y, y⟫_ℝ)
    have hsum := ((hasDerivAt_const (0 : ℝ) (φ 0 + (1 / 2 : ℝ) * ⟪T x, x⟫_ℝ)).add hd1).add hd2
    convert hsum using 1
    · ext t; simp [id_eq]
    · simp
  have heq := hγ₁.unique hγ₂
  linarith [real_inner_comm y (T y), real_inner_comm x (T y)]

private noncomputable def rotScaleCLM (z : ℂ) : E2.{u} →L[ℝ] E2.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ vec2 (z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1))
        (z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1))
      map_add' := fun x y ↦ by
        apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring
      map_smul' := fun c x ↦ by
        apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring }
    ‖z‖ fun x ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      change ‖vec2 (z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1))
        (z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1))‖ ^ 2 ≤ (‖z‖ * ‖x‖) ^ 2
      rw [mul_pow, norm_sq_vec2]
      have hx := norm_sq_vec2 (x.ofLp (ULift.up 0)) (x.ofLp (ULift.up 1))
      rw [← vec2_eq_of_any x] at hx
      have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
      rw [hx, hz]; exact le_of_eq (by ring)

private lemma norm_rotScaleCLM_sub (z : ℂ) (x y : E2.{u}) :
    ‖rotScaleCLM.{u} z x - rotScaleCLM.{u} z y‖ = ‖z‖ * ‖x - y‖ := by
  rw [← map_sub]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  change ‖vec2 (z.re * (x - y).ofLp (ULift.up 0) - z.im * (x - y).ofLp (ULift.up 1))
    (z.im * (x - y).ofLp (ULift.up 0) + z.re * (x - y).ofLp (ULift.up 1))‖ ^ 2 = (‖z‖ * ‖x - y‖) ^ 2
  rw [mul_pow, norm_sq_vec2]
  have hxy := norm_sq_vec2 ((x - y).ofLp (ULift.up 0)) ((x - y).ofLp (ULift.up 1))
  rw [← vec2_eq_of_any (x - y)] at hxy
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
  rw [hxy, hz]; ring

private lemma inner_rotScaleCLM_sub (z : ℂ) (x y : E2.{u}) :
    ⟪x - y, rotScaleCLM.{u} z x - rotScaleCLM.{u} z y⟫_ℝ = z.re * ‖x - y‖ ^ 2 := by
  rw [← map_sub]; set a : ℝ := (x - y).ofLp (ULift.up 0); set b : ℝ := (x - y).ofLp (ULift.up 1)
  have hxy_eq : x - y = vec2 a b := vec2_eq_of_any (x - y)
  have hxy_sq : ‖x - y‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [hxy_eq, norm_sq_vec2]
  have hr : rotScaleCLM.{u} z (x - y) = vec2 (z.re * a - z.im * b) (z.im * a + z.re * b) := rfl
  rw [hr, hxy_sq]; conv_lhs => rw [hxy_eq]
  rw [inner_vec2]; ring

private lemma srg_ofFun_rotScaleCLM (z : ℂ) :
    srg (ofFun (rotScaleCLM.{u} z)) =
      {((z : ℂ) : OnePoint ℂ), ((conj z : ℂ) : OnePoint ℂ)} := by
  have hp_mem : ∀ {x y : E2.{u}} (hxy : x ≠ y) (sgn : Bool),
      srgPoint (rotScaleCLM.{u} z x) (rotScaleCLM.{u} z y) x y sgn ∈ ({z, conj z} : Set ℂ) := by
    intro x y hxy sgn; let p := srgPoint (rotScaleCLM.{u} z x) (rotScaleCLM.{u} z y) x y sgn
    have hre : p.re = z.re := by
      dsimp only [p]; rw [srgPoint_re _ _ hxy, real_inner_comm, inner_rotScaleCLM_sub,
        mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)).ne']
    have hnorm : ‖p‖ = ‖z‖ := by
      dsimp only [p]; rw [norm_srgPoint, norm_rotScaleCLM_sub,
        mul_div_cancel_right₀ _ (norm_sub_pos_iff.mpr hxy).ne']
    have him_sq : p.im ^ 2 = z.im ^ 2 := by
      have hp : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq p
      have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z
      linarith [hp, hz, show ‖p‖ ^ 2 = ‖z‖ ^ 2 by rw [hnorm], show p.re ^ 2 = z.re ^ 2 by rw [hre]]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · exact Or.inl (Complex.ext hre him)
    · refine Or.inr ?_; change p = conj z; exact Complex.ext (by simp [hre]) (by simp [him])
  refine Set.Subset.antisymm ?_ ?_
  · intro ζ hζ; induction ζ using OnePoint.rec with
    | infty => exact absurd (isAtMostSingleValued_ofFun _) (infty_mem_srg_iff.mp hζ)
    | coe w =>
      obtain ⟨x, y, u, v, sgn, rfl, rfl, hxy, rfl⟩ := coe_mem_srg_iff.mp hζ
      rcases hp_mem hxy sgn with hw | hw
      · exact Or.inl (by simp [hw])
      · exact Or.inr (by simpa [Set.mem_singleton_iff, OnePoint.coe_eq_coe] using hw)
  · have hm := hp_mem (x := vec2.{u} 1 0) (y := 0) vec2_one_zero_ne_zero true
    have hc : conj (srgPoint (rotScaleCLM.{u} z (vec2 1 0)) (rotScaleCLM.{u} z 0)
        (vec2 1 0) 0 true) =
        srgPoint (rotScaleCLM.{u} z (vec2 1 0)) (rotScaleCLM.{u} z 0) (vec2 1 0) 0 false :=
      conj_srgPoint _ _ _ _ true
    have ht : ((srgPoint (rotScaleCLM.{u} z (vec2 1 0)) (rotScaleCLM.{u} z 0)
        (vec2 1 0) 0 true : ℂ) : OnePoint ℂ) ∈ srg (ofFun (rotScaleCLM.{u} z)) :=
      coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, _, _, true, rfl, rfl, vec2_one_zero_ne_zero, rfl⟩
    have hf : ((srgPoint (rotScaleCLM.{u} z (vec2 1 0)) (rotScaleCLM.{u} z 0)
        (vec2 1 0) 0 false : ℂ) : OnePoint ℂ) ∈ srg (ofFun (rotScaleCLM.{u} z)) :=
      coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, _, _, false, rfl, rfl, vec2_one_zero_ne_zero, rfl⟩
    rintro _ (rfl | rfl)
    · rcases hm with heq | heq
      · rwa [heq] at ht
      · rw [heq, Complex.conj_conj] at hc; rwa [← hc] at hf
    · rcases hm with heq | heq
      · rw [heq] at hc; rwa [← hc] at hf
      · rwa [heq] at ht

private lemma ofFun_rotScaleCLM_ne_subdifferential {z : ℂ} (hz : z.im ≠ 0)
    (f : E2.{u} → EReal) :
    ofFun (rotScaleCLM.{u} z) ≠ TauCeti.subdifferential (innerₗ E2.{u}) f := fun h ↦ by
  have hsym := inner_apply_eq_of_ofFun_eq_subdifferential h (vec2 1 0) (vec2 0 1)
  have h1 : rotScaleCLM.{u} z (vec2 1 0) = vec2 z.re z.im := by
    apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [rotScaleCLM, vec2]
  have h2 : rotScaleCLM.{u} z (vec2 0 1) = vec2 (-z.im) z.re := by
    apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [rotScaleCLM, vec2]
  rw [h1, h2, inner_vec2, inner_vec2] at hsym; exact hz (by linarith)

private lemma notMem_convexSubdiffClass_rotScaleCLM {z : ℂ} (hz : z.im ≠ 0) :
    HilbertOperator.of (ofFun (rotScaleCLM.{u} z)) ∉ convexSubdiffClass.{u} :=
  fun ⟨f, _, hA⟩ ↦ ofFun_rotScaleCLM_ne_subdifferential hz f hA

/-- Explicit continuous linear rotation witness on $\mathbb{R}^2$ (`E2`) whose SRG is
$\{i, -i\} \subseteq \mathcal{G}(\partial \mathcal{F}_{0, \infty})$ yet which belongs to
`monotoneClass` and not to `convexSubdiffClass`. -/
theorem exists_linear_srg_subset_notMem_convexSubdiffClass :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : H →L[ℝ] H),
      srg (ofFun T) = {((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} ∧
      srg (ofFun T) ⊆ classSRG convexSubdiffClass.{u} ∧
      HilbertOperator.of (ofFun T) ∈ monotoneClass.{u} ∧
      HilbertOperator.of (ofFun T) ∉ convexSubdiffClass.{u} := by
  refine ⟨E2.{u}, inferInstance, inferInstance, inferInstance, rotScaleCLM.{u} Complex.I, ?_, ?_,
    ?_, notMem_convexSubdiffClass_rotScaleCLM (by simp : Complex.I.im ≠ 0)⟩
  · simpa using srg_ofFun_rotScaleCLM.{u} Complex.I
  · rw [srg_ofFun_rotScaleCLM, classSRG_convexSubdiffClass]
    rintro _ (rfl | rfl) <;> exact Or.inl ⟨_, by simp, rfl⟩
  · refine (isSRGFull_monotoneClass _).mpr ?_
    rw [srg_hilbertOperator_of, srg_ofFun_rotScaleCLM, classSRG_monotoneClass]
    rintro _ (rfl | rfl) <;> exact Or.inl ⟨_, by simp, rfl⟩

/-- Explicit continuous linear shifted-rotation witness on $\mathbb{R}^2$ (`E2`) for
$0 \le \mu < L$ whose SRG lies on the boundary of
$\mathcal{G}(\partial \mathcal{F}_{\mu, L})$ yet which is not a subdifferential of any functional.
-/
theorem exists_linear_srg_subset_notMem_stronglyConvexSmoothSubdiffClass
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : H →L[ℝ] H),
      srg (ofFun T) ⊆ classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ∧
      HilbertOperator.of (ofFun T) ∈ stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} L⁻¹ ∧
      HilbertOperator.of (ofFun T) ∉ convexSubdiffClass.{u} := by
  let z : ℂ := (((μ + L) / 2 : ℝ) : ℂ) + (((L - μ) / 2 : ℝ) : ℂ) * Complex.I
  have hz_im : z.im = (L - μ) / 2 := by simp [z]
  have hz_im_ne : z.im ≠ 0 := by rw [hz_im]; linarith
  have hz_mem : z ∈ finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) := by
    rw [finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ hμL.le, Metric.mem_closedBall,
      dist_eq_norm]
    have hsub : z - (((μ + L) / 2 : ℝ) : ℂ) = (((L - μ) / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; ring
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hsrg_sub : srg (ofFun (rotScaleCLM.{u} z)) ⊆
      classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) := by
    rw [srg_ofFun_rotScaleCLM]; rintro _ (rfl | rfl)
    · exact hz_mem
    · exact conj_mem_finiteClassSRG_iff.mpr hz_mem
  have hL_pos : 0 < L := lt_of_le_of_lt hμ hμL
  refine ⟨E2.{u}, inferInstance, inferInstance, inferInstance, rotScaleCLM.{u} z, hsrg_sub, ?_,
    notMem_convexSubdiffClass_rotScaleCLM hz_im_ne⟩
  refine ((isSRGFull_inter (isSRGFull_stronglyMonotoneClass μ)
    (isSRGFull_cocoerciveClass (inv_pos.mpr hL_pos))) _).mpr ?_
  rw [srg_hilbertOperator_of]
  exact hsrg_sub.trans (classSRG_mono (stronglyConvexSmoothSubdiffClass_subset_inter hL_pos))

end TwoDimSubdiffModel

private lemma not_isSRGFull_of_subset_convexSubdiffClass {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : 𝒜 ⊆ convexSubdiffClass.{u}) : ¬ IsSRGFull 𝒜 := fun hfull ↦
  not_isSRGFull_maximalMonotoneClass.{u} <| isSRGFull_iff_forall_subset.mpr fun _ _ ↦ by
    obtain ⟨_, _, hsrg, hnot⟩ :=
      not_isMaximalMonotone_singleton_zero (H := EuclideanSpace ℝ (ULift.{u} (Fin 2)))
    exact (hnot (convexSubdiffClass_subset_maximalMonotone
      (h𝒜 (hfull.mem_of_srg_eq_empty hsrg)))).elim

/-- `convexSubdiffClass` ($\partial \mathcal{F}_{0, \infty}$) is NOT SRG-full. -/
theorem not_isSRGFull_convexSubdiffClass : ¬ IsSRGFull convexSubdiffClass.{u} :=
  not_isSRGFull_of_subset_convexSubdiffClass Set.Subset.rfl

/-- `stronglyConvexSubdiffClass μ` ($\partial \mathcal{F}_{\mu, \infty}$) is NOT SRG-full for any
$\mu \in \mathbb{R}$. -/
theorem not_isSRGFull_stronglyConvexSubdiffClass (μ : ℝ) :
    ¬ IsSRGFull (stronglyConvexSubdiffClass.{u} μ) :=
  not_isSRGFull_of_subset_convexSubdiffClass
    (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ)

/-- `smoothConvexSubdiffClass L` ($\partial \mathcal{F}_{0, L}$) is NOT SRG-full for any
$L \in \mathbb{R}$. -/
theorem not_isSRGFull_smoothConvexSubdiffClass (L : ℝ) :
    ¬ IsSRGFull (smoothConvexSubdiffClass.{u} L) :=
  not_isSRGFull_of_subset_convexSubdiffClass (smoothConvexSubdiffClass_subset_convexSubdiffClass L)

/-- `stronglyConvexSmoothSubdiffClass μ L` ($\partial \mathcal{F}_{\mu, L}$) is NOT SRG-full for
any $\mu, L \in \mathbb{R}$. -/
theorem not_isSRGFull_stronglyConvexSmoothSubdiffClass (μ L : ℝ) :
    ¬ IsSRGFull (stronglyConvexSmoothSubdiffClass.{u} μ L) :=
  not_isSRGFull_of_subset_convexSubdiffClass
    ((stronglyConvexSmoothSubdiffClass_eq_inter μ L).subset.trans
      (Set.inter_subset_left.trans (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ)))

/-! ### 5. Strict SRG Containment at Subdifferential Intersections -/

/-- Explicit witness $z = \mu + i \sqrt{\mu (L - \mu)}$ separating
$\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{\mu, L})$ from
$\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{\mu, \infty}) \cap
\mathcal{G}_{\mathrm{fin}}(\partial \mathcal{F}_{0, L})$ whenever $0 < \mu < L$. -/
theorem finiteClassSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) :
    finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊂
      finiteClassSRG (stronglyConvexSubdiffClass.{u} μ) ∩
        finiteClassSRG (smoothConvexSubdiffClass.{u} L) := by
  have hL : 0 < L := hμ.trans hμL
  rw [stronglyConvexSmoothSubdiffClass_eq_inter]
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_inter
    (fun _ hz ↦ classSRG_mono Set.inter_subset_left hz)
    (fun _ hz ↦ classSRG_mono Set.inter_subset_right hz), fun heq ↦ ?_⟩
  rw [← stronglyConvexSmoothSubdiffClass_eq_inter] at heq
  let z : ℂ := (μ : ℂ) + (Real.sqrt (μ * (L - μ)) : ℂ) * Complex.I
  have hz_re : z.re = μ := by simp [z]
  have hz_im : z.im = Real.sqrt (μ * (L - μ)) := by simp [z]
  have hprod_pos : 0 < μ * (L - μ) := mul_pos hμ (sub_pos.mpr hμL)
  have hz_nsq : ‖z‖ ^ 2 = μ * L := by
    have hid : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
    rw [hid, hz_re, hz_im, Real.sq_sqrt hprod_pos.le]; ring
  have hz_rhs : z ∈ finiteClassSRG (stronglyConvexSubdiffClass.{u} μ) ∩
      finiteClassSRG (smoothConvexSubdiffClass.{u} L) := by
    rw [Set.mem_inter_iff, finiteClassSRG_stronglyConvexSubdiffClass hμ.le,
      mem_finiteClassSRG_smoothConvexSubdiffClass_iff hL.le, Set.mem_ofPred_eq, hz_re, hz_nsq]
    exact ⟨le_rfl, by rw [mul_comm]⟩
  rw [← heq, mem_finiteClassSRG_stronglyConvexSmoothSubdiffClass_iff hμ.le hμL.le, hz_re,
    hz_nsq] at hz_rhs; nlinarith

/-- Strict containment of extended-complex SRGs for $0 < \mu < L$:
$\mathcal{G}(\partial \mathcal{F}_{\mu, L}) \subsetneq
\mathcal{G}(\partial \mathcal{F}_{\mu, \infty}) \cap \mathcal{G}(\partial \mathcal{F}_{0, L})$. -/
theorem classSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) :
    classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊂
      classSRG (stronglyConvexSubdiffClass.{u} μ) ∩
        classSRG (smoothConvexSubdiffClass.{u} L) := by
  have hss := finiteClassSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter.{u} hμ hμL
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hss.ne ?_⟩
  · rw [stronglyConvexSmoothSubdiffClass_eq_inter]
    exact Set.subset_inter (classSRG_mono Set.inter_subset_left)
      (classSRG_mono Set.inter_subset_right)
  · ext w
    simpa only [finiteClassSRG_def, OnePoint.mem_finitePart_iff, Set.mem_inter_iff] using
      Set.ext_iff.mp heq (w : OnePoint ℂ)

/-- Failure of SRG intersection commutativity without SRG-fullness ($0 < \mu < L$):
$\mathcal{G}(\partial \mathcal{F}_{\mu, \infty} \cap \partial \mathcal{F}_{0, L}) \subsetneq
\mathcal{G}(\partial \mathcal{F}_{\mu, \infty}) \cap \mathcal{G}(\partial \mathcal{F}_{0, L})$. -/
theorem classSRG_inter_subdiffClass_ssubset_inter_classSRG {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) :
    classSRG (stronglyConvexSubdiffClass.{u} μ ∩ smoothConvexSubdiffClass.{u} L) ⊂
      classSRG (stronglyConvexSubdiffClass.{u} μ) ∩
        classSRG (smoothConvexSubdiffClass.{u} L) := by
  rw [← stronglyConvexSmoothSubdiffClass_eq_inter]
  exact classSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter hμ hμL

/-- Sharpness of $\mu > 0$ in `classSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter`: at
$\mu = 0$, equality holds between $\mathcal{G}(\partial \mathcal{F}_{0, L})$ and
$\mathcal{G}(\partial \mathcal{F}_{0, \infty}) \cap \mathcal{G}(\partial \mathcal{F}_{0, L})$. -/
theorem classSRG_stronglyConvexSmoothSubdiffClass_zero_eq_inter (L : ℝ) :
    classSRG (stronglyConvexSmoothSubdiffClass.{u} 0 L) =
      classSRG (stronglyConvexSubdiffClass.{u} 0) ∩
        classSRG (smoothConvexSubdiffClass.{u} L) := by
  rw [stronglyConvexSmoothSubdiffClass_zero_left, stronglyConvexSubdiffClass_zero]
  exact (Set.inter_eq_right.mpr
    (classSRG_mono (smoothConvexSubdiffClass_subset_convexSubdiffClass L))).symm

/-! ### 6. Strict Class Hierarchy and Sharpness Witnesses -/

/-- For $\mu > 0$, `stronglyConvexSubdiffClass μ` is a strict subset of `convexSubdiffClass`. -/
theorem stronglyConvexSubdiffClass_ssubset_convexSubdiffClass {μ : ℝ}
    (hμ : 0 < μ) :
    stronglyConvexSubdiffClass.{u} μ ⊂ convexSubdiffClass.{u} := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨stronglyConvexSubdiffClass_subset_convexSubdiffClass μ, fun heq ↦ ?_⟩
  have hsrg := congrArg finiteClassSRG heq
  rw [finiteClassSRG_stronglyConvexSubdiffClass hμ.le, finiteClassSRG_convexSubdiffClass] at hsrg
  have h0 : (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.re} := by simp
  rw [← hsrg] at h0; simp [hμ.not_ge] at h0

/-- For $L \ge 0$, `smoothConvexSubdiffClass L` is a strict subset of `convexSubdiffClass`. -/
theorem smoothConvexSubdiffClass_ssubset_convexSubdiffClass {L : ℝ} (hL : 0 ≤ L) :
    smoothConvexSubdiffClass.{u} L ⊂ convexSubdiffClass.{u} := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨smoothConvexSubdiffClass_subset_convexSubdiffClass L, fun heq ↦ ?_⟩
  have hsrg := congrArg classSRG heq
  rw [classSRG_smoothConvexSubdiffClass hL, classSRG_convexSubdiffClass] at hsrg
  have hinf : (OnePoint.infty : OnePoint ℂ) ∈
      ((↑) '' {z : ℂ | 0 ≤ z.re}) ∪ {OnePoint.infty} := Or.inr rfl
  rw [← hsrg] at hinf; rcases hinf with ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz

/-- For $0 \le \mu \le L$, `stronglyConvexSmoothSubdiffClass μ L` is a strict subset of
`stronglyConvexSubdiffClass μ`. -/
theorem stronglyConvexSmoothSubdiffClass_ssubset_stronglyConvexSubdiffClass
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) :
    stronglyConvexSmoothSubdiffClass.{u} μ L ⊂ stronglyConvexSubdiffClass.{u} μ := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨(stronglyConvexSmoothSubdiffClass_eq_inter μ L).subset.trans Set.inter_subset_left,
      fun heq ↦ ?_⟩
  have hsrg := congrArg classSRG heq
  rw [classSRG_stronglyConvexSmoothSubdiffClass hμ hμL,
    classSRG_stronglyConvexSubdiffClass hμ] at hsrg
  have hinf : (OnePoint.infty : OnePoint ℂ) ∈
      ((↑) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty} := Or.inr rfl
  rw [← hsrg] at hinf; rcases hinf with ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz

/-- For $0 < \mu \le L$, `stronglyConvexSmoothSubdiffClass μ L` is a strict subset of
`smoothConvexSubdiffClass L`. -/
theorem stronglyConvexSmoothSubdiffClass_ssubset_smoothConvexSubdiffClass
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    stronglyConvexSmoothSubdiffClass.{u} μ L ⊂ smoothConvexSubdiffClass.{u} L := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨(stronglyConvexSmoothSubdiffClass_eq_inter μ L).subset.trans Set.inter_subset_right,
      fun heq ↦ ?_⟩
  have hsrg := congrArg finiteClassSRG heq
  rw [finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ.le hμL,
    finiteClassSRG_smoothConvexSubdiffClass (hμ.le.trans hμL)] at hsrg
  have h0 : (0 : ℂ) ∈ Metric.closedBall ((L / 2 : ℝ) : ℂ) (L / 2) := by
    rw [Metric.mem_closedBall, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  rw [← hsrg, Metric.mem_closedBall, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h0
  linarith

/-- `convexSubdiffClass` is a strict subset of `monotoneClass`:
$\partial \mathcal{F}_{0, \infty} \subsetneq \mathcal{M}$. -/
theorem convexSubdiffClass_ssubset_monotoneClass :
    convexSubdiffClass.{u} ⊂ monotoneClass.{u} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨convexSubdiffClass_subset_monotoneClass, fun heq ↦ ?_⟩
  obtain ⟨_, _, _, _, T, _, _, hmon, hnot⟩ := exists_linear_srg_subset_notMem_convexSubdiffClass.{u}
  exact hnot (heq ▸ hmon)

/-- For $\mu \ge 0$, `stronglyConvexSubdiffClass μ` is a strict subset of
`stronglyMonotoneClass μ`: $\partial \mathcal{F}_{\mu, \infty} \subsetneq \mathcal{M}_\mu$. -/
theorem stronglyConvexSubdiffClass_ssubset_stronglyMonotoneClass {μ : ℝ}
    (hμ : 0 ≤ μ) :
    stronglyConvexSubdiffClass.{u} μ ⊂ stronglyMonotoneClass.{u} μ := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨stronglyConvexSubdiffClass_subset_stronglyMonotoneClass μ, fun heq ↦ ?_⟩
  obtain ⟨_, _, _, _, T, _, hmem, hnot⟩ :=
    exists_linear_srg_subset_notMem_stronglyConvexSmoothSubdiffClass.{u} hμ (lt_add_one μ)
  exact hnot (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ (heq ▸ hmem.1))

/-- For $L > 0$, `smoothConvexSubdiffClass L` is a strict subset of `cocoerciveClass L⁻¹`:
$\partial \mathcal{F}_{0, L} \subsetneq \mathcal{C}_{1/L}$. -/
theorem smoothConvexSubdiffClass_ssubset_cocoerciveClass {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L ⊂ cocoerciveClass.{u} L⁻¹ := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨smoothConvexSubdiffClass_subset_cocoerciveClass hL, fun heq ↦ ?_⟩
  obtain ⟨_, _, _, _, T, _, hmem, hnot⟩ :=
    exists_linear_srg_subset_notMem_stronglyConvexSmoothSubdiffClass.{u} le_rfl hL
  exact hnot (smoothConvexSubdiffClass_subset_convexSubdiffClass L (heq ▸ hmem.2))

section DiagonalQuadraticWitness

private noncomputable def diagQuadFun (μ L : ℝ) (p : E2.{u}) : EReal :=
  ((((μ / 2) * (p.ofLp (ULift.up 0)) ^ 2 + (L / 2) * (p.ofLp (ULift.up 1)) ^ 2) : ℝ) : EReal)

private lemma convexOn_sq_coord (i : ULift.{u} (Fin 2)) :
    ConvexOn ℝ Set.univ (fun p : E2.{u} ↦ (p.ofLp i) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
  have hd : a * (x.ofLp i) ^ 2 + b * (y.ofLp i) ^ 2 - (a * x.ofLp i + b * y.ofLp i) ^ 2 =
      a * b * (x.ofLp i - y.ofLp i) ^ 2 := by
    linear_combination (a * (x.ofLp i) ^ 2 + b * (y.ofLp i) ^ 2) * hab.symm
  nlinarith [sq_nonneg (x.ofLp i - y.ofLp i), mul_nonneg ha hb]

/-- Concrete two-dimensional diagonal quadratic witness
$f_{\mu, L}(x_1, x_2) = \frac{\mu}{2} x_1^2 + \frac{L}{2} x_2^2$ ($0 \le \mu < L$) in
`stronglyConvexSmoothSubdiffClass μ L` with sharp strong-convexity modulus $\mu$, sharp smoothness
modulus $L$, and SRG realizing the extreme diameter and apex points $\mu$, $L$, and
$\frac{\mu + L}{2} + i \frac{L - \mu}{2}$ of
$\mathrm{Disk}\!\left(\frac{\mu + L}{2}, \frac{L - \mu}{2}\right)$. -/
theorem exists_mem_stronglyConvexSmoothSubdiffClass_sharp_moduli {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ < L) :
    ∃ A : HilbertOperator.{u},
      A ∈ stronglyConvexSmoothSubdiffClass.{u} μ L ∧
      (∀ μ' : ℝ, μ < μ' → A ∉ stronglyConvexSubdiffClass.{u} μ') ∧
      (∀ L' : ℝ, 0 ≤ L' → L' < L → A ∉ smoothConvexSubdiffClass.{u} L') ∧
      (μ : ℂ) ∈ finiteSRG A.op ∧
      (L : ℂ) ∈ finiteSRG A.op ∧
      ((((μ + L) / 2 : ℝ) : ℂ) + (((L - μ) / 2 : ℝ) : ℂ) * Complex.I) ∈ finiteSRG A.op := by
  let f := diagQuadFun.{u} μ L
  have hL : 0 ≤ L := hμ.trans hμL.le
  have hc0 := (convexOn_sq_coord.{u} (ULift.up 0)).smul (div_nonneg hμ zero_le_two)
  have hc1 := (convexOn_sq_coord.{u} (ULift.up 1)).smul (div_nonneg hL zero_le_two)
  have hf_conv : Convex ℝ {p : E2.{u} × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    convert (hc0.add hc1).convex_epigraph using 1
    ext ⟨p, r⟩
    simp only [f, diagQuadFun, Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Pi.add_apply, smul_eq_mul,
      Set.mem_univ, true_and]
  have hcont : Continuous (fun p : E2.{u} ↦
      (μ / 2) * (p.ofLp (ULift.up 0)) ^ 2 + (L / 2) * (p.ofLp (ULift.up 1)) ^ 2) :=
    (continuous_const.mul (((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).pow 2)).add
      (continuous_const.mul (((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).pow 2))
  have hf_gamma : VariationalAnalysis.InGamma0 f :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, hf_conv⟩
  have hnorm_coord : ∀ p : E2.{u}, ‖p‖ ^ 2 =
      (p.ofLp (ULift.up 0)) ^ 2 + (p.ofLp (ULift.up 1)) ^ 2 := fun p ↦ by
    have := norm_sq_vec2 (p.ofLp (ULift.up 0)) (p.ofLp (ULift.up 1))
    rwa [← vec2_eq_of_any p] at this
  have hf_sc : VariationalAnalysis.IsStronglyConvexWith μ f := by
    rw [VariationalAnalysis.isStronglyConvexWith_iff]
    convert ((convexOn_sq_coord.{u} (ULift.up 1)).smul
      (div_nonneg (sub_nonneg.mpr hμL.le) zero_le_two)).convex_epigraph using 1
    ext ⟨p, r⟩
    simp only [f, diagQuadFun, Set.mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      hnorm_coord p, Set.mem_univ, true_and, smul_eq_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hf_sm : VariationalAnalysis.IsStronglySmoothWith L f := by
    refine ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
    convert (convexOn_sq_coord.{u} (ULift.up 0)).smul
      (div_nonneg (sub_nonneg.mpr hμL.le) zero_le_two) using 1
    ext p; simp only [f, diagQuadFun, EReal.toReal_coe, hnorm_coord p, smul_eq_mul]; ring
  let D : E2.{u} → E2.{u} := fun p ↦
    vec2 (μ * p.ofLp (ULift.up 0)) (L * p.ofLp (ULift.up 1))
  have hD_mem : ∀ p : E2.{u}, D p ∈ TauCeti.subdifferential (innerₗ E2.{u}) f p := fun p ↦ by
    change D p ∈ TauCeti.subdifferential (innerₗ E2.{u}) (fun q : E2.{u} ↦
      (((μ / 2 * (q.ofLp (ULift.up 0)) ^ 2 +
        L / 2 * (q.ofLp (ULift.up 1)) ^ 2) : ℝ) : EReal)) p
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro q
    have hpq : q - p = vec2 (q.ofLp (ULift.up 0) - p.ofLp (ULift.up 0))
        (q.ofLp (ULift.up 1) - p.ofLp (ULift.up 1)) := by
      conv_lhs => rw [vec2_eq_of_any q, vec2_eq_of_any p]; rw [vec2_sub]
    rw [innerₗ_apply_apply, hpq, inner_vec2]
    have h0 : 0 ≤ (μ / 2) * (q.ofLp (ULift.up 0) - p.ofLp (ULift.up 0)) ^ 2 :=
      mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg _)
    have h1 : 0 ≤ (L / 2) * (q.ofLp (ULift.up 1) - p.ofLp (ULift.up 1)) ^ 2 :=
      mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg _)
    nlinarith
  let A : HilbertOperator.{u} := HilbertOperator.of (TauCeti.subdifferential (innerₗ E2.{u}) f)
  have hD0 : D 0 = 0 := by simp [D, vec2_zero]
  have h0_mem : (0 : E2.{u}) ∈ A.op 0 := by have h0 := hD_mem 0; rwa [hD0] at h0
  have hμ_srg : (μ : ℂ) ∈ finiteSRG A.op := by
    have hD10 : D (vec2 1 0) = vec2 μ 0 := by simp [D, vec2]
    let p := srgPoint (vec2.{u} μ 0) 0 (vec2 1 0) 0 true
    have hp_re : p.re = μ := by
      dsimp only [p]; rw [srgPoint_re _ _ vec2_one_zero_ne_zero, sub_zero, sub_zero,
        norm_vec2_one_zero, inner_vec2]; ring
    have hp_n : ‖p‖ ^ 2 = μ ^ 2 := by
      dsimp only [p]; rw [norm_srgPoint, div_pow, sub_zero, sub_zero, norm_vec2_one_zero,
        norm_sq_vec2]; ring
    have hp_eq : p = (μ : ℂ) := by
      have hid : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq p
      exact Complex.ext hp_re
        (sq_eq_zero_iff.mp (by linarith [show p.re ^ 2 = μ ^ 2 by rw [hp_re]]))
    exact coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, vec2 μ 0, 0, true, hD10 ▸ hD_mem _, h0_mem,
      vec2_one_zero_ne_zero, hp_eq.symm⟩
  have hL_srg : (L : ℂ) ∈ finiteSRG A.op := by
    have hne01 : vec2.{u} 0 1 ≠ 0 := fun h ↦ by
      have hn := congrArg (fun v : E2.{u} ↦ ‖v‖ ^ 2) h; norm_num [norm_sq_vec2] at hn
    have hn01 : ‖vec2.{u} 0 1‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec2]; ring)
    have hD01 : D (vec2 0 1) = vec2 0 L := by simp [D, vec2]
    let p := srgPoint (vec2.{u} 0 L) 0 (vec2 0 1) 0 true
    have hp_re : p.re = L := by
      dsimp only [p]; rw [srgPoint_re _ _ hne01, sub_zero, sub_zero, hn01, inner_vec2]; ring
    have hp_n : ‖p‖ ^ 2 = L ^ 2 := by
      dsimp only [p]; rw [norm_srgPoint, div_pow, sub_zero, sub_zero, hn01, norm_sq_vec2]; ring
    have hp_eq : p = (L : ℂ) := by
      have hid : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq p
      exact Complex.ext hp_re
        (sq_eq_zero_iff.mp (by linarith [show p.re ^ 2 = L ^ 2 by rw [hp_re]]))
    exact coe_mem_srg_iff.mpr ⟨vec2 0 1, 0, vec2 0 L, 0, true, hD01 ▸ hD_mem _, h0_mem,
      hne01, hp_eq.symm⟩
  have hapex_srg :
      ((((μ + L) / 2 : ℝ) : ℂ) + (((L - μ) / 2 : ℝ) : ℂ) * Complex.I) ∈ finiteSRG A.op := by
    have hne11 : vec2.{u} 1 1 ≠ 0 := fun h ↦ by
      have hn := congrArg (fun v : E2.{u} ↦ ‖v‖ ^ 2) h; norm_num [norm_sq_vec2] at hn
    have hsq11 : ‖vec2.{u} 1 1‖ ^ 2 = 2 := by rw [norm_sq_vec2]; norm_num
    have hD11 : D (vec2 1 1) = vec2 μ L := by simp [D, vec2]
    let p := srgPoint (vec2.{u} μ L) 0 (vec2 1 1) 0 true
    have hp_re : p.re = (μ + L) / 2 := by
      dsimp only [p]; rw [srgPoint_re _ _ hne11, sub_zero, sub_zero, hsq11, inner_vec2]; ring
    have hp_n : ‖p‖ ^ 2 = (μ ^ 2 + L ^ 2) / 2 := by
      dsimp only [p]; rw [norm_srgPoint, div_pow, sub_zero, sub_zero, hsq11, norm_sq_vec2]
    have hp_im_nn : 0 ≤ p.im := by
      dsimp only [p]; rw [srgPoint_im_true]
      exact mul_nonneg (by positivity) (sin_zeroedAngle_nonneg _ _)
    have hp_im_sq : p.im ^ 2 = ((L - μ) / 2) ^ 2 := by
      have hid : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq p
      linarith [hid, hp_n, show p.re ^ 2 = ((μ + L) / 2) ^ 2 by rw [hp_re]]
    have hp_im : p.im = (L - μ) / 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp_im_sq with him | him <;> linarith
    have hp_eq : p = ((((μ + L) / 2 : ℝ) : ℂ) + (((L - μ) / 2 : ℝ) : ℂ) * Complex.I) :=
      Complex.ext (by simp [hp_re]) (by simp [hp_im])
    exact coe_mem_srg_iff.mpr ⟨vec2 1 1, 0, vec2 μ L, 0, true, hD11 ▸ hD_mem _, h0_mem,
      hne11, hp_eq.symm⟩
  refine ⟨A, ⟨f, hf_gamma, hf_sc, hf_sm, rfl⟩, fun μ' hμ' hmem' ↦ ?_,
    fun L' hL'0 hL' hmem' ↦ ?_, hμ_srg, hL_srg, hapex_srg⟩
  · have hz : (μ : ℂ) ∈ finiteClassSRG (stronglyConvexSubdiffClass.{u} μ') :=
      srg_subset_classSRG hmem' hμ_srg
    rw [finiteClassSRG_stronglyConvexSubdiffClass (hμ.trans hμ'.le), Set.mem_ofPred_eq,
      Complex.ofReal_re] at hz; linarith
  · have hz : (L : ℂ) ∈ finiteClassSRG (smoothConvexSubdiffClass.{u} L') :=
      srg_subset_classSRG hmem' hL_srg
    rw [mem_finiteClassSRG_smoothConvexSubdiffClass_iff hL'0, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz; nlinarith [lt_of_le_of_lt hμ hμL]

end DiagonalQuadraticWitness

end MonotoneOperator
