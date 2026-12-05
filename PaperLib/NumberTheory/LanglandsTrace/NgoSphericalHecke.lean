module

public import PaperLib.NumberTheory.LanglandsTrace.NgoFundamentalLemma
public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.Topology.LocallyConstant.Basic

import PaperLib.Topology.BorsukUlam.SignCharacter
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spherical Hecke Algebras, Orbital Integral Linearity, and Anisotropic Torus Valuations

Under standard Lean axioms, harmonic-analysis and Galois-valuation infrastructure for smooth
affine group schemes
$\mathcal{G}$ over $\mathcal{O}_F$ ($F$ a nonarchimedean local field): bi-$K_G$-invariant
functions (`IsBiHyperspecialInvariant`), compactly supported spherical Hecke functions
(`IsSphericalHeckeFun`), local constancy and finite left-coset Haar integration, unconditional
left-Haar convolution (`sphericalHeckeConv`), equivalence with `groupTestConvolution` on
unimodular groups, the unital $\mathbb{C}$-algebra `SphericalHeckeAlgebra`, orbital integral
linearity, cocommutative / anisotropic torus evaluation, Frobenius-anisotropy
(`IsFrobAnisotropic`), valuation-kernel collapse, and concrete `[Nontrivial]` witnesses.

## Main declarations
- Spherical Hecke algebra: `IsBiHyperspecialInvariant`, `IsSphericalHeckeFun`,
  `IsBiHyperspecialInvariant.isLocallyConstant`, `integrable_of_isSphericalHeckeFun`,
  `sphericalHeckeConv`, `isSphericalHeckeFun_sphericalHeckeConv`,
  `sphericalHeckeConv_sphericalHeckeUnit_left`, `sphericalHeckeConv_sphericalHeckeUnit_right`,
  `sphericalHeckeConv_assoc`, `isInvInvariant_hyperspecialHaarMeasure_of_isMulRightInvariant`,
  `sphericalHeckeConv_eq_groupTestConvolution`, `isSphericalHeckeFun_groupTestConvolution`,
  `groupTestConvolution_sphericalHeckeUnit_left`, `groupTestConvolution_sphericalHeckeUnit_right`,
  `groupTestConvolution_assoc`, `SphericalHeckeAlgebra`.
- Orbital integrals: `orbitalIntegral_neg`, `orbitalIntegral_sub`, `orbitalIntegral_finset_sum`,
  `kappaOrbitalIntegral_add`, `kappaOrbitalIntegral_neg`, `kappaOrbitalIntegral_sub`,
  `kappaOrbitalIntegral_finset_sum`, `stableOrbitalIntegral_add`, `stableOrbitalIntegral_neg`,
  `stableOrbitalIntegral_sub`, `stableOrbitalIntegral_finset_sum`,
  `orbitalIntegral_eq_apply_of_isCocomm`, `stableOrbitalIntegral_eq_apply_of_isCocomm`,
  `stableOrbitalIntegral_eq_apply_one_of_isCocomm_of_hyperspecial_eq_top`.
- Anisotropic tori & witnesses: `IsFrobAnisotropic`,
  `fixedPoints_addSubgroup_eq_bot_iff_isFrobAnisotropic`,
  `mem_ker_of_frob_fixed_of_isFrobAnisotropic`, `nontrivial_sphericalHeckeAlgebra_splitTorusGm`,
  `exists_isSphericalHeckeFun_splitTorusGm`, `exists_not_isSphericalHeckeFun_splitTorusGm`,
  `exists_isFrobAnisotropic`, `exists_not_isFrobAnisotropic`.

## References
- P. Cartier, Proc. Sympos. Pure Math. 33 (1979), Part 1, 111–155.
- B. C. Ngô, Publ. Math. IHÉS 111 (2010), 1–169.
- R. E. Kottwitz, Math. Ann. 275 (1986), 365–399.
-/

@[expose] public section

open MeasureTheory TauCeti ValuativeRel WithConv
open scoped BigOperators ENNReal

namespace AutomorphicForm
universe u

/-! ### 1. Bi-Hyperspecial-Invariant Functions and `IsSphericalHeckeFun` -/

section BiHyperspecialInvariant
variable (F : Type u) [Field F] [ValuativeRel F]
variable (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])

/-- A function $f \colon G(F) \to \mathbb{C}$ is bi-$K_G$-invariant if $f(k_1 g k_2) = f(g)$ for
all $k_1, k_2 \in K_G = \mathcal{G}(\mathcal{O}_F)$ and $g \in G(F)$. -/
def IsBiHyperspecialInvariant (f : LocalPoints F G → ℂ) : Prop :=
  ∀ k₁ ∈ hyperspecialSubgroup F G, ∀ k₂ ∈ hyperspecialSubgroup F G,
    ∀ g : LocalPoints F G, f (k₁ * g * k₂) = f g

/-- Defining formula for `AutomorphicForm.IsBiHyperspecialInvariant`. -/
theorem isBiHyperspecialInvariant_def (f : LocalPoints F G → ℂ) :
    IsBiHyperspecialInvariant F G f =
      (∀ k₁ ∈ hyperspecialSubgroup F G, ∀ k₂ ∈ hyperspecialSubgroup F G,
        ∀ g : LocalPoints F G, f (k₁ * g * k₂) = f g) := rfl

/-- Characterization of bi-$K_G$-invariance `AutomorphicForm.IsBiHyperspecialInvariant`. -/
@[simp, grind =] lemma isBiHyperspecialInvariant_iff (f : LocalPoints F G → ℂ) :
    IsBiHyperspecialInvariant F G f ↔
      ∀ k₁ ∈ hyperspecialSubgroup F G, ∀ k₂ ∈ hyperspecialSubgroup F G,
        ∀ g : LocalPoints F G, f (k₁ * g * k₂) = f g := Iff.rfl

variable {F G}
/-- Left $K_G$-invariance from `IsBiHyperspecialInvariant`. -/
theorem IsBiHyperspecialInvariant.left_mul {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) {k : LocalPoints F G}
    (hk : k ∈ hyperspecialSubgroup F G) (g : LocalPoints F G) : f (k * g) = f g := by
  simpa only [mul_one] using hf k hk 1 (hyperspecialSubgroup F G).one_mem g

/-- Right $K_G$-invariance from `IsBiHyperspecialInvariant`. -/
theorem IsBiHyperspecialInvariant.right_mul {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) (g : LocalPoints F G) {k : LocalPoints F G}
    (hk : k ∈ hyperspecialSubgroup F G) : f (g * k) = f g := by
  simpa only [one_mul] using hf 1 (hyperspecialSubgroup F G).one_mem k hk g

/-- Zero is bi-$K_G$-invariant. -/
theorem IsBiHyperspecialInvariant.zero :
    IsBiHyperspecialInvariant F G (0 : LocalPoints F G → ℂ) := fun _ _ _ _ _ ↦ rfl

/-- Sum of bi-$K_G$-invariant functions is bi-$K_G$-invariant. -/
theorem IsBiHyperspecialInvariant.add {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsBiHyperspecialInvariant F G f₁) (h₂ : IsBiHyperspecialInvariant F G f₂) :
    IsBiHyperspecialInvariant F G (f₁ + f₂) := fun k₁ hk₁ k₂ hk₂ g ↦ by
  simp only [Pi.add_apply, h₁ k₁ hk₁ k₂ hk₂ g, h₂ k₁ hk₁ k₂ hk₂ g]

/-- Negation of a bi-$K_G$-invariant function is bi-$K_G$-invariant. -/
theorem IsBiHyperspecialInvariant.neg {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) : IsBiHyperspecialInvariant F G (-f) :=
  fun k₁ hk₁ k₂ hk₂ g ↦ by simp only [Pi.neg_apply, hf k₁ hk₁ k₂ hk₂ g]

/-- Difference of bi-$K_G$-invariant functions is bi-$K_G$-invariant. -/
theorem IsBiHyperspecialInvariant.sub {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsBiHyperspecialInvariant F G f₁) (h₂ : IsBiHyperspecialInvariant F G f₂) :
    IsBiHyperspecialInvariant F G (f₁ - f₂) := fun k₁ hk₁ k₂ hk₂ g ↦ by
  simp only [Pi.sub_apply, h₁ k₁ hk₁ k₂ hk₂ g, h₂ k₁ hk₁ k₂ hk₂ g]

/-- Scalar multiple of a bi-$K_G$-invariant function is bi-$K_G$-invariant. -/
theorem IsBiHyperspecialInvariant.smul {f : LocalPoints F G → ℂ}
    (c : ℂ) (hf : IsBiHyperspecialInvariant F G f) : IsBiHyperspecialInvariant F G (c • f) :=
  fun k₁ hk₁ k₂ hk₂ g ↦ by simp only [Pi.smul_apply, hf k₁ hk₁ k₂ hk₂ g]

/-- The spherical Hecke unit $\mathbf{1}_{K_G}$ is bi-$K_G$-invariant. -/
theorem IsBiHyperspecialInvariant.sphericalHeckeUnit :
    IsBiHyperspecialInvariant F G (sphericalHeckeUnit F G) := by
  intro k₁ hk₁ k₂ hk₂ g; let K := hyperspecialSubgroup F G
  by_cases hg : g ∈ K
  · rw [sphericalHeckeUnit_apply_of_mem F G (K.mul_mem (K.mul_mem hk₁ hg) hk₂),
      sphericalHeckeUnit_apply_of_mem F G hg]
  · have hnot : k₁ * g * k₂ ∉ K := fun hmem ↦ hg <|
      (show k₁⁻¹ * (k₁ * g * k₂) * k₂⁻¹ = g by group) ▸
        K.mul_mem (K.mul_mem (K.inv_mem hk₁) hmem) (K.inv_mem hk₂)
    rw [sphericalHeckeUnit_apply_of_notMem F G hnot, sphericalHeckeUnit_apply_of_notMem F G hg]

variable (F G) in
private noncomputable def leftCosetFiber
    (q : LocalPoints F G ⧸ hyperspecialSubgroup F G) : Set (LocalPoints F G) :=
  (QuotientGroup.mk : LocalPoints F G → LocalPoints F G ⧸ hyperspecialSubgroup F G) ⁻¹' {q}

private lemma leftCosetFiber_eq_preimage (q : LocalPoints F G ⧸ hyperspecialSubgroup F G) :
    leftCosetFiber F G q = (q.out⁻¹ * ·) ⁻¹' (hyperspecialSubgroup F G : Set _) :=
  Set.ext fun y ↦ by
    change QuotientGroup.mk y = q ↔ q.out⁻¹ * y ∈ hyperspecialSubgroup F G
    conv_lhs => rw [← Quotient.out_eq q]
    rw [QuotientGroup.eq]; let K := hyperspecialSubgroup F G
    exact ⟨fun h ↦ by simpa only [mul_inv_rev, inv_inv] using K.inv_mem h,
      fun h ↦ by simpa only [mul_inv_rev, inv_inv] using K.inv_mem h⟩

private lemma eq_finset_sum_indicator_of_right_mul {h : LocalPoints F G → ℂ}
    (hright : ∀ g : LocalPoints F G, ∀ k ∈ hyperspecialSubgroup F G, h (g * k) = h g)
    {S : Finset (LocalPoints F G ⧸ hyperspecialSubgroup F G)}
    (hcov : Function.support h ⊆ ⋃ q ∈ S, leftCosetFiber F G q) :
    h = fun y ↦ ∑ q ∈ S, Set.indicator (leftCosetFiber F G q) (fun _ ↦ h q.out) y := by
  funext y; let qy : LocalPoints F G ⧸ hyperspecialSubgroup F G := QuotientGroup.mk y
  by_cases hq : qy ∈ S
  · rw [Finset.sum_eq_single qy]
    · rw [Set.indicator_of_mem rfl]
      have hky : qy.out⁻¹ * y ∈ hyperspecialSubgroup F G :=
        (leftCosetFiber_eq_preimage qy).subset rfl
      simpa only [mul_inv_cancel_left] using hright qy.out (qy.out⁻¹ * y) hky
    · exact fun q _ hne ↦ Set.indicator_of_notMem (fun hm : qy = q ↦ hne hm.symm) _
    · exact fun hnot ↦ absurd hq hnot
  · have hy0 : h y = 0 := by
      by_contra hne; obtain ⟨q, hqS, hyq⟩ := Set.mem_iUnion₂.mp (hcov hne)
      exact hq ((show qy = q from hyq) ▸ hqS)
    rw [hy0]; exact (Finset.sum_eq_zero fun q hqS ↦
      Set.indicator_of_notMem (fun hm : qy = q ↦ hq (hm ▸ hqS)) _).symm
end BiHyperspecialInvariant

section SphericalHeckeBasic
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
variable (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])

/-- A function $f \colon G(F) \to \mathbb{C}$ lies in the spherical Hecke space if it is compactly
supported and bi-$K_G$-invariant. -/
def IsSphericalHeckeFun (f : LocalPoints F G → ℂ) : Prop :=
  HasCompactSupport f ∧ IsBiHyperspecialInvariant F G f

/-- Defining formula for `AutomorphicForm.IsSphericalHeckeFun`. -/
theorem isSphericalHeckeFun_def (f : LocalPoints F G → ℂ) :
    IsSphericalHeckeFun F G f = (HasCompactSupport f ∧ IsBiHyperspecialInvariant F G f) := rfl

/-- Characterization of `AutomorphicForm.IsSphericalHeckeFun`. -/
@[simp, grind =] lemma isSphericalHeckeFun_iff (f : LocalPoints F G → ℂ) :
    IsSphericalHeckeFun F G f ↔ HasCompactSupport f ∧ IsBiHyperspecialInvariant F G f := Iff.rfl

/-- Canonical spherical Hecke algebra $\mathcal{H}(G(F), K_G)$ of compactly supported,
bi-$K_G$-invariant functions $G(F) \to \mathbb{C}$ under left-Haar convolution with unit
$\mathbf{1}_{K_G}$. -/
@[ext]
structure SphericalHeckeAlgebra where
  /-- Underlying function $G(F) \to \mathbb{C}$. -/
  toFun : LocalPoints F G → ℂ
  /-- Compact support of the underlying function. -/
  hasCompactSupport' : HasCompactSupport toFun
  /-- Bi-$K_G$-invariance of the underlying function. -/
  isBiHyperspecialInvariant' : IsBiHyperspecialInvariant F G toFun

variable {F G}
/-- Zero satisfies `IsSphericalHeckeFun`. -/
theorem IsSphericalHeckeFun.zero : IsSphericalHeckeFun F G (0 : LocalPoints F G → ℂ) :=
  ⟨HasCompactSupport.zero, IsBiHyperspecialInvariant.zero⟩

/-- Sum of spherical Hecke functions satisfies `IsSphericalHeckeFun`. -/
theorem IsSphericalHeckeFun.add {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂) :
    IsSphericalHeckeFun F G (f₁ + f₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- Negation of a spherical Hecke function satisfies `IsSphericalHeckeFun`. -/
theorem IsSphericalHeckeFun.neg {f : LocalPoints F G → ℂ} (hf : IsSphericalHeckeFun F G f) :
    IsSphericalHeckeFun F G (-f) := ⟨hf.1.neg, hf.2.neg⟩

/-- Difference of spherical Hecke functions satisfies `IsSphericalHeckeFun`. -/
theorem IsSphericalHeckeFun.sub {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂) :
    IsSphericalHeckeFun F G (f₁ - f₂) := ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩

/-- Scalar multiple of a spherical Hecke function satisfies `IsSphericalHeckeFun`. -/
theorem IsSphericalHeckeFun.smul {f : LocalPoints F G → ℂ} (c : ℂ)
    (hf : IsSphericalHeckeFun F G f) : IsSphericalHeckeFun F G (c • f) :=
  ⟨hf.1.smul_left, hf.2.smul c⟩

/-- `FunLike` instance identifying `SphericalHeckeAlgebra` with functions $G(F) \to \mathbb{C}$. -/
instance instFunLikeSphericalHeckeAlgebra :
    FunLike (SphericalHeckeAlgebra F G) (LocalPoints F G) ℂ where
  coe := SphericalHeckeAlgebra.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `SphericalHeckeAlgebra` satisfies `IsSphericalHeckeFun`. -/
theorem SphericalHeckeAlgebra.isSphericalHeckeFun (f : SphericalHeckeAlgebra F G) :
    IsSphericalHeckeFun F G f := ⟨f.hasCompactSupport', f.isBiHyperspecialInvariant'⟩

/-- Zero element of `SphericalHeckeAlgebra`. -/
instance instZeroSphericalHeckeAlgebra : Zero (SphericalHeckeAlgebra F G) :=
  ⟨⟨0, HasCompactSupport.zero, IsBiHyperspecialInvariant.zero⟩⟩

/-- Pointwise addition on `SphericalHeckeAlgebra`. -/
instance instAddSphericalHeckeAlgebra : Add (SphericalHeckeAlgebra F G) :=
  ⟨fun f g ↦ ⟨f + g, (f.isSphericalHeckeFun.add g.isSphericalHeckeFun).1,
    (f.isSphericalHeckeFun.add g.isSphericalHeckeFun).2⟩⟩

/-- Pointwise negation on `SphericalHeckeAlgebra`. -/
instance instNegSphericalHeckeAlgebra : Neg (SphericalHeckeAlgebra F G) :=
  ⟨fun f ↦ ⟨-f, f.isSphericalHeckeFun.neg.1, f.isSphericalHeckeFun.neg.2⟩⟩

/-- Pointwise subtraction on `SphericalHeckeAlgebra`. -/
instance instSubSphericalHeckeAlgebra : Sub (SphericalHeckeAlgebra F G) :=
  ⟨fun f g ↦ ⟨f - g, (f.isSphericalHeckeFun.sub g.isSphericalHeckeFun).1,
    (f.isSphericalHeckeFun.sub g.isSphericalHeckeFun).2⟩⟩

/-- Complex scalar multiplication on `SphericalHeckeAlgebra`. -/
instance instSMulComplexSphericalHeckeAlgebra : SMul ℂ (SphericalHeckeAlgebra F G) :=
  ⟨fun c f ↦ ⟨c • (f : LocalPoints F G → ℂ), (f.isSphericalHeckeFun.smul c).1,
    (f.isSphericalHeckeFun.smul c).2⟩⟩

/-- Underlying function of `0 : SphericalHeckeAlgebra F G`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_zero :
    ((0 : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) = 0 := rfl

/-- Underlying function of a sum in `SphericalHeckeAlgebra F G`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_add (f g : SphericalHeckeAlgebra F G) :
    ((f + g : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) =
      (f : LocalPoints F G → ℂ) + (g : LocalPoints F G → ℂ) := rfl

/-- Underlying function of a negation in `SphericalHeckeAlgebra F G`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_neg (f : SphericalHeckeAlgebra F G) :
    ((-f : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) =
      -(f : LocalPoints F G → ℂ) := rfl

/-- Underlying function of a difference in `SphericalHeckeAlgebra F G`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_sub (f g : SphericalHeckeAlgebra F G) :
    ((f - g : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) =
      (f : LocalPoints F G → ℂ) - (g : LocalPoints F G → ℂ) := rfl

/-- Underlying function of a complex scalar multiple in `SphericalHeckeAlgebra F G`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_smul (c : ℂ) (f : SphericalHeckeAlgebra F G) :
    ((c • f : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) =
      c • (f : LocalPoints F G → ℂ) := rfl
end SphericalHeckeBasic

/-! ### 2. Local Constancy, Finite Left-Coset Integration, and Spherical Hecke Convolution -/

section LocalFieldHecke
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F]}

/-- Every bi-$K_G$-invariant function on $G(F)$ is locally constant, since $K_G$ is open. -/
theorem IsBiHyperspecialInvariant.isLocallyConstant {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro y
  have hopen := (Homeomorph.mulLeft y).isOpenMap _ (isOpen_hyperspecialSubgroup F G)
  filter_upwards [hopen.mem_nhds ⟨1, (hyperspecialSubgroup F G).one_mem, mul_one y⟩] with x hx
  rcases hx with ⟨k, hk, rfl⟩; exact hf.right_mul y hk

/-- Every bi-$K_G$-invariant function on $G(F)$ is continuous. -/
theorem IsBiHyperspecialInvariant.continuous {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) : Continuous f := hf.isLocallyConstant.continuous

/-- The spherical Hecke unit $\mathbf{1}_{K_G}$ satisfies `IsSphericalHeckeFun`. -/
theorem IsSphericalHeckeFun.sphericalHeckeUnit :
    IsSphericalHeckeFun F G (sphericalHeckeUnit F G) :=
  ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_hyperspecialSubgroup F G)
    fun g hg ↦ by by_contra hnot; exact hg (sphericalHeckeUnit_apply_of_notMem F G hnot),
    IsBiHyperspecialInvariant.sphericalHeckeUnit⟩

private lemma isOpen_leftCosetFiber (q : LocalPoints F G ⧸ hyperspecialSubgroup F G) :
    IsOpen (leftCosetFiber F G q) := by
  rw [leftCosetFiber_eq_preimage]
  exact (isOpen_hyperspecialSubgroup F G).preimage (continuous_const_mul _)

private lemma measure_leftCosetFiber (q : LocalPoints F G ⧸ hyperspecialSubgroup F G) :
    hyperspecialHaarMeasure F G (leftCosetFiber F G q) = 1 := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts F G)
  rw [leftCosetFiber_eq_preimage, measure_preimage_mul, hyperspecialHaarMeasure_apply_hyperspecial]

private lemma exists_finset_leftCosetFiber_cover {K : Set (LocalPoints F G)} (hK : IsCompact K) :
    ∃ S : Finset (LocalPoints F G ⧸ hyperspecialSubgroup F G),
      K ⊆ ⋃ q ∈ S, leftCosetFiber F G q :=
  hK.elim_finite_subcover (leftCosetFiber F G) isOpen_leftCosetFiber
    fun x _ ↦ Set.mem_iUnion.mpr ⟨QuotientGroup.mk x, rfl⟩

private lemma integral_indicator_hyperspecial_const (c : ℂ) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (hyperspecialHaarMeasure F G)
      (Set.indicator (hyperspecialSubgroup F G : Set (LocalPoints F G)) (fun _ ↦ c)) = c := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  rw [integral_indicator_const _ (isOpen_hyperspecialSubgroup F G).measurableSet, measureReal_def,
    hyperspecialHaarMeasure_apply_hyperspecial, ENNReal.toReal_one, one_smul]

private lemma integral_mul_sphericalHeckeUnit_const {h : LocalPoints F G → ℂ} {c : ℂ}
    (hh : ∀ y ∈ hyperspecialSubgroup F G, h y = c) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (hyperspecialHaarMeasure F G)
      (fun y ↦ h y * sphericalHeckeUnit F G y) = c := by
  rw [show (fun y ↦ h y * sphericalHeckeUnit F G y) =
      Set.indicator (hyperspecialSubgroup F G : Set (LocalPoints F G)) (fun _ ↦ c) from
    funext fun y ↦ by
      by_cases hy : y ∈ hyperspecialSubgroup F G
      · rw [sphericalHeckeUnit_apply_of_mem F G hy, mul_one, hh y hy, Set.indicator_of_mem hy]
      · rw [sphericalHeckeUnit_apply_of_notMem F G hy, mul_zero, Set.indicator_of_notMem hy]]
  exact integral_indicator_hyperspecial_const c

private lemma integrable_and_integral_eq_sum_of_right_mul {h : LocalPoints F G → ℂ}
    (hright : ∀ g : LocalPoints F G, ∀ k ∈ hyperspecialSubgroup F G, h (g * k) = h g)
    {S : Finset (LocalPoints F G ⧸ hyperspecialSubgroup F G)}
    (hcov : Function.support h ⊆ ⋃ q ∈ S, leftCosetFiber F G q) :
    Integrable[borel _] h (hyperspecialHaarMeasure F G) ∧
      @MeasureTheory.integral _ ℂ _ _ (borel _) (hyperspecialHaarMeasure F G) h =
        ∑ q ∈ S, h q.out := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have hsum := eq_finset_sum_indicator_of_right_mul hright hcov
  have hterm : ∀ q ∈ S, Integrable (Set.indicator (leftCosetFiber F G q) (fun _ ↦ h q.out))
      (hyperspecialHaarMeasure F G) := fun q _ ↦
    (integrableOn_const
      (by rw [measure_leftCosetFiber]; exact ENNReal.one_ne_top)).integrable_indicator
      (isOpen_leftCosetFiber q).measurableSet
  refine ⟨by rw [hsum]; exact integrable_finsetSum S hterm, ?_⟩
  conv_lhs => rw [hsum]
  rw [integral_finsetSum S hterm]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [integral_indicator_const _ (isOpen_leftCosetFiber q).measurableSet, measureReal_def,
      measure_leftCosetFiber, ENNReal.toReal_one, one_smul]

/-- Every spherical Hecke function is integrable against `hyperspecialHaarMeasure`. -/
theorem integrable_of_isSphericalHeckeFun {f : LocalPoints F G → ℂ}
    (hf : IsSphericalHeckeFun F G f) :
    Integrable[borel _] f (hyperspecialHaarMeasure F G) := by
  obtain ⟨S, hS⟩ := exists_finset_leftCosetFiber_cover hf.1
  exact (integrable_and_integral_eq_sum_of_right_mul (fun g k hk ↦ hf.2.right_mul g hk)
    ((subset_tsupport f).trans hS)).1

variable (F G)
/-- Left-Haar convolution $(f_1 * f_2)(g) = \int_{G(F)} f_1(y)\,f_2(y^{-1} g)\,\mathrm{d}\mu_G(y)$
with respect to `hyperspecialHaarMeasure`. -/
noncomputable def sphericalHeckeConv (f₁ f₂ : LocalPoints F G → ℂ)
    (g : LocalPoints F G) : ℂ :=
  @MeasureTheory.integral _ ℂ _ _ (borel _) (hyperspecialHaarMeasure F G)
    (fun y ↦ f₁ y * f₂ (y⁻¹ * g))

/-- Defining integral formula for `AutomorphicForm.sphericalHeckeConv`. -/
theorem sphericalHeckeConv_def (f₁ f₂ : LocalPoints F G → ℂ) :
    sphericalHeckeConv F G f₁ f₂ = fun g ↦
      @MeasureTheory.integral _ ℂ _ _ (borel _) (hyperspecialHaarMeasure F G)
        (fun y ↦ f₁ y * f₂ (y⁻¹ * g)) := rfl

/-- Evaluation of left-Haar convolution `AutomorphicForm.sphericalHeckeConv` at $g \in G(F)$. -/
@[simp, grind =] lemma sphericalHeckeConv_apply (f₁ f₂ : LocalPoints F G → ℂ)
    (g : LocalPoints F G) :
    sphericalHeckeConv F G f₁ f₂ g =
      @MeasureTheory.integral _ ℂ _ _ (borel _) (hyperspecialHaarMeasure F G)
        (fun y ↦ f₁ y * f₂ (y⁻¹ * g)) := rfl

/-- Left annihilation $0 * f_2 = 0$ for `AutomorphicForm.sphericalHeckeConv`. -/
@[simp] lemma sphericalHeckeConv_zero_left (f₂ : LocalPoints F G → ℂ) :
    sphericalHeckeConv F G 0 f₂ = 0 := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _; ext g; simp [sphericalHeckeConv_apply]

/-- Right annihilation $f_1 * 0 = 0$ for `AutomorphicForm.sphericalHeckeConv`. -/
@[simp] lemma sphericalHeckeConv_zero_right (f₁ : LocalPoints F G → ℂ) :
    sphericalHeckeConv F G f₁ 0 = 0 := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _; ext g; simp [sphericalHeckeConv_apply]

variable {F G}
private lemma integrable_and_sphericalHeckeConv_eq_sum {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsBiHyperspecialInvariant F G f₁) (h₂ : IsBiHyperspecialInvariant F G f₂)
    {S : Finset (LocalPoints F G ⧸ hyperspecialSubgroup F G)}
    (hcov : Function.support f₁ ⊆ ⋃ q ∈ S, leftCosetFiber F G q) (g : LocalPoints F G) :
    Integrable[borel _] (fun y ↦ f₁ y * f₂ (y⁻¹ * g)) (hyperspecialHaarMeasure F G) ∧
      sphericalHeckeConv F G f₁ f₂ g = ∑ q ∈ S, f₁ q.out * f₂ (q.out⁻¹ * g) :=
  integrable_and_integral_eq_sum_of_right_mul (fun y k hk ↦ by
    rw [h₁.right_mul y hk, mul_inv_rev, mul_assoc,
      h₂.left_mul ((hyperspecialSubgroup F G).inv_mem hk)])
    (fun y hy ↦ hcov fun h0 ↦ hy (by simp [h0]))

/-- Convolution of two spherical Hecke functions is again a spherical Hecke function. -/
theorem isSphericalHeckeFun_sphericalHeckeConv {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂) :
    IsSphericalHeckeFun F G (sphericalHeckeConv F G f₁ f₂) := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts F G)
  refine ⟨HasCompactSupport.of_support_subset_isCompact (h₁.1.mul h₂.1) fun g hg ↦ ?_, ?_⟩
  · by_contra hnot; apply hg; rw [sphericalHeckeConv_apply,
      show (fun y ↦ f₁ y * f₂ (y⁻¹ * g)) = fun _ ↦ 0 from funext fun y ↦ by
        by_cases hy : y ∈ tsupport f₁
        · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦
            hnot ⟨y, hy, y⁻¹ * g, hm, mul_inv_cancel_left y g⟩), mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul], integral_zero]
  · intro k₁ hk₁ k₂ hk₂ g
    rw [sphericalHeckeConv_apply, sphericalHeckeConv_apply,
      ← integral_mul_left_eq_self (μ := hyperspecialHaarMeasure F G)
        (fun y ↦ f₁ y * f₂ (y⁻¹ * (k₁ * g * k₂))) k₁]
    congr 1; funext y
    rw [h₁.2.left_mul hk₁ y,
      show (k₁ * y)⁻¹ * (k₁ * g * k₂) = y⁻¹ * g * k₂ by group,
      h₂.2.right_mul (y⁻¹ * g) hk₂]

/-- Left unit law $\mathbf{1}_{K_G} * f = f$ for bi-$K_G$-invariant functions. -/
theorem sphericalHeckeConv_sphericalHeckeUnit_left {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) :
    sphericalHeckeConv F G (sphericalHeckeUnit F G) f = f := by
  ext g; rw [sphericalHeckeConv_apply, show (fun y ↦ sphericalHeckeUnit F G y * f (y⁻¹ * g)) =
    fun y ↦ f (y⁻¹ * g) * sphericalHeckeUnit F G y from funext fun _ ↦ mul_comm _ _]
  exact integral_mul_sphericalHeckeUnit_const fun y hy ↦
    hf.left_mul ((hyperspecialSubgroup F G).inv_mem hy) g

/-- Right unit law $f * \mathbf{1}_{K_G} = f$ for bi-$K_G$-invariant functions. -/
theorem sphericalHeckeConv_sphericalHeckeUnit_right {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) :
    sphericalHeckeConv F G f (sphericalHeckeUnit F G) = f := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts F G)
  ext g; rw [sphericalHeckeConv_apply, ← integral_mul_left_eq_self
    (μ := hyperspecialHaarMeasure F G) (fun y ↦ f y * sphericalHeckeUnit F G (y⁻¹ * g)) g,
    show (fun x ↦ f (g * x) * sphericalHeckeUnit F G ((g * x)⁻¹ * g)) =
      fun x ↦ f (g * x) * sphericalHeckeUnit F G x from funext fun x ↦ by
        rw [show (g * x)⁻¹ * g = x⁻¹ by group]
        by_cases hx : x ∈ hyperspecialSubgroup F G
        · rw [sphericalHeckeUnit_apply_of_mem F G ((hyperspecialSubgroup F G).inv_mem hx),
            sphericalHeckeUnit_apply_of_mem F G hx]
        · rw [sphericalHeckeUnit_apply_of_notMem F G
              (fun hm ↦ hx (by simpa using (hyperspecialSubgroup F G).inv_mem hm)),
            sphericalHeckeUnit_apply_of_notMem F G hx]]
  exact integral_mul_sphericalHeckeUnit_const fun x hx ↦ hf.right_mul g hx

/-- Left distributivity of `sphericalHeckeConv` on spherical Hecke functions. -/
theorem sphericalHeckeConv_add_left {f₁ f₂ f₃ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂)
    (h₃ : IsBiHyperspecialInvariant F G f₃) :
    sphericalHeckeConv F G (f₁ + f₂) f₃ =
      sphericalHeckeConv F G f₁ f₃ + sphericalHeckeConv F G f₂ f₃ := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  obtain ⟨S₁, hS₁⟩ := exists_finset_leftCosetFiber_cover h₁.1
  obtain ⟨S₂, hS₂⟩ := exists_finset_leftCosetFiber_cover h₂.1
  ext g; simp only [Pi.add_apply, sphericalHeckeConv_apply, add_mul]
  exact integral_add
    (integrable_and_sphericalHeckeConv_eq_sum h₁.2 h₃ ((subset_tsupport f₁).trans hS₁) g).1
    (integrable_and_sphericalHeckeConv_eq_sum h₂.2 h₃ ((subset_tsupport f₂).trans hS₂) g).1

/-- Right distributivity of `sphericalHeckeConv` on spherical Hecke functions. -/
theorem sphericalHeckeConv_add_right {f₁ f₂ f₃ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsBiHyperspecialInvariant F G f₂)
    (h₃ : IsBiHyperspecialInvariant F G f₃) :
    sphericalHeckeConv F G f₁ (f₂ + f₃) =
      sphericalHeckeConv F G f₁ f₂ + sphericalHeckeConv F G f₁ f₃ := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  obtain ⟨S₁, hS₁⟩ := exists_finset_leftCosetFiber_cover h₁.1
  ext g; simp only [Pi.add_apply, sphericalHeckeConv_apply, mul_add]
  exact integral_add
    (integrable_and_sphericalHeckeConv_eq_sum h₁.2 h₂ ((subset_tsupport f₁).trans hS₁) g).1
    (integrable_and_sphericalHeckeConv_eq_sum h₁.2 h₃ ((subset_tsupport f₁).trans hS₁) g).1

/-- Left scalar compatibility of `sphericalHeckeConv`. -/
theorem sphericalHeckeConv_smul_left (c : ℂ) (f₁ f₂ : LocalPoints F G → ℂ) :
    sphericalHeckeConv F G (c • f₁) f₂ = c • sphericalHeckeConv F G f₁ f₂ := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  ext g; simp only [Pi.smul_apply, sphericalHeckeConv_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Right scalar compatibility of `sphericalHeckeConv`. -/
theorem sphericalHeckeConv_smul_right (c : ℂ) (f₁ f₂ : LocalPoints F G → ℂ) :
    sphericalHeckeConv F G f₁ (c • f₂) = c • sphericalHeckeConv F G f₁ f₂ := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  ext g; simp only [Pi.smul_apply, sphericalHeckeConv_apply, smul_eq_mul]
  rw [show (fun y ↦ f₁ y * (c * f₂ (y⁻¹ * g))) =
      fun y ↦ c * (f₁ y * f₂ (y⁻¹ * g)) from funext fun y ↦ by ring]
  exact integral_const_mul c _

/-- Associativity $(f_1 * f_2) * f_3 = f_1 * (f_2 * f_3)$ of `sphericalHeckeConv`. -/
theorem sphericalHeckeConv_assoc {f₁ f₂ f₃ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂)
    (h₃ : IsSphericalHeckeFun F G f₃) :
    sphericalHeckeConv F G (sphericalHeckeConv F G f₁ f₂) f₃ =
      sphericalHeckeConv F G f₁ (sphericalHeckeConv F G f₂ f₃) := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts F G)
  obtain ⟨S₁, hS₁⟩ := exists_finset_leftCosetFiber_cover h₁.1
  obtain ⟨S₂, hS₂⟩ := exists_finset_leftCosetFiber_cover h₂.1
  have hcov₁ := (subset_tsupport f₁).trans hS₁
  have hcov₂ := (subset_tsupport f₂).trans hS₂
  have h₂₃ := isSphericalHeckeFun_sphericalHeckeConv h₂ h₃
  ext g
  rw [(integrable_and_sphericalHeckeConv_eq_sum h₁.2 h₂₃.2 hcov₁ g).2,
    sphericalHeckeConv_apply,
    show (fun y ↦ sphericalHeckeConv F G f₁ f₂ y * f₃ (y⁻¹ * g)) =
      fun y ↦ ∑ q ∈ S₁, f₁ q.out * (f₂ (q.out⁻¹ * y) * f₃ (y⁻¹ * g)) from
        funext fun y ↦ by
          rw [(integrable_and_sphericalHeckeConv_eq_sum h₁.2 h₂.2 hcov₁ y).2, Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ ↦ by ring,
    integral_finsetSum S₁ fun q _ ↦ by
      have hc := (integrable_and_sphericalHeckeConv_eq_sum h₂.2 h₃.2 hcov₂
        (q.out⁻¹ * g)).1.comp_mul_left q.out⁻¹
      exact (by convert hc using 1; funext y; congr 2; group :
        Integrable (fun y ↦ f₂ (q.out⁻¹ * y) * f₃ (y⁻¹ * g))
          (hyperspecialHaarMeasure F G)).const_mul (f₁ q.out)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul]; congr 1
  rw [← integral_mul_left_eq_self (μ := hyperspecialHaarMeasure F G)
    (fun y ↦ f₂ (q.out⁻¹ * y) * f₃ (y⁻¹ * g)) q.out, sphericalHeckeConv_apply]
  congr 1; funext z; rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

open scoped Pointwise in
/-- Unimodularity criterion: right-invariance of `hyperspecialHaarMeasure` implies
inversion-invariance. -/
theorem isInvInvariant_hyperspecialHaarMeasure_of_isMulRightInvariant
    [hR : @Measure.IsMulRightInvariant (LocalPoints F G) (borel _) _
      (hyperspecialHaarMeasure F G)] :
    @Measure.IsInvInvariant (LocalPoints F G) (borel _) _ (hyperspecialHaarMeasure F G) := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts F G)
  have _ : Measure.Regular (hyperspecialHaarMeasure F G) :=
    Measure.regular_haarMeasure (K₀ := hyperspecialPositiveCompacts F G)
  have _ : Measure.IsMulLeftInvariant (hyperspecialHaarMeasure F G).inv := ⟨fun g ↦ by
    rw [Measure.inv_def, Measure.map_map (continuous_const_mul g).measurable
      continuous_inv.measurable,
      show ((g * ·) ∘ Inv.inv) = (Inv.inv ∘ (· * g⁻¹) : LocalPoints F G → _) from
        funext fun x ↦ by simp only [Function.comp_apply, mul_inv_rev, inv_inv],
      ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      map_mul_right_eq_self (hyperspecialHaarMeasure F G) g⁻¹]⟩
  have hsmul := Measure.isMulLeftInvariant_eq_smul_of_regular
    (hyperspecialHaarMeasure F G).inv (hyperspecialHaarMeasure F G)
  have hK' := congrArg (fun ν : Measure (LocalPoints F G) ↦
    ν (hyperspecialSubgroup F G : Set (LocalPoints F G))) hsmul
  have hK : (hyperspecialHaarMeasure F G).inv (hyperspecialSubgroup F G : Set _) = 1 := by
    rw [Measure.inv_apply, show (hyperspecialSubgroup F G : Set (LocalPoints F G))⁻¹ =
        hyperspecialSubgroup F G from Set.ext fun x ↦ (hyperspecialSubgroup F G).inv_mem_iff,
      hyperspecialHaarMeasure_apply_hyperspecial]
  rw [hK, FunLike.coe_smul, Pi.smul_apply, hyperspecialHaarMeasure_apply_hyperspecial,
    ENNReal.smul_def, smul_eq_mul, mul_one] at hK'
  exact ⟨by rw [hsmul, ENNReal.coe_eq_one.mp hK'.symm, one_smul]⟩

/-- Whenever `hyperspecialHaarMeasure` is inversion-invariant, `sphericalHeckeConv` agrees with
`groupTestConvolution`. -/
theorem sphericalHeckeConv_eq_groupTestConvolution
    [hI : @Measure.IsInvInvariant (LocalPoints F G) (borel _) _ (hyperspecialHaarMeasure F G)]
    (f₁ f₂ : LocalPoints F G → ℂ) :
    sphericalHeckeConv F G f₁ f₂ =
      @groupTestConvolution (LocalPoints F G) _ (borel _)
        (hyperspecialHaarMeasure F G) f₁ f₂ := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure _
  ext g; rw [sphericalHeckeConv_apply, groupTestConvolution_apply,
    ← integral_div_left_eq_self (fun y ↦ f₁ y * f₂ (y⁻¹ * g))
      (hyperspecialHaarMeasure F G) g]
  congr 1; funext y; rw [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Right unit law for `groupTestConvolution` on bi-$K_G$-invariant functions (unconditional). -/
theorem groupTestConvolution_sphericalHeckeUnit_right {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) :
    @groupTestConvolution (LocalPoints F G) _ (borel _) (hyperspecialHaarMeasure F G)
      f (sphericalHeckeUnit F G) = f := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  ext g; rw [groupTestConvolution_apply]
  exact integral_mul_sphericalHeckeUnit_const fun y hy ↦
    hf.right_mul g ((hyperspecialSubgroup F G).inv_mem hy)

section UnimodularGroupTestConvolution
variable [hR : @Measure.IsMulRightInvariant (LocalPoints F G) (borel _) _
  (hyperspecialHaarMeasure F G)]

/-- On a unimodular group scheme, `groupTestConvolution` preserves `IsSphericalHeckeFun`. -/
theorem isSphericalHeckeFun_groupTestConvolution {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂) :
    IsSphericalHeckeFun F G
      (@groupTestConvolution (LocalPoints F G) _ (borel _) (hyperspecialHaarMeasure F G)
        f₁ f₂) := by
  have _ := isInvInvariant_hyperspecialHaarMeasure_of_isMulRightInvariant (F := F) (G := G)
  rw [← sphericalHeckeConv_eq_groupTestConvolution]
  exact isSphericalHeckeFun_sphericalHeckeConv h₁ h₂

/-- Left unit law for `groupTestConvolution` on unimodular group schemes. -/
theorem groupTestConvolution_sphericalHeckeUnit_left {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) :
    @groupTestConvolution (LocalPoints F G) _ (borel _) (hyperspecialHaarMeasure F G)
      (sphericalHeckeUnit F G) f = f := by
  have _ := isInvInvariant_hyperspecialHaarMeasure_of_isMulRightInvariant (F := F) (G := G)
  rw [← sphericalHeckeConv_eq_groupTestConvolution]
  exact sphericalHeckeConv_sphericalHeckeUnit_left hf

/-- Associativity of `groupTestConvolution` on spherical Hecke functions (unimodular case). -/
theorem groupTestConvolution_assoc {f₁ f₂ f₃ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂)
    (h₃ : IsSphericalHeckeFun F G f₃) :
    @groupTestConvolution (LocalPoints F G) _ (borel _) (hyperspecialHaarMeasure F G)
        (@groupTestConvolution (LocalPoints F G) _ (borel _)
          (hyperspecialHaarMeasure F G) f₁ f₂) f₃ =
      @groupTestConvolution (LocalPoints F G) _ (borel _) (hyperspecialHaarMeasure F G) f₁
        (@groupTestConvolution (LocalPoints F G) _ (borel _) (hyperspecialHaarMeasure F G)
          f₂ f₃) := by
  have _ := isInvInvariant_hyperspecialHaarMeasure_of_isMulRightInvariant (F := F) (G := G)
  simp only [← sphericalHeckeConv_eq_groupTestConvolution]
  exact sphericalHeckeConv_assoc h₁ h₂ h₃
end UnimodularGroupTestConvolution

/-! ### 3. Ring and $\mathbb{C}$-Algebra Structure on `SphericalHeckeAlgebra F G` -/

/-- Multiplicative identity $\mathbf{1}_{K_G}$ of `SphericalHeckeAlgebra`. -/
noncomputable instance instOneSphericalHeckeAlgebra : One (SphericalHeckeAlgebra F G) :=
  ⟨⟨sphericalHeckeUnit F G, IsSphericalHeckeFun.sphericalHeckeUnit.1,
    IsSphericalHeckeFun.sphericalHeckeUnit.2⟩⟩

/-- Convolution multiplication on `SphericalHeckeAlgebra`. -/
noncomputable instance instMulSphericalHeckeAlgebra : Mul (SphericalHeckeAlgebra F G) :=
  ⟨fun f g ↦ ⟨sphericalHeckeConv F G f g,
    (isSphericalHeckeFun_sphericalHeckeConv f.isSphericalHeckeFun g.isSphericalHeckeFun).1,
    (isSphericalHeckeFun_sphericalHeckeConv f.isSphericalHeckeFun g.isSphericalHeckeFun).2⟩⟩

/-- Underlying function of `1 : SphericalHeckeAlgebra F G`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_one :
    ((1 : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) = sphericalHeckeUnit F G := rfl

/-- Underlying function of a convolution product in `SphericalHeckeAlgebra F G`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_mul (f g : SphericalHeckeAlgebra F G) :
    ((f * g : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) =
      sphericalHeckeConv F G f g := rfl

/-- On a unimodular group scheme, multiplication in `SphericalHeckeAlgebra` agrees with
`groupTestConvolution`. -/
theorem SphericalHeckeAlgebra.coe_mul_eq_groupTestConvolution
    [hR : @Measure.IsMulRightInvariant (LocalPoints F G) (borel _) _
      (hyperspecialHaarMeasure F G)] (f g : SphericalHeckeAlgebra F G) :
    ((f * g : SphericalHeckeAlgebra F G) : LocalPoints F G → ℂ) =
      @groupTestConvolution (LocalPoints F G) _ (borel _) (hyperspecialHaarMeasure F G) f g := by
  have _ := isInvInvariant_hyperspecialHaarMeasure_of_isMulRightInvariant (F := F) (G := G)
  exact sphericalHeckeConv_eq_groupTestConvolution f g

/-- Unital associative ring structure on `SphericalHeckeAlgebra` under left-Haar convolution. -/
noncomputable instance instRingSphericalHeckeAlgebra : Ring (SphericalHeckeAlgebra F G) where
  add_assoc f g h := DFunLike.ext' (add_assoc (f : LocalPoints F G → ℂ) g h)
  zero_add f := DFunLike.ext' (zero_add (f : LocalPoints F G → ℂ))
  add_zero f := DFunLike.ext' (add_zero (f : LocalPoints F G → ℂ))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := DFunLike.ext' (neg_add_cancel (f : LocalPoints F G → ℂ))
  add_comm f g := DFunLike.ext' (add_comm (f : LocalPoints F G → ℂ) g)
  sub_eq_add_neg f g := DFunLike.ext' (sub_eq_add_neg (f : LocalPoints F G → ℂ) g)
  left_distrib f g h := DFunLike.ext' <|
    sphericalHeckeConv_add_right f.isSphericalHeckeFun g.isBiHyperspecialInvariant'
      h.isBiHyperspecialInvariant'
  right_distrib f g h := DFunLike.ext' <|
    sphericalHeckeConv_add_left f.isSphericalHeckeFun g.isSphericalHeckeFun
      h.isBiHyperspecialInvariant'
  zero_mul f := DFunLike.ext' (sphericalHeckeConv_zero_left F G f)
  mul_zero f := DFunLike.ext' (sphericalHeckeConv_zero_right F G f)
  mul_assoc f g h := DFunLike.ext' <|
    sphericalHeckeConv_assoc f.isSphericalHeckeFun g.isSphericalHeckeFun h.isSphericalHeckeFun
  one_mul f := DFunLike.ext' (sphericalHeckeConv_sphericalHeckeUnit_left f.isSphericalHeckeFun.2)
  mul_one f := DFunLike.ext' (sphericalHeckeConv_sphericalHeckeUnit_right f.isSphericalHeckeFun.2)

/-- Complex vector space structure on `SphericalHeckeAlgebra`. -/
noncomputable instance instModuleComplexSphericalHeckeAlgebra :
    Module ℂ (SphericalHeckeAlgebra F G) where
  one_smul f := DFunLike.ext' (one_smul ℂ (f : LocalPoints F G → ℂ))
  mul_smul a b f := DFunLike.ext' (mul_smul a b (f : LocalPoints F G → ℂ))
  smul_zero a := DFunLike.ext' (smul_zero a)
  smul_add a f g := DFunLike.ext' (smul_add a (f : LocalPoints F G → ℂ) g)
  add_smul a b f := DFunLike.ext' (add_smul a b (f : LocalPoints F G → ℂ))
  zero_smul f := DFunLike.ext' (zero_smul ℂ (f : LocalPoints F G → ℂ))

/-- Canonical $\mathbb{C}$-algebra structure on `SphericalHeckeAlgebra` ($c \mapsto c \cdot 1$). -/
noncomputable instance instAlgebraComplexSphericalHeckeAlgebra :
    Algebra ℂ (SphericalHeckeAlgebra F G) :=
  Algebra.ofModule (fun c f g ↦ DFunLike.ext' (sphericalHeckeConv_smul_left c f g))
    (fun c f g ↦ DFunLike.ext' (sphericalHeckeConv_smul_right c f g))

/-- Underlying function of `algebraMap ℂ (SphericalHeckeAlgebra F G) c`. -/
@[simp] lemma SphericalHeckeAlgebra.coe_algebraMap (c : ℂ) :
    ((algebraMap ℂ (SphericalHeckeAlgebra F G) c : SphericalHeckeAlgebra F G) :
      LocalPoints F G → ℂ) = c • sphericalHeckeUnit F G := by
  rw [Algebra.algebraMap_eq_smul_one, SphericalHeckeAlgebra.coe_smul, SphericalHeckeAlgebra.coe_one]

/-- Every spherical Hecke algebra is nontrivial since $\mathbf{1}_{K_G}(1) = 1 \ne 0$. -/
instance instNontrivialSphericalHeckeAlgebra : Nontrivial (SphericalHeckeAlgebra F G) :=
  ⟨⟨1, 0, fun h ↦
    one_ne_zero (α := ℂ) (by simpa [sphericalHeckeUnit_one] using DFunLike.congr_fun h 1)⟩⟩
end LocalFieldHecke

/-! ### 4. Orbital Integral Linearity and Cocommutative / Anisotropic Torus Evaluation -/

section OrbitalIntegralLinearity
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
variable (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])

/-- Negation linearity $O_\gamma(-f, \mu) = -O_\gamma(f, \mu)$ of rational orbital integrals. -/
theorem orbitalIntegral_neg (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasure F G γ) : orbitalIntegral F G γ (-f) μ = -orbitalIntegral F G γ f μ := by
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  simpa only [orbitalIntegral_def, Pi.neg_apply] using
    integral_neg (fun q ↦ f (conjOrbEval F G γ q)) (μ := μ)

/-- Subtraction linearity of rational orbital integrals on integrable test functions. -/
theorem orbitalIntegral_sub (γ : LocalPoints F G) {f₁ f₂ : LocalPoints F G → ℂ}
    {μ : OrbitMeasure F G γ}
    (h₁ : Integrable[borel _] (fun q ↦ f₁ (conjOrbEval F G γ q)) μ)
    (h₂ : Integrable[borel _] (fun q ↦ f₂ (conjOrbEval F G γ q)) μ) :
    orbitalIntegral F G γ (f₁ - f₂) μ =
      orbitalIntegral F G γ f₁ μ - orbitalIntegral F G γ f₂ μ :=
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  integral_sub h₁ h₂

/-- Finite-sum linearity of rational orbital integrals on integrable families. -/
theorem orbitalIntegral_finset_sum {ι : Type*} (s : Finset ι) (γ : LocalPoints F G)
    (f : ι → LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ)
    (hf : ∀ i ∈ s, Integrable[borel _] (fun q ↦ f i (conjOrbEval F G γ q)) μ) :
    orbitalIntegral F G γ (∑ i ∈ s, f i) μ =
      ∑ i ∈ s, orbitalIntegral F G γ (f i) μ := by
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  rw [orbitalIntegral_def, show (fun q ↦ (∑ i ∈ s, f i) (conjOrbEval F G γ q)) =
      fun q ↦ ∑ i ∈ s, f i (conjOrbEval F G γ q) from
    funext fun q ↦ Finset.sum_apply (conjOrbEval F G γ q) s f, integral_finsetSum s hf]; rfl

/-- Negation linearity $O_\gamma^\kappa(-f, \mu) = -O_\gamma^\kappa(f, \mu)$. -/
theorem kappaOrbitalIntegral_neg (γ : LocalPoints F G) (κ : StableConjClassQuot F G γ → ℂ)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ) :
    kappaOrbitalIntegral F G γ κ (-f) μ = -kappaOrbitalIntegral F G γ κ f μ := by
  simp only [kappaOrbitalIntegral_def, orbitalIntegral_neg, mul_neg, tsum_neg]

/-- Additivity of $\kappa$-orbital integrals on integrable, summable test functions. -/
theorem kappaOrbitalIntegral_add (γ : LocalPoints F G) (κ : StableConjClassQuot F G γ → ℂ)
    {f₁ f₂ : LocalPoints F G → ℂ} {μ : OrbitMeasureFamily F G γ}
    (h₁ : ∀ c, Integrable[borel _]
      (fun q ↦ f₁ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (h₂ : ∀ c, Integrable[borel _]
      (fun q ↦ f₂ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (hs₁ : Summable fun c ↦ κ c * orbitalIntegral F G (stableConjRep F G γ c) f₁ (μ c))
    (hs₂ : Summable fun c ↦ κ c * orbitalIntegral F G (stableConjRep F G γ c) f₂ (μ c)) :
    kappaOrbitalIntegral F G γ κ (f₁ + f₂) μ =
      kappaOrbitalIntegral F G γ κ f₁ μ + kappaOrbitalIntegral F G γ κ f₂ μ := by
  rw [kappaOrbitalIntegral_def, kappaOrbitalIntegral_def, kappaOrbitalIntegral_def,
    ← hs₁.tsum_add hs₂]
  congr 1; funext c; rw [orbitalIntegral_add F G _ (h₁ c) (h₂ c), mul_add]

/-- Subtraction linearity of $\kappa$-orbital integrals on integrable, summable test functions. -/
theorem kappaOrbitalIntegral_sub (γ : LocalPoints F G) (κ : StableConjClassQuot F G γ → ℂ)
    {f₁ f₂ : LocalPoints F G → ℂ} {μ : OrbitMeasureFamily F G γ}
    (h₁ : ∀ c, Integrable[borel _]
      (fun q ↦ f₁ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (h₂ : ∀ c, Integrable[borel _]
      (fun q ↦ f₂ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (hs₁ : Summable fun c ↦ κ c * orbitalIntegral F G (stableConjRep F G γ c) f₁ (μ c))
    (hs₂ : Summable fun c ↦ κ c * orbitalIntegral F G (stableConjRep F G γ c) f₂ (μ c)) :
    kappaOrbitalIntegral F G γ κ (f₁ - f₂) μ =
      kappaOrbitalIntegral F G γ κ f₁ μ - kappaOrbitalIntegral F G γ κ f₂ μ := by
  rw [kappaOrbitalIntegral_def, kappaOrbitalIntegral_def, kappaOrbitalIntegral_def,
    ← hs₁.tsum_sub hs₂]
  congr 1; funext c; rw [orbitalIntegral_sub F G _ (h₁ c) (h₂ c), mul_sub]

/-- Finite-sum linearity of $\kappa$-orbital integrals on integrable, summable families. -/
theorem kappaOrbitalIntegral_finset_sum {ι : Type*} (s : Finset ι) (γ : LocalPoints F G)
    (κ : StableConjClassQuot F G γ → ℂ) (f : ι → LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ)
    (hf : ∀ i ∈ s, ∀ c,
      Integrable[borel _] (fun q ↦ f i (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (hsum : ∀ i ∈ s,
      Summable fun c ↦ κ c * orbitalIntegral F G (stableConjRep F G γ c) (f i) (μ c)) :
    kappaOrbitalIntegral F G γ κ (∑ i ∈ s, f i) μ =
      ∑ i ∈ s, kappaOrbitalIntegral F G γ κ (f i) μ := by
  rw [kappaOrbitalIntegral_def,
    show (fun c ↦ κ c * orbitalIntegral F G (stableConjRep F G γ c) (∑ i ∈ s, f i) (μ c)) =
      fun c ↦ ∑ i ∈ s, κ c * orbitalIntegral F G (stableConjRep F G γ c) (f i) (μ c) from
    funext fun c ↦ by
      rw [orbitalIntegral_finset_sum F G s _ f (μ c) (fun i hi ↦ hf i hi c), Finset.mul_sum],
    Summable.tsum_finsetSum hsum]; rfl

/-- Negation linearity $SO_\gamma(-f, \mu) = -SO_\gamma(f, \mu)$ of stable orbital integrals. -/
theorem stableOrbitalIntegral_neg (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) :
    stableOrbitalIntegral F G γ (-f) μ = -stableOrbitalIntegral F G γ f μ :=
  kappaOrbitalIntegral_neg F G γ (fun _ ↦ 1) f μ

/-- Additivity of stable orbital integrals on integrable, summable test functions. -/
theorem stableOrbitalIntegral_add (γ : LocalPoints F G) {f₁ f₂ : LocalPoints F G → ℂ}
    {μ : OrbitMeasureFamily F G γ}
    (h₁ : ∀ c, Integrable[borel _]
      (fun q ↦ f₁ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (h₂ : ∀ c, Integrable[borel _]
      (fun q ↦ f₂ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (hs₁ : Summable fun c ↦ orbitalIntegral F G (stableConjRep F G γ c) f₁ (μ c))
    (hs₂ : Summable fun c ↦ orbitalIntegral F G (stableConjRep F G γ c) f₂ (μ c)) :
    stableOrbitalIntegral F G γ (f₁ + f₂) μ =
      stableOrbitalIntegral F G γ f₁ μ + stableOrbitalIntegral F G γ f₂ μ :=
  kappaOrbitalIntegral_add F G γ (fun _ ↦ 1) h₁ h₂
    (by simpa only [one_mul] using hs₁) (by simpa only [one_mul] using hs₂)

/-- Subtraction linearity of stable orbital integrals on integrable, summable test functions. -/
theorem stableOrbitalIntegral_sub (γ : LocalPoints F G) {f₁ f₂ : LocalPoints F G → ℂ}
    {μ : OrbitMeasureFamily F G γ}
    (h₁ : ∀ c, Integrable[borel _]
      (fun q ↦ f₁ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (h₂ : ∀ c, Integrable[borel _]
      (fun q ↦ f₂ (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (hs₁ : Summable fun c ↦ orbitalIntegral F G (stableConjRep F G γ c) f₁ (μ c))
    (hs₂ : Summable fun c ↦ orbitalIntegral F G (stableConjRep F G γ c) f₂ (μ c)) :
    stableOrbitalIntegral F G γ (f₁ - f₂) μ =
      stableOrbitalIntegral F G γ f₁ μ - stableOrbitalIntegral F G γ f₂ μ :=
  kappaOrbitalIntegral_sub F G γ (fun _ ↦ 1) h₁ h₂
    (by simpa only [one_mul] using hs₁) (by simpa only [one_mul] using hs₂)

/-- Finite-sum linearity of stable orbital integrals on integrable, summable families. -/
theorem stableOrbitalIntegral_finset_sum {ι : Type*} (s : Finset ι) (γ : LocalPoints F G)
    (f : ι → LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ)
    (hf : ∀ i ∈ s, ∀ c,
      Integrable[borel _] (fun q ↦ f i (conjOrbEval F G (stableConjRep F G γ c) q)) (μ c))
    (hsum : ∀ i ∈ s,
      Summable fun c ↦ orbitalIntegral F G (stableConjRep F G γ c) (f i) (μ c)) :
    stableOrbitalIntegral F G γ (∑ i ∈ s, f i) μ =
      ∑ i ∈ s, stableOrbitalIntegral F G γ (f i) μ :=
  kappaOrbitalIntegral_finset_sum F G s γ (fun _ ↦ 1) f μ hf
    (fun i hi ↦ by simpa only [one_mul] using hsum i hi)

/-- On a cocommutative affine group scheme, any normalized rational orbital integral evaluates
$O_\gamma(f, \mu) = f(\gamma)$ for every $f \colon G(F) \to \mathbb{C}$. -/
theorem orbitalIntegral_eq_apply_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ : LocalPoints F G) (f : LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ)
    (hμ : μ Set.univ = 1) : orbitalIntegral F G γ f μ = f γ := by
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  have hconst : ∀ q, conjOrbEval F G γ q = γ := fun q ↦ Quotient.inductionOn q fun g ↦ by
    rw [conjOrbEval_mk, mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [orbitalIntegral_def]; simp_rw [hconst]
  rw [integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]

/-- On a cocommutative affine group scheme, any normalized stable orbital integral evaluates
$SO_\gamma(f, \mu) = f(\gamma)$ for every $f \colon G(F) \to \mathbb{C}$. -/
theorem stableOrbitalIntegral_eq_apply_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ : LocalPoints F G) (f : LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ)
    (hμ : μ (stableConjBasepoint F G γ) Set.univ = 1) :
    stableOrbitalIntegral F G γ f μ = f γ := by
  let _ := subsingleton_stableConjClassQuot_of_isCocomm F G γ
  rw [stableOrbitalIntegral_eq_orbitalIntegral_of_subsingleton,
    orbitalIntegral_eq_apply_of_isCocomm F G _ f _ hμ, stableConjRep_basepoint]

/-- On a cocommutative group scheme with $K_G = G(F)$ (e.g. an anisotropic unramified torus), the
normalized stable orbital integral of $f \in \mathcal{H}(G(F), K_G)$ equals $f(1)$. -/
theorem stableOrbitalIntegral_eq_apply_one_of_isCocomm_of_hyperspecial_eq_top
    [Coalgebra.IsCocomm 𝒪[F] G.obj] (htop : hyperspecialSubgroup F G = ⊤)
    (γ : LocalPoints F G) (f : SphericalHeckeAlgebra F G) (μ : OrbitMeasureFamily F G γ)
    (hμ : μ (stableConjBasepoint F G γ) Set.univ = 1) :
    stableOrbitalIntegral F G γ f μ = f 1 := by
  rw [stableOrbitalIntegral_eq_apply_of_isCocomm F G γ f μ hμ]
  simpa only [mul_one] using f.isSphericalHeckeFun.2.left_mul (htop ▸ Subgroup.mem_top γ) 1
end OrbitalIntegralLinearity

/-! ### 5. Anisotropic Torus Valuation Exactness and Concrete `[Nontrivial]` Witnesses -/

section AnisotropicTorusValuation
/-- A $\Gamma_{\mathrm{ur}}$-module $X_*(T)$ is Frobenius-anisotropic if
$X_*(T)^{\mathrm{Frob}} = \{0\}$. -/
def IsFrobAnisotropic {Γur : Type*} [Group Γur] (frob : Γur) (XStarT : Type*)
    [AddCommGroup XStarT] [DistribMulAction Γur XStarT] : Prop :=
  ∀ x : XStarT, frob • x = x → x = 0

/-- Defining formula for `AutomorphicForm.IsFrobAnisotropic`. -/
theorem isFrobAnisotropic_def {Γur : Type*} [Group Γur] (frob : Γur) (XStarT : Type*)
    [AddCommGroup XStarT] [DistribMulAction Γur XStarT] :
    IsFrobAnisotropic frob XStarT = (∀ x : XStarT, frob • x = x → x = 0) := rfl

/-- Characterization of `AutomorphicForm.IsFrobAnisotropic`. -/
@[simp, grind =] lemma isFrobAnisotropic_iff {Γur : Type*} [Group Γur] (frob : Γur)
    (XStarT : Type*) [AddCommGroup XStarT] [DistribMulAction Γur XStarT] :
    IsFrobAnisotropic frob XStarT ↔ ∀ x : XStarT, frob • x = x → x = 0 := Iff.rfl

/-- When Frobenius invariance implies $\Gamma_{\mathrm{ur}}$-invariance on $X_*(T)$,
$X_*(T)^{\Gamma_{\mathrm{ur}}} = \{0\}$ iff $X_*(T)$ is Frobenius-anisotropic. -/
theorem fixedPoints_addSubgroup_eq_bot_iff_isFrobAnisotropic {Γur XStarT : Type*} [Group Γur]
    [AddCommGroup XStarT] [DistribMulAction Γur XStarT] {frob : Γur}
    (hgen : ∀ x : XStarT, frob • x = x → ∀ σ : Γur, σ • x = x) :
    FixedPoints.addSubgroup Γur XStarT = ⊥ ↔ IsFrobAnisotropic frob XStarT := by
  rw [AddSubgroup.eq_bot_iff_forall, isFrobAnisotropic_iff]
  exact ⟨fun h x hx ↦ h x (hgen x hx), fun h x hx ↦ h x (hx frob)⟩

/-- Valuation kernel collapse: for a $\mathrm{Frob}$-equivariant homomorphism
$\mathrm{val} \colon T(F^{\mathrm{ur}}) \to X_*(T)$ with $X_*(T)$ Frobenius-anisotropic, every
$\mathrm{Frob}$-fixed point lies in $\ker(\mathrm{val})$ (so $T(F) \subseteq K_T$). -/
theorem mem_ker_of_frob_fixed_of_isFrobAnisotropic {Γur TUr XStarT : Type*} [Group Γur]
    [Group TUr] [MulAction Γur TUr] [AddCommGroup XStarT] [DistribMulAction Γur XStarT]
    {frob : Γur} (val : TUr →* Multiplicative XStarT)
    (hequiv : ∀ t : TUr,
      Multiplicative.toAdd (val (frob • t)) = frob • Multiplicative.toAdd (val t))
    (haniso : IsFrobAnisotropic frob XStarT) {t : TUr} (ht : frob • t = t) : t ∈ val.ker := by
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff, toAdd_one]
  exact haniso _ (by rw [← hequiv t, ht])
end AnisotropicTorusValuation

section ConcreteWitnesses
/-- Local primality fact for $p = 3$ used in $3$-adic spherical Hecke witnesses. -/
local instance factPrimeThreeHecke : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Nonvanishing $1 \ne 0$ in $\mathcal{H}(\mathbb{G}_m(\mathbb{Q}_3), \mathbb{Z}_3^\times)$. -/
theorem one_ne_zero_sphericalHeckeAlgebra_splitTorusGm :
    (1 : SphericalHeckeAlgebra ℚ_[3] splitTorusGm) ≠ 0 := one_ne_zero

/-- Concrete `[Nontrivial]` witness for `SphericalHeckeAlgebra ℚ_[3] splitTorusGm`. -/
theorem nontrivial_sphericalHeckeAlgebra_splitTorusGm :
    Nontrivial (SphericalHeckeAlgebra ℚ_[3] splitTorusGm) := inferInstance

/-- Positive witness for `IsSphericalHeckeFun` on $\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$. -/
theorem exists_isSphericalHeckeFun_splitTorusGm :
    ∃ f : LocalPoints ℚ_[3] splitTorusGm → ℂ,
      f ≠ 0 ∧ IsSphericalHeckeFun ℚ_[3] splitTorusGm f :=
  ⟨sphericalHeckeUnit ℚ_[3] splitTorusGm,
    fun h ↦ (one_ne_zero (α := ℂ)) (by simpa [sphericalHeckeUnit_one] using congrFun h 1),
    IsSphericalHeckeFun.sphericalHeckeUnit⟩

/-- Positive concrete witness for `IsBiHyperspecialInvariant ℚ_[3] splitTorusGm`. -/
theorem exists_isBiHyperspecialInvariant_splitTorusGm :
    ∃ f : LocalPoints ℚ_[3] splitTorusGm → ℂ,
      f ≠ 0 ∧ IsBiHyperspecialInvariant ℚ_[3] splitTorusGm f := by
  obtain ⟨f, hne, hf⟩ := exists_isSphericalHeckeFun_splitTorusGm; exact ⟨f, hne, hf.2⟩

/-- Negative witness for `IsBiHyperspecialInvariant`: $\mathbf{1}_{\{1\}}$ fails invariance at
$-1 \in \mathbb{Z}_3^\times \setminus \{1\}$. -/
theorem exists_not_isBiHyperspecialInvariant_splitTorusGm :
    ∃ f : LocalPoints ℚ_[3] splitTorusGm → ℂ,
      ¬ IsBiHyperspecialInvariant ℚ_[3] splitTorusGm f := by
  let negOneInt : WithConv (splitTorusGm.obj →ₐ[𝒪[ℚ_[3]]] 𝒪[ℚ_[3]]) :=
    (SplitTorus.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := 𝒪[ℚ_[3]]) (σ := Fin 1)).symm
      (fun _ ↦ (-1 : 𝒪[ℚ_[3]]ˣ))
  have hne : integralPointsInclusion ℚ_[3] splitTorusGm negOneInt ≠ 1 := fun heq ↦ by
    have hc := congrArg
      (fun p ↦ (SplitTorus.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := ℚ_[3]) p 0 : ℚ_[3])) heq
    rw [integralPointsInclusion_def, SplitTorus.pointsMulEquiv_mapValue, map_one] at hc
    simp only [negOneInt, MulEquiv.apply_symm_apply, Pi.one_apply, Units.coe_map,
      Units.val_neg, Units.val_one] at hc; norm_num at hc
  refine ⟨Set.indicator {1} (fun _ ↦ (1 : ℂ)), fun hf ↦ ?_⟩
  have hval := hf.left_mul ⟨negOneInt, rfl⟩ 1
  rw [mul_one, Set.indicator_of_mem (Set.mem_singleton 1),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hval
  exact zero_ne_one hval

/-- Negative witness for `IsSphericalHeckeFun` on $\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$. -/
theorem exists_not_isSphericalHeckeFun_splitTorusGm :
    ∃ f : LocalPoints ℚ_[3] splitTorusGm → ℂ,
      ¬ IsSphericalHeckeFun ℚ_[3] splitTorusGm f := by
  obtain ⟨f, hf⟩ := exists_not_isBiHyperspecialInvariant_splitTorusGm
  exact ⟨f, fun h ↦ hf h.2⟩

/-- Positive `[Nontrivial]` witness for `IsFrobAnisotropic`: $\mathbb{Z}$ with the
$\mathbb{Z}/2\mathbb{Z}$ sign action has trivial Frobenius invariants. -/
theorem exists_isFrobAnisotropic :
    ∃ (Γur XStarT : Type) (_ : Group Γur) (_ : Nontrivial Γur) (_ : AddCommGroup XStarT)
      (_ : Nontrivial XStarT) (act : DistribMulAction Γur XStarT) (frob : Γur),
      @IsFrobAnisotropic Γur _ frob XStarT _ act := by
  let act : DistribMulAction (Multiplicative (ZMod 2)) ℤ :=
    { smul σ n := SignCharacter.zmod2SignInt σ * n
      one_smul n := by
        change SignCharacter.zmod2SignInt 1 * n = n
        rw [SignCharacter.zmod2SignInt_one, one_mul]
      mul_smul σ τ n := by
        change SignCharacter.zmod2SignInt (σ * τ) * n =
          SignCharacter.zmod2SignInt σ * (SignCharacter.zmod2SignInt τ * n)
        rw [SignCharacter.zmod2SignInt_mul, mul_assoc]
      smul_zero σ := Int.mul_zero _, smul_add σ a b := Int.mul_add _ a b }
  refine ⟨Multiplicative (ZMod 2), ℤ, inferInstance, inferInstance, inferInstance,
    inferInstance, act, Multiplicative.ofAdd 1, fun x hx ↦ ?_⟩
  change SignCharacter.zmod2SignInt (Multiplicative.ofAdd 1) * x = x at hx
  rw [SignCharacter.zmod2SignInt_gen] at hx; omega

/-- Negative `[Nontrivial]` witness for `IsFrobAnisotropic`: $\mathbb{Z}$ with the trivial
$\mathbb{Z}/2\mathbb{Z}$ action is split (not Frobenius-anisotropic). -/
theorem exists_not_isFrobAnisotropic :
    ∃ (Γur XStarT : Type) (_ : Group Γur) (_ : Nontrivial Γur) (_ : AddCommGroup XStarT)
      (_ : Nontrivial XStarT) (act : DistribMulAction Γur XStarT) (frob : Γur),
      ¬ @IsFrobAnisotropic Γur _ frob XStarT _ act :=
  ⟨Multiplicative (ZMod 2), ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    { smul _ n := n, one_smul _ := rfl, mul_smul _ _ _ := rfl,
      smul_zero _ := rfl, smul_add _ _ _ := rfl },
    Multiplicative.ofAdd 1, fun h ↦ one_ne_zero (h (1 : ℤ) rfl)⟩
end ConcreteWitnesses
end AutomorphicForm
