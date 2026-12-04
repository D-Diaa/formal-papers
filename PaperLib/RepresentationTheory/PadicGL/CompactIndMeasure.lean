module

public import PaperLib.RepresentationTheory.PadicGL.Defs
public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import PaperLib.Topology.LocallyCompactGroupLie.MackeyStages
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Connected.Clopen

/-!
# Compact Smooth Induction, Elementary Sections, and Averaging Surjectivity

This module develops (under standard Lean axioms) harmonic analysis and compact-induction
infrastructure for closed
subgroups of locally profinite groups, with specialization to closed subgroups of
$\mathrm{GL}_r(F)$ over a non-Archimedean local field $F$:

1. **Compactly supported smooth functions and distributions**: `PadicGL.compactSmoothFun`
   ($C_c^\infty(G)$), `PadicGL.SmoothDistribution`, left/right translations
   (`PadicGL.leftTranslateCompactSmooth`, `PadicGL.rightTranslateCompactSmooth`),
   `PadicGL.cIndChar`, and the distribution-vanishing criterion
   `PadicGL.homSpace_cInd_eq_zero_of_distribution_vanish`.
2. **Locally profinite quotient topology and clopen elementary-section decomposition**:
   for any closed subgroup $K$ of a locally profinite group $S$, the right-coset space
   $K \backslash S$ is Hausdorff, locally compact, and admits clopen neighborhoods
   $\pi(s U)$ for compact open subgroups $U \le S$; every section in
   `Representation.compactSmoothIndSubmodule K τ` decomposes as a finite sum of elementary
   sections supported on double cosets $K s U$.
3. **Compact-induction averaging surjectivity**: for closed unimodular $R \le \mathrm{GL}_r(F)$
   and an open-kernel character $\chi : R \to \mathbb{C}$, Haar averaging produces a surjective
   $(R, \chi^{-1})$-left, $G$-right equivariant map
   $C_c^\infty(\mathrm{GL}_r(F)) \to \mathrm{c\text{-}Ind}_R^G(\chi)$
   (`PadicGL.cInd_averaging_surjective`,
   `PadicGL.homSpace_cInd_eq_zero_of_all_distributions_vanish`).
4. **Modular character, clopen indicators, and conjugated compact open subgroups**:
   positivity and triviality of $\delta_K$ on compact subgroups, continuity of clopen indicators,
   and conjugated open-subgroup helpers for Frobenius reciprocity and orbit filtrations.

## Main declarations

* `PadicGL.compactSmoothFun`, `PadicGL.SmoothDistribution`, `PadicGL.leftTranslateCompactSmooth`,
  `PadicGL.rightTranslateCompactSmooth`, `PadicGL.cIndChar`,
  `PadicGL.homSpace_cInd_eq_zero_of_distribution_vanish`.
* `PadicGL.leftCosetMul`, `PadicGL.frobeniusIntegral_leftCosetMul`,
  `PadicGL.frobeniusQuotientIntegrand`, `PadicGL.frobeniusQuotientIntegrand_mk`.
* `PadicGL.isLocallyProfinite_gl`, `PadicGL.isLocallyProfinite_of_isClosed_subgroup`.
* `PadicGL.cInd_averaging_surjective`,
  `PadicGL.homSpace_cInd_eq_zero_of_all_distributions_vanish`.
* `PadicGL.modularCharComplex`, `PadicGL.modularCharacter_pos_real`,
  `PadicGL.modularCharacter_eq_one_of_mem_compactSubgroup`.
-/

@[expose] public section

open MeasureTheory Filter Topology ValuativeRel
open scoped NNReal ENNReal Pointwise

namespace PadicGL

open scoped PaperLib.ZelevinskyLanglands

universe u v

/-! ### Section 1: Compactly supported locally constant functions, distributions, and `cIndChar` -/

section CompactSmoothFunctions

/-- The space $C_c^\infty(G)$ of locally constant, compactly supported complex-valued functions on
a topological space $G$. -/
def compactSmoothFun (G : Type*) [TopologicalSpace G] : Submodule ℂ (G → ℂ) where
  carrier := {f : G → ℂ | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

lemma compactSmoothFun_def (G : Type*) [TopologicalSpace G] :
    (compactSmoothFun G : Set (G → ℂ)) =
      {f : G → ℂ | IsLocallyConstant f ∧ HasCompactSupport f} := rfl

@[simp, grind =] lemma mem_compactSmoothFun_iff {G : Type*} [TopologicalSpace G] {f : G → ℂ} :
    f ∈ compactSmoothFun G ↔ IsLocallyConstant f ∧ HasCompactSupport f := Iff.rfl

/-- A smooth distribution on a topological space $G$: a $\mathbb{C}$-linear functional on
$C_c^\infty(G)$. -/
abbrev SmoothDistribution (G : Type*) [TopologicalSpace G] : Type _ :=
  compactSmoothFun G →ₗ[ℂ] ℂ

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation $(L_u f)(g) = f(u^{-1} g)$ on $C_c^\infty(G)$. -/
def leftTranslateCompactSmooth (u : G) : compactSmoothFun G →ₗ[ℂ] compactSmoothFun G where
  toFun f := ⟨fun g ↦ (f : G → ℂ) (u⁻¹ * g),
    f.2.1.comp_continuous (continuous_const_mul u⁻¹),
    f.2.2.comp_homeomorph (Homeomorph.mulLeft u⁻¹)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

lemma leftTranslateCompactSmooth_def (u : G) (f : compactSmoothFun G) :
    (leftTranslateCompactSmooth u f : G → ℂ) = fun g ↦ (f : G → ℂ) (u⁻¹ * g) := rfl

@[simp, grind =] lemma coe_leftTranslateCompactSmooth_apply (u : G) (f : compactSmoothFun G)
    (g : G) : (leftTranslateCompactSmooth u f : G → ℂ) g = (f : G → ℂ) (u⁻¹ * g) := rfl

/-- Right translation $(R_x f)(g) = f(g x)$ on $C_c^\infty(G)$. -/
def rightTranslateCompactSmooth (x : G) : compactSmoothFun G →ₗ[ℂ] compactSmoothFun G where
  toFun f := ⟨fun g ↦ (f : G → ℂ) (g * x),
    f.2.1.comp_continuous (continuous_mul_const x),
    f.2.2.comp_homeomorph (Homeomorph.mulRight x)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

lemma rightTranslateCompactSmooth_def (x : G) (f : compactSmoothFun G) :
    (rightTranslateCompactSmooth x f : G → ℂ) = fun g ↦ (f : G → ℂ) (g * x) := rfl

@[simp, grind =] lemma coe_rightTranslateCompactSmooth_apply (x : G) (f : compactSmoothFun G)
    (g : G) : (rightTranslateCompactSmooth x f : G → ℂ) g = (f : G → ℂ) (g * x) := rfl

/-- Left and right translations on $C_c^\infty(G)$ commute. -/
theorem leftTranslateCompactSmooth_rightTranslateCompactSmooth_comm (u x : G)
    (f : compactSmoothFun G) :
    leftTranslateCompactSmooth u (rightTranslateCompactSmooth x f) =
      rightTranslateCompactSmooth x (leftTranslateCompactSmooth u f) :=
  Subtype.ext (funext fun g ↦ congrArg (f : G → ℂ) (mul_assoc u⁻¹ g x))

variable (G) in
/-- Compactly induced representation $\mathrm{c\text{-}Ind}_N^G(\psi)$ of a character
$\psi : N \to \mathbb{C}$, built directly on `Representation.compactSmoothInd`. -/
def cIndChar (N : Subgroup G) (ψ : N →* ℂ) :
    Representation ℂ G (Representation.compactSmoothIndSubmodule N (charRep ψ)) :=
  Representation.compactSmoothInd N (charRep ψ)

variable (G) in
lemma cIndChar_def (N : Subgroup G) (ψ : N →* ℂ) :
    cIndChar G N ψ = Representation.compactSmoothInd N (charRep ψ) := rfl

@[simp, grind =] lemma coe_cIndChar_apply (N : Subgroup G) (ψ : N →* ℂ) (g₀ : G)
    (f : Representation.compactSmoothIndSubmodule N (charRep ψ)) (g : G) :
    (cIndChar G N ψ g₀ f : G → ℂ) g = (f : G → ℂ) (g * g₀) := rfl

/-- Under standard Lean axioms, distribution-vanishing criterion for
$\mathrm{Hom}_H(\mathrm{c\text{-}Ind}_N^G \psi,
\mathbf{1}) = 0$: if a surjective averaging map $A : C_c^\infty(G) \to \mathrm{c\text{-}Ind}_N^G
\psi$ satisfies $A(L_u R_h f) = \psi(u)^{-1} R_h A(f)$ and every $(N, \psi^{-1})$-left,
$H$-right equivariant distribution on $C_c^\infty(G)$ vanishes, then
$\mathrm{Hom}_H(\mathrm{c\text{-}Ind}_N^G \psi, \mathbf{1}) = 0$. -/
theorem homSpace_cInd_eq_zero_of_distribution_vanish (N H : Subgroup G) (ψ : N →* ℂ)
    (A : compactSmoothFun G →ₗ[ℂ] Representation.compactSmoothIndSubmodule N (charRep ψ))
    (hA_surj : Function.Surjective A)
    (hA_eq : ∀ (u : N) (h : H) (f : compactSmoothFun G),
      A (leftTranslateCompactSmooth (u : G) (rightTranslateCompactSmooth (h : G) f)) =
        (ψ u)⁻¹ • cIndChar G N ψ (h : G) (A f))
    (hD_vanish : ∀ D : SmoothDistribution G,
      (∀ (u : N) (h : H) (f : compactSmoothFun G),
        D (leftTranslateCompactSmooth (u : G) (rightTranslateCompactSmooth (h : G) f)) =
          (ψ u)⁻¹ * D f) → D = 0) :
    Subsingleton (HomSpace H (cIndChar G N ψ) 1) := by
  have hzero : ∀ Λ : HomSpace H (cIndChar G N ψ) 1, Λ = 0 := fun Λ ↦ by
    let D : SmoothDistribution G := Λ.toLinearMap.comp A
    have hD0 : D = 0 := hD_vanish D fun u h f ↦ by
      change Λ (A (leftTranslateCompactSmooth (u : G) (rightTranslateCompactSmooth (h : G) f))) =
        (ψ u)⁻¹ * Λ (A f)
      rw [hA_eq u h f, map_smul, smul_eq_mul]
      have hΛ := Representation.IntertwiningMap.isIntertwining
        ((cIndChar G N ψ).comp H.subtype) (charRep (1 : H →* ℂ)) Λ h (A f)
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply,
        MonoidHom.one_apply, one_mul] at hΛ
      rw [hΛ]
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro W
    obtain ⟨f, rfl⟩ := hA_surj W; exact DFunLike.congr_fun hD0 f
  exact ⟨fun Λ₁ Λ₂ ↦ (hzero Λ₁).trans (hzero Λ₂).symm⟩

end CompactSmoothFunctions

/-! ### Section 2: Quotient translations and Frobenius integrand -/

section LeftCosetMul

variable {S : Type*} [Group S]

/-- Left translation $K s \mapsto K (t s)$ on the right-coset quotient $K \backslash S$ by an
element $t \in S$ normalizing $K$. -/
def leftCosetMul (K : Subgroup S) (t : S) (ht : ∀ k ∈ K, t * k * t⁻¹ ∈ K) :
    Quotient (QuotientGroup.rightRel K) → Quotient (QuotientGroup.rightRel K) :=
  Quotient.map' (fun s ↦ t * s) fun a b hab ↦ by
    change QuotientGroup.rightRel K a b at hab
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    have hmem : t * (b * a⁻¹) * t⁻¹ ∈ K := ht (b * a⁻¹) hab
    rwa [show t * b * (t * a)⁻¹ = t * (b * a⁻¹) * t⁻¹ by group]

@[simp, grind =] lemma leftCosetMul_mk (K : Subgroup S) (t : S) (ht : ∀ k ∈ K, t * k * t⁻¹ ∈ K)
    (s : S) : leftCosetMul K t ht (Quotient.mk (QuotientGroup.rightRel K) s) =
      Quotient.mk (QuotientGroup.rightRel K) (t * s) := rfl

/-- Naturality of quotient integration under a normalizing left translation scaling the quotient
measure $\nu$ by $c \in \mathbb{R}_{\ge 0}$. -/
theorem frobeniusIntegral_leftCosetMul (K : Subgroup S)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel K))]
    (ν : Measure (Quotient (QuotientGroup.rightRel K))) (t : S) (ht : ∀ k ∈ K, t * k * t⁻¹ ∈ K)
    (hmeas : AEMeasurable (leftCosetMul K t ht) ν) (c : ℝ≥0)
    (hscale : Measure.map (leftCosetMul K t ht) ν = c • ν)
    (g : Quotient (QuotientGroup.rightRel K) → ℂ)
    (hg : AEStronglyMeasurable g (Measure.map (leftCosetMul K t ht) ν)) :
    ∫ q, g (leftCosetMul K t ht q) ∂ν = (c : ℂ) * ∫ q, g q ∂ν := by
  rw [← integral_map hmeas hg, hscale, integral_smul_nnreal_measure]
  change ((c : ℝ) : ℂ) * ∫ q, g q ∂ν = (c : ℂ) * ∫ q, g q ∂ν
  rfl

end LeftCosetMul

section FrobeniusQuotientIntegral

variable {S W : Type*} [Group S] [TopologicalSpace S] [AddCommGroup W] [Module ℂ W]

/-- The right-coset integrand $K s \mapsto \lambda(f(s))$ descending to $K \backslash S$ for
$\lambda \in \mathrm{Hom}_K(\tau, \mathbf{1})$ and $f \in \mathrm{c\text{-}Ind}_K^S(\tau)$. -/
def frobeniusQuotientIntegrand (K : Subgroup S) {τ : Representation ℂ K W}
    (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)))
    (f : Representation.compactSmoothIndSubmodule K τ) :
    Quotient (QuotientGroup.rightRel K) → ℂ :=
  Quotient.lift (fun s : S ↦ lam ((f : S → W) s)) fun a b hab ↦ by
    let k : K := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩
    have hfb : (f : S → W) b = τ k ((f : S → W) a) := by
      simpa only [k, inv_mul_cancel_right] using
        Representation.compactSmoothIndSubmodule_apply_mul_left f k a
    have hlam := Representation.IntertwiningMap.isIntertwining τ (charRep (1 : K →* ℂ)) lam k
      ((f : S → W) a)
    simp only [charRep_apply, MonoidHom.one_apply, one_mul] at hlam
    rw [hfb, hlam]

@[simp, grind =] lemma frobeniusQuotientIntegrand_mk (K : Subgroup S) {τ : Representation ℂ K W}
    (lam : Representation.IntertwiningMap τ (charRep (1 : K →* ℂ)))
    (f : Representation.compactSmoothIndSubmodule K τ) (s : S) :
    frobeniusQuotientIntegrand K lam f (Quotient.mk (QuotientGroup.rightRel K) s) =
      lam ((f : S → W) s) := rfl

end FrobeniusQuotientIntegral

/-! ### Section 3: Locally profinite topology for $\mathrm{GL}_r(F)$ and closed subgroups -/

section LocallyProfiniteTopology

/-- Over a non-Archimedean local field $F$, $\mathrm{GL}_r(F)$ is totally disconnected. -/
instance instTotallyDisconnectedSpaceGL {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℕ) :
    TotallyDisconnectedSpace (GL (Fin r) F) := by
  have _ : TotallyDisconnectedSpace (Matrix (Fin r) (Fin r) F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin r → Fin r → F))
  have _ : TotallyDisconnectedSpace (Matrix (Fin r) (Fin r) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact Units.isEmbedding_embedProduct.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- Over a non-Archimedean local field $F$, $\mathrm{GL}_r(F)$ is locally profinite. -/
theorem isLocallyProfinite_gl (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℕ) :
    TopologicalGroup.IsLocallyProfinite (GL (Fin r) F) :=
  (TopologicalGroup.isLocallyProfinite_iff_totallyDisconnectedSpace _).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every closed subgroup of a locally profinite group is locally profinite. -/
theorem isLocallyProfinite_of_isClosed_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : TopologicalGroup.IsLocallyProfinite G)
    {S : Subgroup G} (hS : IsClosed (S : Set G)) :
    TopologicalGroup.IsLocallyProfinite S := by
  have _ : T2Space G := hG.1
  have _ : LocallyCompactSpace G := hG.2.1
  have _ : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  have _ : LocallyCompactSpace S := hS.locallyCompactSpace
  exact (TopologicalGroup.isLocallyProfinite_iff_totallyDisconnectedSpace S).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- In a topological group $G$, the right-coset quotient projection $\pi : G \to K \backslash G$
is an open map. -/
lemma isOpenMap_rightRel_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) :
    IsOpenMap (Quotient.mk (QuotientGroup.rightRel K)) := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : (Quotient.mk (QuotientGroup.rightRel K)) ⁻¹'
      (Quotient.mk (QuotientGroup.rightRel K) '' U) = ⋃ k : K, (fun x : G ↦ (k : G) * x) '' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, huU, hEq⟩
      have hrel : g * u⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hEq)
      exact ⟨⟨g * u⁻¹, hrel⟩, u, huU, inv_mul_cancel_right g u⟩
    · rintro ⟨k, u, huU, rfl⟩
      exact ⟨u, huU, Quotient.sound (QuotientGroup.rightRel_apply.mpr
        (by rw [show (k : G) * u * u⁻¹ = (k : G) by group]; exact k.2))⟩
  change IsOpen ((Quotient.mk (QuotientGroup.rightRel K)) ⁻¹'
    (Quotient.mk (QuotientGroup.rightRel K) '' U))
  rw [hpre]
  exact isOpen_iUnion fun k ↦ (Homeomorph.mulLeft (k : G)).isOpenMap U hU

/-- In a topological group $G$, for a closed subgroup $K \le G$, the right-coset space
$K \backslash G$ is Hausdorff. -/
lemma t2Space_rightRel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    T2Space (Quotient (QuotientGroup.rightRel K)) := by
  let π : G → Quotient (QuotientGroup.rightRel K) := Quotient.mk (QuotientGroup.rightRel K)
  have hπ_open : IsOpenMap π := isOpenMap_rightRel_mk K
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  induction q₁ using Quotient.inductionOn with | h g₁ =>
  induction q₂ using Quotient.inductionOn with | h g₂ =>
  have hnotK : g₂ * g₁⁻¹ ∉ (K : Set G) := fun hmem ↦
    hne (Quotient.sound (QuotientGroup.rightRel_apply.mpr hmem))
  have hopen_compl : IsOpen ((K : Set G)ᶜ) := hK.isOpen_compl
  have hnhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' (K : Set G)ᶜ ∈ 𝓝 (g₂, g₁) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
      (hopen_compl.mem_nhds hnotK)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₂, hU₂, U₁, hU₁, hprod⟩ := hnhds
  obtain ⟨V₂, hV₂U₂, hV₂_open, hg₂V₂⟩ := mem_nhds_iff.mp hU₂
  obtain ⟨V₁, hV₁U₁, hV₁_open, hg₁V₁⟩ := mem_nhds_iff.mp hU₁
  refine ⟨π '' V₁, π '' V₂, hπ_open V₁ hV₁_open, hπ_open V₂ hV₂_open,
    ⟨g₁, hg₁V₁, rfl⟩, ⟨g₂, hg₂V₂, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  have hrel : x₂ * x₁⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hEq.symm)
  exact hprod (a := (x₂, x₁)) ⟨hV₂U₂ hx₂, hV₁U₁ hx₁⟩ hrel

/-- For a closed subgroup $K$ of a locally compact group $G$, $K \backslash G$ is locally
compact. -/
private lemma locallyCompactSpace_rightRel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (K : Subgroup G) :
    LocallyCompactSpace (Quotient (QuotientGroup.rightRel K)) :=
  IsOpenQuotientMap.locallyCompactSpace
    ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_rightRel_mk K⟩

/-- Any locally constant compactly supported function on a locally profinite group is
right-invariant under some compact open subgroup. -/
private lemma exists_compactOpenSubgroup_rightInv_of_compactSmoothFun {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (f : compactSmoothFun G) :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧
      ∀ u ∈ U, ∀ g : G, (f : G → ℂ) (g * u) = (f : G → ℂ) g := by
  classical
  have hlc : IsLocallyConstant (f : G → ℂ) := f.2.1
  have hsupp_comp : IsCompact (tsupport (f : G → ℂ)) := f.2.2
  have hpt : ∀ x ∈ tsupport (f : G → ℂ), ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧
      ∀ u ∈ U, (f : G → ℂ) (x * u) = (f : G → ℂ) x := fun x _ ↦ by
    have hopen : IsOpen ((f : G → ℂ) ⁻¹' {(f : G → ℂ) x}) := hlc.isOpen_fiber ((f : G → ℂ) x)
    have hnhds : (fun u : G ↦ x * u) ⁻¹' ((f : G → ℂ) ⁻¹' {(f : G → ℂ) x}) ∈ 𝓝 (1 : G) :=
      (continuous_const_mul x).continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simp))
    obtain ⟨U, hU_comp, hU_sub⟩ :=
      TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace hnhds
    exact ⟨U, isCompact_iff_compactSpace.mpr hU_comp, fun u hu ↦ hU_sub hu⟩
  choose Ux hUx_comp hUx_eq using hpt
  obtain ⟨s, hs⟩ := hsupp_comp.elim_finite_subcover
    (fun x : tsupport (f : G → ℂ) ↦ (fun u : G ↦ x.1 * u) '' (Ux x.1 x.2 : Set G))
    (fun x ↦ (Homeomorph.mulLeft x.1).isOpenMap _ (Ux x.1 x.2).isOpen)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 1, (Ux x hx).one_mem, mul_one x⟩
  obtain ⟨U₀, hU₀_comp, _⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := G) Filter.univ_mem
  let U : OpenSubgroup G := U₀ ⊓ OpenSubgroup.iInfOfFinite (fun x : s ↦ Ux x.1.1 x.1.2)
  have hU_comp : IsCompact (U : Set G) :=
    (isCompact_iff_compactSpace.mpr hU₀_comp).of_isClosed_subset U.isClosed fun _ hx ↦ hx.1
  have hstep : ∀ {u : G}, u ∈ U → ∀ {g : G},
      g ∈ ⋃ x ∈ s, (fun v : G ↦ x.1 * v) '' (Ux x.1 x.2 : Set G) →
      g * u ∈ ⋃ x ∈ s, (fun v : G ↦ x.1 * v) '' (Ux x.1 x.2 : Set G) ∧
        (f : G → ℂ) (g * u) = (f : G → ℂ) g := by
    rintro u hu g hg
    rcases Set.mem_iUnion₂.mp hg with ⟨x, hxs, v, hv, rfl⟩
    have hu_x : u ∈ Ux x.1 x.2 :=
      OpenSubgroup.iInfOfFinite_le (fun y : s ↦ Ux y.1.1 y.1.2) ⟨x, hxs⟩ hu.2
    have hvu : v * u ∈ Ux x.1 x.2 := (Ux x.1 x.2).mul_mem hv hu_x
    refine ⟨Set.mem_iUnion₂.mpr ⟨x, hxs, v * u, hvu, (mul_assoc _ _ _).symm⟩, ?_⟩
    rw [mul_assoc, hUx_eq x.1 x.2 (v * u) hvu, hUx_eq x.1 x.2 v hv]
  refine ⟨U, hU_comp, fun u hu g ↦ ?_⟩
  by_cases hg : g ∈ ⋃ x ∈ s, (fun v : G ↦ x.1 * v) '' (Ux x.1 x.2 : Set G)
  · exact (hstep hu hg).2
  · have hgu : g * u ∉ ⋃ x ∈ s, (fun v : G ↦ x.1 * v) '' (Ux x.1 x.2 : Set G) := fun hmem ↦ by
      have hg' := (hstep (U.inv_mem hu) hmem).1
      rw [mul_inv_cancel_right] at hg'; exact hg hg'
    have h0g : (f : G → ℂ) g = 0 :=
      Function.notMem_support.mp fun hm ↦ hg (hs (subset_tsupport _ hm))
    have h0gu : (f : G → ℂ) (g * u) = 0 :=
      Function.notMem_support.mp fun hm ↦ hgu (hs (subset_tsupport _ hm))
    rw [h0g, h0gu]

end LocallyProfiniteTopology

/-! ### Section 4: Clopen elementary-section decomposition of `compactSmoothIndSubmodule` -/

section ElementarySectionDecomposition

variable {S W : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
  [AddCommGroup W] [Module ℂ W]

/-- For a subgroup $K \le S$, a compact open subgroup $U \le S$, and an element $s_0 \in S$
together with a vector $w \in W$ fixed by $K \cap s_0 U s_0^{-1}$, the elementary section
$k s_0 u \mapsto \tau(k) w$ supported on $K s_0 U$ belongs to `compactSmoothIndSubmodule K τ`. -/
noncomputable def elemSection (K : Subgroup S) (τ : Representation ℂ K W)
    (s₀ : S) (U : OpenSubgroup S) (hU_comp : IsCompact (U : Set S)) (w : W)
    (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ s₀ * u * s₀⁻¹) '' (U : Set S) → τ k w = w) :
    Representation.compactSmoothIndSubmodule K τ := by
  classical
  let f : S → W := fun g ↦
    if hg : ∃ (k : K) (u : U), (k : S) * s₀ * (u : S) = g then τ hg.choose w else 0
  have hwd : ∀ (k₁ k₂ : K) (u₁ u₂ : U), (k₁ : S) * s₀ * (u₁ : S) = (k₂ : S) * s₀ * (u₂ : S) →
      τ k₁ w = τ k₂ w := fun k₁ k₂ u₁ u₂ heq ↦ by
    have hrel : ((k₂⁻¹ * k₁ : K) : S) = s₀ * ((u₂ * u₁⁻¹ : U) : S) * s₀⁻¹ := by
      change (k₂ : S)⁻¹ * (k₁ : S) = s₀ * ((u₂ : S) * (u₁ : S)⁻¹) * s₀⁻¹
      calc (k₂ : S)⁻¹ * (k₁ : S)
          = (k₂ : S)⁻¹ * ((k₁ : S) * s₀ * (u₁ : S)) * (u₁ : S)⁻¹ * s₀⁻¹ := by group
        _ = (k₂ : S)⁻¹ * ((k₂ : S) * s₀ * (u₂ : S)) * (u₁ : S)⁻¹ * s₀⁻¹ := by rw [heq]
        _ = s₀ * ((u₂ : S) * (u₁ : S)⁻¹) * s₀⁻¹ := by group
    have hfix : τ (k₂⁻¹ * k₁) w = w := hw (k₂⁻¹ * k₁) ⟨(u₂ * u₁⁻¹ : U), (u₂ * u₁⁻¹).2, hrel.symm⟩
    calc τ k₁ w = τ k₂ (τ (k₂⁻¹ * k₁) w) := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      _ = τ k₂ w := by rw [hfix]
  have hf_on : ∀ (k : K) (u : U), f ((k : S) * s₀ * (u : S)) = τ k w := fun k u ↦ by
    have hex : ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = (k : S) * s₀ * (u : S) := ⟨k, u, rfl⟩
    simp only [f, dite_eq_left hex]
    exact hwd hex.choose k hex.choose_spec.choose u hex.choose_spec.choose_spec
  have hf_off : ∀ g : S, (¬ ∃ (k : K) (u : U), (k : S) * s₀ * (u : S) = g) → f g = 0 :=
    fun g h ↦ by simp only [f, dite_eq_right h]
  refine ⟨f, ⟨⟨fun k g ↦ ?_, U, fun u hu g ↦ ?_⟩,
    (fun v : S ↦ s₀ * v) '' (U : Set S), hU_comp.image (continuous_const_mul s₀), fun g hg ↦ ?_⟩⟩
  · by_cases hex : ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = g
    · obtain ⟨k', u', rfl⟩ := hex
      have hmul : (k : S) * ((k' : S) * s₀ * (u' : S)) = ((k * k' : K) : S) * s₀ * (u' : S) := by
        simp [mul_assoc]
      rw [hmul, hf_on (k * k') u', hf_on k' u', map_mul, mul_apply_eq_comp]
    · have hex' : ¬ ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = (k : S) * g := by
        rintro ⟨k', u', heq⟩
        exact hex ⟨k⁻¹ * k', u', by
          change (k : S)⁻¹ * (k' : S) * s₀ * (u' : S) = g
          rw [mul_assoc, mul_assoc, ← mul_assoc (k' : S), heq, inv_mul_cancel_left]⟩
      rw [hf_off _ hex', hf_off _ hex, map_zero]
  · by_cases hex : ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = g
    · obtain ⟨k', u', rfl⟩ := hex
      have hmul : (k' : S) * s₀ * (u' : S) * u = (k' : S) * s₀ * ((u' * ⟨u, hu⟩ : U) : S) := by
        simp [mul_assoc]
      rw [hmul, hf_on k' (u' * ⟨u, hu⟩), hf_on k' u']
    · have hex' : ¬ ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = g * u := by
        rintro ⟨k', u', heq⟩
        exact hex ⟨k', u' * ⟨u⁻¹, U.inv_mem hu⟩, by
          change (k' : S) * s₀ * ((u' : S) * u⁻¹) = g
          rw [← mul_assoc, heq, mul_inv_cancel_right]⟩
      rw [hf_off _ hex', hf_off _ hex]
  · by_contra hnot
    refine hg (hf_off g ?_)
    rintro ⟨k, u, rfl⟩
    exact hnot (Set.mem_mul.mpr ⟨k.1, k.2, s₀ * u.1, ⟨u.1, u.2, rfl⟩, (mul_assoc _ _ _).symm⟩)

lemma elemSection_apply_mul (K : Subgroup S) (τ : Representation ℂ K W)
    (s₀ : S) (U : OpenSubgroup S) (hU_comp : IsCompact (U : Set S)) (w : W)
    (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ s₀ * u * s₀⁻¹) '' (U : Set S) → τ k w = w)
    (k : K) (u : U) :
    (elemSection K τ s₀ U hU_comp w hw : S → W) ((k : S) * s₀ * (u : S)) = τ k w := by
  classical
  change (if hg : ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = (k : S) * s₀ * (u : S) then
    τ hg.choose w else 0) = τ k w
  have hex : ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = (k : S) * s₀ * (u : S) := ⟨k, u, rfl⟩
  rw [dite_eq_left hex]
  have heq := hex.choose_spec.choose_spec
  let k' := hex.choose; let u' := hex.choose_spec.choose
  have hrel : ((k⁻¹ * k' : K) : S) = s₀ * ((u * u'⁻¹ : U) : S) * s₀⁻¹ := by
    change (k : S)⁻¹ * (k' : S) = s₀ * ((u : S) * (u' : S)⁻¹) * s₀⁻¹
    calc (k : S)⁻¹ * (k' : S)
        = (k : S)⁻¹ * ((k' : S) * s₀ * (u' : S)) * (u' : S)⁻¹ * s₀⁻¹ := by group
      _ = (k : S)⁻¹ * ((k : S) * s₀ * (u : S)) * (u' : S)⁻¹ * s₀⁻¹ := by rw [heq]
      _ = s₀ * ((u : S) * (u' : S)⁻¹) * s₀⁻¹ := by group
  have hfix : τ (k⁻¹ * k') w = w := hw (k⁻¹ * k') ⟨(u * u'⁻¹ : U), (u * u'⁻¹).2, hrel.symm⟩
  calc τ k' w = τ k (τ (k⁻¹ * k') w) := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    _ = τ k w := by rw [hfix]

lemma elemSection_apply_of_notMem (K : Subgroup S) (τ : Representation ℂ K W)
    (s₀ : S) (U : OpenSubgroup S) (hU_comp : IsCompact (U : Set S)) (w : W)
    (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ s₀ * u * s₀⁻¹) '' (U : Set S) → τ k w = w)
    {g : S} (hg : ¬ ∃ (k : K) (u : U), (k : S) * s₀ * (u : S) = g) :
    (elemSection K τ s₀ U hU_comp w hw : S → W) g = 0 := by
  classical
  change (if h : ∃ (k' : K) (u' : U), (k' : S) * s₀ * (u' : S) = g then τ h.choose w else 0) = 0
  rw [dite_eq_right hg]

/-- Right translation of `elemSection K τ 1 U hU w hw` by `s₀⁻¹` equals
`elemSection K τ s₀ (s₀⁻¹ U s₀) _ w _`. -/
lemma compactSmoothInd_inv_elemSection_one (K : Subgroup S) (τ : Representation ℂ K W)
    (s₀ : S) (U : OpenSubgroup S) (hU_comp : IsCompact (U : Set S)) (w : W)
    (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) → τ k w = w) :
    let U' : OpenSubgroup S := U.comap (MulAut.conj s₀) (IsTopologicalGroup.continuous_conj s₀)
    have hU'_comp : IsCompact (U' : Set S) := by
      have heq : (U' : Set S) = (fun u : S ↦ s₀⁻¹ * u * s₀) '' (U : Set S) := by
        ext x; constructor
        · intro hx; exact ⟨s₀ * x * s₀⁻¹, hx, by group⟩
        · rintro ⟨u, hu, rfl⟩
          change s₀ * (s₀⁻¹ * u * s₀) * s₀⁻¹ ∈ U
          simpa [mul_assoc] using hu
      rw [heq]; exact hU_comp.image ((continuous_const_mul s₀⁻¹).mul_const s₀)
    have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ s₀ * u * s₀⁻¹) '' (U' : Set S) → τ k w = w := by
      rintro k ⟨u, hu, hku⟩
      refine hw k ⟨s₀ * u * s₀⁻¹, hu, by simpa using hku⟩
    Representation.compactSmoothInd K τ s₀⁻¹ (elemSection K τ 1 U hU_comp w hw) =
      elemSection K τ s₀ U' hU'_comp w hw' := by
  intro U' hU'_comp hw'
  apply Subtype.ext; funext g
  change (elemSection K τ 1 U hU_comp w hw : S → W) (g * s₀⁻¹) =
    (elemSection K τ s₀ U' hU'_comp w hw' : S → W) g
  by_cases hex : ∃ (k : K) (u : U'), (k : S) * s₀ * (u : S) = g
  · obtain ⟨k, u, rfl⟩ := hex
    have hconj : s₀ * (u : S) * s₀⁻¹ ∈ U := u.2
    have hmul : (k : S) * s₀ * (u : S) * s₀⁻¹ =
        (k : S) * (1 : S) * (⟨s₀ * (u : S) * s₀⁻¹, hconj⟩ : U).1 := by
      change (k : S) * s₀ * (u : S) * s₀⁻¹ = (k : S) * 1 * (s₀ * (u : S) * s₀⁻¹); group
    rw [hmul, elemSection_apply_mul, elemSection_apply_mul]
  · have hex1 : ¬ ∃ (k : K) (u : U), (k : S) * (1 : S) * (u : S) = g * s₀⁻¹ := by
      rintro ⟨k, u, heq⟩
      have hu' : s₀⁻¹ * (u : S) * s₀ ∈ U' := by
        change s₀ * (s₀⁻¹ * (u : S) * s₀) * s₀⁻¹ ∈ U; simp [mul_assoc]
      refine hex ⟨k, ⟨s₀⁻¹ * (u : S) * s₀, hu'⟩, ?_⟩
      change (k : S) * s₀ * (s₀⁻¹ * (u : S) * s₀) = g
      calc (k : S) * s₀ * (s₀⁻¹ * (u : S) * s₀)
          = ((k : S) * 1 * (u : S)) * s₀ := by group
        _ = (g * s₀⁻¹) * s₀ := by rw [heq]
        _ = g := by group
    rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex1,
      elemSection_apply_of_notMem _ _ _ _ _ _ _ hex]

/-- **Elementary section spanning lemma**: for any subgroup $K$ of a locally profinite group $S$
and any representation $\tau$ of $K$, every section $f \in \mathrm{c\text{-}Ind}_K^S(\tau)$ is a
finite sum of elementary sections `elemSection K τ (s i) U hU_comp (w i) (hw i)`. -/
lemma exists_finset_elemSection_sum [LocallyCompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] (K : Subgroup S)
    {τ : Representation ℂ K W} (f : Representation.compactSmoothIndSubmodule K τ) :
    ∃ (U : OpenSubgroup S) (hU_comp : IsCompact (U : Set S)) (m : ℕ)
      (s : Fin m → S) (w : Fin m → W)
      (hw : ∀ i : Fin m, ∀ k : K, (k : S) ∈ (fun u : S ↦ s i * u * (s i)⁻¹) '' (U : Set S) →
        τ k (w i) = w i),
      f = ∑ i : Fin m, elemSection K τ (s i) U hU_comp (w i) (hw i) := by
  classical
  obtain ⟨⟨hL, U_f, hR⟩, C, hC_comp, hsupp⟩ :=
    Representation.mem_compactSmoothIndSubmodule_iff.mp f.2
  obtain ⟨U, hU_cs, hU_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (U_f.isOpen.mem_nhds U_f.one_mem)
  have hU_comp : IsCompact (U : Set S) := isCompact_iff_compactSpace.mpr hU_cs
  have hRU : ∀ u ∈ U, ∀ g : S, (f : S → W) (g * u) = (f : S → W) g :=
    fun u hu g ↦ hR u (hU_sub hu) g
  obtain ⟨t, ht⟩ := hC_comp.elim_finite_subcover
    (fun x : S ↦ (fun u : S ↦ x * u) '' (U : Set S))
    (fun x ↦ (Homeomorph.mulLeft x).isOpenMap _ U.isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, U.one_mem, mul_one x⟩
  let dset : S → Set S := fun x ↦ {g : S | ∃ (k : K) (u : U), (k : S) * x * (u : S) = g}
  have hdset_eq : ∀ {x₁ x₂ g : S}, g ∈ dset x₁ → g ∈ dset x₂ → dset x₁ = dset x₂ := by
    rintro x₁ x₂ _ ⟨k₁, u₁, rfl⟩ ⟨k₂, u₂, hEq⟩
    ext y; constructor
    · rintro ⟨k, u, rfl⟩
      refine ⟨k * k₁⁻¹ * k₂, u₂ * u₁⁻¹ * u, ?_⟩
      change (k : S) * (k₁ : S)⁻¹ * (k₂ : S) * x₂ * ((u₂ : S) * (u₁ : S)⁻¹ * (u : S)) =
        (k : S) * x₁ * (u : S)
      calc (k : S) * (k₁ : S)⁻¹ * (k₂ : S) * x₂ * ((u₂ : S) * (u₁ : S)⁻¹ * (u : S))
          = (k : S) * (k₁ : S)⁻¹ * ((k₂ : S) * x₂ * (u₂ : S)) * (u₁ : S)⁻¹ * (u : S) := by group
        _ = (k : S) * (k₁ : S)⁻¹ * ((k₁ : S) * x₁ * (u₁ : S)) * (u₁ : S)⁻¹ * (u : S) := by rw [hEq]
        _ = (k : S) * x₁ * (u : S) := by group
    · rintro ⟨k, u, rfl⟩
      refine ⟨k * k₂⁻¹ * k₁, u₁ * u₂⁻¹ * u, ?_⟩
      change (k : S) * (k₂ : S)⁻¹ * (k₁ : S) * x₁ * ((u₁ : S) * (u₂ : S)⁻¹ * (u : S)) =
        (k : S) * x₂ * (u : S)
      calc (k : S) * (k₂ : S)⁻¹ * (k₁ : S) * x₁ * ((u₁ : S) * (u₂ : S)⁻¹ * (u : S))
          = (k : S) * (k₂ : S)⁻¹ * ((k₁ : S) * x₁ * (u₁ : S)) * (u₂ : S)⁻¹ * (u : S) := by group
        _ = (k : S) * (k₂ : S)⁻¹ * ((k₂ : S) * x₂ * (u₂ : S)) * (u₂ : S)⁻¹ * (u : S) := by rw [hEq]
        _ = (k : S) * x₂ * (u : S) := by group
  let Rng := Set.range (fun x : t ↦ dset x.1)
  have _ : Fintype Rng := Set.fintypeRange (fun x : t ↦ dset x.1)
  let m : ℕ := Fintype.card Rng
  let eRng : Fin m ≃ Rng := (Fintype.equivFin Rng).symm
  have hrep_ex : ∀ i : Fin m, ∃ x : t, dset x.1 = (eRng i).1 := fun i ↦ (eRng i).2
  choose rep hrep using hrep_ex
  let s : Fin m → S := fun i ↦ (rep i).1
  let w : Fin m → W := fun i ↦ (f : S → W) (s i)
  have hw : ∀ (i : Fin m) (k : K),
      (k : S) ∈ (fun u : S ↦ s i * u * (s i)⁻¹) '' (U : Set S) → τ k (w i) = w i := by
    rintro i k ⟨u, huU, hku⟩
    have hmul : (k : S) * s i = s i * u := by
      have hku' : s i * u * (s i)⁻¹ = (k : S) := hku
      rw [← hku']; group
    calc τ k (w i) = (f : S → W) ((k : S) * s i) := (hL k (s i)).symm
      _ = (f : S → W) (s i * u) := by rw [hmul]
      _ = w i := hRU u huU (s i)
  have hdisj : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (dset (s i₁)) (dset (s i₂)) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun g h₁ h₂ ↦ hne (eRng.injective (Subtype.ext ?_))
    rw [← hrep i₁, ← hrep i₂]
    exact hdset_eq h₁ h₂
  have hcov : Function.support (f : S → W) ⊆ ⋃ i : Fin m, dset (s i) := by
    intro g hg
    rcases Set.mem_mul.mp (hsupp hg) with ⟨k, hkK, c, hcC, rfl⟩
    rcases Set.mem_iUnion₂.mp (ht hcC) with ⟨y, hyt, u, huU, rfl⟩
    let i : Fin m := eRng.symm ⟨dset y, ⟨⟨y, hyt⟩, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hi_eq : dset (s i) = dset y := by
      change dset (rep i).1 = dset y
      rw [hrep i]
      exact congrArg Subtype.val (eRng.apply_symm_apply ⟨dset y, ⟨⟨y, hyt⟩, rfl⟩⟩)
    rw [hi_eq]
    exact ⟨⟨k, hkK⟩, ⟨u, huU⟩, mul_assoc _ _ _⟩
  refine ⟨U, hU_comp, m, s, w, hw, ?_⟩
  apply Subtype.ext; funext g
  have hsum_apply :
      ((∑ i : Fin m, elemSection K τ (s i) U hU_comp (w i) (hw i) :
        Representation.compactSmoothIndSubmodule K τ) : S → W) g =
      ∑ i : Fin m, (elemSection K τ (s i) U hU_comp (w i) (hw i) : S → W) g := by
    let ev : Representation.compactSmoothIndSubmodule K τ →+ W :=
      { toFun φ := (φ : S → W) g, map_zero' := rfl, map_add' _ _ := rfl }
    exact map_sum ev _ Finset.univ
  rw [hsum_apply]
  by_cases hg : ∃ i : Fin m, g ∈ dset (s i)
  · obtain ⟨i₀, hi₀⟩ := hg
    rw [Finset.sum_eq_single i₀]
    · rcases hi₀ with ⟨k, u, rfl⟩
      rw [elemSection_apply_mul]
      change (f : S → W) ((k : S) * s i₀ * (u : S)) = τ k ((f : S → W) (s i₀))
      rw [hRU u.1 u.2, hL k (s i₀)]
    · intro i _ hine
      exact elemSection_apply_of_notMem _ _ _ _ _ _ _ fun hmem ↦
        Set.disjoint_left.mp (hdisj i₀ i hine.symm) hi₀ hmem
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · push Not at hg
    have hfg0 : (f : S → W) g = 0 := Function.notMem_support.mp fun hm ↦ by
      rcases Set.mem_iUnion.mp (hcov hm) with ⟨i, hi⟩
      exact hg i hi
    rw [hfg0]; symm
    refine Finset.sum_eq_zero fun i _ ↦ elemSection_apply_of_notMem _ _ _ _ _ _ _ (hg i)

end ElementarySectionDecomposition

/-! ### Section 5: Averaging surjectivity for `cIndChar` on $\mathrm{GL}_r(F)$ -/

section AveragingSurjectivity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Indicator function of a left coset $g_0 U$ of a compact open subgroup $U \le G$, as an element
of $C_c^\infty(G)$. -/
private noncomputable def cosetIndicatorCompactSmooth {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (g₀ : G) (U : OpenSubgroup G)
    (hU_comp : IsCompact (U : Set G)) : compactSmoothFun G := by
  classical
  let E : Set G := (fun u : G ↦ g₀ * u) '' (U : Set G)
  have hE_open : IsOpen E := (Homeomorph.mulLeft g₀).isOpenMap _ U.isOpen
  have hE_comp : IsCompact E := hU_comp.image (continuous_const_mul g₀)
  have hE_clopen : IsClopen E := ⟨hE_comp.isClosed, hE_open⟩
  refine ⟨E.indicator (fun _ ↦ (1 : ℂ)), ?_, ?_⟩
  · rw [IsLocallyConstant.iff_isOpen_fiber]
    intro z
    by_cases hz1 : z = 1
    · subst hz1
      have hpre : E.indicator (fun _ ↦ (1 : ℂ)) ⁻¹' {1} = E := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [hpre]; exact hE_open
    · by_cases hz0 : z = 0
      · subst hz0
        have hpre : E.indicator (fun _ ↦ (1 : ℂ)) ⁻¹' {0} = Eᶜ := by
          ext x; by_cases hx : x ∈ E <;> simp [hx]
        rw [hpre]; exact hE_clopen.1.isOpen_compl
      · have hpre : E.indicator (fun _ ↦ (1 : ℂ)) ⁻¹' {z} = ∅ := by
          ext x; by_cases hx : x ∈ E <;> simp [hx, Ne.symm hz1, Ne.symm hz0]
        rw [hpre]; exact isOpen_empty
  · exact HasCompactSupport.of_support_subset_isCompact hE_comp fun x hx ↦ by
      by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)

/-- **Compact-induction averaging surjectivity** (`thm:pgl_bernstein_zelevinsky_geometric`(i)):
for any closed unimodular subgroup $R \le \mathrm{GL}_r(F)$ and smooth character
$\chi : R \to \mathbb{C}$, there is a surjective linear averaging map
$\mathcal{A}_\chi : C_c^\infty(\mathrm{GL}_r(F)) \to \mathrm{c\text{-}Ind}_R^G(\chi)$ satisfying
$\mathcal{A}_\chi(L_u R_g f) = \chi(u)^{-1} R_g \mathcal{A}_\chi(f)$. -/
theorem cInd_averaging_surjective {r : ℕ} (R : Subgroup (GL (Fin r) F))
    (hR_closed : IsClosed (R : Set (GL (Fin r) F)))
    (hR_uni : let _ : LocallyCompactSpace R := hR_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup R)
    (χ : R →* ℂ) (hχ_open : IsOpen (χ.ker : Set R)) :
    ∃ A : compactSmoothFun (GL (Fin r) F) →ₗ[ℂ]
      Representation.compactSmoothIndSubmodule R (charRep χ),
      Function.Surjective A ∧
      ∀ (u : R) (g : GL (Fin r) F) (f : compactSmoothFun (GL (Fin r) F)),
        A (leftTranslateCompactSmooth (u : GL (Fin r) F) (rightTranslateCompactSmooth g f)) =
          (χ u)⁻¹ • cIndChar (GL (Fin r) F) R χ g (A f) := by
  classical
  let G := GL (Fin r) F
  have _ : LocallyCompactSpace R := hR_closed.locallyCompactSpace
  have _ : SecondCountableTopology R := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : MeasurableSpace R := borel R
  have _ : BorelSpace R := ⟨rfl⟩
  let μR : Measure R := Measure.haar
  have _ : μR.IsHaarMeasure := inferInstance
  have _ : μR.Regular := inferInstance
  have hχ_ne_zero : ∀ u : R, χ u ≠ 0 := fun u h0 ↦ by
    have h1 : χ u * χ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hχ_cont : Continuous χ := by
    rw [continuous_iff_continuousAt]
    intro u
    have hnhds : (fun v : R ↦ u * v) '' (χ.ker : Set R) ∈ 𝓝 u :=
      ((Homeomorph.mulLeft u).isOpenMap _ hχ_open).mem_nhds ⟨1, χ.ker.one_mem, mul_one u⟩
    exact continuousAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun v ⟨k, hk, hEq⟩ ↦ by
        rw [← hEq, map_mul, MonoidHom.mem_ker.mp hk, mul_one])
  have hμR_right : ∀ (h : R → ℂ) (u : R), ∫ x : R, h (x * u) ∂μR = ∫ x : R, h x ∂μR := fun h u ↦ by
    rw [TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μR) h u, hR_uni u]
    simp
  have hint_fn : ∀ (f : compactSmoothFun G) (g : G),
      Continuous (fun x : R ↦ (χ x)⁻¹ * (f : G → ℂ) ((x : G) * g)) ∧
      HasCompactSupport (fun x : R ↦ (χ x)⁻¹ * (f : G → ℂ) ((x : G) * g)) := fun f g ↦ by
    refine ⟨(hχ_cont.inv₀ hχ_ne_zero).mul
        (f.2.1.continuous.comp (continuous_subtype_val.mul continuous_const)), ?_⟩
    have hcomp_pre : IsCompact ((Subtype.val : R → G) ⁻¹'
        ((Homeomorph.mulRight g) ⁻¹' tsupport (f : G → ℂ))) :=
      hR_closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
        ((Homeomorph.mulRight g).isCompact_preimage.mpr f.2.2)
    refine HasCompactSupport.of_support_subset_isCompact hcomp_pre fun x hx ↦ ?_
    have hne : (f : G → ℂ) ((x : G) * g) ≠ 0 := fun h0 ↦ hx (by simp [h0])
    exact subset_tsupport (f : G → ℂ) hne
  let Af : compactSmoothFun G → G → ℂ := fun f g ↦
    ∫ x : R, (χ x)⁻¹ * (f : G → ℂ) ((x : G) * g) ∂μR
  have hAf_mem : ∀ f : compactSmoothFun G,
      Af f ∈ Representation.compactSmoothIndSubmodule R (charRep χ) := fun f ↦ by
    obtain ⟨U, _, hU_inv⟩ := exists_compactOpenSubgroup_rightInv_of_compactSmoothFun f
    refine ⟨⟨fun u g ↦ ?_, U, fun v hv g ↦ ?_⟩,
      tsupport (f : G → ℂ), f.2.2, fun g hg ↦ ?_⟩
    · change ∫ x : R, (χ x)⁻¹ * (f : G → ℂ) ((x : G) * ((u : G) * g)) ∂μR =
        χ u * ∫ x : R, (χ x)⁻¹ * (f : G → ℂ) ((x : G) * g) ∂μR
      rw [← hμR_right (fun x : R ↦ (χ x)⁻¹ * (f : G → ℂ) ((x : G) * g)) u, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      simp only [Subgroup.coe_mul, mul_assoc, map_mul, mul_inv]
      have hχu := hχ_ne_zero u
      field_simp [hχu]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_assoc, hU_inv v hv]
    · by_contra hnot
      refine hg (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_))
      dsimp only
      have h0 : (f : G → ℂ) ((x : G) * g) = 0 := Function.notMem_support.mp fun hm ↦
        hnot (Set.mem_mul.mpr ⟨(x⁻¹ : R).1, x⁻¹.2, (x : G) * g, subset_tsupport _ hm, by
          change (x : G)⁻¹ * ((x : G) * g) = g; group⟩)
      rw [h0, mul_zero]; rfl
  let A : compactSmoothFun G →ₗ[ℂ] Representation.compactSmoothIndSubmodule R (charRep χ) :=
    { toFun f := ⟨Af f, hAf_mem f⟩
      map_add' f₁ f₂ := Subtype.ext (funext fun g ↦ by
        change ∫ x : R, (χ x)⁻¹ * ((f₁ : G → ℂ) ((x : G) * g) + (f₂ : G → ℂ) ((x : G) * g)) ∂μR =
          (∫ x : R, (χ x)⁻¹ * (f₁ : G → ℂ) ((x : G) * g) ∂μR) +
          (∫ x : R, (χ x)⁻¹ * (f₂ : G → ℂ) ((x : G) * g) ∂μR)
        simp_rw [mul_add]
        exact integral_add
          ((hint_fn f₁ g).1.integrable_of_hasCompactSupport (hint_fn f₁ g).2)
          ((hint_fn f₂ g).1.integrable_of_hasCompactSupport (hint_fn f₂ g).2))
      map_smul' c f := Subtype.ext (funext fun g ↦ by
        change ∫ x : R, (χ x)⁻¹ * (c * (f : G → ℂ) ((x : G) * g)) ∂μR =
          c * ∫ x : R, (χ x)⁻¹ * (f : G → ℂ) ((x : G) * g) ∂μR
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)) }
  have hA_eq : ∀ (u : R) (g : G) (f : compactSmoothFun G),
      A (leftTranslateCompactSmooth (u : G) (rightTranslateCompactSmooth g f)) =
        (χ u)⁻¹ • cIndChar G R χ g (A f) := fun u g f ↦ by
    apply Subtype.ext; funext y
    change ∫ x : R, (χ x)⁻¹ * (f : G → ℂ) ((u : G)⁻¹ * ((x : G) * y) * g) ∂μR =
      (χ u)⁻¹ * ∫ x : R, (χ x)⁻¹ * (f : G → ℂ) ((x : G) * (y * g)) ∂μR
    rw [← integral_const_mul, ← integral_mul_left_eq_self (μ := μR)
      (fun x : R ↦ (χ u)⁻¹ * ((χ x)⁻¹ * (f : G → ℂ) ((x : G) * (y * g)))) u⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv, inv_inv, mul_inv, mul_assoc]
    have hχu := hχ_ne_zero u
    field_simp [hχu]
  have hA_surj : Function.Surjective A := by
    intro φ
    obtain ⟨U, hU_comp, m, s, w, hw, rfl⟩ := exists_finset_elemSection_sum R φ
    suffices h_each : ∀ i : Fin m, ∃ f : compactSmoothFun G,
        A f = elemSection R (charRep χ) (s i) U hU_comp (w i) (hw i) by
      choose fi hfi using h_each
      exact ⟨∑ i : Fin m, fi i, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hfi i⟩
    intro i
    by_cases hwi : w i = 0
    · refine ⟨0, ?_⟩
      rw [map_zero]; apply Subtype.ext; funext g
      change (0 : ℂ) = (elemSection R (charRep χ) (s i) U hU_comp (w i) (hw i) : G → ℂ) g
      by_cases hex : ∃ (k : R) (u : U), (k : G) * s i * (u : G) = g
      · obtain ⟨k, u, rfl⟩ := hex
        rw [elemSection_apply_mul, hwi, map_zero]
      · rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex]
    · have hker_U : ∀ k : R, (k : G) ∈ (fun u : G ↦ s i * u * (s i)⁻¹) '' (U : Set G) → χ k = 1 :=
        fun k hk ↦ by
          have h := hw i k hk
          simp only [charRep_apply] at h
          exact mul_right_cancel₀ hwi (by simpa using h)
      let S₀ : Set R := (Subtype.val : R → G) ⁻¹' ((fun u : G ↦ s i * u * (s i)⁻¹) '' (U : Set G))
      have hS₀_open : IsOpen S₀ :=
        (((Homeomorph.mulLeft (s i)).trans (Homeomorph.mulRight (s i)⁻¹)).isOpenMap _
          U.isOpen).preimage continuous_subtype_val
      have hS₀_comp : IsCompact S₀ :=
        hR_closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
          (hU_comp.image ((continuous_const_mul (s i)).mul_const (s i)⁻¹))
      have hS₀_pos : (0 : ℝ≥0∞) < μR S₀ := hS₀_open.measure_pos μR ⟨1, 1, U.one_mem, by simp⟩
      have hS₀_lt_top : μR S₀ < ⊤ := hS₀_comp.measure_lt_top
      have hvol_pos : (0 : ℝ) < μR.real S₀ := ENNReal.toReal_pos hS₀_pos.ne' hS₀_lt_top.ne
      let c : ℂ := w i / (μR.real S₀ : ℂ)
      refine ⟨c • cosetIndicatorCompactSmooth (s i) U hU_comp, ?_⟩
      apply Subtype.ext; funext g
      change ∫ x : R, (χ x)⁻¹ * (c * ((fun u : G ↦ s i * u) '' (U : Set G)).indicator
        (fun _ ↦ (1 : ℂ)) ((x : G) * g)) ∂μR =
        (elemSection R (charRep χ) (s i) U hU_comp (w i) (hw i) : G → ℂ) g
      by_cases hex : ∃ (k : R) (u : U), (k : G) * s i * (u : G) = g
      · obtain ⟨k, u, rfl⟩ := hex
        rw [elemSection_apply_mul]
        rw [← hμR_right (fun x : R ↦ (χ x)⁻¹ * (c * ((fun v : G ↦ s i * v) '' (U : Set G)).indicator
          (fun _ ↦ (1 : ℂ)) ((x : G) * ((k : G) * s i * (u : G))))) k⁻¹]
        have harg : ∀ x : R,
            (χ (x * k⁻¹))⁻¹ * (c * ((fun v : G ↦ s i * v) '' (U : Set G)).indicator
              (fun _ ↦ (1 : ℂ)) (((x * k⁻¹ : R) : G) * ((k : G) * s i * (u : G)))) =
            S₀.indicator (fun _ ↦ χ k * c) x := fun x ↦ by
          have hmul :
              ((x * k⁻¹ : R) : G) * ((k : G) * s i * (u : G)) = (x : G) * s i * (u : G) := by
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
          rw [hmul]
          have hiff : (x : G) * s i * (u : G) ∈ (fun v : G ↦ s i * v) '' (U : Set G) ↔ x ∈ S₀ := by
            constructor
            · rintro ⟨v, hvU, heq⟩
              have heq' : s i * v = (x : G) * s i * (u : G) := heq
              refine ⟨v * (u : G)⁻¹, U.mul_mem hvU (U.inv_mem u.2), ?_⟩
              calc s i * (v * (u : G)⁻¹) * (s i)⁻¹
                  = (s i * v) * (u : G)⁻¹ * (s i)⁻¹ := by group
                _ = ((x : G) * s i * (u : G)) * (u : G)⁻¹ * (s i)⁻¹ := by rw [heq']
                _ = (x : G) := by group
            · rintro ⟨v, hvU, heq⟩
              have heq' : s i * v * (s i)⁻¹ = (x : G) := heq
              refine ⟨v * (u : G), U.mul_mem hvU u.2, ?_⟩
              calc s i * (v * (u : G)) = (s i * v * (s i)⁻¹) * s i * (u : G) := by group
                _ = (x : G) * s i * (u : G) := by rw [heq']
          by_cases hx : x ∈ S₀
          · have h1 : χ x = 1 := hker_U x hx
            rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx, map_mul, map_inv, h1,
              one_mul, inv_inv, mul_one]
          · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx, mul_zero,
              mul_zero]
        simp_rw [harg]
        rw [integral_indicator hS₀_open.measurableSet, setIntegral_const, Complex.real_smul]
        change (μR.real S₀ : ℂ) * (χ k * (w i / (μR.real S₀ : ℂ))) = χ k * w i
        have hne : (μR.real S₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol_pos.ne'
        field_simp [hne]
      · rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hnot : (x : G) * g ∉ (fun u : G ↦ s i * u) '' (U : Set G) := by
          rintro ⟨v, hvU, heq⟩
          have heq' : s i * v = (x : G) * g := heq
          refine hex ⟨x⁻¹, ⟨v, hvU⟩, ?_⟩
          change (x : G)⁻¹ * s i * v = g
          rw [mul_assoc, heq', inv_mul_cancel_left]
        rw [Set.indicator_of_notMem hnot, mul_zero, mul_zero]; rfl
  exact ⟨A, hA_surj, hA_eq⟩

/-- Vanishing of $\mathrm{Hom}_H(\mathrm{c\text{-}Ind}_R^{\mathrm{GL}_r(F)} \chi, \mathbf{1})$
from vanishing of $(R, \chi^{-1})$-left, $H$-right equivariant distributions on
$C_c^\infty(\mathrm{GL}_r(F))$. -/
theorem homSpace_cInd_eq_zero_of_all_distributions_vanish {r : ℕ}
    (R H : Subgroup (GL (Fin r) F)) (hR_closed : IsClosed (R : Set (GL (Fin r) F)))
    (hR_uni : let _ : LocallyCompactSpace R := hR_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup R)
    (χ : R →* ℂ) (hχ_open : IsOpen (χ.ker : Set R))
    (hD_vanish : ∀ D : SmoothDistribution (GL (Fin r) F),
      (∀ (u : R) (h : H) (f : compactSmoothFun (GL (Fin r) F)),
        D (leftTranslateCompactSmooth (u : GL (Fin r) F)
          (rightTranslateCompactSmooth (h : GL (Fin r) F) f)) = (χ u)⁻¹ * D f) → D = 0) :
    Subsingleton (HomSpace H (cIndChar (GL (Fin r) F) R χ) 1) := by
  obtain ⟨A, hA_surj, hA_eq⟩ := cInd_averaging_surjective R hR_closed hR_uni χ hχ_open
  exact homSpace_cInd_eq_zero_of_distribution_vanish R H χ A hA_surj
    (fun u h f ↦ hA_eq u (h : GL (Fin r) F) f) hD_vanish

end AveragingSurjectivity


/-! ### Section 6: Modular character, clopen indicators, and conjugated compact open subgroups -/

section FrobeniusHelpers

/-- Complex-valued modular character $p \mapsto (\delta_K(p) : \mathbb{C})$ of a locally compact
group $K$. -/
noncomputable def modularCharComplex (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] : K →* ℂ where
  toFun k := ((Measure.modularCharacter k : ℝ) : ℂ)
  map_one' := by simp
  map_mul' _ _ := by simp

@[simp, grind =] lemma modularCharComplex_apply {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] (k : K) :
    modularCharComplex K k = ((Measure.modularCharacter k : ℝ) : ℂ) := rfl

/-- The modular character of a locally compact group takes strictly positive real values. -/
lemma modularCharacter_pos_real {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] (k : K) :
    (0 : ℝ) < (Measure.modularCharacter k : ℝ) := by
  have hne : (Measure.modularCharacter k : ℝ) ≠ 0 := by
    intro h0
    have hmul := TauCeti.modularCharacter_mul_inv k
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact lt_of_le_of_ne (NNReal.coe_nonneg _) hne.symm

/-- On any compact subgroup $C$ of a locally compact Hausdorff group $K$, the ambient modular
character $\delta_K$ is identically $1$. -/
lemma modularCharacter_eq_one_of_mem_compactSubgroup {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    {C : Subgroup K} (hC : IsCompact (C : Set K)) {k : K} (hk : k ∈ C) :
    Measure.modularCharacter k = 1 := by
  have hreal : (Measure.modularCharacter k : ℝ) = 1 := by
    have hcont : Continuous (fun x : K ↦ (Measure.modularCharacter x : ℝ)) :=
      NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter
    obtain ⟨M, hM⟩ := (hC.image hcont).bddAbove
    by_contra hne
    have hpos : (0 : ℝ) < (Measure.modularCharacter k : ℝ) := modularCharacter_pos_real k
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt1 : (1 : ℝ) < (Measure.modularCharacter k⁻¹ : ℝ) := by
        have hmul := TauCeti.modularCharacter_mul_inv k
        nlinarith
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt1
      have hpow : (Measure.modularCharacter (k⁻¹ ^ n) : ℝ) ≤ M :=
        hM ⟨k⁻¹ ^ n, C.pow_mem (C.inv_mem hk) n, rfl⟩
      rw [map_pow, NNReal.coe_pow] at hpow
      linarith
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt
      have hpow : (Measure.modularCharacter (k ^ n) : ℝ) ≤ M :=
        hM ⟨k ^ n, C.pow_mem hk n, rfl⟩
      rw [map_pow, NNReal.coe_pow] at hpow
      linarith
  exact NNReal.coe_injective (by simpa using hreal)

/-- The indicator function of a clopen set with a constant value is continuous. -/
lemma continuous_indicator_const_of_isClopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero Y] {E : Set X} (hE : IsClopen E) (c : Y) :
    Continuous (E.indicator fun _ ↦ c) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ E
  · refine (continuousAt_const (y := c)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hE.2.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _)
  · refine (continuousAt_const (y := (0 : Y))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hE.1.isOpen_compl.mem_nhds hx) fun y hy ↦
        Set.indicator_of_notMem hy _)

/-- For a compact open subgroup $U \le S$ and a closed subgroup $K \le S$, the subgroup
$K \cap U$ is open and compact in $K$, with finite positive left Haar measure. -/
lemma subgroup_inter_open_compact_measure {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S]
    {K : Subgroup S} (hK : IsClosed (K : Set S)) (U : OpenSubgroup S)
    (hU_comp : IsCompact (U : Set S)) :
    let _ : LocallyCompactSpace K := hK.locallyCompactSpace
    let _ : MeasurableSpace K := borel K
    have _ : BorelSpace K := ⟨rfl⟩
    let KU : Set K := (Subtype.val : K → S) ⁻¹' (U : Set S)
    IsOpen KU ∧ IsCompact KU ∧ (0 : ℝ) < (Measure.haar : Measure K).real KU := by
  have _ : LocallyCompactSpace K := hK.locallyCompactSpace
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let KU : Set K := (Subtype.val : K → S) ⁻¹' (U : Set S)
  have hopen : IsOpen KU := U.isOpen.preimage continuous_subtype_val
  have hcomp : IsCompact KU :=
    hK.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hU_comp
  have hpos : (0 : ℝ≥0∞) < (Measure.haar : Measure K) KU :=
    hopen.measure_pos Measure.haar ⟨1, U.one_mem⟩
  exact ⟨hopen, hcomp, ENNReal.toReal_pos hpos.ne' hcomp.measure_lt_top.ne⟩

/-- For any smooth vector $w$ of a smooth representation $\tau$ of a subgroup $K$ of a locally
profinite group $S$, there is a compact open subgroup $U \le S$ such that $K \cap U$ fixes $w$. -/
lemma exists_compactOpenSubgroup_fixing_vector {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
    [AddCommGroup W] [Module ℂ W] {K : Subgroup S} {τ : Representation ℂ K W} (hτ : τ.IsSmooth)
    (w : W) :
    ∃ U : OpenSubgroup S, IsCompact (U : Set S) ∧
      ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) → τ k w = w := by
  obtain ⟨V, hV⟩ := Representation.isSmooth_iff.mp hτ w
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp V.isOpen
  have h1O : (1 : S) ∈ O := by
    have : (1 : K) ∈ (Subtype.val : K → S) ⁻¹' O := by rw [hO_eq]; exact V.one_mem
    exact this
  obtain ⟨U, hU_cs, hU_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (hO_open.mem_nhds h1O)
  refine ⟨U, isCompact_iff_compactSpace.mpr hU_cs, fun k ⟨u, huU, hku⟩ ↦ ?_⟩
  have hkO : (k : S) ∈ O := by
    have hku' : u = (k : S) := by simpa using hku
    exact hU_sub (hku' ▸ huU)
  have hkV : k ∈ V := by
    have : k ∈ (Subtype.val : K → S) ⁻¹' O := hkO
    rwa [hO_eq] at this
  exact hV k hkV

end FrobeniusHelpers

/-! ### Section 7: Double-coset refinement identity and elementary-section translations -/

section RefinementAndTranslations

/-- Finite right-coset quotient helper: an open subgroup of a compact topological group has finite
right-coset space. -/
lemma finite_rightRel_of_compactSpace_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    Finite (Quotient (QuotientGroup.rightRel H)) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G ↦ (fun h : G ↦ h * g) '' (H : Set G))
    (fun g ↦ (Homeomorph.mulRight g).isOpenMap _ hH)
    fun g _ ↦ Set.mem_iUnion.mpr ⟨g, 1, H.one_mem, one_mul g⟩
  refine Finite.of_surjective (fun x : t ↦ Quotient.mk (QuotientGroup.rightRel H) x.1) fun q ↦ ?_
  induction q using Quotient.inductionOn with | h g =>
  rcases Set.mem_iUnion₂.mp (ht (Set.mem_univ g)) with ⟨x, hxt, v, hv, hvx⟩
  refine ⟨⟨x, hxt⟩, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
  have hv' : g * x⁻¹ = v := by rw [← hvx]; group
  rwa [hv']

/-- **Double-coset refinement identity**: for compact open subgroups $U' \le U$ of a locally
compact Hausdorff group $S$ and a closed subgroup $K \le S$, summing right translates of
`elemSection K τ 1 U' hU'_comp w hw'` over right-coset representatives of $U' \backslash U$ yields
$n \cdot \text{elemSection}\ K\ \tau\ 1\ U\ hU\_comp\ w\ hw$, where
$\mu_S(U) = m \cdot \mu_S(U')$ and $\mu_K(K \cap U) = n \cdot \mu_K(K \cap U')$. -/
lemma elemSection_refine_sum {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S]
    [AddCommGroup W] [Module ℂ W] {K : Subgroup S} (hK : IsClosed (K : Set S))
    {τ : Representation ℂ K W} {U U' : OpenSubgroup S} (hU'_le : (U' : Set S) ⊆ (U : Set S))
    (hU_comp : IsCompact (U : Set S)) (hU'_comp : IsCompact (U' : Set S))
    (w : W) (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
      τ k w = w) :
    let _ : LocallyCompactSpace K := hK.locallyCompactSpace
    let _ : MeasurableSpace S := borel S
    let _ : MeasurableSpace K := borel K
    have _ : BorelSpace S := ⟨rfl⟩
    have _ : BorelSpace K := ⟨rfl⟩
    have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) →
        τ k w = w := fun k ⟨u, hu, hku⟩ ↦ hw k ⟨u, hU'_le hu, hku⟩
    ∃ (m n : ℕ) (r : Fin m → S),
      (Measure.haar : Measure S).real (U : Set S) =
        (m : ℝ) * (Measure.haar : Measure S).real (U' : Set S) ∧
      (Measure.haar : Measure K).real ((Subtype.val : K → S) ⁻¹' (U : Set S)) =
        (n : ℝ) * (Measure.haar : Measure K).real ((Subtype.val : K → S) ⁻¹' (U' : Set S)) ∧
      (∑ i : Fin m, Representation.compactSmoothInd K τ (r i)
        (elemSection K τ 1 U' hU'_comp w hw')) =
        (n : ℂ) • elemSection K τ 1 U hU_comp w hw := by
  classical
  intro _ _ _ _ _ hw'
  let μS : Measure S := Measure.haar
  let μK : Measure K := Measure.haar
  have hKU_info := subgroup_inter_open_compact_measure hK U hU_comp
  have hKU'_info := subgroup_inter_open_compact_measure hK U' hU'_comp
  let U'_sub : Subgroup U := U'.toSubgroup.subgroupOf U.toSubgroup
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  have _ : Finite (Quotient (QuotientGroup.rightRel U'_sub)) :=
    finite_rightRel_of_compactSpace_of_isOpen (U'.isOpen.preimage continuous_subtype_val)
  have _ : Fintype (Quotient (QuotientGroup.rightRel U'_sub)) := Fintype.ofFinite _
  let m : ℕ := Fintype.card (Quotient (QuotientGroup.rightRel U'_sub))
  let eU : Fin m ≃ Quotient (QuotientGroup.rightRel U'_sub) := (Fintype.equivFin _).symm
  let repU : Quotient (QuotientGroup.rightRel U'_sub) → U := Quotient.out
  let r : Fin m → S := fun i ↦ (repU (eU i) : S)⁻¹
  let KU_sg : Subgroup K := U.toSubgroup.subgroupOf K
  let KU'_sg : Subgroup KU_sg := (U'.toSubgroup.subgroupOf K).subgroupOf KU_sg
  have _ : CompactSpace KU_sg := isCompact_iff_compactSpace.mp hKU_info.2.1
  have _ : Finite (Quotient (QuotientGroup.rightRel KU'_sg)) :=
    finite_rightRel_of_compactSpace_of_isOpen (hKU'_info.1.preimage continuous_subtype_val)
  have _ : Fintype (Quotient (QuotientGroup.rightRel KU'_sg)) := Fintype.ofFinite _
  let n : ℕ := Fintype.card (Quotient (QuotientGroup.rightRel KU'_sg))
  have hU_mod : ∀ u : U, Measure.modularCharacter (u : S) = 1 := fun u ↦
    modularCharacter_eq_one_of_mem_compactSubgroup (C := U.toSubgroup) hU_comp u.2
  have hKU_mod : ∀ k : KU_sg, Measure.modularCharacter (k : K) = 1 := fun k ↦
    modularCharacter_eq_one_of_mem_compactSubgroup (C := KU_sg) hKU_info.2.1 k.2
  have hμS_eq : μS.real (U : Set S) = (m : ℝ) * μS.real (U' : Set S) := by
    have hunion : (U : Set S) = ⋃ q : Quotient (QuotientGroup.rightRel U'_sub),
        (fun v : S ↦ v * (repU q : S)) '' (U' : Set S) := by
      ext x; constructor
      · intro hx
        let q := Quotient.mk (QuotientGroup.rightRel U'_sub) (⟨x, hx⟩ : U)
        have hrel : (⟨x, hx⟩ : U) * (repU q)⁻¹ ∈ U'_sub :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
        refine Set.mem_iUnion.mpr ⟨q, x * (repU q : S)⁻¹, hrel, inv_mul_cancel_right _ _⟩
      · rintro ⟨_, ⟨q, rfl⟩, v, hv, rfl⟩; exact U.mul_mem (hU'_le hv) (repU q).2
    have hdisj : Pairwise (Function.onFun Disjoint
        fun q : Quotient (QuotientGroup.rightRel U'_sub) ↦
        (fun v : S ↦ v * (repU q : S)) '' (U' : Set S)) := by
      intro q₁ q₂ hne; refine Set.disjoint_left.mpr ?_
      rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hEq⟩
      dsimp only at hEq
      apply hne; rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      change ((repU q₂ : S) * (repU q₁ : S)⁻¹) ∈ U'
      have hrel : (repU q₂ : S) * (repU q₁ : S)⁻¹ = v₂⁻¹ * v₁ := by
        calc (repU q₂ : S) * (repU q₁ : S)⁻¹
            = v₂⁻¹ * (v₂ * (repU q₂ : S)) * (repU q₁ : S)⁻¹ := by group
          _ = v₂⁻¹ * (v₁ * (repU q₁ : S)) * (repU q₁ : S)⁻¹ := by rw [hEq]
          _ = v₂⁻¹ * v₁ := by group
      rw [hrel]; exact U'.mul_mem (U'.inv_mem hv₂) hv₁
    rw [Measure.real, hunion, measure_iUnion hdisj
      (fun q ↦ ((Homeomorph.mulRight (repU q : S)).isOpenMap _ U'.isOpen).measurableSet)]
    have hterm : ∀ q : Quotient (QuotientGroup.rightRel U'_sub),
        μS ((fun v : S ↦ v * (repU q : S)) '' (U' : Set S)) = μS (U' : Set S) := fun q ↦ by
      have himg : (fun v : S ↦ v * (repU q : S)) '' (U' : Set S) =
          (fun v : S ↦ v * (repU q : S)⁻¹) ⁻¹' (U' : Set S) := by
        ext x; constructor
        · rintro ⟨v, hv, rfl⟩; simpa using hv
        · intro hx; exact ⟨x * (repU q : S)⁻¹, hx, inv_mul_cancel_right _ _⟩
      rw [himg, ← Measure.map_apply (continuous_mul_const _).measurable U'.isOpen.measurableSet,
        Measure.map_right_mul_eq_modularCharacter_smul_of_regular (μ := μS) (repU q : S)⁻¹,
        map_inv, hU_mod (repU q), inv_one]; simp
    simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  have hμK_eq : μK.real ((Subtype.val : K → S) ⁻¹' (U : Set S)) =
      (n : ℝ) * μK.real ((Subtype.val : K → S) ⁻¹' (U' : Set S)) := by
    let repK : Quotient (QuotientGroup.rightRel KU'_sg) → KU_sg := Quotient.out
    have hunion : (Subtype.val : K → S) ⁻¹' (U : Set S) =
        ⋃ q : Quotient (QuotientGroup.rightRel KU'_sg),
          (fun v : K ↦ v * (repK q : K)) '' ((Subtype.val : K → S) ⁻¹' (U' : Set S)) := by
      ext k; constructor
      · intro hk
        let q := Quotient.mk (QuotientGroup.rightRel KU'_sg) (⟨k, hk⟩ : KU_sg)
        have hrel : (⟨k, hk⟩ : KU_sg) * (repK q)⁻¹ ∈ KU'_sg :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
        refine Set.mem_iUnion.mpr ⟨q, k * (repK q : K)⁻¹, hrel, inv_mul_cancel_right _ _⟩
      · rintro ⟨_, ⟨q, rfl⟩, v, hv, rfl⟩; exact U.mul_mem (hU'_le hv) (repK q).2
    have hdisj : Pairwise (Function.onFun Disjoint
        fun q : Quotient (QuotientGroup.rightRel KU'_sg) ↦
        (fun v : K ↦ v * (repK q : K)) '' ((Subtype.val : K → S) ⁻¹' (U' : Set S))) := by
      intro q₁ q₂ hne; refine Set.disjoint_left.mpr ?_
      rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hEq⟩
      dsimp only at hEq
      apply hne; rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      change (((repK q₂ : K) * (repK q₁ : K)⁻¹ : K) : S) ∈ U'
      have hrel : (repK q₂ : K) * (repK q₁ : K)⁻¹ = v₂⁻¹ * v₁ := by
        calc (repK q₂ : K) * (repK q₁ : K)⁻¹
            = v₂⁻¹ * (v₂ * (repK q₂ : K)) * (repK q₁ : K)⁻¹ := by group
          _ = v₂⁻¹ * (v₁ * (repK q₁ : K)) * (repK q₁ : K)⁻¹ := by rw [hEq]
          _ = v₂⁻¹ * v₁ := by group
      rw [hrel]; exact U'.mul_mem (U'.inv_mem hv₂) hv₁
    rw [Measure.real, hunion, measure_iUnion hdisj
      (fun q ↦ ((Homeomorph.mulRight (repK q : K)).isOpenMap _ hKU'_info.1).measurableSet)]
    have hterm : ∀ q : Quotient (QuotientGroup.rightRel KU'_sg),
        μK ((fun v : K ↦ v * (repK q : K)) '' ((Subtype.val : K → S) ⁻¹' (U' : Set S))) =
          μK ((Subtype.val : K → S) ⁻¹' (U' : Set S)) := fun q ↦ by
      have himg : (fun v : K ↦ v * (repK q : K)) '' ((Subtype.val : K → S) ⁻¹' (U' : Set S)) =
          (fun v : K ↦ v * (repK q : K)⁻¹) ⁻¹' ((Subtype.val : K → S) ⁻¹' (U' : Set S)) := by
        ext x; constructor
        · rintro ⟨v, hv, rfl⟩; simpa using hv
        · intro hx; exact ⟨x * (repK q : K)⁻¹, hx, inv_mul_cancel_right _ _⟩
      rw [himg, ← Measure.map_apply (continuous_mul_const _).measurable hKU'_info.1.measurableSet,
        Measure.map_right_mul_eq_modularCharacter_smul_of_regular (μ := μK) (repK q : K)⁻¹,
        map_inv, hKU_mod (repK q), inv_one]; simp
    simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  refine ⟨m, n, r, hμS_eq, hμK_eq, ?_⟩
  apply Subtype.ext; funext g
  have hsum_ev :
      ((∑ i : Fin m, Representation.compactSmoothInd K τ (r i)
        (elemSection K τ 1 U' hU'_comp w hw') :
        Representation.compactSmoothIndSubmodule K τ) : S → W) g =
      ∑ i : Fin m, (elemSection K τ 1 U' hU'_comp w hw' : S → W) (g * r i) := by
    let ev : Representation.compactSmoothIndSubmodule K τ →+ W :=
      { toFun φ := (φ : S → W) g, map_zero' := rfl, map_add' _ _ := rfl }
    exact map_sum ev _ Finset.univ
  rw [hsum_ev]
  change ∑ i : Fin m, (elemSection K τ 1 U' hU'_comp w hw' : S → W) (g * (repU (eU i) : S)⁻¹) =
    (n : ℂ) • (elemSection K τ 1 U hU_comp w hw : S → W) g
  rw [Equiv.sum_comp eU fun q ↦
    (elemSection K τ 1 U' hU'_comp w hw' : S → W) (g * (repU q : S)⁻¹)]
  by_cases hex : ∃ (k : K) (u : U), (k : S) * (1 : S) * (u : S) = g
  · obtain ⟨k, u, rfl⟩ := hex
    rw [elemSection_apply_mul]
    let Q := Quotient (QuotientGroup.rightRel U'_sub)
    let hit : Finset Q := Finset.univ.filter fun q ↦
      ∃ (k' : K) (u' : U'),
        (k' : S) * (1 : S) * (u' : S) = (k : S) * (1 : S) * (u : S) * (repU q : S)⁻¹
    have hval : ∀ q : Q, (elemSection K τ 1 U' hU'_comp w hw' : S → W)
        ((k : S) * (1 : S) * (u : S) * (repU q : S)⁻¹) = if q ∈ hit then τ k w else 0 := fun q ↦ by
      by_cases hq : q ∈ hit
      · rw [ite_eq_left hq]
        obtain ⟨k', u', hEq⟩ := (Finset.mem_filter.mp hq).2
        rw [← hEq, elemSection_apply_mul]
        have hk_rel : ((k⁻¹ * k' : K) : S) = (u : S) * (repU q : S)⁻¹ * (u' : S)⁻¹ := by
          change (k : S)⁻¹ * (k' : S) = (u : S) * (repU q : S)⁻¹ * (u' : S)⁻¹
          calc (k : S)⁻¹ * (k' : S)
              = (k : S)⁻¹ * ((k' : S) * 1 * (u' : S)) * (u' : S)⁻¹ := by group
            _ = (k : S)⁻¹ * ((k : S) * 1 * (u : S) * (repU q : S)⁻¹) * (u' : S)⁻¹ := by rw [hEq]
            _ = (u : S) * (repU q : S)⁻¹ * (u' : S)⁻¹ := by group
        have hk_in_U : ((k⁻¹ * k' : K) : S) ∈ (U : Set S) := by
          rw [hk_rel]
          exact U.mul_mem (U.mul_mem u.2 (U.inv_mem (repU q).2)) (U.inv_mem (hU'_le u'.2))
        have hfix : τ (k⁻¹ * k') w = w := hw (k⁻¹ * k') ⟨_, hk_in_U, by simp⟩
        calc τ k' w = τ k (τ (k⁻¹ * k') w) := by
              rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
          _ = τ k w := by rw [hfix]
      · rw [ite_eq_right hq]
        exact elemSection_apply_of_notMem _ _ _ _ _ _ _ fun h ↦
          hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
    simp_rw [hval, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    have hhit_iff : ∀ q : Q, q ∈ hit ↔ ∃ k₀ : KU_sg,
        Quotient.mk (QuotientGroup.rightRel U'_sub) ((⟨(k₀ : S), k₀.2⟩ : U) * u) = q := fun q ↦ by
      rw [Finset.mem_filter]; refine ⟨fun ⟨_, k', u', hEq⟩ ↦ ?_, ?_⟩
      · have hk₀_val : ((k'⁻¹ * k : K) : S) = (u' : S) * (repU q : S) * (u : S)⁻¹ := by
          change (k' : S)⁻¹ * (k : S) = (u' : S) * (repU q : S) * (u : S)⁻¹
          calc (k' : S)⁻¹ * (k : S)
              = (k' : S)⁻¹ * ((k : S) * 1 * (u : S) * (repU q : S)⁻¹) *
                  (repU q : S) * (u : S)⁻¹ := by
                group
            _ = (k' : S)⁻¹ * ((k' : S) * 1 * (u' : S)) * (repU q : S) * (u : S)⁻¹ := by rw [← hEq]
            _ = (u' : S) * (repU q : S) * (u : S)⁻¹ := by group
        have hk₀_U : ((k'⁻¹ * k : K) : S) ∈ (U : Set S) := by
          rw [hk₀_val]; exact U.mul_mem (U.mul_mem (hU'_le u'.2) (repU q).2) (U.inv_mem u.2)
        refine ⟨⟨k'⁻¹ * k, hk₀_U⟩, ?_⟩
        rw [← Quotient.out_eq q]
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        change (repU q : S) * (((k'⁻¹ * k : K) : S) * (u : S))⁻¹ ∈ U'
        have hrel : (repU q : S) * (((k'⁻¹ * k : K) : S) * (u : S))⁻¹ = (u' : S)⁻¹ := by
          rw [hk₀_val]; group
        rw [hrel]; exact U'.inv_mem u'.2
      · rintro ⟨k₀, hq_eq⟩
        refine ⟨Finset.mem_univ q, ?_⟩
        have hrel : (repU q) * ((⟨(k₀ : S), k₀.2⟩ : U) * u)⁻¹ ∈ U'_sub :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact (hq_eq.trans (Quotient.out_eq q).symm))
        have hrel_S : (repU q : S) * ((u : S)⁻¹ * (k₀ : S)⁻¹) ∈ U' := by
          have hmem : ((repU q * ((⟨(k₀ : S), k₀.2⟩ : U) * u)⁻¹ : U) : S) ∈ U' := hrel
          change (repU q : S) * ((k₀ : S) * (u : S))⁻¹ ∈ U' at hmem
          rwa [mul_inv_rev] at hmem
        have hu'_mem : ((k₀ : S) * (u : S) * (repU q : S)⁻¹) ∈ U' := by
          have hinv := U'.inv_mem hrel_S
          rwa [show ((repU q : S) * ((u : S)⁻¹ * (k₀ : S)⁻¹))⁻¹ =
            (k₀ : S) * (u : S) * (repU q : S)⁻¹ by group] at hinv
        refine ⟨k * k₀.1⁻¹, ⟨(k₀ : S) * (u : S) * (repU q : S)⁻¹, hu'_mem⟩, ?_⟩
        change ((k : S) * (k₀ : S)⁻¹) * 1 * ((k₀ : S) * (u : S) * (repU q : S)⁻¹) =
          (k : S) * 1 * (u : S) * (repU q : S)⁻¹
        group
    let φ : Quotient (QuotientGroup.rightRel KU'_sg) → hit :=
      Quotient.lift (fun k₀ : KU_sg ↦
        ⟨Quotient.mk (QuotientGroup.rightRel U'_sub) ((⟨(k₀ : S), k₀.2⟩ : U) * u),
          (hhit_iff _).mpr ⟨k₀, rfl⟩⟩) fun k₁ k₂ hrel ↦ Subtype.ext <| by
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        have h12 : k₂ * k₁⁻¹ ∈ KU'_sg := QuotientGroup.rightRel_apply.mp hrel
        have h12' : ((k₂ * k₁⁻¹ : KU_sg) : S) ∈ U' := h12
        change ((k₂ : S) * (u : S)) * ((k₁ : S) * (u : S))⁻¹ ∈ U'
        have hsimp : ((k₂ : S) * (u : S)) * ((k₁ : S) * (u : S))⁻¹ = ((k₂ * k₁⁻¹ : KU_sg) : S) := by
          change ((k₂ : S) * (u : S)) * ((k₁ : S) * (u : S))⁻¹ = (k₂ : S) * (k₁ : S)⁻¹; group
        rwa [hsimp]
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun q₁ q₂ hEq ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · induction q₁ using Quotient.inductionOn with | h k₁ =>
        induction q₂ using Quotient.inductionOn with | h k₂ =>
        have hqEq : Quotient.mk (QuotientGroup.rightRel U'_sub) ((⟨(k₁ : S), k₁.2⟩ : U) * u) =
            Quotient.mk (QuotientGroup.rightRel U'_sub) ((⟨(k₂ : S), k₂.2⟩ : U) * u) :=
          congrArg Subtype.val hEq
        have hrel : ((⟨(k₂ : S), k₂.2⟩ : U) * u) * ((⟨(k₁ : S), k₁.2⟩ : U) * u)⁻¹ ∈ U'_sub :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact hqEq)
        have hrel_S : ((k₂ : S) * (u : S)) * ((k₁ : S) * (u : S))⁻¹ ∈ U' := hrel
        have hsimp : ((k₂ : S) * (u : S)) * ((k₁ : S) * (u : S))⁻¹ = ((k₂ * k₁⁻¹ : KU_sg) : S) := by
          change ((k₂ : S) * (u : S)) * ((k₁ : S) * (u : S))⁻¹ = (k₂ : S) * (k₁ : S)⁻¹; group
        rw [hsimp] at hrel_S
        exact Quotient.sound (QuotientGroup.rightRel_apply.mpr hrel_S)
      · obtain ⟨k₀, hk₀⟩ := (hhit_iff q).mp hq
        exact ⟨Quotient.mk (QuotientGroup.rightRel KU'_sg) k₀, Subtype.ext hk₀⟩
    have hcard : Fintype.card hit = n := (Fintype.card_of_bijective hφ_bij).symm
    exact_mod_cast (by simpa [Fintype.card_coe] using hcard : hit.card = n)
  · rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex, smul_zero]
    refine Finset.sum_eq_zero fun q _ ↦ elemSection_apply_of_notMem _ _ _ _ _ _ _ ?_
    rintro ⟨k, u', hEq⟩
    refine hex ⟨k, ⟨(u' : S) * (repU q : S), U.mul_mem (hU'_le u'.2) (repU q).2⟩, ?_⟩
    change (k : S) * 1 * ((u' : S) * (repU q : S)) = g
    calc (k : S) * 1 * ((u' : S) * (repU q : S))
        = ((k : S) * 1 * (u' : S)) * (repU q : S) := by group
      _ = (g * (repU q : S)⁻¹) * (repU q : S) := by rw [hEq]
      _ = g := by group

/-- Right-translating an elementary section at $1$ by $k_0 \in K$ yields the elementary section at
$1$ on $k_0 U k_0^{-1}$ with vector $\tau(k_0) w$. -/
lemma elemSection_one_conj_of_mem_subgroup {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [AddCommGroup W] [Module ℂ W] (K : Subgroup S)
    (τ : Representation ℂ K W) (k₀ : K) (U : OpenSubgroup S) (hU : IsCompact (U : Set S))
    (w : W) (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
      τ k w = w) :
    have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) ''
        (ContRepresentation.conjOpenSubgroup (k₀ : S) U : Set S) → τ k (τ k₀ w) = τ k₀ w := by
      rintro k ⟨u, huU', hku⟩
      have hku' : u = (k : S) := by simpa using hku
      have hkU' : (k : S) ∈ ContRepresentation.conjOpenSubgroup (k₀ : S) U := hku' ▸ huU'
      have hconj : (k₀ : S)⁻¹ * (k : S) * (k₀ : S) ∈ U :=
        (ContRepresentation.mem_conjOpenSubgroup_iff _ _ _).mp hkU'
      have hfix := hw (k₀⁻¹ * k * k₀) ⟨(k₀ : S)⁻¹ * (k : S) * (k₀ : S), hconj, by simp⟩
      have hgrp : k * k₀ = k₀ * (k₀⁻¹ * k * k₀) := by group
      calc τ k (τ k₀ w) = τ (k * k₀) w := by rw [← mul_apply_eq_comp, ← map_mul]
        _ = τ k₀ (τ (k₀⁻¹ * k * k₀) w) := by rw [hgrp, map_mul, mul_apply_eq_comp]
        _ = τ k₀ w := by rw [hfix]
    elemSection K τ 1 (ContRepresentation.conjOpenSubgroup (k₀ : S) U)
      (ContRepresentation.isCompact_conjOpenSubgroup (k₀ : S) hU) (τ k₀ w) hw' =
      Representation.compactSmoothInd K τ (k₀ : S) (elemSection K τ 1 U hU w hw) := by
  intro hw'
  apply Subtype.ext; funext g
  change (elemSection K τ 1 (ContRepresentation.conjOpenSubgroup (k₀ : S) U)
    (ContRepresentation.isCompact_conjOpenSubgroup (k₀ : S) hU) (τ k₀ w) hw' : S → W) g =
    (elemSection K τ 1 U hU w hw : S → W) (g * (k₀ : S))
  by_cases hex : ∃ (k : K) (u : ContRepresentation.conjOpenSubgroup (k₀ : S) U),
      (k : S) * (1 : S) * (u : S) = g
  · obtain ⟨k, u, rfl⟩ := hex
    rw [elemSection_apply_mul]
    have hu_conj : (k₀ : S)⁻¹ * (u : S) * (k₀ : S) ∈ U :=
      (ContRepresentation.mem_conjOpenSubgroup_iff _ _ _).mp u.2
    have hmul : (k : S) * (1 : S) * (u : S) * (k₀ : S) =
        ((k * k₀ : K) : S) * (1 : S) * (⟨(k₀ : S)⁻¹ * (u : S) * (k₀ : S), hu_conj⟩ : U).1 := by
      change (k : S) * 1 * (u : S) * (k₀ : S) = ((k : S) * (k₀ : S)) * 1 *
        ((k₀ : S)⁻¹ * (u : S) * (k₀ : S)); group
    rw [hmul, elemSection_apply_mul, map_mul, mul_apply_eq_comp]
  · rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex]
    symm; refine elemSection_apply_of_notMem _ _ _ _ _ _ _ ?_
    rintro ⟨k, u, hEq⟩
    have hu' :
        (k₀ : S) * (u : S) * (k₀ : S)⁻¹ ∈ ContRepresentation.conjOpenSubgroup (k₀ : S) U := by
      rw [ContRepresentation.mem_conjOpenSubgroup_iff]
      have heq : (k₀ : S)⁻¹ * ((k₀ : S) * (u : S) * (k₀ : S)⁻¹) * (k₀ : S) = (u : S) := by group
      rw [heq]; exact u.2
    refine hex ⟨k * k₀⁻¹, ⟨(k₀ : S) * (u : S) * (k₀ : S)⁻¹, hu'⟩, ?_⟩
    change ((k : S) * (k₀ : S)⁻¹) * 1 * ((k₀ : S) * (u : S) * (k₀ : S)⁻¹) = g
    calc ((k : S) * (k₀ : S)⁻¹) * 1 * ((k₀ : S) * (u : S) * (k₀ : S)⁻¹)
        = ((k : S) * 1 * (u : S)) * (k₀ : S)⁻¹ := by group
      _ = (g * (k₀ : S)) * (k₀ : S)⁻¹ := by rw [hEq]
      _ = g := by group

/-- Any $S$-invariant linear form
$L \in \mathrm{Hom}_S(\mathrm{c\text{-}Ind}_K^S(\tau), \mathbf{1})$ evaluates identically on
`elemSection K τ s₀ U hU w hw` and on
`elemSection K τ 1 (ContRepresentation.conjOpenSubgroup s₀ U) _ w _`. -/
lemma intertwiningMap_triv_elemSection_eq_one {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [AddCommGroup W] [Module ℂ W] {K : Subgroup S}
    {τ : Representation ℂ K W}
    (L : Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
      (charRep (1 : S →* ℂ)))
    (s₀ : S) (U : OpenSubgroup S) (hU : IsCompact (U : Set S)) (w : W)
    (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ s₀ * u * s₀⁻¹) '' (U : Set S) → τ k w = w) :
    have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) ''
        (ContRepresentation.conjOpenSubgroup s₀ U : Set S) → τ k w = w := by
      rintro k ⟨u, huU', hku⟩
      have hku' : u = (k : S) := by simpa using hku
      have hkU' : (k : S) ∈ ContRepresentation.conjOpenSubgroup s₀ U := hku' ▸ huU'
      have hconj : s₀⁻¹ * (k : S) * s₀ ∈ U :=
        (ContRepresentation.mem_conjOpenSubgroup_iff _ _ _).mp hkU'
      exact hw k ⟨s₀⁻¹ * (k : S) * s₀, hconj, by group⟩
    L (elemSection K τ s₀ U hU w hw) =
      L (elemSection K τ 1 (ContRepresentation.conjOpenSubgroup s₀ U)
        (ContRepresentation.isCompact_conjOpenSubgroup s₀ hU) w hw') := by
  intro hw'
  let U' := ContRepresentation.conjOpenSubgroup s₀ U
  have hU'_comp : IsCompact (U' : Set S) := ContRepresentation.isCompact_conjOpenSubgroup s₀ hU
  have hsec_eq : elemSection K τ s₀ U hU w hw =
      Representation.compactSmoothInd K τ s₀⁻¹ (elemSection K τ 1 U' hU'_comp w hw') := by
    apply Subtype.ext; funext g
    change (elemSection K τ s₀ U hU w hw : S → W) g =
      (elemSection K τ 1 U' hU'_comp w hw' : S → W) (g * s₀⁻¹)
    by_cases hex : ∃ (k : K) (u : U), (k : S) * s₀ * (u : S) = g
    · obtain ⟨k, u, rfl⟩ := hex
      rw [elemSection_apply_mul]
      have hu' : s₀ * (u : S) * s₀⁻¹ ∈ U' := by
        rw [ContRepresentation.mem_conjOpenSubgroup_iff]
        have heq : s₀⁻¹ * (s₀ * (u : S) * s₀⁻¹) * s₀ = (u : S) := by group
        rw [heq]; exact u.2
      have hmul : (k : S) * s₀ * (u : S) * s₀⁻¹ =
          (k : S) * (1 : S) * (⟨s₀ * (u : S) * s₀⁻¹, hu'⟩ : U').1 := by
        change (k : S) * s₀ * (u : S) * s₀⁻¹ = (k : S) * 1 * (s₀ * (u : S) * s₀⁻¹); group
      rw [hmul, elemSection_apply_mul]
    · rw [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex]
      symm; refine elemSection_apply_of_notMem _ _ _ _ _ _ _ ?_
      rintro ⟨k, u, hEq⟩
      have huU : s₀⁻¹ * (u : S) * s₀ ∈ U :=
        (ContRepresentation.mem_conjOpenSubgroup_iff _ _ _).mp u.2
      refine hex ⟨k, ⟨s₀⁻¹ * (u : S) * s₀, huU⟩, ?_⟩
      change (k : S) * s₀ * (s₀⁻¹ * (u : S) * s₀) = g
      calc (k : S) * s₀ * (s₀⁻¹ * (u : S) * s₀)
          = ((k : S) * 1 * (u : S)) * s₀ := by group
        _ = (g * s₀⁻¹) * s₀ := by rw [hEq]
        _ = g := by group
  rw [hsec_eq]
  have h := Representation.IntertwiningMap.isIntertwining
    (Representation.compactSmoothInd K τ) (charRep (1 : S →* ℂ)) L s₀⁻¹
    (elemSection K τ 1 U' hU'_comp w hw')
  simp only [charRep_apply, MonoidHom.one_apply, one_mul] at h
  exact h

end RefinementAndTranslations

end PadicGL
