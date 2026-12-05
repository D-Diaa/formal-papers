/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Pullback
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Section
public import TauCeti.Topology.Algebra.Group.Subgroup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Compactness.Compact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The Algebraic Hochschild–Serre Edge Map in Continuous Cohomology

Constructs the degree-two Hochschild–Serre edge homomorphism
$$
  \mathrm{hsEdge} : \ker\bigl(\mathrm{res}^2 : H^2_{\mathrm{cont}}(G, M) \to
  H^2_{\mathrm{cont}}(N, M)\bigr) \longrightarrow H^1_{\mathrm{cont}}\bigl(G / N,
  H^1_{\mathrm{cont}}(N, M)\bigr)
$$
directly on TauCeti's inhomogeneous complex of continuous cochains, together with a general
projected variant `hsEdgeProjectedClass` into an arbitrary topological `G ⧸ N`-module `P` via a
`G`-equivariant map `π : H¹(N, M) →+ P` (without requiring `M` to be discrete).

## Main definitions & statements

* `F1Z2`, `hsSlant`, `hsSlantCocycle`: the `F¹` cocycle filtration and degree-one slant
  contraction `n ↦ c (γ, γ⁻¹ n γ) - c (n, γ)` with cocycle, coset, and coboundary laws.
* `hsProjectedCocycle`, `hsEdgeProjectedClass`, `hsEdgeProjectedSubgroup`,
  `subgroupOfEquiv_symm_smul`, `isOpen_map_quotientMk`: projected edge map with compatible-pair
  pullback, normal-subgroup conjugation, and cochain-level corestriction naturality.
* `DiscreteNormalH1`, `hsEdgeF1`, `hsEdge`: canonical edge map for profinite `G`, closed normal
  `N`, discrete `M`, exactness `im(explicitInfl2) = ker(hsEdge)` on `ker(explicitRes2)`, and
  pullback/corestriction naturality.

## References

* G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
  (1953), 110–134, §2–§3.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. II, §1.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §8.
-/

public section

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

open TauCeti TauCeti.ContCohomology
open Subgroup (inverseConjugationHom inverseConjugationHom_apply inverseConjugationHom_smul)

universe u v w u' v'

/-! ### Section 1: The `F¹` filtration on `Z²` and the slant contraction -/

section SlantBasic

/-- Continuous `2`-cocycles on `G` vanishing identically on `N × N` (the cochain-level `F¹`
filtration on `Z²(G, M)`). -/
@[expose] def F1Z2 (G : Type u) [Group G] [TopologicalSpace G]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] (N : Subgroup G) : AddSubgroup (Z2 G M) where
  carrier := {c : Z2 G M | ∀ n₁ n₂ : N, (c : G × G → M) (n₁, n₂) = 0}
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb n₁ n₂ := by
    change (a : G × G → M) (n₁, n₂) + (b : G × G → M) (n₁, n₂) = 0
    rw [ha n₁ n₂, hb n₁ n₂, add_zero]
  neg_mem' {a} ha n₁ n₂ := by
    change -(a : G × G → M) (n₁, n₂) = 0; rw [ha n₁ n₂, neg_zero]

/-- Membership in `F1Z2` is pointwise vanishing on `N × N`. -/
theorem mem_F1Z2_iff {G : Type u} [Group G] [TopologicalSpace G]
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] {N : Subgroup G} {c : Z2 G M} :
    c ∈ F1Z2 G M N ↔ ∀ n₁ n₂ : N, (c : G × G → M) (n₁, n₂) = 0 := Iff.rfl

/-- Map a cocycle in `F1Z2 G M N` to its cohomology class in `ker (explicitRes2 G M N)`. -/
@[expose] def f1Z2ToKerRes2 {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} (c : F1Z2 G M N) :
    (explicitRes2 G M N).ker :=
  ⟨(c.1 : H2 G M), by
    rw [AddMonoidHom.mem_ker, explicitRes2_mk, H2pi_eq_zero_iff]
    refine mem_B2_iff'.2 ⟨0, continuous_const, fun n₁ n₂ => ?_⟩
    simp [cocyclesMap2_apply, c.2 n₁ n₂]⟩

/-- Underlying cohomology class of `f1Z2ToKerRes2`. -/
@[simp] theorem coe_f1Z2ToKerRes2 {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} (c : F1Z2 G M N) :
    (f1Z2ToKerRes2 c : H2 G M) = (c.1 : H2 G M) := rfl

/-- The Hochschild–Serre slant contraction of a `2`-cochain `c` at `γ : G`, evaluated on `n : N`:
`hsSlant c γ n = c (γ, γ⁻¹ * n * γ) - c (n, γ)`. -/
@[expose] def hsSlant {G₀ : Type*} [Group G₀] {M₀ : Type*} [Sub M₀] {N₀ : Subgroup G₀}
    (c : G₀ × G₀ → M₀) (γ : G₀) (n : N₀) : M₀ :=
  c (γ, γ⁻¹ * (n : G₀) * γ) - c ((n : G₀), γ)

/-- Pointwise evaluation formula for `hsSlant`. -/
@[simp] theorem hsSlant_apply {G₀ : Type*} [Group G₀] {M₀ : Type*} [Sub M₀] {N₀ : Subgroup G₀}
    (c : G₀ × G₀ → M₀) (γ : G₀) (n : N₀) :
    hsSlant (N₀ := N₀) c γ n = c (γ, γ⁻¹ * (n : G₀) * γ) - c ((n : G₀), γ) := rfl

/-- `hsSlant` coincides with the restriction of TauCeti's `inverseConjugationHomotopy2` to `N`. -/
theorem hsSlant_eq_inverseConjugationHomotopy2 {G₀ : Type*} [Group G₀] {M₀ : Type*} [Sub M₀]
    {N₀ : Subgroup G₀} (c : G₀ × G₀ → M₀) (γ : G₀) (n : N₀) :
    hsSlant (N₀ := N₀) c γ n = inverseConjugationHomotopy2 γ c (n : G₀) := by
  simp [hsSlant, inverseConjugationHomotopy2_apply]

/-- `hsSlant` vanishes on the zero cochain. -/
theorem hsSlant_zero {G₀ : Type*} [Group G₀] {M₀ : Type*} [AddCommGroup M₀]
    {N₀ : Subgroup G₀} (γ : G₀) (n : N₀) : hsSlant (N₀ := N₀) (0 : G₀ × G₀ → M₀) γ n = 0 := by
  simp [hsSlant]

/-- `hsSlant` is additive in the `2`-cochain. -/
theorem hsSlant_add {G₀ : Type*} [Group G₀] {M₀ : Type*} [AddCommGroup M₀] {N₀ : Subgroup G₀}
    (c₁ c₂ : G₀ × G₀ → M₀) (γ : G₀) (n : N₀) :
    hsSlant (N₀ := N₀) (c₁ + c₂) γ n = hsSlant (N₀ := N₀) c₁ γ n + hsSlant (N₀ := N₀) c₂ γ n := by
  simp only [hsSlant, Pi.add_apply]; abel

/-- `hsSlant` respects subtraction of `2`-cochains. -/
theorem hsSlant_sub {G₀ : Type*} [Group G₀] {M₀ : Type*} [AddCommGroup M₀] {N₀ : Subgroup G₀}
    (c₁ c₂ : G₀ × G₀ → M₀) (γ : G₀) (n : N₀) :
    hsSlant (N₀ := N₀) (c₁ - c₂) γ n = hsSlant (N₀ := N₀) c₁ γ n - hsSlant (N₀ := N₀) c₂ γ n := by
  simp only [hsSlant, Pi.sub_apply]; abel

/-- `hsSlant` respects negation of `2`-cochains. -/
theorem hsSlant_neg {G₀ : Type*} [Group G₀] {M₀ : Type*} [AddCommGroup M₀] {N₀ : Subgroup G₀}
    (c : G₀ × G₀ → M₀) (γ : G₀) (n : N₀) :
    hsSlant (N₀ := N₀) (-c) γ n = -hsSlant (N₀ := N₀) c γ n := by
  simp only [hsSlant, Pi.neg_apply]; abel

/-- For `c ∈ F1Z2 G M N`, `hsSlant c h` vanishes identically when `h ∈ N`. -/
theorem hsSlant_of_mem_N {G : Type u} [Group G] [TopologicalSpace G]
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] {N : Subgroup G} [N.Normal] (c : F1Z2 G M N) (h n : N) :
    hsSlant (N₀ := N) (c.1 : G × G → M) (h : G) n = 0 := by
  have h1 := c.2 h ⟨(h : G)⁻¹ * (n : G) * (h : G), ‹N.Normal›.conj_mem' (n : G) n.2 (h : G)⟩
  simp only [hsSlant, h1, c.2 n h, sub_self]

end SlantBasic

section SlantCohom

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

omit [ContinuousSMul G M] in
/-- For `c ∈ F1Z2 G M N` and any `γ : G`, `hsSlant c γ` is a continuous `1`-cocycle on `N`. -/
theorem hsSlant_mem_Z1 (c : F1Z2 G M N) (γ : G) :
    hsSlant (N₀ := N) (c.1 : G × G → M) γ ∈ Z1 N M := by
  have hc := mem_Z2_iff.1 c.1.2
  refine mem_Z1_iff.2 ⟨?_, ?_⟩
  · have heq : hsSlant (N₀ := N) (c.1 : G × G → M) γ =
        inverseConjugationHomotopy2 γ (c.1 : G × G → M) ∘ Subtype.val :=
      funext (hsSlant_eq_inverseConjugationHomotopy2 (c.1 : G × G → M) γ)
    rw [heq]; exact (continuous_inverseConjugationHomotopy2 γ hc.1).comp continuous_subtype_val
  · refine d1_apply_eq_zero_iff.1 (funext fun ⟨n₁, n₂⟩ => ?_)
    have hhom := congrFun
      (inverseConjugationCochainHomotopy2_of_isCocycle γ (c.1 : G × G → M) hc.2)
      ((n₁ : G), (n₂ : G))
    have hvan1 : (c.1 : G × G → M) (γ⁻¹ * (n₁ : G) * γ, γ⁻¹ * (n₂ : G) * γ) = 0 :=
      c.2 ⟨γ⁻¹ * (n₁ : G) * γ, ‹N.Normal›.conj_mem' _ n₁.2 γ⟩
          ⟨γ⁻¹ * (n₂ : G) * γ, ‹N.Normal›.conj_mem' _ n₂.2 γ⟩
    simp only [Pi.sub_apply, cochainsMap2_apply, DistribSMul.toAddMonoidHom_apply,
      MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv, hvan1, smul_zero, c.2 n₁ n₂, sub_self,
      d1_apply] at hhom
    rw [d1_apply, Pi.zero_apply]
    simpa only [Subgroup.smul_def, Subgroup.coe_mul, hsSlant_eq_inverseConjugationHomotopy2]
      using hhom.symm

/-- The continuous `1`-cocycle on `N` obtained by slant-contracting `c : F1Z2 G M N` at `γ : G`. -/
@[expose] def hsSlantCocycle (c : F1Z2 G M N) (γ : G) : Z1 N M :=
  ⟨hsSlant (N₀ := N) (c.1 : G × G → M) γ, hsSlant_mem_Z1 c γ⟩

omit [ContinuousSMul G M] in
/-- Evaluation of `hsSlantCocycle`. -/
@[simp] theorem coe_hsSlantCocycle (c : F1Z2 G M N) (γ : G) (n : N) :
    (hsSlantCocycle c γ : N → M) n =
      (c.1 : G × G → M) (γ, γ⁻¹ * (n : G) * γ) - (c.1 : G × G → M) ((n : G), γ) := rfl

omit [ContinuousSMul G M] in
/-- `hsSlantCocycle` is additive in `c : F1Z2 G M N`. -/
theorem hsSlantCocycle_add (c₁ c₂ : F1Z2 G M N) (γ : G) :
    hsSlantCocycle (c₁ + c₂) γ = hsSlantCocycle c₁ γ + hsSlantCocycle c₂ γ :=
  Subtype.ext (funext fun n => hsSlant_add (c₁.1 : G × G → M) (c₂.1 : G × G → M) γ n)

omit [ContinuousSMul G M] in
/-- `hsSlantCocycle` vanishes on `0`. -/
@[simp] theorem hsSlantCocycle_zero (γ : G) : hsSlantCocycle (0 : F1Z2 G M N) γ = 0 :=
  Subtype.ext (funext fun n => hsSlant_zero γ n)

omit [ContinuousSMul G M] in
/-- Cochain-level `γ`-cocycle identity for `hsSlant`: the crossed-homomorphism defect is the
explicit `1`-coboundary `d⁰_N (-c(γ₁, γ₂))`. -/
theorem hsSlant_mul_sub_eq_d0 (c : Z2 G M) (γ₁ γ₂ : G) (n : N) :
    γ₁ • hsSlant (N₀ := N) (c : G × G → M) γ₂ (inverseConjugationHom N γ₁ n) +
        hsSlant (N₀ := N) (c : G × G → M) γ₁ n -
        hsSlant (N₀ := N) (c : G × G → M) (γ₁ * γ₂) n =
      d0 N M (-(c : G × G → M) (γ₁, γ₂)) n := by
  have hc := (mem_Z2_iff.1 c.2).2
  set m : G := γ₁⁻¹ * (n : G) * γ₁; set r : G := γ₂⁻¹ * m * γ₂
  have hr_eq : (γ₁ * γ₂)⁻¹ * (n : G) * (γ₁ * γ₂) = r := by simp only [r, m]; group
  have h1 := hc γ₁ γ₂ r; rw [show γ₂ * r = m * γ₂ by simp only [r]; group] at h1
  have h2 := hc γ₁ m γ₂; rw [show γ₁ * m = (n : G) * γ₁ by simp only [m]; group] at h2
  have h3 := hc (n : G) γ₁ γ₂
  simp only [hsSlant, inverseConjugationHom_apply, smul_sub, d0_apply, Subgroup.smul_def,
    smul_neg, hr_eq]
  change γ₁ • (c : G × G → M) (γ₂, r) - γ₁ • (c : G × G → M) (m, γ₂) +
      ((c : G × G → M) (γ₁, m) - (c : G × G → M) ((n : G), γ₁)) -
      ((c : G × G → M) (γ₁ * γ₂, r) - (c : G × G → M) ((n : G), γ₁ * γ₂)) =
    -((n : G) • (c : G × G → M) (γ₁, γ₂)) - -(c : G × G → M) (γ₁, γ₂)
  linear_combination (norm := abel) -h1 + h2 - h3

/-- Passing to `H¹(N, M)`, the slant contraction satisfies the `1`-cocycle law in `γ : G`. -/
theorem hsSlantClass_mul (c : F1Z2 G M N) (γ₁ γ₂ : G) :
    ((hsSlantCocycle c (γ₁ * γ₂) : Z1 N M) : H1 N M) =
      γ₁ • ((hsSlantCocycle c γ₂ : Z1 N M) : H1 N M) +
        ((hsSlantCocycle c γ₁ : Z1 N M) : H1 N M) := by
  symm; rw [smul_mk, ← QuotientAddGroup.mk_add, H1pi_eq_iff]
  refine mem_B1_iff.2 ⟨-(c.1 : G × G → M) (γ₁, γ₂), fun n => ?_⟩
  have h := hsSlant_mul_sub_eq_d0 c.1 γ₁ γ₂ n; rw [d0_apply] at h
  simpa only [Pi.sub_apply, AddSubgroup.coe_add, Pi.add_apply, cocyclesMap1_apply,
    DistribSMul.toAddMonoidHom_apply, coe_hsSlantCocycle, hsSlant_apply] using h.symm

/-- For `c ∈ F1Z2 G M N`, `[hsSlantCocycle c γ] ∈ H¹(N, M)` is invariant under right `N`-cosets. -/
theorem hsSlantClass_mul_mem_N (c : F1Z2 G M N) (γ : G) (h : N) :
    ((hsSlantCocycle c (γ * (h : G)) : Z1 N M) : H1 N M) =
      ((hsSlantCocycle c γ : Z1 N M) : H1 N M) := by
  have hzero : hsSlantCocycle c (h : G) = 0 := Subtype.ext (funext fun n => hsSlant_of_mem_N c h n)
  rw [hsSlantClass_mul c γ (h : G), hzero, QuotientAddGroup.mk_zero]
  change explicitConj1 N γ 0 + _ = _; rw [map_zero, zero_add]

omit [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- Cochain-level coboundary formula for `hsSlant`. -/
theorem hsSlant_d1_eq (b : G → M) (γ : G) (n : N) :
    hsSlant (N₀ := N) (d1 G M b) γ n =
      (γ • b (inverseConjugationHom N γ n) - b n) - d0 N M (b γ) n := by
  have h := congrFun (inverseConjugationCochainHomotopy1 (K := G) (A := M) γ b) (n : G)
  simp only [Pi.sub_apply, Pi.add_apply, cochainsMap1_apply, DistribSMul.toAddMonoidHom_apply,
    MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv, d0_apply,
    inverseConjugationHomotopy1_apply] at h
  rw [hsSlant_eq_inverseConjugationHomotopy2, inverseConjugationHom_apply, d0_apply,
    Subgroup.smul_def]
  linear_combination (norm := abel) -h

/-- On a `2`-coboundary `d¹ b ∈ F1Z2 G M N`, `[hsSlantCocycle (d¹ b) γ] = γ • [b|_N] - [b|_N]`. -/
theorem hsSlantClass_d1 {b : G → M} (hb : Continuous b)
    (hbZ1 : (fun n : N => b (n : G)) ∈ Z1 N M)
    (hc : ⟨d1 G M b, B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩)⟩ ∈ F1Z2 G M N) (γ : G) :
    ((hsSlantCocycle ⟨⟨d1 G M b, B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩)⟩, hc⟩ γ : Z1 N M) :
        H1 N M) =
      γ • ((⟨fun n : N => b (n : G), hbZ1⟩ : Z1 N M) : H1 N M) -
        ((⟨fun n : N => b (n : G), hbZ1⟩ : Z1 N M) : H1 N M) := by
  rw [smul_mk, ← QuotientAddGroup.mk_sub, H1pi_eq_iff]
  refine mem_B1_iff.2 ⟨-b γ, fun n => ?_⟩
  have h := hsSlant_d1_eq b γ n; rw [d0_apply, hsSlant_apply] at h
  simp only [Pi.sub_apply, AddSubgroup.coe_sub, cocyclesMap1_apply,
    DistribSMul.toAddMonoidHom_apply, coe_hsSlantCocycle, smul_neg] at h ⊢
  linear_combination (norm := abel) -h

end SlantCohom

/-! ### Section 2: General Projected Edge Map for Arbitrary Topological Coefficients -/

section ProjectedEdge

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  {P : Type w} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [DistribMulAction (G ⧸ N) P] [ContinuousSMul (G ⧸ N) P]

/-- Descended continuous `1`-cocycle on `G ⧸ N` with values in a topological `G ⧸ N`-module `P`,
obtained by projecting `hsSlantCocycle c` through a `G`-equivariant map `π : H¹(N, M) →+ P`. -/
@[expose] noncomputable def hsProjectedCocycle (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x) (c : F1Z2 G M N)
    (hcont : Continuous fun γ : G => π ((hsSlantCocycle c γ : Z1 N M) : H1 N M)) :
    Z1 (G ⧸ N) P :=
  ⟨fun q => Quotient.liftOn' q (fun γ => π ((hsSlantCocycle c γ : Z1 N M) : H1 N M))
      (fun a b hab => by
        have hrel : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
        rw [show b = a * (⟨a⁻¹ * b, hrel⟩ : N) by simp, hsSlantClass_mul_mem_N]),
    mem_Z1_iff.2 ⟨(QuotientGroup.isQuotientMap_mk N).continuous_iff.2 hcont, fun q₁ q₂ => by
      induction q₁ using QuotientGroup.induction_on with
      | H γ₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H γ₂ =>
          change π ((hsSlantCocycle c (γ₁ * γ₂) : Z1 N M) : H1 N M) =
            (γ₁ : G ⧸ N) • π ((hsSlantCocycle c γ₂ : Z1 N M) : H1 N M) +
              π ((hsSlantCocycle c γ₁ : Z1 N M) : H1 N M)
          rw [hsSlantClass_mul c γ₁ γ₂, map_add, hπ]⟩⟩

omit [ContinuousSMul (G ⧸ N) P] in
/-- Pointwise evaluation of `hsProjectedCocycle` on a quotient coset. -/
@[simp] theorem coe_hsProjectedCocycle_mk (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x) (c : F1Z2 G M N)
    (hcont : Continuous fun γ : G => π ((hsSlantCocycle c γ : Z1 N M) : H1 N M)) (γ : G) :
    (hsProjectedCocycle π hπ c hcont : G ⧸ N → P) (γ : G ⧸ N) =
      π ((hsSlantCocycle c γ : Z1 N M) : H1 N M) := rfl

/-- The projected Hochschild–Serre edge class in `H¹(G ⧸ N, P)` attached to `c : F1Z2 G M N`. -/
@[expose] noncomputable def hsEdgeProjectedClass (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x) (c : F1Z2 G M N)
    (hcont : Continuous fun γ : G => π ((hsSlantCocycle c γ : Z1 N M) : H1 N M)) :
    H1 (G ⧸ N) P :=
  (hsProjectedCocycle π hπ c hcont : H1 (G ⧸ N) P)

/-- `hsEdgeProjectedClass` vanishes on the zero `2`-cocycle. -/
@[simp] theorem hsEdgeProjectedClass_zero (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    (hcont : Continuous fun γ : G => π ((hsSlantCocycle (0 : F1Z2 G M N) γ : Z1 N M) : H1 N M)) :
    hsEdgeProjectedClass π hπ 0 hcont = 0 := by
  rw [hsEdgeProjectedClass, H1pi_eq_zero_iff]
  refine mem_B1_iff.2 ⟨0, fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H γ =>
    rw [coe_hsProjectedCocycle_mk, hsSlantCocycle_zero, QuotientAddGroup.mk_zero, map_zero,
      smul_zero, sub_self]

/-- `hsEdgeProjectedClass` is additive in `c : F1Z2 G M N`. -/
theorem hsEdgeProjectedClass_add (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x) (c₁ c₂ : F1Z2 G M N)
    (h₁ : Continuous fun γ : G => π ((hsSlantCocycle c₁ γ : Z1 N M) : H1 N M))
    (h₂ : Continuous fun γ : G => π ((hsSlantCocycle c₂ γ : Z1 N M) : H1 N M))
    (h₁₂ : Continuous fun γ : G => π ((hsSlantCocycle (c₁ + c₂) γ : Z1 N M) : H1 N M)) :
    hsEdgeProjectedClass π hπ (c₁ + c₂) h₁₂ =
      hsEdgeProjectedClass π hπ c₁ h₁ + hsEdgeProjectedClass π hπ c₂ h₂ := by
  rw [hsEdgeProjectedClass, hsEdgeProjectedClass, hsEdgeProjectedClass, ← QuotientAddGroup.mk_add]
  congr 1; ext q
  induction q using QuotientGroup.induction_on with
  | H γ =>
    simp only [AddSubgroup.coe_add, Pi.add_apply, coe_hsProjectedCocycle_mk,
      hsSlantCocycle_add, QuotientAddGroup.mk_add, map_add]

/-- `hsEdgeProjectedClass` kills coboundaries `d¹ b ∈ F1Z2 G M N`. -/
theorem hsEdgeProjectedClass_d1 (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    {b : G → M} (hb : Continuous b) (hbZ1 : (fun n : N => b (n : G)) ∈ Z1 N M)
    (hc : ⟨d1 G M b, B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩)⟩ ∈ F1Z2 G M N)
    (hcont : Continuous fun γ : G =>
      π ((hsSlantCocycle ⟨⟨d1 G M b, B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩)⟩, hc⟩ γ :
        Z1 N M) : H1 N M)) :
    hsEdgeProjectedClass π hπ
      ⟨⟨d1 G M b, B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩)⟩, hc⟩ hcont = 0 := by
  rw [hsEdgeProjectedClass, H1pi_eq_zero_iff]
  refine mem_B1_iff.2 ⟨π ((⟨fun n : N => b (n : G), hbZ1⟩ : Z1 N M) : H1 N M), fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H γ => rw [coe_hsProjectedCocycle_mk, hsSlantClass_d1 hb hbZ1 hc γ, map_sub, hπ]

/-- Compatible-pair pullback naturality for `hsEdgeProjectedClass`. -/
theorem hsEdgeProjectedClass_pullback
    {H : Type u'} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M' : Type v'} [AddCommGroup M'] [TopologicalSpace M'] [IsTopologicalAddGroup M']
    [DistribMulAction H M'] [ContinuousSMul H M'] {N' : Subgroup H} [N'.Normal]
    {P' : Type*} [AddCommGroup P'] [TopologicalSpace P'] [IsTopologicalAddGroup P']
    [DistribMulAction (H ⧸ N') P'] [ContinuousSMul (H ⧸ N') P']
    (φ : H →ₜ* G) (φN : N' →ₜ* N) (hφN : ∀ n : N', (φN n : G) = φ n)
    (φQ : H ⧸ N' →ₜ* G ⧸ N) (hφQ : ∀ h : H, φQ (h : H ⧸ N') = (φ h : G ⧸ N))
    (f : M →+ M') (hf : Continuous f) (hφf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (π : H1 N M →+ P) (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    (π' : H1 N' M' →+ P') (hπ' : ∀ (h : H) (x : H1 N' M'), π' (h • x) = (h : H ⧸ N') • π' x)
    (g : P →+ P') (hg : Continuous g)
    (hg_equiv : ∀ (q : H ⧸ N') (p : P), g (φQ q • p) = q • g p)
    (hcomm : ∀ x : H1 N M,
      g (π x) = π' (explicitMap1 N M N' M' φN f hf (fun n m => by
        simpa only [Subgroup.smul_def, hφN] using hφf n m) x))
    (c : F1Z2 G M N)
    (hcont : Continuous fun γ : G => π ((hsSlantCocycle c γ : Z1 N M) : H1 N M))
    (hc' : cocyclesMap2 G M H M' φ f hf hφf c.1 ∈ F1Z2 H M' N')
    (hcont' : Continuous fun h : H =>
      π' ((hsSlantCocycle ⟨cocyclesMap2 G M H M' φ f hf hφf c.1, hc'⟩ h : Z1 N' M') :
        H1 N' M')) :
    explicitMap1 (G ⧸ N) P (H ⧸ N') P' φQ g hg hg_equiv
        (hsEdgeProjectedClass π hπ c hcont) =
      hsEdgeProjectedClass π' hπ' ⟨cocyclesMap2 G M H M' φ f hf hφf c.1, hc'⟩ hcont' := by
  rw [hsEdgeProjectedClass, hsEdgeProjectedClass, explicitMap1_mk]
  congr 1; ext q
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [cocyclesMap1_apply, hφQ, coe_hsProjectedCocycle_mk, coe_hsProjectedCocycle_mk, hcomm,
      explicitMap1_mk]
    congr 2; ext n'
    rw [cocyclesMap1_apply, coe_hsSlantCocycle, coe_hsSlantCocycle, cocyclesMap2_apply,
      cocyclesMap2_apply, map_sub]
    simp only [hφN, map_mul, map_inv]

/-! #### Open-subgroup projection, conjugation, and cochain-level corestriction -/

section OpenSubgroupProjected

omit [IsTopologicalGroup G] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
  [N.Normal] in
/-- Action compatibility for transporting `N.subgroupOf U` to `N` when `N ≤ U`. -/
theorem subgroupOfEquiv_symm_smul {U : Subgroup G} (hNU : N ≤ U) (n : N) (m : M) :
    (AddMonoidHom.id M)
      (((Subgroup.subgroupOfContinuousMulEquivOfLe hNU).symm : N →ₜ* N.subgroupOf U) n • m) =
    n • (AddMonoidHom.id M) m := rfl

/-- Transport `H¹(N.subgroupOf U, M) →+ H¹(N, M)` for `N ≤ U`. -/
@[expose] noncomputable def h1SubgroupOfToNormal {U : Subgroup G} (hNU : N ≤ U) :
    H1 (N.subgroupOf U) M →+ H1 N M :=
  explicitMap1 (N.subgroupOf U) M N M
    (Subgroup.subgroupOfContinuousMulEquivOfLe hNU).symm (AddMonoidHom.id M)
    continuous_id (subgroupOfEquiv_symm_smul hNU)

omit [IsTopologicalGroup G] [N.Normal] in
/-- Action of `h1SubgroupOfToNormal` on a cocycle class. -/
@[simp]
theorem h1SubgroupOfToNormal_mk {U : Subgroup G} (hNU : N ≤ U) (z : Z1 (N.subgroupOf U) M) :
    h1SubgroupOfToNormal hNU (z : H1 (N.subgroupOf U) M) =
      (cocyclesMap1 (N.subgroupOf U) M N M
        (Subgroup.subgroupOfContinuousMulEquivOfLe hNU).symm (AddMonoidHom.id M)
        continuous_id (subgroupOfEquiv_symm_smul hNU) z : H1 N M) :=
  explicitMap1_mk _ _ _ _ _ _ _ _ z

/-- `h1SubgroupOfToNormal` is equivariant for conjugation by elements of `U`. -/
theorem h1SubgroupOfToNormal_smul {U : Subgroup G} (hNU : N ≤ U) (u : U)
    (x : H1 (N.subgroupOf U) M) :
    h1SubgroupOfToNormal hNU (u • x) = (u : G) • h1SubgroupOfToNormal hNU x := by
  rcases QuotientAddGroup.mk_surjective x with ⟨z, rfl⟩
  rw [smul_mk, h1SubgroupOfToNormal_mk, h1SubgroupOfToNormal_mk, smul_mk]
  congr 1; ext n
  simp only [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, AddMonoidHom.id_apply]
  congr 1; apply congrArg (z : N.subgroupOf U → M); apply Subtype.ext; apply Subtype.ext
  simp [inverseConjugationHom_apply, Subgroup.subgroupOfContinuousMulEquivOfLe]

omit [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem inv_smul_eq_self_of_mem_normal {U : Subgroup G} (hNU : N ≤ U) (n : N)
    (u : G ⧸ U) : ((n : G)⁻¹ • u) = u := by
  induction u using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    have hmem : g⁻¹ * ((n : G)⁻¹ * g) ∈ N := by
      simpa [mul_assoc] using ‹N.Normal›.conj_mem' (n : G)⁻¹ (N.inv_mem n.2) g
    rw [show ((n : G)⁻¹ * g)⁻¹ * g = (g⁻¹ * ((n : G)⁻¹ * g))⁻¹ by group]
    exact hNU (N.inv_mem hmem)

omit [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem lWord_of_mem_normal {U : Subgroup G} (hNU : N ≤ U) (t : G ⧸ U → G) (u : G ⧸ U)
    (n : N) : lWord U t u (n : G) = (t u)⁻¹ * (n : G) * t u := by
  rw [lWord_def, inv_smul_eq_self_of_mem_normal hNU n u]

/-- The coset bijection `G ⧸ U ≃ (G ⧸ N) ⧸ U.map (QuotientGroup.mk' N)` for `N ≤ U`. -/
@[expose] noncomputable def quotientCosetEquivMap {G₀ : Type u} [Group G₀] {N₀ U : Subgroup G₀}
    [N₀.Normal] (hNU : N₀ ≤ U) :
    G₀ ⧸ U ≃ (G₀ ⧸ N₀) ⧸ U.map (QuotientGroup.mk' N₀) :=
  Equiv.ofBijective
    (fun q : G₀ ⧸ U => Quotient.liftOn' q
      (fun g => ((g : G₀ ⧸ N₀) : (G₀ ⧸ N₀) ⧸ U.map (QuotientGroup.mk' N₀)))
      (fun a b hab => QuotientGroup.eq.2 ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab, by simp⟩))
    ⟨fun q₁ q₂ hq => by
      induction q₁ using QuotientGroup.induction_on with
      | H a =>
        induction q₂ using QuotientGroup.induction_on with
        | H b =>
          apply QuotientGroup.eq.2
          rcases QuotientGroup.eq.1 hq with ⟨u, hu, heq⟩
          have hrel : u⁻¹ * (a⁻¹ * b) ∈ N₀ := by
            rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
              show (QuotientGroup.mk (a⁻¹ * b) : G₀ ⧸ N₀) = (a : G₀ ⧸ N₀)⁻¹ * (b : G₀ ⧸ N₀) by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv], ← heq]; simp
          rw [show a⁻¹ * b = u * (u⁻¹ * (a⁻¹ * b)) by group]; exact U.mul_mem hu (hNU hrel),
     fun r => by
      induction r using QuotientGroup.induction_on with
      | H q => induction q using QuotientGroup.induction_on with | H g => exact ⟨(g : G₀ ⧸ U), rfl⟩⟩

/-- Pointwise formula for `quotientCosetEquivMap`. -/
@[simp] theorem quotientCosetEquivMap_mk {G₀ : Type u} [Group G₀] {N₀ U : Subgroup G₀} [N₀.Normal]
    (hNU : N₀ ≤ U) (g : G₀) :
    quotientCosetEquivMap hNU (g : G₀ ⧸ U) =
      ((g : G₀ ⧸ N₀) : (G₀ ⧸ N₀) ⧸ U.map (QuotientGroup.mk' N₀)) := rfl

/-- `U.map (QuotientGroup.mk' N)` has finite index in `G ⧸ N` when `U` has finite index in `G`. -/
theorem finiteIndex_map_quotientMk {G₀ : Type u} [Group G₀] {N₀ U : Subgroup G₀} [N₀.Normal]
    (hNU : N₀ ≤ U) [U.FiniteIndex] : (U.map (QuotientGroup.mk' N₀)).FiniteIndex := by
  have : Finite ((G₀ ⧸ N₀) ⧸ U.map (QuotientGroup.mk' N₀)) :=
    Finite.of_equiv (G₀ ⧸ U) (quotientCosetEquivMap hNU)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- `U.map (QuotientGroup.mk' N)` is open in `G ⧸ N` when `U` is open in `G`. -/
theorem isOpen_map_quotientMk {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    IsOpen ((U.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) :=
  QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ hU

/-- `U.map (QuotientGroup.mk' N)` is normal in `G ⧸ N` when `U` is normal in `G`. -/
theorem normal_map_quotientMk {G₀ : Type u} [Group G₀] {N₀ U : Subgroup G₀} [N₀.Normal]
    [U.Normal] : (U.map (QuotientGroup.mk' N₀)).Normal := by
  refine ⟨fun x hx q => ?_⟩
  rcases hx with ⟨u, hu, rfl⟩
  induction q using QuotientGroup.induction_on with | H g =>
    exact ⟨g * u * g⁻¹, ‹U.Normal›.conj_mem u hu g, by
      simp [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩

/-- The canonical continuous group isomorphism `U ⧸ N.subgroupOf U ≃ₜ* U.map (QuotientGroup.mk' N)`
for an open subgroup `U ≤ G`. -/
noncomputable def subgroupQuotientContinuousMulEquivMap {U : Subgroup G}
    (hU : IsOpen (U : Set G)) : U ⧸ N.subgroupOf U ≃ₜ* U.map (QuotientGroup.mk' N) := by
  let f : U →* U.map (QuotientGroup.mk' N) :=
    MonoidHom.codRestrict ((QuotientGroup.mk' N).comp U.subtype) (U.map (QuotientGroup.mk' N))
      (fun u => ⟨u.1, u.2, rfl⟩)
  have hf_ker : f.ker = N.subgroupOf U := by
    ext u; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← QuotientGroup.eq_one_iff]
    exact Subtype.ext_iff
  have hf_surj : Function.Surjective f := fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩
  let e : U ⧸ N.subgroupOf U ≃* U.map (QuotientGroup.mk' N) :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have hcont : Continuous e :=
    (QuotientGroup.isQuotientMap_mk (N.subgroupOf U)).continuous_iff.2
      ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  have hopen : IsOpenMap e := by
    intro s hs
    have hUopen : IsOpen (Subtype.val '' ((QuotientGroup.mk : U → U ⧸ N.subgroupOf U) ⁻¹' s)) :=
      hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hs.preimage QuotientGroup.continuous_mk)
    have hqopen : IsOpen ((QuotientGroup.mk : G → G ⧸ N) ''
        (Subtype.val '' ((QuotientGroup.mk : U → U ⧸ N.subgroupOf U) ⁻¹' s))) :=
      (QuotientGroup.isOpenQuotientMap_mk (N := N)).isOpenMap _ hUopen
    have himg : e '' s = Subtype.val ⁻¹' ((QuotientGroup.mk : G → G ⧸ N) ''
        (Subtype.val '' ((QuotientGroup.mk : U → U ⧸ N.subgroupOf U) ⁻¹' s))) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨q, hqs, heq⟩
        induction q using QuotientGroup.induction_on with
        | H u => exact ⟨u.1, ⟨u, hqs, rfl⟩, congrArg Subtype.val heq⟩
      · rintro ⟨g, ⟨u, hus, rfl⟩, hge⟩
        exact ⟨(u : U ⧸ N.subgroupOf U), hus, Subtype.ext hge⟩
    rw [himg]; exact hqopen.preimage continuous_subtype_val
  exact
    { toMulEquiv := e
      continuous_toFun := hcont
      continuous_invFun := by
        rw [continuous_def]; intro s hs
        have hpre : e.invFun ⁻¹' s = e '' s := by
          ext y; simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩,
            fun ⟨x, hx, hxy⟩ => by change e.symm y ∈ s; rw [← hxy, e.symm_apply_apply]; exact hx⟩
        rw [hpre]; exact hopen s hs }

/-- Pointwise evaluation of `subgroupQuotientContinuousMulEquivMap`. -/
@[simp]
theorem coe_subgroupQuotientContinuousMulEquivMap_mk {U : Subgroup G} (hU : IsOpen (U : Set G))
    (u : U) :
    (subgroupQuotientContinuousMulEquivMap (N := N) hU (u : U ⧸ N.subgroupOf U) : G ⧸ N) =
      ((u : G) : G ⧸ N) := by
  dsimp only [subgroupQuotientContinuousMulEquivMap]
  rfl

/-- Projected Hochschild–Serre `1`-cocycle on `U.map (QuotientGroup.mk' N) ≤ G ⧸ N`, descending
`hsSlantCocycle` from an open subgroup `U ≤ G` containing `N` into `Z¹(U.map (mk' N), P)`. -/
@[expose] noncomputable def hsProjectedSubgroupCocycle {U : Subgroup G} (hNU : N ≤ U)
    (hU : IsOpen (U : Set G)) (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    (c : F1Z2 U M (N.subgroupOf U))
    (hcont : Continuous fun u : U =>
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) :
        H1 (N.subgroupOf U) M))) :
    Z1 (U.map (QuotientGroup.mk' N)) P := by
  let eU := subgroupQuotientContinuousMulEquivMap (N := N) hU
  let liftQ : U ⧸ N.subgroupOf U → P := fun q => Quotient.liftOn' q
    (fun u => π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) :
      H1 (N.subgroupOf U) M)))
    (fun a b hab => by
      have hrel : a⁻¹ * b ∈ N.subgroupOf U := QuotientGroup.leftRel_apply.1 hab
      rw [show b = a * (⟨a⁻¹ * b, hrel⟩ : N.subgroupOf U) by simp, hsSlantClass_mul_mem_N])
  have hliftQ_cont : Continuous liftQ :=
    (QuotientGroup.isQuotientMap_mk (N.subgroupOf U)).continuous_iff.2 hcont
  refine ⟨fun q => liftQ (eU.symm q), mem_Z1_iff.2 ⟨hliftQ_cont.comp eU.symm.continuous,
    fun q₁ q₂ => ?_⟩⟩
  rcases QuotientGroup.mk_surjective (eU.symm q₁) with ⟨u₁, hu₁⟩
  rcases QuotientGroup.mk_surjective (eU.symm q₂) with ⟨u₂, hu₂⟩
  have hq₁ : q₁ = eU (u₁ : U ⧸ N.subgroupOf U) := by rw [← eU.apply_symm_apply q₁, ← hu₁]
  have hq₂ : q₂ = eU (u₂ : U ⧸ N.subgroupOf U) := by rw [← eU.apply_symm_apply q₂, ← hu₂]
  subst hq₁; subst hq₂
  have hmul : eU.symm (eU (u₁ : U ⧸ N.subgroupOf U) * eU (u₂ : U ⧸ N.subgroupOf U)) =
      ((u₁ * u₂ : U) : U ⧸ N.subgroupOf U) := by
    rw [← map_mul, eU.symm_apply_apply, QuotientGroup.mk_mul]
  dsimp only
  rw [hmul, eU.symm_apply_apply, eU.symm_apply_apply]
  change π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c (u₁ * u₂) : Z1 _ M) : H1 _ M)) =
    ((eU (u₁ : U ⧸ N.subgroupOf U) : U.map (QuotientGroup.mk' N)) : G ⧸ N) •
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u₂ : Z1 _ M) : H1 _ M)) +
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u₁ : Z1 _ M) : H1 _ M))
  rw [hsSlantClass_mul c u₁ u₂, map_add, map_add, h1SubgroupOfToNormal_smul,
    coe_subgroupQuotientContinuousMulEquivMap_mk, hπ (u₁ : G)]

omit [ContinuousSMul (G ⧸ N) P] in
/-- Pointwise evaluation of `hsProjectedSubgroupCocycle` on an image coset. -/
@[simp]
theorem coe_hsProjectedSubgroupCocycle_mk {U : Subgroup G} (hNU : N ≤ U)
    (hU : IsOpen (U : Set G)) (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    (c : F1Z2 U M (N.subgroupOf U))
    (hcont : Continuous fun u : U =>
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) :
        H1 (N.subgroupOf U) M)))
    (u : U) :
    (hsProjectedSubgroupCocycle hNU hU π hπ c hcont : U.map (QuotientGroup.mk' N) → P)
        (subgroupQuotientContinuousMulEquivMap (N := N) hU (u : U ⧸ N.subgroupOf U)) =
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) :
        H1 (N.subgroupOf U) M)) := by
  dsimp only [hsProjectedSubgroupCocycle]
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

/-- Projected Hochschild–Serre class in `H¹(U.map (QuotientGroup.mk' N), P)` for an open subgroup
`U ≤ G` containing `N`. -/
@[expose] noncomputable def hsEdgeProjectedSubgroup {U : Subgroup G} (hNU : N ≤ U)
    (hU : IsOpen (U : Set G)) (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    (c : F1Z2 U M (N.subgroupOf U))
    (hcont : Continuous fun u : U =>
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) :
        H1 (N.subgroupOf U) M))) :
    H1 (U.map (QuotientGroup.mk' N)) P :=
  (hsProjectedSubgroupCocycle hNU hU π hπ c hcont : H1 (U.map (QuotientGroup.mk' N)) P)

/-- Degree-two corestriction preserves the `F¹` vanishing condition `c|_{N × N} = 0` on the nose. -/
theorem cocyclesCor2_mem_F1Z2 {U : Subgroup G} (hNU : N ≤ U) [U.FiniteIndex]
    (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (hU : IsOpen (U : Set G)) (c : F1Z2 U M (N.subgroupOf U)) :
    cocyclesCor2 G M U t ht hU c.1 ∈ F1Z2 G M N := by
  have : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  intro n₁ n₂
  rw [coe_cocyclesCor2, cochainsCor2_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  have h1 := lWord_of_mem_normal hNU t u n₁
  have h2 : lWord U t ((n₁ : G)⁻¹ • u) (n₂ : G) = (t u)⁻¹ * (n₂ : G) * t u := by
    rw [inv_smul_eq_self_of_mem_normal hNU n₁ u, lWord_of_mem_normal hNU t u n₂]
  have hm1 : (⟨lWord U t u (n₁ : G), lWord_mem U t ht u (n₁ : G)⟩ : U) ∈ N.subgroupOf U := by
    change lWord U t u (n₁ : G) ∈ N; rw [h1]; exact ‹N.Normal›.conj_mem' _ n₁.2 (t u)
  have hm2 : (⟨lWord U t ((n₁ : G)⁻¹ • u) (n₂ : G),
      lWord_mem U t ht ((n₁ : G)⁻¹ • u) (n₂ : G)⟩ : U) ∈ N.subgroupOf U := by
    change lWord U t ((n₁ : G)⁻¹ • u) (n₂ : G) ∈ N; rw [h2]; exact ‹N.Normal›.conj_mem' _ n₂.2 (t u)
  rw [c.2 ⟨_, hm1⟩ ⟨_, hm2⟩, smul_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- **Exact cochain-level intertwining of `hsSlant` and `cochainsCor2`**: `hsSlant (cor²_t c) γ`
equals the pointwise transversal sum of `t u`-conjugates of `hsSlant c (ℓᵗ_u γ)`. -/
theorem hsSlant_cochainsCor2 {U : Subgroup G} (hNU : N ≤ U) [U.FiniteIndex]
    (t : G ⧸ U → G) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (c : U × U → M) (γ : G) (n : N) :
    let _ : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
    hsSlant (N₀ := N) (cochainsCor2 G M U t ht c) γ n =
      ∑ u : G ⧸ U, t u • hsSlant (N₀ := N.subgroupOf U) c
        ⟨lWord U t u γ, lWord_mem U t ht u γ⟩
        ⟨⟨(t u)⁻¹ * (n : G) * t u, hNU (‹N.Normal›.conj_mem' (n : G) n.2 (t u))⟩,
          ‹N.Normal›.conj_mem' (n : G) n.2 (t u)⟩ := by
  intro _
  simp only [hsSlant, cochainsCor2_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← smul_sub]; congr 1
  have hfirst :
      (⟨lWord U t (γ⁻¹ • u) (γ⁻¹ * (n : G) * γ),
        lWord_mem U t ht (γ⁻¹ • u) (γ⁻¹ * (n : G) * γ)⟩ : U) =
      (⟨lWord U t u γ, lWord_mem U t ht u γ⟩ : U)⁻¹ *
        ⟨(t u)⁻¹ * (n : G) * t u, hNU (‹N.Normal›.conj_mem' (n : G) n.2 (t u))⟩ *
        ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ := by
    apply Subtype.ext
    have hlw := lWord_of_mem_normal hNU t (γ⁻¹ • u)
      ⟨γ⁻¹ * (n : G) * γ, ‹N.Normal›.conj_mem' (n : G) n.2 γ⟩
    change lWord U t (γ⁻¹ • u) (γ⁻¹ * (n : G) * γ) =
      (lWord U t u γ)⁻¹ * ((t u)⁻¹ * (n : G) * t u) * lWord U t u γ
    rw [hlw, lWord_def]; group
  have hsec1 : (⟨lWord U t u (n : G), lWord_mem U t ht u (n : G)⟩ : U) =
      ⟨(t u)⁻¹ * (n : G) * t u, hNU (‹N.Normal›.conj_mem' (n : G) n.2 (t u))⟩ :=
    Subtype.ext (lWord_of_mem_normal hNU t u n)
  have hsec2 : (⟨lWord U t ((n : G)⁻¹ • u) γ, lWord_mem U t ht ((n : G)⁻¹ • u) γ⟩ : U) =
      ⟨lWord U t u γ, lWord_mem U t ht u γ⟩ :=
    Subtype.ext (by rw [inv_smul_eq_self_of_mem_normal hNU n u])
  rw [hfirst, hsec1, hsec2]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
/-- Continuity of the additive homomorphism `DistribSMul.toAddMonoidHom M σ`. -/
theorem continuous_distribSMulHom (σ : G) : Continuous (DistribSMul.toAddMonoidHom M σ) :=
  continuous_const_smul σ

/-- **Corestriction naturality of `hsEdgeProjectedClass`**: for an open finite-index subgroup
`U ≤ G` containing `N`, `hsEdgeProjectedClass` on `cocyclesCor2` coincides with `explicitCor1` on
`H¹(U.map (mk' N), P) → H¹(G ⧸ N, P)`. -/
theorem hsEdgeProjectedSubgroup_corestriction {U : Subgroup G} (hNU : N ≤ U)
    (hU : IsOpen (U : Set G)) [U.FiniteIndex]
    (π : H1 N M →+ P) (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    (c : F1Z2 U M (N.subgroupOf U))
    (hcontU : Continuous fun u : U =>
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) :
        H1 (N.subgroupOf U) M)))
    (hcontG : Continuous fun γ : G =>
      π ((hsSlantCocycle
        ⟨cocyclesCor2 G M U Quotient.out Quotient.out_eq hU c.1,
          cocyclesCor2_mem_F1Z2 hNU Quotient.out Quotient.out_eq hU c⟩ γ : Z1 N M) : H1 N M)) :
    let _ : (U.map (QuotientGroup.mk' N)).FiniteIndex := finiteIndex_map_quotientMk hNU
    hsEdgeProjectedClass π hπ
        ⟨cocyclesCor2 G M U Quotient.out Quotient.out_eq hU c.1,
          cocyclesCor2_mem_F1Z2 hNU Quotient.out Quotient.out_eq hU c⟩ hcontG =
      explicitCor1 (G ⧸ N) P (U.map (QuotientGroup.mk' N)) (isOpen_map_quotientMk hU)
        (hsEdgeProjectedSubgroup hNU hU π hπ c hcontU) := by
  intro _
  have : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  let Ubar : Subgroup (G ⧸ N) := U.map (QuotientGroup.mk' N)
  let eqCoset := quotientCosetEquivMap hNU
  let eU := subgroupQuotientContinuousMulEquivMap (N := N) hU
  let tbar : (G ⧸ N) ⧸ Ubar → G ⧸ N := fun v => (((eqCoset.symm v).out : G) : G ⧸ N)
  have htbar : ∀ v : (G ⧸ N) ⧸ Ubar, (QuotientGroup.mk (tbar v) : (G ⧸ N) ⧸ Ubar) = v := fun v => by
    rw [← quotientCosetEquivMap_mk hNU, QuotientGroup.out_eq', eqCoset.apply_symm_apply]
  rw [explicitCor1_eq_transversal (G ⧸ N) P Ubar tbar htbar (isOpen_map_quotientMk hU),
    hsEdgeProjectedClass, hsEdgeProjectedSubgroup, explicitCor1Transversal_mk]
  congr 1; ext q
  induction q using QuotientGroup.induction_on with
  | H γ =>
    rw [coe_hsProjectedCocycle_mk, coe_cocyclesCor1, cochainsCor1_apply]
    let zTerm (u : G ⧸ U) : Z1 N M :=
      cocyclesMap1 N M N M (inverseConjugationHom N (Quotient.out u))
        (DistribSMul.toAddMonoidHom M (Quotient.out u))
        (continuous_distribSMulHom (Quotient.out u)) (inverseConjugationHom_smul N _)
        (cocyclesMap1 (N.subgroupOf U) M N M
          (Subgroup.subgroupOfContinuousMulEquivOfLe hNU).symm (AddMonoidHom.id M)
          continuous_id (subgroupOfEquiv_symm_smul hNU)
          (hsSlantCocycle c ⟨lWord U Quotient.out u γ,
            lWord_mem U Quotient.out Quotient.out_eq u γ⟩))
    have hslant_sum :
        ((hsSlantCocycle
          ⟨cocyclesCor2 G M U Quotient.out Quotient.out_eq hU c.1,
            cocyclesCor2_mem_F1Z2 hNU Quotient.out Quotient.out_eq hU c⟩ γ : Z1 N M) : H1 N M) =
        ∑ u : G ⧸ U, (Quotient.out u : G) •
          h1SubgroupOfToNormal hNU ((hsSlantCocycle c ⟨lWord U Quotient.out u γ,
            lWord_mem U Quotient.out Quotient.out_eq u γ⟩ : Z1 (N.subgroupOf U) M) :
            H1 (N.subgroupOf U) M) := by
      have hterm (u : G ⧸ U) :
          (Quotient.out u : G) • h1SubgroupOfToNormal hNU
              ((hsSlantCocycle c ⟨lWord U Quotient.out u γ,
                lWord_mem U Quotient.out Quotient.out_eq u γ⟩ : Z1 (N.subgroupOf U) M) :
                H1 (N.subgroupOf U) M) = (zTerm u : H1 N M) := by
        rw [h1SubgroupOfToNormal_mk, smul_mk]
      simp_rw [hterm]
      have hmk_sum (s : Finset (G ⧸ U)) :
          ((∑ u ∈ s, zTerm u : Z1 N M) : H1 N M) = ∑ u ∈ s, (zTerm u : H1 N M) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
            QuotientAddGroup.mk_add, ih]
      rw [← hmk_sum Finset.univ]
      congr 1; ext n
      rw [show ((∑ u : G ⧸ U, zTerm u : Z1 N M) : N → M) =
          ∑ u : G ⧸ U, (zTerm u : N → M) from map_sum (Z1 N M).subtype _ _, Finset.sum_apply,
        coe_hsSlantCocycle, coe_cocyclesCor2]
      have hcor := hsSlant_cochainsCor2 hNU Quotient.out Quotient.out_eq (c.1 : U × U → M) γ n
      rw [hsSlant_apply] at hcor
      refine hcor.trans (Finset.sum_congr (by ext x; simp) fun u _ => ?_)
      simp only [zTerm, cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, AddMonoidHom.id_apply,
        coe_hsSlantCocycle, hsSlant_apply]
      congr 1; congr 1
      · apply congrArg (c.1 : U × U → M); apply Prod.ext <;> [rfl;
          (apply Subtype.ext; simp [inverseConjugationHom_apply,
            Subgroup.subgroupOfContinuousMulEquivOfLe])]
      · apply congrArg (c.1 : U × U → M); apply Prod.ext <;>
          [(apply Subtype.ext; simp [inverseConjugationHom_apply,
            Subgroup.subgroupOfContinuousMulEquivOfLe]); rfl]
    rw [hslant_sum, map_sum]
    refine @Fintype.sum_equiv _ _ _ _ Subgroup.fintypeQuotientOfFiniteIndex _ eqCoset _ _
      fun u => ?_
    rw [hπ]
    have hlword :
        (⟨lWord Ubar tbar (eqCoset u) (γ : G ⧸ N),
          lWord_mem Ubar tbar htbar (eqCoset u) (γ : G ⧸ N)⟩ : Ubar) =
        eU ((⟨lWord U Quotient.out u γ,
          lWord_mem U Quotient.out Quotient.out_eq u γ⟩ : U) : U ⧸ N.subgroupOf U) := by
      apply Subtype.ext; rw [coe_subgroupQuotientContinuousMulEquivMap_mk]; dsimp only
      rw [lWord_def, lWord_def]
      have hsmul : ((γ : G ⧸ N)⁻¹ • eqCoset u) = eqCoset (γ⁻¹ • u) := by
        induction u using QuotientGroup.induction_on with | H g =>
          rw [quotientCosetEquivMap_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk,
            smul_eq_mul, smul_eq_mul, quotientCosetEquivMap_mk]
          exact congrArg QuotientGroup.mk (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv])
      rw [hsmul]
      simp only [tbar, eqCoset.symm_apply_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hlword, coe_hsProjectedSubgroupCocycle_mk]
    simp only [tbar, eqCoset.symm_apply_apply]

/-- **Conjugation naturality of `hsEdgeProjectedSubgroup`**: for an open normal subgroup `U ⊴ G`
containing `N` and any `σ : G`, conjugating `c : F1Z2 U M (N.subgroupOf U)` by `σ` intertwines
`hsEdgeProjectedSubgroup` with `explicitConj1` by `(σ : G ⧸ N)` on `H¹(U.map (mk' N), P)`. -/
theorem hsEdgeProjectedSubgroup_conj {U : Subgroup G} [U.Normal] (hNU : N ≤ U)
    (hU : IsOpen (U : Set G)) (π : H1 N M →+ P)
    (hπ : ∀ (g : G) (x : H1 N M), π (g • x) = (g : G ⧸ N) • π x)
    (σ : G) (c : F1Z2 U M (N.subgroupOf U))
    (hcont : Continuous fun u : U =>
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) :
        H1 (N.subgroupOf U) M)))
    (hcσ : cocyclesMap2 U M U M (inverseConjugationHom U σ)
        (DistribSMul.toAddMonoidHom M σ) (continuous_distribSMulHom σ)
        (inverseConjugationHom_smul U σ) c.1 ∈ F1Z2 U M (N.subgroupOf U))
    (hcontσ : Continuous fun u : U =>
      π (h1SubgroupOfToNormal hNU ((hsSlantCocycle ⟨cocyclesMap2 U M U M
        (inverseConjugationHom U σ) (DistribSMul.toAddMonoidHom M σ)
        (continuous_distribSMulHom σ)
        (inverseConjugationHom_smul U σ) c.1, hcσ⟩ u : Z1 (N.subgroupOf U) M) :
        H1 (N.subgroupOf U) M))) :
    let _ : (U.map (QuotientGroup.mk' N)).Normal := normal_map_quotientMk
    explicitConj1 (U.map (QuotientGroup.mk' N)) (σ : G ⧸ N)
        (hsEdgeProjectedSubgroup hNU hU π hπ c hcont) =
      hsEdgeProjectedSubgroup hNU hU π hπ
        ⟨cocyclesMap2 U M U M (inverseConjugationHom U σ)
          (DistribSMul.toAddMonoidHom M σ) (continuous_distribSMulHom σ)
          (inverseConjugationHom_smul U σ) c.1, hcσ⟩ hcontσ := by
  intro _
  let eU := subgroupQuotientContinuousMulEquivMap (N := N) hU
  rw [hsEdgeProjectedSubgroup, hsEdgeProjectedSubgroup, explicitConj1_apply_eq_smul, smul_mk]
  congr 1; ext q
  rcases QuotientGroup.mk_surjective (eU.symm q) with ⟨u, hu⟩
  have hq : q = eU (u : U ⧸ N.subgroupOf U) := by rw [← eU.apply_symm_apply q, ← hu]
  subst hq
  have hconj_q :
      inverseConjugationHom (U.map (QuotientGroup.mk' N)) (σ : G ⧸ N)
        (eU (u : U ⧸ N.subgroupOf U)) =
      eU ((inverseConjugationHom U σ u : U) : U ⧸ N.subgroupOf U) := by
    apply Subtype.ext
    have hL : ((inverseConjugationHom (U.map (QuotientGroup.mk' N)) (σ : G ⧸ N)
        (eU (u : U ⧸ N.subgroupOf U)) : U.map (QuotientGroup.mk' N)) : G ⧸ N) =
        (σ : G ⧸ N)⁻¹ * (eU (u : U ⧸ N.subgroupOf U) : G ⧸ N) * (σ : G ⧸ N) :=
      congrArg Subtype.val (inverseConjugationHom_apply _ _ _)
    have hR : ((inverseConjugationHom U σ u : U) : G) = σ⁻¹ * (u : G) * σ :=
      congrArg Subtype.val (inverseConjugationHom_apply _ _ _)
    rw [hL, coe_subgroupQuotientContinuousMulEquivMap_mk,
      coe_subgroupQuotientContinuousMulEquivMap_mk, hR, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [cocyclesMap1_apply, hconj_q, coe_hsProjectedSubgroupCocycle_mk,
    coe_hsProjectedSubgroupCocycle_mk, DistribSMul.toAddMonoidHom_apply, ← hπ σ]
  congr 1
  rw [h1SubgroupOfToNormal_mk, h1SubgroupOfToNormal_mk, smul_mk]
  congr 1; ext n
  simp only [cocyclesMap1_apply, coe_hsSlantCocycle, DistribSMul.toAddMonoidHom_apply,
    AddMonoidHom.id_apply, smul_sub]
  rw [cocyclesMap2_apply, cocyclesMap2_apply, DistribSMul.toAddMonoidHom_apply,
    DistribSMul.toAddMonoidHom_apply]
  congr 1
  · congr 1; apply congrArg (c.1 : U × U → M); apply Prod.ext <;> [rfl;
      (apply Subtype.ext; simp [inverseConjugationHom_apply,
        Subgroup.subgroupOfContinuousMulEquivOfLe, mul_assoc])]
  · congr 1; apply congrArg (c.1 : U × U → M); apply Prod.ext <;>
      [(apply Subtype.ext; simp [inverseConjugationHom_apply,
        Subgroup.subgroupOfContinuousMulEquivOfLe, mul_assoc]); rfl]

end OpenSubgroupProjected

end ProjectedEdge

/-! ### Section 3: Discrete `H¹(N, M)` with Continuous Quotient Action and Canonical `hsEdge` -/

section CanonicalEdge

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

/-- `H¹(N, M)` with discrete topology and quotient conjugation action of `G ⧸ N`. -/
@[expose] def DiscreteNormalH1 : Type max u v := DiscreteH1 N M

/-- Additive group structure on `DiscreteNormalH1 G M N`. -/
instance : AddCommGroup (DiscreteNormalH1 G M N) := inferInstanceAs (AddCommGroup (DiscreteH1 N M))

/-- Discrete topology on `DiscreteNormalH1 G M N`. -/
instance : TopologicalSpace (DiscreteNormalH1 G M N) := ⊥

/-- `DiscreteNormalH1 G M N` carries the discrete topology. -/
instance : DiscreteTopology (DiscreteNormalH1 G M N) := ⟨rfl⟩

/-- `DiscreteNormalH1 G M N` is a topological additive group. -/
instance : IsTopologicalAddGroup (DiscreteNormalH1 G M N) := inferInstance

/-- Identification of `DiscreteNormalH1 G M N` with `H¹(N, M)`. -/
@[expose] def discreteNormalH1Equiv : DiscreteNormalH1 G M N ≃+ H1 N M := discreteH1Equiv N M

/-- The `G ⧸ N`-action on `DiscreteNormalH1 G M N` induced by `explicitConj1`. -/
noncomputable instance : DistribMulAction (G ⧸ N) (DiscreteNormalH1 G M N) where
  smul q x := Quotient.liftOn' q
    (fun g => (discreteNormalH1Equiv G M N).symm
      (explicitConj1 N g (discreteNormalH1Equiv G M N x)))
    (fun a b hab => by
      have hrel : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
      rw [show b = a * (⟨a⁻¹ * b, hrel⟩ : N) by simp, explicitConj1_mul, AddMonoidHom.comp_apply,
        explicitConj1_eq_id_of_mem, AddMonoidHom.id_apply])
  one_smul x := by
    change (discreteNormalH1Equiv G M N).symm
      (explicitConj1 N 1 (discreteNormalH1Equiv G M N x)) = x
    rw [explicitConj1_one, AddMonoidHom.id_apply, AddEquiv.symm_apply_apply]
  mul_smul q₁ q₂ x := by
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
      change (discreteNormalH1Equiv G M N).symm (explicitConj1 N (g₁ * g₂) _) =
        (discreteNormalH1Equiv G M N).symm (explicitConj1 N g₁
          (discreteNormalH1Equiv G M N ((discreteNormalH1Equiv G M N).symm _)))
      rw [explicitConj1_mul, AddMonoidHom.comp_apply, AddEquiv.apply_symm_apply]
  smul_zero q := by
    induction q using QuotientGroup.induction_on with | H g =>
      change (discreteNormalH1Equiv G M N).symm (explicitConj1 N g _) = 0
      rw [map_zero, map_zero, map_zero]
  smul_add q x y := by
    induction q using QuotientGroup.induction_on with | H g =>
      change (discreteNormalH1Equiv G M N).symm (explicitConj1 N g _) =
        (discreteNormalH1Equiv G M N).symm (explicitConj1 N g _) +
          (discreteNormalH1Equiv G M N).symm (explicitConj1 N g _)
      rw [map_add, map_add, map_add]

/-- Evaluation of the `G ⧸ N`-action on `DiscreteNormalH1 G M N`. -/
@[simp]
theorem discreteNormalH1Equiv_smul (g : G) (x : DiscreteNormalH1 G M N) :
    discreteNormalH1Equiv G M N ((g : G ⧸ N) • x) = g • discreteNormalH1Equiv G M N x := by
  change discreteNormalH1Equiv G M N ((discreteNormalH1Equiv G M N).symm
    (explicitConj1 N g (discreteNormalH1Equiv G M N x))) = _
  rw [AddEquiv.apply_symm_apply, explicitConj1_apply_eq_smul]

/-- Evaluation of the `G`-equivariance of `(discreteNormalH1Equiv G M N).symm`. -/
@[simp]
theorem discreteNormalH1Equiv_symm_smul (g : G) (x : H1 N M) :
    (discreteNormalH1Equiv G M N).symm (g • x) =
      (g : G ⧸ N) • (discreteNormalH1Equiv G M N).symm x := by
  apply (discreteNormalH1Equiv G M N).injective
  rw [AddEquiv.apply_symm_apply, discreteNormalH1Equiv_smul, AddEquiv.apply_symm_apply]

variable {G M N}

private theorem exists_open_nhds_eq_on_compact {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [DiscreteTopology Z] {F : X × Y → Z} (hF : Continuous F) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, ∀ y : Y, F (x, y) = F (x₀, y) := by
  have hS : IsOpen {p : X × Y | F p = F (x₀, p.2)} :=
    (isOpen_discrete {p : Z × Z | p.1 = p.2}).preimage
      (hF.prodMk (hF.comp (continuous_const.prodMk continuous_snd)))
  have hsub : ({x₀} : Set X) ×ˢ (Set.univ : Set Y) ⊆ {p : X × Y | F p = F (x₀, p.2)} := by
    rintro ⟨x, y⟩ ⟨hx, _⟩; exact congrArg (fun a => F (a, y)) (Set.mem_singleton_iff.1 hx)
  obtain ⟨U, V, hUo, _, hxU, hVuniv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hS hsub
  exact ⟨U, hUo, hxU rfl, fun x hx y => hUV ⟨hx, hVuniv (Set.mem_univ y)⟩⟩

/-- When `G` is compact, `N` is closed normal, and `M` is discrete, the quotient action of `G ⧸ N`
on `DiscreteNormalH1 G M N` is jointly continuous. -/
theorem continuousSMul_discreteNormalH1 [CompactSpace G] [DiscreteTopology M]
    (hN : IsClosed (N : Set G)) : ContinuousSMul (G ⧸ N) (DiscreteNormalH1 G M N) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  constructor; rw [continuous_iff_continuousAt]
  rintro ⟨q₀, x₀⟩
  induction q₀ using QuotientGroup.induction_on with
  | H g₀ =>
    rcases QuotientAddGroup.mk_surjective (discreteNormalH1Equiv G M N x₀) with ⟨z, hz⟩
    have hconj_cont : Continuous fun p : G × N => inverseConjugationHom N p.1 p.2 := by
      have heq : (fun p : G × N => inverseConjugationHom N p.1 p.2) =
          fun p => ⟨p.1⁻¹ * (p.2 : G) * p.1, ‹N.Normal›.conj_mem' (p.2 : G) p.2.2 p.1⟩ :=
        funext fun p => inverseConjugationHom_apply N p.1 p.2
      rw [heq]
      exact ((continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul
        continuous_fst).subtype_mk _
    have hF : Continuous fun p : G × N =>
        p.1 • (z : N → M) (inverseConjugationHom N p.1 p.2) :=
      continuous_fst.smul ((mem_Z1_iff.1 z.2).1.comp hconj_cont)
    obtain ⟨U, hUo, hgU, hUeq⟩ := exists_open_nhds_eq_on_compact hF g₀
    have hnhds : (QuotientGroup.mk '' U) ×ˢ ({x₀} : Set (DiscreteNormalH1 G M N)) ∈
        nhds ((g₀ : G ⧸ N), x₀) :=
      ((QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ hUo).prod (isOpen_discrete _)).mem_nhds
        ⟨⟨g₀, hgU, rfl⟩, rfl⟩
    rw [ContinuousAt, congrFun (nhds_discrete (DiscreteNormalH1 G M N)) _, Filter.tendsto_pure]
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨q, x⟩ ⟨⟨g, hg, rfl⟩, hx⟩
    have hxeq : x = x₀ := Set.mem_singleton_iff.1 hx; subst hxeq
    apply (discreteNormalH1Equiv G M N).injective
    rw [discreteNormalH1Equiv_smul, discreteNormalH1Equiv_smul, ← hz, smul_mk, smul_mk]
    congr 1; ext n
    simpa [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply] using hUeq g hg n

/-- For compact `G`, closed normal `N`, and discrete `M`, `γ ↦ [hsSlantCocycle c γ]` is continuous
into `DiscreteNormalH1 G M N`. -/
theorem continuous_hsSlant_discreteNormalH1 [CompactSpace G] [DiscreteTopology M]
    (hN : IsClosed (N : Set G)) (c : F1Z2 G M N) :
    Continuous fun γ : G =>
      (discreteNormalH1Equiv G M N).symm ((hsSlantCocycle c γ : Z1 N M) : H1 N M) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hF : Continuous fun p : G × N => hsSlant (N₀ := N) (c.1 : G × G → M) p.1 p.2 := by
    have hc := (mem_Z2_iff.1 c.1.2).1
    exact (hc.comp (continuous_fst.prodMk
        ((continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul
          continuous_fst))).sub
      (hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
  rw [continuous_iff_continuousAt]; intro γ₀
  obtain ⟨U, hUo, hγU, hUeq⟩ := exists_open_nhds_eq_on_compact hF γ₀
  rw [ContinuousAt, congrFun (nhds_discrete (DiscreteNormalH1 G M N)) _, Filter.tendsto_pure]
  refine Filter.mem_of_superset (hUo.mem_nhds hγU) fun γ hγ => ?_
  congr 2; exact Subtype.ext (funext fun n => hUeq γ hγ n)

variable (G M N)

/-- The Hochschild–Serre edge homomorphism on `F1Z2 G M N` for compact `G`, closed normal `N`,
and discrete `M`. -/
@[expose] noncomputable def hsEdgeF1 [CompactSpace G] [DiscreteTopology M]
    (hN : IsClosed (N : Set G)) :
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    F1Z2 G M N →+ H1 (G ⧸ N) (DiscreteNormalH1 G M N) := by
  let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
  exact
    { toFun := fun c => hsEdgeProjectedClass (discreteNormalH1Equiv G M N).symm.toAddMonoidHom
        (discreteNormalH1Equiv_symm_smul G M N) c (continuous_hsSlant_discreteNormalH1 hN c)
      map_zero' := hsEdgeProjectedClass_zero _ _ _
      map_add' := fun c₁ c₂ => hsEdgeProjectedClass_add _ _ c₁ c₂ _ _ _ }

/-- Two cocycles in `F1Z2 G M N` with the same class in `H²(G, M)` have the same `hsEdgeF1`. -/
theorem hsEdgeF1_eq_of_H2_eq [CompactSpace G] [DiscreteTopology M] (hN : IsClosed (N : Set G))
    {c₁ c₂ : F1Z2 G M N} (h : (c₁.1 : H2 G M) = (c₂.1 : H2 G M)) :
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    hsEdgeF1 G M N hN c₁ = hsEdgeF1 G M N hN c₂ := by
  let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨b, hb, hdb⟩ := mem_B2_iff.1 (H2pi_eq_iff.1 h)
  have hdb_F1 : ⟨d1 G M b, B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩)⟩ ∈ F1Z2 G M N :=
    fun n₁ n₂ => (congrFun hdb ((n₁ : G), (n₂ : G))).trans ((c₁ - c₂).2 n₁ n₂)
  have hsub : c₁ - c₂ = ⟨⟨d1 G M b, B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩)⟩, hdb_F1⟩ :=
    Subtype.ext (Subtype.ext hdb.symm)
  have hbZ1 : (fun n : N => b (n : G)) ∈ Z1 N M := by
    refine mem_Z1_iff.2 ⟨hb.comp continuous_subtype_val,
      d1_apply_eq_zero_iff.1 (funext fun p => ?_)⟩
    rw [d1_apply, Pi.zero_apply]
    simpa only [d1_apply, Subgroup.smul_def, Subgroup.coe_mul] using hdb_F1 p.1 p.2
  rw [hsub]
  exact hsEdgeProjectedClass_d1 (discreteNormalH1Equiv G M N).symm.toAddMonoidHom
    (discreteNormalH1Equiv_symm_smul G M N) hb hbZ1 hdb_F1 _

/-- Every class in `ker (explicitRes2 G M N)` over a profinite group `G` and closed normal `N`
admits a cocycle representative in `F1Z2 G M N`. -/
theorem exists_F1Z2_rep_of_mem_ker_explicitRes2 [CompactSpace G] [TotallyDisconnectedSpace G]
    (hN : IsClosed (N : Set G)) (x : (explicitRes2 G M N).ker) :
    ∃ c : F1Z2 G M N, (c.1 : H2 G M) = x.1 := by
  rcases QuotientAddGroup.mk_surjective x.1 with ⟨f, hf⟩
  have hx : explicitRes2 G M N (f : H2 G M) = 0 := by rw [hf]; exact x.2
  rw [explicitRes2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hx; obtain ⟨b, hb, hbf⟩ := hx
  obtain ⟨s, hs_cont, hs_sec, hs_one⟩ := TauCeti.exists_continuous_section N hN
  let m : G → N := fun g => ⟨(s (g : G ⧸ N))⁻¹ * g, QuotientGroup.eq.1 (hs_sec (g : G ⧸ N))⟩
  have hm_cont : Continuous m :=
    (((hs_cont.comp QuotientGroup.continuous_mk).inv).mul continuous_id).subtype_mk _
  let btilde : G → M := fun g => b (m g)
  have hbtilde_cont : Continuous btilde := hb.comp hm_cont
  have hbtilde_N (n : N) : btilde (n : G) = b n := by
    have hqn : ((n : G) : G ⧸ N) = QuotientGroup.mk 1 := by
      rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff]; exact n.2
    have hmn : m (n : G) = n := Subtype.ext (by
      change (s ((n : G) : G ⧸ N))⁻¹ * (n : G) = (n : G); rw [hqn, hs_one, inv_one, one_mul])
    simp only [btilde, hmn]
  let cZ2 : Z2 G M := f - ⟨d1 G M btilde, B2_le_Z2 G M (mem_B2_iff.2 ⟨btilde, hbtilde_cont, rfl⟩)⟩
  have hcF1 : cZ2 ∈ F1Z2 G M N := fun n₁ n₂ => by
    have h1 := hbf n₁ n₂; rw [cocyclesMap2_apply] at h1
    change (f : G × G → M) ((n₁ : G), (n₂ : G)) - d1 G M btilde ((n₁ : G), (n₂ : G)) = 0
    rw [d1_apply, ← Subgroup.coe_mul, hbtilde_N n₁, hbtilde_N n₂, hbtilde_N (n₁ * n₂)]
    simpa only [Subgroup.smul_def, ContinuousMonoidHom.subgroupSubtype_apply,
      AddMonoidHom.id_apply, sub_eq_zero] using h1.symm
  refine ⟨⟨cZ2, hcF1⟩, ?_⟩
  rw [← hf, H2pi_eq_iff]
  change (f : G × G → M) - d1 G M btilde - (f : G × G → M) ∈ B2 G M
  rw [sub_sub_cancel_left]; exact neg_mem (mem_B2_iff.2 ⟨btilde, hbtilde_cont, rfl⟩)

/-- **The canonical Hochschild–Serre edge homomorphism**
`ker (explicitRes2 G M N) →+ H¹(G ⧸ N, DiscreteNormalH1 G M N)` for profinite `G`, closed normal
`N`, and discrete `M`. -/
noncomputable def hsEdge [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    (hN : IsClosed (N : Set G)) :
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    (explicitRes2 G M N).ker →+ H1 (G ⧸ N) (DiscreteNormalH1 G M N) := by
  let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
  refine
    { toFun := fun x => hsEdgeF1 G M N hN
        (Classical.choose (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN x))
      map_zero' := (hsEdgeF1_eq_of_H2_eq G M N hN (c₂ := 0) (by
        simpa using Classical.choose_spec
          (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN 0))).trans (map_zero _)
      map_add' := fun x y => by
        set cx := Classical.choose (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN x)
        set cy := Classical.choose (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN y)
        set cxy := Classical.choose (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN (x + y))
        have hsame : (cxy.1 : H2 G M) = ((cx + cy).1 : H2 G M) := by
          change (cxy.1 : H2 G M) = ((cx.1 + cy.1 : Z2 G M) : H2 G M)
          rw [QuotientAddGroup.mk_add,
            Classical.choose_spec (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN x),
            Classical.choose_spec (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN y),
            Classical.choose_spec (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN (x + y))]; rfl
        exact (hsEdgeF1_eq_of_H2_eq G M N hN hsame).trans (map_add _ cx cy) }

/-- Evaluating `hsEdge` on any cocycle `c ∈ F1Z2 G M N` recovers `hsEdgeF1 c`. -/
theorem hsEdge_mk_of_mem_F1Z2 [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    (hN : IsClosed (N : Set G)) (c : F1Z2 G M N) :
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    hsEdge G M N hN (f1Z2ToKerRes2 c) = hsEdgeF1 G M N hN c := by
  let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
  exact hsEdgeF1_eq_of_H2_eq G M N hN
    (Classical.choose_spec (exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN (f1Z2ToKerRes2 c)))

/-- **Exactness (first half)**: `hsEdge` kills the image of `explicitInfl2`. -/
theorem hsEdge_explicitInfl2_eq_zero [CompactSpace G] [TotallyDisconnectedSpace G]
    [DiscreteTopology M] (hN : IsClosed (N : Set G))
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (y : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    hsEdge G M N hN ⟨explicitInfl2 G M N y, by
      rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, explicitRes2_comp_explicitInfl2,
        AddMonoidHom.zero_apply]⟩ = 0 := by
  let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
  induction y using QuotientAddGroup.induction_on with
  | _ f =>
    set m₀ : FixedPoints.addSubgroup N M :=
      (f : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (1, 1)
    let inf_f : Z2 G M := cocyclesMap2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
      (Subgroup.quotientMkContinuousMonoidHom N) (FixedPoints.addSubgroup N M).subtype
      (continuous_fixedPoints_addSubgroup_subtype G M N)
      N.fixedPoints_subtype_quotientMk_smul f
    let cZ2 : Z2 G M := inf_f - ⟨d1 G M (fun _ => (m₀ : M)),
      B2_le_Z2 G M (mem_B2_iff.2 ⟨fun _ => (m₀ : M), continuous_const, rfl⟩)⟩
    have hc_fst (n : N) (g : G) : (cZ2 : G × G → M) ((n : G), g) = 0 := by
      have hqn : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
      have hfix : (n : G) • (m₀ : M) = (m₀ : M) :=
        (FixedPoints.mem_addSubgroup N M (m₀ : M)).1 m₀.2 n
      rw [show (cZ2 : G × G → M) ((n : G), g) =
          (inf_f : G × G → M) ((n : G), g) - d1 G M (fun _ => (m₀ : M)) ((n : G), g) from rfl,
        cocyclesMap2_apply, d1_apply, Subgroup.quotientMkContinuousMonoidHom_apply,
        Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.coe_subtype, hqn,
        map_one_fst_of_mem_Z2 f.2, hfix]; abel
    have hc_snd (g : G) (n : N) : (cZ2 : G × G → M) (g, (n : G)) = 0 := by
      have hqn : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
      rw [show (cZ2 : G × G → M) (g, (n : G)) =
          (inf_f : G × G → M) (g, (n : G)) - d1 G M (fun _ => (m₀ : M)) (g, (n : G)) from rfl,
        cocyclesMap2_apply, d1_apply, Subgroup.quotientMkContinuousMonoidHom_apply,
        Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.coe_subtype, hqn,
        map_one_snd_of_mem_Z2 f.2, coe_quotient_smul_fixedPoints_addSubgroup,
        coe_smul_fixedPoints_addSubgroup]; abel
    let cF1 : F1Z2 G M N := ⟨cZ2, fun n₁ n₂ => hc_fst n₁ (n₂ : G)⟩
    have hsame : (⟨explicitInfl2 G M N (f : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)), by
        rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, explicitRes2_comp_explicitInfl2,
          AddMonoidHom.zero_apply]⟩ : (explicitRes2 G M N).ker) = f1Z2ToKerRes2 cF1 := by
      apply Subtype.ext
      change explicitInfl2 G M N (f : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) = (cF1.1 : H2 G M)
      rw [explicitInfl2_mk, H2pi_eq_iff]
      change (inf_f : G × G → M) - ((inf_f : G × G → M) - d1 G M (fun _ => (m₀ : M))) ∈ B2 G M
      rw [sub_sub_cancel]; exact mem_B2_iff.2 ⟨fun _ => (m₀ : M), continuous_const, rfl⟩
    rw [hsame, hsEdge_mk_of_mem_F1Z2]
    change ((hsProjectedCocycle _ _ cF1 _ : Z1 (G ⧸ N) (DiscreteNormalH1 G M N)) :
      H1 (G ⧸ N) (DiscreteNormalH1 G M N)) = 0
    rw [H1pi_eq_zero_iff]
    refine mem_B1_iff.2 ⟨0, fun q => ?_⟩
    induction q using QuotientGroup.induction_on with
    | H γ =>
      have hzero : hsSlantCocycle cF1 γ = 0 := by
        ext n
        rw [coe_hsSlantCocycle, ZeroMemClass.coe_zero, Pi.zero_apply,
          hc_snd γ ⟨γ⁻¹ * (n : G) * γ, ‹N.Normal›.conj_mem' (n : G) n.2 γ⟩, hc_fst n γ, sub_self]
      rw [smul_zero, sub_self]
      change 0 = (discreteNormalH1Equiv G M N).symm ((hsSlantCocycle cF1 γ : Z1 N M) : H1 N M)
      rw [hzero, QuotientAddGroup.mk_zero, map_zero]

/-- **Exactness of the degree-two Hochschild–Serre sequence** for profinite `G`, closed normal `N`,
and discrete `M`: `hsEdge x = 0 ↔ x ∈ im(explicitInfl2)` on `ker(explicitRes2)`. -/
theorem mem_ker_hsEdge_iff_mem_range_explicitInfl2 [CompactSpace G] [TotallyDisconnectedSpace G]
    [DiscreteTopology M] (hN : IsClosed (N : Set G))
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] (x : (explicitRes2 G M N).ker) :
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    hsEdge G M N hN x = 0 ↔
      ∃ y : H2 (G ⧸ N) (FixedPoints.addSubgroup N M), explicitInfl2 G M N y = x.1 := by
  classical
  intro _
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  constructor
  · intro hx
    obtain ⟨c₀, hc₀⟩ := exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN x
    have hxF1 : hsEdgeF1 G M N hN c₀ = 0 := by
      have hsub : x = f1Z2ToKerRes2 c₀ := Subtype.ext hc₀.symm
      rwa [hsub, hsEdge_mk_of_mem_F1Z2] at hx
    change ((hsProjectedCocycle _ _ c₀ _ : Z1 (G ⧸ N) (DiscreteNormalH1 G M N)) :
      H1 (G ⧸ N) (DiscreteNormalH1 G M N)) = 0 at hxF1
    rw [H1pi_eq_zero_iff, mem_B1_iff] at hxF1
    obtain ⟨w, hw⟩ := hxF1
    rcases QuotientAddGroup.mk_surjective (discreteNormalH1Equiv G M N w) with ⟨z, hz⟩
    obtain ⟨s, hs_cont, hs_sec, hs_one⟩ := TauCeti.exists_continuous_section N hN
    let m : G → N := fun g => ⟨(s (g : G ⧸ N))⁻¹ * g, QuotientGroup.eq.1 (hs_sec (g : G ⧸ N))⟩
    have hm_cont : Continuous m :=
      (((hs_cont.comp QuotientGroup.continuous_mk).inv).mul continuous_id).subtype_mk _
    have hm_N (n : N) : m (n : G) = n := Subtype.ext (by
      have hqn : ((n : G) : G ⧸ N) = QuotientGroup.mk 1 := by
        rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff]; exact n.2
      change (s ((n : G) : G ⧸ N))⁻¹ * (n : G) = (n : G); rw [hqn, hs_one, inv_one, one_mul])
    let ztilde : G → M := fun g => (z : N → M) (m g)
    have hztilde_cont : Continuous ztilde := (mem_Z1_iff.1 z.2).1.comp hm_cont
    have hztilde_Z1 : (fun n : N => ztilde (n : G)) ∈ Z1 N M := by
      have heq : (fun n : N => ztilde (n : G)) = (z : N → M) :=
        funext fun n => by simp only [ztilde, hm_N]
      rw [heq]; exact z.2
    have hdz_F1 : ⟨d1 G M ztilde, B2_le_Z2 G M (mem_B2_iff.2 ⟨ztilde, hztilde_cont, rfl⟩)⟩ ∈
        F1Z2 G M N := by
      intro n₁ n₂
      rw [show (⟨d1 G M ztilde, _⟩ : Z2 G M).1 ((n₁ : G), (n₂ : G)) =
          d1 G M ztilde ((n₁ : G), (n₂ : G)) from rfl, d1_apply, ← Subgroup.coe_mul]
      simp only [ztilde, hm_N]
      have hcoc := (mem_Z1_iff.1 z.2).2 n₁ n₂; rw [Subgroup.smul_def] at hcoc
      linear_combination (norm := abel) -hcoc
    let c' : F1Z2 G M N := c₀ - ⟨⟨d1 G M ztilde,
      B2_le_Z2 G M (mem_B2_iff.2 ⟨ztilde, hztilde_cont, rfl⟩)⟩, hdz_F1⟩
    have hc'_H2 : (c'.1 : H2 G M) = x.1 := by
      rw [← hc₀, H2pi_eq_iff]
      change (c₀.1 : G × G → M) - d1 G M ztilde - (c₀.1 : G × G → M) ∈ B2 G M
      rw [sub_sub_cancel_left]; exact neg_mem (mem_B2_iff.2 ⟨ztilde, hztilde_cont, rfl⟩)
    have hc'_slant_B1 (γ : G) : (hsSlantCocycle c' γ : N → M) ∈ B1 N M := by
      have h1 : ((hsSlantCocycle c₀ γ : Z1 N M) : H1 N M) = γ • (z : H1 N M) - (z : H1 N M) := by
        have hq := congrArg (discreteNormalH1Equiv G M N) (hw (γ : G ⧸ N))
        change discreteNormalH1Equiv G M N ((γ : G ⧸ N) • w - w) =
          discreteNormalH1Equiv G M N ((discreteNormalH1Equiv G M N).symm
            ((hsSlantCocycle c₀ γ : Z1 N M) : H1 N M)) at hq
        rw [AddEquiv.apply_symm_apply, map_sub, discreteNormalH1Equiv_smul, ← hz] at hq
        exact hq.symm
      have h2 := hsSlantClass_d1 hztilde_cont hztilde_Z1 hdz_F1 γ
      have hsub : ((hsSlantCocycle c' γ : Z1 N M) : H1 N M) = 0 := by
        have hcoc_eq : hsSlantCocycle c' γ =
            hsSlantCocycle c₀ γ - hsSlantCocycle ⟨⟨d1 G M ztilde,
              B2_le_Z2 G M (mem_B2_iff.2 ⟨ztilde, hztilde_cont, rfl⟩)⟩, hdz_F1⟩ γ :=
          Subtype.ext (funext fun n => hsSlant_sub _ _ γ n)
        have hz_eq : (⟨fun n : N => ztilde (n : G), hztilde_Z1⟩ : Z1 N M) = z :=
          Subtype.ext (funext fun n => by simp only [ztilde, hm_N])
        rw [hcoc_eq, QuotientAddGroup.mk_sub, h1, h2, hz_eq, sub_self]
      exact H1pi_eq_zero_iff.1 hsub
    -- Step 2: kill `G × N` via `b₁(g) = -c'(s(gN), m(g))`.
    let b₁ : G → M := fun g => -(c'.1 : G × G → M) (s (g : G ⧸ N), (m g : G))
    have hb₁_cont : Continuous b₁ :=
      ((mem_Z2_iff.1 c'.1.2).1.comp
        ((hs_cont.comp QuotientGroup.continuous_mk).prodMk
          (continuous_subtype_val.comp hm_cont))).neg
    have hb₁_N (n : N) : b₁ (n : G) = 0 := by
      have hqn : ((n : G) : G ⧸ N) = QuotientGroup.mk 1 := by
        rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff]; exact n.2
      simp only [b₁, hqn, hs_one, hm_N]; simpa using neg_eq_zero.2 (c'.2 1 n)
    let c₁ : Z2 G M := c'.1 - ⟨d1 G M b₁, B2_le_Z2 G M (mem_B2_iff.2 ⟨b₁, hb₁_cont, rfl⟩)⟩
    have hc₁_snd (g : G) (n : N) : (c₁ : G × G → M) (g, (n : G)) = 0 := by
      have hsg : s (g : G ⧸ N) * (m g : G) = g := mul_inv_cancel_left _ _
      have hgn : ((g * (n : G) : G) : G ⧸ N) = (g : G ⧸ N) := QuotientGroup.mk_mul_of_mem g n.2
      have hm_mul : (m (g * (n : G)) : G) = (m g : G) * (n : G) := by
        change (s ((g * (n : G) : G) : G ⧸ N))⁻¹ * (g * (n : G)) =
          ((s (g : G ⧸ N))⁻¹ * g) * (n : G); rw [hgn, mul_assoc]
      have hcoc := (mem_Z2_iff.1 c'.1.2).2 (s (g : G ⧸ N)) (m g : G) (n : G)
      rw [hsg, c'.2 (m g) n, smul_zero, zero_add] at hcoc
      rw [show (c₁ : G × G → M) (g, (n : G)) =
          (c'.1 : G × G → M) (g, (n : G)) - d1 G M b₁ (g, (n : G)) from rfl,
        d1_apply, hb₁_N n, smul_zero]
      simp only [b₁, hgn, hm_mul]; linear_combination (norm := abel) hcoc
    have hc₁_B1 (γ : G) : (fun n : N => (c₁ : G × G → M) ((n : G), γ)) ∈ B1 N M := by
      obtain ⟨a, ha⟩ := mem_B1_iff.1 (hc'_slant_B1 γ)
      refine mem_B1_iff.2 ⟨-(a + b₁ γ), fun n => ?_⟩
      have h1 := ha n; have h2 := hsSlant_d1_eq b₁ γ n
      have h3 : hsSlant (N₀ := N) (c₁ : G × G → M) γ n = -(c₁ : G × G → M) ((n : G), γ) := by
        rw [hsSlant_apply, hc₁_snd γ ⟨γ⁻¹ * (n : G) * γ, ‹N.Normal›.conj_mem' (n : G) n.2 γ⟩,
          zero_sub]
      have hsub := hsSlant_sub (N₀ := N) (c'.1 : G × G → M) (d1 G M b₁) γ n
      change hsSlant (N₀ := N) (c₁ : G × G → M) γ n = _ at hsub
      rw [h3, h2, hb₁_N (inverseConjugationHom N γ n), hb₁_N n, smul_zero, sub_self, zero_sub,
        d0_apply, Subgroup.smul_def] at hsub
      rw [coe_hsSlantCocycle] at h1
      change n • a - a = hsSlant (N₀ := N) (c'.1 : G × G → M) γ n at h1
      rw [Subgroup.smul_def] at h1 ⊢; rw [smul_neg, smul_add]
      linear_combination (norm := abel) hsub - h1
    -- Step 3: kill `N × G` via locally constant `e = pick ∘ Φ` (Tube Lemma).
    let Φ : G ⧸ N → (N → M) := fun q n => (c₁ : G × G → M) ((n : G), s q)
    let pick : (N → M) → M := fun f =>
      if f = 0 then 0
      else if h : ∃ a : M, ∀ n : N, n • a - a = f n then Classical.choose h else 0
    let e : G ⧸ N → M := fun q => pick (Φ q)
    have he_cont : Continuous e := by
      have hF : Continuous fun p : (G ⧸ N) × N => (c₁ : G × G → M) ((p.2 : G), s p.1) :=
        (mem_Z2_iff.1 c₁.2).1.comp
          ((continuous_subtype_val.comp continuous_snd).prodMk (hs_cont.comp continuous_fst))
      rw [continuous_iff_continuousAt]; intro q₀
      obtain ⟨U, hUo, hqU, hUeq⟩ := exists_open_nhds_eq_on_compact hF q₀
      rw [ContinuousAt, congrFun (nhds_discrete M) (e q₀), Filter.tendsto_pure]
      refine Filter.mem_of_superset (hUo.mem_nhds hqU) fun q hq => ?_
      exact congrArg pick (funext fun n => hUeq q hq n)
    have he_one : e (1 : G ⧸ N) = 0 := by
      have hΦ1 : Φ (1 : G ⧸ N) = 0 := funext fun n => by
        change (c₁ : G × G → M) ((n : G), s (QuotientGroup.mk 1)) = 0
        rw [hs_one]; exact hc₁_snd (n : G) 1
      change pick (Φ (1 : G ⧸ N)) = 0; rw [hΦ1]; simp [pick]
    have he_spec (q : G ⧸ N) (n : N) : (n : G) • e q - e q = (c₁ : G × G → M) ((n : G), s q) := by
      change (n : G) • pick (Φ q) - pick (Φ q) = Φ q n
      by_cases h0 : Φ q = 0
      · rw [h0]; simp [pick]
      · have hex : ∃ a : M, ∀ n' : N, n' • a - a = Φ q n' := mem_B1_iff.1 (hc₁_B1 (s q))
        have hpick : pick (Φ q) = Classical.choose hex := by simp only [pick, h0, ↓reduceIte, hex,
          ↓reduceDIte]
        rw [hpick]; simpa only [Subgroup.smul_def] using Classical.choose_spec hex n
    let eG : G → M := fun g => e (g : G ⧸ N)
    have heG_cont : Continuous eG := he_cont.comp QuotientGroup.continuous_mk
    have heG_N (n : N) : eG (n : G) = 0 := by
      simp only [eG, (QuotientGroup.eq_one_iff _).2 n.2, he_one]
    let c₂ : Z2 G M := c₁ - ⟨d1 G M eG, B2_le_Z2 G M (mem_B2_iff.2 ⟨eG, heG_cont, rfl⟩)⟩
    have hc₂_snd (g : G) (n : N) : (c₂ : G × G → M) (g, (n : G)) = 0 := by
      rw [show (c₂ : G × G → M) (g, (n : G)) =
          (c₁ : G × G → M) (g, (n : G)) - d1 G M eG (g, (n : G)) from rfl,
        d1_apply, hc₁_snd g n, heG_N n, smul_zero]
      simp only [eG, QuotientGroup.mk_mul_of_mem g n.2]; abel
    have hc₂_fst (n : N) (g : G) : (c₂ : G × G → M) ((n : G), g) = 0 := by
      have hng : eG ((n : G) * g) = eG g := by
        simp only [eG, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 n.2, one_mul]
      have hc₁_right :
          (c₁ : G × G → M) ((n : G), g) = (c₁ : G × G → M) ((n : G), s (g : G ⧸ N)) := by
        have h := groupCohomology.apply_mul_snd_of_isCocycle₂_of_vanishing
          (mem_Z2_iff.1 c₁.2).2 hc₁_snd n (s (g : G ⧸ N)) (m g)
        rwa [show s (g : G ⧸ N) * (m g : G) = g from mul_inv_cancel_left _ _] at h
      rw [show (c₂ : G × G → M) ((n : G), g) =
          (c₁ : G × G → M) ((n : G), g) - d1 G M eG ((n : G), g) from rfl,
        d1_apply, hc₁_right, hng, heG_N n, he_spec (g : G ⧸ N) n]; abel
    have hc₂_coc := (mem_Z2_iff.1 c₂.2).2
    have hc₂_H2 : (c₂ : H2 G M) = x.1 := by
      rw [← hc'_H2, H2pi_eq_iff]
      change (c'.1 : G × G → M) - d1 G M b₁ - d1 G M eG - (c'.1 : G × G → M) ∈ B2 G M
      rw [show (c'.1 : G × G → M) - d1 G M b₁ - d1 G M eG - (c'.1 : G × G → M) =
          -(d1 G M b₁ + d1 G M eG) by abel]
      exact neg_mem (add_mem (mem_B2_iff.2 ⟨b₁, hb₁_cont, rfl⟩)
        (mem_B2_iff.2 ⟨eG, heG_cont, rfl⟩))
    refine ⟨descendZ2 c₂ (fun g h n n' => by
      rw [groupCohomology.apply_mul_snd_of_isCocycle₂_of_vanishing hc₂_coc hc₂_snd,
        groupCohomology.apply_mul_fst_of_isCocycle₂_of_vanishing hc₂_coc hc₂_snd hc₂_fst])
      (groupCohomology.smul_apply_of_isCocycle₂_of_vanishing hc₂_coc hc₂_snd hc₂_fst),
      (explicitInfl2_descendZ2 _ _ _).trans hc₂_H2⟩
  · rintro ⟨y, hy⟩
    have hsub : x = ⟨explicitInfl2 G M N y, by
        rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, explicitRes2_comp_explicitInfl2,
          AddMonoidHom.zero_apply]⟩ := Subtype.ext hy.symm
    rw [hsub]; exact hsEdge_explicitInfl2_eq_zero G M N hN y

/-- Naturality of the canonical `hsEdge` under a compatible pair `(φ, f)` mapping `N'` into `N`. -/
theorem hsEdge_pullback [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    (hN : IsClosed (N : Set G))
    {H : Type u'} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    {M' : Type v'} [AddCommGroup M'] [TopologicalSpace M'] [IsTopologicalAddGroup M']
    [DiscreteTopology M'] [DistribMulAction H M'] [ContinuousSMul H M']
    {N' : Subgroup H} [N'.Normal] (hN' : IsClosed (N' : Set H))
    (φ : H →ₜ* G) (φN : N' →ₜ* N) (hφN : ∀ n : N', (φN n : G) = φ n)
    (φQ : H ⧸ N' →ₜ* G ⧸ N) (hφQ : ∀ h : H, φQ (h : H ⧸ N') = (φ h : G ⧸ N))
    (f : M →+ M') (hφf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (x : (explicitRes2 G M N).ker) :
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    let _ := continuousSMul_discreteNormalH1 (G := H) (M := M') (N := N') hN'
    let fH1 : DiscreteNormalH1 G M N →+ DiscreteNormalH1 H M' N' :=
      (discreteNormalH1Equiv H M' N').symm.toAddMonoidHom.comp
        ((explicitMap1 N M N' M' φN f continuous_of_discreteTopology
          (fun n m => by simpa only [Subgroup.smul_def, hφN] using hφf n m)).comp
          (discreteNormalH1Equiv G M N).toAddMonoidHom)
    explicitMap1 (G ⧸ N) (DiscreteNormalH1 G M N) (H ⧸ N') (DiscreteNormalH1 H M' N')
        φQ fH1 continuous_of_discreteTopology
        (fun q p => by
          induction q using QuotientGroup.induction_on with | H h =>
            apply (discreteNormalH1Equiv H M' N').injective
            rw [discreteNormalH1Equiv_smul]
            simp only [fH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
              AddEquiv.apply_symm_apply, hφQ, discreteNormalH1Equiv_smul]
            rcases QuotientAddGroup.mk_surjective (discreteNormalH1Equiv G M N p) with ⟨z, hz⟩
            rw [← hz, smul_mk, explicitMap1_mk, explicitMap1_mk, smul_mk]
            congr 1; ext n'
            rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply,
              DistribSMul.toAddMonoidHom_apply, DistribSMul.toAddMonoidHom_apply, hφf]
            congr 2; apply congrArg (z : N → M); apply Subtype.ext
            simp only [inverseConjugationHom_apply, hφN, map_mul, map_inv])
        (hsEdge G M N hN x) =
      hsEdge H M' N' hN' ⟨explicitMap2 G M H M' φ f continuous_of_discreteTopology hφf x.1, by
        obtain ⟨c, hc⟩ := exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN x
        rw [← hc, AddMonoidHom.mem_ker, explicitMap2_mk, explicitRes2_mk, H2pi_eq_zero_iff]
        refine mem_B2_iff'.2 ⟨0, continuous_const, fun n₁ n₂ => ?_⟩
        simp only [Pi.zero_apply, smul_zero, sub_self, add_zero, cocyclesMap2_apply,
          ContinuousMonoidHom.subgroupSubtype_apply, ← hφN, c.2 (φN n₁) (φN n₂), map_zero]⟩ := by
  intro _ _ fH1
  obtain ⟨c, hc⟩ := exists_F1Z2_rep_of_mem_ker_explicitRes2 G M N hN x
  have hc' : cocyclesMap2 G M H M' φ f continuous_of_discreteTopology hφf c.1 ∈ F1Z2 H M' N' :=
    fun n₁ n₂ => by rw [cocyclesMap2_apply, ← hφN, ← hφN, c.2 (φN n₁) (φN n₂), map_zero]
  have hx1 : x = f1Z2ToKerRes2 c := Subtype.ext hc.symm
  have hx2 : ∀ hmem : explicitMap2 G M H M' φ f continuous_of_discreteTopology hφf x.1 ∈
      (explicitRes2 H M' N').ker,
      (⟨explicitMap2 G M H M' φ f continuous_of_discreteTopology hφf x.1, hmem⟩ :
        (explicitRes2 H M' N').ker) =
      f1Z2ToKerRes2 (⟨cocyclesMap2 G M H M' φ f continuous_of_discreteTopology hφf c.1, hc'⟩ :
        F1Z2 H M' N') := fun _ => Subtype.ext (by
    change explicitMap2 G M H M' φ f continuous_of_discreteTopology hφf x.1 = _
    rw [← hc, explicitMap2_mk, coe_f1Z2ToKerRes2])
  rw [hx2 _, hx1, hsEdge_mk_of_mem_F1Z2, hsEdge_mk_of_mem_F1Z2]
  exact hsEdgeProjectedClass_pullback φ φN hφN φQ hφQ f continuous_of_discreteTopology hφf
    (discreteNormalH1Equiv G M N).symm.toAddMonoidHom (discreteNormalH1Equiv_symm_smul G M N)
    (discreteNormalH1Equiv H M' N').symm.toAddMonoidHom (discreteNormalH1Equiv_symm_smul H M' N')
    fH1 continuous_of_discreteTopology _ (fun _ => by simp [fH1]) c _ hc' _

/-- Corestriction naturality of the canonical `hsEdge` for an open finite-index subgroup `U ≤ G`
containing the closed normal subgroup `N`. -/
theorem hsEdge_corestriction [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    (hN : IsClosed (N : Set G)) {U : Subgroup G} (hNU : N ≤ U) (hU : IsOpen (U : Set G))
    [U.FiniteIndex] (x : (explicitRes2 U M (N.subgroupOf U)).ker) :
    let _ : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
    let _ : (U.map (QuotientGroup.mk' N)).FiniteIndex := finiteIndex_map_quotientMk hNU
    have hNU_closed : IsClosed ((N.subgroupOf U : Subgroup U) : Set U) :=
      hN.preimage continuous_subtype_val
    let _ := continuousSMul_discreteNormalH1 (G := G) (M := M) (N := N) hN
    let _ := continuousSMul_discreteNormalH1 (G := U) (M := M) (N := N.subgroupOf U) hNU_closed
    let eU := subgroupQuotientContinuousMulEquivMap (N := N) hU
    let fH1 : DiscreteNormalH1 U M (N.subgroupOf U) →+ DiscreteNormalH1 G M N :=
      (discreteNormalH1Equiv G M N).symm.toAddMonoidHom.comp
        ((h1SubgroupOfToNormal hNU).comp
          (discreteNormalH1Equiv U M (N.subgroupOf U)).toAddMonoidHom)
    hsEdge G M N hN ⟨explicitCor2 G M U hU x.1, by
        obtain ⟨c, hc⟩ := exists_F1Z2_rep_of_mem_ker_explicitRes2 U M (N.subgroupOf U) hNU_closed x
        rw [← hc, AddMonoidHom.mem_ker, explicitCor2_mk, explicitRes2_mk, H2pi_eq_zero_iff]
        refine mem_B2_iff'.2 ⟨0, continuous_const, fun n₁ n₂ => ?_⟩
        simp [cocyclesMap2_apply,
          cocyclesCor2_mem_F1Z2 hNU Quotient.out Quotient.out_eq hU c n₁ n₂]⟩ =
      explicitCor1 (G ⧸ N) (DiscreteNormalH1 G M N) (U.map (QuotientGroup.mk' N))
        (isOpen_map_quotientMk hU)
        (explicitMap1 (U ⧸ N.subgroupOf U) (DiscreteNormalH1 U M (N.subgroupOf U))
          (U.map (QuotientGroup.mk' N)) (DiscreteNormalH1 G M N)
          eU.symm fH1 continuous_of_discreteTopology
          (fun q p => by
            rcases QuotientGroup.mk_surjective (eU.symm q) with ⟨u, hu⟩
            have hq : q = eU (u : U ⧸ N.subgroupOf U) := by rw [← eU.apply_symm_apply q, ← hu]
            subst hq
            have hsymm : (eU.symm : U.map (QuotientGroup.mk' N) →ₜ* U ⧸ N.subgroupOf U)
                (eU (u : U ⧸ N.subgroupOf U)) = (u : U ⧸ N.subgroupOf U) := eU.symm_apply_apply _
            rw [hsymm]; apply (discreteNormalH1Equiv G M N).injective
            rw [show (eU (u : U ⧸ N.subgroupOf U) : U.map (QuotientGroup.mk' N)) • fH1 p =
                ((u : G) : G ⧸ N) • fH1 p from by
                  change (eU (u : U ⧸ N.subgroupOf U) : G ⧸ N) • fH1 p = _
                  rw [coe_subgroupQuotientContinuousMulEquivMap_mk],
              discreteNormalH1Equiv_smul]
            simp only [fH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
              AddEquiv.apply_symm_apply, discreteNormalH1Equiv_smul, h1SubgroupOfToNormal_smul])
          (hsEdge U M (N.subgroupOf U) hNU_closed x)) := by
  intro _ _ hNU_closed _ _ eU fH1
  obtain ⟨c, hc⟩ := exists_F1Z2_rep_of_mem_ker_explicitRes2 U M (N.subgroupOf U) hNU_closed x
  have hcor_mem := cocyclesCor2_mem_F1Z2 hNU Quotient.out Quotient.out_eq hU c
  have hxU : x = f1Z2ToKerRes2 c := Subtype.ext hc.symm
  have hxG : ∀ hmem : explicitCor2 G M U hU x.1 ∈ (explicitRes2 G M N).ker,
      (⟨explicitCor2 G M U hU x.1, hmem⟩ : (explicitRes2 G M N).ker) =
      f1Z2ToKerRes2 (⟨cocyclesCor2 G M U Quotient.out Quotient.out_eq hU c.1, hcor_mem⟩ :
        F1Z2 G M N) := fun _ => Subtype.ext (by
    change explicitCor2 G M U hU x.1 = _; rw [← hc, explicitCor2_mk, coe_f1Z2ToKerRes2])
  rw [hxG _, hxU, hsEdge_mk_of_mem_F1Z2, hsEdge_mk_of_mem_F1Z2]
  have hcontU : Continuous (fun u : U =>
      (discreteNormalH1Equiv G M N).symm (h1SubgroupOfToNormal hNU
        ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) : H1 (N.subgroupOf U) M))) := by
    have heq : (fun u : U =>
        (discreteNormalH1Equiv G M N).symm (h1SubgroupOfToNormal hNU
          ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) : H1 (N.subgroupOf U) M))) =
        fun u => fH1 ((discreteNormalH1Equiv U M (N.subgroupOf U)).symm
          ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) : H1 (N.subgroupOf U) M)) :=
      funext fun u => by simp [fH1]
    rw [heq]; exact continuous_of_discreteTopology.comp (continuous_hsSlant_discreteNormalH1
      hNU_closed c)
  have hproj := hsEdgeProjectedSubgroup_corestriction (G := G) (M := M) (N := N)
    (P := DiscreteNormalH1 G M N) hNU hU (discreteNormalH1Equiv G M N).symm.toAddMonoidHom
    (discreteNormalH1Equiv_symm_smul G M N) c hcontU
    (continuous_hsSlant_discreteNormalH1 hN _)
  refine hproj.trans ?_
  congr 1
  simp only [hsEdgeProjectedSubgroup, hsEdgeF1, hsEdgeProjectedClass, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  rw [explicitMap1_mk]; congr 1; ext q
  rcases QuotientGroup.mk_surjective (eU.symm q) with ⟨u, hu⟩
  have hq : q = eU (u : U ⧸ N.subgroupOf U) := by rw [← eU.apply_symm_apply q, ← hu]
  subst hq
  rw [cocyclesMap1_apply]
  have hsymm : (eU.symm : U.map (QuotientGroup.mk' N) →ₜ* U ⧸ N.subgroupOf U)
      (eU (u : U ⧸ N.subgroupOf U)) = (u : U ⧸ N.subgroupOf U) := eU.symm_apply_apply _
  rw [hsymm]; dsimp only [eU]
  refine (coe_hsProjectedSubgroupCocycle_mk hNU hU _ _ c hcontU u).trans ?_
  change _ = fH1 ((discreteNormalH1Equiv U M (N.subgroupOf U)).symm
    ((hsSlantCocycle c u : Z1 (N.subgroupOf U) M) : H1 (N.subgroupOf U) M))
  simp [fH1]

end CanonicalEdge

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta
