/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.QuasiRegularAlgebra
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.RepresentationTheory.Continuous.SpectralGap

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.InnerProductSpace.RankOne

/-!
# Quasi-Regular Spectral Gap and Compact Operator Ideals

This module develops Bekka and Kalantar's spectral-gap theory for quasi-regular representations
$\lambda_{G/H}$ of discrete groups $G$ on coset spaces $G/H$ and the resulting compact-operator
ideal structure inside the quasi-regular group $C^*$-algebra $C^*_{\lambda_{G/H}}(G)$ under
standard Lean axioms.

Given a subgroup $H \le G$, the restricted unitary representation of $H$ on the orthogonal
complement $\ell^2((G/H) \setminus \{1 \cdot H\}, \mathbb{C})$ of the base coset vector
$\delta_{1 \cdot H} \in \ell^2(G/H, \mathbb{C})$ governs whether $C^*_{\lambda_{G/H}}(G)$ contains
the algebra $\mathcal{K}(\ell^2(G/H, \mathbb{C}))$ of compact operators:

1. A proper subgroup $H \subsetneq G$ has *quasi-regular spectral gap*
   (`Subgroup.HasQuasiRegularSpectralGap G H`) when the restricted unitary representation
   `Subgroup.puncturedQuasiRegularRep G H` on $\ell^2((G/H) \setminus \{1 \cdot H\}, \mathbb{C})$
   does not have almost invariant vectors; equivalently, a finite subset $F \subseteq H$ satisfies
   a uniform quadratic displacement lower bound, forcing $G/H$ to be infinite.
2. Whenever `Subgroup.HasQuasiRegularSpectralGap G H` holds, the rank-one orthogonal projection
   onto $\mathbb{C} \delta_{1 \cdot H}$ is an operator-norm limit of powers of a self-adjoint
   averaging element in $C^*_{\lambda_{G/H}}(G)$, whence all compact operators on
   $\ell^2(G/H, \mathbb{C})$ belong to `CStarAlgebra.quasiRegularSubalgebra G H` and restrict to
   a nonzero, proper, minimal nonzero closed two-sided ideal
   `CStarAlgebra.quasiRegularCompactIdeal G H` of `CStarAlgebra.QuasiRegularCStar G H`.
3. Every proper subgroup $H \subsetneq G$ admitting a free group on two generators acting freely on
   $(G/H) \setminus \{1 \cdot H\}$ has quasi-regular spectral gap, whereas any element
   $w \in N_G(H) \setminus H$ obstructs both quasi-regular spectral gap and containment of the
   compact operators inside `CStarAlgebra.quasiRegularSubalgebra G H`.

## Main declarations

* `Subgroup.PuncturedCoset`, `Subgroup.instMulActionPuncturedCoset`,
  `Subgroup.puncturedQuasiRegularRep`, `Subgroup.isUnitary_puncturedQuasiRegularRep`: non-identity
  left cosets $(G/H) \setminus \{1 \cdot H\}$ and the restricted unitary representation of $H$ on
  $\ell^2((G/H) \setminus \{1 \cdot H\}, \mathbb{C})$.
* `Subgroup.HasQuasiRegularSpectralGap`, `Subgroup.hasQuasiRegularSpectralGap_iff_exists_finset`,
  `Subgroup.hasQuasiRegularSpectralGap_iff_exists_finset_orthogonal`,
  `Subgroup.HasQuasiRegularSpectralGap.infinite_quotient`: quasi-regular spectral-gap predicate,
  concrete finite-set $\ell^2$ inequalities, and infinitude of $G/H$.
* `CStarAlgebra.compactTwoSidedIdeal_subset_quasiRegularSubalgebra`,
  `CStarAlgebra.quasiRegularCompactIdeal`, `CStarAlgebra.image_coe_quasiRegularCompactIdeal`,
  `CStarAlgebra.quasiRegularCompactIdeal_ne_bot`, `CStarAlgebra.quasiRegularCompactIdeal_ne_top`,
  `CStarAlgebra.quasiRegularCompactIdeal_le_of_ne_bot`: compact-ideal containment and minimal
  nonzero proper closed two-sided ideal structure in $C^*_{\lambda_{G/H}}(G)$.
* `Subgroup.hasQuasiRegularSpectralGap_of_freeGroup_free_orbit`,
  `Subgroup.not_hasQuasiRegularSpectralGap_of_mem_normalizer`,
  `Subgroup.not_compactTwoSidedIdeal_subset_quasiRegularSubalgebra_of_mem_normalizer`: free-orbit
  sufficient criterion via $\mathbb{F}_2$ and normalizer obstructions.
-/

public section

noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ENNReal InnerProductSpace NNReal

universe u

/-! ### Punctured Coset Space and Quasi-Regular Spectral-Gap Subgroups -/

namespace Subgroup

section PuncturedCoset

private lemma coset_eq_base_iff {G : Type u} [Group G] {H : Subgroup G} {g : G} :
    (g : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]

private lemma smul_base_coset {G : Type u} [Group G] (H : Subgroup G) (h : H) :
    (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
  rw [mul_one, coset_eq_base_iff]
  exact h.2

private lemma smul_ne_base_coset {G : Type u} [Group G] {H : Subgroup G} (h : H)
    {x : G ⧸ H} (hx : x ≠ ((1 : G) : G ⧸ H)) : (h : G) • x ≠ ((1 : G) : G ⧸ H) := by
  intro h1
  apply hx
  calc x = ((h⁻¹ : H) : G) • ((h : G) • x) := by simp [smul_smul]
    _ = ((h⁻¹ : H) : G) • ((1 : G) : G ⧸ H) := by rw [h1]
    _ = ((1 : G) : G ⧸ H) := smul_base_coset H h⁻¹

/-- The punctured left coset space $(G/H) \setminus \{1 \cdot H\}$ of non-identity left cosets of
a subgroup $H \le G$. -/
@[ext]
structure PuncturedCoset (G : Type u) [Group G] (H : Subgroup G) : Type u where
  /-- Underlying left coset in $G / H$. -/
  val : G ⧸ H
  /-- Proof that the coset is distinct from the identity coset $1 \cdot H$. -/
  ne_one : val ≠ ((1 : G) : G ⧸ H)

/-- Left multiplication action of $H$ on the punctured coset space $(G/H) \setminus \{1 \cdot H\}$,
preserving the complement of the identity coset $1 \cdot H$. -/
instance instMulActionPuncturedCoset (G : Type u) [Group G] (H : Subgroup G) :
    MulAction H (PuncturedCoset G H) where
  smul h x := ⟨(h : G) • x.val, by exact smul_ne_base_coset h x.ne_one⟩
  one_smul x := PuncturedCoset.ext (one_smul G x.val)
  mul_smul h₁ h₂ x := PuncturedCoset.ext (mul_smul (h₁ : G) (h₂ : G) x.val)

namespace PuncturedCoset

@[simp, grind =]
theorem val_smul {G : Type u} [Group G] {H : Subgroup G} (h : H) (x : PuncturedCoset G H) :
    (h • x).val = (h : G) • x.val := by
  rfl

@[simp]
theorem smul_eq_iff {G : Type u} [Group G] {H : Subgroup G} {h : H}
    {x y : PuncturedCoset G H} :
    h • x = y ↔ (h : G) • x.val = y.val :=
  ⟨fun hxy ↦ by rw [← hxy, val_smul], fun hxy ↦ PuncturedCoset.ext hxy⟩

/-- Canonical bijection between `PuncturedCoset G H` and `{x : G ⧸ H // x ≠ 1 · H}`. -/
def equivSubtype (G : Type u) [Group G] (H : Subgroup G) :
    PuncturedCoset G H ≃ {x : G ⧸ H // x ≠ ((1 : G) : G ⧸ H)} where
  toFun x := ⟨x.val, x.ne_one⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

@[simp, grind =]
theorem equivSubtype_apply_coe {G : Type u} [Group G] {H : Subgroup G}
    (x : PuncturedCoset G H) :
    ((equivSubtype G H x : {y : G ⧸ H // y ≠ ((1 : G) : G ⧸ H)}) : G ⧸ H) = x.val := by
  rfl

@[simp, grind =]
theorem val_equivSubtype_symm {G : Type u} [Group G] {H : Subgroup G}
    (x : {y : G ⧸ H // y ≠ ((1 : G) : G ⧸ H)}) :
    ((equivSubtype G H).symm x).val = x.1 := by
  rfl

/-- The punctured coset space `PuncturedCoset G H` is nonempty if and only if $H \neq \top$. -/
theorem nonempty_iff {G : Type u} [Group G] {H : Subgroup G} :
    Nonempty (PuncturedCoset G H) ↔ H ≠ ⊤ := by
  constructor
  · rintro ⟨x⟩ htop
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.val
    apply x.ne_one
    rw [← hg, coset_eq_base_iff]
    exact htop ▸ Subgroup.mem_top g
  · intro hne
    have hex : ∃ g : G, g ∉ H := by
      by_contra! hall
      apply hne
      ext g
      simp [hall g]
    obtain ⟨g, hg⟩ := hex
    exact ⟨⟨(g : G ⧸ H), fun h1 ↦ hg (coset_eq_base_iff.mp h1)⟩⟩

end PuncturedCoset

/-- Restricted unitary representation of $H$ on $\ell^2((G/H) \setminus \{1 \cdot H\}, \mathbb{C})$
acting by left translation $(\pi(h)\eta)(x) = \eta(h^{-1} \cdot x)$. -/
def puncturedQuasiRegularRep (G : Type u) [Group G] (H : Subgroup G) :
    ContRepresentation ℂ H (lp (fun _ : PuncturedCoset G H ↦ ℂ) 2) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun h ↦ PaperLib.lpPermCLM (MulAction.toPerm h⁻¹)
      map_one' := by
        ext η x
        simp
      map_mul' := fun h₁ h₂ ↦ by
        ext η x
        change PaperLib.lpPermCLM (MulAction.toPerm (h₁ * h₂)⁻¹) η x =
          PaperLib.lpPermCLM (MulAction.toPerm h₁⁻¹)
            (PaperLib.lpPermCLM (MulAction.toPerm h₂⁻¹) η) x
        simp [mul_inv_rev, mul_smul] }

@[simp, grind =]
theorem puncturedQuasiRegularRep_apply {G : Type u} [Group G] (H : Subgroup G) (h : H)
    (η : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2) (x : PuncturedCoset G H) :
    puncturedQuasiRegularRep G H h η x = η (h⁻¹ • x) := by
  rfl

/-- The restricted quasi-regular representation `puncturedQuasiRegularRep G H` is unitary. -/
theorem isUnitary_puncturedQuasiRegularRep (G : Type u) [Group G] (H : Subgroup G) :
    (puncturedQuasiRegularRep G H).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro h η
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
    ((MulAction.toPerm h⁻¹).tsum_eq fun x ↦ ‖η x‖ ^ (2 : ENNReal).toReal)

/-- A subgroup $H \le G$ has *quasi-regular spectral gap* ($H \in \mathrm{Sub}_{\mathrm{sg}}(G)$ in
the sense of Bekka and Kalantar) if $H$ is a proper subgroup of $G$ and the restricted unitary
representation of $H$ on $\ell^2((G/H) \setminus \{1 \cdot H\}, \mathbb{C})$ does not admit almost
invariant unit vectors. -/
def HasQuasiRegularSpectralGap (G : Type u) [Group G] (H : Subgroup G) : Prop :=
  H ≠ ⊤ ∧ ¬ (puncturedQuasiRegularRep G H).HasAlmostInvariantVectors

theorem hasQuasiRegularSpectralGap_def (G : Type u) [Group G] (H : Subgroup G) :
    HasQuasiRegularSpectralGap G H =
      (H ≠ ⊤ ∧ ¬ (puncturedQuasiRegularRep G H).HasAlmostInvariantVectors) := by
  rfl

@[simp, grind =]
theorem hasQuasiRegularSpectralGap_iff {G : Type u} [Group G] {H : Subgroup G} :
    HasQuasiRegularSpectralGap G H ↔
      H ≠ ⊤ ∧ ¬ (puncturedQuasiRegularRep G H).HasAlmostInvariantVectors := by
  rfl

theorem HasQuasiRegularSpectralGap.ne_top {G : Type u} [Group G] {H : Subgroup G}
    (hH : HasQuasiRegularSpectralGap G H) : H ≠ ⊤ := hH.1

theorem HasQuasiRegularSpectralGap.not_hasAlmostInvariantVectors {G : Type u} [Group G]
    {H : Subgroup G} (hH : HasQuasiRegularSpectralGap G H) :
    ¬ (puncturedQuasiRegularRep G H).HasAlmostInvariantVectors := hH.2

/-- Characterization of `HasQuasiRegularSpectralGap G H` by a uniform quadratic displacement lower
bound over a finite subset $F \subseteq H$ on
$\ell^2((G/H) \setminus \{1 \cdot H\}, \mathbb{C})$. -/
theorem hasQuasiRegularSpectralGap_iff_exists_finset {G : Type u} [Group G] {H : Subgroup G} :
    HasQuasiRegularSpectralGap G H ↔
      H ≠ ⊤ ∧ ∃ (F : Finset H) (c : ℝ), 0 < c ∧
        ∀ η : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2,
          c * ‖η‖ ^ 2 ≤ ∑ h ∈ F, ‖puncturedQuasiRegularRep G H h η - η‖ ^ 2 := by
  rw [hasQuasiRegularSpectralGap_iff, ContRepresentation.not_hasAlmostInvariantVectors_iff]

private def restrictPunctured {G : Type u} [Group G] (H : Subgroup G)
    (ξ : lp (fun _ : G ⧸ H ↦ ℂ) 2) : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2 :=
  ⟨fun x ↦ ξ x.val, (memℓp_gen_iff (by norm_num)).mpr <|
    ((lp.memℓp ξ).summable (by norm_num)).comp_injective fun _ _ h ↦ PuncturedCoset.ext h⟩

private lemma puncturedCoset_val_injective {G : Type u} [Group G] (H : Subgroup G) :
    Function.Injective (PuncturedCoset.val : PuncturedCoset G H → G ⧸ H) :=
  fun _ _ h ↦ PuncturedCoset.ext h

private def extendPunctured {G : Type u} [Group G] (H : Subgroup G)
    (η : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2) : lp (fun _ : G ⧸ H ↦ ℂ) 2 := by
  classical
  refine ⟨fun x ↦ if hx : x = ((1 : G) : G ⧸ H) then 0 else η ⟨x, hx⟩,
    (memℓp_gen_iff (by norm_num)).mpr ?_⟩
  have hzero : ∀ x ∉ Set.range (PuncturedCoset.val : PuncturedCoset G H → G ⧸ H),
      ‖if hx : x = ((1 : G) : G ⧸ H) then (0 : ℂ) else η ⟨x, hx⟩‖ ^ (2 : ENNReal).toReal = 0 := by
    intro x hx_not
    have hx1 : x = ((1 : G) : G ⧸ H) := by
      by_contra hne
      exact hx_not ⟨⟨x, hne⟩, rfl⟩
    split_ifs
    norm_num
  rw [← (puncturedCoset_val_injective H).summable_iff hzero]
  refine ((lp.memℓp η).summable (by norm_num)).congr fun p ↦ ?_
  have hp : p.val ≠ ((1 : G) : G ⧸ H) := p.ne_one
  simp [Function.comp_apply, hp]

private lemma extendPunctured_apply_base {G : Type u} [Group G] (H : Subgroup G)
    (η : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2) :
    extendPunctured H η ((1 : G) : G ⧸ H) = 0 := by
  classical
  change (if hx : ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) then (0 : ℂ) else η ⟨_, hx⟩) = 0
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma extendPunctured_apply_of_ne {G : Type u} [Group G] (H : Subgroup G)
    (η : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2) {x : G ⧸ H}
    (hx : x ≠ ((1 : G) : G ⧸ H)) :
    extendPunctured H η x = η ⟨x, hx⟩ := by
  classical
  change (if h : x = ((1 : G) : G ⧸ H) then (0 : ℂ) else η ⟨x, h⟩) = η ⟨x, hx⟩
  split_ifs with h
  · exact absurd h hx
  · rfl

private lemma norm_extendPunctured {G : Type u} [Group G] (H : Subgroup G)
    (η : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2) :
    ‖extendPunctured H η‖ = ‖η‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  have hsupp : Function.support
        (fun x : G ⧸ H ↦ ‖extendPunctured H η x‖ ^ (2 : ENNReal).toReal) ⊆
      Set.range (PuncturedCoset.val : PuncturedCoset G H → G ⧸ H) := by
    intro x hx
    by_contra hx_not
    have hx1 : x = ((1 : G) : G ⧸ H) := by
      by_contra hne
      exact hx_not ⟨⟨x, hne⟩, rfl⟩
    apply hx
    dsimp only
    rw [hx1, extendPunctured_apply_base]
    norm_num
  rw [← (puncturedCoset_val_injective H).tsum_eq hsupp]
  refine tsum_congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [extendPunctured_apply_of_ne H η p.ne_one]

private lemma extendPunctured_restrictPunctured_of_apply_base {G : Type u} [Group G]
    (H : Subgroup G) {ξ : lp (fun _ : G ⧸ H ↦ ℂ) 2}
    (hξ : ξ ((1 : G) : G ⧸ H) = 0) :
    extendPunctured H (restrictPunctured H ξ) = ξ := by
  ext x
  by_cases hx : x = ((1 : G) : G ⧸ H)
  · subst hx
    rw [extendPunctured_apply_base, hξ]
  · rw [extendPunctured_apply_of_ne H _ hx]
    rfl

private lemma extendPunctured_puncturedQuasiRegularRep {G : Type u} [Group G] (H : Subgroup G)
    (h : H) (η : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2) :
    extendPunctured H (puncturedQuasiRegularRep G H h η - η) =
      CStarAlgebra.quasiRegularCLM G H (h : G) (extendPunctured H η) - extendPunctured H η := by
  ext x
  rw [lp.coeFn_sub, Pi.sub_apply, CStarAlgebra.quasiRegularCLM_apply]
  by_cases hx : x = ((1 : G) : G ⧸ H)
  · subst hx
    have hinv : (h : G)⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := smul_base_coset H h⁻¹
    rw [hinv, extendPunctured_apply_base, extendPunctured_apply_base, sub_zero]
  · have hinv_ne : (h : G)⁻¹ • x ≠ ((1 : G) : G ⧸ H) := smul_ne_base_coset h⁻¹ hx
    rw [extendPunctured_apply_of_ne H _ hx, extendPunctured_apply_of_ne H η hinv_ne,
      extendPunctured_apply_of_ne H η hx]
    rfl

/-- Characterization of `HasQuasiRegularSpectralGap G H` on the orthogonal complement
$\{\xi \in \ell^2(G/H, \mathbb{C}) : \langle \delta_{1 \cdot H}, \xi \rangle = 0\}$ inside
$\ell^2(G/H, \mathbb{C})$. -/
theorem hasQuasiRegularSpectralGap_iff_exists_finset_orthogonal {G : Type u} [Group G]
    {H : Subgroup G} :
    HasQuasiRegularSpectralGap G H ↔
      H ≠ ⊤ ∧ ∃ (F : Finset H) (c : ℝ), 0 < c ∧
        ∀ ξ : lp (fun _ : G ⧸ H ↦ ℂ) 2,
          ⟪PaperLib.ell2Basis (G ⧸ H) ((1 : G) : G ⧸ H), ξ⟫_ℂ = 0 →
            c * ‖ξ‖ ^ 2 ≤ ∑ h ∈ F, ‖CStarAlgebra.quasiRegularCLM G H (h : G) ξ - ξ‖ ^ 2 := by
  rw [hasQuasiRegularSpectralGap_iff_exists_finset]
  refine and_congr_right fun _ ↦ ⟨fun ⟨F, c, hc, hbound⟩ ↦ ⟨F, c, hc, fun ξ hξ ↦ ?_⟩,
    fun ⟨F, c, hc, hbound⟩ ↦ ⟨F, c, hc, fun η ↦ ?_⟩⟩
  · rw [PaperLib.inner_ell2Basis_left] at hξ
    let η := restrictPunctured H ξ
    have hξ_eq : extendPunctured H η = ξ := extendPunctured_restrictPunctured_of_apply_base H hξ
    have hnorm : ‖ξ‖ = ‖η‖ := by rw [← hξ_eq, norm_extendPunctured]
    have hterm : ∀ h : H, ‖CStarAlgebra.quasiRegularCLM G H (h : G) ξ - ξ‖ =
        ‖puncturedQuasiRegularRep G H h η - η‖ := fun h ↦ by
      rw [← hξ_eq, ← extendPunctured_puncturedQuasiRegularRep, norm_extendPunctured]
    simpa [hnorm, hterm] using hbound η
  · let ξ := extendPunctured H η
    have hξ0 : ⟪PaperLib.ell2Basis (G ⧸ H) ((1 : G) : G ⧸ H), ξ⟫_ℂ = 0 := by
      rw [PaperLib.inner_ell2Basis_left]
      exact extendPunctured_apply_base H η
    have hnorm : ‖ξ‖ = ‖η‖ := norm_extendPunctured H η
    have hterm : ∀ h : H, ‖CStarAlgebra.quasiRegularCLM G H (h : G) ξ - ξ‖ =
        ‖puncturedQuasiRegularRep G H h η - η‖ := fun h ↦ by
      rw [← extendPunctured_puncturedQuasiRegularRep, norm_extendPunctured]
    simpa [hnorm, hterm] using hbound ξ hξ0

/-- Every subgroup $H \le G$ with quasi-regular spectral gap has infinite index $[G : H] = \infty$,
i.e., `Infinite (G ⧸ H)`. -/
theorem HasQuasiRegularSpectralGap.infinite_quotient {G : Type u} [Group G] {H : Subgroup G}
    (hH : HasQuasiRegularSpectralGap G H) : Infinite (G ⧸ H) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have hfinP : Finite (PuncturedCoset G H) :=
    Finite.of_equiv _ (PuncturedCoset.equivSubtype G H).symm
  obtain ⟨x₀⟩ := PuncturedCoset.nonempty_iff.mpr hH.ne_top
  let v : lp (fun _ : PuncturedCoset G H ↦ ℂ) 2 :=
    ⟨fun _ ↦ 1, (memℓp_gen_iff (by norm_num)).mpr Summable.of_finite⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun f : lp _ 2 ↦ f x₀) h0)
  have hv_inv : v ∈ (puncturedQuasiRegularRep G H).invariants := fun _ ↦ by
    ext _
    rfl
  exact hH.not_hasAlmostInvariantVectors
    (ContRepresentation.hasAlmostInvariantVectors_of_invariant hv_ne hv_inv)

end PuncturedCoset

end Subgroup

/-! ### Compact-Operator Containment and Minimal Nonzero Ideal in $C^*_{\lambda_{G/H}}(G)$ -/

namespace CStarAlgebra

section CompactContainment

private lemma norm_le_of_selfAdjoint_quadratic_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : star T = T) {W : Set E}
    (hW_add : ∀ {x y}, x ∈ W → y ∈ W → x + y ∈ W)
    (hW_sub : ∀ {x y}, x ∈ W → y ∈ W → x - y ∈ W)
    (hW_smul : ∀ (c : ℝ) {x}, x ∈ W → (c : ℂ) • x ∈ W)
    (hT_W : ∀ {x}, x ∈ W → T x ∈ W) {r : ℝ} (hr : 0 ≤ r)
    (hquad : ∀ x ∈ W, 0 ≤ (⟪x, T x⟫_ℂ).re ∧ (⟪x, T x⟫_ℂ).re ≤ r * ‖x‖ ^ 2)
    {η : E} (hη : η ∈ W) : ‖T η‖ ≤ r * ‖η‖ := by
  by_cases hTη : T η = 0
  · rw [hTη, norm_zero]
    exact mul_nonneg hr (norm_nonneg η)
  · have hη_ne : η ≠ 0 := fun h0 ↦ hTη (by simp [h0])
    have hTη_pos : 0 < ‖T η‖ := norm_pos_iff.mpr hTη
    have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
    let u : E := ((‖T η‖⁻¹ : ℝ) : ℂ) • T η
    let v : E := ((‖η‖⁻¹ : ℝ) : ℂ) • η
    have huW : u ∈ W := hW_smul _ (hT_W hη)
    have hvW : v ∈ W := hW_smul _ hη
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hTη_pos.le),
        inv_mul_cancel₀ hTη_pos.ne']
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le),
        inv_mul_cancel₀ hη_pos.ne']
    have hvu : ⟪v, T u⟫_ℂ = star ⟪u, T v⟫_ℂ := by
      calc ⟪v, T u⟫_ℂ = ⟪(star T) v, u⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪T v, u⟫_ℂ := by rw [hT]
        _ = star ⟪u, T v⟫_ℂ := (inner_conj_symm _ _).symm
    have hpol : 4 * (⟪u, T v⟫_ℂ).re =
        (⟪u + v, T (u + v)⟫_ℂ).re - (⟪u - v, T (u - v)⟫_ℂ).re := by
      have hexp : ⟪u + v, T (u + v)⟫_ℂ - ⟪u - v, T (u - v)⟫_ℂ =
          2 * ⟪u, T v⟫_ℂ + 2 * star ⟪u, T v⟫_ℂ := by
        rw [← hvu]
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        ring
      have hre := congrArg Complex.re hexp
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, RCLike.star_def, Complex.conj_re] at hre
      linarith
    have huTv_re : (⟪u, T v⟫_ℂ).re = ‖T η‖ / ‖η‖ := by
      have huTv : ⟪u, T v⟫_ℂ = (((‖T η‖ / ‖η‖ : ℝ)) : ℂ) := by
        simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [inner_self_eq_norm_sq_to_K]
        simp only [RCLike.ofReal_eq_complex_ofReal]
        norm_cast
        field_simp [hTη_pos.ne', hη_pos.ne']
      simpa using congrArg Complex.re huTv
    have h_add_le : (⟪u + v, T (u + v)⟫_ℂ).re ≤ 4 * r := by
      have h1 := (hquad (u + v) (hW_add huW hvW)).2
      have h2 : ‖u + v‖ ≤ 2 := by
        calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
          _ = 2 := by rw [hu_norm, hv_norm]; norm_num
      have h3 : ‖u + v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (u + v)]
      nlinarith
    have h_sub_nonneg : 0 ≤ (⟪u - v, T (u - v)⟫_ℂ).re := (hquad (u - v) (hW_sub huW hvW)).1
    have hdiv : ‖T η‖ / ‖η‖ ≤ r := by linarith
    exact (div_le_iff₀ hη_pos).mp hdiv

private lemma baseRankOne_mem_quasiRegularSubalgebra {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H) :
    InnerProductSpace.rankOne ℂ (PaperLib.ell2Basis (G ⧸ H) ((1 : G) : G ⧸ H))
      (PaperLib.ell2Basis (G ⧸ H) ((1 : G) : G ⧸ H)) ∈ quasiRegularSubalgebra G H := by
  classical
  let q₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  let e₀ : lp (fun _ : G ⧸ H ↦ ℂ) 2 := PaperLib.ell2Basis (G ⧸ H) q₁
  let P₀ : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  obtain ⟨F₀, c, hc, hgap₀⟩ :=
    (Subgroup.hasQuasiRegularSpectralGap_iff_exists_finset_orthogonal.mp hH).2
  let F : Finset H := insert 1 F₀
  have hF_pos : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.insert_nonempty 1 F₀).card_pos
  have hF_ne_C : (F.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.insert_nonempty 1 F₀).card_ne_zero
  have hgap : ∀ η : lp (fun _ : G ⧸ H ↦ ℂ) 2, ⟪e₀, η⟫_ℂ = 0 →
      c * ‖η‖ ^ 2 ≤ ∑ h ∈ F, ‖quasiRegularCLM G H (h : G) η - η‖ ^ 2 := fun η hη ↦
    (hgap₀ η hη).trans <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 1 F₀)
      fun _ _ _ ↦ sq_nonneg _
  let A : H → (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    fun h ↦ (2⁻¹ : ℂ) • (1 + quasiRegularCLM G H (h : G))
  let T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 :=
    ((F.card : ℂ)⁻¹) • ∑ h ∈ F, star (A h) * A h
  have hU_mem : ∀ h : H, quasiRegularCLM G H (h : G) ∈ quasiRegularSubalgebra G H := fun h ↦
    coe_quasiRegular H (h : G) ▸ (quasiRegular G H (h : G)).2
  have hA_mem : ∀ h : H, A h ∈ quasiRegularSubalgebra G H := fun h ↦
    (quasiRegularSubalgebra G H).smul_mem (add_mem (one_mem _) (hU_mem h)) _
  have hT_mem : T ∈ quasiRegularSubalgebra G H :=
    (quasiRegularSubalgebra G H).smul_mem
      (sum_mem fun h _ ↦ mul_mem (star_mem (hA_mem h)) (hA_mem h)) _
  have hT_sa : star T = T := by
    have hcard_star : star ((F.card : ℂ)⁻¹) = (F.card : ℂ)⁻¹ := by simp
    simp only [T, star_smul, hcard_star, star_sum, star_mul, star_star]
  have hU_e₀ : ∀ h : H, quasiRegularCLM G H (h : G) e₀ = e₀ := fun h ↦ by
    have h1 : (h : G) • q₁ = q₁ := by
      change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
      exact h.2
    rw [show e₀ = PaperLib.ell2Basis (G ⧸ H) q₁ from rfl, quasiRegularCLM_ell2Basis, h1]
  have hA_e₀ : ∀ h : H, A h e₀ = e₀ := fun h ↦ by
    change ((2⁻¹ : ℂ) • (1 + quasiRegularCLM G H (h : G))) e₀ = e₀
    rw [smul_apply, add_apply, one_apply_eq_self, hU_e₀ h, ← two_smul ℂ e₀, smul_smul]
    norm_num
  have hstarA_e₀ : ∀ h : H, (star (A h)) e₀ = e₀ := fun h ↦ by
    have hstar : star (A h) = A h⁻¹ := by
      have hhalf : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
      change star ((2⁻¹ : ℂ) • (1 + quasiRegularCLM G H (h : G))) =
        (2⁻¹ : ℂ) • (1 + quasiRegularCLM G H ((h⁻¹ : H) : G))
      rw [star_smul, hhalf, star_add, star_one, star_quasiRegularCLM, Subgroup.coe_inv]
    rw [hstar, hA_e₀]
  have hT_e₀ : T e₀ = e₀ := by
    change (((F.card : ℂ)⁻¹) • ∑ h ∈ F, star (A h) * A h) e₀ = e₀
    rw [smul_apply, sum_apply]
    have hterm : ∀ h ∈ F, (star (A h) * A h) e₀ = e₀ := fun h _ ↦ by
      rw [mul_apply_eq_comp, hA_e₀, hstarA_e₀]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hF_ne_C, one_smul]
  let W : Set (lp (fun _ : G ⧸ H ↦ ℂ) 2) := {η | ⟪e₀, η⟫_ℂ = 0}
  have hT_W : ∀ {η}, η ∈ W → T η ∈ W := fun {η} hη ↦ by
    change ⟪e₀, T η⟫_ℂ = 0
    calc ⟪e₀, T η⟫_ℂ = ⟪(star T) e₀, η⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪e₀, η⟫_ℂ := by rw [hT_sa, hT_e₀]
      _ = 0 := hη
  let r : ℝ := max 0 (1 - c / (4 * F.card))
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt_iff.mpr ⟨zero_lt_one, sub_lt_self 1 (by positivity)⟩
  have hquad : ∀ η ∈ W, 0 ≤ (⟪η, T η⟫_ℂ).re ∧ (⟪η, T η⟫_ℂ).re ≤ r * ‖η‖ ^ 2 := by
    intro η hη
    have hre_term : ∀ h : H, (⟪η, (star (A h) * A h) η⟫_ℂ).re = ‖A h η‖ ^ 2 := fun h ↦ by
      have h_adj : ⟪η, (star (A h) * A h) η⟫_ℂ = ⟪A h η, A h η⟫_ℂ := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      rw [h_adj, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hre_T : (⟪η, T η⟫_ℂ).re = (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖A h η‖ ^ 2 := by
      change (⟪η, (((F.card : ℂ)⁻¹) • ∑ h ∈ F, star (A h) * A h) η⟫_ℂ).re = _
      rw [smul_apply, sum_apply, inner_smul_right, inner_sum]
      have hcast : ((F.card : ℂ)⁻¹) = (((F.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun h _ ↦ hre_term h
    have hnorm_U : ∀ h : H, ‖quasiRegularCLM G H (h : G) η‖ = ‖η‖ := fun h ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [quasiRegularCLM_apply]
      exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
        ((MulAction.toPerm (h : G)⁻¹).tsum_eq fun x ↦ ‖η x‖ ^ (2 : ENNReal).toReal)
    have hnorm_A : ∀ h : H, ‖A h η‖ ^ 2 =
        ‖η‖ ^ 2 - (1 / 4 : ℝ) * ‖quasiRegularCLM G H (h : G) η - η‖ ^ 2 := fun h ↦ by
      let u := quasiRegularCLM G H (h : G) η
      have hAh : A h η = (2⁻¹ : ℂ) • (u + η) := by
        change ((2⁻¹ : ℂ) • (1 + quasiRegularCLM G H (h : G))) η = (2⁻¹ : ℂ) • (u + η)
        rw [smul_apply, add_apply, one_apply_eq_self, add_comm]
      have hAh_sq : ‖A h η‖ ^ 2 = (1 / 4 : ℝ) * ‖u + η‖ ^ 2 := by
        have hAh_norm : ‖A h η‖ = (2 : ℝ)⁻¹ * ‖u + η‖ := by
          rw [hAh, norm_smul]
          norm_num
        rw [hAh_norm]
        ring
      have hpara := parallelogram_law_with_norm ℝ u η
      have hu : ‖u‖ = ‖η‖ := hnorm_U h
      rw [hu] at hpara
      change ‖A h η‖ ^ 2 = ‖η‖ ^ 2 - (1 / 4 : ℝ) * ‖u - η‖ ^ 2
      rw [hAh_sq]
      linarith [hpara]
    have hsum_A : ∑ h ∈ F, ‖A h η‖ ^ 2 =
        (F.card : ℝ) * ‖η‖ ^ 2 -
          (1 / 4 : ℝ) * ∑ h ∈ F, ‖quasiRegularCLM G H (h : G) η - η‖ ^ 2 := by
      calc ∑ h ∈ F, ‖A h η‖ ^ 2
          = ∑ h ∈ F, (‖η‖ ^ 2 - (1 / 4 : ℝ) * ‖quasiRegularCLM G H (h : G) η - η‖ ^ 2) :=
            Finset.sum_congr rfl fun h _ ↦ hnorm_A h
        _ = (∑ _ ∈ F, ‖η‖ ^ 2) -
            (1 / 4 : ℝ) * ∑ h ∈ F, ‖quasiRegularCLM G H (h : G) η - η‖ ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (F.card : ℝ) * ‖η‖ ^ 2 -
            (1 / 4 : ℝ) * ∑ h ∈ F, ‖quasiRegularCLM G H (h : G) η - η‖ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    constructor
    · rw [hre_T]
      exact mul_nonneg (inv_nonneg.mpr hF_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · rw [hre_T, hsum_A]
      have hgap_η := hgap η hη
      have hle1 : (F.card : ℝ)⁻¹ * ((F.card : ℝ) * ‖η‖ ^ 2 -
            (1 / 4 : ℝ) * ∑ h ∈ F, ‖quasiRegularCLM G H (h : G) η - η‖ ^ 2) ≤
          (1 - c / (4 * F.card)) * ‖η‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hgap_η (by positivity : 0 ≤ (F.card : ℝ)⁻¹ / 4)
        field_simp [hF_pos.ne'] at hmul ⊢
        linarith
      exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖η‖))
  have hT_contr : ∀ η ∈ W, ‖T η‖ ≤ r * ‖η‖ := fun η hη ↦
    norm_le_of_selfAdjoint_quadratic_bounds hT_sa
      (fun {x y} hx hy ↦ by
        change ⟪e₀, x + y⟫_ℂ = 0
        rw [inner_add_right, show ⟪e₀, x⟫_ℂ = 0 from hx, show ⟪e₀, y⟫_ℂ = 0 from hy, add_zero])
      (fun {x y} hx hy ↦ by
        change ⟪e₀, x - y⟫_ℂ = 0
        rw [inner_sub_right, show ⟪e₀, x⟫_ℂ = 0 from hx, show ⟪e₀, y⟫_ℂ = 0 from hy, sub_zero])
      (fun a {x} hx ↦ by
        change ⟪e₀, (a : ℂ) • x⟫_ℂ = 0
        rw [inner_smul_right, show ⟪e₀, x⟫_ℂ = 0 from hx, mul_zero])
      hT_W hr0 hquad hη
  have hpow_e₀ : ∀ k : ℕ, (T ^ k) e₀ = e₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hT_e₀]
  have hpow_W : ∀ (k : ℕ) {η : lp (fun _ : G ⧸ H ↦ ℂ) 2},
      η ∈ W → (T ^ k) η ∈ W ∧ ‖(T ^ k) η‖ ≤ r ^ k * ‖η‖ := by
    intro k
    induction k with
    | zero =>
      intro η hη
      exact ⟨hη, by simp⟩
    | succ k ih =>
      intro η hη
      obtain ⟨hkW, hk_norm⟩ := ih hη
      rw [pow_succ', mul_apply_eq_comp]
      refine ⟨hT_W hkW, ?_⟩
      calc ‖T ((T ^ k) η)‖ ≤ r * ‖(T ^ k) η‖ := hT_contr _ hkW
        _ ≤ r * (r ^ k * ‖η‖) := mul_le_mul_of_nonneg_left hk_norm hr0
        _ = r ^ (k + 1) * ‖η‖ := by ring
  have hnorm_pow : ∀ k : ℕ, ‖T ^ k - P₀‖ ≤ r ^ k := fun k ↦ by
    have hrk : 0 ≤ r ^ k := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hrk fun ξ ↦ ?_
    let η := ξ - P₀ ξ
    have he₀_norm : ‖e₀‖ = 1 := PaperLib.norm_ell2Basis _
    have h_inner_e₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he₀_norm]
      norm_num
    have hηW : η ∈ W := by
      change ⟪e₀, ξ - P₀ ξ⟫_ℂ = 0
      rw [show P₀ ξ = ⟪e₀, ξ⟫_ℂ • e₀ from InnerProductSpace.rankOne_apply e₀ e₀ ξ,
        inner_sub_right, inner_smul_right, h_inner_e₀, mul_one, sub_self]
    have hP₀_η : P₀ η = 0 := by
      rw [show P₀ η = ⟪e₀, η⟫_ℂ • e₀ from InnerProductSpace.rankOne_apply e₀ e₀ η,
        show ⟪e₀, η⟫_ℂ = 0 from hηW, zero_smul]
    have hdiff_P₀ : (T ^ k - P₀) (P₀ ξ) = 0 := by
      rw [show P₀ ξ = ⟪e₀, ξ⟫_ℂ • e₀ from InnerProductSpace.rankOne_apply e₀ e₀ ξ,
        sub_apply, map_smul, map_smul, hpow_e₀ k,
        show P₀ e₀ = ⟪e₀, e₀⟫_ℂ • e₀ from InnerProductSpace.rankOne_apply e₀ e₀ e₀,
        h_inner_e₀, one_smul, sub_self]
    have hξ_split : (T ^ k - P₀) ξ = (T ^ k) η := by
      have hdecomp : ξ = P₀ ξ + η := (add_sub_cancel (P₀ ξ) ξ).symm
      calc (T ^ k - P₀) ξ = (T ^ k - P₀) (P₀ ξ) + (T ^ k - P₀) η := by
            conv_lhs => rw [hdecomp]
            exact map_add _ _ _
        _ = (T ^ k) η := by
            rw [hdiff_P₀, zero_add, sub_apply, hP₀_η, sub_zero]
    have horth : ⟪P₀ ξ, η⟫_ℂ = 0 := by
      rw [show P₀ ξ = ⟪e₀, ξ⟫_ℂ • e₀ from InnerProductSpace.rankOne_apply e₀ e₀ ξ,
        inner_smul_left, show ⟪e₀, η⟫_ℂ = 0 from hηW, mul_zero]
    have hη_le : ‖η‖ ≤ ‖ξ‖ := by
      have hpyth : ‖P₀ ξ + η‖ ^ 2 = ‖P₀ ξ‖ ^ 2 + ‖η‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ) (P₀ ξ) η, horth]
        simp [sq]
      rw [add_sub_cancel] at hpyth
      nlinarith [sq_nonneg ‖P₀ ξ‖, norm_nonneg η, norm_nonneg ξ]
    rw [hξ_split]
    exact (hpow_W k hηW).2.trans (mul_le_mul_of_nonneg_left hη_le hrk)
  have htend : Tendsto (fun k : ℕ ↦ T ^ k) atTop (𝓝 P₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _) hnorm_pow
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  exact (instIsClosedQuasiRegularSubalgebra G H).mem_of_tendsto htend
    (Filter.Eventually.of_forall fun k ↦ pow_mem hT_mem k)

private lemma rankOne_ell2Basis_mem_quasiRegularSubalgebra
    {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H) (x y : G ⧸ H) :
    InnerProductSpace.rankOne ℂ (PaperLib.ell2Basis (G ⧸ H) x) (PaperLib.ell2Basis (G ⧸ H) y) ∈
      quasiRegularSubalgebra G H := by
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
  let q₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  let e₀ := PaperLib.ell2Basis (G ⧸ H) q₁
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  have hP₀ : P₀ ∈ quasiRegularSubalgebra G H := baseRankOne_mem_quasiRegularSubalgebra hH
  have hg₁ : quasiRegularCLM G H g₁ ∈ quasiRegularSubalgebra G H :=
    coe_quasiRegular H g₁ ▸ (quasiRegular G H g₁).2
  have hg₂ : star (quasiRegularCLM G H g₂) ∈ quasiRegularSubalgebra G H :=
    star_mem (coe_quasiRegular H g₂ ▸ (quasiRegular G H g₂).2)
  have hfac : InnerProductSpace.rankOne ℂ (PaperLib.ell2Basis (G ⧸ H) (g₁ : G ⧸ H))
        (PaperLib.ell2Basis (G ⧸ H) (g₂ : G ⧸ H)) =
      quasiRegularCLM G H g₁ * P₀ * star (quasiRegularCLM G H g₂) := by
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have hg₁_one : g₁ • q₁ = (g₁ : G ⧸ H) := by
      change ((g₁ * 1 : G) : G ⧸ H) = (g₁ : G ⧸ H)
      rw [mul_one]
    have hg₂_one : (g₂⁻¹)⁻¹ • q₁ = (g₂ : G ⧸ H) := by
      rw [inv_inv]
      change ((g₂ * 1 : G) : G ⧸ H) = (g₂ : G ⧸ H)
      rw [mul_one]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, star_quasiRegularCLM,
      show P₀ (quasiRegularCLM G H g₂⁻¹ ξ) = ⟪e₀, quasiRegularCLM G H g₂⁻¹ ξ⟫_ℂ • e₀ from
        InnerProductSpace.rankOne_apply _ _ _,
      map_smul, show e₀ = PaperLib.ell2Basis (G ⧸ H) q₁ from rfl,
      PaperLib.inner_ell2Basis_left, quasiRegularCLM_apply, hg₂_one,
      quasiRegularCLM_ell2Basis, hg₁_one, InnerProductSpace.rankOne_apply,
      PaperLib.inner_ell2Basis_left]
  rw [hfac]
  exact mul_mem (mul_mem hg₁ hP₀) hg₂

private lemma hasSum_ell2Basis {α : Type*} (u : lp (fun _ : α ↦ ℂ) 2) :
    HasSum (fun x : α ↦ (u x) • PaperLib.ell2Basis α x) u := by
  classical
  have hsingle : (fun x : α ↦ (u x) • PaperLib.ell2Basis α x) =
      fun x : α ↦ lp.single 2 x (u x) := by
    ext x y
    by_cases hy : y = x
    · subst hy; simp [PaperLib.ell2Basis_apply_self]
    · simp [PaperLib.ell2Basis_apply_of_ne hy, Pi.single_eq_of_ne hy]
  rw [hsingle]
  exact lp.hasSum_single (by norm_num) u

private lemma rankOne_mem_quasiRegularSubalgebra
    {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H)
    (u v : lp (fun _ : G ⧸ H ↦ ℂ) 2) :
    InnerProductSpace.rankOne ℂ u v ∈ quasiRegularSubalgebra G H := by
  have hclosed := instIsClosedQuasiRegularSubalgebra G H
  have hfirst : ∀ y : G ⧸ H,
      InnerProductSpace.rankOne ℂ u (PaperLib.ell2Basis (G ⧸ H) y) ∈
        quasiRegularSubalgebra G H := fun y ↦ by
    let ey := PaperLib.ell2Basis (G ⧸ H) y
    have htend : Tendsto
        (fun s : Finset (G ⧸ H) ↦
          InnerProductSpace.rankOne ℂ (∑ x ∈ s, (u x) • PaperLib.ell2Basis (G ⧸ H) x) ey)
        atTop (𝓝 (InnerProductSpace.rankOne ℂ u ey)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ s : Finset (G ⧸ H),
          ‖InnerProductSpace.rankOne ℂ (∑ x ∈ s, (u x) • PaperLib.ell2Basis (G ⧸ H) x) ey -
              InnerProductSpace.rankOne ℂ u ey‖ ≤
            (‖InnerProductSpace.rankOne ℂ (E := lp (fun _ : G ⧸ H ↦ ℂ) 2)
                (F := lp (fun _ : G ⧸ H ↦ ℂ) 2)‖ * ‖ey‖) *
              ‖(∑ x ∈ s, (u x) • PaperLib.ell2Basis (G ⧸ H) x) - u‖ := fun s ↦ by
        let d := (∑ x ∈ s, (u x) • PaperLib.ell2Basis (G ⧸ H) x) - u
        have hsub_eq : InnerProductSpace.rankOne ℂ
              (∑ x ∈ s, (u x) • PaperLib.ell2Basis (G ⧸ H) x) ey -
            InnerProductSpace.rankOne ℂ u ey = InnerProductSpace.rankOne ℂ d ey := by
          rw [← sub_apply, ← map_sub]
        rw [hsub_eq]
        calc ‖InnerProductSpace.rankOne ℂ d ey‖
            ≤ ‖InnerProductSpace.rankOne ℂ (F := lp (fun _ : G ⧸ H ↦ ℂ) 2) d‖ * ‖ey‖ :=
              (InnerProductSpace.rankOne ℂ d).le_opNorm ey
          _ ≤ (‖InnerProductSpace.rankOne ℂ (E := lp (fun _ : G ⧸ H ↦ ℂ) 2)
                (F := lp (fun _ : G ⧸ H ↦ ℂ) 2)‖ * ‖d‖) * ‖ey‖ :=
              mul_le_mul_of_nonneg_right ((InnerProductSpace.rankOne ℂ).le_opNorm d)
                (norm_nonneg ey)
          _ = (‖InnerProductSpace.rankOne ℂ (E := lp (fun _ : G ⧸ H ↦ ℂ) 2)
                (F := lp (fun _ : G ⧸ H ↦ ℂ) 2)‖ * ‖ey‖) * ‖d‖ := by ring
      have hzero : Tendsto
          (fun s : Finset (G ⧸ H) ↦
            (‖InnerProductSpace.rankOne ℂ (E := lp (fun _ : G ⧸ H ↦ ℂ) 2)
                (F := lp (fun _ : G ⧸ H ↦ ℂ) 2)‖ * ‖ey‖) *
              ‖(∑ x ∈ s, (u x) • PaperLib.ell2Basis (G ⧸ H) x) - u‖)
          atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp (hasSum_ell2Basis u)).const_mul
            (‖InnerProductSpace.rankOne ℂ (E := lp (fun _ : G ⧸ H ↦ ℂ) 2)
              (F := lp (fun _ : G ⧸ H ↦ ℂ) 2)‖ * ‖ey‖)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero
    refine hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun s ↦ ?_)
    have hsum_eq : InnerProductSpace.rankOne ℂ
          (∑ x ∈ s, (u x) • PaperLib.ell2Basis (G ⧸ H) x) ey =
        ∑ x ∈ s, (u x) • InnerProductSpace.rankOne ℂ (PaperLib.ell2Basis (G ⧸ H) x) ey := by
      simp [map_sum, map_smul]
    rw [hsum_eq]
    exact sum_mem fun x _ ↦ (quasiRegularSubalgebra G H).smul_mem
      (rankOne_ell2Basis_mem_quasiRegularSubalgebra hH x y) _
  have hcont₂ : Continuous (fun w : lp (fun _ : G ⧸ H ↦ ℂ) 2 ↦
      InnerProductSpace.rankOne ℂ u w) :=
    (InnerProductSpace.rankOne ℂ u).continuous
  have htend₂ : Tendsto
      (fun s : Finset (G ⧸ H) ↦
        InnerProductSpace.rankOne ℂ u (∑ y ∈ s, (v y) • PaperLib.ell2Basis (G ⧸ H) y))
      atTop (𝓝 (InnerProductSpace.rankOne ℂ u v)) :=
    (hcont₂.tendsto v).comp (hasSum_ell2Basis v)
  refine hclosed.mem_of_tendsto htend₂ (Filter.Eventually.of_forall fun s ↦ ?_)
  have hsum_eq₂ : InnerProductSpace.rankOne ℂ u
        (∑ y ∈ s, (v y) • PaperLib.ell2Basis (G ⧸ H) y) =
      ∑ y ∈ s, star (v y) • InnerProductSpace.rankOne ℂ u (PaperLib.ell2Basis (G ⧸ H) y) := by
    simp [map_sum]
  rw [hsum_eq₂]
  exact sum_mem fun y _ ↦ (quasiRegularSubalgebra G H).smul_mem (hfirst y) _

private lemma hasFiniteRange_mem_quasiRegularSubalgebra
    {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H)
    {R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2}
    (hR : (R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2).HasFiniteRange) :
    R ∈ quasiRegularSubalgebra G H := by
  let W : Submodule ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    LinearMap.range (R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)
  have : FiniteDimensional ℂ W := .of_fg hR
  let b := stdOrthonormalBasis ℂ W
  have hsum : R = ∑ i, InnerProductSpace.rankOne ℂ (b i : lp (fun _ : G ⧸ H ↦ ℂ) 2)
      (ContinuousLinearMap.adjoint R (b i : lp (fun _ : G ⧸ H ↦ ℂ) 2)) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hval := congrArg Subtype.val (b.sum_repr ⟨R x, ⟨x, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
      OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] at hval
    rw [← hval, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hsum]
  exact sum_mem fun i _ ↦ rankOne_mem_quasiRegularSubalgebra hH _ _

/-- **Bekka--Kalantar compact-operator containment theorem**: if a subgroup $H \le G$ has
quasi-regular spectral gap (`Subgroup.HasQuasiRegularSpectralGap G H`), then every compact operator
on $\ell^2(G/H, \mathbb{C})$ belongs to `quasiRegularSubalgebra G H`. -/
theorem compactTwoSidedIdeal_subset_quasiRegularSubalgebra {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H) :
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :
        Set (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)) ⊆
      quasiRegularSubalgebra G H := by
  rw [ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
  exact closure_minimal (fun _ hR ↦ hasFiniteRange_mem_quasiRegularSubalgebra hH hR)
    (instIsClosedQuasiRegularSubalgebra G H)

/-- Closed two-sided ideal $C^*_{\lambda_{G/H}}(G) \cap \mathcal{K}(\ell^2(G/H, \mathbb{C}))$ of
compact operators inside the quasi-regular group $C^*$-algebra `QuasiRegularCStar G H`. -/
def quasiRegularCompactIdeal (G : Type u) [Group G] (H : Subgroup G) :
    TwoSidedIdeal (QuasiRegularCStar G H) :=
  (ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2)).comap
    (quasiRegularSubalgebra G H).subtype

theorem quasiRegularCompactIdeal_def (G : Type u) [Group G] (H : Subgroup G) :
    quasiRegularCompactIdeal G H =
      (ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2)).comap
        (quasiRegularSubalgebra G H).subtype := by
  rfl

@[simp, grind =]
theorem mem_quasiRegularCompactIdeal_iff {G : Type u} [Group G] {H : Subgroup G}
    {T : QuasiRegularCStar G H} :
    T ∈ quasiRegularCompactIdeal G H ↔
      (T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) ∈
        ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) := by
  rfl

/-- `quasiRegularCompactIdeal G H` is norm-closed in `QuasiRegularCStar G H` for every group $G$
and subgroup $H \le G$. -/
instance instIsClosedQuasiRegularCompactIdeal (G : Type u) [Group G] (H : Subgroup G) :
    IsClosed (quasiRegularCompactIdeal G H : Set (QuasiRegularCStar G H)) :=
  ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal.preimage continuous_subtype_val

/-- Under `Subgroup.HasQuasiRegularSpectralGap G H`, the image of `quasiRegularCompactIdeal G H`
in $\mathcal{B}(\ell^2(G/H, \mathbb{C}))$ equals the full compact operator ideal
$\mathcal{K}(\ell^2(G/H, \mathbb{C}))$. -/
theorem image_coe_quasiRegularCompactIdeal {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H) :
    ((↑) : QuasiRegularCStar G H →
        lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) ''
      (quasiRegularCompactIdeal G H : Set (QuasiRegularCStar G H)) =
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) : Set _) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨T, hT, rfl⟩
    exact mem_quasiRegularCompactIdeal_iff.mp hT
  · intro K hK
    exact ⟨⟨K, compactTwoSidedIdeal_subset_quasiRegularSubalgebra hH hK⟩,
      mem_quasiRegularCompactIdeal_iff.mpr hK, rfl⟩

private lemma hasFiniteRange_rankOne_lp {α : Type*} (u v : lp (fun _ : α ↦ ℂ) 2) :
    ((InnerProductSpace.rankOne ℂ u v :
        lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) :
      lp (fun _ : α ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : α ↦ ℂ) 2).HasFiniteRange := by
  have hfactor : ((InnerProductSpace.rankOne ℂ u v :
        lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) :
      lp (fun _ : α ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : α ↦ ℂ) 2) =
      (ContinuousLinearMap.toSpanSingleton ℂ u).toLinearMap ∘ₗ
        (innerSL ℂ v).toLinearMap := rfl
  rw [hfactor]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

/-- Under `Subgroup.HasQuasiRegularSpectralGap G H`, `quasiRegularCompactIdeal G H` is nonzero. -/
theorem quasiRegularCompactIdeal_ne_bot {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H) :
    quasiRegularCompactIdeal G H ≠ ⊥ := by
  intro hbot
  let q₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  let e₀ := PaperLib.ell2Basis (G ⧸ H) q₁
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  have hP₀_qr : P₀ ∈ quasiRegularSubalgebra G H := baseRankOne_mem_quasiRegularSubalgebra hH
  have hP₀_comp : P₀ ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
      (hasFiniteRange_rankOne_lp e₀ e₀).isCompactOperator
  have hmem : (⟨P₀, hP₀_qr⟩ : QuasiRegularCStar G H) ∈ quasiRegularCompactIdeal G H :=
    mem_quasiRegularCompactIdeal_iff.mpr hP₀_comp
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  have hP₀_zero : P₀ = 0 := congrArg Subtype.val hmem
  have he₀_ne := PaperLib.ell2Basis_ne_zero (G := G ⧸ H) q₁
  exact InnerProductSpace.rankOne_ne_zero he₀_ne he₀_ne hP₀_zero

/-- Under `Subgroup.HasQuasiRegularSpectralGap G H`, `quasiRegularCompactIdeal G H` is a proper
ideal of `QuasiRegularCStar G H`. -/
theorem quasiRegularCompactIdeal_ne_top {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H) :
    quasiRegularCompactIdeal G H ≠ ⊤ := by
  intro htop
  have hone : (1 : QuasiRegularCStar G H) ∈ quasiRegularCompactIdeal G H := by
    rw [htop]
    exact TwoSidedIdeal.mem_top _
  have hfd : FiniteDimensional ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff.mp
      (mem_quasiRegularCompactIdeal_iff.mp hone)
  have horth : Orthonormal ℂ (PaperLib.ell2Basis (G ⧸ H)) :=
    ⟨fun x ↦ PaperLib.norm_ell2Basis x, fun {x y} hxy ↦ PaperLib.inner_ell2Basis_of_ne hxy.symm⟩
  have hfin : Finite (G ⧸ H) := horth.linearIndependent.finite
  exact not_finite_iff_infinite.mpr hH.infinite_quotient hfin

/-- Under `Subgroup.HasQuasiRegularSpectralGap G H`, `quasiRegularCompactIdeal G H` is contained in
every nonzero closed two-sided ideal $J$ of `QuasiRegularCStar G H`, making it the unique minimal
nonzero closed two-sided ideal of $C^*_{\lambda_{G/H}}(G)$. -/
theorem quasiRegularCompactIdeal_le_of_ne_bot {G : Type u} [Group G] {H : Subgroup G}
    (hH : Subgroup.HasQuasiRegularSpectralGap G H)
    {J : TwoSidedIdeal (QuasiRegularCStar G H)}
    [hJ_closed : IsClosed (J : Set (QuasiRegularCStar G H))] (hJ : J ≠ ⊥) :
    quasiRegularCompactIdeal G H ≤ J := by
  obtain ⟨S, hSJ, hS0⟩ : ∃ S ∈ J, S ≠ 0 := by
    by_contra! hall
    exact hJ (eq_bot_iff.mpr fun S hS ↦ (TwoSidedIdeal.mem_bot _).mpr (hall S hS))
  have hS_val :
      (S : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) ≠ 0 :=
    fun hc ↦ hS0 (Subtype.ext hc)
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : lp (fun _ : G ⧸ H ↦ ℂ) 2,
      (S : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) ξ₀ ≠ 0 := by
    by_contra! hall
    exact hS_val (ContinuousLinearMap.ext hall)
  have hrankOne_J : ∀ u v : lp (fun _ : G ⧸ H ↦ ℂ) 2,
      (⟨InnerProductSpace.rankOne ℂ u v, rankOne_mem_quasiRegularSubalgebra hH u v⟩ :
        QuasiRegularCStar G H) ∈ J := fun u v ↦ by
    let w₀ := (S : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) ξ₀
    have hR₁_mem : TauCeti.rankOneDivNormSq ℂ u w₀ ∈ quasiRegularSubalgebra G H := by
      rw [TauCeti.rankOneDivNormSq_def]
      exact (quasiRegularSubalgebra G H).smul_mem
        (rankOne_mem_quasiRegularSubalgebra hH _ _) _
    have hR₂_mem : InnerProductSpace.rankOne ℂ ξ₀ v ∈ quasiRegularSubalgebra G H :=
      rankOne_mem_quasiRegularSubalgebra hH ξ₀ v
    have hfac : (⟨TauCeti.rankOneDivNormSq ℂ u w₀, hR₁_mem⟩ : QuasiRegularCStar G H) * S *
          ⟨InnerProductSpace.rankOne ℂ ξ₀ v, hR₂_mem⟩ =
        ⟨InnerProductSpace.rankOne ℂ u v, rankOne_mem_quasiRegularSubalgebra hH u v⟩ := by
      refine Subtype.ext (ContinuousLinearMap.ext fun z ↦ ?_)
      change (TauCeti.rankOneDivNormSq ℂ u w₀ *
          (S : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) *
          InnerProductSpace.rankOne ℂ ξ₀ v) z = InnerProductSpace.rankOne ℂ u v z
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        InnerProductSpace.rankOne_apply, map_smul, map_smul,
        show (S : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) ξ₀ = w₀ from rfl,
        TauCeti.rankOneDivNormSq_apply_self u hξ₀, InnerProductSpace.rankOne_apply]
    rw [← hfac]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hSJ)
  have hfinRange_J : ∀ (R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)
      (hR : (R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2).HasFiniteRange),
      (⟨R, hasFiniteRange_mem_quasiRegularSubalgebra hH hR⟩ : QuasiRegularCStar G H) ∈ J := by
    intro R hR
    let W : Submodule ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
      LinearMap.range (R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)
    have : FiniteDimensional ℂ W := .of_fg hR
    let b := stdOrthonormalBasis ℂ W
    have hsum : (⟨R, hasFiniteRange_mem_quasiRegularSubalgebra hH hR⟩ : QuasiRegularCStar G H) =
        ∑ i, ⟨InnerProductSpace.rankOne ℂ (b i : lp (fun _ : G ⧸ H ↦ ℂ) 2)
          (ContinuousLinearMap.adjoint R (b i : lp (fun _ : G ⧸ H ↦ ℂ) 2)),
          rankOne_mem_quasiRegularSubalgebra hH _ _⟩ := by
      refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
      have hval := congrArg Subtype.val (b.sum_repr ⟨R x, ⟨x, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
        OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] at hval
      change R x = ((quasiRegularSubalgebra G H).subtype (∑ i, _)) x
      rw [map_sum, ← hval, sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [StarSubalgebra.coe_subtype, InnerProductSpace.rankOne_apply,
          ContinuousLinearMap.adjoint_inner_left]
    rw [hsum]
    exact sum_mem fun i _ ↦ hrankOne_J _ _
  intro K hK
  have hK_comp :
      IsCompactOperator (K : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp (mem_quasiRegularCompactIdeal_iff.mp hK)
  have hex : ∀ n : ℕ,
      ∃ R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2,
        (R : lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2).HasFiniteRange ∧
        ‖(K : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) - R‖ ≤
          1 / (n + 1 : ℝ) := fun n ↦
    ContinuousLinearMap.exists_hasFiniteRange_norm_sub_le hK_comp (by positivity)
  choose R hR_fin hR_norm using hex
  let rSeq : ℕ → QuasiRegularCStar G H := fun n ↦
    ⟨R n, hasFiniteRange_mem_quasiRegularSubalgebra hH (hR_fin n)⟩
  have htend : Tendsto rSeq atTop (𝓝 K) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n : ℕ, ‖rSeq n - K‖ ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
      rw [norm_sub_rev]
      exact hR_norm n
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact hJ_closed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun n ↦ hfinRange_J _ (hR_fin n))

end CompactContainment

end CStarAlgebra

/-! ### Free-Subgroup Criterion and Normalizer Obstructions -/

namespace Subgroup

section FreeSubgroupAndNormalizer

private def startsWithA (w : FreeGroup (Fin 2)) : Prop :=
  w.toWord.head? = some (0, true) ∨ w.toWord.head? = some (0, false)

private lemma mul_gen0_mem_startsWithA {w : FreeGroup (Fin 2)} (hw : ¬ startsWithA w) :
    startsWithA (FreeGroup.of 0 * w) := by
  have hnot : w.toWord.head? ≠ some (0, false) := fun h ↦ hw (Or.inr h)
  have hmk : FreeGroup.of (0 : Fin 2) = FreeGroup.mk [(0, true)] := rfl
  left
  rw [hmk, FreeGroup.toWord_mk_mul_eq]
  simp [hnot]

private lemma mul_gen1_head_of_startsWithA {w : FreeGroup (Fin 2)} (hw : startsWithA w) :
    (FreeGroup.of 1 * w).toWord.head? = some (1, true) := by
  have hnot : w.toWord.head? ≠ some (1, false) := by
    rcases hw with h | h <;> rw [h] <;> decide
  have hmk : FreeGroup.of (1 : Fin 2) = FreeGroup.mk [(1, true)] := rfl
  rw [hmk, FreeGroup.toWord_mk_mul_eq]
  simp [hnot]

private lemma mul_gen1_inv_head_of_startsWithA {w : FreeGroup (Fin 2)} (hw : startsWithA w) :
    ((FreeGroup.of 1)⁻¹ * w).toWord.head? = some (1, false) := by
  have hnot : w.toWord.head? ≠ some (1, true) := by
    rcases hw with h | h <;> rw [h] <;> decide
  have hmk : (FreeGroup.of (1 : Fin 2))⁻¹ = FreeGroup.mk [(1, false)] := by
    apply FreeGroup.toWord_injective
    simp [FreeGroup.toWord_inv, FreeGroup.invRev]
  rw [hmk, FreeGroup.toWord_mk_mul_eq]
  simp [hnot]

private lemma norm_sq_le_six_fifths_add_six (u v : ℂ) :
    ‖u‖ ^ 2 ≤ (6 / 5 : ℝ) * ‖v‖ ^ 2 + 6 * ‖u - v‖ ^ 2 := by
  have htri : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
  have hsq : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    calc (‖u‖ - ‖v‖) ^ 2 = |‖u‖ - ‖v‖| ^ 2 := (sq_abs _).symm
      _ ≤ ‖u - v‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (‖u‖ - ‖v‖)]) htri
  nlinarith [sq_nonneg (‖u‖ - (6 / 5 : ℝ) * ‖v‖)]

private lemma indicator_tsum_perm_le {X : Type u} (σ : X ≃ X) {A B : Set X}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : ∀ x ∈ A, σ x ∈ B) {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_sum : Summable f) :
    (∑' x : X, if x ∈ A then f (σ x) else 0) ≤ ∑' y : X, if y ∈ B then f y else 0 := by
  have h_lhs_eq : (∑' x : X, if x ∈ A then f (σ x) else 0) =
      ∑' y : X, if σ.symm y ∈ A then f y else 0 := by
    simpa using (σ.symm.tsum_eq fun x : X ↦ if x ∈ A then f (σ x) else 0).symm
  rw [h_lhs_eq]
  have h1 : Summable (fun y : X ↦ if σ.symm y ∈ A then f y else 0) :=
    Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact hf_nonneg y; exact le_rfl])
      (fun y ↦ by split_ifs <;> [exact le_rfl; exact hf_nonneg y]) hf_sum
  have h2 : Summable (fun y : X ↦ if y ∈ B then f y else 0) :=
    Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact hf_nonneg y; exact le_rfl])
      (fun y ↦ by split_ifs <;> [exact le_rfl; exact hf_nonneg y]) hf_sum
  refine h1.tsum_le_tsum (fun y ↦ ?_) h2
  by_cases hyA : σ.symm y ∈ A
  · have hyB : y ∈ B := by simpa using hAB (σ.symm y) hyA
    simp [hyA, hyB]
  · split_ifs with hyB <;> [exact hf_nonneg y; exact le_rfl]

/-- **Free-subgroup spectral-gap criterion**: if $H \subsetneq G$ is a proper subgroup admitting
an injective homomorphism $\varphi : \mathbb{F}_2 \hookrightarrow H$ whose action on the punctured
coset space $(G/H) \setminus \{1 \cdot H\}$ is free, then `HasQuasiRegularSpectralGap G H` holds. -/
theorem hasQuasiRegularSpectralGap_of_freeGroup_free_orbit {G : Type u} [Group G] {H : Subgroup G}
    (hH : H ≠ ⊤) (φ : FreeGroup (Fin 2) →* H) (hφ : Function.Injective φ)
    (hfree : ∀ (w : FreeGroup (Fin 2)) (x : PuncturedCoset G H), φ w • x = x → w = 1) :
    HasQuasiRegularSpectralGap G H := by
  classical
  rw [hasQuasiRegularSpectralGap_iff_exists_finset]
  refine ⟨hH, ?_⟩
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let S₀ : Finset (FreeGroup (Fin 2)) := {a⁻¹, b⁻¹, b}
  refine ⟨S₀.image φ, (1 / 42 : ℝ), by positivity, fun η ↦ ?_⟩
  let X := PuncturedCoset G H
  let orbRel : Setoid X :=
    { r := fun x y ↦ ∃ w : FreeGroup (Fin 2), φ w • x = y
      iseqv := ⟨fun x ↦ ⟨1, by simp⟩,
        fun ⟨w, hw⟩ ↦ ⟨w⁻¹, by rw [← hw, map_inv, inv_smul_smul]⟩,
        fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₂ * w₁, by rw [map_mul, mul_smul, hw₁, hw₂]⟩⟩ }
  have hex_coord : ∀ x : X,
      ∃ w : FreeGroup (Fin 2), φ w • Quotient.out (s := orbRel) ⟦x⟧ = x := fun x ↦
    Quotient.exact (Quotient.out_eq (s := orbRel) ⟦x⟧)
  let coord : X → FreeGroup (Fin 2) := fun x ↦ Classical.choose (hex_coord x)
  have hcoord_spec : ∀ x : X, φ (coord x) • Quotient.out (s := orbRel) ⟦x⟧ = x := fun x ↦
    Classical.choose_spec (hex_coord x)
  have hcoord_mul : ∀ (g : FreeGroup (Fin 2)) (x : X), coord (φ g • x) = g * coord x := by
    intro g x
    have hquot : (⟦φ g • x⟧ : Quotient orbRel) = ⟦x⟧ :=
      (Quotient.sound (s := orbRel) ⟨g, rfl⟩).symm
    let x₀ : X := Quotient.out (s := orbRel) ⟦x⟧
    have heq : φ (coord (φ g • x)) • x₀ = φ (g * coord x) • x₀ := by
      have h1 := hcoord_spec (φ g • x)
      rw [hquot] at h1
      calc φ (coord (φ g • x)) • x₀ = φ g • x := h1
        _ = φ g • (φ (coord x) • x₀) := by rw [hcoord_spec x]
        _ = φ (g * coord x) • x₀ := by rw [map_mul, mul_smul]
    have hfix : φ ((g * coord x)⁻¹ * coord (φ g • x)) • x₀ = x₀ := by
      rw [map_mul, map_inv, mul_smul, heq, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree _ x₀ hfix)).symm
  let f : X → ℝ := fun x ↦ ‖η x‖ ^ 2
  have hf_nonneg : ∀ x, 0 ≤ f x := fun _ ↦ sq_nonneg _
  have hf_sum : Summable f := by
    simpa [f] using (lp.memℓp η).summable (by norm_num)
  have hnorm_η : ‖η‖ ^ 2 = ∑' x : X, f x := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) η
    simpa [f] using h
  let E : Set X := {x : X | startsWithA (coord x)}
  let W₁t : Set X := {x : X | (coord x).toWord.head? = some (1, true)}
  let W₁f : Set X := {x : X | (coord x).toWord.head? = some (1, false)}
  have hsum_ind : ∀ A : Set X, Summable (fun x : X ↦ if x ∈ A then f x else 0) := fun A ↦
    Summable.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact hf_nonneg x; exact le_rfl])
      (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf_nonneg x]) hf_sum
  let μ : Set X → ℝ := fun A ↦ ∑' x : X, if x ∈ A then f x else 0
  have hμ_part : μ E + μ Eᶜ = ‖η‖ ^ 2 := by
    rw [hnorm_η, ← (hsum_ind E).tsum_add (hsum_ind Eᶜ)]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [hx]
  let D : FreeGroup (Fin 2) → ℝ := fun g ↦
    ‖puncturedQuasiRegularRep G H (φ g⁻¹) η - η‖ ^ 2
  have hD_tsum : ∀ g : FreeGroup (Fin 2),
      D g = ∑' x : X, ‖η x - η (φ g • x)‖ ^ 2 := fun g ↦ by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal)
      (puncturedQuasiRegularRep G H (φ g⁻¹) η - η)
    have h1 : ‖puncturedQuasiRegularRep G H (φ g⁻¹) η - η‖ ^ 2 =
        ∑' x : X, ‖(puncturedQuasiRegularRep G H (φ g⁻¹) η - η) x‖ ^ 2 := by
      simpa using h
    dsimp only [D]
    rw [h1]
    refine tsum_congr fun x ↦ ?_
    have happ : (puncturedQuasiRegularRep G H (φ g⁻¹) η - η) x = η (φ g • x) - η x := by
      simp [map_inv]
    rw [happ, norm_sub_rev]
  have hD_sum : ∀ g : FreeGroup (Fin 2), Summable (fun x : X ↦ ‖η x - η (φ g • x)‖ ^ 2) :=
    fun g ↦ by
      have h := (lp.memℓp (puncturedQuasiRegularRep G H (φ g⁻¹) η - η)).summable
        (by norm_num : 0 < (2 : ENNReal).toReal)
      refine h.congr fun x ↦ ?_
      have happ : (puncturedQuasiRegularRep G H (φ g⁻¹) η - η) x = η (φ g • x) - η x := by
        simp [map_inv]
      rw [happ, norm_sub_rev]
      norm_num
  have hstep_step : ∀ (g : FreeGroup (Fin 2)) (A B : Set X),
      (∀ x ∈ A, φ g • x ∈ B) → μ A ≤ (6 / 5 : ℝ) * μ B + 6 * D g := by
    intro g A B hAB
    have hpt : ∀ x : X, (if x ∈ A then f x else 0) ≤
        (6 / 5 : ℝ) * (if x ∈ A then f (φ g • x) else 0) +
          6 * ‖η x - η (φ g • x)‖ ^ 2 := fun x ↦ by
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte, f]
        exact norm_sq_le_six_fifths_add_six (η x) (η (φ g • x))
      · simp only [hx, ↓reduceIte, mul_zero, zero_add]
        positivity
    have hf_perm : Summable (fun x : X ↦ f (φ g • x)) :=
      (MulAction.toPerm (φ g)).summable_iff.mpr hf_sum
    have hind_perm : Summable (fun x : X ↦ if x ∈ A then f (φ g • x) else 0) :=
      Summable.of_nonneg_of_le
        (fun x ↦ by split_ifs <;> [exact hf_nonneg _; exact le_rfl])
        (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf_nonneg _]) hf_perm
    have hsum_rhs : Summable (fun x : X ↦
        (6 / 5 : ℝ) * (if x ∈ A then f (φ g • x) else 0) +
          6 * ‖η x - η (φ g • x)‖ ^ 2) :=
      (hind_perm.mul_left _).add ((hD_sum g).mul_left _)
    calc μ A ≤ ∑' x : X, ((6 / 5 : ℝ) * (if x ∈ A then f (φ g • x) else 0) +
            6 * ‖η x - η (φ g • x)‖ ^ 2) :=
          (hsum_ind A).tsum_le_tsum hpt hsum_rhs
      _ = (6 / 5 : ℝ) * (∑' x : X, if x ∈ A then f (φ g • x) else 0) +
          6 * (∑' x : X, ‖η x - η (φ g • x)‖ ^ 2) := by
          rw [(hind_perm.mul_left _).tsum_add ((hD_sum g).mul_left _),
            tsum_mul_left, tsum_mul_left]
      _ ≤ (6 / 5 : ℝ) * μ B + 6 * D g := by
          rw [← hD_tsum g]
          have hperm := indicator_tsum_perm_le (MulAction.toPerm (φ g)) hAB hf_nonneg hf_sum
          simp only [MulAction.toPerm_apply] at hperm
          dsimp only [μ]
          linarith [hperm]
  have hEc_le : μ Eᶜ ≤ (6 / 5 : ℝ) * μ E + 6 * D a :=
    hstep_step a Eᶜ E fun x hx ↦ by
      change startsWithA (coord (φ a • x))
      rw [hcoord_mul]
      exact mul_gen0_mem_startsWithA hx
  have hEb_le : μ E ≤ (6 / 5 : ℝ) * μ W₁t + 6 * D b :=
    hstep_step b E W₁t fun x hx ↦ by
      change (coord (φ b • x)).toWord.head? = some (1, true)
      rw [hcoord_mul]
      exact mul_gen1_head_of_startsWithA hx
  have hEbinv_le : μ E ≤ (6 / 5 : ℝ) * μ W₁f + 6 * D b⁻¹ :=
    hstep_step b⁻¹ E W₁f fun x hx ↦ by
      change (coord (φ b⁻¹ • x)).toWord.head? = some (1, false)
      rw [hcoord_mul]
      exact mul_gen1_inv_head_of_startsWithA hx
  have hW_disj : μ W₁t + μ W₁f ≤ μ Eᶜ := by
    rw [← (hsum_ind W₁t).tsum_add (hsum_ind W₁f)]
    refine ((hsum_ind W₁t).add (hsum_ind W₁f)).tsum_le_tsum (fun x ↦ ?_) (hsum_ind Eᶜ)
    by_cases h1 : x ∈ W₁t
    · have h2 : x ∉ W₁f := by
        change (coord x).toWord.head? ≠ some (1, false)
        rw [show (coord x).toWord.head? = some (1, true) from h1]
        decide
      have h3 : x ∈ Eᶜ := by
        rintro (ha | ha) <;>
          (rw [show (coord x).toWord.head? = some (1, true) from h1] at ha;
           exact absurd (Option.some.inj ha) (by decide))
      simp [h1, h2, h3]
    · by_cases h2 : x ∈ W₁f
      · have h3 : x ∈ Eᶜ := by
          rintro (ha | ha) <;>
            (rw [show (coord x).toWord.head? = some (1, false) from h2] at ha;
             exact absurd (Option.some.inj ha) (by decide))
        simp [h1, h2, h3]
      · simp only [h1, h2, ↓reduceIte, add_zero]
        split_ifs <;> [exact hf_nonneg x; exact le_rfl]
  have hμE_nonneg : 0 ≤ μ E := tsum_nonneg fun x ↦ by
    split_ifs <;> [exact hf_nonneg x; exact le_rfl]
  have hcomb : ‖η‖ ^ 2 ≤ 42 * (D a + D b + D b⁻¹) := by
    have hD_nonneg : 0 ≤ D b + D b⁻¹ := by positivity
    linarith
  have hainv_ne_binv : a⁻¹ ≠ b⁻¹ := by
    intro h
    have hw := congrArg FreeGroup.toWord h
    simp [a, b, FreeGroup.toWord_inv, FreeGroup.invRev] at hw
  have hainv_ne_b : a⁻¹ ≠ b := by
    intro h
    have hw := congrArg FreeGroup.toWord h
    simp [a, b, FreeGroup.toWord_inv, FreeGroup.invRev] at hw
  have hbinv_ne_b : b⁻¹ ≠ b := by
    intro h
    have hw := congrArg FreeGroup.toWord h
    simp [b, FreeGroup.toWord_inv, FreeGroup.invRev] at hw
  have hsum_S₀ : ∑ h ∈ S₀.image φ, ‖puncturedQuasiRegularRep G H h η - η‖ ^ 2 =
      D a + D b + D b⁻¹ := by
    rw [Finset.sum_image (fun u _ v _ huv ↦ hφ huv)]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, hainv_ne_binv, hainv_ne_b, or_self,
      not_false_eq_true, Finset.sum_insert, hbinv_ne_b, Finset.sum_singleton, D, inv_inv]
    ring
  rw [hsum_S₀]
  linarith

/-- **Normalizer obstruction to spectral gap**: if $w \in N_G(H) \setminus H$, then $H$ does not
have quasi-regular spectral gap in $G$, because the coset $w \cdot H \neq 1 \cdot H$ is fixed by
left multiplication by $H$. -/
theorem not_hasQuasiRegularSpectralGap_of_mem_normalizer {G : Type u} [Group G] {H : Subgroup G}
    {w : G} (hw_norm : w ∈ normalizer (H : Set G)) (hw_not : w ∉ H) :
    ¬ HasQuasiRegularSpectralGap G H := by
  intro hgap
  have hw_ne : (w : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := fun h1 ↦ hw_not (coset_eq_base_iff.mp h1)
  let p₀ : PuncturedCoset G H := ⟨(w : G ⧸ H), hw_ne⟩
  have hp₀_fix : ∀ h : H, h • p₀ = p₀ := fun h ↦ by
    apply PuncturedCoset.ext
    change (((h : G) * w : G) : G ⧸ H) = (w : G ⧸ H)
    rw [QuotientGroup.eq]
    have hconj : w⁻¹ * (h : G)⁻¹ * w ∈ H :=
      (mem_normalizer_iff''.mp hw_norm (h : G)⁻¹).mp (inv_mem h.2)
    simpa [mul_assoc] using hconj
  let v := PaperLib.ell2Basis (PuncturedCoset G H) p₀
  have hv_inv : v ∈ (puncturedQuasiRegularRep G H).invariants := fun h ↦ by
    ext y
    change v (h⁻¹ • y) = v y
    by_cases hy : y = p₀
    · subst hy
      rw [hp₀_fix h⁻¹]
    · have hy' : h⁻¹ • y ≠ p₀ := fun hc ↦ hy (by rw [← hp₀_fix h, ← hc, smul_inv_smul])
      simp [v, PaperLib.ell2Basis_apply_of_ne hy, PaperLib.ell2Basis_apply_of_ne hy']
  exact hgap.not_hasAlmostInvariantVectors
    (ContRepresentation.hasAlmostInvariantVectors_of_invariant_unit
      (PaperLib.norm_ell2Basis p₀) hv_inv)

private def rightNormPerm {G : Type u} [Group G] {H : Subgroup G} {w : G}
    (hw : w ∈ normalizer (H : Set G)) : G ⧸ H ≃ G ⧸ H where
  toFun := Quotient.map' (· * w) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hconj : w⁻¹ * (a⁻¹ * b) * w ∈ H := (mem_normalizer_iff''.mp hw (a⁻¹ * b)).mp hab
    simpa [mul_assoc] using hconj
  invFun := Quotient.map' (· * w⁻¹) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hconj : w * (a⁻¹ * b) * w⁻¹ ∈ H := (mem_normalizer_iff.mp hw (a⁻¹ * b)).mp hab
    simpa [mul_assoc] using hconj
  left_inv x :=
    Quotient.inductionOn' x fun g ↦ congrArg QuotientGroup.mk (mul_inv_cancel_right g w)
  right_inv x :=
    Quotient.inductionOn' x fun g ↦ congrArg QuotientGroup.mk (inv_mul_cancel_right g w)

private lemma rightNormPerm_mk {G : Type u} [Group G] {H : Subgroup G} {w : G}
    (hw : w ∈ normalizer (H : Set G)) (g : G) :
    rightNormPerm hw (g : G ⧸ H) = ((g * w : G) : G ⧸ H) := rfl

private lemma rightNormPerm_smul {G : Type u} [Group G] {H : Subgroup G} {w : G}
    (hw : w ∈ normalizer (H : Set G)) (g : G) (x : G ⧸ H) :
    rightNormPerm hw (g • x) = g • rightNormPerm hw x :=
  Quotient.inductionOn' x fun k ↦ congrArg QuotientGroup.mk (mul_assoc g k w)

/-- **Normalizer obstruction to compact-operator containment**: if $w \in N_G(H) \setminus H$,
then $\mathcal{K}(\ell^2(G/H, \mathbb{C}))$ is not contained in
`CStarAlgebra.quasiRegularSubalgebra G H`, because right translation by $w$ induces a unitary on
$\ell^2(G/H, \mathbb{C})$ commuting with `CStarAlgebra.quasiRegularSubalgebra G H` while moving the
rank-one projection onto $\mathbb{C} \delta_{1 \cdot H}$. -/
theorem not_compactTwoSidedIdeal_subset_quasiRegularSubalgebra_of_mem_normalizer
    {G : Type u} [Group G] {H : Subgroup G} {w : G}
    (hw_norm : w ∈ normalizer (H : Set G)) (hw_not : w ∉ H) :
    ¬ ((ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) :
        Set (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)) ⊆
      CStarAlgebra.quasiRegularSubalgebra G H) := by
  intro hsub
  let σ := rightNormPerm hw_norm
  let Rw : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 := PaperLib.lpPermCLM σ
  let Rwinv : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 :=
    PaperLib.lpPermCLM σ.symm
  have hstar_Rw : star Rw = Rwinv := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    simp only [Rw, Rwinv, PaperLib.lpPermCLM_apply]
    have htsum := σ.tsum_eq fun x : G ⧸ H ↦ ⟪h x, f (σ.symm x)⟫_ℂ
    simpa [σ.symm_apply_apply] using htsum
  have hcomm_gen : ∀ g : G, Commute (CStarAlgebra.quasiRegularCLM G H g) Rw ∧
      Commute (CStarAlgebra.quasiRegularCLM G H g) (star Rw) := fun g ↦ by
    rw [hstar_Rw]
    constructor
    · refine ContinuousLinearMap.ext fun f ↦ ?_
      change (CStarAlgebra.quasiRegularCLM G H g * Rw) f =
        (Rw * CStarAlgebra.quasiRegularCLM G H g) f
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      ext x
      simp [Rw, σ, rightNormPerm_smul]
    · refine ContinuousLinearMap.ext fun f ↦ ?_
      change (CStarAlgebra.quasiRegularCLM G H g * Rwinv) f =
        (Rwinv * CStarAlgebra.quasiRegularCLM G H g) f
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      ext x
      have hsymm : σ.symm (g⁻¹ • x) = g⁻¹ • σ.symm x := by
        apply σ.injective
        rw [σ.apply_symm_apply, rightNormPerm_smul, σ.apply_symm_apply]
      simp [Rwinv, hsymm]
  let cent : StarSubalgebra ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) :=
    { carrier := {T | Commute T Rw ∧ Commute T (star Rw)}
      mul_mem' := fun ha hb ↦ ⟨ha.1.mul_left hb.1, ha.2.mul_left hb.2⟩
      one_mem' := ⟨Commute.one_left _, Commute.one_left _⟩
      add_mem' := fun ha hb ↦ ⟨ha.1.add_left hb.1, ha.2.add_left hb.2⟩
      zero_mem' := ⟨Commute.zero_left _, Commute.zero_left _⟩
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact ⟨(Commute.one_left _).smul_left c, (Commute.one_left _).smul_left c⟩
      star_mem' := fun {a} ha ↦ by
        refine ⟨?_, ?_⟩
        · change star a * Rw = Rw * star a
          calc star a * Rw = star (star Rw * a) := by simp
            _ = star (a * star Rw) := by rw [ha.2.eq]
            _ = Rw * star a := by simp
        · change star a * star Rw = star Rw * star a
          calc star a * star Rw = star (Rw * a) := by simp
            _ = star (a * Rw) := by rw [ha.1.eq]
            _ = star Rw * star a := by simp }
  have hcent_closed :
      IsClosed (cent : Set (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)) := by
    have hc1 : IsClosed {T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 |
        T * Rw = Rw * T} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    have hc2 : IsClosed {T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 |
        T * star Rw = star Rw * T} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    exact hc1.inter hc2
  have hqr_le_cent :
      (CStarAlgebra.quasiRegularSubalgebra G H :
        Set (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)) ⊆
      (cent : Set (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)) := by
    rw [CStarAlgebra.quasiRegularSubalgebra_eq_topologicalClosure_adjoin]
    have hrange : Set.range (CStarAlgebra.quasiRegularCLM G H) ⊆
        (cent : Set (lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2)) := by
      rintro _ ⟨g, rfl⟩
      exact hcomm_gen g
    exact closure_minimal (SetLike.coe_subset_coe.mpr (StarAlgebra.adjoin_le hrange)) hcent_closed
  let q₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  let e₀ := PaperLib.ell2Basis (G ⧸ H) q₁
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  have hP₀_comp : P₀ ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ⧸ H ↦ ℂ) 2) := by
    rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]
    have hfactor : ((P₀ : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) :
        lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) =
        (ContinuousLinearMap.toSpanSingleton ℂ e₀).toLinearMap ∘ₗ (innerSL ℂ e₀).toLinearMap := rfl
    have hfin : ((P₀ : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2) :
        lp (fun _ : G ⧸ H ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2).HasFiniteRange := by
      rw [hfactor]
      exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
    exact hfin.isCompactOperator
  have hP₀_comm : P₀ * Rw = Rw * P₀ := (hqr_le_cent (hsub hP₀_comp)).1.eq
  let ew := PaperLib.ell2Basis (G ⧸ H) (w : G ⧸ H)
  have heval := congrArg
    (fun T : lp (fun _ : G ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ⧸ H ↦ ℂ) 2 ↦ T ew q₁) hP₀_comm
  have hσ1 : σ q₁ = (w : G ⧸ H) := by
    change rightNormPerm hw_norm ((1 : G) : G ⧸ H) = (w : G ⧸ H)
    rw [rightNormPerm_mk, one_mul]
  have hw_ne_one : q₁ ≠ (w : G ⧸ H) := fun h1 ↦
    hw_not (coset_eq_base_iff.mp h1.symm)
  have hlhs : (P₀ * Rw) ew q₁ = 1 := by
    rw [mul_apply_eq_comp,
      show P₀ (Rw ew) = ⟪e₀, Rw ew⟫_ℂ • e₀ from InnerProductSpace.rankOne_apply _ _ _,
      show e₀ = PaperLib.ell2Basis (G ⧸ H) q₁ from rfl, PaperLib.inner_ell2Basis_left]
    change ((Rw ew q₁) • PaperLib.ell2Basis (G ⧸ H) q₁) q₁ = 1
    have hRw1 : Rw ew q₁ = 1 := by
      change ew (σ q₁) = 1
      rw [hσ1]
      exact PaperLib.ell2Basis_apply_self _
    rw [hRw1, one_smul, PaperLib.ell2Basis_apply_self]
  have hrhs : (Rw * P₀) ew q₁ = 0 := by
    have hP₀_ew : P₀ ew = 0 := by
      rw [show P₀ ew = ⟪e₀, ew⟫_ℂ • e₀ from InnerProductSpace.rankOne_apply _ _ _,
        show e₀ = PaperLib.ell2Basis (G ⧸ H) q₁ from rfl, PaperLib.inner_ell2Basis_left,
        show ew q₁ = 0 from PaperLib.ell2Basis_apply_of_ne hw_ne_one, zero_smul]
    rw [mul_apply_eq_comp, hP₀_ew, map_zero]
    rfl
  rw [hlhs, hrhs] at heval
  exact one_ne_zero heval

end FreeSubgroupAndNormalizer

end Subgroup

end
