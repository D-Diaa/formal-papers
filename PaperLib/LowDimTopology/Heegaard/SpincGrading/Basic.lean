module

public import PaperLib.KnotTheory.FloerHomology.HeegaardAlexander

import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Combinatorial `Spin^c` Decomposition of Heegaard Chain and Hat Homology Modules

This module defines the combinatorial `Spin^c` equivalence relation `SameSpinc` (`ε(x, y) = 0`) and
finite quotient `SpincQuotient` on a finite Heegaard region system (`TauCeti.HeegaardRegionSystem`),
embeds `SpincQuotient` into `CurveHomology`, and decomposes both the generator chain module and
combinatorial hat Heegaard Floer homology into direct sums indexed by `SpincQuotient`.

## Main declarations

- `TauCeti.HeegaardRegionSystem.SameSpinc`, `TauCeti.HeegaardRegionSystem.spincSetoid`,
  `TauCeti.HeegaardRegionSystem.SpincQuotient`, `TauCeti.HeegaardRegionSystem.spincMk`:
  combinatorial `Spin^c` equivalence relation and quotient of generators.
- `TauCeti.HeegaardRegionSystem.spincToCurveHomology`,
  `TauCeti.HeegaardRegionSystem.spincToCurveHomology_injective`,
  `TauCeti.HeegaardRegionSystem.natCard_spincQuotient_le_curveHomology`,
  `TauCeti.HeegaardRegionSystem.card_spincQuotient_le_card_curveHomology`,
  `TauCeti.HeegaardRegionSystem.spincEquivCurveHomologyOfSurjective`: anchored embedding into
  `CurveHomology` and cardinality bounds.
- `TauCeti.HeegaardRegionSystem.spincChainPiece`, `TauCeti.HeegaardRegionSystem.spincChainProj`,
  `TauCeti.HeegaardRegionSystem.spincChainDecompose`: `Spin^c` chain submodules, projections, and
  direct-sum chain decomposition.
- `TauCeti.HeegaardRegionSystem.hatCoefficient_ne_zero_imp_sameSpinc`,
  `TauCeti.HeegaardRegionSystem.hatDifferential_mem_spincChainPiece`,
  `TauCeti.HeegaardRegionSystem.spincHatDifferential`,
  `TauCeti.HeegaardRegionSystem.hatDifferential_comp_self_eq_zero_iff_forall_spinc`,
  `TauCeti.HeegaardRegionSystem.spincHatCycles`,
  `TauCeti.HeegaardRegionSystem.spincHatBoundaries`,
  `TauCeti.HeegaardRegionSystem.spincHatHomology`,
  `TauCeti.HeegaardRegionSystem.hatHomologyEquivDirectSumSpinc`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_eq_sum_spinc`: preservation under
  `hatDifferential`, `Spin^c` hat homology summands, direct-sum splitting, and dimension additivity.
-/

@[expose] public section

open scoped DirectSum

namespace TauCeti.HeegaardRegionSystem

/-! ### `Spin^c` equivalence classes (`SameSpinc`, `SpincQuotient`) and chain/homology splitting -/

section SpincDecomposition

private theorem directSum_left_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod 2) (N i)]
    (proj : ∀ i, M →ₗ[ZMod 2] N i) (incl : ∀ i, N i →ₗ[ZMod 2] M)
    (h_same : ∀ i (x : N i), proj i (incl i x) = x)
    (h_ne : ∀ i j (x : N i), i ≠ j → proj j (incl i x) = 0) :
    ((DirectSum.linearEquivFunOnFintype (ZMod 2) ι N).symm.toLinearMap ∘ₗ LinearMap.pi proj) ∘ₗ
        DirectSum.toModule (ZMod 2) ι M incl = LinearMap.id := by
  refine DirectSum.linearMap_ext (ZMod 2) fun i ↦ LinearMap.ext fun x ↦
    (DirectSum.linearEquivFunOnFintype (ZMod 2) ι N).injective ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    DirectSum.toModule_lof, LinearEquiv.apply_symm_apply, LinearMap.id_apply,
    DirectSum.linearEquivFunOnFintype_lof]
  ext j; rw [LinearMap.pi_apply]
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same, h_same]
  · rw [Pi.single_eq_of_ne' hij, h_ne i j x hij]

private theorem directSum_right_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod 2) (N i)]
    (proj : ∀ i, M →ₗ[ZMod 2] N i) (incl : ∀ i, N i →ₗ[ZMod 2] M)
    (h_sum : ∀ m : M, ∑ i : ι, incl i (proj i m) = m) :
    DirectSum.toModule (ZMod 2) ι M incl ∘ₗ
        ((DirectSum.linearEquivFunOnFintype (ZMod 2) ι N).symm.toLinearMap ∘ₗ
          LinearMap.pi proj) = LinearMap.id := by
  let eFun := DirectSum.linearEquivFunOnFintype (ZMod 2) ι N
  refine LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.id_apply]
  have hv : eFun.symm (LinearMap.pi proj m) =
      ∑ i : ι, DirectSum.lof (ZMod 2) ι N i (proj i m) := by
    apply eFun.injective; rw [LinearEquiv.apply_symm_apply, map_sum]; ext j
    rw [LinearMap.pi_apply, Finset.sum_apply, Fintype.sum_eq_single j]
    · rw [DirectSum.linearEquivFunOnFintype_lof, Pi.single_eq_same]
    · intro i hij; rw [DirectSum.linearEquivFunOnFintype_lof, Pi.single_eq_of_ne' hij]
  rw [hv, map_sum]; simp_rw [DirectSum.toModule_lof]; exact h_sum m

variable {n : ℕ} {Point Region Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- Two Heegaard generators lie in the same combinatorial `Spin^c` class when Ozsváth–Szabó's
obstruction class `ε(x, y)` in `CurveHomology` vanishes. -/
def SameSpinc (x y : H.Generator) : Prop := H.epsilon x y = 0

/-- Defining formula for `TauCeti.HeegaardRegionSystem.SameSpinc`. -/
theorem sameSpinc_def (x y : H.Generator) : H.SameSpinc x y ↔ H.epsilon x y = 0 := Iff.rfl

variable {H} in
/-- Two generators lie in the same combinatorial `Spin^c` class if and only if they are connected
by a domain. -/
@[simp, grind =]
theorem sameSpinc_iff_exists_isDomainBetween {x y : H.Generator} :
    H.SameSpinc x y ↔ ∃ D, H.IsDomainBetween x y D :=
  H.epsilon_eq_zero_iff

variable {H} in
/-- Reflexivity of `SameSpinc`. -/
theorem SameSpinc.refl (x : H.Generator) : H.SameSpinc x x := epsilon_self x

variable {H} in
/-- Symmetry of `SameSpinc`. -/
theorem SameSpinc.symm {x y : H.Generator} (h : H.SameSpinc x y) : H.SameSpinc y x := by
  rw [SameSpinc, ← neg_epsilon, h, neg_zero]

variable {H} in
/-- Transitivity of `SameSpinc`. -/
theorem SameSpinc.trans {x y w : H.Generator} (hxy : H.SameSpinc x y) (hyw : H.SameSpinc y w) :
    H.SameSpinc x w := by
  rw [SameSpinc, ← epsilon_add_epsilon x y w, hxy, hyw, add_zero]

/-- Equivalence relation `Setoid` on `H.Generator` grouping generators by `SameSpinc`. -/
def spincSetoid : Setoid H.Generator where
  r := H.SameSpinc
  iseqv := ⟨SameSpinc.refl, SameSpinc.symm, SameSpinc.trans⟩

/-- The quotient of `H.Generator` by `SameSpinc`: inhabited combinatorial `Spin^c` structures. -/
def SpincQuotient : Type _ := Quotient H.spincSetoid

/-- Finite-type instance on `H.SpincQuotient` inherited from `H.Generator`. -/
noncomputable instance instFintypeSpincQuotient : Fintype H.SpincQuotient := by
  classical exact Quotient.fintype H.spincSetoid

/-- Canonical projection assigning each generator its combinatorial `Spin^c` class. -/
def spincMk (x : H.Generator) : H.SpincQuotient := Quotient.mk H.spincSetoid x

/-- Every class in `H.SpincQuotient` is represented by a generator via `H.spincMk`. -/
theorem spincMk_surjective : Function.Surjective H.spincMk := Quotient.mk_surjective

variable {H} in
/-- Two generators map to the same class under `H.spincMk` iff they satisfy `H.SameSpinc`. -/
@[simp]
theorem spincMk_eq_iff {x y : H.Generator} : H.spincMk x = H.spincMk y ↔ H.SameSpinc x y :=
  Quotient.eq

/-- Anchored difference map sending a `Spin^c` class `[y]` to `ε(x₀, y) ∈ H.CurveHomology`. -/
noncomputable def spincToCurveHomology (x₀ : H.Generator) :
    H.SpincQuotient → H.CurveHomology :=
  Quotient.lift (H.epsilon x₀) fun x y hxy ↦ by rw [← epsilon_add_epsilon x₀ x y, hxy, add_zero]

/-- Evaluation of `spincToCurveHomology x₀` on a generator class `H.spincMk y`. -/
@[simp]
theorem spincToCurveHomology_mk (x₀ y : H.Generator) :
    H.spincToCurveHomology x₀ (H.spincMk y) = H.epsilon x₀ y := rfl

/-- `spincToCurveHomology x₀` embeds `SpincQuotient` injectively into `CurveHomology`. -/
theorem spincToCurveHomology_injective (x₀ : H.Generator) :
    Function.Injective (H.spincToCurveHomology x₀) := by
  intro s₁ s₂ h
  obtain ⟨x, rfl⟩ := H.spincMk_surjective s₁
  obtain ⟨y, rfl⟩ := H.spincMk_surjective s₂
  rw [spincToCurveHomology_mk, spincToCurveHomology_mk] at h
  rw [spincMk_eq_iff, SameSpinc, ← epsilon_add_epsilon x x₀ y, ← neg_epsilon, h, neg_add_cancel]

/-- When `H.CurveHomology` is finite and `H` admits a generator `x₀`, the number of inhabited
combinatorial `Spin^c` classes is bounded by `Nat.card H.CurveHomology`. -/
theorem natCard_spincQuotient_le_curveHomology [Finite H.CurveHomology] (x₀ : H.Generator) :
    Nat.card H.SpincQuotient ≤ Nat.card H.CurveHomology :=
  Nat.card_le_card_of_injective (H.spincToCurveHomology x₀) (H.spincToCurveHomology_injective x₀)

/-- `Fintype.card` version of `natCard_spincQuotient_le_curveHomology` when `H.CurveHomology`
carries a `Fintype` instance. -/
theorem card_spincQuotient_le_card_curveHomology [Fintype H.CurveHomology] (x₀ : H.Generator) :
    Fintype.card H.SpincQuotient ≤ Fintype.card H.CurveHomology :=
  Fintype.card_le_of_injective (H.spincToCurveHomology x₀) (H.spincToCurveHomology_injective x₀)

/-- When `y ↦ ε(x₀, y)` is surjective onto `CurveHomology`, `spincToCurveHomology x₀` upgrades to
an explicit bijection `H.SpincQuotient ≃ H.CurveHomology`. -/
noncomputable def spincEquivCurveHomologyOfSurjective (x₀ : H.Generator)
    (hsurj : Function.Surjective (H.epsilon x₀)) : H.SpincQuotient ≃ H.CurveHomology :=
  Equiv.ofBijective (H.spincToCurveHomology x₀)
    ⟨H.spincToCurveHomology_injective x₀, fun c ↦ by
      obtain ⟨y, rfl⟩ := hsurj c; exact ⟨H.spincMk y, rfl⟩⟩

/-- Evaluation of `spincEquivCurveHomologyOfSurjective` on a generator class `H.spincMk y`. -/
@[simp]
theorem spincEquivCurveHomologyOfSurjective_apply_mk (x₀ : H.Generator)
    (hsurj : Function.Surjective (H.epsilon x₀)) (y : H.Generator) :
    H.spincEquivCurveHomologyOfSurjective x₀ hsurj (H.spincMk y) = H.epsilon x₀ y := rfl

/-- Homogeneous `Spin^c` chain submodule supported on generators in class `s`. -/
noncomputable def spincChainPiece (s : H.SpincQuotient) :
    Submodule (ZMod 2) (H.Generator →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x | H.spincMk x = s}

/-- Defining formula for `TauCeti.HeegaardRegionSystem.spincChainPiece`. -/
theorem spincChainPiece_def (s : H.SpincQuotient) :
    H.spincChainPiece s = Finsupp.supported (ZMod 2) (ZMod 2) {x | H.spincMk x = s} := rfl

variable {H} in
/-- A chain `c` belongs to `H.spincChainPiece s` iff every generator in `c.support` has `Spin^c`
class `s`. -/
@[simp, grind =]
theorem mem_spincChainPiece_iff {s : H.SpincQuotient} {c : H.Generator →₀ ZMod 2} :
    c ∈ H.spincChainPiece s ↔ ∀ x ∈ c.support, H.spincMk x = s := by
  simp [spincChainPiece, Finsupp.mem_supported, Set.subset_def]

variable {H} in
/-- A generator chain lies in `spincChainPiece s` iff it vanishes outside `Spin^c` class `s`. -/
theorem mem_spincChainPiece_iff_forall_ne {s : H.SpincQuotient} {c : H.Generator →₀ ZMod 2} :
    c ∈ H.spincChainPiece s ↔ ∀ x, H.spincMk x ≠ s → c x = 0 :=
  Finsupp.mem_supported' _ c

variable {H} in
/-- A single-generator chain `Finsupp.single x a` lies in `H.spincChainPiece s` iff `a = 0` or
`H.spincMk x = s`. -/
theorem single_mem_spincChainPiece_iff {s : H.SpincQuotient} {x : H.Generator} {a : ZMod 2} :
    Finsupp.single x a ∈ H.spincChainPiece s ↔ a = 0 ∨ H.spincMk x = s := by
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha]

/-- Canonical projection onto the `Spin^c`-`s` component of a generator chain. -/
noncomputable def spincChainProj (s : H.SpincQuotient) :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.spincChainPiece s := by
  classical exact Finsupp.restrictDom (ZMod 2) (ZMod 2) {x | H.spincMk x = s}

/-- Coordinate evaluation of `spincChainProj s c` at a generator `x`. -/
theorem coe_spincChainProj_apply (s : H.SpincQuotient) (c : H.Generator →₀ ZMod 2)
    (x : H.Generator) :
    (H.spincChainProj s c : H.Generator →₀ ZMod 2) x =
      by classical exact if H.spincMk x = s then c x else 0 := by
  classical
  change Finsupp.filter (fun y ↦ H.spincMk y = s) c x = _
  rw [Finsupp.filter_apply]

/-- `spincChainProj s` acts as the identity on elements of `spincChainPiece s`. -/
theorem spincChainProj_subtype_same (s : H.SpincQuotient) (c : H.spincChainPiece s) :
    H.spincChainProj s c.1 = c := by
  classical
  apply Subtype.ext; ext x; rw [coe_spincChainProj_apply]
  split_ifs with hx
  · rfl
  · exact (mem_spincChainPiece_iff_forall_ne.mp c.2 x hx).symm

/-- `spincChainProj t` annihilates `spincChainPiece s` whenever `s ≠ t`. -/
theorem spincChainProj_subtype_ne {s t : H.SpincQuotient} (c : H.spincChainPiece s)
    (hst : s ≠ t) : H.spincChainProj t c.1 = 0 := by
  classical
  apply Subtype.ext; ext x
  rw [coe_spincChainProj_apply, ZeroMemClass.coe_zero, Finsupp.zero_apply]
  split_ifs with hx
  · exact mem_spincChainPiece_iff_forall_ne.mp c.2 x (fun hxs ↦ hst (hxs.symm.trans hx))
  · rfl

/-- Summing `spincChainProj s c` over all `Spin^c` classes `s` recovers `c`. -/
theorem sum_spincChainProj_eq (c : H.Generator →₀ ZMod 2) :
    ∑ s : H.SpincQuotient, (H.spincChainProj s c : H.Generator →₀ ZMod 2) = c := by
  classical
  ext x; rw [Finset.sum_apply', Fintype.sum_eq_single (H.spincMk x)]
  · rw [coe_spincChainProj_apply]; simp
  · intro s hs; rw [coe_spincChainProj_apply]; simp [hs.symm]

/-- Canonical `ZMod 2`-linear direct-sum decomposition of the generator chain complex across
`SpincQuotient`. -/
noncomputable def spincChainDecompose :
    (H.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] ⨁ s : H.SpincQuotient, H.spincChainPiece s :=
  let _ : DecidableEq H.SpincQuotient := Classical.decEq _
  LinearEquiv.ofLinearMap
    ((DirectSum.linearEquivFunOnFintype (ZMod 2) H.SpincQuotient
        (fun s ↦ H.spincChainPiece s)).symm.toLinearMap ∘ₗ LinearMap.pi H.spincChainProj)
    (DirectSum.toModule (ZMod 2) H.SpincQuotient (H.Generator →₀ ZMod 2)
      fun s ↦ (H.spincChainPiece s).subtype)
    (by exact directSum_left_inv H.spincChainProj (fun s ↦ (H.spincChainPiece s).subtype)
          H.spincChainProj_subtype_same fun _ _ c hst ↦ H.spincChainProj_subtype_ne c hst)
    (by exact directSum_right_inv H.spincChainProj (fun s ↦ (H.spincChainPiece s).subtype)
          H.sum_spincChainProj_eq)

/-- The `s`-component of `H.spincChainDecompose c` is `H.spincChainProj s c`. -/
@[simp]
theorem spincChainDecompose_apply_component (c : H.Generator →₀ ZMod 2) (s : H.SpincQuotient) :
    H.spincChainDecompose c s = H.spincChainProj s c := by
  change (DirectSum.linearEquivFunOnFintype (ZMod 2) H.SpincQuotient
      (fun s ↦ H.spincChainPiece s)) (H.spincChainDecompose c) s = H.spincChainProj s c
  dsimp [spincChainDecompose]; rw [LinearEquiv.apply_symm_apply]; rfl

section HatSpinc

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {H} in
/-- A nonzero matrix coefficient of `hatDifferential` forces both generators into the same
combinatorial `Spin^c` class. -/
theorem hatCoefficient_ne_zero_imp_sameSpinc {χ : Region → ℤ} {x y : H.Generator}
    (h : H.hatCoefficient χ x y ≠ 0) : H.SameSpinc x y := by
  obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero h
  exact sameSpinc_iff_exists_isDomainBetween.mpr ⟨D, (mem_hatDomains_iff.mp hD).1⟩

variable {H} in
/-- **Preservation of `Spin^c` chain pieces under `hatDifferential`**: the combinatorial hat
differential maps every `spincChainPiece s` into itself. -/
theorem hatDifferential_mem_spincChainPiece {χ : Region → ℤ} {s : H.SpincQuotient}
    {c : H.Generator →₀ ZMod 2} (hc : c ∈ H.spincChainPiece s) :
    H.hatDifferential χ c ∈ H.spincChainPiece s := by
  rw [mem_spincChainPiece_iff] at hc ⊢
  intro y hy
  rw [Finsupp.mem_support_iff, hatDifferential_apply] at hy
  obtain ⟨x, hxc, hterm⟩ : ∃ x ∈ c.support, c x * H.hatCoefficient χ x y ≠ 0 := by
    by_contra h; push Not at h; exact hy (Finset.sum_eq_zero h)
  rw [← hc x hxc, spincMk_eq_iff]
  exact (hatCoefficient_ne_zero_imp_sameSpinc (right_ne_zero_of_mul hterm)).symm

/-- Restriction of `H.hatDifferential χ` to the `Spin^c` chain summand `spincChainPiece s`. -/
noncomputable def spincHatDifferential (χ : Region → ℤ) (s : H.SpincQuotient) :
    H.spincChainPiece s →ₗ[ZMod 2] H.spincChainPiece s :=
  (H.hatDifferential χ).restrict fun _ hc ↦ hatDifferential_mem_spincChainPiece hc

/-- Coercion of `H.spincHatDifferential χ s c` into the full chain module is
`H.hatDifferential χ c.1`. -/
@[simp]
theorem coe_spincHatDifferential_apply (χ : Region → ℤ) (s : H.SpincQuotient)
    (c : H.spincChainPiece s) :
    (H.spincHatDifferential χ s c : H.Generator →₀ ZMod 2) = H.hatDifferential χ c.1 := rfl

/-- Hat cycle submodule in `Spin^c` class `s`. -/
noncomputable def spincHatCycles (χ : Region → ℤ) (s : H.SpincQuotient) :
    Submodule (ZMod 2) (H.spincChainPiece s) :=
  LinearMap.ker (H.spincHatDifferential χ s)

/-- Defining formula for `TauCeti.HeegaardRegionSystem.spincHatCycles`. -/
theorem spincHatCycles_def (χ : Region → ℤ) (s : H.SpincQuotient) :
    H.spincHatCycles χ s = LinearMap.ker (H.spincHatDifferential χ s) := rfl

/-- Hat boundary submodule in `Spin^c` class `s`. -/
noncomputable def spincHatBoundaries (χ : Region → ℤ) (s : H.SpincQuotient) :
    Submodule (ZMod 2) (H.spincChainPiece s) :=
  LinearMap.range (H.spincHatDifferential χ s)

/-- Defining formula for `TauCeti.HeegaardRegionSystem.spincHatBoundaries`. -/
theorem spincHatBoundaries_def (χ : Region → ℤ) (s : H.SpincQuotient) :
    H.spincHatBoundaries χ s = LinearMap.range (H.spincHatDifferential χ s) := rfl

/-- Pullback of `spincHatBoundaries χ s` inside `spincHatCycles χ s`. -/
noncomputable def spincHatBoundariesInCycles (χ : Region → ℤ) (s : H.SpincQuotient) :
    Submodule (ZMod 2) (H.spincHatCycles χ s) :=
  (H.spincHatBoundaries χ s).comap (H.spincHatCycles χ s).subtype

/-- Defining formula for `TauCeti.HeegaardRegionSystem.spincHatBoundariesInCycles`. -/
theorem spincHatBoundariesInCycles_def (χ : Region → ℤ) (s : H.SpincQuotient) :
    H.spincHatBoundariesInCycles χ s =
      (H.spincHatBoundaries χ s).comap (H.spincHatCycles χ s).subtype := rfl

/-- Combinatorial hat Heegaard Floer homology in a single `Spin^c` summand `s`. -/
def spincHatHomology (χ : Region → ℤ) (s : H.SpincQuotient) : Type _ :=
  H.spincHatCycles χ s ⧸ H.spincHatBoundariesInCycles χ s

/-- Additive commutative group structure on `H.spincHatHomology χ s`. -/
noncomputable instance instAddCommGroupSpincHatHomology (χ : Region → ℤ) (s : H.SpincQuotient) :
    AddCommGroup (H.spincHatHomology χ s) :=
  Submodule.Quotient.addCommGroup (H.spincHatBoundariesInCycles χ s)

/-- `ZMod 2`-module structure on `H.spincHatHomology χ s`. -/
noncomputable instance instModuleSpincHatHomology (χ : Region → ℤ) (s : H.SpincQuotient) :
    Module (ZMod 2) (H.spincHatHomology χ s) :=
  Submodule.Quotient.module' (H.spincHatBoundariesInCycles χ s)

/-- Canonical `ZMod 2`-linear quotient projection onto `spincHatHomology H χ s`. -/
noncomputable def spincHatHomologyMk (χ : Region → ℤ) (s : H.SpincQuotient) :
    H.spincHatCycles χ s →ₗ[ZMod 2] H.spincHatHomology χ s :=
  (H.spincHatBoundariesInCycles χ s).mkQ

/-- A `Spin^c` hat cycle represents zero in `H.spincHatHomology χ s` iff it lies in
`H.spincHatBoundaries χ s`. -/
@[simp]
theorem spincHatHomologyMk_eq_zero_iff {χ : Region → ℤ} {s : H.SpincQuotient}
    {z : H.spincHatCycles χ s} :
    H.spincHatHomologyMk χ s z = 0 ↔ (z : H.spincChainPiece s) ∈ H.spincHatBoundaries χ s :=
  Submodule.Quotient.mk_eq_zero _

/-- Finite-dimensionality of `H.spincHatHomology χ s` over `ZMod 2`. -/
noncomputable instance instModuleFiniteSpincHatHomology (χ : Region → ℤ) (s : H.SpincQuotient) :
    Module.Finite (ZMod 2) (H.spincHatHomology χ s) :=
  Module.Finite.of_surjective (H.spincHatHomologyMk χ s) (Submodule.Quotient.mk_surjective _)

/-- Finite-dimensionality of `H.hatHomology χ` over `ZMod 2`. -/
noncomputable instance instModuleFiniteHatHomology (χ : Region → ℤ) :
    Module.Finite (ZMod 2) (H.hatHomology χ) :=
  Module.Finite.of_surjective (H.hatHomologyMk χ) (Submodule.Quotient.mk_surjective _)

/-- `spincChainProj s` intertwines `hatDifferential χ` with `spincHatDifferential χ s`. -/
theorem spincChainProj_hatDifferential (χ : Region → ℤ) (s : H.SpincQuotient)
    (c : H.Generator →₀ ZMod 2) :
    H.spincChainProj s (H.hatDifferential χ c) =
      H.spincHatDifferential χ s (H.spincChainProj s c) := by
  classical
  apply Subtype.ext; ext y
  rw [coe_spincChainProj_apply, coe_spincHatDifferential_apply]
  split_ifs with hy
  · rw [hatDifferential_apply, hatDifferential_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coe_spincChainProj_apply]
    split_ifs with hx
    · rfl
    · by_cases hcoeff : H.hatCoefficient χ x y = 0
      · simp [hcoeff]
      · exact absurd
          ((spincMk_eq_iff.mpr (hatCoefficient_ne_zero_imp_sameSpinc hcoeff)).trans hy) hx
  · exact (mem_spincChainPiece_iff_forall_ne.mp
      (hatDifferential_mem_spincChainPiece (H.spincChainProj s c).2) y hy).symm

/-- **Block-diagonal square-zero criterion across `Spin^c` summands**: `hatDifferential χ` squares
to zero on the full generator chain module if and only if each `Spin^c` restriction
`spincHatDifferential χ s` squares to zero. -/
theorem hatDifferential_comp_self_eq_zero_iff_forall_spinc (χ : Region → ℤ) :
    H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 ↔
      ∀ s : H.SpincQuotient, H.spincHatDifferential χ s ∘ₗ H.spincHatDifferential χ s = 0 := by
  refine ⟨fun hd s ↦ LinearMap.ext fun c ↦ Subtype.ext ?_, fun hs ↦ LinearMap.ext fun c ↦ ?_⟩
  · simpa only [LinearMap.coe_comp, Function.comp_apply, coe_spincHatDifferential_apply,
      LinearMap.zero_apply, ZeroMemClass.coe_zero] using LinearMap.congr_fun hd c.1
  · rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
      ← H.sum_spincChainProj_eq (H.hatDifferential χ (H.hatDifferential χ c))]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [H.spincChainProj_hatDifferential, H.spincChainProj_hatDifferential]
    exact congrArg Subtype.val (LinearMap.congr_fun (hs s) (H.spincChainProj s c))

/-- Map from `spincHatHomology χ s` into `hatHomology χ` induced by submodule inclusion. -/
noncomputable def spincHatHomologyLift (χ : Region → ℤ) (s : H.SpincQuotient) :
    H.spincHatHomology χ s →ₗ[ZMod 2] H.hatHomology χ :=
  (H.spincHatBoundariesInCycles χ s).liftQ
    ((H.hatHomologyMk χ).comp
      (((H.spincChainPiece s).subtype.comp (H.spincHatCycles χ s).subtype).codRestrict
        (H.hatCycles χ) fun z ↦ by
          rw [mem_hatCycles_iff]
          exact congrArg Subtype.val (show H.spincHatDifferential χ s z.1 = 0 from z.2)))
    (by
      rintro z ⟨b, hb⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hatHomologyMk_eq_zero_iff]
      exact ⟨b.1, congrArg Subtype.val hb⟩)

/-- Projection from `hatHomology χ` onto `spincHatHomology χ s` induced by `spincChainProj s`. -/
noncomputable def hatHomologySpincProj (χ : Region → ℤ) (s : H.SpincQuotient) :
    H.hatHomology χ →ₗ[ZMod 2] H.spincHatHomology χ s :=
  (H.hatBoundariesInCycles χ).liftQ
    ((H.spincHatHomologyMk χ s).comp
      (((H.spincChainProj s).comp (H.hatCycles χ).subtype).codRestrict
        (H.spincHatCycles χ s) fun z ↦ by
          change H.spincHatDifferential χ s (H.spincChainProj s z.1) = 0
          rw [← H.spincChainProj_hatDifferential χ s z.1, mem_hatCycles_iff.mp z.2, map_zero]))
    (by
      rintro z ⟨b, hb⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, spincHatHomologyMk_eq_zero_iff]
      refine ⟨H.spincChainProj s b, ?_⟩
      rw [← H.spincChainProj_hatDifferential χ s b, hb]; rfl)

/-- **Direct-sum `Spin^c` decomposition of combinatorial hat Heegaard Floer homology**:
`H.hatHomology χ` splits canonically as `⨁ s : H.SpincQuotient, H.spincHatHomology χ s`. -/
noncomputable def hatHomologyEquivDirectSumSpinc (χ : Region → ℤ) :
    H.hatHomology χ ≃ₗ[ZMod 2] ⨁ s : H.SpincQuotient, H.spincHatHomology χ s :=
  let _ : DecidableEq H.SpincQuotient := Classical.decEq _
  LinearEquiv.ofLinearMap
    ((DirectSum.linearEquivFunOnFintype (ZMod 2) H.SpincQuotient
        (fun s ↦ H.spincHatHomology χ s)).symm.toLinearMap ∘ₗ
      LinearMap.pi (H.hatHomologySpincProj χ))
    (DirectSum.toModule (ZMod 2) H.SpincQuotient (H.hatHomology χ) (H.spincHatHomologyLift χ))
    (by exact directSum_left_inv (H.hatHomologySpincProj χ) (H.spincHatHomologyLift χ)
          (fun s q ↦ by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (H.spincHatBoundariesInCycles χ s) q
            change H.spincHatHomologyMk χ s _ = H.spincHatHomologyMk χ s z
            congr 1; apply Subtype.ext; exact H.spincChainProj_subtype_same s z.1)
          (fun s t q hst ↦ by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (H.spincHatBoundariesInCycles χ s) q
            change H.spincHatHomologyMk χ t _ = 0
            convert map_zero (H.spincHatHomologyMk χ t)
            apply Subtype.ext; exact H.spincChainProj_subtype_ne z.1 hst))
    (by exact directSum_right_inv (H.hatHomologySpincProj χ) (H.spincHatHomologyLift χ) fun q ↦ by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (H.hatBoundariesInCycles χ) q
          have hterm : ∀ s : H.SpincQuotient,
              H.spincHatHomologyLift χ s (H.hatHomologySpincProj χ s (H.hatHomologyMk χ z)) =
                H.hatHomologyMk χ ⟨(H.spincChainProj s z.1).1, by
                  rw [mem_hatCycles_iff]
                  have hz0 : H.spincHatDifferential χ s (H.spincChainProj s z.1) = 0 := by
                    rw [← H.spincChainProj_hatDifferential χ s z.1, mem_hatCycles_iff.mp z.2,
                      map_zero]
                  exact congrArg Subtype.val hz0⟩ := fun _ ↦ rfl
          change ∑ s : H.SpincQuotient,
              H.spincHatHomologyLift χ s (H.hatHomologySpincProj χ s (H.hatHomologyMk χ z)) =
            H.hatHomologyMk χ z
          simp_rw [hterm, ← map_sum]
          congr 1; apply Subtype.ext; rw [Submodule.coe_sum]; exact H.sum_spincChainProj_eq z.1)

/-- **Dimension additivity across `Spin^c` summands**: `dim HF̂(H, χ) = ∑ s, dim HF̂(H, χ, s)`. -/
theorem finrank_hatHomology_eq_sum_spinc (χ : Region → ℤ) :
    Module.finrank (ZMod 2) (H.hatHomology χ) =
      ∑ s : H.SpincQuotient, Module.finrank (ZMod 2) (H.spincHatHomology χ s) := by
  classical
  rw [(H.hatHomologyEquivDirectSumSpinc χ).finrank_eq, Module.finrank_directSum]

end HatSpinc

end SpincDecomposition

end TauCeti.HeegaardRegionSystem
end
