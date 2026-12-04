module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_2.QuasiCharacter
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Topology.Algebra.Group.CompactOpen
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# `ℝ>0`-Modulated Groups and Riemann Surfaces of Quasi-Characters

This module develops the theory of `ℝ>0`-modulated commutative topological groups `(G, |·|)`,
their canonical section-independent Riemann surface structure on `QuasiCharacter G`,
quotient descent along compact subgroups of the norm-one kernel `G¹`, and functorial pullbacks.

## Main declarations

* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation`: an `ℝ>0`-modulation
  `(norm : G →ₜ* ℝ≥0ˣ)` with compact kernel `G¹` and an existing continuous homomorphic section.
* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.normPow`: the norm-power
  quasi-character `g ↦ |g| ^ s`.
* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.restrictKer`: restriction
  `QuasiCharacter G →ₜ* G¹^`.
* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.equivProdOfSection`: topological group
  isomorphism `QuasiCharacter G ≃ₜ* Multiplicative ℂ × PontryaginDual G¹` induced by a section.
* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.chartedSpace`,
  `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.isManifold`: canonical
  section-independent complex 1-manifold structure on `QuasiCharacter G`.
* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.biholomorphOfSection`: biholomorphic
  identification `QuasiCharacter G ≃ₘ^ω ℂ × PontryaginDual G¹` induced by a continuous section.
* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.quotientModulation`,
  `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.quotientPullbackBiholomorph`: descent
  to `G ⧸ K` for `K ≤ G¹` and biholomorphism onto the open locus of characters trivial on `K`.
* `NumberField.IdelicZeta.QuasiCharSurface.RealModulation.isLocalDiffeomorph_pullback`,
  `RealModulation.pullback_surjective_of_isOpenEmbedding_finiteIndex`,
  `RealModulation.pullback_finite_fiber_of_isOpenEmbedding_finiteIndex`,
  `RealModulation.pullbackBiholomorphOfSurjective`: local biholomorphism, surjectivity, and fiber
  finiteness for norm-preserving pullbacks.
-/

public section
noncomputable section

open Complex Set Topology Filter
open scoped Manifold ContDiff NNReal

namespace NumberField.IdelicZeta.QuasiCharSurface

/-! ### `ℝ>0`-modulated groups and their canonical Riemann surface of quasi-characters -/

/-- An **`ℝ>0`-modulation** on a commutative topological group `G`: a continuous homomorphism
`norm : G →ₜ* ℝ≥0ˣ` with compact kernel `G¹` that admits a continuous homomorphic section
(without fixing a particular section). -/
structure RealModulation (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- The continuous norm homomorphism `G →ₜ* ℝ>0`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The norm-one kernel `G¹ = ker norm` is compact. -/
  compact_ker : CompactSpace norm.ker
  /-- Existence of a continuous homomorphic section `ℝ>0 →ₜ* G`. -/
  exists_section : ∃ τ : ℝ≥0ˣ →ₜ* G, Function.RightInverse τ norm

namespace RealModulation

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The norm-one kernel of an `ℝ>0`-modulation is compact. -/
theorem compactSpace_ker (m : RealModulation G) : CompactSpace m.norm.ker :=
  m.compact_ker

/-- The norm of an `ℝ>0`-modulation is surjective. -/
theorem norm_surjective (m : RealModulation G) : Function.Surjective m.norm :=
  let ⟨_, hτ⟩ := m.exists_section
  hτ.surjective

/-- The norm-one kernel of an `ℝ>0`-modulation is closed. -/
theorem isClosed_ker (m : RealModulation G) : IsClosed (m.norm.ker : Set G) :=
  m.norm.isClosed_ker

/-- A continuous homomorphic section `τ` splits `G` topologically as `G¹ × ℝ>0`. -/
def splitOfSection [IsTopologicalGroup G] (m : RealModulation G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m.norm) : G ≃ₜ* (m.norm : G →* ℝ≥0ˣ).ker × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse m.norm τ hτ fun _ ↦ MonoidHom.mem_ker

/-- The norm-one coordinate of `splitOfSection` is `g * (τ (norm g))⁻¹`. -/
@[simp]
theorem coe_splitOfSection_fst [IsTopologicalGroup G] (m : RealModulation G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m.norm) (g : G) :
    ((m.splitOfSection τ hτ g).1 : G) = g * (τ (m.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst m.norm τ hτ (fun _ ↦ MonoidHom.mem_ker) g

/-- The second coordinate of `splitOfSection` is `m.norm`. -/
@[simp]
theorem splitOfSection_snd [IsTopologicalGroup G] (m : RealModulation G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m.norm) (g : G) :
    (m.splitOfSection τ hτ g).2 = m.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd m.norm τ hτ (fun _ ↦ MonoidHom.mem_ker) g

/-- The inverse of `splitOfSection` multiplies the kernel element by `τ t`. -/
@[simp]
theorem splitOfSection_symm_apply [IsTopologicalGroup G] (m : RealModulation G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m.norm) (p : (m.norm : G →* ℝ≥0ˣ).ker × ℝ≥0ˣ) :
    (m.splitOfSection τ hτ).symm p = (p.1 : G) * τ p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply m.norm τ hτ (fun _ ↦ MonoidHom.mem_ker) p

/-- The norm-power quasi-character `g ↦ |g| ^ s` associated to `m : RealModulation G` and
`s : ℂ`. -/
def normPow (m : RealModulation G) (s : ℂ) : QuasiCharacter G :=
  m.norm.toMonoidHom.cpowCharacter m.norm.continuous s

/-- Evaluating `m.normPow s` at `g` gives `|g| ^ s`. -/
@[simp]
theorem coe_normPow_apply (m : RealModulation G) (s : ℂ) (g : G) :
    (m.normPow s g : ℂ) = (((m.norm g : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply m.norm.toMonoidHom m.norm.continuous s g

/-- `m.normPow 0` is the trivial quasi-character. -/
@[simp]
theorem normPow_zero (m : RealModulation G) : m.normPow 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

/-- `m.normPow` turns addition in `ℂ` into multiplication of quasi-characters. -/
@[simp]
theorem normPow_add (m : RealModulation G) (s t : ℂ) :
    m.normPow (s + t) = m.normPow s * m.normPow t :=
  MonoidHom.cpowCharacter_add _ _ s t

/-- `m.normPow (-s)` is the inverse of `m.normPow s`. -/
@[simp]
theorem normPow_neg (m : RealModulation G) (s : ℂ) :
    m.normPow (-s) = (m.normPow s)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← normPow_add, neg_add_cancel, normPow_zero]

/-- `m.normPow s` is trivial on the norm-one kernel `G¹`. -/
@[simp]
theorem normPow_apply_mem_ker (m : RealModulation G) (s : ℂ) {g : G} (hg : m.norm g = 1) :
    m.normPow s g = 1 := by
  apply Units.ext
  simp [hg]

/-- `m.normPow` is continuous from `ℂ` to `QuasiCharacter G`. -/
theorem continuous_normPow (m : RealModulation G) : Continuous m.normPow := by
  have h : m.normPow = fun s : ℂ ↦
      pullback m.norm (nnrealUnitsQuasiCharEquiv.symm (.ofAdd s)) := by
    ext s g
    simp [pullback_apply]
  rw [h]
  exact (pullback m.norm).continuous.comp
    (nnrealUnitsQuasiCharEquiv.symm.continuous.comp continuous_ofAdd)

/-- Evaluating `m.normPow s` along any section `τ` recovers `t ↦ t ^ s`. -/
@[simp]
theorem normPow_comp_section (m : RealModulation G) {τ : ℝ≥0ˣ →ₜ* G}
    (hτ : Function.RightInverse τ m.norm) (s : ℂ) :
    (m.normPow s).comp τ = nnrealUnitsQuasiCharEquiv.symm (.ofAdd s) := by
  ext u
  simp [hτ u]

/-- `m.normPow` is injective. -/
theorem normPow_injective (m : RealModulation G) : Function.Injective m.normPow := by
  obtain ⟨τ, hτ⟩ := m.exists_section
  intro s t hst
  have h := congrArg (fun χ : QuasiCharacter G ↦ nnrealUnitsQuasiCharEquiv (χ.comp τ)) hst
  simpa [normPow_comp_section m hτ] using h

/-- Restricting a quasi-character of `G` to the compact norm-one kernel `G¹`, landing in
`PontryaginDual G¹`. -/
def restrictKer (m : RealModulation G) :
    QuasiCharacter G →ₜ* PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker :=
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  (ContinuousMonoidHom.toContinuousMonoidHom compactQuasiCharEquivPontryaginDual).comp
    (pullback (TauCeti.ContinuousMonoidHom.subgroupSubtype (m.norm : G →* ℝ≥0ˣ).ker))

/-- Evaluating `m.restrictKer χ` at `k ∈ G¹` gives `χ k`. -/
@[simp]
theorem coe_restrictKer_apply (m : RealModulation G) (χ : QuasiCharacter G)
    (k : (m.norm : G →* ℝ≥0ˣ).ker) :
    ((m.restrictKer χ k : Circle) : ℂ) = χ k := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  change ((compactQuasiCharEquivPontryaginDual
    (pullback (TauCeti.ContinuousMonoidHom.subgroupSubtype (m.norm : G →* ℝ≥0ˣ).ker) χ) k :
      Circle) : ℂ) = _
  rw [coe_compactQuasiCharEquivPontryaginDual_apply, pullback_apply]
  rfl

/-- `m.restrictKer` kills every norm-power character `m.normPow s`. -/
@[simp]
theorem restrictKer_normPow (m : RealModulation G) (s : ℂ) :
    m.restrictKer (m.normPow s) = 1 :=
  PontryaginDual.ext fun k ↦ Subtype.ext <| by
    rw [coe_restrictKer_apply, m.normPow_apply_mem_ker s (MonoidHom.mem_ker.mp k.2)]
    simp

/-- Given a continuous section `τ`, `QuasiCharacter G` is topologically isomorphic to
`Multiplicative ℂ × PontryaginDual G¹`. -/
def equivProdOfSection [IsTopologicalGroup G] (m : RealModulation G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m.norm) :
    QuasiCharacter G ≃ₜ* Multiplicative ℂ × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker :=
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let pr₁ : G →ₜ* (m.norm : G →* ℝ≥0ˣ).ker := (ContinuousMonoidHom.fst _ _).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (m.splitOfSection τ hτ))
  have hpr₁_coe (g : G) : (pr₁ g : G) = g * (τ (m.norm g))⁻¹ :=
    m.coe_splitOfSection_fst τ hτ g
  { toFun := fun χ ↦ (nnrealUnitsQuasiCharEquiv (χ.comp τ), m.restrictKer χ)
    invFun := fun p ↦ (pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm p.2)) *
      m.normPow p.1.toAdd
    left_inv := fun χ ↦ ContinuousMonoidHom.ext fun g ↦ by
      have hg : g = (pr₁ g : G) * τ (m.norm g) := by
        rw [hpr₁_coe, inv_mul_cancel_right]
      have hpow : m.normPow (nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd g = χ (τ (m.norm g)) := by
        have h1 : (m.normPow (nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd).comp τ = χ.comp τ := by
          rw [m.normPow_comp_section hτ, ofAdd_toAdd, ContinuousMulEquiv.symm_apply_apply]
        have h2 := DFunLike.congr_fun h1 (m.norm g)
        have h3 : (m.normPow (nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd) (τ (m.norm g)) =
            m.normPow (nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd g := Units.ext <| by
          simp [hτ (m.norm g)]
        exact h3.symm.trans h2
      calc ((pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm (m.restrictKer χ)) *
            m.normPow (nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd) g)
          = χ (pr₁ g) * χ (τ (m.norm g)) := by
            rw [ContinuousMonoidHom.mul_apply, hpow]
            congr 1
            exact Units.ext <| by
              rw [pullback_apply, coe_compactQuasiCharEquivPontryaginDual_symm_apply,
                coe_restrictKer_apply]
        _ = χ ((pr₁ g : G) * τ (m.norm g)) := (map_mul χ _ _).symm
        _ = χ g := by rw [← hg]
    right_inv := fun ⟨s, η⟩ ↦ Prod.ext
      (by
        have hpr₁τ : pr₁.comp τ = 1 := ContinuousMonoidHom.ext fun u ↦ Subtype.ext <| by
          have h1 : (pr₁.comp τ) u = pr₁ (τ u) := rfl
          rw [h1, hpr₁_coe, hτ u, mul_inv_cancel]
          rfl
        have hcomp : ContinuousMonoidHom.comp
            (pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm η) * m.normPow s.toAdd) τ =
            nnrealUnitsQuasiCharEquiv.symm s := by
          ext u
          have hpr1 : pr₁ (τ u) = 1 := DFunLike.congr_fun hpr₁τ u
          have h0 : ContinuousMonoidHom.comp
              (pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm η) * m.normPow s.toAdd) τ u =
              pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm η) (τ u) *
                m.normPow s.toAdd (τ u) := rfl
          rw [h0, pullback_apply, hpr1, map_one, one_mul]
          have hm : m.normPow s.toAdd (τ u) = (m.normPow s.toAdd).comp τ u := rfl
          rw [hm, m.normPow_comp_section hτ, ofAdd_toAdd]
        change nnrealUnitsQuasiCharEquiv (ContinuousMonoidHom.comp
          (pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm η) * m.normPow s.toAdd) τ) = s
        rw [hcomp, ContinuousMulEquiv.apply_symm_apply])
      (by
        apply PontryaginDual.ext
        intro k
        apply Subtype.ext
        have hprk : pr₁ k = k := Subtype.ext <| by
          rw [hpr₁_coe]
          have hk : m.norm k = 1 := MonoidHom.mem_ker.mp k.2
          rw [hk, map_one, inv_one, mul_one]
        rw [coe_restrictKer_apply, ContinuousMonoidHom.mul_apply,
          m.normPow_apply_mem_ker _ (MonoidHom.mem_ker.mp k.2),
          mul_one, pullback_apply, hprk, coe_compactQuasiCharEquivPontryaginDual_symm_apply])
    map_mul' := fun χ ψ ↦ Prod.ext
      (nnrealUnitsQuasiCharEquiv.map_mul (χ.comp τ) (ψ.comp τ))
      (m.restrictKer.map_mul χ ψ)
    continuous_toFun := by
      have h1 : Continuous fun χ : QuasiCharacter G ↦ nnrealUnitsQuasiCharEquiv (pullback τ χ) :=
        nnrealUnitsQuasiCharEquiv.continuous.comp (pullback τ).continuous
      have h1' : Continuous fun χ : QuasiCharacter G ↦ nnrealUnitsQuasiCharEquiv (χ.comp τ) :=
        h1.congr fun χ ↦ congrArg nnrealUnitsQuasiCharEquiv
          (ContinuousMonoidHom.ext fun u ↦ pullback_apply τ χ u)
      exact h1'.prodMk m.restrictKer.continuous
    continuous_invFun :=
      ((pullback pr₁).continuous.comp
        (compactQuasiCharEquivPontryaginDual.symm.continuous.comp continuous_snd)).mul
        (m.continuous_normPow.comp (continuous_toAdd.comp continuous_fst)) }

/-- Evaluating `m.equivProdOfSection τ hτ` gives `(param (χ ∘ τ), m.restrictKer χ)`. -/
@[simp]
theorem equivProdOfSection_apply [IsTopologicalGroup G] (m : RealModulation G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m.norm) (χ : QuasiCharacter G) :
    m.equivProdOfSection τ hτ χ = (nnrealUnitsQuasiCharEquiv (χ.comp τ), m.restrictKer χ) := by
  rfl

/-- Evaluating `(m.equivProdOfSection τ hτ).symm` at `(s, 1)` gives `m.normPow s.toAdd`. -/
@[simp]
theorem equivProdOfSection_symm_apply_one [IsTopologicalGroup G] (m : RealModulation G)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ m.norm) (s : Multiplicative ℂ) :
    (m.equivProdOfSection τ hτ).symm (s, 1) = m.normPow s.toAdd := by
  apply (m.equivProdOfSection τ hτ).injective
  rw [ContinuousMulEquiv.apply_symm_apply, equivProdOfSection_apply, m.normPow_comp_section hτ,
    ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply, m.restrictKer_normPow]

/-- Two quasi-characters agree on `G¹` if and only if they differ by a unique `m.normPow s`. -/
theorem existsUnique_mul_normPow_of_restrictKer_eq [IsTopologicalGroup G] (m : RealModulation G)
    {χ ψ : QuasiCharacter G} (h : m.restrictKer ψ = m.restrictKer χ) :
    ∃! s : ℂ, ψ = χ * m.normPow s := by
  obtain ⟨τ, hτ⟩ := m.exists_section
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht ↦ ?_
  · let e := m.equivProdOfSection τ hτ
    refine ⟨((e (χ⁻¹ * ψ)).1).toAdd, ?_⟩
    have hker : m.restrictKer (χ⁻¹ * ψ) = 1 := by
      rw [map_mul, map_inv, h, inv_mul_cancel]
    have hpair : e (χ⁻¹ * ψ) = ((e (χ⁻¹ * ψ)).1, 1) := by
      refine Prod.ext rfl ?_
      rw [m.equivProdOfSection_apply]
      exact hker
    have hinv := congrArg e.symm hpair
    rw [e.symm_apply_apply] at hinv
    have hsymm : e.symm ((e (χ⁻¹ * ψ)).1, 1) = m.normPow (e (χ⁻¹ * ψ)).1.toAdd :=
      m.equivProdOfSection_symm_apply_one τ hτ (e (χ⁻¹ * ψ)).1
    rw [hsymm] at hinv
    calc ψ = χ * (χ⁻¹ * ψ) := (mul_inv_cancel_left χ ψ).symm
      _ = χ * m.normPow (e (χ⁻¹ * ψ)).1.toAdd := by rw [← hinv]
  · have hmul : χ * m.normPow s = χ * m.normPow t := hs.symm.trans ht
    have hcancel : m.normPow s = m.normPow t := by
      simpa using congrArg (χ⁻¹ * ·) hmul
    exact m.normPow_injective hcancel

/-- The canonical coordinate parameter `s : ℂ` sending `χ` to `ψ = χ * |·|^s`, defined when
`m.restrictKer ψ = m.restrictKer χ` (and `0` otherwise). -/
def diffParam [IsTopologicalGroup G] (m : RealModulation G) (χ ψ : QuasiCharacter G) : ℂ := by
  classical
  exact if h : m.restrictKer ψ = m.restrictKer χ then
    (m.existsUnique_mul_normPow_of_restrictKer_eq h).choose
  else 0

/-- When `ψ` and `χ` agree on `G¹`, `ψ = χ * m.normPow (m.diffParam χ ψ)`. -/
theorem mul_normPow_diffParam [IsTopologicalGroup G] (m : RealModulation G)
    {χ ψ : QuasiCharacter G} (h : m.restrictKer ψ = m.restrictKer χ) :
    χ * m.normPow (m.diffParam χ ψ) = ψ := by
  classical
  have hdef : m.diffParam χ ψ = (m.existsUnique_mul_normPow_of_restrictKer_eq h).choose :=
    dite_eq_left h
  rw [hdef]
  exact (m.existsUnique_mul_normPow_of_restrictKer_eq h).choose_spec.1.symm

/-- `m.diffParam χ (χ * m.normPow s) = s`. -/
@[simp]
theorem diffParam_mul_normPow [IsTopologicalGroup G] (m : RealModulation G)
    (χ : QuasiCharacter G) (s : ℂ) :
    m.diffParam χ (χ * m.normPow s) = s := by
  classical
  have h : m.restrictKer (χ * m.normPow s) = m.restrictKer χ := by
    rw [map_mul, m.restrictKer_normPow, mul_one]
  have hdef : m.diffParam χ (χ * m.normPow s) =
      (m.existsUnique_mul_normPow_of_restrictKer_eq h).choose :=
    dite_eq_left h
  rw [hdef]
  exact ((m.existsUnique_mul_normPow_of_restrictKer_eq h).choose_spec.2 s rfl).symm

/-- `m.diffParam χ χ = 0`. -/
@[simp]
theorem diffParam_self [IsTopologicalGroup G] (m : RealModulation G) (χ : QuasiCharacter G) :
    m.diffParam χ χ = 0 := by
  have h0 : χ * m.normPow 0 = χ := by rw [m.normPow_zero]; exact mul_one χ
  calc m.diffParam χ χ = m.diffParam χ (χ * m.normPow 0) := by rw [h0]
    _ = 0 := m.diffParam_mul_normPow χ 0

/-- `m.diffParam` is continuous on the fiber `{ψ | m.restrictKer ψ = m.restrictKer χ}`. -/
private theorem continuousOn_diffParam [IsTopologicalGroup G] (m : RealModulation G)
    (χ : QuasiCharacter G) :
    ContinuousOn (m.diffParam χ) {ψ | m.restrictKer ψ = m.restrictKer χ} := by
  obtain ⟨τ, hτ⟩ := m.exists_section
  have hcomp_cont : Continuous fun ψ : QuasiCharacter G ↦ pullback τ (χ⁻¹ * ψ) :=
    (pullback τ).continuous.comp ((continuous_const (y := χ⁻¹)).mul continuous_id)
  have hcont : Continuous fun ψ : QuasiCharacter G ↦
      (nnrealUnitsQuasiCharEquiv (pullback τ (χ⁻¹ * ψ))).toAdd :=
    continuous_toAdd.comp <| nnrealUnitsQuasiCharEquiv.continuous.comp hcomp_cont
  refine hcont.continuousOn.congr fun ψ hψ ↦ ?_
  have hmul : χ⁻¹ * ψ = m.normPow (m.diffParam χ ψ) := by
    have h1 := m.mul_normPow_diffParam hψ
    calc χ⁻¹ * ψ = χ⁻¹ * (χ * m.normPow (m.diffParam χ ψ)) := by rw [h1]
      _ = m.normPow (m.diffParam χ ψ) := inv_mul_cancel_left _ _
  have hpull_eq : pullback τ (χ⁻¹ * ψ) = (χ⁻¹ * ψ).comp τ :=
    ContinuousMonoidHom.ext fun u ↦ pullback_apply _ _ _
  dsimp only
  rw [hpull_eq, hmul, m.normPow_comp_section hτ, ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- The canonical chart on `QuasiCharacter G` centered at `χ`, identifying the fiber
`{ψ | m.restrictKer ψ = m.restrictKer χ}` with `ℂ` via `s ↦ χ * m.normPow s`. -/
def chart [IsTopologicalGroup G] (m : RealModulation G) (χ : QuasiCharacter G) :
    OpenPartialHomeomorph (QuasiCharacter G) ℂ where
  toFun := m.diffParam χ
  invFun := fun s ↦ χ * m.normPow s
  source := {ψ | m.restrictKer ψ = m.restrictKer χ}
  target := Set.univ
  map_source' := fun _ _ ↦ Set.mem_univ _
  map_target' := fun s _ ↦ by
    change m.restrictKer (χ * m.normPow s) = m.restrictKer χ
    rw [map_mul, m.restrictKer_normPow, mul_one]
  left_inv' := fun _ hψ ↦ m.mul_normPow_diffParam hψ
  right_inv' := fun s _ ↦ m.diffParam_mul_normPow χ s
  open_source := by
    have : CompactSpace m.norm.ker := m.compact_ker
    exact (isOpen_discrete {m.restrictKer χ}).preimage m.restrictKer.continuous
  open_target := isOpen_univ
  continuousOn_toFun := m.continuousOn_diffParam χ
  continuousOn_invFun := (continuous_const.mul m.continuous_normPow).continuousOn

/-- The source of `m.chart χ` is the fiber `{ψ | m.restrictKer ψ = m.restrictKer χ}`. -/
@[simp]
theorem chart_source [IsTopologicalGroup G] (m : RealModulation G) (χ : QuasiCharacter G) :
    (m.chart χ).source = {ψ | m.restrictKer ψ = m.restrictKer χ} := by
  rfl

/-- The target of `m.chart χ` is all of `ℂ`. -/
@[simp]
theorem chart_target [IsTopologicalGroup G] (m : RealModulation G) (χ : QuasiCharacter G) :
    (m.chart χ).target = Set.univ := by
  rfl

/-- The inverse of `m.chart χ` sends `s` to `χ * m.normPow s`. -/
@[simp]
theorem chart_symm_apply [IsTopologicalGroup G] (m : RealModulation G) (χ : QuasiCharacter G)
    (s : ℂ) :
    (m.chart χ).symm s = χ * m.normPow s := by
  rfl

/-- Applying `m.chart χ` to `χ * m.normPow s` recovers `s`. -/
@[simp]
theorem chart_apply_mul_normPow [IsTopologicalGroup G] (m : RealModulation G)
    (χ : QuasiCharacter G) (s : ℂ) :
    m.chart χ (χ * m.normPow s) = s :=
  m.diffParam_mul_normPow χ s

/-- Applying `m.chart χ` at its basepoint `χ` gives `0`. -/
@[simp]
theorem chart_apply_self [IsTopologicalGroup G] (m : RealModulation G) (χ : QuasiCharacter G) :
    m.chart χ χ = 0 :=
  m.diffParam_self χ

/-- The canonical section-independent `ChartedSpace ℂ` structure on `QuasiCharacter G`. -/
@[instance_reducible]
def chartedSpace [IsTopologicalGroup G] (m : RealModulation G) :
    ChartedSpace ℂ (QuasiCharacter G) where
  atlas := Set.range m.chart
  chartAt := m.chart
  mem_chart_source := fun _ ↦ rfl
  chart_mem_atlas := fun χ ↦ ⟨χ, rfl⟩

/-- The preferred chart at `χ` in `m.chartedSpace` is `m.chart χ`. -/
@[simp]
theorem chartAt_chartedSpace [IsTopologicalGroup G] (m : RealModulation G)
    (χ : QuasiCharacter G) :
    @chartAt ℂ _ (QuasiCharacter G) _ m.chartedSpace χ = m.chart χ := by
  rfl

/-- The canonical atlas on `QuasiCharacter G` makes it a complex 1-manifold (`C^ω` over `𝓘(ℂ)`):
chart transitions are complex translations `s ↦ s₀ + s`. -/
theorem isManifold [IsTopologicalGroup G] (m : RealModulation G) :
    let _ := m.chartedSpace
    IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω (QuasiCharacter G) ?_
  rintro _ _ ⟨χ₁, rfl⟩ ⟨χ₂, rfl⟩
  by_cases hker : m.restrictKer χ₁ = m.restrictKer χ₂
  · have heq : Set.EqOn ((m.chart χ₁).symm.trans (m.chart χ₂))
        (fun s : ℂ ↦ m.diffParam χ₂ χ₁ + s) ((m.chart χ₁).symm.trans (m.chart χ₂)).source := by
      intro s _
      change m.diffParam χ₂ (χ₁ * m.normPow s) = m.diffParam χ₂ χ₁ + s
      have h1 : χ₁ = χ₂ * m.normPow (m.diffParam χ₂ χ₁) := (m.mul_normPow_diffParam hker).symm
      have hprod : χ₁ * m.normPow s = χ₂ * m.normPow (m.diffParam χ₂ χ₁ + s) := by
        calc χ₁ * m.normPow s
            = (χ₂ * m.normPow (m.diffParam χ₂ χ₁)) * m.normPow s :=
                congrArg (· * m.normPow s) h1
          _ = χ₂ * (m.normPow (m.diffParam χ₂ χ₁) * m.normPow s) :=
                mul_assoc χ₂ (m.normPow (m.diffParam χ₂ χ₁)) (m.normPow s)
          _ = χ₂ * m.normPow (m.diffParam χ₂ χ₁ + s) := by rw [m.normPow_add]
      rw [hprod]
      exact m.diffParam_mul_normPow χ₂ (m.diffParam χ₂ χ₁ + s)
    exact ((contDiff_const.add contDiff_id).contDiffOn).congr fun s hs ↦ heq (by simpa using hs)
  · have hempty : ((m.chart χ₁).symm.trans (m.chart χ₂)).source = ∅ := by
      ext s
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        chart_target, chart_source, Set.mem_inter_iff, Set.mem_univ, Set.mem_preimage,
        chart_symm_apply, Set.mem_ofPred_eq, map_mul, restrictKer_normPow, mul_one, true_and,
        Set.mem_empty_iff_false, iff_false]
      exact hker
    have hpre : (𝓘(ℂ).symm ⁻¹' ((m.chart χ₁).symm.trans (m.chart χ₂)).source ∩ Set.range 𝓘(ℂ)) =
        ∅ := by
      rw [hempty]
      simp
    rw [hpre]
    exact contDiffOn_empty

/-- Any subset of `QuasiCharacter G` depending only on restriction to `G¹` is open. -/
theorem isOpen_of_depends_on_ker (m : RealModulation G) {S : Set (QuasiCharacter G)}
    (hS : ∀ χ ψ : QuasiCharacter G, m.restrictKer χ = m.restrictKer ψ → χ ∈ S → ψ ∈ S) :
    IsOpen S := by
  have : CompactSpace m.norm.ker := m.compact_ker
  have hpre : S = m.restrictKer ⁻¹' (m.restrictKer '' S) := by
    ext χ
    exact ⟨fun hχ ↦ ⟨χ, hχ, rfl⟩, fun ⟨ψ, hψ, h⟩ ↦ hS ψ χ h hψ⟩
  rw [hpre]
  exact (isOpen_discrete _).preimage m.restrictKer.continuous

/-- Any subset of `QuasiCharacter G` depending only on restriction to `G¹` is closed. -/
theorem isClosed_of_depends_on_ker (m : RealModulation G) {S : Set (QuasiCharacter G)}
    (hS : ∀ χ ψ : QuasiCharacter G, m.restrictKer χ = m.restrictKer ψ → χ ∈ S → ψ ∈ S) :
    IsClosed S := by
  rw [← isOpen_compl_iff]
  exact m.isOpen_of_depends_on_ker fun χ ψ h hχ hψ ↦ hχ (hS ψ χ h.symm hψ)

/-- Fixing a continuous homomorphic section `τ : ℝ>0 →ₜ* G` induces a biholomorphism
`QuasiCharacter G ≃ₘ^ω ℂ × PontryaginDual G¹`. -/
def biholomorphOfSection [IsTopologicalGroup G] (m : RealModulation G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m.norm) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (QuasiCharacter G) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂ × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker) := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := m.isManifold
  let e := m.equivProdOfSection τ hτ
  let toE : QuasiCharacter G ≃ (ℂ × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker) :=
    e.toEquiv.trans (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
  refine
    { toEquiv := toE
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · refine contMDiff_to_prodDiscrete_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_toAdd.prodMap continuous_id).comp e.continuous
    · intro χ
      have hchart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (m.chart χ) χ :=
        (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := χ)).contMDiffAt
          ((m.chart χ).open_source.mem_nhds rfl)
      have hconst : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
          (fun ψ : QuasiCharacter G ↦ (e χ).1.toAdd + m.chart χ ψ) χ :=
        contMDiffAt_const.add hchart
      refine hconst.congr_of_eventuallyEq ?_
      filter_upwards [(m.chart χ).open_source.mem_nhds rfl] with ψ hψ
      have hψeq : ψ = χ * m.normPow (m.diffParam χ ψ) := (m.mul_normPow_diffParam hψ).symm
      have hnp : (e (m.normPow (m.diffParam χ ψ))).1 = .ofAdd (m.diffParam χ ψ) := by
        rw [m.equivProdOfSection_apply, m.normPow_comp_section hτ,
          ContinuousMulEquiv.apply_symm_apply]
      have hprod : (e ψ).1 = (e χ).1 * .ofAdd (m.diffParam χ ψ) := by
        conv_lhs => rw [hψeq]
        rw [map_mul, Prod.fst_mul, hnp]
      change (e ψ).1.toAdd = (e χ).1.toAdd + m.diffParam χ ψ
      rw [hprod, toAdd_mul, toAdd_ofAdd]
  · refine contMDiff_from_prodDiscrete_iff.mpr fun η s₀ ↦ ?_
    let χ₀ : QuasiCharacter G := e.symm (1, η)
    have hsymm_cont : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (m.chart χ₀).symm s₀ :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := χ₀)).contMDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ s₀))
    refine hsymm_cont.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    change e.symm (.ofAdd s, η) = χ₀ * m.normPow s
    apply e.injective
    rw [e.apply_symm_apply, map_mul]
    have h1 : e χ₀ = (1, η) := e.apply_symm_apply (1, η)
    have h2 : e (m.normPow s) = (.ofAdd s, 1) := by
      rw [m.equivProdOfSection_apply, m.normPow_comp_section hτ,
        ContinuousMulEquiv.apply_symm_apply, m.restrictKer_normPow]
    rw [h1, h2]
    simp

/-- Evaluating `m.biholomorphOfSection τ hτ` gives `(param(χ ∘ τ), m.restrictKer χ)`. -/
theorem biholomorphOfSection_apply [IsTopologicalGroup G] (m : RealModulation G)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ m.norm) (χ : QuasiCharacter G) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    m.biholomorphOfSection τ hτ χ =
      ((nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd, m.restrictKer χ) := by
  rfl

/-- Evaluating `(m.biholomorphOfSection τ hτ).symm` on `(s, 1)` gives `m.normPow s`. -/
theorem biholomorphOfSection_symm_apply_one [IsTopologicalGroup G] (m : RealModulation G)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ m.norm) (s : ℂ) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (m.biholomorphOfSection τ hτ).symm (s, 1) = m.normPow s := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  apply (m.biholomorphOfSection τ hτ).injective
  rw [Diffeomorph.coe_toEquiv]
  change (m.biholomorphOfSection τ hτ) ((m.biholomorphOfSection τ hτ).symm (s, 1)) = _
  rw [Diffeomorph.apply_symm_apply, biholomorphOfSection_apply, m.normPow_comp_section hτ,
    ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd, m.restrictKer_normPow]

/-! #### Quotient descent along a subgroup of `G¹` -/

/-- A subgroup `K ≤ G¹` of an `ℝ>0`-modulated group `G` induces an `ℝ>0`-modulation on `G ⧸ K`. -/
def quotientModulation (m : RealModulation G) (K : Subgroup G)
    (hK : K ≤ m.norm.ker) : RealModulation (G ⧸ K) where
  norm := m.norm.quotientLift K hK
  compact_ker := by
    have : CompactSpace m.norm.ker := m.compact_ker
    let q : m.norm.ker → (m.norm.quotientLift K hK).ker :=
      fun x ↦ ⟨QuotientGroup.mk (x : G), by
        change (m.norm.quotientLift K hK) (QuotientGroup.mk (x : G)) = 1
        rw [ContinuousMonoidHom.quotientLift_mk]
        exact MonoidHom.mem_ker.mp x.2⟩
    have hq_cont : Continuous q :=
      (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
    have hq_surj : Function.Surjective q := by
      rintro ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have hg : g ∈ m.norm.ker := by
        have hy' : (m.norm.quotientLift K hK) (QuotientGroup.mk g) = 1 :=
          MonoidHom.mem_ker.mp hy
        rwa [ContinuousMonoidHom.quotientLift_mk] at hy'
      exact ⟨⟨g, hg⟩, rfl⟩
    have hrange : Set.range q = Set.univ := hq_surj.range_eq
    exact isCompact_univ_iff.mp (hrange ▸ isCompact_range hq_cont)
  exists_section := by
    obtain ⟨τ, hτ⟩ := m.exists_section
    refine ⟨(K.quotientMkContinuousMonoidHom).comp τ, fun u ↦ ?_⟩
    have hcomp : (K.quotientMkContinuousMonoidHom.comp τ) u = QuotientGroup.mk (τ u) := by
      change K.quotientMkContinuousMonoidHom (τ u) = _
      exact Subgroup.quotientMkContinuousMonoidHom_apply K (τ u)
    rw [hcomp, ContinuousMonoidHom.quotientLift_mk, hτ u]

/-- The norm of `m.quotientModulation K hK` evaluated on a coset `QuotientGroup.mk g` is
`m.norm g`. -/
@[simp]
theorem quotientModulation_norm_mk (m : RealModulation G)
    (K : Subgroup G) (hK : K ≤ m.norm.ker) (g : G) :
    (m.quotientModulation K hK).norm (QuotientGroup.mk g) = m.norm g :=
  ContinuousMonoidHom.quotientLift_mk _ _ _ g

/-- The locus of quasi-characters of `G` trivial on a subgroup `K ≤ G¹` is open in
`QuasiCharacter G`. -/
theorem isOpen_trivialOn_of_le_ker (m : RealModulation G) (K : Subgroup G) (hK : K ≤ m.norm.ker) :
    IsOpen {χ : QuasiCharacter G | ∀ k ∈ K, χ k = 1} := by
  refine m.isOpen_of_depends_on_ker fun χ ψ h hχ k hk ↦ ?_
  have h1 := congrArg (fun η : PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker ↦
    ((η ⟨k, hK hk⟩ : Circle) : ℂ)) h
  apply Units.ext
  have h2 : (ψ k : ℂ) = (χ k : ℂ) := by
    simpa only [coe_restrictKer_apply] using h1.symm
  rw [h2, hχ k hk, Units.val_one]

/-- Pulling back quasi-characters along `G → G ⧸ K` (for `K ≤ G¹`) is a biholomorphism from
`QuasiCharacter (G ⧸ K)` onto the open submanifold `{χ : QuasiCharacter G | ∀ k ∈ K, χ k = 1}`. -/
def quotientPullbackBiholomorph [IsTopologicalGroup G] (m : RealModulation G) (K : Subgroup G)
    (hK : K ≤ m.norm.ker) :
    let _ := m.chartedSpace
    let _ := (m.quotientModulation K hK).chartedSpace
    (QuasiCharacter (G ⧸ K)) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (⟨{χ : QuasiCharacter G | ∀ k ∈ K, χ k = 1}, m.isOpen_trivialOn_of_le_ker K hK⟩ :
        TopologicalSpace.Opens (QuasiCharacter G)) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := m.isManifold
  let mQ := m.quotientModulation K hK
  let _ : ChartedSpace ℂ (QuasiCharacter (G ⧸ K)) := mQ.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter (G ⧸ K)) := mQ.isManifold
  let U : TopologicalSpace.Opens (QuasiCharacter G) :=
    ⟨{χ : QuasiCharacter G | ∀ k ∈ K, χ k = 1}, m.isOpen_trivialOn_of_le_ker K hK⟩
  let qHom : G →ₜ* G ⧸ K := K.quotientMkContinuousMonoidHom
  have hpull_mem (η : QuasiCharacter (G ⧸ K)) : pullback qHom η ∈ U := by
    intro k hk
    rw [pullback_apply]
    have hq : qHom k = (QuotientGroup.mk k : G ⧸ K) :=
      Subgroup.quotientMkContinuousMonoidHom_apply K k
    rw [hq, (QuotientGroup.eq_one_iff k).mpr hk, map_one]
  let toU : QuasiCharacter (G ⧸ K) → U := fun η ↦ ⟨pullback qHom η, hpull_mem η⟩
  let invU : U → QuasiCharacter (G ⧸ K) := fun χ ↦
    χ.1.quotientLift K (fun k hk ↦ MonoidHom.mem_ker.mpr (χ.2 k hk))
  have hleft : Function.LeftInverse invU toU := fun η ↦
    ContinuousMonoidHom.ext fun x ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have h1 : (invU (toU η)) (QuotientGroup.mk g) = (toU η).1 g :=
        ContinuousMonoidHom.quotientLift_mk _ _ _ g
      have h2 : (toU η).1 g = pullback qHom η g := rfl
      rw [h1, h2, pullback_apply, Subgroup.quotientMkContinuousMonoidHom_apply]
  have hright : Function.RightInverse invU toU := fun χ ↦
    Subtype.ext <| ContinuousMonoidHom.ext fun g ↦ by
      have h1 : (toU (invU χ)).1 g = pullback qHom (invU χ) g := rfl
      rw [h1, pullback_apply, Subgroup.quotientMkContinuousMonoidHom_apply]
      exact ContinuousMonoidHom.quotientLift_mk _ _ _ g
  have hnormPow (s : ℂ) : pullback qHom (mQ.normPow s) = m.normPow s :=
    ContinuousMonoidHom.ext fun g ↦ Units.ext <| by
      rw [pullback_apply, coe_normPow_apply, coe_normPow_apply]
      have hq : qHom g = (QuotientGroup.mk g : G ⧸ K) :=
        Subgroup.quotientMkContinuousMonoidHom_apply K g
      rw [hq, m.quotientModulation_norm_mk K hK]
  let eEquiv : QuasiCharacter (G ⧸ K) ≃ U := ⟨toU, invU, hleft, hright⟩
  refine
    { toEquiv := eEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · refine (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp fun η ↦ ?_
    have hpull_eq : (Subtype.val ∘ ⇑eEquiv) = pullback qHom := rfl
    rw [hpull_eq, contMDiffAt_iff]
    refine ⟨(pullback qHom).continuous.continuousAt, ?_⟩
    have hmaps : ∀ s : ℂ,
        extChartAt 𝓘(ℂ) (pullback qHom η) (pullback qHom ((extChartAt 𝓘(ℂ) η).symm s)) = s := by
      intro s
      change m.diffParam (pullback qHom η) (pullback qHom (η * mQ.normPow s)) = s
      rw [map_mul, hnormPow, m.diffParam_mul_normPow]
    exact contDiffWithinAt_id.congr (fun s _ ↦ hmaps s) (hmaps _)
  · intro χ
    have hval_cont : Continuous invU := by
      let _ : CompactSpace m.norm.ker := m.compact_ker
      obtain ⟨τ, hτ⟩ := m.exists_section
      have hlc_nn : LocallyCompactSpace ℝ≥0ˣ :=
        expNNRealUnitsEquiv.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
      let _ : LocallyCompactSpace ℝ≥0ˣ := hlc_nn
      let _ : LocallyCompactSpace G :=
        (m.splitOfSection τ hτ).toHomeomorph.isOpenEmbedding.locallyCompactSpace
      have hopen : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ K) :=
        QuotientGroup.isOpenQuotientMap_mk (N := K)
      refine ContinuousMonoidHom.continuous_of_continuous_uncurry (fun u : U ↦ invU u) ?_
      have hprod_open : IsOpenQuotientMap
          (Prod.map (id : U → U) (QuotientGroup.mk : G → G ⧸ K)) :=
        IsOpenQuotientMap.id.prodMap hopen
      rw [← IsOpenQuotientMap.continuous_comp_iff hprod_open]
      have hcomp : Function.uncurry (fun u : U ↦ ⇑(invU u)) ∘
          Prod.map (id : U → U) (QuotientGroup.mk : G → G ⧸ K) =
          fun p : U × G ↦ p.1.1 p.2 := by
        ext ⟨u, g⟩
        exact congrArg Units.val (ContinuousMonoidHom.quotientLift_mk u.1 K
          (fun k hk ↦ MonoidHom.mem_ker.mpr (u.2 k hk)) g)
      rw [hcomp]
      exact (ContinuousEval.continuous_eval (F := QuasiCharacter G) (X := G) (Y := ℂˣ)).comp
        (continuous_subtype_val.prodMap continuous_id)
    rw [contMDiffAt_iff]
    refine ⟨hval_cont.continuousAt, ?_⟩
    have hinv_formula (s : ℂ) (hs : χ.1 * m.normPow s ∈ U) :
        invU ⟨χ.1 * m.normPow s, hs⟩ = invU χ * mQ.normPow s := by
      have hinj : Function.Injective toU := hleft.injective
      exact hinj <| Subtype.ext <| by
        have hr1 : (toU (invU ⟨χ.1 * m.normPow s, hs⟩)).1 = χ.1 * m.normPow s :=
          congrArg Subtype.val (hright ⟨χ.1 * m.normPow s, hs⟩)
        have hr2 : (toU (invU χ)).1 = χ.1 := congrArg Subtype.val (hright χ)
        rw [hr1]
        change χ.1 * m.normPow s = pullback qHom (invU χ * mQ.normPow s)
        rw [map_mul, hnormPow]
        exact congrArg (· * m.normPow s) hr2.symm
    have hsub_source : ∀ s : ℂ, χ.1 * m.normPow s ∈ U := by
      intro s k hk
      rw [ContinuousMonoidHom.mul_apply, χ.2 k hk, m.normPow_apply_mem_ker s (hK hk), one_mul]
    have htarget : ∀ᶠ s in 𝓝[Set.range 𝓘(ℂ)] extChartAt 𝓘(ℂ) χ χ,
        extChartAt 𝓘(ℂ) (invU χ) (invU ((extChartAt 𝓘(ℂ) χ).symm s)) = s := by
      have hsrc : ((m.chart χ.1).subtypeRestr ⟨χ⟩).target ∈
          𝓝[Set.range 𝓘(ℂ)] extChartAt 𝓘(ℂ) χ χ := by
        have hmem : extChartAt 𝓘(ℂ) χ χ ∈ ((m.chart χ.1).subtypeRestr ⟨χ⟩).target :=
          (m.chart χ.1).map_subtype_source ⟨χ⟩ (mem_chart_source _ _)
        exact nhdsWithin_le_nhds (((m.chart χ.1).subtypeRestr ⟨χ⟩).open_target.mem_nhds hmem)
      filter_upwards [hsrc] with s hs
      have hval_eq : (((extChartAt 𝓘(ℂ) χ).symm s : U) : QuasiCharacter G) =
          χ.1 * m.normPow s := by
        have h1 : (chartAt ℂ χ).symm s = (extChartAt 𝓘(ℂ) χ).symm s := rfl
        have h2 : (((chartAt ℂ χ).symm s : U) : QuasiCharacter G) = (m.chart χ.1).symm s :=
          OpenPartialHomeomorph.subtypeRestr_symm_apply (m.chart χ.1) ⟨χ⟩ hs
        rw [← h1, h2, chart_symm_apply]
      have hsub_eq : (extChartAt 𝓘(ℂ) χ).symm s = ⟨χ.1 * m.normPow s, hsub_source s⟩ :=
        Subtype.ext hval_eq
      rw [hsub_eq, hinv_formula s (hsub_source s)]
      change mQ.diffParam (invU χ) (invU χ * mQ.normPow s) = s
      exact mQ.diffParam_mul_normPow (invU χ) s
    change ContDiffWithinAt ℂ ω
      (fun s : ℂ ↦ extChartAt 𝓘(ℂ) (eEquiv.symm χ) (eEquiv.symm ((extChartAt 𝓘(ℂ) χ).symm s)))
      (Set.range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) χ χ)
    exact (contDiffWithinAt_id).congr_of_eventuallyEq htarget (by
      have h0 : eEquiv.symm ((extChartAt 𝓘(ℂ) χ).symm (extChartAt 𝓘(ℂ) χ χ)) = invU χ := by
        have hleft_inv : (extChartAt 𝓘(ℂ) χ).symm (extChartAt 𝓘(ℂ) χ χ) = χ :=
          (extChartAt 𝓘(ℂ) χ).left_inv (mem_extChartAt_source χ)
        rw [hleft_inv]
        rfl
      rw [h0]
      change mQ.diffParam (invU χ) (invU χ) = m.diffParam χ.1 χ.1
      rw [mQ.diffParam_self, m.diffParam_self])

/-- Evaluating `m.quotientPullbackBiholomorph K hK` is pullback along `QuotientGroup.mk`. -/
@[simp]
theorem coe_quotientPullbackBiholomorph_apply [IsTopologicalGroup G] (m : RealModulation G)
    (K : Subgroup G) (hK : K ≤ m.norm.ker) (η : QuasiCharacter (G ⧸ K)) (g : G) :
    let _ := m.chartedSpace
    let _ := (m.quotientModulation K hK).chartedSpace
    ((m.quotientPullbackBiholomorph K hK η : QuasiCharacter G) g) = η (QuotientGroup.mk g) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  let _ := (m.quotientModulation K hK).chartedSpace
  change (pullback K.quotientMkContinuousMonoidHom η) g = η (QuotientGroup.mk g)
  rw [pullback_apply, Subgroup.quotientMkContinuousMonoidHom_apply]

/-! #### Norm-preserving pullbacks are local biholomorphisms -/

/-- Pullback along a norm-preserving continuous homomorphism between `ℝ>0`-modulated groups is a
local biholomorphism (`IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω`). -/
theorem isLocalDiffeomorph_pullback {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (mG : RealModulation G) (mH : RealModulation H) (f : G →ₜ* H)
    (hf : ∀ g : G, mH.norm (f g) = mG.norm g) :
    let _ := mH.chartedSpace
    let _ := mG.chartedSpace
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (pullback f) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := mG.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := mG.isManifold
  let _ : ChartedSpace ℂ (QuasiCharacter H) := mH.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter H) := mH.isManifold
  have hnp (s : ℂ) : pullback f (mH.normPow s) = mG.normPow s :=
    ContinuousMonoidHom.ext fun g ↦ Units.ext <| by simp [pullback_apply, hf g]
  exact fun χ ↦ by
    let Φ : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) (QuasiCharacter H) (QuasiCharacter G) ω :=
      { toFun := fun ψ ↦ pullback f χ * mG.normPow (mH.diffParam χ ψ)
        invFun := fun η ↦ χ * mH.normPow (mG.diffParam (pullback f χ) η)
        source := (mH.chart χ).source
        target := (mG.chart (pullback f χ)).source
        map_source' := fun ψ _ ↦ by
          change mG.restrictKer (pullback f χ * mG.normPow (mH.diffParam χ ψ)) =
            mG.restrictKer (pullback f χ)
          rw [map_mul, mG.restrictKer_normPow, mul_one]
        map_target' := fun η _ ↦ by
          change mH.restrictKer (χ * mH.normPow (mG.diffParam (pullback f χ) η)) = mH.restrictKer χ
          rw [map_mul, mH.restrictKer_normPow, mul_one]
        left_inv' := fun ψ hψ ↦ by
          rw [mG.diffParam_mul_normPow]
          exact mH.mul_normPow_diffParam hψ
        right_inv' := fun η hη ↦ by
          rw [mH.diffParam_mul_normPow]
          exact mG.mul_normPow_diffParam hη
        open_source := (mH.chart χ).open_source
        open_target := (mG.chart (pullback f χ)).open_source
        contMDiffOn_toFun := by
          have hcomp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
              ((mG.chart (pullback f χ)).symm ∘ mH.chart χ) (mH.chart χ).source :=
            (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := pullback f χ)).comp
              (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := χ)) (fun _ _ ↦ Set.mem_univ _)
          exact hcomp
        contMDiffOn_invFun := by
          have hcomp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
              ((mH.chart χ).symm ∘ mG.chart (pullback f χ)) (mG.chart (pullback f χ)).source :=
            (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := χ)).comp
              (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := pullback f χ))
              (fun _ _ ↦ Set.mem_univ _)
          exact hcomp }
    have heq : Set.EqOn (pullback f) Φ Φ.source := by
      intro ψ hψ
      have hψ' : ψ = χ * mH.normPow (mH.diffParam χ ψ) := (mH.mul_normPow_diffParam hψ).symm
      change pullback f ψ = pullback f χ * mG.normPow (mH.diffParam χ ψ)
      rw [hψ', map_mul, hnp, mH.diffParam_mul_normPow]
    exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ)
      (by change mH.restrictKer χ = mH.restrictKer χ; rfl) heq

end RealModulation

/-! ### Finite-index open-subgroup extension for `PontryaginDual` and pullback surjectivity -/

/-- The unit circle is divisible: for every `z : Circle` and every `m > 0`, there is `w : Circle`
with `w ^ m = z`. -/
private theorem circle_exists_pow_eq (z : Circle) {m : ℕ} (hm : 0 < m) :
    ∃ w : Circle, w ^ m = z := by
  refine ⟨Circle.exp (Complex.arg (z : ℂ) / m), Subtype.ext ?_⟩
  rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : (m : ℂ) * (↑(Complex.arg (z : ℂ) / (m : ℝ)) * Complex.I) =
      ↑(Complex.arg (z : ℂ)) * Complex.I := by
    push_cast
    field_simp [hm_ne]
  rw [harg]
  have hnorm := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hnorm
  exact hnorm

/-- Extending a circle character by one element `g` of finite order modulo `H`. -/
private theorem exists_monoidHom_circle_extend_one {K : Type*} [CommGroup K]
    (H : Subgroup K) (g : K) (hg : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ H) (φ : H →* Circle) :
    ∃ Φ : (H ⊔ Subgroup.zpowers g : Subgroup K) →* Circle,
      ∀ x : H, Φ ⟨x.1, Subgroup.mem_sup_left x.2⟩ = φ x := by
  classical
  let m : ℕ := Nat.find hg
  have hm_spec : 0 < m ∧ g ^ m ∈ H := Nat.find_spec hg
  have hm_pos : 0 < m := hm_spec.1
  have hgm : g ^ m ∈ H := hm_spec.2
  have hm_min : ∀ n : ℕ, 0 < n → g ^ n ∈ H → m ≤ n := fun n hn hgn ↦ Nat.find_min' hg ⟨hn, hgn⟩
  have hdvd_iff (k : ℤ) : g ^ k ∈ H ↔ (m : ℤ) ∣ k := by
    constructor
    · intro hgk
      let r : ℤ := k % (m : ℤ)
      let q : ℤ := k / (m : ℤ)
      have hdiv : (m : ℤ) * q + r = k := Int.mul_ediv_add_emod k (m : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hm_pos.ne')
      have hr_lt : r < (m : ℤ) := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hm_pos)
      have hgr : g ^ r ∈ H := by
        have h1 : g ^ r = g ^ k * ((g ^ m) ^ q)⁻¹ := by
          rw [← zpow_natCast g m, ← zpow_mul, ← zpow_neg, ← zpow_add]
          congr 1
          linarith
        rw [h1]
        exact H.mul_mem hgk (H.inv_mem (H.zpow_mem hgm q))
      have hr0 : r = 0 := by
        by_contra hne
        have hr_pos : 0 < r.toNat := by omega
        have hgr_nat : g ^ r.toNat ∈ H := by
          rwa [← zpow_natCast, Int.toNat_of_nonneg hr_nonneg]
        have := hm_min r.toNat hr_pos hgr_nat
        omega
      exact Int.dvd_of_emod_eq_zero hr0
    · rintro ⟨q, rfl⟩
      rw [zpow_mul, zpow_natCast]
      exact H.zpow_mem hgm q
  obtain ⟨w, hw⟩ := circle_exists_pow_eq (φ ⟨g ^ m, hgm⟩) hm_pos
  have hmem_sup (x : (H ⊔ Subgroup.zpowers g : Subgroup K)) :
      ∃ (h : H) (k : ℤ), x.1 = h.1 * g ^ k := by
    obtain ⟨h, hh, y, hy, hxy⟩ := Subgroup.mem_sup.mp x.2
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ⟨⟨h, hh⟩, k, hxy.symm⟩
  have hwell {h₁ h₂ : H} {k₁ k₂ : ℤ} (heq : h₁.1 * g ^ k₁ = h₂.1 * g ^ k₂) :
      φ h₁ * w ^ k₁ = φ h₂ * w ^ k₂ := by
    have hgk : g ^ (k₁ - k₂) = (h₁⁻¹ * h₂ : H).1 := by
      rw [zpow_sub, Subgroup.coe_mul, Subgroup.coe_inv]
      calc g ^ k₁ * (g ^ k₂)⁻¹ = h₁.1⁻¹ * (h₁.1 * g ^ k₁) * (g ^ k₂)⁻¹ := by group
        _ = h₁.1⁻¹ * (h₂.1 * g ^ k₂) * (g ^ k₂)⁻¹ := by rw [heq]
        _ = h₁.1⁻¹ * h₂.1 := by group
    have hmemH : g ^ (k₁ - k₂) ∈ H := hgk ▸ (h₁⁻¹ * h₂).2
    obtain ⟨q, hq⟩ := (hdvd_iff (k₁ - k₂)).mp hmemH
    have hval : (h₁⁻¹ * h₂ : H) = ⟨g ^ m, hgm⟩ ^ q := Subtype.ext <| by
      rw [← hgk, hq, zpow_mul, zpow_natCast]
      simp
    have hφ_eq : (φ h₁)⁻¹ * φ h₂ = w ^ (k₁ - k₂) := by
      rw [← map_inv, ← map_mul, hval, map_zpow, ← hw, ← zpow_natCast, ← zpow_mul, hq]
    rw [zpow_sub] at hφ_eq
    calc φ h₁ * w ^ k₁ = φ h₁ * (w ^ k₁ * (w ^ k₂)⁻¹) * w ^ k₂ := by group
      _ = φ h₁ * ((φ h₁)⁻¹ * φ h₂) * w ^ k₂ := by rw [← hφ_eq]
      _ = φ h₂ * w ^ k₂ := by group
  let F : (H ⊔ Subgroup.zpowers g : Subgroup K) → Circle := fun x ↦
    φ (hmem_sup x).choose * w ^ (hmem_sup x).choose_spec.choose
  have hF_apply (x : (H ⊔ Subgroup.zpowers g : Subgroup K)) (h : H) (k : ℤ)
      (hx : x.1 = h.1 * g ^ k) : F x = φ h * w ^ k :=
    hwell ((hmem_sup x).choose_spec.choose_spec.symm.trans hx)
  refine ⟨{
    toFun := F
    map_one' := by
      rw [hF_apply 1 1 0 (by simp), map_one, zpow_zero, mul_one]
    map_mul' := fun x y ↦ by
      obtain ⟨hx, kx, hxeq⟩ := hmem_sup x
      obtain ⟨hy, ky, hyeq⟩ := hmem_sup y
      rw [hF_apply x hx kx hxeq, hF_apply y hy ky hyeq]
      have hxy : (x * y).1 = (hx * hy).1 * g ^ (kx + ky) := by
        rw [Subgroup.coe_mul, hxeq, hyeq, Subgroup.coe_mul, zpow_add]
        ac_rfl
      rw [hF_apply (x * y) (hx * hy) (kx + ky) hxy, map_mul, zpow_add]
      ac_rfl }, fun x ↦ ?_⟩
  change F ⟨x.1, Subgroup.mem_sup_left x.2⟩ = φ x
  rw [hF_apply ⟨x.1, Subgroup.mem_sup_left x.2⟩ x 0 (by simp), zpow_zero, mul_one]

/-- Every homomorphism `H →* Circle` from a finite-index subgroup `H` of a commutative group `K`
extends to a homomorphism `K →* Circle`. -/
theorem exists_monoidHom_circle_extension {K : Type*} [CommGroup K]
    (H : Subgroup K) [Finite (K ⧸ H)] (φ : H →* Circle) :
    ∃ Φ : K →* Circle, ∀ x : H, Φ x = φ x := by
  classical
  have hind : ∀ n : ℕ, ∀ (L : Subgroup K), [Finite (K ⧸ L)] → Nat.card (K ⧸ L) = n →
      ∀ ψ : L →* Circle, ∃ Φ : K →* Circle, ∀ x : L, Φ x = ψ x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L hfin hcard ψ
      by_cases htop : L = ⊤
      · refine ⟨ψ.comp { toFun := fun k ↦ ⟨k, htop ▸ Subgroup.mem_top k⟩
                         map_one' := rfl
                         map_mul' := fun _ _ ↦ rfl }, fun x ↦ rfl⟩
      · have hne : ∃ g : K, g ∉ L := by
          by_contra hall
          push Not at hall
          exact htop (eq_top_iff.mpr fun k _ ↦ hall k)
        obtain ⟨g, hg⟩ := hne
        have hfin_pow : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ L := by
          have hord : IsOfFinOrder (QuotientGroup.mk g : K ⧸ L) := isOfFinOrder_of_finite _
          obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hgm
          exact ⟨m, hm, hgm⟩
        obtain ⟨ψ', hψ'⟩ := exists_monoidHom_circle_extend_one L g hfin_pow ψ
        let L' : Subgroup K := L ⊔ Subgroup.zpowers g
        have hle : L ≤ L' := le_sup_left
        have hlt_sub : L < L' := lt_of_le_of_ne hle fun heq ↦
          hg (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
        have hsurj : Function.Surjective (QuotientGroup.map L L' (.id K) hle) := by
          intro q
          obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨QuotientGroup.mk k, rfl⟩
        have hfin' : Finite (K ⧸ L') := Finite.of_surjective _ hsurj
        have hlt_card : Nat.card (K ⧸ L') < n := by
          rw [← hcard]
          have hrel : 1 < L.relIndex L' := by
            have h1 : L.relIndex L' ≠ 0 := by
              have hfin_rel : Finite (L' ⧸ L.subgroupOf L') := by
                have hinj : Function.Injective (fun x : L' ⧸ L.subgroupOf L' ↦
                    Quotient.liftOn' x (fun y : L' ↦ (QuotientGroup.mk y.1 : K ⧸ L))
                      (fun a b hab ↦ QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp
                        (QuotientGroup.leftRel_apply.mp hab)))) := by
                  intro x y hxy
                  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
                  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
                  have hmk : (QuotientGroup.mk a.1 : K ⧸ L) = QuotientGroup.mk b.1 := hxy
                  have hmk' : (a.1 : K)⁻¹ * (b.1 : K) ∈ L := QuotientGroup.eq.mp hmk
                  exact QuotientGroup.eq.mpr (by
                    change a⁻¹ * b ∈ L.subgroupOf L'
                    exact Subgroup.mem_subgroupOf.mpr hmk')
                exact Finite.of_injective _ hinj
              exact Nat.card_pos.ne'
            have hne1 : L.relIndex L' ≠ 1 := by
              intro h1eq
              rw [Subgroup.relIndex_eq_one] at h1eq
              exact hlt_sub.not_ge h1eq
            omega
          have hmul_idx := Subgroup.relIndex_mul_index hle
          have hL_idx : L.index = Nat.card (K ⧸ L) := rfl
          have hL'_idx : L'.index = Nat.card (K ⧸ L') := rfl
          have hpos' : 0 < L'.index := Nat.card_pos
          rw [← hL_idx, ← hL'_idx, ← hmul_idx]
          exact lt_mul_of_one_lt_left hpos' hrel
        obtain ⟨Φ, hΦ⟩ := ih (Nat.card (K ⧸ L')) hlt_card L' rfl ψ'
        exact ⟨Φ, fun x ↦ (hΦ ⟨x.1, hle x.2⟩).trans (hψ' x)⟩
  exact hind (Nat.card (K ⧸ H)) H rfl φ

/-- Restriction of Pontryagin characters along an open finite-index subgroup is surjective. -/
theorem pontryaginDual_restrict_surjective_of_isOpen_finiteIndex {K : Type*} [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] (H : Subgroup K) (hH : IsOpen (H : Set K))
    [Finite (K ⧸ H)] :
    Function.Surjective (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H)) := by
  intro φ
  obtain ⟨Φ, hΦ⟩ := exists_monoidHom_circle_extension H φ.toMonoidHom
  have hcont : Continuous Φ := by
    refine continuous_of_continuousAt_one Φ ?_
    have hcomp : Φ ∘ (Subtype.val : H → K) = φ := funext fun x ↦ hΦ x
    have hcontWithin : ContinuousWithinAt Φ (H : Set K) 1 := by
      have h1 : ContinuousAt (Φ ∘ (Subtype.val : H → K)) (1 : H) :=
        hcomp ▸ φ.continuous.continuousAt
      rw [continuousWithinAt_iff_continuousAt_domRestrict]
      exact h1.congr (Filter.Eventually.of_forall fun x ↦ rfl)
    exact hcontWithin.continuousAt (hH.mem_nhds H.one_mem)
  exact ⟨⟨Φ, hcont⟩, PontryaginDual.ext fun x ↦ hΦ x⟩

/-- Fibers of the Pontryagin restriction along an open finite-index subgroup are finite. -/
theorem pontryaginDual_restrict_finite_fiber_of_isOpen_finiteIndex {K : Type*} [CommGroup K]
    [TopologicalSpace K] (H : Subgroup K) [Finite (K ⧸ H)]
    (φ : PontryaginDual H) :
    (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H) ⁻¹' {φ}).Finite := by
  classical
  by_cases hne :
      (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H) ⁻¹' {φ}).Nonempty
  · obtain ⟨ψ₀, hψ₀⟩ := hne
    have hψ₀' : PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H) ψ₀ = φ := hψ₀
    have hfin_ker : Finite (K ⧸ H →* Circle) := by
      let n : ℕ := Nat.card (K ⧸ H)
      have hn : 0 < n := Nat.card_pos
      let _ : NeZero n := ⟨hn.ne'⟩
      let _ : Fintype (K ⧸ H) := Fintype.ofFinite (K ⧸ H)
      let ι : (K ⧸ H →* Circle) → (K ⧸ H → rootsOfUnity n ℂ) :=
        fun f x ↦ ⟨Units.mk0 (f x : ℂ) (f x).coe_ne_zero, by
          rw [mem_rootsOfUnity]
          apply Units.ext
          have hxn : x ^ n = 1 := by
            rw [show n = Fintype.card (K ⧸ H) from Nat.card_eq_fintype_card]
            exact pow_card_eq_one
          change (f x : ℂ) ^ n = 1
          rw [← Circle.coe_pow, ← map_pow, hxn, map_one, Circle.coe_one]⟩
      have hinj : Function.Injective ι := fun f g hfg ↦ MonoidHom.ext fun x ↦ Subtype.ext <| by
        have hx := congrFun hfg x
        exact congrArg (fun u : rootsOfUnity n ℂ ↦ ((u : ℂˣ) : ℂ)) hx
      exact Finite.of_injective ι hinj
    let toQuot : (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H) ⁻¹' {φ}) →
        (K ⧸ H →* Circle) := fun ψ ↦
      QuotientGroup.lift H (ψ₀⁻¹ * ψ.1).toMonoidHom fun h hh ↦ by
        rw [MonoidHom.mem_ker]
        have hψ :
            PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H) ψ.1 = φ := ψ.2
        have h1 : (ψ₀⁻¹ * ψ.1) h = 1 := by
          have hEq := DFunLike.congr_fun (hψ.trans hψ₀'.symm) ⟨h, hh⟩
          change (ψ₀ h)⁻¹ * ψ.1 h = 1
          have hEq' : ψ.1 h = ψ₀ h := hEq
          rw [hEq', inv_mul_cancel]
        exact h1
    have hinj : Function.Injective toQuot := by
      intro ψ₁ ψ₂ h12
      apply Subtype.ext
      have hmul : ψ₀⁻¹ * ψ₁.1 = ψ₀⁻¹ * ψ₂.1 := PontryaginDual.ext fun k ↦ by
        have hk := DFunLike.congr_fun h12 (QuotientGroup.mk k)
        change (ψ₀⁻¹ * ψ₁.1) k = (ψ₀⁻¹ * ψ₂.1) k at hk
        exact hk
      simpa using congrArg (ψ₀ * ·) hmul
    exact Set.finite_coe_iff.mp (Finite.of_injective toQuot hinj)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

namespace RealModulation

variable {G H : Type*} [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

/-- Pullback along an open finite-index norm-preserving embedding of `ℝ>0`-modulated groups is
surjective. -/
theorem pullback_surjective_of_isOpenEmbedding_finiteIndex
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (mG : RealModulation G) (mH : RealModulation H) (f : G →ₜ* H)
    (hf_norm : ∀ g : G, mH.norm (f g) = mG.norm g)
    (hf_open : IsOpenEmbedding f) [Finite (H ⧸ f.toMonoidHom.range)] :
    Function.Surjective (pullback f) := by
  have : CompactSpace mG.norm.ker := mG.compact_ker
  have : CompactSpace mH.norm.ker := mH.compact_ker
  obtain ⟨τG, hτG⟩ := mG.exists_section
  let τH : ℝ≥0ˣ →ₜ* H := f.comp τG
  have hτH : Function.RightInverse τH mH.norm := fun u ↦ by
    change mH.norm (f (τG u)) = u
    rw [hf_norm, hτG u]
  let fKer : mG.norm.ker →ₜ* mH.norm.ker :=
    { toFun := fun k ↦ ⟨f k.1, by
        change mH.norm (f k.1) = 1
        rw [hf_norm]
        exact MonoidHom.mem_ker.mp k.2⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul f _ _)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk fun k ↦ by
        change mH.norm (f k.1) = 1
        rw [hf_norm]
        exact MonoidHom.mem_ker.mp k.2 }
  have hfKer_open_range : IsOpen (fKer.toMonoidHom.range : Set mH.norm.ker) := by
    have hset : (fKer.toMonoidHom.range : Set mH.norm.ker) =
        (Subtype.val : mH.norm.ker → H) ⁻¹' Set.range f := by
      ext ⟨y, hy⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x.1, congrArg Subtype.val hx⟩
      · rintro ⟨g, rfl⟩
        have hg : g ∈ mG.norm.ker := by
          have : mH.norm (f g) = 1 := MonoidHom.mem_ker.mp hy
          rwa [hf_norm] at this
        exact ⟨⟨g, hg⟩, rfl⟩
    rw [hset]
    exact hf_open.isOpen_range.preimage continuous_subtype_val
  have hfin_ker : Finite (mH.norm.ker ⧸ fKer.toMonoidHom.range) := by
    let ι : (mH.norm.ker ⧸ fKer.toMonoidHom.range) → (H ⧸ f.toMonoidHom.range) :=
      Quotient.lift (fun x : mH.norm.ker ↦ (QuotientGroup.mk x.1 : H ⧸ f.toMonoidHom.range))
        fun a b hab ↦ QuotientGroup.eq.mpr <| by
          have hmem : a⁻¹ * b ∈ fKer.toMonoidHom.range := QuotientGroup.leftRel_apply.mp hab
          obtain ⟨⟨g, _⟩, hg⟩ := hmem
          exact ⟨g, congrArg Subtype.val hg⟩
    have hinj : Function.Injective ι := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      have hmem : a.1⁻¹ * b.1 ∈ f.toMonoidHom.range := QuotientGroup.eq.mp hxy
      obtain ⟨g, hg⟩ := hmem
      have hg' : f g = a.1⁻¹ * b.1 := hg
      have hg_ker : g ∈ mG.norm.ker := by
        have h1 : mH.norm (f g) = 1 := by
          have ha : mH.norm a.1 = 1 := MonoidHom.mem_ker.mp a.2
          have hb : mH.norm b.1 = 1 := MonoidHom.mem_ker.mp b.2
          rw [hg', map_mul, map_inv, ha, hb, inv_one, one_mul]
        rwa [hf_norm] at h1
      exact QuotientGroup.eq.mpr ⟨⟨g, hg_ker⟩, Subtype.ext hg'⟩
    exact Finite.of_injective ι hinj
  have hfKer_emb : Topology.IsEmbedding fKer :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      (hf_open.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  let hfKer_equiv : mG.norm.ker ≃ₜ* fKer.toMonoidHom.range :=
    fKer.equivRangeOfIsEmbedding hfKer_emb
  intro η
  let p := mG.equivProdOfSection τG hτG η
  let φ_range : PontryaginDual fKer.toMonoidHom.range :=
    PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom hfKer_equiv.symm) p.2
  obtain ⟨Φ_ker, hΦ_ker⟩ :=
    pontryaginDual_restrict_surjective_of_isOpen_finiteIndex fKer.toMonoidHom.range
      hfKer_open_range φ_range
  let χ : QuasiCharacter H := (mH.equivProdOfSection τH hτH).symm (p.1, Φ_ker)
  refine ⟨χ, ?_⟩
  apply (mG.equivProdOfSection τG hτG).injective
  have hp_eq : mG.equivProdOfSection τG hτG η = p := rfl
  rw [hp_eq]
  apply Prod.ext
  · have h1 := congrArg Prod.fst ((mH.equivProdOfSection τH hτH).apply_symm_apply (p.1, Φ_ker))
    change nnrealUnitsQuasiCharEquiv ((pullback f χ).comp τG) = p.1
    have hcomp : (pullback f χ).comp τG = χ.comp τH :=
      ContinuousMonoidHom.ext fun u ↦ pullback_apply f χ (τG u)
    rw [hcomp]
    exact h1
  · have h2 := congrArg Prod.snd ((mH.equivProdOfSection τH hτH).apply_symm_apply (p.1, Φ_ker))
    refine PontryaginDual.ext fun k ↦ ?_
    have hmem : fKer k ∈ fKer.toMonoidHom.range := ⟨k, rfl⟩
    have h3 := DFunLike.congr_fun hΦ_ker ⟨fKer k, hmem⟩
    have h4 : hfKer_equiv.symm ⟨fKer k, hmem⟩ = k :=
      ContinuousMonoidHom.equivRangeOfIsEmbedding_symm_apply fKer hfKer_emb k
    have h5 : (mG.equivProdOfSection τG hτG (pullback f χ)).2 k = mH.restrictKer χ (fKer k) := by
      rw [mG.equivProdOfSection_apply]
      apply Subtype.ext
      change ((mG.restrictKer (pullback f χ) k : Circle) : ℂ) =
        ((mH.restrictKer χ (fKer k) : Circle) : ℂ)
      rw [coe_restrictKer_apply, coe_restrictKer_apply, pullback_apply]
      rfl
    rw [h5]
    have h2' : mH.restrictKer χ (fKer k) = Φ_ker (fKer k) := DFunLike.congr_fun h2 (fKer k)
    have h3' : Φ_ker (fKer k) = φ_range ⟨fKer k, hmem⟩ := h3
    rw [h2', h3']
    exact congrArg p.2 h4

/-- Fibers of the pullback along an open finite-index norm-preserving embedding of `ℝ>0`-modulated
groups are finite. -/
theorem pullback_finite_fiber_of_isOpenEmbedding_finiteIndex
    [IsTopologicalGroup H]
    (mG : RealModulation G) (mH : RealModulation H) (f : G →ₜ* H)
    (hf_norm : ∀ g : G, mH.norm (f g) = mG.norm g)
    (hf_open : IsOpenEmbedding f) [Finite (H ⧸ f.toMonoidHom.range)] (η : QuasiCharacter G) :
    (pullback f ⁻¹' {η}).Finite := by
  let _ : IsTopologicalGroup G :=
    { continuous_mul := hf_open.isEmbedding.continuous_iff.mpr <|
        ((hf_open.continuous.comp continuous_fst).mul
          (hf_open.continuous.comp continuous_snd)).congr fun p ↦ (map_mul f p.1 p.2).symm
      continuous_inv := hf_open.isEmbedding.continuous_iff.mpr <|
        (hf_open.continuous.inv).congr fun g ↦ (map_inv f g).symm }
  have : CompactSpace mG.norm.ker := mG.compact_ker
  have : CompactSpace mH.norm.ker := mH.compact_ker
  obtain ⟨τG, hτG⟩ := mG.exists_section
  let τH : ℝ≥0ˣ →ₜ* H := f.comp τG
  have hτH : Function.RightInverse τH mH.norm := fun u ↦ by
    change mH.norm (f (τG u)) = u
    rw [hf_norm, hτG u]
  let fKer : mG.norm.ker →ₜ* mH.norm.ker :=
    { toFun := fun k ↦ ⟨f k.1, by
        change mH.norm (f k.1) = 1
        rw [hf_norm]
        exact MonoidHom.mem_ker.mp k.2⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul f _ _)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk fun k ↦ by
        change mH.norm (f k.1) = 1
        rw [hf_norm]
        exact MonoidHom.mem_ker.mp k.2 }
  have hfin_ker : Finite (mH.norm.ker ⧸ fKer.toMonoidHom.range) := by
    let ι : (mH.norm.ker ⧸ fKer.toMonoidHom.range) → (H ⧸ f.toMonoidHom.range) :=
      Quotient.lift (fun x : mH.norm.ker ↦ (QuotientGroup.mk x.1 : H ⧸ f.toMonoidHom.range))
        fun a b hab ↦ QuotientGroup.eq.mpr <| by
          have hmem : a⁻¹ * b ∈ fKer.toMonoidHom.range := QuotientGroup.leftRel_apply.mp hab
          obtain ⟨⟨g, _⟩, hg⟩ := hmem
          exact ⟨g, congrArg Subtype.val hg⟩
    have hinj : Function.Injective ι := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      have hmem : a.1⁻¹ * b.1 ∈ f.toMonoidHom.range := QuotientGroup.eq.mp hxy
      obtain ⟨g, hg⟩ := hmem
      have hg' : f g = a.1⁻¹ * b.1 := hg
      have hg_ker : g ∈ mG.norm.ker := by
        have h1 : mH.norm (f g) = 1 := by
          have ha : mH.norm a.1 = 1 := MonoidHom.mem_ker.mp a.2
          have hb : mH.norm b.1 = 1 := MonoidHom.mem_ker.mp b.2
          rw [hg', map_mul, map_inv, ha, hb, inv_one, one_mul]
        rwa [hf_norm] at h1
      exact QuotientGroup.eq.mpr ⟨⟨g, hg_ker⟩, Subtype.ext hg'⟩
    exact Finite.of_injective ι hinj
  have hfKer_emb : Topology.IsEmbedding fKer :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      (hf_open.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  let hfKer_equiv : mG.norm.ker ≃ₜ* fKer.toMonoidHom.range :=
    fKer.equivRangeOfIsEmbedding hfKer_emb
  let φ_range : PontryaginDual fKer.toMonoidHom.range :=
    PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom hfKer_equiv.symm)
      (mG.restrictKer η)
  have hfin_fib := pontryaginDual_restrict_finite_fiber_of_isOpen_finiteIndex
    fKer.toMonoidHom.range φ_range
  have hsub : pullback f ⁻¹' {η} ⊆
      mH.restrictKer ⁻¹' (PontryaginDual.map
        (TauCeti.ContinuousMonoidHom.subgroupSubtype fKer.toMonoidHom.range) ⁻¹' {φ_range}) := by
    intro χ hχ
    have hχ' : pullback f χ = η := hχ
    refine PontryaginDual.ext fun y ↦ ?_
    obtain ⟨k, hk⟩ := y.2
    have hky : y = ⟨fKer k, ⟨k, rfl⟩⟩ := Subtype.ext hk.symm
    have h4 : hfKer_equiv.symm y = k := by
      rw [hky]
      exact ContinuousMonoidHom.equivRangeOfIsEmbedding_symm_apply fKer hfKer_emb k
    change mH.restrictKer χ y.1 = mG.restrictKer η (hfKer_equiv.symm y)
    rw [h4, ← hk, ← hχ']
    apply Subtype.ext
    change ((mH.restrictKer χ (fKer k) : Circle) : ℂ) =
      ((mG.restrictKer (pullback f χ) k : Circle) : ℂ)
    rw [coe_restrictKer_apply, coe_restrictKer_apply, pullback_apply]
    rfl
  have himg : mH.restrictKer '' (pullback f ⁻¹' {η}) ⊆
      PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype fKer.toMonoidHom.range) ⁻¹'
        {φ_range} := by
    rintro _ ⟨χ, hχ, rfl⟩
    exact hsub hχ
  refine Set.Finite.of_finite_image (hfin_fib.subset himg) fun χ₁ hχ₁ χ₂ hχ₂ hker_eq ↦ ?_
  apply (mH.equivProdOfSection τH hτH).injective
  have h1 : pullback f χ₁ = η := hχ₁
  have h2 : pullback f χ₂ = η := hχ₂
  apply Prod.ext
  · change nnrealUnitsQuasiCharEquiv (χ₁.comp τH) = nnrealUnitsQuasiCharEquiv (χ₂.comp τH)
    have hc1 : χ₁.comp τH = η.comp τG := by
      rw [← h1]
      exact ContinuousMonoidHom.ext fun u ↦ (pullback_apply f χ₁ (τG u)).symm
    have hc2 : χ₂.comp τH = η.comp τG := by
      rw [← h2]
      exact ContinuousMonoidHom.ext fun u ↦ (pullback_apply f χ₂ (τG u)).symm
    rw [hc1, hc2]
  · exact hker_eq

/-- When a norm-preserving continuous homomorphism between `ℝ>0`-modulated groups is surjective and
an open embedding, its pullback is a global biholomorphism. -/
def pullbackBiholomorphOfSurjective
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (mG : RealModulation G) (mH : RealModulation H) (f : G →ₜ* H)
    (hf_norm : ∀ g : G, mH.norm (f g) = mG.norm g)
    (hf_open : IsOpenEmbedding f) (hf_surj : Function.Surjective f) :
    let _ := mH.chartedSpace
    let _ := mG.chartedSpace
    (QuasiCharacter H) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (QuasiCharacter G) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := mG.chartedSpace
  let _ : ChartedSpace ℂ (QuasiCharacter H) := mH.chartedSpace
  have hbij : Function.Bijective (pullback f) := by
    refine ⟨fun χ₁ χ₂ h ↦ ContinuousMonoidHom.ext fun y ↦ ?_, ?_⟩
    · obtain ⟨g, rfl⟩ := hf_surj y
      have hfg := DFunLike.congr_fun h g
      simpa only [pullback_apply] using hfg
    · have : Finite (H ⧸ f.toMonoidHom.range) := by
        have htop : f.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr hf_surj
        rw [htop]
        let _ : Subsingleton (H ⧸ (⊤ : Subgroup H)) := QuotientGroup.subsingleton_quotient_top
        exact Finite.of_subsingleton
      exact pullback_surjective_of_isOpenEmbedding_finiteIndex mG mH f hf_norm hf_open
  exact (isLocalDiffeomorph_pullback mG mH f hf_norm).diffeomorphOfBijective hbij

/-- Evaluating `pullbackBiholomorphOfSurjective` is `pullback f`. -/
@[simp]
theorem pullbackBiholomorphOfSurjective_apply
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (mG : RealModulation G) (mH : RealModulation H) (f : G →ₜ* H)
    (hf_norm : ∀ g : G, mH.norm (f g) = mG.norm g)
    (hf_open : IsOpenEmbedding f) (hf_surj : Function.Surjective f) (χ : QuasiCharacter H) :
    let _ := mH.chartedSpace
    let _ := mG.chartedSpace
    pullbackBiholomorphOfSurjective mG mH f hf_norm hf_open hf_surj χ =
      pullback f χ := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := mG.chartedSpace
  let _ : ChartedSpace ℂ (QuasiCharacter H) := mH.chartedSpace
  have h := IsLocalDiffeomorph.coe_diffeomorphOfBijective (f := pullback f)
    (isLocalDiffeomorph_pullback mG mH f hf_norm) (by
      refine ⟨fun χ₁ χ₂ h ↦ ContinuousMonoidHom.ext fun y ↦ ?_, ?_⟩
      · obtain ⟨g, rfl⟩ := hf_surj y
        have hfg := DFunLike.congr_fun h g
        simpa only [pullback_apply] using hfg
      · have : Finite (H ⧸ f.toMonoidHom.range) := by
          have htop : f.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr hf_surj
          rw [htop]
          let _ : Subsingleton (H ⧸ (⊤ : Subgroup H)) := QuotientGroup.subsingleton_quotient_top
          exact Finite.of_subsingleton
        exact pullback_surjective_of_isOpenEmbedding_finiteIndex mG mH f hf_norm hf_open)
  exact congrFun h χ

end RealModulation

end NumberField.IdelicZeta.QuasiCharSurface
