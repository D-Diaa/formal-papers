module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_2.QuasiCharacter
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Topology.Algebra.Group.CompactOpen

/-!
# Discretely Modulated Groups and Riemann Surfaces of Quasi-Characters

This module develops the theory of discretely modulated commutative topological groups `(G, |·|)`
with discrete value group `q ^ ℤ` (`1 < q`) and compact open kernel `G¹`, including the canonical
section-independent Riemann surface structure on `QuasiCharacter G` and its biholomorphisms
`QuasiCharacter G ≃ₘ^ω (ℂ ⧸ (2πi / log q)ℤ) × PontryaginDual G¹`.

## Main declarations

* `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation`: a continuous norm
  `norm : G →ₜ* ℝ≥0ˣ` with compact open kernel `G¹` and value group `base ^ ℤ` (`1 < base`).
* `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation.zpowLog`: integer exponent map
  `G →ₜ* ℤ`.
* `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation.zpowChar`: unramified characters
  `g ↦ z ^ ord g`.
* `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation.normPow`: norm-power character
  `g ↦ |g| ^ s`.
* `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation.equivProdOfGenerator`: topological
  group isomorphism `QuasiCharacter G ≃ₜ* ℂˣ × PontryaginDual G¹` from a generator `g₀`.
* `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation.chartedSpace`,
  `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation.isManifold`: canonical complex
  1-manifold structure on `QuasiCharacter G`.
* `NumberField.IdelicZeta.QuasiCharSurface.DiscreteModulation.biholomorphUnitsOfGenerator`,
  `DiscreteModulation.biholomorphPeriodQuotientOfGenerator`,
  `DiscreteModulation.biholomorphPeriodQuotientOfInvGenerator`,
  `DiscreteModulation.biholomorphPeriodQuotientOfSection`: biholomorphic identifications with
  `ℂˣ × PontryaginDual G¹` and `(ℂ ⧸ (2πi / log q)ℤ) × PontryaginDual G¹`.
-/

public section
noncomputable section

open Complex Set Topology Filter
open scoped Manifold ContDiff NNReal

namespace NumberField.IdelicZeta.QuasiCharSurface

/-! ### Discretely modulated groups and their canonical Riemann surface of quasi-characters -/

/-- A **discrete modulation** on a commutative topological group `G`: a continuous norm
`norm : G →ₜ* ℝ≥0ˣ` whose image is `base ^ ℤ` (`1 < base`) and whose kernel `G¹` is compact and
open. -/
structure DiscreteModulation (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- The continuous norm homomorphism `G →ₜ* ℝ>0`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The generator `q > 1` of the discrete value group `q ^ ℤ ⊂ ℝ>0`. -/
  base : ℝ≥0ˣ
  /-- Positivity of `log q`, i.e., `1 < q`. -/
  one_lt_base : (1 : ℝ) < ((base : ℝ≥0) : ℝ)
  /-- The image of `norm` is the cyclic subgroup `base ^ ℤ`. -/
  range_norm : norm.toMonoidHom.range = Subgroup.zpowers base
  /-- The norm-one kernel `G¹ = ker norm` is compact. -/
  compact_ker : CompactSpace norm.ker
  /-- The norm-one kernel `G¹ = ker norm` is open in `G`. -/
  isOpen_ker : IsOpen (norm.ker : Set G)

namespace DiscreteModulation

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The norm-one kernel of a discrete modulation is compact. -/
theorem compactSpace_ker (m : DiscreteModulation G) : CompactSpace m.norm.ker :=
  m.compact_ker

/-- `log (m.base) > 0`. -/
theorem baseLog_pos (m : DiscreteModulation G) : 0 < Real.log ((m.base : ℝ≥0) : ℝ) :=
  Real.log_pos m.one_lt_base

/-- Integer powers of `m.base` are pairwise distinct. -/
theorem zpow_base_injective (m : DiscreteModulation G) :
    Function.Injective fun k : ℤ ↦ m.base ^ k := by
  intro k l hkl
  have hreal : (((m.base : ℝ≥0) : ℝ)) ^ k = (((m.base : ℝ≥0) : ℝ)) ^ l := by
    have := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) hkl
    simpa [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow] using this
  have hlog := congrArg Real.log hreal
  rw [Real.log_zpow, Real.log_zpow] at hlog
  exact_mod_cast mul_right_cancel₀ m.baseLog_pos.ne' hlog

/-- There exists `g₀ : G` with `m.norm g₀ = m.base`. -/
theorem exists_norm_eq_base (m : DiscreteModulation G) : ∃ g₀ : G, m.norm g₀ = m.base := by
  have hmem : m.base ∈ m.norm.toMonoidHom.range := by
    rw [m.range_norm]
    exact Subgroup.mem_zpowers m.base
  exact hmem

/-- There exists `g₀ : G` with `m.norm g₀ = m.base⁻¹`. -/
theorem exists_norm_eq_base_inv (m : DiscreteModulation G) : ∃ g₀ : G, m.norm g₀ = m.base⁻¹ := by
  obtain ⟨g₀, hg₀⟩ := m.exists_norm_eq_base
  exact ⟨g₀⁻¹, by rw [map_inv, hg₀]⟩

/-- The unique integer `k` with `m.base ^ k = m.norm g`. -/
private theorem existsUnique_zpow_base_eq_norm (m : DiscreteModulation G) (g : G) :
    ∃! k : ℤ, m.base ^ k = m.norm g := by
  have hmem : m.norm g ∈ Subgroup.zpowers m.base := by
    rw [← m.range_norm]
    exact ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, hk, fun l hl ↦ m.zpow_base_injective (hl.trans hk.symm)⟩

/-- The integer exponent homomorphism `G →ₜ* Multiplicative ℤ` sending `g` to the unique `k : ℤ`
with `m.norm g = m.base ^ k`. -/
def zpowLog [IsTopologicalGroup G] (m : DiscreteModulation G) : G →ₜ* Multiplicative ℤ := by
  let kOf (g : G) : ℤ := (m.existsUnique_zpow_base_eq_norm g).choose
  have hkOf (g : G) : m.base ^ kOf g = m.norm g :=
    (m.existsUnique_zpow_base_eq_norm g).choose_spec.1
  let f : G →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (kOf g)
      map_one' := by
        have h0 : kOf 1 = 0 :=
          m.zpow_base_injective ((hkOf 1).trans (map_one m.norm) |>.trans (zpow_zero m.base).symm)
        change Multiplicative.ofAdd (kOf 1) = Multiplicative.ofAdd 0
        rw [h0]
      map_mul' := fun g₁ g₂ ↦ by
        have hsum : kOf (g₁ * g₂) = kOf g₁ + kOf g₂ :=
          m.zpow_base_injective <| by
            dsimp only
            rw [hkOf (g₁ * g₂), map_mul, zpow_add, hkOf g₁, hkOf g₂]
        change Multiplicative.ofAdd (kOf (g₁ * g₂)) =
          Multiplicative.ofAdd (kOf g₁ + kOf g₂)
        rw [hsum] }
  have hker : f.ker = m.norm.ker := by
    ext g
    simp only [MonoidHom.mem_ker, f, MonoidHom.coe_mk, OneHom.coe_mk, ofAdd_eq_one]
    constructor
    · intro h0
      have h1 := hkOf g
      rw [h0, zpow_zero] at h1
      exact h1.symm
    · intro hg
      exact m.zpow_base_injective ((hkOf g).trans (hg.trans (zpow_zero m.base).symm))
  exact ⟨f, f.continuous_of_isOpen_ker (hker ▸ m.isOpen_ker)⟩

/-- Defining property of `m.zpowLog`: `m.norm g = m.base ^ (m.zpowLog g).toAdd`. -/
theorem norm_eq_base_zpow_zpowLog [IsTopologicalGroup G] (m : DiscreteModulation G) (g : G) :
    m.norm g = m.base ^ (m.zpowLog g).toAdd :=
  ((m.existsUnique_zpow_base_eq_norm g).choose_spec.1).symm

/-- `m.zpowLog g = .ofAdd k` iff `m.norm g = m.base ^ k`. -/
theorem zpowLog_eq_ofAdd_iff [IsTopologicalGroup G] (m : DiscreteModulation G) (g : G) (k : ℤ) :
    m.zpowLog g = .ofAdd k ↔ m.norm g = m.base ^ k := by
  constructor
  · intro h
    rw [m.norm_eq_base_zpow_zpowLog g, h, toAdd_ofAdd]
  · intro h
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    exact m.zpow_base_injective ((m.norm_eq_base_zpow_zpowLog g).symm.trans h)

/-- `m.zpowLog g = 1` iff `g ∈ m.norm.ker`. -/
@[simp]
theorem zpowLog_eq_one_iff [IsTopologicalGroup G] (m : DiscreteModulation G) (g : G) :
    m.zpowLog g = 1 ↔ g ∈ m.norm.ker := by
  have h := m.zpowLog_eq_ofAdd_iff g 0
  simpa [MonoidHom.mem_ker] using h

/-- If `m.norm g₀ = m.base`, then `m.zpowLog g₀ = .ofAdd 1`. -/
@[simp]
theorem zpowLog_of_norm_eq_base [IsTopologicalGroup G] (m : DiscreteModulation G) {g₀ : G}
    (hg₀ : m.norm g₀ = m.base) : m.zpowLog g₀ = .ofAdd 1 :=
  (m.zpowLog_eq_ofAdd_iff g₀ 1).mpr (by simpa using hg₀)

/-- If `m.norm g₀ = m.base⁻¹`, then `m.zpowLog g₀ = .ofAdd (-1)`. -/
@[simp]
theorem zpowLog_of_norm_eq_base_inv [IsTopologicalGroup G] (m : DiscreteModulation G) {g₀ : G}
    (hg₀ : m.norm g₀ = m.base⁻¹) : m.zpowLog g₀ = .ofAdd (-1) :=
  (m.zpowLog_eq_ofAdd_iff g₀ (-1)).mpr (by simpa using hg₀)

/-- The continuous homomorphism `g ↦ z ^ (m.zpowLog g).toAdd` for `z : ℂˣ`. -/
def zpowChar [IsTopologicalGroup G] (m : DiscreteModulation G) (z : ℂˣ) : QuasiCharacter G where
  toFun g := z ^ (m.zpowLog g).toAdd
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [zpow_add]
  continuous_toFun :=
    (continuous_of_discreteTopology (f := fun n : Multiplicative ℤ ↦ z ^ n.toAdd)).comp
      m.zpowLog.continuous

/-- Evaluating `m.zpowChar z` at `g` gives `z ^ (m.zpowLog g).toAdd`. -/
@[simp]
theorem zpowChar_apply [IsTopologicalGroup G] (m : DiscreteModulation G) (z : ℂˣ) (g : G) :
    m.zpowChar z g = z ^ (m.zpowLog g).toAdd := by
  rfl

/-- `m.zpowChar 1 = 1`. -/
@[simp]
theorem zpowChar_one [IsTopologicalGroup G] (m : DiscreteModulation G) : m.zpowChar 1 = 1 :=
  ContinuousMonoidHom.ext fun g ↦ by simp

/-- `m.zpowChar` is multiplicative in `z : ℂˣ`. -/
@[simp]
theorem zpowChar_mul [IsTopologicalGroup G] (m : DiscreteModulation G) (z w : ℂˣ) :
    m.zpowChar (z * w) = m.zpowChar z * m.zpowChar w :=
  ContinuousMonoidHom.ext fun g ↦ by simp [mul_zpow]

/-- `m.zpowChar z⁻¹ = (m.zpowChar z)⁻¹`. -/
@[simp]
theorem zpowChar_inv [IsTopologicalGroup G] (m : DiscreteModulation G) (z : ℂˣ) :
    m.zpowChar z⁻¹ = (m.zpowChar z)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← m.zpowChar_mul, inv_mul_cancel, m.zpowChar_one]

/-- `m.zpowChar z` is trivial on `m.norm.ker`. -/
theorem zpowChar_apply_mem_ker [IsTopologicalGroup G] (m : DiscreteModulation G) (z : ℂˣ)
    {g : G} (hg : g ∈ m.norm.ker) : m.zpowChar z g = 1 := by
  have h1 : m.zpowLog g = 1 := (m.zpowLog_eq_one_iff g).mpr hg
  simp [h1]

/-- `m.zpowChar` is continuous from `ℂˣ` to `QuasiCharacter G`. -/
theorem continuous_zpowChar [IsTopologicalGroup G] (m : DiscreteModulation G) :
    Continuous m.zpowChar := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry m.zpowChar ?_
  have hcomp : Function.uncurry (fun z : ℂˣ ↦ ⇑(m.zpowChar z)) =
      (fun p : ℂˣ × Multiplicative ℤ ↦ p.1 ^ p.2.toAdd) ∘ Prod.map id m.zpowLog := rfl
  rw [hcomp]
  refine (continuous_prod_of_discrete_right.mpr fun n ↦ continuous_zpow n.toAdd).comp
    (continuous_id.prodMap m.zpowLog.continuous)

/-- `m.zpowChar` is injective. -/
theorem zpowChar_injective [IsTopologicalGroup G] (m : DiscreteModulation G) :
    Function.Injective m.zpowChar := by
  obtain ⟨g₀, hg₀⟩ := m.exists_norm_eq_base
  intro z w hzw
  have h := DFunLike.congr_fun hzw g₀
  simpa [m.zpowLog_of_norm_eq_base hg₀] using h

/-- The norm-power quasi-character `g ↦ |g| ^ s` for a discrete modulation. -/
def normPow (m : DiscreteModulation G) (s : ℂ) : QuasiCharacter G :=
  m.norm.toMonoidHom.cpowCharacter m.norm.continuous s

/-- Evaluating `m.normPow s` at `g` gives `|g| ^ s`. -/
@[simp]
theorem coe_normPow_apply (m : DiscreteModulation G) (s : ℂ) (g : G) :
    (m.normPow s g : ℂ) = (((m.norm g : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply m.norm.toMonoidHom m.norm.continuous s g

/-- `m.normPow s` equals `m.zpowChar (periodQuotientBiholomorph m.one_lt_base [s])`. -/
theorem normPow_eq_zpowChar [IsTopologicalGroup G] (m : DiscreteModulation G) (s : ℂ) :
    m.normPow s = m.zpowChar (periodQuotientBiholomorph m.one_lt_base (QuotientAddGroup.mk s)) := by
  ext g
  have hpos : 0 < ((m.base : ℝ≥0) : ℝ) := lt_trans zero_lt_one m.one_lt_base
  have hnorm : ((m.norm g : ℝ≥0) : ℝ) = (((m.base : ℝ≥0) : ℝ)) ^ (m.zpowLog g).toAdd := by
    have := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) (m.norm_eq_base_zpow_zpowLog g)
    simpa [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow] using this
  have hlog_eq : Complex.log ((((m.base : ℝ≥0) : ℝ) ^ (m.zpowLog g).toAdd : ℝ) : ℂ) =
      (((m.zpowLog g).toAdd : ℝ) * Real.log ((m.base : ℝ≥0) : ℝ) : ℝ) := by
    rw [← Complex.ofReal_log (zpow_pos hpos _).le, Real.log_zpow]
  rw [coe_normPow_apply, zpowChar_apply, Units.val_zpow_eq_zpow_val,
    coe_periodQuotientBiholomorph_mk, hnorm, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (zpow_pos hpos _).ne'),
    hlog_eq, Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Splitting `G ≃ₜ* G¹ × Multiplicative ℤ` determined by a generator `g₀` with
`m.norm g₀ = m.base`. -/
def splitOfGenerator [IsTopologicalGroup G] (m : DiscreteModulation G) (g₀ : G)
    (hg₀ : m.norm g₀ = m.base) : G ≃ₜ* (m.norm : G →* ℝ≥0ˣ).ker × Multiplicative ℤ :=
  let sec : Multiplicative ℤ →ₜ* G :=
    ⟨{ toFun := fun n ↦ g₀ ^ n.toAdd
       map_one' := by simp
       map_mul' := fun _ _ ↦ by simp [zpow_add] },
     continuous_of_discreteTopology⟩
  have hsec : Function.RightInverse sec m.zpowLog := fun n ↦ by
    change m.zpowLog (g₀ ^ n.toAdd) = n
    rw [map_zpow, m.zpowLog_of_norm_eq_base hg₀]
    change Multiplicative.ofAdd (n.toAdd * 1) = n
    simp
  ContinuousMulEquiv.kerProdOfRightInverse m.zpowLog sec hsec fun g ↦
    (m.zpowLog_eq_one_iff g).symm

/-- The norm-one coordinate of `m.splitOfGenerator g₀ hg₀` is `g * (g₀ ^ (m.zpowLog g).toAdd)⁻¹`. -/
@[simp]
theorem coe_splitOfGenerator_fst [IsTopologicalGroup G] (m : DiscreteModulation G) (g₀ : G)
    (hg₀ : m.norm g₀ = m.base) (g : G) :
    ((m.splitOfGenerator g₀ hg₀ g).1 : G) = g * (g₀ ^ (m.zpowLog g).toAdd)⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst _ _ _ _ g

/-- The `Multiplicative ℤ` coordinate of `m.splitOfGenerator g₀ hg₀` is `m.zpowLog`. -/
@[simp]
theorem splitOfGenerator_snd [IsTopologicalGroup G] (m : DiscreteModulation G) (g₀ : G)
    (hg₀ : m.norm g₀ = m.base) (g : G) :
    (m.splitOfGenerator g₀ hg₀ g).2 = m.zpowLog g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

/-- The inverse of `m.splitOfGenerator g₀ hg₀` multiplies the kernel element by `g₀ ^ n`. -/
@[simp]
theorem splitOfGenerator_symm_apply [IsTopologicalGroup G] (m : DiscreteModulation G) (g₀ : G)
    (hg₀ : m.norm g₀ = m.base) (p : (m.norm : G →* ℝ≥0ˣ).ker × Multiplicative ℤ) :
    (m.splitOfGenerator g₀ hg₀).symm p = (p.1 : G) * g₀ ^ p.2.toAdd :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ p

/-- Restricting a quasi-character of a discretely modulated group to its compact kernel `G¹`. -/
def restrictKer (m : DiscreteModulation G) :
    QuasiCharacter G →ₜ* PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker :=
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  (ContinuousMonoidHom.toContinuousMonoidHom compactQuasiCharEquivPontryaginDual).comp
    (pullback (TauCeti.ContinuousMonoidHom.subgroupSubtype (m.norm : G →* ℝ≥0ˣ).ker))

/-- Evaluating `m.restrictKer χ` at `k ∈ G¹` gives `χ k`. -/
@[simp]
theorem coe_restrictKer_apply (m : DiscreteModulation G) (χ : QuasiCharacter G)
    (k : (m.norm : G →* ℝ≥0ˣ).ker) :
    ((m.restrictKer χ k : Circle) : ℂ) = χ k := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  change ((compactQuasiCharEquivPontryaginDual
    (pullback (TauCeti.ContinuousMonoidHom.subgroupSubtype (m.norm : G →* ℝ≥0ˣ).ker) χ) k :
      Circle) : ℂ) = _
  rw [coe_compactQuasiCharEquivPontryaginDual_apply, pullback_apply]
  rfl

/-- `m.restrictKer` kills every `m.zpowChar z`. -/
@[simp]
theorem restrictKer_zpowChar [IsTopologicalGroup G] (m : DiscreteModulation G) (z : ℂˣ) :
    m.restrictKer (m.zpowChar z) = 1 :=
  PontryaginDual.ext fun k ↦ Subtype.ext <| by
    rw [coe_restrictKer_apply, m.zpowChar_apply_mem_ker z k.2]
    simp

/-- Given a generator `g₀` with `m.norm g₀ = m.base`, `QuasiCharacter G` is topologically
isomorphic to `ℂˣ × PontryaginDual G¹`. -/
def equivProdOfGenerator [IsTopologicalGroup G] (m : DiscreteModulation G) (g₀ : G)
    (hg₀ : m.norm g₀ = m.base) :
    QuasiCharacter G ≃ₜ* ℂˣ × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker :=
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let pr₁ : G →ₜ* (m.norm : G →* ℝ≥0ˣ).ker := (ContinuousMonoidHom.fst _ _).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (m.splitOfGenerator g₀ hg₀))
  have hpr₁_coe (g : G) : (pr₁ g : G) = g * (g₀ ^ (m.zpowLog g).toAdd)⁻¹ :=
    m.coe_splitOfGenerator_fst g₀ hg₀ g
  { toFun := fun χ ↦ (χ g₀, m.restrictKer χ)
    invFun := fun p ↦ (pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm p.2)) *
      m.zpowChar p.1
    left_inv := fun χ ↦ ContinuousMonoidHom.ext fun g ↦ by
      have hg : g = (pr₁ g : G) * g₀ ^ (m.zpowLog g).toAdd := by
        rw [hpr₁_coe, inv_mul_cancel_right]
      calc ((pullback pr₁ (compactQuasiCharEquivPontryaginDual.symm (m.restrictKer χ)) *
            m.zpowChar (χ g₀)) g)
          = χ (pr₁ g) * χ g₀ ^ (m.zpowLog g).toAdd := by
            rw [ContinuousMonoidHom.mul_apply, zpowChar_apply]
            congr 1
            exact Units.ext (by
              rw [pullback_apply, coe_compactQuasiCharEquivPontryaginDual_symm_apply,
                coe_restrictKer_apply])
        _ = χ ((pr₁ g : G) * g₀ ^ (m.zpowLog g).toAdd) := by rw [map_mul, map_zpow]
        _ = χ g := by rw [← hg]
    right_inv := fun ⟨z, η⟩ ↦ Prod.ext
      (by
        have hpr₁ : pr₁ g₀ = 1 := Subtype.ext <| by
          rw [hpr₁_coe, m.zpowLog_of_norm_eq_base hg₀, toAdd_ofAdd, zpow_one, mul_inv_cancel]
          rfl
        simp [hpr₁, m.zpowLog_of_norm_eq_base hg₀])
      (by
        refine PontryaginDual.ext fun k ↦ Subtype.ext ?_
        have hprk : pr₁ k = k := Subtype.ext <| by
          rw [hpr₁_coe, (m.zpowLog_eq_one_iff k).mpr k.2]
          simp
        rw [coe_restrictKer_apply, ContinuousMonoidHom.mul_apply, m.zpowChar_apply_mem_ker _ k.2,
          mul_one, pullback_apply, hprk, coe_compactQuasiCharEquivPontryaginDual_symm_apply])
    map_mul' := fun χ ψ ↦ Prod.ext rfl (m.restrictKer.map_mul χ ψ)
    continuous_toFun := (continuous_eval_const g₀).prodMk m.restrictKer.continuous
    continuous_invFun :=
      ((pullback pr₁).continuous.comp
        (compactQuasiCharEquivPontryaginDual.symm.continuous.comp continuous_snd)).mul
        (m.continuous_zpowChar.comp continuous_fst) }

/-- Evaluating `m.equivProdOfGenerator g₀ hg₀` gives `(χ g₀, m.restrictKer χ)`. -/
@[simp]
theorem equivProdOfGenerator_apply [IsTopologicalGroup G] (m : DiscreteModulation G) (g₀ : G)
    (hg₀ : m.norm g₀ = m.base) (χ : QuasiCharacter G) :
    m.equivProdOfGenerator g₀ hg₀ χ = (χ g₀, m.restrictKer χ) := by
  rfl

/-- Evaluating `(m.equivProdOfGenerator g₀ hg₀).symm` at `(z, 1)` gives `m.zpowChar z`. -/
@[simp]
theorem equivProdOfGenerator_symm_apply_one [IsTopologicalGroup G] (m : DiscreteModulation G)
    (g₀ : G) (hg₀ : m.norm g₀ = m.base) (z : ℂˣ) :
    (m.equivProdOfGenerator g₀ hg₀).symm (z, 1) = m.zpowChar z := by
  apply (m.equivProdOfGenerator g₀ hg₀).injective
  rw [ContinuousMulEquiv.apply_symm_apply, equivProdOfGenerator_apply, m.restrictKer_zpowChar]
  apply Prod.ext
  · simp [m.zpowLog_of_norm_eq_base hg₀]
  · rfl

/-- Two quasi-characters agree on `G¹` iff they differ by a unique `m.zpowChar z`. -/
theorem existsUnique_mul_zpowChar_of_restrictKer_eq [IsTopologicalGroup G]
    (m : DiscreteModulation G) {χ ψ : QuasiCharacter G}
    (h : m.restrictKer ψ = m.restrictKer χ) :
    ∃! z : ℂˣ, ψ = χ * m.zpowChar z := by
  obtain ⟨g₀, hg₀⟩ := m.exists_norm_eq_base
  refine existsUnique_of_exists_of_unique ?_ fun z w hz hw ↦ ?_
  · let e := m.equivProdOfGenerator g₀ hg₀
    refine ⟨(e (χ⁻¹ * ψ)).1, ?_⟩
    have hker : m.restrictKer (χ⁻¹ * ψ) = 1 := by
      rw [map_mul, map_inv, h, inv_mul_cancel]
    have hpair : e (χ⁻¹ * ψ) = ((e (χ⁻¹ * ψ)).1, 1) := by
      refine Prod.ext rfl ?_
      rw [m.equivProdOfGenerator_apply]
      exact hker
    have hinv := congrArg e.symm hpair
    rw [e.symm_apply_apply] at hinv
    have hsymm : e.symm ((e (χ⁻¹ * ψ)).1, 1) = m.zpowChar (e (χ⁻¹ * ψ)).1 :=
      m.equivProdOfGenerator_symm_apply_one g₀ hg₀ (e (χ⁻¹ * ψ)).1
    rw [hsymm] at hinv
    calc ψ = χ * (χ⁻¹ * ψ) := (mul_inv_cancel_left χ ψ).symm
      _ = χ * m.zpowChar (e (χ⁻¹ * ψ)).1 := by rw [← hinv]
  · have hmul : χ * m.zpowChar z = χ * m.zpowChar w := hz.symm.trans hw
    have hcancel : m.zpowChar z = m.zpowChar w := by
      simpa using congrArg (χ⁻¹ * ·) hmul
    exact m.zpowChar_injective hcancel

/-- The canonical nonzero complex coordinate `z : ℂˣ` with `ψ = χ * m.zpowChar z` when
`m.restrictKer ψ = m.restrictKer χ` (and `1` otherwise). -/
def diffUnit [IsTopologicalGroup G] (m : DiscreteModulation G) (χ ψ : QuasiCharacter G) : ℂˣ := by
  classical
  exact if h : m.restrictKer ψ = m.restrictKer χ then
    (m.existsUnique_mul_zpowChar_of_restrictKer_eq h).choose
  else 1

/-- When `ψ` and `χ` agree on `G¹`, `χ * m.zpowChar (m.diffUnit χ ψ) = ψ`. -/
theorem mul_zpowChar_diffUnit [IsTopologicalGroup G] (m : DiscreteModulation G)
    {χ ψ : QuasiCharacter G} (h : m.restrictKer ψ = m.restrictKer χ) :
    χ * m.zpowChar (m.diffUnit χ ψ) = ψ := by
  classical
  have hdef : m.diffUnit χ ψ = (m.existsUnique_mul_zpowChar_of_restrictKer_eq h).choose :=
    dite_eq_left h
  rw [hdef]
  exact (m.existsUnique_mul_zpowChar_of_restrictKer_eq h).choose_spec.1.symm

/-- `m.diffUnit χ (χ * m.zpowChar z) = z`. -/
@[simp]
theorem diffUnit_mul_zpowChar [IsTopologicalGroup G] (m : DiscreteModulation G)
    (χ : QuasiCharacter G) (z : ℂˣ) :
    m.diffUnit χ (χ * m.zpowChar z) = z := by
  classical
  have h : m.restrictKer (χ * m.zpowChar z) = m.restrictKer χ := by
    rw [map_mul, m.restrictKer_zpowChar, mul_one]
  have hdef : m.diffUnit χ (χ * m.zpowChar z) =
      (m.existsUnique_mul_zpowChar_of_restrictKer_eq h).choose :=
    dite_eq_left h
  rw [hdef]
  exact ((m.existsUnique_mul_zpowChar_of_restrictKer_eq h).choose_spec.2 z rfl).symm

/-- `m.diffUnit χ χ = 1`. -/
@[simp]
theorem diffUnit_self [IsTopologicalGroup G] (m : DiscreteModulation G) (χ : QuasiCharacter G) :
    m.diffUnit χ χ = 1 := by
  have h1 : χ * m.zpowChar 1 = χ := by rw [m.zpowChar_one]; exact mul_one χ
  calc m.diffUnit χ χ = m.diffUnit χ (χ * m.zpowChar 1) := by rw [h1]
    _ = 1 := m.diffUnit_mul_zpowChar χ 1

/-- The canonical chart on `QuasiCharacter G` centered at `χ`, identifying the fiber
`{ψ | m.restrictKer ψ = m.restrictKer χ}` with `{z : ℂ | z ≠ 0}` via `z ↦ χ * m.zpowChar z`. -/
def chart [IsTopologicalGroup G] (m : DiscreteModulation G) (χ : QuasiCharacter G) :
    OpenPartialHomeomorph (QuasiCharacter G) ℂ where
  toFun := fun ψ ↦ (m.diffUnit χ ψ : ℂ)
  invFun := fun z ↦ if hz : z ≠ 0 then χ * m.zpowChar (Units.mk0 z hz) else χ
  source := {ψ | m.restrictKer ψ = m.restrictKer χ}
  target := {z : ℂ | z ≠ 0}
  map_source' := fun ψ _ ↦ (m.diffUnit χ ψ).ne_zero
  map_target' := fun z hz ↦ by
    have hz' : z ≠ 0 := hz
    change m.restrictKer (if hz0 : z ≠ 0 then χ * m.zpowChar (Units.mk0 z hz0) else χ) =
      m.restrictKer χ
    rw [dite_eq_left hz', map_mul, m.restrictKer_zpowChar, mul_one]
  left_inv' := fun ψ hψ ↦ by
    have hne : (m.diffUnit χ ψ : ℂ) ≠ 0 := (m.diffUnit χ ψ).ne_zero
    change (if hz0 : (m.diffUnit χ ψ : ℂ) ≠ 0 then
      χ * m.zpowChar (Units.mk0 (m.diffUnit χ ψ : ℂ) hz0) else χ) = ψ
    rw [dite_eq_left hne]
    have hu : Units.mk0 (m.diffUnit χ ψ : ℂ) hne = m.diffUnit χ ψ := Units.ext rfl
    rw [hu]
    exact m.mul_zpowChar_diffUnit hψ
  right_inv' := fun z hz ↦ by
    have hz' : z ≠ 0 := hz
    change (m.diffUnit χ (if hz0 : z ≠ 0 then χ * m.zpowChar (Units.mk0 z hz0) else χ) : ℂ) = z
    rw [dite_eq_left hz', m.diffUnit_mul_zpowChar]
    rfl
  open_source := by
    have : CompactSpace m.norm.ker := m.compact_ker
    exact (isOpen_discrete {m.restrictKer χ}).preimage m.restrictKer.continuous
  open_target := isOpen_ne
  continuousOn_toFun := by
    obtain ⟨g₀, hg₀⟩ := m.exists_norm_eq_base
    have hmul_cont : Continuous (fun ψ : QuasiCharacter G ↦ χ⁻¹ * ψ) :=
      (continuous_const (y := χ⁻¹)).mul continuous_id
    have hev_cont : Continuous (fun ψ : QuasiCharacter G ↦ (χ⁻¹ * ψ) g₀) :=
      (continuous_eval_const g₀).comp hmul_cont
    have hcont : Continuous fun ψ : QuasiCharacter G ↦ ((χ⁻¹ * ψ) g₀ : ℂ) :=
      Units.continuous_val.comp hev_cont
    refine hcont.continuousOn.congr fun ψ hψ ↦ ?_
    have hmul : χ⁻¹ * ψ = m.zpowChar (m.diffUnit χ ψ) := by
      have h1 := m.mul_zpowChar_diffUnit hψ
      calc χ⁻¹ * ψ = χ⁻¹ * (χ * m.zpowChar (m.diffUnit χ ψ)) := by rw [h1]
        _ = m.zpowChar (m.diffUnit χ ψ) := inv_mul_cancel_left _ _
    dsimp only
    rw [hmul, zpowChar_apply, m.zpowLog_of_norm_eq_base hg₀, toAdd_ofAdd, zpow_one]
  continuousOn_invFun := by
    have hcont_u : ContinuousOn (fun z : ℂ ↦ if hz : z ≠ 0 then Units.mk0 z hz else (1 : ℂˣ))
        {z : ℂ | z ≠ 0} := by
      refine Units.isEmbedding_val₀.continuousOn_iff.mpr ?_
      refine continuousOn_id.congr fun z hz ↦ ?_
      have hz' : z ≠ 0 := hz
      simp only [Function.comp_apply, id_eq]
      rw [dite_eq_left hz']
      rfl
    have hcomp : ContinuousOn (fun z : ℂ ↦ χ * m.zpowChar
        (if hz : z ≠ 0 then Units.mk0 z hz else (1 : ℂˣ))) {z : ℂ | z ≠ 0} :=
      (continuous_const.mul m.continuous_zpowChar).comp_continuousOn hcont_u
    refine hcomp.congr fun z hz ↦ ?_
    have hz' : z ≠ 0 := hz
    dsimp only
    rw [dite_eq_left hz', dite_eq_left hz']

/-- The source of `m.chart χ` is the fiber `{ψ | m.restrictKer ψ = m.restrictKer χ}`. -/
@[simp]
theorem chart_source [IsTopologicalGroup G] (m : DiscreteModulation G) (χ : QuasiCharacter G) :
    (m.chart χ).source = {ψ | m.restrictKer ψ = m.restrictKer χ} := by
  rfl

/-- The target of `m.chart χ` is `ℂ \ {0}`. -/
@[simp]
theorem chart_target [IsTopologicalGroup G] (m : DiscreteModulation G) (χ : QuasiCharacter G) :
    (m.chart χ).target = {z : ℂ | z ≠ 0} := by
  rfl

/-- On `z ≠ 0`, `(m.chart χ).symm z = χ * m.zpowChar (Units.mk0 z hz)`. -/
@[simp]
theorem chart_symm_apply_of_ne_zero [IsTopologicalGroup G] (m : DiscreteModulation G)
    (χ : QuasiCharacter G) {z : ℂ} (hz : z ≠ 0) :
    (m.chart χ).symm z = χ * m.zpowChar (Units.mk0 z hz) := by
  change (if hz' : z ≠ 0 then χ * m.zpowChar (Units.mk0 z hz') else χ) = _
  rw [dite_eq_left hz]

/-- Applying `m.chart χ` to `χ * m.zpowChar z` gives `(z : ℂ)`. -/
@[simp]
theorem chart_apply_mul_zpowChar [IsTopologicalGroup G] (m : DiscreteModulation G)
    (χ : QuasiCharacter G) (z : ℂˣ) :
    m.chart χ (χ * m.zpowChar z) = (z : ℂ) := by
  change (m.diffUnit χ (χ * m.zpowChar z) : ℂ) = (z : ℂ)
  rw [m.diffUnit_mul_zpowChar]

/-- Applying `m.chart χ` at `χ` gives `1`. -/
@[simp]
theorem chart_apply_self [IsTopologicalGroup G] (m : DiscreteModulation G) (χ : QuasiCharacter G) :
    m.chart χ χ = 1 := by
  change (m.diffUnit χ χ : ℂ) = 1
  simp

/-- The canonical section-independent `ChartedSpace ℂ` structure on `QuasiCharacter G` for a
discretely modulated group `G`. -/
@[instance_reducible]
def chartedSpace [IsTopologicalGroup G] (m : DiscreteModulation G) :
    ChartedSpace ℂ (QuasiCharacter G) where
  atlas := Set.range m.chart
  chartAt := m.chart
  mem_chart_source := fun _ ↦ rfl
  chart_mem_atlas := fun χ ↦ ⟨χ, rfl⟩

/-- The preferred chart at `χ` in `m.chartedSpace` is `m.chart χ`. -/
@[simp]
theorem chartAt_chartedSpace [IsTopologicalGroup G] (m : DiscreteModulation G)
    (χ : QuasiCharacter G) :
    @chartAt ℂ _ (QuasiCharacter G) _ m.chartedSpace χ = m.chart χ := by
  rfl

/-- The canonical atlas on `QuasiCharacter G` for a discretely modulated group makes it a complex
1-manifold (`C^ω` over `𝓘(ℂ)`): chart transitions on `ℂ \ {0}` are scalar multiplications. -/
theorem isManifold [IsTopologicalGroup G] (m : DiscreteModulation G) :
    let _ := m.chartedSpace
    IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := by
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω (QuasiCharacter G) ?_
  rintro _ _ ⟨χ₁, rfl⟩ ⟨χ₂, rfl⟩
  by_cases hker : m.restrictKer χ₁ = m.restrictKer χ₂
  · have heq : Set.EqOn ((m.chart χ₁).symm.trans (m.chart χ₂))
        (fun z : ℂ ↦ (m.diffUnit χ₂ χ₁ : ℂ) * z)
        ((m.chart χ₁).symm.trans (m.chart χ₂)).source := by
      intro z hz
      have hz_ne : z ≠ 0 := hz.1
      change (m.diffUnit χ₂ ((m.chart χ₁).symm z) : ℂ) = (m.diffUnit χ₂ χ₁ : ℂ) * z
      rw [m.chart_symm_apply_of_ne_zero χ₁ hz_ne]
      have h1 : χ₁ = χ₂ * m.zpowChar (m.diffUnit χ₂ χ₁) := (m.mul_zpowChar_diffUnit hker).symm
      have hprod : χ₁ * m.zpowChar (Units.mk0 z hz_ne) =
          χ₂ * m.zpowChar (m.diffUnit χ₂ χ₁ * Units.mk0 z hz_ne) := by
        calc χ₁ * m.zpowChar (Units.mk0 z hz_ne)
            = (χ₂ * m.zpowChar (m.diffUnit χ₂ χ₁)) * m.zpowChar (Units.mk0 z hz_ne) :=
                congrArg (· * m.zpowChar (Units.mk0 z hz_ne)) h1
          _ = χ₂ * (m.zpowChar (m.diffUnit χ₂ χ₁) * m.zpowChar (Units.mk0 z hz_ne)) :=
                mul_assoc χ₂ (m.zpowChar (m.diffUnit χ₂ χ₁)) (m.zpowChar (Units.mk0 z hz_ne))
          _ = χ₂ * m.zpowChar (m.diffUnit χ₂ χ₁ * Units.mk0 z hz_ne) := by
                rw [m.zpowChar_mul]
      rw [hprod, m.diffUnit_mul_zpowChar]
      simp
    exact ((contDiff_const.mul contDiff_id).contDiffOn).congr fun z hz ↦ heq (by simpa using hz)
  · have hempty : ((m.chart χ₁).symm.trans (m.chart χ₂)).source = ∅ := by
      ext z
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        chart_target, chart_source, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hz_ne
      rw [m.chart_symm_apply_of_ne_zero χ₁ hz_ne, map_mul, m.restrictKer_zpowChar, mul_one]
      exact hker
    have hpre : (𝓘(ℂ).symm ⁻¹' ((m.chart χ₁).symm.trans (m.chart χ₂)).source ∩ Set.range 𝓘(ℂ)) =
        ∅ := by
      rw [hempty]
      simp
    rw [hpre]
    exact contDiffOn_empty

/-- Given a generator `g₀` with `m.norm g₀ = m.base`, `QuasiCharacter G` is biholomorphic to
`ℂˣ × PontryaginDual G¹`. -/
def biholomorphUnitsOfGenerator [IsTopologicalGroup G] (m : DiscreteModulation G) (g₀ : G)
    (hg₀ : m.norm g₀ = m.base) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (QuasiCharacter G) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂˣ × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker) := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := m.isManifold
  let e := m.equivProdOfGenerator g₀ hg₀
  refine
    { toEquiv := e.toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · refine contMDiff_to_prodDiscrete_iff.mpr ⟨e.continuous, ?_⟩
    refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val fun χ ↦ ?_
    have hchart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (m.chart χ) χ :=
      (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := χ)).contMDiffAt
        ((m.chart χ).open_source.mem_nhds rfl)
    have hmul : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun ψ : QuasiCharacter G ↦ (χ g₀ : ℂ) * m.chart χ ψ) χ :=
      ((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt).comp χ hchart
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [(m.chart χ).open_source.mem_nhds rfl] with ψ hψ
    have hψ' : ψ = χ * m.zpowChar (m.diffUnit χ ψ) := (m.mul_zpowChar_diffUnit hψ).symm
    change (ψ g₀ : ℂ) = (χ g₀ : ℂ) * (m.diffUnit χ ψ : ℂ)
    conv_lhs => rw [hψ']
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, zpowChar_apply,
      m.zpowLog_of_norm_eq_base hg₀, toAdd_ofAdd, zpow_one]
  · refine contMDiff_from_prodDiscrete_iff.mpr fun η z₀ ↦ ?_
    let χ₀ : QuasiCharacter G := e.symm (1, η)
    have hsymm_cont : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun z : ℂˣ ↦ (m.chart χ₀).symm (z : ℂ)) z₀ :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := χ₀)).contMDiffAt
        (isOpen_ne.mem_nhds z₀.ne_zero)).comp z₀ Units.contMDiff_val.contMDiffAt
    refine hsymm_cont.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    change e.symm (z, η) = (m.chart χ₀).symm (z : ℂ)
    rw [m.chart_symm_apply_of_ne_zero χ₀ z.ne_zero]
    have hu : Units.mk0 (z : ℂ) z.ne_zero = z := Units.ext rfl
    rw [hu]
    apply e.injective
    rw [e.apply_symm_apply, map_mul]
    have h1 : e χ₀ = (1, η) := e.apply_symm_apply (1, η)
    have h2 : e (m.zpowChar z) = (z, 1) := by
      rw [m.equivProdOfGenerator_apply, m.restrictKer_zpowChar]
      apply Prod.ext
      · simp [m.zpowLog_of_norm_eq_base hg₀]
      · rfl
    rw [h1, h2]
    simp

/-- Evaluating `m.biholomorphUnitsOfGenerator g₀ hg₀` gives `(χ g₀, m.restrictKer χ)`. -/
theorem biholomorphUnitsOfGenerator_apply [IsTopologicalGroup G] (m : DiscreteModulation G)
    (g₀ : G) (hg₀ : m.norm g₀ = m.base) (χ : QuasiCharacter G) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    m.biholomorphUnitsOfGenerator g₀ hg₀ χ = (χ g₀, m.restrictKer χ) := by
  rfl

/-- Given a generator `g₀` with `m.norm g₀ = m.base`, `QuasiCharacter G` is biholomorphic to
`(ℂ ⧸ periodSubgroup m.one_lt_base) × PontryaginDual G¹`. -/
def biholomorphPeriodQuotientOfGenerator [IsTopologicalGroup G] (m : DiscreteModulation G)
    (g₀ : G) (hg₀ : m.norm g₀ = m.base) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (QuasiCharacter G) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((ℂ ⧸ periodSubgroup m.one_lt_base) × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker) := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := m.isManifold
  exact (m.biholomorphUnitsOfGenerator g₀ hg₀).trans
    (prodDiscreteCongrLeft (periodQuotientBiholomorph m.one_lt_base).symm)

/-- Evaluating `m.biholomorphPeriodQuotientOfGenerator g₀ hg₀` sends `χ` to
`((periodQuotientBiholomorph _).symm (χ g₀), m.restrictKer χ)`. -/
theorem biholomorphPeriodQuotientOfGenerator_apply [IsTopologicalGroup G]
    (m : DiscreteModulation G) (g₀ : G) (hg₀ : m.norm g₀ = m.base) (χ : QuasiCharacter G) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    m.biholomorphPeriodQuotientOfGenerator g₀ hg₀ χ =
      ((periodQuotientBiholomorph m.one_lt_base).symm (χ g₀), m.restrictKer χ) := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  dsimp only [biholomorphPeriodQuotientOfGenerator]
  rw [Diffeomorph.coe_trans, Function.comp_apply, m.biholomorphUnitsOfGenerator_apply,
    prodDiscreteCongrLeft_apply]

/-- Applying `periodQuotientBiholomorph` to the first coordinate of
`m.biholomorphPeriodQuotientOfGenerator g₀ hg₀ χ` recovers `χ g₀`. -/
theorem periodQuotientBiholomorph_biholomorphPeriodQuotientOfGenerator_fst [IsTopologicalGroup G]
    (m : DiscreteModulation G) (g₀ : G) (hg₀ : m.norm g₀ = m.base) (χ : QuasiCharacter G) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    periodQuotientBiholomorph m.one_lt_base
      (m.biholomorphPeriodQuotientOfGenerator g₀ hg₀ χ).1 = χ g₀ := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  rw [m.biholomorphPeriodQuotientOfGenerator_apply g₀ hg₀ χ]
  exact (periodQuotientBiholomorph m.one_lt_base).apply_symm_apply (χ g₀)

/-- Evaluating `(m.biholomorphPeriodQuotientOfGenerator g₀ hg₀).symm` at `([s], 1)` gives
`m.normPow s`. -/
theorem biholomorphPeriodQuotientOfGenerator_symm_apply_one [IsTopologicalGroup G]
    (m : DiscreteModulation G) (g₀ : G) (hg₀ : m.norm g₀ = m.base) (s : ℂ) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (m.biholomorphPeriodQuotientOfGenerator g₀ hg₀).symm (QuotientAddGroup.mk s, 1) =
      m.normPow s := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  apply (m.biholomorphPeriodQuotientOfGenerator g₀ hg₀).injective
  rw [Diffeomorph.coe_toEquiv]
  change (m.biholomorphPeriodQuotientOfGenerator g₀ hg₀)
      ((m.biholomorphPeriodQuotientOfGenerator g₀ hg₀).symm (QuotientAddGroup.mk s, 1)) = _
  rw [Diffeomorph.apply_symm_apply, m.biholomorphPeriodQuotientOfGenerator_apply g₀ hg₀,
    m.normPow_eq_zpowChar, m.zpowChar_apply, m.zpowLog_of_norm_eq_base hg₀, toAdd_ofAdd,
    zpow_one, Diffeomorph.symm_apply_apply, m.restrictKer_zpowChar]

/-- Given an inverse generator `π` with `m.norm π = m.base⁻¹` (such as a local uniformizer),
`QuasiCharacter G` is biholomorphic to
`(ℂ ⧸ periodSubgroup m.one_lt_base) × PontryaginDual G¹`. -/
def biholomorphPeriodQuotientOfInvGenerator [IsTopologicalGroup G] (m : DiscreteModulation G)
    (π : G) (hπ : m.norm π = m.base⁻¹) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (QuasiCharacter G) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((ℂ ⧸ periodSubgroup m.one_lt_base) × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker) :=
  m.biholomorphPeriodQuotientOfGenerator π⁻¹ (by rw [map_inv, hπ, inv_inv])

/-- Evaluating `m.biholomorphPeriodQuotientOfInvGenerator π hπ` sends `χ` to
`((periodQuotientBiholomorph _).symm (χ π⁻¹), m.restrictKer χ)`. -/
theorem biholomorphPeriodQuotientOfInvGenerator_apply [IsTopologicalGroup G]
    (m : DiscreteModulation G) (π : G) (hπ : m.norm π = m.base⁻¹) (χ : QuasiCharacter G) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    m.biholomorphPeriodQuotientOfInvGenerator π hπ χ =
      ((periodQuotientBiholomorph m.one_lt_base).symm (χ π⁻¹), m.restrictKer χ) :=
  m.biholomorphPeriodQuotientOfGenerator_apply π⁻¹ (by rw [map_inv, hπ, inv_inv]) χ

/-- Evaluating `(m.biholomorphPeriodQuotientOfInvGenerator π hπ).symm` at `([s], 1)` gives
`m.normPow s`. -/
theorem biholomorphPeriodQuotientOfInvGenerator_symm_apply_one [IsTopologicalGroup G]
    (m : DiscreteModulation G) (π : G) (hπ : m.norm π = m.base⁻¹) (s : ℂ) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (m.biholomorphPeriodQuotientOfInvGenerator π hπ).symm (QuotientAddGroup.mk s, 1) =
      m.normPow s :=
  m.biholomorphPeriodQuotientOfGenerator_symm_apply_one π⁻¹ (by rw [map_inv, hπ, inv_inv]) s

/-- Any continuous homomorphic section `τ : Subgroup.zpowers m.base →ₜ* G` of `m.norm` and any
choice of continuous quasi-character `χ₀ : Subgroup.zpowers m.base →ₜ* ℂˣ` induce a biholomorphism
`QuasiCharacter G ≃ₘ^ω (ℂ ⧸ periodSubgroup m.one_lt_base) × PontryaginDual G¹`. -/
def biholomorphPeriodQuotientOfSection [IsTopologicalGroup G] (m : DiscreteModulation G)
    (τ : Subgroup.zpowers m.base →ₜ* G) (hτ : ∀ x : Subgroup.zpowers m.base, m.norm (τ x) = x.1)
    (χ₀ : QuasiCharacter (Subgroup.zpowers m.base)) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (QuasiCharacter G) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((ℂ ⧸ periodSubgroup m.one_lt_base) × PontryaginDual (m.norm : G →* ℝ≥0ˣ).ker) := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := m.isManifold
  let g₀ : G := τ ⟨m.base, Subgroup.mem_zpowers m.base⟩
  have hg₀ : m.norm g₀ = m.base := hτ ⟨m.base, Subgroup.mem_zpowers m.base⟩
  let c₀ : ℂˣ := χ₀ ⟨m.base, Subgroup.mem_zpowers m.base⟩
  let shift : ℂˣ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂˣ :=
    { toEquiv := Equiv.mulLeft c₀⁻¹
      contMDiff_toFun := by
        refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
        have h : (Units.val ∘ ⇑(Equiv.mulLeft c₀⁻¹)) = fun z : ℂˣ ↦ (c₀⁻¹ : ℂ) * (z : ℂ) := by
          ext z; simp
        rw [h]
        exact (contDiff_const.mul contDiff_id).contMDiff.comp Units.contMDiff_val
      contMDiff_invFun := by
        refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
        have h : (Units.val ∘ ⇑(Equiv.mulLeft c₀⁻¹).symm) = fun z : ℂˣ ↦ (c₀ : ℂ) * (z : ℂ) := by
          ext z; simp
        rw [h]
        exact (contDiff_const.mul contDiff_id).contMDiff.comp Units.contMDiff_val }
  exact ((m.biholomorphUnitsOfGenerator g₀ hg₀).trans (prodDiscreteCongrLeft shift)).trans
    (prodDiscreteCongrLeft (periodQuotientBiholomorph m.one_lt_base).symm)

/-- Evaluating `m.biholomorphPeriodQuotientOfSection τ hτ χ₀` sends `χ` to the shifted period
class of `χ (τ m.base)` paired with `m.restrictKer χ`. -/
theorem biholomorphPeriodQuotientOfSection_apply [IsTopologicalGroup G]
    (m : DiscreteModulation G) (τ : Subgroup.zpowers m.base →ₜ* G)
    (hτ : ∀ x : Subgroup.zpowers m.base, m.norm (τ x) = x.1)
    (χ₀ : QuasiCharacter (Subgroup.zpowers m.base)) (χ : QuasiCharacter G) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    m.biholomorphPeriodQuotientOfSection τ hτ χ₀ χ =
      ((periodQuotientBiholomorph m.one_lt_base).symm
          ((χ₀ ⟨m.base, Subgroup.mem_zpowers m.base⟩)⁻¹ *
            χ (τ ⟨m.base, Subgroup.mem_zpowers m.base⟩)),
        m.restrictKer χ) := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  dsimp only [biholomorphPeriodQuotientOfSection]
  rw [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_trans, Function.comp_apply,
    m.biholomorphUnitsOfGenerator_apply, prodDiscreteCongrLeft_apply, prodDiscreteCongrLeft_apply]
  rfl

/-- Evaluating `(m.biholomorphPeriodQuotientOfSection τ hτ χ₀).symm` at `([s], 1)` gives the
unramified shift `m.zpowChar (χ₀ m.base) * m.normPow s`. -/
theorem biholomorphPeriodQuotientOfSection_symm_apply_one [IsTopologicalGroup G]
    (m : DiscreteModulation G) (τ : Subgroup.zpowers m.base →ₜ* G)
    (hτ : ∀ x : Subgroup.zpowers m.base, m.norm (τ x) = x.1)
    (χ₀ : QuasiCharacter (Subgroup.zpowers m.base)) (s : ℂ) :
    let _ := m.compact_ker
    let _ := m.chartedSpace
    (m.biholomorphPeriodQuotientOfSection τ hτ χ₀).symm (QuotientAddGroup.mk s, 1) =
      m.zpowChar (χ₀ ⟨m.base, Subgroup.mem_zpowers m.base⟩) * m.normPow s := by
  let _ : CompactSpace (m.norm : G →* ℝ≥0ˣ).ker := m.compact_ker
  let _ : ChartedSpace ℂ (QuasiCharacter G) := m.chartedSpace
  apply (m.biholomorphPeriodQuotientOfSection τ hτ χ₀).injective
  rw [Diffeomorph.coe_toEquiv]
  change (m.biholomorphPeriodQuotientOfSection τ hτ χ₀)
      ((m.biholomorphPeriodQuotientOfSection τ hτ χ₀).symm (QuotientAddGroup.mk s, 1)) = _
  have hg₀ : m.norm (τ ⟨m.base, Subgroup.mem_zpowers m.base⟩) = m.base :=
    hτ ⟨m.base, Subgroup.mem_zpowers m.base⟩
  rw [Diffeomorph.apply_symm_apply, m.biholomorphPeriodQuotientOfSection_apply τ hτ χ₀,
    m.normPow_eq_zpowChar, ContinuousMonoidHom.mul_apply, m.zpowChar_apply, m.zpowChar_apply,
    m.zpowLog_of_norm_eq_base hg₀, toAdd_ofAdd, zpow_one, zpow_one, inv_mul_cancel_left,
    Diffeomorph.symm_apply_apply, map_mul, m.restrictKer_zpowChar, m.restrictKer_zpowChar,
    mul_one]

end DiscreteModulation

end NumberField.IdelicZeta.QuasiCharSurface
