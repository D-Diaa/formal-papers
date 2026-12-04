/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Defs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Modulated Abelian Topological Groups and Compact Abelian Lie Quotients

This module formalizes commutative topological groups equipped with a proper continuous modulus
homomorphism `modulus : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic right inverse
`sectionHom : ℝ≥0ˣ →ₜ* G`, unifying their splitting theory, monogenic compact quotients
$G / \gamma^{\mathbb{Z}}$, compact abelian Lie quotients, canonical examples (including idele class
groups of number fields), and second countability theorems under standard Lean axioms.

## Main definitions

- `ModulatedBruhat.ModulatedGroup`: typeclass packaging a continuous proper modulus homomorphism
  `modulus : G →ₜ* ℝ≥0ˣ` (`mod`) and a continuous homomorphic section
  `sectionHom : ℝ≥0ˣ →ₜ* G` (`sec`).
- `ModulatedBruhat.ModulatedGroup.ofCompactKer`: constructor for `ModulatedGroup` from a
  continuous modulus, a continuous homomorphic section, and compactness of its kernel.
- `ModulatedBruhat.nnrealUnitsToReal`, `ModulatedBruhat.expNNRealUnits`,
  `ModulatedBruhat.expNNRealUnitsEquiv`, `ModulatedBruhat.expNNRealUnitsHom`,
  `ModulatedBruhat.logNNRealUnitsHomeomorph`: positive-real coercion and the exponential and
  logarithmic topological group isomorphisms `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` and `ℝ≥0ˣ ≃ₜ ℝ`.
- `ModulatedBruhat.modReal`, `ModulatedBruhat.logMod`, `ModulatedBruhat.ModulatedGroup.logMod`:
  real-valued and logarithmic modulus maps.
- `ModulatedBruhat.normOneSubgroup`, `ModulatedBruhat.ModulatedGroup.kerMod`: the compact
  norm-one subgroup `ker modulus`.
- `ModulatedBruhat.sectionExp`, `ModulatedBruhat.ModulatedGroup.expSec`,
  `ModulatedBruhat.unitPart`: logarithmic sections `ℝ → G` and the norm-one projection.
- `ModulatedBruhat.kerProdEquiv`, `ModulatedBruhat.ModulatedGroup.splitEquiv`,
  `ModulatedBruhat.logSplittingEquiv`, `ModulatedBruhat.ModulatedGroup.logSplitEquiv`:
  canonical topological splittings `G ≃ₜ* normOneSubgroup G × ℝ≥0ˣ`,
  `G ≃ₜ* normOneSubgroup G × Multiplicative ℝ`, and `G ≃ₜ M.kerMod × ℝ`.
- `ModulatedBruhat.ModulatedGroup.zpowSubgroup`, `ModulatedBruhat.ModulatedGroup.QuotientZPow`,
  `ModulatedBruhat.ModulatedGroup.quotientZPowMk`,
  `ModulatedBruhat.ModulatedGroup.kerModQuotientAction`: the cyclic subgroup $\gamma^{\mathbb{Z}}$,
  quotient group $G / \gamma^{\mathbb{Z}}$, quotient map, and $G_1$-action.
- `ModulatedBruhat.FinAbGroupCarrier`, `ModulatedBruhat.CompactAbelianLieQuotient`: finite
  discrete abelian carriers and compact abelian Lie quotients $K \to \mathbb{T}^d \times Q$.
- `ModulatedBruhat.DiscreteZMod2`, `ModulatedBruhat.modulatedGroupNNRealUnits`,
  `ModulatedBruhat.modulatedGroupProdCompact`, `ModulatedBruhat.modulatedGroupCircleProd`,
  `ModulatedBruhat.modulatedGroupProfiniteProd`, `ModulatedBruhat.modulatedGroupIdeleClass`,
  `ModulatedBruhat.modulatedGroupIdeleClassGroup`: concrete canonical modulated group instances.

## Main results

- `ModulatedBruhat.normOneSubgroup` / `ModulatedBruhat.ModulatedGroup.compactSpace_kerMod`:
  closedness and compactness of the norm-one subgroup, and surjectivity of the modulus.
- `ModulatedBruhat.ModulatedGroup.locallyCompactSpace`: every modulated group is locally compact.
- `ModulatedBruhat.one_lt_modReal_sectionExp_one`, `ModulatedBruhat.exists_one_lt_modReal`:
  existence of elements with modulus strictly greater than `1`.
- `ModulatedBruhat.ModulatedGroup.isClosed_zpowSubgroup`,
  `ModulatedBruhat.ModulatedGroup.t2Space_quotientZPow`,
  `ModulatedBruhat.ModulatedGroup.compactSpace_quotientZPow`,
  `ModulatedBruhat.ModulatedGroup.secondCountableTopology_quotientZPow`: closedness of
  $\gamma^{\mathbb{Z}}$ and compactness, Hausdorffness, and second countability of
  $G / \gamma^{\mathbb{Z}}$.
- `ModulatedBruhat.secondCountableTopology_nnrealUnits`,
  `ModulatedBruhat.secondCountableTopology_ideleClassGroup`: second countability of `ℝ≥0ˣ`,
  number fields, adeles, ideles, and idele class groups `IdeleClassGroup (𝓞 K) K`.

## References

- F. Bruhat (1961), *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes $\mathfrak{p}$-adiques*, Bull. Soc. Math. France 89, 43–75.
- M. S. Osborne (1975), *On the Schwartz-Bruhat space and the Paley-Wiener theorem for locally
  compact abelian groups*, J. Funct. Anal. 19, 40–49.
- S. A. Morris (1977), *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*,
  London Math. Soc. Lecture Note Ser. 29, Cambridge Univ. Press.
- W. Rudin (1990), *Fourier Analysis on Groups*, Wiley Classics Library, John Wiley & Sons.
- A. Connes (1999), *Trace formula in noncommutative geometry and the zeros of the Riemann zeta
  function*, Selecta Math. (N.S.) 5(1), 29–106.
- N. Bourbaki (2003), *Topological Vector Spaces: Chapters 1–5*, Springer-Verlag, Berlin.
- R. Meyer (2005), *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. 127(3), 519–595.
- G. B. Folland (2016), *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press.

## Tags

modulated group, locally compact abelian group, bruhat-schwartz space, compact abelian lie quotient,
idele class group, second countability
-/

public section
noncomputable section

open Filter Function NumberField Set TauCeti.GlobalNumberFields Topology
open scoped NNReal

namespace ModulatedBruhat

/-- A commutative topological group equipped with a proper continuous modulus homomorphism
`modulus : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`. -/
class ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] where
  /-- The continuous modulus homomorphism to the multiplicative group of positive reals. -/
  modulus : G →ₜ* ℝ≥0ˣ
  /-- A continuous homomorphic right inverse of `modulus`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- The section is a right inverse of `modulus`. -/
  modulus_sectionHom : ∀ t : ℝ≥0ˣ, modulus (sectionHom t) = t
  /-- The modulus homomorphism is a proper map (in particular, its kernel is compact). -/
  isProperMap_modulus : IsProperMap modulus

attribute [simp] ModulatedGroup.modulus_sectionHom

/-- Construct a `ModulatedGroup` structure from a continuous modulus homomorphism, a continuous
homomorphic right inverse, and compactness of the kernel. -/
@[instance_reducible, expose]
def ModulatedGroup.ofCompactKer {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (modulus : G →ₜ* ℝ≥0ˣ) (sectionHom : ℝ≥0ˣ →ₜ* G)
    (modulus_sectionHom : ∀ t : ℝ≥0ˣ, modulus (sectionHom t) = t)
    [CompactSpace modulus.toMonoidHom.ker] : ModulatedGroup G where
  modulus := modulus
  sectionHom := sectionHom
  modulus_sectionHom := modulus_sectionHom
  isProperMap_modulus := by
    let e := ContinuousMulEquiv.kerProdOfRightInverse modulus sectionHom modulus_sectionHom
      (N := modulus.toMonoidHom.ker) (fun _ ↦ MonoidHom.mem_ker)
    have hcomp : (modulus : G → ℝ≥0ˣ) = Prod.snd ∘ e := by
      funext g
      exact (ContinuousMulEquiv.kerProdOfRightInverse_apply_snd
        modulus sectionHom modulus_sectionHom (fun _ ↦ MonoidHom.mem_ker) g).symm
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap

/-- The `modulus` field of `ModulatedGroup.ofCompactKer` is the given homomorphism `modulus`. -/
@[simp]
theorem ModulatedGroup.ofCompactKer_modulus {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (modulus : G →ₜ* ℝ≥0ˣ) (sectionHom : ℝ≥0ˣ →ₜ* G)
    (modulus_sectionHom : ∀ t : ℝ≥0ˣ, modulus (sectionHom t) = t)
    [CompactSpace modulus.toMonoidHom.ker] :
    (ModulatedGroup.ofCompactKer modulus sectionHom modulus_sectionHom).modulus = modulus :=
  (rfl)

/-- The `sectionHom` field of `ModulatedGroup.ofCompactKer` is the given homomorphism
`sectionHom`. -/
@[simp]
theorem ModulatedGroup.ofCompactKer_sectionHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (modulus : G →ₜ* ℝ≥0ˣ) (sectionHom : ℝ≥0ˣ →ₜ* G)
    (modulus_sectionHom : ∀ t : ℝ≥0ˣ, modulus (sectionHom t) = t)
    [CompactSpace modulus.toMonoidHom.ker] :
    (ModulatedGroup.ofCompactKer modulus sectionHom modulus_sectionHom).sectionHom = sectionHom :=
  (rfl)

/-! ### Exponential and logarithmic isomorphisms `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` and `ℝ≥0ˣ ≃ₜ ℝ` -/

/-- The positive real value of an element of `ℝ≥0ˣ`. -/
@[expose]
def nnrealUnitsToReal (t : ℝ≥0ˣ) : ℝ := ((t : ℝ≥0) : ℝ)

/-- `nnrealUnitsToReal t` is strictly positive. -/
@[simp]
theorem nnrealUnitsToReal_pos (t : ℝ≥0ˣ) : 0 < nnrealUnitsToReal t :=
  NNReal.coe_pos.mpr (Units.ne_zero t |>.bot_lt)

/-- `nnrealUnitsToReal 1 = 1`. -/
@[simp]
theorem nnrealUnitsToReal_one : nnrealUnitsToReal 1 = 1 :=
  (rfl)

/-- `nnrealUnitsToReal` is multiplicative. -/
@[simp]
theorem nnrealUnitsToReal_mul (s t : ℝ≥0ˣ) :
    nnrealUnitsToReal (s * t) = nnrealUnitsToReal s * nnrealUnitsToReal t :=
  (rfl)

/-- `nnrealUnitsToReal` sends inverses to reciprocals. -/
@[simp]
theorem nnrealUnitsToReal_inv (t : ℝ≥0ˣ) :
    nnrealUnitsToReal t⁻¹ = (nnrealUnitsToReal t)⁻¹ := by
  simp [nnrealUnitsToReal]

/-- `nnrealUnitsToReal` commutes with integer powers. -/
@[simp]
theorem nnrealUnitsToReal_zpow (t : ℝ≥0ˣ) (k : ℤ) :
    nnrealUnitsToReal (t ^ k) = (nnrealUnitsToReal t) ^ k := by
  change (((t ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ) ^ k
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, NNReal.coe_pow]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      NNReal.coe_inv, NNReal.coe_pow]

/-- `nnrealUnitsToReal` is continuous. -/
@[fun_prop]
theorem continuous_nnrealUnitsToReal : Continuous nnrealUnitsToReal :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- The exponential map sending `u : ℝ` to the positive real unit `exp u : ℝ≥0ˣ`. -/
def expNNRealUnits (u : ℝ) : ℝ≥0ˣ :=
  Units.mk0 (⟨Real.exp u, (Real.exp_pos u).le⟩ : ℝ≥0)
    (fun h ↦ (Real.exp_pos u).ne' (congrArg NNReal.toReal h))

/-- Definitional unfolding of `expNNRealUnits`. -/
theorem expNNRealUnits_def (u : ℝ) :
    expNNRealUnits u =
      Units.mk0 (⟨Real.exp u, (Real.exp_pos u).le⟩ : ℝ≥0)
        (fun h : (⟨Real.exp u, (Real.exp_pos u).le⟩ : ℝ≥0) = 0 ↦
          (Real.exp_pos u).ne' (congrArg NNReal.toReal h)) :=
  (rfl)

/-- The real coercion of `expNNRealUnits u` is `Real.exp u`. -/
@[simp]
theorem coe_expNNRealUnits (u : ℝ) : ((expNNRealUnits u : ℝ≥0) : ℝ) = Real.exp u :=
  (rfl)

/-- `nnrealUnitsToReal (expNNRealUnits u) = Real.exp u`. -/
@[simp]
theorem nnrealUnitsToReal_expNNRealUnits (u : ℝ) :
    nnrealUnitsToReal (expNNRealUnits u) = Real.exp u :=
  (rfl)

/-- `expNNRealUnits 0 = 1`. -/
@[simp]
theorem expNNRealUnits_zero : expNNRealUnits 0 = 1 := by
  ext
  simp

/-- `expNNRealUnits` sends addition to multiplication. -/
@[simp]
theorem expNNRealUnits_add (u v : ℝ) :
    expNNRealUnits (u + v) = expNNRealUnits u * expNNRealUnits v := by
  ext
  simp [Real.exp_add]

/-- `expNNRealUnits` sends negation to inversion. -/
@[simp]
theorem expNNRealUnits_neg (u : ℝ) : expNNRealUnits (-u) = (expNNRealUnits u)⁻¹ := by
  ext
  simp [Real.exp_neg]

/-- `expNNRealUnits (Real.log (nnrealUnitsToReal t)) = t`. -/
@[simp]
theorem expNNRealUnits_log (t : ℝ≥0ˣ) :
    expNNRealUnits (Real.log (nnrealUnitsToReal t)) = t := by
  apply Units.ext
  apply NNReal.coe_injective
  exact Real.exp_log (nnrealUnitsToReal_pos t)

/-- Logarithmic right-inverse identity `Real.log (nnrealUnitsToReal (expNNRealUnits u)) = u`. -/
theorem log_nnrealUnitsToReal_exp (u : ℝ) :
    Real.log (nnrealUnitsToReal (expNNRealUnits u)) = u := by
  simp [Real.log_exp]

/-- `expNNRealUnits` is continuous. -/
@[fun_prop]
theorem continuous_expNNRealUnits : Continuous expNNRealUnits := by
  rw [Units.continuous_iff]
  refine ⟨Real.continuous_exp.subtype_mk _, ?_⟩
  have hinv : (fun u : ℝ ↦ (↑(expNNRealUnits u)⁻¹ : ℝ≥0)) =
      fun u : ℝ ↦ ⟨Real.exp (-u), (Real.exp_pos (-u)).le⟩ := by
    funext u
    ext
    simp [Real.exp_neg]
    rfl
  rw [hinv]
  exact (Real.continuous_exp.comp continuous_neg).subtype_mk _

/-- The exponential topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`. -/
def expNNRealUnitsEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun u := expNNRealUnits (Multiplicative.toAdd u)
  invFun t := Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))
  left_inv u := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd u))) = u
    rw [Real.log_exp]
    rfl
  right_inv t := by
    ext
    change Real.exp (Real.log ((t : ℝ≥0) : ℝ)) = ((t : ℝ≥0) : ℝ)
    exact Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)
  map_mul' u v := by
    change expNNRealUnits (Multiplicative.toAdd u + Multiplicative.toAdd v) =
      expNNRealUnits (Multiplicative.toAdd u) * expNNRealUnits (Multiplicative.toAdd v)
    exact expNNRealUnits_add _ _
  continuous_toFun := continuous_expNNRealUnits.comp continuous_toAdd
  continuous_invFun := by
    refine continuous_ofAdd.comp ?_
    exact (NNReal.continuous_coe.comp Units.continuous_val).log fun t ↦
      (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'

/-- Forward evaluation of `expNNRealUnitsEquiv`. -/
@[simp]
theorem expNNRealUnitsEquiv_apply (u : Multiplicative ℝ) :
    expNNRealUnitsEquiv u = expNNRealUnits (Multiplicative.toAdd u) :=
  (rfl)

/-- Inverse evaluation of `expNNRealUnitsEquiv`. -/
@[simp]
theorem expNNRealUnitsEquiv_symm_apply (t : ℝ≥0ˣ) :
    expNNRealUnitsEquiv.symm t = Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ)) :=
  (rfl)

/-- The topological isomorphism `ℝ≥0ˣ ≃ₜ ℝ` given by `log` and `exp`. -/
def logNNRealUnitsHomeomorph : ℝ≥0ˣ ≃ₜ ℝ where
  toFun t := Real.log (nnrealUnitsToReal t)
  invFun := expNNRealUnits
  left_inv := expNNRealUnits_log
  right_inv := log_nnrealUnitsToReal_exp
  continuous_toFun := continuous_nnrealUnitsToReal.log fun t ↦ (nnrealUnitsToReal_pos t).ne'
  continuous_invFun := continuous_expNNRealUnits

/-- Forward evaluation of `logNNRealUnitsHomeomorph`. -/
@[simp]
theorem logNNRealUnitsHomeomorph_apply (t : ℝ≥0ˣ) :
    logNNRealUnitsHomeomorph t = Real.log (nnrealUnitsToReal t) :=
  (rfl)

/-- Inverse evaluation of `logNNRealUnitsHomeomorph`. -/
@[simp]
theorem logNNRealUnitsHomeomorph_symm_apply (u : ℝ) :
    logNNRealUnitsHomeomorph.symm u = expNNRealUnits u :=
  (rfl)

/-- `logNNRealUnitsHomeomorph` sends products to sums. -/
theorem logNNRealUnitsHomeomorph_mul (s t : ℝ≥0ˣ) :
    logNNRealUnitsHomeomorph (s * t) =
      logNNRealUnitsHomeomorph s + logNNRealUnitsHomeomorph t := by
  simp [Real.log_mul (nnrealUnitsToReal_pos s).ne' (nnrealUnitsToReal_pos t).ne']

/-- `logNNRealUnitsHomeomorph` sends `1` to `0`. -/
theorem logNNRealUnitsHomeomorph_one : logNNRealUnitsHomeomorph 1 = 0 := by
  simp

/-- `logNNRealUnitsHomeomorph` sends inverses to negations. -/
theorem logNNRealUnitsHomeomorph_inv (t : ℝ≥0ˣ) :
    logNNRealUnitsHomeomorph t⁻¹ = -logNNRealUnitsHomeomorph t := by
  simp [Real.log_inv]

/-- `logNNRealUnitsHomeomorph` sends integer powers to scalar multiples. -/
theorem logNNRealUnitsHomeomorph_zpow (t : ℝ≥0ˣ) (k : ℤ) :
    logNNRealUnitsHomeomorph (t ^ k) = (k : ℝ) * logNNRealUnitsHomeomorph t := by
  simp [Real.log_zpow]

/-- `expNNRealUnits` as a continuous group homomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ`. -/
def expNNRealUnitsHom : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun u := expNNRealUnits u.toAdd
  map_one' := expNNRealUnits_zero
  map_mul' u v := expNNRealUnits_add u.toAdd v.toAdd
  continuous_toFun := continuous_expNNRealUnits

/-- Forward evaluation of `expNNRealUnitsHom`. -/
@[simp]
theorem expNNRealUnitsHom_apply (u : Multiplicative ℝ) :
    expNNRealUnitsHom u = expNNRealUnits (Multiplicative.toAdd u) :=
  (rfl)

/-! ### Derived API for a `ModulatedGroup` -/

section ModulatedGroupAPI

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ModulatedGroup G]

/-- The real-valued modulus of an element of a modulated group. -/
def modReal (g : G) : ℝ :=
  ((ModulatedGroup.modulus g : ℝ≥0) : ℝ)

/-- Definitional unfolding of `modReal`. -/
theorem modReal_def (g : G) : modReal g = ((ModulatedGroup.modulus g : ℝ≥0) : ℝ) :=
  (rfl)

/-- The real-valued modulus of `1` is `1`. -/
@[simp]
theorem modReal_one : modReal (1 : G) = 1 := by
  simp [modReal]

/-- The real-valued modulus is multiplicative. -/
@[simp]
theorem modReal_mul (g h : G) : modReal (g * h) = modReal g * modReal h := by
  simp [modReal]

/-- The real-valued modulus sends inverses to reciprocals. -/
@[simp]
theorem modReal_inv (g : G) : modReal g⁻¹ = (modReal g)⁻¹ := by
  simp [modReal]

/-- The real-valued modulus commutes with natural powers. -/
@[simp]
theorem modReal_pow (g : G) (n : ℕ) : modReal (g ^ n) = (modReal g) ^ n := by
  simp [modReal]

/-- The real-valued modulus commutes with integer powers. -/
@[simp]
theorem modReal_zpow (g : G) (n : ℤ) : modReal (g ^ n) = (modReal g) ^ n := by
  simp [modReal]

/-- The real-valued modulus is strictly positive. -/
theorem modReal_pos (g : G) : 0 < modReal g :=
  NNReal.coe_pos.mpr (ModulatedGroup.modulus g).ne_zero.bot_lt

/-- The real-valued modulus is nonzero. -/
theorem modReal_ne_zero (g : G) : modReal g ≠ 0 :=
  (modReal_pos g).ne'

/-- The real-valued modulus is continuous. -/
@[fun_prop]
theorem continuous_modReal : Continuous (modReal (G := G)) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp ModulatedGroup.modulus.continuous)

/-- Applying `modReal` to `sectionHom t` returns the real value of `t`. -/
@[simp]
theorem modReal_sectionHom (t : ℝ≥0ˣ) :
    modReal (ModulatedGroup.sectionHom (G := G) t) = ((t : ℝ≥0) : ℝ) := by
  simp [modReal]

/-- The logarithmic modulus `log (modReal g)` of an element of a modulated group. -/
def logMod (g : G) : ℝ :=
  Real.log (modReal g)

/-- Definitional unfolding of `logMod`. -/
theorem logMod_def (g : G) : logMod g = Real.log (modReal g) :=
  (rfl)

/-- The logarithmic modulus of `1` is `0`. -/
@[simp]
theorem logMod_one : logMod (1 : G) = 0 := by
  simp [logMod]

/-- The logarithmic modulus sends products to sums. -/
@[simp]
theorem logMod_mul (g h : G) : logMod (g * h) = logMod g + logMod h := by
  simp [logMod, Real.log_mul (modReal_ne_zero g) (modReal_ne_zero h)]

/-- The logarithmic modulus sends inverses to negatives. -/
@[simp]
theorem logMod_inv (g : G) : logMod g⁻¹ = -logMod g := by
  simp [logMod]

/-- The logarithmic modulus sends natural powers to scalar multiples. -/
@[simp]
theorem logMod_pow (g : G) (n : ℕ) : logMod (g ^ n) = n * logMod g := by
  simp [logMod]

/-- The logarithmic modulus sends integer powers to scalar multiples. -/
@[simp]
theorem logMod_zpow (g : G) (n : ℤ) : logMod (g ^ n) = n * logMod g := by
  simp [logMod]

/-- Exponentiating `logMod g` recovers `modReal g`. -/
theorem exp_logMod (g : G) : Real.exp (logMod g) = modReal g :=
  Real.exp_log (modReal_pos g)

/-- `logMod g` is strictly positive if and only if `1 < modReal g`. -/
theorem logMod_pos_iff (g : G) : 0 < logMod g ↔ 1 < modReal g :=
  Real.log_pos_iff (modReal_pos g).le

/-- If `1 < modReal g`, then `0 < logMod g`. -/
theorem logMod_pos_of_one_lt {g : G} (hg : 1 < modReal g) : 0 < logMod g :=
  (logMod_pos_iff g).mpr hg

/-- The logarithmic modulus is continuous. -/
@[fun_prop]
theorem continuous_logMod : Continuous (logMod (G := G)) :=
  continuous_modReal.log modReal_ne_zero

/-! ### The norm-one subgroup -/

variable (G) in
/-- The norm-one subgroup of a modulated group, defined as the kernel of
`ModulatedGroup.modulus`. -/
def normOneSubgroup : Subgroup G :=
  (ModulatedGroup.modulus (G := G)).toMonoidHom.ker

/-- Definitional unfolding of `normOneSubgroup`. -/
theorem normOneSubgroup_def :
    normOneSubgroup G = (ModulatedGroup.modulus (G := G)).toMonoidHom.ker :=
  (rfl)

/-- An element lies in `normOneSubgroup G` if and only if its modulus is `1`. -/
@[simp]
theorem mem_normOneSubgroup_iff {g : G} :
    g ∈ normOneSubgroup G ↔ ModulatedGroup.modulus g = 1 :=
  MonoidHom.mem_ker

/-- An element lies in `normOneSubgroup G` if and only if its real-valued modulus is `1`. -/
theorem mem_normOneSubgroup_iff_modReal {g : G} :
    g ∈ normOneSubgroup G ↔ modReal g = 1 := by
  rw [mem_normOneSubgroup_iff, modReal_def]
  constructor
  · intro h
    simp [h]
  · intro h
    exact Units.ext (NNReal.coe_injective h)

/-- An element lies in `normOneSubgroup G` if and only if its logarithmic modulus is `0`. -/
theorem mem_normOneSubgroup_iff_logMod {g : G} :
    g ∈ normOneSubgroup G ↔ logMod g = 0 := by
  rw [mem_normOneSubgroup_iff_modReal, logMod_def]
  constructor
  · intro h
    simp [h]
  · intro h
    have hexp := congrArg Real.exp h
    rw [Real.exp_log (modReal_pos g), Real.exp_zero] at hexp
    exact hexp

/-- The norm-one subgroup is a closed subset of `G`. -/
theorem isClosed_normOneSubgroup : IsClosed (normOneSubgroup G : Set G) :=
  isClosed_singleton.preimage ModulatedGroup.modulus.continuous

/-- The norm-one subgroup of a modulated group is compact. -/
instance instCompactSpaceNormOneSubgroup : CompactSpace (normOneSubgroup G) :=
  isCompact_iff_compactSpace.mp <|
    ModulatedGroup.isProperMap_modulus.isCompact_preimage isCompact_singleton

/-- The norm-one subgroup is a topological group. -/
instance instIsTopologicalGroupNormOneSubgroup : IsTopologicalGroup (normOneSubgroup G) :=
  inferInstance

/-- The norm-one subgroup is a commutative group. -/
instance instCommGroupNormOneSubgroup : CommGroup (normOneSubgroup G) :=
  inferInstance

/-! ### Logarithmic section and norm-one projection -/

variable (G) in
/-- The logarithmic section `u ↦ sectionHom (exp u)` into a modulated group. -/
def sectionExp (u : ℝ) : G :=
  ModulatedGroup.sectionHom (expNNRealUnits u)

/-- Definitional unfolding of `sectionExp`. -/
theorem sectionExp_def (u : ℝ) : sectionExp G u = ModulatedGroup.sectionHom (expNNRealUnits u) :=
  (rfl)

/-- `sectionExp G 0 = 1`. -/
@[simp]
theorem sectionExp_zero : sectionExp G 0 = 1 := by
  simp [sectionExp]

/-- `sectionExp G` sends addition to multiplication. -/
@[simp]
theorem sectionExp_add (u v : ℝ) : sectionExp G (u + v) = sectionExp G u * sectionExp G v := by
  simp [sectionExp]

/-- `sectionExp G` sends negation to inversion. -/
@[simp]
theorem sectionExp_neg (u : ℝ) : sectionExp G (-u) = (sectionExp G u)⁻¹ := by
  simp [sectionExp]

/-- The real-valued modulus of `sectionExp G u` is `Real.exp u`. -/
@[simp]
theorem modReal_sectionExp (u : ℝ) : modReal (sectionExp G u) = Real.exp u := by
  simp [sectionExp]

/-- The logarithmic modulus of `sectionExp G u` is `u`. -/
@[simp]
theorem logMod_sectionExp (u : ℝ) : logMod (sectionExp G u) = u := by
  simp [logMod]

/-- The logarithmic section `sectionExp G` is continuous. -/
@[fun_prop]
theorem continuous_sectionExp : Continuous (sectionExp G) :=
  ModulatedGroup.sectionHom.continuous.comp continuous_expNNRealUnits

/-- The norm-one part `g * (sectionHom (modulus g))⁻¹` of an element `g : G`. -/
def unitPart (g : G) : normOneSubgroup G :=
  ⟨g * (ModulatedGroup.sectionHom (ModulatedGroup.modulus g))⁻¹, by
    rw [mem_normOneSubgroup_iff, map_mul, map_inv, ModulatedGroup.modulus_sectionHom,
      mul_inv_cancel]⟩

/-- Definitional unfolding of `unitPart`. -/
theorem unitPart_def (g : G) :
    unitPart g =
      ⟨g * (ModulatedGroup.sectionHom (ModulatedGroup.modulus g))⁻¹, by
        rw [mem_normOneSubgroup_iff, map_mul, map_inv, ModulatedGroup.modulus_sectionHom,
          mul_inv_cancel]⟩ :=
  (rfl)

/-- Coercion of `unitPart g` to `G`. -/
@[simp]
theorem coe_unitPart (g : G) :
    (unitPart g : G) = g * (ModulatedGroup.sectionHom (ModulatedGroup.modulus g))⁻¹ :=
  (rfl)

/-- `unitPart 1 = 1`. -/
@[simp]
theorem unitPart_one : unitPart (1 : G) = 1 := by
  ext
  simp

/-- `unitPart` is multiplicative. -/
@[simp]
theorem unitPart_mul (g h : G) : unitPart (g * h) = unitPart g * unitPart h := by
  ext
  simp only [coe_unitPart, Subgroup.coe_mul, map_mul, mul_inv]
  exact mul_mul_mul_comm g h _ _

/-- `unitPart` commutes with inversion. -/
@[simp]
theorem unitPart_inv (g : G) : unitPart g⁻¹ = (unitPart g)⁻¹ := by
  ext
  simp [mul_comm]

/-- `unitPart` commutes with natural powers. -/
@[simp]
theorem unitPart_pow (g : G) (n : ℕ) : unitPart (g ^ n) = (unitPart g) ^ n := by
  ext
  simp [mul_pow, inv_pow]

/-- `unitPart` commutes with integer powers. -/
@[simp]
theorem unitPart_zpow (g : G) (n : ℤ) : unitPart (g ^ n) = (unitPart g) ^ n := by
  ext
  simp [mul_zpow]

/-- Every element in the image of `sectionHom` has trivial `unitPart`. -/
@[simp]
theorem unitPart_sectionHom (t : ℝ≥0ˣ) :
    unitPart (ModulatedGroup.sectionHom (G := G) t) = 1 := by
  ext
  simp

/-- Every element in the image of `sectionExp G` has trivial `unitPart`. -/
@[simp]
theorem unitPart_sectionExp (u : ℝ) : unitPart (sectionExp G u) = 1 := by
  simp [sectionExp]

/-- `unitPart` acts as the identity on elements of `normOneSubgroup G`. -/
@[simp]
theorem unitPart_coe_normOne (k : normOneSubgroup G) : unitPart (k : G) = k := by
  ext
  have hk : ModulatedGroup.modulus (k : G) = 1 := mem_normOneSubgroup_iff.mp k.2
  simp [hk]

/-- Every element `g : G` factors as `unitPart g * sectionExp G (logMod g)`. -/
theorem unitPart_mul_sectionExp (g : G) :
    (unitPart g : G) * sectionExp G (logMod g) = g := by
  have hexp : expNNRealUnits (logMod g) = ModulatedGroup.modulus g := by
    ext
    exact exp_logMod g
  rw [coe_unitPart, sectionExp_def, hexp, inv_mul_cancel_right]

/-- The norm-one projection `unitPart` is continuous. -/
@[fun_prop]
theorem continuous_unitPart : Continuous (unitPart (G := G)) :=
  (continuous_id.mul
    (ModulatedGroup.sectionHom.continuous.comp ModulatedGroup.modulus.continuous).inv).subtype_mk _

/-! ### Canonical topological group splittings -/

variable (G) in
/-- The canonical splitting `G ≃ₜ* normOneSubgroup G × ℝ≥0ˣ` determined by `ModulatedGroup G`. -/
def kerProdEquiv : G ≃ₜ* normOneSubgroup G × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse (G := G) (H := ℝ≥0ˣ)
    ModulatedGroup.modulus ModulatedGroup.sectionHom ModulatedGroup.modulus_sectionHom
    (N := normOneSubgroup G) (fun _ ↦ mem_normOneSubgroup_iff)

/-- The first coordinate of `kerProdEquiv G g` is `unitPart g`. -/
@[simp]
theorem kerProdEquiv_apply_fst (g : G) : (kerProdEquiv G g).1 = unitPart g := by
  ext
  exact ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst
    ModulatedGroup.modulus ModulatedGroup.sectionHom ModulatedGroup.modulus_sectionHom
    (fun _ ↦ mem_normOneSubgroup_iff) g

/-- The second coordinate of `kerProdEquiv G g` is `ModulatedGroup.modulus g`. -/
@[simp]
theorem kerProdEquiv_apply_snd (g : G) : (kerProdEquiv G g).2 = ModulatedGroup.modulus g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd
    ModulatedGroup.modulus ModulatedGroup.sectionHom ModulatedGroup.modulus_sectionHom
    (fun _ ↦ mem_normOneSubgroup_iff) g

/-- The inverse of `kerProdEquiv G` multiplies the norm-one component by `sectionHom`. -/
@[simp]
theorem kerProdEquiv_symm_apply (p : normOneSubgroup G × ℝ≥0ˣ) :
    (kerProdEquiv G).symm p = (p.1 : G) * ModulatedGroup.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply
    ModulatedGroup.modulus ModulatedGroup.sectionHom ModulatedGroup.modulus_sectionHom
    (fun _ ↦ mem_normOneSubgroup_iff) p

variable (G) in
/-- The canonical logarithmic splitting `G ≃ₜ* normOneSubgroup G × Multiplicative ℝ`. -/
def logSplittingEquiv : G ≃ₜ* normOneSubgroup G × Multiplicative ℝ where
  toFun g := (unitPart g, Multiplicative.ofAdd (logMod g))
  invFun p := (p.1 : G) * sectionExp G (Multiplicative.toAdd p.2)
  left_inv g := unitPart_mul_sectionExp g
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · change Multiplicative.ofAdd (logMod ((p.1 : G) * sectionExp G (Multiplicative.toAdd p.2))) =
        p.2
      rw [logMod_mul, mem_normOneSubgroup_iff_logMod.mp p.1.2, zero_add, logMod_sectionExp]
      rfl
  map_mul' g h := by
    refine Prod.ext ?_ ?_
    · exact unitPart_mul g h
    · change Multiplicative.ofAdd (logMod (g * h)) =
        Multiplicative.ofAdd (logMod g) * Multiplicative.ofAdd (logMod h)
      rw [logMod_mul, ofAdd_add]
  continuous_toFun := continuous_unitPart.prodMk (continuous_ofAdd.comp continuous_logMod)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_sectionExp.comp (continuous_toAdd.comp continuous_snd))

/-- The first coordinate of `logSplittingEquiv G g` is `unitPart g`. -/
@[simp]
theorem logSplittingEquiv_apply_fst (g : G) : (logSplittingEquiv G g).1 = unitPart g :=
  (rfl)

/-- The second coordinate of `logSplittingEquiv G g` is `Multiplicative.ofAdd (logMod g)`. -/
@[simp]
theorem logSplittingEquiv_apply_snd (g : G) :
    (logSplittingEquiv G g).2 = Multiplicative.ofAdd (logMod g) :=
  (rfl)

/-- The inverse of `logSplittingEquiv G` multiplies the norm-one component by `sectionExp G`. -/
@[simp]
theorem logSplittingEquiv_symm_apply (p : normOneSubgroup G × Multiplicative ℝ) :
    (logSplittingEquiv G).symm p = (p.1 : G) * sectionExp G (Multiplicative.toAdd p.2) :=
  (rfl)

variable (G) in
/-- The element `sectionExp G 1` has real-valued modulus strictly greater than `1`. -/
theorem one_lt_modReal_sectionExp_one : 1 < modReal (sectionExp G 1) := by
  rw [modReal_sectionExp]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

variable (G) in
/-- Every modulated group contains an element of real-valued modulus strictly greater than `1`. -/
theorem exists_one_lt_modReal : ∃ γ : G, 1 < modReal γ :=
  ⟨sectionExp G 1, one_lt_modReal_sectionExp_one G⟩

end ModulatedGroupAPI

/-! ### Explicit `ModulatedGroup` projection, splitting, and monogenic quotient API -/

namespace ModulatedGroup

section ExplicitAPI

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The modulus homomorphism `M.modulus : G →ₜ* ℝ≥0ˣ`. -/
abbrev mod (M : ModulatedGroup G) : G →ₜ* ℝ≥0ˣ := M.modulus

/-- The continuous homomorphic section `M.sectionHom : ℝ≥0ˣ →ₜ* G`. -/
abbrev sec (M : ModulatedGroup G) : ℝ≥0ˣ →ₜ* G := M.sectionHom

/-- Right-inverse property `M.modulus (M.sectionHom t) = t`. -/
theorem mod_sec (M : ModulatedGroup G) : Function.RightInverse M.sectionHom M.modulus :=
  M.modulus_sectionHom

/-- Properness of `M.modulus`. -/
theorem proper_mod (M : ModulatedGroup G) : IsProperMap M.modulus := M.isProperMap_modulus

/-- The norm-one kernel subgroup `G₁ := ker M.modulus ≤ G`. -/
abbrev kerMod (M : ModulatedGroup G) : Subgroup G := @normOneSubgroup G _ _ _ M

/-- Membership characterization for `M.kerMod`. -/
theorem mem_kerMod_iff (M : ModulatedGroup G) {x : G} : x ∈ M.kerMod ↔ M.mod x = 1 :=
  @mem_normOneSubgroup_iff G _ _ _ M x

/-- The norm-one kernel `M.kerMod` is closed in `G`. -/
theorem isClosed_kerMod (M : ModulatedGroup G) : IsClosed (M.kerMod : Set G) :=
  @isClosed_normOneSubgroup G _ _ _ M

/-- The norm-one kernel `M.kerMod` is compact in `G`. -/
theorem isCompact_kerMod (M : ModulatedGroup G) : IsCompact (M.kerMod : Set G) := by
  have hpre : (M.kerMod : Set G) = M.mod ⁻¹' {1} := rfl
  rw [hpre]
  exact M.proper_mod.isCompact_preimage isCompact_singleton

/-- Compactness of `M.kerMod`. -/
theorem compactSpace_kerMod (M : ModulatedGroup G) : CompactSpace M.kerMod := inferInstance

/-- The modulus homomorphism `M.mod` is surjective. -/
theorem surjective_mod (M : ModulatedGroup G) : Function.Surjective M.mod := M.mod_sec.surjective

/-- Canonical topological group splitting `G ≃ₜ* M.kerMod × ℝ≥0ˣ` induced by `M.sec`. -/
@[expose]
def splitEquiv (M : ModulatedGroup G) : G ≃ₜ* M.kerMod × ℝ≥0ˣ := @kerProdEquiv G _ _ _ M

/-- Definitional unfolding of `ModulatedGroup.splitEquiv`. -/
theorem splitEquiv_def (M : ModulatedGroup G) : M.splitEquiv = @kerProdEquiv G _ _ _ M := (rfl)

/-- Coercion of the first coordinate of `M.splitEquiv x` to `G`. -/
@[simp]
theorem coe_splitEquiv_fst (M : ModulatedGroup G) (x : G) :
    ((M.splitEquiv x).1 : G) = x * (M.sec (M.mod x))⁻¹ := by
  rw [splitEquiv_def]
  exact (@kerProdEquiv_apply_fst G _ _ _ M x ▸ @coe_unitPart G _ _ _ M x)

/-- Second coordinate of `M.splitEquiv x`. -/
@[simp]
theorem splitEquiv_snd (M : ModulatedGroup G) (x : G) : (M.splitEquiv x).2 = M.mod x :=
  @kerProdEquiv_apply_snd G _ _ _ M x

/-- Inverse evaluation of `M.splitEquiv`. -/
@[simp]
theorem splitEquiv_symm_apply (M : ModulatedGroup G) (p : M.kerMod × ℝ≥0ˣ) :
    M.splitEquiv.symm p = (p.1 : G) * M.sec p.2 :=
  @kerProdEquiv_symm_apply G _ _ _ M p

/-- The logarithmic modulus `log |·|_G : G → ℝ`. -/
@[expose]
def logMod (M : ModulatedGroup G) (x : G) : ℝ := logNNRealUnitsHomeomorph (M.mod x)

/-- Definitional unfolding of `ModulatedGroup.logMod`. -/
theorem logMod_def (M : ModulatedGroup G) (x : G) :
    M.logMod x = logNNRealUnitsHomeomorph (M.mod x) := (rfl)

/-- `M.logMod` is continuous. -/
@[fun_prop]
theorem continuous_logMod (M : ModulatedGroup G) : Continuous M.logMod :=
  logNNRealUnitsHomeomorph.continuous.comp M.mod.continuous

/-- `M.logMod 1 = 0`. -/
@[simp]
theorem logMod_one (M : ModulatedGroup G) : M.logMod 1 = 0 := by simp [logMod]

/-- `M.logMod` sends products to sums. -/
@[simp]
theorem logMod_mul (M : ModulatedGroup G) (x y : G) :
    M.logMod (x * y) = M.logMod x + M.logMod y := by
  rw [logMod, map_mul, logNNRealUnitsHomeomorph_mul, logMod, logMod]

/-- `M.logMod` sends inverses to negatives. -/
@[simp]
theorem logMod_inv (M : ModulatedGroup G) (x : G) : M.logMod x⁻¹ = -M.logMod x := by
  rw [logMod, map_inv, logNNRealUnitsHomeomorph_inv, logMod]

/-- `M.logMod` sends integer powers to scalar multiples. -/
@[simp]
theorem logMod_zpow (M : ModulatedGroup G) (x : G) (k : ℤ) :
    M.logMod (x ^ k) = (k : ℝ) * M.logMod x := by
  rw [logMod, map_zpow, logNNRealUnitsHomeomorph_zpow, logMod]

/-- `M.logMod` vanishes on `M.kerMod`. -/
@[simp]
theorem logMod_of_mem_kerMod (M : ModulatedGroup G) {g : M.kerMod} : M.logMod (g : G) = 0 := by
  have hg : M.mod (g : G) = 1 := g.2
  simp [logMod, hg]

/-- The logarithmic section `u ↦ M.sec (exp u) : ℝ → G`. -/
@[expose]
def expSec (M : ModulatedGroup G) (u : ℝ) : G := M.sec (expNNRealUnits u)

/-- Definitional unfolding of `ModulatedGroup.expSec`. -/
theorem expSec_def (M : ModulatedGroup G) (u : ℝ) :
    M.expSec u = M.sec (expNNRealUnits u) := (rfl)

/-- `M.expSec` is continuous. -/
@[fun_prop]
theorem continuous_expSec (M : ModulatedGroup G) : Continuous M.expSec :=
  M.sec.continuous.comp continuous_expNNRealUnits

/-- `M.expSec 0 = 1`. -/
@[simp]
theorem expSec_zero (M : ModulatedGroup G) : M.expSec 0 = 1 := by simp [expSec]

/-- `M.expSec` sends addition to multiplication. -/
@[simp]
theorem expSec_add (M : ModulatedGroup G) (u v : ℝ) :
    M.expSec (u + v) = M.expSec u * M.expSec v := by simp [expSec]

/-- `M.expSec` sends negation to inversion. -/
@[simp]
theorem expSec_neg (M : ModulatedGroup G) (u : ℝ) :
    M.expSec (-u) = (M.expSec u)⁻¹ := by simp [expSec]

/-- `M.mod (M.expSec u) = expNNRealUnits u`. -/
@[simp]
theorem mod_expSec (M : ModulatedGroup G) (u : ℝ) :
    M.mod (M.expSec u) = expNNRealUnits u := M.mod_sec (expNNRealUnits u)

/-- `M.logMod (M.expSec u) = u`. -/
@[simp]
theorem logMod_expSec (M : ModulatedGroup G) (u : ℝ) : M.logMod (M.expSec u) = u := by
  rw [logMod, mod_expSec]
  exact log_nnrealUnitsToReal_exp u

/-- Logarithmic coordinate homeomorphism `G ≃ₜ M.kerMod × ℝ`. -/
@[expose]
def logSplitEquiv (M : ModulatedGroup G) : G ≃ₜ M.kerMod × ℝ :=
  M.splitEquiv.toHomeomorph.trans
    (Homeomorph.prodCongr (Homeomorph.refl M.kerMod) logNNRealUnitsHomeomorph)

/-- First coordinate of `M.logSplitEquiv x`. -/
@[simp]
theorem logSplitEquiv_fst (M : ModulatedGroup G) (x : G) :
    (M.logSplitEquiv x).1 = (M.splitEquiv x).1 := (rfl)

/-- Second coordinate of `M.logSplitEquiv x`. -/
@[simp]
theorem logSplitEquiv_snd (M : ModulatedGroup G) (x : G) :
    (M.logSplitEquiv x).2 = M.logMod x := by
  change logNNRealUnitsHomeomorph (M.splitEquiv x).2 = M.logMod x
  rw [splitEquiv_snd]
  rfl

/-- Inverse evaluation of `M.logSplitEquiv`. -/
@[simp]
theorem logSplitEquiv_symm_apply (M : ModulatedGroup G) (g : M.kerMod) (u : ℝ) :
    M.logSplitEquiv.symm (g, u) = (g : G) * M.expSec u := by
  change M.splitEquiv.symm (g, expNNRealUnits u) = _
  exact M.splitEquiv_symm_apply (g, expNNRealUnits u)

/-- Multiplicativity of `M.logSplitEquiv`. -/
theorem logSplitEquiv_mul (M : ModulatedGroup G) (x y : G) :
    M.logSplitEquiv (x * y) =
      ((M.logSplitEquiv x).1 * (M.logSplitEquiv y).1,
        (M.logSplitEquiv x).2 + (M.logSplitEquiv y).2) := by
  apply Prod.ext
  · simp [logSplitEquiv_fst, map_mul]
  · simp [logSplitEquiv_snd, logMod_mul]

/-- Left action of `M.kerMod` under `M.logSplitEquiv`. -/
theorem logSplitEquiv_kerMod_mul (M : ModulatedGroup G) (g : M.kerMod) (x : G) :
    M.logSplitEquiv ((g : G) * x) = (g * (M.logSplitEquiv x).1, (M.logSplitEquiv x).2) := by
  have hmod : M.mod (g : G) = 1 := g.2
  have hg : M.logSplitEquiv (g : G) = (g, 0) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [logSplitEquiv_fst, coe_splitEquiv_fst, hmod, map_one, inv_one, mul_one]
    · rw [logSplitEquiv_snd, logMod_of_mem_kerMod]
  rw [logSplitEquiv_mul, hg]
  simp

/-- Any modulated group is locally compact (since `G ≃ₜ M.kerMod × ℝ` with `M.kerMod`
compact). -/
theorem locallyCompactSpace (M : ModulatedGroup G) : LocallyCompactSpace G :=
  M.logSplitEquiv.isClosedEmbedding.locallyCompactSpace

end ExplicitAPI

/-! ### The cyclic subgroup $\gamma^{\mathbb{Z}}$ and the compact quotient $G / \gamma^{\mathbb{Z}}$
-/

section CyclicQuotient

/-- The cyclic subgroup $\gamma^{\mathbb{Z}} \le G$. -/
@[expose]
def zpowSubgroup {G : Type*} [CommGroup G] (γ : G) : Subgroup G := Subgroup.zpowers γ

/-- The quotient topological group $G / \gamma^{\mathbb{Z}}$. -/
abbrev QuotientZPow {G : Type*} [CommGroup G] (γ : G) := G ⧸ zpowSubgroup γ

/-- The quotient projection $\pi_\gamma : G \to G / \gamma^{\mathbb{Z}}$. -/
@[expose]
def quotientZPowMk {G : Type*} [CommGroup G] [TopologicalSpace G] (γ : G) :
    G →ₜ* QuotientZPow γ where
  toMonoidHom := QuotientGroup.mk' (zpowSubgroup γ)
  continuous_toFun := QuotientGroup.continuous_mk

/-- Forward evaluation of `quotientZPowMk`. -/
@[simp]
theorem quotientZPowMk_apply {G : Type*} [CommGroup G] [TopologicalSpace G] (γ : G) (x : G) :
    quotientZPowMk γ x = (x : QuotientZPow γ) := (rfl)

/-- Periodicity of `quotientZPowMk γ` under multiplication by integer powers of `γ`. -/
theorem quotientZPowMk_mul_zpow {G : Type*} [CommGroup G] [TopologicalSpace G]
    (γ : G) (k : ℤ) (x : G) :
    quotientZPowMk γ (γ ^ k * x) = quotientZPowMk γ x := by
  change ((γ ^ k * x : G) : QuotientZPow γ) = (x : QuotientZPow γ)
  rw [QuotientGroup.eq]
  refine ⟨-k, ?_⟩
  simp [mul_comm, zpow_neg]

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- When $|\gamma|_G > 1$ (equivalently $\log |\gamma|_G > 0$), the cyclic subgroup
$\gamma^{\mathbb{Z}}$ is closed in $G$. -/
theorem isClosed_zpowSubgroup [T2Space G] (M : ModulatedGroup G) {γ : G}
    (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    IsClosed (zpowSubgroup γ : Set G) := by
  have hT : 0 < M.logMod γ := Real.log_pos hγ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  set T := M.logMod γ
  set k : ℤ := ⌊M.logMod x / T⌋
  let U : Set G := M.logMod ⁻¹' Set.Ioo (((k - 1 : ℤ) : ℝ) * T) (((k + 2 : ℤ) : ℝ) * T)
  have hU_open : IsOpen U := isOpen_Ioo.preimage M.continuous_logMod
  have hxU : x ∈ U := by
    have hfl : (k : ℝ) ≤ M.logMod x / T := Int.floor_le _
    have hlt : M.logMod x / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k : ℝ) * T ≤ M.logMod x := (le_div_iff₀ hT).mp hfl
    have h2 : M.logMod x < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt
    refine ⟨?_, ?_⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
  let F : Set G := {γ ^ k, γ ^ (k + 1)}
  have hF_closed : IsClosed F := isClosed_singleton.union isClosed_singleton
  have hxF : x ∉ F := by
    intro hxF'
    rcases hxF' with h1 | h2
    · exact hx ⟨k, h1.symm⟩
    · exact hx ⟨k + 1, h2.symm⟩
  refine ⟨U \ F, ?_, hU_open.sdiff hF_closed, ⟨hxU, hxF⟩⟩
  intro y ⟨hyU, hyF⟩ hyz
  obtain ⟨m, hm⟩ := hyz
  rw [← hm] at hyU hyF
  have hm1 : ((k - 1 : ℤ) : ℝ) * T < (m : ℝ) * T := by simpa [M.logMod_zpow] using hyU.1
  have hm2 : (m : ℝ) * T < ((k + 2 : ℤ) : ℝ) * T := by simpa [M.logMod_zpow] using hyU.2
  have hm1' : (k - 1 : ℤ) < m := by exact_mod_cast (mul_lt_mul_iff_left₀ hT).mp hm1
  have hm2' : m < (k + 2 : ℤ) := by exact_mod_cast (mul_lt_mul_iff_left₀ hT).mp hm2
  have hcases : m = k ∨ m = k + 1 := by omega
  rcases hcases with rfl | rfl
  · exact hyF (Or.inl rfl)
  · exact hyF (Or.inr rfl)

/-- The quotient $G / \gamma^{\mathbb{Z}}$ is Hausdorff when $|\gamma|_G > 1$. -/
theorem t2Space_quotientZPow [T2Space G] (M : ModulatedGroup G) {γ : G}
    (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    T2Space (QuotientZPow γ) := by
  have : IsClosed (zpowSubgroup γ : Set G) := M.isClosed_zpowSubgroup hγ
  infer_instance

/-- The quotient $G / \gamma^{\mathbb{Z}}$ is compact when $|\gamma|_G > 1$. -/
theorem compactSpace_quotientZPow (M : ModulatedGroup G) {γ : G}
    (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    CompactSpace (QuotientZPow γ) := by
  have hT : 0 < M.logMod γ := Real.log_pos hγ
  let K : Set G := M.logSplitEquiv.symm '' (Set.univ ×ˢ Set.Icc 0 (M.logMod γ))
  have hK : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).image M.logSplitEquiv.symm.continuous
  have hsurj : quotientZPowMk γ '' K = Set.univ := by
    ext q
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    let k : ℤ := ⌊M.logMod x / M.logMod γ⌋
    let y : G := γ ^ (-k) * x
    refine ⟨y, ?_, ?_⟩
    · refine ⟨M.logSplitEquiv y, ⟨trivial, ?_⟩, M.logSplitEquiv.symm_apply_apply y⟩
      rw [M.logSplitEquiv_snd]
      have hlog : M.logMod y = M.logMod x - (k : ℝ) * M.logMod γ := by
        simp [y, M.logMod_mul, M.logMod_zpow]
        ring
      have hfl : (k : ℝ) ≤ M.logMod x / M.logMod γ := Int.floor_le _
      have hlt : M.logMod x / M.logMod γ < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (k : ℝ) * M.logMod γ ≤ M.logMod x := (le_div_iff₀ hT).mp hfl
      have h2 : M.logMod x < ((k : ℝ) + 1) * M.logMod γ := (div_lt_iff₀ hT).mp hlt
      exact ⟨by linarith, by linarith⟩
    · exact quotientZPowMk_mul_zpow γ (-k) x
  rw [← isCompact_univ_iff, ← hsurj]
  exact hK.image (quotientZPowMk γ).continuous

/-- `G₁ = kerMod` acts continuously on `QuotientZPow γ` by left translation. -/
@[expose]
def kerModQuotientAction (M : ModulatedGroup G) (γ : G) (g : M.kerMod)
    (q : QuotientZPow γ) : QuotientZPow γ :=
  quotientZPowMk γ (g : G) * q

/-- Compatibility of `kerModQuotientAction` with the quotient map `quotientZPowMk`. -/
theorem kerModQuotientAction_mk (M : ModulatedGroup G) (γ : G) (g : M.kerMod) (x : G) :
    M.kerModQuotientAction γ g (quotientZPowMk γ x) = quotientZPowMk γ ((g : G) * x) := by
  simp [kerModQuotientAction, map_mul]

/-- The quotient $G / \gamma^{\mathbb{Z}}$ is second-countable when $G$ is. -/
theorem secondCountableTopology_quotientZPow [SecondCountableTopology G] (γ : G) :
    SecondCountableTopology (QuotientZPow γ) :=
  (QuotientGroup.isOpenQuotientMap_mk (N := zpowSubgroup γ)).secondCountableTopology

end CyclicQuotient

end ModulatedGroup

/-! ### Compact abelian Lie quotients -/

/-- Carrier type for a finite discrete abelian group of cardinality `n`, avoiding typeclass
diamonds with `Fin.instCommMonoid`. -/
structure FinAbGroupCarrier (n : ℕ) where
  /-- The underlying index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

/-- `Fintype` instance on `FinAbGroupCarrier n`. -/
instance instFintypeFinAbGroupCarrier (n : ℕ) : Fintype (FinAbGroupCarrier n) :=
  Fintype.ofEquiv (Fin n)
    { toFun := FinAbGroupCarrier.mk
      invFun := FinAbGroupCarrier.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Discrete topology on `FinAbGroupCarrier n`. -/
instance instTopologicalSpaceFinAbGroupCarrier (n : ℕ) :
    TopologicalSpace (FinAbGroupCarrier n) := ⊥

/-- `DiscreteTopology` instance on `FinAbGroupCarrier n`. -/
instance instDiscreteTopologyFinAbGroupCarrier (n : ℕ) :
    DiscreteTopology (FinAbGroupCarrier n) := ⟨rfl⟩

/-- A compact abelian Lie quotient of a commutative topological group `K` is a continuous
surjective homomorphism $K \to \mathbb{T}^d \times Q$, where
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ is a finite-dimensional unit torus and $Q$ is a finite
discrete abelian group (`FinAbGroupCarrier finCard` with a commutative group structure). -/
structure CompactAbelianLieQuotient (K : Type*) [CommGroup K] [TopologicalSpace K] where
  /-- Torus dimension $d \in \mathbb{N}$. -/
  dim : ℕ
  /-- Cardinality of the finite component group $Q$. -/
  finCard : ℕ
  /-- Commutative group structure on `FinAbGroupCarrier finCard` (with discrete topology). -/
  finGroup : CommGroup (FinAbGroupCarrier finCard)
  /-- The continuous surjective homomorphism $K \to \mathbb{T}^{\mathrm{dim}} \times Q$. -/
  proj :
    let _ : CommGroup (FinAbGroupCarrier finCard) := finGroup
    K →ₜ* (Multiplicative (UnitAddTorus (Fin dim)) × FinAbGroupCarrier finCard)
  /-- Surjectivity of `proj`. -/
  surjective : Function.Surjective proj

namespace CompactAbelianLieQuotient

/-- The finite discrete component group `FinAbGroupCarrier L.finCard` equipped with
`L.finGroup`. -/
abbrev FinComp {K : Type*} [CommGroup K] [TopologicalSpace K]
    (L : CompactAbelianLieQuotient K) : Type :=
  FinAbGroupCarrier L.finCard

/-- `CommGroup` instance on `L.FinComp` given by `L.finGroup`. -/
instance instCommGroupFinComp {K : Type*} [CommGroup K] [TopologicalSpace K]
    (L : CompactAbelianLieQuotient K) : CommGroup L.FinComp := L.finGroup

/-- Trivial commutative group structure on `FinAbGroupCarrier 1`. -/
@[instance_reducible, expose]
def trivialFinGroup : CommGroup (FinAbGroupCarrier 1) where
  mul := fun _ _ ↦ ⟨⟨0, Nat.zero_lt_one⟩⟩
  mul_assoc := fun _ _ _ ↦ rfl
  one := ⟨⟨0, Nat.zero_lt_one⟩⟩
  one_mul := fun ⟨_⟩ ↦ congrArg FinAbGroupCarrier.mk (Subsingleton.elim _ _)
  mul_one := fun ⟨_⟩ ↦ congrArg FinAbGroupCarrier.mk (Subsingleton.elim _ _)
  npow := fun _ _ ↦ ⟨⟨0, Nat.zero_lt_one⟩⟩
  npow_zero := fun _ ↦ rfl
  npow_succ := fun _ _ ↦ rfl
  inv := fun _ ↦ ⟨⟨0, Nat.zero_lt_one⟩⟩
  div := fun _ _ ↦ ⟨⟨0, Nat.zero_lt_one⟩⟩
  div_eq_mul_inv := fun _ _ ↦ rfl
  zpow := fun _ _ ↦ ⟨⟨0, Nat.zero_lt_one⟩⟩
  zpow_zero' := fun _ ↦ rfl
  zpow_succ' := fun _ _ ↦ rfl
  zpow_neg' := fun _ _ ↦ rfl
  inv_mul_cancel := fun _ ↦ rfl
  mul_comm := fun _ _ ↦ rfl

/-- The trivial compact abelian Lie quotient $K \to \mathbb{T}^0 \times \mathrm{Fin}\,1$. -/
@[expose]
def trivial (K : Type*) [CommGroup K] [TopologicalSpace K] : CompactAbelianLieQuotient K :=
  let _ : CommGroup (FinAbGroupCarrier 1) := trivialFinGroup
  { dim := 0
    finCard := 1
    finGroup := trivialFinGroup
    proj :=
      { toFun := fun _ ↦ (1, ⟨⟨0, Nat.zero_lt_one⟩⟩)
        map_one' := rfl
        map_mul' := fun _ _ ↦ Prod.ext (mul_one 1).symm rfl
        continuous_toFun := continuous_const }
    surjective := fun ⟨_, ⟨_⟩⟩ ↦ ⟨1,
      Prod.ext (Subsingleton.elim _ _) (congrArg FinAbGroupCarrier.mk (Subsingleton.elim _ _))⟩ }

end CompactAbelianLieQuotient

/-! ### Canonical instances -/

/-- `ℝ≥0ˣ` is a modulated group with identity modulus and identity section. -/
instance instModulatedGroupNNRealUnits : ModulatedGroup ℝ≥0ˣ where
  modulus := ContinuousMonoidHom.id ℝ≥0ˣ
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  modulus_sectionHom _ := rfl
  isProperMap_modulus := isProperMap_id

/-- The modulus on `ℝ≥0ˣ` is the identity. -/
@[simp]
theorem modulus_nnrealUnits (t : ℝ≥0ˣ) : ModulatedGroup.modulus t = t := (rfl)

/-- The section on `ℝ≥0ˣ` is the identity. -/
@[simp]
theorem sectionHom_nnrealUnits (t : ℝ≥0ˣ) : ModulatedGroup.sectionHom (G := ℝ≥0ˣ) t = t := (rfl)

/-- Any product `K × ℝ≥0ˣ` with a compact commutative topological group `K` is a modulated group
via second projection and second inclusion. -/
instance instModulatedGroupCompactProd (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] : ModulatedGroup (K × ℝ≥0ˣ) where
  modulus := ContinuousMonoidHom.snd K ℝ≥0ˣ
  sectionHom := ContinuousMonoidHom.inr K ℝ≥0ˣ
  modulus_sectionHom _ := rfl
  isProperMap_modulus := isProperMap_snd_of_compactSpace

/-- The modulus on `K × ℝ≥0ˣ` is projection to the second factor. -/
@[simp]
theorem modulus_compactProd {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (p : K × ℝ≥0ˣ) : ModulatedGroup.modulus p = p.2 := (rfl)

/-- The section on `K × ℝ≥0ˣ` is inclusion into the second factor. -/
@[simp]
theorem sectionHom_compactProd {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (t : ℝ≥0ˣ) :
    ModulatedGroup.sectionHom (G := K × ℝ≥0ˣ) t = (1, t) := (rfl)

/-- The modulated group structure on the idele class group `IdeleClassGroup (𝓞 K) K` of a number
field `K`, determined by a chosen infinite place `w : InfinitePlace K`. -/
@[instance_reducible]
def modulatedGroupIdeleClass (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K) :
    ModulatedGroup (IdeleClassGroup (𝓞 K) K) :=
  let f : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ :=
    ⟨ideleClassNorm, continuous_ideleClassNorm⟩
  have hker : f.toMonoidHom.ker = IdeleClassGroup.normOne K :=
    Subgroup.ext fun _ ↦ IdeleClassGroup.mem_normOne_iff.symm
  let _ : CompactSpace f.toMonoidHom.ker :=
    hker ▸ (inferInstance : CompactSpace (IdeleClassGroup.normOne K))
  ModulatedGroup.ofCompactKer f (ideleClassNormSection K w)
    (ideleClassNorm_ideleClassNormSection w)

/-- Unfolding of the modulus homomorphism of `modulatedGroupIdeleClass K w`. -/
theorem modulatedGroupIdeleClass_def (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K) :
    (modulatedGroupIdeleClass K w).modulus = ⟨ideleClassNorm, continuous_ideleClassNorm⟩ :=
  (rfl)

/-- Every idele class group `IdeleClassGroup (𝓞 K) K` of a number field `K` is a modulated group,
using a nonemptiness witness of `InfinitePlace K` to select a continuous section. -/
instance instModulatedGroupIdeleClass (K : Type*) [Field K] [NumberField K] :
    ModulatedGroup (IdeleClassGroup (𝓞 K) K) :=
  modulatedGroupIdeleClass K (Classical.arbitrary (InfinitePlace K))

/-- The modulus on the idele class group `IdeleClassGroup (𝓞 K) K` is `ideleClassNorm`. -/
@[simp]
theorem modulus_ideleClass {K : Type*} [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    (ModulatedGroup.modulus (G := IdeleClassGroup (𝓞 K) K)
      (self := instModulatedGroupIdeleClass K)) c = ideleClassNorm c := (rfl)

/-- The norm-one subgroup of `IdeleClassGroup (𝓞 K) K` equals `IdeleClassGroup.normOne K`. -/
theorem normOneSubgroup_ideleClass (K : Type*) [Field K] [NumberField K] :
    normOneSubgroup (IdeleClassGroup (𝓞 K) K) = IdeleClassGroup.normOne K :=
  Subgroup.ext fun _ ↦ by
    rw [mem_normOneSubgroup_iff, modulus_ideleClass, IdeleClassGroup.mem_normOne_iff]

/-- The discrete two-element multiplicative group $\mathbb{Z}/2\mathbb{Z}$ used to form the
profinite Cantor group $\prod_{\mathbb{N}} (\mathbb{Z}/2\mathbb{Z})$. -/
@[expose]
def DiscreteZMod2 : Type := Multiplicative (ZMod 2)

/-- `CommGroup` instance on `DiscreteZMod2`. -/
instance instCommGroupDiscreteZMod2 : CommGroup DiscreteZMod2 :=
  inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))

/-- `Fintype` instance on `DiscreteZMod2`. -/
instance instFintypeDiscreteZMod2 : Fintype DiscreteZMod2 :=
  inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

/-- Discrete topology on `DiscreteZMod2`. -/
instance instTopologicalSpaceDiscreteZMod2 : TopologicalSpace DiscreteZMod2 := ⊥

/-- `DiscreteTopology` instance on `DiscreteZMod2`. -/
instance instDiscreteTopologyDiscreteZMod2 : DiscreteTopology DiscreteZMod2 := ⟨rfl⟩

/-- `IsTopologicalGroup` instance on `DiscreteZMod2`. -/
instance instIsTopologicalGroupDiscreteZMod2 : IsTopologicalGroup DiscreteZMod2 := inferInstance

/-- `T2Space` instance on `DiscreteZMod2`. -/
instance instT2SpaceDiscreteZMod2 : T2Space DiscreteZMod2 := inferInstance

/-- `CompactSpace` instance on `DiscreteZMod2`. -/
instance instCompactSpaceDiscreteZMod2 : CompactSpace DiscreteZMod2 := Finite.compactSpace

/-- $\mathbb{R}_{>0}$ (`ℝ≥0ˣ`) is a modulated group with trivial compact kernel. -/
@[instance_reducible, expose]
def modulatedGroupNNRealUnits : ModulatedGroup ℝ≥0ˣ := instModulatedGroupNNRealUnits

/-- The product $K \times \mathbb{R}_{>0}$ for any compact commutative topological group $K$ is a
modulated group with modulus `Prod.snd` and section `t ↦ (1, t)`. -/
@[instance_reducible, expose]
def modulatedGroupProdCompact (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] : ModulatedGroup (K × ℝ≥0ˣ) :=
  instModulatedGroupCompactProd K

/-- Concrete compact-Lie modulated group $\mathbb{S}^1 \times \mathbb{R}_{>0}$. -/
@[instance_reducible, expose]
def modulatedGroupCircleProd : ModulatedGroup (Circle × ℝ≥0ˣ) := modulatedGroupProdCompact Circle

/-- Concrete non-Lie profinite-modulated group
$(\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}) \times \mathbb{R}_{>0}$. -/
@[instance_reducible, expose]
def modulatedGroupProfiniteProd : ModulatedGroup ((ℕ → DiscreteZMod2) × ℝ≥0ˣ) :=
  modulatedGroupProdCompact (ℕ → DiscreteZMod2)

/-- For any number field $K$ and any infinite place $w$ of $K$, the idele class group
`IdeleClassGroup (𝓞 K) K` is a modulated group with modulus `ideleClassNorm` and section
`ideleClassNormSection K w`. -/
@[instance_reducible, expose]
def modulatedGroupIdeleClassGroup (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K) :
    ModulatedGroup (IdeleClassGroup (𝓞 K) K) :=
  modulatedGroupIdeleClass K w

/-! ### Second countability of `ℝ≥0ˣ` and idele class groups -/

section SecondCountability

open IsDedekindDomain

/-- `ℝ≥0ˣ` is second countable, via the logarithmic homeomorphism `expNNRealUnitsEquiv`. -/
theorem secondCountableTopology_nnrealUnits : SecondCountableTopology ℝ≥0ˣ :=
  expNNRealUnitsEquiv.symm.isInducing.secondCountableTopology

private lemma countable_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    Countable (𝓞 K) :=
  Countable.of_moduleFinite (R := ℤ) (M := 𝓞 K)

/-- Every number field `K` is countable. -/
theorem countable_numberField (K : Type*) [Field K] [NumberField K] :
    Countable K := by
  have _ : Countable (𝓞 K) := countable_ringOfIntegers K
  exact Function.Surjective.countable
    (f := fun p : 𝓞 K × (nonZeroDivisors (𝓞 K)) ↦
      algebraMap (𝓞 K) K p.1 / algebraMap (𝓞 K) K p.2.1)
    fun x ↦ by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
      exact ⟨(a, ⟨b, hb⟩), hab⟩

/-- The set of finite places `HeightOneSpectrum (𝓞 K)` of any number field `K` is countable. -/
theorem countable_heightOneSpectrum (K : Type*) [Field K] [NumberField K] :
    Countable (HeightOneSpectrum (𝓞 K)) := by
  have _ : Countable (𝓞 K) := countable_ringOfIntegers K
  let gen : Finset (𝓞 K) → Ideal (𝓞 K) := fun s ↦ Ideal.span (s : Set (𝓞 K))
  have hgen : Function.Surjective gen := fun I ↦ by
    obtain ⟨s, hs⟩ :=
      (isNoetherianRing_iff.mp (inferInstance : IsNoetherianRing (𝓞 K))).noetherian I
    exact ⟨s, hs⟩
  have _ : Countable (Ideal (𝓞 K)) := hgen.countable
  exact Function.Injective.countable (f := fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal)
    fun _ _ h ↦ HeightOneSpectrum.ext h

/-- Each finite-place completion `v.adicCompletion K` of a number field `K` is second countable. -/
theorem secondCountableTopology_adicCompletion (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K) := by
  have _ : Countable K := countable_numberField K
  have _ : TopologicalSpace.SeparableSpace (v.adicCompletion K) :=
    ⟨⟨Set.range (algebraMap K (v.adicCompletion K)), Set.countable_range _,
      HeightOneSpectrum.denseRange_algebraMap K v⟩⟩
  have hbasis : (uniformity (v.adicCompletion K)).IsCountablyGenerated := by
    have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
    have _ : Countable (WithZero (Multiplicative ℤ)) :=
      inferInstanceAs (Countable (Option (Multiplicative ℤ)))
    have _ : Countable (Valued.v (R := v.adicCompletion K)).ValueGroup₀ :=
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective.countable
    have _ : Countable (Valued.v (R := v.adicCompletion K)).ValueGroup₀ˣ :=
      Units.val_injective.countable
    exact (Valued.hasBasis_uniformity (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))).isCountablyGenerated
  exact UniformSpace.secondCountable_of_separable (v.adicCompletion K)

/-- The finite adele ring `FiniteAdeleRing (𝓞 K) K` of any number field `K` is second countable. -/
theorem secondCountableTopology_finiteAdeleRing (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  classical
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum K
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletion K) :=
    secondCountableTopology_adicCompletion K
  have hAopen : ∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun v ↦
    Valued.isOpen_valuationSubring (v.adicCompletion K)
  have hle : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      Filter.cofinite ≤ Filter.principal (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ := fun S ↦
    Filter.le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  let U : Finset (HeightOneSpectrum (𝓞 K)) → Set (FiniteAdeleRing (𝓞 K) K) :=
    fun S ↦ Set.range (RestrictedProduct.inclusion
      (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (hle S))
  have hU_open : ∀ S, IsOpen (U S) := fun S ↦
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hAopen (hle S)).isOpen_range
  have hU_cov : (⋃ S : Finset (HeightOneSpectrum (𝓞 K)), U S) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hfin : {v : HeightOneSpectrum (𝓞 K) | x v ∉ v.adicCompletionIntegers K}.Finite :=
      Filter.eventually_cofinite.mp x.2
    refine ⟨hfin.toFinset, ?_⟩
    let y : RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (fun v : HeightOneSpectrum (𝓞 K) ↦
          (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
        (Filter.principal (hfin.toFinset : Set (HeightOneSpectrum (𝓞 K)))ᶜ) :=
      ⟨x.1, fun v hv ↦ by
        rw [Set.mem_compl_iff, SetLike.mem_coe, hfin.mem_toFinset] at hv
        exact not_not.mp hv⟩
    exact ⟨y, rfl⟩
  have hU_sc : ∀ S : Finset (HeightOneSpectrum (𝓞 K)), SecondCountableTopology (U S) :=
    fun S ↦ by
      have he := RestrictedProduct.isOpenEmbedding_inclusion_principal hAopen (hle S)
      let h1 : _ ≃ₜ U S := (Homeomorph.Set.univ _).symm.trans
        ((he.toIsEmbedding.homeomorphImage Set.univ).trans (Homeomorph.setCongr Set.image_univ))
      have _ : SecondCountableTopology
          (RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
            (fun v : HeightOneSpectrum (𝓞 K) ↦
              (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
            (Filter.principal (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)) :=
        (RestrictedProduct.isEmbedding_coe_of_principal
          (A := fun v : HeightOneSpectrum (𝓞 K) ↦
            (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
          (S := (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)).secondCountableTopology
      exact h1.symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hU_open hU_cov

/-- The adele ring `AdeleRing (𝓞 K) K` of any number field `K` is second countable. -/
theorem secondCountableTopology_adeleRing (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (AdeleRing (𝓞 K) K) := by
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    secondCountableTopology_finiteAdeleRing K
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).isEmbedding.secondCountableTopology
  exact inferInstanceAs
    (SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))

/-- The idele group `IdeleGroup (𝓞 K) K` of any number field `K` is second countable. -/
theorem secondCountableTopology_ideleGroup (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  have _ : SecondCountableTopology (AdeleRing (𝓞 K) K) := secondCountableTopology_adeleRing K
  have _ : SecondCountableTopology (AdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    Topology.IsInducing.secondCountableTopology (f := MulOpposite.unop) ⟨rfl⟩
  exact (Units.isEmbedding_embedProduct (M := AdeleRing (𝓞 K) K)).secondCountableTopology

/-- The idele class group `IdeleClassGroup (𝓞 K) K` of any number field `K` is second countable. -/
theorem secondCountableTopology_ideleClassGroup (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) := by
  have _ : SecondCountableTopology (IdeleGroup (𝓞 K) K) := secondCountableTopology_ideleGroup K
  exact inferInstanceAs (SecondCountableTopology
    (IdeleGroup (𝓞 K) K ⧸ IdeleGroup.principalSubgroup (𝓞 K) K))

end SecondCountability

end ModulatedBruhat
