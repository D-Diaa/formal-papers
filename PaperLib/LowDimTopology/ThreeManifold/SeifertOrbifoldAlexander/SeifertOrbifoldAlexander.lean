module

public import PaperLib.LowDimTopology.ThreeManifold.ThurstonSeminorm
public import PaperLib.LowDimTopology.Seifert.SeifertGroup
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seifert-Fibered Orbifold Euler Invariants, Presentations, and Alexander Norm

Formalizes Seifert-fibered orbifold Euler invariants, presentations, and McMullen's multivariable
Alexander norm under standard Lean axioms (`namespace LowDimTopology.JSJNielsenThurstonAlg`).

## Main declarations
1. **Orbifold Euler invariants & scaling**: `SeifertOrbifoldInvariants`, `orbifoldEuler`,
   `eulerNumber`, `framingTrade`, `SeifertEquivalent`, `normalize`, `unramifiedBaseCover`,
   `fiberQuotient`, and `seifertOrbifold_virtualEulerChar_rational`.
2. **Seifert presentations & `H₁`**: `orientableGroup`, `nonorientableGroup`,
   `framingTradeMulEquiv`, `seifertRelationMatrix`, `orientableAbelianizationEquiv`,
   `seifertPresentation_center_abelianization_det`, and 5 Seifert 3-manifold witnesses.
3. **Alexander norm & fibered cones**: `alexanderNorm`, `alexanderIntNorm`, `alexanderSeminorm`,
   `alexanderNorm_mul_eq`, `IsSymmetricLaurentPoly`, `newtonVertexCone`,
   `alexanderNorm_symmetricPoly_lowerBound_seminorm`, and positive/negative polynomial witnesses.
-/

public section
namespace LowDimTopology.JSJNielsenThurstonAlg
open scoped Matrix commutatorElement

/-! ### 1. Seifert-Fibered Orbifold Invariants and Virtual Euler Characteristic Scaling -/

/-- Combinatorial Seifert invariants `(orientable; g; b; (α₁, β₁), ..., (α_r, β_r))`. -/
@[ext] structure SeifertOrbifoldInvariants where
  /-- `true` if the base surface is orientable, `false` if non-orientable. -/
  orientable : Bool
  /-- Base surface genus (or crosscap count when non-orientable). -/
  baseGenus : ℕ
  /-- Integral Euler obstruction parameter `b : ℤ`. -/
  obstruction : ℤ
  /-- Number `r` of singular fibers. -/
  numSingular : ℕ
  /-- Positive cone orders `α_j > 0`. -/
  coneOrder : Fin numSingular → ℕ
  /-- Seifert fiber coefficients `β_j`. -/
  coneCoeff : Fin numSingular → ℤ
  /-- Positivity of cone orders. -/
  coneOrder_pos : ∀ j, 0 < coneOrder j
  /-- Coprimality `gcd(α_j, β_j) = 1`. -/
  coprime_cone : ∀ j, IsCoprime (coneOrder j : ℤ) (coneCoeff j)
section SeifertInvariants
private lemma invariants_mk_eq {or_ : Bool} {g r : ℕ} {b₁ b₂ : ℤ} {α : Fin r → ℕ}
    {β₁ β₂ : Fin r → ℤ} {hp₁ hp₂ hc₁ hc₂} (hb : b₁ = b₂) (hβ : ∀ j, β₁ j = β₂ j) :
    (⟨or_, g, b₁, r, α, β₁, hp₁, hc₁⟩ : SeifertOrbifoldInvariants) =
      ⟨or_, g, b₂, r, α, β₂, hp₂, hc₂⟩ := by subst hb; obtain rfl : β₁ = β₂ := funext hβ; rfl
private lemma sum_update_sub {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (f : ι → R) (j : ι) (y : R) : (∑ i, if i = j then y else f i) = (∑ i, f i) + (y - f j) := by
  rw [show (fun i ↦ if i = j then y else f i) = fun i ↦ f i + if i = j then y - f j else 0 from
    funext fun i ↦ by by_cases h : i = j <;> simp [h], Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
namespace SeifertOrbifoldInvariants
/-- Underlying closed base surface Euler characteristic (`2 - 2g` or `2 - g`). -/
def baseEulerChar (I : SeifertOrbifoldInvariants) : ℤ :=
  if I.orientable then 2 - 2 * (I.baseGenus : ℤ) else 2 - (I.baseGenus : ℤ)
theorem baseEulerChar_def (I : SeifertOrbifoldInvariants) : I.baseEulerChar =
    if I.orientable then 2 - 2 * (I.baseGenus : ℤ) else 2 - (I.baseGenus : ℤ) := (rfl)
@[simp] theorem baseEulerChar_true {I : SeifertOrbifoldInvariants} (h : I.orientable = true) :
    I.baseEulerChar = 2 - 2 * (I.baseGenus : ℤ) := by simp [baseEulerChar_def, h]
@[simp] theorem baseEulerChar_false {I : SeifertOrbifoldInvariants} (h : I.orientable = false) :
    I.baseEulerChar = 2 - (I.baseGenus : ℤ) := by simp [baseEulerChar_def, h]
/-- Base 2-orbifold Euler characteristic `χ^orb(Σ) = χ(Σ) - ∑_j (1 - α_j⁻¹)`. -/
def orbifoldEuler (I : SeifertOrbifoldInvariants) : ℚ :=
  TauCeti.seifertOrbifoldEulerChar I.baseEulerChar I.coneOrder
theorem orbifoldEuler_def (I : SeifertOrbifoldInvariants) :
    I.orbifoldEuler = TauCeti.seifertOrbifoldEulerChar I.baseEulerChar I.coneOrder := (rfl)
/-- Expanded reciprocal-sum formula for `orbifoldEuler`. -/
theorem orbifoldEuler_eq_add_sum_inv (I : SeifertOrbifoldInvariants) : I.orbifoldEuler =
    (I.baseEulerChar : ℚ) - (I.numSingular : ℚ) + ∑ j, (I.coneOrder j : ℚ)⁻¹ :=
  TauCeti.seifertOrbifoldEulerChar_eq_add_sum_inv I.baseEulerChar I.coneOrder
@[simp] theorem orbifoldEuler_zero_singular {I : SeifertOrbifoldInvariants}
    (hr : I.numSingular = 0) : I.orbifoldEuler = (I.baseEulerChar : ℚ) := by
  rw [orbifoldEuler_eq_add_sum_inv, Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (j.cast hr), hr]
  norm_num
/-- The orbifold Euler characteristic is bounded above by the closed base Euler characteristic. -/
theorem orbifoldEuler_le_baseEulerChar (I : SeifertOrbifoldInvariants) :
    I.orbifoldEuler ≤ (I.baseEulerChar : ℚ) :=
  TauCeti.seifertOrbifoldEulerChar_le_cast I.baseEulerChar I.coneOrder_pos
/-- Three-cone-point sphere specialization `χ^orb = 2 - 3 + α₀⁻¹ + α₁⁻¹ + α₂⁻¹`. -/
theorem orbifoldEuler_s2_three (I : SeifertOrbifoldInvariants) (hor : I.orientable = true)
    (hg : I.baseGenus = 0) (hr : I.numSingular = 3) :
    I.orbifoldEuler = TauCeti.orbifoldEulerChar (I.coneOrder ⟨0, by omega⟩)
      (I.coneOrder ⟨1, by omega⟩) (I.coneOrder ⟨2, by omega⟩) := by
  have hsum : ∑ j : Fin I.numSingular, (I.coneOrder j : ℚ)⁻¹ = (I.coneOrder ⟨0, by omega⟩ : ℚ)⁻¹
      + (I.coneOrder ⟨1, by omega⟩ : ℚ)⁻¹ + (I.coneOrder ⟨2, by omega⟩ : ℚ)⁻¹ := by
    rw [← Equiv.sum_comp (finCongr hr.symm), Fin.sum_univ_three]; rfl
  rw [orbifoldEuler_eq_add_sum_inv, baseEulerChar_true hor, hg, hsum,
    (by exact_mod_cast hr : (I.numSingular : ℚ) = 3), TauCeti.orbifoldEulerChar_def]; norm_num; ring
/-- Rational Euler number `e = -b - ∑_j β_j / α_j` of a Seifert-fibered 3-manifold. -/
def eulerNumber (I : SeifertOrbifoldInvariants) : ℚ :=
  -(I.obstruction : ℚ) - ∑ j, (I.coneCoeff j : ℚ) / (I.coneOrder j : ℚ)
theorem eulerNumber_def (I : SeifertOrbifoldInvariants) : I.eulerNumber =
    -(I.obstruction : ℚ) - ∑ j, (I.coneCoeff j : ℚ) / (I.coneOrder j : ℚ) := (rfl)
@[simp] theorem eulerNumber_zero_singular {I : SeifertOrbifoldInvariants}
    (hr : I.numSingular = 0) : I.eulerNumber = -(I.obstruction : ℚ) := by
  rw [eulerNumber_def, Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (j.cast hr), sub_zero]
/-- Elementary framing trade at fiber `j` by `k : ℤ`: `(b; β_j) ↦ (b + k; β_j - k α_j)`. -/
@[expose] def framingTrade (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) (k : ℤ) :
    SeifertOrbifoldInvariants where
  orientable := I.orientable; baseGenus := I.baseGenus; obstruction := I.obstruction + k
  numSingular := I.numSingular; coneOrder := I.coneOrder; coneOrder_pos := I.coneOrder_pos
  coneCoeff := Function.update I.coneCoeff j (I.coneCoeff j - k * (I.coneOrder j : ℤ))
  coprime_cone i := by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self, sub_eq_add_neg, ← neg_mul]
      exact (I.coprime_cone i).add_mul_right_right (-k)
    · rw [Function.update_of_ne hi]; exact I.coprime_cone i
@[simp] theorem framingTrade_obstruction (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) : (I.framingTrade j k).obstruction = I.obstruction + k := rfl
@[simp] theorem framingTrade_coneCoeff (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) : (I.framingTrade j k).coneCoeff =
      Function.update I.coneCoeff j (I.coneCoeff j - k * (I.coneOrder j : ℤ)) := rfl
@[simp] theorem framingTrade_zero (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) :
    I.framingTrade j 0 = I :=
  invariants_mk_eq (add_zero _) fun i ↦ by by_cases hi : i = j <;> simp [hi]
theorem framingTrade_add (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) (k₁ k₂ : ℤ) :
    (I.framingTrade j k₁).framingTrade j k₂ = I.framingTrade j (k₁ + k₂) := by
  dsimp only [framingTrade]; refine invariants_mk_eq (add_assoc _ _ _) fun i ↦ ?_
  by_cases hi : i = j <;> [ (subst hi; simp; ring); simp [hi] ]
@[simp] theorem framingTrade_inv (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) : (I.framingTrade j k).framingTrade j (-k) = I := by
  rw [framingTrade_add, add_neg_cancel, framingTrade_zero]
theorem framingTrade_comm (I : SeifertOrbifoldInvariants) {j₁ j₂ : Fin I.numSingular}
    (hne : j₁ ≠ j₂) (k₁ k₂ : ℤ) :
    (I.framingTrade j₁ k₁).framingTrade j₂ k₂ = (I.framingTrade j₂ k₂).framingTrade j₁ k₁ := by
  dsimp only [framingTrade]; refine invariants_mk_eq (add_right_comm _ _ _) fun i ↦ ?_
  by_cases h1 : i = j₁ <;> by_cases h2 : i = j₂ <;> simp_all [Ne.symm]
/-- Framing trades leave `orbifoldEuler` unchanged. -/
@[simp] theorem orbifoldEuler_framingTrade (I : SeifertOrbifoldInvariants)
    (j : Fin I.numSingular) (k : ℤ) : (I.framingTrade j k).orbifoldEuler = I.orbifoldEuler := by
  rw [orbifoldEuler_def, orbifoldEuler_def, baseEulerChar_def, baseEulerChar_def]; rfl
/-- Framing trades leave `eulerNumber` unchanged. -/
@[simp] theorem eulerNumber_framingTrade (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) : (I.framingTrade j k).eulerNumber = I.eulerNumber := by
  have hp : (I.coneOrder j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (I.coneOrder_pos j).ne'
  rw [eulerNumber_def, eulerNumber_def]
  change -((I.obstruction + k : ℤ) : ℚ) - ∑ i : Fin I.numSingular, ((Function.update I.coneCoeff
    j (I.coneCoeff j - k * (I.coneOrder j : ℤ)) i : ℤ) : ℚ) / (I.coneOrder i : ℚ) = _
  rw [Finset.sum_congr rfl fun i _ ↦ (by by_cases hi : i = j <;> simp [hi] : _ = if i = j then
    ((I.coneCoeff j - k * (I.coneOrder j : ℤ) : ℤ) : ℚ) / (I.coneOrder j : ℚ)
    else (I.coneCoeff i : ℚ) / (I.coneOrder i : ℚ)), sum_update_sub]; push_cast; field_simp; ring
end SeifertOrbifoldInvariants
/-- Single elementary framing-trade step between Seifert orbifold invariants. -/
def ElementaryFramingStep (I₁ I₂ : SeifertOrbifoldInvariants) : Prop :=
  ∃ (j : Fin I₁.numSingular) (k : ℤ), I₂ = I₁.framingTrade j k
theorem elementaryFramingStep_def (I₁ I₂ : SeifertOrbifoldInvariants) :
    ElementaryFramingStep I₁ I₂ =
      ∃ (j : Fin I₁.numSingular) (k : ℤ), I₂ = I₁.framingTrade j k := (rfl)
/-- Equivalence relation on Seifert invariants generated by elementary framing trades. -/
def SeifertEquivalent : SeifertOrbifoldInvariants → SeifertOrbifoldInvariants → Prop :=
  Relation.ReflTransGen ElementaryFramingStep
theorem seifertEquivalent_def (I₁ I₂ : SeifertOrbifoldInvariants) :
    SeifertEquivalent I₁ I₂ = Relation.ReflTransGen ElementaryFramingStep I₁ I₂ := (rfl)
@[refl] theorem seifertEquivalent_refl (I : SeifertOrbifoldInvariants) :
    SeifertEquivalent I I := .refl
theorem seifertEquivalent_framingTrade (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) : SeifertEquivalent I (I.framingTrade j k) := .single ⟨j, k, rfl⟩
@[symm] theorem seifertEquivalent_symm {I₁ I₂ : SeifertOrbifoldInvariants}
    (h : SeifertEquivalent I₁ I₂) : SeifertEquivalent I₂ I₁ := by
  induction h with | refl => exact .refl | tail _ hs ih =>
    obtain ⟨j, k, rfl⟩ := hs
    exact .trans (.single ⟨j, -k, (SeifertOrbifoldInvariants.framingTrade_inv _ j k).symm⟩) ih
theorem seifertEquivalent_trans {I₁ I₂ I₃ : SeifertOrbifoldInvariants}
    (h₁₂ : SeifertEquivalent I₁ I₂) (h₂₃ : SeifertEquivalent I₂ I₃) :
    SeifertEquivalent I₁ I₃ := Relation.ReflTransGen.trans h₁₂ h₂₃
theorem seifertEquivalent_equivalence : Equivalence SeifertEquivalent :=
  ⟨seifertEquivalent_refl, (seifertEquivalent_symm ·), (seifertEquivalent_trans · ·)⟩
/-- Equivalent Seifert invariants have the same orbifold Euler characteristic. -/
theorem SeifertEquivalent.orbifoldEuler_eq {I₁ I₂ : SeifertOrbifoldInvariants}
    (h : SeifertEquivalent I₁ I₂) : I₁.orbifoldEuler = I₂.orbifoldEuler := by
  induction h with | refl => rfl | tail _ hs ih => obtain ⟨_, _, rfl⟩ := hs; exact ih
/-- Equivalent Seifert invariants have the same rational Euler number. -/
theorem SeifertEquivalent.eulerNumber_eq {I₁ I₂ : SeifertOrbifoldInvariants}
    (h : SeifertEquivalent I₁ I₂) : I₁.eulerNumber = I₂.eulerNumber := by
  induction h with | refl => rfl | tail _ hs ih =>
    obtain ⟨j, k, rfl⟩ := hs
    exact ih.trans (SeifertOrbifoldInvariants.eulerNumber_framingTrade _ j k).symm
private def prefixNormalize (I : SeifertOrbifoldInvariants) (m : ℕ) :
    SeifertOrbifoldInvariants where
  orientable := I.orientable; baseGenus := I.baseGenus; numSingular := I.numSingular
  coneOrder := I.coneOrder; coneOrder_pos := I.coneOrder_pos
  obstruction := I.obstruction + ∑ j : Fin I.numSingular,
    if j.1 < m then I.coneCoeff j / (I.coneOrder j : ℤ) else 0
  coneCoeff j := if j.1 < m then I.coneCoeff j % (I.coneOrder j : ℤ) else I.coneCoeff j
  coprime_cone j := by
    have hd := Int.mul_ediv_add_emod (I.coneCoeff j) (I.coneOrder j : ℤ)
    split_ifs <;> [exact (show I.coneCoeff j % (I.coneOrder j : ℤ) = I.coneCoeff j +
        (-(I.coneCoeff j / (I.coneOrder j : ℤ))) * (I.coneOrder j : ℤ) by linarith) ▸
      (I.coprime_cone j).add_mul_right_right _; exact I.coprime_cone j]
namespace SeifertOrbifoldInvariants
/-- Canonical normalized Seifert invariants reducing every `β_j` into `0 ≤ β_j < α_j`. -/
@[expose] def normalize (I : SeifertOrbifoldInvariants) : SeifertOrbifoldInvariants where
  orientable := I.orientable; baseGenus := I.baseGenus; numSingular := I.numSingular
  coneOrder := I.coneOrder; coneOrder_pos := I.coneOrder_pos
  obstruction := I.obstruction + ∑ j : Fin I.numSingular, I.coneCoeff j / (I.coneOrder j : ℤ)
  coneCoeff j := I.coneCoeff j % (I.coneOrder j : ℤ)
  coprime_cone j := by
    have hd := Int.mul_ediv_add_emod (I.coneCoeff j) (I.coneOrder j : ℤ)
    rw [show I.coneCoeff j % (I.coneOrder j : ℤ) = I.coneCoeff j +
      (-(I.coneCoeff j / (I.coneOrder j : ℤ))) * (I.coneOrder j : ℤ) by linarith]
    exact (I.coprime_cone j).add_mul_right_right _
@[simp] theorem normalize_obstruction (I : SeifertOrbifoldInvariants) : I.normalize.obstruction =
    I.obstruction + ∑ j : Fin I.numSingular, I.coneCoeff j / (I.coneOrder j : ℤ) := rfl
@[simp] theorem normalize_coneCoeff (I : SeifertOrbifoldInvariants) :
    I.normalize.coneCoeff = fun j ↦ I.coneCoeff j % (I.coneOrder j : ℤ) := rfl
theorem normalize_coneCoeff_nonneg (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) :
    0 ≤ I.normalize.coneCoeff j :=
  Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (I.coneOrder_pos j).ne')
theorem normalize_coneCoeff_lt (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) :
    I.normalize.coneCoeff j < (I.normalize.coneOrder j : ℤ) :=
  Int.emod_lt_of_pos _ (by exact_mod_cast I.coneOrder_pos j)
@[simp] theorem normalize_idempotent (I : SeifertOrbifoldInvariants) :
    I.normalize.normalize = I.normalize := by
  dsimp only [normalize]; refine invariants_mk_eq ?_ fun _ ↦ by simp
  rw [Finset.sum_eq_zero fun j _ ↦ Int.ediv_eq_zero_of_lt (Int.emod_nonneg _
    (Int.natCast_ne_zero.mpr (I.coneOrder_pos j).ne')) (Int.emod_lt_of_pos _
    (by exact_mod_cast I.coneOrder_pos j)), add_zero]
theorem normalize_framingTrade (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) (k : ℤ) :
    (I.framingTrade j k).normalize = I.normalize := by
  have hp : (I.coneOrder j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (I.coneOrder_pos j).ne'
  have hb : I.obstruction + k + ∑ i : Fin I.numSingular, Function.update I.coneCoeff j
      (I.coneCoeff j - k * (I.coneOrder j : ℤ)) i / (I.coneOrder i : ℤ) =
      I.obstruction + ∑ i : Fin I.numSingular, I.coneCoeff i / (I.coneOrder i : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by by_cases hi : i = j <;> simp [hi] : Function.update
      I.coneCoeff j (I.coneCoeff j - k * (I.coneOrder j : ℤ)) i / (I.coneOrder i : ℤ) =
      if i = j then (I.coneCoeff j - k * (I.coneOrder j : ℤ)) / (I.coneOrder j : ℤ) else
      I.coneCoeff i / (I.coneOrder i : ℤ)), sum_update_sub, sub_eq_add_neg _ (k * _), ← neg_mul,
      Int.add_mul_ediv_right _ _ hp]; ring
  dsimp only [normalize, framingTrade]; refine invariants_mk_eq hb fun i ↦ ?_
  by_cases hi : i = j <;> [ (subst hi; rw [Function.update_self, sub_eq_add_neg, ← neg_mul,
    Int.add_mul_emod_self_right]); rw [Function.update_of_ne hi] ]
theorem seifertEquivalent_normalize (I : SeifertOrbifoldInvariants) :
    SeifertEquivalent I I.normalize := by
  have hpref m (hm : m ≤ I.numSingular) : SeifertEquivalent I (prefixNormalize I m) := by
    induction m with
    | zero => rw [show prefixNormalize I 0 = I from by
        dsimp only [prefixNormalize]; exact invariants_mk_eq (by simp) fun _ ↦ rfl]
    | succ m ih =>
      let j₀ : Fin I.numSingular := ⟨m, hm⟩
      let k := I.coneCoeff j₀ / (I.coneOrder j₀ : ℤ)
      have hstep : (prefixNormalize I m).framingTrade j₀ k = prefixNormalize I (m + 1) := by
        dsimp only [framingTrade, prefixNormalize]; refine invariants_mk_eq ?_ fun i ↦ ?_
        · rw [add_assoc, ← (by simp : (∑ j : Fin I.numSingular, if j = j₀ then k else 0) = k),
            ← Finset.sum_add_distrib]
          refine congrArg (I.obstruction + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          by_cases h2 : j = j₀ <;> [ (subst h2; simp [j₀, k]);
            (have : j.1 ≠ m := fun e ↦ h2 (Fin.ext e); by_cases h1 : j.1 < m <;>
              simp [h1, h2, show (j.1 < m + 1) ↔ j.1 < m by omega]) ]
        · by_cases hi : i = j₀
          · subst hi; simp only [Function.update_self, j₀, lt_self_iff_false, ↓reduceIte,
              Nat.lt_succ_self]
            linarith [Int.mul_ediv_add_emod (I.coneCoeff j₀) (I.coneOrder j₀ : ℤ)]
          · rw [Function.update_of_ne hi]; have : i.1 ≠ m := fun e ↦ hi (Fin.ext e)
            simp only [show (i.1 < m) ↔ (i.1 < m + 1) by omega]
      exact hstep ▸ seifertEquivalent_trans (ih (Nat.le_of_succ_le hm))
        (seifertEquivalent_framingTrade (prefixNormalize I m) j₀ k)
  exact (show prefixNormalize I I.numSingular = I.normalize from by
    dsimp only [prefixNormalize, normalize]; exact invariants_mk_eq (by simp) fun j ↦ by
      simp [j.isLt]) ▸ hpref I.numSingular le_rfl
@[simp] theorem orbifoldEuler_normalize (I : SeifertOrbifoldInvariants) :
    I.normalize.orbifoldEuler = I.orbifoldEuler :=
  I.seifertEquivalent_normalize.orbifoldEuler_eq.symm
@[simp] theorem eulerNumber_normalize (I : SeifertOrbifoldInvariants) :
    I.normalize.eulerNumber = I.eulerNumber := I.seifertEquivalent_normalize.eulerNumber_eq.symm
end SeifertOrbifoldInvariants
/-- Two Seifert invariant tuples are equivalent iff their normalizations coincide. -/
theorem seifertEquivalent_iff_normalize_eq {I₁ I₂ : SeifertOrbifoldInvariants} :
    SeifertEquivalent I₁ I₂ ↔ I₁.normalize = I₂.normalize := by
  refine ⟨fun h ↦ ?_, fun h ↦ seifertEquivalent_trans I₁.seifertEquivalent_normalize
    (h ▸ seifertEquivalent_symm I₂.seifertEquivalent_normalize)⟩
  induction h with | refl => rfl | tail _ hs ih =>
    obtain ⟨j, k, rfl⟩ := hs
    exact ih.trans (SeifertOrbifoldInvariants.normalize_framingTrade _ j k).symm
/-- **Riemann–Hurwitz 2-orbifold covering formula**: `χ^orb(Σ̃) = d * χ^orb(Σ)`. -/
theorem orbifoldEuler_cover_scaling {I I_tilde : SeifertOrbifoldInvariants} (d : ℕ)
    (coverMap : Fin I_tilde.numSingular → Fin I.numSingular)
    (regPre : Fin I.numSingular → ℕ) (branch : Fin I_tilde.numSingular → ℕ)
    (hdiv : ∀ y, I_tilde.coneOrder y * branch y = I.coneOrder (coverMap y))
    (hdeg : ∀ j, regPre j * I.coneOrder j +
      ∑ y ∈ Finset.univ.filter (fun y ↦ coverMap y = j), branch y = d)
    (hchi : (I_tilde.baseEulerChar : ℤ) - (I_tilde.numSingular : ℤ) - ∑ j, (regPre j : ℤ) =
      (d : ℤ) * ((I.baseEulerChar : ℤ) - (I.numSingular : ℤ))) :
    I_tilde.orbifoldEuler = (d : ℚ) * I.orbifoldEuler := by
  rw [I_tilde.orbifoldEuler_eq_add_sum_inv, I.orbifoldEuler_eq_add_sum_inv]
  have hpos j : (I.coneOrder j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (I.coneOrder_pos j).ne'
  have hinv : ∑ y, (I_tilde.coneOrder y : ℚ)⁻¹ = ∑ j : Fin I.numSingular,
      ∑ y ∈ Finset.univ.filter (coverMap · = j), (branch y : ℚ) / (I.coneOrder j : ℚ) := by
    rw [← Finset.sum_fiberwise Finset.univ coverMap]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have := hpos j; have : (I_tilde.coneOrder y : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (I_tilde.coneOrder_pos y).ne'
    have : (I_tilde.coneOrder y : ℚ) * branch y = I.coneOrder j := by
      exact_mod_cast (hdiv y).trans (congrArg I.coneOrder (Finset.mem_filter.mp hy).2)
    field_simp; linarith
  have hreg : ∑ j, (regPre j : ℚ) + ∑ j : Fin I.numSingular, ∑ y ∈ Finset.univ.filter
      (coverMap · = j), (branch y : ℚ) / (I.coneOrder j : ℚ) =
      (d : ℚ) * ∑ j : Fin I.numSingular, (I.coneOrder j : ℚ)⁻¹ := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := hpos j; have hdegQ : (regPre j : ℚ) * I.coneOrder j + ∑ y ∈ Finset.univ.filter
      (coverMap · = j), (branch y : ℚ) = d := by exact_mod_cast hdeg j
    rw [← Finset.sum_div, ← hdegQ]; field_simp
  linarith [hinv, hreg, (by exact_mod_cast hchi : (I_tilde.baseEulerChar : ℚ) -
    I_tilde.numSingular - ∑ j, (regPre j : ℚ) = (d : ℚ) * (I.baseEulerChar - I.numSingular))]
private lemma sum_finProd_cast (d r : ℕ) (f : Fin r → ℚ) :
    ∑ k : Fin (d * r), f (finProdFinEquiv.symm k).2 = (d : ℚ) * ∑ j : Fin r, f j := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d × Fin r ↦ f p.2), Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]
namespace SeifertOrbifoldInvariants
/-- Explicit `d`-sheeted unramified base-surface pullback cover (`orientable = true`, `1 ≤ g`). -/
@[expose] def unramifiedBaseCover (I : SeifertOrbifoldInvariants) (d : ℕ) :
    SeifertOrbifoldInvariants where
  orientable := true; baseGenus := 1 + d * (I.baseGenus - 1)
  obstruction := (d : ℤ) * I.obstruction; numSingular := d * I.numSingular
  coneOrder k := I.coneOrder (finProdFinEquiv.symm k).2
  coneCoeff k := I.coneCoeff (finProdFinEquiv.symm k).2
  coneOrder_pos _ := I.coneOrder_pos _; coprime_cone _ := I.coprime_cone _
/-- Multiplicative scaling of `orbifoldEuler` on `d`-sheeted unramified base covers (`g ≥ 1`). -/
theorem unramifiedBaseCover_orbifoldEuler (I : SeifertOrbifoldInvariants)
    (hor : I.orientable = true) (hg : 1 ≤ I.baseGenus) (d : ℕ) :
    (I.unramifiedBaseCover d).orbifoldEuler = (d : ℚ) * I.orbifoldEuler := by
  rw [orbifoldEuler_eq_add_sum_inv, orbifoldEuler_eq_add_sum_inv]
  have hbase : ((I.unramifiedBaseCover d).baseEulerChar : ℚ) = (d : ℚ) * I.baseEulerChar := by
    rw [baseEulerChar_true rfl, baseEulerChar_true hor]
    change ((2 - 2 * ((1 + d * (I.baseGenus - 1) : ℕ) : ℤ) : ℤ) : ℚ) = _
    push_cast; rw [Nat.cast_sub hg]; push_cast; ring
  change ((I.unramifiedBaseCover d).baseEulerChar : ℚ) - ((d * I.numSingular : ℕ) : ℚ) +
      ∑ k : Fin (d * I.numSingular), (I.coneOrder (finProdFinEquiv.symm k).2 : ℚ)⁻¹ = _
  rw [hbase, sum_finProd_cast d I.numSingular (fun j ↦ (I.coneOrder j : ℚ)⁻¹)]; push_cast; ring
/-- Multiplicative scaling of `eulerNumber` on `d`-sheeted unramified base covers. -/
theorem unramifiedBaseCover_eulerNumber (I : SeifertOrbifoldInvariants) (d : ℕ) :
    (I.unramifiedBaseCover d).eulerNumber = (d : ℚ) * I.eulerNumber := by
  rw [eulerNumber_def, eulerNumber_def]
  change -(((d : ℤ) * I.obstruction : ℤ) : ℚ) - ∑ k : Fin (d * I.numSingular), (I.coneCoeff
    (finProdFinEquiv.symm k).2 : ℚ) / (I.coneOrder (finProdFinEquiv.symm k).2 : ℚ) = _
  rw [sum_finProd_cast d I.numSingular (fun j ↦ (I.coneCoeff j : ℚ) / I.coneOrder j)]
  push_cast; ring
/-- Fiber-direction quotient by a cyclic subgroup of order `m` coprime to every cone order. -/
@[expose] def fiberQuotient (I : SeifertOrbifoldInvariants) (m : ℕ)
    (hm : ∀ j, Nat.Coprime m (I.coneOrder j)) : SeifertOrbifoldInvariants where
  orientable := I.orientable; baseGenus := I.baseGenus; obstruction := (m : ℤ) * I.obstruction
  numSingular := I.numSingular; coneOrder := I.coneOrder
  coneCoeff j := (m : ℤ) * I.coneCoeff j; coneOrder_pos := I.coneOrder_pos
  coprime_cone j := (Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd_natCast_natCast] using (hm j).symm)).mul_right (I.coprime_cone j)
/-- Cyclic fiber quotients preserve `orbifoldEuler`. -/
@[simp] theorem fiberQuotient_orbifoldEuler (I : SeifertOrbifoldInvariants) (m : ℕ)
    (hm : ∀ j, Nat.Coprime m (I.coneOrder j)) :
    (I.fiberQuotient m hm).orbifoldEuler = I.orbifoldEuler := by
  rw [orbifoldEuler_def, orbifoldEuler_def, baseEulerChar_def, baseEulerChar_def]; rfl
/-- Cyclic fiber quotients of order `m` scale `eulerNumber` by `m`. -/
theorem fiberQuotient_eulerNumber (I : SeifertOrbifoldInvariants) (m : ℕ)
    (hm : ∀ j, Nat.Coprime m (I.coneOrder j)) :
    (I.fiberQuotient m hm).eulerNumber = (m : ℚ) * I.eulerNumber := by
  rw [eulerNumber_def, eulerNumber_def]
  change -(((m : ℤ) * I.obstruction : ℤ) : ℚ) - ∑ j : Fin I.numSingular,
    (((m : ℤ) * I.coneCoeff j : ℤ) : ℚ) / (I.coneOrder j : ℚ) = _
  push_cast; simp only [mul_div_assoc, ← Finset.mul_sum]; ring
end SeifertOrbifoldInvariants
/-- **Virtual Euler characteristic and rational Euler number invariance/scaling**. -/
theorem seifertOrbifold_virtualEulerChar_rational (I : SeifertOrbifoldInvariants) :
    (∀ j k, (I.framingTrade j k).orbifoldEuler = I.orbifoldEuler ∧
      (I.framingTrade j k).eulerNumber = I.eulerNumber) ∧
    (∀ {I'}, SeifertEquivalent I I' →
      I'.orbifoldEuler = I.orbifoldEuler ∧ I'.eulerNumber = I.eulerNumber) ∧
    (I.normalize.orbifoldEuler = I.orbifoldEuler ∧ I.normalize.eulerNumber = I.eulerNumber ∧
      ∀ j, 0 ≤ I.normalize.coneCoeff j ∧
        I.normalize.coneCoeff j < (I.normalize.coneOrder j : ℤ)) ∧
    (I.orientable = true → I.baseGenus = 0 → ∀ (hr : I.numSingular = 3),
      I.orbifoldEuler = TauCeti.orbifoldEulerChar (I.coneOrder ⟨0, by omega⟩)
        (I.coneOrder ⟨1, by omega⟩) (I.coneOrder ⟨2, by omega⟩)) ∧
    (∀ (I_tilde : SeifertOrbifoldInvariants) (d : ℕ) (coverMap : Fin I_tilde.numSingular →
        Fin I.numSingular) (regPre : Fin I.numSingular → ℕ) (branch : Fin I_tilde.numSingular → ℕ),
        (∀ y, I_tilde.coneOrder y * branch y = I.coneOrder (coverMap y)) →
        (∀ j, regPre j * I.coneOrder j + ∑ y ∈ Finset.univ.filter (coverMap · = j),
          branch y = d) →
        ((I_tilde.baseEulerChar : ℤ) - I_tilde.numSingular - ∑ j, (regPre j : ℤ) =
          (d : ℤ) * ((I.baseEulerChar : ℤ) - I.numSingular)) →
        I_tilde.orbifoldEuler = (d : ℚ) * I.orbifoldEuler) ∧
    (I.orientable = true → 1 ≤ I.baseGenus → ∀ (d : ℕ), 0 < d →
      (I.unramifiedBaseCover d).orbifoldEuler = (d : ℚ) * I.orbifoldEuler ∧
        (I.unramifiedBaseCover d).eulerNumber = (d : ℚ) * I.eulerNumber) ∧
    (∀ (m : ℕ) (hm : ∀ j, Nat.Coprime m (I.coneOrder j)),
      (I.fiberQuotient m hm).orbifoldEuler = I.orbifoldEuler ∧
        (I.fiberQuotient m hm).eulerNumber = (m : ℚ) * I.eulerNumber) :=
  ⟨fun j k ↦ ⟨I.orbifoldEuler_framingTrade j k, I.eulerNumber_framingTrade j k⟩,
   fun h ↦ ⟨h.orbifoldEuler_eq.symm, h.eulerNumber_eq.symm⟩, ⟨I.orbifoldEuler_normalize,
     I.eulerNumber_normalize, fun j ↦ ⟨I.normalize_coneCoeff_nonneg j, I.normalize_coneCoeff_lt j⟩⟩,
   I.orbifoldEuler_s2_three, fun _ d cM rP br ↦ orbifoldEuler_cover_scaling d cM rP br,
   fun hor hg d _ ↦ ⟨I.unramifiedBaseCover_orbifoldEuler hor hg d,
     I.unramifiedBaseCover_eulerNumber d⟩, fun m hm ↦ ⟨I.fiberQuotient_orbifoldEuler m hm,
     I.fiberQuotient_eulerNumber m hm⟩⟩
end SeifertInvariants
/-! ### 2. Seifert Presentations, Center, Framing-Trade Isomorphism, and `H₁` Determinant -/
section SeifertPresentation
open TauCeti (OrientableSeifertGroup NonorientableSeifertGroup)
private abbrev OSG (g r : ℕ) (b : ℤ) := OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1)
namespace SeifertOrbifoldInvariants
/-- Orientable-base Seifert fundamental group `π₁(M(I))` via `TauCeti.OrientableSeifertGroup`. -/
abbrev orientableGroup (I : SeifertOrbifoldInvariants) : Type := OrientableSeifertGroup
  I.baseGenus I.numSingular I.obstruction (fun _ ↦ 1) (fun _ ↦ 1) I.coneOrder I.coneCoeff
/-- Nonorientable-base Seifert fundamental group via `TauCeti.NonorientableSeifertGroup`. -/
abbrev nonorientableGroup (I : SeifertOrbifoldInvariants) (η : Fin I.baseGenus → ℤ) : Type :=
  NonorientableSeifertGroup I.baseGenus I.numSingular I.obstruction η I.coneOrder I.coneCoeff
/-- Regular fiber class `h` lies in the center of `I.orientableGroup`. -/
theorem orientableGroup_h_mem_center (I : SeifertOrbifoldInvariants) :
    (OrientableSeifertGroup.h : I.orientableGroup) ∈ Subgroup.center I.orientableGroup :=
  OrientableSeifertGroup.h_mem_center (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Cyclic subgroup `⟨h⟩` is normal in `I.nonorientableGroup η` for sign twists `η_i = ±1`. -/
theorem nonorientableGroup_normal_zpowers_h (I : SeifertOrbifoldInvariants)
    {η : Fin I.baseGenus → ℤ} (hη : ∀ i, η i = 1 ∨ η i = -1) :
    (Subgroup.zpowers (NonorientableSeifertGroup.h : I.nonorientableGroup η)).Normal :=
  NonorientableSeifertGroup.normal_zpowers_h hη
end SeifertOrbifoldInvariants
private lemma list_ofFn_ite_mul_center {M : Type*} [Group M] :
    ∀ {r : ℕ} (f : Fin r → M) (j : Fin r) {z : M}, z ∈ Subgroup.center M →
      (List.ofFn fun i ↦ if i = j then f j * z else f i).prod = (List.ofFn f).prod * z
  | 0, _, j, _, _ => Fin.elim0 j
  | _ + 1, f, j, z, hz => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    refine Fin.cases (fun hz ↦ by
      simp only [↓reduceIte, Fin.succ_ne_zero, mul_assoc]
      rw [← Subgroup.mem_center_iff.mp hz, ← mul_assoc]) (fun j' hz ↦ by
      simp only [(Fin.succ_ne_zero j').symm, ↓reduceIte, Fin.succ_inj]
      rw [list_ofFn_ite_mul_center (fun i ↦ f i.succ) j' hz, mul_assoc]) j hz
private def rawFramingTradeHom (g r : ℕ) (b₁ b₂ : ℤ) (α : Fin r → ℕ) (β₁ β₂ : Fin r → ℤ)
    (j : Fin r) (s : ℤ) (hb : b₂ + s = b₁)
    (hβ : ∀ i, (if i = j then s * (α j : ℤ) + β₁ j else β₁ i) = β₂ i) :
    OSG g r b₁ α β₁ →* OSG g r b₂ α β₂ :=
  have hzc := OrientableSeifertGroup.h_mem_center (g := g) (r := r) (b := b₂)
    (ε := fun _ ↦ 1) (δ := fun _ ↦ 1) (α := α) (β := β₂) (fun _ ↦ rfl) (fun _ ↦ rfl)
  OrientableSeifertGroup.lift OrientableSeifertGroup.a OrientableSeifertGroup.bGen
    (fun i ↦ if i = j then .x j * .h ^ s else .x i) .h OrientableSeifertGroup.conj_a_h
    OrientableSeifertGroup.conj_bGen_h
    (fun _ ↦ commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hzc _))
    (fun i ↦ by
      by_cases hi : i = j
      · subst hi
        have hc : Commute (.x i : OSG g r b₂ α β₂) .h :=
          commutatorElement_eq_one_iff_mul_comm.mp (OrientableSeifertGroup.comm_x_h i)
        have hp : (.h ^ s : OSG g r b₂ α β₂) ^ α i = .h ^ (s * (α i : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul]
        simp only [ite_true]; rw [(hc.zpow_right s).mul_pow, hp, mul_assoc, ← zpow_add,
          show s * (α i : ℤ) + β₁ i = β₂ i by simpa using hβ i]
        exact OrientableSeifertGroup.seifert_rel i
      · simp only [hi, ↓reduceIte, show β₁ i = β₂ i by simpa [hi] using hβ i]
        exact OrientableSeifertGroup.seifert_rel i)
    (by rw [list_ofFn_ite_mul_center _ j (Subgroup.zpow_mem (Subgroup.center _) hzc s),
          ← mul_assoc, OrientableSeifertGroup.surface_rel, ← zpow_add, hb])
private lemma rawFramingTradeHom_comp_id {g r : ℕ} {b₁ b₂ : ℤ} {α : Fin r → ℕ}
    {β₁ β₂ : Fin r → ℤ} {j : Fin r} {s₁ s₂ : ℤ} (hb₁ : b₂ + s₁ = b₁) (hb₂ : b₁ + s₂ = b₂)
    (hβ₁ : ∀ i, (if i = j then s₁ * (α j : ℤ) + β₁ j else β₁ i) = β₂ i)
    (hβ₂ : ∀ i, (if i = j then s₂ * (α j : ℤ) + β₂ j else β₂ i) = β₁ i) (hs : s₁ + s₂ = 0) :
    (rawFramingTradeHom g r b₂ b₁ α β₂ β₁ j s₂ hb₂ hβ₂).comp
      (rawFramingTradeHom g r b₁ b₂ α β₁ β₂ j s₁ hb₁ hβ₁) = MonoidHom.id _ :=
  OrientableSeifertGroup.hom_ext (fun _ ↦ by dsimp [rawFramingTradeHom]; simp)
    (fun _ ↦ by dsimp [rawFramingTradeHom]; simp)
    (fun i ↦ by
      dsimp only [rawFramingTradeHom]
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, OrientableSeifertGroup.lift_x]
      split_ifs with hi
      · subst hi; simp only [map_mul, map_zpow, OrientableSeifertGroup.lift_x,
          OrientableSeifertGroup.lift_h, ite_true, mul_assoc, ← zpow_add]
        rw [add_comm s₂ s₁, hs, zpow_zero, mul_one]
      · rw [OrientableSeifertGroup.lift_x]; simp only [hi, ↓reduceIte])
    (by dsimp [rawFramingTradeHom]; simp)
private def rawFramingTradeEquiv (g r : ℕ) (b : ℤ) (α : Fin r → ℕ) (β : Fin r → ℤ)
    (j : Fin r) (k : ℤ) :
    OSG g r b α β ≃* OSG g r (b + k) α (Function.update β j (β j - k * α j)) :=
  let β' := Function.update β j (β j - k * (α j : ℤ))
  have h1 i : (if i = j then (-k) * (α j : ℤ) + β j else β i) = β' i := by
    by_cases hi : i = j <;> [ (subst hi; simp [β']; ring); simp [β', hi] ]
  have h2 i : (if i = j then k * (α j : ℤ) + β' j else β' i) = β i := by
    by_cases hi : i = j <;> [ (subst hi; simp [β']); simp [β', hi] ]
  MonoidHom.toMulEquiv (rawFramingTradeHom g r b (b + k) α β β' j (-k) (by ring) h1)
    (rawFramingTradeHom g r (b + k) b α β' β j k rfl h2)
    (rawFramingTradeHom_comp_id (by ring) rfl h1 h2 (neg_add_cancel k))
    (rawFramingTradeHom_comp_id rfl (by ring) h2 h1 (add_neg_cancel k))
namespace SeifertOrbifoldInvariants
/-- Explicit group isomorphism `I.orientableGroup ≃* (I.framingTrade j k).orientableGroup`. -/
def framingTradeMulEquiv (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) (k : ℤ) :
    I.orientableGroup ≃* (I.framingTrade j k).orientableGroup :=
  rawFramingTradeEquiv I.baseGenus I.numSingular I.obstruction I.coneOrder I.coneCoeff j k
@[simp] theorem framingTradeMulEquiv_a (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) (i : Fin I.baseGenus) : I.framingTradeMulEquiv j k (OrientableSeifertGroup.a i) =
      OrientableSeifertGroup.a i := by
  change (rawFramingTradeEquiv _ _ _ _ _ j k) _ = _; dsimp only [rawFramingTradeEquiv]
  rw [MonoidHom.toMulEquiv_apply]; dsimp only [rawFramingTradeHom]
  exact OrientableSeifertGroup.lift_a _ _ _ _ _ _ _ _ _ i
@[simp] theorem framingTradeMulEquiv_bGen (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) (i : Fin I.baseGenus) : I.framingTradeMulEquiv j k
      (OrientableSeifertGroup.bGen i) = OrientableSeifertGroup.bGen i := by
  change (rawFramingTradeEquiv _ _ _ _ _ j k) _ = _; dsimp only [rawFramingTradeEquiv]
  rw [MonoidHom.toMulEquiv_apply]; dsimp only [rawFramingTradeHom]
  exact OrientableSeifertGroup.lift_bGen _ _ _ _ _ _ _ _ _ i
@[simp] theorem framingTradeMulEquiv_h (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular)
    (k : ℤ) : I.framingTradeMulEquiv j k OrientableSeifertGroup.h = OrientableSeifertGroup.h := by
  change (rawFramingTradeEquiv _ _ _ _ _ j k) _ = _; dsimp only [rawFramingTradeEquiv]
  rw [MonoidHom.toMulEquiv_apply]; dsimp only [rawFramingTradeHom]
  exact OrientableSeifertGroup.lift_h _ _ _ _ _ _ _ _ _
@[simp] theorem framingTradeMulEquiv_x_self (I : SeifertOrbifoldInvariants)
    (j : Fin I.numSingular) (k : ℤ) : I.framingTradeMulEquiv j k (OrientableSeifertGroup.x j) =
      OrientableSeifertGroup.x j * OrientableSeifertGroup.h ^ (-k) := by
  change (rawFramingTradeEquiv _ _ _ _ _ j k) _ = _; dsimp only [rawFramingTradeEquiv]
  rw [MonoidHom.toMulEquiv_apply]; dsimp only [rawFramingTradeHom]
  rw [OrientableSeifertGroup.lift_x]; simp only [↓reduceIte]; rfl
@[simp] theorem framingTradeMulEquiv_x_ne (I : SeifertOrbifoldInvariants)
    {j i : Fin I.numSingular} (hi : i ≠ j) (k : ℤ) :
    I.framingTradeMulEquiv j k (OrientableSeifertGroup.x i) = OrientableSeifertGroup.x i := by
  change (rawFramingTradeEquiv _ _ _ _ _ j k) _ = _; dsimp only [rawFramingTradeEquiv]
  rw [MonoidHom.toMulEquiv_apply]; dsimp only [rawFramingTradeHom]
  rw [OrientableSeifertGroup.lift_x]; simp only [hi, ↓reduceIte]; rfl
@[simp] theorem framingTradeMulEquiv_symm_x_self (I : SeifertOrbifoldInvariants)
    (j : Fin I.numSingular) (k : ℤ) : (I.framingTradeMulEquiv j k).symm
      (OrientableSeifertGroup.x j) = .x j * .h ^ k := by
  change (rawFramingTradeEquiv _ _ _ _ _ j k).symm
    (OrientableSeifertGroup.x (r := I.numSingular) j) = _
  dsimp only [rawFramingTradeEquiv]; rw [MonoidHom.toMulEquiv_symm_apply]
  dsimp only [rawFramingTradeHom]; rw [OrientableSeifertGroup.lift_x]; simp
end SeifertOrbifoldInvariants
/-- Seifert-equivalent invariants induce isomorphic orientable Seifert fundamental groups. -/
theorem SeifertEquivalent.orientableGroup_nonempty {I₁ I₂ : SeifertOrbifoldInvariants}
    (h : SeifertEquivalent I₁ I₂) : Nonempty (I₁.orientableGroup ≃* I₂.orientableGroup) := by
  induction h with | refl => exact ⟨.refl _⟩ | tail _ hs ih =>
    obtain ⟨j, k, rfl⟩ := hs; obtain ⟨e⟩ := ih
    exact ⟨e.trans (SeifertOrbifoldInvariants.framingTradeMulEquiv _ j k)⟩
/-- Integral Seifert abelianization relation matrix of size `(r + 1) × (r + 1)`. -/
def seifertRelationMatrix (I : SeifertOrbifoldInvariants) :
    Matrix (Fin (I.numSingular + 1)) (Fin (I.numSingular + 1)) ℤ :=
  Fin.lastCases (fun k ↦ if k = Fin.last I.numSingular then -I.obstruction else 1)
    (fun j k ↦ if k = j.castSucc then (I.coneOrder j : ℤ)
      else if k = Fin.last I.numSingular then I.coneCoeff j else 0)
theorem seifertRelationMatrix_def (I : SeifertOrbifoldInvariants) : seifertRelationMatrix I =
    Fin.lastCases (fun k ↦ if k = Fin.last I.numSingular then -I.obstruction else 1)
      (fun j k ↦ if k = j.castSucc then (I.coneOrder j : ℤ)
        else if k = Fin.last I.numSingular then I.coneCoeff j else 0) := (rfl)
@[simp] theorem seifertRelationMatrix_castSucc (I : SeifertOrbifoldInvariants)
    (j : Fin I.numSingular) (k : Fin (I.numSingular + 1)) :
    seifertRelationMatrix I j.castSucc k = if k = j.castSucc then (I.coneOrder j : ℤ)
      else if k = Fin.last I.numSingular then I.coneCoeff j else 0 := by
  simp [seifertRelationMatrix_def]
@[simp] theorem seifertRelationMatrix_last (I : SeifertOrbifoldInvariants)
    (k : Fin (I.numSingular + 1)) : seifertRelationMatrix I (Fin.last I.numSingular) k =
      if k = Fin.last I.numSingular then -I.obstruction else 1 := by
  simp [seifertRelationMatrix_def]
/-- Exact determinant identity `((seifertRelationMatrix I).det : ℚ) = (∏ j, α_j) * e(I)`. -/
theorem seifertRelationMatrix_det (I : SeifertOrbifoldInvariants) :
    ((seifertRelationMatrix I).det : ℚ) =
      (∏ j : Fin I.numSingular, (I.coneOrder j : ℚ)) * I.eulerNumber := by
  let L := Fin.last I.numSingular; let M : Matrix _ _ ℚ := (seifertRelationMatrix I).map Int.cast
  let rowF (s : Finset (Fin I.numSingular)) := M L - ∑ j ∈ s, (I.coneOrder j : ℚ)⁻¹ • M j.castSucc
  have hdet_inv s : (M.updateRow L (rowF s)).det = M.det := by
    induction s using Finset.induction_on with | empty => simp [rowF] | @insert a s ha ih =>
      have hne : L ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'; let A := M.updateRow L (rowF s)
      rw [show M.updateRow L (rowF (insert a s)) = A.updateRow L (A L +
          (-(I.coneOrder a : ℚ)⁻¹) • A a.castSucc) from (by
        rw [← Matrix.updateRow_idem (A := M)]; congr 1
        simp only [A, Matrix.updateRow_self, Matrix.updateRow_ne hne.symm, rowF,
          Finset.sum_insert ha]; ext k; simp; ring), Matrix.det_updateRow_add_smul_self A hne, ih]
  let M' := M.updateRow L (rowF Finset.univ)
  have hM_last : M' L = rowF Finset.univ := Matrix.updateRow_self ..
  have hM_row (j : Fin I.numSingular) : M' j.castSucc = M j.castSucc :=
    Matrix.updateRow_ne (Fin.castSucc_lt_last j).ne ..
  have hM'_upper : M'.IsUpperTriangular := fun i k hki ↦ Fin.lastCases (fun hki ↦ by
    obtain ⟨l, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last k
    · have hl : (I.coneOrder l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (I.coneOrder_pos l).ne'
      have hz : ∑ j ∈ Finset.univ.erase l, (I.coneOrder j : ℚ)⁻¹ * M j.castSucc l.castSucc =
          0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [M, show l.castSucc ≠ j.castSucc from
          fun h ↦ Finset.ne_of_mem_erase hj (Fin.castSucc_injective _ h).symm,
          (Fin.castSucc_lt_last l).ne]
      rw [hM_last]; simp only [rowF, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), hz, add_zero]
      simp [M, L, (Fin.castSucc_lt_last l).ne, inv_mul_cancel₀ hl]
    · exact absurd hki (lt_irrefl _)) (fun j hki ↦ by
      have h1 : k ≠ j.castSucc := Fin.ne_of_lt hki
      have h2 : k ≠ Fin.last I.numSingular := Fin.ne_of_lt (lt_trans hki (Fin.castSucc_lt_last j))
      rw [hM_row]; simp [M, h1, h2]) i hki
  have hdiag : M' L L = I.eulerNumber := by
    rw [hM_last, SeifertOrbifoldInvariants.eulerNumber_def]
    simp only [rowF, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact congrArg₂ (· - ·) (by simp [M, L]) (Finset.sum_congr rfl fun j _ ↦ by
      simp [M, L, (Fin.castSucc_lt_last j).ne', div_eq_inv_mul])
  rw [show ((seifertRelationMatrix I).det : ℚ) = M.det from (by
    simpa [M] using (Int.castRingHom ℚ).map_det (seifertRelationMatrix I)), ← hdet_inv Finset.univ]
  change M'.det = _; rw [Matrix.det_of_isUpperTriangular hM'_upper, Fin.prod_univ_castSucc, hdiag]
  exact congrArg (· * I.eulerNumber) (Finset.prod_congr rfl fun j _ ↦ by rw [hM_row]; simp [M])
/-- Submodule of `(Fin (2 * g) → ℤ) × (Fin (r + 1) → ℤ)` spanned by `seifertRelationMatrix`. -/
def seifertRelSubmodule (I : SeifertOrbifoldInvariants) :
    Submodule ℤ ((Fin (2 * I.baseGenus) → ℤ) × (Fin (I.numSingular + 1) → ℤ)) :=
  Submodule.span ℤ (Set.range fun i : Fin (I.numSingular + 1) ↦
    ((0 : Fin (2 * I.baseGenus) → ℤ), seifertRelationMatrix I i))
theorem seifertRelSubmodule_def (I : SeifertOrbifoldInvariants) : seifertRelSubmodule I =
    Submodule.span ℤ (Set.range fun i : Fin (I.numSingular + 1) ↦
      ((0 : Fin (2 * I.baseGenus) → ℤ), seifertRelationMatrix I i)) := (rfl)
private def handleIdxEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin (2 * g) :=
  finSumFinEquiv.trans (finCongr (two_mul g).symm)
private lemma list_map_ofAdd_prod {A : Type*} [AddCommMonoid A] :
    ∀ l : List A, (l.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd l.sum
  | [] => rfl
  | _ :: t => by rw [List.map_cons, List.prod_cons, list_map_ofAdd_prod t, ← ofAdd_add]; rfl
private lemma list_map_ofMul_sum {G : Type*} [CommGroup G] :
    ∀ l : List G, (l.map Additive.ofMul).sum = Additive.ofMul l.prod
  | [] => rfl
  | _ :: t => by rw [List.map_cons, List.sum_cons, list_map_ofMul_sum t, ← ofMul_mul]; rfl
private lemma seifertRow_castSucc_vec (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) :
    (I.coneOrder j : ℤ) • Pi.single j.castSucc (1 : ℤ) + I.coneCoeff j •
      Pi.single (Fin.last I.numSingular) (1 : ℤ) = seifertRelationMatrix I j.castSucc := by
  ext k; by_cases hk1 : k = j.castSucc
  · subst hk1; simp [(Fin.castSucc_lt_last j).ne]
  · by_cases hk2 : k = Fin.last I.numSingular
    · subst hk2; simp [(Fin.castSucc_lt_last j).ne']
    · simp [hk1, hk2]
private lemma seifertRow_last_vec (I : SeifertOrbifoldInvariants) :
    (∑ j : Fin I.numSingular, Pi.single j.castSucc (1 : ℤ)) -
      I.obstruction • Pi.single (Fin.last I.numSingular) (1 : ℤ) =
      seifertRelationMatrix I (Fin.last I.numSingular) := by
  ext k; obtain ⟨l, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last k <;>
    simp [(Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', Pi.single_apply]
private def abelQuotientMap (I : SeifertOrbifoldInvariants) : I.orientableGroup →*
    Multiplicative (((Fin (2 * I.baseGenus) → ℤ) × (Fin (I.numSingular + 1) → ℤ)) ⧸
      seifertRelSubmodule I) :=
  let q u v := Multiplicative.ofAdd ((seifertRelSubmodule I).mkQ (u, v))
  OrientableSeifertGroup.lift (fun i ↦ q (Pi.single (handleIdxEquiv I.baseGenus (.inl i)) 1) 0)
    (fun i ↦ q (Pi.single (handleIdxEquiv I.baseGenus (.inr i)) 1) 0)
    (fun j ↦ q 0 (Pi.single j.castSucc 1)) (q 0 (Pi.single (Fin.last I.numSingular) 1))
    (fun _ ↦ by simp [mul_inv_cancel_comm]) (fun _ ↦ by simp [mul_inv_cancel_comm])
    (fun _ ↦ by simp [commutatorElement_def, mul_inv_cancel_comm])
    (fun j ↦ Multiplicative.toAdd.injective (by
      simp only [q, toAdd_mul, toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, ← natCast_zsmul]
      rw [← map_zsmul, ← map_zsmul, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero, add_zero,
        seifertRow_castSucc_vec, seifertRelSubmodule_def]; exact Submodule.subset_span ⟨_, rfl⟩))
    (by
      rw [List.prod_eq_one fun _ hx ↦ by
        obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; simp [commutatorElement_def], one_mul]
      apply Multiplicative.toAdd.injective
      have h1 := list_map_ofAdd_prod (List.ofFn fun j : Fin I.numSingular ↦
        (seifertRelSubmodule I).mkQ (0, Pi.single j.castSucc 1))
      have hsum : (∑ j : Fin I.numSingular, ((0 : Fin (2 * I.baseGenus) → ℤ),
          (Pi.single j.castSucc 1 : Fin (I.numSingular + 1) → ℤ))) =
          (0, ∑ j : Fin I.numSingular, Pi.single j.castSucc 1) :=
        Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      simp only [List.map_ofFn, Function.comp_def] at h1; dsimp only [q]
      rw [h1, List.sum_ofFn, ← map_sum, hsum, toAdd_ofAdd, toAdd_zpow, toAdd_ofAdd, ← map_zsmul,
        ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_zero, seifertRow_last_vec,
        seifertRelSubmodule_def]; exact Submodule.subset_span ⟨Fin.last I.numSingular, rfl⟩)
private lemma abelQuotientMap_a (I : SeifertOrbifoldInvariants) (i : Fin I.baseGenus) :
    abelQuotientMap I (.a i) = Multiplicative.ofAdd ((seifertRelSubmodule I).mkQ
      (Pi.single (handleIdxEquiv I.baseGenus (.inl i)) 1, 0)) := by
  dsimp only [abelQuotientMap]; exact OrientableSeifertGroup.lift_a _ _ _ _ _ _ _ _ _ i
private lemma abelQuotientMap_bGen (I : SeifertOrbifoldInvariants) (i : Fin I.baseGenus) :
    abelQuotientMap I (.bGen i) = Multiplicative.ofAdd ((seifertRelSubmodule I).mkQ
      (Pi.single (handleIdxEquiv I.baseGenus (.inr i)) 1, 0)) := by
  dsimp only [abelQuotientMap]; exact OrientableSeifertGroup.lift_bGen _ _ _ _ _ _ _ _ _ i
private lemma abelQuotientMap_x (I : SeifertOrbifoldInvariants) (j : Fin I.numSingular) :
    abelQuotientMap I (.x j) = Multiplicative.ofAdd ((seifertRelSubmodule I).mkQ
      (0, Pi.single j.castSucc 1)) := by
  dsimp only [abelQuotientMap]; exact OrientableSeifertGroup.lift_x _ _ _ _ _ _ _ _ _ j
private lemma abelQuotientMap_h (I : SeifertOrbifoldInvariants) : abelQuotientMap I .h =
    Multiplicative.ofAdd ((seifertRelSubmodule I).mkQ (0, Pi.single (Fin.last I.numSingular) 1)) :=
  by dsimp only [abelQuotientMap]; exact OrientableSeifertGroup.lift_h _ _ _ _ _ _ _ _ _
private def abelQuotientInvAux (I : SeifertOrbifoldInvariants) :
    (Fin (2 * I.baseGenus) → ℤ) × (Fin (I.numSingular + 1) → ℤ) →ₗ[ℤ]
      Additive (Group.Abelianization I.orientableGroup) :=
  let mk (g : I.orientableGroup) := Additive.ofMul (Group.Abelianization.of g)
  let hMap m := Sum.elim (fun i ↦ mk (.a i)) (fun i ↦ mk (.bGen i))
    ((handleIdxEquiv I.baseGenus).symm m)
  let sMap k := Fin.lastCases (mk OrientableSeifertGroup.h) (fun j ↦ mk (.x j)) k
  (LinearMap.lsum ℤ (fun _ ↦ ℤ) ℤ (fun m ↦ LinearMap.id.smulRight (hMap m))).coprod
    (LinearMap.lsum ℤ (fun _ ↦ ℤ) ℤ (fun k ↦ LinearMap.id.smulRight (sMap k)))
private lemma abelQuotientInvAux_ker (I : SeifertOrbifoldInvariants) :
    seifertRelSubmodule I ≤ LinearMap.ker (abelQuotientInvAux I) := by
  let ofG := (Group.Abelianization.of : I.orientableGroup →* Group.Abelianization _)
  rw [seifertRelSubmodule_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]; change abelQuotientInvAux I (0, _) = 0
  obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;>
    [rw [← seifertRow_castSucc_vec I j]; rw [← seifertRow_last_vec I]] <;>
    simp only [abelQuotientInvAux, LinearMap.coprod_apply, map_zero, zero_add, map_add, map_sub,
      map_sum, map_zsmul, LinearMap.lsum_piSingle, LinearMap.smulRight_apply, LinearMap.id_apply,
      one_smul, Fin.lastCases_castSucc, Fin.lastCases_last]
  · have hab := congrArg ofG (OrientableSeifertGroup.seifert_rel j)
    rw [map_mul, map_pow, map_zpow, map_one] at hab; exact congrArg Additive.ofMul hab
  · have hm := list_map_ofMul_sum (List.ofFn fun j : Fin I.numSingular ↦ ofG (.x j))
    simp only [List.map_ofFn, Function.comp_def] at hm
    have hcomm : ofG (List.ofFn fun i : Fin I.baseGenus ↦
        ⁅(OrientableSeifertGroup.a i : I.orientableGroup), .bGen i⁆).prod = 1 := by
      rw [map_list_prod]; exact List.prod_eq_one fun _ hz ↦ by
        obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hz; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hw
        simp [commutatorElement_def]
    have hab := congrArg ofG (OrientableSeifertGroup.surface_rel : (_ : I.orientableGroup) = _)
    rw [map_mul, hcomm, one_mul] at hab
    rw [show (∑ j : Fin I.numSingular, Additive.ofMul (ofG (.x j))) = Additive.ofMul (ofG
        (List.ofFn fun j : Fin I.numSingular ↦ .x j).prod) from (by
      rw [← List.sum_ofFn, hm]
      exact congrArg Additive.ofMul (by rw [map_list_prod, List.map_ofFn]; rfl)), sub_eq_zero]
    exact congrArg Additive.ofMul (hab.trans (map_zpow _ _ _))
namespace SeifertOrbifoldInvariants
/-- Explicit abelianization isomorphism for `I.orientableGroup`. -/
def orientableAbelianizationEquiv (I : SeifertOrbifoldInvariants) :
    Additive (Group.Abelianization I.orientableGroup) ≃+
      (((Fin (2 * I.baseGenus) → ℤ) × (Fin (I.numSingular + 1) → ℤ)) ⧸
        seifertRelSubmodule I) := let mkQ := (seifertRelSubmodule I).mkQ
  let fwd := (Group.Abelianization.lift (abelQuotientMap I)).toAdditiveLeft
  let bwd := (Submodule.liftQ (seifertRelSubmodule I) (abelQuotientInvAux I)
    (abelQuotientInvAux_ker I)).toAddMonoidHom
  have hgen g v (h1 : abelQuotientMap I g = Multiplicative.ofAdd (mkQ v))
      (h2 : abelQuotientInvAux I v = .ofMul (.of g)) :
      bwd (fwd (.ofMul (.of g))) = .ofMul (.of g) ∧ fwd (bwd (mkQ v)) = mkQ v := by
    have hf : fwd (.ofMul (.of g)) = mkQ v := by
      change Multiplicative.toAdd (Group.Abelianization.lift (abelQuotientMap I) (.of g)) = _
      rw [Group.Abelianization.lift_apply_of, h1, toAdd_ofAdd]
    have hb : bwd (mkQ v) = .ofMul (.of g) :=
      ((seifertRelSubmodule I).liftQ_apply _ v (h := abelQuotientInvAux_ker I)).trans h2
    exact ⟨hf ▸ hb, hb ▸ hf⟩
  have hL {g v} h1 h2 := Additive.ofMul.injective (hgen g v h1 h2).1
  have hR {g v} h1 h2 := (hgen g v h1 h2).2
  AddMonoidHom.toAddEquiv fwd bwd (AddMonoidHom.ext fun x ↦ congrArg Additive.ofMul
    (DFunLike.congr_fun (Group.Abelianization.hom_ext (bwd.toMultiplicativeLeft.comp
      (Group.Abelianization.lift (abelQuotientMap I))) (MonoidHom.id _)
      (OrientableSeifertGroup.hom_ext (fun i ↦ hL (abelQuotientMap_a I i)
        (by simp [abelQuotientInvAux])) (fun i ↦ hL (abelQuotientMap_bGen I i)
        (by simp [abelQuotientInvAux])) (fun j ↦ hL (abelQuotientMap_x I j)
        (by simp [abelQuotientInvAux])) (hL (abelQuotientMap_h I)
        (by simp [abelQuotientInvAux])))) x.toMul)) (AddMonoidHom.ext fun q ↦ by
      obtain ⟨⟨u, v⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [show (u, v) = (∑ m : Fin (2 * I.baseGenus), u m • (Pi.single m 1, 0)) + (∑ k : Fin
        (I.numSingular + 1), v k • (0, Pi.single k 1)) by ext i <;> simp [Prod.fst_sum,
          Prod.snd_sum, Pi.single_apply]]
      change fwd (bwd (mkQ _)) = mkQ _; simp only [map_add, map_sum, map_zsmul]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ congrArg (_ • ·) ?_
      · obtain ⟨a | b, rfl⟩ := (handleIdxEquiv I.baseGenus).surjective m <;> [exact hR
          (abelQuotientMap_a I a) (by simp [abelQuotientInvAux]); exact hR
          (abelQuotientMap_bGen I b) (by simp [abelQuotientInvAux])]
      · obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last m <;> [exact hR
          (abelQuotientMap_x I j) (by simp [abelQuotientInvAux]); exact hR (abelQuotientMap_h I)
          (by simp [abelQuotientInvAux])])
/-- Genus-zero simplification of `orientableAbelianizationEquiv`. -/
def orientableAbelianizationEquivGenusZero (I : SeifertOrbifoldInvariants) (hg : I.baseGenus = 0) :
    Additive (Group.Abelianization I.orientableGroup) ≃+ ((Fin (I.numSingular + 1) → ℤ) ⧸
      LinearMap.range (seifertRelationMatrix I).transpose.mulVecLin) := by
  have hempty : IsEmpty (Fin (2 * I.baseGenus)) := ⟨fun m ↦ by have := m.isLt; omega⟩
  let eProd : ((Fin (2 * I.baseGenus) → ℤ) × (Fin (I.numSingular + 1) → ℤ)) ≃ₗ[ℤ]
      (Fin (I.numSingular + 1) → ℤ) :=
    { toFun := Prod.snd, invFun := (0, ·), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ (hempty.false i).elim) rfl
      right_inv := fun _ ↦ rfl }
  refine I.orientableAbelianizationEquiv.trans
    (Submodule.Quotient.equiv (seifertRelSubmodule I) _ eProd ?_).toAddEquiv
  rw [seifertRelSubmodule_def, Submodule.map_span]; refine le_antisymm (Submodule.span_le.mpr
    (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨Pi.single i 1, by ext k; simp [eProd]⟩)) ?_
  rintro _ ⟨v, rfl⟩; rw [show v = ∑ i, v i • Pi.single i 1 by ext i; simp [Pi.single_apply],
    map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [LinearMap.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(0, seifertRelationMatrix I i), ⟨i, rfl⟩, by ext k; simp [eProd]⟩)
/-- Exact cardinality of `H₁(M(I); ℤ)` for rational homology sphere Seifert presentations. -/
theorem natCard_abelianization_orientableGroup (I : SeifertOrbifoldInvariants)
    (hg : I.baseGenus = 0) (he : I.eulerNumber ≠ 0) :
    (Nat.card (Group.Abelianization I.orientableGroup) : ℚ) =
      |(∏ j : Fin I.numSingular, (I.coneOrder j : ℚ)) * I.eulerNumber| := by
  let A := (seifertRelationMatrix I).transpose
  have hdetQ : (A.det : ℚ) = (∏ j, (I.coneOrder j : ℚ)) * I.eulerNumber := by
    rw [Matrix.det_transpose, seifertRelationMatrix_det]
  have hdet_ne : A.det ≠ 0 := fun h0 ↦ mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    Nat.cast_ne_zero.mpr (I.coneOrder_pos j).ne') he (hdetQ.symm.trans (by exact_mod_cast h0))
  let e := LinearEquiv.ofInjective A.mulVecLin (by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hmul : A.adjugate *ᵥ (A *ᵥ v) = 0 := by rw [show A *ᵥ v = 0 from hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_eq_zero] at hmul; exact hmul.resolve_left hdet_ne)
  have hcard_quot := Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e.toAddEquiv
  rw [show ((LinearMap.range A.mulVecLin).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      (e.toAddEquiv : _ →+ _)) = A.mulVecLin from rfl, show LinearMap.det A.mulVecLin = A.det by
    rw [show A.mulVecLin = Matrix.toLin' A from (Matrix.toLin'_apply' A).symm,
      LinearMap.det_toLin']] at hcard_quot
  rw [(Nat.card_congr Additive.ofMul).trans (Nat.card_congr
    (I.orientableAbelianizationEquivGenusZero hg).toEquiv), ← hcard_quot, Nat.cast_natAbs,
    Int.cast_abs, hdetQ]
/-- When `eulerNumber = 0`, `H₁(M(I); ℤ)` is infinite (`⟨h⟩` projects onto `ℤ ⊂ ℚ`). -/
theorem infinite_abelianization_orientableGroup_of_euler_zero (I : SeifertOrbifoldInvariants)
    (he : I.eulerNumber = 0) : Infinite (Group.Abelianization I.orientableGroup) := by
  let ψ : Group.Abelianization I.orientableGroup →* Multiplicative ℚ :=
    Group.Abelianization.lift (OrientableSeifertGroup.toMultiplicativeRat
      (fun j ↦ (I.coneOrder_pos j).ne') (by rw [eulerNumber_def] at he; linarith))
  refine Infinite.of_injective (fun z : ℤ ↦ Group.Abelianization.of (.h : I.orientableGroup) ^ z)
    (fun z₁ z₂ hz ↦ by
      simpa [ψ, OrientableSeifertGroup.toMultiplicativeRat_h] using
        congrArg (fun x ↦ Multiplicative.toAdd (ψ x)) hz)
end SeifertOrbifoldInvariants
/-- **Seifert presentation structure theorem**. -/
theorem seifertPresentation_center_abelianization_det (I : SeifertOrbifoldInvariants) :
    ((OrientableSeifertGroup.h : I.orientableGroup) ∈ Subgroup.center I.orientableGroup) ∧
    (∀ j k, Nonempty (I.orientableGroup ≃* (I.framingTrade j k).orientableGroup)) ∧
    (∀ {I'}, SeifertEquivalent I I' → Nonempty (I.orientableGroup ≃* I'.orientableGroup)) ∧
    (((seifertRelationMatrix I).det : ℚ) =
      (∏ j : Fin I.numSingular, (I.coneOrder j : ℚ)) * I.eulerNumber) ∧
    (I.baseGenus = 0 → I.eulerNumber ≠ 0 → (Nat.card (Group.Abelianization I.orientableGroup) :
      ℚ) = |(∏ j : Fin I.numSingular, (I.coneOrder j : ℚ)) * I.eulerNumber|) :=
  ⟨I.orientableGroup_h_mem_center, fun j k ↦ ⟨I.framingTradeMulEquiv j k⟩,
   fun h ↦ h.orientableGroup_nonempty, seifertRelationMatrix_det I,
   I.natCard_abelianization_orientableGroup⟩
section SeifertWitnesses
/-- Poincaré homology sphere `(g = 0; b = -1; (2, 1), (3, 1), (5, 1))`. -/
@[expose] def poincareHomologySphere : SeifertOrbifoldInvariants :=
  ⟨true, 0, -1, 3, ![2, 3, 5], ![1, 1, 1], fun j ↦ by fin_cases j <;> decide,
    fun j ↦ by fin_cases j <;> exact isCoprime_one_right⟩
/-- Brieskorn sphere `Σ(2, 3, 7)` represented as `(g = 0; b = -2; (2, 1), (3, 2), (7, 6))`. -/
@[expose] def brieskornSphere237 : SeifertOrbifoldInvariants :=
  ⟨true, 0, -2, 3, ![2, 3, 7], ![1, 2, 6], fun j ↦ by fin_cases j <;> decide,
    fun j ↦ by fin_cases j <;> exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide)⟩
/-- Torsion Seifert manifold `(g = 0; b = 0; (2, 1), (3, 1), (6, 1))` (`|H₁| = 36`). -/
@[expose] def seifertTorsion36 : SeifertOrbifoldInvariants :=
  ⟨true, 0, 0, 3, ![2, 3, 6], ![1, 1, 1], fun j ↦ by fin_cases j <;> decide,
    fun j ↦ by fin_cases j <;> exact isCoprime_one_right⟩
/-- Torsion Seifert manifold `(g = 0; b = 0; (2, 1), (3, 1), (5, 1))` (`|H₁| = 31`). -/
@[expose] def seifertTorsion31 : SeifertOrbifoldInvariants :=
  ⟨true, 0, 0, 3, ![2, 3, 5], ![1, 1, 1], fun j ↦ by fin_cases j <;> decide,
    fun j ↦ by fin_cases j <;> exact isCoprime_one_right⟩
/-- Zero-Euler Seifert `(g = 0; b = -1; (2, 1), (3, 1), (6, 1))` (`e = 0`, infinite `H₁`). -/
@[expose] def seifertZeroEulerWitness : SeifertOrbifoldInvariants :=
  ⟨true, 0, -1, 3, ![2, 3, 6], ![1, 1, 1], fun j ↦ by fin_cases j <;> decide,
    fun j ↦ by fin_cases j <;> exact isCoprime_one_right⟩
private lemma s2_three_invariants (I : SeifertOrbifoldInvariants) (hor : I.orientable = true)
    (hg : I.baseGenus = 0) (hr : I.numSingular = 3) (b : ℤ) (α₀ α₁ α₂ : ℕ) (β₀ β₁ β₂ : ℤ)
    (χ e : ℚ) (N : ℕ) (hb : I.obstruction = b)
    (hα : I.coneOrder ⟨0, by omega⟩ = α₀ ∧ I.coneOrder ⟨1, by omega⟩ = α₁ ∧
      I.coneOrder ⟨2, by omega⟩ = α₂) (hβ : I.coneCoeff ⟨0, by omega⟩ = β₀ ∧
      I.coneCoeff ⟨1, by omega⟩ = β₁ ∧ I.coneCoeff ⟨2, by omega⟩ = β₂)
    (hχ : (2 : ℚ) - 3 + ((α₀ : ℚ)⁻¹ + (α₁ : ℚ)⁻¹ + (α₂ : ℚ)⁻¹) = χ)
    (he : -(b : ℚ) - ((β₀ : ℚ) / α₀ + (β₁ : ℚ) / α₁ + (β₂ : ℚ) / α₂) = e) (he0 : e ≠ 0)
    (hN : |((α₀ : ℚ) * α₁ * α₂) * e| = N) : I.orbifoldEuler = χ ∧ I.eulerNumber = e ∧
      Nat.card (Group.Abelianization I.orientableGroup) = N := by
  have hsum (f : Fin I.numSingular → ℚ) : ∑ j, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      f ⟨2, by omega⟩ := by rw [← Equiv.sum_comp (finCongr hr.symm), Fin.sum_univ_three]; rfl
  have hprod : ∏ j : Fin I.numSingular, (I.coneOrder j : ℚ) = (α₀ : ℚ) * α₁ * α₂ := by
    rw [show ∏ j : Fin I.numSingular, (I.coneOrder j : ℚ) = (I.coneOrder ⟨0, by omega⟩ : ℚ) *
      (I.coneOrder ⟨1, by omega⟩ : ℚ) * (I.coneOrder ⟨2, by omega⟩ : ℚ) from by
        rw [← Equiv.prod_comp (finCongr hr.symm), Fin.prod_univ_three]; rfl, hα.1, hα.2.1, hα.2.2]
  have heul : I.eulerNumber = e := by
    rw [I.eulerNumber_def, hsum, hb, hα.1, hα.2.1, hα.2.2, hβ.1, hβ.2.1, hβ.2.2]; exact he
  refine ⟨?_, heul, ?_⟩
  · rw [I.orbifoldEuler_eq_add_sum_inv, I.baseEulerChar_true hor, hg, hsum,
      (by exact_mod_cast hr : (I.numSingular : ℚ) = 3), hα.1, hα.2.1, hα.2.2]; exact hχ
  · exact_mod_cast (show (Nat.card (Group.Abelianization I.orientableGroup) : ℚ) = N from by
      rw [I.natCard_abelianization_orientableGroup hg (heul ▸ he0), heul, hprod]; exact hN)
/-- Invariants `χ^orb = 1/30`, `e = -1/30`, and `|H₁| = 1` for `poincareHomologySphere`. -/
theorem poincareHomologySphere_invariants : poincareHomologySphere.orbifoldEuler = 1 / 30 ∧
    poincareHomologySphere.eulerNumber = -1 / 30 ∧
    Nat.card (Group.Abelianization poincareHomologySphere.orientableGroup) = 1 :=
  s2_three_invariants _ rfl rfl rfl (-1) 2 3 5 1 1 1 (1 / 30) (-1 / 30) 1 rfl
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Invariants `χ^orb = -1/42`, `e = -1/42`, and `|H₁| = 1` for `brieskornSphere237`. -/
theorem brieskornSphere237_invariants : brieskornSphere237.orbifoldEuler = -1 / 42 ∧
    brieskornSphere237.eulerNumber = -1 / 42 ∧
    Nat.card (Group.Abelianization brieskornSphere237.orientableGroup) = 1 :=
  s2_three_invariants _ rfl rfl rfl (-2) 2 3 7 1 2 6 (-1 / 42) (-1 / 42) 1 rfl
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Invariants `χ^orb = 0`, `e = -1`, and `|H₁| = 36` for `seifertTorsion36`. -/
theorem seifertTorsion36_invariants : seifertTorsion36.orbifoldEuler = 0 ∧
    seifertTorsion36.eulerNumber = -1 ∧
    Nat.card (Group.Abelianization seifertTorsion36.orientableGroup) = 36 :=
  s2_three_invariants _ rfl rfl rfl 0 2 3 6 1 1 1 0 (-1) 36 rfl
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Invariants `χ^orb = 1/30`, `e = -31/30`, and `|H₁| = 31` for `seifertTorsion31`. -/
theorem seifertTorsion31_invariants : seifertTorsion31.orbifoldEuler = 1 / 30 ∧
    seifertTorsion31.eulerNumber = -31 / 30 ∧
    Nat.card (Group.Abelianization seifertTorsion31.orientableGroup) = 31 :=
  s2_three_invariants _ rfl rfl rfl 0 2 3 5 1 1 1 (1 / 30) (-31 / 30) 31 rfl
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Verification that `seifertZeroEulerWitness` has `e = 0` and infinite `H₁`. -/
theorem seifertZeroEulerWitness_infinite_H1 : seifertZeroEulerWitness.eulerNumber = 0 ∧
    Infinite (Group.Abelianization seifertZeroEulerWitness.orientableGroup) :=
  have heul : seifertZeroEulerWitness.eulerNumber = 0 := by
    rw [SeifertOrbifoldInvariants.eulerNumber_def]
    change -((-1 : ℤ) : ℚ) - ∑ j : Fin 3, ((![1, 1, 1] : Fin 3 → ℤ) j : ℚ) /
      ((![2, 3, 6] : Fin 3 → ℕ) j : ℚ) = 0; rw [Fin.sum_univ_three]; simp; norm_num
  ⟨heul, seifertZeroEulerWitness.infinite_abelianization_orientableGroup_of_euler_zero heul⟩
end SeifertWitnesses
end SeifertPresentation
/-! ### 3. McMullen's Formal Multivariable Alexander Norm and Fibered-Cone Duality -/
section AlexanderNorm
open scoped Pointwise
section
variable {R L : Type*} [Semiring R] [AddCommGroup L]
/-- **McMullen's multivariable Alexander norm** of `Δ : AddMonoidAlgebra R L` at `φ : L →+ ℝ`. -/
noncomputable def alexanderNorm (Δ : AddMonoidAlgebra R L) (φ : L →+ ℝ) : ℝ :=
  if h : 0 < Δ.coeff.support.card then
    Δ.coeff.support.sup' (Finset.card_pos.mp h) φ - Δ.coeff.support.inf' (Finset.card_pos.mp h) φ
  else 0
theorem alexanderNorm_def (Δ : AddMonoidAlgebra R L) (φ : L →+ ℝ) : alexanderNorm Δ φ =
    if h : 0 < Δ.coeff.support.card then
      Δ.coeff.support.sup' (Finset.card_pos.mp h) φ - Δ.coeff.support.inf' (Finset.card_pos.mp h) φ
    else 0 := (rfl)
private lemma alexanderNorm_of_nonempty {Δ : AddMonoidAlgebra R L}
    (h : Δ.coeff.support.Nonempty) (φ : L →+ ℝ) :
    alexanderNorm Δ φ = Δ.coeff.support.sup' h φ - Δ.coeff.support.inf' h φ := by
  rw [alexanderNorm_def]; split_ifs with h0 <;> [rfl; exact absurd (Finset.card_pos.mpr h) h0]
private lemma alexanderNorm_of_not_nonempty {Δ : AddMonoidAlgebra R L}
    (h : ¬ Δ.coeff.support.Nonempty) (φ : L →+ ℝ) : alexanderNorm Δ φ = 0 := by
  rw [alexanderNorm_def, dite_eq_right_iff.mpr fun h0 ↦ absurd (Finset.card_pos.mp h0) h]
@[simp] theorem alexanderNorm_zero_poly (φ : L →+ ℝ) :
    alexanderNorm (0 : AddMonoidAlgebra R L) φ = 0 := by simp [alexanderNorm_def]
@[simp] theorem alexanderNorm_zero_hom (Δ : AddMonoidAlgebra R L) :
    alexanderNorm Δ (0 : L →+ ℝ) = 0 := by
  by_cases h : Δ.coeff.support.Nonempty
  · rw [alexanderNorm_of_nonempty h]; simp [Finset.sup'_const, Finset.inf'_const]
  · exact alexanderNorm_of_not_nonempty h _
theorem alexanderNorm_nonneg (Δ : AddMonoidAlgebra R L) (φ : L →+ ℝ) : 0 ≤ alexanderNorm Δ φ := by
  by_cases h : Δ.coeff.support.Nonempty
  · obtain ⟨g, hg⟩ := h; rw [alexanderNorm_of_nonempty ⟨g, hg⟩]
    linarith [Finset.inf'_le (f := φ) hg, Finset.le_sup' (f := φ) hg]
  · rw [alexanderNorm_of_not_nonempty h]
theorem support_nonempty_of_ne_zero {Δ : AddMonoidAlgebra R L} (hΔ : Δ ≠ 0) :
    Δ.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_inj.ne.mpr hΔ)
/-- Product-support `sup'` formulation of `alexanderNorm` for nonzero polynomials. -/
theorem alexanderNorm_eq_sup'_product {Δ : AddMonoidAlgebra R L} (hΔ : Δ ≠ 0) (φ : L →+ ℝ) :
    alexanderNorm Δ φ = (Δ.coeff.support ×ˢ Δ.coeff.support).sup'
      ((support_nonempty_of_ne_zero hΔ).product (support_nonempty_of_ne_zero hΔ))
      (fun p ↦ φ (p.1 - p.2)) := by
  classical
  have hs := support_nonempty_of_ne_zero hΔ; rw [alexanderNorm_of_nonempty hs]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun p hp ↦ ?_)
  · obtain ⟨g₀, hg₀, hsup⟩ := Finset.exists_mem_eq_sup' hs φ
    obtain ⟨h₀, hh₀, hinf⟩ := Finset.exists_mem_eq_inf' hs φ; rw [hsup, hinf, ← map_sub]
    exact Finset.le_sup' (fun p : L × L ↦ φ (p.1 - p.2)) (Finset.mk_mem_product hg₀ hh₀)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; rw [map_sub]
    exact sub_le_sub (Finset.le_sup' φ hp1) (Finset.inf'_le φ hp2)
private lemma bddAbove_ciSup_mem {α : Type*} (s : Finset α) (f : α → ℝ) :
    BddAbove (Set.range fun x ↦ ⨆ (_ : x ∈ s), f x) :=
  (Set.Finite.bddAbove ((s.finite_toSet.image f).insert 0)).mono <| by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ s <;> [exact Or.inr ⟨x, hx, by simp [hx]⟩; exact Or.inl (by simp [hx])]
/-- Iterated real supremum identity `alexanderNorm Δ φ = ⨆ g ∈ supp Δ, ⨆ h ∈ supp Δ, φ (g - h)`. -/
theorem alexanderNorm_eq_iSup (Δ : AddMonoidAlgebra R L) (φ : L →+ ℝ) :
    alexanderNorm Δ φ = ⨆ g ∈ Δ.coeff.support, ⨆ h ∈ Δ.coeff.support, φ (g - h) := by
  classical
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  · have hnn := alexanderNorm_nonneg Δ φ; rw [alexanderNorm_eq_sup'_product hΔ φ] at hnn ⊢
    refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) (ciSup_le fun g ↦ ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact le_ciSup_of_le (bddAbove_ciSup_mem _ _) p.1 (by
        rw [ciSup_pos hp1]
        exact le_ciSup_of_le (bddAbove_ciSup_mem _ _) p.2 (by rw [ciSup_pos hp2]))
    · by_cases hg : g ∈ Δ.coeff.support
      · rw [ciSup_pos hg]; refine ciSup_le fun h ↦ ?_; by_cases hh : h ∈ Δ.coeff.support
        · rw [ciSup_pos hh]; exact Finset.le_sup' (fun p : L × L ↦ φ (p.1 - p.2))
            (Finset.mk_mem_product hg hh)
        · simpa only [ciSup_neg hh, Real.sSup_empty] using hnn
      · simpa only [ciSup_neg hg, Real.sSup_empty] using hnn
theorem sub_apply_le_alexanderNorm {Δ : AddMonoidAlgebra R L} {g h : L}
    (hg : g ∈ Δ.coeff.support) (hh : h ∈ Δ.coeff.support) (φ : L →+ ℝ) :
    φ (g - h) ≤ alexanderNorm Δ φ := by
  rw [alexanderNorm_of_nonempty ⟨g, hg⟩, map_sub]
  exact sub_le_sub (Finset.le_sup' φ hg) (Finset.inf'_le φ hh)
/-- Support-difference lower bound `|φ (g - h)| ≤ alexanderNorm Δ φ`. -/
theorem abs_map_sub_le_alexanderNorm {Δ : AddMonoidAlgebra R L} {g h : L}
    (hg : g ∈ Δ.coeff.support) (hh : h ∈ Δ.coeff.support) (φ : L →+ ℝ) :
    |φ (g - h)| ≤ alexanderNorm Δ φ := abs_le.mpr ⟨by
  have hs := sub_apply_le_alexanderNorm hh hg φ; rw [← neg_sub g h, map_neg] at hs; linarith,
  sub_apply_le_alexanderNorm hg hh φ⟩
private lemma sup'_neg_eq_neg_inf' {s : Finset L} (hs : s.Nonempty) (φ : L →+ ℝ) :
    s.sup' hs (-φ) = -(s.inf' hs φ) :=
  le_antisymm (Finset.sup'_le _ _ fun _ hg ↦ neg_le_neg (Finset.inf'_le φ hg))
    (neg_le.mp (Finset.le_inf' _ _ fun _ hg ↦ neg_le.mp (Finset.le_sup' (-φ) hg)))
@[simp] theorem alexanderNorm_neg_hom (Δ : AddMonoidAlgebra R L) (φ : L →+ ℝ) :
    alexanderNorm Δ (-φ) = alexanderNorm Δ φ := by
  by_cases h : Δ.coeff.support.Nonempty
  · rw [alexanderNorm_of_nonempty h, alexanderNorm_of_nonempty h, sup'_neg_eq_neg_inf' h φ]
    have h2 := sup'_neg_eq_neg_inf' h (-φ); rw [neg_neg] at h2; linarith
  · rw [alexanderNorm_of_not_nonempty h, alexanderNorm_of_not_nonempty h]
end
@[simp] theorem alexanderNorm_neg_poly {R L : Type*} [Ring R] [AddCommGroup L]
    (Δ : AddMonoidAlgebra R L) (φ : L →+ ℝ) : alexanderNorm (-Δ) φ = alexanderNorm Δ φ := by
  rw [alexanderNorm_def, alexanderNorm_def]
  simp_rw [show (-Δ).coeff.support = Δ.coeff.support by ext g; simp]
section
variable {R L : Type*} [Semiring R] [AddCommGroup L]
/-- Homogeneity of `alexanderNorm`: `alexanderNorm Δ (c • φ) = |c| * alexanderNorm Δ φ`. -/
theorem alexanderNorm_smul_hom (Δ : AddMonoidAlgebra R L) (c : ℝ) (φ : L →+ ℝ) :
    alexanderNorm Δ (c • φ) = |c| * alexanderNorm Δ φ := by
  let s := Δ.coeff.support
  have hpos {a : ℝ} (ha : 0 < a) (ψ : L →+ ℝ) :
      alexanderNorm Δ (a • ψ) = a * alexanderNorm Δ ψ := by
    by_cases h : s.Nonempty
    · obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_mem_eq_sup' h ψ
      obtain ⟨g₁, hg₁, hmin⟩ := Finset.exists_mem_eq_inf' h ψ
      have hsup : s.sup' h (a • ψ) = a * s.sup' h ψ := le_antisymm
        (Finset.sup'_le _ _ fun g hg ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' ψ hg) ha.le)
        (by rw [hmax, ← smul_eq_mul, ← AddMonoidHom.smul_apply]; exact Finset.le_sup' _ hg₀)
      have hinf : s.inf' h (a • ψ) = a * s.inf' h ψ := le_antisymm
        (by rw [hmin, ← smul_eq_mul, ← AddMonoidHom.smul_apply]; exact Finset.inf'_le _ hg₁)
        (Finset.le_inf' _ _ fun g hg ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le ψ hg) ha.le)
      rw [alexanderNorm_of_nonempty h, alexanderNorm_of_nonempty h, show s.sup' h (a • ψ) -
        s.inf' h (a • ψ) = a * (s.sup' h ψ - s.inf' h ψ) by rw [hsup, hinf, mul_sub]]
    · rw [alexanderNorm_of_not_nonempty h, alexanderNorm_of_not_nonempty h, mul_zero]
  rcases lt_trichotomy c 0 with hc | rfl | hc <;> [
    (rw [show c • φ = (-c) • (-φ) by ext g; simp, abs_of_neg hc, hpos (neg_pos.mpr hc),
      alexanderNorm_neg_hom]); simp; rw [abs_of_pos hc, hpos hc] ]
/-- Subadditivity of `alexanderNorm` in the functional argument `φ`. -/
theorem alexanderNorm_add_hom_le (Δ : AddMonoidAlgebra R L) (φ₁ φ₂ : L →+ ℝ) :
    alexanderNorm Δ (φ₁ + φ₂) ≤ alexanderNorm Δ φ₁ + alexanderNorm Δ φ₂ := by
  by_cases h : Δ.coeff.support.Nonempty
  · rw [alexanderNorm_of_nonempty h, alexanderNorm_of_nonempty h, alexanderNorm_of_nonempty h]
    linarith [Finset.sup'_le h ⇑(φ₁ + φ₂) (a := Δ.coeff.support.sup' h φ₁ +
        Δ.coeff.support.sup' h φ₂) fun g hg ↦ add_le_add (Finset.le_sup' φ₁ hg)
        (Finset.le_sup' φ₂ hg), Finset.le_inf' h ⇑(φ₁ + φ₂) (a := Δ.coeff.support.inf' h φ₁ +
        Δ.coeff.support.inf' h φ₂) fun g hg ↦ add_le_add (Finset.inf'_le φ₁ hg)
        (Finset.inf'_le φ₂ hg)]
  · simp [alexanderNorm_of_not_nonempty h]
private lemma alexanderNorm_eq_of_map_support {L' : Type*} [AddCommGroup L']
    (Δ' : AddMonoidAlgebra R L') (Δ : AddMonoidAlgebra R L) (e : L ↪ L')
    (hsupp : Δ'.coeff.support = Δ.coeff.support.map e) (c : ℝ) (φ' : L' →+ ℝ) (φ : L →+ ℝ)
    (heq : ∀ g, φ' (e g) = c + φ g) : alexanderNorm Δ' φ' = alexanderNorm Δ φ := by
  by_cases h : Δ.coeff.support.Nonempty
  · have h' : Δ'.coeff.support.Nonempty :=
      ⟨e h.choose, hsupp ▸ Finset.mem_map_of_mem e h.choose_spec⟩
    obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_mem_eq_sup' h φ
    obtain ⟨y₁, hy₁, hmin⟩ := Finset.exists_mem_eq_inf' h φ
    have hm {x} (hx : x ∈ Δ'.coeff.support) := Finset.mem_map.mp (hsupp ▸ hx)
    have hsup : Δ'.coeff.support.sup' h' φ' = c + Δ.coeff.support.sup' h φ := le_antisymm
      (Finset.sup'_le _ _ fun _ hx ↦ by
        obtain ⟨y, hy, rfl⟩ := hm hx; rw [heq]; linarith [Finset.le_sup' φ hy])
      (by rw [hmax, ← heq]; exact Finset.le_sup' φ' (hsupp ▸ Finset.mem_map_of_mem e hy₀))
    have hinf : Δ'.coeff.support.inf' h' φ' = c + Δ.coeff.support.inf' h φ := le_antisymm
      (by rw [hmin, ← heq]; exact Finset.inf'_le φ' (hsupp ▸ Finset.mem_map_of_mem e hy₁))
      (Finset.le_inf' _ _ fun _ hx ↦ by
        obtain ⟨y, hy, rfl⟩ := hm hx; rw [heq]; linarith [Finset.inf'_le φ hy])
    rw [alexanderNorm_of_nonempty h', alexanderNorm_of_nonempty h, hsup, hinf]; ring
  · have h' : ¬ Δ'.coeff.support.Nonempty := fun ⟨_, hx⟩ ↦
      let ⟨y, hy, _⟩ := Finset.mem_map.mp (hsupp ▸ hx); h ⟨y, hy⟩
    exact (alexanderNorm_of_not_nonempty h' φ').trans (alexanderNorm_of_not_nonempty h φ).symm
/-- Invariance of `alexanderNorm` under multiplication by a non-zero-divisor monomial `r t^g`. -/
theorem alexanderNorm_single_mul (Δ : AddMonoidAlgebra R L) (g : L) {r : R}
    (hr : ∀ y, r * y = 0 ↔ y = 0) (φ : L →+ ℝ) :
    alexanderNorm (AddMonoidAlgebra.single g r * Δ) φ = alexanderNorm Δ φ :=
  alexanderNorm_eq_of_map_support _ Δ (addLeftEmbedding g)
    (AddMonoidAlgebra.support_coeff_single_mul Δ r hr g) (φ g) φ φ (map_add φ g)
/-- Functoriality of `alexanderNorm` under additive lattice equivalences `L ≃+ L'`. -/
theorem alexanderNorm_domCongr {L' : Type*} [AddCommGroup L'] (e : L ≃+ L')
    (Δ : AddMonoidAlgebra R L) (φ : L' →+ ℝ) :
    alexanderNorm (AddMonoidAlgebra.domCongr ℕ R e Δ) φ =
      alexanderNorm Δ (φ.comp e.toAddMonoidHom) := alexanderNorm_eq_of_map_support _ Δ
  e.toEquiv.toEmbedding (by rw [AddMonoidAlgebra.domCongr_support]; rfl) 0 φ
  (φ.comp e.toAddMonoidHom) fun _ ↦ (zero_add _).symm
/-- Lattice-level Alexander norm on `L →+ ℤ`. -/
noncomputable def alexanderIntNorm (Δ : AddMonoidAlgebra R L) (ψ : L →+ ℤ) : ℝ :=
  alexanderNorm Δ ((Int.castAddHom ℝ).comp ψ)
theorem alexanderIntNorm_def (Δ : AddMonoidAlgebra R L) (ψ : L →+ ℤ) :
    alexanderIntNorm Δ ψ = alexanderNorm Δ ((Int.castAddHom ℝ).comp ψ) := (rfl)
/-- `alexanderIntNorm Δ` satisfies `IsLatticeSeminorm` on `L →+ ℤ`. -/
theorem isLatticeSeminorm_alexanderIntNorm (Δ : AddMonoidAlgebra R L) :
    PaperLib.IsLatticeSeminorm (alexanderIntNorm Δ) where
  map_zsmul k ψ := by rw [alexanderIntNorm_def, alexanderIntNorm_def, show (Int.castAddHom ℝ).comp
    (k • ψ) = (k : ℝ) • ((Int.castAddHom ℝ).comp ψ) by ext g; simp, alexanderNorm_smul_hom]
  add_le ψ₁ ψ₂ := by rw [alexanderIntNorm_def, alexanderIntNorm_def, alexanderIntNorm_def,
    show (Int.castAddHom ℝ).comp (ψ₁ + ψ₂) = (Int.castAddHom ℝ).comp ψ₁ +
      (Int.castAddHom ℝ).comp ψ₂ by ext g; simp]; exact alexanderNorm_add_hom_le Δ _ _
/-- Real `Seminorm ℝ (V →ₗ[ℝ] ℝ)` pulled back from `alexanderNorm Δ` along `j : L →+ V`. -/
noncomputable def alexanderSeminorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δ : AddMonoidAlgebra R L) (j : L →+ V) : Seminorm ℝ (V →ₗ[ℝ] ℝ) :=
  Seminorm.of (fun α ↦ alexanderNorm Δ (α.toAddMonoidHom.comp j))
    (fun α₁ α₂ ↦ by rw [show (α₁ + α₂).toAddMonoidHom.comp j = α₁.toAddMonoidHom.comp j +
      α₂.toAddMonoidHom.comp j by ext g; simp]; exact alexanderNorm_add_hom_le Δ _ _)
    (fun c α ↦ by rw [show (c • α).toAddMonoidHom.comp j = c • (α.toAddMonoidHom.comp j) by
      ext g; simp, alexanderNorm_smul_hom, Real.norm_eq_abs])
theorem alexanderSeminorm_def {V : Type*} [AddCommGroup V] [Module ℝ V] (Δ : AddMonoidAlgebra R L)
    (j : L →+ V) : ⇑(alexanderSeminorm Δ j) =
      fun α ↦ alexanderNorm Δ (α.toAddMonoidHom.comp j) := (rfl)
@[simp] theorem alexanderSeminorm_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δ : AddMonoidAlgebra R L) (j : L →+ V) (α : V →ₗ[ℝ] ℝ) :
    alexanderSeminorm Δ j α = alexanderNorm Δ (α.toAddMonoidHom.comp j) := (rfl)
/-- Convexity of the real Alexander seminorm on `V →ₗ[ℝ] ℝ`. -/
theorem convexOn_alexanderSeminorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Δ : AddMonoidAlgebra R L) (j : L →+ V) :
    ConvexOn ℝ Set.univ (alexanderSeminorm Δ j) := (alexanderSeminorm Δ j).convexOn
/-- Subadditivity of `alexanderNorm` under Laurent polynomial multiplication. -/
theorem alexanderNorm_mul_le (Δ₁ Δ₂ : AddMonoidAlgebra R L) (φ : L →+ ℝ) :
    alexanderNorm (Δ₁ * Δ₂) φ ≤ alexanderNorm Δ₁ φ + alexanderNorm Δ₂ φ := by
  classical
  by_cases h12 : Δ₁ * Δ₂ = 0
  · rw [h12, alexanderNorm_zero_poly]
    exact add_nonneg (alexanderNorm_nonneg Δ₁ φ) (alexanderNorm_nonneg Δ₂ φ)
  · have hs1 := support_nonempty_of_ne_zero (Δ := Δ₁) fun h ↦ h12 (by rw [h, zero_mul])
    have hs2 := support_nonempty_of_ne_zero (Δ := Δ₂) fun h ↦ h12 (by rw [h, mul_zero])
    have hs12 := support_nonempty_of_ne_zero h12
    have hsub := AddMonoidAlgebra.support_coeff_mul_subset Δ₁ Δ₂
    rw [alexanderNorm_of_nonempty hs12, alexanderNorm_of_nonempty hs1,
      alexanderNorm_of_nonempty hs2]
    linarith [Finset.sup'_le hs12 φ (a := Δ₁.coeff.support.sup' hs1 φ +
        Δ₂.coeff.support.sup' hs2 φ) (fun g hg ↦ by
          obtain ⟨_, ha, _, hb, e⟩ := Finset.mem_add.mp (hsub hg)
          rw [← e, map_add]; exact add_le_add (Finset.le_sup' φ ha) (Finset.le_sup' φ hb)),
      Finset.le_inf' hs12 φ (a := Δ₁.coeff.support.inf' hs1 φ +
        Δ₂.coeff.support.inf' hs2 φ) (fun g hg ↦ by
          obtain ⟨_, ha, _, hb, e⟩ := Finset.mem_add.mp (hsub hg)
          rw [← e, map_add]; exact add_le_add (Finset.inf'_le φ ha) (Finset.inf'_le φ hb))]
end
private lemma sup'_mul_eq_of_lex {ι R : Type*} [Finite ι] [LinearOrder ι] [Semiring R]
    [NoZeroDivisors R] {Δ₁ Δ₂ : AddMonoidAlgebra R (ι → ℤ)} (h1 : Δ₁ ≠ 0) (h2 : Δ₂ ≠ 0)
    (φ : (ι → ℤ) →+ ℝ) : ∃ (hs1 : Δ₁.coeff.support.Nonempty) (hs2 : Δ₂.coeff.support.Nonempty)
      (hs12 : (Δ₁ * Δ₂).coeff.support.Nonempty), (Δ₁ * Δ₂).coeff.support.sup' hs12 φ =
        Δ₁.coeff.support.sup' hs1 φ + Δ₂.coeff.support.sup' hs2 φ := by
  classical
  have hs1 := support_nonempty_of_ne_zero h1; have hs2 := support_nonempty_of_ne_zero h2
  let M1 := Δ₁.coeff.support.sup' hs1 φ; let M2 := Δ₂.coeff.support.sup' hs2 φ
  let S₁ := Δ₁.coeff.support.filter (φ · = M1); let S₂ := Δ₂.coeff.support.filter (φ · = M2)
  have hS₁ : S₁.Nonempty := let ⟨g, hg, hm⟩ := Finset.exists_mem_eq_sup' hs1 φ
    ⟨g, Finset.mem_filter.mpr ⟨hg, hm.symm⟩⟩
  have hS₂ : S₂.Nonempty := let ⟨g, hg, hm⟩ := Finset.exists_mem_eq_sup' hs2 φ
    ⟨g, Finset.mem_filter.mpr ⟨hg, hm.symm⟩⟩
  obtain ⟨g1, hg1, hlex1⟩ := Finset.exists_mem_eq_sup' hS₁ toLex
  obtain ⟨g2, hg2, hlex2⟩ := Finset.exists_mem_eq_sup' hS₂ toLex
  obtain ⟨hg1_s, hφ1⟩ := Finset.mem_filter.mp hg1; obtain ⟨hg2_s, hφ2⟩ := Finset.mem_filter.mp hg2
  have hcoeff : (Δ₁ * Δ₂).coeff (g1 + g2) = Δ₁.coeff g1 * Δ₂.coeff g2 := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single g1, Finsupp.sum,
      Finset.sum_eq_single g2 (fun b _ hne ↦ ite_eq_right_iff.mpr fun e ↦
        absurd (add_left_cancel e) hne) (fun h ↦ absurd hg2_s h)]
    · simp
    · intro a ha hne; rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
      have hφ_sum : φ a + φ b = M1 + M2 := by rw [← map_add, heq, map_add, hφ1, hφ2]
      have ha_le := Finset.le_sup' φ ha; have hb_le := Finset.le_sup' φ hb
      have ha_lex : toLex a < toLex g1 := (hlex1 ▸ Finset.le_sup' toLex (show a ∈ S₁ from
        Finset.mem_filter.mpr ⟨ha, by linarith⟩)).lt_of_ne fun h ↦ hne (toLex.injective h)
      have hb_lex : toLex b ≤ toLex g2 :=
        hlex2 ▸ Finset.le_sup' toLex (show b ∈ S₂ from Finset.mem_filter.mpr ⟨hb, by linarith⟩)
      exact absurd (congrArg toLex heq) (add_lt_add_of_lt_of_le ha_lex hb_lex).ne
    · exact fun h ↦ absurd hg1_s h
  have hg12 : g1 + g2 ∈ (Δ₁ * Δ₂).coeff.support := Finsupp.mem_support_iff.mpr
    (hcoeff ▸ mul_ne_zero (Finsupp.mem_support_iff.mp hg1_s) (Finsupp.mem_support_iff.mp hg2_s))
  refine ⟨hs1, hs2, ⟨g1 + g2, hg12⟩, le_antisymm (Finset.sup'_le _ _ fun g hg ↦ by
    obtain ⟨_, ha, _, hb, hab⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset
      Δ₁ Δ₂ hg); rw [← hab, map_add]; exact add_le_add (Finset.le_sup' φ ha) (Finset.le_sup' φ hb))
    (by dsimp only [M1, M2] at hφ1 hφ2; rw [← hφ1, ← hφ2, ← map_add]
        exact Finset.le_sup' φ hg12)⟩
/-- **Exact product additivity on free lattices over integral domains**. -/
theorem alexanderNorm_mul_eq {ι R : Type*} [Finite ι] [LinearOrder ι] [Semiring R]
    [NoZeroDivisors R] {Δ₁ Δ₂ : AddMonoidAlgebra R (ι → ℤ)} (h1 : Δ₁ ≠ 0) (h2 : Δ₂ ≠ 0)
    (φ : (ι → ℤ) →+ ℝ) : alexanderNorm (Δ₁ * Δ₂) φ = alexanderNorm Δ₁ φ + alexanderNorm Δ₂ φ := by
  obtain ⟨hs1, hs2, hs12, hsup⟩ := sup'_mul_eq_of_lex h1 h2 φ
  obtain ⟨hs1', hs2', hs12', hsup_neg⟩ := sup'_mul_eq_of_lex h1 h2 (-φ)
  have hni {s : Finset (ι → ℤ)} (hs hs') : s.inf' hs φ = -(s.sup' hs' (-φ)) := by
    linarith [sup'_neg_eq_neg_inf' hs' φ]
  rw [alexanderNorm_of_nonempty hs12, alexanderNorm_of_nonempty hs1,
    alexanderNorm_of_nonempty hs2, hsup, hni hs1 hs1', hni hs2 hs2', hni hs12 hs12', hsup_neg]; ring
/-- Product additivity transported along an additive equivalence `L ≃+ (ι → ℤ)`. -/
theorem alexanderNorm_mul_eq_of_addEquiv {ι R L : Type*} [Finite ι] [LinearOrder ι]
    [Semiring R] [NoZeroDivisors R] [AddCommGroup L] (e : L ≃+ (ι → ℤ))
    {Δ₁ Δ₂ : AddMonoidAlgebra R L} (h1 : Δ₁ ≠ 0) (h2 : Δ₂ ≠ 0) (φ : L →+ ℝ) :
    alexanderNorm (Δ₁ * Δ₂) φ = alexanderNorm Δ₁ φ + alexanderNorm Δ₂ φ := by
  let E := AddMonoidAlgebra.domCongr ℕ R e; let ψ : (ι → ℤ) →+ ℝ := φ.comp e.symm.toAddMonoidHom
  have hm := alexanderNorm_mul_eq (fun h : E Δ₁ = 0 ↦ h1 (E.injective (h.trans (map_zero E).symm)))
    (fun h : E Δ₂ = 0 ↦ h2 (E.injective (h.trans (map_zero E).symm))) ψ
  rw [← map_mul E Δ₁ Δ₂, alexanderNorm_domCongr, alexanderNorm_domCongr, alexanderNorm_domCongr,
    show ψ.comp e.toAddMonoidHom = φ by ext x; simp [ψ]] at hm; exact hm
section
variable {R L : Type*} [Semiring R] [AddCommGroup L]
/-- Laurent symmetry with explicit symmetry center `c : L` and unit `u : Rˣ`. -/
def IsSymmetricWithCenter (Δ : AddMonoidAlgebra R L) (c : L) (u : Rˣ) : Prop :=
  ∀ g : L, Δ.coeff (c - g) = (u : R) * Δ.coeff g
theorem isSymmetricWithCenter_def (Δ : AddMonoidAlgebra R L) (c : L) (u : Rˣ) :
    IsSymmetricWithCenter Δ c u = (∀ g : L, Δ.coeff (c - g) = (u : R) * Δ.coeff g) := (rfl)
/-- Laurent symmetry predicate: `∃ c u, ∀ g, Δ.coeff (c - g) = u * Δ.coeff g`. -/
def IsSymmetricLaurentPoly (Δ : AddMonoidAlgebra R L) : Prop :=
  ∃ (c : L) (u : Rˣ), IsSymmetricWithCenter Δ c u
theorem isSymmetricLaurentPoly_def (Δ : AddMonoidAlgebra R L) :
    IsSymmetricLaurentPoly Δ = ∃ (c : L) (u : Rˣ), IsSymmetricWithCenter Δ c u := (rfl)
theorem IsSymmetricWithCenter.isSymmetricLaurentPoly {Δ : AddMonoidAlgebra R L} {c : L}
    {u : Rˣ} (hc : IsSymmetricWithCenter Δ c u) : IsSymmetricLaurentPoly Δ := ⟨c, u, hc⟩
theorem IsSymmetricWithCenter.sub_mem_support_iff {Δ : AddMonoidAlgebra R L} {c : L} {u : Rˣ}
    (hc : IsSymmetricWithCenter Δ c u) (g : L) : c - g ∈ Δ.coeff.support ↔ g ∈ Δ.coeff.support := by
  simp only [Finsupp.mem_support_iff, hc g]
  exact ⟨fun h h0 ↦ h (by rw [h0, mul_zero]), fun h hu ↦ h (u.mul_right_eq_zero.mp hu)⟩
end
/-- Product of two symmetric Laurent polynomials is symmetric with added centers and multiplied
units. -/
theorem IsSymmetricWithCenter.mul {R L : Type*} [CommSemiring R] [AddCommGroup L]
    {Δ₁ Δ₂ : AddMonoidAlgebra R L} {c₁ c₂ : L} {u₁ u₂ : Rˣ}
    (hc₁ : IsSymmetricWithCenter Δ₁ c₁ u₁) (hc₂ : IsSymmetricWithCenter Δ₂ c₂ u₂) :
    IsSymmetricWithCenter (Δ₁ * Δ₂) (c₁ + c₂) (u₁ * u₂) := by
  classical
  intro g
  have reindex {S : Finset L} {c : L} (hS : ∀ x, c - x ∈ S ↔ x ∈ S) (F : L → R) :
      ∑ x ∈ S, F x = ∑ x ∈ S, F (c - x) := Finset.sum_bij (fun x _ ↦ c - x)
    (fun x hx ↦ (hS x).mpr hx) (fun _ _ _ _ h ↦ sub_right_inj.mp h)
    (fun x hx ↦ ⟨c - x, (hS x).mpr hx, sub_sub_cancel c x⟩) fun _ _ ↦ by rw [sub_sub_cancel]
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, AddMonoidAlgebra.coeff_mul, Finsupp.sum,
    Units.val_mul, Finset.mul_sum, reindex hc₁.sub_mem_support_iff]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum, reindex hc₂.sub_mem_support_iff]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hc : (c₁ - a + (c₂ - b) = c₁ + c₂ - g) ↔ (a + b = g) :=
    ⟨fun h ↦ sub_right_inj.mp (by rw [← h]; abel), fun h ↦ by rw [← h]; abel⟩
  by_cases h2 : a + b = g <;> [ (simp [hc.mpr h2, h2, hc₁ a, hc₂ b]; ring); simp [mt hc.mp h2, h2] ]
section
variable {R L : Type*} [Semiring R] [AddCommGroup L]
theorem sup'_add_inf'_eq_of_isSymmetricWithCenter {Δ : AddMonoidAlgebra R L} {c : L} {u : Rˣ}
    (hc : IsSymmetricWithCenter Δ c u) (hs : Δ.coeff.support.Nonempty) (φ : L →+ ℝ) :
    Δ.coeff.support.sup' hs φ + Δ.coeff.support.inf' hs φ = φ c := by
  obtain ⟨h₀, hh₀, hmin⟩ := Finset.exists_mem_eq_inf' hs φ
  have h1 := Finset.le_sup' φ ((hc.sub_mem_support_iff h₀).mpr hh₀); rw [map_sub] at h1
  have h2 := Finset.sup'_le hs φ (a := φ c - Δ.coeff.support.inf' hs φ) fun g hg ↦ by
    have h := Finset.inf'_le φ ((hc.sub_mem_support_iff g).mpr hg); rw [map_sub] at h; linarith
  linarith
/-- Open normal cone of a Newton-polytope vertex `g₀`. -/
def newtonVertexCone (Δ : AddMonoidAlgebra R L) (g₀ : L) : Set (L →+ ℝ) :=
  {φ | ∀ g ∈ Δ.coeff.support, g ≠ g₀ → φ g < φ g₀}
theorem newtonVertexCone_def (Δ : AddMonoidAlgebra R L) (g₀ : L) :
    newtonVertexCone Δ g₀ = {φ | ∀ g ∈ Δ.coeff.support, g ≠ g₀ → φ g < φ g₀} := (rfl)
@[simp] theorem mem_newtonVertexCone_iff {Δ : AddMonoidAlgebra R L} {g₀ : L} {φ : L →+ ℝ} :
    φ ∈ newtonVertexCone Δ g₀ ↔ ∀ g ∈ Δ.coeff.support, g ≠ g₀ → φ g < φ g₀ := Iff.rfl
theorem convex_newtonVertexCone (Δ : AddMonoidAlgebra R L) (g₀ : L) :
    Convex ℝ (newtonVertexCone Δ g₀) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb _ g hg hne
  simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hφ₂ g hg hne
  · linarith [mul_lt_mul_of_pos_left (hφ₁ g hg hne) ha_pos,
      mul_le_mul_of_nonneg_left (hφ₂ g hg hne).le hb]
theorem smul_mem_newtonVertexCone {Δ : AddMonoidAlgebra R L} {g₀ : L} {a : ℝ} (ha : 0 < a)
    {φ : L →+ ℝ} (hφ : φ ∈ newtonVertexCone Δ g₀) : a • φ ∈ newtonVertexCone Δ g₀ :=
  fun g hg hne ↦ by simpa [smul_eq_mul] using mul_lt_mul_of_pos_left (hφ g hg hne) ha
theorem add_mem_newtonVertexCone {Δ : AddMonoidAlgebra R L} {g₀ : L} {φ₁ φ₂ : L →+ ℝ}
    (h₁ : φ₁ ∈ newtonVertexCone Δ g₀) (h₂ : φ₂ ∈ newtonVertexCone Δ g₀) :
    φ₁ + φ₂ ∈ newtonVertexCone Δ g₀ :=
  fun g hg hne ↦ by simpa using add_lt_add (h₁ g hg hne) (h₂ g hg hne)
/-- **Fibered-cone duality**: on `newtonVertexCone Δ g₀` for symmetric `Δ` with symmetry
center `c` and `g₀ ∈ Δ.coeff.support`, `alexanderNorm Δ φ = φ (2 • g₀ - c)` is linear. -/
theorem alexanderNorm_eq_on_newtonVertexCone {Δ : AddMonoidAlgebra R L} {g₀ c : L} {u : Rˣ}
    (hc : IsSymmetricWithCenter Δ c u) (hg₀ : g₀ ∈ Δ.coeff.support) {φ : L →+ ℝ}
    (hφ : φ ∈ newtonVertexCone Δ g₀) : alexanderNorm Δ φ = φ (2 • g₀ - c) := by
  have hs : Δ.coeff.support.Nonempty := ⟨g₀, hg₀⟩
  have hsup : Δ.coeff.support.sup' hs φ = φ g₀ := le_antisymm (Finset.sup'_le _ _ fun g hg ↦ by
    by_cases hne : g = g₀ <;> [ (subst hne; exact le_rfl); exact (hφ g hg hne).le ])
    (Finset.le_sup' φ hg₀)
  have hsum := sup'_add_inf'_eq_of_isSymmetricWithCenter hc hs φ
  rw [alexanderNorm_of_nonempty hs, hsup, map_sub, map_nsmul, nsmul_eq_mul]; norm_num at hsum ⊢
  linarith
end
/-- **McMullen's multivariable Alexander norm theorem**. -/
theorem alexanderNorm_symmetricPoly_lowerBound_seminorm {R L : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup L] (Δ : AddMonoidAlgebra R L) :
    (∀ φ : L →+ ℝ, 0 ≤ alexanderNorm Δ φ ∧ alexanderNorm Δ (-φ) = alexanderNorm Δ φ) ∧
    (∀ (c : ℝ) (φ : L →+ ℝ), alexanderNorm Δ (c • φ) = |c| * alexanderNorm Δ φ) ∧
    (∀ φ₁ φ₂ : L →+ ℝ, alexanderNorm Δ (φ₁ + φ₂) ≤ alexanderNorm Δ φ₁ + alexanderNorm Δ φ₂) ∧
    PaperLib.IsLatticeSeminorm (alexanderIntNorm Δ) ∧
    (∀ {g h : L}, g ∈ Δ.coeff.support → h ∈ Δ.coeff.support → ∀ φ : L →+ ℝ,
      |φ (g - h)| ≤ alexanderNorm Δ φ) ∧
    (∀ (g : L) (u : Rˣ) (φ : L →+ ℝ),
      alexanderNorm (AddMonoidAlgebra.single g (u : R) * Δ) φ = alexanderNorm Δ φ) ∧
    (∀ (Δ₂ : AddMonoidAlgebra R L) (φ : L →+ ℝ),
      alexanderNorm (Δ * Δ₂) φ ≤ alexanderNorm Δ φ + alexanderNorm Δ₂ φ) ∧
    (∀ {ι : Type*} [Finite ι] [LinearOrder ι], (L ≃+ (ι → ℤ)) →
      ∀ (Δ₂ : AddMonoidAlgebra R L) (φ : L →+ ℝ), Δ ≠ 0 → Δ₂ ≠ 0 →
      alexanderNorm (Δ * Δ₂) φ = alexanderNorm Δ φ + alexanderNorm Δ₂ φ) ∧
    (∀ (g₀ c : L) (u : Rˣ), IsSymmetricWithCenter Δ c u → g₀ ∈ Δ.coeff.support →
      ∀ φ ∈ newtonVertexCone Δ g₀, alexanderNorm Δ φ = φ (2 • g₀ - c)) :=
  ⟨fun φ ↦ ⟨alexanderNorm_nonneg Δ φ, alexanderNorm_neg_hom Δ φ⟩,
   alexanderNorm_smul_hom Δ, alexanderNorm_add_hom_le Δ, isLatticeSeminorm_alexanderIntNorm Δ,
   fun hg hh φ ↦ abs_map_sub_le_alexanderNorm hg hh φ,
   fun g u φ ↦ alexanderNorm_single_mul Δ g (fun _ ↦ u.mul_right_eq_zero) φ,
   alexanderNorm_mul_le Δ, fun e _Δ₂ φ h1 h2 ↦ alexanderNorm_mul_eq_of_addEquiv e h1 h2 φ,
   fun _ _ _ hc hg₀ _ hφ ↦ alexanderNorm_eq_on_newtonVertexCone hc hg₀ hφ⟩
section AlexanderWitnesses
/-- Symmetric Alexander polynomial of the trefoil knot: `t - 1 + t⁻¹` in `AddMonoidAlgebra ℤ ℤ`. -/
noncomputable def trefoilAlexanderPoly : AddMonoidAlgebra ℤ ℤ :=
  AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single (-1) 1
/-- Witness: `trefoilAlexanderPoly` is symmetric with norm `2 * |φ 1|` and cone norm `2`. -/
theorem trefoilAlexanderPoly_witness (φ : ℤ →+ ℝ) : IsSymmetricLaurentPoly trefoilAlexanderPoly ∧
      alexanderNorm trefoilAlexanderPoly φ = 2 * |φ 1| ∧
      (Int.castAddHom ℝ) ∈ newtonVertexCone trefoilAlexanderPoly 1 ∧
      alexanderNorm trefoilAlexanderPoly (Int.castAddHom ℝ) = 2 := by
  have hcoeff (g : ℤ) : trefoilAlexanderPoly.coeff g =
      if g = 1 then 1 else if g = 0 then -1 else if g = -1 then 1 else 0 := by
    dsimp only [trefoilAlexanderPoly]; simp only [AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsupp : trefoilAlexanderPoly.coeff.support = {1, 0, -1} := by
    ext g; simp only [Finsupp.mem_support_iff, hcoeff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  have hm {g : ℤ} (hg : g ∈ trefoilAlexanderPoly.coeff.support) : g = 1 ∨ g = 0 ∨ g = -1 := by
    simpa [hsupp] using hg
  have h1 : (1 : ℤ) ∈ trefoilAlexanderPoly.coeff.support := hsupp ▸ by decide
  have hm1 : (-1 : ℤ) ∈ trefoilAlexanderPoly.coeff.support := hsupp ▸ by decide
  have hsymm : IsSymmetricWithCenter trefoilAlexanderPoly 0 1 := fun g ↦ by
    simp [hcoeff]; split_ifs <;> omega
  have hlb := abs_map_sub_le_alexanderNorm h1 hm1 φ
  rw [show (1 : ℤ) - (-1 : ℤ) = (2 : ℕ) • 1 by decide, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num)] at hlb
  have hcone : (Int.castAddHom ℝ) ∈ newtonVertexCone trefoilAlexanderPoly 1 := fun g hg hne ↦ by
    rcases hm hg with rfl | rfl | rfl <;> [exact absurd rfl hne; norm_num; norm_num]
  refine ⟨hsymm.isSymmetricLaurentPoly, le_antisymm ?_ hlb, hcone,
    by rw [alexanderNorm_eq_on_newtonVertexCone hsymm h1 hcone]; norm_num⟩
  rw [alexanderNorm_of_nonempty ⟨1, h1⟩]
  linarith [Finset.sup'_le ⟨1, h1⟩ φ (a := |φ 1|) fun g hg ↦ by
      rcases hm hg with rfl | rfl | rfl <;> simp [le_abs_self, neg_le_abs],
    Finset.le_inf' ⟨1, h1⟩ φ (a := -|φ 1|) fun g hg ↦ by
      rcases hm hg with rfl | rfl | rfl <;> simp [neg_abs_le, le_abs_self]]
private lemma one_sub_single_symm {L : Type*} [AddCommGroup L] (e : L) :
    IsSymmetricWithCenter (1 - AddMonoidAlgebra.single e (1 : ℤ)) e (-1) := by
  classical
  intro g; simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_single, Finsupp.sub_apply, Units.val_neg, Units.val_one, neg_mul,
    one_mul, Finsupp.single_apply, show (0 = e - g) ↔ (g = e) by rw [eq_comm, sub_eq_zero,
      eq_comm], show (e = e - g) ↔ (g = 0) by rw [eq_comm, sub_eq_self], eq_comm (a := (0 : L)),
    eq_comm (a := e)]; split_ifs <;> ring
private lemma one_sub_single_norm {L : Type*} [AddCommGroup L] {e : L} (he : e ≠ 0)
    (φ : L →+ ℝ) : alexanderNorm (1 - AddMonoidAlgebra.single e (1 : ℤ)) φ = |φ e| := by
  classical
  let f : AddMonoidAlgebra ℤ L := 1 - AddMonoidAlgebra.single e 1
  have hsupp : f.coeff.support = {0, e} := by
    ext v; simp only [f, AddMonoidAlgebra.one_def, Finsupp.mem_support_iff,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply]
    by_cases h1 : v = 0 <;> by_cases h2 : v = e <;> simp_all [Ne.symm]
  have hm {v : L} (hv : v ∈ f.coeff.support) : v = 0 ∨ v = e := by simpa [hsupp] using hv
  have h0 : (0 : L) ∈ f.coeff.support := hsupp ▸ by simp
  have he_m : e ∈ f.coeff.support := hsupp ▸ by simp
  refine le_antisymm ?_ (by simpa using abs_map_sub_le_alexanderNorm he_m h0 φ)
  rw [alexanderNorm_of_nonempty ⟨e, he_m⟩]
  have hsup := Finset.sup'_le ⟨e, he_m⟩ φ (a := max (φ e) 0) fun v hv ↦ by
    rcases hm hv with rfl | rfl <;> simp
  have hinf := Finset.le_inf' ⟨e, he_m⟩ φ (a := min (φ e) 0) fun v hv ↦ by
    rcases hm hv with rfl | rfl <;> simp
  rcases le_total 0 (φ e) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h]] <;>
    linarith [max_eq_left h, min_eq_right h, max_eq_right h, min_eq_left h]
/-- Two-variable Alexander product `(1 - t₁)(1 - t₂)` in `AddMonoidAlgebra ℤ (Fin 2 → ℤ)`. -/
noncomputable def twoVarProductAlexanderPoly : AddMonoidAlgebra ℤ (Fin 2 → ℤ) :=
  (1 - AddMonoidAlgebra.single ![1, 0] 1) * (1 - AddMonoidAlgebra.single ![0, 1] 1)
/-- Positive 2-variable witness: symmetry and exact additive norm `|φ(1,0)| + |φ(0,1)|`. -/
theorem twoVarProductAlexanderPoly_witness (φ : (Fin 2 → ℤ) →+ ℝ) :
    IsSymmetricLaurentPoly twoVarProductAlexanderPoly ∧
      alexanderNorm twoVarProductAlexanderPoly φ = |φ ![1, 0]| + |φ ![0, 1]| := by
  have hne (e : Fin 2 → ℤ) (he : e ≠ 0) : (1 - AddMonoidAlgebra.single e (1 : ℤ)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : AddMonoidAlgebra ℤ (Fin 2 → ℤ) ↦ p.coeff 0) h
    simp [AddMonoidAlgebra.one_def, he.symm] at h0
  have hmul := alexanderNorm_mul_eq (hne ![1, 0] (by decide)) (hne ![0, 1] (by decide)) φ
  rw [one_sub_single_norm (by decide) φ, one_sub_single_norm (by decide) φ] at hmul
  exact ⟨((one_sub_single_symm (![1, 0] : Fin 2 → ℤ)).mul
    (one_sub_single_symm ![0, 1])).isSymmetricLaurentPoly, hmul⟩
/-- Negative symmetry witness: `1 + 2 * t` in `AddMonoidAlgebra ℤ ℤ` is not symmetric. -/
noncomputable def nonsymmetricPolyWitness : AddMonoidAlgebra ℤ ℤ := 1 + AddMonoidAlgebra.single 1 2
/-- Negative witness proving `nonsymmetricPolyWitness` (`1 + 2t`) fails Laurent symmetry. -/
theorem not_isSymmetricLaurentPoly_witness : ¬ IsSymmetricLaurentPoly nonsymmetricPolyWitness := by
  rintro ⟨c, u, hc⟩
  have heval (g : ℤ) : nonsymmetricPolyWitness.coeff g =
      if g = 0 then 1 else if g = 1 then 2 else 0 := by
    dsimp only [nonsymmetricPolyWitness]; simp only [AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply]; split_ifs <;> omega
  have h0 := hc 0; have h1 := hc 1; simp only [heval, sub_zero] at h0 h1
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    (simp [Units.val_one, Units.val_neg] at h0 h1; split_ifs at h0 h1 <;> omega)
end AlexanderWitnesses
end AlexanderNorm
end LowDimTopology.JSJNielsenThurstonAlg
