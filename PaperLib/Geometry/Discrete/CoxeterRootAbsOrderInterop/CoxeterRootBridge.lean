module

public import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
public import PaperLib.GroupTheory.Coxeter.AbsoluteOrder
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs

import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
import PaperLib.GroupTheory.Coxeter.ParabolicHurwitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Data.SignType.Basic
import TauCeti.GroupTheory.Coxeter.Basic
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Geometric.RankTwo
import TauCeti.GroupTheory.Coxeter.Geometric.Sign
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.Matrix
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Interoperability Bridge: Coxeter Geometric Roots, Sign Determination, and Absolute Order

This module builds a verified interoperability bridge between three components of the
Coxeter group and real-algebraic geometry infrastructure:

1. **Tits geometric root signs and chamber separation**
   (`TauCeti.GroupTheory.Coxeter.Geometric.Sign`,
   `PaperLib.Combinatorics.CoxeterPoset.ChamberInterval`): the coordinate-sum chamber
   functional `rootCoordSumFunctional` inside the canonical open fundamental chamber
   `CoxeterSystem.openFundamentalChamber`, yielding the root-sign separation theorem
   `geometricRoots_signSeparation_chamber` and equality characterization
   `eq_iff_forall_mem_geometricRoots_sign_eq`.
2. **Absolute order, reflection length, and Hurwitz braid action**
   (`PaperLib.GroupTheory.Coxeter.AbsoluteOrder`): Hurwitz invariance of reflection tuples
   and reduced reflection tuples, `isReducedReflectionTuple_hurwitz_length`, positive-root
   parametrization of reflections (`exists_posGeometricRoot_of_isReflection`), and full Hurwitz
   transitivity for Coxeter elements
   (`exists_hurwitzEquiv_simple_of_isReducedReflectionTuple_coxeterElement`).
3. **Real-algebraic sign counts and Tarski sign sums**
   (`TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs`): the evaluation set
   `rootSignEvalSet`, vanishing of zero-sign counts on geometric roots, exact inversion counting
   `signCount_rootSignEvalSet_neg_eq_length`, sign-sum formulas, and parity coincidence
   `rootSignEvalSet_neg_parity_eq_reflectionLength`.
4. **Type `A₂` (`TauCeti.permCoxeterSystem 3`) explicit computations and separation witness**:
   full classification of the six geometric roots of `A₂`, explicit linear-functional
   separation via `a2WeightFunctional`, the complete 3-element Hurwitz orbit of `c = s₀ * s₁`,
   the longest-element separation (`length w₀ = 3` vs. `reflectionLength w₀ = 1`), and
   `dihedralA2Roots_signCount_witness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Geometry.TarskiSignCoxeterRootInterop

open TauCeti.BraidGroup
open PaperLib.GroupTheory.Braid.HurwitzAction

/-! ### 1. Chamber Functional and Root-Sign Separation -/

section ChamberFunctional

/-- The canonical coordinate-sum linear functional on `I →₀ ℝ`, evaluating each simple root
`Finsupp.single i 1` to `1`. -/
noncomputable def rootCoordSumFunctional (I : Type*) : Module.Dual ℝ (I →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun _ : I => (1 : ℝ))

/-- Definitional unfolding of `rootCoordSumFunctional`. -/
theorem rootCoordSumFunctional_def (I : Type*) :
    rootCoordSumFunctional I = Finsupp.linearCombination ℝ (fun _ : I => (1 : ℝ)) := (rfl)

/-- Evaluating `rootCoordSumFunctional I` on `Finsupp.single i c` returns `c`. -/
@[simp, grind =]
theorem rootCoordSumFunctional_single (I : Type*) (i : I) (c : ℝ) :
    rootCoordSumFunctional I (Finsupp.single i c) = c := by
  rw [rootCoordSumFunctional_def, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- `rootCoordSumFunctional I` lies in the canonical open fundamental chamber of any Coxeter
system `cs`. -/
theorem rootCoordSumFunctional_mem_openFundamentalChamber
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W) :
    rootCoordSumFunctional I ∈ cs.openFundamentalChamber :=
  cs.mem_openFundamentalChamber.mpr fun i => by simp

/-- Any functional in the open fundamental chamber is strictly negative on every `v < 0`
in `I →₀ ℝ`. -/
theorem apply_neg_of_mem_openFundamentalChamber_of_neg
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {v : I →₀ ℝ} (hv : v < 0) : φ v < 0 := by
  have hp := cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ (neg_pos.mpr hv)
  rwa [map_neg, Left.neg_pos_iff] at hp

/-- `rootCoordSumFunctional I` is strictly positive on every `0 < v`. -/
theorem rootCoordSumFunctional_pos_of_pos {I : Type*} {v : I →₀ ℝ} (hv : 0 < v) :
    0 < rootCoordSumFunctional I v := by
  have hsum : v.sum (fun i a => a • Finsupp.single i (1 : ℝ)) = v := by simp
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hv.ne'
  have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv.le i₀) (Finsupp.mem_support_iff.mp hi₀).symm
  rw [← hsum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, hi₀, ?_⟩
  · change 0 ≤ rootCoordSumFunctional I (v i • Finsupp.single i 1)
    rw [map_smul, rootCoordSumFunctional_single, smul_eq_mul, mul_one]
    exact hv.le i
  · change 0 < rootCoordSumFunctional I (v i₀ • Finsupp.single i₀ 1)
    rw [map_smul, rootCoordSumFunctional_single, smul_eq_mul, mul_one]
    exact hvi₀

/-- `rootCoordSumFunctional I` is strictly negative on every `v < 0`. -/
theorem rootCoordSumFunctional_neg_of_neg {I : Type*} {v : I →₀ ℝ} (hv : v < 0) :
    rootCoordSumFunctional I v < 0 := by
  have hp := rootCoordSumFunctional_pos_of_pos (neg_pos.mpr hv)
  rwa [map_neg, Left.neg_pos_iff] at hp

/-- On any geometric root `v ∈ cs.geometricRoots`, `rootCoordSumFunctional I v` is nonzero,
taking sign `1` iff `0 < v` and sign `-1` iff `v < 0`. -/
theorem sign_rootCoordSumFunctional_of_mem_geometricRoots
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {v : I →₀ ℝ} (hv : v ∈ cs.geometricRoots) :
    SignType.sign (rootCoordSumFunctional I v) ≠ 0 ∧
      (SignType.sign (rootCoordSumFunctional I v) = 1 ↔ 0 < v) ∧
      (SignType.sign (rootCoordSumFunctional I v) = -1 ↔ v < 0) := by
  rcases cs.pos_or_neg_of_mem_geometricRoots hv with hpos | hneg
  · have hr := rootCoordSumFunctional_pos_of_pos hpos
    refine ⟨sign_ne_zero.mpr hr.ne', ?_, ?_⟩
    · simp [hr, hpos]
    · constructor
      · intro h
        rw [sign_eq_neg_one_iff] at h
        linarith
      · intro h
        exact absurd h (lt_asymm hpos)
  · have hr := rootCoordSumFunctional_neg_of_neg hneg
    refine ⟨sign_ne_zero.mpr hr.ne, ?_, ?_⟩
    · constructor
      · intro h
        rw [sign_eq_one_iff] at h
        linarith
      · intro h
        exact absurd h (lt_asymm hneg)
    · simp [hr, hneg]

/-- Sign criterion through an open-chamber functional: `0 < φ (ρ(w) αᵢ)` iff `i` is not a
right descent of `w`. -/
theorem openFundamentalChamber_single_pos_iff
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber) (w : W) (i : I) :
    0 < φ (cs.geometricRepresentation w (Finsupp.single i 1)) ↔ ¬ cs.IsRightDescent w i := by
  refine ⟨fun hp hd => ?_, fun hnd => ?_⟩
  · have hneg := (cs.geometricRepresentation_single_neg_iff w i).mpr hd
    exact lt_asymm hp (apply_neg_of_mem_openFundamentalChamber_of_neg cs hφ hneg)
  · exact cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ
      ((cs.geometricRepresentation_single_pos_iff w i).mpr hnd)

/-- Sign criterion through an open-chamber functional: `φ (ρ(w) αᵢ) < 0` iff `i` is a right
descent of `w`. -/
theorem openFundamentalChamber_single_neg_iff
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber) (w : W) (i : I) :
    φ (cs.geometricRepresentation w (Finsupp.single i 1)) < 0 ↔ cs.IsRightDescent w i := by
  refine ⟨fun hn => ?_, fun hd => ?_⟩
  · by_contra hnd
    have hpos := (cs.geometricRepresentation_single_pos_iff w i).mpr hnd
    exact lt_asymm hn (cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ hpos)
  · exact apply_neg_of_mem_openFundamentalChamber_of_neg cs hφ
      ((cs.geometricRepresentation_single_neg_iff w i).mpr hd)

/-- For any geometric root `v ∈ cs.geometricRoots` and open-chamber functional `φ`, positivity
under `φ` coincides with `0 < v`. -/
theorem openFundamentalChamber_apply_pos_iff_of_mem_geometricRoots
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {v : I →₀ ℝ} (hv : v ∈ cs.geometricRoots) : 0 < φ v ↔ 0 < v := by
  refine ⟨fun hp => ?_, fun hpos => cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ hpos⟩
  exact (cs.pos_or_neg_of_mem_geometricRoots hv).resolve_right fun hneg =>
    lt_asymm hp (apply_neg_of_mem_openFundamentalChamber_of_neg cs hφ hneg)

/-- For any geometric root `v ∈ cs.geometricRoots` and open-chamber functional `φ`, negativity
under `φ` coincides with `v < 0`. -/
theorem openFundamentalChamber_apply_neg_iff_of_mem_geometricRoots
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {v : I →₀ ℝ} (hv : v ∈ cs.geometricRoots) : φ v < 0 ↔ v < 0 := by
  refine ⟨fun hn => ?_, fun hneg => apply_neg_of_mem_openFundamentalChamber_of_neg cs hφ hneg⟩
  exact (cs.pos_or_neg_of_mem_geometricRoots hv).resolve_left fun hpos =>
    lt_asymm hn (cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ hpos)

/-- **Root-sign separation theorem**: given distinct elements `u ≠ w` in a Coxeter system `cs`
and an open-chamber functional `φ`, there exist a positive geometric root `v ∈ cs.geometricRoots`
(`0 < v`) and a reflection `t : W` (`cs.reflectionLength t = 1`) such that `φ (ρ(u⁻¹) v)` and
`φ (ρ(w⁻¹) v)` have strictly opposite signs, `cs.length (u⁻¹ * (t * w)) < cs.length (u⁻¹ * w)`,
and `cs.reflectionLength (t * w) ≠ cs.reflectionLength w`. -/
theorem geometricRoots_signSeparation_chamber
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {u w : W} (huw : u ≠ w) :
    ∃ (v : I →₀ ℝ) (t : W),
      v ∈ cs.geometricRoots ∧ 0 < v ∧
      cs.IsReflection t ∧ cs.reflectionLength t = 1 ∧
      φ (cs.geometricRepresentation u⁻¹ v) * φ (cs.geometricRepresentation w⁻¹ v) < 0 ∧
      cs.length (u⁻¹ * (t * w)) < cs.length (u⁻¹ * w) ∧
      cs.reflectionLength (t * w) ≠ cs.reflectionLength w := by
  have hne : u⁻¹ * w ≠ 1 := fun h => huw (eq_of_inv_mul_eq_one h)
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  let t : W := w * cs.simple i * w⁻¹
  have ht_refl : cs.IsReflection t := ⟨w, i, rfl⟩
  have ht_rlen : cs.reflectionLength t = 1 := cs.reflectionLength_of_isReflection ht_refl
  have htw : t * w = w * cs.simple i := by simp [t, mul_assoc]
  have hlen_drop : cs.length (u⁻¹ * (t * w)) < cs.length (u⁻¹ * w) := by
    rw [htw, ← mul_assoc]
    have hdrop := cs.isRightDescent_iff.mp hi
    change cs.length (u⁻¹ * w * cs.simple i) + 1 = cs.length (u⁻¹ * w) at hdrop
    omega
  have hrlen_ne : cs.reflectionLength (t * w) ≠ cs.reflectionLength w := by
    rw [htw]
    exact cs.reflectionLength_mul_isReflection_ne w (cs.isReflection_simple i)
  have huw_neg : cs.geometricRepresentation (u⁻¹ * w) (Finsupp.single i 1) < 0 :=
    (cs.geometricRepresentation_single_neg_iff (u⁻¹ * w) i).mpr hi
  let γ : I →₀ ℝ := cs.geometricRepresentation w (Finsupp.single i 1)
  have hγ_root : γ ∈ cs.geometricRoots := cs.mem_geometricRoots.mpr ⟨w, i, rfl⟩
  rcases cs.pos_or_neg_of_mem_geometricRoots hγ_root with hγ_pos | hγ_neg
  · refine ⟨γ, t, hγ_root, hγ_pos, ht_refl, ht_rlen, ?_, hlen_drop, hrlen_ne⟩
    have hw_val : cs.geometricRepresentation w⁻¹ γ = Finsupp.single i 1 := by
      simp [γ]
    have hu_val : cs.geometricRepresentation u⁻¹ γ =
        cs.geometricRepresentation (u⁻¹ * w) (Finsupp.single i 1) := by
      simp [γ, map_mul]
    have hφw : 0 < φ (cs.geometricRepresentation w⁻¹ γ) := by
      rw [hw_val]
      exact cs.mem_openFundamentalChamber.mp hφ i
    have hφu : φ (cs.geometricRepresentation u⁻¹ γ) < 0 := by
      rw [hu_val]
      exact apply_neg_of_mem_openFundamentalChamber_of_neg cs hφ huw_neg
    exact mul_neg_of_neg_of_pos hφu hφw
  · refine ⟨-γ, t, cs.neg_mem_geometricRoots_iff.mpr hγ_root, neg_pos.mpr hγ_neg,
      ht_refl, ht_rlen, ?_, hlen_drop, hrlen_ne⟩
    have hw_val : cs.geometricRepresentation w⁻¹ (-γ) = -Finsupp.single i 1 := by
      simp [γ]
    have hu_val : cs.geometricRepresentation u⁻¹ (-γ) =
        -cs.geometricRepresentation (u⁻¹ * w) (Finsupp.single i 1) := by
      simp [γ, map_mul]
    have hφw : φ (cs.geometricRepresentation w⁻¹ (-γ)) < 0 := by
      rw [hw_val, map_neg, Left.neg_neg_iff]
      exact cs.mem_openFundamentalChamber.mp hφ i
    have hφu : 0 < φ (cs.geometricRepresentation u⁻¹ (-γ)) := by
      rw [hu_val, map_neg, Left.neg_pos_iff]
      exact apply_neg_of_mem_openFundamentalChamber_of_neg cs hφ huw_neg
    exact mul_neg_of_pos_of_neg hφu hφw

/-- Two elements `u, w : W` are equal if and only if an open-chamber functional `φ` takes the
same `SignType.sign` on `ρ(u⁻¹) v` and `ρ(w⁻¹) v` for all positive geometric roots `v`. -/
theorem eq_iff_forall_mem_geometricRoots_sign_eq
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber) (u w : W) :
    u = w ↔
      ∀ v ∈ cs.geometricRoots, 0 < v →
        SignType.sign (φ (cs.geometricRepresentation u⁻¹ v)) =
          SignType.sign (φ (cs.geometricRepresentation w⁻¹ v)) := by
  refine ⟨fun heq _ _ _ => heq ▸ rfl, fun hsign => ?_⟩
  by_contra huw
  obtain ⟨v, _, hv_root, hv_pos, _, _, hmul, _, _⟩ :=
    geometricRoots_signSeparation_chamber cs hφ huw
  have heq := hsign v hv_root hv_pos
  have hmul_ne : φ (cs.geometricRepresentation w⁻¹ v) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact lt_irrefl 0 hmul
  have hprod_neg : (SignType.sign (φ (cs.geometricRepresentation u⁻¹ v)) : ℤ) *
      (SignType.sign (φ (cs.geometricRepresentation w⁻¹ v)) : ℤ) = -1 := by
    rw [← SignType.coe_mul, ← sign_mul, sign_neg hmul, SignType.coe_neg_one]
  rw [heq, TauCeti.coe_sign_mul_coe_sign_of_ne_zero hmul_ne] at hprod_neg
  omega

/-- Strong-exchange length drop from a negative root-sign evaluation: whenever
`β ∈ cs.geometricRoots`, `0 < β`, and `φ (ρ(w⁻¹) β) < 0` for an open-chamber functional `φ`,
the associated reflection `t` lowers Coxeter length (`cs.length (t * w) < cs.length w`). -/
theorem exists_reflection_length_lt_of_root_sign_neg
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {w : W} {β : I →₀ ℝ} (hβ : β ∈ cs.geometricRoots) (hpos : 0 < β)
    (hneg : φ (cs.geometricRepresentation w⁻¹ β) < 0) :
    ∃ t : W, cs.IsReflection t ∧
      (∀ x : I →₀ ℝ, cs.geometricRepresentation t x = x - (2 * M.geometricForm β x) • β) ∧
      cs.length (t * w) < cs.length w := by
  have hβ_pos : β ∈ cs.posGeometricRoots := cs.mem_posGeometricRoots.mpr ⟨hβ, hpos⟩
  let β' : cs.posGeometricRoots := ⟨β, hβ_pos⟩
  let t : W := (cs.reflectionOfPosRoot β' : W)
  have ht_refl : cs.IsReflection t := (cs.reflectionOfPosRoot β').2
  have hinv_root : cs.geometricRepresentation w⁻¹ β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ
  have hinv_neg : cs.geometricRepresentation w⁻¹ β < 0 :=
    (openFundamentalChamber_apply_neg_iff_of_mem_geometricRoots cs hφ hinv_root).mp hneg
  have hroot_inv : β ∈ cs.rootInversions w :=
    cs.mem_rootInversions.mpr ⟨hβ_pos, cs.mem_negGeometricRoots.mpr ⟨hinv_root, hinv_neg⟩⟩
  have hleft_inv : cs.IsLeftInversion w t :=
    (cs.mem_leftInversions).mp ((cs.mem_leftInversions_reflectionOfPosRoot_iff w β').mpr hroot_inv)
  obtain ⟨ω, hω_red, rfl⟩ := cs.exists_isReduced w
  obtain ⟨j, hj, htw⟩ := cs.strongExchange hleft_inv
  have hj_lt : j < ω.length := hj
  have hlen_lt : cs.length (t * cs.wordProd ω) < cs.length (cs.wordProd ω) := by
    rw [htw, hω_red.eq]
    calc cs.length (cs.wordProd (ω.eraseIdx j)) ≤ (ω.eraseIdx j).length :=
          cs.length_wordProd_le _
      _ < ω.length := by rw [List.length_eraseIdx_of_lt hj_lt]; omega
  exact ⟨t, ht_refl, fun x => cs.geometricRepresentation_reflectionOfPosRoot_apply β' x, hlen_lt⟩

end ChamberFunctional

/-! ### 2. Hurwitz Action, Reduced Reflection Tuples, and Positive-Root Reflections -/

section HurwitzAbsoluteOrder

/-- The Hurwitz braid action preserves reflection tuples bidirectionally. -/
theorem isReflectionTuple_hurwitzHom_iff
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {n : ℕ} (t : Fin n → W) (b : TauCeti.BraidGroup n) :
    cs.IsReflectionTuple n (PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n W b t) ↔
      cs.IsReflectionTuple n t := by
  refine ⟨fun h => ?_, fun h => h.hurwitzHom b⟩
  have hinv := h.hurwitzHom b⁻¹
  simpa [← map_mul] using hinv

/-- The Hurwitz braid action preserves reduced reflection tuples for `w` bidirectionally. -/
theorem isReducedReflectionTuple_hurwitzHom_iff
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {w : W} {n : ℕ} (t : Fin n → W) (b : TauCeti.BraidGroup n) :
    cs.IsReducedReflectionTuple w
        (PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n W b t) ↔
      cs.IsReducedReflectionTuple w t := by
  refine ⟨fun h => ?_, fun h => h.hurwitzHom b⟩
  have hinv := h.hurwitzHom b⁻¹
  simpa [← map_mul] using hinv

/-- Hurwitz equivalence preserves reflection tuples bidirectionally. -/
theorem isReflectionTuple_of_hurwitzEquiv_iff
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {n : ℕ} {t₁ t₂ : Fin n → W} (h : PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv t₁ t₂) :
    cs.IsReflectionTuple n t₁ ↔ cs.IsReflectionTuple n t₂ :=
  ⟨fun h1 => h1.of_hurwitzEquiv h, fun h2 => h2.of_hurwitzEquiv h.symm⟩

/-- Hurwitz equivalence preserves reduced reflection tuples for `w` bidirectionally. -/
theorem isReducedReflectionTuple_of_hurwitzEquiv_iff
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {w : W} {n : ℕ} {t₁ t₂ : Fin n → W}
    (h : PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv t₁ t₂) :
    cs.IsReducedReflectionTuple w t₁ ↔ cs.IsReducedReflectionTuple w t₂ :=
  ⟨fun h1 => h1.of_hurwitzEquiv h, fun h2 => h2.of_hurwitzEquiv h.symm⟩

/-- Every `n`-tuple of reflections has monodromy product of reflection length at most `n`. -/
theorem reflectionLength_monodromyProd_le_of_isReflectionTuple
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {n : ℕ} {t : Fin n → W} (ht : cs.IsReflectionTuple n t) :
    cs.reflectionLength (PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd t) ≤ n :=
  cs.reflectionLength_le_of_monodromyProd_eq ht rfl

/-- Along the Hurwitz orbit of any reduced reflection tuple `t` for `w`, every braid translate
remains a reduced reflection tuple for `w` of reflection length `n`, with pairwise distinct
entries all lying below `w` in the absolute order `cs.AbsoluteLE`. -/
theorem isReducedReflectionTuple_hurwitz_length
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {w : W} {n : ℕ} {t : Fin n → W} (ht : cs.IsReducedReflectionTuple w t)
    (b : TauCeti.BraidGroup n) :
    cs.IsReducedReflectionTuple w (PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n W b t) ∧
      cs.reflectionLength
          (PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd
            (PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n W b t)) = n ∧
      Function.Injective (PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n W b t) ∧
      ∀ k : Fin n,
        cs.AbsoluteLE (PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n W b t k) w := by
  have htb : cs.IsReducedReflectionTuple w
      (PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom n W b t) :=
    ht.hurwitzHom b
  obtain ⟨_, hprod, hlen⟩ := cs.isReducedReflectionTuple_iff.mp ht
  refine ⟨htb, ?_, htb.injective, fun k => htb.absoluteLE_of_mem k⟩
  rw [PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd_hurwitzHom, hprod, hlen]

/-- Every reflection `t` of `cs` corresponds to a positive geometric root `β ∈ cs.geometricRoots`
(`0 < β`) such that `t` acts on `I →₀ ℝ` as the `M.geometricForm`-orthogonal reflection across
`β`. -/
theorem exists_posGeometricRoot_of_isReflection
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {t : W} (ht : cs.IsReflection t) :
    ∃ β : I →₀ ℝ, β ∈ cs.geometricRoots ∧ 0 < β ∧
      ∀ v : I →₀ ℝ,
        cs.geometricRepresentation t v = v - (2 * M.geometricForm β v) • β := by
  let β := cs.reflectionOfPosRoot.symm ⟨t, ht⟩
  have hcoe : (cs.reflectionOfPosRoot β : W) = t :=
    congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨t, ht⟩)
  have hpos := cs.mem_posGeometricRoots.mp β.2
  refine ⟨β.1, hpos.1, hpos.2, fun v => ?_⟩
  rw [← hcoe]
  exact cs.geometricRepresentation_reflectionOfPosRoot_apply β v

/-- Every tuple Hurwitz-equivalent to a simple Coxeter word factorization
`(s_{l_0}, ..., s_{l_{k-1}})` for a full enumeration `l : List I` (`l.Nodup`, `∀ i, i ∈ l`)
is a reduced reflection tuple for the Coxeter element `cs.wordProd l`, which has reflection
length `Fintype.card I`. -/
theorem isReducedReflectionTuple_coxeterElement_of_hurwitzEquiv
    {I W : Type*} [Group W] [Fintype I] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {l : List I} (hl : l.Nodup) (hmem : ∀ i : I, i ∈ l) {t : Fin l.length → W}
    (h : PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv t (fun i => cs.simple (l.get i))) :
    cs.IsCoxeterElement (cs.wordProd l) ∧
      cs.reflectionLength (cs.wordProd l) = Fintype.card I ∧
      cs.IsReducedReflectionTuple (cs.wordProd l) t := by
  classical
  have hc : cs.IsCoxeterElement (cs.wordProd l) :=
    cs.isCoxeterElement_iff.mpr ⟨l, hl, hmem, rfl⟩
  have hcard : l.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hl,
      Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hmem i)), Finset.card_univ]
  have hrlen : cs.reflectionLength (cs.wordProd l) = Fintype.card I :=
    cs.reflectionLength_eq_card_of_isCoxeterElement hc
  have hprod_s : PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd
      (fun i => cs.simple (l.get i)) = cs.wordProd l := by
    rw [PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd_def, CoxeterSystem.wordProd]
    congr 1
    exact List.ext_getElem (by simp) fun i h₁ _ => by simp
  have hs_red : cs.IsReducedReflectionTuple (cs.wordProd l) (fun i => cs.simple (l.get i)) :=
    cs.isReducedReflectionTuple_iff.mpr
      ⟨cs.isReflectionTuple_iff.mpr fun i => cs.isReflection_simple (l.get i),
        hprod_s, hrlen ▸ hcard⟩
  exact ⟨hc, hrlen, hs_red.of_hurwitzEquiv h.symm⟩

/-- **Full Hurwitz transitivity for Coxeter elements**: any reduced reflection tuple `t : Fin n → W`
for a Coxeter element `c` has length `n = Fintype.card I` and is Hurwitz-equivalent to the
simple-reflection factorization `(cs.simple l[0], ..., cs.simple l[n-1])` attached to any
Coxeter word `l` representing `c`. -/
theorem exists_hurwitzEquiv_simple_of_isReducedReflectionTuple_coxeterElement
    {I W : Type*} [Group W] [Fintype I] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {c : W} (hc : cs.IsCoxeterElement c) {n : ℕ} {t : Fin n → W}
    (ht : cs.IsReducedReflectionTuple c t) :
    n = Fintype.card I ∧
      ∃ (l : List I) (hlen : l.length = n),
        l.Nodup ∧ (∀ i : I, i ∈ l) ∧ cs.wordProd l = c ∧
        PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv t
          (fun i : Fin n => cs.simple (l.get (Fin.cast hlen.symm i))) := by
  classical
  have hrlen : cs.reflectionLength c = Fintype.card I :=
    cs.reflectionLength_eq_card_of_isCoxeterElement hc
  obtain ⟨ht_refl, hprod_t, hlen_t⟩ := cs.isReducedReflectionTuple_iff.mp ht
  have hn : n = Fintype.card I := hlen_t.trans hrlen
  obtain ⟨l, hnd, hmem, hprod⟩ := cs.isCoxeterElement_iff.mp hc
  have hcard : l.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hnd,
      Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hmem i)), Finset.card_univ]
  have hlen : l.length = n := hcard.trans hn.symm
  refine ⟨hn, l, hlen, hnd, hmem, hprod, ?_⟩
  subst hlen
  have hmon : PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd t = cs.wordProd l :=
    hprod_t.trans hprod.symm
  simpa using cs.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd hnd
    (cs.isReflectionTuple_iff.mp ht_refl) hmon

/-- Two reduced reflection tuples for the same Coxeter element `c` of a list word `l` are
always Hurwitz-equivalent. -/
theorem hurwitzEquiv_of_isReducedReflectionTuple_coxeterElement
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {l : List I} (hl : l.Nodup)
    {t₁ t₂ : Fin l.length → W}
    (ht₁ : cs.IsReducedReflectionTuple (cs.wordProd l) t₁)
    (ht₂ : cs.IsReducedReflectionTuple (cs.wordProd l) t₂) :
    PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv t₁ t₂ := by
  obtain ⟨h1_refl, h1_prod, _⟩ := cs.isReducedReflectionTuple_iff.mp ht₁
  obtain ⟨h2_refl, h2_prod, _⟩ := cs.isReducedReflectionTuple_iff.mp ht₂
  exact (cs.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd hl
    (cs.isReflectionTuple_iff.mp h1_refl) h1_prod).trans
    (cs.hurwitzEquiv_simple_of_monodromyProd_eq_wordProd hl
      (cs.isReflectionTuple_iff.mp h2_refl) h2_prod).symm

end HurwitzAbsoluteOrder

/-! ### 3. Counting Root Sign Inversions via `Finset.signCount` and `Finset.signSum` -/

section RootSignCounting

/-- Finite set of values `φ (ρ(w⁻¹) β)` obtained by evaluating an algebraic dual functional `φ`
on the `w⁻¹`-translates of a finite root set `R : Finset (I →₀ ℝ)`. -/
noncomputable def rootSignEvalSet {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (φ : Module.Dual ℝ (I →₀ ℝ))
    (R : Finset (I →₀ ℝ)) (w : W) : Finset ℝ := by
  classical
  exact R.image (fun β => φ (cs.geometricRepresentation w⁻¹ β))

/-- Definitional unfolding of `rootSignEvalSet`. -/
theorem rootSignEvalSet_def {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (φ : Module.Dual ℝ (I →₀ ℝ))
    (R : Finset (I →₀ ℝ)) (w : W) :
    rootSignEvalSet cs φ R w = by
      classical
      exact R.image (fun β => φ (cs.geometricRepresentation w⁻¹ β)) := (rfl)

/-- Membership characterization for `rootSignEvalSet`. -/
@[simp, grind =]
theorem mem_rootSignEvalSet_iff {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (φ : Module.Dual ℝ (I →₀ ℝ))
    (R : Finset (I →₀ ℝ)) (w : W) (x : ℝ) :
    x ∈ rootSignEvalSet cs φ R w ↔ ∃ β ∈ R, φ (cs.geometricRepresentation w⁻¹ β) = x := by
  classical
  rw [rootSignEvalSet_def, Finset.mem_image]

/-- Monotonicity of `rootSignEvalSet` with respect to root-set inclusion. -/
theorem rootSignEvalSet_mono {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (φ : Module.Dual ℝ (I →₀ ℝ))
    {R₁ R₂ : Finset (I →₀ ℝ)} (hR : R₁ ⊆ R₂) (w : W) :
    rootSignEvalSet cs φ R₁ w ⊆ rootSignEvalSet cs φ R₂ w := by
  intro x hx
  obtain ⟨β, hβ, rfl⟩ := (mem_rootSignEvalSet_iff cs φ R₁ w x).mp hx
  exact (mem_rootSignEvalSet_iff cs φ R₂ w _).mpr ⟨β, hR hβ, rfl⟩

/-- When `β ↦ φ (ρ(w⁻¹) β)` is injective on `R`, `rootSignEvalSet cs φ R w` has cardinality
`R.card`. -/
theorem card_rootSignEvalSet_of_injOn {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (φ : Module.Dual ℝ (I →₀ ℝ))
    (R : Finset (I →₀ ℝ)) (w : W)
    (hinj : Set.InjOn (fun β => φ (cs.geometricRepresentation w⁻¹ β)) R) :
    (rootSignEvalSet cs φ R w).card = R.card := by
  classical
  rw [rootSignEvalSet_def]
  exact Finset.card_image_of_injOn hinj

/-- When `φ` lies in the open fundamental chamber and every element of `R` is a geometric root,
no point of `rootSignEvalSet cs φ R w` has sign `0`. -/
theorem signCount_rootSignEvalSet_zero
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {R : Finset (I →₀ ℝ)} (hR : ∀ β ∈ R, β ∈ cs.geometricRoots) (w : W) :
    Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
      (fun _ => (0 : SignType)) = 0 := by
  refine Nat.eq_zero_of_not_pos fun hpos => ?_
  obtain ⟨x, hx, hsig⟩ := (Finset.signCount_pos _ _ _).mp hpos
  obtain ⟨β, hβ, rfl⟩ := (mem_rootSignEvalSet_iff cs φ R w x).mp hx
  have hroot : cs.geometricRepresentation w⁻¹ β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr (hR β hβ)
  have hzero : φ (cs.geometricRepresentation w⁻¹ β) = 0 := by
    have h0 := hsig 0
    simpa [Polynomial.eval_X, sign_eq_zero_iff] using h0
  rcases cs.pos_or_neg_of_mem_geometricRoots hroot with hp | hn
  · exact (cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ hp).ne' hzero
  · exact (apply_neg_of_mem_openFundamentalChamber_of_neg cs hφ hn).ne hzero

/-- Under injectivity of `β ↦ φ (ρ(w⁻¹) β)` on `R`, the `(-1)`-sign count on
`rootSignEvalSet cs φ R w` equals the number of roots `β ∈ R` with `φ (ρ(w⁻¹) β) < 0`. -/
theorem signCount_rootSignEvalSet_neg_eq_card_filter
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (φ : Module.Dual ℝ (I →₀ ℝ)) (R : Finset (I →₀ ℝ)) (w : W)
    (hinj : Set.InjOn (fun β => φ (cs.geometricRepresentation w⁻¹ β)) R) :
    Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
      (fun _ => (-1 : SignType)) =
      (R.filter (fun β => φ (cs.geometricRepresentation w⁻¹ β) < 0)).card := by
  classical
  rw [Finset.signCount_eq_card_filter]
  refine Finset.card_bij
    (fun x _ => Classical.choose ((mem_rootSignEvalSet_iff cs φ R w x).mp (by simp_all)))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    have hspec := Classical.choose_spec ((mem_rootSignEvalSet_iff cs φ R w x).mp hx.1)
    refine ⟨hspec.1, ?_⟩
    rw [hspec.2]
    simpa [Polynomial.eval_X, sign_eq_neg_one_iff] using hx.2 0
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter] at hx₁ hx₂
    have h1 := Classical.choose_spec ((mem_rootSignEvalSet_iff cs φ R w x₁).mp hx₁.1)
    have h2 := Classical.choose_spec ((mem_rootSignEvalSet_iff cs φ R w x₂).mp hx₂.1)
    rw [← h1.2, ← h2.2, heq]
  · intro β hβ
    simp only [Finset.mem_filter] at hβ
    refine ⟨φ (cs.geometricRepresentation w⁻¹ β), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨(mem_rootSignEvalSet_iff cs φ R w _).mpr ⟨β, hβ.1, rfl⟩, fun _ => ?_⟩
      simpa [Polynomial.eval_X, sign_eq_neg_one_iff] using hβ.2
    · have hspec := Classical.choose_spec
        ((mem_rootSignEvalSet_iff cs φ R w (φ (cs.geometricRepresentation w⁻¹ β))).mp
          ((mem_rootSignEvalSet_iff cs φ R w _).mpr ⟨β, hβ.1, rfl⟩))
      exact hinj hspec.1 hβ.1 hspec.2

/-- Under injectivity of `β ↦ φ (ρ(w⁻¹) β)` on `R`, the `(+1)`-sign count on
`rootSignEvalSet cs φ R w` equals the number of roots `β ∈ R` with `0 < φ (ρ(w⁻¹) β)`. -/
theorem signCount_rootSignEvalSet_pos_eq_card_filter
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (φ : Module.Dual ℝ (I →₀ ℝ)) (R : Finset (I →₀ ℝ)) (w : W)
    (hinj : Set.InjOn (fun β => φ (cs.geometricRepresentation w⁻¹ β)) R) :
    Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
      (fun _ => (1 : SignType)) =
      (R.filter (fun β => 0 < φ (cs.geometricRepresentation w⁻¹ β))).card := by
  classical
  rw [Finset.signCount_eq_card_filter]
  refine Finset.card_bij
    (fun x _ => Classical.choose ((mem_rootSignEvalSet_iff cs φ R w x).mp (by simp_all)))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    have hspec := Classical.choose_spec ((mem_rootSignEvalSet_iff cs φ R w x).mp hx.1)
    refine ⟨hspec.1, ?_⟩
    rw [hspec.2]
    simpa [Polynomial.eval_X, sign_eq_one_iff] using hx.2 0
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter] at hx₁ hx₂
    have h1 := Classical.choose_spec ((mem_rootSignEvalSet_iff cs φ R w x₁).mp hx₁.1)
    have h2 := Classical.choose_spec ((mem_rootSignEvalSet_iff cs φ R w x₂).mp hx₂.1)
    rw [← h1.2, ← h2.2, heq]
  · intro β hβ
    simp only [Finset.mem_filter] at hβ
    refine ⟨φ (cs.geometricRepresentation w⁻¹ β), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨(mem_rootSignEvalSet_iff cs φ R w _).mpr ⟨β, hβ.1, rfl⟩, fun _ => ?_⟩
      simpa [Polynomial.eval_X, sign_eq_one_iff] using hβ.2
    · have hspec := Classical.choose_spec
        ((mem_rootSignEvalSet_iff cs φ R w (φ (cs.geometricRepresentation w⁻¹ β))).mp
          ((mem_rootSignEvalSet_iff cs φ R w _).mpr ⟨β, hβ.1, rfl⟩))
      exact hinj hspec.1 hβ.1 hspec.2

/-- Total sign-count partition over `R`: when `φ` is in the open fundamental chamber,
`R ⊆ cs.geometricRoots`, and `β ↦ φ (ρ(w⁻¹) β)` is injective on `R`, the `(-1)` and `(+1)`
sign counts sum to `R.card`. -/
theorem signCount_rootSignEvalSet_neg_add_pos_eq_card
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {R : Finset (I →₀ ℝ)} (hR : ∀ β ∈ R, β ∈ cs.geometricRoots) (w : W)
    (hinj : Set.InjOn (fun β => φ (cs.geometricRepresentation w⁻¹ β)) R) :
    Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
        (fun _ => (-1 : SignType)) +
      Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
        (fun _ => (1 : SignType)) = R.card := by
  have hsum := Finset.sum_signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
  rw [card_rootSignEvalSet_of_injOn cs φ R w hinj] at hsum
  have hsplit : ∑ σ : Fin 1 → SignType,
      Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X) σ =
      Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => (0 : SignType)) +
        Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => (-1 : SignType)) +
        Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => (1 : SignType)) := by
    have heqv := Fintype.sum_equiv (Equiv.funUnique (Fin 1) SignType)
      (fun σ => Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X) σ)
      (fun s =>
        Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => s))
      (fun σ => by congr 1; ext i; rw [Fin.eq_zero i]; rfl)
    rw [heqv]
    simp [SignType.univ_eq, add_assoc]
  rw [hsplit, signCount_rootSignEvalSet_zero cs hφ hR w, zero_add] at hsum
  exact hsum

/-- The Tarski sign sum `Finset.signSum` of `Polynomial.X` over `rootSignEvalSet cs φ R w`
equals the difference of the `(+1)` and `(-1)` sign counts. -/
theorem signSum_rootSignEvalSet_eq_signCount_sub
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (φ : Module.Dual ℝ (I →₀ ℝ)) (R : Finset (I →₀ ℝ)) (w : W) :
    Finset.signSum (rootSignEvalSet cs φ R w) Polynomial.X =
      (Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => (1 : SignType)) : ℤ) -
        Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => (-1 : SignType)) := by
  classical
  have hc1 :
      ((rootSignEvalSet cs φ R w).filter (fun x => 0 < Polynomial.eval x Polynomial.X)).card =
        Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => (1 : SignType)) := by
    rw [Finset.signCount_eq_card_filter]
    refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, fun _ => by simpa [Polynomial.eval_X, sign_eq_one_iff] using hx.2⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨x, ⟨hx.1, by simpa [Polynomial.eval_X, sign_eq_one_iff] using hx.2 0⟩, rfl⟩
  have hc2 :
      ((rootSignEvalSet cs φ R w).filter (fun x => Polynomial.eval x Polynomial.X < 0)).card =
        Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
          (fun _ => (-1 : SignType)) := by
    rw [Finset.signCount_eq_card_filter]
    refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, fun _ => by simpa [Polynomial.eval_X, sign_eq_neg_one_iff] using hx.2⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨x, ⟨hx.1, by simpa [Polynomial.eval_X, sign_eq_neg_one_iff] using hx.2 0⟩, rfl⟩
  rw [Finset.signSum_eq_card_sub_card, hc1, hc2]

/-- Under injectivity of `β ↦ φ (ρ(w⁻¹) β)` on `R`, the Tarski sign sum equals the cardinality
difference between positive and negative evaluations on `R`. -/
theorem signSum_rootSignEvalSet_eq
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (φ : Module.Dual ℝ (I →₀ ℝ)) (R : Finset (I →₀ ℝ)) (w : W)
    (hinj : Set.InjOn (fun β => φ (cs.geometricRepresentation w⁻¹ β)) R) :
    Finset.signSum (rootSignEvalSet cs φ R w) Polynomial.X =
      ((R.filter (fun β => 0 < φ (cs.geometricRepresentation w⁻¹ β))).card : ℤ) -
        (R.filter (fun β => φ (cs.geometricRepresentation w⁻¹ β) < 0)).card := by
  rw [signSum_rootSignEvalSet_eq_signCount_sub,
    signCount_rootSignEvalSet_pos_eq_card_filter cs φ R w hinj,
    signCount_rootSignEvalSet_neg_eq_card_filter cs φ R w hinj]

/-- When `R` enumerates all positive geometric roots of `cs`, `φ` lies in the open fundamental
chamber, and `β ↦ φ (ρ(w⁻¹) β)` is injective on `R`, the `(-1)`-sign count on
`rootSignEvalSet cs φ R w` equals the Coxeter word length `cs.length w`. -/
theorem signCount_rootSignEvalSet_neg_eq_length
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {R : Finset (I →₀ ℝ)} (hR : ∀ β, (β ∈ cs.geometricRoots ∧ 0 < β) ↔ β ∈ R) (w : W)
    (hinj : Set.InjOn (fun β => φ (cs.geometricRepresentation w⁻¹ β)) R) :
    Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
      (fun _ => (-1 : SignType)) = cs.length w := by
  rw [signCount_rootSignEvalSet_neg_eq_card_filter cs φ R w hinj]
  have hset : (R.filter (fun β => φ (cs.geometricRepresentation w⁻¹ β) < 0) : Set (I →₀ ℝ)) =
      cs.rootInversions w := by
    ext β
    simp only [Finset.mem_coe, Finset.mem_filter, cs.mem_rootInversions, cs.mem_posGeometricRoots,
      cs.mem_negGeometricRoots]
    rw [← hR β]
    refine and_congr_right fun hβ => ?_
    have hroot : cs.geometricRepresentation w⁻¹ β ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ.1
    rw [openFundamentalChamber_apply_neg_iff_of_mem_geometricRoots cs hφ hroot,
      and_iff_right hroot]
  rw [← Set.ncard_coe_finset, hset, cs.ncard_rootInversions]

private lemma neg_one_pow_eq_of_zmod_two_eq {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have hmod : a % 2 = b % 2 := (ZMod.natCast_eq_natCast_iff' a b 2).mp h
  have hpow (n : ℕ) : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    simp
  rw [hpow a, hpow b, hmod]

/-- Under the hypotheses of `signCount_rootSignEvalSet_neg_eq_length`, the parity sign
`(-1) ^ signCount` agrees with the reflection-length parity `(-1) ^ cs.reflectionLength w`. -/
theorem rootSignEvalSet_neg_parity_eq_reflectionLength
    {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    {φ : Module.Dual ℝ (I →₀ ℝ)} (hφ : φ ∈ cs.openFundamentalChamber)
    {R : Finset (I →₀ ℝ)} (hR : ∀ β, (β ∈ cs.geometricRoots ∧ 0 < β) ↔ β ∈ R) (w : W)
    (hinj : Set.InjOn (fun β => φ (cs.geometricRepresentation w⁻¹ β)) R) :
    (-1 : ℤ) ^ Finset.signCount (rootSignEvalSet cs φ R w) (fun _ : Fin 1 => Polynomial.X)
        (fun _ => (-1 : SignType)) = (-1 : ℤ) ^ cs.reflectionLength w := by
  rw [signCount_rootSignEvalSet_neg_eq_length cs hφ hR w hinj]
  apply neg_one_pow_eq_of_zmod_two_eq
  exact Multiplicative.ofAdd.injective
    ((cs.lengthParity_eq_ofAdd_length w).symm.trans (cs.lengthParity_eq_ofAdd_reflectionLength w))

end RootSignCounting

/-! ### 4. Type `A₂` (`S₃`) Root System, Hurwitz Orbit, and Sign-Count Witnesses -/

section TypeA2Witnesses

/-- The first simple root `α₀ = Finsupp.single 0 1` in type `A₂`. -/
noncomputable def a2Alpha0 : Fin 2 →₀ ℝ := Finsupp.single 0 1

/-- Definitional unfolding of `a2Alpha0`. -/
theorem a2Alpha0_def : a2Alpha0 = Finsupp.single (0 : Fin 2) (1 : ℝ) := (rfl)

/-- The second simple root `α₁ = Finsupp.single 1 1` in type `A₂`. -/
noncomputable def a2Alpha1 : Fin 2 →₀ ℝ := Finsupp.single 1 1

/-- Definitional unfolding of `a2Alpha1`. -/
theorem a2Alpha1_def : a2Alpha1 = Finsupp.single (1 : Fin 2) (1 : ℝ) := (rfl)

/-- The non-simple positive root `α₀ + α₁` in type `A₂`. -/
noncomputable def a2Alpha01 : Fin 2 →₀ ℝ := a2Alpha0 + a2Alpha1

/-- Definitional unfolding of `a2Alpha01`. -/
theorem a2Alpha01_def : a2Alpha01 = a2Alpha0 + a2Alpha1 := (rfl)

/-- The three positive roots `{α₀, α₁, α₀ + α₁}` of the type `A₂` Coxeter system
`TauCeti.permCoxeterSystem 3`. -/
noncomputable def a2PosRoots : Finset (Fin 2 →₀ ℝ) := by
  classical
  exact {a2Alpha0, a2Alpha1, a2Alpha01}

/-- Definitional unfolding of `a2PosRoots`. -/
theorem a2PosRoots_def :
    a2PosRoots = by
      classical
      exact {a2Alpha0, a2Alpha1, a2Alpha01} := (rfl)

/-- Membership characterization of `a2PosRoots`. -/
@[simp, grind =]
theorem mem_a2PosRoots_iff (v : Fin 2 →₀ ℝ) :
    v ∈ a2PosRoots ↔ v = a2Alpha0 ∨ v = a2Alpha1 ∨ v = a2Alpha01 := by
  classical
  simp [a2PosRoots_def]

private lemma a2Alpha_pairwise_ne :
    a2Alpha0 ≠ a2Alpha1 ∧ a2Alpha0 ≠ a2Alpha01 ∧ a2Alpha1 ≠ a2Alpha01 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := Finsupp.ext_iff.mp h 0
    simp [a2Alpha0, a2Alpha1] at this
  · have := Finsupp.ext_iff.mp h 1
    simp [a2Alpha0, a2Alpha01, a2Alpha1] at this
  · have := Finsupp.ext_iff.mp h 0
    simp [a2Alpha0, a2Alpha01, a2Alpha1] at this

/-- `a2PosRoots` contains exactly `3` positive roots. -/
theorem card_a2PosRoots : a2PosRoots.card = 3 := by
  classical
  obtain ⟨h01, h02, h12⟩ := a2Alpha_pairwise_ne
  rw [a2PosRoots_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · exact fun h => h12 (Finset.mem_singleton.mp h)
  · simp [h01, h02]

/-- Separating open-chamber linear functional `![1, 2]` on `Fin 2 →₀ ℝ` taking distinct values
`1, 2, 3, -1, -2, -3` on the six geometric roots of type `A₂`. -/
noncomputable def a2WeightFunctional : Module.Dual ℝ (Fin 2 →₀ ℝ) :=
  Finsupp.linearCombination ℝ ![1, 2]

/-- Definitional unfolding of `a2WeightFunctional`. -/
theorem a2WeightFunctional_def :
    a2WeightFunctional = Finsupp.linearCombination ℝ ![1, 2] := (rfl)

/-- Evaluation of `a2WeightFunctional` on `Finsupp.single i c`. -/
@[simp, grind =]
theorem a2WeightFunctional_single (i : Fin 2) (c : ℝ) :
    a2WeightFunctional (Finsupp.single i c) = c * ![1, 2] i := by
  rw [a2WeightFunctional_def, Finsupp.linearCombination_single, smul_eq_mul]

/-- `a2WeightFunctional` lies in the canonical open fundamental chamber of `A₂`. -/
theorem a2WeightFunctional_mem_openFundamentalChamber :
    a2WeightFunctional ∈ (TauCeti.permCoxeterSystem 3).openFundamentalChamber := by
  rw [CoxeterSystem.mem_openFundamentalChamber]
  intro i
  fin_cases i <;> simp

private lemma a2WeightFunctional_values :
    a2WeightFunctional a2Alpha0 = 1 ∧
      a2WeightFunctional a2Alpha1 = 2 ∧
      a2WeightFunctional a2Alpha01 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [a2Alpha0_def]
  · simp [a2Alpha1_def]
  · simp [a2Alpha01_def, a2Alpha0_def, a2Alpha1_def]; norm_num

private lemma geometricReflection_A2_step0 :
    let M := CoxeterMatrix.A 2
    M.geometricReflection 0 a2Alpha0 = -a2Alpha0 ∧
      M.geometricReflection 0 a2Alpha1 = a2Alpha01 ∧
      M.geometricReflection 0 a2Alpha01 = a2Alpha1 := by
  intro M
  have hm01 : M 0 1 = 3 := TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)
  have hcos : 2 * Real.cos (Real.pi / (M 0 1 : ℕ)) = 1 := by
    rw [hm01]
    norm_num [Real.cos_pi_div_three]
  have hr0 : M.geometricReflection 0 a2Alpha0 = -a2Alpha0 :=
    M.geometricReflection_apply_single_self 0
  have hr1 : M.geometricReflection 0 a2Alpha1 = a2Alpha01 := by
    have hp := M.geometricReflection_apply_pair 0 1 0 1
    rw [hcos] at hp
    simp only [zero_smul, one_smul, zero_add, mul_one, sub_zero] at hp
    exact hp
  have hr01 : M.geometricReflection 0 a2Alpha01 = a2Alpha1 := by
    rw [a2Alpha01_def, map_add, hr0, hr1, a2Alpha01_def]
    module
  exact ⟨hr0, hr1, hr01⟩

private lemma geometricReflection_A2_step1 :
    let M := CoxeterMatrix.A 2
    M.geometricReflection 1 a2Alpha0 = a2Alpha01 ∧
      M.geometricReflection 1 a2Alpha1 = -a2Alpha1 ∧
      M.geometricReflection 1 a2Alpha01 = a2Alpha0 := by
  intro M
  have hm10 : M 1 0 = 3 := TauCeti.coxeterMatrixA_eq_three (Or.inr rfl)
  have hcos : 2 * Real.cos (Real.pi / (M 1 0 : ℕ)) = 1 := by
    rw [hm10]
    norm_num [Real.cos_pi_div_three]
  have hr1 : M.geometricReflection 1 a2Alpha1 = -a2Alpha1 :=
    M.geometricReflection_apply_single_self 1
  have hr0 : M.geometricReflection 1 a2Alpha0 = a2Alpha01 := by
    have hp := M.geometricReflection_apply_pair 1 0 0 1
    rw [zero_smul, one_smul, zero_add, mul_one, sub_zero, hcos, one_smul] at hp
    change M.geometricReflection 1 a2Alpha0 = a2Alpha1 + a2Alpha0 at hp
    rw [hp, a2Alpha01_def, add_comm]
  have hr01 : M.geometricReflection 1 a2Alpha01 = a2Alpha0 := by
    rw [a2Alpha01_def, map_add, hr0, hr1, a2Alpha01_def]
    module
  exact ⟨hr0, hr1, hr01⟩

/-- The non-simple root `α₀ + α₁` in type `A₂` has unit norm under `M.geometricForm`. -/
theorem geometricForm_a2Alpha01_eq_one :
    (CoxeterMatrix.A 2).geometricForm a2Alpha01 a2Alpha01 = 1 := by
  set M := CoxeterMatrix.A 2
  have hm01 : M 0 1 = 3 := TauCeti.coxeterMatrixA_eq_three (i := (0 : Fin 2)) (j := 1) (Or.inl rfl)
  have hm10 : M 1 0 = 3 := TauCeti.coxeterMatrixA_eq_three (i := (1 : Fin 2)) (j := 0) (Or.inr rfl)
  have h01 : M.geometricForm a2Alpha0 a2Alpha1 = -(1 / 2 : ℝ) := by
    rw [a2Alpha0_def, a2Alpha1_def, M.geometricForm_single_single, hm01]
    norm_num [Real.cos_pi_div_three]
  have h10 : M.geometricForm a2Alpha1 a2Alpha0 = -(1 / 2 : ℝ) := by
    rw [a2Alpha1_def, a2Alpha0_def, M.geometricForm_single_single, hm10]
    norm_num [Real.cos_pi_div_three]
  have h00 : M.geometricForm a2Alpha0 a2Alpha0 = 1 := M.geometricForm_single_self 0
  have h11 : M.geometricForm a2Alpha1 a2Alpha1 = 1 := M.geometricForm_single_self 1
  simp only [a2Alpha01_def, map_add, LinearMap.add_apply, h00, h01, h10, h11]
  ring

/-- Rank-2 dihedral-coefficient evaluation of `s₀ * s₁` on `α₀` in `TauCeti.permCoxeterSystem 3`
gives `α₁`, matching the 120-degree rotation on the `A₂` root plane. -/
theorem geometricRepresentation_permThree_coxeter_alpha0 :
    (TauCeti.permCoxeterSystem 3).geometricRepresentation
        ((TauCeti.permCoxeterSystem 3).simple 0 * (TauCeti.permCoxeterSystem 3).simple 1)
        a2Alpha0 = a2Alpha1 := by
  let cs := TauCeti.permCoxeterSystem 3
  have hword : cs.simple 0 * cs.simple 1 =
      cs.wordProd (CoxeterSystem.alternatingWord 0 1 2) := by
    rw [CoxeterSystem.wordProd]
    simpa using (TauCeti.prod_map_alternatingWord_two cs.simple 0 1).symm
  have hrep := cs.geometricRepresentation_alternatingWord 0 1 2
  have hm01 : CoxeterMatrix.A 2 0 1 = 3 :=
    TauCeti.coxeterMatrixA_eq_three (i := (0 : Fin 2)) (j := 1) (Or.inl rfl)
  have hc2 : (CoxeterMatrix.A 2).dihedralCoeff 0 1 2 = 1 := by
    rw [(CoxeterMatrix.A 2).dihedralCoeff_add_two 0 1 0,
      (CoxeterMatrix.A 2).dihedralCoeff_one, (CoxeterMatrix.A 2).dihedralCoeff_zero, hm01]
    norm_num [Real.cos_pi_div_three]
  have hc3 : (CoxeterMatrix.A 2).dihedralCoeff 0 1 3 = 0 := by
    rw [(CoxeterMatrix.A 2).dihedralCoeff_add_two 0 1 1, hc2,
      (CoxeterMatrix.A 2).dihedralCoeff_one, hm01]
    norm_num [Real.cos_pi_div_three]
  rw [hword, a2Alpha0_def]
  change cs.geometricRepresentation (cs.wordProd (CoxeterSystem.alternatingWord 0 1 2))
      (Finsupp.single 0 1) = a2Alpha1
  rw [hrep]
  simp [hc2, hc3, a2Alpha1_def]

/-- Complete classification of the geometric roots of `TauCeti.permCoxeterSystem 3` (type `A₂`):
the root system consists of exactly the six vectors `±α₀`, `±α₁`, `±(α₀ + α₁)`. -/
theorem mem_geometricRoots_permThree_iff (v : Fin 2 →₀ ℝ) :
    v ∈ (TauCeti.permCoxeterSystem 3).geometricRoots ↔
      v = a2Alpha0 ∨ v = a2Alpha1 ∨ v = a2Alpha01 ∨
        v = -a2Alpha0 ∨ v = -a2Alpha1 ∨ v = -a2Alpha01 := by
  let cs := TauCeti.permCoxeterSystem 3
  obtain ⟨r00, r01, r02⟩ := geometricReflection_A2_step0
  obtain ⟨r10, r11, r12⟩ := geometricReflection_A2_step1
  let S : Set (Fin 2 →₀ ℝ) :=
    {a2Alpha0, a2Alpha1, a2Alpha01, -a2Alpha0, -a2Alpha1, -a2Alpha01}
  have hS_closed : ∀ (w : Equiv.Perm (Fin 3)) {x : Fin 2 →₀ ℝ},
      x ∈ S → cs.geometricRepresentation w x ∈ S := by
    intro w
    induction w using cs.simple_induction with
    | simple i =>
      intro x hx
      rw [cs.geometricRepresentation_simple]
      change (CoxeterMatrix.A 2).geometricReflection i x ∈ S
      fin_cases i
      · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [S, map_neg, r00, r01, r02]
      · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [S, map_neg, r10, r11, r12]
    | one => intro x hx; simpa using hx
    | mul w₁ w₂ ih₁ ih₂ =>
      intro x hx
      rw [map_mul, mul_apply_eq_comp]
      exact ih₁ (ih₂ hx)
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨w, i, rfl⟩ := cs.mem_geometricRoots.mp hv
    have hiS : Finsupp.single i (1 : ℝ) ∈ S := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hmem := hS_closed w hiS
    simpa [S] using hmem
  · rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cs.single_mem_geometricRoots 0
    · exact cs.single_mem_geometricRoots 1
    · rw [← r01, ← cs.geometricRepresentation_simple 0]
      exact cs.mem_geometricRoots.mpr ⟨cs.simple 0, 1, rfl⟩
    · rw [← r00, ← cs.geometricRepresentation_simple 0]
      exact cs.mem_geometricRoots.mpr ⟨cs.simple 0, 0, rfl⟩
    · rw [← r11, ← cs.geometricRepresentation_simple 1]
      exact cs.mem_geometricRoots.mpr ⟨cs.simple 1, 1, rfl⟩
    · have hneg01 : cs.geometricRepresentation (cs.simple 0 * cs.simple 1)
          (Finsupp.single 1 1) = -a2Alpha01 := by
        rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
          cs.geometricRepresentation_simple]
        change (CoxeterMatrix.A 2).geometricReflection 0
          ((CoxeterMatrix.A 2).geometricReflection 1 a2Alpha1) = -a2Alpha01
        rw [r11, map_neg, r01]
      rw [← hneg01]
      exact cs.mem_geometricRoots.mpr ⟨cs.simple 0 * cs.simple 1, 1, rfl⟩

/-- Complete classification of the positive geometric roots of `TauCeti.permCoxeterSystem 3`:
they are precisely the elements of `a2PosRoots`. -/
theorem mem_posGeometricRoots_permThree_iff (v : Fin 2 →₀ ℝ) :
    (v ∈ (TauCeti.permCoxeterSystem 3).geometricRoots ∧ 0 < v) ↔ v ∈ a2PosRoots := by
  have hpos0 : 0 < a2Alpha0 :=
    lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one)
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hpos1 : 0 < a2Alpha1 :=
    lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one)
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hpos01 : 0 < a2Alpha01 := add_pos hpos0 hpos1
  rw [mem_geometricRoots_permThree_iff, mem_a2PosRoots_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hv, hpos⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hpos (lt_asymm (neg_lt_zero.mpr hpos0))
    · exact absurd hpos (lt_asymm (neg_lt_zero.mpr hpos1))
    · exact absurd hpos (lt_asymm (neg_lt_zero.mpr hpos01))
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, hpos0⟩
    · exact ⟨Or.inr (Or.inl rfl), hpos1⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hpos01⟩

private lemma a2WeightFunctional_inj_on_roots {γ₁ γ₂ : Fin 2 →₀ ℝ}
    (h1 : γ₁ = a2Alpha0 ∨ γ₁ = a2Alpha1 ∨ γ₁ = a2Alpha01 ∨
      γ₁ = -a2Alpha0 ∨ γ₁ = -a2Alpha1 ∨ γ₁ = -a2Alpha01)
    (h2 : γ₂ = a2Alpha0 ∨ γ₂ = a2Alpha1 ∨ γ₂ = a2Alpha01 ∨
      γ₂ = -a2Alpha0 ∨ γ₂ = -a2Alpha1 ∨ γ₂ = -a2Alpha01)
    (heq : a2WeightFunctional γ₁ = a2WeightFunctional γ₂) : γ₁ = γ₂ := by
  obtain ⟨hv0, hv1, hv01⟩ := a2WeightFunctional_values
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_neg, hv0, hv1, hv01] at heq <;>
    first | rfl | linarith

/-- For every `w : Equiv.Perm (Fin 3)`, the map `β ↦ a2WeightFunctional (ρ(w⁻¹) β)` is
injective on the entire geometric root system `(TauCeti.permCoxeterSystem 3).geometricRoots`. -/
theorem injOn_a2WeightFunctional_geometricRoots (w : Equiv.Perm (Fin 3)) :
    Set.InjOn
      (fun β => a2WeightFunctional ((TauCeti.permCoxeterSystem 3).geometricRepresentation w⁻¹ β))
      (TauCeti.permCoxeterSystem 3).geometricRoots := by
  let cs := TauCeti.permCoxeterSystem 3
  intro β₁ hβ₁ β₂ hβ₂ heq
  have hγ₁ := (mem_geometricRoots_permThree_iff _).mp
    ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ₁)
  have hγ₂ := (mem_geometricRoots_permThree_iff _).mp
    ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ₂)
  have hγ_eq := a2WeightFunctional_inj_on_roots hγ₁ hγ₂ heq
  have hinv := congrArg (cs.geometricRepresentation w) hγ_eq
  simpa using hinv

/-- For every `w : Equiv.Perm (Fin 3)`, the `(-1)`-sign count of `a2WeightFunctional` over the
`w⁻¹`-translated `A₂` positive roots equals the Coxeter length
`(TauCeti.permCoxeterSystem 3).length w`. -/
theorem signCount_a2PosRoots_neg_eq_length (w : Equiv.Perm (Fin 3)) :
    Finset.signCount
        (rootSignEvalSet (TauCeti.permCoxeterSystem 3) a2WeightFunctional a2PosRoots w)
        (fun _ : Fin 1 => Polynomial.X) (fun _ => (-1 : SignType)) =
      (TauCeti.permCoxeterSystem 3).length w := by
  refine signCount_rootSignEvalSet_neg_eq_length (TauCeti.permCoxeterSystem 3)
    a2WeightFunctional_mem_openFundamentalChamber mem_posGeometricRoots_permThree_iff w ?_
  refine (injOn_a2WeightFunctional_geometricRoots w).mono ?_
  intro β hβ
  exact ((mem_posGeometricRoots_permThree_iff β).mpr hβ).1

private lemma permThree_simple0_eq :
    (TauCeti.permCoxeterSystem 3).simple 0 = Equiv.swap (0 : Fin 3) 1 := by
  rw [TauCeti.permCoxeterSystem_simple, transposition_eq_swap_castSucc_succ]
  rfl

private lemma permThree_simple1_eq :
    (TauCeti.permCoxeterSystem 3).simple 1 = Equiv.swap (1 : Fin 3) 2 := by
  rw [TauCeti.permCoxeterSystem_simple, transposition_eq_swap_castSucc_succ]
  rfl

private lemma permThree_eq_of_card_inversion (x : Equiv.Perm (Fin 3))
    (hx : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧ x p.2 < x p.1).card = 1 ∨
      (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧ x p.2 < x p.1).card = 3) :
    x = Equiv.swap (0 : Fin 3) 1 ∨ x = Equiv.swap 1 2 ∨ x = Equiv.swap 0 2 := by
  revert x hx
  decide

private lemma permThree_braid_eq :
    let cs := TauCeti.permCoxeterSystem 3
    cs.simple 0 * cs.simple 1 * cs.simple 0 = cs.simple 1 * cs.simple 0 * cs.simple 1 := by
  intro cs
  have hpow : (cs.simple 0 * cs.simple 1) ^ 3 = 1 := by
    have h0 := cs.simple_mul_simple_pow (0 : Fin 2) 1
    have hm : CoxeterMatrix.A (3 - 1) 0 1 = 3 :=
      TauCeti.coxeterMatrixA_eq_three (i := (0 : Fin 2)) (j := 1) (Or.inl rfl)
    rwa [hm] at h0
  have hcomm := (cs.wordProd_alternatingWord_eq_comm_iff 0 1 3).mpr hpow
  have h01 : cs.wordProd (CoxeterSystem.alternatingWord 0 1 3) =
      cs.simple 1 * cs.simple 0 * cs.simple 1 := by
    rw [CoxeterSystem.wordProd]
    simpa using TauCeti.prod_map_alternatingWord_three cs.simple 0 1
  have h10 : cs.wordProd (CoxeterSystem.alternatingWord 1 0 3) =
      cs.simple 0 * cs.simple 1 * cs.simple 0 := by
    rw [CoxeterSystem.wordProd]
    simpa using TauCeti.prod_map_alternatingWord_three cs.simple 1 0
  rw [← h01, ← h10, hcomm]

/-- Complete Hurwitz-orbit classification of the reduced reflection tuples of the Coxeter
element `c = s₀ * s₁` in `TauCeti.permCoxeterSystem 3`: there are exactly three reduced
reflection tuples `![s₀, s₁]`, `![s₀ * s₁ * s₀, s₀]`, and `![s₁, s₀ * s₁ * s₀]`, all
Hurwitz-equivalent. -/
theorem isReducedReflectionTuple_a2_coxeter_orbit :
    let cs := TauCeti.permCoxeterSystem 3
    let s₀ := cs.simple 0
    let s₁ := cs.simple 1
    let t₀₁ := s₀ * s₁ * s₀
    let c := s₀ * s₁
    cs.IsReducedReflectionTuple c ![s₀, s₁] ∧
      cs.IsReducedReflectionTuple c ![t₀₁, s₀] ∧
      cs.IsReducedReflectionTuple c ![s₁, t₀₁] ∧
      PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv ![s₀, s₁] ![t₀₁, s₀] ∧
      PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv ![t₀₁, s₀] ![s₁, t₀₁] ∧
      (∀ t : Fin 2 → Equiv.Perm (Fin 3),
        cs.IsReducedReflectionTuple c t ↔
          t = ![s₀, s₁] ∨ t = ![t₀₁, s₀] ∨ t = ![s₁, t₀₁]) := by
  intro cs s₀ s₁ t₀₁ c
  have hc : cs.IsCoxeterElement c := by
    refine cs.isCoxeterElement_iff.mpr ⟨[0, 1], by decide, fun i => by fin_cases i <;> decide, ?_⟩
    simp [c, s₀, s₁, cs.wordProd_cons]
  have hlen_c : cs.reflectionLength c = 2 := by
    simpa using cs.reflectionLength_eq_card_of_isCoxeterElement hc
  have ht01_refl : cs.IsReflection t₀₁ := ⟨s₀, 1, by simp [t₀₁, s₀, s₁]⟩
  have hred01 : cs.IsReducedReflectionTuple c ![s₀, s₁] := by
    refine cs.isReducedReflectionTuple_iff.mpr ⟨cs.isReflectionTuple_iff.mpr fun i => ?_,
      by simp [c], hlen_c.symm⟩
    fin_cases i
    · exact cs.isReflection_simple 0
    · exact cs.isReflection_simple 1
  have hred_t01 : cs.IsReducedReflectionTuple c ![t₀₁, s₀] := by
    refine cs.isReducedReflectionTuple_iff.mpr ⟨cs.isReflectionTuple_iff.mpr fun i => ?_,
      ?_, hlen_c.symm⟩
    · fin_cases i; exacts [ht01_refl, cs.isReflection_simple 0]
    · simp [c, t₀₁, s₀, s₁, mul_assoc]
  have hbraid : s₁ * t₀₁ = c := by
    rw [show t₀₁ = s₁ * s₀ * s₁ from permThree_braid_eq]
    simp [c, s₁, mul_assoc]
  have hred_1t : cs.IsReducedReflectionTuple c ![s₁, t₀₁] := by
    refine cs.isReducedReflectionTuple_iff.mpr ⟨cs.isReflectionTuple_iff.mpr fun i => ?_,
      ?_, hlen_c.symm⟩
    · fin_cases i; exacts [cs.isReflection_simple 1, ht01_refl]
    · simp [hbraid, c]
  have hst0 : strand (n := 2) (0 : Fin 1) = 0 := Fin.ext (by simp [val_strand])
  have hst1 : strandSucc (n := 2) (0 : Fin 1) = 1 := Fin.ext (by simp [val_strandSucc])
  have heq1 : PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv ![s₀, s₁] ![t₀₁, s₀] := by
    refine hurwitzEquiv_iff.mpr ⟨TauCeti.BraidGroup.sigma 0, ?_⟩
    rw [hurwitzHom_sigma_apply]
    funext i
    fin_cases i
    · change hurwitzGenFun 0 ![s₀, s₁] 0 = t₀₁
      rw [← hst0, hurwitzGenFun_strand, hst0, hst1]
      simp [t₀₁, s₀, s₁]
    · change hurwitzGenFun 0 ![s₀, s₁] 1 = s₀
      rw [← hst1, hurwitzGenFun_strandSucc, hst0]
      rfl
  have heq2 : PaperLib.GroupTheory.Braid.HurwitzAction.HurwitzEquiv ![t₀₁, s₀] ![s₁, t₀₁] := by
    refine hurwitzEquiv_iff.mpr ⟨TauCeti.BraidGroup.sigma 0, ?_⟩
    rw [hurwitzHom_sigma_apply]
    funext i
    fin_cases i
    · have hs01 : t₀₁ * s₀ * t₀₁⁻¹ = s₁ := by
        rw [ht01_refl.inv, show t₀₁ = s₀ * s₁ * s₀ from rfl]
        have hbraid' : s₀ * s₁ * s₀ = s₁ * s₀ * s₁ := permThree_braid_eq
        calc (s₀ * s₁ * s₀) * s₀ * (s₀ * s₁ * s₀) = s₀ * s₁ * (s₀ * s₀) * (s₀ * s₁ * s₀) := by
              group
          _ = (s₀ * s₁ * s₀) * s₁ * s₀ := by simp [s₀, mul_assoc]
          _ = (s₁ * s₀ * s₁) * s₁ * s₀ := by rw [hbraid']
          _ = s₁ * s₀ * s₀ := by simp [s₁, mul_assoc]
          _ = s₁ := by simp [s₀]
      change hurwitzGenFun 0 ![t₀₁, s₀] 0 = s₁
      rw [← hst0, hurwitzGenFun_strand, hst0, hst1]
      exact hs01
    · change hurwitzGenFun 0 ![t₀₁, s₀] 1 = t₀₁
      rw [← hst1, hurwitzGenFun_strandSucc, hst0]
      rfl
  refine ⟨hred01, hred_t01, hred_1t, heq1, heq2, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hmem_refl : ∀ r : Equiv.Perm (Fin 3), cs.IsReflection r →
        r = s₀ ∨ r = s₁ ∨ r = t₀₁ := by
      intro r hr
      have ht01_eq : t₀₁ = Equiv.swap (0 : Fin 3) 2 := by
        rw [show t₀₁ = s₀ * s₁ * s₀ from rfl, show s₀ = Equiv.swap 0 1 from permThree_simple0_eq,
          show s₁ = Equiv.swap 1 2 from permThree_simple1_eq]
        decide
      have hr_le : cs.length r ≤ 3 := by
        rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
        have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
            p.1 < p.2 ∧ r p.2 < r p.1) ⊆
            Finset.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2) Finset.univ := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.1
        have hc3 : (Finset.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2) Finset.univ).card = 3 := by
          decide
        exact (Finset.card_le_card hsub).trans_eq hc3
      obtain ⟨k, hk⟩ := hr.odd_length
      have hcases : cs.length r = 1 ∨ cs.length r = 3 := by omega
      rw [TauCeti.permCoxeterSystem_length_eq_card_inversion] at hcases
      rw [show s₀ = Equiv.swap 0 1 from permThree_simple0_eq,
        show s₁ = Equiv.swap 1 2 from permThree_simple1_eq, ht01_eq]
      exact permThree_eq_of_card_inversion r hcases
    obtain ⟨ht_refl, hprod_t, _⟩ := cs.isReducedReflectionTuple_iff.mp ht
    have ht0 : cs.IsReflection (t 0) := (cs.isReflectionTuple_iff.mp ht_refl) 0
    have hprod : t 0 * t 1 = c := by
      simpa [PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd_two] using hprod_t
    have ht1_eq : t 1 = t 0 * c := by
      calc t 1 = (t 0 * t 0) * t 1 := by rw [ht0.mul_self, one_mul]
        _ = t 0 * (t 0 * t 1) := by rw [mul_assoc]
        _ = t 0 * c := by rw [hprod]
    rcases hmem_refl (t 0) ht0 with h0 | h0 | h0
    · left
      funext i; fin_cases i
      · exact h0
      · change t 1 = s₁; rw [ht1_eq, h0]; simp [c, s₀, s₁]
    · right; right
      funext i; fin_cases i
      · exact h0
      · change t 1 = t₀₁; rw [ht1_eq, h0, ← hbraid, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    · right; left
      funext i; fin_cases i
      · exact h0
      · change t 1 = s₀
        rw [ht1_eq, h0]
        calc t₀₁ * c = (s₀ * s₁ * s₀) * (s₀ * s₁) := rfl
          _ = s₀ * s₁ * s₁ := by simp only [mul_assoc, cs.simple_mul_simple_cancel_left, s₀]
          _ = s₀ := by simp [s₁]
  · rcases ht with rfl | rfl | rfl
    · exact hred01
    · exact hred_t01
    · exact hred_1t

/-- The three tuples in the `A₂` Coxeter-element Hurwitz orbit are pairwise distinct, and the
Coxeter element `s₀ * s₁` differs from `1`, `s₀`, and `s₁`. -/
theorem a2_coxeter_orbit_pairwise_ne :
    let cs := TauCeti.permCoxeterSystem 3
    let s₀ := cs.simple 0
    let s₁ := cs.simple 1
    let t₀₁ := s₀ * s₁ * s₀
    ![s₀, s₁] ≠ ![t₀₁, s₀] ∧
      ![t₀₁, s₀] ≠ ![s₁, t₀₁] ∧
      ![s₀, s₁] ≠ ![s₁, t₀₁] ∧
      s₀ * s₁ ≠ s₀ ∧
      s₀ * s₁ ≠ s₁ := by
  intro cs s₀ s₁ t₀₁
  have h01 : s₀ ≠ s₁ := fun h => absurd (cs.simple_injective h) (by decide)
  have hne0 : s₀ * s₁ ≠ s₀ := fun h => by
    have hmul : s₀ * s₁ = s₀ * 1 := by simpa using h
    exact (cs.simple_ne_one 1) (mul_left_cancel hmul)
  have hne1 : s₀ * s₁ ≠ s₁ := fun h => by
    have hmul : s₀ * s₁ = 1 * s₁ := by simpa using h
    exact (cs.simple_ne_one 0) (mul_right_cancel hmul)
  refine ⟨fun h => h01 (congrFun h 1).symm, fun h => ?_, fun h => h01 (congrFun h 0),
    hne0, hne1⟩
  have heq0 : t₀₁ = s₁ := congrFun h 0
  have heq1 : s₀ = t₀₁ := congrFun h 1
  exact h01 (heq1.trans heq0)

/-- The constant identity tuple `(1, ..., 1)` of positive length `n + 1` is never a reflection
tuple in `TauCeti.permCoxeterSystem 3`. -/
theorem not_isReflectionTuple_one_permThree (n : ℕ) :
    ¬ (TauCeti.permCoxeterSystem 3).IsReflectionTuple (n + 1)
      (fun _ : Fin (n + 1) => (1 : Equiv.Perm (Fin 3))) := by
  intro h
  have hr := ((TauCeti.permCoxeterSystem 3).isReflectionTuple_iff.mp h) 0
  exact Nat.not_odd_zero ((TauCeti.permCoxeterSystem 3).length_one ▸ hr.odd_length)

/-- Separation between root-sign inversion count and reflection length at the longest element
`w₀ = s₀ * s₁ * s₀` of `TauCeti.permCoxeterSystem 3`: `w₀` has `signCount (-1) = 3 = length w₀`
and `signSum = -3`, while `reflectionLength w₀ = 1`. -/
theorem signCount_permThree_longest_separation :
    let cs := TauCeti.permCoxeterSystem 3
    let w₀ := cs.simple 0 * cs.simple 1 * cs.simple 0
    cs.IsReflection w₀ ∧
      cs.reflectionLength w₀ = 1 ∧
      cs.length w₀ = 3 ∧
      Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀)
          (fun _ : Fin 1 => Polynomial.X) (fun _ => (-1 : SignType)) = 3 ∧
      Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀)
          (fun _ : Fin 1 => Polynomial.X) (fun _ => (1 : SignType)) = 0 ∧
      Finset.signSum (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀) Polynomial.X = -3 := by
  intro cs w₀
  have hw₀_refl : cs.IsReflection w₀ := ⟨cs.simple 0, 1, by simp [w₀]⟩
  have hw₀_rlen : cs.reflectionLength w₀ = 1 := cs.reflectionLength_of_isReflection hw₀_refl
  have hw₀_swap : w₀ = Equiv.swap (0 : Fin 3) 2 := by
    rw [show w₀ = cs.simple 0 * cs.simple 1 * cs.simple 0 from rfl,
      permThree_simple0_eq, permThree_simple1_eq]
    decide
  have hw₀_len : cs.length w₀ = 3 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, hw₀_swap]
    decide
  have hneg : Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀)
      (fun _ : Fin 1 => Polynomial.X) (fun _ => (-1 : SignType)) = 3 := by
    rw [signCount_a2PosRoots_neg_eq_length w₀, hw₀_len]
  have hsum : Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀)
        (fun _ : Fin 1 => Polynomial.X) (fun _ => (-1 : SignType)) +
      Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀)
        (fun _ : Fin 1 => Polynomial.X) (fun _ => (1 : SignType)) = a2PosRoots.card :=
    signCount_rootSignEvalSet_neg_add_pos_eq_card cs
      a2WeightFunctional_mem_openFundamentalChamber (fun β hβ =>
        ((mem_posGeometricRoots_permThree_iff β).mpr hβ).1) w₀
      ((injOn_a2WeightFunctional_geometricRoots w₀).mono fun β hβ =>
        ((mem_posGeometricRoots_permThree_iff β).mpr hβ).1)
  have hpos : Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀)
      (fun _ : Fin 1 => Polynomial.X) (fun _ => (1 : SignType)) = 0 := by
    have hc := card_a2PosRoots
    omega
  have hssum : Finset.signSum (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀) Polynomial.X =
      -3 := by
    rw [signSum_rootSignEvalSet_eq_signCount_sub, hpos, hneg]
    norm_num
  exact ⟨hw₀_refl, hw₀_rlen, hw₀_len, hneg, hpos, hssum⟩

/-- Concrete type-`A₂` (`TauCeti.permCoxeterSystem 3`) bridge witness combining Coxeter-element
absolute-order properties and `Finset.signCount` root-inversion counts for `c = s₀ * s₁` and
`w₀ = s₀ * s₁ * s₀`. -/
theorem dihedralA2Roots_signCount_witness :
    let cs := TauCeti.permCoxeterSystem 3
    let c := cs.simple 0 * cs.simple 1
    let w₀ := cs.simple 0 * cs.simple 1 * cs.simple 0
    cs.IsCoxeterElement c ∧
      cs.reflectionLength c = 2 ∧
      cs.IsReducedReflectionTuple c ![cs.simple 0, cs.simple 1] ∧
      Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots c)
        (fun _ : Fin 1 => Polynomial.X) (fun _ => (-1 : SignType)) = 2 ∧
      Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots w₀)
        (fun _ : Fin 1 => Polynomial.X) (fun _ => (-1 : SignType)) = 3 ∧
      cs.reflectionLength w₀ = 1 := by
  intro cs c w₀
  obtain ⟨hred01, _, _, _, _, _⟩ := isReducedReflectionTuple_a2_coxeter_orbit
  obtain ⟨_, hw₀_rlen, _, hw₀_neg, _, _⟩ := signCount_permThree_longest_separation
  have hc : cs.IsCoxeterElement c := by
    refine cs.isCoxeterElement_iff.mpr ⟨[0, 1], by decide, fun i => by fin_cases i <;> decide, ?_⟩
    simp [c, cs.wordProd_cons]
  have hc_rlen : cs.reflectionLength c = 2 := by
    simpa using cs.reflectionLength_eq_card_of_isCoxeterElement hc
  have hc_len : cs.length c = 2 := by
    have hred01' : cs.IsReduced [0, 1] := cs.isReduced_of_nodup (by decide)
    simpa [c, cs.wordProd_cons] using hred01'.eq
  have hc_neg : Finset.signCount (rootSignEvalSet cs a2WeightFunctional a2PosRoots c)
      (fun _ : Fin 1 => Polynomial.X) (fun _ => (-1 : SignType)) = 2 := by
    rw [signCount_a2PosRoots_neg_eq_length c, hc_len]
  exact ⟨hc, hc_rlen, hred01, hc_neg, hw₀_neg, hw₀_rlen⟩

end TypeA2Witnesses

end Geometry.TarskiSignCoxeterRootInterop
