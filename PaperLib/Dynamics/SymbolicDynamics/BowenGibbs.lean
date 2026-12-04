module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.SymbolicDynamics.PsiMixing

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Bowen's Proposition 1.14: Gibbs Measures and Exponential $\psi$-Mixing on Primitive SFTs

This module establishes Bowen's Gibbs property, exponential $\psi$-mixing (Bowen's
Proposition 1.14), ergodicity, and Gibbs-measure uniqueness for Ruelle–Perron–Frobenius
equilibrium states of Hölder potentials on primitive finite-alphabet one-sided shifts of finite
type, all proved under standard Lean axioms.

## Main definitions
- `PaperLib.Dynamics.IsGibbsMeasureFor`: Bowen's uniform two-sided Gibbs cylinder-measure
  inequality for a potential `ψ`, pressure `P`, and Gibbs constant `G > 0`.

## Main results
- `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.exists_isGibbsMeasureFor`:
  Gibbs property of Ruelle–Perron–Frobenius equilibrium measures.
- `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.isExpPsiMixing`,
  `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.ergodic_oneSidedMarkovShift`:
  Bowen's Proposition 1.14 (exponential $\psi$-mixing) and ergodicity.
- `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.eq_of_isGibbsMeasureFor`,
  `PaperLib.Dynamics.eq_of_isGibbsMeasureFor`,
  `PaperLib.Dynamics.isExpPsiMixing_of_isGibbsMeasureFor`,
  `PaperLib.Dynamics.ergodic_of_isGibbsMeasureFor`:
  uniqueness, exponential $\psi$-mixing, and ergodicity of shift-invariant Gibbs measures on
  primitive finite-alphabet SFTs.

## References
- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*,
  Lecture Notes in Mathematics 470, Springer, 1975. DOI: `10.1007/bfb0081279`.
- D. Ruelle, *Thermodynamic Formalism: The Mathematical Structure of Equilibrium Statistical
  Mechanics*, Cambridge University Press, 2004. DOI: `10.1017/cbo9780511617546`.
- V. Baladi, *Positive Transfer Operators and Decay of Correlations*,
  World Scientific, 2000. DOI: `10.1142/3657`.
-/

public section

open Dynamics Filter Finset Function MeasureTheory Set
open scoped ENNReal Matrix symmDiff Topology

namespace PaperLib.Dynamics

/-! ### 1. Bowen's Gibbs Property Definition -/

section GibbsDefinition

variable {ι : Type*} [MeasurableSpace ι]

/-- Bowen's Gibbs property for a potential `ψ : OneSidedMarkovSpace T → ℝ`, pressure `P : ℝ`, and
Gibbs constant `G > 0`: for every `n : ℕ` and `x ∈ Σ_T^+`,
`G⁻¹ * exp (S_n ψ (x) - n * P) ≤ (μ [x_0 … x_{n-1}]).toReal ≤ G * exp (S_n ψ (x) - n * P)`. -/
def IsGibbsMeasureFor (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (P G : ℝ)
    (μ : Measure (OneSidedMarkovSpace T)) : Prop :=
  0 < G ∧ ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
    G⁻¹ * Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) - n * P) ≤
      (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ∧
    (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
      G * Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) - n * P)

/-- Definitional unfolding of `PaperLib.Dynamics.IsGibbsMeasureFor`. -/
lemma isGibbsMeasureFor_def (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (P G : ℝ)
    (μ : Measure (OneSidedMarkovSpace T)) :
    IsGibbsMeasureFor T ψ P G μ =
      (0 < G ∧ ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
        G⁻¹ * Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) - n * P) ≤
          (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ∧
        (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
          G * Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) - n * P)) :=
  by rfl

/-- Logical characterization of `PaperLib.Dynamics.IsGibbsMeasureFor`. -/
lemma isGibbsMeasureFor_iff {T : ι → ι → Prop} {ψ : OneSidedMarkovSpace T → ℝ} {P G : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} :
    IsGibbsMeasureFor T ψ P G μ ↔
      0 < G ∧ ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
        G⁻¹ * Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) - n * P) ≤
          (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ∧
        (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
          G * Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) - n * P) :=
  Iff.rfl

end GibbsDefinition

/-! ### 2. Word Prepending, Bounded Distortion, and Cylinder Approximation -/

section WordPrependingHelpers

variable {ι : Type*} {T : ι → ι → Prop}

private def IsAdmissiblePrefix (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) : Prop :=
  (∀ j : Fin n, ∀ hj : j.1 + 1 < n, T (w j) (w ⟨j.1 + 1, hj⟩)) ∧
    ∀ hn : 0 < n, T (w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (x.1 0)

private def prependWord {n : ℕ} (w : Fin n → ι) (x : OneSidedMarkovSpace T)
    (h : IsAdmissiblePrefix T w x) : OneSidedMarkovSpace T :=
  ⟨fun k ↦ if hk : k < n then w ⟨k, hk⟩ else x.1 (k - n), fun k ↦ by
    dsimp only
    by_cases hk1 : k + 1 < n
    · rw [dite_eq_left (Nat.lt_of_succ_lt hk1), dite_eq_left hk1]; exact h.1 ⟨k, by omega⟩ hk1
    · by_cases hk : k < n
      · rw [dite_eq_left hk, dite_eq_right hk1, show k + 1 - n = 0 by omega]
        simpa only [Fin.mk.injEq, show k = n - 1 by omega] using h.2 (by omega)
      · rw [dite_eq_right hk, dite_eq_right hk1, show k + 1 - n = (k - n) + 1 by omega]
        exact x.2 (k - n)⟩

private lemma prependWord_val_lt {n : ℕ} (w : Fin n → ι) (x : OneSidedMarkovSpace T)
    (h : IsAdmissiblePrefix T w x) {k : ℕ} (hk : k < n) :
    (prependWord w x h).1 k = w ⟨k, hk⟩ := by simp [prependWord, hk]

private lemma prependWord_val_ge {n : ℕ} (w : Fin n → ι) (x : OneSidedMarkovSpace T)
    (h : IsAdmissiblePrefix T w x) {k : ℕ} (hk : n ≤ k) :
    (prependWord w x h).1 k = x.1 (k - n) := by simp [prependWord, not_lt.mpr hk]

private lemma prependWord_mem_cylinder {n : ℕ} (w : Fin n → ι) (x : OneSidedMarkovSpace T)
    (h : IsAdmissiblePrefix T w x) :
    prependWord w x h ∈ oneSidedCylinder T w := fun j ↦ prependWord_val_lt w x h j.2

private lemma shift_iterate_prependWord {n : ℕ} (w : Fin n → ι) (x : OneSidedMarkovSpace T)
    (h : IsAdmissiblePrefix T w x) :
    (oneSidedMarkovShift T)^[n] (prependWord w x h) = x :=
  Subtype.ext <| funext fun k ↦ by
    rw [oneSidedMarkovShift_iterate_val_apply, prependWord_val_ge w x h (Nat.le_add_left n k),
      Nat.add_sub_cancel]

private lemma oneSidedAgreesUpTo_prependWord {n k : ℕ} {w : Fin n → ι}
    {x y : OneSidedMarkovSpace T} (hx : IsAdmissiblePrefix T w x) (hy : IsAdmissiblePrefix T w y)
    (hxy : OneSidedAgreesUpTo k x y) :
    OneSidedAgreesUpTo (n + k) (prependWord w x hx) (prependWord w y hy) := fun r hr ↦ by
  by_cases hrn : r < n
  · rw [prependWord_val_lt w x hx hrn, prependWord_val_lt w y hy hrn]
  · rw [prependWord_val_ge w x hx (not_lt.mp hrn), prependWord_val_ge w y hy (not_lt.mp hrn)]
    exact hxy (r - n) (by omega)

private def birkhoffSum (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace T) : ℝ :=
  ∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)

private lemma abs_birkhoffSum_sub_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) {n k : ℕ}
    {x y : OneSidedMarkovSpace T} (hxy : OneSidedAgreesUpTo (n + k) x y) :
    |birkhoffSum T ψ n x - birkhoffSum T ψ n y| ≤
      (oneSidedHolderSeminorm ρ ψ / (1 - ρ)) * ρ ^ (k + 1) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range n, (ψ ((oneSidedMarkovShift T)^[j] x) -
        ψ ((oneSidedMarkovShift T)^[j] y))|
        ≤ ∑ j ∈ Finset.range n, |ψ ((oneSidedMarkovShift T)^[j] x) -
            ψ ((oneSidedMarkovShift T)^[j] y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, oneSidedHolderSeminorm ρ ψ * ρ ^ (n + k - j) :=
          Finset.sum_le_sum fun j hj ↦ abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ fun r hr ↦ by
            rw [Finset.mem_range] at hj
            rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
            exact hxy (r + j) (by omega)
    _ = oneSidedHolderSeminorm ρ ψ * (ρ ^ (k + 1) * ∑ r ∈ Finset.range n, ρ ^ r) := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h
            rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp at h; omega
          · intro r hr; rw [Finset.mem_coe, Finset.mem_range] at hr
            exact ⟨n - 1 - r, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
          · intro j hj; rw [Finset.mem_range] at hj; rw [← pow_add]; congr 1; omega
    _ ≤ oneSidedHolderSeminorm ρ ψ * (ρ ^ (k + 1) * (1 - ρ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0.le _))
            (oneSidedHolderSeminorm_nonneg hρ0 ψ)
          rw [geom_sum_eq hρ1.ne n, show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) by
            have := h1ρ.ne'; have : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne; field_simp; ring,
            inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0.le n]) h1ρ.le
    _ = (oneSidedHolderSeminorm ρ ψ / (1 - ρ)) * ρ ^ (k + 1) := by ring

private lemma sftTransferOp_iterate_eq_branch [Fintype ι] (ψ : OneSidedMarkovSpace T → ℝ)
    (n : ℕ) (φ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[n] φ x =
      (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[n] φ x := by
  induction n generalizing φ x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sftTransferOp_apply,
      show (sftTransferOp T ψ)^[k] φ =
        (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] φ from funext (ih φ)]

private lemma sftTransferOp_iterate_indicator_cylinder [Fintype ι]
    (ψ φ : OneSidedMarkovSpace T → ℝ) {n : ℕ} (w : Fin n → ι) (x : OneSidedMarkovSpace T)
    [Decidable (IsAdmissiblePrefix T w x)] :
    (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator φ) x =
      if hx : IsAdmissiblePrefix T w x then
        Real.exp (birkhoffSum T ψ n (prependWord w x hx)) * φ (prependWord w x hx)
      else 0 := by
  classical
  induction n generalizing φ x with
  | zero =>
    have htriv : IsAdmissiblePrefix T w x := ⟨fun j ↦ Fin.elim0 j, fun hn ↦ absurd hn (lt_irrefl 0)⟩
    have hpre : prependWord w x htriv = x := Subtype.ext <| funext fun k ↦ by simp [prependWord]
    rw [Function.iterate_zero_apply, Set.indicator_of_mem (fun j ↦ Fin.elim0 j), dite_eq_left htriv,
      birkhoffSum, Finset.sum_range_zero, Real.exp_zero, one_mul, hpre]
  | succ m ih =>
    let w' : Fin m → ι := fun j ↦ w j.castSucc; let a : ι := w ⟨m, Nat.lt_succ_self m⟩
    rw [congrFun (Function.iterate_succ_apply' (sftTransferOp T ψ) m _) x, sftTransferOp_def,
      show (oneSidedCylinder T w).indicator φ =
          (oneSidedCylinder T w').indicator (fun y ↦ if y.1 m = a then φ y else 0) by
        ext y
        by_cases hy : y ∈ oneSidedCylinder T w
        · simp [hy, show y ∈ oneSidedCylinder T w' from fun j ↦ hy j.castSucc,
            hy ⟨m, Nat.lt_succ_self m⟩, a]
        · by_cases hy' : y ∈ oneSidedCylinder T w'
          · have hne : y.1 m ≠ a := fun hm ↦ hy fun j ↦ if hjm : j.1 < m then hy' ⟨j.1, hjm⟩
              else by
                have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
                rw [hjeq]; exact hm
            simp [hy, hy', hne]
          · simp [hy, hy'], Finset.sum_eq_single a]
    · by_cases ha : T a (x.1 0)
      · rw [dite_eq_left ha, ih _ w' (oneSidedMarkovCons a x ha)]
        have hadm_iff : IsAdmissiblePrefix T w' (oneSidedMarkovCons a x ha) ↔
            IsAdmissiblePrefix T w x := ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ by
            by_cases hjm : j.1 + 1 < m
            · exact h1 ⟨j.1, Nat.lt_of_succ_lt hjm⟩ hjm
            · have hm0 : 0 < m := by omega
              have h2m := h2 hm0; rw [oneSidedMarkovCons_val_zero] at h2m
              have hjeq1 : w j = w' ⟨m - 1, Nat.sub_lt hm0 zero_lt_one⟩ :=
                congrArg w (Fin.ext (by dsimp; omega))
              have hjeq2 : w ⟨j.1 + 1, hj⟩ = a := congrArg w (Fin.ext (by dsimp; omega))
              rw [hjeq1, hjeq2]; exact h2m,
          fun _ ↦ by rw [show (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ : Fin (m + 1))
            = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp)]; exact ha⟩,
          fun ⟨h1, _⟩ ↦ ⟨fun j hj ↦ h1 j.castSucc (Nat.lt_succ_of_lt hj), fun hm0 ↦ by
            rw [oneSidedMarkovCons_val_zero]
            have hlt : m - 1 + 1 < m + 1 := by omega
            have h := h1 (⟨m - 1, Nat.sub_lt hm0 zero_lt_one⟩ : Fin m).castSucc hlt
            have h2 : (⟨(⟨m - 1, Nat.sub_lt hm0 zero_lt_one⟩ : Fin m).castSucc.1 + 1, hlt⟩ :
                Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
            rwa [h2] at h⟩⟩
        by_cases hx' : IsAdmissiblePrefix T w' (oneSidedMarkovCons a x ha)
        · have hx := hadm_iff.mp hx'; rw [dite_eq_left hx', dite_eq_left hx]
          have hpre_eq : prependWord w' (oneSidedMarkovCons a x ha) hx' = prependWord w x hx :=
            Subtype.ext <| funext fun k ↦ by
              by_cases hkm : k < m
              · rw [prependWord_val_lt _ _ _ hkm, prependWord_val_lt _ _ _ (Nat.lt_succ_of_lt hkm)]
                rfl
              · by_cases hkm1 : k = m
                · subst hkm1; rw [prependWord_val_ge _ _ _ le_rfl, Nat.sub_self,
                    oneSidedMarkovCons_val_zero, prependWord_val_lt _ _ _ (Nat.lt_succ_self k)]
                · rw [prependWord_val_ge _ _ _ (by omega), prependWord_val_ge _ _ _ (by omega),
                    show k - m = (k - (m + 1)) + 1 by omega, oneSidedMarkovCons_val_succ]
          rw [ite_eq_left (by rw [prependWord_val_ge _ _ _ le_rfl, Nat.sub_self,
              oneSidedMarkovCons_val_zero]), hpre_eq, ← mul_assoc, ← Real.exp_add]
          congr 2; rw [birkhoffSum, birkhoffSum, Finset.sum_range_succ, add_comm, ← hpre_eq,
            shift_iterate_prependWord]
        · rw [dite_eq_right hx', dite_eq_right (fun h ↦ hx' (hadm_iff.mpr h)), mul_zero]
      · have hnot : ¬ IsAdmissiblePrefix T w x := fun hx ↦ ha <| by
          have h2 := hx.2 (Nat.succ_pos m)
          rwa [show (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ : Fin (m + 1)) =
            ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp)] at h2
        rw [dite_eq_right ha, dite_eq_right hnot]
    · intro b _ hba
      by_cases hb : T b (x.1 0)
      · rw [dite_eq_left hb, ih _ w' (oneSidedMarkovCons b x hb)]
        by_cases hxb : IsAdmissiblePrefix T w' (oneSidedMarkovCons b x hb)
        · rw [dite_eq_left hxb]
          have hne : (prependWord w' (oneSidedMarkovCons b x hb) hxb).1 m ≠ a := by
            rw [prependWord_val_ge _ _ _ le_rfl, Nat.sub_self, oneSidedMarkovCons_val_zero]
            exact hba
          rw [ite_eq_right hne, mul_zero, mul_zero]
        · rw [dite_eq_right hxb, mul_zero]
      · rw [dite_eq_right hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Symmetric-difference approximation of any measurable set in `OneSidedMarkovSpace T` by a
union of equal-length cylinders, via `exists_measure_symmDiff_lt_of_generateFrom_isSetRing`. -/
private lemma exists_cylinderUnion_symmDiff_lt [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure (OneSidedMarkovSpace T)) [IsFiniteMeasure μ]
    {E : Set (OneSidedMarkovSpace T)} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (S : Set (Fin n → ι)),
      (μ (E ∆ (⋃ w ∈ S, oneSidedCylinder T w))).toReal < ε := by
  let Alg : Set (Set (OneSidedMarkovSpace T)) :=
    {A | ∃ (n : ℕ) (S : Set (Fin n → ι)), A = ⋃ w ∈ S, oneSidedCylinder T w}
  have hAlg_ring : IsSetRing Alg := by
    refine ⟨⟨0, ∅, by simp⟩, ?_, ?_⟩
    · intro A₁ A₂ hA₁ hA₂
      obtain ⟨n₁, S₁, rfl⟩ := hA₁; obtain ⟨n₂, S₂, rfl⟩ := hA₂
      refine ⟨max n₁ n₂, {u | (fun j : Fin n₁ ↦ u ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩) ∈ S₁
        ∨ (fun j : Fin n₂ ↦ u ⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩) ∈ S₂}, ?_⟩
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, mem_oneSidedCylinder_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim
        (fun ⟨w, hw, hx⟩ ↦ ⟨fun j ↦ x.1 j.1, Or.inl (by rwa [show (fun j : Fin n₁ ↦ x.1 j.1) = w
          from funext hx]), fun _ ↦ rfl⟩)
        (fun ⟨w, hw, hx⟩ ↦ ⟨fun j ↦ x.1 j.1, Or.inr (by rwa [show (fun j : Fin n₂ ↦ x.1 j.1) = w
          from funext hx]), fun _ ↦ rfl⟩),
        fun ⟨u, hu, hx⟩ ↦ hu.elim
          (fun h ↦ Or.inl ⟨_, h, fun j ↦ hx ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩⟩)
          (fun h ↦ Or.inr ⟨_, h, fun j ↦ hx ⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩⟩)⟩
    · intro A₁ A₂ hA₁ hA₂
      obtain ⟨n₁, S₁, rfl⟩ := hA₁; obtain ⟨n₂, S₂, rfl⟩ := hA₂
      refine ⟨max n₁ n₂, {u | (fun j : Fin n₁ ↦ u ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩) ∈ S₁
        ∧ (fun j : Fin n₂ ↦ u ⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩) ∉ S₂}, ?_⟩
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, mem_oneSidedCylinder_iff,
        Set.mem_ofPred_eq, not_exists, not_and]
      refine ⟨fun ⟨⟨w, hw, hx⟩, h2⟩ ↦ ⟨fun j ↦ x.1 j.1, ⟨by rwa [show (fun j : Fin n₁ ↦ x.1 j.1)
        = w from funext hx], fun hm ↦ h2 _ hm fun _ ↦ rfl⟩, fun _ ↦ rfl⟩,
        fun ⟨u, ⟨h1, h2⟩, hx⟩ ↦ ⟨⟨_, h1, fun j ↦ hx ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩⟩,
          fun v hv hxv ↦ h2 <| by
            rwa [show (fun j : Fin n₂ ↦ u ⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩) = v from
              funext fun j ↦ (hx ⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩).symm.trans
                (hxv j)]⟩⟩
  have hgen : (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom Alg :=
    le_antisymm (generateFrom_oneSidedCylinders (T := T) ▸
      MeasurableSpace.generateFrom_mono fun s hs ↦ by
        obtain ⟨n, w, rfl⟩ := hs; exact ⟨n, {w}, by simp⟩)
      (MeasurableSpace.generateFrom_le fun _ ⟨_, S, hr⟩ ↦
        hr ▸ MeasurableSet.biUnion S.to_countable fun w _ ↦ measurableSet_oneSidedCylinder T w)
  have hcov : ∃ D : Set (Set (OneSidedMarkovSpace T)), D.Countable ∧ D ⊆ Alg ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr ⟨0, Set.univ, by
      ext x; simp⟩, by simp⟩
  obtain ⟨A, ⟨n, S, rfl⟩, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    hAlg_ring hcov hgen hE (ENNReal.ofReal_pos.mpr hε)
  refine ⟨n, S, ?_⟩
  rw [symmDiff_comm]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq
    (ENNReal.toReal_ofReal hε.le)

private lemma abs_measure_sub_le_symmDiff [MeasurableSpace ι]
    (μ : Measure (OneSidedMarkovSpace T)) [IsFiniteMeasure μ]
    (X Y : Set (OneSidedMarkovSpace T)) :
    |(μ X).toReal - (μ Y).toReal| ≤ (μ (X ∆ Y)).toReal := by
  classical
  have hsub (A B : Set (OneSidedMarkovSpace T)) :
      (μ A).toReal ≤ (μ B).toReal + (μ (A ∆ B)).toReal := by
    have h1 : μ A ≤ μ B + μ (A ∆ B) :=
      (measure_mono fun x hx ↦ if hb : x ∈ B then Or.inl hb else Or.inr (Or.inl ⟨hx, hb⟩)).trans
        (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hsub X Y], by rw [symmDiff_comm]; linarith [hsub Y X]⟩

end WordPrependingHelpers

/-! ### 3. Gibbs Property and Bowen's Proposition 1.14 from `IsRuelleGibbsEquilibrium` -/

section BowenGibbsFromRuelle

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [TopologicalSpace ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

namespace IsRuelleGibbsEquilibrium

variable (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

omit [MeasurableSingletonClass ι] in
private lemma sftTransferOp_iterate_bdd {f : OneSidedMarkovSpace T → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) (n : ℕ) :
    ∃ B : ℝ, ∀ x, |(sftTransferOp T ψ)^[n] f x| ≤ B := by
  have hBψ := abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential
  induction n with
  | zero => exact hbdd
  | succ r ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨(Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) * max B 0, fun x ↦ ?_⟩
    rw [Function.iterate_succ_apply', sftTransferOp_apply, sftBranchTransferOp_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ a : ι, |branchWeight T (fun y ↦ Real.exp (ψ y)) a x *
          (sftTransferOp T ψ)^[r] f (oneSidedInverseBranch T a x)|
          ≤ ∑ _a : ι, Real.exp (oneSidedSupNorm ψ) * max B 0 := Finset.sum_le_sum fun a _ ↦ by
            by_cases hx : x ∈ oneSidedBranchDomain T a
            · rw [branchWeight_of_mem hx, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hBψ _)))
                ((hB _).trans (le_max_left B 0)) (abs_nonneg _) (Real.exp_pos _).le
            · rw [branchWeight_of_notMem hx, zero_mul, abs_zero]
              exact mul_nonneg (Real.exp_pos _).le (le_max_right B 0)
      _ = (Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) * max B 0 := by simp [mul_assoc]

private lemma integral_sftTransferOp_iterate_m {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f)
    (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) (n : ℕ) :
    ∫ x, (sftTransferOp T ψ)^[n] f x ∂m = lam ^ n * ∫ x, f x ∂m := by
  have hψm : Measurable ψ := H.isOneSidedHolder_potential.measurable H.rho_lt_one
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', H.integral_sftTransferOp_m _
      (measurable_sftTransferOp_iterate hψm hf k) (sftTransferOp_iterate_bdd H hbdd k), ih,
      pow_succ']
    ring

private lemma integral_sftTransferOp_iterate_mul_m {f g : OneSidedMarkovSpace T → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hg_bdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) (n : ℕ) :
    ∫ x, (sftTransferOp T ψ)^[n] f x * g x ∂m =
      lam ^ n * ∫ x, f x * g ((oneSidedMarkovShift T)^[n] x) ∂m := by
  have hpush : ∀ (k : ℕ) (φ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T),
      (sftTransferOp T ψ)^[k] (fun y ↦ φ y * g ((oneSidedMarkovShift T)^[k] y)) x =
        (sftTransferOp T ψ)^[k] φ x * g x := fun k ↦ by
    induction k with
    | zero => intro _ _; simp
    | succ r ih =>
      intro φ x
      have h1 (y) : (sftTransferOp T ψ) (fun z ↦ φ z * g ((oneSidedMarkovShift T)^[r + 1] z)) y =
          sftTransferOp T ψ φ y * g ((oneSidedMarkovShift T)^[r] y) := by
        rw [sftTransferOp_apply, sftTransferOp_apply, sftBranchTransferOp_def,
          sftBranchTransferOp_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hy : y ∈ oneSidedBranchDomain T a
        · rw [Function.iterate_succ_apply, oneSidedMarkovShift_oneSidedInverseBranch hy]; ring
        · simp [branchWeight_of_notMem hy]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show sftTransferOp T ψ (fun z ↦ φ z * g ((oneSidedMarkovShift T)^[r + 1] z)) =
          fun y ↦ sftTransferOp T ψ φ y * g ((oneSidedMarkovShift T)^[r] y) from funext h1]
      exact ih (sftTransferOp T ψ φ) x
  obtain ⟨Bf, hBf⟩ := hf_bdd; obtain ⟨Bg, hBg⟩ := hg_bdd
  rw [show (fun x ↦ (sftTransferOp T ψ)^[n] f x * g x) =
      (sftTransferOp T ψ)^[n] (fun y ↦ f y * g ((oneSidedMarkovShift T)^[n] y)) from
        (funext (hpush n f)).symm]
  exact integral_sftTransferOp_iterate_m H
    (hf.mul (hg.comp ((measurable_oneSidedMarkovShift T).iterate n)))
    ⟨max Bf 0 * max Bg 0, fun y ↦ (abs_mul _ _).trans_le (mul_le_mul
      ((hBf y).trans (le_max_left Bf 0)) ((hBg _).trans (le_max_left Bg 0))
      (abs_nonneg _) (le_max_right Bf 0))⟩ n

private lemma cylinder_inter_eq_integral_transferOp {n m' : ℕ} (k : ℕ) (w : Fin n → ι)
    (v : Fin m' → ι) :
    (ν (oneSidedCylinder T w ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v)).toReal =
      ∫ x, lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] (fun z ↦ lam⁻¹ ^ n *
          (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) z) x *
        (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x ∂m := by
  have _ := H.isProbabilityMeasure_m; have _ := H.isProbabilityMeasure_nu
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  have hCw := measurableSet_oneSidedCylinder T w
  have hCv := measurableSet_oneSidedCylinder T v
  have hInter_m := hCw.inter (((measurable_oneSidedMarkovShift T).iterate (n + k)) hCv)
  have hstep (x) : lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] (fun z ↦ lam⁻¹ ^ n *
        (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) z) x =
      lam⁻¹ ^ (n + k) * (sftTransferOp T ψ)^[n + k] ((oneSidedCylinder T w).indicator h) x := by
    have hsmul : (sftTransferOp T ψ)^[k]
        ((lam⁻¹ ^ n) • (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h)) x =
        lam⁻¹ ^ n * (sftTransferOp T ψ)^[k]
          ((sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h)) x := by
      simp_rw [sftTransferOp_iterate_eq_branch]
      exact sftBranchTransferOp_iterate_smul T (fun y ↦ Real.exp (ψ y)) (lam⁻¹ ^ n) _ k x
    change lam⁻¹ ^ k * (sftTransferOp T ψ)^[k]
      ((lam⁻¹ ^ n) • (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h)) x = _
    rw [hsmul, ← Function.iterate_add_apply, add_comm k n, pow_add]; ring
  simp_rw [hstep, mul_assoc]; rw [integral_const_mul]
  have hfw_bdd : ∃ B : ℝ, ∀ y, |((oneSidedCylinder T w).indicator h) y| ≤ B :=
    ⟨oneSidedSupNorm h, fun y ↦ by
      by_cases hy : y ∈ oneSidedCylinder T w
      · rw [Set.indicator_of_mem hy]
        exact abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc y
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact oneSidedSupNorm_nonneg h⟩
  have hfv_bdd : ∃ B : ℝ, ∀ y, |((oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ))) y| ≤ B :=
    ⟨1, fun y ↦ by by_cases hy : y ∈ oneSidedCylinder T v <;> simp [hy]⟩
  rw [integral_sftTransferOp_iterate_mul_m H (hh_m.indicator hCw)
      (measurable_const.indicator hCv) hfw_bdd hfv_bdd (n + k),
    ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (n + k) H.eigval_pos.ne'), one_mul]
  have hind_prod : (fun y ↦ ((oneSidedCylinder T w).indicator h) y *
      ((oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ))) ((oneSidedMarkovShift T)^[n + k] y)) =
      fun y ↦ h y * (oneSidedCylinder T w ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v).indicator
          (fun _ ↦ (1 : ℝ)) y := by
    ext y
    by_cases hyw : y ∈ oneSidedCylinder T w <;>
      by_cases hyv : (oneSidedMarkovShift T)^[n + k] y ∈ oneSidedCylinder T v <;>
      simp [hyw, hyv]
  rw [hind_prod, ← H.integral_nu_eq, integral_indicator_const _ hInter_m, smul_eq_mul, mul_one,
    Measure.real_def]

private lemma integral_scaled_transferOp_cylinder {n : ℕ} (w : Fin n → ι) :
    ∫ x, lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) x ∂m =
      (ν (oneSidedCylinder T w)).toReal := by
  have _ := H.isProbabilityMeasure_m; have _ := H.isProbabilityMeasure_nu
  have hCw := measurableSet_oneSidedCylinder T w
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  have hfw_bdd : ∃ B : ℝ, ∀ y, |((oneSidedCylinder T w).indicator h) y| ≤ B :=
    ⟨oneSidedSupNorm h, fun y ↦ by
      by_cases hy : y ∈ oneSidedCylinder T w
      · rw [Set.indicator_of_mem hy]
        exact abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc y
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact oneSidedSupNorm_nonneg h⟩
  rw [integral_const_mul, integral_sftTransferOp_iterate_m H (hh_m.indicator hCw) hfw_bdd n,
    ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n H.eigval_pos.ne'), one_mul]
  have hind : (oneSidedCylinder T w).indicator h =
      fun y ↦ h y * (oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ)) y := by
    ext y; by_cases hy : y ∈ oneSidedCylinder T w <;> simp [hy]
  rw [hind, ← H.integral_nu_eq, integral_indicator_const _ hCw, smul_eq_mul, mul_one,
    Measure.real_def]

omit [MeasurableSingletonClass ι] in
private lemma exists_gibbs_constants :
    ∃ (c₀ M₀ D : ℝ), 0 < c₀ ∧ 0 < M₀ ∧ 0 ≤ D ∧
      (∀ x, c₀ ≤ h x ∧ h x ≤ M₀) ∧
      (∀ (n : ℕ) (w : Fin n → ι) (x y : OneSidedMarkovSpace T),
        x ∈ oneSidedCylinder T w → y ∈ oneSidedCylinder T w →
        |birkhoffSum T ψ n x - birkhoffSum T ψ n y| ≤ D) := by
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  let M₀ := max (oneSidedSupNorm h) c₀
  let D := (oneSidedHolderSeminorm ρ ψ / (1 - ρ)) * ρ
  refine ⟨c₀, M₀, D, hc₀, hc₀.trans_le (le_max_right _ _),
    mul_nonneg (div_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos ψ)
      (sub_pos.mpr H.rho_lt_one).le) H.rho_pos.le,
    fun x ↦ ⟨hlo x, ((le_abs_self (h x)).trans
      (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x)).trans (le_max_left _ _)⟩,
    fun n w x y hx hy ↦ ?_⟩
  have hagr : OneSidedAgreesUpTo (n + 0) x y := fun j hj ↦ by
    rw [add_zero] at hj; exact (hx ⟨j, hj⟩).trans (hy ⟨j, hj⟩).symm
  simpa [D] using abs_birkhoffSum_sub_le H.rho_pos H.rho_lt_one H.isOneSidedHolder_potential hagr

private lemma exists_pos_branchDomain_measure [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ a : ι, α₀ ≤ (m (oneSidedBranchDomain T a)).toReal := by
  classical
  have _ := H.isProbabilityMeasure_m
  obtain ⟨p, hp_pos, hp_all⟩ := hprim.exists_pos_pow
  have hne_ι : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero m; exact ⟨x₀.1 0, Finset.mem_univ _⟩
  have hdom_pos (a : ι) : 0 < (m (oneSidedBranchDomain T a)).toReal := by
    have hatom_pos (b : ι) : 0 < (m (oneSidedAtomSet T b)).toReal := by
      let f : OneSidedMarkovSpace T → ℝ := (oneSidedAtomSet T b).indicator (fun _ ↦ (1 : ℝ))
      have hf_m : Measurable f :=
        measurable_const.indicator (measurableSet_oneSidedAtomSet T b)
      have hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B :=
        ⟨1, fun x ↦ by by_cases hx : x ∈ oneSidedAtomSet T b <;> simp [f, hx]⟩
      have hvec := sftBranchTransferOp_iterate_vecMul_bounds (T := T) (ψ := ψ) (f := f)
        (B := oneSidedSupNorm ψ) (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential)
        (vlo := fun c ↦ if c = b then (1 : ℝ) else 0) (vhi := fun c ↦ if c = b then (1 : ℝ) else 0)
        (fun c ↦ by by_cases hcb : c = b <;> simp [hcb])
        (fun c ↦ by by_cases hcb : c = b <;> simp [hcb])
        (fun y ↦ by by_cases hy : y.1 0 = b <;> simp [f, oneSidedAtomSet_def, hy])
        (fun y ↦ by by_cases hy : y.1 0 = b <;> simp [f, oneSidedAtomSet_def, hy]) p
      let m₀ := Finset.univ.inf' hne_ι (fun c ↦ (Matrix.transitionMatrix ℝ T ^ p) b c)
      have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff hne_ι).mpr fun c _ ↦ hp_all b c
      let δ := Real.exp (-(p : ℝ) * oneSidedSupNorm ψ) * m₀
      have hδ : 0 < δ := by positivity
      have hLge (x) : δ ≤ (sftTransferOp T ψ)^[p] f x := by
        rw [sftTransferOp_iterate_eq_branch]
        refine le_trans ?_ (hvec x).1
        rw [show ((fun c : ι ↦ if c = b then (1 : ℝ) else 0) ᵥ*
            Matrix.transitionMatrix ℝ T ^ p) (x.1 0) =
            (Matrix.transitionMatrix ℝ T ^ p) b (x.1 0) by simp [Matrix.vecMul, dotProduct]]
        exact mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun c ↦ (Matrix.transitionMatrix ℝ T ^ p) b c) (Finset.mem_univ _))
          (Real.exp_pos _).le
      obtain ⟨B, hB⟩ := sftTransferOp_iterate_bdd H hf_bdd p
      have hL_int : Integrable ((sftTransferOp T ψ)^[p] f) m :=
        Integrable.of_bound
          (measurable_sftTransferOp_iterate (H.isOneSidedHolder_potential.measurable H.rho_lt_one)
            hf_m p).aestronglyMeasurable B
          (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))
      have hint_ge : δ ≤ ∫ x, (sftTransferOp T ψ)^[p] f x ∂m :=
        (by simp : δ = ∫ _x, δ ∂m) ▸ integral_mono (integrable_const δ) hL_int hLge
      rw [integral_sftTransferOp_iterate_m H hf_m hf_bdd p,
        integral_indicator_const _ (measurableSet_oneSidedAtomSet T b), smul_eq_mul, mul_one,
        Measure.real_def] at hint_ge
      nlinarith [pow_pos H.eigval_pos p]
    have hex_b : ∃ b : ι, T a b := by
      by_contra hno; push Not at hno
      obtain ⟨x₀⟩ := Measure.nonempty_of_neZero m
      have hzero : ∀ k : ℕ, 0 < k → ∀ c : ι, (Matrix.transitionMatrix ℝ T ^ k) a c = 0 := by
        intro k hk
        cases k with
        | zero => omega
        | succ r =>
          intro c; rw [pow_succ', Matrix.mul_apply]
          exact Finset.sum_eq_zero fun b _ ↦ by
            rw [Matrix.transitionMatrix_apply_of_not ℝ (hno b), zero_mul]
      linarith [hp_all a (x₀.1 0), hzero p hp_pos (x₀.1 0)]
    obtain ⟨b, hab⟩ := hex_b
    exact (hatom_pos b).trans_le (ENNReal.toReal_mono (measure_ne_top m _) (measure_mono
      fun x hx ↦ by rw [mem_oneSidedBranchDomain_iff, mem_oneSidedAtomSet_iff.mp hx]; exact hab))
  let α₀ := Finset.univ.inf' hne_ι fun a ↦ (m (oneSidedBranchDomain T a)).toReal
  have hle (a : ι) : α₀ ≤ (m (oneSidedBranchDomain T a)).toReal :=
    Finset.inf'_le (fun b ↦ (m (oneSidedBranchDomain T b)).toReal) (Finset.mem_univ a)
  have hα₀_pos : 0 < α₀ := (Finset.lt_inf'_iff hne_ι).mpr fun a _ ↦ hdom_pos a
  obtain ⟨a₀, _⟩ := hne_ι
  have hα₀_le1 : α₀ ≤ 1 := (hle a₀).trans (by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := m)
      (s := oneSidedBranchDomain T a₀))
    simpa using h)
  exact ⟨α₀, hα₀_pos, hα₀_le1, hle⟩

/-- **Gibbs property of Ruelle–Perron–Frobenius equilibrium measures**: any measure `ν` arising
from `IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat` on a primitive SFT satisfies
`IsGibbsMeasureFor T ψ (Real.log lam) G ν` for some `G > 0`. -/
theorem exists_isGibbsMeasureFor [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ G : ℝ, IsGibbsMeasureFor T ψ (Real.log lam) G ν := by
  classical
  have _ := H.isProbabilityMeasure_m; have _ := H.isProbabilityMeasure_nu
  obtain ⟨c₀, M₀, D, hc₀, hM₀, hD, hh_bnd, hdist⟩ := exists_gibbs_constants H
  obtain ⟨α₀, hα₀_pos, hα₀_le_one, hα₀_le⟩ := exists_pos_branchDomain_measure H hprim
  let G : ℝ := max (M₀ * Real.exp D) ((c₀ * Real.exp (-D) * α₀)⁻¹) + 1
  have hG_hi : M₀ * Real.exp D ≤ G := by
    have := le_max_left (M₀ * Real.exp D) ((c₀ * Real.exp (-D) * α₀)⁻¹); dsimp only [G]; linarith
  have hG_lo : G⁻¹ ≤ c₀ * Real.exp (-D) * α₀ := by
    have := le_max_right (M₀ * Real.exp D) ((c₀ * Real.exp (-D) * α₀)⁻¹)
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr (by positivity : 0 < c₀ * Real.exp (-D) * α₀))
      (show (c₀ * Real.exp (-D) * α₀)⁻¹ ≤ G by dsimp only [G]; linarith)
  refine ⟨G, by positivity, fun n x ↦ ?_⟩
  let w : Fin n → ι := fun j ↦ x.1 j.1
  have hx_mem : x ∈ oneSidedCylinder T w := fun _ ↦ rfl
  have hexp_eq : Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) -
      n * Real.log lam) = lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log H.eigval_pos, div_eq_inv_mul, inv_pow]; rfl
  rw [hexp_eq, ← integral_scaled_transferOp_cylinder H w]
  let fw : OneSidedMarkovSpace T → ℝ :=
    fun z ↦ lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) z
  have hfw_m : Measurable fw := measurable_const.mul
    (measurable_sftTransferOp_iterate (H.isOneSidedHolder_potential.measurable H.rho_lt_one)
      ((H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one).indicator
        (measurableSet_oneSidedCylinder T w)) n)
  have hfw_nn (z) : 0 ≤ fw z := by
    dsimp only [fw]; rw [sftTransferOp_iterate_indicator_cylinder]
    by_cases hz : IsAdmissiblePrefix T w z
    · rw [dite_eq_left hz]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr H.eigval_pos.le) n)
        (mul_nonneg (Real.exp_pos _).le (H.eigenfunc_pos _).le)
    · rw [dite_eq_right hz, mul_zero]
  have hfw_hi (z) : fw z ≤ (M₀ * Real.exp D) * (lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x)) := by
    dsimp only [fw]; rw [sftTransferOp_iterate_indicator_cylinder]
    by_cases hz : IsAdmissiblePrefix T w z
    · rw [dite_eq_left hz]
      have hdiff := (abs_le.mp (hdist n w (prependWord w z hz) x
        (prependWord_mem_cylinder w z hz) hx_mem)).2
      have hexp_le : Real.exp (birkhoffSum T ψ n (prependWord w z hz)) ≤
          Real.exp D * Real.exp (birkhoffSum T ψ n x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc lam⁻¹ ^ n * (Real.exp (birkhoffSum T ψ n (prependWord w z hz)) *
              h (prependWord w z hz))
          ≤ lam⁻¹ ^ n * ((Real.exp D * Real.exp (birkhoffSum T ψ n x)) * M₀) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hexp_le (hh_bnd _).2 (H.eigenfunc_pos _).le (by positivity))
              (by positivity [H.eigval_pos])
        _ = (M₀ * Real.exp D) * (lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x)) := by ring
    · rw [dite_eq_right hz, mul_zero]; positivity [H.eigval_pos]
  have hfw_int : Integrable fw m :=
    Integrable.of_bound hfw_m.aestronglyMeasurable
      ((M₀ * Real.exp D) * (lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x)))
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hfw_nn z)]; exact hfw_hi z)
  constructor
  · cases n with
    | zero =>
      have h1 (z) : (c₀ * Real.exp (-D)) * (lam⁻¹ ^ 0 * Real.exp (birkhoffSum T ψ 0 x)) ≤ fw z := by
        simp only [fw, pow_zero, one_mul, birkhoffSum, Finset.sum_range_zero, Real.exp_zero,
          mul_one, Function.iterate_zero_apply]
        rw [Set.indicator_of_mem (fun j ↦ Fin.elim0 j)]
        nlinarith [Real.exp_le_one_iff.mpr (show -D ≤ 0 by linarith), (hh_bnd z).1, hc₀]
      have hge := integral_mono (integrable_const _) hfw_int h1
      rw [integral_const, probReal_univ, one_smul] at hge
      exact (mul_le_mul_of_nonneg_right
        (hG_lo.trans (mul_le_of_le_one_right (by positivity) hα₀_le_one)) (by positivity)).trans hge
    | succ r =>
      let a_last : ι := w ⟨r, Nat.lt_succ_self r⟩
      let Sdom := oneSidedBranchDomain T a_last
      have hSdom_m := measurableSet_oneSidedBranchDomain T a_last
      have hdom_adm : ∀ z ∈ Sdom, IsAdmissiblePrefix T w z :=
        fun _ hz ↦ ⟨fun j _ ↦ x.2 j.1, fun _ ↦ hz⟩
      have hlow (z) : Sdom.indicator (fun _ ↦ (c₀ * Real.exp (-D)) *
          (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum T ψ (r + 1) x))) z ≤ fw z := by
        by_cases hz : z ∈ Sdom
        · rw [Set.indicator_of_mem hz]; dsimp only [fw]
          rw [sftTransferOp_iterate_indicator_cylinder, dite_eq_left (hdom_adm z hz)]
          have hdiff := (abs_le.mp (hdist (r + 1) w (prependWord w z (hdom_adm z hz)) x
            (prependWord_mem_cylinder w z (hdom_adm z hz)) hx_mem)).1
          have hexp_ge : Real.exp (-D) * Real.exp (birkhoffSum T ψ (r + 1) x) ≤
              Real.exp (birkhoffSum T ψ (r + 1) (prependWord w z (hdom_adm z hz))) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          calc (c₀ * Real.exp (-D)) * (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum T ψ (r + 1) x))
              = lam⁻¹ ^ (r + 1) * ((Real.exp (-D) * Real.exp (birkhoffSum T ψ (r + 1) x)) * c₀) :=
                by ring
            _ ≤ lam⁻¹ ^ (r + 1) * (Real.exp (birkhoffSum T ψ (r + 1)
                  (prependWord w z (hdom_adm z hz))) * h (prependWord w z (hdom_adm z hz))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hexp_ge (hh_bnd _).1 hc₀.le (Real.exp_pos _).le)
                  (by positivity [H.eigval_pos])
        · rw [Set.indicator_of_notMem hz]; exact hfw_nn z
      have hge := integral_mono ((integrable_const _).indicator hSdom_m) hfw_int hlow
      rw [integral_indicator_const _ hSdom_m, smul_eq_mul, Measure.real_def] at hge
      have hpos_rhs : 0 ≤ lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum T ψ (r + 1) x) := by
        positivity [H.eigval_pos]
      calc G⁻¹ * (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum T ψ (r + 1) x))
          ≤ (c₀ * Real.exp (-D) * α₀) *
              (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum T ψ (r + 1) x)) :=
            mul_le_mul_of_nonneg_right hG_lo hpos_rhs
        _ ≤ (c₀ * Real.exp (-D) * (m Sdom).toReal) *
              (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum T ψ (r + 1) x)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hα₀_le a_last) (by positivity)) hpos_rhs
        _ = (m Sdom).toReal * ((c₀ * Real.exp (-D)) *
              (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum T ψ (r + 1) x))) := by ring
        _ ≤ ∫ z, fw z ∂m := hge
  · have hle := integral_mono hfw_int (integrable_const _) hfw_hi
    rw [integral_const, probReal_univ, one_smul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hG_hi (by positivity [H.eigval_pos]))

private lemma exists_cylinder_transfer_holder_bound [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (w : Fin n → ι),
      IsOneSidedHolder ρ (fun z ↦ lam⁻¹ ^ n *
          (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) z) ∧
        oneSidedHolderNorm ρ (fun z ↦ lam⁻¹ ^ n *
          (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) z) ≤
          K * (ν (oneSidedCylinder T w)).toReal := by
  classical
  have _ := H.isProbabilityMeasure_m; have _ := H.isProbabilityMeasure_nu
  obtain ⟨G, hG_pos, hGibbs⟩ := exists_isGibbsMeasureFor H hprim
  obtain ⟨c₀, M₀, D, _, _, hD, hh_bnd, hdist⟩ := exists_gibbs_constants H
  let Aψ := oneSidedHolderSeminorm ρ ψ; let Ah := oneSidedHolderSeminorm ρ h
  let D₀ := Aψ / (1 - ρ)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr H.rho_lt_one
  have hAψ_nn : 0 ≤ Aψ := oneSidedHolderSeminorm_nonneg H.rho_pos ψ
  have hAh_nn : 0 ≤ Ah := oneSidedHolderSeminorm_nonneg H.rho_pos h
  have hD₀_nn : 0 ≤ D₀ := div_nonneg hAψ_nn h1ρ.le
  let Cs : ℝ := M₀ * Real.exp D * G
  let Ch : ℝ := max (2 * Cs) ((M₀ * Real.exp D * (D₀ * ρ) + Ah) * Real.exp D * G)
  have hCs_nn : 0 ≤ Cs := by positivity
  have hCh_nn : 0 ≤ Ch := le_trans (by positivity) (le_max_left _ _)
  refine ⟨Cs + Ch, add_nonneg hCs_nn hCh_nn, fun n w ↦ ?_⟩
  let fw : OneSidedMarkovSpace T → ℝ :=
    fun z ↦ lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) z
  by_cases hne : (oneSidedCylinder T w).Nonempty
  swap
  · have hzero : fw = 0 := funext fun z ↦ by
      dsimp only [fw]; rw [sftTransferOp_iterate_indicator_cylinder]
      by_cases hz : IsAdmissiblePrefix T w z
      · exfalso; exact hne ⟨prependWord w z hz, prependWord_mem_cylinder w z hz⟩
      · rw [dite_eq_right hz, mul_zero]; rfl
    change IsOneSidedHolder ρ fw ∧
      oneSidedHolderNorm ρ fw ≤ (Cs + Ch) * (ν (oneSidedCylinder T w)).toReal
    rw [hzero]
    exact ⟨isOneSidedHolder_zero H.rho_pos, by
      rw [oneSidedHolderNorm_zero]
      exact mul_nonneg (add_nonneg hCs_nn hCh_nn) ENNReal.toReal_nonneg⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hbase_le : lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x₀) ≤
      G * (ν (oneSidedCylinder T w)).toReal := by
    have hw_eq : w = fun j : Fin n ↦ x₀.1 j.1 := funext fun j ↦ (hx₀ j).symm
    have h := (hGibbs n x₀).1; rw [← hw_eq] at h
    have hexp : Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x₀)) -
        n * Real.log lam) = lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x₀) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log H.eigval_pos, div_eq_inv_mul, inv_pow]; rfl
    rw [hexp] at h
    have := mul_le_mul_of_nonneg_left h hG_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hG_pos.ne', one_mul] at this
  have hν_nn : 0 ≤ (ν (oneSidedCylinder T w)).toReal := ENNReal.toReal_nonneg
  have hS (z) : |fw z| ≤ Cs * (ν (oneSidedCylinder T w)).toReal := by
    dsimp only [fw]; rw [sftTransferOp_iterate_indicator_cylinder]
    by_cases hz : IsAdmissiblePrefix T w z
    · rw [dite_eq_left hz, abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr H.eigval_pos.le) n)
        (mul_nonneg (Real.exp_pos _).le (H.eigenfunc_pos _).le))]
      have hdiff := (abs_le.mp (hdist n w (prependWord w z hz) x₀
        (prependWord_mem_cylinder w z hz) hx₀)).2
      have hexp_le : Real.exp (birkhoffSum T ψ n (prependWord w z hz)) ≤
          Real.exp D * Real.exp (birkhoffSum T ψ n x₀) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc lam⁻¹ ^ n * (Real.exp (birkhoffSum T ψ n (prependWord w z hz)) *
              h (prependWord w z hz))
          ≤ lam⁻¹ ^ n * ((Real.exp D * Real.exp (birkhoffSum T ψ n x₀)) * M₀) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hexp_le (hh_bnd _).2 (H.eigenfunc_pos _).le (by positivity))
              (by positivity [H.eigval_pos])
        _ = (M₀ * Real.exp D) * (lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x₀)) := by ring
        _ ≤ (M₀ * Real.exp D) * (G * (ν (oneSidedCylinder T w)).toReal) :=
            mul_le_mul_of_nonneg_left hbase_le (by positivity)
        _ = Cs * (ν (oneSidedCylinder T w)).toReal := by dsimp [Cs]; ring
    · rw [dite_eq_right hz, mul_zero, abs_zero]; exact mul_nonneg hCs_nn hν_nn
  have hH (k : ℕ) (z₁ z₂ : OneSidedMarkovSpace T) (h12 : OneSidedAgreesUpTo k z₁ z₂) :
      |fw z₁ - fw z₂| ≤ (Ch * (ν (oneSidedCylinder T w)).toReal) * ρ ^ k := by
    cases k with
    | zero =>
      rw [pow_zero, mul_one]
      exact (by linarith [abs_sub (fw z₁) (fw z₂), hS z₁, hS z₂] :
        |fw z₁ - fw z₂| ≤ 2 * Cs * (ν (oneSidedCylinder T w)).toReal).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hν_nn)
    | succ r =>
      have hadm_iff : IsAdmissiblePrefix T w z₁ ↔ IsAdmissiblePrefix T w z₂ := by
        simp only [IsAdmissiblePrefix, h12 0 (Nat.succ_pos r)]
      dsimp only [fw]
      rw [sftTransferOp_iterate_indicator_cylinder, sftTransferOp_iterate_indicator_cylinder]
      by_cases hz₁ : IsAdmissiblePrefix T w z₁
      · have hz₂ := hadm_iff.mp hz₁; rw [dite_eq_left hz₁, dite_eq_left hz₂]
        set y₁ := prependWord w z₁ hz₁; set y₂ := prependWord w z₂ hz₂
        have hy_agr := oneSidedAgreesUpTo_prependWord hz₁ hz₂ h12
        have hSdiff : |birkhoffSum T ψ n y₁ - birkhoffSum T ψ n y₂| ≤ D₀ * ρ ^ (r + 2) := by
          simpa [D₀] using abs_birkhoffSum_sub_le H.rho_pos H.rho_lt_one
            H.isOneSidedHolder_potential hy_agr
        have hS1_abs := hdist n w y₁ x₀ (prependWord_mem_cylinder w z₁ hz₁) hx₀
        have hS2_abs := hdist n w y₂ x₀ (prependWord_mem_cylinder w z₂ hz₂) hx₀
        set E₀ := lam⁻¹ ^ n * Real.exp (birkhoffSum T ψ n x₀)
        set u₁ := birkhoffSum T ψ n y₁ - birkhoffSum T ψ n x₀
        set u₂ := birkhoffSum T ψ n y₂ - birkhoffSum T ψ n x₀
        have hrew : lam⁻¹ ^ n * (Real.exp (birkhoffSum T ψ n y₁) * h y₁) -
            lam⁻¹ ^ n * (Real.exp (birkhoffSum T ψ n y₂) * h y₂) =
            E₀ * ((Real.exp u₁ - Real.exp u₂) * h y₁ + Real.exp u₂ * (h y₁ - h y₂)) := by
          have he1 : Real.exp (birkhoffSum T ψ n y₁) =
              Real.exp (birkhoffSum T ψ n x₀) * Real.exp u₁ := by
            rw [← Real.exp_add]; congr 1; dsimp [u₁]; ring
          have he2 : Real.exp (birkhoffSum T ψ n y₂) =
              Real.exp (birkhoffSum T ψ n x₀) * Real.exp u₂ := by
            rw [← Real.exp_add]; congr 1; dsimp [u₂]; ring
          rw [he1, he2]; dsimp [E₀]; ring
        rw [hrew, abs_mul, abs_of_pos (by positivity [H.eigval_pos])]
        have hu_diff : |u₁ - u₂| ≤ D₀ * ρ ^ (r + 2) := by
          have : u₁ - u₂ = birkhoffSum T ψ n y₁ - birkhoffSum T ψ n y₂ := by dsimp [u₁, u₂]; ring
          rwa [this]
        have hexp_diff : |Real.exp u₁ - Real.exp u₂| ≤ Real.exp D * (D₀ * ρ ^ (r + 2)) :=
          (abs_exp_sub_exp_le hS1_abs hS2_abs).trans
            (mul_le_mul_of_nonneg_left hu_diff (Real.exp_pos D).le)
        have hh_diff : |h y₁ - h y₂| ≤ Ah * ρ ^ (r + 1) :=
          abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_eigenfunc
            (fun j hj ↦ hy_agr j (by omega))
        have hterm1 : |(Real.exp u₁ - Real.exp u₂) * h y₁| ≤
            (M₀ * Real.exp D * (D₀ * ρ)) * ρ ^ (r + 1) := by
          rw [abs_mul, abs_of_pos (H.eigenfunc_pos y₁)]
          exact (mul_le_mul hexp_diff (hh_bnd y₁).2 (H.eigenfunc_pos y₁).le
            (mul_nonneg (Real.exp_pos D).le (mul_nonneg hD₀_nn
              (pow_nonneg H.rho_pos.le (r + 2))))).trans_eq (by rw [pow_succ]; ring)
        have hterm2 : |Real.exp u₂ * (h y₁ - h y₂)| ≤ Real.exp D * Ah * ρ ^ (r + 1) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos u₂)]
          exact (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hS2_abs).2) hh_diff
            (abs_nonneg _) (Real.exp_pos D).le).trans_eq (by ring)
        have hsum_le : |(Real.exp u₁ - Real.exp u₂) * h y₁ + Real.exp u₂ * (h y₁ - h y₂)| ≤
            ((M₀ * Real.exp D * (D₀ * ρ) + Ah) * Real.exp D) * ρ ^ (r + 1) := by
          refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
          have h1 : M₀ * Real.exp D * (D₀ * ρ) ≤ (M₀ * Real.exp D * (D₀ * ρ)) * Real.exp D :=
            le_mul_of_one_le_right
              (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos D).le)
                (mul_nonneg hD₀_nn H.rho_pos.le)) (Real.one_le_exp hD)
          nlinarith [pow_nonneg H.rho_pos.le (r + 1)]
        calc E₀ * |(Real.exp u₁ - Real.exp u₂) * h y₁ + Real.exp u₂ * (h y₁ - h y₂)|
            ≤ (G * (ν (oneSidedCylinder T w)).toReal) *
                (((M₀ * Real.exp D * (D₀ * ρ) + Ah) * Real.exp D) * ρ ^ (r + 1)) :=
              mul_le_mul hbase_le hsum_le (abs_nonneg _) (mul_nonneg hG_pos.le hν_nn)
          _ = (((M₀ * Real.exp D * (D₀ * ρ) + Ah) * Real.exp D * G) *
                (ν (oneSidedCylinder T w)).toReal) * ρ ^ (r + 1) := by ring
          _ ≤ (Ch * (ν (oneSidedCylinder T w)).toReal) * ρ ^ (r + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hν_nn)
                (pow_nonneg H.rho_pos.le (r + 1))
      · rw [dite_eq_right hz₁, dite_eq_right (fun h ↦ hz₁ (hadm_iff.mpr h)), mul_zero, sub_self,
          abs_zero]
        exact mul_nonneg (mul_nonneg hCh_nn hν_nn) (pow_nonneg H.rho_pos.le (r + 1))
  obtain ⟨hhol, _, _, hnorm⟩ := isOneSidedHolder_of_bounds H.rho_pos
    (mul_nonneg hCs_nn hν_nn) (mul_nonneg hCh_nn hν_nn) hS hH
  exact ⟨hhol, hnorm.trans_eq (by ring)⟩

/-- **Bowen's Proposition 1.14 (`[Bow75, Proposition 1.14]`)**: every Ruelle–Perron–Frobenius
Gibbs equilibrium measure `ν` on a primitive finite-alphabet one-sided shift of finite type is
exponentially $\psi$-mixing. -/
theorem isExpPsiMixing [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    IsExpPsiMixing T ν := by
  have _ := H.isProbabilityMeasure_m; have _ := H.isProbabilityMeasure_nu
  obtain ⟨C, hC0, θ, ⟨hθ0, hθ1⟩, hgap⟩ := H.spectral_gap
  obtain ⟨K, hK0, hK⟩ := exists_cylinder_transfer_holder_bound H hprim
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  let C₁ : ℝ := c₀⁻¹ * (C + 1) * K + 1; let ρ_mix : ℝ := -Real.log θ
  have hC₁_pos : 0 < C₁ := by positivity
  let ψ_mix : ℕ → ℝ := fun k ↦ C₁ * θ ^ k
  refine isExpPsiMixing_iff.mpr ⟨C₁, ρ_mix, ψ_mix, hC₁_pos, neg_pos.mpr (Real.log_neg hθ0 hθ1),
    fun _ _ hle ↦ mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1.le hle) hC₁_pos.le,
    fun k ↦ mul_nonneg hC₁_pos.le (pow_nonneg hθ0.le k), fun k ↦ by
      dsimp only [ψ_mix, ρ_mix]
      rw [neg_neg, mul_comm (Real.log θ) (k : ℝ), Real.exp_nat_mul, Real.exp_log hθ0],
    isPsiMixingWith_iff.mpr fun n m' k w v ↦ ?_⟩
  let fw : OneSidedMarkovSpace T → ℝ :=
    fun z ↦ lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator h) z
  obtain ⟨hfw_hol, hfw_norm⟩ := hK n w
  have hfw_int_eq := integral_scaled_transferOp_cylinder H w
  let Dk : OneSidedMarkovSpace T → ℝ :=
    fun x ↦ lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] fw x - (∫ y, fw y ∂m) * h x
  have hCv := measurableSet_oneSidedCylinder T v
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  have hLk_m : Measurable (fun x ↦ lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] fw x) :=
    measurable_const.mul (measurable_sftTransferOp_iterate
      (H.isOneSidedHolder_potential.measurable H.rho_lt_one) (hfw_hol.measurable H.rho_lt_one) k)
  have hDk_sup (x) : |Dk x| ≤ C * θ ^ k * oneSidedHolderNorm ρ fw := by
    obtain ⟨B, hB⟩ := sftTransferOp_iterate_bdd H
      ⟨oneSidedSupNorm fw, abs_apply_le_oneSidedSupNorm hfw_hol⟩ k
    have hDk_bdd : BddAbove (Set.range fun z ↦ |Dk z|) :=
      ⟨lam⁻¹ ^ k * max B 0 + |∫ y, fw y ∂m| * oneSidedSupNorm h, by
        rintro _ ⟨z, rfl⟩; dsimp only [Dk]
        have h1 : |lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] fw z| ≤ lam⁻¹ ^ k * max B 0 := by
          rw [abs_mul, abs_of_nonneg (by positivity [H.eigval_pos])]
          exact mul_le_mul_of_nonneg_left ((hB z).trans (le_max_left B 0))
            (by positivity [H.eigval_pos])
        have h2 : |(∫ y, fw y ∂m) * h z| ≤ |∫ y, fw y ∂m| * oneSidedSupNorm h := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc z) (abs_nonneg _)
        exact (abs_sub _ _).trans (add_le_add h1 h2)⟩
    exact ((le_csSup hDk_bdd ⟨x, rfl⟩).trans
      (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg H.rho_pos Dk))).trans
      (hgap fw hfw_hol k)
  have hprod_eq : (ν (oneSidedCylinder T w)).toReal * (ν (oneSidedCylinder T v)).toReal =
      ∫ x, ((∫ y, fw y ∂m) * h x) *
        (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x ∂m := by
    rw [hfw_int_eq,
      show (fun x ↦ ((ν (oneSidedCylinder T w)).toReal * h x) *
          (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) =
        fun x ↦ (ν (oneSidedCylinder T w)).toReal *
          (h x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) from funext fun _ ↦ by ring,
      integral_const_mul, ← H.integral_nu_eq, integral_indicator_const _ hCv, smul_eq_mul,
      mul_one, Measure.real_def]
  have h1_int : Integrable (fun x ↦ lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] fw x *
      (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) m := by
    let B1 : ℝ := C * θ ^ k * oneSidedHolderNorm ρ fw + |∫ y, fw y ∂m| * oneSidedSupNorm h
    have hB1 (x) : |lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] fw x| ≤ B1 := by
      have h3 := abs_add_le (Dk x) ((∫ y, fw y ∂m) * h x)
      rw [show Dk x + (∫ y, fw y ∂m) * h x = lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] fw x by
        dsimp [Dk]; ring] at h3
      have h4 : |(∫ y, fw y ∂m) * h x| ≤ |∫ y, fw y ∂m| * oneSidedSupNorm h := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x) (abs_nonneg _)
      dsimp only [B1]; linarith [hDk_sup x]
    refine Integrable.of_bound (hLk_m.mul (measurable_const.indicator hCv)).aestronglyMeasurable
      (max B1 0) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ oneSidedCylinder T v
    · rw [Set.indicator_of_mem hx, abs_one, mul_one]; exact (hB1 x).trans (le_max_left B1 0)
    · rw [Set.indicator_of_notMem hx, abs_zero, mul_zero]; exact le_max_right B1 0
  have h2_int : Integrable (fun x ↦ ((∫ y, fw y ∂m) * h x) *
      (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) m :=
    Integrable.of_bound
      ((measurable_const.mul hh_m).mul (measurable_const.indicator hCv)).aestronglyMeasurable
      (|∫ y, fw y ∂m| * oneSidedSupNorm h) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        by_cases hx : x ∈ oneSidedCylinder T v
        · rw [Set.indicator_of_mem hx, abs_one, mul_one]
          exact mul_le_mul_of_nonneg_left
            (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x) (abs_nonneg _)
        · rw [Set.indicator_of_notMem hx, abs_zero, mul_zero]
          exact mul_nonneg (abs_nonneg _) (oneSidedSupNorm_nonneg h))
  rw [show (ν (oneSidedCylinder T w ∩
      (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v)).toReal
      - (ν (oneSidedCylinder T w)).toReal * (ν (oneSidedCylinder T v)).toReal =
      ∫ x, Dk x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x ∂m by
    rw [cylinder_inter_eq_integral_transferOp H k w v, hprod_eq, ← integral_sub h1_int h2_int]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [Dk, fw]; ring)]
  have hpt (x) : |Dk x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x| ≤
      (ψ_mix k * (ν (oneSidedCylinder T w)).toReal) *
        (h x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) := by
    by_cases hx : x ∈ oneSidedCylinder T v
    · rw [Set.indicator_of_mem hx, mul_one, mul_one]
      have h1 : |Dk x| ≤ C * θ ^ k * (K * (ν (oneSidedCylinder T w)).toReal) :=
        (hDk_sup x).trans (mul_le_mul_of_nonneg_left hfw_norm
          (mul_nonneg hC0 (pow_nonneg hθ0.le k)))
      have hfac_nn : 0 ≤ θ ^ k * (ν (oneSidedCylinder T w)).toReal :=
        mul_nonneg (pow_nonneg hθ0.le k) ENNReal.toReal_nonneg
      have h2 : C * θ ^ k * (K * (ν (oneSidedCylinder T w)).toReal) ≤
          ((C + 1) * K) * (θ ^ k * (ν (oneSidedCylinder T w)).toReal) :=
        (by ring : C * θ ^ k * (K * (ν (oneSidedCylinder T w)).toReal) =
          (C * K) * (θ ^ k * (ν (oneSidedCylinder T w)).toReal)) ▸
          mul_le_mul_of_nonneg_right (by nlinarith) hfac_nn
      have h3 : ((C + 1) * K) * (θ ^ k * (ν (oneSidedCylinder T w)).toReal) ≤
          (((C + 1) * K) * (θ ^ k * (ν (oneSidedCylinder T w)).toReal)) * (c₀⁻¹ * h x) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) hfac_nn)
          (by rw [inv_mul_eq_div, one_le_div hc₀]; exact hlo x)
      have h4 : (((C + 1) * K) * (θ ^ k * (ν (oneSidedCylinder T w)).toReal)) * (c₀⁻¹ * h x) ≤
          (ψ_mix k * (ν (oneSidedCylinder T w)).toReal) * h x := by
        dsimp only [ψ_mix, C₁]
        have hhh := mul_nonneg hfac_nn (H.eigenfunc_pos x).le; linarith
      exact h1.trans (h2.trans (h3.trans h4))
    · rw [Set.indicator_of_notMem hx, mul_zero, mul_zero, abs_zero, mul_zero]
  have hDk_ind_int : Integrable (fun x ↦ Dk x *
      (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) m :=
    (show (fun x ↦ Dk x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) =
      fun x ↦ lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] fw x *
          (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x -
        ((∫ y, fw y ∂m) * h x) * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x from
      funext fun x ↦ by dsimp [Dk]; ring) ▸ h1_int.sub h2_int
  have hrhs_int : Integrable (fun x ↦ (ψ_mix k * (ν (oneSidedCylinder T w)).toReal) *
      (h x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x)) m :=
    (Integrable.of_bound (hh_m.mul (measurable_const.indicator hCv)).aestronglyMeasurable
      (oneSidedSupNorm h) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        by_cases hx : x ∈ oneSidedCylinder T v
        · rw [Set.indicator_of_mem hx, abs_one, mul_one]
          exact abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x
        · rw [Set.indicator_of_notMem hx, abs_zero, mul_zero]; exact oneSidedSupNorm_nonneg h)
    ).const_mul _
  calc |∫ x, Dk x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x ∂m|
      ≤ ∫ x, |Dk x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x| ∂m :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (ψ_mix k * (ν (oneSidedCylinder T w)).toReal) *
          (h x * (oneSidedCylinder T v).indicator (fun _ ↦ (1 : ℝ)) x) ∂m :=
        integral_mono hDk_ind_int.abs hrhs_int hpt
    _ = ψ_mix k * (ν (oneSidedCylinder T w)).toReal * (ν (oneSidedCylinder T v)).toReal := by
        rw [integral_const_mul, ← H.integral_nu_eq, integral_indicator_const _ hCv, smul_eq_mul,
          mul_one, Measure.real_def]

/-- **Ergodicity of Ruelle–Gibbs equilibrium measures**: every measure `ν` satisfying
`IsRuelleGibbsEquilibrium` on a primitive finite-alphabet SFT is ergodic for
`oneSidedMarkovShift T`. -/
theorem ergodic_oneSidedMarkovShift [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    Ergodic (oneSidedMarkovShift T) ν := by
  have _ := H.isProbabilityMeasure_nu
  have hmp := H.measurePreserving_oneSidedMarkovShift_nu
  obtain ⟨C₁, ρ_mix, ψ_mix, _, hρ_pos, _, hψ_nn, hψ_exp, hmix⟩ :=
    isExpPsiMixing_iff.mp (isExpPsiMixing H hprim)
  refine Ergodic.of_preimage_eq hmp fun E hE hE_inv ↦ ?_
  have hiter_inv : ∀ r : ℕ, (oneSidedMarkovShift T)^[r] ⁻¹' E = E := fun r ↦ by
    induction r with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hE_inv]
  have hmix_alg (n : ℕ) (S : Set (Fin n → ι)) (k : ℕ) :
      |(ν ((⋃ w ∈ S, oneSidedCylinder T w) ∩
          (oneSidedMarkovShift T)^[n + k] ⁻¹' (⋃ v ∈ S, oneSidedCylinder T v))).toReal -
        (ν (⋃ w ∈ S, oneSidedCylinder T w)).toReal *
          (ν (⋃ v ∈ S, oneSidedCylinder T v)).toReal| ≤
        ψ_mix k * (ν (⋃ w ∈ S, oneSidedCylinder T w)).toReal *
          (ν (⋃ v ∈ S, oneSidedCylinder T v)).toReal := by
    classical
    let Sf : Finset (Fin n → ι) := Set.toFinset S
    have hU : (⋃ w ∈ S, oneSidedCylinder T w) = ⋃ w ∈ Sf, oneSidedCylinder T w := by
      ext x; simp [Sf]
    have hdisj : (Sf : Set (Fin n → ι)).PairwiseDisjoint (fun w ↦ oneSidedCylinder T w) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        hne <| funext fun j ↦ (hx₁ j).symm.trans (hx₂ j)
    have hmeasU : (ν (⋃ w ∈ S, oneSidedCylinder T w)).toReal =
        ∑ w ∈ Sf, (ν (oneSidedCylinder T w)).toReal := by
      rw [hU, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_oneSidedCylinder T w),
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ν _]
    have hinter_eq : (⋃ w ∈ S, oneSidedCylinder T w) ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' (⋃ v ∈ S, oneSidedCylinder T v) =
        ⋃ p ∈ (Sf ×ˢ Sf), (oneSidedCylinder T p.1 ∩
          (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T p.2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop,
        Finset.mem_product, Prod.exists, Sf, Set.mem_toFinset]
      exact ⟨fun ⟨⟨w, hw, hxw⟩, ⟨v, hv, hxv⟩⟩ ↦ ⟨w, v, ⟨hw, hv⟩, hxw, hxv⟩,
        fun ⟨w, v, ⟨hw, hv⟩, hxw, hxv⟩ ↦ ⟨⟨w, hw, hxw⟩, ⟨v, hv, hxv⟩⟩⟩
    have hdisj2 : ((Sf ×ˢ Sf : Finset _) : Set ((Fin n → ι) × (Fin n → ι))).PairwiseDisjoint
        (fun p ↦ oneSidedCylinder T p.1 ∩
          (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T p.2) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| Prod.ext
        (funext fun j ↦ (hx₁.1 j).symm.trans (hx₂.1 j))
        (funext fun j ↦ (hx₁.2 j).symm.trans (hx₂.2 j))
    have hmeasI : (ν ((⋃ w ∈ S, oneSidedCylinder T w) ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' (⋃ v ∈ S, oneSidedCylinder T v))).toReal =
        ∑ p ∈ Sf ×ˢ Sf, (ν (oneSidedCylinder T p.1 ∩
          (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T p.2)).toReal := by
      rw [hinter_eq, measure_biUnion_finset hdisj2 (fun p _ ↦
        (measurableSet_oneSidedCylinder T p.1).inter
          (((measurable_oneSidedMarkovShift T).iterate (n + k))
            (measurableSet_oneSidedCylinder T p.2))),
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ν _]
    rw [hmeasI, hmeasU, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_sub_distrib]
    calc |∑ p ∈ Sf ×ˢ Sf, ((ν (oneSidedCylinder T p.1 ∩
            (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T p.2)).toReal -
          (ν (oneSidedCylinder T p.1)).toReal * (ν (oneSidedCylinder T p.2)).toReal)|
        ≤ ∑ p ∈ Sf ×ˢ Sf, |(ν (oneSidedCylinder T p.1 ∩
            (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T p.2)).toReal -
          (ν (oneSidedCylinder T p.1)).toReal * (ν (oneSidedCylinder T p.2)).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Sf ×ˢ Sf, ψ_mix k * (ν (oneSidedCylinder T p.1)).toReal *
            (ν (oneSidedCylinder T p.2)).toReal :=
          Finset.sum_le_sum fun p _ ↦ isPsiMixingWith_iff.mp hmix n n k p.1 p.2
      _ = ψ_mix k * (∑ w ∈ Sf, (ν (oneSidedCylinder T w)).toReal) *
            (∑ v ∈ Sf, (ν (oneSidedCylinder T v)).toReal) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hsq_eq : (ν E).toReal = (ν E).toReal * (ν E).toReal := by
    classical
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨n, S, hA_lt⟩ := exists_cylinderUnion_symmDiff_lt ν hE (by positivity : (0 : ℝ) < ε / 6)
    set A := ⋃ w ∈ S, oneSidedCylinder T w
    have hA_m : MeasurableSet A :=
      MeasurableSet.biUnion S.to_countable fun w _ ↦ measurableSet_oneSidedCylinder T w
    have hψ_tend : Tendsto ψ_mix atTop (𝓝 0) :=
      squeeze_zero hψ_nn hψ_exp (by
        have hlin : Tendsto (fun k : ℕ ↦ -ρ_mix * (k : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ_pos) tendsto_natCast_atTop_atTop
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C₁)
    obtain ⟨k, hk⟩ := (hψ_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))).exists
    have hE_eq : E = E ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' E := by
      rw [hiter_inv (n + k), Set.inter_self]
    have hdiff_set : (E ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' E) ∆
        (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A) ⊆
        (E ∆ A) ∪ (oneSidedMarkovShift T)^[n + k] ⁻¹' (E ∆ A) := fun x hx ↦ by
      rcases hx with ⟨⟨hxE1, hxE2⟩, hnot⟩ | ⟨⟨hxA1, hxA2⟩, hnot⟩
      · exact if hxA : x ∈ A then Or.inr (Or.inl ⟨hxE2, fun h ↦ hnot ⟨hxA, h⟩⟩)
          else Or.inl (Or.inl ⟨hxE1, hxA⟩)
      · exact if hxE : x ∈ E then Or.inr (Or.inr ⟨hxA2, fun h ↦ hnot ⟨hxE, h⟩⟩)
          else Or.inl (Or.inr ⟨hxA1, hxE⟩)
    have hmeas_inter_diff : |(ν E).toReal -
        (ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal| ≤ 2 * (ν (E ∆ A)).toReal := by
      have h2 := abs_measure_sub_le_symmDiff ν (E ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' E)
        (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)
      have h3 : ν ((E ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' E) ∆
          (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)) ≤ ν (E ∆ A) + ν (E ∆ A) :=
        (measure_mono hdiff_set).trans ((measure_union_le _ _).trans (by
          rw [(hmp.iterate (n + k)).measure_preimage (hE.symmDiff hA_m).nullMeasurableSet]))
      have h3r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _,
        measure_ne_top ν _⟩) h3
      rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at h3r
      have h2' : |(ν E).toReal - (ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal| ≤
          (ν ((E ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' E) ∆
            (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A))).toReal := by
        simpa only [← hE_eq] using h2
      linarith
    have hEA_diff := abs_measure_sub_le_symmDiff ν E A
    have hE_le1 : (ν E).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := E))
    have hA_le1 : (ν A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := A))
    have hsq_diff : |(ν A).toReal * (ν A).toReal - (ν E).toReal * (ν E).toReal| ≤
        2 * (ν (E ∆ A)).toReal := by
      rw [show (ν A).toReal * (ν A).toReal - (ν E).toReal * (ν E).toReal =
          ((ν A).toReal - (ν E).toReal) * ((ν A).toReal + (ν E).toReal) by ring,
        abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg)]
      have hsum_le : (ν A).toReal + (ν E).toReal ≤ 2 := by linarith
      calc |(ν E).toReal - (ν A).toReal| * ((ν A).toReal + (ν E).toReal)
          ≤ (ν (E ∆ A)).toReal * 2 :=
            mul_le_mul hEA_diff hsum_le
              (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        _ = 2 * (ν (E ∆ A)).toReal := mul_comm _ _
    have hmix_k : |(ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal -
        (ν A).toReal * (ν A).toReal| ≤ ψ_mix k := by
      have h := hmix_alg n S k
      change |(ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal -
        (ν A).toReal * (ν A).toReal| ≤ ψ_mix k * (ν A).toReal * (ν A).toReal at h
      have hprod_le1 : (ν A).toReal * (ν A).toReal ≤ 1 := by
        nlinarith [ENNReal.toReal_nonneg (a := ν A)]
      exact h.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (hψ_nn k) hprod_le1)
    have htri : |(ν E).toReal - (ν E).toReal * (ν E).toReal| ≤
        |(ν E).toReal - (ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal| +
        |(ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal - (ν A).toReal * (ν A).toReal| +
        |(ν A).toReal * (ν A).toReal - (ν E).toReal * (ν E).toReal| := by
      have h1 := abs_add_le ((ν E).toReal - (ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal)
        ((ν (A ∩ (oneSidedMarkovShift T)^[n + k] ⁻¹' A)).toReal - (ν A).toReal * (ν A).toReal)
      rw [sub_add_sub_cancel] at h1
      have h2 := abs_add_le ((ν E).toReal - (ν A).toReal * (ν A).toReal)
        ((ν A).toReal * (ν A).toReal - (ν E).toReal * (ν E).toReal)
      rw [sub_add_sub_cancel] at h2
      linarith
    linarith
  have h01 : (ν E).toReal = 0 ∨ (ν E).toReal = 1 :=
    (mul_eq_zero.mp (by linarith : (ν E).toReal * (1 - (ν E).toReal) = 0)).imp id fun h ↦ by
      linarith
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases h01 with h0 | h1
  · exact Or.inl (MeasureTheory.ae_eq_empty.mpr
      (((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top ν E)))
  · exact Or.inr (by rw [MeasureTheory.ae_eq_univ, prob_compl_eq_zero_iff hE,
      ← ENNReal.ofReal_toReal (measure_ne_top ν E), h1, ENNReal.ofReal_one])

/-- **Uniqueness of shift-invariant Gibbs measures**: any shift-invariant probability measure `μ`
satisfying `IsGibbsMeasureFor T ψ P G μ` equals the Ruelle–Gibbs equilibrium measure `ν`. -/
theorem eq_of_isGibbsMeasureFor [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {P G : ℝ} {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hGibbs : IsGibbsMeasureFor T ψ P G μ) : μ = ν := by
  have _ := H.isProbabilityMeasure_nu
  obtain ⟨G₀, hGibbs₀⟩ := exists_isGibbsMeasureFor H hprim
  have hG_pos : 0 < G := hGibbs.1; have hG₀_pos : 0 < G₀ := hGibbs₀.1
  have hP_eq : P = Real.log lam := by
    have hratio (n : ℕ) : (G * G₀)⁻¹ * Real.exp ((n : ℝ) * (Real.log lam - P)) ≤ 1 ∧
        1 ≤ (G * G₀) * Real.exp ((n : ℝ) * (Real.log lam - P)) := by
      have hcmp (w : Fin n → ι) :
          μ (oneSidedCylinder T w) ≤
            ENNReal.ofReal ((G * G₀) * Real.exp ((n : ℝ) * (Real.log lam - P))) *
              ν (oneSidedCylinder T w) ∧
          ν (oneSidedCylinder T w) ≤
            ENNReal.ofReal ((G * G₀) * Real.exp ((n : ℝ) * (P - Real.log lam))) *
              μ (oneSidedCylinder T w) := by
        by_cases hne : (oneSidedCylinder T w).Nonempty
        · obtain ⟨x, hx⟩ := hne
          rw [show w = fun j : Fin n ↦ x.1 j.1 from funext fun j ↦ (hx j).symm]
          have hμ_bnd := hGibbs.2 n x; have hν_bnd := hGibbs₀.2 n x
          set Sn := ∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)
          have hreal1 : (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
              ((G * G₀) * Real.exp ((n : ℝ) * (Real.log lam - P))) *
                (ν (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal := by
            have hexp_id : Real.exp (Sn - n * P) =
                Real.exp ((n : ℝ) * (Real.log lam - P)) * Real.exp (Sn - n * Real.log lam) := by
              rw [← Real.exp_add]; congr 1; ring
            have h1 : (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
                G * (Real.exp ((n : ℝ) * (Real.log lam - P)) *
                  Real.exp (Sn - n * Real.log lam)) := by
              simpa only [← hexp_id] using hμ_bnd.2
            have h3 := mul_le_mul_of_nonneg_left hν_bnd.1 (mul_nonneg hG₀_pos.le
              (mul_nonneg hG_pos.le (Real.exp_pos ((n : ℝ) * (Real.log lam - P))).le))
            have hcancel : G₀ * (G * Real.exp ((n : ℝ) * (Real.log lam - P))) *
                (G₀⁻¹ * Real.exp (Sn - n * Real.log lam)) =
                G * (Real.exp ((n : ℝ) * (Real.log lam - P)) *
                  Real.exp (Sn - n * Real.log lam)) := by field_simp [hG₀_pos.ne']
            linarith
          have hreal2 : (ν (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
              ((G * G₀) * Real.exp ((n : ℝ) * (P - Real.log lam))) *
                (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal := by
            have hexp_id : Real.exp (Sn - n * Real.log lam) =
                Real.exp ((n : ℝ) * (P - Real.log lam)) * Real.exp (Sn - n * P) := by
              rw [← Real.exp_add]; congr 1; ring
            have h1 : (ν (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
                G₀ * (Real.exp ((n : ℝ) * (P - Real.log lam)) * Real.exp (Sn - n * P)) := by
              simpa only [← hexp_id] using hν_bnd.2
            have h3 := mul_le_mul_of_nonneg_left hμ_bnd.1 (mul_nonneg hG_pos.le
              (mul_nonneg hG₀_pos.le (Real.exp_pos ((n : ℝ) * (P - Real.log lam))).le))
            have hcancel : G * (G₀ * Real.exp ((n : ℝ) * (P - Real.log lam))) *
                (G⁻¹ * Real.exp (Sn - n * P)) =
                G₀ * (Real.exp ((n : ℝ) * (P - Real.log lam)) * Real.exp (Sn - n * P)) := by
              field_simp [hG_pos.ne']
            linarith
          exact ⟨by have hof := ENNReal.ofReal_le_ofReal hreal1
                    rwa [ENNReal.ofReal_toReal (measure_ne_top μ _),
                      ENNReal.ofReal_mul (by positivity),
                      ENNReal.ofReal_toReal (measure_ne_top ν _)] at hof,
            by have hof := ENNReal.ofReal_le_ofReal hreal2
               rwa [ENNReal.ofReal_toReal (measure_ne_top ν _),
                 ENNReal.ofReal_mul (by positivity),
                 ENNReal.ofReal_toReal (measure_ne_top μ _)] at hof⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty, mul_zero,
            mul_zero]
          exact ⟨le_rfl, le_rfl⟩
      have hpart : (⋃ w ∈ (Finset.univ : Finset (Fin n → ι)), oneSidedCylinder T w) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left,
          mem_oneSidedCylinder_iff, Set.mem_univ, iff_true]
        exact ⟨fun j ↦ x.1 j.1, fun _ ↦ rfl⟩
      have hdisj : ((Finset.univ : Finset (Fin n → ι)) : Set (Fin n → ι)).PairwiseDisjoint
          (fun w ↦ oneSidedCylinder T w) := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| funext fun j ↦ (hx₁ j).symm.trans (hx₂ j)
      have hsum_μ : ∑ w : Fin n → ι, μ (oneSidedCylinder T w) = 1 := by
        rw [← measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_oneSidedCylinder T w),
          hpart, measure_univ]
      have hsum_ν : ∑ w : Fin n → ι, ν (oneSidedCylinder T w) = 1 := by
        rw [← measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_oneSidedCylinder T w),
          hpart, measure_univ]
      have hle1 : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal ((G * G₀) * Real.exp ((n : ℝ) * (Real.log lam - P))) :=
        hsum_μ ▸ (Finset.sum_le_sum fun w _ ↦ (hcmp w).1).trans_eq
          (by rw [← Finset.mul_sum, hsum_ν, mul_one])
      have hle2 : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal ((G * G₀) * Real.exp ((n : ℝ) * (P - Real.log lam))) :=
        hsum_ν ▸ (Finset.sum_le_sum fun w _ ↦ (hcmp w).2).trans_eq
          (by rw [← Finset.mul_sum, hsum_μ, mul_one])
      have hr1 : 1 ≤ (G * G₀) * Real.exp ((n : ℝ) * (Real.log lam - P)) := by
        simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (G * G₀) *
          Real.exp ((n : ℝ) * (Real.log lam - P)))] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
      have hr2 : 1 ≤ (G * G₀) * Real.exp ((n : ℝ) * (P - Real.log lam)) := by
        simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (G * G₀) *
          Real.exp ((n : ℝ) * (P - Real.log lam)))] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
      refine ⟨?_, hr1⟩
      have hinv_eq : (G * G₀)⁻¹ * Real.exp ((n : ℝ) * (Real.log lam - P)) =
          ((G * G₀) * Real.exp ((n : ℝ) * (P - Real.log lam)))⁻¹ := by
        rw [show Real.exp ((n : ℝ) * (Real.log lam - P)) =
          (Real.exp ((n : ℝ) * (P - Real.log lam)))⁻¹ by
            rw [← Real.exp_neg]; congr 1; ring, ← mul_inv]
      rw [hinv_eq]; exact inv_le_one_of_one_le₀ hr2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < Real.log lam - P := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (G * G₀) / (Real.log lam - P))
      have h2 : G * G₀ < Real.exp ((n : ℝ) * (Real.log lam - P)) := by
        simpa [Real.exp_log (mul_pos hG_pos hG₀_pos)] using
          Real.exp_lt_exp.mpr ((div_lt_iff₀ hpos).mp hn)
      have h4 := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (mul_pos hG_pos hG₀_pos))
      rw [inv_mul_cancel₀ (mul_pos hG_pos hG₀_pos).ne'] at h4
      linarith [(hratio n).1]
    · have hpos : 0 < P - Real.log lam := sub_pos.mpr hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (G * G₀) / (P - Real.log lam))
      have h1 : Real.log (G * G₀) < (n : ℝ) * (P - Real.log lam) := (div_lt_iff₀ hpos).mp hn
      have h3 : Real.exp ((n : ℝ) * (Real.log lam - P)) < (G * G₀)⁻¹ := by
        simpa [Real.exp_neg, Real.exp_log (mul_pos hG_pos hG₀_pos)] using
          Real.exp_lt_exp.mpr (by linarith : (n : ℝ) * (Real.log lam - P) < -Real.log (G * G₀))
      have h5 := mul_lt_mul_of_pos_left h3 (mul_pos hG_pos hG₀_pos)
      rw [mul_inv_cancel₀ (mul_pos hG_pos hG₀_pos).ne'] at h5
      linarith [(hratio n).2]
  have hle_cyl (n : ℕ) (w : Fin n → ι) :
      μ (oneSidedCylinder T w) ≤ ENNReal.ofReal (G * G₀) * ν (oneSidedCylinder T w) := by
    by_cases hne : (oneSidedCylinder T w).Nonempty
    · obtain ⟨x, hx⟩ := hne
      rw [show w = fun j : Fin n ↦ x.1 j.1 from funext fun j ↦ (hx j).symm]
      have h1 := (hGibbs.2 n x).2; have h2 := (hGibbs₀.2 n x).1; rw [hP_eq] at h1
      have hreal : (μ (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal ≤
          (G * G₀) * (ν (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1))).toReal := by
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hG_pos hG₀_pos).le
        have hcancel : G * G₀ * (G₀⁻¹ * Real.exp ((∑ j ∈ Finset.range n,
            ψ ((oneSidedMarkovShift T)^[j] x)) - n * Real.log lam)) =
            G * Real.exp ((∑ j ∈ Finset.range n, ψ ((oneSidedMarkovShift T)^[j] x)) -
              n * Real.log lam) := by field_simp [hG₀_pos.ne']
        linarith
      have hof := ENNReal.ofReal_le_ofReal hreal
      rwa [ENNReal.ofReal_toReal (measure_ne_top μ _),
        ENNReal.ofReal_mul (mul_pos hG_pos hG₀_pos).le,
        ENNReal.ofReal_toReal (measure_ne_top ν _)] at hof
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty, mul_zero]
  have hμ_le : μ ≤ ENNReal.ofReal (G * G₀) • ν := by
    set ρ_m : Measure (OneSidedMarkovSpace T) := μ + ν
    have _ : IsFiniteMeasure ρ_m := inferInstance
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [smul_apply, smul_eq_mul]
    have hreal : (μ E).toReal ≤ (G * G₀) * (ν E).toReal := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, S, hlt⟩ := exists_cylinderUnion_symmDiff_lt ρ_m hE
        (by positivity : (0 : ℝ) < ε / (1 + G * G₀))
      set A := ⋃ w ∈ S, oneSidedCylinder T w
      have hA_le : μ A ≤ ENNReal.ofReal (G * G₀) * ν A := by
        classical
        let Sf : Finset (Fin n → ι) := Set.toFinset S
        have hU : A = ⋃ w ∈ Sf, oneSidedCylinder T w := by ext x; simp [A, Sf]
        have hdisj : (Sf : Set (Fin n → ι)).PairwiseDisjoint (fun w ↦ oneSidedCylinder T w) :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
            hne <| funext fun j ↦ (hx₁ j).symm.trans (hx₂ j)
        rw [hU, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_oneSidedCylinder T w),
          measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_oneSidedCylinder T w),
          Finset.mul_sum]
        exact Finset.sum_le_sum fun w _ ↦ hle_cyl n w
      have hμ_sd : (μ (E ∆ A)).toReal ≤ (ρ_m (E ∆ A)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ρ_m _) (by simp [ρ_m])
      have hν_sd : (ν (E ∆ A)).toReal ≤ (ρ_m (E ∆ A)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ρ_m _) (by simp [ρ_m])
      have hμ_EA : (μ E).toReal ≤ (μ A).toReal + (μ (E ∆ A)).toReal :=
        by linarith [(abs_sub_le_iff.mp (abs_measure_sub_le_symmDiff μ E A)).1]
      have hν_AE : (ν A).toReal ≤ (ν E).toReal + (ν (E ∆ A)).toReal :=
        by linarith [(abs_sub_le_iff.mp (abs_measure_sub_le_symmDiff ν E A)).2]
      have hA_real : (μ A).toReal ≤ (G * G₀) * (ν A).toReal := by
        have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top ν A)) hA_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos hG_pos hG₀_pos).le] at hr
      have hcomb : (1 + G * G₀) * (ρ_m (E ∆ A)).toReal < ε := by
        have := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 1 + G * G₀)
        rwa [mul_div_cancel₀ _ (by positivity : (1 + G * G₀) ≠ 0)] at this
      nlinarith [mul_pos hG_pos hG₀_pos]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rwa [ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_mul (mul_pos hG_pos hG₀_pos).le,
      ENNReal.ofReal_toReal (measure_ne_top ν _)] at hof
  have hμ_ac : μ ≪ ν :=
    (Measure.absolutelyContinuous_of_le hμ_le).trans Measure.smul_absolutelyContinuous
  exact (ergodic_oneSidedMarkovShift H hprim).eq_of_absolutelyContinuous hmp hμ_ac

end IsRuelleGibbsEquilibrium

end BowenGibbsFromRuelle

/-! ### 4. Primitive SFT Corollaries -/

section PrimitiveSFTCorollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
  {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)

include hprim hρ0 hρ1 hψ

/-- **Uniqueness of shift-invariant Gibbs measures on primitive SFTs**: any two shift-invariant
probability measures satisfying Bowen's Gibbs property for the same $\rho$-Hölder potential `ψ`
are equal. -/
theorem eq_of_isGibbsMeasureFor {P₁ G₁ P₂ G₂ : ℝ}
    {μ₁ μ₂ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmp₁ : MeasurePreserving (oneSidedMarkovShift T) μ₁ μ₁)
    (hmp₂ : MeasurePreserving (oneSidedMarkovShift T) μ₂ μ₂)
    (hG₁ : IsGibbsMeasureFor T ψ P₁ G₁ μ₁) (hG₂ : IsGibbsMeasureFor T ψ P₂ G₂ μ₂) :
    μ₁ = μ₂ := by
  obtain ⟨_, _, _, _, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
  exact (IsRuelleGibbsEquilibrium.eq_of_isGibbsMeasureFor hRG hprim hmp₁ hG₁).trans
    (IsRuelleGibbsEquilibrium.eq_of_isGibbsMeasureFor hRG hprim hmp₂ hG₂).symm

/-- **Bowen's Proposition 1.14 for Gibbs measures**: any shift-invariant probability measure `μ`
satisfying `IsGibbsMeasureFor T ψ P G μ` for a $\rho$-Hölder potential `ψ` on a primitive
finite-alphabet SFT is exponentially $\psi$-mixing. -/
theorem isExpPsiMixing_of_isGibbsMeasureFor {P G : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hG : IsGibbsMeasureFor T ψ P G μ) :
    IsExpPsiMixing T μ := by
  obtain ⟨_, _, _, _, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
  rw [IsRuelleGibbsEquilibrium.eq_of_isGibbsMeasureFor hRG hprim hmp hG]
  exact IsRuelleGibbsEquilibrium.isExpPsiMixing hRG hprim

/-- **Ergodicity of shift-invariant Gibbs measures**: any shift-invariant probability measure `μ`
satisfying `IsGibbsMeasureFor T ψ P G μ` for a $\rho$-Hölder potential `ψ` on a primitive
finite-alphabet SFT is ergodic. -/
theorem ergodic_of_isGibbsMeasureFor {P G : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hG : IsGibbsMeasureFor T ψ P G μ) :
    Ergodic (oneSidedMarkovShift T) μ := by
  obtain ⟨_, _, _, _, _, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 hψ
  rw [IsRuelleGibbsEquilibrium.eq_of_isGibbsMeasureFor hRG hprim hmp hG]
  exact IsRuelleGibbsEquilibrium.ergodic_oneSidedMarkovShift hRG hprim

end PrimitiveSFTCorollaries

end PaperLib.Dynamics
