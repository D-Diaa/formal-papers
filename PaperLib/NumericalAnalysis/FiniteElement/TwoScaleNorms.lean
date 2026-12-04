module

public import PaperLib.NumericalAnalysis.FiniteElement.TwoScaleFormulation

/-!
# Two-Scale Energy and Sobolev Norms with Norm Equivalence

This module equips `FiniteElement.TwoScaleSpace V_H W_loc` with the two coupled norms of the
two-scale Petrov–Galerkin LOD formulation:

1. **Two-scale energy norm** `FiniteElement.twoScaleANorm`
   (`√(‖u_H - ∑ t, u_t‖_a² + ρ ∑ t, ‖Q_{ℓ,t} u_H - u_t‖_a²)`), together with nonnegativity,
   positive homogeneity, negation invariance, triangle inequality, and definiteness under coarse
   projection stability.
2. **Two-scale `H¹` norm** `FiniteElement.twoScaleSnorm`
   (`√(‖u_H‖² + ρ ∑ t, ‖Q_{ℓ,t} u_H - u_t‖²)`), together with full norm axioms and the error
   cancellation identity `FiniteElement.twoScaleSnorm_twoScaleLift_sub`.
3. **Two-sided norm equivalence** (`FiniteElement.twoScaleANorm_equiv_twoScaleSnorm`):
   `C_I⁻¹ * √α * twoScaleSnorm u ≤ twoScaleANorm u ≤ √3 * √(1 + C_ovl) * √β * twoScaleSnorm u`.
-/

noncomputable section

namespace FiniteElement

open scoped BigOperators

universe u w

section TwoScaleNorms

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w} [Fintype ι_T]

/-- The weighted two-scale energy norm `‖u‖_{A}` on `TwoScaleSpace V_H W_loc`:
`twoScaleANorm h_a W_loc a_loc ρ V_H u = √(‖u_H - ∑ u_t‖_a² + ρ ∑ ‖Q_{ℓ,t} u_H - u_t‖_a²)`. -/
public def twoScaleANorm {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) : ℝ :=
  Real.sqrt
    (energyNorm a (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 +
      ρ * ∑ t : ι_T, energyNorm a
        ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) ^ 2)

/-- Definitional unfolding of `FiniteElement.twoScaleANorm`. -/
public theorem twoScaleANorm_def {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H u =
      Real.sqrt
        (energyNorm a (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 +
          ρ * ∑ t : ι_T, energyNorm a
            ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
              ((WithLp.ofLp u).2.ofLp t : V)) ^ 2) := by
  rfl

/-- Nonnegativity of `FiniteElement.twoScaleANorm`. -/
@[simp]
public theorem twoScaleANorm_nonneg {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    0 ≤ twoScaleANorm h_a W_loc a_loc ρ V_H u :=
  Real.sqrt_nonneg _

/-- Squared formula for `FiniteElement.twoScaleANorm`. -/
public theorem sq_twoScaleANorm {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 =
      energyNorm a (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 +
        ρ * ∑ t : ι_T, energyNorm a
          ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 := by
  rw [twoScaleANorm_def]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _)
    (mul_nonneg hρ (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)))

/-- Vanishing of `FiniteElement.twoScaleANorm` at `0`. -/
@[simp]
public theorem twoScaleANorm_zero {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V) :
    twoScaleANorm h_a W_loc a_loc ρ V_H 0 = 0 := by
  simp [twoScaleANorm_def]

/-- Positive homogeneity of `FiniteElement.twoScaleANorm`. -/
public theorem twoScaleANorm_smul {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (c : ℝ) (u : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H (c • u) =
      |c| * twoScaleANorm h_a W_loc a_loc ρ V_H u := by
  rw [twoScaleANorm_def, twoScaleANorm_def]
  have h1 : energyNorm a
      (((WithLp.ofLp (c • u)).1 : V) - ∑ t : ι_T, ((WithLp.ofLp (c • u)).2.ofLp t : V)) ^ 2 =
      c ^ 2 * energyNorm a
        (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 := by
    have hv : (((WithLp.ofLp (c • u)).1 : V) -
        ∑ t : ι_T, ((WithLp.ofLp (c • u)).2.ofLp t : V)) =
        c • (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) := by
      simp [Finset.smul_sum, smul_sub]
    rw [hv, energyNorm_smul, mul_pow, sq_abs]
  have h2 : ∑ t : ι_T, energyNorm a
      ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp (c • u)).1 : V) : V) -
        ((WithLp.ofLp (c • u)).2.ofLp t : V)) ^ 2 =
      c ^ 2 * ∑ t : ι_T, energyNorm a
        ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hv : (localCorrector h_a W_loc a_loc t ((WithLp.ofLp (c • u)).1 : V) : V) -
        ((WithLp.ofLp (c • u)).2.ofLp t : V) =
        c • ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) := by
      change (localCorrector h_a W_loc a_loc t (c • ((WithLp.ofLp u).1 : V)) : V) -
          c • ((WithLp.ofLp u).2.ofLp t : V) = _
      rw [map_smul, Submodule.coe_smul, smul_sub]
    rw [hv, energyNorm_smul, mul_pow, sq_abs]
  rw [h1, h2]
  have hfac : c ^ 2 * energyNorm a
      (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 +
      ρ * (c ^ 2 * ∑ t : ι_T, energyNorm a
        ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) ^ 2) =
      c ^ 2 * (energyNorm a
        (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 +
        ρ * ∑ t : ι_T, energyNorm a
          ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)) ^ 2) := by
    ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `FiniteElement.twoScaleANorm`. -/
@[simp]
public theorem twoScaleANorm_neg {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H (-u) = twoScaleANorm h_a W_loc a_loc ρ V_H u := by
  simpa [abs_neg, abs_one, one_mul] using twoScaleANorm_smul h_a W_loc a_loc ρ V_H (-1) u

private theorem euclid_option_norm_add_le {α : Type*} [Fintype α]
    (f g h : Option α → ℝ) (hf_nn : ∀ i, 0 ≤ f i) (hadd : ∀ i, f i ≤ g i + h i) :
    Real.sqrt (∑ i : Option α, f i ^ 2) ≤
      Real.sqrt (∑ i : Option α, g i ^ 2) + Real.sqrt (∑ i : Option α, h i ^ 2) := by
  let vg : EuclideanSpace ℝ (Option α) := (EuclideanSpace.equiv (Option α) ℝ).symm g
  let vh : EuclideanSpace ℝ (Option α) := (EuclideanSpace.equiv (Option α) ℝ).symm h
  have h1 : ∑ i : Option α, f i ^ 2 ≤ ∑ i : Option α, (g i + h i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hf_nn i) (hadd i) 2
  have h2 : Real.sqrt (∑ i : Option α, (g i + h i) ^ 2) = ‖vg + vh‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [vg, vh, Real.norm_eq_abs, sq_abs]
  have h3 : ‖vg‖ = Real.sqrt (∑ i : Option α, g i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [vg, Real.norm_eq_abs, sq_abs]
  have h4 : ‖vh‖ = Real.sqrt (∑ i : Option α, h i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [vh, Real.norm_eq_abs, sq_abs]
  calc Real.sqrt (∑ i : Option α, f i ^ 2)
      ≤ Real.sqrt (∑ i : Option α, (g i + h i) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖vg + vh‖ := h2
    _ ≤ ‖vg‖ + ‖vh‖ := norm_add_le vg vh
    _ = Real.sqrt (∑ i : Option α, g i ^ 2) + Real.sqrt (∑ i : Option α, h i ^ 2) := by
        rw [h3, h4]

/-- Triangle inequality for `FiniteElement.twoScaleANorm`. -/
public theorem twoScaleANorm_add_le {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (V_H : Submodule ℝ V)
    (u v : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H (u + v) ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H u + twoScaleANorm h_a W_loc a_loc ρ V_H v := by
  have hpsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  let comp (x : TwoScaleSpace V_H W_loc) : Option ι_T → ℝ :=
    Option.rec
      (energyNorm a (((WithLp.ofLp x).1 : V) - ∑ t : ι_T, ((WithLp.ofLp x).2.ofLp t : V)))
      (fun t ↦ Real.sqrt ρ * energyNorm a
        ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp x).1 : V) : V) -
          ((WithLp.ofLp x).2.ofLp t : V)))
  have hsq : ∀ x : TwoScaleSpace V_H W_loc,
      twoScaleANorm h_a W_loc a_loc ρ V_H x = Real.sqrt (∑ i : Option ι_T, comp x i ^ 2) := by
    intro x
    rw [twoScaleANorm_def, Fintype.sum_option]
    refine congrArg Real.sqrt ?_
    simp only [comp, mul_pow, Real.sq_sqrt hρ, ← Finset.mul_sum]
  rw [hsq (u + v), hsq u, hsq v]
  refine euclid_option_norm_add_le (comp (u + v)) (comp u) (comp v)
    (fun i ↦ by
      cases i with
      | none => exact energyNorm_nonneg _ _
      | some t => exact mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))
    (fun i ↦ ?_)
  cases i with
  | none =>
      have hv : (((WithLp.ofLp (u + v)).1 : V) -
          ∑ t : ι_T, ((WithLp.ofLp (u + v)).2.ofLp t : V)) =
          (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) +
            (((WithLp.ofLp v).1 : V) - ∑ t : ι_T, ((WithLp.ofLp v).2.ofLp t : V)) := by
        simp [Finset.sum_add_distrib]
        abel
      simpa only [comp, hv] using energyNorm_add_le hsym hpsd _ _
  | some t =>
      dsimp [comp]
      have hv : (localCorrector h_a W_loc a_loc t
            (((WithLp.fst u : V_H) : V) + ((WithLp.fst v : V_H) : V)) : V) -
          (((WithLp.snd u).ofLp t : V) + ((WithLp.snd v).ofLp t : V)) =
          ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)) +
            ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp v).1 : V) : V) -
              ((WithLp.ofLp v).2.ofLp t : V)) := by
        rw [map_add, Submodule.coe_add]
        change (localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) +
            (localCorrector h_a W_loc a_loc t ((WithLp.ofLp v).1 : V) : V) -
            (((WithLp.ofLp u).2.ofLp t : V) + ((WithLp.ofLp v).2.ofLp t : V)) = _
        abel
      rw [hv, ← mul_add]
      exact mul_le_mul_of_nonneg_left (energyNorm_add_le hsym hpsd _ _) (Real.sqrt_nonneg _)

/-- Triangle difference inequality for `FiniteElement.twoScaleANorm`. -/
public theorem twoScaleANorm_sub_le {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (V_H : Submodule ℝ V)
    (u v : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H (u - v) ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H u + twoScaleANorm h_a W_loc a_loc ρ V_H v := by
  rw [sub_eq_add_neg]
  simpa only [twoScaleANorm_neg h_a W_loc a_loc ρ V_H v] using
    twoScaleANorm_add_le h_a hsym W_loc a_loc hρ V_H u (-v)

/-- Definiteness of `FiniteElement.twoScaleANorm` under coercivity of `a`, `0 < ρ`, and coarse
projection stability `‖u_H‖ ≤ C_I * ‖u_H - ∑ t, u_t‖`. -/
public theorem twoScaleANorm_eq_zero_iff {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ α C_I : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (V_H : Submodule ℝ V)
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H u = 0 ↔ u = 0 := by
  constructor
  · intro hz
    have hsq := sq_twoScaleANorm h_a W_loc a_loc hρ.le V_H u
    rw [hz, zero_pow two_ne_zero] at hsq
    have h2_nonneg : 0 ≤ ρ * ∑ t : ι_T, energyNorm a
        ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 :=
      mul_nonneg hρ.le (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    have h1_zero : energyNorm a
        (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) = 0 := by
      have hsq1 : energyNorm a
          (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 = 0 := by
        linarith [sq_nonneg (energyNorm a
          (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)))]
      exact sq_eq_zero_iff.mp hsq1
    have hnorm_diff :
        ‖((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)‖ = 0 := by
      have hs := sqrt_mul_norm_le_energyNorm hα.le hcoer
        (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V))
      rw [h1_zero] at hs
      have hmul : Real.sqrt α *
          ‖((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)‖ = 0 :=
        le_antisymm hs (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      exact (mul_eq_zero.mp hmul).resolve_left (Real.sqrt_pos.mpr hα).ne'
    have huH_zero : ((WithLp.ofLp u).1 : V) = 0 := by
      have hs := hstab (WithLp.ofLp u).1 (fun t ↦ ((WithLp.ofLp u).2.ofLp t : V))
        (fun t ↦ ((WithLp.ofLp u).2.ofLp t).2)
      rw [hnorm_diff, mul_zero] at hs
      exact norm_eq_zero.mp (le_antisymm hs (norm_nonneg _))
    have hsum_zero : ∑ t : ι_T, energyNorm a
        ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 = 0 := by
      have hmul : ρ * ∑ t : ι_T, energyNorm a
          ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)) ^ 2 = 0 := by
        linarith [sq_nonneg (energyNorm a
          (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V)))]
      exact (mul_eq_zero.mp hmul).resolve_left hρ.ne'
    have hut_zero : ∀ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V) = 0 := by
      intro t
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg (energyNorm a _))).mp
        hsum_zero t (Finset.mem_univ t)
      have het : energyNorm a
          ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)) = 0 :=
        sq_eq_zero_iff.mp hterm
      rw [huH_zero, map_zero, Submodule.coe_zero, zero_sub, energyNorm_neg] at het
      have hs := sqrt_mul_norm_le_energyNorm hα.le hcoer ((WithLp.ofLp u).2.ofLp t : V)
      rw [het] at hs
      have hmul : Real.sqrt α * ‖((WithLp.ofLp u).2.ofLp t : V)‖ = 0 :=
        le_antisymm hs (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      exact norm_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Real.sqrt_pos.mpr hα).ne')
    apply WithLp.ofLp_injective 2
    refine Prod.ext (Subtype.ext huH_zero) ?_
    apply PiLp.ext
    intro t
    exact Subtype.ext (hut_zero t)
  · intro hu0
    rw [hu0, twoScaleANorm_zero]

/-- The weighted two-scale `H¹` norm `‖u‖_{1,𝒱}` on `TwoScaleSpace V_H W_loc`:
`twoScaleSnorm h_a W_loc a_loc ρ V_H u = √(‖u_H‖² + ρ ∑ ‖Q_{ℓ,t} u_H - u_t‖²)`. -/
public def twoScaleSnorm {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) : ℝ :=
  Real.sqrt
    (‖((WithLp.ofLp u).1 : V)‖ ^ 2 +
      ρ * ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
        ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2)

/-- Definitional unfolding of `FiniteElement.twoScaleSnorm`. -/
public theorem twoScaleSnorm_def {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H u =
      Real.sqrt
        (‖((WithLp.ofLp u).1 : V)‖ ^ 2 +
          ρ * ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2) := by
  rfl

/-- Nonnegativity of `FiniteElement.twoScaleSnorm`. -/
@[simp]
public theorem twoScaleSnorm_nonneg {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    0 ≤ twoScaleSnorm h_a W_loc a_loc ρ V_H u :=
  Real.sqrt_nonneg _

/-- Squared formula for `FiniteElement.twoScaleSnorm`. -/
public theorem sq_twoScaleSnorm {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H u ^ 2 =
      ‖((WithLp.ofLp u).1 : V)‖ ^ 2 +
        ρ * ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 := by
  rw [twoScaleSnorm_def]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _)
    (mul_nonneg hρ (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)))

/-- Vanishing of `FiniteElement.twoScaleSnorm` at `0`. -/
@[simp]
public theorem twoScaleSnorm_zero {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H 0 = 0 := by
  simp [twoScaleSnorm_def]

/-- Positive homogeneity of `FiniteElement.twoScaleSnorm`. -/
public theorem twoScaleSnorm_smul {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (c : ℝ) (u : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H (c • u) =
      |c| * twoScaleSnorm h_a W_loc a_loc ρ V_H u := by
  rw [twoScaleSnorm_def, twoScaleSnorm_def]
  have h1 : ‖((WithLp.ofLp (c • u)).1 : V)‖ ^ 2 = c ^ 2 * ‖((WithLp.ofLp u).1 : V)‖ ^ 2 := by
    have hv : ((WithLp.ofLp (c • u)).1 : V) = c • ((WithLp.ofLp u).1 : V) := rfl
    rw [hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp (c • u)).1 : V) : V) -
      ((WithLp.ofLp (c • u)).2.ofLp t : V)‖ ^ 2 =
      c ^ 2 * ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
        ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hv : (localCorrector h_a W_loc a_loc t ((WithLp.ofLp (c • u)).1 : V) : V) -
        ((WithLp.ofLp (c • u)).2.ofLp t : V) =
        c • ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) := by
      change (localCorrector h_a W_loc a_loc t (c • ((WithLp.ofLp u).1 : V)) : V) -
          c • ((WithLp.ofLp u).2.ofLp t : V) = _
      rw [map_smul, Submodule.coe_smul, smul_sub]
    rw [hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h1, h2]
  have hfac : c ^ 2 * ‖((WithLp.ofLp u).1 : V)‖ ^ 2 +
      ρ * (c ^ 2 * ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
        ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2) =
      c ^ 2 * (‖((WithLp.ofLp u).1 : V)‖ ^ 2 +
        ρ * ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2) := by
    ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `FiniteElement.twoScaleSnorm`. -/
@[simp]
public theorem twoScaleSnorm_neg {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H (-u) = twoScaleSnorm h_a W_loc a_loc ρ V_H u := by
  simpa [abs_neg, abs_one, one_mul] using twoScaleSnorm_smul h_a W_loc a_loc ρ V_H (-1) u

/-- Triangle inequality for `FiniteElement.twoScaleSnorm`. -/
public theorem twoScaleSnorm_add_le {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (V_H : Submodule ℝ V)
    (u v : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H (u + v) ≤
      twoScaleSnorm h_a W_loc a_loc ρ V_H u + twoScaleSnorm h_a W_loc a_loc ρ V_H v := by
  let comp (x : TwoScaleSpace V_H W_loc) : Option ι_T → ℝ :=
    Option.rec
      ‖((WithLp.ofLp x).1 : V)‖
      (fun t ↦ Real.sqrt ρ * ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp x).1 : V) : V) -
        ((WithLp.ofLp x).2.ofLp t : V)‖)
  have hsq : ∀ x : TwoScaleSpace V_H W_loc,
      twoScaleSnorm h_a W_loc a_loc ρ V_H x = Real.sqrt (∑ i : Option ι_T, comp x i ^ 2) := by
    intro x
    rw [twoScaleSnorm_def, Fintype.sum_option]
    refine congrArg Real.sqrt ?_
    simp only [comp, mul_pow, Real.sq_sqrt hρ, ← Finset.mul_sum]
  rw [hsq (u + v), hsq u, hsq v]
  refine euclid_option_norm_add_le (comp (u + v)) (comp u) (comp v)
    (fun i ↦ by
      cases i with
      | none => exact norm_nonneg _
      | some t => exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (fun i ↦ ?_)
  cases i with
  | none =>
      have hv : ((WithLp.ofLp (u + v)).1 : V) =
          ((WithLp.ofLp u).1 : V) + ((WithLp.ofLp v).1 : V) := rfl
      simpa only [comp, hv] using norm_add_le _ _
  | some t =>
      dsimp [comp]
      have hv : (localCorrector h_a W_loc a_loc t
            (((WithLp.fst u : V_H) : V) + ((WithLp.fst v : V_H) : V)) : V) -
          (((WithLp.snd u).ofLp t : V) + ((WithLp.snd v).ofLp t : V)) =
          ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)) +
            ((localCorrector h_a W_loc a_loc t ((WithLp.ofLp v).1 : V) : V) -
              ((WithLp.ofLp v).2.ofLp t : V)) := by
        rw [map_add, Submodule.coe_add]
        change (localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) +
            (localCorrector h_a W_loc a_loc t ((WithLp.ofLp v).1 : V) : V) -
            (((WithLp.ofLp u).2.ofLp t : V) + ((WithLp.ofLp v).2.ofLp t : V)) = _
        abel
      rw [hv, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

/-- Triangle difference inequality for `FiniteElement.twoScaleSnorm`. -/
public theorem twoScaleSnorm_sub_le {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (V_H : Submodule ℝ V)
    (u v : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H (u - v) ≤
      twoScaleSnorm h_a W_loc a_loc ρ V_H u + twoScaleSnorm h_a W_loc a_loc ρ V_H v := by
  rw [sub_eq_add_neg]
  simpa only [twoScaleSnorm_neg h_a W_loc a_loc ρ V_H v] using
    twoScaleSnorm_add_le h_a W_loc a_loc hρ V_H u (-v)

/-- Definiteness of `FiniteElement.twoScaleSnorm` when `0 < ρ`. -/
public theorem twoScaleSnorm_eq_zero_iff {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ) (V_H : Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H u = 0 ↔ u = 0 := by
  constructor
  · intro hz
    have hsq := sq_twoScaleSnorm h_a W_loc a_loc hρ.le V_H u
    rw [hz, zero_pow two_ne_zero] at hsq
    have h2_nonneg : 0 ≤ ρ * ∑ t : ι_T,
        ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 :=
      mul_nonneg hρ.le (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    have huH_zero : ((WithLp.ofLp u).1 : V) = 0 := by
      have h1 : ‖((WithLp.ofLp u).1 : V)‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖((WithLp.ofLp u).1 : V)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hsum_zero : ∑ t : ι_T,
        ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 = 0 := by
      have hmul : ρ * ∑ t : ι_T,
          ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖((WithLp.ofLp u).1 : V)‖]
      exact (mul_eq_zero.mp hmul).resolve_left hρ.ne'
    have hut_zero : ∀ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V) = 0 := by
      intro t
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg _)).mp
        hsum_zero t (Finset.mem_univ t)
      have het : ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)‖ = 0 :=
        sq_eq_zero_iff.mp hterm
      rw [huH_zero, map_zero, Submodule.coe_zero, zero_sub, norm_neg, norm_eq_zero] at het
      exact het
    apply WithLp.ofLp_injective 2
    refine Prod.ext (Subtype.ext huH_zero) ?_
    apply PiLp.ext
    intro t
    exact Subtype.ext (hut_zero t)
  · intro hu0
    rw [hu0, twoScaleSnorm_zero]

/-- Explicit identity for `twoScaleSnorm` at the error `twoScaleLift h_a h_pg ℓ - u`, matching
the cancellation `Q_{ℓ,T}(u_H^* - u_H) - (Q_{ℓ,T}(u_H^*) - u_T) = u_T - Q_{ℓ,T}(u_H)`. -/
public theorem twoScaleSnorm_twoScaleLift_sub {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    (ρ : ℝ) (ℓ : StrongDual ℝ V) (u : TwoScaleSpace V_H W_loc) :
    twoScaleSnorm h_a W_loc a_loc ρ V_H (twoScaleLift h_a h_pg ℓ - u) =
      Real.sqrt
        (‖(pgLodCoarseSol h_pg ℓ : V) - ((WithLp.ofLp u).1 : V)‖ ^ 2 +
          ρ * ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
            ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2) := by
  rw [twoScaleSnorm_def]
  have hdiff : ((WithLp.ofLp (twoScaleLift h_a h_pg ℓ - u)).1 : V) =
      (pgLodCoarseSol h_pg ℓ : V) - ((WithLp.ofLp u).1 : V) := by
    rw [← twoScaleCoarse_apply V_H W_loc, map_sub, twoScaleCoarse_twoScaleLift,
      twoScaleCoarse_apply, Submodule.coe_sub]
  have hfine : ∀ t : ι_T,
      ((WithLp.ofLp (twoScaleLift h_a h_pg ℓ - u)).2.ofLp t : V) =
        (localCorrector h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V) := by
    intro t
    rw [← twoScaleFine_apply V_H W_loc, map_sub, PiLp.sub_apply,
      twoScaleFine_ofLp_twoScaleLift, twoScaleFine_apply, Submodule.coe_sub]
  have hsum_eq : ∑ t : ι_T,
      ‖(localCorrector h_a W_loc a_loc t
          ((WithLp.ofLp (twoScaleLift h_a h_pg ℓ - u)).1 : V) : V) -
        ((WithLp.ofLp (twoScaleLift h_a h_pg ℓ - u)).2.ofLp t : V)‖ ^ 2 =
      ∑ t : ι_T, ‖(localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) -
        ((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hdiff, hfine t]
    have hvec : (localCorrector h_a W_loc a_loc t
          ((pgLodCoarseSol h_pg ℓ : V) - ((WithLp.ofLp u).1 : V)) : V) -
        ((localCorrector h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V) : V) -
          ((WithLp.ofLp u).2.ofLp t : V)) =
        ((WithLp.ofLp u).2.ofLp t : V) -
          (localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) : V) := by
      rw [map_sub, Submodule.coe_sub]
      abel
    rw [hvec, norm_sub_rev]
  rw [hsum_eq, hdiff]

/-- **Two-scale norm equivalence**:
`C_I⁻¹ * √α * twoScaleSnorm u ≤ twoScaleANorm u ≤ √3 * √(1 + C_ovl) * √β * twoScaleSnorm u`. -/
public theorem twoScaleANorm_equiv_twoScaleSnorm {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hsym_loc : ∀ t : ι_T, ∀ u v : V, a_loc t u v = a_loc t v u)
    (hpsd_loc : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    {α β C_I C_ovl ρ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hCI : 1 ≤ C_I)
    (hCovl : 0 ≤ C_ovl) (hρ : 1 ≤ ρ)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (V_H : Submodule ℝ V)
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (u : TwoScaleSpace V_H W_loc) :
    (C_I⁻¹ * Real.sqrt α) * twoScaleSnorm h_a W_loc a_loc ρ V_H u ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H u ∧
    twoScaleANorm h_a W_loc a_loc ρ V_H u ≤
      Real.sqrt 3 * Real.sqrt (1 + C_ovl) * Real.sqrt β *
        twoScaleSnorm h_a W_loc a_loc ρ V_H u := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  have hρ_nonneg : 0 ≤ ρ := by linarith
  have hCI_pos : 0 < C_I := by linarith
  set uH : V := ((WithLp.ofLp u).1 : V)
  set uf : ι_T → V := fun t ↦ ((WithLp.ofLp u).2.ofLp t : V)
  set Q : ι_T → V := fun t ↦ (localCorrector h_a W_loc a_loc t uH : V)
  constructor
  · have h_coer_e : ∀ w : V, ‖w‖ ^ 2 ≤ α⁻¹ * energyNorm a w ^ 2 := by
      intro w
      rw [sq_energyNorm hapsd, le_inv_mul_iff₀ hα]
      nlinarith [hcoer w]
    have h1 : ‖uH‖ ^ 2 ≤ (C_I ^ 2 * α⁻¹) * energyNorm a (uH - ∑ t : ι_T, uf t) ^ 2 := by
      have hs : ‖uH‖ ≤ C_I * ‖uH - ∑ t : ι_T, uf t‖ :=
        hstab (WithLp.ofLp u).1 uf (fun t ↦ ((WithLp.ofLp u).2.ofLp t).2)
      have hs2 : ‖uH‖ ^ 2 ≤ C_I ^ 2 * ‖uH - ∑ t : ι_T, uf t‖ ^ 2 := by
        calc ‖uH‖ ^ 2 ≤ (C_I * ‖uH - ∑ t : ι_T, uf t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hs 2
          _ = C_I ^ 2 * ‖uH - ∑ t : ι_T, uf t‖ ^ 2 := by ring
      have hce := mul_le_mul_of_nonneg_left (h_coer_e (uH - ∑ t : ι_T, uf t)) (sq_nonneg C_I)
      nlinarith
    have h2 : ρ * ∑ t : ι_T, ‖Q t - uf t‖ ^ 2 ≤
        (C_I ^ 2 * α⁻¹) * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := by
      have hsum_le : ∑ t : ι_T, ‖Q t - uf t‖ ^ 2 ≤
          α⁻¹ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ ↦ h_coer_e (Q t - uf t)
      have hCI2 : 1 ≤ C_I ^ 2 := by nlinarith
      have hρ_le : ρ * ∑ t : ι_T, ‖Q t - uf t‖ ^ 2 ≤
          α⁻¹ * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hsum_le hρ_nonneg
        linarith
      have hnn : 0 ≤ α⁻¹ * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := by positivity
      calc ρ * ∑ t : ι_T, ‖Q t - uf t‖ ^ 2
          ≤ α⁻¹ * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := hρ_le
        _ ≤ C_I ^ 2 * (α⁻¹ * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2)) :=
            le_mul_of_one_le_left hnn hCI2
        _ = (C_I ^ 2 * α⁻¹) * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := by ring
    have hsq_le : (C_I⁻¹ * Real.sqrt α) ^ 2 * twoScaleSnorm h_a W_loc a_loc ρ V_H u ^ 2 ≤
        twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 := by
      rw [sq_twoScaleSnorm h_a W_loc a_loc hρ_nonneg,
        sq_twoScaleANorm h_a W_loc a_loc hρ_nonneg]
      have hS_le : twoScaleSnorm h_a W_loc a_loc ρ V_H u ^ 2 ≤
          (C_I ^ 2 * α⁻¹) * twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 := by
        rw [sq_twoScaleSnorm h_a W_loc a_loc hρ_nonneg,
          sq_twoScaleANorm h_a W_loc a_loc hρ_nonneg]
        linarith
      have hpow : (C_I⁻¹ * Real.sqrt α) ^ 2 = (C_I ^ 2 * α⁻¹)⁻¹ := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hα.le, mul_inv, inv_inv]
      have hm := mul_le_mul_of_nonneg_left hS_le (show 0 ≤ (C_I ^ 2 * α⁻¹)⁻¹ by positivity)
      rw [sq_twoScaleSnorm h_a W_loc a_loc hρ_nonneg,
        sq_twoScaleANorm h_a W_loc a_loc hρ_nonneg] at hm
      have hinv : (C_I ^ 2 * α⁻¹)⁻¹ * (C_I ^ 2 * α⁻¹) = 1 := by
        field_simp [hCI_pos.ne', hα.ne']
      calc (C_I⁻¹ * Real.sqrt α) ^ 2 * (‖uH‖ ^ 2 + ρ * ∑ t : ι_T, ‖Q t - uf t‖ ^ 2)
          = (C_I ^ 2 * α⁻¹)⁻¹ * (‖uH‖ ^ 2 + ρ * ∑ t : ι_T, ‖Q t - uf t‖ ^ 2) := by rw [hpow]
        _ ≤ (C_I ^ 2 * α⁻¹)⁻¹ * ((C_I ^ 2 * α⁻¹) * (energyNorm a (uH - ∑ t : ι_T, uf t) ^ 2 +
              ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2)) := hm
        _ = energyNorm a (uH - ∑ t : ι_T, uf t) ^ 2 +
              ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 := by
            rw [← mul_assoc, hinv, one_mul]
    have hs := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_sq (twoScaleSnorm_nonneg _ _ _ _ _ _),
      Real.sqrt_sq (twoScaleANorm_nonneg _ _ _ _ _ _)] at hs
  · have htri : energyNorm a (uH - ∑ t : ι_T, uf t) ≤
        energyNorm a uH + energyNorm a (∑ t : ι_T, (Q t - uf t)) +
          energyNorm a (∑ t : ι_T, Q t) := by
      have hvec : uH - ∑ t : ι_T, uf t =
          (uH + ∑ t : ι_T, (Q t - uf t)) - ∑ t : ι_T, Q t := by
        simp only [Finset.sum_sub_distrib]
        abel
      rw [hvec]
      exact (energyNorm_sub_le hsym hapsd _ _).trans
        (add_le_add (energyNorm_add_le hsym hapsd _ _) le_rfl)
    have htri_sq : energyNorm a (uH - ∑ t : ι_T, uf t) ^ 2 ≤
        3 * energyNorm a uH ^ 2 + 3 * energyNorm a (∑ t : ι_T, (Q t - uf t)) ^ 2 +
          3 * energyNorm a (∑ t : ι_T, Q t) ^ 2 := by
      have hs := pow_le_pow_left₀ (energyNorm_nonneg _ _) htri 2
      have h3 : (energyNorm a uH + energyNorm a (∑ t : ι_T, (Q t - uf t)) +
          energyNorm a (∑ t : ι_T, Q t)) ^ 2 ≤
          3 * energyNorm a uH ^ 2 + 3 * energyNorm a (∑ t : ι_T, (Q t - uf t)) ^ 2 +
            3 * energyNorm a (∑ t : ι_T, Q t) ^ 2 := by
        nlinarith [sq_nonneg (energyNorm a uH - energyNorm a (∑ t : ι_T, (Q t - uf t))),
          sq_nonneg (energyNorm a (∑ t : ι_T, (Q t - uf t)) - energyNorm a (∑ t : ι_T, Q t)),
          sq_nonneg (energyNorm a (∑ t : ι_T, Q t) - energyNorm a uH)]
      exact hs.trans h3
    have hovl_d : energyNorm a (∑ t : ι_T, (Q t - uf t)) ^ 2 ≤
        C_ovl * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 :=
      h_ovl (fun t ↦ Q t - uf t) fun t ↦
        Submodule.sub_mem (W_loc t) (localCorrector h_a W_loc a_loc t uH).2
          ((WithLp.ofLp u).2.ofLp t).2
    have hovl_Q : energyNorm a (∑ t : ι_T, Q t) ^ 2 ≤
        C_ovl * ∑ t : ι_T, energyNorm a (Q t) ^ 2 :=
      h_ovl Q fun t ↦ (localCorrector h_a W_loc a_loc t uH).2
    have hQ_stab : ∑ t : ι_T, energyNorm a (Q t) ^ 2 ≤ energyNorm a uH ^ 2 :=
      sum_energyNorm_localCorrector_sq_le h_a W_loc a_loc hsum hsym_loc hpsd_loc uH
    have h_bdd_e : ∀ w : V, energyNorm a w ^ 2 ≤ β * ‖w‖ ^ 2 := by
      intro w
      rw [sq_energyNorm hapsd]
      exact hbdd w
    have h_diff_ρ : C_ovl * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 ≤
        C_ovl * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := by
      have hnn : 0 ≤ ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 :=
        Finset.sum_nonneg fun t _ ↦ sq_nonneg _
      have h1 : ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 ≤
          ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 := le_mul_of_one_le_left hnn hρ
      exact mul_le_mul_of_nonneg_left h1 hCovl
    have hA_le_energy : twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 ≤
        3 * (1 + C_ovl) * energyNorm a uH ^ 2 +
          3 * (1 + C_ovl) * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := by
      rw [sq_twoScaleANorm h_a W_loc a_loc hρ_nonneg]
      have hQ_mul : 3 * energyNorm a (∑ t : ι_T, Q t) ^ 2 ≤ 3 * C_ovl * energyNorm a uH ^ 2 := by
        nlinarith [hovl_Q, hQ_stab]
      have hd_mul : 3 * energyNorm a (∑ t : ι_T, (Q t - uf t)) ^ 2 ≤
          3 * C_ovl * (ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2) := by
        nlinarith [hovl_d, h_diff_ρ]
      have hf_nn : 0 ≤ ρ * ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 :=
        mul_nonneg hρ_nonneg (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
      nlinarith
    have huH_bdd : energyNorm a uH ^ 2 ≤ β * ‖uH‖ ^ 2 := h_bdd_e uH
    have hf_bdd : ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2 ≤ β * ∑ t : ι_T, ‖Q t - uf t‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ h_bdd_e (Q t - uf t)
    have hsq_le : twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 ≤
        (Real.sqrt 3 * Real.sqrt (1 + C_ovl) * Real.sqrt β) ^ 2 *
          twoScaleSnorm h_a W_loc a_loc ρ V_H u ^ 2 := by
      rw [sq_twoScaleSnorm h_a W_loc a_loc hρ_nonneg]
      have hcoef : (Real.sqrt 3 * Real.sqrt (1 + C_ovl) * Real.sqrt β) ^ 2 =
          3 * (1 + C_ovl) * β := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith),
          Real.sq_sqrt hβ]
      rw [hcoef]
      have h1c : 0 ≤ 3 * (1 + C_ovl) := by linarith
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add huH_bdd (mul_le_mul_of_nonneg_left hf_bdd hρ_nonneg)) h1c
      linarith
    have hs := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (twoScaleANorm_nonneg _ _ _ _ _ _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_sq (twoScaleSnorm_nonneg _ _ _ _ _ _)] at hs
    exact hs

end TwoScaleNorms

end FiniteElement

end
