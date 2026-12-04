module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.FriedrichsMollifier
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyperbolic Matrix Multipliers, Square-Root Grönwall, and Weighted Energy

This module builds the operator, Grönwall, and weighted-energy infrastructure for uniformly
coercive smooth linear symmetric hyperbolic systems:

1. **System data & matrix multipliers** (`IsUniformHyperbolic`, `matMulCLM`, `A₀MatCLM`,
   `A₀InvMatCLM`, `AMatCLM`, `BMatCLM`): `H^r` and `L²` matrix multiplication CLMs with
   operator-norm continuity in `t ∈ [0, T]`, exact inverse identities `A₀ ∘ A₀⁻¹ = id = A₀⁻¹ ∘ A₀`,
   inclusion compatibility, and uniform operator/commutator bounds.
2. **Square-root Grönwall inequality** (`sqrt_gronwall_of_hasDerivWithinAt`): directly yields
   `√E(t) ≤ exp(γ t) (√E(0) + K ∫_0^t g(τ) dτ)` from `E' ≤ 2 γ E + 2 K √E g`.
3. **Weighted energy functional** (`vecNorm`, `weightedEnergy`): two-sided coercivity
   `c₀ ‖u‖² ≤ E(t, u) ≤ C₀ ‖u‖²` and `HasDerivWithinAt` differentiation via `A₀` symmetry.

## Main declarations

* `TauCeti.IsUniformHyperbolic`, `TauCeti.matMulCLM`, `TauCeti.A₀MatCLM`,
  `TauCeti.A₀InvMatCLM`, `TauCeti.AMatCLM`, `TauCeti.BMatCLM`
* `TauCeti.sqrt_gronwall_of_hasDerivWithinAt`
* `TauCeti.vecNorm`, `TauCeti.weightedEnergy`, `TauCeti.hasDerivWithinAt_weightedEnergy`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Set
open BesselPotentialSpace (inclusion besselLineDerivCLM toLpₗᵢ)
open EuclideanSpace (single)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  LineDeriv ContDiff Topology

namespace TauCeti

/-! ### Section 1: Uniform hyperbolic data and matrix multiplier operators -/

section MatrixOperators

variable {d M : ℕ}

/-- Bundled hypotheses of a uniformly coercive smooth linear symmetric hyperbolic system
`(A₀, A, B)` on `[0, T] × ℝ^d` with coercivity bounds `0 < c₀ ≤ C₀`. -/
structure IsUniformHyperbolic (T c₀ C₀ : ℝ)
    (A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ) : Prop where
  hT : 0 < T
  hc₀ : 0 < c₀
  hc₀C₀ : c₀ ≤ C₀
  hA₀_herm : ∀ t ∈ Icc 0 T, ∀ x, (A₀ t x).IsHermitian
  hA_herm : ∀ j t, t ∈ Icc 0 T → ∀ x, (A j t x).IsHermitian
  hCoerc : ∀ t ∈ Icc 0 T, ∀ (x : CoordinateSpace d) (v : Fin M → ℂ),
    c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) ((A₀ t x).mulVec v)).re ∧
    (dotProduct (star v) ((A₀ t x).mulVec v)).re ≤ C₀ * (∑ α, ‖v α‖ ^ 2)
  hSmooth : ∀ α β, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
    ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ)
  hBdd : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ t ∈ Icc 0 T, ∀ x α β,
    ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
    ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
    ∀ j, ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖
      ≤ M_k

variable {T c₀ C₀ : ℝ}
  {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}

lemma IsUniformHyperbolic.bdd_A₀ (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (α β : Fin M) :
    HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)))
      (Function.uncurry fun t x ↦ A₀ t x α β) :=
  ⟨(h.hSmooth α β).1, fun k ↦ by
    obtain ⟨Mk, hMk0, hMk⟩ := h.hBdd k
    exact ⟨Mk, hMk0, fun p hp ↦ (hMk p.1 hp.1 p.2 α β).1⟩⟩

lemma IsUniformHyperbolic.bdd_B (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (α β : Fin M) :
    HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)))
      (Function.uncurry fun t x ↦ B t x α β) :=
  ⟨(h.hSmooth α β).2.1, fun k ↦ by
    obtain ⟨Mk, hMk0, hMk⟩ := h.hBdd k
    exact ⟨Mk, hMk0, fun p hp ↦ (hMk p.1 hp.1 p.2 α β).2.1⟩⟩

lemma IsUniformHyperbolic.bdd_A (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (j : Fin d) (α β : Fin M) :
    HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)))
      (Function.uncurry fun t x ↦ A j t x α β) :=
  ⟨(h.hSmooth α β).2.2 j, fun k ↦ by
    obtain ⟨Mk, hMk0, hMk⟩ := h.hBdd k
    exact ⟨Mk, hMk0, fun p hp ↦ (hMk p.1 hp.1 p.2 α β).2.2 j⟩⟩

lemma IsUniformHyperbolic.inv_and_bdd (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) :
    (∀ t ∈ Icc 0 T, ∀ x, A₀ t x * (A₀ t x)⁻¹ = 1 ∧ (A₀ t x)⁻¹ * A₀ t x = 1) ∧
      ∀ α β, HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)))
        (Function.uncurry fun t x ↦ (A₀ t x)⁻¹ α β) :=
  hasBoundedDerivsOn_matrix_inv_entry h.hT h.hc₀ h.hA₀_herm
    (fun t ht x v ↦ (h.hCoerc t ht x v).1) h.bdd_A₀

lemma IsUniformHyperbolic.inv_eq (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : CoordinateSpace d) :
    A₀ t x * (A₀ t x)⁻¹ = 1 ∧ (A₀ t x)⁻¹ * A₀ t x = 1 :=
  h.inv_and_bdd.1 t ht x

lemma IsUniformHyperbolic.bdd_A₀_inv (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (α β : Fin M) :
    HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)))
      (Function.uncurry fun t x ↦ (A₀ t x)⁻¹ α β) :=
  h.inv_and_bdd.2 α β

theorem slice_tg {f : ℝ → CoordinateSpace d → ℂ} (hT : 0 < T)
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    (t : ℝ) : (f (clampT hT t)).HasTemperateGrowth :=
  (hasTemperateGrowth_slice hT hf (clampT_mem hT t)).1

theorem slice_uniform_bd {f : ℝ → CoordinateSpace d → ℂ} (hT : 0 < T)
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    (N : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t : ℝ, ∀ k ≤ N, ∀ x : CoordinateSpace d,
      ‖iteratedFDeriv ℝ k (f (clampT hT t)) x‖ ≤ M₀ := by
  have hex : ∀ k : Fin (N + 1), ∃ Mk : ℝ, 0 ≤ Mk ∧
      ∀ p ∈ Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)),
        ‖iteratedFDerivWithin ℝ (k : ℕ) (Function.uncurry f) (Icc 0 T ×ˢ univ) p‖ ≤ Mk :=
    fun k ↦ hf.2 k
  choose Mf hMf0 hMf using hex
  refine ⟨∑ k : Fin (N + 1), Mf k, Finset.sum_nonneg fun k _ ↦ hMf0 k, fun t k hk x ↦ ?_⟩
  have h1 := (hasTemperateGrowth_slice hT hf (clampT_mem hT t)).2 k (Mf ⟨k, Nat.lt_succ_of_le hk⟩)
    (hMf ⟨k, Nat.lt_succ_of_le hk⟩) x
  exact h1.trans (Finset.single_le_sum (fun i _ ↦ hMf0 i) (Finset.mem_univ _))

theorem slice_bd_r {f : ℝ → CoordinateSpace d → ℂ} (hT : 0 < T)
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    (r t : ℝ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ k ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ k (f (clampT hT t)) x‖ ≤ M₀ := by
  obtain ⟨M₀, hM₀0, hM₀⟩ := slice_uniform_bd hT hf (⌊r⌋₊ + 1)
  exact ⟨M₀, hM₀0, hM₀ t⟩

theorem slice_bd0 {f : ℝ → CoordinateSpace d → ℂ} (hT : 0 < T)
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    (t : ℝ) : ∃ C : ℝ, ∀ x, ‖f (clampT hT t) x‖ ≤ C := by
  obtain ⟨M₀, _, hM₀⟩ := slice_uniform_bd hT hf 0
  exact ⟨M₀, fun x ↦ by simpa [norm_iteratedFDeriv_zero] using hM₀ t 0 le_rfl x⟩

theorem slice_bd_dt {f : ℝ → CoordinateSpace d → ℂ} (hT : 0 < T)
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∃ C : ℝ, ∀ x, ‖dtSlice f T t x‖ ≤ C := by
  obtain ⟨M₁, _, hM₁⟩ := hf.2 1
  exact ⟨M₁, fun x ↦ norm_dtSlice_le hT hM₁ ht x⟩

/-- Matrix-entry multiplication CLM for `A₀(t, ·) α β` on `H^r(ℝ^d, ℂ)` (`r ≥ 0`). -/
def IsUniformHyperbolic.mulA₀CLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (α β : Fin M) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] H^{r}(CoordinateSpace d, ℂ) :=
  spatialMulCLM hr (slice_tg h.hT (h.bdd_A₀ α β) t) (slice_bd_r h.hT (h.bdd_A₀ α β) r t)

/-- Matrix-entry multiplication CLM for `(A₀(t, ·))⁻¹ α β` on `H^r(ℝ^d, ℂ)` (`r ≥ 0`). -/
def IsUniformHyperbolic.mulA₀InvCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (α β : Fin M) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] H^{r}(CoordinateSpace d, ℂ) :=
  spatialMulCLM hr (slice_tg h.hT (h.bdd_A₀_inv α β) t) (slice_bd_r h.hT (h.bdd_A₀_inv α β) r t)

/-- Matrix-entry multiplication CLM for `A_j(t, ·) α β` on `H^r(ℝ^d, ℂ)` (`r ≥ 0`). -/
def IsUniformHyperbolic.mulACLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (j : Fin d) (t : ℝ) (α β : Fin M) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] H^{r}(CoordinateSpace d, ℂ) :=
  spatialMulCLM hr (slice_tg h.hT (h.bdd_A j α β) t) (slice_bd_r h.hT (h.bdd_A j α β) r t)

/-- Matrix-entry multiplication CLM for `B(t, ·) α β` on `H^r(ℝ^d, ℂ)` (`r ≥ 0`). -/
def IsUniformHyperbolic.mulBCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (α β : Fin M) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] H^{r}(CoordinateSpace d, ℂ) :=
  spatialMulCLM hr (slice_tg h.hT (h.bdd_B α β) t) (slice_bd_r h.hT (h.bdd_B α β) r t)

/-- `L²` scalar multiplication CLM for `A₀(clampT t, ·) α β`. -/
def IsUniformHyperbolic.mulA₀L2 (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (t : ℝ) (α β : Fin M) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  scalarMulL2 (fun x ↦ A₀ (clampT h.hT t) x α β)
    (slice_tg h.hT (h.bdd_A₀ α β) t).1.continuous (slice_bd0 h.hT (h.bdd_A₀ α β) t)

/-- `L²` scalar multiplication CLM for `A_j(clampT t, ·) α β`. -/
def IsUniformHyperbolic.mulAL2 (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (j : Fin d) (t : ℝ) (α β : Fin M) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  scalarMulL2 (fun x ↦ A j (clampT h.hT t) x α β)
    (slice_tg h.hT (h.bdd_A j α β) t).1.continuous (slice_bd0 h.hT (h.bdd_A j α β) t)

/-- `L²` scalar multiplication CLM for `B(clampT t, ·) α β`. -/
def IsUniformHyperbolic.mulBL2 (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (t : ℝ) (α β : Fin M) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  scalarMulL2 (fun x ↦ B (clampT h.hT t) x α β)
    (slice_tg h.hT (h.bdd_B α β) t).1.continuous (slice_bd0 h.hT (h.bdd_B α β) t)

/-- `L²` scalar multiplication CLM for `∂_t A₀(t, ·) α β` (`t ∈ [0, T]`). -/
def IsUniformHyperbolic.mulDtA₀L2 (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (α β : Fin M) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  scalarMulL2 (dtSlice (fun τ x ↦ A₀ τ x α β) T t)
    (continuous_dtSlice h.hT (h.bdd_A₀ α β) ht) (slice_bd_dt h.hT (h.bdd_A₀ α β) ht)

theorem IsUniformHyperbolic.coeFn_mulA₀L2 (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (t : ℝ) (α β : Fin M) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((h.mulA₀L2 t α β f : Lp ℂ 2 volume) : _ → ℂ) =ᵐ[volume]
      fun x ↦ A₀ (clampT h.hT t) x α β * (f : _ → ℂ) x :=
  coeFn_scalarMulL2 _ _ _ f

theorem IsUniformHyperbolic.coeFn_mulAL2 (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (j : Fin d) (t : ℝ) (α β : Fin M) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((h.mulAL2 j t α β f : Lp ℂ 2 volume) : _ → ℂ) =ᵐ[volume]
      fun x ↦ A j (clampT h.hT t) x α β * (f : _ → ℂ) x :=
  coeFn_scalarMulL2 _ _ _ f

theorem IsUniformHyperbolic.coeFn_mulBL2 (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    (t : ℝ) (α β : Fin M) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((h.mulBL2 t α β f : Lp ℂ 2 volume) : _ → ℂ) =ᵐ[volume]
      fun x ↦ B (clampT h.hT t) x α β * (f : _ → ℂ) x :=
  coeFn_scalarMulL2 _ _ _ f

/-- Lift an `M × M` matrix of CLMs on `X` to a CLM on `Fin M → X`. -/
def matMulCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : Fin M → Fin M → (X →L[ℂ] X)) : (Fin M → X) →L[ℂ] (Fin M → X) :=
  ContinuousLinearMap.pi fun α ↦ ∑ β : Fin M, (L α β).comp (ContinuousLinearMap.proj β)

@[simp]
theorem matMulCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : Fin M → Fin M → (X →L[ℂ] X)) (u : Fin M → X) (α : Fin M) :
    matMulCLM L u α = ∑ β : Fin M, L α β (u β) := by
  simp [matMulCLM]

theorem norm_matMulCLM_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : Fin M → Fin M → (X →L[ℂ] X)) :
    ‖matMulCLM L‖ ≤ ∑ α : Fin M, ∑ β : Fin M, ‖L α β‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun u ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (norm_nonneg u))).mpr fun α ↦ ?_
  rw [matMulCLM_apply]
  have h1 : ‖∑ β : Fin M, L α β (u β)‖ ≤ (∑ β : Fin M, ‖L α β‖) * ‖u‖ := by
    calc ‖∑ β : Fin M, L α β (u β)‖
        ≤ ∑ β : Fin M, ‖L α β (u β)‖ := norm_sum_le _ _
      _ ≤ ∑ β : Fin M, ‖L α β‖ * ‖u‖ := Finset.sum_le_sum fun β _ ↦
          ((L α β).le_opNorm (u β)).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm u β) (norm_nonneg _))
      _ = (∑ β : Fin M, ‖L α β‖) * ‖u‖ := (Finset.sum_mul _ _ _).symm
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  exact Finset.single_le_sum (fun α' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ α)

theorem continuousOn_matMulCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : Set ℝ} {L : ℝ → Fin M → Fin M → (X →L[ℂ] X)}
    (hL : ∀ α β, ContinuousOn (fun t ↦ L t α β) S) :
    ContinuousOn (fun t ↦ matMulCLM (L t)) S := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hsum_cont : ContinuousWithinAt
      (fun τ : ℝ ↦ ∑ α : Fin M, ∑ β : Fin M, ‖L τ α β - L t α β‖) S t :=
    (continuousOn_finsetSum _ fun α _ ↦
      continuousOn_finsetSum _ fun β _ ↦ ((hL α β).sub continuousOn_const).norm) t ht
  have hzero : (∑ α : Fin M, ∑ β : Fin M, ‖L t α β - L t α β‖) = 0 := by simp
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuousWithinAt_iff.mp hsum_cont ε hε
  refine ⟨δ, hδ, fun τ hτ hdist ↦ ?_⟩
  have hsub : matMulCLM (L τ) - matMulCLM (L t) = matMulCLM (fun α β ↦ L τ α β - L t α β) := by
    ext u α
    simp [Finset.sum_sub_distrib]
  rw [dist_eq_norm, hsub]
  refine (norm_matMulCLM_le _).trans_lt ?_
  have hval := hδ_le hτ hdist
  rw [hzero, Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hval
  exact hval

/-- Vector-valued multiplication CLM `U ↦ A₀(t) U` on `Fin M → H^r(ℝ^d, ℂ)`. -/
def IsUniformHyperbolic.A₀MatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (Fin M → H^{r}(CoordinateSpace d, ℂ)) →L[ℂ] (Fin M → H^{r}(CoordinateSpace d, ℂ)) :=
  matMulCLM (h.mulA₀CLM hr t)

/-- Vector-valued multiplication CLM `U ↦ A₀(t)⁻¹ U` on `Fin M → H^r(ℝ^d, ℂ)`. -/
def IsUniformHyperbolic.A₀InvMatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (Fin M → H^{r}(CoordinateSpace d, ℂ)) →L[ℂ] (Fin M → H^{r}(CoordinateSpace d, ℂ)) :=
  matMulCLM (h.mulA₀InvCLM hr t)

/-- Vector-valued multiplication CLM `U ↦ A_j(t) U` on `Fin M → H^r(ℝ^d, ℂ)`. -/
def IsUniformHyperbolic.AMatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (j : Fin d) (t : ℝ) :
    (Fin M → H^{r}(CoordinateSpace d, ℂ)) →L[ℂ] (Fin M → H^{r}(CoordinateSpace d, ℂ)) :=
  matMulCLM (h.mulACLM hr j t)

/-- Vector-valued multiplication CLM `U ↦ B(t) U` on `Fin M → H^r(ℝ^d, ℂ)`. -/
def IsUniformHyperbolic.BMatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (Fin M → H^{r}(CoordinateSpace d, ℂ)) →L[ℂ] (Fin M → H^{r}(CoordinateSpace d, ℂ)) :=
  matMulCLM (h.mulBCLM hr t)

@[simp]
theorem IsUniformHyperbolic.A₀MatCLM_apply (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    h.A₀MatCLM hr t u α = ∑ β : Fin M, h.mulA₀CLM hr t α β (u β) :=
  matMulCLM_apply _ u α

@[simp]
theorem IsUniformHyperbolic.A₀InvMatCLM_apply (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    h.A₀InvMatCLM hr t u α = ∑ β : Fin M, h.mulA₀InvCLM hr t α β (u β) :=
  matMulCLM_apply _ u α

@[simp]
theorem IsUniformHyperbolic.AMatCLM_apply (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (j : Fin d) (t : ℝ) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    h.AMatCLM hr j t u α = ∑ β : Fin M, h.mulACLM hr j t α β (u β) :=
  matMulCLM_apply _ u α

@[simp]
theorem IsUniformHyperbolic.BMatCLM_apply (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α : Fin M) :
    h.BMatCLM hr t u α = ∑ β : Fin M, h.mulBCLM hr t α β (u β) :=
  matMulCLM_apply _ u α

theorem IsUniformHyperbolic.continuousOn_A₀MatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) : ContinuousOn (fun t ↦ h.A₀MatCLM hr t) (Icc 0 T) :=
  continuousOn_matMulCLM fun α β ↦
    continuousOn_spatialMulCLM h.hT hr (h.bdd_A₀ α β) _ _

theorem IsUniformHyperbolic.continuousOn_A₀InvMatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) : ContinuousOn (fun t ↦ h.A₀InvMatCLM hr t) (Icc 0 T) :=
  continuousOn_matMulCLM fun α β ↦
    continuousOn_spatialMulCLM h.hT hr (h.bdd_A₀_inv α β) _ _

theorem IsUniformHyperbolic.continuousOn_AMatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (j : Fin d) : ContinuousOn (fun t ↦ h.AMatCLM hr j t) (Icc 0 T) :=
  continuousOn_matMulCLM fun α β ↦
    continuousOn_spatialMulCLM h.hT hr (h.bdd_A j α β) _ _

theorem IsUniformHyperbolic.continuousOn_BMatCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) : ContinuousOn (fun t ↦ h.BMatCLM hr t) (Icc 0 T) :=
  continuousOn_matMulCLM fun α β ↦
    continuousOn_spatialMulCLM h.hT hr (h.bdd_B α β) _ _

private lemma spatialMulCLM_matrix_prod_eq_id {r : ℝ} (hr : 0 ≤ r)
    {P Q : CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    (hP_tg : ∀ α β, (fun x ↦ P x α β).HasTemperateGrowth)
    (hQ_tg : ∀ α β, (fun x ↦ Q x α β).HasTemperateGrowth)
    (hP_bd : ∀ α β, ∃ M', 0 ≤ M' ∧
      ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun y ↦ P y α β) x‖ ≤ M')
    (hQ_bd : ∀ α β, ∃ M', 0 ≤ M' ∧
      ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun y ↦ Q y α β) x‖ ≤ M')
    (hPQ : ∀ x, P x * Q x = 1) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    matMulCLM (fun α β ↦ spatialMulCLM hr (hP_tg α β) (hP_bd α β))
      (matMulCLM (fun α β ↦ spatialMulCLM hr (hQ_tg α β) (hQ_bd α β)) u) = u := by
  have hentry : ∀ α γ : Fin M,
      (∑ β : Fin M, spatialMulCLM hr (hP_tg α β) (hP_bd α β) ∘L
        spatialMulCLM hr (hQ_tg β γ) (hQ_bd β γ)) =
      if α = γ then ContinuousLinearMap.id ℂ _ else 0 := fun α γ ↦ by
    refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ ?_
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      spatialMulCLM_toBesselPotentialSpaceCLM, ← map_sum]
    by_cases hαγ : α = γ
    · subst hαγ
      simp only [ite_true, ContinuousLinearMap.id_apply]
      congr 1
      refine SchwartzMap.ext fun x ↦ ?_
      rw [sum_apply]
      have hmul : ∀ β,
          (SchwartzMap.smulLeftCLM ℂ (fun y ↦ P y α β)
            (SchwartzMap.smulLeftCLM ℂ (fun y ↦ Q y β α) φ)) x =
          (P x α β * Q x β α) * φ x := fun β ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hP_tg α β),
          SchwartzMap.smulLeftCLM_apply_apply (hQ_tg β α), smul_eq_mul, smul_eq_mul, mul_assoc]
      simp_rw [hmul, ← Finset.sum_mul]
      have h1 : (∑ β : Fin M, P x α β * Q x β α) = 1 := by
        simpa [Matrix.mul_apply] using congrArg (fun m ↦ m α α) (hPQ x)
      rw [h1, one_mul]
    · simp only [hαγ, ite_false, zero_apply,
        ← map_zero (SchwartzMap.toBesselPotentialSpaceCLM r 2)]
      congr 1
      refine SchwartzMap.ext fun x ↦ ?_
      rw [sum_apply, zero_apply]
      have hmul : ∀ β,
          (SchwartzMap.smulLeftCLM ℂ (fun y ↦ P y α β)
            (SchwartzMap.smulLeftCLM ℂ (fun y ↦ Q y β γ) φ)) x =
          (P x α β * Q x β γ) * φ x := fun β ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hP_tg α β),
          SchwartzMap.smulLeftCLM_apply_apply (hQ_tg β γ), smul_eq_mul, smul_eq_mul, mul_assoc]
      simp_rw [hmul, ← Finset.sum_mul]
      have h0 : (∑ β : Fin M, P x α β * Q x β γ) = 0 := by
        simpa [Matrix.mul_apply, hαγ] using congrArg (fun m ↦ m α γ) (hPQ x)
      rw [h0, zero_mul]
  ext α
  simp only [matMulCLM_apply, map_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ γ : Fin M,
      (∑ β : Fin M, spatialMulCLM hr (hP_tg α β) (hP_bd α β)
        (spatialMulCLM hr (hQ_tg β γ) (hQ_bd β γ) (u γ))) =
      if α = γ then u γ else 0 := fun γ ↦ by
    have h1 := congrArg (fun T ↦ T (u γ)) (hentry α γ)
    simp only [sum_apply, ContinuousLinearMap.comp_apply] at h1
    rw [h1]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

theorem IsUniformHyperbolic.A₀MatCLM_apply_A₀InvMatCLM
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    h.A₀MatCLM hr t (h.A₀InvMatCLM hr t u) = u :=
  spatialMulCLM_matrix_prod_eq_id hr _ _ _ _
    (fun x ↦ (h.inv_eq (clampT_mem h.hT t) x).1) u

theorem IsUniformHyperbolic.A₀InvMatCLM_apply_A₀MatCLM
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    h.A₀InvMatCLM hr t (h.A₀MatCLM hr t u) = u :=
  spatialMulCLM_matrix_prod_eq_id hr _ _ _ _
    (fun x ↦ (h.inv_eq (clampT_mem h.hT t) x).2) u

theorem IsUniformHyperbolic.inclusion_mulA₀CLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (t : ℝ) (α β : Fin M)
    (u : H^{r₂}(CoordinateSpace d, ℂ)) :
    inclusion h12 (h.mulA₀CLM (hr₁.trans h12) t α β u) = h.mulA₀CLM hr₁ t α β (inclusion h12 u) :=
  inclusion_spatialMulCLM hr₁ h12 _ _ u

theorem IsUniformHyperbolic.inclusion_mulA₀InvCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (t : ℝ) (α β : Fin M)
    (u : H^{r₂}(CoordinateSpace d, ℂ)) :
    inclusion h12 (h.mulA₀InvCLM (hr₁.trans h12) t α β u) =
      h.mulA₀InvCLM hr₁ t α β (inclusion h12 u) :=
  inclusion_spatialMulCLM hr₁ h12 _ _ u

theorem IsUniformHyperbolic.inclusion_mulACLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (j : Fin d) (t : ℝ) (α β : Fin M)
    (u : H^{r₂}(CoordinateSpace d, ℂ)) :
    inclusion h12 (h.mulACLM (hr₁.trans h12) j t α β u) =
      h.mulACLM hr₁ j t α β (inclusion h12 u) :=
  inclusion_spatialMulCLM hr₁ h12 _ _ u

theorem IsUniformHyperbolic.inclusion_mulBCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (t : ℝ) (α β : Fin M)
    (u : H^{r₂}(CoordinateSpace d, ℂ)) :
    inclusion h12 (h.mulBCLM (hr₁.trans h12) t α β u) =
      h.mulBCLM hr₁ t α β (inclusion h12 u) :=
  inclusion_spatialMulCLM hr₁ h12 _ _ u

theorem IsUniformHyperbolic.toLp_inclusion_mulA₀CLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (α β : Fin M) (u : H^{r}(CoordinateSpace d, ℂ)) :
    (inclusion hr (h.mulA₀CLM hr t α β u)).toLp = h.mulA₀L2 t α β (inclusion hr u).toLp :=
  toLp_inclusion_spatialMulCLM hr _ _ u

theorem IsUniformHyperbolic.toLp_inclusion_mulACLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (j : Fin d) (t : ℝ) (α β : Fin M) (u : H^{r}(CoordinateSpace d, ℂ)) :
    (inclusion hr (h.mulACLM hr j t α β u)).toLp = h.mulAL2 j t α β (inclusion hr u).toLp :=
  toLp_inclusion_spatialMulCLM hr _ _ u

theorem IsUniformHyperbolic.toLp_inclusion_mulBCLM (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (α β : Fin M) (u : H^{r}(CoordinateSpace d, ℂ)) :
    (inclusion hr (h.mulBCLM hr t α β u)).toLp = h.mulBL2 t α β (inclusion hr u).toLp :=
  toLp_inclusion_spatialMulCLM hr _ _ u

/-- Uniform operator-norm bounds across `t ∈ [0, T]` and matrix/coordinate indices for all `H^r`
and `L²` coefficient multipliers as well as `∂_t A₀` and `∂_j A_j`. -/
theorem IsUniformHyperbolic.exists_uniform_coeff_bounds
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ t (ht : t ∈ Icc 0 T), ∀ α β,
        ‖h.mulA₀CLM hr t α β‖ ≤ K ∧ ‖h.mulA₀InvCLM hr t α β‖ ≤ K ∧
        ‖h.mulBCLM hr t α β‖ ≤ K ∧ ‖h.mulA₀L2 t α β‖ ≤ K ∧ ‖h.mulBL2 t α β‖ ≤ K ∧
        ‖h.mulDtA₀L2 ht α β‖ ≤ K ∧
        ∀ j : Fin d, ‖h.mulACLM hr j t α β‖ ≤ K ∧ ‖h.mulAL2 j t α β‖ ≤ K ∧
          ∀ x, ‖fderiv ℝ (fun y ↦ A j t y α β) x (single j (1 : ℝ))‖ ≤ K) := by
  let N : ℕ := ⌊r⌋₊ + 1
  have hbd_A₀_all : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x α β,
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M₁ ∧
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M₁ ∧
      ∀ j, ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖
        ≤ M₁ := by
    have hex : ∀ k : Fin (N + 1), ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ t ∈ Icc 0 T, ∀ x α β,
        ‖iteratedFDerivWithin ℝ (k : ℕ) (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β)
          (Icc 0 T ×ˢ univ) (t, x)‖ ≤ Mk ∧
        ‖iteratedFDerivWithin ℝ (k : ℕ) (fun p : ℝ × _ ↦ B p.1 p.2 α β)
          (Icc 0 T ×ˢ univ) (t, x)‖ ≤ Mk ∧
        ∀ j, ‖iteratedFDerivWithin ℝ (k : ℕ) (fun p : ℝ × _ ↦ A j p.1 p.2 α β)
          (Icc 0 T ×ˢ univ) (t, x)‖ ≤ Mk := fun k ↦ h.hBdd k
    choose Mf hMf0 hMf using hex
    refine ⟨∑ k : Fin (N + 1), Mf k, Finset.sum_nonneg fun k _ ↦ hMf0 k, fun k hk t ht x α β ↦ ?_⟩
    have hle : Mf ⟨k, Nat.lt_succ_of_le hk⟩ ≤ ∑ i : Fin (N + 1), Mf i :=
      Finset.single_le_sum (fun i _ ↦ hMf0 i) (Finset.mem_univ _)
    have hk_bd := hMf ⟨k, Nat.lt_succ_of_le hk⟩ t ht x α β
    exact ⟨hk_bd.1.trans hle, hk_bd.2.1.trans hle, fun j ↦ (hk_bd.2.2 j).trans hle⟩
  obtain ⟨M₁, hM₁0, hM₁⟩ := hbd_A₀_all
  have hbd_inv : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ α β, ∀ t : ℝ, ∀ k ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ k (fun y ↦ (A₀ (clampT h.hT t) y)⁻¹ α β) x‖ ≤ M₂ := by
    choose Mi hMi0 hMi using fun p : Fin M × Fin M ↦ slice_uniform_bd h.hT (h.bdd_A₀_inv p.1 p.2) N
    refine ⟨∑ p : Fin M × Fin M, Mi p, Finset.sum_nonneg fun p _ ↦ hMi0 p, fun α β t k hk x ↦ ?_⟩
    exact (hMi (α, β) t k hk x).trans
      (Finset.single_le_sum (fun p _ ↦ hMi0 p) (Finset.mem_univ (α, β)))
  obtain ⟨M₂, hM₂0, hM₂⟩ := hbd_inv
  let M_all : ℝ := max M₁ M₂
  have hM_all0 : 0 ≤ M_all := le_trans hM₁0 (le_max_left _ _)
  let K : ℝ := (2 + (d : ℝ)) ^ N * M_all
  have hK0 : 0 ≤ K := by positivity
  have hM_le_K : M_all ≤ K := by
    have h1 : (1 : ℝ) ≤ (2 + (d : ℝ)) ^ N :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hM_all0
  refine ⟨K, hK0, fun t ht α β ↦ ?_⟩
  have hA₀_sl : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ A₀ (clampT h.hT t) y α β) x‖ ≤ M_all :=
    fun k hk x ↦ ((hasTemperateGrowth_slice h.hT (h.bdd_A₀ α β) (clampT_mem h.hT t)).2 k M₁
      (fun p hp ↦ (hM₁ k hk p.1 hp.1 p.2 α β).1) x).trans (le_max_left _ _)
  have hB_sl : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ B (clampT h.hT t) y α β) x‖ ≤ M_all :=
    fun k hk x ↦ ((hasTemperateGrowth_slice h.hT (h.bdd_B α β) (clampT_mem h.hT t)).2 k M₁
      (fun p hp ↦ (hM₁ k hk p.1 hp.1 p.2 α β).2.1) x).trans (le_max_left _ _)
  have hInv_sl : ∀ k ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ k (fun y ↦ (A₀ (clampT h.hT t) y)⁻¹ α β) x‖ ≤ M_all :=
    fun k hk x ↦ (hM₂ α β t k hk x).trans (le_max_right _ _)
  have hdt_bd : ∀ x, ‖dtSlice (fun τ y ↦ A₀ τ y α β) T t x‖ ≤ K := fun x ↦
    (norm_dtSlice_le (f := fun τ y ↦ A₀ τ y α β) h.hT
      (fun p hp ↦ (hM₁ 1 (Nat.le_add_left 1 _) p.1 hp.1 p.2 α β).1) ht x).trans
      ((le_max_left M₁ M₂).trans hM_le_K)
  have hA₀_op : ‖h.mulA₀CLM hr t α β‖ ≤ K :=
    norm_spatialMulCLM_le hr (slice_tg h.hT (h.bdd_A₀ α β) t)
      (slice_bd_r h.hT (h.bdd_A₀ α β) r t) hM_all0 hA₀_sl
  have hInv_op : ‖h.mulA₀InvCLM hr t α β‖ ≤ K :=
    norm_spatialMulCLM_le hr (slice_tg h.hT (h.bdd_A₀_inv α β) t)
      (slice_bd_r h.hT (h.bdd_A₀_inv α β) r t) hM_all0 hInv_sl
  have hB_op : ‖h.mulBCLM hr t α β‖ ≤ K :=
    norm_spatialMulCLM_le hr (slice_tg h.hT (h.bdd_B α β) t)
      (slice_bd_r h.hT (h.bdd_B α β) r t) hM_all0 hB_sl
  have hA₀_0 : ∀ x, ‖A₀ (clampT h.hT t) x α β‖ ≤ K := fun x ↦ by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun y ↦ A₀ (clampT h.hT t) y α β)]
    exact (hA₀_sl 0 (Nat.zero_le _) x).trans hM_le_K
  have hB_0 : ∀ x, ‖B (clampT h.hT t) x α β‖ ≤ K := fun x ↦ by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun y ↦ B (clampT h.hT t) y α β)]
    exact (hB_sl 0 (Nat.zero_le _) x).trans hM_le_K
  have hA₀_l2 : ‖h.mulA₀L2 t α β‖ ≤ K := norm_scalarMulL2_le _ _ hK0 hA₀_0
  have hB_l2 : ‖h.mulBL2 t α β‖ ≤ K := norm_scalarMulL2_le _ _ hK0 hB_0
  have hdt_l2 : ‖h.mulDtA₀L2 ht α β‖ ≤ K := norm_scalarMulL2_le _ _ hK0 hdt_bd
  refine ⟨hA₀_op, hInv_op, hB_op, hA₀_l2, hB_l2, hdt_l2, fun j ↦ ?_⟩
  have hA_sl : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ A j (clampT h.hT t) y α β) x‖ ≤ M_all :=
    fun k hk x ↦ ((hasTemperateGrowth_slice h.hT (h.bdd_A j α β) (clampT_mem h.hT t)).2 k M₁
      (fun p hp ↦ (hM₁ k hk p.1 hp.1 p.2 α β).2.2 j) x).trans (le_max_left _ _)
  have hA_op : ‖h.mulACLM hr j t α β‖ ≤ K :=
    norm_spatialMulCLM_le hr (slice_tg h.hT (h.bdd_A j α β) t)
      (slice_bd_r h.hT (h.bdd_A j α β) r t) hM_all0 hA_sl
  have hA_0 : ∀ x, ‖A j (clampT h.hT t) x α β‖ ≤ K := fun x ↦ by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun y ↦ A j (clampT h.hT t) y α β)]
    exact (hA_sl 0 (Nat.zero_le _) x).trans hM_le_K
  have hA_l2 : ‖h.mulAL2 j t α β‖ ≤ K := norm_scalarMulL2_le _ _ hK0 hA_0
  refine ⟨hA_op, hA_l2, fun x ↦ ?_⟩
  have h1 : ‖fderiv ℝ (fun y ↦ A j t y α β) x (single j (1 : ℝ))‖ ≤
      ‖fderiv ℝ (fun y ↦ A j t y α β) x‖ * ‖single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
  have hsing : ‖single j (1 : ℝ)‖ = 1 := EuclideanSpace.orthonormal_single.1 j
  rw [hsing, mul_one, ← norm_iteratedFDeriv_one] at h1
  have hcl : (fun y ↦ A j (clampT h.hT t) y α β) = (fun y ↦ A j t y α β) := by
    ext y; rw [clampT_of_mem h.hT ht]
  have h2 := (hA_sl 1 (Nat.le_add_left 1 _) x).trans hM_le_K
  rw [hcl] at h2
  exact h1.trans h2

/-- Uniform Bessel commutator bounds for `A₀` and `A_j` across `t ∈ [0, T]` and all indices. -/
theorem IsUniformHyperbolic.exists_uniform_commutator_bounds
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C_comm : ℝ, 0 ≤ C_comm ∧ ∀ t ∈ Icc 0 T, ∀ α β (u : H^{r}(CoordinateSpace d, ℂ)),
      ‖(h.mulA₀CLM hr t α β u).toLp - h.mulA₀L2 t α β u.toLp‖ ≤
        C_comm * ‖inclusion (sub_le_self r zero_le_one) u‖ ∧
      ∀ j : Fin d, ‖(h.mulACLM hr j t α β u).toLp - h.mulAL2 j t α β u.toLp‖ ≤
        C_comm * ‖inclusion (sub_le_self r zero_le_one) u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_besselCommutator_bound d hr
  let N : ℕ := ⌊r⌋₊ + 3
  have hex : ∀ k : Fin (N + 1), ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ t ∈ Icc 0 T, ∀ x α β,
      ‖iteratedFDerivWithin ℝ (k : ℕ) (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β)
        (Icc 0 T ×ˢ univ) (t, x)‖ ≤ Mk ∧
      ‖iteratedFDerivWithin ℝ (k : ℕ) (fun p : ℝ × _ ↦ B p.1 p.2 α β)
        (Icc 0 T ×ˢ univ) (t, x)‖ ≤ Mk ∧
      ∀ j, ‖iteratedFDerivWithin ℝ (k : ℕ) (fun p : ℝ × _ ↦ A j p.1 p.2 α β)
        (Icc 0 T ×ˢ univ) (t, x)‖ ≤ Mk := fun k ↦ h.hBdd k
  choose Mf hMf0 hMf using hex
  let M_all : ℝ := ∑ k : Fin (N + 1), Mf k
  have hM0 : 0 ≤ M_all := Finset.sum_nonneg fun k _ ↦ hMf0 k
  refine ⟨C * M_all, mul_nonneg hC0 hM0, fun t _ α β u ↦ ?_⟩
  have hA₀_bd : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ A₀ (clampT h.hT t) y α β) x‖ ≤ M_all :=
    fun k hk x ↦ ((hasTemperateGrowth_slice h.hT (h.bdd_A₀ α β) (clampT_mem h.hT t)).2 k
      (Mf ⟨k, Nat.lt_succ_of_le hk⟩)
      (fun p hp ↦ (hMf ⟨k, Nat.lt_succ_of_le hk⟩ p.1 hp.1 p.2 α β).1) x).trans
      (Finset.single_le_sum (fun i _ ↦ hMf0 i) (Finset.mem_univ _))
  refine ⟨hC (slice_tg h.hT (h.bdd_A₀ α β) t) hM0 hA₀_bd _ _ u, fun j ↦ ?_⟩
  have hA_bd : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ A j (clampT h.hT t) y α β) x‖ ≤ M_all :=
    fun k hk x ↦ ((hasTemperateGrowth_slice h.hT (h.bdd_A j α β) (clampT_mem h.hT t)).2 k
      (Mf ⟨k, Nat.lt_succ_of_le hk⟩)
      (fun p hp ↦ (hMf ⟨k, Nat.lt_succ_of_le hk⟩ p.1 hp.1 p.2 α β).2.2 j) x).trans
      (Finset.single_le_sum (fun i _ ↦ hMf0 i) (Finset.mem_univ _))
  exact hC (slice_tg h.hT (h.bdd_A j α β) t) hM0 hA_bd _ _ u

end MatrixOperators

/-! ### Section 2: Square-root Grönwall inequality -/

section SqrtGronwall

/-- **Square-root Grönwall inequality on `[0, T]`**: if `E, g ≥ 0` are continuous on `[0, T]`
with `E' ≤ 2 γ E + 2 K √E g` (`γ, K ≥ 0`), then
`√(E t) ≤ exp (γ t) * (√(E 0) + K * ∫ τ in 0..t, g τ)` for every `t ∈ [0, T]`. -/
theorem sqrt_gronwall_of_hasDerivWithinAt {T γ K : ℝ} (hT : 0 < T) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    {E E' g : ℝ → ℝ} (hE_nn : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hg_nn : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hE_cont : ContinuousOn E (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Icc 0 T, E' t ≤ 2 * γ * E t + 2 * K * √(E t) * g t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(E t) ≤ exp (γ * t) * (√(E 0) + K * ∫ τ in (0 : ℝ)..t, g τ) := by
  have hstep : ∀ δ : ℝ, 0 < δ →
      √(E t) ≤ exp (γ * t) * (√(E 0) + K * ∫ τ in (0 : ℝ)..t, g τ) + exp (γ * t) * δ := by
    intro δ hδ
    let Φ : ℝ → ℝ := fun τ ↦ exp (-γ * τ) * √(E τ + δ ^ 2) - K * ∫ s in (0 : ℝ)..τ, g s
    have hprim_cont : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (Icc 0 T) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
        (μ := volume) (f := g) (by rw [uIcc_of_le hT.le]; exact hg_cont.integrableOn_Icc)
      simpa only [uIcc_of_le hT.le] using h1
    have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
      ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (Real.continuous_sqrt.comp_continuousOn (hE_cont.add continuousOn_const))).sub
        (continuousOn_const.mul hprim_cont)
    have hΦ_deriv : ∀ τ ∈ interior (Icc 0 T),
        HasDerivAt Φ (exp (-γ * τ) * (E' τ / (2 * √(E τ + δ ^ 2)) - γ * √(E τ + δ ^ 2)) -
          K * g τ) τ := fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have hτ_icc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
      have hE_at : HasDerivAt E (E' τ) τ :=
        (hE_deriv τ hτ_icc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
      have hpos : 0 < E τ + δ ^ 2 := by nlinarith [hE_nn τ hτ_icc, sq_pos_of_pos hδ]
      have hsq_at : HasDerivAt (fun σ ↦ √(E σ + δ ^ 2)) (E' τ / (2 * √(E τ + δ ^ 2))) τ :=
        (hE_at.add_const (δ ^ 2)).sqrt hpos.ne'
      have hexp_at : HasDerivAt (fun σ ↦ exp (-γ * σ)) (-γ * exp (-γ * τ)) τ :=
        (((hasDerivAt_id τ).const_mul (-γ)).exp).congr_deriv (by dsimp only [id]; ring)
      have hprod_at : HasDerivAt (fun σ ↦ exp (-γ * σ) * √(E σ + δ ^ 2))
          (exp (-γ * τ) * (E' τ / (2 * √(E τ + δ ^ 2)) - γ * √(E τ + δ ^ 2))) τ :=
        (hexp_at.mul hsq_at).congr_deriv (by ring)
      have hint_at : HasDerivAt (fun σ ↦ ∫ s in (0 : ℝ)..σ, g s) (g τ) τ :=
        intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono (Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1.le)
          ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
          (hg_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
      exact hprod_at.sub (hint_at.const_mul K)
    have hΦ_anti : AntitoneOn Φ (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hΦ_cont
      (fun τ hτ ↦ (hΦ_deriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [(hΦ_deriv τ hτ).deriv]
        rw [interior_Icc] at hτ
        have hτ_icc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
        have hE0 : 0 ≤ E τ := hE_nn τ hτ_icc
        have hpos : 0 < E τ + δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
        have hsq_pos : 0 < √(E τ + δ ^ 2) := Real.sqrt_pos.mpr hpos
        have hsq_le : √(E τ) ≤ √(E τ + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hE_le : E τ ≤ √(E τ + δ ^ 2) * √(E τ + δ ^ 2) := by
          rw [Real.mul_self_sqrt hpos.le]; linarith [sq_nonneg δ]
        have h1 : E' τ / (2 * √(E τ + δ ^ 2)) ≤ γ * √(E τ + δ ^ 2) + K * g τ := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * √(E τ + δ ^ 2))]
          have h2 := hineq τ hτ_icc
          have h3 : 2 * γ * E τ ≤ 2 * γ * (√(E τ + δ ^ 2) * √(E τ + δ ^ 2)) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
          have h4 : 2 * K * √(E τ) * g τ ≤ 2 * K * √(E τ + δ ^ 2) * g τ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_le (by positivity)) (hg_nn τ hτ_icc)
          linarith
        have hexp_le : exp (-γ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
        have hkg_nn : 0 ≤ K * g τ := mul_nonneg hK (hg_nn τ hτ_icc)
        have hprod_le : exp (-γ * τ) *
            (E' τ / (2 * √(E τ + δ ^ 2)) - γ * √(E τ + δ ^ 2)) ≤ exp (-γ * τ) * (K * g τ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        nlinarith)
    have hΦ_le := hΦ_anti ⟨le_rfl, hT.le⟩ ht ht.1
    have hΦ0 : Φ 0 = √(E 0 + δ ^ 2) := by simp [Φ]
    have hsq0 : √(E 0 + δ ^ 2) ≤ √(E 0) + δ := by
      have h0nn : 0 ≤ E 0 := hE_nn 0 ⟨le_rfl, hT.le⟩
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt h0nn, Real.sqrt_nonneg (E 0)]
    have hsqt : √(E t) ≤ √(E t + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hbound : exp (-γ * t) * √(E t) ≤ √(E 0) + δ + K * ∫ τ in (0 : ℝ)..t, g τ := by
      have h1 : exp (-γ * t) * √(E t) ≤ exp (-γ * t) * √(E t + δ ^ 2) :=
        mul_le_mul_of_nonneg_left hsqt (Real.exp_pos _).le
      dsimp only [Φ] at hΦ_le
      linarith [hΦ0]
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (γ * t)).le
    have hcancel : exp (γ * t) * (exp (-γ * t) * √(E t)) = √(E t) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [hcancel] at hmul
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / exp (γ * t) := div_pos hε (Real.exp_pos _)
  have h1 := hstep (ε / exp (γ * t)) hδ
  rwa [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at h1

end SqrtGronwall

/-! ### Section 3: Vector norm, weighted energy, coercivity, and time derivative -/

section WeightedEnergy

variable {d M : ℕ}

/-- Euclidean `ℓ²`-norm `√(∑ α, ‖u α‖²)` of an `M`-vector in a normed group `X`. -/
def vecNorm {X : Type*} [NormedAddCommGroup X] (u : Fin M → X) : ℝ :=
  √(∑ α : Fin M, ‖u α‖ ^ 2)

theorem vecNorm_eq {X : Type*} [NormedAddCommGroup X] (u : Fin M → X) :
    vecNorm u = √(∑ α : Fin M, ‖u α‖ ^ 2) := by rfl

theorem vecNorm_nonneg {X : Type*} [NormedAddCommGroup X] (u : Fin M → X) :
    0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

theorem sq_vecNorm {X : Type*} [NormedAddCommGroup X] (u : Fin M → X) :
    vecNorm u ^ 2 = ∑ α : Fin M, ‖u α‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_apply_le_vecNorm {X : Type*} [NormedAddCommGroup X] (u : Fin M → X) (α : Fin M) :
    ‖u α‖ ≤ vecNorm u := by
  calc ‖u α‖ = √(‖u α‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∑ β : Fin M, ‖u β‖ ^ 2) := Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun β ↦ ‖u β‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α))

theorem vecNorm_le_sqrt_card_mul_norm {X : Type*} [NormedAddCommGroup X] (u : Fin M → X) :
    vecNorm u ≤ √(M : ℝ) * ‖u‖ := by
  have hsum : (∑ α : Fin M, ‖u α‖ ^ 2) ≤ (M : ℝ) * ‖u‖ ^ 2 := by
    calc (∑ α : Fin M, ‖u α‖ ^ 2)
        ≤ ∑ _α : Fin M, ‖u‖ ^ 2 := Finset.sum_le_sum fun α _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u α) 2
      _ = (M : ℝ) * ‖u‖ ^ 2 := by simp
  calc vecNorm u ≤ √((M : ℝ) * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(M : ℝ) * √(‖u‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg M) _
    _ = √(M : ℝ) * ‖u‖ := by rw [Real.sqrt_sq (norm_nonneg u)]

theorem norm_le_vecNorm {X : Type*} [NormedAddCommGroup X] (u : Fin M → X) :
    ‖u‖ ≤ vecNorm u :=
  (pi_norm_le_iff_of_nonneg (vecNorm_nonneg u)).mpr fun α ↦ norm_apply_le_vecNorm u α

theorem vecNorm_zero {X : Type*} [NormedAddCommGroup X] :
    vecNorm (0 : Fin M → X) = 0 := by
  simp [vecNorm]

theorem continuous_vecNorm {X : Type*} [NormedAddCommGroup X] :
    Continuous (vecNorm (M := M) (X := X)) :=
  Real.continuous_sqrt.comp <|
    continuous_finsetSum _ fun α _ ↦ ((continuous_apply α).norm).pow 2

theorem continuousOn_vecNorm {X : Type*} [NormedAddCommGroup X] {S : Set ℝ}
    {u : ℝ → Fin M → X} (hu : ContinuousOn u S) : ContinuousOn (fun t ↦ vecNorm (u t)) S :=
  continuous_vecNorm.comp_continuousOn hu

theorem sum_mul_le_vecNorm_mul {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (u : Fin M → X) (v : Fin M → Y) :
    ∑ α : Fin M, ‖u α‖ * ‖v α‖ ≤ vecNorm u * vecNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun α ↦ ‖u α‖) (fun α ↦ ‖v α‖)
  rw [← sq_vecNorm u, ← sq_vecNorm v, ← mul_pow] at hcs
  have hnn : 0 ≤ ∑ α : Fin M, ‖u α‖ * ‖v α‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ∑ α : Fin M, ‖u α‖ * ‖v α‖
      = √((∑ α : Fin M, ‖u α‖ * ‖v α‖) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ √((vecNorm u * vecNorm v) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = vecNorm u * vecNorm v := Real.sqrt_sq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

theorem sum_sum_mul_le_mul_vecNorm {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (u : Fin M → X) (v : Fin M → Y) :
    ∑ α : Fin M, ∑ β : Fin M, ‖u α‖ * ‖v β‖ ≤ (M : ℝ) * vecNorm u * vecNorm v := by
  have h1 : ∀ w : Fin M → ℝ, (∀ α, 0 ≤ w α) →
      ∑ α : Fin M, w α ≤ √(M : ℝ) * √(∑ α : Fin M, w α ^ 2) := fun w hw ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) (fun _ ↦ (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    calc ∑ α : Fin M, w α
        = √((∑ α : Fin M, w α) ^ 2) := (Real.sqrt_sq (Finset.sum_nonneg fun α _ ↦ hw α)).symm
      _ ≤ √((M : ℝ) * ∑ α : Fin M, w α ^ 2) := Real.sqrt_le_sqrt hcs
      _ = √(M : ℝ) * √(∑ α : Fin M, w α ^ 2) := Real.sqrt_mul (Nat.cast_nonneg M) _
  have hu := h1 (fun α ↦ ‖u α‖) (fun _ ↦ norm_nonneg _)
  have hv := h1 (fun β ↦ ‖v β‖) (fun _ ↦ norm_nonneg _)
  calc ∑ α : Fin M, ∑ β : Fin M, ‖u α‖ * ‖v β‖
      = (∑ α : Fin M, ‖u α‖) * (∑ β : Fin M, ‖v β‖) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (√(M : ℝ) * vecNorm u) * (√(M : ℝ) * vecNorm v) :=
        mul_le_mul hu hv (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg u))
    _ = (√(M : ℝ) * √(M : ℝ)) * vecNorm u * vecNorm v := by ring
    _ = (M : ℝ) * vecNorm u * vecNorm v := by rw [Real.mul_self_sqrt (Nat.cast_nonneg M)]

variable {T c₀ C₀ : ℝ}
  {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}

/-- Weighted `H^r` energy functional `∑_{α, β} Re ⟪(u α).toLp, A₀(clampT t) α β (u β).toLp⟫_{L²}`
for arbitrary real `r`. -/
def weightedEnergy (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) : ℝ :=
  ∑ α : Fin M, ∑ β : Fin M, (⟪(u α).toLp, h.mulA₀L2 t α β (u β).toLp⟫_ℂ).re

@[simp]
theorem weightedEnergy_apply (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    weightedEnergy h r t u =
      ∑ α : Fin M, ∑ β : Fin M, (⟪(u α).toLp, h.mulA₀L2 t α β (u β).toLp⟫_ℂ).re := by
  rfl

private lemma weightedEnergy_integrand_ae (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) (α β : Fin M) :
    (fun x : CoordinateSpace d ↦
        Complex.reCLM ⟪((u α).toLp : _ → ℂ) x, ((h.mulA₀L2 t α β (u β).toLp : Lp ℂ 2 volume) :
          _ → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x ↦ (star (((u α).toLp : _ → ℂ) x) * A₀ (clampT h.hT t) x α β *
        ((u β).toLp : _ → ℂ) x).re := by
  filter_upwards [h.coeFn_mulA₀L2 t α β (u β).toLp] with x hx
  rw [Complex.reCLM_apply, hx]
  congr 1
  change A₀ (clampT h.hT t) x α β * ((u β).toLp : _ → ℂ) x *
    (starRingEnd ℂ) (((u α).toLp : _ → ℂ) x) = _
  rw [← Complex.star_def]
  ring

private lemma integrable_weightedEnergy_dot (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    Integrable (fun x : CoordinateSpace d ↦
      (dotProduct (star fun α ↦ ((u α).toLp : _ → ℂ) x)
        ((A₀ (clampT h.hT t) x).mulVec fun α ↦ ((u α).toLp : _ → ℂ) x)).re) volume := by
  have hdot : (fun x : CoordinateSpace d ↦
      (dotProduct (star fun α ↦ ((u α).toLp : _ → ℂ) x)
        ((A₀ (clampT h.hT t) x).mulVec fun α ↦ ((u α).toLp : _ → ℂ) x)).re) =
      fun x ↦ ∑ α : Fin M, ∑ β : Fin M,
        (star (((u α).toLp : _ → ℂ) x) * A₀ (clampT h.hT t) x α β *
          ((u β).toLp : _ → ℂ) x).re := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc, Complex.re_sum]
  rw [hdot]
  refine integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ ?_
  exact (Complex.reCLM.integrable_comp
    (L2.integrable_inner (u α).toLp (h.mulA₀L2 t α β (u β).toLp))).congr
    (weightedEnergy_integrand_ae h r t u α β)

private lemma weightedEnergy_eq_integral (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    weightedEnergy h r t u = ∫ x : CoordinateSpace d,
      (dotProduct (star fun α ↦ ((u α).toLp : _ → ℂ) x)
        ((A₀ (clampT h.hT t) x).mulVec fun α ↦ ((u α).toLp : _ → ℂ) x)).re := by
  have hterm : ∀ α β : Fin M,
      (⟪(u α).toLp, h.mulA₀L2 t α β (u β).toLp⟫_ℂ).re =
        ∫ x : CoordinateSpace d,
          (star (((u α).toLp : _ → ℂ) x) * A₀ (clampT h.hT t) x α β *
            ((u β).toLp : _ → ℂ) x).re := fun α β ↦ by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (u α).toLp (h.mulA₀L2 t α β (u β).toLp))]
    exact integral_congr_ae (weightedEnergy_integrand_ae h r t u α β)
  have hint : ∀ α β : Fin M, Integrable
      (fun x : CoordinateSpace d ↦
        (star (((u α).toLp : _ → ℂ) x) * A₀ (clampT h.hT t) x α β *
          ((u β).toLp : _ → ℂ) x).re) volume := fun α β ↦
    (Complex.reCLM.integrable_comp
      (L2.integrable_inner (u α).toLp (h.mulA₀L2 t α β (u β).toLp))).congr
      (weightedEnergy_integrand_ae h r t u α β)
  have hdot : ∀ x : CoordinateSpace d,
      (dotProduct (star fun α ↦ ((u α).toLp : _ → ℂ) x)
        ((A₀ (clampT h.hT t) x).mulVec fun α ↦ ((u α).toLp : _ → ℂ) x)).re =
      ∑ α : Fin M, ∑ β : Fin M,
        (star (((u α).toLp : _ → ℂ) x) * A₀ (clampT h.hT t) x α β *
          ((u β).toLp : _ → ℂ) x).re := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc, Complex.re_sum]
  rw [weightedEnergy_apply]
  simp_rw [hterm, hdot]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint α β]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ hint α β]

private lemma sq_vecNorm_eq_integral (r : ℝ) (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    vecNorm u ^ 2 = ∫ x : CoordinateSpace d, ∑ α : Fin M, ‖((u α).toLp : _ → ℂ) x‖ ^ 2 := by
  rw [sq_vecNorm, integral_finsetSum _ fun α _ ↦ (Lp.memLp (u α).toLp).norm.integrable_sq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← BesselPotentialSpace.norm_toLp_eq (f := u α)]
  have h1 : ‖(u α).toLp‖ ^ 2 = (⟪(u α).toLp, (u α).toLp⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (u α).toLp (u α).toLp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem le_weightedEnergy (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    c₀ * vecNorm u ^ 2 ≤ weightedEnergy h r t u := by
  have hint_lhs : Integrable (fun x : CoordinateSpace d ↦
      c₀ * ∑ α : Fin M, ‖((u α).toLp : _ → ℂ) x‖ ^ 2) volume :=
    (integrable_finsetSum _ fun α _ ↦ (Lp.memLp (u α).toLp).norm.integrable_sq).const_mul c₀
  rw [sq_vecNorm_eq_integral r u, ← integral_const_mul, weightedEnergy_eq_integral]
  exact integral_mono hint_lhs (integrable_weightedEnergy_dot h r t u)
    fun x ↦ (h.hCoerc _ (clampT_mem h.hT t) x _).1

theorem weightedEnergy_le (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    weightedEnergy h r t u ≤ C₀ * vecNorm u ^ 2 := by
  have hint_rhs : Integrable (fun x : CoordinateSpace d ↦
      C₀ * ∑ α : Fin M, ‖((u α).toLp : _ → ℂ) x‖ ^ 2) volume :=
    (integrable_finsetSum _ fun α _ ↦ (Lp.memLp (u α).toLp).norm.integrable_sq).const_mul C₀
  rw [sq_vecNorm_eq_integral r u, ← integral_const_mul, weightedEnergy_eq_integral]
  exact integral_mono (integrable_weightedEnergy_dot h r t u) hint_rhs
    fun x ↦ (h.hCoerc _ (clampT_mem h.hT t) x _).2

theorem weightedEnergy_nonneg (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r t : ℝ)
    (u : Fin M → H^{r}(CoordinateSpace d, ℂ)) : 0 ≤ weightedEnergy h r t u :=
  (mul_nonneg h.hc₀.le (sq_nonneg _)).trans (le_weightedEnergy h r t u)

/-- Exact `[0, T]` time derivative of `τ ↦ weightedEnergy h r τ (u τ)` using Hermitian symmetry
of `A₀(t, x)` and `hasDerivWithinAt_scalarMulL2`. -/
theorem hasDerivWithinAt_weightedEnergy (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) (r : ℝ)
    {u du : ℝ → Fin M → H^{r}(CoordinateSpace d, ℂ)} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hdu : ∀ α : Fin M, HasDerivWithinAt (fun τ ↦ u τ α) (du t α) (Icc 0 T) t) :
    HasDerivWithinAt (fun τ ↦ weightedEnergy h r τ (u τ))
      ((∑ α : Fin M, ∑ β : Fin M, (⟪(u t α).toLp, h.mulDtA₀L2 ht α β (u t β).toLp⟫_ℂ).re) +
        2 * ∑ α : Fin M, ∑ β : Fin M, (⟪(u t α).toLp, h.mulA₀L2 t α β (du t β).toLp⟫_ℂ).re)
      (Icc 0 T) t := by
  let toL2 : H^{r}(CoordinateSpace d, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    ((toLpₗᵢ (CoordinateSpace d) ℂ r 2).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hf_d : ∀ α : Fin M,
      HasDerivWithinAt (fun τ ↦ (u τ α).toLp) (du t α).toLp (Icc 0 T) t := fun α ↦ by
    simpa [toL2, Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
      toL2.hasFDerivAt.comp_hasDerivWithinAt t (hdu α)
  let R := ContinuousLinearMap.restrictScalarsIsometry ℂ
    (Lp ℂ 2 (volume : Measure (CoordinateSpace d)))
    (Lp ℂ 2 (volume : Measure (CoordinateSpace d))) ℝ ℝ
  have hA_d : ∀ α β : Fin M,
      HasDerivWithinAt (fun τ ↦ (h.mulA₀L2 τ α β).restrictScalars ℝ)
        ((h.mulDtA₀L2 ht α β).restrictScalars ℝ) (Icc 0 T) t := fun α β ↦ by
    have hdC := hasDerivWithinAt_scalarMulL2 h.hT (h.bdd_A₀ α β)
      (fun τ ↦ (slice_tg h.hT (h.bdd_A₀ α β) τ).1.continuous)
      (fun τ ↦ slice_bd0 h.hT (h.bdd_A₀ α β) τ) ht
      (continuous_dtSlice h.hT (h.bdd_A₀ α β) ht)
      (slice_bd_dt h.hT (h.bdd_A₀ α β) ht)
    simpa [R, IsUniformHyperbolic.mulA₀L2, IsUniformHyperbolic.mulDtA₀L2, Function.comp_def]
      using R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hdC
  have hterm : ∀ α β : Fin M,
      HasDerivWithinAt (fun τ ↦ (⟪(u τ α).toLp, h.mulA₀L2 τ α β (u τ β).toLp⟫_ℂ).re)
        ((⟪(u t α).toLp, h.mulDtA₀L2 ht α β (u t β).toLp⟫_ℂ).re +
          (⟪(u t α).toLp, h.mulA₀L2 t α β (du t β).toLp⟫_ℂ).re +
          (⟪(du t α).toLp, h.mulA₀L2 t α β (u t β).toLp⟫_ℂ).re) (Icc 0 T) t := fun α β ↦ by
    have hAu : HasDerivWithinAt (fun τ ↦ h.mulA₀L2 τ α β (u τ β).toLp)
        (h.mulDtA₀L2 ht α β (u t β).toLp + h.mulA₀L2 t α β (du t β).toLp) (Icc 0 T) t :=
      (hA_d α β).clm_apply (hf_d β)
    have hinn := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hf_d α).inner ℂ hAu)
    refine hinn.congr_deriv ?_
    simp only [Complex.reCLM_apply, inner_add_right, Complex.add_re]
  have hsum := HasDerivWithinAt.fun_sum fun α (_ : α ∈ Finset.univ) ↦
    HasDerivWithinAt.fun_sum fun β (_ : β ∈ Finset.univ) ↦ hterm α β
  refine hsum.congr_deriv ?_
  have hswap : (∑ α : Fin M, ∑ β : Fin M, (⟪(du t α).toLp, h.mulA₀L2 t α β (u t β).toLp⟫_ℂ).re) =
      ∑ α : Fin M, ∑ β : Fin M, (⟪(u t α).toLp, h.mulA₀L2 t α β (du t β).toLp⟫_ℂ).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, IsUniformHyperbolic.mulA₀L2,
      adjoint_scalarMulL2, ← Complex.conj_re, inner_conj_symm]
    congr 2
    rw [IsUniformHyperbolic.mulA₀L2]
    refine Lp.ext ?_
    filter_upwards [coeFn_scalarMulL2 (fun x ↦ star (A₀ (clampT h.hT t) x β α)) _ _ (du t β).toLp,
      coeFn_scalarMulL2 (fun x ↦ A₀ (clampT h.hT t) x α β) _ _ (du t β).toLp] with x h1 h2
    rw [h1, h2]
    have hh : star (A₀ (clampT h.hT t) x β α) = A₀ (clampT h.hT t) x α β := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun m ↦ m α β) (h.hA₀_herm _ (clampT_mem h.hT t) x)
    rw [hh]
  simp only [Finset.sum_add_distrib]
  linarith

end WeightedEnergy

end TauCeti

end

end
