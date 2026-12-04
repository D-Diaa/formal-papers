module

public import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Heegard–Berger Auxiliary Alphabet Cardinality Reduction, Attainment, and Right-Continuity

Carathéodory support reduction, compact polytope attainment, and right-continuity in distortion
thresholds for the finite-alphabet single-letter Heegard–Berger rate-distortion problem, proved
under standard Lean axioms:

- `InformationTheory.exists_hbAdmissible_card_le`: every single-letter admissible tuple
  `(κ, g₁, g₂)` on finite nonempty auxiliary alphabets `(W, U)` reduces to auxiliary alphabets
  `(Fin (Fintype.card X + 3), Fin (Fintype.card X + 2))` while preserving both expected distortion
  constraints and the exact single-letter Heegard–Berger rate `hbChannelRateNat`.
- `InformationTheory.isLeast_hbFeasibleRates`: whenever `hbFeasibleRates pXY d₁ d₂ D₁ D₂` is
  nonempty and the reconstruction alphabets `Xhat₁, Xhat₂` are finite and nonempty, the infimum
  `hbInfoRateDistortion pXY d₁ d₂ D₁ D₂` is an attained minimum of `hbFeasibleRates`.
- `InformationTheory.tendsto_hbInfoRateDistortion_add`: under the same hypotheses,
  `hbInfoRateDistortion pXY d₁ d₂ (D₁ + 1 / (k + 1)) (D₂ + 1 / (k + 1))` converges to
  `hbInfoRateDistortion pXY d₁ d₂ D₁ D₂` as `k → ∞`.

## Main declarations

- `InformationTheory.exists_hbAdmissible_card_le`
- `InformationTheory.isLeast_hbFeasibleRates`
- `InformationTheory.tendsto_hbInfoRateDistortion_add`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

/-! ### Conditional PMF factorization and rate decomposition -/

section EntropyDecomposition

private lemma ite_true_eq {α : Type*} (P : Prop) [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_eq {α : Type*} (P : Prop) [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs
  rfl

private def condOfSum {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ≥0∞) {m : ℝ≥0∞}
    (hm_top : m ≠ ⊤) (hsum : ∑ a : α, f a = m) : PMF α := by
  classical
  exact if hm : m = 0 then PMF.pure a₀
    else PMF.ofFintype (fun a ↦ f a * m⁻¹) (by
      rw [← Finset.sum_mul, hsum, ENNReal.mul_inv_cancel hm hm_top])

private lemma condOfSum_apply_of_ne {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ≥0∞) {m : ℝ≥0∞}
    (hm_top : m ≠ ⊤) (hsum : ∑ a : α, f a = m) (hm : m ≠ 0) (a : α) :
    condOfSum a₀ f hm_top hsum a = f a * m⁻¹ := by
  classical
  simp [condOfSum, hm]

private lemma mul_condOfSum {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ≥0∞) {m : ℝ≥0∞}
    (hm_top : m ≠ ⊤) (hsum : ∑ a : α, f a = m) (a : α) :
    m * condOfSum a₀ f hm_top hsum a = f a := by
  classical
  by_cases hm : m = 0
  · have hfa : f a = 0 := le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans_eq (hsum.trans hm))
      zero_le
    simp [hm, hfa]
  · rw [condOfSum_apply_of_ne a₀ f hm_top hsum hm a, mul_left_comm,
      ENNReal.mul_inv_cancel hm hm_top, mul_one]

private lemma pmf_cond_entropy_diff {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF (A × B)) (q : B → PMF A) (hp : ∀ a b, p (a, b) = p.map Prod.snd b * q b a) :
    pmfShannonEntropyReal p = pmfShannonEntropyReal (p.map Prod.snd) +
      ∑ b : B, (p.map Prod.snd b).toReal * pmfShannonEntropyReal (q b) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type_right, pmfShannonEntropyReal_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsum : ∑ a : A, Real.negMulLog (p (a, b)).toReal =
      ∑ a : A, ((q b a).toReal * Real.negMulLog (p.map Prod.snd b).toReal +
        (p.map Prod.snd b).toReal * Real.negMulLog (q b a).toReal) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hp a b, ENNReal.toReal_mul, Real.negMulLog_mul]
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, (q b).sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum, pmfShannonEntropyReal_def]

private lemma pmf_map_apply_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    p.map f b = ∑ a : α, if f a = b then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b <;> simp [h, Ne.symm]

private lemma hbJointPMF_map_apply {X Y W U α : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [DecidableEq α] (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (f : (X × Y) × (W × U) → α) (a : α) :
    (hbJointPMF pXY κ).map f a =
      ∑ x : X, ∑ y : Y, ∑ w : W, ∑ u : U,
        if f ((x, y), (w, u)) = a then pXY (x, y) * κ x (w, u) else 0 := by
  rw [pmf_map_apply_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hbJointPMF_apply]

private lemma hbJointPMF_map_fst_fst {X Y W U : Type*} [Finite X] [Finite Y]
    [Finite W] [Finite U] (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    (hbJointPMF pXY κ).map (fun z ↦ z.1.1) = pXY.map Prod.fst := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype Y := Fintype.ofFinite Y
  have _ : Fintype W := Fintype.ofFinite W
  have _ : Fintype U := Fintype.ofFinite U
  ext x
  rw [hbJointPMF_map_apply, pmf_map_apply_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x' = x
  · subst hx
    have h1 : (∑ w : W, ∑ u : U, κ x' (w, u)) = 1 := by
      rw [← Fintype.sum_prod_type, ← (κ x').tsum_coe, tsum_fintype]
    have hL : (∑ w : W, ∑ u : U,
        if ((x', y), (w, u)).1.1 = x' then pXY (x', y) * κ x' (w, u) else 0) =
        pXY (x', y) := by
      simp [← Finset.mul_sum, h1]
    have hR : (if (x', y).1 = x' then pXY (x', y) else 0) = pXY (x', y) := by simp
    rw [hL, hR]
  · simp [hx]

private lemma hbChannelRateNat_eq_cond_decomp {X Y W U : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (pW : PMF W) (pWU : PMF (W × U)) (pYX : X → PMF Y)
    (r : W → PMF X) (q : W × U → PMF X) (lam : W → PMF U)
    (hpYX : ∀ x y, pXY (x, y) = pXY.map Prod.fst x * pYX x y)
    (hpW : (hbJointPMF pXY κ).map (fun z ↦ z.2.1) = pW)
    (hpWU : (hbJointPMF pXY κ).map Prod.snd = pWU)
    (hr : ∀ x w, pXY.map Prod.fst x * (κ x).map Prod.fst w = pW w * r w x)
    (hq : ∀ x wu, pXY.map Prod.fst x * κ x wu = pWU wu * q wu x)
    (hlam : ∀ w u, pWU (w, u) = pW w * lam w u) :
    hbChannelRateNat pXY κ =
      pmfShannonEntropyReal (pXY.map Prod.fst) +
        ∑ w : W, (pW w).toReal *
          (-pmfShannonEntropyReal ((r w).bind pYX) +
            ∑ u : U, (lam w u).toReal *
              (pmfShannonEntropyReal ((q (w, u)).bind pYX) -
                pmfShannonEntropyReal (q (w, u)))) := by
  classical
  set μ := hbJointPMF pXY κ
  set pX := pXY.map Prod.fst
  have hμ_X : μ.map (fun z ↦ z.1.1) = pX := hbJointPMF_map_fst_fst pXY κ
  let m₁ : PMF (Y × (X × (W × U))) := μ.map fun z ↦ (z.1.2, (z.1.1, z.2))
  have hm₁_ent : pmfShannonEntropyReal m₁ = pmfShannonEntropyReal μ :=
    pmfShannonEntropyReal_map_of_injective μ fun ⟨⟨x₁, y₁⟩, wu₁⟩ ⟨⟨x₂, y₂⟩, wu₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.2.1 h.1) h.2.2
  have hm₁_apply : ∀ y x wu, m₁ (y, (x, wu)) = pXY (x, y) * κ x wu := fun y x wu ↦ by
    rw [pmf_map_apply_sum, Fintype.sum_eq_single ((x, y), wu)]
    · rw [ite_true_eq _ rfl, hbJointPMF_apply]
    · rintro ⟨⟨x', y'⟩, wu'⟩ hne
      exact ite_false_eq _ (fun h ↦ hne (Prod.ext (Prod.ext (congrArg (fun t ↦ t.2.1) h)
        (congrArg Prod.fst h)) (congrArg (fun t ↦ t.2.2) h))) _ _
  have hm₁_snd : ∀ x wu, m₁.map Prod.snd (x, wu) = pX x * κ x wu := fun x wu ↦ by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans ∑ y : Y, pXY (x, y) * κ x wu
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Fintype.sum_eq_single (x, wu)]
      · simp [hm₁_apply]
      · intro b hb
        simp [Ne.symm hb]
    · rw [← Finset.sum_mul]
      dsimp only [pX]
      rw [← pXY.map_fst_apply_fintype x]
  have hm₁_fact : ∀ y xwu, m₁ (y, xwu) = m₁.map Prod.snd xwu * pYX xwu.1 y :=
    fun y ⟨x, wu⟩ ↦ by
      rw [hm₁_snd, hm₁_apply, hpYX x y]
      ring
  have hdiff₁ : pmfShannonEntropyReal μ =
      pmfShannonEntropyReal (m₁.map Prod.snd) +
        ∑ x : X, (pX x).toReal * pmfShannonEntropyReal (pYX x) := by
    rw [← hm₁_ent, pmf_cond_entropy_diff m₁ (fun xwu ↦ pYX xwu.1) hm₁_fact]
    refine congrArg (_ + ·) ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [hm₁_snd, ENNReal.toReal_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      (κ x).sum_toReal_eq_one, mul_one]
  let m₂ : PMF (Y × (X × W)) := μ.map fun z ↦ (z.1.2, (z.1.1, z.2.1))
  have hm₂_ent : pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.1.2, z.2.1)) =
      pmfShannonEntropyReal m₂ := by
    have hcomp : m₂ = (μ.map fun z ↦ (z.1.1, z.1.2, z.2.1)).map
        fun t ↦ (t.2.1, (t.1, t.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp]
    refine (pmfShannonEntropyReal_map_of_injective _ fun ⟨x₁, y₁, w₁⟩ ⟨x₂, y₂, w₂⟩ h ↦ ?_).symm
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  have hm₂_snd : m₂.map Prod.snd = μ.map fun z ↦ (z.1.1, z.2.1) := by
    dsimp only [m₂]; rw [PMF.map_comp]; rfl
  have hm₂_snd_apply : ∀ x w, m₂.map Prod.snd (x, w) = pX x * (κ x).map Prod.fst w := fun x w ↦ by
    rw [hm₂_snd, hbJointPMF_map_apply, Fintype.sum_eq_single x fun x' hx' ↦
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun u _ ↦
        ite_false_eq _ (fun h ↦ hx' (congrArg Prod.fst h)) _ _]
    have hrow : ∀ y : Y, (∑ w' : W, ∑ u : U,
        if (x, w') = (x, w) then pXY (x, y) * κ x (w', u) else 0) =
        ∑ u : U, pXY (x, y) * κ x (w, u) := fun y ↦ by
      rw [Fintype.sum_eq_single w fun w' hw' ↦ Finset.sum_eq_zero fun u _ ↦
        ite_false_eq _ (fun h ↦ hw' (congrArg Prod.snd h)) _ _]
      exact Finset.sum_congr rfl fun u _ ↦ ite_true_eq _ rfl _ _
    simp_rw [hrow, ← Finset.mul_sum, ← Finset.sum_mul, ← (κ x).map_fst_apply_fintype w]
    dsimp only [pX]
    rw [← pXY.map_fst_apply_fintype x]
  have hm₂_apply : ∀ y x w, m₂ (y, (x, w)) = m₂.map Prod.snd (x, w) * pYX x y := fun y x w ↦ by
    rw [hm₂_snd_apply, hbJointPMF_map_apply, Fintype.sum_eq_single x fun x' hx' ↦
      Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun u _ ↦
        ite_false_eq _ (fun h ↦ hx' (congrArg (fun t ↦ t.2.1) h)) _ _]
    rw [Fintype.sum_eq_single y fun y' hy' ↦ Finset.sum_eq_zero fun w' _ ↦
      Finset.sum_eq_zero fun u _ ↦ ite_false_eq _ (fun h ↦ hy' (congrArg Prod.fst h)) _ _]
    rw [Fintype.sum_eq_single w fun w' hw' ↦ Finset.sum_eq_zero fun u _ ↦
      ite_false_eq _ (fun h ↦ hw' (congrArg (fun t ↦ t.2.2) h)) _ _]
    simp only [↓reduceIte]
    rw [← Finset.mul_sum, ← (κ x).map_fst_apply_fintype w, hpYX x y]
    ring
  have hdiff₂ : pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.1.2, z.2.1)) =
      pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.2.1)) +
        ∑ x : X, (pX x).toReal * pmfShannonEntropyReal (pYX x) := by
    rw [hm₂_ent, pmf_cond_entropy_diff m₂ (fun xw ↦ pYX xw.1) (fun y ⟨x, w⟩ ↦ hm₂_apply y x w)]
    refine congrArg₂ (· + ·) (by rw [hm₂_snd]) ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [hm₂_snd_apply, ENNReal.toReal_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      ((κ x).map Prod.fst).sum_toReal_eq_one, mul_one]
  let m₃ : PMF (Y × W) := μ.map fun z ↦ (z.1.2, z.2.1)
  have hm₃_snd : m₃.map Prod.snd = pW := by
    dsimp only [m₃]; rw [← hpW, PMF.map_comp]; rfl
  have hm₃_apply : ∀ y w, m₃ (y, w) = pW w * ((r w).bind pYX) y := fun y w ↦ by
    dsimp only [m₃, μ]
    rw [hbJointPMF_map_apply]
    have hrow : ∀ x : X, (∑ y' : Y, ∑ w' : W, ∑ u : U,
        if (y', w') = (y, w) then pXY (x, y') * κ x (w', u) else 0) =
        ∑ u : U, pXY (x, y) * κ x (w, u) := fun x ↦ by
      rw [Fintype.sum_eq_single y fun y' hy' ↦ Finset.sum_eq_zero fun w' _ ↦
        Finset.sum_eq_zero fun u _ ↦ ite_false_eq _ (fun h ↦ hy' (congrArg Prod.fst h)) _ _]
      rw [Fintype.sum_eq_single w fun w' hw' ↦ Finset.sum_eq_zero fun u _ ↦
        ite_false_eq _ (fun h ↦ hw' (congrArg Prod.snd h)) _ _]
      exact Finset.sum_congr rfl fun u _ ↦ ite_true_eq _ rfl _ _
    have hterm : ∀ x : X, pXY (x, y) * (∑ u : U, κ x (w, u)) = pW w * r w x * pYX x y :=
      fun x ↦ by
        rw [← (κ x).map_fst_apply_fintype w, hpYX x y, mul_right_comm, hr x w]
    simp_rw [hrow, ← Finset.mul_sum, hterm]
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hdiff₃ : pmfShannonEntropyReal (μ.map fun z ↦ (z.1.2, z.2.1)) =
      pmfShannonEntropyReal pW +
        ∑ w : W, (pW w).toReal * pmfShannonEntropyReal ((r w).bind pYX) := by
    change pmfShannonEntropyReal m₃ = _
    rw [pmf_cond_entropy_diff m₃ (fun w ↦ (r w).bind pYX)
      (fun y w ↦ by rw [hm₃_snd]; exact hm₃_apply y w), hm₃_snd]
  let m₄ : PMF (Y × (W × U)) := μ.map fun z ↦ (z.1.2, z.2)
  have hm₄_ent : pmfShannonEntropyReal (μ.map fun z ↦ (z.2.2, z.1.2, z.2.1)) =
      pmfShannonEntropyReal m₄ := by
    have hcomp : m₄ = (μ.map fun z ↦ (z.2.2, z.1.2, z.2.1)).map
        fun t ↦ (t.2.1, (t.2.2, t.1)) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp]
    refine (pmfShannonEntropyReal_map_of_injective _ fun ⟨u₁, y₁, w₁⟩ ⟨u₂, y₂, w₂⟩ h ↦ ?_).symm
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
  have hm₄_snd : m₄.map Prod.snd = pWU := by
    dsimp only [m₄]; rw [← hpWU, PMF.map_comp]; rfl
  have hm₄_apply : ∀ y wu, m₄ (y, wu) = pWU wu * ((q wu).bind pYX) y := fun y wu ↦ by
    dsimp only [m₄, μ]
    rw [hbJointPMF_map_apply]
    have hrow : ∀ x : X, (∑ y' : Y, ∑ w' : W, ∑ u' : U,
        if (y', (w', u')) = (y, wu) then pXY (x, y') * κ x (w', u') else 0) =
        pXY (x, y) * κ x wu := fun x ↦ by
      rw [Fintype.sum_eq_single y fun y' hy' ↦ Finset.sum_eq_zero fun w' _ ↦
        Finset.sum_eq_zero fun u' _ ↦ ite_false_eq _ (fun h ↦ hy' (congrArg Prod.fst h)) _ _]
      rw [Fintype.sum_eq_single wu.1 fun w' hw' ↦ Finset.sum_eq_zero fun u' _ ↦
        ite_false_eq _ (fun h ↦ hw' (congrArg (fun t ↦ t.2.1) h)) _ _]
      rw [Fintype.sum_eq_single wu.2 fun u' hu' ↦
        ite_false_eq _ (fun h ↦ hu' (congrArg (fun t ↦ t.2.2) h)) _ _]
      exact ite_true_eq _ rfl _ _
    have hterm : ∀ x : X, pXY (x, y) * κ x wu = pWU wu * q wu x * pYX x y := fun x ↦ by
      rw [hpYX x y, mul_right_comm, hq x wu]
    simp_rw [hrow, hterm]
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hdiff₄ : pmfShannonEntropyReal (μ.map fun z ↦ (z.2.2, z.1.2, z.2.1)) =
      pmfShannonEntropyReal pWU +
        ∑ wu : W × U, (pWU wu).toReal * pmfShannonEntropyReal ((q wu).bind pYX) := by
    rw [hm₄_ent, pmf_cond_entropy_diff m₄ (fun wu ↦ (q wu).bind pYX)
      (fun y wu ↦ by rw [hm₄_snd]; exact hm₄_apply y wu), hm₄_snd]
  let m₅ : PMF (X × (W × U)) := μ.map fun z ↦ (z.1.1, z.2)
  have hm₅_ent : pmfShannonEntropyReal (m₁.map Prod.snd) = pmfShannonEntropyReal m₅ := by
    have hcomp : m₁.map Prod.snd = m₅ := by
      dsimp only [m₁, m₅]; rw [PMF.map_comp]; rfl
    rw [hcomp]
  have hm₅_snd : m₅.map Prod.snd = pWU := by
    dsimp only [m₅]; rw [← hpWU, PMF.map_comp]; rfl
  have hm₅_apply : ∀ x wu, m₅ (x, wu) = pWU wu * q wu x := fun x wu ↦ by
    dsimp only [m₅, μ]
    rw [hbJointPMF_map_apply, Fintype.sum_eq_single x fun x' hx' ↦
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun u' _ ↦
        ite_false_eq _ (fun h ↦ hx' (congrArg Prod.fst h)) _ _]
    have hrow : ∀ y : Y, (∑ w' : W, ∑ u' : U,
        if (x, (w', u')) = (x, wu) then pXY (x, y) * κ x (w', u') else 0) =
        pXY (x, y) * κ x wu := fun y ↦ by
      rw [Fintype.sum_eq_single wu.1 fun w' hw' ↦ Finset.sum_eq_zero fun u' _ ↦
        ite_false_eq _ (fun h ↦ hw' (congrArg (fun t ↦ t.2.1) h)) _ _]
      rw [Fintype.sum_eq_single wu.2 fun u' hu' ↦
        ite_false_eq _ (fun h ↦ hu' (congrArg (fun t ↦ t.2.2) h)) _ _]
      exact ite_true_eq _ rfl _ _
    simp_rw [hrow, ← Finset.sum_mul, ← pXY.map_fst_apply_fintype x]
    exact hq x wu
  have hdiff₅ : pmfShannonEntropyReal (m₁.map Prod.snd) =
      pmfShannonEntropyReal pWU +
        ∑ wu : W × U, (pWU wu).toReal * pmfShannonEntropyReal (q wu) := by
    rw [hm₅_ent, pmf_cond_entropy_diff m₅ q (fun x wu ↦ by rw [hm₅_snd]; exact hm₅_apply x wu),
      hm₅_snd]
  have hsum_wu :
      (∑ wu : W × U, (pWU wu).toReal * pmfShannonEntropyReal ((q wu).bind pYX)) -
        (∑ wu : W × U, (pWU wu).toReal * pmfShannonEntropyReal (q wu)) =
      ∑ w : W, (pW w).toReal * ∑ u : U, (lam w u).toReal *
        (pmfShannonEntropyReal ((q (w, u)).bind pYX) - pmfShannonEntropyReal (q (w, u))) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hlam w u, ENNReal.toReal_mul]
    ring
  rw [hbChannelRateNat_def]
  dsimp only
  change (pmfShannonEntropyReal (μ.map fun z ↦ z.1.1) +
      pmfShannonEntropyReal (μ.map fun z ↦ z.2.1) -
      pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.2.1))) +
    (pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.1.2, z.2.1)) +
      pmfShannonEntropyReal (μ.map fun z ↦ (z.2.2, z.1.2, z.2.1)) -
      pmfShannonEntropyReal (μ.map fun z ↦ (z.1.2, z.2.1)) -
      pmfShannonEntropyReal μ) = _
  have hsplit : (∑ w : W, (pW w).toReal * (-pmfShannonEntropyReal ((r w).bind pYX) +
        ∑ u : U, (lam w u).toReal *
          (pmfShannonEntropyReal ((q (w, u)).bind pYX) - pmfShannonEntropyReal (q (w, u))))) =
      -(∑ w : W, (pW w).toReal * pmfShannonEntropyReal ((r w).bind pYX)) +
        ∑ w : W, (pW w).toReal * ∑ u : U, (lam w u).toReal *
          (pmfShannonEntropyReal ((q (w, u)).bind pYX) - pmfShannonEntropyReal (q (w, u))) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [hμ_X, hpW, hsplit]
  dsimp only [pX] at hdiff₁ hdiff₂ ⊢
  linarith [hdiff₁, hdiff₂, hdiff₃, hdiff₄, hdiff₅, hsum_wu]

private lemma hbExpectedDistortion1_eq_cond_decomp {X Y W U Xhat₁ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁)
    (pW : PMF W) (r : W → PMF X)
    (hr : ∀ x w, pXY.map Prod.fst x * (κ x).map Prod.fst w = pW w * r w x) :
    hbExpectedDistortion1 pXY κ d₁ g₁ =
      ∑ w : W, (pW w).toReal * ∑ x : X, (r w x).toReal * d₁ x (g₁ w) := by
  rw [hbExpectedDistortion1_def, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hinner : ∀ u : U, (∑ xy : X × Y,
      (hbJointPMF pXY κ (xy, (w, u))).toReal * d₁ xy.1 (g₁ w)) =
      ∑ x : X, (pXY.map Prod.fst x).toReal * (κ x (w, u)).toReal * d₁ x (g₁ w) := fun u ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [hbJointPMF_apply, ENNReal.toReal_mul, ← Finset.sum_mul,
      ← ENNReal.toReal_sum fun _ _ ↦ pXY.apply_ne_top _, ← pXY.map_fst_apply_fintype x]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hfact : ∀ x : X, (∑ u : U,
      (pXY.map Prod.fst x).toReal * (κ x (w, u)).toReal * d₁ x (g₁ w)) =
      (pW w).toReal * ((r w x).toReal * d₁ x (g₁ w)) := fun x ↦ by
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      ← ENNReal.toReal_sum fun _ _ ↦ (κ x).apply_ne_top _,
      ← (κ x).map_fst_apply_fintype w, ← ENNReal.toReal_mul, hr x w, ENNReal.toReal_mul, mul_assoc]
  simp_rw [hfact, ← Finset.mul_sum]

private lemma hbExpectedDistortion2_eq_cond_decomp {X Y W U Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₂ : X → Xhat₂ → ℝ) (g₂ : W → U → Y → Xhat₂)
    (pW : PMF W) (pWU : PMF (W × U)) (pYX : X → PMF Y) (q : W × U → PMF X) (lam : W → PMF U)
    (hpYX : ∀ x y, pXY (x, y) = pXY.map Prod.fst x * pYX x y)
    (hq : ∀ x wu, pXY.map Prod.fst x * κ x wu = pWU wu * q wu x)
    (hlam : ∀ w u, pWU (w, u) = pW w * lam w u) :
    hbExpectedDistortion2 pXY κ d₂ g₂ =
      ∑ w : W, (pW w).toReal * ∑ u : U, (lam w u).toReal *
        ∑ x : X, (q (w, u) x).toReal * ∑ y : Y, (pYX x y).toReal * d₂ x (g₂ w u y) := by
  rw [hbExpectedDistortion2_def, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hbJointPMF_apply]
  have hmul : pXY (x, y) * κ x (w, u) = pW w * lam w u * q (w, u) x * pYX x y := by
    calc pXY (x, y) * κ x (w, u)
        = (pXY.map Prod.fst x * κ x (w, u)) * pYX x y := by rw [hpYX x y]; ring
      _ = (pWU (w, u) * q (w, u) x) * pYX x y := by rw [hq x (w, u)]
      _ = pW w * lam w u * q (w, u) x * pYX x y := by rw [hlam w u]
  rw [hmul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

end EntropyDecomposition

/-! ### Carathéodory support reduction -/

section CaratheodorySupport

private lemma prod_fst_sum_smul {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℝ A] [Module ℝ B] (s : Finset ι) (c : ι → ℝ) (f : ι → A × B) :
    (∑ i ∈ s, c i • f i).1 = ∑ i ∈ s, c i • (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma prod_snd_sum_smul {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℝ A] [Module ℝ B] (s : Finset ι) (c : ι → ℝ) (f : ι → A × B) :
    (∑ i ∈ s, c i • f i).2 = ∑ i ∈ s, c i • (f i).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma caratheodory_fin {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {ι₀ : Type*} {t : Finset ι₀} {f : ι₀ → E} {p : ι₀ → ℝ}
    (hp0 : ∀ i ∈ t, 0 ≤ p i) (hp1 : ∑ i ∈ t, p i = 1) {N : ℕ}
    (hN : Module.finrank ℝ E + 1 ≤ N) :
    ∃ (α : Fin N → ℝ) (idx : Fin N → ι₀),
      (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧ (∀ j, idx j ∈ t) ∧
        ∑ j, α j • f (idx j) = ∑ i ∈ t, p i • f i := by
  classical
  let s : Set E := f '' (t : Set ι₀)
  let x : E := ∑ i ∈ t, p i • f i
  have hx : x ∈ convexHull ℝ s := by
    refine mem_convexHull_of_exists_fintype (fun i : t ↦ p i.1) (fun i : t ↦ f i.1)
      (fun i ↦ hp0 i.1 i.2) ?_ (fun i ↦ Set.mem_image_of_mem f i.2) ?_
    · rw [Finset.sum_coe_sort t p, hp1]
    · rw [Finset.sum_coe_sort t fun i ↦ p i • f i]
  obtain ⟨ι, _, z, w, hz, haff, hw_pos, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ N := by
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    omega
  have hne : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    simp at hw1
  let i₀ : ι := hne.some
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  choose u_of hu_mem hu_eq using fun i : ι ↦ hz (Set.mem_range_self i)
  let φ : Fin N → ι := fun j ↦ if hj : (j : ℕ) < Fintype.card ι then e.symm ⟨j.1, hj⟩ else i₀
  let α : Fin N → ℝ := fun j ↦
    if hj : (j : ℕ) < Fintype.card ι then w (e.symm ⟨j.1, hj⟩) else 0
  let idx : Fin N → ι₀ := fun j ↦ u_of (φ j)
  refine ⟨α, idx, fun j ↦ ?_, ?_, fun j ↦ hu_mem (φ j), ?_⟩
  · dsimp only [α]
    split_ifs with hj
    · exact (hw_pos (e.symm ⟨j.1, hj⟩)).le
    · exact le_rfl
  · let emb : Fin (Fintype.card ι) → Fin N := Fin.castLE hcard
    have hemb_inj : Function.Injective emb := Fin.castLE_injective hcard
    have hsub : Finset.univ.image emb ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
      have hterm : ∀ k : Fin (Fintype.card ι), α (emb k) = w (e.symm k) := fun k ↦ by
        simp [α, emb, k.isLt]
      simp_rw [hterm]
      rw [e.symm.sum_comp w, hw1]
    · intro j _ hj_not
      have hnot : ¬ (j : ℕ) < Fintype.card ι := fun hlt ↦
        hj_not (Finset.mem_image.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [α, hnot]
  · let emb : Fin (Fintype.card ι) → Fin N := Fin.castLE hcard
    have hemb_inj : Function.Injective emb := Fin.castLE_injective hcard
    have hsub : Finset.univ.image emb ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
      have hterm : ∀ k : Fin (Fintype.card ι),
          α (emb k) • f (idx (emb k)) = w (e.symm k) • z (e.symm k) := fun k ↦ by
        simp only [α, idx, φ, emb, Fin.val_castLE, k.isLt, ↓reduceDIte, hu_eq]
      simp_rw [hterm]
      rw [e.symm.sum_comp fun i ↦ w i • z i, hwz]
    · intro j _ hj_not
      have hnot : ¬ (j : ℕ) < Fintype.card ι := fun hlt ↦
        hj_not (Finset.mem_image.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [α, hnot]

private lemma sum_eq_of_sum_ne {X : Type*} [Fintype X] (x₀ : X) (f g : X → ℝ)
    (hne : ∀ x, x ≠ x₀ → f x = g x) (hsum : ∑ x : X, f x = ∑ x : X, g x) :
    ∀ x : X, f x = g x := by
  classical
  intro x
  by_cases hx : x = x₀
  · subst hx
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)
    have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ x)
    have hrest : ∑ y ∈ Finset.univ.erase x, f y = ∑ y ∈ Finset.univ.erase x, g y :=
      Finset.sum_congr rfl fun y hy ↦ hne y (Finset.ne_of_mem_erase hy)
    linarith
  · exact hne x hx

private lemma card_subtype_ne {X : Type*} [Fintype X] (x₀ : X)
    [Fintype {x : X // x ≠ x₀}] :
    Fintype.card {x : X // x ≠ x₀} = Fintype.card X - 1 := by
  classical
  have hc := Fintype.card_subtype_compl (fun x : X ↦ x = x₀)
  have hu : Fintype.card {x : X // x = x₀} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨x₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  rw [hu] at hc
  have heq : Fintype.card {x : X // x ≠ x₀} = Fintype.card {x : X // ¬ x = x₀} :=
    Fintype.card_congr (Equiv.refl _)
  exact heq.trans hc

private lemma finrank_sub_pi_prod_two {X : Type*} [Fintype X] (x₀ : X) :
    Module.finrank ℝ (({x : X // x ≠ x₀} → ℝ) × ℝ × ℝ) + 1 = Fintype.card X + 2 := by
  classical
  have hpos : 1 ≤ Fintype.card X := @Fintype.card_pos X _ ⟨x₀⟩
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, card_subtype_ne x₀,
    smul_eq_mul, mul_one]
  omega

private lemma finrank_sub_pi_prod_three {X : Type*} [Fintype X] (x₀ : X) :
    Module.finrank ℝ (({x : X // x ≠ x₀} → ℝ) × ℝ × ℝ × ℝ) + 1 = Fintype.card X + 3 := by
  classical
  have hpos : 1 ≤ Fintype.card X := @Fintype.card_pos X _ ⟨x₀⟩
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    card_subtype_ne x₀, smul_eq_mul, mul_one]
  omega

/-- **Carathéodory support reduction for Heegard–Berger test channels**: any admissible tuple
`(κ, g₁, g₂)` on arbitrary finite nonempty auxiliary alphabets `(W, U)` can be replaced by an
admissible tuple `(κ', g₁', g₂')` on `Fin (Fintype.card X + 3)` and `Fin (Fintype.card X + 2)`
having the exact same single-letter rate `hbChannelRateNat`. -/
theorem exists_hbAdmissible_card_le
    {X Y W U Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [Nonempty U]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    {κ : X → PMF (W × U)} {g₁ : W → Xhat₁} {g₂ : W → U → Y → Xhat₂}
    (hadm : IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂) :
    ∃ (κ' : X → PMF (Fin (Fintype.card X + 3) × Fin (Fintype.card X + 2)))
      (g₁' : Fin (Fintype.card X + 3) → Xhat₁)
      (g₂' : Fin (Fintype.card X + 3) → Fin (Fintype.card X + 2) → Y → Xhat₂),
      IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ' g₁' g₂' ∧
        hbChannelRateNat pXY κ' = hbChannelRateNat pXY κ := by
  classical
  let x₀ : X := pXY.support_nonempty.some.1
  let y₀ : Y := pXY.support_nonempty.some.2
  let u₀ : U := Classical.arbitrary U
  let μ : PMF ((X × Y) × (W × U)) := hbJointPMF pXY κ
  let pX : PMF X := pXY.map Prod.fst
  let pW : PMF W := μ.map fun z ↦ z.2.1
  let pWU : PMF (W × U) := μ.map Prod.snd
  have hpYX_sum : ∀ x : X, ∑ y : Y, pXY (x, y) = pX x := fun x ↦
    (pXY.map_fst_apply_fintype x).symm
  let pYX : X → PMF Y := fun x ↦
    condOfSum y₀ (fun y ↦ pXY (x, y)) (pX.apply_ne_top x) (hpYX_sum x)
  have hpYX : ∀ x y, pXY (x, y) = pX x * pYX x y := fun x y ↦
    (mul_condOfSum y₀ (fun y' ↦ pXY (x, y')) (pX.apply_ne_top x) (hpYX_sum x) y).symm
  have hr_sum : ∀ w : W, ∑ x : X, pX x * (κ x).map Prod.fst w = pW w := fun w ↦ by
    dsimp only [pW, μ]
    rw [hbJointPMF_map_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrow : ∀ y : Y, (∑ w' : W, ∑ u : U,
        if w' = w then pXY (x, y) * κ x (w', u) else 0) =
        ∑ u : U, pXY (x, y) * κ x (w, u) := fun y ↦ by
      rw [Fintype.sum_eq_single w fun w' hw' ↦ Finset.sum_eq_zero fun u _ ↦
        ite_false_eq _ hw' _ _]
      exact Finset.sum_congr rfl fun u _ ↦ ite_true_eq _ rfl _ _
    simp_rw [hrow, ← Finset.mul_sum, ← Finset.sum_mul, ← (κ x).map_fst_apply_fintype w]
    dsimp only [pX]
    rw [← pXY.map_fst_apply_fintype x]
  let r : W → PMF X := fun w ↦
    condOfSum x₀ (fun x ↦ pX x * (κ x).map Prod.fst w) (pW.apply_ne_top w) (hr_sum w)
  have hr : ∀ x w, pX x * (κ x).map Prod.fst w = pW w * r w x := fun x w ↦
    (mul_condOfSum x₀ (fun x' ↦ pX x' * (κ x').map Prod.fst w)
      (pW.apply_ne_top w) (hr_sum w) x).symm
  have hq_sum : ∀ wu : W × U, ∑ x : X, pX x * κ x wu = pWU wu := fun wu ↦ by
    dsimp only [pWU, μ]
    rw [hbJointPMF_map_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrow : ∀ y : Y, (∑ w' : W, ∑ u' : U,
        if (w', u') = wu then pXY (x, y) * κ x (w', u') else 0) =
        pXY (x, y) * κ x wu := fun y ↦ by
      rw [Fintype.sum_eq_single wu.1 fun w' hw' ↦ Finset.sum_eq_zero fun u' _ ↦
        ite_false_eq _ (fun h ↦ hw' (congrArg Prod.fst h)) _ _]
      rw [Fintype.sum_eq_single wu.2 fun u' hu' ↦
        ite_false_eq _ (fun h ↦ hu' (congrArg Prod.snd h)) _ _]
      exact ite_true_eq _ rfl _ _
    simp_rw [hrow, ← Finset.sum_mul]
    dsimp only [pX]
    rw [← pXY.map_fst_apply_fintype x]
  let q : W × U → PMF X := fun wu ↦
    condOfSum x₀ (fun x ↦ pX x * κ x wu) (pWU.apply_ne_top wu) (hq_sum wu)
  have hq : ∀ x wu, pX x * κ x wu = pWU wu * q wu x := fun x wu ↦
    (mul_condOfSum x₀ (fun x' ↦ pX x' * κ x' wu) (pWU.apply_ne_top wu) (hq_sum wu) x).symm
  have hlam_sum : ∀ w : W, ∑ u : U, pWU (w, u) = pW w := fun w ↦ by
    simp_rw [← hq_sum (w, _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← (κ _).map_fst_apply_fintype w, hr_sum w]
  let lam : W → PMF U := fun w ↦
    condOfSum u₀ (fun u ↦ pWU (w, u)) (pW.apply_ne_top w) (hlam_sum w)
  have hlam : ∀ w u, pWU (w, u) = pW w * lam w u := fun w u ↦
    (mul_condOfSum u₀ (fun u' ↦ pWU (w, u')) (pW.apply_ne_top w) (hlam_sum w) u).symm
  have hrate := hbChannelRateNat_eq_cond_decomp pXY κ pW pWU pYX r q lam hpYX rfl rfl hr hq hlam
  have hd1 := hbExpectedDistortion1_eq_cond_decomp pXY κ d₁ g₁ pW r hr
  have hd2 := hbExpectedDistortion2_eq_cond_decomp pXY κ d₂ g₂ pW pWU pYX q lam hpYX hq hlam
  let KW := Fintype.card X + 3
  let KU := Fintype.card X + 2
  let E₁ := ({x : X // x ≠ x₀} → ℝ) × ℝ × ℝ
  let f₁ : W → U → E₁ := fun w u ↦
    (fun x ↦ (q (w, u) x.1).toReal,
      pmfShannonEntropyReal ((q (w, u)).bind pYX) - pmfShannonEntropyReal (q (w, u)),
      ∑ x : X, (q (w, u) x).toReal * ∑ y : Y, (pYX x y).toReal * d₂ x (g₂ w u y))
  have hstep1 : ∀ w : W, pW w ≠ 0 →
      ∃ (α : Fin KU → ℝ) (uC : Fin KU → U),
        (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧ (∀ j, lam w (uC j) ≠ 0) ∧
        (∀ x : X, ∑ j, α j * (q (w, uC j) x).toReal = (r w x).toReal) ∧
        (∑ j, α j * (pmfShannonEntropyReal ((q (w, uC j)).bind pYX) -
            pmfShannonEntropyReal (q (w, uC j))) =
          ∑ u : U, (lam w u).toReal * (pmfShannonEntropyReal ((q (w, u)).bind pYX) -
            pmfShannonEntropyReal (q (w, u)))) ∧
        (∑ j, α j * (∑ x : X, (q (w, uC j) x).toReal *
            ∑ y : Y, (pYX x y).toReal * d₂ x (g₂ w (uC j) y)) =
          ∑ u : U, (lam w u).toReal * (∑ x : X, (q (w, u) x).toReal *
            ∑ y : Y, (pYX x y).toReal * d₂ x (g₂ w u y))) := by
    intro w hw
    let tU : Finset U := Finset.univ.filter fun u ↦ lam w u ≠ 0
    have hp1 : ∑ u ∈ tU, (lam w u).toReal = 1 := by
      rw [← (lam w).sum_toReal_eq_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : lam w u = 0 <;> simp [hu]
    obtain ⟨α, uC, hα0, hα1, huC, hvec⟩ := caratheodory_fin (t := tU) (f := f₁ w)
      (fun _ _ ↦ ENNReal.toReal_nonneg) hp1 (N := KU) (le_of_eq (finrank_sub_pi_prod_two x₀))
    have hfilter : ∀ g : U → ℝ,
        (∑ u ∈ tU, (lam w u).toReal * g u) = ∑ u : U, (lam w u).toReal * g u := fun g ↦ by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : lam w u = 0 <;> simp [hu]
    have hc_fst := congr_arg Prod.fst hvec
    rw [prod_fst_sum_smul, prod_fst_sum_smul] at hc_fst
    have hc_snd1 := congr_arg (fun v : E₁ ↦ v.2.1) hvec
    change (∑ x, α x • f₁ w (uC x)).2.1 = (∑ i ∈ tU, (lam w i).toReal • f₁ w i).2.1 at hc_snd1
    rw [prod_snd_sum_smul, prod_snd_sum_smul, prod_fst_sum_smul, prod_fst_sum_smul] at hc_snd1
    have hc_snd2 := congr_arg (fun v : E₁ ↦ v.2.2) hvec
    change (∑ x, α x • f₁ w (uC x)).2.2 = (∑ i ∈ tU, (lam w i).toReal • f₁ w i).2.2 at hc_snd2
    rw [prod_snd_sum_smul, prod_snd_sum_smul, prod_snd_sum_smul, prod_snd_sum_smul] at hc_snd2
    simp only [f₁, smul_eq_mul] at hc_snd1 hc_snd2
    have hfst : ∀ x' : {x : X // x ≠ x₀},
        ∑ j, α j * (q (w, uC j) x'.1).toReal = (r w x'.1).toReal := fun x' ↦ by
      have hc := congr_fun hc_fst x'
      rw [Finset.sum_apply, Finset.sum_apply] at hc
      simp only [f₁, Pi.smul_apply, smul_eq_mul] at hc
      rw [hc, hfilter]
      have hpW_pos : (pW w).toReal ≠ 0 :=
        (ENNReal.toReal_pos hw (pW.apply_ne_top w)).ne'
      have heq_rw : pW w * r w x'.1 = pW w * ∑ u : U, lam w u * q (w, u) x'.1 := by
        rw [← hr, (κ x'.1).map_fst_apply_fintype w, Finset.mul_sum]
        simp_rw [hq x'.1 (w, _), hlam w _, Finset.mul_sum, mul_assoc]
      have heq_real : (pW w).toReal * (r w x'.1).toReal =
          (pW w).toReal * ∑ u : U, (lam w u).toReal * (q (w, u) x'.1).toReal := by
        have htr := congrArg ENNReal.toReal heq_rw
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum fun u _ ↦
          ENNReal.mul_ne_top ((lam w).apply_ne_top u) ((q (w, u)).apply_ne_top x'.1)] at htr
        simpa [ENNReal.toReal_mul] using htr
      exact (mul_left_cancel₀ hpW_pos heq_real).symm
    have hsum_all : ∀ x : X, ∑ j, α j * (q (w, uC j) x).toReal = (r w x).toReal :=
      sum_eq_of_sum_ne x₀ _ _ (fun x hx ↦ hfst ⟨x, hx⟩) (by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, (q _).sum_toReal_eq_one, mul_one, hα1,
          (r w).sum_toReal_eq_one])
    exact ⟨α, uC, hα0, hα1, fun j ↦ (Finset.mem_filter.mp (huC j)).2, hsum_all,
      hc_snd1.trans (hfilter _), hc_snd2.trans (hfilter _)⟩
  let αW : W → Fin KU → ℝ := fun w ↦
    if hw : pW w ≠ 0 then (hstep1 w hw).choose else fun j ↦ if j = 0 then 1 else 0
  let uCW : W → Fin KU → U := fun w ↦
    if hw : pW w ≠ 0 then (hstep1 w hw).choose_spec.choose else fun _ ↦ u₀
  have hαW_spec : ∀ (w : W) (hw : pW w ≠ 0),
      (∀ j, 0 ≤ αW w j) ∧ (∑ j, αW w j = 1) ∧ (∀ j, lam w (uCW w j) ≠ 0) ∧
      (∀ x : X, ∑ j, αW w j * (q (w, uCW w j) x).toReal = (r w x).toReal) ∧
      (∑ j, αW w j * (pmfShannonEntropyReal ((q (w, uCW w j)).bind pYX) -
          pmfShannonEntropyReal (q (w, uCW w j))) =
        ∑ u : U, (lam w u).toReal * (pmfShannonEntropyReal ((q (w, u)).bind pYX) -
          pmfShannonEntropyReal (q (w, u)))) ∧
      (∑ j, αW w j * (∑ x : X, (q (w, uCW w j) x).toReal *
          ∑ y : Y, (pYX x y).toReal * d₂ x (g₂ w (uCW w j) y)) =
        ∑ u : U, (lam w u).toReal * (∑ x : X, (q (w, u) x).toReal *
          ∑ y : Y, (pYX x y).toReal * d₂ x (g₂ w u y))) := fun w hw ↦ by
    dsimp only [αW, uCW]
    split_ifs
    exact (hstep1 w hw).choose_spec.choose_spec
  let E₂ := ({x : X // x ≠ x₀} → ℝ) × ℝ × ℝ × ℝ
  let f₂ : W → E₂ := fun w ↦
    (fun x ↦ (r w x.1).toReal,
     -pmfShannonEntropyReal ((r w).bind pYX) +
       ∑ j, αW w j * (pmfShannonEntropyReal ((q (w, uCW w j)).bind pYX) -
         pmfShannonEntropyReal (q (w, uCW w j))),
     ∑ x : X, (r w x).toReal * d₁ x (g₁ w),
     ∑ j, αW w j * (∑ x : X, (q (w, uCW w j) x).toReal *
       ∑ y : Y, (pYX x y).toReal * d₂ x (g₂ w (uCW w j) y)))
  let tW : Finset W := Finset.univ.filter fun w ↦ pW w ≠ 0
  have hpW1 : ∑ w ∈ tW, (pW w).toReal = 1 := by
    rw [← pW.sum_toReal_eq_one, Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ by by_cases hw : pW w = 0 <;> simp [hw]
  obtain ⟨β, wC, hβ0, hβ1, hwC, hvec₂⟩ := caratheodory_fin (t := tW) (f := f₂)
    (fun _ _ ↦ ENNReal.toReal_nonneg) hpW1 (N := KW) (le_of_eq (finrank_sub_pi_prod_three x₀))
  have hwC_ne : ∀ i : Fin KW, pW (wC i) ≠ 0 := fun i ↦ (Finset.mem_filter.mp (hwC i)).2
  have hpWU_ne : ∀ (i : Fin KW) (j : Fin KU), pWU (wC i, uCW (wC i) j) ≠ 0 := fun i j ↦ by
    rw [hlam]
    exact mul_ne_zero (hwC_ne i) ((hαW_spec (wC i) (hwC_ne i)).2.2.1 j)
  have hfilter₂ : ∀ g : W → ℝ, (∑ w ∈ tW, (pW w).toReal * g w) = ∑ w : W, (pW w).toReal * g w :=
    fun g ↦ by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun w _ ↦ by by_cases hw : pW w = 0 <;> simp [hw]
  have hc2_fst := congr_arg Prod.fst hvec₂
  rw [prod_fst_sum_smul, prod_fst_sum_smul] at hc2_fst
  have hc2_1 := congr_arg (fun v : E₂ ↦ v.2.1) hvec₂
  change (∑ i, β i • f₂ (wC i)).2.1 = (∑ w ∈ tW, (pW w).toReal • f₂ w).2.1 at hc2_1
  rw [prod_snd_sum_smul, prod_snd_sum_smul, prod_fst_sum_smul, prod_fst_sum_smul] at hc2_1
  have hc2_2 := congr_arg (fun v : E₂ ↦ v.2.2.1) hvec₂
  change (∑ i, β i • f₂ (wC i)).2.2.1 = (∑ w ∈ tW, (pW w).toReal • f₂ w).2.2.1 at hc2_2
  rw [prod_snd_sum_smul, prod_snd_sum_smul, prod_snd_sum_smul, prod_snd_sum_smul,
    prod_fst_sum_smul, prod_fst_sum_smul] at hc2_2
  have hc2_3 := congr_arg (fun v : E₂ ↦ v.2.2.2) hvec₂
  change (∑ i, β i • f₂ (wC i)).2.2.2 = (∑ w ∈ tW, (pW w).toReal • f₂ w).2.2.2 at hc2_3
  rw [prod_snd_sum_smul, prod_snd_sum_smul, prod_snd_sum_smul, prod_snd_sum_smul,
    prod_snd_sum_smul, prod_snd_sum_smul] at hc2_3
  simp only [f₂, smul_eq_mul] at hc2_1 hc2_2 hc2_3
  have hfst₂ : ∀ x : X, ∑ i, β i * (r (wC i) x).toReal = (pX x).toReal :=
    sum_eq_of_sum_ne x₀ _ _ (fun x hx ↦ by
      have hc := congr_fun hc2_fst ⟨x, hx⟩
      rw [Finset.sum_apply, Finset.sum_apply] at hc
      simp only [f₂, Pi.smul_apply, smul_eq_mul] at hc
      rw [hc, hfilter₂]
      have heq_rw : pX x = ∑ w : W, pW w * r w x := by
        simp_rw [← hr x, ← Finset.mul_sum]
        have hsum1 : ∑ w : W, (κ x).map Prod.fst w = 1 := by
          rw [← ((κ x).map Prod.fst).tsum_coe, tsum_fintype]
        rw [hsum1, mul_one]
      have htr := congrArg ENNReal.toReal heq_rw
      rw [ENNReal.toReal_sum fun w _ ↦ ENNReal.mul_ne_top (pW.apply_ne_top w)
        ((r w).apply_ne_top x)] at htr
      simpa [ENNReal.toReal_mul] using htr.symm)
    (by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (r _).sum_toReal_eq_one, mul_one, hβ1, pX.sum_toReal_eq_one])
  have hq_zero_of_pX : ∀ (i : Fin KW) (j : Fin KU) (x : X),
      pX x = 0 → q (wC i, uCW (wC i) j) x = 0 := fun i j x hx ↦ by
    have hwu_ne := hpWU_ne i j
    dsimp only [q]
    rw [condOfSum_apply_of_ne x₀ _ (pWU.apply_ne_top _) (hq_sum _) hwu_ne x, hx, zero_mul,
      zero_mul]
  have hκ'_sum : ∀ (x : X) (hx : pX x ≠ 0),
      ∑ ij : Fin KW × Fin KU,
        ENNReal.ofReal (β ij.1 * αW (wC ij.1) ij.2 *
          (q (wC ij.1, uCW (wC ij.1) ij.2) x).toReal / (pX x).toReal) = 1 := fun x hx ↦ by
    have hnn : ∀ ij : Fin KW × Fin KU,
        0 ≤ β ij.1 * αW (wC ij.1) ij.2 *
          (q (wC ij.1, uCW (wC ij.1) ij.2) x).toReal / (pX x).toReal := fun ij ↦
      div_nonneg (mul_nonneg (mul_nonneg (hβ0 ij.1) ((hαW_spec (wC ij.1) (hwC_ne ij.1)).1 ij.2))
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_sum_of_nonneg fun ij _ ↦ hnn ij, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin KW,
        (∑ j : Fin KU, β i * αW (wC i) j *
          (q (wC i, uCW (wC i) j) x).toReal / (pX x).toReal) =
        β i * (r (wC i) x).toReal / (pX x).toReal := fun i ↦ by
      have hsum_j : (∑ j : Fin KU, αW (wC i) j * (q (wC i, uCW (wC i) j) x).toReal) =
          (r (wC i) x).toReal := (hαW_spec (wC i) (hwC_ne i)).2.2.2.1 x
      calc ∑ j : Fin KU,
            β i * αW (wC i) j * (q (wC i, uCW (wC i) j) x).toReal / (pX x).toReal
          = ∑ j : Fin KU,
              (β i / (pX x).toReal) * (αW (wC i) j * (q (wC i, uCW (wC i) j) x).toReal) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (β i / (pX x).toReal) *
              ∑ j : Fin KU, αW (wC i) j * (q (wC i, uCW (wC i) j) x).toReal := by
            rw [← Finset.mul_sum]
        _ = β i * (r (wC i) x).toReal / (pX x).toReal := by
            rw [hsum_j]; ring
    simp_rw [hinner, ← Finset.sum_div, hfst₂ x,
      div_self (ENNReal.toReal_pos hx (pX.apply_ne_top x)).ne', ENNReal.ofReal_one]
  let κ' : X → PMF (Fin KW × Fin KU) := fun x ↦
    if hx : pX x = 0 then PMF.pure (0, 0)
    else PMF.ofFintype (fun ij : Fin KW × Fin KU ↦
      ENNReal.ofReal (β ij.1 * αW (wC ij.1) ij.2 *
        (q (wC ij.1, uCW (wC ij.1) ij.2) x).toReal / (pX x).toReal)) (hκ'_sum x hx)
  let g₁' : Fin KW → Xhat₁ := fun i ↦ g₁ (wC i)
  let g₂' : Fin KW → Fin KU → Y → Xhat₂ := fun i j y ↦ g₂ (wC i) (uCW (wC i) j) y
  have hprod_real : ∀ (x : X) (i : Fin KW) (j : Fin KU),
      (pX x * κ' x (i, j)).toReal =
        β i * αW (wC i) j * (q (wC i, uCW (wC i) j) x).toReal := fun x i j ↦ by
    by_cases hx : pX x = 0
    · simp [hx, hq_zero_of_pX i j x hx]
    · have hnn : 0 ≤ β i * αW (wC i) j *
          (q (wC i, uCW (wC i) j) x).toReal / (pX x).toReal :=
        div_nonneg (mul_nonneg (mul_nonneg (hβ0 i) ((hαW_spec (wC i) (hwC_ne i)).1 j))
          ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      have hx_pos := (ENNReal.toReal_pos hx (pX.apply_ne_top x)).ne'
      simp only [κ', hx, ↓reduceDIte, PMF.ofFintype_apply, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hnn]
      field_simp [hx_pos]
  let pW' : PMF (Fin KW) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (β i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hβ0 i, hβ1, ENNReal.ofReal_one])
  let pWU' : PMF (Fin KW × Fin KU) :=
    PMF.ofFintype (fun ij ↦ ENNReal.ofReal (β ij.1 * αW (wC ij.1) ij.2)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun ij _ ↦
        mul_nonneg (hβ0 ij.1) ((hαW_spec (wC ij.1) (hwC_ne ij.1)).1 ij.2),
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, fun i ↦ (hαW_spec (wC i) (hwC_ne i)).2.1, mul_one]
      rw [hβ1, ENNReal.ofReal_one])
  let lam' : Fin KW → PMF (Fin KU) := fun i ↦
    PMF.ofFintype (fun j ↦ ENNReal.ofReal (αW (wC i) j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hαW_spec (wC i) (hwC_ne i)).1 j,
        (hαW_spec (wC i) (hwC_ne i)).2.1, ENNReal.ofReal_one])
  let r' : Fin KW → PMF X := fun i ↦ r (wC i)
  let q' : Fin KW × Fin KU → PMF X := fun ij ↦ q (wC ij.1, uCW (wC ij.1) ij.2)
  have eq_of_toReal : ∀ (a b : ℝ≥0∞), a ≠ ⊤ → b ≠ ⊤ → a.toReal = b.toReal → a = b :=
    fun a b ha hb h ↦ (ENNReal.toReal_eq_toReal_iff' ha hb).1 h
  have hpWU'_eq : (hbJointPMF pXY κ').map Prod.snd = pWU' := by
    ext ⟨i, j⟩
    refine eq_of_toReal _ _ ((hbJointPMF pXY κ').map Prod.snd |>.apply_ne_top _)
      (pWU'.apply_ne_top _) ?_
    rw [hbJointPMF_map_apply]
    have hs : ∀ x : X, (∑ y : Y, ∑ i' : Fin KW, ∑ j' : Fin KU,
        if (i', j') = (i, j) then pXY (x, y) * κ' x (i', j') else 0) =
        pX x * κ' x (i, j) := fun x ↦ by
      have hy : ∀ y : Y, (∑ i' : Fin KW, ∑ j' : Fin KU,
          if (i', j') = (i, j) then pXY (x, y) * κ' x (i', j') else 0) =
          pXY (x, y) * κ' x (i, j) := fun y ↦ by
        rw [Fintype.sum_eq_single i fun i' hi' ↦ Finset.sum_eq_zero fun j' _ ↦
          ite_false_eq _ (fun h ↦ hi' (congrArg Prod.fst h)) _ _]
        rw [Fintype.sum_eq_single j fun j' hj' ↦
          ite_false_eq _ (fun h ↦ hj' (congrArg Prod.snd h)) _ _]
        exact ite_true_eq _ rfl _ _
      simp_rw [hy, ← Finset.sum_mul]
      dsimp only [pX]
      rw [← pXY.map_fst_apply_fintype x]
    have hs' : ∀ x : X, (∑ y : Y, ∑ i' : Fin KW, ∑ j' : Fin KU,
        if (i', j') = (i, j) then pXY (x, y) * κ' x (i', j') else 0) ≠ ⊤ := fun x ↦ by
      rw [hs x]; exact ENNReal.mul_ne_top (pX.apply_ne_top x) ((κ' x).apply_ne_top (i, j))
    rw [ENNReal.toReal_sum fun x _ ↦ hs' x]
    simp_rw [hs, hprod_real, ← Finset.mul_sum, (q (wC i, uCW (wC i) j)).sum_toReal_eq_one,
      mul_one]
    dsimp only [pWU']
    rw [PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (mul_nonneg (hβ0 i) ((hαW_spec (wC i) (hwC_ne i)).1 j))]
  have hpW'_eq : (hbJointPMF pXY κ').map (fun z ↦ z.2.1) = pW' := by
    ext i
    refine eq_of_toReal _ _ ((hbJointPMF pXY κ').map (fun z ↦ z.2.1) |>.apply_ne_top _)
      (pW'.apply_ne_top _) ?_
    have hcomp : (hbJointPMF pXY κ').map (fun z ↦ z.2.1) = pWU'.map Prod.fst := by
      rw [← hpWU'_eq, PMF.map_comp]; rfl
    rw [hcomp, pWU'.map_fst_apply_fintype i, ENNReal.toReal_sum fun j _ ↦ pWU'.apply_ne_top _]
    dsimp only [pWU', pW']
    simp_rw [PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (mul_nonneg (hβ0 i) ((hαW_spec (wC i) (hwC_ne i)).1 _)),
      ← Finset.mul_sum, (hαW_spec (wC i) (hwC_ne i)).2.1, mul_one,
      ENNReal.toReal_ofReal (hβ0 i)]
  have hr'_eq : ∀ x i, pX x * (κ' x).map Prod.fst i = pW' i * r' i x := fun x i ↦ by
    refine eq_of_toReal _ _ (ENNReal.mul_ne_top (pX.apply_ne_top _)
      (((κ' x).map Prod.fst).apply_ne_top _))
      (ENNReal.mul_ne_top (pW'.apply_ne_top _) ((r' i).apply_ne_top _)) ?_
    rw [ENNReal.toReal_mul, (κ' x).map_fst_apply_fintype i,
      ENNReal.toReal_sum fun j _ ↦ (κ' x).apply_ne_top _, Finset.mul_sum]
    simp_rw [← ENNReal.toReal_mul, hprod_real, mul_assoc, ← Finset.mul_sum,
      (hαW_spec (wC i) (hwC_ne i)).2.2.2.1 x, ENNReal.toReal_mul]
    dsimp only [pW']
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hβ0 i)]
  have hq'_eq : ∀ x ij, pX x * κ' x ij = pWU' ij * q' ij x := fun x ⟨i, j⟩ ↦ by
    refine eq_of_toReal _ _ (ENNReal.mul_ne_top (pX.apply_ne_top _) ((κ' x).apply_ne_top _))
      (ENNReal.mul_ne_top (pWU'.apply_ne_top _) ((q' (i, j)).apply_ne_top _)) ?_
    rw [hprod_real, ENNReal.toReal_mul]
    dsimp only [pWU']
    rw [PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (mul_nonneg (hβ0 i) ((hαW_spec (wC i) (hwC_ne i)).1 j))]
  have hlam'_eq : ∀ i j, pWU' (i, j) = pW' i * lam' i j := fun i j ↦ by
    refine eq_of_toReal _ _ (pWU'.apply_ne_top _)
      (ENNReal.mul_ne_top (pW'.apply_ne_top _) ((lam' i).apply_ne_top _)) ?_
    dsimp only [pWU', pW', lam']
    rw [ENNReal.toReal_mul, PMF.ofFintype_apply, PMF.ofFintype_apply,
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hβ0 i),
      ENNReal.toReal_ofReal ((hαW_spec (wC i) (hwC_ne i)).1 j),
      ENNReal.toReal_ofReal (mul_nonneg (hβ0 i) ((hαW_spec (wC i) (hwC_ne i)).1 j))]
  have hrate' := hbChannelRateNat_eq_cond_decomp pXY κ' pW' pWU' pYX r' q' lam'
    hpYX hpW'_eq hpWU'_eq hr'_eq hq'_eq hlam'_eq
  have hd1' := hbExpectedDistortion1_eq_cond_decomp pXY κ' d₁ g₁' pW' r' hr'_eq
  have hd2' := hbExpectedDistortion2_eq_cond_decomp pXY κ' d₂ g₂' pW' pWU' pYX q' lam'
    hpYX hq'_eq hlam'_eq
  have hpW'_real : ∀ i, (pW' i).toReal = β i := fun i ↦ by
    dsimp only [pW']
    simp [ENNReal.toReal_ofReal (hβ0 i)]
  have hlam'_real : ∀ i j, (lam' i j).toReal = αW (wC i) j := fun i j ↦ by
    dsimp only [lam']
    simp [ENNReal.toReal_ofReal ((hαW_spec (wC i) (hwC_ne i)).1 j)]
  have hrate_eq : hbChannelRateNat pXY κ' = hbChannelRateNat pXY κ := by
    rw [hrate', hrate]
    simp_rw [hpW'_real, hlam'_real]
    rw [hc2_1, hfilter₂]
    refine congrArg (pmfShannonEntropyReal (pXY.map Prod.fst) + ·)
      (Finset.sum_congr rfl fun w _ ↦ ?_)
    by_cases hw : pW w = 0
    · simp [hw]
    · simp only [mul_add, mul_neg]
      rw [(hαW_spec w hw).2.2.2.2.1]
  have hd1_eq : hbExpectedDistortion1 pXY κ' d₁ g₁' = hbExpectedDistortion1 pXY κ d₁ g₁ := by
    rw [hd1', hd1]
    simp_rw [hpW'_real]
    exact hc2_2.trans (hfilter₂ _)
  have hd2_eq : hbExpectedDistortion2 pXY κ' d₂ g₂' = hbExpectedDistortion2 pXY κ d₂ g₂ := by
    rw [hd2', hd2]
    simp_rw [hpW'_real, hlam'_real]
    rw [hc2_3, hfilter₂]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : pW w = 0
    · simp [hw]
    · rw [(hαW_spec w hw).2.2.2.2.2]
  rw [isHBAdmissible_iff] at hadm
  exact ⟨κ', g₁', g₂', isHBAdmissible_iff.mpr ⟨hd1_eq.le.trans hadm.1, hd2_eq.le.trans hadm.2⟩,
    hrate_eq⟩

end CaratheodorySupport

/-! ### Compact polytope attainment and right-continuity -/

section CompactAttainmentAndContinuity

private lemma isCompact_hbPolytope (X W U : Type*) [Fintype W] [Fintype U] :
    IsCompact {v : X → W × U → ℝ | (∀ x wu, 0 ≤ v x wu) ∧ ∀ x, ∑ wu : W × U, v x wu = 1} := by
  have hK_eq : {v : X → W × U → ℝ | (∀ x wu, 0 ≤ v x wu) ∧ ∀ x, ∑ wu : W × U, v x wu = 1} =
      (⋂ x : X, ⋂ wu : W × U, {v : X → W × U → ℝ | 0 ≤ v x wu}) ∩
        (⋂ x : X, {v : X → W × U → ℝ | ∑ wu : W × U, v x wu = 1}) := by
    ext v; simp
  have hK_closed :
      IsClosed {v : X → W × U → ℝ | (∀ x wu, 0 ≤ v x wu) ∧ ∀ x, ∑ wu : W × U, v x wu = 1} := by
    rw [hK_eq]
    exact (isClosed_iInter fun x ↦ isClosed_iInter fun wu ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hK_closed fun v ⟨hv0, hv1⟩ ↦
    ⟨hv0, fun x wu ↦ (Finset.single_le_sum (fun wu' _ ↦ hv0 x wu')
      (Finset.mem_univ wu)).trans_eq (hv1 x)⟩

private lemma channel_of_hbPolytope {X W U : Type*} [Fintype W] [Fintype U]
    {v : X → W × U → ℝ} (hv0 : ∀ x wu, 0 ≤ v x wu) (hv1 : ∀ x, ∑ wu : W × U, v x wu = 1) :
    ∃ κ : X → PMF (W × U), ∀ x wu, (κ x wu).toReal = v x wu :=
  ⟨fun x ↦ PMF.ofFintype (fun wu ↦ ENNReal.ofReal (v x wu)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun wu _ ↦ hv0 x wu, hv1 x, ENNReal.ofReal_one]),
    fun x wu ↦ by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hv0 x wu)]⟩

private def polyMarginalEntropy {X Y W U α : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [Fintype α] [DecidableEq α]
    (pXY : PMF (X × Y)) (π : (X × Y) × (W × U) → α) (v : X → W × U → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog
    (∑ z : (X × Y) × (W × U), (if π z = a then (pXY z.1).toReal else 0) * v z.1.1 z.2)

private lemma continuous_polyMarginalEntropy {X Y W U α : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [Fintype α] [DecidableEq α]
    (pXY : PMF (X × Y)) (π : (X × Y) × (W × U) → α) :
    Continuous (polyMarginalEntropy pXY π) := by
  unfold polyMarginalEntropy
  fun_prop

private lemma polyMarginalEntropy_channel {X Y W U α : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [Fintype α] [DecidableEq α]
    (pXY : PMF (X × Y)) (π : (X × Y) × (W × U) → α) (κ : X → PMF (W × U)) :
    polyMarginalEntropy pXY π (fun x wu ↦ (κ x wu).toReal) =
      pmfShannonEntropyReal ((hbJointPMF pXY κ).map π) := by
  rw [polyMarginalEntropy, pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg Real.negMulLog ?_
  rw [pmf_map_apply_sum, ENNReal.toReal_sum fun z _ ↦ by
    split_ifs <;> [exact (hbJointPMF pXY κ).apply_ne_top z; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · rw [hbJointPMF_apply, ENNReal.toReal_mul]
  · simp

private def polyHBChannelRateNat {X Y W U : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq U]
    (pXY : PMF (X × Y)) (v : X → W × U → ℝ) : ℝ :=
  (polyMarginalEntropy pXY (fun z ↦ z.1.1) v +
      polyMarginalEntropy pXY (fun z ↦ z.2.1) v -
      polyMarginalEntropy pXY (fun z ↦ (z.1.1, z.2.1)) v) +
    (polyMarginalEntropy pXY (fun z ↦ (z.1.1, z.1.2, z.2.1)) v +
      polyMarginalEntropy pXY (fun z ↦ (z.2.2, z.1.2, z.2.1)) v -
      polyMarginalEntropy pXY (fun z ↦ (z.1.2, z.2.1)) v -
      polyMarginalEntropy pXY id v)

private lemma continuous_polyHBChannelRateNat {X Y W U : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq U]
    (pXY : PMF (X × Y)) :
    Continuous (polyHBChannelRateNat (W := W) (U := U) pXY) := by
  refine ((continuous_polyMarginalEntropy pXY _).add
      (continuous_polyMarginalEntropy pXY _) |>.sub
      (continuous_polyMarginalEntropy pXY _)).add ?_
  exact (((continuous_polyMarginalEntropy pXY _).add
      (continuous_polyMarginalEntropy pXY _)).sub
      (continuous_polyMarginalEntropy pXY _)).sub
      (continuous_polyMarginalEntropy pXY _)

private lemma polyHBChannelRateNat_channel {X Y W U : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    polyHBChannelRateNat pXY (fun x wu ↦ (κ x wu).toReal) = hbChannelRateNat pXY κ := by
  rw [polyHBChannelRateNat, hbChannelRateNat_def]
  simp_rw [polyMarginalEntropy_channel]
  rw [PMF.map_id]

private def polyHBDist1 {X Y W U Xhat₁ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁)
    (v : X → W × U → ℝ) : ℝ :=
  ∑ z : (X × Y) × (W × U), (pXY z.1).toReal * v z.1.1 z.2 * d₁ z.1.1 (g₁ z.2.1)

private def polyHBDist2 {X Y W U Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ) (g₂ : W → U → Y → Xhat₂)
    (v : X → W × U → ℝ) : ℝ :=
  ∑ z : (X × Y) × (W × U), (pXY z.1).toReal * v z.1.1 z.2 * d₂ z.1.1 (g₂ z.2.1 z.2.2 z.1.2)

private lemma continuous_polyHBDist1 {X Y W U Xhat₁ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁) :
    Continuous (polyHBDist1 (U := U) pXY d₁ g₁) := by
  unfold polyHBDist1
  fun_prop

private lemma continuous_polyHBDist2 {X Y W U Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ) (g₂ : W → U → Y → Xhat₂) :
    Continuous (polyHBDist2 pXY d₂ g₂) := by
  unfold polyHBDist2
  fun_prop

private lemma polyHBDist1_channel {X Y W U Xhat₁ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁) (κ : X → PMF (W × U)) :
    polyHBDist1 pXY d₁ g₁ (fun x wu ↦ (κ x wu).toReal) =
      hbExpectedDistortion1 pXY κ d₁ g₁ := by
  rw [polyHBDist1, hbExpectedDistortion1_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hbJointPMF_apply, ENNReal.toReal_mul]

private lemma polyHBDist2_channel {X Y W U Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ) (g₂ : W → U → Y → Xhat₂) (κ : X → PMF (W × U)) :
    polyHBDist2 pXY d₂ g₂ (fun x wu ↦ (κ x wu).toReal) =
      hbExpectedDistortion2 pXY κ d₂ g₂ := by
  rw [polyHBDist2, hbExpectedDistortion2_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hbJointPMF_apply, ENNReal.toReal_mul]

private lemma exists_hbOptimal_fin {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Finite Xhat₁] [Finite Xhat₂]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ)
    (hne : (hbFeasibleRates pXY d₁ d₂ D₁ D₂).Nonempty) :
    ∃ (κ : X → PMF (Fin (Fintype.card X + 3) × Fin (Fintype.card X + 2)))
      (g₁ : Fin (Fintype.card X + 3) → Xhat₁)
      (g₂ : Fin (Fintype.card X + 3) → Fin (Fintype.card X + 2) → Y → Xhat₂),
      IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ ∧
        hbChannelRateNat pXY κ = hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ ∧
        IsLeast (hbFeasibleRates pXY d₁ d₂ D₁ D₂) (hbChannelRateNat pXY κ) := by
  classical
  have _ : Fintype Xhat₁ := Fintype.ofFinite Xhat₁
  have _ : Fintype Xhat₂ := Fintype.ofFinite Xhat₂
  let KW := Fintype.card X + 3
  let KU := Fintype.card X + 2
  let P : Set (X → Fin KW × Fin KU → ℝ) :=
    {v | (∀ x wu, 0 ≤ v x wu) ∧ ∀ x, ∑ wu : Fin KW × Fin KU, v x wu = 1}
  let K : (Fin KW → Xhat₁) × (Fin KW → Fin KU → Y → Xhat₂) →
      Set (X → Fin KW × Fin KU → ℝ) := fun g ↦
    P ∩ {v | polyHBDist1 pXY d₁ g.1 v ≤ D₁ ∧ polyHBDist2 pXY d₂ g.2 v ≤ D₂}
  have hP_compact : IsCompact P := isCompact_hbPolytope X (Fin KW) (Fin KU)
  have hK_compact : ∀ g, IsCompact (K g) := fun g ↦
    hP_compact.of_isClosed_subset
      (hP_compact.isClosed.inter
        ((isClosed_le (continuous_polyHBDist1 pXY d₁ g.1) continuous_const).inter
          (isClosed_le (continuous_polyHBDist2 pXY d₂ g.2) continuous_const)))
      Set.inter_subset_left
  let S : Finset ((Fin KW → Xhat₁) × (Fin KW → Fin KU → Y → Xhat₂)) :=
    Finset.univ.filter fun g ↦ (K g).Nonempty
  have hS_ne : S.Nonempty := by
    obtain ⟨_, hr₀⟩ := hne
    rw [mem_hbFeasibleRates_iff] at hr₀
    obtain ⟨_, _, κ₀, g₁₀, g₂₀, hadm₀, _⟩ := hr₀
    obtain ⟨κ₁, g₁₁, g₂₁, hadm₁, _⟩ := exists_hbAdmissible_card_le hadm₀
    rw [isHBAdmissible_iff] at hadm₁
    refine ⟨(g₁₁, g₂₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨fun x wu ↦ (κ₁ x wu).toReal,
      ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (κ₁ x).sum_toReal_eq_one⟩, ?_, ?_⟩
    · rw [polyHBDist1_channel]; exact hadm₁.1
    · rw [polyHBDist2_channel]; exact hadm₁.2
  have hmin_each : ∀ g ∈ S, ∃ v ∈ K g,
      IsMinOn (polyHBChannelRateNat pXY) (K g) v := fun g hg ↦
    (hK_compact g).exists_isMinOn (Finset.mem_filter.mp hg).2
      (continuous_polyHBChannelRateNat (W := Fin KW) (U := Fin KU) pXY).continuousOn
  choose vmin hvmin_mem hvmin_min using hmin_each
  let val : ((Fin KW → Xhat₁) × (Fin KW → Fin KU → Y → Xhat₂)) → ℝ := fun g ↦
    if hg : g ∈ S then polyHBChannelRateNat pXY (vmin g hg) else 0
  obtain ⟨gOpt, hgOpt_mem, hgOpt_min⟩ := S.exists_min_image val hS_ne
  let vOpt := vmin gOpt hgOpt_mem
  have hvOpt_mem := hvmin_mem gOpt hgOpt_mem
  obtain ⟨κOpt, hκOpt⟩ := channel_of_hbPolytope hvOpt_mem.1.1 hvOpt_mem.1.2
  have hvOpt_eq : (fun x wu ↦ (κOpt x wu).toReal) = vOpt := funext fun x ↦ funext (hκOpt x)
  have hadmOpt : IsHBAdmissible pXY d₁ d₂ D₁ D₂ κOpt gOpt.1 gOpt.2 := by
    rw [isHBAdmissible_iff, ← polyHBDist1_channel, ← polyHBDist2_channel, hvOpt_eq]
    exact hvOpt_mem.2
  have hleast : IsLeast (hbFeasibleRates pXY d₁ d₂ D₁ D₂) (hbChannelRateNat pXY κOpt) := by
    refine ⟨?_, ?_⟩
    · rw [mem_hbFeasibleRates_iff]
      exact ⟨Fintype.card X + 2, Fintype.card X + 1, κOpt, gOpt.1, gOpt.2, hadmOpt, rfl⟩
    · rintro r hr
      rw [mem_hbFeasibleRates_iff] at hr
      obtain ⟨_, _, κ, g₁, g₂, hadm, rfl⟩ := hr
      obtain ⟨κ', g₁', g₂', hadm', hrate'⟩ := exists_hbAdmissible_card_le hadm
      rw [isHBAdmissible_iff] at hadm'
      let g' : (Fin KW → Xhat₁) × (Fin KW → Fin KU → Y → Xhat₂) := (g₁', g₂')
      let v' : X → Fin KW × Fin KU → ℝ := fun x wu ↦ (κ' x wu).toReal
      have hv'_mem : v' ∈ K g' := ⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg,
        fun x ↦ (κ' x).sum_toReal_eq_one⟩,
        by rw [polyHBDist1_channel]; exact hadm'.1,
        by rw [polyHBDist2_channel]; exact hadm'.2⟩
      have hg'_mem : g' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v', hv'_mem⟩⟩
      calc hbChannelRateNat pXY κOpt
          = polyHBChannelRateNat pXY vOpt := by rw [← hvOpt_eq, polyHBChannelRateNat_channel]
        _ = val gOpt := by simp [val, hgOpt_mem, vOpt]
        _ ≤ val g' := hgOpt_min g' hg'_mem
        _ = polyHBChannelRateNat pXY (vmin g' hg'_mem) := by simp [val, hg'_mem]
        _ ≤ polyHBChannelRateNat pXY v' := hvmin_min g' hg'_mem hv'_mem
        _ = hbChannelRateNat pXY κ := by rw [polyHBChannelRateNat_channel, hrate']
  exact ⟨κOpt, gOpt.1, gOpt.2, hadmOpt,
    hleast.csInf_eq.symm.trans (hbInfoRateDistortion_def _ _ _ _ _).symm, hleast⟩

/-- **Compact polytope attainment of the Heegard–Berger information rate-distortion function**:
whenever `hbFeasibleRates pXY d₁ d₂ D₁ D₂` is nonempty and the reconstruction alphabets are finite
and nonempty, `hbInfoRateDistortion pXY d₁ d₂ D₁ D₂` is attained as the least element of
`hbFeasibleRates pXY d₁ d₂ D₁ D₂`. -/
theorem isLeast_hbFeasibleRates
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Finite Xhat₁] [Finite Xhat₂]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ)
    (hne : (hbFeasibleRates pXY d₁ d₂ D₁ D₂).Nonempty) :
    IsLeast (hbFeasibleRates pXY d₁ d₂ D₁ D₂) (hbInfoRateDistortion pXY d₁ d₂ D₁ D₂) := by
  obtain ⟨_, _, _, _, hrate, hleast⟩ := exists_hbOptimal_fin pXY d₁ d₂ D₁ D₂ hne
  exact hrate ▸ hleast

/-- **Right-continuity of the Heegard–Berger information rate-distortion function**: whenever
`(D₁, D₂)` is feasible, `hbInfoRateDistortion pXY d₁ d₂ (D₁ + 1/(k+1)) (D₂ + 1/(k+1))` converges
to `hbInfoRateDistortion pXY d₁ d₂ D₁ D₂` as `k → ∞`. -/
theorem tendsto_hbInfoRateDistortion_add
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Finite Xhat₁] [Finite Xhat₂]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ)
    (hne : (hbFeasibleRates pXY d₁ d₂ D₁ D₂).Nonempty) :
    Filter.Tendsto
      (fun k : ℕ ↦ hbInfoRateDistortion pXY d₁ d₂
        (D₁ + 1 / ((k : ℝ) + 1)) (D₂ + 1 / ((k : ℝ) + 1)))
      Filter.atTop (nhds (hbInfoRateDistortion pXY d₁ d₂ D₁ D₂)) := by
  classical
  have _ : Fintype Xhat₁ := Fintype.ofFinite Xhat₁
  have _ : Fintype Xhat₂ := Fintype.ofFinite Xhat₂
  let f : ℕ → ℝ := fun k ↦
    hbInfoRateDistortion pXY d₁ d₂ (D₁ + 1 / ((k : ℝ) + 1)) (D₂ + 1 / ((k : ℝ) + 1))
  let L : ℝ := hbInfoRateDistortion pXY d₁ d₂ D₁ D₂
  have hfeas_k : ∀ k : ℕ,
      (hbFeasibleRates pXY d₁ d₂ (D₁ + 1 / ((k : ℝ) + 1)) (D₂ + 1 / ((k : ℝ) + 1))).Nonempty :=
    fun k ↦ by
      obtain ⟨r, hr⟩ := hne
      rw [mem_hbFeasibleRates_iff] at hr
      obtain ⟨kW, kU, κ, g₁, g₂, hadm, rfl⟩ := hr
      rw [isHBAdmissible_iff] at hadm
      have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨hbChannelRateNat pXY κ, mem_hbFeasibleRates_iff.mpr ⟨kW, kU, κ, g₁, g₂,
        isHBAdmissible_iff.mpr ⟨by linarith [hadm.1], by linarith [hadm.2]⟩, rfl⟩⟩
  have hf_le : ∀ k : ℕ, f k ≤ L := fun k ↦ by
    have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    exact hbInfoRateDistortion_anti hne (by linarith) (by linarith)
  have hf_mono : Monotone f := fun m n hmn ↦ by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn_cast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm1 hmn_cast
    exact hbInfoRateDistortion_anti (hfeas_k n) (by linarith) (by linarith)
  have hex_opt : ∀ k : ℕ, ∃ (g : (Fin (Fintype.card X + 3) → Xhat₁) ×
        (Fin (Fintype.card X + 3) → Fin (Fintype.card X + 2) → Y → Xhat₂))
      (v : X → Fin (Fintype.card X + 3) × Fin (Fintype.card X + 2) → ℝ),
      ((∀ x wu, 0 ≤ v x wu) ∧ ∀ x, ∑ wu, v x wu = 1) ∧
      polyHBDist1 pXY d₁ g.1 v ≤ D₁ + 1 / ((k : ℝ) + 1) ∧
      polyHBDist2 pXY d₂ g.2 v ≤ D₂ + 1 / ((k : ℝ) + 1) ∧
      polyHBChannelRateNat pXY v = f k := fun k ↦ by
    obtain ⟨κ, g₁, g₂, hadm, hrate, _⟩ := exists_hbOptimal_fin pXY d₁ d₂
      (D₁ + 1 / ((k : ℝ) + 1)) (D₂ + 1 / ((k : ℝ) + 1)) (hfeas_k k)
    rw [isHBAdmissible_iff] at hadm
    refine ⟨(g₁, g₂), fun x wu ↦ (κ x wu).toReal,
      ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (κ x).sum_toReal_eq_one⟩, ?_, ?_, ?_⟩
    · rw [polyHBDist1_channel]; exact hadm.1
    · rw [polyHBDist2_channel]; exact hadm.2
    · rw [polyHBChannelRateNat_channel, hrate]
  choose gk vk hvk_poly hvk_d1 hvk_d2 hvk_rate using hex_opt
  obtain ⟨gOpt, hgOpt_inf⟩ := Finite.exists_infinite_fiber gk
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Nat.exists_strictMono_subsequence fun N ↦ by
    obtain ⟨n, hn, hlt⟩ := (Set.infinite_coe_iff.mp hgOpt_inf).exists_gt N
    exact ⟨n, hlt, hn⟩
  obtain ⟨vOpt, hvOpt_poly, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_hbPolytope X (Fin (Fintype.card X + 3)) (Fin (Fintype.card X + 2))).tendsto_subseq
      (fun n ↦ hvk_poly (φ n))
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have hσ_lim : Tendsto (fun n ↦ vk (σ n)) atTop (𝓝 vOpt) := hψ_lim
  have hinv_lim : Tendsto (fun n ↦ 1 / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop
  have hd1_lim : polyHBDist1 pXY d₁ gOpt.1 vOpt ≤ D₁ := by
    have h1 := ((continuous_polyHBDist1 pXY d₁ gOpt.1).continuousAt.tendsto).comp hσ_lim
    have h2 : Tendsto (fun n ↦ D₁ + 1 / ((σ n : ℝ) + 1)) atTop (𝓝 D₁) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦ by
      have hgn : gOpt.1 = (gk (σ n)).1 :=
        (congrArg Prod.fst (Set.mem_singleton_iff.mp (hφ_eq (ψ n)))).symm
      dsimp only [Function.comp_apply]
      rw [hgn]
      exact hvk_d1 (σ n)
  have hd2_lim : polyHBDist2 pXY d₂ gOpt.2 vOpt ≤ D₂ := by
    have h1 := ((continuous_polyHBDist2 pXY d₂ gOpt.2).continuousAt.tendsto).comp hσ_lim
    have h2 : Tendsto (fun n ↦ D₂ + 1 / ((σ n : ℝ) + 1)) atTop (𝓝 D₂) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦ by
      have hgn : gOpt.2 = (gk (σ n)).2 :=
        (congrArg Prod.snd (Set.mem_singleton_iff.mp (hφ_eq (ψ n)))).symm
      dsimp only [Function.comp_apply]
      rw [hgn]
      exact hvk_d2 (σ n)
  obtain ⟨κOpt, hκOpt⟩ := channel_of_hbPolytope hvOpt_poly.1 hvOpt_poly.2
  have hvOpt_eq : (fun x wu ↦ (κOpt x wu).toReal) = vOpt := funext fun x ↦ funext (hκOpt x)
  have hadmOpt : IsHBAdmissible pXY d₁ d₂ D₁ D₂ κOpt gOpt.1 gOpt.2 := by
    rw [isHBAdmissible_iff, ← polyHBDist1_channel, ← polyHBDist2_channel, hvOpt_eq]
    exact ⟨hd1_lim, hd2_lim⟩
  have hL_le_rate : L ≤ polyHBChannelRateNat pXY vOpt := by
    rw [← hvOpt_eq, polyHBChannelRateNat_channel]
    exact hbInfoRateDistortion_le_of_isHBAdmissible hadmOpt
  have hrate_lim : Tendsto (f ∘ σ) atTop (𝓝 (polyHBChannelRateNat pXY vOpt)) := by
    have hc := ((continuous_polyHBChannelRateNat (W := Fin (Fintype.card X + 3))
      (U := Fin (Fintype.card X + 2)) pXY).continuousAt.tendsto).comp hσ_lim
    exact hc.congr fun n ↦ hvk_rate (σ n)
  have hrate_le_L : polyHBChannelRateNat pXY vOpt ≤ L :=
    le_of_tendsto hrate_lim (Eventually.of_forall fun n ↦ hf_le (σ n))
  have hrate_eq_L : polyHBChannelRateNat pXY vOpt = L := le_antisymm hrate_le_L hL_le_rate
  have hsub_lim : Tendsto (f ∘ σ) atTop (𝓝 L) := hrate_eq_L ▸ hrate_lim
  rw [Metric.tendsto_atTop] at hsub_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsub_lim ε hε
  refine ⟨σ N, fun k hk ↦ ?_⟩
  have hNN := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hNN ⊢
  have h1 : f (σ N) ≤ f k := hf_mono hk
  have h2 : f k ≤ L := hf_le k
  dsimp only [f, L, Function.comp_apply] at hNN h1 h2 ⊢
  exact ⟨by linarith [hNN.1, h1], by linarith [hNN.2, h2]⟩

end CompactAttainmentAndContinuity

end InformationTheory

end
