module

public import PaperLib.Probability.GaussianDiscrepancy.BoundaryRounding

import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Oracle-Only Central-Cut Ellipsoid Projection onto Convex Bodies in the Cube

Building on `PaperLib.Probability.GaussianDiscrepancy.BoundaryRounding`, this module implements
and proves the correctness and polynomial query bound of the oracle-only central-cut ellipsoid
method (`ProbabilityTheory.ellipsoidNearestCube`, `ProbabilityTheory.ellipsoidQueryCount`,
`ProbabilityTheory.ellipsoidNearestCube_spec`) for computing an $\eta$-approximate Euclidean
projection onto $K \cap [-1, 1]^n$ using solely separation-oracle queries `orc.query`.

## Main declarations

- `ProbabilityTheory.ellipsoidQueryBudget`: polynomial separation-oracle query bound
  $O\bigl(n^2 (\log n + \log(1 / \eta) + \log R + \log(1 / r))\bigr)$.
- `ProbabilityTheory.ellipsoidNearestCubeRun`, `ProbabilityTheory.ellipsoidNearestCube`,
  `ProbabilityTheory.ellipsoidQueryCount`: oracle-only central-cut ellipsoid method (with 1D
  bisection base case) and exact query counter.
- `ProbabilityTheory.ellipsoidNearestCube_spec`: membership $\tilde y \in K \cap [-1, 1]^n$,
  projection accuracy $\|\tilde y - y^*(x^*)\|_2 \le \eta$, and polynomial query bound.
-/

public section

open MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

section EllipsoidAlgorithm

/-- Polynomial separation-oracle query budget
$O\bigl(n^2 (\log n + \log(1 / \eta) + \log R + \log(1 / r))\bigr)$
for `ellipsoidNearestCube`. -/
noncomputable def ellipsoidQueryBudget (n : ℕ) (η R r : ℝ) : ℕ :=
  if n ≤ 1 then
    Nat.ceil (Real.logb 2 (1 / η)) + 3
  else
    let ρ := (η ^ 2 / (8 * (R + √(n : ℝ)) ^ 2)) * r
    Nat.ceil (2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ)) + 2

/-- Definitional formula for `ellipsoidQueryBudget`. -/
theorem ellipsoidQueryBudget_def (n : ℕ) (η R r : ℝ) :
    ellipsoidQueryBudget n η R r =
      if n ≤ 1 then
        Nat.ceil (Real.logb 2 (1 / η)) + 3
      else
        let ρ := (η ^ 2 / (8 * (R + √(n : ℝ)) ^ 2)) * r
        Nat.ceil (2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ)) + 2 := by rfl

private noncomputable def bisect1D
    (qfn : EuclideanSpace ℝ (Fin 1) → Option (EuclideanSpace ℝ (Fin 1))) :
    ℕ → ℝ → ℝ → ℝ × ℝ × ℕ
  | 0, lo, hi => (lo, hi, 0)
  | k + 1, lo, hi =>
      let mid := (lo + hi) / 2
      match qfn (EuclideanSpace.single 0 mid) with
      | none =>
          let res := bisect1D qfn k mid hi
          (res.1, res.2.1, res.2.2 + 1)
      | some _ =>
          let res := bisect1D qfn k lo mid
          (res.1, res.2.1, res.2.2 + 1)

private noncomputable def solve1D
    (qfn : EuclideanSpace ℝ (Fin 1) → Option (EuclideanSpace ℝ (Fin 1)))
    (η : ℝ) (xStar : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) × ℕ :=
  match qfn (EuclideanSpace.single 0 1) with
  | none =>
      (WithLp.toLp 2 (fun _ ↦ min 1 (max (-1) (xStar.ofLp 0))), 1)
  | some _ =>
      let steps := Nat.ceil (Real.logb 2 (1 / η)) + 1
      let r := bisect1D qfn steps 0 1
      (WithLp.toLp 2 (fun _ ↦ min r.1 (max (-r.1) (xStar.ofLp 0))), r.2.2 + 1)

private noncomputable def ellipsoidCutStep {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ≠ 0) :
    EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  let g := LinearMap.adjoint B.toLinearMap a
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h0 : ⟪a, a⟫ = 0 := by
      calc ⟪a, a⟫ = ⟪a, B (B.symm a)⟫ := by rw [B.apply_symm_apply]
        _ = ⟪g, B.symm a⟫ := (LinearMap.adjoint_inner_left B.toLinearMap (B.symm a) a).symm
        _ = 0 := by rw [hg0, inner_zero_left]
    exact ha (inner_self_eq_zero.mp h0)
  let u : EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := by
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    dsimp [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hgn, inv_mul_cancel₀ hgn.ne']
  let M := lownerJohnHalfBallEquiv hn hu
  exact (c + B (-(((n : ℝ) + 1)⁻¹ • u)), M.trans B)

private noncomputable def ellipsoidLoop {n : ℕ} (hn : 2 ≤ n)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℕ
  | 0, _, _, best => (best, 0)
  | m + 1, c, B, best => by
      classical
      let violCube : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 < |c.ofLp i|
      by_cases hviol : violCube.Nonempty
      · let i₀ := violCube.min' hviol
        let a : EuclideanSpace ℝ (Fin n) :=
          if 0 ≤ c.ofLp i₀ then EuclideanSpace.single i₀ 1 else -EuclideanSpace.single i₀ 1
        have ha_ne : a ≠ 0 := by
          have h1 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
            intro h0; have := congrArg (fun v ↦ v.ofLp i₀) h0; simp [EuclideanSpace.single] at this
          dsimp [a]; split_ifs; exacts [h1, neg_ne_zero.mpr h1]
        let step := ellipsoidCutStep hn c B a ha_ne
        exact ellipsoidLoop hn qfn xStar m step.1 step.2 best
      · exact match qfn c with
        | some a =>
            if ha : a = 0 then
              (best, 1)
            else
              let step := ellipsoidCutStep hn c B a ha
              let res := ellipsoidLoop hn qfn xStar m step.1 step.2 best
              (res.1, res.2 + 1)
        | none =>
            let best' := if ‖c - xStar‖ ≤ ‖best - xStar‖ then c else best
            if hcx : c = xStar then
              (best', 1)
            else
              have ha_ne : c - xStar ≠ 0 := sub_ne_zero.mpr hcx
              let step := ellipsoidCutStep hn c B (c - xStar) ha_ne
              let res := ellipsoidLoop hn qfn xStar m step.1 step.2 best'
              (res.1, res.2 + 1)

/-- Oracle-only central-cut ellipsoid projection paired with its exact oracle query count. -/
noncomputable def ellipsoidNearestCubeRun {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (η R r : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℕ :=
  if h0 : n = 0 then
    (0, 0)
  else if h1 : n = 1 then
    let e1 : Fin 1 ≃ Fin n := Equiv.ofBijective (fun i ↦ ⟨i.1, by omega⟩)
      ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj hij), fun j ↦ ⟨⟨0, by omega⟩, Fin.ext (by omega)⟩⟩
    let to1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) :=
      fun v ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (e1 i))
    let from1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ WithLp.toLp 2 (fun j ↦ w.ofLp (e1.symm j))
    let res := solve1D (fun q ↦ (qfn (from1 q)).map to1) η (to1 xStar)
    (from1 res.1, res.2)
  else
    have hn2 : 2 ≤ n := by omega
    have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    let B0 : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun z ↦ √(n : ℝ) • z
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun c z ↦ by simp [smul_smul, mul_comm]
        invFun := fun z ↦ (√(n : ℝ))⁻¹ • z
        left_inv := fun z ↦ inv_smul_smul₀ hn_pos.ne' z
        right_inv := fun z ↦ smul_inv_smul₀ hn_pos.ne' z }
    let T := ellipsoidQueryBudget n η R r
    ellipsoidLoop hn2 qfn xStar T 0 B0 0

/-- Approximate nearest-cube point $\tilde y \in K \cap [-1, 1]^n$ returned by the oracle-only
central-cut ellipsoid algorithm. -/
noncomputable def ellipsoidNearestCube {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (η R r : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (ellipsoidNearestCubeRun qfn η R r xStar).1

/-- Exact number of calls made to `qfn` during `ellipsoidNearestCube`. -/
noncomputable def ellipsoidQueryCount {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (η R r : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (ellipsoidNearestCubeRun qfn η R r xStar).2

/-- Definitional formula for `ellipsoidNearestCube`. -/
theorem ellipsoidNearestCube_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (η R r : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    ellipsoidNearestCube qfn η R r xStar = (ellipsoidNearestCubeRun qfn η R r xStar).1 := by rfl

/-- Definitional formula for `ellipsoidQueryCount`. -/
theorem ellipsoidQueryCount_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (η R r : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    ellipsoidQueryCount qfn η R r xStar = (ellipsoidNearestCubeRun qfn η R r xStar).2 := by rfl

private noncomputable def ellipsoidSet {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  c +ᵥ (B.toLinearMap '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

private lemma ellipsoidCutStep_spec {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ≠ 0) :
    let step := ellipsoidCutStep hn c B a ha
    ({y ∈ ellipsoidSet c B | ⟪a, y⟫ ≤ ⟪a, c⟫} ⊆ ellipsoidSet step.1 step.2) ∧
      |LinearMap.det step.2.toLinearMap| ≤
        |LinearMap.det B.toLinearMap| * Real.exp (-1 / (2 * ((n : ℝ) + 1))) := by
  dsimp only [ellipsoidCutStep]
  let g := LinearMap.adjoint B.toLinearMap a
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h0 : ⟪a, a⟫ = 0 := by
      calc ⟪a, a⟫ = ⟪a, B (B.symm a)⟫ := by rw [B.apply_symm_apply]
        _ = ⟪g, B.symm a⟫ := (LinearMap.adjoint_inner_left B.toLinearMap (B.symm a) a).symm
        _ = 0 := by rw [hg0, inner_zero_left]
    exact ha (inner_self_eq_zero.mp h0)
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hgn, inv_mul_cancel₀ hgn.ne']
  let M := lownerJohnHalfBallEquiv hn hu
  refine ⟨?_, ?_⟩
  · rintro y ⟨⟨v, ⟨z, hzB, rfl⟩, rfl⟩, hcut⟩
    have hz_norm : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hzB
    have hgz_le : ⟪g, z⟫ ≤ 0 := by
      have h1 : ⟪a, c + B.toLinearMap z⟫ = ⟪a, c⟫ + ⟪g, z⟫ := by
        rw [inner_add_right, LinearMap.adjoint_inner_left B.toLinearMap z a]
      change ⟪a, c + B.toLinearMap z⟫ ≤ ⟪a, c⟫ at hcut
      linarith
    have huz_le : ⟪u, z⟫ ≤ 0 := by
      dsimp [u]; rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hgn.le) hgz_le
    obtain ⟨z', hz'B, hz_eq⟩ := lownerJohnHalfBallEquiv_encloses hn hu hz_norm huz_le
    refine ⟨(M.trans B).toLinearMap z', ⟨z', hz'B, rfl⟩, ?_⟩
    change (c + B (-(((n : ℝ) + 1)⁻¹ • u))) + B (M z') = c + B z
    rw [add_assoc, ← map_add B, ← hz_eq]
  · have hcomp : (M.trans B).toLinearMap = B.toLinearMap ∘ₗ M.toLinearMap := rfl
    obtain ⟨hdet_pos, hdet_le⟩ := det_lownerJohnHalfBallEquiv_le hn hu
    rw [hcomp, LinearMap.det_comp, abs_mul, abs_of_pos hdet_pos]
    exact mul_le_mul_of_nonneg_left hdet_le (abs_nonneg _)

private lemma bisect1D_spec {K : Set (EuclideanSpace ℝ (Fin 1))}
    (h0K : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K) (hK_sym : ∀ y ∈ K, -y ∈ K)
    (orc : SeparationOracle K) :
    ∀ (k : ℕ) {lo hi : ℝ},
      EuclideanSpace.single 0 lo ∈ K →
      0 ≤ lo → 0 < hi → lo ≤ hi → hi ≤ 1 →
      (∀ y ∈ K, |y.ofLp 0| ≤ hi) →
      let res := bisect1D orc.query k lo hi
      EuclideanSpace.single 0 res.1 ∈ K ∧
      0 ≤ res.1 ∧ res.1 ≤ res.2.1 ∧ res.2.1 ≤ 1 ∧
      res.2.1 - res.1 = (hi - lo) / (2 ^ k : ℝ) ∧
      (∀ y ∈ K, |y.ofLp 0| ≤ res.2.1) ∧
      res.2.2 = k
  | 0, lo, hi, hloK, hlo0, _, hlohi, hhi1, hbound => by
      dsimp only [bisect1D]
      rw [pow_zero, div_one]
      exact ⟨hloK, hlo0, hlohi, hhi1, rfl, hbound, rfl⟩
  | k + 1, lo, hi, hloK, hlo0, hhi_pos, hlohi, hhi1, hbound => by
      dsimp only [bisect1D]
      let mid := (lo + hi) / 2
      have hmid_pos : 0 < mid := by dsimp [mid]; linarith
      cases hq : orc.query (EuclideanSpace.single 0 mid) with
      | none =>
          dsimp only
          have hmidK : EuclideanSpace.single 0 mid ∈ K := orc.mem_of_none hq
          have ih := bisect1D_spec h0K hK_sym orc k hmidK hmid_pos.le hhi_pos
            (by dsimp [mid]; linarith) hhi1 hbound
          dsimp only at ih
          refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, ih.2.2.2.2.2.1,
            congrArg (· + 1) ih.2.2.2.2.2.2⟩
          rw [ih.2.2.2.2.1]; dsimp [mid]; ring
      | some a =>
          dsimp only
          obtain ⟨ha_ne, hsep⟩ := orc.sep_of_some hq
          have ha0_ne : a.ofLp 0 ≠ 0 := fun h0 ↦ ha_ne (by ext i; fin_cases i; exact h0)
          have ha0_nn : 0 ≤ a.ofLp 0 * mid := by
            have h0 : 0 ≤ mid * a.ofLp 0 := by
              simpa [PiLp.inner_apply, EuclideanSpace.single] using hsep 0 h0K
            linarith
          have ha0_pos : 0 < a.ofLp 0 := by
            rcases lt_trichotomy (a.ofLp 0) 0 with hlt | heq | hgt
            · exfalso; nlinarith
            · exact absurd heq ha0_ne
            · exact hgt
          have hbound_mid : ∀ y ∈ K, |y.ofLp 0| ≤ mid := fun y hyK ↦ by
            have h1 : y.ofLp 0 ≤ mid := by
              have hs := hsep y hyK
              simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
                RCLike.conj_to_real, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hs
              nlinarith
            have h2 : -y.ofLp 0 ≤ mid := by
              have hs := hsep (-y) (hK_sym y hyK)
              simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
                RCLike.conj_to_real, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
                PiLp.neg_apply] at hs
              nlinarith
            exact abs_le.mpr ⟨by linarith, h1⟩
          have ih := bisect1D_spec h0K hK_sym orc k hloK hlo0 hmid_pos
            (by dsimp [mid]; linarith) (by dsimp [mid]; linarith) hbound_mid
          dsimp only at ih
          refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, ih.2.2.2.2.2.1,
            congrArg (· + 1) ih.2.2.2.2.2.2⟩
          rw [ih.2.2.2.2.1]; dsimp [mid]; ring

private lemma clamp1D_dist_nearestCubePoint_le {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ y ∈ K, -y ∈ K)
    {lo hi η : ℝ} (hloK : EuclideanSpace.single 0 lo ∈ K)
    (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi1 : hi ≤ 1) (hη0 : 0 < η) (hgap_le : hi - lo ≤ η)
    (hbound_hi : ∀ y ∈ K, |y.ofLp 0| ≤ hi)
    (xStar : EuclideanSpace ℝ (Fin 1))
    (hyT_mem : WithLp.toLp 2 (fun _ : Fin 1 ↦ min lo (max (-lo) (xStar.ofLp 0))) ∈
      K ∩ stdCube 1) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ min lo (max (-lo) (xStar.ofLp 0))) -
        nearestCubePoint K xStar‖ ≤ η := by
  let yT : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 (fun _ ↦ min lo (max (-lo) (xStar.ofLp 0)))
  let yStar := nearestCubePoint K xStar
  obtain ⟨hyS_mem, hyS_min, _⟩ := nearestCubePoint_spec ⟨yT, hyT_mem⟩ hK_closed hK_conv xStar
  have hn_eq : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u.ofLp 0| := fun u ↦ by
    have hsq : ‖u‖ ^ 2 = |u.ofLp 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    nlinarith [norm_nonneg u, abs_nonneg (u.ofLp 0)]
  rw [hn_eq]
  have hyS_b := abs_le.mp (hbound_hi yStar hyS_mem.1)
  rcases lt_or_ge (yStar.ofLp 0) (-lo) with hlt_neg | hge_neg
  · have hneg_mem : -EuclideanSpace.single 0 lo ∈ K ∩ stdCube 1 :=
      ⟨hK_sym _ hloK, mem_stdCube_iff.mpr fun i ↦ by
        fin_cases i; simp [EuclideanSpace.single, abs_of_nonneg hlo0, hlohi.trans hhi1]⟩
    have hmin_neg := hyS_min _ hneg_mem
    rw [hn_eq, hn_eq] at hmin_neg
    have hneg_eval : (xStar - -EuclideanSpace.single 0 lo).ofLp 0 = xStar.ofLp 0 + lo := by
      simp [EuclideanSpace.single]
    have hsub_eval : (xStar - yStar).ofLp 0 = xStar.ofLp 0 - yStar.ofLp 0 := rfl
    rw [hsub_eval, hneg_eval] at hmin_neg
    have hx_le : xStar.ofLp 0 ≤ -lo := by
      by_contra hgt; push Not at hgt
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hmin_neg; linarith
    have hyT_val : yT.ofLp 0 = -lo := by
      dsimp [yT]; rw [max_eq_left hx_le, min_eq_right (by linarith)]
    change |yT.ofLp 0 - yStar.ofLp 0| ≤ η
    rw [hyT_val, abs_of_nonneg (by linarith)]; linarith
  · rcases le_or_gt (yStar.ofLp 0) lo with hle_pos | hgt_pos
    · have hyS_eq : yT = yStar := by
        have hmin_yT : ∀ w : EuclideanSpace ℝ (Fin 1), |w.ofLp 0| ≤ lo →
            ‖xStar - yT‖ ≤ ‖xStar - w‖ := fun w hw ↦ by
          have hwb := abs_le.mp hw
          rw [hn_eq, hn_eq]; dsimp [yT]
          rcases le_or_gt (xStar.ofLp 0) (-lo) with h1 | h1
          · rw [max_eq_left h1, min_eq_right (by linarith),
              abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_right h1.le]
            rcases le_or_gt (xStar.ofLp 0) lo with h2 | h2
            · rw [min_eq_right h2]; simp
            · rw [min_eq_left h2.le, abs_of_nonneg (by linarith),
                abs_of_nonneg (by linarith)]; linarith
        have hle1 := hmin_yT yStar (abs_le.mpr ⟨hge_neg, hle_pos⟩)
        have hle2 := hyS_min yT hyT_mem
        exact eq_nearestCubePoint_of_norm_le hK_closed hK_conv hyT_mem
          fun w hw ↦ le_trans (le_antisymm hle1 hle2).le (hyS_min w hw)
      change |yT.ofLp 0 - yStar.ofLp 0| ≤ η
      rw [hyS_eq, sub_self, abs_zero]; exact hη0.le
    · have hpos_mem : EuclideanSpace.single 0 lo ∈ K ∩ stdCube 1 :=
        ⟨hloK, mem_stdCube_iff.mpr fun i ↦ by
          fin_cases i; simp [EuclideanSpace.single, abs_of_nonneg hlo0, hlohi.trans hhi1]⟩
      have hmin_pos := hyS_min _ hpos_mem
      rw [hn_eq, hn_eq] at hmin_pos
      have hpos_eval : (xStar - EuclideanSpace.single 0 lo).ofLp 0 = xStar.ofLp 0 - lo := by
        simp [EuclideanSpace.single]
      have hsub_eval : (xStar - yStar).ofLp 0 = xStar.ofLp 0 - yStar.ofLp 0 := rfl
      rw [hsub_eval, hpos_eval] at hmin_pos
      have hx_ge : lo ≤ xStar.ofLp 0 := by
        by_contra hlt; push Not at hlt
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hmin_pos; linarith
      have hyT_val : yT.ofLp 0 = lo := by
        dsimp [yT]; rw [max_eq_right (by linarith), min_eq_left hx_ge]
      change |yT.ofLp 0 - yStar.ofLp 0| ≤ η
      rw [hyT_val, abs_of_neg (by linarith)]; linarith

private lemma solve1D_spec {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ y ∈ K, -y ∈ K)
    (h0K : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K)
    (orc : SeparationOracle K)
    {η : ℝ} (hη0 : 0 < η)
    (xStar : EuclideanSpace ℝ (Fin 1)) :
    let res := solve1D orc.query η xStar
    res.1 ∈ K ∩ stdCube 1 ∧
      ‖res.1 - nearestCubePoint K xStar‖ ≤ η ∧
      res.2 ≤ Nat.ceil (Real.logb 2 (1 / η)) + 3 := by
  have hKC_ne : (K ∩ stdCube 1).Nonempty := ⟨0, h0K, zero_mem_stdCube 1⟩
  obtain ⟨hyS_mem, hyS_min, _⟩ := nearestCubePoint_spec hKC_ne hK_closed hK_conv xStar
  let yStar := nearestCubePoint K xStar
  dsimp only [solve1D]
  cases hq1 : orc.query (EuclideanSpace.single 0 1) with
  | none =>
      dsimp only
      have h1K : EuclideanSpace.single 0 (1 : ℝ) ∈ K := orc.mem_of_none hq1
      let yT : EuclideanSpace ℝ (Fin 1) :=
        WithLp.toLp 2 (fun _ ↦ min 1 (max (-1) (xStar.ofLp 0)))
      have hyT_C : yT ∈ stdCube 1 := mem_stdCube_iff.mpr fun i ↦ by
        fin_cases i
        dsimp [yT]
        rw [abs_le]
        exact ⟨le_min (by norm_num) (le_max_left (-1) _), min_le_left 1 _⟩
      have hyT_K : yT ∈ K := by
        have ht : |yT.ofLp 0| ≤ 1 := mem_stdCube_iff.mp hyT_C 0
        have hcomb : ((1 + yT.ofLp 0) / 2) • EuclideanSpace.single 0 (1 : ℝ) +
            ((1 - yT.ofLp 0) / 2) • (-EuclideanSpace.single 0 (1 : ℝ)) ∈ K :=
          hK_conv h1K (hK_sym _ h1K)
            (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2]) (by ring)
        have heq : ((1 + yT.ofLp 0) / 2) • EuclideanSpace.single 0 (1 : ℝ) +
            ((1 - yT.ofLp 0) / 2) • (-EuclideanSpace.single 0 (1 : ℝ)) = yT := by
          ext i; fin_cases i
          simp [EuclideanSpace.single]; ring
        rwa [heq] at hcomb
      have hyT_eq : yT = yStar := by
        refine eq_nearestCubePoint_of_norm_le hK_closed hK_conv ⟨hyT_K, hyT_C⟩ fun w hw ↦ ?_
        have hw1 := abs_le.mp (mem_stdCube_iff.mp hw.2 0)
        have hn_eq : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u.ofLp 0| := fun u ↦ by
          have hsq : ‖u‖ ^ 2 = |u.ofLp 0| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
          nlinarith [norm_nonneg u, abs_nonneg (u.ofLp 0)]
        rw [hn_eq, hn_eq]
        dsimp [yT]
        rcases le_or_gt (xStar.ofLp 0) (-1) with hlo | hgt_lo
        · rw [max_eq_left hlo, min_eq_right (by norm_num), abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · rw [max_eq_right hgt_lo.le]
          rcases le_or_gt (xStar.ofLp 0) 1 with hhi | hgt_hi
          · rw [min_eq_right hhi]; simp
          · rw [min_eq_left hgt_hi.le, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
      refine ⟨⟨hyT_K, hyT_C⟩, ?_, by omega⟩
      change ‖yT - yStar‖ ≤ η
      rw [hyT_eq, sub_self, norm_zero]; exact hη0.le
  | some a =>
      dsimp only
      obtain ⟨ha_ne, hsep⟩ := orc.sep_of_some hq1
      have ha0_ne : a.ofLp 0 ≠ 0 := fun h0 ↦ ha_ne (by ext i; fin_cases i; exact h0)
      have ha0_nn : 0 ≤ a.ofLp 0 := by
        have h0 := hsep 0 h0K
        simpa [PiLp.inner_apply, EuclideanSpace.single] using h0
      have ha0_pos : 0 < a.ofLp 0 := lt_of_le_of_ne ha0_nn ha0_ne.symm
      have hbound1 : ∀ y ∈ K, |y.ofLp 0| ≤ 1 := fun y hyK ↦ by
        have h1 : y.ofLp 0 ≤ 1 := by
          have hs := hsep y hyK
          simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
            RCLike.conj_to_real, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hs
          nlinarith
        have h2 : -y.ofLp 0 ≤ 1 := by
          have hs := hsep (-y) (hK_sym y hyK)
          simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
            RCLike.conj_to_real, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
            PiLp.neg_apply] at hs
          nlinarith
        exact abs_le.mpr ⟨by linarith, h1⟩
      let steps := Nat.ceil (Real.logb 2 (1 / η)) + 1
      have h0_single : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) ∈ K := by
        convert h0K; ext i; fin_cases i; simp [EuclideanSpace.single]
      have hbi := bisect1D_spec h0K hK_sym orc steps h0_single le_rfl zero_lt_one zero_le_one
        le_rfl hbound1
      dsimp only at hbi
      set lo := (bisect1D orc.query steps 0 1).1
      set hi := (bisect1D orc.query steps 0 1).2.1
      set cnt := (bisect1D orc.query steps 0 1).2.2
      obtain ⟨hloK, hlo0, hlohi, hhi1, hgap, hbound_hi, hcnt⟩ := hbi
      have hgap_le : hi - lo ≤ η := by
        have hpow_gt : 1 / η ≤ (2 : ℝ) ^ steps := by
          have hle_s : Real.logb 2 (1 / η) ≤ (steps : ℝ) := by
            dsimp [steps]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (1 / η))]
          calc 1 / η = (2 : ℝ) ^ Real.logb 2 (1 / η) :=
                (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
            _ ≤ (2 : ℝ) ^ (steps : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hle_s
            _ = (2 : ℝ) ^ steps := Real.rpow_natCast 2 steps
        have hdiv_le : (1 : ℝ) / (2 ^ steps : ℝ) ≤ η := by
          rw [div_le_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_left hpow_gt hη0.le
          rwa [mul_one_div_cancel hη0.ne'] at hm
        calc hi - lo = (1 - 0) / (2 ^ steps : ℝ) := hgap
          _ = 1 / (2 ^ steps : ℝ) := by ring
          _ ≤ η := hdiv_le
      let yT : EuclideanSpace ℝ (Fin 1) :=
        WithLp.toLp 2 (fun _ ↦ min lo (max (-lo) (xStar.ofLp 0)))
      have hyT_lo : |yT.ofLp 0| ≤ lo := by
        dsimp [yT]; rw [abs_le]
        exact ⟨le_min (by linarith) (le_max_left (-lo) _), min_le_left lo _⟩
      have hyT_C : yT ∈ stdCube 1 := mem_stdCube_iff.mpr fun i ↦ by
        fin_cases i; exact hyT_lo.trans (hlohi.trans hhi1)
      have hyT_K : yT ∈ K := by
        rcases eq_or_lt_of_le hlo0 with hlo_z | hlo_pos
        · have hy0 : yT = 0 := by
            ext i; fin_cases i
            have : |yT.ofLp 0| ≤ 0 := by rwa [← hlo_z] at hyT_lo
            exact abs_nonpos_iff.mp this
          rwa [hy0]
        · have ht := abs_le.mp hyT_lo
          have hcomb : ((lo + yT.ofLp 0) / (2 * lo)) • EuclideanSpace.single 0 lo +
              ((lo - yT.ofLp 0) / (2 * lo)) • (-EuclideanSpace.single 0 lo) ∈ K :=
            hK_conv hloK (hK_sym _ hloK)
              (div_nonneg (by linarith [ht.1]) (by positivity))
              (div_nonneg (by linarith [ht.2]) (by positivity))
              (by rw [← add_div]; ring_nf; exact div_self (by positivity))
          have heq : ((lo + yT.ofLp 0) / (2 * lo)) • EuclideanSpace.single 0 lo +
              ((lo - yT.ofLp 0) / (2 * lo)) • (-EuclideanSpace.single 0 lo) = yT := by
            ext i
            rw [Subsingleton.elim i 0]
            have hs0 : (((lo + yT.ofLp 0) / (2 * lo)) • EuclideanSpace.single (0 : Fin 1) lo +
                ((lo - yT.ofLp 0) / (2 * lo)) • (-EuclideanSpace.single (0 : Fin 1) lo)).ofLp 0 =
                ((lo + yT.ofLp 0) / (2 * lo)) * lo + ((lo - yT.ofLp 0) / (2 * lo)) * (-lo) := by
              simp [EuclideanSpace.single]
            rw [hs0]
            field_simp [hlo_pos.ne']; ring
          rwa [heq] at hcomb
      have hdist_le : ‖yT - yStar‖ ≤ η :=
        clamp1D_dist_nearestCubePoint_le hK_closed hK_conv hK_sym hloK hlo0 hlohi hhi1 hη0
          hgap_le hbound_hi xStar ⟨hyT_K, hyT_C⟩
      refine ⟨⟨hyT_K, hyT_C⟩, hdist_le, ?_⟩
      rw [hcnt]; dsimp [steps]; omega

private lemma ellipsoidCutStep_det_mul {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ≠ 0) (m : ℕ) :
    |LinearMap.det (ellipsoidCutStep hn c B a ha).2.toLinearMap| *
      Real.exp (-(m : ℝ) / (2 * ((n : ℝ) + 1))) ≤
      |LinearMap.det B.toLinearMap| *
        Real.exp (-((m + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) := by
  obtain ⟨_, hdet_step⟩ := ellipsoidCutStep_spec hn c B a ha
  calc |LinearMap.det (ellipsoidCutStep hn c B a ha).2.toLinearMap| *
        Real.exp (-(m : ℝ) / (2 * ((n : ℝ) + 1)))
      ≤ (|LinearMap.det B.toLinearMap| * Real.exp (-1 / (2 * ((n : ℝ) + 1)))) *
          Real.exp (-(m : ℝ) / (2 * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hdet_step (Real.exp_pos _).le
    _ = |LinearMap.det B.toLinearMap| *
          Real.exp (-((m + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

private lemma cube_viol_cut_spec {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n}
    (hi₀_gt : 1 < |c.ofLp i₀|) :
    let a : EuclideanSpace ℝ (Fin n) :=
      if 0 ≤ c.ofLp i₀ then EuclideanSpace.single i₀ 1 else -EuclideanSpace.single i₀ 1
    a ≠ 0 ∧ ∀ y ∈ stdCube n, ⟪a, y⟫ ≤ ⟪a, c⟫ := by
  intro a
  have h1 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0; have := congrArg (fun v ↦ v.ofLp i₀) h0; simp [EuclideanSpace.single] at this
  refine ⟨by dsimp [a]; split_ifs; exacts [h1, neg_ne_zero.mpr h1], fun y hyC ↦ ?_⟩
  have hy_i₀ : |y.ofLp i₀| ≤ 1 := mem_stdCube_iff.mp hyC i₀
  dsimp [a]; split_ifs with hsgn
  · rw [abs_of_nonneg hsgn] at hi₀_gt
    simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    exact (le_abs_self _).trans (hy_i₀.trans hi₀_gt.le)
  · rw [abs_of_neg (not_le.mp hsgn)] at hi₀_gt
    simp only [inner_neg_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    exact (neg_le_abs _).trans (hy_i₀.trans hi₀_gt.le)

private lemma ellipsoidLoop_invariant {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (orc : SeparationOracle K)
    (xStar yStar : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    let S_sub : Set (EuclideanSpace ℝ (Fin n)) :=
      {y ∈ K ∩ stdCube n | ‖y - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2}
    ∀ (m : ℕ) (c : EuclideanSpace ℝ (Fin n))
      (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (best : EuclideanSpace ℝ (Fin n)),
      best ∈ K ∩ stdCube n →
      (‖best - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2 ∨ S_sub ⊆ ellipsoidSet c B) →
      let res := ellipsoidLoop hn orc.query xStar m c B best
      res.1 ∈ K ∩ stdCube n ∧
      res.2 ≤ m ∧
      (‖res.1 - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2 ∨
        ∃ (c_f : EuclideanSpace ℝ (Fin n))
          (B_f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
          S_sub ⊆ ellipsoidSet c_f B_f ∧
          |LinearMap.det B_f.toLinearMap| ≤
            |LinearMap.det B.toLinearMap| * Real.exp (-(m : ℝ) / (2 * ((n : ℝ) + 1)))) := by
  intro S_sub m
  induction m with
  | zero =>
      intro c B best hbest hinv
      simp only [ellipsoidLoop, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      refine ⟨hbest, le_rfl, ?_⟩
      rcases hinv with hdone | hsub
      · exact Or.inl hdone
      · exact Or.inr ⟨c, B, hsub, le_rfl⟩
  | succ m ih =>
      intro c B best hbest hinv
      classical
      dsimp only
      rw [ellipsoidLoop]
      let violCube : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 < |c.ofLp i|
      by_cases hviol : violCube.Nonempty
      · have hviol' : (Finset.univ.filter fun i : Fin n ↦ 1 < |c.ofLp i|).Nonempty := hviol
        simp only [hviol', ↓reduceDIte]
        let i₀ := violCube.min' hviol
        obtain ⟨ha_ne, hcut_all⟩ :=
          cube_viol_cut_spec ((Finset.mem_filter.mp (violCube.min'_mem hviol)).2)
        let a : EuclideanSpace ℝ (Fin n) :=
          if 0 ≤ c.ofLp i₀ then EuclideanSpace.single i₀ 1 else -EuclideanSpace.single i₀ 1
        obtain ⟨hencl, _⟩ := ellipsoidCutStep_spec hn c B a ha_ne
        let step := ellipsoidCutStep hn c B a ha_ne
        have hinv_next : ‖best - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2 ∨
            S_sub ⊆ ellipsoidSet step.1 step.2 :=
          hinv.elim Or.inl fun hsub ↦ Or.inr fun y hyS ↦ hencl ⟨hsub hyS, hcut_all y hyS.1.2⟩
        obtain ⟨hres_mem, hres_cnt, hres_or⟩ := ih step.1 step.2 best hbest hinv_next
        refine ⟨hres_mem, Nat.le_succ_of_le hres_cnt,
          hres_or.imp id fun ⟨cf, Bf, hsub_f, hdet_f⟩ ↦
            ⟨cf, Bf, hsub_f, hdet_f.trans (ellipsoidCutStep_det_mul hn c B a ha_ne m)⟩⟩
      · have hviol' : ¬ (Finset.univ.filter fun i : Fin n ↦ 1 < |c.ofLp i|).Nonempty := hviol
        simp only [hviol', ↓reduceDIte]
        have hc_cube : c ∈ stdCube n := mem_stdCube_iff.mpr fun i ↦ by
          by_contra hgt
          push Not at hgt
          exact hviol ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩
        cases hq : orc.query c with
        | some a =>
            dsimp only
            obtain ⟨ha_ne, hsep⟩ := orc.sep_of_some hq
            simp only [ha_ne, ↓reduceDIte]
            obtain ⟨hencl, _⟩ := ellipsoidCutStep_spec hn c B a ha_ne
            let step := ellipsoidCutStep hn c B a ha_ne
            have hinv_next : ‖best - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2 ∨
                S_sub ⊆ ellipsoidSet step.1 step.2 :=
              hinv.elim Or.inl fun hsub ↦ Or.inr fun y hyS ↦ hencl ⟨hsub hyS, hsep y hyS.1.1⟩
            obtain ⟨hres_mem, hres_cnt, hres_or⟩ := ih step.1 step.2 best hbest hinv_next
            refine ⟨hres_mem, Nat.succ_le_succ hres_cnt,
              hres_or.imp id fun ⟨cf, Bf, hsub_f, hdet_f⟩ ↦
                ⟨cf, Bf, hsub_f, hdet_f.trans (ellipsoidCutStep_det_mul hn c B a ha_ne m)⟩⟩
        | none =>
            dsimp only
            have hcK : c ∈ K := orc.mem_of_none hq
            let best' := if ‖c - xStar‖ ≤ ‖best - xStar‖ then c else best
            have hbest'_mem : best' ∈ K ∩ stdCube n := by
              dsimp [best']; split_ifs; exacts [⟨hcK, hc_cube⟩, hbest]
            have hbest'_le_c : ‖best' - xStar‖ ≤ ‖c - xStar‖ := by
              dsimp [best']; split_ifs with hle; exacts [le_rfl, (not_le.mp hle).le]
            have hbest'_le_b : ‖best' - xStar‖ ≤ ‖best - xStar‖ := by
              dsimp [best']; split_ifs with hle; exacts [hle, le_rfl]
            by_cases hcx : c = xStar
            · have h0 : ‖best' - xStar‖ ≤ 0 := by simpa [hcx] using hbest'_le_c
              have hsq0 : ‖best' - xStar‖ ^ 2 = 0 := by
                rw [norm_le_zero_iff.mp h0, norm_zero, zero_pow two_ne_zero]
              have hres_eq : (if hcx' : c = xStar then (best', 1) else
                  let step := ellipsoidCutStep hn c B (c - xStar) (sub_ne_zero.mpr hcx')
                  let res := ellipsoidLoop hn orc.query xStar m step.1 step.2 best'
                  (res.1, res.2 + 1)) = (best', 1) := by
                dsimp only [best']
                simp only [hcx, ↓reduceDIte]
              rw [hres_eq]
              exact ⟨hbest'_mem, Nat.succ_pos m, Or.inl (by rw [hsq0]; positivity)⟩
            · simp only [hcx, ↓reduceDIte]
              have ha_ne : c - xStar ≠ 0 := sub_ne_zero.mpr hcx
              obtain ⟨hencl, _⟩ := ellipsoidCutStep_spec hn c B (c - xStar) ha_ne
              let step := ellipsoidCutStep hn c B (c - xStar) ha_ne
              have hinv_next : ‖best' - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2 ∨
                  S_sub ⊆ ellipsoidSet step.1 step.2 := by
                by_cases hgood : ‖best' - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2
                · exact Or.inl hgood
                · rcases hinv with hdone | hsub
                  · exfalso
                    have hsq_le : ‖best' - xStar‖ ^ 2 ≤ ‖best - xStar‖ ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) hbest'_le_b 2
                    exact hgood (hsq_le.trans hdone)
                  · refine Or.inr fun y hyS ↦ hencl ⟨hsub hyS, ?_⟩
                    have hy_le_c : ‖y - xStar‖ ^ 2 ≤ ‖c - xStar‖ ^ 2 := by
                      have hbc_sq : ‖best' - xStar‖ ^ 2 ≤ ‖c - xStar‖ ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) hbest'_le_c 2
                      linarith [hyS.2]
                    have hid : ‖y - xStar‖ ^ 2 - ‖c - xStar‖ ^ 2 =
                        ‖y - c‖ ^ 2 + 2 * ⟪c - xStar, y - c⟫ := by
                      have hsplit : y - xStar = (y - c) + (c - xStar) := by abel
                      rw [hsplit, norm_add_sq_real, real_inner_comm (y - c) (c - xStar)]
                      ring
                    have hinner_le : ⟪c - xStar, y - c⟫ ≤ 0 := by
                      nlinarith [sq_nonneg ‖y - c‖]
                    rw [inner_sub_right] at hinner_le
                    linarith
              obtain ⟨hres_mem, hres_cnt, hres_or⟩ := ih step.1 step.2 best' hbest'_mem hinv_next
              refine ⟨hres_mem, Nat.succ_le_succ hres_cnt,
                hres_or.imp id fun ⟨cf, Bf, hsub_f, hdet_f⟩ ↦
                  ⟨cf, Bf, hsub_f, hdet_f.trans
                    (ellipsoidCutStep_det_mul hn c B (c - xStar) ha_ne m)⟩⟩

private lemma sublevel_ball_subset {n : ℕ} (hn_pos : 0 < √(n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K)
    {r : ℝ} (hr1 : r ≤ 1)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K)
    {η R : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hR1 : 1 ≤ R)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hxStar : ‖xStar‖ ≤ R)
    (hyS_mem : yStar ∈ K ∩ stdCube n) :
    let θ : ℝ := η ^ 2 / (8 * (R + √(n : ℝ)) ^ 2)
    closedBall ((1 - θ) • yStar) (θ * r) ⊆
      {y ∈ K ∩ stdCube n | ‖y - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2} := by
  intro θ y hyB
  have hθ_pos : 0 < θ := div_pos (sq_pos_of_pos hη0) (by positivity)
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]; rw [div_lt_one (by positivity)]
    have hη_sq : η ^ 2 < 1 := by nlinarith
    have hR_ge : 1 ≤ (R + √(n : ℝ)) ^ 2 := by nlinarith [hn_pos]
    linarith
  let w₀ : EuclideanSpace ℝ (Fin n) := (1 - θ) • yStar
  have hyS_norm : ‖yStar‖ ≤ √(n : ℝ) := by
    have hy_sq : ‖yStar‖ ^ 2 ≤ (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (yStar.ofLp i), mem_stdCube_iff.mp hyS_mem.2 i]
    exact (Real.sqrt_sq (norm_nonneg yStar)).symm.trans_le (Real.sqrt_le_sqrt hy_sq)
  let z : EuclideanSpace ℝ (Fin n) := θ⁻¹ • (y - w₀)
  have hz_norm : ‖z‖ ≤ r := by
    have hy_dist : ‖y - w₀‖ ≤ θ * r := by simpa [mem_closedBall, dist_eq_norm, w₀] using hyB
    dsimp [z]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hθ_pos, inv_mul_le_iff₀ hθ_pos]
    exact hy_dist
  have hzK : z ∈ K := hball (by simpa [mem_closedBall_zero_iff] using hz_norm)
  have hzC : z ∈ stdCube n := mem_stdCube_iff.mpr fun i ↦ by
    have hle : |z.ofLp i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    exact hle.trans (hz_norm.trans hr1)
  have hy_eq : y = (1 - θ) • yStar + θ • z := by
    dsimp [z, w₀]; rw [smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul, add_sub_cancel]
  have hyK : y ∈ K := by
    rw [hy_eq]; exact hK_conv hyS_mem.1 hzK (by linarith) hθ_pos.le (by ring)
  have hyC : y ∈ stdCube n := by
    rw [hy_eq]; exact convex_stdCube n hyS_mem.2 hzC (by linarith) hθ_pos.le (by ring)
  refine ⟨⟨hyK, hyC⟩, ?_⟩
  have hy_diff : ‖y - yStar‖ ≤ 2 * θ * (R + √(n : ℝ)) := by
    have h1 : y - yStar = θ • (z - yStar) := by rw [hy_eq]; module
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
    have hzy : ‖z - yStar‖ ≤ r + √(n : ℝ) :=
      (norm_sub_le z yStar).trans (add_le_add hz_norm hyS_norm)
    have hrR : r + √(n : ℝ) ≤ 2 * (R + √(n : ℝ)) := by linarith
    nlinarith
  have hyx_norm : ‖yStar - xStar‖ ≤ R + √(n : ℝ) := by
    calc ‖yStar - xStar‖ ≤ ‖yStar‖ + ‖xStar‖ := norm_sub_le _ _
      _ ≤ √(n : ℝ) + R := add_le_add hyS_norm hxStar
      _ = R + √(n : ℝ) := add_comm _ _
  have hsq_exp : ‖y - xStar‖ ^ 2 - ‖yStar - xStar‖ ^ 2 ≤
      ‖y - yStar‖ ^ 2 + 2 * ‖y - yStar‖ * ‖yStar - xStar‖ := by
    have hsp : y - xStar = (y - yStar) + (yStar - xStar) := by abel
    rw [hsp, norm_add_sq_real]
    linarith [real_inner_le_norm (y - yStar) (yStar - xStar)]
  have hθ2 : θ ≤ 1 / 8 := by
    dsimp [θ]; rw [div_le_iff₀ (by positivity)]
    have hη_sq : η ^ 2 ≤ 1 := by nlinarith
    have hR_ge : 1 ≤ (R + √(n : ℝ)) ^ 2 := by nlinarith [hn_pos]
    linarith
  have hprod_eq : 8 * θ * (R + √(n : ℝ)) ^ 2 = η ^ 2 := by
    dsimp [θ]; field_simp [(by positivity : 8 * (R + √(n : ℝ)) ^ 2 ≠ 0)]
  nlinarith [norm_nonneg (y - yStar), norm_nonneg (yStar - xStar)]

private lemma not_closedBall_subset_ellipsoid_of_budget {n : ℕ} (hn2 : 2 ≤ n)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (w₀ cf : EuclideanSpace ℝ (Fin n))
    (Bf : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {T : ℕ} (hT_gt : 2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ) < (T : ℝ))
    (hdet : |LinearMap.det Bf.toLinearMap| ≤
      √(n : ℝ) ^ n * Real.exp (-(T : ℝ) / (2 * ((n : ℝ) + 1)))) :
    ¬ closedBall w₀ ρ ⊆ ellipsoidSet cf Bf := by
  intro hball_Ef
  have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  let μvol : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hunit_pos : 0 < μvol (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measure_closedBall_pos μvol 0 zero_lt_one
  have hunit_lt : μvol (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  have hvol_lo : μvol (closedBall w₀ ρ) =
      ENNReal.ofReal (ρ ^ n) * μvol (closedBall 0 1) := by
    have h := Measure.addHaar_closedBall' μvol w₀ hρ_pos.le
    rwa [finrank_euclideanSpace_fin] at h
  have hvol_hi : μvol (ellipsoidSet cf Bf) =
      ENNReal.ofReal |LinearMap.det Bf.toLinearMap| * μvol (closedBall 0 1) := by
    unfold ellipsoidSet
    rw [measure_vadd, Measure.addHaar_image_linearMap]
  have hvol_le : ENNReal.ofReal (ρ ^ n) * μvol (closedBall 0 1) ≤
      ENNReal.ofReal |LinearMap.det Bf.toLinearMap| * μvol (closedBall 0 1) := by
    rw [← hvol_lo, ← hvol_hi]
    exact measure_mono hball_Ef
  have hofReal_le : ENNReal.ofReal (ρ ^ n) ≤
      ENNReal.ofReal |LinearMap.det Bf.toLinearMap| :=
    (ENNReal.mul_le_mul_iff_left hunit_pos.ne' hunit_lt.ne).mp hvol_le
  have hρ_le_det : ρ ^ n ≤ |LinearMap.det Bf.toLinearMap| := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hofReal_le
    rwa [ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le n),
      ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hexp_lt : √(n : ℝ) ^ n * Real.exp (-(T : ℝ) / (2 * ((n : ℝ) + 1))) < ρ ^ n := by
    have hdiv_lt : -(T : ℝ) / (2 * ((n : ℝ) + 1)) < -(n : ℝ) * Real.log (√(n : ℝ) / ρ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hexp1 := Real.exp_lt_exp.mpr hdiv_lt
    have hexp_eq : √(n : ℝ) ^ n * Real.exp (-(n : ℝ) * Real.log (√(n : ℝ) / ρ)) = ρ ^ n := by
      have hratio_pos : 0 < √(n : ℝ) / ρ := div_pos hn_pos hρ_pos
      have h1 : Real.exp (-(n : ℝ) * Real.log (√(n : ℝ) / ρ)) = ((√(n : ℝ) / ρ) ^ n)⁻¹ := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hratio_pos]
      rw [h1, div_pow, inv_div, mul_div_cancel₀ _ (pow_ne_zero n hn_pos.ne')]
    calc √(n : ℝ) ^ n * Real.exp (-(T : ℝ) / (2 * ((n : ℝ) + 1)))
        < √(n : ℝ) ^ n * Real.exp (-(n : ℝ) * Real.log (√(n : ℝ) / ρ)) :=
          mul_lt_mul_of_pos_left hexp1 (pow_pos hn_pos n)
      _ = ρ ^ n := hexp_eq
  linarith

/-- **Ellipsoid Approximate Nearest-Cube Projection Theorem**:
for any closed convex origin-symmetric body $K \subseteq \mathbb{R}^n$ containing
$\overline{B}(0, r)$ ($0 < r \le 1$), separation oracle `orc` for $K$, target $x^* \in \mathbb{R}^n$
with $\|x^*\|_2 \le R$ ($1 \le R$), and accuracy $0 < \eta < 1$, `ellipsoidNearestCube` returns
$\tilde y \in K \cap [-1, 1]^n$ with $\|\tilde y - \mathrm{nearestCubePoint}\,K\,x^*\|_2 \le \eta$
using at most `ellipsoidQueryBudget n η R r` queries to `orc.query`. -/
theorem ellipsoidNearestCube_spec {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ y ∈ K, -y ∈ K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K)
    (orc : SeparationOracle K)
    {η R : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hR1 : 1 ≤ R)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : ‖xStar‖ ≤ R) :
    ellipsoidNearestCube orc.query η R r xStar ∈ K ∩ stdCube n ∧
      ‖ellipsoidNearestCube orc.query η R r xStar - nearestCubePoint K xStar‖ ≤ η ∧
      ellipsoidQueryCount orc.query η R r xStar ≤ ellipsoidQueryBudget n η R r := by
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := hball (by simp [hr0.le])
  have hKC_ne : (K ∩ stdCube n).Nonempty := ⟨0, h0K, zero_mem_stdCube n⟩
  unfold ellipsoidNearestCube ellipsoidQueryCount ellipsoidNearestCubeRun
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceDIte]
    have hy0 : nearestCubePoint K xStar = 0 := Subsingleton.elim _ _
    exact ⟨⟨h0K, zero_mem_stdCube 0⟩, by rw [hy0]; simp [hη0.le], Nat.zero_le _⟩
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceDIte, ellipsoidQueryBudget, le_rfl, ↓reduceIte]
      let e1 : Fin 1 ≃ Fin 1 := Equiv.ofBijective (fun i ↦ ⟨i.1, by omega⟩)
        ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj hij), fun j ↦ ⟨⟨0, by omega⟩, Fin.ext (by omega)⟩⟩
      have he1_id : ∀ i : Fin 1, e1 i = i := fun _ ↦ Subsingleton.elim _ _
      have he1s_id : ∀ i : Fin 1, e1.symm i = i := fun _ ↦ Subsingleton.elim _ _
      have hto1 : (fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (e1 i))) =
          id := by funext v; ext i; simp [he1_id]
      have hfrom1 : (fun w : EuclideanSpace ℝ (Fin 1) ↦
          WithLp.toLp 2 (fun j ↦ w.ofLp (e1.symm j))) = id := by
        funext w; ext j; simp [he1s_id]
      have hqmap' : (fun q : EuclideanSpace ℝ (Fin 1) ↦
          (orc.query (WithLp.toLp 2 (fun j ↦ q.ofLp (e1.symm j)))).map
            (fun v ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (e1 i)))) = orc.query := by
        funext q
        have h1q : (WithLp.toLp 2 (fun j ↦ q.ofLp (e1.symm j)) : EuclideanSpace ℝ (Fin 1)) = q :=
          congrFun hfrom1 q
        rw [h1q]
        cases orc.query q with
        | none => rfl
        | some v =>
            simp only [Option.map_some, Option.some.injEq]
            exact congrFun hto1 v
      have hxs : (WithLp.toLp 2 (fun i ↦ xStar.ofLp (e1 i)) : EuclideanSpace ℝ (Fin 1)) = xStar :=
        congrFun hto1 xStar
      have hsp := solve1D_spec hK_closed hK_conv hK_sym h0K orc hη0 xStar
      dsimp only at hsp
      have hres_fst : (WithLp.toLp 2 (fun j ↦
          (solve1D (fun q ↦ (orc.query (WithLp.toLp 2 (fun j ↦ q.ofLp (e1.symm j)))).map
            (fun v ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (e1 i)))) η
            (WithLp.toLp 2 (fun i ↦ xStar.ofLp (e1 i)))).1.ofLp (e1.symm j)) :
            EuclideanSpace ℝ (Fin 1)) = (solve1D orc.query η xStar).1 := by
        rw [hqmap', hxs]
        exact congrFun hfrom1 _
      have hres_snd : (solve1D (fun q ↦
          (orc.query (WithLp.toLp 2 (fun j ↦ q.ofLp (e1.symm j)))).map
            (fun v ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (e1 i)))) η
            (WithLp.toLp 2 (fun i ↦ xStar.ofLp (e1 i)))).2 =
          (solve1D orc.query η xStar).2 := by
        rw [hqmap', hxs]
      rw [hres_fst, hres_snd]
      exact hsp
    · simp only [h1, ↓reduceDIte]
      have hn2 : 2 ≤ n := by omega
      have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      let B0 : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := fun z ↦ √(n : ℝ) • z
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun c z ↦ by simp [smul_smul, mul_comm]
          invFun := fun z ↦ (√(n : ℝ))⁻¹ • z
          left_inv := fun z ↦ inv_smul_smul₀ hn_pos.ne' z
          right_inv := fun z ↦ smul_inv_smul₀ hn_pos.ne' z }
      let T := ellipsoidQueryBudget n η R r
      let yStar := nearestCubePoint K xStar
      obtain ⟨hyS_mem, _, hyS_var⟩ := nearestCubePoint_spec hKC_ne hK_closed hK_conv xStar
      let S_sub : Set (EuclideanSpace ℝ (Fin n)) :=
        {y ∈ K ∩ stdCube n | ‖y - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2}
      have hcube_sub_E0 : stdCube n ⊆ ellipsoidSet 0 B0 := fun y hyC ↦ by
        refine ⟨B0 (B0.symm y), ⟨B0.symm y, ?_, rfl⟩, by simp [B0.apply_symm_apply]⟩
        rw [mem_closedBall_zero_iff]
        have hy_sq : ‖y‖ ^ 2 ≤ (n : ℝ) := by
          rw [EuclideanSpace.norm_sq_eq]
          refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (y.ofLp i), mem_stdCube_iff.mp hyC i]
        change ‖(√(n : ℝ))⁻¹ • y‖ ≤ 1
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn_pos, inv_mul_le_iff₀ hn_pos,
          mul_one]
        exact (Real.sqrt_sq (norm_nonneg y)).symm.trans_le (Real.sqrt_le_sqrt hy_sq)
      have hinv0 : ‖(0 : EuclideanSpace ℝ (Fin n)) - xStar‖ ^ 2 ≤ ‖yStar - xStar‖ ^ 2 + η ^ 2 ∨
          S_sub ⊆ ellipsoidSet 0 B0 :=
        Or.inr fun y hyS ↦ hcube_sub_E0 hyS.1.2
      obtain ⟨hres_mem, hres_cnt, hres_or⟩ :=
        ellipsoidLoop_invariant hn2 orc xStar yStar η T 0 B0 0 ⟨h0K, zero_mem_stdCube n⟩ hinv0
      refine ⟨hres_mem, ?_, hres_cnt⟩
      -- Show the second branch of `hres_or` is impossible by Haar volume comparison:
      have hgood_sq : ‖(ellipsoidLoop hn2 orc.query xStar T 0 B0 0).1 - xStar‖ ^ 2 ≤
          ‖yStar - xStar‖ ^ 2 + η ^ 2 := by
        rcases hres_or with hdone | ⟨cf, Bf, hsub_f, hdet_f⟩
        · exact hdone
        · exfalso
          let θ : ℝ := η ^ 2 / (8 * (R + √(n : ℝ)) ^ 2)
          let ρ : ℝ := θ * r
          have hρ_pos : 0 < ρ := mul_pos (div_pos (sq_pos_of_pos hη0) (by positivity)) hr0
          have hball_S := sublevel_ball_subset hn_pos hK_conv hr1 hball hη0 hη1 hR1 hxStar
            hyS_mem
          have hdet_B0 : |LinearMap.det B0.toLinearMap| = √(n : ℝ) ^ n := by
            have hB0_eq : B0.toLinearMap =
                √(n : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := rfl
            rw [hB0_eq, LinearMap.det_smul, LinearMap.det_id, mul_one,
              finrank_euclideanSpace_fin, abs_of_pos (pow_pos hn_pos n)]
          rw [hdet_B0] at hdet_f
          have hT_gt : 2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ) < (T : ℝ) := by
            have hnot1 : ¬ n ≤ 1 := by omega
            have hT_def : T =
                Nat.ceil (2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ)) + 2 := by
              simp [T, ellipsoidQueryBudget, hnot1, ρ, θ]
            rw [hT_def]; push_cast
            linarith [Nat.le_ceil (2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ))]
          exact not_closedBall_subset_ellipsoid_of_budget hn2 hρ_pos ((1 - θ) • yStar) cf Bf
            hT_gt hdet_f (hball_S.trans hsub_f)
      -- Deduce `‖ỹ - yStar‖ ≤ η` from strong convexity + variational inequality `hyS_var`:
      let yT := (ellipsoidLoop hn2 orc.query xStar T 0 B0 0).1
      have hvar_yT : ⟪xStar - yStar, yT - yStar⟫ ≤ 0 := hyS_var yT hres_mem
      have hstrong : ‖yT - yStar‖ ^ 2 ≤ ‖yT - xStar‖ ^ 2 - ‖yStar - xStar‖ ^ 2 := by
        have hsp : yT - xStar = (yT - yStar) - (xStar - yStar) := by abel
        have hsq_sub : ‖yT - xStar‖ ^ 2 =
            ‖yT - yStar‖ ^ 2 - 2 * ⟪yT - yStar, xStar - yStar⟫ + ‖xStar - yStar‖ ^ 2 := by
          rw [hsp, norm_sub_sq_real]
        rw [norm_sub_rev xStar yStar, real_inner_comm (xStar - yStar) (yT - yStar)] at hsq_sub
        linarith
      have hsq_η : ‖yT - yStar‖ ^ 2 ≤ η ^ 2 := by linarith
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq_η).trans_eq (Real.sqrt_sq hη0.le))

end EllipsoidAlgorithm

end ProbabilityTheory

end
