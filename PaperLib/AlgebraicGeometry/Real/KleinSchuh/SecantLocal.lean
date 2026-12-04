/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.PolarFrame
public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.OneFormTools
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Local Algebra and Real-Analytic Expansions for the Secant 1-Form

This module develops the local algebraic and analytic tools used to construct the continuous
secant 1-form on the normalization $\widetilde{C}$ of a nodal real plane curve $C$ and
compute its local indices (all results proved under standard Lean axioms):

* Coordinate lifts into a `GenericSecantFrame` (`secantLift`, `GenericSecantFrame.F₂C`,
  `secantLift_props`).
* Hermitian norm squared `normSq3`, inner product `inner3`, Lagrange's identity `normSq3_lagrange`,
  and the strict two-sided acnode quadratic bound `normSq3_acnode_bounds`.
* The scale-invariant acnode damping factor `acnodeDamping` and its exact quadratic factorization
  `acnodeDamping_factor_at_node` at isolated real nodes.
* The coordinate-free stripped non-real secant ratio `secantRatio` (`secantRatio_smul_change`) and
  its complex-scale-covariant real-point limit `secantRealRatio` (`secantRealRatio_of_real_jet`),
  together with their pairings `secantRaw` (`secantRaw_smul_change`) and `secantRealVal`
  (`secantRealVal_of_real_jet`) against an arbitrary `ℂ`-linear functional `ℓ`.
* Uniform power-series telescoping identities (`analytic_conj_sub_factor`,
  `real_analytic_secantRatio_expansion`, and `real_analytic_secantRaw_expansion`) yielding
  simultaneous continuity, real-point matching, and real Fréchet differentiability at simple real
  inflection points (`flexLinearMap_det`).
-/

public section

open scoped Topology ComplexConjugate Matrix LinearAlgebra.Projectivization
open Filter Metric Set MvPolynomial Nat

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Coordinate lift in a `GenericSecantFrame` -/

/-- Complexified change-of-coordinates matrix associated to a `GenericSecantFrame`. -/
noncomputable def GenericSecantFrame.QC {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) : Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) Q.M

theorem GenericSecantFrame.QC_val {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) : Q.QC.1 = Q.M.1.map (algebraMap ℝ ℂ) := by rfl

/-- Complexified polynomial `F₂C = map ofReal Q.F₂` in the secant frame `Q`. -/
noncomputable def GenericSecantFrame.F₂C {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) Q.F₂

theorem GenericSecantFrame.F₂C_eq {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) : Q.F₂C = transformPoly Q.QC.1 C.FC := by
  simp only [GenericSecantFrame.F₂C, GenericSecantFrame.QC, Q.hF₂_eq, NodalPlaneCurve.FC_eq,
    map_transformPoly]
  rfl

theorem GenericSecantFrame.F₂C_isHomogeneous {C : NodalPlaneCurve}
    {S : Set (ℙ ℂ (Fin 3 → ℂ))} (Q : GenericSecantFrame C S) :
    Q.F₂C.IsHomogeneous C.d := by
  rw [Q.F₂C_eq]; exact transformPoly_isHomogeneous Q.QC.1 C.hFC

/-- Transform a local curve lift `γ` into the coordinates of a `GenericSecantFrame`. -/
noncomputable def secantLift {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (γ : ℂ → Fin 3 → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  Q.QC⁻¹.1.mulVec (γ z)

theorem secantLift_apply {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (γ : ℂ → Fin 3 → ℂ) (z : ℂ) :
    secantLift Q γ z = Q.QC⁻¹.1.mulVec (γ z) := by rfl

theorem secantLift_conj {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (γ : ℂ → Fin 3 → ℂ) (z : ℂ) :
    (fun k ↦ conj (secantLift Q γ z k)) = secantLift Q (fun t j ↦ conj (γ t j)) z := by
  have hinv_real : Q.QC⁻¹.1 = Q.M⁻¹.1.map (algebraMap ℝ ℂ) := by
    have hmul : Q.M⁻¹.1.map (algebraMap ℝ ℂ) * Q.QC.1 = 1 := by
      change Q.M⁻¹.1.map (algebraMap ℝ ℂ) * Q.M.1.map (algebraMap ℝ ℂ) = 1
      rw [← Matrix.map_mul, show Q.M⁻¹.1 * Q.M.1 = 1 from Q.M.inv_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 := congrArg (fun X ↦ X * Q.QC⁻¹.1) hmul
    simp only [Matrix.mul_assoc, show Q.QC.1 * Q.QC⁻¹.1 = 1 from Q.QC.mul_inv,
      Matrix.mul_one, Matrix.one_mul] at h1
    exact h1.symm
  ext k
  simp only [secantLift, hinv_real, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.map_apply, map_add, map_mul]
  have hc : ∀ r : ℝ, conj ((algebraMap ℝ ℂ) r) = (algebraMap ℝ ℂ) r := fun r ↦
    Complex.conj_ofReal r
  simp only [hc]

theorem secantLift_mulVec_QC {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) (γ : ℂ → Fin 3 → ℂ) (z : ℂ) :
    Q.QC.1.mulVec (secantLift Q γ z) = γ z := by
  simp only [secantLift, Matrix.mulVec_mulVec, show Q.QC.1 * Q.QC⁻¹.1 = 1 from Q.QC.mul_inv,
    Matrix.one_mulVec]

theorem secantLift_analyticAt {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {γ : ℂ → Fin 3 → ℂ} {z₀ : ℂ}
    (hγ : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) z₀) :
    ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ secantLift Q γ z k) z₀ := fun k ↦ by
  have hrow : (fun z ↦ secantLift Q γ z k) =
      fun z ↦ ∑ j : Fin 3, Q.QC⁻¹.1 k j * γ z j := by
    ext z; simp [secantLift, Matrix.mulVec, dotProduct]
  rw [hrow]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (hγ j)

theorem secantLift_deriv_eq {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {γ : ℂ → Fin 3 → ℂ} {z₀ : ℂ}
    (hγ : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) z₀) :
    deriv (secantLift Q γ) z₀ = Q.QC⁻¹.1.mulVec (deriv γ z₀) := by
  have hw_an := secantLift_analyticAt Q hγ
  ext k
  rw [deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt)]
  have hrow : (fun z ↦ secantLift Q γ z k) =
      fun z ↦ ∑ j : Fin 3, Q.QC⁻¹.1 k j * γ z j := by
    ext z; simp [secantLift, Matrix.mulVec, dotProduct]
  rw [hrow]
  have hsum : HasDerivAt (fun z ↦ ∑ j : Fin 3, Q.QC⁻¹.1 k j * γ z j)
      (∑ j : Fin 3, Q.QC⁻¹.1 k j * deriv (fun z ↦ γ z j) z₀) z₀ :=
    HasDerivAt.fun_sum fun j _ ↦ ((hγ j).differentiableAt.hasDerivAt).const_mul (Q.QC⁻¹.1 k j)
  rw [hsum.deriv]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [deriv_pi_apply (fun i ↦ (hγ i).differentiableAt) j]

theorem secantLift_deriv2_eq {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {γ : ℂ → Fin 3 → ℂ} {z₀ : ℂ}
    (hγ : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ z k) z₀) :
    deriv (deriv (secantLift Q γ)) z₀ = Q.QC⁻¹.1.mulVec (deriv (deriv γ) z₀) := by
  have hγ_all : ∀ᶠ z in 𝓝 z₀, ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ γ u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hγ k).eventually_analyticAt
  have hdγ_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv γ z k) z₀ := fun k ↦
    ((hγ k).deriv).congr (hγ_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hev : deriv (secantLift Q γ) =ᶠ[𝓝 z₀] secantLift Q (deriv γ) :=
    hγ_all.mono fun z hz ↦ secantLift_deriv_eq Q hz
  rw [hev.deriv_eq, secantLift_deriv_eq Q hdγ_an]

theorem secantLift_props {C : NodalPlaneCurve} {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (Q : GenericSecantFrame C S) {y : C.Normalization} (L : C.LocalImmersion y) :
    (∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ secantLift Q L.γ z k) 0) ∧
    secantLift Q L.γ 0 ≠ 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), eval (secantLift Q L.γ z) Q.F₂C = 0) ∧
    LinearIndependent ℂ ![secantLift Q L.γ 0, deriv (secantLift Q L.γ) 0] := by
  have hw_an := secantLift_analyticAt Q L.hγ_anal
  have hw0_ne : secantLift Q L.γ 0 ≠ 0 := fun h0 ↦ L.hγ0_ne (by
    have h1 := congrArg Q.QC.1.mulVec h0
    rwa [secantLift_mulVec_QC, Matrix.mulVec_zero] at h1)
  have hF₂_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (secantLift Q L.γ z) Q.F₂C = 0 := by
    filter_upwards [L.hγ_ev] with z ⟨_, hne, hres⟩
    have hmem : Projectivization.mk ℂ (L.γ z) hne ∈ C.complexCurveSet :=
      hres ▸ C.resolve_mem_complexCurveSet (L.φ.1.symm z)
    rw [Q.F₂C_eq, eval_transformPoly, secantLift_mulVec_QC]
    exact (C.mem_complexCurveSet_mk (L.γ z) hne).mp hmem
  have hli : LinearIndependent ℂ ![secantLift Q L.γ 0, deriv (secantLift Q L.γ) 0] := by
    rw [secantLift_deriv_eq Q L.hγ_anal]
    have hli0 := L.hγ_li
    rw [Fintype.linearIndependent_iff] at hli0 ⊢
    intro g hg
    have hg' : ∑ i : Fin 2, g i • (![L.γ 0, deriv L.γ 0] i) = 0 := by
      have h1 := congrArg Q.QC.1.mulVec hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at h1 ⊢
      have hm1 : Q.QC.1.mulVec (secantLift Q L.γ 0) = L.γ 0 := secantLift_mulVec_QC Q L.γ 0
      have hm2 : Q.QC.1.mulVec (Q.QC⁻¹.1.mulVec (deriv L.γ 0)) = deriv L.γ 0 := by
        rw [Matrix.mulVec_mulVec, show Q.QC.1 * Q.QC⁻¹.1 = 1 from Q.QC.mul_inv,
          Matrix.one_mulVec]
      rwa [hm1, hm2] at h1
    exact hli0 g hg'
  exact ⟨hw_an, hw0_ne, hF₂_ev, hli⟩

/-! ### Hermitian norm squared, inner product, and acnode quadratic bounds -/

/-- Standard squared Hermitian norm on `ℂ³`. -/
noncomputable def normSq3 (a : Fin 3 → ℂ) : ℝ :=
  ∑ k : Fin 3, ‖a k‖ ^ 2

theorem normSq3_eq_sum (a : Fin 3 → ℂ) : normSq3 a = ∑ k : Fin 3, ‖a k‖ ^ 2 := by rfl

/-- Standard Hermitian inner product on `ℂ³` (conjugate-linear in the first argument). -/
def inner3 (p q : Fin 3 → ℂ) : ℂ :=
  ∑ k : Fin 3, conj (p k) * q k

theorem normSq3_nonneg (a : Fin 3 → ℂ) : 0 ≤ normSq3 a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem normSq3_eq_zero {a : Fin 3 → ℂ} : normSq3 a = 0 ↔ a = 0 := by
  simp only [normSq3, Fin.sum_univ_three]
  constructor
  · intro h
    ext k
    have h0 : 0 ≤ ‖a 0‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖a 1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖a 2‖ ^ 2 := sq_nonneg _
    fin_cases k
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by change ‖a 0‖ ^ 2 = 0; linarith))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by change ‖a 1‖ ^ 2 = 0; linarith))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by change ‖a 2‖ ^ 2 = 0; linarith))
  · rintro rfl; simp

theorem normSq3_pos {a : Fin 3 → ℂ} (ha : a ≠ 0) : 0 < normSq3 a :=
  lt_of_le_of_ne (normSq3_nonneg a) (Ne.symm (mt normSq3_eq_zero.mp ha))

@[simp]
theorem normSq3_smul (c : ℂ) (a : Fin 3 → ℂ) :
    normSq3 (c • a) = ‖c‖ ^ 2 * normSq3 a := by
  simp only [normSq3, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem normSq3_conj (a : Fin 3 → ℂ) : normSq3 (fun k ↦ conj (a k)) = normSq3 a := by
  simp only [normSq3, Complex.norm_conj]

theorem continuousAt_normSq3 {f : ℂ → Fin 3 → ℂ} {z₀ : ℂ}
    (hf : ∀ k : Fin 3, ContinuousAt (fun z ↦ f z k) z₀) :
    ContinuousAt (fun z ↦ normSq3 (f z)) z₀ := by
  have heq : (fun z ↦ normSq3 (f z)) =
      fun z ↦ (‖f z 0‖ ^ 2 + ‖f z 1‖ ^ 2) + ‖f z 2‖ ^ 2 := by
    ext z; simp [normSq3, Fin.sum_univ_three]
  rw [heq]
  exact (((hf 0).norm.pow 2).add ((hf 1).norm.pow 2)).add ((hf 2).norm.pow 2)

theorem normSq3_ofReal_eq_sum_sq (a : Fin 3 → ℝ) :
    (normSq3 (Complex.ofRealHom ∘ a) : ℂ) = ∑ k : Fin 3, ((a k : ℂ) ^ 2) := by
  simp only [normSq3, Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow]

/-- Complex Lagrange identity: `‖p‖² ‖q‖² - |⟨p, q⟩|² = ‖p × q‖²`. -/
theorem normSq3_lagrange (p q : Fin 3 → ℂ) :
    normSq3 p * normSq3 q - ‖inner3 p q‖ ^ 2 = normSq3 (wedge3 p q) := by
  have hc : ((normSq3 p * normSq3 q - ‖inner3 p q‖ ^ 2 : ℝ) : ℂ) =
      ((normSq3 (wedge3 p q) : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [normSq3, inner3, wedge3_eq, Fin.sum_univ_three, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_add, hnorm, map_add, map_sub, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact Complex.ofReal_injective hc

/-- Exact Hermitian expansion of `‖z̄ • p - z • q‖²`. -/
theorem normSq3_conj_smul_sub_smul (z : ℂ) (p q : Fin 3 → ℂ) :
    normSq3 (conj z • p - z • q) =
      ‖z‖ ^ 2 * (normSq3 p + normSq3 q) - 2 * (z ^ 2 * inner3 p q).re := by
  have hcoord : ∀ k : Fin 3,
      ‖conj z * p k - z * q k‖ ^ 2 =
        ‖z‖ ^ 2 * (‖p k‖ ^ 2 + ‖q k‖ ^ 2) -
          2 * (z ^ 2 * (conj (p k) * q k)).re := fun k ↦ by
    have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = (w * conj w).re := fun w ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hmul : (conj z * p k - z * q k) * conj (conj z * p k - z * q k) =
        ((‖z‖ ^ 2 * (‖p k‖ ^ 2 + ‖q k‖ ^ 2) : ℝ) : ℂ) -
          (z ^ 2 * (conj (p k) * q k) + conj (z ^ 2 * (conj (p k) * q k))) := by
      have hn : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := fun w ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, hn, map_sub, map_mul, map_pow,
        Complex.conj_conj]
      ring
    rw [hnorm, hmul, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.conj_re]
    ring
  simp only [normSq3, inner3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcoord,
    Finset.sum_sub_distrib, Finset.mul_sum, Complex.re_sum]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

/-- Two-sided strict quadratic bound at an isolated real node (acnode): if `a` is real and
`![a, b, conj ∘ b]` is `ℂ`-linearly independent, then `‖z̄ (a × b̄) - z (a × b)‖²` is
comparable to `‖z‖²`. -/
theorem normSq3_acnode_bounds {a b : Fin 3 → ℂ} (ha_real : ∀ k, conj (a k) = a k)
    (hli : LinearIndependent ℂ ![a, b, fun k ↦ conj (b k)]) :
    ∃ m₀ M₀ : ℝ, 0 < m₀ ∧ m₀ ≤ M₀ ∧ ∀ z : ℂ,
      m₀ * ‖z‖ ^ 2 ≤
        normSq3 (conj z • wedge3 a (fun k ↦ conj (b k)) - z • wedge3 a b) ∧
      normSq3 (conj z • wedge3 a (fun k ↦ conj (b k)) - z • wedge3 a b) ≤
        M₀ * ‖z‖ ^ 2 := by
  let p : Fin 3 → ℂ := wedge3 a (fun k ↦ conj (b k))
  let q : Fin 3 → ℂ := wedge3 a b
  have hq_conj : q = fun k ↦ conj (p k) := by
    ext k; fin_cases k
    · change wedge3 a b 0 = conj (wedge3 a (fun k ↦ conj (b k)) 0)
      simp [wedge3_eq, ha_real 1, ha_real 2]
    · change wedge3 a b 1 = conj (wedge3 a (fun k ↦ conj (b k)) 1)
      simp [wedge3_eq, ha_real 0, ha_real 2]
    · change wedge3 a b 2 = conj (wedge3 a (fun k ↦ conj (b k)) 2)
      simp [wedge3_eq, ha_real 0, ha_real 1]
  have hpq_norm : normSq3 q = normSq3 p := by rw [hq_conj, normSq3_conj]
  have hli_pq : LinearIndependent ℂ ![p, q] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hw : wedge3 a (g 0 • (fun k ↦ conj (b k)) + g 1 • b) = 0 := by
      rw [wedge3_add_right, wedge3_smul_right, wedge3_smul_right]
      simpa [Fin.sum_univ_two, p, q] using hg
    have ha_ne : a ≠ 0 := by
      intro h0
      have hdep := (Fintype.linearIndependent_iff.mp hli) ![1, 0, 0]
        (by simp [Fin.sum_univ_three, h0])
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hdep 0)
    have hnot : ¬ LinearIndependent ℂ ![a, g 0 • (fun k ↦ conj (b k)) + g 1 • b] := by
      rw [← wedge3_ne_zero_iff_linearIndependent]; exact not_not.mpr hw
    have hmem : ∃ α : ℂ, g 0 • (fun k ↦ conj (b k)) + g 1 • b = α • a := by
      by_contra hno
      apply hnot
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      by_cases hc1 : c 1 = 0
      · rw [hc1, zero_smul, add_zero] at hc
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right ha_ne
        intro i; fin_cases i <;> assumption
      · exfalso; apply hno; refine ⟨-(c 0 / c 1), ?_⟩
        ext k
        have hk := congr_fun hc k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        field_simp [hc1]
        linear_combination hk
    obtain ⟨α, hα⟩ := hmem
    have hdep := (Fintype.linearIndependent_iff.mp hli) ![-α, g 1, g 0] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ext k
      have hk := congr_fun hα k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      linear_combination hk)
    intro i; fin_cases i
    · exact hdep 2
    · exact hdep 1
  have hlag := normSq3_lagrange p q
  rw [hpq_norm] at hlag
  have hwpq_pos : 0 < normSq3 (wedge3 p q) :=
    normSq3_pos ((wedge3_ne_zero_iff_linearIndependent p q).mpr hli_pq)
  have hdiff_pos : 0 < normSq3 p - ‖inner3 p q‖ := by
    have hsq_pos : 0 < normSq3 p ^ 2 - ‖inner3 p q‖ ^ 2 := by nlinarith
    have hp_nn : 0 ≤ normSq3 p := normSq3_nonneg p
    have hsum_pos : 0 < normSq3 p + ‖inner3 p q‖ := by
      nlinarith [norm_nonneg (inner3 p q)]
    nlinarith
  refine ⟨2 * (normSq3 p - ‖inner3 p q‖), 2 * (normSq3 p + ‖inner3 p q‖), by linarith,
    by linarith [norm_nonneg (inner3 p q)], fun z ↦ ?_⟩
  rw [normSq3_conj_smul_sub_smul, hpq_norm]
  have hre : |(z ^ 2 * inner3 p q).re| ≤ ‖z‖ ^ 2 * ‖inner3 p q‖ := by
    calc |(z ^ 2 * inner3 p q).re|
        ≤ ‖z ^ 2 * inner3 p q‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ ^ 2 * ‖inner3 p q‖ := by rw [norm_mul, norm_pow]
  have h1 := (abs_le.mp hre).1
  have h2 := (abs_le.mp hre).2
  constructor <;> nlinarith

/-! ### Acnode damping factor -/

/-- Scale-invariant smooth damping factor vanishing quadratically at the isolated real nodes
represented by `pts`. -/
noncomputable def acnodeDamping (pts : Finset (Fin 3 → ℝ)) (w : Fin 3 → ℂ) : ℝ :=
  ∏ v ∈ pts,
    normSq3 (wedge3 w (Complex.ofRealHom ∘ v)) /
      (normSq3 w * normSq3 (Complex.ofRealHom ∘ v))

theorem acnodeDamping_nonneg (pts : Finset (Fin 3 → ℝ)) (w : Fin 3 → ℂ) :
    0 ≤ acnodeDamping pts w :=
  Finset.prod_nonneg fun _ _ ↦
    div_nonneg (normSq3_nonneg _) (mul_nonneg (normSq3_nonneg _) (normSq3_nonneg _))

theorem acnodeDamping_smul (pts : Finset (Fin 3 → ℝ)) {c : ℂ} (hc : c ≠ 0)
    (w : Fin 3 → ℂ) : acnodeDamping pts (c • w) = acnodeDamping pts w := by
  unfold acnodeDamping
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [wedge3_smul_left, normSq3_smul, normSq3_smul]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [mul_assoc, mul_div_mul_left _ _ hc2]

theorem acnodeDamping_eq_zero_iff {pts : Finset (Fin 3 → ℝ)} (hpts : ∀ v ∈ pts, v ≠ 0)
    {w : Fin 3 → ℂ} (hw : w ≠ 0) :
    acnodeDamping pts w = 0 ↔
      ∃ v ∈ pts, ∃ c : ℂ, w = c • (Complex.ofRealHom ∘ v) := by
  unfold acnodeDamping
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hdiv⟩
    have hvC : Complex.ofRealHom ∘ v ≠ 0 := fun h0 ↦ hpts v hv (funext fun k ↦ by
      simpa using congr_fun h0 k)
    have hden_ne : normSq3 w * normSq3 (Complex.ofRealHom ∘ v) ≠ 0 :=
      mul_ne_zero (normSq3_pos hw).ne' (normSq3_pos hvC).ne'
    have hnum0 : wedge3 w (Complex.ofRealHom ∘ v) = 0 :=
      normSq3_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hden_ne)
    have hdep : ¬ LinearIndependent ℂ ![w, Complex.ofRealHom ∘ v] := by
      rw [← wedge3_ne_zero_iff_linearIndependent]; exact not_not.mpr hnum0
    by_contra hno
    push Not at hno
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    by_cases hg0 : g 0 = 0
    · rw [hg0, zero_smul, zero_add] at hg
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hvC
      intro i; fin_cases i <;> assumption
    · exfalso; refine hno v hv (-(g 1 / g 0)) ?_
      ext k
      have hk := congr_fun hg k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      field_simp [hg0]; linear_combination hk
  · rintro ⟨v, hv, c, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [wedge3_smul_left, wedge3_self, smul_zero, normSq3_eq_zero.mpr rfl, zero_div]

theorem acnodeDamping_pos {pts : Finset (Fin 3 → ℝ)} (hpts : ∀ v ∈ pts, v ≠ 0)
    {w : Fin 3 → ℂ} (hw : w ≠ 0)
    (hnot : ∀ v ∈ pts, ∀ c : ℂ, w ≠ c • (Complex.ofRealHom ∘ v)) :
    0 < acnodeDamping pts w := by
  refine lt_of_le_of_ne (acnodeDamping_nonneg pts w) (Ne.symm ?_)
  intro h0
  obtain ⟨v, hv, c, hc⟩ := (acnodeDamping_eq_zero_iff hpts hw).mp h0
  exact hnot v hv c hc

private theorem continuousAt_wedge3 {f g : ℂ → Fin 3 → ℂ} {z₀ : ℂ}
    (hf : ∀ k : Fin 3, ContinuousAt (fun z ↦ f z k) z₀)
    (hg : ∀ k : Fin 3, ContinuousAt (fun z ↦ g z k) z₀) :
    ∀ k : Fin 3, ContinuousAt (fun z ↦ wedge3 (f z) (g z) k) z₀ := fun k ↦ by
  have heq : (fun z ↦ wedge3 (f z) (g z) k) = fun z ↦ match k with
      | 0 => f z 1 * g z 2 - f z 2 * g z 1
      | 1 => f z 2 * g z 0 - f z 0 * g z 2
      | 2 => f z 0 * g z 1 - f z 1 * g z 0 := by
    ext z; fin_cases k <;> simp [wedge3_eq]
  rw [heq]
  fin_cases k
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

theorem continuousAt_acnodeDamping (pts : Finset (Fin 3 → ℝ)) (hpts : ∀ v ∈ pts, v ≠ 0)
    {w : ℂ → Fin 3 → ℂ} {z₀ : ℂ}
    (hw_cont : ∀ k : Fin 3, ContinuousAt (fun z ↦ w z k) z₀) (hw0 : w z₀ ≠ 0) :
    ContinuousAt (fun z ↦ acnodeDamping pts (w z)) z₀ := by
  unfold acnodeDamping
  refine tendsto_finsetProd pts fun v hv ↦ ?_
  have hvC : Complex.ofRealHom ∘ v ≠ 0 := fun h0 ↦ hpts v hv (funext fun k ↦ by
    simpa using congr_fun h0 k)
  have hwedge_cont :
      ∀ k : Fin 3, ContinuousAt (fun z ↦ wedge3 (w z) (Complex.ofRealHom ∘ v) k) z₀ :=
    continuousAt_wedge3 hw_cont (fun _ ↦ continuousAt_const)
  exact (continuousAt_normSq3 hwedge_cont).div
    ((continuousAt_normSq3 hw_cont).mul continuousAt_const)
    (mul_ne_zero (normSq3_pos hw0).ne' (normSq3_pos hvC).ne')

/-- At a branch centered at an isolated real node `v₀ ∈ pts`, `acnodeDamping pts (w z)` factors
exactly as `‖z‖² * G z` with `G` continuous at `0` and `G 0 > 0`. -/
theorem acnodeDamping_factor_at_node
    {pts : Finset (Fin 3 → ℝ)} (hpts : ∀ v ∈ pts, v ≠ 0)
    {v₀ : Fin 3 → ℝ} (hv₀ : v₀ ∈ pts)
    (hdist : ∀ v ∈ pts, v ≠ v₀ → ∀ c : ℂ,
      (Complex.ofRealHom ∘ v₀ : Fin 3 → ℂ) ≠ c • (Complex.ofRealHom ∘ v))
    {w : ℂ → Fin 3 → ℂ} (hw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0)
    {lam : ℂ} (hlam : lam ≠ 0) (hw0 : w 0 = lam • (Complex.ofRealHom ∘ v₀))
    (hli : LinearIndependent ℂ ![w 0, deriv w 0]) :
    ∃ G : ℂ → ℝ, ContinuousAt G 0 ∧ 0 < G 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), acnodeDamping pts (w z) = ‖z‖ ^ 2 * G z := by
  classical
  have hsub : ∀ k : Fin 3, ∃ qk : ℂ → ℂ, ContinuousAt qk 0 ∧ qk 0 = deriv w 0 k ∧
      ∀ z : ℂ, w z k - w 0 k = z * qk z := fun k ↦ by
    let qk : ℂ → ℂ := dslope (fun z ↦ w z k) 0
    have hdiff : DifferentiableAt ℂ (fun z ↦ w z k) 0 := (hw_an k).differentiableAt
    have hcont : ContinuousAt qk 0 :=
      (continuousAt_dslope_same (f := fun z ↦ w z k) (a := (0 : ℂ))).mpr hdiff
    refine ⟨qk, hcont, ?_, fun z ↦ ?_⟩
    · simp only [qk, dslope_same, deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) k]
    · simpa [qk, smul_eq_mul] using (sub_smul_dslope (fun z ↦ w z k) 0 z).symm
  choose q hq_cont hq0 hq_eq using hsub
  let qv : ℂ → Fin 3 → ℂ := fun z k ↦ q k z
  have hv₀C : Complex.ofRealHom ∘ v₀ ≠ 0 := fun h0 ↦ hpts v₀ hv₀ (funext fun k ↦ by
    simpa using congr_fun h0 k)
  have hw0_ne : w 0 ≠ 0 := hw0.symm ▸ smul_ne_zero hlam hv₀C
  let G : ℂ → ℝ := fun z ↦
    (normSq3 (wedge3 (qv z) (Complex.ofRealHom ∘ v₀)) /
      (normSq3 (w z) * normSq3 (Complex.ofRealHom ∘ v₀))) *
      acnodeDamping (pts.erase v₀) (w z)
  have hqv0 : qv 0 = deriv w 0 := funext hq0
  have hwedge_cont : ∀ k : Fin 3,
      ContinuousAt (fun z ↦ wedge3 (qv z) (Complex.ofRealHom ∘ v₀) k) 0 :=
    continuousAt_wedge3 (fun k ↦ hq_cont k) fun _ ↦ continuousAt_const
  have hG_cont : ContinuousAt G 0 := by
    refine ContinuousAt.mul ?_ ?_
    · exact (continuousAt_normSq3 hwedge_cont).div
        ((continuousAt_normSq3 fun k ↦ (hw_an k).continuousAt).mul continuousAt_const)
        (mul_ne_zero (normSq3_pos hw0_ne).ne' (normSq3_pos hv₀C).ne')
    · exact continuousAt_acnodeDamping (pts.erase v₀)
        (fun v hv ↦ hpts v (Finset.mem_of_mem_erase hv))
        (fun k ↦ (hw_an k).continuousAt) hw0_ne
  have hG0_pos : 0 < G 0 := by
    refine mul_pos ?_ ?_
    · refine div_pos (normSq3_pos ?_) (mul_pos (normSq3_pos hw0_ne) (normSq3_pos hv₀C))
      rw [hqv0]
      intro h0
      have h0' : wedge3 (w 0) (deriv w 0) = 0 := by
        rw [hw0, wedge3_smul_left, wedge3_swap, h0, neg_zero, smul_zero]
      exact (wedge3_ne_zero_iff_linearIndependent _ _).mpr hli h0'
    · refine acnodeDamping_pos (fun v hv ↦ hpts v (Finset.mem_of_mem_erase hv)) hw0_ne ?_
      intro v hv c hc
      rw [hw0] at hc
      have hc' : (Complex.ofRealHom ∘ v₀ : Fin 3 → ℂ) =
          (lam⁻¹ * c) • (Complex.ofRealHom ∘ v) := by
        rw [mul_smul, ← hc, inv_smul_smul₀ hlam]
      exact hdist v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv) (lam⁻¹ * c) hc'
  refine ⟨G, hG_cont, hG0_pos, Filter.Eventually.of_forall fun z ↦ ?_⟩
  have hwz_eq : w z = w 0 + z • qv z := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qv]
    linear_combination hq_eq k z
  have hwedge_eq : wedge3 (w z) (Complex.ofRealHom ∘ v₀) =
      z • wedge3 (qv z) (Complex.ofRealHom ∘ v₀) := by
    rw [hwz_eq, wedge3_add_left, hw0, wedge3_smul_left, wedge3_self, smul_zero, zero_add,
      wedge3_smul_left]
  unfold acnodeDamping
  rw [← Finset.mul_prod_erase pts _ hv₀, hwedge_eq, normSq3_smul, mul_div_assoc, mul_assoc]
  rfl

/-! ### Coordinate-free secant ratios and linear-functional pairings -/

/-- Coordinate-free non-real secant ratio in vectors `w, w'`. -/
noncomputable def secantRatio (w w' : Fin 3 → ℂ) : ℂ :=
  (1 / (2 * Complex.I)) * det3C w (fun k ↦ conj (w k)) w' /
    ((normSq3 (wedge3 w (fun k ↦ conj (w k))) / 4 : ℝ) : ℂ)

/-- Coordinate-free real-point limit of `secantRatio`. -/
noncomputable def secantRealRatio (w w' w'' : Fin 3 → ℂ) : ℂ :=
  -Complex.I * det3C w w' w'' * (∑ k : Fin 3, (w k) ^ 2) /
    ((normSq3 w : ℂ) * ∑ k : Fin 3, (wedge3 w w' k) ^ 2)

theorem secantRatio_eq (w w' : Fin 3 → ℂ) :
    secantRatio w w' = (1 / (2 * Complex.I)) * det3C w (fun k ↦ conj (w k)) w' /
      ((normSq3 (wedge3 w (fun k ↦ conj (w k))) / 4 : ℝ) : ℂ) := by rfl

theorem secantRealRatio_eq (w w' w'' : Fin 3 → ℂ) :
    secantRealRatio w w' w'' =
      -Complex.I * det3C w w' w'' * (∑ k : Fin 3, (w k) ^ 2) /
        ((normSq3 w : ℂ) * ∑ k : Fin 3, (wedge3 w w' k) ^ 2) := by rfl

theorem det3C_smul_change (c c' α : ℂ) (a b d : Fin 3 → ℂ) :
    det3C (c • a) (conj c • b) (c' • a + (c * α) • d) =
      (c * conj c * (c * α)) * det3C a b d := by
  simp only [det3C_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Projective scaling and tangent reparametrization law for `secantRatio`. -/
theorem secantRatio_smul_change {c α : ℂ} (hc : c ≠ 0) (c' : ℂ) (w w' : Fin 3 → ℂ) :
    secantRatio (c • w) (c' • w + (c * α) • w') = (α / conj c) * secantRatio w w' := by
  unfold secantRatio
  have hconj : (fun k ↦ conj ((c • w) k)) = conj c • (fun k ↦ conj (w k)) := by
    ext k; simp
  rw [hconj, det3C_smul_change, wedge3_smul_left, wedge3_smul_right, smul_smul, normSq3_smul]
  have hnorm4 : ((‖c * conj c‖ ^ 2 : ℝ) : ℂ) = c * conj c * (c * conj c) := by
    rw [Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.ofReal_pow, ← Complex.mul_conj]
    ring
  have hcc_ne : conj c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
  have hc4 : (c * conj c * (c * conj c) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc hcc_ne) (mul_ne_zero hc hcc_ne)
  simp only [mul_div_assoc, Complex.ofReal_mul, hnorm4]
  by_cases hden : ((normSq3 (wedge3 w (fun k ↦ conj (w k))) / 4 : ℝ) : ℂ) = 0
  · simp [hden]
  · field_simp [hc, hcc_ne, hc4, hden]

/-- Evaluation of `secantRealRatio` along a complexified real 2-jet. -/
theorem secantRealRatio_of_real_jet {a b c : Fin 3 → ℝ} {lam lam' lam'' mu α : ℂ}
    (ha : a ≠ 0) (hli : LinearIndependent ℝ ![a, b]) (hlam : lam ≠ 0) (hα : α ≠ 0) :
    secantRealRatio
      (lam • (Complex.ofRealHom ∘ a))
      (lam' • (Complex.ofRealHom ∘ a) + (lam * α) • (Complex.ofRealHom ∘ b))
      (lam'' • (Complex.ofRealHom ∘ a) + mu • (Complex.ofRealHom ∘ b) +
        (lam * α ^ 2) • (Complex.ofRealHom ∘ c)) =
      (α / conj lam) * (-Complex.I *
        det3C (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b) (Complex.ofRealHom ∘ c) /
        (normSq3 (wedge3 (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b)) : ℂ)) := by
  let aC : Fin 3 → ℂ := Complex.ofRealHom ∘ a
  let bC : Fin 3 → ℂ := Complex.ofRealHom ∘ b
  let cC : Fin 3 → ℂ := Complex.ofRealHom ∘ c
  have hdet : det3C (lam • aC) (lam' • aC + (lam * α) • bC)
      (lam'' • aC + mu • bC + (lam * α ^ 2) • cC) =
      lam ^ 3 * α ^ 3 * det3C aC bC cC := by
    simp only [det3C_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hwedge : wedge3 (lam • aC) (lam' • aC + (lam * α) • bC) =
      (lam ^ 2 * α) • wedge3 aC bC := by
    rw [wedge3_add_right, wedge3_smul_left, wedge3_smul_right, wedge3_self, smul_zero, smul_zero,
      zero_add, wedge3_smul_left, wedge3_smul_right, smul_smul]
    congr 1; ring
  have hsum_w : (∑ k : Fin 3, ((lam • aC) k) ^ 2) = lam ^ 2 * (normSq3 aC : ℂ) := by
    rw [normSq3_ofReal_eq_sum_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [aC, mul_pow]
  have hnorm_w : (normSq3 (lam • aC) : ℂ) = lam * conj lam * (normSq3 aC : ℂ) := by
    rw [normSq3_smul, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hwedge_real : ∀ k : Fin 3, ∃ r : ℝ, wedge3 aC bC k = (r : ℂ) := fun k ↦ by
    fin_cases k
    · exact ⟨a 1 * b 2 - a 2 * b 1, by simp [aC, bC, wedge3_eq]⟩
    · exact ⟨a 2 * b 0 - a 0 * b 2, by simp [aC, bC, wedge3_eq]⟩
    · exact ⟨a 0 * b 1 - a 1 * b 0, by simp [aC, bC, wedge3_eq]⟩
  have hsum_wedge : (∑ k : Fin 3, (wedge3 aC bC k) ^ 2) = (normSq3 (wedge3 aC bC) : ℂ) := by
    rw [normSq3, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨r, hr⟩ := hwedge_real k
    rw [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  have hsum_w2 : (∑ k : Fin 3, (wedge3 (lam • aC) (lam' • aC + (lam * α) • bC) k) ^ 2) =
      lam ^ 4 * α ^ 2 * (normSq3 (wedge3 aC bC) : ℂ) := by
    rw [hwedge, ← hsum_wedge, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]; ring
  have haC_ne : aC ≠ 0 := fun h0 ↦ ha (funext fun k ↦ by simpa [aC] using congr_fun h0 k)
  have hliC : LinearIndependent ℂ ![aC, bC] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hre : ∑ i : Fin 2, (g i).re • (![a, b] i) = 0 := by
      ext k
      have hk := congrArg Complex.re (congr_fun hg k)
      simpa [Fin.sum_univ_two, aC, bC] using hk
    have him : ∑ i : Fin 2, (g i).im • (![a, b] i) = 0 := by
      ext k
      have hk := congrArg Complex.im (congr_fun hg k)
      simpa [Fin.sum_univ_two, aC, bC] using hk
    have hr := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ (g i).re) hre
    have hi := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ (g i).im) him
    intro i; exact Complex.ext (hr i) (hi i)
  have hna_ne : (normSq3 aC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSq3_pos haC_ne).ne'
  have hnw_ne : (normSq3 (wedge3 aC bC) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (normSq3_pos ((wedge3_ne_zero_iff_linearIndependent aC bC).mpr hliC)).ne'
  have hconj_lam : conj lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hlam
  unfold secantRealRatio
  change -Complex.I *
    det3C (lam • aC) (lam' • aC + (lam * α) • bC)
      (lam'' • aC + mu • bC + (lam * α ^ 2) • cC) *
    (∑ k : Fin 3, ((lam • aC) k) ^ 2) /
    ((normSq3 (lam • aC) : ℂ) *
      ∑ k : Fin 3, (wedge3 (lam • aC) (lam' • aC + (lam * α) • bC) k) ^ 2) = _
  rw [hdet, hsum_w, hnorm_w, hsum_w2]
  change -Complex.I * (lam ^ 3 * α ^ 3 * det3C aC bC cC) *
      (lam ^ 2 * (normSq3 aC : ℂ)) /
      (lam * conj lam * (normSq3 aC : ℂ) *
        (lam ^ 4 * α ^ 2 * (normSq3 (wedge3 aC bC) : ℂ))) =
    (α / conj lam) * (-Complex.I * det3C aC bC cC / (normSq3 (wedge3 aC bC) : ℂ))
  field_simp [hlam, hconj_lam, hα, hna_ne, hnw_ne]

/-- Non-real secant 1-form value paired with a `ℂ`-linear functional `ℓ`. -/
noncomputable def secantRaw (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (w w' : Fin 3 → ℂ) : ℂ :=
  conj (ℓ w) * secantRatio w w'

/-- Scale- and chart-covariant real-point limit of `secantRaw ℓ`. -/
noncomputable def secantRealVal (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (w w' w'' : Fin 3 → ℂ) : ℂ :=
  conj (ℓ w) * secantRealRatio w w' w''

theorem secantRaw_eq (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (w w' : Fin 3 → ℂ) :
    secantRaw ℓ w w' = conj (ℓ w) * secantRatio w w' := by rfl

theorem secantRealVal_eq (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (w w' w'' : Fin 3 → ℂ) :
    secantRealVal ℓ w w' w'' = conj (ℓ w) * secantRealRatio w w' w'' := by rfl

/-- Projective scaling invariance and tangent covariance for `secantRaw ℓ`. -/
theorem secantRaw_smul_change (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) {c α : ℂ} (hc : c ≠ 0)
    (c' : ℂ) (w w' : Fin 3 → ℂ) :
    secantRaw ℓ (c • w) (c' • w + (c * α) • w') = α * secantRaw ℓ w w' := by
  unfold secantRaw
  rw [map_smul, smul_eq_mul, map_mul, secantRatio_smul_change hc c' w w']
  have hcc_ne : conj c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
  field_simp [hcc_ne]

/-- Evaluation of `secantRealVal ℓ` along a complexified real 2-jet. -/
theorem secantRealVal_of_real_jet (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    {a b c : Fin 3 → ℝ} {lam lam' lam'' mu α : ℂ}
    (ha : a ≠ 0) (hli : LinearIndependent ℝ ![a, b]) (hlam : lam ≠ 0) (hα : α ≠ 0) :
    secantRealVal ℓ
      (lam • (Complex.ofRealHom ∘ a))
      (lam' • (Complex.ofRealHom ∘ a) + (lam * α) • (Complex.ofRealHom ∘ b))
      (lam'' • (Complex.ofRealHom ∘ a) + mu • (Complex.ofRealHom ∘ b) +
        (lam * α ^ 2) • (Complex.ofRealHom ∘ c)) =
      α * (-Complex.I * conj (ℓ (Complex.ofRealHom ∘ a)) *
        det3C (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b) (Complex.ofRealHom ∘ c) /
        (normSq3 (wedge3 (Complex.ofRealHom ∘ a) (Complex.ofRealHom ∘ b)) : ℂ)) := by
  unfold secantRealVal
  rw [map_smul, smul_eq_mul, map_mul, secantRealRatio_of_real_jet ha hli hlam hα]
  have hcc_ne : conj lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hlam
  field_simp [hcc_ne]

/-! ### Power-series telescoping identities and real Fréchet derivatives -/

private theorem pow_sub_pow_sub_deriv (u v : ℂ) (n : ℕ) :
    u ^ (n + 2) - v ^ (n + 2) - ((n + 2 : ℕ) : ℂ) * (u - v) * v ^ (n + 1) =
      (u - v) ^ 2 *
        ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * u ^ (n - j) * v ^ j := by
  induction n with
  | zero => simp; ring
  | succ m ih =>
    have hsplit : ∑ j ∈ Finset.range (m + 2), ((j + 1 : ℕ) : ℂ) * u ^ (m + 1 - j) * v ^ j =
        u * (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℂ) * u ^ (m - j) * v ^ j) +
          ((m + 2 : ℕ) : ℂ) * v ^ (m + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : m + 1 - j = (m - j) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hsplit, mul_add]
    have h1 : (u - v) ^ 2 *
        (u * ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℂ) * u ^ (m - j) * v ^ j) =
        u * ((u - v) ^ 2 *
          ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℂ) * u ^ (m - j) * v ^ j) := by ring
    rw [h1, ← ih]
    push_cast
    ring

private theorem nat_succ_le_four_pow (n : ℕ) : n + 1 ≤ 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ m ihm =>
    have hpow : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by rw [pow_succ']
    omega

private theorem nat_succ_sq_le_four_pow (n : ℕ) : (n + 1) ^ 2 ≤ 4 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ m ihm =>
    calc (m + 1 + 1) ^ 2
        = m ^ 2 + 4 * m + 4 := by ring
      _ ≤ 4 * (m ^ 2 + 2 * m + 1) := by omega
      _ = 4 * (m + 1) ^ 2 := by ring
      _ ≤ 4 * 4 ^ (m + 2) := Nat.mul_le_mul_left 4 ihm
      _ = 4 ^ (m + 1 + 2) := by ring

/-- The real-linear map `z ↦ conj z + 2 * z` on `ℂ`. -/
noncomputable def conjAddTwoId : ℂ →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ) + (2 : ℝ) • ContinuousLinearMap.id ℝ ℂ

theorem conjAddTwoId_apply (z : ℂ) : conjAddTwoId z = conj z + 2 * z := by
  simp only [conjAddTwoId, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    Complex.real_smul, Complex.ofReal_ofNat]
  rfl

/-- Uniform power-series factorization of `f (conj z) - f z` and
`f (conj z) - f z - (conj z - z) * deriv f z` for any function analytic at `0`, together with
the exact real Fréchet derivative of the second quotient at `0` and exact matching along
`Im z = 0`. -/
theorem analytic_conj_sub_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (S₁ S₂ : ℂ → ℂ),
      ContinuousAt S₁ 0 ∧ ContinuousAt S₂ 0 ∧
      S₁ 0 = deriv f 0 ∧
      S₂ 0 = (1 / 2 : ℂ) * deriv (deriv f) 0 ∧
      HasFDerivAt S₂ (((1 / 6 : ℂ) * deriv (deriv (deriv f)) 0) • conjAddTwoId) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        f (conj z) - f z = (conj z - z) * S₁ z ∧
        f (conj z) - f z - (conj z - z) * deriv f z = (conj z - z) ^ 2 * S₂ z ∧
        (z.im = 0 → S₁ z = deriv f z ∧ S₂ z = (1 / 2 : ℂ) * deriv (deriv f) z) := by
  have hdiff_ev : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z :=
    hf.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  obtain ⟨r₀, hr₀, hball_diff⟩ := Metric.eventually_nhds_iff_ball.mp hdiff_ev
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) r₀) :=
    fun z hz ↦ (hball_diff z hz).differentiableWithinAt
  have hdf_diff : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) r₀) :=
    hf_diff.deriv isOpen_ball
  have hd2f_diff : DifferentiableOn ℂ (deriv (deriv f)) (ball (0 : ℂ) r₀) :=
    hdf_diff.deriv isOpen_ball
  let R : ℝ := r₀ / 6
  have hR_pos : 0 < R := div_pos hr₀ (by norm_num)
  let a : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n f 0
  have hmem_5R : ((5 * R : ℝ) : ℂ) ∈ ball (0 : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    simp only [R]; linarith
  have hsum_5R :
      HasSum (fun n : ℕ ↦ a n * ((5 * R : ℝ) : ℂ) ^ n) (f ((5 * R : ℝ) : ℂ)) := by
    have h := Complex.hasSum_taylorSeries_on_ball hf_diff hmem_5R
    refine h.congr_fun fun n ↦ ?_
    simp only [a, sub_zero, smul_eq_mul]; ring
  have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖ * (4 * R) ^ n) := by
    have htend :
        Tendsto (fun n : ℕ ↦ ‖a n * ((5 * R : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using hsum_5R.summable.tendsto_cofinite_zero.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
    have hbdd : ∀ n ≥ N, ‖a n‖ * (4 * R) ^ n ≤ ((4 / 5 : ℝ)) ^ n := fun n hn ↦ by
      have hlt : ‖a n * ((5 * R : ℝ) : ℂ) ^ n‖ < 1 := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 5 * R)] at hlt
      have h5pos : 0 < (5 * R) ^ n := pow_pos (by linarith) n
      have hle : ‖a n‖ ≤ 1 / (5 * R) ^ n := (le_div_iff₀ h5pos).mpr hlt.le
      calc ‖a n‖ * (4 * R) ^ n
          ≤ (1 / (5 * R) ^ n) * (4 * R) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ((4 * R) / (5 * R)) ^ n := by rw [div_pow]; ring
        _ = (4 / 5 : ℝ) ^ n := by
            congr 1; field_simp [hR_pos.ne']
    have hgeom : Summable (fun n : ℕ ↦ (4 / 5 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun n ↦ by positivity)
      (fun n ↦ hbdd (n + N) (Nat.le_add_left N n)) ((summable_nat_add_iff N).mpr hgeom)
  have hball_sub : ∀ z ∈ ball (0 : ℂ) R, z ∈ ball (0 : ℂ) r₀ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    simp only [R] at hz; linarith
  have hsum_f : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n ↦ a n * z ^ n) (f z) := fun z hz ↦ by
    have h := Complex.hasSum_taylorSeries_on_ball hf_diff (hball_sub z hz)
    refine h.congr_fun fun n ↦ ?_
    simp only [a, sub_zero, smul_eq_mul]; ring
  have hsum_df : ∀ z ∈ ball (0 : ℂ) R,
      HasSum (fun n ↦ ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) (deriv f z) := fun z hz ↦ by
    have h := Complex.hasSum_taylorSeries_on_ball hdf_diff (hball_sub z hz)
    refine h.congr_fun fun n ↦ ?_
    simp only [a, sub_zero, smul_eq_mul, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hfac]
  have hsum_d2f : ∀ z ∈ ball (0 : ℂ) R,
      HasSum (fun n ↦ ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * a (n + 2) * z ^ n)
        (deriv (deriv f) z) := fun z hz ↦ by
    have h := Complex.hasSum_taylorSeries_on_ball hd2f_diff (hball_sub z hz)
    refine h.congr_fun fun n ↦ ?_
    simp only [a, sub_zero, smul_eq_mul, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hfac : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hn2, hfac]
  have ha1 : a 1 = deriv f 0 := by simp [a, iteratedDeriv_succ]
  have ha2 : a 2 = (1 / 2 : ℂ) * deriv (deriv f) 0 := by
    simp [a, iteratedDeriv_succ, Nat.factorial_two]
  have ha3 : a 3 = (1 / 6 : ℂ) * deriv (deriv (deriv f)) 0 := by
    simp only [a, iteratedDeriv_succ, iteratedDeriv_zero, show (3 : ℕ)! = 6 by decide]
    norm_num
  let t1 : ℕ → ℂ → ℂ := fun n z ↦
    a (n + 1) * ∑ j ∈ Finset.range (n + 1), (conj z) ^ j * z ^ (n - j)
  let t2 : ℕ → ℂ → ℂ := fun n z ↦
    a (n + 2) * ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * (conj z) ^ (n - j) * z ^ j
  let S₁ : ℂ → ℂ := fun z ↦ ∑' n, t1 n z
  let S₂ : ℂ → ℂ := fun z ↦ ∑' n, t2 n z
  have hbound1 : ∀ n (z : ℂ), z ∈ ball (0 : ℂ) R →
      ‖t1 n z‖ ≤ (1 / R) * (‖a (n + 1)‖ * (4 * R) ^ (n + 1)) := fun n z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsum_le : ‖∑ j ∈ Finset.range (n + 1), (conj z) ^ j * z ^ (n - j)‖ ≤
        ((n + 1 : ℕ) : ℝ) * R ^ n := by
      calc ‖∑ j ∈ Finset.range (n + 1), (conj z) ^ j * z ^ (n - j)‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖(conj z) ^ j * z ^ (n - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), R ^ n := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add, Nat.add_sub_of_le hjn]
          exact pow_le_pow_left₀ (norm_nonneg z) hz.le n
        _ = ((n + 1 : ℕ) : ℝ) * R ^ n := by simp
    have h4 : ((n + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
      exact_mod_cast nat_succ_le_four_pow n
    calc ‖t1 n z‖
        = ‖a (n + 1)‖ *
            ‖∑ j ∈ Finset.range (n + 1), (conj z) ^ j * z ^ (n - j)‖ := norm_mul _ _
      _ ≤ ‖a (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * R ^ n) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ ≤ ‖a (n + 1)‖ * ((4 : ℝ) ^ (n + 1) * R ^ n) := by gcongr
      _ = (1 / R) * (‖a (n + 1)‖ * (4 * R) ^ (n + 1)) := by
          rw [mul_pow]; field_simp [hR_pos.ne']; ring
  have hbound2 : ∀ n (z : ℂ), z ∈ ball (0 : ℂ) R →
      ‖t2 n z‖ ≤ (1 / R ^ 2) * (‖a (n + 2)‖ * (4 * R) ^ (n + 2)) := fun n z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsum_le :
        ‖∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * (conj z) ^ (n - j) * z ^ j‖ ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 * R ^ n := by
      calc ‖∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * (conj z) ^ (n - j) * z ^ j‖
          ≤ ∑ j ∈ Finset.range (n + 1),
              ‖((j + 1 : ℕ) : ℂ) * (conj z) ^ (n - j) * z ^ j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), ((n + 1 : ℕ) : ℝ) * R ^ n := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_natCast,
            mul_assoc, ← pow_add, Nat.sub_add_cancel hjn]
          have hle1 : ((j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ hjn
          exact mul_le_mul hle1 (pow_le_pow_left₀ (norm_nonneg z) hz.le n)
            (pow_nonneg (norm_nonneg z) n) (Nat.cast_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 * R ^ n := by simp [sq, mul_assoc]
    have h4 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n + 2) := by
      exact_mod_cast nat_succ_sq_le_four_pow n
    calc ‖t2 n z‖
        = ‖a (n + 2)‖ *
            ‖∑ j ∈ Finset.range (n + 1),
              ((j + 1 : ℕ) : ℂ) * (conj z) ^ (n - j) * z ^ j‖ :=
          norm_mul _ _
      _ ≤ ‖a (n + 2)‖ * (((n + 1 : ℕ) : ℝ) ^ 2 * R ^ n) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ ≤ ‖a (n + 2)‖ * ((4 : ℝ) ^ (n + 2) * R ^ n) := by gcongr
      _ = (1 / R ^ 2) * (‖a (n + 2)‖ * (4 * R) ^ (n + 2)) := by
          rw [mul_pow]; field_simp [hR_pos.ne']; ring
  have hM1 : Summable (fun n ↦ (1 / R) * (‖a (n + 1)‖ * (4 * R) ^ (n + 1))) :=
    ((summable_nat_add_iff 1).mpr ha_sum).mul_left _
  have hM2 : Summable (fun n ↦ (1 / R ^ 2) * (‖a (n + 2)‖ * (4 * R) ^ (n + 2))) :=
    ((summable_nat_add_iff 2).mpr ha_sum).mul_left _
  have ht1_cont : ∀ n, Continuous (t1 n) := fun n ↦
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (Complex.continuous_conj.pow j).mul (continuous_id.pow (n - j)))
  have ht2_cont : ∀ n, Continuous (t2 n) := fun n ↦
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (Complex.continuous_conj.pow (n - j))).mul (continuous_id.pow j))
  have hS₁_cont : ContinuousAt S₁ 0 :=
    (continuousOn_tsum (fun n ↦ (ht1_cont n).continuousOn) hM1
      (fun n z hz ↦ hbound1 n z hz)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR_pos))
  have hS₂_cont : ContinuousAt S₂ 0 :=
    (continuousOn_tsum (fun n ↦ (ht2_cont n).continuousOn) hM2
      (fun n z hz ↦ hbound2 n z hz)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR_pos))
  have hS₁0 : S₁ 0 = deriv f 0 := by
    rw [← ha1]
    have h0 : HasSum (fun n ↦ t1 n 0) (t1 0 0) := hasSum_single 0 fun n hn ↦ by
      simp only [t1, _root_.mul_eq_zero]; right
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0; simp [zero_pow hn]
      · simp [zero_pow hj0]
    have ht0 : t1 0 0 = a 1 := by simp [t1]
    exact h0.tsum_eq.trans ht0
  have hS₂0 : S₂ 0 = (1 / 2 : ℂ) * deriv (deriv f) 0 := by
    rw [← ha2]
    have h0 : HasSum (fun n ↦ t2 n 0) (t2 0 0) := hasSum_single 0 fun n hn ↦ by
      simp only [t2, _root_.mul_eq_zero]; right
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0; simp [zero_pow hn]
      · simp [zero_pow hj0]
    have ht0 : t2 0 0 = a 2 := by simp [t2]
    exact h0.tsum_eq.trans ht0
  let E₂ : ℂ → ℂ := fun z ↦ ∑' m, t2 (m + 2) z
  have hS₂_split : ∀ z ∈ ball (0 : ℂ) R,
      S₂ z = a 2 + a 3 * (conj z + 2 * z) + E₂ z := fun z hz ↦ by
    have hs : Summable (fun n ↦ t2 n z) :=
      Summable.of_norm_bounded hM2 fun n ↦ hbound2 n z hz
    have h1 := hs.sum_add_tsum_nat_add 2
    have h01 : ∑ i ∈ Finset.range 2, t2 i z = a 2 + a 3 * (conj z + 2 * z) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t2]
      push_cast; ring
    change ∑' n, t2 n z = a 2 + a 3 * (conj z + 2 * z) + ∑' m, t2 (m + 2) z
    rw [← h1, h01]
  have hE₂_bound : ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) R, ‖E₂ z‖ ≤ C * ‖z‖ ^ 2 := by
    have hMtail : Summable (fun m ↦ (1 / R ^ 4) * (‖a (m + 4)‖ * (4 * R) ^ (m + 4))) :=
      ((summable_nat_add_iff 4).mpr ha_sum).mul_left _
    refine ⟨∑' m, (1 / R ^ 4) * (‖a (m + 4)‖ * (4 * R) ^ (m + 4)), fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hterm : ∀ m : ℕ,
        ‖t2 (m + 2) z‖ ≤
          ((1 / R ^ 4) * (‖a (m + 4)‖ * (4 * R) ^ (m + 4))) * ‖z‖ ^ 2 := fun m ↦ by
      have hsum_le :
          ‖∑ j ∈ Finset.range (m + 3),
              ((j + 1 : ℕ) : ℂ) * (conj z) ^ (m + 2 - j) * z ^ j‖ ≤
            ((m + 3 : ℕ) : ℝ) ^ 2 * R ^ m * ‖z‖ ^ 2 := by
        calc ‖∑ j ∈ Finset.range (m + 3),
                ((j + 1 : ℕ) : ℂ) * (conj z) ^ (m + 2 - j) * z ^ j‖
            ≤ ∑ j ∈ Finset.range (m + 3),
                ‖((j + 1 : ℕ) : ℂ) * (conj z) ^ (m + 2 - j) * z ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range (m + 3), ((m + 3 : ℕ) : ℝ) * R ^ m * ‖z‖ ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_natCast,
              mul_assoc, ← pow_add, Nat.sub_add_cancel hjm, pow_add]
            have hle1 : ((j + 1 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_succ hjm
            have hle2 : ‖z‖ ^ m ≤ R ^ m := pow_le_pow_left₀ (norm_nonneg z) hz.le m
            calc ((j + 1 : ℕ) : ℝ) * (‖z‖ ^ m * ‖z‖ ^ 2)
                = (((j + 1 : ℕ) : ℝ) * ‖z‖ ^ m) * ‖z‖ ^ 2 := by ring
              _ ≤ (((m + 3 : ℕ) : ℝ) * R ^ m) * ‖z‖ ^ 2 := by gcongr
          _ = ((m + 3 : ℕ) : ℝ) ^ 2 * R ^ m * ‖z‖ ^ 2 := by simp [sq, mul_assoc]
      have h4 : ((m + 3 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (m + 4) := by
        exact_mod_cast nat_succ_sq_le_four_pow (m + 2)
      calc ‖t2 (m + 2) z‖
          = ‖a (m + 4)‖ * ‖∑ j ∈ Finset.range (m + 3),
              ((j + 1 : ℕ) : ℂ) * (conj z) ^ (m + 2 - j) * z ^ j‖ := norm_mul _ _
        _ ≤ ‖a (m + 4)‖ * (((m + 3 : ℕ) : ℝ) ^ 2 * R ^ m * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
        _ ≤ ‖a (m + 4)‖ * ((4 : ℝ) ^ (m + 4) * R ^ m * ‖z‖ ^ 2) := by gcongr
        _ = ((1 / R ^ 4) * (‖a (m + 4)‖ * (4 * R) ^ (m + 4))) * ‖z‖ ^ 2 := by
            rw [mul_pow]; field_simp [hR_pos.ne']; ring
    calc ‖E₂ z‖
        ≤ ∑' m, ‖t2 (m + 2) z‖ := norm_tsum_le_tsum_norm
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hMtail.mul_right _))
      _ ≤ ∑' m, ((1 / R ^ 4) * (‖a (m + 4)‖ * (4 * R) ^ (m + 4))) * ‖z‖ ^ 2 :=
            Summable.tsum_le_tsum hterm
              (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hMtail.mul_right _))
              (hMtail.mul_right _)
      _ = (∑' m, (1 / R ^ 4) * (‖a (m + 4)‖ * (4 * R) ^ (m + 4))) * ‖z‖ ^ 2 :=
            tsum_mul_right
  have hE₂_fderiv : HasFDerivAt E₂ (0 : ℂ →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    obtain ⟨C, hC⟩ := hE₂_bound
    have hE₂0 : E₂ 0 = 0 := by
      have h0 := hC 0 (mem_ball_self hR_pos)
      simpa using h0
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let δ := min R (ε / (max C 0 + 1))
    have hδ : 0 < δ := lt_min hR_pos (div_pos hε (by linarith [le_max_right C 0]))
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzR : z ∈ ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz (min_le_left _ _)
    have hzε : ‖z‖ < ε / (max C 0 + 1) := lt_of_lt_of_le hz (min_le_right _ _)
    simp only [zero_add, hE₂0, sub_zero, zero_apply]
    have h1 := hC z hzR
    have hCpos : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
    have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
    calc ‖E₂ z‖ ≤ C * ‖z‖ ^ 2 := h1
      _ ≤ (max C 0 + 1) * ‖z‖ ^ 2 := by gcongr
      _ = ((max C 0 + 1) * ‖z‖) * ‖z‖ := by ring
      _ ≤ ε * ‖z‖ := by
          gcongr
          exact ((lt_div_iff₀' hCpos).mp hzε).le
  have hS₂_fderiv : HasFDerivAt S₂
      (((1 / 6 : ℂ) * deriv (deriv (deriv f)) 0) • conjAddTwoId) 0 := by
    rw [← ha3]
    let Llin : ℂ →L[ℝ] ℂ := a 3 • conjAddTwoId
    have hlin : HasFDerivAt (fun z : ℂ ↦ a 2 + a 3 * (conj z + 2 * z) + E₂ z)
        ((0 + Llin) + 0) 0 := by
      have hfn : (fun z : ℂ ↦ a 2 + a 3 * (conj z + 2 * z) + E₂ z) =
          fun z ↦ a 2 + Llin z + E₂ z := by
        ext z; simp [Llin, smul_apply, conjAddTwoId_apply]
      rw [hfn]
      exact ((hasFDerivAt_const (a 2) (0 : ℂ)).add Llin.hasFDerivAt).add hE₂_fderiv
    simp only [zero_add, add_zero] at hlin
    exact hlin.congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self hR_pos)) fun z hz ↦ hS₂_split z hz)
  refine ⟨S₁, S₂, hS₁_cont, hS₂_cont, hS₁0, hS₂0, hS₂_fderiv, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR_pos)] with z hz
  have hcz : conj z ∈ ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢; rwa [Complex.norm_conj]
  have hf_z := hsum_f z hz
  have hf_cz := hsum_f (conj z) hcz
  have hdf_z := hsum_df z hz
  have hd2f_z := hsum_d2f z hz
  have hS₁_z : HasSum (fun n ↦ t1 n z) (S₁ z) :=
    (Summable.of_norm_bounded hM1 fun n ↦ hbound1 n z hz).hasSum
  have hS₂_z : HasSum (fun n ↦ t2 n z) (S₂ z) :=
    (Summable.of_norm_bounded hM2 fun n ↦ hbound2 n z hz).hasSum
  refine ⟨?_, ?_, ?_⟩
  · have hdiff := hf_cz.sub hf_z
    have hshift := (hasSum_nat_add_iff' 1).mpr hdiff
    simp only [Finset.sum_range_one, pow_zero, mul_one, sub_self, sub_zero] at hshift
    have hmul := hS₁_z.mul_left (conj z - z)
    have hcongr : (fun n ↦ a (n + 1) * (conj z) ^ (n + 1) - a (n + 1) * z ^ (n + 1)) =
        fun n ↦ (conj z - z) * t1 n z := by
      ext n
      simp only [t1]
      have hg := geom_sum₂_mul (conj z) z (n + 1)
      have hcomm : (conj z - z) * ∑ j ∈ Finset.range (n + 1), (conj z) ^ j * z ^ (n - j) =
          (conj z) ^ (n + 1) - z ^ (n + 1) := by
        rw [mul_comm]; exact hg
      linear_combination a (n + 1) * hcomm.symm
    rw [hcongr] at hshift
    exact hshift.unique hmul
  · have hsub1 := (hf_cz.sub hf_z)
    have hshift1 := (hasSum_nat_add_iff' 1).mpr hsub1
    simp only [Finset.sum_range_one, pow_zero, mul_one, sub_self, sub_zero] at hshift1
    have hsub2 := hshift1.sub (hdf_z.mul_left (conj z - z))
    have hshift2 := (hasSum_nat_add_iff' 1).mpr hsub2
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_one, one_mul, pow_zero, mul_one]
      at hshift2
    have h0term : a 1 * conj z - a 1 * z - (conj z - z) * a 1 = 0 := by ring
    rw [h0term, sub_zero] at hshift2
    have hmul2 := hS₂_z.mul_left ((conj z - z) ^ 2)
    have hcongr2 : (fun n ↦ a (n + 2) * (conj z) ^ (n + 2) - a (n + 2) * z ^ (n + 2) -
        (conj z - z) * (((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1))) =
        fun n ↦ (conj z - z) ^ 2 * t2 n z := by
      ext n
      simp only [t2]
      have hp2 := pow_sub_pow_sub_deriv (conj z) z n
      linear_combination a (n + 2) * hp2
    rw [hcongr2] at hshift2
    exact hshift2.unique hmul2
  · intro him0
    have hcz_eq : conj z = z := Complex.conj_eq_iff_im.mpr him0
    constructor
    · have ht1_eq : (fun n ↦ t1 n z) = fun n ↦ ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n := by
        ext n
        simp only [t1, hcz_eq]
        have hsum :
            ∑ j ∈ Finset.range (n + 1), z ^ j * z ^ (n - j) =
              ((n + 1 : ℕ) : ℂ) * z ^ n := by
          calc ∑ j ∈ Finset.range (n + 1), z ^ j * z ^ (n - j)
              = ∑ _j ∈ Finset.range (n + 1), z ^ n := Finset.sum_congr rfl fun j hj ↦ by
                  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            _ = ((n + 1 : ℕ) : ℂ) * z ^ n := by simp
        rw [hsum]; ring
      rw [ht1_eq] at hS₁_z
      exact hS₁_z.unique hdf_z
    · have ht2_eq : (fun n ↦ t2 n z) =
          fun n ↦ (1 / 2 : ℂ) *
            (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * a (n + 2) * z ^ n) := by
        ext n
        simp only [t2, hcz_eq]
        have hsum_tri : (∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ)) =
            (1 / 2 : ℂ) * (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
          induction n with
          | zero => norm_num
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]; push_cast; ring
        have hsum : ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * z ^ (n - j) * z ^ j =
            (1 / 2 : ℂ) * (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) * z ^ n := by
          calc ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * z ^ (n - j) * z ^ j
              = ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * z ^ n :=
                  Finset.sum_congr rfl fun j hj ↦ by
                    rw [mul_assoc, ← pow_add,
                      Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            _ = (∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ)) * z ^ n :=
                  (Finset.sum_mul ..).symm
            _ = _ := by rw [hsum_tri]
        rw [hsum]; ring
      rw [ht2_eq] at hS₂_z
      exact hS₂_z.unique (hd2f_z.mul_left (1 / 2 : ℂ))

/-! ### Real Fréchet derivative helper at a zero and flex determinant -/

/-- If `P` is continuous at `0`, `N 0 = 0`, and `HasFDerivAt N L 0`, then `z ↦ P z * N z` has
real Fréchet derivative `P 0 • L` at `0` (without requiring `P` to be differentiable). -/
theorem hasFDerivAt_mul_of_zero {P N : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (hP : ContinuousAt P 0) (hN0 : N 0 = 0) (hN : HasFDerivAt N L 0) :
    HasFDerivAt (fun z ↦ P z * N z) (P 0 • L) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hN ⊢
  simp only [zero_add, hN0, sub_zero, mul_zero, smul_apply, smul_eq_mul] at hN ⊢
  have h1 : (fun z ↦ P z * N z - P 0 * L z) =
      fun z ↦ P z * (N z - L z) + (P z - P 0) * L z := by ext z; ring
  rw [h1]
  have hP_bdd : (fun z ↦ P z) =O[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    hP.isBigO_one ℂ
  have hterm1 : (fun z ↦ P z * (N z - L z)) =o[𝓝 (0 : ℂ)] (fun z ↦ z) := by
    simpa using hP_bdd.mul_isLittleO hN
  have hP_sub : (fun z ↦ P z - P 0) =o[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℂ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa [sub_self] using hP.tendsto.sub (tendsto_const_nhds (x := P 0))
  have hL_bigO : (fun z ↦ L z) =O[𝓝 (0 : ℂ)] (fun z ↦ z) := L.isBigO_id (𝓝 0)
  have hterm2 : (fun z ↦ (P z - P 0) * L z) =o[𝓝 (0 : ℂ)] (fun z ↦ z) := by
    simpa using hP_sub.mul_isBigO hL_bigO
  exact hterm1.add hterm2

/-- Real-linear map `z ↦ r * ((1 / 3) * Im z - i * Re z)` appearing as the real Fréchet
derivative of the secant 1-form at a simple real inflection point. -/
noncomputable def flexLinearMap (r : ℝ) : ℂ →L[ℝ] ℂ :=
  ((-(Complex.I) / 3 * (r : ℂ)) • conjAddTwoId)

theorem flexLinearMap_apply (r : ℝ) (z : ℂ) :
    flexLinearMap r z = (r : ℂ) * ((1 / 3 : ℂ) * (z.im : ℂ) - Complex.I * (z.re : ℂ)) := by
  simp only [flexLinearMap, smul_apply, conjAddTwoId_apply, smul_eq_mul]
  apply Complex.ext
  · simp [Complex.div_ofNat]; ring
  · simp [Complex.div_ofNat]; ring

theorem flexLinearMap_det (r : ℝ) : (flexLinearMap r).det = r ^ 2 / 3 := by
  change LinearMap.det (flexLinearMap r).toLinearMap = r ^ 2 / 3
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (flexLinearMap r).toLinearMap 0 0 = 0 := by
    simp [LinearMap.toMatrix_apply, flexLinearMap_apply]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (flexLinearMap r).toLinearMap 0 1 = r / 3 := by
    simp [LinearMap.toMatrix_apply, flexLinearMap_apply]; ring
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (flexLinearMap r).toLinearMap 1 0 = -r := by
    simp [LinearMap.toMatrix_apply, flexLinearMap_apply]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (flexLinearMap r).toLinearMap 1 1 = 0 := by
    simp [LinearMap.toMatrix_apply, flexLinearMap_apply]
  rw [h00, h01, h10, h11]; ring

/-- Uniform real-analytic expansion of `secantRatio` around a real-symmetric analytic branch `w`:
`secantRatio (w z) (deriv w z) = H z` for `z.im ≠ 0` and
`secantRealRatio (w z) (deriv w z) (deriv (deriv w) z) = H z` for `z.im = 0`,
with `H` continuous at `0`, `H 0 = -I * det3C w₀ w₀' w₀'' / ‖w₀ × w₀'‖²`, and
the exact Fréchet derivative of `H` when `det3C w₀ w₀' w₀'' = 0`. -/
theorem real_analytic_secantRatio_expansion {w : ℂ → Fin 3 → ℂ}
    (hw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0)
    (hw0_ne : w 0 ≠ 0)
    (hli : LinearIndependent ℂ ![w 0, deriv w 0])
    (hconj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, w (conj z) k = conj (w z k)) :
    ∃ H : ℂ → ℂ,
      ContinuousAt H 0 ∧
      H 0 = -Complex.I * det3C (w 0) (deriv w 0) (deriv (deriv w) 0) /
        (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        (z.im ≠ 0 → secantRatio (w z) (deriv w z) = H z) ∧
        (z.im = 0 →
          secantRealRatio (w z) (deriv w z) (deriv (deriv w) z) = H z)) ∧
      (det3C (w 0) (deriv w 0) (deriv (deriv w) 0) = 0 →
        HasFDerivAt H
          (((-Complex.I / 3) *
            det3C (w 0) (deriv w 0) (deriv (deriv (deriv w)) 0) /
            (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ)) • conjAddTwoId) 0) := by
  have hfac : ∀ k : Fin 3, ∃ (S₁ S₂ : ℂ → ℂ),
      ContinuousAt S₁ 0 ∧ ContinuousAt S₂ 0 ∧
      S₁ 0 = deriv (fun z ↦ w z k) 0 ∧
      S₂ 0 = (1 / 2 : ℂ) * deriv (deriv (fun z ↦ w z k)) 0 ∧
      HasFDerivAt S₂
        (((1 / 6 : ℂ) * deriv (deriv (deriv (fun z ↦ w z k))) 0) • conjAddTwoId) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        w (conj z) k - w z k = (conj z - z) * S₁ z ∧
        w (conj z) k - w z k - (conj z - z) * deriv (fun u ↦ w u k) z =
          (conj z - z) ^ 2 * S₂ z ∧
        (z.im = 0 → S₁ z = deriv (fun u ↦ w u k) z ∧
          S₂ z = (1 / 2 : ℂ) * deriv (deriv (fun u ↦ w u k)) z) :=
    fun k ↦ analytic_conj_sub_factor (hw_an k)
  choose S₁c S₂c hS₁_cont hS₂_cont hS₁0 hS₂0 hS₂_fd hS_ev using hfac
  let S₁ : ℂ → Fin 3 → ℂ := fun z k ↦ S₁c k z
  let S₂ : ℂ → Fin 3 → ℂ := fun z k ↦ S₂c k z
  have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hw_an k).eventually_analyticAt
  have hdw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv w z k) 0 := fun k ↦
    ((hw_an k).deriv).congr (hw_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hdw_all :
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ deriv w u k) z :=
    Filter.eventually_all.mpr fun k ↦ (hdw_an k).eventually_analyticAt
  have hd2w_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ deriv (deriv w) z k) 0 := fun k ↦
    ((hdw_an k).deriv).congr (hdw_all.mono fun z hz ↦
      (deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k).symm)
  have hd1_eq : ∀ k : Fin 3, deriv (fun z ↦ w z k) 0 = deriv w 0 k := fun k ↦
    (deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) k).symm
  have hd2_ev : ∀ k : Fin 3,
      ∀ᶠ z in 𝓝 (0 : ℂ), deriv (deriv (fun u ↦ w u k)) z = deriv (deriv w) z k :=
    fun k ↦ by
      have hev1 : deriv (fun u ↦ w u k) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ deriv w u k :=
        hw_all.mono fun u hu ↦ (deriv_pi_apply (fun j ↦ (hu j).differentiableAt) k).symm
      filter_upwards [hev1.eventuallyEq_nhds, hdw_all] with z hz hzan
      rw [hz.deriv_eq, deriv_pi_apply (fun j ↦ (hzan j).differentiableAt) k]
  have hd2_eq : ∀ k : Fin 3, deriv (deriv (fun z ↦ w z k)) 0 = deriv (deriv w) 0 k := fun k ↦
    (hd2_ev k).self_of_nhds
  have hd3_eq : ∀ k : Fin 3,
      deriv (deriv (deriv (fun z ↦ w z k))) 0 = deriv (deriv (deriv w)) 0 k := fun k ↦ by
    have hev2 :
        deriv (deriv (fun u ↦ w u k)) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ deriv (deriv w) u k :=
      hd2_ev k
    rw [hev2.deriv_eq, deriv_pi_apply (fun j ↦ (hd2w_an j).differentiableAt) k]
  have hS₁_0 : S₁ 0 = deriv w 0 := funext fun k ↦ (hS₁0 k).trans (hd1_eq k)
  have hS₂_0 : S₂ 0 = (1 / 2 : ℂ) • deriv (deriv w) 0 :=
    funext fun k ↦ (hS₂0 k).trans (by rw [hd2_eq k]; rfl)
  let H : ℂ → ℂ := fun z ↦
    (-2 * Complex.I) * det3C (w z) (deriv w z) (S₂ z) /
      (normSq3 (wedge3 (w z) (S₁ z)) : ℂ)
  have hden0_pos : 0 < normSq3 (wedge3 (w 0) (S₁ 0)) := by
    rw [hS₁_0]
    exact normSq3_pos ((wedge3_ne_zero_iff_linearIndependent _ _).mpr hli)
  have hden0_ne : (normSq3 (wedge3 (w 0) (S₁ 0)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden0_pos.ne'
  have hwedge_cont :
      ∀ k : Fin 3, ContinuousAt (fun z ↦ wedge3 (w z) (S₁ z) k) 0 :=
    continuousAt_wedge3 (fun k ↦ (hw_an k).continuousAt) hS₁_cont
  have hden_cont : ContinuousAt (fun z ↦ (normSq3 (wedge3 (w z) (S₁ z)) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_normSq3 hwedge_cont)
  have hnum_cont :
      ContinuousAt (fun z ↦ (-2 * Complex.I) * det3C (w z) (deriv w z) (S₂ z)) 0 := by
    refine continuousAt_const.mul ?_
    simp only [det3C_eq]
    exact ((((hw_an 0).continuousAt.mul
      (((hdw_an 1).continuousAt.mul (hS₂_cont 2)).sub
        ((hdw_an 2).continuousAt.mul (hS₂_cont 1)))).sub
      ((hw_an 1).continuousAt.mul (((hdw_an 0).continuousAt.mul (hS₂_cont 2)).sub
        ((hdw_an 2).continuousAt.mul (hS₂_cont 0))))).add
      ((hw_an 2).continuousAt.mul (((hdw_an 0).continuousAt.mul (hS₂_cont 1)).sub
        ((hdw_an 1).continuousAt.mul (hS₂_cont 0)))))
  have hH_cont : ContinuousAt H 0 := hnum_cont.div hden_cont hden0_ne
  have hH0 : H 0 = -Complex.I * det3C (w 0) (deriv w 0) (deriv (deriv w) 0) /
      (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ) := by
    simp only [H, hS₁_0, hS₂_0, det3C_eq, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨H, hH_cont, hH0, ?_, ?_⟩
  · have hw_ne_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z ≠ 0 := by
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, w 0 k ≠ 0 := by
        by_contra h; push Not at h; exact hw0_ne (funext h)
      filter_upwards [(hw_an k).continuousAt.eventually_ne hk] with z hz h0
      exact hz (by simp [h0])
    have hli_ev : ∀ᶠ z in 𝓝 (0 : ℂ), LinearIndependent ℂ ![w z, deriv w z] := by
      have hne : wedge3 (w 0) (deriv w 0) ≠ 0 :=
        (wedge3_ne_zero_iff_linearIndependent _ _).mpr hli
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, wedge3 (w 0) (deriv w 0) k ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext h)
      have hc : ContinuousAt (fun z ↦ wedge3 (w z) (deriv w z) k) 0 :=
        continuousAt_wedge3 (fun j ↦ (hw_an j).continuousAt) (fun j ↦ (hdw_an j).continuousAt) k
      filter_upwards [hc.eventually_ne hk] with z hz
      exact (wedge3_ne_zero_iff_linearIndependent _ _).mp fun h0 ↦ hz (by simp [h0])
    have hden_ev : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < normSq3 (wedge3 (w z) (S₁ z)) :=
      (continuousAt_normSq3 hwedge_cont).eventually (lt_mem_nhds hden0_pos)
    filter_upwards [hconj.eventually_nhds, hw_all, Filter.eventually_all.mpr hS_ev,
      Filter.eventually_all.mpr hd2_ev, hw_ne_ev, hli_ev, hden_ev] with z hcz_nhds hzan hS_z hd2_z
      hwz_ne hli_z hden_z
    have hcz := hcz_nhds.self_of_nhds
    refine ⟨fun him ↦ ?_, fun him0 ↦ ?_⟩
    · have hsub_ne : conj z - z ≠ 0 := by
        intro h0
        have h1 := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h1
        exact him (by linarith)
      have hcz_sub : (fun k ↦ conj (w z k)) = w z + (conj z - z) • S₁ z := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hcz k]; linear_combination (hS_z k).1
      have hcz_sub2 : (fun k ↦ conj (w z k)) =
          w z + (conj z - z) • deriv w z + (conj z - z) ^ 2 • S₂ z := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hcz k, deriv_pi_apply (fun j ↦ (hzan j).differentiableAt) k]
        linear_combination (hS_z k).2.1
      have hwedge_eq :
          wedge3 (w z) (fun k ↦ conj (w z k)) = (conj z - z) • wedge3 (w z) (S₁ z) := by
        rw [hcz_sub, wedge3_add_right, wedge3_self, zero_add, wedge3_smul_right]
      have hdet_eq : det3C (w z) (fun k ↦ conj (w z k)) (deriv w z) =
          -((conj z - z) ^ 2) * det3C (w z) (deriv w z) (S₂ z) := by
        rw [hcz_sub2]
        simp only [det3C_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hnorm_sub : ((‖conj z - z‖ ^ 2 / 4 : ℝ) : ℂ) = -((conj z - z) ^ 2) / 4 := by
        have hczm : conj z - z = (-2 * (z.im : ℂ)) * Complex.I := by
          apply Complex.ext
          · simp
          · simp; ring
        rw [hczm, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_neg, Complex.norm_ofNat, mul_pow, sq_abs]
        push_cast
        ring_nf
        simp [Complex.I_sq]
      unfold secantRatio H
      rw [hwedge_eq, normSq3_smul, hdet_eq]
      have hden_rw : ((‖conj z - z‖ ^ 2 * normSq3 (wedge3 (w z) (S₁ z)) / 4 : ℝ) : ℂ) =
          (-((conj z - z) ^ 2) / 4) * (normSq3 (wedge3 (w z) (S₁ z)) : ℂ) := by
        rw [mul_div_right_comm, Complex.ofReal_mul, hnorm_sub]
      rw [hden_rw]
      have hden_c : (normSq3 (wedge3 (w z) (S₁ z)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hden_z.ne'
      have hsub2_ne : (conj z - z) ^ 2 ≠ 0 := pow_ne_zero 2 hsub_ne
      field_simp [Complex.I_ne_zero, hsub2_ne, hden_c]
      rw [Complex.I_sq]; ring
    · have hS₁z : S₁ z = deriv w z := funext fun k ↦
        ((hS_z k).2.2 him0).1.trans (deriv_pi_apply (fun j ↦ (hzan j).differentiableAt) k).symm
      have hS₂z : S₂ z = (1 / 2 : ℂ) • deriv (deriv w) z := funext fun k ↦
        ((hS_z k).2.2 him0).2.trans (by rw [hd2_z k]; rfl)
      have hreal_w : ∀ k : Fin 3, (w z k).im = 0 := fun k ↦ by
        have h1 : conj (w z k) = w z k := by
          rw [← hcz k, Complex.conj_eq_iff_im.mpr him0]
        exact Complex.conj_eq_iff_im.mp h1
      have hreal_dw : ∀ k : Fin 3, (deriv w z k).im = 0 := fun k ↦ by
        have hcomp :
            HasDerivAt (fun t : ℝ ↦ w (t : ℂ) k) (deriv (fun u ↦ w u k) z) z.re := by
          have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him0])
          have h1 : HasDerivAt (fun u ↦ w u k) (deriv (fun u ↦ w u k) z) (z.re : ℂ) := by
            rw [hz_eq]; exact (hzan k).differentiableAt.hasDerivAt
          simpa using h1.comp_ofReal
        have hreal_ev : ∀ᶠ t : ℝ in 𝓝 z.re, (w (t : ℂ) k).im = 0 := by
          have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him0])
          have htend : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 z.re) (𝓝 z) := by
            simpa [hz_eq] using (Complex.continuous_ofReal.continuousAt (x := z.re)).tendsto
          filter_upwards [htend.eventually hcz_nhds] with t ht
          have hc := ht k
          simp only [Complex.conj_ofReal] at hc
          exact Complex.conj_eq_iff_im.mp hc.symm
        have him_der : HasDerivAt (fun t : ℝ ↦ (w (t : ℂ) k).im)
            (deriv (fun u ↦ w u k) z).im z.re :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.re hcomp
        have h0_der : HasDerivAt (fun t : ℝ ↦ (w (t : ℂ) k).im) 0 z.re :=
          (hasDerivAt_const z.re (0 : ℝ)).congr_of_eventuallyEq hreal_ev
        have heq := him_der.unique h0_der
        rwa [deriv_pi_apply (fun j ↦ (hzan j).differentiableAt) k]
      have hsum_w : (∑ k : Fin 3, (w z k) ^ 2) = (normSq3 (w z) : ℂ) := by
        rw [normSq3, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : w z k = ((w z k).re : ℂ) := Complex.ext rfl (by simp [hreal_w k])
        conv_lhs => rw [hk]
        conv_rhs => rw [hk]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
      have hwedge_im : ∀ k : Fin 3, (wedge3 (w z) (deriv w z) k).im = 0 := fun k ↦ by
        fin_cases k <;>
          simp [wedge3_eq, Complex.mul_im, hreal_w, hreal_dw]
      have hsum_wedge : (∑ k : Fin 3, (wedge3 (w z) (deriv w z) k) ^ 2) =
          (normSq3 (wedge3 (w z) (deriv w z)) : ℂ) := by
        rw [normSq3, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : wedge3 (w z) (deriv w z) k = ((wedge3 (w z) (deriv w z) k).re : ℂ) :=
          Complex.ext rfl (by simp [hwedge_im k])
        conv_lhs => rw [hk]
        conv_rhs => rw [hk]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
      have hnw_ne : (normSq3 (w z) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (normSq3_pos hwz_ne).ne'
      have hnw2_ne : (normSq3 (wedge3 (w z) (deriv w z)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (normSq3_pos ((wedge3_ne_zero_iff_linearIndependent _ _).mpr hli_z)).ne'
      unfold secantRealRatio H
      rw [hsum_w, hsum_wedge, hS₁z, hS₂z]
      have hdet_half : det3C (w z) (deriv w z) ((1 / 2 : ℂ) • deriv (deriv w) z) =
          (1 / 2 : ℂ) * det3C (w z) (deriv w z) (deriv (deriv w) z) := by
        simp only [det3C_eq, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdet_half]
      field_simp [hnw_ne, hnw2_ne]
  · intro hdet0
    let N : ℂ → ℂ := fun z ↦ det3C (w z) (deriv w z) (S₂ z)
    let P : ℂ → ℂ := fun z ↦ (-2 * Complex.I) / (normSq3 (wedge3 (w z) (S₁ z)) : ℂ)
    have hH_eq : H = fun z ↦ P z * N z := by
      ext z; simp only [H, P, N]; ring
    rw [hH_eq]
    have hP_cont : ContinuousAt P 0 := continuousAt_const.div hden_cont hden0_ne
    have hN0 : N 0 = 0 := by
      simp only [N, hS₂_0, det3C_eq, Pi.smul_apply, smul_eq_mul]
      have h0 := hdet0
      simp only [det3C_eq] at h0
      linear_combination (1 / 2 : ℂ) * h0
    have hfd_w : ∀ k : Fin 3, HasFDerivAt (fun z ↦ w z k)
        ((deriv w 0 k) • ContinuousLinearMap.id ℝ ℂ) 0 := fun k ↦ by
      have hd : HasDerivAt (fun z ↦ w z k) (deriv w 0 k) 0 := by
        rw [← hd1_eq k]; exact (hw_an k).differentiableAt.hasDerivAt
      convert hd.hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hfd_dw : ∀ k : Fin 3, HasFDerivAt (fun z ↦ deriv w z k)
        ((deriv (deriv w) 0 k) • ContinuousLinearMap.id ℝ ℂ) 0 := fun k ↦ by
      have hd : HasDerivAt (fun z ↦ deriv w z k) (deriv (deriv w) 0 k) 0 := by
        rw [deriv_pi_apply (fun j ↦ (hdw_an j).differentiableAt) k]
        exact (hdw_an k).differentiableAt.hasDerivAt
      convert hd.hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hfd_S₂ : ∀ k : Fin 3, HasFDerivAt (S₂c k)
        (((1 / 6 : ℂ) * deriv (deriv (deriv w)) 0 k) • conjAddTwoId) 0 := fun k ↦ by
      rw [← hd3_eq k]; exact hS₂_fd k
    have hfd_N : HasFDerivAt N
        (((1 / 6 : ℂ) * det3C (w 0) (deriv w 0) (deriv (deriv (deriv w)) 0)) •
          conjAddTwoId) 0 := by
      have hterm := fun (i j l : Fin 3) ↦
        (hfd_w i).mul (((hfd_dw j).mul (hfd_S₂ l)).sub ((hfd_dw l).mul (hfd_S₂ j)))
      have hN_fd := ((hterm 0 1 2).sub (hterm 1 0 2)).add (hterm 2 0 1)
      have hs0 : S₂c 0 0 = (1 / 2 : ℂ) * deriv (deriv w) 0 0 :=
        (hS₂0 0).trans (by rw [hd2_eq 0])
      have hs1 : S₂c 1 0 = (1 / 2 : ℂ) * deriv (deriv w) 0 1 :=
        (hS₂0 1).trans (by rw [hd2_eq 1])
      have hs2 : S₂c 2 0 = (1 / 2 : ℂ) * deriv (deriv w) 0 2 :=
        (hS₂0 2).trans (by rw [hd2_eq 2])
      have hN_eq : N = (fun z ↦ w z 0) * ((fun z ↦ deriv w z 1) * S₂c 2 -
          (fun z ↦ deriv w z 2) * S₂c 1) -
          (fun z ↦ w z 1) * ((fun z ↦ deriv w z 0) * S₂c 2 -
          (fun z ↦ deriv w z 2) * S₂c 0) +
          (fun z ↦ w z 2) * ((fun z ↦ deriv w z 0) * S₂c 1 -
          (fun z ↦ deriv w z 1) * S₂c 0) := by
        ext z; simp [N, det3C_eq, S₂]
      rw [hN_eq]
      convert hN_fd using 1
      ext z
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Pi.mul_apply, Pi.sub_apply, det3C_eq, hs0, hs1, hs2]
      ring
    have hmul := hasFDerivAt_mul_of_zero hP_cont hN0 hfd_N
    convert hmul using 1
    ext z
    simp only [P, hS₁_0, smul_apply, smul_eq_mul]
    ring

/-- Uniform real-analytic expansion of `secantRaw ℓ` around a real-symmetric analytic branch `w`:
`secantRaw ℓ (w z) (deriv w z) = conj (ℓ (w z)) * H z` for `z.im ≠ 0` and
`secantRealVal ℓ (w z) (deriv w z) (deriv (deriv w) z) = conj (ℓ (w z)) * H z` for `z.im = 0`,
derived from `real_analytic_secantRatio_expansion`. -/
theorem real_analytic_secantRaw_expansion (ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) {w : ℂ → Fin 3 → ℂ}
    (hw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0)
    (hw0_ne : w 0 ≠ 0)
    (hli : LinearIndependent ℂ ![w 0, deriv w 0])
    (hconj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, w (conj z) k = conj (w z k)) :
    ∃ H : ℂ → ℂ,
      ContinuousAt H 0 ∧
      H 0 = -Complex.I * det3C (w 0) (deriv w 0) (deriv (deriv w) 0) /
        (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        (z.im ≠ 0 → secantRaw ℓ (w z) (deriv w z) = conj (ℓ (w z)) * H z) ∧
        (z.im = 0 →
          secantRealVal ℓ (w z) (deriv w z) (deriv (deriv w) z) = conj (ℓ (w z)) * H z)) ∧
      (det3C (w 0) (deriv w 0) (deriv (deriv w) 0) = 0 →
        HasFDerivAt H
          (((-Complex.I / 3) *
            det3C (w 0) (deriv w 0) (deriv (deriv (deriv w)) 0) /
            (normSq3 (wedge3 (w 0) (deriv w 0)) : ℂ)) • conjAddTwoId) 0) := by
  obtain ⟨H, hH_cont, hH0, hH_ev, hH_fd⟩ :=
    real_analytic_secantRatio_expansion hw_an hw0_ne hli hconj
  refine ⟨H, hH_cont, hH0, ?_, hH_fd⟩
  filter_upwards [hH_ev] with z hz
  refine ⟨fun him ↦ ?_, fun him0 ↦ ?_⟩
  · rw [secantRaw_eq, hz.1 him]
  · rw [secantRealVal_eq, hz.2 him0]

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
