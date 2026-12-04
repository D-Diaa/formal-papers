module

public import PaperLib.Analysis.Complex.PickInterpolation.Basic

import PaperLib.Analysis.SeveralComplexVariablesDbar.RangeNormalFamily
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Admissible Kernels and the $\Psi$-Schur–Agler Class

This module develops the $\Psi$-Schur–Agler theory on domains in complex normed spaces:
1. **Admissible kernels and $\Psi$-Schur–Agler class**: `PaperLib.Complex.IsAdmissibleKernel` and
   `PaperLib.Complex.schurAglerClass` on an arbitrary subset `Ω : Set E` for any family
   `Ψ : Set (E → ℂ)` of test functions, together with cone closure properties, point-mass
   admissible kernels (`PaperLib.Complex.isAdmissibleKernel_pointMass`), and unimodular constants.
2. **Finite-set Agler decomposition and unitary colligation realization**: Montel compactness of
   pointed test-function evaluations (`PaperLib.Complex.isCompact_pointedEvalSet`), Carathéodory
   and Hahn–Banach proper-cone separation producing a finite Agler kernel decomposition, and
   unitary colligation transfer-function realization
   (`PaperLib.Complex.exists_holomorphic_interpolant_of_pointed_admissible`).
3. **Pointed Schur–Agler equality**: identification of the pointed $\Psi$-Schur–Agler class with
   `𝒪(Ω, closedBall 0 1)` (`PaperLib.Complex.schurAglerClass_pointed_eq`).

## Main definitions

* `PaperLib.Complex.IsAdmissibleKernel`: `Ψ`-admissibility of a kernel `Γ : E → E → ℂ` on `Ω`.
* `PaperLib.Complex.schurAglerClass`: the `Ψ`-Schur–Agler class `𝒮_Ψ(Ω)`.

## Main results

* `PaperLib.Complex.isAdmissibleKernel_def`, `PaperLib.Complex.isAdmissibleKernel_iff`,
  `PaperLib.Complex.IsAdmissibleKernel.zero`, `PaperLib.Complex.IsAdmissibleKernel.add`,
  `PaperLib.Complex.IsAdmissibleKernel.smul`, `PaperLib.Complex.isAdmissibleKernel_pointMass`.
* `PaperLib.Complex.schurAglerClass_def`, `PaperLib.Complex.mem_schurAglerClass_iff`,
  `PaperLib.Complex.subset_schurAglerClass`, `PaperLib.Complex.const_circle_mem_schurAglerClass`.
* `PaperLib.Complex.isCompact_pointedEvalSet`,
  `PaperLib.Complex.exists_holomorphic_interpolant_of_pointed_admissible`.
* `PaperLib.Complex.schurAglerClass_pointed_eq`.

## References

* J. Agler and J. E. McCarthy, *Pick Interpolation and Hilbert Function Spaces*, Graduate Studies
  in Mathematics 44, AMS, 2002, DOI: 10.1090/gsm/044.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, DOI: 10.1017/cbo9781316219232.
* S. McCullough, *The Local de Branges–Rovnyak Construction and Complete Nevanlinna–Pick Kernels*,
  in *Algebraic Methods in Operator Theory*, Birkhäuser Boston, 1994, 15–24,
  DOI: 10.1007/978-1-4612-0255-4_3.
* D. Sarason, *Generalized Interpolation in $H^\infty$*, Trans. Amer. Math. Soc. 127 (1967),
  179–203, DOI: 10.2307/1994641.
* N. Aronszajn, *Theory of reproducing kernels*, Trans. Amer. Math. Soc. 68 (1950), 337–404,
  DOI: 10.1090/s0002-9947-1950-0051437-7.
-/

public section

open Complex Filter Function Matrix Metric Set Topology ContinuousLinearMap
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.Complex

/-! ### 1. Admissible kernels and the $\Psi$-Schur–Agler class -/

section AdmissibleAndClass

/-- A kernel `Γ : E → E → ℂ` on `Ω : Set E` is **$\Psi$-admissible** with respect to a
test-function family `Ψ : Set (E → ℂ)` if on every finite tuple `x : Fin k → E` in `Ω`, both the
Gram matrix `(Γ (x a) (x b))` and the Schur-multiplied matrices
`((1 - ψ (x a) * conj (ψ (x b))) * Γ (x a) (x b))` for `ψ ∈ Ψ` are positive semidefinite. -/
def IsAdmissibleKernel {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ)) (Γ : E → E → ℂ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → E), (∀ a, x a ∈ Ω) →
    (Matrix.of fun a b ↦ Γ (x a) (x b)).PosSemidef ∧
      ∀ ψ ∈ Ψ,
        (Matrix.of fun a b ↦ (1 - ψ (x a) * starRingEnd ℂ (ψ (x b))) * Γ (x a) (x b)).PosSemidef

/-- Definitional unfolding of `PaperLib.Complex.IsAdmissibleKernel`. -/
lemma isAdmissibleKernel_def {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ)) (Γ : E → E → ℂ) :
    IsAdmissibleKernel Ω Ψ Γ =
      (∀ (k : ℕ) (x : Fin k → E), (∀ a, x a ∈ Ω) →
        (Matrix.of fun a b ↦ Γ (x a) (x b)).PosSemidef ∧
          ∀ ψ ∈ Ψ,
            (Matrix.of fun a b ↦
              (1 - ψ (x a) * starRingEnd ℂ (ψ (x b))) * Γ (x a) (x b)).PosSemidef) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Complex.IsAdmissibleKernel`. -/
lemma isAdmissibleKernel_iff {E : Type*} {Ω : Set E} {Ψ : Set (E → ℂ)} {Γ : E → E → ℂ} :
    IsAdmissibleKernel Ω Ψ Γ ↔
      ∀ (k : ℕ) (x : Fin k → E), (∀ a, x a ∈ Ω) →
        (Matrix.of fun a b ↦ Γ (x a) (x b)).PosSemidef ∧
          ∀ ψ ∈ Ψ,
            (Matrix.of fun a b ↦
              (1 - ψ (x a) * starRingEnd ℂ (ψ (x b))) * Γ (x a) (x b)).PosSemidef := by
  rfl

/-- The zero kernel is `Ψ`-admissible. -/
theorem IsAdmissibleKernel.zero {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ)) :
    IsAdmissibleKernel Ω Ψ 0 := by
  intro k x _
  refine ⟨?_, fun ψ _ ↦ ?_⟩ <;> convert Matrix.PosSemidef.zero <;> ext a b <;> simp

/-- The sum of two `Ψ`-admissible kernels is `Ψ`-admissible. -/
theorem IsAdmissibleKernel.add {E : Type*} {Ω : Set E} {Ψ : Set (E → ℂ)} {Γ₁ Γ₂ : E → E → ℂ}
    (h₁ : IsAdmissibleKernel Ω Ψ Γ₁) (h₂ : IsAdmissibleKernel Ω Ψ Γ₂) :
    IsAdmissibleKernel Ω Ψ (Γ₁ + Γ₂) := by
  intro k x hx
  refine ⟨?_, fun ψ hψ ↦ ?_⟩
  · convert (h₁ k x hx).1.add (h₂ k x hx).1 using 1; ext a b; simp
  · convert ((h₁ k x hx).2 ψ hψ).add ((h₂ k x hx).2 ψ hψ) using 1; ext a b; simp [mul_add]

/-- Scaling a `Ψ`-admissible kernel by a nonnegative real scalar preserves admissibility. -/
theorem IsAdmissibleKernel.smul {E : Type*} {Ω : Set E} {Ψ : Set (E → ℂ)} {c : ℝ} (hc : 0 ≤ c)
    {Γ : E → E → ℂ} (hΓ : IsAdmissibleKernel Ω Ψ Γ) :
    IsAdmissibleKernel Ω Ψ (fun x y ↦ (c : ℂ) * Γ x y) := by
  intro k x hx
  have hc' : (0 : ℂ) ≤ (c : ℂ) := Complex.nonneg_iff.mpr ⟨hc, rfl⟩
  refine ⟨?_, fun ψ hψ ↦ ?_⟩
  · convert (hΓ k x hx).1.smul hc' using 1
    ext a b; simp [smul_eq_mul]
  · convert ((hΓ k x hx).2 ψ hψ).smul hc' using 1
    ext a b; simp [smul_eq_mul]; ring

private lemma posSemidef_rankOne_vec {n : ℕ} (v : Fin n → ℂ) :
    (Matrix.of fun a b ↦ star (v a) * v b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext a b; simp [mul_comm]) fun y ↦ ?_
  have hsum : star y ⬝ᵥ (Matrix.of fun a b ↦ star (v a) * v b) *ᵥ y =
      star (∑ a, v a * y a) * (∑ a, v a * y a) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; exact star_mul_self_nonneg _

/-- The rank-one point-mass kernel supported at `(p, p)` is `Ψ`-admissible whenever every
`ψ ∈ Ψ` satisfies `‖ψ p‖ ≤ 1`. -/
theorem isAdmissibleKernel_pointMass {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ))
    {p : E} (hp : ∀ ψ ∈ Ψ, ‖ψ p‖ ≤ 1) :
    IsAdmissibleKernel Ω Ψ (fun x y ↦ Set.indicator {(p, p)} (fun _ ↦ (1 : ℂ)) (x, y)) := by
  classical
  intro k x _
  refine ⟨?_, fun ψ hψ ↦ ?_⟩
  · convert posSemidef_rankOne_vec (fun a : Fin k ↦ if x a = p then (1 : ℂ) else 0) using 1
    ext a b; by_cases ha : x a = p <;> by_cases hb : x b = p <;> simp [ha, hb]
  · let r : ℝ := Real.sqrt (1 - ‖ψ p‖ ^ 2)
    have hr_sq : ((r : ℂ)) * (r : ℂ) = 1 - ψ p * starRingEnd ℂ (ψ p) := by
      have h1 : 0 ≤ 1 - ‖ψ p‖ ^ 2 := by nlinarith [hp ψ hψ, norm_nonneg (ψ p)]
      have h2 : 1 - ψ p * starRingEnd ℂ (ψ p) = ((1 - ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1, h2]
    convert posSemidef_rankOne_vec (fun a : Fin k ↦ if x a = p then (r : ℂ) else 0) using 1
    ext a b; by_cases ha : x a = p <;> by_cases hb : x b = p <;> simp [ha, hb, hr_sq]

/-- The **$\Psi$-Schur–Agler class** `𝒮_Ψ(Ω)` consisting of functions `f : E → ℂ` for which
`((1 - f (x a) * conj (f (x b))) * Γ (x a) (x b))` is positive semidefinite for every
`Ψ`-admissible kernel `Γ` and every finite tuple `x` in `Ω`. -/
def schurAglerClass {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ)) : Set (E → ℂ) :=
  {f | ∀ Γ, IsAdmissibleKernel Ω Ψ Γ → ∀ (k : ℕ) (x : Fin k → E), (∀ a, x a ∈ Ω) →
    (Matrix.of fun a b ↦ (1 - f (x a) * starRingEnd ℂ (f (x b))) * Γ (x a) (x b)).PosSemidef}

/-- Definitional unfolding of `PaperLib.Complex.schurAglerClass`. -/
lemma schurAglerClass_def {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ)) :
    schurAglerClass Ω Ψ =
      {f | ∀ Γ, IsAdmissibleKernel Ω Ψ Γ → ∀ (k : ℕ) (x : Fin k → E), (∀ a, x a ∈ Ω) →
        (Matrix.of fun a b ↦
          (1 - f (x a) * starRingEnd ℂ (f (x b))) * Γ (x a) (x b)).PosSemidef} := by
  rfl

/-- Logical equivalence unfolding membership in `PaperLib.Complex.schurAglerClass`. -/
lemma mem_schurAglerClass_iff {E : Type*} {Ω : Set E} {Ψ : Set (E → ℂ)} {f : E → ℂ} :
    f ∈ schurAglerClass Ω Ψ ↔
      ∀ Γ, IsAdmissibleKernel Ω Ψ Γ → ∀ (k : ℕ) (x : Fin k → E), (∀ a, x a ∈ Ω) →
        (Matrix.of fun a b ↦
          (1 - f (x a) * starRingEnd ℂ (f (x b))) * Γ (x a) (x b)).PosSemidef := by
  rfl

/-- Every test function in `Ψ` belongs to `PaperLib.Complex.schurAglerClass Ω Ψ`. -/
theorem subset_schurAglerClass {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ)) :
    Ψ ⊆ schurAglerClass Ω Ψ :=
  fun _ hψ _ hΓ k x hx ↦ (hΓ k x hx).2 _ hψ

/-- Every unimodular constant function belongs to `PaperLib.Complex.schurAglerClass Ω Ψ`. -/
theorem const_circle_mem_schurAglerClass {E : Type*} (Ω : Set E) (Ψ : Set (E → ℂ))
    {c : ℂ} (hc : ‖c‖ = 1) : (fun _ : E ↦ c) ∈ schurAglerClass Ω Ψ := by
  intro Γ _ k x _
  have hcc : 1 - c * starRingEnd ℂ c = 0 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  convert Matrix.PosSemidef.zero using 1; ext a b; simp [hcc]

end AdmissibleAndClass

/-! ### 2. Finite-set Agler decomposition and unitary colligation realization -/

section AglerAndColligation

private lemma exists_holomorphic_subseq_limit_sa {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {h : ℕ → E → ℂ} (hh_holo : ∀ n, DifferentiableOn ℂ (h n) Ω)
    (hh_maps : ∀ n, MapsTo (h n) Ω (Metric.closedBall (0 : ℂ) 1)) :
    ∃ (δ : ℕ → ℕ) (f : E → ℂ), StrictMono δ ∧ DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ Ω, Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (f z)) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨D, hD_open, hD_cpt, hD_sub, hD_union⟩ :
      ∃ D : ℕ → Set E, (∀ k, IsOpen (D k)) ∧ (∀ k, IsCompact (closure (D k))) ∧
        (∀ k, closure (D k) ⊆ Ω) ∧ (⋃ k, D k) = Ω := by
    by_cases hUc : Ωᶜ.Nonempty
    · let D : ℕ → Set E := fun k ↦
        Ω ∩ {z : E | ‖z‖ < (k : ℝ) + 1} ∩ {z : E | ((k : ℝ) + 1)⁻¹ < Metric.infDist z Ωᶜ}
      refine ⟨D, fun k ↦ (hΩ.inter (isOpen_lt continuous_norm continuous_const)).inter
          (isOpen_lt continuous_const (Metric.continuous_infDist_pt Ωᶜ)),
        fun k ↦ (isBounded_ball (x := (0 : E)) (r := (k : ℝ) + 1) |>.subset
          fun _ (hz : _ ∈ D k) ↦ mem_ball_zero_iff.mpr hz.1.2).isCompact_closure,
        fun k z hz ↦ ?_, ?_⟩
      · have hsub : closure (D k) ⊆ {z : E | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z Ωᶜ} :=
          closure_minimal (fun _ hw ↦
            (show ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist _ Ωᶜ from LT.lt.le hw.2))
            (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ))
        exact not_not.mp ((hΩ.isClosed_compl.notMem_iff_infDist_pos hUc).mpr
          (lt_of_lt_of_le (by positivity) (hsub hz)))
      · ext z; simp only [D, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun ⟨_, ⟨hzΩ, _⟩, _⟩ ↦ hzΩ, fun hzΩ ↦ ?_⟩
        have hpos := (hΩ.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not.mpr hzΩ)
        obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖z‖
        obtain ⟨k₂, hk₂⟩ := exists_nat_gt (Metric.infDist z Ωᶜ)⁻¹
        let k := max k₁ k₂
        have hk1 : ‖z‖ < (k : ℝ) + 1 :=
          hk₁.trans_le (by exact_mod_cast (le_max_left k₁ k₂).trans (Nat.le_succ k))
        have hk2 : (Metric.infDist z Ωᶜ)⁻¹ < (k : ℝ) + 1 :=
          hk₂.trans_le (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ k))
        exact ⟨k, ⟨hzΩ, hk1⟩, (inv_lt_comm₀ hpos (by positivity)).mp hk2⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; subst hUc
      refine ⟨fun k ↦ Metric.ball (0 : E) ((k : ℝ) + 1), fun _ ↦ isOpen_ball,
        fun _ ↦ isBounded_ball.isCompact_closure, fun _ ↦ subset_univ _, ?_⟩
      ext z; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖; exact ⟨k, hk.trans (by linarith)⟩
  have hstep (j : ℕ) (α : ℕ → ℕ) :=
    exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic (hD_open j) hΩ (hD_cpt j)
      (hD_sub j) (fun r ↦ hh_holo (α r))
      (fun r z hz ↦ mem_closedBall_zero_iff.mp (hh_maps (α r) hz))
  let stepθ (j : ℕ) (α : ℕ → ℕ) := Classical.choose (hstep j α)
  have hspec (j : ℕ) (α : ℕ → ℕ) := Classical.choose_spec (Classical.choose_spec (hstep j α))
  let seq : ℕ → { α : ℕ → ℕ // StrictMono α } := Nat.rec ⟨stepθ 0 id, (hspec 0 id).1⟩
    fun j prev ↦ ⟨prev.1 ∘ stepθ (j + 1) prev.1, prev.2.comp (hspec (j + 1) prev.1).1⟩
  let g : ℕ → E → ℂ := fun j ↦ Nat.casesOn j (Classical.choose (Classical.choose_spec (hstep 0 id)))
    fun m ↦ Classical.choose (Classical.choose_spec (hstep (m + 1) (seq m).1))
  have hφ_subseq (j m : ℕ) (hjm : j ≤ m) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq m).1 = (seq j).1 ∘ ψ := by
    induction hjm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ψ₁, hψ₁, h1⟩ := ih
      exact ⟨ψ₁ ∘ stepθ (m + 1) (seq m).1, hψ₁.comp (hspec (m + 1) (seq m).1).1,
        by change (seq m).1 ∘ stepθ (m + 1) (seq m).1 = _; rw [h1]; rfl⟩
  let δ : ℕ → ℕ := fun k ↦ (seq k).1 k
  have hδ_strict : StrictMono δ := fun a b hab ↦
    let ⟨ψ, hψ, heq⟩ := hφ_subseq a b hab.le
    ((seq a).2 hab).trans_le (((seq a).2.monotone (hψ.id_le b)).trans_eq (congrFun heq b).symm)
  have hδ_tendsto (j : ℕ) (z : E) (hz : z ∈ D j) :
      Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (g j z)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hunif : TendstoUniformlyOn (fun r ↦ h ((seq j).1 r)) (g j) atTop (D j) := by
      cases j <;> exact (hspec _ _).2.2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hunif.tendsto_at hz) ε hε
    refine ⟨max j N, fun k hk ↦ ?_⟩
    obtain ⟨ψ, hψ, heq⟩ := hφ_subseq j k (le_of_max_le_left hk)
    exact (congrArg (fun n ↦ dist (h n z) (g j z)) (congrFun heq k)).trans_lt
      (hN (ψ k) ((le_of_max_le_right hk).trans (hψ.id_le k)))
  let f : E → ℂ := fun z ↦ limUnder atTop (fun k ↦ h (δ k) z)
  have hf_eq (j : ℕ) : Set.EqOn f (g j) (D j) := fun z hz ↦ (hδ_tendsto j z hz).limUnder_eq
  have hf_tendsto (z : E) (hz : z ∈ Ω) : Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (f z)) := by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz)
    simpa [hf_eq j hzj] using hδ_tendsto j z hzj
  refine ⟨δ, f, hδ_strict, fun z hz ↦ ?_, fun z hz ↦ mem_closedBall_zero_iff.mpr
    (le_of_tendsto (hf_tendsto z hz).norm (Eventually.of_forall fun k ↦
      mem_closedBall_zero_iff.mp (hh_maps (δ k) hz))), hf_tendsto⟩
  obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz)
  have hg_holo : DifferentiableOn ℂ (g j) (D j) := by cases j <;> exact (hspec _ _).2.1
  exact (((hg_holo.differentiableAt ((hD_open j).mem_nhds hzj)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem ((hD_open j).mem_nhds hzj) fun w hw ↦ hf_eq j hw)
    ).differentiableWithinAt)

/-- **Montel compactness of pointed test-function evaluations**: on a preconnected open domain
`Ω ⊆ E` (`[FiniteDimensional ℂ E]`) with basepoint `z₀ ∈ Ω`, the evaluation image of
`{ψ : E → ℂ | DifferentiableOn ℂ ψ Ω ∧ MapsTo ψ Ω (Metric.ball 0 1) ∧ ψ z₀ = 0}` at any finite
tuple `z : ι → E` in `Ω` is compact in `ι → ℂ`. -/
theorem isCompact_pointedEvalSet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Finite ι] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω) {z : ι → E} (hz : ∀ i, z i ∈ Ω) :
    IsCompact {u : ι → ℂ | ∃ ψ : E → ℂ, DifferentiableOn ℂ ψ Ω ∧
      MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) ∧ ψ z₀ = 0 ∧ ∀ i, ψ (z i) = u i} := by
  have : Fintype ι := Fintype.ofFinite ι
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1)
    (isClosed_of_closure_subset fun v hv ↦ ?_)
    (by rintro u ⟨ψ, _, hmaps, _, hψz⟩ i _
        exact mem_closedBall_zero_iff.mpr (hψz i ▸ (mem_ball_zero_iff.mp (hmaps (hz i))).le))
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  choose ψ hψ_holo hψ_ball hψ_z0 hψ_val using hu
  obtain ⟨δ, f, hδ_strict, hf_holo, hf_cl, hf_tendsto⟩ :=
    exists_holomorphic_subseq_limit_sa hΩ_open hψ_holo
      fun k x hx ↦ ball_subset_closedBall (hψ_ball k hx)
  have hfz0 : f z₀ = 0 := by
    have h1 := hf_tendsto z₀ hz₀; simp only [hψ_z0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hf_ball : MapsTo f Ω (Metric.ball (0 : ℂ) 1) := by
    rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hΩ_open hΩ_conn hf_holo hf_cl with
      hb | ⟨c, hc, heq⟩
    · exact hb
    · exfalso; have : ‖f z₀‖ = 1 := by rw [heq hz₀, Function.const_apply, hc]
      simp [hfz0] at this
  refine ⟨f, hf_holo, hf_ball, hfz0, fun i ↦ ?_⟩
  have hpi := (tendsto_pi_nhds.mp hlim i).comp hδ_strict.tendsto_atTop
  exact tendsto_nhds_unique (hf_tendsto (z i) (hz i))
    (by simpa [Function.comp_def, hψ_val] using hpi)

private lemma exists_hermitian_re_trace_eq_sa {n : ℕ}
    (f : StrongDual ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ))) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
      ∀ Y : selfAdjoint (Matrix (Fin n) (Fin n) ℂ),
        RCLike.re (H * (Y : Matrix (Fin n) (Fin n) ℂ)).trace = f Y := by
  classical
  let bM (a b : Fin n) (c : ℂ) := Matrix.of fun i j ↦ if i = a ∧ j = b then c else 0
  let E_re (a b : Fin n) : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨bM a b 1 + bM b a 1, by
      change star (bM a b 1 + bM b a 1) = _; rw [Matrix.star_eq_conjTranspose]; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, bM, Matrix.of_apply]
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        by_cases hi' : i = b <;> by_cases hj' : j = a <;> simp_all [add_comm]⟩
  let E_im (a b : Fin n) : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨bM a b I + bM b a (-I), by
      change star (bM a b I + bM b a (-I)) = _; rw [Matrix.star_eq_conjTranspose]; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, bM, Matrix.of_apply, RCLike.star_def]
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        by_cases hi' : i = b <;> by_cases hj' : j = a <;> simp_all [conj_I, add_comm]⟩
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦
    ((1 / 2 : ℝ) * f (E_re a b) : ℂ) + I * ((1 / 2 : ℝ) * f (E_im a b) : ℂ)
  have hEre_symm (a b : Fin n) : E_re b a = E_re a b := by ext i j; simp [E_re, add_comm]
  have hEim_neg (a b : Fin n) : E_im b a = -E_im a b := by
    ext i j; simp only [E_im, AddSubgroup.coe_neg, Matrix.add_apply, Matrix.neg_apply, bM,
      Matrix.of_apply]
    by_cases h1 : i = b ∧ j = a <;> by_cases h2 : i = a ∧ j = b <;>
      simp [h1, h2, and_comm, eq_comm] <;> split_ifs <;> ring
  refine ⟨H, by ext a b; simp [H, conj_I, hEre_symm a b, hEim_neg a b], fun Y ↦ ?_⟩
  have hY_herm := Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
  have hre (a b : Fin n) : (Y.1 b a).re = (Y.1 a b).re := by
    simpa using (congrArg Complex.re (hY_herm.apply b a)).symm
  have him (a b : Fin n) : (Y.1 b a).im = -(Y.1 a b).im := by
    simpa using (congrArg Complex.im (hY_herm.apply b a)).symm
  have hY_decomp : Y = ∑ a : Fin n, ∑ b : Fin n,
      (1 / 2 : ℝ) • ((Y.1 a b).re • E_re a b + (Y.1 a b).im • E_im a b) := by
    apply Subtype.ext; ext i j
    have hcoe : ∀ (s : Finset (Fin n)) (g : Fin n → selfAdjoint (Matrix (Fin n) (Fin n) ℂ)),
        ((∑ x ∈ s, g x : selfAdjoint _) : Matrix (Fin n) (Fin n) ℂ) =
          ∑ x ∈ s, (g x : Matrix (Fin n) (Fin n) ℂ) :=
      fun s g ↦ map_sum (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)).subtype g s
    simp only [hcoe, AddSubgroup.coe_add, selfAdjoint.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.add_apply, E_re, E_im, bM, Matrix.of_apply, Complex.real_smul]
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, mul_ite, mul_zero, ite_and, one_div,
      ofReal_inv, ofReal_ofNat, mul_one, mul_neg, Finset.sum_ite_irrel, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
    apply Complex.ext <;> simp [hre j i, him j i] <;> ring
  conv_rhs => rw [hY_decomp]
  simp only [map_sum, map_smul, map_add, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [H, RCLike.re_to_complex, hre a b, him a b]; ring

private lemma exists_pointed_agler_decomposition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω) {n : ℕ} {z : Fin n → E}
    (hz : ∀ i, z i ∈ Ω) (hinj : Function.Injective z) {w : Fin n → ℂ}
    (hw : ∀ Γ, IsAdmissibleKernel Ω {ψ : E → ℂ | DifferentiableOn ℂ ψ Ω ∧
        MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) ∧ ψ z₀ = 0} Γ →
      (Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * Γ (z i) (z j)).PosSemidef) :
    ∃ (m : ℕ) (ψ : Fin m → E → ℂ) (Γ : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ j, DifferentiableOn ℂ (ψ j) Ω ∧ MapsTo (ψ j) Ω (Metric.ball (0 : ℂ) 1) ∧ ψ j z₀ = 0) ∧
      (∀ j, (Γ j).PosSemidef) ∧
      ∀ a b : Fin n,
        1 - w a * starRingEnd ℂ (w b) =
          ∑ j, (1 - ψ j (z a) * starRingEnd ℂ (ψ j (z b))) * Γ j a b := by
  classical
  open scoped Matrix.Norms.L2Operator in
  by_cases hn : n = 0
  · subst hn; exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun a ↦ a.elim0⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have : NeZero n := ⟨hn⟩
  let Ψ : Set (E → ℂ) := {ψ : E → ℂ | DifferentiableOn ℂ ψ Ω ∧
    MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) ∧ ψ z₀ = 0}
  let Ψ_z : Set (Fin n → ℂ) := {u : Fin n → ℂ | ∃ ψ ∈ Ψ, ∀ i, ψ (z i) = u i}
  have hΨ_z_cpt : IsCompact Ψ_z := by
    simpa [Ψ, Ψ_z, and_assoc] using isCompact_pointedEvalSet hΩ_open hΩ_conn hz₀ hz
  have hΨ_z_ne : Ψ_z.Nonempty := ⟨0, fun _ ↦ 0,
    ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, rfl⟩, fun _ ↦ rfl⟩
  obtain ⟨r, hr0, hr1, hΨ_z_le⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ u ∈ Ψ_z, ∀ a, ‖u a‖ ≤ r := by
    have ha_bd (a : Fin n) : ∃ r_a : ℝ, 0 ≤ r_a ∧ r_a < 1 ∧ ∀ u ∈ Ψ_z, ‖u a‖ ≤ r_a := by
      obtain ⟨u_a, hu_a, hmax⟩ := hΨ_z_cpt.exists_isMaxOn hΨ_z_ne
        (continuous_norm.comp (continuous_apply a)).continuousOn
      obtain ⟨ψ, hψ, hψ_eq⟩ := hu_a
      exact ⟨‖u_a a‖, norm_nonneg _, hψ_eq a ▸ mem_ball_zero_iff.mp (hψ.2.1 (hz a)),
        fun u hu ↦ hmax hu⟩
    choose ra hra0 hra1 hra_le using ha_bd
    refine ⟨Finset.univ.sup' Finset.univ_nonempty ra,
      (hra0 ⟨0, hn_pos⟩).trans (Finset.le_sup' ra (Finset.mem_univ ⟨0, hn_pos⟩)),
      (Finset.sup'_lt_iff _).mpr fun a _ ↦ hra1 a,
      fun u hu a ↦ (hra_le a u hu).trans (Finset.le_sup' ra (Finset.mem_univ a))⟩
  let V := selfAdjoint (Matrix (Fin n) (Fin n) ℂ)
  let mkGen (u : Fin n → ℂ) (v : EuclideanSpace ℂ (Fin n)) : V :=
    ⟨Matrix.of fun a b ↦ (1 - u a * starRingEnd ℂ (u b)) * (star (v.ofLp a) * v.ofLp b), by
      ext a b; simp [mul_comm]⟩
  let G_set : Set V :=
    (fun p : (Fin n → ℂ) × EuclideanSpace ℂ (Fin n) ↦ mkGen p.1 p.2) ''
      (Ψ_z ×ˢ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
  have hG_cpt : IsCompact G_set :=
    (hΨ_z_cpt.prod (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1)).image
      (Continuous.subtype_mk (continuous_matrix fun a b ↦ by
        dsimp only [mkGen]; simp only [Matrix.of_apply]; fun_prop) _)
  have hG_ne : G_set.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hΨ_z_ne
    exact ⟨mkGen u₀ (EuclideanSpace.single ⟨0, hn_pos⟩ 1),
      ⟨u₀, EuclideanSpace.single ⟨0, hn_pos⟩ 1⟩, ⟨hu₀, by simp⟩, rfl⟩
  let coneSet : Set V :=
    {Y : V | ∃ (m : ℕ) (u : Fin m → Fin n → ℂ) (P : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ j, u j ∈ Ψ_z) ∧ (∀ j, (P j).PosSemidef) ∧
        (Y : Matrix (Fin n) (Fin n) ℂ) =
          ∑ j, (Matrix.of fun a b ↦ 1 - u j a * starRingEnd ℂ (u j b)) ⊙ P j}
  have hcoe_sum : ∀ {k : ℕ} (f : Fin k → V),
      ((∑ j, f j : V) : Matrix (Fin n) (Fin n) ℂ) = ∑ j, (f j : Matrix (Fin n) (Fin n) ℂ) :=
    fun f ↦ map_sum (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)).subtype f Finset.univ
  have hgen_mem_cone : ∀ {m : ℕ} {c : Fin m → ℝ} {G : Fin m → V},
      (∀ j, 0 ≤ c j) → (∀ j, G j ∈ G_set) → (∑ j, c j • G j) ∈ coneSet := by
    intro m c G hc hG
    choose p hp_mem hp_eq using hG
    refine ⟨m, fun j ↦ (p j).1,
      fun j ↦ ((c j : ℝ) : ℂ) • Matrix.of fun a b ↦ star ((p j).2.ofLp a) * (p j).2.ofLp b,
      fun j ↦ (hp_mem j).1,
      fun j ↦ (posSemidef_rankOne_vec (p j).2.ofLp).smul
        (Complex.nonneg_iff.mpr ⟨hc j, rfl⟩), ?_⟩
    rw [hcoe_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [selfAdjoint.val_smul, ← hp_eq j]; ext a b
    simp [mkGen, Matrix.hadamard_apply, Complex.real_smul]; ring
  have hcone_span : ∀ Y ∈ coneSet, ∃ (k : ℕ) (c : Fin k → ℝ) (G : Fin k → V),
      (∀ l, 0 ≤ c l) ∧ (∀ l, G l ∈ G_set) ∧ Y = ∑ l, c l • G l := by
    rintro Y ⟨m, u, P, hu, hP, hY⟩
    let B : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j ↦ CFC.sqrt (P j)
    have hB_herm (j : Fin m) : (B j).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (P j))).isHermitian
    have hB_sq (j : Fin m) : B j * B j = P j := CFC.sqrt_mul_sqrt_self (P j) (hP j).nonneg
    let vec (p : Fin m × Fin n) : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 fun a ↦ B p.1 p.2 a
    let e_fin : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
    let v_norm (p : Fin m × Fin n) : EuclideanSpace ℂ (Fin n) :=
      if vec p = 0 then EuclideanSpace.single ⟨0, hn_pos⟩ 1 else (‖vec p‖)⁻¹ • vec p
    refine ⟨m * n, fun idx ↦ ‖vec (e_fin idx)‖ ^ 2,
      fun idx ↦ mkGen (u (e_fin idx).1) (v_norm (e_fin idx)), fun _ ↦ sq_nonneg _, fun idx ↦ ?_, ?_⟩
    · refine ⟨(u (e_fin idx).1, v_norm (e_fin idx)), ⟨hu _, ?_⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm]; dsimp only [v_norm]; split_ifs with h0
      · simp
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · apply Subtype.ext
      rw [hY, hcoe_sum]
      have hsum_eq : (∑ idx : Fin (m * n),
            ((‖vec (e_fin idx)‖ ^ 2 • mkGen (u (e_fin idx).1) (v_norm (e_fin idx)) : V) :
              Matrix (Fin n) (Fin n) ℂ)) =
          ∑ p : Fin m × Fin n, (‖vec p‖ ^ 2 : ℝ) • (mkGen (u p.1) (v_norm p)).1 := by
        have h1 : (∑ idx : Fin (m * n),
              ((‖vec (e_fin idx)‖ ^ 2 • mkGen (u (e_fin idx).1) (v_norm (e_fin idx)) : V) :
                Matrix (Fin n) (Fin n) ℂ)) =
            ∑ idx : Fin (m * n),
              (‖vec (e_fin idx)‖ ^ 2 : ℝ) • (mkGen (u (e_fin idx).1) (v_norm (e_fin idx))).1 :=
          Finset.sum_congr rfl fun idx _ ↦ selfAdjoint.val_smul _ _
        rw [h1]
        exact Equiv.sum_comp e_fin fun p : Fin m × Fin n ↦
          (‖vec p‖ ^ 2 : ℝ) • (mkGen (u p.1) (v_norm p)).1
      rw [hsum_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext a b; simp only [Matrix.sum_apply, Matrix.hadamard_apply, Matrix.of_apply,
        Matrix.smul_apply, Complex.real_smul, mkGen]
      have hPab := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) (hB_sq j)
      rw [Matrix.mul_apply] at hPab
      rw [← hPab, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hherm : B j a l = star (B j l a) := by
        simpa [Matrix.conjTranspose_apply] using ((hB_herm j).apply a l).symm
      rw [hherm]; dsimp only [v_norm]; split_ifs with h0
      · have hzero : B j l a = 0 := congrFun (congrArg WithLp.ofLp h0) a
        have hn0 : ‖vec (j, l)‖ = 0 := by simp [h0]
        simp [hzero, hn0]
      · have hnn : ‖vec (j, l)‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        change (1 - u j a * starRingEnd ℂ (u j b)) * (starRingEnd ℂ (B j l a) * B j l b) =
          (‖vec (j, l)‖ ^ 2 : ℝ) * ((1 - u j a * starRingEnd ℂ (u j b)) *
            (starRingEnd ℂ ((‖vec (j, l)‖⁻¹ • vec (j, l)).ofLp a) *
              (‖vec (j, l)‖⁻¹ • vec (j, l)).ofLp b))
        simp only [PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, vec]
        simp only [vec] at hnn
        push_cast; field_simp [hnn]
  have hcone_closed : IsClosed coneSet := by
    rw [← isSeqClosed_iff_isClosed]; intro Y X hY hlim
    have : Module.Finite ℝ V :=
      Module.Finite.of_injective (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtype
        Subtype.val_injective
    let D : ℕ := Module.finrank ℝ V + 1
    obtain ⟨G_def, hG_def⟩ := hG_ne
    have hcarath : ∀ s : ℕ, ∃ (ws : Fin D → ℝ) (Gs : Fin D → V),
        (∀ i, 0 ≤ ws i) ∧ (∀ i, Gs i ∈ G_set) ∧ Y s = ∑ i, ws i • Gs i := by
      intro s
      obtain ⟨k, cs, Gs₀, hcs, hGs₀, hYs⟩ := hcone_span (Y s) (hY s)
      by_cases hsum0 : ∑ l, cs l = 0
      · have hcs0 : ∀ l, cs l = 0 := fun l ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ hcs l').mp hsum0 l (Finset.mem_univ l)
        exact ⟨0, fun _ ↦ G_def, fun _ ↦ le_rfl, fun _ ↦ hG_def, by simp [hYs, hcs0]⟩
      · let S : ℝ := ∑ l, cs l
        have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hcs l) (Ne.symm hsum0)
        have hmem_ch : (S⁻¹ • Y s) ∈ convexHull ℝ G_set := by
          rw [hYs, Finset.smul_sum]
          have hsum_eq : (∑ x : Fin k, S⁻¹ • cs x • Gs₀ x) = ∑ x : Fin k, (S⁻¹ * cs x) • Gs₀ x :=
            Finset.sum_congr rfl fun x _ ↦ smul_smul _ _ _
          rw [hsum_eq]
          refine (convex_convexHull ℝ G_set).sum_mem
            (fun l _ ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hcs l)) ?_
            fun l _ ↦ subset_convexHull ℝ G_set (hGs₀ l)
          rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'
        obtain ⟨ι, _, z_ch, w_ch, hz_sub, haff, hw_pos, hw_sum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull hmem_ch
        have hcard_le : Fintype.card ι ≤ D := by
          by_cases hne : Nonempty ι
          · have h1 := haff.finrank_vectorSpan_add_one (k := ℝ)
            have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z_ch))
            dsimp only [D]; linarith
          · have : IsEmpty ι := not_nonempty_iff.mp hne
            simp [Fintype.card_eq_zero]
        let emb : ι ↪ Fin D :=
          (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard_le)
        classical
        let ws : Fin D → ℝ := fun i ↦ if hi : ∃ j : ι, emb j = i then S * w_ch hi.choose else 0
        let Gs : Fin D → V := fun i ↦ if hi : ∃ j : ι, emb j = i then z_ch hi.choose else G_def
        refine ⟨ws, Gs, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
        · dsimp only [ws]; split_ifs
          · exact mul_nonneg hS_pos.le (hw_pos _).le
          · exact le_rfl
        · dsimp only [Gs]; split_ifs with hi
          · exact hz_sub ⟨hi.choose, rfl⟩
          · exact hG_def
        · have hsum_emb : ∑ i : Fin D, ws i • Gs i = ∑ j : ι, (S * w_ch j) • z_ch j := by
            rw [← Finset.sum_subset (Finset.univ.image emb).subset_univ]
            · rw [Finset.sum_image emb.injective.injOn]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : ∃ j' : ι, emb j' = emb j := ⟨j, rfl⟩
              have hch : hj.choose = j := emb.injective hj.choose_spec
              dsimp only [ws, Gs]
              rw [dite_eq_left hj, dite_eq_left hj, hch]
            · intro i _ hi_not
              have hno : ¬ ∃ j : ι, emb j = i := fun ⟨j, hj⟩ ↦
                hi_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
              simp [ws, hno]
          rw [hsum_emb]; simp_rw [mul_smul]
          rw [← Finset.smul_sum, hcomb, smul_inv_smul₀ hS_pos.ne']
    choose ws Gs hws hGs hYs_eq using hcarath
    obtain ⟨B, hB⟩ := (((by fun_prop : Continuous fun Z : V ↦
      RCLike.re (Z : Matrix (Fin n) (Fin n) ℂ).trace).tendsto X).comp hlim).bddAbove_range
    have htr_G : ∀ G ∈ G_set, 1 - r ^ 2 ≤ RCLike.re (G : Matrix (Fin n) (Fin n) ℂ).trace := by
      rintro _ ⟨⟨u, v⟩, ⟨hu_mem, hv_sph⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv_sph
      have hv_sum : ∑ a : Fin n, ‖v.ofLp a‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hv_sph, one_pow]
      have htr : RCLike.re ((mkGen u v : V) : Matrix (Fin n) (Fin n) ℂ).trace =
          ∑ a : Fin n, (1 - ‖u a‖ ^ 2) * ‖v.ofLp a‖ ^ 2 := by
        rw [Matrix.trace, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h1 : 1 - u a * starRingEnd ℂ (u a) = ((1 - ‖u a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h2 : star (v.ofLp a) * v.ofLp a = ((‖v.ofLp a‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
        change (((mkGen u v).1 a a).re) = _
        dsimp only [mkGen]; rw [Matrix.of_apply, h1, h2]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [htr, ← one_mul (1 - r ^ 2), ← hv_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [hΨ_z_le u hu_mem a, norm_nonneg (u a)]) (sq_nonneg _)
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hws_le : ∀ s i, ws s i ≤ B / (1 - r ^ 2) := fun s i ↦ by
      rw [le_div_iff₀ h1r_pos]
      have htr_s : RCLike.re ((Y s : Matrix (Fin n) (Fin n) ℂ).trace) =
          ∑ j : Fin D, ws s j * RCLike.re ((Gs s j : Matrix (Fin n) (Fin n) ℂ).trace) := by
        rw [hYs_eq s, hcoe_sum, Matrix.trace_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [selfAdjoint.val_smul, Matrix.trace_smul, RCLike.re_to_complex, RCLike.re_to_complex]
          simp
      calc ws s i * (1 - r ^ 2)
          ≤ ws s i * RCLike.re ((Gs s i : Matrix (Fin n) (Fin n) ℂ).trace) :=
            mul_le_mul_of_nonneg_left (htr_G (Gs s i) (hGs s i)) (hws s i)
        _ ≤ ∑ j : Fin D, ws s j * RCLike.re ((Gs s j : Matrix (Fin n) (Fin n) ℂ).trace) :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hws s j)
              (le_trans h1r_pos.le (htr_G (Gs s j) (hGs s j)))) (Finset.mem_univ i)
        _ = RCLike.re ((Y s : Matrix (Fin n) (Fin n) ℂ).trace) := htr_s.symm
        _ ≤ B := hB ⟨s, rfl⟩
    obtain ⟨⟨w_lim, G_lim⟩, hlim_mem, σ, hσ_mono, hσ_lim⟩ :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ hG_cpt)).tendsto_subseq (x := fun s ↦ (ws s, Gs s))
        fun s ↦ ⟨fun i _ ↦ ⟨hws s i, hws_le s i⟩, fun i _ ↦ hGs s i⟩
    have hsum_cont : Continuous (fun p : (Fin D → ℝ) × (Fin D → V) ↦ ∑ i, p.1 i • p.2 i) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp continuous_fst |>.smul ((continuous_apply i).comp continuous_snd)
    rw [tendsto_nhds_unique (hlim.comp hσ_mono.tendsto_atTop)
      (((hsum_cont.tendsto (w_lim, G_lim)).comp hσ_lim).congr fun s ↦ (hYs_eq (σ s)).symm)]
    exact hgen_mem_cone (fun i ↦ (hlim_mem.1 i trivial).1) (fun i ↦ hlim_mem.2 i trivial)
  let C : ProperCone ℝ V :=
    { carrier := coneSet
      smul_mem' := fun c Y ⟨m, u, P, hu, hP, hY⟩ ↦
        ⟨m, u, fun j ↦ ((c : ℝ) : ℂ) • P j, hu,
          fun j ↦ (hP j).smul (Complex.nonneg_iff.mpr ⟨c.2, rfl⟩), by
          have hsmul : ((c • Y : V) : Matrix (Fin n) (Fin n) ℂ) =
              ((c : ℝ) : ℂ) • (Y : Matrix (Fin n) (Fin n) ℂ) := by
            ext a b; rfl
          rw [hsmul, hY, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (Matrix.hadamard_smul _ _ _).symm⟩
      add_mem' := fun {Y₁ Y₂} h₁ h₂ ↦ by
        obtain ⟨m₁, u₁, P₁, hu₁, hP₁, hY₁⟩ := h₁
        obtain ⟨m₂, u₂, P₂, hu₂, hP₂, hY₂⟩ := h₂
        refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append P₁ P₂, ?_, ?_, ?_⟩
        · intro k
          refine Fin.addCases ?_ ?_ k
          · intro i; simpa [Fin.append_left] using hu₁ i
          · intro i; simpa [Fin.append_right] using hu₂ i
        · intro k
          refine Fin.addCases ?_ ?_ k
          · intro i; simpa [Fin.append_left] using hP₁ i
          · intro i; simpa [Fin.append_right] using hP₂ i
        · rw [AddSubgroup.coe_add, hY₁, hY₂, Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
      isClosed' := hcone_closed }
  let Kv : V := ⟨Matrix.of fun a b ↦ 1 - w a * starRingEnd ℂ (w b), by ext a b; simp [mul_comm]⟩
  by_cases hKv_mem : Kv ∈ C
  · obtain ⟨m, u, P, hu, hP, hKv_eq⟩ := hKv_mem
    choose ψ hψ_mem hψ_eq using hu
    refine ⟨m + 1, Fin.snoc ψ (fun _ ↦ 0), Fin.snoc P 0, ?_, ?_, fun a b ↦ ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]
        exact ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, trivial⟩
      · intro i; simp only [Fin.snoc_castSucc]; exact hψ_mem i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last]; exact Matrix.PosSemidef.zero
      · intro i; rw [Fin.snoc_castSucc]; exact hP i
    · have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) hKv_eq
      simp only [Kv, Matrix.of_apply, Matrix.sum_apply, Matrix.hadamard_apply] at hab
      rw [Fin.sum_univ_castSucc]
      simp [hab, hψ_eq, Fin.snoc_castSucc, Fin.snoc_last]
  · exfalso
    obtain ⟨f, hf_nonneg, hf_neg⟩ := C.hyperplane_separation_point hKv_mem
    obtain ⟨H, hH_herm, hf_eq⟩ := exists_hermitian_re_trace_eq_sa f
    let Γ_mat : Matrix (Fin n) (Fin n) ℂ := Hᵀ
    have hΓ_mat_herm : Γ_mat.IsHermitian := by
      ext a b
      simpa [Γ_mat, Matrix.conjTranspose_apply] using hH_herm.apply b a
    have htr_id : ∀ (u' x : Fin n → ℂ),
        (H * ((Matrix.of fun a b ↦ 1 - u' a * starRingEnd ℂ (u' b)) ⊙
          (Matrix.of fun a b ↦ star (x a) * x b))).trace =
          star x ⬝ᵥ (Matrix.of fun a b ↦
            (1 - u' a * starRingEnd ℂ (u' b)) * Γ_mat a b) *ᵥ x := fun u' x ↦ by
      simp only [Matrix.trace, dotProduct, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.hadamard_apply, Matrix.of_apply, Matrix.mulVec, Γ_mat, Matrix.transpose_apply,
        Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hM_psd : ∀ g ∈ Ψ,
        (Matrix.of fun a b ↦ (1 - g (z a) * starRingEnd ℂ (g (z b))) * Γ_mat a b).PosSemidef := by
      intro g hg
      have hH2 : (Matrix.of fun a b ↦
          (1 - g (z a) * starRingEnd ℂ (g (z b))) * Γ_mat a b).IsHermitian := by
        ext a b
        have hba : Γ_mat b a = star (Γ_mat a b) := by
          simpa [Matrix.conjTranspose_apply] using (hΓ_mat_herm.apply b a).symm
        simp [hba, mul_comm]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2.eq fun x ↦ ?_
      let Y : V := ⟨(Matrix.of fun a b ↦ 1 - g (z a) * starRingEnd ℂ (g (z b))) ⊙
        (Matrix.of fun a b ↦ star (x a) * x b), by
        ext a b; simp [Matrix.hadamard_apply, mul_comm]⟩
      have h0 := hf_nonneg Y ⟨1, fun _ a ↦ g (z a), fun _ ↦ Matrix.of fun a b ↦ star (x a) * x b,
        fun _ ↦ ⟨g, hg, fun _ ↦ rfl⟩, fun _ ↦ posSemidef_rankOne_vec x, by simp [Y]⟩
      rw [← hf_eq] at h0; change ((H * Y.1).trace).re ≥ 0 at h0
      rw [htr_id (fun a ↦ g (z a)) x] at h0
      exact RCLike.le_iff_re_im.mpr ⟨h0, (hH2.im_star_dotProduct_mulVec_self x).symm⟩
    let Γ : E → E → ℂ := fun x y ↦
      if hx : ∃ a : Fin n, z a = x then
        if hy : ∃ b : Fin n, z b = y then Γ_mat hx.choose hy.choose else 0
      else 0
    have hΓ_val (a b : Fin n) : Γ (z a) (z b) = Γ_mat a b := by
      have ha : ∃ a' : Fin n, z a' = z a := ⟨a, rfl⟩
      have hb : ∃ b' : Fin n, z b' = z b := ⟨b, rfl⟩
      simp [Γ, ha, hb, hinj ha.choose_spec, hinj hb.choose_spec]
    have hΓ_adm : IsAdmissibleKernel Ω Ψ Γ := by
      intro k x _
      let S := {c : Fin k // ∃ a : Fin n, z a = x c}
      let idx : S → Fin n := fun c ↦ c.2.choose
      have hpad : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (fM : E → E → ℂ),
          (∀ a b, fM (z a) (z b) = M a b) → M.PosSemidef →
          (Matrix.of fun c d : Fin k ↦
            if (∃ a, z a = x c) ∧ (∃ b, z b = x d) then fM (x c) (x d) else 0).PosSemidef := by
        intro M fM hfM hM
        have hH_pad : (Matrix.of fun c d : Fin k ↦
            if (∃ a, z a = x c) ∧ (∃ b, z b = x d) then fM (x c) (x d) else 0).IsHermitian := by
          ext c d
          by_cases hc : ∃ a, z a = x c <;> by_cases hd : ∃ b, z b = x d <;>
            simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hc, hd, and_true, and_false,
              ↓reduceIte, star_zero]
          obtain ⟨a, ha⟩ := hc; obtain ⟨b, hb⟩ := hd
          rw [← ha, ← hb, hfM b a, hfM a b]
          simpa [Matrix.conjTranspose_apply] using hM.isHermitian.apply a b
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH_pad.eq fun y ↦ ?_
        let y' : S → ℂ := fun c ↦ y c.1
        have hquad : star y ⬝ᵥ (Matrix.of fun c d : Fin k ↦
            if (∃ a, z a = x c) ∧ (∃ b, z b = x d) then fM (x c) (x d) else 0) *ᵥ y =
            star y' ⬝ᵥ (M.submatrix idx idx *ᵥ y') := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Matrix.submatrix_apply,
            Pi.star_apply, Finset.mul_sum, y', idx]
          let P : Fin k → Prop := fun c ↦ ∃ a : Fin n, z a = x c
          let s : Finset (Fin k) := Finset.univ.filter P
          have hsub (f : Fin k → ℂ) (hf0 : ∀ c, ¬ P c → f c = 0) :
              ∑ c : Fin k, f c = ∑ c : S, f c.1 := by
            have hf : ∑ c : Fin k, f c = ∑ c ∈ s, f c := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun c _ ↦ by
                by_cases hc : P c
                · exact (ite_eq_left hc).symm
                · rw [ite_eq_right hc, hf0 c hc]
            exact hf.trans (Finset.sum_subtype s (fun c ↦ by simp [s, P]) f)
          rw [hsub _ (fun c hc ↦ Finset.sum_eq_zero fun d _ ↦ by
            rw [ite_eq_right (fun h ↦ hc h.1), zero_mul, mul_zero])]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hsub _ (fun d hd ↦ by rw [ite_eq_right (fun h ↦ hd h.2), zero_mul, mul_zero])]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [ite_eq_left ⟨c.2, d.2⟩]
          conv_lhs => rw [← c.2.choose_spec, ← d.2.choose_spec, hfM]
        rw [hquad]; exact (hM.submatrix idx).dotProduct_mulVec_nonneg y'
      have h0_mem : (0 : E → ℂ) ∈ Ψ :=
        ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, rfl⟩
      have hΓ_mat_psd : Γ_mat.PosSemidef := by
        have h0 := hM_psd 0 h0_mem; simp only [Pi.zero_apply, zero_mul, sub_zero, one_mul] at h0
        convert h0 using 1; ext a b; rfl
      refine ⟨?_, fun g hg ↦ ?_⟩
      · convert hpad Γ_mat Γ hΓ_val hΓ_mat_psd using 1
        ext c d; by_cases hc : ∃ a, z a = x c <;> by_cases hd : ∃ b, z b = x d <;> simp [Γ, hc, hd]
      · convert hpad (Matrix.of fun a b ↦ (1 - g (z a) * starRingEnd ℂ (g (z b))) * Γ_mat a b)
          (fun u v ↦ (1 - g u * starRingEnd ℂ (g v)) * Γ u v)
          (fun a b ↦ by simp [hΓ_val a b]) (hM_psd g hg) using 1
        ext c d; by_cases hc : ∃ a, z a = x c <;> by_cases hd : ∃ b, z b = x d <;> simp [Γ, hc, hd]
    have he_nonneg := (hw Γ hΓ_adm).dotProduct_mulVec_nonneg (fun _ : Fin n ↦ (1 : ℂ))
    have hKv_id : (H * Kv.1).trace =
        star (fun _ : Fin n ↦ (1 : ℂ)) ⬝ᵥ
          (Matrix.of fun a b ↦ (1 - w a * starRingEnd ℂ (w b)) * Γ (z a) (z b)) *ᵥ
            (fun _ : Fin n ↦ (1 : ℂ)) := by
      have hid := htr_id w (fun _ : Fin n ↦ (1 : ℂ))
      have hmat : ((Matrix.of fun a b ↦ 1 - w a * starRingEnd ℂ (w b)) ⊙
          (Matrix.of fun a b : Fin n ↦ star (1 : ℂ) * (1 : ℂ))) = Kv.1 := by
        ext a b; simp [Kv]
      rw [hmat] at hid
      simpa [hΓ_val] using hid
    rw [← hf_eq Kv] at hf_neg; change ((H * Kv.1).trace).re < 0 at hf_neg
    rw [hKv_id] at hf_neg
    have hre_nonneg : 0 ≤ (star (fun _ : Fin n ↦ (1 : ℂ)) ⬝ᵥ
        (Matrix.of fun a b ↦ (1 - w a * starRingEnd ℂ (w b)) * Γ (z a) (z b)) *ᵥ
          (fun _ : Fin n ↦ (1 : ℂ))).re := (RCLike.le_iff_re_im.mp he_nonneg).1
    linarith

private lemma exists_unitary_colligation_sa {m n : ℕ} {w : Fin m → Fin n → ℂ} {v : Fin n → ℂ}
    {Γ : Fin m → Matrix (Fin n) (Fin n) ℂ} (hΓ : ∀ j, (Γ j).PosSemidef)
    (hdecomp : ∀ a b : Fin n,
      1 - v a * starRingEnd ℂ (v b) =
        ∑ j, (1 - w j a * starRingEnd ℂ (w j b)) * Γ j a b) :
    ∃ V : unitaryGroup (Option (Fin m × Fin n)) ℂ,
      ∀ a : Fin n,
        (V.1 none none +
            ∑ p : Fin m × Fin n,
              V.1 none (some p) * (w p.1 a * (CFC.sqrt (Γ p.1))ᵀ p.2 a) = v a) ∧
          ∀ q : Fin m × Fin n,
            V.1 (some q) none +
              ∑ p : Fin m × Fin n,
                V.1 (some q) (some p) * (w p.1 a * (CFC.sqrt (Γ p.1))ᵀ p.2 a) =
                  (CFC.sqrt (Γ q.1))ᵀ q.2 a := by
  classical
  let R : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j ↦ CFC.sqrt (Γ j)
  let B : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j ↦ (R j)ᵀ
  have hR_herm : ∀ j, (R j).IsHermitian := fun j ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Γ j))).isHermitian
  have hR_sq : ∀ j, R j * R j = Γ j := fun j ↦ CFC.sqrt_mul_sqrt_self (Γ j) (hΓ j).nonneg
  let ι := Fin m × Fin n; let E := EuclideanSpace ℂ (Option ι)
  let ξ : Fin n → E := fun a ↦ WithLp.toLp 2 fun o ↦ Option.elim o 1 fun p ↦ w p.1 a * B p.1 p.2 a
  let η : Fin n → E := fun a ↦ WithLp.toLp 2 fun o ↦ Option.elim o (v a) fun p ↦ B p.1 p.2 a
  have hB_prod : ∀ j a b, ∑ k : Fin n, star (B j k a) * B j k b = Γ j b a := fun j a b ↦ by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M b a) (hR_sq j)
    rw [Matrix.mul_apply] at h; refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
    have h1 : star (R j a k) = R j k a := by
      simpa [Matrix.conjTranspose_apply] using (hR_herm j).apply k a
    simp [B, h1, mul_comm]
  have hinner : ∀ a b : Fin n, ⟪ξ a, ξ b⟫_ℂ = ⟪η a, η b⟫_ℂ := fun a b ↦ by
    dsimp only [E, ι]
    simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_option, ξ, η,
      Option.elim_none, Option.elim_some, map_one, one_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : (∑ x, ∑ y, (starRingEnd ℂ) (w x a * B x y a) * (w x b * B x y b)) =
        ∑ x, w x b * starRingEnd ℂ (w x a) * Γ x b a := Finset.sum_congr rfl fun x _ ↦ by
      rw [← hB_prod x a b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [map_mul, RCLike.star_def]; ring
    have h2 : (∑ x, ∑ y, (starRingEnd ℂ) (B x y a) * B x y b) = ∑ x, Γ x b a :=
      Finset.sum_congr rfl fun x _ ↦ hB_prod x a b
    rw [h1, h2, ← sub_eq_zero]
    calc 1 + ∑ x, w x b * starRingEnd ℂ (w x a) * Γ x b a -
          ((starRingEnd ℂ) (v a) * v b + ∑ x, Γ x b a)
        = (1 - v b * starRingEnd ℂ (v a)) -
            ∑ x, (1 - w x b * starRingEnd ℂ (w x a)) * Γ x b a := by
          simp only [sub_mul, one_mul, Finset.sum_sub_distrib]; ring
      _ = 0 := sub_eq_zero.mpr (hdecomp b a)
  have hnorm_sum : ∀ c : Fin n → ℂ, ‖∑ a, c a • ξ a‖ = ‖∑ a, c a • η a‖ := fun c ↦ by
    have hre : ∀ u : E, ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := fun u ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hre, hre]; congr 1
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner]
  let Sξ := Submodule.span ℂ (Set.range ξ); let Sη := Submodule.span ℂ (Set.range η)
  let mkLin (v' : Fin n → E) : (Fin n → ℂ) →ₗ[ℂ] E :=
    { toFun := fun c ↦ ∑ a, c a • v' a
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
  let f := mkLin ξ; let g := mkLin η
  have hspan : ∀ (v' : Fin n → E) y, y ∈ Submodule.span ℂ (Set.range v') →
      ∃ c : Fin n → ℂ, mkLin v' c = y := fun v' y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨Pi.single a 1, by simp [mkLin, Pi.single_apply]⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, rfl⟩ := ih₁; obtain ⟨c₂, rfl⟩ := ih₂; exact ⟨_, map_add _ _ _⟩
    | smul _ _ _ ih => obtain ⟨c, rfl⟩ := ih; exact ⟨_, map_smul _ _ _⟩
  have hmem_Sξ := hspan ξ
  have hfg_eq : ∀ {c₁ c₂}, f c₁ = f c₂ → g c₁ = g c₂ := fun {c₁ c₂} h ↦ by
    have hg0 : ‖g (c₁ - c₂)‖ = 0 := by
      change ‖∑ a, (c₁ - c₂) a • η a‖ = 0; rw [← hnorm_sum (c₁ - c₂)]
      change ‖f (c₁ - c₂)‖ = 0; rw [map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_eq_zero.mp hg0)
  have hg_mem : ∀ c : Fin n → ℂ, g c ∈ Sη := fun c ↦
    show (∑ a, c a • η a) ∈ Sη from
      Submodule.sum_mem Sη fun a _ ↦ Submodule.smul_mem Sη _ (Submodule.subset_span ⟨a, rfl⟩)
  have hch : ∀ y : Sξ, f (hmem_Sξ y.1 y.2).choose = y.1 :=
    fun y ↦ (hmem_Sξ y.1 y.2).choose_spec
  let U₀_isom : Sξ →ₗᵢ[ℂ] Sη :=
    { toFun := fun y ↦ ⟨g (hmem_Sξ y.1 y.2).choose, hg_mem _⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        dsimp; rw [← map_add]; exact hfg_eq (by rw [hch (y₁ + y₂), map_add, hch y₁, hch y₂]; rfl)
      map_smul' := fun r y ↦ Subtype.ext <| by
        dsimp; rw [← map_smul]; exact hfg_eq (by rw [hch (r • y), map_smul, hch y]; rfl)
      norm_map' := fun y ↦ by
        change ‖g _‖ = ‖y.1‖; conv_rhs => rw [← hch y]
        exact (hnorm_sum _).symm }
  let U₀ : Sξ ≃ₗᵢ[ℂ] Sη := LinearIsometryEquiv.ofSurjective U₀_isom fun ⟨z, hz⟩ ↦ by
    obtain ⟨c, rfl⟩ := hspan η z hz
    have hfc : f c ∈ Sξ := show (∑ a, c a • ξ a) ∈ Sξ from
      Submodule.sum_mem Sξ fun a _ ↦ Submodule.smul_mem Sξ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact ⟨⟨f c, hfc⟩, Subtype.ext (hfg_eq (hch ⟨f c, hfc⟩))⟩
  have hdim_eq : Module.finrank ℂ Sξᗮ = Module.finrank ℂ Sηᗮ := by
    have h1 := Sξ.finrank_add_finrank_orthogonal; have h2 := Sη.finrank_add_finrank_orthogonal
    have h0 := U₀.toLinearEquiv.finrank_eq; omega
  let U₁ : Sξᗮ ≃ₗᵢ[ℂ] Sηᗮ :=
    (stdOrthonormalBasis ℂ Sξᗮ).equiv (stdOrthonormalBasis ℂ Sηᗮ) (finCongr hdim_eq)
  let Pξ := Sξ.orthogonalProjectionOnto
  let Qξ : E →ₗ[ℂ] Sξᗮ :=
    { toFun := fun x ↦ ⟨x - Sξ.starProjection x, Sξ.sub_starProjection_mem_orthogonal x⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }
  let U_isom : E →ₗᵢ[ℂ] E :=
    { toFun := fun x ↦ (U₀ (Pξ x) : E) + (U₁ (Qξ x) : E)
      map_add' := fun _ _ ↦ by simp only [map_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ ↦ by simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add]
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have horth_η : ⟪(U₀ (Pξ x) : E), (U₁ (Qξ x) : E)⟫_ℂ = 0 :=
          ((U₁ (Qξ x)).2 _ (U₀ (Pξ x)).2).symm ▸ by simp
        have horth_ξ : ⟪Sξ.starProjection x, x - Sξ.starProjection x⟫_ℂ = 0 :=
          (Sξ.sub_starProjection_mem_orthogonal x _ (Sξ.starProjection_apply_mem x)).symm ▸ by simp
        change ‖(U₀ (Pξ x) : E) + (U₁ (Qξ x) : E)‖ ^ 2 = ‖x‖ ^ 2; simp only [sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_η,
          show ‖(U₀ (Pξ x) : E)‖ = ‖Pξ x‖ from U₀.norm_map _,
          show ‖(U₁ (Qξ x) : E)‖ = ‖Qξ x‖ from U₁.norm_map _]
        conv_rhs => rw [show x = Sξ.starProjection x + (x - Sξ.starProjection x) by abel]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_ξ]; rfl }
  let U : E ≃ₗᵢ[ℂ] E :=
    LinearIsometryEquiv.ofSurjective U_isom (LinearMap.surjective_of_injective U_isom.injective)
  obtain ⟨V, hV⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U
  refine ⟨V, fun a ↦ ?_⟩
  have hξa : ξ a ∈ Sξ := Submodule.subset_span ⟨a, rfl⟩
  have hUξ : U (ξ a) = η a := by
    have hP : Sξ.starProjection (ξ a) = ξ a := Submodule.starProjection_eq_self_iff.mpr hξa
    have hQ : Qξ (ξ a) = 0 := Subtype.ext (by simp [Qξ, hP])
    have hP' : Pξ (ξ a) = ⟨ξ a, hξa⟩ := Subtype.ext (by simpa [Pξ] using hP)
    change (U₀ (Pξ (ξ a)) : E) + (U₁ (Qξ (ξ a)) : E) = η a
    rw [hQ, map_zero, Submodule.coe_zero, add_zero, hP']
    have hc := hfg_eq (c₁ := (hmem_Sξ (ξ a) hξa).choose) (c₂ := Pi.single a 1) (by
      rw [hch ⟨ξ a, hξa⟩]; simp [f, mkLin, Pi.single_apply])
    exact hc.trans (by simp [g, mkLin, Pi.single_apply])
  have hVξ : V.1 *ᵥ (ξ a).ofLp = (η a).ofLp := by
    simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
      congrArg WithLp.ofLp ((congrArg (· (ξ a)) hV).trans hUξ)
  exact ⟨by simpa [ι, Matrix.mulVec, dotProduct, Fintype.sum_option, ξ, η, B]
      using congrFun hVξ none,
    fun q ↦ by
      simpa [ι, Matrix.mulVec, dotProduct, Fintype.sum_option, ξ, η, B]
        using congrFun hVξ (some q)⟩

private noncomputable def colligationDMat {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun q p ↦ V.1 (some q) (some p)

private noncomputable def colligationZMat {m n : ℕ} (u : Fin m → ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.diagonal fun p ↦ u p.1

private noncomputable def transferFun_sa {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) (u : Fin m → ℂ) : ℂ :=
  V.1 none none + ∑ p : Fin m × Fin n, V.1 none (some p) * (u p.1 *
    (Ring.inverse (1 - colligationDMat V * colligationZMat u) *ᵥ
      fun q : Fin m × Fin n ↦ V.1 (some q) none) p)

private lemma unitary_colligation_norm_sq {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) (h : ℂ) (x : Fin m × Fin n → ℂ) :
    ‖V.1 none none * h + ∑ p, V.1 none (some p) * x p‖ ^ 2 +
        ∑ q, ‖V.1 (some q) none * h + ∑ p, V.1 (some q) (some p) * x p‖ ^ 2 =
      ‖h‖ ^ 2 + ∑ p, ‖x p‖ ^ 2 := by
  have hVV : V.1ᴴ * V.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  let u : Option (Fin m × Fin n) → ℂ := fun o ↦ Option.elim o h x
  let v : Option (Fin m × Fin n) → ℂ := V.1 *ᵥ u
  have h_norm (w : Option (Fin m × Fin n) → ℂ) : (∑ o, ‖w o‖ ^ 2 : ℝ) = (star w ⬝ᵥ w).re := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', re_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    norm_cast
  have hdot : star v ⬝ᵥ v = star u ⬝ᵥ u := by
    simp only [v, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hVV,
      Matrix.vecMul_one]
  have hv_eq := (h_norm v).trans ((congrArg Complex.re hdot).trans (h_norm u).symm)
  rw [Fintype.sum_option, Fintype.sum_option] at hv_eq
  simpa [v, u, Matrix.mulVec, dotProduct, Fintype.sum_option] using hv_eq

private lemma isUnit_one_sub_DZ {m n : ℕ} (V : unitaryGroup (Option (Fin m × Fin n)) ℂ)
    {u : Fin m → ℂ} (hu : ∀ j, ‖u j‖ < 1) :
    IsUnit (1 - colligationDMat V * colligationZMat u) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y z hyz
  have hy : (1 - colligationDMat V * colligationZMat u) *ᵥ (y - z) = 0 := by
    rw [Matrix.mulVec_sub, hyz, sub_self]
  let d := y - z
  have hd0 : d = 0 := by
    have hy' : colligationDMat V *ᵥ (colligationZMat u *ᵥ d) = d := by
      ext q
      have hq := congrFun hy q
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.zero_apply, sub_eq_zero] at hq
      rw [Matrix.mulVec_mulVec]
      exact hq.symm
    have hid := unitary_colligation_norm_sq V 0 (colligationZMat u *ᵥ d)
    simp only [mul_zero, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hid
    have hDz : ∀ q, ∑ p, V.1 (some q) (some p) * (colligationZMat u *ᵥ d) p = d q := fun q ↦ by
      simpa [colligationDMat, Matrix.mulVec, dotProduct] using congrFun hy' q
    simp_rw [hDz] at hid
    ext p
    by_contra hyp
    have hstrict : ‖(colligationZMat u *ᵥ d) p‖ ^ 2 < ‖d p‖ ^ 2 := by
      simp only [colligationZMat, Matrix.mulVec_diagonal, norm_mul]
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          abs_of_nonneg (norm_nonneg _)]
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hyp) (hu p.1))
    have hle : ∑ q, ‖(colligationZMat u *ᵥ d) q‖ ^ 2 < ∑ q, ‖d q‖ ^ 2 :=
      Finset.sum_lt_sum (fun q _ ↦ by
        simp only [colligationZMat, Matrix.mulVec_diagonal, norm_mul]
        exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mpr
          (mul_le_of_le_one_left (norm_nonneg _) (hu q.1).le)) ⟨p, Finset.mem_univ p, hstrict⟩
    linarith [sq_nonneg ‖∑ p, V.1 none (some p) * (colligationZMat u *ᵥ d) p‖]
  exact sub_eq_zero.mp hd0

private lemma transferFun_sa_norm_le_one {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {u : Fin m → ℂ} (hu : ∀ j, ‖u j‖ < 1) :
    ‖transferFun_sa V u‖ ≤ 1 := by
  let M := 1 - colligationDMat V * colligationZMat u
  let y : Fin m × Fin n → ℂ := Ring.inverse M *ᵥ fun q ↦ V.1 (some q) none
  have hMy : M *ᵥ y = fun q ↦ V.1 (some q) none := by
    simp only [y, Matrix.mulVec_mulVec]
    rw [Ring.mul_inverse_cancel _ (isUnit_one_sub_DZ V hu), Matrix.one_mulVec]
  have hy_eq : ∀ q, V.1 (some q) none * 1 +
      ∑ p, V.1 (some q) (some p) * (u p.1 * y p) = y q := fun q ↦ by
    have hq := congrFun hMy q
    simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, colligationDMat,
      colligationZMat, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_sub_distrib] at hq
    rw [mul_one, ← hq]; ring_nf
  have hid := unitary_colligation_norm_sq V 1 fun p ↦ u p.1 * y p
  simp_rw [hy_eq] at hid
  have hsum_le : ∑ p, ‖u p.1 * y p‖ ^ 2 ≤ ∑ p, ‖y p‖ ^ 2 :=
    Finset.sum_le_sum fun p _ ↦ by
      rw [norm_mul]
      exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mpr
        (mul_le_of_le_one_left (norm_nonneg _) (hu p.1).le)
  have htf : V.1 none none * 1 + ∑ p, V.1 none (some p) * (u p.1 * y p) = transferFun_sa V u := by
    simp [transferFun_sa, y, M]
  rw [htf, norm_one, one_pow] at hid
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

private lemma differentiableOn_transferFun_sa {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) :
    DifferentiableOn ℂ (transferFun_sa V) {u : Fin m → ℂ | ∀ j, ‖u j‖ < 1} := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let Z_lin : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    { toFun := colligationZMat
      map_add' := fun _ _ ↦ by
        ext p q; simp [colligationZMat, Matrix.diagonal_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by ext p q; simp [colligationZMat, Matrix.diagonal_apply] }
  let Z_clm : (Fin m → ℂ) →L[ℂ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    Z_lin.toContinuousLinearMap
  have hDZ : Differentiable ℂ (fun u : Fin m → ℂ ↦
      1 - colligationDMat V * colligationZMat u) :=
    (differentiable_const 1).sub
      ((differentiable_const (colligationDMat V)).mul Z_clm.differentiable)
  let evalEntry (p' q' : Fin m × Fin n) :
      Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M p' q'
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ (Matrix.norm_apply_le_l2_opNorm M p' q').trans_eq (one_mul _).symm)
  intro u hu
  have hinv : DifferentiableAt ℂ (fun u' : Fin m → ℂ ↦
      Ring.inverse (1 - colligationDMat V * colligationZMat u')) u :=
    (hDZ u).inverse (isUnit_one_sub_DZ V hu)
  refine (differentiableAt_const (V.1 none none)).add (DifferentiableAt.fun_sum fun p _ ↦ ?_)
    |>.differentiableWithinAt
  have hu_p : DifferentiableAt ℂ (fun u' : Fin m → ℂ ↦ u' p.1) u :=
    (differentiable_apply p.1).differentiableAt
  have hentry : DifferentiableAt ℂ (fun u' : Fin m → ℂ ↦
      (Ring.inverse (1 - colligationDMat V * colligationZMat u') *ᵥ
        fun q : Fin m × Fin n ↦ V.1 (some q) none) p) u := by
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun q _ ↦
      ((evalEntry p q).differentiableAt.comp u hinv).mul_const _
  exact differentiableAt_const _ |>.mul (hu_p.mul hentry)

private lemma transferFun_sa_interp {m n : ℕ}
    (V : unitaryGroup (Option (Fin m × Fin n)) ℂ) {w₀ : Fin m → Fin n → ℂ}
    (hw₀ : ∀ j a, ‖w₀ j a‖ < 1) {v : Fin n → ℂ} {B : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ a : Fin n,
      (V.1 none none +
          ∑ p : Fin m × Fin n, V.1 none (some p) * (w₀ p.1 a * B p.1 p.2 a) = v a) ∧
        ∀ q : Fin m × Fin n,
          V.1 (some q) none +
            ∑ p : Fin m × Fin n, V.1 (some q) (some p) * (w₀ p.1 a * B p.1 p.2 a) =
              B q.1 q.2 a)
    (a : Fin n) : transferFun_sa V (fun j ↦ w₀ j a) = v a := by
  let M := 1 - colligationDMat V * colligationZMat (fun j ↦ w₀ j a)
  let y : Fin m × Fin n → ℂ := fun p ↦ B p.1 p.2 a
  have hMy : M *ᵥ y = fun q ↦ V.1 (some q) none := by
    ext q; have hq := (hV a).2 q
    simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, colligationDMat,
      colligationZMat, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_sub_distrib, y]
    rw [← hq]; ring_nf
  have hy_eq : Ring.inverse M *ᵥ (fun q ↦ V.1 (some q) none) = y := by
    rw [← hMy, Matrix.mulVec_mulVec,
      Ring.inverse_mul_cancel _ (isUnit_one_sub_DZ V fun j ↦ hw₀ j a), Matrix.one_mulVec]
  simp only [transferFun_sa, M, hy_eq, y]
  exact (hV a).1

/-- **Pointed Schur–Agler interpolation theorem**: on a preconnected open domain `Ω ⊆ E`
(`[FiniteDimensional ℂ E]`) with basepoint `z₀ ∈ Ω`, if `w : Fin n → ℂ` satisfies the
`Ψ`-admissible Pick positivity condition at pairwise distinct nodes `z : Fin n → E` in `Ω` for
`Ψ = {ψ ∈ 𝒪(Ω, ball 0 1) | ψ z₀ = 0}`, then `w ∈ PaperLib.Complex.pickBody Ω z`. -/
theorem exists_holomorphic_interpolant_of_pointed_admissible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {z₀ : E} (hz₀ : z₀ ∈ Ω) {n : ℕ} {z : Fin n → E}
    (hz : ∀ i, z i ∈ Ω) (hinj : Function.Injective z) {w : Fin n → ℂ}
    (hw : ∀ Γ, IsAdmissibleKernel Ω {ψ : E → ℂ | DifferentiableOn ℂ ψ Ω ∧
        MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) ∧ ψ z₀ = 0} Γ →
      (Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * Γ (z i) (z j)).PosSemidef) :
    w ∈ pickBody Ω z := by
  obtain ⟨m, ψ, Γ, hψ, hΓ, hdecomp⟩ :=
    exists_pointed_agler_decomposition hΩ_open hΩ_conn hz₀ hz hinj hw
  obtain ⟨V, hV⟩ := exists_unitary_colligation_sa hΓ hdecomp
  let Φ : E → Fin m → ℂ := fun x j ↦ ψ j x
  have hΦ_diff : DifferentiableOn ℂ Φ Ω := differentiableOn_pi.mpr fun j ↦ (hψ j).1
  have hΦ_maps : MapsTo Φ Ω {u : Fin m → ℂ | ∀ j, ‖u j‖ < 1} :=
    fun x hx j ↦ mem_ball_zero_iff.mp ((hψ j).2.1 hx)
  exact mem_pickBody_iff.mpr ⟨transferFun_sa V ∘ Φ,
    (differentiableOn_transferFun_sa V).comp hΦ_diff hΦ_maps,
    fun x hx ↦ mem_closedBall_zero_iff.mpr (transferFun_sa_norm_le_one V (hΦ_maps hx)),
    fun a ↦ transferFun_sa_interp V (B := fun j ↦ (CFC.sqrt (Γ j))ᵀ)
      (fun j i ↦ mem_ball_zero_iff.mp ((hψ j).2.1 (hz i))) hV a⟩

end AglerAndColligation

/-! ### 3. Pointed Schur–Agler equality and unit-disc witness -/

section PointedEqualityAndWitness

private lemma one_sub_moebius_mul_conj_sa {a u v : ℂ} (ha : ‖a‖ < 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    let m : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
    1 - m u * starRingEnd ℂ (m v) =
      star ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ a * u)) *
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ a * v)) *
        (1 - u * starRingEnd ℂ v) := by
  intro m
  have hpos := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le
  have h1u := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hu ha
  have haa : 1 - a * starRingEnd ℂ a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hsq : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) * (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) =
      1 - a * starRingEnd ℂ a := by rw [haa, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
  simp only [m, RCLike.star_def, map_div₀, map_sub, map_one, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  have h1v' : 1 - a * starRingEnd ℂ v ≠ 0 := fun h ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hv ha
      (by simpa [map_sub, map_one, map_mul] using congrArg (starRingEnd ℂ) h)
  have h1uc : 1 - u * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using h1u
  rw [div_mul_div_comm, div_mul_div_comm, hsq]; field_simp [h1u, h1uc, h1v']; ring

private lemma moebius_inv_closedBall_sa {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    let m : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
    let minv : ℂ → ℂ := fun w ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
    minv (m z) = z := by
  intro m minv
  have h1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha
  have h1c : 1 - z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using h1
  have h2c : 1 - a * starRingEnd ℂ a ≠ 0 := by
    simpa [mul_comm] using TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  simp only [m, minv, map_neg, neg_mul, sub_neg_eq_add]
  have hden : 1 + starRingEnd ℂ a * ((z - a) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by field_simp [h1]; ring
  rw [hden]; field_simp [h1c, h2c]; ring

/-- **Pointed Schur–Agler characterization of `𝒪(Ω, closedBall 0 1)`**: on a preconnected open
domain `Ω ⊆ E` (`[FiniteDimensional ℂ E]`) with basepoint `z₀ ∈ Ω`, the $\Psi$-Schur–Agler class
for `Ψ = {ψ ∈ 𝒪(Ω, ball 0 1) | ψ z₀ = 0}` coincides with the set of holomorphic maps
`Ω → Metric.closedBall (0 : ℂ) 1`. -/
theorem schurAglerClass_pointed_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {z₀ : E} (hz₀ : z₀ ∈ Ω) :
    schurAglerClass Ω {ψ : E → ℂ | DifferentiableOn ℂ ψ Ω ∧
      MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) ∧ ψ z₀ = 0} =
      {f : E → ℂ | DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (Metric.closedBall (0 : ℂ) 1)} := by
  classical
  let Ψ : Set (E → ℂ) := {ψ : E → ℂ | DifferentiableOn ℂ ψ Ω ∧
    MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) ∧ ψ z₀ = 0}
  ext f
  rw [mem_schurAglerClass_iff, Set.mem_ofPred_eq]
  constructor
  · intro hf_sa
    have hf_maps : MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) := fun x hx ↦ by
      have hpsd := hf_sa (fun u v ↦ Set.indicator {(x, x)} (fun _ ↦ (1 : ℂ)) (u, v))
        (isAdmissibleKernel_pointMass Ω Ψ fun ψ hψ ↦ (mem_ball_zero_iff.mp (hψ.2.1 hx)).le)
        1 (fun _ ↦ x) (fun _ ↦ hx)
      have hdiag := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
      have hid : (1 - f x * starRingEnd ℂ (f x)) * 1 = ((1 - ‖f x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      simp only [Matrix.of_apply, Set.mem_singleton_iff, Set.indicator_of_mem, hid,
        Complex.ofReal_re] at hdiag
      rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (f x)]
    have : ProperSpace E := FiniteDimensional.proper ℂ E
    have : Nonempty Ω := ⟨⟨z₀, hz₀⟩⟩
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Ω
    obtain ⟨u, hu_range⟩ := hD_cnt.exists_eq_range hD_dense.nonempty
    let s : ℕ → E := fun k ↦ (u k).1
    have hs_mem : ∀ k, s k ∈ Ω := fun k ↦ (u k).2
    have hinterp_fin : ∀ (S : Finset E), (↑S : Set E) ⊆ Ω →
        ∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧ MapsTo g Ω (Metric.closedBall (0 : ℂ) 1) ∧
          ∀ x ∈ S, g x = f x := by
      intro S hS
      let e : Fin S.card ≃ S := (Finset.equivFin S).symm
      let zS : Fin S.card → E := fun i ↦ (e i).1
      have hzS : ∀ i, zS i ∈ Ω := fun i ↦ hS (e i).2
      obtain ⟨g, hg_diff, hg_maps, hgz⟩ := mem_pickBody_iff.mp <|
        exists_holomorphic_interpolant_of_pointed_admissible
          hΩ_open hΩ_conn hz₀ hzS (fun _ _ h ↦ e.injective (Subtype.ext h))
          (w := fun i ↦ f (zS i)) fun Γ hΓ ↦ hf_sa Γ hΓ S.card zS hzS
      exact ⟨g, hg_diff, hg_maps, fun x hx ↦ by simpa [zS] using hgz (e.symm ⟨x, hx⟩)⟩
    choose g_seq hg_diff hg_maps hg_eq using fun N : ℕ ↦
      hinterp_fin ((Finset.range (N + 1)).image s) (by
        intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k)
    obtain ⟨δ, g, hδ_strict, hg_holo, _, hg_tendsto⟩ :=
      exists_holomorphic_subseq_limit_sa hΩ_open hg_diff hg_maps
    have hg_agree_s : ∀ k : ℕ, g (s k) = f (s k) := fun k ↦ by
      have h2 : Tendsto (fun m ↦ g_seq (δ m) (s k)) atTop (𝓝 (f (s k))) :=
        tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨k, fun m hm ↦
          (hg_eq (δ m) (s k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
            (Nat.lt_succ_of_le (hm.trans (hδ_strict.id_le m))), rfl⟩)).symm⟩
      exact tendsto_nhds_unique (hg_tendsto (s k) (hs_mem k)) h2
    have hfg_eq : Set.EqOn f g Ω := fun z hz ↦ by
      choose h_seq hh_diff hh_maps hh_eq using fun N : ℕ ↦
        hinterp_fin (insert z ((Finset.range (N + 1)).image s)) (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hz
          · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx'; exact hs_mem k)
      obtain ⟨δ', h, hδ'_strict, hh_holo, _, hh_tendsto⟩ :=
        exists_holomorphic_subseq_limit_sa hΩ_open hh_diff hh_maps
      have hhz : h z = f z :=
        tendsto_nhds_unique (hh_tendsto z hz) (tendsto_const_nhds.congr fun m ↦
          (hh_eq (δ' m) z (Finset.mem_insert_self z _)).symm)
      have hh_agree_s : ∀ k : ℕ, h (s k) = g (s k) := fun k ↦ by
        rw [hg_agree_s k]
        exact tendsto_nhds_unique (hh_tendsto (s k) (hs_mem k))
          (tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨k, fun m hm ↦
            (hh_eq (δ' m) (s k) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.trans (hδ'_strict.id_le m))),
                rfl⟩))).symm⟩)
      obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp
        (show (⟨z, hz⟩ : Ω) ∈ closure (Set.range u) by rw [← hu_range]; exact hD_dense ⟨z, hz⟩)
      choose φ hφ using hv_mem
      have hv_lim_E : Tendsto (fun m ↦ s (φ m)) atTop (𝓝 z) := by
        have hv_sub : Tendsto (fun m ↦ (v m).1) atTop (𝓝 z) :=
          continuous_subtype_val.continuousAt.tendsto.comp hv_lim
        exact hv_sub.congr fun m ↦ by simp [s, hφ]
      have h_lim1 : Tendsto (fun m ↦ g (s (φ m))) atTop (𝓝 (h z)) := by
        have ht := (hh_holo.continuousOn.continuousAt (hΩ_open.mem_nhds hz)).tendsto.comp hv_lim_E
        exact ht.congr fun m ↦ hh_agree_s (φ m)
      have h_lim2 : Tendsto (fun m ↦ g (s (φ m))) atTop (𝓝 (g z)) :=
        (hg_holo.continuousOn.continuousAt (hΩ_open.mem_nhds hz)).tendsto.comp hv_lim_E
      exact hhz.symm.trans (tendsto_nhds_unique h_lim1 h_lim2)
    exact ⟨hg_holo.congr hfg_eq, hf_maps⟩
  · rintro ⟨hf_diff, hf_maps⟩
    rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hΩ_open hΩ_conn hf_diff hf_maps with
      hf_ball | ⟨c, hc, heq⟩
    · let a : ℂ := f z₀
      have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hf_ball hz₀)
      let ψ : E → ℂ := fun x ↦ (f x - a) / (1 - starRingEnd ℂ a * f x)
      have hψ_mem : ψ ∈ Ψ :=
        ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hf_diff hf_ball,
          (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hf_ball,
          by simp [ψ, a]⟩
      intro Γ hΓ k x hx
      let d : Fin k → ℂ := fun i ↦
        (Real.sqrt (1 - ‖-a‖ ^ 2) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ (-a) * ψ (x i))
      have hna : ‖-a‖ < 1 := by simpa using ha
      have hM_eq : Matrix.of (fun i j ↦ (1 - f (x i) * starRingEnd ℂ (f (x j))) * Γ (x i) (x j)) =
          (Matrix.diagonal d)ᴴ *
            (Matrix.of fun i j ↦ (1 - ψ (x i) * starRingEnd ℂ (ψ (x j))) * Γ (x i) (x j)) *
              Matrix.diagonal d := by
        ext i j
        have hfx_i :=
          (moebius_inv_closedBall_sa ha (mem_ball_zero_iff.mp (hf_ball (hx i))).le).symm
        have hfx_j :=
          (moebius_inv_closedBall_sa ha (mem_ball_zero_iff.mp (hf_ball (hx j))).le).symm
        have hid := one_sub_moebius_mul_conj_sa hna
          (mem_ball_zero_iff.mp (hψ_mem.2.1 (hx i))).le
          (mem_ball_zero_iff.mp (hψ_mem.2.1 (hx j))).le
        change _ = (((Matrix.diagonal d)ᴴ *
          (Matrix.of fun i j ↦ (1 - ψ (x i) * starRingEnd ℂ (ψ (x j))) * Γ (x i) (x j))) *
            Matrix.diagonal d) i j
        simp only [Matrix.of_apply] at hid ⊢
        rw [show f (x i) = (ψ (x i) - -a) / (1 - starRingEnd ℂ (-a) * ψ (x i)) from hfx_i,
          show f (x j) = (ψ (x j) - -a) / (1 - starRingEnd ℂ (-a) * ψ (x j)) from hfx_j,
          hid]
        rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Matrix.of_apply, Pi.star_apply, d, RCLike.star_def]
        ring
      rw [hM_eq]
      exact ((hΓ k x hx).2 ψ hψ_mem).conjTranspose_mul_mul_same (Matrix.diagonal d)
    · intro Γ _ k x hx
      have hcc : 1 - c * starRingEnd ℂ c = 0 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
      convert Matrix.PosSemidef.zero using 1; ext i j; simp [heq (hx i), heq (hx j), hcc]

/- Concrete non-vacuity witness on `Metric.ball (0 : ℂ) 1` pointed at `0`:
1. The identity map `id` belongs to `PaperLib.Complex.schurAglerClass (Metric.ball (0 : ℂ) 1) Ψ`,
   while the constant map `fun _ ↦ 2` does not.
2. The target tuple `![0, 1/4]` lies in
   `PaperLib.Complex.pickBody (Metric.ball (0 : ℂ) 1) ![0, 1/2]`. -/
private theorem pointedSchurAgler_unitDisc_witness :
    let Ω := Metric.ball (0 : ℂ) 1
    let Ψ := {ψ : ℂ → ℂ | DifferentiableOn ℂ ψ Ω ∧ MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) ∧ ψ 0 = 0}
    (id ∈ schurAglerClass Ω Ψ) ∧
      ((fun _ : ℂ ↦ (2 : ℂ)) ∉ schurAglerClass Ω Ψ) ∧
      ((![0, (1 / 4 : ℂ)] : Fin 2 → ℂ) ∈ pickBody Ω ![0, (1 / 2 : ℂ)]) := by
  intro Ω Ψ
  have heq := schurAglerClass_pointed_eq (E := ℂ) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one)
  refine ⟨?_, ?_, ?_⟩
  · rw [show schurAglerClass Ω Ψ = _ from heq]
    exact ⟨differentiableOn_id, fun _ hz ↦ ball_subset_closedBall hz⟩
  · rw [show schurAglerClass Ω Ψ = _ from heq]
    rintro ⟨_, hmaps⟩
    have h2 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
    norm_num at h2
  · rw [mem_pickBody_iff]
    refine ⟨fun z ↦ (1 / 2 : ℂ) * z, differentiableOn_id.const_mul _, fun z hz ↦ ?_, fun i ↦ ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    · fin_cases i <;> norm_num

end PointedEqualityAndWitness

end PaperLib.Complex
