module

public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Concordant Barriers and the Logarithmic Barrier on Polyhedra

This module develops the theory of $\nu$-self-concordant barriers on Euclidean domains, basic
geometric consequences of boundedness for open polyhedra, the classical $m$-self-concordant
logarithmic barrier on full-column-rank polyhedra, and one-dimensional sharpness obstructions,
all proved under standard Lean axioms.

## Main declarations

* `Optimization.IsSelfConcordantBarrierOn`, `Optimization.isSelfConcordantBarrierOn_def`,
  `Optimization.isSelfConcordantBarrierOn_iff`,
  `Optimization.IsSelfConcordantBarrierOn.mono_param`: $\nu$-self-concordant barrier predicate
  on $P \subseteq \mathbb{R}^n$ and parameter monotonicity.
* `Optimization.polyhedron_injective_of_nonempty_isBounded`,
  `Optimization.polyhedron_two_le_of_nonempty_isBounded`: full column rank of the constraint
  matrix and the facet lower bound $2 \le m$ (when $1 \le n$) for nonempty bounded open
  polyhedra.
* `Optimization.logBarrier`, `Optimization.logBarrier_def`, `Optimization.logBarrier_apply`,
  `Optimization.gradient_logBarrier`, `Optimization.hessianMat_logBarrier`,
  `Optimization.isSelfConcordantBarrierOn_logBarrier`: standard logarithmic barrier
  $\psi(x) = -\sum_{i=1}^m \log((Ax)_i - b_i)$, its closed-form gradient and Hessian, and proof
  that it forms an $m$-self-concordant barrier whenever $x \mapsto Ax$ is injective.
* `Optimization.not_isSelfConcordantBarrierOn_univ_fin_one`,
  `Optimization.not_isSelfConcordantBarrierOn_log_one`: nonexistence of $\nu$-self-concordant
  barriers on $\mathbb{R}^1$ and nonexistence of $0$-self-concordant barriers on $(0, \infty)$.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix RealInnerProductSpace Topology

namespace Optimization

/-! ### Self-Concordant Barriers on Euclidean Domains -/

section BarrierDefs

/-- A function `ψ : EuclideanSpace ℝ (Fin n) → ℝ` is a `ν`-self-concordant barrier on `P` if
`0 ≤ ν`, `ψ` is `C³` and convex on `P`, `hessianMat ψ x` is positive definite on `P`,
`|D³ψ(x)[u, u, u]| ≤ 2 (uᵀ ∇²ψ(x) u)^(3/2)` on `P`, `∇ψ(x)ᵀ ∇²ψ(x)⁻¹ ∇ψ(x) ≤ ν` on `P`, and
`ψ(x) → +∞` as `x → x₀` within `P` for every boundary point `x₀ ∈ frontier P`. -/
def IsSelfConcordantBarrierOn {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ) : Prop :=
  0 ≤ ν ∧ ContDiffOn ℝ 3 ψ P ∧ ConvexOn ℝ P ψ ∧ (∀ x ∈ P, (hessianMat ψ x).PosDef) ∧
    (∀ x ∈ P, ∀ u : EuclideanSpace ℝ (Fin n),
      |iteratedFDeriv ℝ 3 ψ x ![u, u, u]| ≤
        2 * (u.ofLp ⬝ᵥ (hessianMat ψ x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)) ∧
    (∀ x ∈ P,
      (gradient ψ x).ofLp ⬝ᵥ ((hessianMat ψ x)⁻¹ *ᵥ (gradient ψ x).ofLp) ≤ ν) ∧
    (∀ x₀ ∈ frontier P, Filter.Tendsto ψ (nhdsWithin x₀ P) Filter.atTop)

theorem isSelfConcordantBarrierOn_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (ν : ℝ) :
    IsSelfConcordantBarrierOn P ψ ν =
      (0 ≤ ν ∧ ContDiffOn ℝ 3 ψ P ∧ ConvexOn ℝ P ψ ∧ (∀ x ∈ P, (hessianMat ψ x).PosDef) ∧
        (∀ x ∈ P, ∀ u : EuclideanSpace ℝ (Fin n),
          |iteratedFDeriv ℝ 3 ψ x ![u, u, u]| ≤
            2 * (u.ofLp ⬝ᵥ (hessianMat ψ x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)) ∧
        (∀ x ∈ P,
          (gradient ψ x).ofLp ⬝ᵥ ((hessianMat ψ x)⁻¹ *ᵥ (gradient ψ x).ofLp) ≤ ν) ∧
        (∀ x₀ ∈ frontier P, Filter.Tendsto ψ (nhdsWithin x₀ P) Filter.atTop)) := by
  rfl

@[simp, grind =]
theorem isSelfConcordantBarrierOn_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {ν : ℝ} :
    IsSelfConcordantBarrierOn P ψ ν ↔
      0 ≤ ν ∧ ContDiffOn ℝ 3 ψ P ∧ ConvexOn ℝ P ψ ∧ (∀ x ∈ P, (hessianMat ψ x).PosDef) ∧
        (∀ x ∈ P, ∀ u : EuclideanSpace ℝ (Fin n),
          |iteratedFDeriv ℝ 3 ψ x ![u, u, u]| ≤
            2 * (u.ofLp ⬝ᵥ (hessianMat ψ x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)) ∧
        (∀ x ∈ P,
          (gradient ψ x).ofLp ⬝ᵥ ((hessianMat ψ x)⁻¹ *ᵥ (gradient ψ x).ofLp) ≤ ν) ∧
        (∀ x₀ ∈ frontier P, Filter.Tendsto ψ (nhdsWithin x₀ P) Filter.atTop) := by
  rfl

/-- Parameter monotonicity of `IsSelfConcordantBarrierOn`: any `ν₁`-self-concordant barrier on `P`
is also a `ν₂`-self-concordant barrier on `P` whenever `ν₁ ≤ ν₂`. -/
theorem IsSelfConcordantBarrierOn.mono_param {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {ν₁ ν₂ : ℝ}
    (hψ : IsSelfConcordantBarrierOn P ψ ν₁) (hν : ν₁ ≤ ν₂) :
    IsSelfConcordantBarrierOn P ψ ν₂ := by
  exact ⟨hψ.1.trans hν, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, hψ.2.2.2.2.1,
    fun x hx ↦ (hψ.2.2.2.2.2.1 x hx).trans hν, hψ.2.2.2.2.2.2⟩

end BarrierDefs

/-! ### Boundedness Consequences for Open Polyhedra -/

section BoundedPolyhedron

private lemma false_of_isBounded_ray {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP_bdd : Bornology.IsBounded P) (x₀ : EuclideanSpace ℝ (Fin n))
    {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ P) : False := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hP_bdd
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t : ℝ := (|C| + ‖x₀‖ + 1) / ‖d‖
  have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hd_pos.le
  have hmem : x₀ + t • d ∈ P := hray t ht_nonneg
  have hnorm_td : ‖t • d‖ = |C| + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg, div_mul_cancel₀ _ hd_pos.ne']
  have htri : ‖t • d‖ ≤ ‖x₀ + t • d‖ + ‖x₀‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x₀ + t • d) x₀
  linarith [hC (x₀ + t • d) hmem, le_abs_self C]

/-- Any nonempty bounded open polyhedron `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}` has an injective
constraint operator `A.mulVec`. -/
theorem polyhedron_injective_of_nonempty_isBounded {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hP_ne : ({x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}).Nonempty)
    (hP_bdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    Function.Injective A.mulVec := by
  intro u₁ u₂ hAu
  by_contra hu
  obtain ⟨x₀, hx₀⟩ := hP_ne
  let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (u₁ - u₂)
  have hd : d ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hu (by simpa [d] using congr_arg WithLp.ofLp h0)
  have hAd : A *ᵥ d.ofLp = 0 := by
    simpa [d, Matrix.mulVec_sub] using sub_eq_zero.mpr hAu
  refine false_of_isBounded_ray hP_bdd x₀ hd fun t _ i ↦ ?_
  have hval : (A *ᵥ (x₀ + t • d).ofLp) i = (A *ᵥ x₀.ofLp) i := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hAd,
      smul_zero, add_zero]
  rw [hval]
  exact hx₀ i

/-- In positive ambient dimension `1 ≤ n`, any nonempty bounded open polyhedron
`{x | ∀ i, b i < (A *ᵥ x.ofLp) i}` requires at least two linear inequalities (`2 ≤ m`). -/
theorem polyhedron_two_le_of_nonempty_isBounded {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hP_ne : ({x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}).Nonempty)
    (hP_bdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    2 ≤ m := by
  obtain ⟨x₀, hx₀⟩ := hP_ne
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 : e₀.ofLp ⟨0, hn⟩ = 0 := by rw [h0]; rfl
    simp [e₀] at h1
  match m with
  | 0 =>
    exact False.elim (false_of_isBounded_ray hP_bdd x₀ he₀ fun _ _ i ↦ Fin.elim0 i)
  | 1 =>
    by_cases hA0 : A 0 = 0
    · refine False.elim (false_of_isBounded_ray hP_bdd x₀ he₀ fun t _ i ↦ ?_)
      rw [Fin.eq_zero i]
      have hval : (A *ᵥ (x₀ + t • e₀).ofLp) 0 = (A *ᵥ x₀.ofLp) 0 := by
        simp [Matrix.mulVec, hA0]
      rw [hval]
      exact hx₀ 0
    · let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A 0)
      have hd : d ≠ 0 := fun h0 ↦ hA0 (by simpa [d] using congr_arg WithLp.ofLp h0)
      refine False.elim (false_of_isBounded_ray hP_bdd x₀ hd fun t ht i ↦ ?_)
      rw [Fin.eq_zero i]
      have hnonneg : 0 ≤ (A *ᵥ d.ofLp) 0 := by
        simpa [d, Matrix.mulVec, dotProduct] using
          Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A 0 j)
      have hstep : (A *ᵥ (x₀ + t • d).ofLp) 0 = (A *ᵥ x₀.ofLp) 0 + t * (A *ᵥ d.ofLp) 0 := by
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
        rfl
      linarith [hx₀ 0, mul_nonneg ht hnonneg]
  | _ + 2 => omega

end BoundedPolyhedron

/-! ### Standard Logarithmic Barrier on Open Polyhedra -/

section LogBarrier

/-- Standard logarithmic barrier `ψ(x) = -∑ i, Real.log ((A *ᵥ x.ofLp) i - b i)` on the open
polyhedron `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
noncomputable def logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i, Real.log ((A *ᵥ x.ofLp) i - b i)

theorem logBarrier_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    logBarrier A b = fun x ↦ -∑ i, Real.log ((A *ᵥ x.ofLp) i - b i) := by
  rfl

@[simp, grind =]
theorem logBarrier_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logBarrier A b x = -∑ i, Real.log ((A *ᵥ x.ofLp) i - b i) := by
  rfl

private noncomputable def lbRowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

private noncomputable def lbRowCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (lbRowVec A i)

private lemma lbRowCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    lbRowCLM A i x = (A *ᵥ x.ofLp) i := by
  rw [lbRowCLM, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, lbRowVec, WithLp.ofLp_toLp, Matrix.mulVec]

private noncomputable def lbSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lbRowCLM A i x - b i

private lemma lbSlack_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    lbSlack A b i x = (A *ᵥ x.ofLp) i - b i := by
  rw [lbSlack, lbRowCLM_apply]

private lemma isOpen_lbDomain {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} =
      ⋂ i : Fin m, lbSlack A b i ⁻¹' Set.Ioi 0 := by
    ext x; simp [lbSlack_eq, sub_pos]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage ((lbRowCLM A i).continuous.sub continuous_const)

private lemma contDiff_lbSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : ContDiff ℝ 3 (lbSlack A b i) :=
  (lbRowCLM A i).contDiff.sub contDiff_const

private lemma hasFDerivAt_lbSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lbSlack A b i) (lbRowCLM A i) x :=
  (lbRowCLM A i).hasFDerivAt.sub_const (b i)

private lemma contDiffOn_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ContDiffOn ℝ 3 (logBarrier A b) {x | ∀ i, b i < (A *ᵥ x.ofLp) i} := by
  have heq : logBarrier A b = fun x ↦ -∑ i : Fin m, Real.log (lbSlack A b i x) := by
    ext x; simp [lbSlack_eq]
  rw [heq]
  exact ContDiffOn.neg (ContDiffOn.sum fun i _ ↦ (contDiff_lbSlack A b i).contDiffOn.log
    fun x hx ↦ by rw [lbSlack_eq]; exact (sub_pos.mpr (hx i)).ne')

private lemma hasFDerivAt_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    HasFDerivAt (logBarrier A b) (-∑ i : Fin m, (lbSlack A b i x)⁻¹ • lbRowCLM A i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, Real.log (lbSlack A b i y))
      (∑ i : Fin m, (lbSlack A b i x)⁻¹ • lbRowCLM A i) x := by
    convert HasFDerivAt.sum fun i _ ↦
      (hasFDerivAt_lbSlack A b i x).log
        (by rw [lbSlack_eq]; exact (sub_pos.mpr (hx i)).ne') using 1
    ext y; simp
  convert hsum.neg using 1
  ext y; simp [lbSlack_eq]

/-- Exact coordinate gradient of `logBarrier A b` on `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
theorem gradient_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    gradient (logBarrier A b) x =
      -WithLp.toLp 2 (Aᵀ *ᵥ fun i ↦ ((A *ᵥ x.ofLp) i - b i)⁻¹) := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, (hasFDerivAt_logBarrier A b hx).fderiv]
  ext v
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lbRowCLM_apply, lbSlack_eq,
    toDual_apply_apply, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    neg_inj]
  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rfl

private lemma hasFDerivAt_fderiv_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    HasFDerivAt (fderiv ℝ (logBarrier A b))
      (∑ i : Fin m, (((lbSlack A b i x) ^ 2)⁻¹ • lbRowCLM A i).smulRight (lbRowCLM A i)) x := by
  have hev : fderiv ℝ (logBarrier A b) =ᶠ[nhds x]
      fun y ↦ -∑ i : Fin m, (lbSlack A b i y)⁻¹ • lbRowCLM A i := by
    filter_upwards [(isOpen_lbDomain A b).mem_nhds hx] with y hy
    exact (hasFDerivAt_logBarrier A b hy).fderiv
  rw [Filter.EventuallyEq.hasFDerivAt_iff hev]
  have hterm : ∀ i : Fin m, HasFDerivAt (fun y ↦ (lbSlack A b i y)⁻¹ • lbRowCLM A i)
      (((-(lbSlack A b i x ^ 2)⁻¹) • lbRowCLM A i).smulRight (lbRowCLM A i)) x := by
    intro i
    have hs_ne : lbSlack A b i x ≠ 0 := by rw [lbSlack_eq]; exact (sub_pos.mpr (hx i)).ne'
    exact ((hasDerivAt_inv hs_ne).comp_hasFDerivAt x (hasFDerivAt_lbSlack A b i x)).smul_const
      (lbRowCLM A i)
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, (lbSlack A b i y)⁻¹ • lbRowCLM A i)
      (∑ i : Fin m,
        (((-(lbSlack A b i x ^ 2)⁻¹) • lbRowCLM A i).smulRight (lbRowCLM A i))) x := by
    convert HasFDerivAt.sum fun i _ ↦ hterm i using 1
    ext y; simp
  convert hsum.neg using 1
  ext v u; simp

private lemma diagonal_transpose {m : ℕ} (w : Fin m → ℝ) :
    (Matrix.diagonal w)ᵀ = Matrix.diagonal w := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private lemma diagonal_mulVec_apply {m : ℕ} (w z : Fin m → ℝ) (i : Fin m) :
    (Matrix.diagonal w *ᵥ z) i = w i * z i := by
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private lemma transpose_mul_diagonal_mul_quad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Aᵀ * Matrix.diagonal w * A) *ᵥ v) = ∑ i : Fin m, w i * ((A *ᵥ v) i) ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, diagonal_mulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact Hessian matrix of `logBarrier A b` on `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
theorem hessianMat_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    hessianMat (logBarrier A b) x =
      Aᵀ * Matrix.diagonal (fun i ↦ (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹) * A := by
  ext j k
  rw [hessianMat_apply, (hasFDerivAt_fderiv_logBarrier A b hx).fderiv]
  have he : ∀ (r : Fin n) (s : Fin m),
      (A *ᵥ (EuclideanSpace.single r (1 : ℝ)).ofLp) s = A s r :=
    fun r s ↦ by simp [Matrix.mulVec, dotProduct]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lbRowCLM_apply, lbSlack_eq, he]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

private lemma iteratedFDeriv_three_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) (u : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 3 (logBarrier A b) x ![u, u, u] =
      -2 * ∑ i : Fin m, ((A *ᵥ u.ofLp) i / ((A *ᵥ x.ofLp) i - b i)) ^ 3 := by
  let P := {y : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ y.ofLp) i}
  have hcd_at : ContDiffAt ℝ 3 (logBarrier A b) x :=
    (contDiffOn_logBarrier A b).contDiffAt ((isOpen_lbDomain A b).mem_nhds hx)
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (logBarrier A b)) x :=
    hcd_at.differentiableAt_iteratedFDeriv (by norm_num : (2 : WithTop ℕ∞) < 3)
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ ![u, u]
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ iteratedFDeriv ℝ 2 (logBarrier A b) (x + s • u) ![u, u])
      (iteratedFDeriv ℝ 3 (logBarrier A b) x ![u, u, u]) 0 := by
    have h1 := (ev.hasFDerivAt.comp x hd2.hasFDerivAt).comp_hasDerivAt_of_eq 0 hγ (by simp)
    have h3 : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (logBarrier A b)) x)) u =
        iteratedFDeriv ℝ 3 (logBarrier A b) x ![u, u, u] := by
      have htail : Fin.tail ![u, u, u] = ![u, u] := by ext i; fin_cases i <;> rfl
      change fderiv ℝ (iteratedFDeriv ℝ 2 (logBarrier A b)) x u ![u, u] =
        iteratedFDeriv ℝ 3 (logBarrier A b) x ![u, u, u]
      rw [iteratedFDeriv_succ_apply_left (m := ![u, u, u]), htail]; rfl
    simpa only [Function.comp_def, ev, ContinuousMultilinearMap.apply_apply, h3] using h1
  have hγ_mem : ∀ᶠ s : ℝ in nhds 0, x + s • u ∈ P :=
    hγ.continuousAt.preimage_mem_nhds (by simpa using (isOpen_lbDomain A b).mem_nhds hx)
  have hev : (fun s : ℝ ↦ iteratedFDeriv ℝ 2 (logBarrier A b) (x + s • u) ![u, u]) =ᶠ[nhds 0]
      fun s : ℝ ↦ ∑ i : Fin m, ((lbSlack A b i x + s * lbRowCLM A i u) ^ 2)⁻¹ *
        lbRowCLM A i u * lbRowCLM A i u := by
    filter_upwards [hγ_mem] with s hs
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ (logBarrier A b)) (x + s • u) u u = _
    rw [(hasFDerivAt_fderiv_logBarrier A b hs).fderiv]
    have hsl : ∀ i : Fin m,
        lbSlack A b i (x + s • u) = lbSlack A b i x + s * lbRowCLM A i u :=
      fun i ↦ by simp only [lbSlack, map_add, map_smul, smul_eq_mul]; ring
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hsl]
  have hterm : ∀ i : Fin m, HasDerivAt
      (fun s : ℝ ↦ ((lbSlack A b i x + s * lbRowCLM A i u) ^ 2)⁻¹ *
        lbRowCLM A i u * lbRowCLM A i u)
      (-2 * ((A *ᵥ u.ofLp) i / ((A *ᵥ x.ofLp) i - b i)) ^ 3) 0 := by
    intro i
    have hs_pos : 0 < lbSlack A b i x := by rw [lbSlack_eq]; exact sub_pos.mpr (hx i)
    have hlin : HasDerivAt (fun s : ℝ ↦ lbSlack A b i x + s * lbRowCLM A i u)
        (lbRowCLM A i u) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).mul_const (lbRowCLM A i u)).const_add (lbSlack A b i x)
    have hsq : HasDerivAt (fun s : ℝ ↦ (lbSlack A b i x + s * lbRowCLM A i u) ^ 2)
        (2 * (lbSlack A b i x + 0 * lbRowCLM A i u) ^ 1 * lbRowCLM A i u) 0 := hlin.pow 2
    have hsq0 : (lbSlack A b i x + 0 * lbRowCLM A i u) ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 hs_pos.ne'
    convert (hsq.inv hsq0).mul_const (lbRowCLM A i u * lbRowCLM A i u) using 1
    · ext s; simp only [Pi.inv_apply]; ring
    · rw [lbRowCLM_apply, lbSlack_eq]
      have hs0 : (A *ᵥ x.ofLp) i - b i ≠ 0 := (sub_pos.mpr (hx i)).ne'
      simp only [zero_mul, add_zero, pow_one]; field_simp [hs0]
  have hderiv_sum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin m, ((lbSlack A b i x + s * lbRowCLM A i u) ^ 2)⁻¹ *
        lbRowCLM A i u * lbRowCLM A i u)
      (-2 * ∑ i : Fin m, ((A *ᵥ u.ofLp) i / ((A *ᵥ x.ofLp) i - b i)) ^ 3) 0 := by
    rw [Finset.mul_sum]; convert HasDerivAt.sum fun i _ ↦ hterm i using 1; ext s; simp
  exact hcomp.unique (hderiv_sum.congr_of_eventuallyEq hev)

private lemma lbSlack_combo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x y : EuclideanSpace ℝ (Fin n)) {a c : ℝ} (hac : a + c = 1) :
    lbSlack A b i (a • x + c • y) = a * lbSlack A b i x + c * lbSlack A b i y := by
  simp only [lbSlack, map_add, map_smul, smul_eq_mul]
  calc a * lbRowCLM A i x + c * lbRowCLM A i y - b i
      = a * lbRowCLM A i x + c * lbRowCLM A i y - (a + c) * b i := by rw [hac, one_mul]
    _ = a * (lbRowCLM A i x - b i) + c * (lbRowCLM A i y - b i) := by ring

private lemma combo_pos_of_pos {s t a c : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) : 0 < a * s + c * t := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hc1 : c = 1 := by linarith
    simpa [hc1] using ht
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hs) (mul_nonneg hc ht.le)

private lemma neg_log_combo {s t a c : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    -Real.log (a * s + c * t) ≤ a * (-Real.log s) + c * (-Real.log t) := by
  have hsu : 0 < a * s + c * t := combo_pos_of_pos hs ht ha hc hac
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs hsu)
  have h2 := Real.log_le_sub_one_of_pos (div_pos ht hsu)
  rw [Real.log_div hs.ne' hsu.ne'] at h1
  rw [Real.log_div ht.ne' hsu.ne'] at h2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hc)
  have hrhs : a * (s / (a * s + c * t) - 1) + c * (t / (a * s + c * t) - 1) = 0 := by
    have hsu_ne : a * s + c * t ≠ 0 := hsu.ne'
    field_simp [hsu_ne]
    calc a * (s - (a * s + c * t)) + c * (t - (a * s + c * t))
        = (1 - (a + c)) * (a * s + c * t) := by ring
      _ = (a * s + c * t) * 0 := by rw [hac]; ring
  have hlhs : a * (Real.log s - Real.log (a * s + c * t)) +
      c * (Real.log t - Real.log (a * s + c * t)) =
      a * Real.log s + c * Real.log t - Real.log (a * s + c * t) := by
    calc a * (Real.log s - Real.log (a * s + c * t)) +
          c * (Real.log t - Real.log (a * s + c * t))
        = a * Real.log s + c * Real.log t - (a + c) * Real.log (a * s + c * t) := by ring
      _ = a * Real.log s + c * Real.log t - Real.log (a * s + c * t) := by rw [hac, one_mul]
  linarith

private lemma convexOn_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} (logBarrier A b) := by
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
  change ConvexOn ℝ P (logBarrier A b)
  refine ⟨?_, ?_⟩
  · intro x hx y hy a c ha hc hac i
    have hsx : 0 < lbSlack A b i x := by rw [lbSlack_eq]; exact sub_pos.mpr (hx i)
    have hsy : 0 < lbSlack A b i y := by rw [lbSlack_eq]; exact sub_pos.mpr (hy i)
    rw [← sub_pos, ← lbSlack_eq, lbSlack_combo A b i x y hac]
    exact combo_pos_of_pos hsx hsy ha hc hac
  · intro x hx y hy a c ha hc hac
    simp only [logBarrier_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hsx : 0 < lbSlack A b i x := by rw [lbSlack_eq]; exact sub_pos.mpr (hx i)
    have hsy : 0 < lbSlack A b i y := by rw [lbSlack_eq]; exact sub_pos.mpr (hy i)
    rw [← lbSlack_eq, ← lbSlack_eq, ← lbSlack_eq, lbSlack_combo A b i x y hac]
    exact neg_log_combo hsx hsy ha hc hac

private lemma posDef_hessianMat_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.mulVec) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    (hessianMat (logBarrier A b) x).PosDef := by
  rw [hessianMat_logBarrier A b hx]
  set w : Fin m → ℝ := fun i ↦ (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹
  have hw_pos : ∀ i, 0 < w i := fun i ↦ inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr (hx i)))
  have hsymm : (Aᵀ * Matrix.diagonal w * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v hv ↦ ?_
  rw [star_trivial, transpose_mul_diagonal_mul_quad]
  have hAv_ne : A *ᵥ v ≠ 0 := fun h0 ↦ hv (hA (by rw [h0, Matrix.mulVec_zero]))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, (A *ᵥ v) i₀ ≠ 0 := Function.ne_iff.mp hAv_ne
  exact lt_of_lt_of_le (mul_pos (hw_pos i₀) (sq_pos_of_ne_zero hi₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw_pos i).le (sq_nonneg _))
      (Finset.mem_univ i₀))

private lemma thirdDeriv_bound_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) (u : EuclideanSpace ℝ (Fin n)) :
    |iteratedFDeriv ℝ 3 (logBarrier A b) x ![u, u, u]| ≤
      2 * (u.ofLp ⬝ᵥ (hessianMat (logBarrier A b) x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) := by
  rw [iteratedFDeriv_three_logBarrier A b hx u, hessianMat_logBarrier A b hx,
    transpose_mul_diagonal_mul_quad]
  set y : Fin m → ℝ := fun i ↦ (A *ᵥ u.ofLp) i / ((A *ᵥ x.ofLp) i - b i)
  have hsum_y : ∑ i : Fin m, (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹ * ((A *ᵥ u.ofLp) i) ^ 2 =
      ∑ i : Fin m, y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [y]; field_simp
  rw [hsum_y, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set S : ℝ := ∑ i : Fin m, y i ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
  have hy_le : ∀ i : Fin m, |y i| ≤ S ^ ((1 : ℝ) / 2) := by
    intro i
    have hsq : |y i| ^ 2 ≤ S := by
      rw [sq_abs]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
    calc |y i| = (|y i| ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
      _ ≤ S ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
  calc |∑ i : Fin m, y i ^ 3|
      ≤ ∑ i : Fin m, |y i ^ 3| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |y i| * y i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_pow, show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq_abs]
    _ ≤ ∑ i : Fin m, S ^ ((1 : ℝ) / 2) * y i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hy_le i) (sq_nonneg _)
    _ = S ^ ((1 : ℝ) / 2) * S := by rw [← Finset.mul_sum]
    _ = S ^ ((3 : ℝ) / 2) := by
        conv_rhs => rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num]
        rw [Real.rpow_add_one' hS_nonneg (by norm_num)]

private lemma newtonDecrement_sq_logBarrier_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.mulVec) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    (gradient (logBarrier A b) x).ofLp ⬝ᵥ
      ((hessianMat (logBarrier A b) x)⁻¹ *ᵥ (gradient (logBarrier A b) x).ofLp) ≤ (m : ℝ) := by
  have hH_pos : (hessianMat (logBarrier A b) x).PosDef := posDef_hessianMat_logBarrier A hA b hx
  rw [gradient_logBarrier A b hx, hessianMat_logBarrier A b hx]
  set w : Fin m → ℝ := fun i ↦ ((A *ᵥ x.ofLp) i - b i)⁻¹
  set B : Matrix (Fin m) (Fin n) ℝ := Matrix.diagonal w * A
  have hdiag_sq : Matrix.diagonal w * Matrix.diagonal w =
      Matrix.diagonal (fun i ↦ (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, w, sq]
  have hB_gram :
      Bᵀ * B = Aᵀ * Matrix.diagonal (fun i ↦ (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹) * A := by
    simp only [B, Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal w), hdiag_sq]
  have hgrad_eq : Aᵀ *ᵥ w = Bᵀ *ᵥ (fun _ ↦ 1) := by
    rw [Matrix.transpose_mul, diagonal_transpose, ← Matrix.mulVec_mulVec]
    congr 1; ext i; simp [diagonal_mulVec_apply]
  rw [WithLp.ofLp_neg, WithLp.ofLp_toLp, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg, hgrad_eq, ← hB_gram]
  set H : Matrix (Fin n) (Fin n) ℝ := Bᵀ * B
  have hH : H.PosDef := by
    simpa only [H, hB_gram, ← hessianMat_logBarrier A b hx] using hH_pos
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hH_symm : Hᵀ = H := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hH_inv_symm : H⁻¹ᵀ = H⁻¹ := by rw [Matrix.transpose_nonsing_inv, hH_symm]
  let P_B : Matrix (Fin m) (Fin m) ℝ := B * H⁻¹ * Bᵀ
  let M : Matrix (Fin m) (Fin m) ℝ := 1 - P_B
  let ones : Fin m → ℝ := fun _ ↦ 1
  have hP_symm : P_Bᵀ = P_B := by
    simp only [P_B, Matrix.transpose_mul, Matrix.transpose_transpose, hH_inv_symm,
      Matrix.mul_assoc]
  have hP_idem : P_B * P_B = P_B := by
    simp only [P_B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᵀ B (H⁻¹ * Bᵀ), show Bᵀ * B = H from rfl,
      ← Matrix.mul_assoc H⁻¹ H (H⁻¹ * Bᵀ), Matrix.nonsing_inv_mul H hH_det, Matrix.one_mul]
  have hM_gram : Mᵀ * M = M := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hP_idem]
    simp only [M]; abel
  have hnonneg : 0 ≤ ones ⬝ᵥ (M *ᵥ ones) := by
    have hsq : 0 ≤ (M *ᵥ ones) ⬝ᵥ (M *ᵥ ones) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hM_gram, dotProduct_comm] at hsq
  have hquad_P : (Bᵀ *ᵥ ones) ⬝ᵥ (H⁻¹ *ᵥ (Bᵀ *ᵥ ones)) = ones ⬝ᵥ (P_B *ᵥ ones) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
    simp only [P_B, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hones_dot : ones ⬝ᵥ ones = (m : ℝ) := by simp [ones, dotProduct]
  rw [hquad_P]
  have hsub : ones ⬝ᵥ (M *ᵥ ones) = (m : ℝ) - ones ⬝ᵥ (P_B *ᵥ ones) := by
    simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hones_dot]
  linarith

private lemma tendsto_frontier_logBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    Filter.Tendsto (logBarrier A b) (nhdsWithin x₀ {x | ∀ i, b i < (A *ᵥ x.ofLp) i})
      Filter.atTop := by
  let P := {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}
  have hP_open : IsOpen P := isOpen_lbDomain A b
  rw [frontier_eq_closure_inter_closure, hP_open.isClosed_compl.closure_eq] at hx₀
  obtain ⟨hx₀_cl, hx₀_not⟩ := hx₀
  have hcont_sl : ∀ i : Fin m, Continuous (lbSlack A b i) :=
    fun i ↦ (lbRowCLM A i).continuous.sub continuous_const
  have hsl_nonneg : ∀ i : Fin m, 0 ≤ lbSlack A b i x₀ := by
    intro i
    have hsub : P ⊆ lbSlack A b i ⁻¹' Set.Ici 0 := fun x hx ↦ by
      rw [Set.mem_preimage, Set.mem_Ici, lbSlack_eq]
      exact (sub_pos.mpr (hx i)).le
    exact (closure_minimal hsub (isClosed_Ici.preimage (hcont_sl i))) hx₀_cl
  have hex_le : ∃ i₀ : Fin m, lbSlack A b i₀ x₀ ≤ 0 := by
    by_contra hno; push Not at hno; apply hx₀_not
    intro i; have hi := hno i; rw [lbSlack_eq, sub_pos] at hi; exact hi
  obtain ⟨i₀, hi₀_le⟩ := hex_le
  have hi₀_zero : lbSlack A b i₀ x₀ = 0 := le_antisymm hi₀_le (hsl_nonneg i₀)
  have htend_i₀ : Filter.Tendsto (fun x ↦ -Real.log (lbSlack A b i₀ x))
      (nhdsWithin x₀ P) Filter.atTop := by
    refine Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
    have h0 : Filter.Tendsto (lbSlack A b i₀) (nhdsWithin x₀ P) (nhds 0) := by
      rw [← hi₀_zero]; exact (hcont_sl i₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    rw [Set.mem_Ioi, lbSlack_eq]; exact sub_pos.mpr (hx i₀)
  let C : ℝ := ∑ i ∈ Finset.univ.erase i₀, (-Real.log (lbSlack A b i x₀ + 1))
  have hev_bound : ∀ᶠ x in nhdsWithin x₀ P,
      -Real.log (lbSlack A b i₀ x) + C ≤ logBarrier A b x := by
    have hev_all :
        ∀ᶠ x in nhdsWithin x₀ P, ∀ i : Fin m, lbSlack A b i x < lbSlack A b i x₀ + 1 :=
      eventually_all.mpr fun i ↦ nhdsWithin_le_nhds
        ((hcont_sl i).continuousAt.tendsto.eventually (Iio_mem_nhds (by linarith)))
    filter_upwards [eventually_mem_nhdsWithin, hev_all] with x hx hx_ub
    have heq_sum : logBarrier A b x =
        -Real.log (lbSlack A b i₀ x) +
          ∑ i ∈ Finset.univ.erase i₀, (-Real.log (lbSlack A b i x)) := by
      rw [logBarrier_apply, ← Finset.sum_neg_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp_rw [lbSlack_eq]
    rw [heq_sum]; dsimp only [C]
    refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    have hpos_i : 0 < lbSlack A b i x := by rw [lbSlack_eq]; exact sub_pos.mpr (hx i)
    exact neg_le_neg (Real.log_le_log hpos_i (hx_ub i).le)
  exact Filter.tendsto_atTop_mono' _ hev_bound
    (Filter.tendsto_atTop_add_const_right _ C htend_i₀)

/-- **Standard logarithmic barrier theorem**: for any `A : Matrix (Fin m) (Fin n) ℝ` with
injective `A.mulVec` and any `b : Fin m → ℝ`, `logBarrier A b` is an `m`-self-concordant barrier
on `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
theorem isSelfConcordantBarrierOn_logBarrier {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec) (b : Fin m → ℝ) :
    IsSelfConcordantBarrierOn {x | ∀ i, b i < (A *ᵥ x.ofLp) i} (logBarrier A b) (m : ℝ) := by
  exact ⟨Nat.cast_nonneg m, contDiffOn_logBarrier A b, convexOn_logBarrier A b,
    fun _ hx ↦ posDef_hessianMat_logBarrier A hA b hx,
    fun _ hx u ↦ thirdDeriv_bound_logBarrier A b hx u,
    fun _ hx ↦ newtonDecrement_sq_logBarrier_le A hA b hx,
    fun _ hx₀ ↦ tendsto_frontier_logBarrier A b hx₀⟩

end LogBarrier

/-! ### Sharpness Obstructions in Dimension One -/

section SharpnessWitnesses

private lemma riccati_sub_inv_ge {g₁ g₂ : ℝ → ℝ} {a b ν : ℝ} (hab : a < b) (hν : 0 < ν)
    (hg₁ : ∀ t ∈ Set.Icc a b, HasDerivAt g₁ (g₂ t) t)
    (hg₂_cont : ContinuousOn g₂ (Set.Icc a b))
    (hg₁_ne : ∀ t ∈ Set.Icc a b, g₁ t ≠ 0)
    (hbound : ∀ t ∈ Set.Icc a b, (g₁ t) ^ 2 ≤ ν * g₂ t) :
    (b - a) / ν ≤ (g₁ a)⁻¹ - (g₁ b)⁻¹ := by
  have hq_deriv :
      ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s ↦ -(g₁ s)⁻¹) (g₂ t / (g₁ t) ^ 2) t := by
    intro t ht; rw [Set.uIcc_of_le hab.le] at ht
    convert ((hg₁ t ht).inv (hg₁_ne t ht)).neg using 1; ring
  have hquot_cont : ContinuousOn (fun t ↦ g₂ t / (g₁ t) ^ 2) (Set.Icc a b) :=
    hg₂_cont.div (ContinuousOn.pow (fun t ht ↦ (hg₁ t ht).continuousAt.continuousWithinAt) 2)
      fun t ht ↦ pow_ne_zero 2 (hg₁_ne t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hq_deriv
    (hquot_cont.intervalIntegrable_of_Icc hab.le)
  have hle_int : (∫ _ in a..b, (1 / ν)) ≤ ∫ t in a..b, g₂ t / (g₁ t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hquot_cont.intervalIntegrable_of_Icc hab.le) fun t ht ↦ ?_
    rw [div_le_div_iff₀ hν (sq_pos_of_ne_zero (hg₁_ne t ht))]; linarith [hbound t ht]
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hle_int
  have hdiv : (b - a) * (1 / ν) = (b - a) / ν := by ring
  linarith

/-- No function `ψ : EuclideanSpace ℝ (Fin 1) → ℝ` can be a `ν`-self-concordant barrier on
`Set.univ` for any `ν : ℝ`, showing that line-freeness is indispensable for finite-parameter
barriers. -/
theorem not_isSelfConcordantBarrierOn_univ_fin_one (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (ν : ℝ) :
    ¬IsSelfConcordantBarrierOn Set.univ ψ ν := by
  intro hψ
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hψ_cd : ContDiff ℝ 3 ψ := contDiffOn_univ.mp hψ.2.1
  let g₁ : ℝ → ℝ := fun t ↦ (gradient ψ (t • e₀)).ofLp 0
  let g₂ : ℝ → ℝ := fun t ↦ hessianMat ψ (t • e₀) 0 0
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := by
    intro t
    have hγ : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have hg := ((hψ_cd.of_le (by norm_num)).contDiffAt (x := t • e₀)).hasDerivAt_gradient_comp hγ
    have hp := (innerSL ℝ e₀).hasFDerivAt.comp_hasDerivAt t hg
    have heq : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪e₀, w⟫_ℝ = w.ofLp 0 :=
      fun w ↦ by simp [e₀, EuclideanSpace.inner_single_left]
    have hhess : ⟪e₀, TauCeti.hessianOperator ψ (t • e₀) e₀⟫_ℝ = g₂ t := by
      rw [real_inner_comm, ← dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
      simp [e₀, g₂, dotProduct, Matrix.mulVec]
    convert hp using 1
    · ext s; exact (heq (gradient ψ (s • e₀))).symm
    · exact hhess.symm
  have hg₂_pos : ∀ t : ℝ, 0 < g₂ t := fun t ↦
    (hψ.2.2.2.1 (t • e₀) (Set.mem_univ _)).diag_pos (i := 0)
  have hg₂_cont : Continuous g₂ :=
    ((continuous_hessianMat (hψ_cd.of_le (by norm_num))).comp
      (continuous_id.smul continuous_const)).matrix_elem 0 0
  have hquad_bound : ∀ t : ℝ, (g₁ t) ^ 2 ≤ ν * g₂ t := by
    intro t
    have hle := hψ.2.2.2.2.2.1 (t • e₀) (Set.mem_univ _)
    have hdet : IsUnit (hessianMat ψ (t • e₀)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hψ.2.2.2.1 (t • e₀) (Set.mem_univ _)).isUnit
    have hinv00 : (hessianMat ψ (t • e₀))⁻¹ 0 0 = (g₂ t)⁻¹ := by
      have hmul : (hessianMat ψ (t • e₀) * (hessianMat ψ (t • e₀))⁻¹) 0 0 = 1 := by
        rw [Matrix.mul_nonsing_inv _ hdet]; rfl
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    have hv : (gradient ψ (t • e₀)).ofLp ⬝ᵥ
        ((hessianMat ψ (t • e₀))⁻¹ *ᵥ (gradient ψ (t • e₀)).ofLp) = (g₁ t) ^ 2 / g₂ t := by
      simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hinv00, g₁]; ring
    rw [hv, div_le_iff₀ (hg₂_pos t)] at hle; exact hle
  have hg₁_mono : StrictMono g₁ := fun s t hst ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hg₁_deriv u) (hg₂_cont.intervalIntegrable s t)
    have hpos := intervalIntegral.integral_pos hst hg₂_cont.continuousOn
      (fun u _ ↦ (hg₂_pos u).le) ⟨s, Set.left_mem_Icc.mpr hst.le, hg₂_pos s⟩
    linarith
  have hν_pos : 0 < ν := by
    rcases eq_or_lt_of_le hψ.1 with rfl | hpos
    · have h0 : g₁ 0 = 0 := by nlinarith [hquad_bound 0]
      have h1 : g₁ 1 = 0 := by nlinarith [hquad_bound 1]
      exact absurd (h0.trans h1.symm) (hg₁_mono zero_lt_one).ne
    · exact hpos
  rcases lt_or_ge 0 (g₁ 1) with hg1_pos | hg1_nonpos
  · set b : ℝ := 1 + ν / g₁ 1
    have h1b : (1 : ℝ) < b := lt_add_of_pos_right 1 (div_pos hν_pos hg1_pos)
    have hge1 : ∀ t ∈ Set.Icc (1 : ℝ) b, 0 < g₁ t :=
      fun t ht ↦ hg1_pos.trans_le (hg₁_mono.monotone ht.1)
    have hric := riccati_sub_inv_ge h1b hν_pos (fun t _ ↦ hg₁_deriv t)
      hg₂_cont.continuousOn (fun t ht ↦ (hge1 t ht).ne') (fun t _ ↦ hquad_bound t)
    have hb_sub : (b - 1) / ν = (g₁ 1)⁻¹ := by
      simp only [b, add_sub_cancel_left]; field_simp [hν_pos.ne']
    rw [hb_sub] at hric; linarith [inv_pos.mpr (hge1 b ⟨h1b.le, le_rfl⟩)]
  · have hg0_neg : g₁ 0 < 0 := (hg₁_mono zero_lt_one).trans_le hg1_nonpos
    set a : ℝ := -(ν / (-g₁ 0))
    have ha0 : a < 0 := neg_lt_zero.mpr (div_pos hν_pos (neg_pos.mpr hg0_neg))
    have hle0 : ∀ t ∈ Set.Icc a (0 : ℝ), g₁ t < 0 :=
      fun t ht ↦ (hg₁_mono.monotone ht.2).trans_lt hg0_neg
    have hric := riccati_sub_inv_ge ha0 hν_pos (fun t _ ↦ hg₁_deriv t)
      hg₂_cont.continuousOn (fun t ht ↦ (hle0 t ht).ne) (fun t _ ↦ hquad_bound t)
    have ha_sub : (0 - a) / ν = -(g₁ 0)⁻¹ := by
      simp only [a, zero_sub, neg_neg]; field_simp [hν_pos.ne']
    rw [ha_sub] at hric; linarith [inv_lt_zero.mpr (hle0 a ⟨le_rfl, ha0.le⟩)]

/-- Since `Real.log 1 = 0`, no function `ψ : EuclideanSpace ℝ (Fin 1) → ℝ` can be a
`(C * 1 * (Real.log 1) ^ 5)`-self-concordant barrier on `{x | 0 < x.ofLp 0}`, showing that
polylogarithmic-in-`m` barrier bounds require at least `2 ≤ m`. -/
theorem not_isSelfConcordantBarrierOn_log_one (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (C : ℝ) :
    ¬IsSelfConcordantBarrierOn {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0} ψ
      (C * 1 * (Real.log 1) ^ 5) := by
  intro hψ
  have hν0 : C * 1 * (Real.log 1) ^ 5 = 0 := by rw [Real.log_one]; ring
  rw [hν0, isSelfConcordantBarrierOn_iff] at hψ
  obtain ⟨_, hψ_cd, _, hψ_pos, _, hψ_dec, _⟩ := hψ
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x.ofLp 0}
  have hP_open : IsOpen P := isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hx₁ : x₁ ∈ P := by simp [P, x₁]
  have hgrad0 : ∀ x ∈ P, gradient ψ x = 0 := by
    intro x hx
    by_contra hg_ne
    have hlp_ne : (gradient ψ x).ofLp ≠ 0 := fun h0 ↦ hg_ne ((WithLp.ofLp_eq_zero _).mp h0)
    have hpos : 0 < (gradient ψ x).ofLp ⬝ᵥ ((hessianMat ψ x)⁻¹ *ᵥ (gradient ψ x).ofLp) := by
      simpa only [star_trivial] using (hψ_pos x hx).inv.dotProduct_mulVec_pos hlp_ne
    linarith [hψ_dec x hx]
  have hfderiv_ev :
      fderiv ℝ ψ =ᶠ[nhds x₁] (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
    filter_upwards [hP_open.mem_nhds hx₁] with x hx
    have hdiff : DifferentiableAt ℝ ψ x :=
      (hψ_cd.contDiffAt (hP_open.mem_nhds hx)).differentiableAt (by norm_num)
    rw [hdiff.hasGradientAt.hasFDerivAt.fderiv, hgrad0 x hx, map_zero]
  have hhess0 : hessianMat ψ x₁ 0 0 = 0 := by
    rw [hessianMat_apply, hfderiv_ev.fderiv_eq, fderiv_const_apply]; simp
  exact (hψ_pos x₁ hx₁).diag_pos (i := 0) |>.ne' hhess0

end SharpnessWitnesses

end Optimization
