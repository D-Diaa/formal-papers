module

public import PaperLib.Optimization.ScaledRelativeGraph.Classes
public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Scaled Relative Graphs for Davis–Yin Three-Operator Splitting

Formalizes the relaxed and set-valued Davis–Yin splitting (DYS) operators
`MonotoneOperator.relaxedDavisYinOp` and `MonotoneOperator.setDavisYinOp`, the DYS SRG polynomial
symbol `MonotoneOperator.dysSymbol` and symbol set `MonotoneOperator.dysSymbolSet`, and the sharp
three-disk DYS Lipschitz bound `MonotoneOperator.srg_davisYinClass_lipschitz_eq_sup_norm` (requiring
both `classResolvent α 𝒜` and `𝒞` to have closed-disk finite SRGs, while allowing `ℬ` to be any
SRG-full monotone class).

## Main declarations

- `MonotoneOperator.relaxedDavisYinOp`, `MonotoneOperator.relaxedDavisYinOp_one`
- `MonotoneOperator.setDavisYinOp`, `MonotoneOperator.setDavisYinOp_eq_singleton_relaxedDavisYinOp`
- `MonotoneOperator.isAtMostSingleValued_setDavisYinOp`
- `MonotoneOperator.dysSymbol`, `MonotoneOperator.dysSymbolSet`
- `MonotoneOperator.srg_davisYinClass_lipschitz_le_sup_norm`
- `MonotoneOperator.srg_davisYinClass_lipschitz_eq_sup_norm`
-/

public section

noncomputable section

open Metric Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MonotoneOperator

universe u v

private abbrev E2 : Type v := PiLp 2 (fun _ : ULift.{v} (Fin 2) ↦ ℝ)

private noncomputable def vec2 (a b : ℝ) : E2.{v} :=
  WithLp.toLp 2 fun i ↦ if i.down = 0 then a else b

private lemma vec2_zero : vec2.{v} 0 0 = 0 := by
  apply (WithLp.ofLp_injective 2); funext i; simp [vec2]

private lemma vec2_eq_of_any (x : E2.{v}) :
    x = vec2 (x.ofLp (ULift.up 0)) (x.ofLp (ULift.up 1)) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2.{v} a₁ b₁ - vec2.{v} a₂ b₂ = vec2.{v} (a₁ - a₂) (b₁ - b₂) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2.{v} a₁ b₁, vec2.{v} a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  have huniv : (Finset.univ : Finset (ULift.{v} (Fin 2))) = {ULift.up 0, ULift.up 1} := by
    ext ⟨j⟩; fin_cases j <;> simp
  have hne : (ULift.up 0 : ULift.{v} (Fin 2)) ≠ ULift.up 1 := fun h ↦
    Fin.zero_ne_one (congrArg ULift.down h)
  rw [PiLp.inner_apply, huniv, Finset.sum_pair hne]; simp [vec2, mul_comm]

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2.{v} a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring

private lemma vec2_one_zero_ne_zero : vec2.{v} 1 0 ≠ 0 := fun h ↦ by
  have hn := congrArg (fun v : E2.{v} ↦ ‖v‖ ^ 2) h
  norm_num [norm_sq_vec2] at hn

private lemma norm_vec2_one_zero : ‖vec2.{v} 1 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec2]; ring)

private noncomputable def rotScale (z : ℂ) (x : E2.{v}) : E2.{v} :=
  vec2 (z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1))
    (z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1))

private lemma rotScale_zero (z : ℂ) : rotScale.{v} z 0 = 0 := by
  dsimp only [rotScale]; simp [vec2_zero]

private lemma rotScale_one (x : E2.{v}) : rotScale.{v} 1 x = x := by
  dsimp only [rotScale]; simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero,
    zero_add]
  exact (vec2_eq_of_any x).symm

private lemma rotScale_add (z w : ℂ) (x : E2.{v}) :
    rotScale.{v} (z + w) x = rotScale.{v} z x + rotScale.{v} w x := by
  dsimp only [rotScale]
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring

private lemma rotScale_sub_op (z w : ℂ) (x : E2.{v}) :
    rotScale.{v} (z - w) x = rotScale.{v} z x - rotScale.{v} w x := by
  dsimp only [rotScale]
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring

private lemma rotScale_smul_real (c : ℝ) (z : ℂ) (x : E2.{v}) :
    c • rotScale.{v} z x = rotScale.{v} ((c : ℂ) * z) x := by
  dsimp only [rotScale]
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring

private lemma rotScale_mul (z w : ℂ) (x : E2.{v}) :
    rotScale.{v} (z * w) x = rotScale.{v} z (rotScale.{v} w x) := by
  dsimp only [rotScale]
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring

private lemma rotScale_sub (z : ℂ) (x y : E2.{v}) :
    rotScale z x - rotScale z y =
      vec2 (z.re * (x - y).ofLp (ULift.up 0) - z.im * (x - y).ofLp (ULift.up 1))
        (z.im * (x - y).ofLp (ULift.up 0) + z.re * (x - y).ofLp (ULift.up 1)) := by
  dsimp only [rotScale]; rw [vec2_sub]; congr 1 <;> simp <;> ring

private lemma norm_rotScale_sub (z : ℂ) (x y : E2.{v}) :
    ‖rotScale z x - rotScale z y‖ = ‖z‖ * ‖x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, rotScale_sub, norm_sq_vec2]
  have hxy := norm_sq_vec2 ((x - y).ofLp (ULift.up 0)) ((x - y).ofLp (ULift.up 1))
  rw [← vec2_eq_of_any (x - y)] at hxy
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
  rw [hxy, hz]; ring

private lemma inner_rotScale_sub (z : ℂ) (x y : E2.{v}) :
    ⟪x - y, rotScale z x - rotScale z y⟫_ℝ = z.re * ‖x - y‖ ^ 2 := by
  have hxy_eq := vec2_eq_of_any (x - y)
  have hxy_sq := norm_sq_vec2 ((x - y).ofLp (ULift.up 0)) ((x - y).ofLp (ULift.up 1))
  rw [← hxy_eq] at hxy_sq
  conv_lhs => rw [hxy_eq, rotScale_sub]
  rw [inner_vec2, hxy_sq]; ring

private lemma srg_ofFun_rotScale_subset {𝒦 : Set HilbertOperator.{v}}
    {z : ℂ} (hz : z ∈ finiteClassSRG 𝒦) :
    srg (ofFun (rotScale.{v} z)) ⊆ classSRG 𝒦 := by
  intro w hw
  induction w using OnePoint.rec with
  | infty =>
    exact absurd (isAtMostSingleValued_ofFun (rotScale.{v} z)) (infty_mem_srg_iff.mp hw)
  | coe u =>
    obtain ⟨x, y, _, _, sgn, rfl, rfl, hxy, rfl⟩ := coe_mem_srg_iff.mp hw
    have hre : (srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn).re = z.re := by
      rw [srgPoint_re _ _ hxy, real_inner_comm, inner_rotScale_sub, mul_div_cancel_right₀ _
        (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)).ne']
    have hnorm : ‖srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn‖ = ‖z‖ := by
      rw [norm_srgPoint, norm_rotScale_sub, mul_div_cancel_right₀ _ (norm_sub_pos_iff.mpr hxy).ne']
    have him_sq : (srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn).im ^ 2 = z.im ^ 2 := by
      have hs1 : ‖srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn‖ ^ 2 =
          (srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn).re ^ 2 +
          (srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn).im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using
          (Complex.normSq_eq_norm_sq (srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn)).symm
      have hs2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
      have hre2 : (srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn).re ^ 2 = z.re ^ 2 := by
        rw [hre]
      have hn2 : ‖srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [hnorm]
      linarith [hs1, hs2, hre2, hn2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · rw [show srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn = z from Complex.ext hre him]
      exact (OnePoint.mem_finitePart_iff).mp hz
    · rw [show srgPoint (rotScale.{v} z x) (rotScale.{v} z y) x y sgn = conj z from
        Complex.ext (by simp [hre]) (by simp [him])]
      exact (OnePoint.mem_finitePart_iff).mp (conj_mem_finiteClassSRG_iff.mpr hz)

/-! ### Relaxed and Set-Valued Davis–Yin Splitting Operators -/

/-- Relaxed Davis–Yin splitting (DYS) operator for `(A, B, C)` with stepsize `α` and relaxation
(averaging) parameter `lam`:
`T x = x - lam • J_{α B}(x) + lam • J_{α A}(2 • J_{α B}(x) - x - α • C(J_{α B}(x)))`. -/
@[expose] noncomputable def relaxedDavisYinOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (C : H → H) (α lam : ℝ) (x : H) : H :=
  x - lam • resolvent B α x +
    lam • resolvent A α ((2 : ℝ) • resolvent B α x - x - α • C (resolvent B α x))

/-- Definitional unfolding of `MonotoneOperator.relaxedDavisYinOp`. -/
theorem relaxedDavisYinOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (C : H → H) (α lam : ℝ) :
    relaxedDavisYinOp A B C α lam = fun x ↦
      x - lam • resolvent B α x +
        lam • resolvent A α ((2 : ℝ) • resolvent B α x - x - α • C (resolvent B α x)) := rfl

/-- Pointwise evaluation of `MonotoneOperator.relaxedDavisYinOp`. -/
@[simp]
theorem relaxedDavisYinOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (C : H → H) (α lam : ℝ) (x : H) :
    relaxedDavisYinOp A B C α lam x =
      x - lam • resolvent B α x +
        lam • resolvent A α ((2 : ℝ) • resolvent B α x - x - α • C (resolvent B α x)) := rfl

/-- At `lam = 1`, `MonotoneOperator.relaxedDavisYinOp` coincides with `MonotoneOperator.davisYinOp`.
-/
@[simp]
theorem relaxedDavisYinOp_one {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (C : H → H) (α : ℝ) :
    relaxedDavisYinOp A B C α 1 = davisYinOp A B C α := by
  ext x; simp [relaxedDavisYinOp_apply, davisYinOp_apply]; abel

/-- Set-valued Davis–Yin splitting operator `T_{A, B, C, α, lam} : H → Set H` defined from
`setResolvent` so that `effectiveDomain` records exact resolvent-domain membership. -/
@[expose] def setDavisYinOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B C : H → Set H) (α lam : ℝ) (x : H) : Set H :=
  {w : H | ∃ zB ∈ setResolvent B α x, ∃ uC ∈ C zB,
    ∃ zA ∈ setResolvent A α ((2 : ℝ) • zB - x - α • uC), w = x - lam • zB + lam • zA}

/-- Definitional unfolding of `MonotoneOperator.setDavisYinOp`. -/
theorem setDavisYinOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B C : H → Set H) (α lam : ℝ) (x : H) :
    setDavisYinOp A B C α lam x =
      {w : H | ∃ zB ∈ setResolvent B α x, ∃ uC ∈ C zB,
        ∃ zA ∈ setResolvent A α ((2 : ℝ) • zB - x - α • uC), w = x - lam • zB + lam • zA} := rfl

/-- Membership characterization for `MonotoneOperator.setDavisYinOp`. -/
@[simp, grind =]
theorem mem_setDavisYinOp_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B C : H → Set H} {α lam : ℝ} {x w : H} :
    w ∈ setDavisYinOp A B C α lam x ↔
      ∃ zB ∈ setResolvent B α x, ∃ uC ∈ C zB,
        ∃ zA ∈ setResolvent A α ((2 : ℝ) • zB - x - α • uC), w = x - lam • zB + lam • zA :=
  Iff.rfl

private lemma isAtMostSingleValued_setResolvent_of_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → Set H} (hA : IsSetMonotone A) {α : ℝ} (hα : 0 < α) :
    IsAtMostSingleValued (setResolvent A α) := by
  intro y z₁ hz₁ z₂ hz₂
  rw [mem_setResolvent_iff_mem hα.ne'] at hz₁ hz₂
  have hmono := hA hz₁ hz₂
  rw [← smul_sub, real_inner_smul_right, show (y - z₁) - (y - z₂) = -(z₁ - z₂) by abel,
    inner_neg_right, real_inner_self_eq_norm_sq, mul_neg] at hmono
  have hsq : α⁻¹ * ‖z₁ - z₂‖ ^ 2 ≤ 0 := by linarith
  have hle : ‖z₁ - z₂‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq (inv_pos.mpr hα)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))

/-- When `A` and `B` are monotone, `C` is at most single-valued, and `α > 0`, `setDavisYinOp` is
at most single-valued. -/
theorem isAtMostSingleValued_setDavisYinOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B C : H → Set H}
    (hA : IsSetMonotone A) (hB : IsSetMonotone B) (hC : IsAtMostSingleValued C)
    {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    IsAtMostSingleValued (setDavisYinOp A B C α lam) := by
  rintro x w₁ ⟨zB₁, hzB₁, uC₁, huC₁, zA₁, hzA₁, rfl⟩ w₂ ⟨zB₂, hzB₂, uC₂, huC₂, zA₂, hzA₂, rfl⟩
  have hB_sv := isAtMostSingleValued_setResolvent_of_monotone hB hα x hzB₁ hzB₂
  subst hB_sv
  have hC_sv := hC zB₁ huC₁ huC₂
  subst hC_sv
  have hA_sv := isAtMostSingleValued_setResolvent_of_monotone hA hα ((2 : ℝ) • zB₁ - x - α • uC₁)
    hzA₁ hzA₂
  subst hA_sv
  rfl

/-- For maximally monotone `A, B`, single-valued `C : H → H`, and `α > 0`, `setDavisYinOp`
equals the singleton `{relaxedDavisYinOp A B C α lam x}` everywhere. -/
theorem setDavisYinOp_eq_singleton_relaxedDavisYinOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (C : H → H)
    {α : ℝ} (hα : 0 < α) (lam : ℝ) (x : H) :
    setDavisYinOp A B (ofFun C) α lam x = {relaxedDavisYinOp A B C α lam x} := by
  ext w
  rw [mem_setDavisYinOp_iff, Set.mem_singleton_iff]
  simp only [hB.setResolvent_eq_singleton_resolvent hα, Set.mem_singleton_iff, exists_eq_left,
    mem_ofFun_iff, hA.setResolvent_eq_singleton_resolvent hα, relaxedDavisYinOp_apply]

/-! ### DYS Polynomial Symbol and Operator-Class Bound -/

/-- Characteristic polynomial symbol
`ζ_DYS(zA, zB, zC; α, lam) = 1 - lam * zB + lam * zA * (2 * zB - 1 - α * zC * zB)`. -/
@[expose] noncomputable def dysSymbol (α lam : ℝ) (zA zB zC : ℂ) : ℂ :=
  1 - (lam : ℂ) * zB + (lam : ℂ) * zA * (2 * zB - 1 - (α : ℂ) * zC * zB)

/-- Definitional unfolding of `MonotoneOperator.dysSymbol`. -/
theorem dysSymbol_def (α lam : ℝ) (zA zB zC : ℂ) :
    dysSymbol α lam zA zB zC =
      1 - (lam : ℂ) * zB + (lam : ℂ) * zA * (2 * zB - 1 - (α : ℂ) * zC * zB) := rfl

/-- Evaluation equation for `MonotoneOperator.dysSymbol`. -/
@[simp]
theorem dysSymbol_apply (α lam : ℝ) (zA zB zC : ℂ) :
    dysSymbol α lam zA zB zC =
      1 - (lam : ℂ) * zB + (lam : ℂ) * zA * (2 * zB - 1 - (α : ℂ) * zC * zB) := rfl

/-- Symmetric form of `MonotoneOperator.dysSymbol`. -/
theorem dysSymbol_eq_symm (α lam : ℝ) (zA zB zC : ℂ) :
    dysSymbol α lam zA zB zC =
      1 - (lam : ℂ) * zA - (lam : ℂ) * zB +
        (lam : ℂ) * (2 - (α : ℂ) * zC) * zA * zB := by
  simp only [dysSymbol_apply]; ring

/-- The image `𝒵^DYS_{𝒜, ℬ, 𝒞, α, lam}` of `dysSymbol α lam` over
`finiteClassSRG (classResolvent α 𝒜) × finiteClassSRG (classResolvent α ℬ) × finiteClassSRG 𝒞`. -/
@[expose] def dysSymbolSet (𝒜 ℬ 𝒞 : Set HilbertOperator.{u}) (α lam : ℝ) : Set ℂ :=
  {w : ℂ | ∃ zA ∈ finiteClassSRG (classResolvent α 𝒜),
    ∃ zB ∈ finiteClassSRG (classResolvent α ℬ),
    ∃ zC ∈ finiteClassSRG 𝒞,
    w = dysSymbol α lam zA zB zC}

/-- Definitional unfolding of `MonotoneOperator.dysSymbolSet`. -/
theorem dysSymbolSet_def (𝒜 ℬ 𝒞 : Set HilbertOperator.{u}) (α lam : ℝ) :
    dysSymbolSet 𝒜 ℬ 𝒞 α lam =
      {w : ℂ | ∃ zA ∈ finiteClassSRG (classResolvent α 𝒜),
        ∃ zB ∈ finiteClassSRG (classResolvent α ℬ),
        ∃ zC ∈ finiteClassSRG 𝒞,
        w = dysSymbol α lam zA zB zC} := rfl

/-- Membership characterization for `MonotoneOperator.dysSymbolSet`. -/
@[simp, grind =]
theorem mem_dysSymbolSet_iff {𝒜 ℬ 𝒞 : Set HilbertOperator.{u}} {α lam : ℝ} {w : ℂ} :
    w ∈ dysSymbolSet 𝒜 ℬ 𝒞 α lam ↔
      ∃ zA ∈ finiteClassSRG (classResolvent α 𝒜),
      ∃ zB ∈ finiteClassSRG (classResolvent α ℬ),
      ∃ zC ∈ finiteClassSRG 𝒞,
      w = dysSymbol α lam zA zB zC := Iff.rfl

private lemma norm_sub_smul_le_of_mem_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v x y : H} (hxy : x ≠ y) {c r : ℝ} (hr : 0 ≤ r)
    (hmem : srgPoint u v x y true ∈ Metric.closedBall (c : ℂ) r) :
    ‖(u - v) - c • (x - y)‖ ≤ r * ‖x - y‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hxy_pos.le)).mp ?_
  rw [mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have hsq : ‖srgPoint u v x y true‖ ^ 2 - 2 * c * (srgPoint u v x y true).re + c ^ 2 ≤ r ^ 2 := by
    have hz : ‖srgPoint u v x y true‖ ^ 2 =
        (srgPoint u v x y true).re ^ 2 + (srgPoint u v x y true).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using
        (Complex.normSq_eq_norm_sq (srgPoint u v x y true)).symm
    have hzc : ‖srgPoint u v x y true - (c : ℂ)‖ ^ 2 =
        ((srgPoint u v x y true).re - c) ^ 2 + (srgPoint u v x y true).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using
        (Complex.normSq_eq_norm_sq (srgPoint u v x y true - (c : ℂ))).symm
    have hp := pow_le_pow_left₀ (norm_nonneg _) hmem 2
    linarith [hz, hzc]
  rw [norm_srgPoint, srgPoint_re _ _ hxy] at hsq
  have hxy2 : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hxy_pos
  have hxy_ne : ‖x - y‖ ≠ 0 := hxy_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hsq hxy2.le
  have halg : ((‖u - v‖ / ‖x - y‖) ^ 2 - 2 * c * (⟪u - v, x - y⟫_ℝ / ‖x - y‖ ^ 2) + c ^ 2) *
      ‖x - y‖ ^ 2 =
      ‖u - v‖ ^ 2 - 2 * (c * ⟪u - v, x - y⟫_ℝ) + c ^ 2 * ‖x - y‖ ^ 2 := by
    rw [div_pow]; field_simp [hxy_ne]
  have hin : ⟪u - v, x - y⟫_ℝ = ⟪x - y, u - v⟫_ℝ := real_inner_comm _ _
  linarith [halg, hin]

private lemma bddAbove_dysSymbolSet {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {𝒜 ℬ 𝒞 : Set HilbertOperator.{u}} (hℬ_mono : ℬ ⊆ monotoneClass.{u})
    {cA rA cC rC : ℝ}
    (hA_ball : finiteClassSRG (classResolvent α 𝒜) = Metric.closedBall (cA : ℂ) rA)
    (hC_ball : finiteClassSRG 𝒞 = Metric.closedBall (cC : ℂ) rC) :
    BddAbove (Complex.normSet (dysSymbolSet 𝒜 ℬ 𝒞 α lam)) := by
  let M : ℝ := 1 + lam + lam * (|cA| + rA) * (3 + α * (|cC| + rC))
  refine ⟨M, ?_⟩
  rintro _ ⟨u, ⟨zA, hzA, zB, hzB, zC, hzC, rfl⟩, rfl⟩
  have hzA_bd : ‖zA‖ ≤ |cA| + rA := by
    rw [hA_ball, Metric.mem_closedBall, dist_eq_norm] at hzA
    calc ‖zA‖ = ‖(zA - (cA : ℂ)) + (cA : ℂ)‖ := by ring_nf
      _ ≤ ‖zA - (cA : ℂ)‖ + ‖(cA : ℂ)‖ := norm_add_le _ _
      _ ≤ rA + |cA| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ = |cA| + rA := add_comm _ _
  have hzC_bd : ‖zC‖ ≤ |cC| + rC := by
    rw [hC_ball, Metric.mem_closedBall, dist_eq_norm] at hzC
    calc ‖zC‖ = ‖(zC - (cC : ℂ)) + (cC : ℂ)‖ := by ring_nf
      _ ≤ ‖zC - (cC : ℂ)‖ + ‖(cC : ℂ)‖ := norm_add_le _ _
      _ ≤ rC + |cC| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ = |cC| + rC := add_comm _ _
  have hzB_bd : ‖zB‖ ≤ 1 := by
    have hzB_mono : (zB : OnePoint ℂ) ∈ classSRG (classResolvent α monotoneClass.{u}) := by
      have hres : classResolvent α ℬ ⊆ classResolvent α monotoneClass.{u} := by
        rintro T ⟨B, hB, rfl⟩
        exact mem_classResolvent_iff.mpr ⟨B, hℬ_mono hB, rfl⟩
      exact classSRG_mono hres ((OnePoint.mem_finitePart_iff).mp hzB)
    rw [classSRG_classResolvent_monotoneClass hα] at hzB_mono
    obtain ⟨w, hw, hw_eq⟩ := hzB_mono
    have hzw : zB = w := OnePoint.coe_eq_coe.mp hw_eq.symm
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [hzw]
    calc ‖w‖ = ‖(w - (((1 / 2 : ℝ) : ℂ))) + (((1 / 2 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖w - (((1 / 2 : ℝ) : ℂ))‖ + ‖(((1 / 2 : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; linarith
      _ = 1 := by norm_num
  have h1 : ‖(1 - (lam : ℂ) * zB)‖ ≤ 1 + lam := by
    calc ‖1 - (lam : ℂ) * zB‖ ≤ ‖(1 : ℂ)‖ + ‖(lam : ℂ) * zB‖ := norm_sub_le _ _
      _ = 1 + lam * ‖zB‖ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      _ ≤ 1 + lam := by nlinarith [hlam.le]
  have h2 : ‖2 * zB - 1 - (α : ℂ) * zC * zB‖ ≤ 3 + α * (|cC| + rC) := by
    calc ‖2 * zB - 1 - (α : ℂ) * zC * zB‖
        ≤ ‖2 * zB - 1‖ + ‖(α : ℂ) * zC * zB‖ := norm_sub_le _ _
      _ ≤ (‖(2 : ℂ) * zB‖ + ‖(1 : ℂ)‖) + (α * ‖zC‖ * ‖zB‖) := by
          have hsub : ‖2 * zB - 1‖ ≤ ‖(2 : ℂ) * zB‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          have hmul : ‖(α : ℂ) * zC * zB‖ = α * ‖zC‖ * ‖zB‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
          linarith
      _ = 2 * ‖zB‖ + 1 + α * ‖zC‖ * ‖zB‖ := by
          rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_one]
      _ ≤ 2 * 1 + 1 + α * (|cC| + rC) * 1 := by
          have hzc_nn : 0 ≤ |cC| + rC := (norm_nonneg zC).trans hzC_bd
          have hcz : ‖zC‖ * ‖zB‖ ≤ (|cC| + rC) * 1 :=
            mul_le_mul hzC_bd hzB_bd (norm_nonneg _) hzc_nn
          have hacz : α * (‖zC‖ * ‖zB‖) ≤ α * ((|cC| + rC) * 1) :=
            mul_le_mul_of_nonneg_left hcz hα.le
          linarith
      _ = 3 + α * (|cC| + rC) := by ring
  have h3 : ‖(lam : ℂ) * zA * (2 * zB - 1 - (α : ℂ) * zC * zB)‖ ≤
      lam * (|cA| + rA) * (3 + α * (|cC| + rC)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    have ha_nn : 0 ≤ |cA| + rA := (norm_nonneg zA).trans hzA_bd
    calc lam * ‖zA‖ * ‖2 * zB - 1 - (α : ℂ) * zC * zB‖
        ≤ lam * (|cA| + rA) * ‖2 * zB - 1 - (α : ℂ) * zC * zB‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzA_bd hlam.le)
            (norm_nonneg _)
      _ ≤ lam * (|cA| + rA) * (3 + α * (|cC| + rC)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hlam.le ha_nn)
  calc ‖dysSymbol α lam zA zB zC‖
      ≤ ‖1 - (lam : ℂ) * zB‖ + ‖(lam : ℂ) * zA * (2 * zB - 1 - (α : ℂ) * zC * zB)‖ :=
        norm_add_le _ _
    _ ≤ (1 + lam) + lam * (|cA| + rA) * (3 + α * (|cC| + rC)) := add_le_add h1 h3

private lemma exists_unit_pair_nonneg_dot (a b c d : ℝ) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ 0 ≤ a * x + b * y ∧ 0 ≤ c * x + d * y := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    by_cases hcd : c = 0 ∧ d = 0
    · rcases hcd with ⟨rfl, rfl⟩
      exact ⟨1, 0, by ring, by norm_num, by norm_num⟩
    · have hcd_pos : 0 < c ^ 2 + d ^ 2 := by
        by_contra hle; push Not at hle
        exact hcd ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg d]),
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg d])⟩
      let s := Real.sqrt (c ^ 2 + d ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hcd_pos
      have hs_sq : s ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hcd_pos.le
      refine ⟨c / s, d / s, ?_, by simp, ?_⟩
      · rw [div_pow, div_pow, ← add_div, hs_sq, div_self hcd_pos.ne']
      · rw [mul_div_assoc', mul_div_assoc', ← add_div, ← sq, ← sq]
        exact div_nonneg (by positivity) hs_pos.le
  · have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      by_contra hle; push Not at hle
      exact hab ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])⟩
    let s := Real.sqrt (a ^ 2 + b ^ 2)
    have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab_pos.le
    by_cases hsign : 0 ≤ c * (-(b / s)) + d * (a / s)
    · have h0 : a * (-(b / s)) + b * (a / s) = 0 := by ring
      refine ⟨-(b / s), a / s, ?_, by rw [h0], hsign⟩
      rw [neg_sq, div_pow, div_pow, ← add_div, add_comm (b ^ 2), hs_sq, div_self hab_pos.ne']
    · have h0 : a * (b / s) + b * (-(a / s)) = 0 := by ring
      have h1 : 0 ≤ c * (b / s) + d * (-(a / s)) := by
        linarith [show c * (b / s) + d * (-(a / s)) = -(c * (-(b / s)) + d * (a / s)) by ring]
      refine ⟨b / s, -(a / s), ?_, by rw [h0], h1⟩
      rw [neg_sq, div_pow, div_pow, ← add_div, add_comm (b ^ 2), hs_sq, div_self hab_pos.ne']

private lemma norm_sq_linComb_add_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₁ e₂ q : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (ho : ⟪e₁, e₂⟫_ℝ = 0) (c₁ c₂ k : ℝ) :
    let p₁ := ⟪q, e₁⟫_ℝ
    let p₂ := ⟪q, e₂⟫_ℝ
    let qrem := q - (p₁ • e₁ + p₂ • e₂)
    ‖c₁ • e₁ + c₂ • e₂ + k • q‖ ^ 2 =
      (c₁ + k * p₁) ^ 2 + (c₂ + k * p₂) ^ 2 + k ^ 2 * ‖qrem‖ ^ 2 := by
  intro p₁ p₂ qrem
  have hqe1 : ⟪qrem, e₁⟫_ℝ = 0 := by
    dsimp only [qrem, p₁, p₂]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁, real_inner_comm e₁ e₂, ho]
    ring
  have hqe2 : ⟪qrem, e₂⟫_ℝ = 0 := by
    dsimp only [qrem, p₁, p₂]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₂, ho]
    ring
  let w := (c₁ + k * p₁) • e₁ + (c₂ + k * p₂) • e₂
  have hsplit : c₁ • e₁ + c₂ • e₂ + k • q = w + k • qrem := by
    dsimp only [w, qrem]
    rw [smul_sub, smul_add, smul_smul, smul_smul, add_smul, add_smul]
    abel
  have hwo : ⟪w, k • qrem⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm qrem e₁, hqe1, real_inner_comm qrem e₂, hqe2]
    ring
  have hw_sq : ‖w‖ ^ 2 = (c₁ + k * p₁) ^ 2 + (c₂ + k * p₂) ^ 2 := by
    dsimp only [w]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, ho, he₁, he₂, mul_one, mul_one,
      sq_abs, sq_abs]
    ring
  rw [hsplit, norm_add_sq_real, hwo, hw_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma exists_planar_coeffs_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e₁ e₂ q : H)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ho : ⟪e₁, e₂⟫_ℝ = 0)
    (a₁ a₂ k₁ d₁ d₂ k₂ : ℝ) :
    ∃ p₁ p₂ : ℝ, p₁ ^ 2 + p₂ ^ 2 = ‖q‖ ^ 2 ∧
      ‖a₁ • e₁ + a₂ • e₂ + k₁ • q‖ ^ 2 ≤ (a₁ + k₁ * p₁) ^ 2 + (a₂ + k₁ * p₂) ^ 2 ∧
      ‖d₁ • e₁ + d₂ • e₂ + k₂ • q‖ ^ 2 ≤ (d₁ + k₂ * p₁) ^ 2 + (d₂ + k₂ * p₂) ^ 2 := by
  let p₁₀ := ⟪q, e₁⟫_ℝ
  let p₂₀ := ⟪q, e₂⟫_ℝ
  let qrem := q - (p₁₀ • e₁ + p₂₀ • e₂)
  have hq_sq : ‖q‖ ^ 2 = p₁₀ ^ 2 + p₂₀ ^ 2 + ‖qrem‖ ^ 2 := by
    simpa using norm_sq_linComb_add_smul_of_orthonormal he₁ he₂ ho 0 0 1
  have hu1 : ‖a₁ • e₁ + a₂ • e₂ + k₁ • q‖ ^ 2 =
      (a₁ + k₁ * p₁₀) ^ 2 + (a₂ + k₁ * p₂₀) ^ 2 + k₁ ^ 2 * ‖qrem‖ ^ 2 :=
    norm_sq_linComb_add_smul_of_orthonormal he₁ he₂ ho a₁ a₂ k₁
  have hu2 : ‖d₁ • e₁ + d₂ • e₂ + k₂ • q‖ ^ 2 =
      (d₁ + k₂ * p₁₀) ^ 2 + (d₂ + k₂ * p₂₀) ^ 2 + k₂ ^ 2 * ‖qrem‖ ^ 2 :=
    norm_sq_linComb_add_smul_of_orthonormal he₁ he₂ ho d₁ d₂ k₂
  obtain ⟨x, y, hxy1, hxy_k1, hxy_k2⟩ :=
    exists_unit_pair_nonneg_dot (k₁ * a₁) (k₁ * a₂) (k₂ * d₁) (k₂ * d₂)
  let b := p₁₀ * x + p₂₀ * y
  let t := -b + Real.sqrt (b ^ 2 + ‖qrem‖ ^ 2)
  have ht_nn : 0 ≤ t := by
    have hle_b : b ≤ Real.sqrt (b ^ 2 + ‖qrem‖ ^ 2) :=
      (le_abs_self b).trans (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖qrem‖]))
    dsimp only [t]; linarith
  have htb_sq : (t + b) ^ 2 = b ^ 2 + ‖qrem‖ ^ 2 := by
    rw [show t + b = Real.sqrt (b ^ 2 + ‖qrem‖ ^ 2) by dsimp only [t]; ring,
      Real.sq_sqrt (by positivity)]
  let p₁ := p₁₀ + t * x
  let p₂ := p₂₀ + t * y
  have hp_sq : p₁ ^ 2 + p₂ ^ 2 = ‖q‖ ^ 2 := by
    have hexp : p₁ ^ 2 + p₂ ^ 2 =
        p₁₀ ^ 2 + p₂₀ ^ 2 + 2 * t * (p₁₀ * x + p₂₀ * y) + t ^ 2 * (x ^ 2 + y ^ 2) := by
      dsimp only [p₁, p₂]; ring
    rw [hexp, hxy1, mul_one, ← show b = p₁₀ * x + p₂₀ * y from rfl, hq_sq]
    linarith [show (t + b) ^ 2 - b ^ 2 = 2 * t * b + t ^ 2 by ring, htb_sq]
  have hineq : ∀ c₁ c₂ k : ℝ, 0 ≤ (k * c₁) * x + (k * c₂) * y →
      (c₁ + k * p₁₀) ^ 2 + (c₂ + k * p₂₀) ^ 2 + k ^ 2 * ‖qrem‖ ^ 2 ≤
        (c₁ + k * p₁) ^ 2 + (c₂ + k * p₂) ^ 2 := by
    intro c₁ c₂ k hkxy
    have hid : (c₁ + k * p₁) ^ 2 + (c₂ + k * p₂) ^ 2 -
        ((c₁ + k * p₁₀) ^ 2 + (c₂ + k * p₂₀) ^ 2 + k ^ 2 * ‖qrem‖ ^ 2) =
        2 * t * ((k * c₁) * x + (k * c₂) * y) +
          k ^ 2 * ((p₁ ^ 2 + p₂ ^ 2) - (p₁₀ ^ 2 + p₂₀ ^ 2 + ‖qrem‖ ^ 2)) := by
      dsimp only [p₁, p₂]; ring
    rw [hp_sq, hq_sq, sub_self, mul_zero, add_zero] at hid
    linarith [mul_nonneg (mul_nonneg zero_le_two ht_nn) hkxy]
  exact ⟨p₁, p₂, hp_sq, hu1 ▸ hineq a₁ a₂ k₁ hxy_k1, hu2 ▸ hineq d₁ d₂ k₂ hxy_k2⟩

private lemma exists_planar_of_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e₁ dz q W dv : H) (he₁ : ‖e₁‖ = 1) (ndx : ℝ)
    (c₁ c₂ k₁ d₁ d₂ k₂ : ℝ)
    (hW : W = (c₁ * ndx) • e₁ + c₂ • dz + k₁ • q)
    (hdv : dv = (d₁ * ndx) • e₁ + d₂ • dz + k₂ • q) :
    ∃ (b₂ p₁ p₂ : ℝ), 0 ≤ b₂ ∧
      ⟪dz, e₁⟫_ℝ ^ 2 + b₂ ^ 2 = ‖dz‖ ^ 2 ∧
      p₁ ^ 2 + p₂ ^ 2 = ‖q‖ ^ 2 ∧
      ‖W‖ ^ 2 ≤ (c₁ * ndx + c₂ * ⟪dz, e₁⟫_ℝ + k₁ * p₁) ^ 2 + (c₂ * b₂ + k₁ * p₂) ^ 2 ∧
      ‖dv‖ ^ 2 ≤ (d₁ * ndx + d₂ * ⟪dz, e₁⟫_ℝ + k₂ * p₁) ^ 2 + (d₂ * b₂ + k₂ * p₂) ^ 2 := by
  let b₁ : ℝ := ⟪dz, e₁⟫_ℝ
  let dz_perp : H := dz - b₁ • e₁
  have hdz_perp_e1 : ⟪dz_perp, e₁⟫_ℝ = 0 := by
    dsimp only [dz_perp, b₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
  by_cases hperp0 : dz_perp = 0
  · have hdz_eq : dz = b₁ • e₁ := sub_eq_zero.mp hperp0
    have hdz_sq : b₁ ^ 2 = ‖dz‖ ^ 2 := by
      rw [hdz_eq, norm_smul, he₁, mul_one, Real.norm_eq_abs, sq_abs]
    let p₁ : ℝ := ⟪q, e₁⟫_ℝ
    obtain ⟨qrem, hqrem_def⟩ : ∃ qrem : H, qrem = q - p₁ • e₁ := ⟨q - p₁ • e₁, rfl⟩
    have hqrem_e1 : ⟪qrem, e₁⟫_ℝ = 0 := by
      rw [hqrem_def]; dsimp only [p₁]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
    have hq_eq : q = p₁ • e₁ + qrem := by rw [hqrem_def]; abel
    have hq_sq : p₁ ^ 2 + ‖qrem‖ ^ 2 = ‖q‖ ^ 2 := by
      conv_rhs => rw [hq_eq]
      rw [norm_add_sq_real, norm_smul, he₁, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left, real_inner_comm qrem e₁, hqrem_e1, mul_zero, mul_zero, add_zero]
    have h1d : ∀ s₁ k : ℝ, ‖s₁ • e₁ + k • q‖ ^ 2 = (s₁ + k * p₁) ^ 2 + (k * ‖qrem‖) ^ 2 := by
      intro s₁ k
      have hs : s₁ • e₁ + k • q = (s₁ + k * p₁) • e₁ + k • qrem := by
        conv_lhs => rw [hq_eq]
        rw [smul_add, smul_smul, add_smul]; abel
      rw [hs, norm_add_sq_real, norm_smul, norm_smul, he₁, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm qrem e₁, hqrem_e1, mul_zero, mul_zero, mul_zero, add_zero, ← mul_pow]
    have hW_eq : W = (c₁ * ndx + c₂ * b₁) • e₁ + k₁ • q := by
      rw [hW, hdz_eq, smul_smul, add_smul]
    have hdv_eq : dv = (d₁ * ndx + d₂ * b₁) • e₁ + k₂ • q := by
      rw [hdv, hdz_eq, smul_smul, add_smul]
    refine ⟨0, p₁, ‖qrem‖, le_rfl, by simp [b₁, hdz_sq], hq_sq, ?_, ?_⟩
    · rw [hW_eq, h1d]; dsimp only [b₁]; simp only [mul_zero, zero_add]; exact le_rfl
    · rw [hdv_eq, h1d]; dsimp only [b₁]; simp only [mul_zero, zero_add]; exact le_rfl
  · let b₂ : ℝ := ‖dz_perp‖
    have hb₂_pos : 0 < b₂ := norm_pos_iff.mpr hperp0
    obtain ⟨e₂, he₂_def⟩ : ∃ e₂ : H, e₂ = b₂⁻¹ • dz_perp := ⟨b₂⁻¹ • dz_perp, rfl⟩
    have he₂ : ‖e₂‖ = 1 := by
      rw [he₂_def, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb₂_pos).le,
        inv_mul_cancel₀ hb₂_pos.ne']
    have ho : ⟪e₁, e₂⟫_ℝ = 0 := by
      rw [he₂_def, real_inner_smul_right, real_inner_comm dz_perp e₁, hdz_perp_e1, mul_zero]
    have hdz_eq : dz = b₁ • e₁ + b₂ • e₂ := by
      rw [he₂_def, smul_inv_smul₀ hb₂_pos.ne']; dsimp only [dz_perp]; abel
    have hdz_sq : b₁ ^ 2 + b₂ ^ 2 = ‖dz‖ ^ 2 := by
      conv_rhs => rw [hdz_eq]
      rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, ho, mul_zero, mul_zero, mul_zero, add_zero]
    have hW_eq : W = (c₁ * ndx + c₂ * b₁) • e₁ + (c₂ * b₂) • e₂ + k₁ • q := by
      rw [hW, hdz_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, add_assoc]
    have hdv_eq : dv = (d₁ * ndx + d₂ * b₁) • e₁ + (d₂ * b₂) • e₂ + k₂ • q := by
      rw [hdv, hdz_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, add_assoc]
    obtain ⟨p₁, p₂, hp_sq, hW_le, hdv_le⟩ :=
      exists_planar_coeffs_of_orthonormal e₁ e₂ q he₁ he₂ ho
        (c₁ * ndx + c₂ * b₁) (c₂ * b₂) k₁ (d₁ * ndx + d₂ * b₁) (d₂ * b₂) k₂
    exact ⟨b₂, p₁, p₂, hb₂_pos.le, by simpa [b₁] using hdz_sq, hp_sq,
      by simpa [b₁, ← hW_eq] using hW_le, by simpa [b₁, ← hdv_eq] using hdv_le⟩

private lemma exists_dysSymbol_of_planar
    {α lam cA rA cC rC norm_dx norm_dz norm_q norm_W norm_dv : ℝ}
    (hlam : 0 < lam) (hrA : 0 ≤ rA) (hrC : 0 ≤ rC)
    (hdx_pos : 0 < norm_dx)
    (hdz_nn : 0 ≤ norm_dz) (hq_nn : 0 ≤ norm_q) (hW_nn : 0 ≤ norm_W) (hdv_nn : 0 ≤ norm_dv)
    (hq_bd : norm_q ≤ rC * norm_dz)
    {𝒜 ℬ 𝒞 : Set HilbertOperator.{u}}
    (hA_ball : finiteClassSRG (classResolvent α 𝒜) = Metric.closedBall (cA : ℂ) rA)
    (hC_ball : finiteClassSRG 𝒞 = Metric.closedBall (cC : ℂ) rC)
    {zB : ℂ} (hzB_mem : zB ∈ finiteClassSRG (classResolvent α ℬ))
    (b₁ b₂ p₁ p₂ : ℝ)
    (hzB_re : zB.re = b₁ / norm_dx) (hzB_im : zB.im = b₂ / norm_dx)
    (hdz_sq : b₁ ^ 2 + b₂ ^ 2 = norm_dz ^ 2)
    (hq_sq : p₁ ^ 2 + p₂ ^ 2 = norm_q ^ 2)
    (hW_sq_le : norm_W ^ 2 ≤ ((1 - lam * cA) * norm_dx + (lam * cA * (2 - α * cC) - lam) * b₁ -
        lam * cA * α * p₁) ^ 2 +
      ((lam * cA * (2 - α * cC) - lam) * b₂ - lam * cA * α * p₂) ^ 2)
    (hdv_sq_le : norm_dv ^ 2 ≤ (-norm_dx + (2 - α * cC) * b₁ - α * p₁) ^ 2 +
      ((2 - α * cC) * b₂ - α * p₂) ^ 2) :
    ∃ w ∈ dysSymbolSet 𝒜 ℬ 𝒞 α lam, norm_W + lam * rA * norm_dv ≤ ‖w‖ * norm_dx := by
  let dz_C : ℂ := ⟨b₁, b₂⟩
  let q_C : ℂ := ⟨p₁, p₂⟩
  have hdz_C_norm : ‖dz_C‖ = norm_dz := by
    refine (sq_eq_sq₀ (norm_nonneg _) hdz_nn).mp ?_
    have hz1 : ‖dz_C‖ ^ 2 = b₁ ^ 2 + b₂ ^ 2 := by
      simpa [Complex.normSq_apply, sq, dz_C] using (Complex.normSq_eq_norm_sq dz_C).symm
    rw [hz1, hdz_sq]
  have hq_C_norm : ‖q_C‖ = norm_q := by
    refine (sq_eq_sq₀ (norm_nonneg _) hq_nn).mp ?_
    have hq1 : ‖q_C‖ ^ 2 = p₁ ^ 2 + p₂ ^ 2 := by
      simpa [Complex.normSq_apply, sq, q_C] using (Complex.normSq_eq_norm_sq q_C).symm
    rw [hq1, hq_sq]
  let zC : ℂ := if dz_C = 0 then (cC : ℂ) else (cC : ℂ) + q_C / dz_C
  have hzC_mem : zC ∈ finiteClassSRG 𝒞 := by
    rw [hC_ball, Metric.mem_closedBall, dist_eq_norm]
    by_cases h0 : dz_C = 0
    · simp [zC, h0, hrC]
    · have hdz_pos : 0 < norm_dz := hdz_C_norm ▸ norm_pos_iff.mpr h0
      simp only [zC, h0, ↓reduceIte, add_sub_cancel_left, norm_div, hq_C_norm, hdz_C_norm]
      exact (div_le_iff₀ hdz_pos).mpr hq_bd
  have hq_C_eq : (zC - (cC : ℂ)) * dz_C = q_C := by
    by_cases h0 : dz_C = 0
    · have hdz0 : norm_dz = 0 := by rw [← hdz_C_norm, h0, norm_zero]
      have hq0 : norm_q = 0 := le_antisymm (by simpa [hdz0] using hq_bd) hq_nn
      have hp0 : p₁ ^ 2 + p₂ ^ 2 = 0 := by rw [hq_sq, hq0, zero_pow two_ne_zero]
      have hp1 : p₁ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p₂]) (sq_nonneg p₁))
      have hp2 : p₂ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p₁]) (sq_nonneg p₂))
      simp [zC, h0, q_C, Complex.ext_iff, hp1, hp2]
    · simp only [zC, h0, ↓reduceIte, add_sub_cancel_left, div_mul_cancel₀ _ h0]
  have hzB_dx : zB * (norm_dx : ℂ) = dz_C := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        hzB_re, dz_C]
      exact div_mul_cancel₀ _ hdx_pos.ne'
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        hzB_im, dz_C]
      exact div_mul_cancel₀ _ hdx_pos.ne'
  have hq_dx : (zC - (cC : ℂ)) * zB * (norm_dx : ℂ) = q_C := by
    rw [mul_assoc, hzB_dx, hq_C_eq]
  let uC : ℂ := 2 * zB - 1 - (α : ℂ) * zC * zB
  let A₀ : ℂ := 1 - (lam : ℂ) * zB + (lam : ℂ) * (cA : ℂ) * uC
  have hW_C : norm_W ≤ ‖A₀‖ * norm_dx := by
    have hA0_dx : A₀ * (norm_dx : ℂ) =
        ⟨(1 - lam * cA) * norm_dx + (lam * cA * (2 - α * cC) - lam) * b₁ -
            lam * cA * α * p₁,
          (lam * cA * (2 - α * cC) - lam) * b₂ - lam * cA * α * p₂⟩ := by
      have hA0_eq : A₀ * (norm_dx : ℂ) =
          ((1 - lam * cA : ℝ) : ℂ) * (norm_dx : ℂ) +
            ((lam * cA * (2 - α * cC) - lam : ℝ) : ℂ) * (zB * (norm_dx : ℂ)) -
            ((lam * cA * α : ℝ) : ℂ) * ((zC - (cC : ℂ)) * zB * (norm_dx : ℂ)) := by
        dsimp only [A₀, uC]; push_cast; ring
      rw [hA0_eq, hzB_dx, hq_dx]
      apply Complex.ext <;> simp [dz_C, q_C]
    have hnorm_eq : ((1 - lam * cA) * norm_dx + (lam * cA * (2 - α * cC) - lam) * b₁ -
          lam * cA * α * p₁) ^ 2 +
        ((lam * cA * (2 - α * cC) - lam) * b₂ - lam * cA * α * p₂) ^ 2 =
        ‖A₀ * (norm_dx : ℂ)‖ ^ 2 := by
      rw [hA0_dx]
      simpa [Complex.normSq_apply, sq] using
        (Complex.normSq_eq_norm_sq (⟨(1 - lam * cA) * norm_dx +
          (lam * cA * (2 - α * cC) - lam) * b₁ - lam * cA * α * p₁,
          (lam * cA * (2 - α * cC) - lam) * b₂ - lam * cA * α * p₂⟩ : ℂ))
    have hsq := hW_sq_le.trans hnorm_eq.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdx_pos.le] at hsq
    exact (sq_le_sq₀ hW_nn (mul_nonneg (norm_nonneg _) hdx_pos.le)).mp hsq
  have hdv_C : norm_dv ≤ ‖uC‖ * norm_dx := by
    have huC_dx : uC * (norm_dx : ℂ) =
        ⟨-norm_dx + (2 - α * cC) * b₁ - α * p₁, (2 - α * cC) * b₂ - α * p₂⟩ := by
      have hu_eq : uC * (norm_dx : ℂ) =
          -(norm_dx : ℂ) + ((2 - α * cC : ℝ) : ℂ) * (zB * (norm_dx : ℂ)) -
            (α : ℂ) * ((zC - (cC : ℂ)) * zB * (norm_dx : ℂ)) := by
        dsimp only [uC]; push_cast; ring
      rw [hu_eq, hzB_dx, hq_dx]
      apply Complex.ext <;> simp [dz_C, q_C]
    have hnorm_eq : (-norm_dx + (2 - α * cC) * b₁ - α * p₁) ^ 2 +
        ((2 - α * cC) * b₂ - α * p₂) ^ 2 = ‖uC * (norm_dx : ℂ)‖ ^ 2 := by
      rw [huC_dx]
      simpa [Complex.normSq_apply, sq] using
        (Complex.normSq_eq_norm_sq (⟨-norm_dx + (2 - α * cC) * b₁ - α * p₁,
          (2 - α * cC) * b₂ - α * p₂⟩ : ℂ))
    have hsq := hdv_sq_le.trans hnorm_eq.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdx_pos.le] at hsq
    exact (sq_le_sq₀ hdv_nn (mul_nonneg (norm_nonneg _) hdx_pos.le)).mp hsq
  let zA : ℂ :=
    if uC = 0 then (cA : ℂ)
    else if A₀ = 0 then (cA : ℂ) + (rA : ℂ)
    else (cA : ℂ) + (rA : ℂ) * (A₀ * uC⁻¹) / (‖A₀ * uC⁻¹‖ : ℂ)
  have hzA_mem : zA ∈ finiteClassSRG (classResolvent α 𝒜) := by
    rw [hA_ball, Metric.mem_closedBall, dist_eq_norm]
    by_cases hu : uC = 0
    · simp [zA, hu, hrA]
    · by_cases ha : A₀ = 0
      · simp [zA, hu, ha, Complex.norm_real, Real.norm_of_nonneg hrA]
      · simp only [zA, hu, ↓reduceIte, ha, add_sub_cancel_left, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hrA, Real.norm_of_nonneg (norm_nonneg _)]
        rw [mul_div_cancel_right₀ _ (mul_ne_zero (norm_pos_iff.mpr ha).ne'
          (norm_pos_iff.mpr (inv_ne_zero hu)).ne')]
  have hsym_ge : ‖A₀‖ + lam * rA * ‖uC‖ ≤ ‖dysSymbol α lam zA zB zC‖ := by
    have hsym_eq : dysSymbol α lam zA zB zC = A₀ + (lam : ℂ) * (zA - (cA : ℂ)) * uC := by
      dsimp only [dysSymbol, A₀, uC]; ring
    rw [hsym_eq]
    by_cases hu : uC = 0
    · simp [zA, hu]
    · by_cases ha : A₀ = 0
      · simp [zA, hu, ha, Complex.norm_real, Real.norm_of_nonneg hlam.le,
          Real.norm_of_nonneg hrA]
      · have hprod : A₀ + (lam : ℂ) * (zA - (cA : ℂ)) * uC =
            ((1 + lam * rA * ‖uC‖ / ‖A₀‖ : ℝ) : ℂ) * A₀ := by
          have hzA_sub : zA - (cA : ℂ) =
              (rA : ℂ) * (A₀ * uC⁻¹) / (‖A₀ * uC⁻¹‖ : ℂ) := by
            simp [zA, hu, ha]
          rw [hzA_sub, norm_mul, norm_inv]
          have hn_pos : 0 < ‖A₀‖ := norm_pos_iff.mpr ha
          have hu_pos : 0 < ‖uC‖ := norm_pos_iff.mpr hu
          push_cast
          field_simp [hu, hn_pos.ne', hu_pos.ne']
        rw [hprod, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity [hlam.le, hrA])]
        have hn_ne : ‖A₀‖ ≠ 0 := (norm_pos_iff.mpr ha).ne'
        rw [add_mul, one_mul, div_mul_cancel₀ _ hn_ne]
  refine ⟨dysSymbol α lam zA zB zC,
    mem_dysSymbolSet_iff.mpr ⟨zA, hzA_mem, zB, hzB_mem, zC, hzC_mem, rfl⟩, ?_⟩
  calc norm_W + lam * rA * norm_dv
      ≤ ‖A₀‖ * norm_dx + lam * rA * (‖uC‖ * norm_dx) := by
        nlinarith [mul_le_mul_of_nonneg_left hdv_C (mul_nonneg hlam.le hrA)]
    _ = (‖A₀‖ + lam * rA * ‖uC‖) * norm_dx := by ring
    _ ≤ ‖dysSymbol α lam zA zB zC‖ * norm_dx := mul_le_mul_of_nonneg_right hsym_ge hdx_pos.le

private lemma exists_dysSymbol_ge_of_pair {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {𝒜 ℬ 𝒞 : Set HilbertOperator.{u}}
    (h𝒜_mono : 𝒜 ⊆ monotoneClass.{u})
    (h𝒞_sv : ∀ C ∈ 𝒞, IsAtMostSingleValued C.op)
    {cA rA cC rC : ℝ} (hrA : 0 ≤ rA) (hrC : 0 ≤ rC)
    (hA_ball : finiteClassSRG (classResolvent α 𝒜) = Metric.closedBall (cA : ℂ) rA)
    (hC_ball : finiteClassSRG 𝒞 = Metric.closedBall (cC : ℂ) rC)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B C : H → Set H} (hA : A ∈ onSpace H 𝒜) (hB : B ∈ onSpace H ℬ) (hC : C ∈ onSpace H 𝒞)
    {x y tx ty : H} (hxy : x ≠ y)
    (htx : tx ∈ setDavisYinOp A B C α lam x)
    (hty : ty ∈ setDavisYinOp A B C α lam y) :
    ∃ w ∈ dysSymbolSet 𝒜 ℬ 𝒞 α lam, ‖tx - ty‖ ≤ ‖w‖ * ‖x - y‖ := by
  obtain ⟨zBx, hzBx, uCx, huCx, zAx, hzAx, rfl⟩ := mem_setDavisYinOp_iff.mp htx
  obtain ⟨zBy, hzBy, uCy, huCy, zAy, hzAy, rfl⟩ := mem_setDavisYinOp_iff.mp hty
  let dx : H := x - y
  let dz : H := zBx - zBy
  let dc : H := uCx - uCy
  let da : H := zAx - zAy
  let inAx : H := (2 : ℝ) • zBx - x - α • uCx
  let inAy : H := (2 : ℝ) • zBy - y - α • uCy
  let dv : H := inAx - inAy
  have hdv_eq : dv = (2 : ℝ) • dz - dx - α • dc := by
    dsimp only [dv, inAx, inAy, dz, dx, dc]; rw [smul_sub, smul_sub]; abel
  let q : H := dc - cC • dz
  have hq_bd : ‖q‖ ≤ rC * ‖dz‖ := by
    by_cases hdz : zBx = zBy
    · have hdc0 : dc = 0 := by
        dsimp only [dc]; rw [sub_eq_zero]
        exact isAtMostSingleValued_iff.mp (h𝒞_sv _ (mem_onSpace_iff.mp hC)) zBx huCx (hdz ▸ huCy)
      simp [q, dz, hdz, hdc0]
    · have hsrgC : srgPoint uCx uCy zBx zBy true ∈ finiteClassSRG 𝒞 :=
        mem_finiteClassSRG_iff.mpr ⟨HilbertOperator.of C, mem_onSpace_iff.mp hC,
          mem_finiteSRG_iff.mpr ⟨zBx, zBy, uCx, uCy, true, huCx, huCy, hdz, rfl⟩⟩
      rw [hC_ball] at hsrgC
      exact norm_sub_smul_le_of_mem_closedBall hdz hrC hsrgC
  have hda_bd : ‖da - cA • dv‖ ≤ rA * ‖dv‖ := by
    by_cases hin : inAx = inAy
    · have hA_mono_op : IsSetMonotone A :=
        (mem_monotoneClass_iff).mp (h𝒜_mono (mem_onSpace_iff.mp hA))
      have hda0 : da = 0 := by
        dsimp only [da]; rw [sub_eq_zero]
        exact isAtMostSingleValued_iff.mp
          (isAtMostSingleValued_setResolvent_of_monotone hA_mono_op hα)
          inAx hzAx (hin ▸ hzAy)
      simp [dv, hin, hda0]
    · have hsrgA : srgPoint zAx zAy inAx inAy true ∈ finiteClassSRG (classResolvent α 𝒜) :=
        mem_finiteClassSRG_iff.mpr ⟨HilbertOperator.of (setResolvent A α),
          mem_classResolvent_iff.mpr ⟨HilbertOperator.of A, mem_onSpace_iff.mp hA, rfl⟩,
          mem_finiteSRG_iff.mpr ⟨inAx, inAy, zAx, zAy, true, hzAx, hzAy, hin, rfl⟩⟩
      rw [hA_ball] at hsrgA
      exact norm_sub_smul_le_of_mem_closedBall hin hrA hsrgA
  let W : H := dx - lam • dz + (lam * cA) • dv
  have hdt_tri : ‖(x - lam • zBx + lam • zAx) - (y - lam • zBy + lam • zAy)‖ ≤
      ‖W‖ + lam * rA * ‖dv‖ := by
    have hsplit : (x - lam • zBx + lam • zAx) - (y - lam • zBy + lam • zAy) =
        W + lam • (da - cA • dv) := by
      dsimp only [W, dx, dz, da]; simp only [smul_sub, smul_smul]; abel
    calc ‖(x - lam • zBx + lam • zAx) - (y - lam • zBy + lam • zAy)‖
        = ‖W + lam • (da - cA • dv)‖ := by rw [hsplit]
      _ ≤ ‖W‖ + ‖lam • (da - cA • dv)‖ := norm_add_le _ _
      _ = ‖W‖ + lam * ‖da - cA • dv‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ ‖W‖ + lam * (rA * ‖dv‖) := by linarith [mul_le_mul_of_nonneg_left hda_bd hlam.le]
      _ = ‖W‖ + lam * rA * ‖dv‖ := by ring
  have hdx_pos : 0 < ‖dx‖ := norm_sub_pos_iff.mpr hxy
  obtain ⟨e₁, he₁_def⟩ : ∃ e₁ : H, e₁ = ‖dx‖⁻¹ • dx := ⟨‖dx‖⁻¹ • dx, rfl⟩
  have he₁ : ‖e₁‖ = 1 := by
    rw [he₁_def, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hdx_pos).le,
      inv_mul_cancel₀ hdx_pos.ne']
  have hdx_eq : dx = ‖dx‖ • e₁ := by rw [he₁_def, smul_inv_smul₀ hdx_pos.ne']
  have hW_form : W = ((1 - lam * cA) * ‖dx‖) • e₁ + (lam * cA * (2 - α * cC) - lam) • dz +
      (-(lam * cA * α)) • q := by
    have hdc : dc = cC • dz + q := by dsimp only [q]; abel
    have h1 : W = (1 - lam * cA) • dx + (lam * cA * (2 - α * cC) - lam) • dz +
        (-(lam * cA * α)) • q := by
      dsimp only [W]; rw [hdv_eq, hdc]
      simp only [mul_sub, sub_smul, smul_add, smul_sub, smul_smul, neg_smul, one_smul, mul_assoc]
      abel
    rw [h1]; conv_lhs => rw [hdx_eq, smul_smul]
  have hdv_form : dv = (-1 * ‖dx‖) • e₁ + (2 - α * cC) • dz + (-α) • q := by
    have hdc : dc = cC • dz + q := by dsimp only [q]; abel
    have h1 : dv = (-1 : ℝ) • dx + (2 - α * cC) • dz + (-α) • q := by
      rw [hdv_eq, hdc]
      simp only [sub_smul, smul_add, smul_smul, neg_smul, one_smul]
      abel
    rw [h1]; conv_lhs => rw [hdx_eq, smul_smul]
  obtain ⟨b₂, p₁, p₂, hb₂_nn, hdz_sq, hq_sq, hW_sq_le, hdv_sq_le⟩ :=
    exists_planar_of_unit e₁ dz q W dv he₁ ‖dx‖
      (1 - lam * cA) (lam * cA * (2 - α * cC) - lam) (-(lam * cA * α))
      (-1) (2 - α * cC) (-α) hW_form hdv_form
  let b₁ : ℝ := ⟪dz, e₁⟫_ℝ
  let zB : ℂ := srgPoint zBx zBy x y true
  have hzB_mem : zB ∈ finiteClassSRG (classResolvent α ℬ) :=
    mem_finiteClassSRG_iff.mpr ⟨HilbertOperator.of (setResolvent B α),
      mem_classResolvent_iff.mpr ⟨HilbertOperator.of B, mem_onSpace_iff.mp hB, rfl⟩,
      mem_finiteSRG_iff.mpr ⟨x, y, zBx, zBy, true, hzBx, hzBy, hxy, rfl⟩⟩
  have hzB_re : zB.re = b₁ / ‖dx‖ := by
    rw [show zB = srgPoint zBx zBy x y true from rfl, srgPoint_re zBx zBy hxy]
    have hb₁ : b₁ = ⟪zBx - zBy, x - y⟫_ℝ / ‖x - y‖ := by
      dsimp only [b₁, dz]; rw [he₁_def, real_inner_smul_right, mul_comm, div_eq_mul_inv]
    rw [hb₁]; dsimp only [dx]; ring
  have hzB_im : zB.im = b₂ / ‖dx‖ := by
    have hnorm : ‖zB‖ = ‖dz‖ / ‖dx‖ := by
      rw [show zB = srgPoint zBx zBy x y true from rfl, norm_srgPoint]
    have hsq1 : zB.re ^ 2 + zB.im ^ 2 = ‖zB‖ ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq zB)
    have hsq2 : (b₁ / ‖dx‖) ^ 2 + (b₂ / ‖dx‖) ^ 2 = ‖zB‖ ^ 2 := by
      rw [hnorm, div_pow, div_pow, div_pow, ← add_div, hdz_sq]
    have him_sq : zB.im ^ 2 = (b₂ / ‖dx‖) ^ 2 := by rw [hzB_re] at hsq1; linarith
    have him1 : 0 ≤ zB.im := by
      rw [show zB = srgPoint zBx zBy x y true from rfl, srgPoint_im_true]
      exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (sin_zeroedAngle_nonneg _ _)
    exact (sq_eq_sq₀ him1 (div_nonneg hb₂_nn hdx_pos.le)).mp him_sq
  have hW_sq_le' : ‖W‖ ^ 2 ≤ ((1 - lam * cA) * ‖dx‖ + (lam * cA * (2 - α * cC) - lam) * b₁ -
      lam * cA * α * p₁) ^ 2 +
      ((lam * cA * (2 - α * cC) - lam) * b₂ - lam * cA * α * p₂) ^ 2 := by
    convert hW_sq_le using 2 <;> ring
  have hdv_sq_le' : ‖dv‖ ^ 2 ≤ (-‖dx‖ + (2 - α * cC) * b₁ - α * p₁) ^ 2 +
      ((2 - α * cC) * b₂ - α * p₂) ^ 2 := by
    convert hdv_sq_le using 2 <;> ring
  obtain ⟨w, hw, hle⟩ := exists_dysSymbol_of_planar hlam hrA hrC hdx_pos
    (norm_nonneg dz) (norm_nonneg q) (norm_nonneg W) (norm_nonneg dv) hq_bd
    hA_ball hC_ball hzB_mem b₁ b₂ p₁ p₂ hzB_re hzB_im hdz_sq hq_sq hW_sq_le' hdv_sq_le'
  exact ⟨w, hw, hdt_tri.trans hle⟩

/-- **Three-disk DYS upper Lipschitz bound**: under the hypotheses of
`srg_davisYinClass_lipschitz_eq_sup_norm`, every operator `T = setDavisYinOp A B C α lam` with
`A ∈ onSpace H 𝒜`, `B ∈ onSpace H ℬ`, `C ∈ onSpace H 𝒞` has all pairwise difference quotients
bounded by `sSup (Complex.normSet (dysSymbolSet 𝒜 ℬ 𝒞 α lam))`. -/
theorem srg_davisYinClass_lipschitz_le_sup_norm
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {𝒜 ℬ 𝒞 : Set HilbertOperator.{u}}
    (h𝒜_mono : 𝒜 ⊆ monotoneClass.{u}) (hℬ_mono : ℬ ⊆ monotoneClass.{u})
    (h𝒞_sv : ∀ C ∈ 𝒞, IsAtMostSingleValued C.op)
    {cA rA cC rC : ℝ} (hrA : 0 ≤ rA) (hrC : 0 ≤ rC)
    (hA_ball : finiteClassSRG (classResolvent α 𝒜) = Metric.closedBall (cA : ℂ) rA)
    (hC_ball : finiteClassSRG 𝒞 = Metric.closedBall (cC : ℂ) rC)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B C : H → Set H} (hA : A ∈ onSpace H 𝒜) (hB : B ∈ onSpace H ℬ) (hC : C ∈ onSpace H 𝒞) :
    ∀ ⦃x y tx ty : H⦄, x ≠ y →
      tx ∈ setDavisYinOp A B C α lam x →
      ty ∈ setDavisYinOp A B C α lam y →
      ‖tx - ty‖ ≤ sSup (Complex.normSet (dysSymbolSet 𝒜 ℬ 𝒞 α lam)) * ‖x - y‖ := by
  intro x y tx ty hxy htx hty
  obtain ⟨w, hw, hle⟩ := exists_dysSymbol_ge_of_pair hα hlam h𝒜_mono h𝒞_sv hrA hrC
    hA_ball hC_ball hA hB hC hxy htx hty
  have hbdd := bddAbove_dysSymbolSet hα hlam hℬ_mono hA_ball hC_ball
  have hw_le : ‖w‖ ≤ sSup (Complex.normSet (dysSymbolSet 𝒜 ℬ 𝒞 α lam)) :=
    le_csSup hbdd ⟨w, hw, rfl⟩
  exact hle.trans (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))

/-- **Repaired three-disk DYS SRG Lipschitz identity**: for `α, lam > 0`, SRG-full monotone classes
`𝒜, ℬ` where `finiteClassSRG (classResolvent α 𝒜)` is a closed disk `closedBall cA rA`, and an
SRG-full single-valued class `𝒞` where `finiteClassSRG 𝒞` is a closed disk `closedBall cC rC`
(with `finiteClassSRG (classResolvent α ℬ)` nonempty), the supremum Lipschitz ratio of DYS operators
over `𝒜 × ℬ × 𝒞` equals `sup_{w ∈ 𝒵^DYS_{𝒜, ℬ, 𝒞, α, lam}} |w|`. -/
theorem srg_davisYinClass_lipschitz_eq_sup_norm
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {𝒜 ℬ 𝒞 : Set HilbertOperator.{u}}
    (h𝒜_full : IsSRGFull 𝒜) (hℬ_full : IsSRGFull ℬ) (h𝒞_full : IsSRGFull 𝒞)
    (h𝒜_mono : 𝒜 ⊆ monotoneClass.{u}) (hℬ_mono : ℬ ⊆ monotoneClass.{u})
    (h𝒞_sv : ∀ C ∈ 𝒞, IsAtMostSingleValued C.op)
    {cA rA cC rC : ℝ} (hrA : 0 ≤ rA) (hrC : 0 ≤ rC)
    (hA_ball : finiteClassSRG (classResolvent α 𝒜) = Metric.closedBall (cA : ℂ) rA)
    (hC_ball : finiteClassSRG 𝒞 = Metric.closedBall (cC : ℂ) rC)
    (hB_ne : (finiteClassSRG (classResolvent α ℬ)).Nonempty) :
    sSup {q : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (A B C : H → Set H),
      A ∈ onSpace H 𝒜 ∧ B ∈ onSpace H ℬ ∧ C ∈ onSpace H 𝒞 ∧
      ∃ x y tx ty : H, x ≠ y ∧
        tx ∈ setDavisYinOp A B C α lam x ∧ ty ∈ setDavisYinOp A B C α lam y ∧
        q = ‖tx - ty‖ / ‖x - y‖} =
      sSup (Complex.normSet (dysSymbolSet 𝒜 ℬ 𝒞 α lam)) := by
  let S_op : Set ℝ :=
    {q : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (A B C : H → Set H),
      A ∈ onSpace H 𝒜 ∧ B ∈ onSpace H ℬ ∧ C ∈ onSpace H 𝒞 ∧
      ∃ x y tx ty : H, x ≠ y ∧
        tx ∈ setDavisYinOp A B C α lam x ∧ ty ∈ setDavisYinOp A B C α lam y ∧
        q = ‖tx - ty‖ / ‖x - y‖}
  let S_sym : Set ℝ := Complex.normSet (dysSymbolSet 𝒜 ℬ 𝒞 α lam)
  have hsub : S_sym ⊆ S_op := by
    rintro r ⟨_, ⟨zA, hzA, zB, hzB, zC, hzC, rfl⟩, rfl⟩
    have hA_res_full : IsSRGFull (classResolvent α 𝒜) := h𝒜_full.classResolvent hα.ne'
    have hB_res_full : IsSRGFull (classResolvent α ℬ) := hℬ_full.classResolvent hα.ne'
    have hRA_mem : ofFun (rotScale.{u} zA) ∈ onSpace E2.{u} (classResolvent α 𝒜) :=
      (hA_res_full.mem_onSpace_iff).mpr (srg_ofFun_rotScale_subset hzA)
    have hRB_mem : ofFun (rotScale.{u} zB) ∈ onSpace E2.{u} (classResolvent α ℬ) :=
      (hB_res_full.mem_onSpace_iff).mpr (srg_ofFun_rotScale_subset hzB)
    obtain ⟨A, hA_mem, hA_res⟩ := (mem_onSpace_classResolvent_iff).mp hRA_mem
    obtain ⟨B, hB_mem, hB_res⟩ := (mem_onSpace_classResolvent_iff).mp hRB_mem
    have hC_mem : ofFun (rotScale.{u} zC) ∈ onSpace E2.{u} 𝒞 :=
      (h𝒞_full.mem_onSpace_iff).mpr (srg_ofFun_rotScale_subset hzC)
    let x : E2.{u} := vec2 1 0
    let w : ℂ := dysSymbol α lam zA zB zC
    let tx : E2.{u} := rotScale.{u} w x
    have h0_mem : (0 : E2.{u}) ∈ setDavisYinOp A B (ofFun (rotScale.{u} zC)) α lam 0 := by
      refine ⟨0, ?_, 0, ?_, 0, ?_, by simp⟩
      · rw [hB_res, mem_ofFun_iff, rotScale_zero]
      · rw [mem_ofFun_iff, rotScale_zero]
      · simp only [smul_zero, sub_zero]
        rw [hA_res, mem_ofFun_iff, rotScale_zero]
    have htx_mem : tx ∈ setDavisYinOp A B (ofFun (rotScale.{u} zC)) α lam x := by
      let zBx := rotScale.{u} zB x
      let uCx := rotScale.{u} zC zBx
      let inA := (2 : ℝ) • zBx - x - α • uCx
      let zAx := rotScale.{u} zA inA
      have hinA_eq : inA = rotScale.{u} (2 * zB - 1 - (α : ℂ) * zC * zB) x := by
        dsimp only [inA, uCx, zBx]
        rw [← rotScale_mul zC zB x, rotScale_smul_real 2 zB x, rotScale_smul_real α (zC * zB) x]
        nth_rw 2 [← rotScale_one x]
        rw [← rotScale_sub_op, ← rotScale_sub_op]
        congr 1; push_cast; ring
      have hzAx_eq : zAx = rotScale.{u} (zA * (2 * zB - 1 - (α : ℂ) * zC * zB)) x := by
        dsimp only [zAx]; rw [hinA_eq, ← rotScale_mul]
      have htx_eq : tx = x - lam • zBx + lam • zAx := by
        have hlam_zAx : lam • zAx =
            rotScale.{u} ((lam : ℂ) * zA * (2 * zB - 1 - (α : ℂ) * zC * zB)) x := by
          rw [hzAx_eq, rotScale_smul_real, ← mul_assoc]
        dsimp only [tx, w, dysSymbol]
        rw [rotScale_add, rotScale_sub_op, rotScale_one, ← rotScale_smul_real lam zB x,
          ← hlam_zAx]
      refine ⟨zBx, ?_, uCx, ?_, zAx, ?_, htx_eq⟩
      · rw [hB_res, mem_ofFun_iff]
      · rw [mem_ofFun_iff]
      · rw [hA_res, mem_ofFun_iff]
    refine ⟨E2.{u}, inferInstance, inferInstance, inferInstance, A, B, ofFun (rotScale.{u} zC),
      hA_mem, hB_mem, hC_mem, x, 0, tx, 0, vec2_one_zero_ne_zero, htx_mem, h0_mem, ?_⟩
    have htx_zero : tx = rotScale.{u} w x - rotScale.{u} w 0 := by rw [rotScale_zero, sub_zero]
    rw [sub_zero, sub_zero, htx_zero, norm_rotScale_sub, sub_zero, norm_vec2_one_zero, mul_one,
      div_one]
  have hS_sym_ne : S_sym.Nonempty := by
    obtain ⟨zB, hzB⟩ := hB_ne
    have hzA : (cA : ℂ) ∈ finiteClassSRG (classResolvent α 𝒜) := by
      rw [hA_ball, Metric.mem_closedBall, dist_self]; exact hrA
    have hzC : (cC : ℂ) ∈ finiteClassSRG 𝒞 := by
      rw [hC_ball, Metric.mem_closedBall, dist_self]; exact hrC
    exact ⟨‖dysSymbol α lam (cA : ℂ) zB (cC : ℂ)‖,
      ⟨dysSymbol α lam (cA : ℂ) zB (cC : ℂ), ⟨(cA : ℂ), hzA, zB, hzB, (cC : ℂ), hzC, rfl⟩, rfl⟩⟩
  have hS_op_ne : S_op.Nonempty := hS_sym_ne.mono hsub
  have hbdd_sym : BddAbove S_sym := bddAbove_dysSymbolSet hα hlam hℬ_mono hA_ball hC_ball
  have hbdd_op : BddAbove S_op := by
    refine ⟨sSup S_sym, ?_⟩
    rintro q ⟨H, _, _, _, A, B, C, hA, hB, hC, x, y, tx, ty, hxy, htx, hty, rfl⟩
    have hle := srg_davisYinClass_lipschitz_le_sup_norm hα hlam h𝒜_mono hℬ_mono h𝒞_sv hrA hrC
      hA_ball hC_ball hA hB hC hxy htx hty
    exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mpr hle
  exact le_antisymm
    (csSup_le hS_op_ne fun q hq ↦ by
      rcases hq with ⟨H, _, _, _, A, B, C, hA, hB, hC, x, y, tx, ty, hxy, htx, hty, rfl⟩
      exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mpr
        (srg_davisYinClass_lipschitz_le_sup_norm hα hlam h𝒜_mono hℬ_mono h𝒞_sv hrA hrC
          hA_ball hC_ball hA hB hC hxy htx hty))
    (csSup_le_csSup hbdd_op hS_sym_ne hsub)

end MonotoneOperator
