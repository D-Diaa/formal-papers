module

public import PaperLib.Topology.ConstrainedRoughPaths.LevelSet
public import PaperLib.Topology.ConstrainedRoughPaths.RoughPathSpace

import TauCeti.Topology.MetricSpace.Holder

/-!
# Bundled Skorokhod-Constrained Geometric Rough Path Lifts

This module bridges the scalar step-two Skorokhod lift `RoughPath.skorokhodStepTwoLift` on $[a, b]$
into the $[0, \infty)$-constrained anchored weakly geometric $\alpha$-Hölder rough path space
`RoughPath.ConstrainedGeometricRoughPath`, constructs its exponent-monotonicity lift at any
$\beta \le \alpha$, and establishes quantitative metric stability together with subcritical
($\beta < \alpha$) convergence along arbitrary filters under uniform convergence on bounded
$\alpha$-Hölder balls.

## Main declarations

- `RoughPath.twoParamHolderWith_fst_skorokhodStepTwoLift`,
  `RoughPath.twoParamHolderWith_snd_skorokhodStepTwoLift`,
  `RoughPath.twoParamHolderWith_fst_skorokhodStepTwoLift_of_le`,
  `RoughPath.twoParamHolderWith_snd_skorokhodStepTwoLift_of_le`: two-parameter $(\alpha, 2\alpha)$-
  and $(\beta, 2\beta)$-Hölder bounds on `Set.Icc a b` for `RoughPath.skorokhodStepTwoLift`.
- `RoughPath.mem_constrainedGeometricRoughPathSet_of_skorokhodStepTwoLift`: membership in
  `RoughPath.constrainedGeometricRoughPathSet` for any $(\gamma, 2\gamma)$-Hölder increment pair
  representing `RoughPath.skorokhodStepTwoLift` anchored at $\mathcal{R}_a(x)(a)$ with constraint
  set $[0, \infty)$.
- `RoughPath.skorokhodConstrainedGeometricRoughPath`: the bundled $[0, \infty)$-constrained
  anchored weakly geometric $\alpha$-Hölder rough path lift of a $(C, \alpha)$-Hölder path $x$ on
  $[a, b]$, with component evaluation `@[simp]` lemmas, trace recovery, and norm bounds $2 C$ and
  $2 C^2$.
- `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe`: the bundled $\beta$-Hölder lift at any
  $\beta \le \alpha$, agreeing pointwise with `RoughPath.skorokhodConstrainedGeometricRoughPath` on
  the anchor and both rough path levels.
- `RoughPath.norm_fst_skorokhodConstrainedGeometricRoughPathOfLe_sub_le`,
  `RoughPath.norm_snd_skorokhodConstrainedGeometricRoughPathOfLe_sub_le`,
  `RoughPath.dist_skorokhodConstrainedGeometricRoughPathOfLe_le`,
  `RoughPath.tendsto_skorokhodConstrainedGeometricRoughPathOfLe`: quantitative metric stability in
  $\mathscr{C}_{g, [0, \infty)}^\beta([a, b], a, B, \mathrm{id}_{\mathbb{R}})$ and subcritical
  ($\beta < \alpha$) `Filter.Tendsto` convergence under uniform convergence across bounded
  $\alpha$-Hölder balls.
- `RoughPath.instNontrivialSkorokhodConstrainedGeometricRoughPath`,
  `RoughPath.exists_skorokhodConstrainedGeometricRoughPath_ne_on_Icc`: `Nontrivial` instance and
  nontriviality witness on
  $[0, 1]$ exhibiting two $(1, \alpha)$-Hölder paths with identical initial anchor whose bundled
  Skorokhod rough path lifts are distinct.

## Source correspondence

- `\label{sec:skorokhod_lift_bundled}`:
  `RoughPath.skorokhodConstrainedGeometricRoughPath`,
  `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe`,
  `RoughPath.dist_skorokhodConstrainedGeometricRoughPathOfLe_le`,
  `RoughPath.tendsto_skorokhodConstrainedGeometricRoughPathOfLe`
- `\label{thm:skorokhod_lift_two_param_holder}`:
  `RoughPath.twoParamHolderWith_fst_skorokhodStepTwoLift`,
  `RoughPath.twoParamHolderWith_snd_skorokhodStepTwoLift`,
  `RoughPath.twoParamHolderWith_fst_skorokhodStepTwoLift_of_le`,
  `RoughPath.twoParamHolderWith_snd_skorokhodStepTwoLift_of_le`,
  `RoughPath.mem_constrainedGeometricRoughPathSet_of_skorokhodStepTwoLift`
- `\label{def:skorokhod_lift_bundled}`:
  `RoughPath.skorokhodConstrainedGeometricRoughPath`,
  `RoughPath.skorokhodConstrainedGeometricRoughPath_def`,
  `RoughPath.anchor_skorokhodConstrainedGeometricRoughPath`,
  `RoughPath.fst_skorokhodConstrainedGeometricRoughPath_apply`,
  `RoughPath.snd_skorokhodConstrainedGeometricRoughPath_apply`,
  `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe`,
  `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe_def`,
  `RoughPath.anchor_skorokhodConstrainedGeometricRoughPathOfLe`,
  `RoughPath.fst_skorokhodConstrainedGeometricRoughPathOfLe_apply`,
  `RoughPath.snd_skorokhodConstrainedGeometricRoughPathOfLe_apply`
- `\label{thm:skorokhod_lift_bundled_properties}`:
  `RoughPath.anchor_add_fst_skorokhodConstrainedGeometricRoughPath`,
  `RoughPath.norm_fst_skorokhodConstrainedGeometricRoughPath_le`,
  `RoughPath.norm_snd_skorokhodConstrainedGeometricRoughPath_le`,
  `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe_rfl`,
  `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe_congr_holder`,
  `RoughPath.anchor_add_fst_skorokhodConstrainedGeometricRoughPathOfLe`,
  `RoughPath.norm_fst_skorokhodConstrainedGeometricRoughPathOfLe_le`,
  `RoughPath.norm_snd_skorokhodConstrainedGeometricRoughPathOfLe_le`
- `\label{thm:skorokhod_lift_subcritical_stability}`:
  `RoughPath.norm_fst_skorokhodConstrainedGeometricRoughPathOfLe_sub_le`,
  `RoughPath.norm_snd_skorokhodConstrainedGeometricRoughPathOfLe_sub_le`,
  `RoughPath.dist_skorokhodConstrainedGeometricRoughPathOfLe_le`,
  `RoughPath.tendsto_skorokhodConstrainedGeometricRoughPathOfLe`
- `\label{prop:skorokhod_lift_nontriviality}`:
  `RoughPath.instNontrivialSkorokhodConstrainedGeometricRoughPath`,
  `RoughPath.exists_skorokhodConstrainedGeometricRoughPath_ne_on_Icc`
-/

public section

open scoped NNReal

namespace RoughPath

/-! ### Two-parameter Hölder bounds and constrained geometric membership -/

section TwoParamBounds

private lemma toLinearMap₁₂_mul_real :
    (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂ = LinearMap.mul ℝ ℝ := by
  ext
  simp

private lemma toLinearMap_id_real :
    (ContinuousLinearMap.id ℝ ℝ).toLinearMap = LinearMap.id := by
  ext
  simp

private lemma dist_Icc_eq_abs_sub {a b : ℝ} (s t : Set.Icc a b) :
    dist s t = |(t : ℝ) - (s : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]

private lemma abs_sub_le_of_mem_Icc {a b : ℝ} (s t : Set.Icc a b) :
    |(t : ℝ) - (s : ℝ)| ≤ b - a :=
  abs_le.mpr ⟨by linarith [s.2.1, s.2.2, t.2.1, t.2.2],
    by linarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩

private lemma abs_le_rpow_of_le_exponent {a b M γ δ : ℝ} (hM : 0 ≤ M) (hδγ : δ ≤ γ)
    {s t : Set.Icc a b} {v : ℝ} (hdiag : (s : ℝ) = (t : ℝ) → v = 0)
    (hv : |v| ≤ M * |(t : ℝ) - (s : ℝ)| ^ γ) :
    |v| ≤ M * (b - a) ^ (γ - δ) * |(t : ℝ) - (s : ℝ)| ^ δ := by
  by_cases hst : (s : ℝ) = (t : ℝ)
  · rw [hdiag hst, abs_zero]
    have hba : 0 ≤ b - a := by linarith [s.2.1, s.2.2]
    positivity
  · have hpos : 0 < |(t : ℝ) - (s : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hst))
    have hle : |(t : ℝ) - (s : ℝ)| ≤ b - a := abs_sub_le_of_mem_Icc s t
    have hsub : 0 ≤ γ - δ := sub_nonneg.mpr hδγ
    calc
      |v| ≤ M * |(t : ℝ) - (s : ℝ)| ^ γ := hv
      _ = M * |(t : ℝ) - (s : ℝ)| ^ ((γ - δ) + δ) := by rw [sub_add_cancel]
      _ = M * (|(t : ℝ) - (s : ℝ)| ^ (γ - δ) * |(t : ℝ) - (s : ℝ)| ^ δ) := by
          rw [Real.rpow_add hpos]
      _ ≤ M * ((b - a) ^ (γ - δ) * |(t : ℝ) - (s : ℝ)| ^ δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle hsub) (by positivity)) hM
      _ = M * (b - a) ^ (γ - δ) * |(t : ℝ) - (s : ℝ)| ^ δ := by ring

/-- First-level two-parameter $\alpha$-Hölder bound for `RoughPath.skorokhodStepTwoLift` on
$[a, b]$: if $x$ is $(C, \alpha)$-Hölder on $[a, b]$, then
$(s, t) \mapsto (\mathbf{Z}^{\mathrm{Sk}}_a(x)(s, t))_1$ satisfies
`TwoParamHolderWith (2 * C) α` on `Set.Icc a b`. -/
theorem twoParamHolderWith_fst_skorokhodStepTwoLift {C α : ℝ≥0} {a b : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) :
    TwoParamHolderWith (2 * C) α
      (fun st : Set.Icc a b × Set.Icc a b ↦ (skorokhodStepTwoLift a x (st.1, st.2)).1) := by
  rw [twoParamHolderWith_iff]
  intro s t
  rw [Real.norm_eq_abs, dist_Icc_eq_abs_sub, NNReal.coe_mul, NNReal.coe_ofNat]
  exact abs_fst_skorokhodStepTwoLift_le hx s.2 t.2

/-- Second-level two-parameter $2\alpha$-Hölder bound for `RoughPath.skorokhodStepTwoLift` on
$[a, b]$: if $x$ is $(C, \alpha)$-Hölder on $[a, b]$, then
$(s, t) \mapsto (\mathbf{Z}^{\mathrm{Sk}}_a(x)(s, t))_2$ satisfies
`TwoParamHolderWith (2 * C ^ 2) (2 * α)` on `Set.Icc a b`. -/
theorem twoParamHolderWith_snd_skorokhodStepTwoLift {C α : ℝ≥0} {a b : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) :
    TwoParamHolderWith (2 * C ^ 2) (2 * α)
      (fun st : Set.Icc a b × Set.Icc a b ↦ (skorokhodStepTwoLift a x (st.1, st.2)).2) := by
  rw [twoParamHolderWith_iff]
  intro s t
  rw [Real.norm_eq_abs, dist_Icc_eq_abs_sub, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow]
  exact abs_snd_skorokhodStepTwoLift_le hx s.2 t.2

/-- First-level two-parameter $\beta$-Hölder bound for `RoughPath.skorokhodStepTwoLift` on
$[a, b]$ at any exponent $\beta \le \alpha$ when $x$ is $(C, \alpha)$-Hölder on $[a, b]$. -/
theorem twoParamHolderWith_fst_skorokhodStepTwoLift_of_le {C α β : ℝ≥0} {a b : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hβα : β ≤ α) :
    TwoParamHolderWith (2 * C * ‖b - a‖₊ ^ ((α : ℝ) - (β : ℝ))) β
      (fun st : Set.Icc a b × Set.Icc a b ↦ (skorokhodStepTwoLift a x (st.1, st.2)).1) := by
  rw [twoParamHolderWith_iff]
  intro s t
  have hba : 0 ≤ b - a := by linarith [s.2.1, s.2.2]
  rw [Real.norm_eq_abs, dist_Icc_eq_abs_sub, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_rpow, coe_nnNorm, Real.norm_of_nonneg hba]
  refine abs_le_rpow_of_le_exponent (by positivity) (by exact_mod_cast hβα)
    (fun hst ↦ ?_) (abs_fst_skorokhodStepTwoLift_le hx s.2 t.2)
  rw [hst, skorokhodStepTwoLift_diag, Prod.fst_zero]

/-- Second-level two-parameter $2\beta$-Hölder bound for `RoughPath.skorokhodStepTwoLift` on
$[a, b]$ at any exponent $\beta \le \alpha$ when $x$ is $(C, \alpha)$-Hölder on $[a, b]$. -/
theorem twoParamHolderWith_snd_skorokhodStepTwoLift_of_le {C α β : ℝ≥0} {a b : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hβα : β ≤ α) :
    TwoParamHolderWith (2 * C ^ 2 * ‖b - a‖₊ ^ (2 * ((α : ℝ) - (β : ℝ)))) (2 * β)
      (fun st : Set.Icc a b × Set.Icc a b ↦ (skorokhodStepTwoLift a x (st.1, st.2)).2) := by
  rw [twoParamHolderWith_iff]
  intro s t
  have hba : 0 ≤ b - a := by linarith [s.2.1, s.2.2]
  rw [Real.norm_eq_abs, dist_Icc_eq_abs_sub, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_pow, NNReal.coe_rpow, coe_nnNorm, Real.norm_of_nonneg hba,
    mul_sub 2 (α : ℝ) (β : ℝ)]
  refine abs_le_rpow_of_le_exponent (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hβα) zero_le_two)
    (fun hst ↦ ?_) (abs_snd_skorokhodStepTwoLift_le hx s.2 t.2)
  rw [hst, skorokhodStepTwoLift_diag, Prod.snd_zero]

/-- Any pair $(X_1, X_2)$ of two-parameter $(\gamma, 2\gamma)$-Hölder maps on $[a, b]$ agreeing
pointwise with the first and second levels of `RoughPath.skorokhodStepTwoLift` for a path $x$
bounded below on $[a, b]$, anchored at $\mathcal{R}_a(x)(a)$, belongs to
`RoughPath.constrainedGeometricRoughPathSet` for scalar multiplication, the identity involution,
basepoint $a$, and state constraint $[0, \infty)$. -/
theorem mem_constrainedGeometricRoughPathSet_of_skorokhodStepTwoLift {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ≥0} {x : ℝ → ℝ} (hbdd : BddBelow (x '' Set.Icc a b))
    {X₁ : TwoParamHolderSpace γ (Set.Icc a b) ℝ}
    {X₂ : TwoParamHolderSpace (2 * γ) (Set.Icc a b) ℝ}
    (hX₁ : ∀ s t : Set.Icc a b, X₁ (s, t) = (skorokhodStepTwoLift a x (s, t)).1)
    (hX₂ : ∀ s t : Set.Icc a b, X₂ (s, t) = (skorokhodStepTwoLift a x (s, t)).2) :
    (skorokhodReflect a x a, (X₁, X₂)) ∈
      constrainedGeometricRoughPathSet (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
        γ (Set.Icc a b) ⟨a, Set.left_mem_Icc.mpr hab⟩ (Set.Ici 0) := by
  have hpair (s t : Set.Icc a b) : (X₁ (s, t), X₂ (s, t)) = skorokhodStepTwoLift a x (s, t) :=
    Prod.ext (hX₁ s t) (hX₂ s t)
  rw [mem_constrainedGeometricRoughPathSet_iff, toLinearMap₁₂_mul_real, toLinearMap_id_real,
    isChenMultiplicative_iff]
  refine ⟨fun s u t ↦ ?_, fun s t ↦ ?_, fun t ↦ ?_⟩
  · rw [hpair s t, hpair s u, hpair u t]
    exact isChenMultiplicative_iff.mp (isChenMultiplicative_skorokhodStepTwoLift a x) s u t
  · rw [hpair s t]
    exact isGeometricStepTwo_skorokhodStepTwoLift a x s t
  · rw [Set.mem_Ici, hX₁ ⟨a, Set.left_mem_Icc.mpr hab⟩ t, ← anchoredTrace_apply]
    exact anchoredTrace_skorokhodStepTwoLift_nonneg hbdd t.2

end TwoParamBounds

/-! ### Bundled $[0, \infty)$-constrained geometric Skorokhod rough path lifts -/

section BundledLift

/-- Bundled $[0, \infty)$-constrained anchored weakly geometric $\alpha$-Hölder rough path lift
of a $(C, \alpha)$-Hölder scalar path $x$ on $[a, b]$ ($a \le b$) via Skorokhod reflection at
$a$. -/
noncomputable def skorokhodConstrainedGeometricRoughPath {a b : ℝ} (hab : a ≤ b)
    {C α : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) :
    ConstrainedGeometricRoughPath (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      α (Set.Icc a b) ⟨a, Set.left_mem_Icc.mpr hab⟩ (Set.Ici 0) :=
  ⟨(skorokhodReflect a x a,
      (TwoParamHolderSpace.ofHolderWith (2 * C)
          (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).1)
          (twoParamHolderWith_fst_skorokhodStepTwoLift hx),
        TwoParamHolderSpace.ofHolderWith (2 * C ^ 2)
          (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).2)
          (twoParamHolderWith_snd_skorokhodStepTwoLift hx))),
    mem_constrainedGeometricRoughPathSet_iff.mp
      (mem_constrainedGeometricRoughPathSet_of_skorokhodStepTwoLift hab
        (HolderOnWith.bddBelow_image_Icc hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))⟩

/-- Definitional expansion of `RoughPath.skorokhodConstrainedGeometricRoughPath`. -/
theorem skorokhodConstrainedGeometricRoughPath_def {a b : ℝ} (hab : a ≤ b)
    {C α : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) :
    skorokhodConstrainedGeometricRoughPath hab hx =
      ⟨(skorokhodReflect a x a,
          (TwoParamHolderSpace.ofHolderWith (2 * C)
              (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).1)
              (twoParamHolderWith_fst_skorokhodStepTwoLift hx),
            TwoParamHolderSpace.ofHolderWith (2 * C ^ 2)
              (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).2)
              (twoParamHolderWith_snd_skorokhodStepTwoLift hx))),
        mem_constrainedGeometricRoughPathSet_iff.mp
          (mem_constrainedGeometricRoughPathSet_of_skorokhodStepTwoLift hab
            (HolderOnWith.bddBelow_image_Icc hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))⟩ := by
  rfl

/-- Initial anchor of `RoughPath.skorokhodConstrainedGeometricRoughPath` at time $a$. -/
@[simp, grind =]
theorem anchor_skorokhodConstrainedGeometricRoughPath {a b : ℝ} {hab : a ≤ b}
    {C α : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} :
    (skorokhodConstrainedGeometricRoughPath hab hx).1.1 = skorokhodReflect a x a := by
  rfl

/-- First-level evaluation of `RoughPath.skorokhodConstrainedGeometricRoughPath` at $(s, t)$. -/
@[simp, grind =]
theorem fst_skorokhodConstrainedGeometricRoughPath_apply {a b : ℝ} {hab : a ≤ b}
    {C α : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} (s t : Set.Icc a b) :
    (skorokhodConstrainedGeometricRoughPath hab hx).1.2.1 (s, t) =
      (skorokhodStepTwoLift a x (s, t)).1 := by
  rfl

/-- Second-level evaluation of `RoughPath.skorokhodConstrainedGeometricRoughPath` at $(s, t)$. -/
@[simp, grind =]
theorem snd_skorokhodConstrainedGeometricRoughPath_apply {a b : ℝ} {hab : a ≤ b}
    {C α : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} (s t : Set.Icc a b) :
    (skorokhodConstrainedGeometricRoughPath hab hx).1.2.2 (s, t) =
      (skorokhodStepTwoLift a x (s, t)).2 := by
  rfl

/-- Evaluating the anchored first-level trace of `RoughPath.skorokhodConstrainedGeometricRoughPath`
at $t \in [a, b]$ recovers the Skorokhod reflected path $\mathcal{R}_a(x)(t)$. -/
theorem anchor_add_fst_skorokhodConstrainedGeometricRoughPath {a b : ℝ} {hab : a ≤ b}
    {C α : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} (t : Set.Icc a b) :
    (skorokhodConstrainedGeometricRoughPath hab hx).1.1 +
        (skorokhodConstrainedGeometricRoughPath hab hx).1.2.1 (⟨a, Set.left_mem_Icc.mpr hab⟩, t) =
      skorokhodReflect a x t := by
  rw [anchor_skorokhodConstrainedGeometricRoughPath,
    fst_skorokhodConstrainedGeometricRoughPath_apply, ← anchoredTrace_apply,
    anchoredTrace_skorokhodStepTwoLift]

/-- The $\alpha$-Hölder norm of the first-level increment of
`RoughPath.skorokhodConstrainedGeometricRoughPath` is at most $2 C$. -/
theorem norm_fst_skorokhodConstrainedGeometricRoughPath_le {a b : ℝ} {hab : a ≤ b}
    {C α : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) :
    ‖(skorokhodConstrainedGeometricRoughPath hab hx).1.2.1‖ ≤ 2 * (C : ℝ) := by
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
    TwoParamHolderSpace.norm_le_of_twoParamHolderWith
      (A := (skorokhodConstrainedGeometricRoughPath hab hx).1.2.1)
      (twoParamHolderWith_fst_skorokhodStepTwoLift hx)

/-- The $2\alpha$-Hölder norm of the second-level increment of
`RoughPath.skorokhodConstrainedGeometricRoughPath` is at most $2 C^2$. -/
theorem norm_snd_skorokhodConstrainedGeometricRoughPath_le {a b : ℝ} {hab : a ≤ b}
    {C α : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) :
    ‖(skorokhodConstrainedGeometricRoughPath hab hx).1.2.2‖ ≤ 2 * (C : ℝ) ^ 2 := by
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow] using
    TwoParamHolderSpace.norm_le_of_twoParamHolderWith
      (A := (skorokhodConstrainedGeometricRoughPath hab hx).1.2.2)
      (twoParamHolderWith_snd_skorokhodStepTwoLift hx)

/-- Bundled $[0, \infty)$-constrained anchored weakly geometric $\beta$-Hölder rough path lift
of a $(C, \alpha)$-Hölder scalar path $x$ on $[a, b]$ ($a \le b$) at any exponent
$\beta \le \alpha$. -/
noncomputable def skorokhodConstrainedGeometricRoughPathOfLe {a b : ℝ} (hab : a ≤ b)
    {C α β : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) (hβα : β ≤ α) :
    ConstrainedGeometricRoughPath (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      β (Set.Icc a b) ⟨a, Set.left_mem_Icc.mpr hab⟩ (Set.Ici 0) :=
  ⟨(skorokhodReflect a x a,
      (TwoParamHolderSpace.ofHolderWith
          (2 * C * ‖b - a‖₊ ^ ((α : ℝ) - (β : ℝ)))
          (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).1)
          (twoParamHolderWith_fst_skorokhodStepTwoLift_of_le hx hβα),
        TwoParamHolderSpace.ofHolderWith
          (2 * C ^ 2 * ‖b - a‖₊ ^ (2 * ((α : ℝ) - (β : ℝ))))
          (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).2)
          (twoParamHolderWith_snd_skorokhodStepTwoLift_of_le hx hβα))),
    mem_constrainedGeometricRoughPathSet_iff.mp
      (mem_constrainedGeometricRoughPathSet_of_skorokhodStepTwoLift hab
        (HolderOnWith.bddBelow_image_Icc hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))⟩

/-- Definitional expansion of `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe`. -/
theorem skorokhodConstrainedGeometricRoughPathOfLe_def {a b : ℝ} (hab : a ≤ b)
    {C α β : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) (hβα : β ≤ α) :
    skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα =
      ⟨(skorokhodReflect a x a,
          (TwoParamHolderSpace.ofHolderWith
              (2 * C * ‖b - a‖₊ ^ ((α : ℝ) - (β : ℝ)))
              (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).1)
              (twoParamHolderWith_fst_skorokhodStepTwoLift_of_le hx hβα),
            TwoParamHolderSpace.ofHolderWith
              (2 * C ^ 2 * ‖b - a‖₊ ^ (2 * ((α : ℝ) - (β : ℝ))))
              (fun st ↦ (skorokhodStepTwoLift a x (st.1, st.2)).2)
              (twoParamHolderWith_snd_skorokhodStepTwoLift_of_le hx hβα))),
        mem_constrainedGeometricRoughPathSet_iff.mp
          (mem_constrainedGeometricRoughPathSet_of_skorokhodStepTwoLift hab
            (HolderOnWith.bddBelow_image_Icc hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))⟩ := by
  rfl

/-- Initial anchor of `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` at time $a$. -/
@[simp, grind =]
theorem anchor_skorokhodConstrainedGeometricRoughPathOfLe {a b : ℝ} {hab : a ≤ b}
    {C α β : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} {hβα : β ≤ α} :
    (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.1 = skorokhodReflect a x a := by
  rfl

/-- First-level evaluation of `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` at
$(s, t)$. -/
@[simp, grind =]
theorem fst_skorokhodConstrainedGeometricRoughPathOfLe_apply {a b : ℝ} {hab : a ≤ b}
    {C α β : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} {hβα : β ≤ α}
    (s t : Set.Icc a b) :
    (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.1 (s, t) =
      (skorokhodStepTwoLift a x (s, t)).1 := by
  rfl

/-- Second-level evaluation of `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` at
$(s, t)$. -/
@[simp, grind =]
theorem snd_skorokhodConstrainedGeometricRoughPathOfLe_apply {a b : ℝ} {hab : a ≤ b}
    {C α β : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} {hβα : β ≤ α}
    (s t : Set.Icc a b) :
    (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.2 (s, t) =
      (skorokhodStepTwoLift a x (s, t)).2 := by
  rfl

/-- At $\beta = \alpha$, `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` coincides with
`RoughPath.skorokhodConstrainedGeometricRoughPath`. -/
@[simp, grind =]
theorem skorokhodConstrainedGeometricRoughPathOfLe_rfl {a b : ℝ} {hab : a ≤ b}
    {C α : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} :
    skorokhodConstrainedGeometricRoughPathOfLe hab hx le_rfl =
      skorokhodConstrainedGeometricRoughPath hab hx := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext ⟨s, t⟩ <;> rfl

/-- The bundled $\beta$-Hölder Skorokhod rough path lift depends only on the underlying path $x$,
not on the auxiliary $\alpha$-Hölder exponent or constant used to construct it. -/
theorem skorokhodConstrainedGeometricRoughPathOfLe_congr_holder {a b : ℝ} {hab : a ≤ b}
    {C₁ C₂ α₁ α₂ β : ℝ≥0} {x : ℝ → ℝ}
    {hx₁ : HolderOnWith C₁ α₁ x (Set.Icc a b)} {hx₂ : HolderOnWith C₂ α₂ x (Set.Icc a b)}
    {h₁ : β ≤ α₁} {h₂ : β ≤ α₂} :
    skorokhodConstrainedGeometricRoughPathOfLe hab hx₁ h₁ =
      skorokhodConstrainedGeometricRoughPathOfLe hab hx₂ h₂ := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext ⟨s, t⟩ <;> rfl

/-- Evaluating the anchored first-level trace of
`RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` at $t \in [a, b]$ recovers
$\mathcal{R}_a(x)(t)$. -/
theorem anchor_add_fst_skorokhodConstrainedGeometricRoughPathOfLe {a b : ℝ} {hab : a ≤ b}
    {C α β : ℝ≥0} {x : ℝ → ℝ} {hx : HolderOnWith C α x (Set.Icc a b)} {hβα : β ≤ α}
    (t : Set.Icc a b) :
    (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.1 +
        (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.1
          (⟨a, Set.left_mem_Icc.mpr hab⟩, t) =
      skorokhodReflect a x t := by
  rw [anchor_skorokhodConstrainedGeometricRoughPathOfLe,
    fst_skorokhodConstrainedGeometricRoughPathOfLe_apply, ← anchoredTrace_apply,
    anchoredTrace_skorokhodStepTwoLift]

/-- The $\beta$-Hölder norm of the first-level increment of
`RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` is at most $2 C (b - a)^{\alpha - \beta}$. -/
theorem norm_fst_skorokhodConstrainedGeometricRoughPathOfLe_le {a b : ℝ} (hab : a ≤ b)
    {C α β : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) (hβα : β ≤ α) :
    ‖(skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.1‖ ≤
      2 * (C : ℝ) * (b - a) ^ ((α : ℝ) - (β : ℝ)) := by
  have h := TwoParamHolderSpace.norm_le_of_twoParamHolderWith
    (A := (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.1)
    (twoParamHolderWith_fst_skorokhodStepTwoLift_of_le hx hβα)
  rwa [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, coe_nnNorm,
    Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h

/-- The $2\beta$-Hölder norm of the second-level increment of
`RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` is at most
$2 C^2 (b - a)^{2(\alpha - \beta)}$. -/
theorem norm_snd_skorokhodConstrainedGeometricRoughPathOfLe_le {a b : ℝ} (hab : a ≤ b)
    {C α β : ℝ≥0} {x : ℝ → ℝ} (hx : HolderOnWith C α x (Set.Icc a b)) (hβα : β ≤ α) :
    ‖(skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.2‖ ≤
      2 * (C : ℝ) ^ 2 * (b - a) ^ (2 * ((α : ℝ) - (β : ℝ))) := by
  have h := TwoParamHolderSpace.norm_le_of_twoParamHolderWith
    (A := (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.2)
    (twoParamHolderWith_snd_skorokhodStepTwoLift_of_le hx hβα)
  rwa [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_rpow,
    coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h

end BundledLift

/-! ### Quantitative metric stability and subcritical convergence -/

section SubcriticalContinuity

/-- Quantitative $\beta$-Hölder norm bound on the first-level difference of Skorokhod rough path
lifts for $(C, \alpha)$-Hölder paths $x, y$ on $[a, b]$ with $\alpha > 0$, $\beta \le \alpha$, and
$\sup_{u \in [a, b]} |x(u) - y(u)| \le D$. -/
theorem norm_fst_skorokhodConstrainedGeometricRoughPathOfLe_sub_le {a b : ℝ} {hab : a ≤ b}
    {C D α β : ℝ≥0} {x y : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hy : HolderOnWith C α y (Set.Icc a b))
    (hxy : ∀ u ∈ Set.Icc a b, |x u - y u| ≤ D) (hα : 0 < α) (hβα : β ≤ α) :
    ‖(skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.1 -
        (skorokhodConstrainedGeometricRoughPathOfLe hab hy hβα).1.2.1‖ ≤
      (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ)) := by
  let K₁ : ℝ≥0 :=
    ⟨(4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ)), by positivity⟩
  refine TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := K₁) ?_
  rw [twoParamHolderWith_iff]
  intro s t
  rw [TwoParamHolderSpace.coe_sub, Pi.sub_apply,
    fst_skorokhodConstrainedGeometricRoughPathOfLe_apply,
    fst_skorokhodConstrainedGeometricRoughPathOfLe_apply, Real.norm_eq_abs, dist_Icc_eq_abs_sub]
  exact abs_fst_skorokhodStepTwoLift_sub_le hx hy hxy hα hβα s.2 t.2

/-- Quantitative $2\beta$-Hölder norm bound on the second-level difference of Skorokhod rough path
lifts for $(C, \alpha)$-Hölder paths $x, y$ on $[a, b]$ with $\alpha > 0$, $\beta \le \alpha$, and
$\sup_{u \in [a, b]} |x(u) - y(u)| \le D$. -/
theorem norm_snd_skorokhodConstrainedGeometricRoughPathOfLe_sub_le {a b : ℝ} (hab : a ≤ b)
    {C D α β : ℝ≥0} {x y : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hy : HolderOnWith C α y (Set.Icc a b))
    (hxy : ∀ u ∈ Set.Icc a b, |x u - y u| ≤ D) (hα : 0 < α) (hβα : β ≤ α) :
    ‖(skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1.2.2 -
        (skorokhodConstrainedGeometricRoughPathOfLe hab hy hβα).1.2.2‖ ≤
      (1 / 2 : ℝ) * (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) *
        (4 * (C : ℝ)) ^ (1 + (β : ℝ) / (α : ℝ)) * (b - a) ^ ((α : ℝ) - (β : ℝ)) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let K₂ : ℝ≥0 :=
    ⟨(1 / 2 : ℝ) * (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) *
        (4 * (C : ℝ)) ^ (1 + (β : ℝ) / (α : ℝ)) * (b - a) ^ ((α : ℝ) - (β : ℝ)), by positivity⟩
  refine TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := K₂) ?_
  rw [twoParamHolderWith_iff]
  intro s t
  rw [TwoParamHolderSpace.coe_sub, Pi.sub_apply,
    snd_skorokhodConstrainedGeometricRoughPathOfLe_apply,
    snd_skorokhodConstrainedGeometricRoughPathOfLe_apply, Real.norm_eq_abs, dist_Icc_eq_abs_sub,
    NNReal.coe_mul, NNReal.coe_ofNat]
  exact abs_snd_skorokhodStepTwoLift_sub_le hx hy hxy hα hβα s.2 t.2

/-- Quantitative metric stability of `RoughPath.skorokhodConstrainedGeometricRoughPathOfLe` in
$\mathscr{C}_{g, [0, \infty)}^\beta([a, b], a, B, \mathrm{id}_{\mathbb{R}})$: if $x$ and $y$ are
$(C, \alpha)$-Hölder on $[a, b]$ with $\alpha > 0$, $\beta \le \alpha$, and
$\sup_{u \in [a, b]} |x(u) - y(u)| \le D$, then the subspace distance between their $\beta$-Hölder
Skorokhod rough path lifts is bounded by the maximum of the anchor Lipschitz bound $2 D$ and the
first- and second-level subcritical interpolation bounds. -/
theorem dist_skorokhodConstrainedGeometricRoughPathOfLe_le {a b : ℝ} (hab : a ≤ b)
    {C D α β : ℝ≥0} {x y : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hy : HolderOnWith C α y (Set.Icc a b))
    (hxy : ∀ u ∈ Set.Icc a b, |x u - y u| ≤ D) (hα : 0 < α) (hβα : β ≤ α) :
    dist (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα)
        (skorokhodConstrainedGeometricRoughPathOfLe hab hy hβα) ≤
      max (2 * (D : ℝ))
        (max ((4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ)))
          ((1 / 2 : ℝ) * (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) *
            (4 * (C : ℝ)) ^ (1 + (β : ℝ) / (α : ℝ)) * (b - a) ^ ((α : ℝ) - (β : ℝ)))) := by
  change dist (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβα).1
      (skorokhodConstrainedGeometricRoughPathOfLe hab hy hβα).1 ≤ _
  rw [Prod.dist_eq, Prod.dist_eq, anchor_skorokhodConstrainedGeometricRoughPathOfLe,
    anchor_skorokhodConstrainedGeometricRoughPathOfLe, Real.dist_eq, dist_eq_norm, dist_eq_norm]
  have h0 : |skorokhodReflect a x a - skorokhodReflect a y a| ≤ 2 * (D : ℝ) :=
    abs_skorokhodReflect_sub_le (HolderOnWith.bddBelow_image_Icc hx)
      (HolderOnWith.bddBelow_image_Icc hy) ⟨le_rfl, hab⟩ fun s hs ↦
      hxy s ⟨hs.1, hs.2.trans hab⟩
  have h1 :=
    norm_fst_skorokhodConstrainedGeometricRoughPathOfLe_sub_le (hab := hab) hx hy hxy hα hβα
  have h2 := norm_snd_skorokhodConstrainedGeometricRoughPathOfLe_sub_le hab hx hy hxy hα hβα
  exact max_le_max h0 (max_le_max h1 h2)

/-- Subcritical convergence of Skorokhod rough path lifts across bounded $\alpha$-Hölder balls: if
$(x_i)$ and $x$ are $(C, \alpha)$-Hölder on $[a, b]$, $\beta < \alpha$, and $x_i \to x$ uniformly
on $[a, b]$ along a filter $l$, then their Skorokhod rough path lifts converge in
$\mathscr{C}_{g, [0, \infty)}^\beta([a, b], a, B, \mathrm{id}_{\mathbb{R}})$ along $l$. -/
theorem tendsto_skorokhodConstrainedGeometricRoughPathOfLe {ι : Type*} {l : Filter ι} {a b : ℝ}
    (hab : a ≤ b) {C α β : ℝ≥0} {xseq : ι → ℝ → ℝ} {x : ℝ → ℝ}
    (hxseq : ∀ i : ι, HolderOnWith C α (xseq i) (Set.Icc a b))
    (hx : HolderOnWith C α x (Set.Icc a b)) (hβ : β < α)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ u ∈ Set.Icc a b, |xseq i u - x u| ≤ ε) :
    Filter.Tendsto (fun i ↦ skorokhodConstrainedGeometricRoughPathOfLe hab (hxseq i) hβ.le) l
      (nhds (skorokhodConstrainedGeometricRoughPathOfLe hab hx hβ.le)) := by
  have hα : 0 < α := pos_of_gt hβ
  have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα
  have hθ_pos : 0 < 1 - (β : ℝ) / (α : ℝ) :=
    sub_pos.mpr ((div_lt_one hα_pos).mpr (by exact_mod_cast hβ))
  let θ : ℝ := 1 - (β : ℝ) / (α : ℝ)
  let M₁ : ℝ := (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ))
  let M₂ : ℝ := (4 * (C : ℝ)) ^ (1 + (β : ℝ) / (α : ℝ))
  let M₃ : ℝ := (b - a) ^ ((α : ℝ) - (β : ℝ))
  let φ : ℝ → ℝ := fun δ ↦
    max (2 * δ) (max ((4 * δ) ^ θ * M₁) ((1 / 2 : ℝ) * (4 * δ) ^ θ * M₂ * M₃))
  have hrpow_cont : ContinuousAt (fun δ : ℝ ↦ (4 * δ) ^ θ) 0 := by
    have hcomp : (fun δ : ℝ ↦ (4 * δ) ^ θ) = (fun u : ℝ ↦ u ^ θ) ∘ (fun δ : ℝ ↦ 4 * δ) := rfl
    rw [hcomp]
    refine ContinuousAt.comp ?_ ((continuous_const.mul continuous_id).continuousAt)
    simpa only [mul_zero] using Real.continuousAt_rpow_const 0 θ (Or.inr hθ_pos.le)
  have hφ_cont : ContinuousAt φ 0 :=
    ((continuous_const.mul continuous_id).continuousAt).max
      ((hrpow_cont.mul continuousAt_const).max
        (((continuousAt_const.mul hrpow_cont).mul continuousAt_const).mul continuousAt_const))
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [mul_zero, mul_zero, Real.zero_rpow hθ_pos.ne', zero_mul, mul_zero, zero_mul, zero_mul,
      max_self, max_self]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hφ_cont ε hε
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hφδ : φ δ < ε := by
    have hlt : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact half_lt_self hδ₀_pos
    have hdist := hδ₀ hlt
    rw [hφ0, Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  let D : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  filter_upwards [hunif δ hδ_pos] with i hi
  exact (dist_skorokhodConstrainedGeometricRoughPathOfLe_le (D := D) hab (hxseq i) hx hi hα
    hβ.le).trans_lt hφδ

end SubcriticalContinuity

/-! ### Domain-authentic nontriviality witnesses -/

section Witnesses

/-- For every nonempty interval $[a, b]$ ($a \le b$) and exponent $\alpha \ge 0$, the
$[0, \infty)$-constrained anchored geometric Skorokhod rough path space is nontrivial. -/
scoped instance instNontrivialSkorokhodConstrainedGeometricRoughPath {a b : ℝ} (hab : a ≤ b)
    (α : ℝ≥0) :
    Nontrivial
      (ConstrainedGeometricRoughPath (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
        α (Set.Icc a b) ⟨a, Set.left_mem_Icc.mpr hab⟩ (Set.Ici 0)) := by
  have hx0 : HolderOnWith 0 α (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc a b) :=
    HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp
  have hx1 : HolderOnWith 0 α (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc a b) :=
    HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp
  refine ⟨skorokhodConstrainedGeometricRoughPath hab hx0,
    skorokhodConstrainedGeometricRoughPath hab hx1, fun h ↦ ?_⟩
  have hanc := congrArg (fun Z ↦ Z.1.1) h
  simp only [anchor_skorokhodConstrainedGeometricRoughPath, skorokhodReflect_self] at hanc
  norm_num at hanc

/-- Nontriviality witness on $[0, 1]$: for any exponent $\alpha \le 1$, the zero path and the
identity path are $(1, \alpha)$-Hölder on $[0, 1]$, share the initial anchor $0$, and determine
distinct elements of `RoughPath.ConstrainedGeometricRoughPath`. -/
theorem exists_skorokhodConstrainedGeometricRoughPath_ne_on_Icc {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ (x y : ℝ → ℝ) (hx : HolderOnWith 1 α x (Set.Icc (0 : ℝ) 1))
      (hy : HolderOnWith 1 α y (Set.Icc (0 : ℝ) 1)),
      (skorokhodConstrainedGeometricRoughPath zero_le_one hx).1.1 =
        (skorokhodConstrainedGeometricRoughPath zero_le_one hy).1.1 ∧
      skorokhodConstrainedGeometricRoughPath zero_le_one hx ≠
        skorokhodConstrainedGeometricRoughPath zero_le_one hy := by
  have hx : HolderOnWith 1 α (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    HolderOnWith.of_dist_le fun s _ t _ ↦ by
      rw [dist_self]
      positivity
  have hy : HolderOnWith 1 α (fun t : ℝ ↦ t) (Set.Icc (0 : ℝ) 1) :=
    HolderOnWith.of_dist_le fun s hs t ht ↦ by
      rw [NNReal.coe_one, one_mul]
      by_cases hst : dist s t = 0
      · rw [hst]
        exact Real.rpow_nonneg le_rfl _
      · have hd_pos : 0 < dist s t := lt_of_le_of_ne dist_nonneg (Ne.symm hst)
        have hd_le : dist s t ≤ 1 := by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩
        calc
          dist s t = dist s t ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist s t ^ (α : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le (by exact_mod_cast hα)
  refine ⟨fun _ ↦ 0, fun t ↦ t, hx, hy, by simp, fun h ↦ ?_⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have heval := congrArg (fun Z ↦ Z.1.2.1 (t₀, t₁)) h
  simp only [fst_skorokhodConstrainedGeometricRoughPath_apply, fst_skorokhodStepTwoLift,
    t₀, t₁, skorokhodReflect_self, max_self, sub_zero] at heval
  have hreg0 : skorokhodRegulator 0 (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 :=
    le_antisymm
      (skorokhodRegulator_le_of_nonneg_monotoneOn (ℓ := fun _ ↦ 0) le_rfl monotoneOn_const
        (fun _ _ ↦ by norm_num) ⟨zero_le_one, le_rfl⟩)
      (skorokhodRegulator_nonneg (HolderOnWith.bddBelow_image_Icc hx) ⟨zero_le_one, le_rfl⟩)
  have hreg1 : skorokhodRegulator 0 (fun t : ℝ ↦ t) 1 = 0 :=
    le_antisymm
      (skorokhodRegulator_le_of_nonneg_monotoneOn (ℓ := fun _ ↦ 0) le_rfl monotoneOn_const
        (fun s hs ↦ by linarith [hs.1]) ⟨zero_le_one, le_rfl⟩)
      (skorokhodRegulator_nonneg (HolderOnWith.bddBelow_image_Icc hy) ⟨zero_le_one, le_rfl⟩)
  rw [skorokhodReflect_def, skorokhodReflect_def, hreg0, hreg1] at heval
  norm_num at heval

end Witnesses

end RoughPath
