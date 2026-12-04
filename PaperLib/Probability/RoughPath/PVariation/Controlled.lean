module

public import PaperLib.Probability.RoughPath.ControlledPath
public import PaperLib.Probability.RoughPath.PVariation.Control
public import PaperLib.Topology.ConstrainedRoughPaths.ChenGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Step-Two $p$-Variation Rough Paths and $(p, q)$-Controlled Paths

This module defines step-two continuous $p$-variation rough paths (`RoughPath.IsPRoughPathOn`,
`RoughPath.PRoughPathOn`) over general normed spaces equipped with a continuous bilinear map
$B : V \toL[\mathbb{R}] V \toL[\mathbb{R}] W$, their canonical superadditive control
`RoughPath.roughPathControl`, and $(p, q)$-controlled rough paths
(`RoughPath.IsPQControlledPathOn`, `RoughPath.PQControlledPath`) with their seminorm
`RoughPath.pqControlledSeminorm`, basepoint norm `RoughPath.pqControlledNorm`, regularity bounds,
linear closure properties, and canonical Euclidean outer product and contraction maps.

## Main declarations

- `RoughPath.roughPathControl`, `RoughPath.roughPathControl_def`,
  `RoughPath.roughPathControl_apply`: combined control
  $\|X\|_{p\text{-var};[s, t]}^p + \|\mathbb{X}\|_{(p/2)\text{-var};[s, t]}^{p/2}$.
- `RoughPath.IsPRoughPathOn`, `RoughPath.isPRoughPathOn_def`, `RoughPath.isPRoughPathOn_iff`,
  `RoughPath.PRoughPathOn`: step-two continuous $p$-variation rough paths ($2 \le p < 3$) with
  Chen multiplicativity and continuous superadditive `roughPathControl`.
- `RoughPath.IsPQControlledPathOn`, `RoughPath.isPQControlledPathOn_def`,
  `RoughPath.isPQControlledPathOn_iff`, `RoughPath.PQControlledPath`: $(p, q)$-controlled rough
  paths over $X$ on $[a, b]$.
- `RoughPath.pqControlledSeminorm`, `RoughPath.pqControlledNorm`: homogeneous seminorm
  $\|Y'\|_{p\text{-var};[a, b]} + \|R^Y\|_{q\text{-var};[a, b]}$ and pinned norm
  $\|Y(a)\| + \|Y'(a)\| + \|(Y, Y')\|_{X; p, q; [a, b]}$.
- `RoughPath.continuousOn_controlledRemainder`, `RoughPath.norm_apply_le_of_hasFinitePVariationOn`,
  `RoughPath.pVariationSeminorm_le_of_isPQControlledPathOn`, `RoughPath.IsPQControlledPathOn.add`,
  `RoughPath.IsPQControlledPathOn.sub`, `RoughPath.IsPQControlledPathOn.const_smul`: continuity,
  uniform and $p$-variation bounds, and vector-space closure of $(p, q)$-controlled paths.
- `RoughPath.euclideanOuterProd`, `RoughPath.euclideanContraction`,
  `RoughPath.euclideanContraction_euclideanOuterProd`: canonical outer product and contraction
  on `EuclideanSpace ℝ (Fin d)`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace RoughPath

/-! ### Step-two $p$-variation rough paths -/

section RoughPathControl

variable {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]

/-- Combined superadditive control
$\omega_{\mathbf{X}}(s, t) = \|X\|_{p\text{-var};[s, t]}^p +
\|\mathbb{X}\|_{(p/2)\text{-var};[s, t]}^{p/2}$ associated with a step-two $p$-rough path. -/
noncomputable def roughPathControl (p : ℝ) (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (st : ℝ × ℝ) : ℝ≥0 :=
  pVariationControl p X st + twoParamPVarControl (p / 2) 𝕏 st

/-- Explicit equational unfolding of `RoughPath.roughPathControl`. -/
theorem roughPathControl_def (p : ℝ) (X : ℝ → V) (𝕏 : ℝ × ℝ → W) :
    roughPathControl p X 𝕏 =
      fun st ↦ pVariationControl p X st + twoParamPVarControl (p / 2) 𝕏 st := rfl

/-- Pointwise evaluation of `RoughPath.roughPathControl`. -/
@[simp, grind =]
theorem roughPathControl_apply (p : ℝ) (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (st : ℝ × ℝ) :
    roughPathControl p X 𝕏 st = pVariationControl p X st + twoParamPVarControl (p / 2) 𝕏 st := rfl

end RoughPathControl

section PRoughPath

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Step-two continuous $p$-variation rough path predicate on $[a, b]$ ($2 \le p < 3$) with
respect to a continuous bilinear map $B : V \toL[\mathbb{R}] V \toL[\mathbb{R}] W$. -/
def IsPRoughPathOn (B : V →L[ℝ] V →L[ℝ] W) (p : ℝ) (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (a b : ℝ) : Prop :=
  2 ≤ p ∧ p < 3 ∧
    IsChenMultiplicativeOn B.toLinearMap₁₂ (fun st ↦ (chordalIncrement X st, 𝕏 st)) (Icc a b) ∧
    ContinuousOn X (Icc a b) ∧ ContinuousOn 𝕏 (Icc a b ×ˢ Icc a b) ∧
    HasFinitePVariationOn p X (Icc a b) ∧ HasFiniteTwoParamPVar (p / 2) 𝕏 a b

/-- Explicit equational unfolding of `RoughPath.IsPRoughPathOn`. -/
theorem isPRoughPathOn_def (B : V →L[ℝ] V →L[ℝ] W) (p : ℝ) (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (a b : ℝ) :
    IsPRoughPathOn B p X 𝕏 a b =
      (2 ≤ p ∧ p < 3 ∧
        IsChenMultiplicativeOn B.toLinearMap₁₂ (fun st ↦ (chordalIncrement X st, 𝕏 st)) (Icc a b) ∧
        ContinuousOn X (Icc a b) ∧ ContinuousOn 𝕏 (Icc a b ×ˢ Icc a b) ∧
        HasFinitePVariationOn p X (Icc a b) ∧ HasFiniteTwoParamPVar (p / 2) 𝕏 a b) := rfl

@[simp, grind =]
theorem isPRoughPathOn_iff {B : V →L[ℝ] V →L[ℝ] W} {p : ℝ} {X : ℝ → V} {𝕏 : ℝ × ℝ → W}
    {a b : ℝ} :
    IsPRoughPathOn B p X 𝕏 a b ↔
      2 ≤ p ∧ p < 3 ∧
        IsChenMultiplicativeOn B.toLinearMap₁₂ (fun st ↦ (chordalIncrement X st, 𝕏 st)) (Icc a b) ∧
        ContinuousOn X (Icc a b) ∧ ContinuousOn 𝕏 (Icc a b ×ˢ Icc a b) ∧
        HasFinitePVariationOn p X (Icc a b) ∧ HasFiniteTwoParamPVar (p / 2) 𝕏 a b := Iff.rfl

/-- Bundled step-two continuous $p$-variation rough path on $[a, b]$ over $(V, W, B)$. -/
@[ext]
structure PRoughPathOn (B : V →L[ℝ] V →L[ℝ] W) (p a b : ℝ) where
  /-- First-level path $X : \mathbb{R} \to V$. -/
  path : ℝ → V
  /-- Second-level lift $\mathbb{X} : \mathbb{R} \times \mathbb{R} \to W$. -/
  area : ℝ × ℝ → W
  /-- Lower bound $2 \le p$. -/
  two_le_p : 2 ≤ p
  /-- Upper bound $p < 3$. -/
  p_lt_three : p < 3
  /-- Step-two Chen multiplicativity on $[a, b]$. -/
  chen : IsChenMultiplicativeOn B.toLinearMap₁₂ (fun st ↦ (chordalIncrement path st, area st))
    (Icc a b)
  /-- Continuity of the first-level path on $[a, b]$. -/
  continuousOn_path : ContinuousOn path (Icc a b)
  /-- Joint continuity of the second-level lift on $[a, b] \times [a, b]$. -/
  continuousOn_area : ContinuousOn area (Icc a b ×ˢ Icc a b)
  /-- Finite $p$-variation of the first-level path on $[a, b]$. -/
  hasFinitePVariationOn_path : HasFinitePVariationOn p path (Icc a b)
  /-- Finite $(p / 2)$-variation of the second-level lift on $[a, b]$. -/
  hasFiniteTwoParamPVar_area : HasFiniteTwoParamPVar (p / 2) area a b

namespace PRoughPathOn

variable {B : V →L[ℝ] V →L[ℝ] W} {p a b : ℝ}

/-- Every bundled `PRoughPathOn` satisfies `IsPRoughPathOn`. -/
theorem isPRoughPathOn (Xrp : PRoughPathOn B p a b) :
    IsPRoughPathOn B p Xrp.path Xrp.area a b :=
  ⟨Xrp.two_le_p, Xrp.p_lt_three, Xrp.chen, Xrp.continuousOn_path, Xrp.continuousOn_area,
    Xrp.hasFinitePVariationOn_path, Xrp.hasFiniteTwoParamPVar_area⟩

/-- Construct a bundled `PRoughPathOn` from an `IsPRoughPathOn` witness. -/
def ofIsPRoughPathOn {X : ℝ → V} {𝕏 : ℝ × ℝ → W} (h : IsPRoughPathOn B p X 𝕏 a b) :
    PRoughPathOn B p a b :=
  ⟨X, 𝕏, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

@[simp, grind =]
theorem ofIsPRoughPathOn_path {X : ℝ → V} {𝕏 : ℝ × ℝ → W} (h : IsPRoughPathOn B p X 𝕏 a b) :
    (ofIsPRoughPathOn h).path = X := rfl

@[simp, grind =]
theorem ofIsPRoughPathOn_area {X : ℝ → V} {𝕏 : ℝ × ℝ → W} (h : IsPRoughPathOn B p X 𝕏 a b) :
    (ofIsPRoughPathOn h).area = 𝕏 := rfl

/-- Positivity $0 < p$ for any `PRoughPathOn`. -/
theorem p_pos (Xrp : PRoughPathOn B p a b) : 0 < p := by linarith [Xrp.two_le_p]

/-- Positivity $0 < p / 2$ for any `PRoughPathOn`. -/
theorem half_p_pos (Xrp : PRoughPathOn B p a b) : 0 < p / 2 := half_pos Xrp.p_pos

/-- Diagonal vanishing $\mathbb{X}(t, t) = 0$ on $[a, b]$ from Chen multiplicativity. -/
theorem area_diag (Xrp : PRoughPathOn B p a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Xrp.area (t, t) = 0 := congrArg Prod.snd (Xrp.chen.diag_eq_zero ht)

/-- Second-level Chen identity on $[a, b]$. -/
theorem area_chen (Xrp : PRoughPathOn B p a b) {s u t : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    Xrp.area (s, t) =
      Xrp.area (s, u) + Xrp.area (u, t) + B (Xrp.path u - Xrp.path s) (Xrp.path t - Xrp.path u) :=
  Xrp.chen.snd_eq hs hu ht

/-- The combined rough-path control `roughPathControl p Xrp.path Xrp.area` is a superadditive
control on $[a, b]$. -/
theorem isControlOn_roughPathControl (Xrp : PRoughPathOn B p a b) :
    IsControlOn (roughPathControl p Xrp.path Xrp.area) (Icc a b) :=
  (isControlOn_pVariationControl Xrp.p_pos Xrp.hasFinitePVariationOn_path).add
    (isControlOn_twoParamPVarControl Xrp.half_p_pos (fun _ ht ↦ Xrp.area_diag ht)
      Xrp.hasFiniteTwoParamPVar_area)

/-- Joint continuity of `roughPathControl p Xrp.path Xrp.area` on $[a, b] \times [a, b]$. -/
theorem continuousOn_roughPathControl (Xrp : PRoughPathOn B p a b) :
    ContinuousOn (roughPathControl p Xrp.path Xrp.area) (Icc a b ×ˢ Icc a b) :=
  (continuousOn_pVariationControl Xrp.p_pos Xrp.continuousOn_path
      Xrp.hasFinitePVariationOn_path).add
    (continuousOn_twoParamPVarControl Xrp.half_p_pos Xrp.continuousOn_area
      (fun _ ht ↦ Xrp.area_diag ht) Xrp.hasFiniteTwoParamPVar_area)

end PRoughPathOn

end PRoughPath

/-! ### $(p, q)$-Controlled rough paths -/

section PQControlled

variable {V F : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Predicate for a $(p, q)$-controlled path $(Y, Y')$ over $X$ on $[a, b]$: $Y$ and $Y'$ are
continuous with finite $p$-variation on $[a, b]$, and the controlled Taylor remainder
$R^Y(s, t) = Y(t) - Y(s) - Y'(s)(X(t) - X(s))$ has finite two-parameter $q$-variation on
$[a, b]$. -/
def IsPQControlledPathOn (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) : Prop :=
  ContinuousOn Y (Icc a b) ∧ ContinuousOn Y' (Icc a b) ∧
    HasFinitePVariationOn p Y (Icc a b) ∧ HasFinitePVariationOn p Y' (Icc a b) ∧
    HasFiniteTwoParamPVar q (controlledRemainder (chordalIncrement X) Y Y') a b

/-- Explicit equational unfolding of `RoughPath.IsPQControlledPathOn`. -/
theorem isPQControlledPathOn_def (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) :
    IsPQControlledPathOn p q X Y Y' a b =
      (ContinuousOn Y (Icc a b) ∧ ContinuousOn Y' (Icc a b) ∧
        HasFinitePVariationOn p Y (Icc a b) ∧ HasFinitePVariationOn p Y' (Icc a b) ∧
        HasFiniteTwoParamPVar q (controlledRemainder (chordalIncrement X) Y Y') a b) := rfl

@[simp, grind =]
theorem isPQControlledPathOn_iff {p q : ℝ} {X : ℝ → V} {Y : ℝ → F} {Y' : ℝ → V →L[ℝ] F}
    {a b : ℝ} :
    IsPQControlledPathOn p q X Y Y' a b ↔
      ContinuousOn Y (Icc a b) ∧ ContinuousOn Y' (Icc a b) ∧
        HasFinitePVariationOn p Y (Icc a b) ∧ HasFinitePVariationOn p Y' (Icc a b) ∧
        HasFiniteTwoParamPVar q (controlledRemainder (chordalIncrement X) Y Y') a b := Iff.rfl

/-- Seminorm $\|(Y, Y')\|_{p, q, X} = \|Y'\|_{p\text{-var};[a, b]} + \|R^Y\|_{q\text{-var};[a, b]}$
on $(p, q)$-controlled rough paths over $X$ on $[a, b]$. -/
noncomputable def pqControlledSeminorm (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) : ℝ :=
  pVariationSeminorm p Y' (Icc a b) +
    twoParamPVar q (controlledRemainder (chordalIncrement X) Y Y') a b

/-- Explicit equational unfolding of `RoughPath.pqControlledSeminorm`. -/
theorem pqControlledSeminorm_def (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) :
    pqControlledSeminorm p q X Y Y' a b =
      pVariationSeminorm p Y' (Icc a b) +
        twoParamPVar q (controlledRemainder (chordalIncrement X) Y Y') a b := rfl

/-- Nonnegativity of `RoughPath.pqControlledSeminorm`. -/
theorem pqControlledSeminorm_nonneg (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) : 0 ≤ pqControlledSeminorm p q X Y Y' a b :=
  add_nonneg (pVariationSeminorm_nonneg _ _ _) (twoParamPVar_nonneg _ _ _ _)

/-- Basepoint norm $\|(Y, Y')\|_{\mathcal{D}_X^{p, q}} = \|Y(a)\| + \|Y'(a)\| +
\|(Y, Y')\|_{p, q, X}$ on $(p, q)$-controlled rough paths over $X$ on $[a, b]$. -/
noncomputable def pqControlledNorm (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) : ℝ :=
  ‖Y a‖ + ‖Y' a‖ + pqControlledSeminorm p q X Y Y' a b

/-- Explicit equational unfolding of `RoughPath.pqControlledNorm`. -/
theorem pqControlledNorm_def (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) :
    pqControlledNorm p q X Y Y' a b =
      ‖Y a‖ + ‖Y' a‖ + pqControlledSeminorm p q X Y Y' a b := rfl

/-- Nonnegativity of `RoughPath.pqControlledNorm`. -/
theorem pqControlledNorm_nonneg (p q : ℝ) (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (a b : ℝ) : 0 ≤ pqControlledNorm p q X Y Y' a b :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (pqControlledSeminorm_nonneg _ _ _ _ _ _ _)

end PQControlled

section PQControlledStruct

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bundled $(p, q)$-controlled rough path $(Y, Y') \in \mathcal{D}_X^{p, q}([a, b], F)$. -/
@[ext]
structure PQControlledPath (p q : ℝ) (X : ℝ → V) (F : Type*) (a b : ℝ)
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Controlled path $Y : \mathbb{R} \to F$. -/
  path : ℝ → F
  /-- Gubinelli derivative $Y' : \mathbb{R} \to V \toL[\mathbb{R}] F$. -/
  deriv : ℝ → V →L[ℝ] F
  /-- Proof that $(Y, Y')$ is $(p, q)$-controlled over $X$ on $[a, b]$. -/
  isControlled : IsPQControlledPathOn p q X path deriv a b

end PQControlledStruct

section PQControlled

variable {V F : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Controlled Taylor remainder $R^Y$ vanishes on the diagonal. -/
@[grind =]
theorem controlledRemainder_chordalIncrement_diag (X : ℝ → V) (Y : ℝ → F) (Y' : ℝ → V →L[ℝ] F)
    (t : ℝ) : controlledRemainder (chordalIncrement X) Y Y' (t, t) = 0 := by
  simp [controlledRemainder_apply, chordalIncrement_apply]

/-- Joint continuity of the controlled Taylor remainder on $[a, b] \times [a, b]$. -/
theorem continuousOn_controlledRemainder {X : ℝ → V} {Y : ℝ → F} {Y' : ℝ → V →L[ℝ] F} {a b : ℝ}
    (hX : ContinuousOn X (Icc a b)) (hY : ContinuousOn Y (Icc a b))
    (hY' : ContinuousOn Y' (Icc a b)) :
    ContinuousOn (controlledRemainder (chordalIncrement X) Y Y') (Icc a b ×ˢ Icc a b) := by
  have hY2 := hY.comp (continuousOn_snd : ContinuousOn Prod.snd (Icc a b ×ˢ Icc a b)) fun _ h ↦ h.2
  have hY1 := hY.comp (continuousOn_fst : ContinuousOn Prod.fst (Icc a b ×ˢ Icc a b)) fun _ h ↦ h.1
  have hY'1 :=
    hY'.comp (continuousOn_fst : ContinuousOn Prod.fst (Icc a b ×ˢ Icc a b)) fun _ h ↦ h.1
  have hXinc : ContinuousOn (chordalIncrement X) (Icc a b ×ˢ Icc a b) :=
    (hX.comp (continuousOn_snd : ContinuousOn Prod.snd (Icc a b ×ˢ Icc a b)) fun _ h ↦ h.2).sub
      (hX.comp (continuousOn_fst : ContinuousOn Prod.fst (Icc a b ×ˢ Icc a b)) fun _ h ↦ h.1)
  exact (hY2.sub hY1).sub
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := F)).continuous.comp_continuousOn
      (hY'1.prodMk hXinc))

/-- Uniform bound on a path from its basepoint value and $p$-variation seminorm ($0 < p$). -/
theorem norm_apply_le_of_hasFinitePVariationOn {E : Type*} [SeminormedAddCommGroup E] {p a b t : ℝ}
    (hp : 0 < p) {f : ℝ → E} (hf : HasFinitePVariationOn p f (Icc a b)) (ht : t ∈ Icc a b) :
    ‖f t‖ ≤ ‖f a‖ + pVariationSeminorm p f (Icc a b) := by
  have hd : ‖f t - f a‖ ≤ pVariationSeminorm p f (Icc a b) := by
    rw [← dist_eq_norm]
    exact hf.dist_le_pVariationSeminorm hp ht (left_mem_Icc.mpr (ht.1.trans ht.2))
  calc ‖f t‖ = ‖f a + (f t - f a)‖ := by congr 1; abel
    _ ≤ ‖f a‖ + pVariationSeminorm p f (Icc a b) := (norm_add_le _ _).trans (add_le_add_right hd _)

/-- First-level $p$-variation bound for a $(p, q)$-controlled path ($1 \le q \le p$). -/
theorem pVariationSeminorm_le_of_isPQControlledPathOn {p q a b : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {X : ℝ → V} {Y : ℝ → F} {Y' : ℝ → V →L[ℝ] F} (hX : HasFinitePVariationOn p X (Icc a b))
    (hY : IsPQControlledPathOn p q X Y Y' a b) :
    pVariationSeminorm p Y (Icc a b) ≤
      (‖Y' a‖ + pVariationSeminorm p Y' (Icc a b)) * pVariationSeminorm p X (Icc a b) +
        twoParamPVar q (controlledRemainder (chordalIncrement X) Y Y') a b := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp1 : 1 ≤ p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  let R₁ : ℝ × ℝ → F := fun st ↦ Y' st.1 (X st.2 - X st.1)
  have hR₁ := twoParamPVar_le_of_norm_le_mul (R₁ := R₁) (R₂ := chordalIncrement X) hp0
    (add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _))
    ((hasFiniteTwoParamPVar_chordalIncrement_iff p X a b).mpr hX) fun u hu _ _ _ ↦
      ((Y' u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_apply_le_of_hasFinitePVariationOn hp0 hY.2.2.2.1 hu) (norm_nonneg _))
  have hsplit : chordalIncrement Y = R₁ + controlledRemainder (chordalIncrement X) Y Y' := by
    ext st; simp only [chordalIncrement_apply, Pi.add_apply, R₁, controlledRemainder_apply]; abel
  rw [← twoParamPVar_chordalIncrement p, hsplit]
  exact (twoParamPVar_add_le hp1 hR₁.1 (hY.2.2.2.2.of_le hq0 hqp)).trans (add_le_add
    (by simpa only [twoParamPVar_chordalIncrement p] using hR₁.2)
    (twoParamPVar_le_of_le hq0 hqp hY.2.2.2.2))

/-- Linearity of `IsPQControlledPathOn` under subtraction ($1 \le p$, $1 \le q$). -/
theorem IsPQControlledPathOn.sub {p q a b : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {X : ℝ → V}
    {Y₁ Y₂ : ℝ → F} {Y'₁ Y'₂ : ℝ → V →L[ℝ] F}
    (h₁ : IsPQControlledPathOn p q X Y₁ Y'₁ a b) (h₂ : IsPQControlledPathOn p q X Y₂ Y'₂ a b) :
    IsPQControlledPathOn p q X (Y₁ - Y₂) (Y'₁ - Y'₂) a b :=
  ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, h₁.2.2.1.sub h₂.2.2.1 hp, h₁.2.2.2.1.sub h₂.2.2.2.1 hp,
    by rw [controlledRemainder_sub]; exact h₁.2.2.2.2.sub h₂.2.2.2.2 hq⟩

/-- Linearity of `IsPQControlledPathOn` under addition ($1 \le p$, $1 \le q$). -/
theorem IsPQControlledPathOn.add {p q a b : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {X : ℝ → V}
    {Y₁ Y₂ : ℝ → F} {Y'₁ Y'₂ : ℝ → V →L[ℝ] F}
    (h₁ : IsPQControlledPathOn p q X Y₁ Y'₁ a b) (h₂ : IsPQControlledPathOn p q X Y₂ Y'₂ a b) :
    IsPQControlledPathOn p q X (Y₁ + Y₂) (Y'₁ + Y'₂) a b :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1 hp, h₁.2.2.2.1.add h₂.2.2.2.1 hp,
    by rw [controlledRemainder_add]; exact h₁.2.2.2.2.add h₂.2.2.2.2 hq⟩

/-- Scalar closure of `IsPQControlledPathOn` ($0 \le p$, $0 \le q$). -/
theorem IsPQControlledPathOn.const_smul {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {X : ℝ → V}
    {Y : ℝ → F} {Y' : ℝ → V →L[ℝ] F} (h : IsPQControlledPathOn p q X Y Y' a b) (c : ℝ) :
    IsPQControlledPathOn p q X (c • Y) (c • Y') a b :=
  ⟨continuousOn_const.smul h.1, continuousOn_const.smul h.2.1, h.2.2.1.const_smul hp c,
    h.2.2.2.1.const_smul hp c, by rw [controlledRemainder_smul]; exact h.2.2.2.2.const_smul hq c⟩

end PQControlled

/-! ### Canonical Euclidean outer product and contraction -/

section EuclideanRough

/-- Canonical Euclidean outer-product continuous bilinear map
$u \otimes v \in \mathbb{R}^{d \times d} \cong \ell_2^2(\mathrm{Fin}\,d \times \mathrm{Fin}\,d)$
for $u, v \in \mathbb{R}^d$. -/
noncomputable def euclideanOuterProd (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d × Fin d) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ WithLp.toLp 2 (fun ij : Fin d × Fin d ↦ u ij.1 * v ij.2))
      (fun u₁ u₂ v ↦ by ext ⟨i, j⟩; simp [add_mul])
      (fun c u v ↦ by ext ⟨i, j⟩; simp [mul_assoc])
      (fun u v₁ v₂ ↦ by ext ⟨i, j⟩; simp [mul_add])
      (fun c u v ↦ by ext ⟨i, j⟩; simp [mul_left_comm]))
    1 fun u v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
        EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      have hsum :
          (∑ x : Fin d × Fin d,
              ((LinearMap.mk₂ ℝ
                  (fun u v ↦ WithLp.toLp 2 (fun ij : Fin d × Fin d ↦ u ij.1 * v ij.2))
                  (fun u₁ u₂ v ↦ by ext ⟨i, j⟩; simp [add_mul])
                  (fun c u v ↦ by ext ⟨i, j⟩; simp [mul_assoc])
                  (fun u v₁ v₂ ↦ by ext ⟨i, j⟩; simp [mul_add])
                  (fun c u v ↦ by ext ⟨i, j⟩; simp [mul_left_comm]) u v) x) ^ 2) =
            (∑ x : Fin d, u x ^ 2) * ∑ y : Fin d, v y ^ 2 := by
        simp only [LinearMap.mk₂_apply, WithLp.ofLp_toLp, mul_pow, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      exact le_of_eq hsum

/-- Definitional evaluation of `RoughPath.euclideanOuterProd`. -/
@[simp, grind =]
theorem euclideanOuterProd_apply (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    euclideanOuterProd d u v (i, j) = u i * v j := by
  simp [euclideanOuterProd]

private lemma norm_sum_outerProd_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] F)
    (A : EuclideanSpace ℝ (Fin d × Fin d)) :
    ‖∑ ij : Fin d × Fin d,
        A ij • Φ (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)‖ ≤
      (d : ℝ) * ‖Φ‖ * ‖A‖ := by
  have h1 : ∀ ij : Fin d × Fin d,
      ‖A ij • Φ (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)‖ ≤
        |A ij| * ‖Φ‖ := fun ij ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖Φ (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)‖
        ≤ ‖Φ (EuclideanSpace.single ij.1 1)‖ * ‖EuclideanSpace.single ij.2 (1 : ℝ)‖ :=
          (Φ _).le_opNorm _
      _ ≤ (‖Φ‖ * ‖EuclideanSpace.single ij.1 (1 : ℝ)‖) *
            ‖EuclideanSpace.single ij.2 (1 : ℝ)‖ :=
          mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖Φ‖ * 1 * 1 := by
          have he : ∀ k : Fin d, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by
            rw [EuclideanSpace.norm_eq]
            simp [PiLp.single_apply]
          rw [he ij.1, he ij.2]
      _ = ‖Φ‖ := by ring
  have hcs : ∑ ij : Fin d × Fin d, |A ij| ≤ (d : ℝ) * ‖A‖ := by
    have hsq := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d × Fin d)))
      (f := fun ij ↦ |A ij|)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsq
    have hsq' : (∑ ij : Fin d × Fin d, |A ij|) ^ 2 ≤ ((d : ℝ) * ‖A‖) ^ 2 := by
      calc (∑ ij : Fin d × Fin d, |A ij|) ^ 2
          ≤ (d * d : ℕ) * ∑ ij : Fin d × Fin d, |A ij| ^ 2 := hsq
        _ = (d : ℝ) ^ 2 * ∑ ij : Fin d × Fin d, A ij ^ 2 := by
            simp only [Nat.cast_mul, sq, abs_mul_abs_self]
        _ = ((d : ℝ) * ‖A‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg A))).mp hsq'
  calc ‖∑ ij : Fin d × Fin d,
        A ij • Φ (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)‖
      ≤ ∑ ij : Fin d × Fin d,
          ‖A ij • Φ (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ij : Fin d × Fin d, |A ij| * ‖Φ‖ := Finset.sum_le_sum fun ij _ ↦ h1 ij
    _ = (∑ ij : Fin d × Fin d, |A ij|) * ‖Φ‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ((d : ℝ) * ‖A‖) * ‖Φ‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    _ = (d : ℝ) * ‖Φ‖ * ‖A‖ := by ring

/-- Canonical Euclidean contraction sending $\Phi : \mathbb{R}^d \to_L \mathbb{R}^d \to_L F$ to
$A \mapsto \sum_{i, j} A_{i, j} \Phi(e_i)(e_j)$. -/
noncomputable def euclideanContraction (d : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ]
      (EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] F) :=
  let innerMap :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] F) →
        EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] F := fun Φ ↦
    LinearMap.mkContinuous
      { toFun := fun A ↦ ∑ ij : Fin d × Fin d,
          A ij • Φ (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)
        map_add' := fun A B ↦ by
          simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
            RingHom.id_apply] }
      ((d : ℝ) * ‖Φ‖) fun A ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk] using norm_sum_outerProd_le Φ A
  LinearMap.mkContinuous
    { toFun := innerMap
      map_add' := fun Φ Ψ ↦ by ext A; simp [innerMap, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c Φ ↦ by ext A; simp [innerMap, Finset.smul_sum, smul_comm c] }
    (d : ℝ) fun Φ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg Φ)) fun A ↦ ?_
      change ‖innerMap Φ A‖ ≤ (d : ℝ) * ‖Φ‖ * ‖A‖
      simp only [innerMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_sum_outerProd_le Φ A

/-- Exact contraction compatibility $\Lambda_d(\Phi)(u \otimes v) = \Phi(u)(v)$ for
`RoughPath.euclideanContraction` and `RoughPath.euclideanOuterProd`. -/
theorem euclideanContraction_euclideanOuterProd (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] F)
    (u v : EuclideanSpace ℝ (Fin d)) :
    euclideanContraction d F Φ (euclideanOuterProd d u v) = Φ u v := by
  have hu : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [euclideanContraction, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclideanOuterProd_apply, mul_comm]

end EuclideanRough

end RoughPath
