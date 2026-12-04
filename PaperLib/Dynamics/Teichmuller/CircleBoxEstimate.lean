module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Diagonal $\mathrm{SL}_2(\mathbb{R})$ Ellipses, Box Ratios, and Horocycle Shear Drift

For Teichmüller and homogeneous dynamics on spaces acted upon by $\mathrm{SL}_2(\mathbb{R})$, this
module develops three domain-general analytical and algebraic pillars:

1. **Arccosine scale inequality**: for $0 \le \eta_1 \le \eta_2 \le 2$ and
   $0 \le \varepsilon \le 1$, $\arccos(\varepsilon^2 \eta_1 - 1) -
   \arccos(\varepsilon^2 \eta_2 - 1) \le \varepsilon (\arccos(\eta_1 - 1) - \arccos(\eta_2 - 1))$,
   with strict inequality whenever $\eta_1 < \eta_2$ and $0 < \varepsilon < 1$.
2. **Diagonal $\mathrm{SL}_2(\mathbb{R})$ action on split inner product spaces and ellipse-in-box
   estimates**: for any real inner product space $E$, `Dynamics.sl2SplitAct` acts diagonally on
   $E \times E$, preserves $E \times \{0\}$ under the upper parabolic subgroup, preserves
   $\|v_1\|^2 + \|v_2\|^2$ under rotations, and satisfies the scale-$\varepsilon$ angular Lebesgue
   measure ratio bound for ellipses in `Dynamics.splitBoxOpen` and `Dynamics.splitBoxClosed` (with
   sharp strict positivity and a zero-measure witness to unguarded strictness), together with
   $2\pi$-periodic angle shift invariance.
3. **Lower-triangular $\times$ upper-horocycle factorization and horocycle drift Jacobian bounds**:
   exact matrix factorization $u_s M = L(M_{00} + s M_{10}, M_{10}) \, u_{\tau_M(s)}$ whenever
   $M_{00} + s M_{10} \ne 0$, derivative $\tau_M'(s) = (M_{00} + s M_{10})^{-2}$, and quantitative
   Lebesgue occupation and good-set bounds on $[0, S]$.

## Main declarations

- `Dynamics.arccos_mul_sq_sub_one_sub_le`, `Dynamics.arccos_mul_sq_sub_one_sub_lt`: non-strict and
  strict arccosine scale inequalities.
- `Dynamics.sl2SplitAct`, `Dynamics.sl2SplitLinearEquiv`, `Dynamics.instDistribMulActionSL2Split`:
  diagonal $\mathrm{SL}_2(\mathbb{R})$ action on $E \times E$ and continuous linear equivalence.
- `Dynamics.splitBoxOpen`, `Dynamics.splitBoxClosed`: open and closed norm boxes in $E \times E$.
- `Dynamics.measureReal_ellipse_in_splitBoxOpen_le`,
  `Dynamics.measureReal_ellipse_in_splitBoxClosed_le`,
  `Dynamics.measureReal_ellipse_in_splitBoxOpen_lt`,
  `Dynamics.exists_ellipse_splitBox_measureReal_eq_zero`: ellipse-in-box angular measure bounds,
  sharp strict bound, and zero-measure sharpness witness.
- `Dynamics.measureReal_Icc_two_pi_add_left_eq`, `Dynamics.measureReal_Icc_two_pi_sub_right_eq`,
  `Dynamics.measureReal_Icc_sl2Rotation_add_left_eq`,
  `Dynamics.measureReal_Icc_sl2Rotation_sub_right_eq`: $2\pi$-periodic angle shift invariance.
- `Dynamics.sl2LowerTriElem`, `Dynamics.horocycleDriftTime`,
  `Dynamics.sl2UpperHorocycle_mul_eq_sl2LowerTriElem_mul`, `Dynamics.hasDerivAt_horocycleDriftTime`,
  `Dynamics.measureReal_horocycleDriftTime_preimage_le`,
  `Dynamics.measureReal_horocycleDriftTime_good_set_ge`: lower-triangular $\times$ upper-horocycle
  factorization, drift derivative, and Lebesgue preimage/occupation estimates.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Real

namespace Dynamics

/-! ### 1. Arccosine scale inequality -/

section ArccosScaleInequality

private lemma hasDerivAt_arccos_scale_aux {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun y : ℝ ↦ Real.arccos (ε ^ 2 * y - 1) - ε * Real.arccos (y - 1))
      (ε / √(2 * x - x ^ 2) - ε ^ 2 / √(1 - (ε ^ 2 * x - 1) ^ 2)) x := by
  have hx0 : 0 < x := hx.1; have hx2 : x < 2 := hx.2
  have hεsq0 : 0 < ε ^ 2 := sq_pos_of_pos hε0; have hεsq1 : ε ^ 2 < 1 := by nlinarith
  have hd_in1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hd_in2 : HasDerivAt (fun y : ℝ ↦ ε ^ 2 * y - 1) (ε ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (ε ^ 2)).sub_const 1
  have hd1 := (Real.hasDerivAt_arccos (x := x - 1) (by linarith) (by linarith)).comp x hd_in1
  have hd2 := (Real.hasDerivAt_arccos (x := ε ^ 2 * x - 1) (by nlinarith) (by nlinarith)).comp x
    hd_in2
  rw [show 1 - (x - 1) ^ 2 = 2 * x - x ^ 2 by ring] at hd1
  change HasDerivAt ((Real.arccos ∘ fun y : ℝ ↦ ε ^ 2 * y - 1) -
    fun y : ℝ ↦ ε * (Real.arccos ∘ fun y : ℝ ↦ y - 1) y) _ x
  convert hd2.sub (hd1.const_mul ε) using 1; ring

private lemma strictMonoOn_arccos_scale_aux {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (fun y : ℝ ↦ Real.arccos (ε ^ 2 * y - 1) - ε * Real.arccos (y - 1))
      (Icc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 2) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1; have hx2 : x < 2 := hx.2; have hεsq1 : ε ^ 2 < 1 := by nlinarith
  have h1_pos : 0 < 2 * x - x ^ 2 := by nlinarith
  rw [(hasDerivAt_arccos_scale_aux hε0 hε1 hx).deriv, sub_pos,
    show 1 - (ε ^ 2 * x - 1) ^ 2 = ε ^ 2 * (2 * x - ε ^ 2 * x ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0.le, sq, mul_div_mul_left _ _ hε0.ne']
  exact div_lt_div_of_pos_left hε0 (Real.sqrt_pos.mpr h1_pos)
    (Real.sqrt_lt_sqrt h1_pos.le (by nlinarith [sq_pos_of_pos hx0]))

/-- **Strict arccosine scale inequality**: for $0 \le \eta_1 < \eta_2 \le 2$ and
$0 < \varepsilon < 1$, $\arccos(\varepsilon^2 \eta_1 - 1) - \arccos(\varepsilon^2 \eta_2 - 1) <
\varepsilon (\arccos(\eta_1 - 1) - \arccos(\eta_2 - 1))$. -/
theorem arccos_mul_sq_sub_one_sub_lt {η₁ η₂ ε : ℝ} (hη₁ : 0 ≤ η₁) (hη₁₂ : η₁ < η₂)
    (hη₂ : η₂ ≤ 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.arccos (ε ^ 2 * η₁ - 1) - Real.arccos (ε ^ 2 * η₂ - 1) <
      ε * (Real.arccos (η₁ - 1) - Real.arccos (η₂ - 1)) := by
  have hlt := strictMonoOn_arccos_scale_aux hε0 hε1 ⟨hη₁, hη₁₂.le.trans hη₂⟩
    ⟨hη₁.trans hη₁₂.le, hη₂⟩ hη₁₂
  dsimp only at hlt; linarith

/-- **Arccosine scale inequality**: for $0 \le \eta_1 \le \eta_2 \le 2$ and
$0 \le \varepsilon \le 1$, $\arccos(\varepsilon^2 \eta_1 - 1) - \arccos(\varepsilon^2 \eta_2 - 1)
\le \varepsilon (\arccos(\eta_1 - 1) - \arccos(\eta_2 - 1))$. -/
theorem arccos_mul_sq_sub_one_sub_le {η₁ η₂ ε : ℝ} (hη₁ : 0 ≤ η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₂ : η₂ ≤ 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.arccos (ε ^ 2 * η₁ - 1) - Real.arccos (ε ^ 2 * η₂ - 1) ≤
      ε * (Real.arccos (η₁ - 1) - Real.arccos (η₂ - 1)) := by
  rcases hη₁₂.eq_or_lt with rfl | hη_lt; · simp
  rcases hε0.eq_or_lt with rfl | hε0_lt; · simp
  rcases hε1.eq_or_lt with rfl | hε1_lt; · simp
  exact (arccos_mul_sq_sub_one_sub_lt hη₁ hη_lt hη₂ hε0_lt hε1_lt).le

end ArccosScaleInequality

/-! ### 2. Diagonal $\mathrm{SL}_2(\mathbb{R})$ action on split spaces and $2\pi$-periodic shifts -/

section SplitAction

section ModuleDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Diagonal linear action $g \cdot (v_1, v_2) = (g_{00} v_1 + g_{01} v_2, g_{10} v_1 + g_{11} v_2)$
of $g \in \mathrm{SL}_2(\mathbb{R})$ on a split real vector space $E \times E$. -/
def sl2SplitAct (g : SL(2, ℝ)) (v : E × E) : E × E :=
  (g.1 0 0 • v.1 + g.1 0 1 • v.2, g.1 1 0 • v.1 + g.1 1 1 • v.2)

/-- Definitional expansion of `Dynamics.sl2SplitAct`. -/
lemma sl2SplitAct_def (g : SL(2, ℝ)) (v : E × E) :
    sl2SplitAct g v = (g.1 0 0 • v.1 + g.1 0 1 • v.2, g.1 1 0 • v.1 + g.1 1 1 • v.2) := by
  rw [sl2SplitAct]

@[simp, grind =] lemma fst_sl2SplitAct (g : SL(2, ℝ)) (v : E × E) :
    (sl2SplitAct g v).1 = g.1 0 0 • v.1 + g.1 0 1 • v.2 := by rw [sl2SplitAct_def]

@[simp, grind =] lemma snd_sl2SplitAct (g : SL(2, ℝ)) (v : E × E) :
    (sl2SplitAct g v).2 = g.1 1 0 • v.1 + g.1 1 1 • v.2 := by rw [sl2SplitAct_def]

@[simp, grind =] lemma sl2SplitAct_one (v : E × E) : sl2SplitAct (1 : SL(2, ℝ)) v = v := by
  ext <;> simp

/-- Multiplicativity $(gh) \cdot v = g \cdot (h \cdot v)$ of `Dynamics.sl2SplitAct`. -/
theorem sl2SplitAct_mul (g h : SL(2, ℝ)) (v : E × E) :
    sl2SplitAct (g * h) v = sl2SplitAct g (sl2SplitAct h v) := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_add, smul_smul] <;> abel

@[simp, grind =] lemma sl2SplitAct_zero (g : SL(2, ℝ)) : sl2SplitAct g (0 : E × E) = 0 := by
  ext <;> simp

@[simp, grind =] lemma sl2SplitAct_add (g : SL(2, ℝ)) (u v : E × E) :
    sl2SplitAct g (u + v) = sl2SplitAct g u + sl2SplitAct g v := by ext <;> simp [smul_add] <;> abel

@[simp, grind =] lemma sl2SplitAct_neg (g : SL(2, ℝ)) (v : E × E) :
    sl2SplitAct g (-v) = -sl2SplitAct g v := by ext <;> simp [smul_neg] <;> abel

@[simp, grind =] lemma sl2SplitAct_sub (g : SL(2, ℝ)) (u v : E × E) :
    sl2SplitAct g (u - v) = sl2SplitAct g u - sl2SplitAct g v := by
  rw [sub_eq_add_neg, sl2SplitAct_add, sl2SplitAct_neg, sub_eq_add_neg]

@[simp, grind =] lemma sl2SplitAct_smul (g : SL(2, ℝ)) (c : ℝ) (v : E × E) :
    sl2SplitAct g (c • v) = c • sl2SplitAct g v := by ext <;> simp [smul_add, smul_comm _ c]

@[simp, grind =] lemma sl2SplitAct_inv_apply (g : SL(2, ℝ)) (v : E × E) :
    sl2SplitAct g⁻¹ (sl2SplitAct g v) = v := by
  rw [← sl2SplitAct_mul, inv_mul_cancel, sl2SplitAct_one]

@[simp, grind =] lemma sl2SplitAct_apply_inv (g : SL(2, ℝ)) (v : E × E) :
    sl2SplitAct g (sl2SplitAct g⁻¹ v) = v := by
  rw [← sl2SplitAct_mul, mul_inv_cancel, sl2SplitAct_one]

/-- Distributive multiplicative action of $\mathrm{SL}_2(\mathbb{R})$ on $E \times E$ via
`Dynamics.sl2SplitAct`. -/
scoped instance instDistribMulActionSL2Split : DistribMulAction SL(2, ℝ) (E × E) where
  smul := sl2SplitAct
  one_smul := sl2SplitAct_one
  mul_smul := sl2SplitAct_mul
  smul_zero := sl2SplitAct_zero
  smul_add := sl2SplitAct_add

/-- Commutativity of `Dynamics.sl2SplitAct` with real scalar multiplication on $E \times E$. -/
scoped instance instSMulCommClassSL2Split : SMulCommClass SL(2, ℝ) ℝ (E × E) where
  smul_comm := sl2SplitAct_smul

@[simp, grind =] lemma sl2SplitAct_sl2UpperHorocycle (s : ℝ) (v : E × E) :
    sl2SplitAct (sl2UpperHorocycle s) v = (v.1 + s • v.2, v.2) := by ext <;> simp

@[simp, grind =] lemma sl2SplitAct_sl2Geodesic (t : ℝ) (v : E × E) :
    sl2SplitAct (sl2Geodesic t) v = (Real.exp t • v.1, Real.exp (-t) • v.2) := by ext <;> simp

@[simp, grind =] lemma sl2SplitAct_sl2Rotation (θ : ℝ) (v : E × E) :
    sl2SplitAct (sl2Rotation θ) v =
      (Real.cos θ • v.1 - Real.sin θ • v.2, Real.sin θ • v.1 + Real.cos θ • v.2) := by
  ext <;> simp [sub_eq_add_neg, neg_smul]

/-- Upper-parabolic invariance of $E \times \{0\}$: any $b \in P$ maps $(x, 0)$ to
$(b_{00} x, 0)$. -/
theorem sl2SplitAct_eq_of_snd_eq_zero_of_mem_upperParabolicSubgroup {b : SL(2, ℝ)}
    (hb : b ∈ upperParabolicSubgroup) {v : E × E} (hv : v.2 = 0) :
    sl2SplitAct b v = (b.1 0 0 • v.1, 0) := by
  rcases v with ⟨x, y⟩; dsimp only at hv; subst hv
  ext <;> simp [(mem_upperParabolicSubgroup_iff.mp hb).1]

@[simp, grind =] lemma sl2SplitAct_upperParabolicSubgroup_zero (b : upperParabolicSubgroup)
    (x : E) : sl2SplitAct b.1 (x, (0 : E)) = (b.1.1 0 0 • x, 0) :=
  sl2SplitAct_eq_of_snd_eq_zero_of_mem_upperParabolicSubgroup b.2 rfl

end ModuleDefs

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous $\mathbb{R}$-linear equivalence on $E \times E$ induced by
$g \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2SplitLinearEquiv (g : SL(2, ℝ)) : (E × E) ≃L[ℝ] (E × E) where
  toFun := sl2SplitAct g
  invFun := sl2SplitAct g⁻¹
  map_add' := sl2SplitAct_add g
  map_smul' := sl2SplitAct_smul g
  left_inv := sl2SplitAct_inv_apply g
  right_inv := sl2SplitAct_apply_inv g
  continuous_toFun := ((continuous_fst.const_smul _).add (continuous_snd.const_smul _)).prodMk
    ((continuous_fst.const_smul _).add (continuous_snd.const_smul _))
  continuous_invFun := ((continuous_fst.const_smul _).add (continuous_snd.const_smul _)).prodMk
    ((continuous_fst.const_smul _).add (continuous_snd.const_smul _))

/-- Definitional expansion of `Dynamics.sl2SplitLinearEquiv`. -/
lemma sl2SplitLinearEquiv_def (g : SL(2, ℝ)) (v : E × E) :
    sl2SplitLinearEquiv g v = sl2SplitAct g v := by rw [sl2SplitLinearEquiv]; rfl

@[simp, grind =] lemma sl2SplitLinearEquiv_apply (g : SL(2, ℝ)) (v : E × E) :
    sl2SplitLinearEquiv g v = sl2SplitAct g v := sl2SplitLinearEquiv_def g v

lemma sl2SplitLinearEquiv_symm_apply (g : SL(2, ℝ)) (v : E × E) :
    (sl2SplitLinearEquiv g).symm v = sl2SplitAct g⁻¹ v := by rw [sl2SplitLinearEquiv]; rfl

@[simp, grind =] lemma sl2SplitLinearEquiv_symm (g : SL(2, ℝ)) :
    (sl2SplitLinearEquiv (E := E) g).symm = sl2SplitLinearEquiv g⁻¹ := by
  ext v <;> simp [sl2SplitLinearEquiv_symm_apply]

@[simp, grind =] lemma sl2SplitLinearEquiv_one :
    sl2SplitLinearEquiv (E := E) 1 = ContinuousLinearEquiv.refl ℝ (E × E) := by ext v <;> simp

lemma sl2SplitLinearEquiv_mul (g h : SL(2, ℝ)) :
    sl2SplitLinearEquiv (E := E) (g * h) =
      (sl2SplitLinearEquiv h).trans (sl2SplitLinearEquiv g) := by ext v <;> simp [sl2SplitAct_mul]

/-- Joint continuity of `(g, v) ↦ sl2SplitAct g v` on `SL(2, ℝ) × (E × E)`. -/
theorem continuous_sl2SplitAct :
    Continuous (fun p : SL(2, ℝ) × (E × E) ↦ sl2SplitAct p.1 p.2) := by
  have hentry (i j : Fin 2) : Continuous (fun p : SL(2, ℝ) × (E × E) ↦ p.1.1 i j) := by
    have hmat : Continuous (fun p : SL(2, ℝ) × (E × E) ↦ (p.1.1 : Fin 2 → Fin 2 → ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact (continuous_apply j).comp ((continuous_apply i).comp hmat)
  exact (((hentry 0 0).smul (continuous_fst.comp continuous_snd)).add
    ((hentry 0 1).smul (continuous_snd.comp continuous_snd))).prodMk
    (((hentry 1 0).smul (continuous_fst.comp continuous_snd)).add
      ((hentry 1 1).smul (continuous_snd.comp continuous_snd)))

end NormedDefs

section SplitBoxes

variable {E : Type*} [NormedAddCommGroup E]

/-- Open split norm box $\{v \in E \times E \mid \|v_1\| < T \wedge \|v_2\| < \delta\}$. -/
def splitBoxOpen (T δ : ℝ) : Set (E × E) := {v : E × E | ‖v.1‖ < T ∧ ‖v.2‖ < δ}

/-- Definitional expansion of `Dynamics.splitBoxOpen`. -/
lemma splitBoxOpen_def (T δ : ℝ) :
    splitBoxOpen (E := E) T δ = {v : E × E | ‖v.1‖ < T ∧ ‖v.2‖ < δ} := by rw [splitBoxOpen]

@[simp, grind =] lemma mem_splitBoxOpen_iff {T δ : ℝ} {v : E × E} :
    v ∈ splitBoxOpen T δ ↔ ‖v.1‖ < T ∧ ‖v.2‖ < δ := by rw [splitBoxOpen_def, mem_ofPred_eq]

/-- `Dynamics.splitBoxOpen T δ` is open in `E × E`. -/
theorem isOpen_splitBoxOpen (T δ : ℝ) : IsOpen (splitBoxOpen (E := E) T δ) := by
  rw [splitBoxOpen_def]
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- Closed split norm box $\{v \in E \times E \mid \|v_1\| \le T \wedge \|v_2\| \le \delta\}$. -/
def splitBoxClosed (T δ : ℝ) : Set (E × E) := {v : E × E | ‖v.1‖ ≤ T ∧ ‖v.2‖ ≤ δ}

/-- Definitional expansion of `Dynamics.splitBoxClosed`. -/
lemma splitBoxClosed_def (T δ : ℝ) :
    splitBoxClosed (E := E) T δ = {v : E × E | ‖v.1‖ ≤ T ∧ ‖v.2‖ ≤ δ} := by rw [splitBoxClosed]

@[simp, grind =] lemma mem_splitBoxClosed_iff {T δ : ℝ} {v : E × E} :
    v ∈ splitBoxClosed T δ ↔ ‖v.1‖ ≤ T ∧ ‖v.2‖ ≤ δ := by rw [splitBoxClosed_def, mem_ofPred_eq]

/-- `Dynamics.splitBoxClosed T δ` is closed in `E × E`. -/
theorem isClosed_splitBoxClosed (T δ : ℝ) : IsClosed (splitBoxClosed (E := E) T δ) := by
  rw [splitBoxClosed_def]
  exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)

end SplitBoxes

section InnerProductRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Planar rotations preserve the total squared norm $\|v_1\|^2 + \|v_2\|^2$ on $E \times E$. -/
theorem norm_sq_add_norm_sq_sl2SplitAct_sl2Rotation (θ : ℝ) (v : E × E) :
    ‖(sl2SplitAct (sl2Rotation θ) v).1‖ ^ 2 + ‖(sl2SplitAct (sl2Rotation θ) v).2‖ ^ 2 =
      ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  simp only [sl2SplitAct_sl2Rotation, norm_sub_sq_real, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
  linear_combination (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) * Real.cos_sq_add_sin_sq θ

end InnerProductRotation

section PeriodicShift

/-- Any $2\pi$-periodic measurable predicate on $[0, 2\pi]$ has invariant `volume.real` under
left translation $\alpha \mapsto \theta + \alpha$. -/
theorem measureReal_Icc_two_pi_add_left_eq {Q : ℝ → Prop} (hQ_meas : MeasurableSet {α : ℝ | Q α})
    (hQ_per : ∀ α : ℝ, Q (α + 2 * π) ↔ Q α) (θ : ℝ) :
    volume.real {α ∈ Icc 0 (2 * π) | Q (θ + α)} = volume.real {α ∈ Icc 0 (2 * π) | Q α} := by
  have h2pi : 0 < 2 * π := by positivity
  have hinv : ∀ g : AddSubgroup.zmultiples (2 * π),
      (fun x : ℝ ↦ (g : ℝ) + x) ⁻¹' {α : ℝ | Q α} = {α : ℝ | Q α} := by
    rintro ⟨_, k, rfl⟩; ext x; simp only [mem_preimage, mem_ofPred_eq]
    have hk : ∀ n : ℤ, ∀ α : ℝ, Q (α + n • (2 * π)) ↔ Q α := fun n ↦
      Int.induction_on n (fun α ↦ by simp)
        (fun m ih α ↦ by rw [add_zsmul, one_zsmul, ← add_assoc, hQ_per, ih])
        (fun m ih α ↦ by
          have hs := hQ_per (α + (-↑m - 1 : ℤ) • (2 * π))
          rw [show α + (-↑m - 1 : ℤ) • (2 * π) + 2 * π = α + (-↑m : ℤ) • (2 * π) by
            push_cast [zsmul_eq_mul]; ring] at hs
          exact hs.symm.trans (ih α))
    simpa [add_comm] using hk k x
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * π)) ℝ volume :=
    ⟨fun c s _ ↦ measure_preimage_add _ _ _⟩
  have hmeas_eq := (isAddFundamentalDomain_Ioc h2pi θ volume).measure_set_eq
    (isAddFundamentalDomain_Ioc h2pi 0 volume) hQ_meas hinv
  have hpre : (fun α : ℝ ↦ θ + α) ⁻¹' ({α : ℝ | Q α} ∩ Ioc θ (θ + 2 * π)) =
      Ioc 0 (2 * π) ∩ {α : ℝ | Q (θ + α)} := by
    ext α; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    exact ⟨fun ⟨hQ, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hQ⟩,
      fun ⟨⟨h1, h2⟩, hQ⟩ ↦ ⟨hQ, by linarith, by linarith⟩⟩
  have hae1 : (Icc 0 (2 * π) ∩ {α : ℝ | Q (θ + α)} : Set ℝ) =ᵐ[volume]
      Ioc 0 (2 * π) ∩ {α : ℝ | Q (θ + α)} :=
    EventuallyEqSet.inter Ioc_ae_eq_Icc.symm .rfl
  have hae2 : (Icc 0 (2 * π) ∩ {α : ℝ | Q α} : Set ℝ) =ᵐ[volume]
      ({α : ℝ | Q α} ∩ Ioc 0 (0 + 2 * π)) := by
    rw [zero_add, inter_comm {α : ℝ | Q α}]
    exact EventuallyEqSet.inter Ioc_ae_eq_Icc.symm .rfl
  change volume.real (Icc 0 (2 * π) ∩ {α : ℝ | Q (θ + α)}) =
    volume.real (Icc 0 (2 * π) ∩ {α : ℝ | Q α})
  simp only [Measure.real, measure_congr hae1, measure_congr hae2, ← hpre,
    measure_preimage_add, hmeas_eq]

/-- Any $2\pi$-periodic measurable predicate on $[0, 2\pi]$ has invariant `volume.real` under
right subtraction $\alpha \mapsto \alpha - \theta$. -/
theorem measureReal_Icc_two_pi_sub_right_eq {Q : ℝ → Prop} (hQ_meas : MeasurableSet {α : ℝ | Q α})
    (hQ_per : ∀ α : ℝ, Q (α + 2 * π) ↔ Q α) (θ : ℝ) :
    volume.real {α ∈ Icc 0 (2 * π) | Q (α - θ)} = volume.real {α ∈ Icc 0 (2 * π) | Q α} := by
  simpa [sub_eq_neg_add] using measureReal_Icc_two_pi_add_left_eq hQ_meas hQ_per (-θ)

/-- Planar rotations are $2\pi$-periodic: $r_{\alpha + 2\pi} = r_\alpha$. -/
@[simp, grind =] theorem sl2Rotation_add_two_pi (α : ℝ) :
    sl2Rotation (α + 2 * π) = sl2Rotation α := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Shifting the rotation angle by $\alpha \mapsto \theta + \alpha$ preserves `volume.real` on
$[0, 2\pi]$ for any measurable predicate factored through `sl2Rotation`. -/
theorem measureReal_Icc_sl2Rotation_add_left_eq {P : SL(2, ℝ) → Prop}
    (hP : MeasurableSet {α : ℝ | P (sl2Rotation α)}) (θ : ℝ) :
    volume.real {α ∈ Icc 0 (2 * π) | P (sl2Rotation (θ + α))} =
      volume.real {α ∈ Icc 0 (2 * π) | P (sl2Rotation α)} :=
  measureReal_Icc_two_pi_add_left_eq hP (fun α ↦ by rw [sl2Rotation_add_two_pi]) θ

/-- Shifting the rotation angle by $\alpha \mapsto \alpha - \theta$ preserves `volume.real` on
$[0, 2\pi]$ for any measurable predicate factored through `sl2Rotation`. -/
theorem measureReal_Icc_sl2Rotation_sub_right_eq {P : SL(2, ℝ) → Prop}
    (hP : MeasurableSet {α : ℝ | P (sl2Rotation α)}) (θ : ℝ) :
    volume.real {α ∈ Icc 0 (2 * π) | P (sl2Rotation (α - θ))} =
      volume.real {α ∈ Icc 0 (2 * π) | P (sl2Rotation α)} :=
  measureReal_Icc_two_pi_sub_right_eq hP (fun α ↦ by rw [sl2Rotation_add_two_pi]) θ

end PeriodicShift

section EllipseInBox

private lemma cos_two_mul_lt_iff_on_Icc_pi {α c : ℝ} (hα : α ∈ Icc 0 π)
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    Real.cos (2 * α) < c ↔ α ∈ Ioo (Real.arccos c / 2) (π - Real.arccos c / 2) := by
  have harc : Real.arccos c ∈ Icc 0 π := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  conv_lhs => rw [← Real.cos_arccos hc_lo hc_hi]
  rcases le_or_gt (2 * α) π with h2α | h2α
  · rw [Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith [hα.1], h2α⟩ harc, mem_Ioo]
    exact ⟨fun h ↦ ⟨by linarith, by linarith [harc.2]⟩, fun h ↦ by linarith⟩
  · rw [← Real.cos_two_pi_sub (2 * α),
      Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith [hα.2], by linarith⟩ harc, mem_Ioo]
    exact ⟨fun h ↦ ⟨by linarith [harc.2], by linarith⟩, fun h ↦ by linarith⟩

private lemma cos_two_mul_le_iff_on_Icc_pi {α c : ℝ} (hα : α ∈ Icc 0 π)
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    Real.cos (2 * α) ≤ c ↔ α ∈ Icc (Real.arccos c / 2) (π - Real.arccos c / 2) := by
  have harc : Real.arccos c ∈ Icc 0 π := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  conv_lhs => rw [← Real.cos_arccos hc_lo hc_hi]
  rcases le_or_gt (2 * α) π with h2α | h2α
  · rw [Real.strictAntiOn_cos.le_iff_ge ⟨by linarith [hα.1], h2α⟩ harc, mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith, by linarith [harc.2]⟩, fun h ↦ by linarith⟩
  · rw [← Real.cos_two_pi_sub (2 * α),
      Real.strictAntiOn_cos.le_iff_ge ⟨by linarith [hα.2], by linarith⟩ harc, mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [harc.2], by linarith⟩, fun h ↦ by linarith⟩

private lemma measureReal_two_pi_split_pi {Q : ℝ → Prop}
    (hQ_meas : MeasurableSet {α : ℝ | Q α}) (hQ_pi : ∀ α : ℝ, Q (α + π) ↔ Q α) :
    volume.real {α ∈ Icc 0 (2 * π) | Q α} = 2 * volume.real {α ∈ Icc 0 π | Q α} := by
  let S₁ : Set ℝ := {α ∈ Icc 0 π | Q α}; let S₂ : Set ℝ := {α ∈ Ioc π (2 * π) | Q α}
  have hpart : {α ∈ Icc 0 (2 * π) | Q α} = S₁ ∪ S₂ := by
    ext α; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨⟨h0, h2⟩, hQ⟩ ↦ (le_or_gt α π).elim (fun h1 ↦ Or.inl ⟨⟨h0, h1⟩, hQ⟩)
        (fun h1 ↦ Or.inr ⟨⟨h1, h2⟩, hQ⟩),
      fun h ↦ h.elim (fun ⟨⟨h0, h1⟩, hQ⟩ ↦ ⟨⟨h0, by linarith [Real.pi_pos]⟩, hQ⟩)
        (fun ⟨⟨h1, h2⟩, hQ⟩ ↦ ⟨⟨by linarith [Real.pi_pos], h2⟩, hQ⟩)⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.1.2 h2.1.1
  have hS₁_fin : volume S₁ ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h ↦ h.1) measure_Icc_lt_top.ne
  have hS₂_fin : volume S₂ ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h ↦ h.1) measure_Ioc_lt_top.ne
  rw [hpart, measureReal_union' hdisj (measurableSet_Icc.inter hQ_meas) hS₁_fin hS₂_fin]
  have hpre : (fun α : ℝ ↦ α + π) ⁻¹' S₂ = Ioc 0 π ∩ {α : ℝ | Q α} := by
    ext α; simp only [S₂, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioc, hQ_pi]
    exact ⟨fun ⟨⟨h1, h2⟩, hQ⟩ ↦ ⟨⟨by linarith, by linarith⟩, hQ⟩,
      fun ⟨⟨h1, h2⟩, hQ⟩ ↦ ⟨⟨by linarith, by linarith⟩, hQ⟩⟩
  have hae : (Icc 0 π ∩ {α : ℝ | Q α} : Set ℝ) =ᵐ[volume] Ioc 0 π ∩ {α : ℝ | Q α} :=
    EventuallyEqSet.inter Ioc_ae_eq_Icc.symm .rfl
  have hS₂_eq : volume.real S₂ = volume.real S₁ := by
    change volume.real S₂ = volume.real (Icc 0 π ∩ {α : ℝ | Q α})
    simp only [Measure.real]
    rw [← measure_preimage_add_right volume π S₂, hpre]
    exact congrArg ENNReal.toReal (measure_congr hae).symm
  rw [hS₂_eq]; ring

private lemma measureReal_Icc_cos_two_mul_sandwich {Q : ℝ → Prop} {c₁ c₂ : ℝ} (hc12 : c₁ ≤ c₂)
    (hmeas : MeasurableSet {α : ℝ | Q α}) (hpi : ∀ α : ℝ, Q (α + π) ↔ Q α)
    (hIoo : ∀ α, c₁ < Real.cos (2 * α) ∧ Real.cos (2 * α) < c₂ → Q α)
    (hIcc : ∀ α, Q α → c₁ ≤ Real.cos (2 * α) ∧ Real.cos (2 * α) ≤ c₂) :
    volume.real {α ∈ Icc 0 (2 * π) | Q α} =
      2 * (Real.arccos (max (-1) (min 1 c₁)) - Real.arccos (max (-1) (min 1 c₂))) := by
  set m₁ := max (-1) (min 1 c₁); set m₂ := max (-1) (min 1 c₂)
  have hm1_lo : -1 ≤ m₁ := le_max_left _ _
  have hm1_hi : m₁ ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hm2_lo : -1 ≤ m₂ := le_max_left _ _
  have hm2_hi : m₂ ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hm12 : m₁ ≤ m₂ := max_le_max le_rfl (min_le_min le_rfl hc12)
  rw [measureReal_two_pi_split_pi hmeas hpi]
  let a₁ : ℝ := Real.arccos m₂ / 2; let a₂ : ℝ := Real.arccos m₁ / 2
  have ha1_lo : 0 ≤ a₁ := div_nonneg (Real.arccos_nonneg _) zero_le_two
  have ha2_hi : a₂ ≤ π / 2 := by dsimp only [a₂]; linarith [Real.arccos_le_pi m₁]
  have ha12 : a₁ ≤ a₂ := by dsimp only [a₁, a₂]; gcongr
  have hsub1 : Ioo a₁ a₂ ∪ Ioo (π - a₂) (π - a₁) ⊆ {α ∈ Icc 0 π | Q α} := by
    intro α hor
    have hα : α ∈ Icc 0 π := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    refine ⟨hα, hIoo α ⟨?_, ?_⟩⟩
    · have hnot : α ∉ Icc a₂ (π - a₂) := by
        rw [mem_Icc, not_and_or]; rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl (not_le_of_gt h2)
        · exact Or.inr (not_le_of_gt h1)
      have hm1_lt := lt_of_not_ge (mt (cos_two_mul_le_iff_on_Icc_pi hα hm1_lo hm1_hi).mp hnot)
      rcases le_or_gt c₁ 1 with hc | hc
      · exact (show c₁ ≤ m₁ by dsimp only [m₁]; rw [min_eq_right hc]; exact le_max_right _ _
          ).trans_lt hm1_lt
      · exfalso; linarith [Real.cos_le_one (2 * α), show m₁ = 1 by
          dsimp only [m₁]; rw [min_eq_left hc.le, max_eq_right (by norm_num)]]
    · have hin : α ∈ Ioo a₁ (π - a₁) := by
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hm2_gt := (cos_two_mul_lt_iff_on_Icc_pi hα hm2_lo hm2_hi).mpr hin
      rcases le_or_gt (-1) (min 1 c₂) with hm | hm
      · exact hm2_gt.trans_le (by dsimp only [m₂]; rw [max_eq_right hm]; exact min_le_right _ _)
      · exfalso; linarith [Real.neg_one_le_cos (2 * α), show m₂ = -1 from max_eq_left hm.le]
  have hsub2 : {α ∈ Icc 0 π | Q α} ⊆ Icc a₁ a₂ ∪ Icc (π - a₂) (π - a₁) := by
    rintro α ⟨hα, hQ⟩; obtain ⟨hge, hle⟩ := hIcc α hQ
    have hm1_le : m₁ ≤ Real.cos (2 * α) :=
      max_le (Real.neg_one_le_cos _) (min_le_of_right_le hge)
    have hin := (cos_two_mul_le_iff_on_Icc_pi hα hm2_lo hm2_hi).mp
      (le_max_of_le_right (le_min (Real.cos_le_one _) hle))
    by_cases hmid : α ∈ Ioo a₂ (π - a₂)
    · exfalso; exact not_lt_of_ge hm1_le ((cos_two_mul_lt_iff_on_Icc_pi hα hm1_lo hm1_hi).mpr hmid)
    · rw [mem_Ioo, not_and_or] at hmid
      exact hmid.elim (fun hl ↦ Or.inl ⟨hin.1, le_of_not_gt hl⟩)
        (fun hr ↦ Or.inr ⟨le_of_not_gt hr, hin.2⟩)
  have hfin_hi : volume (Icc a₁ a₂ ∪ Icc (π - a₂) (π - a₁)) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)).ne
  have hlo : 2 * (a₂ - a₁) ≤ volume.real {α ∈ Icc 0 π | Q α} := by
    have hunion : volume.real (Ioo a₁ a₂ ∪ Ioo (π - a₂) (π - a₁)) = 2 * (a₂ - a₁) := by
      rw [measureReal_union' (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne,
        Real.volume_real_Ioo_of_le ha12, Real.volume_real_Ioo_of_le (by linarith)]; ring
    rw [← hunion]; exact measureReal_mono hsub1 (measure_ne_top_of_subset hsub2 hfin_hi)
  have hhi : volume.real {α ∈ Icc 0 π | Q α} ≤ 2 * (a₂ - a₁) :=
    (measureReal_mono hsub2 hfin_hi).trans ((measureReal_union_le _ _).trans_eq (by
      rw [Real.volume_real_Icc_of_le ha12, Real.volume_real_Icc_of_le (by linarith)]; ring))
  rw [le_antisymm hhi hlo]; dsimp only [a₁, a₂]; ring

/-- Principal-axis decomposition of the rotated norm-squares
`‖(sl2SplitAct (sl2Rotation θ) v).1‖ ^ 2` and `‖(sl2SplitAct (sl2Rotation θ) v).2‖ ^ 2`. -/
theorem exists_principal_angle_sl2SplitAct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E × E) :
    ∃ (A B φ : ℝ), 0 ≤ B ∧ B ≤ A ∧ ∀ θ : ℝ,
      ‖(sl2SplitAct (sl2Rotation θ) v).1‖ ^ 2 =
        (A + B) / 2 + (A - B) / 2 * Real.cos (2 * (θ + φ)) ∧
      ‖(sl2SplitAct (sl2Rotation θ) v).2‖ ^ 2 =
        (A + B) / 2 - (A - B) / 2 * Real.cos (2 * (θ + φ)) := by
  let p : ℝ := (‖v.1‖ ^ 2 - ‖v.2‖ ^ 2) / 2; let q : ℝ := ⟪v.1, v.2⟫_ℝ
  let z : ℂ := ⟨p, q⟩; let R : ℝ := ‖z‖; let S : ℝ := (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / 2
  have hR_sq : R ^ 2 = p ^ 2 + q ^ 2 := by
    dsimp only [R, z]; rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have hcs : q ^ 2 ≤ ‖v.1‖ ^ 2 * ‖v.2‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v.1 v.2) 2
    rwa [sq_abs, mul_pow] at hsq
  have hR_le_S : R ≤ S :=
    (pow_le_pow_iff_left₀ (norm_nonneg z) (by dsimp only [S]; positivity) two_ne_zero).mp
      (by rw [hR_sq]; dsimp only [p, S]; nlinarith [hcs])
  let ψ : ℝ := Complex.arg z
  have hp_eq : p = R * Real.cos ψ := (Complex.norm_mul_cos_arg z).symm
  have hq_eq : q = R * Real.sin ψ := (Complex.norm_mul_sin_arg z).symm
  refine ⟨S + R, S - R, ψ / 2, by linarith, by linarith [norm_nonneg z], fun θ ↦ ?_⟩
  rw [show (S + R + (S - R)) / 2 = S by ring, show (S + R - (S - R)) / 2 = R by ring,
    show 2 * (θ + ψ / 2) = 2 * θ + ψ by ring, Real.cos_add]
  have h1 : ‖(sl2SplitAct (sl2Rotation θ) v).1‖ ^ 2 =
      S + p * Real.cos (2 * θ) - q * Real.sin (2 * θ) := by
    simp only [sl2SplitAct_sl2Rotation, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
    dsimp only [S, p, q]
    linear_combination -p * Real.cos_two_mul' θ + q * Real.sin_two_mul θ +
      S * Real.cos_sq_add_sin_sq θ
  have h2_sum := norm_sq_add_norm_sq_sl2SplitAct_sl2Rotation θ v
  refine ⟨by rw [h1, hp_eq, hq_eq]; ring, ?_⟩
  have h2 : ‖(sl2SplitAct (sl2Rotation θ) v).2‖ ^ 2 = 2 * S -
      ‖(sl2SplitAct (sl2Rotation θ) v).1‖ ^ 2 := by dsimp only [S]; linarith [h2_sum]
  rw [h2, h1, hp_eq, hq_eq]; ring

private lemma ellipse_arccos_scale_one_side {A B u₁ u₂ ε : ℝ}
    (hB : 0 ≤ B) (hBA : B < A) (hu1 : 0 < u₁) (hu2 : 0 < u₂) (hu1A : u₁ ≤ A)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let c₁ := (A + B - 2 * u₂) / (A - B); let c₂ := (2 * u₁ - (A + B)) / (A - B)
    let c₁' := (A + B - 2 * (ε ^ 2 * u₂)) / (A - B)
    let c₂' := (2 * (ε ^ 2 * u₁) - (A + B)) / (A - B)
    let m₁ := max (-1) (min 1 c₁); let m₂ := max (-1) (min 1 c₂)
    let m₁' := max (-1) (min 1 c₁'); let m₂' := max (-1) (min 1 c₂')
    (c₁ ≤ c₂ → Real.arccos m₁' - Real.arccos m₂' ≤ ε * (Real.arccos m₁ - Real.arccos m₂)) ∧
      (m₁ < m₂ → Real.arccos m₁' - Real.arccos m₂' < ε * (Real.arccos m₁ - Real.arccos m₂)) := by
  dsimp only
  set c₁ := (A + B - 2 * u₂) / (A - B); set c₂ := (2 * u₁ - (A + B)) / (A - B)
  set c₁' := (A + B - 2 * (ε ^ 2 * u₂)) / (A - B)
  set c₂' := (2 * (ε ^ 2 * u₁) - (A + B)) / (A - B)
  set m₁ := max (-1) (min 1 c₁); set m₂ := max (-1) (min 1 c₂)
  set m₁' := max (-1) (min 1 c₁'); set m₂' := max (-1) (min 1 c₂')
  have hAB : 0 < A - B := sub_pos.mpr hBA; have hεsq1 : ε ^ 2 < 1 := by nlinarith
  have hc2_le1 : c₂ ≤ 1 := (div_le_one hAB).mpr (by linarith)
  have hc2'_lt_c2 : c₂' < c₂ := div_lt_div_of_pos_right (by nlinarith) hAB
  have hc1_lt_c1' : c₁ < c₁' := div_lt_div_of_pos_right (by nlinarith) hAB
  have step_main (hm12 : m₁ ≤ m₂) (hstrict : m₁' < m₂') :
      ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ η₁ < η₂ ∧ η₂ ≤ 2 ∧ m₁ = η₁ - 1 ∧ m₂ = η₂ - 1 ∧
        Real.arccos m₁' - Real.arccos m₂' ≤
          Real.arccos (ε ^ 2 * η₁ - 1) - Real.arccos (ε ^ 2 * η₂ - 1) := by
    have hm1'_lt1 : m₁' < 1 := lt_of_lt_of_le hstrict (max_le (by norm_num) (min_le_left _ _))
    have hm2'_gtm1 : -1 < m₂' := lt_of_le_of_lt (le_max_left _ _) hstrict
    have hc1'_lt1 : c₁' < 1 := by
      by_contra hge; push Not at hge
      have : m₁' = 1 := by dsimp only [m₁']; rw [min_eq_left hge, max_eq_right (by norm_num)]
      linarith
    have hc2'_gtm1 : -1 < c₂' := by
      by_contra hle; push Not at hle
      have : m₂' = -1 := by
        dsimp only [m₂']; rw [min_eq_right (hc2'_lt_c2.le.trans hc2_le1), max_eq_left hle]
      linarith
    have hc1_lt1 : c₁ < 1 := hc1_lt_c1'.trans hc1'_lt1
    have hc2_gtm1 : -1 < c₂ := hc2'_gtm1.trans hc2'_lt_c2
    have hm1_eq : m₁ = max (-1) c₁ := by dsimp only [m₁]; rw [min_eq_right hc1_lt1.le]
    have hm1'_eq : m₁' = max (-1) c₁' := by dsimp only [m₁']; rw [min_eq_right hc1'_lt1.le]
    have hm2_eq : m₂ = c₂ := by dsimp only [m₂]; rw [min_eq_right hc2_le1, max_eq_right hc2_gtm1.le]
    have hm2'_eq : m₂' = c₂' := by
      dsimp only [m₂']; rw [min_eq_right (hc2'_lt_c2.le.trans hc2_le1), max_eq_right hc2'_gtm1.le]
    have hc1_lt_c2 : c₁ < c₂ := by
      have hle : c₁' ≤ m₁' := by rw [hm1'_eq]; exact le_max_right _ _
      linarith
    have hm1_lt_m2 : m₁ < m₂ := by rw [hm1_eq, hm2_eq]; exact max_lt hc2_gtm1 hc1_lt_c2
    let η₁ := m₁ + 1; let η₂ := m₂ + 1
    have hlo_cmp : ε ^ 2 * η₁ - 1 ≤ m₁' := by
      rw [hm1'_eq]; dsimp only [η₁]; rw [hm1_eq]
      rcases le_total (-1) c₁ with hc1_ge | hc1_le
      · rw [max_eq_right hc1_ge]; refine le_trans ?_ (le_max_right _ _); dsimp only [c₁, c₁']
        have hdiff : (A + B - 2 * (ε ^ 2 * u₂)) / (A - B) -
            (ε ^ 2 * ((A + B - 2 * u₂) / (A - B) + 1) - 1) =
            2 * A * (1 - ε ^ 2) / (A - B) := by field_simp [hAB.ne']; ring
        linarith [div_nonneg (show 0 ≤ 2 * A * (1 - ε ^ 2) by nlinarith) hAB.le]
      · rw [max_eq_left hc1_le]; ring_nf; exact le_max_left _ _
    have hhi_cmp : m₂' ≤ ε ^ 2 * η₂ - 1 := by
      rw [hm2'_eq]; dsimp only [η₂]; rw [hm2_eq]; dsimp only [c₂, c₂']
      have hdiff : (ε ^ 2 * ((2 * u₁ - (A + B)) / (A - B) + 1) - 1) -
          (2 * (ε ^ 2 * u₁) - (A + B)) / (A - B) =
          2 * B * (1 - ε ^ 2) / (A - B) := by field_simp [hAB.ne']; ring
      linarith [div_nonneg (show 0 ≤ 2 * B * (1 - ε ^ 2) by nlinarith) hAB.le]
    refine ⟨η₁, η₂, by dsimp only [η₁]; linarith [le_max_left (-1) (min 1 c₁)],
      by dsimp only [η₁, η₂]; linarith, by dsimp only [η₂]; linarith [hm2_eq, hc2_le1],
      by ring, by ring, ?_⟩
    linarith [Real.arccos_le_arccos hlo_cmp, Real.arccos_le_arccos hhi_cmp]
  refine ⟨fun hc12 ↦ ?_, fun hm12_lt ↦ ?_⟩
  · have hm12 : m₁ ≤ m₂ := max_le_max le_rfl (min_le_min le_rfl hc12)
    by_cases htriv : m₂' ≤ m₁'
    · exact (sub_nonpos.mpr (Real.arccos_le_arccos htriv)).trans
        (mul_nonneg hε0.le (sub_nonneg.mpr (Real.arccos_le_arccos hm12)))
    · obtain ⟨η₁, η₂, h1, h12, h2, hm1e, hm2e, hcmp⟩ := step_main hm12 (lt_of_not_ge htriv)
      rw [hm1e, hm2e]; exact hcmp.trans (arccos_mul_sq_sub_one_sub_le h1 h12.le h2 hε0.le hε1.le)
  · by_cases htriv : m₂' ≤ m₁'
    · exact (sub_nonpos.mpr (Real.arccos_le_arccos htriv)).trans_lt
        (mul_pos hε0 (sub_pos.mpr (Real.arccos_lt_arccos (le_max_left _ _) hm12_lt
          (max_le (by norm_num) (min_le_left _ _)))))
    · obtain ⟨η₁, η₂, h1, h12, h2, hm1e, hm2e, hcmp⟩ := step_main hm12_lt.le (lt_of_not_ge htriv)
      rw [hm1e, hm2e]; exact hcmp.trans_lt (arccos_mul_sq_sub_one_sub_lt h1 h12 h2 hε0 hε1)

private lemma clamp_neg_eq (x : ℝ) : -max (-1) (min 1 x) = max (-1) (min 1 (-x)) := by
  rcases lt_trichotomy x (-1) with hx | rfl | hx
  · rw [min_eq_right (by linarith), max_eq_left hx.le, min_eq_left (by linarith),
      max_eq_right (by norm_num)]; norm_num
  · norm_num
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx.le, min_eq_right (by linarith),
        max_eq_right (by linarith)]
    · rw [min_eq_left hx1.le, max_eq_right (by norm_num), min_eq_right (by linarith),
        max_eq_left (by linarith)]

private lemma ellipse_arccos_scale_bound {A B u₁ u₂ ε : ℝ}
    (hB : 0 ≤ B) (hBA : B < A) (hu1 : 0 < u₁) (hu2 : 0 < u₂) (hA_hi : u₁ ≤ A ∨ u₂ ≤ A)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let c₁ := (A + B - 2 * u₂) / (A - B); let c₂ := (2 * u₁ - (A + B)) / (A - B)
    let c₁' := (A + B - 2 * (ε ^ 2 * u₂)) / (A - B)
    let c₂' := (2 * (ε ^ 2 * u₁) - (A + B)) / (A - B)
    let m₁ := max (-1) (min 1 c₁); let m₂ := max (-1) (min 1 c₂)
    let m₁' := max (-1) (min 1 c₁'); let m₂' := max (-1) (min 1 c₂')
    (c₁ ≤ c₂ → Real.arccos m₁' - Real.arccos m₂' ≤ ε * (Real.arccos m₁ - Real.arccos m₂)) ∧
      (m₁ < m₂ → Real.arccos m₁' - Real.arccos m₂' < ε * (Real.arccos m₁ - Real.arccos m₂)) := by
  rcases hA_hi with hu1A | hu2A
  · exact ellipse_arccos_scale_one_side hB hBA hu1 hu2 hu1A hε0 hε1
  · dsimp only
    have hsym := ellipse_arccos_scale_one_side hB hBA hu2 hu1 hu2A hε0 hε1; dsimp only at hsym
    set c₁ := (A + B - 2 * u₂) / (A - B); set c₂ := (2 * u₁ - (A + B)) / (A - B)
    set c₁' := (A + B - 2 * (ε ^ 2 * u₂)) / (A - B)
    set c₂' := (2 * (ε ^ 2 * u₁) - (A + B)) / (A - B)
    rw [show (A + B - 2 * u₁) / (A - B) = -c₂ by dsimp only [c₂]; ring,
      show (2 * u₂ - (A + B)) / (A - B) = -c₁ by dsimp only [c₁]; ring,
      show (A + B - 2 * (ε ^ 2 * u₁)) / (A - B) = -c₂' by dsimp only [c₂']; ring,
      show (2 * (ε ^ 2 * u₂) - (A + B)) / (A - B) = -c₁' by dsimp only [c₁']; ring] at hsym
    have harc_diff (x y : ℝ) :
        Real.arccos (max (-1) (min 1 (-y))) - Real.arccos (max (-1) (min 1 (-x))) =
          Real.arccos (max (-1) (min 1 x)) - Real.arccos (max (-1) (min 1 y)) := by
      rw [← clamp_neg_eq x, ← clamp_neg_eq y, Real.arccos_neg, Real.arccos_neg]; ring
    rw [harc_diff c₁' c₂', harc_diff c₁ c₂] at hsym
    refine ⟨fun hc12 ↦ hsym.1 (neg_le_neg hc12), fun hm12 ↦ hsym.2 ?_⟩
    rw [← clamp_neg_eq c₂, ← clamp_neg_eq c₁]; exact neg_lt_neg hm12

private lemma cos_two_mul_add_two_pi (α : ℝ) :
    Real.cos (2 * (α + 2 * π)) = Real.cos (2 * α) := by
  rw [show 2 * (α + 2 * π) = 2 * α + (2 : ℕ) * (2 * π) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi]

private lemma splitBoxOpen_geodesic_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (t : ℝ) (w : E × E) :
    sl2SplitAct (sl2Geodesic t) w ∈ splitBoxOpen T δ ↔
      ‖w.1‖ ^ 2 < (Real.exp (-t) * T) ^ 2 ∧ ‖w.2‖ ^ 2 < (Real.exp t * δ) ^ 2 := by
  rw [mem_splitBoxOpen_iff, sl2SplitAct_sl2Geodesic]; dsimp only
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.norm_of_nonneg (Real.exp_pos (-t)).le,
    show (Real.exp t * ‖w.1‖ < T) ↔ ‖w.1‖ < Real.exp (-t) * T by
      rw [Real.exp_neg, ← div_eq_inv_mul, lt_div_iff₀' (Real.exp_pos t)],
    show (Real.exp (-t) * ‖w.2‖ < δ) ↔ ‖w.2‖ < Real.exp t * δ by
      rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos t), mul_comm],
    sq_lt_sq, sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
    abs_of_pos (mul_pos (Real.exp_pos _) hT), abs_of_pos (mul_pos (Real.exp_pos _) hδ)]

private lemma splitBoxClosed_geodesic_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (t : ℝ) (w : E × E) :
    sl2SplitAct (sl2Geodesic t) w ∈ splitBoxClosed T δ ↔
      ‖w.1‖ ^ 2 ≤ (Real.exp (-t) * T) ^ 2 ∧ ‖w.2‖ ^ 2 ≤ (Real.exp t * δ) ^ 2 := by
  rw [mem_splitBoxClosed_iff, sl2SplitAct_sl2Geodesic]; dsimp only
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.norm_of_nonneg (Real.exp_pos (-t)).le,
    show (Real.exp t * ‖w.1‖ ≤ T) ↔ ‖w.1‖ ≤ Real.exp (-t) * T by
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos t)],
    show (Real.exp (-t) * ‖w.2‖ ≤ δ) ↔ ‖w.2‖ ≤ Real.exp t * δ by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t), mul_comm],
    sq_le_sq, sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
    abs_of_pos (mul_pos (Real.exp_pos _) hT), abs_of_pos (mul_pos (Real.exp_pos _) hδ)]

private lemma measureReal_ellipse_rel_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Box : ℝ → ℝ → Set (E × E)} {Rel : ℝ → ℝ → Prop} (v : E × E) {T δ ε : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ)
    (hgeod : ∀ {T' δ' : ℝ}, 0 < T' → 0 < δ' → ∀ w : E × E,
      sl2SplitAct (sl2Geodesic t) w ∈ Box T' δ' ↔
        Rel (‖w.1‖ ^ 2) ((Real.exp (-t) * T') ^ 2) ∧ Rel (‖w.2‖ ^ 2) ((Real.exp t * δ') ^ 2))
    (hrel_meas : ∀ c₁ c₂ : ℝ, MeasurableSet {α : ℝ | Rel c₁ (Real.cos (2 * α)) ∧
      Rel (Real.cos (2 * α)) c₂})
    (hrel_Ioo : ∀ {a x b : ℝ}, a < x ∧ x < b → Rel a x ∧ Rel x b)
    (hrel_Icc : ∀ {a x b : ℝ}, Rel a x ∧ Rel x b → a ≤ x ∧ x ≤ b)
    (hrel_div : ∀ {a b d x : ℝ}, 0 < b →
      (Rel ((a + b * x) / 2) d ↔ Rel x ((2 * d - a) / b)) ∧
        (Rel ((a - b * x) / 2) d ↔ Rel ((a - 2 * d) / b) x))
    (hnot : ¬ ∀ θ ∈ Icc 0 (2 * π), sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ Box T δ) :
    volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ Box (ε * T) (ε * δ)} ≤
      ε * volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ Box T δ} := by
  obtain ⟨A, B, φ, hB, hBA_le, hprin⟩ := exists_principal_angle_sl2SplitAct v
  let u₁ : ℝ := (Real.exp (-t) * T) ^ 2; let u₂ : ℝ := (Real.exp t * δ) ^ 2
  have hu1 : 0 < u₁ := sq_pos_of_pos (mul_pos (Real.exp_pos _) hT)
  have hu2 : 0 < u₂ := sq_pos_of_pos (mul_pos (Real.exp_pos _) hδ)
  have hmem_iff (s : ℝ) (hs : 0 < s) (θ : ℝ) :
      sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ Box (s * T) (s * δ) ↔
        Rel ((A + B) / 2 + (A - B) / 2 * Real.cos (2 * (θ + φ))) (s ^ 2 * u₁) ∧
          Rel ((A + B) / 2 - (A - B) / 2 * Real.cos (2 * (θ + φ))) (s ^ 2 * u₂) := by
    rw [sl2SplitAct_mul, hgeod (mul_pos hs hT) (mul_pos hs hδ), (hprin θ).1, (hprin θ).2]
    dsimp only [u₁, u₂]; ring_nf
  rcases hBA_le.eq_or_lt with rfl | hBA
  · push Not at hnot; obtain ⟨θ₀, _, hnot0⟩ := hnot
    rw [show T = 1 * T by ring, show δ = 1 * δ by ring, hmem_iff 1 one_pos] at hnot0
    simp only [sub_self, zero_div, zero_mul, add_zero, sub_zero, one_pow, one_mul,
      add_self_div_two] at hnot0
    have hemp : {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ Box (ε * T) (ε * δ)} = ∅ := by
      ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ hmem; rw [hmem_iff ε hε0] at hmem
      simp only [sub_self, zero_div, zero_mul, add_zero, sub_zero, add_self_div_two] at hmem
      have hεsq1 : ε ^ 2 < 1 := by nlinarith
      have hle1 : B ≤ ε ^ 2 * u₁ := (hrel_Icc ⟨hmem.1,
        (hrel_Ioo (a := 0) (b := ε ^ 2 * u₁ + 1) ⟨by positivity, by linarith⟩).2⟩).1
      have hle2 : B ≤ ε ^ 2 * u₂ := (hrel_Icc ⟨hmem.2,
        (hrel_Ioo (a := 0) (b := ε ^ 2 * u₂ + 1) ⟨by positivity, by linarith⟩).2⟩).1
      have hilt : B < u₁ ∧ B < u₂ := ⟨by nlinarith, by nlinarith⟩
      exact hnot0 ⟨(hrel_Ioo (b := u₁ + 1) ⟨hilt.1, by linarith⟩).1,
        (hrel_Ioo (b := u₂ + 1) ⟨hilt.2, by linarith⟩).1⟩
    rw [hemp, measureReal_empty]; exact mul_nonneg hε0.le measureReal_nonneg
  · have hAB : 0 < A - B := sub_pos.mpr hBA
    have hA_hi : u₁ ≤ A ∨ u₂ ≤ A := by
      by_contra hboth; push Not at hboth; apply hnot; intro θ _
      rw [show T = 1 * T by ring, show δ = 1 * δ by ring, hmem_iff 1 one_pos, one_pow, one_mul,
        one_mul]
      have h1 : (A + B) / 2 + (A - B) / 2 * Real.cos (2 * (θ + φ)) < u₁ := by
        nlinarith [Real.cos_le_one (2 * (θ + φ))]
      have h2 : (A + B) / 2 - (A - B) / 2 * Real.cos (2 * (θ + φ)) < u₂ := by
        nlinarith [Real.neg_one_le_cos (2 * (θ + φ))]
      exact ⟨(hrel_Ioo (b := u₁ + 1) ⟨h1, by linarith⟩).1,
        (hrel_Ioo (b := u₂ + 1) ⟨h2, by linarith⟩).1⟩
    have hcos_vol (s : ℝ) (hs : 0 < s) :
        volume.real {θ ∈ Icc 0 (2 * π) |
          sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ Box (s * T) (s * δ)} =
        volume.real {α ∈ Icc 0 (2 * π) |
          Rel ((A + B - 2 * (s ^ 2 * u₂)) / (A - B)) (Real.cos (2 * α)) ∧
            Rel (Real.cos (2 * α)) ((2 * (s ^ 2 * u₁) - (A + B)) / (A - B))} := by
      have heq : {θ ∈ Icc 0 (2 * π) |
          sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ Box (s * T) (s * δ)} =
        {θ ∈ Icc 0 (2 * π) |
          Rel ((A + B - 2 * (s ^ 2 * u₂)) / (A - B)) (Real.cos (2 * (φ + θ))) ∧
            Rel (Real.cos (2 * (φ + θ))) ((2 * (s ^ 2 * u₁) - (A + B)) / (A - B))} := by
        ext θ; simp only [mem_ofPred_eq, and_congr_right_iff]; intro _
        rw [hmem_iff s hs θ, add_comm θ φ,
          show (A + B) / 2 + (A - B) / 2 * Real.cos (2 * (φ + θ)) =
            (A + B + (A - B) * Real.cos (2 * (φ + θ))) / 2 by ring,
          show (A + B) / 2 - (A - B) / 2 * Real.cos (2 * (φ + θ)) =
            (A + B - (A - B) * Real.cos (2 * (φ + θ))) / 2 by ring,
          (hrel_div (a := A + B) (b := A - B) (d := s ^ 2 * u₁) (x := Real.cos (2 * (φ + θ)))
            hAB).1,
          (hrel_div (a := A + B) (b := A - B) (d := s ^ 2 * u₂) (x := Real.cos (2 * (φ + θ)))
            hAB).2, and_comm]
      rw [heq]; exact measureReal_Icc_two_pi_add_left_eq
        (Q := fun α ↦ Rel ((A + B - 2 * (s ^ 2 * u₂)) / (A - B)) (Real.cos (2 * α)) ∧
          Rel (Real.cos (2 * α)) ((2 * (s ^ 2 * u₁) - (A + B)) / (A - B)))
        (hrel_meas _ _) (fun α ↦ by rw [cos_two_mul_add_two_pi]) φ
    let c₁ := (A + B - 2 * u₂) / (A - B); let c₂ := (2 * u₁ - (A + B)) / (A - B)
    let c₁' := (A + B - 2 * (ε ^ 2 * u₂)) / (A - B)
    let c₂' := (2 * (ε ^ 2 * u₁) - (A + B)) / (A - B)
    have hR := hcos_vol 1 one_pos; simp only [one_mul, one_pow] at hR
    rw [hcos_vol ε hε0, hR]
    by_cases hc12' : c₁' ≤ c₂'; swap
    · push Not at hc12'
      have hemp : {α ∈ Icc 0 (2 * π) | Rel c₁' (Real.cos (2 * α)) ∧
          Rel (Real.cos (2 * α)) c₂'} = ∅ := by
        ext α; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, h⟩; have hle := hrel_Icc h; linarith
      change volume.real {α ∈ Icc 0 (2 * π) | Rel c₁' (Real.cos (2 * α)) ∧
        Rel (Real.cos (2 * α)) c₂'} ≤ _
      rw [hemp, measureReal_empty]; exact mul_nonneg hε0.le measureReal_nonneg
    have hεsq1 : ε ^ 2 < 1 := by nlinarith
    have hc12 : c₁ ≤ c₂ := by
      linarith [div_lt_div_of_pos_right (show A + B - 2 * u₂ < A + B - 2 * (ε ^ 2 * u₂) by
          nlinarith) hAB,
        div_lt_div_of_pos_right (show 2 * (ε ^ 2 * u₁) - (A + B) < 2 * u₁ - (A + B) by
          nlinarith) hAB]
    have hsand (x₁ x₂ : ℝ) (hx12 : x₁ ≤ x₂) :
        volume.real {α ∈ Icc 0 (2 * π) | Rel x₁ (Real.cos (2 * α)) ∧
          Rel (Real.cos (2 * α)) x₂} =
          2 * (Real.arccos (max (-1) (min 1 x₁)) - Real.arccos (max (-1) (min 1 x₂))) :=
      measureReal_Icc_cos_two_mul_sandwich hx12 (hrel_meas x₁ x₂)
        (fun α ↦ by rw [show 2 * (α + π) = 2 * α + 2 * π by ring, Real.cos_add_two_pi])
        (fun _ ↦ hrel_Ioo) (fun _ ↦ hrel_Icc)
    change volume.real {α ∈ Icc 0 (2 * π) | Rel c₁' (Real.cos (2 * α)) ∧
      Rel (Real.cos (2 * α)) c₂'} ≤ ε * volume.real {α ∈ Icc 0 (2 * π) |
      Rel c₁ (Real.cos (2 * α)) ∧ Rel (Real.cos (2 * α)) c₂}
    rw [hsand c₁' c₂' hc12', hsand c₁ c₂ hc12]
    linarith [(ellipse_arccos_scale_bound hB hBA hu1 hu2 hA_hi hε0 hε1).1 hc12]

/-- **Unconditional non-strict ellipse-in-box bound (open box)**: for any inner product space $E$,
$v \in E \times E$, $T > 0$, $\delta > 0$, $0 < \varepsilon < 1$, and $t \in \mathbb{R}$, if the
ellipse $\theta \mapsto a_t r_\theta v$ is not contained in `splitBoxOpen T δ`, then the Lebesgue
measure of angles in $[0, 2\pi]$ landing in the $\varepsilon$-scaled open box is at most
$\varepsilon$ times that landing in `splitBoxOpen T δ`. -/
theorem measureReal_ellipse_in_splitBoxOpen_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E × E) {T δ ε : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ)
    (hnot : ¬ ∀ θ ∈ Icc 0 (2 * π),
      sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen T δ) :
    volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen (ε * T) (ε * δ)} ≤
      ε * volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen T δ} :=
  measureReal_ellipse_rel_le (Box := splitBoxOpen) (Rel := (· < ·)) v hT hδ hε0 hε1 t
    (fun hT' hδ' w ↦ splitBoxOpen_geodesic_iff hT' hδ' t w) (fun _ _ ↦ by measurability)
    id (fun h ↦ ⟨h.1.le, h.2.le⟩)
    (fun {a b d x} hb ↦ ⟨by rw [lt_div_iff₀ hb]; constructor <;> intro h <;> linarith,
      by rw [div_lt_iff₀ hb]; constructor <;> intro h <;> linarith⟩) hnot

/-- **Unconditional non-strict ellipse-in-box bound (closed box)**: for any inner product space
$E$, $v \in E \times E$, $T > 0$, $\delta > 0$, $0 < \varepsilon < 1$, and $t \in \mathbb{R}$, if
the ellipse $\theta \mapsto a_t r_\theta v$ is not contained in `splitBoxClosed T δ`, then the
Lebesgue measure of angles in $[0, 2\pi]$ landing in the $\varepsilon$-scaled closed box is at most
$\varepsilon$ times that landing in `splitBoxClosed T δ`. -/
theorem measureReal_ellipse_in_splitBoxClosed_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E × E) {T δ ε : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ)
    (hnot : ¬ ∀ θ ∈ Icc 0 (2 * π),
      sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxClosed T δ) :
    volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxClosed (ε * T) (ε * δ)} ≤
      ε * volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxClosed T δ} :=
  measureReal_ellipse_rel_le (Box := splitBoxClosed) (Rel := (· ≤ ·)) v hT hδ hε0 hε1 t
    (fun hT' hδ' w ↦ splitBoxClosed_geodesic_iff hT' hδ' t w) (fun _ _ ↦ by measurability)
    (fun h ↦ ⟨h.1.le, h.2.le⟩) id
    (fun {a b d x} hb ↦ ⟨by rw [le_div_iff₀ hb]; constructor <;> intro h <;> linarith,
      by rw [div_le_iff₀ hb]; constructor <;> intro h <;> linarith⟩) hnot

/-- **Sharp strict ellipse-in-box bound**: if the ellipse $\theta \mapsto a_t r_\theta v$ is not
contained in `splitBoxOpen T δ` yet enters `splitBoxOpen T δ` at some $\theta_0 \in [0, 2\pi]$,
then the unscaled angular set has strictly positive Lebesgue measure AND the $\varepsilon$-scaled
angular set has strictly smaller measure than $\varepsilon$ times the unscaled measure. -/
theorem measureReal_ellipse_in_splitBoxOpen_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E × E) {T δ ε : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ)
    (hnot : ¬ ∀ θ ∈ Icc 0 (2 * π),
      sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen T δ)
    (hex : ∃ θ₀ ∈ Icc 0 (2 * π),
      sl2SplitAct (sl2Geodesic t * sl2Rotation θ₀) v ∈ splitBoxOpen T δ) :
    0 < volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen T δ} ∧
      volume.real {θ ∈ Icc 0 (2 * π) |
          sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen (ε * T) (ε * δ)} <
        ε * volume.real {θ ∈ Icc 0 (2 * π) |
          sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen T δ} := by
  obtain ⟨A, B, φ, hB, hBA_le, hprin⟩ := exists_principal_angle_sl2SplitAct v
  let u₁ : ℝ := (Real.exp (-t) * T) ^ 2; let u₂ : ℝ := (Real.exp t * δ) ^ 2
  have hu1 : 0 < u₁ := sq_pos_of_pos (mul_pos (Real.exp_pos _) hT)
  have hu2 : 0 < u₂ := sq_pos_of_pos (mul_pos (Real.exp_pos _) hδ)
  have hmem_iff (s : ℝ) (hs : 0 < s) (θ : ℝ) :
      sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen (s * T) (s * δ) ↔
        (A + B) / 2 + (A - B) / 2 * Real.cos (2 * (θ + φ)) < s ^ 2 * u₁ ∧
          (A + B) / 2 - (A - B) / 2 * Real.cos (2 * (θ + φ)) < s ^ 2 * u₂ := by
    rw [sl2SplitAct_mul, splitBoxOpen_geodesic_iff (mul_pos hs hT) (mul_pos hs hδ),
      (hprin θ).1, (hprin θ).2]; dsimp only [u₁, u₂]; ring_nf
  rcases hBA_le.eq_or_lt with rfl | hBA
  · exfalso; obtain ⟨θ₀, _, hmem0⟩ := hex; apply hnot; intro θ _
    rw [show T = 1 * T by ring, show δ = 1 * δ by ring, hmem_iff 1 one_pos] at hmem0 ⊢
    simpa using hmem0
  have hAB : 0 < A - B := sub_pos.mpr hBA
  have hA_hi : u₁ ≤ A ∨ u₂ ≤ A := by
    by_contra hboth; push Not at hboth; apply hnot; intro θ _
    rw [show T = 1 * T by ring, show δ = 1 * δ by ring, hmem_iff 1 one_pos]
    constructor <;> nlinarith [Real.cos_le_one (2 * (θ + φ)), Real.neg_one_le_cos (2 * (θ + φ))]
  have hcos_vol (s : ℝ) (hs : 0 < s) :
      volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen (s * T) (s * δ)} =
      volume.real {α ∈ Icc 0 (2 * π) |
        (A + B - 2 * (s ^ 2 * u₂)) / (A - B) < Real.cos (2 * α) ∧
          Real.cos (2 * α) < (2 * (s ^ 2 * u₁) - (A + B)) / (A - B)} := by
    have heq : {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic t * sl2Rotation θ) v ∈ splitBoxOpen (s * T) (s * δ)} =
      {θ ∈ Icc 0 (2 * π) |
        (A + B - 2 * (s ^ 2 * u₂)) / (A - B) < Real.cos (2 * (φ + θ)) ∧
          Real.cos (2 * (φ + θ)) < (2 * (s ^ 2 * u₁) - (A + B)) / (A - B)} := by
      ext θ; simp only [mem_ofPred_eq, and_congr_right_iff]; intro _
      rw [hmem_iff s hs θ, add_comm θ φ, div_lt_iff₀ hAB, lt_div_iff₀ hAB]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [heq]; exact measureReal_Icc_two_pi_add_left_eq
      (Q := fun α ↦ (A + B - 2 * (s ^ 2 * u₂)) / (A - B) < Real.cos (2 * α) ∧
        Real.cos (2 * α) < (2 * (s ^ 2 * u₁) - (A + B)) / (A - B))
      (by measurability) (fun α ↦ by rw [cos_two_mul_add_two_pi]) φ
  have hsand (x₁ x₂ : ℝ) (hx12 : x₁ ≤ x₂) :
      volume.real {α ∈ Icc 0 (2 * π) | x₁ < Real.cos (2 * α) ∧ Real.cos (2 * α) < x₂} =
        2 * (Real.arccos (max (-1) (min 1 x₁)) - Real.arccos (max (-1) (min 1 x₂))) :=
    measureReal_Icc_cos_two_mul_sandwich hx12 (by measurability)
      (fun α ↦ by rw [show 2 * (α + π) = 2 * α + 2 * π by ring, Real.cos_add_two_pi])
      (fun _ h ↦ h) (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
  let c₁ := (A + B - 2 * u₂) / (A - B); let c₂ := (2 * u₁ - (A + B)) / (A - B)
  let c₁' := (A + B - 2 * (ε ^ 2 * u₂)) / (A - B)
  let c₂' := (2 * (ε ^ 2 * u₁) - (A + B)) / (A - B)
  obtain ⟨θ₀, _, hmem0⟩ := hex
  rw [show T = 1 * T by ring, show δ = 1 * δ by ring, hmem_iff 1 one_pos, one_pow, one_mul,
    one_mul] at hmem0
  have hc1_lt_cos : c₁ < Real.cos (2 * (θ₀ + φ)) := (div_lt_iff₀ hAB).mpr (by linarith [hmem0.2])
  have hcos_lt_c2 : Real.cos (2 * (θ₀ + φ)) < c₂ := (lt_div_iff₀ hAB).mpr (by linarith [hmem0.1])
  have hc12 : c₁ ≤ c₂ := (hc1_lt_cos.trans hcos_lt_c2).le
  have hm1_lt_m2 : max (-1) (min 1 c₁) < max (-1) (min 1 c₂) := by
    have hc1_lt1 : c₁ < 1 := hc1_lt_cos.trans_le (Real.cos_le_one _)
    have hc2_gtm1 : -1 < c₂ := (Real.neg_one_le_cos _).trans_lt hcos_lt_c2
    rw [min_eq_right hc1_lt1.le]
    exact max_lt (lt_max_of_lt_right (lt_min (by norm_num) hc2_gtm1))
      (lt_max_of_lt_right (lt_min hc1_lt1 (hc1_lt_cos.trans hcos_lt_c2)))
  have hR := hcos_vol 1 one_pos; simp only [one_mul, one_pow] at hR
  rw [hR, hsand c₁ c₂ hc12]
  have hpos_arc : 0 < Real.arccos (max (-1) (min 1 c₁)) - Real.arccos (max (-1) (min 1 c₂)) :=
    sub_pos.mpr (Real.arccos_lt_arccos (le_max_left _ _) hm1_lt_m2
      (max_le (by norm_num) (min_le_left _ _)))
  refine ⟨by linarith, ?_⟩; rw [hcos_vol ε hε0]
  by_cases hc12' : c₁' ≤ c₂'
  · rw [hsand c₁' c₂' hc12']
    linarith [(ellipse_arccos_scale_bound hB hBA hu1 hu2 hA_hi hε0 hε1).2 hm1_lt_m2]
  · push Not at hc12'
    have hemp : {α ∈ Icc 0 (2 * π) | c₁' < Real.cos (2 * α) ∧ Real.cos (2 * α) < c₂'} = ∅ := by
      ext α; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, h2⟩; linarith
    change volume.real {α ∈ Icc 0 (2 * π) | c₁' < Real.cos (2 * α) ∧ Real.cos (2 * α) < c₂'} < _
    rw [hemp, measureReal_empty]; exact mul_pos hε0 (by linarith)

/-- **Zero-measure counterexample to unguarded strict `<`**: for $E = \mathbb{R}$, $v = (10, 0)$,
$t = 0$, $T = 1$, $\delta = 1$, and $\varepsilon = 1/2$, the circle $\theta \mapsto r_\theta v$
has radius $10$, hence is disjoint from both `splitBoxOpen 1 1` and `splitBoxClosed 1 1`, and both
the $\varepsilon$-scaled and unscaled angular Lebesgue measures vanish. -/
theorem exists_ellipse_splitBox_measureReal_eq_zero :
    let v : ℝ × ℝ := (10, 0)
    (¬ ∀ θ ∈ Icc 0 (2 * π),
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) v ∈ splitBoxOpen 1 1) ∧
      (¬ ∀ θ ∈ Icc 0 (2 * π),
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) v ∈ splitBoxClosed 1 1) ∧
      volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) v ∈ splitBoxOpen ((1 / 2 : ℝ) * 1)
          ((1 / 2 : ℝ) * 1)} = 0 ∧
      volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) v ∈ splitBoxOpen 1 1} = 0 ∧
      volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) v ∈ splitBoxClosed ((1 / 2 : ℝ) * 1)
          ((1 / 2 : ℝ) * 1)} = 0 ∧
      volume.real {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) v ∈ splitBoxClosed 1 1} = 0 := by
  dsimp only
  have hdisj : ∀ θ : ℝ, sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) ((10 : ℝ), (0 : ℝ)) ∉
      splitBoxClosed 1 1 := by
    intro θ hmem
    have hsq := norm_sq_add_norm_sq_sl2SplitAct_sl2Rotation θ ((10 : ℝ), (0 : ℝ))
    have h1 : sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) ((10 : ℝ), (0 : ℝ)) =
        sl2SplitAct (sl2Rotation θ) ((10 : ℝ), (0 : ℝ)) := by simp
    rw [h1, mem_splitBoxClosed_iff] at hmem
    have hle1 : ‖(sl2SplitAct (sl2Rotation θ) ((10 : ℝ), (0 : ℝ))).1‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (sl2SplitAct (sl2Rotation θ) ((10 : ℝ), (0 : ℝ))).1, hmem.1]
    have hle2 : ‖(sl2SplitAct (sl2Rotation θ) ((10 : ℝ), (0 : ℝ))).2‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (sl2SplitAct (sl2Rotation θ) ((10 : ℝ), (0 : ℝ))).2, hmem.2]
    have hval : ‖((10 : ℝ), (0 : ℝ)).1‖ ^ 2 + ‖((10 : ℝ), (0 : ℝ)).2‖ ^ 2 = 100 := by norm_num
    linarith
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  have hsub_o (r : ℝ) (hr : r ≤ 1) :
      {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) ((10 : ℝ), (0 : ℝ)) ∈
          splitBoxOpen r r} = ∅ := by
    ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hdisj θ ⟨h.1.le.trans hr, h.2.le.trans hr⟩
  have hsub_c (r : ℝ) (hr : r ≤ 1) :
      {θ ∈ Icc 0 (2 * π) |
        sl2SplitAct (sl2Geodesic 0 * sl2Rotation θ) ((10 : ℝ), (0 : ℝ)) ∈
          splitBoxClosed r r} = ∅ := by
    ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hdisj θ ⟨h.1.trans hr, h.2.trans hr⟩
  refine ⟨fun h ↦ hdisj 0 ⟨(h 0 h0).1.le, (h 0 h0).2.le⟩, fun h ↦ hdisj 0 (h 0 h0), ?_, ?_, ?_, ?_⟩
  · rw [hsub_o _ (by norm_num), measureReal_empty]
  · rw [hsub_o _ le_rfl, measureReal_empty]
  · rw [hsub_c _ (by norm_num), measureReal_empty]
  · rw [hsub_c _ le_rfl, measureReal_empty]

end EllipseInBox

end SplitAction

/-! ### 3. Lower-triangular $\times$ upper-horocycle factorization and shear drift -/

section HorocycleDrift

/-- Explicit lower-triangular matrix
$\bigl(\begin{smallmatrix} d & 0 \\ c & d^{-1} \end{smallmatrix}\bigr) \in
\mathrm{SL}_2(\mathbb{R})$ for $d \ne 0$ and $c \in \mathbb{R}$. -/
noncomputable def sl2LowerTriElem (d c : ℝ) (hd : d ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then d else if i = 1 ∧ j = 0 then c
      else if i = 1 ∧ j = 1 then d⁻¹ else 0,
    by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hd]⟩

/-- Underlying $2 \times 2$ matrix formula for `Dynamics.sl2LowerTriElem`. -/
lemma sl2LowerTriElem_def (d c : ℝ) (hd : d ≠ 0) :
    (sl2LowerTriElem d c hd : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then d else if i = 1 ∧ j = 0 then c
        else if i = 1 ∧ j = 1 then d⁻¹ else 0 := by rw [sl2LowerTriElem]

@[simp, grind =] lemma sl2LowerTriElem_apply (d c : ℝ) (hd : d ≠ 0) (i j : Fin 2) :
    (sl2LowerTriElem d c hd).1 i j =
      if i = 0 ∧ j = 0 then d else if i = 1 ∧ j = 0 then c
      else if i = 1 ∧ j = 1 then d⁻¹ else 0 := by rw [sl2LowerTriElem]; rfl

lemma sl2LowerTriElem_zero_zero (d c : ℝ) (hd : d ≠ 0) :
    (sl2LowerTriElem d c hd).1 0 0 = d := by simp

lemma sl2LowerTriElem_zero_one (d c : ℝ) (hd : d ≠ 0) :
    (sl2LowerTriElem d c hd).1 0 1 = 0 := by simp

lemma sl2LowerTriElem_one_zero (d c : ℝ) (hd : d ≠ 0) :
    (sl2LowerTriElem d c hd).1 1 0 = c := by simp

lemma sl2LowerTriElem_one_one (d c : ℝ) (hd : d ≠ 0) :
    (sl2LowerTriElem d c hd).1 1 1 = d⁻¹ := by simp

/-- At $d = e^a$ and $c = 0$, `Dynamics.sl2LowerTriElem` specializes to `Dynamics.sl2Geodesic a`. -/
@[simp, grind =] theorem sl2LowerTriElem_exp_zero (a : ℝ) (ha : Real.exp a ≠ 0) :
    sl2LowerTriElem (Real.exp a) 0 ha = sl2Geodesic a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_neg]

/-- At $d = 1$, `Dynamics.sl2LowerTriElem 1 c one_ne_zero` specializes to `sl2LowerHorocycle c`. -/
@[simp, grind =] theorem sl2LowerTriElem_one_eq_sl2LowerHorocycle (c : ℝ) :
    sl2LowerTriElem 1 c one_ne_zero = sl2LowerHorocycle c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Re-parametrized upper-horocycle drift time
$\tau_M(s) = \frac{M_{01} + s M_{11}}{M_{00} + s M_{10}}$ associated to
$M \in \mathrm{SL}_2(\mathbb{R})$. -/
noncomputable def horocycleDriftTime (M : SL(2, ℝ)) (s : ℝ) : ℝ :=
  (M.1 0 1 + s * M.1 1 1) / (M.1 0 0 + s * M.1 1 0)

/-- Definitional expansion of `Dynamics.horocycleDriftTime`. -/
lemma horocycleDriftTime_def (M : SL(2, ℝ)) (s : ℝ) :
    horocycleDriftTime M s = (M.1 0 1 + s * M.1 1 1) / (M.1 0 0 + s * M.1 1 0) := by
  rw [horocycleDriftTime]

@[simp, grind =] lemma horocycleDriftTime_apply (M : SL(2, ℝ)) (s : ℝ) :
    horocycleDriftTime M s = (M.1 0 1 + s * M.1 1 1) / (M.1 0 0 + s * M.1 1 0) :=
  horocycleDriftTime_def M s

lemma horocycleDriftTime_one (s : ℝ) :
    horocycleDriftTime (1 : SL(2, ℝ)) s = s := by simp

private lemma sl2_det_fin_two (M : SL(2, ℝ)) : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
  have h := M.det_coe; rwa [Matrix.det_fin_two] at h

/-- **Exact lower-triangular $\times$ upper-horocycle factorization** in
$\mathrm{SL}_2(\mathbb{R})$: whenever $M_{00} + s M_{10} \ne 0$,
$u_s M = \bigl(\begin{smallmatrix} M_{00} + s M_{10} & 0 \\ M_{10} & (M_{00} + s M_{10})^{-1}
\end{smallmatrix}\bigr) u_{\tau_M(s)}$. -/
theorem sl2UpperHorocycle_mul_eq_sl2LowerTriElem_mul (M : SL(2, ℝ)) {s : ℝ}
    (hs : M.1 0 0 + s * M.1 1 0 ≠ 0) :
    sl2UpperHorocycle s * M =
      sl2LowerTriElem (M.1 0 0 + s * M.1 1 0) (M.1 1 0) hs *
        sl2UpperHorocycle (horocycleDriftTime M s) := by
  have hdet := sl2_det_fin_two M
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, sl2UpperHorocycle_apply, sl2LowerTriElem_zero_zero,
      sl2LowerTriElem_zero_one, horocycleDriftTime_apply, zero_ne_one, and_self, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    exact (mul_div_cancel₀ _ hs).symm
  · simp [Matrix.mul_apply]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, sl2UpperHorocycle_apply, sl2LowerTriElem_one_zero, sl2LowerTriElem_one_one,
      horocycleDriftTime_apply, zero_ne_one, one_ne_zero, false_and, and_self, ↓reduceIte,
      zero_mul, one_mul, mul_one, zero_add]
    rw [inv_eq_one_div, mul_div_assoc', ← add_div, eq_div_iff hs]; linear_combination hdet

/-- **Derivative of `horocycleDriftTime`**: whenever $M_{00} + s M_{10} \ne 0$, the fractional
linear map $s \mapsto \tau_M(s)$ has derivative $(M_{00} + s M_{10})^{-2}$ at $s$. -/
theorem hasDerivAt_horocycleDriftTime (M : SL(2, ℝ)) {s : ℝ}
    (hs : M.1 0 0 + s * M.1 1 0 ≠ 0) :
    HasDerivAt (horocycleDriftTime M) (1 / (M.1 0 0 + s * M.1 1 0) ^ 2) s := by
  have hdet := sl2_det_fin_two M
  have hnum : HasDerivAt (fun x : ℝ ↦ M.1 0 1 + x * M.1 1 1) (M.1 1 1) s := by
    simpa using ((hasDerivAt_id s).mul_const (M.1 1 1)).const_add (M.1 0 1)
  have hden : HasDerivAt (fun x : ℝ ↦ M.1 0 0 + x * M.1 1 0) (M.1 1 0) s := by
    simpa using ((hasDerivAt_id s).mul_const (M.1 1 0)).const_add (M.1 0 0)
  rw [funext (horocycleDriftTime_def M)]
  convert hnum.div hden hs using 1; congr 1; linear_combination -hdet

/-- Measurability of `horocycleDriftTime M` on `ℝ`. -/
theorem measurable_horocycleDriftTime (M : SL(2, ℝ)) : Measurable (horocycleDriftTime M) := by
  rw [funext (horocycleDriftTime_def M)]; fun_prop

/-- Strict monotonicity of `horocycleDriftTime M` on any interval $[a, b]$ where
$M_{00} + s M_{10} \ne 0$. -/
theorem strictMonoOn_horocycleDriftTime {M : SL(2, ℝ)} {a b : ℝ}
    (hne : ∀ s ∈ Icc a b, M.1 0 0 + s * M.1 1 0 ≠ 0) :
    StrictMonoOn (horocycleDriftTime M) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ fun s hs ↦ ?_
  · rw [funext (horocycleDriftTime_def M)]; exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
  · rw [interior_Icc] at hs
    have hs_ne := hne s (Ioo_subset_Icc_self hs)
    rw [(hasDerivAt_horocycleDriftTime M hs_ne).deriv]
    exact one_div_pos.mpr (sq_pos_of_ne_zero hs_ne)

/-- Pointwise bounds on `horocycleDriftTime M s` when $|M_{00} - 1 + x M_{10}| \le \delta < 1$ for
all $x \in [0, S]$ and $|M_{01}| \le \eta$: for $s \in [0, S]$,
$1 - \delta \le M_{00} + s M_{10} \le 1 + \delta$,
$-\frac{\eta}{1 - \delta} \le \tau_M(0) \le \tau_M(s)$, and
$\tau_M(s) \le \frac{s + \eta(1 + \delta)}{(1 - \delta)^2}$. -/
theorem horocycleDriftTime_bounds_of_close_to_one {M : SL(2, ℝ)} {S δ η s : ℝ}
    (hs : s ∈ Icc 0 S) (hδ1 : δ < 1)
    (hden : ∀ x ∈ Icc 0 S, |M.1 0 0 - 1 + x * M.1 1 0| ≤ δ) (h01 : |M.1 0 1| ≤ η) :
    1 - δ ≤ M.1 0 0 + s * M.1 1 0 ∧ M.1 0 0 + s * M.1 1 0 ≤ 1 + δ ∧
      -(η / (1 - δ)) ≤ horocycleDriftTime M s ∧
      horocycleDriftTime M s ≤ (s + η * (1 + δ)) / (1 - δ) ^ 2 := by
  have hS : 0 ≤ S := hs.1.trans hs.2
  have hd_lo : 1 - δ ≤ M.1 0 0 + s * M.1 1 0 := by linarith [(abs_le.mp (hden s hs)).1]
  have hd_hi : M.1 0 0 + s * M.1 1 0 ≤ 1 + δ := by linarith [(abs_le.mp (hden s hs)).2]
  have hd0_lo : 1 - δ ≤ M.1 0 0 := by linarith [(abs_le.mp (hden 0 ⟨le_rfl, hS⟩)).1]
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hd_pos : 0 < M.1 0 0 + s * M.1 1 0 := h1mδ.trans_le hd_lo
  have hd0_pos : 0 < M.1 0 0 := h1mδ.trans_le hd0_lo
  have hident : M.1 0 0 * (M.1 0 1 + s * M.1 1 1) = s + M.1 0 1 * (M.1 0 0 + s * M.1 1 0) := by
    linear_combination s * sl2_det_fin_two M
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h01
  refine ⟨hd_lo, hd_hi, ?_, ?_⟩
  · refine le_trans ?_ ((strictMonoOn_horocycleDriftTime fun x hx ↦
      (h1mδ.trans_le (by linarith [(abs_le.mp (hden x hx)).1])).ne').monotoneOn
      ⟨le_rfl, hS⟩ hs hs.1)
    rw [horocycleDriftTime_apply]; simp only [zero_mul, add_zero]
    rw [← neg_div, div_le_div_iff₀ h1mδ hd0_pos]
    have h01_lo : -η ≤ M.1 0 1 := (abs_le.mp h01).1
    by_cases hm : 0 ≤ M.1 0 1
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd0_pos.le).trans (mul_nonneg hm h1mδ.le)
    · nlinarith
  · rw [horocycleDriftTime_apply, div_le_div_iff₀ hd_pos (sq_pos_of_pos h1mδ)]
    have habs : |M.1 0 1 * (M.1 0 0 + s * M.1 1 0)| ≤ η * (1 + δ) := by
      rw [abs_mul, abs_of_pos hd_pos]; exact mul_le_mul h01 hd_hi hd_pos.le hη0
    have hprod_hi : M.1 0 0 * (M.1 0 1 + s * M.1 1 1) ≤ s + η * (1 + δ) := by
      linarith [(abs_le.mp habs).2, hident]
    have hs0 : 0 ≤ s + η * (1 + δ) := add_nonneg hs.1 (mul_nonneg hη0
      (by linarith [abs_nonneg (M.1 0 0 - 1 + s * M.1 1 0), hden s hs]))
    by_cases hnum : 0 ≤ M.1 0 1 + s * M.1 1 1
    · calc (M.1 0 1 + s * M.1 1 1) * (1 - δ) ^ 2
          = ((M.1 0 1 + s * M.1 1 1) * (1 - δ)) * (1 - δ) := by ring
        _ ≤ ((M.1 0 1 + s * M.1 1 1) * M.1 0 0) * (1 - δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd0_lo hnum) h1mδ.le
        _ ≤ (s + η * (1 + δ)) * (1 - δ) :=
            mul_le_mul_of_nonneg_right (by linarith [hprod_hi]) h1mδ.le
        _ ≤ (s + η * (1 + δ)) * (M.1 0 0 + s * M.1 1 0) := mul_le_mul_of_nonneg_left hd_lo hs0
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnum) (sq_nonneg _)).trans
        (mul_nonneg hs0 hd_pos.le)

/-- **Lebesgue preimage bound for `horocycleDriftTime`** on $[0, S]$: if
$|M_{00} - 1 + s M_{10}| \le \delta < 1$ for all $s \in [0, S]$ and $|M_{01}| \le \eta$, then for
every measurable set $B \subseteq \mathbb{R}$ and $T' \ge \frac{S + \eta(1 + \delta)}{(1 -
\delta)^2}$, $\mathrm{Leb}\{s \in [0, S] \mid \tau_M(s) \in B\} \le (1 + \delta)^2
\bigl(\mathrm{Leb}([0, T'] \cap B) + \frac{\eta}{1 - \delta}\bigr)$. -/
theorem measureReal_horocycleDriftTime_preimage_le {M : SL(2, ℝ)} {S δ η T' : ℝ} {B : Set ℝ}
    (hδ1 : δ < 1) (hden : ∀ s ∈ Icc 0 S, |M.1 0 0 - 1 + s * M.1 1 0| ≤ δ) (h01 : |M.1 0 1| ≤ η)
    (hT' : (S + η * (1 + δ)) / (1 - δ) ^ 2 ≤ T') (hB : MeasurableSet B) :
    volume.real {s ∈ Icc 0 S | horocycleDriftTime M s ∈ B} ≤
      (1 + δ) ^ 2 * (volume.real (Icc 0 T' ∩ B) + η / (1 - δ)) := by
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1; have hη0 : 0 ≤ η := (abs_nonneg _).trans h01
  by_cases hS : 0 ≤ S; swap
  · have hemp : {s ∈ Icc 0 S | horocycleDriftTime M s ∈ B} = ∅ := by
      ext s; simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩; linarith
    rw [hemp, measureReal_empty]
    exact mul_nonneg (sq_nonneg _) (add_nonneg measureReal_nonneg (div_nonneg hη0 h1mδ.le))
  have h1pδ : 0 < 1 + δ := by linarith [abs_nonneg (M.1 0 0 - 1 + 0 * M.1 1 0), hden 0 ⟨le_rfl, hS⟩]
  let A : Set ℝ := {s ∈ Icc 0 S | horocycleDriftTime M s ∈ B}
  have hA_meas : MeasurableSet A := measurableSet_Icc.inter ((measurable_horocycleDriftTime M) hB)
  have hmono : MonotoneOn (horocycleDriftTime M) A :=
    (strictMonoOn_horocycleDriftTime fun s hs ↦
      (h1mδ.trans_le (horocycleDriftTime_bounds_of_close_to_one hs hδ1 hden h01).1).ne'
      ).monotoneOn.mono fun s hs ↦ hs.1
  have hderiv : ∀ s ∈ A,
      HasDerivWithinAt (horocycleDriftTime M) (1 / (M.1 0 0 + s * M.1 1 0) ^ 2) A s := fun s hs ↦
    (hasDerivAt_horocycleDriftTime M
      (h1mδ.trans_le (horocycleDriftTime_bounds_of_close_to_one hs.1 hδ1 hden h01).1).ne'
      ).hasDerivWithinAt
  have hcov := lintegral_deriv_eq_volume_image_of_monotoneOn hA_meas hderiv hmono
  have hvol_le : ENNReal.ofReal (1 / (1 + δ) ^ 2) * volume A ≤
      volume (horocycleDriftTime M '' A) := by
    calc ENNReal.ofReal (1 / (1 + δ) ^ 2) * volume A
        = ∫⁻ _ in A, ENNReal.ofReal (1 / (1 + δ) ^ 2) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ s in A, ENNReal.ofReal (1 / (M.1 0 0 + s * M.1 1 0) ^ 2) :=
          setLIntegral_mono' hA_meas fun s hs ↦ ENNReal.ofReal_le_ofReal <| by
            have hb := horocycleDriftTime_bounds_of_close_to_one hs.1 hδ1 hden h01
            exact one_div_le_one_div_of_le (sq_pos_of_pos (h1mδ.trans_le hb.1))
              (pow_le_pow_left₀ (h1mδ.trans_le hb.1).le hb.2.1 2)
      _ = volume (horocycleDriftTime M '' A) := hcov
  let L : ℝ := -(η / (1 - δ))
  have himg_sub : horocycleDriftTime M '' A ⊆ Ico L 0 ∪ (Icc 0 T' ∩ B) := by
    rintro u ⟨s, ⟨hsI, hsB⟩, rfl⟩
    have hb := horocycleDriftTime_bounds_of_close_to_one hsI hδ1 hden h01
    rcases lt_or_ge (horocycleDriftTime M s) 0 with hu0 | hu0
    · exact Or.inl ⟨hb.2.2.1, hu0⟩
    · refine Or.inr ⟨⟨hu0, ?_⟩, hsB⟩
      calc horocycleDriftTime M s ≤ (s + η * (1 + δ)) / (1 - δ) ^ 2 := hb.2.2.2
        _ ≤ (S + η * (1 + δ)) / (1 - δ) ^ 2 := by gcongr; exact hsI.2
        _ ≤ T' := hT'
  have hU_fin : volume (Ico L 0 ∪ (Icc 0 T' ∩ B)) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_Ico_lt_top,
      (measure_mono inter_subset_left).trans_lt measure_Icc_lt_top⟩)).ne
  have hreal1 : (1 / (1 + δ) ^ 2) * volume.real A ≤ volume.real (horocycleDriftTime M '' A) := by
    have := ENNReal.toReal_mono (measure_ne_top_of_subset himg_sub hU_fin) hvol_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hreal2 : volume.real (horocycleDriftTime M '' A) ≤
      volume.real (Icc 0 T' ∩ B) + η / (1 - δ) := by
    have h := (measureReal_mono himg_sub hU_fin).trans (measureReal_union_le _ _)
    rw [Real.volume_real_Ico_of_le (neg_nonpos.mpr (div_nonneg hη0 h1mδ.le))] at h
    have hL_eq : 0 - L = η / (1 - δ) := by dsimp only [L]; ring
    linarith
  have hsq_pos : 0 < (1 + δ) ^ 2 := sq_pos_of_pos h1pδ
  calc volume.real A = (1 + δ) ^ 2 * ((1 / (1 + δ) ^ 2) * volume.real A) := by
        field_simp [hsq_pos.ne']
    _ ≤ (1 + δ) ^ 2 * (volume.real (Icc 0 T' ∩ B) + η / (1 - δ)) :=
        mul_le_mul_of_nonneg_left (hreal1.trans hreal2) hsq_pos.le

/-- **Complementary good-set occupation bound for `horocycleDriftTime`** on $[0, S]$: if
$G \subseteq \mathbb{R}$ is measurable with $\mathrm{Leb}([0, T'] \setminus G) \le b$, then
$\mathrm{Leb}\{s \in [0, S] \mid \tau_M(s) \in G\} \ge S - (1 + \delta)^2
\bigl(b + \frac{\eta}{1 - \delta}\bigr)$. -/
theorem measureReal_horocycleDriftTime_good_set_ge {M : SL(2, ℝ)} {S δ η T' b : ℝ} {G : Set ℝ}
    (hS : 0 ≤ S) (hδ1 : δ < 1) (hden : ∀ s ∈ Icc 0 S, |M.1 0 0 - 1 + s * M.1 1 0| ≤ δ)
    (h01 : |M.1 0 1| ≤ η) (hT' : (S + η * (1 + δ)) / (1 - δ) ^ 2 ≤ T')
    (hG : MeasurableSet G) (hbad : volume.real (Icc 0 T' \ G) ≤ b) :
    S - (1 + δ) ^ 2 * (b + η / (1 - δ)) ≤
      volume.real {s ∈ Icc 0 S | horocycleDriftTime M s ∈ G} := by
  let goodS : Set ℝ := {s ∈ Icc 0 S | horocycleDriftTime M s ∈ G}
  let badS : Set ℝ := {s ∈ Icc 0 S | horocycleDriftTime M s ∈ Gᶜ}
  have hpart : goodS ∪ badS = Icc 0 S := by
    ext s; simp only [goodS, badS, mem_union, mem_ofPred_eq, mem_compl_iff]; tauto
  have hdisj : Disjoint goodS badS := Set.disjoint_left.mpr fun _ hs1 hs2 ↦ hs2.2 hs1.2
  have h1 := measureReal_union' (μ := volume) hdisj
    (measurableSet_Icc.inter ((measurable_horocycleDriftTime M) hG))
    (measure_ne_top_of_subset (fun _ h ↦ h.1) measure_Icc_lt_top.ne)
    (measure_ne_top_of_subset (fun _ h ↦ h.1) measure_Icc_lt_top.ne)
  rw [hpart, Real.volume_real_Icc_of_le hS, sub_zero] at h1
  have hle := measureReal_horocycleDriftTime_preimage_le hδ1 hden h01 hT' hG.compl
  rw [← Set.sdiff_eq] at hle
  have hbad_le := hle.trans (mul_le_mul_of_nonneg_left (add_le_add_left hbad _) (sq_nonneg _))
  linarith

end HorocycleDrift

end Dynamics
