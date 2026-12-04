module

public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import PaperLib.Analysis.Normed.KreinRutman.DePagter
public import PaperLib.Analysis.Normed.KreinRutman.Frobenius
public import PaperLib.Analysis.Normed.KreinRutman.FrobeniusWitnesses
public import PaperLib.Analysis.Normed.KreinRutman.InvariantAlgebra
public import PaperLib.Analysis.Normed.KreinRutman.SchwartzSimplicity
public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import PaperLib.Analysis.PDE.CubeNeumannSchrodinger.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition

/-!
# Spectral Barron Regularity of Neumann Schrödinger Ground States on $(0, 1)^d$

This module establishes the spectral Barron regularity theory of the Neumann Schrödinger operator
$H = -\Delta + V$ on the unit cube $(0, 1)^d$ for a potential $V \in \mathcal{B}^s([0, 1]^d)$
($s \ge 0$) bounded below by $V_{\min} > 0$ on $[0, 1]^d$:

1. **Barron Schrödinger Operator** (`barronSchrodingerOp`):
   $H_{\mathcal{B}} = -\Delta + M_V : \mathcal{B}^{s + 2}([0, 1]^d) \to \mathcal{B}^s([0, 1]^d)$,
   satisfying exact weak/classical compatibility with `schrodingerForm` on $H^1((0, 1)^d)$
   (`schrodingerForm_toW1p_eq_inner_barronSchrodingerOp`) and hence injectivity
   (`barronSchrodingerOp_injective`).
2. **Fredholm Alternative and Bounded Inverse** (`barronSchrodingerInv`):
   writing $H_{\mathcal{B}} (-\Delta + 1)^{-1} = I + K$ with $K = (M_V - I) \circ \iota \circ
   (-\Delta + 1)^{-1}$ compact on $\mathcal{B}^s([0, 1]^d)$, injectivity and the Fredholm
   alternative yield the bounded two-sided inverse
   $T_{\mathcal{B}} : \mathcal{B}^s([0, 1]^d) \to \mathcal{B}^{s + 2}([0, 1]^d)$, which intertwines
   with the $L^2$-resolvent `schrodingerInvL2` (`toL2_barronSchrodingerInv_eq_schrodingerInvL2`).
3. **Compact Self-Operator** (`barronSchrodingerInvSelf`):
   composing $T_{\mathcal{B}}$ with the compact embedding
   $\mathcal{B}^{s + 2}([0, 1]^d) \hookrightarrow \mathcal{B}^s([0, 1]^d)$ yields a compact
   endomorphism $S_{\mathcal{B}} : \mathcal{B}^s([0, 1]^d) \to \mathcal{B}^s([0, 1]^d)$.
4. **Strong Positivity** (`isStronglyPositiveOp_barronSchrodingerInvSelf`):
   for nonzero $f \in K_s$, Stampacchia positivity on $L^2$ and continuity give
   $u = T_{\mathcal{B}} f \ge 0$ on $[0, 1]^d$. Extending to $\mathbb{R}^d$ by coordinatewise
   evenness and $2$-periodicity and applying the strong minimum principle for $-\Delta + V$ shows
   $u > 0$ everywhere on $[0, 1]^d$, so $S_{\mathcal{B}} f \in \mathrm{int}(K_s)$.
5. **Ground State Regularity** (`exists_barron_groundState_regularity`):
   spectral invariance on the dense subspace $\mathcal{B}^s([0, 1]^d) \hookrightarrow L^2((0, 1)^d)$
   and Amann's strongly positive Krein–Rutman theorem prove that the ground-state eigenspace of
   `schrodingerInvL2` at $r = \|S_V\| > 0$ is $1$-dimensional and spanned by a strictly positive
   eigenfunction $u^\star \in \mathcal{B}^{s + 2}([0, 1]^d)$ solving $-\Delta u^\star + V u^\star =
   \lambda_0 u^\star$ with $\lambda_0 = \|S_V\|^{-1}$, so every weak $H^1$ ground state lies in
   $\mathcal{B}^{s + 2}([0, 1]^d)$.

## Main declarations

* `TauCeti.PDE.memLp_barron_eval`, `TauCeti.PDE.ae_lower_of_barron_lower`
* `TauCeti.PDE.barronSchrodingerOp`, `TauCeti.PDE.barronSchrodingerOp_def`,
  `TauCeti.PDE.eval_barronSchrodingerOp`,
  `TauCeti.PDE.schrodingerForm_toW1p_eq_inner_barronSchrodingerOp`,
  `TauCeti.PDE.barronSchrodingerOp_injective`
* `TauCeti.PDE.barronSchrodingerInv`, `TauCeti.PDE.barronSchrodingerOp_barronSchrodingerInv`,
  `TauCeti.PDE.barronSchrodingerInv_barronSchrodingerOp`,
  `TauCeti.PDE.toW1p_barronSchrodingerInv_eq_schrodingerInvW1p`,
  `TauCeti.PDE.toL2_barronSchrodingerInv_eq_schrodingerInvL2`
* `TauCeti.PDE.barronSchrodingerInvSelf`, `TauCeti.PDE.barronSchrodingerInvSelf_def`,
  `TauCeti.PDE.isCompactOperator_barronSchrodingerInvSelf`,
  `TauCeti.PDE.toL2_barronSchrodingerInvSelf`
* `TauCeti.PDE.eval_barronSchrodingerInv_nonneg`, `TauCeti.PDE.eval_barronSchrodingerInv_pos`,
  `TauCeti.PDE.isStronglyPositiveOp_barronSchrodingerInvSelf`
* `TauCeti.PDE.gelfandRadius_schrodingerInvL2_eq_norm`,
  `TauCeti.PDE.gelfandRadius_barronSchrodingerInvSelf_eq_norm`,
  `TauCeti.PDE.exists_barron_groundState_regularity`,
  `TauCeti.PDE.barronGroundState_const_one_witness`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Laplacian Real

section Helpers

variable {d : ℕ} {s : ℝ}

/-- Every spectral Barron function `V : SpectralBarron d s` has essentially bounded evaluation
$V \in L^\infty((0, 1)^d)$. -/
lemma memLp_barron_eval (V : SpectralBarron d s) :
    MemLp V.eval ∞ (volume.restrict (SpectralBarron.unitOpenCube d)) :=
  MemLp.of_bound V.continuous_eval.aestronglyMeasurable ‖V‖
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using SpectralBarron.abs_eval_le_norm V x)

/-- Pointwise lower bound on `unitClosedCube d` yields an almost-everywhere lower bound on
`unitOpenCube d`. -/
lemma ae_lower_of_barron_lower {V : SpectralBarron d s} {V_min : ℝ}
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V.eval x :=
  ae_restrict_of_forall_mem (SpectralBarron.isOpen_unitOpenCube d).measurableSet
    fun x hx ↦ hV_lower x (SpectralBarron.unitOpenCube_subset_unitClosedCube d hx)

/-- The embedding `SpectralBarron.embed` commutes with `SpectralBarron.toL2`. -/
private lemma toL2_embed {t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u : SpectralBarron d t) :
    SpectralBarron.toL2 d s (SpectralBarron.embed d hs hst u) = SpectralBarron.toL2 d t u := by
  apply Lp.ext
  filter_upwards [SpectralBarron.coeFn_toL2 (SpectralBarron.embed d hs hst u),
    SpectralBarron.coeFn_toL2 u] with x h1 h2
  rw [h1, h2, SpectralBarron.eval_embed]

/-- $1$-dimensional even $2$-periodic folding map `ℝ → [0, 1]`. -/
private def foldUnitInterval (t : ℝ) : ℝ :=
  min (2 * Int.fract (t / 2)) (2 - 2 * Int.fract (t / 2))

private lemma foldUnitInterval_mem (t : ℝ) : foldUnitInterval t ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ Int.fract (t / 2) := Int.fract_nonneg _
  have h1 : Int.fract (t / 2) < 1 := Int.fract_lt_one _
  unfold foldUnitInterval
  constructor
  · exact le_min (by linarith) (by linarith)
  · rcases le_total (2 * Int.fract (t / 2)) 1 with hle | hge
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (by linarith)

private lemma cos_pi_mul_foldUnitInterval (k : ℕ) (t : ℝ) :
    Real.cos (π * (k : ℝ) * foldUnitInterval t) = Real.cos (π * (k : ℝ) * t) := by
  set r : ℝ := 2 * Int.fract (t / 2)
  have ht_eq : t = r + 2 * (⌊t / 2⌋ : ℝ) := by
    dsimp only [r]
    linarith [Int.floor_add_fract (t / 2)]
  have hcos_r : Real.cos (π * (k : ℝ) * t) = Real.cos (π * (k : ℝ) * r) := by
    have harg :
        π * (k : ℝ) * t = π * (k : ℝ) * r + ((k : ℤ) * ⌊t / 2⌋ : ℤ) * (2 * π) := by
      have h1 : π * (k : ℝ) * t = π * (k : ℝ) * (r + 2 * (⌊t / 2⌋ : ℝ)) :=
        congrArg (π * (k : ℝ) * ·) ht_eq
      rw [h1]
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_r]
  unfold foldUnitInterval
  change Real.cos (π * (k : ℝ) * min r (2 - r)) = Real.cos (π * (k : ℝ) * r)
  rcases le_total r (2 - r) with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge]
    have harg : π * (k : ℝ) * (2 - r) = -(π * (k : ℝ) * r) + (k : ℤ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Coordinatewise even $2$-periodic folding map `ℝ^d → [0, 1]^d`. -/
private def foldUnitCube (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ foldUnitInterval (x i)

private lemma foldUnitCube_mem (x : EuclideanSpace ℝ (Fin d)) :
    foldUnitCube d x ∈ SpectralBarron.unitClosedCube d := fun i ↦ by
  simpa [foldUnitCube] using foldUnitInterval_mem (x i)

private lemma eval_foldUnitCube (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    u.eval (foldUnitCube d x) = u.eval x := by
  simp only [SpectralBarron.eval_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  simp only [SpectralBarron.cosineMode_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa [foldUnitCube] using cos_pi_mul_foldUnitInterval (k i) (x i)

private lemma eval_ge_of_forall_unitClosedCube {u : SpectralBarron d s} {c : ℝ}
    (hc : ∀ y ∈ SpectralBarron.unitClosedCube d, c ≤ u.eval y)
    (x : EuclideanSpace ℝ (Fin d)) :
    c ≤ u.eval x := by
  rw [← eval_foldUnitCube u x]
  exact hc _ (foldUnitCube_mem x)

/-- If a spectral Barron function satisfies `0 ≤ toL2 d s u` in $L^2((0, 1)^d)$, then
$0 \le u(x)$ everywhere on $[0, 1]^d$. -/
private lemma eval_nonneg_on_unitClosedCube_of_toL2_nonneg {u : SpectralBarron d s}
    (hu : (0 : L2Cube d) ≤ SpectralBarron.toL2 d s u) :
    ∀ x ∈ SpectralBarron.unitClosedCube d, 0 ≤ u.eval x := by
  have hae : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), 0 ≤ u.eval x := by
    filter_upwards [(Lp.coeFn_nonneg (SpectralBarron.toL2 d s u)).2 hu,
      SpectralBarron.coeFn_toL2 u] with x h0 hval
    rw [Pi.zero_apply, hval] at h0
    exact h0
  have hopen : ∀ x ∈ SpectralBarron.unitOpenCube d, 0 ≤ u.eval x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      SpectralBarron.unitOpenCube d ∩ u.eval ⁻¹' Iio 0
    have hU_open : IsOpen U :=
      (SpectralBarron.isOpen_unitOpenCube d).inter (isOpen_Iio.preimage u.continuous_eval)
    have hU_ne : U.Nonempty := ⟨x, hx, hlt⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_sub : U ⊆ {y | ¬ (0 ≤ u.eval y)} := fun y hy ↦ not_le.mpr hy.2
    have hU_zero : volume.restrict (SpectralBarron.unitOpenCube d) U = 0 :=
      measure_mono_null hU_sub (ae_iff.mp hae)
    rw [Measure.restrict_apply hU_open.measurableSet,
      inter_eq_left.mpr inter_subset_left] at hU_zero
    exact hU_pos.ne' hU_zero
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin d) | 0 ≤ u.eval y} :=
    isClosed_le continuous_const u.continuous_eval
  have hsub : SpectralBarron.unitClosedCube d ⊆ {y | 0 ≤ u.eval y} := by
    rw [← SpectralBarron.closure_unitOpenCube d]
    exact closure_minimal hopen hclosed
  exact fun x hx ↦ hsub hx

/-- The nonnegative cone `SpectralBarron.nonnegCone d s` is a solid cone. -/
theorem isSolidCone_nonnegCone (d : ℕ) (s : ℝ) :
    IsSolidCone (SpectralBarron.nonnegCone d s) :=
  ⟨SpectralBarron.isProperConvexCone_nonnegCone d s,
    SpectralBarron.interior_nonnegCone_nonempty d s⟩

end Helpers

/-! ### Part 1: The Barron Schrödinger operator and weak/classical compatibility -/

section BarronOperator

variable {d : ℕ}

/-- The Neumann Schrödinger operator $H_{\mathcal{B}} = -\Delta + M_V :
\mathcal{B}^{s + 2}([0, 1]^d) \to \mathcal{B}^s([0, 1]^d)$ for $s \ge 0$ and
$V \in \mathcal{B}^s([0, 1]^d)$. -/
def barronSchrodingerOp (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s) :
    SpectralBarron d (s + 2) →L[ℝ] SpectralBarron d s :=
  SpectralBarron.negLaplacian d hs +
    (SpectralBarron.mulLeft hs V).comp (SpectralBarron.embed d hs (by linarith : s ≤ s + 2))

/-- Definitional expansion of `barronSchrodingerOp`. -/
lemma barronSchrodingerOp_def (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s) :
    barronSchrodingerOp d hs V =
      SpectralBarron.negLaplacian d hs +
        (SpectralBarron.mulLeft hs V).comp
          (SpectralBarron.embed d hs (by linarith : s ≤ s + 2)) := by
  rfl

/-- Pointwise evaluation of `barronSchrodingerOp`:
`((barronSchrodingerOp d hs V) u).eval x = -Δ u.eval x + V.eval x * u.eval x`. -/
@[simp, grind =]
theorem eval_barronSchrodingerOp {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    (u : SpectralBarron d (s + 2)) (x : EuclideanSpace ℝ (Fin d)) :
    (barronSchrodingerOp d hs V u).eval x = -Δ u.eval x + V.eval x * u.eval x := by
  rw [barronSchrodingerOp_def, add_apply, ContinuousLinearMap.comp_apply,
    SpectralBarron.eval_add, SpectralBarron.negLaplacian_eval_eq_neg_laplacian,
    SpectralBarron.mulLeft_apply, SpectralBarron.eval_mul, SpectralBarron.eval_embed]

/-- **Weak/classical compatibility**: for every $u \in \mathcal{B}^{s + 2}([0, 1]^d)$ and every
$v \in H^1((0, 1)^d)$,
$a_V(u, v) = \langle H_{\mathcal{B}} u, v \rangle_{L^2((0, 1)^d)}$. -/
theorem schrodingerForm_toW1p_eq_inner_barronSchrodingerOp {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) (u : SpectralBarron d (s + 2)) (v : H1Cube d) :
    schrodingerForm d V.eval (memLp_barron_eval V)
        (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) u) v =
      ⟪SpectralBarron.toL2 d s (barronSchrodingerOp d hs V u),
        (TauCeti.W1p.value v : L2Cube d)⟫_ℝ := by
  set uVal : L2Cube d :=
    TauCeti.W1p.value (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) u)
  set vVal : L2Cube d := TauCeti.W1p.value v
  rw [schrodingerForm_apply, inner_gradient_toW1p_eq_inner_negLaplacian hs u v]
  have hpot :
      ∫ x in SpectralBarron.unitOpenCube d, V.eval x * (uVal x * vVal x) =
        ⟪SpectralBarron.toL2 d s
            ((SpectralBarron.mulLeft hs V)
              (SpectralBarron.embed d hs (by linarith : s ≤ s + 2) u)), vVal⟫_ℝ := by
    rw [L2.inner_def]
    have hval : uVal = SpectralBarron.toL2 d (s + 2) u :=
      SpectralBarron.value_toW1p (by linarith) u
    rw [hval]
    refine integral_congr_ae ?_
    filter_upwards [SpectralBarron.coeFn_toL2 u,
      SpectralBarron.coeFn_toL2
        ((SpectralBarron.mulLeft hs V)
          (SpectralBarron.embed d hs (by linarith : s ≤ s + 2) u))] with x hu hVu
    rw [RCLike.inner_apply, conj_trivial, hu, hVu, SpectralBarron.mulLeft_apply,
      SpectralBarron.eval_mul, SpectralBarron.eval_embed]
    change V.eval x * (u.eval x * vVal x) = vVal x * (V.eval x * u.eval x)
    ring
  change ⟪SpectralBarron.toL2 d s (SpectralBarron.negLaplacian d hs u), vVal⟫_ℝ +
      ∫ x in SpectralBarron.unitOpenCube d, V.eval x * (uVal x * vVal x) =
    ⟪SpectralBarron.toL2 d s (barronSchrodingerOp d hs V u), vVal⟫_ℝ
  rw [hpot, ← inner_add_left, ← map_add (SpectralBarron.toL2 d s)]
  rfl

/-- **Injectivity of `barronSchrodingerOp`**: when $V \ge V_{\min} > 0$ on $[0, 1]^d$,
$H_{\mathcal{B}} : \mathcal{B}^{s + 2}([0, 1]^d) \to \mathcal{B}^s([0, 1]^d)$ is injective. -/
theorem barronSchrodingerOp_injective {s : ℝ} (hs : 0 ≤ s) {V : SpectralBarron d s}
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    Function.Injective (barronSchrodingerOp d hs V) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  let w : H1Cube d := SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) u
  have hform0 : schrodingerForm d V.eval (memLp_barron_eval V) w w = 0 := by
    rw [schrodingerForm_toW1p_eq_inner_barronSchrodingerOp hs V u w, hu, map_zero]
    exact inner_zero_left (TauCeti.W1p.value w : L2Cube d)
  obtain ⟨C, hC, hcoerc⟩ := isCoercive_schrodingerForm (memLp_barron_eval V) hV_min
    (ae_lower_of_barron_lower hV_lower)
  have hle : C * ‖w‖ * ‖w‖ ≤ 0 := hform0 ▸ hcoerc w
  have hw0 : w = 0 := norm_eq_zero.mp <| by
    by_contra hne
    have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    nlinarith [mul_pos hC hpos]
  have hl2 : SpectralBarron.toL2 d (s + 2) u = 0 := by
    rw [← SpectralBarron.value_toW1p (by linarith : (1 : ℝ) ≤ s + 2) u]
    change TauCeti.W1p.value w = 0
    rw [hw0, ← TauCeti.W1p.valueL_apply, map_zero]
  exact SpectralBarron.toL2_injective (hl2.trans (map_zero _).symm)

end BarronOperator

/-! ### Part 2: Fredholm alternative and bounded inverse on spectral Barron spaces -/

section BarronInverse

variable {d : ℕ}

/-- The compact perturbation
$K = (M_V - I) \circ \iota \circ (-\Delta + 1)^{-1} : \mathcal{B}^s([0, 1]^d) \to
\mathcal{B}^s([0, 1]^d)$ satisfying $H_{\mathcal{B}} (-\Delta + 1)^{-1} = I + K$. -/
private def schrodingerCompactPerturbation (d : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) :
    SpectralBarron d s →L[ℝ] SpectralBarron d s :=
  (SpectralBarron.mulLeft hs V - ContinuousLinearMap.id ℝ (SpectralBarron d s)).comp
    ((SpectralBarron.embed d hs (by linarith : s ≤ s + 2)).comp
      (SpectralBarron.helmholtzInv d hs 1 zero_lt_one))

private lemma barronSchrodingerOp_comp_helmholtzInv {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) :
    (barronSchrodingerOp d hs V).comp (SpectralBarron.helmholtzInv d hs 1 zero_lt_one) =
      1 + schrodingerCompactPerturbation d hs V := by
  ext f k
  have hhelm := congrArg (fun g : SpectralBarron d s ↦ g.coeff k)
    (SpectralBarron.negLaplacian_add_smul_helmholtzInv hs 1 zero_lt_one f)
  simp only [add_apply, smul_apply,
    SpectralBarron.coeff_add, SpectralBarron.coeff_smul, one_mul] at hhelm
  simp only [barronSchrodingerOp_def, schrodingerCompactPerturbation,
    ContinuousLinearMap.comp_apply, add_apply,
    sub_apply, one_apply_eq_self,
    ContinuousLinearMap.id_apply, SpectralBarron.coeff_add, SpectralBarron.coeff_sub]
  linarith

private lemma isCompactOperator_schrodingerCompactPerturbation {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) :
    IsCompactOperator (schrodingerCompactPerturbation d hs V) := by
  have hE : IsCompactOperator (SpectralBarron.embed d hs (by linarith : s ≤ s + 2)) :=
    SpectralBarron.isCompactOperator_embed d hs (by linarith : s < s + 2)
  exact (hE.comp_clm (SpectralBarron.helmholtzInv d hs 1 zero_lt_one)).clm_comp
    (SpectralBarron.mulLeft hs V - ContinuousLinearMap.id ℝ (SpectralBarron d s))

private lemma isUnit_one_add_schrodingerCompactPerturbation {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    IsUnit ((1 : SpectralBarron d s →L[ℝ] SpectralBarron d s) +
      schrodingerCompactPerturbation d hs V) := by
  let K := schrodingerCompactPerturbation d hs V
  have hK_cpt : IsCompactOperator (-K) :=
    (isCompactOperator_schrodingerCompactPerturbation hs V).neg
  have hnot_eig : ¬ Module.End.HasEigenvalue
      ((-K : SpectralBarron d s →L[ℝ] SpectralBarron d s) :
        Module.End ℝ (SpectralBarron d s)) (1 : ℝ) := by
    intro heig
    obtain ⟨f, hf⟩ := heig.exists_hasEigenvector
    have hf_eq : ((1 : SpectralBarron d s →L[ℝ] SpectralBarron d s) +
        schrodingerCompactPerturbation d hs V) f = 0 := by
      have h1 : (-K) f = (1 : ℝ) • f := hf.apply_eq_smul
      rw [neg_apply, one_smul] at h1
      change f + K f = 0
      rw [← neg_add_cancel (K f), h1]
    have hHf0 : barronSchrodingerOp d hs V (SpectralBarron.helmholtzInv d hs 1 zero_lt_one f) =
        0 := by
      have h := DFunLike.congr_fun (barronSchrodingerOp_comp_helmholtzInv hs V) f
      rw [ContinuousLinearMap.comp_apply] at h
      exact h.trans hf_eq
    have hH0 : SpectralBarron.helmholtzInv d hs 1 zero_lt_one f = 0 :=
      barronSchrodingerOp_injective hs hV_min hV_lower (hHf0.trans (map_zero _).symm)
    have hf0 : f = 0 := by
      rw [← SpectralBarron.negLaplacian_add_smul_helmholtzInv hs 1 zero_lt_one f, hH0, map_zero]
    exact hf.2 hf0
  have hres : (1 : ℝ) ∈ resolventSet ℝ (-K) :=
    (hK_cpt.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hnot_eig
  rw [spectrum.mem_resolventSet_iff, map_one, sub_neg_eq_add] at hres
  exact hres

/-- **Bounded Barron Schrödinger inverse**: for $s \ge 0$ and $V \in \mathcal{B}^s([0, 1]^d)$ with
$V \ge V_{\min} > 0$ on $[0, 1]^d$, the bounded linear map
$T_{\mathcal{B}} = (-\Delta + V)^{-1} : \mathcal{B}^s([0, 1]^d) \to
\mathcal{B}^{s + 2}([0, 1]^d)$. -/
def barronSchrodingerInv (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    SpectralBarron d s →L[ℝ] SpectralBarron d (s + 2) :=
  (SpectralBarron.helmholtzInv d hs 1 zero_lt_one).comp
    ((isUnit_one_add_schrodingerCompactPerturbation hs V hV_min hV_lower).unit⁻¹).val

/-- Right-inverse identity:
`barronSchrodingerOp d hs V (barronSchrodingerInv d hs V hV_min hV_lower f) = f`. -/
@[simp, grind =]
theorem barronSchrodingerOp_barronSchrodingerInv {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    (f : SpectralBarron d s) :
    barronSchrodingerOp d hs V (barronSchrodingerInv d hs V hV_min hV_lower f) = f := by
  let U := (isUnit_one_add_schrodingerCompactPerturbation hs V hV_min hV_lower).unit
  change ((barronSchrodingerOp d hs V).comp
      (SpectralBarron.helmholtzInv d hs 1 zero_lt_one)).comp (U⁻¹).val f = f
  rw [barronSchrodingerOp_comp_helmholtzInv hs V]
  have hU : (1 : SpectralBarron d s →L[ℝ] SpectralBarron d s) +
      schrodingerCompactPerturbation d hs V = U.val :=
    (isUnit_one_add_schrodingerCompactPerturbation hs V hV_min hV_lower).unit_spec.symm
  rw [hU]
  change (U.val * (U⁻¹).val) f = f
  rw [Units.mul_inv]
  rfl

/-- Left-inverse identity:
`barronSchrodingerInv d hs V hV_min hV_lower (barronSchrodingerOp d hs V u) = u`. -/
@[simp, grind =]
theorem barronSchrodingerInv_barronSchrodingerOp {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    (u : SpectralBarron d (s + 2)) :
    barronSchrodingerInv d hs V hV_min hV_lower (barronSchrodingerOp d hs V u) = u :=
  barronSchrodingerOp_injective hs hV_min hV_lower
    (barronSchrodingerOp_barronSchrodingerInv hs V hV_min hV_lower _)

/-- Intertwining of `barronSchrodingerInv` with the $H^1$-resolvent `schrodingerInvW1p`. -/
theorem toW1p_barronSchrodingerInv_eq_schrodingerInvW1p {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    (f : SpectralBarron d s) :
    SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2)
        (barronSchrodingerInv d hs V hV_min hV_lower f) =
      schrodingerInvW1p d V.eval (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower) (SpectralBarron.toL2 d s f) := by
  refine eq_schrodingerInvW1p (memLp_barron_eval V) hV_min (ae_lower_of_barron_lower hV_lower)
    fun v ↦ ?_
  rw [schrodingerForm_toW1p_eq_inner_barronSchrodingerOp hs V _ v,
    barronSchrodingerOp_barronSchrodingerInv]

/-- Intertwining of `barronSchrodingerInv` with the $L^2$-resolvent `schrodingerInvL2`. -/
theorem toL2_barronSchrodingerInv_eq_schrodingerInvL2 {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    (f : SpectralBarron d s) :
    SpectralBarron.toL2 d (s + 2) (barronSchrodingerInv d hs V hV_min hV_lower f) =
      schrodingerInvL2 d V.eval (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower) (SpectralBarron.toL2 d s f) := by
  rw [schrodingerInvL2_apply,
    ← toW1p_barronSchrodingerInv_eq_schrodingerInvW1p hs V hV_min hV_lower,
    SpectralBarron.value_toW1p]

end BarronInverse

/-! ### Part 3: Compactness of the self-operator `barronSchrodingerInvSelf` -/

section CompactSelfOperator

variable {d : ℕ}

/-- The spectral Barron Schrödinger resolvent viewed as an endomorphism
$S_{\mathcal{B}} : \mathcal{B}^s([0, 1]^d) \to \mathcal{B}^s([0, 1]^d)$. -/
def barronSchrodingerInvSelf (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    SpectralBarron d s →L[ℝ] SpectralBarron d s :=
  (SpectralBarron.embed d hs (by linarith : s ≤ s + 2)).comp
    (barronSchrodingerInv d hs V hV_min hV_lower)

/-- Definitional expansion of `barronSchrodingerInvSelf`. -/
lemma barronSchrodingerInvSelf_def (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    barronSchrodingerInvSelf d hs V hV_min hV_lower =
      (SpectralBarron.embed d hs (by linarith : s ≤ s + 2)).comp
        (barronSchrodingerInv d hs V hV_min hV_lower) := by
  rfl

/-- **Compactness of `barronSchrodingerInvSelf`**. -/
theorem isCompactOperator_barronSchrodingerInvSelf {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    IsCompactOperator (barronSchrodingerInvSelf d hs V hV_min hV_lower) :=
  (SpectralBarron.isCompactOperator_embed d hs (by linarith : s < s + 2)).comp_clm _

/-- Intertwining of `barronSchrodingerInvSelf` with `schrodingerInvL2` via `SpectralBarron.toL2`. -/
theorem toL2_barronSchrodingerInvSelf {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    (f : SpectralBarron d s) :
    SpectralBarron.toL2 d s (barronSchrodingerInvSelf d hs V hV_min hV_lower f) =
      schrodingerInvL2 d V.eval (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower) (SpectralBarron.toL2 d s f) := by
  rw [barronSchrodingerInvSelf_def, ContinuousLinearMap.comp_apply, toL2_embed,
    toL2_barronSchrodingerInv_eq_schrodingerInvL2]

end CompactSelfOperator

/-! ### Part 4: Strong positivity via Stampacchia and the strong minimum principle -/

section StrongPositivity

variable {d : ℕ}

/-- Nonnegativity preservation of `barronSchrodingerInv`: if $f \in K_s$, then
$(T_{\mathcal{B}} f)(x) \ge 0$ for all $x \in [0, 1]^d$. -/
theorem eval_barronSchrodingerInv_nonneg {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    {f : SpectralBarron d s} (hf : f ∈ SpectralBarron.nonnegCone d s) :
    ∀ x ∈ SpectralBarron.unitClosedCube d,
      0 ≤ (barronSchrodingerInv d hs V hV_min hV_lower f).eval x := by
  have hf_l2 : (0 : L2Cube d) ≤ SpectralBarron.toL2 d s f := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [SpectralBarron.coeFn_toL2 f] with x hx
    rw [Pi.zero_apply, hx]
    exact eval_ge_of_forall_unitClosedCube (SpectralBarron.mem_nonnegCone_iff.mp hf) x
  have hu_l2 :
      (0 : L2Cube d) ≤
        SpectralBarron.toL2 d (s + 2) (barronSchrodingerInv d hs V hV_min hV_lower f) := by
    rw [toL2_barronSchrodingerInv_eq_schrodingerInvL2]
    exact schrodingerInvL2_nonneg (memLp_barron_eval V) hV_min
      (ae_lower_of_barron_lower hV_lower) hf_l2
  exact eval_nonneg_on_unitClosedCube_of_toL2_nonneg hu_l2

/-- **Strict positivity of `barronSchrodingerInv`**: if $f \in K_s$ is nonzero, then
$(T_{\mathcal{B}} f)(x) > 0$ at every $x \in [0, 1]^d$. -/
theorem eval_barronSchrodingerInv_pos {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    {f : SpectralBarron d s} (hf : f ∈ SpectralBarron.nonnegCone d s) (hf0 : f ≠ 0) :
    ∀ x ∈ SpectralBarron.unitClosedCube d,
      0 < (barronSchrodingerInv d hs V hV_min hV_lower f).eval x := by
  set u : SpectralBarron d (s + 2) := barronSchrodingerInv d hs V hV_min hV_lower f
  have hu_nonneg_cube : ∀ y ∈ SpectralBarron.unitClosedCube d, 0 ≤ u.eval y :=
    eval_barronSchrodingerInv_nonneg hs V hV_min hV_lower hf
  have hu_nonneg : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ u.eval y :=
    eval_ge_of_forall_unitClosedCube hu_nonneg_cube
  have hV_nonneg : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ V.eval y := fun y ↦
    hV_min.le.trans (eval_ge_of_forall_unitClosedCube hV_lower y)
  have hf_nonneg : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ f.eval y :=
    eval_ge_of_forall_unitClosedCube (SpectralBarron.mem_nonnegCone_iff.mp hf)
  have hsuper : ∀ y : EuclideanSpace ℝ (Fin d),
      Δ u.eval y + fderiv ℝ u.eval y (0 : EuclideanSpace ℝ (Fin d)) ≤
        V.eval y * u.eval y := by
    intro y
    have hpde := congrArg (fun g : SpectralBarron d s ↦ g.eval y)
      (barronSchrodingerOp_barronSchrodingerInv hs V hV_min hV_lower f)
    rw [eval_barronSchrodingerOp] at hpde
    rw [map_zero, add_zero]
    linarith [hf_nonneg y]
  intro p hp
  by_contra hle
  push Not at hle
  have hconst : EqOn u.eval (Function.const _ (u.eval p)) Set.univ :=
    TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
      (b := fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (c := V.eval)
      isOpen_univ (mem_univ p) isPreconnected_univ
      (fun x _ ↦ (SpectralBarron.contDiff_two_eval (by linarith) u).contDiffAt)
      (fun x _ ↦ hV_nonneg x)
      (fun _ _ ↦ isBoundedUnder_of
        ⟨‖V‖, fun x ↦ (abs_le.mp (SpectralBarron.abs_eval_le_norm V x)).2⟩)
      (fun _ _ ↦ isBoundedUnder_const)
      (fun x _ ↦ hsuper x)
      hle
      (fun x _ ↦ (hu_nonneg x).trans' hle)
  have hup0 : u.eval p = 0 := le_antisymm hle (hu_nonneg p)
  have hu0 : u = 0 := SpectralBarron.eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by
    rw [SpectralBarron.eval_zero, hconst (mem_univ x), Function.const_apply, hup0]
  have hf_eq0 : f = 0 := by
    rw [← barronSchrodingerOp_barronSchrodingerInv hs V hV_min hV_lower f]
    change barronSchrodingerOp d hs V u = 0
    rw [hu0, map_zero]
  exact hf0 hf_eq0

/-- **Strong positivity of `barronSchrodingerInvSelf`**: for every nonzero $f \in K_s$,
$S_{\mathcal{B}} f \in \mathrm{int}(K_s)$. -/
theorem isStronglyPositiveOp_barronSchrodingerInvSelf {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    IsStronglyPositiveOp (SpectralBarron.nonnegCone d s)
      (barronSchrodingerInvSelf d hs V hV_min hV_lower) := by
  intro f hf hf0
  refine SpectralBarron.mem_interior_nonnegCone_of_pos fun x hx ↦ ?_
  rw [barronSchrodingerInvSelf_def, ContinuousLinearMap.comp_apply, SpectralBarron.eval_embed]
  exact eval_barronSchrodingerInv_pos hs V hV_min hV_lower hf hf0 x hx

end StrongPositivity

/-! ### Part 5: Ground-state regularity and uniqueness -/

section GroundStateRegularity

variable {d : ℕ}

/-- For any continuous linear operator `T` on a real normed space `E`, if `‖T‖` is a real
eigenvalue of `T`, then `gelfandRadius T = ‖T‖`. -/
private lemma gelfandRadius_eq_norm_of_hasEigenvector_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {w : E} (hw0 : w ≠ 0) (hTw : T w = ‖T‖ • w) :
    gelfandRadius T = ‖T‖ := by
  have hwC0 : TauCeti.Complexification.ofReal w ≠ 0 := fun h0 ↦
    hw0 (by simpa using congrArg TauCeti.Complexification.re h0)
  have hTwC : T.complexify (TauCeti.Complexification.ofReal w) =
      (‖T‖ : ℂ) • TauCeti.Complexification.ofReal w := by
    rw [ContinuousLinearMap.complexify_ofReal, hTw]
    ext <;> simp
  have hge : ‖T‖ ≤ gelfandRadius T := by
    have h := ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hwC0 hTwC
    simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg T)] using h
  exact le_antisymm (gelfandRadius_le_norm T) hge

/-- The Gelfand spectral radius of `schrodingerInvL2` equals its operator norm. -/
theorem gelfandRadius_schrodingerInvL2_eq_norm {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume.restrict (SpectralBarron.unitOpenCube d))) {V_min : ℝ}
    (hV_min : 0 < V_min)
    (hV_lower : ∀ᵐ x ∂volume.restrict (SpectralBarron.unitOpenCube d), V_min ≤ V x) :
    gelfandRadius (schrodingerInvL2 d V hV hV_min hV_lower) =
      ‖schrodingerInvL2 d V hV hV_min hV_lower‖ := by
  let J : H1Cube d →L[ℝ] L2Cube d :=
    TauCeti.W1p.valueL (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)
  have hcoerc := isCoercive_schrodingerForm hV hV_min hV_lower
  obtain ⟨u, hu0, heq⟩ :=
    hcoerc.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner
      (isCompactOperator_valueL_unitOpenCube d) (schrodingerForm_symm V hV)
      (valueL_unitOpenCube_ne_zero d)
  have heig : Module.End.HasEigenvector
      (schrodingerInvL2 d V hV hV_min hV_lower : L2Cube d →ₗ[ℝ] L2Cube d)
      ‖schrodingerInvL2 d V hV hV_min hV_lower‖
      (‖schrodingerInvL2 d V hV hV_min hV_lower‖⁻¹ • J u) := by
    rw [schrodingerInvL2_def]
    have h := hcoerc.hasEigenvector_formSolutionOperator J hu0 heq
    rwa [inv_inv] at h
  exact gelfandRadius_eq_norm_of_hasEigenvector_norm heig.2 heig.apply_eq_smul

/-- The Gelfand spectral radius of `barronSchrodingerInvSelf` coincides with
`‖schrodingerInvL2‖`. -/
theorem gelfandRadius_barronSchrodingerInvSelf_eq_norm {s : ℝ} (hs : 0 ≤ s)
    (V : SpectralBarron d s) {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    gelfandRadius (barronSchrodingerInvSelf d hs V hV_min hV_lower) =
      ‖schrodingerInvL2 d V.eval (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower)‖ := by
  have hEq :
      gelfandRadius
          (schrodingerInvL2 d V.eval (memLp_barron_eval V) hV_min
            (ae_lower_of_barron_lower hV_lower)) =
        gelfandRadius (barronSchrodingerInvSelf d hs V hV_min hV_lower) :=
    ContinuousLinearMap.gelfandRadius_eq_of_intertwine_denseRange (E := L2Cube d)
      (ι := (SpectralBarron.toL2 d s).toLinearMap)
      SpectralBarron.toL2_injective
      (SpectralBarron.dense_range_toL2 d s)
      (isCompactOperator_schrodingerInvL2 (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower))
      (isCompactOperator_barronSchrodingerInvSelf hs V hV_min hV_lower)
      (fun x ↦ (toL2_barronSchrodingerInvSelf hs V hV_min hV_lower x).symm)
  rw [← hEq, gelfandRadius_schrodingerInvL2_eq_norm]

/-- If the second generalized eigenspace collapses to the eigenspace, every generalized eigenspace
of finite index collapses to the eigenspace. -/
private lemma genEigenspace_le_eigenspace_of_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (r : ℝ)
    (hgen2 : Module.End.genEigenspace f r 2 = Module.End.eigenspace f r) (n : ℕ) :
    Module.End.genEigenspace f r n ≤ Module.End.eigenspace f r := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Module.End.genEigenspace_zero]
    exact bot_le
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Module.End.eigenspace_def]
    · intro w hw
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_succ,
        mul_apply_eq_comp] at hw
      have hstep1 : (f - r • (1 : Module.End ℝ E)) w ∈ Module.End.eigenspace f r :=
        ih (Module.End.mem_genEigenspace_nat.mpr hw)
      have hw2 : w ∈ Module.End.genEigenspace f r ((2 : ℕ) : ℕ∞) := by
        rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, sq, mul_apply_eq_comp]
        exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hstep1)
      exact hgen2 ▸ hw2

/-- Abstract eigenspace simplicity transfer: if `T_F` on a real Banach space `F` is compact with
`eigenspace T_F r = span {u₀}` and `genEigenspace T_F r 2 = eigenspace T_F r` (`r > 0`), and
`ι : F →L[ℝ] H` has dense range in a real Hilbert space `H` intertwining `T_F` with a
symmetric operator `T_H : H →L[ℝ] H`, then for any normalized `vStar = c₀ • ι u₀`
(`‖vStar‖ = 1`), `eigenspace (T_H : H →ₗ[ℝ] H) r` is `1`-dimensional and spanned by
`vStar`. -/
private lemma eigenspace_eq_span_of_intertwine_symmetric {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : F →L[ℝ] H} (hdense : Dense (Set.range ι)) {T_F : F →L[ℝ] F} {T_H : H →L[ℝ] H}
    (hTF_cpt : IsCompactOperator T_F) (hcomm : ∀ x : F, ι (T_F x) = T_H (ι x))
    (hsym : ∀ w z : H, ⟪T_H w, z⟫_ℝ = ⟪w, T_H z⟫_ℝ) {r : ℝ} (hr : 0 < r)
    {u₀ : F} (hu₀ : T_F u₀ = r • u₀)
    (hspan_F : ∀ x : F, T_F x = r • x → ∃ α : ℝ, x = α • u₀)
    (hgen2 : Module.End.genEigenspace (T_F : F →ₗ[ℝ] F) r 2 =
      Module.End.eigenspace (T_F : F →ₗ[ℝ] F) r)
    {vStar : H} {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (hvStar : vStar = c₀ • ι u₀)
    (hnorm : ‖vStar‖ = 1) :
    T_H vStar = r • vStar ∧
      Module.End.eigenspace (T_H : H →ₗ[ℝ] H) r = Submodule.span ℝ {vStar} ∧
      Module.finrank ℝ (Module.End.eigenspace (T_H : H →ₗ[ℝ] H) r) = 1 := by
  have hTH_vStar : T_H vStar = r • vStar := by
    rw [hvStar, map_smul, ← hcomm u₀, hu₀, map_smul, smul_comm]
  obtain ⟨p, hp_stable, hp_compl⟩ := hTF_cpt.exists_stable_ker_range_pow_sub_smul hr.ne'
  let B : F →ₗ[ℝ] F := (T_F - r • (1 : F →L[ℝ] F) : F →L[ℝ] F)
  have hcod_p : Codisjoint (LinearMap.ker (B ^ p)) (LinearMap.range B) := by
    refine hp_compl.isCompl.codisjoint.mono_right ?_
    have hle : LinearMap.range (B ^ max p 1) ≤ LinearMap.range (B ^ 1) :=
      B.iterateRange.monotone (le_max_right p 1)
    rw [(hp_stable (max p 1) (le_max_left p 1)).2, pow_one] at hle
    exact hle
  have hker_le : LinearMap.ker (B ^ p) ≤ Module.End.eigenspace (T_F : F →ₗ[ℝ] F) r := by
    intro x hx
    have hmem : x ∈ Module.End.genEigenspace (T_F : F →ₗ[ℝ] F) r p :=
      Module.End.mem_genEigenspace_nat.mpr hx
    exact genEigenspace_le_eigenspace_of_two (T_F : F →ₗ[ℝ] F) r hgen2 p hmem
  have hsup_top :
      Module.End.eigenspace (T_F : F →ₗ[ℝ] F) r ⊔ LinearMap.range B = ⊤ :=
    codisjoint_iff.mp (hcod_p.mono_left hker_le)
  have hH_span : ∀ w : H, T_H w = r • w → ∃ c : ℝ, w = c • vStar := by
    intro w hw
    set c : ℝ := ⟪w, vStar⟫_ℝ
    set w' : H := w - c • vStar
    have hTw' : T_H w' = r • w' := by
      dsimp only [w']
      rw [map_sub, map_smul, hw, hTH_vStar, smul_sub, smul_comm]
    have horth_vStar : ⟪w', vStar⟫_ℝ = 0 := by
      dsimp only [w', c]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnorm,
        one_pow, mul_one, sub_self]
    have horth_u₀ : ⟪w', ι u₀⟫_ℝ = 0 := by
      have h1 : ⟪w', c₀ • ι u₀⟫_ℝ = 0 := hvStar ▸ horth_vStar
      rw [inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc₀
    have horth_F : ∀ x : F, ⟪w', ι x⟫_ℝ = 0 := by
      intro x
      have hx : x ∈ Module.End.eigenspace (T_F : F →ₗ[ℝ] F) r ⊔ LinearMap.range B :=
        hsup_top.symm ▸ Submodule.mem_top
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨α, rfl⟩ := hspan_F x₁ (Module.End.mem_eigenspace_iff.mp hx₁)
      obtain ⟨y, rfl⟩ := hx₂
      rw [map_add, inner_add_right, map_smul, inner_smul_right, horth_u₀, mul_zero, zero_add]
      change ⟪w', ι (T_F y - r • y)⟫_ℝ = 0
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hcomm y, ← hsym w' (ι y), hTw',
        inner_smul_left, RCLike.conj_to_real, sub_self]
    have horth_all : ∀ z : H, ⟪w', z⟫_ℝ = 0 := by
      have hclosed : IsClosed {z : H | ⟪w', z⟫_ℝ = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      have hsub : Set.range ι ⊆ {z : H | ⟪w', z⟫_ℝ = 0} := by
        rintro _ ⟨x, rfl⟩; exact horth_F x
      have huniv : {z : H | ⟪w', z⟫_ℝ = 0} = Set.univ :=
        Set.eq_univ_of_subset (closure_minimal hsub hclosed) hdense.closure_eq
      intro z
      have hz : z ∈ {y : H | ⟪w', y⟫_ℝ = 0} := huniv.symm ▸ mem_univ z
      exact hz
    exact ⟨c, sub_eq_zero.mp (inner_self_eq_zero.mp (horth_all w'))⟩
  have heig_H : Module.End.eigenspace (T_H : H →ₗ[ℝ] H) r = Submodule.span ℝ {vStar} := by
    ext w
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    refine ⟨fun hw ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hH_span w hw
      exact ⟨c, hc.symm⟩
    · rw [← hc]
      change T_H (c • vStar) = r • (c • vStar)
      rw [map_smul, hTH_vStar, smul_comm]
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  exact ⟨hTH_vStar, heig_H, heig_H ▸ finrank_span_singleton hvStar_ne⟩

/-- Every weak $H^1((0, 1)^d)$ eigenfunction solving $a_V(w, v) = r^{-1} \langle w, v \rangle$
is a scalar multiple of `toW1p uStar` once the $L^2$-eigenspace of `S_L2` at `r` is spanned by
`toL2 uStar`. -/
private lemma weak_groundState_eq_smul_toW1p {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    {r : ℝ} (hr_pos : 0 < r) {uStar : SpectralBarron d (s + 2)}
    (heig_L2 :
      Module.End.eigenspace
          (schrodingerInvL2 d V.eval (memLp_barron_eval V) hV_min
            (ae_lower_of_barron_lower hV_lower) : L2Cube d →ₗ[ℝ] L2Cube d) r =
        Submodule.span ℝ {SpectralBarron.toL2 d (s + 2) uStar})
    (w : H1Cube d)
    (hw : ∀ v : H1Cube d,
      schrodingerForm d V.eval (memLp_barron_eval V) w v =
        r⁻¹ * ⟪(TauCeti.W1p.value w : L2Cube d), (TauCeti.W1p.value v : L2Cube d)⟫_ℝ) :
    ∃ c : ℝ, w = c • SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) uStar := by
  let S_L2 := schrodingerInvL2 d V.eval (memLp_barron_eval V) hV_min
    (ae_lower_of_barron_lower hV_lower)
  let wVal : L2Cube d := TauCeti.W1p.value w
  have hw_sol : w = schrodingerInvW1p d V.eval (memLp_barron_eval V) hV_min
      (ae_lower_of_barron_lower hV_lower) (r⁻¹ • wVal) := by
    refine eq_schrodingerInvW1p (memLp_barron_eval V) hV_min
      (ae_lower_of_barron_lower hV_lower) fun v ↦ ?_
    let vVal : L2Cube d := TauCeti.W1p.value v
    change schrodingerForm d V.eval (memLp_barron_eval V) w v = ⟪r⁻¹ • wVal, vVal⟫_ℝ
    rw [real_inner_smul_left]
    exact hw v
  have hSw : wVal ∈ Module.End.eigenspace (S_L2 : L2Cube d →ₗ[ℝ] L2Cube d) r := by
    rw [Module.End.mem_eigenspace_iff]
    have h1 : S_L2 (r⁻¹ • wVal) = wVal := by
      rw [schrodingerInvL2_apply, ← hw_sol]
    rw [ContinuousLinearMap.map_smul] at h1
    have h2 : r • (r⁻¹ • S_L2 wVal) = r • wVal :=
      congrArg (fun z : L2Cube d ↦ r • z) h1
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul] at h2
    exact h2
  rw [heig_L2, Submodule.mem_span_singleton] at hSw
  obtain ⟨c, hc⟩ := hSw
  refine ⟨c, TauCeti.W1p.ext_value ?_⟩
  change wVal = TauCeti.W1p.value (c • SpectralBarron.toW1p d (by linarith) uStar)
  rw [← hc, ← TauCeti.W1p.valueL_apply, ContinuousLinearMap.map_smul, TauCeti.W1p.valueL_apply,
    SpectralBarron.value_toW1p]
  rfl

/-- Construct normalized strictly positive spectral Barron ground state from a Krein–Rutman
interior eigenvector `u₀`. -/
private lemma construct_uStar_from_kreinRutman {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x)
    {r : ℝ} (hr_pos : 0 < r) {u₀ : SpectralBarron d s}
    (hu₀_int : u₀ ∈ interior (SpectralBarron.nonnegCone d s))
    (hSBu₀ : barronSchrodingerInvSelf d hs V hV_min hV_lower u₀ = r • u₀) :
    ∃ (uStar : SpectralBarron d (s + 2)) (c₀ : ℝ),
      c₀ ≠ 0 ∧
      SpectralBarron.toL2 d (s + 2) uStar = c₀ • SpectralBarron.toL2 d s u₀ ∧
      ‖SpectralBarron.toL2 d (s + 2) uStar‖ = 1 ∧
      (∀ x ∈ SpectralBarron.unitClosedCube d, 0 < uStar.eval x) ∧
      barronSchrodingerOp d hs V uStar =
        r⁻¹ • SpectralBarron.embed d hs (by linarith : s ≤ s + 2) uStar := by
  have hu₀K : u₀ ∈ SpectralBarron.nonnegCone d s := interior_subset hu₀_int
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
    (SpectralBarron.isProperConvexCone_nonnegCone d s).zero_notMem_interior (h0 ▸ hu₀_int)
  have hl2_ne : SpectralBarron.toL2 d s u₀ ≠ 0 := fun h0 ↦
    hu₀_ne (SpectralBarron.toL2_injective (h0.trans (map_zero _).symm))
  set cn : ℝ := ‖SpectralBarron.toL2 d s u₀‖
  have hcn_pos : 0 < cn := norm_pos_iff.mpr hl2_ne
  set uStar : SpectralBarron d (s + 2) :=
    (r⁻¹ * cn⁻¹) • barronSchrodingerInv d hs V hV_min hV_lower u₀
  have hembed_uStar :
      SpectralBarron.embed d hs (by linarith : s ≤ s + 2) uStar = cn⁻¹ • u₀ := by
    change SpectralBarron.embed d hs (by linarith)
        ((r⁻¹ * cn⁻¹) • barronSchrodingerInv d hs V hV_min hV_lower u₀) = cn⁻¹ • u₀
    rw [map_smul]
    change (r⁻¹ * cn⁻¹) • barronSchrodingerInvSelf d hs V hV_min hV_lower u₀ =
      cn⁻¹ • u₀
    rw [hSBu₀, smul_smul]
    have hcancel : r⁻¹ * cn⁻¹ * r = cn⁻¹ := by field_simp [hr_pos.ne']
    rw [hcancel]
  have htoL2_uStar :
      SpectralBarron.toL2 d (s + 2) uStar = cn⁻¹ • SpectralBarron.toL2 d s u₀ := by
    rw [← toL2_embed hs (by linarith : s ≤ s + 2) uStar, hembed_uStar,
      ContinuousLinearMap.map_smul]
  have hnorm_uStar : ‖SpectralBarron.toL2 d (s + 2) uStar‖ = 1 := by
    rw [htoL2_uStar, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcn_pos.le),
      inv_mul_cancel₀ hcn_pos.ne']
  have hpos_uStar : ∀ x ∈ SpectralBarron.unitClosedCube d, 0 < uStar.eval x := fun x hx ↦ by
    change 0 < ((r⁻¹ * cn⁻¹) • barronSchrodingerInv d hs V hV_min hV_lower u₀).eval x
    rw [SpectralBarron.eval_smul]
    exact mul_pos (mul_pos (inv_pos.mpr hr_pos) (inv_pos.mpr hcn_pos))
      (eval_barronSchrodingerInv_pos hs V hV_min hV_lower hu₀K hu₀_ne x hx)
  have hpde_uStar :
      barronSchrodingerOp d hs V uStar =
        r⁻¹ • SpectralBarron.embed d hs (by linarith : s ≤ s + 2) uStar := by
    change barronSchrodingerOp d hs V
        ((r⁻¹ * cn⁻¹) • barronSchrodingerInv d hs V hV_min hV_lower u₀) = _
    rw [map_smul, barronSchrodingerOp_barronSchrodingerInv, hembed_uStar, smul_smul]
  exact ⟨uStar, cn⁻¹, inv_ne_zero hcn_pos.ne', htoL2_uStar, hnorm_uStar,
    hpos_uStar, hpde_uStar⟩

/-- **Spectral Barron ground-state regularity on $(0, 1)^d$**:
for every $d \in \mathbb{N}$, $s \ge 0$, and $V \in \mathcal{B}^s([0, 1]^d)$ with
$V \ge V_{\min} > 0$ on $[0, 1]^d$:

* the spectral radius $r = \|S_V\| > 0$ equals both `gelfandRadius (barronSchrodingerInvSelf ...)`
  and `gelfandRadius (schrodingerInvL2 ...)`;
* there exists a normalized strictly positive ground state
  $u^\star \in \mathcal{B}^{s + 2}([0, 1]^d)$ with $\|u^\star\|_{L^2((0, 1)^d)} = 1$,
  $u^\star(x) > 0$ for all $x \in [0, 1]^d$, $H_{\mathcal{B}} u^\star = \lambda_0 u^\star$
  ($\lambda_0 = r^{-1}$), and $S_V u^\star = r u^\star$;
* the $L^2$-ground-state eigenspace `eigenspace S_V r` is $1$-dimensional and spanned by
  `toL2 d (s + 2) uStar`;
* every weak $H^1((0, 1)^d)$ ground state $w$ solving $a_V(w, v) = \lambda_0 \langle w, v \rangle$
  for all $v \in H^1((0, 1)^d)$ is a scalar multiple of `toW1p uStar` (hence lies in
  $\mathcal{B}^{s + 2}([0, 1]^d)$). -/
theorem exists_barron_groundState_regularity {s : ℝ} (hs : 0 ≤ s) (V : SpectralBarron d s)
    {V_min : ℝ} (hV_min : 0 < V_min)
    (hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube d, V_min ≤ V.eval x) :
    let S_L2 := schrodingerInvL2 d V.eval (memLp_barron_eval V) hV_min
      (ae_lower_of_barron_lower hV_lower)
    let S_B := barronSchrodingerInvSelf d hs V hV_min hV_lower
    let r := ‖S_L2‖
    let lam₀ := r⁻¹
    0 < r ∧ gelfandRadius S_B = r ∧ gelfandRadius S_L2 = r ∧
      ∃ uStar : SpectralBarron d (s + 2),
        ‖SpectralBarron.toL2 d (s + 2) uStar‖ = 1 ∧
        (∀ x ∈ SpectralBarron.unitClosedCube d, 0 < uStar.eval x) ∧
        barronSchrodingerOp d hs V uStar =
          lam₀ • SpectralBarron.embed d hs (by linarith : s ≤ s + 2) uStar ∧
        S_L2 (SpectralBarron.toL2 d (s + 2) uStar) = r • SpectralBarron.toL2 d (s + 2) uStar ∧
        Module.End.eigenspace (S_L2 : L2Cube d →ₗ[ℝ] L2Cube d) r =
          Submodule.span ℝ {SpectralBarron.toL2 d (s + 2) uStar} ∧
        Module.finrank ℝ (Module.End.eigenspace (S_L2 : L2Cube d →ₗ[ℝ] L2Cube d) r) = 1 ∧
        (∀ w : H1Cube d,
          (∀ v : H1Cube d,
            schrodingerForm d V.eval (memLp_barron_eval V) w v =
              lam₀ * ⟪(TauCeti.W1p.value w : L2Cube d),
                (TauCeti.W1p.value v : L2Cube d)⟫_ℝ) →
          ∃ c : ℝ,
            w = c • SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) uStar) := by
  intro S_L2 S_B r lam₀
  have hgr_B : gelfandRadius S_B = r :=
    gelfandRadius_barronSchrodingerInvSelf_eq_norm hs V hV_min hV_lower
  have hgr_L2 : gelfandRadius S_L2 = r :=
    gelfandRadius_schrodingerInvL2_eq_norm (memLp_barron_eval V) hV_min
      (ae_lower_of_barron_lower hV_lower)
  have hS_B_cpt : IsCompactOperator S_B :=
    isCompactOperator_barronSchrodingerInvSelf hs V hV_min hV_lower
  have hS_B_sp : IsStronglyPositiveOp (SpectralBarron.nonnegCone d s) S_B :=
    isStronglyPositiveOp_barronSchrodingerInvSelf hs V hV_min hV_lower
  obtain ⟨hr_pos, ⟨u₀, hu₀_int, hSBu₀, hspan_B, _⟩, _, _, hgen2, _⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive (isSolidCone_nonnegCone d s) hS_B_cpt hS_B_sp
  rw [hgr_B] at hr_pos hSBu₀ hspan_B hgen2
  obtain ⟨uStar, c₀, hc₀, htoL2_uStar, hnorm_uStar, hpos_uStar, hpde_uStar⟩ :=
    construct_uStar_from_kreinRutman hs V hV_min hV_lower hr_pos hu₀_int hSBu₀
  obtain ⟨hSL2_uStar, heig_L2, hfin_L2⟩ :=
    eigenspace_eq_span_of_intertwine_symmetric (H := L2Cube d)
      (SpectralBarron.dense_range_toL2 d s) hS_B_cpt
      (toL2_barronSchrodingerInvSelf hs V hV_min hV_lower)
      (inner_schrodingerInvL2_symm (memLp_barron_eval V) hV_min
        (ae_lower_of_barron_lower hV_lower))
      hr_pos hSBu₀ hspan_B hgen2 hc₀ htoL2_uStar hnorm_uStar
  exact ⟨hr_pos, hgr_B, hgr_L2, uStar, hnorm_uStar, hpos_uStar, hpde_uStar, hSL2_uStar, heig_L2,
    hfin_L2, weak_groundState_eq_smul_toW1p hs V hV_min hV_lower hr_pos heig_L2⟩

/-! ### Concrete `[Nontrivial]` witness: constant potential $V = 1$ on $[0, 1]$ -/

/-- Concrete `[Nontrivial]` witness for `exists_barron_groundState_regularity`: for $d = 1$,
$s = 0$, and constant potential $V = 1 \in \mathcal{B}^0([0, 1])$, `‖schrodingerInvL2‖ = 1`,
$1 \in \mathcal{B}^2([0, 1])$ is the normalized strictly positive ground state with eigenvalue
$\lambda_0 = 1$, and `finrank (eigenspace S_L2 1) = 1`. -/
theorem barronGroundState_const_one_witness :
    let V : SpectralBarron 1 0 := 1
    let hV_lower : ∀ x ∈ SpectralBarron.unitClosedCube 1, (1 : ℝ) ≤ V.eval x :=
      fun x _ ↦ by simp [V]
    let S_L2 := schrodingerInvL2 1 V.eval (memLp_barron_eval V) zero_lt_one
      (ae_lower_of_barron_lower hV_lower)
    ‖S_L2‖ = 1 ∧
      ‖SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2))‖ = 1 ∧
      barronSchrodingerOp 1 le_rfl V (1 : SpectralBarron 1 (0 + 2)) =
        (1 : ℝ) • SpectralBarron.embed 1 le_rfl (by norm_num) (1 : SpectralBarron 1 (0 + 2)) ∧
      S_L2 (SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2))) =
        (1 : ℝ) • SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2)) ∧
      Module.finrank ℝ (Module.End.eigenspace (S_L2 : L2Cube 1 →ₗ[ℝ] L2Cube 1) 1) = 1 := by
  intro V hV_lower S_L2
  have hpde1 : barronSchrodingerOp 1 le_rfl V (1 : SpectralBarron 1 (0 + 2)) =
      (1 : ℝ) • SpectralBarron.embed 1 le_rfl (by norm_num) (1 : SpectralBarron 1 (0 + 2)) := by
    refine SpectralBarron.eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ ?_
    rw [barronSchrodingerOp_def, add_apply, ContinuousLinearMap.comp_apply,
      SpectralBarron.eval_add, SpectralBarron.mulLeft_apply, SpectralBarron.eval_mul,
      SpectralBarron.eval_embed, one_smul, SpectralBarron.eval_embed]
    have hneg0 : SpectralBarron.negLaplacian 1 (le_rfl : (0 : ℝ) ≤ 0)
        (1 : SpectralBarron 1 (0 + 2)) = 0 := SpectralBarron.ext_coeff fun k ↦ by
      rw [SpectralBarron.coeff_negLaplacian, SpectralBarron.coeff_one, SpectralBarron.coeff_zero]
      split_ifs with hk <;> [subst hk; skip] <;> simp
    simp [hneg0, V]
  have hinv1 : barronSchrodingerInv 1 le_rfl V zero_lt_one hV_lower (1 : SpectralBarron 1 0) =
      (1 : SpectralBarron 1 (0 + 2)) := by
    have h1 : barronSchrodingerOp 1 le_rfl V (1 : SpectralBarron 1 (0 + 2)) = 1 := by
      rw [hpde1, one_smul]
      exact SpectralBarron.eq_iff_eqOn_unitClosedCube.mp fun x _ ↦ by simp
    rw [← h1, barronSchrodingerInv_barronSchrodingerOp]
  have hSL2_1 : S_L2 (SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2))) =
      (1 : ℝ) • SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2)) := by
    have heq_l2 : SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2)) =
        SpectralBarron.toL2 1 0 (1 : SpectralBarron 1 0) := by
      apply Lp.ext
      filter_upwards [SpectralBarron.coeFn_toL2 (1 : SpectralBarron 1 (0 + 2)),
        SpectralBarron.coeFn_toL2 (1 : SpectralBarron 1 0)] with x h1 h2
      simp [h1, h2]
    rw [heq_l2, ← toL2_barronSchrodingerInv_eq_schrodingerInvL2 le_rfl V zero_lt_one hV_lower,
      hinv1, one_smul, heq_l2]
  have hnorm1 : ‖SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2))‖ = 1 := by
    have hsq : ‖SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hint : ∫ x in SpectralBarron.unitOpenCube 1,
          ⟪SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2)) x,
            SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2)) x⟫_ℝ =
          ∫ _x in SpectralBarron.unitOpenCube 1, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [SpectralBarron.coeFn_toL2 (1 : SpectralBarron 1 (0 + 2))] with x hx
        simp [hx]
      rw [hint]; simp [Measure.real]
    nlinarith [norm_nonneg (SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2)))]
  have hnormS : ‖S_L2‖ = 1 := le_antisymm
    (by
      simpa only [inv_one] using norm_schrodingerInvL2_le (memLp_barron_eval V) zero_lt_one
        (ae_lower_of_barron_lower hV_lower))
    (by
      have h := S_L2.le_opNorm (SpectralBarron.toL2 1 (0 + 2) (1 : SpectralBarron 1 (0 + 2)))
      rwa [hSL2_1, one_smul, hnorm1, mul_one] at h)
  obtain ⟨_, _, _, _, _, _, _, _, _, hfin, _⟩ :=
    exists_barron_groundState_regularity le_rfl V zero_lt_one hV_lower
  exact ⟨hnormS, hnorm1, hpde1, hSL2_1, hnormS ▸ hfin⟩

end GroundStateRegularity

end TauCeti.PDE
