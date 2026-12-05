module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.SymplecticFloer.NonSqueezing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Clarke Dual Action and the Ekeland–Hofer–Zehnder Capacity

Clarke's dual-action Ekeland–Hofer–Zehnder capacity $c_{\mathrm{EHZ}}(X) \in [0, \infty]$ on
$E \times E$ and $\mathbb{R}^n \times \mathbb{R}^n$, with $h_X$, $X^\circ$,
$\|J_0\|_{X^\circ \to X}$, invariance laws, $c_{\mathrm{EHZ}}(B^{2n}(R)) = \pi R^2$,
$\|J_0\|_{B^{2n}(R)^\circ \to B^{2n}(R)} = R^{-2}$, and $c_{\mathrm{EHZ}}(B^n(1) \times \{0\}) = 0$.

## Main declarations
* `TauCeti.symplecticInner`, `TauCeti.symplecticSupportFun`, `TauCeti.symplecticPolar`,
  `TauCeti.polarSymplecticOpNorm`, `TauCeti.polarSymplecticOpNorm_pos`
* `TauCeti.symplecticLoopAction`, `TauCeti.IsClarkeLoop`, `TauCeti.ehzCapacity`,
  `TauCeti.ehzCapacity_closure`, `TauCeti.ehzCapacity_convexHull`, `TauCeti.ehzCapacity_mono`,
  `TauCeti.ehzCapacity_smul`, `TauCeti.ehzCapacity_image_add_right`,
  `TauCeti.ehzCapacity_preimage_add_right`, `TauCeti.ehzCapacity_image_linearSymplectomorphism`
* `TauCeti.isBounded_symplecticBall`, `TauCeti.symplecticSupportFun_symplecticBall`,
  `TauCeti.ehzCapacity_symplecticBall`, `TauCeti.polarSymplecticOpNorm_symplecticBall`,
  `TauCeti.ehzCapacity_ball_prod_zero_eq_zero`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace TauCeti

section SymplecticInnerAndSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Componentwise real inner product $\langle u_1, v_1 \rangle + \langle u_2, v_2 \rangle$. -/
def symplecticInner (u v : E × E) : ℝ := ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ

/-- Definitional unfolding of `symplecticInner`. -/
theorem symplecticInner_def (u v : E × E) :
    symplecticInner u v = ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ := (rfl)

@[simp, grind =] theorem symplecticInner_apply (u v : E × E) :
    symplecticInner u v = ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ := (rfl)

/-- `symplecticInner` is symmetric. -/
theorem symplecticInner_comm (u v : E × E) : symplecticInner u v = symplecticInner v u := by
  simp only [symplecticInner_apply, real_inner_comm]

/-- Left additivity of `symplecticInner`. -/
theorem symplecticInner_add_left (u₁ u₂ v : E × E) :
    symplecticInner (u₁ + u₂) v = symplecticInner u₁ v + symplecticInner u₂ v := by
  simp only [symplecticInner_apply, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

/-- Right additivity of `symplecticInner`. -/
theorem symplecticInner_add_right (u v₁ v₂ : E × E) :
    symplecticInner u (v₁ + v₂) = symplecticInner u v₁ + symplecticInner u v₂ := by
  simp only [symplecticInner_apply, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

/-- Left scalar linearity of `symplecticInner`. -/
theorem symplecticInner_smul_left (c : ℝ) (u v : E × E) :
    symplecticInner (c • u) v = c * symplecticInner u v := by
  simp only [symplecticInner_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]; ring

/-- Right scalar linearity of `symplecticInner`. -/
theorem symplecticInner_smul_right (u : E × E) (c : ℝ) (v : E × E) :
    symplecticInner u (c • v) = c * symplecticInner u v := by
  simp only [symplecticInner_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right]; ring

/-- Left negation law for `symplecticInner`. -/
theorem symplecticInner_neg_left (u v : E × E) :
    symplecticInner (-u) v = -symplecticInner u v := by
  simp only [symplecticInner_apply, Prod.fst_neg, Prod.snd_neg, inner_neg_left]; ring

/-- Right negation law for `symplecticInner`. -/
theorem symplecticInner_neg_right (u v : E × E) :
    symplecticInner u (-v) = -symplecticInner u v := by
  simp only [symplecticInner_apply, Prod.fst_neg, Prod.snd_neg, inner_neg_right]; ring

/-- The standard symplectic form $\omega_0(u, v)$ equals `symplecticInner u (v.2, -v.1)`. -/
theorem stdSymplecticForm_eq_symplecticInner (u v : E × E) :
    stdSymplecticForm u v = symplecticInner u (v.2, -v.1) := by
  rw [stdSymplecticForm_apply, symplecticInner_apply, inner_neg_right, sub_eq_add_neg]

private lemma abs_symplecticInner_le_two_mul_norm (x w : E × E) :
    |symplecticInner x w| ≤ 2 * ‖x‖ * ‖w‖ :=
  ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))).trans ((add_le_add
      (mul_le_mul (norm_fst_le x) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le x) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))).trans_eq
      (by ring))

/-- Symplectic support function $h_X(w) = \sup_{x \in X} \langle x, w \rangle$. -/
noncomputable def symplecticSupportFun (X : Set (E × E)) (w : E × E) : ℝ :=
  sSup ((fun x : E × E ↦ symplecticInner x w) '' X)

/-- Definitional unfolding of `symplecticSupportFun`. -/
theorem symplecticSupportFun_def (X : Set (E × E)) (w : E × E) :
    symplecticSupportFun X w = sSup ((fun x : E × E ↦ symplecticInner x w) '' X) := (rfl)

/-- Nonemptiness of the image of `X` under `symplecticInner · w`. -/
theorem nonempty_image_symplecticInner {X : Set (E × E)} (hX : X.Nonempty) (w : E × E) :
    ((fun x : E × E ↦ symplecticInner x w) '' X).Nonempty := hX.image _

/-- Boundedness above of the image of bounded `X` under `symplecticInner · w`. -/
theorem bddAbove_image_symplecticInner {X : Set (E × E)} (hX : Bornology.IsBounded X)
    (w : E × E) : BddAbove ((fun x : E × E ↦ symplecticInner x w) '' X) := by
  obtain ⟨R, _, hR⟩ := hX.exists_pos_norm_le
  refine ⟨2 * R * ‖w‖, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans ((abs_symplecticInner_le_two_mul_norm x w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR x hx) zero_le_two) (norm_nonneg w)))

/-- Pointwise bound `symplecticInner x w ≤ symplecticSupportFun X w` for `x ∈ X`. -/
theorem symplecticInner_le_symplecticSupportFun {X : Set (E × E)} (hX : Bornology.IsBounded X)
    {x : E × E} (hx : x ∈ X) (w : E × E) : symplecticInner x w ≤ symplecticSupportFun X w :=
  le_csSup (bddAbove_image_symplecticInner hX w) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `symplecticSupportFun` for nonempty bounded sets. -/
theorem symplecticSupportFun_le_iff {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) {w : E × E} {c : ℝ} :
    symplecticSupportFun X w ≤ c ↔ ∀ x ∈ X, symplecticInner x w ≤ c :=
  ⟨fun hc x hx ↦ (symplecticInner_le_symplecticSupportFun hXbdd hx w).trans hc,
    fun hc ↦ csSup_le (nonempty_image_symplecticInner hXne w)
      (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx)⟩

/-- Monotonicity of `symplecticSupportFun` under set inclusion. -/
theorem symplecticSupportFun_mono {X Y : Set (E × E)} (hXY : X ⊆ Y) (hXne : X.Nonempty)
    (hYbdd : Bornology.IsBounded Y) (w : E × E) :
    symplecticSupportFun X w ≤ symplecticSupportFun Y w :=
  (symplecticSupportFun_le_iff hXne (hYbdd.subset hXY)).mpr fun _ hx ↦
    symplecticInner_le_symplecticSupportFun hYbdd (hXY hx) w

/-- Positive homogeneity of `symplecticSupportFun` in the direction argument (`0 ≤ c`). -/
theorem symplecticSupportFun_smul_right {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) {c : ℝ} (hc : 0 ≤ c) (w : E × E) :
    symplecticSupportFun X (c • w) = c * symplecticSupportFun X w := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hXne; rw [zero_smul, zero_mul]
    exact le_antisymm ((symplecticSupportFun_le_iff ⟨x₀, hx₀⟩ hXbdd).mpr fun _ _ ↦ by simp)
      (by simpa using symplecticInner_le_symplecticSupportFun hXbdd hx₀ 0)
  · refine le_antisymm ((symplecticSupportFun_le_iff hXne hXbdd).mpr fun x hx ↦ ?_) ?_
    · rw [symplecticInner_smul_right]
      exact mul_le_mul_of_nonneg_left (symplecticInner_le_symplecticSupportFun hXbdd hx w) hc_pos.le
    · rw [← le_inv_mul_iff₀ hc_pos]
      refine (symplecticSupportFun_le_iff hXne hXbdd).mpr fun x hx ↦ ?_
      rw [le_inv_mul_iff₀ hc_pos, ← symplecticInner_smul_right]
      exact symplecticInner_le_symplecticSupportFun hXbdd hx (c • w)

/-- Positive dilation homogeneity of `symplecticSupportFun` in the domain set (`0 ≤ c`). -/
theorem symplecticSupportFun_smul_left {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) {c : ℝ} (hc : 0 ≤ c) (w : E × E) :
    symplecticSupportFun (c • X) w = c * symplecticSupportFun X w := by
  have heq : symplecticSupportFun (c • X) w = symplecticSupportFun X (c • w) := by
    rw [symplecticSupportFun_def, symplecticSupportFun_def]; congr 1; ext r; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by dsimp only; rw [symplecticInner_smul_left, symplecticInner_smul_right]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨c • x, ⟨x, hx, rfl⟩,
        by dsimp only; rw [symplecticInner_smul_left, symplecticInner_smul_right]⟩
  rw [heq, symplecticSupportFun_smul_right hXne hXbdd hc w]

/-- Subadditivity of `symplecticSupportFun` in the direction argument. -/
theorem symplecticSupportFun_add_le {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) (w₁ w₂ : E × E) :
    symplecticSupportFun X (w₁ + w₂) ≤ symplecticSupportFun X w₁ + symplecticSupportFun X w₂ :=
  (symplecticSupportFun_le_iff hXne hXbdd).mpr fun _ hx ↦ (symplecticInner_add_right _ _ _).trans_le
    (add_le_add (symplecticInner_le_symplecticSupportFun hXbdd hx w₁)
      (symplecticInner_le_symplecticSupportFun hXbdd hx w₂))

/-- `symplecticSupportFun X` is globally Lipschitz continuous when `X` is nonempty and bounded. -/
theorem lipschitzWith_symplecticSupportFun {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) : ∃ K : ℝ≥0, LipschitzWith K (symplecticSupportFun X) := by
  obtain ⟨R, hR_pos, hR⟩ := hXbdd.exists_pos_norm_le
  refine ⟨Real.toNNReal (2 * R), LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg zero_le_two hR_pos.le), dist_eq_norm]
  have hstep (u v : E × E) : symplecticSupportFun X u - symplecticSupportFun X v ≤
      2 * R * ‖u - v‖ := by
    rw [sub_le_iff_le_add']; refine (symplecticSupportFun_le_iff hXne hXbdd).mpr fun x hx ↦ ?_
    rw [show symplecticInner x u = symplecticInner x v + symplecticInner x (u - v) by
      rw [← symplecticInner_add_right, add_sub_cancel]]
    exact add_le_add (symplecticInner_le_symplecticSupportFun hXbdd hx v) ((le_abs_self _).trans
      ((abs_symplecticInner_le_two_mul_norm x (u - v)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hR x hx) zero_le_two) (norm_nonneg _))))
  exact abs_sub_le_iff.mpr ⟨hstep w₁ w₂, by simpa [norm_sub_rev] using hstep w₂ w₁⟩

/-- Continuity of `symplecticSupportFun X` for nonempty bounded `X`. -/
theorem continuous_symplecticSupportFun {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) : Continuous (symplecticSupportFun X) :=
  let ⟨_, hK⟩ := lipschitzWith_symplecticSupportFun hXne hXbdd; hK.continuous

/-- Invariance of `symplecticSupportFun` under topological closure. -/
theorem symplecticSupportFun_closure {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) (w : E × E) :
    symplecticSupportFun (closure X) w = symplecticSupportFun X w :=
  le_antisymm ((symplecticSupportFun_le_iff hXne.closure hXbdd.closure).mpr
    (closure_minimal (t := {x : E × E | symplecticInner x w ≤ symplecticSupportFun X w})
      (fun _ hx ↦ symplecticInner_le_symplecticSupportFun hXbdd hx w)
      (isClosed_le ((continuous_fst.inner continuous_const).fun_add
        (continuous_snd.inner continuous_const)) continuous_const)))
    (symplecticSupportFun_mono subset_closure hXne hXbdd.closure w)

private lemma isBounded_convexHull {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hS : Bornology.IsBounded S) : Bornology.IsBounded (convexHull ℝ S) :=
  let ⟨R, _, hR⟩ := hS.exists_pos_norm_le
  Metric.isBounded_closedBall.subset
    (convexHull_min (fun x hx ↦ mem_closedBall_zero_iff.mpr (hR x hx)) (convex_closedBall 0 R))

/-- Invariance of `symplecticSupportFun` under taking the convex hull. -/
theorem symplecticSupportFun_convexHull {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) (w : E × E) :
    symplecticSupportFun (convexHull ℝ X) w = symplecticSupportFun X w := by
  have hbdd_ch := isBounded_convexHull hXbdd
  refine le_antisymm ((symplecticSupportFun_le_iff hXne.convexHull hbdd_ch).mpr ?_)
    (symplecticSupportFun_mono (subset_convexHull ℝ X) hXne hbdd_ch w)
  have hconv : Convex ℝ {x : E × E | symplecticInner x w ≤ symplecticSupportFun X w} :=
    fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      simp only [mem_ofPred_eq] at hx₁ hx₂ ⊢
      rw [symplecticInner_add_left, symplecticInner_smul_left, symplecticInner_smul_left]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
        (mul_le_mul_of_nonneg_left hx₂ hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  exact convexHull_min (fun x hx ↦ symplecticInner_le_symplecticSupportFun hXbdd hx w) hconv

private lemma isBounded_image_add_right {V : Type*} [SeminormedAddCommGroup V] {S : Set V}
    (hS : Bornology.IsBounded S) (z₀ : V) : Bornology.IsBounded ((· + z₀) '' S) := by
  obtain ⟨R, _, hR⟩ := hS.exists_pos_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := R + ‖z₀‖)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_closedBall_zero_iff.mpr ((norm_add_le x z₀).trans (add_le_add (hR x hx) le_rfl))

/-- Translation equivariance of `symplecticSupportFun`. -/
theorem symplecticSupportFun_image_add_right {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) (z₀ w : E × E) :
    symplecticSupportFun ((· + z₀) '' X) w = symplecticSupportFun X w + symplecticInner z₀ w := by
  have hbdd_tr := isBounded_image_add_right hXbdd z₀
  refine le_antisymm ((symplecticSupportFun_le_iff (hXne.image _) hbdd_tr).mpr ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; rw [symplecticInner_add_left]
    exact add_le_add (symplecticInner_le_symplecticSupportFun hXbdd hx w) le_rfl
  · rw [← le_sub_iff_add_le]; refine (symplecticSupportFun_le_iff hXne hXbdd).mpr fun x hx ↦ ?_
    rw [le_sub_iff_add_le, ← symplecticInner_add_left]
    exact symplecticInner_le_symplecticSupportFun hbdd_tr (mem_image_of_mem _ hx) w

/-- Bridge from `symplecticSupportFun` to `ConvexBody.innerSupportFun` on `WithLp 2 (E × E)`. -/
theorem symplecticSupportFun_eq_innerSupportFun (K : ConvexBody (WithLp 2 (E × E))) (w : E × E) :
    symplecticSupportFun (WithLp.ofLp '' (K : Set (WithLp 2 (E × E)))) w =
      K.innerSupportFun (WithLp.toLp 2 w) := by
  rw [symplecticSupportFun_def, ConvexBody.innerSupportFun_def, ← image_comp]; rfl

/-- One-sided symplectic polar $\{w \mid \forall z \in T, \langle w, z \rangle \le 1\}$. -/
def symplecticPolar (T : Set (E × E)) : Set (E × E) := {w | ∀ z ∈ T, symplecticInner w z ≤ 1}

/-- Definitional unfolding of `symplecticPolar`. -/
theorem symplecticPolar_def (T : Set (E × E)) :
    symplecticPolar T = {w | ∀ z ∈ T, symplecticInner w z ≤ 1} := (rfl)

@[simp, grind =] theorem mem_symplecticPolar_iff {T : Set (E × E)} {w : E × E} :
    w ∈ symplecticPolar T ↔ ∀ z ∈ T, symplecticInner w z ≤ 1 := Iff.rfl

/-- Invariance of `symplecticPolar` under topological closure. -/
theorem symplecticPolar_closure (T : Set (E × E)) :
    symplecticPolar (closure T) = symplecticPolar T :=
  Subset.antisymm (fun _ hw _ hz ↦ hw _ (subset_closure hz)) fun w hw _ hz ↦
    closure_minimal (t := {z : E × E | symplecticInner w z ≤ 1}) (fun _ hx ↦ hw _ hx)
      (isClosed_le ((continuous_const.inner continuous_fst).fun_add
        (continuous_const.inner continuous_snd)) continuous_const) hz

/-- Polar symplectic operator norm $\sup\{\langle J_0 u, v \rangle \mid u, v \in T^\circ\}$. -/
noncomputable def polarSymplecticOpNorm (T : Set (E × E)) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ symplecticPolar T, ∃ v ∈ symplecticPolar T,
    r = symplecticInner (AlmostComplexStructure.product E u) v}

/-- Definitional unfolding of `polarSymplecticOpNorm`. -/
theorem polarSymplecticOpNorm_def (T : Set (E × E)) :
    polarSymplecticOpNorm T = sSup {r : ℝ | ∃ u ∈ symplecticPolar T, ∃ v ∈ symplecticPolar T,
      r = symplecticInner (AlmostComplexStructure.product E u) v} := (rfl)

/-- Invariance of `polarSymplecticOpNorm` under topological closure. -/
theorem polarSymplecticOpNorm_closure (T : Set (E × E)) :
    polarSymplecticOpNorm (closure T) = polarSymplecticOpNorm T := by
  rw [polarSymplecticOpNorm_def, polarSymplecticOpNorm_def, symplecticPolar_closure]

/-- Whenever `0 ∈ interior T`, the set defining `polarSymplecticOpNorm T` is bounded above. -/
theorem bddAbove_polarSymplecticOpNorm_set {T : Set (E × E)} (h0 : (0 : E × E) ∈ interior T) :
    BddAbove {r : ℝ | ∃ u ∈ symplecticPolar T, ∃ v ∈ symplecticPolar T,
      r = symplecticInner (AlmostComplexStructure.product E u) v} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  set r := δ / 2; have hr : 0 < r := half_pos hδ
  have hcomp (u : E) (hu : ∀ x : E, ‖x‖ ≤ r → ⟪u, x⟫_ℝ ≤ 1) : ‖u‖ ≤ r⁻¹ := by
    by_cases hu0 : u = 0
    · simp [hu0, inv_nonneg.mpr hr.le]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hle := hu ((r * ‖u‖⁻¹) • u) (by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le (inv_nonneg.mpr hnu.le)),
          mul_assoc, inv_mul_cancel₀ hnu.ne', mul_one])
      rwa [real_inner_smul_right, real_inner_self_eq_norm_sq,
        show r * ‖u‖⁻¹ * ‖u‖ ^ 2 = r * ‖u‖ by field_simp [hnu.ne'],
        ← le_inv_mul_iff₀ hr, mul_one] at hle
  have hpolar (w : E × E) (hw : w ∈ symplecticPolar T) : ‖w‖ ≤ r⁻¹ := by
    rw [Prod.norm_def, max_le_iff]; refine ⟨hcomp w.1 fun x hx ↦ ?_, hcomp w.2 fun x hx ↦ ?_⟩
    · simpa using hw (x, 0) (hball (by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero]
        exact (max_le hx hr.le).trans_lt (half_lt_self hδ)))
    · simpa using hw (0, x) (hball (by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero]
        exact (max_le hr.le hx).trans_lt (half_lt_self hδ)))
  refine ⟨2 * r⁻¹ * r⁻¹, ?_⟩; rintro _ ⟨u, hu, v, hv, rfl⟩
  have hu_norm : ‖AlmostComplexStructure.product E u‖ ≤ r⁻¹ := by
    rw [AlmostComplexStructure.product_apply, Prod.norm_def, norm_neg, max_comm, ← Prod.norm_def]
    exact hpolar u hu
  exact (le_abs_self _).trans ((abs_symplecticInner_le_two_mul_norm _ v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu_norm zero_le_two) (hpolar v hv)
      (norm_nonneg v) (mul_nonneg zero_le_two (inv_nonneg.mpr hr.le))))

/-- Strict positivity of `polarSymplecticOpNorm T` for bounded $T$ with $0 \in \mathrm{int}(T)$. -/
theorem polarSymplecticOpNorm_pos [Nontrivial E] {T : Set (E × E)}
    (hTbdd : Bornology.IsBounded T) (h0 : (0 : E × E) ∈ interior T) :
    0 < polarSymplecticOpNorm T := by
  obtain ⟨R, hR_pos, hR⟩ := hTbdd.exists_pos_norm_le
  obtain ⟨e, he⟩ := exists_ne (0 : E); have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  let e₀ : E := ‖e‖⁻¹ • e
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le), inv_mul_cancel₀ he_pos.ne']
  have hbd {x : E} (hx : ‖x‖ ≤ R) : R⁻¹ * ⟪e₀, x⟫_ℝ ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans (by rw [he₀, one_mul]; exact hx))
      (inv_nonneg.mpr hR_pos.le)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
  let u : E × E := (R⁻¹ • e₀, 0); let v : E × E := (0, R⁻¹ • e₀)
  have hu : u ∈ symplecticPolar T := fun z hz ↦ by
    simpa [u, real_inner_smul_left] using hbd ((norm_fst_le z).trans (hR z hz))
  have hv : v ∈ symplecticPolar T := fun z hz ↦ by
    simpa [v, real_inner_smul_left] using hbd ((norm_snd_le z).trans (hR z hz))
  have hval : symplecticInner (AlmostComplexStructure.product E u) v = (R⁻¹) ^ 2 := by
    rw [AlmostComplexStructure.product_apply, symplecticInner_apply]
    simp only [u, v, neg_zero, inner_zero_left, zero_add, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), he₀, mul_one]
  rw [polarSymplecticOpNorm_def]
  exact (sq_pos_of_pos (inv_pos.mpr hR_pos)).trans_le
    (le_csSup (bddAbove_polarSymplecticOpNorm_set h0) ⟨u, hu, v, hv, hval.symm⟩)

end SymplecticInnerAndSupport

section ClarkeDualAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symplectic loop action $\frac{1}{2} \int_0^1 \omega_0(\gamma(t), \dot{\gamma}(t)) \, dt$. -/
noncomputable def symplecticLoopAction (γ : ℝ → E × E) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, stdSymplecticForm (γ t) (deriv γ t)

/-- Definitional unfolding of `symplecticLoopAction`. -/
theorem symplecticLoopAction_def (γ : ℝ → E × E) :
    symplecticLoopAction γ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, stdSymplecticForm (γ t) (deriv γ t) :=
  (rfl)

/-- Admissible **Clarke loop**: $C^1$, $1$-periodic, and normalized by $\mathcal{A}(\gamma) = 1$. -/
structure IsClarkeLoop (γ : ℝ → E × E) : Prop where
  /-- $C^1$ regularity of $\gamma$. -/
  contDiff : ContDiff ℝ 1 γ
  /-- $1$-periodicity $\gamma(t + 1) = \gamma(t)$. -/
  periodic : Function.Periodic γ 1
  /-- Normalization $\mathcal{A}(\gamma) = 1$. -/
  action_eq_one : symplecticLoopAction γ = 1

/-- Logical characterization of `IsClarkeLoop`. -/
theorem isClarkeLoop_iff {γ : ℝ → E × E} :
    IsClarkeLoop γ ↔ ContDiff ℝ 1 γ ∧ Function.Periodic γ 1 ∧ symplecticLoopAction γ = 1 :=
  ⟨fun h ↦ ⟨h.contDiff, h.periodic, h.action_eq_one⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Clarke's dual-action **Ekeland–Hofer–Zehnder capacity** $c_{\mathrm{EHZ}}(X)$. -/
noncomputable def ehzCapacity (X : Set (E × E)) : ℝ≥0∞ := by
  classical
  exact if X.Nonempty ∧ Bornology.IsBounded X then
    ⨅ (γ : ℝ → E × E) (_ : IsClarkeLoop γ), ENNReal.ofReal ((1 / 4 : ℝ) *
      (∫ t in (0 : ℝ)..1, symplecticSupportFun X ((deriv γ t).2, -(deriv γ t).1)) ^ 2)
  else 0

/-- Definitional unfolding of `ehzCapacity`. -/
theorem ehzCapacity_def (X : Set (E × E)) :
    ehzCapacity X = (by
      classical
      exact if X.Nonempty ∧ Bornology.IsBounded X then
        ⨅ (γ : ℝ → E × E) (_ : IsClarkeLoop γ), ENNReal.ofReal ((1 / 4 : ℝ) *
          (∫ t in (0 : ℝ)..1, symplecticSupportFun X ((deriv γ t).2, -(deriv γ t).1)) ^ 2)
      else 0) := (rfl)

/-- Variational infimum formula for `ehzCapacity X` when `X` is nonempty and bounded. -/
theorem ehzCapacity_eq_iInf {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) :
    ehzCapacity X = ⨅ (γ : ℝ → E × E) (_ : IsClarkeLoop γ), ENNReal.ofReal ((1 / 4 : ℝ) *
      (∫ t in (0 : ℝ)..1, symplecticSupportFun X ((deriv γ t).2, -(deriv γ t).1)) ^ 2) := by
  simp only [ehzCapacity_def, hXne, hXbdd, and_self, ↓reduceIte]

@[simp] theorem ehzCapacity_empty : ehzCapacity (∅ : Set (E × E)) = 0 := by
  simp only [ehzCapacity_def, Set.not_nonempty_empty, false_and, ↓reduceIte]

/-- Continuity of $t \mapsto \omega_0(\gamma(t), \dot{\gamma}(t))$ along a $C^1$ curve $\gamma$. -/
theorem continuous_stdSymplecticForm_deriv {γ : ℝ → E × E} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t ↦ stdSymplecticForm (γ t) (deriv γ t)) := by
  rw [show (fun t ↦ stdSymplecticForm (γ t) (deriv γ t)) =
      fun t ↦ ⟪(γ t).1, (deriv γ t).2⟫_ℝ - ⟪(γ t).2, (deriv γ t).1⟫_ℝ from
    funext fun _ ↦ stdSymplecticForm_apply _ _]
  exact ((continuous_fst.comp hγ.continuous).inner
    (continuous_snd.comp hγ.continuous_deriv_one)).sub
    ((continuous_snd.comp hγ.continuous).inner (continuous_fst.comp hγ.continuous_deriv_one))

/-- Interval integrability of $t \mapsto \langle z_0, -J_0 \dot{\gamma}(t) \rangle$ on $[0, 1]$. -/
theorem intervalIntegrable_symplecticInner_rot {γ : ℝ → E × E} (hγ : ContDiff ℝ 1 γ) (z₀ : E × E) :
    IntervalIntegrable (fun t ↦ symplecticInner z₀ ((deriv γ t).2, -(deriv γ t).1)) volume 0 1 :=
  (((continuous_const.inner (continuous_snd.comp hγ.continuous_deriv_one)).fun_add
    (continuous_const.inner (continuous_neg.comp
      (continuous_fst.comp hγ.continuous_deriv_one))))).intervalIntegrable 0 1

/-- Interval integrability of $t \mapsto h_X(-J_0 \dot{\gamma}(t))$ on $[0, 1]$. -/
theorem intervalIntegrable_symplecticSupportFun_rot {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) {γ : ℝ → E × E} (hγ : ContDiff ℝ 1 γ) :
    IntervalIntegrable
      (fun t ↦ symplecticSupportFun X ((deriv γ t).2, -(deriv γ t).1)) volume 0 1 :=
  ((continuous_symplecticSupportFun hXne hXbdd).comp
    ((continuous_snd.comp hγ.continuous_deriv_one).prodMk
      (continuous_neg.comp (continuous_fst.comp hγ.continuous_deriv_one)))).intervalIntegrable 0 1

/-- Vanishing of $\int_0^1 \langle z_0, -J_0 \dot{\gamma} \rangle$ along $1$-periodic $\gamma$. -/
theorem integral_symplecticInner_const_deriv_eq_zero {γ : ℝ → E × E}
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ 1) (z₀ : E × E) :
    ∫ t in (0 : ℝ)..1, symplecticInner z₀ ((deriv γ t).2, -(deriv γ t).1) = 0 := by
  let F : ℝ → ℝ := fun t ↦ ⟪z₀.1, (γ t).2⟫_ℝ - ⟪z₀.2, (γ t).1⟫_ℝ
  have hF (t : ℝ) : HasDerivAt F (symplecticInner z₀ ((deriv γ t).2, -(deriv γ t).1)) t := by
    have hd := ((hγ.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt
    have h1 : HasDerivAt (fun s ↦ ⟪z₀.1, (γ s).2⟫_ℝ) ⟪z₀.1, (deriv γ t).2⟫_ℝ t := by
      simpa using (hasDerivAt_const t z₀.1).inner ℝ hd.snd
    have h2 : HasDerivAt (fun s ↦ ⟪z₀.2, (γ s).1⟫_ℝ) ⟪z₀.2, (deriv γ t).1⟫_ℝ t := by
      simpa using (hasDerivAt_const t z₀.2).inner ℝ hd.fst
    rw [symplecticInner_apply, inner_neg_right, ← sub_eq_add_neg]; exact h1.fun_sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    (intervalIntegrable_symplecticInner_rot hγ z₀)]
  dsimp only [F]; rw [show γ 1 = γ 0 by simpa using hper 0, sub_self]

/-- Nonnegativity of $\int_0^1 h_X(-J_0 \dot{\gamma}(t)) \, dt$ for $1$-periodic $C^1$ $\gamma$. -/
theorem integral_symplecticSupportFun_deriv_nonneg {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) {γ : ℝ → E × E} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ 1) :
    0 ≤ ∫ t in (0 : ℝ)..1, symplecticSupportFun X ((deriv γ t).2, -(deriv γ t).1) :=
  let ⟨z₀, hz₀⟩ := hXne
  (integral_symplecticInner_const_deriv_eq_zero hγ hper z₀).symm.trans_le
    (intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_symplecticInner_rot hγ z₀)
      (intervalIntegrable_symplecticSupportFun_rot ⟨z₀, hz₀⟩ hXbdd hγ)
      fun _ _ ↦ symplecticInner_le_symplecticSupportFun hXbdd hz₀ _)

/-- Invariance of `ehzCapacity` under topological closure for nonempty bounded sets. -/
theorem ehzCapacity_closure {X : Set (E × E)} (hXne : X.Nonempty) (hXbdd : Bornology.IsBounded X) :
    ehzCapacity (closure X) = ehzCapacity X := by
  rw [ehzCapacity_eq_iInf hXne.closure hXbdd.closure, ehzCapacity_eq_iInf hXne hXbdd]
  simp_rw [symplecticSupportFun_closure hXne hXbdd]

/-- Invariance of `ehzCapacity` under taking the convex hull for nonempty bounded sets. -/
theorem ehzCapacity_convexHull {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) : ehzCapacity (convexHull ℝ X) = ehzCapacity X := by
  rw [ehzCapacity_eq_iInf hXne.convexHull (isBounded_convexHull hXbdd),
    ehzCapacity_eq_iInf hXne hXbdd]; simp_rw [symplecticSupportFun_convexHull hXne hXbdd]

/-- Monotonicity of `ehzCapacity` under inclusion of nonempty bounded sets. -/
theorem ehzCapacity_mono {X Y : Set (E × E)} (hXY : X ⊆ Y) (hXne : X.Nonempty)
    (hYbdd : Bornology.IsBounded Y) : ehzCapacity X ≤ ehzCapacity Y := by
  have hXbdd := hYbdd.subset hXY
  rw [ehzCapacity_eq_iInf hXne hXbdd, ehzCapacity_eq_iInf (hXne.mono hXY) hYbdd]
  refine iInf₂_mono fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_symplecticSupportFun_rot hXne hXbdd hγ.contDiff)
    (intervalIntegrable_symplecticSupportFun_rot (hXne.mono hXY) hYbdd hγ.contDiff)
    fun _ _ ↦ symplecticSupportFun_mono hXY hXne hYbdd _
  have hnn := integral_symplecticSupportFun_deriv_nonneg hXne hXbdd hγ.contDiff hγ.periodic
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hle) (by norm_num)

/-- Quadratic homogeneity of `ehzCapacity` under positive scalar dilation (`0 < r`). -/
theorem ehzCapacity_smul {r : ℝ} (hr : 0 < r) {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) :
    ehzCapacity (r • X) = ENNReal.ofReal (r ^ 2) * ehzCapacity X := by
  rw [ehzCapacity_eq_iInf hXne.smul_set (hXbdd.smul₀ r), ehzCapacity_eq_iInf hXne hXbdd]
  have hterm (γ : ℝ → E × E) : ENNReal.ofReal ((1 / 4 : ℝ) *
      (∫ t in (0 : ℝ)..1, symplecticSupportFun (r • X) ((deriv γ t).2, -(deriv γ t).1)) ^ 2) =
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((1 / 4 : ℝ) *
        (∫ t in (0 : ℝ)..1, symplecticSupportFun X ((deriv γ t).2, -(deriv γ t).1)) ^ 2) := by
    simp_rw [symplecticSupportFun_smul_left hXne hXbdd hr.le, intervalIntegral.integral_const_mul]
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]; congr 1; ring
  simp_rw [hterm]
  by_cases hemp : ∃ γ : ℝ → E × E, IsClarkeLoop γ
  · obtain ⟨γ₀, hγ₀⟩ := hemp
    have : Nonempty {γ : ℝ → E × E // IsClarkeLoop γ} := ⟨⟨γ₀, hγ₀⟩⟩
    rw [iInf_subtype', iInf_subtype', ← ENNReal.mul_iInf (by simp)]
  · push Not at hemp
    rw [iInf_eq_top.mpr fun γ ↦ iInf_eq_top.mpr fun hγ ↦ False.elim (hemp γ hγ),
      iInf_eq_top.mpr fun γ ↦ iInf_eq_top.mpr fun hγ ↦ False.elim (hemp γ hγ),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne']

/-- Translation invariance of `ehzCapacity` under right addition `(· + z₀) '' X`. -/
theorem ehzCapacity_image_add_right {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) (z₀ : E × E) : ehzCapacity ((· + z₀) '' X) = ehzCapacity X := by
  rw [ehzCapacity_eq_iInf (hXne.image _) (isBounded_image_add_right hXbdd z₀),
    ehzCapacity_eq_iInf hXne hXbdd]
  refine iInf_congr fun γ ↦ iInf_congr fun hγ ↦ ?_
  simp_rw [symplecticSupportFun_image_add_right hXne hXbdd z₀]
  rw [intervalIntegral.integral_add (intervalIntegrable_symplecticSupportFun_rot hXne hXbdd
      hγ.contDiff) (intervalIntegrable_symplecticInner_rot hγ.contDiff z₀),
    integral_symplecticInner_const_deriv_eq_zero hγ.contDiff hγ.periodic z₀, add_zero]

/-- Translation invariance of `ehzCapacity` under preimage `(· + z₀) ⁻¹' X`. -/
theorem ehzCapacity_preimage_add_right {X : Set (E × E)} (hXne : X.Nonempty)
    (hXbdd : Bornology.IsBounded X) (z₀ : E × E) :
    ehzCapacity ((· + z₀) ⁻¹' X) = ehzCapacity X := by
  rw [show (· + z₀) ⁻¹' X = (· + (-z₀)) '' X by
    ext x; simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨x + z₀, hx, by abel⟩, fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, neg_add_cancel_right]⟩,
    ehzCapacity_image_add_right hXne hXbdd (-z₀)]

private lemma ehzCapacity_image_linearSymplectomorphism_le {X : Set (E × E)}
    (L : (E × E) ≃L[ℝ] (E × E)) (hL : ∀ u v, stdSymplecticForm (L u) (L v) = stdSymplecticForm u v)
    (hXne : X.Nonempty) (hXbdd : Bornology.IsBounded X) :
    ehzCapacity (L '' X) ≤ ehzCapacity X := by
  rw [ehzCapacity_eq_iInf (hXne.image L) (L.toContinuousLinearMap.lipschitzWith.isBounded_image
    hXbdd), ehzCapacity_eq_iInf hXne hXbdd]
  refine le_iInf₂ fun γ hγ ↦ ?_
  let γL : ℝ → E × E := L ∘ γ
  have hderiv (t : ℝ) : deriv γL t = L (deriv γ t) :=
    (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hγ.contDiff.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt).deriv
  have hγL : IsClarkeLoop γL := ⟨L.contDiff.comp hγ.contDiff, fun t ↦ congrArg L (hγ.periodic t), by
    rw [symplecticLoopAction_def, show (fun t ↦ stdSymplecticForm (γL t) (deriv γL t)) =
      fun t ↦ stdSymplecticForm (γ t) (deriv γ t) from
        funext fun t ↦ by rw [hderiv t]; exact hL _ _, ← symplecticLoopAction_def]
    exact hγ.action_eq_one⟩
  have hsup (t : ℝ) : symplecticSupportFun (L '' X) ((deriv γL t).2, -(deriv γL t).1) =
      symplecticSupportFun X ((deriv γ t).2, -(deriv γ t).1) := by
    rw [hderiv t, symplecticSupportFun_def, symplecticSupportFun_def, ← image_comp]
    congr 1; ext x; simp only [Function.comp_apply, ← stdSymplecticForm_eq_symplecticInner, hL]
  refine iInf₂_le_of_le γL hγL ?_; simp_rw [hsup]; exact le_rfl

/-- Invariance of `ehzCapacity` under continuous linear symplectomorphisms. -/
theorem ehzCapacity_image_linearSymplectomorphism (L : (E × E) ≃L[ℝ] (E × E))
    (hL : ∀ u v, stdSymplecticForm (L u) (L v) = stdSymplecticForm u v)
    {X : Set (E × E)} (hXne : X.Nonempty) (hXbdd : Bornology.IsBounded X) :
    ehzCapacity (L '' X) = ehzCapacity X := by
  refine le_antisymm (ehzCapacity_image_linearSymplectomorphism_le L hL hXne hXbdd) ?_
  have himg : L.symm '' (L '' X) = X := by ext x; simp
  simpa [himg] using ehzCapacity_image_linearSymplectomorphism_le L.symm
    (fun u v ↦ by rw [← hL (L.symm u) (L.symm v), L.apply_symm_apply, L.apply_symm_apply])
    (hXne.image L) (L.toContinuousLinearMap.lipschitzWith.isBounded_image hXbdd)

end ClarkeDualAction

section BallAndDegenerateDisc

/-- Metric boundedness of the open symplectic ball $B^{2n}(R)$ for $R > 0$. -/
theorem isBounded_symplecticBall (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (symplecticBall n R) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n) × _)) (r := R)).subset ?_
  intro x hx; have hsq := (mem_symplecticBall_iff_sq hR).mp hx
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖, norm_nonneg x.1],
    by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖, norm_nonneg x.2]⟩

/-- Support function $h_{B^{2n}(R)}(w) = R \sqrt{\|w_1\|^2 + \|w_2\|^2}$ for $R > 0$. -/
theorem symplecticSupportFun_symplecticBall {n : ℕ} {R : ℝ} (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticSupportFun (symplecticBall n R) w = R * √(‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
  have hne : (symplecticBall n R).Nonempty := ⟨0, zero_mem_symplecticBall hR⟩
  have hbdd := isBounded_symplecticBall n hR
  set S := √(‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
  have hS_sq : S ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine le_antisymm ((symplecticSupportFun_le_iff hne hbdd).mpr fun x hx ↦ ?_) ?_
  · have hsq := (mem_symplecticBall_iff_sq hR).mp hx
    have hsum_sq : (‖x.1‖ * ‖w.1‖ + ‖x.2‖ * ‖w.2‖) ^ 2 ≤ (R * S) ^ 2 := by
      nlinarith [sq_nonneg (‖x.1‖ * ‖w.2‖ - ‖x.2‖ * ‖w.1‖), sq_nonneg S, hS_sq]
    rw [symplecticInner_apply]
    linarith [(abs_le_of_sq_le_sq' hsum_sq (by positivity)).2,
      real_inner_le_norm x.1 w.1, real_inner_le_norm x.2 w.2]
  · rcases (Real.sqrt_nonneg (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)).eq_or_lt with hS0 | hS_pos
    · change 0 = S at hS0; rw [← hS0, mul_zero]
      simpa using symplecticInner_le_symplecticSupportFun hbdd (zero_mem_symplecticBall hR) w
    · change 0 < S at hS_pos; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set r := max (R / 2) (R - ε / S); have hr_pos : 0 < r := lt_max_of_lt_left (half_pos hR)
      have hr_lt : r < R := max_lt (half_lt_self hR) (sub_lt_self R (div_pos hε hS_pos))
      have hx_mem : (r / S) • w ∈ symplecticBall n R := by
        rw [mem_symplecticBall_iff_sq hR, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_pos.le hS_pos.le),
          show (r / S * ‖w.1‖) ^ 2 + (r / S * ‖w.2‖) ^ 2 = r ^ 2 by
            calc _ = (r / S) ^ 2 * S ^ 2 := by rw [hS_sq]; ring
              _ = r ^ 2 := by field_simp [hS_pos.ne']]
        exact sq_lt_sq' (by linarith) hr_lt
      have hle := symplecticInner_le_symplecticSupportFun hbdd hx_mem w
      rw [symplecticInner_smul_left, symplecticInner_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, ← hS_sq, show r / S * S ^ 2 = r * S by field_simp [hS_pos.ne']]
        at hle
      have hsub : (R - ε / S) * S = R * S - ε := by field_simp [hS_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right (R / 2) (R - ε / S)) hS_pos.le]

private noncomputable def scaledCircleLoop (n : ℕ) [NeZero n] (δ : ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  ((δ⁻¹ / √Real.pi * Real.cos (2 * Real.pi * t)) • EuclideanSpace.single 0 1,
    (δ / √Real.pi * Real.sin (2 * Real.pi * t)) • EuclideanSpace.single 0 1)

private lemma hasDerivAt_scaledCircleLoop {n : ℕ} [NeZero n] {δ : ℝ} (t : ℝ) :
    HasDerivAt (scaledCircleLoop n δ)
      ((-2 * √Real.pi * δ⁻¹ * Real.sin (2 * Real.pi * t)) • EuclideanSpace.single 0 1,
        (2 * √Real.pi * δ * Real.cos (2 * Real.pi * t)) • EuclideanSpace.single 0 1) t := by
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmul : 2 * Real.pi / √Real.pi = 2 * √Real.pi := by
    rw [div_eq_iff hpi, mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc : HasDerivAt (fun s : ℝ ↦ δ⁻¹ / √Real.pi * Real.cos (2 * Real.pi * s))
      (-2 * √Real.pi * δ⁻¹ * Real.sin (2 * Real.pi * t)) t := by
    convert hlin.cos.const_mul (δ⁻¹ / √Real.pi) using 1
    rw [show -2 * √Real.pi * δ⁻¹ * Real.sin (2 * Real.pi * t) =
      -(δ⁻¹ * (2 * Real.pi / √Real.pi) * Real.sin (2 * Real.pi * t)) by rw [hmul]; ring]; ring
  have hs : HasDerivAt (fun s : ℝ ↦ δ / √Real.pi * Real.sin (2 * Real.pi * s))
      (2 * √Real.pi * δ * Real.cos (2 * Real.pi * t)) t := by
    convert hlin.sin.const_mul (δ / √Real.pi) using 1
    rw [show 2 * √Real.pi * δ * Real.cos (2 * Real.pi * t) =
      δ * (2 * Real.pi / √Real.pi) * Real.cos (2 * Real.pi * t) by rw [hmul]; ring]; ring
  exact (hc.smul_const _).prodMk (hs.smul_const _)

private lemma isClarkeLoop_scaledCircleLoop (n : ℕ) [NeZero n] {δ : ℝ} (hδ : 0 < δ) :
    IsClarkeLoop (scaledCircleLoop n δ) := by
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ⟨(((contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))).smul contDiff_const).prodMk
    ((contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id))).smul contDiff_const)), fun t ↦ ?_, ?_⟩
  · dsimp only [scaledCircleLoop]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [symplecticLoopAction_def]
    have he₀ : ⟪EuclideanSpace.single (0 : Fin n) (1 : ℝ),
        EuclideanSpace.single (0 : Fin n) (1 : ℝ)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
    have hval (t : ℝ) :
        stdSymplecticForm (scaledCircleLoop n δ t) (deriv (scaledCircleLoop n δ) t) = 2 := by
      rw [(hasDerivAt_scaledCircleLoop t).deriv, stdSymplecticForm_apply]
      simp only [scaledCircleLoop, real_inner_smul_left, real_inner_smul_right, he₀, mul_one]
      rw [show 2 * √Real.pi * δ * Real.cos (2 * Real.pi * t) *
            (δ⁻¹ / √Real.pi * Real.cos (2 * Real.pi * t)) -
          -2 * √Real.pi * δ⁻¹ * Real.sin (2 * Real.pi * t) *
            (δ / √Real.pi * Real.sin (2 * Real.pi * t)) =
          2 * (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) by
        field_simp [hpi, hδ.ne']; ring, Real.cos_sq_add_sin_sq, mul_one]
    simp_rw [hval]; simp

private lemma four_mul_pi_mul_action_coord_le {q p : ℝ → ℝ} (hq : ContDiff ℝ 1 q)
    (hp : ContDiff ℝ 1 p) (hq_per : Function.Periodic q 1) (hp_per : Function.Periodic p 1) :
    4 * Real.pi * (∫ t in (0 : ℝ)..1, (q t * deriv p t - p t * deriv q t)) ≤
      2 * ∫ t in (0 : ℝ)..1, (deriv q t ^ 2 + deriv p t ^ 2) := by
  let z : ℝ → ℂ := fun t ↦ Complex.ofReal (q t) + Complex.I * Complex.ofReal (p t)
  let z' : ℝ → ℂ := fun t ↦ Complex.ofReal (deriv q t) + Complex.I * Complex.ofReal (deriv p t)
  let f : ℝ → ℂ := fun t ↦ z' t - (2 * Real.pi * Complex.I) * z t
  have hz_cont : Continuous z := (Complex.continuous_ofReal.comp hq.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hp.continuous))
  have hz'_cont : Continuous z' := (Complex.continuous_ofReal.comp hq.continuous_deriv_one).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hp.continuous_deriv_one))
  have hf_cont : Continuous f := hz'_cont.sub (continuous_const.mul hz_cont)
  have hz_deriv (t : ℝ) : HasDerivAt z (z' t) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hq.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt).fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hp.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt).const_mul Complex.I)
  have hmemLp {g : ℝ → ℂ} (hg : Continuous g) : MemLp g 2 (volume.restrict (Ioc 0 1)) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
      (hg.norm.pow 2).integrableOn_Ioc
  have hcoeff_z' (k : ℤ) : fourierCoeffOn zero_lt_one z' k =
      (2 * Real.pi * Complex.I * (k : ℂ)) * fourierCoeffOn zero_lt_one z k := by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_self one_ne_zero, one_smul, smul_eq_mul]
    let u : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
    let u' : ℝ → ℂ := fun t ↦ (-2 * Real.pi * Complex.I * (k : ℂ)) * u t
    simp_rw [show ∀ t : ℝ, fourier (-k) (t : AddCircle ((1 : ℝ) - 0)) = u t from fun t ↦ by
      rw [fourier_coe_apply]; simp only [u, sub_zero, Complex.ofReal_one, div_one]
      congr 1; push_cast; ring]
    have hu_deriv (t : ℝ) : HasDerivAt u (u' t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-2 * Real.pi * Complex.I * (k : ℂ)) * (s : ℂ))
          (-2 * Real.pi * Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (-2 * Real.pi * Complex.I * (k : ℂ))
      convert hlin.cexp using 1; simp only [u, u', mul_comm]
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ ↦ hu_deriv t)
      (fun t _ ↦ hz_deriv t) ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1)
      (hz'_cont.intervalIntegrable 0 1)]
    have hu10 : u 1 = u 0 := by
      simp only [u, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hz10 : z 1 = z 0 := by
      simp only [z, show q 1 = q 0 by simpa using hq_per 0, show p 1 = p 0 by simpa using hp_per 0]
    rw [hu10, hz10, sub_self, zero_sub]
    simp only [u', mul_assoc, intervalIntegral.integral_const_mul]; ring
  have hcoeff_f (k : ℤ) : fourierCoeffOn zero_lt_one f k =
      (2 * Real.pi * Complex.I * ((k : ℂ) - 1)) * fourierCoeffOn zero_lt_one z k := by
    have hfc : Continuous (fun x : ℝ ↦ fourier (-k) (x : AddCircle ((1 : ℝ) - 0))) :=
      (fourier (-k)).continuous.comp continuous_quotient_mk'
    have hsub : fourierCoeffOn zero_lt_one f k = fourierCoeffOn zero_lt_one z' k -
        (2 * Real.pi * Complex.I) * fourierCoeffOn zero_lt_one z k := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_self one_ne_zero, one_smul, smul_eq_mul, f, mul_sub]
      rw [intervalIntegral.integral_sub ((hfc.fun_mul hz'_cont).intervalIntegrable 0 1)
        ((hfc.fun_mul (continuous_const.fun_mul hz_cont)).intervalIntegrable 0 1)]; congr 1
      simp_rw [show ∀ x : ℝ, fourier (-k) (x : AddCircle ((1 : ℝ) - 0)) *
          (2 * (Real.pi : ℂ) * Complex.I * z x) =
          (2 * (Real.pi : ℂ) * Complex.I) * (fourier (-k) (x : AddCircle ((1 : ℝ) - 0)) * z x)
        from fun _ ↦ by ring]
      exact intervalIntegral.integral_const_mul _ _
    rw [hsub, hcoeff_z' k]; ring
  have hnsq (r : ℝ) (c : ℂ) : ‖(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) * c‖ ^ 2 =
      4 * Real.pi ^ 2 * r ^ 2 * ‖c‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have hPz := hasSum_sq_fourierCoeffOn zero_lt_one (hmemLp hz_cont)
  have hPz' := hasSum_sq_fourierCoeffOn zero_lt_one (hmemLp hz'_cont)
  have hPf := hasSum_sq_fourierCoeffOn zero_lt_one (hmemLp hf_cont)
  simp only [sub_zero, inv_one, one_smul] at hPz hPz' hPf
  have hle_sum := hasSum_le (fun k ↦ by
    rw [hcoeff_z' k, hcoeff_f k, show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl,
      show ((k : ℝ) : ℂ) - 1 = (((k : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, hnsq, hnsq]
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases le_or_gt k 0 with hk0 | hk1
      · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
        nlinarith [sq_nonneg (k : ℝ)]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
    have : 0 ≤ 4 * Real.pi ^ 2 * ‖fourierCoeffOn zero_lt_one z k‖ ^ 2 := by positivity
    nlinarith) ((hPz'.add (hPz.mul_left (4 * Real.pi ^ 2))).sub hPf) (hPz'.mul_left (2 : ℝ))
  have hpt_lhs : (∫ x in (0 : ℝ)..1, ‖z' x‖ ^ 2) +
      4 * Real.pi ^ 2 * (∫ x in (0 : ℝ)..1, ‖z x‖ ^ 2) - (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) =
      4 * Real.pi * ∫ t in (0 : ℝ)..1, (q t * deriv p t - p t * deriv q t) := by
    have hi1 : IntervalIntegrable (fun x ↦ ‖z' x‖ ^ 2) volume 0 1 :=
      (hz'_cont.norm.pow 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x ↦ 4 * Real.pi ^ 2 * ‖z x‖ ^ 2) volume 0 1 :=
      (continuous_const.fun_mul (hz_cont.norm.pow 2)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1 :=
      (hf_cont.norm.pow 2).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_sub (hi1.add hi2) hi3, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    simp only [Complex.sq_norm, Complex.normSq_apply, z, z', f, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hpt_rhs : (∫ x in (0 : ℝ)..1, ‖z' x‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, (deriv q t ^ 2 + deriv p t ^ 2) := by
    congr 1; ext t; simp only [Complex.sq_norm, Complex.normSq_apply, z', Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  linarith

private lemma four_mul_pi_le_integral_norm_sq_deriv {n : ℕ}
    {β : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hβ : IsClarkeLoop β) :
    4 * Real.pi ≤ ∫ t in (0 : ℝ)..1, (‖(deriv β t).1‖ ^ 2 + ‖(deriv β t).2‖ ^ 2) := by
  let q (j : Fin n) (t : ℝ) : ℝ := (β t).1 j; let p (j : Fin n) (t : ℝ) : ℝ := (β t).2 j
  have hq_c1 (j : Fin n) : ContDiff ℝ 1 (q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_fst.comp hβ.contDiff)
  have hp_c1 (j : Fin n) : ContDiff ℝ 1 (p j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_snd.comp hβ.contDiff)
  have hq_d (j : Fin n) (t : ℝ) : deriv (q j) t = (deriv β t).1 j :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      (((hβ.contDiff.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt.fst)).deriv
  have hp_d (j : Fin n) (t : ℝ) : deriv (p j) t = (deriv β t).2 j :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      (((hβ.contDiff.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt.snd)).deriv
  have hsum_le := Finset.sum_le_sum fun (j : Fin n) (_ : j ∈ Finset.univ) ↦
    four_mul_pi_mul_action_coord_le (hq_c1 j) (hp_c1 j)
      (fun t ↦ congrArg (fun x ↦ x.1 j) (hβ.periodic t))
      (fun t ↦ congrArg (fun x ↦ x.2 j) (hβ.periodic t))
  have hlhs : ∑ j : Fin n,
      4 * Real.pi * (∫ t in (0 : ℝ)..1, (q j t * deriv (p j) t - p j t * deriv (q j) t)) =
      8 * Real.pi := by
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun j _ ↦
      (((hq_c1 j).continuous.fun_mul (hp_c1 j).continuous_deriv_one).fun_sub
        ((hp_c1 j).continuous.fun_mul (hq_c1 j).continuous_deriv_one)).intervalIntegrable 0 1]
    have hpt : (fun t ↦ ∑ j : Fin n, (q j t * deriv (p j) t - p j t * deriv (q j) t)) =
        fun t ↦ stdSymplecticForm (β t) (deriv β t) := by
      ext t; simp only [q, p, hq_d, hp_d, Finset.sum_sub_distrib, stdSymplecticForm_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hact := hβ.action_eq_one; rw [symplecticLoopAction_def] at hact
    rw [hpt, show ∫ t in (0 : ℝ)..1, stdSymplecticForm (β t) (deriv β t) = 2 by linarith]; ring
  have hrhs : ∑ j : Fin n, 2 * (∫ t in (0 : ℝ)..1, (deriv (q j) t ^ 2 + deriv (p j) t ^ 2)) =
      2 * ∫ t in (0 : ℝ)..1, (‖(deriv β t).1‖ ^ 2 + ‖(deriv β t).2‖ ^ 2) := by
    have hi : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        IntervalIntegrable (fun t ↦ deriv (q j) t ^ 2 + deriv (p j) t ^ 2) volume 0 1 :=
      fun j _ ↦ ((((hq_c1 j).continuous_deriv_one).pow 2).fun_add
        (((hp_c1 j).continuous_deriv_one).pow 2)).intervalIntegrable 0 1
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum hi]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hq_d, hp_d, Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq]
  linarith

private lemma two_mul_sqrt_pi_le_integral_speed {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hγ : IsClarkeLoop γ) :
    2 * √Real.pi ≤ ∫ t in (0 : ℝ)..1, √(‖(deriv γ t).1‖ ^ 2 + ‖(deriv γ t).2‖ ^ 2) := by
  have hd_cont : Continuous (deriv γ) := hγ.contDiff.continuous_deriv_one
  have hd_per : Function.Periodic (deriv γ) 1 := fun τ ↦ by
    have h1 : HasDerivAt (fun x ↦ γ (x + 1)) (deriv γ (τ + 1)) τ :=
      (((hγ.contDiff.contDiffAt (x := τ + 1)).differentiableAt
        one_ne_zero).hasDerivAt).comp_add_const τ 1
    rw [show (fun x ↦ γ (x + 1)) = γ from funext hγ.periodic] at h1; exact h1.deriv.symm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let v (τ : ℝ) : ℝ := √(‖(deriv γ τ).1‖ ^ 2 + ‖(deriv γ τ).2‖ ^ 2 + ε ^ 2)
  have hv_cont : Continuous v := Real.continuous_sqrt.comp
    ((((continuous_fst.comp hd_cont).norm.pow 2).add
      ((continuous_snd.comp hd_cont).norm.pow 2)).add continuous_const)
  have hv_int (a b : ℝ) : IntervalIntegrable v volume a b := hv_cont.intervalIntegrable a b
  have hv_ge (τ : ℝ) : ε ≤ v τ := by
    dsimp only [v]; nth_rw 1 [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(deriv γ τ).1‖, sq_nonneg ‖(deriv γ τ).2‖])
  have hv_per : Function.Periodic v 1 := fun τ ↦ by dsimp only [v]; rw [hd_per τ]
  let L : ℝ := ∫ τ in (0 : ℝ)..1, v τ
  have hL_pos : 0 < L := hε.trans_le (by
    simpa [L] using intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume)) (hv_int 0 1) fun τ _ ↦ hv_ge τ)
  let s (t : ℝ) : ℝ := L⁻¹ * ∫ τ in (0 : ℝ)..t, v τ
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s 1 = 1 := by simp [s, L, inv_mul_cancel₀ hL_pos.ne']
  have hs_deriv (t : ℝ) : HasDerivAt s (L⁻¹ * v t) t :=
    ((hv_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul L⁻¹
  have hs_mono : StrictMono s := strictMono_of_deriv_pos fun t ↦ by
    rw [(hs_deriv t).deriv]; exact mul_pos (inv_pos.mpr hL_pos) (hε.trans_le (hv_ge t))
  have hs_shift (t : ℝ) : s (t + 1) = s t + 1 := by
    dsimp only [s]; rw [hv_per.intervalIntegral_add_eq_add 0 t hv_int, zero_add,
      show ∫ x in (0 : ℝ)..1, v x = L from rfl]; field_simp [hL_pos.ne']
  have hs_int (k : ℤ) : s k = k := by
    have h := hv_per.intervalIntegral_add_zsmul_eq k 0 hv_int
    simp only [zero_add, zsmul_eq_mul, mul_one] at h
    dsimp only [s]; rw [h, show ∫ x in (0 : ℝ)..1, v x = L from rfl]; field_simp [hL_pos.ne']
  have hs_diff : Differentiable ℝ s := fun t ↦ (hs_deriv t).differentiableAt
  have hs_surj : Function.Surjective s := fun y ↦ by
    let k : ℤ := ⌊y⌋
    have hmem : y ∈ Icc (s k) (s ((k : ℝ) + 1)) := ⟨by rw [hs_int]; exact Int.floor_le y,
      by rw [hs_shift, hs_int]; exact (Int.lt_floor_add_one y).le⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
      hs_diff.continuous.continuousOn hmem
    exact ⟨x, hx⟩
  let iso : ℝ ≃o ℝ := hs_mono.orderIsoOfSurjective s hs_surj; let g := iso.toHomeomorph.symm
  have hg_cont : Continuous g := iso.toHomeomorph.continuous_symm
  have hsg : ∀ y, s (g y) = y := iso.right_inv; have hgs : ∀ x, g (s x) = x := iso.left_inv
  have hg0 : g 0 = 0 := by nth_rw 1 [← hs0]; exact hgs 0
  have hg1 : g 1 = 1 := by nth_rw 1 [← hs1]; exact hgs 1
  have hg_shift (y : ℝ) : g (y + 1) = g y + 1 := by
    simpa [hgs] using congrArg g (show s (g y + 1) = y + 1 by rw [hs_shift, hsg]).symm
  have hg_deriv (y : ℝ) : HasDerivAt g (L / v (g y)) y := by
    convert HasDerivAt.of_local_left_inverse hg_cont.continuousAt (hs_deriv (g y))
      (mul_pos (inv_pos.mpr hL_pos) (hε.trans_le (hv_ge (g y)))).ne' (Eventually.of_forall hsg)
      using 1; field_simp [(hε.trans_le (hv_ge (g y))).ne', hL_pos.ne']
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hg_deriv y).differentiableAt,
    by rw [show deriv g = fun y ↦ L / v (g y) from funext fun y ↦ (hg_deriv y).deriv]
       exact continuous_const.div (hv_cont.comp hg_cont) fun y ↦ (hε.trans_le (hv_ge (g y))).ne'⟩
  let β := γ ∘ g
  have hβ_d (y : ℝ) : deriv β y = (L / v (g y)) • deriv γ (g y) :=
    ((((hγ.contDiff.contDiffAt (x := g y)).differentiableAt
      one_ne_zero).hasDerivAt).scomp y (hg_deriv y)).deriv
  have hβ : IsClarkeLoop β := ⟨hγ.contDiff.comp hg_c1, fun y ↦ by
    dsimp [β]; rw [hg_shift, hγ.periodic], by
    rw [symplecticLoopAction_def]
    let ωγ (t : ℝ) : ℝ := stdSymplecticForm (γ t) (deriv γ t)
    have hint_eq : (fun y ↦ stdSymplecticForm (β y) (deriv β y)) =
        fun y ↦ (ωγ ∘ g) y * (L / v (g y)) := funext fun y ↦ by
      rw [hβ_d y, show β y = γ (g y) from rfl, stdSymplecticForm_apply, Prod.smul_fst,
        Prod.smul_snd, real_inner_smul_right, real_inner_smul_right]
      change _ = stdSymplecticForm (γ (g y)) (deriv γ (g y)) * (L / v (g y))
      rw [stdSymplecticForm_apply]; ring
    simp_rw [hint_eq]
    rw [intervalIntegral.integral_comp_mul_deriv (fun y _ ↦ hg_deriv y)
      (continuous_const.div (hv_cont.comp hg_cont)
        fun y ↦ (hε.trans_le (hv_ge (g y))).ne').continuousOn
      (continuous_stdSymplecticForm_deriv hγ.contDiff), hg0, hg1, ← symplecticLoopAction_def]
    exact hγ.action_eq_one⟩
  have hspeed_le (y : ℝ) : ‖(deriv β y).1‖ ^ 2 + ‖(deriv β y).2‖ ^ 2 ≤ L ^ 2 := by
    rw [hβ_d y]; have hv_pos : 0 < v (g y) := hε.trans_le (hv_ge (g y))
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul,
      Real.norm_of_nonneg (div_nonneg hL_pos.le hv_pos.le)]
    have hsq_v : v (g y) ^ 2 = ‖(deriv γ (g y)).1‖ ^ 2 + ‖(deriv γ (g y)).2‖ ^ 2 + ε ^ 2 :=
      Real.sq_sqrt (by positivity)
    calc (L / v (g y) * ‖(deriv γ (g y)).1‖) ^ 2 + (L / v (g y) * ‖(deriv γ (g y)).2‖) ^ 2
        = (L / v (g y)) ^ 2 * (‖(deriv γ (g y)).1‖ ^ 2 + ‖(deriv γ (g y)).2‖ ^ 2) := by ring
      _ ≤ (L / v (g y)) ^ 2 * v (g y) ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ε]) (sq_nonneg _)
      _ = L ^ 2 := by field_simp [hv_pos.ne']
  have hL2 : 4 * Real.pi ≤ L ^ 2 := by
    have hint_le := intervalIntegral.integral_mono_on zero_le_one
      ((((continuous_fst.comp hβ.contDiff.continuous_deriv_one).norm.pow 2).fun_add
        ((continuous_snd.comp hβ.contDiff.continuous_deriv_one).norm.pow 2)).intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume)) fun y _ ↦ hspeed_le y
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_le
    exact (four_mul_pi_le_integral_norm_sq_deriv hβ).trans hint_le
  have h2pi_le_L : 2 * √Real.pi ≤ L := (abs_le_of_sq_le_sq'
    (by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; linarith) hL_pos.le).2
  have hsp_cont : Continuous (fun τ ↦ √(‖(deriv γ τ).1‖ ^ 2 + ‖(deriv γ τ).2‖ ^ 2)) :=
    Real.continuous_sqrt.comp (((continuous_fst.comp hd_cont).norm.pow 2).fun_add
      ((continuous_snd.comp hd_cont).norm.pow 2))
  have hpt (τ : ℝ) : v τ ≤ √(‖(deriv γ τ).1‖ ^ 2 + ‖(deriv γ τ).2‖ ^ 2) + ε := by
    dsimp only [v]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have := Real.sq_sqrt (add_nonneg (sq_nonneg ‖(deriv γ τ).1‖) (sq_nonneg ‖(deriv γ τ).2‖))
    nlinarith [Real.sqrt_nonneg (‖(deriv γ τ).1‖ ^ 2 + ‖(deriv γ τ).2‖ ^ 2), hε]
  have hint := intervalIntegral.integral_mono_on zero_le_one (hv_int 0 1)
    ((hsp_cont.fun_add continuous_const).intervalIntegrable (μ := volume) 0 1) fun τ _ ↦ hpt τ
  rw [intervalIntegral.integral_add (hsp_cont.intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume))] at hint
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
  exact h2pi_le_L.trans hint

/-- **Ekeland–Hofer–Zehnder Capacity of the Symplectic Ball**: for every $n \ge 1$ and $R > 0$,
$c_{\mathrm{EHZ}}(B^{2n}(R)) = \pi R^2$. -/
theorem ehzCapacity_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    ehzCapacity (symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [ehzCapacity_eq_iInf ⟨0, zero_mem_symplecticBall hR⟩ (isBounded_symplecticBall n hR)]
  refine le_antisymm ?_ (le_iInf₂ fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_)
  · refine iInf₂_le_of_le (scaledCircleLoop n 1) (isClarkeLoop_scaledCircleLoop n zero_lt_one) ?_
    have hns (c : ℝ) : ‖c • EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ ^ 2 = c ^ 2 := by
      rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, sq_abs]
    have hval (t : ℝ) : symplecticSupportFun (symplecticBall n R)
        ((deriv (scaledCircleLoop n 1) t).2, -(deriv (scaledCircleLoop n 1) t).1) =
        2 * √Real.pi * R := by
      rw [symplecticSupportFun_symplecticBall hR, (hasDerivAt_scaledCircleLoop t).deriv]
      dsimp only; rw [norm_neg, hns, hns, show (2 * √Real.pi * 1 * Real.cos (2 * Real.pi * t)) ^ 2 +
          (-2 * √Real.pi * 1⁻¹ * Real.sin (2 * Real.pi * t)) ^ 2 = (2 * √Real.pi) ^ 2 by
        rw [inv_one]; calc _ = (2 * √Real.pi) ^ 2 *
              (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by ring
          _ = (2 * √Real.pi) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one],
        Real.sqrt_sq (by positivity)]; ring
    simp_rw [hval]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    exact le_of_eq (congrArg ENNReal.ofReal (by
      calc (1 / 4 : ℝ) * (2 * √Real.pi * R) ^ 2 = (√Real.pi ^ 2) * R ^ 2 := by ring
        _ = Real.pi * R ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]))
  · simp_rw [symplecticSupportFun_symplecticBall hR, norm_neg,
      show ∀ t : ℝ, ‖(deriv γ t).2‖ ^ 2 + ‖(deriv γ t).1‖ ^ 2 =
        ‖(deriv γ t).1‖ ^ 2 + ‖(deriv γ t).2‖ ^ 2 from fun _ ↦ add_comm _ _,
      intervalIntegral.integral_const_mul]
    have hsp := two_mul_sqrt_pi_le_integral_speed hγ
    have hsq_le := sq_le_sq' (by nlinarith [Real.sqrt_pos.mpr Real.pi_pos])
      (by nlinarith : 2 * √Real.pi * R ≤
        R * ∫ x in (0 : ℝ)..1, √(‖(deriv γ x).1‖ ^ 2 + ‖(deriv γ x).2‖ ^ 2))
    have hpi_eq : Real.pi * R ^ 2 = (1 / 4 : ℝ) * (2 * √Real.pi * R) ^ 2 := by
      calc Real.pi * R ^ 2 = (√Real.pi ^ 2) * R ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
        _ = (1 / 4 : ℝ) * (2 * √Real.pi * R) ^ 2 := by ring
    linarith

/-- **Polar Symplectic Operator Norm of the Symplectic Ball**: for every $n \ge 1$ and $R > 0$,
$\|J_0\|_{B^{2n}(R)^\circ \to B^{2n}(R)} = (R^2)^{-1}$. -/
theorem polarSymplecticOpNorm_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    polarSymplecticOpNorm (symplecticBall n R) = (R ^ 2)⁻¹ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hne : (symplecticBall n R).Nonempty := ⟨0, zero_mem_symplecticBall hR⟩
  have hbdd := isBounded_symplecticBall n hR
  have hmem {w : E × E} :
      w ∈ symplecticPolar (symplecticBall n R) ↔ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ (R ^ 2)⁻¹ := by
    rw [mem_symplecticPolar_iff, show (∀ z ∈ symplecticBall n R, symplecticInner w z ≤ 1) ↔
        symplecticSupportFun (symplecticBall n R) w ≤ 1 by
      simp_rw [symplecticInner_comm w]; exact (symplecticSupportFun_le_iff hne hbdd).symm,
      symplecticSupportFun_symplecticBall hR w, ← le_inv_mul_iff₀ hR, mul_one,
      Real.sqrt_le_left (inv_nonneg.mpr hR.le), inv_pow]
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
  let u : E × E := (R⁻¹ • e₀, 0); let v : E × E := (0, R⁻¹ • e₀)
  have hu : u ∈ symplecticPolar (symplecticBall n R) := hmem.mpr (by simp [u, norm_smul, he₀])
  have hv : v ∈ symplecticPolar (symplecticBall n R) := hmem.mpr (by simp [v, norm_smul, he₀])
  have hval : symplecticInner (AlmostComplexStructure.product E u) v = (R ^ 2)⁻¹ := by
    rw [AlmostComplexStructure.product_apply, symplecticInner_apply]; simp [u, v, norm_smul, he₀]
  have hub {u' v' : E × E} (hu' : u' ∈ symplecticPolar (symplecticBall n R))
      (hv' : v' ∈ symplecticPolar (symplecticBall n R)) :
      symplecticInner (AlmostComplexStructure.product E u') v' ≤ (R ^ 2)⁻¹ := by
    have hcs : (‖u'.2‖ * ‖v'.1‖ + ‖u'.1‖ * ‖v'.2‖) ^ 2 ≤ ((R ^ 2)⁻¹) ^ 2 := by
      calc (‖u'.2‖ * ‖v'.1‖ + ‖u'.1‖ * ‖v'.2‖) ^ 2
          ≤ (‖u'.1‖ ^ 2 + ‖u'.2‖ ^ 2) * (‖v'.1‖ ^ 2 + ‖v'.2‖ ^ 2) := by
            nlinarith [sq_nonneg (‖u'.2‖ * ‖v'.2‖ - ‖u'.1‖ * ‖v'.1‖)]
        _ ≤ (R ^ 2)⁻¹ * (R ^ 2)⁻¹ :=
            mul_le_mul (hmem.mp hu') (hmem.mp hv') (by positivity) (by positivity)
        _ = ((R ^ 2)⁻¹) ^ 2 := (sq _).symm
    rw [AlmostComplexStructure.product_apply, symplecticInner_apply]
    have h1 := (real_inner_le_norm (-u'.2) v'.1).trans_eq (by rw [norm_neg])
    linarith [real_inner_le_norm u'.1 v'.2, (abs_le_of_sq_le_sq' hcs (by positivity)).2]
  rw [polarSymplecticOpNorm_def]
  exact le_antisymm (csSup_le ⟨_, u, hu, v, hv, hval.symm⟩
      (by rintro _ ⟨u', hu', v', hv', rfl⟩; exact hub hu' hv'))
    (le_csSup ⟨(R ^ 2)⁻¹, by rintro _ ⟨u', hu', v', hv', rfl⟩; exact hub hu' hv'⟩
      ⟨u, hu, v, hv, hval.symm⟩)

/-- **Degenerate Flat Lagrangian Disc Capacity**: for every $n \ge 1$,
$c_{\mathrm{EHZ}}(B^n(1) \times \{0\}) = 0$. -/
theorem ehzCapacity_ball_prod_zero_eq_zero {n : ℕ} [NeZero n] :
    ehzCapacity (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      {(0 : EuclideanSpace ℝ (Fin n))}) = 0 := by
  let D : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1 ×ˢ {0}
  have hDne : D.Nonempty := ⟨(0, 0), Metric.mem_ball_self zero_lt_one, rfl⟩
  have hDbdd : Bornology.IsBounded D := Metric.isBounded_ball.prod Bornology.isBounded_singleton
  have hbound (δ : ℝ) (hδ : 0 < δ) : ehzCapacity D ≤ ENNReal.ofReal (Real.pi * δ ^ 2) := by
    have hcl := isClarkeLoop_scaledCircleLoop n hδ
    rw [ehzCapacity_eq_iInf hDne hDbdd]
    refine iInf₂_le_of_le (scaledCircleLoop n δ) hcl (ENNReal.ofReal_le_ofReal ?_)
    have hsup_le (t : ℝ) : symplecticSupportFun D
        ((deriv (scaledCircleLoop n δ) t).2, -(deriv (scaledCircleLoop n δ) t).1) ≤
        2 * √Real.pi * δ := by
      refine (symplecticSupportFun_le_iff hDne hDbdd).mpr ?_; rintro ⟨x, y⟩ ⟨hx, rfl⟩
      rw [symplecticInner_apply, inner_zero_left, add_zero, (hasDerivAt_scaledCircleLoop t).deriv]
      dsimp only; refine (real_inner_le_norm _ _).trans ((mul_le_mul (mem_ball_zero_iff.mp hx).le ?_
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hint_le : ∫ t in (0 : ℝ)..1, symplecticSupportFun D
        ((deriv (scaledCircleLoop n δ) t).2, -(deriv (scaledCircleLoop n δ) t).1) ≤
        2 * √Real.pi * δ := by
      simpa using intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_symplecticSupportFun_rot hDne hDbdd hcl.contDiff)
        (intervalIntegrable_const (μ := volume)) fun t _ ↦ hsup_le t
    have hnn := integral_symplecticSupportFun_deriv_nonneg hDne hDbdd hcl.contDiff hcl.periodic
    have hsq := sq_le_sq' (by linarith) hint_le
    have hpi_eq : (1 / 4 : ℝ) * (2 * √Real.pi * δ) ^ 2 = Real.pi * δ ^ 2 := by
      calc (1 / 4 : ℝ) * (2 * √Real.pi * δ) ^ 2 = (√Real.pi ^ 2) * δ ^ 2 := by ring
        _ = Real.pi * δ ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    linarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
  rw [zero_add]; rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact le_top
  · set e := ε.toReal; have he : 0 < e := ENNReal.toReal_pos hε.ne' hε_top
    set δ := √(e / (2 * Real.pi)); have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos he (by positivity))
    refine (hbound δ hδ).trans ((le_of_eq ?_).trans
      ((ENNReal.ofReal_le_ofReal (half_le_self he.le)).trans_eq (ENNReal.ofReal_toReal hε_top)))
    rw [Real.sq_sqrt (div_nonneg he.le (by positivity))]; congr 1; field_simp [Real.pi_pos.ne']

end BallAndDegenerateDisc

end TauCeti
