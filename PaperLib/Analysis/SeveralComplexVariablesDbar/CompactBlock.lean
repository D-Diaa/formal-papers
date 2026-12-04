module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundHormander
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Compact Rectangular Blocks, Radial Log-Concave Weights, and Uniform Weighted `L²` `∂̄`-Solvability

Under standard Lean axioms, infrastructure on `EuclideanSpace ℂ (Fin n)` combining rectangular
block geometry,
radial sup-norm and log-concave composition plurisubharmonicity, and uniform bounded-domain
weighted `L²` Hörmander `∂̄`-solvability with constants independent of the plurisubharmonic weight.

## Main declarations

* `Complex.compactRectBlock`, `Complex.openRectBlock`, `Complex.isCompact_compactRectBlock`,
  `Complex.isClosed_compactRectBlock`, `Complex.isOpen_openRectBlock`,
  `Complex.convex_compactRectBlock`, `Complex.convex_openRectBlock`,
  `Complex.isBounded_openRectBlock`, `Complex.isBounded_compactRectBlock`,
  `Complex.compactRectBlock_subset_openRectBlock`, `Complex.exists_openRectBlock_subset_ball`,
  `Complex.isPseudoconvex_of_isOpen_of_convex_euclideanSpace`,
  `Complex.isPseudoconvex_openRectBlock`.
* `Complex.supCoordNorm`, `Complex.isPlurisubharmonicOn_norm_complex`,
  `Complex.isPlurisubharmonicOn_supCoordNorm`, `Complex.contDiff_norm_sq_euclideanSpace`,
  `Complex.isPlurisubharmonicOn_norm_sq`.
* `Complex.IsRadialLogConcaveOn`, `Complex.isRadialLogConcaveOn_of_deriv_nonpos`,
  `Complex.isRadialLogConcaveOn_exp_neg_integral`,
  `Complex.not_isRadialLogConcaveOn_one_add_exp_neg`,
  `Complex.convexOn_and_monotoneOn_neg_log_comp_exp_neg`,
  `Complex.isPlurisubharmonicOn_neg_two_mul_log_comp`,
  `Complex.isPlurisubharmonicOn_neg_two_mul_log_supCoordNorm`,
  `Complex.isPlurisubharmonicOn_neg_two_mul_log_norm_sq`.
* `Complex.weightedCurvatureQuad_norm_sq_sub_one`,
  `Complex.exists_dbar_solution_psh_weighted_l2_of_subset_ball`,
  `Complex.exists_dbar_solution_psh_weighted_l2_openRectBlock`,
  `Complex.exists_dbar_solution_radial_log_concave_family_of_subset_ball`,
  `Complex.exists_dbar_solution_radial_log_concave_family_openRectBlock`,
  `Complex.witness_radial_log_concave_dbar_fin2`.
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology

namespace Complex

/-! ### Compact and Open Rectangular Blocks in `EuclideanSpace ℂ (Fin n)` -/

section RectBlocks

variable {n : ℕ}

/-- The closed rectangular block `{z | ∀ i, a i ≤ Re(z_i) ≤ b i ∧ c i ≤ Im(z_i) ≤ d i}`. -/
def compactRectBlock (a b c d : Fin n → ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ i, a i ≤ (z i).re ∧ (z i).re ≤ b i ∧ c i ≤ (z i).im ∧ (z i).im ≤ d i}

/-- Explicit unfolding of `Complex.compactRectBlock`. -/
theorem compactRectBlock_def (a b c d : Fin n → ℝ) :
    compactRectBlock a b c d =
      {z | ∀ i, a i ≤ (z i).re ∧ (z i).re ≤ b i ∧ c i ≤ (z i).im ∧ (z i).im ≤ d i} := rfl

/-- Membership characterization for `Complex.compactRectBlock`. -/
@[simp, grind =]
theorem mem_compactRectBlock_iff {a b c d : Fin n → ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ compactRectBlock a b c d ↔
      ∀ i, a i ≤ (z i).re ∧ (z i).re ≤ b i ∧ c i ≤ (z i).im ∧ (z i).im ≤ d i := Iff.rfl

/-- The open rectangular block `{z | ∀ i, a i < Re(z_i) < b i ∧ c i < Im(z_i) < d i}`. -/
def openRectBlock (a b c d : Fin n → ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ i, a i < (z i).re ∧ (z i).re < b i ∧ c i < (z i).im ∧ (z i).im < d i}

/-- Explicit unfolding of `Complex.openRectBlock`. -/
theorem openRectBlock_def (a b c d : Fin n → ℝ) :
    openRectBlock a b c d =
      {z | ∀ i, a i < (z i).re ∧ (z i).re < b i ∧ c i < (z i).im ∧ (z i).im < d i} := rfl

/-- Membership characterization for `Complex.openRectBlock`. -/
@[simp, grind =]
theorem mem_openRectBlock_iff {a b c d : Fin n → ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ openRectBlock a b c d ↔
      ∀ i, a i < (z i).re ∧ (z i).re < b i ∧ c i < (z i).im ∧ (z i).im < d i := Iff.rfl

private noncomputable def rectBlockHomeomorph (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₜ (Fin n → ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℂ).toHomeomorph.trans
    (Homeomorph.piCongrRight fun _ ↦ Complex.equivRealProdCLM.toHomeomorph)

private lemma compactRectBlock_eq_preimage (a b c d : Fin n → ℝ) :
    compactRectBlock a b c d =
      rectBlockHomeomorph n ⁻¹' (univ.pi fun i ↦ Icc (a i) (b i) ×ˢ Icc (c i) (d i)) := by
  ext z
  simp only [mem_compactRectBlock_iff, mem_preimage, Set.mem_pi, mem_univ, mem_prod, mem_Icc,
    forall_true_left, rectBlockHomeomorph, Homeomorph.trans_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.piCongrRight_apply]
  exact forall_congr' fun i ↦ by
    change _ ↔ (a i ≤ (z i).re ∧ (z i).re ≤ b i) ∧ (c i ≤ (z i).im ∧ (z i).im ≤ d i); tauto

private lemma openRectBlock_eq_preimage (a b c d : Fin n → ℝ) :
    openRectBlock a b c d =
      rectBlockHomeomorph n ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i) ×ˢ Ioo (c i) (d i)) := by
  ext z
  simp only [mem_openRectBlock_iff, mem_preimage, Set.mem_pi, mem_univ, mem_prod, mem_Ioo,
    forall_true_left, rectBlockHomeomorph, Homeomorph.trans_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.piCongrRight_apply]
  exact forall_congr' fun i ↦ by
    change _ ↔ (a i < (z i).re ∧ (z i).re < b i) ∧ (c i < (z i).im ∧ (z i).im < d i); tauto

/-- Every closed rectangular block `Complex.compactRectBlock a b c d` is compact. -/
theorem isCompact_compactRectBlock (a b c d : Fin n → ℝ) :
    IsCompact (compactRectBlock a b c d) := by
  rw [compactRectBlock_eq_preimage, (rectBlockHomeomorph n).isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_Icc

/-- Every closed rectangular block `Complex.compactRectBlock a b c d` is closed. -/
theorem isClosed_compactRectBlock (a b c d : Fin n → ℝ) :
    IsClosed (compactRectBlock a b c d) := (isCompact_compactRectBlock a b c d).isClosed

/-- Every closed rectangular block `Complex.compactRectBlock a b c d` is bounded. -/
theorem isBounded_compactRectBlock (a b c d : Fin n → ℝ) :
    IsBounded (compactRectBlock a b c d) := (isCompact_compactRectBlock a b c d).isBounded

/-- Every open rectangular block `Complex.openRectBlock a b c d` is open. -/
theorem isOpen_openRectBlock (a b c d : Fin n → ℝ) :
    IsOpen (openRectBlock a b c d) := by
  rw [openRectBlock_eq_preimage]
  exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo.prod isOpen_Ioo).preimage
    (rectBlockHomeomorph n).continuous

/-- Every open rectangular block is contained in the corresponding compact rectangular block. -/
theorem openRectBlock_subset_compactRectBlock (a b c d : Fin n → ℝ) :
    openRectBlock a b c d ⊆ compactRectBlock a b c d :=
  fun _ hz i ↦ ⟨(hz i).1.le, (hz i).2.1.le, (hz i).2.2.1.le, (hz i).2.2.2.le⟩

/-- Every open rectangular block `Complex.openRectBlock a b c d` is bounded. -/
theorem isBounded_openRectBlock (a b c d : Fin n → ℝ) :
    IsBounded (openRectBlock a b c d) :=
  (isBounded_compactRectBlock a b c d).subset (openRectBlock_subset_compactRectBlock a b c d)

/-- Every compact rectangular block is `ℝ`-convex. -/
theorem convex_compactRectBlock (a b c d : Fin n → ℝ) :
    Convex ℝ (compactRectBlock a b c d) := fun _ hx _ hy _ _ hs ht hst i ↦ by
  have h1 := convex_Icc (a i) (b i) ⟨(hx i).1, (hx i).2.1⟩ ⟨(hy i).1, (hy i).2.1⟩ hs ht hst
  have h2 := convex_Icc (c i) (d i) ⟨(hx i).2.2.1, (hx i).2.2.2⟩ ⟨(hy i).2.2.1, (hy i).2.2.2⟩
    hs ht hst
  simp only [smul_eq_mul, mem_Icc] at h1 h2; simpa using ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Every open rectangular block is `ℝ`-convex. -/
theorem convex_openRectBlock (a b c d : Fin n → ℝ) :
    Convex ℝ (openRectBlock a b c d) := fun _ hx _ hy _ _ hs ht hst i ↦ by
  have h1 := convex_Ioo (a i) (b i) ⟨(hx i).1, (hx i).2.1⟩ ⟨(hy i).1, (hy i).2.1⟩ hs ht hst
  have h2 := convex_Ioo (c i) (d i) ⟨(hx i).2.2.1, (hx i).2.2.2⟩ ⟨(hy i).2.2.1, (hy i).2.2.2⟩
    hs ht hst
  simp only [smul_eq_mul, mem_Ioo] at h1 h2; simpa using ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Strict coordinatewise widening embeds `compactRectBlock` into `openRectBlock`. -/
theorem compactRectBlock_subset_openRectBlock {a b c d a' b' c' d' : Fin n → ℝ}
    (ha : ∀ i, a' i < a i) (hb : ∀ i, b i < b' i) (hc : ∀ i, c' i < c i) (hd : ∀ i, d i < d' i) :
    compactRectBlock a b c d ⊆ openRectBlock a' b' c' d' :=
  fun _ hz i ↦ ⟨(ha i).trans_le (hz i).1, (hz i).2.1.trans_lt (hb i),
    (hc i).trans_le (hz i).2.2.1, (hz i).2.2.2.trans_lt (hd i)⟩

/-- Every open rectangular block is contained in an open ball `Metric.ball 0 R` (`0 < R`). -/
theorem exists_openRectBlock_subset_ball (a b c d : Fin n → ℝ) :
    ∃ R : ℝ, 0 < R ∧ openRectBlock a b c d ⊆ Metric.ball 0 R := by
  obtain ⟨R, hR⟩ := (isBounded_openRectBlock a b c d).subset_ball 0
  exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left R 1))⟩

/-- Every open ball `Metric.ball z₀ r` (`0 < r`) contains an open rectangular block around `z₀`. -/
theorem exists_mem_openRectBlock_subset_ball (z₀ : EuclideanSpace ℂ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ a b c d : Fin n → ℝ,
      z₀ ∈ openRectBlock a b c d ∧ openRectBlock a b c d ⊆ Metric.ball z₀ r := by
  let δ : ℝ := r / (2 * (n + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  refine ⟨fun i ↦ (z₀ i).re - δ, fun i ↦ (z₀ i).re + δ,
    fun i ↦ (z₀ i).im - δ, fun i ↦ (z₀ i).im + δ,
    fun _ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩, fun z hz ↦ ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hsq : ‖z - z₀‖ ^ 2 < r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin n) : ‖(z - z₀) i‖ ^ 2 ≤ 2 * δ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      obtain ⟨h1, h2, h3, h4⟩ := hz i
      have hre : |((z - z₀) i).re| ≤ δ := by
        rw [PiLp.sub_apply, Complex.sub_re, abs_le]; exact ⟨by linarith, by linarith⟩
      have him : |((z - z₀) i).im| ≤ δ := by
        rw [PiLp.sub_apply, Complex.sub_im, abs_le]; exact ⟨by linarith, by linarith⟩
      nlinarith [abs_le.mp hre, abs_le.mp him]
    calc ∑ i : Fin n, ‖(z - z₀) i‖ ^ 2 ≤ (n : ℝ) * (2 * δ ^ 2) := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
      _ < r ^ 2 := by
          have hden : 0 < 2 * (n + 1 : ℝ) ^ 2 := by positivity
          rw [show 2 * δ ^ 2 = r ^ 2 / (2 * (n + 1 : ℝ) ^ 2) by
            dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < n + 1).ne'],
            mul_div_assoc', div_lt_iff₀ hden]
          have hlt : (n : ℝ) < 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [sq_pos_of_pos hr]
  nlinarith [norm_nonneg (z - z₀)]

/-- Every geometrically `ℝ`-convex open subset of `EuclideanSpace ℂ (Fin n)` is pseudoconvex. -/
theorem isPseudoconvex_of_isOpen_of_convex_euclideanSpace {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) : IsPseudoconvex Ω := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  rw [← isPseudoconvex_image_continuousLinearEquiv e]
  exact isPseudoconvex_of_isOpen_of_convex (e.toHomeomorph.isOpenMap Ω hΩ)
    (hconv.linear_image (e.toLinearMap.restrictScalars ℝ))

/-- Every open rectangular block `Complex.openRectBlock a b c d` is pseudoconvex. -/
theorem isPseudoconvex_openRectBlock (a b c d : Fin n → ℝ) :
    IsPseudoconvex (openRectBlock a b c d) :=
  isPseudoconvex_of_isOpen_of_convex_euclideanSpace
    (isOpen_openRectBlock a b c d) (convex_openRectBlock a b c d)

end RectBlocks

/-! ### Radial Sup-Norm and Plurisubharmonicity -/

section SupNormAndPsh

variable {n : ℕ}

/-- Coordinate supremum norm `max_i ‖z_i‖` on `EuclideanSpace ℂ (Fin n)`, defined in `ℝ≥0` so
`supCoordNorm 0 = 0` cleanly for every `n : ℕ` including `n = 0`. -/
noncomputable def supCoordNorm {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ ‖z i‖₊ : ℝ≥0) : ℝ)

/-- Explicit unfolding of `Complex.supCoordNorm`. -/
theorem supCoordNorm_def (z : EuclideanSpace ℂ (Fin n)) :
    supCoordNorm z = ((Finset.univ.sup fun i : Fin n ↦ ‖z i‖₊ : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `Complex.supCoordNorm`. -/
theorem supCoordNorm_nonneg (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ supCoordNorm z :=
  NNReal.coe_nonneg _

/-- The coordinate supremum norm of `0` is `0`. -/
@[simp, grind =]
theorem supCoordNorm_zero : supCoordNorm (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  simp [supCoordNorm_def]

/-- Every coordinate modulus is bounded above by `Complex.supCoordNorm`. -/
theorem norm_apply_le_supCoordNorm (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ‖z i‖ ≤ supCoordNorm z := by
  rw [supCoordNorm_def]
  exact_mod_cast Finset.le_sup (f := fun j : Fin n ↦ ‖z j‖₊) (Finset.mem_univ i)

/-- Upper-bound characterization of `Complex.supCoordNorm` against a nonnegative threshold `r`. -/
theorem supCoordNorm_le_iff {z : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    supCoordNorm z ≤ r ↔ ∀ i : Fin n, ‖z i‖ ≤ r := by
  refine ⟨fun h i ↦ (norm_apply_le_supCoordNorm z i).trans h, fun h ↦ ?_⟩
  rw [supCoordNorm_def]
  have hnn : (Finset.univ.sup fun i : Fin n ↦ ‖z i‖₊ : ℝ≥0) ≤ ⟨r, hr⟩ :=
    Finset.sup_le fun i _ ↦ by exact_mod_cast h i
  exact_mod_cast hnn

/-- The coordinate supremum norm is bounded above by the Euclidean `ℓ²` norm. -/
theorem supCoordNorm_le_norm (z : EuclideanSpace ℂ (Fin n)) : supCoordNorm z ≤ ‖z‖ :=
  (supCoordNorm_le_iff (norm_nonneg z)).mpr fun i ↦ PiLp.norm_apply_le z i

/-- Continuity of `Complex.supCoordNorm` on `EuclideanSpace ℂ (Fin n)`. -/
theorem continuous_supCoordNorm : Continuous (supCoordNorm (n := n)) := by
  classical
  have hfin : ∀ s : Finset (Fin n),
      Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ s.sup fun i ↦ ‖z i‖₊ := fun s ↦
    Finset.induction_on s continuous_const fun a s _ ih ↦ by
      simp_rw [Finset.sup_insert]
      exact (EuclideanSpace.proj a).continuous.nnNorm.sup ih
  exact NNReal.continuous_coe.comp (hfin Finset.univ)

/-- The complex modulus `z ↦ (‖z‖ : EReal)` is plurisubharmonic on `Set.univ : Set ℂ`. -/
theorem isPlurisubharmonicOn_norm_complex :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (‖z‖ : EReal)) Set.univ := by
  simpa only [id_eq, Real.rpow_one] using
    isPlurisubharmonicOn_norm_rpow (V := ℂ) isOpen_univ differentiableOn_id zero_lt_one

/-- The coordinate supremum norm `z ↦ (supCoordNorm z : EReal)` is plurisubharmonic on
`Set.univ : Set (EuclideanSpace ℂ (Fin n))`. -/
theorem isPlurisubharmonicOn_supCoordNorm :
    IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin n) ↦ (supCoordNorm z : EReal)) Set.univ := by
  classical
  have hfin : ∀ s : Finset (Fin n),
      IsPlurisubharmonicOn
        (fun z : EuclideanSpace ℂ (Fin n) ↦ (((s.sup fun i ↦ ‖z i‖₊ : ℝ≥0) : ℝ) : EReal))
        Set.univ := fun s ↦
    Finset.induction_on s
      (by simpa using isPlurisubharmonicOn_coe_const (V := EuclideanSpace ℂ (Fin n)) 0 Set.univ)
      fun a s _ ih ↦ by
        have ha : IsPlurisubharmonicOn
            (fun z : EuclideanSpace ℂ (Fin n) ↦ (‖z a‖ : EReal)) Set.univ := by
          simpa using isPlurisubharmonicOn_norm_complex.comp_continuousLinearMap
            (EuclideanSpace.proj (𝕜 := ℂ) a)
        refine (ha.max ih).congr fun z _ ↦ ?_
        change max (‖z a‖ : EReal) (((s.sup fun i ↦ ‖z i‖₊ : ℝ≥0) : ℝ) : EReal) = _
        rw [← EReal.coe_strictMono.monotone.map_max, Finset.sup_insert]
        exact congrArg (fun x : ℝ ↦ (x : EReal))
          (Monotone.map_sup (fun _ _ h ↦ NNReal.coe_le_coe.mpr h) (‖z a‖₊)
            (s.sup fun i ↦ ‖z i‖₊)).symm
  exact hfin Finset.univ

/-- The squared Euclidean norm `z ↦ ‖z‖ ^ 2` is `C²` over `ℝ` on `EuclideanSpace ℂ (Fin n)`. -/
theorem contDiff_norm_sq_euclideanSpace :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) :=
  contDiff_norm_sq ℂ

/-- The squared Euclidean norm `z ↦ (‖z‖ ^ 2 : EReal)` is plurisubharmonic on
`Set.univ : Set (EuclideanSpace ℂ (Fin n))`. -/
theorem isPlurisubharmonicOn_norm_sq :
    IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin n) ↦ (‖z‖ ^ 2 : EReal)) Set.univ := by
  refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
    contDiff_norm_sq_euclideanSpace.contDiffOn).2 fun z _ v ↦ ?_
  rw [TauCeti.leviForm_norm_sq]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

end SupNormAndPsh

/-! ### Radial Log-Concave Level Profiles and Composition Plurisubharmonicity -/

section RadialLogConcave

/-- A radial profile `h : ℝ → ℝ` is **log-concave and nonincreasing on `I`** if `h` is `C²` on
`I`, strictly positive on `I`, antitone on `I`, and `r ↦ -Real.log (h r)` is convex on `I`. -/
def IsRadialLogConcaveOn (h : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 h I ∧ (∀ r ∈ I, 0 < h r) ∧ AntitoneOn h I ∧
    ConvexOn ℝ I (fun r ↦ -Real.log (h r))

/-- Explicit unfolding of `Complex.IsRadialLogConcaveOn`. -/
theorem isRadialLogConcaveOn_def (h : ℝ → ℝ) (I : Set ℝ) :
    IsRadialLogConcaveOn h I =
      (ContDiffOn ℝ 2 h I ∧ (∀ r ∈ I, 0 < h r) ∧ AntitoneOn h I ∧
        ConvexOn ℝ I (fun r ↦ -Real.log (h r))) := rfl

/-- Characterization of `Complex.IsRadialLogConcaveOn`. -/
@[simp, grind =]
theorem isRadialLogConcaveOn_iff {h : ℝ → ℝ} {I : Set ℝ} :
    IsRadialLogConcaveOn h I ↔
      ContDiffOn ℝ 2 h I ∧ (∀ r ∈ I, 0 < h r) ∧ AntitoneOn h I ∧
        ConvexOn ℝ I (fun r ↦ -Real.log (h r)) := Iff.rfl

/-- Restriction of `Complex.IsRadialLogConcaveOn` to a convex subset `I' ⊆ I`. -/
theorem IsRadialLogConcaveOn.mono {h : ℝ → ℝ} {I I' : Set ℝ} (hh : IsRadialLogConcaveOn h I)
    (hsub : I' ⊆ I) (hconv : Convex ℝ I') : IsRadialLogConcaveOn h I' :=
  ⟨hh.1.mono hsub, fun r hr ↦ hh.2.1 r (hsub hr), hh.2.2.1.mono hsub,
    hh.2.2.2.subset hsub hconv⟩

/-- Differential criterion: on an open convex set `I ⊆ ℝ`, a strictly positive `C²` function `h`
with `h' ≤ 0` and `(h' / h)' ≤ 0` on `I` is radial log-concave on `I`. -/
theorem isRadialLogConcaveOn_of_deriv_nonpos {h : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hh_c2 : ContDiffOn ℝ 2 h I)
    (hh_pos : ∀ r ∈ I, 0 < h r) (hh_deriv : ∀ r ∈ I, deriv h r ≤ 0)
    (hh_log_deriv : ∀ r ∈ I, deriv (fun s ↦ deriv h s / h s) r ≤ 0) :
    IsRadialLogConcaveOn h I := by
  have hdiff_h : ∀ r ∈ I, DifferentiableAt ℝ h r := fun r hr ↦
    (hh_c2.contDiffAt (hI_open.mem_nhds hr)).differentiableAt (by norm_num)
  let f : ℝ → ℝ := fun r ↦ -Real.log (h r)
  have hf_c2 : ContDiffOn ℝ 2 f I := (hh_c2.log fun r hr ↦ (hh_pos r hr).ne').neg
  have hf'_c1 : ContDiffOn ℝ 1 (deriv f) I :=
    hf_c2.deriv_of_isOpen hI_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  refine ⟨hh_c2, hh_pos,
    antitoneOn_of_deriv_nonpos hI_conv hh_c2.continuousOn
      (fun r hr ↦ (hdiff_h r (interior_subset hr)).differentiableWithinAt)
      (fun r hr ↦ hh_deriv r (interior_subset hr)),
    convexOn_of_deriv2_nonneg hI_conv hf_c2.continuousOn
      (fun r hr ↦ ((hf_c2.contDiffAt (hI_open.mem_nhds (interior_subset hr))).differentiableAt
        (by norm_num)).differentiableWithinAt)
      (fun r hr ↦ ((hf'_c1.contDiffAt (hI_open.mem_nhds (interior_subset hr))).differentiableAt
        one_ne_zero).differentiableWithinAt)
      fun r hr ↦ ?_⟩
  have hev : deriv f =ᶠ[𝓝 r] -(fun s ↦ deriv h s / h s) :=
    Filter.eventually_of_mem (hI_open.mem_nhds (interior_subset hr)) fun s hs ↦
      (((hdiff_h s hs).hasDerivAt.log (hh_pos s hs).ne').neg).deriv
  change 0 ≤ deriv (deriv f) r
  rw [hev.deriv_eq, deriv.neg]
  linarith [hh_log_deriv r (interior_subset hr)]

/-- Explicit integral construction: for `C¹` nonnegative nondecreasing `H : ℝ → ℝ` and `c > 0`,
`h r = c * Real.exp (- ∫ s in (0 : ℝ)..r, H s)` satisfies `IsRadialLogConcaveOn h Set.univ`,
`∀ r, deriv h r ≤ 0`, and `∀ r, deriv (fun s ↦ deriv h s / h s) r ≤ 0`. -/
theorem isRadialLogConcaveOn_exp_neg_integral {H : ℝ → ℝ} (hH_c1 : ContDiff ℝ 1 H)
    (hH_nonneg : ∀ r, 0 ≤ H r) (hH_mono : Monotone H) {c : ℝ} (hc : 0 < c) :
    let h : ℝ → ℝ := fun r ↦ c * Real.exp (-∫ s in (0 : ℝ)..r, H s)
    IsRadialLogConcaveOn h Set.univ ∧ (∀ r, deriv h r ≤ 0) ∧
      (∀ r, deriv (fun s ↦ deriv h s / h s) r ≤ 0) := by
  intro h
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, H s
  have hF_hd : ∀ r, HasDerivAt F (H r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hH_c1.continuous.intervalIntegrable 0 r)
      (hH_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 r)) hH_c1.continuous.continuousAt
  have hF_c2 : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun r ↦ (hF_hd r).differentiableAt, fun h0 ↦ by simp at h0,
      (funext fun r ↦ (hF_hd r).deriv : deriv F = H) ▸ hH_c1⟩
  have hh_c2 : ContDiff ℝ 2 h := contDiff_const.mul (Real.contDiff_exp.comp hF_c2.neg)
  have hh_pos : ∀ r, 0 < h r := fun r ↦ mul_pos hc (Real.exp_pos _)
  have hh_hd : ∀ r, HasDerivAt h (-H r * h r) r := fun r ↦ by
    have hd : HasDerivAt (fun x ↦ c * Real.exp (-F x)) (c * (Real.exp (-F r) * (-H r))) r :=
      ((hF_hd r).neg.exp).const_mul c
    convert hd using 1; dsimp only [h, F]; ring
  have hh_deriv_le : ∀ r, deriv h r ≤ 0 := fun r ↦ by
    rw [(hh_hd r).deriv]; nlinarith [hH_nonneg r, hh_pos r]
  have hratio : (fun s ↦ deriv h s / h s) = -H := funext fun s ↦ by
    rw [Pi.neg_apply, (hh_hd s).deriv, mul_div_cancel_right₀ _ (hh_pos s).ne']
  have hh_log_deriv_le : ∀ r, deriv (fun s ↦ deriv h s / h s) r ≤ 0 := fun r ↦ by
    rw [hratio, deriv.neg]
    have htend : Tendsto (slope H r) (𝓝[>] r) (𝓝 (deriv H r)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hH_c1.differentiable one_ne_zero r).hasDerivAt).mono_left
        (nhdsWithin_mono r fun _ (hx : r < _) ↦ hx.ne')
    have hH' : 0 ≤ deriv H r := ge_of_tendsto htend <| eventually_nhdsWithin_of_forall
      fun t (ht : r < t) ↦ by
        rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr (hH_mono ht.le)) (sub_pos.mpr ht).le
    linarith
  exact ⟨isRadialLogConcaveOn_of_deriv_nonpos isOpen_univ convex_univ hh_c2.contDiffOn
    (fun r _ ↦ hh_pos r) (fun r _ ↦ hh_deriv_le r) (fun r _ ↦ hh_log_deriv_le r),
    hh_deriv_le, hh_log_deriv_le⟩

/-- Sharp negative witness: `r ↦ 1 + Real.exp (-r)` fails `IsRadialLogConcaveOn` on `Set.Ici 0`. -/
theorem not_isRadialLogConcaveOn_one_add_exp_neg :
    ¬ IsRadialLogConcaveOn (fun r ↦ 1 + Real.exp (-r)) (Set.Ici 0) := by
  intro h
  have hineq := h.2.2.2.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
    (show (2 : ℝ) ∈ Set.Ici 0 from by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h01 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
  rw [h01] at hineq
  simp only [smul_eq_mul, neg_zero, Real.exp_zero] at hineq
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11] at hineq
  have hlog : Real.log (2 * (1 + Real.exp (-2))) ≤ Real.log ((1 + Real.exp (-1)) ^ 2) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; linarith
  have hprod : 2 * (1 + Real.exp (-2)) ≤ (1 + Real.exp (-1)) ^ 2 :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have hexp_sq : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hexp_ne : Real.exp (-1) ≠ 1 := fun heq ↦ by have := congrArg Real.log heq; simp at this
  rw [hexp_sq] at hprod
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne)]

/-- Differential subharmonicity criterion in exponential coordinates: if `N` is `C²`, positive,
and nondecreasing on `(0, S)` with `(1 / t) (log N)'(t) ≤ -(log N)''(t)`, then
`g(u) = -log(N(exp(-u)))` is nondecreasing and convex on `(-log S, ∞)`. -/
theorem convexOn_and_monotoneOn_neg_log_comp_exp_neg {N : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hN_c2 : ContDiffOn ℝ 2 N (Ioo 0 S)) (hN_pos : ∀ t ∈ Ioo 0 S, 0 < N t)
    (hN_deriv : ∀ t ∈ Ioo 0 S, 0 ≤ deriv N t)
    (hN_sub : ∀ t ∈ Ioo 0 S,
      (1 / t) * deriv (fun s ↦ Real.log (N s)) t ≤ -deriv (deriv (fun s ↦ Real.log (N s))) t) :
    let g : ℝ → ℝ := fun u ↦ -Real.log (N (Real.exp (-u)))
    MonotoneOn g (Ioi (-Real.log S)) ∧ ConvexOn ℝ (Ioi (-Real.log S)) g := by
  intro g
  let I : Set ℝ := Ioi (-Real.log S)
  let L : ℝ → ℝ := fun s ↦ Real.log (N s)
  have hmap : MapsTo (fun u : ℝ ↦ Real.exp (-u)) I (Ioo 0 S) := fun u hu ↦
    ⟨Real.exp_pos (-u),
      by rw [← Real.exp_log hS]; exact Real.exp_lt_exp.mpr (by linarith [mem_Ioi.mp hu])⟩
  have hL_c2 : ContDiffOn ℝ 2 L (Ioo 0 S) := hN_c2.log fun t ht ↦ (hN_pos t ht).ne'
  have hg_c2 : ContDiffOn ℝ 2 g I :=
    (hL_c2.comp (Real.contDiff_exp.comp contDiff_neg).contDiffOn hmap).neg
  have hexp_hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := fun u ↦ by
    simpa using (hasDerivAt_id u).neg.exp
  have hg_hd : ∀ u ∈ I, HasDerivAt g (Real.exp (-u) * deriv L (Real.exp (-u))) u := fun u hu ↦ by
    have hL_hd : HasDerivAt L (deriv L (Real.exp (-u))) (Real.exp (-u)) :=
      ((hL_c2.contDiffAt (isOpen_Ioo.mem_nhds (hmap hu))).differentiableAt (by norm_num)).hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ L (Real.exp (-x)))
        (deriv L (Real.exp (-u)) * -Real.exp (-u)) u := by
      simpa only [Function.comp_def] using hL_hd.comp u (hexp_hd u)
    convert hcomp.fun_neg using 1; ring
  have hL'_c1 : ContDiffOn ℝ 1 (deriv L) (Ioo 0 S) :=
    hL_c2.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hg'_c1 : ContDiffOn ℝ 1 (deriv g) I :=
    hg_c2.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  refine ⟨monotoneOn_of_deriv_nonneg (convex_Ioi _) hg_c2.continuousOn
      (fun u hu ↦ (hg_hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have ht := hmap (interior_subset hu)
        have hL' : deriv L (Real.exp (-u)) = deriv N (Real.exp (-u)) / N (Real.exp (-u)) :=
          (((hN_c2.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
            (by norm_num)).hasDerivAt.log (hN_pos _ ht).ne').deriv
        rw [(hg_hd u (interior_subset hu)).deriv, hL']
        exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (hN_deriv _ ht) (hN_pos _ ht).le)),
    convexOn_of_deriv2_nonneg (convex_Ioi _) hg_c2.continuousOn
      (fun u hu ↦ (hg_hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ ((hg'_c1.contDiffAt (isOpen_Ioi.mem_nhds (interior_subset hu))).differentiableAt
        one_ne_zero).differentiableWithinAt)
      fun u hu ↦ ?_⟩
  have huI : u ∈ I := interior_subset hu
  have ht : Real.exp (-u) ∈ Ioo 0 S := hmap huI
  have hev : deriv g =ᶠ[𝓝 u] fun x ↦ Real.exp (-x) * deriv L (Real.exp (-x)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds huI) fun x hx ↦ (hg_hd x hx).deriv
  have hL'_hd : HasDerivAt (deriv L) (deriv (deriv L) (Real.exp (-u))) (Real.exp (-u)) :=
    ((hL'_c1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hL'_comp : HasDerivAt (fun x ↦ deriv L (Real.exp (-x)))
      (deriv (deriv L) (Real.exp (-u)) * -Real.exp (-u)) u := by
    simpa only [Function.comp_def] using hL'_hd.comp u (hexp_hd u)
  change 0 ≤ deriv (deriv g) u
  rw [hev.deriv_eq, ((hexp_hd u).fun_mul hL'_comp).deriv]
  have halg : -Real.exp (-u) * deriv L (Real.exp (-u)) +
        Real.exp (-u) * (deriv (deriv L) (Real.exp (-u)) * -Real.exp (-u)) =
      (Real.exp (-u)) ^ 2 *
        (-deriv (deriv L) (Real.exp (-u)) - (1 / Real.exp (-u)) * deriv L (Real.exp (-u))) := by
    field_simp [(Real.exp_pos (-u)).ne']; ring
  rw [halg]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hN_sub (Real.exp (-u)) ht))

/-- Composition of a radial log-concave profile `h` on `[0, ∞)` with a weight profile `N`
satisfying the differential subharmonicity criterion yields a nondecreasing convex function
`r ↦ -2 * Real.log (N (h r))` on `[0, ∞)`. -/
theorem convexOn_and_monotoneOn_neg_two_mul_log_comp {N h : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hN_c2 : ContDiffOn ℝ 2 N (Ioo 0 S)) (hN_pos : ∀ t ∈ Ioo 0 S, 0 < N t)
    (hN_deriv : ∀ t ∈ Ioo 0 S, 0 ≤ deriv N t)
    (hN_sub : ∀ t ∈ Ioo 0 S,
      (1 / t) * deriv (fun s ↦ Real.log (N s)) t ≤ -deriv (deriv (fun s ↦ Real.log (N s))) t)
    (hh : IsRadialLogConcaveOn h (Ici 0)) (hh_mem : ∀ r ∈ Ici 0, h r ∈ Ioo 0 S) :
    let ψ : ℝ → ℝ := fun r ↦ -2 * Real.log (N (h r))
    MonotoneOn ψ (Ici 0) ∧ ConvexOn ℝ (Ici 0) ψ := by
  intro ψ
  obtain ⟨hg_mono, hg_conv⟩ :=
    convexOn_and_monotoneOn_neg_log_comp_exp_neg hS hN_c2 hN_pos hN_deriv hN_sub
  let g : ℝ → ℝ := fun u ↦ -Real.log (N (Real.exp (-u)))
  let u : ℝ → ℝ := fun r ↦ -Real.log (h r)
  have hu_mem : ∀ r ∈ Ici 0, u r ∈ Ioi (-Real.log S) := fun r hr ↦
    neg_lt_neg (Real.log_lt_log (hh_mem r hr).1 (hh_mem r hr).2)
  have hu_mono : MonotoneOn u (Ici 0) := fun r₁ hr₁ r₂ hr₂ hle ↦
    neg_le_neg (Real.log_le_log (hh.2.1 r₂ hr₂) (hh.2.2.1 hr₁ hr₂ hle))
  have hψ_eq : ∀ r ∈ Ici 0, ψ r = 2 * g (u r) := fun r hr ↦ by
    dsimp only [ψ, g, u]; rw [neg_neg, Real.exp_log (hh.2.1 r hr)]; ring
  refine ⟨fun r₁ hr₁ r₂ hr₂ hle ↦ by
      rw [hψ_eq r₁ hr₁, hψ_eq r₂ hr₂]
      exact mul_le_mul_of_nonneg_left
        (hg_mono (hu_mem r₁ hr₁) (hu_mem r₂ hr₂) (hu_mono hr₁ hr₂ hle)) zero_le_two,
    convex_Ici 0, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • r₁ + b • r₂ ∈ Ici (0 : ℝ) := (convex_Ici 0) hr₁ hr₂ ha hb hab
  rw [hψ_eq _ hcomb, hψ_eq r₁ hr₁, hψ_eq r₂ hr₂]
  have htot := (hg_mono (hu_mem _ hcomb)
      ((convex_Ioi (-Real.log S)) (hu_mem r₁ hr₁) (hu_mem r₂ hr₂) ha hb hab)
      (hh.2.2.2.2 hr₁ hr₂ ha hb hab)).trans (hg_conv.2 (hu_mem r₁ hr₁) (hu_mem r₂ hr₂) ha hb hab)
  simp only [smul_eq_mul] at htot ⊢; linarith

private lemma convexOn_and_monotone_comp_max_zero {ψ : ℝ → ℝ}
    (hmono : MonotoneOn ψ (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) ψ) :
    Monotone (fun r ↦ ψ (max r 0)) ∧ ConvexOn ℝ univ (fun r ↦ ψ (max r 0)) := by
  refine ⟨fun r₁ r₂ hle ↦ hmono (le_max_right r₁ 0) (le_max_right r₂ 0) (max_le_max_right 0 hle),
    convex_univ, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
  have hmax_le : max (a • r₁ + b • r₂) 0 ≤ a • max r₁ 0 + b • max r₂ 0 := by
    simp only [smul_eq_mul]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left r₁ 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left r₂ 0) hb))
      (add_nonneg (mul_nonneg ha (le_max_right r₁ 0)) (mul_nonneg hb (le_max_right r₂ 0)))
  exact (hmono (le_max_right _ 0)
      ((convex_Ici 0) (le_max_right r₁ 0) (le_max_right r₂ 0) ha hb hab) hmax_le).trans
    (hconv.2 (le_max_right r₁ 0) (le_max_right r₂ 0) ha hb hab)

/-- Main plurisubharmonicity composition theorem: composing a continuous nonnegative PSH function
`ρ` with `-2 * Real.log (N (h ·))` yields a continuous plurisubharmonic function on `U`. -/
theorem isPlurisubharmonicOn_neg_two_mul_log_comp {n : ℕ} {N h : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hN_c2 : ContDiffOn ℝ 2 N (Ioo 0 S)) (hN_pos : ∀ t ∈ Ioo 0 S, 0 < N t)
    (hN_deriv : ∀ t ∈ Ioo 0 S, 0 ≤ deriv N t)
    (hN_sub : ∀ t ∈ Ioo 0 S,
      (1 / t) * deriv (fun s ↦ Real.log (N s)) t ≤ -deriv (deriv (fun s ↦ Real.log (N s))) t)
    (hh : IsRadialLogConcaveOn h (Ici 0)) (hh_mem : ∀ r ∈ Ici 0, h r ∈ Ioo 0 S)
    {U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hρ_cont : ContinuousOn ρ U) (hρ_nonneg : ∀ z ∈ U, 0 ≤ ρ z)
    (hρ_psh : IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) U) :
    ContinuousOn (fun z ↦ -2 * Real.log (N (h (ρ z)))) U ∧
      IsPlurisubharmonicOn (fun z ↦ ((-2 * Real.log (N (h (ρ z)))) : EReal)) U := by
  obtain ⟨hψ_mono, hψ_conv⟩ :=
    convexOn_and_monotoneOn_neg_two_mul_log_comp hS hN_c2 hN_pos hN_deriv hN_sub hh hh_mem
  obtain ⟨hχ_mono, hχ_conv⟩ := convexOn_and_monotone_comp_max_zero hψ_mono hψ_conv
  obtain ⟨hcont, hpsh⟩ := hρ_psh.comp_convexOn_monotone hρ_cont hχ_conv hχ_mono
  have heq : EqOn (fun z ↦ -2 * Real.log (N (h (max (ρ z) 0))))
      (fun z ↦ -2 * Real.log (N (h (ρ z)))) U := fun z hz ↦ by
    dsimp only; rw [max_eq_left (hρ_nonneg z hz)]
  exact ⟨hcont.congr fun z hz ↦ (heq hz).symm,
    hpsh.congr fun z hz ↦ congrArg (fun x : ℝ ↦ (x : EReal)) (heq hz)⟩

/-- Specialization of `isPlurisubharmonicOn_neg_two_mul_log_comp` to `Complex.supCoordNorm`. -/
theorem isPlurisubharmonicOn_neg_two_mul_log_supCoordNorm {n : ℕ} {N h : ℝ → ℝ} {S : ℝ}
    (hS : 0 < S) (hN_c2 : ContDiffOn ℝ 2 N (Ioo 0 S)) (hN_pos : ∀ t ∈ Ioo 0 S, 0 < N t)
    (hN_deriv : ∀ t ∈ Ioo 0 S, 0 ≤ deriv N t)
    (hN_sub : ∀ t ∈ Ioo 0 S,
      (1 / t) * deriv (fun s ↦ Real.log (N s)) t ≤ -deriv (deriv (fun s ↦ Real.log (N s))) t)
    (hh : IsRadialLogConcaveOn h (Ici 0)) (hh_mem : ∀ r ∈ Ici 0, h r ∈ Ioo 0 S) :
    Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ -2 * Real.log (N (h (supCoordNorm z)))) ∧
      IsPlurisubharmonicOn
        (fun z : EuclideanSpace ℂ (Fin n) ↦ ((-2 * Real.log (N (h (supCoordNorm z)))) : EReal))
        Set.univ := by
  obtain ⟨hcont, hpsh⟩ := isPlurisubharmonicOn_neg_two_mul_log_comp hS hN_c2 hN_pos hN_deriv
    hN_sub hh hh_mem continuous_supCoordNorm.continuousOn (fun z _ ↦ supCoordNorm_nonneg z)
    isPlurisubharmonicOn_supCoordNorm
  exact ⟨continuousOn_univ.mp hcont, hpsh⟩

/-- Global `C²` regularity of `z ↦ -2 * Real.log (N (h (‖z‖ ^ 2)))` on `ℂ^n`. -/
theorem contDiff_neg_two_mul_log_norm_sq {n : ℕ} {N h : ℝ → ℝ} {S : ℝ}
    (hN_c2 : ContDiffOn ℝ 2 N (Ioo 0 S)) (hN_pos : ∀ t ∈ Ioo 0 S, 0 < N t)
    (hh : IsRadialLogConcaveOn h (Ici 0)) (hh_mem : ∀ r ∈ Ici 0, h r ∈ Ioo 0 S) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ -2 * Real.log (N (h (‖z‖ ^ 2)))) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_const.mul
    ((hN_c2.comp (hh.1.comp contDiff_norm_sq_euclideanSpace.contDiffOn fun z _ ↦ sq_nonneg ‖z‖)
      fun z _ ↦ hh_mem (‖z‖ ^ 2) (sq_nonneg ‖z‖)).log
      fun z _ ↦ (hN_pos _ (hh_mem (‖z‖ ^ 2) (sq_nonneg ‖z‖))).ne')

/-- Global `C²` regularity and plurisubharmonicity of `z ↦ -2 * Real.log (N (h (‖z‖ ^ 2)))`. -/
theorem isPlurisubharmonicOn_neg_two_mul_log_norm_sq {n : ℕ} {N h : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hN_c2 : ContDiffOn ℝ 2 N (Ioo 0 S)) (hN_pos : ∀ t ∈ Ioo 0 S, 0 < N t)
    (hN_deriv : ∀ t ∈ Ioo 0 S, 0 ≤ deriv N t)
    (hN_sub : ∀ t ∈ Ioo 0 S,
      (1 / t) * deriv (fun s ↦ Real.log (N s)) t ≤ -deriv (deriv (fun s ↦ Real.log (N s))) t)
    (hh : IsRadialLogConcaveOn h (Ici 0)) (hh_mem : ∀ r ∈ Ici 0, h r ∈ Ioo 0 S) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ -2 * Real.log (N (h (‖z‖ ^ 2)))) ∧
      IsPlurisubharmonicOn
        (fun z : EuclideanSpace ℂ (Fin n) ↦ ((-2 * Real.log (N (h (‖z‖ ^ 2)))) : EReal))
        Set.univ :=
  ⟨contDiff_neg_two_mul_log_norm_sq hN_c2 hN_pos hh hh_mem,
    (isPlurisubharmonicOn_neg_two_mul_log_comp hS hN_c2 hN_pos hN_deriv hN_sub hh hh_mem
      contDiff_norm_sq_euclideanSpace.continuous.continuousOn (fun z _ ↦ sq_nonneg ‖z‖)
      isPlurisubharmonicOn_norm_sq).2⟩

end RadialLogConcave

/-! ### Uniform Bounded-Domain Weighted `L²` Hörmander `∂̄`-Solvability -/

section UniformBoundedWeightedL2

/-- Exact evaluation of `Complex.weightedCurvatureQuad` for `w ↦ ‖w‖ ^ 2 - 1`: at bidegree
`(0, q + 1)`, it equals `(q + 1)⁻¹` times the pointwise squared Euclidean norm of `v`. -/
theorem weightedCurvatureQuad_norm_sq_sub_one {n q : ℕ} (v : DolbeaultForm n (q + 1))
    (z : EuclideanSpace ℂ (Fin n)) :
    weightedCurvatureQuad (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - 1) v z =
      ((q + 1 : ℝ)⁻¹) * ∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2 := by
  have hinv :
      (((q + 1 : ℕ) : ℂ) • (1 : Matrix (Fin (q + 1) ↪o Fin n) (Fin (q + 1) ↪o Fin n) ℂ))⁻¹ =
        (((q + 1 : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin (q + 1) ↪o Fin n) (Fin (q + 1) ↪o Fin n) ℂ) :=
    Matrix.inv_eq_left_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)), one_smul, Matrix.mul_one]
  rw [weightedCurvatureQuad_apply, compoundCurvatureMatrix_norm_sq_sub_one, hinv,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    show (((q + 1 : ℕ) : ℂ)⁻¹) = (((q + 1 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, dotProduct, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun I _ ↦ by
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]

/-- Uniform bounded-domain weighted `L²` Hörmander `∂̄`-solvability: for `1 ≤ n`, `q + 1 ≤ n`, and
`R : ℝ`, there exists `C > 0` depending only on `(n, q, R)` — independent of `D` and `φ` — giving
weighted `L²` `∂̄`-solutions on every pseudoconvex `D ⊆ Metric.ball 0 R` and `C²` PSH weight `φ`. -/
theorem exists_dbar_solution_psh_weighted_l2_of_subset_ball {n q : ℕ} (hn : 1 ≤ n)
    (hqn : q + 1 ≤ n) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D → D ⊆ Metric.ball 0 R →
        ∀ (φ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
          ContDiffOn ℝ 2 φ D →
          IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) D →
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (weightedL2Density φ v) D volume →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density φ u) D volume ∧
            ∫ z in D, weightedL2Density φ u z ≤ C * ∫ z in D, weightedL2Density φ v z := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_dbar_solution_add_psh_weighted_l2 hn hqn
  let C : ℝ := C₀ * ((q + 1 : ℝ)⁻¹ * Real.exp (R ^ 2))
  refine ⟨C, by positivity, fun D hD hD_sub φ v hφ_c2 hφ_psh hv_cl hv_int ↦ ?_⟩
  have hD_open : IsOpen D := hD.isOpen
  let ρ₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
  have hρ₀_sm : IsSmoothCompoundPosWeightOn (q + 1) D ρ₀ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact isSmoothCompoundPosWeightOn_norm_sq_sub_one (n := m) (q := q) D
  have hdom_le : ∀ z ∈ D,
      weightedCurvatureQuad ρ₀ v z * Real.exp (-(ρ₀ + φ) z) ≤
        ((q + 1 : ℝ)⁻¹ * Real.exp 1) * weightedL2Density φ v z := fun z _ ↦ by
    rw [show weightedCurvatureQuad ρ₀ v z * Real.exp (-(ρ₀ + φ) z) =
        ((q + 1 : ℝ)⁻¹ * Real.exp (1 - ‖z‖ ^ 2)) * weightedL2Density φ v z by
      rw [weightedCurvatureQuad_norm_sq_sub_one, weightedL2Density_apply, Pi.add_apply, neg_add,
        Real.exp_add, show -ρ₀ z = 1 - ‖z‖ ^ 2 by dsimp only [ρ₀]; ring]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z‖]))
        (by positivity)) (weightedL2Density_nonneg φ v z)
  have hint_dom :
      IntegrableOn (fun z ↦ weightedCurvatureQuad ρ₀ v z * Real.exp (-(ρ₀ + φ) z)) D volume := by
    refine (hv_int.const_mul ((q + 1 : ℝ)⁻¹ * Real.exp 1)).mono'
      (((continuousOn_weightedCurvatureQuad hD_open hρ₀_sm.1 hρ₀_sm.2.2
        fun I ↦ ((isClosedDolbeaultFormOn_iff.mp hv_cl).1 I).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn
          (hρ₀_sm.1.continuousOn.add hφ_c2.continuousOn).neg)).aestronglyMeasurable
        hD_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (weightedCurvatureQuad_nonneg (hρ₀_sm.2.2 z hz) v)
      (Real.exp_nonneg _))]
    exact hdom_le z hz
  obtain ⟨u, hu_sol, hu_int_add, hu_le_add⟩ :=
    hC₀ D hD ρ₀ φ v hρ₀_sm hφ_c2 hφ_psh hv_cl hint_dom
  have hu_pt_le : ∀ z ∈ D,
      weightedL2Density φ u z ≤ Real.exp (R ^ 2 - 1) * weightedL2Density (ρ₀ + φ) u z :=
    fun z hz ↦ by
      have hnorm : ‖z‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp (hD_sub hz)).le 2
      rw [weightedL2Density_apply, weightedL2Density_apply, Pi.add_apply, neg_add, Real.exp_add,
        show Real.exp (R ^ 2 - 1) *
            ((∑ I : Fin q ↪o Fin n, ‖u I z‖ ^ 2) * (Real.exp (-ρ₀ z) * Real.exp (-φ z))) =
          Real.exp ((R ^ 2 - 1) + -ρ₀ z) *
            ((∑ I : Fin q ↪o Fin n, ‖u I z‖ ^ 2) * Real.exp (-φ z)) by rw [Real.exp_add]; ring]
      exact le_mul_of_one_le_left (weightedL2Density_nonneg φ u z)
        (Real.one_le_exp (by dsimp only [ρ₀]; linarith))
  have hu_int : IntegrableOn (weightedL2Density φ u) D volume := by
    refine (hu_int_add.const_mul (Real.exp (R ^ 2 - 1))).mono'
      (((continuousOn_finsetSum Finset.univ fun I _ ↦ ((hu_sol.1 I).continuousOn.norm).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ_c2.continuousOn.neg)).aestronglyMeasurable
        hD_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
    rw [Real.norm_of_nonneg (weightedL2Density_nonneg φ u z)]
    exact hu_pt_le z hz
  refine ⟨u, hu_sol, hu_int, ?_⟩
  have h1 : ∫ z in D, weightedL2Density φ u z ≤
      Real.exp (R ^ 2 - 1) * ∫ z in D, weightedL2Density (ρ₀ + φ) u z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hu_int (hu_int_add.const_mul _) hD_open.measurableSet hu_pt_le
  have h2 : ∫ z in D, weightedCurvatureQuad ρ₀ v z * Real.exp (-(ρ₀ + φ) z) ≤
      ((q + 1 : ℝ)⁻¹ * Real.exp 1) * ∫ z in D, weightedL2Density φ v z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_dom (hv_int.const_mul _) hD_open.measurableSet hdom_le
  have hexp_id : Real.exp (R ^ 2 - 1) * (C₀ * ((q + 1 : ℝ)⁻¹ * Real.exp 1)) = C := by
    dsimp only [C]
    rw [show Real.exp (R ^ 2 - 1) * (C₀ * ((q + 1 : ℝ)⁻¹ * Real.exp 1)) =
      C₀ * ((q + 1 : ℝ)⁻¹ * (Real.exp (R ^ 2 - 1) * Real.exp 1)) by ring, ← Real.exp_add]
    ring_nf
  calc ∫ z in D, weightedL2Density φ u z
      ≤ Real.exp (R ^ 2 - 1) * ∫ z in D, weightedL2Density (ρ₀ + φ) u z := h1
    _ ≤ Real.exp (R ^ 2 - 1) *
          (C₀ * ∫ z in D, weightedCurvatureQuad ρ₀ v z * Real.exp (-(ρ₀ + φ) z)) :=
        mul_le_mul_of_nonneg_left hu_le_add (Real.exp_nonneg _)
    _ ≤ Real.exp (R ^ 2 - 1) *
          (C₀ * (((q + 1 : ℝ)⁻¹ * Real.exp 1) * ∫ z in D, weightedL2Density φ v z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC₀_pos.le) (Real.exp_nonneg _)
    _ = C * ∫ z in D, weightedL2Density φ v z := by rw [← hexp_id]; ring

/-- Uniform weighted `L²` `∂̄`-solvability on an open rectangular block `openRectBlock a b c d`
with a weight-independent constant `C > 0`. -/
theorem exists_dbar_solution_psh_weighted_l2_openRectBlock {n q : ℕ} (hn : 1 ≤ n)
    (hqn : q + 1 ≤ n) (a b c d : Fin n → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
        ContDiffOn ℝ 2 φ (openRectBlock a b c d) →
        IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) (openRectBlock a b c d) →
        IsClosedDolbeaultFormOn (openRectBlock a b c d) v →
        IntegrableOn (weightedL2Density φ v) (openRectBlock a b c d) volume →
        ∃ u : DolbeaultForm n q,
          IsDbarSolutionOn (openRectBlock a b c d) v u ∧
          IntegrableOn (weightedL2Density φ u) (openRectBlock a b c d) volume ∧
          ∫ z in openRectBlock a b c d, weightedL2Density φ u z ≤
            C * ∫ z in openRectBlock a b c d, weightedL2Density φ v z := by
  obtain ⟨R, _, hsub⟩ := exists_openRectBlock_subset_ball a b c d
  obtain ⟨C, hC_pos, hC⟩ := exists_dbar_solution_psh_weighted_l2_of_subset_ball hn hqn R
  exact ⟨C, hC_pos, fun φ v ↦
    hC (openRectBlock a b c d) (isPseudoconvex_openRectBlock a b c d) hsub φ v⟩

/-- Family-uniform weighted `L²` `∂̄`-solvability for radial log-concave weights
`W_j z = -2 * Real.log (N j (h (‖z‖ ^ 2)))` on pseudoconvex `D ⊆ Metric.ball 0 R` with a
`j`-independent constant `C > 0`. -/
theorem exists_dbar_solution_radial_log_concave_family_of_subset_ball {n q : ℕ} {ι : Type*}
    (hn : 1 ≤ n) (hqn : q + 1 ≤ n) (R : ℝ)
    {S : ι → ℝ} (hS : ∀ j, 0 < S j) {N : ι → ℝ → ℝ} {h : ℝ → ℝ}
    (hN_c2 : ∀ j, ContDiffOn ℝ 2 (N j) (Ioo 0 (S j)))
    (hN_pos : ∀ j, ∀ t ∈ Ioo 0 (S j), 0 < N j t)
    (hN_deriv : ∀ j, ∀ t ∈ Ioo 0 (S j), 0 ≤ deriv (N j) t)
    (hN_sub : ∀ j, ∀ t ∈ Ioo 0 (S j),
      (1 / t) * deriv (fun s ↦ Real.log (N j s)) t ≤
        -deriv (deriv (fun s ↦ Real.log (N j s))) t)
    (hh : IsRadialLogConcaveOn h (Ici 0)) (hh_mem : ∀ j, ∀ r ∈ Ici 0, h r ∈ Ioo 0 (S j)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D → D ⊆ Metric.ball 0 R →
        ∀ (j : ι) (v : DolbeaultForm n (q + 1)),
          let W : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -2 * Real.log (N j (h (‖z‖ ^ 2)))
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (weightedL2Density W v) D volume →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density W u) D volume ∧
            ∫ z in D, weightedL2Density W u z ≤ C * ∫ z in D, weightedL2Density W v z := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dbar_solution_psh_weighted_l2_of_subset_ball hn hqn R
  refine ⟨C, hC_pos, fun D hD hD_sub j v ↦ ?_⟩
  obtain ⟨hW_c2, hW_psh⟩ := isPlurisubharmonicOn_neg_two_mul_log_norm_sq (n := n) (hS j)
    (hN_c2 j) (hN_pos j) (hN_deriv j) (hN_sub j) hh (hh_mem j)
  exact hC D hD hD_sub _ v hW_c2.contDiffOn (hW_psh.mono (subset_univ D))

/-- Family-uniform weighted `L²` `∂̄`-solvability for radial log-concave weights
`W_j z = -2 * Real.log (N j (h (‖z‖ ^ 2)))` on `openRectBlock a b c d`. -/
theorem exists_dbar_solution_radial_log_concave_family_openRectBlock {n q : ℕ} {ι : Type*}
    (hn : 1 ≤ n) (hqn : q + 1 ≤ n) (a b c d : Fin n → ℝ)
    {S : ι → ℝ} (hS : ∀ j, 0 < S j) {N : ι → ℝ → ℝ} {h : ℝ → ℝ}
    (hN_c2 : ∀ j, ContDiffOn ℝ 2 (N j) (Ioo 0 (S j)))
    (hN_pos : ∀ j, ∀ t ∈ Ioo 0 (S j), 0 < N j t)
    (hN_deriv : ∀ j, ∀ t ∈ Ioo 0 (S j), 0 ≤ deriv (N j) t)
    (hN_sub : ∀ j, ∀ t ∈ Ioo 0 (S j),
      (1 / t) * deriv (fun s ↦ Real.log (N j s)) t ≤
        -deriv (deriv (fun s ↦ Real.log (N j s))) t)
    (hh : IsRadialLogConcaveOn h (Ici 0)) (hh_mem : ∀ j, ∀ r ∈ Ici 0, h r ∈ Ioo 0 (S j)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j : ι) (v : DolbeaultForm n (q + 1)),
        let W : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -2 * Real.log (N j (h (‖z‖ ^ 2)))
        IsClosedDolbeaultFormOn (openRectBlock a b c d) v →
        IntegrableOn (weightedL2Density W v) (openRectBlock a b c d) volume →
        ∃ u : DolbeaultForm n q,
          IsDbarSolutionOn (openRectBlock a b c d) v u ∧
          IntegrableOn (weightedL2Density W u) (openRectBlock a b c d) volume ∧
          ∫ z in openRectBlock a b c d, weightedL2Density W u z ≤
            C * ∫ z in openRectBlock a b c d, weightedL2Density W v z := by
  obtain ⟨R, _, hsub⟩ := exists_openRectBlock_subset_ball a b c d
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_dbar_solution_radial_log_concave_family_of_subset_ball hn hqn R hS hN_c2 hN_pos
      hN_deriv hN_sub hh hh_mem
  exact ⟨C, hC_pos, fun j v ↦
    hC (openRectBlock a b c d) (isPseudoconvex_openRectBlock a b c d) hsub j v⟩

/-- Concrete nontrivial witness on `EuclideanSpace ℂ (Fin 2)` with `N t = t ^ 2` on `(0, 1)`,
`h r = Real.exp (-r) / 2`, and the open unit rectangular block `openRectBlock (-1) 1 (-1) 1`. -/
theorem witness_radial_log_concave_dbar_fin2 :
    let N : ℝ → ℝ := fun t ↦ t ^ 2
    let h : ℝ → ℝ := fun r ↦ Real.exp (-r) / 2
    let W : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ -2 * Real.log (N (h (‖z‖ ^ 2)))
    let D : Set (EuclideanSpace ℂ (Fin 2)) :=
      openRectBlock (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1)
    let K : Set (EuclideanSpace ℂ (Fin 2)) :=
      compactRectBlock (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2)
    IsRadialLogConcaveOn h (Ici 0) ∧
    ContDiff ℝ 2 W ∧
    IsPlurisubharmonicOn (fun z ↦ (W z : EReal)) Set.univ ∧
    D.Nonempty ∧ IsPseudoconvex D ∧ K ⊆ D ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ v : DolbeaultForm 2 1,
        IsClosedDolbeaultFormOn D v →
        IntegrableOn (weightedL2Density W v) D volume →
        ∃ u : DolbeaultForm 2 0,
          IsDbarSolutionOn D v u ∧
          IntegrableOn (weightedL2Density W u) D volume ∧
          ∫ z in D, weightedL2Density W u z ≤ C * ∫ z in D, weightedL2Density W v z := by
  intro N h W D K
  have hh_ici : IsRadialLogConcaveOn h (Ici 0) := by
    have hh_eq : h = fun r ↦ (1 / 2 : ℝ) * Real.exp (-∫ _s in (0 : ℝ)..r, (1 : ℝ)) :=
      funext fun r ↦ by simp [h, intervalIntegral.integral_const, div_eq_inv_mul]
    exact (hh_eq ▸ (isRadialLogConcaveOn_exp_neg_integral contDiff_const (fun _ ↦ zero_le_one)
      monotone_const (by norm_num : (0 : ℝ) < 1 / 2)).1).mono (subset_univ _) (convex_Ici 0)
  have hh_mem : ∀ r ∈ Ici (0 : ℝ), h r ∈ Ioo (0 : ℝ) 1 := fun r hr ↦
    ⟨by dsimp only [h]; positivity, by
      have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hr])
      dsimp only [h]; linarith⟩
  have hN_sub : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 / t) * deriv (fun s ↦ Real.log (N s)) t ≤
        -deriv (deriv (fun s ↦ Real.log (N s))) t := fun t ht ↦ by
    have hd1 : ∀ s ∈ Ioi (0 : ℝ), deriv (fun x ↦ Real.log (N x)) s = 2 * s⁻¹ := fun s hs ↦ by
      have hev : (fun x ↦ Real.log (N x)) =ᶠ[𝓝 s] fun x ↦ 2 * Real.log x :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun _ _ ↦ by simp [N, Real.log_pow]
      rw [hev.deriv_eq, ((Real.hasDerivAt_log hs.ne').const_mul 2).deriv]
    have hev2 : deriv (fun s ↦ Real.log (N s)) =ᶠ[𝓝 t] fun s ↦ 2 * s⁻¹ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht.1) hd1
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * s⁻¹) (-(2 / t ^ 2)) t := by
      convert (hasDerivAt_inv ht.1.ne').const_mul (2 : ℝ) using 1; ring
    rw [hd1 t ht.1, hev2.deriv_eq, hd2.deriv]
    have heq : (1 / t) * (2 * t⁻¹) = 2 / t ^ 2 := by field_simp [ht.1.ne']
    linarith
  have hN_c2 : ContDiffOn ℝ 2 N (Ioo 0 1) := (contDiff_id.pow 2).contDiffOn
  obtain ⟨hW_c2, hW_psh⟩ := isPlurisubharmonicOn_neg_two_mul_log_norm_sq (n := 2) zero_lt_one
    hN_c2 (fun _ ht ↦ sq_pos_of_pos ht.1)
    (fun t ht ↦ by
      rw [(by simpa using hasDerivAt_pow 2 t : HasDerivAt N (2 * t) t).deriv]
      linarith [ht.1])
    hN_sub hh_ici hh_mem
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_dbar_solution_psh_weighted_l2_openRectBlock (n := 2) (q := 0) (by decide) (by decide)
      (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1)
  exact ⟨hh_ici, hW_c2, hW_psh, ⟨0, fun _ ↦ by norm_num⟩, isPseudoconvex_openRectBlock _ _ _ _,
    compactRectBlock_subset_openRectBlock
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    ⟨C, hC_pos, fun v ↦ hC W v hW_c2.contDiffOn (hW_psh.mono (subset_univ D))⟩⟩

end UniformBoundedWeightedL2

end Complex
