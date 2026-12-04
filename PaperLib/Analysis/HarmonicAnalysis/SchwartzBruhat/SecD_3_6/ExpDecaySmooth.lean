module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponentially Decaying Schwartz Functions on $\mathbb{R}$ and Cutoff Approximation

This module defines the locally convex space $\mathcal{S}_I(\mathbb{R})$ of smooth functions
$\phi \colon \mathbb{R} \to \mathbb{C}$ with $I$-exponential Schwartz decay for any subset
$I \subseteq \mathbb{R}$, together with the seminorm family
$$
\mu_{a, n, k}(\phi) = \sup_{x \in \mathbb{R}} \lvert x \rvert^n e^{a x}
\lvert \partial_x^k \phi(x) \rvert
\qquad ((a, n, k) \in I \times \mathbb{N} \times \mathbb{N}),
$$
proves that this topology coincides with the projective (initial) topology induced by the
exponential twists $T_a \colon \mathcal{S}_I(\mathbb{R}) \to \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$T_a(\phi)(x) = e^{a x} \phi(x)$ ($a \in I$), constructs the continuous inclusion
$j_{\mathbb{R}} \colon \mathcal{D}(\mathbb{R}, \mathbb{C}) \hookrightarrow
\mathcal{S}_I(\mathbb{R})$, and proves explicit $O(1/m)$ Leibniz cutoff approximation bounds
yielding density of $\mathcal{D}(\mathbb{R}, \mathbb{C})$ in $\mathcal{S}_I(\mathbb{R})$ for
every subset $I \subseteq \mathbb{R}$.

## Main declarations

- `SchwartzBruhat.ExpSchwartz`: smooth functions $\phi \colon \mathbb{R} \to \mathbb{C}$ such
  that $e^{a x} \phi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ for every $a \in I$, equipped with
  its `WithSeminorms` locally convex topology.
- `SchwartzBruhat.ExpSchwartz.seminorm`: the generating seminorm $\mu_{a, n, k}$ for $a \in I$
  and $n, k \in \mathbb{N}$.
- `SchwartzBruhat.ExpSchwartz.twistCLM` and `topologicalSpace_eq_iInf_induced_twist`: continuous
  exponential twists $T_a$ and equality with the projective topology.
- `SchwartzBruhat.ExpSchwartz.ofTestFunctionCLM`: continuous injective linear inclusion
  $\mathcal{D}(\mathbb{R}, \mathbb{C}) \toL[\mathbb{C}] \mathcal{S}_I(\mathbb{R})$.
- `SchwartzBruhat.ExpSchwartz.seminorm_cutoff_sub_le`, `tendsto_cutoff`, and
  `denseRange_ofTestFunctionCLM`: explicit $O(1/m)$ Leibniz cutoff convergence and density of
  $\mathcal{D}(\mathbb{R}, \mathbb{C})$ in $\mathcal{S}_I(\mathbb{R})$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff Distributions NNReal SchwartzMap Topology

namespace SchwartzBruhat

/-! ### The space $\mathcal{S}_I(\mathbb{R})$ of $I$-exponentially decaying Schwartz functions -/

/-- Smooth complex-valued functions $\phi : \mathbb{R} \to \mathbb{C}$ such that
$x \mapsto e^{a x} \phi(x)$ is a Schwartz function for every $a \in I$
(equivalently, $\sup_{x \in \mathbb{R}} \lvert x \rvert^n e^{a x} \lvert \partial_x^k \phi(x) \rvert
< \infty$ for all $a \in I$ and $n, k \in \mathbb{N}$). -/
structure ExpSchwartz (I : Set ℝ) where
  /-- Underlying function $\mathbb{R} \to \mathbb{C}$. -/
  toFun : ℝ → ℂ
  /-- Smoothness of `toFun`. -/
  smooth' : ContDiff ℝ ∞ toFun
  /-- Exponential-polynomial decay bound for every $a \in I$ and $n, k \in \mathbb{N}$. -/
  decay' : ∀ a ∈ I, ∀ n k : ℕ, ∃ C : ℝ, ∀ x : ℝ,
    ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k toFun x‖) ≤ C

namespace ExpSchwartz

variable {I J : Set ℝ}

instance : FunLike (ExpSchwartz I) ℝ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : ExpSchwartz I} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem toFun_eq_coe (f : ExpSchwartz I) : f.toFun = f := rfl

protected theorem smooth (f : ExpSchwartz I) : ContDiff ℝ ∞ (f : ℝ → ℂ) := f.smooth'

protected theorem continuous (f : ExpSchwartz I) : Continuous (f : ℝ → ℂ) :=
  f.smooth.continuous

protected theorem decay (f : ExpSchwartz I) {a : ℝ} (ha : a ∈ I) (n k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) ≤ C :=
  f.decay' a ha n k

instance : Zero (ExpSchwartz I) where
  zero :=
    { toFun := 0
      smooth' := contDiff_const
      decay' := fun _ _ _ k ↦ ⟨0, fun x ↦ by simp [iteratedDeriv_const_zero]⟩ }

instance : IsZeroApply (ExpSchwartz I) where

instance : Add (ExpSchwartz I) where
  add f g :=
    { toFun := f + g
      smooth' := f.smooth.add g.smooth
      decay' := fun a ha n k ↦ by
        obtain ⟨C₁, hC₁⟩ := f.decay ha n k
        obtain ⟨C₂, hC₂⟩ := g.decay ha n k
        refine ⟨C₁ + C₂, fun x ↦ ?_⟩
        have hadd : iteratedDeriv k (⇑f + ⇑g) x =
            iteratedDeriv k (f : ℝ → ℂ) x + iteratedDeriv k (g : ℝ → ℂ) x :=
          iteratedDeriv_add (f.smooth.contDiffAt.of_le (mod_cast le_top))
            (g.smooth.contDiffAt.of_le (mod_cast le_top))
        rw [hadd]
        calc ‖x‖ ^ n * (Real.exp (a * x) *
                ‖iteratedDeriv k (f : ℝ → ℂ) x + iteratedDeriv k (g : ℝ → ℂ) x‖)
            ≤ ‖x‖ ^ n * (Real.exp (a * x) *
                (‖iteratedDeriv k (f : ℝ → ℂ) x‖ + ‖iteratedDeriv k (g : ℝ → ℂ) x‖)) := by
              gcongr; exact norm_add_le _ _
          _ = ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) +
              ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k (g : ℝ → ℂ) x‖) := by ring
          _ ≤ C₁ + C₂ := add_le_add (hC₁ x) (hC₂ x) }

instance : IsAddApply (ExpSchwartz I) where

instance : Neg (ExpSchwartz I) where
  neg f :=
    { toFun := -f
      smooth' := f.smooth.neg
      decay' := fun a ha n k ↦ by
        obtain ⟨C, hC⟩ := f.decay ha n k
        refine ⟨C, fun x ↦ ?_⟩
        simpa [iteratedDeriv_neg] using hC x }

instance : IsNegApply (ExpSchwartz I) where

instance : Sub (ExpSchwartz I) where
  sub f g :=
    { toFun := f - g
      smooth' := f.smooth.sub g.smooth
      decay' := fun a ha n k ↦ by
        have hsub : (f : ℝ → ℂ) - g = (f + (-g) : ExpSchwartz I) := by
          ext x; simp [sub_eq_add_neg]
        rw [hsub]
        exact (f + -g).decay ha n k }

instance : IsSubApply (ExpSchwartz I) where

instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] [IsScalarTower R ℂ ℂ] : SMul R (ExpSchwartz I) where
  smul c f :=
    { toFun := c • (f : ℝ → ℂ)
      smooth' := f.smooth.const_smul c
      decay' := fun a ha n k ↦ by
        obtain ⟨C, hC⟩ := f.decay ha n k
        refine ⟨‖c • (1 : ℂ)‖ * max C 0, fun x ↦ ?_⟩
        have hfun : (c • (f : ℝ → ℂ)) = (c • (1 : ℂ)) • (f : ℝ → ℂ) := by
          ext y
          change c • f y = (c • (1 : ℂ)) * f y
          rw [smul_mul_assoc, one_mul]
        have hsm : iteratedDeriv k (c • (f : ℝ → ℂ)) x =
            (c • (1 : ℂ)) • iteratedDeriv k (f : ℝ → ℂ) x := by
          rw [hfun]
          exact iteratedDeriv_const_smul (f.smooth.contDiffAt.of_le (mod_cast le_top)) (c • (1 : ℂ))
        rw [hsm, norm_smul]
        calc ‖x‖ ^ n * (Real.exp (a * x) *
                (‖c • (1 : ℂ)‖ * ‖iteratedDeriv k (f : ℝ → ℂ) x‖))
            = ‖c • (1 : ℂ)‖ *
                (‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖)) := by ring
          _ ≤ ‖c • (1 : ℂ)‖ * max C 0 :=
                mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg _) }

instance instIsSMulApply {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] [IsScalarTower R ℂ ℂ] : IsSMulApply R (ExpSchwartz I) where
  smul_apply _ _ _ := rfl

instance : AddCommGroup (ExpSchwartz I) := fast_instance% FunLike.addCommGroup

instance instModule {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] [IsScalarTower R ℂ ℂ] : Module R (ExpSchwartz I) :=
  fast_instance% FunLike.module

instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [Module R ℂ] [Module S ℂ]
    [SMulCommClass ℝ R ℂ] [SMulCommClass ℝ S ℂ] [ContinuousConstSMul R ℂ]
    [ContinuousConstSMul S ℂ] [IsScalarTower R ℂ ℂ] [IsScalarTower S ℂ ℂ]
    [SMul R S] [IsScalarTower R S ℂ] :
    IsScalarTower R S (ExpSchwartz I) := FunLike.isScalarTower

/-! ### Exponential-Schwartz seminorms and the projective topology -/

private lemma contDiff_exp_mul_complex (a : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ ((Real.exp (a * y) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Iterated derivatives of the complex-valued exponential $y \mapsto e^{c y}$. -/
lemma iteratedDeriv_exp_mul (c : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) x =
      (c : ℂ) ^ k * ((Real.exp (c * x) : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) =
        fun y : ℝ ↦ (c : ℂ) ^ k * ((Real.exp (c * y) : ℝ) : ℂ) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun y : ℝ ↦ (c : ℂ) ^ k * ((Real.exp (c * y) : ℝ) : ℂ))
        ((c : ℂ) ^ k * (((Real.exp (c * x) * c : ℝ) : ℂ))) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (c * y)) (Real.exp (c * x) * c) x := by
        simpa [mul_comm] using (hasDerivAt_id x |>.const_mul c).exp
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).const_mul ((c : ℂ) ^ k)
    rw [hd.deriv]
    push_cast
    ring

/-- The seminorm value
$\mu_{a, n, k}(\phi) = \sup_{x \in \mathbb{R}} \lvert x \rvert^n e^{a x}
\lvert \partial_x^k \phi(x) \rvert$ for $a \in I$ and $n, k \in \mathbb{N}$. -/
def seminormVal (a : I) (n k : ℕ) (f : ExpSchwartz I) : ℝ :=
  sSup (range fun x : ℝ ↦ ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖))

/-- Boundedness of the weighted derivative range defining `seminormVal`. -/
theorem bddAbove_seminorm_range (a : I) (n k : ℕ) (f : ExpSchwartz I) :
    BddAbove (range fun x : ℝ ↦
      ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖)) := by
  obtain ⟨C, hC⟩ := f.decay a.2 n k
  exact ⟨C, forall_mem_range.mpr hC⟩

/-- Pointwise bound by `seminormVal`. -/
theorem le_seminormVal (a : I) (n k : ℕ) (f : ExpSchwartz I) (x : ℝ) :
    ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) ≤ seminormVal a n k f :=
  le_csSup (bddAbove_seminorm_range a n k f) ⟨x, rfl⟩

/-- Nonnegativity of `seminormVal`. -/
theorem seminormVal_nonneg (a : I) (n k : ℕ) (f : ExpSchwartz I) : 0 ≤ seminormVal a n k f :=
  (mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans (le_seminormVal a n k f 0)

/-- Upper-bound introduction rule for `seminormVal`. -/
theorem seminormVal_le_bound (a : I) (n k : ℕ) (f : ExpSchwartz I) {C : ℝ}
    (h : ∀ x : ℝ, ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) ≤ C) :
    seminormVal a n k f ≤ C :=
  csSup_le (range_nonempty _) (forall_mem_range.mpr h)

/-- Bundled $\mathbb{C}$-seminorm $\mu_{a, n, k}$ on `ExpSchwartz I`. -/
def seminorm (a : I) (n k : ℕ) : Seminorm ℂ (ExpSchwartz I) where
  toFun := seminormVal a n k
  map_zero' := le_antisymm
    (seminormVal_le_bound a n k 0 fun x ↦ by simp [iteratedDeriv_const_zero])
    (seminormVal_nonneg a n k 0)
  add_le' f g := seminormVal_le_bound a n k (f + g) fun x ↦ by
      have hadd : iteratedDeriv k ((f + g : ExpSchwartz I) : ℝ → ℂ) x =
          iteratedDeriv k (f : ℝ → ℂ) x + iteratedDeriv k (g : ℝ → ℂ) x :=
        iteratedDeriv_add (f.smooth.contDiffAt.of_le (mod_cast le_top))
          (g.smooth.contDiffAt.of_le (mod_cast le_top))
      rw [hadd]
      calc ‖x‖ ^ n * (Real.exp (a.1 * x) *
              ‖iteratedDeriv k (f : ℝ → ℂ) x + iteratedDeriv k (g : ℝ → ℂ) x‖)
          ≤ ‖x‖ ^ n * (Real.exp (a.1 * x) *
              (‖iteratedDeriv k (f : ℝ → ℂ) x‖ + ‖iteratedDeriv k (g : ℝ → ℂ) x‖)) := by
            gcongr; exact norm_add_le _ _
        _ = ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) +
            ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (g : ℝ → ℂ) x‖) := by ring
        _ ≤ seminormVal a n k f + seminormVal a n k g :=
            add_le_add (le_seminormVal a n k f x) (le_seminormVal a n k g x)
  neg' f := by
    change seminormVal a n k (-f) = seminormVal a n k f
    unfold seminormVal
    congr 1; ext x
    simp [iteratedDeriv_neg]
  smul' c f := by
    change seminormVal a n k (c • f) = ‖c‖ * seminormVal a n k f
    apply le_antisymm
    · refine seminormVal_le_bound a n k (c • f) fun x ↦ ?_
      have hsm : iteratedDeriv k ((c • f : ExpSchwartz I) : ℝ → ℂ) x =
          c • iteratedDeriv k (f : ℝ → ℂ) x :=
        iteratedDeriv_const_smul (f.smooth.contDiffAt.of_le (mod_cast le_top)) c
      rw [hsm, norm_smul]
      calc ‖x‖ ^ n * (Real.exp (a.1 * x) * (‖c‖ * ‖iteratedDeriv k (f : ℝ → ℂ) x‖))
          = ‖c‖ * (‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖)) := by ring
        _ ≤ ‖c‖ * seminormVal a n k f :=
            mul_le_mul_of_nonneg_left (le_seminormVal a n k f x) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc; simp [seminormVal_nonneg]
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hpos]
        refine seminormVal_le_bound a n k f fun x ↦ ?_
        rw [le_div_iff₀' hpos]
        have hsm : iteratedDeriv k ((c • f : ExpSchwartz I) : ℝ → ℂ) x =
            c • iteratedDeriv k (f : ℝ → ℂ) x :=
          iteratedDeriv_const_smul (f.smooth.contDiffAt.of_le (mod_cast le_top)) c
        calc ‖c‖ * (‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖))
            = ‖x‖ ^ n * (Real.exp (a.1 * x) *
                ‖iteratedDeriv k ((c • f : ExpSchwartz I) : ℝ → ℂ) x‖) := by
              rw [hsm, norm_smul]; ring
          _ ≤ seminormVal a n k (c • f) := le_seminormVal a n k (c • f) x

@[simp]
theorem seminorm_apply (a : I) (n k : ℕ) (f : ExpSchwartz I) :
    seminorm a n k f = seminormVal a n k f := rfl

/-- Pointwise bound by `seminorm a n k f`. -/
theorem le_seminorm (a : I) (n k : ℕ) (f : ExpSchwartz I) (x : ℝ) :
    ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) ≤ seminorm a n k f :=
  le_seminormVal a n k f x

/-- Upper-bound introduction rule for `seminorm a n k f`. -/
theorem seminorm_le_bound (a : I) (n k : ℕ) (f : ExpSchwartz I) {C : ℝ}
    (h : ∀ x : ℝ, ‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) ≤ C) :
    seminorm a n k f ≤ C :=
  seminormVal_le_bound a n k f h

/-- The generating seminorm family on `ExpSchwartz I`. -/
def seminormFamily (I : Set ℝ) : SeminormFamily ℂ (ExpSchwartz I) (I × ℕ × ℕ) :=
  fun ank ↦ seminorm ank.1 ank.2.1 ank.2.2

/-- The locally convex topology on `ExpSchwartz I` generated by the seminorms $\mu_{a, n, k}$. -/
instance instTopologicalSpace : TopologicalSpace (ExpSchwartz I) :=
  (seminormFamily I).moduleFilterBasis.topology

/-- The topology of `ExpSchwartz I` is induced by `seminormFamily I`. -/
theorem withSeminorms : WithSeminorms (seminormFamily I) := ⟨rfl⟩

/-- Addition on `ExpSchwartz I` is jointly continuous. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ExpSchwartz I) :=
  (withSeminorms (I := I)).isTopologicalAddGroup

/-- Canonical uniform space structure on `ExpSchwartz I`. -/
instance instUniformSpace : UniformSpace (ExpSchwartz I) :=
  IsTopologicalAddGroup.rightUniformSpace (ExpSchwartz I)

/-- Uniform additive group structure on `ExpSchwartz I`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ExpSchwartz I) :=
  isUniformAddGroup_of_addCommGroup

/-- Complex scalar multiplication on `ExpSchwartz I` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ExpSchwartz I) :=
  (withSeminorms (I := I)).continuousSMul

/-- Real scalar multiplication on `ExpSchwartz I` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ExpSchwartz I) :=
  IsScalarTower.continuousSMul ℂ

/-- `ExpSchwartz I` is a locally convex real vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ExpSchwartz I) :=
  (withSeminorms (I := I)).toLocallyConvexSpace

/-- `ExpSchwartz I` is polynormable over $\mathbb{C}$. -/
instance instPolynormableSpace : PolynormableSpace ℂ (ExpSchwartz I) :=
  (withSeminorms (I := I)).toPolynormableSpace

/-- When $I$ is nonempty, `ExpSchwartz I` is Hausdorff (`T2Space`). -/
theorem t2Space_of_nonempty (hI : I.Nonempty) : T2Space (ExpSchwartz I) := by
  have : T1Space (ExpSchwartz I) := (withSeminorms (I := I)).T1_of_separating fun f hf ↦ by
    obtain ⟨a, ha⟩ := hI
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (ext h)
    refine ⟨(⟨a, ha⟩, 0, 0), ?_⟩
    have hpos : 0 < ‖x‖ ^ 0 * (Real.exp (a * x) * ‖iteratedDeriv 0 (f : ℝ → ℂ) x‖) := by
      rw [pow_zero, one_mul, iteratedDeriv_zero]
      exact mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hx)
    exact ne_of_gt (hpos.trans_le (le_seminorm ⟨a, ha⟩ 0 0 f x))
  infer_instance

/-! ### Projective topology via $T_a : \mathcal{S}_I(\mathbb{R}) \to \mathcal{S}(\mathbb{R})$ -/

/-- The exponential twist $T_a(\phi)(x) = e^{a x} \phi(x) \in \mathcal{S}(\mathbb{R}, \mathbb{C})$
for $a \in I$. -/
def twistToSchwartz (a : I) (f : ExpSchwartz I) : 𝓢(ℝ, ℂ) where
  toFun x := ((Real.exp (a.1 * x) : ℝ) : ℂ) * f x
  smooth' := by exact (contDiff_exp_mul_complex a.1).mul f.smooth
  decay' n k := by
    refine ⟨∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r) * seminorm a n r f,
      fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hmul := iteratedDeriv_mul (n := k) (x := x)
      ((contDiff_exp_mul_complex a.1).contDiffAt.of_le (mod_cast le_top))
      (f.smooth.contDiffAt.of_le (mod_cast le_top))
    change ‖x‖ ^ n *
        ‖iteratedDeriv k ((fun y : ℝ ↦ ((Real.exp (a.1 * y) : ℝ) : ℂ)) * (f : ℝ → ℂ)) x‖ ≤ _
    rw [hmul]
    calc ‖x‖ ^ n *
          ‖∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℂ) *
              iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (a.1 * y) : ℝ) : ℂ)) x *
              iteratedDeriv (k - i) (f : ℝ → ℂ) x‖
        ≤ ‖x‖ ^ n * ∑ i ∈ Finset.range (k + 1),
            ‖(k.choose i : ℂ) *
              iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (a.1 * y) : ℝ) : ℂ)) x *
              iteratedDeriv (k - i) (f : ℝ → ℂ) x‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * |a.1| ^ i *
              (‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv (k - i) (f : ℝ → ℂ) x‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDeriv_exp_mul, norm_mul, norm_mul, norm_mul, norm_pow,
            Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
          ring
      _ = ∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) * |a.1| ^ (k - r) *
              (‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv r (f : ℝ → ℂ) x‖)) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 : k + 1 - 1 - r = k - r := by omega
          have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
          rw [h1, h2, Nat.choose_symm hrle]
      _ ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r) * seminorm a n r f := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (le_seminorm a n r f x) (by positivity)

@[simp]
theorem twistToSchwartz_apply (a : I) (f : ExpSchwartz I) (x : ℝ) :
    twistToSchwartz a f x = ((Real.exp (a.1 * x) : ℝ) : ℂ) * f x := rfl

/-- The exponential twist $T_a : \mathcal{S}_I(\mathbb{R}) \toL[\mathbb{C}]
\mathcal{S}(\mathbb{R}, \mathbb{C})$ as a continuous linear map. -/
def twistCLM (a : I) : ExpSchwartz I →L[ℂ] 𝓢(ℝ, ℂ) :=
  let L : ExpSchwartz I →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun := twistToSchwartz a
      map_add' := fun f g ↦ by ext x; simp [mul_add]
      map_smul' := fun c f ↦ by ext x; simp; ring }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded withSeminorms
        (schwartz_withSeminorms ℂ ℝ ℂ) L fun ⟨n, k⟩ ↦ ?_
      classical
      let idx : ℕ → I × ℕ × ℕ := fun r ↦ (a, n, r)
      let s : Finset (I × ℕ × ℕ) := (Finset.range (k + 1)).image idx
      let C : ℝ≥0 := ⟨∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r),
        Finset.sum_nonneg fun _ _ ↦ by positivity⟩
      refine ⟨s, C, fun f ↦ ?_⟩
      change SchwartzMap.seminorm ℂ n k (twistToSchwartz a f) ≤
        (C : ℝ) * (s.sup (seminormFamily I)) f
      refine SchwartzMap.seminorm_le_bound ℂ n k _
        (mul_nonneg C.coe_nonneg (apply_nonneg _ f)) fun x ↦ ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hmul := iteratedDeriv_mul (n := k) (x := x)
        ((contDiff_exp_mul_complex a.1).contDiffAt.of_le (mod_cast le_top))
        (f.smooth.contDiffAt.of_le (mod_cast le_top))
      change ‖x‖ ^ n *
          ‖iteratedDeriv k ((fun y : ℝ ↦ ((Real.exp (a.1 * y) : ℝ) : ℂ)) * (f : ℝ → ℂ)) x‖ ≤ _
      rw [hmul]
      calc ‖x‖ ^ n *
            ‖∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℂ) *
                iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (a.1 * y) : ℝ) : ℂ)) x *
                iteratedDeriv (k - i) (f : ℝ → ℂ) x‖
          ≤ ‖x‖ ^ n * ∑ i ∈ Finset.range (k + 1),
              ‖(k.choose i : ℂ) *
                iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (a.1 * y) : ℝ) : ℂ)) x *
                iteratedDeriv (k - i) (f : ℝ → ℂ) x‖ := by
            gcongr; exact norm_sum_le _ _
        _ = ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * |a.1| ^ (k - r) *
                (‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv r (f : ℝ → ℂ) x‖)) := by
            rw [Finset.mul_sum, ← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have h1 : k + 1 - 1 - r = k - r := by omega
            have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
            rw [h1, h2, Nat.choose_symm hrle, iteratedDeriv_exp_mul, norm_mul, norm_mul, norm_mul,
              norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
            ring
        _ ≤ ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * |a.1| ^ (k - r) * (s.sup (seminormFamily I)) f := by
            refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmem : idx r ∈ s := Finset.mem_image.mpr ⟨r, hr, rfl⟩
            exact (le_seminorm a n r f x).trans
              (Seminorm.le_def.mp (Finset.le_sup (f := seminormFamily I) hmem) f)
        _ = (C : ℝ) * (s.sup (seminormFamily I)) f := by
            rw [← Finset.sum_mul]; rfl }

@[simp]
theorem twistCLM_apply (a : I) (f : ExpSchwartz I) (x : ℝ) :
    twistCLM a f x = ((Real.exp (a.1 * x) : ℝ) : ℂ) * f x := rfl

/-- Conversely, every seminorm $\mu_{a, n, k}(\phi)$ is bounded by a finite combination of
Schwartz seminorms of $T_a(\phi)$. Thus `ExpSchwartz I` carries the exact projective (initial)
topology induced by the maps $T_a : \mathcal{S}_I(\mathbb{R}) \to \mathcal{S}(\mathbb{R})$
($a \in I$). -/
theorem seminorm_le_sum_schwartz_twist (a : I) (n k : ℕ) (f : ExpSchwartz I) :
    seminorm a n k f ≤
      ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * |a.1| ^ (k - r) *
          SchwartzMap.seminorm ℂ n r (twistCLM a f) := by
  refine seminorm_le_bound a n k f fun x ↦ ?_
  have hfun : (f : ℝ → ℂ) =
      (fun y : ℝ ↦ ((Real.exp ((-a.1) * y) : ℝ) : ℂ)) * (twistCLM a f : ℝ → ℂ) := by
    ext y
    simp only [Pi.mul_apply, twistCLM_apply]
    rw [← mul_assoc]
    have h1 : ((Real.exp (-a.1 * y) : ℝ) : ℂ) * ((Real.exp (a.1 * y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    rw [h1, one_mul]
  rw [hfun, iteratedDeriv_mul ((contDiff_exp_mul_complex (-a.1)).contDiffAt.of_le (mod_cast le_top))
    ((twistCLM a f).smooth ⊤ |>.contDiffAt.of_le (mod_cast le_top))]
  calc ‖x‖ ^ n * (Real.exp (a.1 * x) *
        ‖∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) *
            iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (-a.1 * y) : ℝ) : ℂ)) x *
            iteratedDeriv (k - i) (twistCLM a f : ℝ → ℂ) x‖)
      ≤ ‖x‖ ^ n * (Real.exp (a.1 * x) *
        ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) *
            iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (-a.1 * y) : ℝ) : ℂ)) x *
            iteratedDeriv (k - i) (twistCLM a f : ℝ → ℂ) x‖) := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * |a.1| ^ (k - r) *
            (‖x‖ ^ n * ‖iteratedFDeriv ℝ r (twistCLM a f : ℝ → ℂ) x‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : k + 1 - 1 - r = k - r := by omega
        have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
        rw [h1, h2, Nat.choose_symm hrle, iteratedDeriv_exp_mul, norm_mul, norm_mul, norm_mul,
          norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
          Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hexp : Real.exp (a.1 * x) * Real.exp (-a.1 * x) = 1 := by
          rw [← Real.exp_add]; simp
        calc |x| ^ n * (Real.exp (a.1 * x) *
              ((k.choose r : ℝ) * (|a.1| ^ (k - r) * Real.exp (-a.1 * x)) *
                ‖iteratedDeriv r (twistCLM a f : ℝ → ℂ) x‖))
            = (k.choose r : ℝ) * |a.1| ^ (k - r) *
                ((Real.exp (a.1 * x) * Real.exp (-a.1 * x)) *
                  (|x| ^ n * ‖iteratedDeriv r (twistCLM a f : ℝ → ℂ) x‖)) := by ring
          _ = _ := by rw [hexp, one_mul]
    _ ≤ ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * |a.1| ^ (k - r) *
            SchwartzMap.seminorm ℂ n r (twistCLM a f) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact SchwartzMap.le_seminorm ℂ n r (twistCLM a f) x

/-- **Projective topology theorem**: the topology of `ExpSchwartz I` equals the initial
(projective) topology induced by the exponential twist maps
$T_a : \mathcal{S}_I(\mathbb{R}) \to \mathcal{S}(\mathbb{R}, \mathbb{C})$ ($a \in I$). -/
theorem topologicalSpace_eq_iInf_induced_twist :
    (instTopologicalSpace : TopologicalSpace (ExpSchwartz I)) =
      ⨅ a : I, TopologicalSpace.induced (twistCLM a) inferInstance := by
  let qFam : SeminormFamily ℂ (ExpSchwartz I) (Σ _ : I, ℕ × ℕ) :=
    SeminormFamily.sigma fun a : I ↦
      (schwartzSeminormFamily ℂ ℝ ℂ).comp (twistCLM a).toLinearMap
  have h1 : WithSeminorms qFam := by
    refine (withSeminorms (I := I)).congr ?_ ?_
    · intro ⟨a, n, k⟩
      have hcont : Continuous (qFam ⟨a, n, k⟩) :=
        ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (n, k)).comp (twistCLM a).continuous
      obtain ⟨s, C, _, hle⟩ :=
        Seminorm.bound_of_continuous (withSeminorms (I := I)) (qFam ⟨a, n, k⟩) hcont
      exact ⟨s, C, hle⟩
    · intro ⟨a, n, k⟩
      classical
      let idx : ℕ → (Σ _ : I, ℕ × ℕ) := fun r ↦ ⟨a, n, r⟩
      let s : Finset (Σ _ : I, ℕ × ℕ) := (Finset.range (k + 1)).image idx
      let C : ℝ≥0 := ⟨∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r),
        Finset.sum_nonneg fun _ _ ↦ by positivity⟩
      refine ⟨s, C, fun f ↦ ?_⟩
      change seminorm a n k f ≤ (C : ℝ) * (s.sup qFam) f
      refine (seminorm_le_sum_schwartz_twist a n k f).trans ?_
      calc ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * |a.1| ^ (k - r) * SchwartzMap.seminorm ℂ n r (twistCLM a f)
          ≤ ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * |a.1| ^ (k - r) * (s.sup qFam) f := by
            refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmem : idx r ∈ s := Finset.mem_image.mpr ⟨r, hr, rfl⟩
            exact Seminorm.le_def.mp (Finset.le_sup (f := qFam) hmem) f
        _ = (C : ℝ) * (s.sup qFam) f := by rw [← Finset.sum_mul]; rfl
  have h2 : WithSeminorms (topology := ⨅ a : I, TopologicalSpace.induced (twistCLM a) inferInstance)
      qFam :=
    withSeminorms_iInf fun a ↦ (twistCLM a).toLinearMap.withSeminorms_induced
      (schwartz_withSeminorms ℂ ℝ ℂ)
  exact h1.withSeminorms_eq.trans
    (WithSeminorms.withSeminorms_eq (t := ⨅ a : I, TopologicalSpace.induced (twistCLM a)
      inferInstance) h2).symm

/-- Universal property of the projective topology on `ExpSchwartz I`: a map into `ExpSchwartz I`
is continuous iff its composition with every exponential twist $T_a$ ($a \in I$) is continuous. -/
theorem continuous_iff_forall_twistCLM {X : Type*} [TopologicalSpace X] (g : X → ExpSchwartz I) :
    Continuous g ↔ ∀ a : I, Continuous (fun x ↦ twistCLM a (g x)) := by
  have heq := topologicalSpace_eq_iInf_induced_twist (I := I)
  constructor
  · intro hg a
    exact (twistCLM a).continuous.comp hg
  · intro hall
    have hc : @Continuous X (ExpSchwartz I) inferInstance
        (⨅ a : I, TopologicalSpace.induced (twistCLM a) inferInstance) g :=
      continuous_iInf_rng.mpr fun a ↦ continuous_induced_rng.mpr (hall a)
    exact heq.symm ▸ hc

/-! ### Continuous inclusion $\mathcal{D}(\mathbb{R}, \mathbb{C}) \hookrightarrow
\mathcal{S}_I(\mathbb{R})$ -/

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hsupp : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
  intro x hx
  have h1 : x ∈ Function.support (iteratedFDeriv ℝ k f) := by
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    have hnorm := norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (n := k) (f := f) (x := x)
    rw [h0, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm.symm
  exact support_iteratedFDeriv_subset k h1

/-- Any smooth compactly supported function on $\mathbb{R}$ belongs to
$\mathcal{S}_I(\mathbb{R})$. -/
def ofSmoothCompactSupport (I : Set ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) : ExpSchwartz I where
  toFun := f
  smooth' := hf
  decay' := fun a _ n k ↦ by
    have hcont : Continuous
        (fun x : ℝ ↦ ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k f x‖)) :=
      (continuous_norm.pow n).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hf.continuous_iteratedDeriv k (mod_cast le_top)).norm)
    have hcs : HasCompactSupport
        (fun x : ℝ ↦ ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k f x‖)) :=
      ((hasCompactSupport_iteratedDeriv hsupp k).norm.mul_left).mul_left
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨C, fun x ↦ (Real.le_norm_self _).trans (hC x)⟩

@[simp]
theorem ofSmoothCompactSupport_apply (I : Set ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (x : ℝ) :
    ofSmoothCompactSupport I hf hsupp x = f x := rfl

/-- Continuous inclusion $\mathcal{D}_K(\mathbb{R}, \mathbb{C}) \toL[\mathbb{C}]
\mathcal{S}_I(\mathbb{R})$ for a fixed compact set $K \subseteq \mathbb{R}$. -/
def ofSupportedInCLM (I : Set ℝ) (K : TopologicalSpace.Compacts ℝ) :
    𝓓_{K}(ℝ, ℂ) →L[ℂ] ExpSchwartz I :=
  let L : 𝓓_{K}(ℝ, ℂ) →ₗ[ℂ] ExpSchwartz I :=
    { toFun := fun f ↦ ofSmoothCompactSupport I f.contDiff f.compact_supp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K)
        withSeminorms L fun ⟨⟨a, ha⟩, n, k⟩ ↦ ?_
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ x ∈ (K : Set ℝ), ‖x‖ ^ n * Real.exp (a * x) ≤ (M : ℝ) := by
        rcases (K : Set ℝ).eq_empty_or_nonempty with hK | hK
        · exact ⟨0, fun x hx ↦ by simp [hK] at hx⟩
        · have hc : Continuous (fun x : ℝ ↦ ‖x‖ ^ n * Real.exp (a * x)) :=
            (continuous_norm.pow n).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))
          obtain ⟨x₀, _, hx₀⟩ := K.isCompact.exists_isMaxOn hK hc.continuousOn
          exact ⟨⟨‖x₀‖ ^ n * Real.exp (a * x₀),
            mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le⟩, fun x hx ↦ hx₀ hx⟩
      refine ⟨{k}, M, fun f ↦ ?_⟩
      rw [Finset.sup_singleton]
      change seminorm ⟨a, ha⟩ n k (ofSmoothCompactSupport I f.contDiff f.compact_supp) ≤
        (M : ℝ) * ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K k f
      refine seminorm_le_bound ⟨a, ha⟩ n k _ fun x ↦ ?_
      change ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖) ≤ _
      by_cases hx : x ∈ (K : Set ℝ)
      · have hnorm : ‖iteratedDeriv k (f : ℝ → ℂ) x‖ ≤
            ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K k f := by
          rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ (f := f) (x := x)
        calc ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖)
            = (‖x‖ ^ n * Real.exp (a * x)) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖ := by ring
          _ ≤ (M : ℝ) * ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K k f :=
              mul_le_mul (hM x hx) hnorm (norm_nonneg _) M.coe_nonneg
      · have h0 : iteratedDeriv k (f : ℝ → ℂ) x = 0 := by
          have hnot : x ∉ tsupport (f : ℝ → ℂ) := fun hmem ↦ hx (f.tsupport_subset hmem)
          have hnot' : x ∉ Function.support (iteratedFDeriv ℝ k (f : ℝ → ℂ)) :=
            fun hmem ↦ hnot (support_iteratedFDeriv_subset k hmem)
          rw [Function.notMem_support] at hnot'
          have hnorm := norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (n := k)
            (f := (f : ℝ → ℂ)) (x := x)
          rw [hnot', norm_zero] at hnorm
          exact norm_eq_zero.mp hnorm.symm
        rw [h0, norm_zero, mul_zero, mul_zero]
        exact mul_nonneg M.coe_nonneg (apply_nonneg _ f) }

@[simp]
theorem ofSupportedInCLM_apply (I : Set ℝ) (K : TopologicalSpace.Compacts ℝ)
    (f : 𝓓_{K}(ℝ, ℂ)) (x : ℝ) :
    ofSupportedInCLM I K f x = f x := rfl

/-- Continuous linear inclusion $j_{\mathbb{R}} : \mathcal{D}(\mathbb{R}, \mathbb{C})
\toL[\mathbb{C}] \mathcal{S}_I(\mathbb{R})$. -/
def ofTestFunctionCLM (I : Set ℝ) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) →L[ℂ] ExpSchwartz I :=
  TestFunction.limitCLM ℂ
    (fun f ↦ ofSmoothCompactSupport I f.contDiff f.hasCompactSupport)
    (fun K _ ↦ ofSupportedInCLM I K)
    (fun _ _ _ ↦ rfl)

@[simp]
theorem ofTestFunctionCLM_apply (I : Set ℝ)
    (f : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) (x : ℝ) :
    ofTestFunctionCLM I f x = f x := rfl

/-- The canonical inclusion `ofTestFunctionCLM I` is injective. -/
theorem ofTestFunctionCLM_injective (I : Set ℝ) :
    Function.Injective (ofTestFunctionCLM I) := fun f g h ↦ by
  ext x
  exact DFunLike.congr_fun h x

/-! ### Cutoff approximation and density of $\mathcal{D}(\mathbb{R}, \mathbb{C})$ in
$\mathcal{S}_I(\mathbb{R})$ -/

private lemma iteratedDeriv_ofReal_comp (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ ((g y : ℝ) : ℂ)) x = ((iteratedDeriv j g x : ℝ) : ℂ) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun y : ℝ ↦ ((g y : ℝ) : ℂ)) =
        fun y : ℝ ↦ ((iteratedDeriv j g y : ℝ) : ℂ) := funext ih
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      (hg.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top j)).differentiableAt
    have hd : HasDerivAt (fun y : ℝ ↦ ((iteratedDeriv j g y : ℝ) : ℂ))
        ((deriv (iteratedDeriv j g) x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt
    exact hd.deriv

private lemma iteratedDeriv_comp_div_nat (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (m : ℕ)
    (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) : ℝ) : ℂ)) x =
      (((m : ℝ)⁻¹ ^ j * iteratedDeriv j ψ (x / (m : ℝ)) : ℝ) : ℂ) := by
  have hsm : ContDiff ℝ ∞ (fun y : ℝ ↦ ψ (y / (m : ℝ))) :=
    hψ.comp (contDiff_id.div_const (m : ℝ))
  rw [iteratedDeriv_ofReal_comp (fun y ↦ ψ (y / (m : ℝ))) hsm j x]
  have hfun : (fun y : ℝ ↦ ψ (y / (m : ℝ))) = fun y : ℝ ↦ ψ ((m : ℝ)⁻¹ * y) := by
    ext y; simp [div_eq_inv_mul]
  rw [hfun]
  have h3 := congr_fun (iteratedDeriv_comp_const_mul (n := j) (f := ψ)
    (hψ.of_le (mod_cast le_top)) (m : ℝ)⁻¹) x
  simpa [div_eq_inv_mul] using congrArg (fun r : ℝ ↦ (r : ℂ)) h3

/-- Rescaled cutoff product $x \mapsto \psi(x / m) f(x)$ as a test function in
$\mathcal{D}(\mathbb{R}, \mathbb{C})$. -/
def cutoffTestFunction {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (f : ExpSchwartz I) {m : ℕ} (hm : 0 < m) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) where
  toFun x := ((ψ (x / (m : ℝ)) : ℝ) : ℂ) * f x
  contDiff' :=
    (Complex.ofRealCLM.contDiff.comp (hψ.comp (contDiff_id.div_const (m : ℝ)))).mul f.smooth
  hasCompactSupport' := by
    have hmne : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    have hcs : HasCompactSupport (fun x : ℝ ↦ ((ψ ((m : ℝ)⁻¹ * x) : ℝ) : ℂ)) :=
      (hψc.comp_smul hmne).comp_left Complex.ofReal_zero
    have heq : (fun x : ℝ ↦ ((ψ (x / (m : ℝ)) : ℝ) : ℂ) * f x) =
        (fun x : ℝ ↦ ((ψ ((m : ℝ)⁻¹ * x) : ℝ) : ℂ) * f x) := by
      ext x; simp [div_eq_inv_mul]
    rw [heq]
    exact hcs.mul_right
  tsupport_subset' := subset_univ _

@[simp]
theorem cutoffTestFunction_apply {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (f : ExpSchwartz I) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    cutoffTestFunction hψ hψc f hm x = ((ψ (x / (m : ℝ)) : ℝ) : ℂ) * f x := rfl

/-- **Explicit cutoff convergence in every seminorm $\mu_{a, n, k}$**: for any smooth compactly
supported cutoff $\psi : \mathbb{R} \to \mathbb{R}$ equal to $1$ on $[-1, 1]$ and any
$f \in \mathcal{S}_I(\mathbb{R})$, the rescaled cutoffs $\psi_m \cdot f$ converge to $f$ in
$\mu_{a, n, k}$ at rate $O(1/m)$ as $m \to \infty$ (without needing any restriction on $I$). -/
theorem seminorm_cutoff_sub_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ψ y = 1) (f : ExpSchwartz I) (a : I) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (hm : 0 < m),
      seminorm a n k (ofTestFunctionCLM I (cutoffTestFunction hψ hψc f hm) - f) ≤
        C / (m : ℝ) := by
  obtain ⟨A, hA0, hA⟩ := hψc.exists_bound_iteratedFDeriv hψ k
  have hψ_deriv : ∀ j ≤ k, ∀ y : ℝ, |iteratedDeriv j ψ y| ≤ A := fun j hj y ↦ by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hA j hj y
  let C : ℝ := (A + 1) * seminorm a (n + 1) k f +
    ∑ r ∈ Finset.range k, (k.choose r : ℝ) * A * seminorm a n r f
  have hC0 : 0 ≤ C := add_nonneg
    (mul_nonneg (by linarith) (seminormVal_nonneg _ _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA0)
      (seminormVal_nonneg _ _ _ _))
  refine ⟨C, hC0, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  refine seminorm_le_bound a n k _ fun x ↦ ?_
  have hfun : ((ofTestFunctionCLM I (cutoffTestFunction hψ hψc f hm) - f : ExpSchwartz I) :
      ℝ → ℂ) = (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) * (f : ℝ → ℂ) := by
    ext y
    change ((ψ (y / (m : ℝ)) : ℝ) : ℂ) * f y - f y = ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ) * f y
    push_cast; ring
  have hsmooth1 : ContDiff ℝ ∞ (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hψ.comp (contDiff_id.div_const (m : ℝ))).sub contDiff_const)
  rw [hfun, iteratedDeriv_mul (hsmooth1.contDiffAt.of_le (mod_cast le_top))
    (f.smooth.contDiffAt.of_le (mod_cast le_top)), Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x =
      ((ψ (x / (m : ℝ)) - 1 : ℝ) : ℂ) := by simp
  have hpos_deriv (j : ℕ) :
      iteratedDeriv (j + 1) (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x =
        (((m : ℝ)⁻¹ ^ (j + 1) * iteratedDeriv (j + 1) ψ (x / (m : ℝ)) : ℝ) : ℂ) := by
    have hsub : (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) =
        (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) : ℝ) : ℂ)) - (fun _ : ℝ ↦ (1 : ℂ)) := by
      ext y; push_cast; rfl
    have hsm_div : ContDiff ℝ ∞ (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hψ.comp (contDiff_id.div_const (m : ℝ)))
    rw [hsub, iteratedDeriv_sub (hsm_div.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
      iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero j), sub_zero]
    exact iteratedDeriv_comp_div_nat ψ hψ m (j + 1) x
  have hterm0 : ‖x‖ ^ n * (Real.exp (a.1 * x) *
      ‖(k.choose 0 : ℂ) *
        iteratedDeriv 0 (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
        iteratedDeriv (k - 0) (f : ℝ → ℂ) x‖) ≤
      (A + 1) * seminorm a (n + 1) k f / (m : ℝ) := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, h0, norm_mul,
      Complex.norm_real]
    by_cases hx : |x| ≤ (m : ℝ)
    · have hmem : x / (m : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
        exact hx
      rw [hψ1 _ hmem, sub_self, norm_zero, zero_mul, mul_zero, mul_zero]
      exact div_nonneg (mul_nonneg (by linarith) (seminormVal_nonneg _ _ _ _)) hm_pos.le
    · push Not at hx
      have hψ0 : |ψ (x / (m : ℝ))| ≤ A := by
        simpa [iteratedDeriv_zero] using hψ_deriv 0 (Nat.zero_le k) (x / (m : ℝ))
      have hdiff_le : ‖ψ (x / (m : ℝ)) - 1‖ ≤ A + 1 := by
        rw [Real.norm_eq_abs]
        calc |ψ (x / (m : ℝ)) - 1| ≤ |ψ (x / (m : ℝ))| + |1| := abs_sub _ _
          _ ≤ A + 1 := by rw [abs_one]; linarith
      rw [le_div_iff₀ hm_pos]
      have hxm : (m : ℝ) ≤ ‖x‖ := by rw [Real.norm_eq_abs]; exact hx.le
      calc ‖x‖ ^ n * (Real.exp (a.1 * x) * (‖ψ (x / (m : ℝ)) - 1‖ *
              ‖iteratedDeriv k (f : ℝ → ℂ) x‖)) * (m : ℝ)
          = ‖ψ (x / (m : ℝ)) - 1‖ *
              ((‖x‖ ^ n * (m : ℝ)) * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖)) := by
            ring
        _ ≤ (A + 1) *
              ((‖x‖ ^ n * ‖x‖) * (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖)) := by
            gcongr
        _ = (A + 1) * (‖x‖ ^ (n + 1) *
              (Real.exp (a.1 * x) * ‖iteratedDeriv k (f : ℝ → ℂ) x‖)) := by
            rw [pow_succ]
        _ ≤ (A + 1) * seminorm a (n + 1) k f :=
            mul_le_mul_of_nonneg_left (le_seminorm a (n + 1) k f x) (by linarith)
  have hterms : ‖x‖ ^ n * (Real.exp (a.1 * x) *
      ∑ i ∈ Finset.range k,
        ‖(k.choose (i + 1) : ℂ) *
          iteratedDeriv (i + 1) (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
          iteratedDeriv (k - (i + 1)) (f : ℝ → ℂ) x‖) ≤
      (∑ r ∈ Finset.range k, (k.choose r : ℝ) * A * seminorm a n r f) / (m : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_range_reflect]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrlt : r < k := Finset.mem_range.mp hr
    have h1 : k - 1 - r + 1 = k - r := by omega
    have h2 : k - (k - r) = r := by omega
    rw [h1, h2, Nat.choose_symm hrlt.le]
    have hkr_pos : 0 < k - r := Nat.sub_pos_of_lt hrlt
    have hkr_pred : k - r - 1 + 1 = k - r := Nat.sub_add_cancel hkr_pos
    have hpd : iteratedDeriv (k - r) (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x =
        (((m : ℝ)⁻¹ ^ (k - r) * iteratedDeriv (k - r) ψ (x / (m : ℝ)) : ℝ) : ℂ) := by
      rw [← hkr_pred]; exact hpos_deriv (k - r - 1)
    rw [hpd, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hm_pos.le) _)]
    have hpow_le : (m : ℝ)⁻¹ ^ (k - r) ≤ (m : ℝ)⁻¹ := by
      rw [← hkr_pred, pow_succ']
      exact mul_le_of_le_one_right (inv_nonneg.mpr hm_pos.le)
        (pow_le_one₀ (inv_nonneg.mpr hm_pos.le) (inv_le_one_of_one_le₀ hm_ge1))
    calc ‖x‖ ^ n * (Real.exp (a.1 * x) *
          ((k.choose r : ℝ) * ((m : ℝ)⁻¹ ^ (k - r) * |iteratedDeriv (k - r) ψ (x / (m : ℝ))|) *
            ‖iteratedDeriv r (f : ℝ → ℂ) x‖))
        = (k.choose r : ℝ) * (m : ℝ)⁻¹ ^ (k - r) * |iteratedDeriv (k - r) ψ (x / (m : ℝ))| *
            (‖x‖ ^ n * (Real.exp (a.1 * x) * ‖iteratedDeriv r (f : ℝ → ℂ) x‖)) := by ring
      _ ≤ (k.choose r : ℝ) * (m : ℝ)⁻¹ * A * seminorm a n r f := by
          gcongr
          · exact hψ_deriv (k - r) (Nat.sub_le k r) (x / (m : ℝ))
          · exact le_seminorm a n r f x
      _ = (k.choose r : ℝ) * A * seminorm a n r f / (m : ℝ) := by
          rw [div_eq_mul_inv]; ring
  calc ‖x‖ ^ n * (Real.exp (a.1 * x) *
        ‖(∑ i ∈ Finset.range k,
            (k.choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
              iteratedDeriv (k - (i + 1)) (f : ℝ → ℂ) x) +
          (k.choose 0 : ℂ) *
            iteratedDeriv 0 (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
            iteratedDeriv (k - 0) (f : ℝ → ℂ) x‖)
      ≤ ‖x‖ ^ n * (Real.exp (a.1 * x) *
        (‖(k.choose 0 : ℂ) *
            iteratedDeriv 0 (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
            iteratedDeriv (k - 0) (f : ℝ → ℂ) x‖ +
          ∑ i ∈ Finset.range k,
            ‖(k.choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
              iteratedDeriv (k - (i + 1)) (f : ℝ → ℂ) x‖)) := by
        gcongr
        rw [add_comm]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ = ‖x‖ ^ n * (Real.exp (a.1 * x) *
          ‖(k.choose 0 : ℂ) *
            iteratedDeriv 0 (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
            iteratedDeriv (k - 0) (f : ℝ → ℂ) x‖) +
        ‖x‖ ^ n * (Real.exp (a.1 * x) *
          ∑ i ∈ Finset.range k,
            ‖(k.choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (fun y : ℝ ↦ ((ψ (y / (m : ℝ)) - 1 : ℝ) : ℂ)) x *
              iteratedDeriv (k - (i + 1)) (f : ℝ → ℂ) x‖) := by ring
    _ ≤ (A + 1) * seminorm a (n + 1) k f / (m : ℝ) +
        (∑ r ∈ Finset.range k, (k.choose r : ℝ) * A * seminorm a n r f) / (m : ℝ) :=
        add_le_add hterm0 hterms
    _ = C / (m : ℝ) := by simp only [C, add_div]

/-- **Cutoff convergence in $\mathcal{S}_I(\mathbb{R})$**: for any smooth compactly supported
cutoff $\psi : \mathbb{R} \to \mathbb{R}$ equal to $1$ on $[-1, 1]$ and any
$f \in \mathcal{S}_I(\mathbb{R})$, the sequence $m \mapsto \psi(· / (m + 1)) \cdot f$ converges
to $f$ in the topology of $\mathcal{S}_I(\mathbb{R})$. -/
theorem tendsto_cutoff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ψ y = 1) (f : ExpSchwartz I) :
    Tendsto (fun m : ℕ ↦ ofTestFunctionCLM I (cutoffTestFunction hψ hψc f (Nat.succ_pos m)))
      atTop (𝓝 f) := by
  rw [(withSeminorms (I := I)).tendsto_nhds]
  intro ⟨a, n, k⟩ ε hε
  obtain ⟨C, _, hC⟩ := seminorm_cutoff_sub_le hψ hψc hψ1 f a n k
  have htend : Tendsto (fun m : ℕ ↦ C / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul C
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with m hm
  exact (hC (m + 1) (Nat.succ_pos m)).trans_lt hm

/-- **Density of $\mathcal{D}(\mathbb{R}, \mathbb{C})$ in $\mathcal{S}_I(\mathbb{R})$**: for
every set $I \subseteq \mathbb{R}$ (in particular every nonempty interval), the continuous
inclusion $j_{\mathbb{R}} : \mathcal{D}(\mathbb{R}, \mathbb{C}) \hookrightarrow
\mathcal{S}_I(\mathbb{R})$ has dense range. -/
theorem denseRange_ofTestFunctionCLM (I : Set ℝ) :
    DenseRange (ofTestFunctionCLM I) := by
  intro f
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb1 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, b y = 1 := fun y hy ↦
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact hy)
  exact mem_closure_of_tendsto (tendsto_cutoff b.contDiff b.hasCompactSupport hb1 f)
    (Eventually.of_forall fun m ↦ ⟨cutoffTestFunction b.contDiff b.hasCompactSupport f
      (Nat.succ_pos m), rfl⟩)

end ExpSchwartz

end SchwartzBruhat
