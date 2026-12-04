module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive Half-Line Test Functions, Uniform Derivative Seminorms, and Sequential Dual

This module develops the functional-analytic test-function foundations on the positive open
half-line $\mathbb{R}_+ = (0, \infty)$ for one-sided Laplace Paley--Wiener theory, following:
1. Pointwise multiplication, non-unital commutative ring structure, pointwise complex conjugation
   (`Star`, `InvolutiveStar`, `StarRing`) on `𝓓^{n}(Ω, ℂ)`, and vanishing of the total integral of
   derivatives on `𝓓((⊤ : Opens ℝ), ℂ)`.
2. Closed-interval compact support `PaleyWiener.IsSupportedOnIcc` on $[a_0, a] \subset (0, \infty)$
   and characterization of compact topological support in $(0, \infty)$.
3. Uniform $n$-th derivative seminorms `PaleyWiener.derivSupSeminorm` and
   `PaleyWiener.testFunctionDerivSeminorm`, including translation invariance.
4. Sequential convergence `PaleyWiener.IsSeqTendstoPosTest` on `𝓓(posHalfLine, ℂ)` and the
   complex vector space `PaleyWiener.posTestSeqDual` of sequentially continuous linear functionals
   (distributions on $(0, \infty)$), together with positive and negative witnesses.

## Main declarations

- `TestFunction.instMul`, `TestFunction.instNonUnitalCommRing`, `TestFunction.instStar`,
  `TestFunction.instInvolutiveStar`, `TestFunction.instStarRing`, `TestFunction.integral_deriv`
- `PaleyWiener.posHalfLine`, `PaleyWiener.IsSupportedOnIcc`,
  `PaleyWiener.hasCompactSupport_and_tsupport_subset_Ioi_iff`
- `PaleyWiener.posBump12`, `PaleyWiener.posBump12Test`
- `PaleyWiener.derivSupSeminorm`, `PaleyWiener.derivSupSeminorm_comp_add_right`,
  `PaleyWiener.derivSupSeminorm_comp_sub_right`, `PaleyWiener.testFunctionDerivSeminorm`
- `PaleyWiener.IsSeqTendstoPosTest`, `PaleyWiener.posTestSeqDual`,
  `PaleyWiener.exists_not_mem_posTestSeqDual`
-/

@[expose] public section

section TestFunctionStar

open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}

/-- Pointwise multiplication on `𝓓^{n}(Ω, ℂ)`. -/
noncomputable instance instMul : Mul 𝓓^{n}(Ω, ℂ) where
  mul φ ψ := ⟨(φ : E → ℂ) * (ψ : E → ℂ), φ.contDiff.mul ψ.contDiff, φ.hasCompactSupport.mul_right,
    Subset.trans tsupport_mul_subset_left φ.tsupport_subset⟩

/-- Evaluating the product `φ * ψ` at `x : E` gives `φ x * ψ x`. -/
@[simp, grind =]
lemma mul_apply (φ ψ : 𝓓^{n}(Ω, ℂ)) (x : E) : (φ * ψ) x = φ x * ψ x := rfl

/-- Non-unital commutative ring structure on `𝓓^{n}(Ω, ℂ)` under pointwise addition and
multiplication. -/
noncomputable instance instNonUnitalCommRing : NonUnitalCommRing 𝓓^{n}(Ω, ℂ) where
  toAddCommGroup := inferInstance
  left_distrib φ ψ χ := by ext x; exact mul_add (φ x) (ψ x) (χ x)
  right_distrib φ ψ χ := by ext x; exact add_mul (φ x) (ψ x) (χ x)
  zero_mul φ := by ext x; exact zero_mul (φ x)
  mul_zero φ := by ext x; exact mul_zero (φ x)
  mul_assoc φ ψ χ := by ext x; exact mul_assoc (φ x) (ψ x) (χ x)
  mul_comm φ ψ := by ext x; exact mul_comm (φ x) (ψ x)

/-- Pointwise complex conjugation $\varphi \mapsto \overline{\varphi}$ on `𝓓^{n}(Ω, ℂ)`. -/
noncomputable instance instStar : Star 𝓓^{n}(Ω, ℂ) where
  star φ := ⟨fun x ↦ star (φ x), Complex.conjCLE.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left (star_zero ℂ),
    Subset.trans (closure_mono fun _ hx ↦ by simpa using hx) φ.tsupport_subset⟩

/-- Evaluating the conjugate test function `star φ` at `x : E` gives `star (φ x)`. -/
@[simp, grind =]
lemma star_apply (φ : 𝓓^{n}(Ω, ℂ)) (x : E) : (star φ) x = star (φ x) := rfl

/-- Involutive star structure on `𝓓^{n}(Ω, ℂ)`. -/
noncomputable instance instInvolutiveStar : InvolutiveStar 𝓓^{n}(Ω, ℂ) where
  star_involutive φ := by ext x; exact star_star (φ x)

/-- Non-unital star ring structure on `𝓓^{n}(Ω, ℂ)` under pointwise multiplication and complex
conjugation. -/
noncomputable instance instStarRing : StarRing 𝓓^{n}(Ω, ℂ) where
  star_add φ ψ := by ext x; exact star_add (φ x) (ψ x)
  star_mul φ ψ := by ext x; simp [mul_comm]

/-- For every smooth compactly supported test function $\Phi \in \mathcal{D}(\mathbb{R},
\mathbb{C})$, the integral of its derivative over $\mathbb{R}$ vanishes. -/
theorem integral_deriv (Φ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    (∫ t : ℝ, _root_.deriv (Φ : ℝ → ℂ) t) = 0 := by
  obtain ⟨B, hsub⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp
    Φ.hasCompactSupport.isCompact.isBounded
  let R : ℝ := max B 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  have hR : -R ≤ R := by linarith
  have hout : ∀ t : ℝ, R ≤ |t| → Φ t = 0 := fun t ht ↦ by
    by_contra hne
    have hm := hsub (subset_tsupport (Φ : ℝ → ℂ) hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    dsimp [R] at ht
    linarith [hm, le_max_left B 0]
  have hcompl : ∀ t ∉ Ioc (-R) R, _root_.deriv (Φ : ℝ → ℂ) t = 0 := fun t ht ↦ by
    by_contra hne
    have hm := hsub (tsupport_deriv_subset (subset_tsupport _ hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    apply ht
    dsimp [R]
    exact ⟨by linarith [hm.1, le_max_left B 0], by linarith [hm.2, le_max_left B 0]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Φ.contDiff.differentiable (by decide) t).hasDerivAt)
      ((Φ.contDiff.continuous_deriv (by decide)).intervalIntegrable (-R) R),
    hout R (by rw [abs_of_pos hR_pos]),
    hout (-R) (by rw [abs_neg, abs_of_pos hR_pos]), sub_self]

end TestFunction

end TestFunctionStar

section PosHalfLineTestFunctions

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

namespace PaleyWiener

/-- The positive open half-line $(0, \infty)$ as an element of `Opens ℝ`. -/
def posHalfLine : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- The underlying set of `posHalfLine` is $(0, \infty)$. -/
@[simp, grind =]
lemma coe_posHalfLine : (posHalfLine : Set ℝ) = Ioi 0 := rfl

/-- A real number $t$ belongs to `posHalfLine` if and only if $0 < t$. -/
@[simp, grind =]
lemma mem_posHalfLine_iff {t : ℝ} : t ∈ posHalfLine ↔ 0 < t := Iff.rfl

/-- Definitional unfolding of `posHalfLine` as `⟨Ioi 0, isOpen_Ioi⟩`. -/
lemma posHalfLine_def : posHalfLine = ⟨Ioi 0, isOpen_Ioi⟩ := rfl

/-- A function $f : \mathbb{R} \to \mathbb{C}$ is supported on $[a_0, a]$ if $f(t) = 0$ for every
$t \notin [a_0, a]$. -/
def IsSupportedOnIcc (f : ℝ → ℂ) (a₀ a : ℝ) : Prop := ∀ t : ℝ, t ∉ Icc a₀ a → f t = 0

/-- `IsSupportedOnIcc f a₀ a` holds if and only if $f(t) = 0$ for every $t \notin [a_0, a]$. -/
@[simp, grind =]
theorem isSupportedOnIcc_iff {f : ℝ → ℂ} {a₀ a : ℝ} :
    IsSupportedOnIcc f a₀ a ↔ ∀ t : ℝ, t ∉ Icc a₀ a → f t = 0 := Iff.rfl

/-- The pointwise support of $f$ is contained in $[a_0, a]$ if and only if
`IsSupportedOnIcc f a₀ a`. -/
lemma support_subset_Icc_iff_isSupportedOnIcc {f : ℝ → ℂ} {a₀ a : ℝ} :
    Function.support f ⊆ Icc a₀ a ↔ IsSupportedOnIcc f a₀ a :=
  ⟨fun h _ ht ↦ by_contra fun hft ↦ ht (h hft), fun h t ht ↦ by_contra fun hmem ↦ ht (h t hmem)⟩

/-- The topological support of $f$ is contained in $[a_0, a]$ if and only if
`IsSupportedOnIcc f a₀ a`. -/
lemma tsupport_subset_Icc_iff_isSupportedOnIcc {f : ℝ → ℂ} {a₀ a : ℝ} :
    tsupport f ⊆ Icc a₀ a ↔ IsSupportedOnIcc f a₀ a := by
  rw [← support_subset_Icc_iff_isSupportedOnIcc]
  exact ⟨Subset.trans (subset_tsupport f), fun h ↦ closure_minimal h isClosed_Icc⟩

/-- Monotonicity of `IsSupportedOnIcc` under enlarging $[a_0, a] \subseteq [b_0, b]$. -/
lemma IsSupportedOnIcc.mono {f : ℝ → ℂ} {a₀ a b₀ b : ℝ} (hf : IsSupportedOnIcc f a₀ a)
    (h₀ : b₀ ≤ a₀) (h₁ : a ≤ b) : IsSupportedOnIcc f b₀ b :=
  fun t ht ↦ hf t fun hmem ↦ ht (Icc_subset_Icc h₀ h₁ hmem)

/-- Pointwise addition preserves `IsSupportedOnIcc` on a common interval $[a_0, a]$. -/
lemma IsSupportedOnIcc.add {f g : ℝ → ℂ} {a₀ a : ℝ} (hf : IsSupportedOnIcc f a₀ a)
    (hg : IsSupportedOnIcc g a₀ a) : IsSupportedOnIcc (f + g) a₀ a :=
  fun t ht ↦ by simp [hf t ht, hg t ht]

/-- Complex scalar multiplication preserves `IsSupportedOnIcc` on $[a_0, a]$. -/
lemma IsSupportedOnIcc.smul {f : ℝ → ℂ} {a₀ a : ℝ} (c : ℂ) (hf : IsSupportedOnIcc f a₀ a) :
    IsSupportedOnIcc (c • f) a₀ a := fun t ht ↦ by simp [hf t ht]

/-- Pointwise complex conjugation preserves `IsSupportedOnIcc` on $[a_0, a]$. -/
lemma IsSupportedOnIcc.star {f : ℝ → ℂ} {a₀ a : ℝ} (hf : IsSupportedOnIcc f a₀ a) :
    IsSupportedOnIcc (fun t ↦ Star.star (f t)) a₀ a := fun t ht ↦ by simp [hf t ht]

/-- Every function satisfying `IsSupportedOnIcc f a₀ a` has compact support. -/
lemma IsSupportedOnIcc.hasCompactSupport {f : ℝ → ℂ} {a₀ a : ℝ} (hf : IsSupportedOnIcc f a₀ a) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_subset_Icc_iff_isSupportedOnIcc.mpr hf)

/-- If $0 < a_0$ and `IsSupportedOnIcc f a₀ a`, then `tsupport f ⊆ Ioi 0`. -/
lemma IsSupportedOnIcc.tsupport_subset_Ioi {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf : IsSupportedOnIcc f a₀ a) : tsupport f ⊆ Ioi 0 :=
  (tsupport_subset_Icc_iff_isSupportedOnIcc.mpr hf).trans fun _ ht ↦ ha₀.trans_le ht.1

/-- If $0 < a_0$ and `IsSupportedOnIcc f a₀ a`, then $f(t) = 0$ for all $t \le 0$. -/
lemma IsSupportedOnIcc.eq_zero_of_nonpos {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf : IsSupportedOnIcc f a₀ a) {t : ℝ} (ht : t ≤ 0) : f t = 0 :=
  hf t fun hmem ↦ (ht.trans_lt ha₀).not_ge hmem.1

/-- The topological support of the $n$-th derivative `iteratedDeriv n f` is contained in
`tsupport f`. -/
lemma tsupport_iteratedDeriv_subset_tsupport (n : ℕ) (f : ℝ → ℂ) :
    tsupport (_root_.iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- Every $n$-th derivative of a smooth function $f : \mathbb{R} \to \mathbb{C}$ is smooth
(`ContDiff ℝ ∞`). -/
lemma contDiff_top_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (_root_.iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]
  exact contDiff_infty.mpr fun m ↦ (hf.of_le (by simp)).iterate_deriv' m n

/-- Differentiation preserves `IsSupportedOnIcc` on $[a_0, a]$. -/
lemma IsSupportedOnIcc.deriv {f : ℝ → ℂ} {a₀ a : ℝ} (hf : IsSupportedOnIcc f a₀ a) :
    IsSupportedOnIcc (_root_.deriv f) a₀ a :=
  tsupport_subset_Icc_iff_isSupportedOnIcc.mp
    (tsupport_deriv_subset.trans (tsupport_subset_Icc_iff_isSupportedOnIcc.mpr hf))

/-- Every $n$-th iterated derivative preserves `IsSupportedOnIcc` on $[a_0, a]$. -/
lemma IsSupportedOnIcc.iteratedDeriv {f : ℝ → ℂ} {a₀ a : ℝ} (hf : IsSupportedOnIcc f a₀ a)
    (n : ℕ) : IsSupportedOnIcc (_root_.iteratedDeriv n f) a₀ a :=
  tsupport_subset_Icc_iff_isSupportedOnIcc.mp
    ((tsupport_iteratedDeriv_subset_tsupport n f).trans
      (tsupport_subset_Icc_iff_isSupportedOnIcc.mpr hf))

/-- A continuous function satisfying `IsSupportedOnIcc f a₀ a` is Lebesgue integrable on
$\mathbb{R}$. -/
lemma IsSupportedOnIcc.integrable_of_continuous {f : ℝ → ℂ} {a₀ a : ℝ}
    (hf : IsSupportedOnIcc f a₀ a) (hcont : Continuous f) : Integrable f volume :=
  hcont.integrable_of_hasCompactSupport hf.hasCompactSupport

/-- A function $f : \mathbb{R} \to \mathbb{C}$ has compact topological support contained in
$(0, \infty)$ if and only if there exist $0 < a_0 \le a$ such that $f$ is supported on
$[a_0, a]$. -/
theorem hasCompactSupport_and_tsupport_subset_Ioi_iff {f : ℝ → ℂ} :
    HasCompactSupport f ∧ tsupport f ⊆ Ioi 0 ↔
      ∃ a₀ > 0, ∃ a ≥ a₀, IsSupportedOnIcc f a₀ a := by
  refine ⟨fun ⟨hcpt, hsub⟩ ↦ ?_, fun ⟨a₀, ha₀, _, _, hf⟩ ↦
    ⟨hf.hasCompactSupport, hf.tsupport_subset_Ioi ha₀⟩⟩
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, 1, le_rfl, isSupportedOnIcc_iff.mpr fun t _ ↦ by
      by_contra hft
      have hmem : t ∈ tsupport f := subset_tsupport f hft
      rw [hemp] at hmem; exact hmem⟩
  · have ha₀_mem : sInf (tsupport f) ∈ tsupport f := hcpt.isCompact.sInf_mem hne
    exact ⟨sInf (tsupport f), hsub ha₀_mem, sSup (tsupport f),
      le_csSup hcpt.isCompact.bddAbove ha₀_mem,
      tsupport_subset_Icc_iff_isSupportedOnIcc.mp fun t ht ↦
        ⟨csInf_le hcpt.isCompact.bddBelow ht, le_csSup hcpt.isCompact.bddAbove ht⟩⟩

/-- Every test function $\varphi \in \mathcal{D}(\mathbb{R}_+, \mathbb{C})$ is supported on some
closed interval $[a_0, a]$ with $0 < a_0 \le a$. -/
theorem exists_isSupportedOnIcc_of_posTest (φ : 𝓓(posHalfLine, ℂ)) :
    ∃ a₀ > 0, ∃ a ≥ a₀, IsSupportedOnIcc φ a₀ a :=
  hasCompactSupport_and_tsupport_subset_Ioi_iff.mp ⟨φ.hasCompactSupport, φ.tsupport_subset⟩

/-- Construct an element of `𝓓(posHalfLine, ℂ)` from a smooth function $f : \mathbb{R} \to
\mathbb{C}$ supported on $[a_0, a]$ with $0 < a_0$. -/
noncomputable def mkPosTest {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_supp : IsSupportedOnIcc f a₀ a) : 𝓓(posHalfLine, ℂ) :=
  ⟨f, hf_smooth, hf_supp.hasCompactSupport, hf_supp.tsupport_subset_Ioi ha₀⟩

/-- Evaluating `mkPosTest ha₀ hf_smooth hf_supp` at $t \in \mathbb{R}$ recovers $f(t)$. -/
@[simp, grind =]
theorem mkPosTest_apply {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_supp : IsSupportedOnIcc f a₀ a) (t : ℝ) :
    mkPosTest ha₀ hf_smooth hf_supp t = f t := rfl

/-- Definitional unfolding of `mkPosTest`. -/
lemma mkPosTest_def {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_supp : IsSupportedOnIcc f a₀ a) :
    mkPosTest ha₀ hf_smooth hf_supp =
      ⟨f, hf_smooth, hf_supp.hasCompactSupport, hf_supp.tsupport_subset_Ioi ha₀⟩ := rfl

/-- Canonical real smooth bump `ContDiffBump (3 / 2 : ℝ)` centered at $3/2 \in \mathbb{R}$ with
inner radius $1/4$ and outer radius $1/2$, supported on $[1, 2]$. -/
noncomputable def posBump12Bump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The inner radius of `posBump12Bump` is $1/4$. -/
@[simp, grind =]
lemma posBump12Bump_rIn : posBump12Bump.rIn = 1 / 4 := rfl

/-- The outer radius of `posBump12Bump` is $1/2$. -/
@[simp, grind =]
lemma posBump12Bump_rOut : posBump12Bump.rOut = 1 / 2 := rfl

/-- Definitional unfolding of `posBump12Bump`. -/
lemma posBump12Bump_def :
    posBump12Bump = ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Canonical complex-valued smooth bump function supported on $[1, 2] \subset (0, \infty)$ taking
the value $1$ on $[5/4, 7/4]$. -/
noncomputable def posBump12 (t : ℝ) : ℂ := (posBump12Bump t : ℂ)

/-- Evaluating `posBump12` at $t \in \mathbb{R}$ gives `(posBump12Bump t : ℂ)`. -/
@[simp, grind =] lemma posBump12_apply (t : ℝ) : posBump12 t = (posBump12Bump t : ℂ) := rfl

/-- Definitional unfolding of `posBump12`. -/
lemma posBump12_def : posBump12 = fun t : ℝ ↦ (posBump12Bump t : ℂ) := rfl

/-- The canonical bump function `posBump12` is smooth (`ContDiff ℝ ∞`). -/
lemma contDiff_posBump12 : ContDiff ℝ ∞ posBump12 :=
  Complex.ofRealCLM.contDiff.comp posBump12Bump.contDiff

/-- The canonical smooth bump `posBump12` is supported on $[1, 2]$. -/
theorem isSupportedOnIcc_posBump12 : IsSupportedOnIcc posBump12 1 2 := by
  intro t ht
  rw [posBump12_apply, Complex.ofReal_eq_zero]
  apply posBump12Bump.zero_of_le_dist
  rw [posBump12Bump_rOut, Real.dist_eq]
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-- `posBump12` takes the constant value $1$ on the inner plateau $[5/4, 7/4]$. -/
theorem posBump12_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (5 / 4 : ℝ) (7 / 4)) :
    posBump12 t = 1 := by
  rw [posBump12_apply, posBump12Bump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [Metric.mem_closedBall, posBump12Bump_rIn, Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Evaluating `posBump12` at its center $3/2$ yields $1$. -/
lemma posBump12_three_halves : posBump12 (3 / 2) = 1 :=
  posBump12_eq_one_of_mem_Icc ⟨by norm_num, by norm_num⟩

/-- `posBump12` is not identically zero. -/
theorem posBump12_ne_zero : posBump12 ≠ 0 := fun h ↦
  one_ne_zero (posBump12_three_halves.symm.trans (congr_fun h (3 / 2)))

/-- The constant function $1$ is not supported on any compact interval $[a_0, a]$. -/
theorem not_isSupportedOnIcc_const_one (a₀ a : ℝ) :
    ¬ IsSupportedOnIcc (fun _ : ℝ ↦ (1 : ℂ)) a₀ a := fun h ↦
  one_ne_zero (h (max a a₀ + 1) fun hmem ↦ by linarith [hmem.2, le_max_left a a₀])

/-- Canonical nonzero test function in `𝓓(posHalfLine, ℂ)` supported on $[1, 2]$. -/
noncomputable def posBump12Test : 𝓓(posHalfLine, ℂ) :=
  mkPosTest zero_lt_one contDiff_posBump12 isSupportedOnIcc_posBump12

/-- Evaluating `posBump12Test` at $t \in \mathbb{R}$ gives `posBump12 t`. -/
@[simp, grind =] lemma posBump12Test_apply (t : ℝ) : posBump12Test t = posBump12 t := rfl

/-- Definitional unfolding of `posBump12Test`. -/
lemma posBump12Test_def :
    posBump12Test = mkPosTest zero_lt_one contDiff_posBump12 isSupportedOnIcc_posBump12 := rfl

/-- The canonical test function `posBump12Test` is nonzero. -/
lemma posBump12Test_ne_zero : posBump12Test ≠ 0 := fun h ↦ by
  have h0 : posBump12Test (3 / 2) = 0 := by simp [h]
  rw [posBump12Test_apply, posBump12_three_halves] at h0
  exact one_ne_zero h0

/-- Non-triviality of the test function space `𝓓(posHalfLine, ℂ)` on $(0, \infty)$. -/
instance instNontrivialPosHalfLineTest : Nontrivial 𝓓(posHalfLine, ℂ) :=
  ⟨⟨posBump12Test, 0, posBump12Test_ne_zero⟩⟩

/-- Uniform $n$-th derivative supremum $\sup_{t \in \mathbb{R}} \|f^{(n)}(t)\|$ (defined as the real
`iSup` `⨆ t : ℝ, ‖iteratedDeriv n f t‖`, finite and nonnegative whenever $f$ is smooth and compactly
supported) of a function $f : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def derivSupSeminorm (n : ℕ) (f : ℝ → ℂ) : ℝ := ⨆ t : ℝ, ‖iteratedDeriv n f t‖

/-- Definitional unfolding of `derivSupSeminorm`. -/
lemma derivSupSeminorm_def (n : ℕ) (f : ℝ → ℂ) :
    derivSupSeminorm n f = ⨆ t : ℝ, ‖iteratedDeriv n f t‖ := rfl

private lemma bddAbove_range_norm_iteratedDeriv {f : ℝ → ℂ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_cpt : HasCompactSupport f) (n : ℕ) :
    BddAbove (range fun t : ℝ ↦ ‖iteratedDeriv n f t‖) := by
  have hcont : Continuous (fun t : ℝ ↦ ‖iteratedDeriv n f t‖) :=
    continuous_norm.comp (hf_smooth.continuous_iteratedDeriv n (by simp))
  have hcpt : HasCompactSupport (fun t : ℝ ↦ ‖iteratedDeriv n f t‖) :=
    HasCompactSupport.of_support_subset_isCompact hf_cpt.isCompact <|
      Subset.trans (fun t ht ↦ subset_tsupport _ (norm_ne_zero_iff.mp ht))
        (tsupport_iteratedDeriv_subset_tsupport n f)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcpt
  exact ⟨C, forall_mem_range.mpr fun x ↦ by simpa using hC x⟩

/-- Pointwise bound $\|f^{(n)}(t)\| \le \mathrm{derivSupSeminorm}\,n\,f$ for smooth compactly
supported $f : \mathbb{R} \to \mathbb{C}$. -/
lemma norm_iteratedDeriv_le_derivSupSeminorm {f : ℝ → ℂ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_cpt : HasCompactSupport f) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n f t‖ ≤ derivSupSeminorm n f :=
  le_ciSup (bddAbove_range_norm_iteratedDeriv hf_smooth hf_cpt n) t

/-- Nonnegativity of `derivSupSeminorm n f` for smooth compactly supported
$f : \mathbb{R} \to \mathbb{C}$. -/
lemma derivSupSeminorm_nonneg {f : ℝ → ℂ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_cpt : HasCompactSupport f) (n : ℕ) : 0 ≤ derivSupSeminorm n f :=
  (norm_nonneg (iteratedDeriv n f 0)).trans
    (norm_iteratedDeriv_le_derivSupSeminorm hf_smooth hf_cpt n 0)

/-- Characterization of upper bounds on `derivSupSeminorm n f` via pointwise bounds on
`‖iteratedDeriv n f t‖`. -/
lemma derivSupSeminorm_le_iff {f : ℝ → ℂ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_cpt : HasCompactSupport f) {n : ℕ} {C : ℝ} :
    derivSupSeminorm n f ≤ C ↔ ∀ t : ℝ, ‖iteratedDeriv n f t‖ ≤ C :=
  ⟨fun h t ↦ (norm_iteratedDeriv_le_derivSupSeminorm hf_smooth hf_cpt n t).trans h, ciSup_le⟩

/-- `derivSupSeminorm n` vanishes on the zero function. -/
@[simp, grind =]
lemma derivSupSeminorm_zero_right (n : ℕ) : derivSupSeminorm n (0 : ℝ → ℂ) = 0 := by
  rw [derivSupSeminorm_def]
  have h0 : (fun t : ℝ ↦ ‖iteratedDeriv n (0 : ℝ → ℂ) t‖) = fun _ ↦ 0 := by
    ext t; rw [Pi.zero_def, iteratedDeriv_const]; split_ifs <;> exact norm_zero
  rw [h0, ciSup_const]

/-- Subadditivity of `derivSupSeminorm n` on smooth compactly supported functions. -/
lemma derivSupSeminorm_add_le {f g : ℝ → ℂ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_cpt : HasCompactSupport f) (hg_smooth : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g)
    (n : ℕ) :
    derivSupSeminorm n (f + g) ≤ derivSupSeminorm n f + derivSupSeminorm n g := by
  refine (derivSupSeminorm_le_iff (f := f + g) (hf_smooth.add hg_smooth)
    (hf_cpt.add hg_cpt)).mpr fun t ↦ ?_
  rw [iteratedDeriv_add (hf_smooth.contDiffAt.of_le (by simp))
    (hg_smooth.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_iteratedDeriv_le_derivSupSeminorm hf_smooth hf_cpt n t)
    (norm_iteratedDeriv_le_derivSupSeminorm hg_smooth hg_cpt n t))

/-- Absolute homogeneity of `derivSupSeminorm n` under complex scalar multiplication. -/
lemma derivSupSeminorm_smul (c : ℂ) {f : ℝ → ℂ} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_cpt : HasCompactSupport f) (n : ℕ) :
    derivSupSeminorm n (c • f) = ‖c‖ * derivSupSeminorm n f := by
  have hcpt_c : ∀ d : ℂ, HasCompactSupport (d • f) := fun d ↦ hf_cpt.comp_left (smul_zero d)
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · apply le_antisymm
    · refine (derivSupSeminorm_le_iff (f := c • f) (hf_smooth.const_smul c)
        (hcpt_c c)).mpr fun t ↦ ?_
      rw [iteratedDeriv_const_smul_field, norm_smul]
      exact mul_le_mul_of_nonneg_left
        (norm_iteratedDeriv_le_derivSupSeminorm hf_smooth hf_cpt n t) (norm_nonneg c)
    · have hinv : derivSupSeminorm n f ≤ ‖c⁻¹‖ * derivSupSeminorm n (c • f) := by
        refine (derivSupSeminorm_le_iff hf_smooth hf_cpt).mpr fun t ↦ ?_
        have heq : f = c⁻¹ • (c • f) := by ext s; simp [hc]
        conv_lhs => rw [heq]
        rw [iteratedDeriv_const_smul_field, norm_smul]
        exact mul_le_mul_of_nonneg_left
          (norm_iteratedDeriv_le_derivSupSeminorm (hf_smooth.const_smul c) (hcpt_c c) n t)
          (norm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hinv (norm_nonneg c)
      rwa [norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at hmul

/-- Translation invariance of `derivSupSeminorm` under right-addition $t \mapsto f(t + c)$. -/
theorem derivSupSeminorm_comp_add_right (n : ℕ) (f : ℝ → ℂ) (c : ℝ) :
    derivSupSeminorm n (fun t ↦ f (t + c)) = derivSupSeminorm n f := by
  rw [derivSupSeminorm_def, iteratedDeriv_comp_add_const, derivSupSeminorm_def]
  exact (Equiv.addRight c).iSup_comp (g := fun y ↦ ‖iteratedDeriv n f y‖)

/-- Translation invariance of `derivSupSeminorm` under right-subtraction $t \mapsto f(t - c)$. -/
theorem derivSupSeminorm_comp_sub_right (n : ℕ) (f : ℝ → ℂ) (c : ℝ) :
    derivSupSeminorm n (fun t ↦ f (t - c)) = derivSupSeminorm n f := by
  simpa only [sub_eq_add_neg] using derivSupSeminorm_comp_add_right n f (-c)

private lemma deriv_star_comp_eq (f : ℝ → ℂ) (s : ℝ) :
    _root_.deriv (fun u ↦ Star.star (f u)) s = Star.star (_root_.deriv f s) := by
  by_cases hdf : DifferentiableAt ℝ f s
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hdf.hasDerivAt).deriv
  · have hndf : ¬ DifferentiableAt ℝ (fun u ↦ Star.star (f u)) s := fun h ↦ hdf <| by
      simpa [Function.comp_def] using
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s h.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hndf, deriv_zero_of_not_differentiableAt hdf, star_zero]

/-- Iterated differentiation commutes with pointwise complex conjugation on $\mathbb{R} \to
\mathbb{C}$. -/
lemma iteratedDeriv_star_eq (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    iteratedDeriv n (fun s ↦ Star.star (f s)) t = Star.star (iteratedDeriv n f t) := by
  induction n generalizing f t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', funext (deriv_star_comp_eq f), ih (_root_.deriv f) t,
      ← iteratedDeriv_succ']

/-- `derivSupSeminorm n` is invariant under pointwise complex conjugation. -/
lemma derivSupSeminorm_star (n : ℕ) (f : ℝ → ℂ) :
    derivSupSeminorm n (fun s ↦ Star.star (f s)) = derivSupSeminorm n f := by
  rw [derivSupSeminorm_def, derivSupSeminorm_def]; simp_rw [iteratedDeriv_star_eq, norm_star]

/-- The uniform $n$-th derivative seminorm bundled as a `Seminorm ℂ` on `𝓓(Ω, ℂ)`. -/
noncomputable def testFunctionDerivSeminorm {Ω : Opens ℝ} (n : ℕ) : Seminorm ℂ 𝓓(Ω, ℂ) :=
  Seminorm.ofSMulLE (fun φ ↦ derivSupSeminorm n φ) (derivSupSeminorm_zero_right n)
    (fun φ ψ ↦ derivSupSeminorm_add_le φ.contDiff φ.hasCompactSupport ψ.contDiff
      ψ.hasCompactSupport n)
    (fun c φ ↦ (derivSupSeminorm_smul c φ.contDiff φ.hasCompactSupport n).le)

/-- Evaluating `testFunctionDerivSeminorm n` on `φ` gives `derivSupSeminorm n φ`. -/
@[simp, grind =]
theorem testFunctionDerivSeminorm_apply {Ω : Opens ℝ} (n : ℕ) (φ : 𝓓(Ω, ℂ)) :
    testFunctionDerivSeminorm n φ = derivSupSeminorm n φ := rfl

/-- Definitional unfolding of `testFunctionDerivSeminorm`. -/
lemma testFunctionDerivSeminorm_def {Ω : Opens ℝ} (n : ℕ) :
    (testFunctionDerivSeminorm n : Seminorm ℂ 𝓓(Ω, ℂ)) =
      Seminorm.ofSMulLE (fun φ : 𝓓(Ω, ℂ) ↦ derivSupSeminorm n φ) (derivSupSeminorm_zero_right n)
        (fun φ ψ ↦ derivSupSeminorm_add_le φ.contDiff φ.hasCompactSupport ψ.contDiff
          ψ.hasCompactSupport n)
        (fun c φ ↦ (derivSupSeminorm_smul c φ.contDiff φ.hasCompactSupport n).le) := rfl

/-- Sequential convergence in `𝓓(posHalfLine, ℂ)`: all $u_k$ are supported in a common compact
interval $[a_0, a] \subset (0, \infty)$ ($0 < a_0 \le a$) and $\sup_t \|(u_k - f)^{(n)}(t)\| \to 0$
for every $n \in \mathbb{N}$. -/
def IsSeqTendstoPosTest (u : ℕ → 𝓓(posHalfLine, ℂ)) (f : 𝓓(posHalfLine, ℂ)) : Prop :=
  ∃ a₀ > 0, ∃ a ≥ a₀, (∀ k : ℕ, IsSupportedOnIcc (u k) a₀ a) ∧
    ∀ n : ℕ, Tendsto (fun k ↦ derivSupSeminorm n ⇑(u k - f)) atTop (𝓝 0)

/-- Unfolding characterization of sequential convergence `IsSeqTendstoPosTest` in
`𝓓(posHalfLine, ℂ)`. -/
@[simp, grind =]
theorem isSeqTendstoPosTest_iff {u : ℕ → 𝓓(posHalfLine, ℂ)} {f : 𝓓(posHalfLine, ℂ)} :
    IsSeqTendstoPosTest u f ↔
      ∃ a₀ > 0, ∃ a ≥ a₀, (∀ k : ℕ, IsSupportedOnIcc (u k) a₀ a) ∧
        ∀ n : ℕ, Tendsto (fun k ↦ derivSupSeminorm n ⇑(u k - f)) atTop (𝓝 0) := Iff.rfl

/-- Sequential convergence in `𝓓(posHalfLine, ℂ)` implies pointwise convergence at every
$t \in \mathbb{R}$. -/
lemma IsSeqTendstoPosTest.tendsto_apply {u : ℕ → 𝓓(posHalfLine, ℂ)} {f : 𝓓(posHalfLine, ℂ)}
    (hu : IsSeqTendstoPosTest u f) (t : ℝ) :
    Tendsto (fun k ↦ u k t) atTop (𝓝 (f t)) := by
  obtain ⟨_, _, _, _, _, hlim⟩ := hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hlim 0)
  simpa using norm_iteratedDeriv_le_derivSupSeminorm (u k - f).contDiff
    (u k - f).hasCompactSupport 0 t

/-- If every $u_k$ is supported on $[a_0, a]$ and `derivSupSeminorm 0 (u k - f) → 0`, then the
limit $f$ is also supported on $[a_0, a]$. -/
lemma isSupportedOnIcc_limit_of_seq {u : ℕ → 𝓓(posHalfLine, ℂ)} {f : 𝓓(posHalfLine, ℂ)}
    {a₀ a : ℝ} (hsupp : ∀ k : ℕ, IsSupportedOnIcc (u k) a₀ a)
    (hlim0 : Tendsto (fun k ↦ derivSupSeminorm 0 ⇑(u k - f)) atTop (𝓝 0)) :
    IsSupportedOnIcc f a₀ a := by
  intro t ht
  have hnorm : Tendsto (fun k ↦ ‖(u k - f) t‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa using norm_iteratedDeriv_le_derivSupSeminorm (u k - f).contDiff
        (u k - f).hasCompactSupport 0 t) hlim0
  have hconst : (fun k : ℕ ↦ ‖(u k - f) t‖) = fun _ ↦ ‖f t‖ := by ext k; simp [hsupp k t ht]
  rw [hconst] at hnorm
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm)

/-- Any constant sequence in `𝓓(posHalfLine, ℂ)` converges to its value in
`IsSeqTendstoPosTest`. -/
theorem isSeqTendstoPosTest_const (f : 𝓓(posHalfLine, ℂ)) :
    IsSeqTendstoPosTest (fun _ ↦ f) f := by
  obtain ⟨a₀, ha₀, a, ha, hsupp⟩ := exists_isSupportedOnIcc_of_posTest f
  exact ⟨a₀, ha₀, a, ha, fun _ ↦ hsupp, fun _ ↦ by simp⟩

/-- Sequential convergence `IsSeqTendstoPosTest` is closed under pointwise addition. -/
lemma IsSeqTendstoPosTest.add {u v : ℕ → 𝓓(posHalfLine, ℂ)} {f g : 𝓓(posHalfLine, ℂ)}
    (hu : IsSeqTendstoPosTest u f) (hv : IsSeqTendstoPosTest v g) :
    IsSeqTendstoPosTest (u + v) (f + g) := by
  obtain ⟨a₀₁, ha₀₁, a₁, ha₁, hsupp₁, hlim₁⟩ := hu
  obtain ⟨a₀₂, ha₀₂, a₂, ha₂, hsupp₂, hlim₂⟩ := hv
  refine ⟨min a₀₁ a₀₂, lt_min ha₀₁ ha₀₂, max a₁ a₂,
    (min_le_left _ _).trans (ha₁.trans (le_max_left _ _)),
    fun k ↦ ((hsupp₁ k).mono (min_le_left _ _) (le_max_left _ _)).add
      ((hsupp₂ k).mono (min_le_right _ _) (le_max_right _ _)), fun n ↦ ?_⟩
  refine squeeze_zero (fun k ↦ derivSupSeminorm_nonneg ((u + v) k - (f + g)).contDiff
    ((u + v) k - (f + g)).hasCompactSupport n) (fun k ↦ ?_)
    (by simpa using (hlim₁ n).add (hlim₂ n))
  have heq : ⇑((u + v) k - (f + g)) = ⇑(u k - f) + ⇑(v k - g) := by ext t; simp [add_sub_add_comm]
  rw [heq]
  exact derivSupSeminorm_add_le (u k - f).contDiff (u k - f).hasCompactSupport
    (v k - g).contDiff (v k - g).hasCompactSupport n

/-- Sequential convergence `IsSeqTendstoPosTest` is closed under complex scalar multiplication. -/
lemma IsSeqTendstoPosTest.smul (c : ℂ) {u : ℕ → 𝓓(posHalfLine, ℂ)} {f : 𝓓(posHalfLine, ℂ)}
    (hu : IsSeqTendstoPosTest u f) :
    IsSeqTendstoPosTest (fun k ↦ c • u k) (c • f) := by
  obtain ⟨a₀, ha₀, a, ha, hsupp, hlim⟩ := hu
  refine ⟨a₀, ha₀, a, ha, fun k ↦ (hsupp k).smul c, fun n ↦ ?_⟩
  have heq : (fun k ↦ derivSupSeminorm n ⇑(c • u k - c • f)) =
      fun k ↦ ‖c‖ * derivSupSeminorm n ⇑(u k - f) := by
    ext k; rw [← smul_sub]
    exact derivSupSeminorm_smul c (u k - f).contDiff (u k - f).hasCompactSupport n
  rw [heq]; simpa using (hlim n).const_mul ‖c‖

/-- Sequential convergence `IsSeqTendstoPosTest` is closed under pointwise complex conjugation. -/
lemma IsSeqTendstoPosTest.star {u : ℕ → 𝓓(posHalfLine, ℂ)} {f : 𝓓(posHalfLine, ℂ)}
    (hu : IsSeqTendstoPosTest u f) :
    IsSeqTendstoPosTest (fun k ↦ Star.star (u k)) (Star.star f) := by
  obtain ⟨a₀, ha₀, a, ha, hsupp, hlim⟩ := hu
  refine ⟨a₀, ha₀, a, ha, fun k ↦ (hsupp k).star, fun n ↦ ?_⟩
  have heq : (fun k ↦ derivSupSeminorm n ⇑(Star.star (u k) - Star.star f)) =
      fun k ↦ derivSupSeminorm n ⇑(u k - f) := by
    ext k; rw [← star_sub]; exact derivSupSeminorm_star n ⇑(u k - f)
  rw [heq]; exact hlim n

/-- The constant sequence at `posBump12Test` does not converge to `0` in
`IsSeqTendstoPosTest`. -/
theorem not_isSeqTendstoPosTest_const_posBump12Test_zero :
    ¬ IsSeqTendstoPosTest (fun _ ↦ posBump12Test) 0 := fun h ↦ by
  have hpt := h.tendsto_apply (3 / 2)
  have h0 : (0 : 𝓓(posHalfLine, ℂ)) (3 / 2) = 0 := rfl
  rw [h0] at hpt; simp only [posBump12Test_apply, posBump12_three_halves] at hpt
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hpt)

/-- The complex vector space of sequentially continuous linear functionals on `𝓓(posHalfLine, ℂ)`
(distributions on $(0, \infty)$). -/
noncomputable def posTestSeqDual : Submodule ℂ (𝓓(posHalfLine, ℂ) →ₗ[ℂ] ℂ) where
  carrier := {T | ∀ ⦃u : ℕ → 𝓓(posHalfLine, ℂ)⦄ ⦃f : 𝓓(posHalfLine, ℂ)⦄,
    IsSeqTendstoPosTest u f → Tendsto (fun k ↦ T (u k)) atTop (𝓝 (T f))}
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' h₁ h₂ _ _ hu := by simpa using (h₁ hu).add (h₂ hu)
  smul_mem' c _ hT _ _ hu := by simpa using (hT hu).const_mul c

/-- Membership in `posTestSeqDual` is sequential continuity with respect to
`IsSeqTendstoPosTest`. -/
@[simp, grind =]
theorem mem_posTestSeqDual_iff {T : 𝓓(posHalfLine, ℂ) →ₗ[ℂ] ℂ} :
    T ∈ posTestSeqDual ↔ ∀ ⦃u : ℕ → 𝓓(posHalfLine, ℂ)⦄ ⦃f : 𝓓(posHalfLine, ℂ)⦄,
      IsSeqTendstoPosTest u f → Tendsto (fun k ↦ T (u k)) atTop (𝓝 (T f)) := Iff.rfl

/-- Definitional unfolding of `posTestSeqDual`. -/
lemma posTestSeqDual_def :
    posTestSeqDual =
      { carrier := {T | ∀ ⦃u : ℕ → 𝓓(posHalfLine, ℂ)⦄ ⦃f : 𝓓(posHalfLine, ℂ)⦄,
          IsSeqTendstoPosTest u f → Tendsto (fun k ↦ T (u k)) atTop (𝓝 (T f))}
        zero_mem' := fun _ _ _ ↦ by simp
        add_mem' := fun h₁ h₂ _ _ hu ↦ by simpa using (h₁ hu).add (h₂ hu)
        smul_mem' := fun c _ hT _ _ hu ↦ by simpa using (hT hu).const_mul c } := rfl

/-- Point-evaluation linear functional $\varphi \mapsto \varphi(t_0)$ on `𝓓(posHalfLine, ℂ)`. -/
noncomputable def posTestEvalLM (t₀ : ℝ) : 𝓓(posHalfLine, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := φ t₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `posTestEvalLM t₀` on `φ` gives `φ t₀`. -/
@[simp, grind =]
lemma posTestEvalLM_apply (t₀ : ℝ) (φ : 𝓓(posHalfLine, ℂ)) : posTestEvalLM t₀ φ = φ t₀ := rfl

/-- Definitional unfolding of `posTestEvalLM`. -/
lemma posTestEvalLM_def (t₀ : ℝ) :
    posTestEvalLM t₀ =
      { toFun := fun φ ↦ φ t₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

/-- Every Dirac point-evaluation functional `posTestEvalLM t₀` belongs to `posTestSeqDual`. -/
theorem posTestEvalLM_mem_posTestSeqDual (t₀ : ℝ) : posTestEvalLM t₀ ∈ posTestSeqDual :=
  fun _ _ hu ↦ hu.tendsto_apply t₀

/-- Point evaluation at $3/2$ is non-zero on `𝓓(posHalfLine, ℂ)`. -/
theorem posTestEvalLM_three_halves_ne_zero : posTestEvalLM (3 / 2) ≠ 0 := fun h ↦ by
  have h0 : posTestEvalLM (3 / 2) posBump12Test = 0 := by simp [h]
  rw [posTestEvalLM_apply, posBump12Test_apply, posBump12_three_halves] at h0
  exact one_ne_zero h0

/-- Non-triviality of the space of distributions `posTestSeqDual` on $(0, \infty)$. -/
instance instNontrivialPosTestSeqDual : Nontrivial posTestSeqDual :=
  ⟨⟨⟨posTestEvalLM (3 / 2), posTestEvalLM_mem_posTestSeqDual (3 / 2)⟩, 0,
    fun h ↦ posTestEvalLM_three_halves_ne_zero (congr_arg Subtype.val h)⟩⟩

private lemma isSupportedOnIcc_polyPosBump (m : ℕ) :
    IsSupportedOnIcc (fun t : ℝ ↦ (t : ℂ) ^ m * posBump12 t) 1 2 :=
  fun t ht ↦ by dsimp only; rw [isSupportedOnIcc_posBump12 t ht, mul_zero]

private noncomputable def polyPosBumpTest (m : ℕ) : 𝓓(posHalfLine, ℂ) :=
  mkPosTest (a₀ := 1) (a := 2) zero_lt_one
    ((Complex.ofRealCLM.contDiff.pow m).mul contDiff_posBump12) (isSupportedOnIcc_polyPosBump m)

private noncomputable def dampedPolyPosBumpSeq (m : ℕ) : 𝓓(posHalfLine, ℂ) :=
  (((m : ℝ) + 1)⁻¹ *
    (1 + ∑ n ∈ Finset.range (m + 1), derivSupSeminorm n ⇑(polyPosBumpTest m))⁻¹ : ℂ) •
    polyPosBumpTest m

private lemma coe_dampedPolyPosBumpSeq (m : ℕ) :
    ⇑(dampedPolyPosBumpSeq m) =
      (((m : ℝ) + 1)⁻¹ *
        (1 + ∑ n ∈ Finset.range (m + 1), derivSupSeminorm n ⇑(polyPosBumpTest m))⁻¹ : ℂ) •
        ⇑(polyPosBumpTest m) := rfl

private lemma dampedPolyPosBumpSeq_apply (m : ℕ) (t : ℝ) :
    dampedPolyPosBumpSeq m t =
      (((m : ℝ) + 1)⁻¹ *
        (1 + ∑ n ∈ Finset.range (m + 1), derivSupSeminorm n ⇑(polyPosBumpTest m))⁻¹ : ℂ) *
        ((t : ℂ) ^ m * posBump12 t) := rfl

private lemma isSeqTendstoPosTest_dampedPolyPosBumpSeq :
    IsSeqTendstoPosTest dampedPolyPosBumpSeq 0 := by
  refine ⟨1, zero_lt_one, 2, one_le_two, fun m ↦ (isSupportedOnIcc_polyPosBump m).smul _,
    fun n ↦ ?_⟩
  refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [Real.norm_of_nonneg (derivSupSeminorm_nonneg (dampedPolyPosBumpSeq m - 0).contDiff
    (dampedPolyPosBumpSeq m - 0).hasCompactSupport n), sub_zero]
  let S : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), derivSupSeminorm j ⇑(polyPosBumpTest m)
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦
    derivSupSeminorm_nonneg (polyPosBumpTest m).contDiff (polyPosBumpTest m).hasCompactSupport j)
  rw [coe_dampedPolyPosBumpSeq,
    derivSupSeminorm_smul _ (polyPosBumpTest m).contDiff (polyPosBumpTest m).hasCompactSupport n]
  have hnorm_c : ‖(((m : ℝ) + 1)⁻¹ * S⁻¹ : ℂ)‖ = ((m : ℝ) + 1)⁻¹ * S⁻¹ := by
    have hcast : (((m : ℝ) + 1)⁻¹ * S⁻¹ : ℂ) = ((((m : ℝ) + 1)⁻¹ * S⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_c]
  have hn_le_S : derivSupSeminorm n ⇑(polyPosBumpTest m) ≤ S := by
    have hmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    linarith [Finset.single_le_sum (fun j _ ↦ derivSupSeminorm_nonneg
      (polyPosBumpTest m).contDiff (polyPosBumpTest m).hasCompactSupport j) hmem]
  calc ((m : ℝ) + 1)⁻¹ * S⁻¹ * derivSupSeminorm n ⇑(polyPosBumpTest m)
    _ = ((m : ℝ) + 1)⁻¹ * (S⁻¹ * derivSupSeminorm n ⇑(polyPosBumpTest m)) := by ring
    _ ≤ ((m : ℝ) + 1)⁻¹ * (S⁻¹ * S) := by gcongr
    _ = 1 / ((m : ℝ) + 1) := by rw [inv_mul_cancel₀ hS_pos.ne', mul_one, one_div]

private lemma linearIndependent_dampedPolyPosBumpSeq :
    LinearIndependent ℂ dampedPolyPosBumpSeq := by
  rw [linearIndependent_iff']
  intro s c hsum m hm
  let d : ℕ → ℂ := fun i ↦ (((i : ℝ) + 1)⁻¹ *
    (1 + ∑ n ∈ Finset.range (i + 1), derivSupSeminorm n ⇑(polyPosBumpTest i))⁻¹ : ℂ)
  let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (c i * d i) * Polynomial.X ^ i
  have hP_eval : ∀ t ∈ Icc (5 / 4 : ℝ) (7 / 4), P.eval (t : ℂ) = 0 := by
    intro t ht
    have heval : (∑ i ∈ s, c i • dampedPolyPosBumpSeq i) t = 0 := by rw [hsum]; rfl
    have hsum_t : (∑ i ∈ s, c i • dampedPolyPosBumpSeq i) t =
        ∑ i ∈ s, (c i * d i) * (t : ℂ) ^ i := by
      rw [← posTestEvalLM_apply t, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, posTestEvalLM_apply, dampedPolyPosBumpSeq_apply,
        posBump12_eq_one_of_mem_Icc ht, smul_eq_mul]
      dsimp only [d]
      ring
    rw [hsum_t] at heval
    simpa [P, Polynomial.eval_finsetSum] using heval
  have hinf : ((fun t : ℝ ↦ (t : ℂ)) '' Icc (5 / 4 : ℝ) (7 / 4)).Infinite :=
    (Icc_infinite (by norm_num : (5 / 4 : ℝ) < 7 / 4)).image
      (fun _ _ _ _ h ↦ Complex.ofReal_injective h)
  have hP0 : P = 0 := P.eq_zero_of_infinite_isRoot <| hinf.mono <| by
    rintro z ⟨t, ht, rfl⟩; exact hP_eval t ht
  have hcoeff : P.coeff m = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hcoeff_eq : P.coeff m = c m * d m := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ s, (Polynomial.C (c i * d i) * Polynomial.X ^ i).coeff m =
        if i = m then c m * d m else 0 := fun i _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · subst h2; ring
      · omega
      · omega
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s m]
    simp [hm]
  rw [hcoeff_eq] at hcoeff
  have hS_pos : 0 < 1 + ∑ n ∈ Finset.range (m + 1), derivSupSeminorm n ⇑(polyPosBumpTest m) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun n _ ↦
      derivSupSeminorm_nonneg (polyPosBumpTest m).contDiff (polyPosBumpTest m).hasCompactSupport n)
  have hd_ne : d m ≠ 0 := by
    dsimp [d]
    have hr : (((m : ℝ) + 1)⁻¹ *
      (1 + ∑ n ∈ Finset.range (m + 1), derivSupSeminorm n ⇑(polyPosBumpTest m))⁻¹ : ℝ) ≠ 0 := by
      positivity
    exact_mod_cast hr
  exact (mul_eq_zero.mp hcoeff).resolve_right hd_ne

/-- There exists a $\mathbb{C}$-linear functional on `𝓓(posHalfLine, ℂ)` that does not belong to
`posTestSeqDual` (is not sequentially continuous). -/
theorem exists_not_mem_posTestSeqDual :
    ∃ T : 𝓓(posHalfLine, ℂ) →ₗ[ℂ] ℂ, T ∉ posTestSeqDual := by
  classical
  have hli := linearIndependent_dampedPolyPosBumpSeq
  let S : Submodule ℂ 𝓓(posHalfLine, ℂ) := Submodule.span ℂ (range dampedPolyPosBumpSeq)
  let b : Module.Basis ℕ ℂ S := Module.Basis.span hli
  let f : S →ₗ[ℂ] ℂ := b.constr ℂ (fun _ : ℕ ↦ (1 : ℂ))
  obtain ⟨T, hT⟩ := LinearMap.exists_extend f
  refine ⟨T, fun hcont ↦ ?_⟩
  have hlim := hcont isSeqTendstoPosTest_dampedPolyPosBumpSeq
  have hT_eq : ∀ m : ℕ, T (dampedPolyPosBumpSeq m) = 1 := fun m ↦ by
    have hbm : (b m : 𝓓(posHalfLine, ℂ)) = dampedPolyPosBumpSeq m :=
      congr_arg Subtype.val (Module.Basis.span_apply hli m)
    have h1 : T (b m : 𝓓(posHalfLine, ℂ)) = f (b m) := LinearMap.congr_fun hT (b m)
    rw [← hbm, h1]; simp [f]
  simp only [hT_eq, map_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end PaleyWiener

end PosHalfLineTestFunctions
