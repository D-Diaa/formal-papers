module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Multiresolution Analysis with General Dilation and the Dilation-$-2$ Haar Tile

A *multiresolution analysis (MRA)* of $L^2(\mathbb{R})$ with dilation factor $a \in \mathbb{R}
\setminus \{0\}$ (Stéphane Mallat, *Multiresolution approximations and wavelet orthonormal bases of
$L^2(\mathbb{R})$*, Trans. Amer. Math. Soc. **315** (1989), 69–87; Ingrid Daubechies, *Ten Lectures
on Wavelets*, SIAM, 1992; P. Wojtaszczyk, *A Mathematical Introduction to Wavelets*, Cambridge
University Press, 1997) consists of a doubly infinite nested sequence of closed subspaces
$(V_j)_{j \in \mathbb{Z}}$ of $L^2(\mathbb{R})$ and a scaling function $\varphi \in L^2(\mathbb{R})$
such that:
1. $V_j \subseteq V_{j+1}$ for all $j \in \mathbb{Z}$;
2. $\overline{\bigcup_{j \in \mathbb{Z}} V_j} = L^2(\mathbb{R})$ (density);
3. $\bigcap_{j \in \mathbb{Z}} V_j = \{0\}$ (trivial intersection);
4. $f \in V_j \iff f(a \cdot) \in V_{j+1}$ (dilation covariance);
5. $\{\varphi(\cdot - k) : k \in \mathbb{Z}\}$ is a Hilbert basis of $V_0$.

Unlike the classical Haar scaling function $\mathbf{1}_{[0, 1)}$ for dilation $a = 2$, the negative
dilation factor $a = -2$ requires a shifted self-similar tile whose two dilated copies partition the
tile itself up to a null set. The unique interval fixed by the radix-$-2$ iterated function system
$x \mapsto -x/2$, $x \mapsto -(x+1)/2$ is $[-2/3, 1/3)$, because
$$x \in \bigl(-\tfrac{2}{3}, \tfrac{1}{3}\bigr] \iff
  -2x \in \bigl[-\tfrac{2}{3}, \tfrac{1}{3}\bigr) \ \lor\
  (-2x - 1) \in \bigl[-\tfrac{2}{3}, \tfrac{1}{3}\bigr),$$
giving the two-scale refinement equation
$$\mathbf{1}_{[-2/3, 1/3)}(x) = \mathbf{1}_{[-2/3, 1/3)}(-2x) + \mathbf{1}_{[-2/3, 1/3)}(-2x - 1)
  \qquad \text{for a.e. } x \in \mathbb{R}.$$

## Main declarations

* `MeasureTheory.Lp.dilateReal`: the continuous linear dilation operator $f \mapsto f(a \cdot)$ on
  `Lp ℝ 2 (volume : Measure ℝ)` for any nonzero `a : ℝ`, with exact norm `Real.sqrt |a⁻¹| * ‖f‖`.
* `MeasureTheory.IsMultiresolutionAnalysis`: general dilation-$a$ multiresolution analysis predicate
  on `Lp ℝ 2 (volume : Measure ℝ)`, with monotonicity (`IsMultiresolutionAnalysis.mono`), unit
  scaling norm (`IsMultiresolutionAnalysis.norm_scaling`), and non-degeneracy lemmas
  (`not_isMultiresolutionAnalysis_zero_scaling`, `not_isMultiresolutionAnalysis_bot`).
* `MeasureTheory.negTwoScalingInterval`, `MeasureTheory.negTwoScalingFun`: the interval
  `[-2/3, 1/3)` and its indicator function $\varphi = \mathbf{1}_{[-2/3, 1/3)} \in L^2(\mathbb{R})$.
* `MeasureTheory.negTwoTile`, `MeasureTheory.negTwoTileL2`: the shifted scaled tiles
  $T_{j,k} = \{x \mid (-2)^j x - k \in [-2/3, 1/3)\}$ and their $L^2$ indicators, satisfying the
  two-scale refinement identity `negTwoTileL2_refinement`.
* `MeasureTheory.negTwoMRA`: the closed linear spans $V_j = \overline{\mathrm{span}}\{T_{j,k}\}$.
* `MeasureTheory.isMultiresolutionAnalysis_negTwoMRA`,
  `MeasureTheory.exists_isMultiresolutionAnalysis_negTwoScalingFun`: proof that
  $\varphi = \mathbf{1}_{[-2/3, 1/3)}$ is a scaling function for a dilation-$-2$ MRA of
  $L^2(\mathbb{R})$.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace symmDiff

namespace MeasureTheory

section DilationOperator

/-- Multiplication on the left by a nonzero real scalar `a` is quasi-measure-preserving for
Lebesgue measure on `ℝ`. -/
theorem quasiMeasurePreserving_mul_left_volume {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume := by
  refine ⟨(measurable_const_mul a).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  rw [Real.map_volume_mul_left ha, smul_apply, hs, smul_zero]

/-- Exact `L²` seminorm scaling under real dilation `x ↦ a * x` (`a ≠ 0`). -/
theorem eLpNorm_comp_mul_left_two {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x : ℝ ↦ f (a * x)) 2 volume =
      ENNReal.ofReal (Real.sqrt |a⁻¹|) * eLpNorm f 2 volume := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ a * x) volume (ENNReal.ofReal |a⁻¹| • volume) :=
    ⟨measurable_const_mul a, Real.map_volume_mul_left ha⟩
  have hf' : AEStronglyMeasurable f (ENNReal.ofReal |a⁻¹| • volume) :=
    hf.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hs])
  have hc : ENNReal.ofReal |a⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero ha))).ne'
  change eLpNorm (f ∘ fun x : ℝ ↦ a * x) 2 volume = _
  rw [eLpNorm_comp_measurePreserving hf' hmp,
    eLpNorm_smul_measure_of_ne_zero hc f 2 volume]
  congr 1
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)]
  positivity

/-- Composition with `x ↦ a * x` (`a ≠ 0`) preserves membership in `L²(ℝ)`. -/
theorem MemLp.comp_mul_left_two {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) :
    MemLp (fun x : ℝ ↦ f (a * x)) 2 volume := by
  rw [memLp_iff, eLpNorm_comp_mul_left_two ha hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top

private noncomputable def dilateRealLM (a : ℝ) (ha : a ≠ 0) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun f := ((Lp.memLp f).comp_mul_left_two ha).toLp (fun x ↦ f (a * x))
  map_add' f g := by
    rw [Lp.ext_iff]
    have hq := quasiMeasurePreserving_mul_left_volume ha
    filter_upwards [((Lp.memLp (f + g)).comp_mul_left_two ha).coeFn_toLp,
      ((Lp.memLp f).comp_mul_left_two ha).coeFn_toLp,
      ((Lp.memLp g).comp_mul_left_two ha).coeFn_toLp,
      hq.ae_eq_comp (Lp.coeFn_add f g),
      Lp.coeFn_add (((Lp.memLp f).comp_mul_left_two ha).toLp (fun x ↦ f (a * x)))
        (((Lp.memLp g).comp_mul_left_two ha).toLp (fun x ↦ g (a * x)))] with x h1 h2 h3 h4 h5
    simp only [Function.comp_apply, Pi.add_apply] at h4 h5
    rw [h1, h4, h5, h2, h3]
  map_smul' c f := by
    rw [Lp.ext_iff]
    have hq := quasiMeasurePreserving_mul_left_volume ha
    filter_upwards [((Lp.memLp (c • f)).comp_mul_left_two ha).coeFn_toLp,
      ((Lp.memLp f).comp_mul_left_two ha).coeFn_toLp,
      hq.ae_eq_comp (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (((Lp.memLp f).comp_mul_left_two ha).toLp (fun x ↦ f (a * x)))]
      with x h1 h2 h3 h4
    simp only [Function.comp_apply, RingHom.id_apply, Pi.smul_apply] at h3 h4 ⊢
    rw [h1, h3, h4, h2]

private theorem norm_dilateRealLM (a : ℝ) (ha : a ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖dilateRealLM a ha f‖ = Real.sqrt |a⁻¹| * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hcoe := ((Lp.memLp f).comp_mul_left_two ha).coeFn_toLp
  change (eLpNorm (((Lp.memLp f).comp_mul_left_two ha).toLp (fun x ↦ f (a * x))) 2 volume).toReal =
    _
  rw [eLpNorm_congr_ae hcoe, eLpNorm_comp_mul_left_two ha (Lp.aestronglyMeasurable f),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Continuous linear dilation operator `(Lp.dilateReal a ha f)(x) = f(a * x)` on `L²(ℝ)` for any
nonzero real scalar `a`. -/
noncomputable def Lp.dilateReal (a : ℝ) (ha : a ≠ 0) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous (dilateRealLM a ha) (Real.sqrt |a⁻¹|)
    (fun f ↦ (norm_dilateRealLM a ha f).le)

/-- Almost-everywhere evaluation of `Lp.dilateReal`. -/
theorem Lp.coeFn_dilateReal (a : ℝ) (ha : a ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (Lp.dilateReal a ha f : ℝ → ℝ) =ᵐ[volume] fun x ↦ f (a * x) :=
  ((Lp.memLp f).comp_mul_left_two ha).coeFn_toLp

/-- Exact operator norm scaling of `Lp.dilateReal`: `‖Lp.dilateReal a ha f‖ = √|a⁻¹| * ‖f‖`. -/
@[simp, grind =]
theorem Lp.norm_dilateReal (a : ℝ) (ha : a ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖Lp.dilateReal a ha f‖ = Real.sqrt |a⁻¹| * ‖f‖ :=
  norm_dilateRealLM a ha f

/-- Dilation by `1` is the identity on `L²(ℝ)`. -/
@[simp, grind =]
theorem Lp.dilateReal_one (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp.dilateReal 1 one_ne_zero f = f := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_dilateReal 1 one_ne_zero f] with x hx
  simpa using hx

/-- Composition law for `Lp.dilateReal`:
`dilateReal a (dilateReal b f) = dilateReal (b * a) f`. -/
theorem Lp.dilateReal_comp (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp.dilateReal a ha (Lp.dilateReal b hb f) =
      Lp.dilateReal (b * a) (mul_ne_zero hb ha) f := by
  rw [Lp.ext_iff]
  have h2 := (quasiMeasurePreserving_mul_left_volume ha).ae_eq_comp (Lp.coeFn_dilateReal b hb f)
  filter_upwards [Lp.coeFn_dilateReal a ha (Lp.dilateReal b hb f), h2,
    Lp.coeFn_dilateReal (b * a) (mul_ne_zero hb ha) f] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, mul_assoc]

private theorem dilateReal_congr {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp.dilateReal a ha f = Lp.dilateReal b hb f := by
  subst hab; rfl

/-- Left inverse law for `Lp.dilateReal`. -/
@[simp, grind =]
theorem Lp.dilateReal_inv_comp (a : ℝ) (ha : a ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp.dilateReal a⁻¹ (inv_ne_zero ha) (Lp.dilateReal a ha f) = f := by
  rw [Lp.dilateReal_comp, dilateReal_congr _ one_ne_zero (mul_inv_cancel₀ ha), Lp.dilateReal_one]

/-- Right inverse law for `Lp.dilateReal`. -/
@[simp, grind =]
theorem Lp.dilateReal_comp_inv (a : ℝ) (ha : a ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp.dilateReal a ha (Lp.dilateReal a⁻¹ (inv_ne_zero ha) f) = f := by
  rw [Lp.dilateReal_comp, dilateReal_congr _ one_ne_zero (inv_mul_cancel₀ ha), Lp.dilateReal_one]

/-- Action of `Lp.dilateReal` on an `L²` indicator function: preimage by `x ↦ a * x`. -/
theorem Lp.dilateReal_indicatorConstLp (a : ℝ) (ha : a ≠ 0) {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : volume s ≠ ∞) (c : ℝ) :
    Lp.dilateReal a ha (indicatorConstLp 2 hs hμs c) =
      indicatorConstLp 2 (hs.preimage (measurable_const_mul a))
        (by
          rw [Real.volume_preimage_mul_left ha]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμs)
        c := by
  rw [Lp.ext_iff]
  have hμs' : volume ((fun x : ℝ ↦ a * x) ⁻¹' s) ≠ ∞ := by
    rw [Real.volume_preimage_mul_left ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμs
  have h2 := (quasiMeasurePreserving_mul_left_volume ha).ae_eq_comp
    (indicatorConstLp_coeFn (μ := volume) (p := 2) (hs := hs) (hμs := hμs) (c := c))
  filter_upwards [Lp.coeFn_dilateReal a ha (indicatorConstLp 2 hs hμs c), h2,
    indicatorConstLp_coeFn (μ := volume) (p := 2)
      (hs := hs.preimage (measurable_const_mul a)) (hμs := hμs') (c := c)] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3]
  by_cases hmem : a * x ∈ s <;> simp [hmem]

end DilationOperator

section GeneralMRA

/-- A family of closed subspaces `(V j)_{j : ℤ}` of `L²(ℝ)` and a scaling function `φ ∈ L²(ℝ)`
form a **multiresolution analysis (MRA) with dilation factor `a ≠ 0`** (Mallat 1989,
Daubechies 1992, Wojtaszczyk 1997) if:
1. each `V j` is closed in `L²(ℝ)`;
2. `V j ≤ V (j + 1)` for every `j : ℤ`;
3. `⋃ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))` is dense in `L²(ℝ)`;
4. `⋂ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ))) = {0}`;
5. `f ∈ V j ↔ Lp.dilateReal a ha f ∈ V (j + 1)` for all `j : ℤ` and `f ∈ L²(ℝ)`;
6. the integer translates `x ↦ φ (x - k)` (`k : ℤ`) form a Hilbert basis of `V 0`. -/
def IsMultiresolutionAnalysis (a : ℝ) (ha : a ≠ 0)
    (V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (φ : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  (∀ j : ℤ, IsClosed (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) ∧
  (∀ j : ℤ, V j ≤ V (j + 1)) ∧
  closure (⋃ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = Set.univ ∧
  (⋂ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = {0} ∧
  (∀ j : ℤ, ∀ f : Lp ℝ 2 (volume : Measure ℝ), f ∈ V j ↔ Lp.dilateReal a ha f ∈ V (j + 1)) ∧
  ∃ b : HilbertBasis ℤ ℝ (V 0), ∀ k : ℤ,
    ((b k : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ φ (x - (k : ℝ))

/-- Unfolding lemma for `IsMultiresolutionAnalysis`. -/
theorem isMultiresolutionAnalysis_def (a : ℝ) (ha : a ≠ 0)
    (V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsMultiresolutionAnalysis a ha V φ ↔
      (∀ j : ℤ, IsClosed (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) ∧
      (∀ j : ℤ, V j ≤ V (j + 1)) ∧
      closure (⋃ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = Set.univ ∧
      (⋂ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = {0} ∧
      (∀ j : ℤ, ∀ f : Lp ℝ 2 (volume : Measure ℝ), f ∈ V j ↔ Lp.dilateReal a ha f ∈ V (j + 1)) ∧
      ∃ b : HilbertBasis ℤ ℝ (V 0), ∀ k : ℤ,
        ((b k : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ φ (x - (k : ℝ)) := by
  rw [IsMultiresolutionAnalysis]

/-- Each subspace `V j` of a multiresolution analysis is closed. -/
theorem IsMultiresolutionAnalysis.isClosed {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) (j : ℤ) :
    IsClosed (V j : Set (Lp ℝ 2 (volume : Measure ℝ))) :=
  h.1 j

/-- Each subspace `V j` of a multiresolution analysis is contained in `V (j + 1)`. -/
theorem IsMultiresolutionAnalysis.le_succ {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) (j : ℤ) :
    V j ≤ V (j + 1) :=
  h.2.1 j

/-- The union of the subspaces `V j` of a multiresolution analysis is dense in `L²(ℝ)`. -/
theorem IsMultiresolutionAnalysis.closure_iUnion_eq_univ {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) :
    closure (⋃ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = Set.univ :=
  h.2.2.1

/-- The intersection of the subspaces `V j` of a multiresolution analysis is `{0}`. -/
theorem IsMultiresolutionAnalysis.iInter_eq_singleton_zero {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) :
    (⋂ j : ℤ, (V j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = {0} :=
  h.2.2.2.1

/-- Dilation covariance of a multiresolution analysis:
`f ∈ V j ↔ Lp.dilateReal a ha f ∈ V (j + 1)`. -/
theorem IsMultiresolutionAnalysis.mem_iff_dilate {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) (j : ℤ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    f ∈ V j ↔ Lp.dilateReal a ha f ∈ V (j + 1) :=
  h.2.2.2.2.1 j f

/-- The integer translates of the scaling function of an MRA form a Hilbert basis of `V 0`. -/
theorem IsMultiresolutionAnalysis.exists_hilbertBasis {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) :
    ∃ b : HilbertBasis ℤ ℝ (V 0), ∀ k : ℤ,
      ((b k : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦ φ (x - (k : ℝ)) :=
  h.2.2.2.2.2

/-- Monotonicity of a multiresolution analysis: `i ≤ j → V i ≤ V j`. -/
theorem IsMultiresolutionAnalysis.mono {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) {i j : ℤ} (hij : i ≤ j) :
    V i ≤ V j := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hij
  clear hij
  induction n with
  | zero => simp
  | succ n ih =>
    simpa [Int.natCast_succ, add_assoc] using le_trans ih (h.le_succ (i + (n : ℤ)))

/-- The scaling function `φ` of any MRA belongs to `V 0` and has unit `L²` norm. -/
theorem IsMultiresolutionAnalysis.scaling_mem_zero_and_norm {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) :
    φ ∈ V 0 ∧ ‖φ‖ = 1 := by
  obtain ⟨b, hb⟩ := h.exists_hilbertBasis
  have h0 : (b 0 : Lp ℝ 2 (volume : Measure ℝ)) = φ := by
    rw [Lp.ext_iff]
    filter_upwards [hb 0] with x hx
    simpa using hx
  rw [← h0]
  exact ⟨(b 0).2, b.orthonormal.1 0⟩

/-- The scaling function `φ` of any MRA belongs to `V 0`. -/
theorem IsMultiresolutionAnalysis.scaling_mem_zero {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) :
    φ ∈ V 0 :=
  h.scaling_mem_zero_and_norm.1

/-- The scaling function `φ` of any MRA has unit `L²` norm. -/
theorem IsMultiresolutionAnalysis.norm_scaling {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) :
    ‖φ‖ = 1 :=
  h.scaling_mem_zero_and_norm.2

/-- The scaling function `φ` of any MRA is nonzero. -/
theorem IsMultiresolutionAnalysis.scaling_ne_zero {a : ℝ} {ha : a ≠ 0}
    {V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))} {φ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsMultiresolutionAnalysis a ha V φ) :
    φ ≠ 0 := by
  intro h0
  have hnorm := h.norm_scaling
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- The zero function cannot be the scaling function of any MRA. -/
theorem not_isMultiresolutionAnalysis_zero_scaling (a : ℝ) (ha : a ≠ 0)
    (V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    ¬ IsMultiresolutionAnalysis a ha V 0 :=
  fun h ↦ h.scaling_ne_zero rfl

/-- The constant trivial family `V _ = ⊥` cannot form an MRA for any scaling function `φ`. -/
theorem not_isMultiresolutionAnalysis_bot (a : ℝ) (ha : a ≠ 0)
    (φ : Lp ℝ 2 (volume : Measure ℝ)) :
    ¬ IsMultiresolutionAnalysis a ha (fun _ ↦ ⊥) φ :=
  fun h ↦ h.scaling_ne_zero (by simpa using h.scaling_mem_zero)

end GeneralMRA

section NegTwoTiling

/-- The self-similar radix-$-2$ scaling interval `[-2/3, 1/3)`. -/
noncomputable def negTwoScalingInterval : Set ℝ :=
  Set.Ico (-2 / 3 : ℝ) (1 / 3)

/-- Unfolding lemma for `negTwoScalingInterval`. -/
theorem negTwoScalingInterval_def :
    negTwoScalingInterval = Set.Ico (-2 / 3 : ℝ) (1 / 3) := by
  rw [negTwoScalingInterval]

/-- `negTwoScalingInterval` is measurable. -/
theorem measurableSet_negTwoScalingInterval : MeasurableSet negTwoScalingInterval := by
  rw [negTwoScalingInterval_def]
  exact measurableSet_Ico

/-- Lebesgue measure of `negTwoScalingInterval` is `1`. -/
@[simp, grind =]
theorem volume_negTwoScalingInterval : volume negTwoScalingInterval = 1 := by
  rw [negTwoScalingInterval_def, Real.volume_Ico]
  norm_num

/-- The `(j, k)` tile for dilation `-2`:
`negTwoTile j k = {x : ℝ | (-2)^j * x - k ∈ [-2/3, 1/3)}`. -/
noncomputable def negTwoTile (j k : ℤ) : Set ℝ :=
  {x : ℝ | (-2 : ℝ) ^ j * x - (k : ℝ) ∈ negTwoScalingInterval}

/-- Unfolding lemma for `negTwoTile`. -/
theorem negTwoTile_def (j k : ℤ) :
    negTwoTile j k = {x : ℝ | (-2 : ℝ) ^ j * x - (k : ℝ) ∈ negTwoScalingInterval} := by
  rw [negTwoTile]

/-- Membership characterization for `negTwoTile j k`. -/
@[simp, grind =]
theorem mem_negTwoTile_iff (j k : ℤ) (x : ℝ) :
    x ∈ negTwoTile j k ↔ (-2 : ℝ) ^ j * x - (k : ℝ) ∈ negTwoScalingInterval := by
  rw [negTwoTile_def, Set.mem_ofPred_eq]

/-- Every tile `negTwoTile j k` is measurable. -/
theorem measurableSet_negTwoTile (j k : ℤ) : MeasurableSet (negTwoTile j k) := by
  rw [negTwoTile_def]
  exact measurableSet_negTwoScalingInterval.preimage
    ((measurable_const_mul ((-2 : ℝ) ^ j)).sub measurable_const)

/-- Exact Lebesgue measure of `negTwoTile j k`: `volume (negTwoTile j k) = 2 ^ (-j)`. -/
@[simp, grind =]
theorem volume_negTwoTile (j k : ℤ) :
    volume (negTwoTile j k) = ENNReal.ofReal ((2 : ℝ) ^ (-j)) := by
  have hne : (-2 : ℝ) ^ j ≠ 0 := zpow_ne_zero j (by norm_num)
  have hpre : negTwoTile j k =
      (fun x : ℝ ↦ (-2 : ℝ) ^ j * x) ⁻¹' ((fun y : ℝ ↦ y - (k : ℝ)) ⁻¹' negTwoScalingInterval) := by
    ext x; simp
  rw [hpre, Real.volume_preimage_mul_left hne,
    (measurePreserving_sub_right volume (k : ℝ)).measure_preimage
      measurableSet_negTwoScalingInterval.nullMeasurableSet,
    volume_negTwoScalingInterval, mul_one]
  congr 1
  rw [abs_inv, abs_zpow, abs_neg, abs_of_pos zero_lt_two, zpow_neg]

/-- Every tile `negTwoTile j k` has finite Lebesgue measure. -/
theorem volume_negTwoTile_ne_top (j k : ℤ) : volume (negTwoTile j k) ≠ ∞ := by
  rw [volume_negTwoTile]
  exact ENNReal.ofReal_ne_top

/-- For each scale `j : ℤ`, the tiles `(negTwoTile j k)_{k : ℤ}` are pairwise disjoint. -/
theorem disjoint_negTwoTile (j : ℤ) {k₁ k₂ : ℤ} (h : k₁ ≠ k₂) :
    Disjoint (negTwoTile j k₁) (negTwoTile j k₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_negTwoTile_iff, negTwoScalingInterval_def, Set.mem_Ico] at hx1 hx2
  have hdiff : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hge : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  linarith

/-- At scale `j = 0`, `negTwoTile 0 0 = negTwoScalingInterval`. -/
@[simp, grind =]
theorem negTwoTile_zero_zero : negTwoTile 0 0 = negTwoScalingInterval := by
  ext x; simp

/-- Exact dilation covariance of `negTwoTile`: preimage under `x ↦ -2 * x` shifts scale `j` to
`j + 1`. -/
theorem preimage_negTwo_negTwoTile (j k : ℤ) :
    (fun x : ℝ ↦ (-2 : ℝ) * x) ⁻¹' negTwoTile j k = negTwoTile (j + 1) k := by
  ext x
  simp only [Set.mem_preimage, mem_negTwoTile_iff]
  rw [zpow_add_one₀ (by norm_num : (-2 : ℝ) ≠ 0), mul_assoc]

/-- Two-scale set partition (up to two boundary points of measure zero):
`negTwoTile j k =ᵐ negTwoTile (j + 1) (-2 * k) ∪ negTwoTile (j + 1) (-2 * k + 1)`. -/
theorem negTwoTile_ae_eq_union (j k : ℤ) :
    negTwoTile j k =ᵐ[volume]
      (negTwoTile (j + 1) (-2 * k) ∪ negTwoTile (j + 1) (-2 * k + 1) : Set ℝ) := by
  rw [ae_eq_set]
  have hne : (-2 : ℝ) ^ j ≠ 0 := zpow_ne_zero j (by norm_num)
  let bdry : Set ℝ := {((k : ℝ) - 2 / 3) / (-2 : ℝ) ^ j, ((k : ℝ) + 1 / 3) / (-2 : ℝ) ^ j}
  have hsub : negTwoTile j k ∆ (negTwoTile (j + 1) (-2 * k) ∪ negTwoTile (j + 1) (-2 * k + 1)) ⊆
      bdry := by
    intro x hx
    let y : ℝ := (-2 : ℝ) ^ j * x - (k : ℝ)
    have hpow : (-2 : ℝ) ^ (j + 1) = (-2 : ℝ) ^ j * (-2 : ℝ) :=
      zpow_add_one₀ (by norm_num : (-2 : ℝ) ≠ 0) j
    have h1 : x ∈ negTwoTile j k ↔ (-2 / 3 : ℝ) ≤ y ∧ y < 1 / 3 := by
      simp [y, negTwoScalingInterval_def]
    have h2 : x ∈ negTwoTile (j + 1) (-2 * k) ↔ (-1 / 6 : ℝ) < y ∧ y ≤ 1 / 3 := by
      simp only [mem_negTwoTile_iff, negTwoScalingInterval_def, Set.mem_Ico, hpow]
      push_cast
      have heq : (-2 : ℝ) ^ j * -2 * x - -2 * (k : ℝ) = -2 * y := by dsimp only [y]; ring
      rw [heq]; constructor <;> intro h <;> constructor <;> linarith
    have h3 : x ∈ negTwoTile (j + 1) (-2 * k + 1) ↔ (-2 / 3 : ℝ) < y ∧ y ≤ -1 / 6 := by
      simp only [mem_negTwoTile_iff, negTwoScalingInterval_def, Set.mem_Ico, hpow]
      push_cast
      have heq : (-2 : ℝ) ^ j * -2 * x - (-2 * (k : ℝ) + 1) = -2 * y - 1 := by
        dsimp only [y]; ring
      rw [heq]; constructor <;> intro h <;> constructor <;> linarith
    have hunion : x ∈ negTwoTile (j + 1) (-2 * k) ∪ negTwoTile (j + 1) (-2 * k + 1) ↔
        (-2 / 3 : ℝ) < y ∧ y ≤ 1 / 3 := by
      rw [Set.mem_union, h2, h3]
      constructor
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> constructor <;> linarith
      · rintro ⟨ha, hb⟩
        rcases le_or_gt y (-1 / 6) with hy | hy
        · exact Or.inr ⟨ha, hy⟩
        · exact Or.inl ⟨hy, hb⟩
    rcases hx with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · rw [h1] at hL; rw [hunion] at hR
      have hy : y = -2 / 3 := le_antisymm (by by_contra hgt; exact hR ⟨not_le.mp hgt, hL.2.le⟩) hL.1
      exact Or.inl (eq_div_of_mul_eq hne (by dsimp only [y] at hy; linarith))
    · rw [hunion] at hR; rw [h1] at hL
      have hy : y = 1 / 3 := le_antisymm hR.2 (by by_contra hlt; exact hL ⟨hR.1.le, not_le.mp hlt⟩)
      exact Or.inr (eq_div_of_mul_eq hne (by dsimp only [y] at hy; linarith))
  have hsymm : volume
      (negTwoTile j k ∆ (negTwoTile (j + 1) (-2 * k) ∪ negTwoTile (j + 1) (-2 * k + 1))) = 0 :=
    measure_mono_null hsub ((Set.toFinite bdry).measure_zero volume)
  exact ⟨measure_mono_null Set.subset_union_left hsymm,
    measure_mono_null Set.subset_union_right hsymm⟩

/-- The dilation-$-2$ Haar scaling function
$\varphi = \mathbf{1}_{[-2/3, 1/3)} \in L^2(\mathbb{R})$. -/
noncomputable def negTwoScalingFun : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_negTwoScalingInterval
    (by rw [volume_negTwoScalingInterval]; exact ENNReal.one_ne_top) (1 : ℝ)

/-- Unfolding lemma for `negTwoScalingFun`. -/
theorem negTwoScalingFun_def :
    negTwoScalingFun = indicatorConstLp 2 measurableSet_negTwoScalingInterval
      (by rw [volume_negTwoScalingInterval]; exact ENNReal.one_ne_top) (1 : ℝ) := by
  rw [negTwoScalingFun]

/-- The `L²` indicator of the `(j, k)` radix-$-2$ tile `negTwoTile j k`. -/
noncomputable def negTwoTileL2 (j k : ℤ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_negTwoTile j k) (volume_negTwoTile_ne_top j k) (1 : ℝ)

/-- Unfolding lemma for `negTwoTileL2`. -/
theorem negTwoTileL2_def (j k : ℤ) :
    negTwoTileL2 j k =
      indicatorConstLp 2 (measurableSet_negTwoTile j k) (volume_negTwoTile_ne_top j k) (1 : ℝ) := by
  rw [negTwoTileL2]

/-- Almost-everywhere evaluation of `negTwoTileL2 j k`. -/
theorem coeFn_negTwoTileL2 (j k : ℤ) :
    (negTwoTileL2 j k : ℝ → ℝ) =ᵐ[volume] (negTwoTile j k).indicator (fun _ ↦ (1 : ℝ)) := by
  rw [negTwoTileL2_def]
  exact indicatorConstLp_coeFn

/-- At scale `0` and shift `0`, `negTwoTileL2 0 0` equals `negTwoScalingFun`. -/
@[simp, grind =]
theorem negTwoTileL2_zero_zero : negTwoTileL2 0 0 = negTwoScalingFun := by
  rw [Lp.ext_iff]
  have h2 : (negTwoScalingFun : ℝ → ℝ) =ᵐ[volume]
      negTwoScalingInterval.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [negTwoScalingFun_def]; exact indicatorConstLp_coeFn
  filter_upwards [coeFn_negTwoTileL2 0 0, h2] with x hx1 hx2
  rw [hx1, hx2, negTwoTile_zero_zero]

/-- Action of `Lp.dilateReal (-2)` on tile indicators:
`dilateReal (-2) (negTwoTileL2 j k) = negTwoTileL2 (j + 1) k`. -/
@[simp, grind =]
theorem dilateReal_negTwoTileL2 (j k : ℤ) :
    Lp.dilateReal (-2) (by norm_num) (negTwoTileL2 j k) = negTwoTileL2 (j + 1) k := by
  rw [Lp.ext_iff]
  have h2 := (quasiMeasurePreserving_mul_left_volume (by norm_num : (-2 : ℝ) ≠ 0)).ae_eq_comp
    (coeFn_negTwoTileL2 j k)
  filter_upwards [Lp.coeFn_dilateReal (-2) (by norm_num) (negTwoTileL2 j k), h2,
    coeFn_negTwoTileL2 (j + 1) k] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, ← preimage_negTwo_negTwoTile]
  by_cases hmem : (-2 : ℝ) * x ∈ negTwoTile j k
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt Set.mem_preimage.mp hmem)]

/-- **Two-scale refinement identity** in `L²(ℝ)`:
`negTwoTileL2 j k = negTwoTileL2 (j + 1) (-2 * k) + negTwoTileL2 (j + 1) (-2 * k + 1)`.
At `j = 0, k = 0`, this is $\varphi(x) = \varphi(-2x) + \varphi(-2x - 1)$ almost everywhere. -/
theorem negTwoTileL2_refinement (j k : ℤ) :
    negTwoTileL2 j k =
      negTwoTileL2 (j + 1) (-2 * k) + negTwoTileL2 (j + 1) (-2 * k + 1) := by
  rw [Lp.ext_iff]
  have hdisj : Disjoint (negTwoTile (j + 1) (-2 * k)) (negTwoTile (j + 1) (-2 * k + 1)) :=
    disjoint_negTwoTile (j + 1) (by omega)
  filter_upwards [coeFn_negTwoTileL2 j k, coeFn_negTwoTileL2 (j + 1) (-2 * k),
    coeFn_negTwoTileL2 (j + 1) (-2 * k + 1), negTwoTile_ae_eq_union j k,
    Lp.coeFn_add (negTwoTileL2 (j + 1) (-2 * k)) (negTwoTileL2 (j + 1) (-2 * k + 1))]
    with x hx1 hx2 hx3 hxset hxadd
  simp only [Pi.add_apply] at hxadd
  rw [hx1, hxadd, hx2, hx3, ← congrFun (Set.indicator_union_of_disjoint hdisj (fun _ ↦ (1 : ℝ))) x]
  by_cases hmem : x ∈ negTwoTile j k
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hxset.mp hmem)]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hxset.mpr hmem)]

end NegTwoTiling

section NegTwoMRA

/-- The scale-`j` approximation subspace `V_j` of the dilation-`-2` Haar MRA:
the closed linear span in `L²(ℝ)` of `{negTwoTileL2 j k : k ∈ ℤ}`. -/
noncomputable def negTwoMRA (j : ℤ) : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℝ (Set.range (negTwoTileL2 j))).topologicalClosure

/-- Unfolding lemma for `negTwoMRA`. -/
theorem negTwoMRA_def (j : ℤ) :
    negTwoMRA j = (Submodule.span ℝ (Set.range (negTwoTileL2 j))).topologicalClosure := by
  rw [negTwoMRA]

/-- Axiom 1: each `negTwoMRA j` is closed in `L²(ℝ)`. -/
theorem isClosed_negTwoMRA (j : ℤ) :
    IsClosed (negTwoMRA j : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rw [negTwoMRA_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Axiom 2: `negTwoMRA j ≤ negTwoMRA (j + 1)` for every `j : ℤ`. -/
theorem negTwoMRA_mono (j : ℤ) : negTwoMRA j ≤ negTwoMRA (j + 1) := by
  rw [negTwoMRA_def, negTwoMRA_def]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  rw [SetLike.mem_coe, negTwoTileL2_refinement j k]
  exact Submodule.add_mem _
    (Submodule.subset_span ⟨-2 * k, rfl⟩) (Submodule.subset_span ⟨-2 * k + 1, rfl⟩)

private theorem clm_maps_negTwoMRA {T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ)} {j₁ j₂ : ℤ}
    (hgen : ∀ k : ℤ, T (negTwoTileL2 j₁ k) = negTwoTileL2 j₂ k)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ∈ negTwoMRA j₁) :
    T f ∈ negTwoMRA j₂ := by
  rw [negTwoMRA_def] at hf ⊢
  have hspan : ∀ g ∈ Submodule.span ℝ (Set.range (negTwoTileL2 j₁)),
      T g ∈ Submodule.span ℝ (Set.range (negTwoTileL2 j₂)) := by
    intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k, (hgen k).symm⟩
  have hsub := image_closure_subset_closure_image T.continuous
    (s := (Submodule.span ℝ (Set.range (negTwoTileL2 j₁)) : Set (Lp ℝ 2 (volume : Measure ℝ))))
  refine closure_mono ?_ (hsub ⟨f, hf, rfl⟩)
  rintro _ ⟨g, hg, rfl⟩
  exact hspan g hg

/-- Axiom 5: dilation covariance `f ∈ negTwoMRA j ↔ dilateReal (-2) f ∈ negTwoMRA (j + 1)`. -/
theorem mem_negTwoMRA_iff_dilate (j : ℤ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    f ∈ negTwoMRA j ↔ Lp.dilateReal (-2) (by norm_num) f ∈ negTwoMRA (j + 1) := by
  constructor
  · exact clm_maps_negTwoMRA (dilateReal_negTwoTileL2 j)
  · intro hf
    rw [← Lp.dilateReal_inv_comp (-2) (by norm_num) f]
    refine clm_maps_negTwoMRA (fun k ↦ ?_) hf
    rw [← dilateReal_negTwoTileL2 j k]
    exact Lp.dilateReal_inv_comp (-2) (by norm_num) (negTwoTileL2 j k)

private theorem exists_const_ae_on_negTwoTile_zero (j : ℤ)
    {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hg : g ∈ Submodule.span ℝ (Set.range (negTwoTileL2 j))) :
    ∃ c : ℝ, (g : ℝ → ℝ) =ᵐ[volume.restrict (negTwoTile j 0)] fun _ ↦ c := by
  refine Submodule.span_induction ?_ ⟨0, ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 volume)⟩ ?_ ?_ hg
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      refine ⟨1, ?_⟩
      filter_upwards [ae_restrict_of_ae (coeFn_negTwoTileL2 j 0),
        ae_restrict_mem (measurableSet_negTwoTile j 0)] with x hx hmem
      rw [hx, Set.indicator_of_mem hmem]
    · refine ⟨0, ?_⟩
      have hdisj := disjoint_negTwoTile j hk
      filter_upwards [ae_restrict_of_ae (coeFn_negTwoTileL2 j k),
        ae_restrict_mem (measurableSet_negTwoTile j 0)] with x hx hmem
      rw [hx, Set.indicator_of_notMem fun hxk ↦ Set.disjoint_left.mp hdisj hxk hmem]
  · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    refine ⟨cx + cy, ?_⟩
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add x y), hcx, hcy] with t ht hx hy
    simp only [Pi.add_apply] at ht; rw [ht, hx, hy]
  · rintro r x _ ⟨cx, hcx⟩
    refine ⟨r * cx, ?_⟩
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul r x), hcx] with t ht hx
    simp only [Pi.smul_apply, smul_eq_mul] at ht; rw [ht, hx]

private theorem Icc_subset_negTwoTile_zero {R : ℝ} {j : ℤ}
    (hj : (2 : ℝ) ^ j * R < 1 / 3) :
    Set.Icc (-R) R ⊆ negTwoTile j 0 := by
  intro x hx
  rw [mem_negTwoTile_iff, negTwoScalingInterval_def, Set.mem_Ico]
  have habs : |(-2 : ℝ) ^ j * x| < 1 / 3 := by
    rw [abs_mul, abs_zpow, abs_neg, abs_of_pos zero_lt_two]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity)) hj
  have hlt := abs_lt.mp habs
  simp only [Int.cast_zero, sub_zero]
  constructor <;> linarith

private theorem eLpNorm_restrict_Icc_le_of_mem_span {R : ℝ} (hR : 0 < R) {j : ℤ}
    (hj : (2 : ℝ) ^ j * R < 1 / 3) {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hg : g ∈ Submodule.span ℝ (Set.range (negTwoTileL2 j))) :
    eLpNorm (g : ℝ → ℝ) 2 (volume.restrict (Set.Icc (-R) R)) ≤
      ENNReal.ofReal (Real.sqrt (2 * R * (2 : ℝ) ^ j)) * ENNReal.ofReal ‖g‖ := by
  obtain ⟨c, hc⟩ := exists_const_ae_on_negTwoTile_zero j hg
  have hc_Icc := ae_restrict_of_ae_restrict_of_subset (Icc_subset_negTwoTile_zero hj) hc
  have hleft : eLpNorm (g : ℝ → ℝ) 2 (volume.restrict (Set.Icc (-R) R)) =
      ENNReal.ofReal (|c| * Real.sqrt (2 * R)) := by
    rw [eLpNorm_congr_ae hc_Icc, eLpNorm_const' c (by norm_num) (by norm_num),
      Measure.restrict_apply_univ, Real.volume_Icc, show R - -R = 2 * R by ring,
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity)]
    · rw [Real.eNorm_eq_ofReal_abs]
    · positivity
  have htile : ENNReal.ofReal (|c| * Real.sqrt ((2 : ℝ) ^ (-j))) ≤ ENNReal.ofReal ‖g‖ := by
    have htile_eq : eLpNorm (g : ℝ → ℝ) 2 (volume.restrict (negTwoTile j 0)) =
        ENNReal.ofReal (|c| * Real.sqrt ((2 : ℝ) ^ (-j))) := by
      rw [eLpNorm_congr_ae hc, eLpNorm_const' c (by norm_num) (by norm_num),
        Measure.restrict_apply_univ, volume_negTwoTile, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_rpow_of_nonneg (by positivity)]
      · rw [Real.eNorm_eq_ofReal_abs]
      · positivity
    rw [← htile_eq, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h1 : Real.sqrt (2 * R * (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (-j)) = Real.sqrt (2 * R) := by
    rw [← Real.sqrt_mul (by positivity), mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, mul_one]
  have hprod : |c| * Real.sqrt (2 * R) =
      Real.sqrt (2 * R * (2 : ℝ) ^ j) * (|c| * Real.sqrt ((2 : ℝ) ^ (-j))) := by
    rw [← mul_left_comm, h1]
  rw [hleft, hprod, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  gcongr

/-- Axiom 4: the intersection of all subspaces `negTwoMRA j` is `{0}`. -/
theorem iInter_negTwoMRA_eq_singleton_zero :
    (⋂ j : ℤ, (negTwoMRA j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = {0} := by
  ext f
  simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · intro hf
    have hzero_Icc : ∀ n : ℕ,
        eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ))) = 0 := by
      intro n
      let R : ℝ := (n + 1 : ℝ)
      have hR : 0 < R := by positivity
      have hle_j : ∀ j : ℤ, (2 : ℝ) ^ j * R < 1 / 3 →
          eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (Set.Icc (-R) R)) ≤
            ENNReal.ofReal (Real.sqrt (2 * R * (2 : ℝ) ^ j) * ‖f‖) := by
        intro j hj
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rcases eq_or_ne ε ∞ with rfl | hε_top
        · simp
        let C : ℝ := Real.sqrt (2 * R * (2 : ℝ) ^ j)
        let δ : ℝ := ε.toReal / (2 * (1 + C))
        have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hε_top) (by positivity)
        have hfj : f ∈ closure (Submodule.span ℝ (Set.range (negTwoTileL2 j)) :
            Set (Lp ℝ 2 (volume : Measure ℝ))) := by
          rw [← Submodule.topologicalClosure_coe, ← negTwoMRA_def]
          exact hf j
        obtain ⟨g, hg_span, hdist⟩ := Metric.mem_closure_iff.mp hfj δ hδ
        have hnorm_sub : ‖f - g‖ < δ := by simpa [dist_eq_norm] using hdist
        have htri : eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (Set.Icc (-R) R)) ≤
            eLpNorm ((f - g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) 2
              (volume.restrict (Set.Icc (-R) R)) +
            eLpNorm (g : ℝ → ℝ) 2 (volume.restrict (Set.Icc (-R) R)) := by
          have hae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-R) R)]
              ((f - g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) + (g : ℝ → ℝ) := by
            filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f g)] with x hx
            simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢; linarith
          rw [eLpNorm_congr_ae hae]
          exact eLpNorm_add_le one_le_two
        have h1 : eLpNorm ((f - g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) 2
            (volume.restrict (Set.Icc (-R) R)) ≤ ENNReal.ofReal ‖f - g‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
        have hng : ‖g‖ ≤ ‖f‖ + δ := by
          have hsub : ‖g‖ - ‖f‖ ≤ ‖g - f‖ := norm_sub_norm_le g f
          rw [norm_sub_rev] at hsub
          linarith
        have hleδ : (1 + C) * δ ≤ ε.toReal := by
          have hpos : 0 < 1 + C := by positivity
          have hcalc : (1 + C) * (ε.toReal / (2 * (1 + C))) = ε.toReal / 2 := by
            field_simp [hpos.ne']
          change (1 + C) * (ε.toReal / (2 * (1 + C))) ≤ ε.toReal
          rw [hcalc]; linarith [ENNReal.toReal_nonneg (a := ε)]
        calc eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (Set.Icc (-R) R))
            ≤ ENNReal.ofReal ‖f - g‖ + ENNReal.ofReal C * ENNReal.ofReal ‖g‖ :=
              htri.trans (add_le_add h1 (eLpNorm_restrict_Icc_le_of_mem_span hR hj hg_span))
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal C * ENNReal.ofReal (‖f‖ + δ) := by gcongr
          _ = ENNReal.ofReal (C * ‖f‖ + (1 + C) * δ) := by
              rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
                ← ENNReal.ofReal_add hδ.le (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal (C * ‖f‖) + ENNReal.ofReal ((1 + C) * δ) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          _ ≤ ENNReal.ofReal (C * ‖f‖) + ε := by
              gcongr
              exact (ENNReal.ofReal_le_ofReal hleδ).trans_eq (ENNReal.ofReal_toReal hε_top)
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
      rw [zero_add]
      rcases eq_or_ne ε ∞ with rfl | hε_top
      · exact le_top
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨m, hm⟩ := exists_nat_gt (max (3 * R + 1) (2 * R * ‖f‖ ^ 2 / ε.toReal ^ 2 + 1))
      have h2m : max (3 * R + 1) (2 * R * ‖f‖ ^ 2 / ε.toReal ^ 2 + 1) < (2 : ℝ) ^ m :=
        lt_trans hm (by exact_mod_cast Nat.lt_two_pow_self)
      have hmax1 := le_max_left (3 * R + 1) (2 * R * ‖f‖ ^ 2 / ε.toReal ^ 2 + 1)
      have h1 : 3 * R < (2 : ℝ) ^ m := lt_of_le_of_lt (by linarith) h2m
      have hj : (2 : ℝ) ^ (-(m : ℤ)) * R < 1 / 3 := by
        rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      refine (hle_j (-(m : ℤ)) hj).trans ?_
      have hmax2 := le_max_right (3 * R + 1) (2 * R * ‖f‖ ^ 2 / ε.toReal ^ 2 + 1)
      have h2 : 2 * R * ‖f‖ ^ 2 / ε.toReal ^ 2 < (2 : ℝ) ^ m := lt_of_le_of_lt (by linarith) h2m
      have hsq : Real.sqrt (2 * R * (2 : ℝ) ^ (-(m : ℤ))) * ‖f‖ ≤ ε.toReal := by
        rw [← Real.sqrt_sq hε_pos.le, ← Real.sqrt_sq (norm_nonneg f),
          ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        rw [zpow_neg, zpow_natCast,
          show 2 * R * ((2 : ℝ) ^ m)⁻¹ * ‖f‖ ^ 2 = (2 * R * ‖f‖ ^ 2) / (2 : ℝ) ^ m by ring,
          div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε.toReal ^ 2)).mp h2
        linarith
      exact (ENNReal.ofReal_le_ofReal hsq).trans_eq (ENNReal.ofReal_toReal hε_top)
    have hae_n : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) → f x = 0 :=
      fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp
        ((eLpNorm_eq_zero_iff (by norm_num)).mp (hzero_Icc n))
    rw [Lp.ext_iff]
    have hf0 : (f : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
      filter_upwards [ae_all_iff.mpr hae_n] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have habs := abs_lt.mp hn
      exact hx n ⟨by linarith, by linarith⟩
    exact hf0.trans (Lp.coeFn_zero ℝ 2 volume).symm
  · rintro rfl j
    exact Submodule.zero_mem _

/-- Axiom 3: `⋃ j : ℤ, negTwoMRA j` is dense in `L²(ℝ)`. -/
theorem closure_iUnion_negTwoMRA_eq_univ :
    closure (⋃ j : ℤ, (negTwoMRA j : Set (Lp ℝ 2 (volume : Measure ℝ)))) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun f ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨g, hgsupp, hfg_norm, hgcont, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨R₀, hR₀⟩ := hgsupp.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : ∀ x : ℝ, R < |x| → g x = 0 := by
    intro x hx; by_contra hgx
    have hball := hR₀ (subset_tsupport g hgx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    linarith [le_max_left R₀ 1]
  let η : ℝ := (ε / 4) / Real.sqrt (2 * (R + 1))
  have hη_pos : 0 < η := div_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (hgsupp.uniformContinuous_of_continuous hgcont) η hη_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / δ) 1)
  have h2m_gt : max (1 / δ) 1 < (2 : ℝ) ^ m :=
    lt_trans hm (by exact_mod_cast Nat.lt_two_pow_self)
  have h2m_inv_lt_δ : ((2 : ℝ) ^ m)⁻¹ < δ := by
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt (le_max_left _ _) h2m_gt)
    linarith
  have h2m_inv_lt_one : ((2 : ℝ) ^ m)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (lt_of_le_of_lt (le_max_right _ _) h2m_gt)
  let j : ℤ := (m : ℤ)
  have hpow_ne : (-2 : ℝ) ^ j ≠ 0 := zpow_ne_zero j (by norm_num)
  have habs_pow : |(-2 : ℝ) ^ j| = (2 : ℝ) ^ m := by simp [j]
  let sample : ℤ → ℝ := fun k ↦ (k : ℝ) / (-2 : ℝ) ^ j
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ m * (R + 1) + 2)
  let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let h : Lp ℝ 2 (volume : Measure ℝ) := ∑ k ∈ F, g (sample k) • negTwoTileL2 j k
  have hh_mem : h ∈ ⋃ j' : ℤ, (negTwoMRA j' : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [SetLike.mem_coe, negTwoMRA_def]
    exact Submodule.le_topologicalClosure _
      (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hh_ae : (h : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ F, g (sample k) * (negTwoTile j k).indicator (fun _ ↦ (1 : ℝ)) x := by
    change ((∑ k ∈ F, g (sample k) • negTwoTileL2 j k : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ)
      =ᵐ[volume] _
    induction F using Finset.induction_on with
    | empty =>
      exact (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).mono fun x hx ↦ by
        rw [Finset.sum_empty]; exact hx
    | insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (g (sample a) • negTwoTileL2 j a)
          (∑ k ∈ s, g (sample k) • negTwoTileL2 j k),
        Lp.coeFn_smul (g (sample a)) (negTwoTileL2 j a),
        coeFn_negTwoTileL2 j a, ih] with x hxadd hxsmul hxtile hxih
      simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxadd hxsmul ⊢
      rw [hxadd, hxsmul, hxtile, hxih]
  have hpointwise : ∀ᵐ x ∂volume,
      ‖g x - h x‖ ≤ (Set.Icc (-(R + 1)) (R + 1)).indicator (fun _ ↦ η) x := by
    filter_upwards [hh_ae] with x hxh
    let k₀ : ℤ := ⌊(-2 : ℝ) ^ j * x + 2 / 3⌋
    have hx_tile : x ∈ negTwoTile j k₀ := by
      rw [mem_negTwoTile_iff, negTwoScalingInterval_def, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le ((-2 : ℝ) ^ j * x + 2 / 3)],
        by linarith [Int.lt_floor_add_one ((-2 : ℝ) ^ j * x + 2 / 3)]⟩
    have hdist_sample : |x - sample k₀| < ((2 : ℝ) ^ m)⁻¹ := by
      have hmem := (mem_negTwoTile_iff j k₀ x).mp hx_tile
      rw [negTwoScalingInterval_def, Set.mem_Ico] at hmem
      have hdiff : |(-2 : ℝ) ^ j * (x - sample k₀)| < 1 := by
        rw [show (-2 : ℝ) ^ j * (x - sample k₀) = (-2 : ℝ) ^ j * x - (k₀ : ℝ) by
          dsimp only [sample]; rw [mul_sub, mul_div_cancel₀ _ hpow_ne], abs_lt]
        exact ⟨by linarith, by linarith⟩
      rw [abs_mul, habs_pow] at hdiff
      rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
      linarith
    have hsum_eval : ∑ k ∈ F, g (sample k) * (negTwoTile j k).indicator (fun _ ↦ (1 : ℝ)) x =
        if k₀ ∈ F then g (sample k₀) else 0 := by
      split_ifs with hkF
      · rw [Finset.sum_eq_single k₀]
        · rw [Set.indicator_of_mem hx_tile, mul_one]
        · intro k _ hk_ne
          rw [Set.indicator_of_notMem fun hxk ↦
            Set.disjoint_left.mp (disjoint_negTwoTile j hk_ne) hxk hx_tile, mul_zero]
        · exact fun hnot ↦ absurd hkF hnot
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_ne : k ≠ k₀ := fun heq ↦ hkF (heq ▸ hk)
        rw [Set.indicator_of_notMem fun hxk ↦
          Set.disjoint_left.mp (disjoint_negTwoTile j hk_ne) hxk hx_tile, mul_zero]
    rw [hxh, hsum_eval]
    by_cases hxR : x ∈ Set.Icc (-(R + 1)) (R + 1)
    · have hk₀_mem : k₀ ∈ F := by
        rw [Finset.mem_Icc]
        have hmem := (mem_negTwoTile_iff j k₀ x).mp hx_tile
        rw [negTwoScalingInterval_def, Set.mem_Ico] at hmem
        have h1 : |(-2 : ℝ) ^ j * x| ≤ (2 : ℝ) ^ m * (R + 1) := by
          rw [abs_mul, habs_pow]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hxR) (by positivity)
        have h1' := abs_le.mp h1
        have hlt1 : -(N : ℝ) < (k₀ : ℝ) := by linarith [h1'.1, hmem.2]
        have hlt2 : (k₀ : ℝ) < (N : ℝ) := by linarith [h1'.2, hmem.1]
        exact ⟨by exact_mod_cast hlt1.le, by exact_mod_cast hlt2.le⟩
      simp only [hk₀_mem, ↓reduceIte, Set.indicator_of_mem hxR, Real.norm_eq_abs]
      have hclose := hδ (by rw [Real.dist_eq]; exact lt_trans hdist_sample h2m_inv_lt_δ)
      rw [Real.dist_eq] at hclose
      exact hclose.le
    · rw [Set.indicator_of_notMem hxR]
      have hxabs : R + 1 < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxR
        rcases hxR with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hgx : g x = 0 := hsupp x (by linarith)
      have hgs : g (sample k₀) = 0 := hsupp (sample k₀)
        (by linarith [abs_sub_abs_le_abs_sub x (sample k₀)])
      rw [hgx, hgs]; split_ifs <;> simp
  have hgh_eLpNorm : eLpNorm ((g - (h : ℝ → ℝ)) : ℝ → ℝ) 2 volume ≤ ENNReal.ofReal (ε / 4) := by
    have hind : eLpNorm ((Set.Icc (-(R + 1)) (R + 1)).indicator (fun _ ↦ η)) 2 volume =
        ENNReal.ofReal (ε / 4) := by
      rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by norm_num) (by norm_num),
        Real.volume_Icc, ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, abs_of_pos hη_pos,
        show R + 1 - -(R + 1) = 2 * (R + 1) by ring,
        ENNReal.ofReal_rpow_of_nonneg (by positivity), ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul hη_pos.le]
      · congr 1; dsimp only [η]
        exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
      · norm_num
    have hpt : ∀ᵐ x ∂volume, ‖(g - (h : ℝ → ℝ)) x‖ ≤
        ‖(Set.Icc (-(R + 1)) (R + 1)).indicator (fun _ ↦ η) x‖ :=
      hpointwise.mono fun x hx ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact hx.trans (le_abs_self _)
    exact (eLpNorm_mono_ae (hgcont.aestronglyMeasurable.sub (Lp.aestronglyMeasurable h))
      hpt).trans_eq hind
  refine ⟨h, hh_mem, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hfh_ae : ((f - h : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      ((f : ℝ → ℝ) - g) + (g - (h : ℝ → ℝ)) := by
    filter_upwards [Lp.coeFn_sub f h] with x hx
    simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢; linarith
  have hfh_le : eLpNorm ((f - h : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) 2 volume ≤
      ENNReal.ofReal (ε / 2 + ε / 4) := by
    rw [eLpNorm_congr_ae hfh_ae, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hfg_norm hgh_eLpNorm)
  linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) hfh_le]

/-- Axiom 6: the integer translates `x ↦ φ (x - k)` of `negTwoScalingFun` form a Hilbert basis of
`negTwoMRA 0`. -/
theorem exists_hilbertBasis_negTwoMRA_zero :
    ∃ b : HilbertBasis ℤ ℝ (negTwoMRA 0), ∀ k : ℤ,
      ((b k : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦ negTwoScalingFun (x - (k : ℝ)) := by
  have : CompleteSpace (negTwoMRA 0) := (isClosed_negTwoMRA 0).completeSpace_coe
  let v : ℤ → negTwoMRA 0 := fun k ↦
    ⟨negTwoTileL2 0 k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    change ⟪negTwoTileL2 0 k₁, negTwoTileL2 0 k₂⟫_ℝ = if k₁ = k₂ then 1 else 0
    rw [negTwoTileL2_def, negTwoTileL2_def,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (measurableSet_negTwoTile 0 k₁) (measurableSet_negTwoTile 0 k₂)
        (volume_negTwoTile_ne_top 0 k₁) (volume_negTwoTile_ne_top 0 k₂)]
    split_ifs with h
    · subst h; rw [Set.inter_self, measureReal_def, volume_negTwoTile]; simp
    · rw [(disjoint_negTwoTile 0 h).inter_eq, measureReal_empty]
  have hcomplete : (Submodule.span ℝ (Set.range v)).orthogonal = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨f, hf⟩ hforth
    apply Subtype.ext
    have hinner_span : ∀ g ∈ Submodule.span ℝ (Set.range (negTwoTileL2 0)), ⟪g, f⟫_ℝ = 0 := by
      intro g hg
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hg
      rintro _ ⟨k, rfl⟩
      exact hforth (v k) (Submodule.subset_span ⟨k, rfl⟩)
    have hclosed : IsClosed {x : Lp ℝ 2 (volume : Measure ℝ) | ⟪x, f⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    rw [negTwoMRA_def] at hf
    exact inner_self_eq_zero.mp (hclosed.closure_subset_iff.mpr hinner_span hf)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot horth hcomplete, fun k ↦ ?_⟩
  have hbk : (HilbertBasis.mkOfOrthogonalEqBot horth hcomplete k : Lp ℝ 2 (volume : Measure ℝ)) =
      negTwoTileL2 0 k :=
    congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth hcomplete) k)
  rw [hbk]
  have h2 : (negTwoScalingFun : ℝ → ℝ) =ᵐ[volume]
      negTwoScalingInterval.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [negTwoScalingFun_def]; exact indicatorConstLp_coeFn
  have h2_shift := (measurePreserving_sub_right volume (k : ℝ)).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [coeFn_negTwoTileL2 0 k, h2_shift] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2]
  have hiff : x ∈ negTwoTile 0 k ↔ x - (k : ℝ) ∈ negTwoScalingInterval := by simp
  by_cases hmem : x ∈ negTwoTile 0 k
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]

/-- The family `(negTwoMRA j)_{j : ℤ}` with scaling function
$\varphi = \mathbf{1}_{[-2/3, 1/3)} \in L^2(\mathbb{R})$ is a multiresolution analysis of
$L^2(\mathbb{R})$ with dilation factor $a = -2$. -/
theorem isMultiresolutionAnalysis_negTwoMRA :
    IsMultiresolutionAnalysis (-2) (by norm_num) negTwoMRA negTwoScalingFun :=
  ⟨isClosed_negTwoMRA,
   negTwoMRA_mono,
   closure_iUnion_negTwoMRA_eq_univ,
   iInter_negTwoMRA_eq_singleton_zero,
   mem_negTwoMRA_iff_dilate,
   exists_hilbertBasis_negTwoMRA_zero⟩

/-- The indicator function $\varphi = \mathbf{1}_{[-2/3, 1/3)} \in L^2(\mathbb{R})$ generates a
multiresolution analysis of $L^2(\mathbb{R})$ with dilation factor $-2$. -/
theorem exists_isMultiresolutionAnalysis_negTwoScalingFun :
    ∃ V : ℤ → Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)),
      IsMultiresolutionAnalysis (-2) (by norm_num) V negTwoScalingFun :=
  ⟨negTwoMRA, isMultiresolutionAnalysis_negTwoMRA⟩

end NegTwoMRA

end MeasureTheory
