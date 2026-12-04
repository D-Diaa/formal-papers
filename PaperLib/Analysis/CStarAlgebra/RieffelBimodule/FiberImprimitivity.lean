/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.SmoothLaws
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Rieffel–Li Heisenberg Bimodules: Fiber Imprimitivity Bimodule and $K_0$-Trace

Part 6 of the Rieffel–Li Heisenberg bimodule construction on
$\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, \mathbb{C})$:
1. Hilbert-space realization (`L2Space`, `toL2`, `rightWeylUnitary`, `leftWeylUnitary`) and
   contractive $*$-representations of $C^*_r(\mathbb{Z}^n, \omega_\gamma)$ and
   $C^*_r(\mathbb{Z}^n, \omega_{\gamma'})$.
2. Positivity and boundedness (`rightSmoothInner_self_nonneg`, `leftSmoothInner_self_nonneg`,
   `rightSmoothInner_leftSmoothAct_le`, `leftSmoothInner_rightSmoothAct_le`).
3. Fullness (`full_right_fiber`, `full_left_fiber`) via torus gauge-averaging on `UnitAddTorus`.
4. Fiber pre-imprimitivity bimodule, completion, and Rieffel's $K_0$-trace formula
   (`fiberPreImprimitivity`, `fiberK0Class`, `k0TraceHom_fiberK0Class`,
   `k0TraceHom_fiberK0Class_pfaffian`): $\mathrm{Tr}_{A_\gamma}([\mathcal{E}]_0) = |\det T_{11}|$.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite UnitAddTorus
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Real SchwartzMap Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Hilbert-Space Realization `L2Space p q` and Unitary Weyl Representations -/

section L2Realization

/-- Hilbert-space completion $\ell^2(\mathbb{Z}^q, L^2(\mathbb{R}^p, \mathbb{C}))$ of
`Space p q`. -/
abbrev L2Space (p q : ℕ) : Type :=
  lp (fun _ : DiscSpace q ↦ Lp ℂ 2 (volume : Measure (RealSpace p))) 2

lemma summable_norm_sq_slice_toLp {p q : ℕ} (f : Space p q) :
    Summable fun k : DiscSpace q ↦
      ‖(f.slice k).toLp 2 (volume : Measure (RealSpace p))‖ ^ 2 := by
  obtain ⟨Cf, hCf⟩ := f.rapid (2 * q) 0 0
  obtain ⟨Cg0, hCg0⟩ := f.rapid 0 0 0
  obtain ⟨Cgp, hCgp⟩ := f.rapid 0 (p + 1) 0
  set I_p : ℝ := ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹
  set M := (2 : ℝ) ^ (p + 1) * I_p * max 0 Cf * (max 0 Cg0 + max 0 Cgp)
  refine ((summable_inv_one_add_latLen_pow q).mul_left M).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have hnorm_sq : ‖(f.slice k).toLp 2 (volume : Measure (RealSpace p))‖ ^ 2 =
      ∫ x : RealSpace p, ‖(f.slice k) x‖ ^ 2 := by
    have h1 := SchwartzMap.inner_toL2_toL2_eq (f.slice k) (f.slice k)
      (volume : Measure (RealSpace p))
    have hre := congrArg Complex.re h1
    have hnorm : (inner ℂ ((f.slice k).toLp 2 volume) ((f.slice k).toLp 2 volume)).re =
        ‖(f.slice k).toLp 2 (volume : Measure (RealSpace p))‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) ((f.slice k).toLp 2 (volume : Measure (RealSpace p)))
    rw [hnorm] at hre
    rw [hre]
    have hint : Integrable (fun x : RealSpace p ↦ inner ℂ ((f.slice k) x) ((f.slice k) x)) := by
      have hm : (fun x : RealSpace p ↦ inner ℂ ((f.slice k) x) ((f.slice k) x)) =
          mulSchwartz (conjSchwartz (f.slice k)) (f.slice k) := funext fun x ↦ by
        rw [mulSchwartz_apply, conjSchwartz_apply, RCLike.inner_apply, mul_comm]; rfl
      rw [hm]; exact (mulSchwartz _ _).integrable
    have hre_int : (∫ x : RealSpace p, (inner ℂ ((f.slice k) x) ((f.slice k) x)).re) =
        (∫ x : RealSpace p, inner ℂ ((f.slice k) x) ((f.slice k) x)).re :=
      Complex.reCLM.integral_comp_comm hint
    rw [← hre_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      inner_self_eq_norm_sq (𝕜 := ℂ) ((f.slice k) x))
  rw [hnorm_sq]
  have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * q) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  have hle_int : ∫ x : RealSpace p, ‖(f.slice k) x‖ ^ 2 ≤
      SchwartzMap.seminorm ℝ 0 0 (f.slice k) * ∫ x : RealSpace p, ‖(f.slice k) x‖ := by
    rw [← integral_const_mul]
    have hint2 : Integrable (fun x : RealSpace p ↦ ‖(f.slice k) x‖ ^ 2) := by
      have hm : (fun x : RealSpace p ↦ ‖(f.slice k) x‖ ^ 2) =
          fun x ↦ ‖(mulSchwartz (conjSchwartz (f.slice k)) (f.slice k)) x‖ := funext fun x ↦ by
        simp [mulSchwartz_apply, conjSchwartz_apply, sq]
      rw [hm]; exact (mulSchwartz _ _).integrable.norm
    refine integral_mono hint2 ((f.slice k).integrable.norm.const_mul _) fun x ↦ ?_
    rw [sq]
    have hsem : ‖(f.slice k) x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (f.slice k) := by
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 (f.slice k) x
    exact mul_le_mul_of_nonneg_right hsem (norm_nonneg _)
  have h3 := integral_norm_schwartz_le (f.slice k)
  have hf_le : (1 + (latLen k : ℝ)) ^ (2 * q) * SchwartzMap.seminorm ℝ 0 0 (f.slice k) ≤
      max 0 Cf := (hCf k).trans (le_max_right _ _)
  have hg0_le : SchwartzMap.seminorm ℝ 0 0 (f.slice k) ≤ max 0 Cg0 := by
    have := hCg0 k; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
  have hgp_le : SchwartzMap.seminorm ℝ (p + 1) 0 (f.slice k) ≤ max 0 Cgp := by
    have := hCgp k; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
  calc (1 + (latLen k : ℝ)) ^ (2 * q) * ∫ x : RealSpace p, ‖(f.slice k) x‖ ^ 2
      ≤ (1 + (latLen k : ℝ)) ^ (2 * q) *
          (SchwartzMap.seminorm ℝ 0 0 (f.slice k) * ∫ x : RealSpace p, ‖(f.slice k) x‖) :=
        mul_le_mul_of_nonneg_left hle_int hpos.le
    _ = ((1 + (latLen k : ℝ)) ^ (2 * q) * SchwartzMap.seminorm ℝ 0 0 (f.slice k)) *
          ∫ x : RealSpace p, ‖(f.slice k) x‖ := by ring
    _ ≤ max 0 Cf * ((2 : ℝ) ^ (p + 1) * I_p * (max 0 Cg0 + max 0 Cgp)) :=
        mul_le_mul hf_le (h3.trans (mul_le_mul_of_nonneg_left (add_le_add hg0_le hgp_le)
          (by positivity))) (integral_nonneg fun _ ↦ norm_nonneg _) (le_max_left _ _)
    _ = M := by simp only [M]; ring

lemma memℓp_slice_toLp {p q : ℕ} (f : Space p q) :
    Memℓp (fun k : DiscSpace q ↦ (f.slice k).toLp 2 (volume : Measure (RealSpace p))) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa using summable_norm_sq_slice_toLp f

/-- Canonical `ℂ`-linear embedding `Space p q →ₗ[ℂ] L2Space p q`. -/
noncomputable def toL2 {p q : ℕ} : Space p q →ₗ[ℂ] L2Space p q where
  toFun f := ⟨fun k ↦ (f.slice k).toLp 2 (volume : Measure (RealSpace p)), memℓp_slice_toLp f⟩
  map_add' f g := Subtype.ext <| funext fun k ↦
    ContinuousLinearMap.map_add (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (RealSpace p)))
      (f.slice k) (g.slice k)
  map_smul' c f := Subtype.ext <| funext fun k ↦
    ContinuousLinearMap.map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (RealSpace p)))
      c (f.slice k)

@[simp] lemma toL2_apply {p q : ℕ} (f : Space p q) (k : DiscSpace q) :
    toL2 f k = (f.slice k).toLp 2 (volume : Measure (RealSpace p)) := rfl

/-- `toL2` intertwines the Hilbert-space inner product on `L2Space p q` with `l2Inner`. -/
@[simp] theorem inner_toL2 {p q : ℕ} (f g : Space p q) :
    ⟪toL2 f, toL2 g⟫_ℂ = l2Inner f g := by
  rw [lp.inner_eq_tsum, l2Inner_def]
  refine tsum_congr fun k ↦ ?_
  rw [toL2_apply, toL2_apply,
    SchwartzMap.inner_toL2_toL2_eq (f.slice k) (g.slice k) (volume : Measure (RealSpace p))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- `l2Inner f f` equals `(‖toL2 f‖ ^ 2 : ℂ)` and is nonnegative in `ℂ`. -/
theorem l2Inner_self_eq_norm_sq {p q : ℕ} (f : Space p q) :
    l2Inner f f = ((‖toL2 f‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_toL2, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow]

theorem l2Inner_self_nonneg {p q : ℕ} (f : Space p q) :
    (0 : ℂ) ≤ l2Inner f f := by
  rw [l2Inner_self_eq_norm_sq]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩

/-- `toL2` has dense range in `L2Space p q`. -/
theorem denseRange_toL2 {p q : ℕ} : DenseRange (toL2 (p := p) (q := q)) := by
  classical
  let R : Submodule ℂ (L2Space p q) := LinearMap.range (toL2 (p := p) (q := q))
  have hsingle_mem : ∀ (k : DiscSpace q) (φ : 𝓢(RealSpace p, ℂ)),
      lp.single 2 k (φ.toLp 2 (volume : Measure (RealSpace p))) ∈ R.topologicalClosure := by
    intro k φ
    refine Submodule.le_topologicalClosure R ⟨Space.ofSingle k φ, ?_⟩
    refine Subtype.ext (funext fun m ↦ ?_)
    rw [toL2_apply, lp.single_apply, Pi.single_apply]
    by_cases hmk : m = k
    · subst hmk
      have hs : (Space.ofSingle m φ).slice m = φ := by
        change (by classical exact if m = m then φ else (0 : 𝓢(RealSpace p, ℂ))) = φ
        simp
      rw [hs, ite_eq_left rfl]
    · have hs : (Space.ofSingle k φ).slice m = 0 := by
        change ((by classical exact if m = k then φ else 0) : 𝓢(RealSpace p, ℂ)) = 0
        simp [hmk]
      rw [hs, ite_eq_right hmk]
      exact ContinuousLinearMap.map_zero
        (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (RealSpace p)))
  have hLp_mem : ∀ (k : DiscSpace q) (v : Lp ℂ 2 (volume : Measure (RealSpace p))),
      lp.single 2 k v ∈ R.topologicalClosure := by
    intro k v
    have hd := SchwartzMap.denseRange_toLpCLM (E := RealSpace p) (F := ℂ) (p := 2)
      (μ := (volume : Measure (RealSpace p))) (by norm_num)
    have hcont : Continuous (fun w : Lp ℂ 2 (volume : Measure (RealSpace p)) ↦
        (lp.single 2 k w : L2Space p q)) :=
      (lp.singleContinuousLinearMap ℂ
        (fun _ : DiscSpace q ↦ Lp ℂ 2 (volume : Measure (RealSpace p))) 2 k).continuous
    refine hd.induction (fun w ⟨φ, hφ⟩ ↦ ?_)
      (R.isClosed_topologicalClosure.preimage hcont) v
    rw [← hφ]; exact hsingle_mem k φ
  intro x
  have hx : x ∈ R.topologicalClosure :=
    R.isClosed_topologicalClosure.mem_of_tendsto
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
      (Filter.Eventually.of_forall fun s ↦ R.topologicalClosure.sum_mem fun k _ ↦ hLp_mem k (x k))
  exact hx

/-- Any linear operator on `Space p q` preserving `l2Inner` and having an `l2Inner`-preserving
two-sided inverse extends uniquely to a unitary in `unitary (L2Space p q →L[ℂ] L2Space p q)`. -/
noncomputable def liftSpaceUnitary {p q : ℕ}
    (T Tinv : Space p q →ₗ[ℂ] Space p q)
    (hT_norm : ∀ f, ‖toL2 (T f)‖ = ‖toL2 f‖)
    (hTinv_norm : ∀ f, ‖toL2 (Tinv f)‖ = ‖toL2 f‖)
    (hleft : ∀ f, Tinv (T f) = f)
    (hright : ∀ f, T (Tinv f) = f)
    (hadj : ∀ f g, l2Inner (T f) g = l2Inner f (Tinv g)) :
    unitary (L2Space p q →L[ℂ] L2Space p q) := by
  let U : L2Space p q →L[ℂ] L2Space p q := (toL2.comp T).extendOfNorm toL2
  let Uinv : L2Space p q →L[ℂ] L2Space p q := (toL2.comp Tinv).extendOfNorm toL2
  have hU_eq : ∀ f : Space p q, U (toL2 f) = toL2 (T f) := fun f ↦
    LinearMap.extendOfNorm_eq denseRange_toL2 ⟨1, fun x ↦ by simp [hT_norm x]⟩ f
  have hUinv_eq : ∀ f : Space p q, Uinv (toL2 f) = toL2 (Tinv f) := fun f ↦
    LinearMap.extendOfNorm_eq denseRange_toL2 ⟨1, fun x ↦ by simp [hTinv_norm x]⟩ f
  have hU_star : star U = Uinv := by
    rw [ContinuousLinearMap.star_eq_adjoint]; symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    refine denseRange_toL2.induction (fun x₀ ⟨f, hf⟩ ↦ ?_)
      (isClosed_eq (Uinv.continuous.inner continuous_const)
        (continuous_id.inner continuous_const)) x
    refine denseRange_toL2.induction (fun y₀ ⟨g, hg⟩ ↦ ?_)
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner U.continuous)) y
    rw [← hf, ← hg, hUinv_eq, hU_eq, inner_toL2, inner_toL2]
    rw [← star_star (l2Inner (Tinv f) g), star_l2Inner, ← hadj g f, star_l2Inner]
  have h1 : Uinv * U = 1 := ContinuousLinearMap.ext fun x ↦ by
    refine denseRange_toL2.induction (fun x₀ ⟨f, hf⟩ ↦ ?_)
      (isClosed_eq (Uinv * U).continuous continuous_id) x
    rw [← hf, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hU_eq, hUinv_eq, hleft, one_apply_eq_self]
  have h2 : U * Uinv = 1 := ContinuousLinearMap.ext fun x ↦ by
    refine denseRange_toL2.induction (fun x₀ ⟨f, hf⟩ ↦ ?_)
      (isClosed_eq (U * Uinv).continuous continuous_id) x
    rw [← hf, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hUinv_eq, hU_eq, hright, one_apply_eq_self]
  exact ⟨U, by rw [hU_star]; exact h1, by rw [hU_star]; exact h2⟩

/-- `ℂ`-linear map packaging `rightWeyl D l` on `Space p q`. -/
noncomputable def rightWeylLinear {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : Space p q →ₗ[ℂ] Space p q where
  toFun := rightWeyl D l
  map_add' := rightWeyl_add D l
  map_smul' := rightWeyl_smul D l

@[simp] lemma rightWeylLinear_apply {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) (f : Space p q) :
    rightWeylLinear D l f = rightWeyl D l f := rfl

/-- `ℂ`-linear map packaging `leftWeyl D l` on `Space p q`. -/
noncomputable def leftWeylLinear {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : Space p q →ₗ[ℂ] Space p q where
  toFun := leftWeyl D l
  map_add' := leftWeyl_add D l
  map_smul' := leftWeyl_smul D l

@[simp] lemma leftWeylLinear_apply {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) (f : Space p q) :
    leftWeylLinear D l f = leftWeyl D l f := rfl

lemma norm_toL2_rightWeyl {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) (f : Space p q) :
    ‖toL2 (rightWeyl D l f)‖ = ‖toL2 f‖ := by
  have hsq : ((‖toL2 (rightWeyl D l f)‖ ^ 2 : ℝ) : ℂ) = ((‖toL2 f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← l2Inner_self_eq_norm_sq, ← l2Inner_self_eq_norm_sq, l2Inner_rightWeyl_left,
      rightWeyl_neg_comp]
  have hre : ‖toL2 (rightWeyl D l f)‖ ^ 2 = ‖toL2 f‖ ^ 2 := by exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

lemma norm_toL2_leftWeyl {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) (f : Space p q) :
    ‖toL2 (leftWeyl D l f)‖ = ‖toL2 f‖ := by
  have hsq : ((‖toL2 (leftWeyl D l f)‖ ^ 2 : ℝ) : ℂ) = ((‖toL2 f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← l2Inner_self_eq_norm_sq, ← l2Inner_self_eq_norm_sq, l2Inner_leftWeyl_left,
      leftWeyl_neg_comp]
  have hre : ‖toL2 (leftWeyl D l f)‖ ^ 2 = ‖toL2 f‖ ^ 2 := by exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- Unitary extension of `rightWeyl D l` on `L2Space p q`. -/
noncomputable def rightWeylUnitary {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : unitary (L2Space p q →L[ℂ] L2Space p q) :=
  liftSpaceUnitary (rightWeylLinear D l) (rightWeylLinear D (-l))
    (norm_toL2_rightWeyl D l) (norm_toL2_rightWeyl D (-l))
    (rightWeyl_neg_comp D l)
    (fun f ↦ by
      change rightWeyl D l (rightWeyl D (-l) f) = f
      simpa [neg_neg] using rightWeyl_neg_comp D (-l) f)
    (l2Inner_rightWeyl_left D l)

@[simp] lemma rightWeylUnitary_toL2 {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) (f : Space p q) :
    (rightWeylUnitary D l : L2Space p q →L[ℂ] L2Space p q) (toL2 f) =
      toL2 (rightWeyl D l f) :=
  LinearMap.extendOfNorm_eq denseRange_toL2
    ⟨1, fun x ↦ by simp [rightWeylLinear_apply, norm_toL2_rightWeyl D l x]⟩ f

/-- Unitary extension of `leftWeyl D l` on `L2Space p q`. -/
noncomputable def leftWeylUnitary {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : unitary (L2Space p q →L[ℂ] L2Space p q) :=
  liftSpaceUnitary (leftWeylLinear D l) (leftWeylLinear D (-l))
    (norm_toL2_leftWeyl D l) (norm_toL2_leftWeyl D (-l))
    (leftWeyl_neg_comp D l)
    (fun f ↦ by
      change leftWeyl D l (leftWeyl D (-l) f) = f
      simpa [neg_neg] using leftWeyl_neg_comp D (-l) f)
    (l2Inner_leftWeyl_left D l)

@[simp] lemma leftWeylUnitary_toL2 {p q : ℕ} (D : SymplecticFrame p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) (f : Space p q) :
    (leftWeylUnitary D l : L2Space p q →L[ℂ] L2Space p q) (toL2 f) =
      toL2 (leftWeyl D l f) :=
  LinearMap.extendOfNorm_eq denseRange_toL2
    ⟨1, fun x ↦ by simp [leftWeylLinear_apply, norm_toL2_leftWeyl D l x]⟩ f

private lemma clm_eq_of_toL2_eq {p q : ℕ} (S T : L2Space p q →L[ℂ] L2Space p q)
    (h : ∀ f : Space p q, S (toL2 f) = T (toL2 f)) : S = T :=
  ContinuousLinearMap.ext fun x ↦
    denseRange_toL2.induction (fun _ ⟨f, hf⟩ ↦ hf ▸ h f)
      (isClosed_eq S.continuous T.continuous) x

private lemma rightWeylUnitary_comp {p q : ℕ} (D : SymplecticFrame p q)
    (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ) :
    (rightWeylUnitary D l₂ : L2Space p q →L[ℂ] L2Space p q) *
        (rightWeylUnitary D l₁ : L2Space p q →L[ℂ] L2Space p q) =
      ePhase (dotProduct (SymplecticFrame.castLat l₁) (D.γ *ᵥ SymplecticFrame.castLat l₂) / 2) •
        (rightWeylUnitary D (l₁ + l₂) : L2Space p q →L[ℂ] L2Space p q) :=
  clm_eq_of_toL2_eq _ _ fun f ↦ by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, rightWeylUnitary_toL2, rightWeyl_comp, map_smul]

private lemma leftWeylUnitary_comp {p q : ℕ} (D : SymplecticFrame p q)
    (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ) :
    (leftWeylUnitary D l₁ : L2Space p q →L[ℂ] L2Space p q) *
        (leftWeylUnitary D l₂ : L2Space p q →L[ℂ] L2Space p q) =
      ePhase (dotProduct (SymplecticFrame.castLat l₁) (D.γDual *ᵥ SymplecticFrame.castLat l₂) / 2) •
        (leftWeylUnitary D (l₁ + l₂) : L2Space p q →L[ℂ] L2Space p q) :=
  clm_eq_of_toL2_eq _ _ fun f ↦ by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, leftWeylUnitary_toL2, leftWeyl_comp, map_smul]

/-- Unitary in the opposite $C^*$-algebra induced by a unitary `u : unitary A`. -/
def opUnitary {A : Type*} [CStarAlgebra A] (u : unitary A) : unitary Aᵐᵒᵖ :=
  ⟨op (u : A),
    by rw [← op_star, ← op_mul, u.2.2, op_one],
    by rw [← op_star, ← op_mul, u.2.1, op_one]⟩

@[simp] lemma coe_opUnitary {A : Type*} [CStarAlgebra A] (u : unitary A) :
    (opUnitary u : Aᵐᵒᵖ) = op (u : A) := rfl

private lemma isTwistedUnitaryFamily_of_moyal {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {C : Type*} [CStarAlgebra C] (W : (Fin n → ℤ) → unitary C)
    (hW_mul : ∀ k₁ k₂, (W k₁ : C) * (W k₂ : C) = moyalPhase θ k₁ k₂ • (W (k₁ + k₂) : C)) :
    IsTwistedUnitaryFamily θ (fun j : Fin n ↦ W (Multiplicative.toAdd (torusLatticeGen j))) := by
  intro i j
  set k₁ := Multiplicative.toAdd (torusLatticeGen i)
  set k₂ := Multiplicative.toAdd (torusLatticeGen j)
  rw [hW_mul, hW_mul, add_comm k₂, smul_smul]
  congr 1
  have h1 : moyalPhase θ k₁ k₂ = ((torusCocycle θ (torusLatticeGen i)
      (torusLatticeGen j) : Circle) : ℂ) := (coe_torusCocycle_eq_moyalPhase θ _ _).symm
  have h2 : moyalPhase θ k₂ k₁ = ((torusCocycle θ (torusLatticeGen j)
      (torusLatticeGen i) : Circle) : ℂ) := (coe_torusCocycle_eq_moyalPhase θ _ _).symm
  rw [h1, h2]
  have hc := congrArg (fun z : Circle ↦ (z : ℂ)) (torusCocycle_commutator_gen hθ i j)
  rw [Circle.coe_mul, Circle.coe_exp] at hc
  have hinv : (((torusCocycle θ (torusLatticeGen j) (torusLatticeGen i))⁻¹ : Circle) : ℂ) *
      ((torusCocycle θ (torusLatticeGen j) (torusLatticeGen i) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (θ i j : ℂ)) =
      Complex.exp (((2 * Real.pi * θ i j : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  rw [hexp, ← hc, mul_assoc, hinv, mul_one]

/-- Left Weyl generator unitaries form a `γDualFin`-twisted unitary family on `L2Space p q`. -/
lemma isTwistedUnitaryFamily_leftWeylGen {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) :
    IsTwistedUnitaryFamily (D.γDualFin h)
      (fun j : Fin n ↦
        leftWeylUnitary D (ofFinLat h (Multiplicative.toAdd (torusLatticeGen j)))) :=
  isTwistedUnitaryFamily_of_moyal (D.isAlt_γDualFin h)
    (fun k ↦ leftWeylUnitary D (ofFinLat h k)) fun k₁ k₂ ↦ by
      rw [leftWeylUnitary_comp, (moyalPhase_γDualFin h D k₁ k₂).symm, ofFinLat_add]

private lemma opUnitary_rightWeyl_mul {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (k₁ k₂ : Fin n → ℤ) :
    (opUnitary (rightWeylUnitary D (ofFinLat h k₁)) : (L2Space p q →L[ℂ] L2Space p q)ᵐᵒᵖ) *
        (opUnitary (rightWeylUnitary D (ofFinLat h k₂)) : (L2Space p q →L[ℂ] L2Space p q)ᵐᵒᵖ) =
      moyalPhase (D.γFin h) k₁ k₂ •
        (opUnitary (rightWeylUnitary D (ofFinLat h (k₁ + k₂))) :
          (L2Space p q →L[ℂ] L2Space p q)ᵐᵒᵖ) := by
  have h1 := rightWeylUnitary_comp D (ofFinLat h k₁) (ofFinLat h k₂)
  rw [(moyalPhase_γFin h D k₁ k₂).symm, ← ofFinLat_add] at h1
  simpa only [coe_opUnitary, op_mul, op_smul] using congrArg op h1

/-- Right Weyl generator unitaries in the opposite $C^*$-algebra `(B(L2Space p q))ᵐᵒᵖ` form a
`γFin`-twisted unitary family. -/
lemma isTwistedUnitaryFamily_rightWeylGen {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) :
    IsTwistedUnitaryFamily (D.γFin h)
      (fun j : Fin n ↦
        opUnitary (rightWeylUnitary D
          (ofFinLat h (Multiplicative.toAdd (torusLatticeGen j))))) :=
  isTwistedUnitaryFamily_of_moyal (D.isAlt_γFin h)
    (fun k ↦ opUnitary (rightWeylUnitary D (ofFinLat h k))) (opUnitary_rightWeyl_mul h D)

/-- Contractive unital $*$-representation of $B = C^*_r(\mathbb{Z}^n, \omega_{\gamma'})$ on
`L2Space p q` extending `leftWeylUnitary`. -/
noncomputable def leftCStarRep {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γDualFin h)) →⋆ₐ[ℂ]
      (L2Space p q →L[ℂ] L2Space p q) :=
  (twistedGroupCStar_torus_existsUnique_lift (D.isAlt_γDualFin h) _
    (isTwistedUnitaryFamily_leftWeylGen h D)).choose

/-- Contractive unital $*$-homomorphism from $A = C^*_r(\mathbb{Z}^n, \omega_\gamma)$ into
`(L2Space p q →L[ℂ] L2Space p q)ᵐᵒᵖ` extending `rightWeylUnitary`. -/
noncomputable def rightCStarRep {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h)) →⋆ₐ[ℂ]
      (L2Space p q →L[ℂ] L2Space p q)ᵐᵒᵖ :=
  (twistedGroupCStar_torus_existsUnique_lift (D.isAlt_γFin h) _
    (isTwistedUnitaryFamily_rightWeylGen h D)).choose

private lemma starAlgHom_twistedLeftRegular_of_gen {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {C : Type*} [CStarAlgebra C]
    (φ : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ) →⋆ₐ[ℂ] C)
    (W : (Fin n → ℤ) → unitary C)
    (hW_zero : (W 0 : C) = 1)
    (hW_mul : ∀ k₁ k₂, (W k₁ : C) * (W k₂ : C) = moyalPhase θ k₁ k₂ • (W (k₁ + k₂) : C))
    (hgen : ∀ j : Fin n, φ (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : _) =
      (W (Multiplicative.toAdd (torusLatticeGen j)) : C))
    (k : Fin n → ℤ) :
    φ (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) : _) = (W k : C) := by
  have hcollin : ∀ (j : Fin n) (a b : ℤ),
      ((torusCocycle θ (torusLatticeGen j ^ a) (torusLatticeGen j ^ b) : Circle) : ℂ) = 1 := by
    intro j a b
    rw [coe_torusCocycle_eq_moyalPhase, moyalPhase_def]
    have h0 : skewForm θ (Multiplicative.toAdd (torusLatticeGen j ^ a))
        (Multiplicative.toAdd (torusLatticeGen j ^ b)) = 0 := by
      have h1 : (fun i ↦ (Multiplicative.toAdd (torusLatticeGen j ^ a) i : ℝ)) =
          (a : ℝ) • fun i ↦ (Multiplicative.toAdd (torusLatticeGen j) i : ℝ) :=
        funext fun i ↦ by rw [toAdd_zpow]; simp
      have h2 : (fun i ↦ (Multiplicative.toAdd (torusLatticeGen j ^ b) i : ℝ)) =
          (b : ℝ) • fun i ↦ (Multiplicative.toAdd (torusLatticeGen j) i : ℝ) :=
        funext fun i ↦ by rw [toAdd_zpow]; simp
      have hsk := skewForm_eq_of_isAlternating hθ
        (Multiplicative.toAdd (torusLatticeGen j ^ a))
        (Multiplicative.toAdd (torusLatticeGen j ^ b))
      have hdot : dotProduct (fun i ↦ (Multiplicative.toAdd (torusLatticeGen j ^ a) i : ℝ))
          (θ *ᵥ fun i ↦ (Multiplicative.toAdd (torusLatticeGen j ^ b) i : ℝ)) = 0 := by
        rw [h1, h2, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
          dotProduct_mulVec_self_of_isAlternating hθ, smul_zero, smul_zero]
      rw [hsk]
      have hsum_eq : ∑ a_1 : Fin n, ∑ b_1 : Fin n,
          (Multiplicative.toAdd (torusLatticeGen j ^ a) a_1 : ℝ) * θ a_1 b_1 *
            (Multiplicative.toAdd (torusLatticeGen j ^ b) b_1 : ℝ) =
          dotProduct (fun i ↦ (Multiplicative.toAdd (torusLatticeGen j ^ a) i : ℝ))
            (θ *ᵥ fun i ↦ (Multiplicative.toAdd (torusLatticeGen j ^ b) i : ℝ)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq, hdot]
    rw [h0]
    simp
  have hcoc : ∀ g₁ g₂ : Multiplicative (Fin n → ℤ),
      moyalPhase θ (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) =
        ((torusCocycle θ g₁ g₂ : Circle) : ℂ) := fun g₁ g₂ ↦
    (coe_torusCocycle_eq_moyalPhase θ (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂)).symm
  have h1pow : ∀ (j : Fin n) (m : ℤ),
      φ (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j ^ m) : _) =
        (W (Multiplicative.toAdd (torusLatticeGen j ^ m)) : C) := by
    intro j m
    induction m using Int.induction_on with
    | zero => simp [hW_zero]
    | succ a ih =>
      have hmul := twistedLeftRegular_mul (torusCocycle θ) (torusLatticeGen j ^ (a : ℤ))
        (torusLatticeGen j)
      have hph : ((torusCocycle θ (torusLatticeGen j ^ (a : ℤ))
          (torusLatticeGen j) : Circle) : ℂ) = 1 := by
        simpa [zpow_one] using hcollin j a 1
      rw [hph, one_smul, ← zpow_add_one] at hmul
      rw [← hmul, map_mul, ih, hgen j, hW_mul, hcoc, hph, one_smul, zpow_add_one, toAdd_mul]
    | pred a ih =>
      have hinv_gen : φ (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)⁻¹ : _) =
          (W (Multiplicative.toAdd (torusLatticeGen j)⁻¹) : C) := by
        have hst := star_twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)
        have hcc : (((torusCocycle θ (torusLatticeGen j)
            (torusLatticeGen j)⁻¹)⁻¹ : Circle) : ℂ) = 1 := by
          rw [Circle.coe_inv_eq_conj, ← hcoc, toAdd_inv]
          simp [moyalPhase_neg_right_self]
        rw [hcc, one_smul] at hst
        rw [← hst, map_star, hgen j]
        set e := Multiplicative.toAdd (torusLatticeGen j)
        have hprod : (W e : C) * (W (-e) : C) = 1 := by
          rw [hW_mul, moyalPhase_neg_right_self, one_smul, add_neg_cancel, hW_zero]
        have hstar : star (W e : C) = (W (-e) : C) := by
          calc star (W e : C) = star (W e : C) * ((W e : C) * (W (-e) : C)) := by
                rw [hprod, mul_one]
            _ = (star (W e : C) * (W e : C)) * (W (-e) : C) := (mul_assoc ..).symm
            _ = (W (-e) : C) := by rw [(W e).2.1, one_mul]
        rw [hstar, toAdd_inv]
      have hmul := twistedLeftRegular_mul (torusCocycle θ) (torusLatticeGen j ^ (-(a : ℤ)))
        (torusLatticeGen j)⁻¹
      have hph : ((torusCocycle θ (torusLatticeGen j ^ (-(a : ℤ)))
          (torusLatticeGen j)⁻¹ : Circle) : ℂ) = 1 := by
        simpa [zpow_neg_one] using hcollin j (-a) (-1)
      have hgp : torusLatticeGen j ^ (-(a : ℤ)) * (torusLatticeGen j)⁻¹ =
          torusLatticeGen j ^ (-(a : ℤ) - 1) := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      rw [hph, one_smul, hgp] at hmul
      rw [← hmul, map_mul, ih, hinv_gen, hW_mul, hcoc, hph, one_smul, ← hgp, toAdd_mul]
  have hlist : ∀ l : List (Fin n × ℤ),
      φ (twistedLeftRegular (torusCocycle θ)
          ((l.map fun pr ↦ torusLatticeGen pr.1 ^ pr.2).prod) : _) =
        (W (Multiplicative.toAdd ((l.map fun pr ↦ torusLatticeGen pr.1 ^ pr.2).prod)) : C) := by
    intro l
    induction l with
    | nil => simp [hW_zero]
    | cons pr t ih =>
      simp only [List.map_cons, List.prod_cons]
      set g₁ := torusLatticeGen pr.1 ^ pr.2
      set g₂ := (t.map fun q ↦ torusLatticeGen q.1 ^ q.2).prod
      have hmul := congrArg φ (twistedLeftRegular_mul (torusCocycle θ) g₁ g₂)
      rw [map_mul, map_smul, h1pow pr.1 pr.2, ih, hW_mul, hcoc] at hmul
      rw [toAdd_mul]
      exact smul_right_injective _ (Circle.coe_ne_zero _) hmul.symm
  have hprod := hlist (List.ofFn fun j : Fin n ↦ (j, k j))
  rw [List.map_ofFn] at hprod
  simpa [Function.comp_def, list_prod_torusLatticeGen] using hprod

private lemma leftCStarRep_leftRegular {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (k : Fin n → ℤ) :
    leftCStarRep h D (twistedLeftRegular (torusCocycle (D.γDualFin h)) (Multiplicative.ofAdd k) :
        _) =
      (leftWeylUnitary D (ofFinLat h k) : L2Space p q →L[ℂ] L2Space p q) :=
  starAlgHom_twistedLeftRegular_of_gen (D.isAlt_γDualFin h) (leftCStarRep h D)
    (fun m ↦ leftWeylUnitary D (ofFinLat h m))
    (clm_eq_of_toL2_eq _ _ fun f ↦ by simp)
    (fun k₁ k₂ ↦ by rw [leftWeylUnitary_comp, (moyalPhase_γDualFin h D k₁ k₂).symm, ofFinLat_add])
    (twistedGroupCStar_torus_existsUnique_lift (D.isAlt_γDualFin h) _
      (isTwistedUnitaryFamily_leftWeylGen h D)).choose_spec.1 k

private lemma rightCStarRep_leftRegular {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (k : Fin n → ℤ) :
    unop (rightCStarRep h D
      (twistedLeftRegular (torusCocycle (D.γFin h)) (Multiplicative.ofAdd k) : _)) =
      (rightWeylUnitary D (ofFinLat h k) : L2Space p q →L[ℂ] L2Space p q) := by
  have hop := starAlgHom_twistedLeftRegular_of_gen (D.isAlt_γFin h) (rightCStarRep h D)
    (fun m ↦ opUnitary (rightWeylUnitary D (ofFinLat h m)))
    (congrArg op (clm_eq_of_toL2_eq _ _ fun f ↦ by simp))
    (opUnitary_rightWeyl_mul h D)
    (twistedGroupCStar_torus_existsUnique_lift (D.isAlt_γFin h) _
      (isTwistedUnitaryFamily_rightWeylGen h D)).choose_spec.1 k
  rw [coe_opUnitary] at hop
  exact congrArg unop hop

/-- `leftCStarRep` intertwines `leftSmoothAct` with `toL2`. -/
lemma toL2_leftSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    toL2 (leftSmoothAct h D b f) =
      leftCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b) (toL2 f) := by
  suffices h0 : ∀ w : L2Space p q,
      ⟪w, toL2 (leftSmoothAct h D b f) -
        leftCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b) (toL2 f)⟫_ℂ = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp (h0 _))
  intro w
  rw [inner_sub_right, sub_eq_zero]
  refine denseRange_toL2.induction (fun _ ⟨g, hg⟩ ↦ ?_)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) w
  rw [← hg, inner_toL2, l2Inner_leftSmoothAct, smoothToTwistedGroupCStar_apply]
  let L : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γDualFin h)) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ⟪toL2 g, leftCStarRep h D x (toL2 f)⟫_ℂ
      map_add' := fun x y ↦ by rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        rw [map_smul, smul_apply, inner_smul_right]; rfl }
  have hcont : Continuous L :=
    continuous_const.inner <|
      (ContinuousLinearMap.apply ℂ _ (toL2 f)).continuous.comp
        (continuous_starAlgHom (leftCStarRep h D))
  have hsum := ((summable_smoothToTwistedGroupCStar (D.γDualFin h) b).hasSum.map
    L.toAddMonoidHom hcont).tsum_eq
  change _ = L.toAddMonoidHom _
  rw [← hsum]
  refine tsum_congr fun k ↦ ?_
  change b.coeff k * l2Inner g (leftWeyl D (ofFinLat h k) f) =
    ⟪toL2 g, leftCStarRep h D
      (b.coeff k • (twistedLeftRegular (torusCocycle (D.γDualFin h)) (Multiplicative.ofAdd k) : _))
      (toL2 f)⟫_ℂ
  rw [map_smul, smul_apply, inner_smul_right, leftCStarRep_leftRegular,
    leftWeylUnitary_toL2, inner_toL2]

/-- `rightCStarRep` intertwines `rightSmoothAct` with `toL2`. -/
lemma toL2_rightSmoothAct {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a : SmoothTorus n (D.γFin h)) :
    toL2 (rightSmoothAct h D f a) =
      unop (rightCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γFin h) a)) (toL2 f) := by
  suffices h0 : ∀ w : L2Space p q,
      ⟪w, toL2 (rightSmoothAct h D f a) -
        unop (rightCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γFin h) a))
          (toL2 f)⟫_ℂ = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp (h0 _))
  intro w
  rw [inner_sub_right, sub_eq_zero]
  refine denseRange_toL2.induction (fun _ ⟨g, hg⟩ ↦ ?_)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) w
  rw [← hg, inner_toL2, l2Inner_rightSmoothAct, smoothToTwistedGroupCStar_apply]
  let L : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h)) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ⟪toL2 g, unop (rightCStarRep h D x) (toL2 f)⟫_ℂ
      map_add' := fun x y ↦ by rw [map_add, unop_add, add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        rw [map_smul, unop_smul, smul_apply, inner_smul_right]; rfl }
  have hcont : Continuous L :=
    continuous_const.inner <|
      (ContinuousLinearMap.apply ℂ _ (toL2 f)).continuous.comp
        (MulOpposite.continuous_unop.comp (continuous_starAlgHom (rightCStarRep h D)))
  have hsum := ((summable_smoothToTwistedGroupCStar (D.γFin h) a).hasSum.map
    L.toAddMonoidHom hcont).tsum_eq
  change _ = L.toAddMonoidHom _
  rw [← hsum]
  refine tsum_congr fun k ↦ ?_
  change a.coeff k * l2Inner g (rightWeyl D (ofFinLat h k) f) =
    ⟪toL2 g, unop (rightCStarRep h D
      (a.coeff k • (twistedLeftRegular (torusCocycle (D.γFin h)) (Multiplicative.ofAdd k) : _)))
      (toL2 f)⟫_ℂ
  rw [map_smul, unop_smul, smul_apply, inner_smul_right,
    rightCStarRep_leftRegular, rightWeylUnitary_toL2, inner_toL2]

/-- Norm bound `‖toL2 (leftSmoothAct h D b f)‖ ≤ ‖smoothToTwistedGroupCStar _ b‖ * ‖toL2 f‖`. -/
lemma norm_toL2_leftSmoothAct_le {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    ‖toL2 (leftSmoothAct h D b f)‖ ≤
      ‖smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b‖ * ‖toL2 f‖ := by
  rw [toL2_leftSmoothAct]
  calc ‖leftCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b) (toL2 f)‖
      ≤ ‖leftCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b)‖ * ‖toL2 f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b‖ * ‖toL2 f‖ :=
        mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le (leftCStarRep h D).toNonUnitalStarAlgHom _)
          (norm_nonneg _)

/-- Norm bound `‖toL2 (rightSmoothAct h D f a)‖ ≤ ‖smoothToTwistedGroupCStar _ a‖ * ‖toL2 f‖`. -/
lemma norm_toL2_rightSmoothAct_le {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) (a : SmoothTorus n (D.γFin h)) :
    ‖toL2 (rightSmoothAct h D f a)‖ ≤
      ‖smoothToTwistedGroupCStar (D.isAlt_γFin h) a‖ * ‖toL2 f‖ := by
  rw [toL2_rightSmoothAct]
  calc ‖unop (rightCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γFin h) a)) (toL2 f)‖
      ≤ ‖unop (rightCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γFin h) a))‖ * ‖toL2 f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖rightCStarRep h D (smoothToTwistedGroupCStar (D.isAlt_γFin h) a)‖ * ‖toL2 f‖ := by
        rw [MulOpposite.norm_unop]
    _ ≤ ‖smoothToTwistedGroupCStar (D.isAlt_γFin h) a‖ * ‖toL2 f‖ :=
        mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le (rightCStarRep h D).toNonUnitalStarAlgHom _)
          (norm_nonneg _)

end L2Realization

/-! ### Section 2: Positivity and Action Boundedness via Faithful Trace -/

section PositivityAndBoundedness

private lemma twistedGroupTrace_faithful_nonneg {G : Type*} [Group G] (ω : GroupTwoCocycle G)
    (y : TwistedGroupCStar G ω) (hy : 0 ≤ y)
    (h0 : twistedGroupTrace ω y = 0) : y = 0 := by
  obtain ⟨z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
  have hz : z = 0 := twistedGroupTrace_isFaithful ω z h0
  rw [hz, mul_zero]

private lemma rightSmoothInner_left_smul_smooth {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (a : SmoothTorus n (D.γFin h)) (f g : Space p q) :
    rightSmoothInner h D (rightSmoothAct h D f a) g =
      star a * rightSmoothInner h D f g := by
  rw [← star_star (rightSmoothInner h D (rightSmoothAct h D f a) g), star_rightSmoothInner,
    rightSmoothInner_rightSmoothAct, star_mul, star_rightSmoothInner]

private lemma leftSmoothInner_right_smul_smooth {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (b : SmoothTorus n (D.γDualFin h)) (f g : Space p q) :
    leftSmoothInner h D f (leftSmoothAct h D b g) =
      leftSmoothInner h D f g * star b := by
  rw [← star_star (leftSmoothInner h D f (leftSmoothAct h D b g)), star_leftSmoothInner,
    leftSmoothInner_leftSmoothAct, star_mul, star_leftSmoothInner]

private lemma leftSmoothInner_conj {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    star b * leftSmoothInner h D f f * b =
      leftSmoothInner h D (leftSmoothAct h D (star b) f) (leftSmoothAct h D (star b) f) := by
  rw [← leftSmoothInner_leftSmoothAct, ← star_star b, ← leftSmoothInner_right_smul_smooth,
    star_star]

/-- **Positivity of the right smooth inner product**:
`0 ≤ smoothToTwistedGroupCStar (D.isAlt_γFin h) (rightSmoothInner h D f f)`. -/
theorem rightSmoothInner_self_nonneg {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) :
    (0 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h))) ≤
      smoothToTwistedGroupCStar (D.isAlt_γFin h) (rightSmoothInner h D f f) := by
  refine nonneg_of_faithful_quad_nonneg
    (τ := twistedGroupTrace (torusCocycle (D.γFin h)))
    (twistedGroupTrace_faithful_nonneg _)
    (denseRange_smoothToTwistedGroupCStar (D.isAlt_γFin h))
    (by rw [IsSelfAdjoint, ← map_star, star_rightSmoothInner]) ?_
  rintro ⟨y, ⟨a, hy⟩⟩
  change (0 : ℂ) ≤ twistedGroupTrace (torusCocycle (D.γFin h))
    (star y * smoothToTwistedGroupCStar (D.isAlt_γFin h) (rightSmoothInner h D f f) * y)
  have hya : y = smoothToTwistedGroupCStar (D.isAlt_γFin h) a := hy.symm
  rw [hya, ← map_star, ← map_mul, ← map_mul, ← rightSmoothInner_left_smul_smooth,
    ← rightSmoothInner_rightSmoothAct, twistedGroupTrace_smoothToTwistedGroupCStar,
    rightSmoothInner_coeff, ofFinLat_zero, rightInnerCoeff_zero]
  exact l2Inner_self_nonneg _

/-- **Positivity of the left smooth inner product**:
`0 ≤ smoothToTwistedGroupCStar (D.isAlt_γDualFin h) (leftSmoothInner h D f f)`. -/
theorem leftSmoothInner_self_nonneg {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (f : Space p q) :
    (0 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γDualFin h))) ≤
      smoothToTwistedGroupCStar (D.isAlt_γDualFin h) (leftSmoothInner h D f f) := by
  refine nonneg_of_faithful_quad_nonneg
    (τ := twistedGroupTrace (torusCocycle (D.γDualFin h)))
    (twistedGroupTrace_faithful_nonneg _)
    (denseRange_smoothToTwistedGroupCStar (D.isAlt_γDualFin h))
    (by rw [IsSelfAdjoint, ← map_star, star_leftSmoothInner]) ?_
  rintro ⟨y, ⟨b, hy⟩⟩
  change (0 : ℂ) ≤ twistedGroupTrace (torusCocycle (D.γDualFin h))
    (star y * smoothToTwistedGroupCStar (D.isAlt_γDualFin h) (leftSmoothInner h D f f) * y)
  have hyb : y = smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b := hy.symm
  rw [hyb, ← map_star, ← map_mul, ← map_mul, leftSmoothInner_conj,
    twistedGroupTrace_smoothToTwistedGroupCStar, leftSmoothInner_coeff, ofFinLat_zero,
    leftInnerCoeff_zero, l2Inner_self_eq_norm_sq, Complex.real_smul, ← Complex.ofReal_mul]
  exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, (Complex.ofReal_im _).symm⟩

/-- **Boundedness of the left smooth action in the right inner product**:
`⟨b · f, b · f⟩_A ≤ ‖b‖^2 • ⟨f, f⟩_A`. -/
theorem rightSmoothInner_leftSmoothAct_le {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (b : SmoothTorus n (D.γDualFin h)) (f : Space p q) :
    smoothToTwistedGroupCStar (D.isAlt_γFin h)
        (rightSmoothInner h D (leftSmoothAct h D b f) (leftSmoothAct h D b f)) ≤
      ‖smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b‖ ^ 2 •
        smoothToTwistedGroupCStar (D.isAlt_γFin h) (rightSmoothInner h D f f) := by
  set c := ‖smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b‖ ^ 2
  set x := c • smoothToTwistedGroupCStar (D.isAlt_γFin h) (rightSmoothInner h D f f) -
    smoothToTwistedGroupCStar (D.isAlt_γFin h)
      (rightSmoothInner h D (leftSmoothAct h D b f) (leftSmoothAct h D b f))
  rw [← sub_nonneg]
  refine nonneg_of_faithful_quad_nonneg
    (τ := twistedGroupTrace (torusCocycle (D.γFin h)))
    (twistedGroupTrace_faithful_nonneg _)
    (denseRange_smoothToTwistedGroupCStar (D.isAlt_γFin h))
    (IsSelfAdjoint.sub
      ((IsSelfAdjoint.all c).smul (IsSelfAdjoint.of_nonneg (rightSmoothInner_self_nonneg h D f)))
      (IsSelfAdjoint.of_nonneg (rightSmoothInner_self_nonneg h D _))) ?_
  rintro ⟨y, ⟨a, hy⟩⟩
  change (0 : ℂ) ≤ twistedGroupTrace (torusCocycle (D.γFin h)) (star y * x * y)
  have hya : y = smoothToTwistedGroupCStar (D.isAlt_γFin h) a := hy.symm
  dsimp only [x]
  have hc_smul : ∀ w : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h)),
      c • w = (c : ℂ) • w := fun w ↦ (Complex.coe_smul c w).symm
  rw [hya, hc_smul, mul_sub, sub_mul, map_sub, mul_smul_comm, smul_mul_assoc, map_smul,
    smul_eq_mul, ← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← rightSmoothInner_left_smul_smooth, ← rightSmoothInner_rightSmoothAct,
    ← rightSmoothInner_left_smul_smooth, ← rightSmoothInner_rightSmoothAct,
    ← leftSmoothAct_rightSmoothAct_comm,
    twistedGroupTrace_smoothToTwistedGroupCStar, twistedGroupTrace_smoothToTwistedGroupCStar,
    rightSmoothInner_coeff, rightSmoothInner_coeff, ofFinLat_zero, rightInnerCoeff_zero,
    rightInnerCoeff_zero, l2Inner_self_eq_norm_sq, l2Inner_self_eq_norm_sq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  have hle : ‖toL2 (leftSmoothAct h D b (rightSmoothAct h D f a))‖ ^ 2 ≤
      c * ‖toL2 (rightSmoothAct h D f a)‖ ^ 2 :=
    calc ‖toL2 (leftSmoothAct h D b (rightSmoothAct h D f a))‖ ^ 2
        ≤ (‖smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b‖ *
            ‖toL2 (rightSmoothAct h D f a)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_toL2_leftSmoothAct_le h D b (rightSmoothAct h D f a)) 2
      _ = c * ‖toL2 (rightSmoothAct h D f a)‖ ^ 2 := by simp [c, mul_pow]
  exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact sub_nonneg.mpr hle,
    (Complex.ofReal_im _).symm⟩

/-- **Boundedness of the right smooth action in the left inner product**:
`{}_B⟨f · a, f · a⟩ ≤ ‖a‖^2 • {}_B⟨f, f⟩`. -/
theorem leftSmoothInner_rightSmoothAct_le {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (a : SmoothTorus n (D.γFin h)) (f : Space p q) :
    smoothToTwistedGroupCStar (D.isAlt_γDualFin h)
        (leftSmoothInner h D (rightSmoothAct h D f a) (rightSmoothAct h D f a)) ≤
      ‖smoothToTwistedGroupCStar (D.isAlt_γFin h) a‖ ^ 2 •
        smoothToTwistedGroupCStar (D.isAlt_γDualFin h) (leftSmoothInner h D f f) := by
  set c := ‖smoothToTwistedGroupCStar (D.isAlt_γFin h) a‖ ^ 2
  set x := c • smoothToTwistedGroupCStar (D.isAlt_γDualFin h) (leftSmoothInner h D f f) -
    smoothToTwistedGroupCStar (D.isAlt_γDualFin h)
      (leftSmoothInner h D (rightSmoothAct h D f a) (rightSmoothAct h D f a))
  rw [← sub_nonneg]
  refine nonneg_of_faithful_quad_nonneg
    (τ := twistedGroupTrace (torusCocycle (D.γDualFin h)))
    (twistedGroupTrace_faithful_nonneg _)
    (denseRange_smoothToTwistedGroupCStar (D.isAlt_γDualFin h))
    (IsSelfAdjoint.sub
      ((IsSelfAdjoint.all c).smul (IsSelfAdjoint.of_nonneg (leftSmoothInner_self_nonneg h D f)))
      (IsSelfAdjoint.of_nonneg (leftSmoothInner_self_nonneg h D _))) ?_
  rintro ⟨y, ⟨b, hy⟩⟩
  change (0 : ℂ) ≤ twistedGroupTrace (torusCocycle (D.γDualFin h)) (star y * x * y)
  have hyb : y = smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b := hy.symm
  dsimp only [x]
  have hc_smul : ∀ w : TwistedGroupCStar (Multiplicative (Fin n → ℤ))
      (torusCocycle (D.γDualFin h)), c • w = (c : ℂ) • w := fun w ↦ (Complex.coe_smul c w).symm
  rw [hyb, hc_smul, mul_sub, sub_mul, map_sub, mul_smul_comm, smul_mul_assoc, map_smul,
    smul_eq_mul, ← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    leftSmoothInner_conj, leftSmoothInner_conj, leftSmoothAct_rightSmoothAct_comm,
    twistedGroupTrace_smoothToTwistedGroupCStar, twistedGroupTrace_smoothToTwistedGroupCStar,
    leftSmoothInner_coeff, leftSmoothInner_coeff, ofFinLat_zero, leftInnerCoeff_zero,
    leftInnerCoeff_zero, l2Inner_self_eq_norm_sq, l2Inner_self_eq_norm_sq,
    Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  have hle : |D.T₁₁.det|⁻¹ * ‖toL2 (rightSmoothAct h D (leftSmoothAct h D (star b) f) a)‖ ^ 2 ≤
      c * (|D.T₁₁.det|⁻¹ * ‖toL2 (leftSmoothAct h D (star b) f)‖ ^ 2) :=
    calc |D.T₁₁.det|⁻¹ * ‖toL2 (rightSmoothAct h D (leftSmoothAct h D (star b) f) a)‖ ^ 2
        ≤ |D.T₁₁.det|⁻¹ * (‖smoothToTwistedGroupCStar (D.isAlt_γFin h) a‖ *
            ‖toL2 (leftSmoothAct h D (star b) f)‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_toL2_rightSmoothAct_le h D (leftSmoothAct h D (star b) f) a) 2)
            (by positivity)
      _ = c * (|D.T₁₁.det|⁻¹ * ‖toL2 (leftSmoothAct h D (star b) f)‖ ^ 2) := by
          simp only [c, mul_pow]; ring
  exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact sub_nonneg.mpr hle,
    (Complex.ofReal_im _).symm⟩

end PositivityAndBoundedness

/-! ### Section 3: Gauge-Averaging Fullness on `Space p q` -/

section Fullness

/-- Concentrated unit Gaussian in `Space p q` at discrete slice `0 ∈ ℤ^q`, with strictly positive
$L^2$-norm. -/
noncomputable def unitGaussianSpace (p q : ℕ) : Space p q :=
  Space.ofSingle 0 (SchwartzMap.gaussian (V := RealSpace p) (b := 1) (by simp))

lemma l2Inner_unitGaussianSpace_pos (p q : ℕ) :
    0 < (l2Inner (unitGaussianSpace p q) (unitGaussianSpace p q)).re := by
  rw [l2Inner_self_eq_norm_sq, Complex.ofReal_re]
  have hne : toL2 (unitGaussianSpace p q) ≠ 0 := by
    intro h0
    have hk0 : toL2 (unitGaussianSpace p q) 0 = 0 := congrArg (fun v : L2Space p q ↦ v 0) h0
    rw [toL2_apply] at hk0
    have hslice : (unitGaussianSpace p q).slice 0 =
        SchwartzMap.gaussian (V := RealSpace p) (b := 1) (by simp) := by
      change (by classical exact if (0 : DiscSpace q) = 0 then
        SchwartzMap.gaussian (V := RealSpace p) (b := 1) (by simp) else 0) = _
      simp
    rw [hslice] at hk0
    have hinj := SchwartzMap.injective_toLp (E := RealSpace p) (F := ℂ) 2
      (volume : Measure (RealSpace p))
    have hg0 : SchwartzMap.gaussian (V := RealSpace p) (b := 1) (by simp) = 0 :=
      hinj (hk0.trans (ContinuousLinearMap.map_zero
        (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (RealSpace p)))).symm)
    have hval := congrArg (fun φ : 𝓢(RealSpace p, ℂ) ↦ φ 0) hg0
    simp [SchwartzMap.gaussian_apply] at hval
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)

/-- Phase-space gauge vector `u_T(z)` for `z : Fin n → ℝ` such that
`heisenbergOp (projReal (u_T z)) (projDualReal (u_T z)) 0 (projDualDisc (u_T z))` conjugates
`rightWeyl D (-l)` by `ePhase (∑ i, k i * z i)`. -/
noncomputable def rightGaugeVec {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (z : Fin n → ℝ) : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ :=
  let zB : Fin (2 * p) ⊕ Fin q → ℝ := fun idx ↦ z (blockFinEquiv h idx)
  Sum.elim (-(PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹) *ᵥ (fun i ↦ zB (Sum.inl i)))
    (Sum.elim 0 (fun j ↦ zB (Sum.inr j)))

/-- Phase-space gauge vector `u_S(z)` for `z : Fin n → ℝ` such that
`heisenbergOp (projReal (u_S z)) (projDualReal (u_S z)) 0 (projDualDisc (u_S z))` conjugates
`leftWeyl D (-l)` by `ePhase (∑ i, k i * z i)`. -/
noncomputable def leftGaugeVec {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (z : Fin n → ℝ) : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ :=
  let zB : Fin (2 * p) ⊕ Fin q → ℝ := fun idx ↦ z (blockFinEquiv h idx)
  let z₁ : Fin (2 * p) → ℝ := fun i ↦ zB (Sum.inl i)
  Sum.elim (D.T₁₁ *ᵥ z₁) (Sum.elim 0 (D.γ.toBlocks₂₁ *ᵥ z₁ - fun j ↦ zB (Sum.inr j)))

/-- Gauge-shifted Schwartz state `W(u_T(z)) f` for right fullness. -/
noncomputable def rightGaugeShift {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (z : Fin n → ℝ) (f : Space p q) : Space p q :=
  let u := rightGaugeVec h D z
  heisenbergOp (projReal u) (projDualReal u) 0 (projDualDisc u) f

lemma rightGaugeShift_def {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (z : Fin n → ℝ) (f : Space p q) :
    rightGaugeShift h D z f =
      heisenbergOp (projReal (rightGaugeVec h D z)) (projDualReal (rightGaugeVec h D z)) 0
        (projDualDisc (rightGaugeVec h D z)) f := rfl

/-- Gauge-shifted Schwartz state `W(u_S(z)) f` for left fullness. -/
noncomputable def leftGaugeShift {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (z : Fin n → ℝ) (f : Space p q) : Space p q :=
  let u := leftGaugeVec h D z
  heisenbergOp (projReal u) (projDualReal u) 0 (projDualDisc u) f

lemma leftGaugeShift_def {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q)
    (z : Fin n → ℝ) (f : Space p q) :
    leftGaugeShift h D z f =
      heisenbergOp (projReal (leftGaugeVec h D z)) (projDualReal (leftGaugeVec h D z)) 0
        (projDualDisc (leftGaugeVec h D z)) f := rfl

private lemma star_mul_ePhase (t : ℝ) : star (ePhase t) * ePhase t = 1 := star_mul_torusPhase t

private lemma star_ePhase_eq (t : ℝ) : star (ePhase t) = ePhase (-t) := by
  have hne : ePhase t ≠ 0 := by rw [← norm_ne_zero_iff, norm_ePhase]; exact one_ne_zero
  exact mul_right_cancel₀ hne
    (by rw [star_mul_ePhase, ← ePhase_add, neg_add_cancel, ePhase_zero])

private lemma heisenbergOp_zero_disc_conj_l2Inner {p q : ℕ}
    (u v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ)
    (hu_disc : projDisc u = 0)
    (m : DiscSpace q) (hv_disc : ∀ j, v (Sum.inr (Sum.inl j)) = (m j : ℝ))
    (f : Space p q) :
    l2Inner (heisenbergOp (projReal u) (projDualReal u) 0 (projDualDisc u) f)
        (heisenbergOp (projReal v) (projDualReal v) m (projDualDisc v)
          (heisenbergOp (projReal u) (projDualReal u) 0 (projDualDisc u) f)) =
      ePhase (dotProduct u (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ v)) *
        l2Inner f (heisenbergOp (projReal v) (projDualReal v) m (projDualDisc v) f) := by
  let U : Space p q → Space p q :=
    heisenbergOp (projReal u) (projDualReal u) 0 (projDualDisc u)
  let Uinv : Space p q → Space p q :=
    heisenbergOp (-projReal u) (-projDualReal u) 0 (-projDualDisc u)
  let V : Space p q → Space p q :=
    heisenbergOp (projReal v) (projDualReal v) m (projDualDisc v)
  have hU_adj : ∀ g₁ g₂ : Space p q, l2Inner (U g₁) g₂ =
      ePhase (-(⟪projReal u, projDualReal u⟫_ℝ)) * l2Inner g₁ (Uinv g₂) := fun g₁ g₂ ↦ by
    have hcomp : U (Uinv g₂) = ePhase (⟪projReal u, projDualReal u⟫_ℝ) • g₂ := by
      dsimp only [U, Uinv]
      rw [heisenbergOp_comp]
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
        inner_neg_right, neg_neg, add_neg_cancel, heisenbergOp_zero_args]
    have hiso := l2Inner_heisenbergOp (projReal u) (projDualReal u) 0 (projDualDisc u) g₁ (Uinv g₂)
    change l2Inner (U g₁) (U (Uinv g₂)) = l2Inner g₁ (Uinv g₂) at hiso
    rw [hcomp, l2Inner_smul_right] at hiso
    calc l2Inner (U g₁) g₂
        = star (ePhase (⟪projReal u, projDualReal u⟫_ℝ)) *
            (ePhase (⟪projReal u, projDualReal u⟫_ℝ) * l2Inner (U g₁) g₂) := by
          rw [← mul_assoc, star_mul_ePhase, one_mul]
      _ = star (ePhase (⟪projReal u, projDualReal u⟫_ℝ)) * l2Inner g₁ (Uinv g₂) := by rw [hiso]
      _ = ePhase (-(⟪projReal u, projDualReal u⟫_ℝ)) * l2Inner g₁ (Uinv g₂) := by
          rw [star_ePhase_eq]
  rw [hU_adj]
  dsimp only [U, Uinv, V]
  have hUVU : heisenbergOp (-projReal u) (-projDualReal u) 0 (-projDualDisc u)
      (heisenbergOp (projReal v) (projDualReal v) m (projDualDisc v)
        (heisenbergOp (projReal u) (projDualReal u) 0 (projDualDisc u) f)) =
      (ePhase (-(⟪projReal v, projDualReal u⟫_ℝ + ∑ j : Fin q, (m j : ℝ) * projDualDisc u j)) *
        ePhase (-(⟪-projReal u, projDualReal v + projDualReal u⟫_ℝ))) •
        heisenbergOp (projReal v) (projDualReal v) m (projDualDisc v) f := by
    rw [heisenbergOp_comp (projReal v), heisenbergOp_smul, heisenbergOp_comp (-projReal u),
      smul_smul]
    have h1 : -projReal u + (projReal v + projReal u) = projReal v := by abel
    have h2 : -projDualReal u + (projDualReal v + projDualReal u) = projDualReal v := by abel
    have h3 : (0 : DiscSpace q) + (m + 0) = m := by abel
    have h4 : -projDualDisc u + (projDualDisc v + projDualDisc u) = projDualDisc v := by abel
    rw [h1, h2, h3, h4]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hUVU, l2Inner_smul_right, ← mul_assoc, ← ePhase_add, ← ePhase_add]
  congr 2
  have hJ := dotProduct_liSymplecticJ_mulVec u v
  rw [dotProduct_liSymplecticJPos_mulVec, dotProduct_liSymplecticJPos_mulVec] at hJ
  have hdisc_vu : ∑ j : Fin q, projDisc v j * projDualDisc u j =
      ∑ j : Fin q, (m j : ℝ) * projDualDisc u j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [projDisc_apply, hv_disc j]
  have hdisc_uv : ∑ j : Fin q, projDisc u j * projDualDisc v j = 0 := by
    rw [hu_disc]; simp
  rw [inner_neg_left, inner_add_right]
  linarith

/-- Key character-modulation identity for `rightGaugeShift`:
`(rightSmoothInner h D (rightGaugeShift h D z f) (rightGaugeShift h D z f)).coeff k =
  ePhase (∑ i, k i * z i) * (rightSmoothInner h D f f).coeff k`. -/
lemma rightSmoothInner_rightGaugeShift_coeff {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (z : Fin n → ℝ) (f : Space p q) (k : Fin n → ℤ) :
    (rightSmoothInner h D (rightGaugeShift h D z f) (rightGaugeShift h D z f)).coeff k =
      ePhase (∑ i : Fin n, (k i : ℝ) * z i) * (rightSmoothInner h D f f).coeff k := by
  set l := ofFinLat h k
  set v := D.embedT *ᵥ SymplecticFrame.castLat (-l)
  set u := rightGaugeVec h D z
  rw [rightSmoothInner_coeff, rightSmoothInner_coeff, rightInnerCoeff_def, rightInnerCoeff_def,
    rightWeyl_def, rightWeyl_def]
  dsimp only [rightGaugeShift]
  rw [l2Inner_smul_right, l2Inner_smul_right]
  have hconj := heisenbergOp_zero_disc_conj_l2Inner u v
    (by ext j; simp [u, rightGaugeVec])
    (fun j ↦ (-l) (Sum.inr j))
    (fun j ↦ D.projDisc_embedT (-l) j) f
  rw [hconj]
  have hdot : dotProduct u (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ v) =
      ∑ i : Fin n, (k i : ℝ) * z i := by
    have hskew : dotProduct u (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ v) =
        -dotProduct v (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u) := by
      rw [dotProduct_liSymplecticJ_mulVec u v, dotProduct_liSymplecticJ_mulVec v u]; ring
    rw [hskew]
    have hJu : PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u =
        Sum.elim ((D.T₁₁ᵀ)⁻¹ *ᵥ (fun a ↦ z (blockFinEquiv h (Sum.inl a))))
          (Sum.elim (fun b ↦ z (blockFinEquiv h (Sum.inr b))) 0) := by
      dsimp only [u, rightGaugeVec]
      rw [PaperLib.Matrix.blockSymplecticJ_def, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      congr 1
      · rw [Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec, Matrix.mul_neg,
          ← Matrix.mul_assoc, PaperLib.Matrix.symplecticSplit_mul_symplecticSplit,
          Matrix.neg_mul, Matrix.one_mul, neg_neg]
      · rw [Matrix.zero_mulVec, zero_add, Matrix.fromBlocks_mulVec]
        simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hJ : dotProduct v (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u) =
        dotProduct (SymplecticFrame.castLat (-l))
          (D.embedTᵀ *ᵥ (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u)) := by
      simp only [v]
      rw [← Matrix.vecMul_transpose D.embedT, ← Matrix.dotProduct_mulVec]
    have hvec : D.embedTᵀ *ᵥ (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u) =
        fun idx ↦ z (blockFinEquiv h idx) := by
      rw [hJu, SymplecticFrame.embedT_def, PaperLib.Matrix.symplecticPrimalEmbed_def,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      ext idx
      rcases idx with i | j
      · have hTinv : IsUnit D.T₁₁ᵀ.det := by
          rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr D.det_ne_zero
        simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hTinv, Matrix.one_mulVec]
        have hz2 : ((Matrix.fromRows (0 : Matrix (Fin q) (Fin (2 * p)) ℝ) D.γ.toBlocks₂₁)ᵀ *ᵥ
            Sum.elim (fun b ↦ z (blockFinEquiv h (Sum.inr b))) 0) i = 0 := by
          rw [Matrix.transpose_fromRows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp
        rw [hz2, add_zero]
      · simp only [Sum.elim_inr, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
          zero_add, Matrix.transpose_fromRows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        simp [Matrix.one_apply]
    rw [hJ, hvec, dotProduct]
    have hsum_eq : ∑ idx : Fin (2 * p) ⊕ Fin q,
        SymplecticFrame.castLat (-l) idx * z (blockFinEquiv h idx) =
        -(∑ i : Fin n, (k i : ℝ) * z i) := by
      rw [← (blockFinEquiv h).symm.sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [l, ofFinLat_apply, SymplecticFrame.castLat_apply]
    rw [hsum_eq, neg_neg]
  rw [hdot]; ring

/-- Key character-modulation identity for `leftGaugeShift`:
`(leftSmoothInner h D (leftGaugeShift h D z f) (leftGaugeShift h D z f)).coeff k =
  ePhase (∑ i, k i * z i) * (leftSmoothInner h D f f).coeff k`. -/
lemma leftSmoothInner_leftGaugeShift_coeff {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (z : Fin n → ℝ) (f : Space p q) (k : Fin n → ℤ) :
    (leftSmoothInner h D (leftGaugeShift h D z f) (leftGaugeShift h D z f)).coeff k =
      ePhase (∑ i : Fin n, (k i : ℝ) * z i) * (leftSmoothInner h D f f).coeff k := by
  set l := ofFinLat h k
  set w := D.embedS *ᵥ SymplecticFrame.castLat (-l)
  set v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ := -w
  set u := leftGaugeVec h D z
  rw [leftSmoothInner_coeff, leftSmoothInner_coeff, leftInnerCoeff_def, leftInnerCoeff_def,
    leftWeyl_def, leftWeyl_def]
  dsimp only [leftGaugeShift]
  rw [l2Inner_smul_right, l2Inner_smul_right, Complex.real_smul, Complex.real_smul]
  have hv_pr : -projReal w = projReal v := (projReal_neg w).symm
  have hv_pdr : -projDualReal w = projDualReal v := (projDualReal_neg w).symm
  have hv_pdd : -projDualDisc w = projDualDisc v := (projDualDisc_neg w).symm
  rw [hv_pr, hv_pdr, hv_pdd]
  have hconj := heisenbergOp_zero_disc_conj_l2Inner u v
    (by ext j; simp [u, leftGaugeVec])
    (fun j ↦ -(-l) (Sum.inr j))
    (fun j ↦ by
      rw [Int.cast_neg]
      exact congrArg Neg.neg (D.projDisc_embedS (-l) j)) f
  rw [hconj]
  have hdot : dotProduct u (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ v) =
      ∑ i : Fin n, (k i : ℝ) * z i := by
    have hskew : dotProduct u (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ v) =
        -dotProduct v (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u) := by
      rw [dotProduct_liSymplecticJ_mulVec u v, dotProduct_liSymplecticJ_mulVec v u]; ring
    rw [hskew]
    have hJu : PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u =
        Sum.elim ((PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁) *ᵥ
            (fun a ↦ z (blockFinEquiv h (Sum.inl a))))
          (Sum.elim (D.γ.toBlocks₂₁ *ᵥ (fun a ↦ z (blockFinEquiv h (Sum.inl a))) -
            fun b ↦ z (blockFinEquiv h (Sum.inr b))) 0) := by
      dsimp only [u, leftGaugeVec]
      rw [PaperLib.Matrix.blockSymplecticJ_def, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      congr 1
      · rw [Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec]
      · rw [Matrix.zero_mulVec, zero_add, Matrix.fromBlocks_mulVec]
        simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hJ : dotProduct v (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u) =
        -dotProduct (SymplecticFrame.castLat (-l))
          (D.embedSᵀ *ᵥ (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u)) := by
      simp only [v, w, neg_dotProduct]
      congr 1
      rw [← Matrix.vecMul_transpose D.embedS, ← Matrix.dotProduct_mulVec]
    have hmat11 : (-(PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹))ᵀ *
        (PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁) = -1 := by
      have hJ0T : (PaperLib.Matrix.symplecticSplit ℝ p)ᵀ =
          -PaperLib.Matrix.symplecticSplit ℝ p :=
        (PaperLib.Matrix.isAlternating_symplecticSplit ℝ p).transpose_eq_neg
      have hinv_D : IsUnit D.T₁₁.det := isUnit_iff_ne_zero.mpr D.det_ne_zero
      have hMT : ((D.T₁₁ᵀ)⁻¹)ᵀ = D.T₁₁⁻¹ := by
        rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
      rw [Matrix.transpose_neg, Matrix.transpose_mul, hJ0T, Matrix.mul_neg, neg_neg,
        Matrix.mul_assoc _ (PaperLib.Matrix.symplecticSplit ℝ p),
        ← Matrix.mul_assoc (PaperLib.Matrix.symplecticSplit ℝ p),
        PaperLib.Matrix.symplecticSplit_mul_symplecticSplit, Matrix.neg_mul, Matrix.one_mul,
        hMT, Matrix.mul_neg, Matrix.nonsing_inv_mul _ hinv_D]
    have hvec : D.embedSᵀ *ᵥ (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ u) =
        -(fun idx ↦ z (blockFinEquiv h idx)) := by
      rw [hJu, SymplecticFrame.embedS_def, PaperLib.Matrix.symplecticDualEmbed_def,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      ext idx
      rcases idx with i | j
      · simp only [Sum.elim_inl, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero,
          Matrix.mulVec_mulVec, hmat11, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
      · simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply]
        have hpart1 :
            ((-(PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹) * D.γ.toBlocks₂₁ᵀ)ᵀ *ᵥ
              ((PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁) *ᵥ
                fun a ↦ z (blockFinEquiv h (Sum.inl a)))) j =
            -(D.γ.toBlocks₂₁ *ᵥ fun a ↦ z (blockFinEquiv h (Sum.inl a))) j := by
          have hm :
              (-(PaperLib.Matrix.symplecticSplit ℝ p * (D.T₁₁ᵀ)⁻¹) * D.γ.toBlocks₂₁ᵀ)ᵀ *
                (PaperLib.Matrix.symplecticSplit ℝ p * D.T₁₁) = -D.γ.toBlocks₂₁ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hmat11,
              Matrix.mul_neg, Matrix.mul_one]
          rw [Matrix.mulVec_mulVec, hm, Matrix.neg_mulVec, Pi.neg_apply]
        have hpart2 : ((Matrix.fromRows (1 : Matrix (Fin q) (Fin q) ℝ)
            (upperTriPart D.γ.toBlocks₂₂)ᵀ)ᵀ *ᵥ
            Sum.elim (D.γ.toBlocks₂₁ *ᵥ (fun a ↦ z (blockFinEquiv h (Sum.inl a))) -
              fun b ↦ z (blockFinEquiv h (Sum.inr b))) 0) j =
            (D.γ.toBlocks₂₁ *ᵥ (fun a ↦ z (blockFinEquiv h (Sum.inl a))) -
              fun b ↦ z (blockFinEquiv h (Sum.inr b))) j := by
          rw [Matrix.transpose_fromRows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          simp [Matrix.one_apply]
        rw [hpart1, hpart2, Pi.sub_apply]; ring
    rw [hJ, neg_neg, hvec, dotProduct_neg, dotProduct]
    have hsum_eq : ∑ idx : Fin (2 * p) ⊕ Fin q,
        SymplecticFrame.castLat (-l) idx * z (blockFinEquiv h idx) =
        -(∑ i : Fin n, (k i : ℝ) * z i) := by
      rw [← (blockFinEquiv h).symm.sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [l, ofFinLat_apply, SymplecticFrame.castLat_apply]
    rw [hsum_eq, neg_neg]
  rw [hdot]; ring

/-- Abstract torus Fourier-averaging lemma: in any Banach space `E` over `ℂ`, if
`a : (Fin n → ℤ) → E` is norm-summable and a closed `ℂ`-submodule `I ≤ E` contains
`∑' k, e(k · z) • a k` for every `z : Fin n → ℝ`, then `a 0 ∈ I`. -/
theorem coeff_zero_mem_of_torus_gauge_mem {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {I : Submodule ℂ E} (hI : IsClosed (I : Set E))
    {a : (Fin n → ℤ) → E} (ha : Summable fun k ↦ ‖a k‖)
    (hmem : ∀ z : Fin n → ℝ, (∑' k : Fin n → ℤ,
      ePhase (∑ i : Fin n, (k i : ℝ) * z i) • a k) ∈ I) :
    a 0 ∈ I := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
    rw [volume_pi]; infer_instance
  let F : UnitAddTorus (Fin n) → E := fun w ↦
    ∑' k : Fin n → ℤ, mFourier k w • a k
  have hnorm_m : ∀ (k : Fin n → ℤ) (w : UnitAddTorus (Fin n)),
      ‖mFourier k w • a k‖ ≤ ‖a k‖ := fun k w ↦ by
    rw [norm_smul, show ‖mFourier k w‖ = 1 from UnitAddTorus.norm_mFourier_apply k w, one_mul]
  have hF_cont : Continuous F :=
    continuous_tsum (fun k ↦ (mFourier k).continuous.smul continuous_const) ha hnorm_m
  have hF_mem : ∀ w : UnitAddTorus (Fin n), F w ∈ I := fun w ↦ by
    obtain ⟨z, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
    have heq : F (fun i ↦ (z i : UnitAddCircle)) =
        ∑' k : Fin n → ℤ, ePhase (∑ i : Fin n, (k i : ℝ) * z i) • a k := by
      refine tsum_congr fun k ↦ ?_
      congr 1
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply, ePhase_eq_exp]
      congr 1; push_cast; rw [Finset.mul_sum]
    rw [heq]; exact hmem z
  have hF_int : Integrable F (volume : Measure (UnitAddTorus (Fin n))) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hint_mem : (∫ w : UnitAddTorus (Fin n), F w) ∈ I :=
    Convex.integral_mem (I.restrictScalars ℝ).convex hI (Filter.Eventually.of_forall hF_mem)
      hF_int
  have hint_eq : (∫ w : UnitAddTorus (Fin n), F w) = a 0 := by
    have hterm_int : ∀ k : Fin n → ℤ,
        Integrable (fun w : UnitAddTorus (Fin n) ↦ mFourier k w • a k) := fun k ↦
      ((mFourier k).continuous.smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_lint : (∑' k : Fin n → ℤ,
        ∫⁻ w : UnitAddTorus (Fin n), ‖mFourier k w • a k‖ₑ) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun k ↦ ENNReal.ofReal ‖a k‖)
        (Pi.le_def.mpr fun k ↦ ?_)) ?_)
      · calc (∫⁻ w : UnitAddTorus (Fin n), ‖mFourier k w • a k‖ₑ)
            ≤ ∫⁻ _w : UnitAddTorus (Fin n), ENNReal.ofReal ‖a k‖ :=
              lintegral_mono fun w ↦ by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hnorm_m k w)
          _ = ENNReal.ofReal ‖a k‖ := by simp
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha]
        exact ENNReal.ofReal_lt_top
    change (∫ w : UnitAddTorus (Fin n), ∑' k : Fin n → ℤ, mFourier k w • a k) = a 0
    rw [integral_tsum (fun k ↦ (hterm_int k).aestronglyMeasurable) hsum_lint,
      tsum_eq_single (0 : Fin n → ℤ)]
    · rw [integral_smul_const, TauCeti.UnitAddTorus.integral_mFourier]; simp
    · intro k hk; rw [integral_smul_const, TauCeti.UnitAddTorus.integral_mFourier]; simp [hk]
  rwa [hint_eq] at hint_mem

/-- **Right fullness** of the Rieffel–Li fiber pre-imprimitivity bimodule in
$C^*_r(\mathbb{Z}^n, \omega_\gamma)$. -/
theorem full_right_fiber {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    (Submodule.span ℂ
      (Set.range fun pr : Space p q × Space p q ↦
        smoothToTwistedGroupCStar (D.isAlt_γFin h)
          (rightSmoothInner h D pr.1 pr.2))).topologicalClosure = ⊤ := by
  let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h))
  let S : Submodule ℂ A := Submodule.span ℂ
    (Set.range fun pr : Space p q × Space p q ↦
      smoothToTwistedGroupCStar (D.isAlt_γFin h) (rightSmoothInner h D pr.1 pr.2))
  let I : Submodule ℂ A := S.topologicalClosure
  have hI_cl : IsClosed (I : Set A) := S.isClosed_topologicalClosure
  let f₀ := unitGaussianSpace p q
  let a₀ := rightSmoothInner h D f₀ f₀
  have h1_mem : a₀.coeff 0 • (1 : A) ∈ I := by
    have h0 := coeff_zero_mem_of_torus_gauge_mem (n := n) (E := A) (I := I) hI_cl
      (a := fun k ↦ a₀.coeff k •
        (twistedLeftRegular (torusCocycle (D.γFin h)) (Multiplicative.ofAdd k) : A))
      (a₀.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (le_of_eq (CStarRing.norm_coe_unitary _)))
      (fun z ↦ by
        have heq : (∑' k : Fin n → ℤ,
              ePhase (∑ i : Fin n, (k i : ℝ) * z i) • (a₀.coeff k •
                (twistedLeftRegular (torusCocycle (D.γFin h)) (Multiplicative.ofAdd k) : A))) =
              smoothToTwistedGroupCStar (D.isAlt_γFin h)
                (rightSmoothInner h D (rightGaugeShift h D z f₀) (rightGaugeShift h D z f₀)) := by
          rw [smoothToTwistedGroupCStar_apply]
          exact tsum_congr fun k ↦ by rw [rightSmoothInner_rightGaugeShift_coeff, smul_smul]
        rw [heq]
        exact Submodule.le_topologicalClosure S
          (Submodule.subset_span ⟨(rightGaugeShift h D z f₀, rightGaugeShift h D z f₀), rfl⟩))
    simpa [ofAdd_zero] using h0
  have hc_ne : a₀.coeff 0 ≠ 0 := by
    intro h0
    have hpos := l2Inner_unitGaussianSpace_pos p q
    have : a₀.coeff 0 = l2Inner f₀ f₀ := by
      rw [rightSmoothInner_coeff, ofFinLat_zero, rightInnerCoeff_zero]
    rw [← this, h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hone_mem : (1 : A) ∈ I := by
    simpa [smul_smul, inv_mul_cancel₀ hc_ne] using I.smul_mem (a₀.coeff 0)⁻¹ h1_mem
  have hmul_right : ∀ x ∈ I, ∀ a : SmoothTorus n (D.γFin h),
      x * smoothToTwistedGroupCStar (D.isAlt_γFin h) a ∈ I := by
    intro x hx a
    have hS : ∀ y ∈ S, y * smoothToTwistedGroupCStar (D.isAlt_γFin h) a ∈ I := by
      intro y hy
      refine Submodule.span_induction
        (p := fun y _ ↦ y * smoothToTwistedGroupCStar (D.isAlt_γFin h) a ∈ I)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [add_mul]; exact I.add_mem hu hv)
        (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact I.smul_mem c hu) hy
      rintro _ ⟨⟨f, g⟩, rfl⟩
      rw [← map_mul, ← rightSmoothInner_rightSmoothAct]
      exact Submodule.le_topologicalClosure S
        (Submodule.subset_span ⟨(f, rightSmoothAct h D g a), rfl⟩)
    exact (hI_cl.preimage (continuous_id.mul continuous_const)).closure_subset_iff.mpr hS hx
  rw [eq_top_iff]
  intro y _
  exact (denseRange_smoothToTwistedGroupCStar (D.isAlt_γFin h)).induction
    (fun _ ⟨a, ha⟩ ↦ by rw [← ha]; simpa using hmul_right 1 hone_mem a) hI_cl y

/-- **Left fullness** of the Rieffel–Li fiber pre-imprimitivity bimodule in
$C^*_r(\mathbb{Z}^n, \omega_{\gamma'})$. -/
theorem full_left_fiber {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    (Submodule.span ℂ
      (Set.range fun pr : Space p q × Space p q ↦
        smoothToTwistedGroupCStar (D.isAlt_γDualFin h)
          (leftSmoothInner h D pr.1 pr.2))).topologicalClosure = ⊤ := by
  let B := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γDualFin h))
  let S : Submodule ℂ B := Submodule.span ℂ
    (Set.range fun pr : Space p q × Space p q ↦
      smoothToTwistedGroupCStar (D.isAlt_γDualFin h) (leftSmoothInner h D pr.1 pr.2))
  let I : Submodule ℂ B := S.topologicalClosure
  have hI_cl : IsClosed (I : Set B) := S.isClosed_topologicalClosure
  let f₀ := unitGaussianSpace p q
  let b₀ := leftSmoothInner h D f₀ f₀
  have h1_mem : b₀.coeff 0 • (1 : B) ∈ I := by
    have h0 := coeff_zero_mem_of_torus_gauge_mem (n := n) (E := B) (I := I) hI_cl
      (a := fun k ↦ b₀.coeff k •
        (twistedLeftRegular (torusCocycle (D.γDualFin h)) (Multiplicative.ofAdd k) : B))
      (b₀.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (le_of_eq (CStarRing.norm_coe_unitary _)))
      (fun z ↦ by
        have heq : (∑' k : Fin n → ℤ,
              ePhase (∑ i : Fin n, (k i : ℝ) * z i) • (b₀.coeff k •
                (twistedLeftRegular (torusCocycle (D.γDualFin h)) (Multiplicative.ofAdd k) : B))) =
              smoothToTwistedGroupCStar (D.isAlt_γDualFin h)
                (leftSmoothInner h D (leftGaugeShift h D z f₀) (leftGaugeShift h D z f₀)) := by
          rw [smoothToTwistedGroupCStar_apply]
          exact tsum_congr fun k ↦ by rw [leftSmoothInner_leftGaugeShift_coeff, smul_smul]
        rw [heq]
        exact Submodule.le_topologicalClosure S
          (Submodule.subset_span ⟨(leftGaugeShift h D z f₀, leftGaugeShift h D z f₀), rfl⟩))
    simpa [ofAdd_zero] using h0
  have hc_ne : b₀.coeff 0 ≠ 0 := by
    intro h0
    have hpos : 0 < |D.T₁₁.det|⁻¹ * (l2Inner f₀ f₀).re :=
      mul_pos (inv_pos.mpr (abs_pos.mpr D.det_ne_zero)) (l2Inner_unitGaussianSpace_pos p q)
    have : (b₀.coeff 0).re = |D.T₁₁.det|⁻¹ * (l2Inner f₀ f₀).re := by
      rw [leftSmoothInner_coeff, ofFinLat_zero, leftInnerCoeff_zero, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← this, h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hone_mem : (1 : B) ∈ I := by
    simpa [smul_smul, inv_mul_cancel₀ hc_ne] using I.smul_mem (b₀.coeff 0)⁻¹ h1_mem
  have hmul_left : ∀ b : SmoothTorus n (D.γDualFin h), ∀ x ∈ I,
      smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b * x ∈ I := by
    intro b x hx
    have hS : ∀ y ∈ S, smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b * y ∈ I := by
      intro y hy
      refine Submodule.span_induction
        (p := fun y _ ↦ smoothToTwistedGroupCStar (D.isAlt_γDualFin h) b * y ∈ I)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact I.add_mem hu hv)
        (fun c u _ hu ↦ by rw [mul_smul_comm]; exact I.smul_mem c hu) hy
      rintro _ ⟨⟨f, g⟩, rfl⟩
      rw [← map_mul, ← leftSmoothInner_leftSmoothAct]
      exact Submodule.le_topologicalClosure S
        (Submodule.subset_span ⟨(leftSmoothAct h D b f, g), rfl⟩)
    exact (hI_cl.preimage (continuous_const.mul continuous_id)).closure_subset_iff.mpr hS hx
  rw [eq_top_iff]
  intro y _
  exact (denseRange_smoothToTwistedGroupCStar (D.isAlt_γDualFin h)).induction
    (fun _ ⟨b, hb⟩ ↦ by rw [← hb]; simpa using hmul_left b 1 hone_mem) hI_cl y

end Fullness

/-! ### Section 4: `fiberPreImprimitivity`, Strong Morita Equivalence, and Pfaffian $K_0$-Trace -/

section FiberImprimitivityAndTrace

/-- Left module structure on `Space p q` over `smoothSubalgebra (D.isAlt_γDualFin h)`. -/
@[instance_reducible] noncomputable def fiberLeftModule {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) :
    Module (smoothSubalgebra (D.isAlt_γDualFin h)) (Space p q) where
  smul b f := leftSmoothAct h D ((smoothSubalgebraEquiv (D.isAlt_γDualFin h)).symm b) f
  one_smul f := by
    change leftSmoothAct h D ((smoothSubalgebraEquiv _).symm 1) f = f
    rw [map_one, leftSmoothAct_one]
  mul_smul b₁ b₂ f := by
    let e := (smoothSubalgebraEquiv (D.isAlt_γDualFin h)).symm
    change leftSmoothAct h D (e (b₁ * b₂)) f = leftSmoothAct h D (e b₁) (leftSmoothAct h D (e b₂) f)
    rw [map_mul, leftSmoothAct_mul]
  smul_zero b := leftSmoothAct_zero_right h D _
  smul_add b f g := leftSmoothAct_add_right h D _ f g
  add_smul b₁ b₂ f := by
    let e := (smoothSubalgebraEquiv (D.isAlt_γDualFin h)).symm
    change leftSmoothAct h D (e (b₁ + b₂)) f =
      leftSmoothAct h D (e b₁) f + leftSmoothAct h D (e b₂) f
    rw [map_add, leftSmoothAct_add_left]
  zero_smul f := by
    change leftSmoothAct h D ((smoothSubalgebraEquiv _).symm 0) f = 0
    rw [map_zero, leftSmoothAct_zero_left]

/-- Right module structure on `Space p q` over `(smoothSubalgebra (D.isAlt_γFin h))ᵐᵒᵖ`. -/
@[instance_reducible] noncomputable def fiberRightModule {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) :
    Module (smoothSubalgebra (D.isAlt_γFin h))ᵐᵒᵖ (Space p q) where
  smul a f := rightSmoothAct h D f ((smoothSubalgebraEquiv (D.isAlt_γFin h)).symm (unop a))
  one_smul f := by
    change rightSmoothAct h D f ((smoothSubalgebraEquiv _).symm (unop 1)) = f
    rw [unop_one, map_one, rightSmoothAct_one]
  mul_smul a₁ a₂ f := by
    let e := (smoothSubalgebraEquiv (D.isAlt_γFin h)).symm
    change rightSmoothAct h D f (e (unop (a₁ * a₂))) =
      rightSmoothAct h D (rightSmoothAct h D f (e (unop a₂))) (e (unop a₁))
    rw [unop_mul, map_mul, rightSmoothAct_mul]
  smul_zero a := rightSmoothAct_zero_left h D _
  smul_add a f g := rightSmoothAct_add_left h D f g _
  add_smul a₁ a₂ f := by
    let e := (smoothSubalgebraEquiv (D.isAlt_γFin h)).symm
    change rightSmoothAct h D f (e (unop (a₁ + a₂))) =
      rightSmoothAct h D f (e (unop a₁)) + rightSmoothAct h D f (e (unop a₂))
    rw [unop_add, map_add, rightSmoothAct_add_right]
  zero_smul f := by
    change rightSmoothAct h D f ((smoothSubalgebraEquiv _).symm (unop 0)) = 0
    rw [unop_zero, map_zero, rightSmoothAct_zero_right]

/-- **Rieffel–Li fiber pre-imprimitivity bimodule** on `Space p q` over the dense smooth
subalgebras of $B = C^*_r(\mathbb{Z}^n, \omega_{\gamma'})$ and
$A = C^*_r(\mathbb{Z}^n, \omega_\gamma)$. -/
noncomputable def fiberPreImprimitivity {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) :
    PreImprimitivityBimodule
      (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γDualFin h)))
      (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h)))
      (smoothSubalgebra (D.isAlt_γDualFin h))
      (smoothSubalgebra (D.isAlt_γFin h))
      (Space p q) :=
  PreImprimitivityBimodule.mk
    (denseRange_smoothToTwistedGroupCStar (D.isAlt_γDualFin h))
    (denseRange_smoothToTwistedGroupCStar (D.isAlt_γFin h))
    (fiberLeftModule h D)
    (@IsScalarTower.mk ℂ (smoothSubalgebra (D.isAlt_γDualFin h)) (Space p q) _
      (fiberLeftModule h D).toSMul _ fun c b f ↦
      (congrArg (fun x ↦ leftSmoothAct h D x f) (map_smul _ c b)).trans
        (leftSmoothAct_smul_left h D c _ f))
    (fiberRightModule h D)
    (@IsScalarTower.mk ℂ (smoothSubalgebra (D.isAlt_γFin h))ᵐᵒᵖ (Space p q) _
      (fiberRightModule h D).toSMul _ fun c a f ↦
      (congrArg (rightSmoothAct h D f) (map_smul _ c (unop a))).trans
        (rightSmoothAct_smul_right h D c f _))
    (@SMulCommClass.mk (smoothSubalgebra (D.isAlt_γDualFin h))
      (smoothSubalgebra (D.isAlt_γFin h))ᵐᵒᵖ (Space p q)
      (fiberLeftModule h D).toSMul (fiberRightModule h D).toSMul
      fun b a f ↦ leftSmoothAct_rightSmoothAct_comm h D _ f _)
    (fun f g ↦ smoothSubalgebraEquiv (D.isAlt_γDualFin h) (leftSmoothInner h D f g))
    (fun f g ↦ smoothSubalgebraEquiv (D.isAlt_γFin h) (rightSmoothInner h D f g))
    (fun f g z ↦ (congrArg (smoothSubalgebraEquiv (D.isAlt_γDualFin h))
      (leftSmoothInner_add_left h D f g z)).trans (map_add _ _ _))
    (fun b f g ↦ (congrArg (smoothSubalgebraEquiv (D.isAlt_γDualFin h))
      (leftSmoothInner_leftSmoothAct h D _ f g)).trans
      ((map_mul _ _ _).trans (congrArg (· * _) (StarAlgEquiv.apply_symm_apply _ b))))
    (fun c f g ↦ (congrArg (smoothSubalgebraEquiv (D.isAlt_γDualFin h))
      (leftSmoothInner_smul_left_complex h D c f g)).trans (map_smul _ c _))
    (fun f g ↦ (map_star (smoothSubalgebraEquiv (D.isAlt_γDualFin h)) _).symm.trans
      (congrArg (smoothSubalgebraEquiv (D.isAlt_γDualFin h)) (star_leftSmoothInner h D f g)))
    (fun f ↦ leftSmoothInner_self_nonneg h D f)
    (fun f g z ↦ (congrArg (smoothSubalgebraEquiv (D.isAlt_γFin h))
      (rightSmoothInner_add_right h D f g z)).trans (map_add _ _ _))
    (fun a f g ↦ (congrArg (smoothSubalgebraEquiv (D.isAlt_γFin h))
      (rightSmoothInner_rightSmoothAct h D f g _)).trans
      ((map_mul _ _ _).trans (congrArg (_ * ·) (StarAlgEquiv.apply_symm_apply _ a))))
    (fun c f g ↦ (congrArg (smoothSubalgebraEquiv (D.isAlt_γFin h))
      (rightSmoothInner_smul_right_complex h D c f g)).trans (map_smul _ c _))
    (fun f g ↦ (map_star (smoothSubalgebraEquiv (D.isAlt_γFin h)) _).symm.trans
      (congrArg (smoothSubalgebraEquiv (D.isAlt_γFin h)) (star_rightSmoothInner h D f g)))
    (fun f ↦ rightSmoothInner_self_nonneg h D f)
    (fun x y z ↦ (congrArg (fun b ↦ leftSmoothAct h D b z)
      (StarAlgEquiv.symm_apply_apply _ _)).trans
      ((rieffel_assoc h D x y z).trans
        (congrArg (rightSmoothAct h D x) (StarAlgEquiv.symm_apply_apply _ _).symm)))
    (fun b f ↦ by
      have hb : (b : TwistedGroupCStar (Multiplicative (Fin n → ℤ))
            (torusCocycle (D.γDualFin h))) =
          smoothToTwistedGroupCStar (D.isAlt_γDualFin h)
            ((smoothSubalgebraEquiv (D.isAlt_γDualFin h)).symm b) :=
        (congrArg Subtype.val (StarAlgEquiv.apply_symm_apply
          (smoothSubalgebraEquiv (D.isAlt_γDualFin h)) b)).symm
      rw [coe_smoothSubalgebraEquiv, coe_smoothSubalgebraEquiv, hb]
      exact rightSmoothInner_leftSmoothAct_le h D _ f)
    (fun a f ↦ by
      have ha : (a : TwistedGroupCStar (Multiplicative (Fin n → ℤ))
            (torusCocycle (D.γFin h))) =
          smoothToTwistedGroupCStar (D.isAlt_γFin h)
            ((smoothSubalgebraEquiv (D.isAlt_γFin h)).symm a) :=
        (congrArg Subtype.val (StarAlgEquiv.apply_symm_apply
          (smoothSubalgebraEquiv (D.isAlt_γFin h)) a)).symm
      rw [coe_smoothSubalgebraEquiv, coe_smoothSubalgebraEquiv, ha]
      exact leftSmoothInner_rightSmoothAct_le h D _ f)
    (full_right_fiber h D)
    (full_left_fiber h D)

/-- Canonical $K_0$-class $[\mathcal{E}_D]_0 \in K_0(C^*_r(\mathbb{Z}^n, \omega_\gamma))$ of the
completed Rieffel–Li Heisenberg imprimitivity bimodule. -/
noncomputable def fiberK0Class {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    StarProjection.OrderedK0
      (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h))) :=
  ImprimitivityBimodule.k0Class
    (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γDualFin h)))
    (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (D.γFin h)))
    (fiberPreImprimitivity h D).Completion

/-- **Rieffel's $K_0$-trace formula** (in terms of $|\det T_{11}|$):
$K_0(\tau_\gamma)([\mathcal{E}_D]_0) = |\det T_{11}|$. -/
theorem k0TraceHom_fiberK0Class {p q n : ℕ} (h : 2 * p + q = n) (D : SymplecticFrame p q) :
    (twistedGroupTrace_isTracialState (torusCocycle (D.γFin h))).k0TraceHom (fiberK0Class h D) =
      |D.T₁₁.det| := by
  refine (fiberPreImprimitivity h D).k0TraceHom_k0Class
    (twistedGroupTrace_isTracialState (torusCocycle (D.γFin h)))
    (twistedGroupTrace_isTracialState (torusCocycle (D.γDualFin h))) fun f ↦ ?_
  change twistedGroupTrace (torusCocycle (D.γFin h))
      (smoothToTwistedGroupCStar (D.isAlt_γFin h) (rightSmoothInner h D f f)) =
    ((|D.T₁₁.det| : ℝ) : ℂ) * twistedGroupTrace (torusCocycle (D.γDualFin h))
      (smoothToTwistedGroupCStar (D.isAlt_γDualFin h) (leftSmoothInner h D f f))
  rw [twistedGroupTrace_smoothToTwistedGroupCStar, twistedGroupTrace_smoothToTwistedGroupCStar,
    rightSmoothInner_coeff, leftSmoothInner_coeff, ofFinLat_zero]
  exact rightInnerCoeff_zero_eq_det_mul_leftInnerCoeff_zero D f

/-- **Rieffel's $K_0$-trace formula** (in terms of $|\mathrm{pf}(\gamma_{11})|$):
$K_0(\tau_\gamma)([\mathcal{E}_D]_0) = |\mathrm{pf}(\gamma_{11})|$. -/
theorem k0TraceHom_fiberK0Class_abs_pfaffian {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) :
    (twistedGroupTrace_isTracialState (torusCocycle (D.γFin h))).k0TraceHom (fiberK0Class h D) =
      |(D.isAlt.submatrix Sum.inl).pfaffian| := by
  rw [k0TraceHom_fiberK0Class, D.abs_det_T₁₁_eq_abs_pfaffian]

/-- **Rieffel's $K_0$-trace formula** when $\mathrm{pf}(\gamma_{11}) > 0$. -/
theorem k0TraceHom_fiberK0Class_pfaffian {p q n : ℕ} (h : 2 * p + q = n)
    (D : SymplecticFrame p q) (hpf : 0 < (D.isAlt.submatrix Sum.inl).pfaffian) :
    (twistedGroupTrace_isTracialState (torusCocycle (D.γFin h))).k0TraceHom (fiberK0Class h D) =
      (D.isAlt.submatrix Sum.inl).pfaffian := by
  rw [k0TraceHom_fiberK0Class_abs_pfaffian, abs_of_pos hpf]
end FiberImprimitivityAndTrace
end RieffelHeisenberg
end CStarAlgebra
