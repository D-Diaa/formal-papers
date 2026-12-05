module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.PDE.Variational.SubcriticalNemytskii
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.PDE.Variational.DirichletEnergy
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sobolev Mountain Pass Theorem and Variational Elliptic Existence

Using the subcritical Sobolev gradient bounds and `C¹` Nemytskii calculus from
`PaperLib.Analysis.PDE.Variational.SubcriticalNemytskii`, the `(S_+)` monotonicity of the
`p`-Laplacian from `PaperLib.Analysis.PDE.Variational.DirichletEnergy`, and the canonical
energy `TauCeti.PDE.pDirichletEnergy` and pairing `TauCeti.PDE.pLaplacePairing`, this module
establishes the Ambrosetti–Rabinowitz mountain pass existence theorem for `-Δ_p u = f(x, u)` on
bounded open domains, the Nehari manifold characterization of the mountain pass level, and
concrete non-degenerate witnesses for `-Δu = u³` on the unit ball in `ℝ³`.

## Main declarations

* `PDE.Variational.exists_nontrivial_weakSolution_sobolevMountainPass`: mountain pass existence of
  a nontrivial weak solution `u ∈ W1p0 μ Ω p` to `-Δ_p u = f(x, u)`.
* `PDE.Variational.mountainPassLevel_eq_sInf_nehariManifold`: Nehari manifold characterization of
  the mountain pass level for homogeneous power nonlinearities `a(x) |s|^{q-2} s`.
* `PDE.Variational.exists_nontrivial_weakSolution_cubic_unitBall3`,
  `PDE.Variational.mountainPassLevel_eq_sInf_nehariManifold_cubic_unitBall3`: concrete
  non-degenerate witnesses for `-Δu = u³` on `B(0, 1) ⊆ ℝ³`.
-/

public section

open Filter Topology TopologicalSpace Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace Distributions

namespace PDE.Variational

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private noncomputable abbrev wVal {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 μ Ω p) := TauCeti.W1p.value (u : TauCeti.W1p μ Ω p)

private noncomputable abbrev wGrad {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 μ Ω p) := TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)

private theorem value_smul_ae (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ)
    (u : TauCeti.W1p0 μ Ω p) :
    (wVal (c • u) : E → ℝ) =ᵐ[μ.restrict Ω] fun x ↦ c * wVal u x := by
  change TauCeti.W1p.value (c • (u : TauCeti.W1p μ Ω p)) =ᵐ[_] _
  rw [TauCeti.W1p.value_smul]; exact (Lp.coeFn_smul c _).mono fun _ h ↦ h

private theorem nemytskii_toReal_gt_one {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    1 < q.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hq_top).mpr hq1

private theorem fact_one_le_conj_nemytskii {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) := by
  have h1 := nemytskii_toReal_gt_one hq1 hq_top
  exact ⟨ENNReal.ofReal_one ▸
    ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)⟩

private theorem holderTriple_nemytskii {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ENNReal.HolderTriple (ENNReal.ofReal (q.toReal / (q.toReal - 1))) q 1 := by
  have h1 := nemytskii_toReal_gt_one hq1 hq_top; refine ⟨?_⟩
  rw [inv_one, ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)), inv_div,
    show q⁻¹ = ENNReal.ofReal q.toReal⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by linarith),
      ENNReal.ofReal_toReal hq_top], ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (q.toReal - 1) / q.toReal + q.toReal⁻¹ = 1 by field_simp; ring, ENNReal.ofReal_one]

section SobolevMountainPass

private noncomputable abbrev nemytskiiPrimitive (f : E → ℝ → ℝ) (x : E) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, f x t

private theorem mp_memLp_value [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (u : TauCeti.W1p0 μ Ω p) : MemLp (wVal u : E → ℝ) q (μ.restrict Ω) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_value_le_mul_enorm_gradient (μ := μ) Ω hΩ hp_top hq1 hq_top hsub
  exact lt_of_le_of_lt (hC u) (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

private theorem exists_bump_w1p0_of_ball (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : E} {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ (Ω : Set E)) :
    ∃ w : TauCeti.W1p0 μ Ω p, w ≠ 0 ∧ (∀ᵐ x ∂μ.restrict Ω, 0 ≤ wVal w x ∧ wVal w x ≤ 1) ∧
      (∀ᵐ x ∂μ.restrict Ω, x ∈ Metric.ball c (r / 2) → wVal w x = 1) ∧
      (∀ᵐ x ∂μ.restrict Ω, x ∉ Metric.ball c r → wVal w x = 0) := by
  let χ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq ▸ hsub⟩
  let w : TauCeti.W1p0 μ Ω p :=
    ⟨TauCeti.W1p.ofTestFunctionₗ μ Ω p φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hval := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) φ
  refine ⟨w, fun hw0 ↦ ?_, hval.mono fun _ hx ↦ hx ▸ ⟨χ.nonneg, χ.le_one⟩,
    hval.mono fun _ hx hb ↦ hx ▸ χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hb),
    hval.mono fun _ hx hb ↦ hx ▸ χ.zero_of_le_dist (by rwa [Metric.mem_ball, not_lt] at hb)⟩
  have h0 : wVal w =ᵐ[μ.restrict Ω] 0 := by
    dsimp only [wVal]; rw [show (w : TauCeti.W1p μ Ω p) = 0 from congrArg Subtype.val hw0,
      TauCeti.W1p.value_zero]; exact Lp.coeFn_zero ℝ p (μ.restrict Ω)
  have hpos : 0 < μ.restrict Ω (Metric.ball c (r / 2)) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr
      (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall
        (by linarith)).trans hsub))]; exact Metric.measure_ball_pos μ c (by positivity)
  have hae : ∀ᵐ x ∂μ.restrict Ω, x ∉ Metric.ball c (r / 2) := by
    filter_upwards [hval, h0] with x hx1 hx2 hxb; dsimp only [wVal] at hx2
    rw [hx1, show (φ : E → ℝ) x = 1 from
      χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)] at hx2; norm_num at hx2
  exact hpos.ne' (by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem exists_not_mem_span_two_of_linIndep {X : Type*} [AddCommGroup X] [Module ℝ X]
    {b : Fin 3 → X} (hlin : LinearIndependent ℝ b) (v e : X) :
    ∃ z : X, z ∉ Submodule.span ℝ ({v, e} : Set X) := by
  by_contra hmem; push Not at hmem
  choose α β hαβ using fun i : Fin 3 ↦ Submodule.mem_span_pair.mp (hmem (b i))
  have hdep (c₀ c₁ c₂ : ℝ) (hA : c₀ * α 0 + c₁ * α 1 + c₂ * α 2 = 0)
      (hB : c₀ * β 0 + c₁ * β 1 + c₂ * β 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => c₀ | 1 => c₁ | 2 => c₂
    have hsum : ∑ i : Fin 3, c i • b i = 0 := by
      rw [Fin.sum_univ_three]; simp only [c, ← hαβ, smul_add, smul_smul]
      rw [show (c₀ * α 0) • v + (c₀ * β 0) • e + ((c₁ * α 1) • v + (c₁ * β 1) • e) +
          ((c₂ * α 2) • v + (c₂ * β 2) • e) = (c₀ * α 0 + c₁ * α 1 + c₂ * α 2) • v +
          (c₀ * β 0 + c₁ * β 1 + c₂ * β 2) • e by module, hA, hB, zero_smul, zero_smul, add_zero]
    have hz := Fintype.linearIndependent_iff.mp hlin c hsum; exact ⟨hz 0, hz 1, hz 2⟩
  have hd := hdep (α 1 * β 2 - α 2 * β 1) (α 2 * β 0 - α 0 * β 2) (α 0 * β 1 - α 1 * β 0)
    (by ring) (by ring)
  have hα := hdep (α 1) (-α 0) 0 (by ring) (by linarith [hd.2.2])
  have hβ := hdep (β 1) (-β 0) 0 (by linarith [hα.1, hα.2.1]) (by ring)
  exact hlin.ne_zero 0 (by rw [← hαβ 0, show α 0 = 0 by linarith [hα.2.1],
    show β 0 = 0 by linarith [hβ.2.1], zero_smul, zero_smul, add_zero])

private theorem exists_not_mem_span_two [Nontrivial E] (Ω : Opens E)
    (hΩ_ne : (Ω : Set E).Nonempty) {p : ℝ≥0∞} [Fact (1 ≤ p)] (v e : TauCeti.W1p0 μ Ω p) :
    ∃ z : TauCeti.W1p0 μ Ω p, z ∉ Submodule.span ℝ ({v, e} : Set (TauCeti.W1p0 μ Ω p)) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne; obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E); let u₀ : E := (‖y₀‖)⁻¹ • y₀
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
  let r := R / 8; let c : Fin 3 → E := fun i ↦ x₀ + (((i : ℝ) - 1) * (R / 2)) • u₀
  have hc_sub (i : Fin 3) : Metric.closedBall (c i) r ⊆ (Ω : Set E) := fun y hy ↦
    hball_sub (Metric.mem_ball.mpr (by
      have h2 : dist (c i) x₀ ≤ R / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu₀, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (half_pos hR)]; fin_cases i <;> norm_num; linarith
      have hyr : dist y (c i) ≤ R / 8 := Metric.mem_closedBall.mp hy
      linarith [dist_triangle y (c i) x₀]))
  have hc_disj (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (Metric.ball (c i) r) (Metric.ball (c j) r) :=
    disjoint_left.mpr fun y hyi hyj ↦ by
      have htri : dist (c i) (c j) < 2 * r := (dist_triangle (c i) y (c j)).trans_lt
        (by rw [dist_comm (c i) y]; linarith [Metric.mem_ball.mp hyi, Metric.mem_ball.mp hyj])
      have hdist : R / 2 ≤ dist (c i) (c j) := by
        rw [dist_eq_norm, show c i - c j = (((i : ℝ) - (j : ℝ)) * (R / 2)) • u₀ by
            simp only [c, add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring,
          norm_smul, hu₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hR)]
        have hdiff : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
          fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
        nlinarith
      dsimp [r] at htri; linarith
  choose b _ _ hb_one hb_out using fun i ↦
    exists_bump_w1p0_of_ball (μ := μ) Ω (p := p) (by positivity : 0 < r) (hc_sub i)
  refine exists_not_mem_span_two_of_linIndep (b := b) ?_ v e
  rw [Fintype.linearIndependent_iff]; intro α hsum j
  have hval_sum : (0 : E → ℝ) =ᵐ[μ.restrict Ω] fun x ↦ ∑ i : Fin 3, α i * wVal (b i) x := by
    have h0 : wVal (∑ i : Fin 3, α i • b i) =ᵐ[μ.restrict Ω] 0 := by
      rw [hsum]; dsimp only [wVal]; simp only [ZeroMemClass.coe_zero, TauCeti.W1p.value_zero]
      exact Lp.coeFn_zero ℝ p _
    refine h0.symm.trans ?_; dsimp only [wVal]
    rw [show ((∑ i : Fin 3, α i • b i : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) = ∑ i : Fin 3,
      α i • (b i : TauCeti.W1p μ Ω p) by simp [SetLike.val_smul]]
    filter_upwards [TauCeti.W1p.value_finsetSum_ae Finset.univ
        (fun i : Fin 3 ↦ α i • (b i : TauCeti.W1p μ Ω p)),
      ae_all_iff.2 fun i : Fin 3 ↦ value_smul_ae Ω (α i) (b i)] with _ hs hsm
    rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ hsm i
  have hpos : 0 < μ.restrict Ω (Metric.ball (c j) (r / 2)) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr
      ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
        (by dsimp [r]; linarith))).trans (hc_sub j))]
    exact Metric.measure_ball_pos μ (c j) (by positivity)
  by_contra hne; have hae : ∀ᵐ x ∂μ.restrict Ω, x ∉ Metric.ball (c j) (r / 2) := by
    filter_upwards [hval_sum, hb_one j, ae_all_iff.2 hb_out] with x hs hj ho hxj
    have hsum_eq : ∑ i : Fin 3, α i * wVal (b i) x = α j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ho i (disjoint_left.mp
          (hc_disj j i hij.symm) ((Metric.ball_subset_ball (by dsimp [r]; linarith)) hxj)),
          mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h), hj hxj, mul_one]
    rw [hsum_eq, Pi.zero_apply] at hs; exact hne hs.symm
  exact hpos.ne' (by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem nemytskiiPrimitive_ge_of_ar {f : E → ℝ → ℝ} {x : E} (hf : Continuous (f x))
    {ν R c₁ : ℝ} (hR : 0 < R) (hc₁ : c₁ ≤ nemytskiiPrimitive f x R)
    (har : ∀ s : ℝ, R ≤ s → 0 ≤ nemytskiiPrimitive f x s ∧ ν * nemytskiiPrimitive f x s ≤ s * f x s)
    {s : ℝ} (hs : R ≤ s) : (c₁ / R ^ ν) * s ^ ν ≤ nemytskiiPrimitive f x s := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-ν) * nemytskiiPrimitive f x t
  have hderiv (t : ℝ) (ht : t ∈ Set.Ici R) :
      HasDerivAt g (t ^ (-ν - 1) * (t * f x t - ν * nemytskiiPrimitive f x t)) t := by
    have ht0 : 0 < t := lt_of_lt_of_le hR ht
    convert (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).mul
      (hasDerivAt_intervalIntegral_zero hf t) using 1
    rw [show t ^ (-ν) = t ^ (-ν - 1) * t by rw [← Real.rpow_add_one ht0.ne']; ring_nf]; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici R)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hR (interior_subset ht)).le _)
      (sub_nonneg.mpr (har t (interior_subset ht)).2))
  have h1 := mul_le_mul_of_nonneg_right (hmono Set.self_mem_Ici hs hs)
    (Real.rpow_nonneg (lt_of_lt_of_le hR hs).le ν)
  rw [show (R ^ (-ν) * nemytskiiPrimitive f x R) * s ^ ν = nemytskiiPrimitive f x R /
        R ^ ν * s ^ ν by rw [Real.rpow_neg hR.le, div_eq_mul_inv]; ring,
    show (s ^ (-ν) * nemytskiiPrimitive f x s) * s ^ ν = nemytskiiPrimitive f x s by
      rw [mul_assoc, mul_comm (nemytskiiPrimitive f x s), ← mul_assoc,
        ← Real.rpow_add (lt_of_lt_of_le hR hs), neg_add_cancel, Real.rpow_zero, one_mul]] at h1
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc₁
    (Real.rpow_nonneg hR.le ν)) (Real.rpow_nonneg (lt_of_lt_of_le hR hs).le ν)).trans h1

private theorem mp_conj_fact {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hq_top : q ≠ ∞) :
    Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) :=
  fact_one_le_conj_nemytskii (lt_of_le_of_lt (Fact.out : 1 ≤ p) hpq) hq_top

omit [BorelSpace E] in
private theorem isFiniteMeasure_restrict_of_bdd (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) : IsFiniteMeasure (μ.restrict Ω) :=
  MeasureTheory.isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne

omit [BorelSpace E] in
private theorem mp_memLp_const (Ω : Opens E) (hΩ_bdd : Bornology.IsBounded (Ω : Set E))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hq_top : q ≠ ∞) {C₀ : ℝ} :
    have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd
    have : Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) := mp_conj_fact hpq hq_top
    MemLp (fun _ : E ↦ C₀) (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω) := by
  have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd; exact memLp_const C₀

private theorem integrable_nemytskiiPrimitive_const [Nontrivial E] (Ω : Opens E)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hpq : p < q) (hq_top : q ≠ ∞)
    (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) (f : E → ℝ → ℝ)
    (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω))
    (hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x)) {C₀ C₁ : ℝ}
    (hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ C₀ + C₁ * |s| ^ (q.toReal - 1))
    (u : TauCeti.W1p0 μ Ω p) :
    Integrable (fun x ↦ nemytskiiPrimitive f x (wVal u x)) (μ.restrict Ω) := by
  have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd; have hq1 : 1 < q := lt_of_le_of_lt
    (Fact.out : 1 ≤ p) hpq; have h1q := nemytskii_toReal_gt_one hq1 hq_top
  have := mp_conj_fact hpq hq_top; have := holderTriple_nemytskii hq1 hq_top
  have hv := mp_memLp_value Ω hΩ_bdd hp_top hq1.le hq_top hsub u
  exact (((mp_memLp_const (μ := μ) Ω hΩ_bdd hpq hq_top (C₀ := C₀)).integrable_mul hv.norm).add
    ((hv.integrable_norm_rpow (zero_lt_one.trans hq1).ne' hq_top).const_mul (C₁ / q.toReal))).mono'
    (hv.aestronglyMeasurable.apply_of_forall_of_continuousAt
      (aestronglyMeasurable_intervalIntegral_zero hf_meas hf_cont)
      (hf_cont.mono fun _ h ↦ (hasDerivAt_intervalIntegral_zero h _).continuousAt))
    (by filter_upwards [hf_cont, hf_growth] with _ hfx hgx
        exact (Real.norm_eq_abs _).symm ▸ abs_intervalIntegral_zero_le hfx h1q (fun t _ ↦ hgx t))

private theorem pDirichletEnergy_smul (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (t : ℝ) (u : TauCeti.W1p0 μ Ω p) :
    TauCeti.PDE.pDirichletEnergy ((t • u : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) =
      |t| ^ p.toReal * TauCeti.PDE.pDirichletEnergy (u : TauCeti.W1p μ Ω p) := by
  rw [TauCeti.PDE.pDirichletEnergy_def, TauCeti.PDE.pDirichletEnergy_def]
  change ‖TauCeti.W1p.gradient (t • (u : TauCeti.W1p μ Ω p))‖ ^ p.toReal / p.toReal = _
  rw [TauCeti.W1p.gradient_smul, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg t) (norm_nonneg _)]; ring

section MPInner

variable [Nontrivial E] (Ω : Opens E) (hΩ_bdd : Bornology.IsBounded (Ω : Set E))
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
  (hpq : p < q) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
  (f : E → ℝ → ℝ) (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω))
  (hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x)) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ C₀ + C₁ * |s| ^ (q.toReal - 1))

include hΩ_bdd hp hp_top hpq hq_top hsub hf_meas hf_cont hC₀ hC₁ hf_growth
omit hC₀ in
private theorem mp_contDiff_and_fderiv :
    have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd; have hq1 : 1 < q := hp.trans hpq
    have : Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) := mp_conj_fact hpq hq_top
    ContDiff ℝ 1 (fun v : TauCeti.W1p0 μ Ω p ↦
      TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v) ∧
    ∀ v, fderiv ℝ (fun v : TauCeti.W1p0 μ Ω p ↦
      TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v) v =
      pLaplacePairingW1p0L μ Ω hp hp_top v - nemytskiiDeriv μ Ω hΩ_bdd hp_top hq1 hq_top hsub
        f hf_meas hf_cont (mp_memLp_const (μ := μ) Ω hΩ_bdd hpq hq_top) hf_growth v := by
  have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd; have hq1 : 1 < q := hp.trans hpq
  have := mp_conj_fact hpq hq_top; have ha := mp_memLp_const (μ := μ) Ω hΩ_bdd hpq hq_top (C₀ := C₀)
  refine ⟨(contDiff_pDirichletEnergy_w1p0 Ω hp hp_top).sub (contDiff_nemytskiiPotential Ω hΩ_bdd
    hp_top hq1 hq_top hsub f hf_meas hf_cont ha hC₁ hf_growth), fun v ↦
      ((hasFDerivAt_pDirichletEnergy_w1p0 Ω hp hp_top v).sub (hasFDerivAt_nemytskiiPotential Ω
        hΩ_bdd hp_top hq1 hq_top hsub f hf_meas hf_cont ha hC₁ hf_growth v)).fderiv⟩

private theorem norm_w1p0_bounded_of_isPalaisSmaleSeq {ν R : ℝ} (hν : p.toReal < ν) (hR : 0 ≤ R)
    (hAR : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, R ≤ |s| →
      0 ≤ nemytskiiPrimitive f x s ∧ ν * nemytskiiPrimitive f x s ≤ s * f x s)
    {c : ℝ} {u : ℕ → TauCeti.W1p0 μ Ω p} (hps : TauCeti.IsPalaisSmaleSeqAt
      (fun v : TauCeti.W1p0 μ Ω p ↦
        TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v) c u) :
    Bornology.IsBounded (range u) := by
  have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd; have hq1 : 1 < q := hp.trans hpq
  have h1p := nemytskii_toReal_gt_one hp hp_top; have h1q := nemytskii_toReal_gt_one hq1 hq_top
  have := mp_conj_fact hpq hq_top; have ha := mp_memLp_const (μ := μ) Ω hΩ_bdd hpq hq_top (C₀ := C₀)
  let Φ : TauCeti.W1p0 μ Ω p → ℝ := fun v ↦
    TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v
  have hderiv :=
    (mp_contDiff_and_fderiv Ω hΩ_bdd hp hp_top hpq hq_top hsub f hf_meas hf_cont hC₁ hf_growth).2
  obtain ⟨K_P, hK_P, hpoincare⟩ := exists_norm_w1p0_le_mul_norm_gradient (μ := μ) Ω hΩ_bdd hp_top
  let κ := 1 / p.toReal - 1 / ν
  have hκ : 0 < κ := sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hν)
  have hν0 : 0 < ν := lt_trans (by linarith) hν; let ε_PS := (κ * ν) / (2 * K_P)
  have hε_PS : 0 < ε_PS := div_pos (mul_pos hκ hν0) (mul_pos two_pos hK_P)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hps.1 1 one_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hps.2 ε_PS hε_PS
  let M_R :=
    (1 / ν) * (R * (C₀ + C₁ * R ^ (q.toReal - 1))) + (C₀ * R + (C₁ / q.toReal) * R ^ q.toReal)
  let B := max 1 (((|c| + 1 + M_R * μ.real Ω) / (κ / 2)) ^ p.toReal⁻¹)
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max (K_P * B) (Finset.sup'
    (Finset.range (max N₁ N₂ + 1)) ⟨0, by simp⟩ fun n ↦ ‖u n‖), ?_⟩
  rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; by_cases hn : n < max N₁ N₂ + 1
  · exact (Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · push Not at hn; have hΦ_le : Φ (u n) ≤ |c| + 1 := by
      have h := Real.dist_eq (Φ (u n)) c ▸ hN₁ n (le_trans (le_max_left _ _) (Nat.le_of_succ_le hn))
      linarith [le_abs_self c, (abs_lt.mp h).2]
    have hD_le : ‖fderiv ℝ Φ (u n)‖ ≤ ε_PS := by
      have h := hN₂ n (le_trans (le_max_right _ _) (Nat.le_of_succ_le hn))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h; exact h.le
    have hD_eval : -(1 / ν) * fderiv ℝ Φ (u n) (u n) ≤ (κ / 2) * ‖wGrad (u n)‖ := by
      have h1 := ((fderiv ℝ Φ (u n)).le_opNorm (u n)).trans (mul_le_mul hD_le
        (hpoincare (u n)) (norm_nonneg _) hε_PS.le)
      rw [neg_mul, ← mul_neg]; refine (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h1)
        (by positivity)).trans_eq ?_
      change (1 / ν) * (ε_PS * (K_P * ‖wGrad (u n)‖)) = (κ / 2) * ‖wGrad (u n)‖
      dsimp only [ε_PS]; field_simp
    have hint1 : Integrable (fun x ↦ wVal (u n) x * f x (wVal (u n) x)) (μ.restrict Ω) :=
      (integrable_nemytskii_mul Ω hΩ_bdd hp_top hq1 hq_top hsub hf_meas hf_cont ha
        hf_growth (u n) (u n)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hint2 := integrable_nemytskiiPrimitive_const Ω hΩ_bdd hp_top hpq hq_top hsub f hf_meas
      hf_cont hf_growth (u n)
    have hdiff_id : Φ (u n) - (1 / ν) * fderiv ℝ Φ (u n) (u n) =
        κ * ‖wGrad (u n)‖ ^ p.toReal + ∫ x in Ω,
          ((1 / ν) * (wVal (u n) x * f x (wVal (u n) x)) -
            nemytskiiPrimitive f x (wVal (u n) x)) ∂μ := by
      dsimp only [Φ, κ]; rw [hderiv, sub_apply, TauCeti.PDE.pDirichletEnergy_def,
        pLaplacePairingW1p0L_apply, TauCeti.PDE.pLaplacePairing_self hp hp_top,
          nemytskiiDeriv_apply,
        nemytskiiPotential_def,
        show (∫ x in Ω, f x (wVal (u n) x) * wVal (u n) x ∂μ) = ∫ x in Ω, wVal (u n) x * f x
          (wVal (u n) x) ∂μ from integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _),
        integral_sub (hint1.const_mul _) hint2, integral_const_mul]; dsimp only [wVal, wGrad]; ring
    have hint_ge : -(M_R * μ.real Ω) ≤ ∫ x in Ω,
        ((1 / ν) * (wVal (u n) x * f x (wVal (u n) x)) -
          nemytskiiPrimitive f x (wVal (u n) x)) ∂μ := by
      refine le_trans (by rw [setIntegral_const, smul_eq_mul]; ring_nf; rfl)
        (integral_mono_ae (integrable_const (-M_R)) ((hint1.const_mul _).sub hint2) ?_)
      filter_upwards [hf_cont, hf_growth, hAR] with x hfx hgx harx; set s := wVal (u n) x
      by_cases hs : R ≤ |s|
      · have h := mul_le_mul_of_nonneg_left (harx s hs).2 (by positivity : 0 ≤ 1 / ν)
        rw [← mul_assoc, one_div_mul_cancel (by linarith), one_mul] at h
        linarith [show 0 ≤ M_R by positivity]
      · push Not at hs; have h1 : |s * f x s| ≤ R * (C₀ + C₁ * R ^ (q.toReal - 1)) := by
          rw [abs_mul]; exact mul_le_mul hs.le ((hgx s).trans (by gcongr)) (abs_nonneg _) hR
        have h2 : |nemytskiiPrimitive f x s| ≤ C₀ * R + (C₁ / q.toReal) * R ^ q.toReal :=
          (abs_intervalIntegral_zero_le hfx h1q (fun t _ ↦ hgx t)).trans (by gcongr)
        have hsub_le : |(1 / ν) * (s * f x s) - nemytskiiPrimitive f x s| ≤ M_R :=
          (abs_sub _ _).trans (by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ν)]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2)
        linarith [(abs_le.mp hsub_le).1]
    have hgrad_le : ‖wGrad (u n)‖ ≤ B := by
      by_cases hg1 : ‖wGrad (u n)‖ ≤ 1
      · exact hg1.trans (le_max_left _ _)
      · have hpow := Real.self_le_rpow_of_one_le (not_le.mp hg1).le h1p.le
        have hstep : ‖wGrad (u n)‖ ^ p.toReal ≤ (|c| + 1 + M_R * μ.real Ω) / (κ / 2) :=
          (le_div_iff₀ (by positivity : 0 < κ / 2)).mpr (by
            have hsum := add_le_add hΦ_le hD_eval; linarith [hdiff_id, hint_ge,
              mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ κ / 2)])
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hstep
          (by positivity : 0 ≤ p.toReal⁻¹)
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ (by linarith), Real.rpow_one] at hroot
        exact hroot.trans (le_max_right _ _)
    exact ((hpoincare (u n)).trans
      (mul_le_mul_of_nonneg_left hgrad_le hK_P.le)).trans (le_max_left _ _)

private theorem isPalaisSmale_sobolevMountainPass {ν R : ℝ} (hν : p.toReal < ν) (hR : 0 ≤ R)
    (hAR : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, R ≤ |s| →
      0 ≤ nemytskiiPrimitive f x s ∧ ν * nemytskiiPrimitive f x s ≤ s * f x s) (c : ℝ) :
    TauCeti.IsPalaisSmaleAt (fun v : TauCeti.W1p0 μ Ω p ↦
      TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v) c := by
  have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd; have hq1 : 1 < q := hp.trans hpq
  have := mp_conj_fact hpq hq_top; have ha := mp_memLp_const (μ := μ) Ω hΩ_bdd hpq hq_top (C₀ := C₀)
  let G := nemytskiiDeriv μ Ω hΩ_bdd hp_top hq1 hq_top hsub f hf_meas hf_cont ha hf_growth
  have hderiv := (mp_contDiff_and_fderiv Ω hΩ_bdd hp hp_top hpq hq_top hsub f hf_meas hf_cont
    hC₁ hf_growth).2
  intro u hps; have hbdd := norm_w1p0_bounded_of_isPalaisSmaleSeq Ω hΩ_bdd hp hp_top hpq hq_top
    hsub f hf_meas hf_cont hC₀ hC₁ hf_growth hν hR hAR hps
  obtain ⟨u₀, φ, hφ, hw⟩ := exists_subseq_tendsto_toWeakSpace_w1p0 Ω hp hp_top hbdd
  refine ⟨u₀, φ, hφ, ?_⟩
  have hnem_lim := tendsto_nemytskiiDeriv_of_tendsto_toWeakSpace Ω hΩ_bdd hp_top hq1 hq_top hsub f
    hf_meas hf_cont ha hC₁ hf_growth hw; obtain ⟨M, hM⟩ := hbdd.subset_closedBall u₀
  have hsub_bdd (k : ℕ) : ‖u (φ k) - u₀‖ ≤ M := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hM (mem_range_self (φ k))
  have hsq {T : ℕ → StrongDual ℝ (TauCeti.W1p0 μ Ω p)} (hT : Tendsto (fun k ↦ ‖T k‖) atTop (𝓝 0)) :
      Tendsto (fun k ↦ T k (u (φ k) - u₀)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ((T k).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hsub_bdd k) (norm_nonneg _)))
      (by simpa using hT.mul_const M))
  have ht1 : Tendsto (fun k ↦ G u₀ (u (φ k) - u₀)) atTop (𝓝 0) := by
    simpa [map_sub] using
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (G u₀)).sub_const (G u₀ u₀)
  have ht2 : Tendsto (fun k ↦ G (u (φ k)) (u (φ k) - u₀)) atTop (𝓝 0) := by
    have hA := hsq (T := fun k ↦ G (u (φ k)) - G u₀) (tendsto_iff_norm_sub_tendsto_zero.mp hnem_lim)
    simpa only [sub_apply, sub_add_cancel, add_zero] using hA.add ht1
  have hdir_lim : Tendsto (fun k ↦ TauCeti.PDE.pLaplacePairing (u (φ k) : TauCeti.W1p μ Ω p)
      ((u (φ k) - u₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦
        pLaplacePairingW1p0L μ Ω hp hp_top (u (φ k)) (u (φ k) - u₀)) atTop (𝓝 0) := by
      dsimp only [G] at ht2
      simpa only [hderiv, sub_apply, sub_add_cancel, add_zero] using
        (hsq (hps.2.comp hφ.tendsto_atTop)).add ht2
    simpa only [pLaplacePairingW1p0L_apply] using h1
  exact tendsto_of_tendsto_toWeakSpace_of_limsup_pLaplacePairing_le_zero Ω hΩ_bdd hp hp_top hw
    hdir_lim.limsup_eq.le

private theorem exists_sphere_barrier_sobolevMountainPass
    (hf_zero : ∀ ε > 0, ∃ δ > 0, ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ,
      |s| ≤ δ → |f x s| ≤ ε * |s| ^ (p.toReal - 1)) :
    ∃ ρ > 0, ∃ α > 0, ∀ u : TauCeti.W1p0 μ Ω p, 0 < ‖u‖ → ‖u‖ ≤ ρ →
      (α / ρ ^ p.toReal) * ‖u‖ ^ p.toReal ≤
        TauCeti.PDE.pDirichletEnergy (u : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f u := by
  have h1p := nemytskii_toReal_gt_one hp hp_top; have hq1 : 1 < q := hp.trans hpq
  have h1q := nemytskii_toReal_gt_one hq1 hq_top; have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq
  obtain ⟨K_P, hK_P, hpoincare⟩ := exists_norm_w1p0_le_mul_norm_gradient (μ := μ) Ω hΩ_bdd hp_top
  let c_E := 1 / (p.toReal * K_P ^ p.toReal)
  have hc_E : 0 < c_E := by positivity
  let C_p : ℝ := 1; have hC_p : 0 ≤ C_p := zero_le_one
  have : Fact (1 ≤ q) := ⟨(Fact.out : 1 ≤ p).trans hpq.le⟩
  obtain ⟨C_q_nn, hC_q_bound⟩ :=
    exists_eLpNorm_value_le_mul_enorm_gradient (μ := μ) Ω hΩ_bdd hp_top hq1.le hq_top hsub
  let C_q : ℝ := (C_q_nn : ℝ); have hC_q : 0 ≤ C_q := C_q_nn.coe_nonneg
  let ε₀ := (c_E * p.toReal) / (2 * (C_p ^ p.toReal + 1))
  obtain ⟨δ, hδ, hδ_bound⟩ := hf_zero ε₀ (by positivity)
  let M₀ := C₀ / δ ^ (q.toReal - 1) + C₁ / q.toReal; have hM₀ : 0 ≤ M₀ := by positivity
  have hF_bound : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ,
      nemytskiiPrimitive f x s ≤ (ε₀ / p.toReal) * |s| ^ p.toReal + M₀ * |s| ^ q.toReal := by
    filter_upwards [hf_cont, hf_growth, hδ_bound] with x hfx hgx hzx s; by_cases hs : |s| ≤ δ
    · have h1 := abs_intervalIntegral_zero_le hfx h1p (a := 0)
        (fun t ht ↦ by rw [zero_add]; exact hzx t (ht.trans hs)); rw [zero_mul, zero_add] at h1
      exact (le_abs_self _).trans (h1.trans (le_add_of_nonneg_right (by positivity)))
    · push Not at hs
      have h1 := abs_intervalIntegral_zero_le hfx h1q (a := C₀) (fun t _ ↦ hgx t) (s := s)
      have hC0_le : C₀ * |s| ≤ (C₀ / δ ^ (q.toReal - 1)) * |s| ^ q.toReal := by
        have hp1 := mul_le_mul_of_nonneg_left (Real.one_le_rpow ((one_le_div hδ).mpr hs.le)
          (by linarith : 0 ≤ q.toReal - 1)) (by positivity : 0 ≤ C₀ * |s|)
        rw [mul_one, Real.div_rpow (abs_nonneg _) hδ.le, show C₀ * |s| * (|s| ^ (q.toReal - 1) /
          δ ^ (q.toReal - 1)) = (C₀ / δ ^ (q.toReal - 1)) * (|s| ^ (q.toReal - 1) * |s|) by ring,
          ← Real.rpow_add_one (lt_trans hδ hs).ne', sub_add_cancel] at hp1; exact hp1
      refine (le_abs_self _).trans (h1.trans (le_add_of_nonneg_of_le (by positivity) ?_))
      dsimp [M₀]; linarith [add_mul (C₀ / δ ^ (q.toReal - 1)) (C₁ / q.toReal) (|s| ^ q.toReal)]
  let ρ := min 1 ((c_E / (4 * (M₀ * C_q ^ q.toReal + 1))) ^ (q.toReal - p.toReal)⁻¹)
  let α := (c_E / 4) * ρ ^ p.toReal
  refine ⟨ρ, lt_min zero_lt_one (by positivity), α, by positivity, fun u hu_pos hu_le ↦ ?_⟩
  have hF_int := integrable_nemytskiiPrimitive_const Ω hΩ_bdd hp_top hpq hq_top hsub
    f hf_meas hf_cont hf_growth u
  have hP_int := (MemLp.integrable_norm_rpow (Lp.memLp (wVal u)) hp0 hp_top).const_mul
    (ε₀ / p.toReal)
  have hv_q := mp_memLp_value Ω hΩ_bdd hp_top hq1.le hq_top hsub u
  have hQ_int := (MemLp.integrable_norm_rpow hv_q hq0 hq_top).const_mul M₀
  let Su : Lp ℝ q (μ.restrict Ω) := hv_q.toLp (wVal u)
  have hnem_le : nemytskiiPotential μ Ω p f u ≤ (ε₀ / p.toReal) * ‖wVal u‖ ^ p.toReal +
      M₀ * ‖Su‖ ^ q.toReal := by
    rw [nemytskiiPotential_def]
    have hmono := integral_mono_ae hF_int (hP_int.add hQ_int) (hF_bound.mono fun _ hx ↦ hx _)
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hP_int hQ_int, integral_const_mul, integral_const_mul] at hmono
    rwa [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top _,
      show (∫ x in Ω, ‖wVal u x‖ ^ q.toReal ∂μ) = ‖Su‖ ^ q.toReal by
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top Su]
        exact integral_congr_ae (hv_q.coeFn_toLp.mono
          fun _ hx ↦ by dsimp only [wVal]; rw [hx])] at hmono
  have hvp_le : ‖wVal u‖ ≤ C_p * ‖u‖ := by
    dsimp only [C_p]; rw [one_mul, ← toReal_eNorm (wVal u), ← toReal_eNorm u]
    exact ENNReal.toReal_mono eNorm_ne_top (TauCeti.W1p.enorm_value_le _)
  have hvq_le : ‖Su‖ ≤ C_q * ‖u‖ := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_q (norm_nonneg u)) ?_
    rw [ENNReal.ofReal_mul hC_q, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    exact (hC_q_bound u).trans (by gcongr; exact TauCeti.W1p.enorm_gradient_le _)
  have hdir_ge : c_E * ‖u‖ ^ p.toReal ≤ TauCeti.PDE.pDirichletEnergy (u : TauCeti.W1p μ Ω p) := by
    rw [TauCeti.PDE.pDirichletEnergy_def]; have h1 := Real.rpow_le_rpow (norm_nonneg _)
      (hpoincare u) (by linarith : 0 ≤ p.toReal)
    rw [Real.mul_rpow hK_P.le (norm_nonneg _)] at h1
    exact (mul_le_mul_of_nonneg_left h1 hc_E.le).trans_eq (by dsimp [c_E]; field_simp)
  have hdiv1 {x : ℝ} (hx : 0 ≤ x) : x / (x + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hterm1 : (ε₀ / p.toReal) * ‖wVal u‖ ^ p.toReal ≤ (c_E / 2) * ‖u‖ ^ p.toReal := by
    have h1 : (ε₀ / p.toReal) * ‖wVal u‖ ^ p.toReal ≤
        (c_E / 2) * (C_p ^ p.toReal / (C_p ^ p.toReal + 1)) * ‖u‖ ^ p.toReal :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hvp_le (by linarith : 0 ≤ p.toReal))
        (by positivity)).trans_eq (by
          rw [Real.mul_rpow hC_p (norm_nonneg _)]; dsimp [ε₀, C_p]; field_simp)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (hdiv1 (by positivity))) (by positivity))
  have hterm2 : M₀ * ‖Su‖ ^ q.toReal ≤ (c_E / 4) * ‖u‖ ^ p.toReal := by
    have hpow_le : ‖u‖ ^ (q.toReal - p.toReal) ≤ c_E / (4 * (M₀ * C_q ^ q.toReal + 1)) := by
      have h1 := Real.rpow_le_rpow hu_pos.le (hu_le.trans (min_le_right _ _))
        (by linarith : 0 ≤ q.toReal - p.toReal)
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one] at h1
    have h1 : M₀ * ‖Su‖ ^ q.toReal ≤
        (c_E / 4) * (M₀ * C_q ^ q.toReal / (M₀ * C_q ^ q.toReal + 1)) * ‖u‖ ^ p.toReal := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hvq_le (by linarith))
        hM₀).trans ?_
      rw [Real.mul_rpow hC_q (norm_nonneg _), show ‖u‖ ^ q.toReal = ‖u‖ ^ (q.toReal - p.toReal) *
          ‖u‖ ^ p.toReal by rw [← Real.rpow_add hu_pos]; ring_nf, show M₀ * (C_q ^ q.toReal *
          (‖u‖ ^ (q.toReal - p.toReal) * ‖u‖ ^ p.toReal)) = (M₀ * C_q ^ q.toReal) *
          ‖u‖ ^ (q.toReal - p.toReal) * ‖u‖ ^ p.toReal by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        (by positivity)).trans_eq (by field_simp)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (hdiv1 (by positivity))) (by positivity))
  have hρ0 : 0 < ρ := hu_pos.trans_le hu_le
  rw [show α / ρ ^ p.toReal = c_E / 4 by dsimp [α]; field_simp]; linarith

private theorem exists_mountainPassGeometry_sobolev (hΩ_ne : (Ω : Set E).Nonempty)
    (hf_zero : ∀ ε > 0, ∃ δ > 0, ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ,
      |s| ≤ δ → |f x s| ≤ ε * |s| ^ (p.toReal - 1))
    (hAR : ∃ ν R c₁ : ℝ, p.toReal < ν ∧ 0 < R ∧ 0 < c₁ ∧
      ∀ᵐ x ∂μ.restrict Ω, c₁ ≤ nemytskiiPrimitive f x R ∧ ∀ s : ℝ, R ≤ |s| →
        0 ≤ nemytskiiPrimitive f x s ∧ ν * nemytskiiPrimitive f x s ≤ s * f x s) :
    ∃ (e : TauCeti.W1p0 μ Ω p) (ρ α : ℝ), TauCeti.HasMountainPassGeometry
      (fun v : TauCeti.W1p0 μ Ω p ↦
        TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) -
          nemytskiiPotential μ Ω p f v) e ρ α := by
  have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd
  have hq1 : 1 < q := hp.trans hpq; have h1q := nemytskii_toReal_gt_one hq1 hq_top
  obtain ⟨ρ, hρ, α, hα, hbar⟩ := exists_sphere_barrier_sobolevMountainPass Ω hΩ_bdd hp hp_top
    hpq hq_top hsub f hf_meas hf_cont hC₀ hC₁ hf_growth hf_zero
  obtain ⟨ν, R, c₁, hν, hR, hc₁, hAR'⟩ := hAR; obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hclosed_sub : Metric.closedBall x₀ (r₀ / 2) ⊆ (Ω : Set E) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball_sub
  obtain ⟨w₀, hw₀_ne, hw₀_Icc, hw₀_one, _⟩ :=
    exists_bump_w1p0_of_ball (μ := μ) Ω (p := p) (by positivity : 0 < r₀ / 2) hclosed_sub
  have hsub_b : Metric.ball x₀ (r₀ / 4) ⊆ (Ω : Set E) := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hclosed_sub)
  let Φ : TauCeti.W1p0 μ Ω p → ℝ := fun v ↦
    TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v
  let M₀ := C₀ * R + (C₁ / q.toReal) * R ^ q.toReal
  let C_ar := (c₁ / R ^ ν) * μ.real (Metric.ball x₀ (r₀ / 4)); let M_R := M₀ * μ.real Ω
  let E_w := TauCeti.PDE.pDirichletEnergy (w₀ : TauCeti.W1p μ Ω p)
  have hΦ_scale (t : ℝ) (ht : R ≤ t) : Φ (t • w₀) ≤ E_w * t ^ p.toReal - C_ar * t ^ ν + M_R := by
    have ht0 : 0 < t := lt_of_lt_of_le hR ht
    have hdir_t : TauCeti.PDE.pDirichletEnergy (t • (w₀ : TauCeti.W1p μ Ω p)) =
        E_w * t ^ p.toReal := by
      have hsm : ((t • w₀ : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) =
          t • (w₀ : TauCeti.W1p μ Ω p) := rfl
      rw [← hsm, pDirichletEnergy_smul Ω, abs_of_pos ht0, mul_comm]
    let g_low : E → ℝ := indicator (Metric.ball x₀ (r₀ / 4)) (fun _ ↦ (c₁ / R ^ ν) * t ^ ν) -
      fun _ ↦ M₀
    have hg1 : Integrable (indicator (Metric.ball x₀ (r₀ / 4))
        fun _ ↦ (c₁ / R ^ ν) * t ^ ν) (μ.restrict Ω) :=
      (integrableOn_const (measure_ne_top (μ.restrict Ω) _)).integrable_indicator measurableSet_ball
    have hg_int : Integrable g_low (μ.restrict Ω) := hg1.sub (integrable_const _)
    have hnem_low : C_ar * t ^ ν - M_R ≤ nemytskiiPotential μ Ω p f (t • w₀) := by
      rw [nemytskiiPotential_def]; refine le_trans (by
        dsimp only [g_low, Pi.sub_apply]
        rw [integral_sub hg1 (integrable_const _), setIntegral_indicator measurableSet_ball,
          setIntegral_const, inter_eq_right.mpr hsub_b,
          setIntegral_const, smul_eq_mul, smul_eq_mul]; dsimp [C_ar, M_R]; ring_nf; rfl)
        (integral_mono_ae hg_int (integrable_nemytskiiPrimitive_const Ω hΩ_bdd hp_top hpq hq_top
          hsub f hf_meas hf_cont hf_growth (t • w₀)) ?_)
      filter_upwards [value_smul_ae Ω t w₀, hf_cont, hf_growth, hAR', hw₀_Icc, hw₀_one] with
        x hsmx hfx hgx harx hIcc hone
      rw [hsmx]; set y := t * wVal w₀ x; have hy0 : 0 ≤ y := mul_nonneg ht0.le hIcc.1
      have hlow_all : -M₀ ≤ nemytskiiPrimitive f x y := by
        by_cases hyR : R ≤ y
        · linarith [(harx.2 y (by rwa [abs_of_nonneg hy0])).1, show 0 ≤ M₀ by positivity]
        · have hyR' : |y| ≤ R := by rw [abs_of_nonneg hy0]; exact (not_le.mp hyR).le
          have habs : |nemytskiiPrimitive f x y| ≤ C₀ * R + (C₁ / q.toReal) * R ^ q.toReal :=
            (abs_intervalIntegral_zero_le hfx h1q (fun z _ ↦ hgx z) (s := y)).trans (by gcongr)
          dsimp only [M₀]; linarith [(abs_le.mp habs).1]
      dsimp [g_low, Pi.sub_apply]; by_cases hxb : x ∈ Metric.ball x₀ (r₀ / 4)
      · have hy_eq : y = t := by
          dsimp [y]; rw [hone (by rwa [show r₀ / 2 / 2 = r₀ / 4 by ring]), mul_one]
        have hpos_ar := nemytskiiPrimitive_ge_of_ar hfx hR harx.1 (fun s hs ↦
          harx.2 s (by rw [abs_of_nonneg (lt_of_lt_of_le hR hs).le]; exact hs)) (hy_eq ▸ ht)
        rw [hy_eq] at hpos_ar; rw [indicator_of_mem hxb, hy_eq]
        linarith [show 0 ≤ M₀ by positivity]
      · rw [indicator_of_notMem hxb, zero_sub]; exact hlow_all
    dsimp [Φ]; linarith
  have hC_ar : 0 < C_ar := mul_pos (by positivity) (ENNReal.toReal_pos
    (Metric.measure_ball_pos μ x₀ (by positivity)).ne' measure_ball_lt_top.ne)
  have hE_w : 0 ≤ E_w := TauCeti.PDE.pDirichletEnergy_nonneg _
  have hM_R : 0 ≤ M_R := by positivity
  let t₁ := max (max R ((ρ + 1) / ‖w₀‖)) (max 1 (((E_w + M_R) / C_ar) ^ (ν - p.toReal)⁻¹))
  have ht1_R : R ≤ t₁ := (le_max_left _ _).trans (le_max_left _ _)
  have ht1_rho : (ρ + 1) / ‖w₀‖ ≤ t₁ := (le_max_right _ _).trans (le_max_left _ _)
  have ht1_1 : 1 ≤ t₁ := (le_max_left _ _).trans (le_max_right _ _)
  have ht1_ar : ((E_w + M_R) / C_ar) ^ (ν - p.toReal)⁻¹ ≤ t₁ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ht1_0 : 0 < t₁ := zero_lt_one.trans_le ht1_1
  have hΦ_le0 : E_w * t₁ ^ p.toReal - C_ar * t₁ ^ ν + M_R ≤ 0 := by
    have h1 := Real.rpow_le_rpow (by positivity) ht1_ar (by linarith : 0 ≤ ν - p.toReal)
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one] at h1
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hC_ar).mp h1)
      (Real.rpow_nonneg ht1_0.le p.toReal)
    rw [mul_comm (t₁ ^ (ν - p.toReal)), mul_assoc, ← Real.rpow_add ht1_0, sub_add_cancel] at h2
    linarith [le_mul_of_one_le_right hM_R (Real.one_le_rpow ht1_1
      (ENNReal.toReal_nonneg : 0 ≤ p.toReal))]
  let e := t₁ • w₀; have hρe : ρ < ‖e‖ := by
    have h1 : ρ < ((ρ + 1) / ‖w₀‖) * ‖w₀‖ := by field_simp [norm_pos_iff.mpr hw₀_ne]; linarith
    exact h1.trans_le ((mul_le_mul_of_nonneg_right ht1_rho (norm_nonneg _)).trans_eq
      (by simp [e, norm_smul, abs_of_pos ht1_0]))
  have hΦ0 : Φ 0 ≤ 0 := le_of_eq (by
    dsimp [Φ]; rw [TauCeti.PDE.pDirichletEnergy_def, nemytskiiPotential_def]
    simp only [ZeroMemClass.coe_zero, TauCeti.W1p.gradient_zero, TauCeti.W1p.value_zero, norm_zero,
      Real.zero_rpow (ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top).ne', zero_div,
      zero_sub, neg_eq_zero]
    have h0 : (fun x ↦ nemytskiiPrimitive f x (((0 : Lp ℝ p (μ.restrict Ω)) : E → ℝ) x)) =ᵐ[
        μ.restrict Ω] 0 := (Lp.coeFn_zero ℝ p (μ.restrict Ω)).mono fun x hx ↦ by
      change nemytskiiPrimitive f x (((0 : Lp ℝ p (μ.restrict Ω)) : E → ℝ) x) = 0
      dsimp only [nemytskiiPrimitive]
      rw [hx, Pi.zero_apply, intervalIntegral.integral_same]
    exact integral_eq_zero_of_ae h0)
  exact ⟨e, ρ, α, TauCeti.hasMountainPassGeometry_iff.mpr ⟨hρ, hα, hρe, hΦ0,
    (hΦ_scale t₁ ht1_R).trans hΦ_le0, fun u hu ↦ by
      simpa [hu, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne'] using hbar u (hu ▸ hρ) hu.le⟩⟩
end MPInner

/-- **Sobolev Mountain Pass Existence Theorem**: on a bounded nonempty open domain `Ω ⊆ E` with
`1 < p < ∞`, `p < q < ∞`, `p⁻¹ < q⁻¹ + d⁻¹`, a Carathéodory nonlinearity `f(x, s)` satisfying
subcritical polynomial growth, `f(x, s) = o(|s|^{p-1})` near `0`, and the Ambrosetti–Rabinowitz
superlinear condition admits a nontrivial weak solution `u ∈ W1p0 μ Ω p` (`u ≠ 0`) to
`-Δ_p u = f(x, u)`. -/
theorem exists_nontrivial_weakSolution_sobolevMountainPass [Nontrivial E] (Ω : Opens E)
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : Bornology.IsBounded (Ω : Set E))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hpq : p < q) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (f : E → ℝ → ℝ) (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω))
    (hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x)) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ C₀ + C₁ * |s| ^ (q.toReal - 1))
    (hf_zero : ∀ ε > 0, ∃ δ > 0, ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ,
      |s| ≤ δ → |f x s| ≤ ε * |s| ^ (p.toReal - 1))
    (hAR : ∃ ν R c₁ : ℝ, p.toReal < ν ∧ 0 < R ∧ 0 < c₁ ∧
      ∀ᵐ x ∂μ.restrict Ω, c₁ ≤ (∫ t in (0 : ℝ)..R, f x t) ∧ ∀ s : ℝ, R ≤ |s| →
        0 ≤ (∫ t in (0 : ℝ)..s, f x t) ∧ ν * (∫ t in (0 : ℝ)..s, f x t) ≤ s * f x s) :
    ∃ u : TauCeti.W1p0 μ Ω p, u ≠ 0 ∧ ∀ v : TauCeti.W1p0 μ Ω p,
      TauCeti.PDE.pLaplacePairing (u : TauCeti.W1p μ Ω p) (v : TauCeti.W1p μ Ω p) = ∫ x in Ω,
        f x (TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) x) *
          TauCeti.W1p.value (v : TauCeti.W1p μ Ω p) x ∂μ := by
  have := isFiniteMeasure_restrict_of_bdd (μ := μ) Ω hΩ_bdd
  have : Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) := mp_conj_fact hpq hq_top
  let Φ : TauCeti.W1p0 μ Ω p → ℝ := fun v ↦
    TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v
  obtain ⟨hΦ_C1, hΦ_deriv⟩ := mp_contDiff_and_fderiv Ω hΩ_bdd hp hp_top hpq hq_top hsub f hf_meas
    hf_cont hC₁ hf_growth
  obtain ⟨e, ρ, α, hmp⟩ := exists_mountainPassGeometry_sobolev Ω hΩ_bdd hp hp_top hpq hq_top hsub
    f hf_meas hf_cont hC₀ hC₁ hf_growth hΩ_ne hf_zero hAR
  obtain ⟨ν, R, _, hν, hR, _, hAR'⟩ := hAR
  have hps := isPalaisSmale_sobolevMountainPass Ω hΩ_bdd hp hp_top hpq hq_top hsub f hf_meas
    hf_cont hC₀ hC₁ hf_growth hν hR.le (hAR'.mono fun _ hy ↦ hy.2)
    (TauCeti.originMountainPassLevel Φ e)
  obtain ⟨u, hu0, _, _, hu_crit⟩ := hmp.exists_critical_point hΦ_C1 hps
  refine ⟨u, hu0, fun v ↦ ?_⟩; have h0 : fderiv ℝ Φ u v = 0 := by rw [hu_crit]; simp
  rwa [hΦ_deriv, sub_apply, sub_eq_zero, pLaplacePairingW1p0L_apply, nemytskiiDeriv_apply] at h0

private theorem abs_rpow_sub_two_mul_abs_eq {r : ℝ} (hr : 1 < r) (s : ℝ) :
    |(|s| ^ (r - 2) * s)| = |s| ^ (r - 1) := by
  by_cases hs : s = 0
  · subst hs; simp [Real.zero_rpow (by linarith : r - 1 ≠ 0)]
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
      ← Real.rpow_add_one (abs_ne_zero.mpr hs)]; ring_nf

private theorem continuous_abs_rpow_sub_two_mul {r : ℝ} (hr : 1 < r) :
    Continuous (fun s : ℝ ↦ |s| ^ (r - 2) * s) := by
  rw [continuous_iff_continuousAt]; intro s; by_cases hs : s = 0
  · subst hs; rw [ContinuousAt, abs_zero, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Real.norm_eq_abs, abs_rpow_sub_two_mul_abs_eq hr]
    simpa [Real.zero_rpow (by linarith : r - 1 ≠ 0)] using
      ((continuous_abs.rpow_const (p := r - 1) fun _ ↦ Or.inr (by linarith)).continuousAt
        (x := 0)).tendsto
  · exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hs))).mul continuousAt_id

private theorem hasDerivAt_inv_rpow_abs {r : ℝ} (hr : 1 < r) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / r) * |t| ^ r) (|s| ^ (r - 2) * s) s := by
  by_cases hs : 0 < s
  · have h_eq : (fun t : ℝ ↦ (1 / r) * |t| ^ r) =ᶠ[𝓝 s] fun t ↦ (1 / r) * t ^ r :=
      (eventually_gt_nhds hs).mono fun _ ht ↦ by dsimp only; rw [abs_of_pos ht]
    convert ((Real.hasDerivAt_rpow_const (p := r) (Or.inl hs.ne')).const_mul
      (1 / r)).congr_of_eventuallyEq h_eq using 1
    rw [abs_of_pos hs, ← mul_assoc, one_div_mul_cancel (by linarith), one_mul,
      ← Real.rpow_add_one hs.ne', show r - 2 + 1 = r - 1 by ring]
  · by_cases hs' : s < 0
    · have h_eq : (fun t : ℝ ↦ (1 / r) * |t| ^ r) =ᶠ[𝓝 s] fun t ↦ (1 / r) * (-t) ^ r :=
        (eventually_lt_nhds hs').mono fun _ ht ↦ by dsimp only; rw [abs_of_neg ht]
      convert (((Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.mpr hs').ne')).comp s
        (hasDerivAt_neg s)).const_mul (1 / r)).congr_of_eventuallyEq h_eq using 1
      rw [abs_of_neg hs', show (-s) ^ (r - 2) * s = -((-s) ^ (r - 2) * (-s)) by ring,
        ← Real.rpow_add_one (neg_pos.mpr hs').ne', show r - 2 + 1 = r - 1 by ring]; field_simp
    · obtain rfl : s = 0 := le_antisymm (not_lt.mp hs) (not_lt.mp hs')
      rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
      simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : r ≠ 0), mul_zero, sub_zero,
        smul_eq_mul]
      have h_lim : Tendsto (fun t : ℝ ↦ (1 / r) * |t| ^ (r - 1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : r - 1 ≠ 0)] using
          (((continuous_abs.rpow_const (p := r - 1) fun _ ↦ Or.inr (by linarith)).const_mul
            (1 / r)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_) h_lim; symm; dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / r),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), mul_left_comm, mul_comm |t|⁻¹,
        ← div_eq_mul_inv, ← Real.rpow_sub_one (abs_ne_zero.mpr ht)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem nemytskiiPrimitive_power {a : E → ℝ} {r : ℝ} (hr : 1 < r) (x : E) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, a x * (|t| ^ (r - 2) * t) = a x * ((1 / r) * |s| ^ r) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_inv_rpow_abs hr t)
      ((continuous_abs_rpow_sub_two_mul hr).intervalIntegrable 0 s),
    abs_zero, Real.zero_rpow (by linarith), mul_zero, sub_zero]

private theorem abs_rpow_sub_two_mul_self {r : ℝ} (hr : 1 < r) (s : ℝ) :
    (|s| ^ (r - 2) * s) * s = |s| ^ r := by
  by_cases hs : s = 0
  · subst hs; simp [Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast |s| 2, ← Real.rpow_add (abs_pos.mpr hs)]
    ring_nf

private theorem nemytskiiPotential_smul_power (Ω : Opens E) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) (a : E → ℝ) (t : ℝ) (u : TauCeti.W1p0 μ Ω p) :
    nemytskiiPotential μ Ω p (fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)) (t • u) =
      |t| ^ q.toReal *
        nemytskiiPotential μ Ω p (fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)) u := by
  have h1q := nemytskii_toReal_gt_one hq1 hq_top; rw [nemytskiiPotential_def,
    nemytskiiPotential_def, ← integral_const_mul]
  exact integral_congr_ae ((value_smul_ae Ω t u).mono fun _ hx ↦ by
    dsimp only [wVal] at hx ⊢
    rw [hx, nemytskiiPrimitive_power h1q, nemytskiiPrimitive_power h1q, abs_mul,
      Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]; ring)

private theorem nemytskiiPotential_power_pos [Nontrivial E] (Ω : Opens E)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) {a : E → ℝ}
    (ha_meas : AEStronglyMeasurable a (μ.restrict Ω)) (ha_pos : ∀ᵐ x ∂μ.restrict Ω, 0 < a x)
    {C : ℝ} (ha_le : ∀ᵐ x ∂μ.restrict Ω, a x ≤ C) {u : TauCeti.W1p0 μ Ω p} (hu : u ≠ 0) :
    0 < nemytskiiPotential μ Ω p (fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)) u := by
  have h1q := nemytskii_toReal_gt_one hq1 hq_top; have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hint_pos : Integrable (fun x ↦ a x * ((1 / q.toReal) * |wVal u x| ^ q.toReal))
      (μ.restrict Ω) := by
    have hv := mp_memLp_value Ω hΩ_bdd hp_top hq1.le hq_top hsub u
    refine ((hv.integrable_norm_rpow hq0 hq_top).const_mul (max C 0 / q.toReal)).mono'
      (ha_meas.mul (((hv.aestronglyMeasurable.norm.aemeasurable).pow_const _).const_smul
        (1 / q.toReal)).aestronglyMeasurable) (by
          filter_upwards [ha_pos, ha_le] with x hax haxC; dsimp only [wVal]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hax, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_right (haxC.trans (le_max_left _ _)) (by positivity)).trans_eq
            (by rw [Real.norm_eq_abs]; ring))
  refine lt_of_le_of_ne (by
      rw [nemytskiiPotential_def]; exact integral_nonneg_of_ae (ha_pos.mono fun _ hax ↦ by
        dsimp only; rw [Pi.zero_apply, nemytskiiPrimitive_power h1q]
        exact mul_nonneg hax.le (by positivity)))
    fun hzero ↦ hu (Subtype.ext (TauCeti.W1p.ext_value (by
      rw [ZeroMemClass.coe_zero, TauCeti.W1p.value_zero]; apply Lp.ext
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ha_pos.mono fun _ hax ↦
        mul_nonneg hax.le (by positivity)) hint_pos).mp (by
          simpa [nemytskiiPotential_def, nemytskiiPrimitive_power h1q] using hzero.symm)
      filter_upwards [hae0, ha_pos, Lp.coeFn_zero ℝ p (μ.restrict Ω)] with x hx hax hx0
      rw [hx0, Pi.zero_apply]
      simp only [Pi.zero_apply, mul_eq_zero, one_div, inv_eq_zero,
        (by linarith : q.toReal ≠ 0), hax.ne', false_or] at hx
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by linarith)).mp hx))))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private noncomputable def fourSegmentPath {X : Type*} [TopologicalSpace X]
    {g₁ g₂ g₃ g₄ : ℝ → X} (hc₁ : Continuous g₁) (hc₂ : Continuous g₂) (hc₃ : Continuous g₃)
    (hc₄ : Continuous g₄) (h12 : g₁ (1 / 4) = g₂ (1 / 4)) (h23 : g₂ (1 / 2) = g₃ (1 / 2))
    (h34 : g₃ (3 / 4) = g₄ (3 / 4)) : C(Icc (0 : ℝ) 1, X) :=
  let h₃₄ := hc₃.if_le hc₄ continuous_id continuous_const fun _ ht ↦ by simp_all
  let h₂₃₄ := hc₂.if_le h₃₄ continuous_id continuous_const fun _ ht ↦ by
    simp only [id_eq] at ht ⊢; rw [ht]; split_ifs with h1 <;> first | exact h23 | norm_num at h1
  let h₁₂₃₄ := hc₁.if_le h₂₃₄ continuous_id continuous_const fun _ ht ↦ by
    simp only [id_eq] at ht ⊢; rw [ht]; split_ifs with h1 <;> first | exact h12 | norm_num at h1
  ⟨fun t ↦ if (t : ℝ) ≤ 1 / 4 then g₁ t else if (t : ℝ) ≤ 1 / 2 then g₂ t else
    if (t : ℝ) ≤ 3 / 4 then g₃ t else g₄ t, h₁₂₃₄.comp continuous_subtype_val⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private theorem comb_ne_zero_of_not_mem_span {X : Type*} [AddCommGroup X] [Module ℝ X]
    {v e z w : X} (hw_mem : w ∈ ({v, e} : Set X)) (hw0 : w ≠ 0)
    (hz : z ∉ Submodule.span ℝ ({v, e} : Set X)) {a b : ℝ} (hab : a + b = 1) :
    a • w + b • z ≠ 0 := fun h ↦ by
  by_cases hb : b = 0
  · subst hb; rw [add_zero] at hab; subst hab; simp [hw0] at h
  · refine hz (by
      rw [show z = (-a / b) • w by
        have := congrArg (fun u ↦ b⁻¹ • u) h
        simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hb, one_smul] at this
        rw [eq_neg_of_add_eq_zero_right this]; simp [div_eq_inv_mul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hw_mem))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem mpLevel_le_of_rays {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hΦ_cont : Continuous Φ) {e v z : X} {T : ℝ} (hT1 : 1 ≤ T) (hΦv : 0 ≤ Φ v)
    (hray_v : ∀ t : ℝ, 0 ≤ t → Φ (t • v) ≤ Φ v) (hray_e : ∀ t : ℝ, 1 ≤ t → Φ (t • e) ≤ 0)
    (hT₁ : ∀ s : Icc (0 : ℝ) 1, Φ (T • ((1 - (s : ℝ)) • v + (s : ℝ) • z)) ≤ 0)
    (hT₂ : ∀ s : Icc (0 : ℝ) 1, Φ (T • ((1 - (s : ℝ)) • z + (s : ℝ) • e)) ≤ 0) :
    TauCeti.originMountainPassLevel Φ e ≤ Φ v := by
  let γ := fourSegmentPath (g₁ := fun t ↦ (4 * t * T) • v)
    (g₂ := fun t ↦ T • ((1 - (4 * t - 1)) • v + (4 * t - 1) • z))
    (g₃ := fun t ↦ T • ((1 - (4 * t - 2)) • z + (4 * t - 2) • e))
    (g₄ := fun t ↦ (1 + (4 - 4 * t) * (T - 1)) • e) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by norm_num) (by norm_num) (by norm_num)
  have hγ_mem : γ ∈ TauCeti.originMountainPassPaths e := TauCeti.mem_originMountainPassPaths_iff.mpr
    ⟨by dsimp [γ, fourSegmentPath]; norm_num,
      by dsimp [γ, fourSegmentPath]; split_ifs <;> norm_num at *⟩
  refine (TauCeti.mountainPassLevel_le_pathSupremum hΦ_cont hγ_mem).trans
    ((TauCeti.pathSupremum_le_iff hΦ_cont).mpr fun t ↦ ?_)
  dsimp [γ, fourSegmentPath]; split_ifs
  · exact hray_v _ (mul_nonneg (mul_nonneg (by norm_num) t.2.1) (by linarith))
  · exact (hT₁ ⟨4 * (t : ℝ) - 1, by constructor <;> linarith⟩).trans hΦv
  · exact (hT₂ ⟨4 * (t : ℝ) - 2, by constructor <;> linarith⟩).trans hΦv
  · exact (hray_e _ (by nlinarith [t.2.2])).trans hΦv

/-- **Nehari manifold characterization of the mountain pass level**: for a homogeneous power
nonlinearity `f(x, s) = a(x) |s|^{q - 2} s` with `1 < p < q`, `p⁻¹ < q⁻¹ + d⁻¹`, bounded
measurable positive weight `a`, and mountain pass endpoint `e`, the mountain pass minimax level
equals the infimum of the energy functional over the Nehari manifold. -/
theorem mountainPassLevel_eq_sInf_nehariManifold [Nontrivial E] (Ω : Opens E)
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : Bornology.IsBounded (Ω : Set E))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hpq : p < q) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_pos : ∀ᵐ x ∂μ.restrict Ω, 0 < a x) {C : ℝ} (hC : 0 ≤ C)
    (ha_le : ∀ᵐ x ∂μ.restrict Ω, a x ≤ C) {e : TauCeti.W1p0 μ Ω p} {ρ α : ℝ}
    (hmp : TauCeti.HasMountainPassGeometry (fun v : TauCeti.W1p0 μ Ω p ↦
      TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) -
        nemytskiiPotential μ Ω p (fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)) v) e ρ α) :
    TauCeti.originMountainPassLevel (fun v : TauCeti.W1p0 μ Ω p ↦
        TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) -
          nemytskiiPotential μ Ω p (fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)) v) e =
      sInf ((fun v : TauCeti.W1p0 μ Ω p ↦
          TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) -
            nemytskiiPotential μ Ω p (fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)) v) ''
        TauCeti.nehariManifold (fun v : TauCeti.W1p0 μ Ω p ↦
          TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) -
            nemytskiiPotential μ Ω p (fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)) v)) := by
  have h1p := nemytskii_toReal_gt_one hp hp_top; have hq1 : 1 < q := hp.trans hpq
  have h1q := nemytskii_toReal_gt_one hq1 hq_top
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq
  let f : E → ℝ → ℝ := fun x s ↦ a x * (|s| ^ (q.toReal - 2) * s)
  let Φ : TauCeti.W1p0 μ Ω p → ℝ := fun v ↦
    TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p μ Ω p) - nemytskiiPotential μ Ω p f v
  have hf_meas (s : ℝ) : AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω) := ha_meas.mul_const _
  have hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x) :=
    Eventually.of_forall fun _ ↦ continuous_const.mul (continuous_abs_rpow_sub_two_mul h1q)
  have hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ 0 + C * |s| ^ (q.toReal - 1) := by
    filter_upwards [ha_pos, ha_le] with x hax haxC s; rw [zero_add, abs_mul, abs_of_pos hax,
      abs_rpow_sub_two_mul_abs_eq h1q]; gcongr
  have hAR : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, 0 ≤ |s| →
      0 ≤ nemytskiiPrimitive f x s ∧ q.toReal * nemytskiiPrimitive f x s ≤ s * f x s := by
    filter_upwards [ha_pos] with x hax s _; dsimp only [nemytskiiPrimitive, f]
    rw [nemytskiiPrimitive_power h1q]
    refine ⟨mul_nonneg hax.le (by positivity), le_of_eq ?_⟩
    rw [show s * f x s = a x * ((|s| ^ (q.toReal - 2) * s) * s) by dsimp [f]; ring,
      abs_rpow_sub_two_mul_self h1q]; field_simp
  obtain ⟨hΦ_C1, hΦ_deriv⟩ := mp_contDiff_and_fderiv Ω hΩ_bdd hp hp_top hpq hq_top hsub f hf_meas
    hf_cont hC hf_growth
  have hnem_deriv_self (u : TauCeti.W1p0 μ Ω p) :
      nemytskiiDeriv μ Ω hΩ_bdd hp_top hq1 hq_top hsub f hf_meas hf_cont
        (mp_memLp_const (μ := μ) Ω hΩ_bdd hpq hq_top (C₀ := 0)) hf_growth u u =
      q.toReal * nemytskiiPotential μ Ω p f u := by
    rw [nemytskiiDeriv_apply, nemytskiiPotential_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [f]; rw [nemytskiiPrimitive_power h1q, mul_assoc, abs_rpow_sub_two_mul_self h1q]
      field_simp)
  have hnehari_eq (v : TauCeti.W1p0 μ Ω p) (hv : v ∈ TauCeti.nehariManifold Φ) :
      nemytskiiPotential μ Ω p f v = (1 / q.toReal) * ‖wGrad v‖ ^ p.toReal := by
    have h0 := (TauCeti.mem_nehariManifold_iff.mp hv).2
    rw [hΦ_deriv, sub_apply, pLaplacePairingW1p0L_apply, TauCeti.PDE.pLaplacePairing_self hp hp_top,
      hnem_deriv_self, sub_eq_zero] at h0
    dsimp only [wGrad]; rw [h0]; field_simp
  have hnehari_diff (v : TauCeti.W1p0 μ Ω p) (hv : v ∈ TauCeti.nehariManifold Φ) :
      Φ v = (1 / p.toReal - 1 / q.toReal) * ‖wGrad v‖ ^ p.toReal := by
    dsimp [Φ]; rw [TauCeti.PDE.pDirichletEnergy_def, hnehari_eq v hv]; ring
  have hnehari_nonneg (v : TauCeti.W1p0 μ Ω p) (hv : v ∈ TauCeti.nehariManifold Φ) : 0 ≤ Φ v := by
    rw [hnehari_diff v hv]; exact mul_nonneg (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by linarith) hpq_real.le)) (by positivity)
  have hbdd : BddBelow (Φ '' TauCeti.nehariManifold Φ) :=
    ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact hnehari_nonneg v hv⟩
  have hps := isPalaisSmale_sobolevMountainPass Ω hΩ_bdd hp hp_top hpq hq_top hsub f hf_meas
    hf_cont le_rfl hC hf_growth hpq_real le_rfl hAR (TauCeti.originMountainPassLevel Φ e)
  obtain ⟨u₀, hu₀_mem, _, hu₀_eq, _⟩ := hmp.exists_mem_nehariManifold_and_fderiv_eq_zero hΦ_C1 hps
  refine le_antisymm (le_csInf ⟨Φ u₀, mem_image_of_mem Φ hu₀_mem⟩ ?_)
    (hu₀_eq ▸ csInf_le hbdd (mem_image_of_mem Φ hu₀_mem))
  rintro _ ⟨v, hv, rfl⟩; have hv0 : v ≠ 0 := (TauCeti.mem_nehariManifold_iff.mp hv).1
  obtain ⟨hρ, _, hρe, _, hΦe, _⟩ := TauCeti.hasMountainPassGeometry_iff.mp hmp
  have he0 : e ≠ 0 := norm_pos_iff.mp (hρ.trans hρe)
  obtain ⟨z, hz⟩ := exists_not_mem_span_two Ω hΩ_ne v e
  let γ₁ : C(Icc (0 : ℝ) 1, _) := ⟨fun s ↦ (1 - (s : ℝ)) • v + (s : ℝ) • z, by fun_prop⟩
  let γ₂ : C(Icc (0 : ℝ) 1, _) := ⟨fun s ↦ (1 - (s : ℝ)) • z + (s : ℝ) • e, by fun_prop⟩
  have hex_T (γs : C(Icc (0 : ℝ) 1, TauCeti.W1p0 μ Ω p)) (hγs : ∀ s, γs s ≠ 0) :
      ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ s, Φ (T • γs s) ≤ 0 := by
    obtain ⟨smax, _, hsmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((contDiff_pDirichletEnergy_w1p0 Ω hp hp_top).continuous.comp γs.continuous).continuousOn
    obtain ⟨smin, _, hsmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((contDiff_nemytskiiPotential Ω hΩ_bdd hp_top hq1 hq_top hsub f hf_meas hf_cont
        (mp_memLp_const (μ := μ) Ω hΩ_bdd hpq hq_top (C₀ := 0)) hC hf_growth).continuous.comp
          γs.continuous).continuousOn
    let M := TauCeti.PDE.pDirichletEnergy ((γs smax : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p)
    let m := nemytskiiPotential μ Ω p f (γs smin)
    have hm : 0 < m := nemytskiiPotential_power_pos Ω hΩ_bdd hp_top hq1 hq_top hsub ha_meas
      ha_pos ha_le (hγs smin)
    have hM : 0 ≤ M := TauCeti.PDE.pDirichletEnergy_nonneg _
    refine ⟨max 1 ((M / m) ^ (q.toReal - p.toReal)⁻¹), le_max_left _ _, fun T hT s ↦ ?_⟩
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
    have h1 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hT)
      (by linarith : 0 ≤ q.toReal - p.toReal)
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one] at h1
    have hMm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp h1)
      (Real.rpow_nonneg hT0.le p.toReal)
    rw [← mul_assoc, ← Real.rpow_add hT0, add_sub_cancel] at hMm
    dsimp [Φ]
    have hsm : ((T • γs s : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) =
        T • (γs s : TauCeti.W1p μ Ω p) := rfl
    rw [← hsm, pDirichletEnergy_smul Ω, nemytskiiPotential_smul_power Ω hq1 hq_top,
      abs_of_pos hT0]
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (hsmax (mem_univ s)) (by positivity))
      (mul_le_mul_of_nonneg_left (hsmin (mem_univ s)) (by positivity))).trans (sub_nonpos.mpr hMm)
  obtain ⟨T₁, hT₁_ge1, hT₁⟩ := hex_T γ₁ fun s ↦
    comb_ne_zero_of_not_mem_span (mem_insert _ _) hv0 hz (sub_add_cancel 1 _)
  obtain ⟨T₂, _, hT₂⟩ := hex_T γ₂ fun s ↦ (by
    simpa [γ₂, add_comm] using comb_ne_zero_of_not_mem_span (mem_insert_of_mem v rfl) he0 hz
      (by ring : (s : ℝ) + (1 - (s : ℝ)) = 1))
  have hray_v (t : ℝ) (ht : 0 ≤ t) : Φ (t • v) ≤ Φ v := by
    let A := ‖wGrad v‖ ^ p.toReal
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := p.toReal / q.toReal)
      (w₂ := 1 - p.toReal / q.toReal) (p₁ := t ^ q.toReal) (p₂ := 1) (by positivity)
      (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpq_real.le))
      (Real.rpow_nonneg ht _) zero_le_one (by ring)
    rw [← Real.rpow_mul ht, mul_div_cancel₀ _ (by linarith), Real.one_rpow, mul_one, mul_one]
      at hgm; have h1 := mul_le_mul_of_nonneg_left hgm (by positivity : 0 ≤ 1 / p.toReal)
    rw [show (1 / p.toReal) * ((p.toReal / q.toReal) * t ^ q.toReal + (1 - p.toReal / q.toReal)) =
        t ^ q.toReal / q.toReal + (1 / p.toReal - 1 / q.toReal) by field_simp,
      one_div_mul_eq_div] at h1
    rw [show Φ (t • v) = (t ^ p.toReal / p.toReal - t ^ q.toReal / q.toReal) * A by
        dsimp [Φ, A]
        have hsm : ((t • v : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) =
            t • (v : TauCeti.W1p μ Ω p) := rfl
        rw [← hsm, pDirichletEnergy_smul Ω,
          nemytskiiPotential_smul_power Ω hq1 hq_top, abs_of_nonneg ht,
          TauCeti.PDE.pDirichletEnergy_def, hnehari_eq v hv]
        ring,
      hnehari_diff v hv]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hray_e (t : ℝ) (ht : 1 ≤ t) : Φ (t • e) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht hpq_real.le)
      (nemytskiiPotential_power_pos Ω hΩ_bdd hp_top hq1 hq_top hsub ha_meas ha_pos ha_le he0).le
    have hsm : ((t • e : TauCeti.W1p0 μ Ω p) : TauCeti.W1p μ Ω p) =
        t • (e : TauCeti.W1p μ Ω p) := rfl
    refine (by
      dsimp [Φ]
      rw [← hsm, pDirichletEnergy_smul Ω,
        nemytskiiPotential_smul_power Ω hq1 hq_top, abs_of_nonneg (by linarith)]
      linarith : Φ (t • e) ≤ t ^ p.toReal * Φ e).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _) hΦe)
  exact mpLevel_le_of_rays hΦ_C1.continuous (hT₁_ge1.trans (le_max_left T₁ T₂))
    (hnehari_nonneg v hv) hray_v hray_e (hT₁ _ (le_max_left _ _)) (hT₂ _ (le_max_right _ _))

private theorem subcritical_two_four_three :
    (2 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin, ← ENNReal.toReal_lt_toReal (by simp)
    (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩), ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num

private theorem cubic_pow_fun_eq :
    (fun (_ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦
      (1 : ℝ) * (|s| ^ ((4 : ℝ≥0∞).toReal - 2) * s)) = fun _ s ↦ s ^ 3 := by
  funext _ s
  rw [ENNReal.toReal_ofNat, show (4 : ℝ) - 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  ring

private theorem cubic_unitBall3_meas
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (s : ℝ) :
    AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ s ^ 3)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω) :=
  aestronglyMeasurable_const

private theorem cubic_unitBall3_cont
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    ∀ᵐ _ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω,
      Continuous (fun s : ℝ ↦ s ^ 3) :=
  Eventually.of_forall fun _ ↦ continuous_pow 3

private theorem cubic_unitBall3_growth
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    ∀ᵐ _ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω,
      ∀ s : ℝ, |s ^ 3| ≤ 0 + 1 * |s| ^ ((4 : ℝ≥0∞).toReal - 1) :=
  Eventually.of_forall fun _ s ↦ by
    rw [zero_add, one_mul, abs_pow, ENNReal.toReal_ofNat,
      show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]

private theorem cubic_unitBall3_zero
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    ∀ ε > 0, ∃ δ > 0, ∀ᵐ _ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω,
      ∀ s : ℝ, |s| ≤ δ → |s ^ 3| ≤ ε * |s| ^ ((2 : ℝ≥0∞).toReal - 1) :=
  fun ε hε ↦ ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, Eventually.of_forall fun _ s hs ↦ by
    rw [abs_pow, ENNReal.toReal_ofNat, show (2 : ℝ) - 1 = (1 : ℕ) by norm_num,
      Real.rpow_natCast, pow_one, show |s| ^ 3 = |s| ^ 2 * |s| by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt hε.le, abs_nonneg s])
      (abs_nonneg s)⟩

private theorem cubic_unitBall3_ar
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    ∃ ν R c₁ : ℝ, (2 : ℝ≥0∞).toReal < ν ∧ 0 < R ∧ 0 < c₁ ∧
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω,
        c₁ ≤ nemytskiiPrimitive (fun _ s ↦ s ^ 3) x R ∧ ∀ s : ℝ, R ≤ |s| →
          0 ≤ nemytskiiPrimitive (fun _ s ↦ s ^ 3) x s ∧
          ν * nemytskiiPrimitive (fun _ s ↦ s ^ 3) x s ≤ s * s ^ 3 := by
  have hprim : ∀ (x : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      nemytskiiPrimitive (fun (_ : EuclideanSpace ℝ (Fin 3)) s ↦ s ^ 3) x s = s ^ 4 / 4 :=
    fun _ s ↦ by dsimp only [nemytskiiPrimitive]; rw [integral_pow]; norm_num
  have h24 : (2 : ℝ≥0∞).toReal < 4 := by rw [ENNReal.toReal_ofNat]; norm_num
  refine ⟨4, 1, 1 / 4, h24, zero_lt_one, by norm_num, Eventually.of_forall fun x ↦ ⟨?_, ?_⟩⟩
  · rw [hprim]; norm_num
  · intro s _; rw [hprim]; exact ⟨by positivity, le_of_eq (by ring)⟩

/-- Concrete non-degenerate witness: the subcritical semilinear Dirichlet problem `-Δu = u³`
on the unit ball `B(0, 1) ⊆ ℝ³` admits a nontrivial weak solution `u ∈ H₀¹(B(0, 1))`. -/
theorem exists_nontrivial_weakSolution_cubic_unitBall3 :
    ∃ u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2,
      u ≠ 0 ∧ ∀ v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2,
        TauCeti.PDE.pLaplacePairing (u : TauCeti.W1p volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2)
          (v : TauCeti.W1p volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2) =
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (TauCeti.W1p.value (u : TauCeti.W1p volume
                ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2) x) ^ 3 *
              TauCeti.W1p.value (v : TauCeti.W1p volume
                ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2) x ∧
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2) x⟫_ℝ =
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (TauCeti.W1p.value (u : TauCeti.W1p volume
                ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2) x) ^ 3 *
              TauCeti.W1p.value (v : TauCeti.W1p volume
                ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2) x := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hsol := exists_nontrivial_weakSolution_sobolevMountainPass (μ := volume) Ω
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ Metric.isBounded_ball (p := 2) (q := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) subcritical_two_four_three
    (fun _ s ↦ s ^ 3) (cubic_unitBall3_meas Ω) (cubic_unitBall3_cont Ω) le_rfl zero_le_one
    (cubic_unitBall3_growth Ω) (cubic_unitBall3_zero Ω) (cubic_unitBall3_ar Ω)
  rcases hsol with ⟨u, hu0, hu_sol⟩
  refine ⟨u, hu0, fun v ↦ ?_⟩
  exact ⟨hu_sol v, (pLaplacePairing_two Ω _ _).symm.trans (hu_sol v)⟩

private theorem cubic_unitBall3_mp_geom :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ s ↦ (1 : ℝ) * (|s| ^ ((4 : ℝ≥0∞).toReal - 2) * s)
    let Φ : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2 → ℝ := fun v ↦
      TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p volume Ω 2) -
        nemytskiiPotential (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2 f v
    ∃ (e : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2) (ρ α : ℝ),
      TauCeti.HasMountainPassGeometry Φ e ρ α ∧ Continuous Φ := by
  intro Ω f Φ
  have hf_pt (x : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : f x s = s ^ 3 :=
    congrFun (congrFun cubic_pow_fun_eq x) s
  have hm : ∀ s : ℝ, AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ f x s)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω) := by
    simp_rw [hf_pt]; exact cubic_unitBall3_meas Ω
  have hc : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω, Continuous (f x) := by
    simp_rw [fun x ↦ show f x = fun s ↦ s ^ 3 from funext (hf_pt x)]
    exact cubic_unitBall3_cont Ω
  have hg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω,
      ∀ s : ℝ, |f x s| ≤ 0 + 1 * |s| ^ ((4 : ℝ≥0∞).toReal - 1) := by
    simp_rw [hf_pt]; exact cubic_unitBall3_growth Ω
  have hz : ∀ ε > 0, ∃ δ > 0,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω, ∀ s : ℝ,
        |s| ≤ δ → |f x s| ≤ ε * |s| ^ ((2 : ℝ≥0∞).toReal - 1) := by
    simp_rw [hf_pt]; exact cubic_unitBall3_zero Ω
  have har : ∃ ν R c₁ : ℝ, (2 : ℝ≥0∞).toReal < ν ∧ 0 < R ∧ 0 < c₁ ∧
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict Ω,
        c₁ ≤ nemytskiiPrimitive f x R ∧ ∀ s : ℝ, R ≤ |s| →
          0 ≤ nemytskiiPrimitive f x s ∧ ν * nemytskiiPrimitive f x s ≤ s * f x s := by
    rw [show f = fun _ s ↦ s ^ 3 from cubic_pow_fun_eq]
    exact cubic_unitBall3_ar Ω
  have hmp_ex := exists_mountainPassGeometry_sobolev (μ := volume) Ω Metric.isBounded_ball
    (p := 2) (q := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    subcritical_two_four_three f hm hc le_rfl zero_le_one hg
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ hz har
  rcases hmp_ex with ⟨e, ρ, α, hmp⟩
  have hΦ_cont := (mp_contDiff_and_fderiv (μ := volume) Ω Metric.isBounded_ball (p := 2) (q := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) subcritical_two_four_three
    f hm hc (C₀ := 0) zero_le_one hg).1.continuous
  exact ⟨e, ρ, α, hmp, hΦ_cont⟩

/-- Concrete non-degenerate witness for `mountainPassLevel_eq_sInf_nehariManifold`:
for `-Δu = u³` on `B(0, 1) ⊆ ℝ³`, there exist a mountain pass endpoint `e ≠ 0` and barrier
parameters `ρ, α > 0` with `0 < c_MP(Φ, e) = sInf (Φ '' nehariManifold Φ)`. -/
theorem mountainPassLevel_eq_sInf_nehariManifold_cubic_unitBall3 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Φ : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2 → ℝ := fun v ↦
      TauCeti.PDE.pDirichletEnergy (v : TauCeti.W1p volume Ω 2) -
        nemytskiiPotential (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2
          (fun _ s ↦ (1 : ℝ) * (|s| ^ ((4 : ℝ≥0∞).toReal - 2) * s)) v
    ∃ (e : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2) (ρ α : ℝ),
      e ≠ 0 ∧ 0 < ρ ∧ 0 < α ∧
        TauCeti.HasMountainPassGeometry Φ e ρ α ∧
        0 < TauCeti.originMountainPassLevel Φ e ∧
        TauCeti.originMountainPassLevel Φ e = sInf (Φ '' TauCeti.nehariManifold Φ) := by
  intro Ω Φ
  have hgeom := cubic_unitBall3_mp_geom
  rcases hgeom with ⟨e, ρ, α, hmp, hΦ_cont⟩
  have hmp_iff := TauCeti.hasMountainPassGeometry_iff.mp hmp
  rcases hmp_iff with ⟨hρ, hα, hρe, _, _, _⟩
  have heq := mountainPassLevel_eq_sInf_nehariManifold (μ := volume) Ω
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ Metric.isBounded_ball (p := 2) (q := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) subcritical_two_four_three
    (a := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ zero_lt_one)
    zero_le_one (Eventually.of_forall fun _ ↦ le_rfl) hmp
  exact ⟨e, ρ, α, norm_pos_iff.mp (hρ.trans hρe), hρ, hα, hmp,
    hmp.mountainPassLevel_pos hΦ_cont, heq⟩

end SobolevMountainPass
end PDE.Variational
