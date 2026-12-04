module

public import PaperLib.Geometry.WaveFront.CuspidalRecognition

import PaperLib.Analysis.Calculus.MalgrangeDivision.Division
import PaperLib.Analysis.Calculus.MalgrangeDivision.HadamardFactor
import PaperLib.Analysis.ODE.MoserFlow.Basic
import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact

/-!
# Swallowtail Wave-Front Recognition (`WaveFront.SwallowtailRecognition`)

Proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Kokubu–Rossman–Saji–Umehara–Yamada / Saji–Umehara–Yamada recognition sufficiency theorem for
swallowtail singularities on smooth wave fronts in $\mathbb{R}^3$:

* `WaveFront.isSwallowtailFrontAt_of_secondKind`: every smooth wave front `(f, ν)` on `U ⊆ ℝ²`
  at a second-kind non-degenerate singular point `p ∈ U` having an extended null field `η` with
  `iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0` is locally $C^\infty$ $\mathcal{A}$-equivalent
  at `(p, 0)` to `swallowtailFrontModel` `(u, v) ↦ (u, 3 v^4 + u v^2, 4 v^3 + 2 u v)`.
* `WaveFront.swallowtailFront_sufficiency_witness`: non-model perturbed wave front satisfying the
  second-kind recognition hypotheses at `0`, hence `IsSwallowtailFrontAt`.
* `WaveFront.not_isSwallowtailFrontAt_cuspidalEdge`: `¬ IsSwallowtailFrontAt cuspidalEdgeModel 0`.
-/

public section
open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront
noncomputable section
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Shared planar/3D calculus, pullback, and normal helpers -/

private lemma toLp2_zero : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp
private lemma eventually_differentiableAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt (by simp)
private lemma contDiff_coord2 (i : Fin 2) : ContDiff ℝ ∞ (fun q : ℝ² ↦ q i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff
private lemma contDiff_coord3 (i : Fin 3) : ContDiff ℝ ∞ (fun v : ℝ³ ↦ v i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff
private lemma diff_coord2 (i : Fin 2) (z : ℝ²) : DifferentiableAt ℝ (fun q : ℝ² ↦ q i) z :=
  (contDiff_coord2 i).differentiable (by simp) z
private lemma toLp2_decomp {E : Type*} (a b : E → ℝ) : (fun q ↦ (toLp 2 ![a q, b q] : ℝ²)) =
    fun q ↦ a q • EuclideanSpace.single 0 1 + b q • EuclideanSpace.single 1 1 := by
  funext q; ext i; fin_cases i <;> simp
private lemma toLp3_decomp {E : Type*} (a b c : E → ℝ) :
    (fun q ↦ (toLp 2 ![a q, b q, c q] : ℝ³)) = fun q ↦ a q • EuclideanSpace.single 0 1 +
      b q • EuclideanSpace.single 1 1 + c q • EuclideanSpace.single 2 1 := by
  funext q; ext i; fin_cases i <;> simp

private lemma contDiff_toLp2_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun q ↦ (toLp 2 ![a q, b q] : ℝ²)) :=
  toLp2_decomp a b ▸ (ha.smul contDiff_const).add (hb.smul contDiff_const)
private lemma contDiffOn_toLp2_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {s : Set E} (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s) :
    ContDiffOn ℝ ∞ (fun q ↦ (toLp 2 ![a q, b q] : ℝ²)) s :=
  toLp2_decomp a b ▸ (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)
private lemma contDiff_toLp3_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun q ↦ (toLp 2 ![a q, b q, c q] : ℝ³)) :=
  toLp3_decomp a b c ▸
    ((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)
private lemma fderiv_proj {n : ℕ} {f : ℝ² → EuclideanSpace ℝ (Fin n)} {z : ℝ²}
    (hf : DifferentiableAt ℝ f z) (i : Fin n) (w : ℝ²) :
    fderiv ℝ (fun q ↦ f q i) z w = fderiv ℝ f z w i := by
  let P := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i
  rw [show (fun q ↦ f q i) = P ∘ f from rfl, fderiv_comp z P.differentiableAt hf,
    ContinuousLinearMap.comp_apply, P.fderiv]; rfl
private lemma fderiv_toLp2 {a b : ℝ² → ℝ} {z : ℝ²} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (w : ℝ²) : fderiv ℝ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²))
      z w = toLp 2 ![fderiv ℝ a z w, fderiv ℝ b z w] := by
  have h := (ha.hasFDerivAt.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
    (hb.hasFDerivAt.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [toLp2_decomp, h.fderiv]; ext i; fin_cases i <;> simp
private lemma fderiv_toLp3 {a b c : ℝ² → ℝ} {z : ℝ²} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hc : DifferentiableAt ℝ c z) (w : ℝ²) :
    fderiv ℝ (fun q : ℝ² ↦ (toLp 2 ![a q, b q, c q] : ℝ³)) z w =
      toLp 2 ![fderiv ℝ a z w, fderiv ℝ b z w, fderiv ℝ c z w] := by
  have h := ((ha.hasFDerivAt.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
    (hb.hasFDerivAt.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).fun_add
    (hc.hasFDerivAt.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [toLp3_decomp, h.fderiv]; ext i; fin_cases i <;> simp
private lemma partialU_toLp3 {a b c : ℝ² → ℝ} {z : ℝ²} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hc : DifferentiableAt ℝ c z) :
    partialU (fun q ↦ (toLp 2 ![a q, b q, c q] : ℝ³)) z = toLp 2 ![partialU a z,
      partialU b z, partialU c z] := by simp only [partialU_def, fderiv_toLp3 ha hb hc]
private lemma partialV_toLp3 {a b c : ℝ² → ℝ} {z : ℝ²} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hc : DifferentiableAt ℝ c z) :
    partialV (fun q ↦ (toLp 2 ![a q, b q, c q] : ℝ³)) z = toLp 2 ![partialV a z,
      partialV b z, partialV c z] := by simp only [partialV_def, fderiv_toLp3 ha hb hc]

private lemma fderiv_coord2 (i : Fin 2) (z w : ℝ²) : fderiv ℝ (fun q : ℝ² ↦ q i) z w = w i :=
  DFunLike.congr_fun (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).fderiv w
private lemma partialU_coord0 (z : ℝ²) : partialU (fun q : ℝ² ↦ q 0) z = 1 := by
  simp [partialU_def, fderiv_coord2]
private lemma partialV_coord0 (z : ℝ²) : partialV (fun q : ℝ² ↦ q 0) z = 0 := by
  simp [partialV_def, fderiv_coord2]
private lemma partialU_coord1 (z : ℝ²) : partialU (fun q : ℝ² ↦ q 1) z = 0 := by
  simp [partialU_def, fderiv_coord2]
private lemma partialV_coord1 (z : ℝ²) : partialV (fun q : ℝ² ↦ q 1) z = 1 := by
  simp [partialV_def, fderiv_coord2]
private lemma partialU_const_mul {f : ℝ² → ℝ} {z : ℝ²} (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    partialU (fun q ↦ c * f q) z = c * partialU f z := by
  rw [partialU_mul (differentiableAt_const c) hf, partialU_const, zero_mul, zero_add]
private lemma partialV_const_mul {f : ℝ² → ℝ} {z : ℝ²} (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    partialV (fun q ↦ c * f q) z = c * partialV f z := by
  rw [partialV_mul (differentiableAt_const c) hf, partialV_const, zero_mul, zero_add]
private lemma eventuallyEq_partialU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ² → E} {z : ℝ²} (h : f =ᶠ[𝓝 z] g) : partialU f =ᶠ[𝓝 z] partialU g :=
  h.eventually_nhds.mono fun _ (hq : f =ᶠ[𝓝 _] g) ↦ by simp [partialU_def, hq.fderiv_eq]
private lemma eventuallyEq_partialV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ² → E} {z : ℝ²} (h : f =ᶠ[𝓝 z] g) : partialV f =ᶠ[𝓝 z] partialV g :=
  h.eventually_nhds.mono fun _ (hq : f =ᶠ[𝓝 _] g) ↦ by simp [partialV_def, hq.fderiv_eq]
private lemma partialU_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ² → E}
    {z : ℝ²} (h : f =ᶠ[𝓝 z] g) : partialU f z = partialU g z :=
  (eventuallyEq_partialU h).self_of_nhds
private lemma partialV_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ² → E}
    {z : ℝ²} (h : f =ᶠ[𝓝 z] g) : partialV f z = partialV g z :=
  (eventuallyEq_partialV h).self_of_nhds
private lemma eventuallyEq_dirDeriv {η : ℝ² → ℝ²} {f g : ℝ² → ℝ} {z : ℝ²} (h : f =ᶠ[𝓝 z] g) :
    dirDeriv η f =ᶠ[𝓝 z] dirDeriv η g :=
  h.eventually_nhds.mono fun _ (hq : f =ᶠ[𝓝 _] g) ↦ by simp [dirDeriv_def, hq.fderiv_eq]
private lemma hasDerivAt_horizSlice_comp {g : ℝ² → ℝ} {q : ℝ²} (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun u : ℝ ↦ g (toLp 2 ![u, q 1])) (partialU g q) (q 0) := by
  have hpt : (toLp 2 ![q 0, q 1] : ℝ²) = q := by ext i; fin_cases i <;> simp
  rw [partialU_eq_deriv hg]
  exact ((hpt.symm ▸ hg : DifferentiableAt ℝ g (toLp 2 ![q 0, q 1])).comp (q 0)
    ((contDiff_toLp2_of contDiff_id contDiff_const).differentiable (by simp) (q 0))).hasDerivAt
private lemma hasDerivAt_toLp3 {a b c : ℝ → ℝ} {t a' b' c' : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![a s, b s, c s] : ℝ³)) (toLp 2 ![a', b', c']) t := by
  rw [toLp3_decomp a b c]; refine (((ha.smul_const _).add (hb.smul_const _)).add
    (hc.smul_const _)).congr_deriv (by ext i; fin_cases i <;> simp)
private lemma partialU_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ² → E} {z : ℝ²} {d : E} (hf : DifferentiableAt ℝ f z)
    (hd : HasDerivAt (fun u : ℝ ↦ f (toLp 2 ![u, z 1])) d (z 0)) : partialU f z = d :=
  (partialU_eq_deriv hf).trans hd.deriv
private lemma partialV_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ² → E} {z : ℝ²} {d : E} (hf : DifferentiableAt ℝ f z)
    (hd : HasDerivAt (fun v : ℝ ↦ f (toLp 2 ![z 0, v])) d (z 1)) : partialV f z = d :=
  (partialV_eq_deriv hf).trans hd.deriv
private lemma planarJacDet_toLp2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    planarJacDet (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      partialU a z * partialV b z - partialU b z * partialV a z := by
  rw [planarJacDet_def, partialU_def, partialV_def, fderiv_toLp2 ha hb, fderiv_toLp2 ha hb]
  simp [← partialU_def, ← partialV_def]
private lemma inner_toLp3 (x y : ℝ³) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
private lemma cross3_apply (x y : ℝ³) : cross3 x y =
    toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := by
  ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

private lemma iteratedDeriv_pow_zero (m k : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ u ^ m) 0 = if k = m then (Nat.factorial m : ℝ) else 0 := by
  rw [iteratedDeriv_pow]; rcases Nat.lt_trichotomy k m with hlt | rfl | hgt
  · simp [hlt.ne, Nat.sub_ne_zero_of_lt hlt]
  · simp [Nat.descFactorial_self]
  · simp [hgt.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
private lemma iteratedDeriv_horizSlice (n : ℕ) {f : ℝ² → ℝ} {u v : ℝ}
    (hf : ContDiffAt ℝ ∞ f (toLp 2 ![u, v])) :
    iteratedDeriv n (fun t ↦ f (toLp 2 ![t, v])) u = (partialU^[n] f) (toLp 2 ![u, v]) := by
  induction n generalizing f u with
  | zero => simp
  | succ n ih =>
    have hc : ContinuousAt (fun t : ℝ ↦ (toLp 2 ![t, v] : ℝ²)) u :=
      (contDiff_toLp2_of contDiff_id contDiff_const).continuous.continuousAt
    have hd : deriv (fun t : ℝ ↦ f (toLp 2 ![t, v])) =ᶠ[𝓝 u]
        fun t ↦ partialU f (toLp 2 ![t, v]) :=
      (hc.tendsto.eventually (eventually_differentiableAt hf)).mono fun t ht ↦ by
        dsimp only; rw [partialU_eq_deriv ht]; simp
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, ih (hf.partialU (m := ∞) (by simp)),
      Function.iterate_succ_apply]

private lemma iteratedDeriv_linComb_horizSlice_pow {g : ℝ² → ℝ} (hg : ContDiff ℝ ∞ g)
    (a b : ℝ) (m i : ℕ) :
    iteratedDeriv i (fun u : ℝ ↦ a * g (toLp 2 ![u, 0]) + b * u ^ m) 0 =
      a * (partialU^[i] g) 0 + b * (if i = m then (Nat.factorial m : ℝ) else 0) := by
  have h1 : ContDiffAt ℝ ∞ (fun u : ℝ ↦ a * g (toLp 2 ![u, 0])) 0 :=
    contDiffAt_const.mul (hg.comp (contDiff_toLp2_of contDiff_id contDiff_const)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun u : ℝ ↦ b * u ^ m) 0 :=
    (contDiff_const.mul (contDiff_id.pow m)).contDiffAt
  rw [iteratedDeriv_fun_add (h1.of_le (by simp)) (h2.of_le (by simp)),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_horizSlice i hg.contDiffAt, toLp2_zero, iteratedDeriv_pow_zero]
private lemma isSurfaceAEquivAt_of_homeo {f g : ℝ² → ℝ³} {p₁ p₂ : ℝ²}
    (θ : Homeomorph ℝ² ℝ²) (Θ : Homeomorph ℝ³ ℝ³)
    (hθ_c : ContDiffAt ℝ ∞ (θ : ℝ² → ℝ²) p₁) (hθs_c : ContDiffAt ℝ ∞ (θ.symm : ℝ² → ℝ²) p₂)
    (hΘ_c : ContDiffAt ℝ ∞ (Θ : ℝ³ → ℝ³) (f p₁))
    (hΘs_c : ContDiffAt ℝ ∞ (Θ.symm : ℝ³ → ℝ³) (g p₂))
    (hθp : θ p₁ = p₂) (hΘp : Θ (f p₁) = g p₂) (heq : ∀ᶠ q in 𝓝 p₁, Θ (f q) = g (θ q)) :
    IsSurfaceAEquivAt f g p₁ p₂ :=
  ⟨θ.toOpenPartialHomeomorph, Θ.toOpenPartialHomeomorph, mem_univ p₁, hθp, hθ_c, hθs_c,
    mem_univ (f p₁), hΘp, hΘ_c, hΘs_c, heq.mono fun _ hq ↦ ⟨mem_univ _, hq⟩⟩
private lemma isSurfaceAEquivAt_comp_symm {f : ℝ² → ℝ³} (φ : OpenPartialHomeomorph ℝ² ℝ²)
    {p : ℝ²} (hp : p ∈ φ.source) (hφ_c : ContDiffAt ℝ ∞ φ p)
    (hφs_c : ContDiffAt ℝ ∞ φ.symm (φ p)) : IsSurfaceAEquivAt f (f ∘ φ.symm) p (φ p) :=
  ⟨φ, OpenPartialHomeomorph.refl ℝ³, hp, rfl, hφ_c, hφs_c, mem_univ _, by simp [φ.left_inv hp],
    contDiffAt_id, contDiffAt_id, eventually_of_mem (φ.open_source.mem_nhds hp) fun _ hq ↦
      ⟨mem_univ _, by simp [φ.left_inv hq]⟩⟩
private lemma frontal_of_rawNormal {f raw : ℝ² → ℝ³} {ρ : ℝ² → ℝ} (hf_c : ContDiff ℝ ∞ f)
    (hraw_c : ContDiff ℝ ∞ raw) (hρ_c : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ q : ℝ², 0 < ρ q)
    (hnorm_sq : ∀ q : ℝ², inner ℝ (raw q) (raw q) = ρ q)
    (hu : ∀ q : ℝ², inner ℝ (partialU f q) (raw q) = 0)
    (hv : ∀ q : ℝ², inner ℝ (partialV f q) (raw q) = 0) :
    let ν : ℝ² → ℝ³ := fun q ↦ (Real.sqrt (ρ q))⁻¹ • raw q
    IsFrontalOn f ν Set.univ ∧ ContDiff ℝ ∞ ν ∧ (∀ q : ℝ², ‖raw q‖ = Real.sqrt (ρ q)) := by
  intro ν
  have hnorm : ∀ q : ℝ², ‖raw q‖ = Real.sqrt (ρ q) := fun q ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (raw q)), ← real_inner_self_eq_norm_sq, hnorm_sq q]
  have hν_c : ContDiff ℝ ∞ ν := ((hρ_c.sqrt fun q ↦ (hρ_pos q).ne').inv
    fun q ↦ (Real.sqrt_pos.mpr (hρ_pos q)).ne').smul hraw_c
  refine ⟨⟨isOpen_univ, hf_c.contDiffOn, hν_c.contDiffOn, fun q _ ↦ ⟨?_,
    by simp [ν, real_inner_smul_right, hu q], by simp [ν, real_inner_smul_right, hv q]⟩⟩,
    hν_c, hnorm⟩
  have hp := Real.sqrt_pos.mpr (hρ_pos q); simp [ν, norm_smul, abs_of_pos hp, hnorm q, hp.ne']

/-! ### 2. Pullback, orthonormal frame alignment, coordinate straightenings, and 3-jets -/

private lemma pullback_secondKind_nullField {f ν : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²} {η : ℝ² → ℝ²}
    (hf : IsFrontOn f ν U) (hp : p ∈ U) (h2 : IsSecondKindNonDegenerateAt f ν p)
    (hη : IsFrontNullFieldAt f ν η p) (hη2 : iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0)
    (θ : OpenPartialHomeomorph ℝ² ℝ²) {Uθ : Set ℝ²} (hUθ_open : IsOpen Uθ) (h0Uθ : 0 ∈ Uθ)
    (hθ_on : ContDiffOn ℝ ∞ θ Uθ) (hθ0_src : 0 ∈ θ.source) (hθ0 : θ 0 = p)
    (hθs_c : ContDiffAt ℝ ∞ θ.symm p) :
    ∃ B : Set ℝ², IsOpen B ∧ 0 ∈ B ∧ B ⊆ Uθ ∧ IsFrontOn (f ∘ θ) (ν ∘ θ) B ∧
      IsSecondKindNonDegenerateAt (f ∘ θ) (ν ∘ θ) 0 ∧ ∃ η' : ℝ² → ℝ²,
        IsFrontNullFieldAt (f ∘ θ) (ν ∘ θ) η' 0 ∧
        iterDirDeriv η' 2 (signedAreaDensity (f ∘ θ) (ν ∘ θ)) 0 ≠ 0 := by
  have hθ_c := hθ_on.contDiffAt (hUθ_open.mem_nhds h0Uθ)
  have hθs0_c : ContDiffAt ℝ ∞ θ.symm (θ 0) := hθ0.symm ▸ hθs_c
  have hdet0 := planarJacDet_ne_zero_of_openPartialHomeomorph hθ0_src hθ_c hθs0_c
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hUθ_open.mem_nhds h0Uθ)
    (Filter.inter_mem (θ.open_source.mem_nhds hθ0_src) (Filter.inter_mem
      (hθ_c.continuousAt.tendsto.eventually (hθ0 ▸ hf.isFrontalOn.isOpen.mem_nhds hp))
      ((planarJacDet_contDiffAt hθ_c).continuousAt.eventually_ne hdet0))))
  have hf' : IsFrontOn (f ∘ θ) (ν ∘ θ) (Metric.ball 0 r) := hf.comp_diffeo Metric.isOpen_ball
    (hθ_on.mono fun _ hq ↦ (hr_sub hq).1) (fun _ hq ↦ (hr_sub hq).2.2.1)
    fun _ hq ↦ (hr_sub hq).2.2.2
  let η' : ℝ² → ℝ² := fun q ↦ fderiv ℝ θ.symm (θ q) (η (θ q))
  have hη'_c := contDiffAt_pullbackField hθ_c hθs0_c (hθ0 ▸ hη.1)
  have hinv0 := (fderiv_openPartialHomeomorph_comp_symm hθ0_src
    (hθ_c.differentiableAt (by simp)) (hθs0_c.differentiableAt (by simp))).1
  have hη'_0 : η' 0 ≠ 0 := fun hz ↦ hη.2.1 <| by
    have hp0 : fderiv ℝ θ 0 (η' 0) = η (θ 0) := DFunLike.congr_fun hinv0 (η (θ 0))
    simpa [hz, hθ0] using hp0.symm
  have hf_at := hf.isFrontalOn.contDiffOn_front.contDiffAt (hf.isFrontalOn.isOpen.mem_nhds hp)
  have hlam_eq : signedAreaDensity (f ∘ θ) (ν ∘ θ) =ᶠ[𝓝 (0 : ℝ²)]
      fun q ↦ planarJacDet θ q * (signedAreaDensity f ν ∘ θ) q :=
    (hθ_c.continuousAt.tendsto.eventually (hθ0 ▸ eventually_differentiableAt hf_at)).mp
      ((eventually_differentiableAt hθ_c).mono fun _ hθq hfq ↦ signedAreaDensity_comp hfq hθq)
  have hη'_null : IsFrontNullFieldAt (f ∘ θ) (ν ∘ θ) η' 0 := ⟨hη'_c, hη'_0, by
    filter_upwards [hlam_eq, Metric.ball_mem_nhds (0 : ℝ²) hr_pos,
      hθ_c.continuousAt.tendsto.eventually (hθ0 ▸ eventually_differentiableAt hf_at),
      eventually_differentiableAt hθ_c, hθ_c.continuousAt.tendsto.eventually
        (eventually_differentiableAt hθs0_c),
      hθ_c.continuousAt.tendsto.eventually (hθ0 ▸ hη.2.2)] with
        q hlamq hqB hfq hθq hθsq hnull hq0
    have hinv : fderiv ℝ θ q (η' q) = η (θ q) := by
      simpa [η'] using DFunLike.congr_fun
        (fderiv_openPartialHomeomorph_comp_symm (hr_sub hqB).2.1 hθq hθsq).1 (η (θ q))
    rw [fderiv_comp q hfq hθq, ContinuousLinearMap.comp_apply, hinv]
    exact hnull ((mul_eq_zero.mp (hlamq ▸ hq0)).resolve_left (hr_sub hqB).2.2.2)⟩
  have hlam_p_c := hf.isFrontalOn.contDiffAt_signedAreaDensity hp
  have hdir_pull (k : ℕ) : iterDirDeriv η' k (signedAreaDensity f ν ∘ θ) 0 =
      iterDirDeriv η k (signedAreaDensity f ν) p := by
    simpa [Function.comp_apply, hθ0] using (iterDirDeriv_pullback_eventuallyEq hθ0_src hθ_c
      hθs0_c (hθ0 ▸ hη.1) (hθ0 ▸ hlam_p_c) k).self_of_nhds
  have hlam0_val : (signedAreaDensity f ν ∘ θ) 0 = 0 := by dsimp; rw [hθ0]; exact h2.1.1
  have hlam_comp_c := (hθ0 ▸ hlam_p_c).comp 0 hθ_c
  have hdir1_lam' : dirDeriv η' (signedAreaDensity (f ∘ θ) (ν ∘ θ)) 0 = 0 := by
    rw [dirDeriv_def, hlam_eq.fderiv_eq (𝕜 := ℝ), ← dirDeriv_def,
      dirDeriv_mul_of_eq_zero ((planarJacDet_contDiffAt hθ_c).differentiableAt (by simp))
        (hlam_comp_c.differentiableAt (by simp)) hlam0_val, ← iterDirDeriv_one,
      (hdir_pull 1).trans (by simpa [iterDirDeriv_one] using h2.2 η hη), mul_zero]
  have hdir2_lam' : iterDirDeriv η' 2 (signedAreaDensity (f ∘ θ) (ν ∘ θ)) 0 =
      planarJacDet θ 0 * iterDirDeriv η 2 (signedAreaDensity f ν) p := by
    rw [iterDirDeriv_two, dirDeriv_def, (eventuallyEq_dirDeriv hlam_eq).fderiv_eq, ← dirDeriv_def,
      ← iterDirDeriv_two, iterDirDeriv_two_mul_of_eq_zero (hη'_c.of_le (by simp))
        ((planarJacDet_contDiffAt hθ_c).of_le (by simp)) (hlam_comp_c.of_le (by simp)) hlam0_val
        (by simpa [iterDirDeriv_one] using (hdir_pull 1).trans (h2.2 η hη)), hdir_pull 2]
  have hdlam'_ne : fderiv ℝ (signedAreaDensity (f ∘ θ) (ν ∘ θ)) 0 ≠ 0 := fun hzero ↦ by
    have hfm := (fderiv_fun_mul ((planarJacDet_contDiffAt hθ_c).differentiableAt (by simp))
      (hlam_comp_c.differentiableAt (by simp))).symm.trans (hlam_eq.fderiv_eq (𝕜 := ℝ) ▸ hzero)
    rw [hlam0_val, zero_smul, add_zero, smul_eq_zero] at hfm; have hc0 := hfm.resolve_left hdet0
    rw [fderiv_comp 0 ((hθ0 ▸ hlam_p_c).differentiableAt (by simp))
      (hθ_c.differentiableAt (by simp)), hθ0] at hc0
    have hmul := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L.comp (fderiv ℝ θ.symm p)) hc0
    rw [hθ0] at hinv0; simp only [ContinuousLinearMap.comp_assoc, hinv0,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.zero_comp] at hmul; exact h2.1.2 hmul
  exact ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
    (fun _ hq ↦ (hr_sub hq).1), hf', (hf'.isFrontalOn.isSecondKindNonDegenerateAt_iff_of_nullField
      (Metric.mem_ball_self hr_pos) ⟨by simpa [Function.comp_apply, hθ0, h2.1.1] using
        hlam_eq.self_of_nhds, hdlam'_ne⟩ hη'_null).mpr hdir1_lam',
    η', hη'_null, hdir2_lam' ▸ mul_ne_zero hdet0 hη2⟩

private lemma orthonormal_frame_normalize {f₀ ν₀ h₀ : ℝ² → ℝ³} {ε : ℝ → ℝ} {U₀ : Set ℝ²}
    (ha : IsSecondKindAdapted f₀ ν₀ h₀ ε U₀ 0) (h2 : IsSecondKindNonDegenerateAt f₀ ν₀ 0)
    (hη0 : ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f₀ ν₀ η 0 ∧
      iterDirDeriv η 2 (signedAreaDensity f₀ ν₀) 0 ≠ 0) :
    ∃ f₁ ν₁ : ℝ² → ℝ³, IsSurfaceAEquivAt f₀ f₁ 0 0 ∧ IsFrontOn f₁ ν₁ U₀ ∧
      IsSecondKindNonDegenerateAt f₁ ν₁ 0 ∧ (∃ η₁ : ℝ² → ℝ², IsFrontNullFieldAt f₁ ν₁ η₁ 0 ∧
        iterDirDeriv η₁ 2 (signedAreaDensity f₁ ν₁) 0 ≠ 0) ∧
      f₁ 0 = 0 ∧ ν₁ 0 = toLp 2 ![1, 0, 0] ∧
      partialU f₁ 0 = 0 ∧ 0 < partialV f₁ 0 2 ∧ partialU (fun q ↦ ν₁ q 1) 0 ≠ 0 := by
  have h0U : (0 : ℝ²) ∈ U₀ := ha.mem_domain
  have hfv_ne : partialV f₀ 0 ≠ 0 := fun h0 ↦ by
    have hp := ha.tripleProduct3_pos h0U; rw [h0, tripleProduct3_zero_mid] at hp; exact hp.false
  have hfv_norm_pos : 0 < ‖partialV f₀ 0‖ := norm_pos_iff.mpr hfv_ne
  let E₂ : ℝ³ := ‖partialV f₀ 0‖⁻¹ • partialV f₀ 0
  have hE₀_norm : ‖ν₀ 0‖ = 1 := ha.norm_normal_eq_one h0U
  have hE₂_norm : ‖E₂‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hfv_norm_pos, inv_mul_cancel₀ hfv_norm_pos.ne']
  have hE₂E₀ : inner ℝ E₂ (ν₀ 0) = 0 := by
    rw [real_inner_smul_left, ha.isFrontOn.isFrontalOn.inner_partialV_normal h0U, mul_zero]
  have hframe := (isRightHandedFrame3_iff E₂ (ν₀ 0) (cross3 E₂ (ν₀ 0))).mpr
    ⟨hE₂_norm, hE₀_norm, hE₂E₀, rfl⟩
  have hframe012 := (isRightHandedFrame3_iff (ν₀ 0) (cross3 E₂ (ν₀ 0)) E₂).mpr
    ⟨hE₀_norm, hframe.norm_b, hframe.inner_n_b, hframe.cross3_n_b.symm⟩
  let L_iso : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := hframe012.equiv isRightHandedFrame3_basisFun
  let L : ℝ³ ≃L[ℝ] ℝ³ := L_iso.toContinuousLinearEquiv
  have hL_tp (x y z : ℝ³) : tripleProduct3 (L x) (L y) (L z) = tripleProduct3 x y z := by
    change tripleProduct3 (L_iso x) (L_iso y) (L_iso z) = tripleProduct3 x y z
    rw [tripleProduct3_def, cross3_linearIsometryEquiv_of_det_one (hframe012.det_equiv_eq_one
      isRightHandedFrame3_basisFun) y z, L_iso.inner_map_map, ← tripleProduct3_def]
  let f₁ : ℝ² → ℝ³ := fun q ↦ L (f₀ q - f₀ 0); let ν₁ : ℝ² → ℝ³ := fun q ↦ L (ν₀ q)
  let Θ_hom : Homeomorph ℝ³ ℝ³ := (Homeomorph.subRight (f₀ 0)).trans L.toHomeomorph
  have hΘ_c : ContDiff ℝ ∞ (Θ_hom : ℝ³ → ℝ³) :=
    (L : ℝ³ →L[ℝ] ℝ³).contDiff.comp (contDiff_id.sub contDiff_const)
  have hΘs_c : ContDiff ℝ ∞ (Θ_hom.symm : ℝ³ → ℝ³) :=
    (L.symm : ℝ³ →L[ℝ] ℝ³).contDiff.add contDiff_const
  have hf₀_on := ha.isFrontOn
  have hf₀_d q (hq : q ∈ U₀) := (hf₀_on.isFrontalOn.contDiffOn_front.contDiffAt
    (ha.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hν₀_d q (hq : q ∈ U₀) := (hf₀_on.isFrontalOn.contDiffOn_normal.contDiffAt
    (ha.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hL_f₁ q w (hfq : DifferentiableAt ℝ f₀ q) : fderiv ℝ f₁ q w = L (fderiv ℝ f₀ q w) :=
    DFunLike.congr_fun ((L : ℝ³ →L[ℝ] ℝ³).hasFDerivAt.comp q
      (hfq.hasFDerivAt.sub_const _)).fderiv w
  have hL_ν₁ q w (hνq : DifferentiableAt ℝ ν₀ q) : fderiv ℝ ν₁ q w = L (fderiv ℝ ν₀ q w) :=
    DFunLike.congr_fun ((L : ℝ³ →L[ℝ] ℝ³).hasFDerivAt.comp q hνq.hasFDerivAt).fderiv w
  have hf₁_front : IsFrontOn f₁ ν₁ U₀ := ⟨⟨ha.isOpen,
    hΘ_c.contDiffOn.comp hf₀_on.isFrontalOn.contDiffOn_front (mapsTo_univ _ _),
    (L : ℝ³ →L[ℝ] ℝ³).contDiff.contDiffOn.comp hf₀_on.isFrontalOn.contDiffOn_normal
      (mapsTo_univ _ _), fun q hq ↦ ⟨(L_iso.norm_map _).trans
        (hf₀_on.isFrontalOn.norm_normal_eq_one hq),
        by rw [partialU_def, hL_f₁ q _ (hf₀_d q hq), ← partialU_def]
           exact (L_iso.inner_map_map _ _).trans (hf₀_on.isFrontalOn.inner_partialU_normal hq),
        by rw [partialV_def, hL_f₁ q _ (hf₀_d q hq), ← partialV_def]
           exact (L_iso.inner_map_map _ _).trans (hf₀_on.isFrontalOn.inner_partialV_normal hq)⟩⟩,
    fun q hq w hfw hνw ↦ by
      rw [hL_f₁ q w (hf₀_d q hq)] at hfw; rw [hL_ν₁ q w (hν₀_d q hq)] at hνw
      exact hf₀_on.legendrian_immersion hq (L.injective (hfw.trans (map_zero L).symm))
        (L.injective (hνw.trans (map_zero L).symm))⟩
  have hlam_eq : signedAreaDensity f₁ ν₁ =ᶠ[𝓝 (0 : ℝ²)] signedAreaDensity f₀ ν₀ :=
    Filter.eventually_of_mem (ha.isOpen.mem_nhds h0U) fun q hq ↦ by
      rw [signedAreaDensity_def, signedAreaDensity_def, partialU_def, partialV_def,
        hL_f₁ q _ (hf₀_d q hq), hL_f₁ q _ (hf₀_d q hq), ← partialU_def, ← partialV_def]
      exact hL_tp _ _ _
  obtain ⟨η₀, hη₀_null, hη₀_2⟩ := hη0
  have hη₁_null : IsFrontNullFieldAt f₁ ν₁ η₀ 0 := ⟨hη₀_null.1, hη₀_null.2.1, by
    filter_upwards [hlam_eq, hη₀_null.2.2, eventually_differentiableAt
      (hf₀_on.isFrontalOn.contDiffOn_front.contDiffAt (ha.isOpen.mem_nhds h0U))] with
        q hlamq hnull hfq hq0
    rw [hL_f₁ q (η₀ q) hfq, hnull (hlamq ▸ hq0), map_zero]⟩
  have hνu₁_1 : partialU (fun q ↦ ν₁ q 1) 0 ≠ 0 := by
    have hν₁_c := hf₁_front.isFrontalOn.contDiffOn_normal.contDiffAt (ha.isOpen.mem_nhds h0U)
    rw [partialU_def, fderiv_proj (hν₁_c.differentiableAt (by simp)) 1 _, hL_ν₁ 0 _ (hν₀_d 0 h0U),
      ← partialU_def, show ∀ W : ℝ³, W 1 = inner ℝ W (EuclideanSpace.basisFun (Fin 3) ℝ 1) from
        fun W ↦ by rw [inner_toLp3]; simp [EuclideanSpace.basisFun_apply],
      ← hframe012.equiv_apply_n isRightHandedFrame3_basisFun,
      show L (partialU ν₀ 0) = L_iso (partialU ν₀ 0) from rfl, L_iso.inner_map_map,
      real_inner_comm]
    have hb := (ha.basic_deriv_identities h0U).2.2.2.2
    simp only [sub_self, neg_zero, zero_mul, ha.eps_at_p, add_zero] at hb
    have hh_decomp := hframe012.eq_inner_smul_add (h₀ 0)
    rw [(real_inner_comm _ _).trans (ha.inner_h_normal h0U), zero_smul, zero_add] at hh_decomp
    have hL_ne : inner ℝ (h₀ 0) (partialU ν₀ 0) ≠ 0 := by simpa [skL_def] using ha.skL_ne_zero
    rw [hh_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show inner ℝ E₂ (partialU ν₀ 0) = 0 by rw [real_inner_smul_left, hb, mul_zero],
      mul_zero, add_zero] at hL_ne
    exact fun hz ↦ hL_ne (by rw [hz, mul_zero])
  refine ⟨f₁, ν₁, isSurfaceAEquivAt_of_homeo (Homeomorph.refl ℝ²) Θ_hom contDiffAt_id
      contDiffAt_id hΘ_c.contDiffAt hΘs_c.contDiffAt rfl (by simp [Θ_hom, f₁])
      (Eventually.of_forall fun _ ↦ rfl), hf₁_front,
    (hf₁_front.isFrontalOn.isSecondKindNonDegenerateAt_iff_of_nullField h0U
      ⟨hlam_eq.self_of_nhds ▸ h2.1.1, hlam_eq.fderiv_eq (𝕜 := ℝ) ▸ h2.1.2⟩ hη₁_null).mpr
      (by rw [dirDeriv_def, hlam_eq.fderiv_eq (𝕜 := ℝ), ← dirDeriv_def]; exact h2.2 η₀ hη₀_null),
    ⟨η₀, hη₁_null, by
      rw [iterDirDeriv_two, dirDeriv_def, (eventuallyEq_dirDeriv hlam_eq).fderiv_eq,
        ← dirDeriv_def, ← iterDirDeriv_two]; exact hη₀_2⟩, by simp [f₁], ?_, ?_, ?_, hνu₁_1⟩
  · rw [show ν₁ 0 = L_iso (ν₀ 0) from rfl, hframe012.equiv_apply_t isRightHandedFrame3_basisFun]
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  · have heq := ha.partialU_add_eq h0U
    simp only [sub_self, zero_smul, ha.eps_at_p, add_zero] at heq
    rw [partialU_def, hL_f₁ 0 _ (hf₀_d 0 h0U), ← partialU_def, heq, map_zero]
  · rw [partialV_def, hL_f₁ 0 _ (hf₀_d 0 h0U), ← partialV_def, show partialV f₀ 0 =
        ‖partialV f₀ 0‖ • E₂ by simp [E₂, hfv_norm_pos.ne'], map_smul,
      show L E₂ = L_iso E₂ from rfl, hframe012.equiv_apply_b isRightHandedFrame3_basisFun]
    simpa [EuclideanSpace.basisFun_apply] using hfv_norm_pos

private lemma straighten_secondKind_to_graph {f₁ ν₁ : ℝ² → ℝ³} {U₀ : Set ℝ²}
    (hf₁ : IsFrontOn f₁ ν₁ U₀) (h0U : (0 : ℝ²) ∈ U₀) (h2₁ : IsSecondKindNonDegenerateAt f₁ ν₁ 0)
    (hη₁ : ∃ η₁ : ℝ² → ℝ², IsFrontNullFieldAt f₁ ν₁ η₁ 0 ∧
      iterDirDeriv η₁ 2 (signedAreaDensity f₁ ν₁) 0 ≠ 0) (hf₁_0 : f₁ 0 = 0)
    (hν₁_0 : ν₁ 0 = toLp 2 ![1, 0, 0]) (hfu₁_0 : partialU f₁ 0 = 0) (hfv₁_2 : 0 < partialV f₁ 0 2)
    (hνu₁_1 : partialU (fun q ↦ ν₁ q 1) 0 ≠ 0) :
    ∃ (f₃ ν₃ : ℝ² → ℝ³) (U₃ : Set ℝ²), IsSurfaceAEquivAt f₁ f₃ 0 0 ∧ IsFrontOn f₃ ν₃ U₃ ∧
      (0 : ℝ²) ∈ U₃ ∧ IsSecondKindNonDegenerateAt f₃ ν₃ 0 ∧ (∃ η₃ : ℝ² → ℝ²,
        IsFrontNullFieldAt f₃ ν₃ η₃ 0 ∧ iterDirDeriv η₃ 2 (signedAreaDensity f₃ ν₃) 0 ≠ 0) ∧
      f₃ 0 = 0 ∧ ν₃ 0 = toLp 2 ![1, 0, 0] ∧ (∀ᶠ q in 𝓝 (0 : ℝ²), f₃ q 2 = q 1) ∧
      (∀ᶠ q in 𝓝 (0 : ℝ²), ν₃ q 0 ≠ 0 ∧ ν₃ q 1 = -q 0 * ν₃ q 0) := by
  have hU₀ := hf₁.isFrontalOn.isOpen; have hf₁_on := hf₁.isFrontalOn.contDiffOn_front
  have hν₁_on := hf₁.isFrontalOn.contDiffOn_normal
  have hf₁_c := hf₁_on.contDiffAt (hU₀.mem_nhds h0U)
  have hν₁_c := hν₁_on.contDiffAt (hU₀.mem_nhds h0U)
  let Φ₂ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, f₁ q 2]
  have hΦ₂_on : ContDiffOn ℝ ∞ Φ₂ U₀ := contDiffOn_toLp2_of (contDiff_coord2 0).contDiffOn
    ((contDiff_coord3 2).contDiffOn.comp hf₁_on (mapsTo_univ _ _))
  have hΦ₂_0 : Φ₂ 0 = 0 := by ext i; fin_cases i <;> simp [Φ₂, hf₁_0]
  have hf₁₂_d : DifferentiableAt ℝ (fun q ↦ f₁ q 2) 0 :=
    ((contDiff_coord3 2).contDiffAt.comp 0 hf₁_c).differentiableAt (by simp)
  have hf₁₂_u : partialU (fun q ↦ f₁ q 2) 0 = 0 := by
    rw [partialU_def, fderiv_proj (hf₁_c.differentiableAt (by simp)) 2 _, ← partialU_def, hfu₁_0]
    simp
  have hΦ₂_det : planarJacDet Φ₂ 0 ≠ 0 := by
    rw [planarJacDet_toLp2 (diff_coord2 0 0) hf₁₂_d, partialU_coord0, partialV_coord0, hf₁₂_u,
      partialV_def, fderiv_proj (hf₁_c.differentiableAt (by simp)) 2 _, ← partialV_def]
    simp [hfv₁_2.ne']
  obtain ⟨φ₂, δ₂, hδ₂_pos, hφ₂_coe, h0_φ₂, hball₂_tgt, hmaps₂, hφ₂s_on⟩ :=
    exists_openPartialHomeomorph_contDiffOn hU₀ h0U hΦ₂_on hΦ₂_det
  rw [hΦ₂_0] at hball₂_tgt hmaps₂ hφ₂s_on
  have h0W₂ : (0 : ℝ²) ∈ Metric.ball (0 : ℝ²) δ₂ := Metric.mem_ball_self hδ₂_pos
  have hφ₂_0 : φ₂ 0 = 0 := by rw [hφ₂_coe, hΦ₂_0]
  have hφ₂s_0 : φ₂.symm 0 = 0 := by simpa [hφ₂_0] using φ₂.left_inv h0_φ₂
  have hφ₂_c : ContDiffAt ℝ ∞ φ₂ 0 := hφ₂_coe ▸ hΦ₂_on.contDiffAt (hU₀.mem_nhds h0U)
  have hφ₂s_c : ContDiffAt ℝ ∞ φ₂.symm 0 := hφ₂s_on.contDiffAt (Metric.isOpen_ball.mem_nhds h0W₂)
  let ν₂ : ℝ² → ℝ³ := ν₁ ∘ φ₂.symm
  have hν₂_on : ContDiffOn ℝ ∞ ν₂ (Metric.ball 0 δ₂) :=
    hν₁_on.comp hφ₂s_on fun _ hq ↦ (hmaps₂ hq).2
  have hν₂_c := hν₂_on.contDiffAt (Metric.isOpen_ball.mem_nhds h0W₂)
  have hν₂_0 : ν₂ 0 = toLp 2 ![1, 0, 0] := by simp [ν₂, hφ₂s_0, hν₁_0]
  have hνu₂_1 : partialU (fun q ↦ ν₂ q 1) 0 ≠ 0 := by
    have hφ₂_fd : fderiv ℝ φ₂ 0 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      rw [← partialU_def, hφ₂_coe, partialU_def, fderiv_toLp2 (diff_coord2 0 0) hf₁₂_d]
      simp only [← partialU_def, partialU_coord0, hf₁₂_u]; ext i; fin_cases i <;> simp
    have hφ₂s_fd0 : fderiv ℝ φ₂.symm 0 (EuclideanSpace.single 0 1) =
        EuclideanSpace.single 0 1 := by
      have h1 := DFunLike.congr_fun (fderiv_openPartialHomeomorph_comp_symm h0_φ₂
        (hφ₂_c.differentiableAt (by simp)) ((hφ₂_0 ▸ hφ₂s_c).differentiableAt (by simp))).2
        (EuclideanSpace.single 0 1)
      rwa [hφ₂_0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hφ₂_fd] at h1
    have hν₁_1_d := ((contDiff_coord3 1).contDiffAt.comp 0 hν₁_c).differentiableAt (by simp)
    rw [partialU_def, show (fun q ↦ ν₂ q 1) = (fun q ↦ ν₁ q 1) ∘ φ₂.symm from rfl,
      fderiv_comp 0 (hφ₂s_0.symm ▸ hν₁_1_d) (hφ₂s_c.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hφ₂s_fd0, hφ₂s_0, ← partialU_def]; exact hνu₁_1
  obtain ⟨δ₂', hδ₂'_pos, hδ₂'_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (Metric.isOpen_ball.mem_nhds h0W₂) (((contDiff_coord3 0).continuous.continuousAt.comp
      hν₂_c.continuousAt).eventually_ne (by change ν₂ 0 0 ≠ 0; simp [hν₂_0])))
  have h0W₂' : (0 : ℝ²) ∈ Metric.ball (0 : ℝ²) δ₂' := Metric.mem_ball_self hδ₂'_pos
  have hν₂_on' := hν₂_on.mono fun _ hq ↦ (hδ₂'_sub hq).1
  let Φ₃ : ℝ² → ℝ² := fun q ↦ toLp 2 ![-(ν₂ q 1) / (ν₂ q 0), q 1]
  have hΦ₃_on : ContDiffOn ℝ ∞ Φ₃ (Metric.ball 0 δ₂') := contDiffOn_toLp2_of
    ((((contDiff_coord3 1).contDiffOn.comp hν₂_on' (mapsTo_univ _ _)).neg).div
      ((contDiff_coord3 0).contDiffOn.comp hν₂_on' (mapsTo_univ _ _)) fun _ hq ↦ (hδ₂'_sub hq).2)
    (contDiff_coord2 1).contDiffOn
  have hΦ₃_0 : Φ₃ 0 = 0 := by ext i; fin_cases i <;> simp [Φ₃, hν₂_0]
  have hν₂₀_c : ContDiffAt ℝ ∞ (fun q ↦ ν₂ q 0) 0 := (contDiff_coord3 0).contDiffAt.comp 0 hν₂_c
  have hν₂₁_c : ContDiffAt ℝ ∞ (fun q ↦ ν₂ q 1) 0 := (contDiff_coord3 1).contDiffAt.comp 0 hν₂_c
  have hν₂_0_ne : ν₂ 0 0 ≠ 0 := by simp [hν₂_0]
  have hΦ₃_fst_d : DifferentiableAt ℝ (fun q ↦ -(ν₂ q 1) / (ν₂ q 0)) 0 :=
    (hν₂₁_c.neg.div hν₂₀_c hν₂_0_ne).differentiableAt (by simp)
  have hΦ₃_det : planarJacDet Φ₃ 0 ≠ 0 := by
    have hΦ₃_u0 : partialU (fun q ↦ -(ν₂ q 1) / (ν₂ q 0)) 0 = -partialU (fun q ↦ ν₂ q 1) 0 :=
      partialU_of_hasDerivAt hΦ₃_fst_d
        ((((hasDerivAt_horizSlice_comp (hν₂₁_c.differentiableAt (by simp))).fun_neg).fun_div
          (hasDerivAt_horizSlice_comp (hν₂₀_c.differentiableAt (by simp)))
          (by simpa [toLp2_zero] using hν₂_0_ne)).congr_deriv (by simp [toLp2_zero, hν₂_0]))
    rw [planarJacDet_toLp2 hΦ₃_fst_d (diff_coord2 1 0), partialU_coord1, partialV_coord1, hΦ₃_u0]
    simp [hνu₂_1]
  obtain ⟨φ₃, δ₃, hδ₃_pos, hφ₃_coe, h0_φ₃, hball₃_tgt, hmaps₃, hφ₃s_on⟩ :=
    exists_openPartialHomeomorph_contDiffOn Metric.isOpen_ball h0W₂' hΦ₃_on hΦ₃_det
  rw [hΦ₃_0] at hball₃_tgt hmaps₃ hφ₃s_on
  have h0W₃ : (0 : ℝ²) ∈ Metric.ball (0 : ℝ²) δ₃ := Metric.mem_ball_self hδ₃_pos
  have hφ₃_0 : φ₃ 0 = 0 := by rw [hφ₃_coe, hΦ₃_0]
  let θ_tot : OpenPartialHomeomorph ℝ² ℝ² := φ₂.trans φ₃
  have h0_tot : (0 : ℝ²) ∈ θ_tot.source := ⟨h0_φ₂, by simpa [hφ₂_0] using h0_φ₃⟩
  have htot_0 : θ_tot 0 = 0 := by simp [θ_tot, hφ₂_0, hφ₃_0]
  have htots_0 : θ_tot.symm 0 = 0 := by simpa [htot_0] using θ_tot.left_inv h0_tot
  have htot_c : ContDiffAt ℝ ∞ θ_tot 0 :=
    (hφ₂_0 ▸ hφ₃_coe ▸ hΦ₃_on.contDiffAt (Metric.isOpen_ball.mem_nhds h0W₂')).comp 0 hφ₂_c
  have htots_on : ContDiffOn ℝ ∞ θ_tot.symm (Metric.ball 0 δ₃) :=
    hφ₂s_on.comp hφ₃s_on fun _ hq ↦ (hδ₂'_sub (hmaps₃ hq).2).1
  obtain ⟨η₁, hη₁_null, hη₁_2⟩ := hη₁
  obtain ⟨U₃, hU₃_open, h0U₃, _, hf₃_front, h2₃, η₃, hη₃_null, hη₃_2⟩ :=
    pullback_secondKind_nullField hf₁ h0U h2₁ hη₁_null hη₁_2 θ_tot.symm Metric.isOpen_ball h0W₃
      htots_on (htot_0 ▸ θ_tot.map_source h0_tot) htots_0 (htots_0 ▸ htot_c)
  let f₃ : ℝ² → ℝ³ := f₁ ∘ θ_tot.symm; let ν₃ : ℝ² → ℝ³ := ν₁ ∘ θ_tot.symm
  have haeq : IsSurfaceAEquivAt f₁ f₃ 0 0 := by
    have h := isSurfaceAEquivAt_comp_symm (f := f₁) θ_tot h0_tot htot_c
      (htot_0.symm ▸ htots_on.contDiffAt (Metric.isOpen_ball.mem_nhds h0W₃))
    rwa [htot_0] at h
  have hf₃_2 : ∀ᶠ q in 𝓝 (0 : ℝ²), f₃ q 2 = q 1 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0W₃) fun q hq ↦ by
      have h2 := congrArg (fun v : ℝ² ↦ v 1)
        (hφ₂_coe ▸ φ₂.right_inv (hball₂_tgt (hδ₂'_sub (hmaps₃ hq).2).1))
      have h3 := congrArg (fun v : ℝ² ↦ v 1) (hφ₃_coe ▸ φ₃.right_inv (hball₃_tgt hq))
      simpa [Φ₂, Φ₃, f₃, θ_tot] using h2.trans h3
  have hν₃_eq : ∀ᶠ q in 𝓝 (0 : ℝ²), ν₃ q 0 ≠ 0 ∧ ν₃ q 1 = -q 0 * ν₃ q 0 := by
    have hν₃_c := hf₃_front.isFrontalOn.contDiffOn_normal.contDiffAt (hU₃_open.mem_nhds h0U₃)
    filter_upwards [Metric.isOpen_ball.mem_nhds h0W₃,
      ((contDiff_coord3 0).continuous.continuousAt.comp hν₃_c.continuousAt).eventually_ne
        (by change ν₃ 0 0 ≠ 0; simp [ν₃, htots_0, hν₁_0])] with q hq hne0
    have h3_0 := congrArg (fun v : ℝ² ↦ v 0) (hφ₃_coe ▸ φ₃.right_inv (hball₃_tgt hq))
    have hne : ν₃ q 0 ≠ 0 := hne0
    have h3_mul := (div_eq_iff hne).mp (show -(ν₃ q 1) / ν₃ q 0 = q 0 from h3_0)
    exact ⟨hne, by linarith⟩
  exact ⟨f₃, ν₃, U₃, haeq, hf₃_front, h0U₃, h2₃, ⟨η₃, hη₃_null, hη₃_2⟩,
    by simp [f₃, htots_0, hf₁_0], by simp [ν₃, htots_0, hν₁_0], hf₃_2, hν₃_eq⟩

private lemma extract_swallowtail_jets {f₃ ν₃ : ℝ² → ℝ³} {U₃ : Set ℝ²} (hf₃ : IsFrontOn f₃ ν₃ U₃)
    (h0U₃ : (0 : ℝ²) ∈ U₃) (h2₃ : IsSecondKindNonDegenerateAt f₃ ν₃ 0)
    (hη₃ : ∃ η₃ : ℝ² → ℝ², IsFrontNullFieldAt f₃ ν₃ η₃ 0 ∧
      iterDirDeriv η₃ 2 (signedAreaDensity f₃ ν₃) 0 ≠ 0) (hν₃_0 : ν₃ 0 = toLp 2 ![1, 0, 0])
    (hf₃_2 : ∀ᶠ q in 𝓝 (0 : ℝ²), f₃ q 2 = q 1)
    (hν₃_eq : ∀ᶠ q in 𝓝 (0 : ℝ²), ν₃ q 0 ≠ 0 ∧ ν₃ q 1 = -q 0 * ν₃ q 0) :
    (∀ᶠ q in 𝓝 (0 : ℝ²), partialU (fun r ↦ f₃ r 0) q = q 0 * partialU (fun r ↦ f₃ r 1) q) ∧
      partialU (fun r ↦ f₃ r 1) 0 = 0 ∧ partialU (partialU (fun r ↦ f₃ r 1)) 0 = 0 ∧
      partialV (partialU (fun r ↦ f₃ r 1)) 0 ≠ 0 ∧
      partialU (partialU (partialU (fun r ↦ f₃ r 1))) 0 ≠ 0 := by
  let X : ℝ² → ℝ := fun q ↦ f₃ q 0; let Y : ℝ² → ℝ := fun q ↦ f₃ q 1
  have hU₃ := hf₃.isFrontalOn.isOpen
  have hf₃_c := hf₃.isFrontalOn.contDiffOn_front.contDiffAt (hU₃.mem_nhds h0U₃)
  have hν₃_c := hf₃.isFrontalOn.contDiffOn_normal.contDiffAt (hU₃.mem_nhds h0U₃)
  have hX_c : ContDiffAt ℝ ∞ X 0 := (contDiff_coord3 0).contDiffAt.comp 0 hf₃_c
  have hY_c : ContDiffAt ℝ ∞ Y 0 := (contDiff_coord3 1).contDiffAt.comp 0 hf₃_c
  have hf₃_eq_ev : f₃ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ toLp 2 ![X q, Y q, q 1] :=
    hf₃_2.mono fun q hq2 ↦ by ext i; fin_cases i <;> simp [X, Y, hq2]
  have hpu_X : ∀ᶠ q in 𝓝 (0 : ℝ²), partialU X q = q 0 * partialU Y q := by
    filter_upwards [hf₃_eq_ev.eventually_nhds, hν₃_eq, hU₃.mem_nhds h0U₃,
      eventually_differentiableAt hX_c, eventually_differentiableAt hY_c] with
        q (hqf : f₃ =ᶠ[𝓝 q] _) hνq hqU hXq hYq
    have horth : partialU X q * ν₃ q 0 + partialU Y q * (-q 0 * ν₃ q 0) = 0 := by
      simpa [partialU_congr hqf, partialU_toLp3 hXq hYq (diff_coord2 1 q), partialU_coord1,
        inner_toLp3, hνq.2] using hf₃.isFrontalOn.inner_partialU_normal hqU
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (partialU X q - q 0 * partialU Y q) * ν₃ q 0 = 0)).resolve_right hνq.1)
  have hlam_eq : signedAreaDensity f₃ ν₃ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ partialU Y q / ν₃ q 0 := by
    filter_upwards [hf₃_eq_ev.eventually_nhds, hν₃_eq, hpu_X, hU₃.mem_nhds h0U₃,
      eventually_differentiableAt hX_c, eventually_differentiableAt hY_c] with
        q (hqf : f₃ =ᶠ[𝓝 q] _) hνq hXuq hqU hXq hYq
    have hfu : partialU f₃ q = toLp 2 ![q 0 * partialU Y q, partialU Y q, 0] := by
      rw [partialU_congr hqf, partialU_toLp3 hXq hYq (diff_coord2 1 q), hXuq, partialU_coord1]
    have hfv : partialV f₃ q = toLp 2 ![partialV X q, partialV Y q, 1] := by
      rw [partialV_congr hqf, partialV_toLp3 hXq hYq (diff_coord2 1 q), partialV_coord1]
    have hnorm : ν₃ q 0 ^ 2 + (-q 0 * ν₃ q 0) ^ 2 + ν₃ q 2 ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) (hf₃.isFrontalOn.norm_normal_eq_one hqU)
      rw [← real_inner_self_eq_norm_sq, inner_toLp3, hνq.2] at hn; linarith
    have hfv_orth : partialV X q * ν₃ q 0 + partialV Y q * (-q 0 * ν₃ q 0) + ν₃ q 2 = 0 := by
      simpa [hfv, inner_toLp3, hνq.2] using hf₃.isFrontalOn.inner_partialV_normal hqU
    have hn2 : ν₃ q 2 = ν₃ q 0 * (q 0 * partialV Y q - partialV X q) := by linarith
    have htp : tripleProduct3 (partialU f₃ q) (partialV f₃ q) (ν₃ q) = partialU Y q *
        (ν₃ q 0 + q 0 ^ 2 * ν₃ q 0 + (q 0 * partialV Y q - partialV X q) * ν₃ q 2) := by
      rw [tripleProduct3_def, hfu, hfv, cross3_apply, inner_toLp3]; simp [hνq.2]; ring
    rw [signedAreaDensity_def, htp, eq_div_iff hνq.1, mul_assoc,
      show (ν₃ q 0 + q 0 ^ 2 * ν₃ q 0 + (q 0 * partialV Y q - partialV X q) * ν₃ q 2) *
        ν₃ q 0 = ν₃ q 0 ^ 2 + (-q 0 * ν₃ q 0) ^ 2 + ν₃ q 2 ^ 2 by rw [hn2]; ring,
      hnorm, mul_one]
  obtain ⟨η₃, hη₃_null, hη₃_2⟩ := hη₃
  let lam₃ : ℝ² → ℝ := signedAreaDensity f₃ ν₃
  have hlam₃_c : ContDiffAt ℝ ∞ lam₃ 0 := hf₃.isFrontalOn.contDiffAt_signedAreaDensity h0U₃
  have hlam₃_0 : lam₃ 0 = 0 := h2₃.1.1
  have hη₃_1_eq0 : ∀ᶠ q in 𝓝 (0 : ℝ²), lam₃ q = 0 → η₃ q 1 = 0 := by
    filter_upwards [hf₃_2.eventually_nhds, hη₃_null.2.2, eventually_differentiableAt hf₃_c] with
      q (hq2 : (fun r ↦ f₃ r 2) =ᶠ[𝓝 q] fun r ↦ r 1) hnull hfq hlam0
    have h0 : fderiv ℝ (fun r ↦ f₃ r 2) q (η₃ q) = 0 := by
      rw [fderiv_proj hfq 2, hnull hlam0]; simp
    rwa [hq2.fderiv_eq, fderiv_coord2] at h0
  obtain ⟨μ, hμ_c, hη₃_1_fac⟩ := exists_mul_of_eq_zero_on_levelSet hlam₃_c hlam₃_0 h2₃.1.2
    ((contDiff_coord2 1).contDiffAt.comp 0 hη₃_null.1) hη₃_1_eq0
  have hη₃_1_0 : η₃ 0 1 = 0 := by simpa [lam₃, h2₃.1.1] using hη₃_1_fac.self_of_nhds
  have hη₃_0_0 : η₃ 0 0 ≠ 0 := fun h0 ↦ hη₃_null.2.1 (by ext i; fin_cases i <;> assumption)
  have hlam₃_u0 : partialU lam₃ 0 = 0 := by
    have hdir := h2₃.2 η₃ hη₃_null
    rw [dirDeriv_eq_add, hη₃_1_0, zero_smul, add_zero, smul_eq_mul] at hdir
    exact (mul_eq_zero.mp hdir).resolve_left hη₃_0_0
  have hlam₃_v0 : partialV lam₃ 0 ≠ 0 := fun h0 ↦ h2₃.1.2 <| ContinuousLinearMap.ext fun w ↦ by
    rw [fderiv_eq_partialU_add_partialV, hlam₃_u0, h0, smul_zero, smul_zero, add_zero]; rfl
  have hlam_d : DifferentiableAt ℝ lam₃ 0 := hlam₃_c.differentiableAt (by simp)
  have hlamu_d : DifferentiableAt ℝ (partialU lam₃) 0 :=
    (hlam₃_c.partialU (m := 1) (by simp)).differentiableAt one_ne_zero
  have hlam₃_uu0 : partialU (partialU lam₃) 0 ≠ 0 := by
    have hdir_ev : dirDeriv η₃ lam₃ =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ η₃ q 0 * partialU lam₃ q + (μ q * partialV lam₃ q) * lam₃ q :=
      hη₃_1_fac.mono fun q (hq : η₃ q 1 = μ q * lam₃ q) ↦ by
        rw [dirDeriv_eq_add, hq]; simp only [smul_eq_mul]; ring
    have hdir_u0 : partialU (dirDeriv η₃ lam₃) 0 = η₃ 0 0 * partialU (partialU lam₃) 0 := by
      have hη0_d : DifferentiableAt ℝ (fun q ↦ η₃ q 0) 0 :=
        ((contDiff_coord2 0).contDiffAt.comp 0 hη₃_null.1).differentiableAt (by simp)
      have hcoef_d : DifferentiableAt ℝ (fun q ↦ μ q * partialV lam₃ q) 0 :=
        (hμ_c.differentiableAt (by simp)).fun_mul
          ((hlam₃_c.partialV (m := 1) (by simp)).differentiableAt one_ne_zero)
      rw [partialU_congr hdir_ev, partialU_add (hη0_d.fun_mul hlamu_d) (hcoef_d.fun_mul hlam_d),
        partialU_mul hη0_d hlamu_d, partialU_mul hcoef_d hlam_d, hlam₃_u0, hlam₃_0,
        mul_zero, zero_add, mul_zero, zero_add, mul_zero, add_zero]
    rw [iterDirDeriv_two, dirDeriv_eq_add, hη₃_1_0, zero_smul, add_zero, smul_eq_mul, hdir_u0]
      at hη₃_2
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hη₃_2)
  have hYu_fac : partialU Y =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ ν₃ q 0 * lam₃ q :=
    (hlam_eq.and hν₃_eq).mono fun q ⟨hlamq, hνq⟩ ↦ by
      change partialU Y q = ν₃ q 0 * signedAreaDensity f₃ ν₃ q
      rw [hlamq, mul_div_cancel₀ _ hνq.1]
  have hν₀_c : ContDiffAt ℝ ∞ (fun q ↦ ν₃ q 0) 0 := (contDiff_coord3 0).contDiffAt.comp 0 hν₃_c
  have hν₀0 : ν₃ 0 0 = 1 := by simp [hν₃_0]
  have hν₀_d := hν₀_c.differentiableAt (by simp)
  have hYu0 : partialU Y 0 = 0 := by simpa [hlam₃_0] using hYu_fac.self_of_nhds
  have hYuu0 : partialU (partialU Y) 0 = 0 := by rw [partialU_congr hYu_fac,
    partialU_mul hν₀_d hlam_d, hlam₃_0, hlam₃_u0, mul_zero, mul_zero, add_zero]
  have hYvu0 : partialV (partialU Y) 0 ≠ 0 := by rw [partialV_congr hYu_fac,
    partialV_mul hν₀_d hlam_d, hlam₃_0, hν₀0, mul_zero, zero_add, one_mul]; exact hlam₃_v0
  have hYuuu0 : partialU (partialU (partialU Y)) 0 ≠ 0 := by
    have hpu_Yu : partialU (partialU Y) =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ partialU (fun r ↦ ν₃ r 0) q * lam₃ q + ν₃ q 0 * partialU lam₃ q := by
      filter_upwards [hYu_fac.eventually_nhds, eventually_differentiableAt hν₀_c,
        eventually_differentiableAt hlam₃_c] with q hq hνq hlamq
      exact (partialU_congr hq).trans (partialU_mul hνq hlamq)
    have hν₀u_d := (hν₀_c.partialU (m := 1) (by simp)).differentiableAt one_ne_zero
    rw [partialU_congr hpu_Yu, partialU_add (hν₀u_d.fun_mul hlam_d) (hν₀_d.fun_mul hlamu_d),
      partialU_mul hν₀u_d hlam_d, partialU_mul hν₀_d hlamu_d]
    simpa [hlam₃_0, hlam₃_u0, hν₀0] using hlam₃_uu0
  exact ⟨hpu_X, hYu0, hYuu0, hYvu0, hYuuu0⟩

/-! ### 3. Axis shift, rescaling, and global potential cutoff (`f₃ → f₅ → f₆`) -/

private lemma axis_cutoff_near_zero {g : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U) (h0U : 0 ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hg0 : g 0 = 0) :
    ∃ ax : ℝ → ℝ, ContDiff ℝ ∞ ax ∧ ax 0 = 0 ∧ ax =ᶠ[𝓝 (0 : ℝ)] fun v ↦ g (toLp 2 ![0, v]) := by
  have hc := contDiff_toLp2_of (contDiff_const (c := (0 : ℝ))) contDiff_id
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.continuous.continuousAt.tendsto.eventually (toLp2_zero.symm ▸ hU.mem_nhds h0U))
  obtain ⟨ax, hax, _, _, V, hV, h0V, _, heq⟩ :=
    ContDiffOn.exists_contDiff_eqOn_of_isCompact isCompact_singleton Metric.isOpen_ball
      (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))
      (hg.comp hc.contDiffOn fun _ hv ↦ hsub hv)
  exact ⟨ax, hax, by rw [heq (h0V rfl)]; simp [toLp2_zero, hg0],
    Filter.eventually_of_mem (hV.mem_nhds (h0V rfl)) fun _ hv ↦ heq hv⟩

private lemma axis_shift_rescale_cutoff {f₃ ν₃ : ℝ² → ℝ³} {U₃ : Set ℝ²}
    (hf₃ : IsFrontOn f₃ ν₃ U₃) (h0U₃ : (0 : ℝ²) ∈ U₃) (hf₃_0 : f₃ 0 = 0)
    (hf₃_2 : ∀ᶠ q in 𝓝 (0 : ℝ²), f₃ q 2 = q 1) (hpu_X : ∀ᶠ q in 𝓝 (0 : ℝ²),
      partialU (fun q ↦ f₃ q 0) q = q 0 * partialU (fun q ↦ f₃ q 1) q)
    (hYu0 : partialU (fun q ↦ f₃ q 1) 0 = 0) (hYuu0 : partialU (partialU (fun q ↦ f₃ q 1)) 0 = 0)
    (hYvu0 : partialV (partialU (fun q ↦ f₃ q 1)) 0 ≠ 0)
    (hYuuu0 : partialU (partialU (partialU (fun q ↦ f₃ q 1))) 0 ≠ 0) :
    ∃ Z : ℝ² → ℝ, ContDiff ℝ ∞ Z ∧ IsSurfaceAEquivAt f₃
        (fun q : ℝ² ↦ (toLp 2 ![Z q - q 0 * partialU Z q, -partialU Z q, q 1] : ℝ³)) 0 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℝ), Z (toLp 2 ![0, v]) = 0 ∧ partialU Z (toLp 2 ![0, v]) = 0) ∧
      (partialU^[2] Z) 0 = 0 ∧ (partialU^[3] Z) 0 = 0 ∧ (partialU^[4] Z) 0 = -24 ∧
      partialV Z 0 = 0 ∧ partialU (partialV Z) 0 = 0 ∧
      partialU (partialU (partialV Z)) 0 = -2 := by
  let X : ℝ² → ℝ := fun q ↦ f₃ q 0; let Y : ℝ² → ℝ := fun q ↦ f₃ q 1
  have hU₃ := hf₃.isFrontalOn.isOpen
  have hX_on : ContDiffOn ℝ ∞ X U₃ :=
    (contDiff_coord3 0).contDiffOn.comp hf₃.isFrontalOn.contDiffOn_front (mapsTo_univ _ _)
  have hY_on : ContDiffOn ℝ ∞ Y U₃ :=
    (contDiff_coord3 1).contDiffOn.comp hf₃.isFrontalOn.contDiffOn_front (mapsTo_univ _ _)
  have hX_c := hX_on.contDiffAt (hU₃.mem_nhds h0U₃)
  have hY_c := hY_on.contDiffAt (hU₃.mem_nhds h0U₃)
  have hX0 : X 0 = 0 := by simp [X, hf₃_0]
  have hY0 : Y 0 = 0 := by simp [Y, hf₃_0]
  obtain ⟨xAxis, hxAxis_c, hxAxis0, hxAxis_ev⟩ := axis_cutoff_near_zero hU₃ h0U₃ hX_on hX0
  obtain ⟨yAxis, hyAxis_c, hyAxis0, hyAxis_ev⟩ := axis_cutoff_near_zero hU₃ h0U₃ hY_on hY0
  let a₃ : ℝ := partialU (partialU (partialU Y)) 0; let b₁ : ℝ := partialV (partialU Y) 0
  let c₂ : ℝ := 24 / a₃; let β : ℝ := 2 / (c₂ * b₁)
  have hc₂_ne : c₂ ≠ 0 := div_ne_zero (by norm_num) hYuuu0
  have hβ_ne : β ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero hc₂_ne hYvu0)
  let S_sc : ℝ² ≃L[ℝ] ℝ² := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ toLp 2 ![q 0, β * q 1], invFun := fun q ↦ toLp 2 ![q 0, β⁻¹ * q 1],
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add],
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm],
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ_ne],
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hβ_ne] }
  let Θf (W : ℝ³) : ℝ³ :=
    toLp 2 ![c₂ * (W 0 - xAxis (W 2)), c₂ * (W 1 - yAxis (W 2)), β⁻¹ * W 2]
  let Θg (W : ℝ³) : ℝ³ :=
    toLp 2 ![c₂⁻¹ * W 0 + xAxis (β * W 2), c₂⁻¹ * W 1 + yAxis (β * W 2), β * W 2]
  have hΘf_c : ContDiff ℝ ∞ Θf := contDiff_toLp3_of
    (contDiff_const.mul ((contDiff_coord3 0).sub (hxAxis_c.comp (contDiff_coord3 2))))
    (contDiff_const.mul ((contDiff_coord3 1).sub (hyAxis_c.comp (contDiff_coord3 2))))
    (contDiff_const.mul (contDiff_coord3 2))
  have hΘg_c : ContDiff ℝ ∞ Θg := contDiff_toLp3_of
    ((contDiff_const.mul (contDiff_coord3 0)).add (hxAxis_c.comp (contDiff_const.mul
      (contDiff_coord3 2)))) ((contDiff_const.mul (contDiff_coord3 1)).add
      (hyAxis_c.comp (contDiff_const.mul (contDiff_coord3 2))))
    (contDiff_const.mul (contDiff_coord3 2))
  let Θ₃₅ : Homeomorph ℝ³ ℝ³ := ⟨⟨Θf, Θg,
    fun _ ↦ by ext i; fin_cases i <;>
      simp [Θf, Θg, mul_inv_cancel_left₀ hβ_ne, inv_mul_cancel_left₀ hc₂_ne],
    fun _ ↦ by ext i; fin_cases i <;>
      simp [Θf, Θg, inv_mul_cancel_left₀ hβ_ne, mul_inv_cancel_left₀ hc₂_ne]⟩,
    hΘf_c.continuous, hΘg_c.continuous⟩
  let X₂ : ℝ² → ℝ := fun q ↦ c₂ * (X (S_sc q) - xAxis (β * q 1))
  let Y₂ : ℝ² → ℝ := fun q ↦ c₂ * (Y (S_sc q) - yAxis (β * q 1))
  let f₅ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![X₂ q, Y₂ q, q 1]
  have h_ax_on {g : ℝ² → ℝ} {ax : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g U₃) (hax : ContDiff ℝ ∞ ax) :
      ContDiffOn ℝ ∞ (fun q ↦ c₂ * (g (S_sc q) - ax (β * q 1))) (S_sc ⁻¹' U₃) :=
    contDiffOn_const.mul ((hg.comp (S_sc : ℝ² →L[ℝ] ℝ²).contDiff.contDiffOn fun _ h ↦ h).sub
      (hax.contDiffOn.comp (contDiffOn_const.mul (contDiff_coord2 1).contDiffOn)
        (mapsTo_univ _ _)))
  have hX₂_on : ContDiffOn ℝ ∞ X₂ (S_sc ⁻¹' U₃) := h_ax_on hX_on hxAxis_c
  have hY₂_on : ContDiffOn ℝ ∞ Y₂ (S_sc ⁻¹' U₃) := h_ax_on hY_on hyAxis_c
  have hS₀ : S_sc ⁻¹' U₃ ∈ 𝓝 (0 : ℝ²) :=
    (hU₃.preimage S_sc.continuous).mem_nhds (by simpa using h0U₃)
  have hX₂_c : ContDiffAt ℝ ∞ X₂ 0 := hX₂_on.contDiffAt hS₀
  have hY₂_c : ContDiffAt ℝ ∞ Y₂ 0 := hY₂_on.contDiffAt hS₀
  have hf₅_0 : f₅ 0 = 0 := by ext i; fin_cases i <;> simp [f₅, X₂, Y₂, hX0, hY0, hxAxis0, hyAxis0]
  have haeq₃₅ : IsSurfaceAEquivAt f₃ f₅ 0 0 := isSurfaceAEquivAt_of_homeo S_sc.symm.toHomeomorph
    Θ₃₅ (S_sc.symm : ℝ² →L[ℝ] ℝ²).contDiff.contDiffAt (S_sc : ℝ² →L[ℝ] ℝ²).contDiff.contDiffAt
    hΘf_c.contDiffAt hΘg_c.contDiffAt (map_zero S_sc.symm)
    (by simp [Θ₃₅, Θf, hf₃_0, hxAxis0, hyAxis0, hf₅_0]) (hf₃_2.mono fun q hq ↦ by
      ext i; fin_cases i <;> simp [Θ₃₅, Θf, f₅, X₂, Y₂, X, Y, hq, S_sc.apply_symm_apply q,
        show (S_sc.symm q) 1 = β⁻¹ * q 1 by simp [S_sc], mul_inv_cancel_left₀ hβ_ne])
  have hpu_sub_sc {g : ℝ² → ℝ} {ax : ℝ → ℝ} (hax : ContDiff ℝ ∞ ax) {q : ℝ²}
      (hg : DifferentiableAt ℝ g (S_sc q)) :
      partialU (fun r ↦ c₂ * (g (S_sc r) - ax (β * r 1))) q = c₂ * partialU g (S_sc q) := by
    refine partialU_of_hasDerivAt (((hg.comp q (S_sc : ℝ² →L[ℝ] ℝ²).differentiableAt).sub
      ((hax.differentiable (by simp) _).comp q ((diff_coord2 1 q).const_mul β))).const_mul c₂) ?_
    rw [show (fun t : ℝ ↦ c₂ * (g (S_sc (toLp 2 ![t, q 1])) - ax (β * (toLp 2 ![t, q 1] : ℝ²) 1)))
      = fun t ↦ c₂ * (g (toLp 2 ![t, (S_sc q) 1]) - ax (β * q 1)) from funext fun t ↦ by
        rw [show S_sc (toLp 2 ![t, q 1]) = toLp 2 ![t, (S_sc q) 1] by
          ext i; fin_cases i <;> simp [S_sc]]; rfl]
    simpa [S_sc] using ((hasDerivAt_horizSlice_comp hg).sub_const (ax (β * q 1))).const_mul c₂
  have hpu_scale {g : ℝ² → ℝ} {q : ℝ²} (hg : DifferentiableAt ℝ g (S_sc q)) :
      partialU (fun r ↦ c₂ * g (S_sc r)) q = c₂ * partialU g (S_sc q) := by
    simpa only [sub_zero] using hpu_sub_sc (contDiff_const (c := (0 : ℝ))) hg
  have hpv_scale {g : ℝ² → ℝ} {q : ℝ²} (hg : DifferentiableAt ℝ g (S_sc q)) :
      partialV (fun r ↦ c₂ * g (S_sc r)) q = c₂ * β * partialV g (S_sc q) := by
    have hd : HasFDerivAt (fun r ↦ c₂ * g (S_sc r))
        (c₂ • (fderiv ℝ g (S_sc q)).comp (S_sc : ℝ² →L[ℝ] ℝ²)) q :=
      (hg.hasFDerivAt.comp q (S_sc : ℝ² →L[ℝ] ℝ²).hasFDerivAt).const_mul c₂
    rw [partialV_def, hd.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
      show (S_sc : ℝ² →L[ℝ] ℝ²) (EuclideanSpace.single 1 1) = β • EuclideanSpace.single 1 1 by
        ext i; fin_cases i <;> simp [S_sc],
      map_smul, smul_eq_mul, smul_eq_mul, ← partialV_def]; ring
  have hpu_X₂ : ∀ᶠ q in 𝓝 (0 : ℝ²), partialU X₂ q = q 0 * partialU Y₂ q :=
    (S_sc.continuous.continuousAt.tendsto.eventually ((map_zero S_sc).symm ▸
      hpu_X.and ((eventually_differentiableAt hX_c).and (eventually_differentiableAt hY_c)))).mono
      fun q ⟨hXu, hXd, hYd⟩ ↦ by
        change partialU (fun r ↦ c₂ * (X (S_sc r) - xAxis (β * r 1))) q =
          q 0 * partialU (fun r ↦ c₂ * (Y (S_sc r) - yAxis (β * r 1))) q
        rw [hpu_sub_sc hxAxis_c hXd, hpu_sub_sc hyAxis_c hYd, hXu]; simp only [S_sc]; simp; ring
  let Z_raw : ℝ² → ℝ := fun q ↦ X₂ q - q 0 * Y₂ q
  obtain ⟨rz, hrz, hrz_sub⟩ := Metric.mem_nhds_iff.mp hS₀
  obtain ⟨Z, hZ_c, _, _, Vz, hVz_open, h0Vz, _, hZ_eq⟩ :=
    ContDiffOn.exists_contDiff_eqOn_of_isCompact isCompact_singleton Metric.isOpen_ball
      (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hrz))
      ((hX₂_on.sub ((contDiff_coord2 0).contDiffOn.mul hY₂_on)).mono hrz_sub)
  have hZ_ev : Z =ᶠ[𝓝 (0 : ℝ²)] Z_raw :=
    Filter.eventually_of_mem (hVz_open.mem_nhds (h0Vz rfl)) fun _ hv ↦ hZ_eq hv
  have hpu_Z_ev : partialU Z =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ -Y₂ q := by
    filter_upwards [hZ_ev.eventually_nhds, hpu_X₂, eventually_differentiableAt hX₂_c,
      eventually_differentiableAt hY₂_c] with q (hZq : Z =ᶠ[𝓝 q] Z_raw) hXu hX2d hY2d
    rw [partialU_congr hZq]; change partialU (fun r ↦ X₂ r - r 0 * Y₂ r) q = -Y₂ q
    rw [partialU_sub hX2d ((diff_coord2 0 q).fun_mul hY2d),
      partialU_mul (diff_coord2 0 q) hY2d, hXu, partialU_coord0]; ring
  let f₆ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![Z q - q 0 * partialU Z q, -partialU Z q, q 1]
  have hf₅₆ : f₅ =ᶠ[𝓝 (0 : ℝ²)] f₆ := (hZ_ev.and hpu_Z_ev).mono fun q ⟨hZq, hpuZq⟩ ↦ by
    ext i; fin_cases i <;> [ (dsimp [f₅, f₆]; rw [hZq, hpuZq]; dsimp [Z_raw]; ring);
      (dsimp [f₅, f₆]; rw [hpuZq, neg_neg]); rfl ]
  have haeq₅₆ : IsSurfaceAEquivAt f₅ f₆ 0 0 := isSurfaceAEquivAt_of_homeo (Homeomorph.refl ℝ²)
    (Homeomorph.refl ℝ³) contDiffAt_id contDiffAt_id contDiffAt_id contDiffAt_id rfl
    hf₅₆.self_of_nhds hf₅₆
  let axisMap : ℝ → ℝ² := fun v ↦ toLp 2 ![0, v]
  have haxis_van : ∀ᶠ v in 𝓝 (0 : ℝ), Z (axisMap v) = 0 ∧ partialU Z (axisMap v) = 0 := by
    have hax_sub (v : ℝ) : S_sc (axisMap v) = axisMap (β * v) := by
      ext i; fin_cases i <;> simp [S_sc, axisMap]
    have hβ_t : Tendsto (fun v : ℝ ↦ β * v) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul β).continuousAt (x := (0 : ℝ)).tendsto
    have hax_t : Tendsto axisMap (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ²)) := by
      simpa [axisMap, toLp2_zero] using ((contDiff_toLp2_of (contDiff_const (c := (0 : ℝ)))
        contDiff_id).continuous.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [hax_t.eventually hZ_ev, hax_t.eventually hpu_Z_ev,
      hβ_t.eventually hxAxis_ev, hβ_t.eventually hyAxis_ev] with v hZv hpuZv hXv hYv
    simp only [hZv, hpuZv, Z_raw, X₂, Y₂, hax_sub, X, Y, axisMap, hXv, hYv,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero, neg_zero, and_self]
  have hY₂u_ev : partialU Y₂ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ c₂ * partialU Y (S_sc q) :=
    (S_sc.continuous.continuousAt.tendsto.eventually ((map_zero S_sc).symm ▸
      eventually_differentiableAt hY_c)).mono fun _ hq ↦ hpu_sub_sc hyAxis_c hq
  have hY₂uu_ev : partialU (partialU Y₂) =ᶠ[𝓝 (0 : ℝ²)]
      fun q ↦ c₂ * partialU (partialU Y) (S_sc q) := by
    filter_upwards [hY₂u_ev.eventually_nhds, S_sc.continuous.continuousAt.tendsto.eventually
      ((map_zero S_sc).symm ▸ eventually_differentiableAt (hY_c.partialU (m := ∞) (by simp)))]
      with q hqu hq; exact (partialU_congr hqu).trans (hpu_scale hq)
  have hY₂uuu0 : partialU (partialU (partialU Y₂)) 0 = 24 := by
    have hd : DifferentiableAt ℝ (partialU (partialU Y)) (S_sc 0) := by simpa using
      ((hY_c.partialU (m := ∞) (by simp)).partialU (m := ∞) (by simp)).differentiableAt (by simp)
    rw [partialU_congr hY₂uu_ev, hpu_scale hd, map_zero]; exact div_mul_cancel₀ _ hYuuu0
  have hY₂vu0 : partialV (partialU Y₂) 0 = 2 := by
    have hd : DifferentiableAt ℝ (partialU Y) (S_sc 0) := by
      simpa using (hY_c.partialU (m := ∞) (by simp)).differentiableAt (by simp)
    rw [partialV_congr hY₂u_ev, hpv_scale hd, map_zero]; change c₂ * β * b₁ = 2
    dsimp [β]; field_simp [show b₁ ≠ 0 from hYvu0]
  have hZuu_ev : partialU (partialU Z) =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ -partialU Y₂ q :=
    (eventuallyEq_partialU hpu_Z_ev).mono fun _ hq ↦ by rw [hq, partialU_neg]
  have hZuuu_ev : partialU (partialU (partialU Z)) =ᶠ[𝓝 (0 : ℝ²)]
      fun q ↦ -partialU (partialU Y₂) q :=
    (eventuallyEq_partialU hZuu_ev).mono fun _ hq ↦ by rw [hq, partialU_neg]
  have hZv0 : partialV Z 0 = 0 := by
    rw [partialV_eq_deriv (hZ_c.differentiable (by simp) 0)]; simp only [PiLp.zero_apply]
    rw [(show (fun t : ℝ ↦ Z (axisMap t)) =ᶠ[𝓝 0] 0 from
      haxis_van.mono fun _ ht ↦ ht.1).deriv_eq]; simp
  have hZuv0 : partialU (partialV Z) 0 = 0 := by
    rw [partialU_partialV_eq_partialV_partialU (hZ_c.contDiffAt.of_le (by simp)),
      partialV_eq_deriv ((hZ_c.contDiffAt.partialU (m := ∞) (by simp)).differentiableAt
        (by simp))]
    simp only [PiLp.zero_apply]
    rw [(show (fun t : ℝ ↦ partialU Z (axisMap t)) =ᶠ[𝓝 0] 0 from
      haxis_van.mono fun _ ht ↦ ht.2).deriv_eq]; simp
  have hZuuv0 : partialU (partialU (partialV Z)) 0 = -2 := by
    have h2 : partialU (partialV Z) =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ -partialV Y₂ q :=
      (eventuallyEq_partialV hpu_Z_ev).mono fun _ hq ↦ by
        rw [partialU_partialV_eq_partialV_partialU (hZ_c.contDiffAt.of_le (by simp)), hq,
          partialV_neg]
    rw [partialU_congr h2, partialU_neg,
      partialU_partialV_eq_partialV_partialU (hY₂_c.of_le (by simp)), hY₂vu0]
  exact ⟨Z, hZ_c, haeq₃₅.trans haeq₅₆, haxis_van,
    by change partialU (partialU Z) 0 = 0
       simp [hZuu_ev.self_of_nhds, hY₂u_ev.self_of_nhds, Y, hYu0],
    by change partialU (partialU (partialU Z)) 0 = 0
       simp [hZuuu_ev.self_of_nhds, hY₂uu_ev.self_of_nhds, Y, hYuu0],
    by change partialU (partialU (partialU (partialU Z))) 0 = -24
       rw [partialU_congr hZuuu_ev, partialU_neg, hY₂uuu0],
    hZv0, hZuv0, hZuuv0⟩

/-! ### 4. Malgrange division and Moser homotopy (`f₆ → permModel`) -/

private lemma permModel_aEquiv_of_normalized_potential {Z : ℝ² → ℝ} (hZ_c : ContDiff ℝ ∞ Z)
    (haxis : ∀ᶠ v in 𝓝 (0 : ℝ), Z (toLp 2 ![0, v]) = 0 ∧ partialU Z (toLp 2 ![0, v]) = 0)
    (hZu2 : (partialU^[2] Z) 0 = 0) (hZu3 : (partialU^[3] Z) 0 = 0)
    (hZu4 : (partialU^[4] Z) 0 = -24) (hZv0 : partialV Z 0 = 0)
    (hZuv0 : partialU (partialV Z) 0 = 0) (hZuuv0 : partialU (partialU (partialV Z)) 0 = -2) :
    IsSurfaceAEquivAt
      (fun q : ℝ² ↦ (toLp 2 ![Z q - q 0 * partialU Z q, -partialU Z q, q 1] : ℝ³))
      (fun q : ℝ² ↦ (toLp 2 ![3 * q 0 ^ 4 + q 0 ^ 2 * q 1,
        4 * q 0 ^ 3 + 2 * q 0 * q 1, q 1] : ℝ³)) 0 0 := by
  have hZ0 : Z 0 = 0 := by simpa [toLp2_zero] using haxis.self_of_nhds.1
  have hZu0 : partialU Z 0 = 0 := by simpa [toLp2_zero] using haxis.self_of_nhds.2
  let Z_m : ℝ² → ℝ := fun q ↦ -(q 0 ^ 4 + q 0 ^ 2 * q 1)
  let Y_m : ℝ² → ℝ := fun q ↦ 4 * q 0 ^ 3 + 2 * q 0 * q 1
  let Δ_Z : ℝ² → ℝ := fun q ↦ Z_m q - Z q
  let Z_t : ℝ → ℝ² → ℝ := fun t q ↦ (1 - t) * Z q + t * Z_m q
  let Y_t : ℝ → ℝ² → ℝ := fun t q ↦ (1 - t) * (-partialU Z q) + t * Y_m q
  let X_t : ℝ → ℝ² → ℝ := fun t q ↦ Z_t t q + q 0 * Y_t t q
  let H : ℝ → ℝ² → ℝ³ := fun t q ↦ toLp 2 ![X_t t q, Y_t t q, q 1]
  let u0 := contDiff_coord2 0; let v1 := contDiff_coord2 1
  have hZm_c : ContDiff ℝ ∞ Z_m := ((u0.pow 4).add ((u0.pow 2).mul v1)).neg
  have hYm_c : ContDiff ℝ ∞ Y_m :=
    (contDiff_const.mul (u0.pow 3)).add ((contDiff_const.mul u0).mul v1)
  have hZu_c : ContDiff ℝ ∞ (partialU Z) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ hZ_c.contDiffAt.partialU (m := ∞) (by simp)
  have hZv_c : ContDiff ℝ ∞ (partialV Z) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ hZ_c.contDiffAt.partialV (m := ∞) (by simp)
  have hZt_c : ContDiff ℝ ∞ (fun p : ℝ × ℝ² ↦ Z_t p.1 p.2) :=
    ((contDiff_const.sub contDiff_fst).mul (hZ_c.comp contDiff_snd)).add
      (contDiff_fst.mul (hZm_c.comp contDiff_snd))
  have hYt_c : ContDiff ℝ ∞ (fun p : ℝ × ℝ² ↦ Y_t p.1 p.2) :=
    ((contDiff_const.sub contDiff_fst).mul (hZu_c.neg.comp contDiff_snd)).add
      (contDiff_fst.mul (hYm_c.comp contDiff_snd))
  have hH_c : ContDiff ℝ ∞ (fun p : ℝ × ℝ² ↦ H p.1 p.2) := contDiff_toLp3_of
    (hZt_c.add ((u0.comp contDiff_snd).mul hYt_c)) hYt_c (v1.comp contDiff_snd)
  let toPt : ℝ × (ℝ × (ℝ × ℝ)) → ℝ² := fun z ↦ toLp 2 ![z.1, z.2.2.1]
  have htoPt_c : ContDiff ℝ ∞ toPt :=
    contDiff_toLp2_of contDiff_fst (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  let F_div : ℝ × (ℝ × (ℝ × ℝ)) → ℝ := fun z ↦ Y_t z.2.1 (toPt z) - z.2.2.2
  let f_Δ : ℝ × (ℝ × (ℝ × ℝ)) → ℝ := fun z ↦ Δ_Z (toPt z)
  let f_v : ℝ × (ℝ × (ℝ × ℝ)) → ℝ := fun z ↦ partialV (Z_t z.2.1) (toPt z)
  have hZ_d (q : ℝ²) := hZ_c.differentiable (by simp) q
  have hZm_d (q : ℝ²) := hZm_c.differentiable (by simp) q
  have hZm_u (q : ℝ²) : partialU Z_m q = -Y_m q := partialU_of_hasDerivAt (hZm_d q)
    ((((hasDerivAt_pow 4 (q 0)).fun_add ((hasDerivAt_pow 2 (q 0)).fun_mul
      (hasDerivAt_const _ (q 1)))).fun_neg).congr_deriv (by dsimp [Y_m]; ring))
  have hZm_v (q : ℝ²) : partialV Z_m q = -(q 0 ^ 2) := partialV_of_hasDerivAt (hZm_d q)
    ((((hasDerivAt_const (q 1) (q 0 ^ 4)).fun_add ((hasDerivAt_const _ (q 0 ^ 2)).fun_mul
      (hasDerivAt_id _))).fun_neg).congr_deriv (by ring))
  have hZt_u (t : ℝ) (q : ℝ²) : partialU (Z_t t) q = -Y_t t q := by
    rw [show Z_t t = fun r ↦ (1 - t) * Z r + t * Z_m r from rfl, partialU_add
      ((hZ_d q).const_mul _) ((hZm_d q).const_mul _), partialU_const_mul _ (hZ_d q),
      partialU_const_mul _ (hZm_d q), hZm_u]; simp [Y_t]; ring
  have hZt_v (t : ℝ) (q : ℝ²) :
      partialV (Z_t t) q = (1 - t) * partialV Z q + t * (-(q 0 ^ 2)) := by
    rw [show Z_t t = fun r ↦ (1 - t) * Z r + t * Z_m r from rfl, partialV_add
      ((hZ_d q).const_mul _) ((hZm_d q).const_mul _), partialV_const_mul _ (hZ_d q),
      partialV_const_mul _ (hZm_d q), hZm_v]
  have hFdiv_c : ContDiff ℝ ∞ F_div := (hYt_c.comp ((contDiff_fst.comp contDiff_snd).prodMk
    htoPt_c)).sub (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hfΔ_c : ContDiff ℝ ∞ f_Δ := (hZm_c.sub hZ_c).comp htoPt_c
  have hfv_c : ContDiff ℝ ∞ f_v :=
    (show f_v = fun z ↦ (1 - z.2.1) * partialV Z (toPt z) + z.2.1 * (-(z.1 ^ 2)) from
      funext fun z ↦ by simp [f_v, hZt_v, toPt]) ▸
      (((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul (hZv_c.comp htoPt_c)).add
        ((contDiff_fst.comp contDiff_snd).mul (contDiff_fst.pow 2).neg))
  have hF_deriv (t : ℝ) (i : ℕ) : iteratedDeriv i (fun u ↦ F_div (u, (t, (0, 0)))) 0 =
      -(1 - t) * (partialU^[i] (partialU Z)) 0 +
        4 * t * (if i = 3 then (Nat.factorial 3 : ℝ) else 0) :=
    (show (fun u ↦ F_div (u, (t, (0, 0)))) = fun u ↦ -(1 - t) * partialU Z (toLp 2 ![u, 0]) +
        (4 * t) * u ^ 3 from funext fun u ↦ by simp [F_div, Y_t, Y_m, toPt]; ring) ▸
      iteratedDeriv_linComb_horizSlice_pow hZu_c _ _ 3 i
  have hF_van : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i < 3,
      iteratedDeriv i (fun u ↦ F_div (u, (t, (0, 0)))) 0 = 0 := fun t _ i hi ↦ by
    rw [hF_deriv t i, ite_eq_right_iff.mpr (by omega), mul_zero, add_zero]
    interval_cases i <;> [simp [hZu0]; exact mul_eq_zero_of_right _ hZu2;
      exact mul_eq_zero_of_right _ hZu3]
  have hF_3val (t : ℝ) : iteratedDeriv 3 (fun u ↦ F_div (u, (t, (0, 0)))) 0 = 24 := by
    rw [hF_deriv t 3, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show (partialU^[3] (partialU Z)) 0 = -24 from hZu4]; norm_num [Nat.factorial]; ring
  have hF_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 3 (fun u ↦ F_div (u, (t, (0, 0)))) 0 ≠ 0 :=
    fun t _ ↦ by rw [hF_3val t]; norm_num
  obtain ⟨Q_Δ, r, V_Δ, δ_Δ, hVΔ_open, hI_VΔ, hδΔ_pos, hQΔ_c, hr_c, hdiv_Δ⟩ :=
    MalgrangeDivision.malgrange_division_compact 3 isCompact_Icc isOpen_univ (Set.subset_univ _)
      hfΔ_c.contDiffOn hFdiv_c.contDiffOn hF_van hF_nz
  obtain ⟨Q_v, s, V_v, δ_v, hVv_open, hI_Vv, hδv_pos, hQv_c, hs_c, hdiv_v⟩ :=
    MalgrangeDivision.malgrange_division_compact 3 isCompact_Icc isOpen_univ (Set.subset_univ _)
      hfv_c.contDiffOn hFdiv_c.contDiffOn hF_van hF_nz
  have hF_u (t : ℝ) : ContDiffAt ℝ (3 : ℕ∞ω) (fun u : ℝ ↦ F_div (u, (t, (0, 0)))) 0 :=
    (hFdiv_c.contDiffAt.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  have hΔ_deriv (i : ℕ) (hi : i ≤ 3) :
      iteratedDeriv i (fun u : ℝ ↦ f_Δ (u, (0, (0, 0)))) 0 = 0 := by
    rw [show (fun u : ℝ ↦ f_Δ (u, (0, (0, 0)))) = fun u ↦ (-1 : ℝ) * Z (toLp 2 ![u, 0]) +
        (-1 : ℝ) * u ^ 4 from funext fun u ↦ by simp [f_Δ, Δ_Z, Z_m, toPt]; ring,
      iteratedDeriv_linComb_horizSlice_pow hZ_c _ _ 4 i, ite_eq_right_iff.mpr (by omega)]
    simp only [mul_zero, add_zero, neg_one_mul, neg_eq_zero]; interval_cases i <;> assumption
  have hdiv_Δ_t t (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ᶠ u in 𝓝 (0 : ℝ),
      f_Δ (u, (t, (0, 0))) = F_div (u, (t, (0, 0))) * Q_Δ (u, (t, (0, 0))) +
        ∑ j : Fin 3, r j (t, (0, 0)) * u ^ (j : ℕ) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds 0 hδΔ_pos) fun _ hu ↦
      hdiv_Δ _ hu t (hI_VΔ ht) (0, 0) (Metric.mem_ball_self hδΔ_pos)
  have hQΔ_u t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (3 : ℕ∞ω) (fun u : ℝ ↦ Q_Δ (u, (t, (0, 0)))) 0 :=
    ((hQΔ_c t ht).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  have hr_val (l : Fin 3) t (ht : t ∈ Set.Icc (0 : ℝ) 1) : r l (t, (0, 0)) = 0 := by
    rw [MalgrangeDivision.malgrange_remainder_eq_taylor (hF_u t) (hQΔ_u t ht) (hF_van t ht)
      (hdiv_Δ_t t ht) l, hΔ_deriv l (Nat.le_of_lt l.isLt), mul_zero]
  have hQΔ_0 t (ht : t ∈ Set.Icc (0 : ℝ) 1) : Q_Δ (0, (t, (0, 0))) = 0 := by
    have hq := MalgrangeDivision.malgrange_quotient_value_eq (hF_u t) (hQΔ_u t ht)
      (hF_van t ht) (hdiv_Δ_t t ht)
    dsimp only [Function.comp_def, id_eq] at hq; rw [hΔ_deriv 3 le_rfl, hF_3val t] at hq
    exact (mul_eq_zero.mp hq.symm).resolve_left (by norm_num)
  have hs_val t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      s 0 (t, (0, 0)) = 0 ∧ s 1 (t, (0, 0)) = 0 ∧ s 2 (t, (0, 0)) = -1 := by
    have heq_t : ∀ᶠ u in 𝓝 (0 : ℝ), f_v (u, (t, (0, 0))) = F_div (u, (t, (0, 0))) *
        Q_v (u, (t, (0, 0))) + ∑ j : Fin 3, s j (t, (0, 0)) * u ^ (j : ℕ) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds 0 hδv_pos) fun _ hu ↦
        hdiv_v _ hu t (hI_Vv ht) (0, 0) (Metric.mem_ball_self hδv_pos)
    have hQ_u : ContDiffAt ℝ (3 : ℕ∞ω) (fun u : ℝ ↦ Q_v (u, (t, (0, 0)))) 0 :=
      ((hQv_c t ht).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
    have hfv_d (i : ℕ) (hi : i < 3) :
        iteratedDeriv i (fun u ↦ f_v (u, (t, (0, 0)))) 0 = if i = 2 then -2 else 0 := by
      rw [show (fun u ↦ f_v (u, (t, (0, 0)))) = fun u ↦ (1 - t) * partialV Z (toLp 2 ![u, 0]) +
          (-t) * u ^ 2 from funext fun u ↦ by dsimp only [f_v, toPt]; rw [hZt_v]; simp,
        iteratedDeriv_linComb_horizSlice_pow hZv_c _ _ 2 i]
      interval_cases i <;> [simp [hZv0]; simp [hZuv0];
        (rw [Function.iterate_succ_apply, Function.iterate_one, hZuuv0]
         norm_num [Nat.factorial]; ring)]
    have hs_t (j : Fin 3) := MalgrangeDivision.malgrange_remainder_eq_taylor
      (hF_u t) hQ_u (hF_van t ht) heq_t j
    have hs0 := hs_t 0; have hs1 := hs_t 1; have hs2 := hs_t 2
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hs0 hs1 hs2
    rw [hfv_d 0 (by omega)] at hs0; rw [hfv_d 1 (by omega)] at hs1; rw [hfv_d 2 (by omega)] at hs2
    exact ⟨by simpa using hs0, by simpa using hs1,
      by simpa [Nat.factorial] using hs2.trans (by norm_num)⟩
  let C_fn : ℝ × (ℝ × ℝ) → ℝ := fun y ↦ -r 2 y / s 2 y
  let B_fn : ℝ × (ℝ × ℝ) → ℝ := fun y ↦ -(r 1 y + C_fn y * s 1 y)
  let A_fn : ℝ × (ℝ × ℝ) → ℝ := fun y ↦ r 0 y + C_fn y * s 0 y
  let W (t : ℝ) (w : ℝ³) : ℝ³ :=
    toLp 2 ![A_fn (t, (w 2, w 1)), B_fn (t, (w 2, w 1)), C_fn (t, (w 2, w 1))]
  let V (t : ℝ) (q : ℝ²) : ℝ² :=
    let y := (t, (q 1, Y_t t q)); toLp 2 ![Q_Δ (q 0, y) + C_fn y * Q_v (q 0, y), C_fn y]
  have hC_c t (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ C_fn (t, (0, 0)) :=
    (hr_c 2 t ht).neg.div (hs_c 2 t ht)
      (by change s 2 (t, (0, 0)) ≠ 0; rw [(hs_val t ht).2.2]; norm_num)
  have hC0 t (ht : t ∈ Set.Icc (0 : ℝ) 1) : C_fn (t, (0, 0)) = 0 := by
    change -r 2 (t, (0, 0)) / s 2 (t, (0, 0)) = 0; simp [hr_val 2 t ht, (hs_val t ht).2.2]
  have hH₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t 0 = 0 := fun t _ ↦ by
    ext i; fin_cases i <;> simp [H, X_t, Z_t, Y_t, Z_m, Y_m, hZ0, hZu0]
  have hW₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, W t 0 = 0 := fun t ht ↦ by
    ext i; fin_cases i <;>
      simp [W, A_fn, B_fn, hr_val _ t ht, (hs_val t ht).1, (hs_val t ht).2.1, hC0 t ht]
  have hV₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, V t 0 = 0 := fun t ht ↦ by
    ext i; fin_cases i <;> simp [V, Y_t, Y_m, hZu0, hQΔ_0 t ht, hC0 t ht]
  let gY : ℝ × ℝ² → ℝ × (ℝ × ℝ) := fun p ↦ (p.1, (p.2 1, Y_t p.1 p.2))
  let g_all : ℝ × ℝ² → ℝ × (ℝ × (ℝ × ℝ)) := fun p ↦ (p.2 0, gY p)
  have hgY_c : ContDiff ℝ ∞ gY := contDiff_fst.prodMk ((v1.comp contDiff_snd).prodMk hYt_c)
  have hgAll_c : ContDiff ℝ ∞ g_all := (u0.comp contDiff_snd).prodMk hgY_c
  have hW_c t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ³ ↦ W p.1 p.2) (t, 0) := by
    let gW : ℝ × ℝ³ → ℝ × (ℝ × ℝ) := fun p ↦ (p.1, (p.2 2, p.2 1))
    have hgW : ContDiffAt ℝ ∞ gW (t, 0) := (contDiff_fst.prodMk (((contDiff_coord3 2).comp
      contDiff_snd).prodMk ((contDiff_coord3 1).comp contDiff_snd))).contDiffAt
    let cw (f : ℝ × (ℝ × ℝ) → ℝ) (hf : ContDiffAt ℝ ∞ f (t, (0, 0))) :
        ContDiffAt ℝ ∞ (fun p ↦ f (gW p)) (t, 0) :=
      ((show gW (t, 0) = (t, (0, 0)) by simp [gW]).symm ▸ hf).comp (t, 0) hgW
    exact toLp3_decomp (fun p ↦ A_fn (gW p)) (fun p ↦ B_fn (gW p)) (fun p ↦ C_fn (gW p)) ▸
      (((cw A_fn ((hr_c 0 t ht).add ((hC_c t ht).mul (hs_c 0 t ht)))).smul contDiffAt_const).add
        ((cw B_fn ((hr_c 1 t ht).add ((hC_c t ht).mul (hs_c 1 t ht))).neg).smul
          contDiffAt_const)).add ((cw C_fn (hC_c t ht)).smul contDiffAt_const)
  have hV_c t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ V p.1 p.2) (t, 0) := by
    have hgY0 : gY (t, 0) = (t, (0, 0)) := by simp [gY, Y_t, Y_m, hZu0]
    have hgQ0 : g_all (t, 0) = (0, (t, (0, 0))) := by simp [g_all, hgY0]
    have hCa := (hgY0.symm ▸ hC_c t ht).comp (t, 0) hgY_c.contDiffAt
    exact toLp2_decomp (fun p ↦ Q_Δ (g_all p) + C_fn (gY p) * Q_v (g_all p))
        (fun p ↦ C_fn (gY p)) ▸ (((((hgQ0.symm ▸ hQΔ_c t ht).comp (t, 0) hgAll_c.contDiffAt).add
        (hCa.mul ((hgQ0.symm ▸ hQv_c t ht).comp (t, 0) hgAll_c.contDiffAt))).smul
        contDiffAt_const).add (hCa.smul contDiffAt_const))
  let S_good : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
    {z | DifferentiableAt ℝ Q_Δ z ∧ DifferentiableAt ℝ Q_v z ∧ z.1 ∈ Metric.ball 0 (min δ_Δ δ_v) ∧
      z.2.1 ∈ V_Δ ∩ V_v ∧ z.2.2 ∈ Metric.ball (0 : ℝ × ℝ) (min δ_Δ δ_v) ∧ s 2 z.2 ≠ 0}
  obtain ⟨_, U_eq, -, hUeq_open, hIT_eq, h0Ueq, hTU_eq⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ²)))
    ((isOpen_interior (s := S_good)).preimage hgAll_c.continuous) fun p hp ↦ by
      rw [show p = (p.1, 0) from Prod.ext rfl (Set.mem_singleton_iff.mp hp.2)]
      change g_all (p.1, 0) ∈ interior S_good
      rw [show g_all (p.1, 0) = (0, (p.1, (0, 0))) by simp [g_all, gY, Y_t, Y_m, hZu0],
        mem_interior_iff_mem_nhds]
      filter_upwards [eventually_differentiableAt (hQΔ_c p.1 hp.1),
        eventually_differentiableAt (hQv_c p.1 hp.1),
        continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds 0
          (lt_min hδΔ_pos hδv_pos)),
        (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
          ((hVΔ_open.inter hVv_open).mem_nhds ⟨hI_VΔ hp.1, hI_Vv hp.1⟩),
        (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds 0 (lt_min hδΔ_pos hδv_pos)),
        ((hs_c 2 p.1 hp.1).continuousAt.comp continuous_snd.continuousAt
          (x := (0, (p.1, (0, 0))))).eventually_ne
          (by change s 2 (p.1, (0, 0)) ≠ 0; rw [(hs_val p.1 hp.1).2.2]; norm_num)] with
          z h1 h2 h3 h4 h5 h6; exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hEq : ∃ U ∈ 𝓝 (0 : ℝ²), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ U,
      HasDerivAt (fun τ ↦ H τ q) (W t (H t q) - fderiv ℝ (H t) q (V t q)) t := by
    refine ⟨U_eq, hUeq_open.mem_nhds (h0Ueq rfl), fun t ht q hq ↦ ?_⟩
    let y : ℝ × ℝ := (q 1, Y_t t q)
    let Q_tot : ℝ := Q_Δ (q 0, (t, y)) + C_fn (t, y) * Q_v (q 0, (t, y))
    have hmem_int : (q 0, (t, y)) ∈ interior S_good := by
      simpa [g_all, gY, y] using hTU_eq (Set.mk_mem_prod (hIT_eq ht) hq)
    have hgood_q := interior_subset hmem_int
    let g_lhs : ℝ → ℝ :=
      fun u' ↦ Δ_Z (toLp 2 ![u', q 1]) + C_fn (t, y) * partialV (Z_t t) (toLp 2 ![u', q 1])
    let g_rhs : ℝ → ℝ := fun u' ↦ (Y_t t (toLp 2 ![u', q 1]) - y.2) *
      (Q_Δ (u', (t, y)) + C_fn (t, y) * Q_v (u', (t, y))) + A_fn (t, y) - u' * B_fn (t, y)
    have h_ev_u : g_lhs =ᶠ[𝓝 (q 0)] g_rhs :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
        (mem_interior_iff_mem_nhds.mp hmem_int)).mono fun u' hgu ↦ by
      have hd1 := hdiv_Δ u' (Metric.ball_subset_ball (min_le_left _ _) hgu.2.2.1)
        t hgood_q.2.2.2.1.1 y (Metric.ball_subset_ball (min_le_left _ _) hgood_q.2.2.2.2.1)
      have hd2 := hdiv_v u' (Metric.ball_subset_ball (min_le_right _ _) hgu.2.2.1)
        t hgood_q.2.2.2.1.2 y (Metric.ball_subset_ball (min_le_right _ _) hgood_q.2.2.2.2.1)
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        mul_one] at hd1 hd2; dsimp only [g_lhs, g_rhs, f_Δ, f_v, F_div, toPt, y] at hd1 hd2 ⊢
      have hs2_ne : s 2 (t, q 1, Y_t t q) ≠ 0 := hgood_q.2.2.2.2.2
      rw [hd1, hd2]; dsimp only [A_fn, B_fn, C_fn]; field_simp [hs2_ne]; ring
    have hq_self : (toLp 2 ![q 0, q 1] : ℝ²) = q := by ext i; fin_cases i <;> simp
    have hΔ_at : Δ_Z q = A_fn (t, y) - q 0 * B_fn (t, y) - C_fn (t, y) * partialV (Z_t t) q := by
      have h_at := h_ev_u.self_of_nhds; dsimp only [g_lhs, g_rhs] at h_at
      rw [hq_self] at h_at; simp [y] at h_at; linarith
    have hZt_q_c : ContDiffAt ℝ ∞ (Z_t t) q :=
      hZt_c.contDiffAt.comp q ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
    have hYt_t_d (r : ℝ²) : DifferentiableAt ℝ (Y_t t) r :=
      (hYt_c.contDiffAt.comp r ((contDiffAt_const (c := t)).prodMk
        contDiffAt_id)).differentiableAt (by simp)
    have hQ_d : DifferentiableAt ℝ
        (fun u' : ℝ ↦ Q_Δ (u', (t, y)) + C_fn (t, y) * Q_v (u', (t, y))) (q 0) :=
      (hgood_q.1.comp (q 0) (differentiableAt_id.prodMk (differentiableAt_const _))).fun_add
        ((hgood_q.2.1.comp (q 0)
          (differentiableAt_id.prodMk (differentiableAt_const _))).const_mul _)
    have hrhs_d : HasDerivAt g_rhs (partialU (Y_t t) q * Q_tot - B_fn (t, y)) (q 0) := by
      have hp := ((hasDerivAt_horizSlice_comp (hYt_t_d q)).sub_const y.2).fun_mul hQ_d.hasDerivAt
      rw [hq_self, sub_self, zero_mul, add_zero] at hp
      exact (hp.add_const (A_fn (t, y))).fun_sub
        (((hasDerivAt_id (q 0)).mul_const (B_fn (t, y))).congr_deriv (one_mul _))
    have heq_deriv : partialU Δ_Z q + C_fn (t, y) * partialU (partialV (Z_t t)) q =
        partialU (Y_t t) q * Q_tot - B_fn (t, y) := by
      have hlhs_d : HasDerivAt g_lhs
          (partialU Δ_Z q + C_fn (t, y) * partialU (partialV (Z_t t)) q) (q 0) :=
        (hasDerivAt_horizSlice_comp ((hZm_d q).fun_sub (hZ_d q))).fun_add
          ((hasDerivAt_horizSlice_comp
            ((hZt_q_c.partialV (m := ∞) (by simp)).differentiableAt (by simp))).const_mul _)
      rw [← hlhs_d.deriv, h_ev_u.deriv_eq, hrhs_d.deriv]
    have hΔ_u : partialU Δ_Z q = -(Y_m q - (-partialU Z q)) := by
      rw [show Δ_Z = fun r ↦ Z_m r - Z r from rfl, partialU_sub (hZm_d q) (hZ_d q), hZm_u q]; ring
    have hZvt_u : partialU (partialV (Z_t t)) q = -partialV (Y_t t) q := by
      rw [partialU_partialV_eq_partialV_partialU (hZt_q_c.of_le (by simp)),
        show partialU (Z_t t) = fun r ↦ -Y_t t r from funext (hZt_u t), partialV_neg]
    have hdt_Z : HasDerivAt (fun τ ↦ Z_t τ q) (Δ_Z q) t :=
      ((((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (Z q)).add
        ((hasDerivAt_id t).mul_const (Z_m q))).congr_deriv (by simp [Δ_Z]; ring)
    have hdt_Y : HasDerivAt (fun τ ↦ Y_t τ q) (Y_m q - (-partialU Z q)) t :=
      ((((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (-partialU Z q)).add
        ((hasDerivAt_id t).mul_const (Y_m q))).congr_deriv (by ring)
    have hZt_d := hZt_q_c.differentiableAt (by simp)
    have h0Y_d := (diff_coord2 0 q).fun_mul (hYt_t_d q)
    have hXt_q_d : DifferentiableAt ℝ (X_t t) q := hZt_d.fun_add h0Y_d
    have hXt_u : partialU (X_t t) q = q 0 * partialU (Y_t t) q := by
      rw [show X_t t = fun r ↦ Z_t t r + r 0 * Y_t t r from rfl, partialU_add hZt_d h0Y_d,
        partialU_mul (diff_coord2 0 q) (hYt_t_d q), hZt_u t q, partialU_coord0]; ring
    have hXt_v : partialV (X_t t) q = partialV (Z_t t) q + q 0 * partialV (Y_t t) q := by
      rw [show X_t t = fun r ↦ Z_t t r + r 0 * Y_t t r from rfl, partialV_add hZt_d h0Y_d,
        partialV_mul (diff_coord2 0 q) (hYt_t_d q), partialV_coord0]; ring
    have hrhs_vec : W t (H t q) - fderiv ℝ (H t) q (V t q) = toLp 2
        ![Δ_Z q + q 0 * (Y_m q - (-partialU Z q)), Y_m q - (-partialU Z q), 0] := by
      rw [hΔ_u, hZvt_u] at heq_deriv
      have hY_eq : Y_m q - (-partialU Z q) = B_fn (t, y) -
          (Q_tot * partialU (Y_t t) q + C_fn (t, y) * partialV (Y_t t) q) := by linarith
      dsimp only [Q_tot] at hY_eq
      rw [fderiv_eq_partialU_add_partialV, partialU_toLp3 hXt_q_d (hYt_t_d q) (diff_coord2 1 q),
        partialU_coord1, hXt_u, partialV_toLp3 hXt_q_d (hYt_t_d q) (diff_coord2 1 q),
        partialV_coord1, hXt_v]
      ext i; fin_cases i <;>
        [ (change A_fn (t, y) - _ = _; simp [V, y, hΔ_at, hY_eq]; ring);
          (change B_fn (t, y) - _ = _; simp [V, y, hY_eq]);
          (change C_fn (t, y) - _ = 0; simp [V, y]) ]
    exact hrhs_vec ▸ hasDerivAt_toLp3 (hdt_Z.add (hdt_Y.const_mul (q 0))) hdt_Y
      (hasDerivAt_const t _)
  obtain ⟨φ, Φ, h0_φ, hφ0, hφ_c, hφs_c, h0_Φ, hΦ0, hΦ_c, hΦs_c, _, heq_conj⟩ :=
    ODE.moser_homotopy_conjugacy (fun _ _ ↦ hH_c.contDiffAt) hV_c hW_c hH₀ hV₀ hW₀ hEq
  have hH0_eq : H 0 = fun q ↦ toLp 2 ![Z q - q 0 * partialU Z q, -partialU Z q, q 1] := by
    funext q; ext i; fin_cases i <;> simp [H, X_t, Z_t, Y_t]; ring
  have hH1_eq : H 1 = fun q ↦ toLp 2 ![3 * q 0 ^ 4 + q 0 ^ 2 * q 1,
      4 * q 0 ^ 3 + 2 * q 0 * q 1, q 1] := by
    funext q; ext i; fin_cases i <;> simp [H, X_t, Z_t, Y_t, Z_m, Y_m]; ring
  have hf6_0 : (fun q : ℝ² ↦ (toLp 2 ![Z q - q 0 * partialU Z q, -partialU Z q, q 1] : ℝ³)) 0 =
      0 := by ext i; fin_cases i <;> simp [hZ0, hZu0]
  have hpm_0 : (fun q : ℝ² ↦ (toLp 2 ![3 * q 0 ^ 4 + q 0 ^ 2 * q 1,
      4 * q 0 ^ 3 + 2 * q 0 * q 1, q 1] : ℝ³)) 0 = 0 := by ext i; fin_cases i <;> simp
  rw [hH0_eq, hH1_eq] at heq_conj
  exact ⟨φ, Φ, h0_φ, hφ0, hφ_c, hφs_c, hf6_0.symm ▸ h0_Φ, by rw [hf6_0, hpm_0, hΦ0],
    hf6_0.symm ▸ hΦ_c, hpm_0.symm ▸ hΦs_c, heq_conj⟩

/-! ### 5. Public swallowtail recognition theorem and witnesses -/

/-- **KRSUY / SUY Swallowtail Wave-Front Recognition Theorem (under standard Lean axioms)**:
if `(f, ν)` is a smooth wave front on an open set `U ⊆ ℝ²` (`IsFrontOn f ν U`), `p ∈ U` is a
second-kind non-degenerate singular point (`IsSecondKindNonDegenerateAt f ν p`), and there exists
an extended null vector field `η` at `p` with
`iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0`, then `f` at `p` is locally $C^\infty$
$\mathcal{A}$-equivalent to `swallowtailFrontModel`
`(u, v) ↦ (u, 3 v^4 + u v^2, 4 v^3 + 2 u v)` at `0` (`IsSwallowtailFrontAt f p`). -/
theorem isSwallowtailFrontAt_of_secondKind {f ν : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hf : IsFrontOn f ν U) (hp : p ∈ U) (h2 : IsSecondKindNonDegenerateAt f ν p)
    (hη2 : ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p ∧
      iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0) : IsSwallowtailFrontAt f p := by
  obtain ⟨ψ, U₀, _, _, hU₀, h0U₀, hψ_src, _, hψ0, hψ_on, hψs_c, _, ha₀⟩ :=
    hf.exists_stronglyAdaptedSecondKindChart hp h2
  have hψs_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv (hψ_src h0U₀)
  have haeq₀ : IsSurfaceAEquivAt f (f ∘ ψ) p 0 :=
    hψs_p ▸ isSurfaceAEquivAt_comp_symm ψ.symm (hψ0 ▸ ψ.map_source (hψ_src h0U₀)) hψs_c
      (hψs_p.symm ▸ hψ_on.contDiffAt (hU₀.mem_nhds h0U₀))
  obtain ⟨η, hη, hη_ne⟩ := hη2
  obtain ⟨B₀, hB₀_open, h0B₀, hB₀_sub, _, h2₀, η₀, hη₀_null, hη₀_ne⟩ :=
    pullback_secondKind_nullField hf hp h2 hη hη_ne ψ hU₀ h0U₀ hψ_on (hψ_src h0U₀) hψ0 hψs_c
  obtain ⟨f₁, ν₁, haeq₁, hf₁_front, h2₁, hη₁_ex, hf₁_0, hν₁_0, hfu₁_0, hfv₁_2, hνu₁_1⟩ :=
    orthonormal_frame_normalize (ha₀.isSecondKindAdapted.mono hB₀_open hB₀_sub h0B₀) h2₀
      ⟨η₀, hη₀_null, hη₀_ne⟩
  obtain ⟨f₃, ν₃, U₃, haeq₃, hf₃_front, h0U₃, h2₃, hη₃_ex, hf₃_0, hν₃_0, hf₃_2, hν₃_eq⟩ :=
    straighten_secondKind_to_graph hf₁_front h0B₀ h2₁ hη₁_ex hf₁_0 hν₁_0 hfu₁_0 hfv₁_2 hνu₁_1
  obtain ⟨hpu_X, hYu0, hYuu0, hYvu0, hYuuu0⟩ :=
    extract_swallowtail_jets hf₃_front h0U₃ h2₃ hη₃_ex hν₃_0 hf₃_2 hν₃_eq
  obtain ⟨Z, hZ_c, haeq₄, haxis, hZu2, hZu3, hZu4, hZv0, hZuv0, hZuuv0⟩ :=
    axis_shift_rescale_cutoff hf₃_front h0U₃ hf₃_0 hf₃_2 hpu_X hYu0 hYuu0 hYvu0 hYuuu0
  rw [isSwallowtailFrontAt_def]
  exact ((((haeq₀.trans haeq₁).trans haeq₃).trans haeq₄).trans
    (permModel_aEquiv_of_normalized_potential hZ_c haxis hZu2 hZu3 hZu4 hZv0 hZuv0 hZuuv0)).trans
    (by simpa [isSwallowtailFrontAt_def] using isSwallowtailFrontAt_permModel)

/-- **Non-model sufficiency witness**: the perturbed polynomial wave front
`f_w(u, v) = (3 u^4 + u^2 v + (4/5) u^5, 4 u^3 + 2 u v + u^4, v)` with globally smooth unit
normal `ν_w(u, v) = (1 + u^2 + u^4)^{-1/2} (1, -u, u^2)` is a smooth wave front on `Set.univ`
satisfying the second-kind swallowtail recognition hypotheses at `0`, and hence is a genuine
swallowtail front at `0`. -/
theorem swallowtailFront_sufficiency_witness :
    let f_w : ℝ² → ℝ³ := fun q ↦ toLp 2 ![3 * q 0 ^ 4 + q 0 ^ 2 * q 1 + (4 / 5 : ℝ) * q 0 ^ 5,
      4 * q 0 ^ 3 + 2 * q 0 * q 1 + q 0 ^ 4, q 1]
    let ν_w : ℝ² → ℝ³ := fun q ↦
      (Real.sqrt (1 + q 0 ^ 2 + q 0 ^ 4))⁻¹ • toLp 2 ![1, -q 0, q 0 ^ 2]
    IsFrontOn f_w ν_w Set.univ ∧ IsSecondKindNonDegenerateAt f_w ν_w 0 ∧
      (∃ η : ℝ² → ℝ², IsFrontNullFieldAt f_w ν_w η 0 ∧
        iterDirDeriv η 2 (signedAreaDensity f_w ν_w) 0 ≠ 0) ∧
      IsSwallowtailFrontAt f_w 0 := by
  intro f_w ν_w
  let raw : ℝ² → ℝ³ := fun q ↦ toLp 2 ![1, -q 0, q 0 ^ 2]
  let ρ : ℝ² → ℝ := fun q ↦ 1 + q 0 ^ 2 + q 0 ^ 4
  have hρ_pos : ∀ q : ℝ², 0 < ρ q := fun q ↦ by dsimp [ρ]; positivity
  let u0 := contDiff_coord2 0; let v1 := contDiff_coord2 1
  have hρ_c : ContDiff ℝ ∞ ρ := (contDiff_const.add (u0.pow 2)).add (u0.pow 4)
  have hraw_c : ContDiff ℝ ∞ raw := contDiff_toLp3_of contDiff_const u0.neg (u0.pow 2)
  have hf_c : ContDiff ℝ ∞ f_w := contDiff_toLp3_of (((contDiff_const.mul (u0.pow 4)).add
    ((u0.pow 2).mul v1)).add (contDiff_const.mul (u0.pow 5))) (((contDiff_const.mul
    (u0.pow 3)).add ((contDiff_const.mul u0).mul v1)).add (u0.pow 4)) v1
  have hfu (q : ℝ²) : partialU f_w q =
      (12 * q 0 ^ 2 + 2 * q 1 + 4 * q 0 ^ 3) • toLp 2 ![q 0, 1, 0] := by
    rw [partialU_of_hasDerivAt (hf_c.differentiable (by simp) q) (hasDerivAt_toLp3
      ((((hasDerivAt_pow 4 (q 0)).const_mul 3).fun_add ((hasDerivAt_pow 2 (q 0)).fun_mul
        (hasDerivAt_const _ (q 1)))).fun_add ((hasDerivAt_pow 5 (q 0)).const_mul (4 / 5 : ℝ)))
      ((((hasDerivAt_pow 3 (q 0)).const_mul 4).fun_add (((hasDerivAt_id (q 0)).const_mul
        2).fun_mul (hasDerivAt_const _ (q 1)))).fun_add (hasDerivAt_pow 4 (q 0)))
      (hasDerivAt_const _ (q 1)))]; ext i; fin_cases i <;> simp <;> ring
  have hfv (q : ℝ²) : partialV f_w q = toLp 2 ![q 0 ^ 2, 2 * q 0, 1] := by
    have hd (a b c : ℝ) : HasDerivAt (fun v : ℝ ↦ a + b * v + c) b (q 1) := by
      simpa using (((hasDerivAt_const (q 1) a).fun_add ((hasDerivAt_const (q 1) b).fun_mul
        (hasDerivAt_id (q 1)))).fun_add (hasDerivAt_const (q 1) c))
    rw [partialV_of_hasDerivAt (hf_c.differentiable (by simp) q)
      (by simpa [f_w] using hasDerivAt_toLp3 (hd _ _ _) (hd _ _ _) (hasDerivAt_id (q 1)))]
  obtain ⟨hf_frontal, _, hnorm_raw⟩ := @frontal_of_rawNormal f_w raw ρ hf_c hraw_c hρ_c hρ_pos
    (fun q ↦ by rw [inner_toLp3]; simp [raw, ρ]; ring)
    (fun q ↦ by rw [hfu q, real_inner_smul_left, inner_toLp3]; simp [raw])
    (fun q ↦ by rw [hfv q, inner_toLp3]; simp [raw]; ring)
  have hf_front : IsFrontOn f_w ν_w Set.univ := by
    have hinvS_c : ContDiff ℝ ∞ (fun q : ℝ² ↦ (Real.sqrt (ρ q))⁻¹) :=
      (hρ_c.sqrt fun q ↦ (hρ_pos q).ne').inv fun q ↦ (Real.sqrt_pos.mpr (hρ_pos q)).ne'
    refine ⟨hf_frontal, fun q _ w hfw hνw ↦ ?_⟩
    have hw1 : w 1 = 0 := by
      simpa [fderiv_eq_partialU_add_partialV, hfu q, hfv q] using congrArg (fun v : ℝ³ ↦ v 2) hfw
    rw [fderiv_eq_partialU_add_partialV, hw1, zero_smul, add_zero] at hνw
    have hraw_u : partialU raw q = toLp 2 ![0, -1, 2 * q 0] := partialU_of_hasDerivAt
      (hraw_c.differentiable (by simp) q) (hasDerivAt_toLp3 (hasDerivAt_const _ _)
        (hasDerivAt_id (q 0)).fun_neg ((hasDerivAt_pow 2 (q 0)).congr_deriv (by ring)))
    have hdot := congrArg (fun v : ℝ³ ↦ q 0 * v 0 + v 1) hνw
    rw [partialU_smul (hinvS_c.differentiable (by simp) q)
      (hraw_c.differentiable (by simp) q), hraw_u] at hdot
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.zero_apply, raw,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hdot
    have hw0 : w 0 = 0 := (mul_eq_zero.mp (by linear_combination -hdot)).resolve_right
      (inv_ne_zero (Real.sqrt_pos.mpr (hρ_pos q)).ne')
    ext i; fin_cases i <;> assumption
  have hlam_eq (q : ℝ²) : signedAreaDensity f_w ν_w q =
      (12 * q 0 ^ 2 + 2 * q 1 + 4 * q 0 ^ 3) * Real.sqrt (ρ q) := by
    have hcr : cross3 (toLp 2 ![q 0, 1, 0]) (toLp 2 ![q 0 ^ 2, 2 * q 0, 1]) = raw q := by
      rw [cross3_apply]; ext i; fin_cases i <;> simp [raw]; ring
    rw [signedAreaDensity_def, hfu q, hfv q, tripleProduct3_smul_left,
      show ν_w q = (Real.sqrt (ρ q))⁻¹ • raw q from rfl, tripleProduct3_smul_right,
      tripleProduct3_eq_inner_cross3_left, hcr, real_inner_self_eq_norm_sq, hnorm_raw q]
    field_simp [(Real.sqrt_pos.mpr (hρ_pos q)).ne']
  have hlam_c : ContDiff ℝ ∞ (signedAreaDensity f_w ν_w) :=
    (show signedAreaDensity f_w ν_w = fun q ↦
      (12 * q 0 ^ 2 + 2 * q 1 + 4 * q 0 ^ 3) * Real.sqrt (ρ q) from funext hlam_eq) ▸
      (((contDiff_const.mul (u0.pow 2)).add (contDiff_const.mul v1)).add
        (contDiff_const.mul (u0.pow 3))).mul (hρ_c.sqrt fun q ↦ (hρ_pos q).ne')
  have hdlam0 : fderiv ℝ (signedAreaDensity f_w ν_w) 0 ≠ 0 := fun h0 ↦ by
    have hpv : partialV (signedAreaDensity f_w ν_w) 0 = 0 := by rw [partialV_def, h0]; simp
    rw [partialV_of_hasDerivAt (hlam_c.differentiable (by simp) 0)
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun t ↦ by simp [hlam_eq, ρ]))] at hpv
    norm_num at hpv
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single 0 1
  have hη_null : IsFrontNullFieldAt f_w ν_w η 0 := by
    refine ⟨contDiffAt_const, by simp [η], Eventually.of_forall fun q hq ↦ ?_⟩
    rw [hlam_eq q] at hq; change fderiv ℝ f_w q (EuclideanSpace.single 0 1) = 0
    rw [← partialU_def, hfu q,
      (mul_eq_zero.mp hq).resolve_right (Real.sqrt_pos.mpr (hρ_pos q)).ne', zero_smul]
  let P : ℝ → ℝ := fun u ↦ 12 * u ^ 2 + 4 * u ^ 3
  let S : ℝ → ℝ := fun u ↦ Real.sqrt (1 + u ^ 2 + u ^ 4)
  have hP_c : ContDiff ℝ ∞ P :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 3))
  have hS_c : ContDiff ℝ ∞ S :=
    ((contDiff_const.add (contDiff_id.pow 2)).add (contDiff_id.pow 4)).sqrt fun _ ↦ by positivity
  have hP_d (k : ℕ) : iteratedDeriv k P 0 =
      12 * iteratedDeriv k (fun u : ℝ ↦ u ^ 2) 0 + 4 * iteratedDeriv k (fun u : ℝ ↦ u ^ 3) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (12 : ℝ) * u ^ 2) 0 :=
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (4 : ℝ) * u ^ 3) 0 :=
      (contDiff_const.mul (contDiff_id.pow 3)).contDiffAt
    rw [show P = fun u : ℝ ↦ (12 : ℝ) * u ^ 2 + 4 * u ^ 3 from rfl,
      iteratedDeriv_fun_add (h1.of_le (by simp)) (h2.of_le (by simp)),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hdir_k (k : ℕ) : (partialU^[k] (signedAreaDensity f_w ν_w)) 0 =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i P 0 *
        iteratedDeriv (k - i) S 0 := by
    rw [← toLp2_zero, ← iteratedDeriv_horizSlice k (toLp2_zero.symm ▸ hlam_c.contDiffAt),
      show (fun t ↦ signedAreaDensity f_w ν_w (toLp 2 ![t, 0])) = fun u ↦ P u * S u from
        funext fun _ ↦ by simp [hlam_eq, ρ, P, S],
      iteratedDeriv_fun_mul (hP_c.contDiffAt.of_le (by simp)) (hS_c.contDiffAt.of_le (by simp))]
  have heq_dir : dirDeriv η (signedAreaDensity f_w ν_w) = partialU (signedAreaDensity f_w ν_w) :=
    funext fun _ ↦ by simp [dirDeriv_eq_add, η]
  have hdir1 : dirDeriv η (signedAreaDensity f_w ν_w) 0 = 0 := by
    rw [heq_dir]; simpa [Finset.sum_range_succ, hP_d] using hdir_k 1
  have hdir2 : iterDirDeriv η 2 (signedAreaDensity f_w ν_w) 0 ≠ 0 := by
    rw [iterDirDeriv_two, heq_dir, show dirDeriv η (partialU (signedAreaDensity f_w ν_w)) 0 =
        (partialU^[2] (signedAreaDensity f_w ν_w)) 0 by simp [dirDeriv_eq_add, η], hdir_k 2]
    simp only [Finset.sum_range_succ, hP_d, iteratedDeriv_pow_zero, Nat.factorial]; norm_num [S]
  have h2_w : IsSecondKindNonDegenerateAt f_w ν_w 0 :=
    (hf_front.isFrontalOn.isSecondKindNonDegenerateAt_iff_of_nullField (Set.mem_univ 0)
      ⟨by simp [hlam_eq], hdlam0⟩ hη_null).mpr hdir1
  exact ⟨hf_front, h2_w, ⟨η, hη_null, hdir2⟩,
    isSwallowtailFrontAt_of_secondKind hf_front (Set.mem_univ 0) h2_w ⟨η, hη_null, hdir2⟩⟩

/-- **Sharpness / negative witness**: the standard cuspidal edge `cuspidalEdgeModel`
`(u, v) ↦ (u, v^2, v^3)` is not a swallowtail front at `0`. -/
theorem not_isSwallowtailFrontAt_cuspidalEdge : ¬ IsSwallowtailFrontAt cuspidalEdgeModel 0 := by
  intro hsw
  let raw : ℝ² → ℝ³ := fun q ↦ toLp 2 ![0, -3 * q 1, 2]
  let ρ : ℝ² → ℝ := fun q ↦ 4 + 9 * q 1 ^ 2
  obtain ⟨hf_frontal, _, _⟩ := @frontal_of_rawNormal cuspidalEdgeModel raw ρ
    contDiff_cuspidalEdgeModel
    (contDiff_toLp3_of contDiff_const (contDiff_const.mul (contDiff_coord2 1)) contDiff_const)
    (contDiff_const.add (contDiff_const.mul ((contDiff_coord2 1).pow 2)))
    (fun _ ↦ by dsimp [ρ]; positivity) (fun q ↦ by rw [inner_toLp3]; dsimp [raw, ρ]; ring)
    (fun q ↦ by rw [partialU_of_hasDerivAt (contDiff_cuspidalEdgeModel.differentiable (by simp) q)
      (hasDerivAt_toLp3 (hasDerivAt_id (q 0)) (hasDerivAt_const _ (q 1 ^ 2))
        (hasDerivAt_const _ (q 1 ^ 3))), inner_toLp3]; simp [raw])
    (fun q ↦ by
      rw [partialV_of_hasDerivAt (contDiff_cuspidalEdgeModel.differentiable (by simp) q)
        (hasDerivAt_toLp3 (hasDerivAt_const _ (q 0)) (hasDerivAt_pow 2 (q 1))
          (hasDerivAt_pow 3 (q 1))), inner_toLp3]; simp [raw]; ring)
  exact not_isFirstKind_and_isSecondKind cuspidalEdgeModel (fun q ↦ (Real.sqrt (ρ q))⁻¹ • raw q) 0
    ⟨hf_frontal.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt (Set.mem_univ 0)
      isCuspidalEdgeAt_cuspidalEdgeModel_zero,
      (hf_frontal.isSecondKindNonDegenerateAt_of_isSwallowtailFrontAt (Set.mem_univ 0) hsw).1⟩

end
end WaveFront
