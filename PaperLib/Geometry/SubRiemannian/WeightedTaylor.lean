module

public import PaperLib.Geometry.SubRiemannian.WeightedDilation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Weighted Multi-Index Derivatives and Taylor Remainder Bounds

Coordinate partial derivatives `Manifold.partialDeriv`, multi-index partial derivatives
`Manifold.multiPartialDeriv`, weighted multi-index finsets `Manifold.multiIndexFinset`, and
weighted homogeneous Taylor polynomials `Manifold.weightedTaylorPoly` on `Fin n → ℝ`, with uniform
remainder bounds on closed homogeneous cubes and uniqueness via anisotropic dilation limits.

## Main declarations

- `Manifold.partialDeriv`, `Manifold.multiPartialDeriv`: coordinate and multi-index partial
  derivatives on `Fin n → ℝ`, with linearity, Schwarz symmetry, and monomial differentiation.
- `Manifold.multiIndexFinset`, `Manifold.weightedTaylorPoly`: finite sets of multi-indices of
  weighted degree `d` and `δ^w`-homogeneous Taylor polynomials.
- `Manifold.exists_weightedTaylor_remainder_bounds`,
  `Manifold.tendsto_weightedDilation_eq_of_remainder_bound`: weighted Taylor remainder bounds on
  `Manifold.weightedCube w ρ` and uniqueness of the leading polynomial via dilation limits `t → 0⁺`.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff NNReal ENNReal

namespace Manifold

section WeightedTaylor

variable {n : ℕ}

/-- The `i`-th coordinate partial derivative `∂_{x_i} f(x) = Df(x)(e_i)` on `Fin n → ℝ`. -/
noncomputable def partialDeriv (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv_def (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := rfl

@[simp] theorem partialDeriv_const (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by simp [partialDeriv]

/-- Local congruence of `partialDeriv` under eventual equality in `𝓝 x`. -/
theorem partialDeriv_congr {i : Fin n} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : f =ᶠ[𝓝 x] g) :
    partialDeriv i f x = partialDeriv i g x := by rw [partialDeriv, partialDeriv, h.fderiv_eq]

/-- Linearity of `partialDeriv` on sums of differentiable functions. -/
theorem partialDeriv_add {i : Fin n} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

/-- Linearity of `partialDeriv` on differences of differentiable functions. -/
theorem partialDeriv_sub {i : Fin n} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_sub hf hg]

/-- Scalar multiplication rule for `partialDeriv`. -/
theorem partialDeriv_const_mul {i : Fin n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  simp [partialDeriv, fderiv_const_mul hf]

/-- Product rule for `partialDeriv`. -/
theorem partialDeriv_mul {i : Fin n} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_mul hf hg]; ring

/-- Finite-sum linearity of `partialDeriv`. -/
theorem partialDeriv_sum {ι : Type*} (s : Finset ι) (i : Fin n) (f : ι → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp [partialDeriv, fderiv_fun_sum hf]

/-- Coordinate expansion of the Fréchet derivative `fderiv ℝ f x v` in terms of `partialDeriv`. -/
theorem fderiv_apply_eq_sum_partialDeriv (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ i : Fin n, v i * partialDeriv i f x := by
  conv_lhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) by ext k; simp [Pi.single_apply]]
  simp [map_sum, map_smul, partialDeriv]

/-- Real-analyticity is preserved by `partialDeriv i`. -/
theorem analyticAt_partialDeriv {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (i : Fin n) : AnalyticAt ℝ (partialDeriv i f) x := by
  change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ f) x
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).analyticAt _).comp hf.fderiv

/-- Symmetry of second coordinate partial derivatives for `C²` germs. -/
theorem partialDeriv_comm {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hstep : ∀ a b : Fin n, partialDeriv a (partialDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦
    congrArg (fun L ↦ L (Pi.single a 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv
  rw [hstep i j, hstep j i]; exact hf.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- Coordinate partial derivative of a linear coordinate projection. -/
theorem partialDeriv_coord (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if j = i then 1 else 0 := by
  classical
  have h : HasFDerivAt (fun y : Fin n → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt
  rw [partialDeriv, h.fderiv]; simp [Pi.single_apply]

private lemma hasDerivAt_coord_line (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
  simpa only [one_smul] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x

/-- Vanishing of `partialDeriv i f x` when `f` is locally constant along the `i`-th coordinate
line through `x`. -/
theorem partialDeriv_eq_zero_of_eventually_const_line {i : Fin n} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hconst : ∀ᶠ t in 𝓝 (0 : ℝ), f (x + t • Pi.single i 1) = f x) :
    partialDeriv i f x = 0 := by
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hfx.comp_hasDerivAt 0 (hasDerivAt_coord_line x i)).unique
    ((hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq hconst)

/-- Vanishing of `partialDeriv i f x` when `f` agrees with `f x` near `x` whenever all coordinates
other than `i` match `x`. -/
theorem partialDeriv_eq_zero_of_nhds_coord_eq {i : Fin n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (h : ∀ᶠ y in 𝓝 x, (∀ j ≠ i, y j = x j) → f y = f x) :
    partialDeriv i f x = 0 := by
  have htend : Tendsto (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hasDerivAt_coord_line x i).continuousAt.tendsto
  exact partialDeriv_eq_zero_of_eventually_const_line hf
    ((htend.eventually h).mono fun _ ht ↦ ht fun j hji ↦ by simp [hji])

/-- Multi-index partial derivative `∂^α f`, iterating `partialDeriv i` `α i` times. -/
noncomputable def multiPartialDeriv (α : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  Fin.foldl n (fun g i ↦ (partialDeriv i)^[α i] g) f

theorem multiPartialDeriv_def (α : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ) :
    multiPartialDeriv α f = Fin.foldl n (fun g i ↦ (partialDeriv i)^[α i] g) f := rfl

@[simp] theorem multiPartialDeriv_zero (f : (Fin n → ℝ) → ℝ) :
    multiPartialDeriv (0 : Fin n → ℕ) f = f := by
  suffices ∀ (m : ℕ) (g : (Fin n → ℝ) → ℝ), Fin.foldl m (fun h _ ↦ h) g = g from this n f
  intro m; induction m with
  | zero => exact fun _ ↦ rfl
  | succ m ih => exact fun g ↦ (Fin.foldl_succ ..).trans (ih g)

private lemma analyticAt_iter_pd {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (i : Fin n) (k : ℕ) : AnalyticAt ℝ ((partialDeriv i)^[k] f) x := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact analyticAt_partialDeriv ih i

/-- Real-analyticity is preserved by `multiPartialDeriv α`. -/
theorem analyticAt_multiPartialDeriv {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (α : Fin n → ℕ) : AnalyticAt ℝ (multiPartialDeriv α f) x := by
  suffices ∀ (m : ℕ) (emb : Fin m → Fin n) (g : (Fin n → ℝ) → ℝ), AnalyticAt ℝ g x →
      AnalyticAt ℝ (Fin.foldl m (fun h k ↦ (partialDeriv (emb k))^[α (emb k)] h) g) x from
    this n id f hf
  intro m; induction m with
  | zero => exact fun _ _ hg ↦ hg
  | succ m ih =>
    exact fun emb _ hg ↦ Fin.foldl_succ .. ▸
      ih (fun k ↦ emb k.succ) _ (analyticAt_iter_pd hg (emb 0) (α (emb 0)))

private lemma pd_evEq {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    partialDeriv i f =ᶠ[𝓝 x] partialDeriv i g :=
  h.eventuallyEq_nhds.mono fun _ hy ↦ partialDeriv_congr hy

private lemma iter_pd_evEq {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : f =ᶠ[𝓝 x] g)
    (i : Fin n) (k : ℕ) : (partialDeriv i)^[k] f =ᶠ[𝓝 x] (partialDeriv i)^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [Function.iterate_succ_apply'] using pd_evEq ih i

private lemma foldl_evEq {x : Fin n → ℝ} (m : ℕ) (emb : Fin m → Fin n) (α : Fin n → ℕ)
    {f g : (Fin n → ℝ) → ℝ} (h : f =ᶠ[𝓝 x] g) :
    Fin.foldl m (fun h k ↦ (partialDeriv (emb k))^[α (emb k)] h) f =ᶠ[𝓝 x]
      Fin.foldl m (fun h k ↦ (partialDeriv (emb k))^[α (emb k)] h) g := by
  induction m generalizing f g with
  | zero => exact h
  | succ m ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact ih (fun k ↦ emb k.succ) (iter_pd_evEq h (emb 0) (α (emb 0)))

/-- Eventual equality in `𝓝 x` is preserved by `multiPartialDeriv α`. -/
theorem multiPartialDeriv_eventuallyEq {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (α : Fin n → ℕ) :
    multiPartialDeriv α f =ᶠ[𝓝 x] multiPartialDeriv α g := foldl_evEq n id α h

/-- Local germ congruence for `multiPartialDeriv α` at `x`. -/
theorem multiPartialDeriv_congr {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (α : Fin n → ℕ) : multiPartialDeriv α f x = multiPartialDeriv α g x :=
  (multiPartialDeriv_eventuallyEq h α).eq_of_nhds

/-- Translation invariance of `multiPartialDeriv α` by a constant vector `v : Fin n → ℝ`. -/
theorem multiPartialDeriv_add_const (α : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    multiPartialDeriv α (fun y ↦ f (y + v)) x = multiPartialDeriv α f (x + v) := by
  have hpd : ∀ (i : Fin n) (g : (Fin n → ℝ) → ℝ),
      partialDeriv i (fun y ↦ g (y + v)) = fun y ↦ partialDeriv i g (y + v) := fun i g ↦
    funext fun y ↦ by simp [partialDeriv, fderiv_comp_add_right]
  have hit : ∀ (i : Fin n) (k : ℕ) (g : (Fin n → ℝ) → ℝ),
      (partialDeriv i)^[k] (fun y ↦ g (y + v)) = fun y ↦ (partialDeriv i)^[k] g (y + v) := by
    intro i k; induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih => intro g; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpd]
  suffices ∀ (m : ℕ) (emb : Fin m → Fin n) (g : (Fin n → ℝ) → ℝ),
      Fin.foldl m (fun h k ↦ (partialDeriv (emb k))^[α (emb k)] h) (fun y ↦ g (y + v)) =
        fun y ↦ Fin.foldl m (fun h k ↦ (partialDeriv (emb k))^[α (emb k)] h) g (y + v) from
    congrFun (this n id f) x
  intro m; induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro emb g; rw [Fin.foldl_succ, Fin.foldl_succ, hit]; exact ih (fun k ↦ emb k.succ) _

private lemma pd_iter_comm_evEq {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (i j : Fin n) (k : ℕ) :
    partialDeriv i ((partialDeriv j)^[k] f) =ᶠ[𝓝 x] (partialDeriv j)^[k] (partialDeriv i f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hc : partialDeriv i (partialDeriv j ((partialDeriv j)^[k] f)) =ᶠ[𝓝 x]
        partialDeriv j (partialDeriv i ((partialDeriv j)^[k] f)) :=
      (analyticAt_iter_pd hf j k).eventually_analyticAt.mono fun _ hy ↦
        partialDeriv_comm (hy.contDiffAt (n := 2)) i j
    exact hc.trans (pd_evEq ih j)

private lemma foldl_comm_pd {x : Fin n → ℝ} (m : ℕ) (emb : Fin m → Fin n) (α : Fin n → ℕ)
    (i : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticAt ℝ f x) :
    partialDeriv i (Fin.foldl m (fun g k ↦ (partialDeriv (emb k))^[α (emb k)] g) f) =ᶠ[𝓝 x]
      Fin.foldl m (fun g k ↦ (partialDeriv (emb k))^[α (emb k)] g) (partialDeriv i f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact (ih (fun k ↦ emb k.succ) (analyticAt_iter_pd hf (emb 0) (α (emb 0)))).trans
      (foldl_evEq m (fun k ↦ emb k.succ) α (pd_iter_comm_evEq hf i (emb 0) (α (emb 0))))

/-- Incrementing `α` by `Pi.single i 1` composes `multiPartialDeriv α` with `partialDeriv i` as a
germ at `x` for real-analytic `f`. -/
theorem multiPartialDeriv_add_single_eventuallyEq {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (α : Fin n → ℕ) (i : Fin n) :
    multiPartialDeriv (α + Pi.single i 1) f =ᶠ[𝓝 x] partialDeriv i (multiPartialDeriv α f) := by
  classical
  let e : Fin n → ℕ := Pi.single i 1
  suffices ∀ (m : ℕ) (emb : Fin m ↪ Fin n) (_ : ∃ k, emb k = i) (g : (Fin n → ℝ) → ℝ),
      AnalyticAt ℝ g x →
      Fin.foldl m (fun h k ↦ (partialDeriv (emb k))^[(α + e) (emb k)] h) g =ᶠ[𝓝 x]
        partialDeriv i (Fin.foldl m (fun h k ↦ (partialDeriv (emb k))^[α (emb k)] h) g) from
    this n (Function.Embedding.refl (Fin n)) ⟨i, rfl⟩ f hf
  intro m; induction m with
  | zero => rintro _ ⟨k, _⟩; exact k.elim0
  | succ m ih =>
    intro emb ⟨k₀, hk₀⟩ g hg
    let emb' : Fin m ↪ Fin n :=
      ⟨fun k ↦ emb k.succ, fun _ _ h ↦ Fin.succ_injective _ (emb.injective h)⟩
    rw [Fin.foldl_succ, Fin.foldl_succ]
    by_cases h0 : emb 0 = i
    · have hstep : (fun (h : (Fin n → ℝ) → ℝ) (k : Fin m) ↦
          (partialDeriv (emb k.succ))^[(α + e) (emb k.succ)] h) =
          fun h k ↦ (partialDeriv (emb k.succ))^[α (emb k.succ)] h :=
        funext₂ fun h k ↦ by
          have hne : emb k.succ ≠ i := fun hk ↦
            Fin.succ_ne_zero k (emb.injective (hk.trans h0.symm))
          simp [e, hne]
      have hs0 : (α + e) (emb 0) = α (emb 0) + 1 := by simp [e, h0]
      rw [hstep, hs0, h0, Function.iterate_succ_apply']
      exact (foldl_comm_pd m emb' α i (analyticAt_iter_pd hg i (α i))).symm
    · have hex : ∃ k : Fin m, emb' k = i :=
        Fin.cases (fun h ↦ absurd h h0) (fun j hj ↦ ⟨j, hj⟩) k₀ hk₀
      have hs0 : (α + e) (emb 0) = α (emb 0) := by simp [e, h0]
      rw [hs0]; exact ih emb' hex _ (analyticAt_iter_pd hg (emb 0) (α (emb 0)))

/-- Pointwise identity `∂^{α + e_i} f(x) = ∂_i (∂^α f)(x)` for real-analytic germs. -/
theorem multiPartialDeriv_add_single {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (α : Fin n → ℕ) (i : Fin n) :
    multiPartialDeriv (α + Pi.single i 1) f x = partialDeriv i (multiPartialDeriv α f) x :=
  (multiPartialDeriv_add_single_eventuallyEq hf α i).eq_of_nhds

/-- Pointwise identity `∂^α (∂_i f)(x) = ∂^{α + e_i} f(x)` for real-analytic germs. -/
theorem multiPartialDeriv_partialDeriv {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (α : Fin n → ℕ) (i : Fin n) :
    multiPartialDeriv α (partialDeriv i f) x = multiPartialDeriv (α + Pi.single i 1) f x :=
  ((foldl_comm_pd n id α i hf).symm.trans
    (multiPartialDeriv_add_single_eventuallyEq hf α i).symm).eq_of_nhds

/-- Induction principle on multi-indices `α : Fin n → ℕ` by single-coordinate increments. -/
theorem multiPartialDeriv_induction {P : (Fin n → ℕ) → Prop}
    (h0 : P 0) (hstep : ∀ α i, P α → P (α + Pi.single i 1)) (α : Fin n → ℕ) : P α := by
  classical
  induction h : ∑ i, α i using Nat.strong_induction_on generalizing α with
  | ind k ih =>
    by_cases hα : α = 0
    · exact hα ▸ h0
    · obtain ⟨i, hi⟩ : ∃ i, 0 < α i := by
        by_contra hc; push Not at hc; exact hα (funext fun i ↦ Nat.eq_zero_of_le_zero (hc i))
      let γ : Fin n → ℕ := Function.update α i (α i - 1)
      have hαeq : α = γ + Pi.single i 1 := funext fun j ↦ by
        by_cases hj : j = i <;> [(subst hj; simp [γ]; omega); simp [γ, hj]]
      exact hαeq ▸ hstep γ i (ih (∑ j, γ j) (by
        rw [← h, hαeq]; simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib]
        simp [Pi.single_apply]) γ rfl)

/-- Additivity of `multiPartialDeriv α` on real-analytic germs. -/
theorem multiPartialDeriv_add_fun {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (α : Fin n → ℕ) :
    multiPartialDeriv α (fun y ↦ f y + g y) x =
      multiPartialDeriv α f x + multiPartialDeriv α g x := by
  refine multiPartialDeriv_induction
    (P := fun β ↦ ∀ {f g}, AnalyticAt ℝ f x → AnalyticAt ℝ g x →
      multiPartialDeriv β (fun y ↦ f y + g y) x =
        multiPartialDeriv β f x + multiPartialDeriv β g x)
    (fun _ _ ↦ by simp) (fun β i ih {f g} hf hg ↦ ?_) α hf hg
  have heq : partialDeriv i (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv i f y + partialDeriv i g y := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with _ hfy hgy
    exact partialDeriv_add hfy.differentiableAt hgy.differentiableAt
  rw [← multiPartialDeriv_partialDeriv (hf.fun_add hg) β i, multiPartialDeriv_congr heq β,
    ih (analyticAt_partialDeriv hf i) (analyticAt_partialDeriv hg i),
    multiPartialDeriv_partialDeriv hf β i, multiPartialDeriv_partialDeriv hg β i]

/-- Scalar linearity of `multiPartialDeriv α` on real-analytic germs. -/
theorem multiPartialDeriv_const_mul {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (c : ℝ) (hf : AnalyticAt ℝ f x) (α : Fin n → ℕ) :
    multiPartialDeriv α (fun y ↦ c * f y) x = c * multiPartialDeriv α f x := by
  refine multiPartialDeriv_induction
    (P := fun β ↦ ∀ {f}, AnalyticAt ℝ f x →
      multiPartialDeriv β (fun y ↦ c * f y) x = c * multiPartialDeriv β f x)
    (fun _ ↦ by simp) (fun β i ih {f} hf ↦ ?_) α hf
  have heq : partialDeriv i (fun y ↦ c * f y) =ᶠ[𝓝 x] fun y ↦ c * partialDeriv i f y :=
    hf.eventually_analyticAt.mono fun _ hy ↦ partialDeriv_const_mul c hy.differentiableAt
  rw [← multiPartialDeriv_partialDeriv (analyticAt_const.fun_mul hf) β i,
    multiPartialDeriv_congr heq β, ih (analyticAt_partialDeriv hf i),
    multiPartialDeriv_partialDeriv hf β i]

/-- Subtraction linearity of `multiPartialDeriv α` on real-analytic germs. -/
theorem multiPartialDeriv_sub_fun {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (α : Fin n → ℕ) :
    multiPartialDeriv α (fun y ↦ f y - g y) x =
      multiPartialDeriv α f x - multiPartialDeriv α g x := by
  rw [show (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) * g y from funext fun _ ↦ by ring,
    multiPartialDeriv_add_fun hf (analyticAt_const.fun_mul hg),
    multiPartialDeriv_const_mul (-1) hg]; ring

/-- Positive-order multi-index partial derivatives of constants vanish. -/
theorem multiPartialDeriv_const {x : Fin n → ℝ} (c : ℝ) {α : Fin n → ℕ} (hα : α ≠ 0) :
    multiPartialDeriv α (fun _ ↦ c) x = 0 := by
  have hz : ∀ δ : Fin n → ℕ, multiPartialDeriv δ (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x = 0 :=
    multiPartialDeriv_induction (by simp) fun δ j ih ↦ by
      rw [← multiPartialDeriv_partialDeriv analyticAt_const δ j,
        show partialDeriv j (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from
          funext (partialDeriv_const j 0), ih]
  refine multiPartialDeriv_induction (P := fun β ↦ β ≠ 0 → multiPartialDeriv β (fun _ ↦ c) x = 0)
    (fun h ↦ absurd rfl h) (fun β i _ _ ↦ ?_) α hα
  rw [← multiPartialDeriv_partialDeriv analyticAt_const β i,
    show partialDeriv i (fun _ : Fin n → ℝ ↦ c) = fun _ ↦ 0 from funext (partialDeriv_const i c),
    hz β]

/-- Finite-sum linearity of `multiPartialDeriv α` on real-analytic germs. -/
theorem multiPartialDeriv_sum_fun {ι : Type*} (s : Finset ι) {x : Fin n → ℝ}
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ k ∈ s, AnalyticAt ℝ (f k) x) (α : Fin n → ℕ) :
    multiPartialDeriv α (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, multiPartialDeriv α (f k) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    by_cases hα : α = 0 <;> [simp [hα]; exact multiPartialDeriv_const 0 hα]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (multiPartialDeriv_add_fun (hf a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_sum s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) α).trans
      (congrArg _ (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))

private lemma partialDeriv_coordMonomial (i : Fin n) (α : Fin n → ℕ) (x : Fin n → ℝ) :
    partialDeriv i (coordMonomial α) x = (α i : ℝ) * coordMonomial (α - Pi.single i 1) x := by
  classical
  let pi := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hsplit : coordMonomial α =
      fun y : Fin n → ℝ ↦ y i ^ α i * ∏ j ∈ Finset.univ.erase i, y j ^ α j := funext fun y ↦ by
    rw [coordMonomial_def]
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ y j ^ α j) (Finset.mem_univ i)).symm
  have hd1 : HasFDerivAt (fun y : Fin n → ℝ ↦ y i ^ α i)
      (((α i : ℝ) * x i ^ (α i - 1)) • pi) x :=
    (hasDerivAt_pow (α i) (x i)).comp_hasFDerivAt (f := pi) x pi.hasFDerivAt
  have hd2 : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ ∏ j ∈ Finset.univ.erase i, y j ^ α j) x :=
    (Finset.analyticAt_fun_prod (Finset.univ.erase i) fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).analyticAt x).pow
        _).differentiableAt
  have hzero : partialDeriv i (fun y : Fin n → ℝ ↦ ∏ j ∈ Finset.univ.erase i, y j ^ α j) x = 0 :=
    partialDeriv_eq_zero_of_eventually_const_line hd2 (Eventually.of_forall fun _ ↦
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])
  have hp1 : partialDeriv i (fun y : Fin n → ℝ ↦ y i ^ α i) x = (α i : ℝ) * x i ^ (α i - 1) := by
    rw [partialDeriv, hd1.fderiv]; simp [pi]
  rw [hsplit, partialDeriv_mul hd1.differentiableAt hd2, hp1, hzero, mul_zero, add_zero, mul_assoc]
  congr 1; rw [coordMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.sub_apply, Pi.single_eq_same]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])

/-- Multi-index partial derivative of a coordinate monomial via falling factorials. -/
theorem multiPartialDeriv_coordMonomial (β α : Fin n → ℕ) (x : Fin n → ℝ) :
    multiPartialDeriv β (coordMonomial α) x =
      (∏ i, ((α i).descFactorial (β i) : ℝ)) * coordMonomial (α - β) x := by
  classical
  refine multiPartialDeriv_induction
    (P := fun γ ↦ ∀ y, multiPartialDeriv γ (coordMonomial α) y =
      (∏ i, ((α i).descFactorial (γ i) : ℝ)) * coordMonomial (α - γ) y)
    (fun y ↦ by simp [show α - (0 : Fin n → ℕ) = α from funext fun _ ↦ Nat.sub_zero _])
    (fun γ i ih y ↦ ?_) β x
  rw [multiPartialDeriv_add_single (analyticAt_coordMonomial α y) γ i,
    show multiPartialDeriv γ (coordMonomial α) =
      fun z ↦ (∏ j, ((α j).descFactorial (γ j) : ℝ)) * coordMonomial (α - γ) z from funext ih,
    partialDeriv_const_mul _ (analyticAt_coordMonomial (α - γ) y).differentiableAt,
    partialDeriv_coordMonomial i (α - γ) y,
    show α - γ - Pi.single i 1 = α - (γ + Pi.single i 1) from
      funext fun j ↦ by simp only [Pi.sub_apply, Pi.add_apply]; omega, ← mul_assoc]
  congr 1; let e : Fin n → ℕ := Pi.single i 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  symm; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ((α j).descFactorial ((γ + e) j) : ℝ) =
      ∏ j ∈ Finset.univ.erase i, ((α j).descFactorial (γ j) : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, (Finset.mem_erase.mp hj).1]
  rw [hrest, Pi.add_apply, Pi.single_eq_same, Nat.descFactorial_succ, Nat.cast_mul, Pi.sub_apply]
  ring

/-- Evaluation of `multiPartialDeriv β (coordMonomial α)` at `0`. -/
theorem multiPartialDeriv_coordMonomial_zero (β α : Fin n → ℕ) :
    multiPartialDeriv β (coordMonomial α) 0 =
      if β = α then ∏ i, ((α i).factorial : ℝ) else 0 := by
  classical
  rw [multiPartialDeriv_coordMonomial]; split_ifs with h
  · subst h; rw [show β - β = (0 : Fin n → ℕ) from funext fun _ ↦ Nat.sub_self _]
    simp [Nat.descFactorial_self]
  · have ⟨i, hi⟩ : ∃ i, β i ≠ α i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hz : coordMonomial (α - β) 0 = 0 := by
        rw [coordMonomial_def]; exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp only [Pi.zero_apply, Pi.sub_apply]; exact zero_pow (by omega))
      rw [hz, mul_zero]
    · have hz : ∏ j, ((α j).descFactorial (β j) : ℝ) = 0 := Finset.prod_eq_zero
        (Finset.mem_univ i) (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero])
      rw [hz, zero_mul]

/-- The finite set of multi-indices `α : Fin n → ℕ` with `α i ≤ d` and `weightedDegree w α = d`. -/
def multiIndexFinset (w : Fin n → ℕ) (d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (d + 1))).filter (fun α ↦ weightedDegree w α = d)

theorem multiIndexFinset_def (w : Fin n → ℕ) (d : ℕ) :
    multiIndexFinset w d = (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (d + 1))).filter
      (fun α ↦ weightedDegree w α = d) := rfl

/-- Membership in `multiIndexFinset w d` when `1 ≤ w i` for all `i`. -/
theorem mem_multiIndexFinset {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {d : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexFinset w d ↔ weightedDegree w α = d := by
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hdeg i; rw [weightedDegree_def] at hdeg
  exact (Nat.le_mul_of_pos_right (α i) (hw i)).trans
    ((Finset.single_le_sum (f := fun j ↦ α j * w j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hdeg)

/-- The `w`-homogeneous Taylor polynomial of weighted degree `d` of `a` at `0`. -/
noncomputable def weightedTaylorPoly (w : Fin n → ℕ) (d : ℕ) (a : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ multiIndexFinset w d,
    (multiPartialDeriv α a 0 / (∏ i, ((α i).factorial : ℝ))) * coordMonomial α x

theorem weightedTaylorPoly_def (w : Fin n → ℕ) (d : ℕ) (a : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    weightedTaylorPoly w d a x = ∑ α ∈ multiIndexFinset w d,
      (multiPartialDeriv α a 0 / (∏ i, ((α i).factorial : ℝ))) * coordMonomial α x := rfl

/-- `weightedTaylorPoly w d a` is `δ^w`-homogeneous of degree `d`. -/
theorem isWeightedHomogeneous_weightedTaylorPoly (w : Fin n → ℕ) (d : ℕ) (a : (Fin n → ℝ) → ℝ) :
    IsWeightedHomogeneous w d (weightedTaylorPoly w d a) :=
  isWeightedHomogeneous_sum (multiIndexFinset w d) w d _ fun α hα ↦
    (Finset.mem_filter.mp hα).2 ▸ (isWeightedHomogeneous_coordMonomial w α).smul _

/-- `weightedTaylorPoly w d a` is real-analytic at every point of `Fin n → ℝ`. -/
theorem analyticAt_weightedTaylorPoly (w : Fin n → ℕ) (d : ℕ) (a : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : AnalyticAt ℝ (weightedTaylorPoly w d a) x :=
  Finset.analyticAt_fun_sum (multiIndexFinset w d) fun α _ ↦
    analyticAt_const.mul (analyticAt_coordMonomial α x)

/-- Multi-index partial derivatives of `weightedTaylorPoly w d a` at `0`. -/
theorem multiPartialDeriv_weightedTaylorPoly_zero {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (d : ℕ) (a : (Fin n → ℝ) → ℝ) (β : Fin n → ℕ) :
    multiPartialDeriv β (weightedTaylorPoly w d a) 0 =
      if weightedDegree w β = d then multiPartialDeriv β a 0 else 0 := by
  classical
  have hsum := multiPartialDeriv_sum_fun (multiIndexFinset w d) (x := 0)
    (fun α y ↦ (multiPartialDeriv α a 0 / (∏ i, ((α i).factorial : ℝ))) * coordMonomial α y)
    (fun α _ ↦ analyticAt_const.mul (analyticAt_coordMonomial α 0)) β
  rw [show weightedTaylorPoly w d a = fun y ↦ ∑ α ∈ multiIndexFinset w d,
      (multiPartialDeriv α a 0 / (∏ i, ((α i).factorial : ℝ))) * coordMonomial α y from rfl, hsum]
  have ht : ∀ α ∈ multiIndexFinset w d,
      multiPartialDeriv β
        (fun y ↦ (multiPartialDeriv α a 0 / (∏ i, ((α i).factorial : ℝ))) * coordMonomial α y) 0 =
      if β = α then multiPartialDeriv β a 0 else 0 := fun α _ ↦ by
    rw [multiPartialDeriv_const_mul _ (analyticAt_coordMonomial α 0),
      multiPartialDeriv_coordMonomial_zero]
    split_ifs with h
    · subst h; exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · rw [mul_zero]
  rw [Finset.sum_congr rfl ht]; simp only [Finset.sum_ite_eq, mem_multiIndexFinset hw]

private def indexHist {k : ℕ} (s : Fin k → Fin n) : Fin n → ℕ :=
  fun i ↦ (Finset.univ.filter fun j : Fin k ↦ s j = i).card

private lemma sum_indexHist {k : ℕ} (s : Fin k → Fin n) : ∑ i : Fin n, indexHist s i = k := by
  simpa [indexHist] using (Finset.card_eq_sum_card_fiberwise
    (f := s) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin n)))
    (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma prod_eq_coordMonomial_indexHist {k : ℕ} (s : Fin k → Fin n) (x : Fin n → ℝ) :
    ∏ j : Fin k, x (s j) = coordMonomial (indexHist s) x := by
  rw [coordMonomial_def, ← Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin n)))
    (g := s) (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ x (s j))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun j hj ↦ congrArg x (Finset.mem_filter.mp hj).2, Finset.prod_const]
  rfl

private lemma indexHist_succ {k : ℕ} (s : Fin (k + 1) → Fin n) :
    indexHist s = indexHist (fun j : Fin k ↦ s j.succ) + Pi.single (s 0) 1 := by
  classical
  ext i; simp only [indexHist, Finset.card_filter, Fin.sum_univ_succ, Pi.add_apply, Pi.single_apply]
  by_cases h : s 0 = i <;> [simp [h, add_comm]; simp [h, Ne.symm h]]

private lemma iteratedFDeriv_single_eq_multiPartialDeriv {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) : ∀ {k : ℕ} (s : Fin k → Fin n),
      iteratedFDeriv ℝ k f x (fun j ↦ Pi.single (s j) 1) =
        multiPartialDeriv (indexHist s) f x := by
  intro k; induction k generalizing x with
  | zero =>
    intro s; rw [show indexHist s = 0 from funext fun _ ↦ by simp [indexHist],
      multiPartialDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro s; let s' : Fin k → Fin n := fun j ↦ s j.succ
    have hev : (fun y ↦ iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (s' j) 1)) =ᶠ[𝓝 x]
        multiPartialDeriv (indexHist s') f := hf.eventually_analyticAt.mono fun _ hy ↦ ih hy s'
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      (hf.contDiffAt (n := ω)).differentiableAt_iteratedFDeriv (by simp)
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Fin n → ℝ) ℝ
      (fun j ↦ Pi.single (s' j) 1)).hasFDerivAt.comp x hdiff.hasFDerivAt
    have hpd : partialDeriv (s 0) (fun y ↦ iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (s' j) 1)) x =
        iteratedFDeriv ℝ (k + 1) f x (fun j ↦ Pi.single (s j) 1) := by
      rw [iteratedFDeriv_succ_apply_left, partialDeriv]
      exact congrArg (fun L ↦ L (Pi.single (s 0) 1)) hcomp.fderiv
    rw [← hpd, partialDeriv_congr hev, ← multiPartialDeriv_add_single hf (indexHist s') (s 0),
      ← indexHist_succ s]

private lemma card_perm_comp_eq {k : ℕ} (s₀ s : Fin k → Fin n) (h : indexHist s = indexHist s₀) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ s₀ ∘ σ = s).card =
      ∏ i : Fin n, (indexHist s₀ i).factorial := by
  classical
  rw [← Fintype.card_subtype]
  let eFiber : {σ : Equiv.Perm (Fin k) // s₀ ∘ σ = s} ≃
      ∀ i : Fin n, {j : Fin k // s j = i} ≃ {j : Fin k // s₀ j = i} :=
    { toFun := fun ⟨σ, hσ⟩ i ↦
        ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj ▸ congrFun hσ j⟩,
         fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by have := congrFun hσ (σ.symm j); simpa [hj] using this.symm⟩,
         fun ⟨j, _⟩ ↦ Subtype.ext (σ.symm_apply_apply j),
         fun ⟨j, _⟩ ↦ Subtype.ext (σ.apply_symm_apply j)⟩
      invFun := fun f ↦ ⟨((Equiv.sigmaFiberEquiv s).symm.trans (Equiv.sigmaCongrRight f)).trans
        (Equiv.sigmaFiberEquiv s₀), funext fun j ↦ (f (s j) ⟨j, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext _ ⟨_, hj⟩; subst hj; rfl }
  rw [Fintype.card_congr eFiber, Fintype.card_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcard : Fintype.card {j : Fin k // s j = i} = Fintype.card {j : Fin k // s₀ j = i} := by
    simpa only [Fintype.card_subtype, indexHist] using congrFun h i
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard)]
  simpa only [Fintype.card_subtype, indexHist] using congrArg Nat.factorial hcard

private lemma exists_tuple_of_sum_eq {k : ℕ} (α : Fin n → ℕ) (hα : ∑ i, α i = k) :
    ∃ s : Fin k → Fin n, indexHist s = α := by
  classical
  let e : Fin k ≃ Σ i : Fin n, Fin (α i) :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma] using hα)).symm
  refine ⟨fun j ↦ (e j).1, funext fun i ↦ ?_⟩
  let e₂ : {p : Σ i' : Fin n, Fin (α i') // p.1 = i} ≃ Fin (α i) :=
    ⟨fun ⟨⟨_, m⟩, hj⟩ ↦ hj ▸ m, fun m ↦ ⟨⟨i, m⟩, rfl⟩,
     fun ⟨⟨_, _⟩, hj⟩ ↦ by cases hj; rfl, fun _ ↦ rfl⟩
  rw [indexHist, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeEquiv e fun _ ↦ Iff.rfl).trans e₂), Fintype.card_fin]

private lemma powerSeries_term_eq_sum_multiIndex {f : (Fin n → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 r) (k : ℕ) (x : Fin n → ℝ) :
    p k (fun _ ↦ x) =
      ∑ α ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1))).filter
          (fun α ↦ ∑ i, α i = k),
        (multiPartialDeriv α f 0 / (∏ i, ((α i).factorial : ℝ))) * coordMonomial α x ∧
    ∑ α ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1))).filter
        (fun α ↦ ∑ i, α i = k),
      |multiPartialDeriv α f 0 / (∏ i, ((α i).factorial : ℝ))| ≤ (n : ℝ) ^ k * ‖p k‖ := by
  classical
  let A :=
    (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1))).filter (fun α ↦ ∑ i, α i = k)
  have hmemA : ∀ s : Fin k → Fin n, indexHist s ∈ A := fun s ↦ Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := indexHist s) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq (sum_indexHist s))), sum_indexHist s⟩
  have hcoeff : ∀ α ∈ A,
      ∑ s ∈ Finset.univ.filter (fun s : Fin k → Fin n ↦ indexHist s = α),
        p k (fun j ↦ Pi.single (s j) 1) =
      multiPartialDeriv α f 0 / (∏ i, ((α i).factorial : ℝ)) := fun α hα ↦ by
    rcases exists_tuple_of_sum_eq α (Finset.mem_filter.mp hα).2 with ⟨s₀, hs₀⟩
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        (s₀ ∘ σ) ∈ Finset.univ.filter (fun s : Fin k → Fin n ↦ indexHist s = α) := fun σ _ ↦ by
      rw [Finset.mem_filter, ← hs₀]; refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
      simp only [indexHist, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
    have hfiber : ∑ σ : Equiv.Perm (Fin k), p k (fun j ↦ Pi.single (s₀ (σ j)) 1) =
        (∏ i, ((α i).factorial : ℝ)) *
          ∑ s ∈ Finset.univ.filter (fun s : Fin k → Fin n ↦ indexHist s = α),
            p k (fun j ↦ Pi.single (s j) 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcongr :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ s₀ ∘ σ = s),
            p k (fun j ↦ Pi.single (s₀ (σ j)) 1) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ s₀ ∘ σ = s),
            p k (fun j ↦ Pi.single (s j) 1) :=
        Finset.sum_congr rfl fun σ hσ ↦ congrArg (p k) (funext fun j ↦
          congrArg (fun a ↦ Pi.single a (1 : ℝ)) (congrFun (Finset.mem_filter.mp hσ).2 j))
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        card_perm_comp_eq s₀ s ((Finset.mem_filter.mp hs).2.trans hs₀.symm), hs₀, Nat.cast_prod]
    rw [← hs₀, ← iteratedFDeriv_single_eq_multiPartialDeriv hp.analyticAt s₀,
      hp.iteratedFDeriv_eq_sum_of_completeSpace (fun j ↦ Pi.single (s₀ j) 1), hs₀, hfiber]
    exact (mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
  refine ⟨?_, ?_⟩
  · conv_lhs =>
      rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
    rw [ContinuousMultilinearMap.map_sum]
    simp_rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm (∏ _, _),
      prod_eq_coordMonomial_indexHist]
    rw [← Finset.sum_fiberwise_of_maps_to (fun s _ ↦ hmemA s)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2],
      ← Finset.sum_mul, hcoeff α hα]
  · refine (Finset.sum_le_sum fun α hα ↦ hcoeff α hα ▸ Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_fiberwise_of_maps_to (fun s _ ↦ hmemA s)]
    refine (Finset.sum_le_sum fun s _ ↦ by
      simpa [Pi.norm_single, Real.norm_eq_abs] using
        (p k).le_opNorm (fun j ↦ Pi.single (s j) (1 : ℝ))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

private lemma exists_weighted_remainder_bound {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (m : ℕ) {g : (Fin n → ℝ) → ℝ} (hg : AnalyticAt ℝ g 0)
    (hvan : ∀ α : Fin n → ℕ, weightedDegree w α < m → multiPartialDeriv α g 0 = 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ x ∈ weightedCube w ρ, |g x| ≤ C * weightedPseudoNorm w x ^ m := by
  classical
  rcases hg with ⟨p, r, hp⟩
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos with ⟨R, h0R, hRr⟩
  have hRreal : (0 : ℝ) < R := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp h0R)
  let ρ : ℝ := min 1 ((R : ℝ) / (2 * ((n : ℝ) + 1)))
  have hρpos : 0 < ρ := lt_min one_pos (div_pos hRreal (by positivity))
  have hρltR : ρ < R := lt_of_le_of_lt (min_le_right _ _)
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  have hnρltR : (n : ℝ) * ρ < R :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n))
      (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)
  let r' : ℝ≥0 := ⟨(n : ℝ) * ρ, mul_nonneg (Nat.cast_nonneg n) hρpos.le⟩
  have hr'lt : (r' : ℝ≥0∞) < p.radius :=
    lt_of_lt_of_le (lt_trans (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hnρltR)) hRr) hp.r_le
  have hsum : Summable (fun k : ℕ ↦ ‖p k‖ * ((n : ℝ) * ρ) ^ k) := p.summable_norm_mul_pow hr'lt
  let S : ℝ := ∑' k : ℕ, ‖p k‖ * ((n : ℝ) * ρ) ^ k
  have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) hρpos.le) k)
  refine ⟨ρ, hρpos, S / ρ ^ m + 1, by positivity, fun x hx ↦ ?_⟩
  have hxball : x ∈ Metric.eball (0 : Fin n → ℝ) r := by
    have hnorm : ‖x‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρpos.le).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; exact (abs_le_weightedPseudoNorm_pow hw x i).trans
        ((pow_le_pow_left₀ (weightedPseudoNorm_nonneg w x) hx (w i)).trans
          ((pow_le_pow_of_le_one hρpos.le (min_le_left _ _) (hw i)).trans_eq (pow_one ρ)))
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact lt_trans (((ENNReal.ofReal_lt_ofReal_iff hRreal).mpr
      (lt_of_le_of_lt hnorm hρltR)).trans_eq ENNReal.ofReal_coe_nnreal) hRr
  have hbound : ∀ k : ℕ,
      |p k (fun _ ↦ x)| ≤ (‖p k‖ * ((n : ℝ) * ρ) ^ k / ρ ^ m) * weightedPseudoNorm w x ^ m := by
    intro k; obtain ⟨hpk, hnormk⟩ := powerSeries_term_eq_sum_multiIndex hp k x; rw [hpk]
    let A :=
      (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1))).filter (fun α ↦ ∑ i, α i = k)
    have ht : ∀ α ∈ A,
        |(multiPartialDeriv α g 0 / (∏ i, ((α i).factorial : ℝ))) * coordMonomial α x| ≤
          |multiPartialDeriv α g 0 / (∏ i, ((α i).factorial : ℝ))| *
            ((ρ ^ k / ρ ^ m) * weightedPseudoNorm w x ^ m) := fun α hα ↦ by
      by_cases hlt : weightedDegree w α < m
      · simp [hvan α hlt]
      · push Not at hlt; rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hρs : ρ ^ (weightedDegree w α - m) ≤ ρ ^ k / ρ ^ m := by
          rw [le_div_iff₀ (pow_pos hρpos m), ← pow_add, Nat.sub_add_cancel hlt]
          exact pow_le_pow_of_le_one hρpos.le (min_le_left _ _)
            ((Finset.mem_filter.mp hα).2 ▸ sum_le_weightedDegree hw α)
        calc |coordMonomial α x|
            ≤ weightedPseudoNorm w x ^ (weightedDegree w α - m) * weightedPseudoNorm w x ^ m := by
              simpa only [← pow_add, Nat.sub_add_cancel hlt] using
                abs_coordMonomial_le_weightedPseudoNorm_pow hw α x
          _ ≤ (ρ ^ k / ρ ^ m) * weightedPseudoNorm w x ^ m :=
              mul_le_mul_of_nonneg_right
                ((pow_le_pow_left₀ (weightedPseudoNorm_nonneg w x) hx _).trans hρs)
                (pow_nonneg (weightedPseudoNorm_nonneg w x) m)
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ht)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hnormk (mul_nonneg
      (div_nonneg (pow_nonneg hρpos.le k) (pow_nonneg hρpos.le m))
      (pow_nonneg (weightedPseudoNorm_nonneg w x) m))).trans_eq ?_
    rw [mul_pow]; ring
  have hsumB : Summable (fun k : ℕ ↦
      (‖p k‖ * ((n : ℝ) * ρ) ^ k / ρ ^ m) * weightedPseudoNorm w x ^ m) :=
    (hsum.div_const (ρ ^ m)).mul_right _
  have hns : Summable (fun k : ℕ ↦ ‖p k (fun _ ↦ x)‖) :=
    hsumB.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k)
  have hhasSum : HasSum (fun k : ℕ ↦ p k (fun _ ↦ x)) (g x) := by
    simpa only [zero_add] using hp.hasSum hxball
  rw [← hhasSum.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hns).trans
    ((hns.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k) hsumB).trans ?_)
  rw [tsum_mul_right, tsum_div_const]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (weightedPseudoNorm_nonneg w x) m)

/-- **Weighted homogeneous Taylor decomposition and remainder estimates for analytic germs**:
if `a` is real-analytic at `0` with vanishing weighted jet of degree `< d`, then
`p = weightedTaylorPoly w d a` is `δ^w`-homogeneous of degree `d`, `r = a - p` is real-analytic at
`0` with vanishing weighted jet of degree `≤ d`, and `r` and its coordinate partial derivatives
satisfy uniform weighted power bounds on a closed homogeneous cube `weightedCube w ρ`. -/
theorem exists_weightedTaylor_remainder_bounds {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (d : ℕ)
    {a : (Fin n → ℝ) → ℝ} (ha : AnalyticAt ℝ a 0)
    (hvan : ∀ α : Fin n → ℕ, weightedDegree w α < d → multiPartialDeriv α a 0 = 0) :
    let p := weightedTaylorPoly w d a
    let r := fun x ↦ a x - p x
    IsWeightedHomogeneous w d p ∧ AnalyticAt ℝ r 0 ∧
    (∀ α : Fin n → ℕ, weightedDegree w α ≤ d → multiPartialDeriv α r 0 = 0) ∧
    ∃ ρ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ x ∈ weightedCube w ρ,
      |r x| ≤ C₁ * weightedPseudoNorm w x ^ (d + 1) ∧
      ∀ i : Fin n, w i ≤ d + 1 →
        |partialDeriv i r x| ≤ C₂ * weightedPseudoNorm w x ^ (d + 1 - w i) := by
  classical
  dsimp only; set p := weightedTaylorPoly w d a; set r := fun x ↦ a x - p x
  have hp_an : AnalyticAt ℝ p 0 := analyticAt_weightedTaylorPoly w d a 0
  have hr_an : AnalyticAt ℝ r 0 := ha.sub hp_an
  have hr_van : ∀ α : Fin n → ℕ, weightedDegree w α ≤ d → multiPartialDeriv α r 0 = 0 := by
    intro α hα
    rw [multiPartialDeriv_sub_fun ha hp_an α, multiPartialDeriv_weightedTaylorPoly_zero hw d a α]
    split_ifs with heq <;> [ring; rw [hvan α (lt_of_le_of_ne hα heq), sub_zero]]
  refine ⟨isWeightedHomogeneous_weightedTaylorPoly w d a, hr_an, hr_van, ?_⟩
  rcases exists_weighted_remainder_bound hw (d + 1) hr_an
    (fun α hα ↦ hr_van α (Nat.lt_succ_iff.mp hα)) with ⟨ρ₀, hρ₀, C₁, hC₁, hrbound⟩
  have hderiv : ∀ i : Fin n, ∃ ρi > 0, ∃ Ci > 0, w i ≤ d + 1 → ∀ x ∈ weightedCube w ρi,
      |partialDeriv i r x| ≤ Ci * weightedPseudoNorm w x ^ (d + 1 - w i) := fun i ↦ by
    by_cases hwi : w i ≤ d + 1
    · rcases exists_weighted_remainder_bound hw (d + 1 - w i) (analyticAt_partialDeriv hr_an i)
        (fun β hβ ↦ by
          rw [multiPartialDeriv_partialDeriv hr_an β i]
          exact hr_van _ (by rw [weightedDegree_add, weightedDegree_single, one_mul]; omega))
        with ⟨ρi, hρi, Ci, hCi, hbi⟩
      exact ⟨ρi, hρi, Ci, hCi, fun _ ↦ hbi⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h ↦ absurd h hwi⟩
  choose ρi hρi Ci _ hbi using hderiv
  let sρ : Finset ℝ := insert ρ₀ (Finset.univ.image ρi)
  let sC : Finset ℝ := insert 1 (Finset.univ.image Ci)
  have hρ : 0 < sρ.min' (Finset.insert_nonempty _ _) := (Finset.lt_min'_iff sρ _).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hρ₀
    · rcases Finset.mem_image.mp hy' with ⟨i, _, rfl⟩; exact hρi i
  refine ⟨sρ.min' (Finset.insert_nonempty _ _), hρ, C₁, hC₁,
    sC.max' (Finset.insert_nonempty _ _),
    lt_of_lt_of_le one_pos (Finset.le_max' sC 1 (Finset.mem_insert_self _ _)), fun x hx ↦
      ⟨hrbound x (weightedCube_mono (Finset.min'_le sρ ρ₀ (Finset.mem_insert_self _ _)) hx),
        fun i hwi ↦ le_trans (hbi i hwi x (weightedCube_mono (Finset.min'_le sρ (ρi i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) hx))
          (mul_le_mul_of_nonneg_right (Finset.le_max' sC (Ci i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
            (pow_nonneg (weightedPseudoNorm_nonneg w x) _))⟩⟩

/-- Uniqueness of the `δ^w`-homogeneous leading part via anisotropic dilation limits:
if `a = p + r` on a neighborhood of `0` with `p` `δ^w`-homogeneous of degree `d` and
`|r y| ≤ C₁ * weightedPseudoNorm w y ^ (d + 1)` near `0`, then
`p x = lim_{t → 0⁺} t⁻¹ ^ d * a (weightedDilation w t x)` for every `x : Fin n → ℝ`. -/
theorem tendsto_weightedDilation_eq_of_remainder_bound {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {d : ℕ} {a p r : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)} {C₁ : ℝ}
    (hp : IsWeightedHomogeneous w d p) (hs : s ∈ 𝓝 (0 : Fin n → ℝ))
    (hdecomp : ∀ y ∈ s, a y = p y + r y)
    (hbound : ∀ y ∈ s, |r y| ≤ C₁ * weightedPseudoNorm w y ^ (d + 1)) (x : Fin n → ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ ^ d * a (weightedDilation w t x)) (𝓝[>] 0) (𝓝 (p x)) := by
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), weightedDilation w t x ∈ s :=
    ((tendsto_weightedDilation_zero hw x).mono_left nhdsWithin_le_nhds).eventually hs
  have hdiff : Tendsto (fun t : ℝ ↦ t⁻¹ ^ d * a (weightedDilation w t x) - p x) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ C₁ * weightedPseudoNorm w x ^ (d + 1) * t) ?_ ?_
    · filter_upwards [hmem, self_mem_nhdsWithin] with t hts htpos
      have htne : t ≠ 0 := htpos.ne'
      rw [Real.norm_eq_abs, hdecomp _ hts, hp x t htpos,
        show t⁻¹ ^ d * (t ^ d * p x + r (weightedDilation w t x)) - p x =
          t⁻¹ ^ d * r (weightedDilation w t x) by
          rw [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ htne, one_pow, one_mul,
            add_sub_cancel_left],
        abs_mul, abs_pow, abs_of_pos (inv_pos.mpr htpos)]
      calc t⁻¹ ^ d * |r (weightedDilation w t x)|
          ≤ t⁻¹ ^ d * (C₁ * weightedPseudoNorm w (weightedDilation w t x) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left (hbound _ hts) (pow_nonneg (inv_pos.mpr htpos).le d)
        _ = C₁ * weightedPseudoNorm w x ^ (d + 1) * t := by
            rw [weightedPseudoNorm_dilation hw x htpos, mul_pow, pow_succ, inv_pow]
            field_simp [htne]
    · have h0 : Tendsto (fun t : ℝ ↦ C₁ * weightedPseudoNorm w x ^ (d + 1) * t) (𝓝[>] 0)
          (𝓝 (C₁ * weightedPseudoNorm w x ^ (d + 1) * 0)) :=
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul _
      simpa only [mul_zero] using h0
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (p x)

end WeightedTaylor

end Manifold
