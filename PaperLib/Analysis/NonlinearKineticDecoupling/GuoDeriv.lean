module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoLinf

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Velocity Multi-Derivatives of $\sqrt{\mathcal{M}}$ and Finite-Rank Schwartz Approximation of $K$

1. Multi-index velocity derivatives `velOnlyMultiDeriv`, polynomial-growth predicate
   `IsPolyGrowth`, and polynomial-times-Gaussian closure for `velOnlyMultiDeriv β (√M)`.
2. Finite-rank Schwartz approximation of the compact self-adjoint operator $\tilde K$ on
   $L^2(\mathbb{R}^d)$, yielding:
   - The decomposition $K = K_m + R_m$ with $K_m$ finite-rank Schwartz and
     $\lVert \nu^{-1/2} R_m h \rVert_{L^2} \le \varepsilon \lVert h \rVert_{L^2_\nu}$;
   - The velocity-derivative cross-term bound
     $\lvert \langle K (\partial_{v_j} g), w \rangle \rvert \le
      (\varepsilon \lVert \partial_{v_j} g \rVert_\nu + C_\varepsilon \lVert g \rVert_\nu)
      \lVert w \rVert_\nu$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap Topology

namespace MeasureTheory

section VelPolyGaussian

variable {d : ℕ}

/-- Velocity-only multi-index partial derivative $\partial_v^\beta g(v)$ on $\mathbb{R}^d$. -/
noncomputable def velOnlyMultiDeriv (β : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  phasePartialDeriv 0 β (fun _ w ↦ g w) 0 v

@[simp]
lemma velOnlyMultiDeriv_def (β : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyMultiDeriv β g v = phasePartialDeriv 0 β (fun _ w ↦ g w) 0 v := rfl

lemma velOnlyMultiDeriv_zero (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    velOnlyMultiDeriv (0 : Fin d → ℕ) g = g := by
  ext v
  simp [velOnlyMultiDeriv_def, phasePartialDeriv_zero_zero]

private lemma isPhaseSmooth_const_torus {k : WithTop ℕ∞}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ k g) :
    IsPhaseSmooth d k (fun (_ : UnitAddTorus (Fin d)) w ↦ g w) :=
  fun _ ↦ hg.comp contDiff_snd

lemma contDiff_velOnlyMultiDeriv {k : ℕ} (β : Fin d → ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (k + ∑ i, β i : ℕ) g) :
    ContDiff ℝ k (velOnlyMultiDeriv β g) := by
  have hsm0 : IsPhaseSmooth d (k + ∑ i, (0 : Fin d → ℕ) i + ∑ i, β i : ℕ)
      (fun (_ : UnitAddTorus (Fin d)) w ↦ g w) :=
    (isPhaseSmooth_const_torus (d := d) hg).of_le (by
      exact_mod_cast (by
        simp : k + ∑ i, (0 : Fin d → ℕ) i + ∑ i, β i ≤ k + ∑ i, β i))
  have hsm := hsm0.phasePartialDeriv_smooth 0 β
  have heq : velOnlyMultiDeriv β g =
      fun w ↦ phasePartialDeriv 0 β (fun _ z ↦ g z) 0 w := rfl
  rw [heq]
  have hcomp := (hsm 0).comp (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d)))
    |>.prodMk contDiff_id)
  simpa only [Function.comp_def, toUnitAddTorus_zero, add_zero, id_def] using hcomp

lemma velOnlyDeriv_velOnlyMultiDeriv (β : Fin d → ℕ) (j : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (∑ i, β i + 2 : ℕ) g) :
    velOnlyDeriv j (velOnlyMultiDeriv β g) = velOnlyMultiDeriv (β + Pi.single j 1) g := by
  have hsm := isPhaseSmooth_const_torus (d := d) hg
  have hcomm := phasePartialDeriv_add_single_right 0 β j (by simpa using hsm)
  ext v
  have hpt := congrFun (congrFun hcomm 0) v
  rw [velOnlyDeriv_def, velOnlyMultiDeriv_def]
  change deriv (fun s : ℝ ↦
      phasePartialDeriv 0 β (fun _ w ↦ g w) 0 (v + s • EuclideanSpace.single j 1)) 0 = _
  rw [← velDeriv_def j _ 0 v, ← hpt]

lemma velOnlyDeriv_comm {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (2 : ℕ) g)
    (i j : Fin d) :
    velOnlyDeriv i (velOnlyDeriv j g) = velOnlyDeriv j (velOnlyDeriv i g) := by
  have hsm := isPhaseSmooth_const_torus (d := d) hg
  have hcomm := velDeriv_comm hsm i j
  ext v
  have hpt := congrFun (congrFun hcomm 0) v
  simpa only [velOnlyDeriv_def, velDeriv_def] using hpt

private lemma contDiff_nat_of_infty {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) : ContDiff ℝ n g :=
  hg.of_le (by simp)

lemma velOnlyMultiDeriv_velOnlyDeriv (β : Fin d → ℕ) (j : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) :
    velOnlyMultiDeriv β (velOnlyDeriv j g) = velOnlyMultiDeriv (β + Pi.single j 1) g := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      velOnlyMultiDeriv α (velOnlyDeriv j g) = velOnlyMultiDeriv (α + Pi.single j 1) g from
    h (∑ i, β i) β rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst hα0
    have h1 := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j
      (contDiff_nat_of_infty hg _)
    rw [velOnlyMultiDeriv_zero, zero_add] at h1
    rw [velOnlyMultiDeriv_zero, zero_add, h1]
  | succ n ih =>
    intro α hα
    have hne : ∑ i, α i ≠ 0 := by omega
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let α' : Fin d → ℕ := fun r ↦ if r = k then α r - 1 else α r
    have hα_eq : α = α' + Pi.single k 1 := by
      ext r
      dsimp only [α', Pi.add_apply]
      by_cases hr : r = k
      · subst hr; simp; omega
      · simp [hr]
    have hsum' : ∑ i, α' i = n := by
      have hs : ∑ i, (α' i + (Pi.single k 1 : Fin d → ℕ) i) = ∑ i, α' i + 1 := by
        rw [Finset.sum_add_distrib]; simp
      have hαs : ∑ i, α i = ∑ i, (α' i + (Pi.single k 1 : Fin d → ℕ) i) :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hα_eq i
      omega
    have hvj_cd : ContDiff ℝ ∞ (velOnlyDeriv j g) := by
      have h1 : velOnlyDeriv j g = velOnlyMultiDeriv (Pi.single j 1) g := by
        have hv := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j
          (contDiff_nat_of_infty hg _)
        simpa [velOnlyMultiDeriv_zero] using hv
      rw [h1]
      exact contDiff_infty.mpr fun m ↦
        contDiff_velOnlyMultiDeriv (Pi.single j 1) (contDiff_nat_of_infty hg _)
    rw [hα_eq, ← velOnlyDeriv_velOnlyMultiDeriv α' k (contDiff_nat_of_infty hvj_cd _),
      ih α' hsum',
      ← velOnlyDeriv_velOnlyMultiDeriv α' j (contDiff_nat_of_infty hg _),
      velOnlyDeriv_comm (contDiff_velOnlyMultiDeriv α' (contDiff_nat_of_infty hg _)) k j,
      velOnlyDeriv_velOnlyMultiDeriv α' k (contDiff_nat_of_infty hg _), ← hα_eq,
      velOnlyDeriv_velOnlyMultiDeriv α j (contDiff_nat_of_infty hg _)]

private lemma differentiableAt_velOnlyLine (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (v : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (v + s • EuclideanSpace.single j 1)) 0 :=
  ((hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable
    one_ne_zero) 0

lemma velOnlyDeriv_add {f g : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    velOnlyDeriv j (fun v ↦ f v + g v) =
      fun v ↦ velOnlyDeriv j f v + velOnlyDeriv j g v := by
  ext v
  simp only [velOnlyDeriv_def]
  exact deriv_add (differentiableAt_velOnlyLine j hf v)
    (differentiableAt_velOnlyLine j hg v)

lemma velOnlyDeriv_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    velOnlyDeriv j (fun v ↦ f v - g v) =
      fun v ↦ velOnlyDeriv j f v - velOnlyDeriv j g v := by
  ext v
  simp only [velOnlyDeriv_def]
  exact deriv_sub (differentiableAt_velOnlyLine j hf v)
    (differentiableAt_velOnlyLine j hg v)

lemma velOnlyDeriv_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) :
    velOnlyDeriv j (fun v ↦ c * f v) = fun v ↦ c * velOnlyDeriv j f v := by
  ext v
  simp only [velOnlyDeriv_def, deriv_const_mul_field]

lemma velOnlyDeriv_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    velOnlyDeriv j (fun v ↦ f v * g v) =
      fun v ↦ velOnlyDeriv j f v * g v + f v * velOnlyDeriv j g v := by
  ext v
  simpa only [velOnlyDeriv_def, zero_smul, add_zero] using
    deriv_fun_mul (differentiableAt_velOnlyLine j hf v)
      (differentiableAt_velOnlyLine j hg v)

lemma velOnlyMultiDeriv_add (β : Fin d → ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∑ i, β i : ℕ) f)
    (hg : ContDiff ℝ (∑ i, β i : ℕ) g) :
    velOnlyMultiDeriv β (fun v ↦ f v + g v) =
      fun v ↦ velOnlyMultiDeriv β f v + velOnlyMultiDeriv β g v := by
  ext v
  have h1 := isPhaseSmooth_const_torus (d := d) hf
  have h2 := isPhaseSmooth_const_torus (d := d) hg
  have hadd := phasePartialDeriv_add 0 β (by simpa using h1) (by simpa using h2)
  exact congrFun (congrFun hadd 0) v

lemma velOnlyMultiDeriv_const_mul (c : ℝ) (β : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velOnlyMultiDeriv β (fun v ↦ c * f v) = fun v ↦ c * velOnlyMultiDeriv β f v := by
  ext v
  exact congrFun (congrFun (phasePartialDeriv_const_mul c 0 β (fun _ w ↦ f w)) 0) v

lemma velOnlyMultiDeriv_sub (β : Fin d → ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∑ i, β i : ℕ) f)
    (hg : ContDiff ℝ (∑ i, β i : ℕ) g) :
    velOnlyMultiDeriv β (fun v ↦ f v - g v) =
      fun v ↦ velOnlyMultiDeriv β f v - velOnlyMultiDeriv β g v := by
  have heq : (fun v ↦ f v - g v) = fun v ↦ f v + (-1 : ℝ) * g v := by ext v; ring
  rw [heq, velOnlyMultiDeriv_add β hf (contDiff_const.mul hg), velOnlyMultiDeriv_const_mul]
  ext v; ring

lemma velOnlyMultiDeriv_mul_coord (β : Fin d → ℕ) (j : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (∑ i, β i : ℕ) g) :
    velOnlyMultiDeriv β (fun v ↦ v j * g v) =
      fun v ↦ (β j : ℝ) * velOnlyMultiDeriv (fun k ↦ if k = j then β k - 1 else β k) g v +
        v j * velOnlyMultiDeriv β g v := by
  ext v
  have hsm := isPhaseSmooth_const_torus (d := d) hg
  have hm := phasePartialDeriv_mul_coord 0 β j (by simpa using hsm)
  exact congrFun (congrFun hm 0) v

lemma velOnlyMultiDeriv_const (c : ℝ) (β : Fin d → ℕ) :
    velOnlyMultiDeriv β (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =
      fun _ ↦ if β = 0 then c else 0 := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      velOnlyMultiDeriv α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =
        fun _ ↦ if α = 0 then c else 0 from h (∑ i, β i) β rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst hα0
    simp [velOnlyMultiDeriv_zero]
  | succ n ih =>
    intro α hα
    have hne : ∑ i, α i ≠ 0 := by omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let α' : Fin d → ℕ := fun k ↦ if k = j then α k - 1 else α k
    have hα_eq : α = α' + Pi.single j 1 := by
      ext k
      dsimp only [α', Pi.add_apply]
      by_cases hk : k = j
      · subst hk; simp; omega
      · simp [hk]
    have hsum' : ∑ i, α' i = n := by
      have hs : ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) = ∑ i, α' i + 1 := by
        rw [Finset.sum_add_distrib]
        simp
      have hαs : ∑ i, α i = ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hα_eq i
      omega
    rw [hα_eq, ← velOnlyDeriv_velOnlyMultiDeriv α' j contDiff_const, ih α' hsum']
    have hne0 : α' + Pi.single j 1 ≠ 0 := fun hz ↦ by
      have := congrFun hz j
      simp at this
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
    ext v
    simp

/-- Smooth velocity function with polynomial growth of degree at most $k$ for all velocity
multi-derivatives. -/
def IsPolyGrowth (d k : ℕ) (P : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ P ∧
    ∀ α : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v, |velOnlyMultiDeriv α P v| ≤ C * (1 + ‖v‖) ^ k

lemma isPolyGrowth_iff (d k : ℕ) (P : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyGrowth d k P ↔
      ContDiff ℝ ∞ P ∧
        ∀ α : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ v, |velOnlyMultiDeriv α P v| ≤ C * (1 + ‖v‖) ^ k :=
  Iff.rfl

lemma IsPolyGrowth.mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsPolyGrowth d k₁ P) :
    IsPolyGrowth d k₂ P := by
  refine ⟨hP.1, fun α ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hP.2 α
  refine ⟨C, hC, fun v ↦ (hbd v).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg v]) hk) hC

lemma isPolyGrowth_const (d : ℕ) (c : ℝ) : IsPolyGrowth d 0 (fun _ ↦ c) := by
  refine ⟨contDiff_const, fun α ↦ ⟨|c|, abs_nonneg c, fun v ↦ ?_⟩⟩
  rw [velOnlyMultiDeriv_const c α, pow_zero, mul_one]
  split_ifs
  · exact le_rfl
  · simp [abs_nonneg c]

lemma IsPolyGrowth.add {d k : ℕ} {P Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : IsPolyGrowth d k P) (hQ : IsPolyGrowth d k Q) :
    IsPolyGrowth d k (fun v ↦ P v + Q v) := by
  refine ⟨hP.1.add hQ.1, fun α ↦ ?_⟩
  obtain ⟨C1, hC1, hb1⟩ := hP.2 α
  obtain ⟨C2, hC2, hb2⟩ := hQ.2 α
  refine ⟨C1 + C2, by positivity, fun v ↦ ?_⟩
  rw [velOnlyMultiDeriv_add α (contDiff_nat_of_infty hP.1 _)
    (contDiff_nat_of_infty hQ.1 _)]
  calc |velOnlyMultiDeriv α P v + velOnlyMultiDeriv α Q v|
      ≤ |velOnlyMultiDeriv α P v| + |velOnlyMultiDeriv α Q v| := abs_add_le _ _
    _ ≤ C1 * (1 + ‖v‖) ^ k + C2 * (1 + ‖v‖) ^ k := add_le_add (hb1 v) (hb2 v)
    _ = (C1 + C2) * (1 + ‖v‖) ^ k := by ring

lemma IsPolyGrowth.const_mul {d k : ℕ} (c : ℝ) {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : IsPolyGrowth d k P) : IsPolyGrowth d k (fun v ↦ c * P v) := by
  refine ⟨contDiff_const.mul hP.1, fun α ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hP.2 α
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun v ↦ ?_⟩
  rw [velOnlyMultiDeriv_const_mul, abs_mul]
  calc |c| * |velOnlyMultiDeriv α P v| ≤ |c| * (C * (1 + ‖v‖) ^ k) :=
        mul_le_mul_of_nonneg_left (hb v) (abs_nonneg c)
    _ = |c| * C * (1 + ‖v‖) ^ k := by ring

lemma IsPolyGrowth.sub {d k : ℕ} {P Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : IsPolyGrowth d k P) (hQ : IsPolyGrowth d k Q) :
    IsPolyGrowth d k (fun v ↦ P v - Q v) := by
  have heq : (fun v ↦ P v - Q v) = fun v ↦ P v + (-1 : ℝ) * Q v := by ext v; ring
  rw [heq]
  exact hP.add (hQ.const_mul (-1))

lemma IsPolyGrowth.velOnlyDeriv {d k : ℕ} (j : Fin d)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsPolyGrowth d k P) :
    IsPolyGrowth d k (MeasureTheory.velOnlyDeriv j P) := by
  have hP' : ContDiff ℝ ∞ (MeasureTheory.velOnlyDeriv j P) := by
    have heq : MeasureTheory.velOnlyDeriv j P = velOnlyMultiDeriv (Pi.single j 1) P := by
      have hv := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j
        (contDiff_nat_of_infty hP.1 _)
      simpa [velOnlyMultiDeriv_zero] using hv
    rw [heq]
    exact contDiff_infty.mpr fun m ↦
      contDiff_velOnlyMultiDeriv (Pi.single j 1) (contDiff_nat_of_infty hP.1 _)
  refine ⟨hP', fun α ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hP.2 (α + Pi.single j 1)
  refine ⟨C, hC, fun v ↦ ?_⟩
  rw [velOnlyMultiDeriv_velOnlyDeriv α j hP.1]
  exact hb v

lemma IsPolyGrowth.mul_coord {d k : ℕ} (j : Fin d) {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : IsPolyGrowth d k P) : IsPolyGrowth d (k + 1) (fun v ↦ v j * P v) := by
  have hcoord : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
    ).contDiff.of_le le_top
  refine ⟨hcoord.mul hP.1, fun α ↦ ?_⟩
  let α' : Fin d → ℕ := fun r ↦ if r = j then α r - 1 else α r
  obtain ⟨C1, hC1, hb1⟩ := hP.2 α'
  obtain ⟨C2, hC2, hb2⟩ := hP.2 α
  refine ⟨(α j : ℝ) * C1 + C2, by positivity, fun v ↦ ?_⟩
  rw [velOnlyMultiDeriv_mul_coord α j (contDiff_nat_of_infty hP.1 _)]
  have hvj : |v j| ≤ 1 + ‖v‖ := (PiLp.norm_apply_le v j).trans (by linarith)
  have h1 : (1 + ‖v‖) ^ k ≤ (1 + ‖v‖) ^ (k + 1) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Nat.le_succ k)
  calc |(α j : ℝ) * velOnlyMultiDeriv α' P v + v j * velOnlyMultiDeriv α P v|
      ≤ (α j : ℝ) * |velOnlyMultiDeriv α' P v| + |v j| * |velOnlyMultiDeriv α P v| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        · rw [abs_mul]
    _ ≤ (α j : ℝ) * (C1 * (1 + ‖v‖) ^ k) + (1 + ‖v‖) * (C2 * (1 + ‖v‖) ^ k) := by
        gcongr
        · exact hb1 v
        · exact hb2 v
    _ ≤ (α j : ℝ) * (C1 * (1 + ‖v‖) ^ (k + 1)) + C2 * (1 + ‖v‖) ^ (k + 1) := by
        have hp : (1 + ‖v‖) * (C2 * (1 + ‖v‖) ^ k) = C2 * (1 + ‖v‖) ^ (k + 1) := by
          rw [pow_succ]; ring
        rw [hp]
        gcongr
    _ = ((α j : ℝ) * C1 + C2) * (1 + ‖v‖) ^ (k + 1) := by ring

lemma velOnlyDeriv_sqrt_standardMaxwellian (j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyDeriv j (fun w ↦ Real.sqrt (standardMaxwellian d w)) v =
      -(1 / 2 : ℝ) * v j * Real.sqrt (standardMaxwellian d v) := by
  have hnorm_line : ∀ s : ℝ,
      ‖v + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
        ‖v‖ ^ 2 + 2 * v j * s + s ^ 2 := by
    intro s
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
      norm_one, mul_one, sq_abs, inner_smul_right]
    have hin : inner ℝ v (EuclideanSpace.single j (1 : ℝ)) = v j := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    rw [hin]
    ring
  have hline_eq : (fun s : ℝ ↦ Real.sqrt (standardMaxwellian d
        (v + s • EuclideanSpace.single j (1 : ℝ)))) =
      fun s ↦ (2 * Real.pi) ^ (-(d : ℝ) / 4) *
        Real.exp (-(‖v‖ ^ 2 + 2 * v j * s + s ^ 2) / 4) := by
    ext s
    rw [sqrt_standardMaxwellian_eq, hnorm_line s]
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -(‖v‖ ^ 2 + 2 * v j * s + s ^ 2) / 4)
      (-(1 / 2 : ℝ) * v j) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ‖v‖ ^ 2 + 2 * v j * s + s ^ 2)
        (0 + 2 * v j * 1 + 2 * (0 : ℝ) ^ 1) 0 :=
      ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul (2 * v j))).add
        (hasDerivAt_pow 2 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ -(‖v‖ ^ 2 + 2 * v j * s + s ^ 2) / 4)
        (-((0 : ℝ) + 2 * v j * 1 + 2 * (0 : ℝ) ^ 1) / 4) 0 := h1.neg.div_const 4
    convert h2 using 1
    ring
  have hd_exp := (hd_arg.exp).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 4))
  rw [velOnlyDeriv_def, hline_eq, hd_exp.deriv, sqrt_standardMaxwellian_eq]
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
  ring

lemma velOnlyDeriv_poly_mul_sqrt_maxwellian (j : Fin d)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ContDiff ℝ 1 P)
    (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyDeriv j (fun w ↦ P w * Real.sqrt (standardMaxwellian d w)) v =
      (velOnlyDeriv j P v - (1 / 2 : ℝ) * v j * P v) *
        Real.sqrt (standardMaxwellian d v) := by
  have hM : ContDiff ℝ 1
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d w)) :=
    (contDiff_sqrt_standardMaxwellian d).of_le (by simp)
  rw [congrFun (velOnlyDeriv_mul j hP hM) v, velOnlyDeriv_sqrt_standardMaxwellian]
  ring

theorem exists_velOnlyMultiDeriv_poly_mul_sqrt_maxwellian (k : ℕ)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsPolyGrowth d k P) (β : Fin d → ℕ) :
    ∃ Q : EuclideanSpace ℝ (Fin d) → ℝ, IsPolyGrowth d (k + ∑ i, β i) Q ∧
      velOnlyMultiDeriv β (fun w ↦ P w * Real.sqrt (standardMaxwellian d w)) =
        fun w ↦ Q w * Real.sqrt (standardMaxwellian d w) := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      ∃ Q : EuclideanSpace ℝ (Fin d) → ℝ, IsPolyGrowth d (k + n) Q ∧
        velOnlyMultiDeriv α (fun w ↦ P w * Real.sqrt (standardMaxwellian d w)) =
          fun w ↦ Q w * Real.sqrt (standardMaxwellian d w) from
    h (∑ i, β i) β rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst hα0
    exact ⟨P, hP, velOnlyMultiDeriv_zero _⟩
  | succ n ih =>
    intro α hα
    have hne : ∑ i, α i ≠ 0 := by omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let α' : Fin d → ℕ := fun r ↦ if r = j then α r - 1 else α r
    have hα_eq : α = α' + Pi.single j 1 := by
      ext r
      dsimp only [α', Pi.add_apply]
      by_cases hr : r = j
      · subst hr; simp; omega
      · simp [hr]
    have hsum' : ∑ i, α' i = n := by
      have hs : ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) = ∑ i, α' i + 1 := by
        rw [Finset.sum_add_distrib]; simp
      have hαs : ∑ i, α i = ∑ i, (α' i + (Pi.single j 1 : Fin d → ℕ) i) :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hα_eq i
      omega
    obtain ⟨Q', hQ', hQ'_eq⟩ := ih α' hsum'
    let Q : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun w ↦ velOnlyDeriv j Q' w - (1 / 2 : ℝ) * w j * Q' w
    have hQ_poly : IsPolyGrowth d (k + (n + 1)) Q := by
      have h1 : IsPolyGrowth d (k + n + 1) (velOnlyDeriv j Q') :=
        (hQ'.velOnlyDeriv j).mono (Nat.le_succ _)
      have h2 : IsPolyGrowth d (k + n + 1) (fun w ↦ (1 / 2 : ℝ) * (w j * Q' w)) :=
        (hQ'.mul_coord j).const_mul (1 / 2 : ℝ)
      simpa only [Q, mul_assoc, Nat.add_assoc] using h1.sub h2
    have hPM_cd : ContDiff ℝ (∑ i, α' i + 2 : ℕ)
        (fun w ↦ P w * Real.sqrt (standardMaxwellian d w)) :=
      contDiff_nat_of_infty (hP.1.mul (contDiff_sqrt_standardMaxwellian d)) _
    refine ⟨Q, hQ_poly, ?_⟩
    rw [hα_eq, ← velOnlyDeriv_velOnlyMultiDeriv α' j hPM_cd, hQ'_eq]
    ext w
    exact velOnlyDeriv_poly_mul_sqrt_maxwellian j (contDiff_nat_of_infty hQ'.1 _) w

theorem exists_velOnlyMultiDeriv_sqrt_maxwellian_bound (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      |velOnlyMultiDeriv β (fun w ↦ Real.sqrt (standardMaxwellian d w)) v| ≤
        C * (1 + ‖v‖) ^ (∑ i, β i) * Real.sqrt (standardMaxwellian d v) := by
  obtain ⟨Q, hQ, hQ_eq⟩ := exists_velOnlyMultiDeriv_poly_mul_sqrt_maxwellian
    0 (isPolyGrowth_const d 1) β
  obtain ⟨C, hC, hbd⟩ := hQ.2 0
  refine ⟨C, hC, fun v ↦ ?_⟩
  have heq : (fun w ↦ Real.sqrt (standardMaxwellian d w)) =
      fun w ↦ (1 : ℝ) * Real.sqrt (standardMaxwellian d w) := by ext w; ring
  rw [heq, hQ_eq]
  dsimp only
  rw [abs_mul, abs_of_nonneg (sqrt_standardMaxwellian_pos v).le]
  have hQ0 := hbd v
  rw [velOnlyMultiDeriv_zero, zero_add] at hQ0
  exact mul_le_mul_of_nonneg_right hQ0 (sqrt_standardMaxwellian_pos v).le

end VelPolyGaussian

section FiniteRankSchwartzApprox

private lemma aux_finrank_term {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) {m : ℕ} {ε : ℝ} (hε : 0 < ε) (b : E) (hb : ‖b‖ = 1)
    (ϕ ψ f : E) (hψ : ‖T b - ψ‖ ≤ min 1 (ε / (4 * ((m : ℝ) + 1))))
    (hϕ : ‖b - ϕ‖ ≤ ε / (4 * ((m : ℝ) + 1) * (‖T‖ + 1))) :
    ‖⟪T b - ψ, f⟫ • b + ⟪ψ, f⟫ • (b - ϕ)‖ ≤
      (ε / (2 * ((m : ℝ) + 1))) * ‖f‖ := by
  have hpsi_bd : ‖ψ‖ ≤ ‖T‖ + 1 := by
    have hsub : ‖ψ - T b‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact hψ.trans (min_le_left _ _)
    have hTbk : ‖T b‖ ≤ ‖T‖ := by
      have h := T.le_opNorm b
      rwa [hb, mul_one] at h
    calc ‖ψ‖ = ‖ψ - T b + T b‖ := by rw [sub_add_cancel]
      _ ≤ ‖ψ - T b‖ + ‖T b‖ := norm_add_le _ _
      _ ≤ 1 + ‖T‖ := add_le_add hsub hTbk
      _ = ‖T‖ + 1 := add_comm _ _
  have hψ_eps : ‖T b - ψ‖ ≤ ε / (4 * ((m : ℝ) + 1)) := hψ.trans (min_le_right _ _)
  have hnorm1 : ‖⟪T b - ψ, f⟫ • b‖ ≤ (ε / (4 * ((m : ℝ) + 1))) * ‖f‖ := by
    rw [norm_smul, hb, mul_one, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hψ_eps (norm_nonneg f))
  have hnorm2 : ‖⟪ψ, f⟫ • (b - ϕ)‖ ≤ (ε / (4 * ((m : ℝ) + 1))) * ‖f‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪ψ, f⟫| * ‖b - ϕ‖
        ≤ (‖ψ‖ * ‖f‖) * (ε / (4 * ((m : ℝ) + 1) * (‖T‖ + 1))) :=
          mul_le_mul (abs_real_inner_le_norm _ _) hϕ (norm_nonneg _) (by positivity)
      _ ≤ ((‖T‖ + 1) * ‖f‖) * (ε / (4 * ((m : ℝ) + 1) * (‖T‖ + 1))) := by gcongr
      _ = (ε / (4 * ((m : ℝ) + 1))) * ‖f‖ := by
          have hT1 : ‖T‖ + 1 ≠ 0 := by positivity
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hT1, hm1]
  calc ‖⟪T b - ψ, f⟫ • b + ⟪ψ, f⟫ • (b - ϕ)‖
      ≤ ‖⟪T b - ψ, f⟫ • b‖ + ‖⟪ψ, f⟫ • (b - ϕ)‖ := norm_add_le _ _
    _ ≤ (ε / (4 * ((m : ℝ) + 1))) * ‖f‖ + (ε / (4 * ((m : ℝ) + 1))) * ‖f‖ :=
        add_le_add hnorm1 hnorm2
    _ = (ε / (2 * ((m : ℝ) + 1))) * ‖f‖ := by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]; ring

private lemma aux_finrank_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) {m : ℕ} {ε : ℝ} (hε : 0 < ε) (b ϕ ψ : Fin m → E)
    (hb : ∀ k, ‖b k‖ = 1)
    (hψ : ∀ k, ‖T (b k) - ψ k‖ ≤ min 1 (ε / (4 * ((m : ℝ) + 1))))
    (hϕ : ∀ k, ‖b k - ϕ k‖ ≤ ε / (4 * ((m : ℝ) + 1) * (‖T‖ + 1))) (f : E) :
    ‖(∑ k : Fin m, ⟪T (b k), f⟫ • b k) - ∑ k : Fin m, ⟪ψ k, f⟫ • ϕ k‖ ≤
      (ε / 2) * ‖f‖ := by
  have hdiff : (∑ k : Fin m, ⟪T (b k), f⟫ • b k) - ∑ k : Fin m, ⟪ψ k, f⟫ • ϕ k =
      ∑ k : Fin m, (⟪T (b k) - ψ k, f⟫ • b k + ⟪ψ k, f⟫ • (b k - ϕ k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_left, smul_sub, sub_smul]; abel
  rw [hdiff]
  calc ‖∑ k : Fin m, (⟪T (b k) - ψ k, f⟫ • b k + ⟪ψ k, f⟫ • (b k - ϕ k))‖
      ≤ ∑ k : Fin m, ‖⟪T (b k) - ψ k, f⟫ • b k + ⟪ψ k, f⟫ • (b k - ϕ k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, (ε / (2 * ((m : ℝ) + 1))) * ‖f‖ :=
        Finset.sum_le_sum fun k _ ↦
          aux_finrank_term T hε (b k) (hb k) (ϕ k) (ψ k) f (hψ k) (hϕ k)
    _ = (m : ℝ) / ((m : ℝ) + 1) * ((ε / 2) * ‖f‖) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]
    _ ≤ 1 * ((ε / 2) * ‖f‖) := by
        gcongr; rw [div_le_one (by positivity)]; linarith
    _ = (ε / 2) * ‖f‖ := one_mul _

private lemma aux_finrank_proj_approx {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {ε : ℝ} (hε : 0 < ε)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ)} [FiniteDimensional ℝ U]
    (hU_approx : ∀ f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ,
      f ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) 1 →
        ∃ y ∈ U, ‖guoLinearKTilde hd hγ₀ hγ₁ hb f - y‖ < ε / 2) :
    ∃ (m : ℕ) (ϕ ψ : Fin m → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)),
      ∀ f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ,
        ‖guoLinearKTilde hd hγ₀ hγ₁ hb f -
          ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume‖ ≤
          ε * ‖f‖ := by
  have hU : ∀ f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ,
      ‖guoLinearKTilde hd hγ₀ hγ₁ hb f -
        U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f)‖ ≤ (ε / 2) * ‖f‖ := by
    intro f
    by_cases hf : f = 0
    · simp [hf]
    · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
      let f₁ := ‖f‖⁻¹ • f
      have hf₁_norm : ‖f₁‖ = 1 := by
        dsimp only [f₁]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le),
          inv_mul_cancel₀ hfn.ne']
      have hf₁_mem : f₁ ∈ Metric.closedBall
          (0 : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hf₁_norm]
      obtain ⟨y, hyU, hy_lt⟩ := hU_approx f₁ hf₁_mem
      have hmin : ‖guoLinearKTilde hd hγ₀ hγ₁ hb f₁ -
            U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f₁)‖ ≤
          ‖guoLinearKTilde hd hγ₀ hγ₁ hb f₁ - y‖ := by
        have hbdd : BddBelow (Set.range fun x : U ↦
            ‖guoLinearKTilde hd hγ₀ hγ₁ hb f₁ -
              (x : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ)‖) :=
          ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
        rw [U.starProjection_minimal (guoLinearKTilde hd hγ₀ hγ₁ hb f₁)]
        exact ciInf_le hbdd ⟨y, hyU⟩
      have h1 : ‖guoLinearKTilde hd hγ₀ hγ₁ hb f₁ -
            U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f₁)‖ ≤ ε / 2 :=
        hmin.trans hy_lt.le
      have heq : guoLinearKTilde hd hγ₀ hγ₁ hb f -
            U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f) =
          ‖f‖ • (guoLinearKTilde hd hγ₀ hγ₁ hb f₁ -
            U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f₁)) := by
        dsimp only [f₁]
        rw [map_smul, map_smul, ← smul_sub, smul_smul,
          mul_inv_cancel₀ hfn.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg hfn.le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hfn.le
  set m := Module.finrank ℝ U
  set b₀ : OrthonormalBasis (Fin m) ℝ U := stdOrthonormalBasis ℝ U
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℝ (2 : ℝ≥0∞) volume
      (E := EuclideanSpace ℝ (Fin d))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hδ1 : 0 < ε / (4 * ((m : ℝ) + 1) *
      (‖guoLinearKTilde hd hγ₀ hγ₁ hb‖ + 1)) := by positivity
  have hδ2 : 0 < min (1 : ℝ) (ε / (4 * ((m : ℝ) + 1))) := by positivity
  have hex_phi : ∀ k : Fin m, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ),
      ‖(b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) - φ.toLp 2 volume‖ <
        ε / (4 * ((m : ℝ) + 1) * (‖guoLinearKTilde hd hγ₀ hγ₁ hb‖ + 1)) := fun k ↦ by
    rcases hdense.mem_nhds
        (Metric.ball_mem_nhds (b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) hδ1) with
      ⟨φ, hφ⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hφ
    exact ⟨φ, hφ⟩
  have hex_psi : ∀ k : Fin m, ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ),
      ‖guoLinearKTilde hd hγ₀ hγ₁ hb
            (b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) -
          ψ.toLp 2 volume‖ <
        min (1 : ℝ) (ε / (4 * ((m : ℝ) + 1))) := fun k ↦ by
    rcases hdense.mem_nhds
        (Metric.ball_mem_nhds
          (guoLinearKTilde hd hγ₀ hγ₁ hb
            (b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ)) hδ2) with ⟨ψ, hψ⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hψ
    exact ⟨ψ, hψ⟩
  choose ϕ hϕ_lt using hex_phi
  choose ψ hψ_lt using hex_psi
  refine ⟨m, ϕ, ψ, fun f ↦ ?_⟩
  have hproj_sum : U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f) =
      ∑ k : Fin m, ⟪guoLinearKTilde hd hγ₀ hγ₁ hb
          (b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ), f⟫ •
        (b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) := by
    have h1 := ContinuousLinearMap.ext_iff.mp (b₀.starProjection_eq_sum_rankOne)
      (guoLinearKTilde hd hγ₀ hγ₁ hb f)
    rw [h1, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [InnerProductSpace.rankOne_apply,
      isSymm_guoLinearKTilde hd hγ₀ hγ₁ hb
        (b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) f]
  have hsum_bd : ‖U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f) -
        ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume‖ ≤
      (ε / 2) * ‖f‖ := by
    rw [hproj_sum]
    exact aux_finrank_sum_le (guoLinearKTilde hd hγ₀ hγ₁ hb) hε
      (fun k ↦ (b₀ k : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ))
      (fun k ↦ (ϕ k).toLp 2 volume) (fun k ↦ (ψ k).toLp 2 volume)
      (fun k ↦ b₀.orthonormal.norm_eq_one k)
      (fun k ↦ (hψ_lt k).le) (fun k ↦ (hϕ_lt k).le) f
  calc ‖guoLinearKTilde hd hγ₀ hγ₁ hb f -
          ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume‖
      = ‖(guoLinearKTilde hd hγ₀ hγ₁ hb f -
            U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f)) +
          (U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f) -
            ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume)‖ := by
        congr 1; abel
    _ ≤ ‖guoLinearKTilde hd hγ₀ hγ₁ hb f -
            U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f)‖ +
          ‖U.starProjection (guoLinearKTilde hd hγ₀ hγ₁ hb f) -
            ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume‖ :=
        norm_add_le _ _
    _ ≤ (ε / 2) * ‖f‖ + (ε / 2) * ‖f‖ := add_le_add (hU f) hsum_bd
    _ = ε * ‖f‖ := by ring

/-- Finite-rank Schwartz approximation of the compact self-adjoint operator
`guoLinearKTilde` on $L^2(\mathbb{R}^d)$. -/
theorem exists_finrank_schwartz_approx_guoLinearKTilde {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ϕ ψ : Fin m → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)),
      ∀ f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ,
        ‖guoLinearKTilde hd hγ₀ hγ₁ hb f -
          ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume‖ ≤
          ε * ‖f‖ := by
  let E2 := EuclideanSpace ℝ (Fin d) →₂[volume] ℝ
  let T := guoLinearKTilde hd hγ₀ hγ₁ hb
  have hK_cpt : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    (isCompactOperator_guoLinearKTilde hd hγ₀ hγ₁ hb
      ).isCompact_closure_image_closedBall 1
  have hK_tb : TotallyBounded (T '' Metric.closedBall 0 1) :=
    hK_cpt.totallyBounded.subset subset_closure
  obtain ⟨S, hS_fin, hS_sub⟩ :=
    Metric.totallyBounded_iff.mp hK_tb (ε / 2) (half_pos hε)
  let U : Submodule ℝ E2 := Submodule.span ℝ S
  have hU_approx : ∀ f : E2, f ∈ Metric.closedBall (0 : E2) 1 →
      ∃ y ∈ U, ‖T f - y‖ < ε / 2 := fun f hf ↦ by
    have hTf : T f ∈ ⋃ y ∈ S, Metric.ball y (ε / 2) := hS_sub ⟨f, hf, rfl⟩
    rcases Set.mem_iUnion₂.mp hTf with ⟨y, hyS, hy_ball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    exact ⟨y, Submodule.subset_span hyS, hy_ball⟩
  exact @aux_finrank_proj_approx d hd γ hγ₀ hγ₁ b hb ε hε U
    (FiniteDimensional.span_of_finite ℝ hS_fin) hU_approx

private lemma velOnlyDeriv_schwartz_contDiff {d : ℕ} (j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ContDiff ℝ ∞ (velOnlyDeriv j φ) := by
  have heq : velOnlyDeriv j φ = velOnlyMultiDeriv (Pi.single j 1) φ := by
    have hv := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j
      (contDiff_nat_of_infty (φ.smooth ⊤) _)
    simpa [velOnlyMultiDeriv_zero] using hv
  rw [heq]
  exact contDiff_infty.mpr fun m ↦
    contDiff_velOnlyMultiDeriv (Pi.single j 1) (contDiff_nat_of_infty (φ.smooth ⊤) _)

private lemma velOnlyDeriv_eq_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyDeriv j f v = fderiv ℝ f v (EuclideanSpace.single j 1) := by
  have hdf := (hf (v + (0 : ℝ) • EuclideanSpace.single j 1)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add v
  have hcomp := (hdf.comp_hasDerivAt 0 hl).deriv
  simp only [zero_smul, add_zero] at hcomp
  exact hcomp

private lemma velOnlyDeriv_schwartz_l2 {d : ℕ} (j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (velOnlyDeriv j φ v) ^ 2) volume := by
  have h1 : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ 1 φ v‖) volume := by
    simpa using φ.integrable_pow_mul_iteratedFDeriv volume 0 1
  obtain ⟨C0, hC0⟩ := φ.decay' 0 1
  have hle_pt : ∀ v : EuclideanSpace ℝ (Fin d),
      |velOnlyDeriv j φ v| ≤ ‖iteratedFDeriv ℝ 1 φ v‖ := fun v ↦ by
    have hfd := velOnlyDeriv_eq_fderiv ((φ.smooth 1).differentiable one_ne_zero) j v
    rw [hfd, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ φ v (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ φ v‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ φ v‖ := by simp [PiLp.norm_single]
      _ = ‖iteratedFDeriv ℝ 1 φ v‖ := by rw [norm_iteratedFDeriv_one]
  have hC0_bd : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ 1 φ v‖ ≤ max C0 0 := fun v ↦ by
    have hv := hC0 v
    simp only [pow_zero, one_mul] at hv
    exact hv.trans (le_max_left _ _)
  have hm : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (velOnlyDeriv j φ v) ^ 2) volume :=
    ((velOnlyDeriv_schwartz_contDiff j φ).continuous.pow 2).aestronglyMeasurable
  refine (h1.const_mul (max C0 0)).mono' hm (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |velOnlyDeriv j φ v| ^ 2 ≤ ‖iteratedFDeriv ℝ 1 φ v‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hle_pt v) 2
    _ = ‖iteratedFDeriv ℝ 1 φ v‖ * ‖iteratedFDeriv ℝ 1 φ v‖ := sq _
    _ ≤ max C0 0 * ‖iteratedFDeriv ℝ 1 φ v‖ :=
        mul_le_mul_of_nonneg_right (hC0_bd v) (norm_nonneg _)

private lemma velOnlyDeriv_sqrt_nu_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ContDiff ℝ 1
      (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (guoCollisionFreq d γ b v)) ∧
    ∃ Cν : ℝ, 0 ≤ Cν ∧ ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      |velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v| ≤
        Cν * Real.sqrt (guoCollisionFreq d γ b v) := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v := fun v ↦
    lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
  have hν_cd : ContDiff ℝ 1 (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le (by simp)
  have hsqrt_cd : ContDiff ℝ 1
      (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (guoCollisionFreq d γ b v)) :=
    hν_cd.sqrt fun v ↦ (hν_pos v).ne'
  obtain ⟨_, C', _, hC', hk_bd⟩ := norm_iteratedFDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb 1
  refine ⟨hsqrt_cd, C' / 2, by positivity, fun j v ↦ ?_⟩
  have hline : HasDerivAt
      (fun s : ℝ ↦ guoCollisionFreq d γ b (v + s • EuclideanSpace.single j 1))
      (velOnlyDeriv j (guoCollisionFreq d γ b) v) 0 :=
    (differentiableAt_velOnlyLine j hν_cd v).hasDerivAt
  have hsq_deriv := hline.sqrt (by simp only [zero_smul, add_zero]; exact (hν_pos v).ne')
  have hvel_eq : velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v =
      velOnlyDeriv j (guoCollisionFreq d γ b) v /
        (2 * Real.sqrt (guoCollisionFreq d γ b v)) := by
    simpa [velOnlyDeriv_def] using hsq_deriv.deriv
  have hd_le : |velOnlyDeriv j (guoCollisionFreq d γ b) v| ≤
      C' * guoCollisionFreq d γ b v := by
    have hfd := velOnlyDeriv_eq_fderiv (hν_cd.differentiable one_ne_zero) j v
    rw [hfd, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (guoCollisionFreq d γ b) v (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ (guoCollisionFreq d γ b) v‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 (guoCollisionFreq d γ b) v‖ := by
          rw [PiLp.norm_single, norm_one, mul_one, norm_iteratedFDeriv_one]
      _ ≤ C' * guoCollisionFreq d γ b v := (hk_bd v).2
  rw [hvel_eq, abs_div,
    abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  have hs_pos : 0 < Real.sqrt (guoCollisionFreq d γ b v) :=
    Real.sqrt_pos.mpr (hν_pos v)
  calc |velOnlyDeriv j (guoCollisionFreq d γ b) v| /
        (2 * Real.sqrt (guoCollisionFreq d γ b v))
      ≤ (C' * guoCollisionFreq d γ b v) /
          (2 * Real.sqrt (guoCollisionFreq d γ b v)) :=
        div_le_div_of_nonneg_right hd_le (by positivity)
    _ = (C' / 2) * Real.sqrt (guoCollisionFreq d γ b v) := by
        have hsq : guoCollisionFreq d γ b v =
            Real.sqrt (guoCollisionFreq d γ b v) *
              Real.sqrt (guoCollisionFreq d γ b v) :=
          (Real.mul_self_sqrt (hν_pos v).le).symm
        calc (C' * guoCollisionFreq d γ b v) /
              (2 * Real.sqrt (guoCollisionFreq d γ b v))
            = (C' * (Real.sqrt (guoCollisionFreq d γ b v) *
                Real.sqrt (guoCollisionFreq d γ b v))) /
                (2 * Real.sqrt (guoCollisionFreq d γ b v)) := by
              rw [← hsq]
          _ = (C' / 2) * Real.sqrt (guoCollisionFreq d γ b v) := by
              field_simp [hs_pos.ne']

private lemma schwartz_nu_velOnlyDeriv_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 1 g → guoNuMem d γ b g → guoNuMem d γ b (velOnlyDeriv j g) →
          |∫ v : EuclideanSpace ℝ (Fin d),
              φ v * Real.sqrt (guoCollisionFreq d γ b v) * velOnlyDeriv j g v| ≤
            C * Real.sqrt (guoNuNormSq d γ b g) := by
  obtain ⟨hsqrt_cd, Cν, hCν, hsqrt_bd⟩ := velOnlyDeriv_sqrt_nu_bound hd hγ₀ hγ₁ hb
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    le_trans (mul_nonneg hν₀.le (Real.rpow_nonneg (by positivity) γ)) (hbd v).1
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := fun v ↦
    lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
  have hsqrt_inf : ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (guoCollisionFreq d γ b v)) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).sqrt fun v ↦ (hν_pos v).ne'
  have hd_sqrt_cont : Continuous
      (velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w))) := by
    have heq : velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) =
        velOnlyMultiDeriv (Pi.single j 1)
          (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) := by
      have hv := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j
        (contDiff_nat_of_infty hsqrt_inf _)
      simpa [velOnlyMultiDeriv_zero] using hv
    rw [heq]
    exact (contDiff_velOnlyMultiDeriv (k := 0) (Pi.single j 1)
      (contDiff_nat_of_infty hsqrt_inf _)).continuous
  have hdφ_cd : ContDiff ℝ ∞ (velOnlyDeriv j φ) := velOnlyDeriv_schwartz_contDiff j φ
  have hφ_sq : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (φ v) ^ 2) volume :=
    (φ.memLp 2 volume).integrable_sq
  have hdφ_sq : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (velOnlyDeriv j φ v) ^ 2) volume :=
    velOnlyDeriv_schwartz_l2 j φ
  let w0 : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ |velOnlyDeriv j φ v| + Cν * |φ v|
  have hw0_sq : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (w0 v) ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun v ↦ (w0 v) ^ 2) volume :=
      ((hdφ_cd.continuous.abs.add (continuous_const.mul φ.continuous.abs)).pow
        2).aestronglyMeasurable
    refine ((hdφ_sq.add (hφ_sq.const_mul (Cν ^ 2))).const_mul 2).mono' hm
      (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [w0, Pi.add_apply]
    nlinarith [sq_nonneg (|velOnlyDeriv j φ v| - Cν * |φ v|),
      sq_abs (velOnlyDeriv j φ v), sq_abs (φ v)]
  let C : ℝ := Real.sqrt (∫ v : EuclideanSpace ℝ (Fin d), (w0 v) ^ 2)
  refine ⟨C, Real.sqrt_nonneg _, fun g hg_cd hg_nu hdg_nu ↦ ?_⟩
  let f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ v ↦ φ v * Real.sqrt (guoCollisionFreq d γ b v) * g v
  let df : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
      φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v) * g v +
    φ v * Real.sqrt (guoCollisionFreq d γ b v) * velOnlyDeriv j g v
  have hf_sm : IsPhaseSmooth d 1 f :=
    isPhaseSmooth_const_torus (((φ.smooth 1).mul hsqrt_cd).mul hg_cd)
  have hprod_mul_int : ∀ (a q : EuclideanSpace ℝ (Fin d) → ℝ),
      AEStronglyMeasurable a volume → Integrable (fun v ↦ (a v) ^ 2) volume →
      guoNuMem d γ b q →
      Integrable (fun v ↦ a v * Real.sqrt (guoCollisionFreq d γ b v) * q v) volume := by
    intro a q ha_meas ha_sq hq
    have hm : AEStronglyMeasurable
        (fun v ↦ a v * Real.sqrt (guoCollisionFreq d γ b v) * q v) volume :=
      (ha_meas.mul hsqrt_cd.continuous.aestronglyMeasurable).mul hq.1
    refine (ha_sq.add hq.2).mono' hm (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    have hsqν : (Real.sqrt (guoCollisionFreq d γ b v) * q v) ^ 2 =
        guoCollisionFreq d γ b v * (q v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hν_nn v)]
    have hab : |a v * Real.sqrt (guoCollisionFreq d γ b v) * q v| =
        |a v| * |Real.sqrt (guoCollisionFreq d γ b v) * q v| := by
      rw [mul_assoc, abs_mul]
    rw [hab]
    nlinarith [sq_nonneg (|a v| - |Real.sqrt (guoCollisionFreq d γ b v) * q v|),
      sq_abs (a v), sq_abs (Real.sqrt (guoCollisionFreq d γ b v) * q v), hsqν]
  have hmid_int : Integrable (fun v ↦
      (velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
        φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v) * g v)
      volume := by
    have h1 := hprod_mul_int (velOnlyDeriv j φ) g
      hdφ_cd.continuous.aestronglyMeasurable hdφ_sq hg_nu
    have h2 : Integrable (fun v ↦
        φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v * g v)
        volume := by
      have hm2 : AEStronglyMeasurable (fun v ↦
          φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v * g v)
          volume :=
        (φ.continuous.aestronglyMeasurable.mul hd_sqrt_cont.aestronglyMeasurable).mul hg_nu.1
      refine ((hφ_sq.const_mul (Cν ^ 2)).add hg_nu.2).mono' hm2 (.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [Pi.add_apply]
      have hbdv := hsqrt_bd j v
      have hsq1 : (Cν * |φ v|) ^ 2 = Cν ^ 2 * (φ v) ^ 2 := by rw [mul_pow, sq_abs]
      have hsq2 : (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) ^ 2 =
          guoCollisionFreq d γ b v * (g v) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hν_nn v), sq_abs]
      have hab : |φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v *
          g v| ≤ (Cν * |φ v|) * (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) := by
        rw [abs_mul, abs_mul]
        calc |φ v| * |velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v| *
              |g v|
            ≤ |φ v| * (Cν * Real.sqrt (guoCollisionFreq d γ b v)) * |g v| := by
              gcongr
          _ = (Cν * |φ v|) * (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) := by ring
      nlinarith [sq_nonneg (Cν * |φ v| - Real.sqrt (guoCollisionFreq d γ b v) * |g v|)]
    refine (h1.add h2).congr (.of_forall fun v ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  have hlast_int : Integrable (fun v ↦
      φ v * Real.sqrt (guoCollisionFreq d γ b v) * velOnlyDeriv j g v) volume :=
    hprod_mul_int φ (velOnlyDeriv j g) φ.continuous.aestronglyMeasurable hφ_sq hdg_nu
  have hf_int : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hv_int := hprod_mul_int φ g φ.continuous.aestronglyMeasurable hφ_sq hg_nu
    exact ((integrable_const (1 : ℝ)).mul_prod hv_int).congr (.of_forall fun p ↦ by
      change 1 * (φ p.2 * Real.sqrt (guoCollisionFreq d γ b p.2) * g p.2) = f p.1 p.2
      simp [f])
  have hdf_v_int : Integrable df volume := hmid_int.add hlast_int
  have hdf_eq : velDeriv j f = fun _ v ↦ df v := by
    ext x v
    have hcd1 : ContDiff ℝ 1 (fun w ↦ φ w * Real.sqrt (guoCollisionFreq d γ b w)) :=
      (φ.smooth 1).mul hsqrt_cd
    have h1 := congrFun (velOnlyDeriv_mul j hcd1 hg_cd) v
    have h2 := congrFun (velOnlyDeriv_mul j (φ.smooth 1) hsqrt_cd) v
    change velOnlyDeriv j (fun w ↦ φ w * Real.sqrt (guoCollisionFreq d γ b w) * g w) v =
      df v
    rw [h1, h2]
  have hdf_int : Integrable (Function.uncurry (velDeriv j f)) (volume.prod volume) := by
    rw [hdf_eq]
    exact ((integrable_const (1 : ℝ)).mul_prod hdf_v_int).congr (.of_forall fun p ↦ by
      dsimp only
      exact one_mul (df p.2))
  have hzero_prod := integral_velDeriv_eq_zero hf_sm j hf_int hdf_int
  rw [hdf_eq] at hzero_prod
  have hzero_v : (∫ v : EuclideanSpace ℝ (Fin d), df v) = 0 := by
    have hprod_eq : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), df p.2) =
        (∫ _ : UnitAddTorus (Fin d), (1 : ℝ)) *
          (∫ v : EuclideanSpace ℝ (Fin d), df v) := by
      have h1 := integral_prod_mul
        (μ := (volume : Measure (UnitAddTorus (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (fun (_ : UnitAddTorus (Fin d)) ↦ (1 : ℝ)) df
      simpa only [one_mul, ← Measure.volume_eq_prod] using h1
    rw [hprod_eq] at hzero_prod
    have hvol_pos : (0 : ℝ) < ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) := by
      simp only [integral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos
        ((Measure.measure_univ_pos (μ := (volume : Measure (UnitAddTorus (Fin d))))).mpr
          (NeZero.ne (volume : Measure (UnitAddTorus (Fin d))))).ne'
        (measure_ne_top volume Set.univ)
    exact (mul_eq_zero.mp hzero_prod).resolve_left hvol_pos.ne'
  have h_ibp : (∫ v : EuclideanSpace ℝ (Fin d),
        φ v * Real.sqrt (guoCollisionFreq d γ b v) * velOnlyDeriv j g v) =
      - ∫ v : EuclideanSpace ℝ (Fin d),
        (velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
          φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v) * g v := by
    have hadd := integral_add hmid_int hlast_int
    have hsum : (fun v ↦
        (velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
          φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v) * g v +
        φ v * Real.sqrt (guoCollisionFreq d γ b v) * velOnlyDeriv j g v) = df := rfl
    rw [hsum, hzero_v] at hadd
    linarith
  rw [h_ibp, abs_neg]
  let lhs_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
      φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v) * g v
  let rhs_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    w0 v * (Real.sqrt (guoCollisionFreq d γ b v) * |g v|)
  have hrhs_int : Integrable rhs_fun volume := by
    have hm_w0 : AEStronglyMeasurable w0 volume :=
      (hdφ_cd.continuous.abs.add
        (continuous_const.mul φ.continuous.abs)).aestronglyMeasurable
    have hm_sg : AEStronglyMeasurable
        (fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * |g v|) volume :=
      hsqrt_cd.continuous.aestronglyMeasurable.mul hg_nu.1.norm
    refine (hw0_sq.add hg_nu.2).mono' (hm_w0.mul hm_sg) (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [rhs_fun, Pi.add_apply]
    have hsq2 : (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) ^ 2 =
        guoCollisionFreq d γ b v * (g v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hν_nn v), sq_abs]
    rw [abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg hCν (abs_nonneg _))) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))]
    nlinarith [sq_nonneg (w0 v - Real.sqrt (guoCollisionFreq d γ b v) * |g v|)]
  have hpt : ∀ v : EuclideanSpace ℝ (Fin d), |lhs_fun v| ≤ rhs_fun v := fun v ↦ by
    dsimp only [lhs_fun, rhs_fun, w0]
    rw [abs_mul]
    have hsum : |velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
        φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v| ≤
        (|velOnlyDeriv j φ v| + Cν * |φ v|) * Real.sqrt (guoCollisionFreq d γ b v) := by
      calc |velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
            φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v|
          ≤ |velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v)| +
              |φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v| :=
            abs_add_le _ _
        _ = |velOnlyDeriv j φ v| * Real.sqrt (guoCollisionFreq d γ b v) +
              |φ v| * |velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ |velOnlyDeriv j φ v| * Real.sqrt (guoCollisionFreq d γ b v) +
              |φ v| * (Cν * Real.sqrt (guoCollisionFreq d γ b v)) := by
            gcongr; exact hsqrt_bd j v
        _ = (|velOnlyDeriv j φ v| + Cν * |φ v|) *
              Real.sqrt (guoCollisionFreq d γ b v) := by ring
    calc |velOnlyDeriv j φ v * Real.sqrt (guoCollisionFreq d γ b v) +
            φ v * velOnlyDeriv j (fun w ↦ Real.sqrt (guoCollisionFreq d γ b w)) v| * |g v|
        ≤ ((|velOnlyDeriv j φ v| + Cν * |φ v|) *
            Real.sqrt (guoCollisionFreq d γ b v)) * |g v| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ = (|velOnlyDeriv j φ v| + Cν * |φ v|) *
            (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) := by ring
  have hsg_sq : Integrable
      (fun v ↦ (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) ^ 2) volume :=
    hg_nu.2.congr (.of_forall fun v ↦ by
      change guoCollisionFreq d γ b v * (g v) ^ 2 =
        (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) ^ 2
      rw [mul_pow, Real.sq_sqrt (hν_nn v), sq_abs])
  have hcs := integral_sq_mul_le hw0_sq hsg_sq hrhs_int
  have hsq_le : (∫ v, rhs_fun v) ^ 2 ≤ C ^ 2 * guoNuNormSq d γ b g := by
    rw [Real.sq_sqrt (integral_nonneg fun v ↦ sq_nonneg _)]
    have hnu_eq : (∫ v : EuclideanSpace ℝ (Fin d),
        (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) ^ 2) = guoNuNormSq d γ b g := by
      rw [guoNuNormSq_def]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      change (Real.sqrt (guoCollisionFreq d γ b v) * |g v|) ^ 2 =
        guoCollisionFreq d γ b v * (g v) ^ 2
      rw [mul_pow, Real.sq_sqrt (hν_nn v), sq_abs]
    rwa [hnu_eq] at hcs
  have h_abs_int : |∫ v : EuclideanSpace ℝ (Fin d), lhs_fun v| ≤ ∫ v, rhs_fun v := by
    calc |∫ v, lhs_fun v| ≤ ∫ v, |lhs_fun v| := abs_integral_le_integral_abs
      _ ≤ ∫ v, rhs_fun v := integral_mono hmid_int.abs hrhs_int hpt
  have hsq_final : |∫ v : EuclideanSpace ℝ (Fin d), lhs_fun v| ^ 2 ≤
      (C * Real.sqrt (guoNuNormSq d γ b g)) ^ 2 := by
    calc |∫ v, lhs_fun v| ^ 2 ≤ (∫ v, rhs_fun v) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h_abs_int 2
      _ ≤ C ^ 2 * guoNuNormSq d γ b g := hsq_le
      _ = (C * Real.sqrt (guoNuNormSq d γ b g)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb g)]
  have hfin := sq_le_sq.mp hsq_final
  rwa [abs_of_nonneg (abs_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hfin

private lemma memLp_sqrtNu_mul {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) :
    MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (guoCollisionFreq d γ b v) * g v) 2
      volume := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    le_trans (mul_nonneg hν₀.le (Real.rpow_nonneg (by positivity) γ)) (hbd v).1
  have hm_nu : Measurable (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
  have hm : AEStronglyMeasurable
      (fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * g v) volume :=
    hm_nu.sqrt.aestronglyMeasurable.mul hg.1
  have hsq : Integrable
      (fun v ↦ (Real.sqrt (guoCollisionFreq d γ b v) * g v) ^ 2) volume := by
    refine hg.2.congr (.of_forall fun v ↦ ?_)
    dsimp only
    rw [mul_pow, Real.sq_sqrt (hν_nn v)]
  exact (memLp_two_iff_integrable_sq hm).mpr hsq

private lemma norm_sqrtNu_mul_toLp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : guoNuMem d γ b g) :
    ‖(memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hg).toLp _‖ = Real.sqrt (guoNuNormSq d γ b g) := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    le_trans (mul_nonneg hν₀.le (Real.rpow_nonneg (by positivity) γ)) (hbd v).1
  let f := (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hg).toLp _
  have hsq : ‖f‖ ^ 2 = guoNuNormSq d γ b g := by
    rw [← integral_sq_coe_l2 f, guoNuNormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hg)] with v hv
    rw [hv, mul_pow, Real.sq_sqrt (hν_nn v)]
  rw [← hsq, Real.sqrt_sq (norm_nonneg f)]

private lemma invSqrtNu_mul_sqrtNu {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v) = 1 := by
  have hsq := invSqrtNu_sq hd hγ₀ hγ₁ hb v
  have hip_pos : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
    rw [← hsq]; exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
  have hnu_pos : 0 < guoCollisionFreq d γ b v := inv_pos.mp hip_pos
  have hprod_pos : 0 < invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v) :=
    mul_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v) (Real.sqrt_pos.mpr hnu_pos)
  have hsq1 : (invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v)) ^ 2 = 1 := by
    rw [mul_pow, hsq, Real.sq_sqrt hnu_pos.le, inv_mul_cancel₀ hnu_pos.ne']
  nlinarith

lemma guoLinearK_congr_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hh₁ : guoNuMem d γ b h₁)
    (hh₂ : guoNuMem d γ b h₂) (hae : h₁ =ᵐ[volume] h₂) :
    guoLinearK d γ b h₁ =ᵐ[volume] guoLinearK d γ b h₂ := by
  let δ : EuclideanSpace ℝ (Fin d) → ℝ := h₁ - h₂
  have hδ_zero : δ =ᵐ[volume] 0 := hae.mono fun v hv ↦ by
    dsimp only [δ, Pi.sub_apply, Pi.zero_apply]; linarith
  have hδ_nu : guoNuMem d γ b δ := hh₁.sub hd hγ₀ hγ₁ hb hh₂
  have hδ_nsq : guoNuNormSq d γ b δ = 0 := by
    rw [guoNuNormSq_def]
    refine integral_eq_zero_of_ae (hδ_zero.mono fun v hv ↦ ?_)
    dsimp only [Pi.zero_apply] at hv ⊢
    rw [hv, sq, mul_zero, mul_zero]
  obtain ⟨_, _, hK_le⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  obtain ⟨_, hintK, hbdK⟩ := hK_le hδ_nu
  have hint0 : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b δ v) ^ 2) = 0 := by
    refine le_antisymm (hbdK.trans_eq (by rw [hδ_nsq, mul_zero])) (integral_nonneg fun v ↦ ?_)
    rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun v ↦ by
    rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)) hintK).mp hint0
  have hKδ : guoLinearK d γ b δ =ᵐ[volume] 0 := hae0.mono fun v hv ↦ by
    dsimp only [Pi.zero_apply] at hv ⊢
    have hip : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
      rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
      exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
    rcases mul_eq_zero.mp hv with h1 | h2
    · exact absurd h1 hip.ne'
    · exact sq_eq_zero_iff.mp h2
  have hsplit : h₁ = h₂ + δ := funext fun v ↦ by
    dsimp only [δ, Pi.add_apply, Pi.sub_apply]; ring
  filter_upwards [guoLinearK_add_ae hd hγ₀ hγ₁ hb hh₂ hδ_nu, hKδ] with v hv1 hv2
  dsimp only [Pi.zero_apply] at hv2
  rw [hsplit, hv1, hv2, add_zero]

private lemma inner_guoLinearKTilde_eq_integral_guoLinearK {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {g w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hw : guoNuMem d γ b w) :
    ⟪guoLinearKTilde hd hγ₀ hγ₁ hb ((memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hg).toLp _),
        (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hw).toLp _⟫ =
      ∫ v : EuclideanSpace ℝ (Fin d), guoLinearK d γ b g v * w v := by
  let f₁ := (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hg).toLp _
  let f₂ := (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hw).toLp _
  let gf : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ invSqrtNu d γ b v * f₁ v
  have hgf_nu : guoNuMem d γ b gf := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f₁).1
  have hf₁_ae := MemLp.coeFn_toLp (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hg)
  have hf₂_ae := MemLp.coeFn_toLp (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hw)
  have hgf_ae : gf =ᵐ[volume] g := by
    filter_upwards [hf₁_ae] with v hv
    dsimp only [gf]
    rw [hv, ← mul_assoc, invSqrtNu_mul_sqrtNu hd hγ₀ hγ₁ hb v, one_mul]
  have hKg := guoLinearK_congr_ae hd hγ₀ hγ₁ hb hgf_nu hg hgf_ae
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [guoLinearKTilde_apply_ae hd hγ₀ hγ₁ hb f₁, hf₂_ae, hKg] with
    v hvK hv₂ hv_eq
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hv₂, hvK]
  change (Real.sqrt (guoCollisionFreq d γ b v) * w v) *
      (invSqrtNu d γ b v * guoLinearK d γ b gf v) = _
  rw [hv_eq]
  calc (Real.sqrt (guoCollisionFreq d γ b v) * w v) *
        (invSqrtNu d γ b v * guoLinearK d γ b g v)
      = (invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v)) *
          (guoLinearK d γ b g v * w v) := by ring
    _ = guoLinearK d γ b g v * w v := by
        rw [invSqrtNu_mul_sqrtNu hd hγ₀ hγ₁ hb v, one_mul]

/-- Velocity-derivative cross-term bound for `guoLinearK`: for every $\varepsilon > 0$ there
exists $C_\varepsilon \ge 0$ such that
$\lvert \int K(\partial_{v_j} g) w \rvert \le (\varepsilon \lVert \partial_{v_j} g \rVert_\nu +
C_\varepsilon \lVert g \rVert_\nu) \lVert w \rVert_\nu$. -/
theorem abs_integral_guoLinearK_velOnlyDeriv_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {ε : ℝ} (hε : 0 < ε) (j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g w : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 1 g → guoNuMem d γ b g → guoNuMem d γ b (velOnlyDeriv j g) →
        guoNuMem d γ b w →
          |∫ v : EuclideanSpace ℝ (Fin d),
              guoLinearK d γ b (velOnlyDeriv j g) v * w v| ≤
            (ε * Real.sqrt (guoNuNormSq d γ b (velOnlyDeriv j g)) +
              C * Real.sqrt (guoNuNormSq d γ b g)) *
              Real.sqrt (guoNuNormSq d γ b w) := by
  obtain ⟨m, ϕ, ψ, happrox⟩ :=
    exists_finrank_schwartz_approx_guoLinearKTilde hd hγ₀ hγ₁ hb hε
  have hsch := fun k : Fin m ↦ schwartz_nu_velOnlyDeriv_bound hd hγ₀ hγ₁ hb (ψ k) j
  choose Ck hCk_nn hCk_bd using hsch
  let C : ℝ := ∑ k : Fin m, Ck k * ‖(ϕ k).toLp 2 volume‖
  refine ⟨C, Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCk_nn k) (norm_nonneg _),
    fun g w hg_cd hg_nu hdg_nu hw_nu ↦ ?_⟩
  let f₁ := (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hdg_nu).toLp _
  let f₂ := (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hw_nu).toLp _
  have hf₁_norm : ‖f₁‖ = Real.sqrt (guoNuNormSq d γ b (velOnlyDeriv j g)) :=
    norm_sqrtNu_mul_toLp hd hγ₀ hγ₁ hb hdg_nu
  have hf₂_norm : ‖f₂‖ = Real.sqrt (guoNuNormSq d γ b w) :=
    norm_sqrtNu_mul_toLp hd hγ₀ hγ₁ hb hw_nu
  have hK_eq : (∫ v : EuclideanSpace ℝ (Fin d),
        guoLinearK d γ b (velOnlyDeriv j g) v * w v) =
      ⟪guoLinearKTilde hd hγ₀ hγ₁ hb f₁, f₂⟫ :=
    (inner_guoLinearKTilde_eq_integral_guoLinearK hd hγ₀ hγ₁ hb hdg_nu hw_nu).symm
  let Km_f₁ : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ :=
    ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f₁⟫ • (ϕ k).toLp 2 volume
  have hsplit : ⟪guoLinearKTilde hd hγ₀ hγ₁ hb f₁, f₂⟫ =
      ⟪guoLinearKTilde hd hγ₀ hγ₁ hb f₁ - Km_f₁, f₂⟫ +
        ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫ := by
    have hsum_in : ⟪Km_f₁, f₂⟫ =
        ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫ := by
      simp only [Km_f₁, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [← hsum_in, ← inner_add_left, sub_add_cancel]
  have hrem_bd : |⟪guoLinearKTilde hd hγ₀ hγ₁ hb f₁ - Km_f₁, f₂⟫| ≤
      ε * Real.sqrt (guoNuNormSq d γ b (velOnlyDeriv j g)) *
        Real.sqrt (guoNuNormSq d γ b w) := by
    calc |⟪guoLinearKTilde hd hγ₀ hγ₁ hb f₁ - Km_f₁, f₂⟫|
        ≤ ‖guoLinearKTilde hd hγ₀ hγ₁ hb f₁ - Km_f₁‖ * ‖f₂‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (ε * ‖f₁‖) * ‖f₂‖ :=
          mul_le_mul_of_nonneg_right (happrox f₁) (norm_nonneg f₂)
      _ = ε * Real.sqrt (guoNuNormSq d γ b (velOnlyDeriv j g)) *
            Real.sqrt (guoNuNormSq d γ b w) := by rw [hf₁_norm, hf₂_norm]
  have hterm_bd : ∀ k : Fin m,
      |⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫| ≤
        (Ck k * ‖(ϕ k).toLp 2 volume‖) * Real.sqrt (guoNuNormSq d γ b g) *
          Real.sqrt (guoNuNormSq d γ b w) := fun k ↦ by
    have hψ_eq : ⟪(ψ k).toLp 2 volume, f₁⟫ =
        ∫ v : EuclideanSpace ℝ (Fin d),
          (ψ k) v * Real.sqrt (guoCollisionFreq d γ b v) * velOnlyDeriv j g v := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(ψ k).coeFn_toLp 2 volume,
        MemLp.coeFn_toLp (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hdg_nu)] with v hψv hf₁v
      change (f₁ : EuclideanSpace ℝ (Fin d) → ℝ) v * ((ψ k).toLp 2 volume :
        EuclideanSpace ℝ (Fin d) → ℝ) v = _
      rw [hψv, hf₁v]
      ring
    have hψ_bd : |⟪(ψ k).toLp 2 volume, f₁⟫| ≤
        Ck k * Real.sqrt (guoNuNormSq d γ b g) := by
      rw [hψ_eq]
      exact hCk_bd k g hg_cd hg_nu hdg_nu
    have hϕ_bd : |⟪(ϕ k).toLp 2 volume, f₂⟫| ≤
        ‖(ϕ k).toLp 2 volume‖ * Real.sqrt (guoNuNormSq d γ b w) := by
      rw [← hf₂_norm]
      exact abs_real_inner_le_norm _ _
    rw [abs_mul]
    calc |⟪(ψ k).toLp 2 volume, f₁⟫| * |⟪(ϕ k).toLp 2 volume, f₂⟫|
        ≤ (Ck k * Real.sqrt (guoNuNormSq d γ b g)) *
            (‖(ϕ k).toLp 2 volume‖ * Real.sqrt (guoNuNormSq d γ b w)) :=
          mul_le_mul hψ_bd hϕ_bd (abs_nonneg _)
            (mul_nonneg (hCk_nn k) (Real.sqrt_nonneg _))
      _ = (Ck k * ‖(ϕ k).toLp 2 volume‖) * Real.sqrt (guoNuNormSq d γ b g) *
            Real.sqrt (guoNuNormSq d γ b w) := by ring
  have hsum_bd :
      |∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫| ≤
      C * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w) := by
    calc |∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫|
        ≤ ∑ k : Fin m, |⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, (Ck k * ‖(ϕ k).toLp 2 volume‖) *
            Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w) :=
          Finset.sum_le_sum fun k _ ↦ hterm_bd k
      _ = C * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w) := by
          dsimp only [C]
          rw [Finset.sum_mul, Finset.sum_mul]
  rw [hK_eq, hsplit]
  calc |⟪guoLinearKTilde hd hγ₀ hγ₁ hb f₁ - Km_f₁, f₂⟫ +
          ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫|
      ≤ |⟪guoLinearKTilde hd hγ₀ hγ₁ hb f₁ - Km_f₁, f₂⟫| +
          |∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f₁⟫ * ⟪(ϕ k).toLp 2 volume, f₂⟫| :=
        abs_add_le _ _
    _ ≤ ε * Real.sqrt (guoNuNormSq d γ b (velOnlyDeriv j g)) *
            Real.sqrt (guoNuNormSq d γ b w) +
          C * Real.sqrt (guoNuNormSq d γ b g) * Real.sqrt (guoNuNormSq d γ b w) :=
        add_le_add hrem_bd hsum_bd
    _ = (ε * Real.sqrt (guoNuNormSq d γ b (velOnlyDeriv j g)) +
          C * Real.sqrt (guoNuNormSq d γ b g)) *
          Real.sqrt (guoNuNormSq d γ b w) := by ring

/-- Finite-rank smooth Schwartz decomposition $K = K_m + R_m$ with
$\lVert \nu^{-1/2} R_m h \rVert_{L^2} \le \varepsilon \lVert h \rVert_{L^2_\nu}$. -/
theorem exists_guoLinearK_finrank_split {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ϕ ψ : Fin m → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)),
      let Km : (EuclideanSpace ℝ (Fin d) → ℝ) →
          (EuclideanSpace ℝ (Fin d) → ℝ) := fun h v ↦
        ∑ k : Fin m,
          (∫ u : EuclideanSpace ℝ (Fin d),
            ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u) *
          (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v)
      ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, guoNuMem d γ b h →
        guoNuMem d γ b (Km h) ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v - Km h v) ^ 2) volume ∧
        (∫ v : EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v - Km h v) ^ 2) ≤
          ε ^ 2 * guoNuNormSq d γ b h := by
  obtain ⟨m, ϕ, ψ, happrox⟩ :=
    exists_finrank_schwartz_approx_guoLinearKTilde hd hγ₀ hγ₁ hb hε
  refine ⟨m, ϕ, ψ, ?_⟩
  intro Km h hh_nu
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v := fun v ↦
    lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
  have hKm_cd : ContDiff ℝ ∞ (Km h) := by
    refine ContDiff.sum fun k _ ↦ ?_
    have hnu_cd : ContDiff ℝ ∞ (fun v ↦ Real.sqrt (guoCollisionFreq d γ b v)) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).sqrt fun v ↦ (hν_pos v).ne'
    exact contDiff_const.mul (hnu_cd.mul ((ϕ k).smooth ⊤))
  have hKm_nu : guoNuMem d γ b (Km h) := by
    refine ⟨hKm_cd.continuous.aestronglyMeasurable, ?_⟩
    obtain ⟨ν₀', Cν', hν₀', hCν'_nn, hbd'⟩ :=
      exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_le : ∀ v, guoCollisionFreq d γ b v ≤ Cν' * (1 + ‖v‖) ^ γ :=
      fun v ↦ (hbd' v).2
    have hCν'_pos : 0 ≤ Cν' := (hν₀'.trans_le hCν'_nn).le
    have hterm_nu : ∀ k : Fin m, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b v * (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2)
        volume := fun k ↦ by
      have h0_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ |(ϕ k) v|) volume := by
        simpa using (ϕ k).integrable_pow_mul_iteratedFDeriv volume 0 0
      have h2_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          ‖v‖ ^ 2 * |(ϕ k) v|) volume := by
        simpa using (ϕ k).integrable_pow_mul_iteratedFDeriv volume 2 0
      have h_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖v‖) ^ 2 * |(ϕ k) v|) volume := by
        refine ((h0_int.add h2_int).const_mul 2).mono' ?_ (.of_forall fun v ↦ ?_)
        · exact (((continuous_const.add continuous_norm).pow 2).mul
            (ϕ k).continuous.abs).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
          dsimp only [Pi.add_apply]
          have h2 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by
            nlinarith [sq_nonneg (‖v‖ - 1)]
          calc (1 + ‖v‖) ^ 2 * |(ϕ k) v| ≤ (2 * (1 + ‖v‖ ^ 2)) * |(ϕ k) v| :=
                mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            _ = 2 * (|(ϕ k) v| + ‖v‖ ^ 2 * |(ϕ k) v|) := by ring
      obtain ⟨C0, hC0⟩ := (ϕ k).decay' 0 0
      have hC0' : ∀ v, |(ϕ k) v| ≤ max C0 0 := fun v ↦ by
        have hv := hC0 v
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hv
        exact hv.trans (le_max_left _ _)
      have hm : AEStronglyMeasurable (fun v ↦
          guoCollisionFreq d γ b v * (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2)
          volume := by
        have hc : Continuous (fun v ↦
            guoCollisionFreq d γ b v *
              (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2) :=
          (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.mul
            (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.sqrt.mul
              (ϕ k).continuous).pow 2)
        exact hc.aestronglyMeasurable
      refine (h_int.const_mul (Cν' ^ 2 * max C0 0)).mono' hm (.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hν_pos v).le (sq_nonneg _))]
      have h1_le : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hγ₁
      have hν2 : guoCollisionFreq d γ b v ^ 2 ≤ (Cν' * (1 + ‖v‖)) ^ 2 := by
        have hle1 : guoCollisionFreq d γ b v ≤ Cν' * (1 + ‖v‖) := by
          calc guoCollisionFreq d γ b v ≤ Cν' * (1 + ‖v‖) ^ γ := hν_le v
            _ ≤ Cν' * (1 + ‖v‖) ^ (1 : ℝ) :=
                mul_le_mul_of_nonneg_left h1_le hCν'_pos
            _ = Cν' * (1 + ‖v‖) := by rw [Real.rpow_one]
        exact pow_le_pow_left₀ (hν_pos v).le hle1 2
      have h1_phi : (ϕ k v) ^ 2 ≤ max C0 0 * |(ϕ k) v| := by
        rw [← sq_abs (ϕ k v), sq]
        exact mul_le_mul_of_nonneg_right (hC0' v) (abs_nonneg _)
      calc guoCollisionFreq d γ b v * (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2
          = guoCollisionFreq d γ b v ^ 2 * (ϕ k v) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hν_pos v).le]; ring
        _ ≤ (Cν' * (1 + ‖v‖)) ^ 2 * (max C0 0 * |(ϕ k) v|) :=
            mul_le_mul hν2 h1_phi (sq_nonneg _) (sq_nonneg _)
        _ = Cν' ^ 2 * max C0 0 * ((1 + ‖v‖) ^ 2 * |(ϕ k) v|) := by ring
    let M0 := ∑ k : Fin m, (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u) ^ 2
    have hsum_int : Integrable (fun v ↦ ∑ k : Fin m,
        guoCollisionFreq d γ b v *
          (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2) volume :=
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_nu k
    have hmeas_km : AEStronglyMeasurable
        (fun v ↦ guoCollisionFreq d γ b v * (Km h v) ^ 2) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.mul
        (hKm_cd.continuous.pow 2)).aestronglyMeasurable
    refine (hsum_int.const_mul M0).mono' hmeas_km (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hν_pos v).le (sq_nonneg _))]
    have hcs_sq : (Km h v) ^ 2 ≤
        M0 * ∑ k : Fin m, (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2 := by
      simpa [Km, M0] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun k ↦ ∫ u : EuclideanSpace ℝ (Fin d),
          ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u)
        (fun k ↦ Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v)
    calc guoCollisionFreq d γ b v * (Km h v) ^ 2
        ≤ guoCollisionFreq d γ b v *
            (M0 * ∑ k : Fin m, (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_sq (hν_pos v).le
      _ = M0 * ∑ k : Fin m,
            guoCollisionFreq d γ b v * (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  let f := (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hh_nu).toLp _
  let Rf : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ :=
    guoLinearKTilde hd hγ₀ hγ₁ hb f -
      ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume
  have hf_norm_sq : ‖f‖ ^ 2 = guoNuNormSq d γ b h := by
    rw [norm_sqrtNu_mul_toLp hd hγ₀ hγ₁ hb hh_nu,
      Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb h)]
  let hf_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ invSqrtNu d γ b v * f v
  have hhf_nu : guoNuMem d γ b hf_fun := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
  have hf_ae : hf_fun =ᵐ[volume] h := by
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hh_nu)] with v hv
    dsimp only [hf_fun]
    rw [hv, ← mul_assoc, invSqrtNu_mul_sqrtNu hd hγ₀ hγ₁ hb v, one_mul]
  have hK_ae := guoLinearK_congr_ae hd hγ₀ hγ₁ hb hhf_nu hh_nu hf_ae
  have hsum_ae : (⇑(∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v * Km h v := by
    have hcoeff : ∀ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ =
        ∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u := fun k ↦ by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(ψ k).coeFn_toLp 2 volume,
        MemLp.coeFn_toLp (memLp_sqrtNu_mul hd hγ₀ hγ₁ hb hh_nu)] with u hψu hfu
      change (f : EuclideanSpace ℝ (Fin d) → ℝ) u *
        ((ψ k).toLp 2 volume : EuclideanSpace ℝ (Fin d) → ℝ) u = _
      rw [hψu, hfu]; ring
    have hind : ∀ (s : Finset (Fin m)),
        (⇑(∑ k ∈ s, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun v ↦ ∑ k ∈ s, ⟪(ψ k).toLp 2 volume, f⟫ * (ϕ k) v := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 volume
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (⟪(ψ a).toLp 2 volume, f⟫ • (ϕ a).toLp 2 volume)
          (∑ k ∈ s, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume),
          Lp.coeFn_smul (⟪(ψ a).toLp 2 volume, f⟫) ((ϕ a).toLp 2 volume),
          (ϕ a).coeFn_toLp 2 volume, ih] with v hadd hsm hϕa hih
        rw [hadd]; dsimp only [Pi.add_apply]; rw [hsm]
        dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hϕa, hih]
    filter_upwards [hind Finset.univ] with v hv
    rw [hv]; dsimp only [Km]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k]
    calc (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u) * (ϕ k) v
        = (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u) *
            ((invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v)) * (ϕ k) v) := by
          rw [invSqrtNu_mul_sqrtNu hd hγ₀ hγ₁ hb v, one_mul]
      _ = invSqrtNu d γ b v * ((∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u) *
            (Real.sqrt (guoCollisionFreq d γ b v) * (ϕ k) v)) := by ring
  have hRf_ae : (fun v ↦ (Rf v) ^ 2) =ᵐ[volume]
      fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v - Km h v) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (guoLinearKTilde hd hγ₀ hγ₁ hb f)
        (∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume),
      guoLinearKTilde_apply_ae hd hγ₀ hγ₁ hb f, hsum_ae, hK_ae] with v hsub hKT hsm hK
    have hdiff : Rf v = invSqrtNu d γ b v * (guoLinearK d γ b h v - Km h v) := by
      change (guoLinearKTilde hd hγ₀ hγ₁ hb f -
        ∑ k : Fin m, ⟪(ψ k).toLp 2 volume, f⟫ • (ϕ k).toLp 2 volume) v = _
      rw [hsub]
      dsimp only [Pi.sub_apply]
      rw [hKT, hsm, show guoLinearK d γ b hf_fun v = guoLinearK d γ b h v from hK]
      ring
    rw [hdiff, mul_pow, invSqrtNu_sq hd hγ₀ hγ₁ hb v]
  have hRf_sq_int : Integrable (fun v ↦ (Rf v) ^ 2) volume := (Lp.memLp Rf).integrable_sq
  have hgoal_int : Integrable (fun v ↦
      (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v - Km h v) ^ 2) volume :=
    hRf_sq_int.congr hRf_ae
  refine ⟨hKm_nu, hgoal_int, ?_⟩
  rw [← integral_congr_ae hRf_ae, integral_sq_coe_l2 Rf]
  calc ‖Rf‖ ^ 2 ≤ (ε * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg Rf) (happrox f) 2
    _ = ε ^ 2 * ‖f‖ ^ 2 := by ring
    _ = ε ^ 2 * guoNuNormSq d γ b h := by rw [hf_norm_sq]

end FiniteRankSchwartzApprox

end MeasureTheory
