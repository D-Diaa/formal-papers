/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.ExpSchwartzTorus
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.GrothendieckCaveat

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-Dimensional Exponentially Decaying Schwartz Spaces on $\mathbb{R}$ and $\mathbb{R}_{>0}$

This module defines the one-dimensional exponentially decaying Schwartz spaces
$\mathcal{S}_E(\mathbb{R})$ (`ExpSchwartzReal`) and $\mathcal{S}_E(\mathbb{R}_{>0})$
(`ExpSchwartzPos`), establishes their canonical Fréchet isomorphism
`expSchwartzPosEquivReal : ExpSchwartzPos ≃L[ℂ] ExpSchwartzReal`, constructs unit-character
twisting automorphisms `mulUnitExpCLE`, and proves non-normability of both spaces.

## Main declarations

- `ExpSchwartzReal`, `ExpSchwartzReal.mk1D`, `ExpSchwartzReal.ofCompactSupport`,
  `ExpSchwartzReal.mulUnitExpCLE`: one-dimensional space $\mathcal{S}_E(\mathbb{R})$ and
  oscillatory twisting automorphisms $f(u) \mapsto e^{i \omega u} f(u)$.
- `ExpSchwartzPos`, `expSchwartzPosEquivReal`: multiplicative space $\mathcal{S}_E(\mathbb{R}_{>0})$
  and its Fréchet continuous linear equivalence with $\mathcal{S}_E(\mathbb{R})$.
- `not_isNormableSpace_expSchwartzReal`, `not_isNormableSpace_expSchwartzPos`: non-normability
  witnesses for Grothendieck's tensor-inductive limit caveat.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function LocallyConvex Set Topology
open scoped ComplexOrder ContDiff NNReal Uniformity

namespace PeriodicSchauder

open ModulatedBruhat

/-! ### One-dimensional space $\mathcal{S}_E(\mathbb{R})$ -/

/-- The exponentially decaying Schwartz space $\mathcal{S}_E(\mathbb{R})$ on the real line. -/
abbrev ExpSchwartzReal : Type := ExpSchwartzTorusReal 0 PUnit

namespace ExpSchwartzReal

/-- Evaluation of `f : ExpSchwartzReal` at `u : ℝ`. -/
def eval (f : ExpSchwartzReal) (u : ℝ) : ℂ := f.toFun Fin.elim0 PUnit.unit u

@[ext]
theorem ext {f g : ExpSchwartzReal} (h : ∀ u : ℝ, f.eval u = g.eval u) : f = g :=
  ExpSchwartzTorusReal.ext fun z q u ↦ by
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    have hq : q = PUnit.unit := Subsingleton.elim _ _
    rw [hz, hq]
    exact h u

@[simp] theorem eval_zero (u : ℝ) : (0 : ExpSchwartzReal).eval u = 0 := rfl

@[simp] theorem eval_add (f g : ExpSchwartzReal) (u : ℝ) :
    (f + g).eval u = f.eval u + g.eval u := rfl

@[simp] theorem eval_sub (f g : ExpSchwartzReal) (u : ℝ) :
    (f - g).eval u = f.eval u - g.eval u := rfl

@[simp] theorem eval_neg (f : ExpSchwartzReal) (u : ℝ) :
    (-f).eval u = -f.eval u := rfl

@[simp] theorem eval_smul (c : ℂ) (f : ExpSchwartzReal) (u : ℝ) :
    (c • f).eval u = c * f.eval u := rfl

/-- Continuous linear equivalence `((Fin 0 → ℝ) × ℝ) ≃L[ℝ] ℝ` given by the second projection. -/
def prodFinZeroCLE : ((Fin 0 → ℝ) × ℝ) ≃L[ℝ] ℝ where
  toFun := Prod.snd
  invFun := fun u ↦ (Fin.elim0, u)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_const.prodMk continuous_id

/-- Construct an element of `ExpSchwartzReal` from a smooth function `g : ℝ → ℂ` with exponential
decay in all derivatives. -/
def mk1D (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (hdecay : ∀ α m : ℕ, ∃ C : ℝ, ∀ u : ℝ,
      Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ m g u‖ ≤ C) : ExpSchwartzReal where
  toFun _ _ u := g u
  periodic' _ _ _ _ := rfl
  smooth' _ := hg.comp contDiff_snd
  decay' α m := by
    obtain ⟨C, hC⟩ := hdecay α m
    let sndCLM : ((Fin 0 → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ℝ
    refine ⟨max C 0 * ‖sndCLM‖ ^ m, fun _ p ↦ ?_⟩
    have hD := sndCLM.norm_iteratedFDeriv_comp_right_le hg p (i := m)
      (WithTop.coe_le_coe.2 le_top)
    calc Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (g ∘ sndCLM) p‖
        ≤ Real.exp ((α : ℝ) * |p.2|) * (‖iteratedFDeriv ℝ m g p.2‖ * ‖sndCLM‖ ^ m) :=
          mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
      _ = (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m g p.2‖) * ‖sndCLM‖ ^ m := by ring
      _ ≤ max C 0 * ‖sndCLM‖ ^ m := by
          gcongr
          exact (hC p.2).trans (le_max_left _ _)

@[simp] theorem mk1D_eval (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (hdecay : ∀ α m : ℕ, ∃ C : ℝ, ∀ u : ℝ,
      Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ m g u‖ ≤ C) (u : ℝ) :
    (mk1D g hg hdecay).eval u = g u := rfl

/-- Construct an element of `ExpSchwartzReal` from any smooth compactly supported `g : ℝ → ℂ`. -/
def ofCompactSupport (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) :
    ExpSchwartzReal := by
  have hR : ∃ R : ℝ, 0 ≤ R ∧ ∀ u : ℝ, R < |u| → g u = 0 := by
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun u hu ↦ ?_⟩
    apply Function.notMem_support.mp
    intro hmem
    have h1 : |u| ≤ R := by
      have := hR (subset_tsupport g hmem)
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using this
    linarith [le_max_left R 0]
  exact ExpSchwartzTorusReal.ofCompactSupportReal (fun _ _ u ↦ g u) (fun _ _ _ _ ↦ rfl)
    (fun _ ↦ hg.comp contDiff_snd) hR.choose (fun _ _ u hu ↦ hR.choose_spec.2 u hu)

@[simp] theorem ofCompactSupport_eval (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (u : ℝ) :
    (ofCompactSupport g hg hsupp).eval u = g u := rfl

theorem contDiff_eval (f : ExpSchwartzReal) : ContDiff ℝ ∞ f.eval :=
  (f.smooth' PUnit.unit).comp prodFinZeroCLE.symm.contDiff

theorem decay_eval (f : ExpSchwartzReal) (α m : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ m f.eval u‖ ≤ C := by
  let incl : ℝ →L[ℝ] ((Fin 0 → ℝ) × ℝ) := prodFinZeroCLE.symm.toContinuousLinearMap
  refine ⟨ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α m f * ‖incl‖ ^ m, fun u ↦ ?_⟩
  have hD := incl.norm_iteratedFDeriv_comp_right_le (f.smooth' PUnit.unit) u (i := m)
    (WithTop.coe_le_coe.2 le_top)
  have hle := ExpSchwartzTorusReal.le_seminorm ℂ α m f PUnit.unit (Fin.elim0, u)
  have hincl : incl u = (Fin.elim0, u) := rfl
  rw [hincl] at hD
  calc Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ m (f.slice PUnit.unit ∘ incl) u‖
      ≤ Real.exp ((α : ℝ) * |u|) *
          (‖iteratedFDeriv ℝ m (f.slice PUnit.unit) (Fin.elim0, u)‖ * ‖incl‖ ^ m) :=
        mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
    _ = (Real.exp ((α : ℝ) * |(Fin.elim0, u).2|) *
          ‖iteratedFDeriv ℝ m (f.slice PUnit.unit) (Fin.elim0, u)‖) * ‖incl‖ ^ m := by ring
    _ ≤ ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α m f * ‖incl‖ ^ m := by gcongr

/-- Iterated derivative bound for the unit-modulus oscillatory exponential
`u ↦ exp (i * freq * u)`. -/
theorem norm_iteratedFDeriv_exp_I_mul_le (freq : ℝ) (j : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ j (fun t : ℝ ↦ Complex.exp ((freq * t : ℝ) * Complex.I)) u‖ ≤
      |freq| ^ j := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hderiv : ∀ n : ℕ,
      iteratedDeriv n (fun t : ℝ ↦ Complex.exp ((freq * t : ℝ) * Complex.I)) =
        fun t : ℝ ↦ ((freq : ℂ) * Complex.I) ^ n *
          Complex.exp ((freq * t : ℝ) * Complex.I) := by
    intro n
    induction n with
    | zero => ext t; simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.exp ((freq * x : ℝ) * Complex.I))
          (Complex.exp ((freq * t : ℝ) * Complex.I) * ((freq : ℂ) * Complex.I)) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ ((freq * x : ℝ) : ℂ) * Complex.I)
            ((freq : ℂ) * Complex.I) t := by
          have hmul : HasDerivAt (fun x : ℝ ↦ freq * x) freq t := by
            simpa using (hasDerivAt_id t).const_mul freq
          have hof := hmul.ofReal_comp
          simpa using hof.mul_const Complex.I
        exact hlin.cexp
      have h2 := h1.const_mul (((freq : ℂ) * Complex.I) ^ n)
      rw [h2.deriv, pow_succ]
      ring
  rw [hderiv j, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pointwise bound for multiplying `f : ExpSchwartzReal` by `u ↦ exp (i * freq * u)`. -/
theorem mulUnitExp_pointwise_bound (freq : ℝ) (f : ExpSchwartzReal) (α m : ℕ)
    {M : ℝ} (hM : ∀ j ≤ m, ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f ≤ M)
    (p : (Fin 0 → ℝ) × ℝ) :
    Real.exp ((α : ℝ) * |p.2|) *
      ‖iteratedFDeriv ℝ m
        (fun x : (Fin 0 → ℝ) × ℝ ↦
          Complex.exp ((freq * x.2 : ℝ) * Complex.I) * f.slice PUnit.unit x) p‖ ≤
      (1 + |freq|) ^ m * M := by
  let sndCLM : ((Fin 0 → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ℝ
  have hsnd_le : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [sndCLM] using norm_snd_le x
  let efun : ℝ → ℂ := fun t ↦ Complex.exp ((freq * t : ℝ) * Complex.I)
  have he_smooth : ContDiff ℝ ∞ efun := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ ((freq * t : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    exact Complex.contDiff_exp.comp h1
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
    (he_smooth.comp sndCLM.contDiff) (f.smooth' PUnit.unit) p (WithTop.coe_le_coe.2 le_top)
  have hbin : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |freq| ^ i) = (1 + |freq|) ^ m := by
    rw [add_comm 1 |freq|, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  calc Real.exp ((α : ℝ) * |p.2|) *
        ‖iteratedFDeriv ℝ m (fun x ↦ efun (sndCLM x) * f.slice PUnit.unit x) p‖
      ≤ Real.exp ((α : ℝ) * |p.2|) *
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (efun ∘ sndCLM) p‖ *
              ‖iteratedFDeriv ℝ (m - i) (f.slice PUnit.unit) p‖ :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (efun ∘ sndCLM) p‖ *
            (Real.exp ((α : ℝ) * |p.2|) *
              ‖iteratedFDeriv ℝ (m - i) (f.slice PUnit.unit) p‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |freq| ^ i * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := sndCLM.norm_iteratedFDeriv_comp_right_le he_smooth p (i := i)
          (WithTop.coe_le_coe.2 le_top)
        have h1' : ‖iteratedFDeriv ℝ i (efun ∘ sndCLM) p‖ ≤ |freq| ^ i := by
          refine h1.trans ?_
          have hp1 : ‖sndCLM‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hsnd_le
          exact (mul_le_mul (norm_iteratedFDeriv_exp_I_mul_le freq i p.2) hp1
            (by positivity) (by positivity)).trans_eq (mul_one _)
        have h2 : Real.exp ((α : ℝ) * |p.2|) *
            ‖iteratedFDeriv ℝ (m - i) (f.slice PUnit.unit) p‖ ≤ M :=
          (ExpSchwartzTorusReal.le_seminorm ℂ α (m - i) f PUnit.unit p).trans
            (hM (m - i) (Nat.sub_le m i))
        have hfac : 0 ≤ (m.choose i : ℝ) * |freq| ^ i := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2
          (by positivity) hfac
    _ = (1 + |freq|) ^ m * M := by
        rw [← Finset.sum_mul, hbin]

/-- Auxiliary function underlying `mulUnitExpCLM`. -/
def mulUnitExpFun (freq : ℝ) (f : ExpSchwartzReal) : ExpSchwartzReal where
  toFun z q u := Complex.exp ((freq * u : ℝ) * Complex.I) * f.toFun z q u
  periodic' z k q u := by rw [f.periodic']
  smooth' q :=
    ((Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)).comp
        contDiff_snd).mul (f.smooth' q)
  decay' α m :=
    ⟨(1 + |freq|) ^ m *
      ∑ j ∈ Finset.range (m + 1), ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f, fun q p ↦ by
      have hq : q = PUnit.unit := Subsingleton.elim _ _
      subst hq
      exact mulUnitExp_pointwise_bound freq f α m (fun j hj ↦
        Finset.single_le_sum (f := fun k ↦ ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α k f)
          (fun k _ ↦ apply_nonneg _ f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) p⟩

/-- Continuous linear multiplication by `u ↦ exp (i * freq * u)` on `ExpSchwartzReal`. -/
def mulUnitExpCLM (freq : ℝ) : ExpSchwartzReal →L[ℂ] ExpSchwartzReal := by
  let lm : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := mulUnitExpFun freq
      map_add' := fun _ _ ↦ ext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ ext fun _ ↦ by
        simp only [mulUnitExpFun, eval, RingHom.id_apply, ExpSchwartzTorusReal.smul_toFun,
          smul_eq_mul]
        ring }
  refine ContinuousLinearMap.mk lm ?_
  refine WithSeminorms.continuous_of_isBounded (ExpSchwartzTorusReal.withSeminorms ℂ)
    (ExpSchwartzTorusReal.withSeminorms ℂ) lm fun ⟨α, m⟩ ↦ ?_
  let s : Finset (ℕ × ℕ) := (Finset.range (m + 1)).image fun j ↦ (α, j)
  let C : ℝ≥0 := ⟨(1 + |freq|) ^ m, by positivity⟩
  refine ⟨s, C, ?_⟩
  refine Seminorm.le_def.2 fun f ↦ ?_
  let M : ℝ := (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) f
  have hM0 : 0 ≤ M := apply_nonneg _ f
  have hM : ∀ j ≤ m, ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f ≤ M := fun j hj ↦ by
    have hj_mem : (α, j) ∈ s :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    exact (Finset.le_sup (f := ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit) hj_mem) f
  refine ExpSchwartzTorusReal.seminorm_le_bound ℂ α m (mulUnitExpFun freq f)
    (mul_nonneg C.2 hM0) fun q p ↦ ?_
  have hq : q = PUnit.unit := Subsingleton.elim _ _
  subst hq
  exact mulUnitExp_pointwise_bound freq f α m hM p

@[simp] theorem mulUnitExpCLM_eval (freq : ℝ) (f : ExpSchwartzReal) (u : ℝ) :
    (mulUnitExpCLM freq f).eval u = Complex.exp ((freq * u : ℝ) * Complex.I) * f.eval u := rfl

/-- Fréchet continuous linear automorphism `f(u) ↦ exp (i * freq * u) * f(u)` on
`ExpSchwartzReal`. -/
def mulUnitExpCLE (freq : ℝ) : ExpSchwartzReal ≃L[ℂ] ExpSchwartzReal :=
  ContinuousLinearEquiv.equivOfInverse (mulUnitExpCLM freq) (mulUnitExpCLM (-freq))
    (fun f ↦ ext fun u ↦ by
      simp only [mulUnitExpCLM_eval, ← mul_assoc, ← Complex.exp_add]
      have h0 : ((-freq * u : ℝ) : ℂ) * Complex.I + ((freq * u : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul])
    (fun f ↦ ext fun u ↦ by
      simp only [mulUnitExpCLM_eval, ← mul_assoc, ← Complex.exp_add]
      have h0 : ((freq * u : ℝ) : ℂ) * Complex.I + ((-freq * u : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul])

@[simp] theorem mulUnitExpCLE_eval (freq : ℝ) (f : ExpSchwartzReal) (u : ℝ) :
    (mulUnitExpCLE freq f).eval u = Complex.exp ((freq * u : ℝ) * Complex.I) * f.eval u := rfl

end ExpSchwartzReal

/-! ### Multiplicative space $\mathcal{S}_E(\mathbb{R}_{>0})$ -/

/-- The exponentially decaying Schwartz space $\mathcal{S}_E(\mathbb{R}_{>0})$ on `ℝ≥0ˣ`,
consisting of functions `f : ℝ≥0ˣ → ℂ` whose logarithmic pullback `u ↦ f (exp u)` lies in
$\mathcal{S}_E(\mathbb{R})$. -/
structure ExpSchwartzPos where
  /-- The underlying function on $\mathbb{R}_{>0}$. -/
  toFun : ℝ≥0ˣ → ℂ
  /-- Smoothness of the logarithmic pullback `u ↦ toFun (exp u)`. -/
  smooth_comp_exp : ContDiff ℝ ∞ (fun u : ℝ ↦ toFun (expNNRealUnits u))
  /-- Exponential decay of all derivatives of `u ↦ toFun (exp u)`. -/
  decay_comp_exp : ∀ α m : ℕ, ∃ C : ℝ, ∀ u : ℝ,
    Real.exp ((α : ℝ) * |u|) *
      ‖iteratedFDeriv ℝ m (fun t : ℝ ↦ toFun (expNNRealUnits t)) u‖ ≤ C

namespace ExpSchwartzPos

@[ext]
theorem ext {f g : ExpSchwartzPos} (h : ∀ t : ℝ≥0ˣ, f.toFun t = g.toFun t) : f = g := by
  cases f; cases g; congr; funext t; exact h t

/-- Pull back `f : ExpSchwartzPos` along `exp : ℝ → ℝ≥0ˣ` to `ExpSchwartzReal`. -/
def toReal (f : ExpSchwartzPos) : ExpSchwartzReal :=
  ExpSchwartzReal.mk1D (fun u ↦ f.toFun (expNNRealUnits u)) f.smooth_comp_exp f.decay_comp_exp

/-- Push forward `g : ExpSchwartzReal` along `log : ℝ≥0ˣ → ℝ` to `ExpSchwartzPos`. -/
def ofReal (g : ExpSchwartzReal) : ExpSchwartzPos where
  toFun t := g.eval (logNNRealUnitsHomeomorph t)
  smooth_comp_exp := by simpa only [logNNRealUnitsHomeomorph_apply, log_nnrealUnitsToReal_exp]
    using g.contDiff_eval
  decay_comp_exp α m := by
    simpa only [logNNRealUnitsHomeomorph_apply, log_nnrealUnitsToReal_exp] using g.decay_eval α m

@[simp] theorem toReal_eval (f : ExpSchwartzPos) (u : ℝ) :
    f.toReal.eval u = f.toFun (expNNRealUnits u) := rfl

@[simp] theorem ofReal_toFun (g : ExpSchwartzReal) (t : ℝ≥0ˣ) :
    (ofReal g).toFun t = g.eval (logNNRealUnitsHomeomorph t) := rfl

@[simp] theorem ofReal_toReal (f : ExpSchwartzPos) : ofReal f.toReal = f :=
  ext fun t ↦ by simp [ofReal_toFun, toReal_eval]

@[simp] theorem toReal_ofReal (g : ExpSchwartzReal) : (ofReal g).toReal = g :=
  ExpSchwartzReal.ext fun u ↦ by simp [toReal_eval, ofReal_toFun]

theorem toReal_injective : Function.Injective toReal :=
  Function.LeftInverse.injective ofReal_toReal

instance instZero : Zero ExpSchwartzPos := ⟨ofReal 0⟩

instance instAdd : Add ExpSchwartzPos := ⟨fun f g ↦ ofReal (f.toReal + g.toReal)⟩

instance instNeg : Neg ExpSchwartzPos := ⟨fun f ↦ ofReal (-f.toReal)⟩

instance instSub : Sub ExpSchwartzPos := ⟨fun f g ↦ ofReal (f.toReal - g.toReal)⟩

instance instNSMul : SMul ℕ ExpSchwartzPos := ⟨fun n f ↦ ofReal (n • f.toReal)⟩

instance instZSMul : SMul ℤ ExpSchwartzPos := ⟨fun n f ↦ ofReal (n • f.toReal)⟩

instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SMul 𝕜 ExpSchwartzPos := ⟨fun c f ↦ ofReal (c • f.toReal)⟩

@[simp] theorem zero_toFun (t : ℝ≥0ˣ) : (0 : ExpSchwartzPos).toFun t = 0 := rfl

@[simp] theorem add_toFun (f g : ExpSchwartzPos) (t : ℝ≥0ˣ) :
    (f + g).toFun t = f.toFun t + g.toFun t := by
  change (ofReal (f.toReal + g.toReal)).toFun t = _
  simp [ofReal_toFun, toReal_eval]

@[simp] theorem neg_toFun (f : ExpSchwartzPos) (t : ℝ≥0ˣ) :
    (-f).toFun t = -f.toFun t := by
  change (ofReal (-f.toReal)).toFun t = _
  simp [ofReal_toFun, toReal_eval]

@[simp] theorem sub_toFun (f g : ExpSchwartzPos) (t : ℝ≥0ˣ) :
    (f - g).toFun t = f.toFun t - g.toFun t := by
  change (ofReal (f.toReal - g.toReal)).toFun t = _
  simp [ofReal_toFun, toReal_eval]

@[simp] theorem smul_toFun (c : ℂ) (f : ExpSchwartzPos) (t : ℝ≥0ˣ) :
    (c • f).toFun t = c * f.toFun t := by
  change (ofReal (c • f.toReal)).toFun t = _
  simp [ofReal_toFun, toReal_eval]

instance instAddCommGroup : AddCommGroup ExpSchwartzPos :=
  toReal_injective.addCommGroup toReal (toReal_ofReal 0)
    (fun f g ↦ toReal_ofReal (f.toReal + g.toReal))
    (fun f ↦ toReal_ofReal (-f.toReal))
    (fun f g ↦ toReal_ofReal (f.toReal - g.toReal))
    (fun f n ↦ toReal_ofReal (n • f.toReal))
    (fun f n ↦ toReal_ofReal (n • f.toReal))

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 ExpSchwartzPos :=
  toReal_injective.module 𝕜
    { toFun := toReal
      map_zero' := toReal_ofReal 0
      map_add' := fun f g ↦ toReal_ofReal (f.toReal + g.toReal) }
    fun c f ↦ toReal_ofReal (c • f.toReal)

instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMul 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] : IsScalarTower 𝕜 𝕜' ExpSchwartzPos where
  smul_assoc a b f := toReal_injective <| by
    change (ofReal ((a • b) • f.toReal)).toReal =
      (ofReal (a • (ofReal (b • f.toReal)).toReal)).toReal
    simp only [toReal_ofReal, smul_assoc]

/-- The linear equivalence `ExpSchwartzPos ≃ₗ[ℂ] ExpSchwartzReal`. -/
def toRealLinearEquiv : ExpSchwartzPos ≃ₗ[ℂ] ExpSchwartzReal where
  toFun := toReal
  invFun := ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal
  map_add' f g := toReal_ofReal (f.toReal + g.toReal)
  map_smul' c f := toReal_ofReal (c • f.toReal)

instance instUniformSpace : UniformSpace ExpSchwartzPos :=
  UniformSpace.comap toReal inferInstance

instance instIsUniformAddGroup : IsUniformAddGroup ExpSchwartzPos :=
  IsUniformAddGroup.comap toRealLinearEquiv.toAddMonoidHom

/-- The linear map `toReal` over any `𝕜`. -/
def toRealLinearMap (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    ExpSchwartzPos →ₗ[𝕜] ExpSchwartzReal where
  toFun := toReal
  map_add' f g := toReal_ofReal (f.toReal + g.toReal)
  map_smul' c f := toReal_ofReal (c • f.toReal)

/-- The transported Fréchet seminorm family on `ExpSchwartzPos`. -/
def seminormFamily (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SeminormFamily 𝕜 ExpSchwartzPos (ℕ × ℕ) :=
  fun am ↦ (ExpSchwartzTorusReal.seminormFamily 𝕜 0 PUnit am).comp (toRealLinearMap 𝕜)

theorem withSeminorms (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    WithSeminorms (seminormFamily 𝕜) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  have hreal := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
    (ExpSchwartzTorusReal.withSeminorms (d := 0) (Q := PUnit) 𝕜)
  have hnhds : 𝓝 (0 : ExpSchwartzPos) = Filter.comap toReal (𝓝 (0 : ExpSchwartzReal)) := by
    have h0 : toReal (0 : ExpSchwartzPos) = 0 := toReal_ofReal 0
    rw [← h0]
    exact nhds_induced toReal 0
  rw [hnhds, hreal, Filter.comap_iInf]
  refine iInf_congr fun am ↦ ?_
  rw [Filter.comap_comap]
  rfl

instance instContinuousSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    ContinuousSMul 𝕜 ExpSchwartzPos :=
  (withSeminorms 𝕜).continuousSMul

instance instLocallyConvexSpace : LocallyConvexSpace ℝ ExpSchwartzPos :=
  (withSeminorms ℝ).toLocallyConvexSpace

instance instT2Space : T2Space ExpSchwartzPos := by
  refine ⟨fun f g hfg ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation (toReal_injective.ne hfg)
  exact ⟨_, _, hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
    hfU, hgV, hdisj.preimage _⟩

instance instFirstCountableTopology : FirstCountableTopology ExpSchwartzPos :=
  (withSeminorms ℝ).firstCountableTopology

instance instCompleteSpace : CompleteSpace ExpSchwartzPos := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have huni : IsUniformInducing toReal := ⟨rfl⟩
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  refine ⟨ofReal g, huni.isInducing.tendsto_nhds_iff.2 ?_⟩
  rw [toReal_ofReal]
  exact hg

/-- `ExpSchwartzPos` is a complex Fréchet space. -/
theorem isFrechetSpace : IsFrechetSpace ℂ ExpSchwartzPos :=
  IsFrechetSpace.of_withSeminorms (withSeminorms ℂ)

instance instWebbedSpace : WebbedSpace ℂ ExpSchwartzPos :=
  isFrechetSpace.webbedSpace

instance instBornologicalSpace : BornologicalSpace ℂ ExpSchwartzPos :=
  let _ : IsFrechetSpace ℂ ExpSchwartzPos := isFrechetSpace
  FirstCountableTopology.instBornologicalSpace

instance instUniformContinuousConstSMul : UniformContinuousConstSMul ℂ ExpSchwartzPos := by
  refine ⟨fun c ↦ ?_⟩
  let f : ExpSchwartzPos →ₗ[ℂ] ExpSchwartzPos := c • LinearMap.id
  have hf_cont : Continuous f := continuous_const_smul c
  exact uniformContinuous_of_continuousAt_zero f.toAddMonoidHom hf_cont.continuousAt

end ExpSchwartzPos

/-- Canonical Fréchet continuous linear equivalence
$\mathcal{S}_E(\mathbb{R}_{>0}) \simeq_L \mathcal{S}_E(\mathbb{R})$ induced by `exp` and `log`. -/
def expSchwartzPosEquivReal : ExpSchwartzPos ≃L[ℂ] ExpSchwartzReal where
  toLinearEquiv := ExpSchwartzPos.toRealLinearEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous (ExpSchwartzPos.toReal ∘ ExpSchwartzPos.ofReal)
    rw [show ExpSchwartzPos.toReal ∘ ExpSchwartzPos.ofReal = id from
      funext ExpSchwartzPos.toReal_ofReal]
    exact continuous_id)

@[simp] theorem expSchwartzPosEquivReal_eval (f : ExpSchwartzPos) (u : ℝ) :
    (expSchwartzPosEquivReal f).eval u = f.toFun (expNNRealUnits u) := rfl

@[simp] theorem expSchwartzPosEquivReal_symm_toFun (g : ExpSchwartzReal) (t : ℝ≥0ˣ) :
    (expSchwartzPosEquivReal.symm g).toFun t = g.eval (logNNRealUnitsHomeomorph t) := rfl

/-! ### Non-normability of $\mathcal{S}_E(\mathbb{R})$ and $\mathcal{S}_E(\mathbb{R}_{>0})$ -/

/-- $\mathcal{S}_E(\mathbb{R})$ is **not** normable (`¬ IsNormableSpace ℂ ExpSchwartzReal`):
shifted smooth bumps at `u = n` have `(A + 1, 0)`-seminorm growing like `e^{(A+1) n}` while all
seminorms with exponential rate `≤ A` grow at most like `e^{A (n + 1)}`. -/
theorem not_isNormableSpace_expSchwartzReal : ¬ IsNormableSpace ℂ ExpSchwartzReal := by
  rintro ⟨q, hq⟩
  have hq_cont : Continuous q := hq.continuous_seminorm ()
  obtain ⟨s, C₁, _, hq_le⟩ := Seminorm.bound_of_continuous
    (ExpSchwartzTorusReal.withSeminorms (d := 0) (Q := PUnit) ℂ) q hq_cont
  let A : ℕ := s.sup Prod.fst
  let p_hi : Seminorm ℂ ExpSchwartzReal := ExpSchwartzTorusReal.seminorm ℂ 0 PUnit (A + 1) 0
  have hp_hi_cont : Continuous p_hi :=
    (ExpSchwartzTorusReal.withSeminorms (d := 0) (Q := PUnit) ℂ).continuous_seminorm (A + 1, 0)
  obtain ⟨t, C₂, _, hp_hi_le⟩ := Seminorm.bound_of_continuous hq p_hi hp_hi_cont
  have hsup_t : (t.sup fun _ : Unit ↦ q) ≤ q := Finset.sup_le fun _ _ ↦ le_rfl
  have hmain : ∀ f : ExpSchwartzReal,
      p_hi f ≤ (C₂ : ℝ) * (C₁ : ℝ) *
        (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) f := fun f ↦ by
    have h1 : p_hi f ≤ (C₂ : ℝ) * (t.sup fun _ : Unit ↦ q) f := hp_hi_le f
    have h2 : (t.sup fun _ : Unit ↦ q) f ≤ q f := hsup_t f
    have h3 : q f ≤ (C₁ : ℝ) * (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) f :=
      hq_le f
    calc p_hi f ≤ (C₂ : ℝ) * q f := h1.trans (mul_le_mul_of_nonneg_left h2 C₂.2)
      _ ≤ (C₂ : ℝ) * ((C₁ : ℝ) * (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) f) :=
          mul_le_mul_of_nonneg_left h3 C₂.2
      _ = (C₂ : ℝ) * (C₁ : ℝ) * (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) f := by
          ring
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let g₀ : ℝ → ℂ := fun u ↦ (b u : ℂ)
  let f₀ : ExpSchwartzReal := ExpSchwartzReal.ofCompactSupport g₀
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
    (b.hasCompactSupport.comp_left Complex.ofReal_zero)
  let M : ℝ := max ((s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) f₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ := (C₂ : ℝ) * (C₁ : ℝ) * M + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ (C₂ : ℝ) * (C₁ : ℝ) * M := mul_nonneg (mul_nonneg C₂.2 C₁.2) hM_pos.le
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log K)
  let fn : ExpSchwartzReal := ExpSchwartzTorusReal.shiftCLM 0 id (-(n : ℝ)) f₀
  have hfn_at_n : fn.eval (n : ℝ) = 1 := by
    change (ExpSchwartzTorusReal.shiftCLM 0 id (-(n : ℝ)) f₀).toFun Fin.elim0 PUnit.unit (n : ℝ) = 1
    rw [ExpSchwartzTorusReal.shiftCLM_toFun,
      Subsingleton.elim ((Fin.elim0 : Fin 0 → ℝ) + 0) Fin.elim0, id, add_neg_cancel]
    change (b 0 : ℂ) = 1
    simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  have hlower : Real.exp (((A + 1 : ℕ) : ℝ) * (n : ℝ)) ≤ p_hi fn := by
    have h1 := ExpSchwartzTorusReal.norm_toFun_le_seminorm fn (A + 1) Fin.elim0 PUnit.unit (n : ℝ)
    change Real.exp (((A + 1 : ℕ) : ℝ) * |(n : ℝ)|) * ‖fn.eval (n : ℝ)‖ ≤ p_hi fn at h1
    rwa [hfn_at_n, norm_one, mul_one, abs_of_nonneg (Nat.cast_nonneg n)] at h1
  have hupper_sup : (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) fn ≤
      Real.exp ((A : ℝ) * (n : ℝ)) * M := by
    rw [Seminorm.finset_sup_apply]
    have hnn : (s.sup fun am ↦ NNReal.mk (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit am fn)
        (apply_nonneg _ _)) ≤
        NNReal.mk (Real.exp ((A : ℝ) * (n : ℝ)) * M) (by positivity) := by
      refine Finset.sup_le fun am ham ↦ ?_
      change ExpSchwartzTorusReal.seminorm ℂ 0 PUnit am.1 am.2 fn ≤
        Real.exp ((A : ℝ) * (n : ℝ)) * M
      have hsh := ExpSchwartzTorusReal.seminorm_shiftCLM_le 0 id (-(n : ℝ)) am.1 am.2 f₀
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hsh
      have hexp_le : Real.exp ((am.1 : ℝ) * (n : ℝ)) ≤ Real.exp ((A : ℝ) * (n : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.le_sup (f := Prod.fst) ham) (Nat.cast_nonneg n))
      have hf0_le : ExpSchwartzTorusReal.seminorm ℂ 0 PUnit am.1 am.2 f₀ ≤ M :=
        ((Finset.le_sup (f := ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit) ham) f₀).trans
          (le_max_left _ _)
      exact hsh.trans (mul_le_mul hexp_le hf0_le (apply_nonneg _ _) (Real.exp_pos _).le)
    exact_mod_cast hnn
  have hcomb := hlower.trans ((hmain fn).trans
    (mul_le_mul_of_nonneg_left hupper_sup (mul_nonneg C₂.2 C₁.2)))
  have hsplit : Real.exp (((A + 1 : ℕ) : ℝ) * (n : ℝ)) =
      Real.exp ((A : ℝ) * (n : ℝ)) * Real.exp (n : ℝ) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hsplit] at hcomb
  have hexp_n : Real.exp (n : ℝ) ≤ (C₂ : ℝ) * (C₁ : ℝ) * M :=
    le_of_mul_le_mul_left (by linarith : Real.exp ((A : ℝ) * (n : ℝ)) * Real.exp (n : ℝ) ≤
      Real.exp ((A : ℝ) * (n : ℝ)) * ((C₂ : ℝ) * (C₁ : ℝ) * M)) (Real.exp_pos _)
  have hK_lt : K < Real.exp (n : ℝ) := by
    rw [← Real.exp_log hK_pos]; exact Real.exp_lt_exp.mpr hn
  linarith

/-- $\mathcal{S}_E(\mathbb{R}_{>0})$ is **not** normable (`¬ IsNormableSpace ℂ ExpSchwartzPos`),
by transport along `expSchwartzPosEquivReal`. -/
theorem not_isNormableSpace_expSchwartzPos : ¬ IsNormableSpace ℂ ExpSchwartzPos := by
  rintro ⟨q, hq⟩
  apply not_isNormableSpace_expSchwartzReal
  let q' : Seminorm ℂ ExpSchwartzReal := q.comp expSchwartzPosEquivReal.symm.toLinearMap
  refine ⟨q', ?_⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hq ⊢
  have h0 : expSchwartzPosEquivReal.symm (0 : ExpSchwartzReal) = 0 := map_zero _
  have hnhds : 𝓝 (0 : ExpSchwartzReal) =
      Filter.comap expSchwartzPosEquivReal.symm (𝓝 (0 : ExpSchwartzPos)) := by
    rw [← h0]
    exact (expSchwartzPosEquivReal.symm.toHomeomorph.isInducing.nhds_eq_comap 0)
  rw [hnhds, hq, Filter.comap_iInf]
  refine iInf_congr fun _ ↦ ?_
  rw [Filter.comap_comap]
  rfl

end PeriodicSchauder
