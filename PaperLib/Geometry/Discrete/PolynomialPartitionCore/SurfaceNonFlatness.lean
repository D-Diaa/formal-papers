module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceLineMultiplicity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.Polynomial.GaussLemma

/-!
# Smooth-Point Local Divisibility and Non-Flatness of Real Algebraic Surfaces

This module proves local smooth-point divisibility and non-flatness results for irreducible real
surfaces in `ℝ³` under standard Lean axioms:
1. Near any smooth real point with nonvanishing `z`-partial derivative, `{y | eval y P = 0}` is
   locally the `C⁴` graph `x₂ = φ(x₀, x₁)` (`exists_implicitSurfaceGraph_of_pderiv_two_ne_zero`).
2. Study-type smooth-point local divisibility (`dvd_of_eventually_zero_on_zeroLocus`): if an
   irreducible polynomial `P : MvPolynomial (Fin 3) ℝ` has a smooth real zero `x₀` near which
   `Q` vanishes on `{y | eval y P = 0}`, then `P ∣ Q`.
3. Irreducible surfaces of degree `≥ 2` cannot be identically flat in any neighborhood of a smooth
   real point (`not_forall_isFlatPoint_of_two_le_deg`), and not all components of
   `tangentQuadForm P` are divisible by `P` when `pderiv 2 P ≠ 0`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Metric Set
open scoped ContDiff Topology

private lemma totalDegree_pderiv_lt {P : MvPolynomial (Fin 3) ℝ} {i : Fin 3}
    (hi : MvPolynomial.pderiv i P ≠ 0) : (MvPolynomial.pderiv i P).totalDegree < P.totalDegree :=
  lt_of_le_of_lt (MvPolynomial.totalDegree_pderiv_le i P) <| Nat.sub_lt (by_contra fun h0 ↦ hi (by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : P.totalDegree = 0),
      MvPolynomial.pderiv_C])) zero_lt_one

private lemma eq_zero_of_ball_eq_zero {R : MvPolynomial (Fin 2) ℝ} {u₀ : Fin 2 → ℝ} {r : ℝ}
    (hr : 0 < r) (hR : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval u R = 0) : R = 0 := by
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  refine MvPolynomial.funext_set (fun i ↦ Set.Ioo (u₀ i - δ) (u₀ i + δ))
    (fun i ↦ Set.Ioo_infinite (by linarith)) fun u hu ↦ ?_
  refine hR u (Metric.mem_ball.mpr ?_)
  rw [dist_pi_lt_iff hr]
  intro i
  have hi := hu i (Set.mem_univ i)
  dsimp only [δ] at hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hi.1, hi.2]

private lemma mvPoly_contDiff_eval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : σ → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
      have hxi : ContDiff ℝ n (fun x : σ → ℝ ↦ x i) :=
        contDiff_apply ℝ (fun _ : σ ↦ ℝ) i
      have heq : (fun x : σ → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
          fun x ↦ MvPolynomial.eval x p * x i := by
        ext x; simp
      rw [heq]
      exact hp.mul hxi

private lemma isRelPrime_algEquiv {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {f g : A}
    (hfg : _root_.IsRelPrime f g) : _root_.IsRelPrime (e f) (e g) := fun d hdf hdg ↦
  e.apply_symm_apply d ▸ (hfg (e.symm_apply_apply f ▸ map_dvd e.symm.toAlgHom hdf)
    (e.symm_apply_apply g ▸ map_dvd e.symm.toAlgHom hdg)).map e.toAlgHom

private noncomputable def swap02SuccEquiv :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
  (MvPolynomial.renameEquiv ℝ (Equiv.swap 0 2)).trans (MvPolynomial.finSuccEquiv ℝ 2)

private lemma swap02SuccEquiv_X_zero :
    swap02SuccEquiv (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 1) := by
  rw [swap02SuccEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    show Equiv.swap (0 : Fin 3) 2 0 = Fin.succ 1 by decide]
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma swap02SuccEquiv_X_one :
    swap02SuccEquiv (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
  rw [swap02SuccEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    show Equiv.swap (0 : Fin 3) 2 1 = Fin.succ 0 by decide]
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma swap02SuccEquiv_X_two :
    swap02SuccEquiv (MvPolynomial.X 2) = Polynomial.X := by
  rw [swap02SuccEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide]
  exact MvPolynomial.finSuccEquiv_X_zero

private lemma swap02SuccEquiv_C (c : ℝ) :
    swap02SuccEquiv (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private noncomputable def toR3L : ((Fin 2 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1 0, p.1 1, p.2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  cont := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> dsimp <;> fun_prop

private lemma toR3L_apply (p : (Fin 2 → ℝ) × ℝ) : toR3L p = ![p.1 0, p.1 1, p.2] := rfl

private lemma clm_isInvertible_of_apply_one_ne_zero (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ (L 1) * x
      invFun := fun x ↦ (L 1)⁻¹ * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hL, one_mul]
      right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hL, one_mul]
      map_add' := fun x y ↦ mul_add _ _ _
      map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const_mul _
      continuous_invFun := continuous_const_mul _ }
  refine ⟨e, ContinuousLinearMap.ext fun x ↦ ?_⟩
  change L 1 * x = L x
  have hx : L x = L (x • (1 : ℝ)) := by simp
  rw [hx, map_smul, smul_eq_mul, mul_comm]

/-- Near a point `x₀` on `{y | eval y P = 0}` with `eval x₀ (pderiv 2 P) ≠ 0`, the zero locus
of `P` is locally the `C⁴` graph `x₂ = φ(x₀, x₁)` on an open ball around `![x₀ 0, x₀ 1]`. -/
theorem exists_implicitSurfaceGraph_of_pderiv_two_ne_zero {P : MvPolynomial (Fin 3) ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : MvPolynomial.eval x₀ P = 0)
    (hp2 : MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 P) ≠ 0) :
    ∃ (r : ℝ) (_ : 0 < r) (φ : (Fin 2 → ℝ) → ℝ),
      φ ![x₀ 0, x₀ 1] = x₀ 2 ∧
      ContDiffOn ℝ 4 φ (Metric.ball ![x₀ 0, x₀ 1] r) ∧
      (∀ u ∈ Metric.ball ![x₀ 0, x₀ 1] r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0) ∧
      (∀ u ∈ Metric.ball ![x₀ 0, x₀ 1] r,
        MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0) := by
  let F : ((Fin 2 → ℝ) × ℝ) → ℝ := fun p ↦ MvPolynomial.eval (toR3L p) P
  let u₀ : Fin 2 → ℝ := ![x₀ 0, x₀ 1]
  let pt : (Fin 2 → ℝ) × ℝ := (u₀, x₀ 2)
  have hpt_eq : toR3L pt = x₀ := by ext i; fin_cases i <;> rfl
  have hF_cd : ContDiff ℝ 4 F := (mvPoly_contDiff_eval P 4).comp toR3L.contDiff
  have hF_fderiv : fderiv ℝ F pt =
      (∑ j : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv j P) •
        (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp toR3L := by
    have he := ((MvPolynomial.hasFDerivAt_eval P (toR3L pt)).comp pt toR3L.hasFDerivAt).fderiv
    change fderiv ℝ F pt = _ at he
    rwa [hpt_eq] at he
  have hinv : (fderiv ℝ F pt ∘L ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) ℝ).IsInvertible := by
    refine clm_isInvertible_of_apply_one_ne_zero _ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hF_fderiv]
    simpa [toR3L_apply, Fin.sum_univ_three] using hp2
  let φ := (hF_cd.contDiffAt (x := pt)).implicitFunction (by simp) hinv
  have hφ0 : φ u₀ = x₀ 2 := (hF_cd.contDiffAt (x := pt)).implicitFunction_apply_self _ hinv
  have hφ_cd : ContDiffAt ℝ 4 φ u₀ :=
    (hF_cd.contDiffAt (x := pt)).contDiffAt_implicitFunction (by simp) hinv
  have hφ_ev := (hF_cd.contDiffAt (x := pt)).eventually_apply_implicitFunction (by simp) hinv
  have hφ_cd_ev : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 4 φ u := hφ_cd.eventually (by simp)
  have hφ_cont : ContinuousAt φ u₀ := hφ_cd.continuousAt
  have hp2_ev : ∀ᶠ u in 𝓝 u₀,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0 := by
    have hmap : ContinuousAt (fun u : Fin 2 → ℝ ↦ (![u 0, u 1, φ u] : Fin 3 → ℝ)) u₀ :=
      continuousAt_pi.mpr fun j ↦ by
        fin_cases j
        · exact (continuous_apply 0).continuousAt
        · exact (continuous_apply 1).continuousAt
        · exact hφ_cont
    have hc : ContinuousAt (fun u : Fin 2 → ℝ ↦
        MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P)) u₀ :=
      ((mvPoly_contDiff_eval (MvPolynomial.pderiv 2 P) 0).continuous.continuousAt).comp hmap
    refine hc.eventually_ne ?_
    simpa [u₀, hφ0, show (![x₀ 0, x₀ 1, x₀ 2] : Fin 3 → ℝ) = x₀ by ext i; fin_cases i <;> rfl]
      using hp2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hφ_cd_ev.and (hφ_ev.and hp2_ev))
  refine ⟨r, hr, φ, hφ0, fun u hu ↦ (hball u hu).1.contDiffWithinAt, fun u hu ↦ ?_,
    fun u hu ↦ (hball u hu).2.2⟩
  have hFu := (hball u hu).2.1
  dsimp [F] at hFu
  rw [toR3L_apply, hpt_eq, hx₀] at hFu
  exact hFu

private lemma dirDeriv_two_eq (v : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    dirDeriv v (dirDeriv v P) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        MvPolynomial.C (v i * v j) * MvPolynomial.pderiv i (MvPolynomial.pderiv j P) := by
  simp only [dirDeriv_def, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
    zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.C_mul, mul_assoc, MvPolynomial.pderiv_comm, mul_left_comm]

private lemma isFlatPoint_rename_iff {σ : Equiv.Perm (Fin 3)} {P : MvPolynomial (Fin 3) ℝ}
    {x : Fin 3 → ℝ} :
    IsFlatPoint (MvPolynomial.rename σ P) (x ∘ σ.symm) ↔ IsFlatPoint P x := by
  rw [isFlatPoint_iff, isFlatPoint_iff]
  have hpderiv_eval (i : Fin 3) :
      MvPolynomial.eval (x ∘ σ.symm) (MvPolynomial.pderiv i (MvPolynomial.rename σ P)) =
        MvPolynomial.eval x (MvPolynomial.pderiv (σ.symm i) P) := by
    have h1 := MvPolynomial.pderiv_rename σ.injective (σ.symm i) P
    rw [Equiv.apply_symm_apply] at h1
    have hcomp : (x ∘ ⇑σ.symm) ∘ ⇑σ = x := by ext k; simp
    rw [h1, MvPolynomial.eval_rename, hcomp]
  have hdd_eval (w : Fin 3 → ℝ) :
      MvPolynomial.eval (x ∘ σ.symm)
          (dirDeriv w (dirDeriv w (MvPolynomial.rename σ P))) =
        MvPolynomial.eval x (dirDeriv (w ∘ σ) (dirDeriv (w ∘ σ) P)) := by
    simp only [dirDeriv_two_eq, map_sum, map_mul, MvPolynomial.eval_C]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := MvPolynomial.pderiv_rename σ.injective j P
    have h2 := MvPolynomial.pderiv_rename σ.injective i (MvPolynomial.pderiv j P)
    rw [← h1] at h2
    rw [h2, MvPolynomial.eval_rename]
    have hcomp : (x ∘ ⇑σ.symm) ∘ ⇑σ = x := by ext k; simp
    rw [hcomp]
    rfl
  constructor
  · intro h v hv
    have hcomp : (v ∘ ⇑σ.symm) ∘ ⇑σ = v := by ext k; simp
    rw [← hcomp, ← hdd_eval (v ∘ σ.symm)]
    refine h (v ∘ σ.symm) ?_
    rw [← Equiv.sum_comp σ]
    simpa [hpderiv_eval] using hv
  · intro h w hw
    rw [hdd_eval w]
    refine h (w ∘ σ) ?_
    rw [← Equiv.sum_comp σ.symm]
    simpa [hpderiv_eval] using hw

/-- **Smooth-point local divisibility**: if `P : MvPolynomial (Fin 3) ℝ` is irreducible and `Q`
vanishes on `{y | eval y P = 0}` in a neighborhood of a smooth real point `x₀`, then `P ∣ Q`. -/
theorem dvd_of_eventually_zero_on_zeroLocus {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) {x₀ : Fin 3 → ℝ} (hx₀ : MvPolynomial.eval x₀ P = 0)
    (hgrad : ∃ i : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv i P) ≠ 0)
    (hQ : ∀ᶠ x in 𝓝 x₀, MvPolynomial.eval x P = 0 → MvPolynomial.eval x Q = 0) :
    P ∣ Q := by
  classical
  obtain ⟨i₀, hi₀⟩ := hgrad
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i₀ 2
  let P' := MvPolynomial.rename σ P
  let Q' := MvPolynomial.rename σ Q
  let y₀ : Fin 3 → ℝ := x₀ ∘ σ.symm
  have hP'_irr : Irreducible P' := hP.map (MvPolynomial.renameEquiv ℝ σ)
  suffices hdiv : P' ∣ Q' by
    obtain ⟨R', hR'⟩ := hdiv
    refine ⟨MvPolynomial.rename σ.symm R', ?_⟩
    have h := congrArg (MvPolynomial.rename σ.symm) hR'
    simpa [P', Q', MvPolynomial.rename_rename, Equiv.symm_comp_self] using h
  have hy₀ : MvPolynomial.eval y₀ P' = 0 := by
    simpa [P', y₀, MvPolynomial.eval_rename, Function.comp_def] using hx₀
  have hp2 : MvPolynomial.eval y₀ (MvPolynomial.pderiv 2 P') ≠ 0 := by
    have h1 : MvPolynomial.pderiv 2 P' =
        MvPolynomial.rename σ (MvPolynomial.pderiv i₀ P) := by
      simpa [P', σ] using MvPolynomial.pderiv_rename σ.injective i₀ P
    rw [h1, MvPolynomial.eval_rename]
    simpa [y₀, Function.comp_def] using hi₀
  obtain ⟨r, hr, φ, hφ0, hφ_cd, hφP, _⟩ :=
    exists_implicitSurfaceGraph_of_pderiv_two_ne_zero hy₀ hp2
  have hφ_cont : ContinuousOn φ (Metric.ball ![y₀ 0, y₀ 1] r) := hφ_cd.continuousOn
  have hmap_cont : ContinuousAt (fun u : Fin 2 → ℝ ↦ (![u 0, u 1, φ u] : Fin 3 → ℝ))
      ![y₀ 0, y₀ 1] := by
    refine continuousAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact (continuous_apply 0).continuousAt
    · exact (continuous_apply 1).continuousAt
    · exact hφ_cont.continuousAt (Metric.ball_mem_nhds _ hr)
  have hQ' : ∀ᶠ x in 𝓝 y₀, MvPolynomial.eval x P' = 0 → MvPolynomial.eval x Q' = 0 := by
    have hσ_cont : Continuous (fun x : Fin 3 → ℝ ↦ x ∘ σ) :=
      continuous_pi fun j ↦ continuous_apply (σ j)
    have hcomp : y₀ ∘ σ = x₀ := by ext k; simp [y₀]
    have hev := (hσ_cont.continuousAt (x := y₀)).tendsto.eventually (hcomp ▸ hQ)
    filter_upwards [hev] with x hx hPx
    have h1 : MvPolynomial.eval (x ∘ σ) P = 0 := by
      simpa [P', MvPolynomial.eval_rename] using hPx
    simpa [Q', MvPolynomial.eval_rename] using hx h1
  have hy₀_eq : (![y₀ 0, y₀ 1, φ ![y₀ 0, y₀ 1]] : Fin 3 → ℝ) = y₀ := by
    ext j; fin_cases j <;> simp [hφ0]
  have hev_Q : ∀ᶠ u in 𝓝 ![y₀ 0, y₀ 1],
      MvPolynomial.eval ![u 0, u 1, φ u] Q' = 0 := by
    have hev_ev := (hy₀_eq ▸ hmap_cont.tendsto).eventually hQ'
    have hev_P : ∀ᶠ u in 𝓝 ![y₀ 0, y₀ 1], MvPolynomial.eval ![u 0, u 1, φ u] P' = 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr) hφP
    filter_upwards [hev_ev, hev_P] with u hu hPu
    exact hu hPu
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_Q
  let r' := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  by_contra hndvd
  have hrel : _root_.IsRelPrime P' Q' := hP'_irr.dvd_or_isRelPrime.resolve_left hndvd
  let e := swap02SuccEquiv
  let A := MvPolynomial (Fin 2) ℝ
  let K := FractionRing A
  let _ : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  obtain ⟨A₀, B₀, hAB₀⟩ := ((isRelPrime_algEquiv e hrel).map_fraction_map (K := K)).isCoprime
  obtain ⟨dA, hdA, hA_lift⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) A₀
  obtain ⟨dB, hdB, hB_lift⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) B₀
  set nA := IsLocalization.integerNormalization (nonZeroDivisors A) A₀
  set nB := IsLocalization.integerNormalization (nonZeroDivisors A) B₀
  set R : A := (dA : A) * (dB : A)
  have hbez : Polynomial.C (dB : A) * nA * (e P') + Polynomial.C (dA : A) * nB * (e Q') =
      Polynomial.C R := Polynomial.map_injective _ (IsFractionRing.injective A K) <| by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA_lift, hB_lift,
      Algebra.smul_def, Polynomial.algebraMap_apply, R, map_mul]
    linear_combination Polynomial.C (algebraMap A K dA) * Polynomial.C (algebraMap A K dB) * hAB₀
  have hR_ne : R ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hdA) (nonZeroDivisors.ne_zero hdB)
  have hR_ball : ∀ v ∈ Metric.ball ![y₀ 1, y₀ 0] r', MvPolynomial.eval v R = 0 := by
    intro v hv
    let u : Fin 2 → ℝ := ![v 1, v 0]
    have hu : u ∈ Metric.ball ![y₀ 0, y₀ 1] r' := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr'] at hv ⊢
      intro j; fin_cases j <;> [exact hv 1; exact hv 0]
    have hu_r : u ∈ Metric.ball ![y₀ 0, y₀ 1] r := Metric.ball_subset_ball (min_le_left _ _) hu
    have hu_r1 : u ∈ Metric.ball ![y₀ 0, y₀ 1] r₁ := Metric.ball_subset_ball (min_le_right _ _) hu
    let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ :=
      (Polynomial.aeval (φ u)).comp
        ((Polynomial.mapAlgHom (MvPolynomial.aeval v : A →ₐ[ℝ] ℝ)).comp e.toAlgHom)
    have hψ_eq (H : MvPolynomial (Fin 3) ℝ) :
        ψ H = MvPolynomial.eval ![u 0, u 1, φ u] H := by
      rw [← MvPolynomial.aeval_eq_eval]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) H
      fin_cases i
      · simp [ψ, e, swap02SuccEquiv_X_zero, u]
      · simp [ψ, e, swap02SuccEquiv_X_one, u]
      · simp [ψ, e, swap02SuccEquiv_X_two]
    have hbezc := congrArg (fun p : Polynomial A ↦
      Polynomial.aeval (φ u) (p.map (MvPolynomial.aeval v : A →ₐ[ℝ] ℝ).toRingHom)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_add, map_mul,
      Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hbezc
    have hp1 : Polynomial.aeval (φ u)
        (Polynomial.map (MvPolynomial.aeval v : A →ₐ[ℝ] ℝ).toRingHom (e P')) = ψ P' := by
      simp [ψ, Polynomial.coe_mapAlgHom, AlgHom.toRingHom_eq_coe]
    have hq1 : Polynomial.aeval (φ u)
        (Polynomial.map (MvPolynomial.aeval v : A →ₐ[ℝ] ℝ).toRingHom (e Q')) = ψ Q' := by
      simp [ψ, Polynomial.coe_mapAlgHom, AlgHom.toRingHom_eq_coe]
    rw [hp1, hq1, hψ_eq P', hψ_eq Q', hφP u hu_r, hr₁_ball u hu_r1, mul_zero, mul_zero,
      add_zero] at hbezc
    simpa [MvPolynomial.aeval_eq_eval] using hbezc.symm
  exact hR_ne (eq_zero_of_ball_eq_zero hr' hR_ball)

private lemma implicit_sndFDeriv_eq_zero_of_flat {P : MvPolynomial (Fin 3) ℝ}
    {u₀ : Fin 2 → ℝ} {r : ℝ} {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hφP : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0)
    (hflat_ball : ∀ u ∈ Metric.ball u₀ r, IsFlatPoint P ![u 0, u 1, φ u]) :
    ∀ u ∈ Metric.ball u₀ r, fderiv ℝ (fderiv ℝ φ) u = 0 := by
  intro u hu
  have hφ_cd_u : ContDiffAt ℝ 4 φ u :=
    (hφ_cd u hu).contDiffAt (Metric.isOpen_ball.mem_nhds hu)
  have hfd_cd : ContDiffAt ℝ 3 (fderiv ℝ φ) u :=
    hφ_cd_u.fderiv_right (m := 3) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) u := hfd_cd.differentiableAt (by simp)
  have hdiag_zero (h : Fin 2 → ℝ) : fderiv ℝ (fderiv ℝ φ) u h h = 0 := by
    let γ (t : ℝ) : Fin 2 → ℝ := u + t • h
    let c (t : ℝ) : Fin 3 → ℝ := ![γ t 0, γ t 1, φ (γ t)]
    let c' (t : ℝ) : Fin 3 → ℝ := ![h 0, h 1, fderiv ℝ φ (γ t) h]
    have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball u₀ r := by
      have hcγ : ContinuousAt γ 0 :=
        continuousAt_const.add ((continuous_id.continuousAt).smul continuousAt_const)
      have hmem : Metric.ball u₀ r ∈ 𝓝 (γ 0) := by
        simpa [γ] using Metric.isOpen_ball.mem_nhds hu
      exact hcγ.tendsto.eventually hmem
    have hγ_der (t : ℝ) : HasDerivAt γ h t := by
      simpa [γ] using (hasDerivAt_id t |>.smul_const h).const_add u
    have hc_der : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c (c' t) t := by
      filter_upwards [hγ_mem] with t ht
      have hφ_t : ContDiffAt ℝ 4 φ (γ t) :=
        (hφ_cd (γ t) ht).contDiffAt (Metric.isOpen_ball.mem_nhds ht)
      have hφ_comp : HasDerivAt (fun s ↦ φ (γ s)) (fderiv ℝ φ (γ t) h) t :=
        (hφ_t.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_der t)
      have hcomp (j : Fin 3) : HasDerivAt (fun s ↦ c s j) (c' t j) t := by
        fin_cases j
        · have h0 : HasDerivAt (fun s ↦ u 0 + s * h 0) (1 * h 0) t :=
            ((hasDerivAt_id t).mul_const (h 0)).const_add (u 0)
          simpa [c, c', γ] using h0
        · have h1 : HasDerivAt (fun s ↦ u 1 + s * h 1) (1 * h 1) t :=
            ((hasDerivAt_id t).mul_const (h 1)).const_add (u 1)
          simpa [c, c', γ] using h1
        · simpa [c, c'] using hφ_comp
      have hf := hasFDerivAt_pi.mpr fun j ↦ (hcomp j).hasFDerivAt
      convert hf.hasDerivAt using 1
      ext j; simp
    have hg₁_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (∑ i : Fin 3, c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P)) = 0 := by
      have hcP_ev : ∀ᶠ t in 𝓝 (0 : ℝ), MvPolynomial.eval (c t) P = 0 := by
        filter_upwards [hγ_mem] with t ht
        exact hφP (γ t) ht
      filter_upwards [hc_der, hcP_ev.eventually_nhds] with t ht hP_nhds
      have hd_eval : HasDerivAt (fun s ↦ MvPolynomial.eval (c s) P)
          (∑ i : Fin 3, c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P)) t := by
        refine ((MvPolynomial.hasFDerivAt_eval P (c t)).comp_hasDerivAt t ht).congr_deriv ?_
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
      have heq0 : (fun s ↦ MvPolynomial.eval (c s) P) =ᶠ[𝓝 t] fun _ ↦ 0 := hP_nhds
      exact (HasDerivAt.deriv hd_eval).symm.trans (by rw [heq0.deriv_eq]; simp)
    have htan : (∑ i : Fin 3, c' 0 i * MvPolynomial.eval (c 0) (MvPolynomial.pderiv i P)) = 0 :=
      hg₁_ev.self_of_nhds
    have hγ0_eq : γ 0 = u := by simp [γ]
    have hc'2_der : HasDerivAt (fun t ↦ c' t 2) (fderiv ℝ (fderiv ℝ φ) u h h) 0 := by
      have hfd' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) (γ 0) := by
        rw [hγ0_eq]; exact hfd_diff.hasFDerivAt
      have h1 : HasDerivAt (fun t ↦ fderiv ℝ φ (γ t)) (fderiv ℝ (fderiv ℝ φ) u h) 0 :=
        hfd'.comp_hasDerivAt 0 (hγ_der 0)
      have h2 := (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt 0 h1
      change HasDerivAt (fun t ↦ fderiv ℝ φ (γ t) h) (fderiv ℝ (fderiv ℝ φ) u h h) 0
      exact h2
    have hc'i_der (i : Fin 3) : HasDerivAt (fun t ↦ c' t i)
        (![0, 0, fderiv ℝ (fderiv ℝ φ) u h h] i) 0 := by
      fin_cases i
      · simpa [c'] using hasDerivAt_const (0 : ℝ) (h 0)
      · simpa [c'] using hasDerivAt_const (0 : ℝ) (h 1)
      · simpa using hc'2_der
    have hpeval_der (i : Fin 3) : HasDerivAt
        (fun t ↦ MvPolynomial.eval (c t) (MvPolynomial.pderiv i P))
        (∑ j : Fin 3, c' 0 j * MvPolynomial.eval (c 0)
          (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))) 0 := by
      refine ((MvPolynomial.hasFDerivAt_eval (MvPolynomial.pderiv i P) (c 0)).comp_hasDerivAt
        0 hc_der.self_of_nhds).congr_deriv ?_
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    have hg₁_der : HasDerivAt
        (fun t ↦ ∑ i : Fin 3, c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P))
        (fderiv ℝ (fderiv ℝ φ) u h h * MvPolynomial.eval (c 0) (MvPolynomial.pderiv 2 P) +
          ∑ i : Fin 3, ∑ j : Fin 3, c' 0 i * c' 0 j *
            MvPolynomial.eval (c 0) (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))) 0 := by
      have h0 := (hc'i_der 0).mul (hpeval_der 0)
      have h1 := (hc'i_der 1).mul (hpeval_der 1)
      have h2 := (hc'i_der 2).mul (hpeval_der 2)
      have hsum_fn : (fun t ↦ ∑ i : Fin 3,
          c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P)) =
          fun t ↦ (c' t 0 * MvPolynomial.eval (c t) (MvPolynomial.pderiv 0 P) +
            c' t 1 * MvPolynomial.eval (c t) (MvPolynomial.pderiv 1 P)) +
            c' t 2 * MvPolynomial.eval (c t) (MvPolynomial.pderiv 2 P) := by
        ext t; simp [Fin.sum_univ_three, add_assoc]
      rw [hsum_fn]
      convert (h0.add h1).add h2 using 1
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, zero_add]
      ring
    have hg₁_eq0 : (fun t ↦ ∑ i : Fin 3,
        c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 :=
      hg₁_ev
    have hsum_zero : fderiv ℝ (fderiv ℝ φ) u h h *
        MvPolynomial.eval (c 0) (MvPolynomial.pderiv 2 P) +
        ∑ i : Fin 3, ∑ j : Fin 3, c' 0 i * c' 0 j *
          MvPolynomial.eval (c 0) (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) = 0 :=
      (HasDerivAt.deriv hg₁_der).symm.trans (by rw [hg₁_eq0.deriv_eq, deriv_const])
    have hflat_u : (∑ i : Fin 3, ∑ j : Fin 3, c' 0 i * c' 0 j *
        MvPolynomial.eval (c 0) (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))) = 0 := by
      have hc0 : c 0 = ![u 0, u 1, φ u] := by simp [c, γ]
      have hf := (isFlatPoint_iff P (c 0)).mp (hc0 ▸ hflat_ball u hu) (c' 0) htan
      rw [dirDeriv_two_eq, map_sum] at hf
      simp only [map_sum, map_mul, MvPolynomial.eval_C] at hf
      have heq_sum : (∑ i : Fin 3, ∑ j : Fin 3, c' 0 i * c' 0 j *
          MvPolynomial.eval (c 0) (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))) =
          ∑ x : Fin 3, ∑ y : Fin 3, c' 0 x * c' 0 y *
            MvPolynomial.eval (c 0) (MvPolynomial.pderiv x (MvPolynomial.pderiv y P)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [heq_sum]
      exact hf
    rw [hflat_u, add_zero] at hsum_zero
    exact (mul_eq_zero.mp hsum_zero).resolve_right (by simpa [c, γ] using hφp2 u hu)
  have hsymm : ∀ v w : Fin 2 → ℝ,
      fderiv ℝ (fderiv ℝ φ) u v w = fderiv ℝ (fderiv ℝ φ) u w v := by
    refine second_derivative_symmetric_of_eventually (f := φ) ?_ hfd_diff.hasFDerivAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with y hy
    exact ((hφ_cd y hy).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp) |>.hasFDerivAt
  ext h₁ h₂
  have h1 := hdiag_zero (h₁ + h₂)
  have h2 := hdiag_zero h₁
  have h3 := hdiag_zero h₂
  rw [map_add] at h1
  have h1a : fderiv ℝ (fderiv ℝ φ) u (h₁ + h₂) h₁ =
      fderiv ℝ (fderiv ℝ φ) u h₁ h₁ + fderiv ℝ (fderiv ℝ φ) u h₂ h₁ := by
    rw [map_add]; rfl
  have h1b : fderiv ℝ (fderiv ℝ φ) u (h₁ + h₂) h₂ =
      fderiv ℝ (fderiv ℝ φ) u h₁ h₂ + fderiv ℝ (fderiv ℝ φ) u h₂ h₂ := by
    rw [map_add]; rfl
  rw [h1a, h1b] at h1
  have hs := hsymm h₁ h₂
  change _ = (0 : ℝ)
  linarith

private lemma affine_eq_of_sndFDeriv_eq_zero {u₀ : Fin 2 → ℝ} {r : ℝ}
    {φ : (Fin 2 → ℝ) → ℝ} (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hf2 : ∀ u ∈ Metric.ball u₀ r, fderiv ℝ (fderiv ℝ φ) u = 0) :
    ∃ a₀ a₁ c₀ : ℝ, ∀ u ∈ Metric.ball u₀ r, φ u = a₀ * u 0 + a₁ * u 1 + c₀ := by
  have hconst_fd : ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, ∀ u ∈ Metric.ball u₀ r, fderiv ℝ φ u = L := by
    refine Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
      (convex_ball u₀ r).isPreconnected ?_ hf2
    intro u hu
    have hcd : ContDiffAt ℝ 4 φ u := (hφ_cd u hu).contDiffAt (Metric.isOpen_ball.mem_nhds hu)
    exact ((hcd.fderiv_right (m := 3) (by norm_num)).differentiableAt
      (by simp)).differentiableWithinAt
  obtain ⟨L, hL⟩ := hconst_fd
  have hconst_diff : ∃ c₀ : ℝ, ∀ u ∈ Metric.ball u₀ r, φ u - L u = c₀ := by
    refine Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (f := fun u ↦ φ u - L u) (convex_ball u₀ r).isPreconnected ?_ fun u hu ↦ ?_
    · intro u hu
      exact (((hφ_cd u hu).contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt
        (by simp)).sub L.differentiableAt |>.differentiableWithinAt
    · have hφ_diff : DifferentiableAt ℝ φ u :=
        ((hφ_cd u hu).contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
      change fderiv ℝ (φ - ⇑L) u = 0
      rw [((hφ_diff.hasFDerivAt).sub L.hasFDerivAt).fderiv, hL u hu, sub_self]
  obtain ⟨c₀, hc₀⟩ := hconst_diff
  refine ⟨L ![1, 0], L ![0, 1], c₀, fun u hu ↦ ?_⟩
  have hu_eq : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  have hL_eq : L u = L ![1, 0] * u 0 + L ![0, 1] * u 1 := by
    conv_lhs => rw [hu_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  linarith [hc₀ u hu]

private lemma not_forall_isFlatPoint_of_two_le_deg_pderiv_two {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 2 ≤ P.totalDegree) {x₀ : Fin 3 → ℝ}
    (hx₀ : MvPolynomial.eval x₀ P = 0)
    (hp2 : MvPolynomial.eval x₀ (MvPolynomial.pderiv 2 P) ≠ 0) :
    ¬ (∀ᶠ x in 𝓝 x₀, MvPolynomial.eval x P = 0 → IsFlatPoint P x) := by
  intro hflat
  let u₀ : Fin 2 → ℝ := ![x₀ 0, x₀ 1]
  obtain ⟨r, hr, φ, hφ0, hφ_cd, hφP, hφp2⟩ :=
    exists_implicitSurfaceGraph_of_pderiv_two_ne_zero hx₀ hp2
  have hφ_cont : ContinuousOn φ (Metric.ball u₀ r) := hφ_cd.continuousOn
  have hmap_cont : ContinuousAt (fun u : Fin 2 → ℝ ↦ (![u 0, u 1, φ u] : Fin 3 → ℝ)) u₀ :=
    continuousAt_pi.mpr fun j ↦ by
      fin_cases j
      · exact (continuous_apply 0).continuousAt
      · exact (continuous_apply 1).continuousAt
      · exact hφ_cont.continuousAt (Metric.ball_mem_nhds _ hr)
  have hx₀_eq : (![u₀ 0, u₀ 1, φ u₀] : Fin 3 → ℝ) = x₀ := by
    ext j; fin_cases j <;> simp [u₀, hφ0]
  have hev_flat : ∀ᶠ u in 𝓝 u₀, IsFlatPoint P ![u 0, u 1, φ u] := by
    have hf_ev := (hx₀_eq ▸ hmap_cont.tendsto).eventually hflat
    have hp_ev : ∀ᶠ u in 𝓝 u₀, MvPolynomial.eval ![u 0, u 1, φ u] P = 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr) hφP
    filter_upwards [hf_ev, hp_ev] with u hu hPu
    exact hu hPu
  obtain ⟨r₁, hr₁, hflat_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_flat
  let r' := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  have hsub_r : Metric.ball u₀ r' ⊆ Metric.ball u₀ r := Metric.ball_subset_ball (min_le_left _ _)
  have hsub_r1 : Metric.ball u₀ r' ⊆ Metric.ball u₀ r₁ := Metric.ball_subset_ball (min_le_right _ _)
  have hf2 := implicit_sndFDeriv_eq_zero_of_flat (hφ_cd.mono hsub_r)
    (fun u hu ↦ hφP u (hsub_r hu)) (fun u hu ↦ hφp2 u (hsub_r hu))
    (fun u hu ↦ hflat_ball u (hsub_r1 hu))
  obtain ⟨a₀, a₁, c₀, hφ_aff⟩ := affine_eq_of_sndFDeriv_eq_zero (hφ_cd.mono hsub_r) hf2
  let H : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₀ * MvPolynomial.X 1 + MvPolynomial.C c₀
  let e := swap02SuccEquiv
  have hroot : (e P).IsRoot H := by
    rw [Polynomial.IsRoot.def]
    refine eq_zero_of_ball_eq_zero (u₀ := ![u₀ 1, u₀ 0]) hr' fun v hv ↦ ?_
    let u : Fin 2 → ℝ := ![v 1, v 0]
    have hu : u ∈ Metric.ball u₀ r' := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr'] at hv ⊢
      intro j; fin_cases j <;> [exact hv 1; exact hv 0]
    have hHu : MvPolynomial.eval v H = φ u := by
      simp only [H, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hφ_eq := hφ_aff u hu
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one] at hφ_eq ⊢
      linarith
    let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ :=
      (Polynomial.aeval (MvPolynomial.eval v H)).comp
        ((Polynomial.mapAlgHom (MvPolynomial.aeval v : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ)).comp
          e.toAlgHom)
    have hψ_eq (Q : MvPolynomial (Fin 3) ℝ) : ψ Q = MvPolynomial.eval ![u 0, u 1, φ u] Q := by
      rw [← MvPolynomial.aeval_eq_eval]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) Q
      fin_cases i
      · simp [ψ, e, swap02SuccEquiv_X_zero, u]
      · simp [ψ, e, swap02SuccEquiv_X_one, u]
      · simp [ψ, e, swap02SuccEquiv_X_two, hHu]
    have heval_root : MvPolynomial.eval v ((e P).eval H) = ψ P := by
      rw [← MvPolynomial.aeval_eq_eval]
      change (MvPolynomial.aeval v : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ).toRingHom
          (Polynomial.eval H (e P)) = ψ P
      rw [← Polynomial.eval₂_hom]
      simp only [ψ, AlgHom.comp_apply, Polynomial.aeval_def, Polynomial.coe_mapAlgHom,
        Polynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp, AlgHom.toRingHom_eq_coe]
      congr 1
    rw [heval_root, hψ_eq P, hφP u (hsub_r hu)]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  let A : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 2 - MvPolynomial.C a₀ * MvPolynomial.X 0 -
      MvPolynomial.C a₁ * MvPolynomial.X 1 - MvPolynomial.C c₀
  have hAe : e A = Polynomial.X - Polynomial.C H := by
    simp only [A, H, map_sub, map_mul, swap02SuccEquiv_X_zero, swap02SuccEquiv_X_one,
      swap02SuccEquiv_X_two, swap02SuccEquiv_C, Polynomial.C_add, e]
    ring
  have hAP : A ∣ P := by
    refine ⟨e.symm Q, e.injective ?_⟩
    rw [map_mul, hAe, e.apply_symm_apply, hQ]
  have hA_deg : A.totalDegree = 1 := by
    have hle : A.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hge : 1 ≤ A.totalDegree := by
      by_contra hlt
      have h0 : A.totalDegree = 0 := by omega
      have hr₀ := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hv0 : MvPolynomial.eval ![0, 0, 0] A = A.coeff 0 := by
        conv_lhs => rw [hr₀, MvPolynomial.eval_C]
      have hv1 : MvPolynomial.eval ![0, 0, 1] A = A.coeff 0 := by
        conv_lhs => rw [hr₀, MvPolynomial.eval_C]
      simp only [A, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv0 hv1
      linarith
    omega
  have hA_nu : ¬ IsUnit A := fun hu ↦ by
    have := (MvPolynomial.isUnit_iff_totalDegree_eq_zero
      (fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hA_deg; omega)).mp hu
    omega
  obtain ⟨U, hU⟩ := hAP
  have hUu := (hP.isUnit_or_isUnit hU).resolve_left hA_nu
  have hP_deg := congrArg MvPolynomial.totalDegree hU
  rw [MvPolynomial.totalDegree_mul_of_isDomain
    (fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hA_deg; omega) hUu.ne_zero,
    (MvPolynomial.isUnit_iff_totalDegree_eq_zero hUu.ne_zero).mp hUu, hA_deg, add_zero] at hP_deg
  omega

/-- **Irreducible non-flatness theorem**: if `P : MvPolynomial (Fin 3) ℝ` is irreducible with
`2 ≤ P.totalDegree`, and `x₀ : Fin 3 → ℝ` is a smooth real point on `{y | eval y P = 0}`, then
`P` cannot be identically flat in any neighborhood of `x₀` on its zero locus. -/
theorem not_forall_isFlatPoint_of_two_le_deg {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 2 ≤ P.totalDegree) {x₀ : Fin 3 → ℝ}
    (hx₀ : MvPolynomial.eval x₀ P = 0)
    (hgrad : ∃ i : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv i P) ≠ 0) :
    ¬ (∀ᶠ x in 𝓝 x₀, MvPolynomial.eval x P = 0 → IsFlatPoint P x) := by
  obtain ⟨i₀, hi₀⟩ := hgrad
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i₀ 2
  let P' := MvPolynomial.rename σ P
  let y₀ : Fin 3 → ℝ := x₀ ∘ σ.symm
  have hP'_irr : Irreducible P' := hP.map (MvPolynomial.renameEquiv ℝ σ)
  have hdeg' : 2 ≤ P'.totalDegree := by
    have h1 : P'.totalDegree ≤ P.totalDegree := MvPolynomial.totalDegree_rename_le σ P
    have h2 : P.totalDegree ≤ P'.totalDegree := by
      have hp : MvPolynomial.rename σ.symm P' = P := by
        simp [P', MvPolynomial.rename_rename, Equiv.symm_comp_self]
      conv_lhs => rw [← hp]
      exact MvPolynomial.totalDegree_rename_le σ.symm P'
    omega
  have hy₀ : MvPolynomial.eval y₀ P' = 0 := by
    simpa [P', y₀, MvPolynomial.eval_rename, Function.comp_def] using hx₀
  have hp2 : MvPolynomial.eval y₀ (MvPolynomial.pderiv 2 P') ≠ 0 := by
    have h1 : MvPolynomial.pderiv 2 P' =
        MvPolynomial.rename σ (MvPolynomial.pderiv i₀ P) := by
      simpa [P', σ] using MvPolynomial.pderiv_rename σ.injective i₀ P
    rw [h1, MvPolynomial.eval_rename]
    simpa [y₀, Function.comp_def] using hi₀
  intro hflat
  refine not_forall_isFlatPoint_of_two_le_deg_pderiv_two hP'_irr hdeg' hy₀ hp2 ?_
  have hσ_cont : Continuous (fun y : Fin 3 → ℝ ↦ y ∘ σ) :=
    continuous_pi fun j ↦ continuous_apply (σ j)
  have hcomp : y₀ ∘ σ = x₀ := by ext k; simp [y₀]
  have hev := (hσ_cont.continuousAt (x := y₀)).tendsto.eventually (hcomp ▸ hflat)
  filter_upwards [hev] with y hy hPy
  have hPy0 : MvPolynomial.eval (y ∘ σ) P = 0 := by
    simpa [P', MvPolynomial.eval_rename] using hPy
  have hflat_y := hy hPy0
  have hy_eq : (y ∘ σ) ∘ σ.symm = y := by ext k; simp
  exact hy_eq ▸ isFlatPoint_rename_iff.mpr hflat_y

/-- **Tangential quadratic form non-divisibility**: if `P : MvPolynomial (Fin 3) ℝ` is irreducible
with `2 ≤ P.totalDegree`, `pderiv 2 P ≠ 0`, and `{y | eval y P = 0}` has a smooth real point,
then at least one of `tangentQuadForm P 0`, `tangentQuadForm P 1`, `tangentQuadForm P 2` is not
divisible by `P`. -/
theorem not_all_tangentQuadForm_dvd_of_two_le_deg {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 2 ≤ P.totalDegree)
    (hp2_ne : MvPolynomial.pderiv 2 P ≠ 0) {x₀ : Fin 3 → ℝ}
    (hx₀ : MvPolynomial.eval x₀ P = 0)
    (hgrad : ∃ i : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv i P) ≠ 0) :
    ∃ k : Fin 3, ¬ (P ∣ tangentQuadForm P k) := by
  by_contra! hall
  have hnot_vanish_p2 : ¬ (∀ᶠ x in 𝓝 x₀, MvPolynomial.eval x P = 0 →
      MvPolynomial.eval x (MvPolynomial.pderiv 2 P) = 0) := fun hev ↦ by
    obtain ⟨R, hR⟩ := dvd_of_eventually_zero_on_zeroLocus hP hx₀ hgrad hev
    have h1 := congrArg MvPolynomial.totalDegree hR
    rw [MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero
      (right_ne_zero_of_mul (hR ▸ hp2_ne))] at h1
    have h2 := totalDegree_pderiv_lt hp2_ne
    omega
  obtain ⟨x₁, hx₁P, hx₁p2⟩ : ∃ x₁ : Fin 3 → ℝ,
      MvPolynomial.eval x₁ P = 0 ∧ MvPolynomial.eval x₁ (MvPolynomial.pderiv 2 P) ≠ 0 := by
    by_contra! hall0
    exact hnot_vanish_p2 (Filter.Eventually.of_forall hall0)
  refine not_forall_isFlatPoint_of_two_le_deg hP hdeg hx₁P ⟨2, hx₁p2⟩ ?_
  have hp2_ev : ∀ᶠ x in 𝓝 x₁, MvPolynomial.eval x (MvPolynomial.pderiv 2 P) ≠ 0 :=
    ((mvPoly_contDiff_eval (MvPolynomial.pderiv 2 P) 0).continuous.continuousAt).eventually_ne
      hx₁p2
  filter_upwards [hp2_ev] with x hx_p2 hxP
  rw [isFlatPoint_iff]
  intro v hv
  have hqk (k : Fin 3) : MvPolynomial.eval x (tangentQuadForm P k) = 0 := by
    obtain ⟨Q, hQ⟩ := hall k
    rw [hQ, map_mul, hxP, zero_mul]
  let g0 := MvPolynomial.eval x (MvPolynomial.pderiv 0 P)
  let g1 := MvPolynomial.eval x (MvPolynomial.pderiv 1 P)
  let g2 := MvPolynomial.eval x (MvPolynomial.pderiv 2 P)
  have hg2 : g2 ≠ 0 := hx_p2
  let w₁ := v 0 / g2
  let w₂ := v 1 / g2
  have hv_eq : v = w₁ • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
      w₂ • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)) := by
    ext i
    have ht1 : (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) = ![g2, 0, -g0] := by
      ext j; fin_cases j <;> simp [tanVecOne_def, g0, g2]
    have ht2 : (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)) = ![0, g2, -g1] := by
      ext j; fin_cases j <;> simp [tanVecTwo_def, g1, g2]
    rw [ht1, ht2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdot : v 0 * g0 + v 1 * g1 + v 2 * g2 = 0 := by
      simpa [Fin.sum_univ_three, g0, g1, g2] using hv
    fin_cases i
    · dsimp [w₁, w₂]
      change v 0 = v 0 / g2 * g2 + v 1 / g2 * 0
      field_simp [hg2]; ring
    · dsimp [w₁, w₂]
      change v 1 = v 0 / g2 * 0 + v 1 / g2 * g2
      field_simp [hg2]; ring
    · dsimp [w₁, w₂]
      change v 2 = v 0 / g2 * (-g0) + v 1 / g2 * (-g1)
      calc v 2 = -(v 0 * g0 + v 1 * g1) / g2 := eq_div_of_mul_eq hg2 (by linarith)
        _ = v 0 / g2 * (-g0) + v 1 / g2 * (-g1) := by ring
  rw [hv_eq, ← eval_tangentQuadForm, hqk 0, hqk 1, hqk 2]
  ring

end PaperLib.PlanarIncidence.PolynomialPartitionCore
