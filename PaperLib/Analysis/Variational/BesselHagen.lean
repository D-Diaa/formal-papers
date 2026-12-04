/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.JetNoether
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bessel-Hagen Divergence Lifting on Higher-Order Curve Jet Spaces

Develops under standard Lean axioms the Bessel-Hagen augmentation of divergence symmetries of an
`n`-th order Lagrangian `L` into strict variational symmetries of `(L + ζ_x) dx` via the pullback
cocycle action `g • (p, ζ) = (g • p, ζ - P_g p)`, proves preservation of the Euler–Lagrange
equations, and provides Galilean boost divergence-symmetry and Bessel-Hagen lift witnesses.

## Main declarations

* `Variational.besselHagenLagrangian`, `Variational.besselHagenSmul`,
  `Variational.besselHagenCocycle_one`, `Variational.besselHagenMulAction`,
  `Variational.besselHagenMulActionSubtype`: Bessel-Hagen augmented Lagrangian `L + ζ_x` and left
  group action `g • (p, ζ) = (g • p, ζ - P_g p)` on `Ω × ℝ`.
* `Variational.besselHagenLagrangian_invariant_of_divergenceSymmetry`,
  `Variational.jetEulerOp_besselHagenLagrangian_last`,
  `Variational.jetEulerOp_besselHagenLagrangian_castSucc`: strict variational invariance of
  `(L + ζ_x) dx` and preservation of the Euler–Lagrange equations.
* `Variational.exists_freeParticle_galileanBoost_noether_witness`,
  `Variational.exists_besselHagen_divergenceLift_witness`,
  `Variational.exists_noetherCurrent_nonconst_without_symmetry`,
  `Variational.exists_noetherCurrent_nonconst_without_differentiableAt_gauge`: Galilean boost
  divergence conservation law, Bessel-Hagen cocycle lift, and symmetry/gauge-differentiability
  sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace Variational

/-! ### Bessel-Hagen divergence lifting -/

section BesselHagen

/-- The **Bessel-Hagen augmented Lagrangian** `L(x, u^{(n)}) + ζ_x` on
`J^{(\max(n, 1))}(ℝ^{q+1}, 1)`, coupling `(u⁰, ..., u^{q-1}, ζ)` via `Fin.snoc u ζ`. -/
def besselHagenLagrangian {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (p : ℝ × (Fin (max n 1 + 1) → Fin (q + 1) → ℝ)) : ℝ :=
  L (p.1, fun k α ↦ p.2 (Fin.castLE (by omega) k) α.castSucc) +
    p.2 ⟨1, Nat.succ_lt_succ (by omega)⟩ (Fin.last q)

/-- Definitional formula for `Variational.besselHagenLagrangian`. -/
theorem besselHagenLagrangian_def {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (p : ℝ × (Fin (max n 1 + 1) → Fin (q + 1) → ℝ)) :
    besselHagenLagrangian L p =
      L (p.1, fun k α ↦ p.2 (Fin.castLE (by omega) k) α.castSucc) +
        p.2 ⟨1, Nat.succ_lt_succ (by omega)⟩ (Fin.last q) := rfl

@[simp, grind =]
theorem besselHagenLagrangian_apply {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (x : ℝ) (z : Fin (max n 1 + 1) → Fin (q + 1) → ℝ) :
    besselHagenLagrangian L (x, z) =
      L (x, fun k α ↦ z (Fin.castLE (by omega) k) α.castSucc) +
        z ⟨1, Nat.succ_lt_succ (by omega)⟩ (Fin.last q) := rfl

/-- The **Bessel-Hagen lifted action map** `g • (p, ζ) := (g • p, ζ - P g p)` on `Ω × ℝ`. -/
def besselHagenSmul {G Ω : Type*} [SMul G Ω] (P : G → Ω → ℝ) (g : G) (x : Ω × ℝ) : Ω × ℝ :=
  (g • x.1, x.2 - P g x.1)

/-- Definitional formula for `Variational.besselHagenSmul`. -/
theorem besselHagenSmul_def {G Ω : Type*} [SMul G Ω] (P : G → Ω → ℝ) (g : G) (x : Ω × ℝ) :
    besselHagenSmul P g x = (g • x.1, x.2 - P g x.1) := rfl

@[simp, grind =]
theorem besselHagenSmul_fst {G Ω : Type*} [SMul G Ω] (P : G → Ω → ℝ) (g : G) (x : Ω × ℝ) :
    (besselHagenSmul P g x).1 = g • x.1 := rfl

@[simp, grind =]
theorem besselHagenSmul_snd {G Ω : Type*} [SMul G Ω] (P : G → Ω → ℝ) (g : G) (x : Ω × ℝ) :
    (besselHagenSmul P g x).2 = x.2 - P g x.1 := rfl

/-- Any pullback cocycle `P (h * g) p = P g p + P h (g • p)` vanishes at the identity `1`. -/
theorem besselHagenCocycle_one {G Ω : Type*} [Group G] [MulAction G Ω] {P : G → Ω → ℝ}
    (hP : ∀ g h p, P (h * g) p = P g p + P h (g • p)) (p : Ω) : P 1 p = 0 := by
  have h := hP 1 1 p
  simp only [mul_one, one_smul] at h
  linarith

@[simp, grind =]
theorem besselHagenSmul_one {G Ω : Type*} [Group G] [MulAction G Ω] {P : G → Ω → ℝ}
    (hP : ∀ g h p, P (h * g) p = P g p + P h (g • p)) (x : Ω × ℝ) :
    besselHagenSmul P 1 x = x := by
  ext <;> simp [besselHagenSmul, besselHagenCocycle_one hP]

theorem besselHagenSmul_mul {G Ω : Type*} [Group G] [MulAction G Ω] {P : G → Ω → ℝ}
    (hP : ∀ g h p, P (h * g) p = P g p + P h (g • p)) (h g : G) (x : Ω × ℝ) :
    besselHagenSmul P (h * g) x = besselHagenSmul P h (besselHagenSmul P g x) := by
  ext <;> simp [besselHagenSmul, mul_smul, hP g h x.1, sub_add_eq_sub_sub]

/-- Left group action of `G` on `Ω × ℝ` induced by `g • (p, ζ) = (g • p, ζ - P g p)`. -/
@[instance_reducible]
def besselHagenMulAction {G Ω : Type*} [Group G] [MulAction G Ω] (P : G → Ω → ℝ)
    (hP : ∀ g h p, P (h * g) p = P g p + P h (g • p)) : MulAction G (Ω × ℝ) where
  smul := besselHagenSmul P
  one_smul := besselHagenSmul_one hP
  mul_smul := besselHagenSmul_mul hP

/-- Specialization of `Variational.besselHagenMulAction` to an invariant subset
`Ω : Set (ℝ × (Fin q → ℝ))`. -/
@[instance_reducible]
def besselHagenMulActionSubtype {G : Type*} {q : ℕ} [Group G]
    [MulAction G (ℝ × (Fin q → ℝ))] (Ω : Set (ℝ × (Fin q → ℝ)))
    (hΩ : ∀ (g : G) {p : ℝ × (Fin q → ℝ)}, p ∈ Ω → g • p ∈ Ω)
    (P : G → Ω → ℝ) (hP : ∀ g h (p : Ω), P (h * g) p = P g p + P h ⟨g • p.1, hΩ g p.2⟩) :
    MulAction G (Ω × ℝ) :=
  let _ : MulAction G Ω :=
    { smul := fun g p ↦ ⟨g • p.1, hΩ g p.2⟩
      one_smul := fun p ↦ Subtype.ext (one_smul G p.1)
      mul_smul := fun h g p ↦ Subtype.ext (mul_smul h g p.1) }
  besselHagenMulAction P hP

private theorem jetProlong_snoc_castLE {q n : ℕ} {u : ℝ → Fin q → ℝ} {ζ : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ (max n 1 : ℕ) u t) (hζ : ContDiffAt ℝ (max n 1 : ℕ) ζ t) :
    (fun (k : Fin (n + 1)) (α : Fin q) ↦
      jetProlong (max n 1) (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t
        (Fin.castLE (by omega) k) α.castSucc) = jetProlong n u t := by
  ext k α
  let π : (Fin (q + 1) → ℝ) →L[ℝ] (Fin q → ℝ) :=
    ContinuousLinearMap.pi fun β ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) β.castSucc
  have hsnoc_cd : ContDiffAt ℝ (k.1 : ℕ)
      (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t := by
    have hle : (k.1 : ℕ∞ω) ≤ (max n 1 : ℕ) := by norm_cast; omega
    rw [contDiffAt_pi]
    intro i
    refine Fin.lastCases ?_ (fun β ↦ ?_) i
    · simpa using hζ.of_le hle
    · simpa using contDiffAt_pi.1 (hu.of_le hle) β
  have hcomp : π ∘ (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) = u := by
    ext r β; simp [π]
  have h1 := π.iteratedFDeriv_comp_left hsnoc_cd le_rfl
  rw [jetProlong_apply, Fin.val_castLE, jetProlong_apply]
  have h2 : iteratedDeriv k.1 (π ∘ fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t =
      π (iteratedDeriv k.1 (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t) := by
    simp only [iteratedDeriv, h1]; rfl
  rw [hcomp] at h2
  exact (congrFun h2 α).symm

private theorem jetProlong_snoc_deriv_last {q n : ℕ} {u : ℝ → Fin q → ℝ} {ζ : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ (max n 1 : ℕ) u t) (hζ : ContDiffAt ℝ (max n 1 : ℕ) ζ t) :
    jetProlong (max n 1) (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t
      ⟨1, Nat.succ_lt_succ (by omega)⟩ (Fin.last q) = deriv ζ t := by
  let π : (Fin (q + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.last q)
  have hsnoc_cd : ContDiffAt ℝ 1 (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t := by
    have hle : (1 : ℕ∞ω) ≤ (max n 1 : ℕ) := by norm_cast; omega
    rw [contDiffAt_pi]
    intro i
    refine Fin.lastCases ?_ (fun β ↦ ?_) i
    · simpa using hζ.of_le hle
    · simpa using contDiffAt_pi.1 (hu.of_le hle) β
  have hcomp : π ∘ (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) = ζ := by ext r; simp [π]
  have h1 := π.iteratedFDeriv_comp_left hsnoc_cd le_rfl
  have h2 : iteratedDeriv 1 (π ∘ fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t =
      π (iteratedDeriv 1 (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t) := by
    simp only [iteratedDeriv, h1]; rfl
  rw [hcomp, iteratedDeriv_one] at h2
  rw [jetProlong_apply]
  change iteratedDeriv 1 (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t (Fin.last q) =
    deriv ζ t
  exact h2.symm

/-- **Bessel-Hagen strict variational invariance of `(L + ζ_x) dx`.** If a transformation
satisfies the divergence transformation law
`L(τ t, j^n v(τ t)) * τ'(t) = L(t, j^n u t) + (P_g)'(t)` and `ζ_g(τ r) = ζ r - P_g(r, u r)`
near `t` with `τ'(t) ≠ 0`, then `besselHagenLagrangian L` is strictly variationally invariant
along `(u, ζ) ↦ (v, ζ_g)` at `t`. -/
theorem besselHagenLagrangian_invariant_of_divergenceSymmetry {q n : ℕ}
    (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (P_g : ℝ × (Fin q → ℝ) → ℝ)
    (X : ℝ × (Fin q → ℝ) → ℝ) (u v : ℝ → Fin q → ℝ) (ζ ζ_g : ℝ → ℝ) (t : ℝ)
    (hu : ContDiffAt ℝ (max n 1 : ℕ) u t) (hζ : ContDiffAt ℝ (max n 1 : ℕ) ζ t)
    (hv : ContDiffAt ℝ (max n 1 : ℕ) v (X (t, u t)))
    (hζg : ContDiffAt ℝ (max n 1 : ℕ) ζ_g (X (t, u t)))
    (hτ : DifferentiableAt ℝ (fun r ↦ X (r, u r)) t)
    (hP_diff : DifferentiableAt ℝ (fun r ↦ P_g (r, u r)) t)
    (hζ_trans : (fun r ↦ ζ_g (X (r, u r))) =ᶠ[𝓝 t] fun r ↦ ζ r - P_g (r, u r))
    (hdiv : L (X (t, u t), jetProlong n v (X (t, u t))) * deriv (fun r ↦ X (r, u r)) t =
      L (t, jetProlong n u t) + deriv (fun r ↦ P_g (r, u r)) t) :
    besselHagenLagrangian L (X (t, u t),
      jetProlong (max n 1) (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (v r) (ζ_g r)) (X (t, u t))) *
        deriv (fun r ↦ X (r, u r)) t =
      besselHagenLagrangian L (t,
        jetProlong (max n 1) (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t) := by
  have hζd : DifferentiableAt ℝ ζ t :=
    (hζ.of_le (show (1 : ℕ∞ω) ≤ (max n 1 : ℕ) by norm_cast; omega)).differentiableAt one_ne_zero
  have hζgd : DifferentiableAt ℝ ζ_g (X (t, u t)) :=
    (hζg.of_le (show (1 : ℕ∞ω) ≤ (max n 1 : ℕ) by norm_cast; omega)).differentiableAt one_ne_zero
  have hchain : deriv ζ_g (X (t, u t)) * deriv (fun r ↦ X (r, u r)) t =
      deriv ζ t - deriv (fun r ↦ P_g (r, u r)) t := by
    have h1 := (hζgd.hasDerivAt.comp t hτ.hasDerivAt).deriv
    change deriv (fun r ↦ ζ_g (X (r, u r))) t = _ at h1
    have h2 := (hζd.hasDerivAt.sub hP_diff.hasDerivAt).deriv
    change deriv (fun r ↦ ζ r - P_g (r, u r)) t = _ at h2
    rw [← h1, hζ_trans.deriv_eq, h2]
  simp only [besselHagenLagrangian_apply, jetProlong_snoc_castLE hu hζ,
    jetProlong_snoc_castLE hv hζg, jetProlong_snoc_deriv_last hu hζ,
    jetProlong_snoc_deriv_last hv hζg]
  linarith [hdiv, hchain]

private noncomputable def projJetBH (q n : ℕ) :
    (Fin (max n 1 + 1) → Fin (q + 1) → ℝ) →L[ℝ] (Fin (n + 1) → Fin q → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun α ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α.castSucc).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin (q + 1) → ℝ) (Fin.castLE (by omega) k))

private noncomputable def projZetaBH (q n : ℕ) :
    (Fin (max n 1 + 1) → Fin (q + 1) → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.last q)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin (q + 1) → ℝ)
      ⟨1, Nat.succ_lt_succ (by omega)⟩)

private theorem besselHagenLagrangian_fderiv_eq {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {t : ℝ}
    {z : Fin (max n 1 + 1) → Fin (q + 1) → ℝ}
    (hL : DifferentiableAt ℝ (fun w ↦ L (t, w)) (projJetBH q n z)) :
    fderiv ℝ (fun w ↦ besselHagenLagrangian L (t, w)) z =
      (fderiv ℝ (fun w ↦ L (t, w)) (projJetBH q n z)).comp (projJetBH q n) + projZetaBH q n := by
  have h1 : HasFDerivAt (fun w ↦ L (t, projJetBH q n w))
      ((fderiv ℝ (fun w ↦ L (t, w)) (projJetBH q n z)).comp (projJetBH q n)) z :=
    hL.hasFDerivAt.comp z (projJetBH q n).hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ projZetaBH q n w) (projZetaBH q n) z :=
    (projZetaBH q n).hasFDerivAt
  exact (h1.add h2).fderiv

/-- The `ζ`-component of the Euler–Lagrange equations for `besselHagenLagrangian L` vanishes
identically whenever `L` is `C^1` and `w` is `C^{\max(n, 1)}` near `x`. -/
theorem jetEulerOp_besselHagenLagrangian_last {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {w : ℝ → Fin (q + 1) → ℝ} {x : ℝ}
    (hw : ContDiffAt ℝ (max n 1 : ℕ) w x)
    (hL : ContDiffAt ℝ 1 L (x, fun k α ↦
      jetProlong (max n 1) w x (Fin.castLE (by omega) k) α.castSucc)) :
    jetEulerOp (besselHagenLagrangian L) w x (Fin.last q) = 0 := by
  have hjet_cont : ContinuousAt (fun t ↦ (t, projJetBH q n (jetProlong (max n 1) w t))) x :=
    continuousAt_id.prodMk ((projJetBH q n).continuous.continuousAt.comp
      (continuousAt_jetProlong (max n 1) hw))
  have hnear : ∀ᶠ t in 𝓝 x,
      DifferentiableAt ℝ (fun w' ↦ L (t, w')) (projJetBH q n (jetProlong (max n 1) w t)) := by
    filter_upwards [hjet_cont.eventually (hL.eventually (by simp))] with t ht
    exact (ht.differentiableAt one_ne_zero).comp (projJetBH q n (jetProlong (max n 1) w t))
      ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)).differentiableAt
  rw [jetEulerOp_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hcoord_eq : (fun t ↦ jetCoordDeriv (besselHagenLagrangian L) t
      (jetProlong (max n 1) w t) k (Fin.last q)) =ᶠ[𝓝 x]
      fun _ ↦ if k.1 = 1 then (1 : ℝ) else 0 := by
    filter_upwards [hnear] with t ht
    rw [jetCoordDeriv_def, besselHagenLagrangian_fderiv_eq ht]
    have hπL : projJetBH q n (jetBasis k (Fin.last q)) = 0 := by
      ext j α
      simp [projJetBH, jetBasis_apply, Fin.castSucc_ne_last]
    simp only [add_apply, ContinuousLinearMap.comp_apply, hπL, map_zero, zero_add]
    simp only [projZetaBH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      jetBasis_apply]
    split_ifs with h1 <;> simp [Fin.ext_iff] at h1 ⊢ <;> omega
  rw [hcoord_eq.iteratedDeriv_eq k.1]
  rcases k with ⟨_ | _ | k', hk'⟩
  · simp
  · simp [iteratedDeriv_one]
  · simp

/-- The first `q` components (`β.castSucc`) of `jetEulerOp (besselHagenLagrangian L)` along
`Fin.snoc u ζ` coincide with `jetEulerOp L u`. -/
theorem jetEulerOp_besselHagenLagrangian_castSucc {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {u : ℝ → Fin q → ℝ} {ζ : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ (max n 1 : ℕ) u x) (hζ : ContDiffAt ℝ (max n 1 : ℕ) ζ x)
    (hL : ContDiffAt ℝ 1 L (x, jetProlong n u x)) (β : Fin q) :
    jetEulerOp (besselHagenLagrangian L) (fun t ↦ Fin.snoc (u t) (ζ t)) x β.castSucc =
      jetEulerOp L u x β := by
  have hjet_cont : ContinuousAt (fun t ↦ (t, jetProlong n u t)) x :=
    continuousAt_id.prodMk (continuousAt_jetProlong n
      (hu.of_le (by exact_mod_cast le_max_left n 1)))
  have hnear_L : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (fun w' ↦ L (t, w')) (jetProlong n u t) := by
    filter_upwards [hjet_cont.eventually (hL.eventually (by simp))] with t ht
    exact (ht.differentiableAt one_ne_zero).comp (jetProlong n u t)
      ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)).differentiableAt
  have hnear_u : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ (max n 1 : ℕ) u t :=
    hu.eventually (ENat.natCast_ne_top _ ∘ WithTop.coe_inj.1)
  have hnear_ζ : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ (max n 1 : ℕ) ζ t :=
    hζ.eventually (ENat.natCast_ne_top _ ∘ WithTop.coe_inj.1)
  rw [jetEulerOp_def, jetEulerOp_def]
  have hsplit_sum : (∑ k : Fin (max n 1 + 1), (-1 : ℝ) ^ k.1 * iteratedDeriv k.1
      (fun t ↦ jetCoordDeriv (besselHagenLagrangian L) t
        (jetProlong (max n 1) (fun r ↦ Fin.snoc (u r) (ζ r)) t) k β.castSucc) x) =
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ k.1 * iteratedDeriv k.1
        (fun t ↦ jetCoordDeriv (besselHagenLagrangian L) t
          (jetProlong (max n 1) (fun r ↦ Fin.snoc (u r) (ζ r)) t)
          (Fin.castLE (by omega) k) β.castSucc) x := by
    rcases n with _ | n
    · let e : Fin 2 ≃ Fin (max 0 1 + 1) := finCongr (by decide)
      rw [← e.sum_comp, Fin.sum_univ_two, Fin.sum_univ_one]
      have he0 : e 0 = 0 := by ext; rfl
      have he1 : e 1 = 1 := by ext; rfl
      have h0_top : (fun t ↦ jetCoordDeriv (besselHagenLagrangian L) t
          (jetProlong (max 0 1) (fun r ↦ Fin.snoc (u r) (ζ r)) t) 1 β.castSucc) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hnear_L, hnear_u, hnear_ζ] with t htL htu htζ
        have hproj : projJetBH q 0 (jetProlong (max 0 1)
            (fun r ↦ Fin.snoc (u r) (ζ r)) t) = jetProlong 0 u t :=
          jetProlong_snoc_castLE htu htζ
        rw [jetCoordDeriv_def, besselHagenLagrangian_fderiv_eq (hproj ▸ htL)]
        have hπL : projJetBH q 0 (jetBasis (n := max 0 1) 1 β.castSucc) = 0 := by
          ext j α; simp [projJetBH, jetBasis_apply, Fin.ext_iff]
        have hπζ : projZetaBH q 0 (jetBasis (n := max 0 1) 1 β.castSucc) = 0 := by
          simp [projZetaBH, jetBasis_apply, (Fin.castSucc_ne_last β).symm]
        simp [hπL, hπζ]
      change (-1 : ℝ) ^ (e 0).1 * iteratedDeriv (e 0).1 _ x +
          (-1 : ℝ) ^ (e 1).1 * iteratedDeriv (e 1).1 _ x =
        (-1 : ℝ) ^ (0 : Fin 1).1 * iteratedDeriv (0 : Fin 1).1 _ x
      rw [he0, he1]
      simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, Fin.val_one, pow_one,
        neg_mul, iteratedDeriv_one]
      rw [h0_top.deriv_eq]
      simp [Fin.castLE]
    · let e : Fin (n + 1 + 1) ≃ Fin (max (n + 1) 1 + 1) := finCongr (by omega)
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : e k = Fin.castLE (by omega) k := by ext; rfl
      simp only [hk, Fin.val_castLE]
  rw [hsplit_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hcoord_eq : (fun t ↦ jetCoordDeriv (besselHagenLagrangian L) t
      (jetProlong (max n 1) (fun r ↦ Fin.snoc (u r) (ζ r)) t)
      (Fin.castLE (by omega) k) β.castSucc) =ᶠ[𝓝 x]
      fun t ↦ jetCoordDeriv L t (jetProlong n u t) k β := by
    filter_upwards [hnear_L, hnear_u, hnear_ζ] with t htL htu htζ
    have hproj : projJetBH q n (jetProlong (max n 1) (fun r ↦ Fin.snoc (u r) (ζ r)) t) =
        jetProlong n u t := jetProlong_snoc_castLE htu htζ
    rw [jetCoordDeriv_def, besselHagenLagrangian_fderiv_eq (hproj ▸ htL), hproj, jetCoordDeriv_def]
    have hπL : projJetBH q n (jetBasis (Fin.castLE (by omega) k) β.castSucc) = jetBasis k β := by
      ext j α
      simp [projJetBH, jetBasis_apply, Fin.ext_iff]
    have hπζ : projZetaBH q n (jetBasis (Fin.castLE (by omega) k) β.castSucc) = 0 := by
      simp [projZetaBH, jetBasis_apply, (Fin.castSucc_ne_last β).symm]
    simp [hπL, hπζ]
  exact hcoord_eq.iteratedDeriv_eq k.1

end BesselHagen

/-! ### Galilean boost and Bessel-Hagen lift witnesses -/

section Witnesses

private theorem hasFDerivAt_jet_sq_coord {q n : ℕ} (k : Fin (n + 1)) (α : Fin q)
    (z : Fin (n + 1) → Fin q → ℝ) :
    HasFDerivAt (fun w : Fin (n + 1) → Fin q → ℝ ↦ (w k α) ^ 2)
      ((2 * z k α) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin q → ℝ) k))) z := by
  let Lπ : (Fin (n + 1) → Fin q → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin q → ℝ) k)
  have h := (hasDerivAt_pow 2 (z k α)).comp_hasFDerivAt z Lπ.hasFDerivAt
  refine h.congr_fderiv ?_
  ext w
  simp [Lπ, smul_eq_mul, mul_comm]

private theorem jetCoordDeriv_free_kinetic {n : ℕ} (k₀ k : Fin (n + 1)) (t : ℝ)
    (z : Fin (n + 1) → Fin 1 → ℝ) :
    jetCoordDeriv (fun p : ℝ × (Fin (n + 1) → Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * (p.2 k₀ 0) ^ 2)
      t z k 0 = if k = k₀ then z k₀ 0 else 0 := by
  rw [jetCoordDeriv_def, ((hasFDerivAt_jet_sq_coord k₀ 0 z).const_mul (1 / 2 : ℝ)).fderiv]
  by_cases hk : k = k₀
  · subst hk
    simp only [↓reduceIte, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, jetBasis_apply, smul_eq_mul]
    ring
  · have hne : k₀ ≠ k := Ne.symm hk
    simp [jetBasis_apply, hk, hne]

private theorem jetProlong_one_coord_eq {u : ℝ → Fin 1 → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 1 u t) :
    jetProlong 1 u t 1 0 = deriv (fun s ↦ u s 0) t := by
  rw [jetProlong_apply, Fin.val_one, iteratedDeriv_one]
  exact (hasDerivAt_pi.1 (hu.differentiableAt one_ne_zero).hasDerivAt 0).deriv.symm


/-- **Positive witness 2 (Free particle with Galilean boost and nonzero gauge `B`).** -/
theorem exists_freeParticle_galileanBoost_noether_witness (v₀ u₀ : ℝ) :
    ∃ (L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ) (ξ : ℝ × (Fin 1 → ℝ) → ℝ)
      (φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ)) (B : ℝ → ℝ) (u : ℝ → Fin 1 → ℝ),
      (∀ t, jetEulerOp L u t 0 = 0) ∧
      (∀ t, prolongVar L ξ φ u t + L (t, jetProlong 1 u t) * deriv (fun s ↦ ξ (s, u s)) t =
        deriv B t) ∧
      (∀ t, noetherCurrent L ξ φ B u t = u₀) := by
  let L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2 1 0) ^ 2
  let ξ : ℝ × (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
  let φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p _ ↦ p.1
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ v₀ * t + u₀
  let B : ℝ → ℝ := fun t ↦ u t 0
  have hcd : ContDiff ℝ 1 u := by rw [contDiff_pi]; intro _; fun_prop
  have hcoord : ∀ t z k, jetCoordDeriv L t z k 0 = if k = 1 then z 1 0 else 0 := fun t z k ↦
    jetCoordDeriv_free_kinetic 1 k t z
  have hu_d1 : ∀ s, deriv (fun r ↦ u r 0) s = v₀ := fun s ↦
    (by simpa [u] using ((hasDerivAt_id s).const_mul v₀).add_const u₀ :
      HasDerivAt (fun r ↦ u r 0) v₀ s).deriv
  have hu1 : ∀ t, jetProlong 1 u t 1 0 = v₀ := fun t ↦ by
    rw [jetProlong_one_coord_eq hcd.contDiffAt, hu_d1 t]
  refine ⟨L, ξ, φ, B, u, ?_, ?_, ?_⟩
  · intro t
    rw [jetEulerOp_one, hcoord]
    have h1_eq : (fun s ↦ jetCoordDeriv L s (jetProlong 1 u s) 1 0) = fun _ ↦ v₀ :=
      funext fun s ↦ by rw [hcoord, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), hu1 s]
    rw [h1_eq]
    simp
  · intro t
    have hdB : deriv B t = v₀ := hu_d1 t
    have hcoeff1 : jetProlongCoeff ξ φ u 1 t 0 = 1 := by
      have hQ : (fun s ↦ jetChar ξ φ u s 0) = fun s ↦ s := funext fun s ↦ by
        simp [jetChar_def, ξ, φ]
      rw [jetProlongCoeff_def, hQ, iteratedDeriv_one]
      simp [ξ]
    rw [prolongVar_def, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [ξ, hcoord, hu1, hcoeff1, hdB]
  · intro t
    rw [noetherCurrent_one, Fin.sum_univ_one, hcoord, hu1, jetChar_def]
    simp [B, u, ξ, φ]
    ring


/-- **Positive witness 5 (Bessel-Hagen divergence lifting).** For the additive group
`G = Multiplicative ℝ` acting via Galilean shear `(t, u) ↦ (t, u + g • 1)` with cocycle
`P g (t, u) = g * u 0 + (1/2) * g^2 * t`, `Variational.besselHagenMulAction` defines a left
group action, leaves `(L + ζ_x) dx` invariant for `L = (1/2) u_x^2`, and preserves
`jetEulerOp`. -/
theorem exists_besselHagen_divergenceLift_witness :
    ∃ (L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ)
      (P : Multiplicative ℝ → (ℝ × (Fin 1 → ℝ)) → ℝ)
      (M : MulAction (Multiplicative ℝ) (ℝ × (Fin 1 → ℝ)))
      (hP : ∀ g h p, P (h * g) p = P g p + P h (M.smul g p)),
      let _ := @besselHagenMulAction (Multiplicative ℝ) (ℝ × (Fin 1 → ℝ)) _ M P hP
      (∀ (g : Multiplicative ℝ) (u : ℝ → Fin 1 → ℝ) (ζ : ℝ → ℝ) (t : ℝ),
        ContDiffAt ℝ 1 u t → ContDiffAt ℝ 1 ζ t →
        let gval : ℝ := Multiplicative.toAdd g
        let v : ℝ → Fin 1 → ℝ := fun s _ ↦ u s 0 + gval * s
        let ζ_g : ℝ → ℝ := fun s ↦ ζ s - P g (s, u s)
        besselHagenLagrangian L (t, jetProlong 1 (fun r ↦ Fin.snoc (v r) (ζ_g r)) t) =
          besselHagenLagrangian L (t, jetProlong 1 (fun r ↦ Fin.snoc (u r) (ζ r)) t)) ∧
      (∀ (u : ℝ → Fin 1 → ℝ) (ζ : ℝ → ℝ) (t : ℝ),
        ContDiffAt ℝ 1 u t → ContDiffAt ℝ 1 ζ t →
        jetEulerOp (besselHagenLagrangian L) (fun r ↦ Fin.snoc (u r) (ζ r)) t 0 =
          jetEulerOp L u t 0 ∧
        jetEulerOp (besselHagenLagrangian L) (fun r ↦ Fin.snoc (u r) (ζ r)) t 1 = 0) := by
  let M : MulAction (Multiplicative ℝ) (ℝ × (Fin 1 → ℝ)) :=
    { smul := fun g p ↦ (p.1, fun _ ↦ p.2 0 + Multiplicative.toAdd g * p.1)
      one_smul := fun p ↦ by
        ext i
        · rfl
        · have hfin : i = 0 := Subsingleton.elim i 0
          subst hfin
          dsimp [HSMul.hSMul, SMul.smul]
          simp
      mul_smul := fun h g p ↦ by
        ext i
        · rfl
        · have hfin : i = 0 := Subsingleton.elim i 0
          subst hfin
          dsimp [HSMul.hSMul, SMul.smul]
          ring }
  let L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2 1 0) ^ 2
  let P : Multiplicative ℝ → (ℝ × (Fin 1 → ℝ)) → ℝ :=
    fun g p ↦ Multiplicative.toAdd g * p.2 0 + (1 / 2 : ℝ) * (Multiplicative.toAdd g) ^ 2 * p.1
  have hP : ∀ g h p, P (h * g) p = P g p + P h (M.smul g p) := fun g h p ↦ by
    dsimp only [P]
    have hm1 : (M.smul g p).1 = p.1 := rfl
    have hm2 : (M.smul g p).2 0 = p.2 0 + Multiplicative.toAdd g * p.1 := rfl
    rw [hm1, hm2, toAdd_mul]
    ring
  refine ⟨L, P, M, hP, ?_, ?_⟩
  · intro g u ζ t hu hζ
    let gval : ℝ := Multiplicative.toAdd g
    let v : ℝ → Fin 1 → ℝ := fun s _ ↦ u s 0 + gval * s
    let ζ_g : ℝ → ℝ := fun s ↦ ζ s - P g (s, u s)
    have hv : ContDiffAt ℝ 1 v t := by
      rw [contDiffAt_pi]
      intro _
      exact (contDiffAt_pi.1 hu 0).add (contDiffAt_const.mul contDiffAt_id)
    have hP_diff : DifferentiableAt ℝ (fun r ↦ P g (r, u r)) t :=
      (((contDiffAt_pi.1 hu 0).differentiableAt one_ne_zero).const_mul gval).add
        ((differentiableAt_id).const_mul ((1 / 2 : ℝ) * gval ^ 2))
    have hζg : ContDiffAt ℝ 1 ζ_g t :=
      hζ.sub ((contDiffAt_const.mul (contDiffAt_pi.1 hu 0)).add
        (contDiffAt_const.mul contDiffAt_id))
    have hu_d : HasDerivAt (fun r ↦ u r 0) (deriv (fun r ↦ u r 0) t) t :=
      ((contDiffAt_pi.1 hu 0).differentiableAt one_ne_zero).hasDerivAt
    have hP_d : deriv (fun r ↦ P g (r, u r)) t =
        gval * deriv (fun r ↦ u r 0) t + (1 / 2 : ℝ) * gval ^ 2 := by
      have hd := (hu_d.const_mul gval).add ((hasDerivAt_id t).const_mul ((1 / 2 : ℝ) * gval ^ 2))
      have hd' : HasDerivAt (fun r ↦ P g (r, u r))
          (gval * deriv (fun r ↦ u r 0) t + (1 / 2 : ℝ) * gval ^ 2) t := by
        convert hd using 1
        · ext r; rfl
        · ring
      exact hd'.deriv
    have hv1 : jetProlong 1 v t 1 0 = deriv (fun r ↦ u r 0) t + gval := by
      rw [jetProlong_one_coord_eq hv]
      have hd : HasDerivAt (fun r ↦ v r 0) (deriv (fun r ↦ u r 0) t + gval) t := by
        convert hu_d.add ((hasDerivAt_id t).const_mul gval) using 1
        · ext r; rfl
        · ring
      exact hd.deriv
    have hu1 : jetProlong 1 u t 1 0 = deriv (fun r ↦ u r 0) t :=
      jetProlong_one_coord_eq hu
    have hdiv : L (t, jetProlong 1 v t) * deriv (fun r ↦ r) t =
        L (t, jetProlong 1 u t) + deriv (fun r ↦ P g (r, u r)) t := by
      simp only [L, deriv_id'', mul_one, hv1, hu1, hP_d]
      ring
    simpa [deriv_id''] using besselHagenLagrangian_invariant_of_divergenceSymmetry L (P g)
      Prod.fst u v ζ ζ_g t hu hζ hv hζg differentiableAt_id hP_diff
      (Eventually.of_forall fun _ ↦ rfl) hdiv
  · intro u ζ t hu hζ
    have hL_cd : ContDiff ℝ ∞ L := by dsimp [L]; fun_prop
    have hL1 : ContDiffAt ℝ 1 L (t, jetProlong 1 u t) := hL_cd.contDiffAt.of_le (by simp)
    have hsnoc_cd : ContDiffAt ℝ 1 (fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (u r) (ζ r)) t := by
      rw [contDiffAt_pi]
      intro i
      refine Fin.lastCases ?_ (fun β ↦ ?_) i
      · exact hζ
      · simpa only [Fin.snoc_castSucc] using contDiffAt_pi.1 hu β
    refine ⟨jetEulerOp_besselHagenLagrangian_castSucc hu hζ hL1 0, ?_⟩
    exact jetEulerOp_besselHagenLagrangian_last hsnoc_cd (hL_cd.contDiffAt.of_le (by simp))



/-- **Sharpness witness 1 (Failure of symmetry breaks Noether conservation).** For the
explicitly time-dependent Lagrangian `L = (1/2) u_x^2 - x u`, `u(t) = -(1/6) t^3` solves
`jetEulerOp L u = 0` on `(0, 1)`, yet time translation fails the symmetry identity and
`noetherCurrent` is not constant on `(0, 1)`. -/
theorem exists_noetherCurrent_nonconst_without_symmetry :
    ∃ (L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ) (ξ : ℝ × (Fin 1 → ℝ) → ℝ)
      (φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ)) (u : ℝ → Fin 1 → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, jetEulerOp L u t 0 = 0) ∧
      (prolongVar L ξ φ u (1 / 2) +
        L (1 / 2, jetProlong 1 u (1 / 2)) * deriv (fun s ↦ ξ (s, u s)) (1 / 2) ≠ 0) ∧
      noetherCurrent L ξ φ 0 u (1 / 4) ≠ noetherCurrent L ξ φ 0 u (1 / 2) := by
  let L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2 1 0) ^ 2 - p.1 * (p.2 0 0)
  let ξ : ℝ × (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
  let φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ -(1 / 6 : ℝ) * t ^ 3
  have hcoord0 : ∀ t z, jetCoordDeriv L t z 0 0 = -t := fun t z ↦ by
    have h1 := ((hasFDerivAt_jet_sq_coord 1 0 z).const_mul (1 / 2 : ℝ)).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin 1 → ℝ) 0)).hasFDerivAt.const_mul t)
    have hL : (fun w ↦ L (t, w)) = (fun w ↦ (1 / 2 : ℝ) * (w 1 0) ^ 2) -
        fun w ↦ t * (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin 1 → ℝ) 0)) w) := rfl
    rw [jetCoordDeriv_def, hL, h1.fderiv]
    simp [jetBasis_apply]
  have hcoord1 : ∀ t z, jetCoordDeriv L t z 1 0 = z 1 0 := fun t z ↦ by
    have h1 := ((hasFDerivAt_jet_sq_coord 1 0 z).const_mul (1 / 2 : ℝ)).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin 1 → ℝ) 0)).hasFDerivAt.const_mul t)
    have hL : (fun w ↦ L (t, w)) = (fun w ↦ (1 / 2 : ℝ) * (w 1 0) ^ 2) -
        fun w ↦ t * (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin 1 → ℝ) 0)) w) := rfl
    rw [jetCoordDeriv_def, hL, h1.fderiv]
    simp [jetBasis_apply]
  have hcd : ContDiff ℝ 2 u := by rw [contDiff_pi]; intro _; fun_prop
  have hu1 : ∀ s, deriv (fun r ↦ u r 0) s = -(1 / 2 : ℝ) * s ^ 2 := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ -(1 / 6 : ℝ) * r ^ 3) (-(1 / 2 : ℝ) * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul (-(1 / 6 : ℝ)) using 1
      ring
    exact hd.deriv
  have hj1 : ∀ s, jetProlong 1 u s 1 0 = -(1 / 2 : ℝ) * s ^ 2 := fun s ↦ by
    rw [jetProlong_one_coord_eq (hcd.contDiffAt.of_le (by norm_num)), hu1 s]
  refine ⟨L, ξ, φ, u, ?_, ?_, ?_⟩
  · intro t _
    have h1_eq : (fun s ↦ jetCoordDeriv L s (jetProlong 1 u s) 1 0) =
        fun s ↦ -(1 / 2 : ℝ) * s ^ 2 := funext fun s ↦ by rw [hcoord1, hj1 s]
    rw [jetEulerOp_one, hcoord0, h1_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) (-t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    rw [hd.deriv]
    ring
  · have htime : jetTimeDeriv L (1 / 2) (jetProlong 1 u (1 / 2)) = -u (1 / 2) 0 := by
      rw [jetTimeDeriv_def]
      have hd : HasDerivAt (fun t ↦ L (t, jetProlong 1 u (1 / 2))) (-u (1 / 2) 0) (1 / 2) := by
        have h1 := (hasDerivAt_const (1 / 2 : ℝ)
          ((1 / 2 : ℝ) * (jetProlong 1 u (1 / 2) 1 0) ^ 2)).sub
          ((hasDerivAt_id (1 / 2 : ℝ)).mul_const (u (1 / 2) 0))
        convert h1 using 1
        · ext t; simp [L]
        · ring
      exact hd.deriv
    have hQ : (fun s ↦ jetChar ξ φ u s 0) = fun s ↦ (1 / 2 : ℝ) * s ^ 2 := funext fun s ↦ by
      simp [jetChar_def, ξ, φ, hu1 s]
    have hcoeff1 : jetProlongCoeff ξ φ u 1 (1 / 2) 0 = 0 := by
      rw [jetProlongCoeff_def, hQ, iteratedDeriv_one]
      have hd1 : deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (1 / 2) = 1 / 2 := by
        have h := ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (1 / 2 : ℝ)).deriv
        linarith
      have hd2 : iteratedDeriv (1 + 1) (fun r ↦ u r 0) (1 / 2) = -(1 / 2 : ℝ) := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        have hu1_eq : (fun r ↦ deriv (fun s ↦ u s 0) r) = fun r ↦ -(1 / 2 : ℝ) * r ^ 2 :=
          funext hu1
        change deriv (fun r ↦ deriv (fun s ↦ u s 0) r) (1 / 2) = -(1 / 2 : ℝ)
        rw [hu1_eq]
        have h := ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (-(1 / 2 : ℝ))).deriv
        linarith
      rw [hd1, hd2]
      simp [ξ]
    rw [prolongVar_def, htime, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Fin.val_zero, jetProlongCoeff_zero, Fin.val_one, ξ, φ,
      Pi.zero_apply, deriv_const', mul_zero, zero_mul, add_zero]
    rw [hcoeff1, zero_mul, add_zero]
    norm_num [u]
  · have hcur : ∀ t, noetherCurrent L ξ φ 0 u t = -(1 / 24 : ℝ) * t ^ 4 := fun t ↦ by
      rw [noetherCurrent_one, Fin.sum_univ_one, hcoord1, jetChar_def, hu1 t, hj1 t]
      simp only [Pi.zero_apply, L, ξ, φ, jetProlong_zero, hj1 t, u]
      ring
    rw [hcur, hcur]
    norm_num


/-- **Sharpness witness 2 (Necessity of differentiability of the gauge `B`).** For the free
particle `L = (1/2) u_x^2` along `u(t) = t` with time translation and step gauge
`B(t) = 1_{[1/2, ∞)}(t)`, the totalized derivative `deriv B t` vanishes everywhere on `(0, 1)`,
yet `noetherCurrent` jumps by `1` across `1 / 2`. -/
theorem exists_noetherCurrent_nonconst_without_differentiableAt_gauge :
    ∃ (L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ) (ξ : ℝ × (Fin 1 → ℝ) → ℝ)
      (φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ)) (B : ℝ → ℝ) (u : ℝ → Fin 1 → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, jetEulerOp L u t 0 = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        prolongVar L ξ φ u t + L (t, jetProlong 1 u t) * deriv (fun s ↦ ξ (s, u s)) t =
          deriv B t) ∧
      ¬ DifferentiableAt ℝ B (1 / 2) ∧
      noetherCurrent L ξ φ B u (1 / 4) ≠ noetherCurrent L ξ φ B u (3 / 4) := by
  let L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2 1 0) ^ 2
  let ξ : ℝ × (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
  let φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let B : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 0 else 1
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  have hcoord : ∀ t z k, jetCoordDeriv L t z k 0 = if k = 1 then z 1 0 else 0 := fun t z k ↦
    jetCoordDeriv_free_kinetic 1 k t z
  have hcd : ContDiff ℝ 1 u := by rw [contDiff_pi]; intro _; fun_prop
  have hu1 : ∀ t, jetProlong 1 u t 1 0 = 1 := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ u s 0) 1 t := hasDerivAt_id t
    rw [jetProlong_one_coord_eq hcd.contDiffAt, hd.deriv]
  have hnot_diff : ¬ DifferentiableAt ℝ B (1 / 2) := by
    intro hdiff
    have hcont : ContinuousAt B (1 / 2) := hdiff.continuousAt
    have hlim : Tendsto B (𝓝[<] (1 / 2 : ℝ)) (𝓝 (B (1 / 2))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto B (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
        have hlt : t < (1 / 2 : ℝ) := ht
        dsimp only [B]; exact (ite_eq_left_iff.2 (fun h ↦ absurd hlt h)).symm)
    have heq : (0 : ℝ) = B (1 / 2) := tendsto_nhds_unique h0 hlim
    simp [B] at heq
  have hdB : ∀ t, deriv B t = 0 := fun t ↦ by
    rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
    · have hev : B =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        have hlt' : s < (1 / 2 : ℝ) := hs
        dsimp only [B]; exact ite_eq_left_iff.2 (fun h ↦ absurd hlt' h)
      rw [hev.deriv_eq, deriv_const']
    · exact deriv_zero_of_not_differentiableAt hnot_diff
    · have hev : B =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        have hle' : (1 / 2 : ℝ) ≤ s := le_of_lt hs
        dsimp only [B]; exact ite_eq_right_iff.2 (fun h ↦ absurd h (not_lt.2 hle'))
      rw [hev.deriv_eq, deriv_const']
  refine ⟨L, ξ, φ, B, u, ?_, ?_, hnot_diff, ?_⟩
  · intro t _
    have h1_eq : (fun s ↦ jetCoordDeriv L s (jetProlong 1 u s) 1 0) = fun _ ↦ 1 :=
      funext fun s ↦ by rw [hcoord, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), hu1 s]
    rw [jetEulerOp_one, hcoord, h1_eq]
    simp
  · intro t _
    have htime : jetTimeDeriv L t (jetProlong 1 u t) = 0 := by simp [jetTimeDeriv_def, L]
    have hQ : (fun s ↦ jetChar ξ φ u s 0) = fun _ ↦ -1 := funext fun s ↦ by
      simp [jetChar_def, ξ, φ, u]
    have hcoeff1 : jetProlongCoeff ξ φ u 1 t 0 = 0 := by
      rw [jetProlongCoeff_def, hQ]
      simp [ξ, show (fun s ↦ u s 0) = id from rfl, iteratedDeriv_succ']
    rw [prolongVar_def, htime, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [hcoord, hcoeff1, ξ, hdB t]
  · have hcur : ∀ t, noetherCurrent L ξ φ B u t = B t + 1 / 2 := fun t ↦ by
      rw [noetherCurrent_one, Fin.sum_univ_one, hcoord, ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
        hu1, jetChar_def]
      simp only [L, ξ, φ, u, Pi.zero_apply, deriv_id'', mul_one, hu1, zero_sub]
      ring
    rw [hcur, hcur]
    norm_num [B]

end Witnesses

end Variational
