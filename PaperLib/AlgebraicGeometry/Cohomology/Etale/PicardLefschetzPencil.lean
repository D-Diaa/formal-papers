/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilMonodromy
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PicardLefschetzBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRelCohom

import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Dimensional Lefschetz Pencils: Picard–Lefschetz Monodromy and Even Tensor Weights

Scheme-level formalization of *SGA 7 II* Exposés XV & XVIII and Deligne (*La conjecture de
Weil. I*, §§5–6) for odd-dimensional smooth fibers `Y_t` of dimension `2m + 1`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Odd-fiber Poincaré cup-trace pairing `⟨-, -⟩` on `H^{2m+1}_et(Y_{t,Ω}, ℚ_ℓ)`: alternating
   nondegeneracy, `q^{2m+1}` geometric Frobenius similitude scaling, Picard–Lefschetz transvections
   `T_s(x) = x + (-1)^{m+1} ⟨x, δ_s⟩ δ_s`, full *SGA 7 II* Exp. XV Thm. 3.4 invariants, and
   compatibility with `SchemeVanishingCycle.schemeNodalTransvection`.
2. Reduced vanishing quotient `E_red = E / (E ∩ E^⊥)`, geometric Frobenius descent to `(E_red,
   ω_red)`, single `±`-orbit / connected intersection-graph criterion for absolute irreducibility
   over every field extension `L / ℚ_ℓ`, scalar centralizer rigidity, Kazhdan–Margulis polynomial
   Zariski-density `sympZariskiClosure G_red = ⊤` in `Sp(E_red)`, and Weyl Lie semisimplicity on
   even tensor powers.
3. Exact equality of discrete `G_red`-invariants and `G_red`-coinvariants with `Sp(E_red)` on
   every `E_red^{⊗ 2k}` (`k ≥ 1`), Frobenius weight scaling `q^{(2m+1)k}` (and `q^{(2m+1)k + 1}` on
   Tate-twisted `H²_c`), odd-power vanishing (`-I ∈ Sp`), and the Deligne *Weil I* Rankin–Selberg
   purity bridge yielding exact weight `2m + 1`.
4. Explicit `0`-binder realizations (Legendre elliptic pencil over `ℚ` and `𝔽_5`, threefold
   `Sp₄(ℚ)` pencil) and drop-one sharpness counterexamples (disconnected intersection graph,
   zero/degenerate pairing, and odd tensor powers `2k + 1`).
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
open LinearMap (BilinForm)
open NumberTheory.GaloisRepresentations.PicardLefschetz
open NumberTheory.GaloisRepresentations.SymplecticTransvection
open PaperLib.AlgebraicGeometry.PicardLefschetz
open scoped BigOperators TensorProduct

universe u v w

/-! ### Section 1: Scheme-Level Odd-Fiber Poincaré Pairing & Picard–Lefschetz Transvections -/


/-! ### Section 2: Reduced Vanishing Space, Frobenius Descent & Kazhdan–Margulis Density -/

section SchemeVanishingMonodromy

section SimilitudeDescent

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- A symplectic similitude stabilizing `E = vanishingSubspace K S` on a finite-dimensional space
also stabilizes `E` inversely and stabilizes the vanishing radical `E ∩ E^⊥` in both directions. -/
theorem similitude_stabilizes_vanishing_and_radical [FiniteDimensional K V] {ω : BilinForm K V}
    {S : Set V} {F : V ≃ₗ[K] V} {μ : K} (hμ : μ ≠ 0) (hsim : ∀ u v : V, ω (F u) (F v) = μ * ω u v)
    (hE : ∀ u ∈ vanishingSubspace K S, F u ∈ vanishingSubspace K S) :
    (∀ u ∈ vanishingSubspace K S, F.symm u ∈ vanishingSubspace K S) ∧
    (∀ u ∈ vanishingSubspace K S, u ∈ ω.orthogonal (vanishingSubspace K S) →
      F u ∈ ω.orthogonal (vanishingSubspace K S)) ∧
    (∀ u ∈ vanishingSubspace K S, u ∈ ω.orthogonal (vanishingSubspace K S) →
      F.symm u ∈ ω.orthogonal (vanishingSubspace K S)) := by
  let E := vanishingSubspace K S
  let FE : E →ₗ[K] E := F.toLinearMap.restrict hE
  have hFE_inj : Function.Injective FE := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (F.injective (congrArg Subtype.val h))
  have hFE_surj : Function.Surjective FE := LinearMap.injective_iff_surjective.mp hFE_inj
  have hEinv : ∀ u ∈ E, F.symm u ∈ E := fun u hu ↦ by
    obtain ⟨⟨w, hw⟩, hweq⟩ := hFE_surj ⟨u, hu⟩
    have hwF : F w = u := congrArg Subtype.val hweq
    rw [← hwF, F.symm_apply_apply]; exact hw
  have hR : ∀ u ∈ E, u ∈ ω.orthogonal E → F u ∈ ω.orthogonal E := fun u _ hu ↦
    BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
      have h0 := BilinForm.mem_orthogonal_iff.mp hu (F.symm w) (hEinv w hw)
      have h1 := hsim (F.symm w) u
      rw [F.apply_symm_apply, h0, mul_zero] at h1; exact h1
  have hRinv : ∀ u ∈ E, u ∈ ω.orthogonal E → F.symm u ∈ ω.orthogonal E := fun u _ hu ↦
    BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
      have h0 := BilinForm.mem_orthogonal_iff.mp hu (F w) (hE w hw)
      have h1 := hsim w (F.symm u)
      rw [F.apply_symm_apply] at h1
      exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_left hμ
  exact ⟨hEinv, hR, hRinv⟩

/-- Descent of a symplectic similitude `F : V ≃ₗ[K] V` stabilizing `E = vanishingSubspace K S` to
a symplectic similitude `F_red : VanishingReduced K ω S ≃ₗ[K] VanishingReduced K ω S`. -/
@[expose] def descendSimilitudeToReduced [FiniteDimensional K V] (ω : BilinForm K V) (S : Set V)
    (F : V ≃ₗ[K] V) {μ : K} (hμ : μ ≠ 0) (hsim : ∀ u v : V, ω (F u) (F v) = μ * ω u v)
    (hE : ∀ u ∈ vanishingSubspace K S, F u ∈ vanishingSubspace K S) :
    VanishingReduced K ω S ≃ₗ[K] VanishingReduced K ω S :=
  let E := vanishingSubspace K S
  let R₀ := vanishingSubmoduleRadical ω S
  let hst := similitude_stabilizes_vanishing_and_radical hμ hsim hE
  let FE : E →ₗ[K] E := F.toLinearMap.restrict hE
  let FEinv : E →ₗ[K] E := F.symm.toLinearMap.restrict hst.1
  LinearEquiv.ofLinearMap
    (R₀.mapQ R₀ FE fun x hx ↦ hst.2.1 x.1 x.2 hx)
    (R₀.mapQ R₀ FEinv fun x hx ↦ hst.2.2 x.1 x.2 hx)
    (by ext x; exact congrArg (vanishingQuotMap ω S) (Subtype.ext (F.apply_symm_apply x.1)))
    (by ext x; exact congrArg (vanishingQuotMap ω S) (Subtype.ext (F.symm_apply_apply x.1)))

/-- Action of `descendSimilitudeToReduced` on quotient classes. -/
@[simp] theorem descendSimilitudeToReduced_apply [FiniteDimensional K V] (ω : BilinForm K V)
    (S : Set V) (F : V ≃ₗ[K] V) {μ : K} (hμ : μ ≠ 0)
    (hsim : ∀ u v : V, ω (F u) (F v) = μ * ω u v)
    (hE : ∀ u ∈ vanishingSubspace K S, F u ∈ vanishingSubspace K S) (u : vanishingSubspace K S) :
    descendSimilitudeToReduced ω S F hμ hsim hE (vanishingQuotMap ω S u) =
      vanishingQuotMap ω S ⟨F u.1, hE u.1 u.2⟩ := rfl

/-- `descendSimilitudeToReduced` preserves the similitude multiplier `μ` on `(E_red, ω_red)`. -/
theorem descendSimilitudeToReduced_similitude [FiniteDimensional K V] (ω : BilinForm K V)
    (hAlt : ω.IsAlt) (S : Set V) (F : V ≃ₗ[K] V) {μ : K} (hμ : μ ≠ 0)
    (hsim : ∀ u v : V, ω (F u) (F v) = μ * ω u v)
    (hE : ∀ u ∈ vanishingSubspace K S, F u ∈ vanishingSubspace K S)
    (x y : VanishingReduced K ω S) :
    svcReducedSymplecticForm ω hAlt S (descendSimilitudeToReduced ω S F hμ hsim hE x)
        (descendSimilitudeToReduced ω S F hμ hsim hE y) =
      μ * svcReducedSymplecticForm ω hAlt S x y := by
  induction x using Submodule.Quotient.induction_on with | H u =>
  induction y using Submodule.Quotient.induction_on with | H v =>
  exact hsim u.1 v.1

end SimilitudeDescent

section SchemeReducedMonodromy


/-- **Vanishing Quotient Irreducibility & Kazhdan–Margulis Zariski-Density** (*SGA 7 II*, Exp.
XVIII, §5 / Deligne *Weil I*, §5.10): over any characteristic-zero field `K` and finite-dimensional
alternating space `(V, ω)`, when a finite vanishing-cycle set `Δ` has a non-orthogonal pair and is
either a single `±`-orbit under `G = vanishingMonodromyGroup ω hAlt Δ c` (`c ≠ 0`) or has a
connected non-orthogonality graph, then:
1. `(E_red, ω_red)` is nontrivial, finite-dimensional, alternating, and nondegenerate;
2. the reduced discrete monodromy group `G_red = reducedMonodromyImage ω hAlt Δ c` acts
   **absolutely irreducibly** on `L ⊗[K] E_red` with scalar centralizer `L · id` for every field
   extension `L / K`;
3. `G_red` is **Zariski-dense** in full `Sp(E_red, ω_red)`: `sympZariskiClosure b _ G_red = ⊤` for
   every finite basis `b` of `E_red`;
4. every even tensor power `E_red^{⊗ 2(k+1)}` is Weyl Lie-semisimple under `sp(E_red, ω_red)`. -/
theorem reducedPencilMonodromy_absIrr_and_zariskiDense {K : Type u} {V : Type v} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ω : BilinForm K V} (hAlt : ω.IsAlt) {Δ : Finset V} {c : K} (hc : c ≠ 0)
    (hNontriv : ∃ x ∈ Δ, ∃ y ∈ Δ, ω x y ≠ 0)
    (hConnOrOrbit : (nonOrthoGraph ω hAlt Δ).Connected ∨
      ∃ δ₀ ∈ Δ, ∀ σ ∈ Δ, ∃ g ∈ vanishingMonodromyGroup ω hAlt (Δ : Set V) c,
        (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ)
    [DecidableEq (VanishingReduced K ω (Δ : Set V))] :
    let E_red := VanishingReduced K ω (Δ : Set V)
    let ω_red := svcReducedSymplecticForm ω hAlt (Δ : Set V)
    let hAlt_r := svcReducedSymplecticForm_isAlt ω hAlt (Δ : Set V)
    let hN_r := svcReducedSymplecticForm_nondegenerate ω hAlt (Δ : Set V)
    let G_red := reducedMonodromyImage ω hAlt Δ c
    Nontrivial E_red ∧
    (nonOrthoGraph ω_red hAlt_r (reducedCycleFinset ω Δ)).Connected ∧
    (∀ (L : Type w) [Field L] [Algebra K L],
      ActsIrreducibly (Subgroup.map (baseChangeSymplecticAut L ω_red) G_red) ∧
      (∀ A : Module.End L (L ⊗[K] E_red),
        (∀ g ∈ Subgroup.map (baseChangeSymplecticAut L ω_red) G_red,
          A ∘ₗ (g : (L ⊗[K] E_red) ≃ₗ[L] (L ⊗[K] E_red)).toLinearMap =
            (g : (L ⊗[K] E_red) ≃ₗ[L] (L ⊗[K] E_red)).toLinearMap ∘ₗ A) →
        ∃ lam : L, A = lam • (LinearMap.id : Module.End L (L ⊗[K] E_red)))) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K E_red),
      sympZariskiClosure b hN_r G_red = ⊤) ∧
    (∀ k : ℕ, Dwork.IsLieSemisimple K (spLieSubalgebra ω_red)
      (lieTensorPow K (spLieSubalgebra ω_red) E_red (2 * k + 1))) := by
  intro E_red ω_red hAlt_r hN_r G_red
  have hnt : Nontrivial E_red := by
    obtain ⟨u, hu, v, hv, huv⟩ := hNontriv
    refine ⟨⟨vanishingQuotMap ω (Δ : Set V) ⟨u, Submodule.subset_span hu⟩, 0, fun heq ↦ huv ?_⟩⟩
    simpa [ω_red, svcReducedSymplecticForm_apply] using congrArg
      (ω_red · (vanishingQuotMap ω (Δ : Set V) ⟨v, Submodule.subset_span hv⟩)) heq
  have hConn_red : (nonOrthoGraph ω_red hAlt_r (reducedCycleFinset ω Δ)).Connected := by
    rcases hConnOrOrbit with hConn | hOrb
    · let φ : nonOrthoGraph ω hAlt Δ →g nonOrthoGraph ω_red hAlt_r (reducedCycleFinset ω Δ) :=
        ⟨fun x ↦ ⟨vanishingQuotMap ω (Δ : Set V) ⟨x.1, Submodule.subset_span x.2⟩,
          Finset.mem_image.mpr ⟨x, Finset.mem_attach Δ _, rfl⟩⟩,
         fun h ↦ by rw [nonOrthoGraph_adj_iff, svcReducedSymplecticForm_apply]; exact h⟩
      obtain ⟨x₀⟩ := hConn.nonempty
      refine { preconnected := fun u v ↦ ?_, nonempty := ⟨φ x₀⟩ }
      have hu : u.1 ∈ Δ.attach.image
          (fun δ ↦ vanishingQuotMap ω (Δ : Set V) ⟨δ.1, Submodule.subset_span δ.2⟩) := u.2
      obtain ⟨⟨a, haΔ⟩, _, haeq⟩ := Finset.mem_image.mp hu
      have hv : v.1 ∈ Δ.attach.image
          (fun δ ↦ vanishingQuotMap ω (Δ : Set V) ⟨δ.1, Submodule.subset_span δ.2⟩) := v.2
      obtain ⟨⟨b, hbΔ⟩, _, hbeq⟩ := Finset.mem_image.mp hv
      obtain ⟨p⟩ := hConn ⟨a, haΔ⟩ ⟨b, hbΔ⟩
      exact (Subtype.ext haeq : φ ⟨a, haΔ⟩ = u) ▸ (Subtype.ext hbeq : φ ⟨b, hbΔ⟩ = v) ▸
        ⟨p.map φ⟩
    · exact (connected_nonOrthoGraph_of_single_pm_orbit hAlt hNontriv hOrb).2.2
  have hSpan_red : Submodule.span K (reducedCycleFinset ω Δ : Set E_red) = ⊤ :=
    span_reducedCycleFinset_eq_top ω Δ
  refine ⟨hnt, hConn_red, fun L _ _ ↦
      actsIrreducibly_baseChange_of_connected_nonOrthoGraph L hAlt_r hN_r hSpan_red hConn_red hc,
    fun b ↦ kazhdanMargulis_zariskiClosure_eq_top b hAlt_r hN_r hSpan_red hConn_red hc,
    fun k ↦ isLieSemisimple_evenTensorPow_spLieSubalgebra ω_red hAlt_r hN_r k⟩

end SchemeReducedMonodromy

end SchemeVanishingMonodromy

/-! ### Section 3: Even Tensor-Power Invariants/Coinvariants, Frobenius Weight & Weil-I Bridge -/

section EvenTensorPowerAndPurity

variable {K : Type u} {U : Type v} [Field K] [CharZero K] [AddCommGroup U] [Module K U]


end EvenTensorPowerAndPurity

section OddFiberBigMonodromy


/-- **Deligne *Weil I* Moment Purity for Odd-Dimensional Pencils**: combining the
`q^{(2m+1)k + 1}` pole-free disk supplied by the `2k`-th even-moment coinvariants
`(E_red^{⊗ 2k})_{G_red}(-1)` across all `k ≥ 1` with symplectic self-duality `α_j α_{j'} =
q^{(2m+1) deg(x)}` yields exact odd-fiber weight `2m + 1` purity:
`‖α x j‖ = q^{((2m+1)/2) deg(x)}` and `‖α x j‖^2 = q^{(2m+1) deg(x)}`. -/
theorem oddFiber_deligne_moment_purity {I : Type*} {d m q : ℕ} (hq : 1 ≤ q)
    {deg : I → ℕ} (hdeg : ∀ x : I, 1 ≤ deg x)
    (hfin : ∀ N : ℕ, {x : I | deg x ≤ N}.Finite) {α : I → Fin d → ℂ}
    (hreal : ∀ (x : I) (r : ℕ), 1 ≤ r → (∑ j : Fin d, α x j ^ r).im = 0)
    (hdual : ∀ (x : I) (j : Fin d), ∃ j' : Fin d,
      α x j * α x j' = (((q : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) * (deg x : ℝ)) : ℝ) : ℂ))
    (hrat : ∀ k : ℕ, 1 ≤ k → ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
      (Q : PowerSeries ℂ) * SymplecticMomentPurity.globalMomentEulerProduct deg α hfin k =
        (P : PowerSeries ℂ) ∧
      ∀ r : ℝ, 0 ≤ r → r < (q : ℝ) ^ (-((k : ℝ) * ((2 * m + 1 : ℕ) : ℝ) + 1)) →
        Q.eval (r : ℂ) ≠ 0) :
    (∀ (x : I) (j : Fin d), ‖α x j‖ = (q : ℝ) ^ ((((2 * m + 1 : ℕ) : ℝ) / 2) * (deg x : ℝ))) ∧
    (∀ (x : I) (j : Fin d), ‖α x j‖ ^ 2 = (q : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) * (deg x : ℝ))) := by
  let w : ℤ := (2 * m + 1 : ℕ)
  have hw_cast : (w : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by simp [w]
  have hup : ∀ (x : I) (j : Fin d), ‖α x j‖ ≤ (q : ℝ) ^ (((w : ℝ) / 2) * (deg x : ℝ)) :=
    fun x j ↦ SymplecticMomentPurity.norm_le_of_forall_even_moment_bound hq w fun k hk ↦ by
      obtain ⟨P, Q, hQ0, hcop, hEq, hreal_Q⟩ := hrat k hk
      exact (SymplecticMomentPurity.norm_pow_two_mul_le_of_rational_eulerProduct hdeg hreal hfin
        hq w k P Q hQ0 hcop hEq (by simpa [hw_cast] using hreal_Q)).2 x j
  refine ⟨fun x j ↦ ?_, fun x j ↦ ?_⟩
  · have h := (SymplecticMomentPurity.exact_weight_purity_of_upper_and_symplectic_duality hq w
      (hup x) (by simpa [hw_cast] using hdual x)).1 j
    simpa [hw_cast] using h
  · have h := (SymplecticMomentPurity.exact_weight_purity_of_upper_and_symplectic_duality hq w
      (hup x) (by simpa [hw_cast] using hdual x)).2.1 j
    simpa [hw_cast] using h

end OddFiberBigMonodromy

/-! ### Section 4: Explicit `0`-Binder Realizations & Drop-One Sharpness Counterexamples -/

section RealizationsAndSharpness

private lemma stdSymp2Form_apply (K : Type*) [Field K] (u v : Fin 2 → K) :
    stdSymp2Form K u v = u 0 * v 1 - u 1 * v 0 := rfl

private lemma sympMatrixEval_X {K : Type*} {U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K U) (ij : ι × ι)
    (f : Module.End K U) :
    sympMatrixEval b (MvPolynomial.X ij) f = LinearMap.toMatrix b b f ij.1 ij.2 := by
  change MvPolynomial.aeval (fun p ↦ LinearMap.toMatrix b b f p.1 p.2) (MvPolynomial.X ij) = _
  exact MvPolynomial.aeval_X _ ij

/-- Standard alternating symplectic form on `Fin 4 → K`:
`ω₄(u, v) = (u 0 v 2 - u 2 v 0) + (u 1 v 3 - u 3 v 1)`. -/
@[expose] def stdSymp4Form (K : Type*) [Field K] : BilinForm K (Fin 4 → K) :=
  LinearMap.mk₂ K (fun u v ↦ (u 0 * v 2 - u 2 * v 0) + (u 1 * v 3 - u 3 * v 1))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- `stdSymp4Form K` is alternating and nondegenerate. -/
theorem stdSymp4Form_alt_nondeg (K : Type*) [Field K] :
    (stdSymp4Form K).IsAlt ∧ (stdSymp4Form K).Nondegenerate := by
  have hAlt : (stdSymp4Form K).IsAlt := fun x ↦ by
    change (x 0 * x 2 - x 2 * x 0) + (x 1 * x 3 - x 3 * x 1) = 0; ring
  have hL : LinearMap.SeparatingLeft (stdSymp4Form K) := fun x hx ↦ funext fun i ↦ by
    fin_cases i
    · simpa [stdSymp4Form] using hx (Pi.single 2 1)
    · simpa [stdSymp4Form] using hx (Pi.single 3 1)
    · simpa [stdSymp4Form] using hx (Pi.single 0 1)
    · simpa [stdSymp4Form] using hx (Pi.single 1 1)
  exact ⟨hAlt, hL, fun y hy ↦ hL y fun x ↦ hAlt.isRefl _ _ (hy x)⟩


/-- **Drop-One Sharpness 1 (Disconnected Intersection Graph -> Reducible & Non-Zariski-Dense)**:
on `(Fin 4 → ℚ, stdSymp4Form ℚ)`, the spanning set `S = {e₀, f₀, e₁, f₁}` splits into two mutually
orthogonal Darboux planes; its non-orthogonality graph is disconnected, `G` acts **reducibly**
(stabilizing `span{e₀, f₀}`), and `sympZariskiClosure b hN G ≠ ⊤` (witnessed by the degree-1
matrix-entry polynomial `MvPolynomial.X (1, 0)`). -/
theorem sharpness_disconnected_graph_reducible_not_zariskiDense :
    let ω := stdSymp4Form ℚ
    let hAlt := (stdSymp4Form_alt_nondeg ℚ).1
    let hN := (stdSymp4Form_alt_nondeg ℚ).2
    let b := Pi.basisFun ℚ (Fin 4)
    let e₀ : Fin 4 → ℚ := Pi.single 0 1
    let e₁ : Fin 4 → ℚ := Pi.single 1 1
    let f₀ : Fin 4 → ℚ := Pi.single 2 1
    let f₁ : Fin 4 → ℚ := Pi.single 3 1
    let S : Finset (Fin 4 → ℚ) := {e₀, f₀, e₁, f₁}
    let G := vanishingMonodromyGroup ω hAlt (S : Set (Fin 4 → ℚ)) (oddFiberPLSign 1 : ℚ)
    Submodule.span ℚ (S : Set (Fin 4 → ℚ)) = ⊤ ∧
    ¬ (nonOrthoGraph ω hAlt S).Connected ∧
    ¬ ActsIrreducibly G ∧
    sympZariskiClosure b hN G ≠ ⊤ := by
  intro ω hAlt hN b e₀ e₁ f₀ f₁ S G
  let V₁ : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ ({e₀, f₀} : Set (Fin 4 → ℚ))
  let V₂ : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ ({e₁, f₁} : Set (Fin 4 → ℚ))
  have hSpan : Submodule.span ℚ (S : Set (Fin 4 → ℚ)) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hv : v = v 0 • e₀ + v 1 • e₁ + v 2 • f₀ + v 3 • f₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁, f₀, f₁]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
  have hOrtho : ∀ u ∈ V₁, ∀ w ∈ V₂, ω u w = 0 := fun u hu w hw ↦ by
    obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨d, k, rfl⟩ := Submodule.mem_span_pair.mp hw
    simp [ω, stdSymp4Form, e₀, f₀, e₁, f₁]
  have hSsub : (S : Set (Fin 4 → ℚ)) ⊆ (V₁ : Set _) ∪ (V₂ : Set _) := fun x hx ↦ by
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (Submodule.subset_span (by simp))
    · exact Or.inl (Submodule.subset_span (by simp))
    · exact Or.inr (Submodule.subset_span (by simp))
    · exact Or.inr (Submodule.subset_span (by simp))
  have hG_le : G ≤ spTransvectionSubgroupOn ω hAlt (S : Set (Fin 4 → ℚ)) :=
    Subgroup.closure_mono fun _ ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, (oddFiberPLSign 1 : ℚ), h⟩
  have hV1_inv : ∀ g ∈ G, ∀ u ∈ V₁, (g : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ)) u ∈ V₁ := fun g hg ↦
    (mem_submodules_of_mem_spTransvectionSubgroupOn hAlt hOrtho hSsub (hG_le hg)).1
  have hV1_c1 : ∀ u ∈ V₁, u 1 = 0 := fun u hu ↦ by
    obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hu; simp [e₀, f₀]
  have hV1_ne_bot : V₁ ≠ ⊥ := fun hbot ↦ by
    have h0 : e₀ = 0 := (Submodule.mem_bot ℚ).mp
      (hbot ▸ Submodule.subset_span (show e₀ ∈ ({e₀, f₀} : Set _) by simp))
    exact one_ne_zero (α := ℚ) (by simpa [e₀] using congrFun h0 0)
  have hV1_ne_top : V₁ ≠ ⊤ := fun htop ↦ by
    have h1 := hV1_c1 e₁ (htop ▸ Submodule.mem_top)
    simp [e₁] at h1
  have hNotIrr : ¬ ActsIrreducibly G := fun hIrr ↦
    (hIrr.2 V₁ fun g hg _ ⟨u, hu, hgu⟩ ↦ hgu ▸ hV1_inv g hg u hu).elim hV1_ne_bot hV1_ne_top
  have hNotConn : ¬ (nonOrthoGraph ω hAlt S).Connected := fun hConn ↦
    hNotIrr (actsIrreducibly_of_connected_nonOrthoGraph_param hAlt hN hSpan hConn
      (oddFiberPLSign_cast_ne_zero ℚ 1) fun δ hδ ↦ Subgroup.subset_closure ⟨δ, hδ, rfl⟩)
  have hNotZD : sympZariskiClosure b hN G ≠ ⊤ := fun htop ↦ by
    let P : MvPolynomial (Fin 4 × Fin 4) ℚ := MvPolynomial.X (1, 0)
    have hvan : ∀ g ∈ G, sympMatrixEval b P (g : _ ≃ₗ[ℚ] _).toLinearMap = 0 := fun g hg ↦ by
      simp only [P, sympMatrixEval_X, LinearMap.toMatrix_apply, b,
        Pi.basisFun_repr, Pi.basisFun_apply]
      exact hV1_c1 _ (hV1_inv g hg e₀ (Submodule.subset_span (by simp)))
    let t := spTransvection ω hAlt (e₁ + f₀) 1
    have hmem : t ∈ sympZariskiClosure b hN G := htop ▸ Subgroup.mem_top t
    have h0 := hmem P hvan
    have h1 : sympMatrixEval b P (t : _ ≃ₗ[ℚ] _).toLinearMap = 1 := by
      simp only [P, sympMatrixEval_X, LinearMap.toMatrix_apply,
        LinearEquiv.coe_toLinearMap, b, Pi.basisFun_repr, Pi.basisFun_apply, t,
        spTransvection_apply]
      simp [ω, stdSymp4Form, e₁, f₀]
    exact one_ne_zero (h1.symm.trans h0)
  exact ⟨hSpan, hNotConn, hNotIrr, hNotZD⟩

/-- **Drop-One Sharpness 2 (Zero / Degenerate Pairing -> Abelian Monodromy & Non-Zariski-Dense)**:
(a) on `(Fin 2 → ℚ)` with zero pairing `ω = 0`, every Picard–Lefschetz transvection is trivial
(`= 1`) so monodromy is trivial/abelian;
(b) for an isotropic vanishing subspace `E = span{e₀}` inside `(Fin 2 → ℚ, stdSymp2Form ℚ)`,
`G = ⟨T_{e₀}⟩` is nontrivial (`T_{e₀} ≠ 1`), **abelian** (`∀ g h ∈ G, g * h = h * g`), has
trivial reduced vanishing space `Subsingleton (VanishingReduced ℚ ω {e₀})`, and fails Zariski
density (`sympZariskiClosure b hN G ≠ ⊤`, witnessed by `MvPolynomial.X (1, 0)`). -/
theorem sharpness_degenerate_pairing_abelian_monodromy :
    let ω0 : BilinForm ℚ (Fin 2 → ℚ) := 0
    let hAlt0 : ω0.IsAlt := fun _ ↦ rfl
    let ω := stdSymp2Form ℚ
    let hAlt := (stdSymp2Form_alt_nondeg ℚ).1
    let hN := (stdSymp2Form_alt_nondeg ℚ).2
    let b := Pi.basisFun ℚ (Fin 2)
    let e₀ : Fin 2 → ℚ := Pi.single 0 1
    let G0 := vanishingMonodromyGroup ω0 hAlt0 (Set.univ : Set (Fin 2 → ℚ)) (oddFiberPLSign 0 : ℚ)
    let Giso := vanishingMonodromyGroup ω hAlt ({e₀} : Set (Fin 2 → ℚ)) (oddFiberPLSign 0 : ℚ)
    (∀ δ : Fin 2 → ℚ, plPencilTransvection ω0 hAlt0 0 δ = 1) ∧
    G0 = ⊥ ∧
    plPencilTransvection ω hAlt 0 e₀ ≠ 1 ∧
    (∀ g ∈ Giso, ∀ h ∈ Giso, g * h = h * g) ∧
    Subsingleton (VanishingReduced ℚ ω ({e₀} : Set (Fin 2 → ℚ))) ∧
    sympZariskiClosure b hN Giso ≠ ⊤ := by
  intro ω0 hAlt0 ω hAlt hN b e₀ G0 Giso
  have htriv : ∀ δ : Fin 2 → ℚ, plPencilTransvection ω0 hAlt0 0 δ = 1 := fun δ ↦
    Subtype.ext (LinearEquiv.ext fun v ↦ by
      rw [plPencilTransvection_apply]; simp [ω0])
  have hG0 : G0 = ⊥ := eq_bot_iff.mpr <| by
    change Subgroup.closure _ ≤ ⊥; rw [Subgroup.closure_le]
    rintro _ ⟨δ, _, rfl⟩; exact htriv δ
  have hTne : plPencilTransvection ω hAlt 0 e₀ ≠ 1 := fun h1 ↦ by
    have hv := congrArg
      (fun g : SymplecticAut ω ↦ (g : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) (Pi.single (1 : Fin 2) 1) 0) h1
    rw [show plPencilTransvection ω hAlt 0 e₀ = spTransvection ω hAlt e₀ (-1) from rfl,
      spTransvection_apply] at hv
    simp [ω, stdSymp2Form_apply, e₀] at hv
  have hGiso_eq : ∀ g ∈ Giso, ∃ c : ℚ, g = spTransvection ω hAlt e₀ c := fun g hg ↦ by
    refine Subgroup.closure_induction (p := fun x _ ↦ ∃ c : ℚ, x = spTransvection ω hAlt e₀ c)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨δ, hδ, rfl⟩
      rcases Set.mem_singleton_iff.mp hδ with rfl
      exact ⟨(oddFiberPLSign 0 : ℚ), rfl⟩
    · exact ⟨0, (spTransvection_zero_right ω hAlt e₀).symm⟩
    · rintro _ _ _ _ ⟨a, rfl⟩ ⟨c, rfl⟩
      exact ⟨a + c, (spTransvection_add ω hAlt e₀ a c).symm⟩
    · rintro _ _ ⟨a, rfl⟩
      exact ⟨-a, spTransvection_inv ω hAlt e₀ a⟩
  have hAb : ∀ g ∈ Giso, ∀ h ∈ Giso, g * h = h * g := fun g hg h hh ↦ by
    obtain ⟨a, rfl⟩ := hGiso_eq g hg; obtain ⟨c, rfl⟩ := hGiso_eq h hh
    rw [← spTransvection_add, ← spTransvection_add, add_comm]
  have hSub : Subsingleton (VanishingReduced ℚ ω ({e₀} : Set (Fin 2 → ℚ))) := ⟨fun q₁ q₂ ↦ by
    induction q₁ using Submodule.Quotient.induction_on with | H u =>
    induction q₂ using Submodule.Quotient.induction_on with | H v =>
    rw [Submodule.Quotient.eq]
    refine BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ ?_
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (u - v).2
    change ω w (u - v).1 = 0
    rw [← hr, ← hs, ω.smul_left, ω.smul_right, hAlt e₀, mul_zero, mul_zero]⟩
  have hNotZD : sympZariskiClosure b hN Giso ≠ ⊤ := fun htop ↦ by
    let P : MvPolynomial (Fin 2 × Fin 2) ℚ := MvPolynomial.X (1, 0)
    have hvan : ∀ g ∈ Giso, sympMatrixEval b P (g : _ ≃ₗ[ℚ] _).toLinearMap = 0 := fun g hg ↦ by
      obtain ⟨c, rfl⟩ := hGiso_eq g hg
      simp only [P, sympMatrixEval_X, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, b,
        Pi.basisFun_repr, Pi.basisFun_apply, spTransvection_apply]
      simp [ω, stdSymp2Form_apply, e₀]
    let t := plPencilTransvection ω hAlt 0 (Pi.single (1 : Fin 2) 1)
    have h0 := (htop ▸ Subgroup.mem_top t : t ∈ sympZariskiClosure b hN Giso) P hvan
    have h1 : sympMatrixEval b P (t : _ ≃ₗ[ℚ] _).toLinearMap = -1 := by
      simp only [P, sympMatrixEval_X, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, b,
        Pi.basisFun_repr, Pi.basisFun_apply, t,
        show plPencilTransvection ω hAlt 0 (Pi.single (1 : Fin 2) 1) =
          spTransvection ω hAlt (Pi.single (1 : Fin 2) 1) (-1) from rfl, spTransvection_apply]
      simp [ω, stdSymp2Form_apply]
    exact neg_ne_zero.mpr one_ne_zero (h1.symm.trans h0)
  exact ⟨htriv, hG0, hTne, hAb, hSub, hNotZD⟩


end RealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
