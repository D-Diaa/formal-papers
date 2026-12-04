/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.NeumannSchrodinger.Basic
public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.MeasureTheory.Function.Lp.Star

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Neumann Schrödinger Resolvents, Conjugation Symmetry, and Sobolev Lift

Develops pointwise conjugation symmetry on `ComplexW12 μ Ω` and `neumannSchrodingerOp`,
together with the shifted resolvent $R_q(\lambda) = (A_q + \lambda I)^{-1}$ on
$L^2(\Omega; \mathbb{C})$, its weak $W^{1,2}(\Omega; \mathbb{C})$ lift satisfying the
variational PDE identity, adjoint conjugation, operator-norm bounds, first and second resolvent
identities, operator-norm analyticity, and the derivative $R_q'(\lambda) = -R_q(\lambda)^2$.

## Main declarations

- `MagneticSchrodinger.ComplexW12.conjW12`: pointwise complex conjugation on `ComplexW12 μ Ω`,
  compatible with `toLp` and `complexGradientForm`.
- `TauCeti.PDE.neumannSchrodingerOp_star_mem_domain`, `TauCeti.PDE.neumannSchrodingerOp_star_apply`:
  conjugation invariance of `neumannSchrodingerOp`.
- `TauCeti.PDE.neumannSchrodingerResolvent`, `TauCeti.PDE.neumannSchrodingerResolventW12`:
  the shifted resolvent $(A_q + \lambda I)^{-1}$ on $L^2(\Omega; \mathbb{C})$ and its weak
  $W^{1,2}(\Omega; \mathbb{C})$ lift with variational identity, resolvent identities, analyticity,
  and frequency derivative.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace LinearPMap Topology

namespace MagneticSchrodinger.ComplexW12

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Pointwise complex conjugation on `ComplexW12 μ Ω`, negating the imaginary component. -/
@[expose] def conjW12 (u : ComplexW12 μ Ω) : ComplexW12 μ Ω := ofPair u.re (-u.im)

/-- Definitional expansion of `conjW12`. -/
theorem conjW12_def (u : ComplexW12 μ Ω) : conjW12 u = ofPair u.re (-u.im) := rfl

@[simp, grind =]
theorem re_conjW12 (u : ComplexW12 μ Ω) : (conjW12 u).re = u.re := by
  rw [conjW12_def, re_ofPair]

@[simp, grind =]
theorem im_conjW12 (u : ComplexW12 μ Ω) : (conjW12 u).im = -u.im := by
  rw [conjW12_def, im_ofPair]

@[simp]
theorem conjW12_conjW12 (u : ComplexW12 μ Ω) : conjW12 (conjW12 u) = u := by
  apply ext_re_im <;> simp

@[simp]
theorem conjW12_add (u v : ComplexW12 μ Ω) : conjW12 (u + v) = conjW12 u + conjW12 v := by
  apply ext_re_im
  · simp
  · simp [neg_add_rev]; abel

@[simp]
theorem conjW12_smul (c : ℂ) (u : ComplexW12 μ Ω) :
    conjW12 (c • u) = conj c • conjW12 u := by
  apply ext_re_im
  · simp [Complex.conj_re, Complex.conj_im]
  · simp [Complex.conj_re, Complex.conj_im]; abel

private theorem value_neg_ae (w : TauCeti.W1p μ Ω 2) :
    TauCeti.W1p.value (-w) =ᵐ[μ.restrict Ω] fun x ↦ -TauCeti.W1p.value w x := by
  have h : TauCeti.W1p.value (-w) = -TauCeti.W1p.value w := by
    rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
  rw [h]
  exact Lp.coeFn_neg (TauCeti.W1p.value w)

/-- Compatibility between `conjW12` on `ComplexW12 μ Ω` and `star` on `Lp ℂ 2 (μ.restrict Ω)`. -/
@[simp, grind =]
theorem toLp_conjW12 (u : ComplexW12 μ Ω) : toLp (conjW12 u) = star (toLp u) := by
  refine Lp.ext ?_
  filter_upwards [toLp_apply_ae (conjW12 u), Lp.coeFn_star (toLp u), toLp_apply_ae u,
    value_neg_ae u.im] with x h1 hs h2 hn
  rw [h1, hs, Pi.star_apply, h2, rePart_apply, imPart_apply, re_conjW12, im_conjW12, hn]
  simp only [rePart_apply, imPart_apply]
  change (TauCeti.W1p.value u.re x : ℂ) + Complex.I * ((-TauCeti.W1p.value u.im x : ℝ) : ℂ) =
    star ((TauCeti.W1p.value u.re x : ℂ) + Complex.I * (TauCeti.W1p.value u.im x : ℂ))
  simp only [Complex.ofReal_neg, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- Gradient sesquilinear form reverses arguments under `conjW12`. -/
theorem complexGradientForm_conjW12 (u v : ComplexW12 μ Ω) :
    complexGradientForm μ Ω (conjW12 u) (conjW12 v) = complexGradientForm μ Ω v u := by
  have h1 : reGrad (conjW12 u) = reGrad u := by rw [reGrad_apply, reGrad_apply, re_conjW12]
  have h2 : imGrad (conjW12 u) = -imGrad u := by
    rw [imGrad_apply, imGrad_apply, im_conjW12, TauCeti.W1p.gradient_neg]
  have h3 : reGrad (conjW12 v) = reGrad v := by rw [reGrad_apply, reGrad_apply, re_conjW12]
  have h4 : imGrad (conjW12 v) = -imGrad v := by
    rw [imGrad_apply, imGrad_apply, im_conjW12, TauCeti.W1p.gradient_neg]
  rw [complexGradientForm_eq_grad_inner, complexGradientForm_eq_grad_inner, h1, h2, h3, h4]
  simp only [inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
  apply Complex.ext <;> simp; ring

end Conjugation

end MagneticSchrodinger.ComplexW12

namespace TauCeti.PDE

open MagneticSchrodinger

section ConjugationAndStar

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (Ω : Opens E)

/-- Reversing property of pointwise `star` for the `L²(Ω; ℂ)` inner product. -/
theorem inner_star_star_lp (u v : Lp ℂ 2 (μ.restrict Ω)) :
    ⟪star u, star v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply, RCLike.inner_apply, RCLike.inner_apply]
  simp only [Complex.star_def, Complex.conj_conj]; ring

/-- Swapping `star` across a complex `L²(Ω; ℂ)` inner product. -/
theorem star_inner_star_left_lp (u v : Lp ℂ 2 (μ.restrict Ω)) :
    star ⟪star u, v⟫_ℂ = ⟪u, star v⟫_ℂ := by
  have h := congrArg star (inner_star_star_lp μ Ω u (star v))
  simpa only [star_star, Complex.star_def, inner_conj_symm] using h

/-- Real-valued potential multiplication commutes with pointwise `star` on `L²(Ω; ℂ)`. -/
@[simp, grind =]
theorem complexPotentialMulL2_star (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (f : Lp ℂ 2 (μ.restrict Ω)) :
    complexPotentialMulL2 μ Ω q hq (star f) = star (complexPotentialMulL2 μ Ω q hq f) := by
  refine Lp.ext ?_
  filter_upwards [complexPotentialMulL2_apply_ae μ Ω hq (star f),
    Lp.coeFn_star (complexPotentialMulL2 μ Ω q hq f),
    complexPotentialMulL2_apply_ae μ Ω hq f, Lp.coeFn_star f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.star_apply, h3, h4, Pi.star_apply]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal]

end ConjugationAndStar

section ConjugationAndForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- `neumannSchrodingerForm` reverses arguments under `ComplexW12.conjW12`. -/
theorem neumannSchrodingerForm_conjW12 (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u v : ComplexW12 μ Ω) :
    neumannSchrodingerForm μ Ω q hq (ComplexW12.conjW12 u) (ComplexW12.conjW12 v) =
      neumannSchrodingerForm μ Ω q hq v u := by
  rw [neumannSchrodingerForm_apply, neumannSchrodingerForm_apply,
    ComplexW12.complexGradientForm_conjW12, ComplexW12.toLp_conjW12, ComplexW12.toLp_conjW12,
    complexPotentialMulL2_star, inner_star_star_lp]
  congr 1
  exact isSymmetric_complexPotentialMulL2 μ Ω hq (ComplexW12.toLp v) (ComplexW12.toLp u)

/-- Conjugation symmetry of `neumannSchrodingerForm` in its second argument. -/
theorem neumannSchrodingerForm_conjW12_right (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u v : ComplexW12 μ Ω) :
    neumannSchrodingerForm μ Ω q hq u (ComplexW12.conjW12 v) =
      star (neumannSchrodingerForm μ Ω q hq (ComplexW12.conjW12 u) v) := by
  have h : neumannSchrodingerForm μ Ω q hq (ComplexW12.conjW12 (ComplexW12.conjW12 u))
      (ComplexW12.conjW12 v) =
      neumannSchrodingerForm μ Ω q hq v (ComplexW12.conjW12 u) :=
    neumannSchrodingerForm_conjW12 μ Ω q hq (ComplexW12.conjW12 u) v
  rw [ComplexW12.conjW12_conjW12, ← neumannSchrodingerForm_herm μ Ω q hq (ComplexW12.conjW12 u) v]
    at h
  simpa [Complex.star_def] using h

variable [FiniteDimensional ℝ E]

private lemma eq_zero_of_forall_toLp_inner_eq_zero {f : Lp ℂ 2 (μ.restrict Ω)}
    (hf : ∀ v : ComplexW12 μ Ω, ⟪ComplexW12.toLp v, f⟫_ℂ = 0) : f = 0 :=
  inner_self_eq_zero.mp <| Set.mem_singleton_iff.mp <| closure_minimal
    (by rintro _ ⟨v, rfl⟩; exact hf v)
    (isClosed_singleton.preimage (continuous_id.inner continuous_const))
    (ComplexW12.denseRange_toLp f)

/-- Pointwise complex conjugation preserves `dom(neumannSchrodingerOp)`. -/
theorem neumannSchrodingerOp_star_mem_domain (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {u : Lp ℂ 2 (μ.restrict Ω)} (hu : u ∈ (neumannSchrodingerOp μ Ω q hq).domain) :
    star u ∈ (neumannSchrodingerOp μ Ω q hq).domain := by
  rw [mem_neumannSchrodingerOp_domain_iff] at hu ⊢
  obtain ⟨x, rfl, f, hf⟩ := hu
  refine ⟨ComplexW12.conjW12 x, ComplexW12.toLp_conjW12 x, star f, fun v ↦ ?_⟩
  rw [neumannSchrodingerForm_conjW12_right, hf (ComplexW12.conjW12 v), ComplexW12.toLp_conjW12,
    star_inner_star_left_lp]

/-- `neumannSchrodingerOp` commutes with pointwise conjugation `star`. -/
theorem neumannSchrodingerOp_star_apply (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (u : (neumannSchrodingerOp μ Ω q hq).domain) :
    neumannSchrodingerOp μ Ω q hq
        ⟨star (u : Lp ℂ 2 (μ.restrict Ω)), neumannSchrodingerOp_star_mem_domain μ Ω q hq u.2⟩ =
      star (neumannSchrodingerOp μ Ω q hq u) := by
  obtain ⟨x, hx, -, -⟩ := (mem_neumannSchrodingerOp_domain_iff μ Ω q hq _).mp u.2
  refine sub_eq_zero.mp (eq_zero_of_forall_toLp_inner_eq_zero μ Ω fun v ↦ ?_)
  have hx_star : ComplexW12.toLp (ComplexW12.conjW12 x) = star (u : Lp ℂ 2 (μ.restrict Ω)) := by
    rw [ComplexW12.toLp_conjW12, hx]
  rw [inner_sub_right,
    inner_neumannSchrodingerOp_apply μ Ω q hq _ hx_star v,
    neumannSchrodingerForm_conjW12_right,
    ← inner_neumannSchrodingerOp_apply μ Ω q hq u hx (ComplexW12.conjW12 v),
    ComplexW12.toLp_conjW12, star_inner_star_left_lp, sub_self]

end ConjugationAndForm

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- The shifted Neumann Schrödinger resolvent $R_q(\lambda) = (A_q + \lambda I)^{-1}$ on
$L^2(\Omega; \mathbb{C})$, meaningful whenever `-\lambda` lies in the resolvent set of `A_q`. -/
@[expose] def neumannSchrodingerResolvent (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (lam : ℂ) : Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  -((neumannSchrodingerOp μ Ω q hq).resolvent (-lam))

/-- Definitional expansion of `neumannSchrodingerResolvent`. -/
theorem neumannSchrodingerResolvent_def (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (lam : ℂ) :
    neumannSchrodingerResolvent μ Ω q hq lam =
      -((neumannSchrodingerOp μ Ω q hq).resolvent (-lam)) := rfl

@[simp, grind =]
theorem neumannSchrodingerResolvent_zero (lam : ℂ) :
    neumannSchrodingerResolvent μ Ω (0 : E → ℝ) MemLp.zero lam =
      -((neumannLaplacian μ Ω).resolvent (-lam)) := by
  rw [neumannSchrodingerResolvent_def, neumannSchrodingerOp_zero]

/-- When `-lam` lies in the resolvent set of `A_q`, `-(star lam)` also lies in it. -/
theorem neg_star_mem_resolventSet (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω)) {lam : ℂ}
    (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    -(star lam) ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet := by
  simpa using (isSelfAdjoint_neumannSchrodingerOp μ Ω q hq).conj_mem_resolventSet hlam

/-- The resolvent `neumannSchrodingerResolvent` maps `L²(Ω; ℂ)` into `dom(A_q)`. -/
theorem neumannSchrodingerResolvent_mem_domain (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (g : Lp ℂ 2 (μ.restrict Ω)) :
    neumannSchrodingerResolvent μ Ω q hq lam g ∈ (neumannSchrodingerOp μ Ω q hq).domain := by
  rw [neumannSchrodingerResolvent_def, neg_apply]
  exact neg_mem ((neumannSchrodingerOp μ Ω q hq).resolvent_mem_domain hlam g)

/-- Right inverse identity: `(A_q + λ I) R_q(λ) g = g`. -/
theorem apply_neumannSchrodingerResolvent_add_smul (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (g : Lp ℂ 2 (μ.restrict Ω)) :
    neumannSchrodingerOp μ Ω q hq
        ⟨neumannSchrodingerResolvent μ Ω q hq lam g,
          neumannSchrodingerResolvent_mem_domain μ Ω q hq hlam g⟩ +
      lam • neumannSchrodingerResolvent μ Ω q hq lam g = g := by
  let y := (neumannSchrodingerOp μ Ω q hq).resolvent (-lam) g
  have hy : y ∈ (neumannSchrodingerOp μ Ω q hq).domain :=
    (neumannSchrodingerOp μ Ω q hq).resolvent_mem_domain hlam g
  have happly := (neumannSchrodingerOp μ Ω q hq).apply_resolvent hlam g
  have hsub : ⟨neumannSchrodingerResolvent μ Ω q hq lam g,
      neumannSchrodingerResolvent_mem_domain μ Ω q hq hlam g⟩ = -(⟨y, hy⟩ :
      (neumannSchrodingerOp μ Ω q hq).domain) :=
    Subtype.ext rfl
  rw [hsub, LinearPMap.map_neg, neumannSchrodingerResolvent_def, neg_apply,
    happly, neg_sub, smul_neg, neg_smul, sub_add_cancel]

/-- Left inverse identity on `dom(A_q)`: `R_q(λ) (A_q u + λ u) = u`. -/
theorem neumannSchrodingerResolvent_apply_add_smul (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (u : (neumannSchrodingerOp μ Ω q hq).domain) :
    neumannSchrodingerResolvent μ Ω q hq lam
        (neumannSchrodingerOp μ Ω q hq u + lam • (u : Lp ℂ 2 (μ.restrict Ω))) =
      (u : Lp ℂ 2 (μ.restrict Ω)) := by
  rw [neumannSchrodingerResolvent_def, neg_apply, ← map_neg]
  have hneg : -(neumannSchrodingerOp μ Ω q hq u + lam • (u : Lp ℂ 2 (μ.restrict Ω))) =
      (-lam) • (u : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq u := by
    rw [neg_add, neg_smul, add_comm, sub_eq_add_neg]
  rw [hneg, (neumannSchrodingerOp μ Ω q hq).resolvent_smul_sub_apply hlam]

/-- Injectivity of `neumannSchrodingerResolvent` on the resolvent set. -/
theorem neumannSchrodingerResolvent_injective (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    Function.Injective (neumannSchrodingerResolvent μ Ω q hq lam) := fun g₁ g₂ h ↦ by
  have h1 := apply_neumannSchrodingerResolvent_add_smul μ Ω q hq hlam g₁
  have h2 := apply_neumannSchrodingerResolvent_add_smul μ Ω q hq hlam g₂
  have hA : neumannSchrodingerOp μ Ω q hq
      ⟨neumannSchrodingerResolvent μ Ω q hq lam g₁,
        neumannSchrodingerResolvent_mem_domain μ Ω q hq hlam g₁⟩ =
      neumannSchrodingerOp μ Ω q hq
        ⟨neumannSchrodingerResolvent μ Ω q hq lam g₂,
          neumannSchrodingerResolvent_mem_domain μ Ω q hq hlam g₂⟩ :=
    congrArg (neumannSchrodingerOp μ Ω q hq) (Subtype.ext h)
  rw [← h1, ← h2, hA, h]

/-- Resolvent commutation with pointwise complex conjugation `star`. -/
theorem neumannSchrodingerResolvent_star (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (g : Lp ℂ 2 (μ.restrict Ω)) :
    neumannSchrodingerResolvent μ Ω q hq (star lam) (star g) =
      star (neumannSchrodingerResolvent μ Ω q hq lam g) := by
  let u : (neumannSchrodingerOp μ Ω q hq).domain :=
    ⟨neumannSchrodingerResolvent μ Ω q hq lam g,
      neumannSchrodingerResolvent_mem_domain μ Ω q hq hlam g⟩
  let uStar : (neumannSchrodingerOp μ Ω q hq).domain :=
    ⟨star (u : Lp ℂ 2 (μ.restrict Ω)), neumannSchrodingerOp_star_mem_domain μ Ω q hq u.2⟩
  have hstar_eq : neumannSchrodingerOp μ Ω q hq uStar + star lam • (uStar : Lp ℂ 2 (μ.restrict Ω)) =
      star g := by
    rw [neumannSchrodingerOp_star_apply μ Ω q hq u, ← star_smul, ← star_add,
      apply_neumannSchrodingerResolvent_add_smul μ Ω q hq hlam g]
  have hres := neumannSchrodingerResolvent_apply_add_smul μ Ω q hq
    (neg_star_mem_resolventSet μ Ω q hq hlam) uStar
  rw [hstar_eq] at hres
  exact hres

/-- Adjoint of `R_q(λ)` equals `R_q(conj λ)`. -/
theorem adjoint_neumannSchrodingerResolvent (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    (neumannSchrodingerResolvent μ Ω q hq lam).adjoint =
      neumannSchrodingerResolvent μ Ω q hq (star lam) := by
  rw [neumannSchrodingerResolvent_def, neumannSchrodingerResolvent_def, map_neg,
    (isSelfAdjoint_neumannSchrodingerOp μ Ω q hq).adjoint_resolvent hlam]
  rfl

/-- Off-real operator-norm bound `‖R_q(λ)‖ ≤ |Im λ|⁻¹`. -/
theorem norm_neumannSchrodingerResolvent_le_of_im_ne_zero (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) {lam : ℂ} (him : lam.im ≠ 0) :
    ‖neumannSchrodingerResolvent μ Ω q hq lam‖ ≤ |lam.im|⁻¹ := by
  rw [neumannSchrodingerResolvent_def, norm_neg]
  simpa using (isSelfAdjoint_neumannSchrodingerOp μ Ω q hq).norm_resolvent_le
    (z := -lam) (by simpa using him)

/-- Lower-semiboundedness resolvent norm bound `‖R_q(λ)‖ ≤ (Re λ + q₀)⁻¹`. -/
theorem norm_neumannSchrodingerResolvent_le_of_hasLowerBound (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) {q₀ : ℝ}
    (hq₀ : (neumannSchrodingerOp μ Ω q hq).HasLowerBound q₀) {lam : ℂ} (hlam : -q₀ < lam.re) :
    ‖neumannSchrodingerResolvent μ Ω q hq lam‖ ≤ (lam.re + q₀)⁻¹ := by
  have hS := isSelfAdjoint_neumannSchrodingerOp μ Ω q hq
  rw [neumannSchrodingerResolvent_def, norm_neg]
  refine hS.norm_resolvent_le_of_norm_le (c := lam.re + q₀) (by linarith) fun x ↦ ?_
  have hre_sq : (lam.re + q₀) * ‖(x : Lp ℂ 2 (μ.restrict Ω))‖ ≤
      ‖((-lam.re : ℝ) : ℂ) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ := by
    have hmul := hq₀.mul_norm_le_norm_sub_smul (-lam.re) x
    rw [norm_sub_rev] at hmul
    simpa [sub_neg_eq_add, add_comm] using hmul
  have hshift := hS.isFormalAdjoint.norm_smul_sub_sq (-lam) x
  have hsub :
      ‖((-lam.re : ℝ) : ℂ) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ ≤
        ‖(-lam) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change _ ≤ ‖(-lam) • (x : Lp ℂ 2 (μ.restrict Ω)) - neumannSchrodingerOp μ Ω q hq x‖ ^ 2
    rw [hshift]
    have hre : (RCLike.re (-lam) : ℝ) = -lam.re := rfl
    rw [hre]
    have him : 0 ≤ RCLike.im (-lam) ^ 2 * ‖(x : Lp ℂ 2 (μ.restrict Ω))‖ ^ 2 := by positivity
    exact le_add_of_nonneg_left him
  exact hre_sq.trans hsub

/-- First resolvent identity: `R_q(λ₁) - R_q(λ₂) = (λ₂ - λ₁) • (R_q(λ₁) ∘L R_q(λ₂))`. -/
theorem neumannSchrodingerResolvent_sub_neumannSchrodingerResolvent (q : E → ℝ)
    (hq : MemLp q ∞ (μ.restrict Ω)) {lam₁ lam₂ : ℂ}
    (h₁ : -lam₁ ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (h₂ : -lam₂ ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    neumannSchrodingerResolvent μ Ω q hq lam₁ - neumannSchrodingerResolvent μ Ω q hq lam₂ =
      (lam₂ - lam₁) •
        (neumannSchrodingerResolvent μ Ω q hq lam₁ ∘L
          neumannSchrodingerResolvent μ Ω q hq lam₂) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hr := ContinuousLinearMap.ext_iff.mp
    ((neumannSchrodingerOp μ Ω q hq).resolvent_sub_resolvent h₁ h₂) f
  simp only [neumannSchrodingerResolvent_def, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
    map_neg, neg_neg, smul_apply] at hr ⊢
  rw [show -((neumannSchrodingerOp μ Ω q hq).resolvent (-lam₁) f) -
        -((neumannSchrodingerOp μ Ω q hq).resolvent (-lam₂) f) =
      -((neumannSchrodingerOp μ Ω q hq).resolvent (-lam₁) f -
        (neumannSchrodingerOp μ Ω q hq).resolvent (-lam₂) f) by abel,
    hr, ← neg_smul, show -(-lam₂ - -lam₁) = lam₂ - lam₁ by ring]

/-- Resolvents of `A_q` at two parameters commute. -/
theorem neumannSchrodingerResolvent_comm (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam₁ lam₂ : ℂ}
    (h₁ : -lam₁ ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (h₂ : -lam₂ ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    neumannSchrodingerResolvent μ Ω q hq lam₁ ∘L neumannSchrodingerResolvent μ Ω q hq lam₂ =
      neumannSchrodingerResolvent μ Ω q hq lam₂ ∘L neumannSchrodingerResolvent μ Ω q hq lam₁ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [neumannSchrodingerResolvent_def, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
    neg_neg]
  exact ContinuousLinearMap.ext_iff.mp ((neumannSchrodingerOp μ Ω q hq).resolvent_comm h₁ h₂) f

/-- Second resolvent identity:
`R_{q₁}(λ) - R_{q₂}(λ) = R_{q₁}(λ) ∘L M_{q₂ - q₁} ∘L R_{q₂}(λ)`. -/
theorem neumannSchrodingerResolvent_sub_potential (q₁ q₂ : E → ℝ)
    (hq₁ : MemLp q₁ ∞ (μ.restrict Ω)) (hq₂ : MemLp q₂ ∞ (μ.restrict Ω)) {lam : ℂ}
    (h₁ : -lam ∈ (neumannSchrodingerOp μ Ω q₁ hq₁).resolventSet)
    (h₂ : -lam ∈ (neumannSchrodingerOp μ Ω q₂ hq₂).resolventSet) :
    neumannSchrodingerResolvent μ Ω q₁ hq₁ lam - neumannSchrodingerResolvent μ Ω q₂ hq₂ lam =
      neumannSchrodingerResolvent μ Ω q₁ hq₁ lam ∘L
        (complexPotentialMulL2 μ Ω (q₂ - q₁) (hq₂.sub hq₁) ∘L
          neumannSchrodingerResolvent μ Ω q₂ hq₂ lam) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hu2mem : neumannSchrodingerResolvent μ Ω q₂ hq₂ lam f ∈
      (neumannSchrodingerOp μ Ω q₁ hq₁).domain := by
    rw [neumannSchrodingerOp_domain, ← neumannSchrodingerOp_domain μ Ω q₂ hq₂]
    exact neumannSchrodingerResolvent_mem_domain μ Ω q₂ hq₂ h₂ f
  let u₂₁ : (neumannSchrodingerOp μ Ω q₁ hq₁).domain :=
    ⟨neumannSchrodingerResolvent μ Ω q₂ hq₂ lam f, hu2mem⟩
  let u₂₂ : (neumannSchrodingerOp μ Ω q₂ hq₂).domain :=
    ⟨neumannSchrodingerResolvent μ Ω q₂ hq₂ lam f,
      neumannSchrodingerResolvent_mem_domain μ Ω q₂ hq₂ h₂ f⟩
  have hdiff := neumannSchrodingerOp_sub_apply μ Ω hq₂ hq₁ u₂₂ u₂₁ rfl
  have h2 := apply_neumannSchrodingerResolvent_add_smul μ Ω q₂ hq₂ h₂ f
  have h1 := neumannSchrodingerResolvent_apply_add_smul μ Ω q₁ hq₁ h₁ u₂₁
  have hsum :
      neumannSchrodingerOp μ Ω q₁ hq₁ u₂₁ + lam • (u₂₁ : Lp ℂ 2 (μ.restrict Ω)) =
        f - complexPotentialMulL2 μ Ω (q₂ - q₁) (hq₂.sub hq₁) (u₂₁ : Lp ℂ 2 (μ.restrict Ω)) := by
    rw [← hdiff, ← h2]
    change neumannSchrodingerOp μ Ω q₁ hq₁ u₂₁ + lam • (u₂₁ : Lp ℂ 2 (μ.restrict Ω)) =
      (neumannSchrodingerOp μ Ω q₂ hq₂ u₂₂ + lam • (u₂₁ : Lp ℂ 2 (μ.restrict Ω))) -
        (neumannSchrodingerOp μ Ω q₂ hq₂ u₂₂ - neumannSchrodingerOp μ Ω q₁ hq₁ u₂₁)
    abel
  rw [hsum, map_sub] at h1
  dsimp only [u₂₁] at h1
  conv_lhs => rw [← h1]
  rw [sub_sub_cancel]

/-- Analyticity of `λ ↦ R_q(λ)` in operator norm whenever `-λ ∈ resolventSet(A_q)`. -/
theorem analyticAt_neumannSchrodingerResolvent (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    AnalyticAt ℂ (neumannSchrodingerResolvent μ Ω q hq) lam := by
  have ha : AnalyticAt ℂ (neumannSchrodingerOp μ Ω q hq).resolvent (-lam) :=
    TauCeti.LinearPMap.analyticAt_resolvent hlam
  exact (ha.comp_of_eq (analyticAt_id.neg) rfl).neg

/-- Complex operator-norm derivative `d/dλ R_q(λ) = -R_q(λ)²`. -/
theorem hasDerivAt_neumannSchrodingerResolvent (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) :
    HasDerivAt (neumannSchrodingerResolvent μ Ω q hq)
      (-(neumannSchrodingerResolvent μ Ω q hq lam ∘L
        neumannSchrodingerResolvent μ Ω q hq lam)) lam := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hopen : ∀ᶠ z in 𝓝[≠] lam,
      -z ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet := by
    refine nhdsWithin_le_nhds ?_
    exact (continuousAt_id.neg).preimage_mem_nhds
      ((neumannSchrodingerOp μ Ω q hq).isOpen_resolventSet.mem_nhds hlam)
  have hlim : Tendsto
      (fun z ↦ -(neumannSchrodingerResolvent μ Ω q hq z *
        neumannSchrodingerResolvent μ Ω q hq lam)) (𝓝[≠] lam)
      (𝓝 (-(neumannSchrodingerResolvent μ Ω q hq lam *
        neumannSchrodingerResolvent μ Ω q hq lam))) := by
    have hc : ContinuousAt (neumannSchrodingerResolvent μ Ω q hq) lam :=
      (analyticAt_neumannSchrodingerResolvent μ Ω q hq hlam).continuousAt
    exact (hc.continuousWithinAt.mul continuousWithinAt_const).neg
  refine hlim.congr' ?_
  filter_upwards [hopen, self_mem_nhdsWithin] with z hz hzne
  have hne : z - lam ≠ 0 := sub_ne_zero.mpr hzne
  rw [slope_def_module,
    neumannSchrodingerResolvent_sub_neumannSchrodingerResolvent μ Ω q hq hz hlam,
    smul_smul, show (z - lam)⁻¹ * (lam - z) = -1 from by field_simp [hne]; ring,
    neg_one_smul, ContinuousLinearMap.mul_def]

end Resolvent

section SobolevLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- The canonical lift of `R_q(λ) g` into `ComplexW12 μ Ω`, or `0` if `-λ ∉ resolventSet(A_q)`. -/
@[expose] def neumannSchrodingerResolventW12 (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    (lam : ℂ) (g : Lp ℂ 2 (μ.restrict Ω)) : ComplexW12 μ Ω :=
  @dite _ (-lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet) (Classical.propDecidable _)
    (fun hlam ↦
      ((mem_neumannSchrodingerOp_domain_iff μ Ω q hq
        (neumannSchrodingerResolvent μ Ω q hq lam g)).mp
        (neumannSchrodingerResolvent_mem_domain μ Ω q hq hlam g)).choose)
    (fun _ ↦ 0)

/-- `ComplexW12.toLp` recovers `R_q(λ) g` from `neumannSchrodingerResolventW12`. -/
@[simp, grind =]
theorem toLp_neumannSchrodingerResolventW12 (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (g : Lp ℂ 2 (μ.restrict Ω)) :
    ComplexW12.toLp (neumannSchrodingerResolventW12 μ Ω q hq lam g) =
      neumannSchrodingerResolvent μ Ω q hq lam g := by
  classical
  simp only [neumannSchrodingerResolventW12]
  split_ifs with h
  · exact ((mem_neumannSchrodingerOp_domain_iff μ Ω q hq
      (neumannSchrodingerResolvent μ Ω q hq lam g)).mp
      (neumannSchrodingerResolvent_mem_domain μ Ω q hq h g)).choose_spec.1
  · exact absurd hlam h

/-- Variational PDE identity satisfied by `u = neumannSchrodingerResolventW12 μ Ω q hq lam g`:
`⟨∇v, ∇u⟩ + ⟨v, q u⟩ + λ ⟨v, u⟩ = ⟨v, g⟩` for every `v : ComplexW12 μ Ω`. -/
theorem neumannSchrodingerForm_resolventW12 (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (g : Lp ℂ 2 (μ.restrict Ω)) (v : ComplexW12 μ Ω) :
    neumannSchrodingerForm μ Ω q hq v (neumannSchrodingerResolventW12 μ Ω q hq lam g) +
        lam * ⟪ComplexW12.toLp v, neumannSchrodingerResolvent μ Ω q hq lam g⟫_ℂ =
      ⟪ComplexW12.toLp v, g⟫_ℂ := by
  let u : (neumannSchrodingerOp μ Ω q hq).domain :=
    ⟨neumannSchrodingerResolvent μ Ω q hq lam g,
      neumannSchrodingerResolvent_mem_domain μ Ω q hq hlam g⟩
  rw [← inner_neumannSchrodingerOp_apply μ Ω q hq u
    (toLp_neumannSchrodingerResolventW12 μ Ω q hq hlam g) v,
    ← inner_smul_right, ← inner_add_right,
    apply_neumannSchrodingerResolvent_add_smul μ Ω q hq hlam g]

/-- Additivity of the `ComplexW12` resolvent lift with respect to the source term. -/
theorem neumannSchrodingerResolventW12_add (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (g₁ g₂ : Lp ℂ 2 (μ.restrict Ω)) :
    neumannSchrodingerResolventW12 μ Ω q hq lam (g₁ + g₂) =
      neumannSchrodingerResolventW12 μ Ω q hq lam g₁ +
        neumannSchrodingerResolventW12 μ Ω q hq lam g₂ := by
  apply ComplexW12.toLp_injective
  simp only [map_add, toLp_neumannSchrodingerResolventW12 μ Ω q hq hlam]

/-- Complex linearity of the `ComplexW12` resolvent lift with respect to scalar multiples of the
source term. -/
theorem neumannSchrodingerResolventW12_smul (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (c : ℂ) (g : Lp ℂ 2 (μ.restrict Ω)) :
    neumannSchrodingerResolventW12 μ Ω q hq lam (c • g) =
      c • neumannSchrodingerResolventW12 μ Ω q hq lam g := by
  apply ComplexW12.toLp_injective
  simp only [map_smul, toLp_neumannSchrodingerResolventW12 μ Ω q hq hlam]

/-- Conjugation symmetry of the `ComplexW12` resolvent lift. -/
theorem neumannSchrodingerResolventW12_conjW12 (q : E → ℝ) (hq : MemLp q ∞ (μ.restrict Ω))
    {lam : ℂ} (hlam : -lam ∈ (neumannSchrodingerOp μ Ω q hq).resolventSet)
    (g : Lp ℂ 2 (μ.restrict Ω)) :
    neumannSchrodingerResolventW12 μ Ω q hq (star lam) (star g) =
      ComplexW12.conjW12 (neumannSchrodingerResolventW12 μ Ω q hq lam g) := by
  apply ComplexW12.toLp_injective
  rw [toLp_neumannSchrodingerResolventW12 μ Ω q hq
      (neg_star_mem_resolventSet μ Ω q hq hlam),
    ComplexW12.toLp_conjW12, toLp_neumannSchrodingerResolventW12 μ Ω q hq hlam,
    neumannSchrodingerResolvent_star μ Ω q hq hlam]

end SobolevLift

end TauCeti.PDE
