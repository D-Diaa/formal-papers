module

public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.Defs
public import TauCeti.Geometry.Symplectic.Floer.Continuation

import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Continuation Hofer Bounds and Symplectic Cocycle Flow and Action Calculus

This module connects the Hofer oscillation calculus
(`PaperLib.Geometry.SymplecticFloer.HoferCocycle.Defs`) to symplectic Floer continuation
cylinders and Hamiltonian flows on finite-dimensional symplectic vector spaces:

1. **Continuation action-shift Hofer bounds (`TauCeti.SymplecticForm`)**:
   forward and reverse continuation cylinder action-shift estimates bounded by `posHoferVar` and
   `negHoferVar`.
2. **Symplectic cocycle trajectory velocity laws and exact loop action additivity**:
   symplectic pullback equivariance $d\psi_x(X_{G \circ \psi}(x)) = X_G(\psi(x))$, composed and
   inverse Hamiltonian trajectory ODEs, exact loop action additivity
   $\mathcal{A}_{H \#_{\psi} G}(\phi(\gamma)) = \mathcal{A}_H(\phi(\gamma(0))) +
   \mathcal{A}_G(\gamma)$ with its basepoint-fixed corollary, and an explicit symplectic shear
   cocycle witness on $(\mathbb{R} \times \mathbb{R}, \omega_0)$.

## Main declarations

- `TauCeti.SymplecticForm.le_add_posHoferVar_of_tendsto_hamiltonianAction_continuationHomotopy`,
  `TauCeti.SymplecticForm.le_add_negHoferVar_of_tendsto_hamiltonianAction_continuationHomotopy`:
  continuation cylinder action-shift estimates bounded by `posHoferVar` and `negHoferVar`.
- `TauCeti.SymplecticForm.fderiv_hamiltonianVectorField_comp`,
  `TauCeti.SymplecticForm.hasDerivAt_comp_composeHamiltonian`,
  `TauCeti.SymplecticForm.hasDerivAt_of_apply_eq_const_inverseHamiltonian`,
  `TauCeti.SymplecticForm.hamiltonianAction_composeHamiltonian`,
  `TauCeti.SymplecticForm.hamiltonianAction_composeHamiltonian_of_apply_zero_eq_zero`:
  symplectic pullback of Hamiltonian vector fields, cocycle trajectory ODEs, and exact loop action
  additivity.
- `TauCeti.SymplecticForm.stdSymplecticForm_hamiltonianAction_shear_cocycle`: explicit symplectic
  shear cocycle witness on $(\mathbb{R} \times \mathbb{R}, \omega_0)$.
-/

@[expose] public section

open Function MeasureTheory Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace TauCeti.SymplecticForm

open TauCeti.Floer

section ContinuationHoferBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Forward continuation action shift bounded by positive Hofer variation.** Along a continuation
cylinder for `continuationHomotopy H₀ H₁` from $H_0$ ($s \to -\infty$) to $H_1$ ($s \to +\infty$)
with limiting actions $A_1$ and $A_2$, if $H_0 - H_1$ has slicewise bounded-above range on $[0, 1]$
and interval-integrable slice supremum, then $A_1 \le A_2 + \mathcal{E}^+(H_0 - H_1)$. -/
theorem le_add_posHoferVar_of_tendsto_hamiltonianAction_continuationHomotopy (ω : SymplecticForm V)
    {H₀ H₁ : ℝ → V → ℝ} {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)}
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    (hba : ∀ t ∈ Icc (0 : ℝ) 1, BddAbove (range fun x ↦ H₀ t x - H₁ t x))
    (hint : IntervalIntegrable (fun t ↦ sSup (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H₀ (fun t ↦ u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H₁ (fun t ↦ u (s, t))) atTop (𝓝 A₂)) :
    A₁ ≤ A₂ + posHoferVar (fun t x ↦ H₀ t x - H₁ t x) := by
  have hhi : IntegrableOn (fun t ↦ sSup (range fun x ↦ H₀ t x - H₁ t x)) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint
  rw [posHoferVar_eq_setIntegral_Icc]
  exact ω.le_add_integral_of_tendsto_hamiltonianAction_continuationHomotopy hJ hH₀ hH₁ hU hu hRU
    hper hfloer (fun t ht x ↦ le_csSup (hba t ht) (mem_range_self x)) hhi hbot htop

/-- **Reverse continuation action shift bounded by negative Hofer variation.** Along a continuation
cylinder for `continuationHomotopy H₁ H₀` from $H_1$ ($s \to -\infty$) to $H_0$ ($s \to +\infty$)
with limiting actions $A_2$ and $A_1$, if $H_0 - H_1$ has slicewise bounded-below range on $[0, 1]$
and interval-integrable slice infimum, then $A_2 \le A_1 + \mathcal{E}^-(H_0 - H_1)$. -/
theorem le_add_negHoferVar_of_tendsto_hamiltonianAction_continuationHomotopy (ω : SymplecticForm V)
    {H₀ H₁ : ℝ → V → ℝ} {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)}
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₁ H₀ z) (u z)) = 0)
    (hbb : ∀ t ∈ Icc (0 : ℝ) 1, BddBelow (range fun x ↦ H₀ t x - H₁ t x))
    (hint : IntervalIntegrable (fun t ↦ sInf (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H₁ (fun t ↦ u (s, t))) atBot (𝓝 A₂))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H₀ (fun t ↦ u (s, t))) atTop (𝓝 A₁)) :
    A₂ ≤ A₁ + negHoferVar (fun t x ↦ H₀ t x - H₁ t x) := by
  have hneg : IntervalIntegrable (fun t ↦ -sInf (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1 :=
    hint.neg
  have hhi : IntegrableOn (fun t ↦ -sInf (range fun x ↦ H₀ t x - H₁ t x)) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hneg
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      H₁ t x - H₀ t x ≤ -sInf (range fun y ↦ H₀ t y - H₁ t y) := fun t ht x ↦ by
    linarith [csInf_le (hbb t ht) (mem_range_self x)]
  rw [negHoferVar_eq_setIntegral_Icc]
  exact ω.le_add_integral_of_tendsto_hamiltonianAction_continuationHomotopy hJ hH₁ hH₀ hU hu hRU
    hper hfloer hbound hhi hbot htop

end ContinuationHoferBounds

section LinearSymplectic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma injective_of_symplecticForm_apply_eq (ω : SymplecticForm V) {L : V →ₗ[ℝ] V}
    (hω : ∀ u v, ω (L u) (L v) = ω u v) : Injective L := by
  refine (injective_iff_map_eq_zero L).mpr fun u hu ↦ ω.separatingLeft u fun w ↦ ?_
  have h1 := hω u w
  rw [hu] at h1
  simpa using h1.symm

private lemma surjective_of_symplecticForm_apply_eq [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {L : V →ₗ[ℝ] V}
    (hω : ∀ u v, ω (L u) (L v) = ω u v) : Surjective L :=
  LinearMap.injective_iff_surjective.mp (ω.injective_of_symplecticForm_apply_eq hω)

end LinearSymplectic

section CocycleFlowAndAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Symplectic pullback of Hamiltonian vector fields.** If $\psi \colon V \to V$ is differentiable
at $x$ with $\omega$-preserving derivative $d\psi_x$ and $G \colon V \to \mathbb{R}$ is
differentiable at $\psi(x)$, then $d\psi_x(X_{G \circ \psi}(x)) = X_G(\psi(x))$. -/
theorem fderiv_hamiltonianVectorField_comp (ω : SymplecticForm V) {ψ : V → V} {G : V → ℝ} {x : V}
    (hψ : DifferentiableAt ℝ ψ x)
    (hω : ∀ u v, ω (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = ω u v)
    (hG : DifferentiableAt ℝ G (ψ x)) :
    fderiv ℝ ψ x (ω.hamiltonianVectorField (G ∘ ψ) x) = ω.hamiltonianVectorField G (ψ x) := by
  have hsurj : Surjective (fderiv ℝ ψ x).toLinearMap :=
    ω.surjective_of_symplecticForm_apply_eq hω
  rw [ω.eq_hamiltonianVectorField_iff]
  intro w
  obtain ⟨v, rfl⟩ := hsurj w
  change ω (fderiv ℝ ψ x (ω.hamiltonianVectorField (G ∘ ψ) x)) (fderiv ℝ ψ x v) =
    fderiv ℝ G (ψ x) (fderiv ℝ ψ x v)
  rw [hω, ω.apply_hamiltonianVectorField, fderiv_comp x hG hψ, ContinuousLinearMap.comp_apply]

/-- **Composed Hamiltonian trajectory velocity law.** Suppose $(t, y) \mapsto \phi_t(y)$ is
differentiable at $(t, \gamma(t))$, $d(\phi_t)_{\gamma(t)}$ preserves $\omega$,
$\partial_t \phi_t(\gamma(t)) = X_{H_t}(\phi_t(\gamma(t)))$, and $\psi_t(\phi_t(y)) = y$ with
$\psi_t$ differentiable at $\phi_t(\gamma(t))$. If $\dot{\gamma}(t) = X_{G_t}(\gamma(t))$ with
$H_t$ differentiable at $\phi_t(\gamma(t))$ and $G_t$ differentiable at $\gamma(t)$, then
$\eta(t) = \phi_t(\gamma(t))$ satisfies $\dot{\eta}(t) = X_{(H \#_{\psi} G)_t}(\eta(t))$. -/
theorem hasDerivAt_comp_composeHamiltonian (ω : SymplecticForm V)
    {ϕ ψ : ℝ → V → V} {H G : ℝ → V → ℝ} {γ : ℝ → V} {t : ℝ}
    (hϕ : DifferentiableAt ℝ (uncurry ϕ) (t, γ t))
    (hω : ∀ u v, ω (fderiv ℝ (ϕ t) (γ t) u) (fderiv ℝ (ϕ t) (γ t) v) = ω u v)
    (hϕt : HasDerivAt (fun s ↦ ϕ s (γ t)) (ω.hamiltonianVectorField (H t) (ϕ t (γ t))) t)
    (hinv : ∀ y, ψ t (ϕ t y) = y)
    (hψ : DifferentiableAt ℝ (ψ t) (ϕ t (γ t)))
    (hγ : HasDerivAt γ (ω.hamiltonianVectorField (G t) (γ t)) t)
    (hH : DifferentiableAt ℝ (H t) (ϕ t (γ t)))
    (hG : DifferentiableAt ℝ (G t) (γ t)) :
    HasDerivAt (fun s ↦ ϕ s (γ s))
      (ω.hamiltonianVectorField (composeHamiltonian ψ H G t) (ϕ t (γ t))) t := by
  have hchain := hasDerivAt_comp_prodMk hϕ hγ
  have htime : timeFDeriv (uncurry ϕ) t (γ t) = ω.hamiltonianVectorField (H t) (ϕ t (γ t)) :=
    (hasDerivAt_parameterCurve hϕ).unique hϕt
  have hspat : spatialFDeriv (uncurry ϕ) (γ t) t = fderiv ℝ (ϕ t) (γ t) :=
    (fderiv_timeSlice hϕ).symm
  have hϕy : DifferentiableAt ℝ (ϕ t) (γ t) := (hasFDerivAt_timeSlice hϕ).differentiableAt
  have hcomp_id :
      fderiv ℝ (ψ t) (ϕ t (γ t)) ∘L fderiv ℝ (ϕ t) (γ t) = ContinuousLinearMap.id ℝ V := by
    rw [← fderiv_comp (γ t) hψ hϕy, show ψ t ∘ ϕ t = fun y ↦ y from funext hinv, fderiv_fun_id]
  have hsurj : Surjective (fderiv ℝ (ϕ t) (γ t)).toLinearMap :=
    ω.surjective_of_symplecticForm_apply_eq hω
  have hωψ : ∀ u v,
      ω (fderiv ℝ (ψ t) (ϕ t (γ t)) u) (fderiv ℝ (ψ t) (ϕ t (γ t)) v) = ω u v := by
    intro u v
    obtain ⟨u₀, rfl⟩ := hsurj u
    obtain ⟨v₀, rfl⟩ := hsurj v
    change ω ((fderiv ℝ (ψ t) (ϕ t (γ t)) ∘L fderiv ℝ (ϕ t) (γ t)) u₀)
        ((fderiv ℝ (ψ t) (ϕ t (γ t)) ∘L fderiv ℝ (ϕ t) (γ t)) v₀) =
      ω (fderiv ℝ (ϕ t) (γ t) u₀) (fderiv ℝ (ϕ t) (γ t) v₀)
    rw [hcomp_id]
    exact (hω u₀ v₀).symm
  have hG' : DifferentiableAt ℝ (G t) (ψ t (ϕ t (γ t))) := by rwa [hinv (γ t)]
  have hpull := ω.fderiv_hamiltonianVectorField_comp hψ hωψ hG'
  rw [hinv (γ t)] at hpull
  have hpush : fderiv ℝ (ϕ t) (γ t) (ω.hamiltonianVectorField (G t) (γ t)) =
      ω.hamiltonianVectorField (G t ∘ ψ t) (ϕ t (γ t)) := by
    have hinj : Injective (fderiv ℝ (ψ t) (ϕ t (γ t))).toLinearMap :=
      ω.injective_of_symplecticForm_apply_eq hωψ
    apply hinj
    change (fderiv ℝ (ψ t) (ϕ t (γ t)) ∘L fderiv ℝ (ϕ t) (γ t))
        (ω.hamiltonianVectorField (G t) (γ t)) =
      fderiv ℝ (ψ t) (ϕ t (γ t)) (ω.hamiltonianVectorField (G t ∘ ψ t) (ϕ t (γ t)))
    rw [hcomp_id, ContinuousLinearMap.id_apply, hpull]
  have hGψ : DifferentiableAt ℝ (G t ∘ ψ t) (ϕ t (γ t)) := hG'.comp (ϕ t (γ t)) hψ
  refine hchain.congr_deriv ?_
  rw [htime, hspat, hpush]
  have hlin := ω.hamiltonianVectorField_const_mul_add_const_mul hH hGψ 1 1
  have heq_fn : (fun y ↦ 1 * H t y + 1 * (G t ∘ ψ t) y) = composeHamiltonian ψ H G t := by
    funext y
    simp
  rw [heq_fn, one_smul, one_smul] at hlin
  exact hlin.symm

/-- **Inverse Hamiltonian trajectory velocity law.** If $\xi \colon \mathbb{R} \to V$ is
differentiable at $t$ and satisfies $\phi_s(\xi(s)) = y_0$ for all $s$, where $(s, y) \mapsto
\phi_s(y)$ is differentiable at $(t, \xi(t))$ with $\omega$-preserving spatial derivative and time
velocity $X_{H_t}(\phi_t(\xi(t)))$, and $H_t$ is differentiable at $y_0$, then
$\dot{\xi}(t) = X_{(\overline{H}_{\phi})_t}(\xi(t))$. -/
theorem hasDerivAt_of_apply_eq_const_inverseHamiltonian (ω : SymplecticForm V)
    {ϕ : ℝ → V → V} {H : ℝ → V → ℝ} {ξ : ℝ → V} {y₀ : V} {t : ℝ}
    (hϕ : DifferentiableAt ℝ (uncurry ϕ) (t, ξ t))
    (hω : ∀ u v, ω (fderiv ℝ (ϕ t) (ξ t) u) (fderiv ℝ (ϕ t) (ξ t) v) = ω u v)
    (hϕt : HasDerivAt (fun s ↦ ϕ s (ξ t)) (ω.hamiltonianVectorField (H t) (ϕ t (ξ t))) t)
    (hξ : DifferentiableAt ℝ ξ t)
    (hconst : ∀ s, ϕ s (ξ s) = y₀)
    (hH : DifferentiableAt ℝ (H t) y₀) :
    HasDerivAt ξ (ω.hamiltonianVectorField (inverseHamiltonian ϕ H t) (ξ t)) t := by
  have hchain := hasDerivAt_comp_prodMk hϕ hξ.hasDerivAt
  have hzero : HasDerivAt (fun s ↦ uncurry ϕ (s, ξ s)) 0 t := by
    have hfun : (fun s ↦ uncurry ϕ (s, ξ s)) = fun _ ↦ y₀ := funext hconst
    rw [hfun]
    exact hasDerivAt_const t y₀
  have hsum : timeFDeriv (uncurry ϕ) t (ξ t) +
      spatialFDeriv (uncurry ϕ) (ξ t) t (deriv ξ t) = 0 := hchain.unique hzero
  have htime : timeFDeriv (uncurry ϕ) t (ξ t) = ω.hamiltonianVectorField (H t) (ϕ t (ξ t)) :=
    (hasDerivAt_parameterCurve hϕ).unique hϕt
  have hspat : spatialFDeriv (uncurry ϕ) (ξ t) t = fderiv ℝ (ϕ t) (ξ t) :=
    (fderiv_timeSlice hϕ).symm
  have hϕy : DifferentiableAt ℝ (ϕ t) (ξ t) := (hasFDerivAt_timeSlice hϕ).differentiableAt
  have hH' : DifferentiableAt ℝ (-H t) (ϕ t (ξ t)) := by
    rw [hconst t]
    exact hH.neg
  have hpull := ω.fderiv_hamiltonianVectorField_comp hϕy hω hH'
  have hfn : (-H t) ∘ ϕ t = inverseHamiltonian ϕ H t :=
    funext fun y ↦ (inverseHamiltonian_apply ϕ H t y).symm
  rw [hfn, ω.hamiltonianVectorField_neg] at hpull
  have hinj : Injective (fderiv ℝ (ϕ t) (ξ t)).toLinearMap :=
    ω.injective_of_symplecticForm_apply_eq hω
  have hderiv : deriv ξ t = ω.hamiltonianVectorField (inverseHamiltonian ϕ H t) (ξ t) := by
    apply hinj
    change fderiv ℝ (ϕ t) (ξ t) (deriv ξ t) =
      fderiv ℝ (ϕ t) (ξ t) (ω.hamiltonianVectorField (inverseHamiltonian ϕ H t) (ξ t))
    rw [hpull, ← hspat, eq_neg_of_add_eq_zero_right hsum, htime]
  exact hderiv ▸ hξ.hasDerivAt

private lemma setIntegral_fst_mul_symplecticForm_sub_eq_loopArea (ω : SymplecticForm V)
    {γ : ℝ → V} (hγ : ContDiff ℝ 2 γ) (hγ1 : γ 1 = γ 0) :
    ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, z.1 * ω (γ z.2 - γ 0) (deriv γ z.2) =
      ω.loopArea γ := by
  have hγ'_cont : Continuous (deriv γ) := hγ.continuous_deriv one_le_two
  have hint_s : ∫ s in Icc (0 : ℝ) 1, s = (1 / 2 : ℝ) := by
    have hds_id : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s s := fun s _ ↦ by
      simpa using ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hds_id (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have hint_γ0 : ∫ t in (0 : ℝ)..1, ω (γ 0) (deriv γ t) = 0 := by
    have hdω : ∀ t, HasDerivAt (fun r ↦ ω (γ 0) (γ r)) (ω (γ 0) (deriv γ t)) t := fun t ↦ by
      simpa using ω.hasDerivAt_apply_comp (hasDerivAt_const t (γ 0))
        (((hγ.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdω t)
      ((ω.continuous_apply_comp continuous_const hγ'_cont).intervalIntegrable 0 1), hγ1, sub_self]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun s : ℝ ↦ s)
    (fun t : ℝ ↦ ω (γ t - γ 0) (deriv γ t)) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1),
    hint_s, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : (fun t ↦ ω (γ t - γ 0) (deriv γ t)) =
      fun t ↦ ω (γ t) (deriv γ t) - ω (γ 0) (deriv γ t) :=
    funext fun t ↦ LinearMap.map_sub₂ ω.toBilinForm (γ t) (γ 0) (deriv γ t)
  rw [hsub, intervalIntegral.integral_sub
    ((ω.continuous_apply_comp hγ.continuous hγ'_cont).intervalIntegrable 0 1)
    ((ω.continuous_apply_comp continuous_const hγ'_cont).intervalIntegrable 0 1),
    hint_γ0, sub_zero, loopArea_def]

/-- **Exact loop action cocycle formula.** Let $H \colon \mathbb{R} \to V \to \mathbb{R}$ have
jointly $C^1$ uncurried form, let $G \colon \mathbb{R} \to V \to \mathbb{R}$ have continuous
uncurried form, and let $\phi \colon \mathbb{R} \to V \to V$ have jointly $C^2$ uncurried form such
that for $(t, y) \in [0, 1] \times V$ the spatial derivative $d(\phi_t)_y$ preserves $\omega$,
$\partial_t \phi_t(y) = X_{H_t}(\phi_t(y))$, and $\phi_0(y) = y$. Let $\psi_t(\phi_t(y)) = y$ for
all $t \in [0, 1]$ and $y \in V$. Then for every $C^2$ loop $\gamma \colon \mathbb{R} \to V$ with
$\gamma(1) = \gamma(0)$ and $\phi_1(\gamma(0)) = \gamma(0)$, the boundary loops
$\alpha(t) = \phi_t(\gamma(0))$ and $\eta(t) = \phi_t(\gamma(t))$ are closed ($\alpha(1) =
\alpha(0)$, $\eta(1) = \eta(0)$) and satisfy
$\mathcal{A}_{H \#_{\psi} G}(\eta) = \mathcal{A}_H(\alpha) + \mathcal{A}_G(\gamma)$. -/
theorem hamiltonianAction_composeHamiltonian (ω : SymplecticForm V)
    {H G : ℝ → V → ℝ} {ϕ ψ : ℝ → V → V} {γ : ℝ → V}
    (hH : ContDiff ℝ 1 (uncurry H))
    (hG : Continuous (uncurry G))
    (hϕ : ContDiff ℝ 2 (uncurry ϕ))
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y u v, ω (fderiv ℝ (ϕ t) y u) (fderiv ℝ (ϕ t) y v) = ω u v)
    (hϕt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      HasDerivAt (fun r ↦ ϕ r y) (ω.hamiltonianVectorField (H t) (ϕ t y)) t)
    (hϕ0 : ∀ y, ϕ 0 y = y)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ψ t (ϕ t y) = y)
    (hγ : ContDiff ℝ 2 γ)
    (hγ1 : γ 1 = γ 0)
    (hϕ1 : ϕ 1 (γ 0) = γ 0) :
    ϕ 1 (γ 0) = ϕ 0 (γ 0) ∧
      ϕ 1 (γ 1) = ϕ 0 (γ 0) ∧
      ω.hamiltonianAction (composeHamiltonian ψ H G) (fun t ↦ ϕ t (γ t)) =
        ω.hamiltonianAction H (fun t ↦ ϕ t (γ 0)) + ω.hamiltonianAction G γ := by
  have hα_closed : ϕ 1 (γ 0) = ϕ 0 (γ 0) := hϕ1.trans (hϕ0 (γ 0)).symm
  have hη_closed : ϕ 1 (γ 1) = ϕ 0 (γ 0) := by rw [hγ1, hα_closed]
  refine ⟨hα_closed, hη_closed, ?_⟩
  let c : ℝ × ℝ → V := fun z ↦ (1 - z.1) • γ 0 + z.1 • γ z.2
  let u : ℝ × ℝ → V := fun z ↦ ϕ z.2 (c z)
  have hc_smooth : ContDiff ℝ 2 c :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_const).add
      (contDiff_fst.smul (hγ.comp contDiff_snd))
  have hu_smooth : ContDiff ℝ 2 u := hϕ.comp (contDiff_snd.prodMk hc_smooth)
  have hper : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = u (s, 0) := fun s _ ↦ by
    change ϕ 1 ((1 - s) • γ 0 + s • γ 1) = ϕ 0 ((1 - s) • γ 0 + s • γ 0)
    have hsum : (1 - s) • γ 0 + s • γ 0 = γ 0 := by module
    rw [hγ1, hsum, hϕ1, hϕ0]
  have hu0 : (fun t ↦ u (0, t)) = fun t ↦ ϕ t (γ 0) := by
    funext t; change ϕ t ((1 - (0 : ℝ)) • γ 0 + (0 : ℝ) • γ t) = ϕ t (γ 0); simp
  have hu1 : (fun t ↦ u (1, t)) = fun t ↦ ϕ t (γ t) := by
    funext t; change ϕ t ((1 - (1 : ℝ)) • γ 0 + (1 : ℝ) • γ t) = ϕ t (γ t); simp
  have harea := ω.integral_symplecticForm_fderiv_eq_loopArea_sub (a := 0) (b := 1) zero_le_one
    (fun z _ ↦ hu_smooth.contDiffAt) hper
  rw [hu0, hu1] at harea
  have hudiff (z : ℝ × ℝ) : DifferentiableAt ℝ u z :=
    (hu_smooth.of_le one_le_two).differentiable one_ne_zero z
  have hds (z : ℝ × ℝ) :
      fderiv ℝ u z stdComplexLineReal = fderiv ℝ (ϕ z.2) (c z) (γ z.2 - γ 0) := by
    have hdϕ : DifferentiableAt ℝ (uncurry ϕ) (z.2, c z) :=
      (hϕ.of_le one_le_two).differentiable one_ne_zero (z.2, c z)
    have hcs : HasDerivAt (fun s ↦ c (s, z.2)) (γ z.2 - γ 0) z.1 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • γ 0) (-γ 0) z.1 := by
        simpa using ((hasDerivAt_const z.1 (1 : ℝ)).sub (hasDerivAt_id z.1)).smul_const (γ 0)
      have h2 : HasDerivAt (fun s : ℝ ↦ s • γ z.2) (γ z.2) z.1 := by
        simpa using (hasDerivAt_id z.1).smul_const (γ z.2)
      exact (h1.add h2).congr_deriv (by abel)
    have hus : HasDerivAt (fun s ↦ u (s, z.2)) (fderiv ℝ (ϕ z.2) (c z) (γ z.2 - γ 0)) z.1 := by
      have h := (hasFDerivAt_timeSlice hdϕ).comp_hasDerivAt z.1 hcs
      rwa [← fderiv_timeSlice hdϕ] at h
    rw [stdComplexLineReal_eq]
    exact (hasDerivAt_slice_left (hudiff z)).unique hus
  have hdt (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      fderiv ℝ u z stdComplexLineImag =
        ω.hamiltonianVectorField (H z.2) (u z) +
          fderiv ℝ (ϕ z.2) (c z) (z.1 • deriv γ z.2) := by
    have hdϕ : DifferentiableAt ℝ (uncurry ϕ) (z.2, c z) :=
      (hϕ.of_le one_le_two).differentiable one_ne_zero (z.2, c z)
    have hct : HasDerivAt (fun t ↦ c (z.1, t)) (z.1 • deriv γ z.2) z.2 := by
      have hγd : HasDerivAt (fun t ↦ z.1 • γ t) (z.1 • deriv γ z.2) z.2 :=
        (((hγ.of_le one_le_two).differentiable one_ne_zero z.2).hasDerivAt).const_smul z.1
      have hsum := (hasDerivAt_const z.2 ((1 - z.1) • γ 0)).add hγd
      rw [zero_add] at hsum
      exact hsum
    have hut := hasDerivAt_comp_prodMk hdϕ hct
    have htime : timeFDeriv (uncurry ϕ) z.2 (c z) = ω.hamiltonianVectorField (H z.2) (u z) :=
      (hasDerivAt_parameterCurve hdϕ).unique (hϕt z.2 hz.2 (c z))
    have hspat : spatialFDeriv (uncurry ϕ) (c z) z.2 = fderiv ℝ (ϕ z.2) (c z) :=
      (fderiv_timeSlice hdϕ).symm
    rw [stdComplexLineImag_eq]
    exact (hasDerivAt_slice_right (hudiff z)).unique (hut.congr_deriv (by rw [htime, hspat]))
  let Φ : ℝ × ℝ → ℝ := fun z ↦ H z.2 (u z)
  let φ : ℝ × ℝ → ℝ := fun z ↦ ω (ω.hamiltonianVectorField (H z.2) (u z))
      (fderiv ℝ u z stdComplexLineReal)
  have hΦd (s t : ℝ) : HasDerivAt (fun r ↦ Φ (r, t)) (φ (s, t)) s := by
    have hdH : DifferentiableAt ℝ (H t) (u (s, t)) :=
      ((hH.comp (contDiff_prodMk_right t)).differentiable one_ne_zero) (u (s, t))
    have hus : HasDerivAt (fun r ↦ u (r, t)) (fderiv ℝ u (s, t) stdComplexLineReal) s := by
      rw [stdComplexLineReal_eq]
      exact hasDerivAt_slice_left (hudiff (s, t))
    exact (hdH.hasFDerivAt.comp_hasDerivAt s hus).congr_deriv
      (ω.apply_hamiltonianVectorField _ _ _).symm
  have hφ_cont : Continuous φ :=
    ω.continuous_apply_comp
      ((ω.continuous_uncurry_hamiltonianVectorField hH).comp
        (continuous_snd.prodMk hu_smooth.continuous))
      (((hu_smooth.fderiv_right (m := 1) (by norm_num)).continuous).clm_apply continuous_const)
  have hpt (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
        -φ z + z.1 * ω (γ z.2 - γ 0) (deriv γ z.2) := by
    have hadd :
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
          ω (fderiv ℝ u z stdComplexLineReal) (ω.hamiltonianVectorField (H z.2) (u z)) +
            ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ (ϕ z.2) (c z) (z.1 • deriv γ z.2)) := by
      rw [hdt z hz]
      exact map_add (ω.toBilinForm (fderiv ℝ u z stdComplexLineReal)) _ _
    have hterm1 :
        ω (fderiv ℝ u z stdComplexLineReal) (ω.hamiltonianVectorField (H z.2) (u z)) = -φ z :=
      (ω.neg_eq (ω.hamiltonianVectorField (H z.2) (u z)) (fderiv ℝ u z stdComplexLineReal)).symm
    have hterm2 :
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ (ϕ z.2) (c z) (z.1 • deriv γ z.2)) =
          z.1 * ω (γ z.2 - γ 0) (deriv γ z.2) := by
      rw [hds z, hω z.2 hz.2 (c z) (γ z.2 - γ 0) (z.1 • deriv γ z.2)]
      exact map_smul (ω.toBilinForm (γ z.2 - γ 0)) z.1 (deriv γ z.2)
    rw [hadd, hterm1, hterm2]
  have hg_cont : Continuous fun t : ℝ ↦ ω (γ t - γ 0) (deriv γ t) :=
    ω.continuous_apply_comp (hγ.continuous.sub continuous_const) (hγ.continuous_deriv one_le_two)
  have hprod_cont : Continuous fun z : ℝ × ℝ ↦ z.1 * ω (γ z.2 - γ 0) (deriv γ z.2) :=
    continuous_fst.mul (hg_cont.comp continuous_snd)
  have hcongr :
      ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
        ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (-φ z + z.1 * ω (γ z.2 - γ 0) (deriv γ z.2)) :=
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hpt
  have hint_split :
      ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (-φ z + z.1 * ω (γ z.2 - γ 0) (deriv γ z.2)) =
        -(∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ z) +
          ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, z.1 * ω (γ z.2 - γ 0) (deriv γ z.2) := by
    have hint_negφ : IntegrableOn (fun z ↦ -φ z) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (hφ_cont.neg.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_prod :
        IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * ω (γ z.2 - γ 0) (deriv γ z.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hprod_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [integral_add hint_negφ hint_prod, integral_neg]
  have hint_φ :
      ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ z =
        (∫ t in (0 : ℝ)..1, H t (ϕ t (γ t))) - ∫ t in (0 : ℝ)..1, H t (ϕ t (γ 0)) := by
    rw [setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_fst hφ_cont hΦd zero_le_one]
    have hH1 : Continuous fun t ↦ H t (u (1, t)) :=
      hH.continuous.comp (continuous_id.prodMk
        (hu_smooth.continuous.comp (continuous_const.prodMk continuous_id)))
    have hH0 : Continuous fun t ↦ H t (u (0, t)) :=
      hH.continuous.comp (continuous_id.prodMk
        (hu_smooth.continuous.comp (continuous_const.prodMk continuous_id)))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (hH1.intervalIntegrable 0 1) (hH0.intervalIntegrable 0 1)]
    have h1eq : (fun x ↦ Φ (1, x)) = fun t ↦ H t (ϕ t (γ t)) :=
      funext fun t ↦ congrArg (H t) (congrFun hu1 t)
    have h0eq : (fun x ↦ Φ (0, x)) = fun t ↦ H t (ϕ t (γ 0)) :=
      funext fun t ↦ congrArg (H t) (congrFun hu0 t)
    rw [h1eq, h0eq]
  have hint_ω := ω.setIntegral_fst_mul_symplecticForm_sub_eq_loopArea hγ hγ1
  have hHG :
      ∫ t in (0 : ℝ)..1, composeHamiltonian ψ H G t (ϕ t (γ t)) =
        (∫ t in (0 : ℝ)..1, H t (ϕ t (γ t))) + ∫ t in (0 : ℝ)..1, G t (γ t) := by
    have hcongr_HG :
        ∫ t in (0 : ℝ)..1, composeHamiltonian ψ H G t (ϕ t (γ t)) =
          ∫ t in (0 : ℝ)..1, (H t (ϕ t (γ t)) + G t (γ t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [composeHamiltonian_apply, hinv t ht (γ t)]
    have hϕγ : Continuous fun t ↦ ϕ t (γ t) :=
      hϕ.continuous.comp (continuous_id.prodMk hγ.continuous)
    have hHη : Continuous fun t ↦ H t (ϕ t (γ t)) :=
      hH.continuous.comp (continuous_id.prodMk hϕγ)
    have hGγ : Continuous fun t ↦ G t (γ t) := hG.comp (continuous_id.prodMk hγ.continuous)
    rw [hcongr_HG, intervalIntegral.integral_add
      (hHη.intervalIntegrable 0 1) (hGγ.intervalIntegrable 0 1)]
  rw [hamiltonianAction_def, hamiltonianAction_def, hamiltonianAction_def, hHG]
  linarith [harea, hcongr, hint_split, hint_φ, hint_ω]

/-- **Basepoint-fixed loop action invariance.** Under the hypotheses of
`hamiltonianAction_composeHamiltonian`, if $\phi_t(0) = 0$ and $H_t(0) = 0$ for all $t \in [0, 1]$
and $\gamma(0) = 0 = \gamma(1)$, then the basepoint orbit $\alpha(t) = \phi_t(\gamma(0))$ has zero
action and $\mathcal{A}_{H \#_{\psi} G}(\phi(\gamma)) = \mathcal{A}_G(\gamma)$. -/
theorem hamiltonianAction_composeHamiltonian_of_apply_zero_eq_zero (ω : SymplecticForm V)
    {H G : ℝ → V → ℝ} {ϕ ψ : ℝ → V → V} {γ : ℝ → V}
    (hH : ContDiff ℝ 1 (uncurry H))
    (hG : Continuous (uncurry G))
    (hϕ : ContDiff ℝ 2 (uncurry ϕ))
    (hω : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y u v, ω (fderiv ℝ (ϕ t) y u) (fderiv ℝ (ϕ t) y v) = ω u v)
    (hϕt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      HasDerivAt (fun r ↦ ϕ r y) (ω.hamiltonianVectorField (H t) (ϕ t y)) t)
    (hϕ0 : ∀ y, ϕ 0 y = y)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ψ t (ϕ t y) = y)
    (hγ : ContDiff ℝ 2 γ)
    (hγ0 : γ 0 = 0)
    (hγ1 : γ 1 = 0)
    (hϕ_zero : ∀ t ∈ Icc (0 : ℝ) 1, ϕ t 0 = 0)
    (hH_zero : ∀ t ∈ Icc (0 : ℝ) 1, H t 0 = 0) :
    ω.hamiltonianAction H (fun t ↦ ϕ t (γ 0)) = 0 ∧
      ω.hamiltonianAction (composeHamiltonian ψ H G) (fun t ↦ ϕ t (γ t)) =
        ω.hamiltonianAction G γ := by
  have hγ10 : γ 1 = γ 0 := hγ1.trans hγ0.symm
  have hϕ1 : ϕ 1 (γ 0) = γ 0 := by
    rw [hγ0]
    exact hϕ_zero 1 ⟨zero_le_one, le_rfl⟩
  have hcocycle := (ω.hamiltonianAction_composeHamiltonian hH hG hϕ hω hϕt hϕ0 hinv hγ hγ10 hϕ1).2.2
  have hα_act : ω.hamiltonianAction H (fun t ↦ ϕ t (γ 0)) = 0 := by
    rw [hamiltonianAction_def, loopArea_def]
    have hderiv_zero : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun r ↦ ϕ r (γ 0)) t = 0 := fun t ht ↦ by
      have hev : (fun r ↦ ϕ r (γ 0)) =ᶠ[𝓝 t] fun _ ↦ (0 : V) := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
        rw [hγ0, hϕ_zero r hr]
      simpa using hev.deriv_eq
    have harea0 : ∫ t in (0 : ℝ)..1, ω (ϕ t (γ 0)) (deriv (fun r ↦ ϕ r (γ 0)) t) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [hderiv_zero t ht]
      exact map_zero (ω.toBilinForm (ϕ t (γ 0)))
    have hH0_int : ∫ t in (0 : ℝ)..1, H t (ϕ t (γ 0)) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [hγ0, hϕ_zero t ht, hH_zero t ht]
    rw [harea0, hH0_int]
    ring
  exact ⟨hα_act, by rw [hcocycle, hα_act, zero_add]⟩

end CocycleFlowAndAction

/-! ### Non-Vacuous Symplectic Shear Cocycle Witness on $\mathbb{R} \times \mathbb{R}$ -/

section SymplecticWitness

/-- Explicit symplectic shear cocycle witness on $(\mathbb{R} \times \mathbb{R}, \omega_0)$: for the
Hamiltonian $H_t(q, p) = \frac{1}{2} q^2$ generating the symplectic shear isotopy
$\phi_t(q, p) = (q, p - t q)$ with inverse $\psi_t(q, p) = (q, p + t q)$, every $C^2$ loop
$\gamma \colon \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ based at $\gamma(0) = \gamma(1) = 0$
satisfies $\mathcal{A}_{H \#_{\psi} G}(\phi(\gamma)) = \mathcal{A}_G(\gamma)$ for any continuous
time-dependent Hamiltonian $G$. -/
theorem stdSymplecticForm_hamiltonianAction_shear_cocycle
    {G : ℝ → ℝ × ℝ → ℝ} (hG : Continuous (uncurry G))
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 2 γ) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 0) :
    (stdSymplecticForm (V := ℝ)).hamiltonianAction
        (composeHamiltonian (fun t x ↦ (x.1, x.2 + t * x.1))
          (fun _ x ↦ (1 / 2 : ℝ) * x.1 ^ 2) G)
        (fun t ↦ ((γ t).1, (γ t).2 - t * (γ t).1)) =
      (stdSymplecticForm (V := ℝ)).hamiltonianAction G γ := by
  let H : ℝ → ℝ × ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x.1 ^ 2
  let ϕ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x ↦ (x.1, x.2 - t * x.1)
  let ψ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x ↦ (x.1, x.2 + t * x.1)
  have hH : ContDiff ℝ 1 (uncurry H) := contDiff_const.mul ((contDiff_snd.fst).pow 2)
  have hϕ : ContDiff ℝ 2 (uncurry ϕ) :=
    contDiff_snd.fst.prodMk (contDiff_snd.snd.sub (contDiff_fst.mul contDiff_snd.fst))
  have hfderiv_ϕ (t : ℝ) (y : ℝ × ℝ) :
      HasFDerivAt (ϕ t)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ - t • ContinuousLinearMap.fst ℝ ℝ ℝ)) y :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hasFDerivAt_fst.const_smul t))
  have hω : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y u v,
      (stdSymplecticForm (V := ℝ)) (fderiv ℝ (ϕ t) y u) (fderiv ℝ (ϕ t) y v) =
        (stdSymplecticForm (V := ℝ)) u v := fun t _ y u v ↦ by
    rw [(hfderiv_ϕ t y).fderiv]
    have hfst_sub_u :
        (ContinuousLinearMap.snd ℝ ℝ ℝ - t • ContinuousLinearMap.fst ℝ ℝ ℝ) u = u.2 - t * u.1 := rfl
    have hfst_sub_v :
        (ContinuousLinearMap.snd ℝ ℝ ℝ - t • ContinuousLinearMap.fst ℝ ℝ ℝ) v = v.2 - t * v.1 := rfl
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', hfst_sub_u,
      hfst_sub_v, stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hXH (t : ℝ) (x : ℝ × ℝ) :
      (stdSymplecticForm (V := ℝ)).hamiltonianVectorField (H t) x = (0, -x.1) := by
    have hd1 : HasDerivAt (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) x.1 x.1 := by
      simpa using ((hasDerivAt_pow 2 x.1).const_mul (1 / 2 : ℝ))
    have hd : HasFDerivAt (H t) ((innerSL ℝ x.1).coprod (innerSL ℝ (0 : ℝ))) x :=
      (hd1.hasFDerivAt.comp x hasFDerivAt_fst).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [mul_comm])
    simpa using stdSymplecticForm_hamiltonianVectorField hd
  have hϕt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      HasDerivAt (fun r ↦ ϕ r y)
        ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField (H t) (ϕ t y)) t := fun t _ y ↦ by
    rw [hXH t (ϕ t y)]
    have hd_mul : HasDerivAt (fun r : ℝ ↦ r * y.1) y.1 t := by
      simpa using (hasDerivAt_id t).mul_const y.1
    have hd2 : HasDerivAt (fun r : ℝ ↦ y.2 - r * y.1) (-y.1) t := by
      have hsub := (hasDerivAt_const t y.2).sub hd_mul
      rw [zero_sub] at hsub
      exact hsub
    exact (hasDerivAt_const t y.1).prodMk hd2
  have hϕ0 : ∀ y, ϕ 0 y = y := fun y ↦ by simp [ϕ]
  have hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ψ t (ϕ t y) = y := fun t _ y ↦ by
    ext <;> simp [ϕ, ψ]
  have hϕ_zero : ∀ t ∈ Icc (0 : ℝ) 1, ϕ t 0 = 0 := fun t _ ↦ by simp [ϕ]
  have hH_zero : ∀ t ∈ Icc (0 : ℝ) 1, H t 0 = 0 := fun _ _ ↦ by simp [H]
  exact ((stdSymplecticForm (V := ℝ)).hamiltonianAction_composeHamiltonian_of_apply_zero_eq_zero
    hH hG hϕ hω hϕt hϕ0 hinv hγ hγ0 hγ1 hϕ_zero hH_zero).2

end SymplecticWitness

end TauCeti.SymplecticForm

end
