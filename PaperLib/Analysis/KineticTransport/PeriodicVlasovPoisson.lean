/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PeriodicBox
public import PaperLib.Analysis.KineticTransport.VlasovMoments
public import PaperLib.Analysis.KineticTransport.VlasovPoisson

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Periodic Vlasov–Poisson, Pressureless Euler–Poisson, and Conservation Laws

In Lean with standard axioms, the periodic Vlasov–Poisson and pressureless Euler–Poisson systems
on $[0, L]^d$ and exact conservation laws along smooth periodic solutions:

1. **Systems and equivalences**: `KineticTransport.periodicBackgroundDensity`,
   `KineticTransport.IsPeriodicVlasovPoissonOn`, `KineticTransport.IsPeriodicPressurelessEPOn`,
   and equivalence between the non-conservative velocity form and the conservative momentum flux
   form of pressureless Euler–Poisson
   (`KineticTransport.isPeriodicPressurelessEPOn_momentum_conservative`).
2. **Clairaut commutativity and exact conservation laws**: exact conservation of total mass
   (`KineticTransport.periodicTotalMass_eq`), total momentum
   (`KineticTransport.periodicTotalMomentum_eq`), and total kinetic-plus-electrostatic energy
   (`KineticTransport.periodicTotalVlasovEnergy_eq`) along any
   `KineticTransport.IsPeriodicVlasovPoissonOn` solution with $C^1$ distribution and $C^2$
   potential.

## Main declarations

* `KineticTransport.periodicBackgroundDensity`, `KineticTransport.IsPeriodicVlasovPoissonOn`,
  `KineticTransport.IsPeriodicPressurelessEPOn`,
  `KineticTransport.isPeriodicPressurelessEPOn_momentum_conservative`.
* `KineticTransport.periodicTotalMass`, `KineticTransport.periodicTotalMass_eq`,
  `KineticTransport.periodicTotalMomentum`, `KineticTransport.periodicTotalMomentum_eq`,
  `KineticTransport.periodicTotalVlasovEnergy`, `KineticTransport.periodicTotalVlasovEnergy_eq`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.KineticTransport
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Periodic Vlasov–Poisson and Pressureless Euler–Poisson Systems -/

section Systems

/-- Neutralizing uniform background density $\bar{\rho}_0 = L^{-d} \int_{[0, L]^d}
\int_{\mathbb{R}^d} f_0(x, v)\, dv\, dx$. -/
def periodicBackgroundDensity (d : ℕ) (L : ℝ) (f₀ : Ed(d) → Ed(d) → ℝ) : ℝ :=
  (L ^ d)⁻¹ * ∫ x in periodicBox d L, ∫ v : Ed(d), f₀ x v

/-- Definitional unfolding of `periodicBackgroundDensity`. -/
theorem periodicBackgroundDensity_def (d : ℕ) (L : ℝ) (f₀ : Ed(d) → Ed(d) → ℝ) :
    periodicBackgroundDensity d L f₀ =
      (L ^ d)⁻¹ * ∫ x in periodicBox d L, ∫ v : Ed(d), f₀ x v := rfl

/-- Evaluation lemma for `periodicBackgroundDensity`. -/
@[simp, grind =]
theorem periodicBackgroundDensity_apply (d : ℕ) (L : ℝ) (f₀ : Ed(d) → Ed(d) → ℝ) :
    periodicBackgroundDensity d L f₀ =
      (L ^ d)⁻¹ * ∫ x in periodicBox d L, ∫ v : Ed(d), f₀ x v := rfl

/-- Clearing the $L^{-d}$ factor in `periodicBackgroundDensity` when $0 < L$. -/
theorem mul_periodicBackgroundDensity_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    (f₀ : Ed(d) → Ed(d) → ℝ) :
    L ^ d * periodicBackgroundDensity d L f₀ = ∫ x in periodicBox d L, ∫ v : Ed(d), f₀ x v := by
  rw [periodicBackgroundDensity_apply, mul_inv_cancel_left₀ (pow_ne_zero d hL.ne')]

/-- Classical $L$-periodic solution to the repulsive Vlasov–Poisson system on time set `I`
($0 \in I$, $I$ convex): $C^1$ nonnegative $f$ with locally-in-time compact velocity support and
$C^2$ potential $\varphi$ solving $\partial_t f + v \cdot \nabla_x f - \nabla_x \varphi \cdot
\nabla_v f = 0$ and $-\Delta_x \varphi = \rho - \bar{\rho}_0$. -/
structure IsPeriodicVlasovPoissonOn (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (I : Set ℝ) : Prop where
  hL : 0 < L
  h0 : (0 : ℝ) ∈ I
  hI_conv : Convex ℝ I
  hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ)
  hf_diff : ∀ t ∈ I, ∀ x v,
    DifferentiableAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (t, x, v)
  hf_nonneg : ∀ t ∈ I, ∀ x v, 0 ≤ f t x v
  hf_per : ∀ t ∈ I, ∀ v, IsBoxPeriodic d L (fun x ↦ f t x v)
  hf_supp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → f t x v = 0
  hφ_cd : ContDiffOn ℝ 2 (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (I ×ˢ univ)
  hφ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (t, x)
  hφ_per : ∀ t ∈ I, IsBoxPeriodic d L (φ t)
  h_vlasov : ∀ t ∈ I, ∀ x v,
    vlasovTransportEval d (fun s y ↦ -spatialGrad d (φ s) y) f t x v = 0
  h_poisson : ∀ t ∈ I, ∀ x,
    -spatialLaplacian d (φ t) x =
      vlasovMacroscopicDensity d f t x - periodicBackgroundDensity d L (f 0)

/-- Classical $L$-periodic solution to the pressureless Euler–Poisson system on time set `I`
($0 \in I$, $I$ convex): $C^1$ nonnegative density $\rho$ and velocity $u$, and $C^2$ potential
$\psi$ solving $\partial_t \rho + \nabla_x \cdot (\rho u) = 0$, $\partial_t u + (u \cdot \nabla_x) u
= -\nabla_x \psi$, and $-\Delta_x \psi = \rho - \bar{\rho}_0$. -/
structure IsPeriodicPressurelessEPOn (d : ℕ) (L : ℝ) (ρ : ℝ → Ed(d) → ℝ)
    (u : ℝ → Ed(d) → Ed(d)) (ψ : ℝ → Ed(d) → ℝ) (I : Set ℝ) : Prop where
  hL : 0 < L
  h0 : (0 : ℝ) ∈ I
  hI_conv : Convex ℝ I
  hρ_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ ρ p.1 p.2) (I ×ˢ univ)
  hρ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ ρ p.1 p.2) (t, x)
  hρ_nonneg : ∀ t ∈ I, ∀ x, 0 ≤ ρ t x
  hρ_per : ∀ t ∈ I, IsBoxPeriodic d L (ρ t)
  hu_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ u p.1 p.2) (I ×ˢ univ)
  hu_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ u p.1 p.2) (t, x)
  hu_per : ∀ t ∈ I, IsBoxPeriodic d L (u t)
  hψ_cd : ContDiffOn ℝ 2 (fun p : ℝ × Ed(d) ↦ ψ p.1 p.2) (I ×ˢ univ)
  hψ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ ψ p.1 p.2) (t, x)
  hψ_per : ∀ t ∈ I, IsBoxPeriodic d L (ψ t)
  h_cont : ∀ t ∈ I, ∀ x, deriv (fun s ↦ ρ s x) t + spatialDiv d (fun y ↦ ρ t y • u t y) x = 0
  h_mom : ∀ t ∈ I, ∀ x i,
    deriv (fun s ↦ u s x i) t + fderiv ℝ (fun y ↦ u t y i) x (u t x) = -spatialGrad d (ψ t) x i
  h_poisson : ∀ t ∈ I, ∀ x,
    -spatialLaplacian d (ψ t) x =
      ρ t x - (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ 0 y

private lemma hasDerivAt_time_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E → F}
    (hg : ∀ t x, DifferentiableAt ℝ (fun p : ℝ × E ↦ g p.1 p.2) (t, x)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ g s x) (fderiv ℝ (fun p : ℝ × E ↦ g p.1 p.2) (t, x) (1, 0)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hg t x).hasFDerivAt : HasFDerivAt (fun p : ℝ × E ↦ g p.1 p.2) _ (t, x)).comp_hasDerivAt
    t harg

/-- Conservative momentum form of pressureless Euler–Poisson:
$\partial_t (\rho u_i) + \nabla_x \cdot (\rho u_i u) = -\rho \partial_{x_i} \psi$. -/
theorem isPeriodicPressurelessEPOn_momentum_conservative {d : ℕ} {L : ℝ} {ρ : ℝ → Ed(d) → ℝ}
    {u : ℝ → Ed(d) → Ed(d)} {ψ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ u ψ I) {t : ℝ} (ht : t ∈ I) (x : Ed(d))
    (i : Fin d) :
    deriv (fun s ↦ ρ s x * u s x i) t +
        spatialDiv d (fun y ↦ (ρ t y * u t y i) • u t y) x =
      -(ρ t x * spatialGrad d (ψ t) x i) := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Ed(d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hρ_t : HasDerivAt (fun s ↦ ρ s x) (deriv (fun s ↦ ρ s x) t) t :=
    (show DifferentiableAt ℝ (fun s ↦ ρ s x) t by
      simpa only [Function.comp_def] using
        (hep.hρ_diff t ht x).comp t harg.differentiableAt).hasDerivAt
  have hu_da : DifferentiableAt ℝ (fun s ↦ u s x i) t := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (t, x)
      (hep.hu_diff t ht x)).comp t harg.differentiableAt
    have h1_eq : ((⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun p : ℝ × Ed(d) ↦ u p.1 p.2) ∘
        fun s : ℝ ↦ (s, x)) = fun s ↦ u s x i := funext fun _ ↦ rfl
    rwa [h1_eq] at h1
  have hu_t : HasDerivAt (fun s ↦ u s x i) (deriv (fun s ↦ u s x i) t) t := hu_da.hasDerivAt
  have hdt : deriv (fun s ↦ ρ s x * u s x i) t =
      deriv (fun s ↦ ρ s x) t * u t x i + ρ t x * deriv (fun s ↦ u s x i) t :=
    (hρ_t.mul hu_t).deriv
  have hρ_x : ContDiff ℝ 1 (ρ t) := by
    rw [← contDiffOn_univ]
    exact hep.hρ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨ht, mem_univ _⟩
  have hu_x : ContDiff ℝ 1 (u t) := by
    rw [← contDiffOn_univ]
    exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨ht, mem_univ _⟩
  have hui_x : ContDiff ℝ 1 (fun y ↦ u t y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_x
  have hρu_x : ContDiff ℝ 1 (fun y ↦ ρ t y • u t y) := hρ_x.smul hu_x
  have hdiv_eq : spatialDiv d (fun y ↦ (ρ t y * u t y i) • u t y) x =
      u t x i * spatialDiv d (fun y ↦ ρ t y • u t y) x +
        ρ t x * fderiv ℝ (fun y ↦ u t y i) x (u t x) := by
    have hsum : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ (ρ t y * u t y i) * u t y j) x (EuclideanSpace.single j 1) =
          u t x i * fderiv ℝ (fun y ↦ ρ t y * u t y j) x (EuclideanSpace.single j 1) +
          (ρ t x * u t x j) * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1) :=
      fun j ↦ by
        have hρu_j : DifferentiableAt ℝ (fun y ↦ ρ t y * u t y j) x :=
          (hρ_x.differentiable one_ne_zero x).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
              (hu_x.differentiable one_ne_zero x))
        have hui_d : DifferentiableAt ℝ (fun y ↦ u t y i) x :=
          hui_x.differentiable one_ne_zero x
        have hprod : (fun y ↦ (ρ t y * u t y i) * u t y j) =
            fun y ↦ u t y i * (ρ t y * u t y j) := funext fun y ↦ by ring
        rw [hprod, fderiv_fun_mul hui_d hρu_j]
        simp only [add_apply, smul_apply, smul_eq_mul]
    simp only [spatialDiv_apply, PiLp.smul_apply, smul_eq_mul]
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hu_exp : u t x = ∑ j : Fin d, u t x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hchain : ∑ j : Fin d, (ρ t x * u t x j) *
        fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1) =
        ρ t x * fderiv ℝ (fun y ↦ u t y i) x (u t x) := by
      calc ∑ j : Fin d, (ρ t x * u t x j) *
              fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1)
          = ρ t x * ∑ j : Fin d,
              u t x j * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ρ t x * fderiv ℝ (fun y ↦ u t y i) x
              (∑ j : Fin d, u t x j • EuclideanSpace.single j 1) := by
            simp [map_sum, map_smul, smul_eq_mul]
        _ = ρ t x * fderiv ℝ (fun y ↦ u t y i) x (u t x) := by rw [← hu_exp]
    rw [hchain]
  have hc := hep.h_cont t ht x
  have hm := hep.h_mom t ht x i
  rw [hdt, hdiv_eq]
  linear_combination u t x i * hc + ρ t x * hm

end Systems

/-! ### 2. Clairaut Commutativity and Exact Conservation Laws -/

section ConservationLaws

private theorem mem_closure_interior_prod_univ {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    (t, x) ∈ closure (interior (I ×ˢ (univ : Set (Ed(d))))) := by
  obtain ⟨a, b, hab, htab, hsub, _⟩ := exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
  have ht_cl : t ∈ closure (interior I) := by
    have hIoo_int : Ioo a b ⊆ interior I :=
      interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
    exact closure_mono hIoo_int (by simpa [closure_Ioo hab.ne] using htab)
  rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
  exact ⟨ht_cl, mem_univ x⟩

private theorem uniqueDiffOn_prod_univ_of_convex' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_nt : I.Nontrivial) :
    UniqueDiffOn ℝ (I ×ˢ (univ : Set E)) := by
  refine UniqueDiffOn.prod (fun t ht ↦ ?_) uniqueDiffOn_univ
  obtain ⟨a, b, hab, htab, hsub, _⟩ := exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
  exact (uniqueDiffOn_Icc hab t htab).mono hsub

private theorem hasDerivWithinAt_fderiv_spatial_of_contDiffOn {d : ℕ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_nt : I.Nontrivial) {φ : ℝ → Ed(d) → ℝ}
    (hφ_cd : ContDiffOn ℝ 2 (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (I ×ˢ univ))
    (hφ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (t, x))
    {t : ℝ} (ht : t ∈ I) (x e : Ed(d)) :
    HasDerivWithinAt (fun s ↦ fderiv ℝ (φ s) x e)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ φ s y) t) x e) I t := by
  let Φ : ℝ × Ed(d) → ℝ := fun p ↦ φ p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_prod_univ_of_convex' hI_conv hI_nt
  have hΦ_d1 : ContDiffOn ℝ 1 (fderivWithin ℝ Φ S) S :=
    hφ_cd.fderivWithin hUD (by norm_num)
  have hsymm : IsSymmSndFDerivWithinAt ℝ Φ S (t, x) :=
    (hφ_cd (t, x) ⟨ht, mem_univ _⟩).isSymmSndFDerivWithinAt (by simp) hUD
      (mem_closure_interior_prod_univ hI_conv hI_nt ht x) ⟨ht, mem_univ _⟩
  have hsymm_eq :
      fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x) ((1 : ℝ), (0 : Ed(d))) (0, e) =
      fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x) (0, e) ((1 : ℝ), (0 : Ed(d))) :=
    hsymm (1, 0) (0, e)
  have hfw_x : ∀ s ∈ I, ∀ y, fderivWithin ℝ Φ S (s, y) (0, e) = fderiv ℝ (φ s) y e := by
    intro s hs y
    rw [(hφ_diff s hs y).fderivWithin (hUD (s, y) ⟨hs, mem_univ _⟩)]
    have hcomp := ((hφ_diff s hs y).hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
    exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L e) hcomp.symm
  have hfw_t : ∀ y, fderivWithin ℝ Φ S (t, y) (1, 0) = deriv (fun s ↦ φ s y) t := by
    intro y
    rw [(hφ_diff t ht y).fderivWithin (hUD (t, y) ⟨ht, mem_univ _⟩)]
    have harg : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, (0 : Ed(d))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact ((hφ_diff t ht y).hasFDerivAt.comp_hasDerivAt t harg).deriv.symm
  have hdiff_fw : HasFDerivWithinAt (fderivWithin ℝ Φ S)
      (fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x)) S (t, x) :=
    ((hΦ_d1 (t, x) ⟨ht, mem_univ _⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hlhs : HasDerivWithinAt (fun s ↦ fderiv ℝ (φ s) x e)
      (fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x) (1, 0) (0, e)) I t := by
    have harg : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, (0 : Ed(d))) I t :=
      (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x)
    have hg_d : HasFDerivWithinAt (fun y : ℝ × Ed(d) ↦ fderivWithin ℝ Φ S y (0, e))
        (fderivWithin ℝ Φ S (t, x) ∘SL (0 : ℝ × Ed(d) →L[ℝ] ℝ × Ed(d)) +
          (fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x)).flip (0, e)) S (t, x) :=
      hdiff_fw.clm_apply (hasFDerivWithinAt_const (0, e) (t, x) S)
    have h1 := hg_d.comp_hasDerivWithinAt_of_eq t harg (fun s hs ↦ ⟨hs, mem_univ _⟩) rfl
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h1
    have h1' : HasDerivWithinAt (fun s ↦ fderivWithin ℝ Φ S (s, x) (0, e))
        (fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x) (1, 0) (0, e)) I t := by
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using h1
    exact h1'.congr (fun s hs ↦ (hfw_x s hs x).symm) (hfw_x t ht x).symm
  have hrhs : fderiv ℝ (fun y ↦ deriv (fun s ↦ φ s y) t) x e =
      fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x) (0, e) (1, 0) := by
    have h2 : HasFDerivAt (fun y ↦ fderivWithin ℝ Φ S (t, y) (1, 0))
        (((fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Ed(d)))).flip (1, 0)) x := by
      have harg : HasFDerivWithinAt (fun y ↦ (t, y))
          (ContinuousLinearMap.inr ℝ ℝ (Ed(d))) univ x :=
        ((hasFDerivWithinAt_const t x univ).prodMk (hasFDerivWithinAt_id x univ))
      have hcomp := (hdiff_fw.comp x harg fun y _ ↦ ⟨ht, mem_univ _⟩).clm_apply
        (hasFDerivWithinAt_const (1, 0) x univ)
      rw [hasFDerivWithinAt_univ] at hcomp
      simp only [ContinuousLinearMap.comp_zero, zero_add] at hcomp
      exact hcomp
    have h2' : HasFDerivAt (fun y ↦ deriv (fun s ↦ φ s y) t)
        (((fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Ed(d)))).flip (1, 0)) x :=
      h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hfw_t y).symm)
    simpa using congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L e) h2'.fderiv
  rw [hrhs, ← hsymm_eq]
  exact hlhs

private lemma hasDerivWithinAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {A : Set ℝ} {t : ℝ}
    (h : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) A t) :
    HasDerivWithinAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) A t := by
  classical
  induction s using Finset.induction with
  | empty => simp [hasDerivWithinAt_const]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Clairaut derivative identity in time for the spatial gradient of a $C^2$ function on
`I ×ˢ univ`. -/
theorem hasDerivWithinAt_spatialGrad_of_contDiffOn {d : ℕ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_nt : I.Nontrivial) {φ : ℝ → Ed(d) → ℝ}
    (hφ_cd : ContDiffOn ℝ 2 (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (I ×ˢ univ))
    (hφ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (t, x))
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    HasDerivWithinAt (fun s ↦ spatialGrad d (φ s) x)
      (spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) t) x) I t := by
  have hcoord : ∀ i : Fin d, HasDerivWithinAt (fun s ↦ spatialGrad d (φ s) x i)
      (spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) t) x i) I t := fun i ↦ by
    simpa only [spatialGrad_apply] using
      hasDerivWithinAt_fderiv_spatial_of_contDiffOn hI_conv hI_nt hφ_cd hφ_diff ht x
        (EuclideanSpace.single i 1)
  have hsum_eq : ∀ g : Ed(d), ∑ i : Fin d, g i • EuclideanSpace.single i (1 : ℝ) = g :=
    fun g ↦ by ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hsum_d := hasDerivWithinAt_finset_sum Finset.univ
    (fun i _ ↦ (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ)))
  exact (hsum_d.congr (fun s _ ↦ (hsum_eq (spatialGrad d (φ s) x)).symm)
    (hsum_eq (spatialGrad d (φ t) x)).symm).congr_deriv (hsum_eq _)

private lemma contDiff_time_deriv_of_contDiffOn {d : ℕ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_nt : I.Nontrivial) {φ : ℝ → Ed(d) → ℝ}
    (hφ_cd : ContDiffOn ℝ 2 (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (I ×ˢ univ))
    (hφ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ φ p.1 p.2) (t, x))
    {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ φ s y) t) := by
  let Φ : ℝ × Ed(d) → ℝ := fun p ↦ φ p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_of_convex' (E := Ed(d)) hI_conv hI_nt
  have hΦ_d1 : ContDiffOn ℝ 1 (fderivWithin ℝ Φ S) S := hφ_cd.fderivWithin hUD (by norm_num)
  have hslice : ContDiffOn ℝ 1 (fun y : Ed(d) ↦ fderivWithin ℝ Φ S (t, y) (1, 0)) univ :=
    (hΦ_d1.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨ht, mem_univ _⟩).clm_apply
      contDiffOn_const
  rw [contDiffOn_univ] at hslice
  have heq : (fun y ↦ deriv (fun s ↦ φ s y) t) = fun y ↦ fderivWithin ℝ Φ S (t, y) (1, 0) :=
    funext fun y ↦ by
      rw [(hφ_diff t ht y).fderivWithin (hUD (t, y) ⟨ht, mem_univ _⟩)]
      have harg : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, (0 : Ed(d))) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact ((hφ_diff t ht y).hasFDerivAt.comp_hasDerivAt t harg).deriv
  rw [heq]
  exact hslice

private lemma hasDerivWithinAt_periodicBox_integral {d : ℕ} {L : ℝ} (hL : 0 < L) {I : Set ℝ}
    (hI_conv : Convex ℝ I) {g g' : ℝ → Ed(d) → ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ))
    (hg'_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ))
    (hg_deriv : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r ↦ g r x) (g' s x) I s)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ∫ x in periodicBox d L, g s x)
      (∫ x in periodicBox d L, g' t x) I t := by
  classical
  by_cases hI_nt : I.Nontrivial
  · obtain ⟨a, b, hab, htab, hKI, hK_nhds⟩ :=
      exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
    let K := Icc a b
    have hcomp : IsCompact (K ×ˢ periodicBox d L) := isCompact_Icc.prod (isCompact_periodicBox d L)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hg'_cont.mono fun p hp ↦ ⟨hKI hp.1, mem_univ _⟩)
    let μ : Measure (Ed(d)) := volume.restrict (periodicBox d L)
    have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using measure_periodicBox_lt_top d L⟩
    let F : ℝ → Ed(d) → ℝ := fun s x ↦ if x ∈ periodicBox d L then g s x else 0
    let F' : ℝ → Ed(d) → ℝ := fun s x ↦ if x ∈ periodicBox d L then g' s x else 0
    have h_eq : ∀ s, (∫ x in periodicBox d L, g s x) = ∫ x, F s x ∂μ := fun s ↦ by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_periodicBox d L)] with x hx
      dsimp only [F]; split_ifs; rfl
    have h'_eq : (∫ x in periodicBox d L, g' t x) = ∫ x, F' t x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_periodicBox d L)] with x hx
      dsimp only [F']; split_ifs; rfl
    simp_rw [h_eq, h'_eq]
    refine hasDerivWithinAt_integral_of_dominated_nhdsWithin (μ := μ) (I := I) (K := K)
      (F := F) (F' := F') (bound := fun _ ↦ C) htab (convex_Icc a b) hK_nhds ?_ ?_ ?_
      (integrable_const C) ?_
    · exact fun s hs ↦ ((hg_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hKI hs, mem_univ _⟩).aestronglyMeasurable).indicator
        (measurableSet_periodicBox d L) |>.congr (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ periodicBox d L
          · dsimp only [F]; rw [indicator_of_mem hx]; split_ifs; rfl
          · dsimp only [F]; rw [indicator_of_notMem hx]; split_ifs; rfl)
    · have hgt : IntegrableOn (fun x ↦ g t x) (periodicBox d L) :=
        (hg_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht, mem_univ _⟩).continuousOn.integrableOn_compact (isCompact_periodicBox d L)
      refine hgt.congr_fun (fun x hx ↦ ?_) (measurableSet_periodicBox d L)
      dsimp only [F]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm
    · refine fun s hs x ↦ ?_
      by_cases hx : x ∈ periodicBox d L
      · dsimp only [F']; split_ifs; exact hC (s, x) ⟨hs, hx⟩
      · dsimp only [F']; split_ifs
        rw [norm_zero]
        exact (norm_nonneg _).trans (hC (t, 0) ⟨htab, zero_mem_periodicBox hL.le⟩)
    · refine fun s hs x ↦ ?_
      by_cases hx : x ∈ periodicBox d L
      · dsimp only [F, F']; split_ifs
        exact (hg_deriv s (hKI hs) x).mono hKI
      · dsimp only [F, F']; split_ifs
        exact hasDerivWithinAt_const s K (0 : ℝ)
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

private lemma isConstant_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI_conv : Convex ℝ I) {g : ℝ → E}
    (hg : ∀ t ∈ I, HasDerivWithinAt g 0 I t) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    g t = g s := by
  by_cases hI_nt : I.Nontrivial
  · refine hI_conv.is_const_of_fderivWithin_eq_zero (fun r hr ↦ (hg r hr).differentiableWithinAt)
      (fun r hr ↦ ?_) ht hs
    obtain ⟨a, b, hab, htab, hsub, _⟩ := exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt hr
    simp [((hg r hr).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hab r htab).mono hsub))]
  · have : t = s := by_contra fun hne ↦ hI_nt ⟨t, ht, s, hs, hne⟩
    rw [this]

/-- Joint continuity on $I \times \mathbb{R}^d$ of directional spatial derivatives of velocity
moments along a classical `IsPeriodicVlasovPoissonOn` solution. -/
theorem continuousOn_fderiv_integral_vel_mul {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I) (hI_nt : I.Nontrivial)
    (w : Ed(d) → ℝ) (hw : ContDiff ℝ 1 w) (e : Ed(d)) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ fderiv ℝ (fun y ↦ ∫ v : Ed(d), w v * f p.1 y v) p.2 e)
      (I ×ˢ univ) := by
  let F : ℝ × Ed(d) × Ed(d) → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  have hUD := uniqueDiffOn_prod_univ_of_convex' (E := Ed(d) × Ed(d)) vp.hI_conv hI_nt
  have hfd_cont : ContinuousOn (fderiv ℝ F) (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) := by
    refine (vp.hf_cd.continuousOn_fderivWithin hUD le_rfl).congr fun p hp ↦ ?_
    exact ((vp.hf_diff p.1 hp.1 p.2.1 p.2.2).fderivWithin (hUD p hp)).symm
  have hfx_eq : ∀ s ∈ I, ∀ x v : Ed(d),
      fderiv ℝ (fun y ↦ f s y v) x e = fderiv ℝ F (s, x, v) (0, e, 0) := fun s hs x v ↦ by
    have harg : HasFDerivAt (fun y : Ed(d) ↦ (s, y, v))
        ((0 : Ed(d) →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Ed(d))).prod
          (0 : Ed(d) →L[ℝ] Ed(d)))) x :=
      (hasFDerivAt_const s x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
    have hcomp := (vp.hf_diff s hs x v).hasFDerivAt.comp x harg
    exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L e) hcomp.fderiv
  have hg_cont : ContinuousOn (fun p : ℝ × Ed(d) × Ed(d) ↦ w p.2.2 * fderiv ℝ F p (0, e, 0))
      (I ×ˢ univ) :=
    (hw.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn.mul
      (hfd_cont.clm_apply continuousOn_const)
  have hsupp : ∀ K ⊆ I, IsCompact K →
      ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → w v * fderiv ℝ F (t, x, v) (0, e, 0) = 0 := by
    intro K hKI hKc
    obtain ⟨R, hR, hRs⟩ := vp.hf_supp K hKI hKc
    refine ⟨R + 1, by positivity, fun s hs x v hv ↦ ?_⟩
    have hsI := hKI hs
    rw [← hfx_eq s hsI x v]
    have hev : (fun y ↦ f s y v) = 0 := funext fun y ↦ hRs s hs y v (by linarith)
    simp [hev]
  have hc := continuousOn_integral_vel_of_compactSupport vp.hI_conv hg_cont hsupp
  refine hc.congr fun p hp ↦ ?_
  have hfd := (hasFDerivAt_integral_vel_mul vp.hf_cd vp.hf_supp w hw hp.1).2 p.2 e
  rw [hfd]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [hfx_eq p.1 hp.1 p.2 v]

/-- Velocity integrability of mass, momentum, kinetic energy, energy flux, and momentum flux
slices along any `IsPeriodicVlasovPoissonOn` solution. -/
theorem integrable_vel_of_vp {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    Integrable (f t x) ∧ Integrable (fun v ↦ f t x v • v) ∧
      Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v) ∧
      Integrable (fun v ↦ (‖v‖ ^ 2 * f t x v) • v) ∧
      ∀ i j : Fin d, Integrable (fun v ↦ v i * v j * f t x v) := by
  obtain ⟨R, _, hR⟩ := vp.hf_supp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  have hfc : Continuous (fun v : Ed(d) ↦ f t x v) :=
    vp.hf_cd.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      fun v ↦ ⟨ht, mem_univ _⟩
  refine ⟨?_, ?_, ?_, ?_, fun i j ↦ ?_⟩
  · exact integrable_of_compact_vel hfc R fun v hv ↦ hR t rfl x v hv
  · exact integrable_of_compact_vel (hfc.smul continuous_id) R fun v hv ↦ by simp [hR t rfl x v hv]
  · exact integrable_of_compact_vel ((continuous_norm.pow 2).mul hfc) R fun v hv ↦ by
      simp [hR t rfl x v hv]
  · exact integrable_of_compact_vel (((continuous_norm.pow 2).mul hfc).smul continuous_id) R
      fun v hv ↦ by simp [hR t rfl x v hv]
  · exact integrable_of_compact_vel
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul hfc)
      R fun v hv ↦ by simp [hR t rfl x v hv]

/-- Spatial $C^1$ regularity of macroscopic density, momentum density, momentum flux, and energy
flux along any `IsPeriodicVlasovPoissonOn` solution. -/
theorem contDiff_moments_of_vp {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (vlasovMacroscopicDensity d f t) ∧
      ContDiff ℝ 1 (vlasovMomentumDensity d f t) ∧
      (∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ vlasovMomentumFlux d f t x i j)) ∧
      ContDiff ℝ 1 (vlasovEnergyFlux d f t) := by
  have hρ := (hasFDerivAt_integral_vel_mul vp.hf_cd vp.hf_supp (fun _ ↦ 1) contDiff_const ht).1
  have hJi : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ vlasovMomentumDensity d f t x i) := fun i ↦ by
    have hci := (hasFDerivAt_integral_vel_mul vp.hf_cd vp.hf_supp
      (fun v ↦ v i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff ht).1
    have heq : (fun x ↦ vlasovMomentumDensity d f t x i) = fun x ↦ ∫ v : Ed(d), v i * f t x v :=
      funext fun x ↦ vlasovMomentumDensity_coord d f t x (integrable_vel_of_vp vp ht x).2.1 i
    rw [heq]
    exact hci
  have hJ : ContDiff ℝ 1 (vlasovMomentumDensity d f t) := by
    have hpi : ContDiff ℝ 1 (fun x (i : Fin d) ↦ vlasovMomentumDensity d f t x i) :=
      contDiff_pi.mpr hJi
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi
  have hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ vlasovMomentumFlux d f t x i j) := fun i j ↦ by
    simpa [vlasovMomentumFlux_apply] using (hasFDerivAt_integral_vel_mul vp.hf_cd vp.hf_supp
      (fun v ↦ v i * v j) ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff) ht).1
  have hQi : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ vlasovEnergyFlux d f t x i) := fun i ↦ by
    have hci := (hasFDerivAt_integral_vel_mul vp.hf_cd vp.hf_supp
      (fun v ↦ (1 / 2 : ℝ) * (v i * ‖v‖ ^ 2))
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
        (contDiff_norm_sq ℝ))) ht).1
    have heq : (fun x ↦ vlasovEnergyFlux d f t x i) =
        fun x ↦ ∫ v : Ed(d), ((1 / 2 : ℝ) * (v i * ‖v‖ ^ 2)) * f t x v := funext fun x ↦ by
      rw [vlasovEnergyFlux_coord d f t x (integrable_vel_of_vp vp ht x).2.2.2.1 i,
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    rw [heq]
    exact hci
  have hQ : ContDiff ℝ 1 (vlasovEnergyFlux d f t) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr hQi)
  refine ⟨?_, hJ, hM, hQ⟩
  simpa [vlasovMacroscopicDensity_def] using hρ

/-- Box periodicity $[0, L]^d$ of macroscopic density, momentum density, momentum flux, and energy
flux along any `IsPeriodicVlasovPoissonOn` solution. -/
theorem isBoxPeriodic_moments_of_vp {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {t : ℝ} (ht : t ∈ I) :
    IsBoxPeriodic d L (vlasovMacroscopicDensity d f t) ∧
      IsBoxPeriodic d L (vlasovMomentumDensity d f t) ∧
      (∀ i j : Fin d, IsBoxPeriodic d L (fun x ↦ vlasovMomentumFlux d f t x i j)) ∧
      IsBoxPeriodic d L (vlasovEnergyFlux d f t) := by
  refine ⟨fun x i ↦ ?_, fun x i ↦ ?_, fun j k x i ↦ ?_, fun x i ↦ ?_⟩
  · simp only [vlasovMacroscopicDensity_apply]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ vp.hf_per t ht v x i)
  · simp only [vlasovMomentumDensity_apply]
    exact integral_congr_ae (Eventually.of_forall fun v ↦
      congrArg (fun z ↦ z • v) (vp.hf_per t ht v x i))
  · simp only [vlasovMomentumFlux_apply]
    exact integral_congr_ae (Eventually.of_forall fun v ↦
      congrArg (fun z ↦ v j * v k * z) (vp.hf_per t ht v x i))
  · simp only [vlasovEnergyFlux_apply]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun v ↦
      congrArg (fun z ↦ (‖v‖ ^ 2 * z) • v) (vp.hf_per t ht v x i))

/-- Total mass on the periodic box $[0, L]^d$: $M(t) = \int_{[0, L]^d} \rho(t, x)\, dx$. -/
def periodicTotalMass (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x

/-- Definitional unfolding of `periodicTotalMass`. -/
theorem periodicTotalMass_def (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    periodicTotalMass d L f =
      fun t ↦ ∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x := rfl

/-- Evaluation lemma for `periodicTotalMass`. -/
@[simp, grind =]
theorem periodicTotalMass_apply (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) :
    periodicTotalMass d L f t = ∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x := rfl

/-- Zero time derivative of total mass along any `IsPeriodicVlasovPoissonOn` solution. -/
theorem hasDerivWithinAt_periodicTotalMass {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (periodicTotalMass d L f) 0 I t := by
  by_cases hI_nt : I.Nontrivial
  · have hρ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMacroscopicDensity d f p.1 p.2)
        (I ×ˢ univ) := by
      simpa [vlasovMacroscopicDensity_def] using
        continuousOn_integral_vel_of_compactSupport vp.hI_conv vp.hf_cd.continuousOn vp.hf_supp
    have hdiv_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ -spatialDiv d (vlasovMomentumDensity d f p.1) p.2) (I ×ˢ univ) := by
      have hcoord : ∀ j : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ fderiv ℝ (fun y ↦ vlasovMomentumDensity d f p.1 y j) p.2
            (EuclideanSpace.single j 1)) (I ×ˢ univ) := fun j ↦ by
        refine (continuousOn_fderiv_integral_vel_mul vp hI_nt (fun v ↦ v j)
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (EuclideanSpace.single j 1)).congr
          fun p hp ↦ ?_
        have heq : (fun y ↦ vlasovMomentumDensity d f p.1 y j) =
            fun y ↦ ∫ v : Ed(d), v j * f p.1 y v := funext fun y ↦
          vlasovMomentumDensity_coord d f p.1 y (integrable_vel_of_vp vp hp.1 y).2.1 j
        rw [heq]
      exact (continuousOn_finsetSum _ fun j _ ↦ hcoord j).neg
    have hderiv : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r ↦ vlasovMacroscopicDensity d f r x)
        (-spatialDiv d (vlasovMomentumDensity d f s) x) I s := fun s hs x ↦
      hasDerivWithinAt_vlasovMacroscopicDensity vp.hI_conv vp.hf_cd vp.hf_diff vp.hf_supp
        vp.h_vlasov hs x
    have hbox := hasDerivWithinAt_periodicBox_integral vp.hL vp.hI_conv hρ_cont hdiv_cont hderiv ht
    have hzero : (∫ x in periodicBox d L, -spatialDiv d (vlasovMomentumDensity d f t) x) = 0 := by
      rw [integral_neg, setIntegral_periodicBox_div_eq_zero vp.hL
        (contDiff_moments_of_vp vp ht).2.1 (isBoxPeriodic_moments_of_vp vp ht).2.1, neg_zero]
    rwa [hzero] at hbox
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

/-- Exact conservation of total mass along `IsPeriodicVlasovPoissonOn`. -/
theorem periodicTotalMass_eq {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {t : ℝ} (ht : t ∈ I) :
    periodicTotalMass d L f t = periodicTotalMass d L f 0 :=
  isConstant_of_hasDerivWithinAt_zero vp.hI_conv
    (fun _ hs ↦ hasDerivWithinAt_periodicTotalMass vp hs) ht vp.h0

/-- Total momentum on $[0, L]^d$: $P(t) = \int_{[0, L]^d} J(t, x)\, dx$. -/
def periodicTotalMomentum (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) : Ed(d) :=
  ∫ x in periodicBox d L, vlasovMomentumDensity d f t x

/-- Definitional unfolding of `periodicTotalMomentum`. -/
theorem periodicTotalMomentum_def (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    periodicTotalMomentum d L f =
      fun t ↦ ∫ x in periodicBox d L, vlasovMomentumDensity d f t x := rfl

/-- Evaluation lemma for `periodicTotalMomentum`. -/
@[simp, grind =]
theorem periodicTotalMomentum_apply (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) :
    periodicTotalMomentum d L f t =
      ∫ x in periodicBox d L, vlasovMomentumDensity d f t x := rfl

private lemma setIntegral_periodicBox_rho_mul_neg_grad_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    {ψ : Ed(d) → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_per : IsBoxPeriodic d L ψ)
    (c : ℝ) (i : Fin d) :
    ∫ x in periodicBox d L, (c - spatialLaplacian d ψ x) * (-spatialGrad d ψ x i) = 0 := by
  let e_i := EuclideanSpace.single i (1 : ℝ)
  have hψ_d1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by norm_num)
  have hψi_cd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ ψ x e_i) :=
    (hψ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hψi_per : IsBoxPeriodic d L (fun x ↦ fderiv ℝ ψ x e_i) := fun x j ↦
    hψ_per.fderiv_apply e_i x j
  have h0_i : ∫ x in periodicBox d L, fderiv ℝ ψ x e_i = 0 :=
    setIntegral_periodicBox_fderiv_single_eq_zero hL hψ_d1 hψ_per i
  have hLap_j : ∀ j : Fin d,
      ∫ x in periodicBox d L,
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1) *
          fderiv ℝ ψ x e_i = 0 := fun j ↦ by
    let e_j := EuclideanSpace.single j (1 : ℝ)
    have hψj_cd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ ψ x e_j) :=
      (hψ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hψj_per : IsBoxPeriodic d L (fun x ↦ fderiv ℝ ψ x e_j) := fun x k ↦
      hψ_per.fderiv_apply e_j x k
    have hibp := setIntegral_periodicBox_mul_fderiv_eq_neg hL hψi_cd hψj_cd hψi_per hψj_per j
    have hsymm : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_j) x e_i =
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_i) x e_j := fun x ↦ by
      have hs : IsSymmSndFDerivAt ℝ ψ x :=
        (hψ_cd.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
      have hcmp : ∀ e : Ed(d), fderiv ℝ (fun y ↦ fderiv ℝ ψ y e) x =
          (fderiv ℝ (fderiv ℝ ψ) x).flip e := fun e ↦ by
        have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) x :=
          (hψ_cd.contDiffAt (n := 2)).fderiv_right (by norm_num)
        have hres := ((h1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
          (hasFDerivAt_const e x)).fderiv
        simpa only [ContinuousLinearMap.comp_zero, zero_add] using hres
      rw [hcmp e_j, hcmp e_i]
      exact hs e_i e_j
    have hsq_zero := setIntegral_periodicBox_fderiv_single_eq_zero hL (hψj_cd.mul hψj_cd)
      (hψj_per.mul hψj_per) i
    have hderiv_sq : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_j * fderiv ℝ ψ y e_j) x e_i =
        2 * (fderiv ℝ ψ x e_j * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_j) x e_i) := fun x ↦ by
      rw [fderiv_fun_mul (hψj_cd.differentiable one_ne_zero x)
        (hψj_cd.differentiable one_ne_zero x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hsq_zero' : ∫ x in periodicBox d L,
        2 * (fderiv ℝ ψ x e_j * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_j) x e_i) = 0 := by
      rw [← hsq_zero]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (hderiv_sq x).symm)
    rw [integral_const_mul] at hsq_zero'
    have hprod_eq : ∫ x in periodicBox d L,
        fderiv ℝ ψ x e_j * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_i) x e_j = 0 := by
      have hcon : ∫ x in periodicBox d L,
          fderiv ℝ ψ x e_j * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_i) x e_j =
          ∫ x in periodicBox d L, fderiv ℝ ψ x e_j * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_j) x e_i :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hsymm x])
      rw [hcon]
      linarith
    have hibp' : ∫ x in periodicBox d L,
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_j) x e_j * fderiv ℝ ψ x e_i =
        -∫ x in periodicBox d L, fderiv ℝ ψ x e_j * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e_i) x e_j := by
      dsimp only [e_i, e_j] at hibp ⊢
      have hcomm : ∫ x in periodicBox d L,
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1) * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
          ∫ x in periodicBox d L,
            fderiv ℝ ψ x (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
                (EuclideanSpace.single j 1) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
      rw [hcomm, hibp]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [hibp', hprod_eq, neg_zero]
  have hK := isCompact_periodicBox d L
  have h_sum_int : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1) *
        fderiv ℝ ψ x e_i) (periodicBox d L) := fun j _ ↦
    (((((hψ_cd.fderiv_right (by norm_num)).clm_apply
      contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψi_cd.continuous).continuousOn.integrableOn_compact hK
  have hLap_int : IntegrableOn (fun x ↦ spatialLaplacian d ψ x * fderiv ℝ ψ x e_i)
      (periodicBox d L) := by
    simp_rw [spatialLaplacian_apply, Finset.sum_mul]
    exact integrable_finsetSum _ fun j hj ↦ h_sum_int j hj
  have hconst_int : IntegrableOn (fun x ↦ -(c * fderiv ℝ ψ x e_i)) (periodicBox d L) := by
    have hc : Continuous (fun x ↦ -(c * fderiv ℝ ψ x e_i)) :=
      (hψi_cd.continuous.const_mul c).neg
    exact hc.continuousOn.integrableOn_compact hK
  have hsplit : (fun x ↦ (c - spatialLaplacian d ψ x) * (-spatialGrad d ψ x i)) =
      fun x ↦ -(c * fderiv ℝ ψ x e_i) + spatialLaplacian d ψ x * fderiv ℝ ψ x e_i :=
    funext fun x ↦ by simp only [spatialGrad_apply]; ring
  rw [hsplit, integral_add hconst_int hLap_int, integral_neg, integral_const_mul, h0_i, mul_zero,
    neg_zero, zero_add]
  simp_rw [spatialLaplacian_apply, Finset.sum_mul]
  rw [integral_finsetSum _ h_sum_int]
  exact Finset.sum_eq_zero fun j _ ↦ hLap_j j

/-- Joint continuity on $I \times \mathbb{R}^d$ of the spatial gradient $\nabla_x \varphi$ along a
classical `IsPeriodicVlasovPoissonOn` solution. -/
theorem continuousOn_spatialGrad_of_vp {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    (hI_nt : I.Nontrivial) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ spatialGrad d (φ p.1) p.2) (I ×ˢ univ) := by
  let Φ : ℝ × Ed(d) → ℝ := fun p ↦ φ p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_of_convex' (E := Ed(d)) vp.hI_conv hI_nt
  have hΦ_d1 : ContinuousOn (fderiv ℝ Φ) S := by
    refine (vp.hφ_cd.continuousOn_fderivWithin hUD (by norm_num)).congr fun p hp ↦ ?_
    exact ((vp.hφ_diff p.1 hp.1 p.2).fderivWithin (hUD p hp)).symm
  have hcoord : ∀ i : Fin d, ContinuousOn (fun p : ℝ × Ed(d) ↦ spatialGrad d (φ p.1) p.2 i) S :=
    fun i ↦ by
      refine (hΦ_d1.clm_apply
        (continuousOn_const (c := ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))).congr
        fun p hp ↦ ?_
      rw [spatialGrad_apply]
      have hcomp := ((vp.hφ_diff p.1 hp.1 p.2).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
      exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hcomp
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
    (continuousOn_pi.mpr hcoord)

private lemma continuousOn_time_deriv_φ_of_vp {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    (hI_nt : I.Nontrivial) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ deriv (fun s ↦ φ s p.2) p.1) (I ×ˢ univ) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ deriv (fun s ↦ φ s p.2) p.1) (I ×ˢ univ) := by
  let Φ : ℝ × Ed(d) → ℝ := fun p ↦ φ p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_of_convex' (E := Ed(d)) vp.hI_conv hI_nt
  have hΦ_d1 : ContDiffOn ℝ 1 (fderivWithin ℝ Φ S) S :=
    vp.hφ_cd.fderivWithin hUD (by norm_num)
  have hcd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ deriv (fun s ↦ φ s p.2) p.1) S := by
    refine (hΦ_d1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : Ed(d)))))).congr
      fun p hp ↦ ?_
    rw [(vp.hφ_diff p.1 hp.1 p.2).fderivWithin (hUD p hp)]
    have harg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, (0 : Ed(d))) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((vp.hφ_diff p.1 hp.1 p.2).hasFDerivAt.comp_hasDerivAt p.1 harg).deriv
  exact ⟨hcd.continuousOn, hcd⟩

private lemma periodic_time_deriv_of_vp {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    (hI_nt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    IsBoxPeriodic d L (fun y ↦ deriv (fun s ↦ φ s y) t) := by
  intro x i
  let y := x + L • EuclideanSpace.single i 1
  obtain ⟨a, b, hab, htab, hsub, _⟩ := exists_Icc_subset_nhdsWithin_of_convex vp.hI_conv hI_nt ht
  have hargx : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Ed(d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hargy : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, (0 : Ed(d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hx_d : HasDerivAt (fun s ↦ φ s x) (deriv (fun s ↦ φ s x) t) t :=
    (show DifferentiableAt ℝ (fun s ↦ φ s x) t by
      simpa only [Function.comp_def] using
        (vp.hφ_diff t ht x).comp t hargx.differentiableAt).hasDerivAt
  have hy_d : HasDerivAt (fun s ↦ φ s y) (deriv (fun s ↦ φ s y) t) t :=
    (show DifferentiableAt ℝ (fun s ↦ φ s y) t by
      simpa only [Function.comp_def] using
        (vp.hφ_diff t ht y).comp t hargy.differentiableAt).hasDerivAt
  have hy_w : HasDerivWithinAt (fun s ↦ φ s y) (deriv (fun s ↦ φ s x) t) I t :=
    hx_d.hasDerivWithinAt.congr (fun s hs ↦ vp.hφ_per s hs x i) (vp.hφ_per t ht x i)
  exact (uniqueDiffOn_Icc hab t htab).eq_deriv _
    (hy_d.hasDerivWithinAt.mono hsub) (hy_w.mono hsub)

/-- Zero time derivative of total momentum along any `IsPeriodicVlasovPoissonOn` solution. -/
theorem hasDerivWithinAt_periodicTotalMomentum {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (periodicTotalMomentum d L f) 0 I t := by
  by_cases hI_nt : I.Nontrivial
  · have hcoord : ∀ i : Fin d,
        HasDerivWithinAt (fun s ↦ periodicTotalMomentum d L f s i) 0 I t := fun i ↦ by
      have hJ_int : ∀ s ∈ I, IntegrableOn (vlasovMomentumDensity d f s) (periodicBox d L) :=
        fun s hs ↦ (contDiff_moments_of_vp vp hs).2.1.continuous.continuousOn.integrableOn_compact
          (isCompact_periodicBox d L)
      have h_eq : ∀ s ∈ I, periodicTotalMomentum d L f s i =
          ∫ x in periodicBox d L, vlasovMomentumDensity d f s x i := fun s hs ↦ by
        simpa [periodicTotalMomentum_apply] using
          ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hJ_int s hs).integrable).symm
      have hg_cont : ContinuousOn
          (fun p : ℝ × Ed(d) ↦ vlasovMomentumDensity d f p.1 p.2 i) (I ×ˢ univ) := by
        have hg_mul : ContinuousOn (fun p : ℝ × Ed(d) × Ed(d) ↦ p.2.2 i * f p.1 p.2.1 p.2.2)
            (I ×ˢ univ) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (continuous_snd.comp continuous_snd)).continuousOn.mul vp.hf_cd.continuousOn
        have hg' := continuousOn_integral_vel_of_compactSupport
          (g := fun s x v ↦ v i * f s x v) vp.hI_conv hg_mul
          (fun K hKI hKc ↦ by
            obtain ⟨R, hR, hRs⟩ := vp.hf_supp K hKI hKc
            exact ⟨R, hR, fun s hs x v hv ↦ by simp [hRs s hs x v hv]⟩)
        refine hg'.congr fun p hp ↦ ?_
        exact vlasovMomentumDensity_coord d f p.1 p.2 (integrable_vel_of_vp vp hp.1 p.2).2.1 i
      have hg'_cont : ContinuousOn
          (fun p : ℝ × Ed(d) ↦
            -∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f p.1 y i j) p.2
              (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f p.1 p.2 * (-spatialGrad d (φ p.1) p.2 i))
          (I ×ˢ univ) := by
        have hM_cont : ∀ j : Fin d, ContinuousOn
            (fun p : ℝ × Ed(d) ↦ fderiv ℝ (fun y ↦ vlasovMomentumFlux d f p.1 y i j) p.2
              (EuclideanSpace.single j 1)) (I ×ˢ univ) := fun j ↦ by
          refine (continuousOn_fderiv_integral_vel_mul vp hI_nt (fun v ↦ v i * v j)
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
              (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
            (EuclideanSpace.single j 1)).congr fun p _ ↦ ?_
          simp [vlasovMomentumFlux_apply]
        have hρ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMacroscopicDensity d f p.1 p.2)
            (I ×ˢ univ) := by
          simpa [vlasovMacroscopicDensity_def] using
            continuousOn_integral_vel_of_compactSupport vp.hI_conv vp.hf_cd.continuousOn vp.hf_supp
        have hE_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ -spatialGrad d (φ p.1) p.2 i)
            (I ×ˢ univ) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            (continuousOn_spatialGrad_of_vp vp hI_nt)).neg
        exact ((continuousOn_finsetSum _ fun j _ ↦ hM_cont j).neg).add (hρ_cont.mul hE_cont)
      have hderiv : ∀ s ∈ I, ∀ x,
          HasDerivWithinAt (fun r ↦ vlasovMomentumDensity d f r x i)
            (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f s y i j) x
              (EuclideanSpace.single j 1) +
              vlasovMacroscopicDensity d f s x * (-spatialGrad d (φ s) x i)) I s :=
        fun s hs x ↦ hasDerivWithinAt_vlasovMomentumDensity vp.hI_conv vp.hf_cd vp.hf_diff
          vp.hf_supp vp.h_vlasov hs x i
      have hbox := hasDerivWithinAt_periodicBox_integral vp.hL vp.hI_conv hg_cont hg'_cont hderiv ht
      have hK := isCompact_periodicBox d L
      have hint1 : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦
          fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1))
          (periodicBox d L) := fun j _ ↦
        ((((contDiff_moments_of_vp vp ht).2.2.1 i j).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).continuousOn.integrableOn_compact hK
      have hsum_int : IntegrableOn (fun x ↦ -∑ j : Fin d,
          fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1))
          (periodicBox d L) :=
        (integrable_finsetSum _ fun j hj ↦ hint1 j hj).neg
      have hφ_t : ContDiff ℝ 2 (φ t) := by
        rw [← contDiffOn_univ]
        exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
      have hgrad_c : Continuous (fun x ↦ -(spatialGrad d (φ t) x i)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (contDiff_spatialGrad hφ_t (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous).neg
      have hρE_int : IntegrableOn (fun x ↦ vlasovMacroscopicDensity d f t x *
          (-spatialGrad d (φ t) x i)) (periodicBox d L) := by
        have hc : Continuous (fun x ↦ vlasovMacroscopicDensity d f t x *
            (-spatialGrad d (φ t) x i)) :=
          (contDiff_moments_of_vp vp ht).1.continuous.mul hgrad_c
        exact hc.continuousOn.integrableOn_compact hK
      have hzero : ∫ x in periodicBox d L,
          (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) = 0 := by
        rw [integral_add hsum_int hρE_int, integral_neg, integral_finsetSum _ hint1]
        have h1 : ∑ j : Fin d, ∫ x in periodicBox d L,
            fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ setIntegral_periodicBox_fderiv_single_eq_zero vp.hL
            ((contDiff_moments_of_vp vp ht).2.2.1 i j)
            ((isBoxPeriodic_moments_of_vp vp ht).2.2.1 i j) j
        have h2 : ∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x *
            (-spatialGrad d (φ t) x i) = 0 := by
          have hcon : ∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x *
              (-spatialGrad d (φ t) x i) =
              ∫ x in periodicBox d L, (periodicBackgroundDensity d L (f 0) -
                spatialLaplacian d (φ t) x) * (-spatialGrad d (φ t) x i) :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by
              have hp := vp.h_poisson t ht x
              dsimp only
              rw [show vlasovMacroscopicDensity d f t x =
                  periodicBackgroundDensity d L (f 0) - spatialLaplacian d (φ t) x by linarith])
          rw [hcon]
          exact setIntegral_periodicBox_rho_mul_neg_grad_eq_zero vp.hL hφ_t (vp.hφ_per t ht)
            (periodicBackgroundDensity d L (f 0)) i
        rw [h1, neg_zero, h2, add_zero]
      rw [hzero] at hbox
      exact hbox.congr (fun s hs ↦ h_eq s hs) (h_eq t ht)
    have hsum_eq : ∀ g : Ed(d), ∑ i : Fin d, g i • EuclideanSpace.single i (1 : ℝ) = g :=
      fun g ↦ by ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hsum_d := hasDerivWithinAt_finset_sum Finset.univ
      (fun i _ ↦ (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ)))
    have hzero_sum : (∑ i : Fin d, (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = 0 := by simp
    rw [hzero_sum] at hsum_d
    exact hsum_d.congr (fun s _ ↦ (hsum_eq (periodicTotalMomentum d L f s)).symm)
      (hsum_eq (periodicTotalMomentum d L f t)).symm
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

/-- Exact conservation of total momentum along `IsPeriodicVlasovPoissonOn`. -/
theorem periodicTotalMomentum_eq {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ} (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {t : ℝ} (ht : t ∈ I) :
    periodicTotalMomentum d L f t = periodicTotalMomentum d L f 0 :=
  isConstant_of_hasDerivWithinAt_zero vp.hI_conv
    (fun _ hs ↦ hasDerivWithinAt_periodicTotalMomentum vp hs) ht vp.h0

/-- Total kinetic plus electrostatic energy on $[0, L]^d$:
$\mathcal{E}(t) = \int_{[0, L]^d} E_{\mathrm{kin}}(t, x)\, dx +
\frac{1}{2} \int_{[0, L]^d} \|\nabla_x \varphi(t, x)\|^2\, dx$. -/
def periodicTotalVlasovEnergy (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (t : ℝ) : ℝ :=
  (∫ x in periodicBox d L, vlasovKineticEnergyDensity d f t x) +
    (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (φ t) x‖ ^ 2

/-- Definitional unfolding of `periodicTotalVlasovEnergy`. -/
theorem periodicTotalVlasovEnergy_def (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) :
    periodicTotalVlasovEnergy d L f φ = fun t ↦
      (∫ x in periodicBox d L, vlasovKineticEnergyDensity d f t x) +
        (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (φ t) x‖ ^ 2 := rfl

/-- Evaluation lemma for `periodicTotalVlasovEnergy`. -/
@[simp, grind =]
theorem periodicTotalVlasovEnergy_apply (d : ℕ) (L : ℝ)
    (f : ℝ → Ed(d) → Ed(d) → ℝ) (φ : ℝ → Ed(d) → ℝ) (t : ℝ) :
    periodicTotalVlasovEnergy d L f φ t =
      (∫ x in periodicBox d L, vlasovKineticEnergyDensity d f t x) +
        (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (φ t) x‖ ^ 2 := rfl

/-- Zero time derivative of total kinetic plus electrostatic energy along any
`IsPeriodicVlasovPoissonOn` solution. -/
theorem hasDerivWithinAt_periodicTotalVlasovEnergy {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (periodicTotalVlasovEnergy d L f φ) 0 I t := by
  by_cases hI_nt : I.Nontrivial
  · have hK := isCompact_periodicBox d L
    have hgrad_cont := continuousOn_spatialGrad_of_vp vp hI_nt
    have hdt_φ := continuousOn_time_deriv_φ_of_vp vp hI_nt
    have hρ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMacroscopicDensity d f p.1 p.2)
        (I ×ˢ univ) := by
      simpa [vlasovMacroscopicDensity_def] using
        continuousOn_integral_vel_of_compactSupport vp.hI_conv vp.hf_cd.continuousOn vp.hf_supp
    have hJ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMomentumDensity d f p.1 p.2)
        (I ×ˢ univ) := by
      have hcoord : ∀ i : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ vlasovMomentumDensity d f p.1 p.2 i) (I ×ˢ univ) := fun i ↦ by
        have hg_mul : ContinuousOn (fun p : ℝ × Ed(d) × Ed(d) ↦ p.2.2 i * f p.1 p.2.1 p.2.2)
            (I ×ˢ univ) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (continuous_snd.comp continuous_snd)).continuousOn.mul vp.hf_cd.continuousOn
        have hc := continuousOn_integral_vel_of_compactSupport
          (g := fun s x v ↦ v i * f s x v) vp.hI_conv hg_mul
          (fun K hKI hKc ↦ by
            obtain ⟨R, hR, hRs⟩ := vp.hf_supp K hKI hKc
            exact ⟨R, hR, fun s hs x v hv ↦ by simp [hRs s hs x v hv]⟩)
        refine hc.congr fun p hp ↦ ?_
        exact vlasovMomentumDensity_coord d f p.1 p.2 (integrable_vel_of_vp vp hp.1 p.2).2.1 i
      have hcont_symm : Continuous (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.continuous
      exact hcont_symm.comp_continuousOn (continuousOn_pi.mpr hcoord)
    have hdivJ_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ -spatialDiv d (vlasovMomentumDensity d f p.1) p.2) (I ×ˢ univ) := by
      have hcoord : ∀ j : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ fderiv ℝ (fun y ↦ vlasovMomentumDensity d f p.1 y j) p.2
            (EuclideanSpace.single j 1)) (I ×ˢ univ) := fun j ↦ by
        refine (continuousOn_fderiv_integral_vel_mul vp hI_nt (fun v ↦ v j)
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (EuclideanSpace.single j 1)).congr
          fun p hp ↦ ?_
        have heq : (fun y ↦ vlasovMomentumDensity d f p.1 y j) =
            fun y ↦ ∫ v : Ed(d), v j * f p.1 y v := funext fun y ↦
          vlasovMomentumDensity_coord d f p.1 y (integrable_vel_of_vp vp hp.1 y).2.1 j
        rw [heq]
      exact (continuousOn_finsetSum _ fun j _ ↦ hcoord j).neg
    have hEkin_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ vlasovKineticEnergyDensity d f p.1 p.2) (I ×ˢ univ) := by
      have hg_mul : ContinuousOn
          (fun p : ℝ × Ed(d) × Ed(d) ↦ (1 / 2 : ℝ) * ‖p.2.2‖ ^ 2 * f p.1 p.2.1 p.2.2)
          (I ×ˢ univ) :=
        ((continuous_const.mul ((continuous_norm.comp
          (continuous_snd.comp continuous_snd)).pow 2)).continuousOn).mul vp.hf_cd.continuousOn
      have hc := continuousOn_integral_vel_of_compactSupport
        (g := fun s x v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * f s x v) vp.hI_conv hg_mul
        (fun K hKI hKc ↦ by
          obtain ⟨R, hR, hRs⟩ := vp.hf_supp K hKI hKc
          exact ⟨R, hR, fun s hs x v hv ↦ by simp [hRs s hs x v hv]⟩)
      refine hc.congr fun p _ ↦ ?_
      rw [vlasovKineticEnergyDensity_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    have hdivQ_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ -spatialDiv d (vlasovEnergyFlux d f p.1) p.2) (I ×ˢ univ) := by
      have hcoord : ∀ j : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ fderiv ℝ (fun y ↦ vlasovEnergyFlux d f p.1 y j) p.2
            (EuclideanSpace.single j 1)) (I ×ˢ univ) := fun j ↦ by
        refine (continuousOn_fderiv_integral_vel_mul vp hI_nt
          (fun v ↦ (1 / 2 : ℝ) * (v j * ‖v‖ ^ 2))
          (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul
            (contDiff_norm_sq ℝ))) (EuclideanSpace.single j 1)).congr fun p hp ↦ ?_
        have heq : (fun y ↦ vlasovEnergyFlux d f p.1 y j) =
            fun y ↦ ∫ v : Ed(d), ((1 / 2 : ℝ) * (v j * ‖v‖ ^ 2)) * f p.1 y v := funext fun y ↦ by
          rw [vlasovEnergyFlux_coord d f p.1 y (integrable_vel_of_vp vp hp.1 y).2.2.2.1 j,
            ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
        rw [heq]
      exact (continuousOn_finsetSum _ fun j _ ↦ hcoord j).neg
    have hEkin'_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ -spatialDiv d (vlasovEnergyFlux d f p.1) p.2 +
          ⟪vlasovMomentumDensity d f p.1 p.2, -spatialGrad d (φ p.1) p.2⟫) (I ×ˢ univ) :=
      hdivQ_cont.add (hJ_cont.inner hgrad_cont.neg)
    have hEkin_deriv := hasDerivWithinAt_periodicBox_integral vp.hL vp.hI_conv
      hEkin_cont hEkin'_cont
      (fun s hs x ↦ hasDerivWithinAt_vlasovKineticEnergyDensity vp.hI_conv vp.hf_cd vp.hf_diff
        vp.hf_supp vp.h_vlasov hs x) ht
    have hEkin_t : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L, vlasovKineticEnergyDensity d f s x)
        (∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, -spatialGrad d (φ t) x⟫) I t := by
      have hint1 : IntegrableOn (fun x ↦ -spatialDiv d (vlasovEnergyFlux d f t) x)
          (periodicBox d L) := by
        have hc : Continuous (fun x ↦ -spatialDiv d (vlasovEnergyFlux d f t) x) :=
          (contDiff_spatialDiv (contDiff_moments_of_vp vp ht).2.2.2
            (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).neg.continuous
        exact hc.continuousOn.integrableOn_compact hK
      have hint2 : IntegrableOn (fun x ↦ ⟪vlasovMomentumDensity d f t x, -spatialGrad d (φ t) x⟫)
          (periodicBox d L) :=
        ((hJ_cont.inner hgrad_cont.neg).comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht, mem_univ _⟩).continuousOn.integrableOn_compact hK
      have hzero_Q : ∫ x in periodicBox d L, -spatialDiv d (vlasovEnergyFlux d f t) x = 0 := by
        rw [integral_neg, setIntegral_periodicBox_div_eq_zero vp.hL
          (contDiff_moments_of_vp vp ht).2.2.2 (isBoxPeriodic_moments_of_vp vp ht).2.2.2, neg_zero]
      rw [integral_add hint1 hint2, hzero_Q, zero_add] at hEkin_deriv
      exact hEkin_deriv
    have hdt_grad_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) p.1) p.2)
        (I ×ˢ univ) := by
      let S : Set (ℝ × Ed(d)) := I ×ˢ univ
      have hUD := uniqueDiffOn_prod_univ_of_convex' (E := Ed(d)) vp.hI_conv hI_nt
      have h_d1 : ContinuousOn (fderivWithin ℝ (fun p : ℝ × Ed(d) ↦
          deriv (fun s ↦ φ s p.2) p.1) S) S :=
        hdt_φ.2.continuousOn_fderivWithin hUD le_rfl
      have hcoord : ∀ i : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) p.1) p.2 i) S :=
        fun i ↦ by
          refine (h_d1.clm_apply
            (continuousOn_const (c := ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))).congr
            fun p hp ↦ ?_
          rw [spatialGrad_apply]
          have hd_x : ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ φ s y) p.1) :=
            contDiff_time_deriv_of_contDiffOn vp.hI_conv hI_nt vp.hφ_cd vp.hφ_diff hp.1
          have harg : HasFDerivWithinAt (fun y : Ed(d) ↦ (p.1, y))
              (ContinuousLinearMap.inr ℝ ℝ (Ed(d))) univ p.2 :=
            (hasFDerivWithinAt_const p.1 p.2 univ).prodMk (hasFDerivWithinAt_id p.2 univ)
          have hmap : MapsTo (fun y : Ed(d) ↦ (p.1, y)) univ S := fun _ _ ↦ ⟨hp.1, mem_univ _⟩
          have h1 : HasFDerivWithinAt (fun y ↦ deriv (fun s ↦ φ s y) p.1)
              ((fderivWithin ℝ (fun q : ℝ × Ed(d) ↦ deriv (fun s ↦ φ s q.2) q.1) S p).comp
                (ContinuousLinearMap.inr ℝ ℝ (Ed(d)))) univ p.2 := by
            simpa only [Function.comp_def] using
              ((hdt_φ.2 p hp).differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp
                p.2 harg hmap
          rw [hasFDerivWithinAt_univ] at h1
          have h2 := (hd_x.differentiable one_ne_zero p.2).hasFDerivAt
          have heq := h1.unique h2
          exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) heq.symm
      have hcont_symm : Continuous (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.continuous
      exact hcont_symm.comp_continuousOn (continuousOn_pi.mpr hcoord)
    have hD1_fixed : HasDerivWithinAt
        (fun s ↦ (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (φ s) x‖ ^ 2)
        (∫ x in periodicBox d L,
          ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫) I t := by
      have hg_cont : ContinuousOn
          (fun p : ℝ × Ed(d) ↦ (1 / 2 : ℝ) * ‖spatialGrad d (φ p.1) p.2‖ ^ 2) (I ×ˢ univ) :=
        continuousOn_const.mul ((hgrad_cont.norm).pow 2)
      have hg'_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦
          ⟪spatialGrad d (φ p.1) p.2, spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) p.1) p.2⟫)
          (I ×ˢ univ) :=
        hgrad_cont.inner hdt_grad_cont
      have hderiv : ∀ s ∈ I, ∀ x, HasDerivWithinAt
          (fun r ↦ (1 / 2 : ℝ) * ‖spatialGrad d (φ r) x‖ ^ 2)
          ⟪spatialGrad d (φ s) x, spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) s) x⟫ I s := by
        intro s hs x
        have hg := hasDerivWithinAt_spatialGrad_of_contDiffOn vp.hI_conv hI_nt vp.hφ_cd vp.hφ_diff
          hs x
        have hsq := (hg.norm_sq).const_mul (1 / 2 : ℝ)
        simpa [real_inner_comm] using hsq
      have hbox := hasDerivWithinAt_periodicBox_integral vp.hL vp.hI_conv hg_cont hg'_cont hderiv ht
      exact hbox.congr (fun s _ ↦ (integral_const_mul _ _).symm) (integral_const_mul _ _).symm
    have hφ_cd_t : ContDiff ℝ 2 (φ t) := by
      rw [← contDiffOn_univ]
      exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hD1_eq : ∫ x in periodicBox d L,
        ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫ =
        ∫ x in periodicBox d L, deriv (fun s ↦ φ s x) t *
          (vlasovMacroscopicDensity d f t x - periodicBackgroundDensity d L (f 0)) := by
      have hgr := setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad vp.hL
        (contDiff_time_deriv_of_contDiffOn vp.hI_conv hI_nt vp.hφ_cd vp.hφ_diff ht)
        hφ_cd_t (periodic_time_deriv_of_vp vp hI_nt ht) (vp.hφ_per t ht)
      have hswap : ∫ x in periodicBox d L,
          ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫ =
          ∫ x in periodicBox d L, deriv (fun s ↦ φ s x) t * (-spatialLaplacian d (φ t) x) := by
        rw [hgr]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
      rw [hswap]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [vp.h_poisson t ht x]
    have h_green : ∀ s ∈ I,
        (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (φ s) x‖ ^ 2 =
        (1 / 2 : ℝ) * ∫ x in periodicBox d L,
          φ s x * (vlasovMacroscopicDensity d f s x - periodicBackgroundDensity d L (f 0)) := by
      intro s hs
      have hφ_s : ContDiff ℝ 2 (φ s) := by
        rw [← contDiffOn_univ]
        exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩
      rw [setIntegral_periodicBox_norm_sq_spatialGrad_eq vp.hL hφ_s (vp.hφ_per s hs)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [vp.h_poisson s hs x]
    let c₀ := periodicBackgroundDensity d L (f 0)
    have hD2 : HasDerivWithinAt
        (fun s ↦ (1 / 2 : ℝ) * ∫ x in periodicBox d L,
          φ s x * (vlasovMacroscopicDensity d f s x - c₀))
        ((1 / 2 : ℝ) * ∫ x in periodicBox d L,
          (deriv (fun s ↦ φ s x) t * (vlasovMacroscopicDensity d f t x - c₀) +
            φ t x * (-spatialDiv d (vlasovMomentumDensity d f t) x))) I t := by
      have hg_cont : ContinuousOn
          (fun p : ℝ × Ed(d) ↦ φ p.1 p.2 * (vlasovMacroscopicDensity d f p.1 p.2 - c₀))
          (I ×ˢ univ) :=
        vp.hφ_cd.continuousOn.mul (hρ_cont.sub continuousOn_const)
      have hg'_cont : ContinuousOn
          (fun p : ℝ × Ed(d) ↦ deriv (fun s ↦ φ s p.2) p.1 *
            (vlasovMacroscopicDensity d f p.1 p.2 - c₀) +
            φ p.1 p.2 * (-spatialDiv d (vlasovMomentumDensity d f p.1) p.2)) (I ×ˢ univ) :=
        (hdt_φ.1.mul (hρ_cont.sub continuousOn_const)).add (vp.hφ_cd.continuousOn.mul hdivJ_cont)
      have hderiv : ∀ s ∈ I, ∀ x, HasDerivWithinAt
          (fun r ↦ φ r x * (vlasovMacroscopicDensity d f r x - c₀))
          (deriv (fun r ↦ φ r x) s * (vlasovMacroscopicDensity d f s x - c₀) +
            φ s x * (-spatialDiv d (vlasovMomentumDensity d f s) x)) I s := by
        intro s hs x
        have harg : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, (0 : Ed(d))) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
        have hφ_d : HasDerivWithinAt (fun r ↦ φ r x) (deriv (fun r ↦ φ r x) s) I s :=
          (show DifferentiableAt ℝ (fun r ↦ φ r x) s by
            simpa only [Function.comp_def] using
              (vp.hφ_diff s hs x).comp s harg.differentiableAt).hasDerivAt.hasDerivWithinAt
        have hρ_d : HasDerivWithinAt (fun r ↦ vlasovMacroscopicDensity d f r x - c₀)
            (-spatialDiv d (vlasovMomentumDensity d f s) x) I s :=
          ((hasDerivWithinAt_vlasovMacroscopicDensity vp.hI_conv vp.hf_cd vp.hf_diff vp.hf_supp
            vp.h_vlasov hs x).sub (hasDerivWithinAt_const s I c₀)).congr_deriv (by ring)
        exact hφ_d.mul hρ_d
      exact (hasDerivWithinAt_periodicBox_integral vp.hL vp.hI_conv hg_cont hg'_cont
        hderiv ht).const_mul (1 / 2 : ℝ)
    have hD2_congr := hD2.congr (fun s hs ↦ h_green s hs) (h_green t ht)
    obtain ⟨a, b, hab, htab, hsub, _⟩ :=
      exists_Icc_subset_nhdsWithin_of_convex vp.hI_conv hI_nt ht
    have hderiv_eq :
        ∫ x in periodicBox d L,
          ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫ =
        (1 / 2 : ℝ) * ∫ x in periodicBox d L,
          (deriv (fun s ↦ φ s x) t * (vlasovMacroscopicDensity d f t x - c₀) +
            φ t x * (-spatialDiv d (vlasovMomentumDensity d f t) x)) :=
      (uniqueDiffOn_Icc hab t htab).eq_deriv _ (hD1_fixed.mono hsub) (hD2_congr.mono hsub)
    have hint_A : IntegrableOn (fun x ↦ deriv (fun s ↦ φ s x) t *
        (vlasovMacroscopicDensity d f t x - c₀)) (periodicBox d L) := by
      have hcontA : Continuous (fun x ↦ deriv (fun s ↦ φ s x) t *
          (vlasovMacroscopicDensity d f t x - c₀)) :=
        (contDiff_time_deriv_of_contDiffOn vp.hI_conv hI_nt vp.hφ_cd vp.hφ_diff ht).continuous.mul
          ((contDiff_moments_of_vp vp ht).1.continuous.sub continuous_const)
      exact hcontA.continuousOn.integrableOn_compact hK
    have hint_B : IntegrableOn (fun x ↦ φ t x * (-spatialDiv d (vlasovMomentumDensity d f t) x))
        (periodicBox d L) := by
      have hcontB : Continuous (fun x ↦ φ t x * (-spatialDiv d (vlasovMomentumDensity d f t) x)) :=
        hφ_cd_t.continuous.mul ((contDiff_spatialDiv (contDiff_moments_of_vp vp ht).2.1
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).neg.continuous)
      exact hcontB.continuousOn.integrableOn_compact hK
    rw [hD1_eq, integral_add hint_A hint_B] at hderiv_eq
    have hD_val : ∫ x in periodicBox d L,
        ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun s ↦ φ s y) t) x⟫ =
        ∫ x in periodicBox d L, φ t x * (-spatialDiv d (vlasovMomentumDensity d f t) x) := by
      rw [hD1_eq]; linarith
    have hibp_J : ∫ x in periodicBox d L, φ t x * (-spatialDiv d (vlasovMomentumDensity d f t) x) =
        -∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, -spatialGrad d (φ t) x⟫ := by
      have h1 := setIntegral_periodicBox_mul_div_eq_neg_inner_grad vp.hL
        (hφ_cd_t.of_le (by norm_num)) (contDiff_moments_of_vp vp ht).2.1 (vp.hφ_per t ht)
        (isBoxPeriodic_moments_of_vp vp ht).2.1
      rw [show (fun x ↦ φ t x * (-spatialDiv d (vlasovMomentumDensity d f t) x)) =
          fun x ↦ -(φ t x * spatialDiv d (vlasovMomentumDensity d f t) x) from
          funext fun _ ↦ by ring,
        integral_neg, h1, neg_neg]
      have hswap : ∫ x in periodicBox d L,
          ⟪spatialGrad d (φ t) x, vlasovMomentumDensity d f t x⟫ =
          -∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, -spatialGrad d (φ t) x⟫ := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [real_inner_comm, inner_neg_right, neg_neg])
      exact hswap
    have hD1_final : HasDerivWithinAt
        (fun s ↦ (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (φ s) x‖ ^ 2)
        (-∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, -spatialGrad d (φ t) x⟫) I t := by
      rwa [hD_val, hibp_J] at hD1_fixed
    simpa only [periodicTotalVlasovEnergy_def, Pi.add_def] using
      (hEkin_t.add hD1_final).congr_deriv (by ring)
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

/-- Exact conservation of total kinetic plus electrostatic energy along
`IsPeriodicVlasovPoissonOn`. -/
theorem periodicTotalVlasovEnergy_eq {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I) {t : ℝ} (ht : t ∈ I) :
    periodicTotalVlasovEnergy d L f φ t =
      periodicTotalVlasovEnergy d L f φ 0 :=
  isConstant_of_hasDerivWithinAt_zero vp.hI_conv
    (fun _ hs ↦ hasDerivWithinAt_periodicTotalVlasovEnergy vp hs) ht vp.h0

end ConservationLaws

end KineticTransport
