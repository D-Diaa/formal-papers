module

public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.LagrangeSpace

import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Korn–Divergence Identities, Singular Vertices, and Scott–Vogelius Inf–Sup Stability

Establishes the exact homogeneous-Dirichlet Korn–divergence bilinear and quadratic norm identities
on arbitrary open sets $\Omega \subseteq \mathbb{R}^d$ (yielding Korn's first inequality and the
dimension-independent unit-constant bound $\|\mathrm{div}\, v\|_{L^2(\Omega)} \le \|\nabla v\|$),
proves congruent simplex cell volumes and the planar southeast-corner singular-vertex pressure
deficiency $\mathrm{div}([CG_{k,0}(\mathcal{T}_{2,N})]^2) \subsetneq DG_{k-1} \cap L^2_0((0,1)^2)$
for all $N \ge 1$ and $k \ge 1$, and formulates the mesh-independent Scott–Vogelius discrete
inf–sup predicate and three-dimensional conjecture ($k \ge 4$) together with supremum-quotient and
symmetric-strain equivalences and the unconditional $d = 1$ base case ($\beta = 1$).

## Main declarations

- `inner_w1pPartialDerivL_swap`, `norm_sobolevSymmStrainL_sobolevH10VecInclL_sq`,
  `inner_sobolevSymmStrainL_sobolevH10VecInclL`,
  `norm_sobolevSymmStrainL_sq_of_sobolevDivH10L_eq_zero`,
  `norm_sobolevSymmStrainL_sq_ne_norm_sobolevGradL_sq_of_sobolevDivH10L_eq_zero`,
  `korn_first_sobolevH10Vec`, `norm_sobolevDivH10L_sq_le_norm_sobolevGradL_sq`,
  `norm_sobolevDivH10L_le_norm_sobolevGradL`, `norm_sobolevDivL_sq_le_dim_mul_norm_sobolevGradL_sq`.
- `norm_sobolevGradL_sobolevH10VecInclL_pos_iff`,
  `norm_sobolevSymmStrainL_sobolevH10VecInclL_pos_iff`.
- `volume_interior_closedInterior_freudenthalSimplex_eq`, `freudenthalDivRangeSubmodule_two_lt`.
- `FreudenthalScottVogeliusInfSupAt`, `FreudenthalScottVogeliusInfSupConjecture`,
  `freudenthalScottVogeliusInfSupAt_iff_sSup`, `freudenthalScottVogeliusInfSupAt_iff_symmStrain`,
  `freudenthalScottVogeliusInfSupConjecture_iff_sSup`,
  `freudenthalScottVogeliusInfSupConjecture_iff_symmStrain`, `freudenthalScottVogeliusInfSupAt_one`.
-/

public section
noncomputable section
namespace FiniteElement
open Bornology MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev CubeH10Vec (d : ℕ) := SobolevH10Vec (unitCubeOpens d)

private abbrev CubeOpenLp (d : ℕ) := Lp ℝ 2 (volume.restrict (unitCubeOpen d))

/-! ### 1. Exact Homogeneous-Dirichlet Korn–Divergence Identity on General Open Sets -/

section GeneralOpenKorn
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma integral_lineDerivOp_mul {d : ℕ} {Ω : Opens (Euc d)} (α β : 𝓓(Ω, ℝ)) (v : Euc d) :
    ∫ x, (∂_{v} α : 𝓓(Ω, ℝ)) x * β x = -∫ x, α x * (∂_{v} β : 𝓓(Ω, ℝ)) x := by
  have hibp := ((hasWeakFDerivOn_testFunction (μ := volume) β).hasWeakLineDerivOn
    v).integral_lineDeriv_smul_eq_neg_integral_smul α
  have h1 : ∀ x, lineDeriv ℝ (α : Euc d → ℝ) x v • β x = (∂_{v} α : 𝓓(Ω, ℝ)) x * β x := fun x ↦ by
    rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
  have h2 : ∀ x, α x • innerSL ℝ (gradient (β : Euc d → ℝ) x) v =
      α x * (∂_{v} β : 𝓓(Ω, ℝ)) x := fun x ↦ by
    rw [smul_eq_mul, TestFunction.lineDerivOp_apply_eq_fderiv, innerSL_apply_apply]
    have h := congrArg (fun L : StrongDual ℝ (Euc d) ↦ L v)
      (toDual_gradient (f := (β : Euc d → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using congrArg (α x * ·) h
  simpa only [h1, h2] using hibp

/-- Swap symmetry of weak partial derivatives in $L^2(\Omega)$ on $W^{1,2}_0(\Omega)$. -/
theorem inner_w1pPartialDerivL_swap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i j : Fin d)
    (w₁ w₂ : W1p0 volume Ω 2) :
    ⟪w1pPartialDerivL j (w₁ : W1p volume Ω 2), w1pPartialDerivL i (w₂ : W1p volume Ω 2)⟫_ℝ =
      ⟪w1pPartialDerivL i (w₁ : W1p volume Ω 2), w1pPartialDerivL j (w₂ : W1p volume Ω 2)⟫_ℝ := by
  let emb := W1p.ofTestFunctionₗ volume Ω 2
  have htest : ∀ φ ψ : 𝓓(Ω, ℝ),
      ⟪w1pPartialDerivL j (emb φ), w1pPartialDerivL i (emb ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i (emb φ), w1pPartialDerivL j (emb ψ)⟫_ℝ := fun φ ψ ↦ by
    have hint (a b : Fin d) :
        ⟪w1pPartialDerivL a (emb φ), w1pPartialDerivL b (emb ψ)⟫_ℝ =
          ∫ x, (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x *
            (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x := by
      rw [L2.inner_def, integral_congr_ae (by
        filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae a φ,
          w1pPartialDerivL_ofTestFunctionₗ_ae b ψ] with x hx1 hx2
        rw [hx1, hx2, ← TestFunction.lineDerivOp_apply_eq_fderiv,
          ← TestFunction.lineDerivOp_apply_eq_fderiv, RCLike.inner_apply, conj_trivial, mul_comm])]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓(Ω, ℝ)) :=
          fun hm ↦ hx ((∂_{EuclideanSpace.single a (1 : ℝ)} φ).tsupport_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hint j i, hint i j, integral_lineDerivOp_mul φ _ _,
      TestFunction.lineDerivOp_comm ψ _ _, ← integral_lineDerivOp_mul φ _ _]
  have hs₁ : ∀ ψ : 𝓓(Ω, ℝ),
      ⟪w1pPartialDerivL j (w₁ : W1p volume Ω 2), w1pPartialDerivL i (emb ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i (w₁ : W1p volume Ω 2), w1pPartialDerivL j (emb ψ)⟫_ℝ := fun ψ ↦
    w1p0Submodule_subset_of_isClosed (isClosed_eq
      (Continuous.inner (w1pPartialDerivL j).continuous continuous_const)
      (Continuous.inner (w1pPartialDerivL i).continuous continuous_const)) (fun φ ↦ htest φ ψ)
      w₁.property
  exact w1p0Submodule_subset_of_isClosed (isClosed_eq
    (Continuous.inner continuous_const (w1pPartialDerivL i).continuous)
    (Continuous.inner continuous_const (w1pPartialDerivL j).continuous)) hs₁ w₂.property

private lemma inner_half_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a₁ a₂ b₁ b₂ : H) :
    ⟪(1 / 2 : ℝ) • (a₁ + a₂), (1 / 2 : ℝ) • (b₁ + b₂)⟫_ℝ =
      (1 / 4 : ℝ) * ⟪a₁, b₁⟫_ℝ + (1 / 4 : ℝ) * ⟪a₁, b₂⟫_ℝ +
        (1 / 4 : ℝ) * ⟪a₂, b₁⟫_ℝ + (1 / 4 : ℝ) * ⟪a₂, b₂⟫_ℝ := by
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right]
  simp only [conj_trivial]; ring

private lemma abstract_korn_div_inner {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (S₁ S₂ G₁ G₂ : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ H)))
    (D₁ D₂ : H) (A B : Fin d → Fin d → H)
    (hS₁ : ∀ i j, S₁ i j = (1 / 2 : ℝ) • (A i j + A j i))
    (hS₂ : ∀ i j, S₂ i j = (1 / 2 : ℝ) • (B i j + B j i))
    (hG₁ : ∀ i j, G₁ i j = A i j) (hG₂ : ∀ i j, G₂ i j = B i j)
    (hD₁ : D₁ = ∑ i : Fin d, A i i) (hD₂ : D₂ = ∑ j : Fin d, B j j)
    (hswap : ∀ i j, ⟪A i j, B j i⟫_ℝ = ⟪A i i, B j j⟫_ℝ) :
    ⟪S₁, S₂⟫_ℝ = (1 / 2 : ℝ) * ⟪G₁, G₂⟫_ℝ + (1 / 2 : ℝ) * ⟪D₁, D₂⟫_ℝ := by
  have hS : ⟪S₁, S₂⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d,
      ((1 / 4 : ℝ) * ⟪A i j, B i j⟫_ℝ + (1 / 4 : ℝ) * ⟪A i j, B j i⟫_ℝ +
        (1 / 4 : ℝ) * ⟪A j i, B i j⟫_ℝ + (1 / 4 : ℝ) * ⟪A j i, B j i⟫_ℝ) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS₁ i j, hS₂ i j]; exact inner_half_add (A i j) (A j i) (B i j) (B j i)
  have hG : ⟪G₁, G₂⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, ⟪A i j, B i j⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ by rw [hG₁ i j, hG₂ i j]
  have hD : ⟪D₁, D₂⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, ⟪A i j, B j i⟫_ℝ := by
    rw [hD₁, hD₂, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hswap i j).symm
  have hc : ∑ i : Fin d, ∑ j : Fin d, ⟪A j i, B i j⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪A i j, B j i⟫_ℝ := Finset.sum_comm
  have hf : ∑ i : Fin d, ∑ j : Fin d, ⟪A j i, B j i⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪A i j, B i j⟫_ℝ := Finset.sum_comm
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hS
  rw [hc, hf, ← hG, ← hD] at hS; linarith

/-- Exact homogeneous-Dirichlet Korn–divergence bilinear identity on any open set $\Omega$:
$\langle \varepsilon(u), \varepsilon(v) \rangle = \tfrac{1}{2}\langle \nabla u, \nabla v \rangle +
\tfrac{1}{2}\langle \mathrm{div}\, u, \mathrm{div}\, v \rangle$ for $u, v \in H^1_0(\Omega)$. -/
theorem inner_sobolevSymmStrainL_sobolevH10VecInclL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u v : SobolevH10Vec Ω) :
    ⟪sobolevSymmStrainL (sobolevH10VecInclL u), sobolevSymmStrainL (sobolevH10VecInclL v)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪sobolevGradL (sobolevH10VecInclL u), sobolevGradL (sobolevH10VecInclL v)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪sobolevDivH10L u, sobolevDivH10L v⟫_ℝ :=
  abstract_korn_div_inner _ _ _ _ _ _
    (fun i j ↦ w1pPartialDerivL j (u i : W1p volume Ω 2))
    (fun i j ↦ w1pPartialDerivL j (v i : W1p volume Ω 2))
    (fun i j ↦ (sobolevSymmStrainL_apply _ i j).trans (congrArg ((1 / 2 : ℝ) • ·)
      (congrArg₂ (· + ·) (congrArg (w1pPartialDerivL j) (sobolevH10VecInclL_apply u i))
        (congrArg (w1pPartialDerivL i) (sobolevH10VecInclL_apply u j)))))
    (fun i j ↦ (sobolevSymmStrainL_apply _ i j).trans (congrArg ((1 / 2 : ℝ) • ·)
      (congrArg₂ (· + ·) (congrArg (w1pPartialDerivL j) (sobolevH10VecInclL_apply v i))
        (congrArg (w1pPartialDerivL i) (sobolevH10VecInclL_apply v j)))))
    (fun i j ↦ (sobolevGradL_apply _ i j).trans
      (congrArg (w1pPartialDerivL j) (sobolevH10VecInclL_apply u i)))
    (fun i j ↦ (sobolevGradL_apply _ i j).trans
      (congrArg (w1pPartialDerivL j) (sobolevH10VecInclL_apply v i)))
    ((sobolevDivH10L_apply u).trans ((sobolevDivL_apply _).trans
      (Finset.sum_congr rfl fun i _ ↦
        congrArg (w1pPartialDerivL i) (sobolevH10VecInclL_apply u i))))
    ((sobolevDivH10L_apply v).trans ((sobolevDivL_apply _).trans
      (Finset.sum_congr rfl fun j _ ↦
        congrArg (w1pPartialDerivL j) (sobolevH10VecInclL_apply v j))))
    (fun i j ↦ inner_w1pPartialDerivL_swap i j (u i) (v j))

private lemma abstract_self_norm_sq {E₁ E₂ E₃ : Type*} [SeminormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [SeminormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [SeminormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] (x₁ : E₁) (x₂ : E₂) (x₃ : E₃)
    (h : ⟪x₁, x₁⟫_ℝ = (1 / 2 : ℝ) * ⟪x₂, x₂⟫_ℝ + (1 / 2 : ℝ) * ⟪x₃, x₃⟫_ℝ) :
    ‖x₁‖ ^ 2 = (1 / 2 : ℝ) * ‖x₂‖ ^ 2 + (1 / 2 : ℝ) * ‖x₃‖ ^ 2 := by
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h

/-- Exact homogeneous-Dirichlet quadratic Korn–divergence norm identity on any open set $\Omega$:
$\|\varepsilon(v)\|^2 = \tfrac{1}{2}\|\nabla v\|^2 + \tfrac{1}{2}\|\mathrm{div}\, v\|^2$. -/
theorem norm_sobolevSymmStrainL_sobolevH10VecInclL_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : SobolevH10Vec Ω) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖sobolevDivH10L v‖ ^ 2 :=
  abstract_self_norm_sq _ _ _ (inner_sobolevSymmStrainL_sobolevH10VecInclL v v)

/-- Divergence-free specialization: if $\mathrm{div}\, v = 0$ on $H^1_0(\Omega; \mathbb{R}^d)$,
then $\|\varepsilon(v)\|^2 = \tfrac{1}{2}\|\nabla v\|^2$. -/
theorem norm_sobolevSymmStrainL_sq_of_sobolevDivH10L_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {v : SobolevH10Vec Ω} (hdiv : sobolevDivH10L v = 0) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 := by
  have hd0 : ‖sobolevDivH10L v‖ ^ 2 = 0 := by
    rw [(congrArg norm hdiv).trans norm_zero, zero_pow two_ne_zero]
  linarith [norm_sobolevSymmStrainL_sobolevH10VecInclL_sq v]

/-- On a bounded open set $\Omega$, any nonzero solenoidal $v \in H^1_0(\Omega; \mathbb{R}^d)$
satisfies $\|\varepsilon(v)\|^2 \neq \|\nabla v\|^2$ (factor of $1/2$ cannot be omitted). -/
theorem norm_sobolevSymmStrainL_sq_ne_norm_sobolevGradL_sq_of_sobolevDivH10L_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {v : SobolevH10Vec Ω} (hdiv : sobolevDivH10L v = 0) (hv : v ≠ 0) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 ≠
      ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 := by
  have hne : ∀ a b : ℝ, 0 < b → a = (1 / 2 : ℝ) * b → a ≠ b := by intros; linarith
  obtain ⟨C, hC, hP⟩ := poincare_sobolevH10Vec (Ω := Ω) hΩ
  exact hne _ _ ((mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hP v))
    (norm_sobolevSymmStrainL_sq_of_sobolevDivH10L_eq_zero hdiv)

/-- Korn's first inequality on $H^1_0(\Omega; \mathbb{R}^d)$ for arbitrary open $\Omega$:
$\|\nabla v\|^2 \le 2 \|\varepsilon(v)\|^2$. -/
theorem korn_first_sobolevH10Vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) :
    ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 ≤
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 := by
  linarith [norm_sobolevSymmStrainL_sobolevH10VecInclL_sq v, sq_nonneg ‖sobolevDivH10L v‖]

/-- Sharp unit-constant homogeneous-Dirichlet divergence–gradient bound on $H^1_0(\Omega)$:
$\|\mathrm{div}\, v\|^2 \le \|\nabla v\|^2$ with constant $1$ independent of dimension $d$. -/
theorem norm_sobolevDivH10L_sq_le_norm_sobolevGradL_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : SobolevH10Vec Ω) :
    ‖sobolevDivH10L v‖ ^ 2 ≤ ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 := by
  have hle : ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 ≤
      ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevSymmStrainL_le_norm_sobolevGradL _) 2
  linarith [norm_sobolevSymmStrainL_sobolevH10VecInclL_sq v]

/-- Sharp unit-constant homogeneous-Dirichlet divergence–gradient norm inequality
$\|\mathrm{div}\, v\| \le \|\nabla v\|$ on $H^1_0(\Omega; \mathbb{R}^d)$. -/
theorem norm_sobolevDivH10L_le_norm_sobolevGradL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) :
    ‖sobolevDivH10L v‖ ≤ ‖sobolevGradL (sobolevH10VecInclL v)‖ :=
  le_of_sq_le_sq (norm_sobolevDivH10L_sq_le_norm_sobolevGradL_sq v) (norm_nonneg _)

/-- General $H^1(\Omega; \mathbb{R}^d)$ divergence–gradient bound
$\|\mathrm{div}\, u\|^2 \le d \|\nabla u\|^2$ without boundary conditions. -/
theorem norm_sobolevDivL_sq_le_dim_mul_norm_sobolevGradL_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) :
    ‖sobolevDivL u‖ ^ 2 ≤ (d : ℝ) * ‖sobolevGradL u‖ ^ 2 :=
  (norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq u).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevSymmStrainL_le_norm_sobolevGradL u) 2)
      (Nat.cast_nonneg d))

end GeneralOpenKorn

/-! ### 2. Strict Positivity of Gradient and Symmetric-Strain Norms on `unitCubeOpens d` -/

/-- On `unitCubeOpens d`, `0 < ‖sobolevGradL (sobolevH10VecInclL v)‖` iff `v ≠ 0`. -/
theorem norm_sobolevGradL_sobolevH10VecInclL_pos_iff {d : ℕ}
    (v : SobolevH10Vec (unitCubeOpens d)) :
    0 < ‖sobolevGradL (sobolevH10VecInclL v)‖ ↔ v ≠ 0 := by
  refine ⟨fun hpos h0 ↦ by rw [h0, map_zero, map_zero, norm_zero] at hpos; exact hpos.false,
    fun hv ↦ ?_⟩
  obtain ⟨C, hC, hP⟩ := poincare_sobolevH10Vec (Ω := unitCubeOpens d) (isBounded_unitCubeOpen d)
  have hsq_pos : 0 < ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 :=
    (mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hP v)
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    rw [← h0, zero_pow two_ne_zero] at hsq_pos; exact hsq_pos.false

/-- On `unitCubeOpens d`, `0 < ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖` iff `v ≠ 0`. -/
theorem norm_sobolevSymmStrainL_sobolevH10VecInclL_pos_iff {d : ℕ}
    (v : SobolevH10Vec (unitCubeOpens d)) :
    0 < ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ↔ v ≠ 0 := by
  refine ⟨fun hpos h0 ↦ by rw [h0, map_zero, map_zero, norm_zero] at hpos; exact hpos.false,
    fun hv ↦ ?_⟩
  have hg : 0 < ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2 :=
    sq_pos_of_pos ((norm_sobolevGradL_sobolevH10VecInclL_pos_iff v).mpr hv)
  have hs : 0 < ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 := by
    linarith [korn_first_sobolevH10Vec v]
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    rw [← h0, zero_pow two_ne_zero] at hs; exact hs.false

/-! ### 3. Congruent Cell Volumes and 2D Southeast-Corner Singular-Vertex Constraint -/

/-- Every Freudenthal–Kuhn simplex at resolution `(d, N)` has the same open-interior Lebesgue
volume as the reference simplex `(0, 1)`. -/
theorem volume_interior_closedInterior_freudenthalSimplex_eq {d N : ℕ} (hN : 1 ≤ N)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    volume (interior (freudenthalSimplex d N hN b π).closedInterior) =
      volume (interior (freudenthalSimplex d N hN 0 1).closedInterior) := by
  rw [volume_interior_closedInterior_freudenthalSimplex hN b π,
    volume_interior_closedInterior_freudenthalSimplex hN 0 1]
  have hmp : MeasurePreserving (freudenthalSubcubeIsometry d N b π) volume volume := by
    have hfun : (freudenthalSubcubeIsometry d N b π : Euc d → Euc d) =
        (freudenthalGridPoint d N b + ·) ∘ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π := by
      ext x r; simp [freudenthalSubcubeIsometry_apply]
    rw [hfun]
    exact (measurePreserving_add_left volume _).comp
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).measurePreserving
  have hpre : (freudenthalSubcubeIsometry d N b π) ⁻¹'
      (freudenthalSimplex d N hN b π).closedInterior =
      (freudenthalSimplex d N hN 0 1).closedInterior := by
    rw [← image_freudenthalSubcubeIsometry_closedInterior hN b π,
      Set.preimage_image_eq _ (freudenthalSubcubeIsometry d N b π).injective]
  rw [← hpre]
  exact (hmp.measure_preimage
    (freudenthalSimplex d N hN b π).isClosed_closedInterior.measurableSet.nullMeasurableSet).symm

private def seBase (N : ℕ) : Fin 2 → ℤ := ![((N - 1 : ℕ) : ℤ), 0]

private lemma seBase_mem {N : ℕ} (hN : 1 ≤ N) : seBase N ∈ cubeBaseFinset 2 N := by
  rw [mem_cubeBaseFinset_iff]; intro r; fin_cases r <;> simp [seBase] <;> omega

private lemma gradient_seCorner_eq_zero {N k : ℕ} (hN : 1 ≤ N) {f : Euc 2 → ℝ}
    (hf : IsFreudenthalCG0Fun 2 N hN k f) {p : Euc 2 → ℝ} (hp : p ∈ Module.polyFunSubmodule _ k)
    (hfp : Set.EqOn f p (freudenthalSimplex 2 N hN (seBase N) 1).closedInterior) :
    gradient p (WithLp.toLp 2 ![1, 0]) = 0 := by
  obtain ⟨_, hbdy0⟩ := isFreudenthalCG0Fun_iff.mp hf
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  have h1N_le : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  let e₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
  let e₁ : Euc 2 := WithLp.toLp 2 ![0, 1]
  have hd := (polyFun_differentiable_and_gradient_mem hp).1
  let γ₀ : ℝ → Euc 2 := fun t ↦ t • e₀
  let I : Set ℝ := Set.Icc (1 - 1 / (N : ℝ)) 1
  have hγ₀_zero : ∀ t ∈ I, p (γ₀ t) = 0 := fun t ⟨ht0, ht1⟩ ↦ by
    have hNt : (N : ℝ) - 1 ≤ (N : ℝ) * t := by
      have := mul_le_mul_of_nonneg_left ht0 hNpos.le
      have hmul : (N : ℝ) * (1 - 1 / (N : ℝ)) = (N : ℝ) - 1 := by field_simp [hNpos.ne']
      linarith
    have hcell : γ₀ t ∈ (freudenthalSimplex 2 N hN (seBase N) 1).closedInterior := by
      rw [mem_closedInterior_freudenthalSimplex_succ_iff]; refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · fin_cases r
        · simp only [Fin.zero_eta, γ₀, e₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            seBase, Int.cast_natCast, hsub]
          exact ⟨by linarith, by nlinarith⟩
        · simp [γ₀, e₀, seBase]
      · fin_cases r
        simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Fin.castSucc_zero, Equiv.Perm.coe_one,
          id_eq, γ₀, e₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
          seBase, Int.cast_zero, Int.cast_natCast, hsub]
        linarith
    have hbdy : γ₀ t ∈ unitCubeBoundary 2 := ⟨fun r ↦ by
      fin_cases r
      · simp only [Fin.zero_eta, γ₀, e₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩
      · simp [γ₀, e₀], fun ho ↦ (ho 1).1.ne' (by simp [γ₀, e₀])⟩
    exact (hfp hcell).symm.trans (hbdy0 _ hbdy)
  have hd0 : fderiv ℝ p e₀ e₀ = 0 := by
    have hmem : (1 : ℝ) ∈ I := ⟨by linarith, le_rfl⟩
    have hp1 : HasFDerivAt p (fderiv ℝ p e₀) (γ₀ 1) := by
      dsimp [γ₀]; rw [one_smul]; exact (hd e₀).hasFDerivAt
    have hγ1 : HasDerivAt γ₀ e₀ 1 := by simpa [γ₀] using (hasDerivAt_id (1 : ℝ)).smul_const e₀
    have h1 : HasDerivWithinAt (p ∘ γ₀) (fderiv ℝ p e₀ e₀) I 1 :=
      (hp1.comp_hasDerivAt 1 hγ1).hasDerivWithinAt
    have h2 : HasDerivWithinAt (p ∘ γ₀) 0 I 1 :=
      (hasDerivWithinAt_const (1 : ℝ) I (0 : ℝ)).congr hγ₀_zero (hγ₀_zero 1 hmem)
    have hu : UniqueDiffWithinAt ℝ I 1 := uniqueDiffOn_Icc (by linarith) 1 hmem
    exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)
  let γ₁ : ℝ → Euc 2 := fun t ↦ e₀ + t • e₁
  let J : Set ℝ := Set.Icc 0 (1 / (N : ℝ))
  have hγ₁_zero : ∀ t ∈ J, p (γ₁ t) = 0 := fun t ⟨ht0, ht1⟩ ↦ by
    have hNt1 : (N : ℝ) * t ≤ 1 := (le_div_iff₀' hNpos).mp ht1
    have hcell : γ₁ t ∈ (freudenthalSimplex 2 N hN (seBase N) 1).closedInterior := by
      rw [mem_closedInterior_freudenthalSimplex_succ_iff]; refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · fin_cases r
        · simp [γ₁, e₀, e₁, seBase, hsub]
        · simp only [Fin.mk_one, γ₁, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero, seBase, Int.cast_zero]
          exact ⟨by nlinarith, by linarith⟩
      · fin_cases r
        simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Fin.castSucc_zero, Equiv.Perm.coe_one,
          id_eq, γ₁, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, seBase, Int.cast_zero, Int.cast_natCast, hsub]
        linarith
    have hbdy : γ₁ t ∈ unitCubeBoundary 2 := ⟨fun r ↦ by
      fin_cases r
      · simp [γ₁, e₀, e₁]
      · simp only [Fin.mk_one, γ₁, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩, fun ho ↦ (ho 0).2.ne' (by simp [γ₁, e₀, e₁])⟩
    exact (hfp hcell).symm.trans (hbdy0 _ hbdy)
  have hd1 : fderiv ℝ p e₀ e₁ = 0 := by
    have hmem : (0 : ℝ) ∈ J := ⟨le_rfl, h1N_pos.le⟩
    have hp0 : HasFDerivAt p (fderiv ℝ p e₀) (γ₁ 0) := by
      dsimp [γ₁]; rw [zero_smul, add_zero]; exact (hd e₀).hasFDerivAt
    have hγ0 : HasDerivAt γ₁ e₁ 0 := by
      simpa [γ₁] using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add e₀
    have h1 : HasDerivWithinAt (p ∘ γ₁) (fderiv ℝ p e₀ e₁) J 0 :=
      (hp0.comp_hasDerivAt 0 hγ0).hasDerivWithinAt
    have h2 : HasDerivWithinAt (p ∘ γ₁) 0 J 0 :=
      (hasDerivWithinAt_const (0 : ℝ) J (0 : ℝ)).congr hγ₁_zero (hγ₁_zero 0 hmem)
    have hu : UniqueDiffWithinAt ℝ J 0 := uniqueDiffOn_Icc h1N_pos 0 hmem
    exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)
  have hdual (v : Euc 2) : ⟪gradient p e₀, v⟫_ℝ = fderiv ℝ p e₀ v := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  refine PiLp.ext fun r ↦ ?_; fin_cases r
  · have h : ⟪gradient p e₀, e₀⟫_ℝ = 0 := (hdual e₀).trans hd0
    simp only [PiLp.inner_apply, Fin.sum_univ_two, e₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial] at h
    simp only [Fin.zero_eta, PiLp.zero_apply]; linarith
  · have h : ⟪gradient p e₀, e₁⟫_ℝ = 0 := (hdual e₁).trans hd1
    simp only [PiLp.inner_apply, Fin.sum_univ_two, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial] at h
    simp only [Fin.mk_one, PiLp.zero_apply]; linarith

/-- **2D Corner Singular-Vertex Constraint**: for every mesh resolution $N \ge 1$ and polynomial
degree $k \ge 1$, the discrete divergence range on $(0, 1)^2$ is a strict subspace of the
zero-mean discontinuous Galerkin pressure space $DG_{k-1} \cap L^2_0((0, 1)^2)$. -/
theorem freudenthalDivRangeSubmodule_two_lt {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    freudenthalDivRangeSubmodule 2 N hN k <
      freudenthalDGSubmodule 2 N hN (k - 1) ⊓ l2ZeroMeanSubmodule (unitCubeOpens 2) := by
  refine lt_of_le_of_ne (freudenthalDivRangeSubmodule_le 2 N hN k) fun heq ↦ ?_
  let Upos := interior (freudenthalSimplex 2 N hN (seBase N) 1).closedInterior
  let Uneg := interior (freudenthalSimplex 2 N hN (seBase N) (Equiv.swap 0 1)).closedInterior
  have hswap_ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have h0 := Equiv.Perm.ext_iff.mp h 0; simp at h0
  have hdisj : Disjoint Upos Uneg :=
    disjoint_interior_closedInterior_freudenthalSimplex hN fun h ↦ hswap_ne (Prod.mk.inj h).2
  let μ := volume.restrict (unitCubeOpen 2)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hm_pos : MemLp (Upos.indicator fun _ ↦ (1 : ℝ)) 2 μ :=
    memLp_indicator_const 2 isOpen_interior.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top _ _))
  have hm_neg : MemLp (Uneg.indicator fun _ ↦ (1 : ℝ)) 2 μ :=
    memLp_indicator_const 2 isOpen_interior.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top _ _))
  let w : CubeOpenLp 2 := (hm_pos.sub hm_neg).toLp
    (Upos.indicator (fun _ ↦ (1 : ℝ)) - Uneg.indicator (fun _ ↦ (1 : ℝ)))
  have hc_mem (c : ℝ) : (fun _ : Euc 2 ↦ c) ∈ Module.polyFunSubmodule (Euc 2) (k - 1) :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (MvPolynomial.totalDegree_C c ▸ Nat.zero_le (k - 1)), fun _ ↦ by simp⟩
  have hw_dg : w ∈ freudenthalDGSubmodule 2 N hN (k - 1) := by
    rw [mem_freudenthalDGSubmodule_iff]; intro b hb π
    have hae_w := ae_restrict_of_ae_restrict_of_subset
      (interior_closedInterior_freudenthalSimplex_subset_unitCubeOpen hN hb π)
      (MemLp.coeFn_toLp (hm_pos.sub hm_neg))
    by_cases h1 : b = seBase N ∧ π = 1
    · rcases h1 with ⟨rfl, rfl⟩; refine ⟨fun _ ↦ 1, hc_mem 1, ?_⟩
      filter_upwards [hae_w, ae_restrict_mem isOpen_interior.measurableSet] with x hwx hxU
      rw [hwx, Pi.sub_apply, Set.indicator_of_mem hxU,
        Set.indicator_of_notMem (hdisj.notMem_of_mem_left hxU), sub_zero]
    · by_cases h2 : b = seBase N ∧ π = Equiv.swap 0 1
      · rcases h2 with ⟨rfl, rfl⟩; refine ⟨fun _ ↦ -1, hc_mem (-1), ?_⟩
        filter_upwards [hae_w, ae_restrict_mem isOpen_interior.measurableSet] with x hwx hxU
        rw [hwx, Pi.sub_apply, Set.indicator_of_notMem (hdisj.notMem_of_mem_right hxU),
          Set.indicator_of_mem hxU, zero_sub]
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        have hd1 : Disjoint (interior (freudenthalSimplex 2 N hN b π).closedInterior) Upos :=
          disjoint_interior_closedInterior_freudenthalSimplex hN
            fun h ↦ h1 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        have hd2 : Disjoint (interior (freudenthalSimplex 2 N hN b π).closedInterior) Uneg :=
          disjoint_interior_closedInterior_freudenthalSimplex hN
            fun h ↦ h2 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        filter_upwards [hae_w, ae_restrict_mem isOpen_interior.measurableSet] with x hwx hxU
        rw [hwx, Pi.sub_apply, Set.indicator_of_notMem (hd1.notMem_of_mem_left hxU),
          Set.indicator_of_notMem (hd2.notMem_of_mem_left hxU), sub_zero, Pi.zero_apply]
  have hw_zm : w ∈ l2ZeroMeanSubmodule (unitCubeOpens 2) := by
    rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top (volume_unitCubeOpens_lt_top 2)]
    change ∫ x, w x ∂μ = 0
    rw [integral_congr_ae (MemLp.coeFn_toLp (hm_pos.sub hm_neg))]
    simp only [Pi.sub_apply]
    rw [integral_sub (hm_pos.integrable one_le_two) (hm_neg.integrable one_le_two),
      integral_indicator_const _ isOpen_interior.measurableSet,
      integral_indicator_const _ isOpen_interior.measurableSet, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, measureReal_def, measureReal_def,
      Measure.restrict_apply isOpen_interior.measurableSet,
      Measure.restrict_apply isOpen_interior.measurableSet,
      inter_eq_left.mpr (interior_closedInterior_freudenthalSimplex_subset_unitCubeOpen hN
        (seBase_mem hN) 1),
      inter_eq_left.mpr (interior_closedInterior_freudenthalSimplex_subset_unitCubeOpen hN
        (seBase_mem hN) (Equiv.swap 0 1)),
      volume_interior_closedInterior_freudenthalSimplex_eq hN (seBase N) 1,
      volume_interior_closedInterior_freudenthalSimplex_eq hN (seBase N) (Equiv.swap 0 1),
      sub_self]
  have hw_div : w ∈ freudenthalDivRangeSubmodule 2 N hN k := heq.symm ▸ ⟨hw_dg, hw_zm⟩
  obtain ⟨v, hv, hvw⟩ := mem_freudenthalDivRangeSubmodule_iff.mp hw_div
  rw [mem_freudenthalCG0VecSubmodule_iff] at hv
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  obtain ⟨f₀, hf₀, hval₀⟩ := mem_freudenthalScalarCG0Submodule_iff.mp (hv 0)
  obtain ⟨f₁, hf₁, hval₁⟩ := mem_freudenthalScalarCG0Submodule_iff.mp (hv 1)
  obtain ⟨_, hcells₀⟩ := isFreudenthalCGFun_iff.mp hf₀.isFreudenthalCGFun
  obtain ⟨_, hcells₁⟩ := isFreudenthalCGFun_iff.mp hf₁.isFreudenthalCGFun
  obtain ⟨p₀, hp₀, hfp₀⟩ := hcells₀ (seBase N) (seBase_mem hN) 1
  obtain ⟨p₁, hp₁, hfp₁⟩ := hcells₁ (seBase N) (seBase_mem hN) 1
  have hp₀_deg : p₀ ∈ Module.polyFunSubmodule (Euc 2) ((k - 1) + 1) := hk_eq.symm ▸ hp₀
  have hp₁_deg : p₁ ∈ Module.polyFunSubmodule (Euc 2) ((k - 1) + 1) := hk_eq.symm ▸ hp₁
  have hdiv_poly : (fun x ↦ gradient p₀ x 0 + gradient p₁ x 1) = fun _ ↦ (1 : ℝ) := by
    refine polyFun_eq_of_ae_eq_interior_freudenthalSimplex hN (seBase N) 1
      (Submodule.add_mem _ ((polyFun_differentiable_and_gradient_mem hp₀_deg).2.2 0)
        ((polyFun_differentiable_and_gradient_mem hp₁_deg).2.2 1)) (hc_mem 1) ?_
    have hae_div : ∀ᵐ x ∂volume.restrict Upos,
        sobolevDivH10L v x = gradient p₀ x 0 + gradient p₁ x 1 := by
      rw [sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_two]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (interior_closedInterior_freudenthalSimplex_subset_unitCubeOpen hN (seBase_mem hN) 1)
          (Lp.coeFn_add (w1pPartialDerivL 0 (sobolevH10VecInclL v 0))
            (w1pPartialDerivL 1 (sobolevH10VecInclL v 1))),
        w1pPartialDerivL_ae_eq_gradient_cell hf₀.isFreudenthalCGFun hval₀ (seBase_mem hN) 1 hfp₀ 0,
        w1pPartialDerivL_ae_eq_gradient_cell hf₁.isFreudenthalCGFun hval₁ (seBase_mem hN) 1 hfp₁ 1]
        with x hadd h0 h1
      have hi0 : w1pPartialDerivL 0 (sobolevH10VecInclL v 0) x = gradient p₀ x 0 :=
        (congrArg (fun f : CubeOpenLp 2 ↦ f x)
          (congrArg (w1pPartialDerivL 0) (sobolevH10VecInclL_apply v 0))).trans h0
      have hi1 : w1pPartialDerivL 1 (sobolevH10VecInclL v 1) x = gradient p₁ x 1 :=
        (congrArg (fun f : CubeOpenLp 2 ↦ f x)
          (congrArg (w1pPartialDerivL 1) (sobolevH10VecInclL_apply v 1))).trans h1
      exact hadd.trans ((Pi.add_apply _ _ x).trans (congrArg₂ (· + ·) hi0 hi1))
    have hae_one : ∀ᵐ x ∂volume.restrict Upos, w x = 1 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (interior_closedInterior_freudenthalSimplex_subset_unitCubeOpen hN (seBase_mem hN) 1)
          (MemLp.coeFn_toLp (hm_pos.sub hm_neg)),
        ae_restrict_mem isOpen_interior.measurableSet] with x hwx hxU
      rw [hwx, Pi.sub_apply, Set.indicator_of_mem hxU,
        Set.indicator_of_notMem (hdisj.notMem_of_mem_left hxU), sub_zero]
    filter_upwards [hae_div, hae_one] with x hd1 hw1
    rw [← hd1, hvw, hw1]
  have h01 := congrFun hdiv_poly (WithLp.toLp 2 ![1, 0])
  have hg0 := congrArg (fun u : Euc 2 ↦ u 0) (gradient_seCorner_eq_zero hN hf₀ hp₀ hfp₀)
  have hg1 := congrArg (fun u : Euc 2 ↦ u 1) (gradient_seCorner_eq_zero hN hf₁ hp₁ hfp₁)
  simp only [PiLp.zero_apply] at hg0 hg1
  linarith

/-! ### 4. Scott–Vogelius Uniform Inf–Sup Conjecture, Equivalences, and $d = 1$ Base Case -/

/-- Uniform mesh-independent discrete inf–sup stability predicate on Freudenthal triangulations of
$(0, 1)^d$ at polynomial degree $k$. -/
def FreudenthalScottVogeliusInfSupAt (d k : ℕ) : Prop :=
  ∃ β > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : Lp ℝ 2 (volume.restrict (unitCubeOpen d))),
    q ∈ freudenthalDivRangeSubmodule d N hN k → q ≠ 0 →
      ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
        β * ‖q‖ * ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ

theorem freudenthalScottVogeliusInfSupAt_def (d k : ℕ) :
    FreudenthalScottVogeliusInfSupAt d k ↔
      ∃ β > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : Lp ℝ 2 (volume.restrict (unitCubeOpen d))),
        q ∈ freudenthalDivRangeSubmodule d N hN k → q ≠ 0 →
          ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
            β * ‖q‖ * ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ :=
  by exact Iff.rfl

@[simp, grind =] theorem freudenthalScottVogeliusInfSupAt_iff {d k : ℕ} :
    FreudenthalScottVogeliusInfSupAt d k ↔
      ∃ β > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : Lp ℝ 2 (volume.restrict (unitCubeOpen d))),
        q ∈ freudenthalDivRangeSubmodule d N hN k → q ≠ 0 →
          ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
            β * ‖q‖ * ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ :=
  by exact Iff.rfl

/-- Canonical open three-dimensional Scott–Vogelius uniform inf–sup conjecture on uniform
Freudenthal tetrahedral triangulations of $(0, 1)^3$ for polynomial degrees $k \ge 4$. -/
def FreudenthalScottVogeliusInfSupConjecture : Prop :=
  ∀ k : ℕ, 4 ≤ k → FreudenthalScottVogeliusInfSupAt 3 k

theorem freudenthalScottVogeliusInfSupConjecture_def :
    FreudenthalScottVogeliusInfSupConjecture ↔
      ∀ k : ℕ, 4 ≤ k → FreudenthalScottVogeliusInfSupAt 3 k := by exact Iff.rfl

@[simp, grind =] theorem freudenthalScottVogeliusInfSupConjecture_iff :
    FreudenthalScottVogeliusInfSupConjecture ↔
      ∀ k : ℕ, 4 ≤ k → FreudenthalScottVogeliusInfSupAt 3 k := by exact Iff.rfl

private abbrev scottVogeliusQuotientSet {d N : ℕ} (hN : 1 ≤ N) (k : ℕ) (q : CubeOpenLp d) :
    Set ℝ :=
  {r : ℝ | ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
    r = ⟪sobolevDivH10L v, q⟫_ℝ / ‖sobolevGradL (sobolevH10VecInclL v)‖}

private lemma bddAbove_scottVogeliusQuotientSet {d N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (q : CubeOpenLp d) : BddAbove (scottVogeliusQuotientSet hN k q) := by
  refine ⟨‖q‖, ?_⟩; rintro r ⟨v, _, hv_ne, rfl⟩
  rw [div_le_iff₀ ((norm_sobolevGradL_sobolevH10VecInclL_pos_iff v).mpr hv_ne), mul_comm]
  exact (real_inner_le_norm (sobolevDivH10L v) q).trans
    (mul_le_mul_of_nonneg_right (norm_sobolevDivH10L_le_norm_sobolevGradL v) (norm_nonneg q))

private lemma le_sSup_scottVogeliusQuotientSet {d N : ℕ} (hN : 1 ≤ N) (k : ℕ) {q : CubeOpenLp d}
    {c : ℝ} {v : CubeH10Vec d} (hv_mem : v ∈ freudenthalCG0VecSubmodule d N hN k) (hv_ne : v ≠ 0)
    (hbound : c * ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ) :
    c ≤ sSup (scottVogeliusQuotientSet hN k q) :=
  ((le_div_iff₀ ((norm_sobolevGradL_sobolevH10VecInclL_pos_iff v).mpr hv_ne)).mpr hbound).trans
    (le_csSup (bddAbove_scottVogeliusQuotientSet hN k q) ⟨v, hv_mem, hv_ne, rfl⟩)

private lemma exists_of_lt_sSup_scottVogeliusQuotientSet {d N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {q : CubeOpenLp d} {c : ℝ} {v₀ : CubeH10Vec d}
    (hv₀_mem : v₀ ∈ freudenthalCG0VecSubmodule d N hN k) (hv₀_ne : v₀ ≠ 0)
    (hlt : c < sSup (scottVogeliusQuotientSet hN k q)) :
    ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
      c * ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ := by
  have hne : (scottVogeliusQuotientSet hN k q).Nonempty := ⟨_, v₀, hv₀_mem, hv₀_ne, rfl⟩
  obtain ⟨_, ⟨v, hv_mem, hv_ne, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨v, hv_mem, hv_ne,
    ((lt_div_iff₀ ((norm_sobolevGradL_sobolevH10VecInclL_pos_iff v).mpr hv_ne)).mp hr).le⟩

private lemma zero_le_sSup_quotient_of_eq_zero {d N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {q : CubeOpenLp d} (hn : ‖q‖ = 0) : 0 ≤ sSup (scottVogeliusQuotientSet hN k q) := by
  refine Real.sSup_nonneg fun r hr ↦ ?_
  obtain ⟨v, _, _, rfl⟩ := hr
  have hin : ⟪sobolevDivH10L v, q⟫_ℝ = 0 := abs_eq_zero.mp <| le_antisymm
    ((abs_real_inner_le_norm (sobolevDivH10L v) q).trans_eq
      ((congrArg (‖sobolevDivH10L v‖ * ·) hn).trans (mul_zero _))) (abs_nonneg _)
  exact ((congrArg (· / ‖sobolevGradL (sobolevH10VecInclL v)‖) hin).trans (zero_div _)).symm.le

private lemma eq_zero_of_sobolevDivH10L_eq {d : ℕ} {v : CubeH10Vec d} {q : CubeOpenLp d}
    (hv : v = 0) (hdiv : sobolevDivH10L v = q) : q = 0 := by
  have h0 : (sobolevDivH10L v : CubeOpenLp d) = 0 := by rw [hv, map_zero]
  exact hdiv.symm.trans h0

private lemma infSupAt_imp_sSup {d k : ℕ} (h : FreudenthalScottVogeliusInfSupAt d k) :
    ∃ β > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : CubeOpenLp d),
      q ∈ freudenthalDivRangeSubmodule d N hN k →
        β * ‖q‖ ≤ sSup (scottVogeliusQuotientSet hN k q) := by
  obtain ⟨β, hβ, hinf⟩ := freudenthalScottVogeliusInfSupAt_iff.mp h
  refine ⟨β, hβ, fun N hN q hq ↦ ?_⟩
  by_cases hq0 : q = 0
  · exact ((congrArg (β * ·) ((congrArg norm hq0).trans norm_zero)).trans (mul_zero β)).trans_le
      (zero_le_sSup_quotient_of_eq_zero hN k ((congrArg norm hq0).trans norm_zero))
  · obtain ⟨v, hv_mem, hv_ne, hbound⟩ := hinf N hN q hq hq0
    exact le_sSup_scottVogeliusQuotientSet hN k hv_mem hv_ne hbound

private lemma sSup_imp_infSupAt {d k : ℕ}
    (h : ∃ β > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : CubeOpenLp d),
      q ∈ freudenthalDivRangeSubmodule d N hN k →
        β * ‖q‖ ≤ sSup (scottVogeliusQuotientSet hN k q)) :
    FreudenthalScottVogeliusInfSupAt d k := by
  obtain ⟨β, hβ, hsup⟩ := h
  refine freudenthalScottVogeliusInfSupAt_iff.mpr ⟨β / 2, half_pos hβ, fun N hN q hq hq0 ↦ ?_⟩
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := mem_freudenthalDivRangeSubmodule_iff.mp hq
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hq0 (eq_zero_of_sobolevDivH10L_eq h0 hv₀_eq)
  exact exists_of_lt_sSup_scottVogeliusQuotientSet hN k hv₀_mem hv₀_ne
    ((mul_lt_mul_of_pos_right (half_lt_self hβ) (norm_pos_iff.mpr hq0)).trans_le (hsup N hN q hq))

/-- Equivalence of `FreudenthalScottVogeliusInfSupAt d k` with the supremum-quotient discrete
inf–sup inequality over all pressures $q \in \mathrm{div}([CG_{k,0}(\mathcal{T}_N)]^d)$. -/
theorem freudenthalScottVogeliusInfSupAt_iff_sSup (d k : ℕ) :
    FreudenthalScottVogeliusInfSupAt d k ↔
      ∃ β > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : Lp ℝ 2 (volume.restrict (unitCubeOpen d))),
        q ∈ freudenthalDivRangeSubmodule d N hN k →
          β * ‖q‖ ≤ sSup {r : ℝ | ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
            r = ⟪sobolevDivH10L v, q⟫_ℝ / ‖sobolevGradL (sobolevH10VecInclL v)‖} :=
  ⟨infSupAt_imp_sSup, sSup_imp_infSupAt⟩

/-- Equivalence of `FreudenthalScottVogeliusInfSupConjecture` with the supremum-quotient discrete
inf–sup bound in dimension $d = 3$ for all $k \ge 4$. -/
theorem freudenthalScottVogeliusInfSupConjecture_iff_sSup :
    FreudenthalScottVogeliusInfSupConjecture ↔
      ∀ k : ℕ, 4 ≤ k → ∃ β > 0, ∀ (N : ℕ) (hN : 1 ≤ N)
        (q : Lp ℝ 2 (volume.restrict (unitCubeOpen 3))),
          q ∈ freudenthalDivRangeSubmodule 3 N hN k →
            β * ‖q‖ ≤ sSup {r : ℝ | ∃ v ∈ freudenthalCG0VecSubmodule 3 N hN k, v ≠ 0 ∧
              r = ⟪sobolevDivH10L v, q⟫_ℝ / ‖sobolevGradL (sobolevH10VecInclL v)‖} :=
  freudenthalScottVogeliusInfSupConjecture_iff.trans
    (forall₂_congr fun k _ ↦ freudenthalScottVogeliusInfSupAt_iff_sSup 3 k)

private lemma symmStrain_step_mp {d : ℕ} {β : ℝ} (hβ : 0 < β) (q : CubeOpenLp d)
    (v : CubeH10Vec d)
    (hbound : β * ‖q‖ * ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ) :
    β * ‖q‖ * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ :=
  (mul_le_mul_of_nonneg_left (norm_sobolevSymmStrainL_le_norm_sobolevGradL (sobolevH10VecInclL v))
    (mul_nonneg hβ.le (norm_nonneg q))).trans hbound

private lemma symmStrain_step_mpr {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (q : CubeOpenLp d)
    (v : CubeH10Vec d)
    (hbound : γ * ‖q‖ * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ) :
    (γ / Real.sqrt 2) * ‖q‖ * ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤
      ⟪sobolevDivH10L v, q⟫_ℝ := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : ∀ a : ℝ, (Real.sqrt 2 * a) ^ 2 = 2 * a ^ 2 := fun a ↦ by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have halg : ∀ a b : ℝ, (γ / Real.sqrt 2) * a * (Real.sqrt 2 * b) = γ * a * b := fun a b ↦ by
    calc (γ / Real.sqrt 2) * a * (Real.sqrt 2 * b)
        = (γ / Real.sqrt 2 * Real.sqrt 2) * a * b := by ring
      _ = γ * a * b := by rw [div_mul_cancel₀ γ hsqrt2.ne']
  have hkorn : ‖sobolevGradL (sobolevH10VecInclL v)‖ ≤
      Real.sqrt 2 * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ :=
    le_of_sq_le_sq ((korn_first_sobolevH10Vec v).trans_eq (hsq2 _).symm)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact ((mul_le_mul_of_nonneg_left hkorn
    (mul_nonneg (div_nonneg hγ.le hsqrt2.le) (norm_nonneg q))).trans_eq (halg _ _)).trans hbound

private lemma infSupAt_imp_symmStrain {d k : ℕ} (h : FreudenthalScottVogeliusInfSupAt d k) :
    ∃ γ > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : CubeOpenLp d),
      q ∈ freudenthalDivRangeSubmodule d N hN k → q ≠ 0 →
        ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
          γ * ‖q‖ * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ := by
  obtain ⟨β, hβ, hinf⟩ := h
  refine ⟨β, hβ, fun N hN q hq hq0 ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_ne, hbound⟩ := hinf N hN q hq hq0
  exact ⟨v, hv_mem, hv_ne, symmStrain_step_mp hβ q v hbound⟩

private lemma symmStrain_imp_infSupAt {d k : ℕ}
    (h : ∃ γ > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : CubeOpenLp d),
      q ∈ freudenthalDivRangeSubmodule d N hN k → q ≠ 0 →
        ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
          γ * ‖q‖ * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ) :
    FreudenthalScottVogeliusInfSupAt d k := by
  obtain ⟨γ, hγ, hinf⟩ := h
  refine ⟨γ / Real.sqrt 2, div_pos hγ (Real.sqrt_pos.mpr zero_lt_two), fun N hN q hq hq0 ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_ne, hbound⟩ := hinf N hN q hq hq0
  exact ⟨v, hv_mem, hv_ne, symmStrain_step_mpr hγ q v hbound⟩

/-- Equivalence of `FreudenthalScottVogeliusInfSupAt d k` with the uniform discrete inf–sup
condition phrased with the symmetric strain operator `sobolevSymmStrainL`. -/
theorem freudenthalScottVogeliusInfSupAt_iff_symmStrain (d k : ℕ) :
    FreudenthalScottVogeliusInfSupAt d k ↔
      ∃ γ > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (q : Lp ℝ 2 (volume.restrict (unitCubeOpen d))),
        q ∈ freudenthalDivRangeSubmodule d N hN k → q ≠ 0 →
          ∃ v ∈ freudenthalCG0VecSubmodule d N hN k, v ≠ 0 ∧
            γ * ‖q‖ * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ :=
  ⟨infSupAt_imp_symmStrain, symmStrain_imp_infSupAt⟩

/-- Equivalence of `FreudenthalScottVogeliusInfSupConjecture` with uniform symmetric-strain inf–sup
stability in dimension $d = 3$ for all $k \ge 4$. -/
theorem freudenthalScottVogeliusInfSupConjecture_iff_symmStrain :
    FreudenthalScottVogeliusInfSupConjecture ↔
      ∀ k : ℕ, 4 ≤ k → ∃ γ > 0, ∀ (N : ℕ) (hN : 1 ≤ N)
        (q : Lp ℝ 2 (volume.restrict (unitCubeOpen 3))),
          q ∈ freudenthalDivRangeSubmodule 3 N hN k → q ≠ 0 →
            ∃ v ∈ freudenthalCG0VecSubmodule 3 N hN k, v ≠ 0 ∧
              γ * ‖q‖ * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤ ⟪sobolevDivH10L v, q⟫_ℝ :=
  freudenthalScottVogeliusInfSupConjecture_iff.trans
    (forall₂_congr fun k _ ↦ freudenthalScottVogeliusInfSupAt_iff_symmStrain 3 k)

private lemma norm_sobolevGradL_eq_norm_sobolevDivH10L_one (v : SobolevH10Vec (unitCubeOpens 1)) :
    ‖sobolevGradL (sobolevH10VecInclL v)‖ = ‖sobolevDivH10L v‖ := by
  let u := sobolevH10VecInclL v
  have hL : ‖sobolevGradL u‖ ^ 2 = ‖w1pPartialDerivL 0 (u 0)‖ ^ 2 := by
    have h1 : ‖sobolevGradL u‖ ^ 2 = ∑ i : Fin 1, ∑ j : Fin 1, ‖w1pPartialDerivL j (u i)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun j _ ↦ by rw [sobolevGradL_apply]
    rw [h1, Fin.sum_univ_one, Fin.sum_univ_one]
  have hR : sobolevDivH10L v = w1pPartialDerivL 0 (u 0) :=
    (sobolevDivH10L_apply v).trans ((sobolevDivL_apply u).trans
      (Fin.sum_univ_one fun i : Fin 1 ↦ w1pPartialDerivL i (u i)))
  have hsq : ‖sobolevGradL u‖ ^ 2 = ‖sobolevDivH10L v‖ ^ 2 := hL.trans (congrArg (‖·‖ ^ 2) hR.symm)
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma norm_eq_of_sobolevDivH10L_eq {d : ℕ} {v : CubeH10Vec d} {q : CubeOpenLp d}
    (hdiv : sobolevDivH10L v = q) : ‖q‖ = ‖sobolevDivH10L v‖ := by
  simp only [Lp.norm_def]
  exact congrArg (fun f : CubeOpenLp d ↦ (eLpNorm f 2 (volume.restrict (unitCubeOpen d))).toReal)
    hdiv.symm

private lemma inner_eq_norm_sq_of_sobolevDivH10L_eq {d : ℕ} {v : CubeH10Vec d} {q : CubeOpenLp d}
    (hdiv : sobolevDivH10L v = q) : ⟪sobolevDivH10L v, q⟫_ℝ = ‖sobolevDivH10L v‖ ^ 2 := by
  have h1 : ⟪sobolevDivH10L v, (sobolevDivH10L v : CubeOpenLp d)⟫_ℝ = ⟪sobolevDivH10L v, q⟫_ℝ :=
    congrArg (fun f : CubeOpenLp d ↦ ⟪sobolevDivH10L v, f⟫_ℝ) hdiv
  exact h1.symm.trans (real_inner_self_eq_norm_sq (sobolevDivH10L v))

/-- Unconditional $d = 1$ base case with sharp constant $\beta = 1$: in one spatial dimension,
`FreudenthalScottVogeliusInfSupAt 1 k` holds for every polynomial degree $k \in \mathbb{N}$. -/
theorem freudenthalScottVogeliusInfSupAt_one (k : ℕ) : FreudenthalScottVogeliusInfSupAt 1 k := by
  have halg1 : ∀ a b c : ℝ, a = c → b = c → 1 * a * b = c ^ 2 := fun a b c ha hb ↦ by
    subst ha; subst hb; ring
  refine freudenthalScottVogeliusInfSupAt_iff.mpr ⟨1, zero_lt_one, fun N hN q hq hq0 ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_eq⟩ := mem_freudenthalDivRangeSubmodule_iff.mp hq
  exact ⟨v, hv_mem, fun h0 ↦ hq0 (eq_zero_of_sobolevDivH10L_eq h0 hv_eq),
    (halg1 _ _ _ (norm_eq_of_sobolevDivH10L_eq hv_eq)
      (norm_sobolevGradL_eq_norm_sobolevDivH10L_one v)).trans_le
      (inner_eq_norm_sq_of_sobolevDivH10L_eq hv_eq).symm.le⟩

end FiniteElement
end
