module

public import PaperLib.Analysis.MicrolocalRadialPropagation.HalfSpaceCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euclidean Symplectic and Collar-Scaled Poisson Brackets

Constructs the standard Euclidean symplectic Poisson bracket on $\mathbb{R}^{n + 1}_x \times
\mathbb{R}^{n + 1}_\xi$, proves invariance under cotangent lifts of local diffeomorphisms, derives
the collar frequency-scaling pullback identity, and computes the fundamental generator brackets for
base functions and linear fiber symbols.

## Main declarations

- `Microlocal.eucPoissonBracket`, `Microlocal.eucPoissonBracket_symp_invariant`: Euclidean
  symplectic Poisson bracket and cotangent-lift invariance.
- `Microlocal.collarFreqScale`, `Microlocal.collarPoissonBracket`,
  `Microlocal.eucPoissonBracket_comp_collarFreqScale`: collar-scaled half-space Poisson bracket and
  exact pullback formula.
- `Microlocal.eucPoissonBracket_base_base`, `Microlocal.eucPoissonBracket_linear_base`,
  `Microlocal.eucPoissonBracket_linear_linear`: generator Poisson brackets for functions and vector
  field symbols.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: local symplectic invariance
  and collar Poisson bracket laws supporting the proof of `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function
open scoped ContDiff RealInnerProductSpace

namespace Microlocal

/-! ### Section 1: Euclidean Symplectic and Collar-Scaled Poisson Brackets -/

section EuclideanPoisson

variable {n : ℕ}

/-- Model Euclidean space $\mathbb{R}^{n+1}$ for half-space charts. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- Standard orthonormal basis of `Euc n = EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev eucBasis (n : ℕ) : OrthonormalBasis (Fin (n + 1)) ℝ (Euc n) :=
  EuclideanSpace.basisFun (Fin (n + 1)) ℝ

private lemma stdBasis_apply (k j : Fin (n + 1)) :
    (eucBasis n k : Euc n) j = if j = k then 1 else 0 := by
  simp [eucBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma inner_stdBasis_right (x : Euc n) (k : Fin (n + 1)) :
    ⟪x, (eucBasis n k : Euc n)⟫ = x k := by
  simp [eucBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

private lemma inner_stdBasis_left (k : Fin (n + 1)) (x : Euc n) :
    ⟪(eucBasis n k : Euc n), x⟫ = x k := by
  rw [real_inner_comm, inner_stdBasis_right]

private lemma sum_inner_stdBasis (x : Euc n) :
    ∑ k : Fin (n + 1), ⟪x, (eucBasis n k : Euc n)⟫ •
      (eucBasis n k : Euc n) = x := by
  have h := (eucBasis n).sum_repr' x
  simpa [real_inner_comm] using h

private lemma sum_inner_mul_inner (x y : Euc n) :
    ∑ k : Fin (n + 1), ⟪x, (eucBasis n k : Euc n)⟫ *
      ⟪y, (eucBasis n k : Euc n)⟫ = ⟪x, y⟫ := by
  have h := congrArg (fun z : Euc n ↦ ⟪z, y⟫) (sum_inner_stdBasis x)
  rw [← h, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm (eucBasis n k : Euc n) y]

/-- Standard Euclidean symplectic Poisson bracket on $T^* \mathbb{R}^{n+1} \cong \mathbb{R}^{n+1}
\times \mathbb{R}^{n+1}$:
$\{A, B\}(x, \xi) = \sum_k (\partial_{\xi_k} A \, \partial_{x_k} B -
\partial_{x_k} A \, \partial_{\xi_k} B)$. -/
def eucPoissonBracket (A B : Euc n × Euc n → ℂ) (p : Euc n × Euc n) : ℂ :=
  ∑ k : Fin (n + 1),
    (fderiv ℝ A p (0, eucBasis n k) *
      fderiv ℝ B p (eucBasis n k, 0) -
     fderiv ℝ A p (eucBasis n k, 0) *
      fderiv ℝ B p (0, eucBasis n k))

lemma eucPoissonBracket_congr {A₁ A₂ B₁ B₂ : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (hA : A₁ =ᶠ[𝓝 p] A₂) (hB : B₁ =ᶠ[𝓝 p] B₂) :
    eucPoissonBracket A₁ B₁ p = eucPoissonBracket A₂ B₂ p := by
  simp only [eucPoissonBracket, hA.fderiv_eq, hB.fderiv_eq]

lemma eucPoissonBracket_skew (A B : Euc n × Euc n → ℂ) (p : Euc n × Euc n) :
    eucPoissonBracket A B p = -eucPoissonBracket B A p := by
  simp only [eucPoissonBracket, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma eucPoissonBracket_zero_left (B : Euc n × Euc n → ℂ) (p : Euc n × Euc n) :
    eucPoissonBracket 0 B p = 0 := by
  simp [eucPoissonBracket]

lemma eucPoissonBracket_zero_right (A : Euc n × Euc n → ℂ) (p : Euc n × Euc n) :
    eucPoissonBracket A 0 p = 0 := by
  simp [eucPoissonBracket]

lemma eucPoissonBracket_add_left {A₁ A₂ B : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (h₁ : DifferentiableAt ℝ A₁ p) (h₂ : DifferentiableAt ℝ A₂ p) :
    eucPoissonBracket (A₁ + A₂) B p =
      eucPoissonBracket A₁ B p + eucPoissonBracket A₂ B p := by
  simp only [eucPoissonBracket, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hf : fderiv ℝ (A₁ + A₂) p = fderiv ℝ A₁ p + fderiv ℝ A₂ p :=
    fderiv_add h₁ h₂
  rw [hf]
  simp only [add_apply]
  ring

lemma eucPoissonBracket_add_right {A B₁ B₂ : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (h₁ : DifferentiableAt ℝ B₁ p) (h₂ : DifferentiableAt ℝ B₂ p) :
    eucPoissonBracket A (B₁ + B₂) p =
      eucPoissonBracket A B₁ p + eucPoissonBracket A B₂ p := by
  rw [eucPoissonBracket_skew, eucPoissonBracket_add_left h₁ h₂, neg_add,
    ← eucPoissonBracket_skew, ← eucPoissonBracket_skew]

lemma eucPoissonBracket_smul_left {A B : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (c : ℂ) (hA : DifferentiableAt ℝ A p) :
    eucPoissonBracket (fun q ↦ c * A q) B p = c * eucPoissonBracket A B p := by
  simp only [eucPoissonBracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hf : fderiv ℝ (fun q ↦ c * A q) p = c • fderiv ℝ A p :=
    (hA.hasFDerivAt.const_mul c).fderiv
  rw [hf]
  simp only [smul_apply, smul_eq_mul]
  ring

lemma eucPoissonBracket_smul_right {A B : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (c : ℂ) (hB : DifferentiableAt ℝ B p) :
    eucPoissonBracket A (fun q ↦ c * B q) p = c * eucPoissonBracket A B p := by
  rw [eucPoissonBracket_skew, eucPoissonBracket_smul_left c hB, ← mul_neg,
    ← eucPoissonBracket_skew]

lemma eucPoissonBracket_mul_left {A₁ A₂ B : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (h₁ : DifferentiableAt ℝ A₁ p) (h₂ : DifferentiableAt ℝ A₂ p) :
    eucPoissonBracket (fun q ↦ A₁ q * A₂ q) B p =
      A₁ p * eucPoissonBracket A₂ B p + A₂ p * eucPoissonBracket A₁ B p := by
  simp only [eucPoissonBracket, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hf : fderiv ℝ (fun q ↦ A₁ q * A₂ q) p =
      A₁ p • fderiv ℝ A₂ p + A₂ p • fderiv ℝ A₁ p := by
    have hm : HasFDerivAt (fun q ↦ A₁ q * A₂ q)
        (A₁ p • fderiv ℝ A₂ p + A₂ p • fderiv ℝ A₁ p) p :=
      h₁.hasFDerivAt.mul h₂.hasFDerivAt
    exact hm.fderiv
  rw [hf]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma eucPoissonBracket_mul_right {A B₁ B₂ : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (h₁ : DifferentiableAt ℝ B₁ p) (h₂ : DifferentiableAt ℝ B₂ p) :
    eucPoissonBracket A (fun q ↦ B₁ q * B₂ q) p =
      B₁ p * eucPoissonBracket A B₂ p + B₂ p * eucPoissonBracket A B₁ p := by
  rw [eucPoissonBracket_skew, eucPoissonBracket_mul_left h₁ h₂, neg_add, ← mul_neg,
    ← mul_neg,
    ← eucPoissonBracket_skew, ← eucPoissonBracket_skew]

/-- Cotangent lift of a local diffeomorphism `(φ, ψ)` on `ℝ^{n+1}`:
`(x, ξ) ↦ (φ x, (Dψ (φ x))† ξ)`. -/
def cotangentLift (φ ψ : Euc n → Euc n) (p : Euc n × Euc n) : Euc n × Euc n :=
  (φ p.1,
    ∑ j : Fin (n + 1), ⟪p.2, fderiv ℝ ψ (φ p.1) (eucBasis n j)⟫ •
      eucBasis n j)

lemma cotangentLift_snd_inner (φ ψ : Euc n → Euc n) (p : Euc n × Euc n) (w : Euc n) :
    ⟪(cotangentLift φ ψ p).2, w⟫ = ⟪p.2, fderiv ℝ ψ (φ p.1) w⟫ := by
  have h1 : ∀ j : Fin (n + 1),
      ⟪(cotangentLift φ ψ p).2, (eucBasis n j : Euc n)⟫ =
        ⟪p.2, fderiv ℝ ψ (φ p.1) (eucBasis n j)⟫ := by
    intro j
    simp [cotangentLift, sum_inner, eucBasis,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, PiLp.single_apply]
  calc ⟪(cotangentLift φ ψ p).2, w⟫
      = ⟪(cotangentLift φ ψ p).2,
          ∑ j : Fin (n + 1), ⟪w, (eucBasis n j : Euc n)⟫ •
            (eucBasis n j : Euc n)⟫ := by rw [sum_inner_stdBasis]
    _ = ∑ j : Fin (n + 1), ⟪w, (eucBasis n j : Euc n)⟫ *
          ⟪p.2, fderiv ℝ ψ (φ p.1) (eucBasis n j)⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, h1 j]
    _ = ⟪p.2, fderiv ℝ ψ (φ p.1)
          (∑ j : Fin (n + 1), ⟪w, (eucBasis n j : Euc n)⟫ •
            (eucBasis n j : Euc n))⟫ := by
        simp [map_sum, map_smul, inner_sum, real_inner_smul_right]
    _ = ⟪p.2, fderiv ℝ ψ (φ p.1) w⟫ := by rw [sum_inner_stdBasis]

private lemma contDiffAt_cotangentLift {φ ψ : Euc n → Euc n} {p : Euc n × Euc n}
    (hφ : ContDiffAt ℝ 2 φ p.1) (hψ : ContDiffAt ℝ 2 ψ (φ p.1)) :
    DifferentiableAt ℝ (cotangentLift φ ψ) p := by
  have hφd : DifferentiableAt ℝ φ p.1 := hφ.differentiableAt (by norm_num)
  have hψd : DifferentiableAt ℝ (fderiv ℝ ψ) (φ p.1) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (hφd.comp p differentiableAt_fst).prodMk ?_
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hcomp : DifferentiableAt ℝ (fun q : Euc n × Euc n ↦ fderiv ℝ ψ (φ q.1)) p :=
    hψd.comp p (hφd.comp p differentiableAt_fst)
  have hev : DifferentiableAt ℝ
      (fun q : Euc n × Euc n ↦ fderiv ℝ ψ (φ q.1) (eucBasis n j)) p :=
    hcomp.clm_apply (differentiableAt_const _)
  exact (differentiableAt_snd.inner ℝ hev).smul (differentiableAt_const _)

/-- Symplectic invariance of the Euclidean Poisson bracket under $C^2$ cotangent lifts. -/
theorem eucPoissonBracket_symp_invariant {φ ψ : Euc n → Euc n} {A B : Euc n × Euc n → ℂ}
    {p : Euc n × Euc n}
    (hφ : ContDiffAt ℝ 2 φ p.1) (hψ : ContDiffAt ℝ 2 ψ (φ p.1))
    (hinvL : ∀ᶠ x in 𝓝 p.1, ψ (φ x) = x) (hinvR : ∀ᶠ y in 𝓝 (φ p.1), φ (ψ y) = y)
    (hA : DifferentiableAt ℝ A (cotangentLift φ ψ p))
    (hB : DifferentiableAt ℝ B (cotangentLift φ ψ p)) :
    eucPoissonBracket (A ∘ cotangentLift φ ψ) (B ∘ cotangentLift φ ψ) p =
      eucPoissonBracket A B (cotangentLift φ ψ p) := by
  let L : Euc n →L[ℝ] Euc n := fderiv ℝ φ p.1
  let M : Euc n →L[ℝ] Euc n := fderiv ℝ ψ (φ p.1)
  have hφd : DifferentiableAt ℝ φ p.1 := hφ.differentiableAt (by norm_num)
  have hψd : DifferentiableAt ℝ ψ (φ p.1) := hψ.differentiableAt (by norm_num)
  have hψφ_eq : ψ ∘ φ =ᶠ[𝓝 p.1] id := hinvL
  have hφψ_eq : φ ∘ ψ =ᶠ[𝓝 (φ p.1)] id := hinvR
  have hML : M.comp L = ContinuousLinearMap.id ℝ (Euc n) := by
    have hcomp := (hψd.hasFDerivAt.comp p.1 hφd.hasFDerivAt).fderiv
    have hid : fderiv ℝ (ψ ∘ φ) p.1 = ContinuousLinearMap.id ℝ (Euc n) := by
      rw [hψφ_eq.fderiv_eq, fderiv_id]
    exact hcomp.symm.trans hid
  have hLM : L.comp M = ContinuousLinearMap.id ℝ (Euc n) := by
    have hpt : ψ (φ p.1) = p.1 := hinvL.self_of_nhds
    have hφd' : HasFDerivAt φ L (ψ (φ p.1)) := by rw [hpt]; exact hφd.hasFDerivAt
    have hcomp := (hφd'.comp (φ p.1) hψd.hasFDerivAt).fderiv
    have hid : fderiv ℝ (φ ∘ ψ) (φ p.1) = ContinuousLinearMap.id ℝ (Euc n) := by
      rw [hφψ_eq.fderiv_eq, fderiv_id]
    exact hcomp.symm.trans hid
  have hML_apply : ∀ v, M (L v) = v := fun v ↦ by
    simpa using congrArg (fun T : Euc n →L[ℝ] Euc n ↦ T v) hML
  have hLM_apply : ∀ v, L (M v) = v := fun v ↦ by
    simpa using congrArg (fun T : Euc n →L[ℝ] Euc n ↦ T v) hLM
  let η : Euc n → Euc n := fun x ↦ (cotangentLift φ ψ (x, p.2)).2
  have hlift_d : DifferentiableAt ℝ (cotangentLift φ ψ) p :=
    contDiffAt_cotangentLift hφ hψ
  have hη_d : DifferentiableAt ℝ η p.1 := by
    have h1 : DifferentiableAt ℝ (fun x ↦ (x, p.2)) p.1 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hlift_d.comp p.1 h1).snd
  let T : Euc n →L[ℝ] Euc n := fderiv ℝ η p.1
  -- Symmetry of `⟪T u, L v⟫` from Schwarz symmetry of `D²φ`.
  have hpair_eq : ∀ v : Euc n,
      (fun x ↦ ⟪η x, fderiv ℝ φ x v⟫) =ᶠ[𝓝 p.1] fun _ ↦ ⟪p.2, v⟫ := by
    intro v
    have hφ_ev : ∀ᶠ x in 𝓝 p.1, DifferentiableAt ℝ φ x :=
      (hφ.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
    have hψ_ev : ∀ᶠ x in 𝓝 p.1, DifferentiableAt ℝ ψ (φ x) :=
      (hφd.continuousAt.eventually (hψ.eventually (by norm_num))).mono fun x hx ↦
        hx.differentiableAt (by norm_num)
    have hinv_nhds : ∀ᶠ x in 𝓝 p.1, ψ ∘ φ =ᶠ[𝓝 x] id :=
      eventually_eventuallyEq_nhds.mpr hψφ_eq
    filter_upwards [hφ_ev, hψ_ev, hinv_nhds] with x hxφ hxψ hxinv
    rw [cotangentLift_snd_inner]
    have hcomp : (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x) =
        ContinuousLinearMap.id ℝ (Euc n) := by
      rw [← (hxψ.hasFDerivAt.comp x hxφ.hasFDerivAt).fderiv, hxinv.fderiv_eq, fderiv_id]
    have hMLx : fderiv ℝ ψ (φ x) (fderiv ℝ φ x v) = v := by
      simpa using congrArg (fun S : Euc n →L[ℝ] Euc n ↦ S v) hcomp
    rw [hMLx]
  have hT_symm : ∀ u v : Euc n, ⟪T u, L v⟫ = ⟪T v, L u⟫ := by
    have hsymm := hφ.isSymmSndFDerivAt (by norm_num)
    have hD2 : ∀ u v : Euc n,
        ⟪T u, L v⟫ = -⟪η p.1, fderiv ℝ (fderiv ℝ φ) p.1 u v⟫ := by
      intro u v
      have hfd_φ : DifferentiableAt ℝ (fderiv ℝ φ) p.1 :=
        (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hfd_v : HasFDerivAt (fun x ↦ fderiv ℝ φ x v)
          ((ContinuousLinearMap.apply ℝ (Euc n) v).comp (fderiv ℝ (fderiv ℝ φ) p.1)) p.1 :=
        (ContinuousLinearMap.apply ℝ (Euc n) v).hasFDerivAt.comp p.1 hfd_φ.hasFDerivAt
      have hprod := hη_d.hasFDerivAt.inner ℝ hfd_v
      have hzero : fderiv ℝ (fun x ↦ ⟪η x, fderiv ℝ φ x v⟫) p.1 u = 0 := by
        rw [(hpair_eq v).fderiv_eq, (hasFDerivAt_const ⟪p.2, v⟫ p.1).fderiv]
        rfl
      have hval := congrArg (fun S : Euc n →L[ℝ] ℝ ↦ S u) hprod.fderiv
      rw [hzero] at hval
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.apply_apply] at hval
      linarith
    intro u v
    rw [hD2 u v, hD2 v u, hsymm.eq u v]
  -- Compute directional derivatives of `cotangentLift φ ψ` at `p`.
  have hlift_x : ∀ u : Euc n,
      fderiv ℝ (cotangentLift φ ψ) p (u, 0) = (L u, T u) := by
    intro u
    have hinl : HasFDerivAt (fun x : Euc n ↦ (x, p.2))
        (ContinuousLinearMap.inl ℝ (Euc n) (Euc n)) p.1 := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)
      have heq : (ContinuousLinearMap.id ℝ (Euc n)).prod (0 : Euc n →L[ℝ] Euc n) =
          ContinuousLinearMap.inl ℝ (Euc n) (Euc n) := by
        ext v <;> rfl
      rwa [heq] at h
    have hlift_at : HasFDerivAt (cotangentLift φ ψ)
        (fderiv ℝ (cotangentLift φ ψ) p) (p.1, p.2) := hlift_d.hasFDerivAt
    have h1 := hlift_at.comp p.1 hinl
    have h2 : HasFDerivAt (fun x ↦ cotangentLift φ ψ (x, p.2)) (L.prod T) p.1 :=
      hφd.hasFDerivAt.prodMk hη_d.hasFDerivAt
    have heq := h1.unique h2
    simpa using congrArg (fun S : Euc n →L[ℝ] Euc n × Euc n ↦ S u) heq
  let Mt : Euc n →L[ℝ] Euc n := M.adjoint
  have hMt_inner : ∀ w v : Euc n, ⟪Mt w, v⟫ = ⟪w, M v⟫ := fun w v ↦
    ContinuousLinearMap.adjoint_inner_left M v w
  have hlift_xi : ∀ w : Euc n,
      fderiv ℝ (cotangentLift φ ψ) p (0, w) = (0, Mt w) := by
    intro w
    have hinr : HasFDerivAt (fun ξ : Euc n ↦ (p.1, ξ))
        (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) p.2 := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
      have heq : (0 : Euc n →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc n)) =
          ContinuousLinearMap.inr ℝ (Euc n) (Euc n) := by
        ext v <;> rfl
      rwa [heq] at h
    have hlift_at : HasFDerivAt (cotangentLift φ ψ)
        (fderiv ℝ (cotangentLift φ ψ) p) (p.1, p.2) := hlift_d.hasFDerivAt
    have h1 := hlift_at.comp p.2 hinr
    have hlin : (fun ξ ↦ (cotangentLift φ ψ (p.1, ξ)).2) = fun ξ ↦ Mt ξ := by
      ext ξ j
      have h := cotangentLift_snd_inner φ ψ (p.1, ξ) (eucBasis n j)
      have h' := hMt_inner ξ (eucBasis n j)
      rw [inner_stdBasis_right] at h h'
      exact h.trans h'.symm
    have h2 : HasFDerivAt (fun ξ ↦ cotangentLift φ ψ (p.1, ξ))
        ((0 : Euc n →L[ℝ] Euc n).prod Mt) p.2 := by
      refine (hasFDerivAt_const (φ p.1) p.2).prodMk ?_
      change HasFDerivAt (fun ξ ↦ (cotangentLift φ ψ (p.1, ξ)).2) Mt p.2
      rw [hlin]
      exact Mt.hasFDerivAt
    have heq := h1.unique h2
    simpa using congrArg (fun S : Euc n →L[ℝ] Euc n × Euc n ↦ S w) heq
  -- Define partial derivatives `Ax, Aξ, Bx, Bξ` of `A, B` at `cotangentLift φ ψ p`.
  let Ax : Euc n →L[ℝ] ℂ := (fderiv ℝ A (cotangentLift φ ψ p)).comp
    (ContinuousLinearMap.inl ℝ (Euc n) (Euc n))
  let Aξ : Euc n →L[ℝ] ℂ := (fderiv ℝ A (cotangentLift φ ψ p)).comp
    (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))
  let Bx : Euc n →L[ℝ] ℂ := (fderiv ℝ B (cotangentLift φ ψ p)).comp
    (ContinuousLinearMap.inl ℝ (Euc n) (Euc n))
  let Bξ : Euc n →L[ℝ] ℂ := (fderiv ℝ B (cotangentLift φ ψ p)).comp
    (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))
  have hfA_split : ∀ u w : Euc n,
      fderiv ℝ A (cotangentLift φ ψ p) (u, w) = Ax u + Aξ w := fun u w ↦ by
    have : (u, w) = (u, 0) + (0, w) := by ext <;> simp
    rw [this, map_add]; rfl
  have hfB_split : ∀ u w : Euc n,
      fderiv ℝ B (cotangentLift φ ψ p) (u, w) = Bx u + Bξ w := fun u w ↦ by
    have : (u, w) = (u, 0) + (0, w) := by ext <;> simp
    rw [this, map_add]; rfl
  have hcompA := (hA.hasFDerivAt.comp p hlift_d.hasFDerivAt).fderiv
  have hcompB := (hB.hasFDerivAt.comp p hlift_d.hasFDerivAt).fderiv
  -- Linear-algebra identity: `∑_k f(Mt e_k) g(L e_k) = ∑_j f(e_j) g(e_j)`.
  have hcross : ∀ (f g : Euc n →L[ℝ] ℂ),
      ∑ k : Fin (n + 1),
        f (Mt (eucBasis n k)) * g (L (eucBasis n k)) =
      ∑ j : Fin (n + 1),
        f (eucBasis n j) * g (eucBasis n j) := by
    intro f g
    have hexp : ∀ k : Fin (n + 1),
        f (Mt (eucBasis n k)) =
          ∑ j : Fin (n + 1),
            (⟪(eucBasis n k : Euc n),
                M (eucBasis n j)⟫ : ℂ) *
              f (eucBasis n j) := fun k ↦ by
      conv_lhs => rw [← sum_inner_stdBasis (Mt (eucBasis n k))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Complex.real_smul, hMt_inner]
    simp_rw [hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : ∑ k : Fin (n + 1),
        (⟪(eucBasis n k : Euc n),
            M (eucBasis n j)⟫ : ℂ) *
          f (eucBasis n j) * g (L (eucBasis n k)) =
        f (eucBasis n j) *
          g (L (∑ k : Fin (n + 1),
            ⟪M (eucBasis n j),
              (eucBasis n k : Euc n)⟫ •
              (eucBasis n k : Euc n))) := by
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul, Complex.real_smul, real_inner_comm]
      ring
    rw [hsum, sum_inner_stdBasis, hLM_apply]
  -- Symmetry cancellation: `∑_k Aξ(Mt e_k) Bξ(T e_k) = ∑_k Aξ(T e_k) Bξ(Mt e_k)`.
  have hsymm_cancel :
      ∑ k : Fin (n + 1),
        Aξ (Mt (eucBasis n k)) * Bξ (T (eucBasis n k)) =
      ∑ k : Fin (n + 1),
        Aξ (T (eucBasis n k)) * Bξ (Mt (eucBasis n k)) := by
    have hcoeff : ∀ (f g : Euc n →L[ℝ] ℂ),
        ∑ k : Fin (n + 1),
          f (Mt (eucBasis n k)) * g (T (eucBasis n k)) =
        ∑ j : Fin (n + 1), ∑ m : Fin (n + 1),
          (⟪T (M (eucBasis n j)),
              (eucBasis n m : Euc n)⟫ : ℂ) *
            f (eucBasis n j) * g (eucBasis n m) := by
      intro f g
      have h1 : ∀ k, f (Mt (eucBasis n k)) =
          ∑ j : Fin (n + 1),
            (⟪(eucBasis n k : Euc n),
                M (eucBasis n j)⟫ : ℂ) *
              f (eucBasis n j) := fun k ↦ by
        conv_lhs => rw [← sum_inner_stdBasis (Mt (eucBasis n k))]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Complex.real_smul, hMt_inner]
      have h2 : ∀ k, g (T (eucBasis n k)) =
          ∑ m : Fin (n + 1),
            (⟪T (eucBasis n k),
                (eucBasis n m : Euc n)⟫ : ℂ) *
              g (eucBasis n m) := fun k ↦ by
        conv_lhs => rw [← sum_inner_stdBasis (T (eucBasis n k))]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, Complex.real_smul]
      simp_rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hinner : ∑ k : Fin (n + 1),
          ⟪(eucBasis n k : Euc n), M (eucBasis n j)⟫ *
            ⟪T (eucBasis n k), (eucBasis n m : Euc n)⟫ =
          ⟪T (M (eucBasis n j)), (eucBasis n m : Euc n)⟫ := by
        conv_rhs => rw [← sum_inner_stdBasis (M (eucBasis n j))]
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, real_inner_smul_left, real_inner_comm]
      have hinnerC : (∑ k : Fin (n + 1),
          (⟪(eucBasis n k : Euc n), M (eucBasis n j)⟫ : ℂ) *
            (⟪T (eucBasis n k), (eucBasis n m : Euc n)⟫ : ℂ)) =
          (⟪T (M (eucBasis n j)), (eucBasis n m : Euc n)⟫ : ℂ) := by
        simp_rw [← Complex.ofReal_mul]
        rw [← Complex.ofReal_sum, hinner]
      calc ∑ k : Fin (n + 1),
            (⟪(eucBasis n k : Euc n), M (eucBasis n j)⟫ : ℂ) *
              f (eucBasis n j) *
              ((⟪T (eucBasis n k), (eucBasis n m : Euc n)⟫ : ℂ) *
                g (eucBasis n m))
          = (∑ k : Fin (n + 1),
              (⟪(eucBasis n k : Euc n), M (eucBasis n j)⟫ : ℂ) *
                (⟪T (eucBasis n k), (eucBasis n m : Euc n)⟫ : ℂ)) *
              f (eucBasis n j) * g (eucBasis n m) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by rw [hinnerC]
    rw [hcoeff Aξ Bξ]
    have hswap : ∑ k : Fin (n + 1),
        Aξ (T (eucBasis n k)) * Bξ (Mt (eucBasis n k)) =
        ∑ k : Fin (n + 1),
          Bξ (Mt (eucBasis n k)) * Aξ (T (eucBasis n k)) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hswap, hcoeff Bξ Aξ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hsym : ⟪T (M (eucBasis n j)), (eucBasis n m : Euc n)⟫ =
        ⟪T (M (eucBasis n m)), (eucBasis n j : Euc n)⟫ := by
      have h1 := hT_symm (M (eucBasis n j)) (M (eucBasis n m))
      rwa [hLM_apply, hLM_apply] at h1
    rw [hsym]
    ring
  -- Assemble the bracket expansion.
  have hLHS : eucPoissonBracket (A ∘ cotangentLift φ ψ) (B ∘ cotangentLift φ ψ) p =
      (∑ k : Fin (n + 1),
        Aξ (Mt (eucBasis n k)) * Bx (L (eucBasis n k)) -
        ∑ k : Fin (n + 1),
        Bξ (Mt (eucBasis n k)) * Ax (L (eucBasis n k))) +
      (∑ k : Fin (n + 1),
        Aξ (Mt (eucBasis n k)) * Bξ (T (eucBasis n k)) -
        ∑ k : Fin (n + 1),
        Aξ (T (eucBasis n k)) * Bξ (Mt (eucBasis n k))) := by
    simp only [eucPoissonBracket, hcompA, hcompB, ContinuousLinearMap.comp_apply,
      hlift_x, hlift_xi, hfA_split, hfB_split, map_zero, zero_add]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hLHS, hsymm_cancel, sub_self, add_zero, hcross Aξ Bx, hcross Bξ Ax,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Ax, Aξ, Bx, Bξ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  ring

/-- Half-space collar-scaled Poisson bracket using `fderivWithin` on `S`:
$\lambda(x_0)(\partial_{\tilde\tau} A\,\partial_t B - \partial_t A\,\partial_{\tilde\tau} B) +
\sum_{j=1}^n (\partial_{\eta_j} A\,\partial_{y_j} B - \partial_{y_j} A\,\partial_{\eta_j} B)$. -/
def collarPoissonBracket (lam : ℝ → ℝ) (S : Set (Euc n × Euc n))
    (A B : Euc n × Euc n → ℂ) (p : Euc n × Euc n) : ℂ :=
  (lam (p.1 0) : ℂ) *
    (fderivWithin ℝ A S p (0, eucBasis n 0) *
      fderivWithin ℝ B S p (eucBasis n 0, 0) -
     fderivWithin ℝ A S p (eucBasis n 0, 0) *
      fderivWithin ℝ B S p (0, eucBasis n 0)) +
  ∑ i : Fin n,
    (fderivWithin ℝ A S p (0, eucBasis n i.succ) *
      fderivWithin ℝ B S p (eucBasis n i.succ, 0) -
     fderivWithin ℝ A S p (eucBasis n i.succ, 0) *
      fderivWithin ℝ B S p (0, eucBasis n i.succ))

/-- Normal-frequency scaling map `(x, ξ) ↦ (x, (lam (x 0) * ξ 0, ξ'))`. -/
def collarFreqScale (lam : ℝ → ℝ) (p : Euc n × Euc n) : Euc n × Euc n :=
  (p.1, (halfSpaceLinearEquiv n).symm (lam (p.1 0) * p.2 0, (halfSpaceLinearEquiv n p.2).2))

@[simp] lemma collarFreqScale_apply_zero (lam : ℝ → ℝ) (p : Euc n × Euc n) :
    (collarFreqScale lam p).2 0 = lam (p.1 0) * p.2 0 := by
  simp [collarFreqScale]

@[simp] lemma collarFreqScale_apply_succ (lam : ℝ → ℝ) (p : Euc n × Euc n) (i : Fin n) :
    (collarFreqScale lam p).2 i.succ = p.2 i.succ := by
  simp [collarFreqScale]

/-- Exact cancellation of $\lambda'(x_0)$: pulling back `collarPoissonBracket` by
`collarFreqScale` reproduces the standard Euclidean symplectic Poisson bracket on the interior. -/
theorem eucPoissonBracket_comp_collarFreqScale {lam : ℝ → ℝ} {S : Set (Euc n × Euc n)}
    {A B : Euc n × Euc n → ℂ} {p : Euc n × Euc n}
    (hlam : DifferentiableAt ℝ lam (p.1 0))
    (hS : S ∈ 𝓝 (collarFreqScale lam p))
    (hA : DifferentiableAt ℝ A (collarFreqScale lam p))
    (hB : DifferentiableAt ℝ B (collarFreqScale lam p)) :
    eucPoissonBracket (A ∘ collarFreqScale lam) (B ∘ collarFreqScale lam) p =
      collarPoissonBracket lam S A B (collarFreqScale lam p) := by
  let q := collarFreqScale lam p
  have hfdA : fderivWithin ℝ A S q = fderiv ℝ A q := fderivWithin_of_mem_nhds hS
  have hfdB : fderivWithin ℝ B S q = fderiv ℝ B q := fderivWithin_of_mem_nhds hS
  -- Compute the Fréchet derivative of `collarFreqScale lam` at `p`.
  let e0 : Euc n := eucBasis n 0
  let p0 : Euc n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  have hscale_eq : collarFreqScale lam = fun r : Euc n × Euc n ↦
      (r.1, r.2 + ((lam (r.1 0) - 1) * r.2 0) • e0) := by
    have he00 : e0 0 = 1 := by simp [e0]
    have he0s : ∀ i : Fin n, e0 i.succ = 0 := fun i ↦ by simp [e0]
    ext r j
    · rfl
    · refine Fin.cases ?_ ?_ j
      · simp [collarFreqScale, he00]; ring
      · intro i; simp [collarFreqScale, he0s i]
  have hlam_comp : HasFDerivAt (fun r : Euc n × Euc n ↦ lam (r.1 0))
      ((deriv lam (p.1 0) • p0).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n))) p := by
    have h1 : HasFDerivAt (fun r : Euc n × Euc n ↦ r.1 0)
        (p0.comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n))) p :=
      p0.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt
    have h2 : HasFDerivAt lam (ContinuousLinearMap.toSpanSingleton ℝ (deriv lam (p.1 0)))
        (p.1 0) := hlam.hasDerivAt.hasFDerivAt
    have h3 := h2.comp p h1
    have hlin : (ContinuousLinearMap.toSpanSingleton ℝ (deriv lam (p.1 0))).comp
        (p0.comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n))) =
        (deriv lam (p.1 0) • p0).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)) := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp [smul_eq_mul, mul_comm]
    rwa [hlin] at h3
  have hr20 : HasFDerivAt (fun r : Euc n × Euc n ↦ r.2 0)
      (p0.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n))) p :=
    p0.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt
  have hcoeff : HasFDerivAt (fun r : Euc n × Euc n ↦ (lam (r.1 0) - 1) * r.2 0)
      ((p.2 0 • ((deriv lam (p.1 0) • p0).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)))) +
        ((lam (p.1 0) - 1) • (p0.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n))))) p := by
    have hsub := hlam_comp.sub_const 1
    have hmul : HasFDerivAt (fun r : Euc n × Euc n ↦ (lam (r.1 0) - 1) * r.2 0)
        ((lam (p.1 0) - 1) • (p0.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n))) +
          p.2 0 • ((deriv lam (p.1 0) • p0).comp
            (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)))) p :=
      hsub.mul hr20
    convert hmul using 1
    abel
  let Lsc : Euc n × Euc n →L[ℝ] Euc n × Euc n :=
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).prod
      ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)) +
        ((p.2 0 • ((deriv lam (p.1 0) • p0).comp
            (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)))) +
          ((lam (p.1 0) - 1) • (p0.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n))))).smulRight
          e0)
  have hsc : HasFDerivAt (collarFreqScale lam) Lsc p := by
    rw [hscale_eq]
    exact (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.add (hcoeff.smul_const e0))
  have hcompA : fderiv ℝ (A ∘ collarFreqScale lam) p = (fderiv ℝ A q).comp Lsc :=
    (hA.hasFDerivAt.comp p hsc).fderiv
  have hcompB : fderiv ℝ (B ∘ collarFreqScale lam) p = (fderiv ℝ B q).comp Lsc :=
    (hB.hasFDerivAt.comp p hsc).fderiv
  have hLsc_x0 : Lsc (eucBasis n 0, 0) =
      (eucBasis n 0, (p.2 0 * deriv lam (p.1 0)) • eucBasis n 0) := by
    ext j
    · rfl
    · simp [Lsc, p0, e0, mul_comm]
  have hLsc_xi0 : Lsc (0, eucBasis n 0) = (0, lam (p.1 0) • eucBasis n 0) := by
    ext j
    · rfl
    · simp [Lsc, p0, e0]
      split_ifs <;> ring
  have hLsc_xs : ∀ i : Fin n,
      Lsc (eucBasis n i.succ, 0) =
        (eucBasis n i.succ, 0) := fun i ↦ by
    ext j
    · rfl
    · simp [Lsc, p0]
  have hLsc_xis : ∀ i : Fin n,
      Lsc (0, eucBasis n i.succ) =
        (0, eucBasis n i.succ) := fun i ↦ by
    ext j
    · rfl
    · simp [Lsc, p0]
  have hsplit : ∀ (F : Euc n × Euc n →L[ℝ] ℂ) (c : ℝ),
      F (eucBasis n 0, c • eucBasis n 0) =
        F (eucBasis n 0, 0) + (c : ℂ) * F (0, eucBasis n 0) :=
    fun F c ↦ by
    have h1 : ((eucBasis n 0, c • eucBasis n 0) : Euc n × Euc n) =
        (eucBasis n 0, 0) + c • ((0 : Euc n), eucBasis n 0) := by
      ext <;> simp
    rw [h1, map_add, map_smul, Complex.real_smul]
  have hsmul0 : ∀ (F : Euc n × Euc n →L[ℝ] ℂ) (c : ℝ),
      F (0, c • eucBasis n 0) = (c : ℂ) * F (0, eucBasis n 0) := fun F c ↦ by
    have h1 : (((0 : Euc n), c • eucBasis n 0) : Euc n × Euc n) =
        c • ((0 : Euc n), eucBasis n 0) := by
      ext <;> simp
    rw [h1, map_smul, Complex.real_smul]
  rw [eucPoissonBracket, Fin.sum_univ_succ, collarPoissonBracket, hfdA, hfdB]
  simp only [hcompA, hcompB, ContinuousLinearMap.comp_apply, hLsc_x0, hLsc_xi0,
    hLsc_xs, hLsc_xis, hsplit, hsmul0, q, collarFreqScale]
  congr 1
  · ring

/-- Generator bracket `{f(x), g(x)} = 0`. -/
lemma eucPoissonBracket_base_base {f g : Euc n → ℂ} {p : Euc n × Euc n}
    (hf : DifferentiableAt ℝ f p.1) (hg : DifferentiableAt ℝ g p.1) :
    eucPoissonBracket (fun r ↦ f r.1) (fun r ↦ g r.1) p = 0 := by
  have h1 : fderiv ℝ (fun r : Euc n × Euc n ↦ f r.1) p =
      (fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)) :=
    (hf.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun r : Euc n × Euc n ↦ g r.1) p =
      (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)) :=
    (hg.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt).fderiv
  simp [eucPoissonBracket, h1, h2]

private lemma fderiv_linear_symbol {U : Euc n → Euc n} {p : Euc n × Euc n}
    (hU : DifferentiableAt ℝ U p.1) :
    fderiv ℝ (fun r : Euc n × Euc n ↦ Complex.I * (⟪r.2, U r.1⟫ : ℂ)) p =
      Complex.I • (Complex.ofRealCLM.comp
        ((innerSL ℝ (U p.1)).comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)) +
          ((innerSL ℝ p.2).comp (fderiv ℝ U p.1)).comp
            (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)))) := by
  have hinner := (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.inner ℝ
    (hU.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt)
  have hmul := (Complex.ofRealCLM.hasFDerivAt.comp p hinner).const_mul Complex.I
  have hlin : Complex.I • (Complex.ofRealCLM.comp
      ((innerSL ℝ (U p.1)).comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)) +
        ((innerSL ℝ p.2).comp (fderiv ℝ U p.1)).comp
          (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)))) =
      Complex.I • (Complex.ofRealCLM.comp
        ((fderivInnerCLM ℝ (p.2, U p.1)).comp
          ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).prod
            ((fderiv ℝ U p.1).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)))))) := by
    refine ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ ?_
    simp [fderivInnerCLM_apply, real_inner_comm, add_comm]
    ring
  rw [hlin]
  exact hmul.fderiv

/-- Generator bracket `{i ⟪ξ, V(x)⟫, f(x)} = i (Df_x (V x))`. -/
lemma eucPoissonBracket_linear_base {V : Euc n → Euc n} {f : Euc n → ℂ} {p : Euc n × Euc n}
    (hV : DifferentiableAt ℝ V p.1) (hf : DifferentiableAt ℝ f p.1) :
    eucPoissonBracket (fun r ↦ Complex.I * (⟪r.2, V r.1⟫ : ℂ)) (fun r ↦ f r.1) p =
      Complex.I * fderiv ℝ f p.1 (V p.1) := by
  have hB : fderiv ℝ (fun r : Euc n × Euc n ↦ f r.1) p =
      (fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)) :=
    (hf.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt).fderiv
  simp only [eucPoissonBracket, fderiv_linear_symbol hV, hB, smul_apply,
    ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, mul_zero, sub_zero, add_zero, smul_eq_mul,
    Complex.ofRealCLM_apply, innerSL_apply_apply]
  have hsum : ∑ k : Fin (n + 1),
      Complex.I * (⟪V p.1, (eucBasis n k : Euc n)⟫ : ℂ) *
        fderiv ℝ f p.1 (eucBasis n k) =
      Complex.I * fderiv ℝ f p.1
        (∑ k : Fin (n + 1), ⟪V p.1, (eucBasis n k : Euc n)⟫ •
          (eucBasis n k : Euc n)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Complex.real_smul]
    ring
  rw [hsum, sum_inner_stdBasis]

/-- Generator bracket `{i ⟪ξ, V(x)⟫, i ⟪ξ, W(x)⟫} = i * (i ⟪ξ, DW(V) - DV(W)⟫)`. -/
lemma eucPoissonBracket_linear_linear {V W : Euc n → Euc n} {p : Euc n × Euc n}
    (hV : DifferentiableAt ℝ V p.1) (hW : DifferentiableAt ℝ W p.1) :
    eucPoissonBracket
        (fun r ↦ Complex.I * (⟪r.2, V r.1⟫ : ℂ))
        (fun r ↦ Complex.I * (⟪r.2, W r.1⟫ : ℂ)) p =
      Complex.I * (Complex.I *
        (⟪p.2, fderiv ℝ W p.1 (V p.1) - fderiv ℝ V p.1 (W p.1)⟫ : ℂ)) := by
  simp only [eucPoissonBracket, fderiv_linear_symbol hV, fderiv_linear_symbol hW, smul_apply,
    ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, add_zero, zero_add, smul_eq_mul, Complex.ofRealCLM_apply, innerSL_apply_apply]
  have hterm : ∀ (U₁ U₂ : Euc n → Euc n),
      ∑ k : Fin (n + 1),
        (Complex.I * (⟪U₁ p.1, (eucBasis n k : Euc n)⟫ : ℂ)) *
          (Complex.I * (⟪p.2, fderiv ℝ U₂ p.1 (eucBasis n k)⟫ : ℂ)) =
      Complex.I * (Complex.I * (⟪p.2, fderiv ℝ U₂ p.1 (U₁ p.1)⟫ : ℂ)) :=
      fun U₁ U₂ ↦ by
    have h1 : ∑ k : Fin (n + 1),
        ⟪U₁ p.1, (eucBasis n k : Euc n)⟫ *
          ⟪p.2, fderiv ℝ U₂ p.1 (eucBasis n k)⟫ =
        ⟪p.2, fderiv ℝ U₂ p.1 (U₁ p.1)⟫ := by
      conv_rhs => rw [← sum_inner_stdBasis (U₁ p.1)]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
    rw [← h1, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hswap : ∑ k : Fin (n + 1),
      (Complex.I * (⟪p.2, fderiv ℝ V p.1 (eucBasis n k)⟫ : ℂ)) *
        (Complex.I * (⟪W p.1, (eucBasis n k : Euc n)⟫ : ℂ)) =
      ∑ k : Fin (n + 1),
        (Complex.I * (⟪W p.1, (eucBasis n k : Euc n)⟫ : ℂ)) *
          (Complex.I * (⟪p.2, fderiv ℝ V p.1 (eucBasis n k)⟫ : ℂ)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Finset.sum_sub_distrib, hterm V W, hswap, hterm W V, inner_sub_right, Complex.ofReal_sub]
  ring

end EuclideanPoisson

end Microlocal
