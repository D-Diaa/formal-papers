/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DiagonalThom
public import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
public import Mathlib.LinearAlgebra.Trace

/-!
# Lefschetz Fixed-Point Trace Formula on Finite Unions of Open Boxes

Combining the diagonal Thom class pairing formula (`diagPair_diagThomClass`), the Künneth theorem
(`bijective_kunnethMap_listBoxUnion`), Poincaré duality (`bijective_poincarePairing_listBoxUnion`),
and the local fixed-point degree formula (`exists_ball_integralTopForm_mpullback_boxDisplacement`),
we prove the Lefschetz fixed-point formula for smooth maps `F : U → V` between finite unions of
open boxes `V ≤ U ⊆ ℝ^N` with an `ε₀`-collar around `closure V` inside `U`:
$$\sum_{q=0}^N (-1)^q \mathrm{tr}(\tilde{F}^* \mid H^q_{\mathrm{dR}}(U))
  = \sum_{x \in \mathrm{Fix}(\tilde{F})} \mathrm{sgn} \det(I - d\tilde{F}_x).$$

## Main declarations

* `TauCeti.integral_pullbackGraph_diagThomClass`: graph-pullback trace identity
  `∫_U G^* τ_η = (∫ η) * ∑_{q=0}^N (-1)^q tr(F̃^* | H^q(U))`.
* `TauCeti.boxLefschetz_trace_eq_sum_signs`: Lefschetz fixed-point formula on finite box unions.
-/

public section

noncomputable section

open Set Filter TopologicalSpace Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open PaperLib.Geometry.IndexTheory

/-! ### 1. Dual Basis Expansion and Graph-Pullback Trace Identity on Box Unions -/

section BoxUnionTrace

variable {N : ℕ}

/-- Given a finite-dimensional Poincaré duality pairing `P : V ≃ₗ Dual ℝ W`, construct the dual
basis `f` of `W` paired biorthogonally with a basis `e` of `V`. -/
private theorem exists_dual_basis_of_bijective_pairing
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hP : Function.Bijective P)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V) :
    ∃ f : Module.Basis (Fin d) ℝ W,
      ∀ i j : Fin d, P (e i) (f j) = if j = i then 1 else 0 := by
  have hPflip_inj : Function.Injective P.flip := by
    intro w₁ w₂ hw
    have hdiff : ∀ φ : Module.Dual ℝ W, φ (w₁ - w₂) = 0 := by
      intro φ
      obtain ⟨v, hv⟩ := hP.2 φ
      have h0 : P v (w₁ - w₂) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact LinearMap.congr_fun hw v
      rwa [hv] at h0
    let bW := Module.finBasis ℝ W
    have hrepr : bW.repr (w₁ - w₂) = 0 := by
      ext k
      exact hdiff (bW.coord k)
    exact sub_eq_zero.mp (bW.repr.injective (by simpa using hrepr))
  have hfin : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℝ V) := by
    have h1 := LinearEquiv.finrank_eq (LinearEquiv.ofBijective P hP)
    rw [Subspace.dual_finrank_eq] at h1
    rw [Subspace.dual_finrank_eq, h1]
  have hPflip_bij : Function.Bijective P.flip :=
    ⟨hPflip_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hPflip_inj⟩
  let eqv : W ≃ₗ[ℝ] Module.Dual ℝ V := LinearEquiv.ofBijective P.flip hPflip_bij
  refine ⟨e.dualBasis.map eqv.symm, fun i j ↦ ?_⟩
  change eqv (eqv.symm (e.dualBasis j)) (e i) = _
  rw [eqv.apply_symm_apply, e.dualBasis_apply_self]
  simp [eq_comm]

/-- Every element of `A ⊗_ℝ B` expands uniquely in a finite basis `f` of `A`. -/
private theorem tensor_expand_basis {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {d : ℕ} (f : Module.Basis (Fin d) ℝ A) (x : A ⊗[ℝ] B) :
    ∃ c : Fin d → B, x = ∑ i : Fin d, f i ⊗ₜ[ℝ] c i := by
  let coeff (i : Fin d) : A ⊗[ℝ] B →ₗ[ℝ] B :=
    (TensorProduct.lid ℝ B).toLinearMap.comp (LinearMap.rTensor B (f.coord i))
  refine ⟨fun i ↦ coeff i x, ?_⟩
  refine TensorProduct.inductionOn x (fun a b ↦ ?_) (fun y z hy hz ↦ ?_)
  · have hsum : ∑ i : Fin d, f i ⊗ₜ[ℝ] coeff i (a ⊗ₜ[ℝ] b) =
        (∑ i : Fin d, f.repr a i • f i) ⊗ₜ[ℝ] b := by
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change f i ⊗ₜ[ℝ] (f.repr a i • b) = (f.repr a i • f i) ⊗ₜ[ℝ] b
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [hsum, f.sum_repr a]
  · simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← hy, ← hz]

/-- Form-level graph-pullback integral identity for `castSF (extWedge α β)`. -/
private theorem integralTopForm_pullbackGraph_cast_extWedge_raw
    {E₁ H₁ E₂ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {n p q : ℕ} (hpq : p + q = n) (hqp : n = q + p)
    (o : Manifold.Orientation I₁ M₁ (Fin n))
    (F : M₁ → M₂) (hF : ContMDiff I₁ I₂ ∞ F)
    (α : SmoothForm I₁ M₁ ℝ p) (β : SmoothForm I₂ M₂ ℝ q) :
    integralTopForm o
        (SmoothForm.mpullback (fun u : M₁ ↦ (u, F u)) (contMDiff_id.prodMk hF)
          (castSF hpq (SmoothForm.extWedge (I₁ := I₁) (I₂ := I₂) α β))).1 =
      (-1 : ℝ) ^ (p * q) *
        integralTopForm (o.reindex (finCongr hqp))
          (SmoothForm.wedge (SmoothForm.mpullback F hF β) α).1 := by
  subst hqp
  rw [orientation_reindex_finCongr_refl, smoothForm_mpullback_cast, SmoothForm.extWedge_def,
    SmoothForm.mpullback_wedge]
  have h1 : SmoothForm.mpullback (fun u : M₁ ↦ (u, F u)) (contMDiff_id.prodMk hF)
      (SmoothForm.mpullback (Prod.fst : M₁ × M₂ → M₁) contMDiff_fst α) = α := by
    have hcomp := LinearMap.congr_fun
      (SmoothForm.mpullback_comp (fun u : M₁ ↦ (u, F u)) (Prod.fst : M₁ × M₂ → M₁)
        (contMDiff_id.prodMk hF) contMDiff_fst) α
    exact hcomp.symm.trans (LinearMap.congr_fun SmoothForm.mpullback_id α)
  have h2 : SmoothForm.mpullback (fun u : M₁ ↦ (u, F u)) (contMDiff_id.prodMk hF)
      (SmoothForm.mpullback (Prod.snd : M₁ × M₂ → M₂) contMDiff_snd β) =
      SmoothForm.mpullback F hF β := by
    have hcomp := LinearMap.congr_fun
      (SmoothForm.mpullback_comp (fun u : M₁ ↦ (u, F u)) (Prod.snd : M₁ × M₂ → M₂)
        (contMDiff_id.prodMk hF) contMDiff_snd) β
    exact hcomp.symm
  rw [h1, h2, smoothForm_wedge_comm_cast, map_smul, SmoothForm.cast_cast,
    Submodule.coe_smul, integralTopForm_smul]
  have hcast : castSF (rfl : q + p = q + p) (SmoothForm.wedge (SmoothForm.mpullback F hF β) α) =
      SmoothForm.wedge (SmoothForm.mpullback F hF β) α := by
    ext x v
    rw [SmoothForm.cast_apply]
    rfl
  rw [hcast]

/-- Polymorphic graph-pullback integral on an exterior wedge product `castDegree (extWedge a b)`. -/
private theorem integral_pullbackGraph_cast_extWedge_gen
    {E₁ H₁ E₂ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [T2Space M₁] [SigmaCompactSpace M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {n p q : ℕ} (hpq : p + q = n) (hqp : n = q + p)
    (o : Manifold.Orientation I₁ M₁ (Fin n))
    (F : M₁ → M₂) (hF : ContMDiff I₁ I₂ ∞ F)
    (a : compactlySupportedDeRhamCohomology I₁ M₁ p)
    (b : deRhamCohomology I₂ M₂ q) :
    compactlySupportedDeRhamCohomology.integral o
        (compactFirstDeRhamCohomology.pullbackGraph hF n
          (compactFirstDeRhamCohomology.castDegree I₁ I₂ hpq
            (compactFirstDeRhamCohomology.extWedge (I₁ := I₁) (I₂ := I₂) p q a b))) =
      (-1 : ℝ) ^ (p * q) *
        poincarePairing I₁ M₁ (o.reindex (finCongr hqp))
          (deRhamCohomology.map F hF q b) a := by
  obtain ⟨α, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I₁ p a
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I₂ q b
  have h1 := congrArg (compactlySupportedDeRhamCohomology.integral o)
    ((congrArg (compactFirstDeRhamCohomology.pullbackGraph hF n)
      ((congrArg (compactFirstDeRhamCohomology.castDegree I₁ I₂ hpq)
        (compactFirstDeRhamCohomology.extWedge_mk (I₁ := I₁) (I₂ := I₂) α β)).trans
        (compactFirstDeRhamCohomology.castDegree_mk I₁ I₂ hpq _))).trans
      (compactFirstDeRhamCohomology.pullbackGraph_mk hF n _))
  have h2 := h1.trans (compactlySupportedDeRhamCohomology.integral_mk o _)
  have h3 := congrArg (fun x ↦ (-1 : ℝ) ^ (p * q) * x)
    ((congrArg (fun c ↦ poincarePairing I₁ M₁ (o.reindex (finCongr hqp)) c
        (compactlySupportedDeRhamCohomology.mk I₁ p α))
      (deRhamCohomology.map_mk F hF q β)).trans
      (poincarePairing_mk (o.reindex (finCongr hqp)) _ α))
  have hraw := integralTopForm_pullbackGraph_cast_extWedge_raw I₁ I₂ hpq hqp o F hF α.1 β.1
  have hcoe : (SmoothForm.wedge (SmoothForm.mpullback F hF β.1) α.1).1 =
      RoughForm.wedge (closedForms.mpullback F hF q β).1.1 α.1.1 := by
    rw [SmoothForm.coe_wedge, closedForms.coe_mpullback]
  rw [hcoe] at hraw
  exact h2.trans (hraw.trans h3.symm)

/-- Pulling an exterior wedge `castDegree (extWedge a b)` back along the graph of `F : U → V` and
integrating over `U` equals `(-1)^(p * (N - p)) * poincarePairing U (F^* b) a`. -/
private theorem integral_pullbackGraph_cast_extWedge
    {U V : Opens (EuclideanSpace ℝ (Fin N))}
    (F : U → V) (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F)
    (p : Fin (N + 1))
    (a : compactlySupportedDeRhamCohomology (𝓡 N) U p.1)
    (b : deRhamCohomology (𝓡 N) V (N - p.1)) :
    compactlySupportedDeRhamCohomology.integral ((euclideanOrientation N).restrict U)
        (compactFirstDeRhamCohomology.pullbackGraph hF N
          (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N)
            (by omega : p.1 + (N - p.1) = N)
            (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓡 N) (I₂ := 𝓡 N)
              p.1 (N - p.1) a b))) =
      (-1 : ℝ) ^ (p.1 * (N - p.1)) *
        poincarePairing (𝓡 N) U
          (((euclideanOrientation N).reindex
            (finCongr (by omega : N = (N - p.1) + p.1))).restrict U)
          (deRhamCohomology.map F hF (N - p.1) b) a := by
  have h := integral_pullbackGraph_cast_extWedge_gen (𝓡 N) (𝓡 N)
    (by omega : p.1 + (N - p.1) = N) (by omega : N = (N - p.1) + p.1)
    ((euclideanOrientation N).restrict U) F hF a b
  rwa [← orientation_reindex_restrict (by omega : N = (N - p.1) + p.1)
    (euclideanOrientation N) U] at h

/-- Sign identity `(-1)^(p * (N - p)) * (-1)^((N - p) * N) = (-1)^(N - p)` for `p ≤ N`. -/
private theorem neg_one_pow_lefschetz_sign {p : ℕ} (hp : p ≤ N) :
    (-1 : ℝ) ^ (p * (N - p)) * (-1 : ℝ) ^ ((N - p) * N) = (-1 : ℝ) ^ (N - p) := by
  rw [← pow_add]
  set q := N - p
  have hN : N = p + q := (Nat.add_sub_cancel' hp).symm
  have hexp : p * q + q * N = 2 * (p * q) + q * q := by
    rw [hN]; ring
  rw [hexp, pow_add, pow_mul]
  have h1 : ((-1 : ℝ) ^ 2) ^ (p * q) = 1 := by norm_num
  rw [h1, one_mul]
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk]
    have h2 : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
    have h3 : k + k = 2 * k := by ring
    rw [h2, h3, pow_mul, pow_mul]
    norm_num
  · rw [hk]
    have h2 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
    rw [h2, pow_succ, pow_succ, pow_mul, pow_mul]
    norm_num

/-- Künneth coefficient extraction for `diagThomClass`: if `kunnethMap X = diagThomClass η` and
`X p = ∑ i, f i ⊗ₜ c i` in the dual basis `f` of `e`, then
`c i = ((-1)^((N - p) * N) * ∫ η) • ι^* (e i)`. -/
private theorem kunneth_diagThomClass_coeff
    (LU LV : List (OpenBox N))
    (hVU : listBoxUnion LV ≤ listBoxUnion LU)
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (listBoxUnion LV : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (listBoxUnion LU : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε)
    (X : kunnethTerm (𝓡 N) (𝓡 N) (listBoxUnion LU) (listBoxUnion LV) N)
    (hX : kunnethMap (𝓡 N) (𝓡 N) (listBoxUnion LU) (listBoxUnion LV) N X =
      diagThomClass (isCompact_closure_listBoxUnion LV) hε_lt hball η hη_supp)
    (p : Fin (N + 1)) {d : ℕ}
    (e : Module.Basis (Fin d) ℝ (deRhamCohomology (𝓡 N) (listBoxUnion LU) (N - p.1)))
    (f : Module.Basis (Fin d) ℝ (compactlySupportedDeRhamCohomology (𝓡 N) (listBoxUnion LU) p.1))
    (hf : ∀ i j : Fin d,
      poincarePairing (𝓡 N) (listBoxUnion LU)
        (((euclideanOrientation N).reindex
          (finCongr (by omega : N = (N - p.1) + p.1))).restrict (listBoxUnion LU))
        (e i) (f j) = if j = i then 1 else 0)
    (c : Fin d → deRhamCohomology (𝓡 N) (listBoxUnion LV) (N - p.1))
    (hc : X p = ∑ i, f i ⊗ₜ[ℝ] c i) (i : Fin d) :
    c i = ((-1 : ℝ) ^ ((N - p.1) * N) * integralTopForm (euclideanOrientation N) η.1.1) •
      deRhamCohomology.map (Opens.inclusion hVU) (contMDiff_inclusion hVU) (N - p.1) (e i) := by
  let U := listBoxUnion LU
  let V := listBoxUnion LV
  let oV_p := ((euclideanOrientation N).reindex
    (finCongr (by omega : N = (N - p.1) + (N - (N - p.1))))).restrict V
  have hinj := (bijective_poincarePairing_listBoxUnion LV
    (by omega : (N - p.1) + (N - (N - p.1)) = N)).1
  apply hinj
  ext d'
  obtain ⟨γ, hγ⟩ := deRhamCohomology.mk_surjective (𝓡 N) (N - p.1) (e i)
  obtain ⟨δ, rfl⟩ :=
    compactlySupportedDeRhamCohomology.mk_surjective (𝓡 N) (N - (N - p.1)) d'
  have hlhs : diagPair (Nat.sub_le N p.1) γ δ
      (diagThomClass (isCompact_closure_listBoxUnion LV) hε_lt hball η hη_supp) =
      poincarePairing (𝓡 N) V oV_p (c i)
        (compactlySupportedDeRhamCohomology.mk (𝓡 N) (N - (N - p.1)) δ) := by
    rw [← hX, kunnethMap_apply, map_sum, Finset.sum_eq_single p]
    · rw [hc, map_sum, map_sum, map_sum]
      simp only [TensorProduct.lift.tmul]
      have hsum_j : ∑ j, diagPair (Nat.sub_le N p.1) γ δ
          (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N)
            (by omega : p.1 + (N - p.1) = N)
            (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓡 N) (I₂ := 𝓡 N)
              p.1 (N - p.1) (f j) (c j))) =
          ∑ j, (if j = i then (1 : ℝ) else 0) *
            poincarePairing (𝓡 N) V oV_p (c j)
              (compactlySupportedDeRhamCohomology.mk (𝓡 N) (N - (N - p.1)) δ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [diagPair_kunneth_diag p γ δ (f j) (c j), hγ, hf i j]
      rw [hsum_j, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro p' _ hp'
      refine TensorProduct.inductionOn (X p') (fun a b ↦ ?_)
        (fun y z hy hz ↦ by simp [map_add, hy, hz])
      simp only [TensorProduct.lift.tmul]
      refine diagPair_kunneth_ne (Nat.sub_le N p.1) γ δ p' ?_ a b
      intro hval
      exact hp' (Fin.ext (by omega))
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  have hrhs0 := diagPair_diagThomClass hVU (isCompact_closure_listBoxUnion LV)
    hε_lt hball η hη_supp (Nat.sub_le N p.1) γ δ
  rw [hγ] at hrhs0
  have hcomb := hlhs.symm.trans hrhs0
  simpa [map_smul, smul_eq_mul] using hcomb

/-- Single-degree `p` contribution to the graph-pullback integral of `diagThomClass η`. -/
private theorem integral_pullbackGraph_diagThomClass_term
    (LU LV : List (OpenBox N))
    (hVU : listBoxUnion LV ≤ listBoxUnion LU)
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (listBoxUnion LV : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (listBoxUnion LU : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε)
    (F : listBoxUnion LU → listBoxUnion LV) (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F)
    (X : kunnethTerm (𝓡 N) (𝓡 N) (listBoxUnion LU) (listBoxUnion LV) N)
    (hX : kunnethMap (𝓡 N) (𝓡 N) (listBoxUnion LU) (listBoxUnion LV) N X =
      diagThomClass (isCompact_closure_listBoxUnion LV) hε_lt hball η hη_supp)
    (p : Fin (N + 1)) :
    compactlySupportedDeRhamCohomology.integral
        ((euclideanOrientation N).restrict (listBoxUnion LU))
        (compactFirstDeRhamCohomology.pullbackGraph hF N
          (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N)
            (by omega : p.1 + (N - p.1) = N)
            (TensorProduct.lift
              (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓡 N) (I₂ := 𝓡 N) p.1 (N - p.1))
              (X p)))) =
      integralTopForm (euclideanOrientation N) η.1.1 *
        ((-1 : ℝ) ^ (N - p.1) *
          LinearMap.trace ℝ (deRhamCohomology (𝓡 N) (listBoxUnion LU) (N - p.1))
            (deRhamCohomology.map (boxSelfMap hVU F) (contMDiff_boxSelfMap hVU F hF)
              (N - p.1))) := by
  let U := listBoxUnion LU
  let V := listBoxUnion LV
  let cη : ℝ := integralTopForm (euclideanOrientation N) η.1.1
  let ι : V → U := Opens.inclusion hVU
  have hι : ContMDiff (𝓡 N) (𝓡 N) ∞ ι := contMDiff_inclusion hVU
  let Ftilde := boxSelfMap hVU F
  have hFtilde : ContMDiff (𝓡 N) (𝓡 N) ∞ Ftilde := contMDiff_boxSelfMap hVU F hF
  have _ := finiteDimensional_deRhamCohomology_listBoxUnion LU (N - p.1)
  have _ := finiteDimensional_compactlySupportedDeRhamCohomology_listBoxUnion LU p.1
  let e := Module.finBasis ℝ (deRhamCohomology (𝓡 N) U (N - p.1))
  let oU_p := ((euclideanOrientation N).reindex
    (finCongr (by omega : N = (N - p.1) + p.1))).restrict U
  obtain ⟨f, hf⟩ := exists_dual_basis_of_bijective_pairing
    (poincarePairing (𝓡 N) U oU_p)
    (bijective_poincarePairing_listBoxUnion LU (by omega : (N - p.1) + p.1 = N)) e
  obtain ⟨c, hc⟩ := tensor_expand_basis f (X p)
  have hc_eq := kunneth_diagThomClass_coeff LU LV hVU hε_lt hball η hη_supp X hX p e f hf c hc
  rw [hc, map_sum, map_sum, map_sum, map_sum]
  have hsum_i :
      ∑ i, compactlySupportedDeRhamCohomology.integral ((euclideanOrientation N).restrict U)
          (compactFirstDeRhamCohomology.pullbackGraph hF N
            (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N)
              (by omega : p.1 + (N - p.1) = N)
              (TensorProduct.lift
                (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓡 N) (I₂ := 𝓡 N) p.1 (N - p.1))
                (f i ⊗ₜ[ℝ] c i)))) =
        cη * ((-1 : ℝ) ^ (N - p.1) *
          ∑ i, LinearMap.toMatrix e e (deRhamCohomology.map Ftilde hFtilde (N - p.1)) i i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [TensorProduct.lift.tmul]
    rw [integral_pullbackGraph_cast_extWedge F hF p (f i) (c i), hc_eq i, map_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hFcomp : deRhamCohomology.map F hF (N - p.1)
        (deRhamCohomology.map ι hι (N - p.1) (e i)) =
        deRhamCohomology.map Ftilde hFtilde (N - p.1) (e i) := by
      rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp F ι hF hι (N - p.1)]
      have hfn : ι ∘ F = Ftilde := funext fun u ↦ (boxSelfMap_apply hVU F u).symm
      simp only [hfn]
    rw [hFcomp]
    have hdiag : poincarePairing (𝓡 N) U oU_p
        (deRhamCohomology.map Ftilde hFtilde (N - p.1) (e i)) (f i) =
        LinearMap.toMatrix e e (deRhamCohomology.map Ftilde hFtilde (N - p.1)) i i := by
      conv_lhs => rw [← e.sum_repr (deRhamCohomology.map Ftilde hFtilde (N - p.1) (e i))]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hf i i, LinearMap.toMatrix_apply]
        simp
      · intro j _ hji
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hf j i]
        simp [Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdiag]
    have hsgn := neg_one_pow_lefschetz_sign (Nat.lt_succ_iff.mp p.2)
    calc
      (-1 : ℝ) ^ (p.1 * (N - p.1)) *
          (((-1 : ℝ) ^ ((N - p.1) * N) * cη) *
            LinearMap.toMatrix e e (deRhamCohomology.map Ftilde hFtilde (N - p.1)) i i)
        = ((-1 : ℝ) ^ (p.1 * (N - p.1)) * (-1 : ℝ) ^ ((N - p.1) * N)) *
            (cη * LinearMap.toMatrix e e (deRhamCohomology.map Ftilde hFtilde (N - p.1)) i i) :=
        by ring
      _ = (-1 : ℝ) ^ (N - p.1) *
            (cη * LinearMap.toMatrix e e (deRhamCohomology.map Ftilde hFtilde (N - p.1)) i i) :=
        by rw [hsgn]
      _ = cη * ((-1 : ℝ) ^ (N - p.1) *
            LinearMap.toMatrix e e (deRhamCohomology.map Ftilde hFtilde (N - p.1)) i i) :=
        by ring
  rw [hsum_i]
  congr 2
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  rfl

/-- **Graph-pullback trace formula for the diagonal Thom class on finite box unions.** -/
theorem integral_pullbackGraph_diagThomClass
    (LU LV : List (OpenBox N))
    (hVU : listBoxUnion LV ≤ listBoxUnion LU)
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (listBoxUnion LV : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (listBoxUnion LU : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε)
    (F : listBoxUnion LU → listBoxUnion LV) (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F) :
    compactlySupportedDeRhamCohomology.integral
        ((euclideanOrientation N).restrict (listBoxUnion LU))
        (compactFirstDeRhamCohomology.pullbackGraph hF N
          (diagThomClass (isCompact_closure_listBoxUnion LV) hε_lt hball η hη_supp)) =
      integralTopForm (euclideanOrientation N) η.1.1 *
        ∑ q ∈ Finset.range (N + 1), (-1 : ℝ) ^ q *
          LinearMap.trace ℝ (deRhamCohomology (𝓡 N) (listBoxUnion LU) q)
            (deRhamCohomology.map (boxSelfMap hVU F) (contMDiff_boxSelfMap hVU F hF) q) := by
  let U := listBoxUnion LU
  let V := listBoxUnion LV
  let Ftilde := boxSelfMap hVU F
  have hFtilde : ContMDiff (𝓡 N) (𝓡 N) ∞ Ftilde := contMDiff_boxSelfMap hVU F hF
  obtain ⟨X, hX⟩ := (bijective_kunnethMap_listBoxUnion LU (I := 𝓡 N) (M := V) N).2
    (diagThomClass (isCompact_closure_listBoxUnion LV) hε_lt hball η hη_supp)
  rw [← hX, kunnethMap_apply, map_sum, map_sum]
  simp_rw [integral_pullbackGraph_diagThomClass_term LU LV hVU hε_lt hball η hη_supp F hF X hX]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun q ↦ (-1 : ℝ) ^ q *
      LinearMap.trace ℝ (deRhamCohomology (𝓡 N) U q)
        (deRhamCohomology.map Ftilde hFtilde q)) (N + 1)]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun p ↦ ?_
  have hrev : (Fin.revPerm p).1 = N - p.1 := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hrev]

end BoxUnionTrace

/-! ### 2. Lefschetz Trace Formula on Finite Unions of Open Boxes -/

section BoxLefschetz

variable {N : ℕ}

/-- **Lefschetz fixed-point formula on finite box unions.** Let `U = listBoxUnion LU` and
`V = listBoxUnion LV` be finite unions of open boxes in `ℝ^N` with `V ≤ U` and an `ε₀`-collar
around `closure V` inside `U`. For any smooth map `F : U → V` whose induced self-map
`F̃ = boxSelfMap hVU F : U → U` has only nondegenerate fixed points, the alternating sum of
traces on `H^*_dR(U)` equals the sum of local Lefschetz signs over `Fix(F̃)`. -/
theorem boxLefschetz_trace_eq_sum_signs
    (LU LV : List (OpenBox N))
    (hVU : listBoxUnion LV ≤ listBoxUnion LU)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hball : ∀ y ∈ closure (listBoxUnion LV : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (listBoxUnion LU : Set (EuclideanSpace ℝ (Fin N))))
    (F : listBoxUnion LU → listBoxUnion LV) (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F)
    (hnd : ∀ x : {u : listBoxUnion LU // boxSelfMap hVU F u = u},
      IsNondegenerateFixedPt (𝓡 N) (boxSelfMap hVU F) x.1) :
    (∑ q ∈ Finset.range (N + 1), (-1 : ℝ) ^ q *
      LinearMap.trace ℝ (deRhamCohomology (𝓡 N) (listBoxUnion LU) q)
        (deRhamCohomology.map (boxSelfMap hVU F) (contMDiff_boxSelfMap hVU F hF) q)) =
      ∑ x ∈ (finite_fixedPoints_boxSelfMap hVU (isCompact_closure_listBoxUnion LV)
          hε₀ hball F hF hnd).toFinset.attach,
        (localLefschetzSign (𝓡 N) (boxSelfMap hVU F)
          ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩ : ℝ) := by
  obtain ⟨ε, hεpos, hεlt, hloc⟩ :=
    exists_ball_integralTopForm_mpullback_boxDisplacement hVU
      (isCompact_closure_listBoxUnion LV) hε₀ hball F hF hnd
  obtain ⟨η, hη_supp, hη_int⟩ :=
    exists_compactlySupportedClosedForms_integralTopForm_eq_one
      (euclideanOrientation N) (0 : EuclideanSpace ℝ (Fin N))
      (Metric.ball_mem_nhds 0 hεpos)
  have htr := integral_pullbackGraph_diagThomClass LU LV hVU hεlt hball η hη_supp F hF
  have hdisp := integral_pullbackGraph_diagThomClass_eq_displacement
    (isCompact_closure_listBoxUnion LV) hεlt hball η hη_supp F hF
  have hη_itf : IntegrableTopForm η.1.1 :=
    η.1.isSmoothForm.integrableTopForm
      ((mem_compactlySupportedForms (𝓡 N)).mp
        ((mem_compactlySupportedClosedForms (𝓡 N)).mp η.2).1)
      (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  have hdeg := hloc η.1.1 hη_itf hη_supp
  rw [hη_int, one_mul] at htr
  rw [hη_int, mul_one] at hdeg
  exact htr.symm.trans (hdisp.trans hdeg)

end BoxLefschetz

end TauCeti
