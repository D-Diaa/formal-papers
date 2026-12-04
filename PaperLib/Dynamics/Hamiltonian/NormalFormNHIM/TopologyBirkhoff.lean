/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.NormalFormNHIM.ManifoldMonodromy
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# NHIM Energy-Surface Topology and Complex Birkhoff Normal Form Dictionary

Foundations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for
constant-energy sphere and cylinder homeomorphisms of normally hyperbolic invariant manifolds and
the complex Birkhoff normal form polynomial conversion dictionary.

## Main definitions

- `Dynamics.nhimEnergySphereHomeomorph`: homeomorphism from the constant-energy NHIM
  level $\{H_{\mathrm{quad}} = E\} \cap \mathcal{M}_0$ onto $S^{2f - 1}$ for $E > E_0$ and
  $\omega_k > 0$.
- `Dynamics.stableEnergyCylinderHomeomorph`,
  `Dynamics.unstableEnergyCylinderHomeomorph`: homeomorphisms from the constant-energy
  local stable and unstable manifolds onto $S^{2f - 1} \times \mathbb{R}$.
- `Dynamics.birkhoffDiagPoly`: diagonal Birkhoff normal form polynomial via
  $w_j \mapsto x_j \xi_j$.
- `Dynamics.actionAngleSubst`: complex action-angle substitution $I = x_0 \xi_0$,
  $J_k = i x_{k+1} \xi_{k+1}$.
- `Dynamics.diagToActionAngle`, `Dynamics.actionAngleToDiag`: mutually inverse
  conversions between diagonal Birkhoff variables $(w_0, w_{k+1})$ and real-form action variables
  $(I, J_k)$.
- `Dynamics.realToBirkhoffCoord`: canonical map from real phase space to complex Birkhoff
  coordinates $(x, \xi) \in \mathbb{C}^{f+1} \times \mathbb{C}^{f+1}$.

## Main results

- `Dynamics.actionAngleSubst_diagToActionAngle`,
  `Dynamics.birkhoffDiagPoly_actionAngleToDiag`: composition identities linking
  `Dynamics.birkhoffDiagPoly` and `Dynamics.actionAngleSubst`.
- `Dynamics.coeff_sumElim_birkhoffDiagPoly`,
  `Dynamics.coeff_diagToActionAngle`,
  `Dynamics.coeff_diagToActionAngle_single_zero`,
  `Dynamics.coeff_diagToActionAngle_single_succ`,
  `Dynamics.coeff_diagToActionAngle_single_zero_add_succ`,
  `Dynamics.two_mul_coeff_diagToActionAngle_two_smul_zero`: multi-index coefficient
  conversion formulas ($\lambda = h_{e_0}$, $\omega_k = h_{e_{k+1}} / i$,
  $b_k = h_{e_0 + e_{k+1}} / i$, $a = 2 h_{2 e_0}$).
- `Dynamics.eval_realToBirkhoffCoord_actionAngleSubst`: evaluation of
  `Dynamics.actionAngleSubst P` at `Dynamics.realToBirkhoffCoord z` equals
  evaluating $P$ at $(I(z), J(z))$.
- `Dynamics.exists_active_nhim_energy_witness`: active non-vacuity and manifold distinctness
  witness on `SaddleCenterPhase 1`.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, New York, 1989, Appendix 7, ISBN 978-0-387-96890-2,
  doi:10.1007/978-1-4757-2063-1.

## Tags

normally hyperbolic invariant manifold, Birkhoff normal form, action-angle coordinates,
constant-energy surface, symplectic topology
-/

public section

namespace Dynamics

open Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### Constant-energy sphere and cylinder homeomorphisms -/

section EnergyTopology

private def finSumSelfEquiv (f : ℕ) : Fin f ⊕ Fin f ≃ Fin (2 * f) where
  toFun | Sum.inl k => ⟨2 * k.1, by omega⟩ | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  invFun j := if j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩ else Sum.inr ⟨j.1 / 2, by omega⟩
  left_inv x := by
    rcases x with k | k; · simp
    · dsimp only; split_ifs with h; · omega
      · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv j := by ext; dsimp only; split_ifs with h <;> dsimp only <;> omega

@[simp] private lemma finSumSelfEquiv_inl (f : ℕ) (k : Fin f) :
    finSumSelfEquiv f (Sum.inl k) = ⟨2 * k.1, by omega⟩ := rfl

@[simp] private lemma finSumSelfEquiv_inr (f : ℕ) (k : Fin f) :
    finSumSelfEquiv f (Sum.inr k) = ⟨2 * k.1 + 1, by omega⟩ := rfl

@[simp] private lemma finSumSelfEquiv_symm_inl (f : ℕ) (k : Fin f) (h : 2 * k.1 < 2 * f) :
    (finSumSelfEquiv f).symm ⟨2 * k.1, h⟩ = Sum.inl k := by
  simpa [finSumSelfEquiv_inl] using (finSumSelfEquiv f).symm_apply_apply (Sum.inl k)

@[simp] private lemma finSumSelfEquiv_symm_inr (f : ℕ) (k : Fin f) (h : 2 * k.1 + 1 < 2 * f) :
    (finSumSelfEquiv f).symm ⟨2 * k.1 + 1, h⟩ = Sum.inr k := by
  simpa [finSumSelfEquiv_inr] using (finSumSelfEquiv f).symm_apply_apply (Sum.inr k)

private noncomputable def bathPack {f : ℕ} (u v : Fin f → ℝ) : EuclideanSpace ℝ (Fin (2 * f)) :=
  WithLp.toLp 2 (Sum.elim u v ∘ (finSumSelfEquiv f).symm)

@[simp] private lemma bathPack_apply {f : ℕ} (u v : Fin f → ℝ) (j : Fin (2 * f)) :
    (bathPack u v).ofLp j = Sum.elim u v ((finSumSelfEquiv f).symm j) := rfl

private def bathUnpack {f : ℕ} (w : EuclideanSpace ℝ (Fin (2 * f))) :
    (Fin f → ℝ) × (Fin f → ℝ) :=
  (fun k : Fin f ↦ w.ofLp (finSumSelfEquiv f (Sum.inl k)),
   fun k : Fin f ↦ w.ofLp (finSumSelfEquiv f (Sum.inr k)))

@[simp] private lemma bathUnpack_fst_apply {f : ℕ} (w : EuclideanSpace ℝ (Fin (2 * f)))
    (k : Fin f) :
    (bathUnpack w).1 k = w.ofLp (finSumSelfEquiv f (Sum.inl k)) := rfl

@[simp] private lemma bathUnpack_snd_apply {f : ℕ} (w : EuclideanSpace ℝ (Fin (2 * f)))
    (k : Fin f) :
    (bathUnpack w).2 k = w.ofLp (finSumSelfEquiv f (Sum.inr k)) := rfl

private lemma bathPack_bathUnpack {f : ℕ} (w : EuclideanSpace ℝ (Fin (2 * f))) :
    bathPack (bathUnpack w).1 (bathUnpack w).2 = w := by
  rw [← WithLp.toLp_ofLp 2 w]
  refine congrArg (WithLp.toLp 2) (funext fun j ↦ ?_)
  have hj := (finSumSelfEquiv f).apply_symm_apply j
  rcases h : (finSumSelfEquiv f).symm j with k | k <;> (rw [h] at hj; rw [← hj]; simp [bathUnpack])

private lemma norm_sq_bathPack {f : ℕ} (u v : Fin f → ℝ) :
    ‖bathPack u v‖ ^ 2 = ∑ k : Fin f, (u k ^ 2 + v k ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  rw [← (finSumSelfEquiv f).sum_comp (fun j : Fin (2 * f) ↦ (bathPack u v).ofLp j ^ 2),
    Fintype.sum_sum_type (fun k : Fin f ⊕ Fin f ↦ (bathPack u v).ofLp (finSumSelfEquiv f k) ^ 2)]
  simp [bathPack, Finset.sum_add_distrib]

private noncomputable def scaledBathVec {f : ℕ} (E₀ E : ℝ) (ω : Fin f → ℝ)
    (z : SaddleCenterPhase f) : EuclideanSpace ℝ (Fin (2 * f)) :=
  bathPack (fun k : Fin f ↦ Real.sqrt (ω k / (2 * (E - E₀))) * z.1.ofLp k.succ)
    (fun k : Fin f ↦ Real.sqrt (ω k / (2 * (E - E₀))) * z.2.ofLp k.succ)

private lemma norm_scaledBathVec_eq_one {f : ℕ} {E₀ E : ℝ} (lam : ℝ) {ω : Fin f → ℝ}
    (hE : E₀ < E) (hω : ∀ k, 0 < ω k) {z : SaddleCenterPhase f}
    (hsad : saddleAction z = 0)
    (hen : normalFormHamiltonian (quadNormalForm E₀ lam ω) z = E) :
    scaledBathVec E₀ E ω z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * f))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hdiff : 0 < E - E₀ := sub_pos.mpr hE
  have hsum : ∑ k : Fin f, ω k * bathAction z k = E - E₀ := by
    have h0 := hen
    simp only [normalFormHamiltonian_def, quadNormalForm_apply, hsad, mul_zero, add_zero,
      bathActions_apply] at h0; linarith
  have hsq : ‖scaledBathVec E₀ E ω z‖ ^ 2 = 1 := by
    rw [scaledBathVec, norm_sq_bathPack,
      show (∑ k : Fin f, ((Real.sqrt (ω k / (2 * (E - E₀))) * z.1.ofLp k.succ) ^ 2 +
        (Real.sqrt (ω k / (2 * (E - E₀))) * z.2.ofLp k.succ) ^ 2)) =
        (E - E₀)⁻¹ * ∑ k : Fin f, ω k * bathAction z k by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hck : Real.sqrt (ω k / (2 * (E - E₀))) ^ 2 = ω k / (2 * (E - E₀)) :=
          Real.sq_sqrt (div_nonneg (hω k).le (by positivity))
        rw [mul_pow, mul_pow, ← mul_add, hck, bathAction_def]; field_simp [hdiff.ne'],
      hsum, inv_mul_cancel₀ hdiff.ne']
  nlinarith [norm_nonneg (scaledBathVec E₀ E ω z)]

private noncomputable def unscaledBathPoint {f : ℕ} (E₀ E : ℝ) (ω : Fin f → ℝ)
    (q₀ p₀ : ℝ) (w : EuclideanSpace ℝ (Fin (2 * f))) : SaddleCenterPhase f :=
  (WithLp.toLp 2 (Fin.cons q₀ (fun k : Fin f ↦
      (bathUnpack w).1 k / Real.sqrt (ω k / (2 * (E - E₀))))),
   WithLp.toLp 2 (Fin.cons p₀ (fun k : Fin f ↦
      (bathUnpack w).2 k / Real.sqrt (ω k / (2 * (E - E₀))))))

private lemma energy_unscaledBathPoint {f : ℕ} {E₀ E : ℝ} (lam : ℝ) {ω : Fin f → ℝ}
    (hE : E₀ < E) (hω : ∀ k, 0 < ω k) {q₀ p₀ : ℝ} (hsad : p₀ ^ 2 - q₀ ^ 2 = 0)
    {w : EuclideanSpace ℝ (Fin (2 * f))} (hw : w ∈ Metric.sphere 0 1) :
    normalFormHamiltonian (quadNormalForm E₀ lam ω) (unscaledBathPoint E₀ E ω q₀ p₀ w) = E := by
  have hdiff : 0 < E - E₀ := sub_pos.mpr hE
  have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  have hsad_pt : saddleAction (unscaledBathPoint E₀ E ω q₀ p₀ w) = 0 := by
    simp [saddleAction_apply, unscaledBathPoint, hsad]
  simp only [normalFormHamiltonian_def, quadNormalForm_apply, hsad_pt, mul_zero, add_zero,
    bathActions_apply]
  have hterm : ∑ k : Fin f, ω k * bathAction (unscaledBathPoint E₀ E ω q₀ p₀ w) k =
      (E - E₀) * ∑ k : Fin f, ((bathUnpack w).1 k ^ 2 + (bathUnpack w).2 k ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : Real.sqrt (ω k / (2 * (E - E₀))) ^ 2 = ω k / (2 * (E - E₀)) :=
      Real.sq_sqrt (div_nonneg (hω k).le (by positivity))
    simp only [bathAction_apply, unscaledBathPoint, Fin.cons_succ, div_pow, hck]
    field_simp [(hω k).ne', hdiff.ne']
  have hnorm := norm_sq_bathPack (bathUnpack w).1 (bathUnpack w).2
  rw [bathPack_bathUnpack, hw_norm] at hnorm; rw [hterm, ← hnorm]; ring

private lemma scaledBathVec_unscaledBathPoint {f : ℕ} {E₀ E : ℝ} {ω : Fin f → ℝ}
    (hE : E₀ < E) (hω : ∀ k, 0 < ω k) (q₀ p₀ : ℝ) (w : EuclideanSpace ℝ (Fin (2 * f))) :
    scaledBathVec E₀ E ω (unscaledBathPoint E₀ E ω q₀ p₀ w) = w := by
  have hc : ∀ k : Fin f, Real.sqrt (ω k / (2 * (E - E₀))) ≠ 0 := fun k ↦
    (Real.sqrt_pos.mpr (div_pos (hω k) (mul_pos two_pos (sub_pos.mpr hE)))).ne'
  simp only [scaledBathVec, unscaledBathPoint, WithLp.ofLp_toLp, Fin.cons_succ,
    show (fun k : Fin f ↦ Real.sqrt (ω k / (2 * (E - E₀))) *
      ((bathUnpack w).1 k / Real.sqrt (ω k / (2 * (E - E₀))))) = (bathUnpack w).1 from
      funext fun k ↦ mul_div_cancel₀ _ (hc k),
    show (fun k : Fin f ↦ Real.sqrt (ω k / (2 * (E - E₀))) *
      ((bathUnpack w).2 k / Real.sqrt (ω k / (2 * (E - E₀))))) = (bathUnpack w).2 from
      funext fun k ↦ mul_div_cancel₀ _ (hc k)]
  exact bathPack_bathUnpack w

private lemma unscaledBathPoint_scaledBathVec {f : ℕ} {E₀ E : ℝ} {ω : Fin f → ℝ}
    (hE : E₀ < E) (hω : ∀ k, 0 < ω k) (z : SaddleCenterPhase f) :
    unscaledBathPoint E₀ E ω (z.1.ofLp 0) (z.2.ofLp 0) (scaledBathVec E₀ E ω z) = z := by
  ext j <;> refine Fin.cases (by simp [unscaledBathPoint]) (fun k ↦ ?_) j <;>
    (have hck : Real.sqrt (ω k / (2 * (E - E₀))) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (hω k) (mul_pos two_pos (sub_pos.mpr hE)))).ne'
     simp only [unscaledBathPoint, scaledBathVec, bathUnpack, bathPack, WithLp.ofLp_toLp,
       Fin.cons_succ, Function.comp_apply, finSumSelfEquiv_inl, finSumSelfEquiv_inr,
       finSumSelfEquiv_symm_inl, finSumSelfEquiv_symm_inr, Sum.elim_inl, Sum.elim_inr]
     exact mul_div_cancel_left₀ _ hck)

private lemma continuous_scaledBathVec {f : ℕ} (E₀ E : ℝ) (ω : Fin f → ℝ) :
    Continuous (scaledBathVec E₀ E ω) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * f) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  rcases h : (finSumSelfEquiv f).symm j with k | k <;>
    simp only [Function.comp_apply, h, Sum.elim_inl, Sum.elim_inr]
  · exact continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (f + 1) ↦ ℝ) k.succ).comp continuous_fst)
  · exact continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (f + 1) ↦ ℝ) k.succ).comp continuous_snd)

private lemma continuous_unscaledBathPoint {f : ℕ} (E₀ E : ℝ) (ω : Fin f → ℝ)
    {α : Type*} [TopologicalSpace α] {fq fp : α → ℝ}
    {fw : α → EuclideanSpace ℝ (Fin (2 * f))}
    (hfq : Continuous fq) (hfp : Continuous fp) (hfw : Continuous fw) :
    Continuous (fun a : α ↦ unscaledBathPoint E₀ E ω (fq a) (fp a) (fw a)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin (f + 1) ↦ ℝ)).comp (continuous_pi fun j ↦
    Fin.cases hfq (fun k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin (2 * f) ↦ ℝ)
      (finSumSelfEquiv f (Sum.inl k))).comp hfw).div_const _) j)).prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin (f + 1) ↦ ℝ)).comp (continuous_pi fun j ↦
      Fin.cases hfp (fun k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin (2 * f) ↦ ℝ)
        (finSumSelfEquiv f (Sum.inr k))).comp hfw).div_const _) j))

/-- On the NHIM, the constant-energy level $\{H_{\mathrm{quad}} = E\}$ ($E > E_0$, $\omega_k > 0$)
is canonically homeomorphic to the unit sphere $S^{2f - 1} \subset \mathbb{R}^{2f}$. -/
noncomputable def nhimEnergySphereHomeomorph {f : ℕ} {E₀ E : ℝ} (lam : ℝ) {ω : Fin f → ℝ}
    (hE : E₀ < E) (hω : ∀ k, 0 < ω k) :
    ↥(nhimSubmanifold f ∩ {z | normalFormHamiltonian (quadNormalForm E₀ lam ω) z = E}) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * f))) 1 where
  toFun z := ⟨scaledBathVec E₀ E ω z.1,
    norm_scaledBathVec_eq_one lam hE hω (saddleAction_eq_zero_of_mem_nhimSubmanifold z.2.1) z.2.2⟩
  invFun w := ⟨unscaledBathPoint E₀ E ω 0 0 w.1,
    ⟨⟨by simp [unscaledBathPoint], by simp [unscaledBathPoint]⟩,
      energy_unscaledBathPoint lam hE hω (by ring) w.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    have hz : unscaledBathPoint E₀ E ω 0 0 (scaledBathVec E₀ E ω z.1) =
        unscaledBathPoint E₀ E ω (z.1.1.ofLp 0) (z.1.2.ofLp 0) (scaledBathVec E₀ E ω z.1) := by
      rw [z.2.1.1, z.2.1.2]
    exact hz.trans (unscaledBathPoint_scaledBathVec hE hω z.1)
  right_inv w := Subtype.ext (scaledBathVec_unscaledBathPoint hE hω 0 0 w.1)
  continuous_toFun := continuous_induced_rng.mpr
    ((continuous_scaledBathVec E₀ E ω).comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_unscaledBathPoint E₀ E ω continuous_const continuous_const continuous_subtype_val)

private noncomputable def signedCylinderHomeomorph {f : ℕ} {E₀ E : ℝ} (lam σ : ℝ)
    (hσ : σ ^ 2 = 1) {ω : Fin f → ℝ} (hE : E₀ < E) (hω : ∀ k, 0 < ω k) :
    ↥({z : SaddleCenterPhase f | z.2.ofLp 0 = σ * z.1.ofLp 0} ∩
      {z | normalFormHamiltonian (quadNormalForm E₀ lam ω) z = E}) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * f))) 1 × ℝ where
  toFun z := (⟨scaledBathVec E₀ E ω z.1,
    norm_scaledBathVec_eq_one lam hE hω
      (by rw [saddleAction_def, z.2.1]; ring_nf; rw [hσ]; ring) z.2.2⟩, z.1.1.ofLp 0)
  invFun p := ⟨unscaledBathPoint E₀ E ω p.2 (σ * p.2) p.1.1,
    ⟨by simp [unscaledBathPoint],
      energy_unscaledBathPoint lam hE hω (by linear_combination p.2 ^ 2 * hσ) p.1.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    have hz : unscaledBathPoint E₀ E ω (z.1.1.ofLp 0) (σ * z.1.1.ofLp 0)
        (scaledBathVec E₀ E ω z.1) =
        unscaledBathPoint E₀ E ω (z.1.1.ofLp 0) (z.1.2.ofLp 0) (scaledBathVec E₀ E ω z.1) := by
      rw [z.2.1]
    exact hz.trans (unscaledBathPoint_scaledBathVec hE hω z.1)
  right_inv p := Prod.ext (Subtype.ext (scaledBathVec_unscaledBathPoint hE hω p.2 (σ * p.2) p.1.1))
    (by simp [unscaledBathPoint])
  continuous_toFun := Continuous.prodMk
    (continuous_induced_rng.mpr ((continuous_scaledBathVec E₀ E ω).comp continuous_subtype_val))
    ((PiLp.continuous_apply 2 (fun _ : Fin (f + 1) ↦ ℝ) 0).comp
      (continuous_fst.comp continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_unscaledBathPoint E₀ E ω continuous_snd (continuous_const.mul continuous_snd)
      (continuous_subtype_val.comp continuous_fst))

/-- On the stable manifold $W^s = \{p_0 = -q_0\}$, the constant-energy level
$\{H_{\mathrm{quad}} = E\}$ ($E > E_0$, $\omega_k > 0$) is canonically homeomorphic to the
cylinder $S^{2f - 1} \times \mathbb{R}$. -/
noncomputable def stableEnergyCylinderHomeomorph {f : ℕ} {E₀ E : ℝ} (lam : ℝ) {ω : Fin f → ℝ}
    (hE : E₀ < E) (hω : ∀ k, 0 < ω k) :
    ↥(localStableManifold f ∩ {z | normalFormHamiltonian (quadNormalForm E₀ lam ω) z = E}) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * f))) 1 × ℝ :=
  (Homeomorph.setCongr (Set.ext fun z ↦ by
    simp only [Set.mem_inter_iff, mem_localStableManifold_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], h2⟩⟩)).trans
    (signedCylinderHomeomorph lam (-1) (by norm_num) hE hω)

/-- On the unstable manifold $W^u = \{p_0 = q_0\}$, the constant-energy level
$\{H_{\mathrm{quad}} = E\}$ ($E > E_0$, $\omega_k > 0$) is canonically homeomorphic to the
cylinder $S^{2f - 1} \times \mathbb{R}$. -/
noncomputable def unstableEnergyCylinderHomeomorph {f : ℕ} {E₀ E : ℝ} (lam : ℝ) {ω : Fin f → ℝ}
    (hE : E₀ < E) (hω : ∀ k, 0 < ω k) :
    ↥(localUnstableManifold f ∩ {z | normalFormHamiltonian (quadNormalForm E₀ lam ω) z = E}) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * f))) 1 × ℝ :=
  (Homeomorph.setCongr (Set.ext fun z ↦ by
    simp only [Set.mem_inter_iff, mem_localUnstableManifold_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], h2⟩⟩)).trans
    (signedCylinderHomeomorph lam 1 (by norm_num) hE hω)

end EnergyTopology

/-! ### Complex Birkhoff normal form polynomial action-angle conversion dictionary -/

section BirkhoffDictionary

/-- Diagonal Birkhoff normal form polynomial in $\mathbb{C}[x_0, \dots, x_f, \xi_0, \dots, \xi_f]$
generated by substituting $w_j \mapsto x_j \xi_j$ ($j \in \mathrm{Fin}\,(f + 1)$). -/
noncomputable def birkhoffDiagPoly {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ) :
    MvPolynomial (Fin (f + 1) ⊕ Fin (f + 1)) ℂ :=
  MvPolynomial.aeval
    (fun j : Fin (f + 1) ↦ MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)) h

/-- Definitional expansion of `Dynamics.birkhoffDiagPoly`. -/
lemma birkhoffDiagPoly_def {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ) :
    birkhoffDiagPoly h = MvPolynomial.aeval
      (fun j : Fin (f + 1) ↦ MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)) h := by rfl

@[simp] lemma birkhoffDiagPoly_X {f : ℕ} (j : Fin (f + 1)) :
    birkhoffDiagPoly (MvPolynomial.X j) =
      MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) := by
  simp [birkhoffDiagPoly_def]

/-- Complex action-angle substitution $I = x_0 \xi_0$, $J_k = i x_{k+1} \xi_{k+1}$. -/
noncomputable def actionAngleSubst {f : ℕ} (P : MvPolynomial (Fin (f + 1)) ℂ) :
    MvPolynomial (Fin (f + 1) ⊕ Fin (f + 1)) ℂ :=
  MvPolynomial.aeval
    (Fin.cases (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0))
      (fun k : Fin f ↦ MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inl k.succ) *
        MvPolynomial.X (Sum.inr k.succ))) P

/-- Definitional expansion of `Dynamics.actionAngleSubst`. -/
lemma actionAngleSubst_def {f : ℕ} (P : MvPolynomial (Fin (f + 1)) ℂ) :
    actionAngleSubst P = MvPolynomial.aeval
      (Fin.cases (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0))
        (fun k : Fin f ↦ MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inl k.succ) *
          MvPolynomial.X (Sum.inr k.succ))) P := by rfl

@[simp] lemma actionAngleSubst_X_zero {f : ℕ} :
    actionAngleSubst (f := f) (MvPolynomial.X 0) =
      MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) := by
  simp [actionAngleSubst_def]

@[simp] lemma actionAngleSubst_X_succ {f : ℕ} (k : Fin f) :
    actionAngleSubst (MvPolynomial.X k.succ) =
      MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inl k.succ) *
        MvPolynomial.X (Sum.inr k.succ) := by
  simp [actionAngleSubst_def]

/-- Conversion from diagonal Birkhoff variables $w_j = x_j \xi_j$ to real-form action variables
$I = w_0$, $J_k = i w_{k+1}$ ($w_{k+1} = -i J_k$). -/
noncomputable def diagToActionAngle {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ) :
    MvPolynomial (Fin (f + 1)) ℂ :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun k : Fin f ↦ MvPolynomial.C (-Complex.I) * MvPolynomial.X k.succ)) h

/-- Definitional expansion of `Dynamics.diagToActionAngle`. -/
lemma diagToActionAngle_def {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ) :
    diagToActionAngle h = MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
      (fun k : Fin f ↦ MvPolynomial.C (-Complex.I) * MvPolynomial.X k.succ)) h := by rfl

@[simp] lemma diagToActionAngle_X_zero {f : ℕ} :
    diagToActionAngle (f := f) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [diagToActionAngle_def]

@[simp] lemma diagToActionAngle_X_succ {f : ℕ} (k : Fin f) :
    diagToActionAngle (MvPolynomial.X k.succ) =
      MvPolynomial.C (-Complex.I) * MvPolynomial.X k.succ := by
  simp [diagToActionAngle_def]

/-- Conversion from real-form action variables $(I, J_k)$ to diagonal Birkhoff variables
$(w_0, w_{k+1})$ via $I \mapsto w_0$, $J_k \mapsto i w_{k+1}$. -/
noncomputable def actionAngleToDiag {f : ℕ} (P : MvPolynomial (Fin (f + 1)) ℂ) :
    MvPolynomial (Fin (f + 1)) ℂ :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun k : Fin f ↦ MvPolynomial.C Complex.I * MvPolynomial.X k.succ)) P

/-- Definitional expansion of `Dynamics.actionAngleToDiag`. -/
lemma actionAngleToDiag_def {f : ℕ} (P : MvPolynomial (Fin (f + 1)) ℂ) :
    actionAngleToDiag P = MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
      (fun k : Fin f ↦ MvPolynomial.C Complex.I * MvPolynomial.X k.succ)) P := by rfl

@[simp] lemma actionAngleToDiag_X_zero {f : ℕ} :
    actionAngleToDiag (f := f) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [actionAngleToDiag_def]

@[simp] lemma actionAngleToDiag_X_succ {f : ℕ} (k : Fin f) :
    actionAngleToDiag (MvPolynomial.X k.succ) =
      MvPolynomial.C Complex.I * MvPolynomial.X k.succ := by
  simp [actionAngleToDiag_def]

private lemma aeval_comp_finSucc {f : ℕ}
    (u : Fin (f + 1) → MvPolynomial (Fin (f + 1)) ℂ)
    (v : Fin (f + 1) → MvPolynomial (Fin (f + 1) ⊕ Fin (f + 1)) ℂ)
    (P : MvPolynomial (Fin (f + 1)) ℂ) :
    MvPolynomial.aeval v (MvPolynomial.aeval u P) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval v (u j)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

/-- Composing `Dynamics.diagToActionAngle` with `Dynamics.actionAngleSubst` recovers
`Dynamics.birkhoffDiagPoly`. -/
theorem actionAngleSubst_diagToActionAngle {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ) :
    actionAngleSubst (diagToActionAngle h) = birkhoffDiagPoly h := by
  rw [actionAngleSubst_def, diagToActionAngle_def, aeval_comp_finSucc, birkhoffDiagPoly_def]
  congr 1; ext j; refine Fin.cases (by simp) (fun k ↦ ?_) j
  simp only [Fin.cases_succ, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  rw [← mul_assoc (MvPolynomial.C (-Complex.I)), ← mul_assoc (MvPolynomial.C (-Complex.I)),
    ← map_mul, neg_mul, Complex.I_mul_I, neg_neg, map_one, one_mul]

/-- Composing `Dynamics.actionAngleToDiag` with `Dynamics.birkhoffDiagPoly` recovers
`Dynamics.actionAngleSubst`. -/
theorem birkhoffDiagPoly_actionAngleToDiag {f : ℕ} (P : MvPolynomial (Fin (f + 1)) ℂ) :
    birkhoffDiagPoly (actionAngleToDiag P) = actionAngleSubst P := by
  rw [birkhoffDiagPoly_def, actionAngleToDiag_def, aeval_comp_finSucc, actionAngleSubst_def]
  congr 1; ext j; refine Fin.cases (by simp) (fun k ↦ ?_) j
  simp only [Fin.cases_succ, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq, mul_assoc]

/-- The diagonal coefficient $h_\alpha$ of `Dynamics.birkhoffDiagPoly h` at the paired multi-index
$(\alpha, \alpha)$ equals `h.coeff α`. -/
theorem coeff_sumElim_birkhoffDiagPoly {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ)
    (α : Fin (f + 1) →₀ ℕ) :
    (birkhoffDiagPoly h).coeff (Finsupp.sumElim α α) = h.coeff α := by
  induction h using MvPolynomial.induction_on' with
  | monomial β c =>
      have hmon : birkhoffDiagPoly (MvPolynomial.monomial β c) =
          MvPolynomial.monomial (Finsupp.sumElim β β) c := by
        rw [birkhoffDiagPoly_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          β.prod_fintype _ (fun _ ↦ pow_zero _), MvPolynomial.monomial_eq,
          (Finsupp.sumElim β β).prod_fintype _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
        simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.sumElim_apply,
          Sum.elim_inl, Sum.elim_inr]
      rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hinj : Finsupp.sumElim β β = Finsupp.sumElim α α ↔ β = α :=
        ⟨fun heq ↦ Finsupp.ext fun j ↦
          congrArg (fun g : Fin (f + 1) ⊕ Fin (f + 1) →₀ ℕ ↦ g (Sum.inl j)) heq,
         fun heq ↦ by rw [heq]⟩
      by_cases hβα : β = α
      · simp [hβα]
      · simp [hβα, mt hinj.mp hβα]
  | add p q hp hq =>
      simp only [birkhoffDiagPoly_def, map_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply] at hp hq ⊢; rw [hp, hq]

/-- General multi-index coefficient conversion formula for `Dynamics.diagToActionAngle`:
$\mathrm{coeff}_\alpha(\mathrm{diagToActionAngle}(h)) = (-i)^{\sum_k \alpha_{k+1}} h_\alpha$. -/
theorem coeff_diagToActionAngle {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ)
    (α : Fin (f + 1) →₀ ℕ) :
    (diagToActionAngle h).coeff α =
      (-Complex.I) ^ (∑ k : Fin f, α k.succ) * h.coeff α := by
  induction h using MvPolynomial.induction_on' with
  | monomial β c =>
      have hmon : diagToActionAngle (MvPolynomial.monomial β c) =
          MvPolynomial.monomial β ((-Complex.I) ^ (∑ k : Fin f, β k.succ) * c) := by
        rw [diagToActionAngle_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          β.prod_fintype _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ,
          MvPolynomial.monomial_eq, β.prod_fintype _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, map_mul]
        have hprod :
            (∏ k : Fin f, (MvPolynomial.C (-Complex.I) * MvPolynomial.X k.succ) ^ β k.succ) =
            MvPolynomial.C ((-Complex.I) ^ ∑ k : Fin f, β k.succ) *
              ∏ k : Fin f, MvPolynomial.X k.succ ^ β k.succ := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
            Finset.prod_pow_eq_pow_sum]
        rw [hprod]; ring
      rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hβα : β = α
      · subst hβα; simp
      · simp [hβα]
  | add p q hp hq =>
      simp only [diagToActionAngle_def, map_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply] at hp hq ⊢; rw [hp, hq]; ring

/-- Coefficient extraction for the linear saddle rate: $\lambda = h_{e_0}$. -/
theorem coeff_diagToActionAngle_single_zero {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ) :
    (diagToActionAngle h).coeff (Finsupp.single 0 1) = h.coeff (Finsupp.single 0 1) := by
  rw [coeff_diagToActionAngle]; simp

/-- Coefficient extraction for each elliptic bath frequency: $\omega_k = h_{e_{k+1}} / i$. -/
theorem coeff_diagToActionAngle_single_succ {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ)
    (k : Fin f) :
    (diagToActionAngle h).coeff (Finsupp.single k.succ 1) =
      h.coeff (Finsupp.single k.succ 1) / Complex.I := by
  rw [coeff_diagToActionAngle,
    show (∑ j : Fin f, (Finsupp.single k.succ (1 : ℕ)) j.succ) = 1 by simp [Finsupp.single_apply],
    pow_one, div_eq_mul_inv, Complex.inv_I, mul_comm]

/-- Coefficient extraction for each saddle-bath coupling coefficient:
$b_k = h_{e_0 + e_{k+1}} / i$. -/
theorem coeff_diagToActionAngle_single_zero_add_succ {f : ℕ} (h : MvPolynomial (Fin (f + 1)) ℂ)
    (k : Fin f) :
    (diagToActionAngle h).coeff (Finsupp.single 0 1 + Finsupp.single k.succ 1) =
      h.coeff (Finsupp.single 0 1 + Finsupp.single k.succ 1) / Complex.I := by
  rw [coeff_diagToActionAngle,
    show (∑ j : Fin f,
      ((Finsupp.single 0 (1 : ℕ) + Finsupp.single k.succ 1) : Fin (f + 1) →₀ ℕ) j.succ) = 1 by
      simp [Finsupp.add_apply, Finsupp.single_apply],
    pow_one, div_eq_mul_inv, Complex.inv_I, mul_comm]

/-- Coefficient extraction for the quadratic saddle self-nonlinearity: $a = 2 h_{2 e_0}$. -/
theorem two_mul_coeff_diagToActionAngle_two_smul_zero {f : ℕ}
    (h : MvPolynomial (Fin (f + 1)) ℂ) :
    2 * (diagToActionAngle h).coeff (2 • Finsupp.single 0 1) =
      2 * h.coeff (2 • Finsupp.single 0 1) := by
  rw [coeff_diagToActionAngle]; simp

/-- Canonical transformation from real phase space `SaddleCenterPhase f` to complex Birkhoff
coordinates $(x, \xi) \in \mathbb{C}^{f+1} \times \mathbb{C}^{f+1}$. -/
noncomputable def realToBirkhoffCoord {f : ℕ} (z : SaddleCenterPhase f) :
    Fin (f + 1) ⊕ Fin (f + 1) → ℂ
  | Sum.inl j =>
      Fin.cases (((z.2.ofLp 0 + z.1.ofLp 0) / Real.sqrt 2 : ℝ) : ℂ)
        (fun k : Fin f ↦
          ((z.1.ofLp k.succ : ℂ) - Complex.I * (z.2.ofLp k.succ : ℂ)) / (Real.sqrt 2 : ℂ)) j
  | Sum.inr j =>
      Fin.cases (((z.2.ofLp 0 - z.1.ofLp 0) / Real.sqrt 2 : ℝ) : ℂ)
        (fun k : Fin f ↦
          ((z.2.ofLp k.succ : ℂ) - Complex.I * (z.1.ofLp k.succ : ℂ)) / (Real.sqrt 2 : ℂ)) j

@[simp]
lemma realToBirkhoffCoord_inl {f : ℕ} (z : SaddleCenterPhase f) (j : Fin (f + 1)) :
    realToBirkhoffCoord z (Sum.inl j) =
      Fin.cases (((z.2.ofLp 0 + z.1.ofLp 0) / Real.sqrt 2 : ℝ) : ℂ)
        (fun k : Fin f ↦
          ((z.1.ofLp k.succ : ℂ) - Complex.I * (z.2.ofLp k.succ : ℂ)) / (Real.sqrt 2 : ℂ)) j := by
  rfl

@[simp]
lemma realToBirkhoffCoord_inr {f : ℕ} (z : SaddleCenterPhase f) (j : Fin (f + 1)) :
    realToBirkhoffCoord z (Sum.inr j) =
      Fin.cases (((z.2.ofLp 0 - z.1.ofLp 0) / Real.sqrt 2 : ℝ) : ℂ)
        (fun k : Fin f ↦
          ((z.2.ofLp k.succ : ℂ) - Complex.I * (z.1.ofLp k.succ : ℂ)) / (Real.sqrt 2 : ℂ)) j := by
  rfl

/-- Evaluation of `Dynamics.actionAngleSubst P` at `Dynamics.realToBirkhoffCoord z` agrees with
evaluating $P$ at the real saddle and bath actions $(I(z), J(z))$. -/
theorem eval_realToBirkhoffCoord_actionAngleSubst {f : ℕ}
    (P : MvPolynomial (Fin (f + 1)) ℂ) (z : SaddleCenterPhase f) :
    MvPolynomial.eval (realToBirkhoffCoord z) (actionAngleSubst P) =
      MvPolynomial.eval
        (Fin.cases (saddleAction z : ℂ) (fun k : Fin f ↦ (bathAction z k : ℂ))) P := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  induction P using MvPolynomial.induction_on with
  | C c => simp [actionAngleSubst_def]
  | add p q hp hq => simp only [actionAngleSubst_def, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
      simp only [actionAngleSubst_def, map_mul] at hp ⊢
      rw [hp]; congr 1
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cases_zero, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          realToBirkhoffCoord_inl, realToBirkhoffCoord_inr, saddleAction_def,
          Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
          Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_add]
        field_simp [hsqrt_ne]; rw [hsqrt]; ring
      · intro k
        simp only [Fin.cases_succ, map_mul, MvPolynomial.aeval_X,
          MvPolynomial.eval_X, MvPolynomial.eval_C, realToBirkhoffCoord_inl,
          realToBirkhoffCoord_inr, bathAction_def, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow]
        field_simp [hsqrt_ne]
        rw [show Complex.I * ((z.1.ofLp k.succ : ℂ) - Complex.I * (z.2.ofLp k.succ : ℂ)) *
              ((z.2.ofLp k.succ : ℂ) - Complex.I * (z.1.ofLp k.succ : ℂ)) * 2 =
            2 * ((-Complex.I ^ 2) * ((z.1.ofLp k.succ : ℂ) ^ 2 + (z.2.ofLp k.succ : ℂ) ^ 2) +
              Complex.I * (1 + Complex.I ^ 2) *
                ((z.1.ofLp k.succ : ℂ) * (z.2.ofLp k.succ : ℂ))) by ring,
          Complex.I_sq, hsqrt]
        ring

end BirkhoffDictionary

/-! ### Active non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active non-vacuity witness on `SaddleCenterPhase 1` with `quadNormalForm 0 1 ![Real.sqrt 2]`:
the NHIM energy sphere at $E = 1 > 0$ is inhabited and the stable and unstable manifolds are
distinct and intersect in the NHIM. -/
theorem exists_active_nhim_energy_witness :
    (nhimSubmanifold 1 ∩
      {z | normalFormHamiltonian (quadNormalForm 0 1 ![Real.sqrt 2]) z = 1}).Nonempty ∧
    localStableManifold 1 ≠ localUnstableManifold 1 ∧
    localStableManifold 1 ∩ localUnstableManifold 1 = nhimSubmanifold 1 := by
  let w₀ : EuclideanSpace ℝ (Fin (2 * 1)) := WithLp.toLp 2 ![1, 0]
  have hw₀ : w₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖w₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w₀]
    nlinarith [norm_nonneg w₀]
  let e := nhimEnergySphereHomeomorph (f := 1) (E₀ := 0) (E := 1) 1 (ω := ![Real.sqrt 2])
    zero_lt_one (fun k ↦ by fin_cases k; exact Real.sqrt_pos.mpr zero_lt_two)
  refine ⟨⟨(e.symm ⟨w₀, hw₀⟩).1, (e.symm ⟨w₀, hw₀⟩).2⟩, ?_,
    localStableManifold_inter_localUnstableManifold 1⟩
  intro heq
  let z : SaddleCenterPhase 1 := (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0])
  have hz_s : z ∈ localStableManifold 1 := by simp [z]
  have hz_u : z ∈ localUnstableManifold 1 := heq ▸ hz_s
  have hcontra : (-1 : ℝ) = 1 := by simpa [z] using hz_u
  norm_num at hcontra

end Witnesses

end Dynamics
