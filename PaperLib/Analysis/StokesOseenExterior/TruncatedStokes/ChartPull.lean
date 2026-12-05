/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.InteriorStokes
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BentStokes

/-!
# Boundary-Chart Pullback Operators, Algebraic Identities, and $L^q$ Transfer

This module defines the boundary-chart pullback operators (`chartPullVec`, `chartPullCov`,
`chartPullGrad`, `chartPullHess`) across a $C^{1,1}$ boundary-flattening chart `chartF z Q ψ`,
establishes the exact pointwise bent-Stokes algebraic identities and inverses, proves weak
gradient/Hessian pullback onto $\mathbb{R}^3_+$, and establishes $L^q$ pullback and pushforward
bounds on open domains and $\mathbb{R}^3_+$, proved under standard Lean axioms.

## Main declarations

In `namespace PaperLib.Analysis.StokesOseenExterior.TruncatedStokes`:

* `chartPullVec`, `chartPullCov`, `chartPullGrad`, `chartPullHess`: boundary-chart pullback
  operators for vector fields, covectors, gradients, and Hessians.
* `chartPullCov_add_bentStokesPres`, `divOfGrad_chartPullGrad_sub_bentStokesDiv`,
  `laplacianOfHess_chartPullHess_add_bentStokesLap`: pointwise bent-Stokes identities.
* `memLp_toLp`, `lpNorm_toLp_le`, `lpNorm_sum_apply_le`: general `PiLp 2` and finite-sum $L^p$
  assembly and triangle-inequality bounds.
* `pullVec_memLp_and_norm`, `pullCov_memLp_and_norm`, `pullGrad_memLp`, `pullHess_memLp`,
  `pushVec_memLp`, `pushCov_memLp`, `pushGrad_memLp`, `pushHess_memLp`, `pushVec_lpNorm_le`,
  `pushCov_lpNorm_le`, `pushGrad_lpNorm_le`, `pushHess_lpNorm_le`: $L^q$ pullback and pushforward
  regularity and norm bounds across `chartF z Q ψ`.
* `hasWeakGradScalar_chartPull`, `hasWeakSpatialGradVec_chartPull`,
  `hasWeakSpatialHessVec_chartPull`: weak derivative compatibility across `chartF z Q ψ`.

## References

* Y. Shibata and S. Shimizu, *On the $L_p$-$L_q$ maximal regularity of the Neumann problem for the
  Stokes equations in a bounded domain*, J. Reine Angew. Math. **615** (2008), 157–209.
* R. Farwig and H. Sohr, *Generalized resolvent estimates for the Stokes system in bounded and
  unbounded domains*, J. Math. Soc. Japan **46** (1994), 607–643.
-/

public section

open scoped ENNReal NNReal Topology ContDiff
open MeasureTheory Metric Set Filter

namespace PaperLib.Analysis.StokesOseenExterior.TruncatedStokes

open TauCeti.PDE
open PaperLib.Analysis.PDE

/-! ### Section 1: Boundary-Chart Pullback Operators -/

section PullbackDefs

private noncomputable abbrev e3C (k : Fin 3) : Euclid3 := EuclideanSpace.single k (1 : ℝ)

private noncomputable abbrev e2C (α : Fin 2) : Euc2 := EuclideanSpace.single α (1 : ℝ)

private abbrev pQC (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private noncomputable abbrev μHsC : Measure Euclid3 := volume.restrict halfSpace3

private noncomputable def slopeAt (ψ : Euc2 → ℝ) (k : Fin 3) (u : Euclid3) : ℝ :=
  match k with
  | 0 => bentSlope ψ 0 u
  | 1 => bentSlope ψ 1 u
  | 2 => 0

private noncomputable def dSlopeAt (ψ : Euc2 → ℝ) (k l : Fin 3) (u : Euclid3) : ℝ :=
  match k with
  | 0 => lineDeriv ℝ (bentSlope ψ 0) u (e3C l)
  | 1 => lineDeriv ℝ (bentSlope ψ 1) u (e3C l)
  | 2 => 0

private noncomputable def jacF (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (r k : Fin 3) (u : Euclid3) : ℝ :=
  Q (e3C k) r + slopeAt ψ k u * Q (e3C 2) r

private noncomputable def jacInv (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (k s : Fin 3) (u : Euclid3) : ℝ :=
  match k with
  | 0 => Q (e3C 0) s
  | 1 => Q (e3C 1) s
  | 2 => Q (e3C 2) s - Q (e3C 0) s * bentSlope ψ 0 u - Q (e3C 1) s * bentSlope ψ 1 u

/-- Rotated vector pullback $u \mapsto Q^T w(\Phi(u))$ under `chartF z Q ψ`. -/
@[expose] noncomputable def chartPullVec (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (w : Euclid3 → Vec3C) (u : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun m : Fin 3 ↦
    ∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) * w (chartF z Q ψ u) j

/-- Covariant vector pullback $u \mapsto (D\Phi(u))^T v(\Phi(u))$ under `chartF z Q ψ`. -/
@[expose] noncomputable def chartPullCov (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (v : Euclid3 → Vec3C) (u : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    ∑ r : Fin 3, ((Q (EuclideanSpace.single k (1 : ℝ)) r +
      (match k with
        | 0 => bentSlope ψ 0 u
        | 1 => bentSlope ψ 1 u
        | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℝ) : ℂ) * v (chartF z Q ψ u) r

/-- Pulled-back velocity gradient $u \mapsto Q^T Dw(\Phi(u)) D\Phi(u)$ under `chartF z Q ψ`. -/
@[expose] noncomputable def chartPullGrad (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (Dw : Euclid3 → Mat3C) (u : Euclid3) : Mat3C :=
  WithLp.toLp 2 fun mk : Fin 3 × Fin 3 ↦
    ∑ j : Fin 3, ∑ r : Fin 3,
      (Q (EuclideanSpace.single mk.1 (1 : ℝ)) j : ℂ) *
      ((Q (EuclideanSpace.single mk.2 (1 : ℝ)) r +
        (match mk.2 with
          | 0 => bentSlope ψ 0 u
          | 1 => bentSlope ψ 1 u
          | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℝ) : ℂ) *
      Dw (chartF z Q ψ u) (j, r)

/-- Pulled-back velocity Hessian under `chartF z Q ψ`, matching the weak Hessian of
`chartPullVec z Q ψ w` on $\mathbb{R}^3_+$. -/
@[expose] noncomputable def chartPullHess (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (Dw : Euclid3 → Mat3C) (D2w : Euclid3 → Hess3C) (u : Euclid3) : Hess3C :=
  WithLp.toLp 2 fun mkl : Fin 3 × Fin 3 × Fin 3 ↦
    (∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      (Q (EuclideanSpace.single mkl.1 (1 : ℝ)) j : ℂ) *
      ((Q (EuclideanSpace.single mkl.2.1 (1 : ℝ)) r +
        (match mkl.2.1 with
          | 0 => bentSlope ψ 0 u
          | 1 => bentSlope ψ 1 u
          | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℝ) : ℂ) *
      ((Q (EuclideanSpace.single mkl.2.2 (1 : ℝ)) s +
        (match mkl.2.2 with
          | 0 => bentSlope ψ 0 u
          | 1 => bentSlope ψ 1 u
          | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) s : ℝ) : ℂ) *
      D2w (chartF z Q ψ u) (j, r, s)) +
    (((match mkl.2.1 with
        | 0 => lineDeriv ℝ (bentSlope ψ 0) u (EuclideanSpace.single mkl.2.2 (1 : ℝ))
        | 1 => lineDeriv ℝ (bentSlope ψ 1) u (EuclideanSpace.single mkl.2.2 (1 : ℝ))
        | 2 => 0 : ℝ) : ℂ) *
      ∑ j : Fin 3, ∑ r : Fin 3,
        (Q (EuclideanSpace.single mkl.1 (1 : ℝ)) j : ℂ) *
        (Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℂ) * Dw (chartF z Q ψ u) (j, r))

@[simp] lemma chartPullVec_apply (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (w : Euclid3 → Vec3C) (u : Euclid3) (m : Fin 3) :
    chartPullVec z Q ψ w u m =
      ∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) * w (chartF z Q ψ u) j := by rfl

@[simp] lemma chartPullCov_apply (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (v : Euclid3 → Vec3C) (u : Euclid3) (k : Fin 3) :
    chartPullCov z Q ψ v u k =
      ∑ r : Fin 3, ((Q (EuclideanSpace.single k (1 : ℝ)) r +
        (match k with
          | 0 => bentSlope ψ 0 u
          | 1 => bentSlope ψ 1 u
          | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℝ) : ℂ) *
        v (chartF z Q ψ u) r := by rfl

@[simp] lemma chartPullGrad_apply (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (Dw : Euclid3 → Mat3C) (u : Euclid3) (mk : Fin 3 × Fin 3) :
    chartPullGrad z Q ψ Dw u mk =
      ∑ j : Fin 3, ∑ r : Fin 3,
        (Q (EuclideanSpace.single mk.1 (1 : ℝ)) j : ℂ) *
        ((Q (EuclideanSpace.single mk.2 (1 : ℝ)) r +
          (match mk.2 with
            | 0 => bentSlope ψ 0 u
            | 1 => bentSlope ψ 1 u
            | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℝ) : ℂ) *
        Dw (chartF z Q ψ u) (j, r) := by rfl

@[simp] lemma chartPullHess_apply (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (Dw : Euclid3 → Mat3C) (D2w : Euclid3 → Hess3C) (u : Euclid3)
    (mkl : Fin 3 × Fin 3 × Fin 3) :
    chartPullHess z Q ψ Dw D2w u mkl =
      (∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (Q (EuclideanSpace.single mkl.1 (1 : ℝ)) j : ℂ) *
        ((Q (EuclideanSpace.single mkl.2.1 (1 : ℝ)) r +
          (match mkl.2.1 with
            | 0 => bentSlope ψ 0 u
            | 1 => bentSlope ψ 1 u
            | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℝ) : ℂ) *
        ((Q (EuclideanSpace.single mkl.2.2 (1 : ℝ)) s +
          (match mkl.2.2 with
            | 0 => bentSlope ψ 0 u
            | 1 => bentSlope ψ 1 u
            | 2 => 0) * Q (EuclideanSpace.single 2 (1 : ℝ)) s : ℝ) : ℂ) *
        D2w (chartF z Q ψ u) (j, r, s)) +
      (((match mkl.2.1 with
          | 0 => lineDeriv ℝ (bentSlope ψ 0) u (EuclideanSpace.single mkl.2.2 (1 : ℝ))
          | 1 => lineDeriv ℝ (bentSlope ψ 1) u (EuclideanSpace.single mkl.2.2 (1 : ℝ))
          | 2 => 0 : ℝ) : ℂ) *
        ∑ j : Fin 3, ∑ r : Fin 3,
          (Q (EuclideanSpace.single mkl.1 (1 : ℝ)) j : ℂ) *
          (Q (EuclideanSpace.single 2 (1 : ℝ)) r : ℂ) * Dw (chartF z Q ψ u) (j, r)) := by rfl

end PullbackDefs

/-! ### Section 2: Orthogonality, Pointwise Bent-Stokes Identities, and Exact Inverses -/

section Algebra

private lemma q_row_orth (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (r s : Fin 3) :
    ∑ m : Fin 3, Q (e3C m) r * Q (e3C m) s = if r = s then 1 else 0 := by
  have hq (m k : Fin 3) : Q (e3C m) k = (Q.symm (e3C k)) m := by
    have h1 := Q.inner_map_eq_flip (e3C m) (e3C k)
    have hL : inner ℝ (Q (e3C m)) (e3C k) = Q (e3C m) k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single k]
      · simp [e3C]
      · intro i _ hi; simp [e3C, hi]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hR : inner ℝ (e3C m) (Q.symm (e3C k)) = (Q.symm (e3C k)) m := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single m]
      · simp [e3C]
      · intro i _ hi; simp [e3C, hi]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    linarith
  simp_rw [hq]
  have hinner := Q.symm.inner_map_map (e3C r) (e3C s)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct] at hinner
  have hR : ∑ m : Fin 3, star (e3C s m) * e3C r m = if r = s then 1 else 0 := by
    rw [Finset.sum_eq_single r]
    · by_cases hrs : r = s <;> simp [e3C, hrs]
    · intro i _ hi; simp [e3C, hi]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  simpa [mul_comm] using hinner.trans hR

/-- Matrix entries of a linear isometry $Q$ on $\mathbb{R}^3$ have absolute value at most $1$. -/
lemma abs_q_entry_le_one (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (m r : Fin 3) :
    |Q (EuclideanSpace.single m (1 : ℝ)) r| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  calc ‖Q (e3C m) r‖ ≤ ‖Q (e3C m)‖ := PiLp.norm_apply_le (Q (e3C m)) r
    _ = ‖e3C m‖ := Q.norm_map _
    _ = 1 := by simp [e3C]

private lemma bentSlope_lineDeriv_two_cs (ψ : Euc2 → ℝ) (α : Fin 2) (u : Euclid3) :
    lineDeriv ℝ (bentSlope ψ α) u (e3C 2) = 0 := by
  have hconst : (fun t : ℝ ↦ bentSlope ψ α (u + t • e3C 2)) = fun _ ↦ bentSlope ψ α u := by
    ext t
    change fderiv ℝ ψ (tangentialCoord (u + t • e3C 2)) (e2C α) =
      fderiv ℝ ψ (tangentialCoord u) (e2C α)
    rw [tangentialCoord_add_smul_e3_two]
  change deriv (fun t : ℝ ↦ bentSlope ψ α (u + t • e3C 2)) 0 = 0
  rw [hconst, deriv_const]

private lemma fderiv_chartF_entry (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (u : Euclid3) (r k : Fin 3) :
    ((fderiv ℝ (chartF z Q ψ) u) (e3C k)) r = jacF Q ψ r k u := by
  rw [fderiv_chartF_e3 z Q hψ_cd u k, map_add, map_smul]
  fin_cases k <;> simp [jacF, slopeAt, e3C]

private lemma jacF_mul_jacInv_sum (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (r s : Fin 3) (u : Euclid3) :
    ∑ k : Fin 3, jacF Q ψ r k u * jacInv Q ψ k s u = if r = s then 1 else 0 := by
  have h1 : ∑ k : Fin 3, jacF Q ψ r k u * jacInv Q ψ k s u =
      ∑ m : Fin 3, Q (e3C m) r * Q (e3C m) s := by
    simp only [Fin.sum_univ_three, jacF, jacInv, slopeAt]
    ring
  rw [h1, q_row_orth]

/-- Pointwise bent-Stokes pressure identity: covariant pullback plus `bentStokesPres` equals the
rotated vector pullback. -/
lemma chartPullCov_add_bentStokesPres (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (Dp : Euclid3 → Vec3C) (u : Euclid3) :
    chartPullCov z Q ψ Dp u + bentStokesPres ψ (chartPullCov z Q ψ Dp) u =
      chartPullVec z Q ψ Dp u := by
  ext m
  fin_cases m <;>
    simp only [PiLp.add_apply, chartPullCov_apply, bentStokesPres_apply, chartPullVec_apply,
      Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul, zero_mul, add_zero] <;> ring

/-- Pointwise bent-Stokes divergence identity: divergence minus `bentStokesDiv` of the pulled-back
gradient equals the original divergence composed with `chartF z Q ψ`. -/
lemma divOfGrad_chartPullGrad_sub_bentStokesDiv (z : Euclid3)
    (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ) (Dw : Euclid3 → Mat3C) (u : Euclid3) :
    divOfGrad (chartPullGrad z Q ψ Dw u) - bentStokesDiv ψ (chartPullGrad z Q ψ Dw) u =
      divOfGrad (Dw (chartF z Q ψ u)) := by
  have hexp : divOfGrad (chartPullGrad z Q ψ Dw u) - bentStokesDiv ψ (chartPullGrad z Q ψ Dw) u =
      ∑ j : Fin 3, ∑ r : Fin 3,
        (((∑ m : Fin 3, Q (e3C m) j * Q (e3C m) r : ℝ) : ℂ) * Dw (chartF z Q ψ u) (j, r)) := by
    simp only [divOfGrad_def, bentStokesDiv_apply, chartPullGrad_apply, Fin.sum_univ_three,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  rw [hexp, divOfGrad_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [q_row_orth]
  · intro r _ hrj; simp [q_row_orth, Ne.symm hrj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Pointwise bent-Stokes Laplacian identity: `laplacianOfHess` plus `bentStokesLap` of the
pulled-back Hessian equals the rotated vector pullback of `laplacianOfHess`. -/
lemma laplacianOfHess_chartPullHess_add_bentStokesLap (z : Euclid3)
    (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ) (Dw : Euclid3 → Mat3C)
    (D2w : Euclid3 → Hess3C) (u : Euclid3) :
    laplacianOfHess (chartPullHess z Q ψ Dw D2w u) +
      bentStokesLap ψ (chartPullGrad z Q ψ Dw) (chartPullHess z Q ψ Dw D2w) u =
      chartPullVec z Q ψ (fun x ↦ laplacianOfHess (D2w x)) u := by
  ext m
  have h00 : bentCoeff ψ 0 0 u = 0 := rfl
  have h01 : bentCoeff ψ 0 1 u = 0 := rfl
  have h02 : bentCoeff ψ 0 2 u = -bentSlope ψ 0 u := rfl
  have h10 : bentCoeff ψ 1 0 u = 0 := rfl
  have h11 : bentCoeff ψ 1 1 u = 0 := rfl
  have h12 : bentCoeff ψ 1 2 u = -bentSlope ψ 1 u := rfl
  have h20 : bentCoeff ψ 2 0 u = -bentSlope ψ 0 u := rfl
  have h21 : bentCoeff ψ 2 1 u = -bentSlope ψ 1 u := rfl
  have h22 : bentCoeff ψ 2 2 u = (bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2 := rfl
  have hld02 : lineDeriv ℝ (bentSlope ψ 0) u (e3C 2) = 0 := bentSlope_lineDeriv_two_cs ψ 0 u
  have hld12 : lineDeriv ℝ (bentSlope ψ 1) u (e3C 2) = 0 := bentSlope_lineDeriv_two_cs ψ 1 u
  set S : ℂ := ∑ j : Fin 3, ∑ r : Fin 3,
    (Q (e3C m) j : ℂ) * (Q (e3C 2) r : ℂ) * Dw (chartF z Q ψ u) (j, r)
  have hDv2 : chartPullGrad z Q ψ Dw u (m, 2) = S := by simp [S, e3C]
  let A (k l : Fin 3) : ℂ :=
    ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      (Q (e3C m) j : ℂ) * (jacF Q ψ r k u : ℂ) * (jacF Q ψ s l u : ℂ) *
        D2w (chartF z Q ψ u) (j, r, s)
  have hH (k l : Fin 3) : chartPullHess z Q ψ Dw D2w u (m, k, l) =
      A k l + (dSlopeAt ψ k l u : ℂ) * S := rfl
  have hLHS : (laplacianOfHess (chartPullHess z Q ψ Dw D2w u) +
      bentStokesLap ψ (chartPullGrad z Q ψ Dw) (chartPullHess z Q ψ Dw D2w) u) m =
      A 0 0 + A 1 1 + ((1 + (bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2 : ℝ) : ℂ) * A 2 2 -
        (bentSlope ψ 0 u : ℂ) * (A 0 2 + A 2 0) -
        (bentSlope ψ 1 u : ℂ) * (A 1 2 + A 2 1) := by
    simp only [PiLp.add_apply, laplacianOfHess_apply, bentStokesLap_apply, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, hDv2, hH]
    simp only [dSlopeAt, hld02, hld12, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one]
    ring
  rw [hLHS]
  have hA_comb : A 0 0 + A 1 1 +
      ((1 + (bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2 : ℝ) : ℂ) * A 2 2 -
      (bentSlope ψ 0 u : ℂ) * (A 0 2 + A 2 0) -
      (bentSlope ψ 1 u : ℂ) * (A 1 2 + A 2 1) =
      ∑ j : Fin 3, (Q (e3C m) j : ℂ) *
        ∑ r : Fin 3, ∑ s : Fin 3,
          (((∑ p : Fin 3, Q (e3C p) r * Q (e3C p) s : ℝ) : ℂ) *
            D2w (chartF z Q ψ u) (j, r, s)) := by
    have hcoeff (r s : Fin 3) :
        (jacF Q ψ r 0 u : ℂ) * (jacF Q ψ s 0 u : ℂ) +
        (jacF Q ψ r 1 u : ℂ) * (jacF Q ψ s 1 u : ℂ) +
        ((1 + (bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2 : ℝ) : ℂ) *
          ((jacF Q ψ r 2 u : ℂ) * (jacF Q ψ s 2 u : ℂ)) -
        (bentSlope ψ 0 u : ℂ) * ((jacF Q ψ r 0 u : ℂ) * (jacF Q ψ s 2 u : ℂ) +
          (jacF Q ψ r 2 u : ℂ) * (jacF Q ψ s 0 u : ℂ)) -
        (bentSlope ψ 1 u : ℂ) * ((jacF Q ψ r 1 u : ℂ) * (jacF Q ψ s 2 u : ℂ) +
          (jacF Q ψ r 2 u : ℂ) * (jacF Q ψ s 1 u : ℂ)) =
        ((∑ p : Fin 3, Q (e3C p) r * Q (e3C p) s : ℝ) : ℂ) := by
      simp only [jacF, slopeAt, Fin.sum_univ_three]
      push_cast; ring
    have hexp_A (k l : Fin 3) : A k l =
        ∑ j : Fin 3, (Q (e3C m) j : ℂ) *
          ∑ r : Fin 3, ∑ s : Fin 3,
            ((jacF Q ψ r k u : ℂ) * (jacF Q ψ s l u : ℂ)) * D2w (chartF z Q ψ u) (j, r, s) := by
      simp only [A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hexp_A, ← hcoeff]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hA_comb, chartPullVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [laplacianOfHess_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp [q_row_orth]
  · intro s _ hsr; simp [q_row_orth, Ne.symm hsr]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private lemma chartPush_vec_eq (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (w : Euclid3 → Vec3C) (u : Euclid3) (j : Fin 3) :
    w (chartF z Q ψ u) j =
      ∑ m : Fin 3, (Q (e3C m) j : ℂ) * chartPullVec z Q ψ w u m := by
  have h1 : ∑ m : Fin 3, (Q (e3C m) j : ℂ) * chartPullVec z Q ψ w u m =
      ∑ i : Fin 3, (((∑ m : Fin 3, Q (e3C m) j * Q (e3C m) i : ℝ) : ℂ) *
        w (chartF z Q ψ u) i) := by
    simp only [chartPullVec_apply, Fin.sum_univ_three]; push_cast; ring
  rw [h1, Finset.sum_eq_single j]
  · simp [q_row_orth]
  · intro i _ hij; simp [q_row_orth, Ne.symm hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma chartPush_cov_eq (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (v : Euclid3 → Vec3C) (u : Euclid3) (s : Fin 3) :
    v (chartF z Q ψ u) s =
      ∑ k : Fin 3, (jacInv Q ψ k s u : ℂ) * chartPullCov z Q ψ v u k := by
  have h1 : ∑ k : Fin 3, (jacInv Q ψ k s u : ℂ) * chartPullCov z Q ψ v u k =
      ∑ r : Fin 3, (((∑ k : Fin 3, jacF Q ψ r k u * jacInv Q ψ k s u : ℝ) : ℂ) *
        v (chartF z Q ψ u) r) := by
    simp only [chartPullCov_apply, Fin.sum_univ_three, jacF, jacInv, slopeAt]
    push_cast; ring
  rw [h1, Finset.sum_eq_single s]
  · simp [jacF_mul_jacInv_sum]
  · intro r _ hrs; simp [jacF_mul_jacInv_sum, hrs]
  · intro hs; exact (hs (Finset.mem_univ s)).elim

private lemma chartPush_grad_eq (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (Dw : Euclid3 → Mat3C) (u : Euclid3) (j s : Fin 3) :
    Dw (chartF z Q ψ u) (j, s) =
      ∑ m : Fin 3, ∑ k : Fin 3,
        (Q (e3C m) j : ℂ) * (jacInv Q ψ k s u : ℂ) * chartPullGrad z Q ψ Dw u (m, k) := by
  have h1 : ∑ m : Fin 3, ∑ k : Fin 3,
      (Q (e3C m) j : ℂ) * (jacInv Q ψ k s u : ℂ) * chartPullGrad z Q ψ Dw u (m, k) =
      ∑ i : Fin 3, ∑ r : Fin 3,
        (((∑ m : Fin 3, Q (e3C m) j * Q (e3C m) i : ℝ) : ℂ) *
          ((∑ k : Fin 3, jacF Q ψ r k u * jacInv Q ψ k s u : ℝ) : ℂ) *
          Dw (chartF z Q ψ u) (i, r)) := by
    have hCG (m k : Fin 3) : chartPullGrad z Q ψ Dw u (m, k) =
        ∑ i : Fin 3, ∑ r : Fin 3, (Q (e3C m) i : ℂ) * (jacF Q ψ r k u : ℂ) *
          Dw (chartF z Q ψ u) (i, r) := rfl
    simp_rw [hCG, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs =>
      arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Fin.sum_univ_three]; push_cast; ring
  rw [h1, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single s]
    · simp [q_row_orth, jacF_mul_jacInv_sum]
    · intro r _ hrs; simp [jacF_mul_jacInv_sum, hrs]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  · intro i _ hij; simp [q_row_orth, Ne.symm hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma sum_comm_tri {α : Type*} [AddCommMonoid α]
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → α) :
    ∑ t : Fin 3, ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, f t i a b =
      ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ t : Fin 3, f t i a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]

private lemma chartPush_hess_eq (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (ψ : Euc2 → ℝ)
    (Dw : Euclid3 → Mat3C) (D2w : Euclid3 → Hess3C) (u : Euclid3) (j r s : Fin 3) :
    D2w (chartF z Q ψ u) (j, r, s) =
      ∑ m : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (Q (e3C m) j : ℂ) * (jacInv Q ψ k r u : ℂ) * (jacInv Q ψ l s u : ℂ) *
          (chartPullHess z Q ψ Dw D2w u (m, k, l) -
            (dSlopeAt ψ k l u : ℂ) * chartPullGrad z Q ψ Dw u (m, 2)) := by
  have hsub (m k l : Fin 3) :
      chartPullHess z Q ψ Dw D2w u (m, k, l) -
        (dSlopeAt ψ k l u : ℂ) * chartPullGrad z Q ψ Dw u (m, 2) =
      ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (Q (e3C m) i : ℂ) * (jacF Q ψ a k u : ℂ) * (jacF Q ψ b l u : ℂ) *
          D2w (chartF z Q ψ u) (i, a, b) := by
    fin_cases k <;> fin_cases l <;>
      simp [chartPullHess_apply, chartPullGrad_apply, dSlopeAt, jacF, slopeAt, e3C]
  simp_rw [hsub]
  have hstep1 (m k : Fin 3) :
      ∑ l : Fin 3, (Q (e3C m) j : ℂ) * (jacInv Q ψ k r u : ℂ) * (jacInv Q ψ l s u : ℂ) *
        (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (Q (e3C m) i : ℂ) * (jacF Q ψ a k u : ℂ) * (jacF Q ψ b l u : ℂ) *
            D2w (chartF z Q ψ u) (i, a, b)) =
      ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (Q (e3C m) j : ℂ) * (Q (e3C m) i : ℂ) *
          ((jacF Q ψ a k u : ℂ) * (jacInv Q ψ k r u : ℂ)) *
          ((∑ l : Fin 3, jacF Q ψ b l u * jacInv Q ψ l s u : ℝ) : ℂ) *
          D2w (chartF z Q ψ u) (i, a, b) := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm_tri]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Fin.sum_univ_three]; push_cast; ring
  have hstep2 (m : Fin 3) :
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (Q (e3C m) j : ℂ) * (Q (e3C m) i : ℂ) *
          ((jacF Q ψ a k u : ℂ) * (jacInv Q ψ k r u : ℂ)) *
          ((∑ l : Fin 3, jacF Q ψ b l u * jacInv Q ψ l s u : ℝ) : ℂ) *
          D2w (chartF z Q ψ u) (i, a, b) =
      ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (Q (e3C m) j : ℂ) * (Q (e3C m) i : ℂ) *
          ((∑ k : Fin 3, jacF Q ψ a k u * jacInv Q ψ k r u : ℝ) : ℂ) *
          ((∑ l : Fin 3, jacF Q ψ b l u * jacInv Q ψ l s u : ℝ) : ℂ) *
          D2w (chartF z Q ψ u) (i, a, b) := by
    rw [sum_comm_tri]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Fin.sum_univ_three]; push_cast; ring
  have hre : ∑ m : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (Q (e3C m) j : ℂ) * (jacInv Q ψ k r u : ℂ) * (jacInv Q ψ l s u : ℂ) *
        (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (Q (e3C m) i : ℂ) * (jacF Q ψ a k u : ℂ) * (jacF Q ψ b l u : ℂ) *
            D2w (chartF z Q ψ u) (i, a, b)) =
      ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (((∑ m : Fin 3, Q (e3C m) j * Q (e3C m) i : ℝ) : ℂ) *
          ((∑ k : Fin 3, jacF Q ψ a k u * jacInv Q ψ k r u : ℝ) : ℂ) *
          ((∑ l : Fin 3, jacF Q ψ b l u * jacInv Q ψ l s u : ℝ) : ℂ) *
          D2w (chartF z Q ψ u) (i, a, b)) := by
    simp_rw [hstep1, hstep2]
    rw [sum_comm_tri]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Fin.sum_univ_three]; push_cast; ring
  rw [hre, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [q_row_orth, jacF_mul_jacInv_sum]
      · intro b _ hbs; simp [jacF_mul_jacInv_sum, hbs]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
    · intro a _ har; simp [jacF_mul_jacInv_sum, har]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · intro i _ hij; simp [q_row_orth, Ne.symm hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

end Algebra

/-! ### Section 3: $L^q$ Measure-Preserving Pullback and Pushforward Bounds -/

section LpHelpers

private lemma norm_toLp_single {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] (i : ι) (y : E) :
    ‖(WithLp.toLp 2 (Pi.single i y) : PiLp 2 fun _ : ι ↦ E)‖ = ‖y‖ := by
  rw [PiLp.norm_eq_of_L2]
  rw [Finset.sum_eq_single i]
  · simp [Real.sqrt_sq (norm_nonneg y)]
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma continuous_toLp_single {ι E : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup E] (i : ι) :
    Continuous fun y : E ↦ (WithLp.toLp 2 (Pi.single i y) : PiLp 2 fun _ : ι ↦ E) := by
  have := Fintype.ofFinite ι
  refine (isometry_iff_dist_eq.mpr fun y₁ y₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (WithLp.toLp 2 (Pi.single i y₁) : PiLp 2 fun _ : ι ↦ E) -
      WithLp.toLp 2 (Pi.single i y₂) = WithLp.toLp 2 (Pi.single i (y₁ - y₂)) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hsub, norm_toLp_single]

/-- Finite-tuple `MemLp` assembly into `PiLp 2`. -/
lemma memLp_toLp {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} {f : ι → α → E} (hf : ∀ i : ι, MemLp (f i) p μ) :
    MemLp (fun x ↦ (WithLp.toLp 2 fun i : ι ↦ f i x : PiLp 2 fun _ : ι ↦ E)) p μ := by
  classical
  have heq : (fun x ↦ (WithLp.toLp 2 fun i : ι ↦ f i x : PiLp 2 fun _ : ι ↦ E)) =
      fun x ↦ ∑ i : ι, (WithLp.toLp 2 (Pi.single i (f i x)) : PiLp 2 fun _ : ι ↦ E) := by
    ext x j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  exact (hf i).norm.mono'
    ((continuous_toLp_single i).comp_aestronglyMeasurable (hf i).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_toLp_single])

/-- Finite-tuple `lpNorm` bound for `PiLp 2` by the sum of coordinate `lpNorm`s. -/
lemma lpNorm_toLp_le {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure α} {f : ι → α → E} (hf : ∀ i : ι, MemLp (f i) p μ) :
    lpNorm (fun x ↦ (WithLp.toLp 2 fun i : ι ↦ f i x : PiLp 2 fun _ : ι ↦ E)) p μ ≤
      ∑ i : ι, lpNorm (f i) p μ := by
  classical
  have heq : (fun x ↦ (WithLp.toLp 2 fun i : ι ↦ f i x : PiLp 2 fun _ : ι ↦ E)) =
      ∑ i : ι, fun x ↦ (WithLp.toLp 2 (Pi.single i (f i x)) : PiLp 2 fun _ : ι ↦ E) := by
    ext x j
    simp [Finset.sum_apply, Pi.single_apply]
  have hterm (i : ι) :
      eLpNorm (fun x ↦ (WithLp.toLp 2 (Pi.single i (f i x)) : PiLp 2 fun _ : ι ↦ E)) p μ =
        eLpNorm (f i) p μ :=
    eLpNorm_congr_norm_ae
      ((continuous_toLp_single i).comp_aestronglyMeasurable (hf i).aestronglyMeasurable)
      (hf i).aestronglyMeasurable (Eventually.of_forall fun x ↦ norm_toLp_single i (f i x))
  have hle : eLpNorm (fun x ↦ (WithLp.toLp 2 fun i : ι ↦ f i x : PiLp 2 fun _ : ι ↦ E)) p μ ≤
      ∑ i : ι, eLpNorm (f i) p μ := by
    rw [heq]
    exact (eLpNorm_sum_le (s := Finset.univ) (p := p) hp).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ hterm i)
  have hfin : ∑ i : ι, eLpNorm (f i) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

/-- Triangle inequality for pointwise finite sums in `lpNorm`. -/
lemma lpNorm_sum_apply_le {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure α} {f : ι → α → E} (hf : ∀ i : ι, MemLp (f i) p μ) :
    lpNorm (fun x ↦ ∑ i : ι, f i x) p μ ≤ ∑ i : ι, lpNorm (f i) p μ := by
  have heq : (fun x ↦ ∑ i : ι, f i x) = ∑ i : ι, f i := by ext x; simp
  have hle : eLpNorm (fun x ↦ ∑ i : ι, f i x) p μ ≤ ∑ i : ι, eLpNorm (f i) p μ := by
    rw [heq]; exact eLpNorm_sum_le (s := Finset.univ) (p := p) hp
  have hfin : ∑ i : ι, eLpNorm (f i) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

private lemma chartF_memLp_pushforward {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {r : ℝ} {f : Euclid3 → ℂ}
    (hf : MemLp (fun u ↦ f (chartF z Q ψ u)) (pQC r) μHsC) (hf0 : ∀ x, x ∉ K → f x = 0) :
    MemLp f (pQC r) (volume.restrict D) ∧
      lpNorm f (pQC r) (volume.restrict D) =
        lpNorm (fun u ↦ f (chartF z Q ψ u)) (pQC r) μHsC := by
  have hFinv_mp := measurePreserving_chartFinv z Q hψ_cd
  have hind : MemLp (halfSpace3.indicator (fun u ↦ f (chartF z Q ψ u))) (pQC r) volume :=
    (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hf
  have hcomp : MemLp ((halfSpace3.indicator (fun u ↦ f (chartF z Q ψ u))) ∘ chartFinv z Q ψ)
      (pQC r) volume := hind.comp_measurePreserving hFinv_mp
  have hagree : (fun x ↦ halfSpace3.indicator (fun u ↦ f (chartF z Q ψ u)) (chartFinv z Q ψ x))
      =ᵐ[volume.restrict D] f :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hxD ↦ by
      by_cases hxK : x ∈ K
      · have hball : chartF z Q ψ (chartFinv z Q ψ x) ∈ ball z ρ := by
          rw [chartF_chartFinv]; exact hK_sub hxK
        have hhs : chartFinv z Q ψ x ∈ halfSpace3 := by
          have hm := (chartF_mem_iff_halfSpace3 hmatch hball).mp
          rw [chartF_chartFinv] at hm; exact hm hxD
        simp [hhs, chartF_chartFinv]
      · by_cases hhs : chartFinv z Q ψ x ∈ halfSpace3
        · simp [hhs, chartF_chartFinv, hf0 x hxK]
        · simp [hhs, hf0 x hxK])
  have hmD : MemLp f (pQC r) (volume.restrict D) :=
    (hcomp.mono_measure Measure.restrict_le_self).ae_eq hagree
  exact ⟨hmD, (chartF_memLp_pullback hD hψ_cd hmatch hK_sub hmD hf0).2.symm⟩

private lemma jacF_meas_bd (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {ψ : Euc2 → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (r k : Fin 3) :
    AEStronglyMeasurable (jacF Q ψ r k) μHsC ∧ ∀ u, |jacF Q ψ r k u| ≤ 1 + ε := by
  have hcont_slope (α : Fin 2) : Continuous (bentSlope ψ α) :=
    ((hψ_cd.continuous_fderiv one_ne_zero).comp
      ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap).continuous).clm_apply
      continuous_const
  have hsm : AEStronglyMeasurable (jacF Q ψ r k) μHsC := by
    fin_cases k
    · exact (continuous_const.add ((hcont_slope 0).mul continuous_const)).aestronglyMeasurable
    · exact (continuous_const.add ((hcont_slope 1).mul continuous_const)).aestronglyMeasurable
    · exact (continuous_const.add (continuous_const.mul continuous_const)).aestronglyMeasurable
  refine ⟨hsm, fun u ↦ ?_⟩
  have hq1 := abs_q_entry_le_one Q k r
  have hq2 := abs_q_entry_le_one Q 2 r
  have hs : |slopeAt ψ k u| ≤ ε := by
    fin_cases k
    · exact bentSlope_abs_le_bs hDψ_bd 0 u
    · exact bentSlope_abs_le_bs hDψ_bd 1 u
    · simpa [slopeAt] using hε
  calc |jacF Q ψ r k u| ≤ |Q (e3C k) r| + |slopeAt ψ k u * Q (e3C 2) r| := abs_add_le _ _
    _ = |Q (e3C k) r| + |slopeAt ψ k u| * |Q (e3C 2) r| := by rw [abs_mul]
    _ ≤ 1 + ε * 1 := add_le_add hq1 (mul_le_mul hs hq2 (abs_nonneg _) hε)
    _ = 1 + ε := by ring

private lemma jacInv_meas_bd (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {ψ : Euc2 → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (k s : Fin 3) :
    AEStronglyMeasurable (jacInv Q ψ k s) μHsC ∧ ∀ u, |jacInv Q ψ k s u| ≤ 1 + 2 * ε := by
  have hcont_slope (α : Fin 2) : Continuous (bentSlope ψ α) :=
    ((hψ_cd.continuous_fderiv one_ne_zero).comp
      ((WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap).continuous).clm_apply
      continuous_const
  have hsm : AEStronglyMeasurable (jacInv Q ψ k s) μHsC := by
    fin_cases k
    · exact continuous_const.aestronglyMeasurable
    · exact continuous_const.aestronglyMeasurable
    · exact ((continuous_const.sub (continuous_const.mul (hcont_slope 0))).sub
        (continuous_const.mul (hcont_slope 1))).aestronglyMeasurable
  refine ⟨hsm, fun u ↦ ?_⟩
  fin_cases k
  · exact (abs_q_entry_le_one Q 0 s).trans (by linarith)
  · exact (abs_q_entry_le_one Q 1 s).trans (by linarith)
  · change |Q (e3C 2) s - Q (e3C 0) s * bentSlope ψ 0 u - Q (e3C 1) s * bentSlope ψ 1 u| ≤
      1 + 2 * ε
    have h0 := abs_q_entry_le_one Q 0 s
    have h1 := abs_q_entry_le_one Q 1 s
    have h2 := abs_q_entry_le_one Q 2 s
    have ha0 := bentSlope_abs_le_bs hDψ_bd 0 u
    have ha1 := bentSlope_abs_le_bs hDψ_bd 1 u
    have ht1 : |Q (e3C 0) s * bentSlope ψ 0 u| ≤ ε := by
      rw [abs_mul]; exact (mul_le_mul h0 ha0 (abs_nonneg _) zero_le_one).trans_eq (one_mul ε)
    have ht2 : |Q (e3C 1) s * bentSlope ψ 1 u| ≤ ε := by
      rw [abs_mul]; exact (mul_le_mul h1 ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul ε)
    calc |Q (e3C 2) s - Q (e3C 0) s * bentSlope ψ 0 u - Q (e3C 1) s * bentSlope ψ 1 u|
        ≤ |Q (e3C 2) s - Q (e3C 0) s * bentSlope ψ 0 u| + |Q (e3C 1) s * bentSlope ψ 1 u| :=
          abs_sub _ _
      _ ≤ |Q (e3C 2) s| + |Q (e3C 0) s * bentSlope ψ 0 u| + |Q (e3C 1) s * bentSlope ψ 1 u| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ 1 + ε + ε := add_le_add (add_le_add h2 ht1) ht2
      _ = 1 + 2 * ε := by ring

private lemma dSlopeAt_mul_memLp {q M_lip : ℝ} (hM : 0 < M_lip) {ψ : Euc2 → ℝ}
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQC q) μHsC) (k l : Fin 3) :
    MemLp (fun u ↦ (dSlopeAt ψ k l u : ℂ) * f u) (pQC q) μHsC ∧
      lpNorm (fun u ↦ (dSlopeAt ψ k l u : ℂ) * f u) (pQC q) μHsC ≤
        M_lip * lpNorm f (pQC q) μHsC := by
  fin_cases k
  · exact memLp_lineDeriv_mul isOpen_halfSpace3 (bentSlope_lipschitz hM hDψ_lip 0) hf l
  · exact memLp_lineDeriv_mul isOpen_halfSpace3 (bentSlope_lipschitz hM hDψ_lip 1) hf l
  · refine ⟨by simp [dSlopeAt], ?_⟩
    simpa [dSlopeAt, lpNorm] using mul_nonneg hM.le ENNReal.toReal_nonneg

/-- Any point outside $B(0, \|\Phi^{-1}(z)\| + \rho + 1)$ maps under `chartF z Q ψ` outside any
subset $K \subseteq B(z, \rho / 2)$. -/
lemma chartF_support_in_ball (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ρ : ℝ} {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    {K : Set Euclid3} (hK_sub : K ⊆ ball z (ρ / 2)) {u : Euclid3}
    (hu : u ∉ ball 0 (‖chartFinv z Q ψ z‖ + ρ + 1)) :
    chartF z Q ψ u ∉ K := by
  intro hmem
  have hball : dist (chartF z Q ψ u) z < ρ / 2 := mem_ball.mp (hK_sub hmem)
  have hlip := (lipschitz_chartFinv z Q hψ_cd hDψ_bd).dist_le_mul (chartF z Q ψ u) z
  rw [chartFinv_chartF] at hlip
  have hdist : ‖u‖ - ‖chartFinv z Q ψ z‖ ≤ dist u (chartFinv z Q ψ z) := by
    rw [dist_eq_norm]; exact norm_sub_norm_le _ _
  have hlt : ‖u‖ < ‖chartFinv z Q ψ z‖ + ρ + 1 := by
    have h2 : (2 : ℝ) * dist (chartF z Q ψ u) z < ρ := by linarith
    have hlip' : dist u (chartFinv z Q ψ z) ≤ (2 : ℝ) * dist (chartF z Q ψ u) z := by
      simpa using hlip
    linarith
  exact hu (mem_ball_zero_iff.mpr hlt)

/-- All localized Stokes fields vanish pointwise outside `tsupport η`. -/
lemma loc_vanishes_outside_tsupport {η : Euclid3 → ℝ} {lam₀ : ℝ}
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C} {x : Euclid3} (hx : x ∉ tsupport η) :
    locVec η u x = 0 ∧ locGrad η u Du x = 0 ∧ locHess η u Du D2u x = 0 ∧
      locPres η pi x = 0 ∧ locPresGrad η pi Dpi x = 0 ∧ locDiv η u x = 0 ∧
      locDivGrad η u Du x = 0 ∧ locRhs η lam₀ F u Du pi x = 0 := by
  have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h1 (k : Fin 3) : fderiv ℝ η x (EuclideanSpace.single k (1 : ℝ)) = 0 := by
    rw [← partialDerivReal_apply]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset k η hm)
  have h2 (k l : Fin 3) : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (tsupport_multiIndexPartialDeriv_subset _ η hm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; simp [locVec_apply, h0]
  · ext jk; simp [locGrad_apply, h0, h1]
  · ext jkl; simp [locHess_apply, h0, h1, h2]
  · simp [locPres_apply, h0]
  · ext k; simp [locPresGrad_apply, h0, h1]
  · simp [locDiv_apply, h1]
  · ext k; simp [locDivGrad_apply, h1, h2]
  · ext j; simp [locRhs_apply, h0, h1, h2]

/-- $L^q$ membership and norm bound for `chartPullVec`. -/
lemma pullVec_memLp_and_norm {D : Set Euclid3} {q : ℝ} (hD : IsOpen D) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {w : Euclid3 → Vec3C}
    (hw : MemLp w (ENNReal.ofReal q) (volume.restrict D)) (hw0 : ∀ x, x ∉ K → w x = 0) :
    MemLp (chartPullVec z Q ψ w) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
      lpNorm (chartPullVec z Q ψ w) (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
        9 * lpNorm w (ENNReal.ofReal q) (volume.restrict D) := by
  have hpb (j : Fin 3) := chartF_memLp_pullback hD hψ_cd hmatch hK_sub
    (memLp_coord_bs hw j) (fun x hx ↦ by simp [hw0 x hx])
  have hcomp (m : Fin 3) : MemLp (fun u ↦ chartPullVec z Q ψ w u m) (pQC q) μHsC ∧
      lpNorm (fun u ↦ chartPullVec z Q ψ w u m) (pQC q) μHsC ≤
        3 * lpNorm w (pQC q) (volume.restrict D) := by
    have ht (j : Fin 3) := lpNorm_real_mul_le_bs zero_le_one
      (continuous_const (y := Q (e3C m) j)).aestronglyMeasurable
      (fun _ ↦ abs_q_entry_le_one Q m j) (hpb j).1
    refine ⟨memLp_finsetSum Finset.univ fun j _ ↦ (ht j).1, ?_⟩
    refine (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun j ↦ (ht j).1).trans ?_
    have hj (j : Fin 3) : lpNorm (fun u ↦ (Q (e3C m) j : ℂ) * w (chartF z Q ψ u) j)
        (pQC q) μHsC ≤ lpNorm w (pQC q) (volume.restrict D) := by
      calc _ ≤ 1 * lpNorm (fun u ↦ w (chartF z Q ψ u) j) (pQC q) μHsC := (ht j).2
        _ = lpNorm (fun x ↦ w x j) (pQC q) (volume.restrict D) := by rw [one_mul, (hpb j).2]
        _ ≤ lpNorm w (pQC q) (volume.restrict D) := lpNorm_coord_le_bs hw j
    exact (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
  refine ⟨memLp_toLp fun m ↦ (hcomp m).1, ?_⟩
  exact (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun m ↦ (hcomp m).1).trans <|
    (Finset.sum_le_sum fun m _ ↦ (hcomp m).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)

/-- $L^q$ membership and norm bound for `chartPullCov`. -/
lemma pullCov_memLp_and_norm {D : Set Euclid3} {q : ℝ} (hD : IsOpen D) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {v : Euclid3 → Vec3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict D)) (hv0 : ∀ x, x ∉ K → v x = 0) :
    MemLp (chartPullCov z Q ψ v) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
      lpNorm (chartPullCov z Q ψ v) (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
        18 * lpNorm v (ENNReal.ofReal q) (volume.restrict D) := by
  have hpb (r : Fin 3) := chartF_memLp_pullback hD hψ_cd hmatch hK_sub
    (memLp_coord_bs hv r) (fun x hx ↦ by simp [hv0 x hx])
  have hcomp (k : Fin 3) : MemLp (fun u ↦ chartPullCov z Q ψ v u k) (pQC q) μHsC ∧
      lpNorm (fun u ↦ chartPullCov z Q ψ v u k) (pQC q) μHsC ≤
        6 * lpNorm v (pQC q) (volume.restrict D) := by
    have ht (r : Fin 3) := lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 1)
      (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd r k).1
      (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd r k).2 (hpb r).1
    refine ⟨memLp_finsetSum Finset.univ fun r _ ↦ (ht r).1, ?_⟩
    refine (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun r ↦ (ht r).1).trans ?_
    have hr (r : Fin 3) : lpNorm (fun u ↦ (jacF Q ψ r k u : ℂ) * v (chartF z Q ψ u) r)
        (pQC q) μHsC ≤ 2 * lpNorm v (pQC q) (volume.restrict D) := by
      calc _ ≤ (1 + 1) * lpNorm (fun u ↦ v (chartF z Q ψ u) r) (pQC q) μHsC := (ht r).2
        _ = 2 * lpNorm (fun x ↦ v x r) (pQC q) (volume.restrict D) := by norm_num; rw [(hpb r).2]
        _ ≤ 2 * lpNorm v (pQC q) (volume.restrict D) :=
          mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hv r) (by norm_num)
    exact (Finset.sum_le_sum fun r _ ↦ hr r).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)
  refine ⟨memLp_toLp fun k ↦ (hcomp k).1, ?_⟩
  exact (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun k ↦ (hcomp k).1).trans <|
    (Finset.sum_le_sum fun k _ ↦ (hcomp k).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)

/-- $L^q$ membership for `chartPullGrad`. -/
lemma pullGrad_memLp {D : Set Euclid3} {q : ℝ} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dw : Euclid3 → Mat3C}
    (hDw : MemLp Dw (ENNReal.ofReal q) (volume.restrict D)) (hDw0 : ∀ x, x ∉ K → Dw x = 0) :
    MemLp (chartPullGrad z Q ψ Dw) (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  have hpb (j r : Fin 3) := (chartF_memLp_pullback hD hψ_cd hmatch hK_sub
    (memLp_coord_bs hDw (j, r)) (fun x hx ↦ by simp [hDw0 x hx])).1
  refine memLp_toLp fun mk ↦ memLp_finsetSum Finset.univ fun j _ ↦
    memLp_finsetSum Finset.univ fun r _ ↦ ?_
  have h1 := (lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 1)
    (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd r mk.2).1
    (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd r mk.2).2 (hpb j r)).1
  have h2 := (lpNorm_real_mul_le_bs zero_le_one
    (continuous_const (y := Q (e3C mk.1) j)).aestronglyMeasurable
    (fun _ ↦ abs_q_entry_le_one Q mk.1 j) h1).1
  refine h2.ae_eq (Eventually.of_forall fun u ↦ ?_)
  rcases mk with ⟨m, k⟩
  fin_cases k <;> simp only [jacF, slopeAt, e3C] <;> ring

/-- $L^q$ membership for `chartPullHess`. -/
lemma pullHess_memLp {D : Set Euclid3} {q M_lip : ℝ} (hD : IsOpen D) (hM : 0 < M_lip)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
    (hDw : MemLp Dw (ENNReal.ofReal q) (volume.restrict D))
    (hD2w : MemLp D2w (ENNReal.ofReal q) (volume.restrict D))
    (hDw0 : ∀ x, x ∉ K → Dw x = 0) (hD2w0 : ∀ x, x ∉ K → D2w x = 0) :
    MemLp (chartPullHess z Q ψ Dw D2w) (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  have hpb1 (j r : Fin 3) := (chartF_memLp_pullback hD hψ_cd hmatch hK_sub
    (memLp_coord_bs hDw (j, r)) (fun x hx ↦ by simp [hDw0 x hx])).1
  have hpb2 (j r s : Fin 3) := (chartF_memLp_pullback hD hψ_cd hmatch hK_sub
    (memLp_coord_bs hD2w (j, r, s)) (fun x hx ↦ by simp [hD2w0 x hx])).1
  refine memLp_toLp fun mkl ↦ ?_
  have hA : MemLp (fun u ↦ ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      (Q (e3C mkl.1) j : ℂ) * (jacF Q ψ r mkl.2.1 u : ℂ) * (jacF Q ψ s mkl.2.2 u : ℂ) *
        D2w (chartF z Q ψ u) (j, r, s)) (pQC q) μHsC :=
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun r _ ↦
      memLp_finsetSum Finset.univ fun s _ ↦ by
        have h1 := (lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 1)
          (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd s mkl.2.2).1
          (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd s mkl.2.2).2 (hpb2 j r s)).1
        have h2 := (lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 1)
          (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd r mkl.2.1).1
          (jacF_meas_bd Q zero_le_one hψ_cd hDψ_bd r mkl.2.1).2 h1).1
        have h3 := (lpNorm_real_mul_le_bs zero_le_one
          (continuous_const (y := Q (e3C mkl.1) j)).aestronglyMeasurable
          (fun _ ↦ abs_q_entry_le_one Q mkl.1 j) h2).1
        exact h3.ae_eq (Eventually.of_forall fun u ↦ by ring)
  have hS : MemLp (fun u ↦ ∑ j : Fin 3, ∑ r : Fin 3,
      (Q (e3C mkl.1) j : ℂ) * (Q (e3C 2) r : ℂ) * Dw (chartF z Q ψ u) (j, r)) (pQC q) μHsC :=
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun r _ ↦ by
      have h1 := (lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3C 2) r)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q 2 r) (hpb1 j r)).1
      have h2 := (lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3C mkl.1) j)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q mkl.1 j) h1).1
      exact h2.ae_eq (Eventually.of_forall fun u ↦ by ring)
  exact hA.add (dSlopeAt_mul_memLp hM hDψ_lip hS mkl.2.1 mkl.2.2).1

/-- Pushforward $L^r$ membership for a vector field from its `chartPullVec`. -/
lemma pushVec_memLp {D : Set Euclid3} {r : ℝ} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {w : Euclid3 → Vec3C}
    (hv : MemLp (chartPullVec z Q ψ w) (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hw0 : ∀ x, x ∉ K → w x = 0) :
    MemLp w (ENNReal.ofReal r) (volume.restrict D) :=
  memLp_toLp fun j ↦ by
    refine (chartF_memLp_pushforward hD hψ_cd hmatch hK_sub ?_
      fun x hx ↦ by simp [hw0 x hx]).1
    have heq : (fun y ↦ w (chartF z Q ψ y) j) =
        fun y ↦ ∑ m : Fin 3, (Q (e3C m) j : ℂ) * chartPullVec z Q ψ w y m :=
      funext fun y ↦ chartPush_vec_eq z Q ψ w y j
    rw [heq]
    exact memLp_finsetSum Finset.univ fun m _ ↦
      (lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3C m) j)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q m j) (memLp_coord_bs hv m)).1

/-- Pushforward $L^r$ membership for a covector field from its `chartPullCov`. -/
lemma pushCov_memLp {D : Set Euclid3} {r : ℝ} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dp : Euclid3 → Vec3C}
    (hP : MemLp (chartPullCov z Q ψ Dp) (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDp0 : ∀ x, x ∉ K → Dp x = 0) :
    MemLp Dp (ENNReal.ofReal r) (volume.restrict D) :=
  memLp_toLp fun s ↦ by
    refine (chartF_memLp_pushforward hD hψ_cd hmatch hK_sub ?_
      fun x hx ↦ by simp [hDp0 x hx]).1
    have heq : (fun y ↦ Dp (chartF z Q ψ y) s) =
        fun y ↦ ∑ k : Fin 3, (jacInv Q ψ k s y : ℂ) * chartPullCov z Q ψ Dp y k :=
      funext fun y ↦ chartPush_cov_eq z Q ψ Dp y s
    rw [heq]
    exact memLp_finsetSum Finset.univ fun k _ ↦
      (lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k s).1
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k s).2
        (memLp_coord_bs hP k)).1

/-- Pushforward $L^r$ membership for a gradient field from its `chartPullGrad`. -/
lemma pushGrad_memLp {D : Set Euclid3} {r : ℝ} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dw : Euclid3 → Mat3C}
    (hDv : MemLp (chartPullGrad z Q ψ Dw) (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDw0 : ∀ x, x ∉ K → Dw x = 0) :
    MemLp Dw (ENNReal.ofReal r) (volume.restrict D) :=
  memLp_toLp fun js ↦ by
    refine (chartF_memLp_pushforward hD hψ_cd hmatch hK_sub ?_
      fun x hx ↦ by simp [hDw0 x hx]).1
    have heq : (fun y ↦ Dw (chartF z Q ψ y) js) =
        fun y ↦ ∑ m : Fin 3, ∑ k : Fin 3, (Q (e3C m) js.1 : ℂ) *
          ((jacInv Q ψ k js.2 y : ℂ) * chartPullGrad z Q ψ Dw y (m, k)) :=
      funext fun y ↦ by
        rw [chartPush_grad_eq z Q ψ Dw y js.1 js.2]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    exact memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
      (lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3C m) js.1)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q m js.1)
        (lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
          (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k js.2).1
          (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k js.2).2
          (memLp_coord_bs hDv (m, k))).1).1

/-- Pushforward $L^r$ membership for a Hessian field from `chartPullGrad` and `chartPullHess`. -/
lemma pushHess_memLp {D : Set Euclid3} {r M_lip : ℝ} (hD : IsOpen D) (hM : 0 < M_lip)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
    (hDv : MemLp (chartPullGrad z Q ψ Dw) (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hD2v : MemLp (chartPullHess z Q ψ Dw D2w) (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hD2w0 : ∀ x, x ∉ K → D2w x = 0) :
    MemLp D2w (ENNReal.ofReal r) (volume.restrict D) :=
  memLp_toLp fun jrs ↦ by
    refine (chartF_memLp_pushforward hD hψ_cd hmatch hK_sub ?_
      fun x hx ↦ by simp [hD2w0 x hx]).1
    have heq : (fun y ↦ D2w (chartF z Q ψ y) jrs) =
        fun y ↦ ∑ m : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (Q (e3C m) jrs.1 : ℂ) * ((jacInv Q ψ k jrs.2.1 y : ℂ) *
            ((jacInv Q ψ l jrs.2.2 y : ℂ) *
              (chartPullHess z Q ψ Dw D2w y (m, k, l) -
                (dSlopeAt ψ k l y : ℂ) * chartPullGrad z Q ψ Dw y (m, 2)))) :=
      funext fun y ↦ by
        rw [chartPush_hess_eq z Q ψ Dw D2w y jrs.1 jrs.2.1 jrs.2.2]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]
    exact memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
      memLp_finsetSum Finset.univ fun l _ ↦
        (lpNorm_real_mul_le_bs zero_le_one
          (continuous_const (y := Q (e3C m) jrs.1)).aestronglyMeasurable
          (fun _ ↦ abs_q_entry_le_one Q m jrs.1)
          (lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
            (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k jrs.2.1).1
            (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k jrs.2.1).2
            (lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
              (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd l jrs.2.2).1
              (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd l jrs.2.2).2
              ((memLp_coord_bs hD2v (m, k, l)).sub
                (dSlopeAt_mul_memLp hM hDψ_lip (memLp_coord_bs hDv (m, 2)) k l).1)).1).1).1

/-- Pushforward $L^q(D)$ norm bound for a vector field from its `chartPullVec`. -/
lemma pushVec_lpNorm_le {D : Set Euclid3} {q : ℝ} (hD : IsOpen D) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {w : Euclid3 → Vec3C}
    (hw : MemLp w (ENNReal.ofReal q) (volume.restrict D))
    (hv : MemLp (chartPullVec z Q ψ w) (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hw0 : ∀ x, x ∉ K → w x = 0) :
    lpNorm w (ENNReal.ofReal q) (volume.restrict D) ≤
      9 * lpNorm (chartPullVec z Q ψ w) (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  have hw_j (j : Fin 3) : lpNorm (fun x ↦ w x j) (pQC q) (volume.restrict D) ≤
      3 * lpNorm (chartPullVec z Q ψ w) (pQC q) μHsC := by
    rw [← (chartF_memLp_pullback hD hψ_cd hmatch hK_sub (memLp_coord_bs hw j)
      fun x hx ↦ by simp [hw0 x hx]).2]
    have heq : (fun y ↦ w (chartF z Q ψ y) j) =
        fun y ↦ ∑ m : Fin 3, (Q (e3C m) j : ℂ) * chartPullVec z Q ψ w y m :=
      funext fun y ↦ chartPush_vec_eq z Q ψ w y j
    rw [heq]
    have ht (m : Fin 3) := lpNorm_real_mul_le_bs zero_le_one
      (continuous_const (y := Q (e3C m) j)).aestronglyMeasurable
      (fun _ ↦ abs_q_entry_le_one Q m j) (memLp_coord_bs hv m)
    have hm (m : Fin 3) : lpNorm (fun u ↦ (Q (e3C m) j : ℂ) * chartPullVec z Q ψ w u m)
        (pQC q) μHsC ≤ lpNorm (chartPullVec z Q ψ w) (pQC q) μHsC :=
      (ht m).2.trans (by rw [one_mul]; exact lpNorm_coord_le_bs hv m)
    exact (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
        fun m ↦ (ht m).1).trans <|
      (Finset.sum_le_sum fun m _ ↦ hm m).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
  exact (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun j ↦ memLp_coord_bs hw j).trans <|
    (Finset.sum_le_sum fun j _ ↦ hw_j j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)

/-- Pushforward $L^q(D)$ norm bound for a covector field from its `chartPullCov`. -/
lemma pushCov_lpNorm_le {D : Set Euclid3} {q : ℝ} (hD : IsOpen D) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dp : Euclid3 → Vec3C}
    (hDp : MemLp Dp (ENNReal.ofReal q) (volume.restrict D))
    (hP : MemLp (chartPullCov z Q ψ Dp) (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDp0 : ∀ x, x ∉ K → Dp x = 0) :
    lpNorm Dp (ENNReal.ofReal q) (volume.restrict D) ≤
      27 * lpNorm (chartPullCov z Q ψ Dp) (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  have hp_s (s : Fin 3) : lpNorm (fun x ↦ Dp x s) (pQC q) (volume.restrict D) ≤
      9 * lpNorm (chartPullCov z Q ψ Dp) (pQC q) μHsC := by
    rw [← (chartF_memLp_pullback hD hψ_cd hmatch hK_sub (memLp_coord_bs hDp s)
      fun x hx ↦ by simp [hDp0 x hx]).2]
    have heq : (fun y ↦ Dp (chartF z Q ψ y) s) =
        fun y ↦ ∑ k : Fin 3, (jacInv Q ψ k s y : ℂ) * chartPullCov z Q ψ Dp y k :=
      funext fun y ↦ chartPush_cov_eq z Q ψ Dp y s
    rw [heq]
    have ht (k : Fin 3) := lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
      (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k s).1
      (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd k s).2
      (memLp_coord_bs hP k)
    have hk (k : Fin 3) : lpNorm (fun u ↦ (jacInv Q ψ k s u : ℂ) * chartPullCov z Q ψ Dp u k)
        (pQC q) μHsC ≤ 3 * lpNorm (chartPullCov z Q ψ Dp) (pQC q) μHsC :=
      (ht k).2.trans (by
        rw [show (1 + 2 * 1 : ℝ) = 3 by norm_num]
        exact mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hP k) (by norm_num))
    exact (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
        fun k ↦ (ht k).1).trans <|
      (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)
  exact (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun s ↦ memLp_coord_bs hDp s).trans <|
    (Finset.sum_le_sum fun s _ ↦ hp_s s).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)

/-- Pushforward $L^q(D)$ norm bound for a gradient field from its `chartPullGrad`. -/
lemma pushGrad_lpNorm_le {D : Set Euclid3} {q : ℝ} (hD : IsOpen D) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dw : Euclid3 → Mat3C}
    (hDw : MemLp Dw (ENNReal.ofReal q) (volume.restrict D))
    (hDv : MemLp (chartPullGrad z Q ψ Dw) (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDw0 : ∀ x, x ∉ K → Dw x = 0) :
    lpNorm Dw (ENNReal.ofReal q) (volume.restrict D) ≤
      243 * lpNorm (chartPullGrad z Q ψ Dw) (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  set Dv := chartPullGrad z Q ψ Dw
  have hd_js (js : Fin 3 × Fin 3) : lpNorm (fun x ↦ Dw x js) (pQC q) (volume.restrict D) ≤
      27 * lpNorm Dv (pQC q) μHsC := by
    rw [← (chartF_memLp_pullback hD hψ_cd hmatch hK_sub (memLp_coord_bs hDw js)
      fun x hx ↦ by simp [hDw0 x hx]).2]
    have heq : (fun y ↦ Dw (chartF z Q ψ y) js) =
        fun y ↦ ∑ mk : Fin 3 × Fin 3,
          (Q (e3C mk.1) js.1 : ℂ) * ((jacInv Q ψ mk.2 js.2 y : ℂ) * Dv y mk) :=
      funext fun y ↦ by
        rw [chartPush_grad_eq z Q ψ Dw y js.1 js.2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    have ht (mk : Fin 3 × Fin 3) : MemLp (fun y ↦ (Q (e3C mk.1) js.1 : ℂ) *
        ((jacInv Q ψ mk.2 js.2 y : ℂ) * Dv y mk)) (pQC q) μHsC ∧
        lpNorm (fun y ↦ (Q (e3C mk.1) js.1 : ℂ) *
          ((jacInv Q ψ mk.2 js.2 y : ℂ) * Dv y mk)) (pQC q) μHsC ≤
          3 * lpNorm Dv (pQC q) μHsC := by
      have h1 := lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd mk.2 js.2).1
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd mk.2 js.2).2
        (memLp_coord_bs hDv mk)
      have h2 := lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3C mk.1) js.1)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q mk.1 js.1) h1.1
      refine ⟨h2.1, h2.2.trans ?_⟩
      rw [one_mul]
      exact h1.2.trans (by
        rw [show (1 + 2 * 1 : ℝ) = 3 by norm_num]
        exact mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hDv mk) (by norm_num))
    exact (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
        fun mk ↦ (ht mk).1).trans <|
      (Finset.sum_le_sum fun mk _ ↦ (ht mk).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]; norm_num; ring)
  exact (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun js ↦ memLp_coord_bs hDw js).trans <|
    (Finset.sum_le_sum fun js _ ↦ hd_js js).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]; norm_num; ring)

/-- Pushforward $L^q(D)$ norm bound for a Hessian field from its `chartPullGrad` and
`chartPullHess`. -/
lemma pushHess_lpNorm_le {D : Set Euclid3} {q M_lip : ℝ} (hD : IsOpen D) (hq : 1 < q)
    (hM : 0 < M_lip) {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_sub : K ⊆ ball z ρ) {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
    (hD2w : MemLp D2w (ENNReal.ofReal q) (volume.restrict D))
    (hDv : MemLp (chartPullGrad z Q ψ Dw) (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hD2v : MemLp (chartPullHess z Q ψ Dw D2w) (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hD2w0 : ∀ x, x ∉ K → D2w x = 0) :
    lpNorm D2w (ENNReal.ofReal q) (volume.restrict D) ≤
      6561 * (1 + M_lip) *
        (lpNorm (chartPullHess z Q ψ Dw D2w) (ENNReal.ofReal q) (volume.restrict halfSpace3) +
          lpNorm (chartPullGrad z Q ψ Dw) (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  set Dv := chartPullGrad z Q ψ Dw
  set D2v := chartPullHess z Q ψ Dw D2w
  have hd2_c (jrs : Fin 3 × Fin 3 × Fin 3) :
      lpNorm (fun x ↦ D2w x jrs) (pQC q) (volume.restrict D) ≤
      243 * (1 + M_lip) * (lpNorm D2v (pQC q) μHsC + lpNorm Dv (pQC q) μHsC) := by
    rw [← (chartF_memLp_pullback hD hψ_cd hmatch hK_sub (memLp_coord_bs hD2w jrs)
      fun x hx ↦ by simp [hD2w0 x hx]).2]
    have heq : (fun y ↦ D2w (chartF z Q ψ y) jrs) =
        fun y ↦ ∑ mkl : Fin 3 × Fin 3 × Fin 3,
          (Q (e3C mkl.1) jrs.1 : ℂ) * ((jacInv Q ψ mkl.2.1 jrs.2.1 y : ℂ) *
            ((jacInv Q ψ mkl.2.2 jrs.2.2 y : ℂ) *
              (D2v y mkl - (dSlopeAt ψ mkl.2.1 mkl.2.2 y : ℂ) * Dv y (mkl.1, 2)))) :=
      funext fun y ↦ by
        rw [chartPush_hess_eq z Q ψ Dw D2w y jrs.1 jrs.2.1 jrs.2.2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]
    have ht (mkl : Fin 3 × Fin 3 × Fin 3) :
        MemLp (fun y ↦ (Q (e3C mkl.1) jrs.1 : ℂ) * ((jacInv Q ψ mkl.2.1 jrs.2.1 y : ℂ) *
          ((jacInv Q ψ mkl.2.2 jrs.2.2 y : ℂ) *
            (D2v y mkl - (dSlopeAt ψ mkl.2.1 mkl.2.2 y : ℂ) * Dv y (mkl.1, 2))))) (pQC q) μHsC ∧
        lpNorm (fun y ↦ (Q (e3C mkl.1) jrs.1 : ℂ) * ((jacInv Q ψ mkl.2.1 jrs.2.1 y : ℂ) *
          ((jacInv Q ψ mkl.2.2 jrs.2.2 y : ℂ) *
            (D2v y mkl - (dSlopeAt ψ mkl.2.1 mkl.2.2 y : ℂ) * Dv y (mkl.1, 2))))) (pQC q) μHsC ≤
          9 * (1 + M_lip) * (lpNorm D2v (pQC q) μHsC + lpNorm Dv (pQC q) μHsC) := by
      let gsub : Euclid3 → ℂ := fun y ↦
        D2v y mkl - (dSlopeAt ψ mkl.2.1 mkl.2.2 y : ℂ) * Dv y (mkl.1, 2)
      have hd0 := dSlopeAt_mul_memLp hM hDψ_lip (memLp_coord_bs hDv (mkl.1, 2)) mkl.2.1 mkl.2.2
      have hsub_m : MemLp gsub (pQC q) μHsC := (memLp_coord_bs hD2v mkl).sub hd0.1
      have hsub_bd : lpNorm gsub (pQC q) μHsC ≤
          (1 + M_lip) * (lpNorm D2v (pQC q) μHsC + lpNorm Dv (pQC q) μHsC) := by
        have hs := lpNorm_sub_le_bs hq (memLp_coord_bs hD2v mkl) hd0.1
        have hc1 := lpNorm_coord_le_bs hD2v mkl
        have hc2 := lpNorm_coord_le_bs hDv (mkl.1, 2)
        have hnn1 : 0 ≤ lpNorm D2v (pQC q) μHsC := ENNReal.toReal_nonneg
        have hnn2 : 0 ≤ lpNorm Dv (pQC q) μHsC := ENNReal.toReal_nonneg
        nlinarith [hd0.2]
      have h1 := lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd mkl.2.2 jrs.2.2).1
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd mkl.2.2 jrs.2.2).2 hsub_m
      have h2 := lpNorm_real_mul_le_bs (by norm_num : (0 : ℝ) ≤ 1 + 2 * 1)
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd mkl.2.1 jrs.2.1).1
        (jacInv_meas_bd Q zero_le_one hψ_cd hDψ_bd mkl.2.1 jrs.2.1).2 h1.1
      have h3 := lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3C mkl.1) jrs.1)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q mkl.1 jrs.1) h2.1
      refine ⟨h3.1, ?_⟩
      calc lpNorm (fun y ↦ (Q (e3C mkl.1) jrs.1 : ℂ) * ((jacInv Q ψ mkl.2.1 jrs.2.1 y : ℂ) *
            ((jacInv Q ψ mkl.2.2 jrs.2.2 y : ℂ) * gsub y))) (pQC q) μHsC
          ≤ 1 * lpNorm (fun y ↦ (jacInv Q ψ mkl.2.1 jrs.2.1 y : ℂ) *
              ((jacInv Q ψ mkl.2.2 jrs.2.2 y : ℂ) * gsub y)) (pQC q) μHsC := h3.2
        _ ≤ 3 * lpNorm (fun y ↦ (jacInv Q ψ mkl.2.2 jrs.2.2 y : ℂ) * gsub y) (pQC q) μHsC := by
            rw [one_mul]; refine h2.2.trans_eq ?_; norm_num
        _ ≤ 3 * (3 * lpNorm gsub (pQC q) μHsC) := by
            refine mul_le_mul_of_nonneg_left (h1.2.trans_eq ?_) (by norm_num); norm_num
        _ ≤ 3 * (3 * ((1 + M_lip) * (lpNorm D2v (pQC q) μHsC + lpNorm Dv (pQC q) μHsC))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_bd (by norm_num))
              (by norm_num)
        _ = 9 * (1 + M_lip) * (lpNorm D2v (pQC q) μHsC + lpNorm Dv (pQC q) μHsC) := by ring
    exact (lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
        fun mkl ↦ (ht mkl).1).trans <|
      (Finset.sum_le_sum fun mkl _ ↦ (ht mkl).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)
  exact (lpNorm_toLp_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
      fun jrs ↦ memLp_coord_bs hD2w jrs).trans <|
    (Finset.sum_le_sum fun jrs _ ↦ hd2_c jrs).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]; norm_num; ring)

end LpHelpers

/-! ### Section 4: Weak Gradient and Weak Hessian Pullback -/

section WeakDerivPull

/-- Global $\partial_{y_3}$ weak derivative of a smooth scalar composed with `chartF z Q ψ`. -/
lemma hasWeakGrad_pullback_scalar_univ_two {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3}
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) {f : Euclid3 → ℝ} (hf_cd : ContDiff ℝ ∞ f) :
    HasMultiIndexWeakDeriv Set.univ (unitMultiIndex 2) (fun u ↦ f (chartF z Q ψ u))
      (fun u ↦ ∑ r : Fin 3, Q (EuclideanSpace.single 2 (1 : ℝ)) r *
        partialDerivReal r f (chartF z Q ψ u)) := by
  let tanCLM : Euclid3 →L[ℝ] Euc2 :=
    (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap
  have hF_cd : ContDiff ℝ 1 (chartF z Q ψ) := by
    have heq : chartF z Q ψ =
        fun u ↦ z + Q (u + ψ (tanCLM u) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      ext u; rfl
    rw [heq]
    exact contDiff_const.add (Q.toContinuousLinearMap.contDiff.comp
      (contDiff_id.add ((hψ_cd.comp tanCLM.contDiff).smul contDiff_const)))
  have hg_cd : ContDiff ℝ 1 (fun u ↦ f (chartF z Q ψ u)) :=
    (hf_cd.of_le (by simp)).comp hF_cd
  have hderiv (u : Euclid3) :
      partialDerivReal 2 (fun u ↦ f (chartF z Q ψ u)) u =
        ∑ r : Fin 3, Q (EuclideanSpace.single 2 (1 : ℝ)) r *
          partialDerivReal r f (chartF z Q ψ u) := by
    have hf_d : HasFDerivAt f (fderiv ℝ f (chartF z Q ψ u)) (chartF z Q ψ u) :=
      (hf_cd.differentiable (by simp) _).hasFDerivAt
    have hF_d : HasFDerivAt (chartF z Q ψ) (fderiv ℝ (chartF z Q ψ) u) u :=
      (hF_cd.differentiable one_ne_zero u).hasFDerivAt
    have hg_d : HasFDerivAt (fun u ↦ f (chartF z Q ψ u))
        ((fderiv ℝ f (chartF z Q ψ u)).comp (fderiv ℝ (chartF z Q ψ) u)) u :=
      hf_d.comp u hF_d
    rw [partialDerivReal_apply, hg_d.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_chartF_e3 z Q hψ_cd u 2]
    have hq_exp : Q (EuclideanSpace.single 2 (1 : ℝ) +
        (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        ∑ r : Fin 3, Q (EuclideanSpace.single 2 (1 : ℝ)) r • e3C r := by
      simp only [zero_smul, add_zero]
      ext j
      simp [e3C, Finset.sum_apply, Pi.single_apply]
    rw [hq_exp, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← partialDerivReal_apply]
  have hw_cont : Continuous fun u ↦ ∑ r : Fin 3, Q (EuclideanSpace.single 2 (1 : ℝ)) r *
      partialDerivReal r f (chartF z Q ψ u) := by
    have hcont_fderiv : Continuous (fderiv ℝ f) := hf_cd.continuous_fderiv (by simp)
    have hpr (r : Fin 3) : Continuous fun u ↦ Q (EuclideanSpace.single 2 (1 : ℝ)) r *
        partialDerivReal r f (chartF z Q ψ u) :=
      continuous_const.mul ((by
        simpa [partialDerivReal_apply] using hcont_fderiv.clm_apply continuous_const :
        Continuous fun x : Euclid3 ↦ partialDerivReal r f x).comp (chartF_continuous z Q hψ_cd))
    simp only [Fin.sum_univ_three]
    exact ((hpr 0).add (hpr 1)).add (hpr 2)
  refine ⟨hg_cd.continuous.locallyIntegrable.locallyIntegrableOn _,
    hw_cont.locallyIntegrable.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
  have hibp := setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero 2 hg_cd hφ
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]
  have heq_int : (∫ x in Set.univ, partialDerivReal 2 (fun u ↦ f (chartF z Q ψ u)) x * φ x) =
      ∫ x in Set.univ, (∑ r : Fin 3, Q (EuclideanSpace.single 2 (1 : ℝ)) r *
        partialDerivReal r f (chartF z Q ψ x)) * φ x :=
    setIntegral_congr_fun MeasurableSet.univ fun x _ ↦ by rw [hderiv x]
  linarith [hibp, heq_int]

/-- Pullback of a scalar weak gradient onto $\mathbb{R}^3_+$ via `chartPullCov`. -/
lemma hasWeakGradScalar_chartPull {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_cl : IsClosed K) (hK_sub : K ⊆ ball z ρ)
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hgrad : HasWeakGradScalarOn D f Df)
    (hf0 : ∀ x, x ∉ K → f x = 0) (hDf0 : ∀ x, x ∉ K → Df x = 0) :
    HasWeakGradScalarOn halfSpace3 (fun u ↦ f (chartF z Q ψ u)) (chartPullCov z Q ψ Df) := by
  intro k
  have hp := hasWeakGrad_pullback_chartF hD hψ_cd hDψ_bd hmatch hK_cl hK_sub hgrad hf0 hDf0 k
  exact hp.congr_ae EventuallyEq.rfl (Eventually.of_forall fun u ↦ by
    simp only [chartPullCov_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fderiv_chartF_entry z Q hψ_cd u r k]; rfl)

/-- Pullback of a vector weak spatial gradient onto $\mathbb{R}^3_+$ via `chartPullGrad`. -/
lemma hasWeakSpatialGradVec_chartPull {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_cl : IsClosed K) (hK_sub : K ⊆ ball z ρ)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D w Dw)
    (hw0 : ∀ x, x ∉ K → w x = 0) (hDw0 : ∀ x, x ∉ K → Dw x = 0) :
    HasWeakSpatialGradVec halfSpace3 (chartPullVec z Q ψ w) (chartPullGrad z Q ψ Dw) := by
  intro m k
  have hcomp (j : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k)
      (fun u ↦ (Q (e3C m) j : ℂ) * w (chartF z Q ψ u) j)
      (fun u ↦ (Q (e3C m) j : ℂ) * ∑ r : Fin 3, (jacF Q ψ r k u : ℂ) *
        Dw (chartF z Q ψ u) (j, r)) := by
    have hp := hasWeakGrad_pullback_chartF hD hψ_cd hDψ_bd hmatch hK_cl hK_sub
      (h := fun x ↦ w x j) (Dh := fun x ↦ WithLp.toLp 2 fun r ↦ Dw x (j, r))
      (fun r ↦ hgrad j r)
      (fun x hx ↦ by simp [hw0 x hx])
      (fun x hx ↦ by ext r; simp [hDw0 x hx]) k
    have hp' : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k)
        (fun u ↦ w (chartF z Q ψ u) j)
        (fun u ↦ ∑ r : Fin 3, (jacF Q ψ r k u : ℂ) * Dw (chartF z Q ψ u) (j, r)) :=
      hp.congr_ae EventuallyEq.rfl (Eventually.of_forall fun u ↦ by
        dsimp only
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [fderiv_chartF_entry z Q hψ_cd u r k])
    exact hp'.smul (Q (e3C m) j : ℂ)
  have hsum := ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  refine hsum.congr_ae (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
  · simp only [chartPullVec_apply, Pi.add_apply, Fin.sum_univ_three, e3C]
  · fin_cases k <;>
      simp only [chartPullGrad_apply, Pi.add_apply, Fin.sum_univ_three, jacF, slopeAt, e3C,
        Complex.ofReal_add, Complex.ofReal_mul] <;> ring

/-- Pullback of a vector weak spatial Hessian onto $\mathbb{R}^3_+$ via `chartPullHess`. -/
lemma hasWeakSpatialHessVec_chartPull {D : Set Euclid3} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {K : Set Euclid3} (hK_cl : IsClosed K) (hK_sub : K ⊆ ball z ρ)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
    (hhess : HasWeakSpatialHessVec D w Dw D2w)
    (hw0 : ∀ x, x ∉ K → w x = 0) (hDw0 : ∀ x, x ∉ K → Dw x = 0)
    (hD2w0 : ∀ x, x ∉ K → D2w x = 0) :
    HasWeakSpatialHessVec halfSpace3 (chartPullVec z Q ψ w) (chartPullGrad z Q ψ Dw)
      (chartPullHess z Q ψ Dw D2w) := by
  have hgrad_hs := hasWeakSpatialGradVec_chartPull hD hψ_cd hDψ_bd hmatch hK_cl hK_sub
    hhess.1 hw0 hDw0
  have hpure (m p l : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun u ↦ ∑ j : Fin 3, ∑ r : Fin 3,
        (Q (e3C m) j : ℂ) * (Q (e3C p) r : ℂ) * Dw (chartF z Q ψ u) (j, r))
      (fun u ↦ ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (Q (e3C m) j : ℂ) * (Q (e3C p) r : ℂ) * (jacF Q ψ s l u : ℂ) *
          D2w (chartF z Q ψ u) (j, r, s)) := by
    have hjr (j r : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
        (fun u ↦ (Q (e3C m) j : ℂ) * (Q (e3C p) r : ℂ) * Dw (chartF z Q ψ u) (j, r))
        (fun u ↦ (Q (e3C m) j : ℂ) * (Q (e3C p) r : ℂ) * ∑ s : Fin 3,
          (jacF Q ψ s l u : ℂ) * D2w (chartF z Q ψ u) (j, r, s)) := by
      have hp := hasWeakGrad_pullback_chartF hD hψ_cd hDψ_bd hmatch hK_cl hK_sub
        (h := fun x ↦ Dw x (j, r)) (Dh := fun x ↦ WithLp.toLp 2 fun s ↦ D2w x (j, r, s))
        (fun s ↦ (hhess.2 j r s).2)
        (fun x hx ↦ by simp [hDw0 x hx])
        (fun x hx ↦ by ext s; simp [hD2w0 x hx]) l
      have hp' : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
          (fun u ↦ Dw (chartF z Q ψ u) (j, r))
          (fun u ↦ ∑ s : Fin 3, (jacF Q ψ s l u : ℂ) * D2w (chartF z Q ψ u) (j, r, s)) :=
        hp.congr_ae EventuallyEq.rfl (Eventually.of_forall fun u ↦ by
          dsimp only
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [fderiv_chartF_entry z Q hψ_cd u s l])
      exact hp'.smul ((Q (e3C m) j : ℂ) * (Q (e3C p) r : ℂ))
    have hj (j : Fin 3) := ((hjr j 0).add (hjr j 1)).add (hjr j 2)
    have hall := ((hj 0).add (hj 1)).add (hj 2)
    refine hall.congr_ae (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
    · simp only [Pi.add_apply, Fin.sum_univ_three]
    · simp only [Pi.add_apply, Fin.sum_univ_three]; ring
  have hstep (m k l : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun u ↦ chartPullGrad z Q ψ Dw u (m, k))
      (fun u ↦ chartPullHess z Q ψ Dw D2w u (m, k, l)) := by
    have hsplit (α : Fin 2) (k' : Fin 3) (hk : k' = α.castSucc) :
        HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
          (fun u ↦ chartPullGrad z Q ψ Dw u (m, k'))
          (fun u ↦ chartPullHess z Q ψ Dw D2w u (m, k', l)) := by
      subst hk
      have h1 := hpure m α.castSucc l
      have h2 := hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3
        (bentSlope_lipschitz hM hDψ_lip α) (hpure m 2 l)
      refine (h1.add h2).congr_ae (Eventually.of_forall fun u ↦ ?_)
        (Eventually.of_forall fun u ↦ ?_)
      · have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
        rcases hα with rfl | rfl
        · simp only [Pi.add_apply, chartPullGrad_apply, Fin.sum_univ_three, Complex.ofReal_add,
            Complex.ofReal_mul, e3C, Fin.castSucc_zero]; ring
        · simp only [Pi.add_apply, chartPullGrad_apply, Fin.sum_univ_three, Complex.ofReal_add,
            Complex.ofReal_mul, e3C, Fin.castSucc_one]; ring
      · have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
        rcases hα with rfl | rfl
        · fin_cases l <;>
            simp only [Pi.add_apply, chartPullHess_apply, Fin.sum_univ_three, jacF, slopeAt,
              Complex.ofReal_add, Complex.ofReal_mul, e3C, Fin.castSucc_zero] <;> ring
        · fin_cases l <;>
            simp only [Pi.add_apply, chartPullHess_apply, Fin.sum_univ_three, jacF, slopeAt,
              Complex.ofReal_add, Complex.ofReal_mul, e3C, Fin.castSucc_one] <;> ring
    fin_cases k
    · exact hsplit 0 0 rfl
    · exact hsplit 1 1 rfl
    · refine (hpure m 2 l).congr_ae (Eventually.of_forall fun u ↦ ?_)
        (Eventually.of_forall fun u ↦ ?_)
      · simp [chartPullGrad_apply, e3C]
      · fin_cases l <;> simp [chartPullHess_apply, jacF, slopeAt, e3C]
  refine ⟨hgrad_hs, fun m k l ↦ ?_⟩
  have h2nd := hasSecondOrderWeakDeriv_of_grad_hess
    (u := fun u ↦ chartPullVec z Q ψ w u m)
    (Du := fun u ↦ WithLp.toLp 2 fun k' ↦ chartPullGrad z Q ψ Dw u (m, k'))
    (D2u := fun u ↦ WithLp.toLp 2 fun kl : Fin 3 × Fin 3 ↦
      chartPullHess z Q ψ Dw D2w u (m, kl.1, kl.2))
    (fun k' ↦ hgrad_hs m k') (fun k' l' ↦ hstep m k' l') k l
  exact ⟨h2nd, hstep m k l⟩

end WeakDerivPull

end PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
