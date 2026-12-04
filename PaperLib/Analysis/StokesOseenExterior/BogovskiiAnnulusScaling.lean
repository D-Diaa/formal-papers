/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiLipschitzLp
public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiLipschitzExistence

/-!
# Bogovskii Divergence Right Inverse and Radius-Invariant Scaling on Spherical Annuli

This module specializes the $L^q$ ($1 < q < \infty$) Bogovskii divergence right-inverse theorem
and its exact dilation invariance to three-dimensional spherical annuli
$E_{R, k} = B_{kR}(0) \setminus \overline{B_R(0)} = \{x \in \mathbb{R}^3 : R < \|x\| < kR\}$
for $R > 0$ and $k > 1$. In particular, for fixed aspect ratio $k > 1$, the Bogovskii constant
$C_{\mathrm{Bog}}(B_{kR} \setminus \overline{B_R}, q) = C_{\mathrm{Bog}}(B_k \setminus
\overline{B_1}, q) > 0$ is strictly independent of the inner radius $R > 0$.

## Main declarations

* `StokesAnnulus.exists_bogovskii_sphericalShell3`: existence, positivity, and admissibility of the
  canonical Bogovskii constant $C_{\mathrm{Bog}}(B_{kR} \setminus \overline{B_R}, q)$ for all
  $R > 0$, $1 < k$, and $1 < q$.
* `StokesAnnulus.bogovskii_annulus_scaling`: exact radius independence
  $C_{\mathrm{Bog}}(B_{kR} \setminus \overline{B_R}, q) =
  C_{\mathrm{Bog}}(B_k \setminus \overline{B_1}, q)$ together with solvability of
  $\mathrm{div}\,v = f$ in $W^{1,q}_0(B_{kR} \setminus \overline{B_R}; \mathbb{R}^3)$ with
  gradient bound $\|\nabla v\|_{L^q} \le C_{\mathrm{Bog}}(B_k \setminus \overline{B_1}, q)
  \|f\|_{L^q}$.
-/

public section

noncomputable section

namespace StokesAnnulus

open Bogovskii MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal Real

private lemma dilate_sphericalShell3_unit {R k : ℝ} (hR : 0 < R) :
    (fun x : Euclid3 ↦ R • x) '' sphericalShell 3 1 k = sphericalShell 3 R (k * R) := by
  ext y
  simp only [mem_image, mem_sphericalShell]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx1, hxk⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm R ‖x‖]
    exact ⟨by nlinarith, mul_lt_mul_of_pos_right hxk hR⟩
  · rintro ⟨hy1, hyk⟩
    refine ⟨R⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hR.ne' y⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div,
        one_lt_div hR]
      exact hy1
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div,
        div_lt_iff₀ hR]
      exact hyk

/-- **Bogovskii Theorem on 3D Spherical Annuli**: for all $R > 0$, $1 < k$, and $1 < q$,
the spherical annulus $E = B_{kR}(0) \setminus \overline{B_R(0)}$
(`sphericalShell 3 R (k * R)`) admits a strictly positive canonical Bogovskii constant
$C_{\mathrm{Bog}}(E, q) > 0$ belonging to the admissible set $\mathcal{A}_{\mathrm{Bog}}(E, q)$. -/
theorem exists_bogovskii_sphericalShell3 {R k q : ℝ} (hR : 0 < R) (hk : 1 < k) (hq : 1 < q) :
    let hE : IsOpen (sphericalShell 3 R (k * R)) := isOpen_sphericalShell 3 R (k * R)
    (bogovskiiAdmissibleSet (sphericalShell 3 R (k * R)) hE q).Nonempty ∧
      0 < bogovskiiConstant (sphericalShell 3 R (k * R)) hE q ∧
      bogovskiiConstant (sphericalShell 3 R (k * R)) hE q ∈
        bogovskiiAdmissibleSet (sphericalShell 3 R (k * R)) hE q := by
  have hkR : R < k * R := by nlinarith
  exact exists_bogovskii_boundedLipschitz_lp
    (isBoundedLipschitzDomain_sphericalShell3 hR hkR)
    (isConnected_sphericalShell3₁ hR.le hkR) hq

/-- **Radius-Independent Bogovskii Scaling on 3D Spherical Annuli**: for all $R > 0$, $1 < k$,
and $1 < q$, the canonical Bogovskii constant of $B_{kR}(0) \setminus \overline{B_R(0)}$ equals
$C_q := C_{\mathrm{Bog}}(B_k(0) \setminus \overline{B_1(0)}, q) > 0$ (independent of $R$), and
there exists a linear operator $\mathrm{Bog} : L^q_0(B_{kR}(0) \setminus \overline{B_R(0)})
\to W^{1,q}_0(B_{kR}(0) \setminus \overline{B_R(0)}; \mathbb{R}^3)$ with
$\mathrm{div}(\mathrm{Bog}\,f) = f$ and $\|\nabla(\mathrm{Bog}\,f)\|_{L^q} \le
C_q \|f\|_{L^q}$. -/
theorem bogovskii_annulus_scaling {R k q : ℝ} (hR : 0 < R) (hk : 1 < k) (hq : 1 < q) :
    let hE : IsOpen (sphericalShell 3 R (k * R)) := isOpen_sphericalShell 3 R (k * R)
    let hE₁ : IsOpen (sphericalShell 3 1 k) := isOpen_sphericalShell 3 1 k
    bogovskiiConstant (sphericalShell 3 R (k * R)) hE q =
        bogovskiiConstant (sphericalShell 3 1 k) hE₁ q ∧
      0 < bogovskiiConstant (sphericalShell 3 1 k) hE₁ q ∧
      ∃ Bog : lqZeroMeanSubmodule (sphericalShell 3 R (k * R)) q →ₗ[ℝ]
          SobolevW1q0Vec (sphericalShell 3 R (k * R)) hE q,
        ∀ f : lqZeroMeanSubmodule (sphericalShell 3 R (k * R)) q,
          sobolevW1qDiv0L (sphericalShell 3 R (k * R)) hE q (Bog f) =
              (f : Lp ℝ (ENNReal.ofReal q)
                (volume.restrict (sphericalShell 3 R (k * R)))) ∧
            gradLpNorm (sphericalShell 3 R (k * R)) hE q (Bog f) ≤
              bogovskiiConstant (sphericalShell 3 1 k) hE₁ q *
                ‖(f : Lp ℝ (ENNReal.ofReal q)
                  (volume.restrict (sphericalShell 3 R (k * R))))‖ := by
  dsimp only
  have hkR : R < k * R := by nlinarith
  have hex₁ := exists_bogovskii_boundedLipschitz_lp
    (isBoundedLipschitzDomain_sphericalShell3 zero_lt_one hk)
    (isConnected_sphericalShell3₁ zero_le_one hk) hq
  have hexR := exists_bogovskii_boundedLipschitz_lp
    (isBoundedLipschitzDomain_sphericalShell3 hR hkR)
    (isConnected_sphericalShell3₁ hR.le hkR) hq
  have hdil := bogovskiiConstant_dilate (isOpen_sphericalShell 3 1 k) hR hq
    (dilate_sphericalShell3_unit hR ▸ isOpen_sphericalShell 3 R (k * R))
  have hcongr : bogovskiiConstant ((fun x : Euclid3 ↦ R • x) '' sphericalShell 3 1 k)
      (dilate_sphericalShell3_unit hR ▸ isOpen_sphericalShell 3 R (k * R)) q =
      bogovskiiConstant (sphericalShell 3 R (k * R)) (isOpen_sphericalShell 3 R (k * R)) q := by
    congr 1; exact dilate_sphericalShell3_unit hR
  have hscale : bogovskiiConstant (sphericalShell 3 R (k * R))
      (isOpen_sphericalShell 3 R (k * R)) q =
      bogovskiiConstant (sphericalShell 3 1 k) (isOpen_sphericalShell 3 1 k) q :=
    hcongr.symm.trans hdil
  obtain ⟨Bog, hBog⟩ := hexR.2.2.2
  refine ⟨hscale, hex₁.2.1, Bog, fun f ↦ ⟨(hBog f).1, ?_⟩⟩
  have hb := (hBog f).2
  rwa [← hscale]

end StokesAnnulus
