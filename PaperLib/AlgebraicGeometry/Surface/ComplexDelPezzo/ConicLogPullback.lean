/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.ConicFibrations
public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.LogForms

import TauCeti.Geometry.Manifold.Projectivization.Map

import all PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.ConicFibrations
import all PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.Lines

/-!
# Logarithmic Pullbacks and Poincaré Residues of Conic Bundle Fibrations

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves that
for $3 \le r \le 8$, a configuration $p : \mathrm{Fin}\,r \hookrightarrow \mathbb{P}^2(\mathbb{C})$
in del Pezzo general position, a conic bundle class $C \in \mathcal{C}(r)$, and a finite puncture
index $k \in \mathrm{Fin}\,(r - 2)$, the pulled-back logarithmic $1$-form
$\omega_{C, k} := (\phi_C|_{Y_r})^*(dz / (z - \sigma_{C, k}))$ belongs to the integral logarithmic
$1$-form lattice `AlgebraicGeometry.delPezzoIntegralLogFormSpace` inside
`AlgebraicGeometry.DelPezzoLogFormSpace`, and computes its exact Poincaré residue along every
$(-1)$-line $\ell \in \mathcal{E}(r)$ as
$\mathbf{1}_{f_{C, k}}(\ell) - \mathbf{1}_{f_{C, r - 2}}(\ell)$.

## Main definitions

* `AlgebraicGeometry.stdConicMapOnComplement`: holomorphic restriction
  $\phi_{H - E_0}|_{Y_r} : Y_r \to \mathbb{C} \setminus \Sigma_0$ of the standard conic bundle to
  the open line complement.

## Main results

* `AlgebraicGeometry.stdConicBundleMap_ne_infty_of_mem_complement`,
  `AlgebraicGeometry.coe_stdConicMapOnComplement`,
  `AlgebraicGeometry.contMDiff_stdConicMapOnComplement`:
  well-definedness and holomorphicity of the complement restriction $\phi_{H - E_0}|_{Y_r}$.
* `AlgebraicGeometry.delPezzoConicPunctures_eq_stdConicPunctures`,
  `AlgebraicGeometry.coe_delPezzoConicMapOnComplement_eq_stdConicBundleMap`,
  `AlgebraicGeometry.val_delPezzoConicMapOnComplement_eq_stdConicMapOnComplement`:
  Weyl-word factorization of $\phi_C|_{Y_r}$ through the standard conic bundle.
* `AlgebraicGeometry.dlogOnPuncturedPlane_pullback_stdConicMapOnComplement_mem`,
  `AlgebraicGeometry.delPezzoPoincareResidue_dlog_stdConicMapOnComplement`:
  logarithmic pole membership and exact Poincaré residue formula for $\phi_{H - E_0}|_{Y_r}$.
* `AlgebraicGeometry.dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem`,
  `AlgebraicGeometry.delPezzoPoincareResidue_dlog_delPezzoConicMapOnComplement`,
  `AlgebraicGeometry.dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem_integral`,
  `AlgebraicGeometry.delPezzoPoincareResidueInt_dlog_delPezzoConicMapOnComplement`:
  logarithmic membership, integral lattice membership, and integral Poincaré residue formula for
  every conic bundle class $C \in \mathcal{C}(r)$.

## References

* P. Deligne, *Équations Différentielles à Points Singuliers Réguliers*,
  Lecture Notes in Mathematics 163, Springer-Verlag, Berlin, 1970.
  DOI: `10.1007/bfb0061194`.
* K. Saito, "Theory of logarithmic differential forms and logarithmic vector fields,"
  *J. Fac. Sci. Univ. Tokyo Sect. IA Math.* 27(2):265--291, 1980.
  DOI: `10.15083/00039637`.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*,
  John Wiley & Sons, New York, 1994.
  DOI: `10.1002/9781118032527`.
* I. V. Dolgachev, *Classical Algebraic Geometry: A Modern View*,
  Cambridge University Press, 2012.
  DOI: `10.1017/9781009759700`.

## Tags

algebraic geometry, del Pezzo surface, conic bundle, logarithmic differential form,
Poincaré residue
-/

public section

open scoped ContDiff Manifold OnePoint LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Standard Conic Bundle Restriction and Weyl Factorization -/

section StandardRestriction

private lemma isDelPezzoMinusOne_hyperplane_sub_zero_sub {r : ℕ} (hr3 : 3 ≤ r) {j : Fin r}
    (hj0 : j.1 ≠ 0) :
    IsDelPezzoMinusOne r
      (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ - delPezzoExceptional r j) :=
  isDelPezzoMinusOne_of_mem_standardConicDecomp hj0 (by simp [standardConicDecomp_def])

/-- Every point of the line-complement surface $Y_r$ avoids the fiber at $\infty$ under
`stdConicBundleMap`. -/
theorem stdConicBundleMap_ne_infty_of_mem_complement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineComplement hr8 hgp) :
    stdConicBundleMap hr3 hgp x ≠ (∞ : OnePoint ℂ) := fun hinf ↦ by
  have hmem : x ∈ stdConicBundleMap hr3 hgp ⁻¹' {(∞ : OnePoint ℂ)} := hinf
  rw [preimage_stdConicBundleMap_infty hr3 hr8 hgp] at hmem
  rcases hmem with hxE | hxL
  · exact (mem_delPezzoLineComplement_iff hr8 hgp).mp hx _
      (isDelPezzoMinusOne_exceptional r ⟨r - 1, by omega⟩) hxE
  · exact (mem_delPezzoLineComplement_iff hr8 hgp).mp hx _
      (isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := ⟨r - 1, by omega⟩) (by dsimp; omega))
      hxL

/-- Restricted holomorphic morphism
$\phi_{H - E_0}|_{Y_r} : Y_r \to \mathbb{C} \setminus \Sigma_0$ of the standard conic bundle
onto the punctured complex plane. -/
noncomputable def stdConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (y : delPezzoLineComplement hr8 hgp) :
    Complex.puncturedPlaneOpens (stdConicPunctures hr3 hgp) := by
  refine ⟨OnePoint.affineChart (stdConicBundleMap hr3 hgp y.1), ?_⟩
  rw [Complex.mem_puncturedPlaneOpens_iff]; intro k heq
  have hne_inf := stdConicBundleMap_ne_infty_of_mem_complement hr3 hr8 hgp y.2
  have hcoe : stdConicBundleMap hr3 hgp y.1 = (stdConicPunctures hr3 hgp k : OnePoint ℂ) := by
    have h1 := OnePoint.affineChart.left_inv (x := stdConicBundleMap hr3 hgp y.1)
      (by simpa [OnePoint.affineChart_source] using hne_inf)
    rw [← h1, heq, OnePoint.affineChart_symm_apply]
  have hmem :
      y.1 ∈ stdConicBundleMap hr3 hgp ⁻¹' {(stdConicPunctures hr3 hgp k : OnePoint ℂ)} := hcoe
  rw [preimage_stdConicBundleMap_coe hr3 hr8 hgp k] at hmem
  rcases hmem with hyE | hyL
  · exact (mem_delPezzoLineComplement_iff hr8 hgp).mp y.2 _
      (isDelPezzoMinusOne_exceptional r ⟨k.1 + 1, by omega⟩) hyE
  · exact (mem_delPezzoLineComplement_iff hr8 hgp).mp y.2 _
      (isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := ⟨k.1 + 1, by omega⟩) (by simp)) hyL

@[simp, grind =] theorem coe_stdConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (y : delPezzoLineComplement hr8 hgp) :
    ((stdConicMapOnComplement hr3 hr8 hgp y).1 : OnePoint ℂ) = stdConicBundleMap hr3 hgp y.1 :=
  (OnePoint.affineChart_symm_apply _).symm.trans
    (OnePoint.affineChart.left_inv (x := stdConicBundleMap hr3 hgp y.1)
      (by simpa [OnePoint.affineChart_source] using
        stdConicBundleMap_ne_infty_of_mem_complement hr3 hr8 hgp y.2))

private lemma contMDiffAt_affineChart_comp {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ² Y]
    {f : Y → OnePoint ℂ} (hf : ContMDiff 𝓘₂ 𝓘(ℂ) ω f) {y : Y} (hne : f y ≠ (∞ : OnePoint ℂ)) :
    ContMDiffAt 𝓘₂ 𝓘(ℂ, ℂ) ω (fun u ↦ OnePoint.affineChart (f u)) y := by
  cases hval : f y using OnePoint.rec with
  | infty => exact (hne hval).elim
  | coe c =>
    have hchart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω OnePoint.affineChart (c : OnePoint ℂ) := by
      rw [← OnePoint.chartAt_coe c]
      exact (contMDiffOn_chart (I := 𝓘(ℂ)) (x := (c : OnePoint ℂ))).contMDiffAt
        ((chartAt ℂ (c : OnePoint ℂ)).open_source.mem_nhds (mem_chart_source ℂ _))
    exact (hval ▸ hchart).comp y (hf y)

/-- The restricted standard conic bundle morphism `stdConicMapOnComplement hr3 hr8 hgp` is
holomorphic (`ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ω`). -/
theorem contMDiff_stdConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) :
    ContMDiff 𝓘₂ 𝓘(ℂ) ω (stdConicMapOnComplement hr3 hr8 hgp) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]; intro y
  exact contMDiffAt_affineChart_comp
    ((contMDiff_stdConicBundleMap hr3 hgp).comp contMDiff_subtype_val)
    (stdConicBundleMap_ne_infty_of_mem_complement hr3 hr8 hgp y.2)

/-- The finite critical values of `delPezzoConicMap` agree with the Weyl-transported standard
critical values. -/
theorem delPezzoConicPunctures_eq_stdConicPunctures {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) :
    delPezzoConicPunctures hr3 hr8 hgp C =
      stdConicPunctures hr3
        (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp (delPezzoConicWeylWord hr3 hr8 C)) := by
  rfl

/-- Pointwise factorization of `delPezzoConicMapOnComplement` through `stdConicBundleMap` via the
Weyl-word biholomorphism `weylWordLineComplementEquiv`. -/
theorem coe_delPezzoConicMapOnComplement_eq_stdConicBundleMap {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r)
    (y : delPezzoLineComplement hr8 hgp) :
    ((delPezzoConicMapOnComplement hr3 hr8 hgp C y).1 : OnePoint ℂ) =
      stdConicBundleMap hr3
        (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp (delPezzoConicWeylWord hr3 hr8 C))
        (weylWordLineComplementEquiv hr8 hgp (delPezzoConicWeylWord hr3 hr8 C) y).1 := by
  rw [coe_delPezzoConicMapOnComplement, val_weylWordLineComplementEquiv]; rfl

/-- Pointwise factorization of `delPezzoConicMapOnComplement` through `stdConicMapOnComplement`
via the Weyl-word biholomorphism `weylWordLineComplementEquiv`. -/
theorem val_delPezzoConicMapOnComplement_eq_stdConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (C : delPezzoConicFinset r) (y : delPezzoLineComplement hr8 hgp) :
    (delPezzoConicMapOnComplement hr3 hr8 hgp C y).1 =
      (stdConicMapOnComplement hr3 hr8
        (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp (delPezzoConicWeylWord hr3 hr8 C))
        (weylWordLineComplementEquiv hr8 hgp (delPezzoConicWeylWord hr3 hr8 C) y)).1 := by
  apply OnePoint.coe_injective
  rw [coe_delPezzoConicMapOnComplement_eq_stdConicBundleMap, coe_stdConicMapOnComplement]

private lemma pullback_fun_congr' {E Y F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ω Z] {m₁ m₂ : Y → Z} (hm₁ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω m₁)
    (hm₂ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω m₂) (h : m₁ = m₂) (η : Complex.HolomorphicOneForm F Z) :
    η.pullback hm₁ = η.pullback hm₂ := by subst h; rfl

end StandardRestriction

/-! ### 2. Local Logarithmic Decomposition from Adapted Chart Ratios -/

section LocalDecomp

private lemma contMDiff_polydiscCoord (ε : ℝ) (m : Fin 2) :
    ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω (fun z : Complex.polydiscOpens ε ↦ z.1 m) :=
  (contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) m).contMDiff.comp contMDiff_subtype_val

private lemma local_dlog_decomp_of_chart_ratio {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts} {k : Fin (r - 2)}
    {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts} (φ : AdaptedLineChart hr8 hgp ℓ x)
    {a b : ℕ} {u v : Complex.polydiscOpens φ.ε → ℂ}
    (hu : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω u) (hu_ne : ∀ z, u z ≠ 0)
    (hv : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω v) (hv_ne : ∀ z, v z ≠ 0)
    (hratio : ∀ z : Complex.puncturedPolydiscOpens φ.ε,
      stdConicBundleMap hr3 hgp (φ.toFun ⟨z.1, z.2.1, z.2.2.2⟩) =
        ((stdConicPunctures hr3 hgp k +
          ((z.1 0) ^ a * u ⟨z.1, z.2.1, z.2.2.2⟩) /
            ((z.1 0) ^ b * v ⟨z.1, z.2.1, z.2.2.2⟩) : ℂ) : OnePoint ℂ)) :
    ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
        (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
      φ.contMDiff_restrictPunctured =
      (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) • Complex.dlogFirstCoord φ.ε +
        Complex.restrictPolydisc φ.ε
          (Complex.dlogOfNonvanishing hu hu_ne - Complex.dlogOfNonvanishing hv hv_ne) := by
  let inc : Complex.puncturedPolydiscOpens φ.ε → Complex.polydiscOpens φ.ε :=
    fun z ↦ ⟨z.1, z.2.1, z.2.2.2⟩
  have hinc : ContMDiff 𝓘₂ 𝓘₂ ω inc :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
  have hz0 : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω (fun z : Complex.puncturedPolydiscOpens φ.ε ↦ z.1 0) :=
    (contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) 0).contMDiff.comp contMDiff_subtype_val
  let f : Complex.puncturedPolydiscOpens φ.ε → ℂ := fun z ↦ (z.1 0) ^ a * u (inc z)
  let g : Complex.puncturedPolydiscOpens φ.ε → ℂ := fun z ↦ (z.1 0) ^ b * v (inc z)
  have hf : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω f := (hz0.pow a).mul (hu.comp hinc)
  have hg : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω g := (hz0.pow b).mul (hv.comp hinc)
  have hf_ne : ∀ z, f z ≠ 0 := fun z ↦ mul_ne_zero (pow_ne_zero a z.2.2.1) (hu_ne (inc z))
  have hg_ne : ∀ z, g z ≠ 0 := fun z ↦ mul_ne_zero (pow_ne_zero b z.2.2.1) (hv_ne (inc z))
  have hdiff : ∀ z : Complex.puncturedPolydiscOpens φ.ε,
      (stdConicMapOnComplement hr3 hr8 hgp (φ.restrictPunctured z)).1 -
        stdConicPunctures hr3 hgp k = f z / g z := fun z ↦ by
    have hcoe : ((stdConicMapOnComplement hr3 hr8 hgp (φ.restrictPunctured z)).1 : OnePoint ℂ) =
        ((stdConicPunctures hr3 hgp k + f z / g z : ℂ) : OnePoint ℂ) := by
      rw [coe_stdConicMapOnComplement, AdaptedLineChart.val_restrictPunctured]
      exact hratio z
    rw [OnePoint.coe_injective hcoe, add_sub_cancel_left]
  rw [← Complex.HolomorphicOneForm.pullback_comp φ.contMDiff_restrictPunctured
      (contMDiff_stdConicMapOnComplement hr3 hr8 hgp),
    Complex.dlogOnPuncturedPlane_pullback_ratio k _ hf hf_ne hg hg_ne hdiff]
  exact Complex.dlog_ratio_polydisc_decomp hu hu_ne hv hv_ne hf hf_ne hg hg_ne
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma local_dlog_decomp_of_chart_ratio_one {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts} {k : Fin (r - 2)}
    {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts} (φ : AdaptedLineChart hr8 hgp ℓ x)
    {a b : ℕ} {u : Complex.polydiscOpens φ.ε → ℂ}
    (hu : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω u) (hu_ne : ∀ z, u z ≠ 0)
    (hratio : ∀ z : Complex.puncturedPolydiscOpens φ.ε,
      stdConicBundleMap hr3 hgp (φ.toFun ⟨z.1, z.2.1, z.2.2.2⟩) =
        ((stdConicPunctures hr3 hgp k +
          ((z.1 0) ^ a * u ⟨z.1, z.2.1, z.2.2.2⟩) / (z.1 0) ^ b : ℂ) : OnePoint ℂ)) :
    ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
        (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
      φ.contMDiff_restrictPunctured =
      (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) • Complex.dlogFirstCoord φ.ε +
        Complex.restrictPolydisc φ.ε (Complex.dlogOfNonvanishing hu hu_ne) := by
  simpa using local_dlog_decomp_of_chart_ratio hr3 hr8 (k := k) φ (a := a) (b := b)
    hu hu_ne (contMDiff_const (c := (1 : ℂ))) (fun _ ↦ one_ne_zero)
    (fun z ↦ by simpa using hratio z)

private lemma local_dlog_decomp_of_chart_const {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts} {k : Fin (r - 2)}
    {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts} (φ : AdaptedLineChart hr8 hgp ℓ x)
    {c : ℂ} (hc : c ≠ 0)
    (hratio : ∀ z : Complex.puncturedPolydiscOpens φ.ε,
      stdConicBundleMap hr3 hgp (φ.toFun ⟨z.1, z.2.1, z.2.2.2⟩) =
        ((stdConicPunctures hr3 hgp k + z.1 0 * c : ℂ) : OnePoint ℂ)) :
    ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
        (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
      φ.contMDiff_restrictPunctured =
      (1 : ℂ) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε 0 := by
  simpa [Complex.dlogOfNonvanishing_const hc] using
    local_dlog_decomp_of_chart_ratio_one hr3 hr8 (k := k) φ (a := 1) (b := 0)
      (contMDiff_const (c := c)) (fun _ ↦ hc) (fun z ↦ by simpa using hratio z)

end LocalDecomp

/-! ### 3. Adapted Polydisc Charts on Reducible Fiber Components -/

section LocalCharts

private lemma polydiscOpens_subset_ball {ε : ℝ} (hε : 0 < ε) :
    (Complex.polydiscOpens ε : Set ℂ²) ⊆ Metric.ball (0 : ℂ²) ε := fun z hz ↦ by
  rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i
  · simpa [dist_zero_right] using hz.1
  · simpa [dist_zero_right] using hz.2

private lemma opensMap_of_diffeomorph_props (Φ : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ²)
    {U V : TopologicalSpace.Opens ℂ²} (hUV : ∀ z ∈ U, Φ z ∈ V) :
    let f : U → V := fun z ↦ ⟨Φ z.1, hUV z.1 z.2⟩
    ContMDiff 𝓘₂ 𝓘₂ ω f ∧ Topology.IsOpenEmbedding f ∧ IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω f :=
  let f : U → V := fun z ↦ ⟨Φ z.1, hUV z.1 z.2⟩
  have hf : ContMDiff 𝓘₂ 𝓘₂ ω f :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff V f).mp (Φ.contMDiff.comp contMDiff_subtype_val)
  ⟨hf, V.isOpen.isOpenEmbedding_subtypeVal.of_comp f
      (Φ.toHomeomorph.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal),
    fun z ↦ IsLocalDiffeomorphAt.of_comp_left (e := f)
      ((TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₂) (n := ω) (U := U) z).comp
        (hg := Φ.isLocalDiffeomorph (z.1 : ℂ²)))
      (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₂) (n := ω) (U := V) (f z))
      hf.continuous.continuousAt⟩

private noncomputable def shiftDiffeomorph (a b : ℂ) : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ² where
  toFun z := ![a + z 0, b + z 1]
  invFun w := ![w 0 - a, w 1 - b]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  contMDiff_toFun := (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).contMDiff
  contMDiff_invFun := (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).contMDiff

private noncomputable def swapShiftDiffeomorph (a b : ℂ) : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ² where
  toFun z := ![a + z 1, b + z 0]
  invFun w := ![w 1 - b, w 0 - a]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  contMDiff_toFun := (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).contMDiff
  contMDiff_invFun := (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).contMDiff

private lemma shiftDiffeomorph_apply (a b : ℂ) (z : ℂ²) :
    shiftDiffeomorph a b z = ![a + z 0, b + z 1] := rfl

private lemma shiftDiffeomorph_symm_apply (a b : ℂ) (w : ℂ²) :
    (shiftDiffeomorph a b).symm w = ![w 0 - a, w 1 - b] := rfl

private lemma swapShiftDiffeomorph_apply (a b : ℂ) (z : ℂ²) :
    swapShiftDiffeomorph a b z = ![a + z 1, b + z 0] := rfl

private lemma swapShiftDiffeomorph_symm_apply (a b : ℂ) (w : ℂ²) :
    (swapShiftDiffeomorph a b).symm w = ![w 1 - b, w 0 - a] := rfl

private lemma mkAdaptedLineChartOfChart {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ)
    {U : TopologicalSpace.Opens ℂ²} {chart : U → ComplexPlaneBlowup pts}
    (hchart_md : ContMDiff 𝓘₂ 𝓘₂ ω chart) (hchart_emb : Topology.IsOpenEmbedding chart)
    (hchart_ld : IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω chart)
    (Φ : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ²) (hΦ0 : Φ 0 ∈ U) (hx0 : chart ⟨Φ 0, hΦ0⟩ = x)
    (hline : ∀ w : U, chart w ∈ delPezzoLine hr8 hgp ℓ ↔ (Φ.symm w.1) 0 = 0)
    {P : ℂ² → Prop} (hP_open : IsOpen {z | P z}) (hP0 : P 0) :
    ∃ (φ : AdaptedLineChart hr8 hgp ℓ x)
      (hUV : ∀ z : Complex.polydiscOpens φ.ε, Φ z.1 ∈ U),
      (∀ z : Complex.polydiscOpens φ.ε, φ.toFun z = chart ⟨Φ z.1, hUV z⟩) ∧
        (∀ z : Complex.polydiscOpens φ.ε, P z.1) := by
  let bad : Set (ComplexPlaneBlowup pts) :=
    ⋃ ℓ' ∈ (delPezzoMinusOneFinset r).erase ℓ, delPezzoLine hr8 hgp ℓ'
  have hbad_closed : IsClosed bad := ((delPezzoMinusOneFinset r).erase ℓ).finite_toSet
    |>.isClosed_biUnion fun ℓ' _ ↦ isClosed_delPezzoLine hr8 hgp ℓ'
  have hS_open : IsOpen ((Φ ⁻¹' (Subtype.val '' (chart ⁻¹' badᶜ))) ∩ {z | P z}) :=
    ((U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (hbad_closed.isOpen_compl.preimage hchart_md.continuous)).preimage Φ.continuous).inter hP_open
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open 0
    ⟨⟨⟨Φ 0, hΦ0⟩, by change chart ⟨Φ 0, hΦ0⟩ ∉ bad; rw [hx0]; exact hx.2, rfl⟩, hP0⟩
  have hUV : ∀ z ∈ Complex.polydiscOpens ε, Φ z ∈ U := fun z hz ↦
    (hball (polydiscOpens_subset_ball hε hz)).1.choose_spec.2 ▸
      (hball (polydiscOpens_subset_ball hε hz)).1.choose.2
  let ι : Complex.polydiscOpens ε → U := fun z ↦ ⟨Φ z.1, hUV z.1 z.2⟩
  have hprops := opensMap_of_diffeomorph_props Φ hUV
  have hline_φ : ∀ z : Complex.polydiscOpens ε, chart (ι z) ∈ delPezzoLine hr8 hgp ℓ ↔ z.1 0 = 0 :=
    fun z ↦ (hline (ι z)).trans (by rw [Φ.symm_apply_apply])
  refine ⟨{
    ε := ε, hε := hε, toFun := chart ∘ ι, contMDiff := hchart_md.comp hprops.1,
    isOpenEmbedding := hchart_emb.comp hprops.2.1,
    isLocalDiffeomorph := fun z ↦ (hprops.2.2 z).comp (hg := hchart_ld (ι z)),
    map_zero := by change chart ⟨Φ 0, _⟩ = x; exact hx0, mem_line_iff := hline_φ,
    mem_complement_iff := fun z ↦ by
      obtain ⟨w, hwW, hw⟩ := (hball (polydiscOpens_subset_ball hε z.2)).1
      have hnot_bad : chart (ι z) ∉ bad := by
        simpa [show ι z = w from Subtype.ext hw.symm] using hwW
      rw [Function.comp_apply, mem_delPezzoLineComplement_iff]
      refine ⟨fun h hz0 ↦ h ℓ hℓ ((hline_φ z).mpr hz0), fun hz0 ℓ' hℓ' hmem ↦ ?_⟩
      rcases eq_or_ne ℓ' ℓ with rfl | hℓ'E
      · exact hz0 ((hline_φ z).mp hmem)
      · exact hnot_bad (Set.mem_iUnion₂.mpr ⟨ℓ', Finset.mem_erase.mpr
          ⟨hℓ'E, (mem_delPezzoMinusOneFinset_iff hr8).mpr hℓ'⟩, hmem⟩) },
    fun z ↦ hUV z.1 z.2, fun _ ↦ rfl, fun z ↦ (hball (polydiscOpens_subset_ball hε z.2)).2⟩

private lemma blowdown_framedBlowupChartMap_eq_center_iff {r : ℕ} {pts : Fin r ↪ ℙ²}
    {i : Fin r} {g : ℂ³ ≃ₗ[ℂ] ℂ³} (hg : IsCenteredFrameAt (pts i) g) (j : Bool)
    (w : framedChartDomain pts i g j) :
    (framedBlowupChartMap pts i g hg j w).blowdown = pts i ↔
      (if j then w.1 1 else w.1 0) = 0 := by
  rw [blowdown_framedBlowupChartMap, ← (isCenteredFrameAt_def (pts i) g).mp hg,
    Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hw0 ↦ ⟨1, ?_⟩⟩
  · have hv := g.injective ((map_smul g c ![1, 0, 0]).trans hc)
    have hc1 : c = 1 := by cases j <;> simpa using congrFun hv 0
    subst hc1; rw [one_smul] at hv
    cases j <;> [exact (congrFun hv 1).symm; exact (congrFun hv 2).symm]
  · rw [one_smul]; apply congrArg g; funext m; cases j <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hw0 <;> fin_cases m <;> simp [hw0]

private lemma framedBlowupChartMap_false_second_ne_zero {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) {L_other : ℤ × (Fin r → ℤ)}
    (hL_other : IsDelPezzoMinusOne r L_other) (hne_L : L_other ≠ delPezzoExceptional r i)
    {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp (delPezzoExceptional r i))
    (w₀ : framedChartDomain pts i g false)
    (hw₀ : framedBlowupChartMap pts i g hg false w₀ = x) (hw₀_0 : w₀.1 0 = 0)
    (hmem_union : ∀ w : framedChartDomain pts i g false, w.1 0 ≠ 0 → w.1 1 = 0 →
      framedBlowupChartMap pts i g hg false w ∈
        delPezzoLine hr8 hgp (delPezzoExceptional r i) ∪ delPezzoLine hr8 hgp L_other) :
    w₀.1 1 ≠ 0 := by
  intro hw1
  have hw_vec : w₀.1 = (0 : ℂ²) := by ext m; fin_cases m <;> simp [hw₀_0, hw1]
  refine hx.2 (Set.mem_iUnion₂.mpr ⟨L_other, Finset.mem_erase.mpr
    ⟨hne_L, (mem_delPezzoMinusOneFinset_iff hr8).mpr hL_other⟩, ?_⟩)
  rw [← (isClosed_delPezzoLine hr8 hgp L_other).closure_eq, mem_closure_iff_nhds]
  intro U hU
  let ch := framedBlowupChartMap pts i g hg false
  have hopen : IsOpen (Subtype.val '' (ch ⁻¹' interior U)) :=
    (framedChartDomain pts i g false).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (isOpen_interior.preimage (contMDiff_framedBlowupChartMap pts i g hg false).continuous)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0
    ⟨w₀, mem_interior_iff_mem_nhds.mpr (by simpa [ch, hw₀] using hU), hw_vec⟩
  let t : ℂ := ((ε / 2 : ℝ) : ℂ)
  have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
  have hdist : dist (![t, 0] : ℂ²) 0 < ε := by
    rw [dist_pi_lt_iff hε]; intro m; fin_cases m
    · change dist t 0 < ε
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    · simpa using hε
  obtain ⟨w, hwU, hw_eq⟩ := hball hdist
  have hw_0 : w.1 0 = t := by simpa using congrFun hw_eq 0
  have hw_1 : w.1 1 = 0 := by simpa using congrFun hw_eq 1
  refine ⟨ch w, interior_subset hwU,
    (hmem_union w (hw_0.symm ▸ ht0) hw_1).resolve_left fun hE ↦ ?_⟩
  rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff,
    blowdown_framedBlowupChartMap_eq_center_iff hg false w] at hE
  exact ht0 (hw_0 ▸ hE)

private lemma exists_adaptedLineChart_framed {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp (delPezzoExceptional r i))
    (w₀ : framedChartDomain pts i g j)
    (hw₀ : framedBlowupChartMap pts i g hg j w₀ = x)
    (Φ : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ²) (hΦ_eq : Φ 0 = w₀.1)
    (hcoord : ∀ w : ℂ², (if j then w 1 else w 0) = 0 ↔ (Φ.symm w) 0 = 0)
    {P : ℂ² → Prop} (hP_open : IsOpen {z | P z}) (hP0 : P 0) :
    ∃ (φ : AdaptedLineChart hr8 hgp (delPezzoExceptional r i) x)
      (hUV : ∀ z : Complex.polydiscOpens φ.ε, Φ z.1 ∈ framedChartDomain pts i g j),
      (∀ z : Complex.polydiscOpens φ.ε,
        φ.toFun z = framedBlowupChartMap pts i g hg j ⟨Φ z.1, hUV z⟩) ∧
      (∀ z : Complex.polydiscOpens φ.ε, P z.1) := by
  have hΦ0 : Φ 0 ∈ framedChartDomain pts i g j := hΦ_eq ▸ w₀.2
  have hx0 : framedBlowupChartMap pts i g hg j ⟨Φ 0, hΦ0⟩ = x := by
    rw [show (⟨Φ 0, hΦ0⟩ : framedChartDomain pts i g j) = w₀ from Subtype.ext hΦ_eq, hw₀]
  have hline : ∀ w : framedChartDomain pts i g j,
      framedBlowupChartMap pts i g hg j w ∈
        delPezzoLine hr8 hgp (delPezzoExceptional r i) ↔ (Φ.symm w.1) 0 = 0 := fun w ↦ by
    rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff,
      blowdown_framedBlowupChartMap_eq_center_iff hg j w, hcoord w.1]
  exact mkAdaptedLineChartOfChart hr8 (isDelPezzoMinusOne_exceptional r i) hx
    (contMDiff_framedBlowupChartMap pts i g hg j)
    (isOpenEmbedding_framedBlowupChartMap pts i g hg j)
    (isLocalDiffeomorph_framedBlowupChartMap pts i g hg j)
    Φ hΦ0 hx0 hline hP_open hP0

private lemma isOpenEmbedding_affineChart_symm (i : Fin 3) :
    Topology.IsOpenEmbedding (Projectivization.affineChart (K := ℂ) i).symm := by
  let e := Projectivization.affineOpenPartialHomeomorph (K := ℂ) i
  have hcoe : ⇑e.symm = (Projectivization.affineChart (K := ℂ) i).symm :=
    Projectivization.coe_affineOpenPartialHomeomorph_symm i
  have htgt : e.target = Set.univ := (congrArg PartialEquiv.target
    (Projectivization.affineOpenPartialHomeomorph_toPartialEquiv i)).trans
    (Projectivization.affineChart_target i)
  let f : ℂ² ≃ₜ e.source :=
    { toFun := fun w ↦ ⟨e.symm w, e.map_target (htgt ▸ Set.mem_univ w)⟩
      invFun := fun y ↦ e y.1
      left_inv := fun w ↦ e.right_inv (htgt ▸ Set.mem_univ w)
      right_inv := fun y ↦ Subtype.ext (e.left_inv y.2)
      continuous_toFun :=
        Continuous.subtype_mk (hcoe ▸ Projectivization.continuous_affineChart_symm i) _
      continuous_invFun := e.continuousOn.domRestrict }
  have hemb : Topology.IsOpenEmbedding (fun w : ℂ² ↦ e.symm w) :=
    e.open_source.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding
  rwa [hcoe] at hemb

private lemma isLocalDiffeomorph_affineChart_symm (i : Fin 3) :
    IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω (Projectivization.affineChart (K := ℂ) i).symm := fun w ↦ by
  let e := Projectivization.affineOpenPartialHomeomorph (K := ℂ) i
  have htgt : w ∈ e.target := by
    rw [(congrArg PartialEquiv.target
      (Projectivization.affineOpenPartialHomeomorph_toPartialEquiv i)).trans
      (Projectivization.affineChart_target i)]
    trivial
  have hld := e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (Projectivization.affineOpenPartialHomeomorph_mem_maximalAtlas (I := 𝓘₂) (r := ω) i) htgt
  rwa [Projectivization.coe_affineOpenPartialHomeomorph_symm] at hld

private lemma exists_adaptedLineChart_affineComplement {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ)
    (g : ℂ³ ≃ₗ[ℂ] ℂ³) (i : Fin 3)
    (hxi : Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown ∈
      Projectivization.affineOpen i) (hx_not : x.blowdown ∉ Set.range pts)
    (Φ : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ²)
    (hΦ0 : Φ 0 = Projectivization.affineChart i
      (Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown))
    (hline : ∀ (q : blowupComplementOpens pts) (w : ℂ²),
      Projectivization.map g.toLinearMap g.injective
        ((Projectivization.affineChart i).symm w) = q.1 →
      (liftFromComplement pts q ∈ delPezzoLine hr8 hgp ℓ ↔ (Φ.symm w) 0 = 0))
    {P : ℂ² → Prop} (hP_open : IsOpen {z | P z}) (hP0 : P 0) :
    ∃ (φ : AdaptedLineChart hr8 hgp ℓ x),
      (∀ z : Complex.polydiscOpens φ.ε,
        (φ.toFun z).blowdown = Projectivization.map g.toLinearMap g.injective
          ((Projectivization.affineChart i).symm (Φ z.1))) ∧
        (∀ z : Complex.polydiscOpens φ.ε, P z.1) := by
  let M := Projectivization.mapDiffeomorph g ω
  have hM (y : ℙ²) : M y = Projectivization.map g.toLinearMap g.injective y := by simp [M]
  have hMs (y : ℙ²) : M.symm y = Projectivization.map g.symm.toLinearMap g.symm.injective y := by
    simp [M]
  let ψ : ℂ² → ℙ² := fun w ↦ M ((Projectivization.affineChart i).symm w)
  have hψ_md : ContMDiff 𝓘₂ 𝓘₂ ω ψ :=
    M.contMDiff.comp (Projectivization.contMDiff_affineChart_symm i ω)
  let U : TopologicalSpace.Opens ℂ² :=
    ⟨ψ ⁻¹' (Set.range pts)ᶜ,
      (Set.finite_range pts).isClosed.isOpen_compl.preimage hψ_md.continuous⟩
  let incl : U → blowupComplementOpens pts := fun w ↦ ⟨ψ w.1, w.2⟩
  have hincl_md : ContMDiff 𝓘₂ 𝓘₂ ω incl :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp (hψ_md.comp contMDiff_subtype_val)
  have hincl_ld : IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω incl := fun w ↦ IsLocalDiffeomorphAt.of_comp_left
    ((TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₂) (n := ω) (U := U) w).comp
      (hg := (isLocalDiffeomorph_affineChart_symm i w.1).comp (hg := M.isLocalDiffeomorph _)))
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₂) (n := ω)
      (U := blowupComplementOpens pts) (incl w)) hincl_md.continuous.continuousAt
  have hψΦ0 : ψ (Φ 0) = x.blowdown := by
    rw [hΦ0, ← hMs]; dsimp only [ψ]
    rw [(Projectivization.affineChart i).left_inv
      (by rw [Projectivization.affineChart_source, hMs]; exact hxi), M.apply_symm_apply]
  have hΦ0_mem : Φ 0 ∈ U := by change ψ (Φ 0) ∉ Set.range pts; rw [hψΦ0]; exact hx_not
  have hx0 : liftFromComplement pts (incl ⟨Φ 0, hΦ0_mem⟩) = x := by
    rw [show incl ⟨Φ 0, hΦ0_mem⟩ = ⟨x.blowdown, hx_not⟩ from Subtype.ext hψΦ0,
      liftFromComplement_blowdown]
  obtain ⟨φ, hUV, hφ_eq, hP⟩ := mkAdaptedLineChartOfChart hr8 hℓ hx
    ((contMDiff_liftFromComplement pts).comp hincl_md)
    ((isOpenEmbedding_liftFromComplement pts).comp
      ((blowupComplementOpens pts).isOpen.isOpenEmbedding_subtypeVal.of_comp incl
        ((M.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_affineChart_symm i)).comp
          U.isOpen.isOpenEmbedding_subtypeVal)))
    (fun w ↦ (hincl_ld w).comp (hg := isLocalDiffeomorph_liftFromComplement pts (incl w)))
    Φ hΦ0_mem hx0 (fun w ↦ hline (incl w) w.1 (hM _).symm) hP_open hP0
  refine ⟨φ, fun z ↦ ?_, hP⟩
  rw [hφ_eq z]; change (liftFromComplement pts (incl ⟨Φ z.1, hUV z⟩)).blowdown = _
  rw [blowdown_liftFromComplement]; exact hM _

private lemma not_mem_delPezzoLine_of_smoothLocus {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)}
    (hℓ₂ : IsDelPezzoMinusOne r ℓ₂) (hne : ℓ₂ ≠ ℓ₁) {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ₁) : x ∉ delPezzoLine hr8 hgp ℓ₂ := fun hx2 ↦
  hx.2 (Set.mem_iUnion₂.mpr ⟨ℓ₂, Finset.mem_erase.mpr
    ⟨hne, (mem_delPezzoMinusOneFinset_iff hr8).mpr hℓ₂⟩, hx2⟩)

private lemma not_mem_range_of_smooth_nonExc {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} {ℓ : ℤ × (Fin r → ℤ)} (hℓ : ℓ.1 ≠ 0)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ) :
    x.blowdown ∉ Set.range pts := fun ⟨j, hj⟩ ↦
  not_mem_delPezzoLine_of_smoothLocus hr8 (isDelPezzoMinusOne_exceptional r j)
    (fun h ↦ hℓ (congrArg Prod.fst h).symm) hx
    (by rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff]; exact hj.symm)

private lemma blowdown_eq_of_mem_smoothLocus_exceptional {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} {i : Fin r} {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp (delPezzoExceptional r i)) :
    x.blowdown = pts i := by
  have hx1 := hx.1
  rwa [delPezzoLine_exceptional, mem_exceptionalCurve_iff] at hx1

private lemma liftFromComplement_not_mem_exceptional {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (i : Fin r) (q : blowupComplementOpens pts) :
    liftFromComplement pts q ∉ delPezzoLine hr8 hgp (delPezzoExceptional r i) := by
  rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff, blowdown_liftFromComplement]
  exact fun h ↦ q.2 ⟨i, h.symm⟩

private lemma affineChart_map_symm_blowdown {r : ℕ} {pts : Fin r ↪ ℙ²} (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (x : ComplexPlaneBlowup pts) (i : Fin 3) (j : Fin 2) :
    Projectivization.affineChart i
        (Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown) j =
      g.symm x.blowdown.rep (i.succAbove j) / g.symm x.blowdown.rep i := by
  have hmk : Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown =
      Projectivization.mk ℂ (g.symm x.blowdown.rep)
        (g.symm.map_ne_zero_iff.mpr x.blowdown.rep_ne_zero) := by
    conv_lhs => rw [← x.blowdown.mk_rep, Projectivization.map_mk]
    rfl
  rw [hmk, Projectivization.affineChart_mk]

private lemma stdConicBundleMap_liftFromComplement_affine {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (i : Fin 3)
    {q : blowupComplementOpens pts} {w : ℂ²}
    (hqw : Projectivization.map (stdConicFrame hr3 hgp).toLinearMap
      (stdConicFrame hr3 hgp).injective ((Projectivization.affineChart i).symm w) = q.1)
    {v : ℂ³} (hv : v ≠ 0) (hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0)
    (hveq : Fin.insertNth i (1 : ℂ) w = v) :
    stdConicBundleMap hr3 hgp (liftFromComplement pts q) =
      (OnePoint.equivProjectivization ℂ).symm
        (Projectivization.mk ℂ ![v 2, v 1] fun h0 ↦ hv12.elim
          (fun h1 ↦ h1 (by simpa using congrFun h0 1))
          (fun h2 ↦ h2 (by simpa using congrFun h0 0))) := by
  have hbd : (liftFromComplement pts q).blowdown = Projectivization.mk ℂ
      (stdConicFrame hr3 hgp v) ((stdConicFrame hr3 hgp).map_ne_zero_iff.mpr hv) := by
    rw [blowdown_liftFromComplement, ← hqw, Projectivization.affineChart_symm_apply,
      Projectivization.map_mk]
    congr 1; exact congrArg _ hveq
  exact stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv hv12 hbd

end LocalCharts

/-! ### 4. Standard Conic Bundle Log-Pole Membership and Residues -/

section StandardLogPoles

private lemma local_dlog_decomp_infty_linear {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts} {k : Fin (r - 2)}
    {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts} (φ : AdaptedLineChart hr8 hgp ℓ x)
    (hP : ∀ z : Complex.polydiscOpens φ.ε, 1 - stdConicPunctures hr3 hgp k * z.1 0 ≠ 0)
    (hval : ∀ z : Complex.puncturedPolydiscOpens φ.ε,
      stdConicBundleMap hr3 hgp (φ.toFun ⟨z.1, z.2.1, z.2.2.2⟩) =
        (((z.1 0)⁻¹ : ℂ) : OnePoint ℂ)) :
    ∃ θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε),
      ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
          (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
        φ.contMDiff_restrictPunctured =
        (-1 : ℂ) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  let u : Complex.polydiscOpens φ.ε → ℂ := fun z ↦ 1 - stdConicPunctures hr3 hgp k * z.1 0
  have hu : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω u :=
    contMDiff_const.sub (contMDiff_const.mul (contMDiff_polydiscCoord φ.ε 0))
  refine ⟨Complex.dlogOfNonvanishing hu hP, ?_⟩
  simpa using local_dlog_decomp_of_chart_ratio_one hr3 hr8 (k := k) φ (a := 0) (b := 1)
    hu hP fun z ↦ by
      rw [hval z]; simp only [pow_zero, one_mul, pow_one, u]; congr 1
      field_simp [z.2.2.1]; ring

private lemma stdConicBundle_four_lines_ne {r : ℕ} (hr3 : 3 ≤ r) (k : Fin (r - 2)) :
    let E_node := delPezzoExceptional r ⟨k.1 + 1, by omega⟩
    let L_node := delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
      delPezzoExceptional r ⟨k.1 + 1, by omega⟩
    let E_inf := delPezzoExceptional r ⟨r - 1, by omega⟩
    let L_inf := delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
      delPezzoExceptional r ⟨r - 1, by omega⟩
    E_node ≠ L_node ∧ E_node ≠ E_inf ∧ E_node ≠ L_inf ∧
      L_node ≠ E_inf ∧ L_node ≠ L_inf ∧ E_inf ≠ L_inf := by
  intro E_node L_node E_inf L_inf
  have hne : (⟨k.1 + 1, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  refine ⟨fun h ↦ by simpa [E_node, L_node] using congrArg Prod.fst h,
    fun h ↦ ?_, fun h ↦ by simpa [E_node, L_inf] using congrArg Prod.fst h,
    fun h ↦ by simpa [L_node, E_inf] using congrArg Prod.fst h,
    fun h ↦ ?_, fun h ↦ by simpa [E_inf, L_inf] using congrArg Prod.fst h⟩ <;>
  · have h' := congrFun (congrArg Prod.snd h) ⟨k.1 + 1, by omega⟩
    simp [E_node, L_node, E_inf, L_inf, Pi.single_eq_of_ne hne] at h'

private lemma exists_stdConic_local_logDecomp_generic {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ)
    (hnot_k : ℓ ∉ standardConicDecomp r ⟨k.1 + 1, by omega⟩)
    (hnot_inf : ℓ ∉ standardConicDecomp r ⟨r - 1, by omega⟩)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ) :
    ∃ (φ : AdaptedLineChart hr8 hgp ℓ x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
          (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
        φ.contMDiff_restrictPunctured =
        (0 : ℂ) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  let σ := stdConicPunctures hr3 hgp k
  have hx_not_coe : stdConicBundleMap hr3 hgp x ≠ (σ : OnePoint ℂ) := fun hcoe ↦ by
    rcases (Set.ext_iff.mp (preimage_stdConicBundleMap_coe hr3 hr8 hgp k) x).mp hcoe with hE | hL
    · exact not_mem_delPezzoLine_of_smoothLocus hr8 (isDelPezzoMinusOne_exceptional r _)
        (fun h ↦ hnot_k (by rw [← h]; simp [standardConicDecomp_def])) hx hE
    · exact not_mem_delPezzoLine_of_smoothLocus hr8
        (isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := ⟨k.1 + 1, by omega⟩) (by simp))
        (fun h ↦ hnot_k (by rw [← h]; simp [standardConicDecomp_def])) hx hL
  have hx_not_inf : stdConicBundleMap hr3 hgp x ≠ (∞ : OnePoint ℂ) := fun hinf ↦ by
    rcases (Set.ext_iff.mp (preimage_stdConicBundleMap_infty hr3 hr8 hgp) x).mp hinf with hE | hL
    · exact not_mem_delPezzoLine_of_smoothLocus hr8 (isDelPezzoMinusOne_exceptional r _)
        (fun h ↦ hnot_inf (by rw [← h]; simp [standardConicDecomp_def])) hx hE
    · exact not_mem_delPezzoLine_of_smoothLocus hr8
        (isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := ⟨r - 1, by omega⟩) (by dsimp; omega))
        (fun h ↦ hnot_inf (by rw [← h]; simp [standardConicDecomp_def])) hx hL
  obtain ⟨φ₀⟩ := exists_adaptedLineChart hr3 hr8 hgp hℓ hx
  let good : Set (OnePoint ℂ) := {(σ : OnePoint ℂ)}ᶜ ∩ {(∞ : OnePoint ℂ)}ᶜ
  have hS_open : IsOpen (Subtype.val ''
      ((fun z : Complex.polydiscOpens φ₀.ε ↦ stdConicBundleMap hr3 hgp (φ₀.toFun z)) ⁻¹' good)) :=
    (Complex.polydiscOpens φ₀.ε).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      ((isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl).preimage
        ((contMDiff_stdConicBundleMap hr3 hgp).continuous.comp φ₀.contMDiff.continuous))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.mp hS_open 0 ⟨⟨0, by simp [φ₀.hε]⟩,
    by simp only [Set.mem_preimage, φ₀.map_zero]; exact ⟨hx_not_coe, hx_not_inf⟩, rfl⟩
  let δ := min ε₁ φ₀.ε
  have hδ : 0 < δ := lt_min hε₁ φ₀.hε
  let φ := φ₀.shrink hδ (min_le_right _ _)
  have hφ_good : ∀ z : Complex.polydiscOpens φ.ε,
      stdConicBundleMap hr3 hgp (φ.toFun z) ≠ (σ : OnePoint ℂ) ∧
        stdConicBundleMap hr3 hgp (φ.toFun z) ≠ (∞ : OnePoint ℂ) := fun z ↦ by
    have hzδ : z.1 ∈ Complex.polydiscOpens δ := by simpa [φ] using z.2
    obtain ⟨w, hw, hw_eq⟩ := hball ((Metric.ball_subset_ball (min_le_left _ _))
      (polydiscOpens_subset_ball hδ hzδ))
    have hwe : w = ⟨z.1, hzδ.1.trans_le (min_le_right _ _),
        hzδ.2.trans_le (min_le_right _ _)⟩ := Subtype.ext hw_eq
    rwa [show φ.toFun z = φ₀.toFun w from
      (AdaptedLineChart.shrink_toFun_apply φ₀ hδ (min_le_right _ _) ⟨z.1, hzδ⟩).trans
        (congrArg φ₀.toFun hwe.symm)]
  let u : Complex.polydiscOpens φ.ε → ℂ :=
    fun z ↦ OnePoint.affineChart (stdConicBundleMap hr3 hgp (φ.toFun z)) - σ
  have hu : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω u := fun z ↦
    (contMDiffAt_affineChart_comp ((contMDiff_stdConicBundleMap hr3 hgp).comp φ.contMDiff)
      (hφ_good z).2).sub contMDiffAt_const
  have hleft (z : Complex.polydiscOpens φ.ε) :
      ((OnePoint.affineChart (stdConicBundleMap hr3 hgp (φ.toFun z)) : ℂ) : OnePoint ℂ) =
        stdConicBundleMap hr3 hgp (φ.toFun z) := by
    simpa [OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv
      (x := stdConicBundleMap hr3 hgp (φ.toFun z))
      (by simpa [OnePoint.affineChart_source] using (hφ_good z).2)
  have hu_ne : ∀ z : Complex.polydiscOpens φ.ε, u z ≠ 0 := fun z hz ↦
    (hφ_good z).1 (by have h := hleft z; rw [sub_eq_zero.mp hz] at h; exact h.symm)
  refine ⟨φ, Complex.dlogOfNonvanishing hu hu_ne, ?_⟩
  simpa using local_dlog_decomp_of_chart_ratio_one hr3 hr8 (k := k) φ (a := 0) (b := 0)
    hu hu_ne fun z ↦ by
      simp only [pow_zero, one_mul, div_one, u]; dsimp only [σ]
      rw [add_sub_cancel]; exact (hleft ⟨z.1, z.2.1, z.2.2.2⟩).symm

private lemma exists_stdConic_local_logDecomp_node_exc {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp (delPezzoExceptional r ⟨k.1 + 1, by omega⟩)) :
    ∃ (φ : AdaptedLineChart hr8 hgp (delPezzoExceptional r ⟨k.1 + 1, by omega⟩) x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
          (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
        φ.contMDiff_restrictPunctured =
        (1 : ℂ) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  -- Step 1: Locate `x` in one of the two framed blow-up charts centered at `pts (k + 1)`.
  let i : Fin r := ⟨k.1 + 1, by omega⟩
  let g := stdConicNodeFrame hr3 hgp k
  let hg := isCenteredFrameAt_stdConicNodeFrame hr3 hgp k
  let b := stdConicNodeScale hr3 hgp k
  have hb : b ≠ 0 := stdConicNodeScale_ne_zero hr3 hgp k
  have hx_bd : x.blowdown = pts i := blowdown_eq_of_mem_smoothLocus_exceptional hr8 hx
  obtain ⟨j, w₀, hw₀⟩ := mem_range_framedBlowupChartMap_of_blowdown_eq pts i g hg hx_bd
  -- Step 2: Construct an adapted chart and compute the local ratio in each blow-up chart.
  cases j with
  | false =>
    have hw₀_0 : w₀.1 0 = 0 := by
      rw [← hw₀] at hx_bd; exact (blowdown_framedBlowupChartMap_eq_center_iff hg false w₀).mp hx_bd
    have hw₀_1 : w₀.1 1 ≠ 0 := by
      refine framedBlowupChartMap_false_second_ne_zero hr8 i g hg
        (isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := i) (by simp [i]))
        (stdConicBundle_four_lines_ne hr3 k).1.symm hx w₀ hw₀ hw₀_0 fun w _ hw1 ↦ ?_
      refine (preimage_stdConicBundleMap_coe hr3 hr8 hgp k).subset ?_
      have hmem : stdConicBundleMap hr3 hgp (framedBlowupChartMap pts ⟨k.1 + 1, by omega⟩
          (stdConicNodeFrame hr3 hgp k) (isCenteredFrameAt_stdConicNodeFrame hr3 hgp k)
          false w) = ((stdConicPunctures hr3 hgp k : ℂ) : OnePoint ℂ) := by
        rw [stdConicBundleMap_framedBlowupChartMap_node_false hr3 hgp k w, hw1]; simp
      exact hmem
    let Φ := shiftDiffeomorph 0 (w₀.1 1)
    have hP_open : IsOpen {z : ℂ² | w₀.1 1 + z 1 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_apply 1))
    obtain ⟨φ, _, hφ_eq, hP⟩ := exists_adaptedLineChart_framed hr8 i g hg false hx w₀ hw₀
      Φ (by rw [shiftDiffeomorph_apply]; ext m; fin_cases m <;> simp [hw₀_0])
      (fun w ↦ by simp [Φ, shiftDiffeomorph_symm_apply]) hP_open (by simpa using hw₀_1)
    let u : Complex.polydiscOpens φ.ε → ℂ := fun z ↦ (w₀.1 1 + z.1 1) / b
    have hu : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω u :=
      (contMDiff_const.add (contMDiff_polydiscCoord φ.ε 1)).div_const b
    have hu_ne : ∀ z, u z ≠ 0 := fun z ↦ div_ne_zero (hP z) hb
    refine ⟨φ, Complex.dlogOfNonvanishing hu hu_ne, ?_⟩
    simpa using local_dlog_decomp_of_chart_ratio_one hr3 hr8 (k := k) φ (a := 1) (b := 0)
      hu hu_ne fun z ↦ by
        rw [hφ_eq ⟨z.1, z.2.1, z.2.2.2⟩, stdConicBundleMap_framedBlowupChartMap_node_false]
        simp only [Φ, shiftDiffeomorph_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          pow_one, pow_zero, div_one, u]
        congr 1; ring
  | true =>
    have hw₀_1 : w₀.1 1 = 0 := by
      rw [← hw₀] at hx_bd; exact (blowdown_framedBlowupChartMap_eq_center_iff hg true w₀).mp hx_bd
    let Φ := swapShiftDiffeomorph (w₀.1 0) 0
    obtain ⟨φ, _, hφ_eq, _⟩ := exists_adaptedLineChart_framed hr8 i g hg true hx w₀ hw₀
      Φ (by rw [swapShiftDiffeomorph_apply]; ext m; fin_cases m <;> simp [hw₀_1])
      (fun w ↦ by simp [Φ, swapShiftDiffeomorph_symm_apply]) isOpen_univ trivial
    refine ⟨φ, 0, local_dlog_decomp_of_chart_const hr3 hr8 (k := k) φ (inv_ne_zero hb) fun z ↦ ?_⟩
    rw [hφ_eq ⟨z.1, z.2.1, z.2.2.2⟩, stdConicBundleMap_framedBlowupChartMap_node_true]
    simp only [Φ, swapShiftDiffeomorph_apply, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
    congr 1

private lemma exists_stdConic_local_logDecomp_node_line {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp
      (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
        delPezzoExceptional r ⟨k.1 + 1, by omega⟩)) :
    ∃ (φ : AdaptedLineChart hr8 hgp
        (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
          delPezzoExceptional r ⟨k.1 + 1, by omega⟩) x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
          (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
        φ.contMDiff_restrictPunctured =
        (1 : ℂ) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  -- Step 1: Verify `x` lies in the affine chart `affineOpen 1` for `stdConicFrame` with `w₀ 1 = σ`.
  let L_node := delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
    delPezzoExceptional r ⟨k.1 + 1, by omega⟩
  have hL_m1 := isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := ⟨k.1 + 1, by omega⟩) (by simp)
  have hx_not := not_mem_range_of_smooth_nonExc hr8 (by simp) hx
  let g := stdConicFrame hr3 hgp
  have hv1 : g.symm x.blowdown.rep 1 ≠ 0 := fun h0 ↦ by
    have hmem := stdConicBundleMap_of_blowdown_ne_zero_of_eq_zero hr3 hgp
      (fun h ↦ hx_not ⟨⟨0, by omega⟩, h.symm⟩) h0
    rw [← Set.mem_singleton_iff, ← Set.mem_preimage,
      preimage_stdConicBundleMap_infty hr3 hr8 hgp] at hmem
    have hne4 := stdConicBundle_four_lines_ne hr3 k
    rcases hmem with hE | hL
    · exact not_mem_delPezzoLine_of_smoothLocus hr8 (isDelPezzoMinusOne_exceptional r _)
        hne4.2.2.2.1.symm hx hE
    · exact not_mem_delPezzoLine_of_smoothLocus hr8
        (isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := ⟨r - 1, by omega⟩) (by dsimp; omega))
        hne4.2.2.2.2.1.symm hx hL
  have hxi : Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown ∈
      Projectivization.affineOpen 1 := by
    rw [← x.blowdown.mk_rep, Projectivization.map_mk, Projectivization.mk_mem_affineOpen_iff]
    exact hv1
  let σ := stdConicPunctures hr3 hgp k
  let w₀ := Projectivization.affineChart 1
    (Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown)
  have hw₀_1 : w₀ 1 = σ := by
    have hx_coe : stdConicBundleMap hr3 hgp x = (σ : OnePoint ℂ) :=
      (preimage_stdConicBundleMap_coe hr3 hr8 hgp k).symm.subset (Or.inr hx.1)
    have hratio : g.symm x.blowdown.rep 2 / g.symm x.blowdown.rep 1 = σ :=
      OnePoint.coe_injective
        ((stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero hr3 hgp hv1).symm.trans hx_coe)
    simpa [Fin.succAbove] using (affineChart_map_symm_blowdown g x 1 1).trans hratio
  -- Step 2: Lift the shifted affine chart and apply the linear logarithmic decomposition.
  let Φ := swapShiftDiffeomorph (w₀ 0) σ
  have hΦ0 : Φ 0 = w₀ := by
    rw [swapShiftDiffeomorph_apply]; ext m; fin_cases m <;> simp [hw₀_1]
  have hstd_on (q : blowupComplementOpens pts) (w : ℂ²)
      (hqw : Projectivization.map g.toLinearMap g.injective
        ((Projectivization.affineChart 1).symm w) = q.1) :
      stdConicBundleMap hr3 hgp (liftFromComplement pts q) = (w 1 : OnePoint ℂ) := by
    rw [stdConicBundleMap_liftFromComplement_affine hr3 hgp 1 hqw (v := ![w 0, 1, w 1])
      (by simp) (Or.inl one_ne_zero) (by ext m; fin_cases m <;> rfl)]
    apply (OnePoint.equivProjectivization ℂ).injective
    rw [Equiv.apply_symm_apply, OnePoint.equivProjectivization_apply_coe]; simp
  have hline (q : blowupComplementOpens pts) (w : ℂ²)
      (hqw : Projectivization.map g.toLinearMap g.injective
        ((Projectivization.affineChart 1).symm w) = q.1) :
      liftFromComplement pts q ∈ delPezzoLine hr8 hgp L_node ↔ (Φ.symm w) 0 = 0 := by
    have hnot_E := liftFromComplement_not_mem_exceptional hr8 hgp ⟨k.1 + 1, by omega⟩ q
    have hpre := Set.ext_iff.mp (preimage_stdConicBundleMap_coe hr3 hr8 hgp k)
      (liftFromComplement pts q)
    rw [Set.mem_preimage, Set.mem_singleton_iff, hstd_on q w hqw, OnePoint.coe_eq_coe] at hpre
    simp only [Set.mem_union, hnot_E, false_or] at hpre
    rw [← hpre, swapShiftDiffeomorph_symm_apply]; simp [σ, sub_eq_zero]
  obtain ⟨φ, hφ_bd, _⟩ := exists_adaptedLineChart_affineComplement hr8 hgp hL_m1 hx g 1 hxi hx_not
    Φ hΦ0 hline isOpen_univ trivial
  refine ⟨φ, 0, local_dlog_decomp_of_chart_const hr3 hr8 (k := k) φ one_ne_zero fun z ↦ ?_⟩
  have hnot_z := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp
    ((φ.mem_complement_iff ⟨z.1, z.2.1, z.2.2.2⟩).mpr z.2.2.1)
  rw [← liftFromComplement_blowdown hnot_z, hstd_on ⟨_, hnot_z⟩ (Φ z.1)
    (hφ_bd ⟨z.1, z.2.1, z.2.2.2⟩).symm, swapShiftDiffeomorph_apply]
  simp [σ]

private lemma exists_stdConic_local_logDecomp_infty_exc {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp (delPezzoExceptional r ⟨r - 1, by omega⟩)) :
    ∃ (φ : AdaptedLineChart hr8 hgp (delPezzoExceptional r ⟨r - 1, by omega⟩) x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
          (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
        φ.contMDiff_restrictPunctured =
        (-1 : ℂ) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  -- Step 1: Locate `x` in one of the two framed blow-up charts centered at `pts (r - 1)`.
  let i : Fin r := ⟨r - 1, by omega⟩
  let g := stdConicInftyFrame hr3 hgp
  let hg := isCenteredFrameAt_stdConicInftyFrame hr3 hgp
  let σ := stdConicPunctures hr3 hgp k
  have hx_bd : x.blowdown = pts i := blowdown_eq_of_mem_smoothLocus_exceptional hr8 hx
  obtain ⟨j, w₀, hw₀⟩ := mem_range_framedBlowupChartMap_of_blowdown_eq pts i g hg hx_bd
  -- Step 2: Construct an adapted chart and compute the local pole of order `-1` in each chart.
  cases j with
  | false =>
    have hw₀_0 : w₀.1 0 = 0 := by
      rw [← hw₀] at hx_bd; exact (blowdown_framedBlowupChartMap_eq_center_iff hg false w₀).mp hx_bd
    have hw₀_1 : w₀.1 1 ≠ 0 := by
      refine framedBlowupChartMap_false_second_ne_zero hr8 i g hg
        (isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := i) (by dsimp [i]; omega))
        (stdConicBundle_four_lines_ne hr3 k).2.2.2.2.2.symm hx w₀ hw₀ hw₀_0 fun w _ hw1 ↦ ?_
      exact (preimage_stdConicBundleMap_infty hr3 hr8 hgp).subset
        (stdConicBundleMap_framedBlowupChartMap_infty_false_of_eq_zero hr3 hgp w
          (by rw [hw1, mul_zero]))
    let Φ := shiftDiffeomorph 0 (w₀.1 1)
    have hP_open : IsOpen {z : ℂ² | w₀.1 1 + z 1 ≠ 0 ∧ 1 - σ * (z 0 * (w₀.1 1 + z 1)) ≠ 0} :=
      (isOpen_ne.preimage (continuous_const.add (continuous_apply 1))).inter
        (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul
          ((continuous_apply 0).mul (continuous_const.add (continuous_apply 1))))))
    obtain ⟨φ, _, hφ_eq, hP⟩ := exists_adaptedLineChart_framed hr8 i g hg false hx w₀ hw₀
      Φ (by rw [shiftDiffeomorph_apply]; ext m; fin_cases m <;> simp [hw₀_0])
      (fun w ↦ by simp [Φ, shiftDiffeomorph_symm_apply]) hP_open ⟨by simpa using hw₀_1, by simp⟩
    let u : Complex.polydiscOpens φ.ε → ℂ := fun z ↦ 1 - σ * (z.1 0 * (w₀.1 1 + z.1 1))
    have hu : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω u := contMDiff_const.sub (contMDiff_const.mul
      ((contMDiff_polydiscCoord φ.ε 0).mul (contMDiff_const.add (contMDiff_polydiscCoord φ.ε 1))))
    have hv : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω (fun z : Complex.polydiscOpens φ.ε ↦ w₀.1 1 + z.1 1) :=
      contMDiff_const.add (contMDiff_polydiscCoord φ.ε 1)
    refine ⟨φ, Complex.dlogOfNonvanishing hu (fun z ↦ (hP z).2) -
        Complex.dlogOfNonvanishing hv (fun z ↦ (hP z).1), ?_⟩
    simpa using local_dlog_decomp_of_chart_ratio hr3 hr8 (k := k) φ (a := 0) (b := 1)
      hu (fun z ↦ (hP z).2) hv (fun z ↦ (hP z).1) fun z ↦ by
        have hne_mul : z.1 0 * (w₀.1 1 + z.1 1) ≠ 0 :=
          mul_ne_zero z.2.2.1 (hP ⟨z.1, z.2.1, z.2.2.2⟩).1
        rw [hφ_eq ⟨z.1, z.2.1, z.2.2.2⟩,
          stdConicBundleMap_framedBlowupChartMap_infty_false_of_ne_zero hr3 hgp _
            (by simpa [Φ, shiftDiffeomorph_apply] using hne_mul)]
        simp only [Φ, shiftDiffeomorph_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_add, pow_zero, one_mul, pow_one, u]
        congr 1; rw [div_eq_mul_inv, sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hne_mul,
          mul_one, add_sub_cancel]
  | true =>
    have hw₀_1 : w₀.1 1 = 0 := by
      rw [← hw₀] at hx_bd; exact (blowdown_framedBlowupChartMap_eq_center_iff hg true w₀).mp hx_bd
    let Φ := swapShiftDiffeomorph (w₀.1 0) 0
    have hP_open : IsOpen {z : ℂ² | 1 - σ * z 0 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul (continuous_apply 0)))
    obtain ⟨φ, _, hφ_eq, hP⟩ := exists_adaptedLineChart_framed hr8 i g hg true hx w₀ hw₀
      Φ (by rw [swapShiftDiffeomorph_apply]; ext m; fin_cases m <;> simp [hw₀_1])
      (fun w ↦ by simp [Φ, swapShiftDiffeomorph_symm_apply]) hP_open (by simp)
    obtain ⟨θ, hθ⟩ := local_dlog_decomp_infty_linear hr3 hr8 (k := k) φ hP fun z ↦ by
      rw [hφ_eq ⟨z.1, z.2.1, z.2.2.2⟩,
        stdConicBundleMap_framedBlowupChartMap_infty_true_of_ne_zero hr3 hgp _
          (by simpa [Φ, swapShiftDiffeomorph_apply] using z.2.2.1)]
      simp [Φ, swapShiftDiffeomorph_apply]
    exact ⟨φ, θ, hθ⟩

private lemma exists_stdConic_local_logDecomp_infty_line {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp
      (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
        delPezzoExceptional r ⟨r - 1, by omega⟩)) :
    ∃ (φ : AdaptedLineChart hr8 hgp
        (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
          delPezzoExceptional r ⟨r - 1, by omega⟩) x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
          (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
        φ.contMDiff_restrictPunctured =
        (-1 : ℂ) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  -- Step 1: Verify `x` lies in `affineOpen 2` for `stdConicFrame` with `w₀ 1 = 0`.
  let L_inf := delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
    delPezzoExceptional r ⟨r - 1, by omega⟩
  have hL_m1 := isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (j := ⟨r - 1, by omega⟩)
    (by dsimp; omega)
  have hx_not := not_mem_range_of_smooth_nonExc hr8 (by simp) hx
  let g := stdConicFrame hr3 hgp
  have hx_inf : stdConicBundleMap hr3 hgp x = (∞ : OnePoint ℂ) :=
    (preimage_stdConicBundleMap_infty hr3 hr8 hgp).symm.subset (Or.inr hx.1)
  have hv1 : g.symm x.blowdown.rep 1 = 0 := by
    by_contra h1
    exact OnePoint.infty_ne_coe _
      (hx_inf.symm.trans (stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero hr3 hgp h1))
  have hv2 : g.symm x.blowdown.rep 2 ≠ 0 := fun h2 ↦ hx_not ⟨⟨0, by omega⟩, by
    rw [eq_comm, ← x.blowdown.mk_rep,
      ← (isCenteredFrameAt_def _ _).mp (isCenteredFrameAt_stdConicFrame hr3 hgp),
      Projectivization.mk_eq_mk_iff']
    refine ⟨g.symm x.blowdown.rep 0, ?_⟩
    rw [← map_smul, show g.symm x.blowdown.rep 0 • (![1, 0, 0] : ℂ³) = g.symm x.blowdown.rep from
      by ext m; fin_cases m <;> simp [hv1, h2], g.apply_symm_apply]⟩
  have hxi : Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown ∈
      Projectivization.affineOpen 2 := by
    rw [← x.blowdown.mk_rep, Projectivization.map_mk, Projectivization.mk_mem_affineOpen_iff]
    exact hv2
  let w₀ := Projectivization.affineChart 2
    (Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown)
  have hw₀_1 : w₀ 1 = 0 := by
    simpa [Fin.succAbove, hv1] using affineChart_map_symm_blowdown g x 2 1
  -- Step 2: Lift the shifted affine chart and deduce the `-1` residue from `z₀⁻¹`.
  let σ := stdConicPunctures hr3 hgp k
  let Φ := swapShiftDiffeomorph (w₀ 0) 0
  have hΦ0 : Φ 0 = w₀ := by
    rw [swapShiftDiffeomorph_apply]; ext m; fin_cases m <;> simp [hw₀_1]
  have hstd_on (q : blowupComplementOpens pts) (w : ℂ²)
      (hqw : Projectivization.map g.toLinearMap g.injective
        ((Projectivization.affineChart 2).symm w) = q.1) :
      stdConicBundleMap hr3 hgp (liftFromComplement pts q) =
        if w 1 = 0 then (∞ : OnePoint ℂ) else (((w 1)⁻¹ : ℂ) : OnePoint ℂ) := by
    rw [stdConicBundleMap_liftFromComplement_affine hr3 hgp 2 hqw (v := ![w 0, w 1, 1])
      (by simp) (Or.inr (by simp)) (by ext m; fin_cases m <;> rfl)]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    apply (OnePoint.equivProjectivization ℂ).injective
    split_ifs with hw1
    · rw [show Projectivization.mk ℂ ![(1 : ℂ), w 1] _ = Projectivization.mk ℂ ![(1 : ℂ), 0]
        (by simp) from by simp [hw1], Equiv.apply_symm_apply,
        OnePoint.equivProjectivization_apply_infinity]
    · rw [Equiv.apply_symm_apply, OnePoint.equivProjectivization_apply_coe,
        Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (w 1) hw1, funext fun m ↦ by fin_cases m <;> simp [mul_inv_cancel₀ hw1]⟩
  have hline (q : blowupComplementOpens pts) (w : ℂ²)
      (hqw : Projectivization.map g.toLinearMap g.injective
        ((Projectivization.affineChart 2).symm w) = q.1) :
      liftFromComplement pts q ∈ delPezzoLine hr8 hgp L_inf ↔ (Φ.symm w) 0 = 0 := by
    have hnot_E := liftFromComplement_not_mem_exceptional hr8 hgp ⟨r - 1, by omega⟩ q
    have hpre := Set.ext_iff.mp (preimage_stdConicBundleMap_infty hr3 hr8 hgp)
      (liftFromComplement pts q)
    rw [Set.mem_preimage, Set.mem_singleton_iff, hstd_on q w hqw] at hpre
    simp only [Set.mem_union, hnot_E, false_or] at hpre
    rw [← hpre, swapShiftDiffeomorph_symm_apply]; simp only [Matrix.cons_val_zero, sub_zero]
    exact ⟨fun hite ↦ by_contra fun hne ↦ OnePoint.infty_ne_coe _
        ((ite_eq_right_iff.mpr fun h ↦ (hne h).elim) ▸ hite).symm,
      fun hw1 ↦ ite_eq_left_iff.mpr fun h ↦ (h hw1).elim⟩
  have hP_open : IsOpen {z : ℂ² | 1 - σ * z 0 ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul (continuous_apply 0)))
  obtain ⟨φ, hφ_bd, hP⟩ := exists_adaptedLineChart_affineComplement hr8 hgp hL_m1 hx g 2 hxi hx_not
    Φ hΦ0 hline hP_open (by simp)
  obtain ⟨θ, hθ⟩ := local_dlog_decomp_infty_linear hr3 hr8 (k := k) φ hP fun z ↦ by
    have hnot_z := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp
      ((φ.mem_complement_iff ⟨z.1, z.2.1, z.2.2.2⟩).mpr z.2.2.1)
    rw [← liftFromComplement_blowdown hnot_z, hstd_on ⟨_, hnot_z⟩ (Φ z.1)
      (hφ_bd ⟨z.1, z.2.1, z.2.2.2⟩).symm, swapShiftDiffeomorph_apply]
    have hne0 : (![w₀ 0 + z.1 1, 0 + z.1 0] : ℂ²) 1 ≠ 0 := by simpa using z.2.2.1
    rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]; simp
  exact ⟨φ, θ, hθ⟩

private lemma exists_stdConic_local_logDecomp {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ) :
    ∃ (φ : AdaptedLineChart hr8 hgp ℓ x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      ((Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
          (contMDiff_stdConicMapOnComplement hr3 hr8 hgp)).pullback
        φ.contMDiff_restrictPunctured =
        ((if ℓ ∈ standardConicDecomp r ⟨k.1 + 1, by omega⟩ then (1 : ℂ) else 0) -
          (if ℓ ∈ standardConicDecomp r ⟨r - 1, by omega⟩ then (1 : ℂ) else 0)) •
          Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  have hne4 := stdConicBundle_four_lines_ne hr3 k
  by_cases h1 : ℓ = delPezzoExceptional r ⟨k.1 + 1, by omega⟩
  · subst h1; simpa [standardConicDecomp_def, hne4.2.1, hne4.2.2.1] using
      exists_stdConic_local_logDecomp_node_exc hr3 hr8 hgp k hx
  · by_cases h2 : ℓ = delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
        delPezzoExceptional r ⟨k.1 + 1, by omega⟩
    · subst h2; simpa [standardConicDecomp_def, hne4.2.2.2.1, hne4.2.2.2.2.1] using
        exists_stdConic_local_logDecomp_node_line hr3 hr8 hgp k hx
    · by_cases h3 : ℓ = delPezzoExceptional r ⟨r - 1, by omega⟩
      · subst h3; simpa [standardConicDecomp_def, hne4.2.1.symm, hne4.2.2.2.1.symm] using
          exists_stdConic_local_logDecomp_infty_exc hr3 hr8 hgp k hx
      · by_cases h4 : ℓ = delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
            delPezzoExceptional r ⟨r - 1, by omega⟩
        · subst h4; simpa [standardConicDecomp_def, hne4.2.2.1.symm, hne4.2.2.2.2.1.symm] using
            exists_stdConic_local_logDecomp_infty_line hr3 hr8 hgp k hx
        · have hnot_k : ℓ ∉ standardConicDecomp r ⟨k.1 + 1, by omega⟩ := by
            rw [standardConicDecomp_def, Sym2.mem_iff]; exact not_or.mpr ⟨h1, h2⟩
          have hnot_inf : ℓ ∉ standardConicDecomp r ⟨r - 1, by omega⟩ := by
            rw [standardConicDecomp_def, Sym2.mem_iff]; exact not_or.mpr ⟨h3, h4⟩
          simp only [hnot_k, hnot_inf, ↓reduceIte, sub_self]
          exact exists_stdConic_local_logDecomp_generic hr3 hr8 hgp k hℓ hnot_k hnot_inf hx

/-- For the standard conic bundle $\phi_{H - E_0}|_{Y_r}$ ($3 \le r \le 8$) and any puncture index
$k \in \mathrm{Fin}\,(r - 2)$, the pullback of $dz / (z - \sigma_k)$ belongs to
`DelPezzoLogFormSpace hr3 hr8 hgp`. -/
theorem dlogOnPuncturedPlane_pullback_stdConicMapOnComplement_mem {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (k : Fin (r - 2)) :
    (Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
        (contMDiff_stdConicMapOnComplement hr3 hr8 hgp) ∈
      DelPezzoLogFormSpace hr3 hr8 hgp := by
  rw [mem_delPezzoLogFormSpace_iff, hasLogarithmicPolesAlongLines_def]
  refine ⟨Complex.isClosedForm_pullback_of_finrank_le_one (by simp) _ _, fun ℓ hℓ x hx ↦ ?_⟩
  obtain ⟨φ, θ, hdec⟩ := exists_stdConic_local_logDecomp hr3 hr8 hgp k hℓ hx
  exact ⟨φ, _, θ, hdec⟩

/-- Exact Poincaré residue formula for the standard conic bundle logarithmic pullback: along every
$(-1)$-line $\ell \in \mathcal{E}(r)$, the residue equals $+1$ on the $k$-th reducible fiber, $-1$
on the fiber over $\infty$, and $0$ on all remaining lines. -/
theorem delPezzoPoincareResidue_dlog_stdConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    (ℓ : delPezzoMinusOneFinset r) :
    delPezzoPoincareResidue hr3 hr8 hgp
        ⟨(Complex.dlogOnPuncturedPlane (stdConicPunctures hr3 hgp) k).pullback
            (contMDiff_stdConicMapOnComplement hr3 hr8 hgp),
          dlogOnPuncturedPlane_pullback_stdConicMapOnComplement_mem hr3 hr8 hgp k⟩ ℓ =
      (if ℓ.1 ∈ standardConicDecomp r ⟨k.1 + 1, by omega⟩ then (1 : ℂ) else 0) -
        (if ℓ.1 ∈ standardConicDecomp r ⟨r - 1, by omega⟩ then (1 : ℂ) else 0) := by
  have hℓ := (mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2
  obtain ⟨x, hx⟩ := nonempty_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ
  obtain ⟨φ, θ, hdec⟩ := exists_stdConic_local_logDecomp hr3 hr8 hgp k hℓ hx
  exact delPezzoPoincareResidue_eq_of_adaptedLineChart hr3 hr8 hgp _ ℓ hx φ _ θ hdec

end StandardLogPoles

/-! ### 5. General Conic Bundle Pullbacks and Integral Residues -/

section GeneralLogPoles

private lemma dlog_pullback_delPezzoConic_eq_transport {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (C : delPezzoConicFinset r) (k : Fin (r - 2)) :
    let w := delPezzoConicWeylWord hr3 hr8 C
    ((Complex.dlogOnPuncturedPlane
          (stdConicPunctures hr3 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)) k).pullback
        (contMDiff_stdConicMapOnComplement hr3 hr8
          (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w))).pullback
      (weylWordLineComplementEquiv hr8 hgp w).contMDiff =
    (Complex.dlogOnPuncturedPlane (delPezzoConicPunctures hr3 hr8 hgp C) k).pullback
      (contMDiff_delPezzoConicMapOnComplement hr3 hr8 hgp C) := by
  intro w
  rw [← Complex.HolomorphicOneForm.pullback_comp
    (weylWordLineComplementEquiv hr8 hgp w).contMDiff
    (contMDiff_stdConicMapOnComplement hr3 hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w))]
  refine pullback_fun_congr' _ (contMDiff_delPezzoConicMapOnComplement hr3 hr8 hgp C) ?_ _
  ext y; exact (val_delPezzoConicMapOnComplement_eq_stdConicMapOnComplement hr3 hr8 hgp C y).symm

/-- For every conic bundle class $C \in \mathcal{C}(r)$ ($3 \le r \le 8$) and every finite
puncture index $k \in \mathrm{Fin}\,(r - 2)$, the pullback
$(\phi_C|_{Y_r})^*(dz / (z - \sigma_{C, k}))$ belongs to `DelPezzoLogFormSpace hr3 hr8 hgp`. -/
theorem dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (C : delPezzoConicFinset r) (k : Fin (r - 2)) :
    (Complex.dlogOnPuncturedPlane (delPezzoConicPunctures hr3 hr8 hgp C) k).pullback
        (contMDiff_delPezzoConicMapOnComplement hr3 hr8 hgp C) ∈
      DelPezzoLogFormSpace hr3 hr8 hgp := by
  let w := delPezzoConicWeylWord hr3 hr8 C
  exact (dlog_pullback_delPezzoConic_eq_transport hr3 hr8 hgp C k) ▸
    pullback_weylWordLineComplementEquiv_mem_delPezzoLogFormSpace hr3 hr8 hgp w
      (dlogOnPuncturedPlane_pullback_stdConicMapOnComplement_mem hr3 hr8
        (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) k)

/-- **Poincaré residue formula for conic bundle logarithmic pullbacks**: for every $C \in
\mathcal{C}(r)$ ($3 \le r \le 8$), $k \in \mathrm{Fin}\,(r - 2)$, and $\ell \in \mathcal{E}(r)$,
the Poincaré residue of $(\phi_C|_{Y_r})^*(dz / (z - \sigma_{C, k}))$ along $L(\ell)$ equals
$\mathbf{1}_{f_{C, k}}(\ell) - \mathbf{1}_{f_{C, r - 2}}(\ell)$. -/
theorem delPezzoPoincareResidue_dlog_delPezzoConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (C : delPezzoConicFinset r) (k : Fin (r - 2)) (ℓ : delPezzoMinusOneFinset r) :
    delPezzoPoincareResidue hr3 hr8 hgp
        ⟨(Complex.dlogOnPuncturedPlane (delPezzoConicPunctures hr3 hr8 hgp C) k).pullback
            (contMDiff_delPezzoConicMapOnComplement hr3 hr8 hgp C),
          dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem hr3 hr8 hgp C k⟩ ℓ =
      (if ℓ.1 ∈ delPezzoConicFibers hr3 hr8 C ⟨k.1, by omega⟩ then (1 : ℂ) else 0) -
        (if ℓ.1 ∈ delPezzoConicFibers hr3 hr8 C ⟨r - 2, by omega⟩ then (1 : ℂ) else 0) := by
  let w := delPezzoConicWeylWord hr3 hr8 C
  let hgp' := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
  have hstd := dlogOnPuncturedPlane_pullback_stdConicMapOnComplement_mem hr3 hr8 hgp' k
  have hres := delPezzoPoincareResidue_pullback_weylWordLineComplementEquiv hr3 hr8 hgp w
    ⟨_, hstd⟩ ℓ
  rw [show (⟨_, pullback_weylWordLineComplementEquiv_mem_delPezzoLogFormSpace hr3 hr8 hgp w hstd⟩ :
        DelPezzoLogFormSpace hr3 hr8 hgp) =
      ⟨_, dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem hr3 hr8 hgp C k⟩ from
      Subtype.ext (dlog_pullback_delPezzoConic_eq_transport hr3 hr8 hgp C k),
    delPezzoPoincareResidue_dlog_stdConicMapOnComplement hr3 hr8 hgp' k] at hres
  have hmem_fib (j : Fin (r - 1)) :
      w.eval.1 ℓ.1 ∈ standardConicDecomp r ⟨j.1 + 1, by omega⟩ ↔
        ℓ.1 ∈ delPezzoConicFibers hr3 hr8 C j := by
    change _ ∈ _ ↔ ℓ.1 ∈ (standardConicDecomp r ⟨j.1 + 1, by omega⟩).map w.eval.1.symm
    rw [Sym2.mem_map]
    exact ⟨fun h ↦ ⟨w.eval.1 ℓ.1, h, w.eval.1.symm_apply_apply ℓ.1⟩,
      fun ⟨a, ha, ha_eq⟩ ↦ by rwa [← ha_eq, w.eval.1.apply_symm_apply]⟩
  have hinf := hmem_fib ⟨r - 2, by omega⟩
  rw [show (⟨r - 2 + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    at hinf
  simpa only [hmem_fib ⟨k.1, by omega⟩, hinf] using hres

/-- Every conic bundle logarithmic pullback $(\phi_C|_{Y_r})^*(dz / (z - \sigma_{C, k}))$
($3 \le r \le 8$, $C \in \mathcal{C}(r)$, $k \in \mathrm{Fin}\,(r - 2)$) lies in the integral
logarithmic $1$-form lattice `delPezzoIntegralLogFormSpace hr3 hr8 hgp`. -/
theorem dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem_integral {r : ℕ}
    (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) (k : Fin (r - 2)) :
    (⟨(Complex.dlogOnPuncturedPlane (delPezzoConicPunctures hr3 hr8 hgp C) k).pullback
        (contMDiff_delPezzoConicMapOnComplement hr3 hr8 hgp C),
        dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem hr3 hr8 hgp C k⟩ :
        DelPezzoLogFormSpace hr3 hr8 hgp) ∈
      delPezzoIntegralLogFormSpace hr3 hr8 hgp := by
  rw [mem_delPezzoIntegralLogFormSpace_iff]; intro ℓ
  rw [delPezzoPoincareResidue_dlog_delPezzoConicMapOnComplement hr3 hr8 hgp C k ℓ]
  exact ⟨(if ℓ.1 ∈ delPezzoConicFibers hr3 hr8 C ⟨k.1, by omega⟩ then (1 : ℤ) else 0) -
      (if ℓ.1 ∈ delPezzoConicFibers hr3 hr8 C ⟨r - 2, by omega⟩ then (1 : ℤ) else 0),
    by push_cast; rfl⟩

/-- **Integral Poincaré residue formula for conic bundle logarithmic pullbacks**: the integral
Poincaré residue `delPezzoPoincareResidueInt` of $(\phi_C|_{Y_r})^*(dz / (z - \sigma_{C, k}))$
along every $(-1)$-line $\ell \in \mathcal{E}(r)$ equals
$\mathbf{1}_{f_{C, k}}(\ell) - \mathbf{1}_{f_{C, r - 2}}(\ell) \in \{-1, 0, 1\}$. -/
theorem delPezzoPoincareResidueInt_dlog_delPezzoConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (C : delPezzoConicFinset r) (k : Fin (r - 2)) (ℓ : delPezzoMinusOneFinset r) :
    delPezzoPoincareResidueInt hr3 hr8 hgp
        ⟨⟨(Complex.dlogOnPuncturedPlane (delPezzoConicPunctures hr3 hr8 hgp C) k).pullback
            (contMDiff_delPezzoConicMapOnComplement hr3 hr8 hgp C),
          dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem hr3 hr8 hgp C k⟩,
          dlogOnPuncturedPlane_pullback_delPezzoConicMapOnComplement_mem_integral hr3 hr8 hgp C k⟩
        ℓ =
      (if ℓ.1 ∈ delPezzoConicFibers hr3 hr8 C ⟨k.1, by omega⟩ then (1 : ℤ) else 0) -
        (if ℓ.1 ∈ delPezzoConicFibers hr3 hr8 C ⟨r - 2, by omega⟩ then (1 : ℤ) else 0) := by
  apply Int.cast_injective (α := ℂ)
  rw [coe_delPezzoPoincareResidueInt,
    delPezzoPoincareResidue_dlog_delPezzoConicMapOnComplement hr3 hr8 hgp C k ℓ]
  push_cast; split_ifs <;> norm_num

end GeneralLogPoles

end AlgebraicGeometry
