module

public import PaperLib.Geometry.Contact.VolumeDivergence
public import TauCeti.Geometry.Contact.Volume
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle

import PaperLib.Geometry.Symplectic.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle

/-!
# Global Stokes Positivity and De Rham Obstructions on Closed Contact Manifolds

Building on `PaperLib.Geometry.Contact.VolumeDivergence`, this module establishes global
oriented integration positivity and de Rham cohomological non-exactness obstructions on closed
contact manifolds:

1. **Oriented volume positivity**: on a compact, nonempty smooth $(2n + 1)$-manifold equipped with
   a contact form $\alpha$ and its canonical contact orientation $\mathcal{O}_\alpha$, the oriented
   integrals $\int_M \Upsilon_{\alpha, n}$ and $\int_M \Omega_{\alpha, n}$ are strictly positive.
2. **De Rham non-exactness**: on a compact, nonempty, boundaryless Hausdorff smooth
   $(2n + 1)$-manifold, $\Upsilon_{\alpha, n}$ and $\Omega_{\alpha, n}$ are closed but never
   exact, so their cohomology classes in $H^{1 + 2n}_{\mathrm{de\,Rham}}(M)$ are nonzero and
   $H^{1 + 2n}_{\mathrm{de\,Rham}}(M)$ is nontrivial.
3. **Degree-one dichotomy and circle witness**: when $n \ge 1$, $d\alpha \neq 0$ ($\alpha$ is never
   closed), whereas when $n = 0$ ($\dim M = 1$, exemplified by `AddCircle p` for $p > 0$), $\alpha$
   is closed and non-exact with oriented period $p$.

## Main declarations

- `TauCeti.SmoothForm.IsContactForm.integralTopForm_contactTopForm_pos`,
  `TauCeti.SmoothForm.IsContactForm.integralTopForm_contactVolumeForm_pos`.
- `TauCeti.SmoothForm.contactTopForm_mem_closedForms`,
  `TauCeti.SmoothForm.contactVolumeForm_mem_closedForms`,
  `TauCeti.SmoothForm.IsContactForm.contactTopForm_notMem_exactForms`,
  `TauCeti.SmoothForm.IsContactForm.contactVolumeForm_notMem_exactForms`,
  `TauCeti.SmoothForm.IsContactForm.deRhamCohomology_mk_contactTopForm_ne_zero`,
  `TauCeti.SmoothForm.IsContactForm.deRhamCohomology_mk_contactVolumeForm_ne_zero`,
  `TauCeti.SmoothForm.IsContactForm.nontrivial_deRhamCohomology`.
- `TauCeti.SmoothForm.IsContactForm.mextDerivₗ_ne_zero_of_ne_zero`,
  `TauCeti.SmoothForm.IsContactForm.not_isClosed_of_ne_zero`,
  `TauCeti.SmoothForm.mem_closedForms_of_finrank_eq_one`,
  `TauCeti.SmoothForm.IsContactForm.notMem_exactForms_of_finrank_eq_one`,
  `TauCeti.SmoothForm.IsContactForm.deRhamCohomology_mk_ne_zero_of_finrank_eq_one`.
- `TauCeti.isContactForm_timeForm`,
  `TauCeti.integralTopForm_contactVolumeForm_timeForm`,
  `TauCeti.timeForm_notMem_exactForms`.
-/

@[expose] public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

/-! ### Global Stokes and de Rham obstructions on closed contact manifolds -/

section ClosedContactManifolds

section CompactPositivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M] {α : SmoothForm I M ℝ 1} {n : ℕ}

/-- On a compact, nonempty smooth manifold of dimension $2n + 1$, the canonical oriented integral
of $\Upsilon_{\alpha, n} = \alpha \wedge (d\alpha)^n$ over $(M, \mathcal{O}_\alpha)$ is strictly
positive. -/
theorem IsContactForm.integralTopForm_contactTopForm_pos (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    0 < integralTopForm (hα.volumeOrientation hn) (α.contactTopForm n).1 := by
  have : NeZero (1 + 2 * n) := ⟨by omega⟩
  exact integralTopForm_pos_of_forall_pos (hα.volumeOrientation hn)
    fun _ c hc ↦ (hα.orientation_eq_orientationAt_volumeOrientation_iff hn c).mp hc

/-- On a compact, nonempty smooth manifold of dimension $2n + 1$, the canonical oriented integral
of $\Omega_{\alpha, n}$ over $(M, \mathcal{O}_\alpha)$ is strictly positive. -/
theorem IsContactForm.integralTopForm_contactVolumeForm_pos (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    0 < integralTopForm (hα.volumeOrientation hn) (α.contactVolumeForm n).1 := by
  rw [contactVolumeForm_def, Submodule.coe_smul, integralTopForm_smul]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))
    (hα.integralTopForm_contactTopForm_pos hn)

end CompactPositivity

section ClosedObstructions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1} {n : ℕ}

/-- On any smooth $(2n + 1)$-manifold, $\Upsilon_{\alpha, n}$ is closed. -/
theorem contactTopForm_mem_closedForms (hn : finrank ℝ E = 2 * n + 1)
    (α : SmoothForm I M ℝ 1) :
    α.contactTopForm n ∈ closedForms I M (1 + 2 * n) :=
  mem_closedForms_of_finrank_le I (by omega) (α.contactTopForm n)

/-- On any smooth $(2n + 1)$-manifold, $\Omega_{\alpha, n}$ is closed. -/
theorem contactVolumeForm_mem_closedForms (hn : finrank ℝ E = 2 * n + 1)
    (α : SmoothForm I M ℝ 1) :
    α.contactVolumeForm n ∈ closedForms I M (1 + 2 * n) :=
  mem_closedForms_of_finrank_le I (by omega) (α.contactVolumeForm n)

/-- On a nonempty smooth $(2n + 1)$-manifold with $n \neq 0$, the exterior derivative $d\alpha$ of
a contact form $\alpha$ is nonzero. -/
theorem IsContactForm.mextDerivₗ_ne_zero_of_ne_zero [Nonempty M] (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) (hn0 : n ≠ 0) :
    mextDerivₗ I 1 α ≠ 0 := by
  intro hd
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have h0 : (α.contactTopForm (m + 1)).1 x₀ = 0 := by
    rw [contactTopForm_apply, ← mextDerivₗ_apply, hd, Submodule.coe_zero, Pi.zero_apply,
      ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.pairedWedge_zero_right,
      ContinuousAlternatingMap.pairedWedge_zero_right]
  exact (hα.contactTopForm_apply_ne_zero hn x₀) h0

/-- On a nonempty smooth $(2n + 1)$-manifold with $n \neq 0$, a contact form $\alpha$ is never
closed. -/
theorem IsContactForm.not_isClosed_of_ne_zero [Nonempty M] (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) (hn0 : n ≠ 0) :
    ¬α.IsClosed := by
  intro hcl
  refine hα.mextDerivₗ_ne_zero_of_ne_zero hn hn0 (Subtype.ext ?_)
  rw [mextDerivₗ_apply, Submodule.coe_zero, (isClosed_def α).1 hcl]

/-- On a smooth $1$-manifold ($n = 0$), every smooth one-form $\alpha$ is closed. -/
theorem mem_closedForms_of_finrank_eq_one (hn : finrank ℝ E = 1) (α : SmoothForm I M ℝ 1) :
    α ∈ closedForms I M 1 :=
  mem_closedForms_of_finrank_le I (by omega) α

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [Nonempty M]

/-- On a compact, nonempty, boundaryless Hausdorff smooth $(2n + 1)$-manifold,
$\Upsilon_{\alpha, n}$ is not exact. -/
theorem IsContactForm.contactTopForm_notMem_exactForms (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    α.contactTopForm n ∉ exactForms I M (1 + 2 * n) :=
  notMem_exactForms_of_integralTopForm_ne_zero (by omega) (hα.volumeOrientation hn)
    (hα.integralTopForm_contactTopForm_pos hn).ne'

/-- On a compact, nonempty, boundaryless Hausdorff smooth $(2n + 1)$-manifold,
$\Omega_{\alpha, n}$ is not exact. -/
theorem IsContactForm.contactVolumeForm_notMem_exactForms (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    α.contactVolumeForm n ∉ exactForms I M (1 + 2 * n) := by
  rw [contactVolumeForm_def, (exactForms I M (1 + 2 * n)).smul_mem_iff
    (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero))]
  exact hα.contactTopForm_notMem_exactForms hn

/-- On a closed contact $(2n + 1)$-manifold, $[\Upsilon_{\alpha, n}] \neq 0$ in
$H^{1 + 2n}_{\mathrm{de\,Rham}}(M)$. -/
theorem IsContactForm.deRhamCohomology_mk_contactTopForm_ne_zero (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    deRhamCohomology.mk I (1 + 2 * n)
      ⟨α.contactTopForm n, contactTopForm_mem_closedForms hn α⟩ ≠ 0 := by
  rw [ne_eq, deRhamCohomology.mk_eq_zero_iff]
  exact hα.contactTopForm_notMem_exactForms hn

/-- On a closed contact $(2n + 1)$-manifold, $[\Omega_{\alpha, n}] \neq 0$ in
$H^{1 + 2n}_{\mathrm{de\,Rham}}(M)$. -/
theorem IsContactForm.deRhamCohomology_mk_contactVolumeForm_ne_zero (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    deRhamCohomology.mk I (1 + 2 * n)
      ⟨α.contactVolumeForm n, contactVolumeForm_mem_closedForms hn α⟩ ≠ 0 := by
  rw [ne_eq, deRhamCohomology.mk_eq_zero_iff]
  exact hα.contactVolumeForm_notMem_exactForms hn

/-- The top-degree de Rham cohomology $H^{1 + 2n}_{\mathrm{de\,Rham}}(M)$ of a closed contact
$(2n + 1)$-manifold is nontrivial. -/
theorem IsContactForm.nontrivial_deRhamCohomology (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    Nontrivial (deRhamCohomology I M (1 + 2 * n)) :=
  ⟨⟨_, 0, hα.deRhamCohomology_mk_contactTopForm_ne_zero hn⟩⟩

/-- On a compact, nonempty, boundaryless Hausdorff smooth $1$-manifold ($n = 0$), a contact
one-form $\alpha$ is never exact. -/
theorem IsContactForm.notMem_exactForms_of_finrank_eq_one (hα : α.IsContactForm)
    (hn : finrank ℝ E = 1) :
    α ∉ exactForms I M 1 := by
  have hn0 : finrank ℝ E = 2 * 0 + 1 := hn
  simpa only [contactTopForm_zero] using hα.contactTopForm_notMem_exactForms hn0

/-- On a compact, nonempty, boundaryless Hausdorff smooth $1$-manifold ($n = 0$), $[\alpha] \neq 0$
in $H^1_{\mathrm{de\,Rham}}(M)$. -/
theorem IsContactForm.deRhamCohomology_mk_ne_zero_of_finrank_eq_one (hα : α.IsContactForm)
    (hn : finrank ℝ E = 1) :
    deRhamCohomology.mk I 1 ⟨α, mem_closedForms_of_finrank_eq_one hn α⟩ ≠ 0 := by
  rw [ne_eq, deRhamCohomology.mk_eq_zero_iff]
  exact hα.notMem_exactForms_of_finrank_eq_one hn

end ClosedObstructions

end ClosedContactManifolds

end TauCeti.SmoothForm

/-! ### Concrete closed-manifold witness on $\mathbb{R}/p\mathbb{Z}$ -/

namespace TauCeti

section CircleWitness

variable (p : ℝ) [Fact (0 < p)]

/-- On the compact boundaryless circle `AddCircle p` ($p > 0$), the canonical time form $dt_p$ is a
contact form ($n = 0$, $\dim(\mathbb{R}/p\mathbb{Z}) = 1$). -/
theorem isContactForm_timeForm : (AddCircle.timeForm p).IsContactForm := by
  refine (SmoothForm.isContactForm_iff_contactTopForm_apply_ne_zero (n := 0) (by simp) _).2
    fun x ↦ ?_
  rw [SmoothForm.contactTopForm_zero]
  exact AddCircle.timeForm_apply_ne_zero p x

/-- On `AddCircle p` ($p > 0$), the oriented integral of $\Omega_{dt_p, 0} = dt_p$ with respect to
its contact orientation equals $p > 0$. -/
theorem integralTopForm_contactVolumeForm_timeForm :
    integralTopForm ((isContactForm_timeForm p).volumeOrientation (n := 0) (by simp))
      ((AddCircle.timeForm p).contactVolumeForm 0).1 = p := by
  have horient : (isContactForm_timeForm p).volumeOrientation (n := 0) (by simp) =
      AddCircle.orientation p := by
    ext x
    let b : Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ) x) := Module.Basis.singleton (Fin 1) ℝ
    have hb1 : b.orientation = (AddCircle.orientation p).orientationAt x :=
      (AddCircle.orientationAt_orientation p x).symm
    have hb2 : b.orientation =
        ((isContactForm_timeForm p).volumeOrientation (n := 0) (by simp)).orientationAt x := by
      rw [(isContactForm_timeForm p).orientation_eq_orientationAt_volumeOrientation_iff
        (n := 0) (by simp) b, ← SmoothForm.contactTopForm_def, SmoothForm.contactTopForm_zero,
        ← AddCircle.orientation_eq_orientationAt_orientation_iff p b]
      exact hb1
    exact hb2.symm.trans hb1
  rw [horient, SmoothForm.contactVolumeForm_zero, AddCircle.integralTopForm_timeForm p]

/-- On the closed circle `AddCircle p` ($p > 0$), the contact time form $dt_p$ is closed and not
exact. -/
theorem timeForm_notMem_exactForms :
    AddCircle.timeForm p ∉ exactForms 𝓘(ℝ) (AddCircle p) 1 :=
  (isContactForm_timeForm p).notMem_exactForms_of_finrank_eq_one (Module.finrank_self ℝ)

end CircleWitness

end TauCeti
