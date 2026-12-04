/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Linear Complex Hyperkähler Structures, Twistor Pencils, and Split-Bundle Correspondence

Fiberwise complex linear algebra of complex hypercomplex and complex hyperhermitian vector spaces,
twistor pencils of complex structures, and the linear split-bundle correspondence between
symplectic Ehresmann splittings and complex hyperkähler structures.

## Main definitions

* `PaperLib.JoyceStructure.LinearComplexHypercomplex`: bundled `(structI, structJ, structK)` with
  `I^2 = J^2 = K^2 = -1`, `I * J = K`, `cycle`, `pullback`, fundamental two-forms `formI`,
  `formPlus`, `formMinus`, and twistor pencils `twistorPencilDown`, `twistorPencilUp`.
* `PaperLib.JoyceStructure.IsComplexHyperhermitian`: complex hyperhermitian compatibility of a
  nondegenerate symmetric complex bilinear form `g` with `(I, J, K)`.
* `PaperLib.JoyceStructure.splitHypercomplex`, `omegaPullback`, `omegaI`, `splitMetric`,
  `flatComplexSymplecticForm`, `flatComplexHypercomplex`, `flatComplexMetric`: split-bundle
  correspondence objects and explicit flat model on `(Fin 2 → ℂ) × (Fin 2 → ℂ)`.

## Main results

* `PaperLib.JoyceStructure.LinearComplexHypercomplex.isCompl_eigenspace_I_neg_I`,
  `sq_twistorPencilDown`, `sq_twistorPencilUp`, `eigenspace_twistorPencilDown_I`,
  `eigenspace_twistorPencilDown_neg_I`, `eigenspace_twistorPencilUp_neg_I`,
  `eigenspace_twistorPencilUp_I`: `I`-eigenspace splitting and twistor pencil characterizations.
* `PaperLib.JoyceStructure.IsComplexHyperhermitian.formI_nondegenerate`, `ker_formMinus`,
  `ker_formPlus`, `not_formMinus_nondegenerate`, `not_formPlus_nondegenerate`: nondegeneracy of
  `formI` and exact kernels and degeneracy of `formPlus` and `formMinus` on nontrivial spaces.
* `PaperLib.JoyceStructure.splitMetric_isSymm_tfae`, `splitHypercomplex_isComplexHyperhermitian`,
  `formMinus_splitHypercomplex_apply`, `existsUnique_splitHorizontal_of_formI_formMinus`,
  `flatComplexHyperhermitian`, `not_isSymm_splitMetric_id`: split-bundle correspondence, converse
  uniqueness, flat model verification, and non-symmetric counterexample.

## References

* T. Bridgeland, I. A. B. Strachan, *Complex hyperkähler structures defined by Donaldson–Thomas
  invariants*, Lett. Math. Phys. 111 (2021), doi:10.1007/s11005-021-01388-z.
* N. J. Hitchin, A. Karlhede, U. Lindström, M. Roček, *Hyperkähler metrics and supersymmetry*,
  Comm. Math. Phys. 108 (1987), 535–589, doi:10.1007/bf01214418.
* M. Dunajski, T. Moy, *Heavenly metrics, hyper-Lagrangians and Joyce structures*, J. Lond. Math.
  Soc. 110 (2024), doi:10.1112/jlms.13009.
* M. Dunajski, *Solitons, Instantons, and Twistors*, Oxford Univ. Press, 2009, ISBN 9780198570622.
* A. L. Besse, *Einstein Manifolds*, Springer, 1987, ISBN 3-540-15279-2.
-/

public section

namespace PaperLib.JoyceStructure

/-! ### Linear complex hypercomplex structures and Hamilton's relations -/

/-- A linear complex hypercomplex structure on a complex vector space `V` consists of three
`ℂ`-linear endomorphisms `structI`, `structJ`, and `structK` satisfying `I^2 = J^2 = K^2 = -1`
and `I * J = K`. -/
@[ext] structure LinearComplexHypercomplex (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The first complex-linear endomorphism `I`, satisfying `I * I = -1`. -/
  structI : Module.End ℂ V
  /-- The second complex-linear endomorphism `J`, satisfying `J * J = -1`. -/
  structJ : Module.End ℂ V
  /-- The third complex-linear endomorphism `K`, satisfying `K * K = -1`. -/
  structK : Module.End ℂ V
  /-- Defining relation `I^2 = -1`. -/
  sq_I : structI * structI = -1
  /-- Defining relation `J^2 = -1`. -/
  sq_J : structJ * structJ = -1
  /-- Defining relation `K^2 = -1`. -/
  sq_K : structK * structK = -1
  /-- Hamilton's composition law `I * J = K`. -/
  comp_I_J : structI * structJ = structK

namespace LinearComplexHypercomplex

section Module

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- Two linear complex hypercomplex structures with equal `I` and `J` components are equal, since
`K = I * J` is uniquely determined. -/
theorem ext_of_I_J {H₁ H₂ : LinearComplexHypercomplex V} (hI : H₁.structI = H₂.structI)
    (hJ : H₁.structJ = H₂.structJ) : H₁ = H₂ :=
  LinearComplexHypercomplex.ext hI hJ <| by rw [← H₁.comp_I_J, ← H₂.comp_I_J, hI, hJ]

@[simp, grind =] theorem structI_apply_structI (H : LinearComplexHypercomplex V) (x : V) :
    H.structI (H.structI x) = -x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.sq_I x

@[simp, grind =] theorem structJ_apply_structJ (H : LinearComplexHypercomplex V) (x : V) :
    H.structJ (H.structJ x) = -x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.sq_J x

@[simp, grind =] theorem structK_apply_structK (H : LinearComplexHypercomplex V) (x : V) :
    H.structK (H.structK x) = -x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.sq_K x

/-- Injectivity of `H.structI`. -/
theorem structI_injective (H : LinearComplexHypercomplex V) : Function.Injective H.structI :=
  fun _ _ h ↦ by simpa [structI_apply_structI] using congrArg H.structI h

/-- Injectivity of `H.structJ`. -/
theorem structJ_injective (H : LinearComplexHypercomplex V) : Function.Injective H.structJ :=
  fun _ _ h ↦ by simpa [structJ_apply_structJ] using congrArg H.structJ h

/-- Injectivity of `H.structK`. -/
theorem structK_injective (H : LinearComplexHypercomplex V) : Function.Injective H.structK :=
  fun _ _ h ↦ by simpa [structK_apply_structK] using congrArg H.structK h

@[simp, grind =] theorem structI_apply_structJ (H : LinearComplexHypercomplex V) (x : V) :
    H.structI (H.structJ x) = H.structK x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.comp_I_J x

/-- Hamilton's composition identity `I * K = -J` in `Module.End ℂ V`. -/
theorem comp_I_K (H : LinearComplexHypercomplex V) : H.structI * H.structK = -H.structJ := by
  rw [← H.comp_I_J, ← mul_assoc, H.sq_I, neg_one_mul]

@[simp, grind =] theorem structI_apply_structK (H : LinearComplexHypercomplex V) (x : V) :
    H.structI (H.structK x) = -H.structJ x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.comp_I_K x

/-- Hamilton's composition identity `K * J = -I` in `Module.End ℂ V`. -/
theorem comp_K_J (H : LinearComplexHypercomplex V) : H.structK * H.structJ = -H.structI := by
  rw [← H.comp_I_J, mul_assoc, H.sq_J, mul_neg_one]

@[simp, grind =] theorem structK_apply_structJ (H : LinearComplexHypercomplex V) (x : V) :
    H.structK (H.structJ x) = -H.structI x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.comp_K_J x

/-- Hamilton's anticommutation identity `J * I = -K` in `Module.End ℂ V`. -/
theorem comp_J_I (H : LinearComplexHypercomplex V) : H.structJ * H.structI = -H.structK := by
  have hK : H.structI * (H.structJ * H.structI) * H.structJ = -1 := by
    calc
      H.structI * (H.structJ * H.structI) * H.structJ
          = (H.structI * H.structJ) * (H.structI * H.structJ) := by simp only [mul_assoc]
      _ = H.structK * H.structK := by rw [H.comp_I_J]
      _ = -1 := H.sq_K
  calc
    H.structJ * H.structI
        = (-(H.structI * H.structI)) * (H.structJ * H.structI) *
          (-(H.structJ * H.structJ)) := by
      rw [H.sq_I, H.sq_J, neg_neg, one_mul, mul_one]
    _ = (-H.structI) * (H.structI * (H.structJ * H.structI) * H.structJ) * (-H.structJ) := by
      simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    _ = (-H.structI) * (-1) * (-H.structJ) := by rw [hK]
    _ = -H.structK := by simp only [mul_neg, neg_neg, mul_one, H.comp_I_J]

@[simp, grind =] theorem structJ_apply_structI (H : LinearComplexHypercomplex V) (x : V) :
    H.structJ (H.structI x) = -H.structK x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.comp_J_I x

/-- Hamilton's cyclic composition identity `J * K = I` in `Module.End ℂ V`. -/
theorem comp_J_K (H : LinearComplexHypercomplex V) : H.structJ * H.structK = H.structI := by
  rw [← H.comp_I_J, ← mul_assoc, H.comp_J_I, neg_mul, H.comp_K_J, neg_neg]

@[simp, grind =] theorem structJ_apply_structK (H : LinearComplexHypercomplex V) (x : V) :
    H.structJ (H.structK x) = H.structI x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.comp_J_K x

/-- Hamilton's cyclic composition identity `K * I = J` in `Module.End ℂ V`. -/
theorem comp_K_I (H : LinearComplexHypercomplex V) : H.structK * H.structI = H.structJ := by
  rw [← H.comp_I_J, mul_assoc, H.comp_J_I, mul_neg, H.comp_I_K, neg_neg]

@[simp, grind =] theorem structK_apply_structI (H : LinearComplexHypercomplex V) (x : V) :
    H.structK (H.structI x) = H.structJ x := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun H.comp_K_I x

/-- Cyclic permutation `(J, K, I)` of a linear complex hypercomplex structure `(I, J, K)`. -/
def cycle (H : LinearComplexHypercomplex V) : LinearComplexHypercomplex V where
  structI := H.structJ
  structJ := H.structK
  structK := H.structI
  sq_I := H.sq_J
  sq_J := H.sq_K
  sq_K := H.sq_I
  comp_I_J := H.comp_J_K

/-- Defining formula for `cycle`. -/
theorem cycle_def (H : LinearComplexHypercomplex V) :
    H.cycle = ⟨H.structJ, H.structK, H.structI, H.sq_J, H.sq_K, H.sq_I, H.comp_J_K⟩ := by
  rfl

@[simp, grind =] theorem cycle_structI (H : LinearComplexHypercomplex V) :
    H.cycle.structI = H.structJ := by rfl

@[simp, grind =] theorem cycle_structJ (H : LinearComplexHypercomplex V) :
    H.cycle.structJ = H.structK := by rfl

@[simp, grind =] theorem cycle_structK (H : LinearComplexHypercomplex V) :
    H.cycle.structK = H.structI := by rfl

/-- Pull back a linear complex hypercomplex structure on `W` along a complex linear equivalence
`e : V ≃ₗ[ℂ] W` by conjugating each endomorphism. -/
def pullback (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W) :
    LinearComplexHypercomplex V where
  structI := e.symm.conj H.structI
  structJ := e.symm.conj H.structJ
  structK := e.symm.conj H.structK
  sq_I := LinearMap.ext fun _ ↦ by simp [mul_apply_eq_comp]
  sq_J := LinearMap.ext fun _ ↦ by simp [mul_apply_eq_comp]
  sq_K := LinearMap.ext fun _ ↦ by simp [mul_apply_eq_comp]
  comp_I_J := LinearMap.ext fun _ ↦ by simp [mul_apply_eq_comp]

/-- Defining formula for the `I`-component of `pullback`. -/
theorem pullback_structI_def (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W) :
    (H.pullback e).structI = e.symm.conj H.structI := by rfl

/-- Defining formula for the `J`-component of `pullback`. -/
theorem pullback_structJ_def (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W) :
    (H.pullback e).structJ = e.symm.conj H.structJ := by rfl

/-- Defining formula for the `K`-component of `pullback`. -/
theorem pullback_structK_def (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W) :
    (H.pullback e).structK = e.symm.conj H.structK := by rfl

@[simp, grind =] theorem pullback_structI_apply (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W)
    (v : V) : (H.pullback e).structI v = e.symm (H.structI (e v)) := by rfl

@[simp, grind =] theorem pullback_structJ_apply (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W)
    (v : V) : (H.pullback e).structJ v = e.symm (H.structJ (e v)) := by rfl

@[simp, grind =] theorem pullback_structK_apply (e : V ≃ₗ[ℂ] W) (H : LinearComplexHypercomplex W)
    (v : V) : (H.pullback e).structK v = e.symm (H.structK (e v)) := by rfl

@[simp] theorem pullback_refl (H : LinearComplexHypercomplex V) :
    H.pullback (LinearEquiv.refl ℂ V) = H :=
  ext_of_I_J (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)

theorem pullback_trans (e : V ≃ₗ[ℂ] W) (f : W ≃ₗ[ℂ] U) (H : LinearComplexHypercomplex U) :
    H.pullback (e.trans f) = (H.pullback f).pullback e :=
  ext_of_I_J (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)

private lemma exists_add_eq_of_isCompl {p q : Submodule ℂ V} (h : IsCompl p q) (x : V) :
    ∃ xp ∈ p, ∃ xm ∈ q, xp + xm = x :=
  Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top)

/-- The `+i` and `-i` eigenspaces of `H.structI` are complementary in `V`. -/
theorem isCompl_eigenspace_I_neg_I (H : LinearComplexHypercomplex V) :
    IsCompl (Module.End.eigenspace H.structI Complex.I)
      (Module.End.eigenspace H.structI (-Complex.I)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rw [Module.End.mem_eigenspace_iff] at hx1 hx2
    have hsum : (2 * Complex.I) • x = 0 := by
      have hsub : Complex.I • x - (-Complex.I) • x = (2 * Complex.I) • x := by module
      rw [← hsub, ← hx1, ← hx2, sub_self]
    exact (smul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let xp : V := (2 : ℂ)⁻¹ • (x - Complex.I • H.structI x)
    let xm : V := (2 : ℂ)⁻¹ • (x + Complex.I • H.structI x)
    have hxp : xp ∈ Module.End.eigenspace H.structI Complex.I := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [xp, map_smul, map_sub, structI_apply_structI]
      rw [smul_comm]
      congr 1
      rw [smul_sub, smul_smul, Complex.I_mul_I]
      module
    have hxm : xm ∈ Module.End.eigenspace H.structI (-Complex.I) := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [xm, map_smul, map_add, structI_apply_structI]
      rw [smul_comm]
      congr 1
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I]
      module
    have hdecomp : xp + xm = x := by
      simp only [xp, xm, ← smul_add]
      rw [show x - Complex.I • H.structI x + (x + Complex.I • H.structI x) = (2 : ℂ) • x by
        module, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← hdecomp]
    exact Submodule.add_mem_sup hxp hxm

/-- `H.structJ` maps the `+i`-eigenspace of `H.structI` into the `-i`-eigenspace and vice versa. -/
theorem structJ_mem_eigenspace_neg_I_iff (H : LinearComplexHypercomplex V) (x : V) :
    H.structJ x ∈ Module.End.eigenspace H.structI (-Complex.I) ↔
      x ∈ Module.End.eigenspace H.structI Complex.I := by
  simp only [Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    have h1 := congrArg H.structJ h
    rw [structJ_apply_structI, structK_apply_structJ, neg_neg, map_smul, structJ_apply_structJ,
      smul_neg, neg_smul, neg_neg] at h1
    exact h1
  · intro h
    rw [show H.structI (H.structJ x) = -H.structJ (H.structI x) by simp, h, map_smul, neg_smul]

/-- `H.structJ` maps the `-i`-eigenspace of `H.structI` into the `+i`-eigenspace and vice versa. -/
theorem structJ_mem_eigenspace_I_iff (H : LinearComplexHypercomplex V) (x : V) :
    H.structJ x ∈ Module.End.eigenspace H.structI Complex.I ↔
      x ∈ Module.End.eigenspace H.structI (-Complex.I) := by
  have h := H.structJ_mem_eigenspace_neg_I_iff (H.structJ x)
  rw [structJ_apply_structJ, Submodule.neg_mem_iff] at h
  exact h.symm

/-- On a nontrivial complex vector space, the `+i`-eigenspace of `H.structI` is nontrivial. -/
theorem eigenspace_I_ne_bot [Nontrivial V] (H : LinearComplexHypercomplex V) :
    Module.End.eigenspace H.structI Complex.I ≠ ⊥ := by
  intro hbot
  have hneg : Module.End.eigenspace H.structI (-Complex.I) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hJx := (H.structJ_mem_eigenspace_I_iff x).mpr hx
    rw [hbot, Submodule.mem_bot] at hJx
    simpa using congrArg H.structJ hJx
  have htop : (⊤ : Submodule ℂ V) = ⊥ := by
    rw [← H.isCompl_eigenspace_I_neg_I.sup_eq_top, hbot, hneg, bot_sup_eq]
  exact bot_ne_top htop.symm

/-- On a nontrivial complex vector space, the `-i`-eigenspace of `H.structI` is nontrivial. -/
theorem eigenspace_neg_I_ne_bot [Nontrivial V] (H : LinearComplexHypercomplex V) :
    Module.End.eigenspace H.structI (-Complex.I) ≠ ⊥ := by
  intro hbot
  apply H.eigenspace_I_ne_bot
  rw [eq_bot_iff]
  intro x hx
  have hJx := (H.structJ_mem_eigenspace_neg_I_iff x).mpr hx
  rw [hbot, Submodule.mem_bot] at hJx
  simpa using congrArg H.structJ hJx

end Module

end LinearComplexHypercomplex

/-! ### Complex hyperhermitian metrics and fundamental two-forms -/

section ComplexHyperhermitian

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A symmetric nondegenerate complex bilinear form `g` on `V` is **complex hyperhermitian**
with respect to a linear complex hypercomplex structure `H = (I, J, K)` if `I`, `J`, and `K`
preserve `g`. -/
structure IsComplexHyperhermitian (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) : Prop where
  /-- Symmetry of `g`. -/
  isSymm : g.IsSymm
  /-- Nondegeneracy of `g`. -/
  nondegenerate : g.Nondegenerate
  /-- `I` preserves `g`. -/
  preserves_I : ∀ u v : V, g (H.structI u) (H.structI v) = g u v
  /-- `J` preserves `g`. -/
  preserves_J : ∀ u v : V, g (H.structJ u) (H.structJ v) = g u v
  /-- `K` preserves `g`. -/
  preserves_K : ∀ u v : V, g (H.structK u) (H.structK v) = g u v

/-- Defining equivalence for `IsComplexHyperhermitian`. -/
theorem isComplexHyperhermitian_iff (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) :
    IsComplexHyperhermitian H g ↔
      g.IsSymm ∧ g.Nondegenerate ∧
        (∀ u v : V, g (H.structI u) (H.structI v) = g u v) ∧
        (∀ u v : V, g (H.structJ u) (H.structJ v) = g u v) ∧
        (∀ u v : V, g (H.structK u) (H.structK v) = g u v) :=
  ⟨fun h ↦ ⟨h.isSymm, h.nondegenerate, h.preserves_I, h.preserves_J, h.preserves_K⟩,
    fun ⟨hs, hn, hI, hJ, hK⟩ ↦ ⟨hs, hn, hI, hJ, hK⟩⟩

/-- Since `K = I * J`, invariance of `g` under `I` and `J` automatically implies invariance under
`K`. -/
theorem isComplexHyperhermitian_of_I_J {H : LinearComplexHypercomplex V}
    {g : LinearMap.BilinForm ℂ V} (hs : g.IsSymm) (hn : g.Nondegenerate)
    (hI : ∀ u v : V, g (H.structI u) (H.structI v) = g u v)
    (hJ : ∀ u v : V, g (H.structJ u) (H.structJ v) = g u v) :
    IsComplexHyperhermitian H g :=
  ⟨hs, hn, hI, hJ, fun u v ↦ by
    rw [← H.structI_apply_structJ, ← H.structI_apply_structJ, hI, hJ]⟩

/-- Pullback along a complex linear equivalence preserves `IsComplexHyperhermitian`. -/
theorem IsComplexHyperhermitian.pullback {H : LinearComplexHypercomplex W}
    {g : LinearMap.BilinForm ℂ W} (hH : IsComplexHyperhermitian H g) (e : V ≃ₗ[ℂ] W) :
    IsComplexHyperhermitian (H.pullback e) (g.comp e.toLinearMap e.toLinearMap) := by
  refine isComplexHyperhermitian_of_I_J (hH.isSymm.compl₁₂ e.toLinearMap) ?_
    (fun u v ↦ by simp [hH.preserves_I]) (fun u v ↦ by simp [hH.preserves_J])
  have hcongr : g.comp e.toLinearMap e.toLinearMap = LinearMap.BilinForm.congr e.symm g := by
    ext u v; simp
  rw [hcongr]
  exact hH.nondegenerate.congr e.symm

namespace LinearComplexHypercomplex

/-- The fundamental two-form `Ω_I(w₁, w₂) = g(I w₁, w₂)` associated to `H` and `g`. -/
def formI (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V) :
    LinearMap.BilinForm ℂ V :=
  g.compLeft H.structI

/-- Defining formula for `formI`. -/
theorem formI_def (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V) :
    H.formI g = g.compLeft H.structI := by rfl

@[simp, grind =] theorem formI_apply (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (w₁ w₂ : V) :
    H.formI g w₁ w₂ = g (H.structI w₁) w₂ := by rfl

/-- The degenerate holomorphic two-form `Ω_+(w₁, w₂) = g((J + i K) w₁, w₂)`. -/
def formPlus (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V) :
    LinearMap.BilinForm ℂ V :=
  g.compLeft (H.structJ + Complex.I • H.structK)

/-- Defining formula for `formPlus`. -/
theorem formPlus_def (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V) :
    H.formPlus g = g.compLeft (H.structJ + Complex.I • H.structK) := by rfl

@[simp, grind =] theorem formPlus_apply (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (w₁ w₂ : V) :
    H.formPlus g w₁ w₂ = g ((H.structJ + Complex.I • H.structK) w₁) w₂ := by rfl

/-- The degenerate holomorphic two-form `Ω_-(w₁, w₂) = g((J - i K) w₁, w₂)`. -/
def formMinus (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V) :
    LinearMap.BilinForm ℂ V :=
  g.compLeft (H.structJ - Complex.I • H.structK)

/-- Defining formula for `formMinus`. -/
theorem formMinus_def (H : LinearComplexHypercomplex V) (g : LinearMap.BilinForm ℂ V) :
    H.formMinus g = g.compLeft (H.structJ - Complex.I • H.structK) := by rfl

@[simp, grind =] theorem formMinus_apply (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (w₁ w₂ : V) :
    H.formMinus g w₁ w₂ = g ((H.structJ - Complex.I • H.structK) w₁) w₂ := by rfl

/-- Kernel characterization `ker (J - iK) = eigenspace I i`. -/
theorem ker_J_sub_I_smul_K (H : LinearComplexHypercomplex V) :
    LinearMap.ker (H.structJ - Complex.I • H.structK) =
      Module.End.eigenspace H.structI Complex.I := by
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, LinearMap.sub_apply,
    LinearMap.smul_apply, sub_eq_zero]
  constructor
  · intro h
    have h1 := congrArg (fun v ↦ (-Complex.I) • H.structJ v) h
    simp only [H.structJ_apply_structJ, map_smul, H.structJ_apply_structK, smul_neg, neg_smul,
      neg_neg, smul_smul, neg_mul, Complex.I_mul_I, one_smul] at h1
    exact h1.symm
  · intro h
    have hK : H.structK x = (-Complex.I) • H.structJ x := by
      rw [← neg_neg (H.structK x), ← H.structJ_apply_structI, h, map_smul, neg_smul]
    rw [hK, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Kernel characterization `ker (J + iK) = eigenspace I (-i)`. -/
theorem ker_J_add_I_smul_K (H : LinearComplexHypercomplex V) :
    LinearMap.ker (H.structJ + Complex.I • H.structK) =
      Module.End.eigenspace H.structI (-Complex.I) := by
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, LinearMap.add_apply,
    LinearMap.smul_apply, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    have h1 := congrArg (fun v ↦ Complex.I • H.structJ v) h
    simp only [H.structJ_apply_structJ, map_neg, map_smul, H.structJ_apply_structK, smul_neg,
      smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h1
    rw [neg_smul, ← h1]
  · intro h
    have hK : H.structK x = Complex.I • H.structJ x := by
      rw [← neg_neg (H.structK x), ← H.structJ_apply_structI, h, map_smul, neg_smul, neg_neg]
    rw [hK, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

end LinearComplexHypercomplex

private lemma bilin_skew_of_sq_neg_one
    {g : LinearMap.BilinForm ℂ V} (hs : g.IsSymm) (T : Module.End ℂ V)
    (hsq : ∀ u, T (T u) = -u) (hpres : ∀ u v, g (T u) (T v) = g u v) :
    (g.compLeft T).IsAlt := by
  intro u
  have hskew : g (T u) u = -g u (T u) := by
    rw [← hpres (T u) u, hsq, g.neg_left]
  have h2 : (2 : ℂ) * g (T u) u = 0 := by
    rw [two_mul]
    nth_rw 2 [hs.eq (T u) u]
    rw [hskew, neg_add_cancel]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

namespace IsComplexHyperhermitian

variable {H : LinearComplexHypercomplex V} {g : LinearMap.BilinForm ℂ V}
  (hH : IsComplexHyperhermitian H g)
include hH

/-- Skew-adjointness of `I` with respect to `g`. -/
theorem apply_I_left (u v : V) : g (H.structI u) v = -g u (H.structI v) := by
  rw [← hH.preserves_I (H.structI u) v, H.structI_apply_structI, g.neg_left]

/-- Skew-adjointness of `J` with respect to `g`. -/
theorem apply_J_left (u v : V) : g (H.structJ u) v = -g u (H.structJ v) := by
  rw [← hH.preserves_J (H.structJ u) v, H.structJ_apply_structJ, g.neg_left]

/-- Skew-adjointness of `K` with respect to `g`. -/
theorem apply_K_left (u v : V) : g (H.structK u) v = -g u (H.structK v) := by
  rw [← hH.preserves_K (H.structK u) v, H.structK_apply_structK, g.neg_left]

/-- The fundamental form `formI` is alternating (`IsAlt`). -/
theorem formI_isAlt : (H.formI g).IsAlt :=
  bilin_skew_of_sq_neg_one hH.isSymm H.structI H.structI_apply_structI hH.preserves_I

/-- The degenerate two-form `formPlus` is alternating (`IsAlt`). -/
theorem formPlus_isAlt : (H.formPlus g).IsAlt := fun u ↦ by
  have hJ := bilin_skew_of_sq_neg_one hH.isSymm H.structJ H.structJ_apply_structJ hH.preserves_J u
  have hK := bilin_skew_of_sq_neg_one hH.isSymm H.structK H.structK_apply_structK hH.preserves_K u
  simp only [LinearMap.BilinForm.compLeft_apply] at hJ hK
  simp only [LinearComplexHypercomplex.formPlus_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, g.smul_left]
  rw [hJ, hK, mul_zero, add_zero]

/-- The degenerate two-form `formMinus` is alternating (`IsAlt`). -/
theorem formMinus_isAlt : (H.formMinus g).IsAlt := fun u ↦ by
  have hJ := bilin_skew_of_sq_neg_one hH.isSymm H.structJ H.structJ_apply_structJ hH.preserves_J u
  have hK := bilin_skew_of_sq_neg_one hH.isSymm H.structK H.structK_apply_structK hH.preserves_K u
  simp only [LinearMap.BilinForm.compLeft_apply] at hJ hK
  simp only [LinearComplexHypercomplex.formMinus_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, g.smul_left]
  rw [hJ, hK, mul_zero, sub_zero]

/-- The fundamental form `formI` is nondegenerate. -/
theorem formI_nondegenerate : (H.formI g).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hIu : H.structI u = 0 := hH.nondegenerate.1 (H.structI u) fun w ↦ hu w
    exact H.structI_injective (by simpa using hIu)
  · refine hH.nondegenerate.2 v fun u ↦ ?_
    simpa [LinearComplexHypercomplex.formI_apply, map_neg, H.structI_apply_structI]
      using hv (-H.structI u)

/-- The kernel of `formMinus` is the `+i`-eigenspace of `H.structI`. -/
theorem ker_formMinus :
    LinearMap.ker (H.formMinus g) = Module.End.eigenspace H.structI Complex.I := by
  rw [← H.ker_J_sub_I_smul_K]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact ⟨fun hx ↦ hH.nondegenerate.1 _ fun y ↦ LinearMap.congr_fun hx y,
    fun hx ↦ LinearMap.ext fun y ↦ by simp [LinearComplexHypercomplex.formMinus_apply, hx]⟩

/-- The kernel of `formPlus` is the `-i`-eigenspace of `H.structI`. -/
theorem ker_formPlus :
    LinearMap.ker (H.formPlus g) = Module.End.eigenspace H.structI (-Complex.I) := by
  rw [← H.ker_J_add_I_smul_K]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact ⟨fun hx ↦ hH.nondegenerate.1 _ fun y ↦ LinearMap.congr_fun hx y,
    fun hx ↦ LinearMap.ext fun y ↦ by simp [LinearComplexHypercomplex.formPlus_apply, hx]⟩

/-- On any nontrivial complex vector space, `formMinus` is degenerate. -/
theorem not_formMinus_nondegenerate [Nontrivial V] : ¬ (H.formMinus g).Nondegenerate :=
  fun hn ↦ H.eigenspace_I_ne_bot (hH.ker_formMinus.symm.trans hn.ker_eq_bot)

/-- On any nontrivial complex vector space, `formPlus` is degenerate. -/
theorem not_formPlus_nondegenerate [Nontrivial V] : ¬ (H.formPlus g).Nondegenerate :=
  fun hn ↦ H.eigenspace_neg_I_ne_bot (hH.ker_formPlus.symm.trans hn.ker_eq_bot)

end IsComplexHyperhermitian

end ComplexHyperhermitian

/-! ### Twistor pencils of complex structures -/

namespace LinearComplexHypercomplex

section TwistorPencils

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Downward twistor pencil `I + i c (J - i K)` (corresponding to `c = ε⁻¹`). -/
def twistorPencilDown (H : LinearComplexHypercomplex V) (c : ℂ) : Module.End ℂ V :=
  H.structI + (c * Complex.I) • (H.structJ - Complex.I • H.structK)

/-- Upward twistor pencil `I + i d (J + i K)` (corresponding to `d = δ`). -/
def twistorPencilUp (H : LinearComplexHypercomplex V) (d : ℂ) : Module.End ℂ V :=
  H.structI + (d * Complex.I) • (H.structJ + Complex.I • H.structK)

/-- Defining formula for `twistorPencilDown`. -/
theorem twistorPencilDown_def (H : LinearComplexHypercomplex V) (c : ℂ) :
    H.twistorPencilDown c = H.structI + (c * Complex.I) • (H.structJ - Complex.I • H.structK) := by
  rfl

/-- Defining formula for `twistorPencilUp`. -/
theorem twistorPencilUp_def (H : LinearComplexHypercomplex V) (d : ℂ) :
    H.twistorPencilUp d = H.structI + (d * Complex.I) • (H.structJ + Complex.I • H.structK) := by
  rfl

@[simp, grind =] theorem twistorPencilDown_apply (H : LinearComplexHypercomplex V) (c : ℂ)
    (v : V) :
    H.twistorPencilDown c v =
      H.structI v + (c * Complex.I) • (H.structJ v - Complex.I • H.structK v) := by rfl

@[simp, grind =] theorem twistorPencilUp_apply (H : LinearComplexHypercomplex V) (d : ℂ)
    (v : V) :
    H.twistorPencilUp d v =
      H.structI v + (d * Complex.I) • (H.structJ v + Complex.I • H.structK v) := by rfl

@[simp] theorem twistorPencilDown_zero (H : LinearComplexHypercomplex V) :
    H.twistorPencilDown 0 = H.structI := by
  simp [twistorPencilDown_def]

@[simp] theorem twistorPencilUp_zero (H : LinearComplexHypercomplex V) :
    H.twistorPencilUp 0 = H.structI := by
  simp [twistorPencilUp_def]

private lemma sq_pencil_of_nilpotent_anticomm (H : LinearComplexHypercomplex V)
    (N : Module.End ℂ V) (hN2 : N * N = 0) (hIN : H.structI * N + N * H.structI = 0) (s : ℂ) :
    (H.structI + s • N) ^ 2 = -1 := by
  rw [sq]
  calc
    (H.structI + s • N) * (H.structI + s • N)
        = H.structI * H.structI + s • (H.structI * N + N * H.structI) +
          (s * s) • (N * N) := by
      rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_add]
      abel
    _ = -1 := by rw [H.sq_I, hIN, hN2, smul_zero, smul_zero, add_zero, add_zero]

/-- Every endomorphism in the downward twistor pencil satisfies `(twistorPencilDown H c) ^ 2 = -1`.
-/
theorem sq_twistorPencilDown (H : LinearComplexHypercomplex V) (c : ℂ) :
    (H.twistorPencilDown c) ^ 2 = -1 := by
  refine sq_pencil_of_nilpotent_anticomm H (H.structJ - Complex.I • H.structK) ?_ ?_
    (c * Complex.I)
  · rw [sub_mul, mul_sub, mul_sub, H.sq_J, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, H.sq_K, H.comp_J_K, H.comp_K_J]
    simp only [smul_neg, neg_neg]; abel
  · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, H.comp_I_J, H.comp_I_K, H.comp_J_I,
      H.comp_K_I]
    simp only [smul_neg]; abel

/-- Every endomorphism in the upward twistor pencil satisfies `(twistorPencilUp H d) ^ 2 = -1`. -/
theorem sq_twistorPencilUp (H : LinearComplexHypercomplex V) (d : ℂ) :
    (H.twistorPencilUp d) ^ 2 = -1 := by
  refine sq_pencil_of_nilpotent_anticomm H (H.structJ + Complex.I • H.structK) ?_ ?_
    (d * Complex.I)
  · rw [add_mul, mul_add, mul_add, H.sq_J, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, H.sq_K, H.comp_J_K, H.comp_K_J]
    simp only [smul_neg]; abel
  · rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, H.comp_I_J, H.comp_I_K, H.comp_J_I,
      H.comp_K_I]
    simp only [smul_neg]; abel

private lemma twistorPencilDown_add_eigenspace {H : LinearComplexHypercomplex V} (c : ℂ)
    {xp xm : V} (hxp : xp ∈ Module.End.eigenspace H.structI Complex.I)
    (hxm : xm ∈ Module.End.eigenspace H.structI (-Complex.I)) :
    H.twistorPencilDown c (xp + xm) =
      Complex.I • xp + (-Complex.I) • xm + (c * Complex.I * 2) • H.structJ xm := by
  have hNx_p : H.structJ xp - Complex.I • H.structK xp = 0 :=
    LinearMap.mem_ker.mp (H.ker_J_sub_I_smul_K.symm ▸ hxp)
  have hIxp : H.structI xp = Complex.I • xp := Module.End.mem_eigenspace_iff.mp hxp
  have hIxm : H.structI xm = (-Complex.I) • xm := Module.End.mem_eigenspace_iff.mp hxm
  have hKxm : H.structK xm = Complex.I • H.structJ xm := by
    rw [← neg_neg (H.structK xm), ← H.structJ_apply_structI, hIxm, map_smul, neg_smul, neg_neg]
  have hNx_m : H.structJ xm - Complex.I • H.structK xm = (2 : ℂ) • H.structJ xm := by
    rw [hKxm, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
  calc
    H.twistorPencilDown c (xp + xm)
        = (H.structI xp + H.structI xm) +
          (c * Complex.I) • ((H.structJ xp - Complex.I • H.structK xp) +
            (H.structJ xm - Complex.I • H.structK xm)) := by
      simp only [twistorPencilDown_apply, map_add]; module
    _ = Complex.I • xp + (-Complex.I) • xm + (c * Complex.I * 2) • H.structJ xm := by
      rw [hIxp, hIxm, hNx_p, hNx_m, zero_add, smul_smul]

private lemma twistorPencilUp_add_eigenspace {H : LinearComplexHypercomplex V} (d : ℂ)
    {xp xm : V} (hxp : xp ∈ Module.End.eigenspace H.structI Complex.I)
    (hxm : xm ∈ Module.End.eigenspace H.structI (-Complex.I)) :
    H.twistorPencilUp d (xp + xm) =
      Complex.I • xp + (-Complex.I) • xm + (d * Complex.I * 2) • H.structJ xp := by
  have hNx_m : H.structJ xm + Complex.I • H.structK xm = 0 :=
    LinearMap.mem_ker.mp (H.ker_J_add_I_smul_K.symm ▸ hxm)
  have hIxp : H.structI xp = Complex.I • xp := Module.End.mem_eigenspace_iff.mp hxp
  have hIxm : H.structI xm = (-Complex.I) • xm := Module.End.mem_eigenspace_iff.mp hxm
  have hKxp : H.structK xp = (-Complex.I) • H.structJ xp := by
    rw [← neg_neg (H.structK xp), ← H.structJ_apply_structI, hIxp, map_smul, neg_smul]
  have hNx_p : H.structJ xp + Complex.I • H.structK xp = (2 : ℂ) • H.structJ xp := by
    rw [hKxp, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, two_smul]
  calc
    H.twistorPencilUp d (xp + xm)
        = (H.structI xp + H.structI xm) +
          (d * Complex.I) • ((H.structJ xp + Complex.I • H.structK xp) +
            (H.structJ xm + Complex.I • H.structK xm)) := by
      simp only [twistorPencilUp_apply, map_add]; module
    _ = Complex.I • xp + (-Complex.I) • xm + (d * Complex.I * 2) • H.structJ xp := by
      rw [hIxp, hIxm, hNx_m, add_zero, hNx_p, smul_smul]

/-- The `+i`-eigenspace of `twistorPencilDown H c` is constant and equals `eigenspace H.structI i`.
-/
theorem eigenspace_twistorPencilDown_I (H : LinearComplexHypercomplex V) (c : ℂ) :
    Module.End.eigenspace (H.twistorPencilDown c) Complex.I =
      Module.End.eigenspace H.structI Complex.I := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  constructor
  · intro hx
    obtain ⟨xp, hxp, xm, hxm, hsum⟩ := exists_add_eq_of_isCompl H.isCompl_eigenspace_I_neg_I x
    rw [← hsum, twistorPencilDown_add_eigenspace c hxp hxm, smul_add] at hx
    have hx' : (2 * Complex.I) • xm = (c * Complex.I * 2) • H.structJ xm := by
      rw [← sub_eq_zero] at hx ⊢
      rw [← neg_eq_zero.mpr hx]; module
    have h_inter : (2 * Complex.I) • xm ∈ Module.End.eigenspace H.structI Complex.I ⊓
        Module.End.eigenspace H.structI (-Complex.I) :=
      ⟨hx' ▸ Submodule.smul_mem _ _ ((H.structJ_mem_eigenspace_I_iff xm).mpr hxm),
        Submodule.smul_mem _ _ hxm⟩
    rw [H.isCompl_eigenspace_I_neg_I.disjoint.eq_bot, Submodule.mem_bot] at h_inter
    have hxm0 : xm = 0 :=
      (smul_eq_zero.mp h_inter).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [← hsum, hxm0, add_zero]
    exact Module.End.mem_eigenspace_iff.mp hxp
  · intro hx
    have hNx : H.structJ x - Complex.I • H.structK x = 0 :=
      LinearMap.mem_ker.mp (H.ker_J_sub_I_smul_K.symm ▸ (Module.End.mem_eigenspace_iff.mpr hx))
    rw [twistorPencilDown_apply, hx, hNx, smul_zero, add_zero]

/-- The `-i`-eigenspace of `twistorPencilDown H c` equals the image of `eigenspace H.structI (-i)`
under `1 - c • H.structJ`. -/
theorem eigenspace_twistorPencilDown_neg_I (H : LinearComplexHypercomplex V) (c : ℂ) :
    Module.End.eigenspace (H.twistorPencilDown c) (-Complex.I) =
      Submodule.map (1 - c • H.structJ) (Module.End.eigenspace H.structI (-Complex.I)) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_map]
  constructor
  · intro hx
    obtain ⟨xp, hxp, xm, hxm, hsum⟩ := exists_add_eq_of_isCompl H.isCompl_eigenspace_I_neg_I x
    rw [← hsum, twistorPencilDown_add_eigenspace c hxp hxm, smul_add] at hx
    have hxp_eq : (2 * Complex.I) • (xp - (-c) • H.structJ xm) = 0 := by
      rw [← sub_eq_zero] at hx
      rw [← hx]; module
    have hxp_val : xp = (-c) • H.structJ xm :=
      sub_eq_zero.mp ((smul_eq_zero.mp hxp_eq).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    refine ⟨xm, hxm, ?_⟩
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply]
    rw [← hsum, hxp_val, neg_smul, add_comm, sub_eq_add_neg]
  · rintro ⟨xm, hxm, rfl⟩
    rw [show (1 - c • H.structJ) xm = (-c) • H.structJ xm + xm by
      simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply]; module]
    rw [twistorPencilDown_add_eigenspace c
      (Submodule.smul_mem _ (-c) ((H.structJ_mem_eigenspace_I_iff xm).mpr hxm)) hxm]
    module

/-- The `-i`-eigenspace of `twistorPencilUp H d` is constant and equals
`eigenspace H.structI (-i)`. -/
theorem eigenspace_twistorPencilUp_neg_I (H : LinearComplexHypercomplex V) (d : ℂ) :
    Module.End.eigenspace (H.twistorPencilUp d) (-Complex.I) =
      Module.End.eigenspace H.structI (-Complex.I) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  constructor
  · intro hx
    obtain ⟨xp, hxp, xm, hxm, hsum⟩ := exists_add_eq_of_isCompl H.isCompl_eigenspace_I_neg_I x
    rw [← hsum, twistorPencilUp_add_eigenspace d hxp hxm, smul_add] at hx
    have hx' : (2 * Complex.I) • xp = (-(d * Complex.I * 2)) • H.structJ xp := by
      rw [← sub_eq_zero] at hx ⊢
      rw [← hx]; module
    have h_inter : (2 * Complex.I) • xp ∈ Module.End.eigenspace H.structI Complex.I ⊓
        Module.End.eigenspace H.structI (-Complex.I) :=
      ⟨Submodule.smul_mem _ _ hxp,
        hx' ▸ Submodule.smul_mem _ _ ((H.structJ_mem_eigenspace_neg_I_iff xp).mpr hxp)⟩
    rw [H.isCompl_eigenspace_I_neg_I.disjoint.eq_bot, Submodule.mem_bot] at h_inter
    have hxp0 : xp = 0 :=
      (smul_eq_zero.mp h_inter).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [← hsum, hxp0, zero_add]
    exact Module.End.mem_eigenspace_iff.mp hxm
  · intro hx
    have hNx : H.structJ x + Complex.I • H.structK x = 0 :=
      LinearMap.mem_ker.mp (H.ker_J_add_I_smul_K.symm ▸ (Module.End.mem_eigenspace_iff.mpr hx))
    rw [twistorPencilUp_apply, hx, hNx, smul_zero, add_zero]

/-- The `+i`-eigenspace of `twistorPencilUp H d` equals the image of `eigenspace H.structI i`
under `1 + d • H.structJ`. -/
theorem eigenspace_twistorPencilUp_I (H : LinearComplexHypercomplex V) (d : ℂ) :
    Module.End.eigenspace (H.twistorPencilUp d) Complex.I =
      Submodule.map (1 + d • H.structJ) (Module.End.eigenspace H.structI Complex.I) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_map]
  constructor
  · intro hx
    obtain ⟨xp, hxp, xm, hxm, hsum⟩ := exists_add_eq_of_isCompl H.isCompl_eigenspace_I_neg_I x
    rw [← hsum, twistorPencilUp_add_eigenspace d hxp hxm, smul_add] at hx
    have hxm_eq : (2 * Complex.I) • (xm - d • H.structJ xp) = 0 := by
      rw [← sub_eq_zero] at hx
      rw [← neg_eq_zero.mpr hx]; module
    have hxm_val : xm = d • H.structJ xp :=
      sub_eq_zero.mp ((smul_eq_zero.mp hxm_eq).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    refine ⟨xp, hxp, ?_⟩
    simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply]
    rw [← hsum, hxm_val]
  · rintro ⟨xp, hxp, rfl⟩
    rw [show (1 + d • H.structJ) xp = xp + d • H.structJ xp by
      simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply]]
    rw [twistorPencilUp_add_eigenspace d hxp
      (Submodule.smul_mem _ d ((H.structJ_mem_eigenspace_neg_I_iff xp).mpr hxp))]
    module

/-- The bilinear form associated to `twistorPencilDown H c` is `formI + (c * i) • formMinus`. -/
theorem compLeft_twistorPencilDown (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (c : ℂ) :
    g.compLeft (H.twistorPencilDown c) = H.formI g + (c * Complex.I) • H.formMinus g :=
  LinearMap.BilinForm.ext fun w₁ w₂ ↦ by
    simp [twistorPencilDown_apply, map_add, map_smul, formI_apply, formMinus_apply]

/-- Pointwise evaluation of the bilinear form associated to `twistorPencilDown H c`. -/
theorem apply_twistorPencilDown_left (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (c : ℂ) (w₁ w₂ : V) :
    g (H.twistorPencilDown c w₁) w₂ =
      H.formI g w₁ w₂ + (c * Complex.I) * H.formMinus g w₁ w₂ := by
  rw [← LinearMap.BilinForm.compLeft_apply, H.compLeft_twistorPencilDown]
  simp

/-- The bilinear form associated to `twistorPencilUp H d` is `formI + (d * i) • formPlus`. -/
theorem compLeft_twistorPencilUp (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (d : ℂ) :
    g.compLeft (H.twistorPencilUp d) = H.formI g + (d * Complex.I) • H.formPlus g :=
  LinearMap.BilinForm.ext fun w₁ w₂ ↦ by
    simp only [LinearMap.BilinForm.compLeft_apply, twistorPencilUp_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, formI_apply, formPlus_apply]

/-- Pointwise evaluation of the bilinear form associated to `twistorPencilUp H d`. -/
theorem apply_twistorPencilUp_left (H : LinearComplexHypercomplex V)
    (g : LinearMap.BilinForm ℂ V) (d : ℂ) (w₁ w₂ : V) :
    g (H.twistorPencilUp d w₁) w₂ =
      H.formI g w₁ w₂ + (d * Complex.I) * H.formPlus g w₁ w₂ := by
  rw [← LinearMap.BilinForm.compLeft_apply, H.compLeft_twistorPencilUp]
  simp

end TwistorPencils

end LinearComplexHypercomplex

/-! ### Split-bundle ν-pencil ↔ complex hyperkähler correspondence -/

section SplitBundle

/-- Canonical vertical inclusion `v : E →ₗ[ℂ] E × E`, `u ↦ (0, u)`. -/
def splitVertical (E : Type*) [AddCommGroup E] [Module ℂ E] : E →ₗ[ℂ] E × E :=
  LinearMap.inr ℂ E E

/-- Defining formula for `splitVertical`. -/
theorem splitVertical_def (E : Type*) [AddCommGroup E] [Module ℂ E] :
    splitVertical E = LinearMap.inr ℂ E E := by rfl

/-- Canonical projection `π : E × E →ₗ[ℂ] E`, `(w, u) ↦ w`. -/
def splitProj (E : Type*) [AddCommGroup E] [Module ℂ E] : E × E →ₗ[ℂ] E :=
  LinearMap.fst ℂ E E

/-- Defining formula for `splitProj`. -/
theorem splitProj_def (E : Type*) [AddCommGroup E] [Module ℂ E] :
    splitProj E = LinearMap.fst ℂ E E := by rfl

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

@[simp, grind =] theorem splitVertical_apply (u : E) : splitVertical E u = (0, u) := by rfl

@[simp, grind =] theorem splitProj_apply (x : E × E) : splitProj E x = x.1 := by rfl

/-- Ehresmann horizontal lift `h : E →ₗ[ℂ] E × E`, `w ↦ (w, A w)` determined by
`A : E →ₗ[ℂ] E`. -/
def splitHorizontal (A : E →ₗ[ℂ] E) : E →ₗ[ℂ] E × E :=
  LinearMap.id.prod A

/-- Defining formula for `splitHorizontal`. -/
theorem splitHorizontal_def (A : E →ₗ[ℂ] E) : splitHorizontal A = LinearMap.id.prod A := by rfl

@[simp, grind =] theorem splitHorizontal_apply (A : E →ₗ[ℂ] E) (w : E) :
    splitHorizontal A w = (w, A w) := by rfl

/-- The kernel of `splitProj E` is the range of `splitVertical E`. -/
theorem ker_splitProj_eq_range_splitVertical :
    LinearMap.ker (splitProj E) = LinearMap.range (splitVertical E) := by
  ext x
  simp only [LinearMap.mem_ker, splitProj_apply, LinearMap.mem_range, splitVertical_apply]
  exact ⟨fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩, fun ⟨_, hu⟩ ↦ congrArg Prod.fst hu.symm⟩

/-- Splitting decomposition `(w, u) = h w + v (u - A w)` in `E × E`. -/
theorem prod_eq_splitHorizontal_add_splitVertical (A : E →ₗ[ℂ] E) (x : E × E) :
    x = splitHorizontal A x.1 + splitVertical E (x.2 - A x.1) := by
  ext <;> simp

/-- The ranges of `splitVertical E` and `splitHorizontal A` are complementary in `E × E`. -/
theorem isCompl_range_splitVertical_splitHorizontal (A : E →ₗ[ℂ] E) :
    IsCompl (LinearMap.range (splitVertical E)) (LinearMap.range (splitHorizontal A)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨_, rfl⟩ ⟨w, hw⟩
    have hw1 : w = 0 := by simpa using congrArg Prod.fst hw
    rw [hw1, splitHorizontal_apply, map_zero] at hw
    exact hw.symm
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [prod_eq_splitHorizontal_add_splitVertical A x, add_comm]
    exact Submodule.add_mem_sup ⟨x.2 - A x.1, rfl⟩ ⟨x.1, rfl⟩

/-- The unique `LinearComplexHypercomplex (E × E)` determined by `I(v u) = i v u`,
`I(h w) = -i h w`, and `J(v u) = h u` for `h = splitHorizontal A`. -/
def splitHypercomplex (A : E →ₗ[ℂ] E) : LinearComplexHypercomplex (E × E) where
  structI :=
    { toFun := fun x ↦ ((-Complex.I) • x.1, Complex.I • x.2 - (2 * Complex.I) • A x.1)
      map_add' := fun _ _ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
      map_smul' := fun c _ ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub,
          smul_smul, mul_comm c] }
  structJ :=
    { toFun := fun x ↦ (x.2 - A x.1, A (x.2 - A x.1) - x.1)
      map_add' := fun _ _ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub] <;> abel
      map_smul' := fun _ _ ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_sub, RingHom.id_apply,
          smul_sub] }
  structK :=
    { toFun := fun x ↦
        ((-Complex.I) • (x.2 - A x.1), (-Complex.I) • (x.1 + A (x.2 - A x.1)))
      map_add' := fun _ _ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub, smul_add, smul_sub] <;>
          abel
      map_smul' := fun c _ ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_sub, RingHom.id_apply,
          smul_sub, smul_add, smul_smul, mul_comm c] }
  sq_I := LinearMap.ext fun ⟨w, u⟩ ↦ by
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      one_apply_eq_self, map_smul, smul_sub, smul_smul, neg_mul, mul_neg, Complex.I_mul_I]
    ext
    · simp
    · simp only [Prod.snd_neg, neg_one_smul]; module
  sq_J := LinearMap.ext fun ⟨w, u⟩ ↦ by
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      one_apply_eq_self, map_sub]
    ext <;> simp; abel
  sq_K := LinearMap.ext fun ⟨w, u⟩ ↦ by
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      one_apply_eq_self, map_smul, map_add, map_sub, smul_sub, smul_add, smul_smul, neg_mul_neg,
      Complex.I_mul_I]
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> module
  comp_I_J := LinearMap.ext fun ⟨w, u⟩ ↦ by
    rw [mul_apply_eq_comp]
    ext
    · rfl
    · change Complex.I • (A (u - A w) - w) - (2 * Complex.I) • A (u - A w) =
        (-Complex.I) • (w + A (u - A w))
      module

@[simp, grind =] theorem splitHypercomplex_structI_apply (A : E →ₗ[ℂ] E) (x : E × E) :
    (splitHypercomplex A).structI x =
      ((-Complex.I) • x.1, Complex.I • x.2 - (2 * Complex.I) • A x.1) := by rfl

@[simp, grind =] theorem splitHypercomplex_structJ_apply (A : E →ₗ[ℂ] E) (x : E × E) :
    (splitHypercomplex A).structJ x = (x.2 - A x.1, A (x.2 - A x.1) - x.1) := by rfl

@[simp, grind =] theorem splitHypercomplex_structK_apply (A : E →ₗ[ℂ] E) (x : E × E) :
    (splitHypercomplex A).structK x =
      ((-Complex.I) • (x.2 - A x.1), (-Complex.I) • (x.1 + A (x.2 - A x.1))) := by rfl

/-- Action of `(splitHypercomplex A).structI` on vertical vectors: `I(v u) = i • v u`. -/
theorem splitHypercomplex_structI_splitVertical (A : E →ₗ[ℂ] E) (u : E) :
    (splitHypercomplex A).structI (splitVertical E u) = Complex.I • splitVertical E u := by
  ext <;> simp

/-- Action of `(splitHypercomplex A).structI` on horizontal vectors: `I(h w) = -i • h w`. -/
theorem splitHypercomplex_structI_splitHorizontal (A : E →ₗ[ℂ] E) (w : E) :
    (splitHypercomplex A).structI (splitHorizontal A w) =
      (-Complex.I) • splitHorizontal A w := by
  ext
  · simp
  · simp only [splitHypercomplex_structI_apply, splitHorizontal_apply, Prod.smul_snd]; module

/-- Action of `(splitHypercomplex A).structJ` on vertical vectors: `J(v u) = h u`. -/
theorem splitHypercomplex_structJ_splitVertical (A : E →ₗ[ℂ] E) (u : E) :
    (splitHypercomplex A).structJ (splitVertical E u) = splitHorizontal A u := by
  ext <;> simp

/-- Action of `(splitHypercomplex A).structJ` on horizontal vectors: `J(h w) = -v w`. -/
theorem splitHypercomplex_structJ_splitHorizontal (A : E →ₗ[ℂ] E) (w : E) :
    (splitHypercomplex A).structJ (splitHorizontal A w) = -splitVertical E w := by
  ext <;> simp

/-- The `+i`-eigenspace of `(splitHypercomplex A).structI` is `range (splitVertical E)`. -/
theorem splitHypercomplex_eigenspace_I (A : E →ₗ[ℂ] E) :
    Module.End.eigenspace (splitHypercomplex A).structI Complex.I =
      LinearMap.range (splitVertical E) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
  constructor
  · intro hx
    have h1 := congrArg Prod.fst hx
    simp only [splitHypercomplex_structI_apply, Prod.smul_fst] at h1
    have h2 : (2 * Complex.I) • x.1 = 0 := by
      rw [← sub_eq_zero] at h1; rw [← neg_eq_zero.mpr h1]; module
    have hx1 : x.1 = 0 :=
      (smul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    exact ⟨x.2, by ext <;> simp [hx1]⟩
  · rintro ⟨u, rfl⟩
    exact splitHypercomplex_structI_splitVertical A u

/-- The `-i`-eigenspace of `(splitHypercomplex A).structI` is `range (splitHorizontal A)`. -/
theorem splitHypercomplex_eigenspace_neg_I (A : E →ₗ[ℂ] E) :
    Module.End.eigenspace (splitHypercomplex A).structI (-Complex.I) =
      LinearMap.range (splitHorizontal A) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
  constructor
  · intro hx
    have h2 := congrArg Prod.snd hx
    simp only [splitHypercomplex_structI_apply, Prod.smul_snd] at h2
    have hdiff : (2 * Complex.I) • (x.2 - A x.1) = 0 := by
      rw [← sub_eq_zero] at h2; rw [← h2]; module
    have hx2 : x.2 = A x.1 := sub_eq_zero.mp
      ((smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    exact ⟨x.1, by ext <;> simp [hx2]⟩
  · rintro ⟨w, rfl⟩
    exact splitHypercomplex_structI_splitHorizontal A w

/-- Uniqueness of `splitHypercomplex A`: any `LinearComplexHypercomplex (E × E)` satisfying
`I(v u) = i v u`, `I(h w) = -i h w`, and `J(v u) = h u` equals `splitHypercomplex A`. -/
theorem eq_splitHypercomplex_of_apply (A : E →ₗ[ℂ] E)
    {H : LinearComplexHypercomplex (E × E)}
    (hIv : ∀ u, H.structI (splitVertical E u) = Complex.I • splitVertical E u)
    (hIh : ∀ w, H.structI (splitHorizontal A w) = (-Complex.I) • splitHorizontal A w)
    (hJv : ∀ u, H.structJ (splitVertical E u) = splitHorizontal A u) :
    H = splitHypercomplex A := by
  refine LinearComplexHypercomplex.ext_of_I_J (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · rw [prod_eq_splitHorizontal_add_splitVertical A x, map_add, map_add, hIh, hIv,
      splitHypercomplex_structI_splitHorizontal, splitHypercomplex_structI_splitVertical]
  · have hJh : ∀ w, H.structJ (splitHorizontal A w) = -splitVertical E w := fun w ↦ by
      rw [← hJv w, H.structJ_apply_structJ]
    rw [prod_eq_splitHorizontal_add_splitVertical A x, map_add, map_add, hJh, hJv,
      splitHypercomplex_structJ_splitHorizontal, splitHypercomplex_structJ_splitVertical]

/-- Canonical pullback symplectic form `(ω^♭)^*(Ω)` on `E × E`:
`omegaPullback ω (w₁, u₁) (w₂, u₂) = ω w₁ u₂ - ω w₂ u₁`. -/
def omegaPullback (ω : LinearMap.BilinForm ℂ E) : LinearMap.BilinForm ℂ (E × E) :=
  LinearMap.mk₂ ℂ (fun x y : E × E ↦ ω x.1 y.2 - ω y.1 x.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

@[simp, grind =] theorem omegaPullback_apply (ω : LinearMap.BilinForm ℂ E) (x y : E × E) :
    omegaPullback ω x y = ω x.1 y.2 - ω y.1 x.2 := by rfl

/-- `omegaPullback ω` is alternating for any bilinear form `ω`. -/
theorem omegaPullback_isAlt (ω : LinearMap.BilinForm ℂ E) : (omegaPullback ω).IsAlt :=
  fun _ ↦ sub_self _

/-- `omegaPullback ω` is nondegenerate whenever `ω` is nondegenerate. -/
theorem omegaPullback_nondegenerate {ω : LinearMap.BilinForm ℂ E} (hω : ω.Nondegenerate) :
    (omegaPullback ω).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx1 : x.1 = 0 := hω.1 x.1 fun u₂ ↦ by simpa using hx (0, u₂)
    have hx2 : x.2 = 0 := hω.2 x.2 fun w₂ ↦ neg_eq_zero.mp (by simpa using hx (w₂, 0))
    ext <;> simp [hx1, hx2]
  · have hy1 : y.1 = 0 := hω.1 y.1 fun u₁ ↦ neg_eq_zero.mp (by simpa using hy (0, u₁))
    have hy2 : y.2 = 0 := hω.2 y.2 fun w₁ ↦ by simpa using hy (w₁, 0)
    ext <;> simp [hy1, hy2]

/-- The fundamental two-form `Ω_I = (2i)⁻¹ • (ω^♭)^*(Ω)` on `E × E`. -/
noncomputable def omegaI (ω : LinearMap.BilinForm ℂ E) : LinearMap.BilinForm ℂ (E × E) :=
  (2 * Complex.I)⁻¹ • omegaPullback ω

/-- Defining formula for `omegaI`. -/
theorem omegaI_def (ω : LinearMap.BilinForm ℂ E) :
    omegaI ω = (2 * Complex.I)⁻¹ • omegaPullback ω := by rfl

@[simp, grind =] theorem omegaI_apply (ω : LinearMap.BilinForm ℂ E) (x y : E × E) :
    omegaI ω x y = (2 * Complex.I)⁻¹ * (ω x.1 y.2 - ω y.1 x.2) := by rfl

/-- `omegaI ω` is alternating. -/
theorem omegaI_isAlt (ω : LinearMap.BilinForm ℂ E) : (omegaI ω).IsAlt :=
  (omegaPullback_isAlt ω).smul _

/-- `omegaI ω` is nondegenerate whenever `ω` is nondegenerate. -/
theorem omegaI_nondegenerate {ω : LinearMap.BilinForm ℂ E} (hω : ω.Nondegenerate) :
    (omegaI ω).Nondegenerate :=
  (TauCeti.BilinForm.nondegenerate_smul_iff
    (IsRegular.of_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)))).mpr
    (omegaPullback_nondegenerate hω)

/-- The split-bundle complex bilinear metric `g(x, y) := Ω_I (-I x) y`. -/
noncomputable def splitMetric (ω : LinearMap.BilinForm ℂ E) (A : E →ₗ[ℂ] E) :
    LinearMap.BilinForm ℂ (E × E) :=
  (omegaI ω).compLeft (-(splitHypercomplex A).structI)

/-- Defining formula for `splitMetric`. -/
theorem splitMetric_def (ω : LinearMap.BilinForm ℂ E) (A : E →ₗ[ℂ] E) :
    splitMetric ω A = (omegaI ω).compLeft (-(splitHypercomplex A).structI) := by rfl

@[simp, grind =] theorem splitMetric_apply (ω : LinearMap.BilinForm ℂ E) (A : E →ₗ[ℂ] E)
    (x y : E × E) :
    splitMetric ω A x y = omegaI ω (-((splitHypercomplex A).structI x)) y := by rfl

/-- `splitMetric` vanishes on vertical vectors. -/
theorem splitMetric_splitVertical_splitVertical (ω : LinearMap.BilinForm ℂ E)
    (A : E →ₗ[ℂ] E) (u₁ u₂ : E) :
    splitMetric ω A (splitVertical E u₁) (splitVertical E u₂) = 0 := by simp

/-- Evaluating `2 * g (h w₁) (v w₂) = ω w₁ w₂`. -/
theorem two_mul_splitMetric_splitHorizontal_splitVertical (ω : LinearMap.BilinForm ℂ E)
    (A : E →ₗ[ℂ] E) (w₁ w₂ : E) :
    2 * splitMetric ω A (splitHorizontal A w₁) (splitVertical E w₂) = ω w₁ w₂ := by
  rw [splitMetric_apply, splitHypercomplex_structI_splitHorizontal, neg_smul, neg_neg,
    omegaI_apply]
  simp only [splitHorizontal_apply, splitVertical_apply, Prod.smul_fst, ω.smul_left,
    ω.zero_left, sub_zero]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2i]

/-- Evaluating `2 * g (v u₁) (h w₂) = ω w₂ u₁`. -/
theorem two_mul_splitMetric_splitVertical_splitHorizontal (ω : LinearMap.BilinForm ℂ E)
    (A : E →ₗ[ℂ] E) (u₁ w₂ : E) :
    2 * splitMetric ω A (splitVertical E u₁) (splitHorizontal A w₂) = ω w₂ u₁ := by
  rw [splitMetric_apply, splitHypercomplex_structI_splitVertical, omegaI_apply]
  simp only [splitVertical_apply, splitHorizontal_apply, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero, ω.zero_left, zero_sub, ω.neg_right,
    ω.smul_right, neg_neg]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2i]

/-- Evaluating `2 * g (h w₁) (h w₂) = ω w₁ (A w₂) - ω w₂ (A w₁)`. -/
theorem two_mul_splitMetric_splitHorizontal_splitHorizontal (ω : LinearMap.BilinForm ℂ E)
    (A : E →ₗ[ℂ] E) (w₁ w₂ : E) :
    2 * splitMetric ω A (splitHorizontal A w₁) (splitHorizontal A w₂) =
      ω w₁ (A w₂) - ω w₂ (A w₁) := by
  rw [splitMetric_apply, splitHypercomplex_structI_splitHorizontal, neg_smul, neg_neg,
    omegaI_apply]
  simp only [splitHorizontal_apply, Prod.smul_fst, Prod.smul_snd, ω.smul_left, ω.smul_right]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2i]

/-- Equivalence between symmetry of `splitMetric`, `I`-invariance of `omegaI`, Lagrangian vanishing
of `omegaI` on `splitHorizontal`, and `ω`-symmetry of `A`. -/
theorem splitMetric_isSymm_tfae {ω : LinearMap.BilinForm ℂ E} (hAlt : ω.IsAlt)
    (A : E →ₗ[ℂ] E) :
    List.TFAE
      [ (splitMetric ω A).IsSymm,
        ∀ x y : E × E,
          omegaI ω ((splitHypercomplex A).structI x) ((splitHypercomplex A).structI y) =
            omegaI ω x y,
        ∀ w₁ w₂ : E, omegaI ω (splitHorizontal A w₁) (splitHorizontal A w₂) = 0,
        ∀ w₁ w₂ : E, ω (A w₁) w₂ = ω (A w₂) w₁ ] := by
  have h12 : (splitMetric ω A).IsSymm ↔
      ∀ x y : E × E,
        omegaI ω ((splitHypercomplex A).structI x) ((splitHypercomplex A).structI y) =
          omegaI ω x y := by
    constructor
    · intro hSymm x y
      have heq := hSymm.eq (-(splitHypercomplex A).structI x) y
      have hneg : (splitHypercomplex A).structI (-(splitHypercomplex A).structI x) = x := by
        rw [LinearMap.map_neg, LinearComplexHypercomplex.structI_apply_structI, neg_neg]
      rw [splitMetric_apply, hneg, splitMetric_apply] at heq
      calc
        omegaI ω ((splitHypercomplex A).structI x) ((splitHypercomplex A).structI y)
            = -omegaI ω ((splitHypercomplex A).structI y) ((splitHypercomplex A).structI x) :=
          ((omegaI_isAlt ω).neg_eq _ _).symm
        _ = omegaI ω (-((splitHypercomplex A).structI y)) ((splitHypercomplex A).structI x) :=
          ((omegaI ω).neg_left _ _).symm
        _ = omegaI ω x y := by
          rw [← neg_neg (omegaI ω (-((splitHypercomplex A).structI y)) _),
            ← (omegaI ω).neg_right, ← heq, (omegaI ω).neg_left, neg_neg]
    · intro hInv
      refine ⟨fun x y ↦ ?_⟩
      have h1 := hInv (-(splitHypercomplex A).structI x) y
      have hneg : (splitHypercomplex A).structI (-(splitHypercomplex A).structI x) = x := by
        rw [LinearMap.map_neg, LinearComplexHypercomplex.structI_apply_structI, neg_neg]
      rw [hneg] at h1
      calc
        splitMetric ω A x y = omegaI ω (-((splitHypercomplex A).structI x)) y := rfl
        _ = omegaI ω x ((splitHypercomplex A).structI y) := h1.symm
        _ = -omegaI ω ((splitHypercomplex A).structI y) x := ((omegaI_isAlt ω).neg_eq _ _).symm
        _ = omegaI ω (-((splitHypercomplex A).structI y)) x := ((omegaI ω).neg_left _ _).symm
        _ = splitMetric ω A y x := rfl
  have h23 : (∀ x y : E × E,
      omegaI ω ((splitHypercomplex A).structI x) ((splitHypercomplex A).structI y) =
        omegaI ω x y) ↔
      ∀ w₁ w₂ : E, omegaI ω (splitHorizontal A w₁) (splitHorizontal A w₂) = 0 := by
    constructor
    · intro hInv w₁ w₂
      have h := hInv (splitHorizontal A w₁) (splitHorizontal A w₂)
      rw [splitHypercomplex_structI_splitHorizontal, splitHypercomplex_structI_splitHorizontal,
        (omegaI ω).smul_left, (omegaI ω).smul_right, ← mul_assoc, neg_mul_neg,
        Complex.I_mul_I, neg_one_mul] at h
      exact (mul_eq_zero.mp (by linear_combination -h :
        (2 : ℂ) * omegaI ω (splitHorizontal A w₁) (splitHorizontal A w₂) = 0)).resolve_left
        two_ne_zero
    · intro hLag x y
      rw [prod_eq_splitHorizontal_add_splitVertical A x,
        prod_eq_splitHorizontal_add_splitVertical A y]
      have hvx_vy : omegaI ω (splitVertical E (x.2 - A x.1))
          (splitVertical E (y.2 - A y.1)) = 0 := by simp [omegaI_apply]
      have hhx_hy : omegaI ω (splitHorizontal A x.1) (splitHorizontal A y.1) = 0 := hLag x.1 y.1
      simp only [map_add, LinearMap.add_apply, splitHypercomplex_structI_splitHorizontal,
        splitHypercomplex_structI_splitVertical, (omegaI ω).smul_left, (omegaI ω).smul_right,
        hhx_hy, hvx_vy, mul_zero, add_zero, zero_add]
      ring_nf; rw [Complex.I_sq]; ring
  have h34 : (∀ w₁ w₂ : E, omegaI ω (splitHorizontal A w₁) (splitHorizontal A w₂) = 0) ↔
      ∀ w₁ w₂ : E, ω (A w₁) w₂ = ω (A w₂) w₁ := by
    refine forall₂_congr fun w₁ w₂ ↦ ?_
    rw [omegaI_apply]
    simp only [splitHorizontal_apply, mul_eq_zero, inv_eq_zero, two_ne_zero, Complex.I_ne_zero,
      or_self, false_or, sub_eq_zero]
    rw [← hAlt.neg_eq (A w₂) w₁, ← hAlt.neg_eq (A w₁) w₂, neg_inj, eq_comm]
  tfae_finish

/-- Symmetry of `splitMetric ω A` holds if and only if `A` is `ω`-symmetric. -/
theorem splitMetric_isSymm_iff {ω : LinearMap.BilinForm ℂ E} (hAlt : ω.IsAlt)
    (A : E →ₗ[ℂ] E) :
    (splitMetric ω A).IsSymm ↔ ∀ w₁ w₂ : E, ω (A w₁) w₂ = ω (A w₂) w₁ :=
  (splitMetric_isSymm_tfae hAlt A).out 1 4

/-- Under `ω`-symmetry of `A`, `(splitHypercomplex A, splitMetric ω A)` is complex hyperhermitian.
-/
theorem splitHypercomplex_isComplexHyperhermitian {ω : LinearMap.BilinForm ℂ E} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) {A : E →ₗ[ℂ] E} (hSymm : ∀ w₁ w₂ : E, ω (A w₁) w₂ = ω (A w₂) w₁) :
    IsComplexHyperhermitian (splitHypercomplex A) (splitMetric ω A) := by
  have hgSymm : (splitMetric ω A).IsSymm := (splitMetric_isSymm_iff hAlt A).mpr hSymm
  have hΩInv : ∀ x y : E × E,
      omegaI ω ((splitHypercomplex A).structI x) ((splitHypercomplex A).structI y) =
        omegaI ω x y :=
    ((splitMetric_isSymm_tfae hAlt A).out 1 2).mp hgSymm
  have hgNondeg : (splitMetric ω A).Nondegenerate := by
    have hΩNondeg := omegaI_nondegenerate hNondeg
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hIx : (splitHypercomplex A).structI x = 0 := hΩNondeg.1 _ fun y ↦
        neg_eq_zero.mp (by simpa only [splitMetric_apply, (omegaI ω).neg_left] using hx y)
      exact (splitHypercomplex A).structI_injective (by simpa using hIx)
    · refine hΩNondeg.2 y fun x ↦ ?_
      simpa only [splitMetric_apply, LinearComplexHypercomplex.structI_apply_structI, neg_neg]
        using hy ((splitHypercomplex A).structI x)
  refine isComplexHyperhermitian_of_I_J hgSymm hgNondeg (fun x y ↦ ?_) (fun x y ↦ ?_)
  · calc
      splitMetric ω A ((splitHypercomplex A).structI x) ((splitHypercomplex A).structI y)
          = omegaI ω x ((splitHypercomplex A).structI y) := by
        simp only [splitMetric_apply, LinearComplexHypercomplex.structI_apply_structI, neg_neg]
      _ = omegaI ω ((splitHypercomplex A).structI x)
          ((splitHypercomplex A).structI ((splitHypercomplex A).structI y)) :=
        (hΩInv x ((splitHypercomplex A).structI y)).symm
      _ = omegaI ω (-((splitHypercomplex A).structI x)) y := by
        rw [LinearComplexHypercomplex.structI_apply_structI, map_neg, (omegaI ω).neg_left]
      _ = splitMetric ω A x y := rfl
  · rw [prod_eq_splitHorizontal_add_splitVertical A x,
      prod_eq_splitHorizontal_add_splitVertical A y]
    have hLag : ∀ w₁ w₂, splitMetric ω A (splitHorizontal A w₁) (splitHorizontal A w₂) = 0 := by
      intro w₁ w₂
      have h2 := two_mul_splitMetric_splitHorizontal_splitHorizontal ω A w₁ w₂
      have h0 : ω w₁ (A w₂) - ω w₂ (A w₁) = 0 := by
        rw [← hAlt.neg_eq (A w₂) w₁, ← hAlt.neg_eq (A w₁) w₂, hSymm w₁ w₂, sub_self]
      rw [h0] at h2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hneg_neg : ∀ a b, splitMetric ω A (-a) (-b) = splitMetric ω A a b := fun a b ↦ by
      rw [LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg]
    have h_hx_vy : splitMetric ω A (-splitVertical E x.1) (splitHorizontal A (y.2 - A y.1)) =
        splitMetric ω A (splitHorizontal A x.1) (splitVertical E (y.2 - A y.1)) := by
      refine mul_left_cancel₀ two_ne_zero ?_
      rw [LinearMap.BilinForm.neg_left, mul_neg,
        two_mul_splitMetric_splitVertical_splitHorizontal,
        two_mul_splitMetric_splitHorizontal_splitVertical]
      exact hAlt.neg_eq _ _
    have h_vx_hy : splitMetric ω A (splitHorizontal A (x.2 - A x.1)) (-splitVertical E y.1) =
        splitMetric ω A (splitVertical E (x.2 - A x.1)) (splitHorizontal A y.1) := by
      refine mul_left_cancel₀ two_ne_zero ?_
      rw [LinearMap.BilinForm.neg_right, mul_neg,
        two_mul_splitMetric_splitHorizontal_splitVertical,
        two_mul_splitMetric_splitVertical_splitHorizontal]
      exact hAlt.neg_eq _ _
    simp only [map_add, LinearMap.add_apply, splitHypercomplex_structJ_splitHorizontal,
      splitHypercomplex_structJ_splitVertical, hneg_neg, h_hx_vy, h_vx_hy, hLag,
      splitMetric_splitVertical_splitVertical]

/-- `formI` of `(splitHypercomplex A, splitMetric ω A)` equals `omegaI ω`. -/
@[simp] theorem formI_splitHypercomplex (ω : LinearMap.BilinForm ℂ E) (A : E →ₗ[ℂ] E) :
    (splitHypercomplex A).formI (splitMetric ω A) = omegaI ω :=
  LinearMap.BilinForm.ext fun x y ↦ by
    simp only [LinearComplexHypercomplex.formI_apply, splitMetric_apply,
      LinearComplexHypercomplex.structI_apply_structI, neg_neg]

/-- `formMinus` of `(splitHypercomplex A, splitMetric ω A)` equals `π^* ω`. -/
theorem formMinus_splitHypercomplex_apply {ω : LinearMap.BilinForm ℂ E} (hAlt : ω.IsAlt)
    (A : E →ₗ[ℂ] E) (x y : E × E) :
    (splitHypercomplex A).formMinus (splitMetric ω A) x y = ω x.1 y.1 := by
  rw [LinearComplexHypercomplex.formMinus_apply]
  have hx := prod_eq_splitHorizontal_add_splitVertical A x
  have hy := prod_eq_splitHorizontal_add_splitVertical A y
  have hNv : ((splitHypercomplex A).structJ - Complex.I • (splitHypercomplex A).structK)
      (splitVertical E (x.2 - A x.1)) = 0 :=
    LinearMap.mem_ker.mp (by
      rw [LinearComplexHypercomplex.ker_J_sub_I_smul_K, splitHypercomplex_eigenspace_I]
      exact ⟨x.2 - A x.1, rfl⟩)
  have hNh : ((splitHypercomplex A).structJ - Complex.I • (splitHypercomplex A).structK)
      (splitHorizontal A x.1) = (-2 : ℂ) • splitVertical E x.1 := by
    have hKh : (splitHypercomplex A).structK (splitHorizontal A x.1) =
        Complex.I • (splitHypercomplex A).structJ (splitHorizontal A x.1) := by
      rw [← neg_neg ((splitHypercomplex A).structK _),
        ← LinearComplexHypercomplex.structJ_apply_structI,
        splitHypercomplex_structI_splitHorizontal, map_smul, neg_smul, neg_neg]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hKh, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add, splitHypercomplex_structJ_splitHorizontal]
    rw [← two_smul ℂ, smul_neg, neg_smul]
  conv_lhs => rw [hx, map_add, hNh, hNv, add_zero, hy]
  simp only [map_add, map_smul, LinearMap.smul_apply, splitMetric_splitVertical_splitVertical,
    smul_eq_mul, mul_zero, add_zero]
  rw [show (-2 : ℂ) * splitMetric ω A (splitVertical E x.1) (splitHorizontal A y.1) =
      -(2 * splitMetric ω A (splitVertical E x.1) (splitHorizontal A y.1)) by ring,
    two_mul_splitMetric_splitVertical_splitHorizontal, hAlt.neg_eq]

/-- Converse uniqueness theorem: any complex hyperhermitian structure `(H, g)` on `E × E`
satisfying `formI H g = omegaI ω`, `formMinus H g x y = ω x.1 y.1`, and whose `+i`-eigenspace
of `I` equals `range (splitVertical E)` determines a unique `A : E →ₗ[ℂ] E` with
`range (splitHorizontal A) = eigenspace I (-i)`, which is `ω`-symmetric and satisfies
`H = splitHypercomplex A` and `g = splitMetric ω A`. -/
theorem existsUnique_splitHorizontal_of_formI_formMinus
    {ω : LinearMap.BilinForm ℂ E} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate)
    {H : LinearComplexHypercomplex (E × E)} {g : LinearMap.BilinForm ℂ (E × E)}
    (hH : IsComplexHyperhermitian H g) (hI : H.formI g = omegaI ω)
    (hMinus : ∀ x y : E × E, H.formMinus g x y = ω x.1 y.1)
    (hEig : Module.End.eigenspace H.structI Complex.I = LinearMap.range (splitVertical E)) :
    ∃! A : E →ₗ[ℂ] E,
      LinearMap.range (splitHorizontal A) = Module.End.eigenspace H.structI (-Complex.I) ∧
        (∀ w₁ w₂ : E, ω (A w₁) w₂ = ω (A w₂) w₁) ∧
        H = splitHypercomplex A ∧ g = splitMetric ω A := by
  have hCompl : IsCompl (LinearMap.range (splitVertical E))
      (Module.End.eigenspace H.structI (-Complex.I)) :=
    hEig ▸ H.isCompl_eigenspace_I_neg_I
  have hSection : ∀ w : E, ∃! y ∈ Module.End.eigenspace H.structI (-Complex.I), y.1 = w := by
    intro w
    obtain ⟨xp, hxp, xm, hxm, hsum⟩ :=
      Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : (w, (0 : E)) ∈ _)
    have hxp1 : xp.1 = 0 := by rcases hxp with ⟨u, hu⟩; simpa using congrArg Prod.fst hu.symm
    have hxm1 : xm.1 = w := by simpa [hxp1] using congrArg Prod.fst hsum
    refine ⟨xm, ⟨hxm, hxm1⟩, ?_⟩
    rintro y ⟨hy, hy1⟩
    have hdiff : y - xm ∈ LinearMap.range (splitVertical E) ⊓
        Module.End.eigenspace H.structI (-Complex.I) := by
      refine ⟨?_, Submodule.sub_mem _ hy hxm⟩
      rw [SetLike.mem_coe, ← ker_splitProj_eq_range_splitVertical, LinearMap.mem_ker]
      simp [hy1, hxm1]
    rw [hCompl.disjoint.eq_bot, Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff
  choose hFun hhProp using fun w ↦ (hSection w).exists
  have hhMem : ∀ w, hFun w ∈ Module.End.eigenspace H.structI (-Complex.I) := fun w ↦ (hhProp w).1
  have hhFst : ∀ w, (hFun w).1 = w := fun w ↦ (hhProp w).2
  let hMap : E →ₗ[ℂ] E × E :=
    { toFun := hFun
      map_add' := fun w₁ w₂ ↦ (hSection (w₁ + w₂)).unique ⟨hhMem _, hhFst _⟩
        ⟨Submodule.add_mem _ (hhMem w₁) (hhMem w₂), by simp [hhFst]⟩
      map_smul' := fun c w ↦ (hSection (c • w)).unique ⟨hhMem _, hhFst _⟩
        ⟨Submodule.smul_mem _ c (hhMem w), by simp [hhFst]⟩ }
  let A : E →ₗ[ℂ] E := (LinearMap.snd ℂ E E).comp hMap
  have hMap_eq : hMap = splitHorizontal A := LinearMap.ext fun w ↦ Prod.ext (hhFst w) rfl
  have hRange : LinearMap.range (splitHorizontal A) =
      Module.End.eigenspace H.structI (-Complex.I) := by
    rw [← hMap_eq]; ext y; rw [LinearMap.mem_range]
    exact ⟨by rintro ⟨w, rfl⟩; exact hhMem w,
      fun hy ↦ ⟨y.1, (hSection y.1).unique ⟨hhMem y.1, hhFst y.1⟩ ⟨hy, rfl⟩⟩⟩
  have hgFormula : ∀ x y : E × E, g x y = omegaI ω (-H.structI x) y := fun x y ↦ by
    calc
      g x y = g (H.structI (-H.structI x)) y := by simp [map_neg]
      _ = omegaI ω (-H.structI x) y := LinearMap.BilinForm.congr_fun hI (-H.structI x) y
  have hIv : ∀ u : E, H.structI (splitVertical E u) = Complex.I • splitVertical E u := fun u ↦ by
    rw [← Module.End.mem_eigenspace_iff, hEig]; exact ⟨u, rfl⟩
  have hIh : ∀ w : E, H.structI (splitHorizontal A w) =
      (-Complex.I) • splitHorizontal A w := fun w ↦ by
    rw [← Module.End.mem_eigenspace_iff, ← hRange]; exact ⟨w, rfl⟩
  have hJv : ∀ u : E, H.structJ (splitVertical E u) = splitHorizontal A u := by
    intro u
    obtain ⟨z, hz⟩ : H.structJ (splitHorizontal A u) ∈ LinearMap.range (splitVertical E) := by
      rw [← hEig, H.structJ_mem_eigenspace_I_iff, ← hRange]; exact ⟨u, rfl⟩
    have hKhu : H.structK (splitHorizontal A u) =
        Complex.I • H.structJ (splitHorizontal A u) := by
      rw [← neg_neg (H.structK _), ← H.structJ_apply_structI, hIh, map_smul, neg_smul, neg_neg]
    have h_formMinus : ∀ y₂ : E,
        H.formMinus g (splitHorizontal A u) (splitHorizontal A y₂) =
          (2 : ℂ) * g (splitVertical E z) (splitHorizontal A y₂) := fun y₂ ↦ by
      rw [LinearComplexHypercomplex.formMinus_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        hKhu, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ,
        g.smul_left, hz]
    have h_g_vz : ∀ y₂ : E,
        (2 : ℂ) * g (splitVertical E z) (splitHorizontal A y₂) = -ω z y₂ := fun y₂ ↦ by
      rw [hgFormula, hIv, omegaI_apply]
      simp only [splitVertical_apply, splitHorizontal_apply, Prod.fst_neg, Prod.snd_neg,
        Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero, ω.zero_left, zero_sub, ω.neg_right,
        ω.smul_right, neg_neg]
      have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      calc
        (2 : ℂ) * ((2 * Complex.I)⁻¹ * (Complex.I * ω y₂ z)) = ω y₂ z := by field_simp [h2i]
        _ = -ω z y₂ := (hAlt.neg_eq z y₂).symm
    have hz_eq : z = -u := by
      rw [← sub_eq_zero, sub_neg_eq_add]
      refine hNondeg.1 (z + u) fun y₂ ↦ ?_
      have h1 := hMinus (splitHorizontal A u) (splitHorizontal A y₂)
      rw [h_formMinus y₂, h_g_vz y₂] at h1
      simp only [splitHorizontal_apply] at h1
      rw [ω.add_left]
      linear_combination -h1
    have h_res := congrArg H.structJ (show H.structJ (splitHorizontal A u) = -splitVertical E u by
      rw [← hz, hz_eq, map_neg])
    rw [H.structJ_apply_structJ, map_neg, neg_inj] at h_res
    exact h_res.symm
  have hH_eq : H = splitHypercomplex A := eq_splitHypercomplex_of_apply A hIv hIh hJv
  have hg_eq : g = splitMetric ω A := LinearMap.BilinForm.ext fun x y ↦ by
    rw [hgFormula, hH_eq, splitMetric_apply]
  refine ⟨A, ⟨hRange, (splitMetric_isSymm_iff hAlt A).mp (hg_eq ▸ hH.isSymm), hH_eq, hg_eq⟩, ?_⟩
  rintro A' ⟨hRange', -, -, -⟩
  ext w
  have hw_mem : splitHorizontal A' w ∈ Module.End.eigenspace H.structI (-Complex.I) :=
    hRange' ▸ ⟨w, rfl⟩
  exact congrArg Prod.snd ((hSection w).unique ⟨hw_mem, rfl⟩ ⟨hhMem w, hhFst w⟩)

end SplitBundle

/-! ### Explicit flat complex hyperkähler model and non-symmetric counterexample -/

section Witnesses

/-- Standard complex symplectic form `ω(u, v) = u 0 * v 1 - u 1 * v 0` on `Fin 2 → ℂ`. -/
def flatComplexSymplecticForm : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  LinearMap.mk₂ ℂ (fun u v : Fin 2 → ℂ ↦ u 0 * v 1 - u 1 * v 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =] theorem flatComplexSymplecticForm_apply (u v : Fin 2 → ℂ) :
    flatComplexSymplecticForm u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- `flatComplexSymplecticForm` is alternating. -/
theorem stdSymplecticForm_isAlt : flatComplexSymplecticForm.IsAlt := fun u ↦ by
  simp [flatComplexSymplecticForm_apply, mul_comm]

/-- `flatComplexSymplecticForm` is nondegenerate. -/
theorem stdSymplecticForm_nondegenerate : flatComplexSymplecticForm.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    stdSymplecticForm_isAlt.isRefl).mpr fun u hu ↦ ?_
  have h0 : u 0 = 0 := by simpa using hu (fun i ↦ if i = 0 then 0 else 1)
  have h1 : u 1 = 0 := by
    simpa using neg_eq_zero.mp (by simpa using hu (fun i ↦ if i = 0 then 1 else 0))
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Explicit flat linear complex hypercomplex structure on `(Fin 2 → ℂ) × (Fin 2 → ℂ)`. -/
@[expose] def flatComplexHypercomplex :
    LinearComplexHypercomplex ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
  splitHypercomplex (0 : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ)

/-- Explicit flat complex hyperkähler metric on `(Fin 2 → ℂ) × (Fin 2 → ℂ)`. -/
noncomputable def flatComplexMetric :
    LinearMap.BilinForm ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
  splitMetric flatComplexSymplecticForm 0

/-- The flat model `(flatComplexHypercomplex, flatComplexMetric)` is complex hyperhermitian. -/
theorem flatComplexHyperhermitian :
    IsComplexHyperhermitian flatComplexHypercomplex flatComplexMetric :=
  splitHypercomplex_isComplexHyperhermitian stdSymplecticForm_isAlt
    stdSymplecticForm_nondegenerate fun _ _ ↦ by simp

/-- On the flat model, `formI` is nondegenerate. -/
theorem flatComplexHypercomplex_formI_nondegenerate :
    (flatComplexHypercomplex.formI flatComplexMetric).Nondegenerate :=
  flatComplexHyperhermitian.formI_nondegenerate

/-- On the flat model, `formMinus` is degenerate. -/
theorem flatComplexHypercomplex_not_formMinus_nondegenerate :
    ¬ (flatComplexHypercomplex.formMinus flatComplexMetric).Nondegenerate :=
  flatComplexHyperhermitian.not_formMinus_nondegenerate

/-- Concrete non-symmetric counterexample: taking `A = id` on `Fin 2 → ℂ` breaks `ω`-symmetry,
so `splitMetric flatComplexSymplecticForm LinearMap.id` is not symmetric. -/
theorem not_isSymm_splitMetric_id :
    ¬ (splitMetric flatComplexSymplecticForm
        (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ)).IsSymm := by
  rw [splitMetric_isSymm_iff stdSymplecticForm_isAlt]
  intro h
  have h01 := h (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then 0 else 1)
  simp only [LinearMap.id_apply, flatComplexSymplecticForm_apply] at h01
  norm_num at h01

/-- Concrete non-hyperhermitian witness:
`(splitHypercomplex id, splitMetric flatComplexSymplecticForm id)` fails
`IsComplexHyperhermitian`. -/
theorem not_isComplexHyperhermitian_splitHypercomplex_id :
    ¬ IsComplexHyperhermitian
        (splitHypercomplex (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ))
        (splitMetric flatComplexSymplecticForm (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ)) :=
  fun h ↦ not_isSymm_splitMetric_id h.isSymm

end Witnesses

end PaperLib.JoyceStructure

end
