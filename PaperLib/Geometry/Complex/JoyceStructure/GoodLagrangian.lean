/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.Geometry.Complex.JoyceStructure.ComplexHyperkahler
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

import TauCeti.Geometry.Manifold.VectorField.Related
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Good Complex Lagrangian Submanifolds, Special Kähler Non-Degeneracy, and Darboux Criteria

Non-degenerate complex Lagrangian subspaces with real structures and their special Kähler Hermitian
forms, naturality of Lie brackets for `f`-related vector fields, flatness and torus descent of
the induced normal connection on a good complex Lagrangian submanifold, and the Darboux third- and
coordinate-invariant fourth-derivative criteria for the Plebański potential.

## Main definitions

* `PaperLib.JoyceStructure.IsNondegenerateLagrangian`, `specialKahlerHermitian`: non-degeneracy
  `L ∩ R = ⊥` for a complex Lagrangian submodule `L` and real subspace `R`, and the special Kähler
  Hermitian form `ζ(u, v) = i · ω(u, conj v)`.
* `PaperLib.JoyceStructure.IsFRelated`, `bundleProj`, `pencilLift`: `f`-relatedness of vector
  fields, bundle projections, and `ν`-pencil horizontal lifts.
* `PaperLib.JoyceStructure.darbouxOmegaMatrix`, `darbouxEtaMatrix`, `darbouxSymplecticForm`,
  `darbouxBaseSubspace`, `darbouxNormalProj`, `fiberDeriv`, `darbouxHorizontalLift`,
  `darbouxProjectedLift`, `darbouxFiberCubic`, `directionalFiberDeriv4`: Darboux coordinates,
  iterated fiber partials, horizontal lifts, and fourth vertical derivatives.

## Main results

* `PaperLib.JoyceStructure.isNondegenerateLagrangian_iff_nondegenerate_specialKahlerHermitian`,
  `mkQ_comp_real_bijective_of_isCompl`: Hermitian non-degeneracy equivalence and real-subspace /
  lattice projection onto the quotient `E ⧸ L`.
* `PaperLib.JoyceStructure.isFRelated_lieBracket`, `mlieBracket_descend_of_flat`,
  `bundleProj_pencilLift`, `normalLift_lieBracket_of_flat`, `descend_lattice_invariant`:
  naturality of Lie brackets, `ε`-independence, flatness, and torus descent.
* `PaperLib.JoyceStructure.isLagrangian_darbouxBaseSubspace`,
  `darboux_goodLagrangian_iff_on`, `darboux_goodLagrangian_iff`,
  `fiberDeriv₄_add_darbouxFiberCubic`, `directionalFiberDeriv4_eq_zero_iff`: Darboux base
  Lagrangianity and third- and coordinate-invariant fourth-derivative criteria.

## References

* D. S. Freed, *Special Kähler manifolds*, Comm. Math. Phys. 203 (1999), 31–52,
  doi:10.1007/s002200050604.
* T. Bridgeland, I. A. B. Strachan, *Complex hyperkähler structures defined by Donaldson–Thomas
  invariants*, Lett. Math. Phys. 111 (2021), doi:10.1007/s11005-021-01388-z.
* T. Bridgeland, *Geometry from Donaldson–Thomas invariants*, Proc. Sympos. Pure Math. 103.2
  (2021), 1–66, doi:10.1090/pspum/103.2/01851.
* M. Dunajski, T. Moy, *Heavenly metrics, hyper-Lagrangians and Joyce structures*, J. Lond. Math.
  Soc. 110 (2024), doi:10.1112/jlms.13009.
* M. Dunajski, *Solitons, Instantons, and Twistors*, Oxford Univ. Press, 2009, ISBN 9780198570622.
* A. L. Besse, *Einstein Manifolds*, Springer, 1987, ISBN 3-540-15279-2.
-/

public section

namespace PaperLib.JoyceStructure

/-! ### Non-degenerate complex Lagrangians, special Kähler Hermitian form, and torus fibers -/

section NondegenerateLagrangian

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- A complex submodule `L` is a **non-degenerate complex Lagrangian** with respect to a complex
bilinear form `ω` and a real subspace `R` (modeling `T_M^ℝ`) if `L` is Lagrangian for `ω` and
`L ∩ R = ⊥`. -/
def IsNondegenerateLagrangian (ω : LinearMap.BilinForm ℂ E) (R : Submodule ℝ E)
    (L : Submodule ℂ E) : Prop :=
  PaperLib.LinearMap.BilinForm.IsLagrangian ω L ∧ L.restrictScalars ℝ ⊓ R = ⊥

theorem isNondegenerateLagrangian_iff (ω : LinearMap.BilinForm ℂ E)
    (R : Submodule ℝ E) (L : Submodule ℂ E) :
    IsNondegenerateLagrangian ω R L ↔
      PaperLib.LinearMap.BilinForm.IsLagrangian ω L ∧ ∀ x : E, x ∈ L → x ∈ R → x = 0 := by
  rw [IsNondegenerateLagrangian, eq_bot_iff]
  exact ⟨fun ⟨hL, hb⟩ ↦ ⟨hL, fun x hxL hxR ↦ (Submodule.mem_bot ℝ).mp (hb ⟨hxL, hxR⟩)⟩,
    fun ⟨hL, hz⟩ ↦ ⟨hL, fun x ⟨hxL, hxR⟩ ↦ (Submodule.mem_bot ℝ).mpr (hz x hxL hxR)⟩⟩

/-- The special Kähler Hermitian sesquilinear form `ζ(u, v) = i · ω(u, conj v)` associated to a
complex bilinear form `ω` and a conjugate-linear map `conj : V →ₗ⋆[ℂ] V`. -/
def specialKahlerHermitian {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : LinearMap.BilinForm ℂ V) (conj : V →ₗ⋆[ℂ] V) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun u v ↦ Complex.I * ω u (conj v))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, starRingEnd_apply]; ring)

@[simp, grind =] theorem specialKahlerHermitian_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : LinearMap.BilinForm ℂ V) (conj : V →ₗ⋆[ℂ] V) (u v : V) :
    specialKahlerHermitian ω conj u v = Complex.I * ω u (conj v) := by rfl

/-- When `ω` is alternating and real with respect to an anti-linear involution `conj`, the form
`specialKahlerHermitian ω conj` is Hermitian: `star (ζ u v) = ζ v u`. -/
theorem star_specialKahlerHermitian {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ω : LinearMap.BilinForm ℂ V} {conj : V →ₗ⋆[ℂ] V}
    (hAlt : ω.IsAlt) (hconj : ∀ x, conj (conj x) = x)
    (hωconj : ∀ x y, ω (conj x) (conj y) = star (ω x y)) (u v : V) :
    star (specialKahlerHermitian ω conj u v) = specialKahlerHermitian ω conj v u := by
  simp only [specialKahlerHermitian_apply, star_mul', Complex.star_def, Complex.conj_I]
  rw [← Complex.star_def, ← hωconj u (conj v), hconj v, ← hAlt.neg_eq v (conj u)]; ring

private lemma eq_zero_of_mem_of_conj_mem {R : Submodule ℝ E} {L : Submodule ℂ E}
    {conj : E →ₗ⋆[ℂ] E} (hconj : ∀ x, conj (conj x) = x) (hR : ∀ x, x ∈ R ↔ conj x = x)
    (hinf : L.restrictScalars ℝ ⊓ R = ⊥) {u : E} (hu : u ∈ L) (hcu : conj u ∈ L) : u = 0 := by
  have hplus_R : u + conj u ∈ R := (hR _).mpr (by rw [map_add, hconj, add_comm])
  have hminus_R : Complex.I • (u - conj u) ∈ R := (hR _).mpr <| by
    rw [LinearMap.map_smulₛₗ, map_sub, hconj, starRingEnd_apply, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have hplus0 : u + conj u = 0 :=
    (Submodule.mem_bot ℝ).mp (hinf ▸ ⟨L.add_mem hu hcu, hplus_R⟩)
  have hminus0 : Complex.I • (u - conj u) = 0 :=
    (Submodule.mem_bot ℝ).mp (hinf ▸ ⟨L.smul_mem Complex.I (L.sub_mem hu hcu), hminus_R⟩)
  have hsub0 : u - conj u = 0 := (smul_eq_zero.mp hminus0).resolve_left Complex.I_ne_zero
  have h2u : (2 : ℂ) • u = 0 := by
    have : (u + conj u) + (u - conj u) = (2 : ℂ) • u := by module
    rw [← this, hplus0, hsub0, add_zero]
  exact (smul_eq_zero.mp h2u).resolve_left two_ne_zero

/-- For a complex Lagrangian subspace `L` of an alternating real-compatible symplectic space
`(E, ω, conj)` with fixed real subspace `R = Fix(conj)`, `L ∩ R = ⊥` holds if and only if the
special Kähler Hermitian form `ζ(u, v) = i · ω(u, conj v)` restricts nondegenerately to `L`. -/
theorem inf_real_eq_bot_iff_nondegenerate_specialKahlerHermitian {ω : LinearMap.BilinForm ℂ E}
    {conj : E →ₗ⋆[ℂ] E} {R : Submodule ℝ E} {L : Submodule ℂ E}
    (hAlt : ω.IsAlt) (hconj : ∀ x, conj (conj x) = x)
    (hωconj : ∀ x y, ω (conj x) (conj y) = star (ω x y))
    (hR : ∀ x, x ∈ R ↔ conj x = x) (hL : PaperLib.LinearMap.BilinForm.IsLagrangian ω L) :
    L.restrictScalars ℝ ⊓ R = ⊥ ↔
      ((specialKahlerHermitian ω conj).domRestrict₁₂ L L).Nondegenerate := by
  have hLeq : ω.orthogonal L = L := hL.orthogonal_eq
  constructor
  · intro hinf
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hcu : conj (u : E) ∈ ω.orthogonal L := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro v hv
        have h0 := hu ⟨v, hv⟩
        simp only [LinearMap.domRestrict₁₂_apply, specialKahlerHermitian_apply, mul_eq_zero,
          Complex.I_ne_zero, false_or] at h0
        have hstar : ω (conj (u : E)) v = 0 := by
          have := congrArg star h0
          rw [← hωconj (u : E) (conj v), hconj v, star_zero] at this; exact this
        rw [← hAlt.neg_eq (conj (u : E)) v, hstar, neg_zero]
      have hcuL : conj (u : E) ∈ L := (SetLike.ext_iff.mp hLeq (conj (u : E))).mp hcu
      exact Subtype.ext (eq_zero_of_mem_of_conj_mem hconj hR hinf u.2 hcuL)
    · have hcv : conj (v : E) ∈ ω.orthogonal L := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro u hu
        have h0 := hv ⟨u, hu⟩
        simp only [LinearMap.domRestrict₁₂_apply, specialKahlerHermitian_apply, mul_eq_zero,
          Complex.I_ne_zero, false_or] at h0
        exact h0
      have hcvL : conj (v : E) ∈ L := (SetLike.ext_iff.mp hLeq (conj (v : E))).mp hcv
      exact Subtype.ext (eq_zero_of_mem_of_conj_mem hconj hR hinf v.2 hcvL)
  · intro hnd
    rw [eq_bot_iff]
    rintro v ⟨hvL, hvR⟩
    rw [Submodule.mem_bot]
    have hcv : conj v = v := (hR v).mp hvR
    exact congrArg Subtype.val <| hnd.2 ⟨v, hvL⟩ fun u ↦ by
      simp only [LinearMap.domRestrict₁₂_apply, specialKahlerHermitian_apply, hcv]
      rw [hL.apply_eq_zero u.2 hvL, mul_zero]

/-- Equivalence between `IsNondegenerateLagrangian ω R L` and being complex Lagrangian with a
nondegenerate restricted special Kähler Hermitian form. -/
theorem isNondegenerateLagrangian_iff_nondegenerate_specialKahlerHermitian
    {ω : LinearMap.BilinForm ℂ E} {conj : E →ₗ⋆[ℂ] E} {R : Submodule ℝ E} {L : Submodule ℂ E}
    (hAlt : ω.IsAlt) (hconj : ∀ x, conj (conj x) = x)
    (hωconj : ∀ x y, ω (conj x) (conj y) = star (ω x y))
    (hR : ∀ x, x ∈ R ↔ conj x = x) :
    IsNondegenerateLagrangian ω R L ↔
      PaperLib.LinearMap.BilinForm.IsLagrangian ω L ∧
        ((specialKahlerHermitian ω conj).domRestrict₁₂ L L).Nondegenerate :=
  ⟨fun ⟨hL, hinf⟩ ↦
      ⟨hL, (inf_real_eq_bot_iff_nondegenerate_specialKahlerHermitian hAlt hconj hωconj hR hL).mp
        hinf⟩,
    fun ⟨hL, hnd⟩ ↦
      ⟨hL, (inf_real_eq_bot_iff_nondegenerate_specialKahlerHermitian hAlt hconj hωconj hR hL).mpr
        hnd⟩⟩

/-- When `L ∩ R = ⊥`, the quotient projection `E →ₗ[ℂ] E ⧸ L` is injective on `R`. -/
theorem mkQ_injOn_real_of_inf_eq_bot {R : Submodule ℝ E} {L : Submodule ℂ E}
    (hinf : L.restrictScalars ℝ ⊓ R = ⊥) :
    Set.InjOn L.mkQ (R : Set E) := fun _ hx _ hy hxy ↦
  sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp
    (hinf ▸ ⟨(Submodule.Quotient.eq L).mp hxy, R.sub_mem hx hy⟩))

/-- The `ℝ`-linear map `R →ₗ[ℝ] E ⧸ L` induced by `L.mkQ` is injective whenever `L ∩ R = ⊥`. -/
theorem mkQ_comp_real_injective {R : Submodule ℝ E} {L : Submodule ℂ E}
    (hinf : L.restrictScalars ℝ ⊓ R = ⊥) :
    Function.Injective ((L.mkQ.restrictScalars ℝ).comp R.subtype) := fun x y hxy ↦
  Subtype.ext (mkQ_injOn_real_of_inf_eq_bot hinf x.2 y.2 hxy)

/-- When `L ∩ R = ⊥`, the quotient map `E → E ⧸ L` restricts injectively to any additive sublattice
`Λ ⊆ R`, yielding the fiber lattice `N_B^ℤ = k(T_M^ℤ)`. -/
theorem mkQ_injOn_lattice_of_inf_eq_bot {R : Submodule ℝ E} {L : Submodule ℂ E}
    (hinf : L.restrictScalars ℝ ⊓ R = ⊥) {Λ : AddSubgroup E} (hΛ : (Λ : Set E) ⊆ R) :
    Set.InjOn L.mkQ (Λ : Set E) :=
  (mkQ_injOn_real_of_inf_eq_bot hinf).mono hΛ

/-- For a non-degenerate complex Lagrangian `L` in a finite-dimensional complex symplectic space
with a real structure `E = R ⊕ i R`, the quotient map restricts to an `ℝ`-linear isomorphism
`R ≃ₗ[ℝ] E ⧸ L`, ensuring that a full lattice in `R` maps to a full lattice in `E ⧸ L`. -/
theorem mkQ_comp_real_bijective_of_isCompl [FiniteDimensional ℂ E]
    {ω : LinearMap.BilinForm ℂ E} (hω : ω.Nondegenerate) {R : Submodule ℝ E} {L : Submodule ℂ E}
    (hR : IsCompl R (R.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)))
    (hL : IsNondegenerateLagrangian ω R L) :
    Function.Bijective ((L.mkQ.restrictScalars ℝ).comp R.subtype) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hfinL : 2 * Module.finrank ℂ L = Module.finrank ℂ E := hL.1.two_mul_finrank hω
  have hfin_eq_R : Module.finrank ℝ (R.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) =
      Module.finrank ℝ R := by
    have hinjI : Function.Injective ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :=
      fun x y hxy ↦ sub_eq_zero.mp ((smul_eq_zero.mp
        (by rw [smul_sub, sub_eq_zero]; exact hxy : Complex.I • (x - y) = 0)).resolve_left
        Complex.I_ne_zero)
    exact (Submodule.equivMapOfInjective _ hinjI R).finrank_eq.symm
  have hfinE_R : Module.finrank ℝ E = 2 * Module.finrank ℝ R := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hR; rw [hfin_eq_R] at hsum; omega
  have hfinE_C : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
  have hfinQ_C : Module.finrank ℂ (E ⧸ L) + Module.finrank ℂ L = Module.finrank ℂ E :=
    Submodule.finrank_quotient_add_finrank L
  have hfinQ_R : Module.finrank ℝ (E ⧸ L) = 2 * Module.finrank ℂ (E ⧸ L) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (E ⧸ L), Complex.finrank_real_complex]
  have hinj := mkQ_comp_real_injective hL.2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hinj⟩

end NondegenerateLagrangian

/-! ### `f`-related vector fields, good Lagrangian descent, flatness, and lattice periodicity -/

section FRelatedAndDescent

section NormedFRelated

/-- Two vector fields `X : E → E` and `Y : F → F` are **`f`-related** along `f : E → F` if
`fderiv 𝕜 f x (X x) = Y (f x)` at every `x : E`. -/
def IsFRelated (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (X : E → E) (Y : F → F) : Prop :=
  ∀ x : E, fderiv 𝕜 f x (X x) = Y (f x)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem isFRelated_iff (f : E → F) (X : E → E) (Y : F → F) :
    IsFRelated 𝕜 f X Y ↔ ∀ x : E, fderiv 𝕜 f x (X x) = Y (f x) := by rfl

/-- Local naturality of the normed-space Lie bracket: if `f : E → F` has `minSmoothness 𝕜 2`
at `x` and differentiable vector fields `X₁, X₂` are `f`-related near `x` to `Y₁, Y₂`, then
`fderiv 𝕜 f x ([X₁, X₂] x) = [Y₁, Y₂] (f x)`. -/
theorem fderiv_lieBracket_of_eventually_isFRelated {n : WithTop ℕ∞} {f : E → F}
    {X₁ X₂ : E → E} {Y₁ Y₂ : F → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hX₁ : DifferentiableAt 𝕜 X₁ x) (hX₂ : DifferentiableAt 𝕜 X₂ x)
    (hY₁ : DifferentiableAt 𝕜 Y₁ (f x)) (hY₂ : DifferentiableAt 𝕜 Y₂ (f x))
    (h₁ : ∀ᶠ z in nhds x, fderiv 𝕜 f z (X₁ z) = Y₁ (f z))
    (h₂ : ∀ᶠ z in nhds x, fderiv 𝕜 f z (X₂ z) = Y₂ (f z)) :
    fderiv 𝕜 f x (VectorField.lieBracket 𝕜 X₁ X₂ x) =
      VectorField.lieBracket 𝕜 Y₁ Y₂ (f x) := by
  have h1n : (1 : WithTop ℕ∞) ≤ n :=
    ((by norm_num : (1 : WithTop ℕ∞) ≤ 2).trans le_minSmoothness).trans hn
  have hfd : DifferentiableAt 𝕜 f x := (hf.of_le h1n).differentiableAt one_ne_zero
  rw [VectorField.fderiv_apply_lieBracket hf hn hX₁ hX₂,
    Filter.EventuallyEq.fderiv_eq h₂, Filter.EventuallyEq.fderiv_eq h₁]
  change fderiv 𝕜 (Y₂ ∘ f) x (X₁ x) - fderiv 𝕜 (Y₁ ∘ f) x (X₂ x) = _
  rw [fderiv_comp x hY₂ hfd, fderiv_comp x hY₁ hfd]
  simp only [ContinuousLinearMap.comp_apply, h₁.self_of_nhds, h₂.self_of_nhds,
    VectorField.lieBracket]

/-- Global naturality of the normed-space Lie bracket: if `X₁, X₂` are `f`-related to `Y₁, Y₂`
along a `C²` map `f : E → F`, then `[X₁, X₂]` is `f`-related to `[Y₁, Y₂]`. -/
theorem isFRelated_lieBracket {n : WithTop ℕ∞} {f : E → F}
    {X₁ X₂ : E → E} {Y₁ Y₂ : F → F}
    (hf : ContDiff 𝕜 n f) (hn : minSmoothness 𝕜 2 ≤ n)
    (hX₁ : Differentiable 𝕜 X₁) (hX₂ : Differentiable 𝕜 X₂)
    (hY₁ : Differentiable 𝕜 Y₁) (hY₂ : Differentiable 𝕜 Y₂)
    (h₁ : IsFRelated 𝕜 f X₁ Y₁) (h₂ : IsFRelated 𝕜 f X₂ Y₂) :
    IsFRelated 𝕜 f (VectorField.lieBracket 𝕜 X₁ X₂) (VectorField.lieBracket 𝕜 Y₁ Y₂) :=
  fun x ↦ fderiv_lieBracket_of_eventually_isFRelated hf.contDiffAt hn (hX₁ x) (hX₂ x)
    (hY₁ (f x)) (hY₂ (f x)) (Filter.Eventually.of_forall h₁) (Filter.Eventually.of_forall h₂)

/-- On normed spaces, if `f : E → F` is surjective and `C²`, `X₁, X₂, X₁₂` satisfy
`[X₁, X₂] = X₁₂`, and they are `f`-related to `Y₁, Y₂, Y₁₂`, then `[Y₁, Y₂] = Y₁₂`. -/
theorem lieBracket_descend_of_isFRelated {n : WithTop ℕ∞} {f : E → F}
    {X₁ X₂ X₁₂ : E → E} {Y₁ Y₂ Y₁₂ : F → F}
    (hf : ContDiff 𝕜 n f) (hn : minSmoothness 𝕜 2 ≤ n) (hsurj : Function.Surjective f)
    (hX₁ : Differentiable 𝕜 X₁) (hX₂ : Differentiable 𝕜 X₂)
    (hY₁ : Differentiable 𝕜 Y₁) (hY₂ : Differentiable 𝕜 Y₂)
    (h₁ : IsFRelated 𝕜 f X₁ Y₁) (h₂ : IsFRelated 𝕜 f X₂ Y₂) (h₁₂ : IsFRelated 𝕜 f X₁₂ Y₁₂)
    (hflat : VectorField.lieBracket 𝕜 X₁ X₂ = X₁₂) :
    VectorField.lieBracket 𝕜 Y₁ Y₂ = Y₁₂ := by
  ext y; obtain ⟨x, rfl⟩ := hsurj y
  rw [← isFRelated_lieBracket hf hn hX₁ hX₂ hY₁ hY₂ h₁ h₂ x, hflat, h₁₂ x]

end NormedFRelated

section ManifoldDescent

open Manifold VectorField
open scoped ContDiff Manifold Topology

/-- Manifold descent of flatness: if `k : X → Y` is a surjective `C²` map of manifolds,
vector fields `H₁, H₂, H₁₂` on `X` satisfy `[H₁, H₂] = H₁₂`, and they are `k`-related to
differentiable vector fields `N₁, N₂, N₁₂` on `Y`, then `[N₁, N₂] = N₁₂`. -/
theorem mlieBracket_descend_of_flat {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I (minSmoothness 𝕜 2) Y]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J (minSmoothness 𝕜 2) X]
    {k : X → Y} {H₁ H₂ H₁₂ : Π x : X, TangentSpace J x}
    {N₁ N₂ N₁₂ : Π y : Y, TangentSpace I y}
    (hk : ContMDiff J I n k) (hn : minSmoothness 𝕜 2 ≤ n) (hsurj : Function.Surjective k)
    (hH₁ : ∀ x, MDifferentiableAt J J.tangent (T% H₁) x)
    (hH₂ : ∀ x, MDifferentiableAt J J.tangent (T% H₂) x)
    (hN₁ : ∀ y, MDifferentiableAt I I.tangent (T% N₁) y)
    (hN₂ : ∀ y, MDifferentiableAt I I.tangent (T% N₂) y)
    (hrel₁ : ∀ x, mfderiv J I k x (H₁ x) = N₁ (k x))
    (hrel₂ : ∀ x, mfderiv J I k x (H₂ x) = N₂ (k x))
    (hrel₁₂ : ∀ x, mfderiv J I k x (H₁₂ x) = N₁₂ (k x))
    (hflat : ∀ x, mlieBracket J H₁ H₂ x = H₁₂ x) :
    ∀ y : Y, mlieBracket I N₁ N₂ y = N₁₂ y := fun y ↦ by
  obtain ⟨x, rfl⟩ := hsurj y
  rw [← TauCeti.mfderiv_mlieBracket_of_eventually_related (hk x) hn (hH₁ x) (hH₂ x)
    (hN₁ (k x)) (hN₂ (k x)) (Filter.Eventually.of_forall hrel₁)
    (Filter.Eventually.of_forall hrel₂), hflat x, hrel₁₂ x]

end ManifoldDescent

section BundleDescent

variable {E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup N] [NormedSpace ℂ N]

/-- The bundle projection `k : B × E →L[ℂ] B × N`, `(b, θ) ↦ (b, q θ)` induced by a fiberwise
continuous linear map `q : E →L[ℂ] N`. -/
def bundleProj (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] (q : E →L[ℂ] N) :
    (B × E) →L[ℂ] (B × N) :=
  ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ B) q

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

@[simp, grind =] theorem bundleProj_apply (q : E →L[ℂ] N) (x : B × E) :
    bundleProj B q x = (x.1, q x.2) := by rfl

/-- The `ν`-pencil lift `h_c(w)(b, θ) = h(w)(b, θ) + c • (0, v(w b))` on `B × E` parameterized by
`c = ε⁻¹ ∈ ℂ`. -/
def pencilLift (h : (B → B) → (B × E → B × E)) (v : B →L[ℂ] E) (c : ℂ) (w : B → B)
    (x : B × E) : B × E :=
  h w x + c • (0, v (w x.1))

@[grind =] theorem pencilLift_apply (h : (B → B) → (B × E → B × E)) (v : B →L[ℂ] E) (c : ℂ)
    (w : B → B) (x : B × E) :
    pencilLift h v c w x = h w x + c • (0, v (w x.1)) := by rfl

/-- When `q ∘ v = 0` (i.e. `im(v) ⊆ ker(k) = T_B`), the pushforward `k_*(h_ε(w))` is independent of
`c = ε⁻¹` and equals `k_*(h(w))`. -/
theorem bundleProj_pencilLift (q : E →L[ℂ] N) (v : B →L[ℂ] E) (hqv : ∀ u : B, q (v u) = 0)
    (h : (B → B) → (B × E → B × E)) (c : ℂ) (w : B → B) (x : B × E) :
    fderiv ℂ (bundleProj B q) x (pencilLift h v c w x) = bundleProj B q (h w x) := by
  simp only [(bundleProj B q).fderiv, pencilLift_apply, map_add, map_smul, bundleProj_apply, hqv,
    show ((0 : B), (0 : N)) = 0 from rfl, smul_zero, add_zero]

/-- If `h` is a flat connection lift on `B × E` whose lifts along `w₁, w₂, [w₁, w₂]` descend along
a surjective bundle projection `bundleProj B q` to a normal connection `n` on `B × N`, then `n`
is flat: `[n(w₁), n(w₂)] = n([w₁, w₂])`. -/
theorem normalLift_lieBracket_of_flat (q : E →L[ℂ] N) (hq : Function.Surjective q)
    {h : (B → B) → (B × E → B × E)} {n : (B → B) → (B × N → B × N)} {w₁ w₂ : B → B}
    (hh₁ : Differentiable ℂ (h w₁)) (hh₂ : Differentiable ℂ (h w₂))
    (hn₁ : Differentiable ℂ (n w₁)) (hn₂ : Differentiable ℂ (n w₂))
    (hdesc₁ : IsFRelated ℂ (bundleProj B q) (h w₁) (n w₁))
    (hdesc₂ : IsFRelated ℂ (bundleProj B q) (h w₂) (n w₂))
    (hdesc₁₂ : IsFRelated ℂ (bundleProj B q) (h (VectorField.lieBracket ℂ w₁ w₂))
      (n (VectorField.lieBracket ℂ w₁ w₂)))
    (hflat : VectorField.lieBracket ℂ (h w₁) (h w₂) = h (VectorField.lieBracket ℂ w₁ w₂)) :
    VectorField.lieBracket ℂ (n w₁) (n w₂) = n (VectorField.lieBracket ℂ w₁ w₂) :=
  lieBracket_descend_of_isFRelated (bundleProj B q).contDiff le_top
    (fun ⟨b, η⟩ ↦ let ⟨θ, hθ⟩ := hq η; ⟨(b, θ), by simp [hθ]⟩)
    hh₁ hh₂ hn₁ hn₂ hdesc₁ hdesc₂ hdesc₁₂ hflat

/-- Lattice periodicity descent: if a vector field `H` on `B × E` is invariant under fiberwise
translation by `lam : E` and descends along `bundleProj B q` to `Y` on `B × N`, then `Y` is
invariant under fiberwise translation by `q lam : N`. -/
theorem descend_translation_invariant (q : E →L[ℂ] N) (hq : Function.Surjective q)
    {H : B × E → B × E} {Y : B × N → B × N}
    (hdesc : IsFRelated ℂ (bundleProj B q) H Y) {lam : E}
    (hinv : ∀ b : B, ∀ θ : E, H (b, θ + lam) = H (b, θ)) (b : B) (η : N) :
    Y (b, η + q lam) = Y (b, η) := by
  obtain ⟨θ, rfl⟩ := hq η
  have h1 := hdesc (b, θ + lam); have h2 := hdesc (b, θ)
  simp only [(bundleProj B q).fderiv, bundleProj_apply, map_add] at h1 h2
  rw [← h1, hinv b θ, h2]

/-- If a vector field `H` on `B × E` is invariant under fiberwise translations by a lattice
`Λ : AddSubgroup E` and descends along `bundleProj B q` to `Y` on `B × N`, then `Y` is invariant
under fiberwise translations by the projected lattice `Λ.map q.toAddMonoidHom`. -/
theorem descend_lattice_invariant (q : E →L[ℂ] N) (hq : Function.Surjective q)
    {H : B × E → B × E} {Y : B × N → B × N}
    (hdesc : IsFRelated ℂ (bundleProj B q) H Y) {Λ : AddSubgroup E}
    (hinv : ∀ lam ∈ Λ, ∀ b : B, ∀ θ : E, H (b, θ + lam) = H (b, θ)) :
    ∀ mu ∈ Λ.map q.toAddMonoidHom, ∀ b : B, ∀ η : N, Y (b, η + mu) = Y (b, η) := by
  rintro mu ⟨lam, hlam, rfl⟩ b η
  exact descend_translation_invariant q hq hdesc (hinv lam hlam) b η

end BundleDescent

end FRelatedAndDescent

/-! ### Darboux coordinate criterion and invariant fourth-derivative criterion -/

section DarbouxCriterion

/-- Standard Darboux symplectic matrix `ω_{pq}` on `Fin (d + d)`: `+1` for `q = p + d`, `-1` for
`p = q + d`, and `0` otherwise. -/
def darbouxOmegaMatrix (d : ℕ) : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
  Matrix.of fun p q ↦ if p.1 + d = q.1 then 1 else if q.1 + d = p.1 then -1 else 0

/-- Inverse Darboux Poisson matrix `η = -ω` on `Fin (d + d)`: `-1` for `q = p + d`, `+1` for
`p = q + d`, and `0` otherwise. -/
def darbouxEtaMatrix (d : ℕ) : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
  -darbouxOmegaMatrix d

@[simp, grind =] theorem darbouxOmegaMatrix_apply (d : ℕ) (p q : Fin (d + d)) :
    darbouxOmegaMatrix d p q =
      if p.1 + d = q.1 then 1 else if q.1 + d = p.1 then -1 else 0 := by rfl

@[simp, grind =] theorem darbouxEtaMatrix_apply (d : ℕ) (p q : Fin (d + d)) :
    darbouxEtaMatrix d p q = -darbouxOmegaMatrix d p q := by rfl

/-- `darbouxOmegaMatrix d` is skew-symmetric: `ω.transpose = -ω`. -/
theorem darbouxOmegaMatrix_transpose (d : ℕ) :
    (darbouxOmegaMatrix d).transpose = -darbouxOmegaMatrix d := by
  ext p q
  simp only [Matrix.transpose_apply, Matrix.neg_apply, darbouxOmegaMatrix_apply]
  by_cases h1 : q.1 + d = p.1
  · have h2 : ¬ p.1 + d = q.1 := by omega
    simp [h1, h2]
  · by_cases h2 : p.1 + d = q.1 <;> simp [h1, h2]

private lemma exists_castAdd_or_addNat {d : ℕ} (p : Fin (d + d)) :
    (∃ i : Fin d, p = Fin.castAdd d i) ∨ (∃ j : Fin d, p = j.addNat d) := by
  by_cases hp : p.1 < d
  · exact Or.inl ⟨⟨p.1, hp⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨p.1 - d, by omega⟩, Fin.ext (by simp; omega)⟩

private lemma castAdd_ne_addNat {d : ℕ} (i j : Fin d) : Fin.castAdd d i ≠ j.addNat d := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private lemma addNat_inj {d : ℕ} {i j : Fin d} (h : i.addNat d = j.addNat d) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

private lemma darbouxOmegaMatrix_cc (d : ℕ) (i j : Fin d) :
    darbouxOmegaMatrix d (Fin.castAdd d i) (Fin.castAdd d j) = 0 := by
  simp only [darbouxOmegaMatrix_apply, Fin.val_castAdd]; split_ifs <;> first | rfl | omega

private lemma darbouxOmegaMatrix_aa (d : ℕ) (i j : Fin d) :
    darbouxOmegaMatrix d (i.addNat d) (j.addNat d) = 0 := by
  simp only [darbouxOmegaMatrix_apply, Fin.val_addNat]; split_ifs <;> first | rfl | omega

private lemma darbouxOmegaMatrix_ca (d : ℕ) (i j : Fin d) :
    darbouxOmegaMatrix d (Fin.castAdd d i) (j.addNat d) = if i = j then 1 else 0 := by
  simp only [darbouxOmegaMatrix_apply, Fin.val_castAdd, Fin.val_addNat]
  split_ifs <;> first | rfl | omega

private lemma darbouxOmegaMatrix_ac (d : ℕ) (i j : Fin d) :
    darbouxOmegaMatrix d (i.addNat d) (Fin.castAdd d j) = if i = j then -1 else 0 := by
  simp only [darbouxOmegaMatrix_apply, Fin.val_castAdd, Fin.val_addNat]
  split_ifs <;> first | rfl | omega

private lemma sum_univ_add_addNat {d : ℕ} (f : Fin (d + d) → ℂ) :
    ∑ p : Fin (d + d), f p = (∑ i : Fin d, f (Fin.castAdd d i)) + ∑ j : Fin d, f (j.addNat d) := by
  rw [Fin.sum_univ_add]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [Nat.add_comm]))

/-- Right inverse identity `darbouxOmegaMatrix d * darbouxEtaMatrix d = 1`. -/
theorem darbouxOmegaMatrix_mul_eta (d : ℕ) :
    darbouxOmegaMatrix d * darbouxEtaMatrix d = 1 := by
  ext p r
  simp only [Matrix.mul_apply, darbouxEtaMatrix_apply, Matrix.one_apply, sum_univ_add_addNat]
  rcases exists_castAdd_or_addNat p with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases exists_castAdd_or_addNat r with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [darbouxOmegaMatrix_cc, darbouxOmegaMatrix_ca, darbouxOmegaMatrix_ac,
      Fin.castAdd_inj, neg_zero, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    by_cases hij : i = j <;> simp [hij]
  · simp only [darbouxOmegaMatrix_cc, darbouxOmegaMatrix_ca, darbouxOmegaMatrix_aa,
      castAdd_ne_addNat, ↓reduceIte, neg_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [darbouxOmegaMatrix_cc, darbouxOmegaMatrix_ac, darbouxOmegaMatrix_aa,
      (castAdd_ne_addNat j i).symm, ↓reduceIte, neg_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  · simp only [darbouxOmegaMatrix_ca, darbouxOmegaMatrix_ac, darbouxOmegaMatrix_aa,
      neg_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i.addNat d ≠ j.addNat d from fun h ↦ hij (addNat_inj h)]

/-- Left inverse identity `darbouxEtaMatrix d * darbouxOmegaMatrix d = 1`. -/
theorem darbouxEtaMatrix_mul_omega (d : ℕ) :
    darbouxEtaMatrix d * darbouxOmegaMatrix d = 1 := by
  have h := darbouxOmegaMatrix_mul_eta d
  rw [darbouxEtaMatrix, Matrix.mul_neg] at h
  rw [darbouxEtaMatrix, Matrix.neg_mul]; exact h

/-- Standard Darboux complex symplectic bilinear form on `Fin (d + d) → ℂ`,
`ω(u, v) = ∑ i : Fin d, (u (castAdd d i) * v (i.addNat d) - u (i.addNat d) * v (castAdd d i))`. -/
def darbouxSymplecticForm (d : ℕ) : LinearMap.BilinForm ℂ (Fin (d + d) → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun u v ↦ ∑ i : Fin d,
      (u (Fin.castAdd d i) * v (i.addNat d) - u (i.addNat d) * v (Fin.castAdd d i)))
    (fun _ _ _ ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp, grind =] theorem darbouxSymplecticForm_apply (d : ℕ) (u v : Fin (d + d) → ℂ) :
    darbouxSymplecticForm d u v = ∑ i : Fin d,
      (u (Fin.castAdd d i) * v (i.addNat d) - u (i.addNat d) * v (Fin.castAdd d i)) := by rfl

/-- `darbouxSymplecticForm d` matches the matrix form `∑ p, ∑ q, ω_{pq} u_p v_q`. -/
theorem darbouxSymplecticForm_eq_matrix_sum (d : ℕ) (u v : Fin (d + d) → ℂ) :
    darbouxSymplecticForm d u v =
      ∑ p : Fin (d + d), ∑ q : Fin (d + d), darbouxOmegaMatrix d p q * u p * v q := by
  simp only [sum_univ_add_addNat, darbouxOmegaMatrix_cc, darbouxOmegaMatrix_ca,
    darbouxOmegaMatrix_ac, darbouxOmegaMatrix_aa, zero_mul, zero_add, add_zero, ite_mul, one_mul,
    neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, darbouxSymplecticForm_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `darbouxSymplecticForm d` is alternating. -/
theorem darbouxSymplecticForm_isAlt (d : ℕ) : (darbouxSymplecticForm d).IsAlt := fun _ ↦ by
  simp only [darbouxSymplecticForm_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- `darbouxSymplecticForm d` is nondegenerate. -/
theorem darbouxSymplecticForm_nondegenerate (d : ℕ) : (darbouxSymplecticForm d).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (darbouxSymplecticForm_isAlt d).isRefl).mpr fun u hu ↦ ?_
  ext p
  rcases exists_castAdd_or_addNat p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have h := hu (Pi.single (i.addNat d) 1)
    simp only [darbouxSymplecticForm_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [castAdd_ne_addNat] using h
    · intro j _ hji
      simp [Pi.single_eq_of_ne (fun heq ↦ hji (addNat_inj heq)),
        Pi.single_eq_of_ne (castAdd_ne_addNat j i)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have h := hu (Pi.single (Fin.castAdd d i) 1)
    simp only [darbouxSymplecticForm_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [(castAdd_ne_addNat i i).symm] using h
    · intro j _ hji
      simp [Pi.single_eq_of_ne (castAdd_ne_addNat i j).symm,
        Pi.single_eq_of_ne (fun heq ↦ hji (Fin.castAdd_inj.mp heq))]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Standard Darboux Lagrangian subspace `B = {z : Fin (d + d) → ℂ | ∀ j, z (j.addNat d) = 0}`. -/
def darbouxBaseSubspace (d : ℕ) : Submodule ℂ (Fin (d + d) → ℂ) where
  carrier := {z | ∀ j : Fin d, z (j.addNat d) = 0}
  add_mem' ha hb j := by simp only [Pi.add_apply, ha j, hb j, add_zero]
  zero_mem' _ := rfl
  smul_mem' _ _ ha j := by simp only [Pi.smul_apply, ha j, smul_zero]

@[simp, grind =] theorem mem_darbouxBaseSubspace (d : ℕ) (z : Fin (d + d) → ℂ) :
    z ∈ darbouxBaseSubspace d ↔ ∀ j : Fin d, z (j.addNat d) = 0 := Iff.rfl

/-- `darbouxBaseSubspace d` is a Lagrangian subspace for `darbouxSymplecticForm d`. -/
theorem isLagrangian_darbouxBaseSubspace (d : ℕ) :
    PaperLib.LinearMap.BilinForm.IsLagrangian (darbouxSymplecticForm d)
      (darbouxBaseSubspace d) := by
  rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]
  ext z
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_darbouxBaseSubspace]
  constructor
  · intro hz j
    have hj := hz (Pi.single (Fin.castAdd d j) 1) fun k ↦
      Pi.single_eq_of_ne (castAdd_ne_addNat j k).symm _
    simp only [darbouxSymplecticForm_apply] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa [(castAdd_ne_addNat j j).symm] using hj
    · intro i _ hij
      simp [Pi.single_eq_of_ne (fun h ↦ hij (Fin.castAdd_inj.mp h)),
        Pi.single_eq_of_ne (castAdd_ne_addNat j i).symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro hz u hu
    rw [mem_darbouxBaseSubspace] at hu; simp only [darbouxSymplecticForm_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hz i, hu i]

/-- Fiberwise normal projection `k : (Fin (d + d) → ℂ) →L[ℂ] (Fin d → ℂ)` taking the last `d`
coordinates `θ ↦ (j ↦ θ (j.addNat d))`. -/
noncomputable def darbouxNormalProj (d : ℕ) : (Fin (d + d) → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (j.addNat d)

@[simp, grind =] theorem darbouxNormalProj_apply (d : ℕ) (θ : Fin (d + d) → ℂ) (j : Fin d) :
    darbouxNormalProj d θ j = θ (j.addNat d) := by rfl

/-- First coordinate partial derivative `∂F / ∂θ_p` on `Fin n → ℂ`. -/
noncomputable def fiberDeriv {n : ℕ} (F : (Fin n → ℂ) → ℂ) (p : Fin n) (θ : Fin n → ℂ) : ℂ :=
  fderiv ℂ F θ (Pi.single p 1)

/-- Second coordinate partial derivative `∂²F / (∂θ_p ∂θ_q)` on `Fin n → ℂ`. -/
noncomputable def fiberDeriv₂ {n : ℕ} (F : (Fin n → ℂ) → ℂ) (p q : Fin n) (θ : Fin n → ℂ) : ℂ :=
  fiberDeriv (fiberDeriv F p) q θ

/-- Third coordinate partial derivative `∂³F / (∂θ_p ∂θ_q ∂θ_r)` on `Fin n → ℂ`. -/
noncomputable def fiberDeriv₃ {n : ℕ} (F : (Fin n → ℂ) → ℂ) (p q r : Fin n) (θ : Fin n → ℂ) : ℂ :=
  fiberDeriv (fiberDeriv₂ F p q) r θ

/-- Fourth coordinate partial derivative `∂⁴F / (∂θ_p ∂θ_q ∂θ_r ∂θ_s)` on `Fin n → ℂ`. -/
noncomputable def fiberDeriv₄ {n : ℕ} (F : (Fin n → ℂ) → ℂ) (p q r s : Fin n)
    (θ : Fin n → ℂ) : ℂ :=
  fiberDeriv (fiberDeriv₃ F p q r) s θ

/-- Fiber component of the Darboux horizontal lift `h(∂_{z_i})` for a Plebański potential
`W(z, θ)`: `q ↦ ∑ p, η_{pq} · ∂²W / (∂θ_i ∂θ_p)`. -/
noncomputable def darbouxHorizontalLift {d : ℕ}
    (W : (Fin (d + d) → ℂ) → (Fin (d + d) → ℂ) → ℂ) (z : Fin (d + d) → ℂ) (i : Fin d)
    (θ : Fin (d + d) → ℂ) : Fin (d + d) → ℂ :=
  fun q ↦ ∑ p : Fin (d + d), darbouxEtaMatrix d p q * fiberDeriv₂ (W z) (Fin.castAdd d i) p θ

/-- Normal-bundle projection `k_*(h(∂_{z_i}))` of the Darboux horizontal lift along `B`. -/
noncomputable def darbouxProjectedLift {d : ℕ}
    (W : (Fin (d + d) → ℂ) → (Fin (d + d) → ℂ) → ℂ) (z : Fin (d + d) → ℂ) (i : Fin d)
    (θ : Fin (d + d) → ℂ) : Fin d → ℂ :=
  darbouxNormalProj d (darbouxHorizontalLift W z i θ)

/-- The `j`-th tangential fiber component of `h(∂_{z_i})` equals
`+ ∂²W / (∂θ_i ∂θ_{j+d})`. -/
theorem darbouxHorizontalLift_castAdd {d : ℕ}
    (W : (Fin (d + d) → ℂ) → (Fin (d + d) → ℂ) → ℂ) (z : Fin (d + d) → ℂ) (i j : Fin d)
    (θ : Fin (d + d) → ℂ) :
    darbouxHorizontalLift W z i θ (Fin.castAdd d j) =
      fiberDeriv₂ (W z) (Fin.castAdd d i) (j.addNat d) θ := by
  simp only [darbouxHorizontalLift, darbouxEtaMatrix_apply, sum_univ_add_addNat,
    darbouxOmegaMatrix_cc, darbouxOmegaMatrix_ac, neg_zero, zero_mul, Finset.sum_const_zero,
    zero_add]
  rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

/-- The `j`-th normal fiber component of `k_*(h(∂_{z_i}))` equals `- ∂²W / (∂θ_i ∂θ_j)`. -/
@[simp, grind =] theorem darbouxProjectedLift_apply {d : ℕ}
    (W : (Fin (d + d) → ℂ) → (Fin (d + d) → ℂ) → ℂ) (z : Fin (d + d) → ℂ) (i j : Fin d)
    (θ : Fin (d + d) → ℂ) :
    darbouxProjectedLift W z i θ j =
      -fiberDeriv₂ (W z) (Fin.castAdd d i) (Fin.castAdd d j) θ := by
  simp only [darbouxProjectedLift, darbouxNormalProj_apply, darbouxHorizontalLift,
    darbouxEtaMatrix_apply, sum_univ_add_addNat, darbouxOmegaMatrix_ca, darbouxOmegaMatrix_aa,
    neg_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

private lemma contDiffAt_fiberDeriv {n : ℕ} {m : WithTop ℕ∞} {F : (Fin n → ℂ) → ℂ} {p : Fin n}
    {θ : Fin n → ℂ} (hF : ContDiffAt ℂ (m + 1) F θ) : ContDiffAt ℂ m (fiberDeriv F p) θ :=
  (hF.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma contDiff_fiberDeriv {n : ℕ} {m : WithTop ℕ∞} {F : (Fin n → ℂ) → ℂ} {p : Fin n}
    (hF : ContDiff ℂ (m + 1) F) : ContDiff ℂ m (fiberDeriv F p) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_fiberDeriv hF.contDiffAt

private lemma contDiff_coord {n : ℕ} {m : WithTop ℕ∞} (a : Fin n) :
    ContDiff ℂ m (fun x : Fin n → ℂ ↦ x a) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a).contDiff

private lemma differentiableAt_coord {n : ℕ} (a : Fin n) (θ : Fin n → ℂ) :
    DifferentiableAt ℂ (fun x : Fin n → ℂ ↦ x a) θ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a).differentiableAt

private lemma append_addNat {d : ℕ} (u v : Fin d → ℂ) (j : Fin d) :
    Fin.append u v (j.addNat d) = v j := by
  rw [show j.addNat d = Fin.natAdd d j from Fin.ext (by simp [Nat.add_comm]), Fin.append_right]

private noncomputable def darbouxLeftEmbed (d : ℕ) : (Fin d → ℂ) →L[ℂ] (Fin (d + d) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Fin.append u 0
      map_add' := fun _ _ ↦ funext fun p ↦ by
        rcases exists_castAdd_or_addNat p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [append_addNat]
      map_smul' := fun _ _ ↦ funext fun p ↦ by
        rcases exists_castAdd_or_addNat p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [append_addNat] }

private lemma darbouxLeftEmbed_single (d : ℕ) (k : Fin d) :
    darbouxLeftEmbed d (Pi.single k 1) = Pi.single (Fin.castAdd d k) 1 := by
  ext p
  rcases exists_castAdd_or_addNat p with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · change Fin.append (Pi.single k (1 : ℂ)) 0 (Fin.castAdd d i) = _
    rw [Fin.append_left]
    by_cases hik : i = k
    · subst hik; simp
    · simp [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne (fun h ↦ hik (Fin.castAdd_inj.mp h))]
  · change Fin.append (Pi.single k (1 : ℂ)) 0 (j.addNat d) = _
    rw [append_addNat, Pi.zero_apply, Pi.single_eq_of_ne (castAdd_ne_addNat k j).symm]

private lemma append_eq_leftEmbed_add (d : ℕ) (u v : Fin d → ℂ) :
    Fin.append u v = darbouxLeftEmbed d u + Fin.append 0 v := funext fun p ↦ by
  rcases exists_castAdd_or_addNat p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    (change Fin.append u v _ = Fin.append u 0 _ + Fin.append 0 v _; simp [append_addNat])

private lemma append_split_eq (d : ℕ) (θ : Fin (d + d) → ℂ) :
    Fin.append (fun a ↦ θ (Fin.castAdd d a)) (fun a ↦ θ (a.addNat d)) = θ := funext fun p ↦ by
  rcases exists_castAdd_or_addNat p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [append_addNat]

private lemma fderiv_comp_append_apply {d : ℕ} {g : (Fin (d + d) → ℂ) → ℂ} {u v : Fin d → ℂ}
    (hg : DifferentiableAt ℂ g (Fin.append u v)) (k : Fin d) :
    fderiv ℂ (fun u' ↦ g (Fin.append u' v)) u (Pi.single k 1) =
      fiberDeriv g (Fin.castAdd d k) (Fin.append u v) := by
  rw [show (fun u' ↦ g (Fin.append u' v)) =
      g ∘ (fun u' ↦ darbouxLeftEmbed d u' + Fin.append 0 v) from
    funext fun u' ↦ congrArg g (append_eq_leftEmbed_add d u' v)]
  have hg' : HasFDerivAt g (fderiv ℂ g (Fin.append u v)) (darbouxLeftEmbed d u + Fin.append 0 v) :=
    by rw [← append_eq_leftEmbed_add]; exact hg.hasFDerivAt
  rw [(hg'.comp u ((darbouxLeftEmbed d).hasFDerivAt.add_const (Fin.append 0 v))).fderiv,
    ContinuousLinearMap.comp_apply, darbouxLeftEmbed_single, fiberDeriv]

private lemma const_on_append_iff_fiberDeriv_eq_zero {d : ℕ} {g : (Fin (d + d) → ℂ) → ℂ}
    {U : Set (Fin d → ℂ)} {v : Fin d → ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hg : ∀ u ∈ U, DifferentiableAt ℂ g (Fin.append u v)) :
    (∀ u₁ ∈ U, ∀ u₂ ∈ U, g (Fin.append u₁ v) = g (Fin.append u₂ v)) ↔
      ∀ k : Fin d, ∀ u ∈ U, fiberDeriv g (Fin.castAdd d k) (Fin.append u v) = 0 := by
  have hdiffU : DifferentiableOn ℂ (fun u ↦ g (Fin.append u v)) U := fun u hu ↦ by
    rw [show (fun u' ↦ g (Fin.append u' v)) =
        g ∘ (fun u' ↦ darbouxLeftEmbed d u' + Fin.append 0 v) from
      funext fun u' ↦ congrArg g (append_eq_leftEmbed_add d u' v)]
    have hg' : DifferentiableAt ℂ g (darbouxLeftEmbed d u + Fin.append 0 v) := by
      rw [← append_eq_leftEmbed_add]; exact hg u hu
    exact (hg'.comp u ((darbouxLeftEmbed d).differentiableAt.add_const _)).differentiableWithinAt
  constructor
  · intro hconst k u hu
    have hev : (fun u' ↦ g (Fin.append u' v)) =ᶠ[nhds u] (fun _ ↦ g (Fin.append u v)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hu) fun u' hu' ↦ hconst u' hu' u hu
    rw [← fderiv_comp_append_apply (hg u hu) k, hev.fderiv_eq, fderiv_const_apply]; rfl
  · intro hzero u₁ hu₁ u₂ hu₂
    refine hU_open.is_const_of_fderiv_eq_zero hU_conn hdiffU (fun u hu ↦ ?_) hu₁ hu₂
    ext w
    have hw : w = ∑ k : Fin d, w k • Pi.single k (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, fderiv_comp_append_apply (hg u hu), hzero _ u hu, smul_zero,
      Finset.sum_const_zero]; rfl

/-- **Darboux good-Lagrangian criterion (local open-preconnected fiber domain)**:
for a `C³` Plebański potential `W(z, θ)` along `z ∈ B` and a fixed normal coordinate
`v : Fin d → ℂ`, the projected horizontal lifts `k_*(h(∂_{z_i}))` are independent of the
tangential fiber coordinate `u ∈ U` if and only if all third tangential partials
`∂³W / (∂θ_i ∂θ_j ∂θ_k)` vanish on `{Fin.append u v | u ∈ U}`. -/
theorem darboux_goodLagrangian_iff_on {d : ℕ}
    (W : (Fin (d + d) → ℂ) → (Fin (d + d) → ℂ) → ℂ) (z : Fin (d + d) → ℂ)
    {U : Set (Fin d → ℂ)} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (v : Fin d → ℂ) (hW : ∀ u ∈ U, ContDiffAt ℂ 3 (W z) (Fin.append u v)) :
    (∀ i : Fin d, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
        darbouxProjectedLift W z i (Fin.append u₁ v) =
          darbouxProjectedLift W z i (Fin.append u₂ v)) ↔
      ∀ i j k : Fin d, ∀ u ∈ U,
        fiberDeriv₃ (W z) (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k)
          (Fin.append u v) = 0 := by
  have hstep : ∀ i j : Fin d,
      (∀ u₁ ∈ U, ∀ u₂ ∈ U,
          darbouxProjectedLift W z i (Fin.append u₁ v) j =
            darbouxProjectedLift W z i (Fin.append u₂ v) j) ↔
        ∀ k : Fin d, ∀ u ∈ U,
          fiberDeriv₃ (W z) (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k)
            (Fin.append u v) = 0 := fun i j ↦ by
    simp only [darbouxProjectedLift_apply, neg_inj]
    refine const_on_append_iff_fiberDeriv_eq_zero hU_open hU_conn fun u hu ↦ ?_
    exact (contDiffAt_fiberDeriv (m := 1) (by
      norm_num; exact contDiffAt_fiberDeriv (m := 2) (by norm_num; exact hW u hu))).differentiableAt
      one_ne_zero
  exact ⟨fun h i j ↦ (hstep i j).mp fun u₁ hu₁ u₂ hu₂ ↦ congrFun (h i u₁ hu₁ u₂ hu₂) j,
    fun h i u₁ hu₁ u₂ hu₂ ↦ funext fun j ↦ (hstep i j).mpr (h i j) u₁ hu₁ u₂ hu₂⟩

/-- **Darboux good-Lagrangian criterion (global fiber)**: for a globally `C³` potential `W z`
on `Fin (d + d) → ℂ`, `k_*(h(∂_{z_i}))` is independent of `(θ_0, ..., θ_{d-1})` if and only if
all third tangential partials `∂³W / (∂θ_i ∂θ_j ∂θ_k)` vanish identically. -/
theorem darboux_goodLagrangian_iff {d : ℕ}
    (W : (Fin (d + d) → ℂ) → (Fin (d + d) → ℂ) → ℂ) (z : Fin (d + d) → ℂ)
    (hW : ContDiff ℂ 3 (W z)) :
    (∀ i : Fin d, ∀ u₁ u₂ v : Fin d → ℂ,
        darbouxProjectedLift W z i (Fin.append u₁ v) =
          darbouxProjectedLift W z i (Fin.append u₂ v)) ↔
      ∀ i j k : Fin d, ∀ θ : Fin (d + d) → ℂ,
        fiberDeriv₃ (W z) (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k) θ = 0 :=
  ⟨fun h i j k θ ↦ by
      rw [← append_split_eq d θ]
      exact ((darboux_goodLagrangian_iff_on W z isOpen_univ isPreconnected_univ _
        fun _ _ ↦ hW.contDiffAt).mp fun i' u₁ _ u₂ _ ↦ h i' u₁ u₂ _) i j k _ trivial,
    fun h i u₁ u₂ v ↦
      ((darboux_goodLagrangian_iff_on W z isOpen_univ isPreconnected_univ v
        fun _ _ ↦ hW.contDiffAt).mpr fun i' j' k' u _ ↦ h i' j' k' (Fin.append u v))
        i u₁ trivial u₂ trivial⟩

/-! #### Coordinate-invariant fourth-derivative criterion and cubic polynomial invariance -/

/-- A general cubic polynomial in the fiber coordinates `θ : Fin n → ℂ`:
`c₀ + ∑ a, c₁ a θ_a + ∑ a, b, c₂ a b θ_a θ_b + ∑ a, b, c, c₃ a b c θ_a θ_b θ_c`. -/
def darbouxFiberCubic (n : ℕ) (c₀ : ℂ) (c₁ : Fin n → ℂ) (c₂ : Fin n → Fin n → ℂ)
    (c₃ : Fin n → Fin n → Fin n → ℂ) (θ : Fin n → ℂ) : ℂ :=
  c₀ + ∑ a : Fin n, c₁ a * θ a +
    ∑ a : Fin n, ∑ b : Fin n, c₂ a b * θ a * θ b +
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, c₃ a b c * θ a * θ b * θ c

private lemma fiberDeriv_const {n : ℕ} (c : ℂ) (p : Fin n) (θ : Fin n → ℂ) :
    fiberDeriv (fun _ : Fin n → ℂ ↦ c) p θ = 0 := by simp [fiberDeriv]

private lemma fiberDeriv_coord {n : ℕ} (a p : Fin n) (θ : Fin n → ℂ) :
    fiberDeriv (fun θ' : Fin n → ℂ ↦ θ' a) p θ = if a = p then 1 else 0 := by
  have h : (fun θ' : Fin n → ℂ ↦ θ' a) =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a := rfl
  rw [fiberDeriv, h, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]

private lemma fiberDeriv_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {p : Fin n} {θ : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f θ) (hg : DifferentiableAt ℂ g θ) :
    fiberDeriv (fun x ↦ f x + g x) p θ = fiberDeriv f p θ + fiberDeriv g p θ := by
  rw [fiberDeriv, fderiv_fun_add hf hg]; rfl

private lemma fiberDeriv_const_mul {n : ℕ} (c : ℂ) {f : (Fin n → ℂ) → ℂ} {p : Fin n}
    {θ : Fin n → ℂ} (hf : DifferentiableAt ℂ f θ) :
    fiberDeriv (fun x ↦ c * f x) p θ = c * fiberDeriv f p θ := by
  rw [fiberDeriv, fderiv_const_mul hf]; rfl

private lemma fiberDeriv_mul {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {p : Fin n} {θ : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f θ) (hg : DifferentiableAt ℂ g θ) :
    fiberDeriv (fun x ↦ f x * g x) p θ = f θ * fiberDeriv g p θ + g θ * fiberDeriv f p θ := by
  rw [fiberDeriv, fderiv_fun_mul hf hg]; rfl

private lemma fiberDeriv₂_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {p q : Fin n}
    (hf : ContDiff ℂ 2 f) (hg : ContDiff ℂ 2 g) (θ : Fin n → ℂ) :
    fiberDeriv₂ (fun x ↦ f x + g x) p q θ = fiberDeriv₂ f p q θ + fiberDeriv₂ g p q θ := by
  rw [fiberDeriv₂, show fiberDeriv (fun x ↦ f x + g x) p =
      fun x ↦ fiberDeriv f p x + fiberDeriv g p x from
    funext fun x ↦ fiberDeriv_add (hf.differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x)]
  exact fiberDeriv_add ((contDiff_fiberDeriv (m := 1) (by norm_num; exact hf)).differentiable
    one_ne_zero θ) ((contDiff_fiberDeriv (m := 1) (by norm_num; exact hg)).differentiable
    one_ne_zero θ)

private lemma fiberDeriv₃_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {p q r : Fin n}
    (hf : ContDiff ℂ 3 f) (hg : ContDiff ℂ 3 g) (θ : Fin n → ℂ) :
    fiberDeriv₃ (fun x ↦ f x + g x) p q r θ = fiberDeriv₃ f p q r θ + fiberDeriv₃ g p q r θ := by
  change fiberDeriv₂ (fiberDeriv (fun x ↦ f x + g x) p) q r θ = _
  rw [show fiberDeriv (fun x ↦ f x + g x) p = fun x ↦ fiberDeriv f p x + fiberDeriv g p x from
    funext fun x ↦ fiberDeriv_add (hf.differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x)]
  exact fiberDeriv₂_add (contDiff_fiberDeriv (m := 2) (by norm_num; exact hf))
    (contDiff_fiberDeriv (m := 2) (by norm_num; exact hg)) θ

private lemma fiberDeriv₄_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {p q r s : Fin n}
    (hf : ContDiff ℂ 4 f) (hg : ContDiff ℂ 4 g) (θ : Fin n → ℂ) :
    fiberDeriv₄ (fun x ↦ f x + g x) p q r s θ =
      fiberDeriv₄ f p q r s θ + fiberDeriv₄ g p q r s θ := by
  change fiberDeriv₃ (fiberDeriv (fun x ↦ f x + g x) p) q r s θ = _
  rw [show fiberDeriv (fun x ↦ f x + g x) p = fun x ↦ fiberDeriv f p x + fiberDeriv g p x from
    funext fun x ↦ fiberDeriv_add (hf.differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x)]
  exact fiberDeriv₃_add (contDiff_fiberDeriv (m := 3) (by norm_num; exact hf))
    (contDiff_fiberDeriv (m := 3) (by norm_num; exact hg)) θ

private lemma fiberDeriv₃_const_mul {n : ℕ} (c : ℂ) {f : (Fin n → ℂ) → ℂ} {p q r : Fin n}
    (hf : ContDiff ℂ 3 f) (θ : Fin n → ℂ) :
    fiberDeriv₃ (fun x ↦ c * f x) p q r θ = c * fiberDeriv₃ f p q r θ := by
  have hf1 := contDiff_fiberDeriv (m := 2) (p := p) (by norm_num; exact hf)
  have hf2 : ContDiff ℂ 1 (fiberDeriv₂ f p q) :=
    contDiff_fiberDeriv (m := 1) (p := q) (by norm_num; exact hf1)
  have h1 : fiberDeriv (fun x ↦ c * f x) p = fun x ↦ c * fiberDeriv f p x :=
    funext fun x ↦ fiberDeriv_const_mul c (hf.differentiable (by norm_num) x)
  have h2 : fiberDeriv₂ (fun x ↦ c * f x) p q = fun x ↦ c * fiberDeriv₂ f p q x := funext fun x ↦ by
    rw [fiberDeriv₂, h1, fiberDeriv_const_mul c (hf1.differentiable (by norm_num) x)]; rfl
  rw [fiberDeriv₃, h2, fiberDeriv_const_mul c (hf2.differentiable one_ne_zero θ)]; rfl

private lemma fiberDeriv₄_const_mul {n : ℕ} (c : ℂ) {f : (Fin n → ℂ) → ℂ} {p q r s : Fin n}
    (hf : ContDiff ℂ 4 f) (θ : Fin n → ℂ) :
    fiberDeriv₄ (fun x ↦ c * f x) p q r s θ = c * fiberDeriv₄ f p q r s θ := by
  change fiberDeriv₃ (fiberDeriv (fun x ↦ c * f x) p) q r s θ = _
  rw [show fiberDeriv (fun x ↦ c * f x) p = fun x ↦ c * fiberDeriv f p x from
    funext fun x ↦ fiberDeriv_const_mul c (hf.differentiable (by norm_num) x)]
  exact fiberDeriv₃_const_mul c (contDiff_fiberDeriv (m := 3) (by norm_num; exact hf)) θ

private lemma fiberDeriv₄_const {n : ℕ} (c : ℂ) (p q r s : Fin n) (θ : Fin n → ℂ) :
    fiberDeriv₄ (fun _ : Fin n → ℂ ↦ c) p q r s θ = 0 := by
  have h1 : fiberDeriv (fun _ : Fin n → ℂ ↦ c) p = fun _ ↦ 0 :=
    funext fun _ ↦ fiberDeriv_const c p _
  have h2 : fiberDeriv₂ (fun _ : Fin n → ℂ ↦ c) p q = fun _ ↦ 0 :=
    funext fun _ ↦ by rw [fiberDeriv₂, h1, fiberDeriv_const]
  have h3 : fiberDeriv₃ (fun _ : Fin n → ℂ ↦ c) p q r = fun _ ↦ 0 :=
    funext fun _ ↦ by rw [fiberDeriv₃, h2, fiberDeriv_const]
  rw [fiberDeriv₄, h3, fiberDeriv_const]

private lemma fiberDeriv₄_finset_sum {n : ℕ} {ι : Type*} (t : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {p q r s : Fin n}
    (hf : ∀ i ∈ t, ContDiff ℂ 4 (f i)) (θ : Fin n → ℂ) :
    fiberDeriv₄ (fun x ↦ ∑ i ∈ t, f i x) p q r s θ = ∑ i ∈ t, fiberDeriv₄ (f i) p q r s θ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fiberDeriv₄_const 0 p q r s θ
  | @insert a t' ha ih =>
    simp only [Finset.sum_insert ha]
    rw [fiberDeriv₄_add (hf a (Finset.mem_insert_self a t'))
      (ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) θ,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma fiberDeriv₃_quad_monomial {n : ℕ} (a b p q r : Fin n) (θ : Fin n → ℂ) :
    fiberDeriv₃ (fun x : Fin n → ℂ ↦ x a * x b) p q r θ = 0 := by
  have h1 : fiberDeriv (fun x : Fin n → ℂ ↦ x a * x b) p =
      fun x ↦ (if b = p then 1 else 0) * x a + (if a = p then 1 else 0) * x b := funext fun x ↦ by
    rw [fiberDeriv_mul (differentiableAt_coord a x) (differentiableAt_coord b x),
      fiberDeriv_coord, fiberDeriv_coord]; ring
  have h2 : fiberDeriv₂ (fun x : Fin n → ℂ ↦ x a * x b) p q =
      fun _ ↦ (if b = p then 1 else 0) * (if a = q then 1 else 0) +
        (if a = p then 1 else 0) * (if b = q then 1 else 0) := funext fun x ↦ by
    rw [fiberDeriv₂, h1,
      fiberDeriv_add ((differentiableAt_coord a x).const_mul _)
        ((differentiableAt_coord b x).const_mul _),
      fiberDeriv_const_mul _ (differentiableAt_coord a x),
      fiberDeriv_const_mul _ (differentiableAt_coord b x), fiberDeriv_coord, fiberDeriv_coord]
  rw [fiberDeriv₃, h2, fiberDeriv_const]

private lemma fiberDeriv₄_cubic_monomial {n : ℕ} (a b c p q r s : Fin n) (θ : Fin n → ℂ) :
    fiberDeriv₄ (fun x : Fin n → ℂ ↦ x a * x b * x c) p q r s θ = 0 := by
  have h1 : fiberDeriv (fun x : Fin n → ℂ ↦ x a * x b * x c) p =
      fun x ↦ (if c = p then 1 else 0) * (x a * x b) + (if b = p then 1 else 0) * (x a * x c) +
        (if a = p then 1 else 0) * (x b * x c) := funext fun x ↦ by
    rw [fiberDeriv_mul ((differentiableAt_coord a x).fun_mul (differentiableAt_coord b x))
      (differentiableAt_coord c x),
      fiberDeriv_mul (differentiableAt_coord a x) (differentiableAt_coord b x),
      fiberDeriv_coord, fiberDeriv_coord, fiberDeriv_coord]; ring
  have hcd : ∀ (k : ℂ) (u v : Fin n), ContDiff ℂ 3 (fun x : Fin n → ℂ ↦ k * (x u * x v)) :=
    fun _ u v ↦ contDiff_const.mul ((contDiff_coord u).mul (contDiff_coord v))
  change fiberDeriv₃ (fiberDeriv (fun x : Fin n → ℂ ↦ x a * x b * x c) p) q r s θ = 0
  rw [h1, fiberDeriv₃_add ((hcd _ a b).add (hcd _ a c)) (hcd _ b c) θ,
    fiberDeriv₃_add (hcd _ a b) (hcd _ a c) θ,
    fiberDeriv₃_const_mul _ ((contDiff_coord a).mul (contDiff_coord b)) θ,
    fiberDeriv₃_const_mul _ ((contDiff_coord a).mul (contDiff_coord c)) θ,
    fiberDeriv₃_const_mul _ ((contDiff_coord b).mul (contDiff_coord c)) θ,
    fiberDeriv₃_quad_monomial, fiberDeriv₃_quad_monomial, fiberDeriv₃_quad_monomial]; simp

private lemma fiberDeriv₄_sum_zero {n : ℕ} {ι : Type*} [Fintype ι]
    {f : ι → (Fin n → ℂ) → ℂ} {p q r s : Fin n} {θ : Fin n → ℂ}
    (hf : ∀ i, ContDiff ℂ 4 (f i)) (h0 : ∀ i, fiberDeriv₄ (f i) p q r s θ = 0) :
    fiberDeriv₄ (fun x ↦ ∑ i : ι, f i x) p q r s θ = 0 := by
  rw [fiberDeriv₄_finset_sum Finset.univ (fun i _ ↦ hf i) θ]
  exact Finset.sum_eq_zero fun i _ ↦ h0 i

/-- Every `darbouxFiberCubic` is `C^∞`. -/
theorem contDiff_darbouxFiberCubic (n : ℕ) (c₀ : ℂ) (c₁ : Fin n → ℂ) (c₂ : Fin n → Fin n → ℂ)
    (c₃ : Fin n → Fin n → Fin n → ℂ) :
    ContDiff ℂ ⊤ (darbouxFiberCubic n c₀ c₁ c₂ c₃) :=
  ((contDiff_const.add (ContDiff.sum fun a _ ↦ contDiff_const.mul (contDiff_coord a))).add
    (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
      (contDiff_const.mul (contDiff_coord a)).mul (contDiff_coord b))).add
    (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦
      ((contDiff_const.mul (contDiff_coord a)).mul (contDiff_coord b)).mul (contDiff_coord c))

/-- All fourth partial derivatives of any cubic fiber polynomial vanish identically. -/
theorem fiberDeriv₄_darbouxFiberCubic (n : ℕ) (c₀ : ℂ) (c₁ : Fin n → ℂ) (c₂ : Fin n → Fin n → ℂ)
    (c₃ : Fin n → Fin n → Fin n → ℂ) (p q r s : Fin n) (θ : Fin n → ℂ) :
    fiberDeriv₄ (darbouxFiberCubic n c₀ c₁ c₂ c₃) p q r s θ = 0 := by
  have hc1 : ∀ a, ContDiff ℂ 4 (fun x : Fin n → ℂ ↦ c₁ a * x a) :=
    fun a ↦ contDiff_const.mul (contDiff_coord a)
  have hc2 : ∀ a b, ContDiff ℂ 4 (fun x : Fin n → ℂ ↦ c₂ a b * x a * x b) :=
    fun a b ↦ (contDiff_const.mul (contDiff_coord a)).mul (contDiff_coord b)
  have hc3 : ∀ a b c, ContDiff ℂ 4 (fun x : Fin n → ℂ ↦ c₃ a b c * x a * x b * x c) :=
    fun a b c ↦ ((contDiff_const.mul (contDiff_coord a)).mul (contDiff_coord b)).mul
      (contDiff_coord c)
  have h1 := fiberDeriv₄_sum_zero (p := p) (q := q) (r := r) (s := s) (θ := θ) hc1 fun a ↦ by
    rw [fiberDeriv₄_const_mul (c₁ a) (contDiff_coord a) θ, fiberDeriv₄,
      show fiberDeriv₃ (fun x : Fin n → ℂ ↦ x a) p q r = fun _ ↦ 0 from funext fun _ ↦ by
        rw [fiberDeriv₃, show fiberDeriv₂ (fun y : Fin n → ℂ ↦ y a) p q = fun _ ↦ 0 from
          funext fun _ ↦ by rw [fiberDeriv₂, show fiberDeriv (fun z : Fin n → ℂ ↦ z a) p =
            fun _ ↦ if a = p then 1 else 0 from funext fun _ ↦ fiberDeriv_coord a p _,
            fiberDeriv_const], fiberDeriv_const],
      fiberDeriv_const, mul_zero]
  have h2 := fiberDeriv₄_sum_zero (p := p) (q := q) (r := r) (s := s) (θ := θ)
    (fun a ↦ ContDiff.sum fun b _ ↦ hc2 a b) fun a ↦
    fiberDeriv₄_sum_zero (hc2 a) fun b ↦ by
      rw [show (fun x : Fin n → ℂ ↦ c₂ a b * x a * x b) = fun x ↦ c₂ a b * (x a * x b) by
          ext x; ring,
        fiberDeriv₄_const_mul (c₂ a b) ((contDiff_coord a).mul (contDiff_coord b)) θ,
        fiberDeriv₄, show fiberDeriv₃ (fun x : Fin n → ℂ ↦ x a * x b) p q r = fun _ ↦ 0 from
          funext fun x ↦ fiberDeriv₃_quad_monomial a b p q r x, fiberDeriv_const, mul_zero]
  have h3 := fiberDeriv₄_sum_zero (p := p) (q := q) (r := r) (s := s) (θ := θ)
    (fun a ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦ hc3 a b c) fun a ↦
    fiberDeriv₄_sum_zero (fun b ↦ ContDiff.sum fun c _ ↦ hc3 a b c) fun b ↦
    fiberDeriv₄_sum_zero (hc3 a b) fun c ↦ by
      rw [show (fun x : Fin n → ℂ ↦ c₃ a b c * x a * x b * x c) =
          fun x ↦ c₃ a b c * (x a * x b * x c) by ext x; ring,
        fiberDeriv₄_const_mul (c₃ a b c)
          (((contDiff_coord a).mul (contDiff_coord b)).mul (contDiff_coord c)) θ,
        fiberDeriv₄_cubic_monomial, mul_zero]
  change fiberDeriv₄ (fun x ↦ (c₀ + ∑ a, c₁ a * x a) + (∑ a, ∑ b, c₂ a b * x a * x b) +
    (∑ a, ∑ b, ∑ c, c₃ a b c * x a * x b * x c)) p q r s θ = 0
  rw [fiberDeriv₄_add ((contDiff_const.add (ContDiff.sum fun a _ ↦ hc1 a)).add
      (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ hc2 a b))
      (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦ hc3 a b c) θ,
    fiberDeriv₄_add (contDiff_const.add (ContDiff.sum fun a _ ↦ hc1 a))
      (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ hc2 a b) θ,
    fiberDeriv₄_add contDiff_const (ContDiff.sum fun a _ ↦ hc1 a) θ,
    fiberDeriv₄_const, h1, h2, h3]; simp

/-- **Coordinate invariance of the fourth-derivative criterion**: adding any cubic polynomial in
the fiber coordinates `θ` leaves all fourth partial derivatives of a `C⁴` potential `F` unchanged.
-/
theorem fiberDeriv₄_add_darbouxFiberCubic {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℂ 4 F)
    (c₀ : ℂ) (c₁ : Fin n → ℂ) (c₂ : Fin n → Fin n → ℂ) (c₃ : Fin n → Fin n → Fin n → ℂ)
    (p q r s : Fin n) (θ : Fin n → ℂ) :
    fiberDeriv₄ (fun x ↦ F x + darbouxFiberCubic n c₀ c₁ c₂ c₃ x) p q r s θ =
      fiberDeriv₄ F p q r s θ := by
  rw [fiberDeriv₄_add hF ((contDiff_darbouxFiberCubic n c₀ c₁ c₂ c₃).of_le le_top) θ,
    fiberDeriv₄_darbouxFiberCubic, add_zero]

/-- For a `C⁴` function `F` on `Fin (d + d) → ℂ`, vanishing of all fourth tangential partials
`∂⁴F / (∂θ_i ∂θ_j ∂θ_k ∂θ_l)` is equivalent to constancy of all third tangential partials along
the `B`-fiber coordinates `u : Fin d → ℂ`. -/
theorem fiberDeriv₄_eq_zero_iff_fiberDeriv₃_const {d : ℕ} {F : (Fin (d + d) → ℂ) → ℂ}
    (hF : ContDiff ℂ 4 F) :
    (∀ i j k l : Fin d, ∀ θ : Fin (d + d) → ℂ,
        fiberDeriv₄ F (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k)
          (Fin.castAdd d l) θ = 0) ↔
      ∀ i j k : Fin d, ∀ u₁ u₂ v : Fin d → ℂ,
        fiberDeriv₃ F (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k) (Fin.append u₁ v) =
          fiberDeriv₃ F (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k)
            (Fin.append u₂ v) := by
  have hdiff₃ : ∀ i j k : Fin d, ∀ θ,
      DifferentiableAt ℂ (fiberDeriv₃ F (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k)) θ :=
    fun i j k θ ↦
      (contDiff_fiberDeriv (m := 1) (by
        norm_num
        exact contDiff_fiberDeriv (m := 2) (by
          norm_num
          exact contDiff_fiberDeriv (m := 3) (by norm_num; exact hF)))).differentiable
        one_ne_zero θ
  exact ⟨fun h i j k u₁ u₂ v ↦
      ((const_on_append_iff_fiberDeriv_eq_zero isOpen_univ isPreconnected_univ
        fun u _ ↦ hdiff₃ i j k (Fin.append u v)).mpr fun l u _ ↦ h i j k l (Fin.append u v))
        u₁ trivial u₂ trivial,
    fun h i j k l θ ↦ by
      rw [← append_split_eq d θ]
      exact ((const_on_append_iff_fiberDeriv_eq_zero isOpen_univ isPreconnected_univ
        fun u' _ ↦ hdiff₃ i j k (Fin.append u' _)).mp fun u₁ _ u₂ _ ↦ h i j k u₁ u₂ _)
        l _ trivial⟩

/-- The multilinear fourth vertical derivative `v₁ v₂ v₃ v₄(F)` along four tangential directions
`w₁, w₂, w₃, w₄ : Fin d → ℂ`. -/
noncomputable def directionalFiberDeriv4 {d : ℕ} (F : (Fin (d + d) → ℂ) → ℂ)
    (w₁ w₂ w₃ w₄ : Fin d → ℂ) (θ : Fin (d + d) → ℂ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
    w₁ i * w₂ j * w₃ k * w₄ l *
      fiberDeriv₄ F (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k) (Fin.castAdd d l) θ

/-- Vanishing of `directionalFiberDeriv4 F w₁ w₂ w₃ w₄ θ` for all tangential directions
`w₁, w₂, w₃, w₄` is equivalent to vanishing of all coordinate fourth tangential partials. -/
theorem directionalFiberDeriv4_eq_zero_iff {d : ℕ} (F : (Fin (d + d) → ℂ) → ℂ)
    (θ : Fin (d + d) → ℂ) :
    (∀ w₁ w₂ w₃ w₄ : Fin d → ℂ, directionalFiberDeriv4 F w₁ w₂ w₃ w₄ θ = 0) ↔
      ∀ i j k l : Fin d,
        fiberDeriv₄ F (Fin.castAdd d i) (Fin.castAdd d j) (Fin.castAdd d k)
          (Fin.castAdd d l) θ = 0 := by
  refine ⟨fun h i j k l ↦ ?_, fun h _ _ _ _ ↦ by
    simp only [directionalFiberDeriv4, h, mul_zero, Finset.sum_const_zero]⟩
  have h0 := h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)
  simp only [directionalFiberDeriv4, Pi.single_apply] at h0
  simpa only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0

/-- Adding any cubic fiber polynomial leaves `directionalFiberDeriv4` unchanged. -/
theorem directionalFiberDeriv4_add_darbouxFiberCubic {d : ℕ} {F : (Fin (d + d) → ℂ) → ℂ}
    (hF : ContDiff ℂ 4 F) (c₀ : ℂ) (c₁ : Fin (d + d) → ℂ)
    (c₂ : Fin (d + d) → Fin (d + d) → ℂ) (c₃ : Fin (d + d) → Fin (d + d) → Fin (d + d) → ℂ)
    (w₁ w₂ w₃ w₄ : Fin d → ℂ) (θ : Fin (d + d) → ℂ) :
    directionalFiberDeriv4 (fun x ↦ F x + darbouxFiberCubic (d + d) c₀ c₁ c₂ c₃ x)
      w₁ w₂ w₃ w₄ θ = directionalFiberDeriv4 F w₁ w₂ w₃ w₄ θ := by
  simp only [directionalFiberDeriv4, fiberDeriv₄_add_darbouxFiberCubic hF]

end DarbouxCriterion

/-! ### Private nontrivial positive and negative witnesses -/

section Witnesses

private def stdConj : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) where
  toFun u i := star (u i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private lemma stdConj_apply (u : Fin 2 → ℂ) (i : Fin 2) : stdConj u i = star (u i) := rfl

private def stdRealSubspace : Submodule ℝ (Fin 2 → ℂ) where
  carrier := {u | stdConj u = u}
  add_mem' ha hb := by change stdConj (_ + _) = _ + _; rw [map_add, ha, hb]
  zero_mem' := map_zero stdConj
  smul_mem' r u hu := by
    change stdConj (r • u) = r • u
    ext i; have hui : star (u i) = u i := congrFun hu i
    simp [stdConj_apply, Complex.real_smul, hui]

private lemma mem_stdRealSubspace (u : Fin 2 → ℂ) : u ∈ stdRealSubspace ↔ stdConj u = u := Iff.rfl

private def goodLagrangianLine : Submodule ℂ (Fin 2 → ℂ) :=
  Submodule.span ℂ {fun i : Fin 2 ↦ if i = 0 then 1 else Complex.I}

private def badLagrangianLine : Submodule ℂ (Fin 2 → ℂ) :=
  Submodule.span ℂ {fun i : Fin 2 ↦ if i = 0 then 1 else 0}

private lemma mem_goodLagrangianLine (u : Fin 2 → ℂ) :
    u ∈ goodLagrangianLine ↔ u 1 = Complex.I * u 0 := by
  rw [goodLagrangianLine, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ by subst h; simp [mul_comm],
    fun h ↦ ⟨u 0, by ext i; fin_cases i <;> simp [h, mul_comm]⟩⟩

private lemma mem_badLagrangianLine (u : Fin 2 → ℂ) : u ∈ badLagrangianLine ↔ u 1 = 0 := by
  rw [badLagrangianLine, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ by subst h; simp, fun h ↦ ⟨u 0, by ext i; fin_cases i <;> simp [h]⟩⟩

private lemma isNondegenerateLagrangian_goodLagrangianLine :
    IsNondegenerateLagrangian flatComplexSymplecticForm stdRealSubspace goodLagrangianLine := by
  rw [isNondegenerateLagrangian_iff]
  refine ⟨?_, fun u huL huR ↦ ?_⟩
  · rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]
    ext u; rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_goodLagrangianLine]
    refine ⟨fun hu ↦ ?_, fun hu v hv ↦ ?_⟩
    · have h0 := hu (fun i : Fin 2 ↦ if i = 0 then 1 else Complex.I)
        ((mem_goodLagrangianLine _).mpr (by simp))
      simp only [flatComplexSymplecticForm_apply] at h0; norm_num at h0; linear_combination h0
    · rw [mem_goodLagrangianLine] at hv; simp only [flatComplexSymplecticForm_apply, hu, hv]; ring
  · rw [mem_goodLagrangianLine] at huL; rw [mem_stdRealSubspace] at huR
    have h0 : star (u 0) = u 0 := congrFun huR 0
    have h1 : star (u 1) = u 1 := congrFun huR 1
    rw [huL, star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, h0] at h1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -h1 : (2 * Complex.I) * u 0 = 0)).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    ext i; fin_cases i <;> simp [huL, hu0]

example : IsNondegenerateLagrangian flatComplexSymplecticForm stdRealSubspace goodLagrangianLine :=
  isNondegenerateLagrangian_goodLagrangianLine

example :
    ((specialKahlerHermitian flatComplexSymplecticForm stdConj).domRestrict₁₂
      goodLagrangianLine goodLagrangianLine).Nondegenerate :=
  ((isNondegenerateLagrangian_iff_nondegenerate_specialKahlerHermitian
    stdSymplecticForm_isAlt (fun _ ↦ by ext i; simp [stdConj_apply])
    (fun _ _ ↦ by simp [flatComplexSymplecticForm_apply, stdConj_apply])
    (fun _ ↦ Iff.rfl)).mp isNondegenerateLagrangian_goodLagrangianLine).2

private lemma isLagrangian_badLagrangianLine :
    PaperLib.LinearMap.BilinForm.IsLagrangian flatComplexSymplecticForm badLagrangianLine := by
  rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]
  ext u; rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_badLagrangianLine]
  refine ⟨fun hu ↦ ?_, fun hu v hv ↦ ?_⟩
  · have h0 := hu (fun i : Fin 2 ↦ if i = 0 then 1 else 0) ((mem_badLagrangianLine _).mpr (by simp))
    simpa [flatComplexSymplecticForm_apply] using h0
  · rw [mem_badLagrangianLine] at hv; simp [flatComplexSymplecticForm_apply, hu, hv]

private lemma not_isNondegenerateLagrangian_badLagrangianLine :
    ¬ IsNondegenerateLagrangian flatComplexSymplecticForm stdRealSubspace badLagrangianLine := by
  rw [isNondegenerateLagrangian_iff]; rintro ⟨-, hzero⟩
  have h10 := hzero (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    ((mem_badLagrangianLine _).mpr (by simp))
    (by ext i; fin_cases i <;> simp [stdConj_apply])
  have h0 : (1 : ℂ) = 0 := congrFun h10 0; norm_num at h0

example :
    ¬ ((specialKahlerHermitian flatComplexSymplecticForm stdConj).domRestrict₁₂
      badLagrangianLine badLagrangianLine).Nondegenerate := fun hnd ↦
  not_isNondegenerateLagrangian_badLagrangianLine
    ((isNondegenerateLagrangian_iff_nondegenerate_specialKahlerHermitian
      stdSymplecticForm_isAlt (fun _ ↦ by ext i; simp [stdConj_apply])
      (fun _ _ ↦ by simp [flatComplexSymplecticForm_apply, stdConj_apply])
      (fun _ ↦ Iff.rfl)).mpr ⟨isLagrangian_badLagrangianLine, hnd⟩)

private def quadPotential (_z θ : Fin (1 + 1) → ℂ) : ℂ := (θ 0) ^ 2

private def cubicPotential (_z θ : Fin (1 + 1) → ℂ) : ℂ := (θ 0) ^ 3

private def quarticPotential (_z θ : Fin (1 + 1) → ℂ) : ℂ := (θ 0) ^ 4

private lemma differentiableAt_pow_zero (k : ℕ) (θ : Fin (1 + 1) → ℂ) :
    DifferentiableAt ℂ (fun x : Fin (1 + 1) → ℂ ↦ (x 0) ^ k) θ :=
  ((contDiff_coord (n := 1 + 1) (m := 1) 0).pow k).differentiable one_ne_zero θ

private lemma fiberDeriv_pow_zero {k : ℕ} (θ : Fin (1 + 1) → ℂ) :
    fiberDeriv (fun x : Fin (1 + 1) → ℂ ↦ (x 0) ^ (k + 1)) 0 θ =
      ((k + 1 : ℕ) : ℂ) * (θ 0) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, Nat.cast_one, mul_one]
    simpa using fiberDeriv_coord (n := 1 + 1) 0 0 θ
  | succ m ih =>
    have hpow : (fun x : Fin (1 + 1) → ℂ ↦ (x 0) ^ (m + 2)) =
        fun x ↦ (x 0) ^ (m + 1) * x 0 := funext fun x ↦ pow_succ (x 0) (m + 1)
    rw [hpow, fiberDeriv_mul (differentiableAt_pow_zero (m + 1) θ) (differentiableAt_coord 0 θ),
      ih, fiberDeriv_coord]
    simp only [↓reduceIte, mul_one]; push_cast; ring

private lemma fiberDeriv_const_mul_pow_zero (c : ℂ) {k : ℕ} :
    fiberDeriv (fun x : Fin (1 + 1) → ℂ ↦ c * (x 0) ^ (k + 1)) 0 =
      fun x ↦ (c * ((k + 1 : ℕ) : ℂ)) * (x 0) ^ k := funext fun x ↦ by
  rw [fiberDeriv_const_mul c (differentiableAt_pow_zero (k + 1) x), fiberDeriv_pow_zero, mul_assoc]

example (z : Fin (1 + 1) → ℂ) :
    (∀ i : Fin 1, ∀ u₁ u₂ v : Fin 1 → ℂ,
        darbouxProjectedLift quadPotential z i (Fin.append u₁ v) =
          darbouxProjectedLift quadPotential z i (Fin.append u₂ v)) ∧
      (∀ i j k : Fin 1, ∀ θ : Fin (1 + 1) → ℂ,
        fiberDeriv₃ (quadPotential z) (Fin.castAdd 1 i) (Fin.castAdd 1 j)
          (Fin.castAdd 1 k) θ = 0) := by
  have h1 : fiberDeriv (quadPotential z) 0 = fun x ↦ (2 : ℂ) * (x 0) ^ 1 := funext fun x ↦ by
    rw [show quadPotential z = fun y ↦ (y 0) ^ 2 from rfl, fiberDeriv_pow_zero]; ring
  have h2 : fiberDeriv₂ (quadPotential z) 0 0 = fun _ ↦ (2 : ℂ) := by
    ext x; rw [fiberDeriv₂, h1, fiberDeriv_const_mul_pow_zero 2 (k := 0)]; simp
  have hall : ∀ i j k : Fin 1, ∀ θ : Fin (1 + 1) → ℂ,
      fiberDeriv₃ (quadPotential z) (Fin.castAdd 1 i) (Fin.castAdd 1 j)
        (Fin.castAdd 1 k) θ = 0 := fun i j k θ ↦ by
    fin_cases i; fin_cases j; fin_cases k; rw [fiberDeriv₃]; dsimp; rw [h2, fiberDeriv_const]
  exact ⟨(darboux_goodLagrangian_iff quadPotential z ((contDiff_coord (n := 1 + 1) 0).pow 2)).mpr
    hall, hall⟩

private lemma cubicPotential_fiberDeriv₃ (z θ : Fin (1 + 1) → ℂ) :
    fiberDeriv₃ (cubicPotential z) 0 0 0 θ = 6 := by
  have h1 : fiberDeriv (cubicPotential z) 0 = fun x ↦ (3 : ℂ) * (x 0) ^ 2 := funext fun x ↦ by
    rw [show cubicPotential z = fun y ↦ (y 0) ^ 3 from rfl, fiberDeriv_pow_zero]; ring
  have h2 : fiberDeriv₂ (cubicPotential z) 0 0 = fun x ↦ (6 : ℂ) * (x 0) ^ 1 := by
    ext x; rw [fiberDeriv₂, h1, fiberDeriv_const_mul_pow_zero 3 (k := 1)]; norm_num
  rw [fiberDeriv₃, h2, fiberDeriv_const_mul_pow_zero 6 (k := 0)]; norm_num

example (z : Fin (1 + 1) → ℂ) :
    ¬ ∀ i : Fin 1, ∀ u₁ u₂ v : Fin 1 → ℂ,
        darbouxProjectedLift cubicPotential z i (Fin.append u₁ v) =
          darbouxProjectedLift cubicPotential z i (Fin.append u₂ v) := by
  rw [darboux_goodLagrangian_iff cubicPotential z ((contDiff_coord (n := 1 + 1) 0).pow 3)]
  intro h; have h0 : fiberDeriv₃ (cubicPotential z) 0 0 0 0 = 0 := h 0 0 0 0
  rw [cubicPotential_fiberDeriv₃] at h0; norm_num at h0

example (z θ : Fin (1 + 1) → ℂ) :
    fiberDeriv₄ (cubicPotential z) 0 0 0 0 θ = 0 := by
  rw [fiberDeriv₄, show fiberDeriv₃ (cubicPotential z) 0 0 0 = fun _ ↦ (6 : ℂ) from
    funext fun x ↦ cubicPotential_fiberDeriv₃ z x, fiberDeriv_const]

private lemma quarticPotential_fiberDeriv₄ (z θ : Fin (1 + 1) → ℂ) :
    fiberDeriv₄ (quarticPotential z) 0 0 0 0 θ = 24 := by
  have h1 : fiberDeriv (quarticPotential z) 0 = fun x ↦ (4 : ℂ) * (x 0) ^ 3 := funext fun x ↦ by
    rw [show quarticPotential z = fun y ↦ (y 0) ^ 4 from rfl, fiberDeriv_pow_zero]; ring
  have h2 : fiberDeriv₂ (quarticPotential z) 0 0 = fun x ↦ (12 : ℂ) * (x 0) ^ 2 := by
    ext x; rw [fiberDeriv₂, h1, fiberDeriv_const_mul_pow_zero 4 (k := 2)]; norm_num
  have h3 : fiberDeriv₃ (quarticPotential z) 0 0 0 = fun x ↦ (24 : ℂ) * (x 0) ^ 1 := by
    ext x; rw [fiberDeriv₃, h2, fiberDeriv_const_mul_pow_zero 12 (k := 1)]; norm_num
  rw [fiberDeriv₄, h3, fiberDeriv_const_mul_pow_zero 24 (k := 0)]; norm_num

example (z θ : Fin (1 + 1) → ℂ)
    (c₀ : ℂ) (c₁ : Fin (1 + 1) → ℂ) (c₂ : Fin (1 + 1) → Fin (1 + 1) → ℂ)
    (c₃ : Fin (1 + 1) → Fin (1 + 1) → Fin (1 + 1) → ℂ) :
    fiberDeriv₄ (fun x ↦ quarticPotential z x + darbouxFiberCubic (1 + 1) c₀ c₁ c₂ c₃ x)
      0 0 0 0 θ ≠ 0 := by
  have hcd : ContDiff ℂ 4 (quarticPotential z) := (contDiff_coord (n := 1 + 1) 0).pow 4
  rw [fiberDeriv₄_add_darbouxFiberCubic hcd, quarticPotential_fiberDeriv₄]; norm_num

example (z θ : Fin (1 + 1) → ℂ) :
    directionalFiberDeriv4 (quarticPotential z) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) θ = 24 := by
  simp [directionalFiberDeriv4, quarticPotential_fiberDeriv₄]

end Witnesses

end PaperLib.JoyceStructure

end
