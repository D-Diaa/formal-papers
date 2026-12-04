module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.SmoothAdmissible.HeckeAlgebra.Basic
public import PaperLib.RepresentationTheory.SmoothAdmissible.HeckeAlgebra.SphericalEquivalence
public import PaperLib.RepresentationTheory.SmoothAdmissible.MatrixCoefficient
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.UnramifiedSiegelSection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.HeckeRing.Normalizer
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Unramified Spherical Matrix Coefficients for Split $\mathrm{GL}_1$ and Inert $U(1, 1)$

This module establishes the spherical Hecke-to-matrix-coefficient bridge and explicit Cartan
evaluations for unramified unitary groups over non-Archimedean local fields, proved
unconditionally from standard Lean axioms:

1. **General spherical Hecke-matrix-coefficient correspondence**: for any Hecke triple `(⊤, K, K)`
   and $K$-bi-invariant pairing `(v, φ)`, relates the Hecke operator eigenvalue of `[K g K]` to
   `[K g K : K] * smoothMatrixCoeff ρ v.1 φ g`, and lifts invariant functionals on $V^K$ to
   $K$-fixed smooth dual vectors via `Representation.smoothAverage`.
2. **Split $\mathrm{GL}_1(F)$ and $U(H_1^{\mathrm{split}})$**: proves `[K₁ g K₁ : K₁] = 1` and the
   exact character formula `smoothMatrixCoeff ρ v.1 φ (cartanDiag π ![m]) = β ^ m` (`m : ℤ`)
   from `HeckeCosetModule.single_mul_single_of_mem_normalizer`.
3. **Inert $U(1, 1)(E/F)$ (valid in all residue characteristics, including $2$)**: proves the
   explicit coset bijection $K_2 / H_k \simeq (\mathcal{O}_F / \mathfrak{m}_F^{2k}) \oplus
   (\mathcal{O}_F / \mathfrak{m}_F^{2k-1})$ and the exact double-coset degree
   `[K₂ g_k K₂ : K₂] = (q_F + 1) * q_F ^ (2 * k - 1)` for `k ≥ 1` (`1` for `k = 0`).
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open UnitarySimilitude PaperLib.UnitarySiegelEisenstein

namespace UnitaryDoubling

/-! ### Section 1: General Spherical Hecke-Matrix-Coefficient Bridge -/

section SphericalHeckeMatrixCoeff

open Representation

/-- **Spherical Hecke pairing identity**: for any subgroup `K ≤ G` forming a Hecke triple
`(⊤, K, K)`, any `K`-invariant vector `v`, and any `K`-invariant smooth dual functional `φ`,
pairing `(HeckeCosetModule.single ℂ [K g K] 1) • v` with `φ` equals
`[K g K : K] * smoothMatrixCoeff ρ v.1 φ g`. -/
theorem hecke_single_smul_pairing_eq_degree_mul_matrixCoeff {G V : Type*} [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
    [IsHeckeTriple (⊤ : Submonoid G) K K] (v : invariants (ρ.comp K.subtype))
    (φ : ρ.dual.smoothSubmodule)
    (hφ : ∀ (k : K) (x : V), (φ : Module.Dual ℂ V) (ρ (k : G) x) = (φ : Module.Dual ℂ V) x)
    (g : G) :
    let D : HeckeCoset (⊤ : Submonoid G) K K := HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩
    (φ : Module.Dual ℂ V) ((HeckeCosetModule.single ℂ D 1 • v).1) =
      (D.degree : ℂ) * smoothMatrixCoeff ρ v.1 φ g := by
  classical
  intro D
  rw [coe_hecke_single_smul_invariants_decomp, map_sum,
    HeckeCoset.degree_eq_card_decompQuotient]
  have hterm : ∀ i : DoubleCoset.DecompQuotient K K (D.rep : G),
      (φ : Module.Dual ℂ V) (ρ ((i.out : G) * (D.rep : G)) v.1) =
        smoothMatrixCoeff ρ v.1 φ g := by
    intro i
    have hrep : (D.rep : G) ∈ DoubleCoset.doubleCoset g (K : Set G) K := by
      simpa only [D, HeckeCoset.toSet_mk] using HeckeCoset.rep_mk_mem_doubleCoset
        (H₁ := K) (H₂ := K) ⟨g, Submonoid.mem_top g⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, hdeq⟩ := DoubleCoset.mem_doubleCoset.mp hrep
    have hmul : (i.out : G) * (D.rep : G) = (((i.out : G) * k₁) * g) * k₂ := by
      rw [congrArg ((i.out : G) * ·) hdeq]; group
    rw [hmul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    have hik : (i.out : G) * k₁ ∈ K := K.mul_mem i.out.2 hk₁
    rw [hφ ⟨(i.out : G) * k₁, hik⟩ _]
    have hv : ρ k₂ v.1 = v.1 := (mem_invariants _ v.1).mp v.2 ⟨k₂, hk₂⟩
    rw [hv, smoothMatrixCoeff_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Smooth-dual-invariants version of `hecke_single_smul_pairing_eq_degree_mul_matrixCoeff`
for a compact open subgroup `K : OpenSubgroup G`. -/
theorem hecke_single_smul_pairing_of_mem_invariants {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : invariants (ρ.comp K.toSubgroup.subtype))
    (φ : invariants (ρ.smoothDual.comp K.toSubgroup.subtype)) (g : G) :
    let _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
      OpenSubgroup.isHeckeTriple_top K hK
    let D : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
      HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨g, Submonoid.mem_top g⟩
    (φ.1 : Module.Dual ℂ V) ((HeckeCosetModule.single ℂ D 1 • v).1) =
      (D.degree : ℂ) * smoothMatrixCoeff ρ v.1 φ.1 g := by
  let _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K hK
  refine hecke_single_smul_pairing_eq_degree_mul_matrixCoeff ρ K.toSubgroup v φ.1 (fun k x ↦ ?_) g
  have hk_eq := (mem_invariants _ φ.1).mp φ.2 k⁻¹
  have hval := congrArg (fun ψ : ρ.dual.smoothSubmodule ↦ (ψ : Module.Dual ℂ V) x) hk_eq
  change (φ.1 : Module.Dual ℂ V) (ρ ((k : G)⁻¹)⁻¹ x) = (φ.1 : Module.Dual ℂ V) x at hval
  rwa [inv_inv] at hval

/-- When `v` is a `𝕋 (⊤, K, K) ℂ`-eigenvector at `[K g K]` with eigenvalue `c` and `φ v.1 = 1`,
`[K g K : K] * smoothMatrixCoeff ρ v.1 φ g = c`. -/
theorem sphericalMatrixCoeff_eq_heckeEigenvalue_div_degree {G V : Type*} [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
    [IsHeckeTriple (⊤ : Submonoid G) K K] (v : invariants (ρ.comp K.subtype))
    (φ : ρ.dual.smoothSubmodule)
    (hφ : ∀ (k : K) (x : V), (φ : Module.Dual ℂ V) (ρ (k : G) x) = (φ : Module.Dual ℂ V) x)
    (hφ1 : (φ : Module.Dual ℂ V) v.1 = 1) (g : G) (c : ℂ)
    (heig : HeckeCosetModule.single ℂ (HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩) 1 • v = c • v) :
    ((HeckeCoset.mk K K ⟨g, Submonoid.mem_top g⟩).degree : ℂ) * smoothMatrixCoeff ρ v.1 φ g =
      c := by
  rw [← hecke_single_smul_pairing_eq_degree_mul_matrixCoeff ρ K v φ hφ g, heig]
  change (φ : Module.Dual ℂ V) (c • v.1) = c
  rw [map_smul, hφ1, smul_eq_mul, mul_one]

/-- Lifting any linear functional on `K`-invariants to a `K`-fixed smooth dual vector via
`Representation.smoothAverage`. -/
theorem exists_sphericalDual_of_invariants_linearMap {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ρ.IsSmooth) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (ψ : invariants (ρ.comp K.toSubgroup.subtype) →ₗ[ℂ] ℂ) :
    ∃ φ : invariants (ρ.smoothDual.comp K.toSubgroup.subtype),
      ∀ w : invariants (ρ.comp K.toSubgroup.subtype), (φ.1 : Module.Dual ℂ V) w.1 = ψ w := by
  let avg : V →ₗ[ℂ] invariants (ρ.comp K.toSubgroup.subtype) :=
    { toFun x := ⟨smoothAverage ρ hρ K hK x, smoothAverage_mem_invariants ρ hρ K hK x⟩
      map_add' x y := Subtype.ext (map_add _ x y)
      map_smul' c x := Subtype.ext (map_smul _ c x) }
  let φ₀ : Module.Dual ℂ V := ψ.comp avg
  have hinv : ∀ k ∈ K.toSubgroup, ∀ x : V, φ₀ (ρ k x) = φ₀ x := fun k hk x ↦ by
    change ψ ⟨smoothAverage ρ hρ K hK (ρ k x), _⟩ = ψ ⟨smoothAverage ρ hρ K hK x, _⟩
    congr 1; apply Subtype.ext
    exact smoothAverage_ρ_apply ρ hρ K hK hk x
  have hmem : φ₀ ∈ ρ.dual.smoothSubmodule := (mem_smoothSubmodule_iff).mpr ⟨K, fun k hk ↦ by
    ext x
    change φ₀ (ρ k⁻¹ x) = φ₀ x
    exact hinv k⁻¹ (K.toSubgroup.inv_mem hk) x⟩
  refine ⟨⟨⟨φ₀, hmem⟩, (mem_invariants _ _).mpr fun k ↦ Subtype.ext (by
    ext x; exact hinv k⁻¹ (K.toSubgroup.inv_mem k.2) x)⟩, fun w ↦ ?_⟩
  change ψ ⟨smoothAverage ρ hρ K hK w.1, _⟩ = ψ w
  congr 1; apply Subtype.ext
  exact smoothAverage_eq_self_of_mem ρ hρ K hK w.2

end SphericalHeckeMatrixCoeff

/-! ### Section 2: Split $\mathrm{GL}_1$ and $U(H_1^{\mathrm{split}})$ Matrix Coefficients -/

section SplitGL1MatrixCoeff

open Representation Matrix.GeneralLinearGroup
open scoped Pointwise

private lemma gl1_comm {F : Type*} [Field F] (a b : GL (Fin 1) F) : a * b = b * a := by
  apply Units.ext; ext i j
  fin_cases i; fin_cases j
  simp [Units.val_mul, Matrix.mul_apply, mul_comm]

/-- Every double coset in $\mathrm{GL}_1(F)$ with respect to $\mathrm{GL}_1(\mathcal{O}_F)$
has degree `1`. -/
theorem gl1_doubleCoset_degree_eq_one {F : Type*} [Field F] [ValuativeRel F]
    (g : GL (Fin 1) F) :
    (HeckeCoset.mk (integralSubgroup (Fin 1) 𝒪[F]) (integralSubgroup (Fin 1) 𝒪[F])
      ⟨g, Submonoid.mem_top g⟩).degree = 1 := by
  rw [HeckeCoset.degree_mk]
  have hconj : ConjAct.toConjAct g • integralSubgroup (Fin 1) 𝒪[F] =
      integralSubgroup (Fin 1) 𝒪[F] := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv,
      show g⁻¹ * x * g = x from by rw [gl1_comm g⁻¹ x, inv_mul_cancel_right]]
  rw [hconj, Subgroup.relIndex_self]

/-- Every double coset in $\mathrm{U}(H_1^{\mathrm{split}})$ with respect to its maximal compact
subgroup has degree `1`. -/
theorem splitU1_doubleCoset_degree_eq_one {F : Type*} [Field F] [ValuativeRel F]
    (g : U (splitUnitaryForm 1 F).val) :
    (HeckeCoset.mk (splitUnitaryCompact 1 F) (splitUnitaryCompact 1 F)
      ⟨g, Submonoid.mem_top g⟩).degree = 1 := by
  rw [HeckeCoset.degree_mk]
  have hcomm : ∀ a b : U (splitUnitaryForm 1 F).val, a * b = b * a := fun a b ↦
    (splitUnitaryEquivGL 1 F).injective <| by
      rw [map_mul, map_mul, gl1_comm]
  have hconj : ConjAct.toConjAct g • splitUnitaryCompact 1 F = splitUnitaryCompact 1 F := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv,
      show g⁻¹ * x * g = x from by rw [hcomm g⁻¹ x, inv_mul_cancel_right]]
  rw [hconj, Subgroup.relIndex_self]

/-- The integral open subgroup `integralOpenSubgroup F n` of `GL (Fin n) F` is compact. -/
theorem isCompact_integralOpenSubgroup (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    IsCompact (integralOpenSubgroup F n : Set (GL (Fin n) F)) := by
  change IsCompact ((integralOpenSubgroup F n).toSubgroup : Set (GL (Fin n) F))
  rw [integralOpenSubgroup_toSubgroup]
  exact isCompact_integralSubgroup n

/-- Multiplication of `HeckeCosetModule.single` elements in the spherical Hecke algebra of
$\mathrm{GL}_1(F)$ reduces to group multiplication in $\mathrm{GL}_1(F)$. -/
theorem gl1_hecke_single_mul_single {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (g₁ g₂ : GL (Fin 1) F) :
    let K₁ := integralOpenSubgroup F 1
    let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
      OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
    HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨g₁, Submonoid.mem_top g₁⟩) 1 *
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨g₂, Submonoid.mem_top g₂⟩) 1 =
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨g₁ * g₂, Submonoid.mem_top (g₁ * g₂)⟩) 1 := by
  intro K₁ _
  have hnorm : g₁ ∈ Subgroup.normalizer (K₁.toSubgroup : Set (GL (Fin 1) F)) := by
    intro x
    have hconj : g₁ * x * g₁⁻¹ = x := by rw [gl1_comm g₁ x, mul_inv_cancel_right]
    rw [hconj]
  simpa using HeckeCosetModule.single_mul_single_of_mem_normalizer (Δ := (⊤ : Submonoid _))
    (Γ := K₁.toSubgroup) ℂ (x := ⟨g₁, Submonoid.mem_top g₁⟩) (y := ⟨g₂, Submonoid.mem_top g₂⟩)
    hnorm

/-- **Split $\mathrm{GL}_1(F)$ unramified spherical matrix coefficient**: if `v` is a spherical
Hecke eigenvector at the uniformizer `π₁ = diag(π)` with eigenvalue `β : ℂˣ` and `φ v.1 = 1`,
then `smoothMatrixCoeff ρ v.1 φ (cartanDiag π ![m]) = (β : ℂ) ^ m` for every `m : ℤ`. -/
theorem gl1_sphericalMatrixCoeff_eq_zpow {F V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 1) F) V)
    (v : invariants (ρ.comp (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants (ρ.smoothDual.comp (integralOpenSubgroup F 1).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ} (β : ℂˣ)
    (heig :
      let K₁ := integralOpenSubgroup F 1
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
      let π₁ : GL (Fin 1) F := cartanDiag π (Multiplicative.ofAdd ![1])
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
          (β : ℂ) • v)
    (m : ℤ) :
    smoothMatrixCoeff ρ v.1 φ.1 (cartanDiag π (Multiplicative.ofAdd ![m])) = (β : ℂ) ^ m := by
  let K₁ := integralOpenSubgroup F 1
  let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
  let π₁ : GL (Fin 1) F := cartanDiag π (Multiplicative.ofAdd ![1])
  let Tpos := HeckeCosetModule.single ℂ
    (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) (1 : ℂ)
  let Tneg := HeckeCosetModule.single ℂ
    (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁⁻¹, Submonoid.mem_top π₁⁻¹⟩) (1 : ℂ)
  have hmul_one : Tpos * Tneg = 1 := by
    change HeckeCosetModule.single ℂ _ 1 * HeckeCosetModule.single ℂ _ 1 = 1
    rw [gl1_hecke_single_mul_single π₁ π₁⁻¹]
    simp only [mul_inv_cancel, ← HeckeCoset.one_def, ← HeckeCosetModule.one_def]
  have heig_neg : Tneg • v = (β⁻¹ : ℂˣ) • v := by
    have h1 : Tpos • (Tneg • v) = (Tpos * Tneg) • v := (mul_smul Tpos Tneg v).symm
    rw [hmul_one, one_smul] at h1
    have h2 : Tpos • ((β⁻¹ : ℂˣ) • v) = v := by
      rw [smul_comm, show Tpos • v = (β : ℂ) • v from heig, Units.smul_def, smul_smul]
      change (((β⁻¹ : ℂˣ) : ℂ) * (β : ℂ)) • v = v
      simp
    have h3 : (β : ℂ) • (Tneg • v) = (β : ℂ) • ((β⁻¹ : ℂˣ) • v) := by
      calc (β : ℂ) • (Tneg • v) = Tpos • (Tneg • v) := by
            have hT : Tpos • (Tneg • v) = Tneg • (Tpos • v) := by
              rw [← mul_smul, ← mul_smul]
              have hcomm : Tpos * Tneg = Tneg * Tpos := by
                rw [gl1_hecke_single_mul_single, gl1_hecke_single_mul_single, mul_inv_cancel,
                  inv_mul_cancel]
              rw [hcomm]
            rw [hT, show Tpos • v = (β : ℂ) • v from heig, smul_comm]
        _ = v := h1
        _ = Tpos • ((β⁻¹ : ℂˣ) • v) := h2.symm
        _ = (β : ℂ) • ((β⁻¹ : ℂˣ) • v) := by
            rw [smul_comm, show Tpos • v = (β : ℂ) • v from heig, Units.smul_def, Units.smul_def,
              smul_smul, smul_smul, mul_comm]
    have hne : (β : ℂ) ≠ 0 := Units.ne_zero β
    have h4 := congrArg ((β : ℂ)⁻¹ • ·) h3
    simpa [smul_smul, inv_mul_cancel₀ hne] using h4
  have hpow : ∀ (a : GL (Fin 1) F) (ca : ℂ) (k : ℕ),
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨a, Submonoid.mem_top a⟩) 1 • v = ca • v →
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨a ^ k, Submonoid.mem_top (a ^ k)⟩) 1 • v =
          ca ^ k • v := by
    intro a ca k ha
    induction k with
    | zero =>
      simp only [pow_zero, one_smul]
      rw [← HeckeCoset.one_def, ← HeckeCosetModule.one_def, one_smul]
    | succ k ih =>
      rw [pow_succ', ← gl1_hecke_single_mul_single, mul_smul, ih, smul_comm, ha, smul_smul,
        pow_succ', mul_comm ca]
  have hmc : ∀ g : GL (Fin 1) F, ∀ c : ℂ,
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨g, Submonoid.mem_top g⟩) 1 • v = c • v →
      smoothMatrixCoeff ρ v.1 φ.1 g = c := by
    intro g c hg
    have hdeg : (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨g, Submonoid.mem_top g⟩).degree = 1 :=
      by simpa [K₁, integralOpenSubgroup_toSubgroup] using gl1_doubleCoset_degree_eq_one g
    have hpair := hecke_single_smul_pairing_of_mem_invariants ρ K₁
      (isCompact_integralOpenSubgroup F 1) v φ g
    dsimp only at hpair
    rw [hg, hdeg, Nat.cast_one, one_mul] at hpair
    change (φ.1 : Module.Dual ℂ V) (c • v.1) = _ at hpair
    rw [map_smul, hφ1, smul_eq_mul, mul_one] at hpair
    exact hpair.symm
  have hpow_nat : ∀ k : ℕ, cartanDiag π (Multiplicative.ofAdd ![(k : ℤ)]) = π₁ ^ k := by
    intro k
    induction k with
    | zero =>
      have h0 : Multiplicative.ofAdd ![((0 : ℕ) : ℤ)] = 1 := by ext i; fin_cases i; simp
      rw [h0, cartanDiag_one, pow_zero]
    | succ k ih =>
      have hk : Multiplicative.ofAdd ![((k + 1 : ℕ) : ℤ)] =
          Multiplicative.ofAdd ![(k : ℤ)] * Multiplicative.ofAdd ![1] := by
        ext i; fin_cases i; simp [Nat.cast_add]
      rw [hk, cartanDiag_mul, ih, pow_succ]
  have hcartan_zpow : ∀ r : ℤ, cartanDiag π (Multiplicative.ofAdd ![r]) = π₁ ^ r := by
    intro r
    rcases Int.eq_nat_or_neg r with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast]; exact hpow_nat k
    · have hneg : Multiplicative.ofAdd ![-(k : ℤ)] = (Multiplicative.ofAdd ![(k : ℤ)])⁻¹ := by
        ext i; fin_cases i; rfl
      rw [hneg, ← cartanDiag_inv, hpow_nat k, _root_.zpow_neg, zpow_natCast]
  rw [hcartan_zpow]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast]
    exact hmc (π₁ ^ k) ((β : ℂ) ^ k) (hpow π₁ (β : ℂ) k heig)
  · have hlhs : π₁ ^ (-(k : ℤ)) = (π₁⁻¹) ^ k := by
      rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    have hrhs : (β : ℂ) ^ (-(k : ℤ)) = ((β⁻¹ : ℂˣ) : ℂ) ^ k := by
      rw [_root_.zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, inv_pow]
    rw [hlhs, hrhs]
    exact hmc ((π₁⁻¹) ^ k) (((β⁻¹ : ℂˣ) : ℂ) ^ k) (hpow π₁⁻¹ ((β⁻¹ : ℂˣ) : ℂ) k heig_neg)

/-- **Split $\mathrm{U}(H_1^{\mathrm{split}})$ unramified spherical matrix coefficient**
transferred along `splitUnitaryEquivGL 1 F`. -/
theorem splitU1_sphericalMatrixCoeff_eq_zpow {F V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
    (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants ((Representation.smoothDual
      (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ} (β : ℂˣ)
    (heig :
      let K₁ := integralOpenSubgroup F 1
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
      let π₁ : GL (Fin 1) F := cartanDiag π (Multiplicative.ofAdd ![1])
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
          (β : ℂ) • v)
    (m : ℤ) :
    (φ.1 : Module.Dual ℂ V)
      (ρ ((splitUnitaryEquivGL 1 F).symm (cartanDiag π (Multiplicative.ofAdd ![m]))) v.1) =
      (β : ℂ) ^ m := by
  let ρ' := ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom
  have h := gl1_sphericalMatrixCoeff_eq_zpow ρ' v φ hφ1 β heig m
  simpa [ρ', smoothMatrixCoeff_apply] using h

end SplitGL1MatrixCoeff

/-! ### Section 3: Inert $U(1, 1)(E/F)$ Coset Classification and Double-Coset Degree -/

section InertU11CosetsAndMacdonald

open Representation Matrix.GeneralLinearGroup

private lemma fin2_cases_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

/-- Explicit inverse matrix of any element `u ∈ U J₂`
($J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$). -/
theorem inertU11_inv_val {E : Type*} [Field E] [StarRing E]
    (u : U (canonicalInertSkewForm 2 E 1).val) :
    (u⁻¹).1.val = !![star (u.1.val 1 1), -star (u.1.val 0 1);
      -star (u.1.val 1 0), star (u.1.val 0 0)] := by
  have hu : u.1.val * (canonicalInertSkewForm 2 E 1).val * u.1.valᴴ =
      (canonicalInertSkewForm 2 E 1).val := mem_U_iff.mp u.2
  have hJ_val : (canonicalInertSkewForm 2 E 1).val = !![0, (1 : E); -1, 0] := by
    rw [canonicalInertSkewForm_even (by decide), ConjugateSelfDualBaseChange.antiDiagAltGL_val]
    ext i j; rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
    rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;> simp
  have hJ_sq : (canonicalInertSkewForm 2 E 1).val * (canonicalInertSkewForm 2 E 1).val = -1 := by
    rw [hJ_val]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
      simp only [Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte] <;> ring
  let J : Matrix (Fin 2) (Fin 2) E := (canonicalInertSkewForm 2 E 1).val
  let M : Matrix (Fin 2) (Fin 2) E := -(J * u.1.valᴴ * J)
  have hmul : u.1.val * M = 1 := by
    dsimp only [M, J]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, hJ_sq, neg_neg]
  have hinv_eq : (u⁻¹).1.val = M := by
    calc (u⁻¹).1.val = (u⁻¹).1.val * (u.1.val * M) := by rw [hmul, Matrix.mul_one]
      _ = ((u⁻¹).1.val * u.1.val) * M := (Matrix.mul_assoc _ _ _).symm
      _ = M := by
        change ((u.1⁻¹).val * u.1.val) * M = M
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hJ_entry : ∀ r s : Fin 2, J r s = !![0, (1 : E); -1, 0] r s := fun r s ↦ by
    dsimp only [J]; rw [hJ_val]
  rw [hinv_eq]
  ext i j
  dsimp only [M]
  rw [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [hJ_entry]
  rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- Entrywise characterization of `inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val`:
since `u⁻¹` has entries `± star (u i j)`, `u ∈ K₂` iff every entry of `u` lies in `𝒪[E]`. -/
theorem mem_inertU11Compact_iff_entries {E : Type*} [Field E] [ValuativeRel E] [StarRing E]
    (hstar_mem : ∀ x : E, x ∈ 𝒪[E] → star x ∈ 𝒪[E])
    {u : U (canonicalInertSkewForm 2 E 1).val} :
    u ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val ↔
      ∀ i j : Fin 2, u.1.val i j ∈ 𝒪[E] := by
  rw [mem_inertUnitaryCompact_iff, GeneralLinearGroup.mem_integralSubgroup_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i j ↦ ?_⟩⟩
  change (u⁻¹).1.val i j ∈ 𝒪[E]
  rw [inertU11_inv_val u]
  rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact hstar_mem _ (h 1 1)
  · exact neg_mem (hstar_mem _ (h 0 1))
  · exact neg_mem (hstar_mem _ (h 1 0))
  · exact hstar_mem _ (h 0 0)

/-- Defining equations of `u ∈ U J₂`: `a d⋆ - b c⋆ = 1`, `d⋆ a - b⋆ c = 1`, `d⋆ b = b⋆ d`,
`c d⋆ = d c⋆`, and `a b⋆ = b a⋆`. -/
theorem inertU11_entry_relations {E : Type*} [Field E] [StarRing E]
    (u : U (canonicalInertSkewForm 2 E 1).val) :
    let a := u.1.val 0 0
    let b := u.1.val 0 1
    let c := u.1.val 1 0
    let d := u.1.val 1 1
    a * star d - b * star c = 1 ∧ star d * a - star b * c = 1 ∧
      star d * b = star b * d ∧ c * star d = d * star c ∧ a * star b = b * star a := by
  have h1 : (u⁻¹).1.val * u.1.val = 1 := by
    change (u.1⁻¹).val * u.1.val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : u.1.val * (u⁻¹).1.val = 1 := by
    change u.1.val * (u.1⁻¹).val = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [inertU11_inv_val u] at h1 h2
  have h2_00 := congrFun (congrFun h2 0) 0
  have h2_01 := congrFun (congrFun h2 0) 1
  have h2_11 := congrFun (congrFun h2 1) 1
  have h1_00 := congrFun (congrFun h1 0) 0
  have h1_01 := congrFun (congrFun h1 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.reduceEq,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2_00 h2_01 h2_11 h1_00 h1_01
  refine ⟨by linear_combination h2_00, by linear_combination h1_00, by linear_combination h1_01,
    ?_, by linear_combination -h2_01⟩
  have h2_10 := congrFun (congrFun h2 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.reduceEq, ↓reduceIte,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2_10
  linear_combination h2_10

/-- Upper-triangular unipotent element $\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \in U(J_2)$
for $x \in F$. -/
def inertU11Unipotent {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z) (x : F) :
    U (canonicalInertSkewForm 2 E 1).val :=
  ⟨{ val := !![1, algebraMap F E x; 0, 1]
     inv := !![1, -(algebraMap F E x); 0, 1]
     val_inv := by
       ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
       rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
         simp only [Matrix.one_apply, ↓reduceIte, Fin.reduceEq, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
     inv_val := by
       ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
       rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
         simp only [Matrix.one_apply, ↓reduceIte, Fin.reduceEq, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring }, by
    rw [mem_U_iff, canonicalInertSkewForm_even (by decide),
      ConjugateSelfDualBaseChange.antiDiagAltGL_val]
    have hx : star (algebraMap F E x) = algebraMap F E x := by
      rw [hstar]; exact σ.commutes x
    have hJ : ConjugateSelfDualBaseChange.antiDiagAltMatrix E 2 = !![0, (1 : E); -1, 0] := by
      ext i j; rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
      rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;> simp
    rw [hJ]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, star_zero, hx] <;> ring⟩

@[simp, grind =] theorem inertU11Unipotent_coe {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z) (x : F) :
    (inertU11Unipotent σ hstar x).1.val = !![1, algebraMap F E x; 0, 1] := by rfl

@[simp, grind =] theorem inertU11Unipotent_inv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z) (x : F) :
    (inertU11Unipotent σ hstar x)⁻¹ = inertU11Unipotent σ hstar (-x) := by
  apply Subtype.ext; apply Units.ext
  rw [show ((inertU11Unipotent σ hstar x)⁻¹).1.val = !![1, -(algebraMap F E x); 0, 1] from rfl,
    inertU11Unipotent_coe, map_neg]

theorem inertU11Unipotent_mul {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z) (x y : F) :
    inertU11Unipotent σ hstar x * inertU11Unipotent σ hstar y =
      inertU11Unipotent σ hstar (x + y) := by
  apply Subtype.ext; apply Units.ext
  change (inertU11Unipotent σ hstar x).1.val * (inertU11Unipotent σ hstar y).1.val = _
  rw [inertU11Unipotent_coe, inertU11Unipotent_coe, inertU11Unipotent_coe, map_add]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- The Weyl element $w = J_2 \in U(J_2) \cap K_2$. -/
noncomputable def inertU11Weyl (E : Type*) [Field E] [StarRing E] :
    U (canonicalInertSkewForm 2 E 1).val :=
  ⟨canonicalInertSkewForm 2 E 1, by
    have hH : (canonicalInertSkewForm 2 E 1).valᴴ = -(canonicalInertSkewForm 2 E 1).val :=
      canonicalInertSkewForm_even_conjTranspose (by decide) 1
    have hJ : (canonicalInertSkewForm 2 E 1).val = !![0, (1 : E); -1, 0] := by
      rw [canonicalInertSkewForm_even (by decide), ConjugateSelfDualBaseChange.antiDiagAltGL_val]
      ext i j; rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
      rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;> simp
    rw [mem_U_iff, hH, Matrix.mul_neg, hJ]
    ext i j
    rw [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring⟩

@[simp, grind =] theorem inertU11Weyl_coe (E : Type*) [Field E] [StarRing E] :
    (inertU11Weyl E).1.val = !![0, (1 : E); -1, 0] := by
  change (canonicalInertSkewForm 2 E 1).val = _
  rw [canonicalInertSkewForm_even (by decide), ConjugateSelfDualBaseChange.antiDiagAltGL_val]
  ext i j; rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
  rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;> simp

theorem inertU11Weyl_mem_compact (E : Type*) [Field E] [ValuativeRel E] [StarRing E] :
    inertU11Weyl E ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val := by
  rw [mem_inertUnitaryCompact_iff]
  exact canonicalInertSkewForm_mem_integral (𝒪[E]).one_mem (𝒪[E]).one_mem

/-- Fixed elements under a nontrivial $F$-automorphism of a quadratic extension lie in $F$. -/
theorem exists_eq_algebraMap_of_gal_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {x : E}
    (hx : σ x = x) : ∃ y : F, algebraMap F E y = x := by
  have hne : ∃ θ : E, σ θ ≠ θ := by
    by_contra h; exact hσ (AlgEquiv.ext fun z ↦ not_not.mp fun hc ↦ h ⟨z, hc⟩)
  obtain ⟨θ, hθ⟩ := hne
  have hθ_nmem : θ ∉ Set.range (algebraMap F E) := by
    rintro ⟨r, rfl⟩; exact hθ (σ.commutes r)
  obtain ⟨a, b, rfl⟩ := Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F E
    hθ_nmem x
  have h1 : σ (algebraMap F E b + algebraMap F E a * θ) =
      algebraMap F E b + algebraMap F E a * σ θ := by
    rw [map_add, map_mul, σ.commutes, σ.commutes]
  rw [h1] at hx
  have h2 : algebraMap F E a * (σ θ - θ) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp h2 with ha | hsub
  · refine ⟨b, ?_⟩; rw [ha, zero_mul, add_zero]
  · exact absurd (sub_eq_zero.mp hsub) hθ

section QuadraticFixedField

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E]

omit [Algebra.IsQuadraticExtension F E] in
/-- An element of $F$ is integral in an unramified extension $E/F$ iff it is integral in $F$. -/
@[grind =] theorem algebraMap_mem_integerRing_iff [TauCeti.IsUnramified F E] (y : F) :
    algebraMap F E y ∈ 𝒪[E] ↔ y ∈ 𝒪[F] := by
  by_cases hy : y = 0
  · subst hy; simp [(𝒪[E]).zero_mem, (𝒪[F]).zero_mem]
  · let u : Fˣ := Units.mk0 y hy
    change (Units.map (algebraMap F E : F →* E) u : E) ∈ 𝒪[E] ↔ (u : F) ∈ 𝒪[F]
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.IsUnramified.normalizedValuation_algebraMap]

/-- Upper-triangular unipotent element $\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$ lies in
$K_2$ when $x \in \mathcal{O}_F$. -/
theorem inertU11Unipotent_mem_compact [StarRing E] (σ : E ≃ₐ[F] E)
    (hstar : ∀ z : E, star z = σ z) [TauCeti.IsUnramified F E] {x : F} (hx : x ∈ 𝒪[F]) :
    inertU11Unipotent σ hstar x ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val := by
  have hstar_mem : ∀ w : E, w ∈ 𝒪[E] → star w ∈ 𝒪[E] := fun w hw ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hw
  rw [mem_inertU11Compact_iff_entries hstar_mem]
  intro i j
  rw [inertU11Unipotent_coe]
  rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (𝒪[E]).one_mem
  · exact (algebraMap_mem_integerRing_iff x).mpr hx
  · exact (𝒪[E]).zero_mem
  · exact (𝒪[E]).one_mem

end QuadraticFixedField

section CosetClassification

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]

open scoped Pointwise in
/-- Stabilizer membership in $H_k = (g_k K_2 g_k^{-1}) \cap K_2$ is equivalent to the $(1, 2)$
entry of $m \in K_2$ being divisible by $\pi_F^{2k}$ in $\mathcal{O}_E$. -/
theorem inertU11_stabilizer_mem_iff (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ)
    (m : inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) :
    m ∈ (ConjAct.toConjAct (inertU11CartanDiag σ hstar π (k : ℤ)) •
      inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val).subgroupOf
      (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) ↔
      ∃ q : 𝒪[E], m.1.1.val 0 1 = (algebraMap F E (π : F)) ^ (2 * k) * (q : E) := by
  have hstar_mem : ∀ w : E, w ∈ 𝒪[E] → star w ∈ 𝒪[E] := fun w hw ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hw
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv,
    mem_inertU11Compact_iff_entries hstar_mem]
  have hm := (mem_inertU11Compact_iff_entries hstar_mem).mp m.2
  have hπ_ne : algebraMap F E (π : F) ≠ 0 :=
    (map_ne_zero _).mpr (Units.ne_zero π)
  have hconj_val : ∀ i j : Fin 2,
      (((inertU11CartanDiag σ hstar π (k : ℤ))⁻¹ * m.1 *
        inertU11CartanDiag σ hstar π (k : ℤ)).1.val i j) =
        (algebraMap F E (π : F)) ^ (if i = 0 then -(k : ℤ) else (k : ℤ)) * m.1.1.val i j *
          (algebraMap F E (π : F)) ^ (if j = 0 then (k : ℤ) else -(k : ℤ)) := by
    intro i j
    have hginv_elem : (inertU11CartanDiag σ hstar π (k : ℤ))⁻¹ =
        inertU11CartanDiag σ hstar π (-(k : ℤ)) := by
      refine inv_eq_of_mul_eq_one_right (Subtype.ext (Units.ext ?_))
      change (inertU11CartanDiag σ hstar π (k : ℤ)).1.val *
        (inertU11CartanDiag σ hstar π (-(k : ℤ))).1.val = 1
      rw [inertU11CartanDiag_coe, inertU11CartanDiag_coe, Matrix.diagonal_mul_diagonal]
      ext r s
      rcases fin2_cases_eq r with rfl | rfl <;> rcases fin2_cases_eq s with rfl | rfl <;>
        simp [_root_.zpow_neg, mul_inv_cancel₀, inv_mul_cancel₀, hπ_ne]
    have hginv : ((inertU11CartanDiag σ hstar π (k : ℤ))⁻¹).1.val =
        (inertU11CartanDiag σ hstar π (-(k : ℤ))).1.val := congrArg (fun u ↦ u.1.val) hginv_elem
    change (((inertU11CartanDiag σ hstar π (k : ℤ))⁻¹).1.val * m.1.1.val *
      (inertU11CartanDiag σ hstar π (k : ℤ)).1.val) i j = _
    rw [hginv, inertU11CartanDiag_coe, inertU11CartanDiag_coe, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
      simp [_root_.zpow_neg]
  have hπ_int : algebraMap F E (π : F) ∈ 𝒪[E] := by
    let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
    have hv : TauCeti.normalizedValuation E πE = Multiplicative.ofAdd 1 := by
      rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
    change (πE : E) ∈ 𝒪[E]
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hv, toAdd_ofAdd]; omega
  constructor
  · intro h
    have h01 := h 0 1
    rw [hconj_val 0 1] at h01
    simp only [↓reduceIte, Fin.reduceEq] at h01
    refine ⟨⟨_, h01⟩, ?_⟩
    have hpow : (algebraMap F E (π : F)) ^ (2 * k) *
        ((algebraMap F E (π : F)) ^ (-(k : ℤ)) * m.1.1.val 0 1 *
          (algebraMap F E (π : F)) ^ (-(k : ℤ))) = m.1.1.val 0 1 := by
      calc (algebraMap F E (π : F)) ^ (2 * k) * ((algebraMap F E (π : F)) ^ (-(k : ℤ)) *
            m.1.1.val 0 1 * (algebraMap F E (π : F)) ^ (-(k : ℤ)))
          = ((algebraMap F E (π : F)) ^ ((2 * k : ℕ) : ℤ) *
              ((algebraMap F E (π : F)) ^ (-(k : ℤ)) *
                (algebraMap F E (π : F)) ^ (-(k : ℤ)))) * m.1.1.val 0 1 := by
              rw [zpow_natCast]; ring
        _ = m.1.1.val 0 1 := by
            rw [← zpow_add₀ hπ_ne, ← zpow_add₀ hπ_ne,
              show (↑(2 * k) + (-(k : ℤ) + -(k : ℤ)) : ℤ) = 0 by omega, zpow_zero, one_mul]
    exact hpow.symm
  · rintro ⟨q, hq⟩ i j
    rw [hconj_val i j]
    rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl
    · simp only [↓reduceIte]
      rw [mul_assoc, mul_comm (m.1.1.val 0 0), ← mul_assoc, ← zpow_add₀ hπ_ne, neg_add_cancel,
        zpow_zero, one_mul]
      exact hm 0 0
    · simp only [↓reduceIte, Fin.reduceEq, hq]
      have heq : (algebraMap F E (π : F)) ^ (-(k : ℤ)) *
          ((algebraMap F E (π : F)) ^ (2 * k) * (q : E)) *
          (algebraMap F E (π : F)) ^ (-(k : ℤ)) = (q : E) := by
        calc (algebraMap F E (π : F)) ^ (-(k : ℤ)) *
              ((algebraMap F E (π : F)) ^ (2 * k) * (q : E)) *
              (algebraMap F E (π : F)) ^ (-(k : ℤ))
            = ((algebraMap F E (π : F)) ^ (-(k : ℤ)) *
                (algebraMap F E (π : F)) ^ ((2 * k : ℕ) : ℤ) *
                (algebraMap F E (π : F)) ^ (-(k : ℤ))) * (q : E) := by
                rw [zpow_natCast]; ring
          _ = (q : E) := by
              rw [← zpow_add₀ hπ_ne, ← zpow_add₀ hπ_ne,
                show (-(k : ℤ) + ↑(2 * k) + -(k : ℤ) : ℤ) = 0 by omega, zpow_zero, one_mul]
      rw [heq]; exact q.2
    · simp only [Fin.reduceEq, ↓reduceIte]
      have heq : (algebraMap F E (π : F)) ^ (k : ℤ) * m.1.1.val 1 0 *
          (algebraMap F E (π : F)) ^ (k : ℤ) =
          (algebraMap F E (π : F)) ^ (2 * k) * m.1.1.val 1 0 := by
        rw [← zpow_natCast, mul_assoc, mul_comm (m.1.1.val 1 0), ← mul_assoc, ← zpow_add₀ hπ_ne]
        congr 2; push_cast; omega
      rw [heq]
      exact (𝒪[E]).mul_mem ((𝒪[E]).pow_mem hπ_int _) (hm 1 0)
    · simp only [Fin.reduceEq, ↓reduceIte]
      rw [mul_assoc, mul_comm (m.1.1.val 1 1), ← mul_assoc, ← zpow_add₀ hπ_ne, add_neg_cancel,
        zpow_zero, one_mul]
      exact hm 1 1

/-- Explicit coset representatives `(𝒪[F] ⧸ 𝓂[F]^(2k)) ⊕ (𝒪[F] ⧸ 𝓂[F]^(2k-1)) → K₂` for `k ≥ 1`. -/
noncomputable def inertU11CosetRep (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z)
    (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) :
    (𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) ⊕ (𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1)) →
      inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val
  | Sum.inl x =>
    ⟨inertU11Unipotent σ hstar (x.out : F),
      inertU11Unipotent_mem_compact σ hstar (x.out : 𝒪[F]).2⟩
  | Sum.inr y =>
    ⟨inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y.out : F)),
      Subgroup.mul_mem _ (inertU11Weyl_mem_compact E)
        (inertU11Unipotent_mem_compact σ hstar ((𝒪[F]).mul_mem (by
          rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
            (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega) (y.out : 𝒪[F]).2))⟩

@[simp, grind =] theorem inertU11CosetRep_inl (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z)
    (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) (x : 𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) :
    (inertU11CosetRep σ hstar π hπ k (Sum.inl x) :
      U (canonicalInertSkewForm 2 E 1).val) =
      inertU11Unipotent σ hstar (x.out : F) := by rfl

@[simp, grind =] theorem inertU11CosetRep_inr (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z)
    (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) (y : 𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1)) :
    (inertU11CosetRep σ hstar π hπ k (Sum.inr y) :
      U (canonicalInertSkewForm 2 E 1).val) =
      inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y.out : F)) := by rfl

omit [Algebra.IsQuadraticExtension F E] [StarRing E] in
private lemma algebraMap_dvd_iff_dvd {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (n : ℕ) (z : 𝒪[F]) :
    (∃ q : 𝒪[E], (algebraMap F E (z : F)) = (algebraMap F E (π : F)) ^ n * (q : E)) ↔
      z ∈ 𝓂[F] ^ n := by
  obtain ⟨ϖF, hϖF, hϖF_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
  have hmax : 𝓂[F] ^ n = Ideal.span {ϖF ^ n} := by
    rw [hϖF.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [hmax, Ideal.mem_span_singleton]
  have hπ_ne : (π : F) ≠ 0 := Units.ne_zero π
  constructor
  · rintro ⟨q, hq⟩
    have hqF : (z : F) * (π : F) ^ (- (n : ℤ)) ∈ 𝒪[F] := by
      rw [← algebraMap_mem_integerRing_iff (E := E), map_mul, map_zpow₀, hq, _root_.zpow_neg,
        zpow_natCast, mul_comm ((algebraMap F E (π : F)) ^ n), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n ((map_ne_zero _).mpr hπ_ne)), mul_one]
      exact q.2
    refine ⟨⟨_, hqF⟩, Subtype.ext ?_⟩
    change (z : F) = (ϖF : F) ^ n * ((z : F) * (π : F) ^ (-(n : ℤ)))
    rw [hϖF_eq, _root_.zpow_neg, zpow_natCast, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero n hπ_ne), mul_one]
  · rintro ⟨y, hy⟩
    refine ⟨⟨algebraMap F E (y : F), (algebraMap_mem_integerRing_iff (y : F)).mpr y.2⟩, ?_⟩
    have hy' : (z : F) = (π : F) ^ n * (y : F) := by
      simpa [hϖF_eq] using congrArg Subtype.val hy
    rw [hy', map_mul, map_pow]

/-- **Bijection onto the inert $U(1, 1)$ double-coset quotient** for $k \ge 1$:
`DoubleCoset.DecompQuotient K₂ K₂ g_k ≃ (𝒪[F] ⧸ 𝓂[F]^(2k)) ⊕ (𝒪[F] ⧸ 𝓂[F]^(2k-1))`. -/
noncomputable def inertU11DecompQuotientEquiv (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    {k : ℕ} (hk : 1 ≤ k) :
    ((𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) ⊕ (𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1))) ≃
      DoubleCoset.DecompQuotient
        (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)
        (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)
        (inertU11CartanDiag σ hstar π (k : ℤ)) :=
  Equiv.ofBijective
    (fun s ↦ QuotientGroup.mk (inertU11CosetRep σ hstar π hπ k s)) <| by
    have hstar_mem : ∀ w : E, w ∈ 𝒪[E] → star w ∈ 𝒪[E] := fun w hw ↦ by
      rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hw
    have hπ_int : (π : F) ∈ 𝒪[F] := by
      rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
    have hπE_int : algebraMap F E (π : F) ∈ 𝒪[E] := (algebraMap_mem_integerRing_iff _).mpr hπ_int
    obtain ⟨ϖF, hϖF, hϖF_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
    have hϖE : Irreducible (algebraMap 𝒪[F] 𝒪[E] ϖF) :=
      TauCeti.IsUnramified.irreducible_algebraMap (K := F) (L := E) hϖF
    have hq_mk_out : ∀ {n : ℕ} (q : 𝒪[F] ⧸ 𝓂[F] ^ n) (z : 𝒪[F]),
        Ideal.Quotient.mk (𝓂[F] ^ n) z = q → z - q.out ∈ 𝓂[F] ^ n := by
      intro n q z hz
      rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, hz, Ideal.Quotient.mk_out]
    constructor
    · intro s₁ s₂ hs
      rw [QuotientGroup.eq, inertU11_stabilizer_mem_iff σ hstar hπ k] at hs
      rcases s₁ with x₁ | y₁ <;> rcases s₂ with x₂ | y₂
      · have h01 : ((inertU11CosetRep σ hstar π hπ k (Sum.inl x₁))⁻¹ *
            inertU11CosetRep σ hstar π hπ k (Sum.inl x₂)).1.1.val 0 1 =
            algebraMap F E ((x₂.out : F) - (x₁.out : F)) := by
          change ((inertU11Unipotent σ hstar (x₁.out : F))⁻¹ *
            inertU11Unipotent σ hstar (x₂.out : F)).1.val 0 1 = _
          rw [inertU11Unipotent_inv, inertU11Unipotent_mul, inertU11Unipotent_coe]
          simp [Matrix.of_apply, sub_eq_add_neg, add_comm]
        rw [h01] at hs
        have hmem := (algebraMap_dvd_iff_dvd hπ (2 * k) (x₂.out - x₁.out)).mp hs
        rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.Quotient.mk_out,
          Ideal.Quotient.mk_out] at hmem
        exact congrArg Sum.inl hmem.symm
      · exfalso
        have h01 : ((inertU11CosetRep σ hstar π hπ k (Sum.inl x₁))⁻¹ *
            inertU11CosetRep σ hstar π hπ k (Sum.inr y₂)).1.1.val 0 1 =
            1 + (-algebraMap F E (x₁.out : F)) * (-(algebraMap F E ((π : F) * (y₂.out : F)))) := by
          change ((inertU11Unipotent σ hstar (x₁.out : F))⁻¹ * (inertU11Weyl E *
            inertU11Unipotent σ hstar ((π : F) * (y₂.out : F)))).1.val 0 1 = _
          simp only [inertU11Unipotent_inv, Subgroup.coe_mul, Units.val_mul,
            inertU11Unipotent_coe, inertU11Weyl_coe]
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.mul_apply, Fin.sum_univ_two]
          simp [Matrix.of_apply]
        obtain ⟨q, hq⟩ := hs
        rw [h01] at hq
        have hπm : (⟨algebraMap F E (π : F), hπE_int⟩ : 𝒪[E]) ∈ 𝓂[E] := by
          rw [hϖE.maximalIdeal_eq, Ideal.mem_span_singleton]
          exact ⟨1, Subtype.ext (by simp [hϖF_eq])⟩
        have hπx : (⟨algebraMap F E (x₁.out : F),
            (algebraMap_mem_integerRing_iff _).mpr x₁.out.2⟩ : 𝒪[E]) *
            ⟨algebraMap F E ((π : F) * (y₂.out : F)),
              (algebraMap_mem_integerRing_iff _).mpr ((𝒪[F]).mul_mem hπ_int y₂.out.2)⟩ ∈ 𝓂[E] := by
          have heq : (⟨algebraMap F E ((π : F) * (y₂.out : F)),
              (algebraMap_mem_integerRing_iff _).mpr ((𝒪[F]).mul_mem hπ_int y₂.out.2)⟩ : 𝒪[E]) =
              ⟨algebraMap F E (π : F), hπE_int⟩ *
              ⟨algebraMap F E (y₂.out : F), (algebraMap_mem_integerRing_iff _).mpr y₂.out.2⟩ :=
            Subtype.ext (map_mul _ _ _)
          rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hπm)
        have hpow_m : (⟨(algebraMap F E (π : F)) ^ (2 * k),
            (𝒪[E]).pow_mem hπE_int _⟩ : 𝒪[E]) * q ∈ 𝓂[E] := by
          have hk0 : 2 * k = (2 * k - 1) + 1 := by omega
          have heq : (⟨(algebraMap F E (π : F)) ^ (2 * k),
              (𝒪[E]).pow_mem hπE_int _⟩ : 𝒪[E]) =
              ⟨algebraMap F E (π : F), hπE_int⟩ *
              ⟨(algebraMap F E (π : F)) ^ (2 * k - 1), (𝒪[E]).pow_mem hπE_int _⟩ :=
            Subtype.ext (by change _ = _ * _; rw [← pow_succ', ← hk0])
          rw [heq, mul_assoc]
          exact Ideal.mul_mem_right _ _ hπm
        have h1 : (1 : 𝒪[E]) ∈ 𝓂[E] := by
          have heq : (1 : 𝒪[E]) = ⟨_, (𝒪[E]).mul_mem ((𝒪[E]).pow_mem hπE_int (2 * k)) q.2⟩ -
              ⟨algebraMap F E (x₁.out : F), (algebraMap_mem_integerRing_iff _).mpr x₁.out.2⟩ *
              ⟨algebraMap F E ((π : F) * (y₂.out : F)),
                (algebraMap_mem_integerRing_iff _).mpr ((𝒪[F]).mul_mem hπ_int y₂.out.2)⟩ := by
            apply Subtype.ext; change (1 : E) = _; push_cast at hq ⊢; rw [← hq]; ring
          rw [heq]
          exact sub_mem hpow_m hπx
        exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr h1)
      · exfalso
        have h01 : ((inertU11CosetRep σ hstar π hπ k (Sum.inr y₁))⁻¹ *
            inertU11CosetRep σ hstar π hπ k (Sum.inl x₂)).1.1.val 0 1 =
            -(1 + algebraMap F E (x₂.out : F) * algebraMap F E ((π : F) * (y₁.out : F))) := by
          change ((inertU11Weyl E *
            inertU11Unipotent σ hstar ((π : F) * (y₁.out : F)))⁻¹ *
            inertU11Unipotent σ hstar (x₂.out : F)).1.val 0 1 = _
          have hw_inv : ((inertU11Weyl E)⁻¹).1.val = !![0, (-1 : E); 1, 0] := by
            rw [inertU11_inv_val, inertU11Weyl_coe]
            ext i j; rcases fin2_cases_eq i with rfl | rfl <;>
              rcases fin2_cases_eq j with rfl | rfl <;> simp [star_zero, star_one]
          rw [_root_.mul_inv_rev]
          simp only [inertU11Unipotent_inv, Subgroup.coe_mul, Units.val_mul,
            hw_inv, inertU11Unipotent_coe, map_neg]
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.mul_apply, Fin.sum_univ_two]
          simp [Matrix.of_apply]; ring
        obtain ⟨q, hq⟩ := hs
        rw [h01] at hq
        have h1 : (1 : 𝒪[E]) ∈ 𝓂[E] := by
          have hπm : (⟨algebraMap F E (π : F), hπE_int⟩ : 𝒪[E]) ∈ 𝓂[E] := by
            rw [hϖE.maximalIdeal_eq, Ideal.mem_span_singleton]
            exact ⟨1, Subtype.ext (by simp [hϖF_eq])⟩
          have hπx : (⟨algebraMap F E (x₂.out : F),
            (algebraMap_mem_integerRing_iff _).mpr x₂.out.2⟩ : 𝒪[E]) *
              ⟨algebraMap F E ((π : F) * (y₁.out : F)),
                (algebraMap_mem_integerRing_iff _).mpr ((𝒪[F]).mul_mem hπ_int y₁.out.2)⟩ ∈ 𝓂[E]
                  := by
            have heq : (⟨algebraMap F E ((π : F) * (y₁.out : F)),
                (algebraMap_mem_integerRing_iff _).mpr ((𝒪[F]).mul_mem hπ_int y₁.out.2)⟩ : 𝒪[E]) =
                ⟨algebraMap F E (π : F), hπE_int⟩ *
                ⟨algebraMap F E (y₁.out : F), (algebraMap_mem_integerRing_iff _).mpr y₁.out.2⟩ :=
              Subtype.ext (map_mul _ _ _)
            rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hπm)
          have hpow_m : (⟨(algebraMap F E (π : F)) ^ (2 * k),
              (𝒪[E]).pow_mem hπE_int _⟩ : 𝒪[E]) * q ∈ 𝓂[E] := by
            have hk0 : 2 * k = (2 * k - 1) + 1 := by omega
            have heq : (⟨(algebraMap F E (π : F)) ^ (2 * k),
                (𝒪[E]).pow_mem hπE_int _⟩ : 𝒪[E]) =
                ⟨algebraMap F E (π : F), hπE_int⟩ *
                ⟨(algebraMap F E (π : F)) ^ (2 * k - 1), (𝒪[E]).pow_mem hπE_int _⟩ :=
              Subtype.ext (by change _ = _ * _; rw [← pow_succ', ← hk0])
            rw [heq, mul_assoc]; exact Ideal.mul_mem_right _ _ hπm
          have heq : (1 : 𝒪[E]) = -((⟨(algebraMap F E (π : F)) ^ (2 * k),
              (𝒪[E]).pow_mem hπE_int _⟩ : 𝒪[E]) * q) -
              ⟨algebraMap F E (x₂.out : F), (algebraMap_mem_integerRing_iff _).mpr x₂.out.2⟩ *
              ⟨algebraMap F E ((π : F) * (y₁.out : F)),
                (algebraMap_mem_integerRing_iff _).mpr ((𝒪[F]).mul_mem hπ_int y₁.out.2)⟩ := by
            apply Subtype.ext; change (1 : E) = _; push_cast at hq ⊢; rw [← hq]; ring
          rw [heq]; exact sub_mem (neg_mem hpow_m) hπx
        exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr h1)
      · have h01 : ((inertU11CosetRep σ hstar π hπ k (Sum.inr y₁))⁻¹ *
            inertU11CosetRep σ hstar π hπ k (Sum.inr y₂)).1.1.val 0 1 =
            algebraMap F E (π : F) * algebraMap F E ((y₂.out : F) - (y₁.out : F)) := by
          change ((inertU11Weyl E *
            inertU11Unipotent σ hstar ((π : F) * (y₁.out : F)))⁻¹ * (inertU11Weyl E *
            inertU11Unipotent σ hstar ((π : F) * (y₂.out : F)))).1.val 0 1 = _
          have hcancel : (inertU11Weyl E *
              inertU11Unipotent σ hstar ((π : F) * (y₁.out : F)))⁻¹ * (inertU11Weyl E *
              inertU11Unipotent σ hstar ((π : F) * (y₂.out : F))) =
              inertU11Unipotent σ hstar ((π : F) * (y₂.out : F) - (π : F) * (y₁.out : F)) := by
            calc _ = (inertU11Unipotent σ hstar ((π : F) * (y₁.out : F)))⁻¹ *
                  ((inertU11Weyl E)⁻¹ * inertU11Weyl E) *
                  inertU11Unipotent σ hstar ((π : F) * (y₂.out : F)) := by group
              _ = _ := by
                rw [inv_mul_cancel, mul_one, inertU11Unipotent_inv, inertU11Unipotent_mul,
                  add_comm, sub_eq_add_neg]
          rw [hcancel, inertU11Unipotent_coe, ← mul_sub, map_mul]
          simp [Matrix.of_apply]
        obtain ⟨q, hq⟩ := hs
        rw [h01] at hq
        have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
        have hk0 : 2 * k = (2 * k - 1) + 1 := by omega
        have hdiv : algebraMap F E ((y₂.out : F) - (y₁.out : F)) =
            (algebraMap F E (π : F)) ^ (2 * k - 1) * (q : E) := by
          apply mul_left_cancel₀ hπ_ne
          rw [← mul_assoc, ← pow_succ', ← hk0, hq]
        have hmem := (algebraMap_dvd_iff_dvd hπ (2 * k - 1) (y₂.out - y₁.out)).mp ⟨q, hdiv⟩
        rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.Quotient.mk_out,
          Ideal.Quotient.mk_out] at hmem
        exact congrArg Sum.inr hmem.symm
    · intro q
      refine Quotient.inductionOn' q fun m ↦ ?_
      have hm := (mem_inertU11Compact_iff_entries hstar_mem).mp m.2
      have hrel := inertU11_entry_relations m.1
      set a : E := m.1.1.val 0 0
      set b : E := m.1.1.val 0 1
      set c : E := m.1.1.val 1 0
      set d : E := m.1.1.val 1 1
      let b_int : 𝒪[E] := ⟨b, hm 0 1⟩
      let d_int : 𝒪[E] := ⟨d, hm 1 1⟩
      by_cases hd : IsUnit d_int
      · obtain ⟨u, hu⟩ := hd
        let xE : 𝒪[E] := b_int * (u⁻¹ : 𝒪[E]ˣ)
        have hx_star : star (xE : E) = (xE : E) := by
          have hdu : d * ((u⁻¹ : 𝒪[E]ˣ) : E) = 1 := by
            have := congrArg Subtype.val u.mul_inv
            simpa [hu] using this
          have hdu_star : star d * star (((u⁻¹ : 𝒪[E]ˣ) : E)) = 1 := by
            rw [← star_mul, mul_comm _ d, hdu, star_one]
          have hdb : star d * b = star b * d := hrel.2.2.1
          calc star (xE : E) = star b * star (((u⁻¹ : 𝒪[E]ˣ) : E)) := by
                change star (b * ((u⁻¹ : 𝒪[E]ˣ) : E)) = _
                rw [star_mul, mul_comm]
            _ = (star b * d) * ((u⁻¹ : 𝒪[E]ˣ) : E) * star (((u⁻¹ : 𝒪[E]ˣ) : E)) := by
                rw [mul_assoc _ d, hdu, mul_one]
            _ = (star d * b) * ((u⁻¹ : 𝒪[E]ˣ) : E) * star (((u⁻¹ : 𝒪[E]ˣ) : E)) := by rw [hdb]
            _ = (b * ((u⁻¹ : 𝒪[E]ˣ) : E)) * (star d * star (((u⁻¹ : 𝒪[E]ˣ) : E))) := by ring
            _ = (xE : E) := by rw [hdu_star, mul_one]; rfl
        obtain ⟨xF, hxF⟩ := exists_eq_algebraMap_of_gal_eq σ hσ (by rwa [← hstar])
        have hx_int : xF ∈ 𝒪[F] := (algebraMap_mem_integerRing_iff xF).mp (hxF ▸ xE.2)
        refine ⟨Sum.inl (Ideal.Quotient.mk (𝓂[F] ^ (2 * k)) ⟨xF, hx_int⟩), ?_⟩
        rw [QuotientGroup.eq, inertU11_stabilizer_mem_iff σ hstar hπ k]
        have h01 : ((inertU11CosetRep σ hstar π hπ k
            (Sum.inl (Ideal.Quotient.mk (𝓂[F] ^ (2 * k)) ⟨xF, hx_int⟩)))⁻¹ * m).1.1.val 0 1 =
            b - algebraMap F E ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k)) ⟨xF, hx_int⟩).out : F) *
              d := by
          change ((inertU11Unipotent σ hstar _)⁻¹ * m.1).1.val 0 1 = _
          rw [inertU11Unipotent_inv, Subgroup.coe_mul, Units.val_mul, inertU11Unipotent_coe,
            Matrix.mul_apply, Fin.sum_univ_two]
          simp [Matrix.of_apply, b, d]; ring
        have hsub : xF - ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k)) ⟨xF, hx_int⟩).out : F) =
            ((⟨xF, hx_int⟩ - (Ideal.Quotient.mk (𝓂[F] ^ (2 * k)) ⟨xF, hx_int⟩).out : 𝒪[F]) : F) :=
          rfl
        have hmem_pow : (⟨xF, hx_int⟩ -
            (Ideal.Quotient.mk (𝓂[F] ^ (2 * k)) ⟨xF, hx_int⟩).out : 𝒪[F]) ∈ 𝓂[F] ^ (2 * k) := by
          rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.Quotient.mk_out]
        obtain ⟨q, hq⟩ := (algebraMap_dvd_iff_dvd (E := E) hπ (2 * k) _).mpr hmem_pow
        have hbd : b - (xE : E) * d = 0 := by
          change b - (b * ((u⁻¹ : 𝒪[E]ˣ) : E)) * d = 0
          have hdu : ((u⁻¹ : 𝒪[E]ˣ) : E) * d = 1 := by
            have := congrArg Subtype.val u.inv_mul
            simpa [hu] using this
          rw [mul_assoc, hdu, mul_one, sub_self]
        refine ⟨q * ⟨d, hm 1 1⟩, ?_⟩
        rw [h01, show b - algebraMap F E ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k))
            ⟨xF, hx_int⟩).out : F) * d =
            (b - (xE : E) * d) + (algebraMap F E xF - algebraMap F E
              ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k)) ⟨xF, hx_int⟩).out : F)) * d by
            rw [hxF]; ring, hbd, zero_add, ← map_sub, hsub, hq]
        push_cast; ring
      · have hd_max : d_int ∈ 𝓂[E] := (IsLocalRing.mem_maximalIdeal d_int).mpr hd
        have hb_unit : IsUnit b_int := by
          by_contra hb
          have hb_max : b_int ∈ 𝓂[E] := (IsLocalRing.mem_maximalIdeal b_int).mpr hb
          let starRingHom : 𝒪[E] →+* 𝒪[E] :=
            { toFun := fun z ↦ ⟨star z.1, hstar_mem z.1 z.2⟩
              map_one' := Subtype.ext (star_one _)
              map_mul' := fun x y ↦ Subtype.ext (by
                change star (x.1 * y.1) = star x.1 * star y.1; rw [star_mul, mul_comm])
              map_zero' := Subtype.ext (star_zero _)
              map_add' := fun x y ↦ Subtype.ext (star_add _ _) }
          have hd_star_max : (⟨star d, hstar_mem d d_int.2⟩ : 𝒪[E]) ∈ 𝓂[E] := by
            rw [IsLocalRing.mem_maximalIdeal]
            rintro ⟨v, hv⟩
            exact hd ⟨v.map starRingHom.toMonoidHom, Subtype.ext (by
              simpa [starRingHom, star_star] using congrArg (fun t ↦ star t.1) hv)⟩
          have hb_star_max : (⟨star b, hstar_mem b b_int.2⟩ : 𝒪[E]) ∈ 𝓂[E] := by
            rw [IsLocalRing.mem_maximalIdeal]
            rintro ⟨v, hv⟩
            exact hb ⟨v.map starRingHom.toMonoidHom, Subtype.ext (by
              simpa [starRingHom, star_star] using congrArg (fun t ↦ star t.1) hv)⟩
          have h1 : (1 : 𝒪[E]) ∈ 𝓂[E] := by
            have heq : (1 : 𝒪[E]) = ⟨star d, hstar_mem _ d_int.2⟩ * ⟨a, hm 0 0⟩ -
                ⟨star b, hstar_mem _ b_int.2⟩ * ⟨c, hm 1 0⟩ :=
              Subtype.ext hrel.2.1.symm
            rw [heq]
            exact sub_mem (Ideal.mul_mem_right _ _ hd_star_max)
              (Ideal.mul_mem_right _ _ hb_star_max)
          exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr h1)
        obtain ⟨ub, hub⟩ := hb_unit
        let zE : 𝒪[E] := -(d_int * (ub⁻¹ : 𝒪[E]ˣ))
        have hz_star : star (zE : E) = (zE : E) := by
          have hbu : b * ((ub⁻¹ : 𝒪[E]ˣ) : E) = 1 := by
            have := congrArg Subtype.val ub.mul_inv
            simpa [hub] using this
          have hbu_star : star b * star (((ub⁻¹ : 𝒪[E]ˣ) : E)) = 1 := by
            rw [← star_mul, mul_comm _ b, hbu, star_one]
          have hdb : star d * b = star b * d := hrel.2.2.1
          calc star (zE : E) = -(star d * star (((ub⁻¹ : 𝒪[E]ˣ) : E))) := by
                change star (-(d * ((ub⁻¹ : 𝒪[E]ˣ) : E))) = _
                rw [star_neg, star_mul, mul_comm]
            _ = -((star d * b) * ((ub⁻¹ : 𝒪[E]ˣ) : E) * star (((ub⁻¹ : 𝒪[E]ˣ) : E))) := by
                rw [mul_assoc _ b, hbu, mul_one]
            _ = -((star b * d) * ((ub⁻¹ : 𝒪[E]ˣ) : E) * star (((ub⁻¹ : 𝒪[E]ˣ) : E))) := by rw [hdb]
            _ = -(d * ((ub⁻¹ : 𝒪[E]ˣ) : E)) * (star b * star (((ub⁻¹ : 𝒪[E]ˣ) : E))) := by ring
            _ = (zE : E) := by rw [hbu_star, mul_one]; rfl
        obtain ⟨zF, hzF⟩ := exists_eq_algebraMap_of_gal_eq σ hσ (by rwa [← hstar])
        have hz_int : zF ∈ 𝒪[F] := (algebraMap_mem_integerRing_iff zF).mp (hzF ▸ zE.2)
        have hd_div : algebraMap 𝒪[F] 𝒪[E] ϖF ∣ d_int := by
          rw [← Ideal.mem_span_singleton, ← hϖE.maximalIdeal_eq]; exact hd_max
        have hz_div : algebraMap 𝒪[F] 𝒪[E] ϖF ∣ zE := dvd_neg.mpr (dvd_mul_of_dvd_left hd_div _)
        obtain ⟨q_div, hq_div⟩ := hz_div
        have hq_eq : (q_div : E) = algebraMap F E (zF * (π : F)⁻¹) := by
          have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
          have hqE := congrArg Subtype.val hq_div
          have hϖ_eq' : ((algebraMap 𝒪[F] 𝒪[E] ϖF : 𝒪[E]) : E) = algebraMap F E (π : F) := by
            rw [← hϖF_eq]; rfl
          rw [Subring.coe_mul, hϖ_eq'] at hqE
          rw [map_mul, map_inv₀]
          apply mul_left_cancel₀ hπ_ne
          rw [← hqE, mul_comm (algebraMap F E zF), ← mul_assoc, mul_inv_cancel₀ hπ_ne,
            one_mul, hzF]
        have hy_int : zF * (π : F)⁻¹ ∈ 𝒪[F] :=
          (algebraMap_mem_integerRing_iff _).mp (hq_eq ▸ q_div.2)
        let yF : 𝒪[F] := ⟨zF * (π : F)⁻¹, hy_int⟩
        have hy_eq : (π : F) * (yF : F) = zF := by
          change (π : F) * (zF * (π : F)⁻¹) = zF
          rw [mul_comm zF, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero π), one_mul]
        refine ⟨Sum.inr (Ideal.Quotient.mk (𝓂[F] ^ (2 * k - 1)) yF), ?_⟩
        rw [QuotientGroup.eq, inertU11_stabilizer_mem_iff σ hstar hπ k]
        have h01 : ((inertU11CosetRep σ hstar π hπ k
            (Sum.inr (Ideal.Quotient.mk (𝓂[F] ^ (2 * k - 1)) yF)))⁻¹ * m).1.1.val 0 1 =
            -d - algebraMap F E ((π : F) *
              ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k - 1)) yF).out : F)) * b := by
          change ((inertU11Weyl E * inertU11Unipotent σ hstar _)⁻¹ * m.1).1.val 0 1 = _
          have hw_inv : ((inertU11Weyl E)⁻¹).1.val = !![0, (-1 : E); 1, 0] := by
            rw [inertU11_inv_val, inertU11Weyl_coe]
            ext i j; rcases fin2_cases_eq i with rfl | rfl <;>
              rcases fin2_cases_eq j with rfl | rfl <;> simp [star_zero, star_one]
          rw [_root_.mul_inv_rev]
          simp only [inertU11Unipotent_inv, Subgroup.coe_mul, Units.val_mul,
            hw_inv, inertU11Unipotent_coe, map_neg]
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.mul_apply, Fin.sum_univ_two]
          simp [Matrix.of_apply, b, d]; ring
        have hdb_zero : -d - algebraMap F E zF * b = 0 := by
          have hbu : ((ub⁻¹ : 𝒪[E]ˣ) : E) * b = 1 := by
            have := congrArg Subtype.val ub.inv_mul
            simpa [hub] using this
          rw [hzF]; change -d - (-(d * ((ub⁻¹ : 𝒪[E]ˣ) : E))) * b = 0
          rw [neg_mul, sub_neg_eq_add, mul_assoc, hbu, mul_one, neg_add_cancel]
        have hmem_pow : yF - (Ideal.Quotient.mk (𝓂[F] ^ (2 * k - 1)) yF).out ∈
            𝓂[F] ^ (2 * k - 1) := by
          rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.Quotient.mk_out]
        obtain ⟨q, hq⟩ := (algebraMap_dvd_iff_dvd (E := E) hπ (2 * k - 1) _).mpr hmem_pow
        refine ⟨q * ⟨b, hm 0 1⟩, ?_⟩
        have hk0 : 2 * k = (2 * k - 1) + 1 := by omega
        rw [h01, show -d - algebraMap F E ((π : F) *
              ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k - 1)) yF).out : F)) * b =
            (-d - algebraMap F E zF * b) + algebraMap F E (π : F) *
              (algebraMap F E ((yF : F) -
                ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k - 1)) yF).out : F))) * b by
            rw [← hy_eq, map_mul, map_sub, map_mul]; ring,
          hdb_zero, zero_add]
        have hq' : algebraMap F E ((yF : F) -
            ((Ideal.Quotient.mk (𝓂[F] ^ (2 * k - 1)) yF).out : F)) =
            (algebraMap F E (π : F)) ^ (2 * k - 1) * (q : E) := hq
        rw [hq']
        push_cast
        rw [← mul_assoc (algebraMap F E (π : F)), ← pow_succ', ← hk0]
        ring

@[simp, grind =] theorem inertU11DecompQuotientEquiv_apply (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    {k : ℕ} (hk : 1 ≤ k)
    (s : (𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) ⊕ (𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1))) :
    inertU11DecompQuotientEquiv σ hσ hstar hπ hk s =
      QuotientGroup.mk (inertU11CosetRep σ hstar π hπ k s) := by rfl

/-- **Exact inert $U(1, 1)$ double-coset degree**:
`[K₂ g_k K₂ : K₂] = (q_F + 1) * q_F ^ (2 * k - 1)` for `k ≥ 1`, and `1` for `k = 0`. -/
theorem inertU11_doubleCoset_degree (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) :
    (HeckeCoset.mk (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)
      (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)
      ⟨inertU11CartanDiag σ hstar π (k : ℤ), Submonoid.mem_top _⟩).degree =
      if k = 0 then 1 else (Nat.card 𝓀[F] + 1) * Nat.card 𝓀[F] ^ (2 * k - 1) := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, CharP.cast_eq_zero]
    have h1 : (⟨inertU11CartanDiag σ hstar π (0 : ℤ), Submonoid.mem_top _⟩ :
        (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val))) =
        ⟨1, Submonoid.mem_top 1⟩ := by
      apply Subtype.ext; apply Subtype.ext; apply Units.ext
      rw [inertU11CartanDiag_coe]; ext i j
      rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;> simp
    rw [h1, ← HeckeCoset.one_def, HeckeCoset.degree_one]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    simp only [hk, ↓reduceIte]
    rw [HeckeCoset.degree_mk]
    change Nat.card (DoubleCoset.DecompQuotient _ _ _) = _
    have hk0 : 2 * k = (2 * k - 1) + 1 := by omega
    have hpow : Nat.card 𝓀[F] ^ (2 * k) =
        Nat.card 𝓀[F] ^ (2 * k - 1) * Nat.card 𝓀[F] := by
      conv_lhs => rw [hk0, pow_succ]
    rw [← Nat.card_congr (inertU11DecompQuotientEquiv σ hσ hstar hπ hk1), Nat.card_sum,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (2 * k),
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (2 * k - 1), hpow]
    ring

end CosetClassification

end InertU11CosetsAndMacdonald

end UnitaryDoubling
