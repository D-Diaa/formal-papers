/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.IntegralNeronModels
public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi
public import PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction.RaynaudSemistableCriterion
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.Geometry.Hodge.Polarization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.GroupScheme.IdentityComponent.UniversalProperty
import TauCeti.Geometry.Hodge.Dimension

/-!
# Semistable Abelian Models, Principal Theta Sections, and de Rham Hodge-Filtration Duality

Four foundational pillars for principally polarized abelian varieties over local and complex
fields (plus ground witnesses and sharpness checks), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Symplectic Monodromy Quotients & Grothendieck Semistable Reduction**
   (`semistable_reduction_ppav`, `semistable_reduction_ppav_dim_one`,
   `semistable_reduction_ppav_isotropic_sharpness_dim_two`).
2. **Scheme-Theoretic Semi-Abelian Group Schemes & Néron Models** (`isSemiAbelianScheme_of_iso`,
   `specialFiberAbelianVariety`, `hasSemistableReduction_of_proper_geometricallyIntegral_neron`).
3. **Canonical 1-Dimensionality of Principal Theta Sections**
   (`principalPolarization_unique_theta_section`, `principalThetaSpace_eq_span_riemannTheta`,
   `linearIndependent_levelTwoTheta`).
4. **Abelian de Rham Hodge-Filtration Duality** (`abelianDeRham_hodgeFiltration_duality`,
   `weightOnePolarizedHodgeFiltrationDualityEquiv`,
   `splitTangentSymplectic_hodgeFiltration_duality`).

## References
* A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, LNM **288**, 1972.
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergeb. Math. **21**, Springer, 1990, §7.4.
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press, 1970, Ch. I (§§1–3), Ch. III (§16).
* Ch. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, Ch. 3 (§3.2).
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open MeasureTheory Set Filter Module
open PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction
open NumberTheory.GaloisRepresentations.TameMonodromyPair
open scoped BigOperators Matrix ComplexOrder
universe u
namespace PaperLib.AlgebraicGeometry.AbelianVariety
private lemma exists_dual_extension {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : Submodule K V) (φ : Module.Dual K F) : ∃ ψ : Module.Dual K V, ∀ x : F, ψ x.1 = φ x :=
  let ⟨G, hG⟩ := Submodule.exists_isCompl F
  ⟨φ ∘ₗ F.projectionOnto G hG, fun x ↦ by simp [Submodule.projectionOnto_apply_of_mem_left hG x.2]⟩
private lemma exists_dual_apply_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ α : Module.Dual K V, α v ≠ 0 := by
  let e : K ≃ₗ[K] Submodule.span K {v} := LinearEquiv.toSpanNonzeroSingleton K V v hv
  obtain ⟨α, hα⟩ := exists_dual_extension (Submodule.span K {v}) e.symm.toLinearMap
  refine ⟨α, ?_⟩
  rw [hα ⟨v, Submodule.mem_span_singleton_self v⟩,
    ← show e 1 = ⟨v, Submodule.mem_span_singleton_self v⟩ from Subtype.ext (one_smul K v),
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]; exact one_ne_zero
private lemma skew_of_alt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} (hB_alt : ∀ v : V, B v v = 0) (u v : V) : B u v = -B v u :=
  eq_neg_of_add_eq_zero_left <| by simpa [hB_alt u, hB_alt v] using hB_alt (u + v)

/-! ### 1. Symplectic monodromy quotients and Grothendieck semistable reduction for PPAVs -/
section SymplecticMonodromyQuotient
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
/-- The **abelian monodromy subquotient** `ker(N) / (im(N) ∩ ker(N))` attached to a monodromy
operator `N : Module.End K V` (collapsing to `ker(N) / im(N)` when `N^2 = 0`). -/
abbrev monodromyAbelianQuotient (N : Module.End K V) : Type _ :=
  LinearMap.ker N ⧸ (LinearMap.range N).comap (LinearMap.ker N).subtype
/-- Canonical bilinear form induced on `monodromyAbelianQuotient N` by a bilinear form `B` on `V`
for which `N` is anti-self-adjoint (`B(Nu, v) + B(u, Nv) = 0`). -/
def monodromyQuotientForm (B : V →ₗ[K] V →ₗ[K] K) (N : Module.End K V)
    (hanti : ∀ u v : V, B (N u) v + B u (N v) = 0) :
    monodromyAbelianQuotient N →ₗ[K] monodromyAbelianQuotient N →ₗ[K] K :=
  Submodule.liftQ ((LinearMap.range N).comap (LinearMap.ker N).subtype)
    { toFun := fun x : LinearMap.ker N ↦
        Submodule.liftQ ((LinearMap.range N).comap (LinearMap.ker N).subtype)
          (B x.1 ∘ₗ (LinearMap.ker N).subtype) (fun w ⟨u, hu⟩ ↦ by
            change B x.1 w.1 = 0; rw [show w.1 = N u from hu.symm]
            have h1 := hanti x.1 u
            rwa [LinearMap.mem_ker.mp x.2, map_zero, LinearMap.zero_apply, zero_add] at h1)
      map_add' := fun _ _ ↦ by apply Submodule.linearMap_qext; ext y; simp
      map_smul' := fun _ _ ↦ by
        apply Submodule.linearMap_qext; ext y; simp [Submodule.liftQ_apply, LinearMap.comp_apply] }
    (fun x ⟨u, hu⟩ ↦ by
      apply Submodule.linearMap_qext; ext y; change B x.1 y.1 = 0; rw [show x.1 = N u from hu.symm]
      have h1 := hanti u y.1; rwa [LinearMap.mem_ker.mp y.2, map_zero, add_zero] at h1)
/-- Evaluation formula for `monodromyQuotientForm` on quotient classes in `ker(N) / im(N)`. -/
@[simp] theorem monodromyQuotientForm_mk (B : V →ₗ[K] V →ₗ[K] K) (N : Module.End K V)
    (hanti : ∀ u v : V, B (N u) v + B u (N v) = 0) (x y : LinearMap.ker N) :
    monodromyQuotientForm B N hanti
        (Submodule.Quotient.mk (p := (LinearMap.range N).comap (LinearMap.ker N).subtype) x)
        (Submodule.Quotient.mk (p := (LinearMap.range N).comap (LinearMap.ker N).subtype) y) =
      B x.1 y.1 := by rfl
/-- When `B` is alternating, `monodromyQuotientForm B N hanti` is alternating. -/
theorem isAlt_monodromyQuotientForm {B : V →ₗ[K] V →ₗ[K] K} (hB_alt : ∀ v : V, B v v = 0)
    (N : Module.End K V) (hanti : ∀ u v : V, B (N u) v + B u (N v) = 0)
    (q : monodromyAbelianQuotient N) : monodromyQuotientForm B N hanti q q = 0 :=
  Submodule.Quotient.induction_on _ q fun x ↦ hB_alt x.1
/-- **Nondegeneracy of the induced Weil pairing on `ker(N) / (im(N) ∩ ker(N))`**: for
finite-dimensional `V`, nondegenerate alternating `B`, and `B`-anti-self-adjoint `N` (without
requiring `N^2 = 0`), `monodromyQuotientForm B N hanti` is nondegenerate on both sides. -/
theorem nondegenerate_monodromyQuotientForm [FiniteDimensional K V]
    {B : V →ₗ[K] V →ₗ[K] K} (hB_alt : ∀ v : V, B v v = 0)
    (hB_nd : ∀ w : V, (∀ u : V, B u w = 0) → w = 0)
    {N : Module.End K V} (hanti : ∀ u v : V, B (N u) v + B u (N v) = 0) :
    (∀ q₁ : monodromyAbelianQuotient N,
      (∀ q₂ : monodromyAbelianQuotient N, monodromyQuotientForm B N hanti q₁ q₂ = 0) → q₁ = 0) ∧
    (∀ q₂ : monodromyAbelianQuotient N,
      (∀ q₁ : monodromyAbelianQuotient N, monodromyQuotientForm B N hanti q₁ q₂ = 0) → q₂ = 0) := by
  have hleft_inj : Function.Injective B := (LinearMap.ker_eq_bot).mp <|
    (Submodule.eq_bot_iff _).mpr fun w hw ↦ hB_nd w fun u ↦ by
      rw [skew_of_alt hB_alt u w, LinearMap.mem_ker.mp hw, LinearMap.zero_apply, neg_zero]
  have hB_bij : Function.Bijective B := ⟨hleft_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := V)).symm).mp hleft_inj⟩
  have hmem_range (x : LinearMap.ker N) (hx : ∀ y : LinearMap.ker N, B x.1 y.1 = 0) :
      x ∈ (LinearMap.range N).comap (LinearMap.ker N).subtype := by
    let T : V →ₗ[K] Module.Dual K (LinearMap.ker N) :=
      { toFun := fun v ↦ B v ∘ₗ (LinearMap.ker N).subtype
        map_add' := fun _ _ ↦ by ext y; simp
        map_smul' := fun _ _ ↦ by ext y; simp }
    have hrange_le : LinearMap.range N ≤ LinearMap.ker T := by
      rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; ext y
      have h1 := hanti u y.1; rwa [LinearMap.mem_ker.mp y.2, map_zero, add_zero] at h1
    have hT_surj : Function.Surjective T := fun φ ↦
      let ⟨ψ, hψ⟩ := exists_dual_extension (LinearMap.ker N) φ; let ⟨v, hv⟩ := hB_bij.2 ψ
      ⟨v, LinearMap.ext fun y ↦ by change B v y.1 = φ y; rw [hv]; exact hψ y⟩
    have hdim_kerT : Module.finrank K (LinearMap.ker T) = Module.finrank K (LinearMap.range N) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker T
      rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top,
        Subspace.dual_finrank_eq (K := K) (V := LinearMap.ker N)] at h1
      have := LinearMap.finrank_range_add_finrank_ker N; omega
    exact (Submodule.eq_of_le_of_finrank_eq hrange_le hdim_kerT.symm).symm ▸
      LinearMap.mem_ker.mpr (LinearMap.ext hx)
  exact ⟨Quotient.ind fun x hq₁ ↦ (Submodule.Quotient.mk_eq_zero _).mpr <|
      hmem_range x fun y ↦ hq₁ (Submodule.Quotient.mk y),
    Quotient.ind fun y hq₂ ↦ (Submodule.Quotient.mk_eq_zero _).mpr <| hmem_range y fun x ↦ by
      have h : B x.1 y.1 = 0 := hq₂ (Submodule.Quotient.mk x)
      rw [skew_of_alt hB_alt x.1 y.1] at h; exact neg_eq_zero.mp h⟩
/-- **Toric–abelian rank conservation law**: for a two-step monodromy operator `N` (`N^2 = 0`) on
a finite-dimensional `K`-vector space `V`, `2 * dim im(N) + dim (ker(N) / im(N)) = dim V`. -/
theorem finrank_monodromyAbelianQuotient [FiniteDimensional K V] {N : Module.End K V}
    (hN2 : N * N = 0) :
    2 * Module.finrank K (LinearMap.range N) +
      Module.finrank K (monodromyAbelianQuotient N) = Module.finrank K V :=
  (twoStepMonodromy_hardLefschetz hN2).2.symm
end SymplecticMonodromyQuotient
section GrothendieckSemistablePPAV
private lemma exists_pos_nat_mem_open_subgroup {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    {I I' : Subgroup G} [(I'.subgroupOf I).FiniteIndex] (s : Multiplicative ℤ_[ℓ] →* I) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, (s (Multiplicative.ofAdd ((m * M : ℕ) : ℤ_[ℓ]))).1 ∈ I' := by
  have _ : Finite (I ⧸ I'.subgroupOf I) := Subgroup.finite_quotient_of_finiteIndex
  let g : I := s (Multiplicative.ofAdd (1 : ℤ_[ℓ]))
  obtain ⟨a, b, hab, hq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (QuotientGroup.mk (g ^ n) : I ⧸ I'.subgroupOf I))
  have hmem (u v : ℕ) (huv : u < v)
      (heq : (QuotientGroup.mk (g ^ u) : I ⧸ I'.subgroupOf I) = QuotientGroup.mk (g ^ v)) :
      1 ≤ v - u ∧ g ^ (v - u) ∈ I'.subgroupOf I := ⟨by omega, by
    simpa [show (g ^ u)⁻¹ * g ^ v = g ^ (v - u) by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' huv.le]] using
      QuotientGroup.eq.mp heq⟩
  obtain ⟨M, hM, hgM⟩ : ∃ M : ℕ, 1 ≤ M ∧ g ^ M ∈ I'.subgroupOf I :=
    (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨b - a, hmem a b h hq⟩) (fun h ↦ ⟨a - b, hmem b a h hq.symm⟩)
  refine ⟨M, hM, fun m ↦ ?_⟩
  have hval : ((g ^ M) ^ m).1 = (s (Multiplicative.ofAdd ((m * M : ℕ) : ℤ_[ℓ]))).1 := by
    rw [← pow_mul, mul_comm M m]; change (s (Multiplicative.ofAdd (1 : ℤ_[ℓ])) ^ (m * M)).1 = _
    rw [← map_pow]; congr 2; change Multiplicative.ofAdd ((m * M : ℕ) • (1 : ℤ_[ℓ])) = _; simp
  rw [← hval]; exact (I'.subgroupOf I).pow_mem hgM m
/-- If an integral `ℓ`-adic representation preserves `B` on `I` and equals `exp(t_ℓ(σ) • N)` on a
finite-index subgroup `I' ≤ I`, then `N` is `B`-anti-self-adjoint. -/
theorem monodromy_antiSelfAdjoint_of_open_invariant {ℓ n : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n)
    {G : Type*} [Group G] (I I' : Subgroup G) (hI' : I' ≤ I) [(I'.subgroupOf I).FiniteIndex]
    (t_ℓ : I →* Multiplicative ℤ_[ℓ]) (s : Multiplicative ℤ_[ℓ] →* I) (hs : ∀ x, t_ℓ (s x) = x)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (N : Matrix (Fin n) (Fin n) ℚ_[ℓ])
    (hN : N ^ n = 0)
    (hexp : ∀ (σ : G) (hσ : σ ∈ I'), padicIntMatToPadic (ρ σ).val = nilpotentMatrixExp n
      (((Multiplicative.toAdd (t_ℓ ⟨σ, hI' hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N))
    (B : (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (hB_inv : ∀ σ ∈ I, ∀ u v : Fin n → ℚ_[ℓ],
      B ((padicIntMatToPadic (ρ σ).val).mulVec u) ((padicIntMatToPadic (ρ σ).val).mulVec v) =
        B u v) :
    ∀ u v : Fin n → ℚ_[ℓ], B (N.mulVec u) v + B u (N.mulVec v) = 0 := by
  obtain ⟨M, hM, hMmem⟩ := exists_pos_nat_mem_open_subgroup (I := I) (I' := I') s
  let N' : Matrix (Fin n) (Fin n) ℚ_[ℓ] := (M : ℚ_[ℓ]) • N
  have hanti' := monodromy_symplectic_antiSelfAdjoint (N := N') hn
    (by rw [smul_pow, hN, smul_zero]) B fun m u v ↦ by
      let σ := s (Multiplicative.ofAdd ((m * M : ℕ) : ℤ_[ℓ])); have h1 := hexp σ.1 (hMmem m)
      rw [show t_ℓ ⟨σ.1, hI' (hMmem m)⟩ = Multiplicative.ofAdd ((m * M : ℕ) : ℤ_[ℓ]) by
            rw [show (⟨σ.1, hI' (hMmem m)⟩ : I) = σ from Subtype.ext rfl, hs],
          show Multiplicative.toAdd (Multiplicative.ofAdd ((m * M : ℕ) : ℤ_[ℓ])) =
            ((m * M : ℕ) : ℤ_[ℓ]) from rfl,
          show (((m * M : ℕ) : ℤ_[ℓ]) : ℚ_[ℓ]) • N = (m : ℚ_[ℓ]) • N' by
            simp [N', smul_smul, Nat.cast_mul]] at h1
      rw [← h1]; exact hB_inv σ.1 (hI' (hMmem m)) u v
  intro u v; have h2 := hanti' u v
  simp only [N', Matrix.smul_mulVec, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_add] at h2
  exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (by omega))
/-- **Symplectic `ℓ`-adic Monodromy and Semistable Reduction Criterion for PPAVs (cf. SGA 7 I,
Exposé IX, Thm. 3.6 & Prop. 4.7)**: under `hpro`, `hcont`, and `I`-invariance of alternating
nondegenerate `B`, `I_r := I ∩ torsionKernel ρ r` is normal of finite index in `I`, there exists
`B`-anti-self-adjoint nilpotent `N` (`N^(2g) = 0`, `Φ N = q N Φ`, `ker(N) = im(N)^⊥`) coupled
unconditionally to `ρ` on `I_r` via `ρ_ℚ(σ) = exp(t_ℓ(σ) • N)`, and under isotropic `im(N)`
(`im(N) ⊆ im(N)^⊥`, automatic for `g = 1`, sharp for `g ≥ 2`), `N^2 = 0`,
`HasSemistableInertia I_r ρ`, and `B` induces a nondegenerate form on `ker(N) / im(N)`. -/
theorem semistable_reduction_ppav {g ℓ r q : ℕ} (hg : 1 ≤ g) [Fact ℓ.Prime] (h3 : 3 ≤ ℓ ^ r)
    (hq : 2 ≤ q) {G : Type*} [Group G] (I : Subgroup G) [I.Normal] (frob : G)
    (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (ht_frob : ∀ σ : I,
      Multiplicative.toAdd (t_ℓ ⟨frob * σ.1 * frob⁻¹, ‹I.Normal›.conj_mem σ.1 σ.2 frob⟩) =
        (q : ℤ_[ℓ]) * Multiplicative.toAdd (t_ℓ σ))
    (s : Multiplicative ℤ_[ℓ] →* I) (hs : ∀ x, t_ℓ (s x) = x)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ])
    (hpro : ∀ σ : I, t_ℓ σ = 1 →
      ∀ k : ℕ, ∃ d : ℕ, Nat.Coprime d ℓ ∧ ρ σ.1 ^ d ∈ congruenceSubgroup ℓ (2 * g) k)
    (hcont : Continuous fun x : ℤ_[ℓ] ↦ (ρ (s (Multiplicative.ofAdd x)).1).val)
    (B : (Fin (2 * g) → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (Fin (2 * g) → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (hB_alt : ∀ v, B v v = 0) (hB_nd : ∀ w, (∀ u, B u w = 0) → w = 0)
    (hB_inv : ∀ σ ∈ I, ∀ u v,
      B ((padicIntMatToPadic (ρ σ).val).mulVec u) ((padicIntMatToPadic (ρ σ).val).mulVec v) =
        B u v) :
    ((I ⊓ torsionKernel ρ r).subgroupOf I).Normal ∧
      ((I ⊓ torsionKernel ρ r).subgroupOf I).FiniteIndex ∧
      ∃ N : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ], N ^ (2 * g) = 0 ∧
        padicIntMatToPadic (ρ frob).val * N = (q : ℚ_[ℓ]) • (N * padicIntMatToPadic (ρ frob).val) ∧
        (∀ u v, B (N.mulVec u) v + B u (N.mulVec v) = 0) ∧
        (∀ v, N.mulVec v = 0 ↔ ∀ u, B (N.mulVec u) v = 0) ∧
        (∀ σ ∈ I ⊓ torsionKernel ρ r, (padicIntMatToPadic (ρ σ).val - 1) ^ (2 * g) = 0) ∧
        (∀ (σ : G) (hσ : σ ∈ I ⊓ torsionKernel ρ r), padicIntMatToPadic (ρ σ).val =
          nilpotentMatrixExp (2 * g)
            (((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N)) ∧
        ((∀ u v, B (N.mulVec u) (N.mulVec v) = 0) → N ^ 2 = 0 ∧
          HasSemistableInertia (I ⊓ torsionKernel ρ r) ρ ∧
          (∀ (σ : G) (hσ : σ ∈ I ⊓ torsionKernel ρ r), padicIntMatToPadic (ρ σ).val =
            1 + ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) ∧
          (∃ hanti : ∀ u v, B (N.mulVec u) v + B u (N.mulVec v) = 0,
            (∀ q₁, (∀ q₂, monodromyQuotientForm B (Matrix.toLin' N) hanti q₁ q₂ = 0) → q₁ = 0) ∧
            2 * Module.finrank ℚ_[ℓ] (LinearMap.range (Matrix.toLin' N)) +
              Module.finrank ℚ_[ℓ] (monodromyAbelianQuotient (Matrix.toLin' N)) = 2 * g)) := by
  obtain ⟨I', hI', hI'N, hI'F, N, hNpow, hexp, hfrobN, _, hGcomm, _⟩ :=
    grothendieck_ell_adic_monodromy hq I frob t_ℓ ht_frob s hs ρ hpro hcont
  let _ := hI'N; let _ := hI'F
  have hI_comm : ∀ σ ∈ I, padicIntMatToPadic (ρ σ).val * N = N * padicIntMatToPadic (ρ σ).val :=
    fun σ hσ ↦ by
      simpa using hGcomm σ 1 fun τ ↦ by
        have hconj : (⟨σ * τ.1 * σ⁻¹, ‹I.Normal›.conj_mem τ.1 τ.2 σ⟩ : I) =
            ⟨σ, hσ⟩ * τ * ⟨σ, hσ⟩⁻¹ := by ext; rfl
        have ht : t_ℓ ⟨σ * τ.1 * σ⁻¹, ‹I.Normal›.conj_mem τ.1 τ.2 σ⟩ = t_ℓ τ := by
          rw [hconj, map_mul, map_mul, map_inv, mul_comm (t_ℓ ⟨σ, hσ⟩) (t_ℓ τ),
            mul_inv_cancel_right]
        rw [ht, one_mul]
  have hanti := monodromy_antiSelfAdjoint_of_open_invariant (by omega : 1 ≤ 2 * g) I I' hI'
    t_ℓ s hs ρ N hNpow (fun σ hσ ↦ (hexp σ hσ).1) B hB_inv
  have horth := monodromy_sq_eq_zero_of_isotropic_range B hB_nd (Matrix.toLin' N) hanti
  have hunip := congruence_unipotent_of_nilpotent_monodromy h3 I I' hI' ρ t_ℓ N hNpow hI_comm
    (fun σ hσ ↦ (hexp σ hσ).1)
  have hexp_Ir : ∀ (σ : G) (hσ : σ ∈ I ⊓ torsionKernel ρ r), padicIntMatToPadic (ρ σ).val =
      nilpotentMatrixExp (2 * g)
        (((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) := fun σ hσ ↦ by
    let e : ℕ := (I'.subgroupOf I).index
    have he : 0 < e := Subgroup.index_pos (H := I'.subgroupOf I)
    have _ : Finite (I ⧸ I'.subgroupOf I) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (I ⧸ I'.subgroupOf I) := Fintype.ofFinite _
    have hσe : σ ^ e ∈ I' := by
      have hq : (QuotientGroup.mk (⟨σ, hσ.1⟩ : I) : I ⧸ I'.subgroupOf I) ^ e = 1 := by
        rw [show e = Fintype.card (I ⧸ I'.subgroupOf I) from Fintype.card_eq_nat_card.symm]
        exact pow_card_eq_one
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    let u := padicIntMatToPadic (ρ σ).val
    let c : ℚ_[ℓ] := ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ])
    have hue : u ^ e = nilpotentMatrixExp (2 * g) (((e : ℚ_[ℓ]) * c) • N) := by
      have h1 := (hexp (σ ^ e) hσe).1
      rw [map_pow, Units.val_pow_eq_pow_val, padicIntMatToPadic_pow] at h1
      have ht : Multiplicative.toAdd (t_ℓ ⟨σ ^ e, hI' hσe⟩) =
          (e : ℤ_[ℓ]) * Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) := by
        rw [show (⟨σ ^ e, hI' hσe⟩ : I) = (⟨σ, hσ.1⟩ : I) ^ e from Subtype.ext rfl, map_pow,
          toAdd_pow, nsmul_eq_mul]
      rw [ht] at h1; simpa [u, c] using h1
    have hlog : (e : ℚ_[ℓ]) • nilpotentMatrixLog (2 * g) u = (e : ℚ_[ℓ]) • (c • N) := by
      have h1 := congrArg (nilpotentMatrixLog (2 * g)) hue
      rw [nilpotentMatrixLog_pow (hunip σ hσ) e,
        nilpotentMatrixLog_nilpotentMatrixExp (by rw [smul_pow, hNpow, smul_zero])] at h1
      rw [smul_smul]; exact h1
    rw [← nilpotentMatrixExp_nilpotentMatrixLog (hunip σ hσ),
      smul_right_injective (Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ])
        (Nat.cast_ne_zero.mpr (by omega)) hlog]
  have _ : (torsionKernel ρ r).Normal := torsionKernel_normal ρ r
  have _ : (torsionKernel ρ r).FiniteIndex := torsionKernel_finiteIndex ρ r
  have hsub_eq : (I ⊓ torsionKernel ρ r).subgroupOf I = (torsionKernel ρ r).subgroupOf I := by
    ext ⟨σ, _⟩; simp [Subgroup.mem_subgroupOf]
  refine ⟨by rw [hsub_eq]; exact Subgroup.normal_subgroupOf, by rw [hsub_eq]; infer_instance,
    N, hNpow, hfrobN, hanti, horth.1, hunip, hexp_Ir, fun hiso ↦ ?_⟩
  have hN2_lin : Matrix.toLin' N * Matrix.toLin' N = 0 := horth.2.mpr hiso
  have hN2_mat : N ^ 2 = 0 := by
    rw [sq]; exact Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, map_zero]; exact hN2_lin)
  have hray := raynaud_semistable_reduction_criterion h3 I I' hI' ρ t_ℓ N hN2_mat hI_comm
    (fun σ hσ ↦ (hexp σ hσ).1)
  have hdim_q := finrank_monodromyAbelianQuotient hN2_lin; rw [Module.finrank_fin_fun] at hdim_q
  exact ⟨hN2_mat, hray.2.2.1, hray.2.2.2,
    ⟨hanti, (nondegenerate_monodromyQuotientForm hB_alt hB_nd hanti).1, hdim_q⟩⟩
/-- **Unconditional dimension-one specialization (`g = 1`)**: `N^2 = 0` holds without isotropy,
giving `HasSemistableInertia (I ⊓ torsionKernel ρ r) ρ`, exact linear monodromy over `K(E[ℓ^r])`
(`3 ≤ ℓ^r`), and the `t ∈ {0, 1}` dichotomy (`N = 0` vs. `im(N) = ker(N)` of dimension `1`). -/
theorem semistable_reduction_ppav_dim_one {ℓ r q : ℕ} [Fact ℓ.Prime] (h3 : 3 ≤ ℓ ^ r) (hq : 2 ≤ q)
    {G : Type*} [Group G] (I : Subgroup G) [I.Normal] (frob : G) (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (ht_frob : ∀ σ : I,
      Multiplicative.toAdd (t_ℓ ⟨frob * σ.1 * frob⁻¹, ‹I.Normal›.conj_mem σ.1 σ.2 frob⟩) =
        (q : ℤ_[ℓ]) * Multiplicative.toAdd (t_ℓ σ))
    (s : Multiplicative ℤ_[ℓ] →* I) (hs : ∀ x, t_ℓ (s x) = x)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])
    (hpro : ∀ σ : I, t_ℓ σ = 1 →
      ∀ k : ℕ, ∃ d : ℕ, Nat.Coprime d ℓ ∧ ρ σ.1 ^ d ∈ congruenceSubgroup ℓ 2 k)
    (hcont : Continuous fun x : ℤ_[ℓ] ↦ (ρ (s (Multiplicative.ofAdd x)).1).val)
    (B : (Fin 2 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (Fin 2 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (hB_alt : ∀ v, B v v = 0) (hB_nd : ∀ w, (∀ u, B u w = 0) → w = 0)
    (hB_inv : ∀ σ ∈ I, ∀ u v,
      B ((padicIntMatToPadic (ρ σ).val).mulVec u) ((padicIntMatToPadic (ρ σ).val).mulVec v) =
        B u v) :
    ((I ⊓ torsionKernel ρ r).subgroupOf I).Normal ∧
      ((I ⊓ torsionKernel ρ r).subgroupOf I).FiniteIndex ∧
      HasSemistableInertia (I ⊓ torsionKernel ρ r) ρ ∧
      ∃ N : Matrix (Fin 2) (Fin 2) ℚ_[ℓ], N ^ 2 = 0 ∧
        (∀ (σ : G) (hσ : σ ∈ I ⊓ torsionKernel ρ r), padicIntMatToPadic (ρ σ).val =
          1 + ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) ∧
        ((N = 0 ∧ LinearMap.range (Matrix.toLin' N) = ⊥ ∧ LinearMap.ker (Matrix.toLin' N) = ⊤) ∨
          (N ≠ 0 ∧ LinearMap.range (Matrix.toLin' N) = LinearMap.ker (Matrix.toLin' N) ∧
            Module.finrank ℚ_[ℓ] (LinearMap.range (Matrix.toLin' N)) = 1 ∧
            Module.finrank ℚ_[ℓ] (LinearMap.ker (Matrix.toLin' N)) = 1)) := by
  obtain ⟨hNorm, hFin, N, hN2, _, hanti, _, _, _, hsemi⟩ := semistable_reduction_ppav (g := 1)
    le_rfl h3 hq I frob t_ℓ ht_frob s hs ρ hpro hcont B hB_alt hB_nd hB_inv
  have hN2_lin : Matrix.toLin' N * Matrix.toLin' N = 0 := by
    change Matrix.toLin' N ∘ₗ Matrix.toLin' N = 0; rw [← Matrix.toLin'_mul, ← sq, hN2, map_zero]
  obtain ⟨hN2', hS, hexp, _⟩ := hsemi
    ((monodromy_sq_eq_zero_of_isotropic_range B hB_nd (Matrix.toLin' N) hanti).2.mp hN2_lin)
  have hdich := twoStepMonodromy_fin_two_dichotomy (Module.finrank_fin_fun ℚ_[ℓ]) hN2_lin
  refine ⟨hNorm, hFin, hS, N, hN2', hexp, hdich.imp (fun h ↦ ⟨?_, h.2.1, h.2.2⟩)
    (fun h ↦ ⟨fun h0 ↦ h.1 (by simp [h0]), h.2⟩)⟩
  exact Matrix.toLin'.injective (by rw [map_zero]; exact h.1)
private structure JordanSemiDirect (ℓ : ℕ) [Fact ℓ.Prime] where
  x : ℤ_[ℓ]
  k : ℤ
private def jordanShift (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0
private lemma jordanShift_pows (R : Type*) [CommRing R] :
    (jordanShift R) ^ 2 = (Matrix.of fun i j ↦ if i.1 + 2 = j.1 then (1 : R) else 0) ∧
    (jordanShift R) ^ 3 = (Matrix.of fun i j ↦ if i.1 + 3 = j.1 then (1 : R) else 0) ∧
    (jordanShift R) ^ 4 = 0 := by
  have h2 : (jordanShift R) ^ 2 = Matrix.of fun i j ↦ if i.1 + 2 = j.1 then (1 : R) else 0 := by
    rw [_root_.pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [jordanShift, Matrix.mul_apply, Fin.sum_univ_four]
  have h3 : (jordanShift R) ^ 3 = Matrix.of fun i j ↦ if i.1 + 3 = j.1 then (1 : R) else 0 := by
    rw [_root_.pow_succ, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [jordanShift, Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨h2, h3, by rw [_root_.pow_succ, h3]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [jordanShift, Matrix.mul_apply, Fin.sum_univ_four]⟩
/-- **Sharpness of the isotropic-image criterion for `g ≥ 2`**: for every prime `ℓ ≥ 5`, there
exists a continuous integral symplectic `4`-dimensional `ℓ`-adic representation (`g = 2`, `r = 1`,
`q = 2`) satisfying all hypotheses of `semistable_reduction_ppav` whose nilpotent monodromy `N`
(`4 × 4` Jordan block) has `N^2 ≠ 0`, non-isotropic `im(N)`, and fails `HasSemistableInertia I' ρ`
on every finite-index subgroup `I' ≤ I`. -/
theorem semistable_reduction_ppav_isotropic_sharpness_dim_two {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) :
    ∃ (G : Type) (_ : Group G) (I : Subgroup G) (_ : I.Normal) (frob : G)
      (t_ℓ : I →* Multiplicative ℤ_[ℓ]) (s : Multiplicative ℤ_[ℓ] →* I)
      (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) ℤ_[ℓ])
      (B : (Fin 4 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (Fin 4 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
      (N : Matrix (Fin 4) (Fin 4) ℚ_[ℓ]),
      (∀ σ : I,
        Multiplicative.toAdd (t_ℓ ⟨frob * σ.1 * frob⁻¹, ‹I.Normal›.conj_mem σ.1 σ.2 frob⟩) =
          (2 : ℤ_[ℓ]) * Multiplicative.toAdd (t_ℓ σ)) ∧
      (∀ x, t_ℓ (s x) = x) ∧
      (∀ σ : I, t_ℓ σ = 1 →
        ∀ k : ℕ, ∃ d : ℕ, Nat.Coprime d ℓ ∧ ρ σ.1 ^ d ∈ congruenceSubgroup ℓ 4 k) ∧
      Continuous (fun x : ℤ_[ℓ] ↦ (ρ (s (Multiplicative.ofAdd x)).1).val) ∧
      (∀ v, B v v = 0) ∧ (∀ w, (∀ u, B u w = 0) → w = 0) ∧
      (∀ σ ∈ I, ∀ u v,
        B ((padicIntMatToPadic (ρ σ).val).mulVec u) ((padicIntMatToPadic (ρ σ).val).mulVec v) =
          B u v) ∧
      N ^ 4 = 0 ∧ N ^ 2 ≠ 0 ∧ ¬ (∀ u v, B (N.mulVec u) (N.mulVec v) = 0) ∧
      (∀ σ : I, padicIntMatToPadic (ρ σ.1).val =
        nilpotentMatrixExp 4 (((Multiplicative.toAdd (t_ℓ σ) : ℤ_[ℓ]) : ℚ_[ℓ]) • N)) ∧
      (∀ I' : Subgroup G, I' ≤ I → (I'.subgroupOf I).FiniteIndex →
        ¬ HasSemistableInertia I' ρ) := by
  have hu2 := PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.isUnit_two_padicInt ℓ
    (by omega)
  have hu3 := PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.isUnit_three_padicInt ℓ
    (by omega)
  let u2 : ℤ_[ℓ]ˣ := hu2.unit; let u6 : ℤ_[ℓ]ˣ := hu2.unit * hu3.unit
  have hu2_val : (u2 : ℤ_[ℓ]) = 2 := hu2.unit_spec
  have hu2_invQ : (((u2⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = (2 : ℚ_[ℓ])⁻¹ := by
    have h1 := congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (Units.mul_inv u2)
    simp only [map_mul, map_one, hu2_val, map_ofNat] at h1; exact eq_inv_of_mul_eq_one_right h1
  have hu6_invQ : (((u6⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = (6 : ℚ_[ℓ])⁻¹ := by
    have h1 := congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (Units.mul_inv u6)
    have hu6 : (u6 : ℤ_[ℓ]) = 6 := by
      change (u2 : ℤ_[ℓ]) * (hu3.unit : ℤ_[ℓ]) = 6; rw [hu2_val, hu3.unit_spec]; norm_num
    simp only [map_mul, map_one, hu6, map_ofNat] at h1; exact eq_inv_of_mul_eq_one_right h1
  let instG : Group (JordanSemiDirect ℓ) :=
    { mul := fun a b ↦ ⟨a.x + (u2 ^ a.k : ℤ_[ℓ]ˣ).1 * b.x, a.k + b.k⟩, one := ⟨0, 0⟩
      inv := fun a ↦ ⟨-((u2 ^ (-a.k) : ℤ_[ℓ]ˣ).1 * a.x), -a.k⟩
      mul_assoc := fun a b c ↦ by
        change JordanSemiDirect.mk ((a.x + (u2 ^ a.k : ℤ_[ℓ]ˣ).1 * b.x) +
            (u2 ^ (a.k + b.k) : ℤ_[ℓ]ˣ).1 * c.x) ((a.k + b.k) + c.k) =
          ⟨a.x + (u2 ^ a.k : ℤ_[ℓ]ˣ).1 * (b.x + (u2 ^ b.k : ℤ_[ℓ]ˣ).1 * c.x), a.k + (b.k + c.k)⟩
        simp only [add_assoc, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      one_mul := fun ⟨x, k⟩ ↦ by
        change JordanSemiDirect.mk (0 + (u2 ^ (0 : ℤ) : ℤ_[ℓ]ˣ).1 * x) (0 + k) = ⟨x, k⟩; simp
      mul_one := fun ⟨x, k⟩ ↦ by
        change JordanSemiDirect.mk (x + (u2 ^ k : ℤ_[ℓ]ˣ).1 * 0) (k + 0) = ⟨x, k⟩; simp
      inv_mul_cancel := fun ⟨x, k⟩ ↦ by
        change JordanSemiDirect.mk (-((u2 ^ (-k) : ℤ_[ℓ]ˣ).1 * x) +
            (u2 ^ (-k) : ℤ_[ℓ]ˣ).1 * x) (-k + k) = ⟨0, 0⟩; simp }
  let _ : Group (JordanSemiDirect ℓ) := instG
  let I : Subgroup (JordanSemiDirect ℓ) :=
    { carrier := {g | g.k = 0}, one_mem' := rfl
      mul_mem' := fun ha hb ↦ by change _ + _ = 0; rw [ha, hb, add_zero]
      inv_mem' := fun ha ↦ by change -_ = 0; rw [ha, neg_zero] }
  have _ : I.Normal := ⟨fun _ ha g ↦ by change (g.k + _) + (-g.k) = 0; rw [ha]; ring⟩
  let frob : JordanSemiDirect ℓ := ⟨0, 1⟩
  let t_ℓ : I →* Multiplicative ℤ_[ℓ] :=
    { toFun := fun σ ↦ Multiplicative.ofAdd σ.1.x, map_one' := rfl
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd (a.1.x + (u2 ^ a.1.k : ℤ_[ℓ]ˣ).1 * b.1.x) = _
        rw [a.2, zpow_zero, Units.val_one, one_mul]; rfl }
  let s : Multiplicative ℤ_[ℓ] →* I :=
    { toFun := fun x ↦ ⟨⟨Multiplicative.toAdd x, 0⟩, rfl⟩, map_one' := rfl
      map_mul' := fun a b ↦ Subtype.ext <| by
        change (⟨Multiplicative.toAdd a + Multiplicative.toAdd b, 0⟩ : JordanSemiDirect ℓ) =
          ⟨Multiplicative.toAdd a + (u2 ^ (0 : ℤ) : ℤ_[ℓ]ˣ).1 * Multiplicative.toAdd b, 0 + 0⟩
        simp }
  let NZ := jordanShift ℤ_[ℓ]; let N := jordanShift ℚ_[ℓ]
  obtain ⟨hN2, hN3, hN4⟩ := jordanShift_pows ℚ_[ℓ]
  have hNN := (_root_.pow_two N).symm; have hN12 := (_root_.pow_succ' N 2).symm
  have hN21 := (_root_.pow_succ N 2).symm
  have hN0 {a b : ℕ} (h : 4 ≤ a + b) : N ^ a * N ^ b = 0 := by
    rw [← _root_.pow_add, ← Nat.add_sub_of_le h, _root_.pow_add, hN4, zero_mul]
  have hN13 : N * N ^ 3 = 0 := by simpa using hN0 (a := 1) (b := 3) (by omega)
  have hN31 : N ^ 3 * N = 0 := by simpa using hN0 (a := 3) (b := 1) (by omega)
  have hN22 : N ^ 2 * N ^ 2 = 0 := hN0 (by omega); have hN23 : N ^ 2 * N ^ 3 = 0 := hN0 (by omega)
  have hN32 : N ^ 3 * N ^ 2 = 0 := hN0 (by omega); have hN33 : N ^ 3 * N ^ 3 = 0 := hN0 (by omega)
  have hp_add (A B : Matrix (Fin 4) (Fin 4) ℤ_[ℓ]) :
      padicIntMatToPadic (A + B) = padicIntMatToPadic A + padicIntMatToPadic B :=
    Matrix.ext fun _ _ ↦ by simp [padicIntMatToPadic_apply]
  have hp_smul (c : ℤ_[ℓ]) (A : Matrix (Fin 4) (Fin 4) ℤ_[ℓ]) :
      padicIntMatToPadic (c • A) = (c : ℚ_[ℓ]) • padicIntMatToPadic A :=
    Matrix.ext fun _ _ ↦ by simp [padicIntMatToPadic_apply]
  have hp_N : padicIntMatToPadic NZ = N := Matrix.ext fun i j ↦ by
    simp only [padicIntMatToPadic_apply, NZ, N, jordanShift, Matrix.of_apply]; split_ifs <;> simp
  have hp_pow (m : ℕ) : padicIntMatToPadic (NZ ^ m) = N ^ m := by
    induction m with
    | zero => exact padicIntMatToPadic_one
    | succ m ih => rw [_root_.pow_succ, _root_.pow_succ, padicIntMatToPadic_mul, ih, hp_N]
  let E (x : ℤ_[ℓ]) :=
    1 + x • NZ + (x ^ 2 * (u2⁻¹ : ℤ_[ℓ]ˣ).1) • NZ ^ 2 + (x ^ 3 * (u6⁻¹ : ℤ_[ℓ]ˣ).1) • NZ ^ 3
  let Φ (k : ℤ) := Matrix.diagonal fun i : Fin 4 ↦ (u2 ^ ((3 - (i.1 : ℤ)) * k) : ℤ_[ℓ]ˣ).1
  have hE0 : E 0 = 1 := by simp [E]
  have hE_Q (x : ℤ_[ℓ]) : padicIntMatToPadic (E x) =
      1 + (x : ℚ_[ℓ]) • N + ((x : ℚ_[ℓ]) ^ 2 * 2⁻¹) • N ^ 2 + ((x : ℚ_[ℓ]) ^ 3 * 6⁻¹) • N ^ 3 := by
    simp only [E, hp_add, hp_smul, padicIntMatToPadic_one, hp_N, hp_pow, PadicInt.coe_mul,
      PadicInt.coe_pow, hu2_invQ, hu6_invQ]
  have hE_exp (x : ℤ_[ℓ]) : padicIntMatToPadic (E x) = nilpotentMatrixExp 4 ((x : ℚ_[ℓ]) • N) := by
    rw [hE_Q x]
    change _ = ∑ k ∈ Finset.range 4, (Nat.factorial k : ℚ_[ℓ])⁻¹ • (((x : ℚ_[ℓ]) • N) ^ k)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      _root_.pow_zero, _root_.pow_one, smul_pow, smul_smul]; norm_num [Nat.factorial]
    congr 1; · congr 1; congr 1; ring
    · congr 1; ring
  have hE_add (x y : ℤ_[ℓ]) : E (x + y) = E x * E y := padicIntMatToPadic_injective <| by
    rw [padicIntMatToPadic_mul, hE_Q, hE_Q, hE_Q, PadicInt.coe_add]
    set a : ℚ_[ℓ] := (x : ℚ_[ℓ]); set b : ℚ_[ℓ] := (y : ℚ_[ℓ])
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hNN, hN12, hN21, hN13, hN31, hN22, hN23, hN32, hN33, smul_zero, add_zero]
    rw [show (a + b) ^ 2 * 2⁻¹ = a ^ 2 * 2⁻¹ + a * b + b ^ 2 * 2⁻¹ by ring,
      show (a + b) ^ 3 * 6⁻¹ = a ^ 3 * 6⁻¹ + a ^ 2 * 2⁻¹ * b + a * (b ^ 2 * 2⁻¹) + b ^ 3 * 6⁻¹ by
        ring]; module
  have hΦ0 : Φ 0 = 1 := by rw [← Matrix.diagonal_one]; dsimp only [Φ]; congr 1; funext i; simp
  have hΦ_add (a b : ℤ) : Φ (a + b) = Φ a * Φ b := by
    simp only [Φ, Matrix.diagonal_mul_diagonal]; congr 1; funext i; simp [mul_add, zpow_add]
  have hΦN (k : ℤ) : Φ k * NZ = (u2 ^ k : ℤ_[ℓ]ˣ).1 • (NZ * Φ k) := Matrix.ext fun i j ↦ by
    simp only [Φ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, NZ,
      jordanShift, Matrix.of_apply]
    split_ifs with h
    · simp only [mul_one, one_mul, ← Units.val_mul, ← zpow_add]; congr 2
      rw [show (j.1 : ℤ) = (i.1 : ℤ) + 1 by omega]; ring
    · simp
  have hΦN_pow (k : ℤ) (m : ℕ) : Φ k * NZ ^ m = ((u2 ^ k : ℤ_[ℓ]ˣ).1 ^ m) • (NZ ^ m * Φ k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [_root_.pow_succ', ← Matrix.mul_assoc, hΦN, Matrix.smul_mul,
        Matrix.mul_assoc, ih, Matrix.mul_smul, smul_smul, _root_.pow_succ', ← Matrix.mul_assoc]
  have hΦE (k : ℤ) (x : ℤ_[ℓ]) : Φ k * E x = E ((u2 ^ k : ℤ_[ℓ]ˣ).1 * x) * Φ k := by
    simp only [E, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hΦN, hΦN_pow, smul_smul, mul_pow]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
    · rw [mul_comm]
    · congr 1; ring
    · congr 1; ring
  let ρ : JordanSemiDirect ℓ →* Matrix.GeneralLinearGroup (Fin 4) ℤ_[ℓ] :=
    { toFun := fun g ↦ ⟨E g.x * Φ g.k, Φ (-g.k) * E (-g.x),
        by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Φ g.k), ← hΦ_add, add_neg_cancel, hΦ0,
          Matrix.one_mul, ← hE_add, add_neg_cancel, hE0],
        by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E (-g.x)), ← hE_add, neg_add_cancel, hE0,
          Matrix.one_mul, ← hΦ_add, neg_add_cancel, hΦ0]⟩
      map_one' := Units.ext (by change E 0 * Φ 0 = 1; rw [hE0, hΦ0, Matrix.mul_one])
      map_mul' := fun a b ↦ Units.ext <| by
        change E (a.x + (u2 ^ a.k : ℤ_[ℓ]ˣ).1 * b.x) * Φ (a.k + b.k) =
          (E a.x * Φ a.k) * (E b.x * Φ b.k)
        rw [hE_add, hΦ_add, Matrix.mul_assoc (E a.x),
          ← Matrix.mul_assoc (E ((u2 ^ a.k : ℤ_[ℓ]ˣ).1 * b.x)), ← hΦE,
          Matrix.mul_assoc (E a.x), Matrix.mul_assoc (Φ a.k), ← Matrix.mul_assoc (E a.x)] }
  let B : (Fin 4 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (Fin 4 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := LinearMap.mk₂ ℚ_[ℓ]
    (fun u v ↦ (u 0 * v 3 - u 3 * v 0) - (u 1 * v 2 - u 2 * v 1)) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have hB_anti (u v) : B (N.mulVec u) v = -B u (N.mulVec v) := by
    simp [B, N, jordanShift, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hB_N2 (u v) : B ((N ^ 2).mulVec u) v = B u ((N ^ 2).mulVec v) := by
    rw [_root_.pow_two, ← Matrix.mulVec_mulVec, hB_anti, hB_anti, neg_neg, Matrix.mulVec_mulVec]
  have hB_N3 (u v) : B ((N ^ 3).mulVec u) v = -B u ((N ^ 3).mulVec v) := by
    rw [_root_.pow_succ', ← Matrix.mulVec_mulVec, hB_anti, hB_N2, Matrix.mulVec_mulVec,
      ← _root_.pow_succ, ← _root_.pow_succ']
  have hρI (σ : JordanSemiDirect ℓ) (hσ : σ ∈ I) : (ρ σ).val = E σ.x := by
    change E σ.x * Φ σ.k = E σ.x; rw [hσ, hΦ0, Matrix.mul_one]
  refine ⟨JordanSemiDirect ℓ, instG, I, inferInstance, frob, t_ℓ, s, ρ, B, N,
    fun σ ↦ by change ((0 : ℤ_[ℓ]) + (u2 ^ (1 : ℤ) : ℤ_[ℓ]ˣ).1 * σ.1.x) + (u2 ^ ((1 : ℤ) +
      σ.1.k) : ℤ_[ℓ]ˣ).1 * -((u2 ^ (-1 : ℤ) : ℤ_[ℓ]ˣ).1 * (0 : ℤ_[ℓ])) = (2 : ℤ_[ℓ]) * σ.1.x
               simp [hu2_val], fun _ ↦ rfl,
    fun σ hσ k ↦ ⟨1, Nat.coprime_one_left ℓ, by
      have hx0 : σ.1.x = 0 := hσ
      have h1 : σ.1 = 1 := by cases σ with | mk g hg => cases g; cases hx0; cases hg; rfl
      rw [h1, map_one, one_pow]; exact (congruenceSubgroup ℓ 4 k).one_mem⟩,
    by rw [show (fun x : ℤ_[ℓ] ↦ (ρ (s (Multiplicative.ofAdd x)).1).val) = E from
         funext fun x ↦ by rw [hρI _ (s _).2]; rfl]
       exact ((continuous_const.add (continuous_id.smul continuous_const)).add
         (((continuous_pow 2).mul continuous_const).smul continuous_const)).add
         (((continuous_pow 3).mul continuous_const).smul continuous_const),
    fun v ↦ by simp [B]; ring,
    fun w hw ↦ by have h0 := hw ![0, 0, 0, 1]; have h1 := hw ![0, 0, 1, 0]
                  have h2 := hw ![0, 1, 0, 0]; have h3 := hw ![1, 0, 0, 0]
                  simp [B] at h0 h1 h2 h3; ext i; fin_cases i <;> simp [h0, h1, h2, h3],
    fun σ hσ u v ↦ by
      rw [hρI σ hσ, hE_Q]
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB_anti, hB_N2, hB_N3,
        Matrix.mulVec_mulVec, hNN, hN12, hN21, hN13, hN31, hN22, hN23, hN32, hN33,
        Matrix.zero_mulVec, map_zero, mul_zero]; ring,
    hN4, fun h0 ↦ by rw [hN2] at h0; have h02 := congrFun (congrFun h0 0) 2; simp at h02,
    fun hiso ↦ by have h := hiso (Pi.single 2 1) (Pi.single 3 1); simp [B, N, jordanShift] at h,
    fun σ ↦ by rw [hρI σ.1 σ.2]; exact hE_exp σ.1.x, fun I' hI' hFin hsemi ↦ ?_⟩
  let _ : (I'.subgroupOf I).FiniteIndex := hFin
  obtain ⟨m, hm1, hm_all⟩ := exists_pos_nat_mem_open_subgroup (I := I) (I' := I') s
  have hsq0 : (padicIntMatToPadic (ρ (s (Multiplicative.ofAdd ((1 * m : ℕ) : ℤ_[ℓ]))).1).val -
      1) ^ 2 = 0 := hsemi _ (hm_all 1)
  have hx : ((s (Multiplicative.ofAdd ((1 * m : ℕ) : ℤ_[ℓ]))).1.x : ℚ_[ℓ]) = (m : ℚ_[ℓ]) := by
    change (((1 * m : ℕ) : ℤ_[ℓ]) : ℚ_[ℓ]) = _; simp
  rw [hρI _ (s _).2, hE_Q, hx] at hsq0
  have hval : ((m : ℚ_[ℓ]) • N + ((m : ℚ_[ℓ]) ^ 2 * 2⁻¹) • N ^ 2 +
      ((m : ℚ_[ℓ]) ^ 3 * 6⁻¹) • N ^ 3) ^ 2 = 0 := by
    rwa [show 1 + (m : ℚ_[ℓ]) • N + ((m : ℚ_[ℓ]) ^ 2 * 2⁻¹) • N ^ 2 +
      ((m : ℚ_[ℓ]) ^ 3 * 6⁻¹) • N ^ 3 - 1 = (m : ℚ_[ℓ]) • N + ((m : ℚ_[ℓ]) ^ 2 * 2⁻¹) • N ^ 2 +
      ((m : ℚ_[ℓ]) ^ 3 * 6⁻¹) • N ^ 3 by abel] at hsq0
  rw [_root_.pow_two] at hval
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNN, hN12, hN21, hN13,
    hN31, hN22, hN23, hN32, hN33, smul_zero, add_zero] at hval
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ_[ℓ] ↦ M 0 2) hval
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, N, hN2, hN3,
    Matrix.of_apply, Fin.val_zero, Fin.val_two, zero_add, ↓reduceIte, Nat.reduceEqDiff, mul_one,
    mul_zero, add_zero] at h02
  exact Nat.cast_ne_zero.mpr (by omega) (mul_self_eq_zero.mp h02)
end GrothendieckSemistablePPAV
/-! ### 2. Scheme-theoretic semi-abelian group schemes and Néron models -/
section SchemeSemiAbelianNeron
open MonObj
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry (AbelianVariety)
open scoped CategoryTheory.Obj
private local instance instMonoidalOverPullbackSsm {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Over.pullback f).Monoidal := Over.instBraidedPullback.toMonoidal
/-- `IsSemiAbelianScheme k` is invariant under group-scheme isomorphism in `Grp (Over (Spec k))`. -/
theorem isSemiAbelianScheme_of_iso {k : Type u} [Field k] {G₁ G₂ : Grp (Over (Spec (.of k)))}
    (h₁ : IsSemiAbelianScheme k G₁) (e : G₁ ≅ G₂) : IsSemiAbelianScheme k G₂ := by
  obtain ⟨hSm, hGC, hComm, r, B, j, π, hcomm, hjC, hπS, ⟨hlim⟩⟩ := h₁
  have hIso : IsIso e.inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map e.inv))
  have hSm₂ : Smooth G₂.X.hom := e.inv.hom.hom.w ▸ MorphismProperty.comp_mem @Smooth _ _
    (@instSmoothOfIsOpenImmersion _ _ _ (@IsOpenImmersion.of_isIso _ _ _ hIso)) hSm
  have hGC₂ : GeometricallyConnected G₂.X.hom := e.inv.hom.hom.w ▸
    (@MorphismProperty.cancel_left_of_respectsIso _ _ @GeometricallyConnected
      (GeometricallyConnected.eq_geometrically ▸ inferInstance) _ _ _ _ _ hIso).mpr hGC
  have hComm₂ : IsCommMonObj G₂.X := by
    have : IsIso e.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).map e.inv))
    have : IsCommMonObj G₁.X := hComm; have hm := IsMonHom.mul_hom (f := e.inv.hom.hom)
    exact ⟨(cancel_mono e.inv.hom.hom).mp <| by
      rw [Category.assoc, hm, ← BraidedCategory.braiding_naturality_assoc,
        IsCommMonObj.mul_comm, ← hm]⟩
  let s := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let eΩ : baseChangeAlgClosureGrp k G₁ ≅ baseChangeAlgClosureGrp k G₂ :=
    (Over.pullback s).mapGrp.mapIso e
  have hcomm₂ : (j ≫ eΩ.hom) ≫ (eΩ.inv ≫ π) = 0 := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, hcomm]
  have _ : IsIso eΩ.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map eΩ.hom))
  have _ : IsIso eΩ.inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map eΩ.inv))
  refine ⟨hSm₂, hGC₂, hComm₂, r, B, j ≫ eΩ.hom, eΩ.inv ≫ π, hcomm₂,
    @IsClosedImmersion.comp _ _ _ j.hom.hom.left eΩ.hom.hom.hom.left hjC inferInstance,
    hπS.comp (ConcreteCategory.bijective_of_isIso
      (Scheme.forgetToTop.map eΩ.inv.hom.hom.left)).surjective,
    ⟨KernelFork.IsLimit.ofι (j ≫ eΩ.hom) hcomm₂
      (fun {W} f hf ↦ hlim.lift (KernelFork.ofι (f ≫ eΩ.inv) (by simpa [Category.assoc] using hf)))
      (fun {W} f hf ↦ by
        have hfac : hlim.lift (KernelFork.ofι (f ≫ eΩ.inv) (by simpa [Category.assoc] using hf)) ≫
            j = f ≫ eΩ.inv := hlim.fac _ .zero
        rw [← Category.assoc, hfac, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun {W} f hf m hm ↦ by
        let c := KernelFork.ofι (f ≫ eΩ.inv) (by simpa [Category.assoc] using hf)
        apply hlim.hom_ext; rintro (_ | _)
        · have hfac : hlim.lift c ≫ j = f ≫ eΩ.inv := hlim.fac c .zero
          change m ≫ j = hlim.lift c ≫ j
          rw [hfac, ← hm, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        · change m ≫ j ≫ π = hlim.lift c ≫ j ≫ π; rw [hcomm, comp_zero, comp_zero])⟩⟩
/-- Isomorphic group schemes over `k` are semi-abelian simultaneously. -/
theorem isSemiAbelianScheme_iff_of_iso {k : Type u} [Field k] {G₁ G₂ : Grp (Over (Spec (.of k)))}
    (e : G₁ ≅ G₂) : IsSemiAbelianScheme k G₁ ↔ IsSemiAbelianScheme k G₂ :=
  ⟨fun h ↦ isSemiAbelianScheme_of_iso h e, fun h ↦ isSemiAbelianScheme_of_iso h e.symm⟩
/-- For a proper geometrically integral group scheme `𝒢` over a local ring `R`, its special fiber
`specialFiberGrp 𝒢` is an abelian variety over `IsLocalRing.ResidueField R`. -/
@[expose] def specialFiberAbelianVariety {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒢 : Grp (Over (Spec (.of R)))) [IsProper 𝒢.X.hom] [GeometricallyIntegral 𝒢.X.hom] :
    AbelianVariety (IsLocalRing.ResidueField R) where
  toOver := (GroupScheme.specialFiberGrp 𝒢).X
  grpObj := (GroupScheme.specialFiberGrp 𝒢).grp
  isProper := inferInstanceAs (IsProper (Limits.pullback.snd 𝒢.X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))))
  geometricallyIntegral := inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd 𝒢.X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))))
@[simp] theorem specialFiberAbelianVariety_toOver {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒢 : Grp (Over (Spec (.of R)))) [IsProper 𝒢.X.hom] [GeometricallyIntegral 𝒢.X.hom] :
    (specialFiberAbelianVariety 𝒢).toOver = (GroupScheme.specialFiberGrp 𝒢).X := by rfl
@[simp] theorem specialFiberAbelianVariety_grpObj {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒢 : Grp (Over (Spec (.of R)))) [IsProper 𝒢.X.hom] [GeometricallyIntegral 𝒢.X.hom] :
    (specialFiberAbelianVariety 𝒢).grpObj = (GroupScheme.specialFiberGrp 𝒢).grp := by rfl
/-- The special-fiber identity component of any smooth proper geometrically integral group scheme
`𝒢` over a local ring `R` is semi-abelian over the residue field, with Tamagawa number `1`. -/
theorem isSemiAbelianScheme_specialFiberIdentityComponent_of_goodModel
    {R : Type u} [CommRing R] [IsLocalRing R] (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom]
    [IsProper 𝒢.X.hom] [GeometricallyIntegral 𝒢.X.hom] :
    IsSemiAbelianScheme (IsLocalRing.ResidueField R)
        (GroupScheme.specialFiberIdentityComponent 𝒢) ∧ GroupScheme.tamagawaNumber 𝒢 = 1 := by
  let A₀ := specialFiberAbelianVariety 𝒢
  have _ : IsIntegral (GroupScheme.specialFiberGrp 𝒢).X.left := A₀.isIntegral
  have _ : IsIso (GroupScheme.specialFiberIdentityComponentι 𝒢) :=
    (TauCeti.GroupScheme.isIso_identityComponentι_iff_connectedSpace _).mpr inferInstance
  exact ⟨isSemiAbelianScheme_of_iso (isSemiAbelianScheme_of_abelianVariety A₀)
      (asIso (GroupScheme.specialFiberIdentityComponentι 𝒢)).symm,
    GroupScheme.tamagawaNumber_eq_one_of_connectedSpace 𝒢⟩
section NeronModels
variable {R K : Type u} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
/-- Every abelian variety `A` over `K` admitting a proper geometrically integral Néron model `𝓝`
over a local ring `R` has semistable reduction over `R`. -/
theorem hasSemistableReduction_of_proper_geometricallyIntegral_neron {A : AbelianVariety K}
    {𝓝 : Grp (Over (Spec (.of R)))} (h𝓝 : IsNeronModel R K A 𝓝) [IsProper 𝓝.X.hom]
    [GeometricallyIntegral 𝓝.X.hom] : HasSemistableReduction R K A := by
  let _ : Smooth 𝓝.X.hom := h𝓝.choose_spec.smooth
  exact ⟨𝓝, h𝓝, (isSemiAbelianScheme_specialFiberIdentityComponent_of_goodModel 𝓝).1⟩
/-- Semistable reduction of abelian varieties over a local ring `R` is preserved under
`K`-isomorphism. -/
theorem hasSemistableReduction_of_iso {A B : AbelianVariety K}
    (hA : HasSemistableReduction R K A) (e : A ≅ B) : HasSemistableReduction R K B := by
  obtain ⟨𝓝, ⟨eA, hNmp⟩, hSemi⟩ := hA
  let eOver : A.toOver ≅ B.toOver :=
    { hom := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom
      inv := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.inv
      hom_inv_id := by
        rw [← TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_comp, e.hom_inv_id]; rfl
      inv_hom_id := by
        rw [← TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_comp, e.inv_hom_id]; rfl }
  let eG : Grp.mk A.toOver ≅ Grp.mk B.toOver := Grp.mkIso eOver
    (IsMonHom.one_hom (f := eOver.hom)) (IsMonHom.mul_hom (f := eOver.hom))
  have hB_nmp : HasNeronMappingProperty R K B 𝓝 (eA ≪≫ eG) := by
    have hLift := ((hasNeronMappingProperty_iff R K A 𝓝 eA).mp hNmp).2.2.2.2
    rw [hasNeronMappingProperty_iff]
    refine ⟨hNmp.isCommMonObj, hNmp.smooth, hNmp.isSeparated, hNmp.quasiCompact, fun Y _ uK ↦ ?_⟩
    obtain ⟨u, hu, huniq⟩ := hLift Y (uK ≫ eOver.inv)
    refine ⟨u, ?_, fun u' hu' ↦ huniq u' ?_⟩
    · change _ ≫ ((grpGenericFiberIsoOver eA).hom ≫ eOver.hom) = uK
      rw [← Category.assoc, hu, Category.assoc, eOver.inv_hom_id, Category.comp_id]
    · change _ ≫ ((grpGenericFiberIsoOver eA).hom ≫ eOver.hom) = uK at hu'
      rw [← Category.assoc] at hu'; rw [← hu', Category.assoc, eOver.hom_inv_id, Category.comp_id]
  exact ⟨𝓝, ⟨eA ≪≫ eG, hB_nmp⟩, by convert hSemi using 1⟩
/-- Isomorphic abelian varieties over `K` have semistable reduction over `R` simultaneously. -/
theorem hasSemistableReduction_iff_of_iso {A B : AbelianVariety K} (e : A ≅ B) :
    HasSemistableReduction R K A ↔ HasSemistableReduction R K B :=
  ⟨fun h ↦ hasSemistableReduction_of_iso h e, fun h ↦ hasSemistableReduction_of_iso h e.symm⟩
end NeronModels
end SchemeSemiAbelianNeron

/-! ### 3. Canonical 1-dimensionality of principal polarization theta sections -/
section PrincipalThetaUniqueness
open _root_.AlgebraicGeometry
  (complexDot complexDot_apply complexDot_add_left complexDot_add_right complexDot_zero_left
    quadOmega quadOmega_apply bilinOmega_apply latticePoint latticePoint_apply IsFundamentalTheta
    isFundamentalTheta_def riemannTheta riemannTheta_def riemannThetaTerm riemannThetaTerm_apply
    summable_norm_riemannThetaTerm summable_riemannThetaTerm isFundamentalTheta_riemannTheta)
/-- Product probability measure on `Fin g → ℝ` given by Lebesgue measure restricted to `(0, 1]^g`.
-/
def unitCubeMeasure (g : ℕ) : Measure (Fin g → ℝ) :=
  Measure.pi fun _ : Fin g ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
theorem unitCubeMeasure_def (g : ℕ) : unitCubeMeasure g =
    Measure.pi fun _ : Fin g ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) := by rfl
private lemma isProbabilityMeasure_volume_Ioc_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
instance instIsProbabilityMeasureUnitCubeMeasure (g : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure g) := by
  let _ := isProbabilityMeasure_volume_Ioc_zero_one; rw [unitCubeMeasure_def]; infer_instance
private lemma integral_Ioc_zero_one_exp_two_pi_I_int (k : ℤ) :
    ∫ t : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
      ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc : (2 * ↑Real.pi * Complex.I * (k : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero,
      show 2 * ↑Real.pi * Complex.I * (k : ℂ) * (1 : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by
        ring, Complex.exp_int_mul_two_pi_mul_I, mul_zero, Complex.exp_zero, sub_self, zero_div]
/-- **Multidimensional Fourier character orthogonality on `(0, 1]^g`**:
`∫_{x ∈ (0, 1]^g} exp(2π i ⟨k, x⟩) dx = 1` if `k = 0` and `0` otherwise. -/
theorem integral_unitCubeMeasure_exp_two_pi_I_dot (g : ℕ) (k : Fin g → ℤ) :
    ∫ x : Fin g → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I *
        complexDot g (fun i ↦ (k i : ℂ)) (fun i ↦ (x i : ℂ)))
      ∂(unitCubeMeasure g) = if k = 0 then 1 else 0 := by
  simp_rw [show ∀ x : Fin g → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I *
      complexDot g (fun i ↦ (k i : ℂ)) (fun i ↦ (x i : ℂ))) =
      ∏ i : Fin g, Complex.exp (2 * ↑Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ)) from fun x ↦ by
    rw [complexDot_apply, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring]
  let _ := isProbabilityMeasure_volume_Ioc_zero_one
  rw [unitCubeMeasure_def, MeasureTheory.integral_fin_nat_prod_eq_prod
    (E := fun _ : Fin g ↦ ℝ) (μ := fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
    (fun i t ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (k i : ℂ) * (t : ℂ)))]
  simp_rw [integral_Ioc_zero_one_exp_two_pi_I_int]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have ⟨i₀, hi₀⟩ : ∃ i : Fin g, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
/-- `f : (Fin g → ℂ) → ℂ` admits an **everywhere absolutely convergent Fourier series**. -/
def HasAbsConvFourier (g : ℕ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∃ c : (Fin g → ℤ) → ℂ, ∀ z : Fin g → ℂ,
    Summable (fun n : Fin g → ℤ ↦
      ‖c n * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z)‖) ∧
    HasSum (fun n : Fin g → ℤ ↦
      c n * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z)) (f z)
@[grind =] theorem hasAbsConvFourier_iff (g : ℕ) (f : (Fin g → ℂ) → ℂ) : HasAbsConvFourier g f ↔
    ∃ c : (Fin g → ℤ) → ℂ, ∀ z : Fin g → ℂ,
      Summable (fun n : Fin g → ℤ ↦
        ‖c n * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z)‖) ∧
      HasSum (fun n : Fin g → ℤ ↦
        c n * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z)) (f z) :=
  Iff.rfl
private lemma norm_exp_two_pi_I_dot_real (g : ℕ) (k : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I *
      complexDot g (fun i ↦ (k i : ℂ)) (fun i ↦ (x i : ℂ)))‖ = 1 := by
  rw [show 2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (k i : ℂ)) (fun i ↦ (x i : ℂ)) =
      (((2 * Real.pi * ∑ i : Fin g, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I) by
    rw [complexDot_apply]; push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring, Complex.norm_exp_ofReal_mul_I]
/-- **Fourier coefficient extraction formula**: integrating `f(x) exp(-2π i ⟨k, x⟩)` over `(0, 1]^g`
recovers `c k` when `∑ ‖c n‖ < ∞`. -/
theorem fourierCoeff_eq_integral_unitCubeMeasure {g : ℕ} {c : (Fin g → ℤ) → ℂ}
    {f : (Fin g → ℂ) → ℂ} (hsum_norm : Summable fun n : Fin g → ℤ ↦ ‖c n‖)
    (hhasSum : ∀ x : Fin g → ℝ, HasSum (fun n : Fin g → ℤ ↦ c n * Complex.exp (2 * ↑Real.pi *
      Complex.I * complexDot g (fun i ↦ (n i : ℂ)) (fun i ↦ (x i : ℂ)))) (f (fun i ↦ (x i : ℂ))))
    (k : Fin g → ℤ) :
    ∫ x : Fin g → ℝ, f (fun i ↦ (x i : ℂ)) * Complex.exp (2 * ↑Real.pi * Complex.I *
        complexDot g (fun i ↦ ((-k i : ℤ) : ℂ)) (fun i ↦ (x i : ℂ))) ∂(unitCubeMeasure g) =
      c k := by
  let F : (Fin g → ℤ) → (Fin g → ℝ) → ℂ := fun n x ↦ c n * Complex.exp (2 * ↑Real.pi * Complex.I *
    complexDot g (fun i ↦ ((n i - k i : ℤ) : ℂ)) (fun i ↦ (x i : ℂ)))
  have hF_eq (x : Fin g → ℝ) : f (fun i ↦ (x i : ℂ)) * Complex.exp (2 * ↑Real.pi * Complex.I *
      complexDot g (fun i ↦ ((-k i : ℤ) : ℂ)) (fun i ↦ (x i : ℂ))) = ∑' n, F n x := by
    rw [← (hhasSum x).tsum_eq, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_
    simp only [F, mul_assoc, ← Complex.exp_add]; congr 2
    simp only [complexDot_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hF_norm (n x) : ‖F n x‖ = ‖c n‖ := by
    simpa [F, norm_mul] using congrArg (‖c n‖ * ·) (norm_exp_two_pi_I_dot_real g (n - k) x)
  have hF_int (n : Fin g → ℤ) : Integrable (F n) (unitCubeMeasure g) :=
    Integrable.of_bound (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (by simp_rw [complexDot_apply]; fun_prop)))).aestronglyMeasurable ‖c n‖
      (Eventually.of_forall fun x ↦ le_of_eq (hF_norm n x))
  have hterm (n : Fin g → ℤ) : ∫ x, F n x ∂(unitCubeMeasure g) = if n = k then c k else 0 := by
    simp only [F, integral_const_mul]
    rw [show (fun i : Fin g ↦ ((n i - k i : ℤ) : ℂ)) = (fun i ↦ (((n - k) i : ℤ) : ℂ)) from rfl,
      integral_unitCubeMeasure_exp_two_pi_I_dot g (n - k)]
    by_cases hnk : n = k; · subst hnk; simp
    · simp [hnk, sub_ne_zero.mpr hnk]
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int
    (by simpa [hF_norm] using hsum_norm)
  simp_rw [hF_eq]; rw [← hsum_int.tsum_eq]; simp_rw [hterm]; rw [tsum_ite_eq]
/-- Two absolutely convergent Fourier series of the same function have identical coefficients. -/
theorem fourierCoeff_unique {g : ℕ} {c₁ c₂ : (Fin g → ℤ) → ℂ} {f : (Fin g → ℂ) → ℂ}
    (h₁ : Summable fun n ↦ ‖c₁ n‖) (h₂ : Summable fun n ↦ ‖c₂ n‖)
    (hf₁ : ∀ x : Fin g → ℝ, HasSum (fun n : Fin g → ℤ ↦ c₁ n * Complex.exp (2 * ↑Real.pi *
      Complex.I * complexDot g (fun i ↦ (n i : ℂ)) (fun i ↦ (x i : ℂ)))) (f (fun i ↦ (x i : ℂ))))
    (hf₂ : ∀ x : Fin g → ℝ, HasSum (fun n : Fin g → ℤ ↦ c₂ n * Complex.exp (2 * ↑Real.pi *
      Complex.I * complexDot g (fun i ↦ (n i : ℂ)) (fun i ↦ (x i : ℂ)))) (f (fun i ↦ (x i : ℂ)))) :
    c₁ = c₂ := funext fun k ↦ by
  rw [← fourierCoeff_eq_integral_unitCubeMeasure h₁ hf₁ k,
    ← fourierCoeff_eq_integral_unitCubeMeasure h₂ hf₂ k]
/-- The `ℂ`-vector space `H⁰(A_Ω, 𝓛_Θ)` of Fourier-analytic global sections of the principal
polarization theta line bundle on `A_Ω = ℂ^g / (Ω ℤ^g + ℤ^g)`. -/
def PrincipalThetaSpace (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    Submodule ℂ ((Fin g → ℂ) → ℂ) where
  carrier := { f | HasAbsConvFourier g f ∧ IsFundamentalTheta g Ω f }
  zero_mem' := ⟨⟨0, fun _ ↦ ⟨by simp, by simp⟩⟩, by rw [isFundamentalTheta_def]; intro _ _ _; simp⟩
  add_mem' {f₁ f₂} := fun ⟨⟨c₁, hc₁⟩, ht₁⟩ ⟨⟨c₂, hc₂⟩, ht₂⟩ ↦ by
    rw [isFundamentalTheta_def] at ht₁ ht₂
    refine ⟨⟨c₁ + c₂, fun z ↦ ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa only [Pi.add_apply, add_mul] using norm_add_le
        (c₁ k * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (k i : ℂ)) z))
        (c₂ k * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (k i : ℂ)) z)))
        ((hc₁ z).1.add (hc₂ z).1),
      by simpa only [Pi.add_apply, add_mul] using (hc₁ z).2.add (hc₂ z).2⟩⟩, ?_⟩
    rw [isFundamentalTheta_def]; intro z m n
    simp only [Pi.add_apply, ht₁ z m n, ht₂ z m n, mul_add]
  smul_mem' a {f} := fun ⟨⟨c, hc⟩, ht⟩ ↦ by
    rw [isFundamentalTheta_def] at ht
    refine ⟨⟨a • c, fun z ↦ ⟨by convert (hc z).1.mul_left ‖a‖ using 1; ext k; simp [mul_assoc],
      by convert (hc z).2.mul_left a using 1; ext k; simp [mul_assoc]⟩⟩, ?_⟩
    rw [isFundamentalTheta_def]; intro z m n; simp only [Pi.smul_apply, smul_eq_mul, ht z m n]; ring
@[grind =] theorem mem_principalThetaSpace_iff (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) :
    f ∈ PrincipalThetaSpace g Ω ↔ HasAbsConvFourier g f ∧ IsFundamentalTheta g Ω f := Iff.rfl
/-- For every `Ω` in the Siegel upper half-space, `riemannTheta g Ω ∈ PrincipalThetaSpace g Ω`. -/
theorem riemannTheta_mem_principalThetaSpace (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) : riemannTheta g Ω ∈ PrincipalThetaSpace g Ω := by
  refine ⟨⟨fun n ↦ Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ))),
    fun z ↦ ?_⟩, isFundamentalTheta_riemannTheta g hΩ⟩
  simp_rw [show ∀ n : Fin g → ℤ, Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω
      (fun i ↦ (n i : ℂ))) * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g
      (fun i ↦ (n i : ℂ)) z) = riemannThetaTerm g Ω z n from fun n ↦ by
    rw [← Complex.exp_add, riemannThetaTerm_apply]]
  exact ⟨summable_norm_riemannThetaTerm g hΩ z,
    by rw [riemannTheta_def]; exact (summable_riemannThetaTerm g hΩ z).hasSum⟩
/-- **Global non-vanishing of `riemannTheta g Ω`**: `riemannTheta g Ω ≠ 0` across `𝔖_g`. -/
theorem riemannTheta_ne_zero (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) : riemannTheta g Ω ≠ 0 := fun h0 ↦ by
  have hc0 := fourierCoeff_eq_integral_unitCubeMeasure (f := riemannTheta g Ω)
    (c := fun n ↦ Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ))))
    (by convert summable_norm_riemannThetaTerm g hΩ 0 using 1; ext n; simp [riemannThetaTerm_apply])
    (fun x ↦ by
      simp_rw [← Complex.exp_add, ← riemannThetaTerm_apply, riemannTheta_def]
      exact (summable_riemannThetaTerm g hΩ _).hasSum) 0
  rw [h0] at hc0; exact one_ne_zero ((by simp : Complex.exp (↑Real.pi * Complex.I *
    quadOmega g Ω (fun _ ↦ (0 : ℂ))) = 1).symm.trans (by simpa using hc0.symm))
/-- **Canonical 1-Dimensionality of Principal Polarization Theta Sections (`h⁰(A_Ω, 𝓛_Θ) = 1`)**:
`Module.finrank ℂ (PrincipalThetaSpace g Ω) = 1` and every section is a unique scalar multiple of
`riemannTheta g Ω`. -/
theorem principalPolarization_unique_theta_section (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) :
    Module.finrank ℂ (PrincipalThetaSpace g Ω) = 1 ∧
      ∀ f ∈ PrincipalThetaSpace g Ω, ∃! a : ℂ, f = a • riemannTheta g Ω := by
  have huniq (f) (hf : f ∈ PrincipalThetaSpace g Ω) : ∃! a : ℂ, f = a • riemannTheta g Ω := by
    obtain ⟨⟨c, hc⟩, htheta⟩ := hf; rw [isFundamentalTheta_def] at htheta
    have hc_sum0 : Summable fun n ↦ ‖c n‖ := by convert (hc 0).1 using 1; ext n; simp
    have hcoeff (m : Fin g → ℤ) :
        c m = c 0 * Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ))) := by
      let z_m : Fin g → ℂ := Ω.mulVec (fun i ↦ (m i : ℂ))
      let cL (n : Fin g → ℤ) : ℂ :=
        c n * Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z_m)
      let cR (n : Fin g → ℤ) : ℂ :=
        c (n + m) * Complex.exp (-(↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ))))
      have hR_sum : Summable fun n ↦ ‖cR n‖ := by
        simpa [cR, norm_mul] using ((Equiv.addRight m).summable_iff.mpr hc_sum0).mul_right
          ‖Complex.exp (-(↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ))))‖
      have hL_has (x : Fin g → ℝ) : HasSum (fun n : Fin g → ℤ ↦ cL n * Complex.exp (2 * ↑Real.pi *
          Complex.I * complexDot g (fun i ↦ (n i : ℂ)) (fun i ↦ (x i : ℂ))))
          (f ((fun i ↦ (x i : ℂ)) + z_m)) := by
        convert (hc ((fun i ↦ (x i : ℂ)) + z_m)).2 using 1; ext n
        simp only [cL, mul_assoc, ← Complex.exp_add]; congr 2; rw [complexDot_add_right]; ring
      have hR_has (x : Fin g → ℝ) : HasSum (fun n : Fin g → ℤ ↦ cR n * Complex.exp (2 * ↑Real.pi *
          Complex.I * complexDot g (fun i ↦ (n i : ℂ)) (fun i ↦ (x i : ℂ))))
          (f ((fun i ↦ (x i : ℂ)) + z_m)) := by
        have hq := htheta (fun i ↦ (x i : ℂ)) m 0
        rw [show latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ ((0 : Fin g → ℤ) i : ℂ)) = z_m by
          ext i; simp [latticePoint_apply, z_m]] at hq
        have hmul := (hc (fun i ↦ (x i : ℂ))).2.mul_left (Complex.exp (-↑Real.pi * Complex.I *
          quadOmega g Ω (fun i ↦ (m i : ℂ)) - 2 * ↑Real.pi * Complex.I *
          complexDot g (fun i ↦ (m i : ℂ)) (fun i ↦ (x i : ℂ))))
        rw [← hq] at hmul; convert (Equiv.addRight m).hasSum_iff.mpr hmul using 1; ext n
        have hdot : complexDot g (fun i ↦ (((n + m) i : ℤ) : ℂ)) (fun i ↦ (x i : ℂ)) =
            complexDot g (fun i ↦ (n i : ℂ)) (fun i ↦ (x i : ℂ)) +
            complexDot g (fun i ↦ (m i : ℂ)) (fun i ↦ (x i : ℂ)) := by
          rw [← complexDot_add_left]; congr 1; ext i; simp
        simp only [cR, Function.comp_apply, Equiv.coe_addRight]
        rw [mul_assoc (c (n + m)), mul_left_comm (Complex.exp _) (c (n + m)),
          ← Complex.exp_add, ← Complex.exp_add]; congr 2; rw [hdot]; ring
      have heq0 := congrFun
        (fourierCoeff_unique (f := fun w ↦ f (w + z_m)) (hc z_m).1 hR_sum hL_has hR_has) 0
      simp only [cR, Pi.zero_apply, Int.cast_zero, zero_add] at heq0
      rw [show (fun _ : Fin g ↦ (0 : ℂ)) = 0 from rfl, complexDot_zero_left g z_m, mul_zero,
        Complex.exp_zero, mul_one] at heq0
      rw [← mul_one (c m), ← Complex.exp_zero,
        ← neg_add_cancel (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ))),
        Complex.exp_add, ← mul_assoc, ← heq0]
    have hf_eq : f = c 0 • riemannTheta g Ω := funext fun z ↦ by
      have h1 := (hc z).2
      simp_rw [show ∀ n : Fin g → ℤ, c n * Complex.exp (2 * ↑Real.pi * Complex.I *
          complexDot g (fun i ↦ (n i : ℂ)) z) = c 0 * riemannThetaTerm g Ω z n from fun n ↦ by
        rw [hcoeff n, mul_assoc, ← Complex.exp_add, riemannThetaTerm_apply]] at h1
      exact h1.unique (by simpa only [Pi.smul_apply, smul_eq_mul, riemannTheta_def] using
        (summable_riemannThetaTerm g hΩ z).hasSum.mul_left (c 0))
    exact ⟨c 0, hf_eq, fun a' ha' ↦ sub_eq_zero.mp <|
      (smul_eq_zero.mp (by rw [sub_smul, ← ha', ← hf_eq, sub_self])).resolve_right
        (riemannTheta_ne_zero g hΩ)⟩
  refine ⟨?_, huniq⟩
  let θ : PrincipalThetaSpace g Ω := ⟨riemannTheta g Ω, riemannTheta_mem_principalThetaSpace g hΩ⟩
  rw [finrank_eq_one_iff_of_ne_zero' θ (fun h ↦ riemannTheta_ne_zero g hΩ (congrArg Subtype.val h))]
  exact fun f ↦ let ⟨a, ha, _⟩ := huniq f.1 f.2; ⟨a, Subtype.ext ha.symm⟩
/-- `PrincipalThetaSpace g Ω` is the `1`-dimensional span of `riemannTheta g Ω`. -/
theorem principalThetaSpace_eq_span_riemannTheta (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) :
    PrincipalThetaSpace g Ω = Submodule.span ℂ {riemannTheta g Ω} := by
  ext f; rw [Submodule.mem_span_singleton]
  exact ⟨fun hf ↦ let ⟨a, ha, _⟩ := (principalPolarization_unique_theta_section g hΩ).2 f hf
    ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ha ▸ (PrincipalThetaSpace g Ω).smul_mem a
      (riemannTheta_mem_principalThetaSpace g hΩ)⟩
/-- **Level-`2` quasi-periodicity predicate (non-principal polarization sharpness in `g = 1`)**:
`f(z + 1) = f(z)` and `f(z + Ω) = exp(-2π i Ω - 4π i z) f(z)`. -/
@[expose] def IsLevelTwoTheta (Ω : ℂ) (f : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, f (z + 1) = f z) ∧
    (∀ z : ℂ, f (z + Ω) = Complex.exp (-(2 * ↑Real.pi * Complex.I * Ω) -
      4 * ↑Real.pi * Complex.I * z) * f z)
@[grind =] theorem isLevelTwoTheta_iff (Ω : ℂ) (f : ℂ → ℂ) :
    IsLevelTwoTheta Ω f ↔ (∀ z : ℂ, f (z + 1) = f z) ∧
      (∀ z : ℂ, f (z + Ω) = Complex.exp (-(2 * ↑Real.pi * Complex.I * Ω) -
        4 * ↑Real.pi * Complex.I * z) * f z) := Iff.rfl
/-- Even-index level-`2` theta function `θ^{(2)}_0(z, Ω) = ∑_{n ∈ ℤ} exp(2π i n² Ω + 4π i n z)`
(invariant under the half-period shift `z ↦ z + 1/2`). -/
@[expose] def levelTwoThetaEven (Ω z : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω +
    4 * ↑Real.pi * Complex.I * (n : ℂ) * z)
theorem levelTwoThetaEven_apply (Ω z : ℂ) :
    levelTwoThetaEven Ω z = ∑' n : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω +
      4 * ↑Real.pi * Complex.I * (n : ℂ) * z) := rfl
/-- Odd-index (half-integer-shifted characteristic) level-`2` theta function
`θ^{(2)}_1(z, Ω) = ∑_{n ∈ ℤ} exp((π i / 2) (2n + 1)² Ω + 2π i (2n + 1) z)`. Here "Odd" refers to
the odd index `2n + 1` and sign flip under the half-period shift `z ↦ z + 1/2`, not oddness under
`z ↦ -z` (as a function of `z`, it is even: `θ^{(2)}_1(-z, Ω) = θ^{(2)}_1(z, Ω)`). -/
@[expose] def levelTwoThetaOdd (Ω z : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp ((↑Real.pi * Complex.I / 2) * (2 * (n : ℂ) + 1) ^ 2 * Ω +
    2 * ↑Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z)
theorem levelTwoThetaOdd_apply (Ω z : ℂ) :
    levelTwoThetaOdd Ω z = ∑' n : ℤ, Complex.exp ((↑Real.pi * Complex.I / 2) *
      (2 * (n : ℂ) + 1) ^ 2 * Ω + 2 * ↑Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z) := rfl
/-- **Sharpness of principality (`d = 2` non-principal polarization)**: for `0 < Ω.im`,
`levelTwoThetaEven Ω` and `levelTwoThetaOdd Ω` satisfy `IsLevelTwoTheta Ω` and are `ℂ`-linearly
independent (`h⁰ ≥ 2 > 1`). -/
theorem linearIndependent_levelTwoTheta {Ω : ℂ} (hΩ : 0 < Ω.im) :
    IsLevelTwoTheta Ω (levelTwoThetaEven Ω) ∧ IsLevelTwoTheta Ω (levelTwoThetaOdd Ω) ∧
      LinearIndependent ℂ ![levelTwoThetaEven Ω, levelTwoThetaOdd Ω] := by
  have heven : IsLevelTwoTheta Ω (levelTwoThetaEven Ω) :=
    ⟨fun z ↦ tsum_congr fun n ↦ by
      rw [show 2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω + 4 * ↑Real.pi * Complex.I * (n : ℂ) *
          (z + 1) = (2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω + 4 * ↑Real.pi * Complex.I *
          (n : ℂ) * z) + ((2 * n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one],
     fun z ↦ by
      rw [levelTwoThetaEven, levelTwoThetaEven, ← tsum_mul_left,
        ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
      exact tsum_congr fun n ↦ by
        simp only [Equiv.coe_addRight, ← Complex.exp_add]; congr 1; push_cast; ring⟩
  have hodd : IsLevelTwoTheta Ω (levelTwoThetaOdd Ω) :=
    ⟨fun z ↦ tsum_congr fun n ↦ by
      rw [show (↑Real.pi * Complex.I / 2) * (2 * (n : ℂ) + 1) ^ 2 * Ω + 2 * ↑Real.pi * Complex.I *
          (2 * (n : ℂ) + 1) * (z + 1) = ((↑Real.pi * Complex.I / 2) * (2 * (n : ℂ) + 1) ^ 2 * Ω +
          2 * ↑Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z) +
          ((2 * n + 1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one],
     fun z ↦ by
      rw [levelTwoThetaOdd, levelTwoThetaOdd, ← tsum_mul_left, ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
      exact tsum_congr fun n ↦ by
        simp only [Equiv.coe_addRight, ← Complex.exp_add]; congr 1; push_cast; ring⟩
  have heven_half (z : ℂ) : levelTwoThetaEven Ω (z + 1 / 2) = levelTwoThetaEven Ω z :=
    tsum_congr fun n ↦ by
      rw [show 2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω + 4 * ↑Real.pi * Complex.I * (n : ℂ) *
          (z + 1 / 2) = (2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω + 4 * ↑Real.pi * Complex.I *
          (n : ℂ) * z) + (n : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hodd_half (z : ℂ) : levelTwoThetaOdd Ω (z + 1 / 2) = -levelTwoThetaOdd Ω z := by
    rw [levelTwoThetaOdd, levelTwoThetaOdd, ← tsum_neg]; refine tsum_congr fun n ↦ ?_
    rw [show (↑Real.pi * Complex.I / 2) * (2 * (n : ℂ) + 1) ^ 2 * Ω + 2 * ↑Real.pi * Complex.I *
        (2 * (n : ℂ) + 1) * (z + 1 / 2) = ((↑Real.pi * Complex.I / 2) * (2 * (n : ℂ) + 1) ^ 2 * Ω +
        2 * ↑Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z) + (n : ℂ) * (2 * ↑Real.pi * Complex.I) +
        ↑Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one]
  let M : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 2 * Ω
  have hθ_ne : riemannTheta 1 M ≠ 0 := riemannTheta_ne_zero 1 <| by
    convert ((Matrix.IsSiegelUpperHalf.I_smul_one (I := Fin 1)).smul (a := 2 * Ω.im)
      (by linarith)).add_map_ofReal (B := Matrix.of fun _ _ ↦ 2 * Ω.re) (by ext i j; rfl) using 1
    ext i j; simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Complex.real_smul, smul_eq_mul, Matrix.one_apply_eq, Fin.eq_zero i, Fin.eq_zero j]
    apply Complex.ext <;> simp
  have hθ_eq (w : ℂ) : riemannTheta 1 M (fun _ ↦ w) =
      ∑' n : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω +
        2 * ↑Real.pi * Complex.I * (n : ℂ) * w) := by
    rw [riemannTheta_def, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]; refine tsum_congr fun n ↦ ?_
    rw [riemannThetaTerm_apply, quadOmega_apply, bilinOmega_apply, complexDot_apply]
    congr 1; simp [M, Matrix.mulVec, dotProduct]; ring
  have heven_ne : levelTwoThetaEven Ω ≠ 0 := fun h0 ↦ hθ_ne <| funext fun w ↦ by
    rw [show w = fun _ ↦ w 0 from funext fun i ↦ congrArg w (Fin.eq_zero i), hθ_eq,
      show (∑' n : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * Ω +
        2 * ↑Real.pi * Complex.I * (n : ℂ) * w 0)) = levelTwoThetaEven Ω (w 0 / 2) from
        tsum_congr fun n ↦ by congr 1; ring, h0]; rfl
  have hodd_ne : levelTwoThetaOdd Ω ≠ 0 := fun h0 ↦ hθ_ne <| funext fun w ↦ by
    have hfact : Complex.exp (↑Real.pi * Complex.I / 2 * Ω + 2 * ↑Real.pi * Complex.I *
        ((w 0 - Ω) / 2)) * riemannTheta 1 M (fun _ ↦ w 0) = levelTwoThetaOdd Ω ((w 0 - Ω) / 2) := by
      rw [hθ_eq, levelTwoThetaOdd, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [← Complex.exp_add]; congr 1; ring
    rw [h0] at hfact; rw [show w = fun _ ↦ w 0 from funext fun i ↦ congrArg w (Fin.eq_zero i),
      (mul_eq_zero.mp hfact).resolve_left (Complex.exp_ne_zero _)]; rfl
  refine ⟨heven, hodd, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  have hsum : g 0 • levelTwoThetaEven Ω + g 1 • levelTwoThetaOdd Ω = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hhalf : g 0 • levelTwoThetaEven Ω - g 1 • levelTwoThetaOdd Ω = 0 := by
    ext z; have h1 := congrFun hsum (z + 1 / 2)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      heven_half, hodd_half] at h1 ⊢; linear_combination h1
  have hg0 : g 0 = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp (by
    ext z; have h1 := congrFun hsum z; have h2 := congrFun hhalf z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2 : (2 * g 0) • levelTwoThetaEven Ω = 0)).resolve_right
      heven_ne)).resolve_left two_ne_zero
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hodd_ne
  intro i; fin_cases i <;> assumption
end PrincipalThetaUniqueness

/-! ### 4. Abelian de Rham Hodge-filtration duality -/
section DeRhamHodgeDuality
section PairingDuality
variable {K : Type*} [Field K] {H H' : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup H'] [Module K H'] [FiniteDimensional K H']
private lemma finrank_eq_of_nondegenerate_pairing (B : H →ₗ[K] H' →ₗ[K] K)
    (hB_left : ∀ x : H, (∀ y : H', B x y = 0) → x = 0)
    (hB_right : ∀ y : H', (∀ x : H, B x y = 0) → y = 0) :
    Module.finrank K H = Module.finrank K H' := by
  have h1 := LinearMap.finrank_le_finrank_of_injective ((LinearMap.ker_eq_bot).mp <|
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ hB_left x fun y ↦ by
      rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply] : Function.Injective B)
  have h2 := LinearMap.finrank_le_finrank_of_injective ((LinearMap.ker_eq_bot).mp <|
    (Submodule.eq_bot_iff _).mpr fun y hy ↦ hB_right y fun x ↦ by
      change B.flip y x = 0; rw [LinearMap.mem_ker.mp hy, LinearMap.zero_apply] :
      Function.Injective B.flip)
  rw [Subspace.dual_finrank_eq (K := K) (V := H')] at h1
  rw [Subspace.dual_finrank_eq (K := K) (V := H)] at h2; exact le_antisymm h1 h2
/-- **General Hodge-filtration duality (quotient side)**: `(H / F) ≃ₗ[K] Dual K F'`. -/
def hodgeFiltrationQuotientDualEquiv (B : H →ₗ[K] H' →ₗ[K] K)
    (hB_left : ∀ x : H, (∀ y : H', B x y = 0) → x = 0)
    (hB_right : ∀ y : H', (∀ x : H, B x y = 0) → y = 0) (F : Submodule K H) (F' : Submodule K H')
    (horth : ∀ x ∈ F, ∀ y ∈ F', B x y = 0)
    (hdim : Module.finrank K F + Module.finrank K F' = Module.finrank K H) :
    (H ⧸ F) ≃ₗ[K] Module.Dual K F' :=
  let T : (H ⧸ F) →ₗ[K] Module.Dual K F' := Submodule.liftQ F
    { toFun := fun x ↦ B x ∘ₗ F'.subtype, map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    (fun x hx ↦ by rw [LinearMap.mem_ker]; ext y; exact horth x hx y.1 y.2)
  LinearEquiv.ofBijective T (by
    have hdim_HH' := finrank_eq_of_nondegenerate_pairing B hB_left hB_right
    have hB_surj : Function.Surjective B :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Subspace.dual_finrank_eq (K := K) (V := H'), hdim_HH'])).mp
        ((LinearMap.ker_eq_bot).mp <| (Submodule.eq_bot_iff _).mpr fun x hx ↦ hB_left x fun y ↦ by
          rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply])
    have hsurj : Function.Surjective T := fun α ↦ by
      obtain ⟨β, hβ⟩ := exists_dual_extension F' α; obtain ⟨x, hx⟩ := hB_surj β
      exact ⟨Submodule.Quotient.mk x, LinearMap.ext fun y ↦ by
        change B x y.1 = α y; rw [hx]; exact hβ y⟩
    have hdim_eq : Module.finrank K (H ⧸ F) = Module.finrank K (Module.Dual K F') := by
      have := Submodule.finrank_quotient_add_finrank F
      rw [Subspace.dual_finrank_eq (K := K) (V := F')]; omega
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj, hsurj⟩)
@[simp] theorem hodgeFiltrationQuotientDualEquiv_mk (B : H →ₗ[K] H' →ₗ[K] K)
    (hB_left : ∀ x, (∀ y, B x y = 0) → x = 0) (hB_right : ∀ y, (∀ x, B x y = 0) → y = 0)
    (F : Submodule K H) (F' : Submodule K H') (horth : ∀ x ∈ F, ∀ y ∈ F', B x y = 0)
    (hdim : Module.finrank K F + Module.finrank K F' = Module.finrank K H) (x : H) (y : F') :
    hodgeFiltrationQuotientDualEquiv B hB_left hB_right F F' horth hdim
      (Submodule.Quotient.mk x) y = B x y.1 := by rfl
/-- **General Hodge-filtration duality (subspace side)**: `F ≃ₗ[K] Dual K (H' / F')`. -/
def hodgeFiltrationDualQuotientEquiv (B : H →ₗ[K] H' →ₗ[K] K)
    (hB_left : ∀ x, (∀ y, B x y = 0) → x = 0) (hB_right : ∀ y, (∀ x, B x y = 0) → y = 0)
    (F : Submodule K H) (F' : Submodule K H') (horth : ∀ x ∈ F, ∀ y ∈ F', B x y = 0)
    (hdim : Module.finrank K F + Module.finrank K F' = Module.finrank K H) :
    F ≃ₗ[K] Module.Dual K (H' ⧸ F') :=
  let T : F →ₗ[K] Module.Dual K (H' ⧸ F') :=
    { toFun := fun x ↦ Submodule.liftQ F' (B x.1)
        (fun y hy ↦ LinearMap.mem_ker.mpr (horth x.1 x.2 y hy))
      map_add' := fun x₁ x₂ ↦ by
        apply Submodule.linearMap_qext; ext y; change B (x₁.1 + x₂.1) y = B x₁.1 y + B x₂.1 y; simp
      map_smul' := fun c x ↦ by
        apply Submodule.linearMap_qext; ext y; change B (c • x.1) y = c * B x.1 y; simp }
  LinearEquiv.ofBijective T (by
    have hdim_HH' := finrank_eq_of_nondegenerate_pairing B hB_left hB_right
    have hinj : Function.Injective T := (LinearMap.ker_eq_bot).mp <| (Submodule.eq_bot_iff _).mpr
      fun x hx ↦ Subtype.ext <| hB_left x.1 fun y ↦
        LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk y)
    have hdim_eq : Module.finrank K F = Module.finrank K (Module.Dual K (H' ⧸ F')) := by
      have := Submodule.finrank_quotient_add_finrank F'
      rw [Subspace.dual_finrank_eq (K := K) (V := H' ⧸ F')]; omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩)
@[simp] theorem hodgeFiltrationDualQuotientEquiv_apply (B : H →ₗ[K] H' →ₗ[K] K)
    (hB_left : ∀ x, (∀ y, B x y = 0) → x = 0) (hB_right : ∀ y, (∀ x, B x y = 0) → y = 0)
    (F : Submodule K H) (F' : Submodule K H') (horth : ∀ x ∈ F, ∀ y ∈ F', B x y = 0)
    (hdim : Module.finrank K F + Module.finrank K F' = Module.finrank K H) (x : F) (y : H') :
    hodgeFiltrationDualQuotientEquiv B hB_left hB_right F F' horth hdim x
      (Submodule.Quotient.mk y) = B x.1 y := by rfl
/-- **Lagrangian self-orthogonality**: a totally isotropic half-dimensional `F ≤ H` satisfies
`F^⊥ = F`. -/
theorem symplectic_lagrangian_orth_eq (ω : H →ₗ[K] H →ₗ[K] K) (hω_alt : ∀ x, ω x x = 0)
    (hω_nd : ∀ y, (∀ x, ω x y = 0) → y = 0) (F : Submodule K H)
    (hiso : ∀ x ∈ F, ∀ y ∈ F, ω x y = 0) (hdim : Module.finrank K H = 2 * Module.finrank K F)
    (y : H) : (∀ x ∈ F, ω x y = 0) ↔ y ∈ F := by
  let e := hodgeFiltrationQuotientDualEquiv ω
    (fun x hx ↦ hω_nd x fun z ↦ by rw [skew_of_alt hω_alt z x, hx z, neg_zero])
    hω_nd F F hiso (by omega)
  exact ⟨fun hy ↦ (Submodule.Quotient.mk_eq_zero F).mp (e.injective (by
      simpa using (LinearMap.ext fun x ↦ by
        change ω y x.1 = 0; rw [skew_of_alt hω_alt y x.1, hy x.1 x.2, neg_zero] :
        e (Submodule.Quotient.mk y) = 0))), fun hy x hx ↦ hiso x hx y hy⟩
/-- **Symplectic Lagrangian Hodge-filtration duality**: `(H / F) ≃ₗ[K] Dual K F`. -/
def symplecticHodgeFiltrationDualityEquiv (ω : H →ₗ[K] H →ₗ[K] K) (hω_alt : ∀ x, ω x x = 0)
    (hω_nd : ∀ y, (∀ x, ω x y = 0) → y = 0) (F : Submodule K H)
    (hiso : ∀ x ∈ F, ∀ y ∈ F, ω x y = 0) (hdim : Module.finrank K H = 2 * Module.finrank K F) :
    (H ⧸ F) ≃ₗ[K] Module.Dual K F :=
  hodgeFiltrationQuotientDualEquiv ω
    (fun x hx ↦ hω_nd x fun z ↦ by rw [skew_of_alt hω_alt z x, hx z, neg_zero])
    hω_nd F F hiso (by omega)
@[simp] theorem symplecticHodgeFiltrationDualityEquiv_mk (ω : H →ₗ[K] H →ₗ[K] K)
    (hω_alt : ∀ x, ω x x = 0) (hω_nd : ∀ y, (∀ x, ω x y = 0) → y = 0) (F : Submodule K H)
    (hiso : ∀ x ∈ F, ∀ y ∈ F, ω x y = 0) (hdim : Module.finrank K H = 2 * Module.finrank K F)
    (x : H) (y : F) :
    symplecticHodgeFiltrationDualityEquiv ω hω_alt hω_nd F hiso hdim
      (Submodule.Quotient.mk x) y = ω x y.1 := by rfl
end PairingDuality
/-- For a weight-`1` pure Hodge structure `hs`, `dim_ℂ Vℂ = 2 * dim_ℂ (hs.F 1)`. -/
theorem finrank_weightOne_hodgeFiltration {V Vℂ : Type*} [AddCommGroup V] [AddCommGroup Vℂ]
    [Module ℂ Vℂ] [FiniteDimensional ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ}
    (hs : TauCeti.Hodge.HodgeStructure hℂ 1) :
    Module.finrank ℂ Vℂ = 2 * Module.finrank ℂ (hs.F 1) := by
  have hcompl := hs.isCompl_F_conjF 1; rw [show (1 : ℤ) + 1 - 1 = 1 by ring] at hcompl
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (hs.F 1) (hs.conjF 1)
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  let c := TauCeti.Hodge.latticeConjugation hℂ
  let e : hs.F 1 ≃ₗ[ℝ] hs.conjF 1 :=
    { toFun := fun x ↦ ⟨c.toEquiv x.1,
        (hs.mem_conjF_iff 1 _).mpr (by rw [c.apply_apply]; exact x.2)⟩
      invFun := fun y ↦ ⟨c.toEquiv y.1, (hs.mem_conjF_iff 1 _).mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (c.apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (c.apply_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add c.toEquiv x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext <| by
        change c.toEquiv ((r : ℂ) • x.1) = (r : ℂ) • c.toEquiv x.1
        rw [map_smulₛₗ, Complex.conj_ofReal] }
  have hre := e.finrank_eq; rw [finrank_real_of_complex, finrank_real_of_complex] at hre; omega
/-- **Polarized Weight-1 Hodge-Filtration Duality (`TauCeti.Hodge`)**:
`(Vℂ / hs.F 1) ≃ₗ[ℂ] Dual ℂ (hs.F 1)` induced by the polarization pairing. -/
def weightOnePolarizedHodgeFiltrationDualityEquiv {V Vℂ : Type*} [AddCommGroup V] [AddCommGroup Vℂ]
    [Module ℂ Vℂ] [FiniteDimensional ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ}
    {hs : TauCeti.Hodge.HodgeStructure hℂ 1} {Q : LinearMap.BilinForm ℤ V}
    (hpol : TauCeti.Hodge.IsPolarization hℂ hs Q) : (Vℂ ⧸ hs.F 1) ≃ₗ[ℂ] Module.Dual ℂ (hs.F 1) :=
  symplecticHodgeFiltrationDualityEquiv (hℂ.bilinForm Q) (fun x ↦ by
    have h := hpol.complex_symm_weight x x
    rw [show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl] at h; push_cast at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * hℂ.bilinForm Q x x = 0)).resolve_left
      two_ne_zero)
    (fun y hy ↦ hpol.complex_nondegenerate.2 y hy) (hs.F 1)
    (fun x hx y hy ↦ hpol.orthogonal 1 x hx y (by simpa using hy))
    (finrank_weightOne_hodgeFiltration hs)
/-- Evaluation formula for `weightOnePolarizedHodgeFiltrationDualityEquiv` via `hℂ.bilinForm Q`. -/
@[simp] theorem weightOnePolarizedHodgeFiltrationDualityEquiv_mk {V Vℂ : Type*} [AddCommGroup V]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] [FiniteDimensional ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {hs : TauCeti.Hodge.HodgeStructure hℂ 1} {Q : LinearMap.BilinForm ℤ V}
    (hpol : TauCeti.Hodge.IsPolarization hℂ hs Q) (x : Vℂ) (y : hs.F 1) :
    weightOnePolarizedHodgeFiltrationDualityEquiv hpol (Submodule.Quotient.mk x) y =
      hℂ.bilinForm Q x y.1 := by rfl
section AbelianDeRham
/-- **Hodge-filtration exact sequence and duality for an arbitrary (not necessarily split)
symplectic de Rham space**: `0 → F → H → H ⧸ F → 0` is exact, `F^⊥ = F`, and `ω` induces
`(H ⧸ F) ≃ₗ[K] Dual K F` and `F ≃ₗ[K] Dual K (H ⧸ F)`. -/
theorem abelianDeRham_hodgeFiltration_duality {K H : Type*} [Field K] [AddCommGroup H]
    [Module K H] [FiniteDimensional K H] (ω : H →ₗ[K] H →ₗ[K] K) (hω_alt : ∀ x, ω x x = 0)
    (hω_nd : ∀ y, (∀ x, ω x y = 0) → y = 0) (F : Submodule K H)
    (hiso : ∀ x ∈ F, ∀ y ∈ F, ω x y = 0) (hdim : Module.finrank K H = 2 * Module.finrank K F) :
    Function.Injective F.subtype ∧ Function.Surjective F.mkQ ∧
      LinearMap.ker F.mkQ = LinearMap.range F.subtype ∧
      (∀ y : H, (∀ x ∈ F, ω x y = 0) ↔ y ∈ F) ∧
      (∃ e₁ : (H ⧸ F) ≃ₗ[K] Module.Dual K F, ∀ (x : H) (y : F),
        e₁ (Submodule.Quotient.mk x) y = ω x y.1) ∧
      (∃ e₂ : F ≃ₗ[K] Module.Dual K (H ⧸ F), ∀ (x : F) (y : H),
        e₂ x (Submodule.Quotient.mk y) = ω x.1 y) :=
  ⟨Subtype.val_injective, Submodule.mkQ_surjective F,
    by rw [Submodule.ker_mkQ, Submodule.range_subtype],
    symplectic_lagrangian_orth_eq ω hω_alt hω_nd F hiso hdim,
    ⟨symplecticHodgeFiltrationDualityEquiv ω hω_alt hω_nd F hiso hdim, fun _ _ ↦ rfl⟩,
    ⟨hodgeFiltrationDualQuotientEquiv ω (fun x hx ↦ hω_nd x fun z ↦ by
      rw [skew_of_alt hω_alt z x, hx z, neg_zero]) hω_nd F F hiso (by omega), fun _ _ ↦ rfl⟩⟩
variable {K : Type u} [Field K]
/-- Split Darboux symplectic pairing on `Dual K A.TangentSpace × A.TangentSpace`:
`ω((α, v), (β, w)) = α(w) - β(v)` (split realization; canonical `H¹_dR` is in general non-split). -/
def splitTangentSymplecticPairing (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    (Module.Dual K A.TangentSpace × A.TangentSpace) →ₗ[K]
      (Module.Dual K A.TangentSpace × A.TangentSpace) →ₗ[K] K :=
  LinearMap.mk₂ K (fun p q ↦ p.1 q.2 - q.1 p.2) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
@[simp] theorem splitTangentSymplecticPairing_apply (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (p q : Module.Dual K A.TangentSpace × A.TangentSpace) :
    splitTangentSymplecticPairing A p q = p.1 q.2 - q.1 p.2 := by rfl
/-- Lagrangian cotangent subspace `(T₀A)^∨ × {0}` in `Dual K A.TangentSpace × A.TangentSpace`. -/
def splitTangentLagrangian (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Submodule K (Module.Dual K A.TangentSpace × A.TangentSpace) :=
  LinearMap.range (LinearMap.inl K (Module.Dual K A.TangentSpace) A.TangentSpace)
@[simp] theorem mem_splitTangentLagrangian_iff (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (p : Module.Dual K A.TangentSpace × A.TangentSpace) :
    p ∈ splitTangentLagrangian A ↔ p.2 = 0 := by
  simp only [splitTangentLagrangian, LinearMap.mem_range, LinearMap.inl_apply]
  exact ⟨fun ⟨_, h⟩ ↦ (Prod.ext_iff.mp h).2.symm, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩
/-- Concrete split symplectic non-vacuity corollary instantiating
`abelianDeRham_hodgeFiltration_duality` on `Dual K A.TangentSpace × A.TangentSpace`. -/
theorem splitTangentSymplectic_hodgeFiltration_duality
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    (∀ p, splitTangentSymplecticPairing A p p = 0) ∧
      (∀ q, (∀ p, splitTangentSymplecticPairing A p q = 0) → q = 0) ∧
      Module.finrank K (Module.Dual K A.TangentSpace × A.TangentSpace) =
        2 * Module.finrank K A.TangentSpace ∧
      Nonempty (((Module.Dual K A.TangentSpace × A.TangentSpace) ⧸ splitTangentLagrangian A) ≃ₗ[K]
        Module.Dual K (splitTangentLagrangian A)) := by
  have halt : ∀ p, splitTangentSymplecticPairing A p p = 0 := fun _ ↦ sub_self _
  have hnd : ∀ q : Module.Dual K A.TangentSpace × A.TangentSpace,
      (∀ p, splitTangentSymplecticPairing A p q = 0) → q = 0 := fun ⟨_, _⟩ h ↦
    Prod.ext (LinearMap.ext fun v ↦ by simpa using h (0, v)) (by
      by_contra hw; obtain ⟨α, hα⟩ := exists_dual_apply_ne_zero (K := K) hw
      exact hα (by simpa using h (α, 0)))
  have hdim_F : Module.finrank K (splitTangentLagrangian A) = Module.finrank K A.TangentSpace := by
    rw [splitTangentLagrangian, LinearMap.finrank_range_of_inj (LinearMap.inl_injective (R := K)),
      Subspace.dual_finrank_eq (K := K) (V := A.TangentSpace)]
  have hdim_tot : Module.finrank K (Module.Dual K A.TangentSpace × A.TangentSpace) =
      2 * Module.finrank K A.TangentSpace := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq (K := K) (V := A.TangentSpace)]; omega
  exact ⟨halt, hnd, hdim_tot,
    ⟨(abelianDeRham_hodgeFiltration_duality (splitTangentSymplecticPairing A) halt hnd
      (splitTangentLagrangian A) (fun p hp q hq ↦ by
        rw [mem_splitTangentLagrangian_iff] at hp hq; simp [hp, hq]) (by omega)).2.2.2.2.1.choose⟩⟩
end AbelianDeRham
end DeRhamHodgeDuality

/-! ### 5. Non-vacuity ground witnesses and drop-one sharpness checks -/
section WitnessesAndSharpness
/-- Concrete `g = 1, 2` monodromy quotient witnesses, theta uniqueness, level-`2` sharpness, and
`ω = 0` duality drop-one check. -/
example :
    let N1 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let N2 : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    let B2 : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ
      (fun u v ↦ (u 0 * v 2 - u 2 * v 0) + (u 1 * v 3 - u 3 * v 1)) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    Module.finrank ℚ (monodromyAbelianQuotient (Matrix.toLin' N1)) = 0 ∧
      (∃ hanti : ∀ u v, B2 (N2.mulVec u) v + B2 u (N2.mulVec v) = 0,
        (∀ q₁, (∀ q₂, monodromyQuotientForm B2 (Matrix.toLin' N2) hanti q₁ q₂ = 0) → q₁ = 0) ∧
        Module.finrank ℚ (monodromyAbelianQuotient (Matrix.toLin' N2)) = 2) ∧
      Module.finrank ℂ (PrincipalThetaSpace 1 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = 1 ∧
      Module.finrank ℂ (PrincipalThetaSpace 2 (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 1 ∧
      LinearIndependent ℂ ![levelTwoThetaEven Complex.I, levelTwoThetaOdd Complex.I] ∧
      let F : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {![1, 0]}
      let ω : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ := 0
      (∀ x ∈ F, ∀ y ∈ F, ω x y = 0) ∧ Module.finrank ℚ (Fin 2 → ℚ) = 2 * Module.finrank ℚ F ∧
        ∃ y : Fin 2 → ℚ, (∀ x ∈ F, ω x y = 0) ∧ y ∉ F := by
  intro N1 N2 B2
  have h1 : Matrix.toLin' N1 * Matrix.toLin' N1 = 0 := by
    change Matrix.toLin' N1 ∘ₗ Matrix.toLin' N1 = 0
    rw [← Matrix.toLin'_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [N1]
  have h2 : Matrix.toLin' N2 * Matrix.toLin' N2 = 0 := by
    change Matrix.toLin' N2 ∘ₗ Matrix.toLin' N2 = 0
    rw [← Matrix.toLin'_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [N2]
  have hr1 : 1 ≤ Module.finrank ℚ (LinearMap.range (Matrix.toLin' N1)) :=
    Nat.pos_of_ne_zero <| mt Submodule.finrank_eq_zero.mp fun hb ↦ by
      have h : N1.mulVec ![0, 1] ∈ LinearMap.range (Matrix.toLin' N1) := ⟨![0, 1], rfl⟩
      rw [hb, Submodule.mem_bot] at h; have := congrFun h 0; simp [N1] at this
  have hsum1 := finrank_monodromyAbelianQuotient h1; rw [Module.finrank_fin_fun] at hsum1
  have hanti : ∀ u v, B2 (N2.mulVec u) v + B2 u (N2.mulVec v) = 0 := fun u v ↦ by
    simp [B2, N2, dotProduct, Fin.sum_univ_four]
  have hnd : ∀ w, (∀ u, B2 u w = 0) → w = 0 := fun w hw ↦ by
    have h0 := hw ![0, 0, 1, 0]; have h1' := hw ![0, 0, 0, 1]
    have h2' := hw ![1, 0, 0, 0]; have h3 := hw ![0, 1, 0, 0]
    simp [B2] at h0 h1' h2' h3; ext i; fin_cases i <;> simp [h0, h1', h2', h3]
  have hr2 : Module.finrank ℚ (LinearMap.range (Matrix.toLin' N2)) = 1 := by
    rw [show LinearMap.range (Matrix.toLin' N2) = Submodule.span ℚ {![(1 : ℚ), 0, 0, 0]} by
      ext v; rw [Submodule.mem_span_singleton]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 2, by rw [← hu]; ext i; fin_cases i <;>
          simp [N2, dotProduct, Fin.sum_univ_four]⟩,
        fun ⟨c, hc⟩ ↦ ⟨![0, 0, c, 0], by rw [← hc]; ext i; fin_cases i <;> simp [N2]⟩⟩,
      finrank_span_singleton fun h0 ↦ by have := congrFun h0 0; norm_num at this]
  have hsum2 := finrank_monodromyAbelianQuotient h2; rw [Module.finrank_fin_fun, hr2] at hsum2
  exact ⟨by omega, ⟨hanti,
    (nondegenerate_monodromyQuotientForm (fun v ↦ by simp [B2]; ring) hnd hanti).1, by omega⟩,
    (principalPolarization_unique_theta_section 1 Matrix.IsSiegelUpperHalf.I_smul_one).1,
    (principalPolarization_unique_theta_section 2 Matrix.IsSiegelUpperHalf.I_smul_one).1,
    (linearIndependent_levelTwoTheta (by simp : 0 < Complex.I.im)).2.2,
    fun _ _ _ _ ↦ rfl, by rw [Module.finrank_fin_fun, finrank_span_singleton fun h0 ↦ by
      have := congrFun h0 0; norm_num at this], ![0, 1], fun _ _ ↦ rfl, fun hmem ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have := congrFun hc 1; norm_num at this⟩
end WitnessesAndSharpness
end PaperLib.AlgebraicGeometry.AbelianVariety
