module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveFiniteness
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProductLocalization
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

import PaperLib.AlgebraicGeometry.Geometrically.Reduced
import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.RingTheory.LocalRing.Module

/-!
# Seesaw Principle for Curve Families

This module provides the (under standard Lean axioms) Grauert local basis construction and unified
Seesaw principle for
curve families used in the proof of the theorem of the cube for abelian varieties.

## Main results

1. **Rank-one projective localization and Grauert local basis sections**:
   * `exists_away_bijective_tmul_of_projective_finrank_one`: a finitely generated projective
     `R`-module with fibre rank `1` at `p` is free of rank `1` on a principal neighbourhood `D(f)`
     with universal base change.
   * `exists_grauert_local_basis_section`: under two-affine Grauert hypotheses over a reduced
     Noetherian base `R` with locally constant `h⁰` and `h⁰(p) = 1`, produces `f ∉ p` and
     `s ∈ Γ(M, ⊤)` generating `H⁰(X ×_R R', M')` freely over `R'` whenever `f` becomes a unit.

2. **Unified curve-family Seesaw principle**:
   * `isClosed_trivialFiberLocus_of_curveFamily`: the locus of points in `T` over which a line
     bundle is fibrewise trivial is closed.
   * `seesaw_of_curveFamily` and `seesaw_of_curveFamily_of_section`: a line bundle on a flat
     curve family `p : 𝒞 ⟶ T` with a section and affine-local finite projections to `ℙ¹` that is
     trivial on fibres over a dense subset of `T` is a pullback from `T` (and trivial if also
     trivial along the section).
   * `seesaw_curve_prod`: specialization to `C ×_K T ⟶ T` for a smooth proper geometrically
     integral curve `C` with a `K`-rational point.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace Order
open scoped TensorProduct
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### 1. Rank-One Projective Localization and Grauert Local Basis Sections -/

section RankOneProjectiveLocalization

/-- A finitely generated `R`-module whose fibre `κ(p) ⊗_R K` is trivial at every prime ideal `p`
is subsingleton. -/
theorem subsingleton_of_forall_subsingleton_fiber {R K : Type u} [CommRing R]
    [AddCommGroup K] [Module R K] [Module.Finite R K]
    (hfib : ∀ p : PrimeSpectrum R, Subsingleton (p.asIdeal.Fiber K)) :
    Subsingleton K := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  by_contra hne
  let I : Ideal R := Submodule.annihilator (Submodule.span R {x - y})
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop.symm ▸ Submodule.mem_top
    have := Submodule.mem_annihilator.mp h1 (x - y) (Submodule.subset_span (Set.mem_singleton _))
    rw [one_smul] at this
    exact hne this
  obtain ⟨𝔪, h𝔪_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne
  let p : PrimeSpectrum R := ⟨𝔪, h𝔪_max.isPrime⟩
  let Rp := Localization.AtPrime p.asIdeal
  let Kp := Rp ⊗[R] K
  have : Module.Finite Rp Kp := inferInstance
  have hsub_fib : Subsingleton (IsLocalRing.ResidueField Rp ⊗[Rp] Kp) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R Rp (IsLocalRing.ResidueField Rp)
      (IsLocalRing.ResidueField Rp) K).toEquiv.subsingleton_congr.mpr (hfib p)
  have hspan_bot : (⊤ : Submodule Rp Kp) = ⊥ := by
    have hbasis : (0 : ℕ) = Module.finrank (IsLocalRing.ResidueField Rp)
        (IsLocalRing.ResidueField Rp ⊗[Rp] Kp) := by
      rw [Module.finrank_zero_of_subsingleton]
    obtain ⟨f, hfsurj, -⟩ :=
      TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul Rp Kp
    refine eq_bot_iff.mpr fun z _ ↦ ?_
    obtain ⟨v, rfl⟩ := hfsurj z
    have hv : v = 0 := by
      ext i
      have hi := i.2
      omega
    rw [hv, map_zero]
    exact Submodule.zero_mem _
  have hzero_loc : (1 : Rp) ⊗ₜ[R] (x - y) = 0 := by
    have : (1 : Rp) ⊗ₜ[R] (x - y) ∈ (⊥ : Submodule Rp Kp) := hspan_bot ▸ Submodule.mem_top
    exact (Submodule.mem_bot Rp).mp this
  have htmul0 : TensorProduct.mk R Rp K 1 (x - y) = TensorProduct.mk R Rp K 1 0 := by
    simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using hzero_loc
  obtain ⟨⟨s, hs⟩, hsxy⟩ :=
    (IsLocalizedModule.eq_iff_exists p.asIdeal.primeCompl
      (TensorProduct.mk R Rp K 1)).mp htmul0
  simp only [smul_zero] at hsxy
  change s • (x - y) = 0 at hsxy
  have hsI : s ∈ I := by
    rw [Submodule.mem_annihilator]
    intro w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [smul_comm, hsxy, smul_zero]
  exact hs (hI_le hsI)

/-- **Universal rank-one trivialization of a finitely generated projective module.** If `M` is a
finitely generated projective `R`-module and `dim_{κ(p)} (κ(p) ⊗_R M) = 1` at `p : Spec R`, then
there exist `f ∉ p` and `x ∈ M` such that for every `R`-algebra `R'` in which `f` maps to a unit,
`r' ↦ r' ⊗ₜ x` is a bijection `R' → R' ⊗_R M`. -/
theorem exists_away_bijective_tmul_of_projective_finrank_one {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (p : PrimeSpectrum R)
    (hdim : Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) = 1) :
    ∃ (f : R) (x : M), f ∉ p.asIdeal ∧
      ∀ {R' : Type u} [CommRing R'] [Algebra R R'], IsUnit (algebraMap R R' f) →
        Function.Bijective (fun r' : R' ↦ r' ⊗ₜ[R] x) := by
  classical
  have hx_ex : ∃ x : M, (1 : p.asIdeal.ResidueField) ⊗ₜ[R] x ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Subsingleton (p.asIdeal.Fiber M) := by
      refine ⟨fun a b ↦ ?_⟩
      suffices h0 : ∀ z : p.asIdeal.Fiber M, z = 0 by rw [h0 a, h0 b]
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c m =>
        rw [show c ⊗ₜ[R] m = c • ((1 : p.asIdeal.ResidueField) ⊗ₜ[R] m) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], hall m, smul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    have h0 := Module.finrank_zero_of_subsingleton (R := p.asIdeal.ResidueField)
      (M := p.asIdeal.Fiber M)
    omega
  obtain ⟨x, hx_ne⟩ := hx_ex
  let Rp := Localization.AtPrime p.asIdeal
  let Mp := Rp ⊗[R] M
  let eFib : IsLocalRing.ResidueField Rp ⊗[Rp] Mp ≃ₗ[IsLocalRing.ResidueField Rp]
      p.asIdeal.Fiber M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R Rp (IsLocalRing.ResidueField Rp)
      (IsLocalRing.ResidueField Rp) M
  have hdim_Mp : Module.finrank (IsLocalRing.ResidueField Rp)
      (IsLocalRing.ResidueField Rp ⊗[Rp] Mp) = 1 :=
    eFib.finrank_eq.trans hdim
  have hv_ne : (1 : IsLocalRing.ResidueField Rp) ⊗ₜ[Rp] ((1 : Rp) ⊗ₜ[R] x) ≠ 0 := by
    intro h0
    apply hx_ne
    have h1 := congrArg eFib h0
    rw [map_zero] at h1
    change ((1 : Rp) • (1 : IsLocalRing.ResidueField Rp)) ⊗ₜ[R] x = 0 at h1
    rwa [one_smul] at h1
  have hli : LinearIndependent (IsLocalRing.ResidueField Rp)
      (fun _ : Fin 1 ↦ (1 : IsLocalRing.ResidueField Rp) ⊗ₜ[Rp] ((1 : Rp) ⊗ₜ[R] x)) :=
    linearIndependent_unique_iff.mpr hv_ne
  have : FiniteDimensional (IsLocalRing.ResidueField Rp)
      (IsLocalRing.ResidueField Rp ⊗[Rp] Mp) :=
    Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 1) (IsLocalRing.ResidueField Rp)
      (IsLocalRing.ResidueField Rp ⊗[Rp] Mp) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim_Mp])
  have hspan_Mp : Submodule.span Rp {(1 : Rp) ⊗ₜ[R] x} = ⊤ := by
    have hs := IsLocalRing.span_eq_top_of_tmul_eq_basis
      (fun _ : Fin 1 ↦ (1 : Rp) ⊗ₜ[R] x) b (fun _ ↦ by simp [b])
    simpa [Set.range_const] using hs
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hgen_rel : ∀ m : M, ∃ s ∉ p.asIdeal, ∃ a : R, s • m = a • x := by
    intro m
    have hmem : (1 : Rp) ⊗ₜ[R] m ∈ Submodule.span Rp {(1 : Rp) ⊗ₜ[R] x} :=
      hspan_Mp ▸ Submodule.mem_top
    obtain ⟨r_m, hr_m⟩ := Submodule.mem_span_singleton.mp hmem
    obtain ⟨⟨a₀, ⟨s₀, hs₀⟩⟩, hr_eq⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl r_m
    dsimp only at hr_eq
    have hsmul_eq : (1 : Rp) ⊗ₜ[R] (s₀ • m) = (1 : Rp) ⊗ₜ[R] (a₀ • x) := by
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
      have h1 : (algebraMap R Rp s₀) • ((1 : Rp) ⊗ₜ[R] m) =
          (algebraMap R Rp a₀) • ((1 : Rp) ⊗ₜ[R] x) := by
        rw [← hr_m, ← smul_assoc, smul_eq_mul, ← hr_eq,
          IsLocalization.mk'_spec' Rp a₀ ⟨s₀, hs₀⟩]
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h1
    obtain ⟨⟨t₀, ht₀⟩, ht_eq⟩ :=
      (IsLocalizedModule.eq_iff_exists p.asIdeal.primeCompl
        (TensorProduct.mk R Rp M 1)).mp hsmul_eq
    change t₀ • (s₀ • m) = t₀ • (a₀ • x) at ht_eq
    refine ⟨t₀ * s₀, p.asIdeal.primeCompl.mul_mem ht₀ hs₀, t₀ * a₀, ?_⟩
    simpa only [← mul_smul] using ht_eq
  choose s_gen hs_gen a_gen ha_gen using fun m : S ↦ hgen_rel m.1
  let f₁ : R := ∏ m ∈ S.attach, s_gen m
  have hf₁ : f₁ ∉ p.asIdeal :=
    Submonoid.prod_mem p.asIdeal.primeCompl fun m _ ↦ hs_gen m
  have hf₁_range : ∀ m : M, ∃ c : R, f₁ • m = c • x := by
    let N : Submodule R M :=
      { carrier := {m : M | ∃ c : R, f₁ • m = c • x}
        add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [smul_add, h₁, h₂, add_smul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun r m ⟨c, hc⟩ ↦ ⟨r * c, by rw [smul_comm, hc, mul_smul]⟩ }
    suffices hN : N = ⊤ by
      intro m
      have hm : m ∈ N := hN.symm ▸ Submodule.mem_top
      exact hm
    rw [eq_top_iff, ← hS, Submodule.span_le]
    intro m hm
    let ms : S := ⟨m, hm⟩
    have hdvd : s_gen ms ∣ f₁ := Finset.dvd_prod_of_mem s_gen (Finset.mem_attach S ms)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q * a_gen ms, ?_⟩
    change f₁ • ms.1 = (q * a_gen ms) • x
    rw [hq, mul_comm, mul_smul, ha_gen ms, ← mul_smul, mul_comm]
  let R₁ := Localization.Away f₁
  let M₁ := R₁ ⊗[R] M
  let φ₁ : R₁ →ₗ[R₁] M₁ := LinearMap.toSpanSingleton R₁ M₁ ((1 : R₁) ⊗ₜ[R] x)
  have hφ₁_surj : Function.Surjective φ₁ := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r₁ m =>
      obtain ⟨c, hc⟩ := hf₁_range m
      let invf : R₁ := IsLocalization.Away.invSelf f₁
      refine ⟨r₁ * invf * algebraMap R R₁ c, ?_⟩
      change (r₁ * invf * algebraMap R R₁ c) • ((1 : R₁) ⊗ₜ[R] x) = r₁ ⊗ₜ[R] m
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm (r₁ * invf),
        ← Algebra.smul_def, TensorProduct.smul_tmul, ← hc, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_comm (algebraMap R R₁ f₁), mul_assoc r₁,
        mul_comm invf, IsLocalization.Away.mul_invSelf, mul_one]
    | add a b ha hb =>
      obtain ⟨ra, rfl⟩ := ha
      obtain ⟨rb, rfl⟩ := hb
      exact ⟨ra + rb, map_add φ₁ ra rb⟩
  have : Module.Projective R₁ M₁ := inferInstance
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property φ₁ LinearMap.id hφ₁_surj
  have hφψ (z : M₁) : φ₁ (ψ z) = z := LinearMap.congr_fun hψ z
  let e : R₁ := 1 - ψ ((1 : R₁) ⊗ₜ[R] x)
  have hφ₁_e : φ₁ e = 0 := by
    rw [map_sub, hφψ]
    change (1 : R₁) • ((1 : R₁) ⊗ₜ[R] x) - (1 : R₁) ⊗ₜ[R] x = 0
    rw [one_smul, sub_self]
  have he_idem : e * (1 - e) = 0 := by
    have h1 : ψ (φ₁ e) = e * ψ ((1 : R₁) ⊗ₜ[R] x) := by
      change ψ (e • ((1 : R₁) ⊗ₜ[R] x)) = _
      rw [_root_.map_smul, smul_eq_mul]
    rw [hφ₁_e, map_zero] at h1
    have h2 : ψ ((1 : R₁) ⊗ₜ[R] x) = 1 - e := by simp [e]
    rw [h2] at h1
    exact h1.symm
  have hf₁_unit_k : IsUnit (algebraMap R p.asIdeal.ResidueField f₁) :=
    isUnit_iff_ne_zero.mpr (by
      rw [Ne, Ideal.algebraMap_residueField_eq_zero]
      exact hf₁)
  let j : R₁ →ₐ[R] p.asIdeal.ResidueField :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId R p.asIdeal.ResidueField) f₁ hf₁_unit_k
  let jM : M₁ →ₗ[R] p.asIdeal.Fiber M :=
    TensorProduct.map j.toLinearMap LinearMap.id
  have hje : j e = 0 := by
    have h0 : jM (φ₁ e) = 0 := by rw [hφ₁_e, map_zero]
    have h1 : jM (φ₁ e) = j e • ((1 : p.asIdeal.ResidueField) ⊗ₜ[R] x) := by
      change jM (e • ((1 : R₁) ⊗ₜ[R] x)) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
      exact TensorProduct.map_tmul j.toLinearMap LinearMap.id e x
    rw [h1] at h0
    exact (smul_eq_zero.mp h0).resolve_right hx_ne
  obtain ⟨⟨a, ⟨fk, hfk⟩⟩, h1e_eq⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers f₁) (1 - e)
  dsimp only at h1e_eq
  obtain ⟨k, rfl⟩ := hfk
  have h1e_mul : (1 - e) * algebraMap R R₁ (f₁ ^ k) = algebraMap R R₁ a := by
    rw [← h1e_eq, mul_comm]
    exact IsLocalization.mk'_spec' R₁ a ⟨f₁ ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers f₁) k⟩
  have ha_not : a ∉ p.asIdeal := by
    intro ha_mem
    have hja : algebraMap R p.asIdeal.ResidueField a = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr ha_mem
    have hj_mul := congrArg j h1e_mul
    rw [map_mul, map_sub, map_one, hje, sub_zero, one_mul, j.commutes, j.commutes, hja,
      map_pow] at hj_mul
    exact (hf₁_unit_k.pow k).ne_zero hj_mul
  refine ⟨f₁ * a, x, p.asIdeal.primeCompl.mul_mem hf₁ ha_not, ?_⟩
  intro R' _ _ hfa_unit
  rw [map_mul] at hfa_unit
  have hf₁_unit : IsUnit (algebraMap R R' f₁) := isUnit_of_mul_isUnit_left hfa_unit
  have ha_unit : IsUnit (algebraMap R R' a) := isUnit_of_mul_isUnit_right hfa_unit
  let g : R₁ →ₐ[R] R' :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId R R') f₁ hf₁_unit
  have hg_unit : IsUnit (g (1 - e)) := by
    have hmul := congrArg g h1e_mul
    rw [map_mul, g.commutes, g.commutes] at hmul
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ ha_unit)
  have hge : g e = 0 := by
    have h0 : g e * g (1 - e) = 0 := by rw [← map_mul, he_idem, map_zero]
    exact (hg_unit.mul_left_eq_zero).mp h0
  have hg_1e : g (1 - e) = 1 := by rw [map_sub, map_one, hge, sub_zero]
  let Φ : R' →ₗ[R'] R' ⊗[R] M := LinearMap.toSpanSingleton R' (R' ⊗[R] M) ((1 : R') ⊗ₜ[R] x)
  let ψR : M →ₗ[R] R' :=
    { toFun := fun m ↦ g (ψ ((1 : R₁) ⊗ₜ[R] m))
      map_add' := fun m₁ m₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun r m ↦ by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          show (algebraMap R R₁ r) ⊗ₜ[R] m = (algebraMap R R₁ r) • ((1 : R₁) ⊗ₜ[R] m) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          _root_.map_smul, smul_eq_mul, map_mul, g.commutes, RingHom.id_apply, Algebra.smul_def] }
  let Ψ : R' ⊗[R] M →ₗ[R'] R' := LinearMap.liftBaseChange R' ψR
  let gM : M₁ →ₗ[R] R' ⊗[R] M := TensorProduct.map g.toLinearMap LinearMap.id
  have hΨΦ : ∀ r' : R', Ψ (Φ r') = r' := fun r' ↦ by
    change Ψ (r' • ((1 : R') ⊗ₜ[R] x)) = r'
    rw [_root_.map_smul, LinearMap.liftBaseChange_tmul, one_smul, smul_eq_mul]
    have hψx : ψR x = 1 := by
      change g (ψ ((1 : R₁) ⊗ₜ[R] x)) = 1
      have : ψ ((1 : R₁) ⊗ₜ[R] x) = 1 - e := by simp [e]
      rw [this, hg_1e]
    rw [hψx, mul_one]
  have hΦΨ : ∀ z : R' ⊗[R] M, Φ (Ψ z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r' m =>
      rw [LinearMap.liftBaseChange_tmul, smul_eq_mul]
      change (r' * g (ψ ((1 : R₁) ⊗ₜ[R] m))) • ((1 : R') ⊗ₜ[R] x) = r' ⊗ₜ[R] m
      have h1 : gM (φ₁ (ψ ((1 : R₁) ⊗ₜ[R] m))) = gM ((1 : R₁) ⊗ₜ[R] m) :=
        congrArg gM (hφψ _)
      have h2 : gM (φ₁ (ψ ((1 : R₁) ⊗ₜ[R] m))) = g (ψ ((1 : R₁) ⊗ₜ[R] m)) ⊗ₜ[R] x := by
        change gM (ψ ((1 : R₁) ⊗ₜ[R] m) • ((1 : R₁) ⊗ₜ[R] x)) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        exact TensorProduct.map_tmul g.toLinearMap LinearMap.id _ x
      have h3 : gM ((1 : R₁) ⊗ₜ[R] m) = (1 : R') ⊗ₜ[R] m :=
        (TensorProduct.map_tmul g.toLinearMap LinearMap.id (1 : R₁) m).trans
          (by rw [AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply])
      rw [h2, h3] at h1
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        show (r' * g (ψ ((1 : R₁) ⊗ₜ[R] m))) ⊗ₜ[R] x =
          r' • (g (ψ ((1 : R₁) ⊗ₜ[R] m)) ⊗ₜ[R] x) by
          rw [TensorProduct.smul_tmul', smul_eq_mul],
        h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hbij : Function.Bijective Φ := Function.bijective_iff_has_inverse.mpr ⟨Ψ, hΨΦ, hΦΨ⟩
  have hΦ_eq : (Φ : R' → R' ⊗[R] M) = fun r' ↦ r' ⊗ₜ[R] x := by
    funext r'
    change r' • ((1 : R') ⊗ₜ[R] x) = r' ⊗ₜ[R] x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rwa [hΦ_eq] at hbij

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

/-- **Reusable Grauert local basis engine**: under two-affine Grauert hypotheses over a reduced
Noetherian ring `R`, if `q ↦ h⁰(X_q, M_q)` is locally constant on `Spec R` and equals `1` at `p`,
then there exist `f ∉ p` and a global section `s ∈ Γ(M, ⊤)` such that after base change to any
`R`-algebra `R'` in which `f` becomes a unit, `r' ↦ r' • g^* s` is a bijection
`R' → Γ(g^* M, ⊤)`. -/
theorem exists_grauert_local_basis_section {R : Type u} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Module.Finite R (Cohomology M 0)] [Module.Finite R (Cohomology M 1)]
    (hlc : IsLocallyConstant fun q : PrimeSpectrum R ↦
      Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj M) 0))
    (p : PrimeSpectrum R)
    (hp1 : Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) = 1) :
    ∃ (f : R) (s : Γ(M, ⊤)), f ∉ p.asIdeal ∧
      ∀ {R' : Type u} [CommRing R'] [Algebra R R'], IsUnit (algebraMap R R' f) →
        ∀ {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R'))] {g : Y ⟶ X},
          IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R R'))) →
          Function.Bijective (fun r' : R' ↦ r' • g.pullbackSections M ⊤ s) := by
  have hlc1 := (isLocallyConstant_finrank_cohomology_zero_fiber_iff_one (R := R) M
    hU hV hInter hUV).mp hlc
  obtain ⟨_, _, _, hproj0⟩ :=
    grauert_flat_and_projective_of_isLocallyConstant_one (R := R) M hU hV hInter hUV hlc1
  let Xp := pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))
  have hp_bij : Function.Bijective (cohomologyBaseChange (R' := p.asIdeal.ResidueField)
      (Y := Xp) (IsPullback.of_hasPullback _ _) M 0) :=
    grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_zero (R := R) M
      hU hV hInter hUV hlc (IsPullback.of_hasPullback _ _)
  have hp_dim : Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 0)) = 1 :=
    (LinearEquiv.ofBijective _ hp_bij).finrank_eq.trans hp1
  obtain ⟨f, x₀, hf_not, htmul_bij⟩ :=
    exists_away_bijective_tmul_of_projective_finrank_one p hp_dim
  refine ⟨f, cohomologyZeroEquiv M x₀, hf_not, ?_⟩
  intro R' _ _ hunit Y _ g H
  have h1 : Function.Bijective (fun r' : R' ↦ r' ⊗ₜ[R] x₀) := htmul_bij hunit
  have h2 : Function.Bijective (cohomologyBaseChange H M 0) :=
    grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_zero (R := R) M
      hU hV hInter hUV hlc H
  have h3 : Function.Bijective
      (cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)) :=
    (cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)).bijective
  have hcomp : Function.Bijective
      ((cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)) ∘
        (cohomologyBaseChange H M 0) ∘ (fun r' : R' ↦ r' ⊗ₜ[R] x₀)) :=
    h3.comp (h2.comp h1)
  have heq : ((cohomologyZeroBaseLinearEquiv R' Y ((Scheme.Modules.pullback g).obj M)) ∘
        (cohomologyBaseChange H M 0) ∘ (fun r' : R' ↦ r' ⊗ₜ[R] x₀)) =
      fun r' : R' ↦ r' • g.pullbackSections M ⊤ (cohomologyZeroEquiv M x₀) := by
    funext r'
    rw [Function.comp_apply, Function.comp_apply, cohomologyBaseChange_tmul,
      LinearEquiv.map_smul, cohomologyZeroBaseLinearEquiv_apply,
      g.cohomologyZeroEquiv_cohomologyPullback]
    exact base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R' Y
      ((Scheme.Modules.pullback g).obj M) r' _
  rwa [heq] at hcomp

end RankOneProjectiveLocalization

/-! ### 2. Unified Curve-Family Seesaw Principle -/

section CurveFamilySeesaw

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

/-- Canonical isomorphism `g^* (𝒪_X) ≅ 𝒪_Y` for `InvertibleSheaf.trivial`. -/
private def pullbackTrivialObjIso {Y X : Scheme.{u}} (g : Y ⟶ X) :
    (Scheme.Modules.pullback g).obj (InvertibleSheaf.trivial X).obj ≅
      (InvertibleSheaf.trivial Y).obj :=
  (Scheme.Modules.pullback g).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
    Scheme.Modules.pullbackObjUnitIso g ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm

/-- On any integral `k`-scheme `X` admitting a finite `k`-morphism to `ℙ¹_k` and a `k`-rational
point, `Γ(X, ⊤)` is a field isomorphic to `k`, `H⁰(X, 𝒪_X)` has dimension `1`, and every nonzero
global section of a degree-`0` invertible sheaf is nowhere vanishing and trivializes the sheaf. -/
theorem curve_fiber_section_dichotomy {k : Type u} [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsIntegral X]
    (π : X ⟶ projectiveLine k) [π.IsOver (Spec (.of k))] [IsFinite π]
    {σ : Spec (.of k) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 ∧
      IsProper (X ↘ Spec (.of k)) ∧ RelativeDimensionLE 1 (X ↘ Spec (.of k)) ∧
      FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) ∧
      FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
      ∀ (L : InvertibleSheaf X),
        (L.eulerDegree k = 0 → ∀ s : Γ(L.obj, ⊤), s ≠ 0 →
          LineBundleClass.mk L = 1 ∧ L.obj.nonvanishingLocus s = ⊤) ∧
        (L.eulerDegree k = 0 →
          (LineBundleClass.mk L = 1 ↔ Module.finrank k (Cohomology L.obj 0) = 1) ∧
          Module.finrank k (Cohomology L.obj 0) ≤ 1) := by
  have hfac : π ≫ (projectiveLine k ↘ Spec (.of k)) = X ↘ Spec (.of k) :=
    (Scheme.Hom.isOver_iff _).mp inferInstance
  have hprop : IsProper (X ↘ Spec (.of k)) := hfac ▸ inferInstance
  have hreldim : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := by
    have : RelativeDimensionLE 0 π := RelativeDimensionLE.of_locallyQuasiFinite π
    have : RelativeDimensionLE 1 (projectiveLine k ↘ Spec (.of k)) :=
      TauCeti.AlgebraicGeometry.relativeDimensionLE_one_of_isCurveOver k (X := projectiveLine k)
    simpa only [zero_add, hfac] using
      RelativeDimensionLE.comp (d := 0) (e := 1) π (projectiveLine k ↘ Spec (.of k))
  let Ftriv : _root_.SheafOfModules X.ringCatSheaf := (InvertibleSheaf.trivial X).obj
  have : (InvertibleSheaf.trivial X).obj.IsQuasicoherent := inferInstanceAs Ftriv.IsQuasicoherent
  have : (InvertibleSheaf.trivial X).obj.IsFiniteType := inferInstanceAs Ftriv.IsFiniteType
  have hfin0 : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    moduleFinite_cohomology_of_isFinite_to_projectiveLine π (InvertibleSheaf.trivial X).obj 0
  have hfin1 : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    moduleFinite_cohomology_of_isFinite_to_projectiveLine π (InvertibleSheaf.trivial X).obj 1
  have happ_bij : Function.Bijective (X ↘ Spec (.of k)).appTop :=
    TauCeti.AlgebraicGeometry.appTop_bijective_of_section hσ
  let eTop : k ≃+* Γ(X, ⊤) :=
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.trans
      (RingEquiv.ofBijective (X ↘ Spec (.of k)).appTop.hom happ_bij)
  let : Algebra k Γ(X, ⊤) := ((X.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let eLin : k ≃ₗ[k] Γ(X, ⊤) :=
    { toFun := eTop
      invFun := eTop.symm
      left_inv := eTop.left_inv
      right_inv := eTop.right_inv
      map_add' := eTop.map_add
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, eTop, RingEquiv.trans_apply,
          RingEquiv.ofBijective_apply]
        change (X ↘ Spec (.of k)).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) * _ =
          ((X.baseRingToStructurePresheaf k).app (op ⊤)).hom c * _
        rw [Scheme.baseRingToStructurePresheaf_app_top]
        change _ = Scheme.Modules.baseRingToGlobalSections k X c * _
        rw [Scheme.Modules.baseRingToGlobalSections_apply] }
  have hdim_O : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 := by
    let e0 := ((trivialCohomologyBaseLinearEquiv k X 0).trans
      ((cohomologyZeroBaseLinearEquiv k X (SheafOfModules.unit X.ringCatSheaf)).trans
        (structureSheafSectionsBaseLinearEquiv k X))).trans eLin.symm
    exact e0.finrank_eq.trans (Module.finrank_self k)
  refine ⟨hdim_O, hprop, hreldim, hfin0, hfin1, fun L ↦ ?_⟩
  have hpart1 : L.eulerDegree k = 0 → ∀ s : Γ(L.obj, ⊤), s ≠ 0 →
      LineBundleClass.mk L = 1 ∧ L.obj.nonvanishingLocus s = ⊤ := by
    intro hdeg s hs
    have htriv : LineBundleClass.mk L = 1 :=
      (L.eulerDegree_eq_zero_iff_of_ne_zero k s hs).mp hdeg
    obtain ⟨Φ, hΦ⟩ := LineBundleClass.exists_linearEquiv_basicOpen_eq_nonvanishingLocus htriv
    have hΦs_ne : Φ s ≠ 0 := fun h0 ↦ hs (Φ.injective (h0.trans (map_zero Φ).symm))
    have hΦs_unit : IsUnit (Φ s) := by
      have hne_k : eTop.symm (Φ s) ≠ 0 := fun h0 ↦
        hΦs_ne (eTop.symm.injective (h0.trans (map_zero eTop.symm).symm))
      simpa only [RingEquiv.apply_symm_apply] using (isUnit_iff_ne_zero.mpr hne_k).map eTop
    refine ⟨htriv, ?_⟩
    rw [← hΦ s, X.basicOpen_of_isUnit hΦs_unit]
  refine ⟨hpart1, fun hdeg ↦ ?_⟩
  have hdim_of_one : LineBundleClass.mk L = 1 → Module.finrank k (Cohomology L.obj 0) = 1 := by
    intro hone
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_one_iff.mp hone
    exact (Scheme.Modules.finrank_cohomology_congr k
      (eL ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm) 0).trans hdim_O
  constructor
  · refine ⟨hdim_of_one, fun hdim1 ↦ ?_⟩
    have hnt : Nontrivial (Cohomology L.obj 0) :=
      Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : Cohomology L.obj 0)
    have hs : cohomologyZeroEquiv L.obj x ≠ 0 :=
      fun h0 ↦ hx ((cohomologyZeroEquiv L.obj).injective (h0.trans (map_zero _).symm))
    exact (hpart1 hdeg _ hs).1
  · by_cases hone : LineBundleClass.mk L = 1
    · exact le_of_eq (hdim_of_one hone)
    · have hsub : Subsingleton (Cohomology L.obj 0) := by
        refine ⟨fun a b ↦ ?_⟩
        suffices h0 : ∀ x : Cohomology L.obj 0, x = 0 by rw [h0 a, h0 b]
        intro x
        by_contra hx
        have hs : cohomologyZeroEquiv L.obj x ≠ 0 :=
          fun h0 ↦ hx ((cohomologyZeroEquiv L.obj).injective (h0.trans (map_zero _).symm))
        exact hone (hpart1 hdeg _ hs).1
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le 1

/-- Canonical isomorphism between `f.fiber q` and the explicit residue-field pullback
`X ×_{Spec R} Spec κ(q)` over an affine base `Spec R`. -/
def fiberIsoSpecResidueField {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (q : PrimeSpectrum R) :
    f.fiber q ≅
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) := by
  let q' : Spec (.of R) := q
  let e : Spec ((Spec (.of R)).residueField q') ≅ Spec (.of q.asIdeal.ResidueField) :=
    Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of R) q').symm.op
  have hw : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)) =
      (Spec (.of R)).fromSpecResidueField q' := by
    change Spec.map (Scheme.Spec.residueFieldIso (.of R) q').inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)) = _
    exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) q'
  have hpb : IsPullback (f.fiberι q') (f.fiberToSpecResidueField q' ≫ e.hom) f
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) := by
    refine (IsPullback.of_hasPullback f ((Spec (.of R)).fromSpecResidueField q')).of_iso
      (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ (by simp) ?_
    · change pullback.fst _ _ ≫ 𝟙 X = 𝟙 _ ≫ f.fiberι q'
      rw [Category.comp_id, Category.id_comp]; rfl
    · change pullback.snd _ _ ≫ e.hom = 𝟙 _ ≫ f.fiberToSpecResidueField q' ≫ e.hom
      rw [Category.id_comp]; rfl
    · rw [Iso.refl_hom, Category.comp_id, hw]
  exact hpb.isoPullback

lemma fiberIsoSpecResidueField_hom_fst {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (q : PrimeSpectrum R) :
    (fiberIsoSpecResidueField f q).hom ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) =
      f.fiberι q :=
  IsPullback.isoPullback_hom_fst _

/-- Transport integrality from `f.fiber q` to the explicit residue-field pullback. -/
private lemma isIntegral_pullback_residueField {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {q : PrimeSpectrum R} (hq : IsIntegral (f.fiber q)) :
    IsIntegral (pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))) :=
  IsIntegral.of_isIso (fiberIsoSpecResidueField f q).hom

/-- Helper constructing the fibrewise finite map to `ℙ¹_{κ(q)}` and rational point from a finite
`Spec R`-morphism `πR : X ⟶ projectiveLine R` and a section `σ : Spec R ⟶ X`. -/
private lemma fiber_finite_to_projectiveLine_and_section {R : Type u} [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (q : PrimeSpectrum R) :
    let Xq := pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
    ∃ (πq : Xq ⟶ projectiveLine q.asIdeal.ResidueField)
      (σq : Spec (.of q.asIdeal.ResidueField) ⟶ Xq),
      πq ≫ (projectiveLine q.asIdeal.ResidueField ↘ Spec (.of q.asIdeal.ResidueField)) =
        (Xq ↘ Spec (.of q.asIdeal.ResidueField)) ∧
      IsFinite πq ∧
      σq ≫ (Xq ↘ Spec (.of q.asIdeal.ResidueField)) = 𝟙 _ := by
  intro Xq
  let kq := q.asIdeal.ResidueField
  have hP := projectiveLine.isPullback_baseChangeProjection R kq
  have hπR_over : πR ≫ (projectiveLine R ↘ Spec (.of R)) = X ↘ Spec (.of R) :=
    (Scheme.Hom.isOver_iff _).mp inferInstance
  have hw : (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R kq))) ≫
      πR) ≫ (projectiveLine R ↘ Spec (.of R)) =
      (Xq ↘ Spec (.of kq)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R kq)) := by
    rw [Category.assoc, hπR_over]
    exact pullback.condition
  let πq : Xq ⟶ projectiveLine kq := hP.lift _ (Xq ↘ Spec (.of kq)) hw
  have hπq_fst : πq ≫ projectiveLine.baseChangeProjection R kq =
      pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R kq))) ≫ πR :=
    hP.lift_fst _ _ hw
  have hπq_snd : πq ≫ (projectiveLine kq ↘ Spec (.of kq)) = Xq ↘ Spec (.of kq) :=
    hP.lift_snd _ _ hw
  have houter : IsPullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R kq))))
      (πq ≫ (projectiveLine kq ↘ Spec (.of kq)))
      (πR ≫ (projectiveLine R ↘ Spec (.of R)))
      (Spec.map (CommRingCat.ofHom (algebraMap R kq))) := by
    rw [hπq_snd, hπR_over]
    exact IsPullback.of_hasPullback _ _
  have hpb_πq : IsPullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R kq))))
      πq πR (projectiveLine.baseChangeProjection R kq) :=
    houter.of_bot hπq_fst.symm hP
  have hfin_q : IsFinite πq := MorphismProperty.of_isPullback hpb_πq ‹IsFinite πR›
  let σq : Spec (.of kq) ⟶ Xq :=
    pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R kq)) ≫ σ) (𝟙 _) (by
      rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  refine ⟨πq, σq, hπq_snd, hfin_q, ?_⟩
  exact pullback.lift_snd _ _ _

/-- **Structure-sheaf preservation on an affine curve family**: for a flat reduced Noetherian
`Spec R`-curve family `X ⟶ Spec R` with a finite projection to `ℙ¹_R`, a section `σ`, and integral
fibres, `(X ↘ Spec R).app ⊤` is an isomorphism. -/
theorem isIso_appTop_of_curveFamily_spec {R : Type u} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Flat (X ↘ Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (hInt : ∀ q : PrimeSpectrum R, IsIntegral ((X ↘ Spec (.of R)).fiber q)) :
    IsIso (X ↘ Spec (.of R)).appTop := by
  obtain ⟨U, V, hU, hV, hInter, hUV, _, _, _, _, _⟩ :=
    exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πR (InvertibleSheaf.trivial X).obj
  have hh0_one (q : PrimeSpectrum R) :
      Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj
          (InvertibleSheaf.trivial X).obj) 0) = 1 := by
    have := isIntegral_pullback_residueField (X ↘ Spec (.of R)) (hInt q)
    obtain ⟨πq, σq, hπq_over, hfin_q, hσq⟩ :=
      fiber_finite_to_projectiveLine_and_section πR hσ q
    have : πq.IsOver (Spec (.of q.asIdeal.ResidueField)) := ⟨hπq_over⟩
    have hdim := (curve_fiber_section_dichotomy πq hσq).1
    exact (Scheme.Modules.finrank_cohomology_congr q.asIdeal.ResidueField
      (pullbackTrivialObjIso _) 0).trans hdim
  have hlc : IsLocallyConstant (fun q : PrimeSpectrum R ↦
      Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj
          (InvertibleSheaf.trivial X).obj) 0)) := by
    rw [show (fun q : PrimeSpectrum R ↦ _) = fun _ ↦ 1 from funext hh0_one]
    exact IsLocallyConstant.const 1
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let eTop : Cohomology (InvertibleSheaf.trivial X).obj 0 ≃ₗ[R] Γ(X, ⊤) :=
    (trivialCohomologyBaseLinearEquiv R X 0).trans
      ((cohomologyZeroBaseLinearEquiv R X (SheafOfModules.unit X.ringCatSheaf)).trans
        (structureSheafSectionsBaseLinearEquiv R X))
  have : Module.Finite R Γ(X, ⊤) := Module.Finite.equiv eTop
  let φ : R →ₗ[R] Γ(X, ⊤) :=
    { toFun := fun r ↦ ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom r
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul]
        rfl }
  let ret : Γ(X, ⊤) →ₗ[R] R :=
    { toFun := fun g ↦ (Scheme.ΓSpecIso (.of R)).hom.hom (σ.appTop.hom g)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun r a ↦ by
        have hret_φ (c : R) :
            (Scheme.ΓSpecIso (.of R)).hom.hom (σ.appTop.hom (φ c)) = c := by
          have h1 : σ.appTop.hom ((X ↘ Spec (.of R)).appTop.hom
              ((Scheme.ΓSpecIso (.of R)).inv.hom c)) = (Scheme.ΓSpecIso (.of R)).inv.hom c := by
            have := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hσ)
              ((Scheme.ΓSpecIso (.of R)).inv.hom c)
            simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply,
              CommRingCat.id_apply] using this
          change (Scheme.ΓSpecIso (.of R)).hom.hom (σ.appTop.hom
            (((X.baseRingToStructurePresheaf R).app (op ⊤)).hom c)) = c
          rw [Scheme.baseRingToStructurePresheaf_app_top]
          change (Scheme.ΓSpecIso (.of R)).hom.hom (σ.appTop.hom
            (Scheme.Modules.baseRingToGlobalSections R X c)) = c
          rw [Scheme.Modules.baseRingToGlobalSections_apply, h1]
          exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id c
        simp only [RingHom.id_apply, smul_eq_mul]
        change (Scheme.ΓSpecIso (.of R)).hom.hom (σ.appTop.hom (φ r * a)) = _
        rw [map_mul, map_mul, hret_φ r] }
  have hret_φ : ∀ r : R, ret (φ r) = r := fun r ↦ by
    have h1 := _root_.map_smul ret r (1 : Γ(X, ⊤))
    have hφ1 : φ 1 = 1 := map_one ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom
    have hret1 : ret 1 = 1 := by
      change (Scheme.ΓSpecIso (.of R)).hom.hom (σ.appTop.hom 1) = 1
      rw [map_one, map_one]
    have hφr : φ r = r • (1 : Γ(X, ⊤)) := by
      rw [← hφ1, ← _root_.map_smul φ r 1, smul_eq_mul, mul_one]
    rw [hφr, h1, hret1, smul_eq_mul, mul_one]
  let K := LinearMap.ker ret
  let eSplit : Γ(X, ⊤) ≃ₗ[R] R × K :=
    { toFun := fun g ↦ (ret g, ⟨g - φ (ret g), by
        rw [LinearMap.mem_ker, map_sub, hret_φ, sub_self]⟩)
      invFun := fun p ↦ φ p.1 + p.2.1
      left_inv := fun g ↦ by simp
      right_inv := fun ⟨r, ⟨k, hk⟩⟩ ↦ by
        ext
        · simp [hret_φ, LinearMap.mem_ker.mp hk]
        · simp [hret_φ, LinearMap.mem_ker.mp hk]
      map_add' := fun a b ↦ by
        ext
        · exact map_add ret a b
        · simp [sub_add_sub_comm]
      map_smul' := fun r a ↦ by
        ext
        · exact _root_.map_smul ret r a
        · change r • a - φ (ret (r • a)) = r • (a - φ (ret a))
          rw [_root_.map_smul ret, _root_.map_smul φ, smul_sub] }
  have : Module.Finite R K :=
    Module.Finite.of_surjective
      ((LinearMap.snd R R K).comp eSplit.toLinearMap)
      (Prod.snd_surjective.comp eSplit.surjective)
  have hsub_K : Subsingleton K := by
    refine subsingleton_of_forall_subsingleton_fiber (R := R) fun q ↦ ?_
    let Xq := pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
    have hbij_q : Function.Bijective (cohomologyBaseChange (R' := q.asIdeal.ResidueField)
        (Y := Xq) (IsPullback.of_hasPullback _ _) (InvertibleSheaf.trivial X).obj 0) :=
      grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_zero (R := R)
        (InvertibleSheaf.trivial X).obj hU hV hInter hUV hlc (IsPullback.of_hasPullback _ _)
    let eFibΓ : q.asIdeal.Fiber Γ(X, ⊤) ≃ₗ[q.asIdeal.ResidueField]
        Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj
          (InvertibleSheaf.trivial X).obj) 0 :=
      (LinearEquiv.baseChange R q.asIdeal.ResidueField _ _ eTop.symm).trans
        (LinearEquiv.ofBijective _ hbij_q)
    have hdim_Γ : Module.finrank q.asIdeal.ResidueField (q.asIdeal.Fiber Γ(X, ⊤)) = 1 :=
      eFibΓ.finrank_eq.trans (hh0_one q)
    let eFibSplit : q.asIdeal.Fiber Γ(X, ⊤) ≃ₗ[q.asIdeal.ResidueField]
        q.asIdeal.ResidueField × q.asIdeal.Fiber K :=
      (LinearEquiv.baseChange R q.asIdeal.ResidueField _ _ eSplit).trans
        ((TensorProduct.prodRight R q.asIdeal.ResidueField q.asIdeal.ResidueField R K).trans
          (LinearEquiv.prodCongr
            (TensorProduct.AlgebraTensorModule.rid R q.asIdeal.ResidueField q.asIdeal.ResidueField)
            (LinearEquiv.refl _ _)))
    have hfin_prod : FiniteDimensional q.asIdeal.ResidueField
        (q.asIdeal.ResidueField × q.asIdeal.Fiber K) :=
      Module.Finite.equiv eFibSplit
    have hfin_K : FiniteDimensional q.asIdeal.ResidueField (q.asIdeal.Fiber K) :=
      Module.Finite.of_surjective
        (LinearMap.snd q.asIdeal.ResidueField q.asIdeal.ResidueField (q.asIdeal.Fiber K))
        Prod.snd_surjective
    have : Module.Free q.asIdeal.ResidueField (q.asIdeal.Fiber K) :=
      Module.Free.of_divisionRing _ _
    have hsum := eFibSplit.finrank_eq.symm.trans hdim_Γ
    rw [Module.finrank_prod, Module.finrank_self] at hsum
    have hdimK : Module.finrank q.asIdeal.ResidueField (q.asIdeal.Fiber K) = 0 := by omega
    exact (Module.finrank_eq_zero_iff_of_free q.asIdeal.ResidueField (q.asIdeal.Fiber K)).mp hdimK
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ by simpa only [hret_φ] using congrArg ret hab, fun g ↦ ⟨ret g, ?_⟩⟩
    have hk : (⟨g - φ (ret g), by rw [LinearMap.mem_ker, map_sub, hret_φ, sub_self]⟩ : K) = 0 :=
      Subsingleton.elim _ _
    exact (sub_eq_zero.mp (congrArg Subtype.val hk)).symm
  rw [ConcreteCategory.isIso_iff_bijective]
  have heq : ((X ↘ Spec (.of R)).appTop : Γ(Spec (.of R), ⊤) → Γ(X, ⊤)) =
      (φ : R → Γ(X, ⊤)) ∘ (Scheme.ΓSpecIso (.of R)).hom := by
    funext a
    change (X ↘ Spec (.of R)).appTop.hom a =
      ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom ((Scheme.ΓSpecIso (.of R)).hom.hom a)
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    change (X ↘ Spec (.of R)).appTop.hom a =
      Scheme.Modules.baseRingToGlobalSections R X ((Scheme.ΓSpecIso (.of R)).hom.hom a)
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change (X ↘ Spec (.of R)).appTop.hom a =
      (X ↘ Spec (.of R)).appTop.hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom ((Scheme.ΓSpecIso (.of R)).hom.hom a))
    have hΓ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id a
    change (Scheme.ΓSpecIso (.of R)).inv.hom ((Scheme.ΓSpecIso (.of R)).hom.hom a) = a at hΓ
    rw [hΓ]
  rw [heq]
  exact hφ_bij.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom)

/-- Local constancy of fibrewise Euler degree on an affine curve family. -/
private lemma isLocallyConstant_eulerDegree_of_curveFamily_spec {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Flat (X ↘ Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (hInt : ∀ q : PrimeSpectrum R, IsIntegral ((X ↘ Spec (.of R)).fiber q))
    (M : InvertibleSheaf X) :
    IsLocallyConstant (fun q : PrimeSpectrum R ↦
      ((InvertibleSheaf.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj M).eulerDegree
        q.asIdeal.ResidueField) := by
  obtain ⟨U, V, hU, hV, hInter, hUV, _, _, _, _, _⟩ :=
    exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πR M.obj
  obtain ⟨U₀, V₀, hU₀, hV₀, hInter₀, hUV₀, _, _, _, _, _⟩ :=
    exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πR (InvertibleSheaf.trivial X).obj
  let p_q (q : PrimeSpectrum R) := pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
  have hlcM := isLocallyConstant_finrank_cohomology_zero_sub_one_fiber (R := R) M.obj
    hU hV hInter hUV
  have hlcO := isLocallyConstant_finrank_cohomology_zero_sub_one_fiber (R := R)
    (InvertibleSheaf.trivial X).obj hU₀ hV₀ hInter₀ hUV₀
  have heq : (fun q : PrimeSpectrum R ↦
      ((InvertibleSheaf.pullback (p_q q)).obj M).eulerDegree q.asIdeal.ResidueField) =
      fun q : PrimeSpectrum R ↦
        ((Module.finrank q.asIdeal.ResidueField
            (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0) : ℤ) -
          Module.finrank q.asIdeal.ResidueField
            (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 1)) -
        ((Module.finrank q.asIdeal.ResidueField
            (Cohomology ((Scheme.Modules.pullback (p_q q)).obj
              (InvertibleSheaf.trivial X).obj) 0) : ℤ) -
          Module.finrank q.asIdeal.ResidueField
            (Cohomology ((Scheme.Modules.pullback (p_q q)).obj
              (InvertibleSheaf.trivial X).obj) 1)) := by
    funext q
    have := isIntegral_pullback_residueField (X ↘ Spec (.of R)) (hInt q)
    obtain ⟨πq, σq, hπq_over, hfin_q, hσq⟩ :=
      fiber_finite_to_projectiveLine_and_section πR hσ q
    have : πq.IsOver (Spec (.of q.asIdeal.ResidueField)) := ⟨hπq_over⟩
    have ⟨_, _, _, _, _, _⟩ := curve_fiber_section_dichotomy πq hσq
    have hsub := ((InvertibleSheaf.pullback (p_q q)).obj M).eulerDegree_eq_finrank_sub
      q.asIdeal.ResidueField
    have h0O := Scheme.Modules.finrank_cohomology_congr q.asIdeal.ResidueField
      (pullbackTrivialObjIso (p_q q)) 0
    have h1O := Scheme.Modules.finrank_cohomology_congr q.asIdeal.ResidueField
      (pullbackTrivialObjIso (p_q q)) 1
    rw [hsub, InvertibleSheaf.pullback_obj_obj, ← h0O, ← h1O]
  rw [heq]
  exact hlcM.sub hlcO

/-- **Closedness of the fibrewise-trivial locus on an affine curve family.** -/
theorem isClosed_trivialFiberLocus_of_curveFamily_spec {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Flat (X ↘ Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (hInt : ∀ q : PrimeSpectrum R, IsIntegral ((X ↘ Spec (.of R)).fiber q))
    (ℒ : LineBundleClass X) :
    IsClosed {q : PrimeSpectrum R |
      LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) ℒ = 1} := by
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective ℒ
  obtain ⟨U, V, hU, hV, hInter, hUV, _, _, _, _, _⟩ :=
    exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πR M.obj
  let p_q (q : PrimeSpectrum R) := pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
  let Mq (q : PrimeSpectrum R) : InvertibleSheaf _ := (InvertibleSheaf.pullback (p_q q)).obj M
  have hdeg_lc := isLocallyConstant_eulerDegree_of_curveFamily_spec πR hσ hInt M
  have hS_deg0 : IsClosed {q : PrimeSpectrum R | (Mq q).eulerDegree q.asIdeal.ResidueField = 0} :=
    hdeg_lc.isClopen_fiber 0 |>.isClosed
  have husc := upperSemicontinuous_finrank_cohomology_zero_fiber (R := R) M.obj hU hV hInter hUV
  have hS_h0 : IsClosed {q : PrimeSpectrum R |
      1 ≤ Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0)} :=
    husc.isClosed_preimage 1
  have hset_eq : {q : PrimeSpectrum R |
      LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) (LineBundleClass.mk M) = 1} =
      {q : PrimeSpectrum R | (Mq q).eulerDegree q.asIdeal.ResidueField = 0} ∩
      {q : PrimeSpectrum R |
        1 ≤ Module.finrank q.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0)} := by
    ext q
    have htriv_iff :
        LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) (LineBundleClass.mk M) = 1 ↔
          LineBundleClass.mk (Mq q) = 1 := by
      have hf := fiberIsoSpecResidueField_hom_fst (X ↘ Spec (.of R)) q
      have hcomp : LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) (LineBundleClass.mk M) =
          LineBundleClass.pullback (fiberIsoSpecResidueField (X ↘ Spec (.of R)) q).hom
            (LineBundleClass.mk (Mq q)) := by
        rw [← hf, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk]
      rw [hcomp, ← LineBundleClass.pullbackMulEquiv_apply]
      exact (LineBundleClass.pullbackMulEquiv
        (fiberIsoSpecResidueField (X ↘ Spec (.of R)) q)).map_eq_one_iff
    have := isIntegral_pullback_residueField (X ↘ Spec (.of R)) (hInt q)
    obtain ⟨πq, σq, hπq_over, hfin_q, hσq⟩ :=
      fiber_finite_to_projectiveLine_and_section πR hσ q
    have : πq.IsOver (Spec (.of q.asIdeal.ResidueField)) := ⟨hπq_over⟩
    have ⟨_, _, _, _, _, hdich⟩ := curve_fiber_section_dichotomy πq hσq
    change LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) (LineBundleClass.mk M) = 1 ↔
      (Mq q).eulerDegree q.asIdeal.ResidueField = 0 ∧
      1 ≤ Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0)
    rw [htriv_iff]
    constructor
    · intro h1
      have hdeg0 : (Mq q).eulerDegree q.asIdeal.ResidueField = 0 := by
        rw [← LineBundleClass.eulerDegree_mk, h1, LineBundleClass.eulerDegree_one]
      have hdim1 := ((hdich (Mq q)).2 hdeg0).1.mp h1
      change Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0) = 1 at hdim1
      exact ⟨hdeg0, le_of_eq hdim1.symm⟩
    · rintro ⟨hdeg0, hge1⟩
      have hle1 := ((hdich (Mq q)).2 hdeg0).2
      change Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0) ≤ 1 at hle1
      have hdim1 : Module.finrank q.asIdeal.ResidueField (Cohomology (Mq q).obj 0) = 1 := by
        change Module.finrank q.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0) = 1
        omega
      exact ((hdich (Mq q)).2 hdeg0).1.mpr hdim1
  rw [hset_eq]
  exact hS_deg0.inter hS_h0

/-- Helper computing `h⁰ = 1` and nowhere-vanishing of nonzero fibre sections for an invertible
sheaf trivial on the fibre over `q`. -/
private lemma fiber_h0_one_and_nonvanishing_of_triv {R : Type u} [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (M : InvertibleSheaf X) (q : PrimeSpectrum R)
    (hIntq : IsIntegral ((X ↘ Spec (.of R)).fiber q))
    (htrivq : LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) (LineBundleClass.mk M) = 1) :
    let p_q := pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
    Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback p_q).obj M.obj) 0) = 1 ∧
      ∀ s : Γ(M.obj, ⊤), p_q.pullbackSections M.obj ⊤ s ≠ 0 →
        ((Scheme.Modules.pullback p_q).obj M.obj).nonvanishingLocus
          (p_q.pullbackSections M.obj ⊤ s) = ⊤ := by
  intro p_q
  let Mq : InvertibleSheaf _ := (InvertibleSheaf.pullback p_q).obj M
  have hMq_one : LineBundleClass.mk Mq = 1 := by
    have hf := fiberIsoSpecResidueField_hom_fst (X ↘ Spec (.of R)) q
    have hcomp : LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) (LineBundleClass.mk M) =
        LineBundleClass.pullback (fiberIsoSpecResidueField (X ↘ Spec (.of R)) q).hom
          (LineBundleClass.mk Mq) := by
      rw [← hf, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk]
    rw [hcomp, ← LineBundleClass.pullbackMulEquiv_apply] at htrivq
    exact ((LineBundleClass.pullbackMulEquiv
      (fiberIsoSpecResidueField (X ↘ Spec (.of R)) q)).map_eq_one_iff).mp htrivq
  have := isIntegral_pullback_residueField (X ↘ Spec (.of R)) hIntq
  obtain ⟨πq, σq, hπq_over, hfin_q, hσq⟩ :=
    fiber_finite_to_projectiveLine_and_section πR hσ q
  have : πq.IsOver (Spec (.of q.asIdeal.ResidueField)) := ⟨hπq_over⟩
  have ⟨_, _, _, _, _, hdich⟩ := curve_fiber_section_dichotomy πq hσq
  have hdeg0 : Mq.eulerDegree q.asIdeal.ResidueField = 0 := by
    rw [← LineBundleClass.eulerDegree_mk, hMq_one, LineBundleClass.eulerDegree_one]
  refine ⟨((hdich Mq).2 hdeg0).1.mp hMq_one, fun s hs ↦ ((hdich Mq).1 hdeg0 _ hs).2⟩

/-- **Local triviality on an affine curve family**: if a line bundle on `X ⟶ Spec R` is trivial on
every scheme-theoretic fibre, then every `p : Spec R` has a basic open neighbourhood `D(f)` over
which the line bundle is trivial. -/
theorem seesaw_local_trivial_of_curveFamily_spec {R : Type u} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Flat (X ↘ Spec (.of R))]
    (πR : X ⟶ projectiveLine R) [πR.IsOver (Spec (.of R))] [IsFinite πR]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (hInt : ∀ q : PrimeSpectrum R, IsIntegral ((X ↘ Spec (.of R)).fiber q))
    (ℒ : LineBundleClass X)
    (htriv : ∀ q : PrimeSpectrum R,
      LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι q) ℒ = 1)
    (p : PrimeSpectrum R) :
    ∃ (f : R), f ∉ p.asIdeal ∧
      LineBundleClass.pullback ((X ↘ Spec (.of R)) ⁻¹ᵁ PrimeSpectrum.basicOpen f).ι ℒ = 1 := by
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective ℒ
  obtain ⟨U, V, hU, hV, hInter, hUV, _, _, _, _, _⟩ :=
    exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πR M.obj
  let p_q (q : PrimeSpectrum R) := pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
  have hfib (q : PrimeSpectrum R) :=
    fiber_h0_one_and_nonvanishing_of_triv πR hσ M q (hInt q) (htriv q)
  have hlc : IsLocallyConstant (fun q : PrimeSpectrum R ↦
      Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (p_q q)).obj M.obj) 0)) := by
    rw [show (fun q : PrimeSpectrum R ↦ _) = fun _ ↦ 1 from funext fun q ↦ (hfib q).1]
    exact IsLocallyConstant.const 1
  obtain ⟨f, s, hf_not, hbasis⟩ :=
    exists_grauert_local_basis_section M.obj hU hV hInter hUV hlc p (hfib p).1
  refine ⟨f, hf_not, ?_⟩
  let W : X.Opens := (X ↘ Spec (.of R)) ⁻¹ᵁ PrimeSpectrum.basicOpen f
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top]
  refine ⟨W.ι.pullbackSections M.obj ⊤ s, ?_⟩
  change ((Scheme.Modules.pullback W.ι).obj M.obj).nonvanishingLocus
    (W.ι.pullbackSections M.obj ⊤ s) = ⊤
  rw [Scheme.Modules.nonvanishingLocus_pullbackSections_top W.ι M.obj s]
  ext x
  refine ⟨fun _ ↦ Opens.mem_top x, fun _ ↦ ?_⟩
  change W.ι x ∈ M.obj.nonvanishingLocus s
  let q : PrimeSpectrum R := (X ↘ Spec (.of R)) (W.ι x)
  have hfq : f ∉ q.asIdeal := x.2
  have hunit_q : IsUnit (algebraMap R q.asIdeal.ResidueField f) :=
    isUnit_iff_ne_zero.mpr (by rw [Ne, Ideal.algebraMap_residueField_eq_zero]; exact hfq)
  let Xq := pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
  have hbij_q := hbasis (R' := q.asIdeal.ResidueField) hunit_q (Y := Xq)
    (IsPullback.of_hasPullback _ _)
  have hsq_ne : (p_q q).pullbackSections M.obj ⊤ s ≠ 0 := by
    intro h0
    have h10 : (1 : q.asIdeal.ResidueField) = 0 := hbij_q.1 (by
      dsimp only [p_q] at h0 ⊢
      rw [h0, smul_zero, smul_zero])
    exact one_ne_zero h10
  have hnv : ((Scheme.Modules.pullback (p_q q)).obj M.obj).nonvanishingLocus
      ((p_q q).pullbackSections M.obj ⊤ s) = ⊤ :=
    (hfib q).2 s hsq_ne
  rw [Scheme.Modules.nonvanishingLocus_pullbackSections_top (p_q q) M.obj s] at hnv
  let y : Xq :=
    (fiberIsoSpecResidueField (X ↘ Spec (.of R)) q).hom ((X ↘ Spec (.of R)).asFiber (W.ι x))
  have hy_eq : p_q q y = W.ι x := by
    change ((fiberIsoSpecResidueField (X ↘ Spec (.of R)) q).hom ≫ p_q q)
      ((X ↘ Spec (.of R)).asFiber (W.ι x)) = W.ι x
    rw [fiberIsoSpecResidueField_hom_fst, Scheme.Hom.fiberι_asFiber]
  have hy_mem : y ∈ p_q q ⁻¹ᵁ M.obj.nonvanishingLocus s := hnv.symm ▸ Opens.mem_top y
  change p_q q y ∈ M.obj.nonvanishingLocus s at hy_mem
  rwa [hy_eq] at hy_mem

/-- Helper transferring fibre data of `p : 𝒞 ⟶ T` over an affine open `V : T.affineOpens` to
the `Spec Γ(T, V)`-scheme `(p ⁻¹ᵁ V.1 : Scheme)`. -/
private def fiberIsoRestrictAffine {𝒞 T : Scheme.{u}} (p : 𝒞 ⟶ T) (V : T.affineOpens)
    (q : PrimeSpectrum Γ(T, V.1)) :
    let pV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ Spec (.of Γ(T, V.1)) := (p ∣_ V.1) ≫ V.2.isoSpec.hom
    pV.fiber q ≅ p.fiber (V.2.fromSpec q) := by
  intro pV
  let q' : Spec Γ(T, V.1) := q
  have : IsOpenImmersion V.2.fromSpec := by
    rw [← V.2.isoSpec_inv_ι]
    infer_instance
  let e_res : T.residueField (V.2.fromSpec q') ≅ (Spec Γ(T, V.1)).residueField q' :=
    asIso (V.2.fromSpec.residueFieldMap q')
  let e_spec : Spec ((Spec Γ(T, V.1)).residueField q') ≅
      Spec (T.residueField (V.2.fromSpec q')) :=
    Scheme.Spec.mapIso e_res.op
  have hfac_t : e_spec.hom ≫ T.fromSpecResidueField (V.2.fromSpec q') =
      (Spec Γ(T, V.1)).fromSpecResidueField q' ≫ V.2.fromSpec := by
    change Spec.map (V.2.fromSpec.residueFieldMap q') ≫
        T.fromSpecResidueField (V.2.fromSpec q') =
      (Spec Γ(T, V.1)).fromSpecResidueField q' ≫ V.2.fromSpec
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField V.2.fromSpec q'
  have hpbV : IsPullback (p ⁻¹ᵁ V.1).ι pV p V.2.fromSpec := by
    rw [← V.2.isoSpec_inv_ι]
    exact (isPullback_morphismRestrict p V.1).flip.of_iso (Iso.refl _) (Iso.refl _)
      V.2.isoSpec (Iso.refl _) (by simp) (by simp [pV]) (by simp) (by simp)
  have hpaste := (IsPullback.of_hasPullback pV
    ((Spec Γ(T, V.1)).fromSpecResidueField q)).paste_horiz hpbV
  have hpaste' : IsPullback (pV.fiberι q ≫ (p ⁻¹ᵁ V.1).ι)
      (pV.fiberToSpecResidueField q ≫ e_spec.hom) p
      (T.fromSpecResidueField (V.2.fromSpec q)) := by
    refine hpaste.of_iso (Iso.refl _) (Iso.refl _) e_spec (Iso.refl _) ?_ ?_ (by simp) ?_
    · change pullback.fst _ _ ≫ (p ⁻¹ᵁ V.1).ι = 𝟙 _ ≫ pV.fiberι q ≫ (p ⁻¹ᵁ V.1).ι
      rw [Category.id_comp]; rfl
    · change pullback.snd _ _ ≫ e_spec.hom =
        𝟙 _ ≫ pV.fiberToSpecResidueField q ≫ e_spec.hom
      rw [Category.id_comp]; rfl
    · change ((Spec Γ(T, V.1)).fromSpecResidueField q ≫ V.2.fromSpec) ≫ 𝟙 T =
        e_spec.hom ≫ T.fromSpecResidueField (V.2.fromSpec q)
      rw [Category.comp_id, hfac_t]
  exact hpaste'.isoPullback

private lemma fiberIsoRestrictAffine_hom_fst {𝒞 T : Scheme.{u}} (p : 𝒞 ⟶ T) (V : T.affineOpens)
    (q : PrimeSpectrum Γ(T, V.1)) :
    (fiberIsoRestrictAffine p V q).hom ≫ p.fiberι (V.2.fromSpec q) =
      ((p ∣_ V.1) ≫ V.2.isoSpec.hom).fiberι q ≫ (p ⁻¹ᵁ V.1).ι :=
  IsPullback.isoPullback_hom_fst _

/-- Restrict a section `σ : T ⟶ 𝒞` of `p : 𝒞 ⟶ T` to an affine open `V : T.affineOpens`. -/
private def restrictSectionAffine {𝒞 T : Scheme.{u}} (p : 𝒞 ⟶ T) {σ : T ⟶ 𝒞}
    (hσ : σ ≫ p = 𝟙 T) (V : T.affineOpens) :
    Spec (.of Γ(T, V.1)) ⟶ (p ⁻¹ᵁ V.1 : Scheme.{u}) :=
  V.2.isoSpec.inv ≫ IsOpenImmersion.lift (p ⁻¹ᵁ V.1).ι (V.1.ι ≫ σ) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change p (σ (V.1.ι x)) ∈ V.1
    have hx : p (σ (V.1.ι x)) = V.1.ι x := by
      have h1 := congrArg (fun g : T ⟶ T ↦ g (V.1.ι x)) hσ
      simpa only [Scheme.Hom.comp_apply, Scheme.Hom.id_base, TopCat.hom_id,
        ContinuousMap.id_apply] using h1
    exact hx.symm ▸ x.2)

private lemma restrictSectionAffine_comp {𝒞 T : Scheme.{u}} (p : 𝒞 ⟶ T) {σ : T ⟶ 𝒞}
    (hσ : σ ≫ p = 𝟙 T) (V : T.affineOpens) :
    restrictSectionAffine p hσ V ≫ ((p ∣_ V.1) ≫ V.2.isoSpec.hom) = 𝟙 (Spec (.of Γ(T, V.1))) := by
  rw [← cancel_mono V.2.isoSpec.inv, Category.id_comp]
  dsimp only [restrictSectionAffine]
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← cancel_mono V.1.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
    IsOpenImmersion.lift_fac_assoc, Category.assoc, hσ, Category.comp_id]

/-- **Structure-sheaf equality on a general curve family.** -/
theorem isIso_app_of_curveFamily {𝒞 T : Scheme.{u}} [IsLocallyNoetherian T] [IsReduced T]
    (p : 𝒞 ⟶ T) [Flat p] {σ : T ⟶ 𝒞} (hσ : σ ≫ p = 𝟙 T)
    (hInt : ∀ t : T, IsIntegral (p.fiber t))
    (hfin : ∀ V : T.affineOpens,
      ∃ (πV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ projectiveLine Γ(T, V.1)),
        πV ≫ (projectiveLine Γ(T, V.1) ↘ Spec (.of Γ(T, V.1))) = (p ∣_ V.1) ≫ V.2.isoSpec.hom ∧
        IsFinite πV) (U : T.Opens) : IsIso (p.app U) := by
  refine p.isIso_app_of_isBasis (B := fun V : T.affineOpens ↦ V.1)
    (by simpa [Subtype.range_coe] using T.isBasis_affineOpens) (fun V ↦ ?_) U
  let R := Γ(T, V.1)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian V
  have : IsReduced R := IsReduced.component_reduced V.1
  let pV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ Spec (.of R) := (p ∣_ V.1) ≫ V.2.isoSpec.hom
  let : (p ⁻¹ᵁ V.1 : Scheme.{u}).Over (Spec (.of R)) := ⟨pV⟩
  have : Flat ((p ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of R)) := inferInstanceAs (Flat pV)
  obtain ⟨πV, hπV_over, hπV_fin⟩ := hfin V
  have : πV.IsOver (Spec (.of R)) := ⟨hπV_over⟩
  have hIntV (q : PrimeSpectrum R) : IsIntegral (pV.fiber q) := by
    have := hInt (V.2.fromSpec q)
    exact IsIntegral.of_isIso (fiberIsoRestrictAffine p V q).inv
  have hiso_top : IsIso pV.appTop :=
    isIso_appTop_of_curveFamily_spec πV (restrictSectionAffine_comp p hσ V) hIntV
  have hiso_comp : IsIso (V.2.isoSpec.hom.appTop ≫ (p ∣_ V.1).appTop) := by
    simpa only [pV, Scheme.Hom.comp_appTop] using hiso_top
  have : IsIso V.2.isoSpec.hom.appTop :=
    ⟨⟨V.2.isoSpec.inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩
  have hiso_res : IsIso (p ∣_ V.1).appTop :=
    IsIso.of_isIso_comp_left V.2.isoSpec.hom.appTop (p ∣_ V.1).appTop
  have : IsIso (p.app (V.1.ι ''ᵁ ⊤) ≫
      𝒞.presheaf.map (eqToHom (image_morphismRestrict_preimage p V.1 ⊤)).op) := by
    rwa [← morphismRestrict_appTop]
  have hiso_img : IsIso (p.app (V.1.ι ''ᵁ ⊤)) :=
    IsIso.of_isIso_comp_right (p.app (V.1.ι ''ᵁ ⊤))
      (𝒞.presheaf.map (eqToHom (image_morphismRestrict_preimage p V.1 ⊤)).op)
  have himg : V.1.ι ''ᵁ ⊤ = V.1 := by
    ext x
    simp
  rwa [himg] at hiso_img

/-- **Closedness of the fibrewise-trivial locus on a general curve family.** -/
theorem isClosed_trivialFiberLocus_of_curveFamily {𝒞 T : Scheme.{u}}
    [IsLocallyNoetherian T]
    (p : 𝒞 ⟶ T) [Flat p] {σ : T ⟶ 𝒞} (hσ : σ ≫ p = 𝟙 T)
    (hInt : ∀ t : T, IsIntegral (p.fiber t))
    (hfin : ∀ V : T.affineOpens,
      ∃ (πV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ projectiveLine Γ(T, V.1)),
        πV ≫ (projectiveLine Γ(T, V.1) ↘ Spec (.of Γ(T, V.1))) = (p ∣_ V.1) ≫ V.2.isoSpec.hom ∧
        IsFinite πV)
    (ℒ : LineBundleClass 𝒞) :
    IsClosed {t : T | LineBundleClass.pullback (p.fiberι t) ℒ = 1} := by
  let S : Set T := {t : T | LineBundleClass.pullback (p.fiberι t) ℒ = 1}
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t ht
  obtain ⟨V, hVaff, htV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top t)
  let Va : T.affineOpens := ⟨V, hVaff⟩
  let R := Γ(T, V)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian Va
  let pV : (p ⁻¹ᵁ V : Scheme.{u}) ⟶ Spec (.of R) := (p ∣_ V) ≫ hVaff.isoSpec.hom
  let : (p ⁻¹ᵁ V : Scheme.{u}).Over (Spec (.of R)) := ⟨pV⟩
  have : Flat ((p ⁻¹ᵁ V : Scheme.{u}) ↘ Spec (.of R)) := inferInstanceAs (Flat pV)
  obtain ⟨πV, hπV_over, hπV_fin⟩ := hfin Va
  have : πV.IsOver (Spec (.of R)) := ⟨hπV_over⟩
  have hIntV (q : PrimeSpectrum R) : IsIntegral (pV.fiber q) := by
    have := hInt (hVaff.fromSpec q)
    exact IsIntegral.of_isIso (fiberIsoRestrictAffine p Va q).inv
  have hclosed_spec := isClosed_trivialFiberLocus_of_curveFamily_spec πV
    (restrictSectionAffine_comp p hσ Va) hIntV (LineBundleClass.pullback (p ⁻¹ᵁ V).ι ℒ)
  let Z : Set (Spec (.of R)) :=
    {q : PrimeSpectrum R |
      LineBundleClass.pullback (pV.fiberι q) (LineBundleClass.pullback (p ⁻¹ᵁ V).ι ℒ) = 1}
  have hZ_eq (q : PrimeSpectrum R) : q ∈ Z ↔ hVaff.fromSpec q ∈ S := by
    change LineBundleClass.pullback (pV.fiberι q) (LineBundleClass.pullback (p ⁻¹ᵁ V).ι ℒ) = 1 ↔
      LineBundleClass.pullback (p.fiberι (hVaff.fromSpec q)) ℒ = 1
    rw [LineBundleClass.pullback_comp, ← fiberIsoRestrictAffine_hom_fst p Va q,
      ← LineBundleClass.pullback_comp, ← LineBundleClass.pullbackMulEquiv_apply]
    exact (LineBundleClass.pullbackMulEquiv (fiberIsoRestrictAffine p Va q)).map_eq_one_iff
  let W_spec : Set (Spec (.of R)) := Zᶜ
  have hW_open : IsOpen W_spec := hclosed_spec.isOpen_compl
  let W : Set T := hVaff.fromSpec '' W_spec
  have hW_isOpen : IsOpen W := hVaff.fromSpec.isOpenEmbedding.isOpenMap _ hW_open
  refine ⟨W, ?_, hW_isOpen, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    intro hmem
    exact hq ((hZ_eq q).mpr hmem)
  · let q₀ : PrimeSpectrum R := hVaff.isoSpec.hom ⟨t, htV⟩
    have hq₀_img : hVaff.fromSpec q₀ = t := by
      rw [← hVaff.isoSpec_inv_ι]
      change V.ι ((hVaff.isoSpec.hom ≫ hVaff.isoSpec.inv) ⟨t, htV⟩) = t
      rw [Iso.hom_inv_id]
      rfl
    refine ⟨q₀, ?_, hq₀_img⟩
    intro hmem
    exact ht (hq₀_img ▸ (hZ_eq q₀).mp hmem)

/-- **Unified Curve-Family Seesaw Principle**: if `p : 𝒞 ⟶ T` is a flat morphism onto a locally
Noetherian reduced scheme `T` admitting a section `σ`, integral fibres, and affine-local finite
morphisms to `ℙ¹`, then any line bundle `ℒ` on `𝒞` trivial on fibres over a dense subset of `T`
is the pullback of a line bundle on `T`. -/
theorem seesaw_of_curveFamily {𝒞 T : Scheme.{u}} [IsLocallyNoetherian T] [IsReduced T]
    (p : 𝒞 ⟶ T) [Flat p] {σ : T ⟶ 𝒞} (hσ : σ ≫ p = 𝟙 T)
    (hInt : ∀ t : T, IsIntegral (p.fiber t))
    (hfin : ∀ V : T.affineOpens,
      ∃ (πV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ projectiveLine Γ(T, V.1)),
        πV ≫ (projectiveLine Γ(T, V.1) ↘ Spec (.of Γ(T, V.1))) = (p ∣_ V.1) ≫ V.2.isoSpec.hom ∧
        IsFinite πV)
    (ℒ : LineBundleClass 𝒞) {D : Set T} (hD_dense : Dense D)
    (hD_triv : ∀ t ∈ D, LineBundleClass.pullback (p.fiberι t) ℒ = 1) :
    ∃ N : LineBundleClass T, LineBundleClass.pullback p N = ℒ := by
  have hclosed := isClosed_trivialFiberLocus_of_curveFamily p hσ hInt hfin ℒ
  have hall : ∀ t : T, LineBundleClass.pullback (p.fiberι t) ℒ = 1 := by
    have hsub : Set.univ ⊆ {t : T | LineBundleClass.pullback (p.fiberι t) ℒ = 1} := by
      rw [← hD_dense.closure_eq]
      exact closure_minimal hD_triv hclosed
    intro t
    exact hsub (Set.mem_univ t)
  have hiso_app : ∀ U : T.Opens, IsIso (p.app U) :=
    isIso_app_of_curveFamily p hσ hInt hfin
  refine lineBundleClass_eq_pullback_of_local_trivial_and_isIso_app p hiso_app ℒ fun t ↦ ?_
  obtain ⟨V, hVaff, htV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top t)
  let Va : T.affineOpens := ⟨V, hVaff⟩
  let R := Γ(T, V)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian Va
  have : IsReduced R := IsReduced.component_reduced V
  let pV : (p ⁻¹ᵁ V : Scheme.{u}) ⟶ Spec (.of R) := (p ∣_ V) ≫ hVaff.isoSpec.hom
  let : (p ⁻¹ᵁ V : Scheme.{u}).Over (Spec (.of R)) := ⟨pV⟩
  have : Flat ((p ⁻¹ᵁ V : Scheme.{u}) ↘ Spec (.of R)) := inferInstanceAs (Flat pV)
  obtain ⟨πV, hπV_over, hπV_fin⟩ := hfin Va
  have : πV.IsOver (Spec (.of R)) := ⟨hπV_over⟩
  have hIntV (q : PrimeSpectrum R) : IsIntegral (pV.fiber q) := by
    have := hInt (hVaff.fromSpec q)
    exact IsIntegral.of_isIso (fiberIsoRestrictAffine p Va q).inv
  have htrivV (q : PrimeSpectrum R) :
      LineBundleClass.pullback (pV.fiberι q) (LineBundleClass.pullback (p ⁻¹ᵁ V).ι ℒ) = 1 := by
    rw [LineBundleClass.pullback_comp, ← fiberIsoRestrictAffine_hom_fst p Va q,
      ← LineBundleClass.pullback_comp, hall (hVaff.fromSpec q),
      LineBundleClass.pullback_one]
  let q₀ : PrimeSpectrum R := hVaff.isoSpec.hom ⟨t, htV⟩
  obtain ⟨f, hfq₀, hDf⟩ := seesaw_local_trivial_of_curveFamily_spec πV
    (restrictSectionAffine_comp p hσ Va) hIntV (LineBundleClass.pullback (p ⁻¹ᵁ V).ι ℒ) htrivV q₀
  let W_T : T.Opens := V.ι ''ᵁ (hVaff.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f)
  have htW : t ∈ W_T := by
    refine ⟨⟨t, htV⟩, ?_, rfl⟩
    exact hfq₀
  refine ⟨W_T, htW, ?_⟩
  let f₁ : (p ⁻¹ᵁ W_T : Scheme.{u}) ⟶ (p ⁻¹ᵁ V : Scheme.{u}) :=
    IsOpenImmersion.lift (p ⁻¹ᵁ V).ι (p ⁻¹ᵁ W_T).ι (by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      rintro a ⟨y, -, hy⟩
      change p a ∈ V
      have hy' : V.ι y = p a := hy
      rw [← hy']
      have hmem : V.ι y ∈ Set.range V.ι := ⟨y, rfl⟩
      rwa [Scheme.Opens.range_ι] at hmem)
  let j : (p ⁻¹ᵁ W_T : Scheme.{u}) ⟶
      (((p ⁻¹ᵁ V : Scheme.{u}) ↘ Spec (.of R)) ⁻¹ᵁ PrimeSpectrum.basicOpen f : Scheme.{u}) :=
    IsOpenImmersion.lift
      (((p ⁻¹ᵁ V : Scheme.{u}) ↘ Spec (.of R)) ⁻¹ᵁ PrimeSpectrum.basicOpen f).ι f₁ (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      obtain ⟨⟨y, hyV⟩, hyf, hyx⟩ := x.2
      change hVaff.isoSpec.hom ((p ∣_ V) (f₁ x)) ∈ PrimeSpectrum.basicOpen f
      have hpt : (p ∣_ V) (f₁ x) = ⟨y, hyV⟩ := by
        apply Subtype.ext
        change V.ι ((p ∣_ V) (f₁ x)) = y
        have hcomp : (f₁ ≫ (p ∣_ V) ≫ V.ι) x = ((p ⁻¹ᵁ W_T).ι ≫ p) x := by
          rw [morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc]
        have hyx' : V.ι ⟨y, hyV⟩ = p x.1 := hyx
        rw [Scheme.Opens.ι_apply] at hyx'
        simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using hcomp.trans hyx'.symm
      rw [hpt]
      exact hyf)
  have hj_comp :
      j ≫ (((p ⁻¹ᵁ V : Scheme.{u}) ↘ Spec (.of R)) ⁻¹ᵁ PrimeSpectrum.basicOpen f).ι ≫
        (p ⁻¹ᵁ V).ι = (p ⁻¹ᵁ W_T).ι := by
    rw [IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac]
  rw [← hj_comp, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, hDf,
    LineBundleClass.pullback_one]

/-- **Unified Curve-Family Seesaw Principle with section**: if in addition `ℒ` is trivial along
the section `σ`, then `ℒ = 1`. -/
theorem seesaw_of_curveFamily_of_section {𝒞 T : Scheme.{u}} [IsLocallyNoetherian T] [IsReduced T]
    (p : 𝒞 ⟶ T) [Flat p] {σ : T ⟶ 𝒞} (hσ : σ ≫ p = 𝟙 T)
    (hInt : ∀ t : T, IsIntegral (p.fiber t))
    (hfin : ∀ V : T.affineOpens,
      ∃ (πV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ projectiveLine Γ(T, V.1)),
        πV ≫ (projectiveLine Γ(T, V.1) ↘ Spec (.of Γ(T, V.1))) = (p ∣_ V.1) ≫ V.2.isoSpec.hom ∧
        IsFinite πV)
    (ℒ : LineBundleClass 𝒞) {D : Set T} (hD_dense : Dense D)
    (hD_triv : ∀ t ∈ D, LineBundleClass.pullback (p.fiberι t) ℒ = 1)
    (hℒσ : LineBundleClass.pullback σ ℒ = 1) : ℒ = 1 := by
  obtain ⟨N, rfl⟩ := seesaw_of_curveFamily p hσ hInt hfin ℒ hD_dense hD_triv
  have hN : N = 1 := by
    rw [← LineBundleClass.pullback_id N, ← hσ, ← LineBundleClass.pullback_comp]
    exact hℒσ
  rw [hN, LineBundleClass.pullback_one]

/-- Constructor turning a global finite `T`-morphism `𝒞 ⟶ ℙ¹_K ×_K T` into the affine-local
finite projections to `ℙ¹_{Γ(T, V)}` required by `seesaw_of_curveFamily`. -/
theorem exists_affine_finite_to_projectiveLine_of_finite_to_prod {K : Type u} [Field K]
    {𝒞 T : Scheme.{u}} [Scheme.Over T (Spec (.of K))] (p : 𝒞 ⟶ T)
    (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)))
    (hπp : π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)) = p)
    [IsFinite π] (V : T.affineOpens) :
    ∃ (πV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ projectiveLine Γ(T, V.1)),
      πV ≫ (projectiveLine Γ(T, V.1) ↘ Spec (.of Γ(T, V.1))) = (p ∣_ V.1) ≫ V.2.isoSpec.hom ∧
      IsFinite πV := by
  let R := Γ(T, V.1)
  let : Algebra K R := ((T.baseRingToStructurePresheaf K).app (op V.1)).hom.toAlgebra
  have hV_spec : V.2.isoSpec.inv ≫ V.1.ι ≫ (T ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [← Category.assoc, V.2.isoSpec_inv_ι,
      V.2.fromSpec_comp_eq_SpecMap (T ↘ Spec (.of K)),
      ← Scheme.baseRingToStructurePresheaf_app_eq_appLE K T V.1]
    rfl
  have hP := projectiveLine.isPullback_baseChangeProjection K R
  let pV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ Spec (.of R) := (p ∣_ V.1) ≫ V.2.isoSpec.hom
  let q₁ : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ projectiveLine K :=
    (p ⁻¹ᵁ V.1).ι ≫ π ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K))
  have hw : q₁ ≫ (projectiveLine K ↘ Spec (.of K)) =
      pV ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    dsimp only [q₁, pV]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc π, hπp,
      ← Category.assoc, ← morphismRestrict_ι p V.1, Category.assoc, Category.assoc,
      ← hV_spec, Iso.hom_inv_id_assoc]
  let πV : (p ⁻¹ᵁ V.1 : Scheme.{u}) ⟶ projectiveLine R := hP.lift q₁ pV hw
  have hπV_fst : πV ≫ projectiveLine.baseChangeProjection K R = q₁ := hP.lift_fst _ _ hw
  have hπV_snd : πV ≫ (projectiveLine R ↘ Spec (.of R)) = pV := hP.lift_snd _ _ hw
  have hfin_πV : IsFinite πV := by
    let jP : projectiveLine R ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)) :=
      pullback.lift (projectiveLine.baseChangeProjection K R)
        ((projectiveLine R ↘ Spec (.of R)) ≫ V.2.isoSpec.inv ≫ V.1.ι) (by
          rw [hP.w, Category.assoc, Category.assoc, hV_spec])
    have hpb_jP : IsPullback jP (projectiveLine R ↘ Spec (.of R))
        (pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)))
        (V.2.isoSpec.inv ≫ V.1.ι) := by
      refine IsPullback.of_right (h₁₂ := pullback.fst (projectiveLine K ↘ Spec (.of K))
        (T ↘ Spec (.of K))) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
      simpa only [jP, pullback.lift_fst, Category.assoc, hV_spec] using hP
    have hpbV : IsPullback (p ⁻¹ᵁ V.1).ι pV p (V.2.isoSpec.inv ≫ V.1.ι) :=
      (isPullback_morphismRestrict p V.1).flip.of_iso (Iso.refl _) (Iso.refl _)
        V.2.isoSpec (Iso.refl _) (by simp) (by simp [pV]) (by simp) (by simp)
    have hπV_jP : πV ≫ jP = (p ⁻¹ᵁ V.1).ι ≫ π := by
      apply pullback.hom_ext
      · simpa only [Category.assoc, jP, pullback.lift_fst] using hπV_fst
      · calc (πV ≫ jP) ≫ pullback.snd _ _
            = (πV ≫ (projectiveLine R ↘ Spec (.of R))) ≫ V.2.isoSpec.inv ≫ V.1.ι := by
                rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
          _ = pV ≫ V.2.isoSpec.inv ≫ V.1.ι := by rw [hπV_snd]
          _ = (p ∣_ V.1) ≫ V.1.ι := by
                dsimp only [pV]
                rw [Category.assoc, Iso.hom_inv_id_assoc]
          _ = (p ⁻¹ᵁ V.1).ι ≫ p := morphismRestrict_ι p V.1
          _ = ((p ⁻¹ᵁ V.1).ι ≫ π) ≫ pullback.snd _ _ := by rw [Category.assoc, hπp]
    have houter : IsPullback (p ⁻¹ᵁ V.1).ι (πV ≫ (projectiveLine R ↘ Spec (.of R)))
        (π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)))
        (V.2.isoSpec.inv ≫ V.1.ι) := by
      rw [hπV_snd, hπp]
      exact hpbV
    have hpb_πV : IsPullback (p ⁻¹ᵁ V.1).ι πV π jP :=
      houter.of_bot hπV_jP.symm hpb_jP
    exact MorphismProperty.of_isPullback hpb_πV ‹IsFinite π›
  exact ⟨πV, hπV_snd, hfin_πV⟩

/-- **Seesaw Principle for a product `C ×_K T` with a regular proper curve `C`.** -/
theorem seesaw_curve_prod {K : Type u} [Field K] {C T : Scheme.{u}}
    [Scheme.Over C (Spec (.of K))] [Scheme.Over T (Spec (.of K))]
    [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : Spec (.of K) ⟶ C} (hx₀ : x₀ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    [IsLocallyNoetherian T] [IsReduced T]
    (ℒ : LineBundleClass (pullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K))))
    {D : Set T} (hD_dense : Dense D)
    (hD_triv : ∀ t ∈ D,
      LineBundleClass.pullback
        ((pullback.snd (C ↘ Spec (.of K)) (T ↘ Spec (.of K))).fiberι t) ℒ = 1)
    (hℒx₀ : LineBundleClass.pullback
      (pullback.lift ((T ↘ Spec (.of K)) ≫ x₀) (𝟙 T) (by
        rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ℒ = 1) :
    ℒ = 1 := by
  let p := pullback.snd (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
  let σ : T ⟶ pullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K)) :=
    pullback.lift ((T ↘ Spec (.of K)) ≫ x₀) (𝟙 T) (by
      rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])
  have hσ : σ ≫ p = 𝟙 T := pullback.lift_snd _ _ _
  have : Flat (C ↘ Spec (.of K)) := inferInstance
  have : Flat p := inferInstance
  have hInt (t : T) : IsIntegral (p.fiber t) := by
    have hpaste := (IsPullback.of_hasPullback p (T.fromSpecResidueField t)).paste_horiz
      (IsPullback.of_hasPullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K)))
    let e : p.fiber t ≅ pullback (C ↘ Spec (.of K))
        (T.fromSpecResidueField t ≫ (T ↘ Spec (.of K))) := hpaste.isoPullback
    have : IsIntegral (pullback (C ↘ Spec (.of K))
        (T.fromSpecResidueField t ≫ (T ↘ Spec (.of K)))) :=
      GeometricallyIntegral.isIntegral_pullback_of_field (C ↘ Spec (.of K)) _
    exact IsIntegral.of_isIso e.inv
  obtain ⟨πC, hπC_over, hπC_fin⟩ := exists_isFinite_to_projectiveLine (K := K) C
  let π : pullback (C ↘ Spec (.of K)) (T ↘ Spec (.of K)) ⟶
      pullback (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)) :=
    pullback.map (C ↘ Spec (.of K)) (T ↘ Spec (.of K))
      (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K))
      πC (𝟙 T) (𝟙 (Spec (.of K))) (by simp [(Scheme.Hom.isOver_iff _).mp hπC_over]) (by simp)
  have hπp : π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)) = p :=
    pullback.lift_snd _ _ _
  have hpb_π : IsPullback (pullback.fst (C ↘ Spec (.of K)) (T ↘ Spec (.of K))) π πC
      (pullback.fst (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K))) := by
    have houter : IsPullback (pullback.fst (C ↘ Spec (.of K)) (T ↘ Spec (.of K)))
        (π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)))
        (πC ≫ (projectiveLine K ↘ Spec (.of K))) (T ↘ Spec (.of K)) := by
      rw [hπp, (Scheme.Hom.isOver_iff _).mp hπC_over]
      exact IsPullback.of_hasPullback _ _
    exact houter.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  have : IsFinite π := MorphismProperty.of_isPullback hpb_π hπC_fin
  exact seesaw_of_curveFamily_of_section p hσ hInt
    (exists_affine_finite_to_projectiveLine_of_finite_to_prod p π hπp)
    ℒ hD_dense hD_triv hℒx₀

end CurveFamilySeesaw

end

end TauCeti.AlgebraicGeometry.AbelianVariety

