/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.PhaseFree
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.ReynoldsMorita
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FreeModule.CardQuotient

/-!
# Weyl Sector Decomposition of Twisted Zeroth Hochschild Homology for Lattice Quantum Tori

For a finite-rank free `ℤ`-module `L` with a skew-symmetric `ℤ`-bilinear form
`Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ`, a group `W` acting on `L` by `Ω`-preserving automorphisms
`ρ : W →* (L ≃ₗ[ℤ] L)`, and a `W`-commuting `Ω`-preserving automorphism `γL : L ≃ₗ[ℤ] L`
inducing `γ := latticeAutAlgEquiv q Ω γL hγ`, this module establishes:

1. **Weyl sector decomposition (`QuantumTorus`)**: lifting commuting lattice automorphisms
   `algEquiv_comm_of_lattice_comm`, conjugacy-class representatives `conjRep`, the conjugacy-class
   decomposition `twistedHH0CrossedEquivDirectSum` of
   `TwistedHH0 (crossedAlgHom (latticeAutGroupHom q Ω ρ hρ) γ.toAlgHom _)` into
   `⨁ c : ConjClasses W, PermCoinvariants K (centralizer {conjRep c}) (diffCokernel ρ γL _)`,
   the invariant-subalgebra decomposition `twistedHH0FixedEquivDirectSum` and its simplicity
   specialization `twistedHH0FixedEquivDirectSumOfSimple`, together with Burnside dimension
   identities `finrank_twistedHH0Crossed_eq_sum` and `finrank_twistedHH0Fixed_eq_sum`.
2. **Concrete separating witnesses (`QuantumTorus`)**: rank-`2` inversion `W = ℤˣ` on `ℤ × ℤ` with
   `stdSymplecticForm` and hyperbolic Fibonacci monodromy `fibAut = [[2, 1], [1, 1]]` over `ℝ`
   (`Real.expQuantumParam`), plus determinant-vanishing sharpness at `γL = 1`.

## Main declarations

* `QuantumTorus.algEquiv_comm_of_lattice_comm`, `QuantumTorus.conjRep`,
  `QuantumTorus.conjClasses_mk_conjRep`.
* `QuantumTorus.twistedHH0CrossedEquivDirectSum`,
  `QuantumTorus.twistedHH0FixedEquivDirectSum`,
  `QuantumTorus.twistedHH0FixedEquivDirectSumOfSimple`.
* `QuantumTorus.finrank_twistedHH0Crossed_eq_sum`,
  `QuantumTorus.finrank_twistedHH0Fixed_eq_sum`.
* `QuantumTorus.fibAut`, `QuantumTorus.weylDecompWitness_hyp_dim`,
  `QuantumTorus.weylDecompWitness_trivial_det_eq_zero`.
-/

public section

namespace QuantumTorus

open PaperLib.CrossedSystem (ofAlgAutHom ofAlgAutHom_action ofAlgAutHom_factor)
open TauCeti.CrossedSystem.Algebra (inc basis inc_apply smul_def basis_one basis_mul_inc
  basis_mul_basis induction_on)

/-! ### 1. Weyl sector decomposition of twisted `HH₀` -/

section WeylSectorDecomposition

/-- Commutation of lattice automorphisms `γL` and `ρ u` lifts to commutation of the induced
`K`-algebra automorphisms of `LatticeQuantumTorus q Ω`. -/
theorem algEquiv_comm_of_lattice_comm {K L W : Type*} [CommRing K] [AddCommGroup L] [Group W]
    (q : Multiplicative ℚ →* Kˣ) (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap) :
    ∀ u : W,
      (latticeAutAlgEquiv q Ω γL hγ).toAlgHom.comp (latticeAutGroupHom q Ω ρ hρ u).toAlgHom =
        (latticeAutGroupHom q Ω ρ hρ u).toAlgHom.comp (latticeAutAlgEquiv q Ω γL hγ).toAlgHom := by
  intro u
  refine TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ ?_
  have hg :
      (TauCeti.TwistedMonoidAlgebra.of g : LatticeQuantumTorus q Ω) = monomial q Ω g.toAdd := by
    rw [monomial_def, ofAdd_toAdd]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [hg, latticeAutGroupHom_apply_monomial, latticeAutAlgEquiv_monomial,
    latticeAutAlgEquiv_monomial, latticeAutGroupHom_apply_monomial]
  exact congrArg (monomial q Ω) (LinearMap.congr_fun (hcomm u) g.toAdd)

/-- Canonical representative `conjRep c ∈ W` chosen for a conjugacy class `c : ConjClasses W`. -/
noncomputable def conjRep {W : Type*} [Group W] (c : ConjClasses W) : W :=
  (ConjClasses.exists_rep c).choose

/-- `ConjClasses.mk (conjRep c) = c`. -/
@[simp] theorem conjClasses_mk_conjRep {W : Type*} [Group W] (c : ConjClasses W) :
    ConjClasses.mk (conjRep c) = c :=
  (ConjClasses.exists_rep c).choose_spec

private noncomputable def sectorForwardMap {K L W : Type*} [CommRing K] [AddCommGroup L]
    [Group W] [DecidableEq (ConjClasses W)] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    Algebra.TwistedHH0 (crossedAlgHom α γ.toAlgHom hγ_comm) →ₗ[K]
      DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) := by
  let α := latticeAutGroupHom q Ω ρ hρ
  let γ := latticeAutAlgEquiv q Ω γL hγ
  let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
  let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
  have hconj_rep : ∀ v : W, ∃ t : W, t * conjRep (ConjClasses.mk v) * t⁻¹ = v := fun v ↦ by
    have hmk := conjClasses_mk_conjRep (ConjClasses.mk v)
    rwa [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
  let tRep : W → W := fun v ↦ (hconj_rep v).choose
  have htRep : ∀ v : W, tRep v * conjRep (ConjClasses.mk v) * (tRep v)⁻¹ = v :=
    fun v ↦ (hconj_rep v).choose_spec
  let lofSector : ∀ (v : W), L →
      DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
    fun v x ↦
      DirectSum.lof K (ConjClasses W) _ (ConjClasses.mk v)
        (MulAction.permCoinvariantsMk K _ _
          (Finsupp.single (Submodule.Quotient.mk (ρ (tRep v)⁻¹ x) :
            diffCokernel ρ γL (conjRep (ConjClasses.mk v))) 1))
  have hlofSector_indep : ∀ (v t : W) (ht : t * conjRep (ConjClasses.mk v) * t⁻¹ = v) (x : L),
      lofSector v x = DirectSum.lof K (ConjClasses W) _ (ConjClasses.mk v)
        (MulAction.permCoinvariantsMk K _ _
          (Finsupp.single (Submodule.Quotient.mk (ρ t⁻¹ x) :
            diffCokernel ρ γL (conjRep (ConjClasses.mk v))) 1)) := by
    intro v t ht x
    dsimp only [lofSector]
    congr 1
    let c := ConjClasses.mk v
    let s : W := t⁻¹ * tRep v
    have hs_mem : s ∈ Subgroup.centralizer ({conjRep c} : Set W) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have h1 : t * conjRep c * t⁻¹ = tRep v * conjRep c * (tRep v)⁻¹ := ht.trans (htRep v).symm
      have h2 := congrArg (fun u ↦ t⁻¹ * u * tRep v) h1
      calc conjRep c * s = t⁻¹ * (t * conjRep c * t⁻¹) * tRep v := by dsimp only [s]; group
        _ = t⁻¹ * (tRep v * conjRep c * (tRep v)⁻¹) * tRep v := h2
        _ = s * conjRep c := by dsimp only [s]; group
    let gs : Subgroup.centralizer ({conjRep c} : Set W) := ⟨s, hs_mem⟩
    have hact :
        (@HSMul.hSMul _ _ _
            (@instHSMul _ _ (centralizerCokernelAction ρ γL hcomm (conjRep c)).toSMul)
          gs (Submodule.Quotient.mk (ρ (tRep v)⁻¹ x) : diffCokernel ρ γL (conjRep c))) =
          Submodule.Quotient.mk (ρ t⁻¹ x) := by
      rw [centralizerCokernelAction_smul_mk]
      change Submodule.Quotient.mk (ρ (t⁻¹ * tRep v) (ρ (tRep v)⁻¹ x)) = Submodule.Quotient.mk _
      rw [map_mul, mul_apply_eq_comp]
      have hcomp : ρ (tRep v) (ρ (tRep v)⁻¹ x) = x := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hcomp]
    rw [← hact, MulAction.permCoinvariantsMk_single_smul]
  have hlofSector_diff : ∀ (v : W) (x y : L),
      lofSector v (x + diffMap ρ γL v y) = lofSector v x := by
    intro v x y
    dsimp only [lofSector]
    congr 1
    have hdiff : ρ (tRep v)⁻¹ (x + diffMap ρ γL v y) - ρ (tRep v)⁻¹ x ∈
        LinearMap.range (diffMap ρ γL (conjRep (ConjClasses.mk v))) := by
      rw [map_add, add_sub_cancel_left]
      refine ⟨ρ (tRep v)⁻¹ y, ?_⟩
      have hd := diffMap_conj_apply ρ γL hcomm (tRep v)⁻¹ v y
      have hinv : (tRep v)⁻¹ * v * ((tRep v)⁻¹)⁻¹ = conjRep (ConjClasses.mk v) := by
        calc (tRep v)⁻¹ * v * ((tRep v)⁻¹)⁻¹
            = (tRep v)⁻¹ * (tRep v * conjRep (ConjClasses.mk v) * (tRep v)⁻¹) * tRep v := by
              rw [htRep v, inv_inv]
          _ = conjRep (ConjClasses.mk v) := by group
      rwa [hinv] at hd
    rw [(Submodule.Quotient.eq (LinearMap.range (diffMap ρ γL (conjRep (ConjClasses.mk v))))).mpr
      hdiff]
  have hlofSector_conj : ∀ (g v' : W) (x : L),
      lofSector (g * v' * g⁻¹) (ρ g x) = lofSector v' x := by
    intro g v' x
    have hceq : ConjClasses.mk (g * v' * g⁻¹) = ConjClasses.mk v' :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹, by group⟩)
    let t := g * tRep v'
    have ht : t * conjRep (ConjClasses.mk (g * v' * g⁻¹)) * t⁻¹ = g * v' * g⁻¹ := by
      rw [hceq]
      calc (g * tRep v') * conjRep (ConjClasses.mk v') * (g * tRep v')⁻¹
          = g * (tRep v' * conjRep (ConjClasses.mk v') * (tRep v')⁻¹) * g⁻¹ := by group
        _ = g * v' * g⁻¹ := by rw [htRep v']
    rw [hlofSector_indep (g * v' * g⁻¹) t ht (ρ g x)]
    have hinv_x : ρ t⁻¹ (ρ g x) = ρ (tRep v')⁻¹ x := by
      dsimp only [t]
      rw [mul_inv_rev, map_mul, mul_apply_eq_comp]
      have hg : ρ g⁻¹ (ρ g x) = x := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hg]
    rw [hinv_x]
    let fn : ConjClasses W →
        DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
          (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
      fun c ↦ DirectSum.lof K (ConjClasses W) _ c
        (MulAction.permCoinvariantsMk K _ _
          (Finsupp.single (Submodule.Quotient.mk (ρ (tRep v')⁻¹ x) :
            diffCokernel ρ γL (conjRep c)) 1))
    exact congrArg fn hceq
  let sectorOnAlg : ∀ v : W, LatticeQuantumTorus q Ω →ₗ[K]
      DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) := fun v ↦
    (normalizedMonomialBasis q Ω ρ γL v (hdet v)).constr K (lofSector v)
  have hsectorOnAlg_norm : ∀ (v : W) (x : L),
      sectorOnAlg v (normalizedMonomial q Ω ρ γL v (hdet v) x) = lofSector v x := by
    intro v x; dsimp only [sectorOnAlg]
    rw [← normalizedMonomialBasis_apply q Ω ρ γL v (hdet v) x, Module.Basis.constr_basis]
  have hsectorOnAlg_conj : ∀ (g v' : W) (d : LatticeQuantumTorus q Ω),
      sectorOnAlg (g * v' * g⁻¹) (latticeAutAlgEquiv q Ω (ρ g) (hρ g) d) = sectorOnAlg v' d := by
    intro g v' d
    have heq : (sectorOnAlg (g * v' * g⁻¹)).comp
        (latticeAutAlgEquiv q Ω (ρ g) (hρ g)).toLinearMap = sectorOnAlg v' := by
      apply (normalizedMonomialBasis q Ω ρ γL v' (hdet v')).ext
      intro x
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, normalizedMonomialBasis_apply]
      rw [latticeAutAlgEquiv_normalizedMonomial q Ω ρ hρ γL hcomm g v' (hdet v') x,
        hsectorOnAlg_norm, hsectorOnAlg_norm, hlofSector_conj]
    exact LinearMap.congr_fun heq d
  let ψ : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α) →ₗ[K]
      DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
    (Finsupp.lsum K (fun w ↦ sectorOnAlg w)).comp
      ((basis (ofAlgAutHom α)).repr.toLinearMap.restrictScalars K)
  have hψ_smul_basis : ∀ (w : W) (d : LatticeQuantumTorus q Ω),
      ψ (d • basis (ofAlgAutHom α) w) = sectorOnAlg w d := by
    intro w d
    simp only [ψ, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.lsum_single]
  have hψ_norm : ∀ (w : W) (x : L),
      ψ (normalizedMonomial q Ω ρ γL w (hdet w) x • basis (ofAlgAutHom α) w) = lofSector w x :=
    fun w x ↦ (hψ_smul_basis w _).trans (hsectorOnAlg_norm w x)
  have hψ_trace_inc : ∀ (y : L) (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
      ψ (inc (ofAlgAutHom α) (monomial q Ω y) * b) =
        ψ (b * crossedAlgHom α γ.toAlgHom hγ_comm (inc (ofAlgAutHom α) (monomial q Ω y))) := by
    intro y b
    induction b using induction_on with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => simp only [mul_add, add_mul, map_add, hb₁, hb₂]
    | smul_basis w d =>
      rw [← (monomialBasis q Ω).repr.symm_apply_apply d]
      induction (monomialBasis q Ω).repr d using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, add_smul, mul_add, add_mul, hf₁, hf₂]
      | single z c =>
        have hsingle : (Module.Basis.repr (monomialBasis q Ω)).symm (Finsupp.single z c) =
            c • monomial q Ω z := by
          rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, monomialBasis_apply]
        rw [hsingle]
        have hKsmul : ∀ u : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α),
            c • (monomial q Ω z • u) = (c • monomial q Ω z) • u := fun u ↦ by
          rw [smul_def, smul_def, map_smul, smul_mul_assoc]
        rw [← hKsmul, mul_smul_comm, smul_mul_assoc, map_smul, map_smul]
        congr 1
        rw [crossedAlgHom_inc]
        have hcomm_sub := monomial_mul_smul_basis_sub q hΩ ρ hρ γL hγ hcomm w (hdet w) y z
        let u₁ := normalizedMonomial q Ω ρ γL w (hdet w) (y + z) • basis (ofAlgAutHom α) w
        let u₂ := normalizedMonomial q Ω ρ γL w (hdet w) (z + combinedAut ρ γL w y) •
          basis (ofAlgAutHom α) w
        let k0 : K := (q (Multiplicative.ofAdd (((Ω y z : ℚ) -
          rationallyDiffPhase Ω ρ γL w (hdet w) (y + z)) / 2)) : K)
        have hu_sub : u₁ - u₂ = u₁ + (-1 : K) • u₂ := by rw [sub_eq_add_neg, neg_one_smul]
        have heq_add : (inc (ofAlgAutHom α) (monomial q Ω y)) *
              ((monomial q Ω z) • basis (ofAlgAutHom α) w) =
            ((monomial q Ω z) • basis (ofAlgAutHom α) w) *
              (inc (ofAlgAutHom α) ((γ : LatticeQuantumTorus q Ω →ₐ[K] LatticeQuantumTorus q Ω)
                (monomial q Ω y))) + k0 • (u₁ + (-1 : K) • u₂) := by
          have hadd := eq_add_of_sub_eq hcomm_sub
          rw [add_comm, hu_sub] at hadd
          exact hadd
        have hadd_eq : y + z = (z + combinedAut ρ γL w y) + diffMap ρ γL w y := by
          rw [diffMap_apply]; abel
        have hlof_eq : ψ u₁ = ψ u₂ := by
          dsimp only [u₁, u₂]; rw [hψ_norm, hψ_norm, hadd_eq, hlofSector_diff]
        have hz_smul : ψ u₂ + (-1 : K) • ψ u₂ = 0 := by
          conv_lhs => lhs; rw [← one_smul K (ψ u₂)]
          rw [← add_smul, add_neg_cancel, ← LinearMap.map_smul, zero_smul, map_zero]
        have hk0 : k0 • (0 : DirectSum (ConjClasses W) fun c ↦ MulAction.PermCoinvariants K
            (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) = 0 := by
          rw [← map_zero ψ, ← LinearMap.map_smul, smul_zero, map_zero]
        rw [heq_add, map_add, LinearMap.map_smul, LinearMap.map_add, LinearMap.map_smul,
          hlof_eq, hz_smul, hk0, add_zero]
  have hψ_trace_basis : ∀ (g : W) (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
      ψ (basis (ofAlgAutHom α) g * b) =
        ψ (b * crossedAlgHom α γ.toAlgHom hγ_comm (basis (ofAlgAutHom α) g)) := by
    intro g b
    induction b using induction_on with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => simp only [mul_add, add_mul, map_add, hb₁, hb₂]
    | smul_basis v' d =>
      have hLHS : basis (ofAlgAutHom α) g * (d • basis (ofAlgAutHom α) v') =
          α g d • basis (ofAlgAutHom α) (g * v') := by
        rw [smul_def, ← mul_assoc, basis_mul_inc, ofAlgAutHom_action,
          mul_assoc (inc (ofAlgAutHom α) (α g d)), basis_mul_basis, ofAlgAutHom_factor,
          Units.val_one, map_one, one_mul, ← smul_def]
      have hRHS : (d • basis (ofAlgAutHom α) v') *
          crossedAlgHom α γ.toAlgHom hγ_comm (basis (ofAlgAutHom α) g) =
          d • basis (ofAlgAutHom α) (v' * g) := by
        rw [crossedAlgHom_basis, smul_def, mul_assoc, basis_mul_basis, ofAlgAutHom_factor,
          Units.val_one, map_one, one_mul, ← smul_def]
      rw [hLHS, hRHS, hψ_smul_basis (g * v') (α g d), hψ_smul_basis (v' * g) d]
      have hconj_w : g * v' = g * (v' * g) * g⁻¹ := by group
      rw [hconj_w]; exact hsectorOnAlg_conj g (v' * g) d
  have hψ_trace_gen : ∀ s ∈
      (Set.range (fun y : L ↦ inc (ofAlgAutHom α) (monomial q Ω y)) ∪
        Set.range (fun g : W ↦ basis (ofAlgAutHom α) g)),
      ∀ b, ψ (s * b) = ψ (b * crossedAlgHom α γ.toAlgHom hγ_comm s) := by
    rintro s (⟨y, rfl⟩ | ⟨g, rfl⟩) b
    · exact hψ_trace_inc y b
    · exact hψ_trace_basis g b
  have hadjoin : Algebra.adjoin K
      (Set.range (fun y : L ↦ inc (ofAlgAutHom α) (monomial q Ω y)) ∪
        Set.range (fun g : W ↦ basis (ofAlgAutHom α) g)) = ⊤ := by
    rw [eq_top_iff]; intro b _
    induction b using induction_on with
    | zero => exact zero_mem _
    | add b₁ b₂ hb₁ hb₂ => exact add_mem (hb₁ trivial) (hb₂ trivial)
    | smul_basis g d =>
      rw [smul_def]
      refine mul_mem ?_ (Algebra.subset_adjoin (Or.inr ⟨g, rfl⟩))
      rw [← (monomialBasis q Ω).repr.symm_apply_apply d]
      induction (monomialBasis q Ω).repr d using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => rw [map_add, map_add]; exact add_mem hf₁ hf₂
      | single x c =>
        rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, monomialBasis_apply,
          map_smul]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)) c
  exact @Algebra.twistedHH0Lift K _ _ _ _ (crossedAlgHom α γ.toAlgHom hγ_comm) _
    (Module.addCommMonoidToAddCommGroup K) _ ψ
    (@Algebra.twistedHH0_lift_cond_of_adjoin K _ _ _ _ (crossedAlgHom α γ.toAlgHom hγ_comm) _
      (Module.addCommMonoidToAddCommGroup K) _ _ hadjoin ψ hψ_trace_gen)

private lemma conj_mem_centralizer {W : Type*} [Group W] (c : ConjClasses W) (t₁ t₂ : W)
    (h1 : t₁ * conjRep c * t₁⁻¹ = t₂ * conjRep c * t₂⁻¹) :
    t₁⁻¹ * t₂ ∈ Subgroup.centralizer ({conjRep c} : Set W) := by
  rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
  have h2 := congrArg (fun u ↦ t₁⁻¹ * u * t₂) h1
  calc conjRep c * (t₁⁻¹ * t₂) = t₁⁻¹ * (t₁ * conjRep c * t₁⁻¹) * t₂ := by group
    _ = t₁⁻¹ * (t₂ * conjRep c * t₂⁻¹) * t₂ := h2
    _ = (t₁⁻¹ * t₂) * conjRep c := by group

private lemma rho_inv_smul_permCoinvariants {K L W : Type*} [CommRing K] [AddCommGroup L]
    [Group W] (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (c : ConjClasses W) {s : W} (hs : s ∈ Subgroup.centralizer ({conjRep c} : Set W))
    (x y : L) (hxy : ρ s y = x) :
    let _ := centralizerCokernelAction ρ γL hcomm (conjRep c)
    MulAction.permCoinvariantsMk K (Subgroup.centralizer ({conjRep c} : Set W))
        (diffCokernel ρ γL (conjRep c)) (Finsupp.single (Submodule.Quotient.mk x) 1) =
      MulAction.permCoinvariantsMk K (Subgroup.centralizer ({conjRep c} : Set W))
        (diffCokernel ρ γL (conjRep c)) (Finsupp.single (Submodule.Quotient.mk y) 1) := by
  let _ := centralizerCokernelAction ρ γL hcomm (conjRep c)
  have hact : (⟨s, hs⟩ : Subgroup.centralizer ({conjRep c} : Set W)) •
      (Submodule.Quotient.mk y : diffCokernel ρ γL (conjRep c)) = Submodule.Quotient.mk x := by
    rw [centralizerCokernelAction_smul_mk, hxy]
  rw [← hact]
  exact MulAction.permCoinvariantsMk_single_smul
    (⟨s, hs⟩ : Subgroup.centralizer ({conjRep c} : Set W)) (Submodule.Quotient.mk y)

private lemma sectorForwardMap_mk_norm {K L W : Type*} [CommRing K] [AddCommGroup L]
    [Group W] [DecidableEq (ConjClasses W)] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) (v t : W)
    (ht : t * conjRep (ConjClasses.mk v) * t⁻¹ = v) (x : L) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    sectorForwardMap q hΩ ρ hρ γL hγ hcomm hdet
        (Algebra.twistedHH0Mk (crossedAlgHom α γ.toAlgHom hγ_comm)
          (normalizedMonomial q Ω ρ γL v (hdet v) x • basis (ofAlgAutHom α) v)) =
      DirectSum.lof K (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
          (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c)))
        (ConjClasses.mk v)
        (MulAction.permCoinvariantsMk K _ _
          (Finsupp.single (Submodule.Quotient.mk (ρ t⁻¹ x) :
            diffCokernel ρ γL (conjRep (ConjClasses.mk v))) 1)) := by
  dsimp only [sectorForwardMap]
  rw [@Algebra.twistedHH0Lift_mk K _ _ _ _ _ _ (Module.addCommMonoidToAddCommGroup K)]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
  change ((Finsupp.lsum K) _)
      ((basis (ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ))).repr
        (normalizedMonomial q Ω ρ γL v (hdet v) x •
          basis (ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ)) v)) = _
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.lsum_single, ← normalizedMonomialBasis_apply, Module.Basis.constr_basis]
  congr 1
  let c := ConjClasses.mk v
  have hconj_rep : ∀ w : W, ∃ u : W, u * conjRep (ConjClasses.mk w) * u⁻¹ = w := fun w ↦ by
    have hmk := conjClasses_mk_conjRep (ConjClasses.mk w)
    rwa [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
  let tRep_v := (hconj_rep v).choose
  have htRep_v : tRep_v * conjRep c * tRep_v⁻¹ = v := (hconj_rep v).choose_spec
  have hs_mem := conj_mem_centralizer c t tRep_v (ht.trans htRep_v.symm)
  exact (rho_inv_smul_permCoinvariants (K := K) ρ γL hcomm c hs_mem (ρ t⁻¹ x) (ρ tRep_v⁻¹ x) (by
    rw [map_mul, mul_apply_eq_comp]
    have hcomp : ρ tRep_v (ρ tRep_v⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hcomp])).symm

private lemma mk_norm_conj {K L W : Type*} [CommRing K] [AddCommGroup L] [Group W]
    [Module.Free ℤ L] [Module.Finite ℤ L] (q : Multiplicative ℚ →* Kˣ)
    (Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (g v' : W) (hv' : LinearMap.det (diffMap ρ γL v') ≠ 0) (x : L) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let σ := crossedAlgHom α γ.toAlgHom hγ_comm
    have hv : LinearMap.det (diffMap ρ γL (g * v' * g⁻¹)) ≠ 0 := by
      rw [det_diffMap_conj ρ γL hcomm g v']; exact hv'
    Algebra.twistedHH0Mk σ
        (normalizedMonomial q Ω ρ γL (g * v' * g⁻¹) hv (ρ g x) •
          basis (ofAlgAutHom α) (g * v' * g⁻¹)) =
      Algebra.twistedHH0Mk σ
        (normalizedMonomial q Ω ρ γL v' hv' x • basis (ofAlgAutHom α) v') := by
  intro α γ hγ_comm σ hv
  let d := normalizedMonomial q Ω ρ γL v' hv' x
  let a := basis (ofAlgAutHom α) g
  let b := d • basis (ofAlgAutHom α) (v' * g⁻¹)
  have htr := Algebra.twistedHH0Mk_mul_eq (σ := σ) a b
  have ha_mul : a * b =
      normalizedMonomial q Ω ρ γL (g * v' * g⁻¹) hv (ρ g x) •
        basis (ofAlgAutHom α) (g * v' * g⁻¹) := by
    dsimp only [a, b]
    rw [smul_def, ← mul_assoc, basis_mul_inc, ofAlgAutHom_action, mul_assoc, basis_mul_basis,
      ofAlgAutHom_factor, Units.val_one, map_one, one_mul, ← smul_def, ← mul_assoc]
    congr 1; exact latticeAutAlgEquiv_normalizedMonomial q Ω ρ hρ γL hcomm g v' hv' x
  have hb_mul : b * σ a = d • basis (ofAlgAutHom α) v' := by
    dsimp only [a, b, σ]
    rw [crossedAlgHom_basis, smul_def, mul_assoc, basis_mul_basis, ofAlgAutHom_factor,
      Units.val_one, map_one, one_mul, mul_assoc, inv_mul_cancel, mul_one, ← smul_def]
  rw [ha_mul, hb_mul] at htr; exact htr

private lemma mk_norm_add_diff {K L W : Type*} [CommRing K] [AddCommGroup L] [Group W]
    [Module.Free ℤ L] [Module.Finite ℤ L] (q : Multiplicative ℚ →* Kˣ)
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (w : W) (hw : LinearMap.det (diffMap ρ γL w) ≠ 0) (x y : L) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let σ := crossedAlgHom α γ.toAlgHom hγ_comm
    Algebra.twistedHH0Mk σ
        (normalizedMonomial q Ω ρ γL w hw (x + diffMap ρ γL w y) •
          basis (ofAlgAutHom α) w) =
      Algebra.twistedHH0Mk σ
        (normalizedMonomial q Ω ρ γL w hw x • basis (ofAlgAutHom α) w) := by
  intro α γ hγ_comm σ
  let z := x - combinedAut ρ γL w y
  have hyz : y + z = x + diffMap ρ γL w y := by simp only [z, diffMap_apply]; abel
  have hzA : z + combinedAut ρ γL w y = x := by simp only [z]; abel
  let c : Kˣ := q (Multiplicative.ofAdd (((Ω y z : ℚ) -
    rationallyDiffPhase Ω ρ γL w hw (y + z)) / 2))
  have htr :
      (Algebra.twistedHH0Mk σ)
        ((inc (ofAlgAutHom α) (monomial q Ω y)) * (monomial q Ω z • basis (ofAlgAutHom α) w) -
          (monomial q Ω z • basis (ofAlgAutHom α) w) *
            σ (inc (ofAlgAutHom α) (monomial q Ω y))) = 0 := by
    rw [map_sub, sub_eq_zero]; exact Algebra.twistedHH0Mk_mul_eq _ _
  have hcomm_sub := monomial_mul_smul_basis_sub q hΩ ρ hρ γL hγ hcomm w hw y z
  rw [crossedAlgHom_inc] at htr
  change (inc (ofAlgAutHom α) (monomial q Ω y)) *
      ((monomial q Ω z) • basis (ofAlgAutHom α) w) -
    ((monomial q Ω z) • basis (ofAlgAutHom α) w) *
      (inc (ofAlgAutHom α) ((γ : LatticeQuantumTorus q Ω →ₐ[K] LatticeQuantumTorus q Ω)
        (monomial q Ω y))) =
    (c : K) • (normalizedMonomial q Ω ρ γL w hw (y + z) • basis (ofAlgAutHom α) w -
      normalizedMonomial q Ω ρ γL w hw (z + combinedAut ρ γL w y) •
        basis (ofAlgAutHom α) w) at hcomm_sub
  rw [hcomm_sub, hyz, hzA, map_smul, map_sub] at htr
  have hunit := congrArg ((c⁻¹ : Kˣ) • ·) htr
  rw [← Units.smul_def c, smul_smul, inv_mul_cancel, one_smul, smul_zero, sub_eq_zero] at hunit
  exact hunit

private noncomputable def sectorBackwardMap {K L W : Type*} [CommRing K] [AddCommGroup L]
    [Group W] [DecidableEq (ConjClasses W)] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
      (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) →ₗ[K]
      Algebra.TwistedHH0 (crossedAlgHom α γ.toAlgHom hγ_comm) := by
  let α := latticeAutGroupHom q Ω ρ hρ
  let γ := latticeAutAlgEquiv q Ω γL hγ
  let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
  let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
  let σ := crossedAlgHom α γ.toAlgHom hγ_comm
  let mkClass : ∀ (w : W), diffCokernel ρ γL w →
      Algebra.TwistedHH0 (crossedAlgHom α γ.toAlgHom hγ_comm) := fun w ↦
    Quotient.lift (fun x : L ↦ Algebra.twistedHH0Mk σ
      (normalizedMonomial q Ω ρ γL w (hdet w) x • basis (ofAlgAutHom α) w)) fun x x' hrel ↦ by
      have hmk : (Submodule.Quotient.mk x : diffCokernel ρ γL w) = Submodule.Quotient.mk x' :=
        Quotient.sound hrel
      obtain ⟨y, hy⟩ := (Submodule.Quotient.eq (LinearMap.range (diffMap ρ γL w))).mp hmk
      have hx_eq : x' = x + diffMap ρ γL w (-y) := by
        rw [map_neg]; calc x' = x - (x - x') := by abel
          _ = x - diffMap ρ γL w y := by rw [hy]
          _ = x + -diffMap ρ γL w y := by abel
      rw [hx_eq]; exact (mk_norm_add_diff q hΩ ρ hρ γL hγ hcomm w (hdet w) x (-y)).symm
  let onSector : ∀ c : ConjClasses W,
      MulAction.PermCoinvariants K (Subgroup.centralizer ({conjRep c} : Set W))
          (diffCokernel ρ γL (conjRep c)) →ₗ[K]
        Algebra.TwistedHH0 (crossedAlgHom α γ.toAlgHom hγ_comm) := fun c ↦
    MulAction.permCoinvariantsLift K _ _
      (Finsupp.linearCombination K (mkClass (conjRep c))) fun g q₀ ↦ by
      induction q₀ using Submodule.Quotient.induction_on with | H x =>
      simp only [Finsupp.linearCombination_single, one_smul]
      change mkClass (conjRep c) (Submodule.Quotient.mk (ρ g.1 x)) =
        mkClass (conjRep c) (Submodule.Quotient.mk x)
      have hconj : (g.1 : W) * conjRep c * (g.1 : W)⁻¹ = conjRep c := by
        have hg := Subgroup.mem_centralizer_iff.mp g.2 (conjRep c) rfl
        rw [← hg, mul_inv_cancel_right]
      have hc := mk_norm_conj q Ω ρ hρ γL hγ hcomm g.1 (conjRep c) (hdet (conjRep c)) x
      change Algebra.twistedHH0Mk σ
          (normalizedMonomial q Ω ρ γL (conjRep c) (hdet (conjRep c)) (ρ g.1 x) •
            basis (ofAlgAutHom α) (conjRep c)) =
        Algebra.twistedHH0Mk σ
          (normalizedMonomial q Ω ρ γL (conjRep c) (hdet (conjRep c)) x •
            basis (ofAlgAutHom α) (conjRep c))
      simpa only [hconj] using hc
  exact DirectSum.toModule K (ConjClasses W) _ onSector

private lemma sectorBackwardMap_lof {K L W : Type*} [CommRing K] [AddCommGroup L]
    [Group W] [DecidableEq (ConjClasses W)] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) (c : ConjClasses W) (x : L) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ := fun d : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep d)
    sectorBackwardMap q hΩ ρ hρ γL hγ hcomm hdet
        (DirectSum.lof K (ConjClasses W) (fun d ↦ MulAction.PermCoinvariants K
            (Subgroup.centralizer ({conjRep d} : Set W)) (diffCokernel ρ γL (conjRep d))) c
          (MulAction.permCoinvariantsMk K _ _ (Finsupp.single (Submodule.Quotient.mk x) 1))) =
      Algebra.twistedHH0Mk (crossedAlgHom α γ.toAlgHom hγ_comm)
        (normalizedMonomial q Ω ρ γL (conjRep c) (hdet (conjRep c)) x •
          basis (ofAlgAutHom α) (conjRep c)) := by
  dsimp only [sectorBackwardMap]
  rw [DirectSum.toModule_lof K]
  simp only [MulAction.permCoinvariantsLift_mk, Finsupp.linearCombination_single, one_smul]
  rfl

/-- **Weyl sector decomposition of twisted `HH₀` on skew group algebras**: when
`det(I - γL ∘ ρ w) ≠ 0` for all `w : W`, `TwistedHH0 (crossedAlgHom α γ)` is canonically
`K`-linearly isomorphic to the direct sum over `c : ConjClasses W` of centralizer permutation
coinvariants on `diffCokernel ρ γL (conjRep c)`. -/
noncomputable def twistedHH0CrossedEquivDirectSum {K L W : Type*} [CommRing K] [AddCommGroup L]
    [Group W] [Module.Free ℤ L] [Module.Finite ℤ L] (q : Multiplicative ℚ →* Kˣ)
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    Algebra.TwistedHH0 (crossedAlgHom α γ.toAlgHom hγ_comm) ≃ₗ[K]
      DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) := by
  classical
  let α := latticeAutGroupHom q Ω ρ hρ
  let γ := latticeAutAlgEquiv q Ω γL hγ
  let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
  let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
  let fwd := sectorForwardMap q hΩ ρ hρ γL hγ hcomm hdet
  let bwd := sectorBackwardMap q hΩ ρ hρ γL hγ hcomm hdet
  have hconj_rep : ∀ v : W, ∃ t : W, t * conjRep (ConjClasses.mk v) * t⁻¹ = v := fun v ↦ by
    have hmk := conjClasses_mk_conjRep (ConjClasses.mk v)
    rwa [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
  have hleft : ∀ x, bwd (fwd x) = x := by
    intro x
    refine LinearMap.congr_fun (Algebra.twistedHH0_hom_ext (g₁ := bwd.comp fwd)
      (g₂ := LinearMap.id) fun b ↦ ?_) x
    induction b using induction_on with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
    | smul_basis v d =>
      rw [← (normalizedMonomialBasis q Ω ρ γL v (hdet v)).repr.symm_apply_apply d]
      induction (normalizedMonomialBasis q Ω ρ γL v (hdet v)).repr d using
          Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, add_smul, hf₁, hf₂]
      | single z r =>
        have hsingle : (normalizedMonomialBasis q Ω ρ γL v (hdet v)).repr.symm
            (Finsupp.single z r) = r • normalizedMonomial q Ω ρ γL v (hdet v) z := by
          rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single,
            normalizedMonomialBasis_apply]
        rw [hsingle]
        have hKsmul : r • (normalizedMonomial q Ω ρ γL v (hdet v) z • basis (ofAlgAutHom α) v) =
            (r • normalizedMonomial q Ω ρ γL v (hdet v) z) • basis (ofAlgAutHom α) v := by
          rw [smul_def, smul_def, map_smul, smul_mul_assoc]
        rw [← hKsmul, map_smul, LinearMap.comp_apply, map_smul, map_smul, LinearMap.id_apply]
        congr 1
        set t := (hconj_rep v).choose
        have ht : t * conjRep (ConjClasses.mk v) * t⁻¹ = v := (hconj_rep v).choose_spec
        dsimp only [fwd, bwd]
        rw [sectorForwardMap_mk_norm q hΩ ρ hρ γL hγ hcomm hdet v t ht z, sectorBackwardMap_lof]
        have hc := mk_norm_conj q Ω ρ hρ γL hγ hcomm t (conjRep (ConjClasses.mk v))
          (hdet (conjRep (ConjClasses.mk v))) (ρ t⁻¹ z)
        have htx : ρ t (ρ t⁻¹ z) = z := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
        simpa only [ht, htx] using hc.symm
  have hright : ∀ y, fwd (bwd y) = y := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | of c qm =>
      let actC := centralizerCokernelAction ρ γL hcomm (conjRep c)
      let M₂ := DirectSum (ConjClasses W) (fun d ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep d} : Set W)) (diffCokernel ρ γL (conjRep d)))
      change (fwd.comp bwd) (DirectSum.lof K (ConjClasses W) _ c qm) =
        DirectSum.lof K (ConjClasses W) _ c qm
      refine LinearMap.congr_fun (@MulAction.permCoinvariants_hom_ext K _ _ _ _ actC M₂ _ _
        ((fwd.comp bwd).comp (DirectSum.lof K (ConjClasses W) (fun d ↦
          MulAction.PermCoinvariants K (Subgroup.centralizer ({conjRep d} : Set W))
            (diffCokernel ρ γL (conjRep d))) c))
        (DirectSum.lof K (ConjClasses W) (fun d ↦
          MulAction.PermCoinvariants K (Subgroup.centralizer ({conjRep d} : Set W))
            (diffCokernel ρ γL (conjRep d))) c) fun v ↦ ?_) qm
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add] at hu₁ hu₂ ⊢; rw [hu₁, hu₂]
      | single q₀ r =>
        induction q₀ using Submodule.Quotient.induction_on with | H x =>
        rw [← mul_one r, ← Finsupp.smul_single' r _ 1, map_smul, map_smul, map_smul]
        congr 1
        have hmk : ConjClasses.mk (conjRep c) = c := conjClasses_mk_conjRep c
        set t := (hconj_rep (conjRep c)).choose
        have ht : t * conjRep (ConjClasses.mk (conjRep c)) * t⁻¹ = conjRep c :=
          (hconj_rep (conjRep c)).choose_spec
        change sectorForwardMap q hΩ ρ hρ γL hγ hcomm hdet
            (sectorBackwardMap q hΩ ρ hρ γL hγ hcomm hdet
              (DirectSum.lof K (ConjClasses W) (fun d ↦ MulAction.PermCoinvariants K
                  (Subgroup.centralizer ({conjRep d} : Set W)) (diffCokernel ρ γL (conjRep d))) c
                (MulAction.permCoinvariantsMk K _ _
                  (Finsupp.single (Submodule.Quotient.mk x) 1)))) =
          DirectSum.lof K (ConjClasses W) _ c
            (MulAction.permCoinvariantsMk K _ _ (Finsupp.single (Submodule.Quotient.mk x) 1))
        rw [sectorBackwardMap_lof,
          sectorForwardMap_mk_norm q hΩ ρ hρ γL hγ hcomm hdet (conjRep c) t ht x]
        have hts : t ∈ Subgroup.centralizer ({conjRep c} : Set W) := by
          rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
          rw [hmk] at ht
          simpa only [mul_assoc, inv_mul_cancel, mul_one] using (congrArg (· * t) ht).symm
        have hperm := rho_inv_smul_permCoinvariants (K := K) ρ γL hcomm c
          ((Subgroup.centralizer ({conjRep c} : Set W)).inv_mem hts) (ρ t⁻¹ x) x rfl
        let fn : ConjClasses W → M₂ := fun d ↦ DirectSum.lof K (ConjClasses W) _ d
          (MulAction.permCoinvariantsMk K _ _
            (Finsupp.single (Submodule.Quotient.mk (ρ t⁻¹ x) :
              diffCokernel ρ γL (conjRep d)) 1))
        calc DirectSum.lof K (ConjClasses W) _ (ConjClasses.mk (conjRep c)) _ = fn _ := by congr
          _ = fn c := congrArg fn hmk
          _ = _ := by dsimp only [fn]; congr 1
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

/-- **Weyl sector decomposition for invariant subalgebras**: general full-corner form decomposing
`TwistedHH0 (fixedSubalgebraAlgHom α γ)` into the direct sum of centralizer permutation
coinvariants over `ConjClasses W`. -/
noncomputable def twistedHH0FixedEquivDirectSum {K L W : Type*} [CommRing K] [AddCommGroup L]
    [Group W] [Fintype W] [Module.Free ℤ L] [Module.Finite ℤ L] (q : Multiplicative ℚ →* Kˣ)
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) (hu : IsUnit (Fintype.card W : K))
    (hfull : ∃ (n : ℕ)
      (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ))),
      ∑ i : Fin n, u i * reynoldsIdempotent (latticeAutGroupHom q Ω ρ hρ) hu * v i = 1) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ.toAlgHom hγ_comm) ≃ₗ[K]
      DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
  (twistedHH0FixedEquivCrossed (latticeAutGroupHom q Ω ρ hρ)
      (latticeAutAlgEquiv q Ω γL hγ).toAlgHom
      (algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm) hu hfull).trans
    (twistedHH0CrossedEquivDirectSum q hΩ ρ hρ γL hγ hcomm hdet)

/-- **Weyl sector decomposition for invariant subalgebras**: characteristic-zero field simplicity
specialization decomposing `TwistedHH0` of the `W`-invariant subalgebra into the Weyl
conjugacy-class sectors. -/
noncomputable def twistedHH0FixedEquivDirectSumOfSimple {K L W : Type*} [Field K] [CharZero K]
    [AddCommGroup L] [Group W] [Finite W] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) (hq : Function.Injective q)
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (hΩ_nd : ∀ x : L, x ≠ 0 → ∃ y : L, Ω y x ≠ 0) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b)
    (h_faith : ∀ w : W, w ≠ 1 → ∃ y : L, ρ w y ≠ y) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ.toAlgHom hγ_comm) ≃ₗ[K]
      DirectSum (ConjClasses W) (fun c ↦ MulAction.PermCoinvariants K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
  let _ : Fintype W := Fintype.ofFinite W
  have _ : IsSimpleRing
      (TauCeti.CrossedSystem.Algebra (ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ))) :=
    isSimpleRing_crossedAlgebra_latticeQuantumTorus q Ω hq hΩ hΩ_nd ρ hρ h_faith
  (twistedHH0FixedEquivCrossedOfSimple (latticeAutGroupHom q Ω ρ hρ)
      (latticeAutAlgEquiv q Ω γL hγ).toAlgHom
      (algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm)).trans
    (twistedHH0CrossedEquivDirectSum q hΩ ρ hρ γL hγ hcomm hdet)

private lemma finite_diffCokernel_of_det_ne_zero {L W : Type*} [AddCommGroup L] [Group W]
    [Module.Free ℤ L] [Module.Finite ℤ L] (ρ : W →* (L ≃ₗ[ℤ] L)) (γL : L ≃ₗ[ℤ] L)
    (w : W) (hdet : LinearMap.det (diffMap ρ γL w) ≠ 0) : Finite (diffCokernel ρ γL w) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [LinearMap.card_quotient_range_eq_card_quotient_span_det hdet,
    ← Int.span_natAbs, Int.card_ideal_quot]
  exact Int.natAbs_ne_zero.mpr hdet

/-- **Burnside dimension formula for `TwistedHH0` on skew group algebras**: under
`StrongRankCondition K` and finite `W`, `(finrank K (TwistedHH0 (crossedAlgHom α γ)) : ℚ)` equals
`∑ c, (∑ g ∈ C_W(conjRep c), |Fix(g ↷ coker)|) / |C_W(conjRep c)|`. -/
theorem finrank_twistedHH0Crossed_eq_sum {K L W : Type*} [CommRing K] [StrongRankCondition K]
    [AddCommGroup L] [Group W] [Finite W] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (ρ : W →* (L ≃ₗ[ℤ] L)) (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ : Finite (ConjClasses W) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
    let _ : Fintype (ConjClasses W) := Fintype.ofFinite _
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    let _ : ∀ c : ConjClasses W, Fintype (Subgroup.centralizer ({conjRep c} : Set W)) :=
      fun _ ↦ Fintype.ofFinite _
    (Module.finrank K (Algebra.TwistedHH0 (crossedAlgHom α γ.toAlgHom hγ_comm)) : ℚ) =
      ∑ c : ConjClasses W,
        (∑ g : Subgroup.centralizer ({conjRep c} : Set W),
          (Nat.card (MulAction.fixedBy (diffCokernel ρ γL (conjRep c)) g) : ℚ)) /
            (Fintype.card (Subgroup.centralizer ({conjRep c} : Set W)) : ℚ) := by
  classical
  dsimp only
  let α := latticeAutGroupHom q Ω ρ hρ
  let γ := latticeAutAlgEquiv q Ω γL hγ
  let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
  let _ : Finite (ConjClasses W) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  let _ : Fintype (ConjClasses W) := Fintype.ofFinite _
  let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
  let _ : ∀ c : ConjClasses W, Fintype (Subgroup.centralizer ({conjRep c} : Set W)) :=
    fun _ ↦ Fintype.ofFinite _
  let _ : ∀ c : ConjClasses W, Finite (diffCokernel ρ γL (conjRep c)) :=
    fun c ↦ finite_diffCokernel_of_det_ne_zero ρ γL (conjRep c) (hdet (conjRep c))
  let _ : ∀ c : ConjClasses W, Finite (MulAction.orbitRel.Quotient
      (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
    fun _ ↦ Quotient.finite _
  let _ : ∀ c : ConjClasses W, Module.Free K (MulAction.PermCoinvariants K
      (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
    fun c ↦ Module.Free.of_equiv
      (MulAction.permCoinvariantsEquivOrbitFinsupp K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))).symm
  let _ : ∀ c : ConjClasses W, Module.Finite K (MulAction.PermCoinvariants K
      (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))) :=
    fun c ↦ Module.Finite.equiv
      (MulAction.permCoinvariantsEquivOrbitFinsupp K
        (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))).symm
  rw [(twistedHH0CrossedEquivDirectSum q hΩ ρ hρ γL hγ hcomm hdet).finrank_eq,
    Module.finrank_directSum]
  push_cast
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  convert MulAction.finrank_permCoinvariants_rat K
    (Subgroup.centralizer ({conjRep c} : Set W)) (diffCokernel ρ γL (conjRep c))

/-- **Burnside dimension formula for `TwistedHH0` on invariant subalgebras**: in the
characteristic-zero simple case, `(finrank K (TwistedHH0 (fixedSubalgebraAlgHom α γ)) : ℚ)` equals
the Weyl-sector Burnside sum over `ConjClasses W`. -/
theorem finrank_twistedHH0Fixed_eq_sum {K L W : Type*} [Field K] [CharZero K]
    [AddCommGroup L] [Group W] [Finite W] [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : Multiplicative ℚ →* Kˣ) (hq : Function.Injective q)
    {Ω : L →ₗ[ℤ] L →ₗ[ℤ] ℤ} (hΩ : ∀ a b : L, Ω a b = -Ω b a)
    (hΩ_nd : ∀ x : L, x ≠ 0 → ∃ y : L, Ω y x ≠ 0) (ρ : W →* (L ≃ₗ[ℤ] L))
    (hρ : ∀ w a b, Ω (ρ w a) (ρ w b) = Ω a b)
    (h_faith : ∀ w : W, w ≠ 1 → ∃ y : L, ρ w y ≠ y) (γL : L ≃ₗ[ℤ] L)
    (hγ : ∀ a b, Ω (γL a) (γL b) = Ω a b)
    (hcomm : ∀ u : W, γL.toLinearMap ∘ₗ (ρ u).toLinearMap = (ρ u).toLinearMap ∘ₗ γL.toLinearMap)
    (hdet : ∀ w : W, LinearMap.det (diffMap ρ γL w) ≠ 0) :
    let α := latticeAutGroupHom q Ω ρ hρ
    let γ := latticeAutAlgEquiv q Ω γL hγ
    let hγ_comm := algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm
    let _ : Finite (ConjClasses W) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
    let _ : Fintype (ConjClasses W) := Fintype.ofFinite _
    let _ := fun c : ConjClasses W ↦ centralizerCokernelAction ρ γL hcomm (conjRep c)
    let _ : ∀ c : ConjClasses W, Fintype (Subgroup.centralizer ({conjRep c} : Set W)) :=
      fun _ ↦ Fintype.ofFinite _
    (Module.finrank K (Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ.toAlgHom hγ_comm)) : ℚ) =
      ∑ c : ConjClasses W,
        (∑ g : Subgroup.centralizer ({conjRep c} : Set W),
          (Nat.card (MulAction.fixedBy (diffCokernel ρ γL (conjRep c)) g) : ℚ)) /
            (Fintype.card (Subgroup.centralizer ({conjRep c} : Set W)) : ℚ) := by
  classical
  dsimp only
  let _ : Fintype W := Fintype.ofFinite W
  have _ : IsSimpleRing
      (TauCeti.CrossedSystem.Algebra (ofAlgAutHom (latticeAutGroupHom q Ω ρ hρ))) :=
    isSimpleRing_crossedAlgebra_latticeQuantumTorus q Ω hq hΩ hΩ_nd ρ hρ h_faith
  rw [(twistedHH0FixedEquivCrossedOfSimple (latticeAutGroupHom q Ω ρ hρ)
      (latticeAutAlgEquiv q Ω γL hγ).toAlgHom
      (algEquiv_comm_of_lattice_comm q Ω ρ hρ γL hγ hcomm)).finrank_eq]
  convert finrank_twistedHH0Crossed_eq_sum q hΩ ρ hρ γL hγ hcomm hdet

end WeylSectorDecomposition

/-! ### 2. Concrete separating witnesses -/

section Witnesses

/-- The hyperbolic Fibonacci automorphism `[[2, 1], [1, 1]]` of `ℤ × ℤ`. -/
@[expose] def fibAut : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun p := (2 * p.1 + p.2, p.1 + p.2)
  invFun p := (p.1 - p.2, -p.1 + 2 * p.2)
  left_inv p := by ext <;> dsimp only <;> ring
  right_inv p := by ext <;> dsimp only <;> ring
  map_add' p₁ p₂ := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    RingHom.id_apply] <;> ring

/-- Evaluation of `fibAut` on `p : ℤ × ℤ`. -/
@[simp, grind =] theorem fibAut_apply (p : ℤ × ℤ) :
    fibAut p = (2 * p.1 + p.2, p.1 + p.2) := rfl

/-- `fibAut` preserves `stdSymplecticForm`. -/
theorem fibAut_preserves (p q : ℤ × ℤ) :
    stdSymplecticForm (fibAut p) (fibAut q) = stdSymplecticForm p q := by
  simp only [stdSymplecticForm_apply, fibAut_apply]; ring

/-- `fibAut` commutes with `unitsIntPairAut u` for every `u : ℤˣ`. -/
theorem fibAut_comm_unitsIntPairAut (u : ℤˣ) :
    fibAut.toLinearMap ∘ₗ (unitsIntPairAut u).toLinearMap =
      (unitsIntPairAut u).toLinearMap ∘ₗ fibAut.toLinearMap := by
  ext <;> simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, unitsIntPairAut_apply,
    fibAut_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private def diffMapFibMatrix (u : ℤˣ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 - 2 * (u : ℤ) | 0, 1 => -(u : ℤ)
    | 1, 0 => -(u : ℤ) | 1, 1 => 1 - (u : ℤ)

private lemma det_diffMap_fibAut (u : ℤˣ) :
    LinearMap.det (diffMap unitsIntPairAut fibAut u) ≠ 0 := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (ℤ × ℤ) := LinearEquiv.piFinTwo ℤ (fun _ ↦ ℤ)
  have hconj :
      e.symm.toLinearMap ∘ₗ diffMap unitsIntPairAut fibAut u ∘ₗ e.toLinearMap =
        Matrix.toLin' (diffMapFibMatrix u) := by
    ext v i
    fin_cases i <;>
      simp [e, diffMapFibMatrix, diffMap_apply, combinedAut_apply, fibAut_apply,
        unitsIntPairAut_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hdet : LinearMap.det (diffMap unitsIntPairAut fibAut u) = (diffMapFibMatrix u).det := by
    rw [← LinearMap.det_conj (diffMap unitsIntPairAut fibAut u) e.symm, LinearEquiv.symm_symm,
      hconj, LinearMap.det_toLin']
  rw [hdet, Matrix.det_fin_two, diffMapFibMatrix]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Positive separating witness (`q = Real.expQuantumParam`, `L = ℤ × ℤ`, `W = ℤˣ`,
`γL = [[2, 1], [1, 1]]`): `TwistedHH0` of the invariant subalgebra has finite rational dimension
equal to the two-sector Burnside sum over `ConjClasses ℤˣ` (`c = 1` with `|coker| = 1`, `c = -1`
with `|coker| = 5`, total dimension `(1 + 1)/2 + (5 + 1)/2 = 4`). -/
theorem weylDecompWitness_hyp_dim :
    let α := latticeAutGroupHom Real.expQuantumParam stdSymplecticForm unitsIntPairAut
      unitsIntPairAut_preserves
    let γ := latticeAutAlgEquiv Real.expQuantumParam stdSymplecticForm fibAut fibAut_preserves
    let hγ_comm := algEquiv_comm_of_lattice_comm Real.expQuantumParam stdSymplecticForm
      unitsIntPairAut unitsIntPairAut_preserves fibAut fibAut_preserves
      fibAut_comm_unitsIntPairAut
    let _ : Finite (ConjClasses ℤˣ) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
    let _ : Fintype (ConjClasses ℤˣ) := Fintype.ofFinite _
    let _ := fun c : ConjClasses ℤˣ ↦
      centralizerCokernelAction unitsIntPairAut fibAut fibAut_comm_unitsIntPairAut (conjRep c)
    let _ : ∀ c : ConjClasses ℤˣ, Fintype (Subgroup.centralizer ({conjRep c} : Set ℤˣ)) :=
      fun _ ↦ Fintype.ofFinite _
    (Module.finrank ℝ (Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ.toAlgHom hγ_comm)) : ℚ) =
      ∑ c : ConjClasses ℤˣ,
        (∑ g : Subgroup.centralizer ({conjRep c} : Set ℤˣ),
          (Nat.card (MulAction.fixedBy
            (diffCokernel unitsIntPairAut fibAut (conjRep c)) g) : ℚ)) /
            (Fintype.card (Subgroup.centralizer ({conjRep c} : Set ℤˣ)) : ℚ) :=
  finrank_twistedHH0Fixed_eq_sum Real.expQuantumParam Real.expQuantumParam_injective
    stdSymplecticForm_skew stdSymplecticForm_nondegenerate unitsIntPairAut
    unitsIntPairAut_preserves (fun u hu ↦ by
      refine ⟨((1 : ℤ), (0 : ℤ)), fun h ↦ hu ?_⟩
      have h1 := congrArg Prod.fst h
      simp only [unitsIntPairAut_apply, Prod.smul_fst, smul_eq_mul, mul_one] at h1
      exact Units.ext h1)
    fibAut fibAut_preserves fibAut_comm_unitsIntPairAut det_diffMap_fibAut

/-- Negative sharpness witness: at `γL = id` and `w = 1`, `det(I - A₁) = 0`, showing the
nonvanishing determinant hypothesis in the Burnside decomposition is sharp. -/
theorem weylDecompWitness_trivial_det_eq_zero :
    LinearMap.det (diffMap unitsIntPairAut (LinearEquiv.refl ℤ (ℤ × ℤ)) 1) = 0 := by
  have hzero : diffMap unitsIntPairAut (LinearEquiv.refl ℤ (ℤ × ℤ)) 1 = 0 := by
    ext <;> simp [diffMap_apply, combinedAut_apply]
  rw [hzero, LinearMap.det_zero' (Pi.basisFun ℤ (Fin 2) |>.map (LinearEquiv.piFinTwo ℤ _))]

end Witnesses

end QuantumTorus
