module

public import PaperLib.AlgebraicGeometry.Frobenius.PartialFrobeniusHasseOda.PartialFrobeniusDisplay
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Goren--Oort Partial Hasse Invariants, Weights, and Genus-`2` Witt-Vector Witnesses

This module develops the Goren--Oort partial Hasse invariant maps
`h_β : ω_β →ₗ[k] (ω_{σB⁻¹ β})^{(p)}` on `RMPartialFrobeniusDisplay p W k B σB`, their scalar
coordinates `partialHasseScalar`, the exact weight `(…, -1, p, …)` gauge transformation law and
fixed-embedding `p - 1` specialization, vanishing criterion, total Hasse determinant product
formula with `Equiv.Perm.sign σB`, ordinariness bijectivity equivalence, and concrete genus-`2`
ordinary, Goren--Oort non-ordinary, and superspecial witnesses over `ZMod p` and
`WittVector p (ZMod p)`.

All results are proved under standard Lean axioms.
-/

public section

namespace AlgebraicGeometry.RMRosatiSerreTate

/-! ### 1. Goren--Oort Partial Hasse Invariants, Weights, and Total Determinant -/

section GorenOortHasse
variable {p : ℕ} [Fact p.Prime] {W : Type*} [CommRing W]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}

/-- The `β`-th partial Hasse map `h_β : ω_β →ₗ[k] (ω_{σB.symm β})^{(p)}` induced by restricting
`D.vMod β` to `D.hodgeLine β`. -/
noncomputable def partialHasseMap (D : RMPartialFrobeniusDisplay p W k B σB) (β : B) :
    D.hodgeLine β →ₗ[k] FrobTwistMod p k (D.hodgeLine (σB.symm β)) :=
  ((FrobTwistMod.twistSubmoduleEquiv p k (D.hodgeLine (σB.symm β))).symm.toLinearMap).comp
    (((D.vMod β).comp (D.hodgeLine β).subtype).codRestrict
      (FrobTwistMod.twistSubmodule p k (D.hodgeLine (σB.symm β))) fun x ↦ by
        rw [D.twist_hodgeLine_eq_ker_F_mod, D.ker_F_mod_eq_range_V_mod]
        exact ⟨(x : D.mMod β), rfl⟩)

@[simp, grind =] theorem partialHasseMap_apply_toMod (D : RMPartialFrobeniusDisplay p W k B σB)
    (β : B) (x : D.hodgeLine β) :
    ((partialHasseMap D β x).toMod : D.mMod (σB.symm β)) = (D.vMod β (x : D.mMod β)).toMod := by
  rw [partialHasseMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    FrobTwistMod.twistSubmoduleEquiv_symm_toMod, LinearMap.codRestrict_apply,
    LinearMap.comp_apply, Submodule.coe_subtype]

private lemma existsUnique_smul_of_finrank_one {V : Type*} [AddCommGroup V] [Module k V]
    (hdim : Module.finrank k V = 1) {v : V} (hv : v ≠ 0) (w : V) : ∃! c : k, c • v = w :=
  existsUnique_of_exists_of_unique ((finrank_eq_one_iff_of_ne_zero' v hv).mp hdim w)
    fun _ _ h1 h2 ↦ smul_left_injective k hv (h1.trans h2.symm)

private lemma twist_of_hodge_ne_zero (D : RMPartialFrobeniusDisplay p W k B σB)
    {b : ∀ β, D.hodgeLine β} (hb : ∀ β, b β ≠ 0) (γ : B) :
    FrobTwistMod.of p k (D.hodgeLine γ) (b γ) ≠ 0 := fun h0 ↦ hb γ <| by
  have h1 := congrArg FrobTwistMod.toMod h0
  rw [FrobTwistMod.toMod_of, FrobTwistMod.toMod_zero] at h1; exact h1

/-- Coordinate scalar `partialHasseScalar D b hb β : k` of `partialHasseMap D β` relative to
nonvanishing generators `b β ∈ ω_β`. -/
noncomputable def partialHasseScalar (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (β : B) : k :=
  Classical.choose (existsUnique_smul_of_finrank_one
    (FrobTwistMod.finrank_eq.trans (D.finrank_hodgeLine (σB.symm β)))
    (twist_of_hodge_ne_zero D hb (σB.symm β)) (partialHasseMap D β (b β))).exists

theorem partialHasseMap_apply_basis (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (β : B) :
    partialHasseMap D β (b β) =
      (partialHasseScalar D b hb β) • FrobTwistMod.of p k (D.hodgeLine (σB.symm β)) (b (σB.symm β))
        :=
  (Classical.choose_spec (existsUnique_smul_of_finrank_one
    (FrobTwistMod.finrank_eq.trans (D.finrank_hodgeLine (σB.symm β)))
    (twist_of_hodge_ne_zero D hb (σB.symm β)) (partialHasseMap D β (b β))).exists).symm

theorem partialHasseScalar_eq_iff (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (β : B) (c : k) :
    partialHasseScalar D b hb β = c ↔
      partialHasseMap D β (b β) =
        c • FrobTwistMod.of p k (D.hodgeLine (σB.symm β)) (b (σB.symm β)) :=
  ⟨fun h ↦ h ▸ partialHasseMap_apply_basis D b hb β, fun h ↦
    smul_left_injective k (twist_of_hodge_ne_zero D hb (σB.symm β))
      ((partialHasseMap_apply_basis D b hb β).symm.trans h)⟩

theorem partialHasseScalar_smul (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (u : B → kˣ) (β : B) :
    let b' : ∀ γ, D.hodgeLine γ := fun γ ↦ (u γ : k) • b γ
    let hb' : ∀ γ, b' γ ≠ 0 := fun γ ↦ smul_ne_zero (Units.ne_zero (u γ)) (hb γ)
    partialHasseScalar D b' hb' β =
      ((u (σB.symm β) : k) ^ p)⁻¹ * (u β : k) * partialHasseScalar D b hb β := by
  intro b' hb'; rw [partialHasseScalar_eq_iff]
  have hof : FrobTwistMod.of p k (D.hodgeLine (σB.symm β)) (b' (σB.symm β)) =
      ((u (σB.symm β) : k) ^ p) • FrobTwistMod.of p k (D.hodgeLine (σB.symm β)) (b (σB.symm β))
        := by
    change FrobTwistMod.of p k _ ((u (σB.symm β) : k) • b (σB.symm β)) = _
    rw [(FrobTwistMod.of p k _).map_smulₛₗ]; rfl
  have hu : ((u (σB.symm β) : k) ^ p) ≠ 0 := pow_ne_zero p (Units.ne_zero _)
  calc partialHasseMap D β (b' β)
      = (u β : k) • partialHasseMap D β (b β) := (partialHasseMap D β).map_smul _ _
    _ = ((u β : k) * partialHasseScalar D b hb β) • FrobTwistMod.of p k _ (b (σB.symm β)) := by
        rw [partialHasseMap_apply_basis, smul_smul]
    _ = (((u (σB.symm β) : k) ^ p)⁻¹ * (u β : k) * partialHasseScalar D b hb β) •
          FrobTwistMod.of p k _ (b' (σB.symm β)) := by
        rw [hof, smul_smul]; congr 1
        simp only [mul_assoc, mul_left_comm, inv_mul_cancel₀ hu, mul_one]

theorem partialHasseScalar_smul_of_fix (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (u : B → kˣ) {β : B} (hfix : σB⁻¹ β = β) :
    let b' : ∀ γ, D.hodgeLine γ := fun γ ↦ (u γ : k) • b γ
    let hb' : ∀ γ, b' γ ≠ 0 := fun γ ↦ smul_ne_zero (Units.ne_zero (u γ)) (hb γ)
    partialHasseScalar D b' hb' β = ((u β : k) ^ (p - 1))⁻¹ * partialHasseScalar D b hb β := by
  intro b' hb'; rw [partialHasseScalar_smul D b hb u β, (show σB.symm β = β from hfix)]
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm
  have hu : (u β : k) ≠ 0 := Units.ne_zero _
  have hu1 : (u β : k) ^ (p - 1) ≠ 0 := pow_ne_zero _ hu
  congr 1; conv_lhs => rw [hp1, pow_succ]
  field_simp

theorem partialHasseScalar_eq_zero_iff (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (β : B) :
    (partialHasseScalar D b hb β = 0 ↔ partialHasseMap D β = 0) ∧
      (partialHasseMap D β = 0 ↔ D.hodgeLine β = LinearMap.range (D.fMod β)) := by
  have h1 : partialHasseScalar D b hb β = 0 ↔ partialHasseMap D β = 0 := by
    constructor
    · intro hs; refine LinearMap.ext fun x ↦ ?_
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (b β) (hb β)).mp (D.finrank_hodgeLine β) x
      rw [LinearMap.map_smul, partialHasseMap_apply_basis D b hb β, hs, zero_smul, smul_zero,
        LinearMap.zero_apply]
    · intro hz; rw [partialHasseScalar_eq_iff, hz, LinearMap.zero_apply, zero_smul]
  have hker : partialHasseMap D β = 0 ↔ D.hodgeLine β ≤ LinearMap.ker (D.vMod β) := by
    refine ⟨fun h v hv ↦ LinearMap.mem_ker.mpr (FrobTwistMod.ext ?_), fun h ↦ ?_⟩
    · rw [← partialHasseMap_apply_toMod D β ⟨v, hv⟩]
      exact congrArg Subtype.val (congrArg FrobTwistMod.toMod (LinearMap.congr_fun h ⟨v, hv⟩))
    · refine LinearMap.ext fun ⟨v, hv⟩ ↦ FrobTwistMod.ext (Subtype.ext ?_)
      rw [partialHasseMap_apply_toMod, LinearMap.mem_ker.mp (h hv), FrobTwistMod.toMod_zero]; rfl
  have := D.finite_M_mod β
  refine ⟨h1, hker.trans ?_⟩; rw [D.ker_V_mod_eq_range_F_mod β]
  exact ⟨fun hle ↦ Submodule.eq_of_le_of_finrank_eq hle
    ((D.finrank_hodgeLine β).trans (D.finrank_range_F_mod_eq_one β).symm), fun heq ↦ heq.le⟩

private def hodgeLineCast (D : RMPartialFrobeniusDisplay p W k B σB) {α β : B} (h : α = β) :
    D.hodgeLine α →ₗ[k] D.hodgeLine β where
  toFun x := ⟨cast (congrArg D.mMod h) x.1, by subst h; exact x.2⟩
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

private lemma hodgeLineCast_eq (D : RMPartialFrobeniusDisplay p W k B σB) {α β : B} (h : α = β)
    (x : ∀ γ, D.hodgeLine γ) : hodgeLineCast D h (x α) = x β := by subst h; rfl

private lemma hodgeLineCast_partialHasse_toMod (D : RMPartialFrobeniusDisplay p W k B σB)
    {α β : B} (h : α = β) (h' : σB.symm α = σB.symm β) (y : D.hodgeLine α) :
    hodgeLineCast D h' (partialHasseMap D α y).toMod =
      (partialHasseMap D β (hodgeLineCast D h y)).toMod := by subst h; rfl

/-- Total Hodge Verschiebung map `⨁_β ω_β →ₗ[k] (⨁_β ω_β)^{(p)}`. -/
noncomputable def totalHasseTwistMap (D : RMPartialFrobeniusDisplay p W k B σB) :
    (∀ β, D.hodgeLine β) →ₗ[k] FrobTwistMod p k (∀ β, D.hodgeLine β) :=
  let f : (∀ β, D.hodgeLine β) →ₗ[k] (∀ γ, FrobTwistMod p k (D.hodgeLine γ)) :=
    { toFun := fun x γ ↦ FrobTwistMod.map (hodgeLineCast D (by simp : σB.symm (σB γ) = γ))
        (partialHasseMap D (σB γ) (x (σB γ)))
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, map_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply] }
  (FrobTwistMod.piEquiv (p := p) (k := k) (fun β ↦ D.hodgeLine β)).toLinearMap.comp f

@[simp, grind =] theorem totalHasseTwistMap_apply_toMod_inv
    (D : RMPartialFrobeniusDisplay p W k B σB) (x : ∀ β, D.hodgeLine β) (β : B) :
    (totalHasseTwistMap D x).toMod (σB.symm β) = (partialHasseMap D β (x β)).toMod := by
  rw [totalHasseTwistMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    FrobTwistMod.piEquiv_apply_toMod]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h_inv : σB (σB.symm β) = β := σB.apply_symm_apply β
  rw [FrobTwistMod.map_toMod, hodgeLineCast_partialHasse_toMod D h_inv, hodgeLineCast_eq D h_inv x]

/-- Canonical `k`-basis `β ↦ Pi.single β (b β)` of `∀ β, D.hodgeLine β`. -/
noncomputable def hodgeBasis (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) :
    Module.Basis B k (∀ β, D.hodgeLine β) := by
  refine Module.Basis.mk (v := fun β ↦ Pi.single (M := fun δ ↦ D.hodgeLine δ) β (b β)) ?_ ?_
  · rw [linearIndependent_iff]; intro l hl; ext β
    have hβ := congrFun hl β; rw [Pi.zero_apply] at hβ
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Finset.sum_eq_single β (fun γ _ hγ ↦ by simp [hγ.symm])
        (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h]),
      Pi.smul_apply, Pi.single_eq_same, smul_eq_zero] at hβ
    exact hβ.resolve_right (hb β)
  · intro x _
    have hx : ∀ β, ∃ c : k, c • b β = x β := fun β ↦
      (finrank_eq_one_iff_of_ne_zero' (b β) (hb β)).mp (D.finrank_hodgeLine β) (x β)
    choose c hc using hx
    have hsum : x = ∑ β : B, c β • Pi.single (M := fun δ ↦ D.hodgeLine δ) β (b β) := by
      ext γ; rw [Finset.sum_apply, Finset.sum_eq_single γ (fun β _ hβ ↦ by simp [hβ.symm])
        (fun h ↦ (h (Finset.mem_univ γ)).elim), Pi.smul_apply, Pi.single_eq_same, hc γ]
    rw [hsum]; exact Submodule.sum_mem _ fun β _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

@[simp, grind =] theorem hodgeBasis_apply (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (β : B) :
    hodgeBasis D b hb β = Pi.single (M := fun δ ↦ D.hodgeLine δ) β (b β) := by
  rw [hodgeBasis, Module.Basis.mk_apply]

theorem totalHasseTwistMap_hodgeBasis (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (β : B) :
    totalHasseTwistMap D (hodgeBasis D b hb β) =
      (partialHasseScalar D b hb β) • FrobTwistMod.basis (hodgeBasis D b hb) (σB.symm β) := by
  refine FrobTwistMod.ext (funext fun γ ↦ ?_)
  rw [FrobTwistMod.toMod_smul, FrobTwistMod.basis_apply, FrobTwistMod.toMod_of,
    Pi.smul_apply, hodgeBasis_apply, totalHasseTwistMap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, FrobTwistMod.piEquiv_apply_toMod]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [FrobTwistMod.map_toMod]
  by_cases hγ : γ = σB.symm β
  · subst hγ
    have h_inv : σB (σB.symm β) = β := σB.apply_symm_apply β
    have hs1 : Pi.single (M := fun δ ↦ D.hodgeLine δ) (σB.symm β) (b (σB.symm β)) (σB.symm β) =
        b (σB.symm β) := Pi.single_eq_same _ _
    have hs2 : Pi.single (M := fun δ ↦ D.hodgeLine δ) β (b β) β = b β := Pi.single_eq_same _ _
    rw [hodgeBasis_apply, hs1,
      hodgeLineCast_partialHasse_toMod D h_inv,
      hodgeLineCast_eq D h_inv (Pi.single (M := fun δ ↦ D.hodgeLine δ) β (b β)),
      hs2, partialHasseMap_apply_basis, FrobTwistMod.toMod_smul, FrobTwistMod.toMod_of]
  · have hne : σB γ ≠ β := fun h ↦ hγ (σB.eq_symm_apply.mpr h)
    have hs1 : Pi.single (M := fun δ ↦ D.hodgeLine δ) (σB.symm β) (b (σB.symm β)) γ = 0 :=
      Pi.single_eq_of_ne hγ _
    have hs2 : Pi.single (M := fun δ ↦ D.hodgeLine δ) β (b β) (σB γ) = 0 :=
      Pi.single_eq_of_ne hne _
    rw [hodgeBasis_apply, hs1, smul_zero, hs2, map_zero, FrobTwistMod.toMod_zero, map_zero]

theorem det_totalHasseTwistMap (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) :
    let e := hodgeBasis D b hb; let e' := FrobTwistMod.basis e
    (LinearMap.toMatrix e e' (totalHasseTwistMap D)).det =
        (Equiv.Perm.sign σB : k) * ∏ β : B, partialHasseScalar D b hb β ∧
      (e'.det.compLinearMap (totalHasseTwistMap D)) e =
        (Equiv.Perm.sign σB : k) * ∏ β : B, partialHasseScalar D b hb β := by
  intro e e'
  have hmat : LinearMap.toMatrix e e' (totalHasseTwistMap D) =
      (Matrix.diagonal (partialHasseScalar D b hb)).submatrix σB id := by
    ext γ β
    rw [LinearMap.toMatrix_apply, totalHasseTwistMap_hodgeBasis, map_smul, e'.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Matrix.submatrix_apply, Matrix.diagonal_apply,
      id_eq, Finsupp.single_apply]
    by_cases h1 : σB γ = β
    · have h2 : σB.symm β = γ := σB.symm_apply_eq.mpr h1.symm; simp [h1, h2]
    · have h2 : (Equiv.symm σB) β ≠ γ := fun h ↦ h1 (σB.eq_symm_apply.mp h.symm)
      simp [h1, h2]
  have hdet : (LinearMap.toMatrix e e' (totalHasseTwistMap D)).det =
      (Equiv.Perm.sign σB : k) * ∏ β : B, partialHasseScalar D b hb β := by
    rw [hmat, Matrix.det_permute, Matrix.det_diagonal]
  refine ⟨hdet, ?_⟩
  rw [AlternatingMap.compLinearMap_apply, e'.det_apply,
    show e'.toMatrix (fun β ↦ totalHasseTwistMap D (e β)) =
      LinearMap.toMatrix e e' (totalHasseTwistMap D) from by
        ext _ _; rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply], hdet]

theorem prod_partialHasseScalar_smul (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) (u : B → kˣ) :
    let b' : ∀ γ, D.hodgeLine γ := fun γ ↦ (u γ : k) • b γ
    let hb' : ∀ γ, b' γ ≠ 0 := fun γ ↦ smul_ne_zero (Units.ne_zero (u γ)) (hb γ)
    ∏ β : B, partialHasseScalar D b' hb' β =
      ((∏ β : B, (u β : k)) ^ (p - 1))⁻¹ * ∏ β : B, partialHasseScalar D b hb β := by
  intro b' hb'
  rw [Finset.prod_congr rfl fun β _ ↦ partialHasseScalar_smul D b hb u β,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hperm : ∏ β : B, (u (σB.symm β) : k) ^ p = (∏ β : B, (u β : k)) ^ p := by
    rw [Fintype.prod_equiv σB.symm _ (fun γ ↦ (u γ : k) ^ p) (fun _ ↦ rfl), Finset.prod_pow]
  rw [hperm]
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm
  have hprod_ne : ∏ β : B, (u β : k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun β _ ↦ Units.ne_zero _
  have h1 : (∏ β : B, (u β : k)) ^ (p - 1) ≠ 0 := pow_ne_zero _ hprod_ne
  congr 1; conv_lhs => rw [hp1, pow_succ]
  field_simp

private lemma linearMap_bijective_iff_injective {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module k V₁] [Module.Finite k V₁] [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    (f : V₁ →ₗ[k] V₂) (heq : Module.finrank k V₁ = Module.finrank k V₂) :
    Function.Bijective f ↔ Function.Injective f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp h⟩⟩

theorem prod_partialHasseScalar_ne_zero_iff (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) :
    (∏ β : B, partialHasseScalar D b hb β ≠ 0 ↔
        ∀ β : B, Function.Bijective (partialHasseMap D β)) ∧
      ((∀ β : B, Function.Bijective (partialHasseMap D β)) ↔
        Function.Bijective (totalHasseTwistMap D)) := by
  have h1 : ∀ β, partialHasseScalar D b hb β ≠ 0 ↔ Function.Bijective (partialHasseMap D β) := by
    intro β; have := D.finite_M_mod (σB.symm β)
    have : Module.Finite k (D.hodgeLine β) := let _ := D.finite_M_mod β; inferInstance
    have : Module.Finite k (FrobTwistMod p k (D.hodgeLine (σB.symm β))) :=
      Module.Finite.of_basis (FrobTwistMod.basis (Module.Free.chooseBasis k _))
    rw [linearMap_bijective_iff_injective (partialHasseMap D β)
      (by rw [D.finrank_hodgeLine, FrobTwistMod.finrank_eq, D.finrank_hodgeLine])]
    constructor
    · intro hs; refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (b β) (hb β)).mp (D.finrank_hodgeLine β) x
      rw [LinearMap.map_smul, partialHasseMap_apply_basis D b hb β, smul_smul, smul_eq_zero] at hx
      have hne := twist_of_hodge_ne_zero D hb (σB.symm β)
      rw [(mul_eq_zero.mp (hx.resolve_right hne)).resolve_right hs, zero_smul]
    · intro hinj hs
      exact hb β (hinj (by rw [partialHasseMap_apply_basis D b hb β, hs, zero_smul, map_zero]))
  have hprod : ∏ β : B, partialHasseScalar D b hb β ≠ 0 ↔
      ∀ β : B, Function.Bijective (partialHasseMap D β) := by
    rw [Finset.prod_ne_zero_iff]
    exact ⟨fun h β ↦ (h1 β).mp (h β (Finset.mem_univ β)), fun h β _ ↦ (h1 β).mpr (h β)⟩
  have hbij : (∀ β : B, Function.Bijective (partialHasseMap D β)) ↔
      Function.Bijective (totalHasseTwistMap D) := by
    have : Module.Finite k (∀ β, D.hodgeLine β) := Module.Finite.of_basis (hodgeBasis D b hb)
    have : Module.Finite k (FrobTwistMod p k (∀ β, D.hodgeLine β)) :=
      Module.Finite.of_basis (FrobTwistMod.basis (hodgeBasis D b hb))
    rw [linearMap_bijective_iff_injective (totalHasseTwistMap D) FrobTwistMod.finrank_eq.symm]
    constructor
    · intro hall; refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ funext fun γ ↦ ?_
      have hγ := congrArg (fun z : FrobTwistMod p k (∀ β, D.hodgeLine β) ↦ z.toMod (σB.symm γ)) hx
      rw [FrobTwistMod.toMod_zero, Pi.zero_apply, totalHasseTwistMap_apply_toMod_inv] at hγ
      exact (hall γ).1 ((FrobTwistMod.ext hγ).trans (map_zero _).symm)
    · intro hinj β; have := D.finite_M_mod (σB.symm β)
      have : Module.Finite k (D.hodgeLine β) := let _ := D.finite_M_mod β; inferInstance
      have : Module.Finite k (FrobTwistMod p k (D.hodgeLine (σB.symm β))) :=
        Module.Finite.of_basis (FrobTwistMod.basis (Module.Free.chooseBasis k _))
      refine (linearMap_bijective_iff_injective (partialHasseMap D β)
        (by rw [D.finrank_hodgeLine, FrobTwistMod.finrank_eq, D.finrank_hodgeLine])).mpr
        ((injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_)
      have hx : totalHasseTwistMap D (Pi.single (M := fun δ ↦ D.hodgeLine δ) β v) = 0 := by
        refine FrobTwistMod.ext (funext fun γ ↦ ?_)
        rw [FrobTwistMod.toMod_zero, Pi.zero_apply, totalHasseTwistMap, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, FrobTwistMod.piEquiv_apply_toMod]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [FrobTwistMod.map_toMod]
        by_cases h : σB γ = β
        · have hv0 : partialHasseMap D (σB γ)
              (Pi.single (M := fun δ ↦ D.hodgeLine δ) β v (σB γ)) = 0 := by
            subst h; rw [Pi.single_eq_same, hv]
          rw [hv0, FrobTwistMod.toMod_zero, map_zero]
        · rw [Pi.single_eq_of_ne h, map_zero, FrobTwistMod.toMod_zero, map_zero]
      have h0 := congrFun (hinj (hx.trans (map_zero _).symm)) β
      rw [Pi.single_eq_same] at h0; exact h0
  exact ⟨hprod, hbij⟩

/-- **Goren--Oort partial Hasse invariant theorem**: bundles the exact weight `(…, -1, p, …)`
transformation law, fixed-embedding `p - 1` weight specialization, vanishing criterion, total
Hasse determinant product formula (with `Equiv.Perm.sign σB`), uniform weight `p - 1` of the
product, and ordinariness bijectivity equivalence. -/
theorem gorenOort_partialHasseInvariant_weight (D : RMPartialFrobeniusDisplay p W k B σB)
    (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0) :
    (∀ (u : B → kˣ) (β : B),
      let b' : ∀ γ, D.hodgeLine γ := fun γ ↦ (u γ : k) • b γ
      let hb' : ∀ γ, b' γ ≠ 0 := fun γ ↦ smul_ne_zero (Units.ne_zero (u γ)) (hb γ)
      partialHasseScalar D b' hb' β =
        ((u (σB⁻¹ β) : k) ^ p)⁻¹ * (u β : k) * partialHasseScalar D b hb β) ∧
    (∀ (u : B → kˣ) {β : B}, σB⁻¹ β = β →
      let b' : ∀ γ, D.hodgeLine γ := fun γ ↦ (u γ : k) • b γ
      let hb' : ∀ γ, b' γ ≠ 0 := fun γ ↦ smul_ne_zero (Units.ne_zero (u γ)) (hb γ)
      partialHasseScalar D b' hb' β = ((u β : k) ^ (p - 1))⁻¹ * partialHasseScalar D b hb β) ∧
    (∀ β : B, (partialHasseScalar D b hb β = 0 ↔ partialHasseMap D β = 0) ∧
      (partialHasseMap D β = 0 ↔ D.hodgeLine β = LinearMap.range (D.fMod β))) ∧
    (let e := hodgeBasis D b hb; let e' := FrobTwistMod.basis e
      (LinearMap.toMatrix e e' (totalHasseTwistMap D)).det =
        (Equiv.Perm.sign σB : k) * ∏ β : B, partialHasseScalar D b hb β ∧
      (e'.det.compLinearMap (totalHasseTwistMap D)) e =
        (Equiv.Perm.sign σB : k) * ∏ β : B, partialHasseScalar D b hb β) ∧
    (∀ u : B → kˣ,
      let b' : ∀ γ, D.hodgeLine γ := fun γ ↦ (u γ : k) • b γ
      let hb' : ∀ γ, b' γ ≠ 0 := fun γ ↦ smul_ne_zero (Units.ne_zero (u γ)) (hb γ)
      ∏ β : B, partialHasseScalar D b' hb' β =
        ((∏ β : B, (u β : k)) ^ (p - 1))⁻¹ * ∏ β : B, partialHasseScalar D b hb β) ∧
    ((∏ β : B, partialHasseScalar D b hb β ≠ 0 ↔
        ∀ β : B, Function.Bijective (partialHasseMap D β)) ∧
      ((∀ β : B, Function.Bijective (partialHasseMap D β)) ↔
        Function.Bijective (totalHasseTwistMap D))) :=
  ⟨partialHasseScalar_smul D b hb, fun u _ h ↦ partialHasseScalar_smul_of_fix D b hb u h,
    partialHasseScalar_eq_zero_iff D b hb, det_totalHasseTwistMap D b hb,
    prod_partialHasseScalar_smul D b hb, prod_partialHasseScalar_ne_zero_iff D b hb⟩

end GorenOortHasse

/-! ### 2. Concrete Genus-`2` Witt-Vector Witnesses -/

section GenusTwoWitnesses

private noncomputable def g2F (p : ℕ) [Fact p.Prime] (ord : Bool) :
    (Fin 2 → WittVector p (ZMod p)) →ₛₗ[(WittVector.frobeniusEquiv p (ZMod p)).toRingHom]
      (Fin 2 → WittVector p (ZMod p)) where
  toFun v := let σ := WittVector.frobeniusEquiv p (ZMod p)
    if ord then ![σ (v 0), (p : WittVector p (ZMod p)) * σ (v 1)]
    else ![-(p : WittVector p (ZMod p)) * σ (v 1), σ (v 0)]
  map_add' _ _ := by cases ord <;> exact funext fun i ↦ by fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by
    cases ord <;> exact funext fun i ↦ by fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

private noncomputable def g2V (p : ℕ) [Fact p.Prime] (ord : Bool) :
    (Fin 2 → WittVector p (ZMod p)) →ₛₗ[(WittVector.frobeniusEquiv p (ZMod p)).symm.toRingHom]
      (Fin 2 → WittVector p (ZMod p)) where
  toFun v := let σ := (WittVector.frobeniusEquiv p (ZMod p)).symm
    if ord then ![(p : WittVector p (ZMod p)) * σ (v 0), σ (v 1)]
    else ![(p : WittVector p (ZMod p)) * σ (v 1), -σ (v 0)]
  map_add' _ _ := by
    cases ord <;> exact funext fun i ↦ by fin_cases i <;> simp [mul_add, add_comm]
  map_smul' _ _ := by
    cases ord <;> exact funext fun i ↦ by fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

private lemma g2F_apply (p : ℕ) [Fact p.Prime] (ord : Bool) (v : Fin 2 → WittVector p (ZMod p)) :
    g2F p ord v = let σ := (WittVector.frobeniusEquiv p (ZMod p)).toRingHom
      if ord then ![σ (v 0), (p : WittVector p (ZMod p)) * σ (v 1)]
      else ![-(p : WittVector p (ZMod p)) * σ (v 1), σ (v 0)] := rfl

private lemma g2V_apply (p : ℕ) [Fact p.Prime] (ord : Bool) (v : Fin 2 → WittVector p (ZMod p)) :
    g2V p ord v = let σ := (WittVector.frobeniusEquiv p (ZMod p)).symm.toRingHom
      if ord then ![(p : WittVector p (ZMod p)) * σ (v 0), σ (v 1)]
      else ![(p : WittVector p (ZMod p)) * σ (v 1), -σ (v 0)] := rfl

private lemma witt_frob_zmod_eq (p : ℕ) [Fact p.Prime] (x : WittVector p (ZMod p)) :
    (WittVector.frobeniusEquiv p (ZMod p)) x = x := by
  ext n; rw [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP, ZMod.pow_card]

private lemma witt_frob_symm_zmod_eq (p : ℕ) [Fact p.Prime] (x : WittVector p (ZMod p)) :
    (WittVector.frobeniusEquiv p (ZMod p)).symm x = x :=
  (WittVector.frobeniusEquiv p (ZMod p)).symm_apply_eq.mpr (witt_frob_zmod_eq p x).symm

private lemma g2_fv (p : ℕ) [Fact p.Prime] (ord : Bool) (v : Fin 2 → WittVector p (ZMod p)) :
    g2F p ord (g2V p ord v) = (p : WittVector p (ZMod p)) • v := by
  rw [g2F_apply, g2V_apply]
  cases ord <;> exact funext fun i ↦ by
    fin_cases i <;> simp [witt_frob_zmod_eq, witt_frob_symm_zmod_eq, smul_eq_mul]

private lemma g2_vf (p : ℕ) [Fact p.Prime] (ord : Bool) (v : Fin 2 → WittVector p (ZMod p)) :
    g2V p ord (g2F p ord v) = (p : WittVector p (ZMod p)) • v := by
  rw [g2V_apply, g2F_apply]
  cases ord <;> exact funext fun i ↦ by
    fin_cases i <;> simp [witt_frob_zmod_eq, witt_frob_symm_zmod_eq, smul_eq_mul]

private lemma g2_twist_ker (p : ℕ) [Fact p.Prime] (ord : Bool) :
    let bM := ModPReduction.basis (W := WittVector p (ZMod p)) (p := (p : WittVector p (ZMod p)))
      (k := ZMod p) (red := WittVector.quotientPEquiv)
      (Pi.basisFun (WittVector p (ZMod p)) (Fin 2))
    FrobTwistMod.twistSubmodule p (ZMod p) (Submodule.span (ZMod p) {bM 1}) =
      LinearMap.ker (FrobTwistMod.lift (ModPReduction.mapSemilinear
        (map_natCast (WittVector.frobeniusEquiv p (ZMod p)).toRingHom p)
        RMPartialFrobeniusDisplay.wittVector_red_frob (g2F p ord))) := by
  intro bM; refine Submodule.ext fun ⟨q⟩ ↦ ?_
  obtain ⟨v, rfl⟩ := ModPReduction.mkQuot_surjective q
  have h0 : (Pi.basisFun (WittVector p (ZMod p)) (Fin 2) 0 : Fin 2 → _) = ![1, 0] := by
    funext i; fin_cases i <;> simp
  have h1 : (Pi.basisFun (WittVector p (ZMod p)) (Fin 2) 1 : Fin 2 → _) = ![0, 1] := by
    funext i; fin_cases i <;> simp
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp [smul_eq_mul]
  have hq : ModPReduction.mkQuot (WittVector p (ZMod p)) (p : WittVector p (ZMod p)) (ZMod p)
      WittVector.quotientPEquiv (Fin 2 → WittVector p (ZMod p)) v =
      WittVector.quotientPEquiv (Ideal.Quotient.mk _ (v 0)) • bM 0 +
        WittVector.quotientPEquiv (Ideal.Quotient.mk _ (v 1)) • bM 1 := by
    conv_lhs => rw [hv]
    rw [map_add, ModPReduction.mkQuot_smul, ModPReduction.mkQuot_smul, ModPReduction.basis_apply,
      ModPReduction.basis_apply, h0, h1]
  have hp0 : (WittVector.quotientPEquiv (p := p) (k := ZMod p))
      (Ideal.Quotient.mk _ (p : WittVector p (ZMod p))) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (p : WittVector p (ZMod p)))) ▸
      map_zero WittVector.quotientPEquiv
  have hm0 : ∀ a : WittVector p (ZMod p), WittVector.quotientPEquiv
      (Ideal.Quotient.mk _ ((p : WittVector p (ZMod p)) * a)) = 0 := fun _ ↦ by
    rw [map_mul, map_mul, hp0, zero_mul]
  have hm0' : ∀ a : WittVector p (ZMod p), WittVector.quotientPEquiv
      (Ideal.Quotient.mk _ (-(p : WittVector p (ZMod p)) * a)) = 0 := fun _ ↦ by
    rw [map_mul, map_neg, map_mul, map_neg, hp0, neg_zero, zero_mul]
  have hL : FrobTwistMod.lift (ModPReduction.mapSemilinear
      (map_natCast (WittVector.frobeniusEquiv p (ZMod p)).toRingHom p)
      RMPartialFrobeniusDisplay.wittVector_red_frob (g2F p ord))
      ⟨ModPReduction.mkQuot (WittVector p (ZMod p)) (p : WittVector p (ZMod p)) (ZMod p)
        WittVector.quotientPEquiv (Fin 2 → WittVector p (ZMod p)) v⟩ =
      if ord then (WittVector.quotientPEquiv (Ideal.Quotient.mk _ (v 0)) ^ p) • bM 0
      else (WittVector.quotientPEquiv (Ideal.Quotient.mk _ (v 0)) ^ p) • bM 1 := by
    rw [FrobTwistMod.lift_apply]; dsimp only
    rw [ModPReduction.mapSemilinear_mkQuot]
    cases hord : ord
    · have hg : g2F p false v =
          (-(p : WittVector p (ZMod p)) *
              (WittVector.frobeniusEquiv p (ZMod p)).toRingHom (v 1)) •
            ![1, 0] + ((WittVector.frobeniusEquiv p (ZMod p)).toRingHom (v 0)) • ![0, 1] := by
        rw [g2F_apply]; funext i; fin_cases i <;> simp [smul_eq_mul]
      rw [hg, map_add, ModPReduction.mkQuot_smul, ModPReduction.mkQuot_smul, hm0', zero_smul,
        zero_add, RMPartialFrobeniusDisplay.wittVector_red_frob, ← h1, ← ModPReduction.basis_apply]
      rfl
    · have hg : g2F p true v =
          ((WittVector.frobeniusEquiv p (ZMod p)).toRingHom (v 0)) • ![1, 0] +
            ((p : WittVector p (ZMod p)) *
                (WittVector.frobeniusEquiv p (ZMod p)).toRingHom (v 1)) •
              ![0, 1] := by
        rw [g2F_apply]; funext i; fin_cases i <;> simp [smul_eq_mul]
      rw [hg, map_add, ModPReduction.mkQuot_smul, ModPReduction.mkQuot_smul, hm0, zero_smul,
        add_zero, RMPartialFrobeniusDisplay.wittVector_red_frob, ← h0, ← ModPReduction.basis_apply]
      rfl
  rw [FrobTwistMod.mem_twistSubmodule_iff, LinearMap.mem_ker, hL]
  have hmem_iff : ModPReduction.mkQuot (WittVector p (ZMod p)) (p : WittVector p (ZMod p))
      (ZMod p) WittVector.quotientPEquiv (Fin 2 → WittVector p (ZMod p)) v ∈
      Submodule.span (ZMod p) {bM 1} ↔
      WittVector.quotientPEquiv (Ideal.Quotient.mk _ (v 0)) = 0 := by
    rw [hq]; refine ⟨fun h ↦ ?_, fun hv0 ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
      have h0' := congrArg (fun z ↦ bM.repr z 0) hc
      simp only [map_add, map_smul, bM.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at h0'
      simpa using h0'.symm
    · rw [hv0, zero_smul, zero_add]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [hmem_iff]; cases ord <;> simp [smul_eq_zero, bM.ne_zero]

private noncomputable def genusTwoWittDisplay (p : ℕ) [Fact p.Prime] (σB : Equiv.Perm (Fin 2))
    (ord : Fin 2 → Bool) :
    RMPartialFrobeniusDisplay p (WittVector p (ZMod p)) (ZMod p) (Fin 2) σB :=
  let bM := ModPReduction.basis (W := WittVector p (ZMod p))
    (p := (p : WittVector p (ZMod p))) (k := ZMod p) (red := WittVector.quotientPEquiv)
    (Pi.basisFun (WittVector p (ZMod p)) (Fin 2))
  let _ : ∀ _ : Fin 2, Module.Free (WittVector p (ZMod p)) (Fin 2 → WittVector p (ZMod p)) :=
    fun _ ↦ inferInstance
  RMPartialFrobeniusDisplay.ofWittVector p (ZMod p) (Fin 2) σB
    (fun _ ↦ Fin 2 → WittVector p (ZMod p)) (fun _ ↦ Module.finrank_fin_fun _)
    (fun β ↦ g2F p (ord β)) (fun β ↦ g2V p (ord β))
    (fun β v ↦ g2_fv p (ord β) v) (fun β v ↦ g2_vf p (ord β) v)
    (fun _ ↦ Submodule.span (ZMod p) {bM 1})
    (fun _ ↦ finrank_span_singleton (bM.ne_zero 1)) (fun β ↦ g2_twist_ker p (ord β))

private lemma genusTwoWittDisplay_witness_props (p : ℕ) [Fact p.Prime] (σB : Equiv.Perm (Fin 2))
    (ord : Fin 2 → Bool) :
    let D := genusTwoWittDisplay p σB ord
    ∃ (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0), ∀ β,
      partialHasseScalar D b hb β = if ord β then (1 : ZMod p) else 0 := by
  intro D
  let bM := ModPReduction.basis (W := WittVector p (ZMod p))
    (p := (p : WittVector p (ZMod p))) (k := ZMod p) (red := WittVector.quotientPEquiv)
    (Pi.basisFun (WittVector p (ZMod p)) (Fin 2))
  have hpi1 : (Pi.basisFun (WittVector p (ZMod p)) (Fin 2) 1 : Fin 2 → _) = ![0, 1] := by
    funext i; fin_cases i <;> simp
  let v01 : ∀ β : Fin 2, D.mInt β := fun _ ↦
    (![0, 1] : Fin 2 → WittVector p (ZMod p))
  let v10 : ∀ β : Fin 2, D.mInt β := fun _ ↦
    (![1, 0] : Fin 2 → WittVector p (ZMod p))
  let q01 : ∀ β : Fin 2, D.mMod β := fun β ↦
    ModPReduction.mkQuot (WittVector p (ZMod p)) (p : WittVector p (ZMod p)) (ZMod p)
      D.red (D.mInt β) (v01 β)
  have hmem : ∀ β : Fin 2, q01 β ∈ D.hodgeLine β := fun β ↦ by
    change ModPReduction.mkQuot (WittVector p (ZMod p)) (p : WittVector p (ZMod p)) (ZMod p)
        WittVector.quotientPEquiv (Fin 2 → WittVector p (ZMod p)) ![0, 1] ∈
      Submodule.span (ZMod p) {bM 1}
    rw [← hpi1, ← ModPReduction.basis_apply]; exact Submodule.subset_span rfl
  let b : ∀ β : Fin 2, D.hodgeLine β := fun β ↦ ⟨q01 β, hmem β⟩
  have hb : ∀ β, b β ≠ 0 := fun β h ↦ bM.ne_zero 1 <| by
    have hval : ModPReduction.mkQuot (WittVector p (ZMod p)) (p : WittVector p (ZMod p)) (ZMod p)
        WittVector.quotientPEquiv (Fin 2 → WittVector p (ZMod p)) ![0, 1] = 0 :=
      congrArg Subtype.val h
    rw [ModPReduction.basis_apply, hpi1]; exact hval
  have hg0 : g2V p false ![0, 1] = (p : WittVector p (ZMod p)) • ![1, 0] := by
    rw [g2V_apply]; funext i; fin_cases i <;> simp [smul_eq_mul]
  have hg1 : g2V p true ![0, 1] = ![0, 1] := by
    rw [g2V_apply]; funext i; fin_cases i <;> simp
  refine ⟨b, hb, fun β ↦ ?_⟩
  rw [partialHasseScalar_eq_iff]; refine FrobTwistMod.ext (Subtype.ext ?_)
  rw [partialHasseMap_apply_toMod, FrobTwistMod.toMod_smul, FrobTwistMod.toMod_of]
  change (D.vMod β (q01 β)).toMod = _
  dsimp only [q01]
  rw [D.V_mod_mkQuot_toMod]
  have hV_false : ord β = false →
      D.vInt β (v01 β) = (p : WittVector p (ZMod p)) • v10 (σB.symm β) := by
    intro h; change g2V p (ord β) ![0, 1] = _; rw [h]; exact hg0
  have hV_true : ord β = true → D.vInt β (v01 β) = v01 (σB.symm β) := by
    intro h; change g2V p (ord β) ![0, 1] = _; rw [h]; exact hg1
  cases hord : ord β
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, zero_smul, Submodule.coe_zero]
    rw [hV_false hord, ModPReduction.mkQuot_smul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero, zero_smul]
  · simp only [↓reduceIte, map_one, one_smul]
    rw [hV_true hord]

/-- **Genus-`2` ordinary witness** over `ZMod p` and `WittVector p (ZMod p)` (`h₀ ≠ 0`, `h₁ ≠ 0`,
product `≠ 0`). -/
theorem witness_genusTwo_ordinary (p : ℕ) [Fact p.Prime] (σB : Equiv.Perm (Fin 2)) :
    ∃ (D : RMPartialFrobeniusDisplay.{0, 0, 0, 0} p
        (WittVector p (ZMod p)) (ZMod p) (Fin 2) σB)
      (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0),
      partialHasseScalar D b hb 0 ≠ 0 ∧ partialHasseScalar D b hb 1 ≠ 0 ∧
        ∏ β : Fin 2, partialHasseScalar D b hb β ≠ 0 := by
  obtain ⟨b, hb, hs⟩ := genusTwoWittDisplay_witness_props p σB ![true, true]
  exact ⟨genusTwoWittDisplay p σB ![true, true], b, hb, by simp [hs], by simp [hs],
    by rw [Fin.prod_univ_two, hs 0, hs 1]; simp⟩

/-- **Genus-`2` Goren--Oort non-ordinary stratum witness** (`h₀ = 0`, `h₁ ≠ 0`, product `= 0`). -/
theorem witness_genusTwo_gorenOort_nonOrdinary (p : ℕ) [Fact p.Prime] (σB : Equiv.Perm (Fin 2)) :
    ∃ (D : RMPartialFrobeniusDisplay.{0, 0, 0, 0} p
        (WittVector p (ZMod p)) (ZMod p) (Fin 2) σB)
      (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0),
      partialHasseScalar D b hb 0 = 0 ∧ partialHasseScalar D b hb 1 ≠ 0 ∧
        ∏ β : Fin 2, partialHasseScalar D b hb β = 0 := by
  obtain ⟨b, hb, hs⟩ := genusTwoWittDisplay_witness_props p σB ![false, true]
  exact ⟨genusTwoWittDisplay p σB ![false, true], b, hb, by simp [hs], by simp [hs],
    by rw [Fin.prod_univ_two, hs 0, hs 1]; simp⟩

/-- **Genus-`2` superspecial witness** (`h₀ = 0`, `h₁ = 0`, product `= 0`). -/
theorem witness_genusTwo_superspecial (p : ℕ) [Fact p.Prime] (σB : Equiv.Perm (Fin 2)) :
    ∃ (D : RMPartialFrobeniusDisplay.{0, 0, 0, 0} p
        (WittVector p (ZMod p)) (ZMod p) (Fin 2) σB)
      (b : ∀ β, D.hodgeLine β) (hb : ∀ β, b β ≠ 0),
      partialHasseScalar D b hb 0 = 0 ∧ partialHasseScalar D b hb 1 = 0 ∧
        ∏ β : Fin 2, partialHasseScalar D b hb β = 0 := by
  obtain ⟨b, hb, hs⟩ := genusTwoWittDisplay_witness_props p σB ![false, false]
  exact ⟨genusTwoWittDisplay p σB ![false, false], b, hb, by simp [hs], by simp [hs],
    by rw [Fin.prod_univ_two, hs 0, hs 1]; simp⟩

end GenusTwoWitnesses

end AlgebraicGeometry.RMRosatiSerreTate
