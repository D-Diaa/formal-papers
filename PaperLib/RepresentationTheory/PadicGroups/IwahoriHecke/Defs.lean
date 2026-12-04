module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Tactic.Ring

/-!
# Foundational Carrier Definitions for Iwahori–Bruhat and Hecke Theory

This module establishes the shared foundational structures and homomorphisms for the
Bruhat–Iwahori double-coset decomposition and the Iwahori–Matsumoto Hecke algebra of
$\mathrm{GL}_n(F)$ over discretely valued and non-archimedean local fields:

1. **Integral and Iwahori subgroups**: scalar-extension embedding
   `PadicGroups.integralGLHom : GL (Fin n) 𝒪[F] →* GL (Fin n) F`, its range
   `PadicGroups.integralGLSubgroup F n`, reduction modulo the maximal ideal
   `PadicGroups.residueGLHom : GL (Fin n) 𝒪[F] →* GL (Fin n) 𝓀[F]`, the integral Iwahori preimage
   `PadicGroups.iwahoriIntSubgroup F n`, and the embedded Iwahori subgroup
   `PadicGroups.iwahoriSubgroup F n ≤ GL (Fin n) F`.
2. **Coweights and extended affine Weyl group**: the diagonal cocharacter lattice
   `PadicGroups.CoweightLattice n`, dominant coweights `PadicGroups.IsDominantCoweight`, the
   `2ρ`-pairing `PadicGroups.twoRhoEval`, the semidirect extended affine Weyl group
   `PadicGroups.ExtendedAffineWeyl n = X_*(T_n) ⋊ S_n`, and its monomial matrix homomorphism
   `PadicGroups.monomialGL ϖ : ExtendedAffineWeyl n →* GL (Fin n) F`.
3. **Iwahori–Matsumoto length, reflections, and Hecke basis structure**: closed-form length
   `PadicGroups.iwahoriLength`, simple finite reflections `PadicGroups.simpleFiniteRefl`, the
   lowest-alcove affine reflection `PadicGroups.affineRefl`, the length-zero shift
   `PadicGroups.omegaShift`, and the axiomatic basis interface
   `PadicGroups.IwahoriMatsumotoBasis` with concrete group-algebra witnesses at `q = 1`.

## Main declarations

* `PadicGroups.integralGLHom`, `PadicGroups.integralGLSubgroup`, `PadicGroups.residueGLHom`,
  `PadicGroups.iwahoriIntSubgroup`, `PadicGroups.iwahoriSubgroup`
* `PadicGroups.CoweightLattice`, `PadicGroups.IsDominantCoweight`,
  `PadicGroups.coweightPermAct`, `PadicGroups.twoRhoEval`
* `PadicGroups.ExtendedAffineWeyl`, `PadicGroups.monomialGL`, `PadicGroups.coweightElem`,
  `PadicGroups.finiteWeylElem`, `PadicGroups.simpleFiniteRefl`, `PadicGroups.affineRefl`,
  `PadicGroups.omegaShift`
* `PadicGroups.iwahoriPairLength`, `PadicGroups.iwahoriLength`,
  `PadicGroups.IwahoriMatsumotoBasis`, `PadicGroups.groupAlgebraIwahoriBasis`,
  `PadicGroups.intGroupAlgebraIwahoriBasis`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press,
  Sections 4.6–4.7.
-/

@[expose] public section

namespace PadicGroups

open ValuativeRel IsLocalRing

/-! ### 1. Integral General Linear Subgroup and Iwahori Subgroup -/

section Subgroups

variable (F : Type*) [Field F] [ValuativeRel F]

/-- Entrywise scalar extension `GL_n(𝒪_F) →* GL_n(F)` along `𝒪[F] →+* F`. -/
noncomputable def integralGLHom (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) 𝒪[F] →* Matrix.GeneralLinearGroup (Fin n) F :=
  Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F)

/-- Entrywise scalar extension `GL_n(𝒪_F) →* GL_n(F)` is injective. -/
theorem integralGLHom_injective (n : ℕ) : Function.Injective (integralGLHom F n) := by
  intro g₁ g₂ h
  apply Units.ext
  ext i j
  have hij : (integralGLHom F n g₁).1 i j = (integralGLHom F n g₂).1 i j := by
    rw [h]
  have hval : ((g₁.1 i j : 𝒪[F]) : F) = ((g₂.1 i j : 𝒪[F]) : F) := by
    simpa [integralGLHom] using hij
  exact hval

/-- The maximal compact-type integral general linear subgroup `GL_n(𝒪_F) ≤ GL_n(F)`. -/
noncomputable def integralGLSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (integralGLHom F n).range

/-- Entrywise reduction modulo the maximal ideal `GL_n(𝒪_F) →* GL_n(𝓀_F)`. -/
noncomputable def residueGLHom (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) 𝒪[F] →* Matrix.GeneralLinearGroup (Fin n) 𝓀[F] :=
  Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[F])

/-- The integral Iwahori subgroup inside `GL_n(𝒪_F)`, defined as the preimage of the
upper-triangular Borel subgroup `B_n(𝓀_F)` under reduction modulo `𝓂_F`. -/
noncomputable def iwahoriIntSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :=
  (TauCeti.upperTriangularGroup (Fin n) 𝓀[F]).comap (residueGLHom F n)

/-- Membership in `iwahoriIntSubgroup F n` unfolds to upper-triangularity modulo `𝓂_F`. -/
@[simp]
theorem mem_iwahoriIntSubgroup_iff {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    g ∈ iwahoriIntSubgroup F n ↔ residueGLHom F n g ∈ TauCeti.upperTriangularGroup (Fin n) 𝓀[F] :=
  Iff.rfl

/-- The Iwahori subgroup `I_n(F) ≤ GL_n(F)`, defined as the image in `GL_n(F)` of the preimage of
the upper-triangular Borel subgroup modulo `𝓂_F`. -/
noncomputable def iwahoriSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (iwahoriIntSubgroup F n).map (integralGLHom F n)

/-- Every element of `iwahoriSubgroup F n` lies in `integralGLSubgroup F n`. -/
theorem iwahoriSubgroup_le_integralGLSubgroup (n : ℕ) :
    iwahoriSubgroup F n ≤ integralGLSubgroup F n := by
  rintro g ⟨g₀, _, rfl⟩
  exact ⟨g₀, rfl⟩

/-- `integralGLHom F n g` lies in `iwahoriSubgroup F n` iff `g ∈ iwahoriIntSubgroup F n`. -/
@[simp]
theorem integralGLHom_mem_iwahoriSubgroup_iff {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    integralGLHom F n g ∈ iwahoriSubgroup F n ↔ g ∈ iwahoriIntSubgroup F n :=
  Subgroup.mem_map_iff_mem (integralGLHom_injective F n)

end Subgroups

/-! ### 2. Coweight Lattice, Dominance, and Extended Affine Weyl Group -/

/-- The coweight lattice `X_*(T_n) = (Fin n → ℤ)` of the diagonal torus of `GL_n`. -/
abbrev CoweightLattice (n : ℕ) : Type :=
  Fin n → ℤ

/-- A coweight `μ : Fin n → ℤ` is dominant if `μ_0 ≥ μ_1 ≥ ... ≥ μ_{n-1}`. -/
def IsDominantCoweight {n : ℕ} (μ : CoweightLattice n) : Prop :=
  ∀ i j : Fin n, i ≤ j → μ j ≤ μ i

/-- The zero coweight is dominant. -/
theorem isDominantCoweight_zero (n : ℕ) : IsDominantCoweight (0 : CoweightLattice n) := by
  intro _ _ _
  exact le_rfl

/-- Any constant coweight `fun _ ↦ c` is dominant. -/
theorem isDominantCoweight_const (n : ℕ) (c : ℤ) :
    IsDominantCoweight (fun _ : Fin n ↦ c) := by
  intro _ _ _
  exact le_rfl

/-- The descending staircase coweight `i ↦ (n - 1 - i : ℤ)` is dominant. -/
theorem isDominantCoweight_staircase (n : ℕ) :
    IsDominantCoweight (fun i : Fin n ↦ (n : ℤ) - 1 - (i.val : ℤ)) := by
  intro i j hij
  change (n : ℤ) - 1 - (j.val : ℤ) ≤ (n : ℤ) - 1 - (i.val : ℤ)
  have hij' : (i.val : ℤ) ≤ (j.val : ℤ) := Int.ofNat_le.mpr hij
  omega

/-- Coordinate permutation left action of `S_n` on `CoweightLattice n`:
`(σ • μ)_i = μ_{σ⁻¹(i)}`. -/
def coweightPermAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : CoweightLattice n) :
    CoweightLattice n :=
  fun i ↦ μ (σ⁻¹ i)

@[simp]
theorem coweightPermAct_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : CoweightLattice n)
    (i : Fin n) :
    coweightPermAct σ μ i = μ (σ⁻¹ i) :=
  rfl

@[simp]
theorem coweightPermAct_one {n : ℕ} (μ : CoweightLattice n) :
    coweightPermAct 1 μ = μ := by
  funext i
  simp [coweightPermAct]

theorem coweightPermAct_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (μ : CoweightLattice n) :
    coweightPermAct (σ * τ) μ = coweightPermAct σ (coweightPermAct τ μ) := by
  funext i
  simp [coweightPermAct, mul_inv_rev, Equiv.Perm.mul_apply]

@[simp]
theorem coweightPermAct_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    coweightPermAct σ (0 : CoweightLattice n) = 0 := by
  funext _
  rfl

theorem coweightPermAct_add {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ ν : CoweightLattice n) :
    coweightPermAct σ (μ + ν) = coweightPermAct σ μ + coweightPermAct σ ν := by
  funext _
  rfl

theorem coweightPermAct_neg {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : CoweightLattice n) :
    coweightPermAct σ (-μ) = -coweightPermAct σ μ := by
  funext _
  rfl

/-- Strict upper-triangular index pairs `{(a, b) : Fin n × Fin n | a < b}`. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)

@[simp]
theorem mem_upperPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperPairs n ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- Pairing `⟨2ρ, μ⟩ = ∑_{i < j} (μ_i - μ_j)` with the sum of positive roots of `GL_n`. -/
def twoRhoEval {n : ℕ} (μ : CoweightLattice n) : ℤ :=
  ∑ p ∈ upperPairs n, (μ p.1 - μ p.2)

@[simp]
theorem twoRhoEval_zero (n : ℕ) : twoRhoEval (0 : CoweightLattice n) = 0 := by
  simp [twoRhoEval]

theorem twoRhoEval_add {n : ℕ} (μ ν : CoweightLattice n) :
    twoRhoEval (μ + ν) = twoRhoEval μ + twoRhoEval ν := by
  simp only [twoRhoEval, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- The extended affine Weyl group `W̃_n = X_*(T_n) ⋊ S_n` of `GL_n`. -/
@[ext]
structure ExtendedAffineWeyl (n : ℕ) where
  /-- Translation coweight component `λ ∈ X_*(T_n)`. -/
  coweight : CoweightLattice n
  /-- Finite Weyl permutation component `σ ∈ S_n`. -/
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

namespace ExtendedAffineWeyl

instance instOne (n : ℕ) : One (ExtendedAffineWeyl n) where
  one := ⟨0, 1⟩

instance instMul (n : ℕ) : Mul (ExtendedAffineWeyl n) where
  mul w₁ w₂ := ⟨w₁.coweight + coweightPermAct w₁.perm w₂.coweight, w₁.perm * w₂.perm⟩

instance instInv (n : ℕ) : Inv (ExtendedAffineWeyl n) where
  inv w := ⟨-coweightPermAct w.perm⁻¹ w.coweight, w.perm⁻¹⟩

@[simp]
theorem one_coweight (n : ℕ) : (1 : ExtendedAffineWeyl n).coweight = 0 :=
  rfl

@[simp]
theorem one_perm (n : ℕ) : (1 : ExtendedAffineWeyl n).perm = 1 :=
  rfl

@[simp]
theorem mul_coweight {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    (w₁ * w₂).coweight = w₁.coweight + coweightPermAct w₁.perm w₂.coweight :=
  rfl

@[simp]
theorem mul_perm {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    (w₁ * w₂).perm = w₁.perm * w₂.perm :=
  rfl

@[simp]
theorem inv_coweight {n : ℕ} (w : ExtendedAffineWeyl n) :
    w⁻¹.coweight = -coweightPermAct w.perm⁻¹ w.coweight :=
  rfl

@[simp]
theorem inv_perm {n : ℕ} (w : ExtendedAffineWeyl n) :
    w⁻¹.perm = w.perm⁻¹ :=
  rfl

instance instGroup (n : ℕ) : Group (ExtendedAffineWeyl n) where
  mul_assoc a b c := by
    ext i
    · simp [coweightPermAct_mul, coweightPermAct_add, add_assoc]
    · simp [mul_assoc]
  one_mul a := by
    ext i
    · simp
    · simp
  mul_one a := by
    ext i
    · simp
    · simp
  inv_mul_cancel a := by
    ext i
    · simp [coweightPermAct]
    · simp

end ExtendedAffineWeyl

/-- Pure translation element `(μ, 1) ∈ W̃_n`. -/
def coweightElem {n : ℕ} (μ : CoweightLattice n) : ExtendedAffineWeyl n :=
  ⟨μ, 1⟩

/-- Finite Weyl permutation element `(0, σ) ∈ W̃_n`. -/
def finiteWeylElem {n : ℕ} (σ : Equiv.Perm (Fin n)) : ExtendedAffineWeyl n :=
  ⟨0, σ⟩

@[simp]
theorem coweightElem_zero (n : ℕ) : coweightElem (0 : CoweightLattice n) = 1 :=
  rfl

@[simp]
theorem finiteWeylElem_one (n : ℕ) : finiteWeylElem (1 : Equiv.Perm (Fin n)) = 1 :=
  rfl

theorem coweightElem_add {n : ℕ} (μ ν : CoweightLattice n) :
    coweightElem (μ + ν) = coweightElem μ * coweightElem ν := by
  ext i
  · simp [coweightElem]
  · simp [coweightElem]

theorem finiteWeylElem_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    finiteWeylElem (σ * τ) = finiteWeylElem σ * finiteWeylElem τ := by
  ext i
  · simp [finiteWeylElem]
  · simp [finiteWeylElem]

@[simp]
theorem coweightElem_mul_finiteWeylElem {n : ℕ} (μ : CoweightLattice n)
    (σ : Equiv.Perm (Fin n)) :
    coweightElem μ * finiteWeylElem σ = ⟨μ, σ⟩ := by
  ext i
  · simp [coweightElem, finiteWeylElem]
  · simp [coweightElem, finiteWeylElem]

/-- Monomial matrix embedding `w ↦ diag(ϖ^λ) P_σ` of `ExtendedAffineWeyl n` into `GL_n(F)`. -/
noncomputable def monomialGL {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ} :
    ExtendedAffineWeyl n →* Matrix.GeneralLinearGroup (Fin n) F where
  toFun w := TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) * TauCeti.permutationGL w.perm
  map_one' := by
    simp
  map_mul' w₁ w₂ := by
    have hconj :
        TauCeti.permutationGL (k := F) w₁.perm *
            TauCeti.diagGL (fun i ↦ ϖ ^ (w₂.coweight i)) =
          TauCeti.diagGL (fun i ↦ ϖ ^ (w₂.coweight (w₁.perm⁻¹ i))) *
            TauCeti.permutationGL (k := F) w₁.perm := by
      have h :=
        TauCeti.permutationGL_mul_diagGL_mul_inv (k := F) w₁.perm
          (fun i ↦ ϖ ^ (w₂.coweight i))
      have h' := congrArg (fun x ↦ x * TauCeti.permutationGL (k := F) w₁.perm) h
      simpa [mul_assoc] using h'
    have hdiag :
        (fun i : Fin n ↦ ϖ ^ ((w₁ * w₂).coweight i)) =
          (fun i : Fin n ↦ ϖ ^ (w₁.coweight i)) *
            (fun i : Fin n ↦ ϖ ^ (w₂.coweight (w₁.perm⁻¹ i))) := by
      funext i
      exact zpow_add ϖ (w₁.coweight i) (w₂.coweight (w₁.perm⁻¹ i))
    rw [hdiag, map_mul, ExtendedAffineWeyl.mul_perm, map_mul]
    calc
      (TauCeti.diagGL (fun i ↦ ϖ ^ (w₁.coweight i)) *
          TauCeti.diagGL (fun i ↦ ϖ ^ (w₂.coweight (w₁.perm⁻¹ i)))) *
          (TauCeti.permutationGL (k := F) w₁.perm *
            TauCeti.permutationGL (k := F) w₂.perm)
        = TauCeti.diagGL (fun i ↦ ϖ ^ (w₁.coweight i)) *
            (TauCeti.diagGL (fun i ↦ ϖ ^ (w₂.coweight (w₁.perm⁻¹ i))) *
              TauCeti.permutationGL (k := F) w₁.perm) *
            TauCeti.permutationGL (k := F) w₂.perm := by
            simp [mul_assoc]
      _ = (TauCeti.diagGL (fun i ↦ ϖ ^ (w₁.coweight i)) *
            TauCeti.permutationGL (k := F) w₁.perm) *
            (TauCeti.diagGL (fun i ↦ ϖ ^ (w₂.coweight i)) *
              TauCeti.permutationGL (k := F) w₂.perm) := by
            rw [← hconj]
            simp [mul_assoc]

theorem monomialGL_coweightElem_mul_finiteWeylElem {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ}
    (μ : CoweightLattice n) (σ : Equiv.Perm (Fin n)) :
    monomialGL ϖ (coweightElem μ * finiteWeylElem σ) =
      TauCeti.diagGL (fun i ↦ ϖ ^ (μ i)) * TauCeti.permutationGL σ := by
  simp [monomialGL]

/-! ### 3. Iwahori–Matsumoto Length, Reflections, and Hecke Basis Data -/

/-- Pair contribution `(a, b)` (`a < b`) to the Iwahori–Matsumoto length of `w ∈ W̃_n`. -/
def iwahoriPairLength {n : ℕ} (w : ExtendedAffineWeyl n) (a b : Fin n) : ℕ :=
  if w.perm a < w.perm b then
    (w.coweight (w.perm a) - w.coweight (w.perm b)).natAbs
  else
    (w.coweight (w.perm b) - w.coweight (w.perm a) + 1).natAbs

/-- Closed-form Iwahori–Matsumoto length `ℓ(w)` on `ExtendedAffineWeyl n`. -/
def iwahoriLength {n : ℕ} (w : ExtendedAffineWeyl n) : ℕ :=
  ∑ p ∈ upperPairs n, iwahoriPairLength w p.1 p.2

@[simp]
theorem iwahoriLength_one (n : ℕ) : iwahoriLength (1 : ExtendedAffineWeyl n) = 0 := by
  unfold iwahoriLength
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  simp [iwahoriPairLength, hab]

/-- Simple finite reflection `s_i = (0, swap i (i + 1))` for `i + 1 < n`. -/
def simpleFiniteRefl {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : ExtendedAffineWeyl n :=
  ⟨0, Equiv.swap i ⟨i.val + 1, hi⟩⟩

@[simp]
theorem simpleFiniteRefl_mul_self {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    simpleFiniteRefl i hi * simpleFiniteRefl i hi = 1 := by
  ext k
  · simp [simpleFiniteRefl]
  · simp [simpleFiniteRefl]

/-- Lowest-alcove affine reflection `s_0 = (-e_0 + e_{n-1}, swap 0 (n - 1))` for `2 ≤ n`. -/
def affineRefl (n : ℕ) (hn : 2 ≤ n) : ExtendedAffineWeyl n where
  coweight k := if k.val = 0 then -1 else if k.val = n - 1 then 1 else 0
  perm := Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩

@[simp]
theorem affineRefl_mul_self (n : ℕ) (hn : 2 ≤ n) :
    affineRefl n hn * affineRefl n hn = 1 := by
  have h0ne : n - 1 ≠ 0 := by omega
  ext k
  · simp only [ExtendedAffineWeyl.mul_coweight, ExtendedAffineWeyl.one_coweight, Pi.add_apply,
      Pi.zero_apply, coweightPermAct_apply]
    let z0 : Fin n := ⟨0, by omega⟩
    let zn : Fin n := ⟨n - 1, by omega⟩
    change (affineRefl n hn).coweight k +
        (affineRefl n hn).coweight ((Equiv.swap z0 zn)⁻¹ k) = 0
    rw [Equiv.swap_inv]
    by_cases hk0 : k = z0
    · subst hk0
      rw [Equiv.swap_apply_left]
      simp [affineRefl, z0, zn, h0ne]
    · by_cases hkn : k = zn
      · subst hkn
        rw [Equiv.swap_apply_right]
        simp [affineRefl, z0, zn, h0ne]
      · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkn]
        have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hknv : k.val ≠ n - 1 := fun h ↦ hkn (Fin.ext h)
        simp [affineRefl, hk0v, hknv]
  · simp [affineRefl]

/-- Forward cyclic map `0 ↦ n - 1` and `k + 1 ↦ k` on `Fin n`. -/
def omegaPermFun (n : ℕ) [NeZero n] (k : Fin n) : Fin n :=
  if k.val = 0 then
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  else
    ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩

/-- Inverse cyclic map `n - 1 ↦ 0` and `k ↦ k + 1` on `Fin n`. -/
def omegaPermInv (n : ℕ) [NeZero n] (k : Fin n) : Fin n :=
  if h : k.val + 1 = n then
    ⟨0, NeZero.pos n⟩
  else
    ⟨k.val + 1, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt k.isLt) h⟩

/-- Cyclic permutation `0 ↦ n - 1` and `k + 1 ↦ k` used by the length-zero element `ω_n`. -/
def omegaPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) where
  toFun := omegaPermFun n
  invFun := omegaPermInv n
  left_inv k := by
    have hk : k.val < n := k.isLt
    have hp : 0 < n := NeZero.pos n
    unfold omegaPermFun omegaPermInv
    split_ifs with h0 hn1 hn2
    · exact Fin.ext h0.symm
    · exfalso
      dsimp at hn1
      omega
    · exfalso
      dsimp at hn2
      omega
    · ext
      dsimp
      omega
  right_inv k := by
    have hk : k.val < n := k.isLt
    have hp : 0 < n := NeZero.pos n
    unfold omegaPermFun omegaPermInv
    by_cases hn1 : k.val + 1 = n
    · simp only [hn1, ↓reduceDIte, ↓reduceIte]
      ext
      dsimp
      omega
    · simp only [hn1, ↓reduceDIte]
      simp

theorem omegaPerm_apply_val_zero (n : ℕ) [NeZero n] {k : Fin n} (hk : k.val = 0) :
    (omegaPerm n k).val = n - 1 := by
  simp [omegaPerm, omegaPermFun, hk]

theorem omegaPerm_apply_val_ne_zero (n : ℕ) [NeZero n] {k : Fin n} (hk : k.val ≠ 0) :
    (omegaPerm n k).val = k.val - 1 := by
  simp [omegaPerm, omegaPermFun, hk]

/-- Length-zero fundamental alcove stabilizer generator `ω_n = (e_{n-1}, omegaPerm n)`. -/
def omegaShift (n : ℕ) [NeZero n] : ExtendedAffineWeyl n where
  coweight k := if k.val = n - 1 then 1 else 0
  perm := omegaPerm n

/-- `ω_n` has Iwahori–Matsumoto length `0` for every `n ≥ 1`. -/
@[simp]
theorem iwahoriLength_omegaShift (n : ℕ) [NeZero n] :
    iwahoriLength (omegaShift n) = 0 := by
  unfold iwahoriLength
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases p with ⟨a, b⟩
  have hab : a < b := mem_upperPairs_iff.mp hp
  have habv : a.val < b.val := hab
  have hblt : b.val < n := b.isLt
  have hb0 : b.val ≠ 0 := by omega
  have hpb : (omegaPerm n b).val = b.val - 1 :=
    omegaPerm_apply_val_ne_zero n hb0
  have hbn : (omegaPerm n b).val ≠ n - 1 := by
    rw [hpb]
    omega
  by_cases ha0 : a.val = 0
  · have hpa : (omegaPerm n a).val = n - 1 :=
      omegaPerm_apply_val_zero n ha0
    have hnotlt : ¬ (omegaShift n).perm a < (omegaShift n).perm b := by
      change ¬ omegaPerm n a < omegaPerm n b
      rw [Fin.lt_def, hpa, hpb]
      omega
    unfold iwahoriPairLength
    split_ifs with hlt
    · exact absurd hlt hnotlt
    · simp [omegaShift, hpa, hbn]
  · have hpa : (omegaPerm n a).val = a.val - 1 :=
      omegaPerm_apply_val_ne_zero n ha0
    have hlt : (omegaShift n).perm a < (omegaShift n).perm b := by
      change omegaPerm n a < omegaPerm n b
      rw [Fin.lt_def, hpa, hpb]
      omega
    have han : (omegaPerm n a).val ≠ n - 1 := by
      rw [hpa]
      omega
    unfold iwahoriPairLength
    split_ifs with hlt'
    · simp [omegaShift, han, hbn]
    · exact absurd hlt hlt'

/-- Axiomatic data equipping an `R`-algebra `A` with an Iwahori–Matsumoto basis `{T_w}` indexed by
`ExtendedAffineWeyl n` at parameter `q ∈ R`. Both the group algebra `R[W̃_n]` (`q = 1`) and the
concrete Iwahori convolution algebra `ℋ_R(GL_n(F), I)` (`q = |𝓀_F|`) instantiate this structure. -/
structure IwahoriMatsumotoBasis (R : Type*) [CommRing R] (q : R) (n : ℕ)
    (A : Type*) [Ring A] [Algebra R A] where
  /-- Underlying `R`-linear basis `w ↦ T_w` of `A`. -/
  basis : Module.Basis (ExtendedAffineWeyl n) R A
  /-- Normalization `T_1 = 1`. -/
  basis_one : basis 1 = 1
  /-- Length-additive braid multiplication `T_{w₁} T_{w₂} = T_{w₁ w₂}`. -/
  mul_of_length_add :
    ∀ w₁ w₂ : ExtendedAffineWeyl n,
      iwahoriLength (w₁ * w₂) = iwahoriLength w₁ + iwahoriLength w₂ →
        basis w₁ * basis w₂ = basis (w₁ * w₂)
  /-- Finite simple-reflection quadratic relation `(T_{s_i} + 1)(T_{s_i} - q) = 0`. -/
  quadratic_finite :
    ∀ (i : Fin n) (hi : i.val + 1 < n),
      (basis (simpleFiniteRefl i hi) + 1) *
        (basis (simpleFiniteRefl i hi) - algebraMap R A q) = 0
  /-- Affine simple-reflection quadratic relation `(T_{s_0} + 1)(T_{s_0} - q) = 0`. -/
  quadratic_affine :
    ∀ (hn : 2 ≤ n),
      (basis (affineRefl n hn) + 1) *
        (basis (affineRefl n hn) - algebraMap R A q) = 0

/-- At `q = 1`, the group algebra `MonoidAlgebra R (ExtendedAffineWeyl n)` carries a canonical
`IwahoriMatsumotoBasis`. -/
noncomputable def groupAlgebraIwahoriBasis (R : Type*) [CommRing R] (n : ℕ) :
    IwahoriMatsumotoBasis R 1 n (MonoidAlgebra R (ExtendedAffineWeyl n)) where
  basis := MonoidAlgebra.basis (ExtendedAffineWeyl n) R
  basis_one := by
    simp [MonoidAlgebra.basis_apply, MonoidAlgebra.one_def]
  mul_of_length_add w₁ w₂ _ := by
    simp [MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single]
  quadratic_finite i hi := by
    have hsq :
        MonoidAlgebra.single (simpleFiniteRefl i hi) (1 : R) *
          MonoidAlgebra.single (simpleFiniteRefl i hi) (1 : R) = 1 := by
      rw [MonoidAlgebra.single_mul_single, mul_one, simpleFiniteRefl_mul_self]
      rfl
    simp only [MonoidAlgebra.basis_apply, map_one]
    calc
      (MonoidAlgebra.single (simpleFiniteRefl i hi) (1 : R) + 1) *
          (MonoidAlgebra.single (simpleFiniteRefl i hi) (1 : R) - 1)
        = MonoidAlgebra.single (simpleFiniteRefl i hi) (1 : R) *
            MonoidAlgebra.single (simpleFiniteRefl i hi) (1 : R) - 1 := by
            noncomm_ring
      _ = 0 := sub_eq_zero.mpr hsq
  quadratic_affine hn := by
    have hsq :
        MonoidAlgebra.single (affineRefl n hn) (1 : R) *
          MonoidAlgebra.single (affineRefl n hn) (1 : R) = 1 := by
      rw [MonoidAlgebra.single_mul_single, mul_one, affineRefl_mul_self]
      rfl
    simp only [MonoidAlgebra.basis_apply, map_one]
    calc
      (MonoidAlgebra.single (affineRefl n hn) (1 : R) + 1) *
          (MonoidAlgebra.single (affineRefl n hn) (1 : R) - 1)
        = MonoidAlgebra.single (affineRefl n hn) (1 : R) *
            MonoidAlgebra.single (affineRefl n hn) (1 : R) - 1 := by
            noncomm_ring
      _ = 0 := sub_eq_zero.mpr hsq

/-- Concrete integral group-algebra `IwahoriMatsumotoBasis` over `ℤ` at `q = 1`. -/
noncomputable def intGroupAlgebraIwahoriBasis (n : ℕ) :
    IwahoriMatsumotoBasis ℤ 1 n (MonoidAlgebra ℤ (ExtendedAffineWeyl n)) :=
  groupAlgebraIwahoriBasis ℤ n

end PadicGroups
