/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matsushima Decomposition and Cohomology of Cocompact Unitary Quotients

This module formalizes Matsushima's decomposition of $H^i(\Gamma \backslash X, V_\lambda)$ for
cocompact arithmetic quotients of $X = \mathrm{U}(p, q) / (\mathrm{U}(p) \times \mathrm{U}(q))$
with finite-dimensional coefficients $V_\lambda$: finite cochain-complex cohomology, Cartan
decomposition of $\mathfrak{gl}_{p+q}(\mathbb{C})$, Casimir eigenvalues, Wigner--Kuga vanishing,
Euler--Poincare identities, Poincare duality transfer, zero-binder evaluations, and sharpness
counterexamples.

## Main definitions

- `IsCochainComplex`, `cochainCocycles`, `cochainCoboundaries`, `cochainCohomology`,
  `IsNullHomotopicWithScalar`, `IsCochainIso`, `directSumDiff`, `replicateDiff`.
- `unitarySignature`, `symmetricSpaceComplexDim`, `symmetricSpaceRealDim`, `compactLieSubmodule`,
  `holomorphicTangentSubmodule`, `antiholomorphicTangentSubmodule`, `noncompactTangentSubmodule`,
  `glTwoRho`, `dualWeight`, `casimirEigenvalue`.
- `MatsushimaSpectralComplex`, `MatsushimaDecompositionDatum`, `IsMatsushimaDecomposition`,
  `HasCasimirHomotopy`.

## Main results

- `eulerCharacteristic_cochain_eq_cohomology`, `finrank_cochainCohomology_eq_zero_of_nullHomotopic`.
- `matsushimaDecompositionEquiv`, `matsushima_cohomology_dim_eq_sum_multiplicity`,
  `matsushima_cohomology_dim_eq_sum_casimirMatched`,
  `matsushima_eulerCharacteristic_eq_sum_multiplicity`, `matsushima_poincare_symmetry_dim`,
  `matsushima_eulerCharacteristic_parity_of_poincare`.

## References

- Y. Matsushima, *On the first Betti number of compact quotient spaces of higher-dimensional
  symmetric spaces*, Ann. of Math. (2) 75 (1962), 312--330, MR0158411.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., Math. Surveys Monogr. 67, AMS, 2000, Ch. I--II, VII,
  ISBN 0-8218-0851-6, MR1721403.

All declarations compile strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace PaperLib.RepresentationTheory.UnitaryDiscrete

universe u

/-! ### Finite Cochain Complexes, Cohomology, Wigner Vanishing, and Direct Sums -/

section CochainComplexes

variable {𝕜 : Type*} [Field 𝕜] {N : ℕ}
variable {C : Fin (N + 1) → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module 𝕜 (C i)]

/-- A family of linear maps `d i : C i.castSucc →ₗ[𝕜] C i.succ` forms a cochain complex if
every composition of consecutive differentials vanishes. -/
@[expose] def IsCochainComplex (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) : Prop :=
  ∀ (i j : Fin N) (h : i.succ = j.castSucc) (x : C i.castSucc),
    d j (Eq.mp (congrArg C h) (d i x)) = 0

/-- Degree-`i` cocycles `Z^i(C, d) ≤ C i`: `ker (d j)` at `j.castSucc`, and `⊤` at `Fin.last N`. -/
@[expose] def cochainCocycles (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) (i : Fin (N + 1)) :
    Submodule 𝕜 (C i) :=
  Fin.lastCases (motive := fun k ↦ Submodule 𝕜 (C k)) ⊤ (fun j ↦ LinearMap.ker (d j)) i

/-- Degree-`i` coboundaries `B^i(C, d) ≤ C i`: `⊥` at `0`, and `range (d j)` at `j.succ`. -/
@[expose] def cochainCoboundaries (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) (i : Fin (N + 1)) :
    Submodule 𝕜 (C i) :=
  Fin.cases (motive := fun k ↦ Submodule 𝕜 (C k)) ⊥ (fun j ↦ LinearMap.range (d j)) i

/-- Every coboundary in a cochain complex is a cocycle: `B^i ≤ Z^i`. -/
theorem cochainCoboundaries_le_cocycles {d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ}
    (hd : IsCochainComplex d) (i : Fin (N + 1)) :
    cochainCoboundaries d i ≤ cochainCocycles d i := by
  refine Fin.cases (by simp [cochainCoboundaries]) (fun j ↦ ?_) i
  have hgen : ∀ (m : Fin (N + 1)) (hm : j.succ = m) (x : C j.castSucc),
      Eq.mp (congrArg C hm) (d j x) ∈ cochainCocycles d m := fun m ↦
    Fin.lastCases (fun _ _ ↦ by simp [cochainCocycles])
      (fun k hm x ↦ by simpa [cochainCocycles, LinearMap.mem_ker] using hd j k hm x) m
  rintro _ ⟨x, rfl⟩; exact hgen j.succ rfl x

/-- Degree-`i` cohomology space `H^i(C, d) = Z^i / (B^i ∩ Z^i)`. -/
abbrev cochainCohomology (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) (i : Fin (N + 1)) :
    Type _ :=
  cochainCocycles d i ⧸ (cochainCoboundaries d i).comap (cochainCocycles d i).subtype

/-- For a finite-dimensional cochain complex, `dim H^i + dim B^i = dim Z^i`. -/
theorem finrank_cochainCohomology_eq_sub [∀ i, FiniteDimensional 𝕜 (C i)]
    {d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ} (hd : IsCochainComplex d)
    (i : Fin (N + 1)) :
    Module.finrank 𝕜 (cochainCohomology d i) + Module.finrank 𝕜 (cochainCoboundaries d i) =
    Module.finrank 𝕜 (cochainCocycles d i) := by
  have hq := Submodule.finrank_quotient_add_finrank
    ((cochainCoboundaries d i).comap (cochainCocycles d i).subtype)
  rwa [LinearEquiv.finrank_eq
    (Submodule.comapSubtypeEquivOfLe (cochainCoboundaries_le_cocycles hd i))] at hq

/-- Rank-nullity for `d i`: `dim Z^i + dim B^{i+1} = dim C^i`. -/
theorem finrank_cocycles_add_coboundaries_succ [∀ i, FiniteDimensional 𝕜 (C i)]
    (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) (i : Fin N) :
    Module.finrank 𝕜 (cochainCocycles d i.castSucc) +
      Module.finrank 𝕜 (cochainCoboundaries d i.succ) = Module.finrank 𝕜 (C i.castSucc) := by
  rw [cochainCocycles, Fin.lastCases_castSucc, cochainCoboundaries, Fin.cases_succ, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (d i)

/-- The alternating sum of cochain dimensions `∑_{i=0}^N (-1)^i dim C^i`. -/
@[expose] noncomputable def eulerCharacteristicCochain (C : Fin (N + 1) → Type*)
    [∀ i, AddCommGroup (C i)] [∀ i, Module 𝕜 (C i)] : ℤ :=
  ∑ i : Fin (N + 1), (-1 : ℤ) ^ i.val * (Module.finrank 𝕜 (C i) : ℤ)

/-- The alternating sum of cohomology dimensions `∑_{i=0}^N (-1)^i dim H^i(C, d)`. -/
@[expose] noncomputable def eulerCharacteristicCohomology
    (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) : ℤ :=
  ∑ i : Fin (N + 1), (-1 : ℤ) ^ i.val * (Module.finrank 𝕜 (cochainCohomology d i) : ℤ)

/-- **Euler--Poincare identity**: for every finite-dimensional cochain complex `(C, d)`, the
alternating sum of cochain dimensions equals the alternating sum of cohomology dimensions. -/
theorem eulerCharacteristic_cochain_eq_cohomology [∀ i, FiniteDimensional 𝕜 (C i)]
    {d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ} (hd : IsCochainComplex d) :
    eulerCharacteristicCochain (𝕜 := 𝕜) C = eulerCharacteristicCohomology d := by
  unfold eulerCharacteristicCochain eulerCharacteristicCohomology
  have hH : ∀ i : Fin (N + 1), (Module.finrank 𝕜 (cochainCohomology d i) : ℤ) =
      (Module.finrank 𝕜 (cochainCocycles d i) : ℤ) -
        (Module.finrank 𝕜 (cochainCoboundaries d i) : ℤ) := fun i ↦ by
    have h := finrank_cochainCohomology_eq_sub hd i; omega
  have hB0 : Module.finrank 𝕜 (cochainCoboundaries d 0) = 0 := by
    rw [cochainCoboundaries, Fin.cases_zero]; exact finrank_bot 𝕜 (C 0)
  have hZN : Module.finrank 𝕜 (cochainCocycles d (Fin.last N)) =
      Module.finrank 𝕜 (C (Fin.last N)) := by
    rw [cochainCocycles, Fin.lastCases_last]; exact finrank_top 𝕜 (C (Fin.last N))
  simp_rw [hH, mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, hB0, hZN, Nat.cast_zero,
    mul_zero, zero_add]
  have hRN : ∀ i : Fin N,
      (-1 : ℤ) ^ i.val * (Module.finrank 𝕜 (C i.castSucc) : ℤ) =
        (-1 : ℤ) ^ i.val * (Module.finrank 𝕜 (cochainCocycles d i.castSucc) : ℤ) -
          (-1 : ℤ) ^ (i.val + 1) * (Module.finrank 𝕜 (cochainCoboundaries d i.succ) : ℤ) := by
    intro i
    have h := finrank_cocycles_add_coboundaries_succ d i
    have hpow : (-1 : ℤ) ^ (i.val + 1) = -((-1 : ℤ) ^ i.val) := by rw [pow_succ]; ring
    have hcast : (Module.finrank 𝕜 (C i.castSucc) : ℤ) =
        (Module.finrank 𝕜 (cochainCocycles d i.castSucc) : ℤ) +
          (Module.finrank 𝕜 (cochainCoboundaries d i.succ) : ℤ) := by omega
    rw [hpow, hcast]; ring
  simp_rw [hRN, Finset.sum_sub_distrib]; ring

/-- A scalar `c : 𝕜` is null-homotopic on `(C, d)` if there exists a degree-`-1` contracting
homotopy `h` with `d h + h d = c · Id` in every degree. -/
@[expose] def IsNullHomotopicWithScalar (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) (c : 𝕜) :
    Prop :=
  ∃ h : ∀ i : Fin N, C i.succ →ₗ[𝕜] C i.castSucc,
    ∀ i : Fin (N + 1),
      Fin.cases (motive := fun k ↦ C k →ₗ[𝕜] C k) 0 (fun j ↦ (d j).comp (h j)) i +
      Fin.lastCases (motive := fun k ↦ C k →ₗ[𝕜] C k) 0 (fun j ↦ (h j).comp (d j)) i =
        c • LinearMap.id

/-- **Wigner's lemma (algebraic form)**: if a nonzero scalar `c ≠ 0` is null-homotopic on a
cochain complex `(C, d)`, then every cohomology space `H^i(C, d)` is subsingleton (zero). -/
theorem cochainCohomology_subsingleton_of_nullHomotopic
    {d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ} {c : 𝕜} (hc : c ≠ 0)
    (hnull : IsNullHomotopicWithScalar d c) (i : Fin (N + 1)) :
    Subsingleton (cochainCohomology d i) := by
  rcases hnull with ⟨h, hhom⟩
  have hle : (⊤ : Submodule 𝕜 (cochainCocycles d i)) ≤
      (cochainCoboundaries d i).comap (cochainCocycles d i).subtype := by
    intro z _; rw [Submodule.mem_comap, Submodule.coe_subtype]
    have hzx := LinearMap.congr_fun (hhom i) z.1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hzx
    have hright :
        Fin.lastCases (motive := fun k ↦ C k →ₗ[𝕜] C k) 0 (fun j ↦ (h j).comp (d j)) i z.1 = 0 := by
      revert z; refine Fin.lastCases (fun _ ↦ by simp) (fun j z ↦ ?_) i
      have hz : d j z.1 = 0 := by simpa [cochainCocycles, LinearMap.mem_ker] using z.2
      simp [hz]
    rw [hright, add_zero] at hzx
    have hmem : ∀ (k : Fin (N + 1)) (v : C k),
        Fin.cases (motive := fun m ↦ C m →ₗ[𝕜] C m) 0 (fun j ↦ (d j).comp (h j)) k v = c • v →
        v ∈ cochainCoboundaries d k := fun k ↦
      Fin.cases (fun v hv ↦ by
        simp only [Fin.cases_zero, LinearMap.zero_apply] at hv
        have hv0 : v = 0 := by simpa [inv_smul_smul₀ hc] using congrArg (c⁻¹ • ·) hv.symm
        simp [cochainCoboundaries, hv0])
      (fun j v hv ↦ by
        simp only [Fin.cases_succ, LinearMap.comp_apply] at hv
        simp only [cochainCoboundaries, Fin.cases_succ, LinearMap.mem_range]
        exact ⟨c⁻¹ • h j v, by rw [map_smul, hv, inv_smul_smul₀ hc]⟩) k
    exact hmem i z.1 hzx
  rw [cochainCohomology, top_unique hle]; exact Submodule.Quotient.subsingleton_iff.mpr rfl

/-- Dimension form of Wigner's lemma: if `c ≠ 0` is null-homotopic on `(C, d)`, then
`dim H^i(C, d) = 0` for every degree `i`. -/
theorem finrank_cochainCohomology_eq_zero_of_nullHomotopic
    {d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ} {c : 𝕜} (hc : c ≠ 0)
    (hnull : IsNullHomotopicWithScalar d c) (i : Fin (N + 1)) :
    Module.finrank 𝕜 (cochainCohomology d i) = 0 := by
  have _ := cochainCohomology_subsingleton_of_nullHomotopic hc hnull i
  exact Module.finrank_zero_of_subsingleton

/-- A degreewise family of linear equivalences `φ i : C i ≃ₗ[𝕜] D i` is a cochain isomorphism if
it intertwines `dC` and `dD` in every degree. -/
@[expose] def IsCochainIso {D : Fin (N + 1) → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module 𝕜 (D i)]
    (dC : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ)
    (dD : ∀ i : Fin N, D i.castSucc →ₗ[𝕜] D i.succ)
    (φ : ∀ i : Fin (N + 1), C i ≃ₗ[𝕜] D i) : Prop :=
  ∀ (i : Fin N) (x : C i.castSucc), φ i.succ (dC i x) = dD i (φ i.castSucc x)

private lemma isCochainComplex_of_iso
    {D : Fin (N + 1) → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module 𝕜 (D i)]
    {dC : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ}
    {dD : ∀ i : Fin N, D i.castSucc →ₗ[𝕜] D i.succ}
    {φ : ∀ i : Fin (N + 1), C i ≃ₗ[𝕜] D i} (hφ : IsCochainIso dC dD φ)
    (hdD : IsCochainComplex dD) : IsCochainComplex dC := fun i j hij x ↦ by
  apply (φ j.succ).injective; rw [map_zero, hφ j]
  have hcomm : ∀ (a b : Fin (N + 1)) (hab : a = b) (v : C a),
      φ b (Eq.mp (congrArg C hab) v) = Eq.mp (congrArg D hab) (φ a v) := fun _ _ hab _ ↦ by
    subst hab; rfl
  rw [hcomm i.succ j.castSucc hij (dC i x), hφ i x]; exact hdD i j hij (φ i.castSucc x)

/-- Induced linear equivalence on degree-`i` cohomology from a cochain isomorphism `φ`. -/
noncomputable def cochainCohomologyEquivOfIso
    {D : Fin (N + 1) → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module 𝕜 (D i)]
    {dC : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ}
    {dD : ∀ i : Fin N, D i.castSucc →ₗ[𝕜] D i.succ}
    {φ : ∀ i : Fin (N + 1), C i ≃ₗ[𝕜] D i} (hφ : IsCochainIso dC dD φ)
    (i : Fin (N + 1)) :
    cochainCohomology dC i ≃ₗ[𝕜] cochainCohomology dD i := by
  have hZ : (cochainCocycles dC i).map (φ i : C i →ₗ[𝕜] D i) = cochainCocycles dD i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · ext y; simp only [cochainCocycles, Fin.lastCases_last, Submodule.mem_map, Submodule.mem_top,
        true_and, LinearEquiv.coe_coe, iff_true]
      exact ⟨(φ (Fin.last N)).symm y, (φ (Fin.last N)).apply_symm_apply y⟩
    · ext y
      simp only [cochainCocycles, Fin.lastCases_castSucc, Submodule.mem_map, LinearMap.mem_ker,
        LinearEquiv.coe_coe]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, ← hφ j x, hx, map_zero], fun hy ↦
        ⟨(φ j.castSucc).symm y, (φ j.succ).injective (by
          rw [hφ j, (φ j.castSucc).apply_symm_apply, hy, map_zero]),
          (φ j.castSucc).apply_symm_apply y⟩⟩
  have hB : (cochainCoboundaries dC i).map (φ i : C i →ₗ[𝕜] D i) = cochainCoboundaries dD i := by
    refine Fin.cases (by simp [cochainCoboundaries]) (fun j ↦ ?_) i
    ext y; simp only [cochainCoboundaries, Fin.cases_succ, Submodule.mem_map, LinearMap.mem_range,
      LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨u, rfl⟩, hxy⟩ ↦ ⟨φ j.castSucc u, (hφ j u).symm.trans hxy⟩,
      fun ⟨v, hv⟩ ↦ ⟨dC j ((φ j.castSucc).symm v), ⟨(φ j.castSucc).symm v, rfl⟩, by
        rw [hφ j, (φ j.castSucc).apply_symm_apply, hv]⟩⟩
  let eZ : cochainCocycles dC i ≃ₗ[𝕜] cochainCocycles dD i :=
    (φ i).submoduleMap (cochainCocycles dC i) ≪≫ₗ LinearEquiv.ofEq _ _ hZ
  have hsub : ((cochainCoboundaries dC i).comap (cochainCocycles dC i).subtype).map
      (eZ : cochainCocycles dC i →ₗ[𝕜] cochainCocycles dD i) =
      (cochainCoboundaries dD i).comap (cochainCocycles dD i).subtype := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe]
    refine ⟨fun ⟨⟨x, _⟩, hxB, hxy⟩ ↦ hB ▸ ⟨x, hxB, congrArg Subtype.val hxy⟩, fun hyB ↦ ?_⟩
    rcases hB ▸ hyB with ⟨x, hxB, hxy⟩; rcases hZ ▸ hy with ⟨x', hx'Z, hx'y⟩
    exact ⟨⟨x, ((φ i).injective (hx'y.trans hxy.symm)) ▸ hx'Z⟩, hxB, Subtype.ext hxy⟩
  exact Submodule.Quotient.equiv _ _ eZ hsub

/-- Cochain isomorphisms preserve cohomology dimensions in every degree. -/
theorem finrank_cochainCohomology_eq_of_iso
    {D : Fin (N + 1) → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module 𝕜 (D i)]
    {dC : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ}
    {dD : ∀ i : Fin N, D i.castSucc →ₗ[𝕜] D i.succ}
    {φ : ∀ i : Fin (N + 1), C i ≃ₗ[𝕜] D i} (hφ : IsCochainIso dC dD φ)
    (i : Fin (N + 1)) :
    Module.finrank 𝕜 (cochainCohomology dC i) = Module.finrank 𝕜 (cochainCohomology dD i) :=
  LinearEquiv.finrank_eq (cochainCohomologyEquivOfIso hφ i)

section DirectSumComplex

variable {α : Type*} {F : α → Fin (N + 1) → Type*}
variable [∀ a i, AddCommGroup (F a i)] [∀ a i, Module 𝕜 (F a i)]

/-- Componentwise differential on a direct-product family of cochain complexes. -/
@[expose]
def directSumDiff (d : ∀ a : α, ∀ i : Fin N, F a i.castSucc →ₗ[𝕜] F a i.succ)
    (i : Fin N) : (∀ a : α, F a i.castSucc) →ₗ[𝕜] (∀ a : α, F a i.succ) where
  toFun v a := d a i (v a)
  map_add' v w := by ext a; exact map_add (d a i) (v a) (w a)
  map_smul' r v := by ext a; exact map_smul (d a i) r (v a)

private lemma mp_pi_apply {β : Type*} {G : α → β → Type*} {x y : β} (h : x = y)
    (f : ∀ a, G a x) (a : α) :
    Eq.mp (congrArg (fun k ↦ ∀ b, G b k) h) f a = Eq.mp (congrArg (G a) h) (f a) := by
  subst h; rfl

/-- The componentwise differential of a family of cochain complexes is a cochain complex. -/
theorem isCochainComplex_directSumDiff
    {d : ∀ a : α, ∀ i : Fin N, F a i.castSucc →ₗ[𝕜] F a i.succ}
    (hd : ∀ a, IsCochainComplex (d a)) :
    IsCochainComplex (C := fun i ↦ ∀ a, F a i) (directSumDiff d) := fun i j hij x ↦ by
  ext a
  change d a j ((Eq.mp (congrArg (fun k ↦ ∀ b, F b k) hij) (directSumDiff d i x)) a) = 0
  rw [mp_pi_apply hij (directSumDiff d i x) a]
  exact hd a i j hij (x a)

/-- Canonical linear equivalence `H^i(∏_a F_a) ≃ₗ[𝕜] ∏_a H^i(F_a)`. -/
noncomputable def directSumCohomologyEquiv
    (d : ∀ a : α, ∀ i : Fin N, F a i.castSucc →ₗ[𝕜] F a i.succ) (i : Fin (N + 1)) :
    cochainCohomology (C := fun k ↦ ∀ a, F a k) (directSumDiff d) i ≃ₗ[𝕜]
      (∀ a : α, cochainCohomology (d a) i) := by
  have hmemZ : ∀ v : (∀ a, F a i),
      v ∈ cochainCocycles (C := fun k ↦ ∀ a, F a k) (directSumDiff d) i ↔
        ∀ a, v a ∈ cochainCocycles (d a) i :=
    Fin.lastCases (fun _ ↦ by simp [cochainCocycles])
      (fun j v ↦ by simp [cochainCocycles, LinearMap.mem_ker, funext_iff, directSumDiff]) i
  have hmemB : ∀ v : (∀ a, F a i),
      v ∈ cochainCoboundaries (C := fun k ↦ ∀ a, F a k) (directSumDiff d) i ↔
        ∀ a, v a ∈ cochainCoboundaries (d a) i :=
    Fin.cases (fun v ↦ by simp [cochainCoboundaries, funext_iff]) (fun j v ↦ by
      simp only [cochainCoboundaries, Fin.cases_succ, LinearMap.mem_range]
      exact ⟨fun ⟨u, hu⟩ a ↦ ⟨u a, congrFun hu a⟩,
        fun h ↦ let ⟨u, hu⟩ := Classical.axiomOfChoice h; ⟨u, funext hu⟩⟩) i
  let f : cochainCocycles (C := fun k ↦ ∀ a, F a k) (directSumDiff d) i →ₗ[𝕜]
      (∀ a : α, cochainCohomology (d a) i) :=
    { toFun := fun z a ↦ Submodule.Quotient.mk ⟨z.1 a, (hmemZ z.1).mp z.2 a⟩
      map_add' := fun _ _ ↦ by ext a; rfl
      map_smul' := fun _ _ ↦ by ext a; rfl }
  have hker : LinearMap.ker f =
      (cochainCoboundaries (C := fun k ↦ ∀ a, F a k) (directSumDiff d) i).comap
        (cochainCocycles (C := fun k ↦ ∀ a, F a k) (directSumDiff d) i).subtype := by
    ext z
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hmemB]
    exact ⟨fun hz a ↦ by simpa [f, Submodule.Quotient.mk_eq_zero] using congrFun hz a,
      fun hz ↦ funext fun a ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hz a)⟩
  have hsurj : Function.Surjective f := fun q ↦ by
    choose x hx using fun a ↦ Submodule.Quotient.mk_surjective _ (q a)
    exact ⟨⟨fun a ↦ (x a).1, (hmemZ _).mpr (fun a ↦ (x a).2)⟩, funext hx⟩
  exact Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective f hsurj

/-- Finite direct-sum additivity of cohomology dimensions:
`dim H^i(⨁_a F_a) = ∑_a dim H^i(F_a)`. -/
theorem finrank_directSumCohomology_eq_sum [Fintype α] [∀ a i, FiniteDimensional 𝕜 (F a i)]
    (d : ∀ a : α, ∀ i : Fin N, F a i.castSucc →ₗ[𝕜] F a i.succ) (i : Fin (N + 1)) :
    Module.finrank 𝕜 (cochainCohomology (C := fun k ↦ ∀ a, F a k) (directSumDiff d) i) =
      ∑ a : α, Module.finrank 𝕜 (cochainCohomology (d a) i) := by
  rw [LinearEquiv.finrank_eq (directSumCohomologyEquiv d i), Module.finrank_pi_fintype 𝕜]

/-- The `m`-fold replicated differential on `Fin m → C i`. -/
@[expose]
def replicateDiff (m : ℕ) (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) :
    ∀ i : Fin N, (Fin m → C i.castSucc) →ₗ[𝕜] (Fin m → C i.succ) :=
  directSumDiff (F := fun (_ : Fin m) k ↦ C k) (fun _ ↦ d)

/-- Replication scales cohomology dimension by the multiplicity `m`:
`dim H^i(C^{⊕ m}) = m · dim H^i(C)`. -/
theorem finrank_replicateCohomology_eq_mul [∀ i, FiniteDimensional 𝕜 (C i)] (m : ℕ)
    (d : ∀ i : Fin N, C i.castSucc →ₗ[𝕜] C i.succ) (i : Fin (N + 1)) :
    Module.finrank 𝕜 (cochainCohomology (C := fun k ↦ Fin m → C k) (replicateDiff m d) i) =
      m * Module.finrank 𝕜 (cochainCohomology d i) := by
  rw [replicateDiff, finrank_directSumCohomology_eq_sum (F := fun (_ : Fin m) k ↦ C k)]; simp

end DirectSumComplex

end CochainComplexes

/-! ### Signature, Cartan Decomposition, and Casimir Eigenvalues for `U(p, q)` -/

section UnitaryCartan

/-- Signature vector `ε : Fin (p + q) → ℤˣ` of `U(p, q)`: `+1` on the first `p` coordinates and
`-1` on the remaining `q` coordinates. -/
@[expose]
def unitarySignature (p q : ℕ) (i : Fin (p + q)) : ℤˣ :=
  if i.val < p then 1 else -1

/-- Complex dimension `p * q` of the Hermitian symmetric space `U(p, q) / (U(p) × U(q))`. -/
abbrev symmetricSpaceComplexDim (p q : ℕ) : ℕ := p * q

/-- Real dimension `2 * (p * q)` of the Hermitian symmetric space `U(p, q) / (U(p) × U(q))`. -/
abbrev symmetricSpaceRealDim (p q : ℕ) : ℕ := 2 * (p * q)

private noncomputable def matrixSupportEquiv {n : ℕ} (P : Fin n → Fin n → Prop) [DecidableRel P]
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hS : ∀ A, A ∈ S ↔ ∀ i j, ¬ P i j → A i j = 0) :
    S ≃ₗ[ℂ] ({x : Fin n × Fin n // P x.1 x.2} → ℂ) where
  toFun A x := A.1 x.1.1 x.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦ if h : P i j then f ⟨(i, j), h⟩ else 0,
    (hS _).mpr fun i j hP ↦ by simp [Matrix.of_apply, hP]⟩
  left_inv A := by
    ext i j; change (if h : P i j then A.1 i j else 0) = A.1 i j
    split_ifs with h
    · rfl
    · exact ((hS A.1).mp A.2 i j h).symm
  right_inv f := by
    ext x; change (if h : P x.1.1 x.1.2 then f ⟨(x.1.1, x.1.2), h⟩ else 0) = f x; simp [x.2]

private lemma finrank_matrixSupportSubmodule {n : ℕ} (P : Fin n → Fin n → Prop) [DecidableRel P]
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hS : ∀ A, A ∈ S ↔ ∀ i j, ¬ P i j → A i j = 0) :
    Module.finrank ℂ S = Fintype.card {x : Fin n × Fin n // P x.1 x.2} := by
  rw [LinearEquiv.finrank_eq (matrixSupportEquiv P hS), Module.finrank_pi]

/-- Complexified maximal compact Lie subalgebra `𝔨_ℂ = 𝔤𝔩_p(ℂ) ⊕ 𝔤𝔩_q(ℂ)` inside
`𝔤𝔩_{p+q}(ℂ)`. -/
@[expose] def compactLieSubmodule (p q : ℕ) :
    Submodule ℂ (Matrix (Fin (p + q)) (Fin (p + q)) ℂ) where
  carrier := {A | ∀ i j, unitarySignature p q i ≠ unitarySignature p q j → A i j = 0}
  add_mem' {A B} hA hB i j h := by simp [hA i j h, hB i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA i j h := by simp [hA i j h]

/-- Holomorphic noncompact tangent subspace `𝔭^+` inside `𝔤𝔩_{p+q}(ℂ)`. -/
@[expose] def holomorphicTangentSubmodule (p q : ℕ) :
    Submodule ℂ (Matrix (Fin (p + q)) (Fin (p + q)) ℂ) where
  carrier := {A | ∀ i j, ¬ (unitarySignature p q i = 1 ∧ unitarySignature p q j = -1) → A i j = 0}
  add_mem' {A B} hA hB i j h := by simp [hA i j h, hB i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA i j h := by simp [hA i j h]

/-- Antiholomorphic noncompact tangent subspace `𝔭^-` inside `𝔤𝔩_{p+q}(ℂ)`. -/
@[expose] def antiholomorphicTangentSubmodule (p q : ℕ) :
    Submodule ℂ (Matrix (Fin (p + q)) (Fin (p + q)) ℂ) where
  carrier := {A | ∀ i j, ¬ (unitarySignature p q i = -1 ∧ unitarySignature p q j = 1) → A i j = 0}
  add_mem' {A B} hA hB i j h := by simp [hA i j h, hB i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA i j h := by simp [hA i j h]

/-- Full complexified noncompact tangent subspace `𝔭_ℂ = 𝔭^+ ⊕ 𝔭^-` inside `𝔤𝔩_{p+q}(ℂ)`. -/
@[expose] def noncompactTangentSubmodule (p q : ℕ) :
    Submodule ℂ (Matrix (Fin (p + q)) (Fin (p + q)) ℂ) where
  carrier := {A | ∀ i j, unitarySignature p q i = unitarySignature p q j → A i j = 0}
  add_mem' {A B} hA hB i j h := by simp [hA i j h, hB i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA i j h := by simp [hA i j h]

/-- Membership characterization for `compactLieSubmodule`. -/
@[simp] theorem mem_compactLieSubmodule {p q : ℕ} {A : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} :
    A ∈ compactLieSubmodule p q ↔
      ∀ i j, unitarySignature p q i ≠ unitarySignature p q j → A i j = 0 := Iff.rfl

/-- Membership characterization for `holomorphicTangentSubmodule`. -/
@[simp] theorem mem_holomorphicTangentSubmodule {p q : ℕ}
    {A : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} :
    A ∈ holomorphicTangentSubmodule p q ↔
      ∀ i j, ¬ (unitarySignature p q i = 1 ∧ unitarySignature p q j = -1) → A i j = 0 := Iff.rfl

/-- Membership characterization for `antiholomorphicTangentSubmodule`. -/
@[simp] theorem mem_antiholomorphicTangentSubmodule {p q : ℕ}
    {A : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} :
    A ∈ antiholomorphicTangentSubmodule p q ↔
      ∀ i j, ¬ (unitarySignature p q i = -1 ∧ unitarySignature p q j = 1) → A i j = 0 := Iff.rfl

/-- Membership characterization for `noncompactTangentSubmodule`. -/
@[simp] theorem mem_noncompactTangentSubmodule {p q : ℕ}
    {A : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} :
    A ∈ noncompactTangentSubmodule p q ↔
      ∀ i j, unitarySignature p q i = unitarySignature p q j → A i j = 0 := Iff.rfl

private lemma unitarySignature_cases (p q : ℕ) (i : Fin (p + q)) :
    unitarySignature p q i = 1 ∨ unitarySignature p q i = -1 := by
  unfold unitarySignature; split_ifs <;> simp

private lemma card_sig_one (p q : ℕ) :
    Fintype.card {i : Fin (p + q) // unitarySignature p q i = 1} = p := by
  let e : {i : Fin (p + q) // unitarySignature p q i = 1} ≃ Fin p :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, by unfold unitarySignature at hi; split_ifs at hi <;> simp_all⟩,
     fun i ↦ ⟨⟨i.val, by omega⟩, by simp [unitarySignature, i.isLt]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_sig_neg_one (p q : ℕ) :
    Fintype.card {i : Fin (p + q) // unitarySignature p q i = -1} = q := by
  let e : {i : Fin (p + q) // unitarySignature p q i = -1} ≃ Fin q :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨i.val - p, by
        unfold unitarySignature at hi; split_ifs at hi with hlt
        · exact absurd hi (by decide)
        · omega⟩,
     fun j ↦ ⟨⟨p + j.val, by omega⟩, by
        unfold unitarySignature; exact ite_eq_right_iff.mpr fun hlt ↦ by dsimp at hlt; omega⟩,
     fun ⟨i, hi⟩ ↦ by
        ext; dsimp; unfold unitarySignature at hi; split_ifs at hi with hlt
        · exact absurd hi (by decide)
        · omega,
     fun j ↦ by ext; dsimp; omega⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_sig_pair (p q : ℕ) (s₁ s₂ : ℤˣ) :
    Fintype.card {x : Fin (p + q) × Fin (p + q) //
        unitarySignature p q x.1 = s₁ ∧ unitarySignature p q x.2 = s₂} =
      Fintype.card {i : Fin (p + q) // unitarySignature p q i = s₁} *
        Fintype.card {j : Fin (p + q) // unitarySignature p q j = s₂} := by
  let e : {x : Fin (p + q) × Fin (p + q) //
        unitarySignature p q x.1 = s₁ ∧ unitarySignature p q x.2 = s₂} ≃
      {i : Fin (p + q) // unitarySignature p q i = s₁} ×
        {j : Fin (p + q) // unitarySignature p q j = s₂} :=
    ⟨fun ⟨(i, j), h⟩ ↦ (⟨i, h.1⟩, ⟨j, h.2⟩), fun (i, j) ↦ ⟨(i.1, j.1), i.2, j.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod]

/-- Dimension of the holomorphic tangent space: `dim_ℂ 𝔭^+ = p * q`. -/
@[simp]
theorem finrank_holomorphicTangentSubmodule (p q : ℕ) :
    Module.finrank ℂ (holomorphicTangentSubmodule p q) = symmetricSpaceComplexDim p q := by
  rw [finrank_matrixSupportSubmodule
      (fun i j ↦ unitarySignature p q i = 1 ∧ unitarySignature p q j = -1)
      (fun _ ↦ mem_holomorphicTangentSubmodule),
    card_sig_pair, card_sig_one, card_sig_neg_one]

/-- Dimension of the antiholomorphic tangent space: `dim_ℂ 𝔭^- = p * q`. -/
@[simp]
theorem finrank_antiholomorphicTangentSubmodule (p q : ℕ) :
    Module.finrank ℂ (antiholomorphicTangentSubmodule p q) = symmetricSpaceComplexDim p q := by
  rw [finrank_matrixSupportSubmodule
      (fun i j ↦ unitarySignature p q i = -1 ∧ unitarySignature p q j = 1)
      (fun _ ↦ mem_antiholomorphicTangentSubmodule),
    card_sig_pair, card_sig_neg_one, card_sig_one, mul_comm]

/-- Dimension of the complexified noncompact tangent space: `dim_ℂ 𝔭_ℂ = 2 * p * q`. -/
@[simp]
theorem finrank_noncompactTangentSubmodule (p q : ℕ) :
    Module.finrank ℂ (noncompactTangentSubmodule p q) = symmetricSpaceRealDim p q := by
  rw [finrank_matrixSupportSubmodule
      (fun i j ↦ unitarySignature p q i ≠ unitarySignature p q j)
      (fun A ↦ by simp [mem_noncompactTangentSubmodule])]
  let e : {x : Fin (p + q) × Fin (p + q) //
        unitarySignature p q x.1 ≠ unitarySignature p q x.2} ≃
      {x : Fin (p + q) × Fin (p + q) //
        unitarySignature p q x.1 = 1 ∧ unitarySignature p q x.2 = -1} ⊕
      {x : Fin (p + q) × Fin (p + q) //
        unitarySignature p q x.1 = -1 ∧ unitarySignature p q x.2 = 1} :=
    ⟨fun ⟨x, h⟩ ↦
        if hx : unitarySignature p q x.1 = 1 then
          Sum.inl ⟨x, hx,
            (unitarySignature_cases p q x.2).resolve_left fun h2 ↦ h (hx.trans h2.symm)⟩
        else
          have hxm := (unitarySignature_cases p q x.1).resolve_left hx
          Sum.inr ⟨x, hxm,
            (unitarySignature_cases p q x.2).resolve_right fun h2 ↦ h (hxm.trans h2.symm)⟩,
     fun | Sum.inl ⟨x, h1, h2⟩ => ⟨x, by rw [h1, h2]; decide⟩
         | Sum.inr ⟨x, h1, h2⟩ => ⟨x, by rw [h1, h2]; decide⟩,
     fun ⟨x, _⟩ ↦ by by_cases hx : unitarySignature p q x.1 = 1 <;> simp [hx],
     fun | Sum.inl y => by simp [y.2.1]
         | Sum.inr y => by have hne : unitarySignature p q y.1.1 ≠ 1 := by rw [y.2.1]; decide
                           simp [hne]⟩
  rw [Fintype.card_congr e, Fintype.card_sum, card_sig_pair, card_sig_pair, card_sig_one,
    card_sig_neg_one]; ring

/-- Cartan dimension identity: `dim_ℂ 𝔨_ℂ + dim_ℂ 𝔭_ℂ = (p + q)^2`. -/
theorem cartan_finrank_add_eq (p q : ℕ) :
    Module.finrank ℂ (compactLieSubmodule p q) +
      Module.finrank ℂ (noncompactTangentSubmodule p q) = (p + q) ^ 2 := by
  rw [finrank_matrixSupportSubmodule
        (fun i j ↦ unitarySignature p q i = unitarySignature p q j)
        (fun _ ↦ mem_compactLieSubmodule),
      finrank_matrixSupportSubmodule
        (fun i j ↦ unitarySignature p q i ≠ unitarySignature p q j)
        (fun A ↦ by simp [mem_noncompactTangentSubmodule])]
  have hcompl := Fintype.card_subtype_compl
    (fun x : Fin (p + q) × Fin (p + q) ↦ unitarySignature p q x.1 = unitarySignature p q x.2)
  have hle := Fintype.card_subtype_le
    (fun x : Fin (p + q) × Fin (p + q) ↦ unitarySignature p q x.1 = unitarySignature p q x.2)
  have htot : Fintype.card (Fin (p + q) × Fin (p + q)) = (p + q) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  change Fintype.card {x : Fin (p + q) × Fin (p + q) //
        unitarySignature p q x.1 = unitarySignature p q x.2} +
      Fintype.card {x : Fin (p + q) × Fin (p + q) //
        ¬ unitarySignature p q x.1 = unitarySignature p q x.2} = (p + q) ^ 2
  omega

/-- Dimension of the complexified maximal compact Lie subalgebra:
`dim_ℂ 𝔨_ℂ = p^2 + q^2`. -/
@[simp]
theorem finrank_compactLieSubmodule (p q : ℕ) :
    Module.finrank ℂ (compactLieSubmodule p q) = p ^ 2 + q ^ 2 := by
  have hadd := cartan_finrank_add_eq p q
  rw [finrank_noncompactTangentSubmodule] at hadd; unfold symmetricSpaceRealDim at hadd
  have hsq : (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
  omega

private lemma matrix_mul_entry_zero_of_support {n : ℕ} {P Q : Fin n → Fin n → Prop}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, ¬ P i j → A i j = 0) (hB : ∀ i j, ¬ Q i j → B i j = 0)
    {i j : Fin n} (h : ∀ k, ¬ (P i k ∧ Q k j)) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hP : P i k
  · simp [hB k j (fun hQ ↦ h k ⟨hP, hQ⟩)]
  · simp [hA i k hP]

/-- Closure of `𝔨_ℂ` under matrix commutator: `[𝔨_ℂ, 𝔨_ℂ] ⊆ 𝔨_ℂ`. -/
theorem lie_mem_compact_of_mem_compact {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hA : A ∈ compactLieSubmodule p q) (hB : B ∈ compactLieSubmodule p q) :
    A * B - B * A ∈ compactLieSubmodule p q := fun i j hij ↦ by
  simp only [Matrix.sub_apply]
  rw [matrix_mul_entry_zero_of_support hA hB (fun k ⟨h1, h2⟩ ↦ hij (h1.trans h2)),
      matrix_mul_entry_zero_of_support hB hA (fun k ⟨h1, h2⟩ ↦ hij (h1.trans h2)), sub_zero]

/-- Adjoint stability of `𝔭^+` under `𝔨_ℂ`: `[𝔨_ℂ, 𝔭^+] ⊆ 𝔭^+`. -/
theorem lie_mem_holomorphic_of_mem_compact {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hA : A ∈ compactLieSubmodule p q) (hB : B ∈ holomorphicTangentSubmodule p q) :
    A * B - B * A ∈ holomorphicTangentSubmodule p q := fun i j hij ↦ by
  simp only [Matrix.sub_apply]
  rw [matrix_mul_entry_zero_of_support hA hB (fun k ⟨h1, h2, h3⟩ ↦ hij ⟨h1.trans h2, h3⟩),
      matrix_mul_entry_zero_of_support hB hA (fun k ⟨⟨h1, h2⟩, h3⟩ ↦ hij ⟨h1, h3.symm.trans h2⟩),
      sub_zero]

/-- Adjoint stability of `𝔭^-` under `𝔨_ℂ`: `[𝔨_ℂ, 𝔭^-] ⊆ 𝔭^-`. -/
theorem lie_mem_antiholomorphic_of_mem_compact {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hA : A ∈ compactLieSubmodule p q) (hB : B ∈ antiholomorphicTangentSubmodule p q) :
    A * B - B * A ∈ antiholomorphicTangentSubmodule p q := fun i j hij ↦ by
  simp only [Matrix.sub_apply]
  rw [matrix_mul_entry_zero_of_support hA hB (fun k ⟨h1, h2, h3⟩ ↦ hij ⟨h1.trans h2, h3⟩),
      matrix_mul_entry_zero_of_support hB hA (fun k ⟨⟨h1, h2⟩, h3⟩ ↦ hij ⟨h1, h3.symm.trans h2⟩),
      sub_zero]

/-- Abelianness of `𝔭^+`: `[𝔭^+, 𝔭^+] = 0`. -/
theorem lie_eq_zero_of_mem_holomorphic {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hA : A ∈ holomorphicTangentSubmodule p q) (hB : B ∈ holomorphicTangentSubmodule p q) :
    A * B - B * A = 0 := by
  ext i j; simp only [Matrix.sub_apply, Matrix.zero_apply]
  have hno : ∀ k : Fin (p + q),
      ¬ ((unitarySignature p q i = 1 ∧ unitarySignature p q k = -1) ∧
         (unitarySignature p q k = 1 ∧ unitarySignature p q j = -1)) :=
    fun k ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ absurd (h2.symm.trans h1) (by decide)
  rw [matrix_mul_entry_zero_of_support hA hB hno,
      matrix_mul_entry_zero_of_support hB hA hno, sub_zero]

/-- Abelianness of `𝔭^-`: `[𝔭^-, 𝔭^-] = 0`. -/
theorem lie_eq_zero_of_mem_antiholomorphic {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hA : A ∈ antiholomorphicTangentSubmodule p q)
    (hB : B ∈ antiholomorphicTangentSubmodule p q) : A * B - B * A = 0 := by
  ext i j; simp only [Matrix.sub_apply, Matrix.zero_apply]
  have hno : ∀ k : Fin (p + q),
      ¬ ((unitarySignature p q i = -1 ∧ unitarySignature p q k = 1) ∧
         (unitarySignature p q k = -1 ∧ unitarySignature p q j = 1)) :=
    fun k ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ absurd (h1.symm.trans h2) (by decide)
  rw [matrix_mul_entry_zero_of_support hA hB hno,
      matrix_mul_entry_zero_of_support hB hA hno, sub_zero]

/-- Cartan bracket relation `[𝔭_ℂ, 𝔭_ℂ] ⊆ 𝔨_ℂ`. -/
theorem lie_mem_compact_of_mem_noncompact {p q : ℕ}
    {A B : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hA : A ∈ noncompactTangentSubmodule p q) (hB : B ∈ noncompactTangentSubmodule p q) :
    A * B - B * A ∈ compactLieSubmodule p q := fun i j hij ↦ by
  simp only [Matrix.sub_apply]
  have hA' : ∀ a b, ¬ (unitarySignature p q a ≠ unitarySignature p q b) → A a b = 0 :=
    fun a b h ↦ hA a b (not_not.mp h)
  have hB' : ∀ a b, ¬ (unitarySignature p q a ≠ unitarySignature p q b) → B a b = 0 :=
    fun a b h ↦ hB a b (not_not.mp h)
  have hno : ∀ k : Fin (p + q),
      ¬ (unitarySignature p q i ≠ unitarySignature p q k ∧
         unitarySignature p q k ≠ unitarySignature p q j) := fun k ⟨h1, h2⟩ ↦ by
    rcases unitarySignature_cases p q i with hi | hi <;>
      rcases unitarySignature_cases p q j with hj | hj <;>
      rcases unitarySignature_cases p q k with hk | hk <;> simp_all
  rw [matrix_mul_entry_zero_of_support hA' hB' hno,
      matrix_mul_entry_zero_of_support hB' hA' hno, sub_zero]

/-- The sum of positive roots `2ρ` of `𝔤𝔩_n`: `(2ρ)_i = (n - 1) - 2i`. -/
@[expose]
def glTwoRho (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (i.val : ℤ)

/-- Highest weight `λ^*` of the dual representation `V_λ^*`: `(λ^*)_i = -λ_{n - 1 - i}`. -/
@[expose]
def dualWeight {n : ℕ} (wt : Fin n → ℤ) (i : Fin n) : ℤ := -wt i.rev

/-- Integral Casimir eigenvalue `κ(λ) = ∑_i λ_i (λ_i + (2ρ)_i)` of `V_λ`. -/
@[expose]
def casimirEigenvalue (n : ℕ) (wt : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, wt i * (wt i + glTwoRho n i)

/-- The trivial representation `λ = 0` has Casimir eigenvalue `0`. -/
@[simp]
theorem casimirEigenvalue_zero (n : ℕ) : casimirEigenvalue n (0 : Fin n → ℤ) = 0 := by
  simp [casimirEigenvalue]

/-- Duality invariance of the Casimir eigenvalue: `κ(λ^*) = κ(λ)`. -/
@[simp]
theorem casimirEigenvalue_dualWeight (n : ℕ) (wt : Fin n → ℤ) :
    casimirEigenvalue n (dualWeight wt) = casimirEigenvalue n wt := by
  unfold casimirEigenvalue dualWeight glTwoRho
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hi : i.val + 1 ≤ n := i.isLt
  have hrho : (n : ℤ) - 1 - 2 * (i.val : ℤ) =
      -((n : ℤ) - 1 - 2 * ((n - (i.val + 1) : ℕ) : ℤ)) := by omega
  rw [hrho]; ring

end UnitaryCartan

/-! ### Matsushima Decomposition Datum and Main Theorems -/

section Matsushima

/-- Data-only Matsushima spectral cochain complex for a cocompact arithmetic quotient `Γ \ X` of
`X = U(p, q) / (U(p) × U(q))` with finite-dimensional local system `V_λ` and contributing unitary
automorphic spectrum `spectrum : Finset ι`. -/
structure MatsushimaSpectralComplex (ι : Type u) where
  /-- Signature parameter `p` of `U(p, q)`. -/ sigP : ℕ
  /-- Signature parameter `q` of `U(p, q)`. -/ sigQ : ℕ
  /-- Highest weight `λ` of `V_λ`. -/ coeffWeight : Fin (sigP + sigQ) → ℤ
  /-- Finite contributing unitary automorphic spectrum. -/ spectrum : Finset ι
  /-- Automorphic multiplicity `m(π, Γ)` in `L²(Γ \ G)`. -/ multiplicity : ι → ℕ
  /-- Infinitesimal Casimir eigenvalue `χ_π(Ω)`. -/ repCasimir : ι → ℂ
  /-- Cochain dimension `dim C^i(𝔤, K; π_∞ ⊗ V_λ)`. -/
  repCochainDim : ι → Fin (symmetricSpaceRealDim sigP sigQ + 1) → ℕ
  /-- Relative `(𝔤, K)`-differential on `C^•(𝔤, K; π_∞ ⊗ V_λ)`. -/
  repDiff : ∀ (π : ι) (i : Fin (symmetricSpaceRealDim sigP sigQ)),
    (Fin (repCochainDim π i.castSucc) → ℂ) →ₗ[ℂ] (Fin (repCochainDim π i.succ) → ℂ)
  /-- Cochain dimension `dim C^i(Γ \ X, V_λ)`. -/
  totalCochainDim : Fin (symmetricSpaceRealDim sigP sigQ + 1) → ℕ
  /-- Differential on `C^•(Γ \ X, V_λ)`. -/
  totalDiff : ∀ i : Fin (symmetricSpaceRealDim sigP sigQ),
    (Fin (totalCochainDim i.castSucc) → ℂ) →ₗ[ℂ] (Fin (totalCochainDim i.succ) → ℂ)
  /-- Degreewise spectral direct-sum isomorphism at the cochain level. -/
  decompEquiv : ∀ i : Fin (symmetricSpaceRealDim sigP sigQ + 1),
    (Fin (totalCochainDim i) → ℂ) ≃ₗ[ℂ]
      (∀ π : spectrum, Fin (multiplicity π.1) → (Fin (repCochainDim π.1 i) → ℂ))

/-- Canonical alias for `MatsushimaSpectralComplex`. -/
abbrev MatsushimaDecompositionDatum := MatsushimaSpectralComplex

/-- Standalone Matsushima cochain-decomposition predicate: the global and component differentials
satisfy `d² = 0`, and `decompEquiv` is a cochain isomorphism intertwining `totalDiff` with the
direct-sum replicated component differential. -/
@[expose]
def IsMatsushimaDecomposition {ι : Type u} (D : MatsushimaDecompositionDatum ι) : Prop :=
  IsCochainComplex (C := fun i ↦ Fin (D.totalCochainDim i) → ℂ) D.totalDiff ∧
  (∀ π ∈ D.spectrum,
    IsCochainComplex (C := fun i ↦ Fin (D.repCochainDim π i) → ℂ) (D.repDiff π)) ∧
  IsCochainIso
    (C := fun i ↦ Fin (D.totalCochainDim i) → ℂ)
    (D := fun i ↦ ∀ π : D.spectrum, Fin (D.multiplicity π.1) → (Fin (D.repCochainDim π.1 i) → ℂ))
    D.totalDiff
    (directSumDiff (F := fun (π : D.spectrum) i ↦
        Fin (D.multiplicity π.1) → (Fin (D.repCochainDim π.1 i) → ℂ))
      fun π ↦ replicateDiff (C := fun i ↦ Fin (D.repCochainDim π.1 i) → ℂ)
        (D.multiplicity π.1) (D.repDiff π.1))
    D.decompEquiv

/-- Kuga--Casimir homotopy condition for `π`: `χ_π(Ω) - κ(λ^*)` is null-homotopic on
`C^•(𝔤, K; π_∞ ⊗ V_λ)`. -/
@[expose]
def HasCasimirHomotopy {ι : Type u} (D : MatsushimaDecompositionDatum ι) (π : ι) : Prop :=
  IsNullHomotopicWithScalar (C := fun i ↦ Fin (D.repCochainDim π i) → ℂ) (D.repDiff π)
    (D.repCasimir π - (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ))

/-- Global cohomology space `H^i(Γ \ X, V_λ)` of a Matsushima datum. -/
abbrev matsushimaTotalCohomology {ι : Type u} (D : MatsushimaDecompositionDatum ι)
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) : Type :=
  cochainCohomology (C := fun j ↦ Fin (D.totalCochainDim j) → ℂ) D.totalDiff i

/-- Local `(𝔤, K)`-cohomology space `H^i(𝔤, K; π_∞ ⊗ V_λ)` of a component `π`. -/
abbrev matsushimaRepCohomology {ι : Type u} (D : MatsushimaDecompositionDatum ι) (π : ι)
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) : Type :=
  cochainCohomology (C := fun j ↦ Fin (D.repCochainDim π j) → ℂ) (D.repDiff π) i

/-- Dimension `dim_ℂ H^i(Γ \ X, V_λ)`. -/
@[expose] noncomputable def matsushimaTotalCohomologyDim {ι : Type u}
    (D : MatsushimaDecompositionDatum ι) (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) : ℕ :=
  Module.finrank ℂ (matsushimaTotalCohomology D i)

/-- Dimension `dim_ℂ H^i(𝔤, K; π_∞ ⊗ V_λ)`. -/
@[expose] noncomputable def matsushimaRepCohomologyDim {ι : Type u}
    (D : MatsushimaDecompositionDatum ι) (π : ι)
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) : ℕ :=
  Module.finrank ℂ (matsushimaRepCohomology D π i)

/-- Global Euler characteristic `χ(Γ \ X, V_λ)`. -/
@[expose] noncomputable def matsushimaTotalEulerChar {ι : Type u}
    (D : MatsushimaDecompositionDatum ι) : ℤ :=
  eulerCharacteristicCohomology (C := fun j ↦ Fin (D.totalCochainDim j) → ℂ) D.totalDiff

/-- Component Euler characteristic `χ(𝔤, K; π_∞ ⊗ V_λ)`. -/
@[expose] noncomputable def matsushimaRepEulerChar {ι : Type u}
    (D : MatsushimaDecompositionDatum ι) (π : ι) : ℤ :=
  eulerCharacteristicCohomology (C := fun j ↦ Fin (D.repCochainDim π j) → ℂ) (D.repDiff π)

/-- **Matsushima isomorphism**:
`H^i(Γ \ X, V_λ) ≃ₗ[ℂ] ∏_{π ∈ S} (Fin m(π, Γ) → H^i(𝔤, K; π_∞ ⊗ V_λ))`. -/
noncomputable def matsushimaDecompositionEquiv {ι : Type u} {D : MatsushimaDecompositionDatum ι}
    (hD : IsMatsushimaDecomposition D) (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    matsushimaTotalCohomology D i ≃ₗ[ℂ]
      (∀ π : D.spectrum, Fin (D.multiplicity π.1) → matsushimaRepCohomology D π.1 i) :=
  cochainCohomologyEquivOfIso hD.2.2 i ≪≫ₗ
    directSumCohomologyEquiv
      (F := fun (π : D.spectrum) j ↦
        Fin (D.multiplicity π.1) → (Fin (D.repCochainDim π.1 j) → ℂ))
      (fun π ↦ replicateDiff (C := fun j ↦ Fin (D.repCochainDim π.1 j) → ℂ)
        (D.multiplicity π.1) (D.repDiff π.1)) i ≪≫ₗ
    LinearEquiv.piCongrRight fun π ↦
      directSumCohomologyEquiv
        (F := fun (_ : Fin (D.multiplicity π.1)) j ↦ Fin (D.repCochainDim π.1 j) → ℂ)
        (fun _ ↦ D.repDiff π.1) i

/-- **Matsushima's formula (dimension identity)**:
`dim H^i(Γ \ X, V_λ) = ∑_{π ∈ spectrum} m(π, Γ) · dim H^i(𝔤, K; π_∞ ⊗ V_λ)`. -/
theorem matsushima_cohomology_dim_eq_sum_multiplicity {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D)
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    matsushimaTotalCohomologyDim D i =
      ∑ π ∈ D.spectrum, D.multiplicity π * matsushimaRepCohomologyDim D π i := by
  unfold matsushimaTotalCohomologyDim matsushimaRepCohomologyDim
  rw [LinearEquiv.finrank_eq (matsushimaDecompositionEquiv hD i), Module.finrank_pi_fintype ℂ]
  have hinner : ∀ π : D.spectrum,
      Module.finrank ℂ (Fin (D.multiplicity π.1) → matsushimaRepCohomology D π.1 i) =
        D.multiplicity π.1 * Module.finrank ℂ (matsushimaRepCohomology D π.1 i) := fun π ↦ by
    rw [Module.finrank_pi_fintype ℂ]; simp
  simp_rw [hinner]
  exact Finset.sum_attach D.spectrum
    (fun π ↦ D.multiplicity π * Module.finrank ℂ (matsushimaRepCohomology D π i))

/-- **Wigner--Kuga vanishing**: if `π` satisfies the Casimir homotopy condition and
`χ_π(Ω) ≠ κ(λ^*)`, then `dim H^i(𝔤, K; π_∞ ⊗ V_λ) = 0`. -/
theorem matsushima_repCohomologyDim_eq_zero_of_casimir_ne {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} {π : ι}
    (hKuga : HasCasimirHomotopy D π)
    (hne : D.repCasimir π ≠ (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ))
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    matsushimaRepCohomologyDim D π i = 0 :=
  finrank_cochainCohomology_eq_zero_of_nullHomotopic (sub_ne_zero.mpr hne) hKuga i

/-- **Casimir-filtered Matsushima formula**: under Kuga's Casimir homotopy condition, the
Matsushima sum restricts to representations matching `χ_π(Ω) = κ(λ^*)`. -/
theorem matsushima_cohomology_dim_eq_sum_casimirMatched {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D)
    (hKuga : ∀ π ∈ D.spectrum, HasCasimirHomotopy D π)
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    matsushimaTotalCohomologyDim D i =
      ∑ π ∈ D.spectrum with
          D.repCasimir π =
            (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ),
        D.multiplicity π * matsushimaRepCohomologyDim D π i := by
  classical
  rw [matsushima_cohomology_dim_eq_sum_multiplicity hD i]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun π hπ hnot ↦ ?_
  simp only [Finset.mem_filter, not_and] at hnot
  rw [matsushima_repCohomologyDim_eq_zero_of_casimir_ne (hKuga π hπ) (hnot hπ) i, mul_zero]

/-- **Matsushima vanishing criterion**: if every `π ∈ spectrum` with positive multiplicity has
`χ_π(Ω) ≠ κ(λ^*)` and satisfies Kuga's Casimir homotopy condition, then `H^i(Γ \ X, V_λ) = 0`. -/
theorem matsushima_cohomology_dim_eq_zero_of_all_casimir_ne {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D)
    (hKuga : ∀ π ∈ D.spectrum, HasCasimirHomotopy D π)
    (hall : ∀ π ∈ D.spectrum, D.multiplicity π ≠ 0 →
      D.repCasimir π ≠ (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ))
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    matsushimaTotalCohomologyDim D i = 0 := by
  rw [matsushima_cohomology_dim_eq_sum_multiplicity hD i]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  by_cases hm : D.multiplicity π = 0
  · rw [hm, zero_mul]
  · rw [matsushima_repCohomologyDim_eq_zero_of_casimir_ne (hKuga π hπ) (hall π hπ hm) i, mul_zero]

/-- Single-representation lower bound: `m(π, Γ) · dim H^i(π) ≤ dim H^i(Γ \ X, V_λ)`. -/
theorem matsushima_cohomology_dim_ge_term {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D)
    {π : ι} (hπ : π ∈ D.spectrum) (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    D.multiplicity π * matsushimaRepCohomologyDim D π i ≤ matsushimaTotalCohomologyDim D i := by
  rw [matsushima_cohomology_dim_eq_sum_multiplicity hD i]
  exact Finset.single_le_sum (f := fun ρ ↦ D.multiplicity ρ * matsushimaRepCohomologyDim D ρ i)
    (fun _ _ ↦ Nat.zero_le _) hπ

/-- **Matsushima Euler characteristic identity**:
`χ(Γ \ X, V_λ) = ∑_{π ∈ spectrum} m(π, Γ) · χ(𝔤, K; π_∞ ⊗ V_λ)`. -/
theorem matsushima_eulerCharacteristic_eq_sum_multiplicity {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D) :
    matsushimaTotalEulerChar D =
      ∑ π ∈ D.spectrum, (D.multiplicity π : ℤ) * matsushimaRepEulerChar D π := by
  unfold matsushimaTotalEulerChar matsushimaRepEulerChar eulerCharacteristicCohomology
  have hdim : ∀ i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1),
      (Module.finrank ℂ (matsushimaTotalCohomology D i) : ℤ) =
        ∑ π ∈ D.spectrum,
          (D.multiplicity π : ℤ) * (Module.finrank ℂ (matsushimaRepCohomology D π i) : ℤ) :=
    fun i ↦ by exact_mod_cast matsushima_cohomology_dim_eq_sum_multiplicity hD i
  simp_rw [hdim, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cochain-level evaluation of the Matsushima Euler characteristic. -/
theorem matsushima_eulerCharacteristic_eq_cochain {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D) :
    matsushimaTotalEulerChar D =
      ∑ i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1),
        (-1 : ℤ) ^ i.val * (D.totalCochainDim i : ℤ) := by
  unfold matsushimaTotalEulerChar
  rw [← eulerCharacteristic_cochain_eq_cohomology hD.1]
  unfold eulerCharacteristicCochain
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Poincare duality transfer**: if every `π ∈ spectrum` satisfies
`dim H^{2pq-i}(π) = dim H^i(π)`, then `dim H^{2pq-i}(Γ \ X, V_λ) = dim H^i(Γ \ X, V_λ)`. -/
theorem matsushima_poincare_symmetry_dim {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D)
    (hsym : ∀ π ∈ D.spectrum, ∀ i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1),
      matsushimaRepCohomologyDim D π i.rev = matsushimaRepCohomologyDim D π i)
    (i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1)) :
    matsushimaTotalCohomologyDim D i.rev = matsushimaTotalCohomologyDim D i := by
  rw [matsushima_cohomology_dim_eq_sum_multiplicity hD i.rev,
      matsushima_cohomology_dim_eq_sum_multiplicity hD i]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [hsym π hπ i]

/-- Parity of the Euler characteristic under Poincare duality: for even real dimension `2pq`,
`χ(Γ \ X, V_λ) - (-1)^{pq} dim H^{pq}(Γ \ X, V_λ)` is even. -/
theorem matsushima_eulerCharacteristic_parity_of_poincare {ι : Type u}
    {D : MatsushimaDecompositionDatum ι} (hD : IsMatsushimaDecomposition D)
    (hsym : ∀ π ∈ D.spectrum, ∀ i : Fin (symmetricSpaceRealDim D.sigP D.sigQ + 1),
      matsushimaRepCohomologyDim D π i.rev = matsushimaRepCohomologyDim D π i) :
    Even (matsushimaTotalEulerChar D -
      (-1 : ℤ) ^ symmetricSpaceComplexDim D.sigP D.sigQ *
        (matsushimaTotalCohomologyDim D
          ⟨symmetricSpaceComplexDim D.sigP D.sigQ, by
            unfold symmetricSpaceComplexDim symmetricSpaceRealDim; omega⟩ : ℤ)) := by
  set m := D.sigP * D.sigQ
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  let f : Fin (2 * m + 1) → ℤ := fun i ↦
    (-1 : ℤ) ^ i.val * (matsushimaTotalCohomologyDim D i : ℤ)
  have hfrev : ∀ i : Fin (2 * m + 1), f i.rev = f i := fun i ↦ by
    dsimp only [f]
    rw [matsushima_poincare_symmetry_dim hD hsym i]
    have hval : i.rev.val = 2 * m - i.val := by simp [Fin.val_rev]
    have hle : i.val ≤ 2 * m := by omega
    have h1 : (-1 : ℤ) ^ (2 * m - i.val) * (-1 : ℤ) ^ i.val = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, pow_mul]; norm_num
    have h2 : (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ i.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpow : (-1 : ℤ) ^ (2 * m - i.val) = (-1 : ℤ) ^ i.val := by
      calc (-1 : ℤ) ^ (2 * m - i.val)
          = (-1 : ℤ) ^ (2 * m - i.val) * ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ i.val) := by
              rw [h2, mul_one]
        _ = ((-1 : ℤ) ^ (2 * m - i.val) * (-1 : ℤ) ^ i.val) * (-1 : ℤ) ^ i.val := by ring
        _ = (-1 : ℤ) ^ i.val := by rw [h1, one_mul]
    rw [hval, hpow]
  let Slt := Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j.val < m
  let Sgt := Finset.univ.filter fun j : Fin (2 * m + 1) ↦ m < j.val
  have hd1 : Disjoint ({mid} : Finset (Fin (2 * m + 1))) Slt := by
    rw [Finset.disjoint_singleton_left]; simp [Slt, mid]
  have hd2 : Disjoint (({mid} : Finset (Fin (2 * m + 1))) ∪ Slt) Sgt := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hj1 hj2
    rcases hj1 with rfl | hlt
    · exact lt_irrefl m hj2
    · exact lt_asymm hlt hj2
  have hu : (({mid} : Finset (Fin (2 * m + 1))) ∪ Slt) ∪ Sgt = Finset.univ := by
    ext j; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy j.val m with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Fin.ext h))
    · exact Or.inr h
  have hsplit : ∑ i : Fin (2 * m + 1), f i = f mid + ∑ i ∈ Slt, f i + ∑ i ∈ Sgt, f i := by
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hpair : ∑ i ∈ Sgt, f i = ∑ i ∈ Slt, f i :=
    Finset.sum_bij (fun i _ ↦ i.rev)
      (fun i hi ↦ by simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_rev] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨j.rev, by simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_rev] at hj ⊢; omega, Fin.rev_rev j⟩)
      (fun i _ ↦ (hfrev i).symm)
  unfold matsushimaTotalEulerChar eulerCharacteristicCohomology
  change Even ((∑ i : Fin (2 * m + 1), f i) - f mid)
  rw [hsplit, hpair]
  exact ⟨∑ i ∈ Slt, f i, by ring⟩

end Matsushima

/-! ### Zero-Binder Ground Evaluations and Drop-One Sharpness Counterexamples -/

section GroundAndSharpness

/-- A complex with zero differential has cohomology dimension equal to its cochain dimension. -/
theorem finrank_cochainCohomology_zero_diff {N : ℕ}
    (dims : Fin (N + 1) → ℕ) (i : Fin (N + 1)) :
    Module.finrank ℂ
      (cochainCohomology (𝕜 := ℂ) (C := fun j ↦ Fin (dims j) → ℂ) (fun _ ↦ 0) i) = dims i := by
  have hsub := finrank_cochainCohomology_eq_sub
    (𝕜 := ℂ) (C := fun j ↦ Fin (dims j) → ℂ) (d := fun _ ↦ 0) (fun _ _ _ _ ↦ rfl) i
  have hZ : cochainCocycles (𝕜 := ℂ) (C := fun j ↦ Fin (dims j) → ℂ) (fun _ ↦ 0) i = ⊤ :=
    Fin.lastCases (by simp [cochainCocycles]) (fun _ ↦ by simp [cochainCocycles]) i
  have hB : cochainCoboundaries (𝕜 := ℂ) (C := fun j ↦ Fin (dims j) → ℂ) (fun _ ↦ 0) i = ⊥ :=
    Fin.cases (by simp [cochainCoboundaries]) (fun _ ↦ by simp [cochainCoboundaries]) i
  have hZr : Module.finrank ℂ
      (cochainCocycles (𝕜 := ℂ) (C := fun j ↦ Fin (dims j) → ℂ) (fun _ ↦ 0) i) = dims i := by
    rw [hZ, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hBr : Module.finrank ℂ
      (cochainCoboundaries (𝕜 := ℂ) (C := fun j ↦ Fin (dims j) → ℂ) (fun _ ↦ 0) i) = 0 := by
    rw [hB, finrank_bot]
  omega

private def u11Dims (k : Fin 4) (i : Fin 3) : ℕ :=
  match k.val, i.val with
  | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => 1 | 2, 1 => 1 | 3, 0 => 1 | 3, 1 => 1 | _, _ => 0

private def u11Mult (k : Fin 4) : ℕ :=
  match k.val with | 0 => 1 | 1 => 2 | 2 => 2 | _ => 1

private def u11TotalDims (i : Fin 3) : ℕ :=
  match i.val with | 0 => 2 | 1 => 5 | _ => 1

private def u11RepDiff (k : Fin 4) (i : Fin 2) :
    (Fin (u11Dims k i.castSucc) → ℂ) →ₗ[ℂ] (Fin (u11Dims k i.succ) → ℂ) :=
  if hk : k.val = 3 then
    if hi : i.val = 0 then
      ⟨⟨fun v j ↦ v ⟨j.val, by have := j.isLt; fin_cases k <;> fin_cases i <;> simp_all [u11Dims]⟩,
        fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    else 0
  else 0

private lemma finrank_decomp_eq {ι : Type*} (S : Finset ι) (m d : ι → ℕ) :
    Module.finrank ℂ (∀ k : S, Fin (m k.1) → (Fin (d k.1) → ℂ)) = ∑ k ∈ S, m k * d k := by
  rw [Module.finrank_pi_fintype ℂ]
  simp_rw [show ∀ k : S, Module.finrank ℂ (Fin (m k.1) → (Fin (d k.1) → ℂ)) = m k.1 * d k.1 from
    fun k ↦ by rw [Module.finrank_pi_fintype ℂ]; simp]
  exact Finset.sum_attach S (fun k ↦ m k * d k)

private lemma isNullHomotopicWithScalar_zero_diff {N : ℕ}
    {C : Fin (N + 1) → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module ℂ (C i)] :
    IsNullHomotopicWithScalar (𝕜 := ℂ) (C := C) (fun _ ↦ 0) 0 := by
  refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
  have h1 : Fin.cases (motive := fun k ↦ C k →ₗ[ℂ] C k) 0
      (fun j ↦ (0 : C j.castSucc →ₗ[ℂ] C j.succ).comp (0 : C j.succ →ₗ[ℂ] C j.castSucc)) i = 0 :=
    Fin.cases rfl (fun _ ↦ LinearMap.zero_comp _) i
  have h2 : Fin.lastCases (motive := fun k ↦ C k →ₗ[ℂ] C k) 0
      (fun j ↦ (0 : C j.succ →ₗ[ℂ] C j.castSucc).comp (0 : C j.castSucc →ₗ[ℂ] C j.succ)) i = 0 :=
    Fin.lastCases (by rw [Fin.lastCases_last])
      (fun _ ↦ by rw [Fin.lastCases_castSucc]; exact LinearMap.zero_comp _) i
  rw [h1, h2, add_zero, zero_smul]

private noncomputable def u11DecompEquiv (i : Fin 3) :
    (Fin (u11TotalDims i) → ℂ) ≃ₗ[ℂ]
      (∀ k : (Finset.univ : Finset (Fin 4)), Fin (u11Mult k.1) → (Fin (u11Dims k.1 i) → ℂ)) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi, Fintype.card_fin,
      finrank_decomp_eq Finset.univ u11Mult (fun k ↦ u11Dims k i)]
    fin_cases i <;> decide)

private noncomputable def u11TotalDiff (i : Fin 2) :
    (Fin (u11TotalDims i.castSucc) → ℂ) →ₗ[ℂ] (Fin (u11TotalDims i.succ) → ℂ) :=
  ((u11DecompEquiv i.succ).symm : _ →ₗ[ℂ] _) ∘ₗ
    (directSumDiff (F := fun (k : (Finset.univ : Finset (Fin 4))) j ↦
        Fin (u11Mult k.1) → (Fin (u11Dims k.1 j) → ℂ))
      (fun k ↦ replicateDiff (C := fun j ↦ Fin (u11Dims k.1 j) → ℂ)
        (u11Mult k.1) (u11RepDiff k.1)) i) ∘ₗ
    (u11DecompEquiv i.castSucc : _ →ₗ[ℂ] _)

private noncomputable def u11Genus2Datum : MatsushimaDecompositionDatum (Fin 4) :=
  { sigP := 1, sigQ := 1, coeffWeight := 0, spectrum := Finset.univ, multiplicity := u11Mult,
    repCasimir := fun k ↦ if k.val = 3 then 1 else 0, repCochainDim := u11Dims,
    repDiff := u11RepDiff, totalCochainDim := u11TotalDims, totalDiff := u11TotalDiff,
    decompEquiv := u11DecompEquiv }

/-- Concrete zero-binder evaluation on `U(1, 1)` modeling a compact Riemann surface of genus `2`
with trivial coefficients, containing the trivial representation (`m = 1`), holomorphic and
antiholomorphic discrete series (`m = 2` each), and a Casimir-mismatched principal series killed
by Wigner's lemma: Betti numbers are `(1, 4, 1)` and Euler characteristic is `-2`. -/
theorem matsushima_ground_unitary11_genus2 :
    ∃ D : MatsushimaDecompositionDatum (Fin 4),
      D.sigP = 1 ∧ D.sigQ = 1 ∧ D.coeffWeight = 0 ∧ IsMatsushimaDecomposition D ∧
      HasCasimirHomotopy D 3 ∧
      D.repCasimir 3 ≠ (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ) ∧
      matsushimaRepCohomologyDim D 3 0 = 0 ∧ matsushimaRepCohomologyDim D 3 1 = 0 ∧
      matsushimaRepCohomologyDim D 3 2 = 0 ∧ matsushimaTotalCohomologyDim D 0 = 1 ∧
      matsushimaTotalCohomologyDim D 1 = 4 ∧ matsushimaTotalCohomologyDim D 2 = 1 ∧
      matsushimaTotalEulerChar D = -2 := by
  have hrep : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      IsCochainComplex (C := fun i ↦ Fin (u11Dims k i) → ℂ) (u11RepDiff k) := by
    intro k _ i j hij v
    have hval : i.val + 1 = j.val := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp at hval
    fin_cases k <;> simp [u11RepDiff]
  have hiso : IsCochainIso
      (C := fun i ↦ Fin (u11TotalDims i) → ℂ)
      (D := fun i ↦ ∀ k : (Finset.univ : Finset (Fin 4)),
        Fin (u11Mult k.1) → (Fin (u11Dims k.1 i) → ℂ))
      u11TotalDiff
      (directSumDiff (F := fun (k : (Finset.univ : Finset (Fin 4))) j ↦
          Fin (u11Mult k.1) → (Fin (u11Dims k.1 j) → ℂ))
        fun k ↦ replicateDiff (C := fun j ↦ Fin (u11Dims k.1 j) → ℂ)
          (u11Mult k.1) (u11RepDiff k.1))
      u11DecompEquiv := fun i x ↦ by simp [u11TotalDiff]
  have htot : IsCochainComplex (C := fun i ↦ Fin (u11TotalDims i) → ℂ) u11TotalDiff :=
    isCochainComplex_of_iso hiso <| isCochainComplex_directSumDiff (𝕜 := ℂ)
      (F := fun (k : (Finset.univ : Finset (Fin 4))) r ↦
        Fin (u11Mult k.1) → (Fin (u11Dims k.1 r) → ℂ))
      fun k ↦ isCochainComplex_directSumDiff (𝕜 := ℂ)
        (F := fun (_ : Fin (u11Mult k.1)) r ↦ Fin (u11Dims k.1 r) → ℂ)
        fun _ ↦ hrep k.1 k.2
  have hvalid : IsMatsushimaDecomposition u11Genus2Datum := ⟨htot, hrep, hiso⟩
  have hcas0 : casimirEigenvalue (1 + 1) (dualWeight (0 : Fin (1 + 1) → ℤ)) = 0 := by
    have hdw : dualWeight (0 : Fin (1 + 1) → ℤ) = 0 := by ext i; simp [dualWeight]
    rw [hdw, casimirEigenvalue_zero]
  have hKuga3 : HasCasimirHomotopy u11Genus2Datum 3 := by
    let h0 : ∀ i : Fin 2, (Fin (u11Dims 3 i.succ) → ℂ) →ₗ[ℂ] (Fin (u11Dims 3 i.castSucc) → ℂ) :=
      fun i ↦ if hi : i.val = 0 then
        ⟨⟨fun v j ↦ v ⟨j.val, by have := j.isLt; fin_cases i <;> simp_all [u11Dims]⟩,
          fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      else 0
    refine ⟨h0, fun i ↦ ?_⟩
    have hc : u11Genus2Datum.repCasimir 3 -
        (casimirEigenvalue (u11Genus2Datum.sigP + u11Genus2Datum.sigQ)
          (dualWeight u11Genus2Datum.coeffWeight) : ℂ) = 1 := by simp [u11Genus2Datum, hcas0]
    rw [hc, one_smul]
    fin_cases i
    · apply LinearMap.ext; intro v; ext j
      change (0 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) v j +
        (Fin.lastCases (motive := fun k : Fin 3 ↦ (Fin (u11Dims 3 k) → ℂ) →ₗ[ℂ]
            (Fin (u11Dims 3 k) → ℂ)) 0
          (fun m ↦ (h0 m).comp (u11RepDiff 3 m)) (0 : Fin 2).castSucc) v j = v j
      rw [Fin.lastCases_castSucc]; change 0 + v ⟨j.val, _⟩ = v j; rw [zero_add]
    · apply LinearMap.ext; intro v; ext j
      change ((u11RepDiff 3 0).comp (h0 0)) v j +
        (Fin.lastCases (motive := fun k : Fin 3 ↦ (Fin (u11Dims 3 k) → ℂ) →ₗ[ℂ]
            (Fin (u11Dims 3 k) → ℂ)) 0
          (fun m ↦ (h0 m).comp (u11RepDiff 3 m)) (1 : Fin 2).castSucc) v j = v j
      rw [Fin.lastCases_castSucc]; change v ⟨j.val, _⟩ + 0 = v j; rw [add_zero]
    · apply LinearMap.ext; intro v; ext j; fin_cases j
  have h3_all : ∀ i : Fin (symmetricSpaceRealDim u11Genus2Datum.sigP u11Genus2Datum.sigQ + 1),
      matsushimaRepCohomologyDim u11Genus2Datum 3 i = 0 := fun i ↦
    matsushima_repCohomologyDim_eq_zero_of_casimir_ne hKuga3 (by simp [u11Genus2Datum, hcas0]) i
  have hzero_k : ∀ (k : Fin 4), k.val ≠ 3 →
      ∀ i : Fin (symmetricSpaceRealDim u11Genus2Datum.sigP u11Genus2Datum.sigQ + 1),
        matsushimaRepCohomologyDim u11Genus2Datum k i = u11Dims k i := fun k hk i ↦ by
    have hdiff0 : u11RepDiff k = fun _ ↦ 0 := by funext j; simp [u11RepDiff, hk]
    change Module.finrank ℂ
      (cochainCohomology (C := fun r ↦ Fin (u11Dims k r) → ℂ) (u11RepDiff k) i) = u11Dims k i
    rw [hdiff0]; exact finrank_cochainCohomology_zero_diff (u11Dims k) i
  have hbetti :
      ∀ i : Fin (symmetricSpaceRealDim u11Genus2Datum.sigP u11Genus2Datum.sigQ + 1),
        matsushimaTotalCohomologyDim u11Genus2Datum i =
          match i.val with | 0 => 1 | 1 => 4 | _ => 1 := fun i ↦ by
    rw [matsushima_cohomology_dim_eq_sum_multiplicity hvalid i]
    change ∑ k : Fin 4, u11Mult k * matsushimaRepCohomologyDim u11Genus2Datum k i = _
    rw [Fin.sum_univ_four, hzero_k 0 (by decide) i, hzero_k 1 (by decide) i,
      hzero_k 2 (by decide) i, h3_all i]; fin_cases i <;> decide
  have hchi : matsushimaTotalEulerChar u11Genus2Datum = -2 := by
    rw [matsushima_eulerCharacteristic_eq_cochain hvalid]
    change ∑ i : Fin 3, (-1 : ℤ) ^ i.val * (u11TotalDims i : ℤ) = -2
    rw [Fin.sum_univ_three]; decide
  exact ⟨u11Genus2Datum, rfl, rfl, rfl, hvalid, hKuga3, by simp [u11Genus2Datum, hcas0],
    h3_all 0, h3_all 1, h3_all 2, hbetti 0, hbetti 1, hbetti 2, hchi⟩

private def u21Dims (k : Fin 4) (i : Fin 5) : ℕ :=
  match k.val, i.val with
  | 0, 0 => 1 | 0, 2 => 1 | 0, 4 => 1
  | 1, 1 => 1 | 1, 3 => 1 | 2, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0

private def u21Mult (k : Fin 4) : ℕ := if k.val = 3 then 4 else 1

private def u21TotalDims (i : Fin 5) : ℕ :=
  match i.val with | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 2 | _ => 1

private noncomputable def u21PicardDatum : MatsushimaDecompositionDatum (Fin 4) :=
  { sigP := 2, sigQ := 1, coeffWeight := 0, spectrum := Finset.univ, multiplicity := u21Mult,
    repCasimir := fun _ ↦ 0, repCochainDim := u21Dims, repDiff := fun _ _ ↦ 0,
    totalCochainDim := u21TotalDims, totalDiff := fun _ ↦ 0,
    decompEquiv := fun i ↦ LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi, Fintype.card_fin,
        finrank_decomp_eq Finset.univ u21Mult (fun k ↦ u21Dims k i)]
      fin_cases i <;> decide) }

/-- Concrete zero-binder evaluation on `U(2, 1)` modeling a smooth compact Picard modular surface
with trivial coefficients (`b_1 = 2`, `p_g = 1`, `h^{1,1} = 3`, Hirzebruch-proportional
`c_1^2 = 3 c_2 = 9`): Betti numbers are `(1, 2, 5, 2, 1)` and Euler characteristic is `3`. -/
theorem matsushima_ground_unitary21_picard :
    ∃ D : MatsushimaDecompositionDatum (Fin 4),
      D.sigP = 2 ∧ D.sigQ = 1 ∧ D.coeffWeight = 0 ∧ IsMatsushimaDecomposition D ∧
      matsushimaTotalCohomologyDim D 0 = 1 ∧ matsushimaTotalCohomologyDim D 1 = 2 ∧
      matsushimaTotalCohomologyDim D 2 = 5 ∧ matsushimaTotalCohomologyDim D 3 = 2 ∧
      matsushimaTotalCohomologyDim D 4 = 1 ∧ matsushimaTotalEulerChar D = 3 := by
  have hvalid : IsMatsushimaDecomposition u21PicardDatum :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun i _ ↦ by
      change u21PicardDatum.decompEquiv i.succ 0 = 0; exact map_zero _⟩
  have hb : ∀ i : Fin 5, matsushimaTotalCohomologyDim u21PicardDatum i = u21TotalDims i :=
    fun i ↦ finrank_cochainCohomology_zero_diff u21TotalDims i
  have hchi : matsushimaTotalEulerChar u21PicardDatum = 3 := by
    rw [matsushima_eulerCharacteristic_eq_cochain hvalid]
    change ∑ i : Fin 5, (-1 : ℤ) ^ i.val * (u21TotalDims i : ℤ) = 3
    rw [Fin.sum_univ_five]; decide
  exact ⟨u21PicardDatum, rfl, rfl, rfl, hvalid, hb 0, hb 1, hb 2, hb 3, hb 4, hchi⟩

/-- **Drop-one sharpness (intertwining hypothesis)**: dropping the differential-intertwining
condition in `IsMatsushimaDecomposition` breaks `matsushima_cohomology_dim_eq_sum_multiplicity`. -/
theorem matsushima_sharpness_drop_intertwining :
    ∃ D : MatsushimaDecompositionDatum (Fin 1),
      IsCochainComplex (C := fun i ↦ Fin (D.totalCochainDim i) → ℂ) D.totalDiff ∧
      (∀ π ∈ D.spectrum,
        IsCochainComplex (C := fun i ↦ Fin (D.repCochainDim π i) → ℂ) (D.repDiff π)) ∧
      matsushimaTotalCohomologyDim D 0 ≠
        ∑ π ∈ D.spectrum, D.multiplicity π * matsushimaRepCohomologyDim D π 0 := by
  let dims : Fin 3 → ℕ := fun i ↦ if i.val < 2 then 1 else 0
  let rDiff : ∀ i : Fin 2, (Fin (dims i.castSucc) → ℂ) →ₗ[ℂ] (Fin (dims i.succ) → ℂ) :=
    fun i ↦ if hi : i.val = 0 then
      ⟨⟨fun v j ↦ v ⟨j.val, by fin_cases i <;> simp_all [dims]⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    else 0
  let D : MatsushimaDecompositionDatum (Fin 1) :=
    { sigP := 1, sigQ := 1, coeffWeight := 0, spectrum := Finset.univ,
      multiplicity := fun _ ↦ 1, repCasimir := fun _ ↦ 0, repCochainDim := fun _ ↦ dims,
      repDiff := fun _ ↦ rDiff, totalCochainDim := dims, totalDiff := fun _ ↦ 0,
      decompEquiv := fun i ↦ LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_pi, Module.finrank_pi_fintype ℂ]; simp [Module.finrank_pi_fintype ℂ]) }
  have htot : IsCochainComplex (C := fun i ↦ Fin (D.totalCochainDim i) → ℂ) D.totalDiff :=
    fun _ _ _ _ ↦ rfl
  have hrep : ∀ π ∈ D.spectrum,
      IsCochainComplex (C := fun i ↦ Fin (D.repCochainDim π i) → ℂ) (D.repDiff π) := by
    intro _ _ i j hij v
    have hval : i.val + 1 = j.val := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp at hval
    simp only [D, rDiff, ↓reduceDIte]; rfl
  have hL : matsushimaTotalCohomologyDim D 0 = 1 := finrank_cochainCohomology_zero_diff dims 0
  have hR : matsushimaRepCohomologyDim D 0 0 = 0 := by
    have hZ0 : cochainCocycles (C := fun i ↦ Fin (dims i) → ℂ) rDiff (0 : Fin 2).castSucc = ⊥ := by
      rw [cochainCocycles, Fin.lastCases_castSucc]; ext v
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun hv ↦ funext fun j ↦ ?_, fun hv ↦ by rw [hv, map_zero]⟩
      have hj0 : j = ⟨0, by simp [dims]⟩ :=
        Fin.ext (by have h := j.isLt; change j.val < 1 at h; change j.val = 0; omega)
      subst hj0; exact congrFun hv ⟨0, by simp [dims]⟩
    have _hsub1 : Subsingleton (cochainCocycles (C := fun i ↦ Fin (dims i) → ℂ) rDiff 0) := by
      change Subsingleton
        (cochainCocycles (C := fun i ↦ Fin (dims i) → ℂ) rDiff (0 : Fin 2).castSucc)
      rw [hZ0]; infer_instance
    have _hsub2 : Subsingleton (cochainCohomology (C := fun i ↦ Fin (dims i) → ℂ) rDiff 0) :=
      Quotient.instSubsingletonQuotient _
    change Module.finrank ℂ (cochainCohomology (C := fun i ↦ Fin (dims i) → ℂ) rDiff 0) = 0
    exact Module.finrank_zero_of_subsingleton
  refine ⟨D, htot, hrep, ?_⟩
  rw [hL, Fin.sum_univ_one]; simp [D, hR]

/-- **Drop-one sharpness (`c ≠ 0` in Wigner's lemma)**: dropping `c ≠ 0` allows a complex with
`IsNullHomotopicWithScalar d 0` whose degree-`0` cohomology has dimension `1 ≠ 0`. -/
theorem matsushima_sharpness_drop_casimir_ne :
    ∃ (d : ∀ i : Fin 1,
        (Fin (if i.castSucc.val = 0 then 1 else 0) → ℂ) →ₗ[ℂ]
          (Fin (if i.succ.val = 0 then 1 else 0) → ℂ)),
      IsCochainComplex (C := fun j : Fin 2 ↦ Fin (if j.val = 0 then 1 else 0) → ℂ) d ∧
      IsNullHomotopicWithScalar
        (C := fun j : Fin 2 ↦ Fin (if j.val = 0 then 1 else 0) → ℂ) d (0 : ℂ) ∧
      Module.finrank ℂ
        (cochainCohomology (C := fun j : Fin 2 ↦ Fin (if j.val = 0 then 1 else 0) → ℂ) d 0) ≠ 0 :=
  by
  let dims : Fin 2 → ℕ := fun j ↦ if j.val = 0 then 1 else 0
  let d0 : ∀ i : Fin 1, (Fin (dims i.castSucc) → ℂ) →ₗ[ℂ] (Fin (dims i.succ) → ℂ) := fun _ ↦ 0
  refine ⟨d0, fun _ _ _ _ ↦ rfl,
    isNullHomotopicWithScalar_zero_diff (C := fun j : Fin 2 ↦ Fin (dims j) → ℂ), ?_⟩
  have h1 : Module.finrank ℂ
      (cochainCohomology (C := fun j : Fin 2 ↦ Fin (dims j) → ℂ) d0 0) = 1 := by
    simpa [dims] using finrank_cochainCohomology_zero_diff dims 0
  omega

/-- **Drop-one sharpness (`HasCasimirHomotopy`)**: dropping the Kuga--Casimir homotopy condition
allows a valid Matsushima datum whose mismatched-Casimir representation still contributes
positively to cohomology. -/
theorem matsushima_sharpness_drop_homotopy :
    ∃ D : MatsushimaDecompositionDatum (Fin 1),
      IsMatsushimaDecomposition D ∧
      (∀ π ∈ D.spectrum, D.repCasimir π ≠
        (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ)) ∧
      matsushimaTotalCohomologyDim D 0 ≠ 0 := by
  let dims : Fin 3 → ℕ := fun i ↦ if i.val = 0 then 1 else 0
  let D : MatsushimaDecompositionDatum (Fin 1) :=
    { sigP := 1, sigQ := 1, coeffWeight := 0, spectrum := Finset.univ,
      multiplicity := fun _ ↦ 1, repCasimir := fun _ ↦ 1, repCochainDim := fun _ ↦ dims,
      repDiff := fun _ _ ↦ 0, totalCochainDim := dims, totalDiff := fun _ ↦ 0,
      decompEquiv := fun i ↦ LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_pi, Module.finrank_pi_fintype ℂ]; simp [Module.finrank_pi_fintype ℂ]) }
  have hvalid : IsMatsushimaDecomposition D :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun i _ ↦ by
      change D.decompEquiv i.succ 0 = 0; exact map_zero _⟩
  have hcas0 : casimirEigenvalue (1 + 1) (dualWeight (0 : Fin (1 + 1) → ℤ)) = 0 := by
    have hdw : dualWeight (0 : Fin (1 + 1) → ℤ) = 0 := by ext i; simp [dualWeight]
    rw [hdw, casimirEigenvalue_zero]
  have hne : ∀ π ∈ D.spectrum, D.repCasimir π ≠
      (casimirEigenvalue (D.sigP + D.sigQ) (dualWeight D.coeffWeight) : ℂ) := fun _ _ ↦ by
    simp [D, hcas0]
  have hpos : matsushimaTotalCohomologyDim D 0 = 1 := finrank_cochainCohomology_zero_diff dims 0
  exact ⟨D, hvalid, hne, by omega⟩

/-- **Drop-one sharpness (`IsCochainComplex` in Euler--Poincare)**: dropping `d² = 0` allows a
graded family `ℂ → ℂ → ℂ` with `d^0 = d^1 = Id` whose cochain Euler characteristic (`1`) differs
from its cohomology Euler characteristic (`0`). -/
theorem eulerCharacteristic_sharpness_drop_cochain :
    ∃ d : Fin 2 → (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ),
      ¬ IsCochainComplex (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d ∧
      eulerCharacteristicCochain (𝕜 := ℂ) (fun _ : Fin 3 ↦ Fin 1 → ℂ) ≠
        eulerCharacteristicCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d := by
  let d : Fin 2 → (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := fun _ ↦ LinearMap.id
  have hnot : ¬ IsCochainComplex (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d := fun hd ↦ by
    have h0 := congrFun (hd 0 1 rfl (fun _ ↦ (1 : ℂ))) 0; simp [d] at h0
  have hch : eulerCharacteristicCochain (𝕜 := ℂ) (fun _ : Fin 3 ↦ Fin 1 → ℂ) = 1 := by
    unfold eulerCharacteristicCochain; rw [Fin.sum_univ_three]; simp
  have hH_cast : ∀ j : Fin 2,
      Module.finrank ℂ (cochainCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d j.castSucc) = 0 :=
    fun j ↦ by
      have hZ : cochainCocycles (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d j.castSucc = ⊥ := by
        rw [cochainCocycles, Fin.lastCases_castSucc]; simp [d]
      have _ : Subsingleton (cochainCocycles (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d j.castSucc) := by
        rw [hZ]; infer_instance
      have _ : Subsingleton (cochainCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d j.castSucc) :=
        Quotient.instSubsingletonQuotient _
      exact Module.finrank_zero_of_subsingleton
  have hH2 : Module.finrank ℂ (cochainCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d 2) = 0 := by
    have hB : cochainCoboundaries (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d (1 : Fin 2).succ = ⊤ := by
      rw [cochainCoboundaries, Fin.cases_succ]; simp [d]
    have htop : (cochainCoboundaries (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d 2).comap
        (cochainCocycles (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d 2).subtype = ⊤ := by
      change (cochainCoboundaries (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d (1 : Fin 2).succ).comap _ = ⊤
      rw [hB, Submodule.comap_top]
    have _ : Subsingleton (cochainCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d 2) := by
      rw [cochainCohomology, htop]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  have hcoh : eulerCharacteristicCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d = 0 := by
    unfold eulerCharacteristicCohomology; rw [Fin.sum_univ_three]
    rw [show Module.finrank ℂ (cochainCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d 0) = 0 from
      hH_cast 0, show Module.finrank ℂ (cochainCohomology (C := fun _ : Fin 3 ↦ Fin 1 → ℂ) d 1) = 0
      from hH_cast 1, hH2]; norm_num
  exact ⟨d, hnot, by omega⟩

end GroundAndSharpness

end PaperLib.RepresentationTheory.UnitaryDiscrete

end
