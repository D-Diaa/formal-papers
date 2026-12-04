module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Nakayama

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reduced Off-Diagonal GMA Bimodules and Galois Extension Injectivity

This module develops the reduced off-diagonal bimodule theory of generalized matrix algebras
(GMAs) and proves the canonical injection from reduced cotangent duals into Galois extension
cohomology following Bellaïche and Chenevier:
1. **Off-Diagonal GMA Bimodules & Reduced Cotangent Duals**: `augIdeal`, `BimodGma`, `pathSubmod`,
   `ReducedOffDiag`, `ReducedCotan`, `reducedDualEquiv`, and `cotanDualEquiv`.
2. **Twisted Cocycles & Upper-Triangular Extensions**: `galDiff1`, `galCocycleSubmod`, `galDiff0`,
   `galCoboundSubmod`, `Ext1Galois`, `upperExtMat`, and `upperExtRep`.
3. **Theorem 1.5.5, Corollary 1.5.7, & Nakayama Vanishing**: `GmaRep`, `gmaExtMap`,
   `gmaExtMap_injective`, `gmaExtMap_injective_of_idemp`, `linearIndependent_gmaExtMap`,
   `finrank_dual_le_finrank_ext1`, and `nakayama_reducedOffDiag_eq_bot`.
4. **Closed Ground Producers & Sharpness Obstructions**: rank-`2` and rank-`3` ground GMAs
   `rankTwoGma` and `rankThreeGma`, representations `rankTwoRep`, `rankThreeRep`, and
   `unadaptedRep`, dimension drop `1 < 2`, and sharpness obstructions.

## Main declarations
* `NumberTheory.GaloisDeformation.ReducibleHomExt1.BimodGma`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.ReducedOffDiag`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.Ext1Galois`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.GmaRep`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.gmaExtMap`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.gmaExtMap_injective`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.gmaExtMap_injective_of_idemp`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.finrank_dual_le_finrank_ext1`,
  `NumberTheory.GaloisDeformation.ReducibleHomExt1.nakayama_reducedOffDiag_eq_bot`.

## Source correspondence
* Joël Bellaïche and Gaëtan Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Section 1.5.2, Section 1.5.3, Theorem 1.5.5, and Corollary 1.5.7.
* Raphaël Rouquier, *Caractérisation des caractères et pseudo-caractères*,
  Bull. Soc. Math. France 124 (1996), Theorem 5.1.

-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.ReducibleHomExt1

universe u v w uG

private theorem forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1
private theorem forall_fin_two₂ {P : Fin 2 → Fin 2 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1) (i j : Fin 2) : P i j := by
  fin_cases i
  · exact forall_fin_two (P := P 0) h00 h01 j
  · exact forall_fin_two (P := P 1) h10 h11 j
private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem forall_fin_three₂ {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) (i j : Fin 3) : P i j := by
  fin_cases i
  · exact forall_fin_three (P := P 0) h00 h01 h02 j
  · exact forall_fin_three (P := P 1) h10 h11 h12 j
  · exact forall_fin_three (P := P 2) h20 h21 h22 j
private theorem matTwo_ext {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j
  exact forall_fin_two₂ (P := fun a b ↦ M a b = N a b) h00 h01 h10 h11 i j

/-! ### 1. Augmentation ideals, off-diagonal GMA bimodules, and reduced cotangent duals -/

section BimodulesAndDuals

/-- The augmentation ideal `ker(R → k)` of a commutative ring `R` over a residue field `k`. -/
def augIdeal (R k : Type*) [CommRing R] [Field k] [Algebra R k] : Ideal R :=
  RingHom.ker (algebraMap R k)
/-- For a local ring `R`, `augIdeal R (IsLocalRing.ResidueField R)` equals `maximalIdeal R`. -/
theorem augIdeal_residueField (R : Type*) [CommRing R] [IsLocalRing R] :
    augIdeal R (IsLocalRing.ResidueField R) = IsLocalRing.maximalIdeal R := by
  rw [augIdeal, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
/-- Every `R`-linear map from an `R`-module `M` into `k` vanishes on `augIdeal R k • ⊤`. -/
theorem augIdeal_smul_le_ker {R : Type u} [CommRing R] {k : Type w} [Field k] [Algebra R k]
    {M : Type v} [AddCommGroup M] [Module R M] (f : M →ₗ[R] k) :
    augIdeal R k • (⊤ : Submodule R M) ≤ LinearMap.ker f := by
  rw [Submodule.smul_le]
  intro r hr m _
  have hker : algebraMap R k r = 0 := hr
  rw [LinearMap.mem_ker, f.map_smul, Algebra.smul_def, hker, zero_mul]
/-- An `r × r` GMA bimodule array over `R` on `A i j`. -/
@[scoped ext]
structure BimodGma (R : Type u) [CommRing R] {r : ℕ} (A : Fin r → Fin r → Type v)
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)] where
  /-- Bilinear GMA multiplication `A_{i,h} × A_{h,j} → A_{i,j}`. -/
  mul : ∀ i h j : Fin r, A i h →ₗ[R] A h j →ₗ[R] A i j
  /-- Diagonal `R`-linear scalar projection `A_{i,i} → R`. -/
  diagProj : ∀ i : Fin r, A i i →ₗ[R] R
  /-- Adapted diagonal unit element `e_i ∈ A_{i,i}`. -/
  diagUnit : ∀ i : Fin r, A i i

variable {R : Type u} [CommRing R] {r : ℕ} {A : Fin r → Fin r → Type v}
  [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]

/-- Associativity predicate `(x * y) * z = x * (y * z)` across all quadruples `(i, h, l, j)`. -/
def IsAssocGma (B : BimodGma R A) : Prop :=
  ∀ (i h l j : Fin r) (x : A i h) (y : A h l) (z : A l j),
    B.mul i l j (B.mul i h l x y) z = B.mul i h j x (B.mul h l j y z)
/-- Rank-one diagonal scalar compatibility for `B : BimodGma R A`. -/
def IsScalarGma (B : BimodGma R A) : Prop :=
  (∀ i : Fin r, B.diagProj i (B.diagUnit i) = 1) ∧
    (∀ (i j : Fin r) (d : A i i) (x : A i j), B.mul i i j d x = B.diagProj i d • x) ∧
    (∀ (i j : Fin r) (x : A i j) (d : A j j), B.mul i j j x d = B.diagProj j d • x)
/-- Under `IsScalarGma`, `diagProj i` is multiplicative and `diagUnit` is a two-sided unit. -/
theorem diagProj_mul_and_unit {B : BimodGma R A} (hB : IsScalarGma B) (i j : Fin r)
    (d₁ d₂ : A i i) (x : A i j) :
    B.diagProj i (B.mul i i i d₁ d₂) = B.diagProj i d₁ * B.diagProj i d₂ ∧
      B.mul i i j (B.diagUnit i) x = x ∧ B.mul i j j x (B.diagUnit j) = x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hB.2.1 i i d₁ d₂, LinearMap.map_smul, smul_eq_mul]
  · rw [hB.2.1 i j (B.diagUnit i) x, hB.1 i, one_smul]
  · rw [hB.2.2 i j x (B.diagUnit j), hB.1 j, one_smul]
/-- Intermediate path submodule `∑_{h ≠ i, j} A_{i,h} A_{h,j} ≤ A_{i,j}`. -/
def pathSubmod (B : BimodGma R A) (i j : Fin r) : Submodule R (A i j) :=
  ⨆ h : {x : Fin r // x ≠ i ∧ x ≠ j},
    Submodule.span R (Set.range fun p : A i h.1 × A h.1 j ↦ B.mul i h.1 j p.1 p.2)
/-- Every two-step product through `h ≠ i, j` belongs to `pathSubmod B i j`. -/
theorem mul_mem_pathSubmod (B : BimodGma R A) {i h j : Fin r} (hhi : h ≠ i) (hhj : h ≠ j)
    (x : A i h) (y : A h j) : B.mul i h j x y ∈ pathSubmod B i j :=
  Submodule.mem_iSup_of_mem ⟨h, ⟨hhi, hhj⟩⟩ (Submodule.subset_span ⟨(x, y), rfl⟩)
/-- For `r = 2` and `i ≠ j`, `pathSubmod B i j = ⊥`. -/
theorem pathSubmod_two_eq_bot {A₂ : Fin 2 → Fin 2 → Type v}
    [∀ i j, AddCommGroup (A₂ i j)] [∀ i j, Module R (A₂ i j)]
    (B : BimodGma R A₂) {i j : Fin 2} (hij : i ≠ j) : pathSubmod B i j = ⊥ := by
  rw [pathSubmod, iSup_eq_bot]
  rintro ⟨h, hhi, hhj⟩
  have hno : ∀ a b c : Fin 2, a ≠ b → c ≠ a → c ≠ b → False := by decide
  exact False.elim (hno i j h hij hhi hhj)
/-- Reduced off-diagonal GMA bimodule `A'_{i,j} = A_{i,j} ⧸ pathSubmod B i j`. -/
def ReducedOffDiag (B : BimodGma R A) (i j : Fin r) : Type v := A i j ⧸ pathSubmod B i j
/-- Additive group structure on `ReducedOffDiag B i j`. -/
scoped instance instAddReduced (B : BimodGma R A) (i j : Fin r) :
    AddCommGroup (ReducedOffDiag B i j) := Submodule.Quotient.addCommGroup (pathSubmod B i j)
/-- `R`-module structure on `ReducedOffDiag B i j`. -/
scoped instance instModReduced (B : BimodGma R A) (i j : Fin r) :
    Module R (ReducedOffDiag B i j) := Submodule.Quotient.module (pathSubmod B i j)
/-- Finite generation of `A i j` over `R` descends to `ReducedOffDiag B i j`. -/
scoped instance instFinReduced (B : BimodGma R A) (i j : Fin r) [Module.Finite R (A i j)] :
    Module.Finite R (ReducedOffDiag B i j) :=
  Module.Finite.of_surjective (pathSubmod B i j).mkQ (Submodule.mkQ_surjective (pathSubmod B i j))
/-- Canonical `R`-linear projection `A_{i,j} →ₗ[R] ReducedOffDiag B i j`. -/
def reducedQuotMk (B : BimodGma R A) (i j : Fin r) : A i j →ₗ[R] ReducedOffDiag B i j :=
  (pathSubmod B i j).mkQ
/-- Products factoring through `h ≠ i, j` vanish in `ReducedOffDiag B i j`. -/
@[scoped simp]
theorem reducedQuotMk_mul_eq_zero (B : BimodGma R A) {i h j : Fin r} (hhi : h ≠ i)
    (hhj : h ≠ j) (x : A i h) (y : A h j) : reducedQuotMk B i j (B.mul i h j x y) = 0 := by
  change (pathSubmod B i j).mkQ (B.mul i h j x y) = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact mul_mem_pathSubmod B hhi hhj x y
/-- Residual cotangent quotient `A'_{i,j} ⧸ (m_R • A'_{i,j})` modulo `augIdeal R k`. -/
def ReducedCotan (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A) (i j : Fin r) : Type v :=
  ReducedOffDiag B i j ⧸ (augIdeal R k • (⊤ : Submodule R (ReducedOffDiag B i j)))
/-- Additive group structure on `ReducedCotan k B i j`. -/
scoped instance instAddCotan (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A)
    (i j : Fin r) : AddCommGroup (ReducedCotan k B i j) :=
  Submodule.Quotient.addCommGroup (augIdeal R k • (⊤ : Submodule R (ReducedOffDiag B i j)))
/-- `R`-module structure on `ReducedCotan k B i j`. -/
scoped instance instModCotan (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A)
    (i j : Fin r) : Module R (ReducedCotan k B i j) :=
  Submodule.Quotient.module (augIdeal R k • (⊤ : Submodule R (ReducedOffDiag B i j)))
/-- Canonical `R`-linear projection onto `ReducedCotan k B i j`. -/
def cotanQuotMk (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A) (i j : Fin r) :
    ReducedOffDiag B i j →ₗ[R] ReducedCotan k B i j :=
  (augIdeal R k • (⊤ : Submodule R (ReducedOffDiag B i j))).mkQ
/-- Subspace of `R`-linear functionals `f : A_{i,j} →ₗ[R] k` vanishing on `pathSubmod B i j`. -/
def pathAnnSubmod (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A) (i j : Fin r) :
    Submodule k (A i j →ₗ[R] k) :=
  LinearMap.ker ({ toFun := fun f : A i j →ₗ[R] k ↦ f.comp (pathSubmod B i j).subtype
                   map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
                   map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl } :
    (A i j →ₗ[R] k) →ₗ[k] (pathSubmod B i j →ₗ[R] k))
/-- Characterization of `pathAnnSubmod` and automatic vanishing on `augIdeal R k • ⊤`. -/
theorem mem_pathAnnSubmod_and_augIdeal (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A)
    (i j : Fin r) (f : A i j →ₗ[R] k) :
    (f ∈ pathAnnSubmod k B i j ↔ pathSubmod B i j ≤ LinearMap.ker f) ∧
      augIdeal R k • (⊤ : Submodule R (A i j)) ≤ LinearMap.ker f := by
  refine ⟨?_, augIdeal_smul_le_ker f⟩
  rw [pathAnnSubmod, LinearMap.mem_ker]
  exact ⟨fun hf x hx ↦ LinearMap.congr_fun hf ⟨x, hx⟩,
    fun hle ↦ LinearMap.ext fun ⟨_, hx⟩ ↦ hle hx⟩
/-- Canonical `k`-linear equivalence identifying `Hom_R(A'_{i,j}, k)` with `pathAnnSubmod`. -/
def reducedDualEquiv (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A) (i j : Fin r) :
    (ReducedOffDiag B i j →ₗ[R] k) ≃ₗ[k] pathAnnSubmod k B i j where
  toFun φ := ⟨φ.comp (reducedQuotMk B i j), by
    rw [(mem_pathAnnSubmod_and_augIdeal k B i j _).1]
    intro x hx
    have hmk : reducedQuotMk B i j x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hmk, map_zero]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  invFun ψ := (pathSubmod B i j).liftQ ψ.1 ((mem_pathAnnSubmod_and_augIdeal k B i j ψ.1).1.mp ψ.2)
  left_inv φ := LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective (pathSubmod B i j) q
    rfl
  right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
/-- Canonical `k`-linear equivalence between duals of `ReducedCotan` and `ReducedOffDiag`. -/
def cotanDualEquiv (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A) (i j : Fin r) :
    (ReducedCotan k B i j →ₗ[R] k) ≃ₗ[k] (ReducedOffDiag B i j →ₗ[R] k) where
  toFun ψ := ψ.comp (cotanQuotMk k B i j)
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
  invFun φ :=
    (augIdeal R k • (⊤ : Submodule R (ReducedOffDiag B i j))).liftQ φ (augIdeal_smul_le_ker φ)
  left_inv ψ := LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl
/-- Surjectivity of `cotanQuotMk` and compatibility of `cotanDualEquiv` with `reducedDualEquiv`. -/
theorem cotanDualEquiv_symm_apply (k : Type w) [Field k] [Algebra R k] (B : BimodGma R A)
    (i j : Fin r) (φ : ReducedOffDiag B i j →ₗ[R] k) (x : A i j) :
    Function.Surjective (cotanQuotMk k B i j) ∧
      ((cotanDualEquiv k B i j).symm φ : ReducedCotan k B i j →ₗ[R] k)
          (cotanQuotMk k B i j (reducedQuotMk B i j x)) =
        (reducedDualEquiv k B i j φ).1 x := ⟨Submodule.mkQ_surjective _, rfl⟩

end BimodulesAndDuals

/-! ### 2. Twisted 1-cocycles, 1-coboundaries, and upper-triangular Galois extensions -/

section GaloisExt1

variable {G : Type uG} [Monoid G] {k : Type w} [Field k]

/-- Degree-`1` twisted cochain differential `d¹ : (G → k) →ₗ[k] (G × G → k)`. -/
def galDiff1 (ρi ρj : G →* kˣ) : (G → k) →ₗ[k] (G × G → k) where
  toFun c p := c (p.1 * p.2) - (ρi p.1 : k) * c p.2 - c p.1 * (ρj p.2 : k)
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply]
    ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Twisted `1`-cocycle subspace `Z¹(G, Hom_k(ρj, ρi)) = ker galDiff1`. -/
def galCocycleSubmod (ρi ρj : G →* kˣ) : Submodule k (G → k) := LinearMap.ker (galDiff1 ρi ρj)
/-- Membership in `galCocycleSubmod ρi ρj` is equivalent to the twisted `1`-cocycle law. -/
@[scoped simp]
theorem mem_galCocycleSubmod_iff {ρi ρj : G →* kˣ} {c : G → k} :
    c ∈ galCocycleSubmod ρi ρj ↔
      ∀ g₁ g₂ : G, c (g₁ * g₂) = (ρi g₁ : k) * c g₂ + c g₁ * (ρj g₂ : k) := by
  rw [galCocycleSubmod, LinearMap.mem_ker]
  refine ⟨fun hc g₁ g₂ ↦ ?_, fun hc ↦ ?_⟩
  · have h0 : c (g₁ * g₂) - (ρi g₁ : k) * c g₂ - c g₁ * (ρj g₂ : k) = 0 := congrFun hc (g₁, g₂)
    linear_combination h0
  · ext p
    change c (p.1 * p.2) - (ρi p.1 : k) * c p.2 - c p.1 * (ρj p.2 : k) = 0
    rw [hc p.1 p.2]
    ring
private theorem cocycle_apply_one {ρi ρj : G →* kˣ} {c : G → k}
    (hc : c ∈ galCocycleSubmod ρi ρj) : c 1 = 0 := by
  have h1 := mem_galCocycleSubmod_iff.mp hc 1 1
  simp only [mul_one, map_one, Units.val_one, one_mul] at h1
  linear_combination -h1
/-- Equivalence between `(ρi, ρj)`-cocycles and inhomogeneous `(ρi * ρj⁻¹)`-cocycles. -/
theorem normCocycle_iff_mem_cocycle (ρi ρj : G →* kˣ) (c : G → k) :
    (∀ g₁ g₂ : G, (((ρj (g₁ * g₂))⁻¹ : kˣ) : k) * c (g₁ * g₂) =
      (((ρj g₁)⁻¹ : kˣ) : k) * c g₁ +
        ((ρi g₁ : k) * (((ρj g₁)⁻¹ : kˣ) : k)) * ((((ρj g₂)⁻¹ : kˣ) : k) * c g₂)) ↔
      c ∈ galCocycleSubmod ρi ρj := by
  rw [mem_galCocycleSubmod_iff]
  refine ⟨fun hu g₁ g₂ ↦ ?_, fun hc g₁ g₂ ↦ ?_⟩
  · have hmul := congrArg (fun x : k ↦ (ρj (g₁ * g₂) : k) * x) (hu g₁ g₂)
    rw [← mul_assoc, Units.mul_inv (ρj (g₁ * g₂)), one_mul, map_mul, Units.val_mul] at hmul
    calc c (g₁ * g₂)
      _ = ((ρj g₁ : k) * (((ρj g₁)⁻¹ : kˣ) : k)) * (c g₁ * (ρj g₂ : k)) +
            ((ρj g₁ : k) * (((ρj g₁)⁻¹ : kˣ) : k)) *
              ((ρj g₂ : k) * (((ρj g₂)⁻¹ : kˣ) : k)) * ((ρi g₁ : k) * c g₂) := by
          rw [hmul]
          ring
      _ = (ρi g₁ : k) * c g₂ + c g₁ * (ρj g₂ : k) := by
          rw [Units.mul_inv (ρj g₁), Units.mul_inv (ρj g₂)]
          ring
  · have hinv₂ : (((ρj g₂)⁻¹ : kˣ) : k) * (ρj g₂ : k) = 1 := Units.inv_mul (ρj g₂)
    rw [map_mul, mul_inv_rev, Units.val_mul, hc g₁ g₂]
    linear_combination ((((ρj g₁)⁻¹ : kˣ) : k) * c g₁) * hinv₂
/-- Degree-`0` twisted coboundary map `d⁰ : k →ₗ[k] (G → k)` with `b ↦ (g ↦ (ρj g - ρi g) * b)`. -/
def galDiff0 (ρi ρj : G →* kˣ) : k →ₗ[k] (G → k) where
  toFun b g := ((ρj g : k) - (ρi g : k)) * b
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply]
    ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Cochain complex identity `d¹ ∘ d⁰ = 0`. -/
theorem galDiff1_comp_galDiff0 (ρi ρj : G →* kˣ) :
    (galDiff1 ρi ρj).comp (galDiff0 ρi ρj) = 0 := by
  ext p
  change galDiff0 ρi ρj 1 (p.1 * p.2) - (ρi p.1 : k) * galDiff0 ρi ρj 1 p.2 -
      galDiff0 ρi ρj 1 p.1 * (ρj p.2 : k) = 0
  simp only [galDiff0, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul]
  ring
/-- Principal `1`-coboundary subspace `B¹(G, Hom_k(ρj, ρi)) = range galDiff0`. -/
def galCoboundSubmod (ρi ρj : G →* kˣ) : Submodule k (G → k) := LinearMap.range (galDiff0 ρi ρj)
/-- Every twisted `1`-coboundary is a twisted `1`-cocycle: `B¹ ≤ Z¹`. -/
theorem galCoboundSubmod_le_cocycle (ρi ρj : G →* kˣ) :
    galCoboundSubmod ρi ρj ≤ galCocycleSubmod ρi ρj := by
  rintro _ ⟨b, rfl⟩
  exact LinearMap.congr_fun (galDiff1_comp_galDiff0 ρi ρj) b
/-- Corestricted coboundary map `k →ₗ[k] galCocycleSubmod ρi ρj`. -/
def coboundToCocycle (ρi ρj : G →* kˣ) : k →ₗ[k] galCocycleSubmod ρi ρj :=
  LinearMap.codRestrict (galCocycleSubmod ρi ρj) (galDiff0 ρi ρj) fun b ↦
    galCoboundSubmod_le_cocycle ρi ρj ⟨b, rfl⟩
/-- Galois extension space `Ext^1_{k[G]}(ρj, ρi) = Z¹(G, Hom_k(ρj, ρi)) ⧸ B¹`. -/
def Ext1Galois (ρj ρi : G →* kˣ) : Type (max uG w) :=
  galCocycleSubmod ρi ρj ⧸ LinearMap.range (coboundToCocycle ρi ρj)
/-- Additive group structure on `Ext1Galois ρj ρi`. -/
scoped instance instAddExt1 (ρj ρi : G →* kˣ) : AddCommGroup (Ext1Galois ρj ρi) :=
  Submodule.Quotient.addCommGroup (LinearMap.range (coboundToCocycle ρi ρj))
/-- `k`-vector space structure on `Ext1Galois ρj ρi`. -/
scoped instance instModExt1 (ρj ρi : G →* kˣ) : Module k (Ext1Galois ρj ρi) :=
  Submodule.Quotient.module (LinearMap.range (coboundToCocycle ρi ρj))
/-- Finite-dimensionality of `Ext1Galois ρj ρi` whenever `G` is finite. -/
scoped instance instFinExt1 [Finite G] (ρj ρi : G →* kˣ) : Module.Finite k (Ext1Galois ρj ρi) :=
  Module.Finite.of_surjective (LinearMap.range (coboundToCocycle ρi ρj)).mkQ
    (Submodule.mkQ_surjective _)
/-- Canonical `k`-linear cohomology class projection `Z¹ →ₗ[k] Ext^1_{k[G]}(ρj, ρi)`. -/
def extClassMk (ρi ρj : G →* kˣ) : galCocycleSubmod ρi ρj →ₗ[k] Ext1Galois ρj ρi :=
  (LinearMap.range (coboundToCocycle ρi ρj)).mkQ
/-- Vanishing characterization for `extClassMk` and triviality on `coboundToCocycle`. -/
theorem extClassMk_eq_zero_iff (ρi ρj : G →* kˣ) (c : galCocycleSubmod ρi ρj) (b : k) :
    (extClassMk ρi ρj c = 0 ↔ (c : G → k) ∈ galCoboundSubmod ρi ρj) ∧
      extClassMk ρi ρj (coboundToCocycle ρi ρj b) = 0 := by
  refine ⟨?_, ?_⟩
  · change (LinearMap.range (coboundToCocycle ρi ρj)).mkQ c = 0 ↔ _
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, LinearMap.mem_range, galCoboundSubmod,
      LinearMap.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  · change (LinearMap.range (coboundToCocycle ρi ρj)).mkQ (coboundToCocycle ρi ρj b) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨b, rfl⟩
private def upperMat (a b d : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j ↦ if i = 0 then if j = 0 then a else b else if j = 0 then 0 else d
private theorem upperMat_one : upperMat (1 : k) 0 1 = 1 := matTwo_ext rfl rfl rfl rfl
private theorem upperMat_mul (a₁ b₁ d₁ a₂ b₂ d₂ : k) :
    upperMat a₁ b₁ d₁ * upperMat a₂ b₂ d₂ =
      upperMat (a₁ * a₂) (a₁ * b₂ + b₁ * d₂) (d₁ * d₂) :=
  matTwo_ext (by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (by ring : a₁ * a₂ + b₁ * 0 = a₁ * a₂))
    (by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rfl)
    (by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact (by ring : (0 : k) * a₂ + d₁ * 0 = 0))
    (by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact (by ring : (0 : k) * b₂ + d₁ * d₂ = d₁ * d₂))
/-- Block upper-triangular `2 × 2` matrix `[[ρi(g), c(g)], [0, ρj(g)]]` over `k`. -/
def upperExtMat (ρi ρj : G →* kˣ) (c : G → k) (g : G) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun a b ↦
    if a = 0 then if b = 0 then (ρi g : k) else c g else if b = 0 then 0 else (ρj g : k)
/-- `g ↦ upperExtMat ρi ρj c g` preserves multiplication iff `c ∈ galCocycleSubmod ρi ρj`. -/
theorem upperExtMat_mul_iff_cocycle (ρi ρj : G →* kˣ) (c : G → k) :
    (∀ g₁ g₂ : G,
      upperExtMat ρi ρj c (g₁ * g₂) = upperExtMat ρi ρj c g₁ * upperExtMat ρi ρj c g₂) ↔
      c ∈ galCocycleSubmod ρi ρj := by
  rw [mem_galCocycleSubmod_iff]
  refine ⟨fun hmul g₁ g₂ ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1)
      ((hmul g₁ g₂).trans (upperMat_mul (ρi g₁ : k) (c g₁) (ρj g₁ : k)
        (ρi g₂ : k) (c g₂) (ρj g₂ : k))), fun hc g₁ g₂ ↦ ?_⟩
  change upperMat (ρi (g₁ * g₂) : k) (c (g₁ * g₂)) (ρj (g₁ * g₂) : k) =
    upperMat (ρi g₁ : k) (c g₁) (ρj g₁ : k) * upperMat (ρi g₂ : k) (c g₂) (ρj g₂ : k)
  rw [upperMat_mul, map_mul, Units.val_mul, map_mul, Units.val_mul, hc g₁ g₂]
/-- Block upper-triangular `2 × 2` representation `G →* GL_2(k)` attached to `c`. -/
def upperExtRep (ρi ρj : G →* kˣ) (c : galCocycleSubmod ρi ρj) :
    G →* Matrix.GeneralLinearGroup (Fin 2) k where
  toFun g :=
    { val := upperExtMat ρi ρj c.1 g
      inv := Matrix.of fun a b ↦
        if a = 0 then if b = 0 then (((ρi g)⁻¹ : kˣ) : k)
          else -((((ρi g)⁻¹ : kˣ) : k) * c.1 g * (((ρj g)⁻¹ : kˣ) : k))
        else if b = 0 then 0 else (((ρj g)⁻¹ : kˣ) : k)
      val_inv := by
        change upperMat (ρi g : k) (c.1 g) (ρj g : k) * upperMat (((ρi g)⁻¹ : kˣ) : k)
          (-((((ρi g)⁻¹ : kˣ) : k) * c.1 g * (((ρj g)⁻¹ : kˣ) : k))) (((ρj g)⁻¹ : kˣ) : k) = 1
        rw [upperMat_mul, Units.mul_inv (ρi g), Units.mul_inv (ρj g), ← upperMat_one]
        congr 1
        have hi : (ρi g : k) * (((ρi g)⁻¹ : kˣ) : k) = 1 := Units.mul_inv (ρi g)
        linear_combination -(c.1 g * (((ρj g)⁻¹ : kˣ) : k)) * hi
      inv_val := by
        change upperMat (((ρi g)⁻¹ : kˣ) : k)
          (-((((ρi g)⁻¹ : kˣ) : k) * c.1 g * (((ρj g)⁻¹ : kˣ) : k))) (((ρj g)⁻¹ : kˣ) : k) *
          upperMat (ρi g : k) (c.1 g) (ρj g : k) = 1
        rw [upperMat_mul, Units.inv_mul (ρi g), Units.inv_mul (ρj g), ← upperMat_one]
        congr 1
        have hj : (((ρj g)⁻¹ : kˣ) : k) * (ρj g : k) = 1 := Units.inv_mul (ρj g)
        linear_combination -((((ρi g)⁻¹ : kˣ) : k) * c.1 g) * hj }
  map_one' := by
    apply Units.ext
    change upperMat (ρi 1 : k) (c.1 1) (ρj 1 : k) = 1
    rw [map_one, Units.val_one, map_one, Units.val_one, cocycle_apply_one c.2, upperMat_one]
  map_mul' g₁ g₂ := Units.ext ((upperExtMat_mul_iff_cocycle ρi ρj c.1).mpr c.2 g₁ g₂)
/-- Underlying matrix identity for `upperExtRep`. -/
@[scoped simp]
theorem coe_upperExtRep (ρi ρj : G →* kˣ) (c : galCocycleSubmod ρi ρj) (g : G) :
    (upperExtRep ρi ρj c g : Matrix (Fin 2) (Fin 2) k) = upperExtMat ρi ρj c.1 g := rfl
/-- Upper-triangular unipotent unit `[[1, b], [0, 1]] ∈ GL_2(k)`. -/
def upperUnipUnit (b : k) : Matrix.GeneralLinearGroup (Fin 2) k where
  val := Matrix.of fun i j ↦ if i = 0 then if j = 0 then 1 else b else if j = 0 then 0 else 1
  inv := Matrix.of fun i j ↦ if i = 0 then if j = 0 then 1 else -b else if j = 0 then 0 else 1
  val_inv := by
    change upperMat (1 : k) b 1 * upperMat 1 (-b) 1 = 1
    rw [upperMat_mul, mul_one, one_mul, mul_one, neg_add_cancel, upperMat_one]
  inv_val := by
    change upperMat (1 : k) (-b) 1 * upperMat 1 b 1 = 1
    rw [upperMat_mul, mul_one, one_mul, mul_one, add_neg_cancel, upperMat_one]
/-- Conjugating `upperExtMat ρi ρj c g` by `upperUnipUnit b` adds `galDiff0 ρi ρj b`. -/
theorem conj_upperExtMat_eq (ρi ρj : G →* kˣ) (c : G → k) (b : k) (g : G) :
    (upperUnipUnit b : Matrix (Fin 2) (Fin 2) k) * upperExtMat ρi ρj c g *
      (((upperUnipUnit b)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      upperExtMat ρi ρj (c + galDiff0 ρi ρj b) g := by
  have hinv : (upperUnipUnit b)⁻¹ = upperUnipUnit (-b) :=
    inv_eq_of_mul_eq_one_right (Units.ext (upperUnipUnit b).val_inv)
  rw [hinv]
  change upperMat 1 b 1 * upperMat (ρi g : k) (c g) (ρj g : k) * upperMat 1 (-b) 1 =
    upperMat (ρi g : k) (c g + ((ρj g : k) - (ρi g : k)) * b) (ρj g : k)
  rw [upperMat_mul, upperMat_mul]
  congr 1
  · ring
  · ring
  · ring
/-- Unipotent splitting predicate for a `2 × 2` block upper-triangular extension `upperExtMat`. -/
def IsSplitExt (ρi ρj : G →* kˣ) (c : G → k) : Prop :=
  ∃ b : k, ∀ g : G,
    (upperUnipUnit b : Matrix (Fin 2) (Fin 2) k) * upperExtMat ρi ρj c g *
      (((upperUnipUnit b)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      upperExtMat ρi ρj 0 g
/-- Every principal `1`-coboundary `galDiff0 ρi ρj b` defines a split `2 × 2` extension. -/
theorem isSplitExt_galDiff0 (ρi ρj : G →* kˣ) (b : k) : IsSplitExt ρi ρj (galDiff0 ρi ρj b) :=
  ⟨-b, fun g ↦ by rw [conj_upperExtMat_eq, map_neg, add_neg_cancel]⟩
/-- Splitting characterization: `IsSplitExt ρi ρj c` holds iff `c ∈ galCoboundSubmod ρi ρj`. -/
theorem isSplitExt_iff_mem_cobound (ρi ρj : G →* kˣ) (c : G → k) :
    IsSplitExt ρi ρj c ↔ c ∈ galCoboundSubmod ρi ρj := by
  refine ⟨?_, fun ⟨b, hb⟩ ↦ hb ▸ isSplitExt_galDiff0 ρi ρj b⟩
  rintro ⟨b, hb⟩
  refine ⟨-b, funext fun g ↦ ?_⟩
  have h01 : c g + ((ρj g : k) - (ρi g : k)) * b = 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1)
      ((conj_upperExtMat_eq ρi ρj c b g).symm.trans (hb g))
  change ((ρj g : k) - (ρi g : k)) * (-b) = c g
  linear_combination -h01
/-- Unipotent conjugation classification on `Ext1Galois`. -/
theorem extClassMk_eq_iff_conj (ρi ρj : G →* kˣ) (c₁ c₂ : galCocycleSubmod ρi ρj) :
    extClassMk ρi ρj c₁ = extClassMk ρi ρj c₂ ↔
      ∃ b : k, ∀ g : G,
        (upperUnipUnit b : Matrix (Fin 2) (Fin 2) k) *
          (upperExtRep ρi ρj c₁ g : Matrix (Fin 2) (Fin 2) k) *
          (((upperUnipUnit b)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) :
            Matrix (Fin 2) (Fin 2) k) =
          (upperExtRep ρi ρj c₂ g : Matrix (Fin 2) (Fin 2) k) := by
  rw [← sub_eq_zero, ← map_sub, (extClassMk_eq_zero_iff ρi ρj (c₁ - c₂) 0).1]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨-b, fun g ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ⟨-b, funext fun g ↦ ?_⟩⟩
  · rw [coe_upperExtRep, coe_upperExtRep, conj_upperExtMat_eq]
    have hsum : c₁.1 + galDiff0 ρi ρj (-b) = c₂.1 := funext fun x ↦ by
      have hx : galDiff0 ρi ρj b x = c₁.1 x - c₂.1 x := congrFun hb x
      rw [Pi.add_apply, map_neg, Pi.neg_apply]
      linear_combination -hx
    rw [hsum]
  · have h01 : c₁.1 g + ((ρj g : k) - (ρi g : k)) * b = c₂.1 g :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1)
        ((conj_upperExtMat_eq ρi ρj c₁.1 b g).symm.trans (hb g))
    change ((ρj g : k) - (ρi g : k)) * (-b) = c₁.1 g - c₂.1 g
    linear_combination -h01

end GaloisExt1

/-! ### 3. Bellaïche–Chenevier Theorem 1.5.5, Corollary 1.5.7, and Nakayama vanishing -/

section Theorem155AndCor157

/-- A GMA representation of `G` into `B : BimodGma R A`. -/
@[scoped ext]
structure GmaRep (G : Type uG) [Monoid G] {R : Type u} [CommRing R] (k : Type w) [Field k]
    [Algebra R k] {r : ℕ} {A : Fin r → Fin r → Type v} [∀ i j, AddCommGroup (A i j)]
    [∀ i j, Module R (A i j)] (B : BimodGma R A) where
  /-- Matrix-block coordinate `ρ(g)_{i,j} ∈ A_{i,j}` of `g : G`. -/
  coord : G → ∀ i j : Fin r, A i j
  /-- Residual character `ρ̄_i : G →* kˣ` attached to the `i`-th diagonal block modulo `m_R`. -/
  resChar : Fin r → (G →* kˣ)

variable {G : Type uG} [Monoid G] {R : Type u} [CommRing R] {k : Type w} [Field k] [Algebra R k]
  {r : ℕ} {A : Fin r → Fin r → Type v} [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
  {B : BimodGma R A}

/-- Compatibility laws for a GMA representation `P : GmaRep G k B`. -/
def IsGmaRep (P : GmaRep G k B) : Prop :=
  (∀ i : Fin r, P.coord 1 i i = B.diagUnit i) ∧
    (∀ i j : Fin r, i ≠ j → P.coord 1 i j = 0) ∧
    (∀ (g₁ g₂ : G) (i j : Fin r),
      P.coord (g₁ * g₂) i j = ∑ h : Fin r, B.mul i h j (P.coord g₁ i h) (P.coord g₂ h j)) ∧
    (∀ (g : G) (i : Fin r), algebraMap R k (B.diagProj i (P.coord g i i)) = (P.resChar i g : k))
/-- Off-diagonal generation predicate asserting `{ρ(g)_{i,j} | g ∈ G}` spans `A_{i,j}` over `R`. -/
def IsCoordSpan (P : GmaRep G k B) (i j : Fin r) : Prop :=
  Submodule.span R (Set.range fun g : G ↦ P.coord g i j) = ⊤
/-- Adapted residual separation at `(i, j)` via an element `g₀ : G`. -/
def IsAdaptedSep (P : GmaRep G k B) (i j : Fin r) : Prop :=
  ∃ g₀ : G, P.resChar i g₀ ≠ P.resChar j g₀ ∧ P.coord g₀ i j ∈ pathSubmod B i j
/-- Raw `(i, j)` extension cochain `c_f(g) = f(q_{i,j}(ρ(g)_{i,j}))`. -/
def gmaRawCocycle (P : GmaRep G k B) (i j : Fin r) (f : ReducedOffDiag B i j →ₗ[R] k) (g : G) :
    k := f (reducedQuotMk B i j (P.coord g i j))
/-- **Bellaïche–Chenevier Cocycle Law (§1.5.3)** for `i ≠ j`. -/
theorem gmaRawCocycle_mem_cocycle {P : GmaRep G k B} (hB : IsScalarGma B) (hP : IsGmaRep P)
    {i j : Fin r} (hij : i ≠ j) (f : ReducedOffDiag B i j →ₗ[R] k) :
    gmaRawCocycle P i j f ∈ galCocycleSubmod (P.resChar i) (P.resChar j) := by
  rw [mem_galCocycleSubmod_iff]
  intro g₁ g₂
  unfold gmaRawCocycle
  rw [hP.2.2.1 g₁ g₂ i j, map_sum, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ h ∈ (Finset.univ.erase i).erase j,
      f (reducedQuotMk B i j (B.mul i h j (P.coord g₁ i h) (P.coord g₂ h j))) = 0 :=
    Finset.sum_eq_zero fun h hh ↦ by
      rw [reducedQuotMk_mul_eq_zero B (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
        (Finset.mem_erase.mp hh).1, map_zero]
  rw [hrest, zero_add, hB.2.1 i j (P.coord g₁ i i) (P.coord g₂ i j),
    hB.2.2 i j (P.coord g₁ i j) (P.coord g₂ j j), LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, LinearMap.map_smul, Algebra.smul_def, Algebra.smul_def,
    hP.2.2.2 g₁ i, hP.2.2.2 g₂ j]
  ring
/-- Canonical `k`-linear map `Hom_R(A'_{i,j}, k) →ₗ[k] Ext^1_{k[G]}(ρ̄_j, ρ̄_i)`. -/
def gmaExtMap {P : GmaRep G k B} (hB : IsScalarGma B) (hP : IsGmaRep P) {i j : Fin r}
    (hij : i ≠ j) :
    (ReducedOffDiag B i j →ₗ[R] k) →ₗ[k] Ext1Galois (P.resChar j) (P.resChar i) where
  toFun f := extClassMk (P.resChar i) (P.resChar j)
    ⟨gmaRawCocycle P i j f, gmaRawCocycle_mem_cocycle hB hP hij f⟩
  map_add' _ _ := by
    rw [← map_add]
    congr 1
  map_smul' _ _ := by
    rw [← map_smul, RingHom.id_apply]
    congr 1
private theorem eq_zero_of_forall_coord_eq_zero {P : GmaRep G k B} {i j : Fin r}
    (hspan : IsCoordSpan P i j) {f : ReducedOffDiag B i j →ₗ[R] k}
    (hvan : ∀ g : G, gmaRawCocycle P i j f g = 0) : f = 0 := by
  have hle : (⊤ : Submodule R (A i j)) ≤ LinearMap.ker (f.comp (reducedQuotMk B i j)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hvan g
  ext q
  obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective (pathSubmod B i j) q
  exact hle Submodule.mem_top
/-- **Bellaïche–Chenevier Theorem 1.5.5 (Adapted Separation Form)**. -/
theorem gmaExtMap_injective {P : GmaRep G k B} (hB : IsScalarGma B) (hP : IsGmaRep P)
    {i j : Fin r} (hij : i ≠ j) (hspan : IsCoordSpan P i j) (hsep : IsAdaptedSep P i j) :
    Function.Injective (gmaExtMap hB hP hij) ∧ LinearMap.ker (gmaExtMap hB hP hij) = ⊥ := by
  have hker : LinearMap.ker (gmaExtMap hB hP hij) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    change extClassMk (P.resChar i) (P.resChar j) _ = 0 at hf
    rw [(extClassMk_eq_zero_iff (P.resChar i) (P.resChar j) _ 0).1] at hf
    obtain ⟨b, hb⟩ := hf
    obtain ⟨g₀, hne, hmem⟩ := hsep
    have hmk0 : reducedQuotMk B i j (P.coord g₀ i j) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hmem
    have hc0 : gmaRawCocycle P i j f g₀ = 0 := by rw [gmaRawCocycle, hmk0, map_zero]
    have hfun : ((P.resChar j g₀ : k) - (P.resChar i g₀ : k)) * b = gmaRawCocycle P i j f g₀ :=
      congrFun hb g₀
    have hb0 : b = 0 := (mul_eq_zero.mp (hfun.trans hc0)).resolve_left
      (sub_ne_zero.mpr fun hval ↦ hne (Units.ext hval.symm))
    refine eq_zero_of_forall_coord_eq_zero hspan fun g ↦ ?_
    have hfg : ((P.resChar j g : k) - (P.resChar i g : k)) * b = gmaRawCocycle P i j f g :=
      congrFun hb g
    rw [hb0, mul_zero] at hfg
    exact hfg.symm
  exact ⟨LinearMap.ker_eq_bot.mp hker, hker⟩
/-- **Bellaïche–Chenevier Theorem 1.5.5 & Rouquier Theorem 5.1 (Group-Algebra Idempotent Form)**. -/
theorem gmaExtMap_injective_of_idemp {P : GmaRep G k B} (hB : IsScalarGma B)
    (hP : IsGmaRep P) {i j : Fin r} (hij : i ≠ j) (hspan : IsCoordSpan P i j)
    (z : MonoidAlgebra R G)
    (hzi : ∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (P.resChar i g : k) = 1)
    (hzj : ∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (P.resChar j g : k) = 0)
    (hzij : (∑ g ∈ z.coeff.support, z.coeff g • P.coord g i j) ∈ pathSubmod B i j) :
    Function.Injective (gmaExtMap hB hP hij) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  change extClassMk (P.resChar i) (P.resChar j) _ = 0 at hf
  rw [(extClassMk_eq_zero_iff (P.resChar i) (P.resChar j) _ 0).1] at hf
  obtain ⟨b, hb⟩ := hf
  have hmk0 : reducedQuotMk B i j (∑ g ∈ z.coeff.support, z.coeff g • P.coord g i j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hzij
  have hf0 : f (reducedQuotMk B i j (∑ g ∈ z.coeff.support, z.coeff g • P.coord g i j)) = 0 := by
    rw [hmk0, map_zero]
  have hcob : f (reducedQuotMk B i j (∑ g ∈ z.coeff.support, z.coeff g • P.coord g i j)) = -b := by
    rw [map_sum, map_sum]
    have hstep : (∑ g ∈ z.coeff.support, f (reducedQuotMk B i j (z.coeff g • P.coord g i j))) =
        ∑ g ∈ z.coeff.support,
          algebraMap R k (z.coeff g) * (((P.resChar j g : k) - (P.resChar i g : k)) * b) :=
      Finset.sum_congr rfl fun g _ ↦ by
        have hfg : ((P.resChar j g : k) - (P.resChar i g : k)) * b = gmaRawCocycle P i j f g :=
          congrFun hb g
        rw [LinearMap.map_smul, LinearMap.map_smul, Algebra.smul_def, ← gmaRawCocycle, ← hfg]
    have hlin : (∑ g ∈ z.coeff.support,
          algebraMap R k (z.coeff g) * (((P.resChar j g : k) - (P.resChar i g : k)) * b)) =
        ((∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (P.resChar j g : k)) -
          (∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (P.resChar i g : k))) * b := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstep, hlin, hzj, hzi]
    ring
  have hb0 : b = 0 := by linear_combination -(hcob.symm.trans hf0)
  refine eq_zero_of_forall_coord_eq_zero hspan fun g ↦ ?_
  have hfg : ((P.resChar j g : k) - (P.resChar i g : k)) * b = gmaRawCocycle P i j f g :=
    congrFun hb g
  rw [hb0, mul_zero] at hfg
  exact hfg.symm
/-- **Bellaïche–Chenevier Corollary 1.5.7 (Linearly Independent Non-Split Extensions)**. -/
theorem linearIndependent_gmaExtMap {P : GmaRep G k B} (hB : IsScalarGma B) (hP : IsGmaRep P)
    {i j : Fin r} (hij : i ≠ j) (hspan : IsCoordSpan P i j) (hsep : IsAdaptedSep P i j)
    {ι : Type*} {v : ι → (ReducedOffDiag B i j →ₗ[R] k)} (hv : LinearIndependent k v) :
    LinearIndependent k (fun a : ι ↦ gmaExtMap hB hP hij (v a)) ∧
      ∀ a : ι, ¬ IsSplitExt (P.resChar i) (P.resChar j) (gmaRawCocycle P i j (v a)) := by
  have hinj := gmaExtMap_injective hB hP hij hspan hsep
  refine ⟨LinearIndependent.map' hv (gmaExtMap hB hP hij) hinj.2, fun a hsplit ↦ ?_⟩
  rw [isSplitExt_iff_mem_cobound, ← (extClassMk_eq_zero_iff (P.resChar i) (P.resChar j)
    ⟨gmaRawCocycle P i j (v a), gmaRawCocycle_mem_cocycle hB hP hij (v a)⟩ 0).1] at hsplit
  exact (hv.ne_zero a) (hinj.1 (hsplit.trans (map_zero (gmaExtMap hB hP hij)).symm))
/-- **Bellaïche–Chenevier Corollary 1.5.7 (Dimension Bound)**. -/
theorem finrank_dual_le_finrank_ext1 {P : GmaRep G k B} (hB : IsScalarGma B) (hP : IsGmaRep P)
    {i j : Fin r} (hij : i ≠ j) (hspan : IsCoordSpan P i j) (hsep : IsAdaptedSep P i j)
    [Module.Finite k (Ext1Galois (P.resChar j) (P.resChar i))] :
    Module.finrank k (ReducedOffDiag B i j →ₗ[R] k) ≤
      Module.finrank k (Ext1Galois (P.resChar j) (P.resChar i)) :=
  LinearMap.finrank_le_finrank_of_injective (gmaExtMap_injective hB hP hij hspan hsep).1
private theorem exists_linear_ne_zero_of_quot_ne_zero {M' : Type v} [AddCommGroup M']
    [Module R M'] [IsLocalRing R] {x : M'}
    (hq : (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M')).mkQ x ≠ 0) :
    ∃ f : M' →ₗ[R] IsLocalRing.ResidueField R, f x ≠ 0 := by
  let K := IsLocalRing.ResidueField R
  let e := TensorProduct.quotTensorEquivQuotSMul M' (IsLocalRing.maximalIdeal R)
  let q := (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M')).mkQ x
  have hv0 : e.symm q ≠ 0 := fun h0 ↦ hq (e.symm.injective (h0.trans (map_zero e.symm).symm))
  let b := Module.Basis.ofVectorSpace K (TensorProduct R K M')
  have hrepr : b.repr (e.symm q) ≠ 0 :=
    fun h0 ↦ hv0 (b.repr.injective (h0.trans (map_zero b.repr).symm))
  have hex : ∃ idx, b.coord idx (e.symm q) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  obtain ⟨idx, hidx⟩ := hex
  exact ⟨(((b.coord idx).restrictScalars R).comp e.symm.toLinearMap).comp
    (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M')).mkQ, hidx⟩
/-- **Bellaïche–Chenevier Corollary 1.5.7 (Nakayama Vanishing Criterion)** over a local ring. -/
theorem nakayama_reducedOffDiag_eq_bot [IsLocalRing R]
    {P : GmaRep G (IsLocalRing.ResidueField R) B}
    (hB : IsScalarGma B) (hP : IsGmaRep P) {i j : Fin r} (hij : i ≠ j)
    (hspan : IsCoordSpan P i j) (hsep : IsAdaptedSep P i j)
    [Module.Finite R (ReducedOffDiag B i j)]
    [Subsingleton (Ext1Galois (P.resChar j) (P.resChar i))] :
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R (ReducedOffDiag B i j)) = ⊤ ∧
      (⊤ : Submodule R (ReducedOffDiag B i j)) = ⊥ ∧ pathSubmod B i j = ⊤ := by
  have hinj := (gmaExtMap_injective hB hP hij hspan hsep).1
  have hsmul_top :
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (ReducedOffDiag B i j)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hnot
    have hq_ne :
        (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (ReducedOffDiag B i j))).mkQ x ≠ 0 := by
      rw [Ne, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hnot
    obtain ⟨f, hfx⟩ := exists_linear_ne_zero_of_quot_ne_zero hq_ne
    have hf0 : f = 0 :=
      hinj (Subsingleton.elim (gmaExtMap hB hP hij f) (gmaExtMap hB hP hij 0))
    rw [hf0, LinearMap.zero_apply] at hfx
    exact hfx rfl
  have hjac : IsLocalRing.maximalIdeal R ≤ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hbot : (⊤ : Submodule R (ReducedOffDiag B i j)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R)
      (⊤ : Submodule R (ReducedOffDiag B i j)) Module.Finite.fg_top (le_of_eq hsmul_top.symm) hjac
  refine ⟨hsmul_top, hbot, ?_⟩
  rw [eq_top_iff]
  intro a _
  have hmem : reducedQuotMk B i j a ∈ (⊤ : Submodule R (ReducedOffDiag B i j)) := Submodule.mem_top
  rw [hbot] at hmem
  exact (Submodule.Quotient.mk_eq_zero (pathSubmod B i j)).mp ((Submodule.mem_bot R).mp hmem)

end Theorem155AndCor157

/-! ### 4. Higher-rank closed ground producers (`r = 2`, `r = 3`) and sharpness obstructions -/

section GroundProducersAndSharpness

private theorem isAssocGma_of_offDiag {R : Type u} [CommRing R] {r : ℕ}
    {A : Fin r → Fin r → Type v} [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    {B : BimodGma R A} (hB : IsScalarGma B)
    (hoff : ∀ i h l j : Fin r, i ≠ h → h ≠ l → l ≠ j → ∀ (x : A i h) (y : A h l) (z : A l j),
      B.mul i l j (B.mul i h l x y) z = B.mul i h j x (B.mul h l j y z)) : IsAssocGma B := by
  intro i h l j x y z
  by_cases hih : i = h
  · subst hih
    rw [hB.2.1 i l x y, hB.2.1 i j x (B.mul i l j y z), LinearMap.map_smul₂]
  · by_cases hhl : h = l
    · subst hhl
      rw [hB.2.2 i h x y, hB.2.1 h j y z, LinearMap.map_smul, LinearMap.map_smul,
        LinearMap.smul_apply]
    · by_cases hlj : l = j
      · subst hlj
        rw [hB.2.2 h l y z, hB.2.2 i l (B.mul i h l x y) z, LinearMap.map_smul]
      · exact hoff i h l j hih hhl hlj x y z
/-- Computable prime-field structure on `ZMod 3` extending `ZMod.commRing 3`. -/
scoped instance instFieldThree : Field (ZMod 3) :=
  { ZMod.commRing 3 with
    inv := Inv.inv
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_inv_cancel := fun a ha ↦ by
      rw [ZMod.mul_inv_eq_gcd]
      fin_cases a
      · exact absurd rfl ha
      · decide
      · decide
    inv_zero := ZMod.inv_zero 3
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl
    qsmul := _
    qsmul_def := fun _ _ ↦ rfl }
/-- Computable prime-field structure on `ZMod 5` extending `ZMod.commRing 5`. -/
scoped instance instFieldFive : Field (ZMod 5) :=
  { ZMod.commRing 5 with
    inv := Inv.inv
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_inv_cancel := fun a ha ↦ by
      rw [ZMod.mul_inv_eq_gcd]
      fin_cases a
      · exact absurd rfl ha
      · decide
      · decide
      · decide
      · decide
    inv_zero := ZMod.inv_zero 5
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl
    qsmul := _
    qsmul_def := fun _ _ ↦ rfl }
/-- Non-abelian `18`-element semidirect group `(ZMod 3)ˣ ⋉ (ZMod 3 × ZMod 3)`. -/
@[scoped ext]
structure AffTwo where
  /-- Multiplicative scaling unit in `(ZMod 3)ˣ`. -/
  scale : (ZMod 3)ˣ
  /-- First translation coordinate in `ZMod 3`. -/
  fstShift : ZMod 3
  /-- Second translation coordinate in `ZMod 3`. -/
  sndShift : ZMod 3
/-- Monoid structure `(a₁, x₁, y₁) * (a₂, x₂, y₂) = (a₁ * a₂, a₁ * x₂ + x₁, a₁ * y₂ + y₁)`. -/
scoped instance instMonoidAff : Monoid AffTwo where
  one := ⟨1, 0, 0⟩
  mul g₁ g₂ := ⟨g₁.scale * g₂.scale, (g₁.scale : ZMod 3) * g₂.fstShift + g₁.fstShift,
    (g₁.scale : ZMod 3) * g₂.sndShift + g₁.sndShift⟩
  mul_assoc g₁ g₂ g₃ := by
    refine AffTwo.ext (mul_assoc g₁.scale g₂.scale g₃.scale) ?_ ?_
    · change ((g₁.scale * g₂.scale : (ZMod 3)ˣ) : ZMod 3) * g₃.fstShift +
          ((g₁.scale : ZMod 3) * g₂.fstShift + g₁.fstShift) =
        (g₁.scale : ZMod 3) * ((g₂.scale : ZMod 3) * g₃.fstShift + g₂.fstShift) + g₁.fstShift
      rw [Units.val_mul]
      ring
    · change ((g₁.scale * g₂.scale : (ZMod 3)ˣ) : ZMod 3) * g₃.sndShift +
          ((g₁.scale : ZMod 3) * g₂.sndShift + g₁.sndShift) =
        (g₁.scale : ZMod 3) * ((g₂.scale : ZMod 3) * g₃.sndShift + g₂.sndShift) + g₁.sndShift
      rw [Units.val_mul]
      ring
  one_mul g := AffTwo.ext (one_mul g.scale)
    (by ring : (1 : ZMod 3) * g.fstShift + 0 = g.fstShift)
    (by ring : (1 : ZMod 3) * g.sndShift + 0 = g.sndShift)
  mul_one g := AffTwo.ext (mul_one g.scale)
    (by ring : (g.scale : ZMod 3) * 0 + g.fstShift = g.fstShift)
    (by ring : (g.scale : ZMod 3) * 0 + g.sndShift = g.sndShift)
/-- Finite-type instance on `AffTwo` (`18` elements). -/
scoped instance instFinAff : Finite AffTwo :=
  Finite.of_equiv ((ZMod 3)ˣ × ZMod 3 × ZMod 3)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, invFun := fun g ↦ (g.scale, g.fstShift, g.sndShift)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
/-- Closed `0`-binder torus generator `(-1, 0, 0)` of `AffTwo`. -/
def affTorusGen : AffTwo := ⟨Units.mk0 2 (by decide), 0, 0⟩
/-- Closed `0`-binder diagonal translation generator `(1, 1, 1)` of `AffTwo`. -/
def affShiftGen : AffTwo := ⟨1, 1, 1⟩
/-- Ground verification of all struct fields and non-commutativity of `AffTwo`. -/
theorem affTwo_generators_noncomm :
    (affTorusGen.scale : ZMod 3) = 2 ∧ affShiftGen.fstShift = 1 ∧
      affShiftGen.sndShift = 1 ∧ affTorusGen * affShiftGen ≠ affShiftGen * affTorusGen :=
  ⟨rfl, rfl, rfl, fun heq ↦
    absurd (congrArg AffTwo.fstShift heq : (2 : ZMod 3) * 1 + 0 = 1 * 0 + 1) (by decide)⟩
/-- Submodule family in `ZMod 3 × ZMod 3` for `rankTwoGma` (`⊤` at `(0, 1)`, `inl` elsewhere). -/
def rankTwoSubmod (i j : Fin 2) : Submodule (ZMod 3) (ZMod 3 × ZMod 3) :=
  if i = 0 ∧ j = 1 then ⊤ else LinearMap.range (LinearMap.inl (ZMod 3) (ZMod 3) (ZMod 3))
/-- Closed `0`-binder rank-`2` GMA bimodule over `ZMod 3` with `2`-dimensional `(0, 1)`-block. -/
def rankTwoGma : BimodGma (ZMod 3) (fun i j ↦ ↥(rankTwoSubmod i j)) where
  mul i h j :=
    if hih : i = h then
      LinearMap.mk₂ (ZMod 3)
        (fun x y ↦ ⟨x.1.1 • y.1, Eq.subst (motive := fun a ↦ x.1.1 • y.1 ∈ rankTwoSubmod a j)
          hih.symm ((rankTwoSubmod h j).smul_mem x.1.1 y.2)⟩)
        (fun x₁ x₂ y ↦ Subtype.ext (add_smul x₁.1.1 x₂.1.1 y.1))
        (fun c x y ↦ Subtype.ext (mul_smul c x.1.1 y.1))
        (fun x y₁ y₂ ↦ Subtype.ext (smul_add x.1.1 y₁.1 y₂.1))
        (fun c x y ↦ Subtype.ext (smul_comm x.1.1 c y.1))
    else if hhj : h = j then
      LinearMap.mk₂ (ZMod 3)
        (fun x y ↦ ⟨y.1.1 • x.1, Eq.subst (motive := fun b ↦ y.1.1 • x.1 ∈ rankTwoSubmod i b)
          hhj ((rankTwoSubmod i h).smul_mem y.1.1 x.2)⟩)
        (fun x₁ x₂ y ↦ Subtype.ext (smul_add y.1.1 x₁.1 x₂.1))
        (fun c x y ↦ Subtype.ext (smul_comm y.1.1 c x.1))
        (fun x y₁ y₂ ↦ Subtype.ext (add_smul y₁.1.1 y₂.1.1 x.1))
        (fun c x y ↦ Subtype.ext (mul_smul c y.1.1 x.1))
    else 0
  diagProj i := (LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3)).comp (rankTwoSubmod i i).subtype
  diagUnit i := ⟨(1, 0), by
    by_cases h : i = 0 ∧ i = 1
    · simp [rankTwoSubmod, h]
    · simp [rankTwoSubmod, h]⟩
private theorem mem_rankTwoSubmod_diag (i : Fin 2) {p : ZMod 3 × ZMod 3}
    (hp : p ∈ rankTwoSubmod i i) : p.2 = 0 := by
  have hnot : ¬ (i = 0 ∧ i = 1) := fun ⟨h0, h1⟩ ↦ absurd (h0.symm.trans h1) (by decide)
  unfold rankTwoSubmod at hp
  simp only [hnot, ↓reduceIte, LinearMap.mem_range] at hp
  rcases hp with ⟨_, rfl⟩
  rfl
/-- `rankTwoGma` is an associative scalar-diagonal GMA with `diagProj 0 (diagUnit 0) = 1`. -/
theorem isAssoc_and_scalar_rankTwoGma :
    IsAssocGma rankTwoGma ∧ IsScalarGma rankTwoGma ∧
      (rankTwoGma.diagProj 0 (rankTwoGma.diagUnit 0) = 1) := by
  have hsc : IsScalarGma rankTwoGma := by
    refine ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ Subtype.ext (by simp [rankTwoGma]), fun i j x d ↦ ?_⟩
    apply Subtype.ext
    by_cases hij : i = j
    · subst hij
      simp only [rankTwoGma, ↓reduceDIte, LinearMap.mk₂_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, Submodule.coe_subtype, SetLike.val_smul]
      exact Prod.ext (mul_comm x.1.1 d.1.1)
        (by simp [mem_rankTwoSubmod_diag i x.2, mem_rankTwoSubmod_diag i d.2])
    · simp [rankTwoGma, hij]
  refine ⟨isAssocGma_of_offDiag hsc fun i h l j hih hhl hlj x y z ↦ ?_, hsc, rfl⟩
  have hm1 : rankTwoGma.mul i h l x y = 0 := by simp [rankTwoGma, hih, hhl]
  have hm2 : rankTwoGma.mul h l j y z = 0 := by simp [rankTwoGma, hhl, hlj]
  rw [hm1, hm2, map_zero, LinearMap.zero_apply, map_zero]
/-- Closed `0`-binder GMA representation of `AffTwo` into `rankTwoGma`. -/
def rankTwoRep : GmaRep AffTwo (ZMod 3) rankTwoGma where
  coord g i j :=
    ⟨if i = 0 ∧ j = 1 then (g.fstShift, g.sndShift)
      else (if i = 0 ∧ j = 0 then (g.scale : ZMod 3) else if i = 1 ∧ j = 1 then 1 else 0, 0), by
      by_cases h : i = 0 ∧ j = 1
      · simp [rankTwoSubmod, h]
      · simp [rankTwoSubmod, h]⟩
  resChar i := match i with
    | 0 => { toFun := fun g ↦ g.scale, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } | 1 => 1
/-- `rankTwoRep` satisfies `IsGmaRep`, `IsCoordSpan`, and `IsAdaptedSep` at `(0, 1)`. -/
theorem isGmaRep_and_adapted_rankTwoRep :
    IsGmaRep rankTwoRep ∧ IsCoordSpan rankTwoRep 0 1 ∧
      IsAdaptedSep rankTwoRep 0 1 ∧ (rankTwoRep.coord affShiftGen 0 1).1 = (1, 1) := by
  refine ⟨⟨forall_fin_two rfl rfl, ?_, fun g₁ g₂ i j ↦ ?_, fun _ ↦ forall_fin_two rfl rfl⟩,
    ?_, ⟨affTorusGen, fun h ↦ absurd (congrArg Units.val h : (2 : ZMod 3) = 1) (by decide),
      Submodule.zero_mem _⟩, rfl⟩
  · intro i j
    exact forall_fin_two₂ (P := fun a b ↦ a ≠ b → rankTwoRep.coord 1 a b = 0)
      (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) i j
  · refine forall_fin_two₂ (P := fun a b ↦ rankTwoRep.coord (g₁ * g₂) a b =
        ∑ h, rankTwoGma.mul a h b (rankTwoRep.coord g₁ a h) (rankTwoRep.coord g₂ h b))
      ?_ ?_ ?_ ?_ i j
    · apply Subtype.ext
      rw [Fin.sum_univ_two]
      change (((g₁.scale * g₂.scale : (ZMod 3)ˣ) : ZMod 3), (0 : ZMod 3)) =
        (g₁.scale : ZMod 3) • ((g₂.scale : ZMod 3), (0 : ZMod 3)) + 0
      exact Prod.ext (by simp [Units.val_mul]) (by simp)
    · apply Subtype.ext
      rw [Fin.sum_univ_two]
      change ((g₁.scale : ZMod 3) * g₂.fstShift + g₁.fstShift,
          (g₁.scale : ZMod 3) * g₂.sndShift + g₁.sndShift) =
        (g₁.scale : ZMod 3) • (g₂.fstShift, g₂.sndShift) +
          (1 : ZMod 3) • (g₁.fstShift, g₁.sndShift)
      exact Prod.ext (by simp) (by simp)
    · exact Subtype.ext (by simp [Fin.sum_univ_two, rankTwoRep, rankTwoGma])
    · exact Subtype.ext (by simp [Fin.sum_univ_two, rankTwoRep, rankTwoGma])
  · rw [IsCoordSpan, eq_top_iff]
    rintro ⟨⟨x, y⟩, _⟩ _
    exact Submodule.subset_span ⟨⟨1, x, y⟩, rfl⟩
private noncomputable def twoDualEquiv :
    (ReducedOffDiag rankTwoGma 0 1 →ₗ[ZMod 3] ZMod 3) ≃ₗ[ZMod 3] ZMod 3 × ZMod 3 where
  toFun f := (f (reducedQuotMk rankTwoGma 0 1 ⟨(1, 0), Submodule.mem_top⟩),
    f (reducedQuotMk rankTwoGma 0 1 ⟨(0, 1), Submodule.mem_top⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (pathSubmod rankTwoGma 0 1).liftQ
    ((p.1 • LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3) +
        p.2 • LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3)).comp (rankTwoSubmod 0 1).subtype)
    (by
      rw [pathSubmod_two_eq_bot rankTwoGma (by decide)]
      exact bot_le)
  left_inv f := LinearMap.ext fun q ↦ by
    obtain ⟨⟨⟨x, y⟩, hmem⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pathSubmod rankTwoGma 0 1) q
    have hxy : (⟨(x, y), hmem⟩ : ↥(rankTwoSubmod 0 1)) =
        x • (⟨(1, 0), Submodule.mem_top⟩ : ↥(rankTwoSubmod 0 1)) +
          y • (⟨(0, 1), Submodule.mem_top⟩ : ↥(rankTwoSubmod 0 1)) :=
      Subtype.ext (Prod.ext (by simp) (by simp))
    change f (reducedQuotMk rankTwoGma 0 1 ⟨(1, 0), Submodule.mem_top⟩) * x +
        f (reducedQuotMk rankTwoGma 0 1 ⟨(0, 1), Submodule.mem_top⟩) * y =
      f (reducedQuotMk rankTwoGma 0 1 ⟨(x, y), hmem⟩)
    rw [hxy, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring : a * 1 + b * 0 = a) (by ring : a * 0 + b * 1 = b)
/-- Ground `r = 2` verification of Corollary 1.5.7 (`dim = 2` into `Ext1Galois`). -/
theorem rankTwo_finrank_and_indep_ext1 :
    rankTwoSubmod 0 1 = ⊤ ∧
      Module.finrank (ZMod 3) (ReducedOffDiag rankTwoGma 0 1 →ₗ[ZMod 3] ZMod 3) = 2 ∧
      2 ≤ Module.finrank (ZMod 3)
        (Ext1Galois (rankTwoRep.resChar 1) (rankTwoRep.resChar 0)) ∧
      ∃ v : Fin 2 → (ReducedOffDiag rankTwoGma 0 1 →ₗ[ZMod 3] ZMod 3),
        LinearIndependent (ZMod 3) (fun a ↦ gmaExtMap isAssoc_and_scalar_rankTwoGma.2.1
          isGmaRep_and_adapted_rankTwoRep.1 (by decide) (v a)) := by
  have hfin : Module.finrank (ZMod 3) (ReducedOffDiag rankTwoGma 0 1 →ₗ[ZMod 3] ZMod 3) = 2 := by
    rw [LinearEquiv.finrank_eq twoDualEquiv, Module.finrank_prod, Module.finrank_self]
  have hfinMod : Module.Finite (ZMod 3) (ReducedOffDiag rankTwoGma 0 1 →ₗ[ZMod 3] ZMod 3) :=
    Module.Finite.equiv twoDualEquiv.symm
  have hle := finrank_dual_le_finrank_ext1 isAssoc_and_scalar_rankTwoGma.2.1
    isGmaRep_and_adapted_rankTwoRep.1 (by decide)
    isGmaRep_and_adapted_rankTwoRep.2.1 isGmaRep_and_adapted_rankTwoRep.2.2.1
  let v : Fin 2 → (ReducedOffDiag rankTwoGma 0 1 →ₗ[ZMod 3] ZMod 3) := fun a ↦
    match a with | 0 => twoDualEquiv.symm (1, 0) | 1 => twoDualEquiv.symm (0, 1)
  have hv : LinearIndependent (ZMod 3) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval := congrArg twoDualEquiv hc
    rw [map_sum, map_zero, Fin.sum_univ_two] at hval
    simp only [v, map_smul, LinearEquiv.apply_symm_apply] at hval
    exact forall_fin_two (by simpa using congrArg Prod.fst hval)
      (by simpa using congrArg Prod.snd hval)
  exact ⟨rfl, hfin, le_of_eq_of_le hfin.symm hle, v, (linearIndependent_gmaExtMap
    isAssoc_and_scalar_rankTwoGma.2.1 isGmaRep_and_adapted_rankTwoRep.1 (by decide)
    isGmaRep_and_adapted_rankTwoRep.2.1 isGmaRep_and_adapted_rankTwoRep.2.2.1 hv).1⟩
/-- Non-abelian upper-triangular matrix product group over `ZMod 5` for rank-`3` GMAs. -/
@[scoped ext]
structure UpperThree where
  /-- Diagonal torus parameter `a ∈ (ZMod 5)ˣ` with diagonal characters `(a², a, 1)`. -/
  diagScale : (ZMod 5)ˣ
  /-- `(0, 1)` superdiagonal coordinate in `ZMod 5`. -/
  stepLeft : ZMod 5
  /-- `(1, 2)` superdiagonal coordinate in `ZMod 5`. -/
  stepRight : ZMod 5
  /-- `(0, 2)` path-sensitive coordinate carrying `stepLeft * stepRight`. -/
  pathVal : ZMod 5
  /-- Independent `(0, 2)` direct extension coordinate in `ZMod 5`. -/
  extVal : ZMod 5
/-- Monoid structure on `UpperThree` over `ZMod 5`. -/
scoped instance instMonoidUpper : Monoid UpperThree where
  one := ⟨1, 0, 0, 0, 0⟩
  mul g₁ g₂ := ⟨g₁.diagScale * g₂.diagScale,
    (g₁.diagScale : ZMod 5) ^ 2 * g₂.stepLeft + g₁.stepLeft * (g₂.diagScale : ZMod 5),
    (g₁.diagScale : ZMod 5) * g₂.stepRight + g₁.stepRight,
    (g₁.diagScale : ZMod 5) ^ 2 * g₂.pathVal + g₁.stepLeft * g₂.stepRight + g₁.pathVal,
    (g₁.diagScale : ZMod 5) ^ 2 * g₂.extVal + g₁.extVal⟩
  mul_assoc g₁ g₂ g₃ := by
    refine UpperThree.ext (mul_assoc g₁.diagScale g₂.diagScale g₃.diagScale) ?_ ?_ ?_ ?_
    · change ((g₁.diagScale * g₂.diagScale : (ZMod 5)ˣ) : ZMod 5) ^ 2 * g₃.stepLeft +
          ((g₁.diagScale : ZMod 5) ^ 2 * g₂.stepLeft + g₁.stepLeft * (g₂.diagScale : ZMod 5)) *
            (g₃.diagScale : ZMod 5) = (g₁.diagScale : ZMod 5) ^ 2 *
          ((g₂.diagScale : ZMod 5) ^ 2 * g₃.stepLeft + g₂.stepLeft * (g₃.diagScale : ZMod 5)) +
          g₁.stepLeft * ((g₂.diagScale * g₃.diagScale : (ZMod 5)ˣ) : ZMod 5)
      simp only [Units.val_mul]
      ring
    · change ((g₁.diagScale * g₂.diagScale : (ZMod 5)ˣ) : ZMod 5) * g₃.stepRight +
          ((g₁.diagScale : ZMod 5) * g₂.stepRight + g₁.stepRight) =
        (g₁.diagScale : ZMod 5) * ((g₂.diagScale : ZMod 5) * g₃.stepRight + g₂.stepRight) +
          g₁.stepRight
      rw [Units.val_mul]
      ring
    · change ((g₁.diagScale * g₂.diagScale : (ZMod 5)ˣ) : ZMod 5) ^ 2 * g₃.pathVal +
          ((g₁.diagScale : ZMod 5) ^ 2 * g₂.stepLeft + g₁.stepLeft * (g₂.diagScale : ZMod 5)) *
            g₃.stepRight +
          ((g₁.diagScale : ZMod 5) ^ 2 * g₂.pathVal + g₁.stepLeft * g₂.stepRight + g₁.pathVal) =
        (g₁.diagScale : ZMod 5) ^ 2 *
          ((g₂.diagScale : ZMod 5) ^ 2 * g₃.pathVal + g₂.stepLeft * g₃.stepRight + g₂.pathVal) +
          g₁.stepLeft * ((g₂.diagScale : ZMod 5) * g₃.stepRight + g₂.stepRight) + g₁.pathVal
      rw [Units.val_mul]
      ring
    · change ((g₁.diagScale * g₂.diagScale : (ZMod 5)ˣ) : ZMod 5) ^ 2 * g₃.extVal +
          ((g₁.diagScale : ZMod 5) ^ 2 * g₂.extVal + g₁.extVal) =
        (g₁.diagScale : ZMod 5) ^ 2 * ((g₂.diagScale : ZMod 5) ^ 2 * g₃.extVal + g₂.extVal) +
          g₁.extVal
      rw [Units.val_mul]
      ring
  one_mul g :=
    let z : ZMod 5 := 0
    UpperThree.ext (one_mul g.diagScale)
      (by
        change (1 : ZMod 5) ^ 2 * g.stepLeft + z * (g.diagScale : ZMod 5) = g.stepLeft
        dsimp only [z]
        ring)
      (by
        change (1 : ZMod 5) * g.stepRight + z = g.stepRight
        dsimp only [z]
        ring)
      (by
        change (1 : ZMod 5) ^ 2 * g.pathVal + z * g.stepRight + z = g.pathVal
        dsimp only [z]
        ring)
      (by
        change (1 : ZMod 5) ^ 2 * g.extVal + z = g.extVal
        dsimp only [z]
        ring)
  mul_one g := UpperThree.ext (mul_one g.diagScale)
    (by ring : (g.diagScale : ZMod 5) ^ 2 * 0 + g.stepLeft * 1 = g.stepLeft)
    (by ring : (g.diagScale : ZMod 5) * 0 + g.stepRight = g.stepRight)
    (by ring : (g.diagScale : ZMod 5) ^ 2 * 0 + g.stepLeft * 0 + g.pathVal = g.pathVal)
    (by ring : (g.diagScale : ZMod 5) ^ 2 * 0 + g.extVal = g.extVal)
/-- Closed `0`-binder torus generator `(2, 0, 0, 0, 0)` of `UpperThree`. -/
def upperTorusGen : UpperThree := ⟨Units.mk0 2 (by decide), 0, 0, 0, 0⟩
/-- Closed `0`-binder superdiagonal generator `(1, 1, 1, 0, 1)` of `UpperThree`. -/
def upperStepGen : UpperThree := ⟨1, 1, 1, 0, 1⟩
/-- Ground verification of all struct fields of `UpperThree` and nontrivial path generation. -/
theorem upperThree_fields_and_path :
    (UpperThree.diagScale upperTorusGen : ZMod 5) = 2 ∧ UpperThree.stepLeft upperStepGen = 1 ∧
      (upperStepGen * upperStepGen).pathVal = 1 ∧ UpperThree.extVal upperStepGen = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Submodule family in `ZMod 5 × ZMod 5` for `rankThreeGma` (`⊤` at `(0, 2)`, `inl` elsewhere). -/
def rankThreeSubmod (i j : Fin 3) : Submodule (ZMod 5) (ZMod 5 × ZMod 5) :=
  if i = 0 ∧ j = 2 then ⊤ else LinearMap.range (LinearMap.inl (ZMod 5) (ZMod 5) (ZMod 5))
/-- Closed `0`-binder rank-`3` GMA bimodule over `ZMod 5` with nontrivial `(0, 1, 2)` product. -/
def rankThreeGma : BimodGma (ZMod 5) (fun i j ↦ ↥(rankThreeSubmod i j)) where
  mul i h j :=
    if hih : i = h then
      LinearMap.mk₂ (ZMod 5)
        (fun x y ↦ ⟨x.1.1 • y.1, Eq.subst (motive := fun a ↦ x.1.1 • y.1 ∈ rankThreeSubmod a j)
          hih.symm ((rankThreeSubmod h j).smul_mem x.1.1 y.2)⟩)
        (fun x₁ x₂ y ↦ Subtype.ext (add_smul x₁.1.1 x₂.1.1 y.1))
        (fun c x y ↦ Subtype.ext (mul_smul c x.1.1 y.1))
        (fun x y₁ y₂ ↦ Subtype.ext (smul_add x.1.1 y₁.1 y₂.1))
        (fun c x y ↦ Subtype.ext (smul_comm x.1.1 c y.1))
    else if hhj : h = j then
      LinearMap.mk₂ (ZMod 5)
        (fun x y ↦ ⟨y.1.1 • x.1, Eq.subst (motive := fun b ↦ y.1.1 • x.1 ∈ rankThreeSubmod i b)
          hhj ((rankThreeSubmod i h).smul_mem y.1.1 x.2)⟩)
        (fun x₁ x₂ y ↦ Subtype.ext (smul_add y.1.1 x₁.1 x₂.1))
        (fun c x y ↦ Subtype.ext (smul_comm y.1.1 c x.1))
        (fun x y₁ y₂ ↦ Subtype.ext (add_smul y₁.1.1 y₂.1.1 x.1))
        (fun c x y ↦ Subtype.ext (mul_smul c y.1.1 x.1))
    else if h012 : i = 0 ∧ h = 1 ∧ j = 2 then
      LinearMap.mk₂ (ZMod 5)
        (fun x y ↦ ⟨(x.1.1 * y.1.1, 0), by
          rcases h012 with ⟨rfl, _, rfl⟩
          exact Submodule.mem_top⟩)
        (fun x₁ x₂ y ↦ Subtype.ext (Prod.ext (add_mul x₁.1.1 x₂.1.1 y.1.1) (by simp)))
        (fun c x y ↦ Subtype.ext (Prod.ext (mul_assoc c x.1.1 y.1.1) (by simp)))
        (fun x y₁ y₂ ↦ Subtype.ext (Prod.ext (mul_add x.1.1 y₁.1.1 y₂.1.1) (by simp)))
        (fun c x y ↦ Subtype.ext (Prod.ext
          (by ring : x.1.1 * (c * y.1.1) = c * (x.1.1 * y.1.1)) (by simp)))
    else 0
  diagProj i := (LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)).comp (rankThreeSubmod i i).subtype
  diagUnit i := ⟨(1, 0), by
    by_cases h : i = 0 ∧ i = 2
    · simp [rankThreeSubmod, h]
    · simp [rankThreeSubmod, h]⟩
private theorem mem_rankThreeSubmod_diag (i : Fin 3) {p : ZMod 5 × ZMod 5}
    (hp : p ∈ rankThreeSubmod i i) : p.2 = 0 := by
  have hnot : ¬ (i = 0 ∧ i = 2) := fun ⟨h0, h2⟩ ↦ absurd (h0.symm.trans h2) (by decide)
  unfold rankThreeSubmod at hp
  simp only [hnot, ↓reduceIte, LinearMap.mem_range] at hp
  rcases hp with ⟨_, rfl⟩
  rfl
/-- `rankThreeGma` satisfies `IsAssocGma` and `IsScalarGma`, with nonzero `(0, 1, 2)` map. -/
theorem isAssoc_and_scalar_rankThreeGma :
    IsAssocGma rankThreeGma ∧ IsScalarGma rankThreeGma ∧
      ((rankThreeGma.mul 0 1 2 ⟨(1, 0), ⟨1, rfl⟩⟩ ⟨(1, 0), ⟨1, rfl⟩⟩).1 = (1, 0)) := by
  have hsc : IsScalarGma rankThreeGma := by
    refine ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ Subtype.ext (by simp [rankThreeGma]), fun i j x d ↦ ?_⟩
    apply Subtype.ext
    by_cases hij : i = j
    · subst hij
      simp only [rankThreeGma, ↓reduceDIte, LinearMap.mk₂_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, Submodule.coe_subtype, SetLike.val_smul]
      exact Prod.ext (mul_comm x.1.1 d.1.1)
        (by simp [mem_rankThreeSubmod_diag i x.2, mem_rankThreeSubmod_diag i d.2])
    · simp [rankThreeGma, hij]
  refine ⟨isAssocGma_of_offDiag hsc fun i h l j hih hhl hlj x y z ↦ ?_, hsc,
    Prod.ext (mul_one 1) rfl⟩
  have hlhs : rankThreeGma.mul i l j (rankThreeGma.mul i h l x y) z = 0 := by
    by_cases h012 : i = 0 ∧ h = 1 ∧ l = 2
    · rcases h012 with ⟨rfl, rfl, rfl⟩
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      exact Subtype.ext (by simp [rankThreeGma, h02, hlj])
    · have hm_in : rankThreeGma.mul i h l x y = 0 := by simp [rankThreeGma, hih, hhl, h012]
      rw [hm_in, map_zero, LinearMap.zero_apply]
  have hrhs : rankThreeGma.mul i h j x (rankThreeGma.mul h l j y z) = 0 := by
    by_cases h012 : h = 0 ∧ l = 1 ∧ j = 2
    · rcases h012 with ⟨rfl, rfl, rfl⟩
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      exact Subtype.ext (by simp [rankThreeGma, hih, h02])
    · have hm_in : rankThreeGma.mul h l j y z = 0 := by simp [rankThreeGma, hhl, hlj, h012]
      rw [hm_in, map_zero]
  rw [hlhs, hrhs]
/-- Closed `0`-binder rank-`3` GMA representation of `UpperThree` into `rankThreeGma`. -/
def rankThreeRep : GmaRep UpperThree (ZMod 5) rankThreeGma where
  coord g i j :=
    ⟨if i = 0 ∧ j = 2 then (g.pathVal, g.extVal)
      else (if i = 0 ∧ j = 0 then (g.diagScale : ZMod 5) ^ 2
        else if i = 0 ∧ j = 1 then g.stepLeft
        else if i = 1 ∧ j = 1 then (g.diagScale : ZMod 5)
        else if i = 1 ∧ j = 2 then g.stepRight
        else if i = 2 ∧ j = 2 then 1 else 0, 0), by
      by_cases h : i = 0 ∧ j = 2
      · simp [rankThreeSubmod, h]
      · simp [rankThreeSubmod, h]⟩
  resChar i := match i with
    | 0 => ⟨⟨fun g ↦ g.diagScale ^ 2, one_pow 2⟩, fun g₁ g₂ ↦ mul_pow g₁.diagScale g₂.diagScale 2⟩
    | 1 => ⟨⟨fun g ↦ g.diagScale, rfl⟩, fun _ _ ↦ rfl⟩ | 2 => 1
/-- `rankThreeRep` satisfies `IsGmaRep`, `IsCoordSpan`, `IsAdaptedSep`, and character separation. -/
theorem isGmaRep_and_adapted_rankThreeRep :
    IsGmaRep rankThreeRep ∧ IsCoordSpan rankThreeRep 0 2 ∧ IsAdaptedSep rankThreeRep 0 2 ∧
      rankThreeRep.resChar 0 ≠ rankThreeRep.resChar 1 := by
  refine ⟨⟨forall_fin_three (Subtype.ext (Prod.ext (one_pow 2) rfl)) rfl rfl, ?_,
    fun g₁ g₂ i j ↦ ?_, fun g ↦ forall_fin_three (Units.val_pow_eq_pow_val g.diagScale 2).symm
      rfl rfl⟩, ?_, ⟨upperTorusGen, fun h ↦ absurd (congrArg Units.val h : (4 : ZMod 5) = 1)
        (by decide), Submodule.zero_mem _⟩, ?_⟩
  · intro i j
    exact forall_fin_three₂ (P := fun a b ↦ a ≠ b → rankThreeRep.coord 1 a b = 0)
      (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) i j
  · refine forall_fin_three₂ (P := fun a b ↦ rankThreeRep.coord (g₁ * g₂) a b =
        ∑ h, rankThreeGma.mul a h b (rankThreeRep.coord g₁ a h) (rankThreeRep.coord g₂ h b))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j
    · apply Subtype.ext
      rw [Fin.sum_univ_three]
      change (((g₁.diagScale * g₂.diagScale : (ZMod 5)ˣ) : ZMod 5) ^ 2, (0 : ZMod 5)) =
        (g₁.diagScale : ZMod 5) ^ 2 • ((g₂.diagScale : ZMod 5) ^ 2, (0 : ZMod 5)) + 0 + 0
      exact Prod.ext (by
        simp only [Units.val_mul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        ring) (by simp)
    · apply Subtype.ext
      rw [Fin.sum_univ_three]
      change ((g₁.diagScale : ZMod 5) ^ 2 * g₂.stepLeft + g₁.stepLeft * (g₂.diagScale : ZMod 5),
          (0 : ZMod 5)) = (g₁.diagScale : ZMod 5) ^ 2 • (g₂.stepLeft, (0 : ZMod 5)) +
          (g₂.diagScale : ZMod 5) • (g₁.stepLeft, (0 : ZMod 5)) + 0
      exact Prod.ext (by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        ring) (by simp)
    · apply Subtype.ext
      rw [Fin.sum_univ_three]
      change ((g₁.diagScale : ZMod 5) ^ 2 * g₂.pathVal + g₁.stepLeft * g₂.stepRight + g₁.pathVal,
          (g₁.diagScale : ZMod 5) ^ 2 * g₂.extVal + g₁.extVal) =
        (g₁.diagScale : ZMod 5) ^ 2 • (g₂.pathVal, g₂.extVal) +
          (g₁.stepLeft * g₂.stepRight, (0 : ZMod 5)) + (1 : ZMod 5) • (g₁.pathVal, g₁.extVal)
      exact Prod.ext (by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring) (by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring)
    · exact Subtype.ext (by simp [Fin.sum_univ_three, rankThreeRep, rankThreeGma])
    · apply Subtype.ext
      rw [Fin.sum_univ_three]
      change (((g₁.diagScale * g₂.diagScale : (ZMod 5)ˣ) : ZMod 5), (0 : ZMod 5)) =
        0 + (g₁.diagScale : ZMod 5) • ((g₂.diagScale : ZMod 5), (0 : ZMod 5)) + 0
      exact Prod.ext (by simp [Units.val_mul]) (by simp)
    · apply Subtype.ext
      rw [Fin.sum_univ_three]
      change ((g₁.diagScale : ZMod 5) * g₂.stepRight + g₁.stepRight, (0 : ZMod 5)) =
        0 + (g₁.diagScale : ZMod 5) • (g₂.stepRight, (0 : ZMod 5)) +
          (1 : ZMod 5) • (g₁.stepRight, (0 : ZMod 5))
      exact Prod.ext (by simp) (by simp)
    · exact Subtype.ext (by simp [Fin.sum_univ_three, rankThreeRep, rankThreeGma])
    · exact Subtype.ext (by simp [Fin.sum_univ_three, rankThreeRep, rankThreeGma])
    · exact Subtype.ext (by simp [Fin.sum_univ_three, rankThreeRep, rankThreeGma])
  · rw [IsCoordSpan, eq_top_iff]
    rintro ⟨⟨z, w⟩, _⟩ _
    exact Submodule.subset_span ⟨⟨1, 0, 0, z, w⟩, rfl⟩
  · exact fun h01 ↦ absurd (congrArg (fun χ : UpperThree →* (ZMod 5)ˣ ↦
        (χ upperTorusGen : ZMod 5)) h01 : (4 : ZMod 5) = 2) (by decide)
private theorem mem_pathSubmod_rankThree_iff (p : ↥(rankThreeSubmod 0 2)) :
    p ∈ pathSubmod rankThreeGma 0 2 ↔ p.1.2 = 0 := by
  refine ⟨fun hp ↦ ?_, fun hp2 ↦ ?_⟩
  · have hle : pathSubmod rankThreeGma 0 2 ≤ LinearMap.ker
        ((LinearMap.snd (ZMod 5) (ZMod 5) (ZMod 5)).comp (rankThreeSubmod 0 2).subtype) := by
      rw [pathSubmod, iSup_le_iff]
      rintro ⟨h, hhi, hhj⟩
      rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      exact forall_fin_three (P := fun a ↦ a ≠ 0 → a ≠ 2 →
          ∀ (x : ↥(rankThreeSubmod 0 a)) (y : ↥(rankThreeSubmod a 2)),
            (rankThreeGma.mul 0 a 2 x y).1.2 = 0)
        (fun h0 _ _ _ ↦ absurd rfl h0) (fun _ _ _ _ ↦ rfl) (fun _ h2 _ _ ↦ absurd rfl h2)
        h hhi hhj q.1 q.2
    exact hle hp
  · rcases p with ⟨⟨z, w⟩, hmem⟩
    change w = 0 at hp2
    subst hp2
    have hmul : rankThreeGma.mul 0 1 2 ⟨(z, 0), ⟨z, rfl⟩⟩ ⟨(1, 0), ⟨1, rfl⟩⟩ = ⟨(z, 0), hmem⟩ :=
      Subtype.ext (Prod.ext (mul_one z) rfl)
    rw [← hmul]
    exact mul_mem_pathSubmod rankThreeGma (by decide) (by decide) _ _
private noncomputable def threeRedEquiv :
    ReducedOffDiag rankThreeGma 0 2 ≃ₗ[ZMod 5] ZMod 5 where
  toFun := (pathSubmod rankThreeGma 0 2).liftQ
    ((LinearMap.snd (ZMod 5) (ZMod 5) (ZMod 5)).comp (rankThreeSubmod 0 2).subtype)
    fun p hp ↦ (mem_pathSubmod_rankThree_iff p).mp hp
  map_add' q₁ q₂ := map_add _ q₁ q₂
  map_smul' c q := map_smul _ c q
  invFun w := reducedQuotMk rankThreeGma 0 2 ⟨(0, w), Submodule.mem_top⟩
  left_inv q := by
    obtain ⟨⟨⟨z, w⟩, hmem⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pathSubmod rankThreeGma 0 2) q
    change reducedQuotMk rankThreeGma 0 2 ⟨(0, w), Submodule.mem_top⟩ =
      reducedQuotMk rankThreeGma 0 2 ⟨(z, w), hmem⟩
    rw [← sub_eq_zero, ← map_sub]
    change (pathSubmod rankThreeGma 0 2).mkQ
        ((⟨(0, w), Submodule.mem_top⟩ : ↥(rankThreeSubmod 0 2)) - ⟨(z, w), hmem⟩) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, mem_pathSubmod_rankThree_iff]
    simp
  right_inv _ := rfl
/-- Ground `r = 3` dimension-drop theorem (`1 = finrank A'_{0,2} < 2 = finrank A_{0,2}`). -/
theorem rankThree_dim_drop_and_nonsplit :
    pathSubmod rankThreeGma 0 2 ≠ ⊥ ∧
      Module.finrank (ZMod 5) ↥(rankThreeSubmod 0 2) = 2 ∧
      Module.finrank (ZMod 5) (ReducedOffDiag rankThreeGma 0 2) = 1 ∧
      ∃ f : ReducedOffDiag rankThreeGma 0 2 →ₗ[ZMod 5] ZMod 5,
        ¬ IsSplitExt (rankThreeRep.resChar 0) (rankThreeRep.resChar 2)
          (gmaRawCocycle rankThreeRep 0 2 f) := by
  have hpath_ne : pathSubmod rankThreeGma 0 2 ≠ ⊥ := fun hbot ↦ by
    have hmem : (⟨(1, 0), Submodule.mem_top⟩ : ↥(rankThreeSubmod 0 2)) ∈
        pathSubmod rankThreeGma 0 2 := (mem_pathSubmod_rankThree_iff _).mpr rfl
    rw [hbot] at hmem
    exact one_ne_zero (congrArg (fun p : ↥(rankThreeSubmod 0 2) ↦ p.1.1)
      ((Submodule.mem_bot (ZMod 5)).mp hmem))
  have htop_eq : rankThreeSubmod 0 2 = ⊤ := rfl
  have hdim_full : Module.finrank (ZMod 5) ↥(rankThreeSubmod 0 2) = 2 := by
    rw [htop_eq, LinearEquiv.finrank_eq Submodule.topEquiv, Module.finrank_prod,
      Module.finrank_self]
  have hdim_red : Module.finrank (ZMod 5) (ReducedOffDiag rankThreeGma 0 2) = 1 := by
    rw [LinearEquiv.finrank_eq threeRedEquiv, Module.finrank_self]
  let f : ReducedOffDiag rankThreeGma 0 2 →ₗ[ZMod 5] ZMod 5 := threeRedEquiv.toLinearMap
  have hf_ne : f ≠ 0 := fun hf0 ↦ one_ne_zero (by
    have h1 : f (reducedQuotMk rankThreeGma 0 2 ⟨(0, 1), Submodule.mem_top⟩) = 0 := by
      rw [hf0]
      rfl
    exact h1)
  refine ⟨hpath_ne, hdim_full, hdim_red, f, fun hsplit ↦ ?_⟩
  rw [isSplitExt_iff_mem_cobound,
    ← (extClassMk_eq_zero_iff (rankThreeRep.resChar 0) (rankThreeRep.resChar 2)
      ⟨gmaRawCocycle rankThreeRep 0 2 f, gmaRawCocycle_mem_cocycle
        isAssoc_and_scalar_rankThreeGma.2.1 isGmaRep_and_adapted_rankThreeRep.1
        (by decide) f⟩ 0).1] at hsplit
  exact hf_ne ((gmaExtMap_injective isAssoc_and_scalar_rankThreeGma.2.1
    isGmaRep_and_adapted_rankThreeRep.1 (by decide) isGmaRep_and_adapted_rankThreeRep.2.1
    isGmaRep_and_adapted_rankThreeRep.2.2.1).1 (hsplit.trans (map_zero _).symm))
/-- **Sharpness Obstruction (i) — Necessity of Quotienting by `pathSubmod`**. -/
theorem not_cocycle_unquotiented_three :
    upperStepGen.stepRight = 1 ∧
      (rankThreeGma.mul 0 1 2 ⟨(1, 0), ⟨1, rfl⟩⟩ ⟨(1, 0), ⟨1, rfl⟩⟩).1.1 ≠ 0 ∧
      (fun g : UpperThree ↦ (rankThreeRep.coord g 0 2).1.1) ∉
        galCocycleSubmod (rankThreeRep.resChar 0) (rankThreeRep.resChar 2) := by
  refine ⟨rfl, by
    rw [congrArg Prod.fst isAssoc_and_scalar_rankThreeGma.2.2]
    exact one_ne_zero, ?_⟩
  rw [mem_galCocycleSubmod_iff]
  intro hcoc
  have hval := hcoc upperStepGen upperStepGen
  have hlhs : (rankThreeRep.coord (upperStepGen * upperStepGen) 0 2).1.1 = 1 := rfl
  have hrhs : (rankThreeRep.resChar 0 upperStepGen : ZMod 5) *
        (rankThreeRep.coord upperStepGen 0 2).1.1 +
      (rankThreeRep.coord upperStepGen 0 2).1.1 *
        (rankThreeRep.resChar 2 upperStepGen : ZMod 5) = 0 := by decide
  rw [hlhs, hrhs] at hval
  exact one_ne_zero hval
/-- Closed `0`-binder unadapted GMA representation of `(ZMod 3)ˣ` into `rankTwoGma`. -/
def unadaptedRep : GmaRep (ZMod 3)ˣ (ZMod 3) rankTwoGma where
  coord a i j := match i, j with
    | 0, 0 => ⟨((a : ZMod 3), 0), ⟨(a : ZMod 3), rfl⟩⟩ | 0, 1 => 0
    | 1, 0 => ⟨(1 - (a : ZMod 3), 0), ⟨1 - (a : ZMod 3), rfl⟩⟩ | 1, 1 => ⟨(1, 0), ⟨1, rfl⟩⟩
  resChar i := match i with | 0 => MonoidHom.id (ZMod 3)ˣ | 1 => 1
/-- `unadaptedRep` satisfies `IsGmaRep` and `IsCoordSpan unadaptedRep 1 0`. -/
theorem isGmaRep_and_span_unadaptedRep :
    IsGmaRep unadaptedRep ∧ IsCoordSpan unadaptedRep 1 0 := by
  refine ⟨⟨forall_fin_two rfl rfl, ?_, fun a₁ a₂ i j ↦ ?_, fun _ ↦ forall_fin_two rfl rfl⟩, ?_⟩
  · intro i j
    exact forall_fin_two₂ (P := fun a b ↦ a ≠ b → unadaptedRep.coord 1 a b = 0)
      (fun h ↦ absurd rfl h) (fun _ ↦ rfl)
      (fun _ ↦ Subtype.ext (Prod.ext (sub_self 1) rfl)) (fun h ↦ absurd rfl h) i j
  · refine forall_fin_two₂ (P := fun b c ↦ unadaptedRep.coord (a₁ * a₂) b c =
        ∑ h, rankTwoGma.mul b h c (unadaptedRep.coord a₁ b h) (unadaptedRep.coord a₂ h c))
      ?_ ?_ ?_ ?_ i j
    · apply Subtype.ext
      rw [Fin.sum_univ_two]
      change (((a₁ * a₂ : (ZMod 3)ˣ) : ZMod 3), (0 : ZMod 3)) =
        (a₁ : ZMod 3) • ((a₂ : ZMod 3), (0 : ZMod 3)) + 0
      exact Prod.ext (by simp [Units.val_mul]) (by simp)
    · exact Subtype.ext (by simp [Fin.sum_univ_two, unadaptedRep, rankTwoGma])
    · apply Subtype.ext
      rw [Fin.sum_univ_two]
      change (1 - ((a₁ * a₂ : (ZMod 3)ˣ) : ZMod 3), (0 : ZMod 3)) =
        (a₂ : ZMod 3) • (1 - (a₁ : ZMod 3), (0 : ZMod 3)) +
          (1 : ZMod 3) • (1 - (a₂ : ZMod 3), (0 : ZMod 3))
      exact Prod.ext (by
        simp only [Units.val_mul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring) (by simp)
    · exact Subtype.ext (by simp [Fin.sum_univ_two, unadaptedRep, rankTwoGma])
  · rw [IsCoordSpan, eq_top_iff]
    intro p _
    obtain ⟨_, hx⟩ : p.1 ∈ LinearMap.range (LinearMap.inl (ZMod 3) (ZMod 3) (ZMod 3)) := p.2
    let u2 : (ZMod 3)ˣ := Units.mk0 2 (by decide)
    have hp : p = (2 * p.1.1) • unadaptedRep.coord u2 1 0 := by
      apply Subtype.ext
      change p.1 = (2 * p.1.1) • ((1 : ZMod 3) - 2, (0 : ZMod 3))
      refine Prod.ext ?_ ((congrArg Prod.snd hx).symm.trans (by simp))
      simp only [Prod.smul_fst, smul_eq_mul]
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination p.1.1 * h3
    rw [hp]
    exact Submodule.smul_mem _ (2 * p.1.1) (Submodule.subset_span ⟨u2, rfl⟩)
private noncomputable def lowerBlockDual : ReducedOffDiag rankTwoGma 1 0 →ₗ[ZMod 3] ZMod 3 :=
  (pathSubmod rankTwoGma 1 0).liftQ
    ((LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3)).comp (rankTwoSubmod 1 0).subtype)
    (by
      rw [pathSubmod_two_eq_bot rankTwoGma (by decide)]
      exact bot_le)
private theorem lowerBlockDual_ne_zero : lowerBlockDual ≠ 0 := fun hf0 ↦
  one_ne_zero (by
    have h1 : lowerBlockDual (reducedQuotMk rankTwoGma 1 0 ⟨(1, 0), ⟨1, rfl⟩⟩) = 0 := by
      rw [hf0]
      rfl
    exact h1)
/-- **Sharpness Obstruction (ii-a) — Indispensability of Adapted Idempotents**. -/
theorem not_injective_unadapted :
    unadaptedRep.resChar 1 ≠ unadaptedRep.resChar 0 ∧
      ¬ IsAdaptedSep unadaptedRep 1 0 ∧
      ¬ Function.Injective (gmaExtMap isAssoc_and_scalar_rankTwoGma.2.1
        isGmaRep_and_span_unadaptedRep.1 (i := 1) (j := 0) (by decide)) := by
  let u2 : (ZMod 3)ˣ := Units.mk0 2 (by decide)
  refine ⟨fun heq ↦ absurd (congrArg (fun χ : (ZMod 3)ˣ →* (ZMod 3)ˣ ↦ (χ u2 : ZMod 3)) heq :
      (1 : ZMod 3) = 2) (by decide), ?_, fun hinj ↦ ?_⟩
  · rintro ⟨a, hne, hmem⟩
    rw [pathSubmod_two_eq_bot rankTwoGma (by decide)] at hmem
    have h0 : 1 - (a : ZMod 3) = 0 := congrArg (fun p : ↥(rankTwoSubmod 1 0) ↦ p.1.1)
      ((Submodule.mem_bot (ZMod 3)).mp hmem)
    have ha1 : (a : ZMod 3) = 1 := by linear_combination -h0
    exact hne (Units.ext ha1).symm
  · have hmap0 : gmaExtMap isAssoc_and_scalar_rankTwoGma.2.1 isGmaRep_and_span_unadaptedRep.1
        (i := 1) (j := 0) (by decide) lowerBlockDual = 0 := by
      change extClassMk (unadaptedRep.resChar 1) (unadaptedRep.resChar 0) _ = 0
      rw [(extClassMk_eq_zero_iff (unadaptedRep.resChar 1) (unadaptedRep.resChar 0) _ 0).1]
      refine ⟨2, funext fun a ↦ ?_⟩
      change ((a : ZMod 3) - 1) * 2 = 1 - (a : ZMod 3)
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination ((a : ZMod 3) - 1) * h3
    exact lowerBlockDual_ne_zero (hinj (hmap0.trans (map_zero _).symm))
/-- **Sharpness Obstruction (ii-b) — Indispensability of Off-Diagonal Spanning**. -/
theorem not_injective_nonspan :
    IsAdaptedSep rankTwoRep 1 0 ∧ ¬ IsCoordSpan rankTwoRep 1 0 ∧
      ¬ Function.Injective (gmaExtMap isAssoc_and_scalar_rankTwoGma.2.1
        isGmaRep_and_adapted_rankTwoRep.1 (i := 1) (j := 0) (by decide)) := by
  refine ⟨⟨affTorusGen, fun heq ↦ absurd (congrArg Units.val heq : (1 : ZMod 3) = 2) (by decide),
    Submodule.zero_mem _⟩, ?_, fun hinj ↦ ?_⟩
  · intro hspan
    have hbot :
        Submodule.span (ZMod 3) (Set.range fun g : AffTwo ↦ rankTwoRep.coord g 1 0) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨_, rfl⟩
      rfl
    rw [IsCoordSpan, hbot] at hspan
    have h1 : (⟨(1, 0), ⟨1, rfl⟩⟩ : ↥(rankTwoSubmod 1 0)) ∈
        (⊥ : Submodule (ZMod 3) ↥(rankTwoSubmod 1 0)) := hspan ▸ Submodule.mem_top
    exact one_ne_zero (congrArg (fun p : ↥(rankTwoSubmod 1 0) ↦ p.1.1)
      ((Submodule.mem_bot (ZMod 3)).mp h1))
  · have hmap0 : gmaExtMap isAssoc_and_scalar_rankTwoGma.2.1 isGmaRep_and_adapted_rankTwoRep.1
        (i := 1) (j := 0) (by decide) lowerBlockDual = 0 := by
      change extClassMk (rankTwoRep.resChar 1) (rankTwoRep.resChar 0) _ = 0
      rw [(extClassMk_eq_zero_iff (rankTwoRep.resChar 1) (rankTwoRep.resChar 0) _ 0).1]
      refine ⟨0, funext fun g ↦ ?_⟩
      change ((rankTwoRep.resChar 0 g : ZMod 3) - (rankTwoRep.resChar 1 g : ZMod 3)) * 0 =
        lowerBlockDual (reducedQuotMk rankTwoGma 1 0 0)
      rw [mul_zero, map_zero, map_zero]
    exact lowerBlockDual_ne_zero (hinj (hmap0.trans (map_zero _).symm))
/-- **Sharpness Obstruction (ii-c) — Indispensability of Residual Distinctness**. -/
theorem not_idempLift_of_resChar_eq {G : Type uG} [Monoid G] {R : Type u} [CommRing R]
    {k : Type w} [Field k] [Algebra R k] {r : ℕ} {A : Fin r → Fin r → Type v}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)] {B : BimodGma R A}
    (P : GmaRep G k B) {i j : Fin r} (heq : P.resChar i = P.resChar j) :
    ¬ IsAdaptedSep P i j ∧
      ¬ ∃ z : MonoidAlgebra R G,
        (∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (P.resChar i g : k) = 1) ∧
          (∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (P.resChar j g : k) = 0) := by
  refine ⟨fun ⟨_, hne, _⟩ ↦ hne (by rw [heq]), fun ⟨z, hzi, hzj⟩ ↦ ?_⟩
  rw [heq, hzj] at hzi
  exact zero_ne_one hzi
/-- Concrete coprime-order `Ext^1` vanishing for `(ZMod 3)ˣ` over `ZMod 3`. -/
theorem subsingleton_ext1_units_three :
    affShiftGen.scale = 1 ∧
      Subsingleton (Ext1Galois (1 : (ZMod 3)ˣ →* (ZMod 3)ˣ) (MonoidHom.id (ZMod 3)ˣ)) := by
  refine ⟨rfl, Subsingleton.intro fun q₁ q₂ ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨c₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  change extClassMk (MonoidHom.id (ZMod 3)ˣ) 1 c₁ = extClassMk (MonoidHom.id (ZMod 3)ˣ) 1 c₂
  rw [← sub_eq_zero, ← map_sub, (extClassMk_eq_zero_iff (MonoidHom.id (ZMod 3)ˣ) 1 (c₁ - c₂) 0).1]
  let d := c₁ - c₂
  have hd1 : d.1 1 = 0 := cocycle_apply_one d.2
  let u2 : (ZMod 3)ˣ := Units.mk0 2 (by decide)
  have hall : ∀ a : (ZMod 3)ˣ, a = 1 ∨ a = u2 := by decide
  refine ⟨2 * d.1 u2, funext fun a ↦ ?_⟩
  rcases hall a with rfl | rfl
  · change ((1 : ZMod 3) - 1) * (2 * d.1 u2) = d.1 1
    rw [hd1]
    ring
  · change ((1 : ZMod 3) - 2) * (2 * d.1 u2) = d.1 u2
    have hcoeff : ((1 : ZMod 3) - 2) * 2 = 1 := by decide
    linear_combination d.1 u2 * hcoeff

end GroundProducersAndSharpness

end NumberTheory.GaloisDeformation.ReducibleHomExt1
