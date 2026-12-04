module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Local Tate Pairings, the Greenberg–Wiles Formula, and Taylor–Wiles Dual Selmer Killing

This module develops the finite-dimensional linear-algebraic core of Poitou–Tate global-local
duality, the Greenberg–Wiles Euler-characteristic reciprocity and local-modification formulas, and
the Taylor–Wiles auxiliary-prime relaxation calculus over an arbitrary field `k`.

Starting from nondegenerate local Tate pairings `LocalTatePairing k H1 H1Dual` assumed only to be
left- and right-separating, we prove `finrank H1 = finrank H1Dual`, `H1Dual ≃ₗ[k] Module.Dual k H1`,
involutivity and antitonicity of `orthogonalCond`, and `finrank L + finrank (P.orthogonalCond L) =
finrank H1`. Over a finite set of places `Places`, we assemble `globalSumPairing` and the middle
three-term self-annihilating complex `PoitouTateLocalizationComplex`, proving unconditionally from
rank-nullity and Grassmann's modular formula both the master Greenberg–Wiles reciprocity identity
and the local-modification difference formula. Specializing to Taylor–Wiles Cartan-line sets `Q`
relaxed to `⊤`, we establish the `+1` per-prime Euler-characteristic shift, the strictified dual
Selmer characterization, the single-prime dual-Selmer rank-drop lemma, the balanced `g = r`
coincidence, `ZMod 3` and `ZMod 5` witnesses at `r = 1, 2`, and a sharpness counterexample.

## Canonical references

* A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) 141,
  443–551 (Proposition 1.6 and Lemma 1.10).
* R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*, Ann. of
  Math. (2) 141, 553–572 (§1).
* F. Diamond (1997), *The Taylor–Wiles method for modules*, Invent. Math. 128, 379–391.
* L. Washington (1997), *Galois Cohomology*, in *Modular Forms and Fermat's Last Theorem*,
  Springer, New York, 101–120.

## Main declarations

* `LocalTatePairing`, `LocalTatePairing.finrank_eq`, `LocalTatePairing.toDualEquiv`,
  `LocalTatePairing.orthogonalCond`, `LocalTatePairing.finrank_add_finrank_orthogonalCond`,
  `LocalTatePairing.symm_orthogonalCond_orthogonalCond`,
  `LocalTatePairing.orthogonalCond_le_orthogonalCond_iff`,
  `LocalTatePairing.quotientEquivDualOrthogonalCond`.
* `globalSumPairing`, `orthogonalOfGlobalSubspace`, `orthogonalOfGlobalSubspace_pi`,
  `PoitouTateLocalizationComplex`, `selmerSubspace`, `dualSelmerSubspace`, `selmerEulerChar`,
  `greenberg_wiles_reciprocity_formula`, `greenberg_wiles_difference_formula`.
* `relaxAtFinset`, `IsCartanLocalCond`, `eulerChar_relaxAtFinset_sub_eq_card`,
  `dualSelmerSubspace_relaxAtFinset_eq`, `finrank_dualSelmerSubspace_relaxAtFinset_insert`,
  `balanced_minimal_coincidence`, `finrank_selmerSubspace_eq_card_iff_dualSelmer_eq_bot`.
* `hyperbolicLocalPairing`, `lagrangianPoitouTateComplex`, `zmod3LocalTatePairing`,
  `zmod5LocalTatePairing`, `witness_balanced_rank_one_zmod3`, `witness_balanced_rank_two_zmod5`,
  `redundant_prime_fails_dual_killing_and_inflates_selmer`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.GreenbergWilesDuality

/-! ### 1. Local Tate Pairings and Orthogonal Dual Selmer Conditions -/

/-- A nondegenerate `k`-bilinear local Tate pairing between finite-dimensional `k`-vector spaces
`H1` and `H1Dual`, assuming only left and right separation (`\label{def:gwd-local-tate-pairing}`).
Dimension equality and the dual-space isomorphism are proved from separation. -/
structure LocalTatePairing (k : Type*) [Field k] (H1 H1Dual : Type*)
    [AddCommGroup H1] [Module k H1] [FiniteDimensional k H1]
    [AddCommGroup H1Dual] [Module k H1Dual] [FiniteDimensional k H1Dual] where
  /-- Underlying `k`-bilinear cup-invariant pairing `H1 →ₗ[k] H1Dual →ₗ[k] k`. -/
  pair : H1 →ₗ[k] H1Dual →ₗ[k] k
  /-- Left separation: only `0 ∈ H1` annihilates every element of `H1Dual`. -/
  separatingLeft : pair.SeparatingLeft
  /-- Right separation: only `0 ∈ H1Dual` annihilates every element of `H1`. -/
  separatingRight : pair.SeparatingRight

namespace LocalTatePairing

variable {k : Type*} [Field k] {H1 H1Dual : Type*}
  [AddCommGroup H1] [Module k H1] [FiniteDimensional k H1]
  [AddCommGroup H1Dual] [Module k H1Dual] [FiniteDimensional k H1Dual]

/-- Flipped local Tate pairing on `H1Dual` and `H1` (`\label{def:gwd-local-tate-pairing}`). -/
def symm (P : LocalTatePairing k H1 H1Dual) : LocalTatePairing k H1Dual H1 where
  pair := P.pair.flip
  separatingLeft := P.separatingRight
  separatingRight := P.separatingLeft

@[scoped simp] theorem symm_pair_apply (P : LocalTatePairing k H1 H1Dual) (ψ : H1Dual) (x : H1) :
    P.symm.pair ψ x = P.pair x ψ := rfl

@[scoped simp] theorem symm_symm (P : LocalTatePairing k H1 H1Dual) : P.symm.symm = P := rfl

/-- Left separation implies injectivity of `P.pair : H1 →ₗ[k] Module.Dual k H1Dual`
(`\label{prop:gwd-local-finrank-dual-equiv}`). -/
theorem injective_pair (P : LocalTatePairing k H1 H1Dual) : Function.Injective P.pair := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  exact P.separatingLeft x fun ψ ↦ by simpa using LinearMap.congr_fun hx ψ

/-- Right separation implies injectivity of `P.pair.flip : H1Dual →ₗ[k] Module.Dual k H1`
(`\label{prop:gwd-local-finrank-dual-equiv}`). -/
theorem injective_flip (P : LocalTatePairing k H1 H1Dual) : Function.Injective P.pair.flip :=
  P.symm.injective_pair

/-- Left and right separation force `Module.finrank k H1 = Module.finrank k H1Dual`
(`\label{prop:gwd-local-finrank-dual-equiv}`). -/
theorem finrank_eq (P : LocalTatePairing k H1 H1Dual) :
    Module.finrank k H1 = Module.finrank k H1Dual := by
  have h1 := LinearMap.finrank_le_finrank_of_injective P.injective_pair
  have h2 := LinearMap.finrank_le_finrank_of_injective P.injective_flip
  rw [Subspace.dual_finrank_eq] at h1 h2
  exact le_antisymm h1 h2

/-- Canonical `k`-linear equivalence `H1Dual ≃ₗ[k] Module.Dual k H1` from right currying
(`\label{prop:gwd-local-finrank-dual-equiv}`). -/
noncomputable def toDualEquiv (P : LocalTatePairing k H1 H1Dual) :
    H1Dual ≃ₗ[k] Module.Dual k H1 :=
  P.pair.flip.linearEquivOfInjective P.injective_flip
    (by rw [Subspace.dual_finrank_eq, P.finrank_eq])

@[scoped simp] theorem toDualEquiv_apply (P : LocalTatePairing k H1 H1Dual) (ψ : H1Dual) (x : H1) :
    P.toDualEquiv ψ x = P.pair x ψ := rfl

/-- Canonical `k`-linear equivalence `H1 ≃ₗ[k] Module.Dual k H1Dual` from left currying
(`\label{prop:gwd-local-finrank-dual-equiv}`). -/
noncomputable def toPrimalDualEquiv (P : LocalTatePairing k H1 H1Dual) :
    H1 ≃ₗ[k] Module.Dual k H1Dual :=
  P.symm.toDualEquiv

@[scoped simp]
theorem toPrimalDualEquiv_apply (P : LocalTatePairing k H1 H1Dual) (x : H1) (ψ : H1Dual) :
    P.toPrimalDualEquiv x ψ = P.pair x ψ := rfl

/-- Tate orthogonal local condition `L⊥ ≤ H1Dual` attached to `L : Submodule k H1`
(`\label{def:gwd-local-tate-pairing}`). -/
def orthogonalCond (P : LocalTatePairing k H1 H1Dual) (L : Submodule k H1) :
    Submodule k H1Dual :=
  L.orthogonalBilin P.pair

@[scoped simp] theorem mem_orthogonalCond (P : LocalTatePairing k H1 H1Dual) (L : Submodule k H1)
    (ψ : H1Dual) : ψ ∈ P.orthogonalCond L ↔ ∀ x ∈ L, P.pair x ψ = 0 := Iff.rfl

section OrthogonalAndQuotient

variable (P : LocalTatePairing k H1 H1Dual)

/-- Canonical `k`-linear equivalence `P.orthogonalCond L ≃ₗ[k] L.dualAnnihilator`
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
noncomputable def orthogonalCondEquivAnnihilator (L : Submodule k H1) :
    P.orthogonalCond L ≃ₗ[k] L.dualAnnihilator where
  toFun ψ :=
    ⟨P.toDualEquiv ψ.1,
      (Submodule.mem_dualAnnihilator (P.toDualEquiv ψ.1)).mpr fun x hx ↦ ψ.2 x hx⟩
  invFun φ :=
    ⟨P.toDualEquiv.symm φ.1, fun x hx ↦ by
      rw [← P.toDualEquiv_apply, LinearEquiv.apply_symm_apply]
      exact (Submodule.mem_dualAnnihilator φ.1).mp φ.2 x hx⟩
  map_add' _ _ := by
    ext x
    simp
  map_smul' _ _ := by
    ext x
    simp
  left_inv ψ := by
    ext
    exact P.toDualEquiv.symm_apply_apply ψ.1
  right_inv φ := by
    ext x
    exact LinearMap.congr_fun (P.toDualEquiv.apply_symm_apply φ.1) x

/-- Complementary dimension identity: `finrank L + finrank (P.orthogonalCond L) = finrank H1`
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
theorem finrank_add_finrank_orthogonalCond (L : Submodule k H1) :
    Module.finrank k L + Module.finrank k (P.orthogonalCond L) = Module.finrank k H1 := by
  rw [(P.orthogonalCondEquivAnnihilator L).finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq L

/-- Complementary dimension identity against `Module.finrank k H1Dual`
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
theorem finrank_add_finrank_orthogonalCond_eq_dual (L : Submodule k H1) :
    Module.finrank k L + Module.finrank k (P.orthogonalCond L) = Module.finrank k H1Dual := by
  rw [P.finrank_add_finrank_orthogonalCond L, P.finrank_eq]

/-- The Tate orthogonal of `⊥` is `⊤` (`\label{thm:gwd-orthogonal-cond-duality}`). -/
@[scoped simp] theorem orthogonalCond_bot : P.orthogonalCond ⊥ = ⊤ := Submodule.orthogonalBilin_bot

/-- The Tate orthogonal of `⊤` is `⊥` (`\label{thm:gwd-orthogonal-cond-duality}`). -/
@[scoped simp] theorem orthogonalCond_top : P.orthogonalCond ⊤ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  rw [mem_orthogonalCond] at hψ
  exact P.separatingRight ψ fun x ↦ hψ x Submodule.mem_top

theorem le_symm_orthogonalCond_orthogonalCond (L : Submodule k H1) :
    L ≤ P.symm.orthogonalCond (P.orthogonalCond L) := by
  intro x hx
  rw [mem_orthogonalCond]
  intro ψ hψ
  exact (P.mem_orthogonalCond L ψ).mp hψ x hx

/-- Double-orthogonal involutivity: `P.symm.orthogonalCond (P.orthogonalCond L) = L`
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
@[scoped simp] theorem symm_orthogonalCond_orthogonalCond (L : Submodule k H1) :
    P.symm.orthogonalCond (P.orthogonalCond L) = L := by
  refine (Submodule.eq_of_le_of_finrank_eq (P.le_symm_orthogonalCond_orthogonalCond L) ?_).symm
  have h1 := P.finrank_add_finrank_orthogonalCond_eq_dual L
  have h2 := P.symm.finrank_add_finrank_orthogonalCond (P.orthogonalCond L)
  omega

/-- Taking the Tate orthogonal complement is injective on subspaces of `H1`
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
theorem orthogonalCond_injective : Function.Injective P.orthogonalCond := fun _ _ h ↦ by
  simpa using congrArg P.symm.orthogonalCond h

/-- Antitone order-reversing equivalence: `P.orthogonalCond L₂ ≤ P.orthogonalCond L₁ ↔ L₁ ≤ L₂`
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
@[scoped simp] theorem orthogonalCond_le_orthogonalCond_iff {L₁ L₂ : Submodule k H1} :
    P.orthogonalCond L₂ ≤ P.orthogonalCond L₁ ↔ L₁ ≤ L₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.orthogonalBilin_le h⟩
  have h' : P.symm.orthogonalCond (P.orthogonalCond L₁) ≤
      P.symm.orthogonalCond (P.orthogonalCond L₂) := Submodule.orthogonalBilin_le h
  simpa using h'

/-- Tate orthogonal of a sum is the intersection of orthogonals
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
theorem orthogonalCond_sup (L₁ L₂ : Submodule k H1) :
    P.orthogonalCond (L₁ ⊔ L₂) = P.orthogonalCond L₁ ⊓ P.orthogonalCond L₂ :=
  Submodule.orthogonalBilin_sup L₁ L₂

/-- Tate orthogonal of an intersection is the sum of orthogonals
(`\label{thm:gwd-orthogonal-cond-duality}`). -/
theorem orthogonalCond_inf (L₁ L₂ : Submodule k H1) :
    P.orthogonalCond (L₁ ⊓ L₂) = P.orthogonalCond L₁ ⊔ P.orthogonalCond L₂ := by
  apply P.symm.orthogonalCond_injective
  rw [P.symm_orthogonalCond_orthogonalCond, P.symm.orthogonalCond_sup,
    P.symm_orthogonalCond_orthogonalCond, P.symm_orthogonalCond_orthogonalCond]

/-- Induced `k`-linear map `(H1 ⧸ L) →ₗ[k] Module.Dual k (P.orthogonalCond L)`
(`\label{prop:gwd-local-quotient-duality}`). -/
def quotientToDualOrthogonal (L : Submodule k H1) :
    (H1 ⧸ L) →ₗ[k] Module.Dual k (P.orthogonalCond L) :=
  L.liftQ
    { toFun := fun x ↦
        { toFun := fun ψ ↦ P.pair x ψ.1
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
    fun x hx ↦ LinearMap.ext fun ψ ↦ ψ.2 x hx

@[scoped simp] theorem quotientToDualOrthogonal_mk_apply (L : Submodule k H1) (x : H1)
    (ψ : P.orthogonalCond L) :
    P.quotientToDualOrthogonal L (Submodule.Quotient.mk x) ψ = P.pair x ψ.1 := rfl

/-- Injectivity of `quotientToDualOrthogonal` (`\label{prop:gwd-local-quotient-duality}`). -/
theorem injective_quotientToDualOrthogonal (L : Submodule k H1) :
    Function.Injective (P.quotientToDualOrthogonal L) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
  rw [LinearMap.mem_ker] at hq
  rw [Submodule.Quotient.mk_eq_zero, ← P.symm_orthogonalCond_orthogonalCond L, mem_orthogonalCond]
  intro ψ hψ
  simpa using LinearMap.congr_fun hq ⟨ψ, hψ⟩

/-- Dimension of `H1 ⧸ L` equals `finrank (P.orthogonalCond L)`
(`\label{prop:gwd-local-quotient-duality}`). -/
theorem finrank_quotient_eq_finrank_orthogonalCond (L : Submodule k H1) :
    Module.finrank k (H1 ⧸ L) = Module.finrank k (P.orthogonalCond L) := by
  have hq := Submodule.finrank_quotient_add_finrank L
  have ho := P.finrank_add_finrank_orthogonalCond L
  omega

/-- Canonical `k`-linear equivalence `(H1 ⧸ L) ≃ₗ[k] Module.Dual k (P.orthogonalCond L)`
(`\label{prop:gwd-local-quotient-duality}`). -/
noncomputable def quotientEquivDualOrthogonalCond (L : Submodule k H1) :
    (H1 ⧸ L) ≃ₗ[k] Module.Dual k (P.orthogonalCond L) :=
  (P.quotientToDualOrthogonal L).linearEquivOfInjective
    (P.injective_quotientToDualOrthogonal L)
    (by rw [Subspace.dual_finrank_eq, P.finrank_quotient_eq_finrank_orthogonalCond L])

end OrthogonalAndQuotient

end LocalTatePairing
open scoped LocalTatePairing

/-! ### 2. Global Poitou–Tate Localization Complex and Greenberg–Wiles Reciprocity -/

section GlobalSumPairing

variable {k : Type*} [Field k] {Places : Type*} [Fintype Places]

section Bilin

variable {H1Loc H1DualLoc : Places → Type*}
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]

/-- Global `k`-bilinear sum pairing `∑ v, P v (x v) (ψ v)` across `v : Places`
(`\label{def:gwd-global-sum-pairing}`). -/
def globalSumBilin (P : ∀ v : Places, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k) :
    (∀ v : Places, H1Loc v) →ₗ[k] (∀ v : Places, H1DualLoc v) →ₗ[k] k where
  toFun x :=
    { toFun := fun ψ ↦ ∑ v : Places, P v (x v) (ψ v)
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, smul_eq_mul, Finset.mul_sum] }
  map_add' _ _ := by
    apply LinearMap.ext
    intro _
    simp [map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    apply LinearMap.ext
    intro _
    simp [map_smul, smul_eq_mul, Finset.mul_sum]

@[scoped simp] theorem globalSumBilin_apply (P : ∀ v : Places, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k)
    (x : ∀ v : Places, H1Loc v) (ψ : ∀ v : Places, H1DualLoc v) :
    globalSumBilin P x ψ = ∑ v : Places, P v (x v) (ψ v) := rfl

theorem globalSumBilin_single_right [DecidableEq Places]
    (P : ∀ v : Places, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k)
    (x : ∀ v : Places, H1Loc v) (v₀ : Places) (ψ₀ : H1DualLoc v₀) :
    globalSumBilin P x (Pi.single v₀ ψ₀) = P v₀ (x v₀) ψ₀ := by
  rw [globalSumBilin_apply, Finset.sum_eq_single v₀]
  · simp
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv, map_zero]
  · exact fun hv₀ ↦ False.elim (hv₀ (Finset.mem_univ v₀))

theorem globalSumBilin_single_left [DecidableEq Places]
    (P : ∀ v : Places, H1Loc v →ₗ[k] H1DualLoc v →ₗ[k] k)
    (v₀ : Places) (x₀ : H1Loc v₀) (ψ : ∀ v : Places, H1DualLoc v) :
    globalSumBilin P (Pi.single v₀ x₀) ψ = P v₀ x₀ (ψ v₀) := by
  rw [globalSumBilin_apply, Finset.sum_eq_single v₀]
  · simp
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv, map_zero, LinearMap.zero_apply]
  · exact fun hv₀ ↦ False.elim (hv₀ (Finset.mem_univ v₀))

/-- Canonical `k`-linear equivalence `Submodule.pi Set.univ L ≃ₗ[k] ∀ v : Places, L v`
(`\label{lem:gwd-global-pi-orthogonal}`). -/
def piUnivEquiv (L : ∀ v : Places, Submodule k (H1Loc v)) :
    Submodule.pi Set.univ L ≃ₗ[k] ∀ v : Places, L v where
  toFun x v := ⟨x.1 v, x.2 v (Set.mem_univ v)⟩
  invFun y := ⟨fun v ↦ (y v).1, fun v _ ↦ (y v).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Bilin

section FiniteDimLocal

variable {H1Loc H1DualLoc : Places → Type*}
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
  [∀ v, FiniteDimensional k (H1DualLoc v)]

/-- Dimension of `Submodule.pi Set.univ L` equals `∑ v, finrank (L v)`
(`\label{lem:gwd-global-pi-orthogonal}`). -/
theorem finrank_pi_univ (L : ∀ v : Places, Submodule k (H1Loc v)) :
    Module.finrank k (Submodule.pi Set.univ L) = ∑ v : Places, Module.finrank k (L v) := by
  rw [(piUnivEquiv L).finrank_eq, Module.finrank_pi_fintype k]

/-- Finite product of local Tate pairings assembled into a `LocalTatePairing`
(`\label{def:gwd-global-sum-pairing}`). -/
def globalSumPairing (P : ∀ v : Places, LocalTatePairing k (H1Loc v) (H1DualLoc v)) :
    LocalTatePairing k (∀ v : Places, H1Loc v) (∀ v : Places, H1DualLoc v) where
  pair := globalSumBilin fun v ↦ (P v).pair
  separatingLeft x hx := by
    classical
    ext v₀
    refine (P v₀).separatingLeft (x v₀) fun ψ₀ ↦ ?_
    rw [← globalSumBilin_single_right (fun v ↦ (P v).pair) x v₀ ψ₀]
    exact hx (Pi.single v₀ ψ₀)
  separatingRight ψ hψ := by
    classical
    ext v₀
    refine (P v₀).separatingRight (ψ v₀) fun x₀ ↦ ?_
    rw [← globalSumBilin_single_left (fun v ↦ (P v).pair) v₀ x₀ ψ]
    exact hψ (Pi.single v₀ x₀)

/-- Orthogonal complement of `W : Submodule k (∀ v, H1Loc v)` under `globalSumPairing P`
(`\label{def:gwd-global-sum-pairing}`). -/
def orthogonalOfGlobalSubspace (P : ∀ v : Places, LocalTatePairing k (H1Loc v) (H1DualLoc v))
    (W : Submodule k (∀ v : Places, H1Loc v)) : Submodule k (∀ v : Places, H1DualLoc v) :=
  (globalSumPairing P).orthogonalCond W

@[scoped simp] theorem mem_orthogonalOfGlobalSubspace
    (P : ∀ v : Places, LocalTatePairing k (H1Loc v) (H1DualLoc v))
    (W : Submodule k (∀ v : Places, H1Loc v)) (ψ : ∀ v : Places, H1DualLoc v) :
    ψ ∈ orthogonalOfGlobalSubspace P W ↔
      ∀ x ∈ W, ∑ v : Places, (P v).pair (x v) (ψ v) = 0 := Iff.rfl

/-- Orthogonal of `Submodule.pi Set.univ L` is `Submodule.pi Set.univ fun v ↦ (L v)⊥`
(`\label{lem:gwd-global-pi-orthogonal}`). -/
theorem orthogonalOfGlobalSubspace_pi
    (P : ∀ v : Places, LocalTatePairing k (H1Loc v) (H1DualLoc v))
    (L : ∀ v : Places, Submodule k (H1Loc v)) :
    orthogonalOfGlobalSubspace P (Submodule.pi Set.univ L) =
      Submodule.pi Set.univ fun v ↦ (P v).orthogonalCond (L v) := by
  classical
  ext ψ
  rw [mem_orthogonalOfGlobalSubspace, Submodule.mem_pi]
  refine ⟨fun h v _ x₀ hx₀ ↦ ?_, fun h x hx ↦ ?_⟩
  · have hsingle : Pi.single v x₀ ∈ Submodule.pi Set.univ L := by
      rw [Submodule.mem_pi]
      intro w _
      by_cases hw : w = v
      · subst hw
        simpa using hx₀
      · rw [Pi.single_eq_of_ne hw]
        exact (L w).zero_mem
    have hsum := h (Pi.single v x₀) hsingle
    have heq := globalSumBilin_single_left (fun w ↦ (P w).pair) v x₀ ψ
    rw [globalSumBilin_apply] at heq
    rwa [heq] at hsum
  · exact Finset.sum_eq_zero fun v _ ↦ h v (Set.mem_univ v) (x v) (hx v (Set.mem_univ v))

end FiniteDimLocal

end GlobalSumPairing

section PoitouTateAndSelmer

/-- Global Poitou–Tate three-term localization complex over `Places`, packaging local Tate pairings
`P v`, global localization maps `loc` and `locDual`, and middle self-annihilating reciprocity
`range locDual = orthogonalOfGlobalSubspace P (range loc)` (`\label{def:gwd-poitou-tate-complex}`).
-/
structure PoitouTateLocalizationComplex (k : Type*) [Field k] (Places : Type*) [Fintype Places]
    (H1Glob H1DualGlob : Type*)
    [AddCommGroup H1Glob] [Module k H1Glob] [FiniteDimensional k H1Glob]
    [AddCommGroup H1DualGlob] [Module k H1DualGlob] [FiniteDimensional k H1DualGlob]
    (H1Loc H1DualLoc : Places → Type*)
    [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
    [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
    [∀ v, FiniteDimensional k (H1DualLoc v)] where
  /-- Family of nondegenerate local Tate pairings at every place `v : Places`. -/
  P : ∀ v : Places, LocalTatePairing k (H1Loc v) (H1DualLoc v)
  /-- Primal global-to-local restriction map `H1Glob →ₗ[k] ∀ v, H1Loc v`. -/
  loc : H1Glob →ₗ[k] ∀ v : Places, H1Loc v
  /-- Dual global-to-local restriction map `H1DualGlob →ₗ[k] ∀ v, H1DualLoc v`. -/
  locDual : H1DualGlob →ₗ[k] ∀ v : Places, H1DualLoc v
  /-- Middle three-term Poitou–Tate self-annihilating exactness under `∑ v, P v`. -/
  range_locDual_eq_orthogonal :
    LinearMap.range locDual = orthogonalOfGlobalSubspace P (LinearMap.range loc)

variable {k : Type*} [Field k] {Places : Type*} [Fintype Places]
  {H1Glob H1DualGlob : Type*}
  [AddCommGroup H1Glob] [Module k H1Glob] [FiniteDimensional k H1Glob]
  [AddCommGroup H1DualGlob] [Module k H1DualGlob] [FiniteDimensional k H1DualGlob]
  {H1Loc H1DualLoc : Places → Type*}
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
  [∀ v, FiniteDimensional k (H1DualLoc v)]

private theorem finrank_comap_eq_finrank_ker_add_finrank_range_inf
    {M N : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    (g : M →ₗ[k] N) (W : Submodule k N) :
    Module.finrank k (W.comap g) =
      Module.finrank k (LinearMap.ker g) + Module.finrank k ↥(LinearMap.range g ⊓ W) := by
  let f : W.comap g →ₗ[k] N := g.domRestrict (W.comap g)
  have hrf : LinearMap.range f = LinearMap.range g ⊓ W := by
    ext y
    simp only [f, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Submodule.mem_comap, Submodule.mem_inf]
    exact ⟨fun ⟨x, hxW, hxy⟩ ↦ ⟨⟨x, hxy⟩, hxy ▸ hxW⟩,
      fun ⟨⟨x, hxy⟩, hyW⟩ ↦ ⟨x, hxy.symm ▸ hyW, hxy⟩⟩
  let kerEquiv : LinearMap.ker f ≃ₗ[k] LinearMap.ker g :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun w ↦
        ⟨⟨w.1, by
          rw [Submodule.mem_comap, LinearMap.mem_ker.mp w.2]
          exact W.zero_mem⟩, w.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrf, kerEquiv.finrank_eq, add_comm] at hrn
  exact hrn.symm

section WithComplex

variable (sys : PoitouTateLocalizationComplex k Places H1Glob H1DualGlob H1Loc H1DualLoc)

/-- Global class-field reciprocity: `∑ v, (sys.P v).pair (sys.loc x v) (sys.locDual ψ v) = 0`
(`\label{def:gwd-poitou-tate-complex}`). -/
theorem PoitouTateLocalizationComplex.globalReciprocity (x : H1Glob) (ψ : H1DualGlob) :
    ∑ v : Places, (sys.P v).pair (sys.loc x v) (sys.locDual ψ v) = 0 := by
  have hmem : sys.locDual ψ ∈ LinearMap.range sys.locDual := LinearMap.mem_range_self sys.locDual ψ
  rw [sys.range_locDual_eq_orthogonal, mem_orthogonalOfGlobalSubspace] at hmem
  exact hmem (sys.loc x) (LinearMap.mem_range_self sys.loc x)

/-- Symmetric dual `PoitouTateLocalizationComplex` swapping primal and dual spaces
(`\label{def:gwd-poitou-tate-complex}`). -/
def PoitouTateLocalizationComplex.symm :
    PoitouTateLocalizationComplex k Places H1DualGlob H1Glob H1DualLoc H1Loc where
  P v := (sys.P v).symm
  loc := sys.locDual
  locDual := sys.loc
  range_locDual_eq_orthogonal := by
    have hsymm : globalSumPairing (fun v ↦ (sys.P v).symm) = (globalSumPairing sys.P).symm := rfl
    change LinearMap.range sys.loc =
      (globalSumPairing fun v ↦ (sys.P v).symm).orthogonalCond (LinearMap.range sys.locDual)
    rw [hsymm, sys.range_locDual_eq_orthogonal, orthogonalOfGlobalSubspace,
      LocalTatePairing.symm_orthogonalCond_orthogonalCond]

/-- Primal Selmer subspace `H¹_L ⊆ H1Glob` cut out by `L v ≤ H1Loc v` at all `v : Places`
(`\label{def:gwd-poitou-tate-complex}`). -/
def selmerSubspace (L : ∀ v : Places, Submodule k (H1Loc v)) : Submodule k H1Glob :=
  (Submodule.pi Set.univ L).comap sys.loc

@[scoped simp] theorem mem_selmerSubspace (L : ∀ v : Places, Submodule k (H1Loc v)) (x : H1Glob) :
    x ∈ selmerSubspace sys L ↔ ∀ v : Places, sys.loc x v ∈ L v := by
  simp [selmerSubspace, Submodule.mem_pi]

/-- Dual Selmer subspace `H¹_{L⊥} ⊆ H1DualGlob` cut out by `(sys.P v).orthogonalCond (L v)`
(`\label{def:gwd-poitou-tate-complex}`). -/
def dualSelmerSubspace (L : ∀ v : Places, Submodule k (H1Loc v)) : Submodule k H1DualGlob :=
  (Submodule.pi Set.univ fun v ↦ (sys.P v).orthogonalCond (L v)).comap sys.locDual

@[scoped simp]
theorem mem_dualSelmerSubspace (L : ∀ v : Places, Submodule k (H1Loc v)) (ψ : H1DualGlob) :
    ψ ∈ dualSelmerSubspace sys L ↔
      ∀ v : Places, sys.locDual ψ v ∈ (sys.P v).orthogonalCond (L v) := by
  simp [dualSelmerSubspace, Submodule.mem_pi]

theorem selmerSubspace_mono {L₁ L₂ : ∀ v : Places, Submodule k (H1Loc v)}
    (h : ∀ v, L₁ v ≤ L₂ v) : selmerSubspace sys L₁ ≤ selmerSubspace sys L₂ :=
  fun _ hx ↦ by
    rw [mem_selmerSubspace] at hx ⊢
    exact fun v ↦ h v (hx v)

theorem dualSelmerSubspace_anti {L₁ L₂ : ∀ v : Places, Submodule k (H1Loc v)}
    (h : ∀ v, L₁ v ≤ L₂ v) : dualSelmerSubspace sys L₂ ≤ dualSelmerSubspace sys L₁ :=
  fun _ hψ ↦ by
    rw [mem_dualSelmerSubspace] at hψ ⊢
    exact fun v ↦ Submodule.orthogonalBilin_le (h v) (hψ v)

/-- Integer-valued Selmer Euler characteristic `dim_k H¹_L - dim_k H¹_{L⊥}`
(`\label{def:gwd-poitou-tate-complex}`). -/
noncomputable def selmerEulerChar (L : ∀ v : Places, Submodule k (H1Loc v)) : ℤ :=
  (Module.finrank k (selmerSubspace sys L) : ℤ) -
    (Module.finrank k (dualSelmerSubspace sys L) : ℤ)

/-- Primal Selmer dimension splits as `finrank (ker loc) + finrank ↥(range loc ⊓ Π_v L_v)`
(`\label{lem:gwd-selmer-rank-decomposition}`). -/
theorem finrank_selmerSubspace_eq (L : ∀ v : Places, Submodule k (H1Loc v)) :
    Module.finrank k (selmerSubspace sys L) =
      Module.finrank k (LinearMap.ker sys.loc) +
        Module.finrank k ↥(LinearMap.range sys.loc ⊓ Submodule.pi Set.univ L) :=
  finrank_comap_eq_finrank_ker_add_finrank_range_inf sys.loc (Submodule.pi Set.univ L)

/-- Dual Selmer dimension splits as `finrank (ker locDual) + finrank ↥(range locDual ⊓ Π_v L_v⊥)`
(`\label{lem:gwd-selmer-rank-decomposition}`). -/
theorem finrank_dualSelmerSubspace_eq (L : ∀ v : Places, Submodule k (H1Loc v)) :
    Module.finrank k (dualSelmerSubspace sys L) =
      Module.finrank k (LinearMap.ker sys.locDual) +
        Module.finrank k
          ↥(LinearMap.range sys.locDual ⊓
            Submodule.pi Set.univ fun v ↦ (sys.P v).orthogonalCond (L v)) :=
  finrank_comap_eq_finrank_ker_add_finrank_range_inf sys.locDual
    (Submodule.pi Set.univ fun v ↦ (sys.P v).orthogonalCond (L v))

/-- Poitou–Tate middle exactness identifies `range locDual ⊓ Π_v L_v⊥` with the global orthogonal
of `range loc ⊔ Π_v L_v` (`\label{lem:gwd-selmer-rank-decomposition}`). -/
theorem range_locDual_inf_pi_eq_orthogonal_sup (L : ∀ v : Places, Submodule k (H1Loc v)) :
    LinearMap.range sys.locDual ⊓
        Submodule.pi Set.univ (fun v ↦ (sys.P v).orthogonalCond (L v)) =
      orthogonalOfGlobalSubspace sys.P (LinearMap.range sys.loc ⊔ Submodule.pi Set.univ L) := by
  rw [sys.range_locDual_eq_orthogonal, ← orthogonalOfGlobalSubspace_pi sys.P L,
    orthogonalOfGlobalSubspace, orthogonalOfGlobalSubspace, orthogonalOfGlobalSubspace,
    LocalTatePairing.orthogonalCond_sup]

/-- **Master Greenberg–Wiles Reciprocity Identity**: proved unconditionally from rank-nullity,
Grassmann's modular formula, and global-local Tate annihilator duality
(`\label{thm:gwd-master-greenberg-wiles}`). -/
theorem greenberg_wiles_reciprocity_formula (L : ∀ v : Places, Submodule k (H1Loc v)) :
    (Module.finrank k (selmerSubspace sys L) : ℤ) -
        (Module.finrank k (dualSelmerSubspace sys L) : ℤ) =
      (Module.finrank k (LinearMap.ker sys.loc) : ℤ) -
        (Module.finrank k (LinearMap.ker sys.locDual) : ℤ) +
        (Module.finrank k (LinearMap.range sys.loc) : ℤ) -
        ∑ v : Places, (Module.finrank k ((sys.P v).orthogonalCond (L v)) : ℤ) := by
  have hS := finrank_selmerSubspace_eq sys L
  have hSD := finrank_dualSelmerSubspace_eq sys L
  rw [range_locDual_inf_pi_eq_orthogonal_sup sys L, orthogonalOfGlobalSubspace] at hSD
  have hOrth := (globalSumPairing sys.P).finrank_add_finrank_orthogonalCond
    (LinearMap.range sys.loc ⊔ Submodule.pi Set.univ L)
  rw [Module.finrank_pi_fintype k] at hOrth
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range sys.loc) (Submodule.pi Set.univ L)
  rw [finrank_pi_univ L] at hGrass
  have hSumComp : (∑ v : Places, Module.finrank k (L v)) +
      (∑ v : Places, Module.finrank k ((sys.P v).orthogonalCond (L v))) =
      ∑ v : Places, Module.finrank k (H1Loc v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ (sys.P v).finrank_add_finrank_orthogonalCond (L v)
  have hNat : Module.finrank k (selmerSubspace sys L) + Module.finrank k (LinearMap.ker sys.locDual)
      + (∑ v : Places, Module.finrank k ((sys.P v).orthogonalCond (L v))) =
      Module.finrank k (dualSelmerSubspace sys L) + Module.finrank k (LinearMap.ker sys.loc) +
      Module.finrank k (LinearMap.range sys.loc) := by omega
  have hInt : (Module.finrank k (selmerSubspace sys L) : ℤ) +
      (Module.finrank k (LinearMap.ker sys.locDual) : ℤ) +
      (∑ v : Places, (Module.finrank k ((sys.P v).orthogonalCond (L v)) : ℤ)) =
      (Module.finrank k (dualSelmerSubspace sys L) : ℤ) +
      (Module.finrank k (LinearMap.ker sys.loc) : ℤ) +
      (Module.finrank k (LinearMap.range sys.loc) : ℤ) := by exact_mod_cast hNat
  linarith

/-- **Greenberg–Wiles Local-Modification Difference Formula**: for any two local condition families
`L` and `L'` on `sys`, all global kernel and image terms cancel and the Euler-characteristic shift
equals `∑ v, (finrank (L' v) - finrank (L v))` (`\label{thm:gwd-difference-formula}`). -/
theorem greenberg_wiles_difference_formula (L L' : ∀ v : Places, Submodule k (H1Loc v)) :
    ((Module.finrank k (selmerSubspace sys L') : ℤ) -
        (Module.finrank k (dualSelmerSubspace sys L') : ℤ)) -
      ((Module.finrank k (selmerSubspace sys L) : ℤ) -
        (Module.finrank k (dualSelmerSubspace sys L) : ℤ)) =
      ∑ v : Places, ((Module.finrank k (L' v) : ℤ) - (Module.finrank k (L v) : ℤ)) := by
  rw [greenberg_wiles_reciprocity_formula sys L', greenberg_wiles_reciprocity_formula sys L]
  have hdiff : (∑ v : Places, (Module.finrank k ((sys.P v).orthogonalCond (L v)) : ℤ)) -
      (∑ v : Places, (Module.finrank k ((sys.P v).orthogonalCond (L' v)) : ℤ)) =
      ∑ v : Places, ((Module.finrank k (L' v) : ℤ) - (Module.finrank k (L v) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hL := (sys.P v).finrank_add_finrank_orthogonalCond (L v)
    have hL' := (sys.P v).finrank_add_finrank_orthogonalCond (L' v)
    omega
  linarith

/-- Compact Euler-characteristic form of `greenberg_wiles_difference_formula`
(`\label{thm:gwd-difference-formula}`). -/
theorem selmerEulerChar_sub_eq_sum (L L' : ∀ v : Places, Submodule k (H1Loc v)) :
    selmerEulerChar sys L' - selmerEulerChar sys L =
      ∑ v : Places, ((Module.finrank k (L' v) : ℤ) - (Module.finrank k (L v) : ℤ)) :=
  greenberg_wiles_difference_formula sys L L'

end WithComplex

end PoitouTateAndSelmer

/-! ### 3. Taylor–Wiles Auxiliary Relaxation and the Balanced `g = r` Coincidence -/

section RelaxDefs

variable {k : Type*} [Field k] {Places : Type*} [DecidableEq Places]
  {H1Loc : Places → Type*} [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)]

/-- Auxiliary relaxation of `L` along `Q : Finset Places`, setting `L_Q q = ⊤` for `q ∈ Q` and
`L_Q v = L v` outside `Q` (`\label{def:gwd-taylor-wiles-relaxation}`). -/
def relaxAtFinset (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) :
    ∀ v : Places, Submodule k (H1Loc v) :=
  fun v ↦ if v ∈ Q then ⊤ else L v

@[scoped simp] theorem relaxAtFinset_of_mem (L : ∀ v : Places, Submodule k (H1Loc v))
    {Q : Finset Places} {q : Places} (hq : q ∈ Q) :
    relaxAtFinset L Q q = ⊤ := by simp [relaxAtFinset, hq]

@[scoped simp] theorem relaxAtFinset_of_notMem (L : ∀ v : Places, Submodule k (H1Loc v))
    {Q : Finset Places} {v : Places} (hv : v ∉ Q) :
    relaxAtFinset L Q v = L v := by simp [relaxAtFinset, hv]

@[scoped simp] theorem relaxAtFinset_empty (L : ∀ v : Places, Submodule k (H1Loc v)) :
    relaxAtFinset L ∅ = L := by
  funext v
  simp [relaxAtFinset]

theorem relaxAtFinset_insert (L : ∀ v : Places, Submodule k (H1Loc v))
    (Q : Finset Places) (q : Places) :
    relaxAtFinset L (insert q Q) = relaxAtFinset (relaxAtFinset L Q) {q} := by
  funext v
  by_cases hvq : v = q
  · subst hvq
    simp [relaxAtFinset]
  · simp [relaxAtFinset, hvq]

end RelaxDefs

section CartanLocal

variable {k : Type*} [Field k]

/-- A local subspace `L : Submodule k H1` is a Taylor–Wiles Cartan-line condition if `finrank H1 =
2` and `finrank L = 1` (`\label{def:gwd-taylor-wiles-relaxation}`). -/
def IsCartanLocalCond {H1 : Type*} [AddCommGroup H1] [Module k H1] (L : Submodule k H1) : Prop :=
  Module.finrank k H1 = 2 ∧ Module.finrank k L = 1

/-- Under any `LocalTatePairing`, a Cartan-line condition `L` has `1`-dimensional orthogonal
`P.orthogonalCond L` (`\label{def:gwd-taylor-wiles-relaxation}`). -/
theorem IsCartanLocalCond.finrank_orthogonalCond {H1 H1Dual : Type*}
    [AddCommGroup H1] [Module k H1] [FiniteDimensional k H1]
    [AddCommGroup H1Dual] [Module k H1Dual] [FiniteDimensional k H1Dual]
    (P : LocalTatePairing k H1 H1Dual) {L : Submodule k H1} (hL : IsCartanLocalCond L) :
    Module.finrank k (P.orthogonalCond L) = 1 := by
  have h := P.finrank_add_finrank_orthogonalCond L
  rw [hL.1, hL.2] at h
  omega

/-- At a Cartan-line place (`finrank H1 = 2`, `finrank L = 1`), relaxing `L` to `⊤` contributes
`+1` and leaves `finrank (P.orthogonalCond L) = 1`
(`\label{prop:gwd-tw-local-jump-and-strict-dual}`). -/
theorem finrank_top_sub_finrank_of_cartan {H1 H1Dual : Type*}
    [AddCommGroup H1] [Module k H1] [FiniteDimensional k H1]
    [AddCommGroup H1Dual] [Module k H1Dual] [FiniteDimensional k H1Dual]
    (P : LocalTatePairing k H1 H1Dual) {L : Submodule k H1}
    (hH : Module.finrank k H1 = 2) (hL : Module.finrank k L = 1) :
    (Module.finrank k (⊤ : Submodule k H1) : ℤ) - (Module.finrank k L : ℤ) = 1 ∧
      Module.finrank k (P.orthogonalCond L) = 1 := by
  refine ⟨?_, IsCartanLocalCond.finrank_orthogonalCond P ⟨hH, hL⟩⟩
  rw [finrank_top, hH, hL]
  norm_num

end CartanLocal

section TaylorWilesGlobal

variable {k : Type*} [Field k] {Places : Type*} [Fintype Places] [DecidableEq Places]
  {H1Glob H1DualGlob : Type*}
  [AddCommGroup H1Glob] [Module k H1Glob] [FiniteDimensional k H1Glob]
  [AddCommGroup H1DualGlob] [Module k H1DualGlob] [FiniteDimensional k H1DualGlob]
  {H1Loc H1DualLoc : Places → Type*}
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
  [∀ v, FiniteDimensional k (H1DualLoc v)]

omit [∀ (v : Places), FiniteDimensional k (H1Loc v)] in
theorem sum_finrank_relaxAtFinset_sub_eq_card
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places)
    (hH : ∀ q ∈ Q, Module.finrank k (H1Loc q) = 2)
    (hL : ∀ q ∈ Q, Module.finrank k (L q) = 1) :
    ∑ v : Places,
      ((Module.finrank k (relaxAtFinset L Q v) : ℤ) - (Module.finrank k (L v) : ℤ)) =
      (Q.card : ℤ) := by
  have hsplit :
      ∑ v : Places,
        ((Module.finrank k (relaxAtFinset L Q v) : ℤ) - (Module.finrank k (L v) : ℤ)) =
      ∑ q ∈ Q, ((Module.finrank k (relaxAtFinset L Q q) : ℤ) - (Module.finrank k (L q) : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Q) fun v _ hv ↦ ?_
    rw [relaxAtFinset_of_notMem L hv, sub_self]
  rw [hsplit]
  have hones :
      ∑ q ∈ Q, ((Module.finrank k (relaxAtFinset L Q q) : ℤ) - (Module.finrank k (L q) : ℤ)) =
      ∑ _q ∈ Q, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [relaxAtFinset_of_mem L hq, finrank_top, hH q hq, hL q hq]
    norm_num
  rw [hones]
  simp

variable (sys : PoitouTateLocalizationComplex k Places H1Glob H1DualGlob H1Loc H1DualLoc)

/-- Relaxing local conditions along a Taylor–Wiles Cartan-line set `Q` shifts the Selmer Euler
characteristic by `(Q.card : ℤ)` (`\label{prop:gwd-tw-local-jump-and-strict-dual}`). -/
theorem eulerChar_relaxAtFinset_sub_eq_card
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places)
    (hH : ∀ q ∈ Q, Module.finrank k (H1Loc q) = 2)
    (hL : ∀ q ∈ Q, Module.finrank k (L q) = 1) :
    ((Module.finrank k (selmerSubspace sys (relaxAtFinset L Q)) : ℤ) -
        (Module.finrank k (dualSelmerSubspace sys (relaxAtFinset L Q)) : ℤ)) -
      ((Module.finrank k (selmerSubspace sys L) : ℤ) -
        (Module.finrank k (dualSelmerSubspace sys L) : ℤ)) =
      (Q.card : ℤ) := by
  rw [greenberg_wiles_difference_formula sys L (relaxAtFinset L Q)]
  exact sum_finrank_relaxAtFinset_sub_eq_card L Q hH hL

/-- Membership in `dualSelmerSubspace sys (relaxAtFinset L Q)` means lying in `dualSelmerSubspace
sys L` and vanishing locally at every `q ∈ Q` (`\label{prop:gwd-tw-local-jump-and-strict-dual}`). -/
theorem mem_dualSelmerSubspace_relaxAtFinset_iff
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) (ψ : H1DualGlob) :
    ψ ∈ dualSelmerSubspace sys (relaxAtFinset L Q) ↔
      ψ ∈ dualSelmerSubspace sys L ∧ ∀ q ∈ Q, sys.locDual ψ q = 0 := by
  rw [mem_dualSelmerSubspace, mem_dualSelmerSubspace]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun q hq ↦ ?_⟩, fun ⟨hL, hQ⟩ v ↦ ?_⟩
  · by_cases hv : v ∈ Q
    · have hq := h v
      rw [relaxAtFinset_of_mem L hv, LocalTatePairing.orthogonalCond_top, Submodule.mem_bot] at hq
      rw [hq]
      exact ((sys.P v).orthogonalCond (L v)).zero_mem
    · have hv' := h v
      rwa [relaxAtFinset_of_notMem L hv] at hv'
  · have hq' := h q
    rwa [relaxAtFinset_of_mem L hq, LocalTatePairing.orthogonalCond_top, Submodule.mem_bot] at hq'
  · by_cases hv : v ∈ Q
    · rw [relaxAtFinset_of_mem L hv, LocalTatePairing.orthogonalCond_top, Submodule.mem_bot]
      exact hQ v hv
    · rw [relaxAtFinset_of_notMem L hv]
      exact hL v

/-- Carrier-set characterization of `dualSelmerSubspace sys (relaxAtFinset L Q)` as
`{ψ ∈ dualSelmerSubspace sys L | ∀ q ∈ Q, sys.locDual ψ q = 0}`
(`\label{prop:gwd-tw-local-jump-and-strict-dual}`). -/
theorem dualSelmerSubspace_relaxAtFinset_eq
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) :
    (dualSelmerSubspace sys (relaxAtFinset L Q) : Set H1DualGlob) =
      {ψ : H1DualGlob | ψ ∈ dualSelmerSubspace sys L ∧ ∀ q ∈ Q, sys.locDual ψ q = 0} := by
  ext ψ
  exact mem_dualSelmerSubspace_relaxAtFinset_iff sys L Q ψ

theorem mem_dualSelmerSubspace_relaxAtFinset_insert_iff
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) (q : Places) (ψ : H1DualGlob) :
    ψ ∈ dualSelmerSubspace sys (relaxAtFinset L (insert q Q)) ↔
      ψ ∈ dualSelmerSubspace sys (relaxAtFinset L Q) ∧ sys.locDual ψ q = 0 := by
  rw [relaxAtFinset_insert, mem_dualSelmerSubspace_relaxAtFinset_iff]
  simp

/-- **Single-Prime Dual-Selmer Drop Lemma**: if `q ∉ Q` is a Cartan-line place (`finrank = 2`
and `finrank (L q) = 1`) at which some `ψ ∈ dualSelmerSubspace sys (relaxAtFinset L Q)` has
`sys.locDual ψ q ≠ 0`, then adjoining `q` drops `finrank dualSelmerSubspace` by **exactly `1`**
(`\label{lem:gwd-single-prime-dual-drop}`). -/
theorem finrank_dualSelmerSubspace_relaxAtFinset_insert
    (L : ∀ v : Places, Submodule k (H1Loc v)) {Q : Finset Places} {q : Places}
    (hq : q ∉ Q) (hH : Module.finrank k (H1Loc q) = 2) (hL : Module.finrank k (L q) = 1)
    (hψ : ∃ ψ ∈ dualSelmerSubspace sys (relaxAtFinset L Q), sys.locDual ψ q ≠ 0) :
    Module.finrank k (dualSelmerSubspace sys (relaxAtFinset L (insert q Q))) + 1 =
      Module.finrank k (dualSelmerSubspace sys (relaxAtFinset L Q)) := by
  let ev : dualSelmerSubspace sys (relaxAtFinset L Q) →ₗ[k] (sys.P q).orthogonalCond (L q) :=
    { toFun := fun u ↦
        ⟨sys.locDual u.1 q, by
          have hu := (mem_dualSelmerSubspace sys (relaxAtFinset L Q) u.1).mp u.2 q
          rwa [relaxAtFinset_of_notMem L hq] at hu⟩
      map_add' := fun _ _ ↦ by
        ext
        simp
      map_smul' := fun _ _ ↦ by
        ext
        simp }
  let kerEquiv :
      LinearMap.ker ev ≃ₗ[k] dualSelmerSubspace sys (relaxAtFinset L (insert q Q)) :=
    { toFun := fun w ↦
        ⟨w.1.1, (mem_dualSelmerSubspace_relaxAtFinset_insert_iff sys L Q q w.1.1).mpr
          ⟨w.1.2, congrArg Subtype.val (LinearMap.mem_ker.mp w.2)⟩⟩
      invFun := fun z ↦
        ⟨⟨z.1, ((mem_dualSelmerSubspace_relaxAtFinset_insert_iff sys L Q q z.1).mp z.2).1⟩, by
          rw [LinearMap.mem_ker]
          ext
          exact ((mem_dualSelmerSubspace_relaxAtFinset_insert_iff sys L Q q z.1).mp z.2).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hOrthDim : Module.finrank k ((sys.P q).orthogonalCond (L q)) = 1 :=
    (finrank_top_sub_finrank_of_cartan (sys.P q) hH hL).2
  have hRangeLe : Module.finrank k (LinearMap.range ev) ≤ 1 := by
    have hle := Submodule.finrank_le (LinearMap.range ev)
    rwa [hOrthDim] at hle
  have hRangeNeBot : LinearMap.range ev ≠ ⊥ := by
    obtain ⟨ψ₀, hψ₀, hne⟩ := hψ
    intro hbot
    have hmem : ev ⟨ψ₀, hψ₀⟩ ∈ LinearMap.range ev := LinearMap.mem_range_self ev ⟨ψ₀, hψ₀⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne (congrArg Subtype.val hmem)
  have hRangeEq : Module.finrank k (LinearMap.range ev) = 1 :=
    le_antisymm hRangeLe (Submodule.one_le_finrank_iff.mpr hRangeNeBot)
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hRangeEq, kerEquiv.finrank_eq, add_comm] at hrn
  exact hrn

/-- Redundant-prime invariance: if `sys.locDual ψ q = 0` for every class `ψ` in
`dualSelmerSubspace sys (relaxAtFinset L Q)`, adjoining `q` leaves `dualSelmerSubspace` unchanged
(`\label{lem:gwd-single-prime-dual-drop}`). -/
theorem dualSelmerSubspace_relaxAtFinset_insert_eq_of_locDual_eq_zero
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) (q : Places)
    (hzero : ∀ ψ ∈ dualSelmerSubspace sys (relaxAtFinset L Q), sys.locDual ψ q = 0) :
    dualSelmerSubspace sys (relaxAtFinset L (insert q Q)) =
      dualSelmerSubspace sys (relaxAtFinset L Q) := by
  ext ψ
  rw [mem_dualSelmerSubspace_relaxAtFinset_insert_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hzero ψ h⟩⟩

/-- Under balanced base Selmer ranks `finrank H¹_L = finrank H¹_{L⊥} = r`, relaxing at Cartan-line
places `Q` gives `finrank H¹_{L_Q} = Q.card + finrank H¹_{L_Q⊥}`
(`\label{thm:gwd-balanced-minimal-coincidence}`). -/
theorem finrank_selmerSubspace_relaxAtFinset_of_balanced
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) {r : ℕ}
    (hSel : Module.finrank k (selmerSubspace sys L) = r)
    (hDualSel : Module.finrank k (dualSelmerSubspace sys L) = r)
    (hH : ∀ q ∈ Q, Module.finrank k (H1Loc q) = 2)
    (hL : ∀ q ∈ Q, Module.finrank k (L q) = 1) :
    Module.finrank k (selmerSubspace sys (relaxAtFinset L Q)) =
      Q.card + Module.finrank k (dualSelmerSubspace sys (relaxAtFinset L Q)) := by
  have hec := eulerChar_relaxAtFinset_sub_eq_card sys L Q hH hL
  rw [hSel, hDualSel, sub_self, sub_zero] at hec
  omega

/-- **Balanced Minimal Numerical Coincidence (`g = r`)**: when `finrank H¹_L = finrank H¹_{L⊥} = r`
and `|Q| = r` Taylor–Wiles Cartan-line primes kill `dualSelmerSubspace sys (relaxAtFinset L Q) = ⊥`,
`Module.finrank k (selmerSubspace sys (relaxAtFinset L Q)) = r = Q.card`
(`\label{thm:gwd-balanced-minimal-coincidence}`). -/
theorem balanced_minimal_coincidence
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) {r : ℕ}
    (hSel : Module.finrank k (selmerSubspace sys L) = r)
    (hDualSel : Module.finrank k (dualSelmerSubspace sys L) = r)
    (hCard : Q.card = r)
    (hH : ∀ q ∈ Q, Module.finrank k (H1Loc q) = 2)
    (hL : ∀ q ∈ Q, Module.finrank k (L q) = 1)
    (hKill : dualSelmerSubspace sys (relaxAtFinset L Q) = ⊥) :
    Module.finrank k (selmerSubspace sys (relaxAtFinset L Q)) = r ∧
      Module.finrank k (selmerSubspace sys (relaxAtFinset L Q)) = Q.card := by
  have hbal := finrank_selmerSubspace_relaxAtFinset_of_balanced sys L Q hSel hDualSel hH hL
  rw [hKill, finrank_bot, add_zero] at hbal
  exact ⟨hbal.trans hCard, hbal⟩

/-- Sharpness equivalence (`χ_S = 0`, `Q.card = r`): `finrank H¹_{L_Q} = r` iff
`dualSelmerSubspace sys (relaxAtFinset L Q) = ⊥` (`\label{thm:gwd-balanced-minimal-coincidence}`).
-/
theorem finrank_selmerSubspace_eq_card_iff_dualSelmer_eq_bot
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places) {r : ℕ}
    (hSel : Module.finrank k (selmerSubspace sys L) = r)
    (hDualSel : Module.finrank k (dualSelmerSubspace sys L) = r)
    (hCard : Q.card = r)
    (hH : ∀ q ∈ Q, Module.finrank k (H1Loc q) = 2)
    (hL : ∀ q ∈ Q, Module.finrank k (L q) = 1) :
    Module.finrank k (selmerSubspace sys (relaxAtFinset L Q)) = r ↔
      dualSelmerSubspace sys (relaxAtFinset L Q) = ⊥ := by
  have hbal := finrank_selmerSubspace_relaxAtFinset_of_balanced sys L Q hSel hDualSel hH hL
  rw [hCard] at hbal
  refine ⟨fun h ↦ Submodule.finrank_eq_zero.mp (by omega),
    fun h ↦ by rw [hbal, h, finrank_bot, add_zero]⟩

/-- General sharpness principle for redundant auxiliary primes: relaxing a balanced nonzero Selmer
system (`finrank = r ≥ 1`) at a Cartan-line prime `q` where `locDual` vanishes on
`dualSelmerSubspace` leaves `dualSelmerSubspace ≠ ⊥` and inflates `finrank selmerSubspace = r + 1`
(`\label{thm:gwd-redundant-prime-counterexample}`). -/
theorem redundant_prime_fails_dual_killing_and_inflates_selmer_general
    (L : ∀ v : Places, Submodule k (H1Loc v)) (q : Places) {r : ℕ}
    (hr : 1 ≤ r)
    (hSel : Module.finrank k (selmerSubspace sys L) = r)
    (hDualSel : Module.finrank k (dualSelmerSubspace sys L) = r)
    (hH : Module.finrank k (H1Loc q) = 2)
    (hL : Module.finrank k (L q) = 1)
    (hVanish : ∀ ψ ∈ dualSelmerSubspace sys L, sys.locDual ψ q = 0) :
    dualSelmerSubspace sys (relaxAtFinset L {q}) ≠ ⊥ ∧
      Module.finrank k (selmerSubspace sys (relaxAtFinset L {q})) = r + 1 ∧
      ({q} : Finset Places).card <
        Module.finrank k (selmerSubspace sys (relaxAtFinset L {q})) := by
  have hEqDual :
      dualSelmerSubspace sys (relaxAtFinset L {q}) = dualSelmerSubspace sys L := by
    have hins := dualSelmerSubspace_relaxAtFinset_insert_eq_of_locDual_eq_zero sys L ∅ q
      (by simpa using hVanish)
    simpa using hins
  have hNeBot : dualSelmerSubspace sys (relaxAtFinset L {q}) ≠ ⊥ := by
    rw [hEqDual]
    exact Submodule.one_le_finrank_iff.mp (by omega)
  have hBal := finrank_selmerSubspace_relaxAtFinset_of_balanced sys L {q} hSel hDualSel
    (fun v hv ↦ Finset.mem_singleton.mp hv ▸ hH)
    (fun v hv ↦ Finset.mem_singleton.mp hv ▸ hL)
  rw [Finset.card_singleton, hEqDual, hDualSel, add_comm] at hBal
  refine ⟨hNeBot, hBal, ?_⟩
  rw [Finset.card_singleton, hBal]
  omega

end TaylorWilesGlobal

/-! ### 4. Concrete Hyperbolic Lagrangian Witnesses and Redundant-Prime Counterexample -/

section ConcreteHyperbolicModel

section ArbitraryField

variable (k : Type*) [Field k]

/-- Standard dot-product `LocalTatePairing` on `k × k`, `(a, b), (c, d) ↦ a * c + b * d`
(`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
def hyperbolicLocalPairing : LocalTatePairing k (k × k) (k × k) where
  pair :=
    (LinearMap.mul k k).compl₁₂ (LinearMap.fst k k k) (LinearMap.fst k k k) +
      (LinearMap.mul k k).compl₁₂ (LinearMap.snd k k k) (LinearMap.snd k k k)
  separatingLeft x hx := by
    ext
    · simpa using hx (1, 0)
    · simpa using hx (0, 1)
  separatingRight y hy := by
    ext
    · simpa using hy (1, 0)
    · simpa using hy (0, 1)

@[scoped simp] theorem hyperbolicLocalPairing_apply (x y : k × k) :
    (hyperbolicLocalPairing k).pair x y = x.1 * y.1 + x.2 * y.2 := rfl

private theorem finrank_prod_self_two : Module.finrank k (k × k) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- First coordinate line `k × {0} ≤ k × k` (`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
def fstLine : Submodule k (k × k) := LinearMap.ker (LinearMap.snd k k k)

@[scoped simp] theorem mem_fstLine_iff (x : k × k) : x ∈ fstLine k ↔ x.2 = 0 := Iff.rfl

/-- Second coordinate line `{0} × k ≤ k × k` (`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
def sndLine : Submodule k (k × k) := LinearMap.ker (LinearMap.fst k k k)

@[scoped simp] theorem mem_sndLine_iff (x : k × k) : x ∈ sndLine k ↔ x.1 = 0 := Iff.rfl

/-- Diagonal line `{(t, t) | t ∈ k} ≤ k × k` (`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
def diagLine : Submodule k (k × k) := LinearMap.range (LinearMap.id.prod LinearMap.id)

@[scoped simp] theorem mem_diagLine_iff (x : k × k) : x ∈ diagLine k ↔ x.1 = x.2 := by
  rw [diagLine, LinearMap.mem_range]
  exact ⟨fun ⟨_, ht⟩ ↦ (congrArg Prod.fst ht).symm.trans (congrArg Prod.snd ht),
    fun h ↦ ⟨x.1, Prod.ext rfl h⟩⟩

private def fstLineEquiv : fstLine k ≃ₗ[k] k where
  toFun x := x.1.1
  invFun a := ⟨(a, 0), rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  right_inv _ := rfl

private def diagLineEquiv : diagLine k ≃ₗ[k] k where
  toFun x := x.1.1
  invFun a := ⟨(a, a), (mem_diagLine_iff k (a, a)).mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext rfl ((mem_diagLine_iff k x.1).mp x.2))
  right_inv _ := rfl

theorem isCartanLocalCond_fstLine : IsCartanLocalCond (fstLine k) :=
  ⟨finrank_prod_self_two k, by rw [(fstLineEquiv k).finrank_eq, Module.finrank_self]⟩

theorem isCartanLocalCond_diagLine : IsCartanLocalCond (diagLine k) :=
  ⟨finrank_prod_self_two k, by rw [(diagLineEquiv k).finrank_eq, Module.finrank_self]⟩

theorem orthogonalCond_fstLine :
    (hyperbolicLocalPairing k).orthogonalCond (fstLine k) = sndLine k := by
  ext y
  rw [LocalTatePairing.mem_orthogonalCond, mem_sndLine_iff]
  refine ⟨fun h ↦ by simpa using h (1, 0) rfl, fun hy x hx ↦ ?_⟩
  rw [mem_fstLine_iff] at hx
  simp [hx, hy]

theorem zero_prod_mem_orthogonalCond_diagLine_iff (b : k) :
    ((0 : k), b) ∈ (hyperbolicLocalPairing k).orthogonalCond (diagLine k) ↔ b = 0 := by
  rw [LocalTatePairing.mem_orthogonalCond]
  exact ⟨fun h ↦ by simpa using h (1, 1) ((mem_diagLine_iff k (1, 1)).mpr rfl),
    fun hb _ _ ↦ by simp [hb]⟩

/-- Primal localization `(Fin m → k) →ₗ[k] (Fin m → k × k)`, `u ↦ fun i ↦ (u i, 0)`. -/
def lagrangianLoc (m : ℕ) : (Fin m → k) →ₗ[k] (Fin m → k × k) :=
  LinearMap.pi fun i ↦ (LinearMap.inl k k k).comp (LinearMap.proj i)

@[scoped simp] theorem lagrangianLoc_apply (m : ℕ) (u : Fin m → k) (i : Fin m) :
    lagrangianLoc k m u i = (u i, 0) := rfl

/-- Dual localization `(Fin m → k) →ₗ[k] (Fin m → k × k)`, `w ↦ fun i ↦ (0, w i)`. -/
def lagrangianLocDual (m : ℕ) : (Fin m → k) →ₗ[k] (Fin m → k × k) :=
  LinearMap.pi fun i ↦ (LinearMap.inr k k k).comp (LinearMap.proj i)

@[scoped simp] theorem lagrangianLocDual_apply (m : ℕ) (w : Fin m → k) (i : Fin m) :
    lagrangianLocDual k m w i = (0, w i) := rfl

/-- Concrete `m`-place Lagrangian `PoitouTateLocalizationComplex` over `k`
(`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
def lagrangianPoitouTateComplex (m : ℕ) :
    PoitouTateLocalizationComplex k (Fin m) (Fin m → k) (Fin m → k)
      (fun _ ↦ k × k) (fun _ ↦ k × k) where
  P _ := hyperbolicLocalPairing k
  loc := lagrangianLoc k m
  locDual := lagrangianLocDual k m
  range_locDual_eq_orthogonal := by
    have hLoc : LinearMap.range (lagrangianLoc k m) =
        Submodule.pi Set.univ (fun _ : Fin m ↦ fstLine k) := by
      ext x
      rw [LinearMap.mem_range, Submodule.mem_pi]
      refine ⟨fun ⟨u, hu⟩ i _ ↦ ?_, fun hx ↦ ⟨fun i ↦ (x i).1, ?_⟩⟩
      · rw [← hu, lagrangianLoc_apply, mem_fstLine_iff]
      · ext i
        · rfl
        · exact (hx i (Set.mem_univ i)).symm
    have hDual : LinearMap.range (lagrangianLocDual k m) =
        Submodule.pi Set.univ (fun _ : Fin m ↦ sndLine k) := by
      ext y
      rw [LinearMap.mem_range, Submodule.mem_pi]
      refine ⟨fun ⟨w, hw⟩ i _ ↦ ?_, fun hy ↦ ⟨fun i ↦ (y i).2, ?_⟩⟩
      · rw [← hw, lagrangianLocDual_apply, mem_sndLine_iff]
      · ext i
        · exact (hy i (Set.mem_univ i)).symm
        · rfl
    rw [hLoc, hDual, orthogonalOfGlobalSubspace_pi]
    simp only [orthogonalCond_fstLine]

/-- Subspace of `Fin m → k` supported inside `S : Finset (Fin m)`
(`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
def supportedSubspace {m : ℕ} (S : Finset (Fin m)) : Submodule k (Fin m → k) where
  carrier := {u : Fin m → k | ∀ i : Fin m, i ∉ S → u i = 0}
  zero_mem' _ _ := rfl
  add_mem' {u₁ u₂} hu₁ hu₂ i hi := by
    change u₁ i + u₂ i = 0
    rw [hu₁ i hi, hu₂ i hi, add_zero]
  smul_mem' c {u} hu i hi := by
    change c * u i = 0
    rw [hu i hi, mul_zero]

@[scoped simp] theorem mem_supportedSubspace_iff {m : ℕ} (S : Finset (Fin m)) (u : Fin m → k) :
    u ∈ supportedSubspace k S ↔ ∀ i : Fin m, i ∉ S → u i = 0 := Iff.rfl

private def supportedSubspaceEquiv {m : ℕ} (S : Finset (Fin m)) :
    supportedSubspace k S ≃ₗ[k] (S → k) where
  toFun u j := u.1 j.1
  invFun f := ⟨fun i ↦ if hi : i ∈ S then f ⟨i, hi⟩ else 0, fun i hi ↦ by simp [hi]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, u.2 i hi]
  right_inv f := by
    funext j
    simp [j.2]

theorem finrank_supportedSubspace {m : ℕ} (S : Finset (Fin m)) :
    Module.finrank k (supportedSubspace k S) = S.card := by
  rw [(supportedSubspaceEquiv k S).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Cartan-line condition family assigning `fstLine k` on `S` and `diagLine k` outside `S`
(`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
def activeCartanCond (m : ℕ) (S : Finset (Fin m)) : ∀ _ : Fin m, Submodule k (k × k) :=
  fun i ↦ if i ∈ S then fstLine k else diagLine k

theorem isCartanLocalCond_activeCartanCond (m : ℕ) (S : Finset (Fin m)) (i : Fin m) :
    IsCartanLocalCond (activeCartanCond k m S i) := by
  dsimp [activeCartanCond]
  split_ifs
  · exact isCartanLocalCond_fstLine k
  · exact isCartanLocalCond_diagLine k

theorem selmerSubspace_lagrangian_relax_eq (m : ℕ) (S Q : Finset (Fin m)) :
    selmerSubspace (lagrangianPoitouTateComplex k m)
        (relaxAtFinset (activeCartanCond k m S) Q) =
      supportedSubspace k (S ∪ Q) := by
  ext u
  rw [mem_selmerSubspace, mem_supportedSubspace_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [Finset.mem_union, not_or] at hi
    have hiQ := h i
    rw [relaxAtFinset_of_notMem _ hi.2] at hiQ
    simpa [lagrangianPoitouTateComplex, activeCartanCond, hi.1] using hiQ
  · by_cases hiQ : i ∈ Q
    · simp [hiQ]
    · by_cases hiS : i ∈ S
      · simp [lagrangianPoitouTateComplex, activeCartanCond, hiQ, hiS]
      · have hiSQ : i ∉ S ∪ Q := by simp [hiS, hiQ]
        simp [lagrangianPoitouTateComplex, activeCartanCond, hiQ, hiS, h i hiSQ]

theorem dualSelmerSubspace_lagrangian_relax_eq (m : ℕ) (S Q : Finset (Fin m)) :
    dualSelmerSubspace (lagrangianPoitouTateComplex k m)
        (relaxAtFinset (activeCartanCond k m S) Q) =
      supportedSubspace k (S \ Q) := by
  ext w
  rw [mem_dualSelmerSubspace_relaxAtFinset_iff, mem_dualSelmerSubspace, mem_supportedSubspace_iff]
  refine ⟨fun ⟨hL, hQ⟩ i hi ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun q hq ↦ ?_⟩⟩
  · by_cases hiQ : i ∈ Q
    · exact congrArg Prod.snd (hQ i hiQ)
    · have hiS : i ∉ S := fun hs ↦ hi (Finset.mem_sdiff.mpr ⟨hs, hiQ⟩)
      have hiL := hL i
      change ((0 : k), w i) ∈
        (hyperbolicLocalPairing k).orthogonalCond (activeCartanCond k m S i) at hiL
      have hcond : activeCartanCond k m S i = diagLine k := by simp [activeCartanCond, hiS]
      rw [hcond, zero_prod_mem_orthogonalCond_diagLine_iff] at hiL
      exact hiL
  · by_cases hiS : i ∈ S
    · simp [lagrangianPoitouTateComplex, activeCartanCond, hiS, orthogonalCond_fstLine]
    · have hiSQ : i ∉ S \ Q := fun hm ↦ hiS (Finset.mem_sdiff.mp hm).1
      simp [lagrangianPoitouTateComplex, activeCartanCond, hiS, h i hiSQ]
  · have hqSQ : q ∉ S \ Q := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hq
    simp [lagrangianPoitouTateComplex, h q hqSQ]

/-- Exact primal Selmer dimension `(S ∪ Q).card` after relaxing `activeCartanCond k m S` at `Q`
(`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
theorem finrank_selmerSubspace_lagrangian_relax (m : ℕ) (S Q : Finset (Fin m)) :
    Module.finrank k
      (selmerSubspace (lagrangianPoitouTateComplex k m)
        (relaxAtFinset (activeCartanCond k m S) Q)) = (S ∪ Q).card := by
  rw [selmerSubspace_lagrangian_relax_eq, finrank_supportedSubspace]

/-- Exact dual Selmer dimension `(S \ Q).card` after relaxing `activeCartanCond k m S` at `Q`
(`\label{def:gwd-hyperbolic-lagrangian-model}`). -/
theorem finrank_dualSelmerSubspace_lagrangian_relax (m : ℕ) (S Q : Finset (Fin m)) :
    Module.finrank k
      (dualSelmerSubspace (lagrangianPoitouTateComplex k m)
        (relaxAtFinset (activeCartanCond k m S) Q)) = (S \ Q).card := by
  rw [dualSelmerSubspace_lagrangian_relax_eq, finrank_supportedSubspace]

theorem finrank_selmerSubspace_lagrangian_base (m : ℕ) (S : Finset (Fin m)) :
    Module.finrank k
      (selmerSubspace (lagrangianPoitouTateComplex k m) (activeCartanCond k m S)) = S.card := by
  have h := finrank_selmerSubspace_lagrangian_relax k m S ∅
  rwa [relaxAtFinset_empty, Finset.union_empty] at h

theorem finrank_dualSelmerSubspace_lagrangian_base (m : ℕ) (S : Finset (Fin m)) :
    Module.finrank k
      (dualSelmerSubspace (lagrangianPoitouTateComplex k m) (activeCartanCond k m S)) = S.card := by
  have h := finrank_dualSelmerSubspace_lagrangian_relax k m S ∅
  rwa [relaxAtFinset_empty, Finset.sdiff_empty] at h

end ArbitraryField

/-! ### 5. Unconditional `ZMod 3` and `ZMod 5` Witnesses and Sharpness Counterexample -/

section FiniteFieldWitnesses

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Unconditional concrete `LocalTatePairing` over `ZMod 3`
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
def zmod3LocalTatePairing : LocalTatePairing (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) :=
  hyperbolicLocalPairing (ZMod 3)

/-- Unconditional concrete `LocalTatePairing` over `ZMod 5`
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
def zmod5LocalTatePairing : LocalTatePairing (ZMod 5) (ZMod 5 × ZMod 5) (ZMod 5 × ZMod 5) :=
  hyperbolicLocalPairing (ZMod 5)

/-- Unconditional producer certifying `IsCartanLocalCond` over `ZMod 3`
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
theorem isCartanLocalCond_zmod3 : IsCartanLocalCond (fstLine (ZMod 3)) :=
  isCartanLocalCond_fstLine (ZMod 3)

/-- Unconditional producer certifying `IsCartanLocalCond` over `ZMod 5`
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
theorem isCartanLocalCond_zmod5 : IsCartanLocalCond (fstLine (ZMod 5)) :=
  isCartanLocalCond_fstLine (ZMod 5)

/-- Concrete `2`-place `PoitouTateLocalizationComplex` over `ZMod 3` for the rank-`1` witness
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
def zmod3PoitouTateRankOne :
    PoitouTateLocalizationComplex (ZMod 3) (Fin 2) (Fin 2 → ZMod 3) (Fin 2 → ZMod 3)
      (fun _ ↦ ZMod 3 × ZMod 3) (fun _ ↦ ZMod 3 × ZMod 3) :=
  lagrangianPoitouTateComplex (ZMod 3) 2

/-- Concrete `3`-place `PoitouTateLocalizationComplex` over `ZMod 5` for the rank-`2` witness
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
def zmod5PoitouTateRankTwo :
    PoitouTateLocalizationComplex (ZMod 5) (Fin 3) (Fin 3 → ZMod 5) (Fin 3 → ZMod 5)
      (fun _ ↦ ZMod 5 × ZMod 5) (fun _ ↦ ZMod 5 × ZMod 5) :=
  lagrangianPoitouTateComplex (ZMod 5) 3

/-- Non-vacuous rank-`1` Taylor–Wiles witness over `ZMod 3`
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
theorem witness_balanced_rank_one_zmod3 :
    let L := activeCartanCond (ZMod 3) 2 ({0} : Finset (Fin 2))
    let Q : Finset (Fin 2) := {0}
    Module.finrank (ZMod 3) (selmerSubspace zmod3PoitouTateRankOne L) = 1 ∧
      Module.finrank (ZMod 3) (dualSelmerSubspace zmod3PoitouTateRankOne L) = 1 ∧
      dualSelmerSubspace zmod3PoitouTateRankOne (relaxAtFinset L Q) = ⊥ ∧
      Module.finrank (ZMod 3) (selmerSubspace zmod3PoitouTateRankOne (relaxAtFinset L Q)) = 1 ∧
      Q.card = 1 := by
  have hEq : zmod3PoitouTateRankOne = lagrangianPoitouTateComplex (ZMod 3) 2 := rfl
  rw [hEq]
  refine ⟨?_, ?_, Submodule.finrank_eq_zero.mp ?_, ?_, by decide⟩
  · rw [finrank_selmerSubspace_lagrangian_base]
    decide
  · rw [finrank_dualSelmerSubspace_lagrangian_base]
    decide
  · rw [finrank_dualSelmerSubspace_lagrangian_relax]
    decide
  · rw [finrank_selmerSubspace_lagrangian_relax]
    decide

/-- Non-vacuous rank-`2` Taylor–Wiles witness over `ZMod 5`
(`\label{thm:gwd-witnesses-zmod3-zmod5}`). -/
theorem witness_balanced_rank_two_zmod5 :
    let L := activeCartanCond (ZMod 5) 3 ({0, 1} : Finset (Fin 3))
    let Q₁ : Finset (Fin 3) := {0}
    let Q₂ : Finset (Fin 3) := {0, 1}
    Module.finrank (ZMod 5) (selmerSubspace zmod5PoitouTateRankTwo L) = 2 ∧
      Module.finrank (ZMod 5) (dualSelmerSubspace zmod5PoitouTateRankTwo L) = 2 ∧
      Module.finrank (ZMod 5) (dualSelmerSubspace zmod5PoitouTateRankTwo (relaxAtFinset L Q₁)) = 1 ∧
      dualSelmerSubspace zmod5PoitouTateRankTwo (relaxAtFinset L Q₂) = ⊥ ∧
      Module.finrank (ZMod 5) (selmerSubspace zmod5PoitouTateRankTwo (relaxAtFinset L Q₂)) = 2 ∧
      Q₂.card = 2 := by
  have hEq : zmod5PoitouTateRankTwo = lagrangianPoitouTateComplex (ZMod 5) 3 := rfl
  rw [hEq]
  refine ⟨?_, ?_, ?_, Submodule.finrank_eq_zero.mp ?_, ?_, by decide⟩
  · rw [finrank_selmerSubspace_lagrangian_base]
    decide
  · rw [finrank_dualSelmerSubspace_lagrangian_base]
    decide
  · rw [finrank_dualSelmerSubspace_lagrangian_relax]
    decide
  · rw [finrank_dualSelmerSubspace_lagrangian_relax]
    decide
  · rw [finrank_selmerSubspace_lagrangian_relax]
    decide

/-- Concrete unconditional sharpness counterexample over `ZMod 3` (`r = 1`, `Q = {1}`): relaxing at
a redundant prime `q = 1` where `locDual` vanishes on `dualSelmerSubspace` leaves
`dualSelmerSubspace ≠ ⊥` and strictly inflates `finrank selmerSubspace = 2 = r + 1 > Q.card`
(`\label{thm:gwd-redundant-prime-counterexample}`). -/
theorem redundant_prime_fails_dual_killing_and_inflates_selmer :
    let L := activeCartanCond (ZMod 3) 2 ({0} : Finset (Fin 2))
    let Q : Finset (Fin 2) := {1}
    Module.finrank (ZMod 3) (selmerSubspace zmod3PoitouTateRankOne L) = 1 ∧
      Module.finrank (ZMod 3) (dualSelmerSubspace zmod3PoitouTateRankOne L) = 1 ∧
      (∀ ψ ∈ dualSelmerSubspace zmod3PoitouTateRankOne L,
        zmod3PoitouTateRankOne.locDual ψ 1 = 0) ∧
      dualSelmerSubspace zmod3PoitouTateRankOne (relaxAtFinset L Q) ≠ ⊥ ∧
      Module.finrank (ZMod 3) (selmerSubspace zmod3PoitouTateRankOne (relaxAtFinset L Q)) = 2 ∧
      Q.card <
        Module.finrank (ZMod 3) (selmerSubspace zmod3PoitouTateRankOne (relaxAtFinset L Q)) := by
  have hEq : zmod3PoitouTateRankOne = lagrangianPoitouTateComplex (ZMod 3) 2 := rfl
  rw [hEq]
  have hSel : Module.finrank (ZMod 3) (selmerSubspace (lagrangianPoitouTateComplex (ZMod 3) 2)
      (activeCartanCond (ZMod 3) 2 ({0} : Finset (Fin 2)))) = 1 := by
    rw [finrank_selmerSubspace_lagrangian_base]
    decide
  have hDual : Module.finrank (ZMod 3) (dualSelmerSubspace (lagrangianPoitouTateComplex (ZMod 3) 2)
      (activeCartanCond (ZMod 3) 2 ({0} : Finset (Fin 2)))) = 1 := by
    rw [finrank_dualSelmerSubspace_lagrangian_base]
    decide
  have hVanish : ∀ ψ ∈ dualSelmerSubspace (lagrangianPoitouTateComplex (ZMod 3) 2)
      (activeCartanCond (ZMod 3) 2 ({0} : Finset (Fin 2))),
      (lagrangianPoitouTateComplex (ZMod 3) 2).locDual ψ 1 = 0 := by
    intro ψ hψ
    have heq := dualSelmerSubspace_lagrangian_relax_eq (ZMod 3) 2 ({0} : Finset (Fin 2)) ∅
    rw [relaxAtFinset_empty, Finset.sdiff_empty] at heq
    rw [heq, mem_supportedSubspace_iff] at hψ
    simp [lagrangianPoitouTateComplex, hψ 1 (by decide)]
  have hCartan := isCartanLocalCond_activeCartanCond (ZMod 3) 2 ({0} : Finset (Fin 2)) 1
  have hMain := redundant_prime_fails_dual_killing_and_inflates_selmer_general
    (lagrangianPoitouTateComplex (ZMod 3) 2) (activeCartanCond (ZMod 3) 2 ({0} : Finset (Fin 2)))
    1 (le_refl 1) hSel hDual hCartan.1 hCartan.2 hVanish
  exact ⟨hSel, hDual, hVanish, hMain.1, hMain.2.1, hMain.2.2⟩

end FiniteFieldWitnesses

end ConcreteHyperbolicModel

end NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.GreenbergWilesDuality
