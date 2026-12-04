module

public import PaperLib.Algebra.Superalgebra.Supermatrix.GrassmannSuperfunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Holomorphic Berezin Superfunctions and Functorial Grassmann Evaluation

Functorial holomorphic Berezin superfunctions `HolomorphicSuperfunction N₀ M₁` with `N₀` complex
even coordinates and `M₁` odd Grassmann coordinates, evaluated over `ComplexGrassmannAlgebra K`
for any Grassmann rank `K : ℕ` via multivariable complex nilpotent Taylor expansion and ordered
odd monomials, under standard Lean axioms.

## Main declarations

- `PaperLib.Superalgebra.oddMonomial`: ordered exterior product of odd elements in
  `grassmannGrading K 1` indexed by `S : Finset (Fin M₁)`, with parity membership
  `oddMonomial_mem_grading`.
- `PaperLib.Superalgebra.evenOfScalar`: canonical scalar embedding `ℂ → ↥(grassmannGrading K 0)`.
- `PaperLib.Superalgebra.holomorphicEvenEval`: multivariable nilpotent complex Taylor evaluation
  of an entire function `f : (Fin N₀ → ℂ) → ℂ` on `z : Fin N₀ → ↥(grassmannGrading K 0)`, with
  `holomorphicEvenEval_mem_zero`, `holomorphicEvenEval_evenOfScalar`, and
  `grassmannBody_holomorphicEvenEval`.
- `PaperLib.Superalgebra.HolomorphicSuperfunction`: `@[ext]` structure of holomorphic Berezin
  superfunctions with `AddCommGroup` and `Module ℂ` instances, scalar lift `ofHolomorphic`,
  holomorphic multiplier `mulHolomorphic`, functorial evaluation `eval`, and non-vacuity
  witness.
-/

public section

noncomputable section

open scoped BigOperators ContDiff ExteriorAlgebra
open Superalgebra

namespace PaperLib.Superalgebra

/-! ### 1. Ordered odd monomials and multivariable complex nilpotent Taylor evaluation -/

/-- Canonical embedding of a complex scalar `c : ℂ` as an even element in
`↥(grassmannGrading K 0)`. -/
def evenOfScalar (K : ℕ) (c : ℂ) : ↥(grassmannGrading K 0) :=
  ⟨algebraMap ℂ (ComplexGrassmannAlgebra K) c,
    by simpa using SetLike.algebraMap_mem_graded (grassmannGrading K) c⟩

/-- Definitional unfolding of `evenOfScalar`. -/
theorem evenOfScalar_def (K : ℕ) (c : ℂ) :
    evenOfScalar K c = ⟨algebraMap ℂ (ComplexGrassmannAlgebra K) c,
      by simpa using SetLike.algebraMap_mem_graded (grassmannGrading K) c⟩ := by rfl

@[simp]
theorem coe_evenOfScalar (K : ℕ) (c : ℂ) :
    (evenOfScalar K c : ComplexGrassmannAlgebra K) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) c := by rfl

theorem grassmannBody_evenOfScalar (K : ℕ) (c : ℂ) :
    grassmannBody K (evenOfScalar K c : ComplexGrassmannAlgebra K) = c :=
  AlgHom.commutes (grassmannBody K) c

theorem grassmannSoul_evenOfScalar (K : ℕ) (c : ℂ) :
    grassmannSoul K (evenOfScalar K c : ComplexGrassmannAlgebra K) = 0 :=
  grassmannSoul_algebraMap K c

/-- Ordered product in `ComplexGrassmannAlgebra K` of odd elements `θ j` for `j ∈ S` sorted in
increasing order of `Fin M₁`. -/
def oddMonomial {K M₁ : ℕ} (θ : Fin M₁ → ↥(grassmannGrading K 1))
    (S : Finset (Fin M₁)) : ComplexGrassmannAlgebra K :=
  ((S.sort (· ≤ ·)).map fun j ↦ (θ j : ComplexGrassmannAlgebra K)).prod

/-- Definitional unfolding of `oddMonomial`. -/
theorem oddMonomial_def {K M₁ : ℕ} (θ : Fin M₁ → ↥(grassmannGrading K 1))
    (S : Finset (Fin M₁)) :
    oddMonomial θ S = ((S.sort (· ≤ ·)).map fun j ↦ (θ j : ComplexGrassmannAlgebra K)).prod := by
  rfl

@[simp]
theorem oddMonomial_empty {K M₁ : ℕ} (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    oddMonomial θ ∅ = 1 := by simp [oddMonomial_def]

@[simp]
theorem oddMonomial_singleton {K M₁ : ℕ} (θ : Fin M₁ → ↥(grassmannGrading K 1))
    (j : Fin M₁) :
    oddMonomial θ {j} = (θ j : ComplexGrassmannAlgebra K) := by simp [oddMonomial_def]

private lemma list_odd_prod_mem_grading {K : ℕ} :
    ∀ (L : List (ComplexGrassmannAlgebra K)),
      (∀ x ∈ L, x ∈ grassmannGrading K 1) →
      L.prod ∈ grassmannGrading K (L.length : ZMod 2)
  | [], _ => by simpa using SetLike.one_mem_graded (grassmannGrading K)
  | x :: L, hL => by
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (L.length : ZMod 2)]
    exact SetLike.mul_mem_graded (hL x List.mem_cons_self)
      (list_odd_prod_mem_grading L fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

/-- `oddMonomial θ S` lies in `grassmannGrading K (S.card : ZMod 2)`. -/
theorem oddMonomial_mem_grading {K M₁ : ℕ} (θ : Fin M₁ → ↥(grassmannGrading K 1))
    (S : Finset (Fin M₁)) :
    oddMonomial θ S ∈ grassmannGrading K (S.card : ZMod 2) := by
  rw [oddMonomial_def]
  have hlen : ((S.sort (· ≤ ·)).map fun j ↦ (θ j : ComplexGrassmannAlgebra K)).length = S.card := by
    rw [List.length_map, Finset.length_sort]
  rw [← hlen]
  refine list_odd_prod_mem_grading _ fun x hx ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact (θ j).2

/-- Every nonempty `oddMonomial` has vanishing scalar body whenever each `θ j` has vanishing
scalar body. -/
theorem grassmannBody_oddMonomial_of_nonempty {K M₁ : ℕ}
    (θ : Fin M₁ → ↥(grassmannGrading K 1))
    (hbody : ∀ j : Fin M₁, grassmannBody K (θ j : ComplexGrassmannAlgebra K) = 0)
    {S : Finset (Fin M₁)} (hS : S.Nonempty) :
    grassmannBody K (oddMonomial θ S) = 0 := by
  rw [oddMonomial_def, map_list_prod]
  obtain ⟨j₀, hj₀⟩ := hS
  let jh : Fin M₁ := (S.sort (· ≤ ·)).head (List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hj₀))
  refine List.prod_eq_zero (List.mem_map.mpr ⟨(θ jh : ComplexGrassmannAlgebra K), ?_, hbody jh⟩)
  exact List.mem_map.mpr ⟨jh, List.head_mem _, rfl⟩

/-- Multivariable complex nilpotent Taylor evaluation of `f : (Fin N₀ → ℂ) → ℂ` on an even
Grassmann tuple `z : Fin N₀ → ↥(grassmannGrading K 0)`. -/
def holomorphicEvenEval {N₀ : ℕ} (K : ℕ) (f : (Fin N₀ → ℂ) → ℂ)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K :=
  ∑ n ∈ Finset.range (K + 1), (n.factorial : ℂ)⁻¹ •
    ∑ α : Fin n → Fin N₀,
      (iteratedFDeriv ℂ n f
        (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K))
        (fun r ↦ Pi.single (α r) 1)) •
        (List.ofFn fun r : Fin n ↦ grassmannSoul K (z (α r) : ComplexGrassmannAlgebra K)).prod

/-- Definitional unfolding of `holomorphicEvenEval`. -/
theorem holomorphicEvenEval_def {N₀ : ℕ} (K : ℕ) (f : (Fin N₀ → ℂ) → ℂ)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K f z =
      ∑ n ∈ Finset.range (K + 1), (n.factorial : ℂ)⁻¹ •
        ∑ α : Fin n → Fin N₀,
          (iteratedFDeriv ℂ n f
            (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K))
            (fun r ↦ Pi.single (α r) 1)) •
            (List.ofFn fun r : Fin n ↦
              grassmannSoul K (z (α r) : ComplexGrassmannAlgebra K)).prod := by rfl

private lemma list_even_prod_mem_zero {K : ℕ} :
    ∀ (L : List (ComplexGrassmannAlgebra K)),
      (∀ x ∈ L, x ∈ grassmannGrading K 0) → L.prod ∈ grassmannGrading K 0
  | [], _ => by simpa using SetLike.one_mem_graded (grassmannGrading K)
  | x :: L, hL => by
    rw [List.prod_cons]
    simpa using SetLike.mul_mem_graded (hL x List.mem_cons_self)
      (list_even_prod_mem_zero L fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

/-- `holomorphicEvenEval K f z` lies in the even part `grassmannGrading K 0`. -/
theorem holomorphicEvenEval_mem_zero {N₀ : ℕ} (K : ℕ) (f : (Fin N₀ → ℂ) → ℂ)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K f z ∈ grassmannGrading K 0 := by
  rw [holomorphicEvenEval_def]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ _ (list_even_prod_mem_zero _ fun x hx ↦ ?_))
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
  exact grassmannSoul_mem_zero (z (α r)).2

/-- On pure scalar arguments `evenOfScalar K (z₀ i)`, `holomorphicEvenEval` agrees with scalar
evaluation `f z₀`. -/
@[simp]
theorem holomorphicEvenEval_evenOfScalar {N₀ : ℕ} (K : ℕ) (f : (Fin N₀ → ℂ) → ℂ)
    (z₀ : Fin N₀ → ℂ) :
    holomorphicEvenEval K f (fun i ↦ evenOfScalar K (z₀ i)) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (f z₀) := by
  rw [holomorphicEvenEval_def, Finset.sum_eq_single 0]
  · simp [Finset.univ_unique, iteratedFDeriv_zero_apply, Algebra.algebraMap_eq_smul_one]
  · intro n _ hn0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    suffices hsum : ∑ α : Fin (m + 1) → Fin N₀,
        (iteratedFDeriv ℂ (m + 1) f
          (fun i ↦ grassmannBody K (evenOfScalar K (z₀ i) : ComplexGrassmannAlgebra K))
          (fun r ↦ Pi.single (α r) 1)) •
          (List.ofFn fun r : Fin (m + 1) ↦
            grassmannSoul K (evenOfScalar K (z₀ (α r)) : ComplexGrassmannAlgebra K)).prod = 0 by
      rw [hsum, smul_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hp : (List.ofFn fun r : Fin (m + 1) ↦
        grassmannSoul K (evenOfScalar K (z₀ (α r)) : ComplexGrassmannAlgebra K)).prod = 0 := by
      refine List.prod_eq_zero (List.mem_ofFn.mpr ⟨0, ?_⟩)
      exact grassmannSoul_evenOfScalar K (z₀ (α 0))
    rw [hp, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h

/-- Scalar body of `holomorphicEvenEval K f z` equals `f` evaluated at the body of `z`. -/
theorem grassmannBody_holomorphicEvenEval {N₀ : ℕ} (K : ℕ) (f : (Fin N₀ → ℂ) → ℂ)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    grassmannBody K (holomorphicEvenEval K f z) =
      f (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K)) := by
  rw [holomorphicEvenEval_def, map_sum, Finset.sum_eq_single 0]
  · simp [Finset.univ_unique, iteratedFDeriv_zero_apply]
  · intro n _ hn0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro α _
    rw [map_smul, map_list_prod]
    have hp : ((List.ofFn fun r : Fin (m + 1) ↦
        grassmannSoul K (z (α r) : ComplexGrassmannAlgebra K)).map (grassmannBody K)).prod = 0 := by
      refine List.prod_eq_zero (List.mem_map.mpr ⟨grassmannSoul K (z (α 0)),
        List.mem_ofFn.mpr ⟨0, rfl⟩, grassmannBody_soul K _⟩)
    rw [hp, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h

/-- Constant function evaluation under `holomorphicEvenEval`. -/
@[simp]
theorem holomorphicEvenEval_const {N₀ : ℕ} (K : ℕ) (c : ℂ)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K (fun _ ↦ c) z = algebraMap ℂ (ComplexGrassmannAlgebra K) c := by
  rw [holomorphicEvenEval_def, Finset.sum_eq_single 0]
  · simp [Finset.univ_unique, iteratedFDeriv_zero_apply, Algebra.algebraMap_eq_smul_one]
  · intro n _ hn0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    suffices h : ∑ α : Fin (m + 1) → Fin N₀,
        (iteratedFDeriv ℂ (m + 1) (fun _ : Fin N₀ → ℂ ↦ c)
          (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K))
          (fun r ↦ Pi.single (α r) 1)) •
          (List.ofFn fun r : Fin (m + 1) ↦
            grassmannSoul K (z (α r) : ComplexGrassmannAlgebra K)).prod = 0 by
      rw [h, smul_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simp
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h

@[simp]
theorem holomorphicEvenEval_zero_fn {N₀ : ℕ} (K : ℕ)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K (0 : (Fin N₀ → ℂ) → ℂ) z = 0 := by
  change holomorphicEvenEval K (fun _ ↦ (0 : ℂ)) z = 0
  simp

/-- Additivity of `holomorphicEvenEval` for complex-smooth entire functions. -/
theorem holomorphicEvenEval_add {N₀ : ℕ} (K : ℕ) {f g : (Fin N₀ → ℂ) → ℂ}
    (hf : ContDiff ℂ ∞ f) (hg : ContDiff ℂ ∞ g)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K (f + g) z =
      holomorphicEvenEval K f z + holomorphicEvenEval K g z := by
  rw [holomorphicEvenEval_def, holomorphicEvenEval_def, holomorphicEvenEval_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun α _ ↦ ?_)
  have hcf : ContDiffAt ℂ n f (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K)) :=
    hf.contDiffAt.of_le (by simp)
  have hcg : ContDiffAt ℂ n g (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K)) :=
    hg.contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_add_apply hcf hcg]
  simp [add_smul]

/-- Scalar-multiple linearity of `holomorphicEvenEval` for complex-smooth entire functions. -/
theorem holomorphicEvenEval_smul {N₀ : ℕ} (K : ℕ) (c : ℂ) {f : (Fin N₀ → ℂ) → ℂ}
    (hf : ContDiff ℂ ∞ f) (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K (c • f) z = c • holomorphicEvenEval K f z := by
  rw [holomorphicEvenEval_def, holomorphicEvenEval_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_comm c (n.factorial : ℂ)⁻¹]
  refine congrArg ((n.factorial : ℂ)⁻¹ • ·) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcf : ContDiffAt ℂ n f (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K)) :=
    hf.contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply hcf]
  simp [mul_smul]

/-! ### 2. Bundled holomorphic Berezin superfunctions -/

/-- A holomorphic Berezin superfunction in `N₀` even complex variables and `M₁` odd Grassmann
variables, represented by complex-smooth entire coefficient functions
`coeff S : (Fin N₀ → ℂ) → ℂ`. -/
@[ext]
structure HolomorphicSuperfunction (N₀ M₁ : ℕ) where
  /-- Entire coefficient functions indexed by odd-coordinate subsets `S : Finset (Fin M₁)`. -/
  coeff : Finset (Fin M₁) → ((Fin N₀ → ℂ) → ℂ)
  /-- Every coordinate coefficient function is globally `ContDiff ℂ ∞`. -/
  contDiff_coeff : ∀ S : Finset (Fin M₁), ContDiff ℂ ∞ (coeff S)

namespace HolomorphicSuperfunction

section AlgebraAPI

variable {N₀ M₁ : ℕ}

instance instZero : Zero (HolomorphicSuperfunction N₀ M₁) :=
  ⟨⟨0, fun _ ↦ contDiff_const⟩⟩

instance instInhabited : Inhabited (HolomorphicSuperfunction N₀ M₁) := ⟨0⟩

instance instOne : One (HolomorphicSuperfunction N₀ M₁) :=
  ⟨⟨fun S ↦ if S = ∅ then fun _ ↦ 1 else 0,
    fun S ↦ by split_ifs <;> exact contDiff_const⟩⟩

instance instAdd : Add (HolomorphicSuperfunction N₀ M₁) :=
  ⟨fun F G ↦ ⟨fun S ↦ F.coeff S + G.coeff S,
    fun S ↦ (F.contDiff_coeff S).add (G.contDiff_coeff S)⟩⟩

instance instNeg : Neg (HolomorphicSuperfunction N₀ M₁) :=
  ⟨fun F ↦ ⟨fun S ↦ -F.coeff S, fun S ↦ (F.contDiff_coeff S).neg⟩⟩

instance instSub : Sub (HolomorphicSuperfunction N₀ M₁) :=
  ⟨fun F G ↦ ⟨fun S ↦ F.coeff S - G.coeff S,
    fun S ↦ (F.contDiff_coeff S).sub (G.contDiff_coeff S)⟩⟩

instance instSMulNat : SMul ℕ (HolomorphicSuperfunction N₀ M₁) :=
  ⟨fun n F ↦ ⟨fun S ↦ (n : ℂ) • F.coeff S,
    fun S ↦ (F.contDiff_coeff S).const_smul (n : ℂ)⟩⟩

instance instSMulInt : SMul ℤ (HolomorphicSuperfunction N₀ M₁) :=
  ⟨fun k F ↦ ⟨fun S ↦ (k : ℂ) • F.coeff S,
    fun S ↦ (F.contDiff_coeff S).const_smul (k : ℂ)⟩⟩

instance instSMulComplex : SMul ℂ (HolomorphicSuperfunction N₀ M₁) :=
  ⟨fun c F ↦ ⟨fun S ↦ c • F.coeff S, fun S ↦ (F.contDiff_coeff S).const_smul c⟩⟩

@[simp] theorem zero_coeff (S : Finset (Fin M₁)) :
    (0 : HolomorphicSuperfunction N₀ M₁).coeff S = 0 := by rfl

theorem one_coeff (S : Finset (Fin M₁)) :
    (1 : HolomorphicSuperfunction N₀ M₁).coeff S =
      if S = ∅ then (fun _ : Fin N₀ → ℂ ↦ (1 : ℂ)) else 0 := by rfl

@[simp] theorem add_coeff (F G : HolomorphicSuperfunction N₀ M₁) (S : Finset (Fin M₁)) :
    (F + G).coeff S = F.coeff S + G.coeff S := by rfl

@[simp] theorem neg_coeff (F : HolomorphicSuperfunction N₀ M₁) (S : Finset (Fin M₁)) :
    (-F).coeff S = -F.coeff S := by rfl

@[simp] theorem sub_coeff (F G : HolomorphicSuperfunction N₀ M₁) (S : Finset (Fin M₁)) :
    (F - G).coeff S = F.coeff S - G.coeff S := by rfl

@[simp] theorem nsmul_coeff (n : ℕ) (F : HolomorphicSuperfunction N₀ M₁)
    (S : Finset (Fin M₁)) :
    (n • F).coeff S = (n : ℂ) • F.coeff S := by rfl

@[simp] theorem zsmul_coeff (k : ℤ) (F : HolomorphicSuperfunction N₀ M₁)
    (S : Finset (Fin M₁)) :
    (k • F).coeff S = (k : ℂ) • F.coeff S := by rfl

@[simp] theorem smul_coeff (c : ℂ) (F : HolomorphicSuperfunction N₀ M₁)
    (S : Finset (Fin M₁)) :
    (c • F).coeff S = c • F.coeff S := by rfl

instance instAddCommGroup : AddCommGroup (HolomorphicSuperfunction N₀ M₁) where
  add_assoc F G H := by ext S x; simp [add_assoc]
  zero_add F := by ext S x; simp
  add_zero F := by ext S x; simp
  nsmul := (· • ·)
  nsmul_zero F := by ext S x; simp
  nsmul_succ n F := by ext S x; simp; ring
  sub_eq_add_neg F G := by ext S x; simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' F := by ext S x; simp
  zsmul_succ' n F := by ext S x; simp; ring
  zsmul_neg' n F := by ext S x; simp; ring
  neg_add_cancel F := by ext S x; simp
  add_comm F G := by ext S x; simp [add_comm]

instance instModuleComplex : Module ℂ (HolomorphicSuperfunction N₀ M₁) where
  one_smul F := by ext S x; simp
  mul_smul c₁ c₂ F := by ext S x; simp [mul_assoc]
  smul_zero c := by ext S x; simp
  smul_add c F G := by ext S x; simp [mul_add]
  add_smul c₁ c₂ F := by ext S x; simp [add_mul]
  zero_smul F := by ext S x; simp

/-- Lift a purely bosonic entire function `f : (Fin N₀ → ℂ) → ℂ` to a
`HolomorphicSuperfunction N₀ M₁` supported on `S = ∅`. -/
def ofHolomorphic (f : (Fin N₀ → ℂ) → ℂ) (hf : ContDiff ℂ ∞ f) :
    HolomorphicSuperfunction N₀ M₁ where
  coeff S := if S = ∅ then f else 0
  contDiff_coeff S := by split_ifs; exacts [hf, contDiff_const]

theorem ofHolomorphic_coeff (f : (Fin N₀ → ℂ) → ℂ) (hf : ContDiff ℂ ∞ f)
    (S : Finset (Fin M₁)) :
    (ofHolomorphic (M₁ := M₁) f hf).coeff S = if S = ∅ then f else 0 := by rfl

/-- Multiply every Grassmann coordinate of `F` by an entire scalar function `g`. -/
def mulHolomorphic (g : (Fin N₀ → ℂ) → ℂ) (hg : ContDiff ℂ ∞ g)
    (F : HolomorphicSuperfunction N₀ M₁) : HolomorphicSuperfunction N₀ M₁ where
  coeff S z := g z * F.coeff S z
  contDiff_coeff S := hg.mul (F.contDiff_coeff S)

@[simp]
theorem mulHolomorphic_coeff (g : (Fin N₀ → ℂ) → ℂ) (hg : ContDiff ℂ ∞ g)
    (F : HolomorphicSuperfunction N₀ M₁) (S : Finset (Fin M₁)) (z : Fin N₀ → ℂ) :
    (F.mulHolomorphic g hg).coeff S z = g z * F.coeff S z := by rfl

/-- Functorial evaluation of `F : HolomorphicSuperfunction N₀ M₁` at even coordinates
`z : Fin N₀ → ↥(grassmannGrading K 0)` and odd coordinates
`θ : Fin M₁ → ↥(grassmannGrading K 1)` in `ComplexGrassmannAlgebra K`. -/
def eval (F : HolomorphicSuperfunction N₀ M₁) (K : ℕ)
    (z : Fin N₀ → ↥(grassmannGrading K 0))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) : ComplexGrassmannAlgebra K :=
  ∑ S : Finset (Fin M₁), holomorphicEvenEval K (F.coeff S) z * oddMonomial θ S

/-- Definitional unfolding of `HolomorphicSuperfunction.eval`. -/
theorem eval_def (F : HolomorphicSuperfunction N₀ M₁) (K : ℕ)
    (z : Fin N₀ → ↥(grassmannGrading K 0))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    F.eval K z θ =
      ∑ S : Finset (Fin M₁), holomorphicEvenEval K (F.coeff S) z * oddMonomial θ S := by rfl

@[simp]
theorem eval_zero (K : ℕ) (z : Fin N₀ → ↥(grassmannGrading K 0))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    (0 : HolomorphicSuperfunction N₀ M₁).eval K z θ = 0 := by
  simp [eval_def]

@[simp]
theorem eval_one (K : ℕ) (z : Fin N₀ → ↥(grassmannGrading K 0))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    (1 : HolomorphicSuperfunction N₀ M₁).eval K z θ = 1 := by
  rw [eval_def, Finset.sum_eq_single ∅]
  · simp [one_coeff]
  · intro S _ hS; simp [one_coeff, hS]
  · intro h; exact absurd (Finset.mem_univ ∅) h

@[simp]
theorem eval_ofHolomorphic (f : (Fin N₀ → ℂ) → ℂ) (hf : ContDiff ℂ ∞ f) (K : ℕ)
    (z : Fin N₀ → ↥(grassmannGrading K 0))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    (ofHolomorphic (M₁ := M₁) f hf).eval K z θ = holomorphicEvenEval K f z := by
  rw [eval_def, Finset.sum_eq_single ∅]
  · simp [ofHolomorphic_coeff]
  · intro S _ hS; simp [ofHolomorphic_coeff, hS]
  · intro h; exact absurd (Finset.mem_univ ∅) h

theorem eval_add (F G : HolomorphicSuperfunction N₀ M₁) (K : ℕ)
    (z : Fin N₀ → ↥(grassmannGrading K 0))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    (F + G).eval K z θ = F.eval K z θ + G.eval K z θ := by
  rw [eval_def, eval_def, eval_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [add_coeff, holomorphicEvenEval_add K (F.contDiff_coeff S) (G.contDiff_coeff S),
    add_mul]

theorem eval_smul (c : ℂ) (F : HolomorphicSuperfunction N₀ M₁) (K : ℕ)
    (z : Fin N₀ → ↥(grassmannGrading K 0))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    (c • F).eval K z θ = c • F.eval K z θ := by
  rw [eval_def, eval_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_coeff, holomorphicEvenEval_smul K c (F.contDiff_coeff S), smul_mul_assoc]

/-- Evaluation of `F` on pure scalar even coordinates `evenOfScalar K (z₀ i)`. -/
theorem eval_evenOfScalar (F : HolomorphicSuperfunction N₀ M₁) (K : ℕ)
    (z₀ : Fin N₀ → ℂ) (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    F.eval K (fun i ↦ evenOfScalar K (z₀ i)) θ =
      ∑ S : Finset (Fin M₁), (F.coeff S z₀) • oddMonomial θ S := by
  rw [eval_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [holomorphicEvenEval_evenOfScalar, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end AlgebraAPI

end HolomorphicSuperfunction

/-- Non-vacuity witness at `K = 1`, `N₀ = 1`: evaluating the affine holomorphic function
`z ↦ 2 + 3 * z 0` at `1 + θ_0^* θ_0` yields `5 + 3 θ_0^* θ_0`. -/
private theorem holomorphicEvenEval_linear_fin_one_witness :
    let u : ComplexGrassmannAlgebra 1 := grassmannConjGen 1 0 * grassmannGen 1 0
    let x : ↥(grassmannGrading 1 0) :=
      ⟨1 + u, Submodule.add_mem _ (SetLike.one_mem_graded _)
        (by
          have h11 : (1 + 1 : ZMod 2) = 0 := rfl
          rw [← h11]
          exact SetLike.mul_mem_graded (grassmannConjGen_mem_one 1 0) (grassmannGen_mem_one 1 0))⟩
    holomorphicEvenEval 1 (fun z : Fin 1 → ℂ ↦ 2 + 3 * z 0) (fun _ ↦ x) =
      algebraMap ℂ (ComplexGrassmannAlgebra 1) 5 + (3 : ℂ) • u := by
  intro u x
  have hbody : grassmannBody 1 (x : ComplexGrassmannAlgebra 1) = 1 := by
    change grassmannBody 1 (1 + grassmannConjGen 1 0 * grassmannGen 1 0) = 1
    rw [map_add, map_one, map_mul, grassmannBody_conjGen, zero_mul, add_zero]
  have hsoul : grassmannSoul 1 (x : ComplexGrassmannAlgebra 1) = u := by
    rw [grassmannSoul_def, hbody, map_one]
    change (1 + u) - 1 = u
    abel
  rw [holomorphicEvenEval_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Finset.univ_unique,
    Finset.sum_singleton, iteratedFDeriv_zero_apply, List.ofFn_zero, List.prod_nil, hbody, hsoul,
    mul_one, Nat.factorial_one, List.ofFn_succ, List.prod_cons]
  have hd1 : iteratedFDeriv ℂ 1 (fun z : Fin 1 → ℂ ↦ 2 + 3 * z 0) (fun _ ↦ 1)
      (fun _ ↦ Pi.single (0 : Fin 1) 1) = 3 := by
    rw [iteratedFDeriv_one_apply]
    let p0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    let L : (Fin 1 → ℂ) →L[ℂ] ℂ := (3 : ℂ) • p0
    have hfd : HasFDerivAt (fun z : Fin 1 → ℂ ↦ 2 + 3 * z 0) L (fun _ ↦ 1) := by
      simpa [L, p0] using HasFDerivAt.const_add (2 : ℂ)
        ((p0.hasFDerivAt (x := (fun _ : Fin 1 ↦ (1 : ℂ)))).const_smul (3 : ℂ))
    rw [hfd.fderiv]; simp [L, p0]
  have hfin : (default : Fin 1 → Fin 1) = fun _ ↦ 0 := funext fun i ↦ Fin.eq_zero _
  rw [hfin, hd1, Algebra.algebraMap_eq_smul_one]
  norm_num

end PaperLib.Superalgebra

end
