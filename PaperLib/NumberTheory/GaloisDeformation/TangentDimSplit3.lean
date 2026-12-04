module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rank-3 Fontaine–Laffaille Tangent Spaces at Split Places and CHT Formula
Develops local Fontaine–Laffaille deformation tangent spaces for rank-`3` Galois representations
at split or unramified places dividing `ℓ`, following Clozel–Harris–Taylor (2008, *Publ. Math.
IHÉS* **108**, §2.4.1) and Fontaine–Laffaille (1982, *Ann. Sci. École Norm. Sup.* (4) **15**,
547–608): distinct-weight rank-`3` Hodge filtrations (`9 * d`, `6 * d`, quotient `3 * d`), the
`2`-term Fontaine–Laffaille complex with `Ext² = 0` and uniform CHT formula `3 * d + finrank H⁰`,
constant framed tangent dimension `9 + 3 * d` and `DualNumber k` lifts, global polarized `U(3)`
virtual-dimension cancellation against real involutions, weight-collision drops, and `ZMod 5` / `ℚ`
ground evaluations at `d = 1` and `d = 2`.
-/

@[expose] public section

open Matrix Module

namespace NumberTheory.GaloisDeformation.TangentDimSplit3

private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro ⟨n, hn⟩
  match n with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
private theorem finRotate_symm_succ {m r : ℕ} (hr : r + 1 < m + 1) :
    (finRotate (m + 1)).symm ⟨r + 1, hr⟩ = ⟨r, (Nat.lt_of_succ_lt_succ hr).trans_le m.le_succ⟩ :=
  (finRotate (m + 1)).symm_apply_eq.mpr (finRotate_of_lt (Nat.lt_of_succ_lt_succ hr)).symm
private theorem prop_iff_of_finRotate_symm {d : ℕ} (hd : 1 ≤ d) {P : Fin d → Prop}
    (hstep : ∀ τ : Fin d, P τ ↔ P ((finRotate d).symm τ)) (τ₁ τ₂ : Fin d) : P τ₁ ↔ P τ₂ := by
  match d with
  | 0 => omega
  | m + 1 =>
    have hzero : ∀ (r : ℕ) (hr : r < m + 1), P ⟨r, hr⟩ ↔ P ⟨0, Nat.zero_lt_succ m⟩ := by
      intro r
      induction r with
      | zero => exact fun _ ↦ Iff.rfl
      | succ r ih =>
        intro hr
        have hcur := hstep ⟨r + 1, hr⟩
        rw [finRotate_symm_succ hr] at hcur
        exact hcur.trans (ih ((Nat.lt_of_succ_lt_succ hr).trans_le m.le_succ))
    exact (hzero τ₁.val τ₁.isLt).trans (hzero τ₂.val τ₂.isLt).symm
private theorem eq_const_of_finRotate_symm_ne_zero {d : ℕ} {α : Type*} (hd : 1 ≤ d)
    (f : Fin d → α) (hstep : ∀ τ : Fin d, τ ≠ ⟨0, hd⟩ → f τ = f ((finRotate d).symm τ))
    (τ : Fin d) : f τ = f ⟨0, hd⟩ := by
  match d with
  | 0 => omega
  | m + 1 =>
    have hval : ∀ (r : ℕ) (hr : r < m + 1), f ⟨r, hr⟩ = f ⟨0, Nat.zero_lt_succ m⟩ := by
      intro r
      induction r with
      | zero => exact fun _ ↦ rfl
      | succ r ih =>
        intro hr
        have hne : (⟨r + 1, hr⟩ : Fin (m + 1)) ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun heq ↦ by
          have hv : r + 1 = 0 := congrArg Fin.val heq
          omega
        have hcur := hstep ⟨r + 1, hr⟩ hne
        rw [finRotate_symm_succ hr] at hcur
        exact hcur.trans (ih ((Nat.lt_of_succ_lt_succ hr).trans_le m.le_succ))
    exact hval τ.val τ.isLt

/-! ### 1. Distinct-Weight Rank-3 Hodge Filtration on Adjoint Endomorphisms -/

/-- Strictly increasing rank-`3` Hodge–Tate weight triple `u 0 < u 1 < u 2`. -/
def IsStrictlyIncreasingTriple (u : Fin 3 → ℤ) : Prop := u 0 < u 1 ∧ u 1 < u 2
/-- Rank-`3` Hodge–Tate weight triple in the Fontaine–Laffaille range (`ell ≥ 5`). -/
def IsFontaineLaffailleTriple (ell : ℕ) (u : Fin 3 → ℤ) : Prop :=
  5 ≤ ell ∧ u 0 < u 1 ∧ u 1 < u 2 ∧ u 2 - u 0 ≤ (ell : ℤ) - 2
/-- Family of strictly increasing rank-`3` Hodge–Tate weights across `d` embeddings. -/
def IsDistinctWeightFamily {d : ℕ} (w : Fin d → Fin 3 → ℤ) : Prop :=
  ∀ τ : Fin d, IsStrictlyIncreasingTriple (w τ)
/-- Family of Fontaine–Laffaille rank-`3` Hodge–Tate weights across `d ≥ 1` embeddings. -/
def IsFontaineLaffailleFamily {d : ℕ} (ell : ℕ) (w : Fin d → Fin 3 → ℤ) : Prop :=
  1 ≤ d ∧ ∀ τ : Fin d, IsFontaineLaffailleTriple ell (w τ)
/-- Standard strictly increasing weight triple `(0, 1, 2)`. -/
def stdWeightTriple : Fin 3 → ℤ := ![0, 1, 2]
/-- Every Fontaine–Laffaille weight triple is strictly increasing. -/
theorem strictlyIncreasing_of_flTriple {ell : ℕ} {u : Fin 3 → ℤ}
    (hu : IsFontaineLaffailleTriple ell u) : IsStrictlyIncreasingTriple u := ⟨hu.2.1, hu.2.2.1⟩
/-- Every Fontaine–Laffaille weight family has distinct strictly increasing weights. -/
theorem distinctWeight_of_flFamily {d : ℕ} {ell : ℕ} {w : Fin d → Fin 3 → ℤ}
    (hw : IsFontaineLaffailleFamily ell w) : IsDistinctWeightFamily w :=
  fun τ ↦ strictlyIncreasing_of_flTriple (hw.2 τ)
/-- The standard weight triple `(0, 1, 2)` is strictly increasing. -/
theorem stdWeightTriple_strictlyIncreasing : IsStrictlyIncreasingTriple stdWeightTriple := by
  dsimp [IsStrictlyIncreasingTriple, stdWeightTriple]
  omega
/-- The standard weight triple `(0, 1, 2)` lies in the Fontaine–Laffaille range at `ell = 5`. -/
theorem stdWeightTriple_flTriple_five : IsFontaineLaffailleTriple 5 stdWeightTriple := by
  dsimp [IsFontaineLaffailleTriple, stdWeightTriple]
  omega
/-- Decreasing filtration step `Fil^r` on `Fin 3 → k` for covariant weights `u : Fin 3 → ℤ`. -/
def hodgeStepSubmodule (k : Type*) [CommRing k] (u : Fin 3 → ℤ) (r : ℤ) :
    Submodule k (Fin 3 → k) where
  carrier := {v | ∀ i : Fin 3, -u i < r → v i = 0}
  add_mem' {v₁ v₂} hv₁ hv₂ i hi := by
    change v₁ i + v₂ i = 0
    rw [hv₁ i hi, hv₂ i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv i hi := by
    change c * v i = 0
    rw [hv i hi, mul_zero]
/-- Membership in `hodgeStepSubmodule k u r`. -/
@[scoped simp]
theorem mem_hodgeStepSubmodule_iff {k : Type*} [CommRing k] {u : Fin 3 → ℤ} {r : ℤ}
    {v : Fin 3 → k} : v ∈ hodgeStepSubmodule k u r ↔ ∀ i : Fin 3, -u i < r → v i = 0 := Iff.rfl
/-- The Hodge filtration `hodgeStepSubmodule k u` is decreasing in `r`. -/
theorem hodgeStepSubmodule_antitone (k : Type*) [CommRing k] (u : Fin 3 → ℤ) {r₁ r₂ : ℤ}
    (hr : r₁ ≤ r₂) : hodgeStepSubmodule k u r₂ ≤ hodgeStepSubmodule k u r₁ :=
  fun _ hv i hi ↦ hv i (lt_of_lt_of_le hi hr)
/-- Weight-zero endomorphism filtration `Fil^0 End_k(M_0)` on `Matrix (Fin 3) (Fin 3) k`. -/
def filZeroWeightBlock (k : Type*) [CommRing k] (u : Fin 3 → ℤ) :
    Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | ∀ r : ℤ, ∀ v ∈ hodgeStepSubmodule k u r, X.mulVec v ∈ hodgeStepSubmodule k u r}
  add_mem' {X Y} hX hY r v hv := by
    rw [Matrix.add_mulVec]
    exact (hodgeStepSubmodule k u r).add_mem (hX r v hv) (hY r v hv)
  zero_mem' r _ _ := by
    rw [Matrix.zero_mulVec]
    exact (hodgeStepSubmodule k u r).zero_mem
  smul_mem' c {X} hX r v hv := by
    rw [Matrix.smul_mulVec]
    exact (hodgeStepSubmodule k u r).smul_mem c (hX r v hv)
/-- Membership in `filZeroWeightBlock k u`. -/
@[scoped simp]
theorem mem_filZeroWeightBlock_iff {k : Type*} [CommRing k] {u : Fin 3 → ℤ}
    {X : Matrix (Fin 3) (Fin 3) k} : X ∈ filZeroWeightBlock k u ↔
      ∀ r : ℤ, ∀ v ∈ hodgeStepSubmodule k u r, X.mulVec v ∈ hodgeStepSubmodule k u r := Iff.rfl
/-- Entrywise characterization: `X ∈ filZeroWeightBlock k u ↔ ∀ i j, u j < u i → X i j = 0`. -/
theorem mem_filZeroWeightBlock_entry_iff {k : Type*} [CommRing k] {u : Fin 3 → ℤ}
    {X : Matrix (Fin 3) (Fin 3) k} :
    X ∈ filZeroWeightBlock k u ↔ ∀ i j : Fin 3, u j < u i → X i j = 0 := by
  refine ⟨fun hX i j hij ↦ ?_, fun hentry r v hv i hi ↦ ?_⟩
  · let ej : Fin 3 → k := Pi.single j 1
    have hej : ej ∈ hodgeStepSubmodule k u (-u j) := fun m hm ↦
      Pi.single_eq_of_ne (fun hmj ↦ by
        rw [hmj] at hm
        omega) 1
    simpa [ej, Matrix.mulVec_single_one] using hX (-u j) ej hej i (by omega)
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hterm : ∀ j : Fin 3, X i j * v j = 0 := fun j ↦ by
      by_cases hij : u j < u i
      · rw [hentry i j hij, zero_mul]
      · rw [hv j (by omega), mul_zero]
    rw [hterm 0, hterm 1, hterm 2, add_zero, add_zero]
/-- Upper-triangular Borel submodule of `Matrix (Fin 3) (Fin 3) k` (`j < i → X i j = 0`). -/
def upperTriSubmodule (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | ∀ i j : Fin 3, j < i → X i j = 0}
  add_mem' {X Y} hX hY i j hij := by
    change X i j + Y i j = 0
    rw [hX i j hij, hY i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX i j hij := by
    change c * X i j = 0
    rw [hX i j hij, mul_zero]
/-- Membership in `upperTriSubmodule k`. -/
@[scoped simp]
theorem mem_upperTriSubmodule_iff {k : Type*} [CommRing k] {X : Matrix (Fin 3) (Fin 3) k} :
    X ∈ upperTriSubmodule k ↔ ∀ i j : Fin 3, j < i → X i j = 0 := Iff.rfl
private theorem strictInc_lt_iff {u : Fin 3 → ℤ} (hu : IsStrictlyIncreasingTriple u) :
    ∀ i j : Fin 3, u j < u i ↔ j < i := by
  have h01 : u 0 < u 1 := hu.1
  have h12 : u 1 < u 2 := hu.2
  exact fin3_all (fin3_all (by omega) (by omega) (by omega))
    (fin3_all (by omega) (by omega) (by omega)) (fin3_all (by omega) (by omega) (by omega))
/-- For strictly increasing weights `u`, `filZeroWeightBlock k u = upperTriSubmodule k`. -/
theorem filZeroWeightBlock_eq_upperTri (k : Type*) [CommRing k] {u : Fin 3 → ℤ}
    (hu : IsStrictlyIncreasingTriple u) : filZeroWeightBlock k u = upperTriSubmodule k := by
  ext X
  rw [mem_filZeroWeightBlock_entry_iff, mem_upperTriSubmodule_iff]
  exact ⟨fun h i j hij ↦ h i j ((strictInc_lt_iff hu i j).mpr hij),
    fun h i j hij ↦ h i j ((strictInc_lt_iff hu i j).mp hij)⟩
/-- Weight-zero adjoint endomorphism filtration `Fil^0 End(M_0)` across `d` embeddings. -/
def filZeroEndSubmodule (k : Type*) [CommRing k] {d : ℕ} (w : Fin d → Fin 3 → ℤ) :
    Submodule k (Fin d → Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | ∀ τ : Fin d, X τ ∈ filZeroWeightBlock k (w τ)}
  add_mem' hX hY τ := (filZeroWeightBlock k (w τ)).add_mem (hX τ) (hY τ)
  zero_mem' τ := (filZeroWeightBlock k (w τ)).zero_mem
  smul_mem' c _ hX τ := (filZeroWeightBlock k (w τ)).smul_mem c (hX τ)
/-- Membership in `filZeroEndSubmodule k w`. -/
@[scoped simp]
theorem mem_filZeroEndSubmodule_iff {k : Type*} [CommRing k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} {X : Fin d → Matrix (Fin 3) (Fin 3) k} :
    X ∈ filZeroEndSubmodule k w ↔ ∀ τ : Fin d, X τ ∈ filZeroWeightBlock k (w τ) := Iff.rfl
/-- Under `IsDistinctWeightFamily w`, `Fil^0 End(M_0)` is blockwise upper-triangular. -/
theorem mem_filZeroEndSubmodule_iff_upperTri {k : Type*} [CommRing k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w)
    {X : Fin d → Matrix (Fin 3) (Fin 3) k} :
    X ∈ filZeroEndSubmodule k w ↔ ∀ τ : Fin d, ∀ i j : Fin 3, j < i → X τ i j = 0 := by
  rw [mem_filZeroEndSubmodule_iff]
  refine ⟨fun hX τ ↦ ?_, fun hX τ ↦ ?_⟩
  · have hτ : X τ ∈ filZeroWeightBlock k (w τ) := hX τ
    rwa [filZeroWeightBlock_eq_upperTri k (hw τ), mem_upperTriSubmodule_iff] at hτ
  · rw [filZeroWeightBlock_eq_upperTri k (hw τ), mem_upperTriSubmodule_iff]
    exact hX τ
private theorem finrank_filZeroEnd_eq_sum {k : Type*} [Field k] {d : ℕ}
    (w : Fin d → Fin 3 → ℤ) : Module.finrank k (filZeroEndSubmodule k w) =
      ∑ τ : Fin d, Module.finrank k (filZeroWeightBlock k (w τ)) := by
  let e : filZeroEndSubmodule k w ≃ₗ[k] ((τ : Fin d) → filZeroWeightBlock k (w τ)) :=
    { toFun := fun X τ ↦ ⟨X.1 τ, X.2 τ⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun τ ↦ (f τ).1, fun τ ↦ (f τ).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype k]
/-- Coordinate `k`-linear isomorphism between `upperTriSubmodule k` and `Fin 6 → k`. -/
def upperTriCoordsEquiv (k : Type*) [CommRing k] : upperTriSubmodule k ≃ₗ[k] (Fin 6 → k) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 0 2, X.1 1 1, X.1 1 2, X.1 2 2]
  map_add' _ _ := by
    ext ⟨n, hn⟩
    match n with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  map_smul' _ _ := by
    ext ⟨n, hn⟩
    match n with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  invFun c :=
    ⟨Matrix.of ![![c 0, c 1, c 2], ![0, c 3, c 4], ![0, 0, c 5]], by
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rw [Fin.lt_def] at hij
      dsimp only at hij
      match i, j with
      | 1, 0 | 2, 0 | 2, 1 => rfl
      | 0, _ | 1, 1 | 1, 2 | 2, 2 => omega⟩
  left_inv X := by
    apply Subtype.ext
    ext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 2 => rfl
    | 1, 0 => exact (X.2 1 0 (by decide)).symm
    | 2, 0 => exact (X.2 2 0 (by decide)).symm
    | 2, 1 => exact (X.2 2 1 (by decide)).symm
  right_inv _ := by
    ext ⟨n, hn⟩
    match n with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
/-- Bijectivity of `upperTriCoordsEquiv k`. -/
theorem upperTriCoordsEquiv_bijective (k : Type*) [CommRing k] :
    Function.Bijective (upperTriCoordsEquiv k) := (upperTriCoordsEquiv k).bijective
/-- Strictly lower-triangular projection across `d` embeddings extracting `(1,0), (2,0), (2,1)`. -/
def strictLowerProjEnd (k : Type*) [CommRing k] (d : ℕ) :
    (Fin d → Matrix (Fin 3) (Fin 3) k) →ₗ[k] (Fin d → Fin 3 → k) where
  toFun X τ := ![X τ 1 0, X τ 2 0, X τ 2 1]
  map_add' _ _ := by
    ext τ ⟨n, hn⟩
    match n with | 0 | 1 | 2 => rfl
  map_smul' _ _ := by
    ext τ ⟨n, hn⟩
    match n with | 0 | 1 | 2 => rfl
/-- Kernel of `strictLowerProjEnd k d` equals `filZeroEndSubmodule k w` under distinct weights. -/
theorem ker_strictLowerProjEnd_eq {k : Type*} [CommRing k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w) :
    LinearMap.ker (strictLowerProjEnd k d) = filZeroEndSubmodule k w := by
  ext X
  rw [LinearMap.mem_ker, mem_filZeroEndSubmodule_iff_upperTri hw]
  refine ⟨fun hker τ ↦ ?_, fun hup ↦ funext fun τ ↦ funext (fin3_all
    (hup τ 1 0 (by decide)) (hup τ 2 0 (by decide)) (hup τ 2 1 (by decide)))⟩
  have hτ := congrFun hker τ
  exact fin3_all (fin3_all (by omega) (by omega) (by omega))
    (fin3_all (fun _ ↦ congrFun hτ 0) (by omega) (by omega))
    (fin3_all (fun _ ↦ congrFun hτ 1) (fun _ ↦ congrFun hτ 2) (by omega))
/-- Surjectivity of `strictLowerProjEnd k d` onto `Fin d → Fin 3 → k`. -/
theorem strictLowerProjEnd_surjective (k : Type*) [CommRing k] (d : ℕ) :
    Function.Surjective (strictLowerProjEnd k d) := fun c ↦
  ⟨fun τ ↦ Matrix.of ![![0, 0, 0], ![c τ 0, 0, 0], ![c τ 1, c τ 2, 0]],
    funext fun _ ↦ funext (fin3_all rfl rfl rfl)⟩
/-- Canonical `k`-linear isomorphism `(End(M_0) ⧸ Fil^0 End(M_0)) ≃ₗ[k] (Fin d → Fin 3 → k)`. -/
noncomputable def hodgeTangentQuotientEquiv (k : Type*) [CommRing k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w) :
    ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ filZeroEndSubmodule k w) ≃ₗ[k] (Fin d → Fin 3 → k) :=
  (Submodule.quotEquivOfEq (filZeroEndSubmodule k w) (LinearMap.ker (strictLowerProjEnd k d))
    (ker_strictLowerProjEnd_eq hw).symm).trans
    (LinearMap.quotKerEquivOfSurjective (strictLowerProjEnd k d)
      (strictLowerProjEnd_surjective k d))
/-- Bijectivity of `hodgeTangentQuotientEquiv k hw`. -/
theorem hodgeTangentQuotientEquiv_bijective (k : Type*) [CommRing k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w) :
    Function.Bijective (hodgeTangentQuotientEquiv k hw) :=
  (hodgeTangentQuotientEquiv k hw).bijective
/-- Exact `k`-dimension `9 * d` of `Fin d → Matrix (Fin 3) (Fin 3) k`. -/
theorem finrank_ambient_end (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (Fin d → Matrix (Fin 3) (Fin 3) k) = 9 * d := by
  rw [Module.finrank_pi_fintype k]
  simp [Module.finrank_matrix, Fintype.card_fin, Nat.mul_comm]
/-- Exact `k`-dimension `6` of `upperTriSubmodule k`. -/
theorem finrank_upperTriSubmodule (k : Type*) [Field k] :
    Module.finrank k (upperTriSubmodule k) = 6 := by
  rw [(upperTriCoordsEquiv k).finrank_eq, Module.finrank_fin_fun]
/-- Exact `k`-dimension `6 * d` of `filZeroEndSubmodule k w` for distinct weights. -/
theorem finrank_filZeroEndSubmodule (k : Type*) [Field k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w) :
    Module.finrank k (filZeroEndSubmodule k w) = 6 * d := by
  rw [finrank_filZeroEnd_eq_sum w]
  have hblk : ∀ τ : Fin d, Module.finrank k (filZeroWeightBlock k (w τ)) = 6 := fun τ ↦ by
    rw [filZeroWeightBlock_eq_upperTri k (hw τ), finrank_upperTriSubmodule k]
  simp [hblk, Nat.mul_comm]
/-- Exact `k`-dimension `3 * d` of the Hodge tangent quotient for distinct weights. -/
theorem finrank_quotient_filZeroEnd (k : Type*) [Field k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w) :
    Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ filZeroEndSubmodule k w) = 3 * d := by
  rw [(hodgeTangentQuotientEquiv k hw).finrank_eq, Module.finrank_pi_fintype k]
  simp [Nat.mul_comm]
/-- Root-pair multiplicity identity `2 * finrank(ad / Fil^0 ad) = d * (3 * 2)` without division. -/
theorem two_mul_finrank_quotient_filZeroEnd (k : Type*) [Field k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w) :
    2 * Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ filZeroEndSubmodule k w) =
      d * (3 * 2) := by
  rw [finrank_quotient_filZeroEnd k hw]
  omega

/-! ### 2. Fontaine–Laffaille 2-Term Complex, Smoothness, and CHT Formula -/

/-- Concrete rank-`3` split/unramified filtered `φ`-module across `d` embeddings. -/
structure SplitFilteredPhiModule (k : Type*) [CommRing k] (d : ℕ) where
  /-- Embedding-indexed Hodge–Tate weight triples `w_τ : Fin 3 → ℤ`. -/
  weights : Fin d → Fin 3 → ℤ
  /-- Frobenius permutation `σ` of the `d` unramified embeddings. -/
  frobPerm : Equiv.Perm (Fin d)
  /-- Invertible `3 × 3` Frobenius matrices `A_τ ∈ GL₃(k)`. -/
  frobMat : Fin d → Matrix.GeneralLinearGroup (Fin 3) k
private theorem semilinear_gauge_eq_iff {k : Type*} [CommRing k]
    (A : Matrix.GeneralLinearGroup (Fin 3) k) (Y₁ Y₂ U V : Matrix (Fin 3) (Fin 3) k) :
    (Y₁ + U) * A.val = Y₂ * A.val + A.val * V ↔ Y₂ - Y₁ = U - A.val * V * A.inv := by
  refine ⟨fun h ↦ ?_, fun hdiff ↦ ?_⟩
  · have hmul : (Y₁ + U) * (A.val * A.inv) = Y₂ * (A.val * A.inv) + A.val * V * A.inv := by
      rw [← Matrix.mul_assoc (Y₁ + U), h, Matrix.add_mul, Matrix.mul_assoc Y₂]
    rw [A.val_inv, Matrix.mul_one, Matrix.mul_one] at hmul
    calc Y₂ - Y₁ = (Y₂ + A.val * V * A.inv) - A.val * V * A.inv - Y₁ := by abel
      _ = U - A.val * V * A.inv := by
          rw [← hmul]
          abel
  · have hY2 : Y₂ = Y₁ + U - A.val * V * A.inv := by
      calc Y₂ = (Y₂ - Y₁) + Y₁ := (sub_add_cancel Y₂ Y₁).symm
        _ = Y₁ + U - A.val * V * A.inv := by
            rw [hdiff]
            abel
    rw [hY2, Matrix.sub_mul, Matrix.mul_assoc (A.val * V), A.inv_val, Matrix.mul_one]
    abel
/-- Ambient Frobenius conjugation-shift endomorphism `(Phi X)_τ = A_τ * X_{σ(τ)} * A_τ.inv`. -/
def frobConjEndMap {k : Type*} [CommRing k] {d : ℕ} (M : SplitFilteredPhiModule k d) :
    (Fin d → Matrix (Fin 3) (Fin 3) k) →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k) where
  toFun X τ := (M.frobMat τ).val * X (M.frobPerm τ) * (M.frobMat τ).inv
  map_add' _ _ := by
    ext τ i j
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    ext τ i j
    change ((M.frobMat τ).val * (c • X (M.frobPerm τ)) * (M.frobMat τ).inv) i j =
      (c • ((M.frobMat τ).val * X (M.frobPerm τ) * (M.frobMat τ).inv)) i j
    rw [Matrix.mul_smul, Matrix.smul_mul]
/-- Evaluation formula for `frobConjEndMap`. -/
@[scoped simp]
theorem frobConjEndMap_apply {k : Type*} [CommRing k] {d : ℕ} (M : SplitFilteredPhiModule k d)
    (X : Fin d → Matrix (Fin 3) (Fin 3) k) (τ : Fin d) :
    frobConjEndMap M X τ = (M.frobMat τ).val * X (M.frobPerm τ) * (M.frobMat τ).inv := rfl
/-- When `M.frobMat = 1` and `M.frobPerm = 1`, `frobConjEndMap M` acts as the identity. -/
theorem frobConjEndMap_one {k : Type*} [CommRing k] {d : ℕ} (M : SplitFilteredPhiModule k d)
    (hm : ∀ τ : Fin d, M.frobMat τ = 1) (hp : M.frobPerm = 1)
    (X : Fin d → Matrix (Fin 3) (Fin 3) k) : frobConjEndMap M X = X := by
  ext τ i j
  simp [hm τ, hp]
/-- Restriction `Φ₀ : Fil^0 End(M_0) →ₗ[k] End(M_0)` of `frobConjEndMap M` to `Fil^0`. -/
def frobFilZeroMap {k : Type*} [CommRing k] {d : ℕ} (M : SplitFilteredPhiModule k d) :
    filZeroEndSubmodule k M.weights →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k) :=
  (frobConjEndMap M).comp (filZeroEndSubmodule k M.weights).subtype
/-- Degree-`0` Fontaine–Laffaille differential `d⁰(X) = ι(X) - Φ₀(X)`. -/
def flDiffZero {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k) :=
  (filZeroEndSubmodule k w).subtype - Phi0
/-- Evaluation of `flDiffZero Phi0` on `X ∈ filZeroEndSubmodule k w`. -/
@[scoped simp]
theorem flDiffZero_apply {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (X : filZeroEndSubmodule k w) : flDiffZero Phi0 X = X.1 - Phi0 X := rfl
/-- Degree-`1` differential `d¹ = 0` into `⊥`, concentrating the complex in degrees `0` and `1`. -/
def flDiffOne (k : Type*) [CommRing k] (d : ℕ) : (Fin d → Matrix (Fin 3) (Fin 3) k) →ₗ[k]
      (⊥ : Submodule k (Fin d → Matrix (Fin 3) (Fin 3) k)) := 0
/-- Cochain complex identity `d¹ ∘ d⁰ = 0` and degree-`1` cocycle condition `ker(d¹) = ⊤`. -/
theorem flDiffOne_comp_and_ker {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    (flDiffOne k d).comp (flDiffZero Phi0) = 0 ∧ LinearMap.ker (flDiffOne k d) = ⊤ := by
  refine ⟨by ext X, ?_⟩
  ext Y
  simp [flDiffOne]
/-- Degree-`0` Fontaine–Laffaille cohomology `H⁰_MF(M_0, M_0) = ker(d⁰)`. -/
def flH0Submodule {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    Submodule k (filZeroEndSubmodule k w) := LinearMap.ker (flDiffZero Phi0)
/-- Coboundary submodule `im(d⁰) ≤ End(M_0)` whose quotient is `Ext¹_MF(M_0, M_0) = L^FL_v`. -/
def flCoboundarySubmodule {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    Submodule k (Fin d → Matrix (Fin 3) (Fin 3) k) := LinearMap.range (flDiffZero Phi0)
/-- Membership in `flH0Submodule Phi0` holds iff `Phi0 X = X.1`. -/
theorem mem_flH0Submodule_iff {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    {Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)}
    {X : filZeroEndSubmodule k w} : X ∈ flH0Submodule Phi0 ↔ Phi0 X = X.1 := by
  change flDiffZero Phi0 X = 0 ↔ Phi0 X = X.1
  rw [flDiffZero_apply, sub_eq_zero, eq_comm]
/-- Vanishing of the obstruction space `Ext²_MF(M_0, M_0)` (unobstructed formal smoothness). -/
theorem eq_zero_of_flExtTwo {k : Type*} [CommRing k] {d : ℕ}
    (z : (⊥ : Submodule k (Fin d → Matrix (Fin 3) (Fin 3) k)) ⧸ LinearMap.range (flDiffOne k d)) :
    z = 0 := Subsingleton.elim z 0
/-- Exact `k`-dimension `0` of the degree-`2` obstruction space `Ext²_MF(M_0, M_0)`. -/
theorem finrank_flExtTwo (k : Type*) [Field k] (d : ℕ) : Module.finrank k
      ((⊥ : Submodule k (Fin d → Matrix (Fin 3) (Fin 3) k)) ⧸ LinearMap.range (flDiffOne k d)) =
      0 := Module.finrank_zero_of_subsingleton
/-- General weight Euler characteristic `finrank L^FL_v = finrank(ad / Fil^0 ad) + finrank H⁰`. -/
theorem finrank_flSelmer_eq_quotient_add_h0 {k : Type*} [Field k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) =
      Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ filZeroEndSubmodule k w) +
        Module.finrank k (flH0Submodule Phi0) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (flDiffZero Phi0)
  have hq1 := Submodule.finrank_quotient_add_finrank (flCoboundarySubmodule Phi0)
  have hq2 := Submodule.finrank_quotient_add_finrank (filZeroEndSubmodule k w)
  change Module.finrank k (flCoboundarySubmodule Phi0) + Module.finrank k (flH0Submodule Phi0) =
    Module.finrank k (filZeroEndSubmodule k w) at hrn
  omega
/-- **Clozel–Harris–Taylor Tangent Formula (§2.4.1, Additive `ℕ` Form)**:
`finrank_k L^FL_v = 3 * d + finrank_k H^0_MF(M_0, M_0)` uniformly across all `Phi0`. -/
theorem finrank_flSelmer_eq_three_mul_add_h0 {k : Type*} [Field k] {d : ℕ}
    {w : Fin d → Fin 3 → ℤ} (hw : IsDistinctWeightFamily w)
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) =
      3 * d + Module.finrank k (flH0Submodule Phi0) := by
  rw [finrank_flSelmer_eq_quotient_add_h0 Phi0, finrank_quotient_filZeroEnd k hw]
/-- **Clozel–Harris–Taylor Tangent Formula (§2.4.1, Signed `ℤ` Form)**:
`(finrank_k L^FL_v : ℤ) - (finrank_k H^0_MF : ℤ) = 3 * (d : ℤ)` uniformly across all `Phi0`. -/
theorem sub_finrank_flSelmer_h0_int {k : Type*} [Field k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (hw : IsDistinctWeightFamily w)
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    (Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) : ℤ) -
      (Module.finrank k (flH0Submodule Phi0) : ℤ) = 3 * (d : ℤ) := by
  have hnat := finrank_flSelmer_eq_three_mul_add_h0 hw Phi0
  omega
/-- Degree-`0` cohomology `H^0_MF(M, M)` of `M : SplitFilteredPhiModule k d`. -/
def flModuleH0 {k : Type*} [CommRing k] {d : ℕ} (M : SplitFilteredPhiModule k d) :
    Submodule k (filZeroEndSubmodule k M.weights) := flH0Submodule (frobFilZeroMap M)
/-- Coboundary submodule `im(d⁰)` of `M : SplitFilteredPhiModule k d`. -/
def flModuleCoboundary {k : Type*} [CommRing k] {d : ℕ} (M : SplitFilteredPhiModule k d) :
    Submodule k (Fin d → Matrix (Fin 3) (Fin 3) k) := flCoboundarySubmodule (frobFilZeroMap M)

/-! ### 3. Framed Fontaine–Laffaille Tangent Dimension (`9 + 3 d`) & Dual-Number Lifts -/

/-- Framing evaluation map `Fil^0 End(M_0) →ₗ[k] Matrix (Fin 3) (Fin 3) k` at `τ₀ : Fin d`. -/
def evalAtEmbedding (k : Type*) [CommRing k] {d : ℕ} (w : Fin d → Fin 3 → ℤ) (τ₀ : Fin d) :
    filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun X := X.1 τ₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Evaluation formula for `evalAtEmbedding`. -/
@[scoped simp]
theorem evalAtEmbedding_apply {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (τ₀ : Fin d) (X : filZeroEndSubmodule k w) : evalAtEmbedding k w τ₀ X = X.1 τ₀ := rfl
/-- Cyclic propagation injectivity: when `1 ≤ d` and `M.frobPerm = (finRotate d).symm`, any
`X ∈ flModuleH0 M` vanishing at `τ₀` vanishes across all `d` embeddings. -/
theorem disjoint_flModuleH0_evalKer {k : Type*} [CommRing k] {d : ℕ} (hd : 1 ≤ d)
    (M : SplitFilteredPhiModule k d) (hperm : M.frobPerm = (finRotate d).symm) (τ₀ : Fin d) :
    Disjoint (flModuleH0 M) (LinearMap.ker (evalAtEmbedding k M.weights τ₀)) := by
  rw [Submodule.disjoint_def]
  intro X hH0 hev
  change X ∈ flH0Submodule (frobFilZeroMap M) at hH0
  rw [mem_flH0Submodule_iff] at hH0
  rw [LinearMap.mem_ker, evalAtEmbedding_apply] at hev
  have hstep : ∀ τ : Fin d, X.1 τ = 0 ↔ X.1 ((finRotate d).symm τ) = 0 := fun τ ↦ by
    have hτ : (M.frobMat τ).val * X.1 ((finRotate d).symm τ) * (M.frobMat τ).inv = X.1 τ := by
      simpa [frobFilZeroMap, hperm] using congrFun hH0 τ
    refine ⟨fun hzero ↦ ?_, fun hzero ↦ by rw [← hτ, hzero, Matrix.mul_zero, Matrix.zero_mul]⟩
    rw [hzero] at hτ
    calc X.1 ((finRotate d).symm τ)
        = ((M.frobMat τ).inv * (M.frobMat τ).val) * X.1 ((finRotate d).symm τ) *
            ((M.frobMat τ).inv * (M.frobMat τ).val) := by
            rw [(M.frobMat τ).inv_val, Matrix.one_mul, Matrix.mul_one]
      _ = (M.frobMat τ).inv *
            ((M.frobMat τ).val * X.1 ((finRotate d).symm τ) * (M.frobMat τ).inv) *
            (M.frobMat τ).val := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hτ, Matrix.mul_zero, Matrix.zero_mul]
  apply Subtype.ext
  ext τ i j
  exact congrFun (congrFun ((prop_iff_of_finRotate_symm hd hstep τ₀ τ).mp hev) i) j
/-- Framed degree-`0` differential `δ_□(X) = (d⁰(X), ev(X))` into `End(M_0) × M₃(k)`. -/
def flFramedDiffZero {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k) :
    filZeroEndSubmodule k w →ₗ[k] ((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) :=
  (flDiffZero Phi0).prod ev
/-- Framed coboundary submodule `im(δ_□) ≤ End(M_0) × M₃(k)`. -/
def flFramedCoboundary {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k) :
    Submodule k ((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) :=
  LinearMap.range (flFramedDiffZero Phi0 ev)
/-- Injectivity of `flFramedDiffZero Phi0 ev` whenever `ev` has trivial intersection with `H⁰`. -/
theorem flFramedDiffZero_injective {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k)
    (hdisj : Disjoint (flH0Submodule Phi0) (LinearMap.ker ev)) :
    Function.Injective (flFramedDiffZero Phi0 ev) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro X hX
  rw [LinearMap.mem_ker, flFramedDiffZero, LinearMap.prod_apply, Prod.mk_eq_zero] at hX
  exact Submodule.disjoint_def.mp hdisj X hX.1 hX.2
/-- Surjective forgetful tangent projection `t_{R^{FL,□}_v} →ₗ[k] L^FL_v`. -/
def framedToUnframedMap {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k) :
    (((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) ⧸
      flFramedCoboundary Phi0 ev) →ₗ[k]
      ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) :=
  Submodule.mapQ (flFramedCoboundary Phi0 ev) (flCoboundarySubmodule Phi0)
    (LinearMap.fst k (Fin d → Matrix (Fin 3) (Fin 3) k) (Matrix (Fin 3) (Fin 3) k))
    (by
      rintro _ ⟨X, rfl⟩
      exact ⟨X, rfl⟩)
/-- Framing coboundary inclusion `M₃(k) ⧸ ev(H⁰) →ₗ[k] t_{R^{FL,□}_v}` via `[B] ↦ [(0, B)]`. -/
def frameQuotientToFramedMap {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k) :
    (Matrix (Fin 3) (Fin 3) k ⧸ (flH0Submodule Phi0).map ev) →ₗ[k]
      (((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) ⧸
        flFramedCoboundary Phi0 ev) :=
  Submodule.mapQ ((flH0Submodule Phi0).map ev) (flFramedCoboundary Phi0 ev)
    (LinearMap.inr k (Fin d → Matrix (Fin 3) (Fin 3) k) (Matrix (Fin 3) (Fin 3) k))
    (by
      rintro _ ⟨X, hX, rfl⟩
      refine ⟨X, ?_⟩
      change (flDiffZero Phi0 X, ev X) = (0, ev X)
      rw [LinearMap.mem_ker.mp hX])
/-- Short exact sequence `0 → M₃(k) ⧸ ev(H⁰) → t_{R^{FL,□}_v} → L^FL_v → 0`. -/
theorem frameQuotientToFramed_exact {k : Type*} [CommRing k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k) :
    Function.Injective (frameQuotientToFramedMap Phi0 ev) ∧
      LinearMap.range (frameQuotientToFramedMap Phi0 ev) =
        LinearMap.ker (framedToUnframedMap Phi0 ev) ∧
      Function.Surjective (framedToUnframedMap Phi0 ev) := by
  refine ⟨?_, ?_, fun q ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨X, hX⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hq)
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact ⟨X, congrArg Prod.fst hX, congrArg Prod.snd hX⟩
  · ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact Submodule.Quotient.mk_zero _
    · obtain ⟨⟨_, B⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨X, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hz)
      refine ⟨Submodule.Quotient.mk (B - ev X),
        (Submodule.Quotient.eq (flFramedCoboundary Phi0 ev)).mpr ⟨-X, ?_⟩⟩
      change (flDiffZero Phi0 (-X), ev (-X)) = (0 - flDiffZero Phi0 X, B - ev X - B)
      rw [map_neg, map_neg, zero_sub, sub_sub_cancel_left]
  · obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk (Y, 0), rfl⟩
/-- Framing coboundary dimension identity `finrank(M₃(k) ⧸ ev(H⁰)) + finrank(H⁰) = 9`. -/
theorem finrank_frameQuotient_add_h0 {k : Type*} [Field k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k)
    (hdisj : Disjoint (flH0Submodule Phi0) (LinearMap.ker ev)) :
    Module.finrank k (Matrix (Fin 3) (Fin 3) k ⧸ (flH0Submodule Phi0).map ev) +
      Module.finrank k (flH0Submodule Phi0) = 9 := by
  have hinj : Function.Injective (ev.comp (flH0Submodule Phi0).subtype) := fun X Y hXY ↦ by
    have heq : ev X.1 = ev Y.1 := hXY
    have hsub : ev (X.1 - Y.1) = 0 := by rw [map_sub, heq, sub_self]
    exact Subtype.ext (sub_eq_zero.mp
      (Submodule.disjoint_def.mp hdisj (X.1 - Y.1) ((flH0Submodule Phi0).sub_mem X.2 Y.2) hsub))
  have hmap : (flH0Submodule Phi0).map ev =
      LinearMap.range (ev.comp (flH0Submodule Phi0).subtype) := by
    ext B
    simp [LinearMap.mem_range]
  have hdim_map : Module.finrank k ((flH0Submodule Phi0).map ev) =
      Module.finrank k (flH0Submodule Phi0) := by
    rw [hmap]
    exact LinearMap.finrank_range_of_inj hinj
  have hquot := Submodule.finrank_quotient_add_finrank ((flH0Submodule Phi0).map ev)
  have hm3 : Module.finrank k (Matrix (Fin 3) (Fin 3) k) = 9 := by simp [Module.finrank_matrix]
  omega
/-- **Constant Framed Fontaine–Laffaille Tangent Dimension Theorem** (`finrank = 9 + 3 * d`). -/
theorem finrank_framedTangent_eq {k : Type*} [Field k] {d : ℕ} {w : Fin d → Fin 3 → ℤ}
    (hw : IsDistinctWeightFamily w)
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k))
    (ev : filZeroEndSubmodule k w →ₗ[k] Matrix (Fin 3) (Fin 3) k)
    (hdisj : Disjoint (flH0Submodule Phi0) (LinearMap.ker ev)) : Module.finrank k
      (((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) ⧸
        flFramedCoboundary Phi0 ev) = 9 + 3 * d := by
  have hrange := LinearMap.finrank_range_of_inj (flFramedDiffZero_injective Phi0 ev hdisj)
  have hquot := Submodule.finrank_quotient_add_finrank (flFramedCoboundary Phi0 ev)
  have hprod : Module.finrank k
      ((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) = 9 * d + 9 := by
    rw [Module.finrank_prod, finrank_ambient_end k d]
    simp [Module.finrank_matrix]
  change Module.finrank k (flFramedCoboundary Phi0 ev) =
    Module.finrank k (filZeroEndSubmodule k w) at hrange
  rw [hrange, finrank_filZeroEndSubmodule k hw, hprod] at hquot
  omega
/-- Concrete framed tangent coboundary of `M : SplitFilteredPhiModule k d` at embedding `τ₀`. -/
def flModuleFramedCoboundary {k : Type*} [CommRing k] {d : ℕ}
    (M : SplitFilteredPhiModule k d) (τ₀ : Fin d) :
    Submodule k ((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) :=
  flFramedCoboundary (frobFilZeroMap M) (evalAtEmbedding k M.weights τ₀)
/-- Exact framed tangent dimension `9 + 3 * d` for `M : SplitFilteredPhiModule k d` (`1 ≤ d`). -/
theorem finrank_moduleFramedTangent_eq {k : Type*} [Field k] {d : ℕ} (hd : 1 ≤ d)
    (M : SplitFilteredPhiModule k d) (hw : IsDistinctWeightFamily M.weights)
    (hperm : M.frobPerm = (finRotate d).symm) (τ₀ : Fin d) : Module.finrank k
      (((Fin d → Matrix (Fin 3) (Fin 3) k) × Matrix (Fin 3) (Fin 3) k) ⧸
        flModuleFramedCoboundary M τ₀) = 9 + 3 * d :=
  finrank_framedTangent_eq hw (frobFilZeroMap M) (evalAtEmbedding k M.weights τ₀)
    (disjoint_flModuleH0_evalKer hd M hperm τ₀)
/-- Square-zero matrix perturbation `I₃ + ε X ∈ M₃(k[ε])` over `DualNumber k`. -/
def dualOneAdd {k : Type*} [CommRing k] (X : Matrix (Fin 3) (Fin 3) k) :
    Matrix (Fin 3) (Fin 3) (DualNumber k) :=
  Matrix.of fun i j ↦
    TrivSqZeroExt.inl ((1 : Matrix (Fin 3) (Fin 3) k) i j) + TrivSqZeroExt.inr (X i j)
/-- Entrywise `.fst` and `.snd` components of `dualOneAdd X`. -/
@[scoped simp]
theorem fst_snd_dualOneAdd {k : Type*} [CommRing k] (X : Matrix (Fin 3) (Fin 3) k) (i j : Fin 3) :
    TrivSqZeroExt.fst (dualOneAdd X i j) = (1 : Matrix (Fin 3) (Fin 3) k) i j ∧
      TrivSqZeroExt.snd (dualOneAdd X i j) = X i j := by
  dsimp [dualOneAdd]
  exact ⟨by simp, by simp⟩
/-- Identity evaluation `dualOneAdd 0 = 1` over `DualNumber k`. -/
theorem dualOneAdd_zero (k : Type*) [CommRing k] :
    dualOneAdd (0 : Matrix (Fin 3) (Fin 3) k) = 1 := by
  ext i j
  · by_cases hij : i = j
    · subst hij
      simp [dualOneAdd]
    · simp [dualOneAdd, Matrix.one_apply_ne hij]
  · by_cases hij : i = j
    · subst hij
      simp [dualOneAdd]
    · simp [dualOneAdd, Matrix.one_apply_ne hij]
/-- Multiplicative homomorphism law `(I₃ + ε X)(I₃ + ε Y) = I₃ + ε(X + Y)` over `DualNumber k`. -/
theorem dualOneAdd_mul {k : Type*} [CommRing k] (X Y : Matrix (Fin 3) (Fin 3) k) :
    dualOneAdd X * dualOneAdd Y = dualOneAdd (X + Y) := by
  ext i j
  · simp only [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
      (fst_snd_dualOneAdd _ _ _).1]
    simpa [Matrix.mul_apply] using
      congrFun (congrFun (Matrix.one_mul (1 : Matrix (Fin 3) (Fin 3) k)) i) j
  · simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      (fst_snd_dualOneAdd _ _ _).1, (fst_snd_dualOneAdd _ _ _).2, Finset.sum_add_distrib]
    have h1 : (∑ m : Fin 3, (1 : Matrix (Fin 3) (Fin 3) k) i m * Y m j) = Y i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.one_mul Y) i) j
    have h2 : (∑ m : Fin 3, X i m * (1 : Matrix (Fin 3) (Fin 3) k) m j) = X i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_one X) i) j
    rw [h1, h2, add_comm]
    rfl
/-- Principal congruence unit `I₃ + ε X ∈ GL₃(k[ε])` with explicit inverse `I₃ - ε X`. -/
def dualOneAddGL3 {k : Type*} [CommRing k] (X : Matrix (Fin 3) (Fin 3) k) :
    Matrix.GeneralLinearGroup (Fin 3) (DualNumber k) where
  val := dualOneAdd X
  inv := dualOneAdd (-X)
  val_inv := by rw [dualOneAdd_mul, add_neg_cancel, dualOneAdd_zero]
  inv_val := by rw [dualOneAdd_mul, neg_add_cancel, dualOneAdd_zero]
/-- Group homomorphism law `dualOneAddGL3 X * dualOneAddGL3 Y = dualOneAddGL3 (X + Y)`. -/
theorem dualOneAddGL3_mul {k : Type*} [CommRing k] (X Y : Matrix (Fin 3) (Fin 3) k) :
    dualOneAddGL3 X * dualOneAddGL3 Y = dualOneAddGL3 (X + Y) := Units.ext (dualOneAdd_mul X Y)
/-- `I₃ + ε X` preserves base-changed Hodge filtration steps iff `X ∈ filZeroWeightBlock k u`. -/
theorem dualOneAdd_preserves_hodge_iff {k : Type*} [CommRing k] {u : Fin 3 → ℤ}
    {X : Matrix (Fin 3) (Fin 3) k} :
    (∀ r : ℤ, ∀ v : Fin 3 → DualNumber k, (∀ i : Fin 3, -u i < r → v i = 0) →
      (∀ i : Fin 3, -u i < r → ((dualOneAdd X).mulVec v) i = 0)) ↔
      X ∈ filZeroWeightBlock k u := by
  rw [mem_filZeroWeightBlock_entry_iff]
  refine ⟨fun hdual i j hij ↦ ?_, fun hentry r v hv i hi ↦ ?_⟩
  · let ej : Fin 3 → DualNumber k := Pi.single j 1
    have hej : ∀ m : Fin 3, -u m < -u j → ej m = 0 := fun m hm ↦
      Pi.single_eq_of_ne (fun hmj ↦ by
        rw [hmj] at hm
        omega) 1
    have hres : ((dualOneAdd X).mulVec ej) i = 0 := hdual (-u j) ej hej i (by omega)
    rw [Matrix.mulVec_single_one] at hres
    exact (fst_snd_dualOneAdd X i j).2.symm.trans (congrArg TrivSqZeroExt.snd hres)
  · ext
    · simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
        (fst_snd_dualOneAdd X _ _).1]
      have h1 : (∑ m : Fin 3, (1 : Matrix (Fin 3) (Fin 3) k) i m *
          TrivSqZeroExt.fst (v m)) = TrivSqZeroExt.fst (v i) := by
        simpa [Matrix.mulVec, dotProduct] using
          congrFun (Matrix.one_mulVec (fun m ↦ TrivSqZeroExt.fst (v m))) i
      rw [h1, hv i hi]
    · simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
        (fst_snd_dualOneAdd X _ _).1, (fst_snd_dualOneAdd X _ _).2]
      rw [Fin.sum_univ_three]
      have hterm : ∀ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) k) i j * TrivSqZeroExt.snd (v j) +
          X i j * TrivSqZeroExt.fst (v j) = 0 := fun j ↦ by
        have h1j : (1 : Matrix (Fin 3) (Fin 3) k) i j * TrivSqZeroExt.snd (v j) = 0 := by
          by_cases hij_eq : i = j
          · subst hij_eq
            rw [hv i hi]
            simp
          · simp [Matrix.one_apply_ne hij_eq]
        have h2j : X i j * TrivSqZeroExt.fst (v j) = 0 := by
          by_cases hij : u j < u i
          · rw [hentry i j hij, zero_mul]
          · rw [hv j (by omega)]
            simp
        rw [h1j, h2j, add_zero]
      rw [hterm 0, hterm 1, hterm 2, add_zero, add_zero]
      rfl
/-- Dual-number Frobenius lift `(I₃ + ε Y_τ) * A_τ` in `M₃(k[ε])` attached to `Y ∈ End(M_0)`. -/
def dualFrobLift {k : Type*} [CommRing k] {d : ℕ} (M : SplitFilteredPhiModule k d)
    (Y : Fin d → Matrix (Fin 3) (Fin 3) k) (τ : Fin d) : Matrix (Fin 3) (Fin 3) (DualNumber k) :=
  dualOneAdd (Y τ) * Matrix.of (fun i j ↦ TrivSqZeroExt.inl ((M.frobMat τ).val i j))
private theorem fst_snd_dualFrobLift {k : Type*} [CommRing k] {d : ℕ}
    (M : SplitFilteredPhiModule k d) (Y : Fin d → Matrix (Fin 3) (Fin 3) k) (τ : Fin d)
    (i j : Fin 3) : TrivSqZeroExt.fst (dualFrobLift M Y τ i j) = (M.frobMat τ).val i j ∧
      TrivSqZeroExt.snd (dualFrobLift M Y τ i j) = (Y τ * (M.frobMat τ).val) i j := by
  refine ⟨?_, ?_⟩
  · simp only [dualFrobLift, Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
      (fst_snd_dualOneAdd (Y τ) _ _).1, Matrix.of_apply, TrivSqZeroExt.fst_inl]
    simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.one_mul (M.frobMat τ).val) i) j
  · simp only [dualFrobLift, Matrix.mul_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      (fst_snd_dualOneAdd (Y τ) _ _).1, (fst_snd_dualOneAdd (Y τ) _ _).2,
      Matrix.of_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, zero_add]
/-- **Dual-Number Gauge Equivalence vs `d⁰` Coboundary Theorem**: `dualFrobLift M Y₁` and
`dualFrobLift M Y₂` are gauge-equivalent under `I₃ + ε X` (`X ∈ Fil^0`) iff `Y₂ - Y₁ = d⁰(X)`. -/
theorem dualFrobLift_gauge_iff_flDiffZero {k : Type*} [CommRing k] {d : ℕ}
    (M : SplitFilteredPhiModule k d) (Y₁ Y₂ : Fin d → Matrix (Fin 3) (Fin 3) k)
    (X : filZeroEndSubmodule k M.weights) :
    (∀ τ : Fin d, dualOneAdd (X.1 τ) * dualFrobLift M Y₁ τ =
      dualFrobLift M Y₂ τ * dualOneAdd (X.1 (M.frobPerm τ))) ↔
      Y₂ - Y₁ = flDiffZero (frobFilZeroMap M) X := by
  have hlhs_snd : ∀ τ i j, TrivSqZeroExt.snd ((dualOneAdd (X.1 τ) * dualFrobLift M Y₁ τ) i j) =
      ((Y₁ τ + X.1 τ) * (M.frobMat τ).val) i j := fun τ i j ↦ by
    have hmul : dualOneAdd (X.1 τ) * dualFrobLift M Y₁ τ =
        dualFrobLift M (fun t ↦ X.1 t + Y₁ t) τ := by
      dsimp [dualFrobLift]
      rw [← Matrix.mul_assoc, dualOneAdd_mul]
    rw [hmul, (fst_snd_dualFrobLift M (fun t ↦ X.1 t + Y₁ t) τ i j).2, add_comm]
  have hrhs_snd : ∀ τ i j,
      TrivSqZeroExt.snd ((dualFrobLift M Y₂ τ * dualOneAdd (X.1 (M.frobPerm τ))) i j) =
        (Y₂ τ * (M.frobMat τ).val + (M.frobMat τ).val * X.1 (M.frobPerm τ)) i j := fun τ i j ↦ by
    simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      (fst_snd_dualFrobLift M Y₂ τ _ _).1, (fst_snd_dualFrobLift M Y₂ τ _ _).2,
      (fst_snd_dualOneAdd (X.1 (M.frobPerm τ)) _ _).1,
      (fst_snd_dualOneAdd (X.1 (M.frobPerm τ)) _ _).2, Finset.sum_add_distrib]
    have h1 : (∑ m : Fin 3, (∑ r : Fin 3, Y₂ τ i r * (M.frobMat τ).val r m) *
        (1 : Matrix (Fin 3) (Fin 3) k) m j) = (Y₂ τ * (M.frobMat τ).val) i j := by
      simpa [Matrix.mul_apply] using
        congrFun (congrFun (Matrix.mul_one (Y₂ τ * (M.frobMat τ).val)) i) j
    rw [h1]
    simp [Matrix.add_apply, Matrix.mul_apply, add_comm]
  refine ⟨fun hgauge ↦ ?_, fun hdiff τ ↦ ?_⟩
  · ext τ i j
    have hsnd : (Y₁ τ + X.1 τ) * (M.frobMat τ).val =
        Y₂ τ * (M.frobMat τ).val + (M.frobMat τ).val * X.1 (M.frobPerm τ) := by
      ext a b
      rw [← hlhs_snd τ a b, ← hrhs_snd τ a b, hgauge τ]
    exact congrFun (congrFun ((semilinear_gauge_eq_iff (M.frobMat τ) (Y₁ τ) (Y₂ τ) (X.1 τ)
      (X.1 (M.frobPerm τ))).mp hsnd) i) j
  · have hmat := (semilinear_gauge_eq_iff (M.frobMat τ) (Y₁ τ) (Y₂ τ) (X.1 τ)
      (X.1 (M.frobPerm τ))).mpr (congrFun hdiff τ)
    ext i j
    · simp only [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
        (fst_snd_dualOneAdd _ _ _).1, (fst_snd_dualFrobLift _ _ _ _ _).1]
      have h1 : (∑ m : Fin 3, (1 : Matrix (Fin 3) (Fin 3) k) i m * (M.frobMat τ).val m j) =
          (M.frobMat τ).val i j := by
        simpa [Matrix.mul_apply] using
          congrFun (congrFun (Matrix.one_mul (M.frobMat τ).val) i) j
      have h2 : (∑ m : Fin 3, (M.frobMat τ).val i m * (1 : Matrix (Fin 3) (Fin 3) k) m j) =
          (M.frobMat τ).val i j := by
        simpa [Matrix.mul_apply] using
          congrFun (congrFun (Matrix.mul_one (M.frobMat τ).val) i) j
      rw [h1, h2]
    · rw [hlhs_snd τ i j, hrhs_snd τ i j, hmat]
/-- Infinitesimal filtered automorphisms `I₃ + ε X` commute semilinearly with `dualFrobLift M 0`
iff `X ∈ flModuleH0 M`. -/
theorem dualFrobLift_centralizer_iff_mem_h0 {k : Type*} [CommRing k] {d : ℕ}
    (M : SplitFilteredPhiModule k d) (X : filZeroEndSubmodule k M.weights) :
    (∀ τ : Fin d, dualOneAdd (X.1 τ) * dualFrobLift M 0 τ =
      dualFrobLift M 0 τ * dualOneAdd (X.1 (M.frobPerm τ))) ↔ X ∈ flModuleH0 M := by
  rw [dualFrobLift_gauge_iff_flDiffZero, sub_self, eq_comm]
  rfl

/-! ### 4. Global Polarized `U(3)` Split-Place Sum, Odd Real Involutions & Sharpness -/

/-- Polarized Clozel–Harris–Taylor adjoint involution `θ_J(X) = -(J * Xᵀ * J.inv)`. -/
def polarizedRealInvolution {k : Type*} [CommRing k] (J : Matrix.GeneralLinearGroup (Fin 3) k) :
    Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun X := -(J.val * X.transpose * J.inv)
  map_add' _ _ := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, add_comm]
  map_smul' c X := by
    change -(J.val * (c • X).transpose * J.inv) = c • -(J.val * X.transpose * J.inv)
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
/-- Invariant `+1`-eigenspace `H⁰(G_{F⁺_v}, ad r) = {X ∈ M₃(k) | θ_J(X) = X}` at a real place. -/
def polarizedRealH0Submodule {k : Type*} [CommRing k]
    (J : Matrix.GeneralLinearGroup (Fin 3) k) : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | polarizedRealInvolution J X = X}
  add_mem' {X Y} hX hY := by
    change polarizedRealInvolution J (X + Y) = X + Y
    rw [map_add, hX, hY]
  zero_mem' := map_zero (polarizedRealInvolution J)
  smul_mem' c {X} hX := by
    change polarizedRealInvolution J (c • X) = c • X
    rw [map_smul, hX]
/-- Diagonal sign matrix `diag(s 0, s 1, s 2) ∈ GL₃(k)` attached to `s : Fin 3 → k` (`sᵢ² = 1`). -/
def diagSignGL3 {k : Type*} [CommRing k] (s : Fin 3 → k) (hs : ∀ i : Fin 3, s i * s i = 1) :
    Matrix.GeneralLinearGroup (Fin 3) k where
  val := Matrix.diagonal s
  inv := Matrix.diagonal s
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hs i]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hs i]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
/-- Entrywise action `θ_{diag(s)}(X)_{i, j} = -(s i * X j i * s j)` for a diagonal sign matrix. -/
theorem polarizedRealInvolution_diagSign_apply {k : Type*} [CommRing k] {s : Fin 3 → k}
    (hs : ∀ i : Fin 3, s i * s i = 1) (X : Matrix (Fin 3) (Fin 3) k) (i j : Fin 3) :
    polarizedRealInvolution (diagSignGL3 s hs) X i j = -(s i * X j i * s j) := by
  change (-(Matrix.diagonal s * X.transpose * Matrix.diagonal s)) i j = -(s i * X j i * s j)
  rw [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
/-- Alternating real-place sign triple `(1, -1, 1)`. -/
def altRealSignVec (k : Type*) [CommRing k] : Fin 3 → k := ![1, -1, 1]
/-- Every entry of `altRealSignVec k` squares to `1`. -/
theorem altRealSignVec_sq_one (k : Type*) [CommRing k] :
    ∀ i : Fin 3, altRealSignVec k i * altRealSignVec k i = 1 :=
  fin3_all (mul_one 1) (by simp [altRealSignVec]) (mul_one 1)
/-- Exact `k`-dimension `3` of `H⁰(G_{F⁺_v}, ad r)` at a real place when `(2 : k) ≠ 0`. -/
theorem finrank_polarizedRealH0_eq_three {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (s : Fin 3 → k) (hs : ∀ i : Fin 3, s i * s i = 1) :
    Module.finrank k (polarizedRealH0Submodule (diagSignGL3 s hs)) = 3 := by
  let er : polarizedRealH0Submodule (diagSignGL3 s hs) ≃ₗ[k] (Fin 3 → k) :=
    { toFun := fun X ↦ ![X.1 0 1, X.1 0 2, X.1 1 2]
      map_add' := fun _ _ ↦ funext (fin3_all rfl rfl rfl)
      map_smul' := fun _ _ ↦ funext (fin3_all rfl rfl rfl)
      invFun := fun c ↦
        ⟨Matrix.of ![![0, c 0, c 1], ![-(s 1 * c 0 * s 0), 0, c 2],
          ![-(s 2 * c 1 * s 0), -(s 2 * c 2 * s 1), 0]], by
          change polarizedRealInvolution (diagSignGL3 s hs) _ = _
          have hpair : ∀ (i j : Fin 3) (x : k), -(s i * -(s j * x * s i) * s j) = x :=
            fun i j x ↦ by
              calc -(s i * -(s j * x * s i) * s j) = (s i * s i) * (s j * s j) * x := by ring
                _ = x := by rw [hs i, hs j, one_mul, one_mul]
          ext ⟨i, hi⟩ ⟨j, hj⟩
          rw [polarizedRealInvolution_diagSign_apply]
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 => simp
          | 1, 0 | 2, 0 | 2, 1 => rfl
          | 0, 1 => exact hpair 0 1 (c 0)
          | 0, 2 => exact hpair 0 2 (c 1)
          | 1, 2 => exact hpair 1 2 (c 2)⟩
      left_inv := fun X ↦ by
        apply Subtype.ext
        have hdiag : ∀ i : Fin 3, X.1 i i = 0 := fun i ↦ by
          have hi : -(s i * X.1 i i * s i) = X.1 i i := by
            rw [← polarizedRealInvolution_diagSign_apply hs X.1 i i]
            exact congrFun (congrFun X.2 i) i
          have hsq : s i * X.1 i i * s i = X.1 i i := by
            calc s i * X.1 i i * s i = (s i * s i) * X.1 i i := by ring
              _ = X.1 i i := by rw [hs i, one_mul]
          rw [hsq] at hi
          have htwo : (2 : k) * X.1 i i = 0 := by
            calc (2 : k) * X.1 i i = X.1 i i + X.1 i i := two_mul (X.1 i i)
              _ = -X.1 i i + X.1 i i := congrArg (· + X.1 i i) hi.symm
              _ = 0 := neg_add_cancel (X.1 i i)
          exact (mul_eq_zero.mp htwo).resolve_left h2
        have hlow : ∀ i j : Fin 3, -(s i * X.1 j i * s j) = X.1 i j := fun i j ↦ by
          rw [← polarizedRealInvolution_diagSign_apply hs X.1 i j]
          exact congrFun (congrFun X.2 i) j
        ext ⟨i, hi⟩ ⟨j, hj⟩
        match i, j with
        | 0, 1 | 0, 2 | 1, 2 => rfl
        | 0, 0 => exact (hdiag 0).symm | 1, 1 => exact (hdiag 1).symm
        | 2, 2 => exact (hdiag 2).symm | 1, 0 => exact hlow 1 0
        | 2, 0 => exact hlow 2 0 | 2, 1 => exact hlow 2 1
      right_inv := fun _ ↦ funext (fin3_all rfl rfl rfl) }
  rw [er.finrank_eq, Module.finrank_fin_fun]
/-- Exact `k`-dimension `3` for the alternating sign involution `diag(1, -1, 1)` when `2 ≠ 0`. -/
theorem finrank_altRealSign_h0_eq_three {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    Module.finrank k
      (polarizedRealH0Submodule (diagSignGL3 (altRealSignVec k) (altRealSignVec_sq_one k))) = 3 :=
  finrank_polarizedRealH0_eq_three h2 (altRealSignVec k) (altRealSignVec_sq_one k)
/-- **Global Split-Place Tangent Sum (Additive `ℕ` Form)** across split places `v ∣ ℓ`. -/
theorem sum_finrank_splitPlaces_eq {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    {g : ℕ} {deg : ι → ℕ} (hdeg : (∑ v : ι, deg v) = g)
    (M : ∀ v : ι, SplitFilteredPhiModule k (deg v))
    (hw : ∀ v : ι, IsDistinctWeightFamily (M v).weights) : (∑ v : ι, Module.finrank k
      ((Fin (deg v) → Matrix (Fin 3) (Fin 3) k) ⧸ flModuleCoboundary (M v))) =
      3 * g + ∑ v : ι, Module.finrank k (flModuleH0 (M v)) := by
  have hterm : ∀ v : ι, Module.finrank k
      ((Fin (deg v) → Matrix (Fin 3) (Fin 3) k) ⧸ flModuleCoboundary (M v)) =
      3 * deg v + Module.finrank k (flModuleH0 (M v)) :=
    fun v ↦ finrank_flSelmer_eq_three_mul_add_h0 (hw v) (frobFilZeroMap (M v))
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hdeg]
/-- **Global Split-Place Tangent Sum (`ℤ` Form)** & **Greenberg–Wiles Virtual Dimension `= 0`**. -/
theorem global_polarized_virtual_dim_zero {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {ι : Type*} [Fintype ι] {g : ℕ} {deg : ι → ℕ} (hdeg : (∑ v : ι, deg v) = g)
    (M : ∀ v : ι, SplitFilteredPhiModule k (deg v))
    (hw : ∀ v : ι, IsDistinctWeightFamily (M v).weights)
    (s : Fin g → Fin 3 → k) (hs : ∀ w : Fin g, ∀ i : Fin 3, s w i * s w i = 1) :
    (∑ v : ι, ((Module.finrank k
        ((Fin (deg v) → Matrix (Fin 3) (Fin 3) k) ⧸ flModuleCoboundary (M v)) : ℤ) -
        (Module.finrank k (flModuleH0 (M v)) : ℤ))) = 3 * (g : ℤ) ∧ (∑ v : ι, ((Module.finrank k
        ((Fin (deg v) → Matrix (Fin 3) (Fin 3) k) ⧸ flModuleCoboundary (M v)) : ℤ) -
        (Module.finrank k (flModuleH0 (M v)) : ℤ))) - (∑ w : Fin g, (Module.finrank k
          (polarizedRealH0Submodule (diagSignGL3 (s w) (hs w))) : ℤ)) = 0 := by
  have hloc : ∀ v : ι, (Module.finrank k
      ((Fin (deg v) → Matrix (Fin 3) (Fin 3) k) ⧸ flModuleCoboundary (M v)) : ℤ) -
      (Module.finrank k (flModuleH0 (M v)) : ℤ) = 3 * (deg v : ℤ) :=
    fun v ↦ sub_finrank_flSelmer_h0_int (hw v) (frobFilZeroMap (M v))
  have hsplit : (∑ v : ι, ((Module.finrank k
      ((Fin (deg v) → Matrix (Fin 3) (Fin 3) k) ⧸ flModuleCoboundary (M v)) : ℤ) -
      (Module.finrank k (flModuleH0 (M v)) : ℤ))) = 3 * (g : ℤ) := by
    simp only [hloc, ← Finset.mul_sum]
    have hdeg_z : (∑ v : ι, (deg v : ℤ)) = (g : ℤ) := by exact_mod_cast hdeg
    rw [hdeg_z]
  have hreal : (∑ w : Fin g, (Module.finrank k
      (polarizedRealH0Submodule (diagSignGL3 (s w) (hs w))) : ℤ)) = 3 * (g : ℤ) := by
    have hrw : ∀ w : Fin g, Module.finrank k
        (polarizedRealH0Submodule (diagSignGL3 (s w) (hs w))) = 3 :=
      fun w ↦ finrank_polarizedRealH0_eq_three h2 (s w) (hs w)
    simp only [hrw, Finset.sum_const, Finset.card_fin]
    ring
  exact ⟨hsplit, by omega⟩

/-! #### Weight-collision sharpness (`w₀ = w₁ < w₂` parabolic and `w₀ = w₁ = w₂` scalar) -/

/-- Parabolic weight-collision predicate `u 0 = u 1 ∧ u 1 < u 2` (`(2, 1)` Levi block). -/
def IsParabolicWeightTriple (u : Fin 3 → ℤ) : Prop := u 0 = u 1 ∧ u 1 < u 2
/-- Family of `(2, 1)` parabolic-collision weights across `d` embeddings. -/
def IsParabolicWeightFamily {d : ℕ} (w : Fin d → Fin 3 → ℤ) : Prop :=
  ∀ τ : Fin d, IsParabolicWeightTriple (w τ)
/-- Scalar weight-collision predicate `u 0 = u 1 ∧ u 1 = u 2`. -/
def IsScalarWeightTriple (u : Fin 3 → ℤ) : Prop := u 0 = u 1 ∧ u 1 = u 2
/-- Family of scalar-collision weights across `d` embeddings. -/
def IsScalarWeightFamily {d : ℕ} (w : Fin d → Fin 3 → ℤ) : Prop :=
  ∀ τ : Fin d, IsScalarWeightTriple (w τ)
/-- Under parabolic weight collision `w₀ = w₁ < w₂` (`1 ≤ d`), `finrank Fil^0 = 7 * d`, the Hodge
quotient drops to `2 * d`, and `finrank L^FL_v = 2 * d + finrank H⁰ < 3 * d + finrank H⁰`. -/
theorem finrank_flSelmer_parabolic {k : Type*} [Field k] {d : ℕ} (hd : 1 ≤ d)
    {w : Fin d → Fin 3 → ℤ} (hw : IsParabolicWeightFamily w)
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    Module.finrank k (filZeroEndSubmodule k w) = 7 * d ∧
      Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ filZeroEndSubmodule k w) = 2 * d ∧
      Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) =
        2 * d + Module.finrank k (flH0Submodule Phi0) ∧
      Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) <
        3 * d + Module.finrank k (flH0Submodule Phi0) := by
  have hblk : ∀ τ : Fin d, Module.finrank k (filZeroWeightBlock k (w τ)) = 7 := fun τ ↦ by
    have h01 : w τ 0 = w τ 1 := (hw τ).1
    have h12 : w τ 1 < w τ 2 := (hw τ).2
    let ep : filZeroWeightBlock k (w τ) ≃ₗ[k] ((Fin 4 → k) × (Fin 3 → k)) :=
      { toFun := fun X ↦ (![X.1 0 0, X.1 0 1, X.1 0 2, X.1 1 0], ![X.1 1 1, X.1 1 2, X.1 2 2])
        map_add' := fun _ _ ↦ Prod.ext
          (by ext ⟨n, hn⟩
              match n with | 0 | 1 | 2 | 3 => rfl)
          (funext (fin3_all rfl rfl rfl))
        map_smul' := fun _ _ ↦ Prod.ext
          (by ext ⟨n, hn⟩
              match n with | 0 | 1 | 2 | 3 => rfl)
          (funext (fin3_all rfl rfl rfl))
        invFun := fun p ↦
          ⟨Matrix.of ![![p.1 0, p.1 1, p.1 2], ![p.1 3, p.2 0, p.2 1], ![0, 0, p.2 2]],
            mem_filZeroWeightBlock_entry_iff.mpr (fin3_all
              (fin3_all (by omega) (by omega) (by omega))
              (fin3_all (by omega) (by omega) (by omega))
              (fin3_all (fun _ ↦ rfl) (fun _ ↦ rfl) (by omega)))⟩
        left_inv := fun X ↦ by
          apply Subtype.ext
          have hent := mem_filZeroWeightBlock_entry_iff.mp X.2
          ext ⟨i, hi⟩ ⟨j, hj⟩
          match i, j with
          | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 2 => rfl
          | 2, 0 => exact (hent 2 0 (by omega)).symm
          | 2, 1 => exact (hent 2 1 h12).symm
        right_inv := fun _ ↦ Prod.ext
          (by ext ⟨n, hn⟩
              match n with | 0 | 1 | 2 | 3 => rfl)
          (funext (fin3_all rfl rfl rfl)) }
    rw [ep.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hfil : Module.finrank k (filZeroEndSubmodule k w) = 7 * d := by
    rw [finrank_filZeroEnd_eq_sum w]
    simp [hblk, Nat.mul_comm]
  have hquot_add := Submodule.finrank_quotient_add_finrank (filZeroEndSubmodule k w)
  rw [hfil, finrank_ambient_end k d] at hquot_add
  have hquot : Module.finrank k
      ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ filZeroEndSubmodule k w) = 2 * d := by omega
  have hsel : Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) =
      2 * d + Module.finrank k (flH0Submodule Phi0) := by
    rw [finrank_flSelmer_eq_quotient_add_h0 Phi0, hquot]
  exact ⟨hfil, hquot, hsel, by omega⟩
/-- Under scalar weight collision `w₀ = w₁ = w₂` (`1 ≤ d`), `Fil^0 = ⊤` (`finrank = 9 * d`) and
`finrank L^FL_v = finrank H⁰ < 3 * d + finrank H⁰`. -/
theorem finrank_flSelmer_scalar {k : Type*} [Field k] {d : ℕ} (hd : 1 ≤ d)
    {w : Fin d → Fin 3 → ℤ} (hw : IsScalarWeightFamily w)
    (Phi0 : filZeroEndSubmodule k w →ₗ[k] (Fin d → Matrix (Fin 3) (Fin 3) k)) :
    filZeroEndSubmodule k w = ⊤ ∧ Module.finrank k (filZeroEndSubmodule k w) = 9 * d ∧
      Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) =
        Module.finrank k (flH0Submodule Phi0) ∧
      Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) <
        3 * d + Module.finrank k (flH0Submodule Phi0) := by
  have htop : filZeroEndSubmodule k w = ⊤ := by
    ext X
    simp only [mem_filZeroEndSubmodule_iff, mem_filZeroWeightBlock_entry_iff, Submodule.mem_top,
      iff_true]
    intro τ
    have h01 := (hw τ).1
    have h12 := (hw τ).2
    exact fin3_all (fin3_all (by omega) (by omega) (by omega))
      (fin3_all (by omega) (by omega) (by omega)) (fin3_all (by omega) (by omega) (by omega))
  have hfil : Module.finrank k (filZeroEndSubmodule k w) = 9 * d := by
    rw [htop, finrank_top, finrank_ambient_end k d]
  have hquot_add := Submodule.finrank_quotient_add_finrank (filZeroEndSubmodule k w)
  rw [hfil, finrank_ambient_end k d] at hquot_add
  have hquot : Module.finrank k
      ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ filZeroEndSubmodule k w) = 0 := by omega
  have hsel : Module.finrank k ((Fin d → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule Phi0) =
      Module.finrank k (flH0Submodule Phi0) := by
    rw [finrank_flSelmer_eq_quotient_add_h0 Phi0, hquot, zero_add]
  exact ⟨htop, hfil, hsel, by omega⟩

/-! #### Split-torus, scalar, and non-semisimple ground instances over `ZMod 5` and `ℚ` -/

/-- General split-torus centralizer dimension `finrank H⁰ = 3` for any `1 ≤ d` when
`M.frobPerm = (finRotate d).symm`, `M.frobMat τ = 1` (`τ ≠ 0`), and `M.frobMat 0 = diag(a)`. -/
theorem finrank_diagTorusH0_eq_three {k : Type*} [Field k] {d : ℕ} (hd : 1 ≤ d)
    (M : SplitFilteredPhiModule k d) (hw : IsDistinctWeightFamily M.weights)
    (hperm : M.frobPerm = (finRotate d).symm) (a : Fin 3 → k)
    (ha01 : a 0 ≠ a 1) (ha02 : a 0 ≠ a 2) (ha12 : a 1 ≠ a 2)
    (hmat0 : (M.frobMat ⟨0, hd⟩).val = Matrix.diagonal a)
    (hmat_ne : ∀ τ : Fin d, τ ≠ ⟨0, hd⟩ → M.frobMat τ = 1) :
    Module.finrank k (flModuleH0 M) = 3 := by
  let e : flModuleH0 M ≃ₗ[k] (Fin 3 → k) :=
    { toFun := fun X i ↦ X.1.1 ⟨0, hd⟩ i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦
        ⟨⟨fun _ ↦ Matrix.diagonal c, by
          rw [mem_filZeroEndSubmodule_iff_upperTri hw]
          exact fun _ _ _ hij ↦ Matrix.diagonal_apply_ne c (ne_of_gt hij)⟩, by
          change _ ∈ flH0Submodule (frobFilZeroMap M)
          rw [mem_flH0Submodule_iff]
          ext τ i j
          by_cases hτ : τ = ⟨0, hd⟩
          · subst hτ
            have hcomm : (M.frobMat ⟨0, hd⟩).val * Matrix.diagonal c =
                Matrix.diagonal c * (M.frobMat ⟨0, hd⟩).val := by
              rw [hmat0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              simp [mul_comm]
            have hconj : (M.frobMat ⟨0, hd⟩).val * Matrix.diagonal c * (M.frobMat ⟨0, hd⟩).inv =
                Matrix.diagonal c := by
              rw [hcomm, Matrix.mul_assoc, (M.frobMat ⟨0, hd⟩).val_inv, Matrix.mul_one]
            exact congrFun (congrFun hconj i) j
          · have hconj : (M.frobMat τ).val * Matrix.diagonal c * (M.frobMat τ).inv =
                Matrix.diagonal c := by
              rw [hmat_ne τ hτ]
              simp
            exact congrFun (congrFun hconj i) j⟩
      left_inv := fun X ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hH0 : frobFilZeroMap M X.1 = X.1.1 := mem_flH0Submodule_iff.mp X.2
        have hconst : ∀ τ : Fin d, X.1.1 τ = X.1.1 ⟨0, hd⟩ :=
          eq_const_of_finRotate_symm_ne_zero hd X.1.1 fun τ hτ ↦ by
            have hτ_eq : (M.frobMat τ).val * X.1.1 (M.frobPerm τ) * (M.frobMat τ).inv = X.1.1 τ :=
              congrFun hH0 τ
            rw [hperm, hmat_ne τ hτ] at hτ_eq
            simpa using hτ_eq.symm
        have hcomm0 : Matrix.diagonal a * X.1.1 ⟨0, hd⟩ = X.1.1 ⟨0, hd⟩ * Matrix.diagonal a := by
          have h0 : (M.frobMat ⟨0, hd⟩).val * X.1.1 (M.frobPerm ⟨0, hd⟩) *
              (M.frobMat ⟨0, hd⟩).inv = X.1.1 ⟨0, hd⟩ := congrFun hH0 ⟨0, hd⟩
          rw [hconst (M.frobPerm ⟨0, hd⟩)] at h0
          calc Matrix.diagonal a * X.1.1 ⟨0, hd⟩ = ((M.frobMat ⟨0, hd⟩).val * X.1.1 ⟨0, hd⟩ *
              (M.frobMat ⟨0, hd⟩).inv) * (M.frobMat ⟨0, hd⟩).val := by
                rw [Matrix.mul_assoc ((M.frobMat ⟨0, hd⟩).val * X.1.1 ⟨0, hd⟩),
                  (M.frobMat ⟨0, hd⟩).inv_val, Matrix.mul_one, hmat0]
            _ = X.1.1 ⟨0, hd⟩ * Matrix.diagonal a := by rw [h0, hmat0]
        have hane : ∀ i j : Fin 3, i ≠ j → a i - a j ≠ 0 := fin3_all
          (fin3_all (fun h ↦ absurd rfl h) (fun _ ↦ sub_ne_zero.mpr ha01)
            (fun _ ↦ sub_ne_zero.mpr ha02))
          (fin3_all (fun _ ↦ sub_ne_zero.mpr ha01.symm) (fun h ↦ absurd rfl h)
            (fun _ ↦ sub_ne_zero.mpr ha12))
          (fin3_all (fun _ ↦ sub_ne_zero.mpr ha02.symm) (fun _ ↦ sub_ne_zero.mpr ha12.symm)
            (fun h ↦ absurd rfl h))
        have hoff : ∀ i j : Fin 3, i ≠ j → X.1.1 ⟨0, hd⟩ i j = 0 := fun i j hij ↦ by
          have hent := congrFun (congrFun hcomm0 i) j
          rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
          have hsub : (a i - a j) * X.1.1 ⟨0, hd⟩ i j = 0 := by
            calc (a i - a j) * X.1.1 ⟨0, hd⟩ i j
                = a i * X.1.1 ⟨0, hd⟩ i j - X.1.1 ⟨0, hd⟩ i j * a j := by ring
              _ = 0 := sub_eq_zero.mpr hent
          exact (mul_eq_zero.mp hsub).resolve_left (hane i j hij)
        ext τ i j
        change Matrix.diagonal (fun m ↦ X.1.1 ⟨0, hd⟩ m m) i j = X.1.1 τ i j
        rw [hconst τ]
        by_cases hij : i = j
        · subst hij
          simp
        · rw [Matrix.diagonal_apply_ne _ hij, hoff i j hij]
      right_inv := fun _ ↦ funext (fin3_all rfl rfl rfl) }
  rw [e.finrank_eq, Module.finrank_fin_fun]
/-- Single-embedding (`d = 1`, `K = ℚ_ℓ`) Fontaine–Laffaille differential
`d⁰(X) = X.1 - A.val * X.1 * A.inv` on `Matrix (Fin 3) (Fin 3) k`. -/
def singleFlDiffZero (k : Type*) [CommRing k] (u : Fin 3 → ℤ)
    (A : Matrix.GeneralLinearGroup (Fin 3) k) :
    filZeroWeightBlock k u →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun X := X.1 - A.val * X.1 * A.inv
  map_add' X Y := by
    change (X.1 + Y.1) - A.val * (X.1 + Y.1) * A.inv =
      (X.1 - A.val * X.1 * A.inv) + (Y.1 - A.val * Y.1 * A.inv)
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c X := by
    change c • X.1 - A.val * (c • X.1) * A.inv = c • (X.1 - A.val * X.1 * A.inv)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
/-- Single-embedding degree-`0` cohomology `H⁰_MF` inside `filZeroWeightBlock k u`. -/
def singleFlH0 (k : Type*) [CommRing k] (u : Fin 3 → ℤ)
    (A : Matrix.GeneralLinearGroup (Fin 3) k) : Submodule k (filZeroWeightBlock k u) :=
  LinearMap.ker (singleFlDiffZero k u A)
/-- Single-embedding coboundary submodule `im(d⁰) ≤ Matrix (Fin 3) (Fin 3) k`. -/
def singleFlCoboundary (k : Type*) [CommRing k] (u : Fin 3 → ℤ)
    (A : Matrix.GeneralLinearGroup (Fin 3) k) : Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  LinearMap.range (singleFlDiffZero k u A)
/-- Single-embedding framed coboundary `im(X ↦ (d⁰ X, X.1)) ≤ M₃(k) × M₃(k)`. -/
def singleFramedCoboundary (k : Type*) [CommRing k] (u : Fin 3 → ℤ)
    (A : Matrix.GeneralLinearGroup (Fin 3) k) :
    Submodule k (Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k) :=
  LinearMap.range ((singleFlDiffZero k u A).prod (filZeroWeightBlock k u).subtype)
/-- Single-embedding (`d = 1`) CHT tangent formula and constant framed dimension `12 = 9 + 3`. -/
theorem finrank_singleFlSelmer_and_framed (k : Type*) [Field k] {u : Fin 3 → ℤ}
    (hu : IsStrictlyIncreasingTriple u) (A : Matrix.GeneralLinearGroup (Fin 3) k) :
    Module.finrank k (Matrix (Fin 3) (Fin 3) k ⧸ singleFlCoboundary k u A) =
      3 + Module.finrank k (singleFlH0 k u A) ∧
      Module.finrank k ((Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k) ⧸
        singleFramedCoboundary k u A) = 12 := by
  have hfil : Module.finrank k (filZeroWeightBlock k u) = 6 := by
    rw [filZeroWeightBlock_eq_upperTri k hu, finrank_upperTriSubmodule k]
  have hm3 : Module.finrank k (Matrix (Fin 3) (Fin 3) k) = 9 := by simp [Module.finrank_matrix]
  have hrn := LinearMap.finrank_range_add_finrank_ker (singleFlDiffZero k u A)
  change Module.finrank k (singleFlCoboundary k u A) + Module.finrank k (singleFlH0 k u A) =
    Module.finrank k (filZeroWeightBlock k u) at hrn
  have hq := Submodule.finrank_quotient_add_finrank (singleFlCoboundary k u A)
  have hinj : Function.Injective
      ((singleFlDiffZero k u A).prod (filZeroWeightBlock k u).subtype) :=
    fun _ _ hXY ↦ Subtype.ext (congrArg Prod.snd hXY)
  have hfr_rn : Module.finrank k (singleFramedCoboundary k u A) =
      Module.finrank k (filZeroWeightBlock k u) := LinearMap.finrank_range_of_inj hinj
  have hfr_q := Submodule.finrank_quotient_add_finrank (singleFramedCoboundary k u A)
  have hprod : Module.finrank k (Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k) = 18 := by
    rw [Module.finrank_prod, hm3]
  omega
/-- Kernel characterization `singleFlDiffZero k u A X = 0 ↔ A.val * X.1 = X.1 * A.val`. -/
theorem singleFlDiffZero_eq_zero_iff_comm {k : Type*} [CommRing k] {u : Fin 3 → ℤ}
    {A : Matrix.GeneralLinearGroup (Fin 3) k} {X : filZeroWeightBlock k u} :
    singleFlDiffZero k u A X = 0 ↔ A.val * X.1 = X.1 * A.val := by
  change X.1 - A.val * X.1 * A.inv = 0 ↔ A.val * X.1 = X.1 * A.val
  rw [sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_assoc, A.val_inv, Matrix.mul_one]⟩
  calc A.val * X.1 = A.val * X.1 * (A.inv * A.val) := by rw [A.inv_val, Matrix.mul_one]
    _ = (A.val * X.1 * A.inv) * A.val := by rw [← Matrix.mul_assoc (A.val * X.1)]
    _ = X.1 * A.val := by rw [← h]
private theorem mem_stdBlock_of_upper {k : Type*} [CommRing k] {M : Matrix (Fin 3) (Fin 3) k}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) :
    M ∈ filZeroWeightBlock k stdWeightTriple := by
  rw [filZeroWeightBlock_eq_upperTri k stdWeightTriple_strictlyIncreasing,
    mem_upperTriSubmodule_iff]
  exact fin3_all (fin3_all (by omega) (by omega) (by omega))
    (fin3_all (fun _ ↦ h10) (by omega) (by omega))
    (fin3_all (fun _ ↦ h20) (fun _ ↦ h21) (by omega))
private theorem finrank_ge_of_witnesses {k : Type*} [DivisionRing k] {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] {n : ℕ} (p : V →ₗ[k] (Fin n → k))
    (hwit : ∀ r : Fin n, ∃ v : V, ∀ s : Fin n, p v s = if s = r then 1 else 0) :
    n ≤ Module.finrank k V := by
  have hsurj : Function.Surjective p := fun c ↦ by
    choose v hv using hwit
    refine ⟨∑ r : Fin n, c r • v r, ?_⟩
    have hfv : ∀ r s : Fin n, p (v r) s = if s = r then 1 else 0 := hv
    ext s
    simp [map_sum, map_smul, Finset.sum_apply, hfv]
  have hrn := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hrn
  omega
private theorem finrank_singleH0_of_witnesses {k : Type*} [Field k] {m n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin 3) k} (hmn : m + n = 6)
    (idxK : Fin n → Fin 3 × Fin 3) (vK : Fin n → singleFlH0 k stdWeightTriple A)
    (hK : ∀ r s : Fin n, (vK r).1.1 (idxK s).1 (idxK s).2 = if s = r then 1 else 0)
    (idxI : Fin m → Fin 3 × Fin 3) (vI : Fin m → filZeroWeightBlock k stdWeightTriple)
    (hI : ∀ r s : Fin m, singleFlDiffZero k stdWeightTriple A (vI r) (idxI s).1 (idxI s).2 =
      if s = r then 1 else 0) : Module.finrank k (singleFlH0 k stdWeightTriple A) = n := by
  let pK : singleFlH0 k stdWeightTriple A →ₗ[k] (Fin n → k) :=
    { toFun := fun X s ↦ X.1.1 (idxK s).1 (idxK s).2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pI : singleFlCoboundary k stdWeightTriple A →ₗ[k] (Fin m → k) :=
    { toFun := fun Y s ↦ Y.1 (idxI s).1 (idxI s).2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hgeK := finrank_ge_of_witnesses pK (fun r ↦ ⟨vK r, hK r⟩)
  have hgeI := finrank_ge_of_witnesses pI
    (fun r ↦ ⟨⟨singleFlDiffZero k stdWeightTriple A (vI r), ⟨vI r, rfl⟩⟩, hI r⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker (singleFlDiffZero k stdWeightTriple A)
  change Module.finrank k (singleFlCoboundary k stdWeightTriple A) +
      Module.finrank k (singleFlH0 k stdWeightTriple A) =
      Module.finrank k (filZeroWeightBlock k stdWeightTriple) at hrn
  have hfil6 : Module.finrank k (filZeroWeightBlock k stdWeightTriple) = 6 := by
    rw [filZeroWeightBlock_eq_upperTri k stdWeightTriple_strictlyIncreasing,
      finrank_upperTriSubmodule k]
  rw [hfil6] at hrn
  omega
/-- Diagonal Frobenius unit `diag(1, 2, 4) ∈ GL₃(ZMod 5)`. -/
def diagFrobGL3ZMod5 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) where
  val := Matrix.diagonal ![1, 2, 4]
  inv := Matrix.diagonal ![1, 3, 4]
  val_inv := by decide
  inv_val := by decide
/-- Ground `SplitFilteredPhiModule` over `ZMod 5` at `d = 2` with `diag(1, 2, 4)` Frobenius. -/
def degTwoSplitModuleZMod5 : SplitFilteredPhiModule (ZMod 5) 2 where
  weights := fun _ ↦ stdWeightTriple
  frobPerm := (finRotate 2).symm
  frobMat := ![diagFrobGL3ZMod5, 1]
/-- Non-diagonal upper-triangular Frobenius `[[1, 1, 0], [0, 2, 1], [0, 0, 4]] ∈ GL₃(ZMod 5)`. -/
def upperFrobGL3ZMod5 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) where
  val := Matrix.of ![![1, 1, 0], ![0, 2, 1], ![0, 0, 4]]
  inv := Matrix.of ![![1, 2, 2], ![0, 3, 3], ![0, 0, 4]]
  val_inv := by decide
  inv_val := by decide
/-- Non-semisimple unipotent Frobenius `[[1, 1, 0], [0, 1, 0], [0, 0, 1]] ∈ GL₃(ZMod 5)`. -/
def unipotentFrobGL3ZMod5 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) where
  val := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![1, 4, 0], ![0, 1, 0], ![0, 0, 1]]
  val_inv := by decide
  inv_val := by decide
/-- Ground parabolic-collision `SplitFilteredPhiModule` over `ℚ` at `d = 2` (`w = (0, 0, 2)`). -/
def parabolicModuleRat : SplitFilteredPhiModule ℚ 2 where
  weights := fun _ ↦ ![0, 0, 2]
  frobPerm := (finRotate 2).symm
  frobMat := fun _ ↦ 1
/-- Ground scalar-collision `SplitFilteredPhiModule` over `ℚ` at `d = 2` (`w = (1, 1, 1)`). -/
def scalarWeightModuleRat : SplitFilteredPhiModule ℚ 2 where
  weights := fun _ ↦ ![1, 1, 1]
  frobPerm := (finRotate 2).symm
  frobMat := fun _ ↦ 1
/-- Fontaine–Laffaille weight verification for `degTwoSplitModuleZMod5` at `ell = 5`. -/
theorem fontaineLaffaille_ground_zmod5 :
    IsFontaineLaffailleFamily 5 degTwoSplitModuleZMod5.weights :=
  ⟨by decide, fun _ ↦ stdWeightTriple_flTriple_five⟩
/-- Parabolic and scalar weight-collision verifications on the `ℚ` ground modules at `d = 2`. -/
theorem weight_collision_ground_rat :
    IsParabolicWeightTriple ![0, 0, 2] ∧ IsParabolicWeightFamily parabolicModuleRat.weights ∧
      IsScalarWeightTriple ![1, 1, 1] ∧ IsScalarWeightFamily scalarWeightModuleRat.weights := by
  have hp : IsParabolicWeightTriple ![0, 0, 2] := by
    dsimp [IsParabolicWeightTriple]
    omega
  have hs : IsScalarWeightTriple ![1, 1, 1] := by
    dsimp [IsScalarWeightTriple]
    omega
  exact ⟨hp, fun _ ↦ hp, hs, fun _ ↦ hs⟩
/-- Exact `d = 2` ground evaluations over `ZMod 5` for `degTwoSplitModuleZMod5`:
`finrank H⁰ = 3`, `finrank L^FL = 9`, and framed tangent `finrank = 15`. -/
theorem finrank_degTwoSplit_ground_zmod5 :
    Module.finrank (ZMod 5) (flModuleH0 degTwoSplitModuleZMod5) = 3 ∧ Module.finrank (ZMod 5)
        ((Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸ flModuleCoboundary degTwoSplitModuleZMod5) =
        9 ∧ Module.finrank (ZMod 5)
        (((Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 5)) × Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸
          flModuleFramedCoboundary degTwoSplitModuleZMod5 0) = 15 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hw := distinctWeight_of_flFamily fontaineLaffaille_ground_zmod5
  have hh0 : Module.finrank (ZMod 5) (flModuleH0 degTwoSplitModuleZMod5) = 3 :=
    finrank_diagTorusH0_eq_three (by decide : 1 ≤ 2) degTwoSplitModuleZMod5 hw rfl
      (![1, 2, 4] : Fin 3 → ZMod 5) (by decide +revert) (by decide +revert) (by decide +revert) rfl
      (by
        intro ⟨n, hn⟩ hτ
        match n with | 0 => exact absurd rfl hτ | 1 => rfl)
  have hsel : Module.finrank (ZMod 5)
      ((Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸ flModuleCoboundary degTwoSplitModuleZMod5) =
      9 := by
    change Module.finrank (ZMod 5) ((Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸
      flCoboundarySubmodule (frobFilZeroMap degTwoSplitModuleZMod5)) = 9
    rw [finrank_flSelmer_eq_three_mul_add_h0 hw (frobFilZeroMap degTwoSplitModuleZMod5)]
    exact congrArg (6 + ·) hh0
  exact ⟨hh0, hsel, finrank_moduleFramedTangent_eq (by decide +revert) degTwoSplitModuleZMod5 hw
    rfl 0⟩
/-- Ground `d = 1` evaluations over `ZMod 5` for `diagFrobGL3ZMod5` (`3`, `6`, framed `12`). -/
theorem finrank_singleDiag_ground_zmod5 :
    Module.finrank (ZMod 5) (singleFlH0 (ZMod 5) stdWeightTriple diagFrobGL3ZMod5) = 3 ∧
      Module.finrank (ZMod 5) (Matrix (Fin 3) (Fin 3) (ZMod 5) ⧸
        singleFlCoboundary (ZMod 5) stdWeightTriple diagFrobGL3ZMod5) = 6 ∧
      Module.finrank (ZMod 5) ((Matrix (Fin 3) (Fin 3) (ZMod 5) × Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸
        singleFramedCoboundary (ZMod 5) stdWeightTriple diagFrobGL3ZMod5) = 12 := by
  let idxD : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (2, 2)]
  let idxU : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
  let vK : Fin 3 → singleFlH0 (ZMod 5) stdWeightTriple diagFrobGL3ZMod5 :=
    ![⟨⟨Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩,
      ⟨⟨Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩,
      ⟨⟨Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩]
  let vI : Fin 3 → filZeroWeightBlock (ZMod 5) stdWeightTriple :=
    ![⟨Matrix.of ![![0, 2, 0], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
      ⟨Matrix.of ![![0, 0, 3], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
      ⟨Matrix.of ![![0, 0, 0], ![0, 0, 2], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩]
  have hK : ∀ r s : Fin 3, (vK r).1.1 (idxD s).1 (idxD s).2 = if s = r then 1 else 0 := by decide
  have hI : ∀ r s : Fin 3, singleFlDiffZero (ZMod 5) stdWeightTriple diagFrobGL3ZMod5 (vI r)
      (idxU s).1 (idxU s).2 = if s = r then 1 else 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hh0 := finrank_singleH0_of_witnesses (m := 3) (n := 3) rfl idxD vK hK idxU vI hI
  have hpair := finrank_singleFlSelmer_and_framed (ZMod 5) stdWeightTriple_strictlyIncreasing
    diagFrobGL3ZMod5
  exact ⟨hh0, by omega, hpair.2⟩
/-- Ground `d = 1` evaluations over `ZMod 5` for scalar Frobenius `1` (`6`, `9`, `9`, `12`). -/
theorem finrank_singleScalar_ground_zmod5 :
    Module.finrank (ZMod 5) (singleFlH0 (ZMod 5) stdWeightTriple 1) = 6 ∧ Module.finrank (ZMod 5)
        (Matrix (Fin 3) (Fin 3) (ZMod 5) ⧸ singleFlCoboundary (ZMod 5) stdWeightTriple 1) = 9 ∧
      Module.finrank (ZMod 5) (singleFlH0 (ZMod 5) ![1, 1, 1] 1) = 9 ∧
      Module.finrank (ZMod 5) ((Matrix (Fin 3) (Fin 3) (ZMod 5) × Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸
        singleFramedCoboundary (ZMod 5) stdWeightTriple 1) = 12 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have htop_std : singleFlH0 (ZMod 5) stdWeightTriple 1 = ⊤ := by
    ext X
    exact ⟨fun _ ↦ trivial, fun _ ↦ singleFlDiffZero_eq_zero_iff_comm.mpr (by simp)⟩
  have hh0_std : Module.finrank (ZMod 5) (singleFlH0 (ZMod 5) stdWeightTriple 1) = 6 := by
    rw [htop_std, finrank_top,
      filZeroWeightBlock_eq_upperTri (ZMod 5) stdWeightTriple_strictlyIncreasing,
      finrank_upperTriSubmodule (ZMod 5)]
  have hpair := finrank_singleFlSelmer_and_framed (ZMod 5) stdWeightTriple_strictlyIncreasing 1
  have htop_sc : singleFlH0 (ZMod 5) ![1, 1, 1] 1 = ⊤ := by
    ext X
    exact ⟨fun _ ↦ trivial, fun _ ↦ singleFlDiffZero_eq_zero_iff_comm.mpr (by simp)⟩
  have hfil_sc : filZeroWeightBlock (ZMod 5) ![1, 1, 1] = ⊤ := by
    ext X
    simp only [mem_filZeroWeightBlock_entry_iff, Submodule.mem_top, iff_true]
    exact fun _ _ hij ↦ absurd hij (by decide +revert)
  have hh0_sc : Module.finrank (ZMod 5) (singleFlH0 (ZMod 5) ![1, 1, 1] 1) = 9 := by
    rw [htop_sc, finrank_top, hfil_sc, finrank_top]
    simp [Module.finrank_matrix]
  exact ⟨hh0_std, by omega, hh0_sc, hpair.2⟩
/-- Ground `d = 1` evaluations over `ZMod 5` for upper (`3`, `6`) and unipotent (`4`, `7`). -/
theorem finrank_upper_unipotent_zmod5 :
    Module.finrank (ZMod 5) (singleFlH0 (ZMod 5) stdWeightTriple upperFrobGL3ZMod5) = 3 ∧
      Module.finrank (ZMod 5) (Matrix (Fin 3) (Fin 3) (ZMod 5) ⧸
        singleFlCoboundary (ZMod 5) stdWeightTriple upperFrobGL3ZMod5) = 6 ∧
      Module.finrank (ZMod 5) (singleFlH0 (ZMod 5) stdWeightTriple unipotentFrobGL3ZMod5) = 4 ∧
      Module.finrank (ZMod 5) (Matrix (Fin 3) (Fin 3) (ZMod 5) ⧸
        singleFlCoboundary (ZMod 5) stdWeightTriple unipotentFrobGL3ZMod5) = 7 := by
  let idxD : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (2, 2)]
  let idxU : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
  let idxN : Fin 4 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (2, 2)]
  let idxT : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (0, 2)]
  let uK : Fin 3 → singleFlH0 (ZMod 5) stdWeightTriple upperFrobGL3ZMod5 :=
    ![⟨⟨Matrix.of ![![1, 4, 2], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩,
      ⟨⟨Matrix.of ![![0, 1, 2], ![0, 1, 2], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩,
      ⟨⟨Matrix.of ![![0, 0, 1], ![0, 0, 3], ![0, 0, 1]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩]
  let uI : Fin 3 → filZeroWeightBlock (ZMod 5) stdWeightTriple :=
    ![⟨Matrix.of ![![0, 2, 3], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
      ⟨Matrix.of ![![0, 0, 3], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
      ⟨Matrix.of ![![0, 0, 4], ![0, 0, 2], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩]
  have huK : ∀ r s : Fin 3, (uK r).1.1 (idxD s).1 (idxD s).2 = if s = r then 1 else 0 := by decide
  have huI : ∀ r s : Fin 3, singleFlDiffZero (ZMod 5) stdWeightTriple upperFrobGL3ZMod5 (uI r)
      (idxU s).1 (idxU s).2 = if s = r then 1 else 0 := by decide
  let nK : Fin 4 → singleFlH0 (ZMod 5) stdWeightTriple unipotentFrobGL3ZMod5 :=
    ![⟨⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩,
      ⟨⟨Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩,
      ⟨⟨Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩,
      ⟨⟨Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], mem_stdBlock_of_upper rfl rfl rfl⟩,
        singleFlDiffZero_eq_zero_iff_comm.mpr (by decide)⟩]
  let nI : Fin 2 → filZeroWeightBlock (ZMod 5) stdWeightTriple :=
    ![⟨Matrix.of ![![0, 0, 0], ![0, 4, 0], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩,
      ⟨Matrix.of ![![0, 0, 0], ![0, 0, 4], ![0, 0, 0]], mem_stdBlock_of_upper rfl rfl rfl⟩]
  have hnK : ∀ r s : Fin 4, (nK r).1.1 (idxN s).1 (idxN s).2 = if s = r then 1 else 0 := by decide
  have hnI : ∀ r s : Fin 2, singleFlDiffZero (ZMod 5) stdWeightTriple unipotentFrobGL3ZMod5 (nI r)
      (idxT s).1 (idxT s).2 = if s = r then 1 else 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hh0_up := finrank_singleH0_of_witnesses (m := 3) (n := 3) rfl idxD uK huK idxU uI huI
  have hh0_uni := finrank_singleH0_of_witnesses (m := 2) (n := 4) rfl idxN nK hnK idxT nI hnI
  have hp_up := finrank_singleFlSelmer_and_framed (ZMod 5) stdWeightTriple_strictlyIncreasing
    upperFrobGL3ZMod5
  have hp_uni := finrank_singleFlSelmer_and_framed (ZMod 5) stdWeightTriple_strictlyIncreasing
    unipotentFrobGL3ZMod5
  exact ⟨hh0_up, by omega, hh0_uni, by omega⟩
/-- Ground `ℚ` evaluations at `d = 2` on `parabolicModuleRat` (`14`) and `scalarWeightModuleRat`. -/
theorem finrank_collision_ground_rat :
    Module.finrank ℚ (filZeroEndSubmodule ℚ parabolicModuleRat.weights) = 14 ∧ Module.finrank ℚ
        ((Fin 2 → Matrix (Fin 3) (Fin 3) ℚ) ⧸ flModuleCoboundary parabolicModuleRat) <
        6 + Module.finrank ℚ (flModuleH0 parabolicModuleRat) ∧
      Module.finrank ℚ (filZeroEndSubmodule ℚ scalarWeightModuleRat.weights) = 18 ∧
      Module.finrank ℚ
        ((Fin 2 → Matrix (Fin 3) (Fin 3) ℚ) ⧸ flModuleCoboundary scalarWeightModuleRat) <
        6 + Module.finrank ℚ (flModuleH0 scalarWeightModuleRat) := by
  have hp := finrank_flSelmer_parabolic (by decide : 1 ≤ 2) weight_collision_ground_rat.2.1
    (frobFilZeroMap parabolicModuleRat)
  have hs := finrank_flSelmer_scalar (by decide : 1 ≤ 2) weight_collision_ground_rat.2.2.2
    (frobFilZeroMap scalarWeightModuleRat)
  exact ⟨hp.1, hp.2.2.2, hs.2.1, hs.2.2.2⟩

end NumberTheory.GaloisDeformation.TangentDimSplit3
