module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import Mathlib.GroupTheory.Perm.Fin

import TauCeti.GroupTheory.Commutator

/-!
# Weyl Monomial Elements and Diagonal Torus Lifts in Stable Steinberg Groups

Building on `PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2`, this module constructs the
Steinberg Weyl elements `w_{ij}(u)` and Steinberg diagonal torus lifts `h_{ij}(u)` inside the
stable Steinberg group `PaperLib.Algebra.KTheory.SteinbergGroup R` over an arbitrary associative
unital ring `R`,
determines their explicit monomial and diagonal matrix images under `SteinbergGroup.toStableGL R`,
establishes the complete root-conjugation calculus of Milnor (*Introduction to Algebraic K-Theory*,
§9, Lemma 9.2), proves opposite-index symmetry, torus telescoping, the fundamental torus commutator
formula over commutative rings, and the finite-rank monomial decomposition `W_m = T_m · s(S_m)`,
and demonstrates by an explicit counterexample over `M₂(ℤ)` that commutativity of `R` is strictly
necessary for the torus multiplicative defect to land in `K₂(R) = ker(toStableGL R)`.

## Main declarations

* `Algebra.KTheory.steinbergWeyl`, `Algebra.KTheory.steinbergTorus`: Weyl monomial elements
  `w_{ij}(u)` and diagonal torus lifts `h_{ij}(u)` in `PaperLib.Algebra.KTheory.SteinbergGroup R`
  (`[Ring R]`),
  with inversion `steinbergWeyl_inv`, unit normalization `steinbergTorus_one`, and functoriality
  `map_steinbergWeyl`, `map_steinbergTorus`.
* `Algebra.KTheory.weylGL`, `Algebra.KTheory.torusDiag`,
  `Algebra.KTheory.toStableGL_steinbergWeyl_of_lt`,
  `Algebra.KTheory.toStableGL_steinbergTorus_of_lt`: finite-size monomial and diagonal matrix
  representatives in `GL (Fin M) R` and compatibility with `SteinbergGroup.toStableGL R`.
* `Algebra.KTheory.steinbergWeyl_conj_gen_disjoint`,
  `Algebra.KTheory.steinbergWeyl_conj_gen_right_left`,
  `Algebra.KTheory.steinbergWeyl_conj_gen_left_left`,
  `Algebra.KTheory.steinbergWeyl_conj_gen_right_right`,
  `Algebra.KTheory.steinbergWeyl_conj_gen_left_right`,
  `Algebra.KTheory.steinbergWeyl_conj_gen_same`,
  `Algebra.KTheory.steinbergWeyl_conj_gen_opp`: full root-conjugation action of `w_{ij}(u)` on
  elementary Steinberg generators `x_{kl}(r)`.
* `Algebra.KTheory.steinbergWeyl_eq_opp`, `Algebra.KTheory.steinbergWeyl_conj_steinbergWeyl_same`,
  `Algebra.KTheory.steinbergTorus_symm`, `Algebra.KTheory.steinbergTorus_mul_steinbergTorus_adj`,
  `Algebra.KTheory.commutatorElement_steinbergTorus_zero_one_zero_two`: opposite-index identities,
  torus root-conjugation and telescoping, and the fundamental commutator identity
  `⁅h_{01}(u), h_{02}(v)⁆ = h_{01}(u) * h_{01}(v) * (h_{01}(u * v))⁻¹`.
* `Algebra.KTheory.torusSubgroup`, `Algebra.KTheory.monomialSubgroup`,
  `Algebra.KTheory.monomialSubgroup_le_normalizer_torusSubgroup`, `Algebra.KTheory.weylLift`,
  `Algebra.KTheory.IsMonomialFor`: finite-rank torus and monomial subgroups of `St(R)`,
  normalization of `T_m` by `W_m`, canonical permutation lift `S_m → St(R)`, and monomial
  coset/root-action invariant `IsMonomialFor`.
* `Algebra.KTheory.exists_steinbergWeyl_torus_rat_witness`,
  `Algebra.KTheory.exists_noncomm_steinbergTorus_defect_not_mem_ker`: concrete non-vacuity
  witnesses over `ℚ` and sharpness of ring commutativity over `M₂(ℤ)`.
-/

public section

noncomputable section

open TauCeti
open PaperLib.Algebra.KTheory.IndexedSteinbergGroup (gen)
open scoped commutatorElement

namespace PaperLib.Algebra.KTheory

/-! ### 1. Steinberg Weyl and Torus Elements -/

section DefinitionsAndMatrices

private lemma units_inv_neg {R : Type*} [Ring R] (u : Rˣ) : (-u)⁻¹ = -u⁻¹ :=
  inv_eq_of_mul_eq_one_right (Units.ext (by simp))

private lemma units_val_inv_neg {R : Type*} [Ring R] (u : Rˣ) :
    (((-u)⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := by
  rw [units_inv_neg]
  rfl

private lemma conj_mul_three {G : Type*} [Group G] (g a b c : G) :
    g * (a * b * c) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) := by
  group

/-- The **Steinberg Weyl element** `w_{ij}(u) = x_{ij}(u) x_{ji}(-u⁻¹) x_{ij}(u)` in
`PaperLib.Algebra.KTheory.SteinbergGroup R` associated to distinct indices `i ≠ j` and a unit `u :
Rˣ`. -/
def steinbergWeyl {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) : SteinbergGroup R :=
  gen hij (u : R) * gen hij.symm (-(↑u⁻¹ : R)) * gen hij (u : R)

/-- Explicit three-factor word unfolding of `Algebra.KTheory.steinbergWeyl`. -/
theorem steinbergWeyl_def {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    steinbergWeyl hij u = gen hij (u : R) * gen hij.symm (-(↑u⁻¹ : R)) * gen hij (u : R) := by
  rfl

/-- The **Steinberg torus element** `h_{ij}(u) = w_{ij}(u) w_{ij}(-1)` in
`PaperLib.Algebra.KTheory.SteinbergGroup R` associated to distinct indices `i ≠ j` and a unit `u :
Rˣ`. -/
def steinbergTorus {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) : SteinbergGroup R :=
  steinbergWeyl hij u * steinbergWeyl hij (-1)

/-- Explicit product unfolding of `Algebra.KTheory.steinbergTorus`. -/
theorem steinbergTorus_def {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    steinbergTorus hij u = steinbergWeyl hij u * steinbergWeyl hij (-1) := by
  rfl

/-- Inverting `steinbergWeyl hij u` negates the unit parameter: `(w_{ij}(u))⁻¹ = w_{ij}(-u)`. -/
@[simp]
theorem steinbergWeyl_inv {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    (steinbergWeyl hij u)⁻¹ = steinbergWeyl hij (-u) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [steinbergWeyl_def, steinbergWeyl_def, units_val_inv_neg, neg_neg, Units.val_neg]
  have hmid : gen hij (u : R) * gen hij (-(u : R)) = 1 := by
    rw [IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero]
  have hopp : gen hij.symm (-(↑u⁻¹ : R)) * gen hij.symm (↑u⁻¹ : R) = 1 := by
    rw [IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel, IndexedSteinbergGroup.gen_zero]
  calc
    gen hij (u : R) * gen hij.symm (-(↑u⁻¹ : R)) * gen hij (u : R) *
        (gen hij (-(u : R)) * gen hij.symm (↑u⁻¹ : R) * gen hij (-(u : R))) =
      gen hij (u : R) *
        (gen hij.symm (-(↑u⁻¹ : R)) * (gen hij (u : R) * gen hij (-(u : R))) *
          gen hij.symm (↑u⁻¹ : R)) *
        gen hij (-(u : R)) := by
      group
    _ = 1 := by
      rw [hmid, mul_one, hopp, mul_one, hmid]

/-- Evaluating `steinbergTorus hij` at `1` gives the identity element of `SteinbergGroup R`. -/
@[simp]
theorem steinbergTorus_one {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) :
    steinbergTorus hij (1 : Rˣ) = 1 := by
  rw [steinbergTorus_def, ← steinbergWeyl_inv, mul_inv_cancel]

/-- Rewriting `steinbergTorus hij u` as `w_{ij}(u) * (w_{ij}(1))⁻¹`. -/
theorem steinbergTorus_eq_mul_inv {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    steinbergTorus hij u = steinbergWeyl hij u * (steinbergWeyl hij 1)⁻¹ := by
  rw [steinbergWeyl_inv, steinbergTorus_def]

private lemma steinbergTorus_conj {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ)
    (x : SteinbergGroup R) :
    steinbergTorus hij u * x * (steinbergTorus hij u)⁻¹ =
      steinbergWeyl hij u * (steinbergWeyl hij (-1) * x * (steinbergWeyl hij (-1))⁻¹) *
        (steinbergWeyl hij u)⁻¹ := by
  rw [steinbergTorus_def]
  group

/-- Functoriality of `steinbergWeyl` along a unital ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_steinbergWeyl {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {i j : ℕ}
    (hij : i ≠ j) (u : Rˣ) :
    SteinbergGroup.map f (steinbergWeyl hij u) = steinbergWeyl hij (Units.map f.toMonoidHom u) := by
  have hinv : (((Units.map f.toMonoidHom u)⁻¹ : Sˣ) : S) = f (↑u⁻¹ : R) := by
    rw [← map_inv (Units.map f.toMonoidHom) u]
    rfl
  rw [steinbergWeyl_def, steinbergWeyl_def, map_mul, map_mul, SteinbergGroup.map_gen,
    SteinbergGroup.map_gen, map_neg, hinv]
  rfl

/-- Functoriality of `steinbergTorus` along a unital ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_steinbergTorus {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {i j : ℕ}
    (hij : i ≠ j) (u : Rˣ) :
    SteinbergGroup.map f (steinbergTorus hij u) =
      steinbergTorus hij (Units.map f.toMonoidHom u) := by
  have hneg : Units.map f.toMonoidHom (-1 : Rˣ) = (-1 : Sˣ) := by
    ext
    simp
  rw [steinbergTorus_def, map_mul, map_steinbergWeyl, map_steinbergWeyl, hneg, steinbergTorus_def]

/-- Finite-size monomial matrix representative `e_{ij}(u) e_{ji}(-u⁻¹) e_{ij}(u)` in
`GL (Fin M) R`. -/
def weylGL {R : Type*} [Ring R] {M : ℕ} {i j : Fin M} (hij : i ≠ j) (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin M) R :=
  transvectionUnit hij (u : R) * transvectionUnit hij.symm (-(↑u⁻¹ : R)) *
    transvectionUnit hij (u : R)

/-- Diagonal unit tuple with `u` at `i`, `u⁻¹` at `j` (when `j ≠ i`), and `1` elsewhere on
`Fin M`. -/
def torusDiag {R : Type*} [Ring R] {M : ℕ} (i j : Fin M) (u : Rˣ) :
    Fin M → Rˣ :=
  fun a ↦ if a = i then u else if a = j then u⁻¹ else 1

/-- Evaluation of `torusDiag` at index `i`. -/
@[simp]
theorem torusDiag_apply_left {R : Type*} [Ring R] {M : ℕ} (i j : Fin M) (u : Rˣ) :
    torusDiag i j u i = u := by
  simp [torusDiag]

/-- Evaluation of `torusDiag` at index `j`. -/
@[simp]
theorem torusDiag_apply_right {R : Type*} [Ring R] {M : ℕ} {i j : Fin M} (hij : i ≠ j) (u : Rˣ) :
    torusDiag i j u j = u⁻¹ := by
  simp [torusDiag, hij.symm]

/-- Evaluation of `torusDiag` away from `i` and `j`. -/
@[simp]
theorem torusDiag_apply_of_ne {R : Type*} [Ring R] {M : ℕ} {i j a : Fin M}
    (hai : a ≠ i) (haj : a ≠ j) (u : Rˣ) :
    torusDiag i j u a = 1 := by
  simp [torusDiag, hai, haj]

/-- Explicit matrix entries of `weylGL hij u` in `Matrix (Fin M) (Fin M) R`: it swaps `i` and `j`
with `+u` at `(i, j)`, `-u⁻¹` at `(j, i)`, and fixes all other coordinates. -/
theorem coe_weylGL_apply {R : Type*} [Ring R] {M : ℕ} {i j : Fin M} (hij : i ≠ j) (u : Rˣ)
    (a b : Fin M) :
    ((weylGL hij u : Matrix.GeneralLinearGroup (Fin M) R) : Matrix (Fin M) (Fin M) R) a b =
      if a = i then (if b = j then (u : R) else 0)
      else if a = j then (if b = i then -(↑u⁻¹ : R) else 0)
      else if a = b then 1 else 0 := by
  have hexpand :
      ((weylGL hij u : Matrix.GeneralLinearGroup (Fin M) R) : Matrix (Fin M) (Fin M) R) =
        1 - Matrix.single i i 1 - Matrix.single j j 1 +
          Matrix.single i j (u : R) - Matrix.single j i (↑u⁻¹ : R) := by
    rw [weylGL, Units.val_mul, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
      coe_transvectionUnit_eq_one_add_single, ← Matrix.single_neg]
    have hij_mul : (Matrix.single i j (u : R) : Matrix (Fin M) (Fin M) R) *
        Matrix.single j i (↑u⁻¹ : R) = Matrix.single i i 1 := by
      rw [Matrix.single_mul_single_same, Units.mul_inv]
    have hji_mul : (Matrix.single j i (↑u⁻¹ : R) : Matrix (Fin M) (Fin M) R) *
        Matrix.single i j (u : R) = Matrix.single j j 1 := by
      rw [Matrix.single_mul_single_same, Units.inv_mul]
    have hii_ij : (Matrix.single i i (1 : R) : Matrix (Fin M) (Fin M) R) *
        Matrix.single i j (u : R) = Matrix.single i j (u : R) := by
      rw [Matrix.single_mul_single_same, one_mul]
    have hij_ij : (Matrix.single i j (u : R) : Matrix (Fin M) (Fin M) R) *
        Matrix.single i j (u : R) = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
    simp only [add_mul, mul_add, mul_neg, neg_mul, one_mul, mul_one, hij_mul, hji_mul, hii_ij,
      hij_ij]
    abel
  rw [congr_fun (congr_fun hexpand a) b]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b j with rfl | hbj
    · simp [hij, hij.symm]
    · simp [hij.symm, hbj, hbj.symm]
  · rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hai, hij]
      · simp [hai, hij, hbi, hbi.symm]
    · simp [hai, haj, hai.symm, haj.symm]

/-- `weylGL hij u` factors in `GL (Fin M) R` as a diagonal matrix times the transposition
matrix `TauCeti.permutationGL (Equiv.swap i j)`. -/
theorem weylGL_eq_diagGL_mul_permutationGL {R : Type*} [Ring R] {M : ℕ} {i j : Fin M}
    (hij : i ≠ j) (u : Rˣ) :
    weylGL hij u =
      diagGL (fun a : Fin M ↦ if a = i then u else if a = j then -u⁻¹ else 1) *
        permutationGL (Equiv.swap i j) := by
  ext a b
  rw [coe_weylGL_apply, coe_mul_permutationGL_apply, diagGL_apply]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b j with rfl | hbj
    · simp [Equiv.swap_apply_right]
    · have hswap : a ≠ Equiv.swap a j b := fun h ↦ hbj <| by
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_self] using congrArg (Equiv.swap a j) h.symm
      simp [hbj, hswap]
  · rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hij.symm, Equiv.swap_apply_left]
      · have hswap : a ≠ Equiv.swap i a b := fun h ↦ hbi <| by
          simpa [Equiv.swap_apply_right, Equiv.swap_apply_self] using
            congrArg (Equiv.swap i a) h.symm
        simp [hij.symm, hbi, hswap]
    · rcases eq_or_ne a b with rfl | hab
      · simp [hai, haj, Equiv.swap_apply_of_ne_of_ne hai haj]
      · have hswap : a ≠ Equiv.swap i j b := fun h ↦ hab <| by
          simpa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hai haj] using
            congrArg (Equiv.swap i j) h
        simp [hai, haj, hab, hswap]

/-- Multiplying `weylGL hij u` by `weylGL hij (-1)` yields `TauCeti.diagGL (torusDiag i j u)`. -/
theorem weylGL_mul_neg_one_eq_diagGL {R : Type*} [Ring R] {M : ℕ} {i j : Fin M}
    (hij : i ≠ j) (u : Rˣ) :
    weylGL hij u * weylGL hij (-1) = diagGL (torusDiag i j u) := by
  let d₁ : Fin M → Rˣ := fun a ↦ if a = i then u else if a = j then -u⁻¹ else 1
  let d₂ : Fin M → Rˣ := fun a ↦ if a = i then -1 else if a = j then -(-1)⁻¹ else 1
  have hcomm : permutationGL (k := R) (Equiv.swap i j) * diagGL d₂ =
      diagGL (fun a ↦ d₂ (Equiv.swap i j a)) * permutationGL (Equiv.swap i j) := by
    simpa only [Equiv.swap_apply_self] using
      (diagGL_mul_permutationGL (k := R) (Equiv.swap i j) (fun a ↦ d₂ (Equiv.swap i j a))).symm
  rw [weylGL_eq_diagGL_mul_permutationGL hij u, weylGL_eq_diagGL_mul_permutationGL hij (-1)]
  change diagGL d₁ * permutationGL (Equiv.swap i j) *
      (diagGL d₂ * permutationGL (Equiv.swap i j)) = diagGL (torusDiag i j u)
  have hassoc : diagGL d₁ * permutationGL (Equiv.swap i j) *
      (diagGL d₂ * permutationGL (Equiv.swap i j)) =
      diagGL (d₁ * fun a ↦ d₂ (Equiv.swap i j a)) := by
    calc
      diagGL d₁ * permutationGL (Equiv.swap i j) * (diagGL d₂ * permutationGL (Equiv.swap i j)) =
        diagGL d₁ * (permutationGL (Equiv.swap i j) * diagGL d₂) *
          permutationGL (Equiv.swap i j) := by
        group
      _ = diagGL d₁ * diagGL (fun a ↦ d₂ (Equiv.swap i j a)) *
          (permutationGL (Equiv.swap i j) * permutationGL (Equiv.swap i j)) := by
        rw [hcomm]
        group
      _ = diagGL (d₁ * fun a ↦ d₂ (Equiv.swap i j a)) := by
        rw [← map_mul diagGL, ← map_mul (permutationGL (k := R)), Equiv.swap_mul_self, map_one,
          mul_one]
  rw [hassoc]
  refine congrArg diagGL (funext fun a ↦ ?_)
  rcases eq_or_ne a i with rfl | hai
  · simp [d₁, d₂, torusDiag, hij.symm]
  · rcases eq_or_ne a j with rfl | haj
    · simp [d₁, d₂, torusDiag, hij.symm]
    · simp [d₁, d₂, torusDiag, hai, haj, Equiv.swap_apply_of_ne_of_ne hai haj]

/-- Image of `steinbergWeyl hij u` in `StableGeneralLinearGroup R` at any matrix size `M`
exceeding both `i` and `j`. -/
theorem toStableGL_steinbergWeyl_of_lt {R : Type*} [Ring R] {i j M : ℕ} (hiM : i < M)
    (hjM : j < M) (hij : i ≠ j) (u : Rˣ) :
    SteinbergGroup.toStableGL R (steinbergWeyl hij u) =
      StableGeneralLinearGroup.of R M
        (weylGL (show (⟨i, hiM⟩ : Fin M) ≠ ⟨j, hjM⟩ from Fin.ne_of_val_ne hij) u) := by
  rw [steinbergWeyl_def, map_mul, map_mul, SteinbergGroup.toStableGL_gen_of_lt hiM hjM hij,
    SteinbergGroup.toStableGL_gen_of_lt hjM hiM hij.symm, ← map_mul, ← map_mul]
  rfl

/-- Image of `steinbergTorus hij u` in `StableGeneralLinearGroup R` at any matrix size `M`
exceeding both `i` and `j`. -/
theorem toStableGL_steinbergTorus_of_lt {R : Type*} [Ring R] {i j M : ℕ} (hiM : i < M)
    (hjM : j < M) (hij : i ≠ j) (u : Rˣ) :
    SteinbergGroup.toStableGL R (steinbergTorus hij u) =
      StableGeneralLinearGroup.of R M
        (diagGL (torusDiag ⟨i, hiM⟩ ⟨j, hjM⟩ u)) := by
  rw [steinbergTorus_def, map_mul, toStableGL_steinbergWeyl_of_lt hiM hjM hij u,
    toStableGL_steinbergWeyl_of_lt hiM hjM hij (-1), ← map_mul, weylGL_mul_neg_one_eq_diagGL]

end DefinitionsAndMatrices

/-! ### 2. Root Conjugation, Opposite Symmetry, and Torus Commutator Identities -/

section RootConjugation

/-- Conjugating `x_{kl}(r)` (`k, l ∉ {i, j}`) by `w_{ij}(u)` fixes `x_{kl}(r)`. -/
theorem steinbergWeyl_conj_gen_disjoint {R : Type*} [Ring R] {i j k l : ℕ} (hij : i ≠ j)
    (hkl : k ≠ l) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (u : Rˣ) (r : R) :
    steinbergWeyl hij u * gen hkl r * (steinbergWeyl hij u)⁻¹ = gen hkl r := by
  have hc₁ := IndexedSteinbergGroup.commute_gen hij hkl hkj.symm hli.symm (u : R) r
  have hc₂ := IndexedSteinbergGroup.commute_gen hij.symm hkl hki.symm hlj.symm (-(↑u⁻¹ : R)) r
  have hcomm : Commute (steinbergWeyl hij u) (gen hkl r) := by
    rw [steinbergWeyl_def]
    exact (hc₁.mul_left hc₂).mul_left hc₁
  rw [hcomm.eq, mul_inv_cancel_right]

/-- Conjugating `x_{jl}(r)` (`l ∉ {i, j}`) by `w_{ij}(u)` gives `x_{il}(u * r)`. -/
theorem steinbergWeyl_conj_gen_right_left {R : Type*} [Ring R] {i j l : ℕ} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (u : Rˣ) (r : R) :
    steinbergWeyl hij u * gen hjl r * (steinbergWeyl hij u)⁻¹ = gen hil ((u : R) * r) := by
  set x := gen hij (u : R)
  set y := gen hij.symm (-(↑u⁻¹ : R))
  set z := gen hjl r
  set t := gen hil ((u : R) * r)
  have hconj_id : ∀ a b : SteinbergGroup R, a * b * a⁻¹ = ⁅a, b⁆ * b := fun a b ↦ by
    rw [commutatorElement_def]
    group
  have hxz : x * z * x⁻¹ = t * z := by
    rw [hconj_id, IndexedSteinbergGroup.commutatorElement_gen hij hjl hil]
  have hyt : y * t * y⁻¹ = z⁻¹ * t := by
    have hmul : (-(↑u⁻¹ : R)) * ((u : R) * r) = -r := by
      rw [← mul_assoc, neg_mul, Units.inv_mul, neg_one_mul]
    rw [hconj_id, IndexedSteinbergGroup.commutatorElement_gen hij.symm hil hjl, hmul,
      ← IndexedSteinbergGroup.gen_inv]
  have hyz := IndexedSteinbergGroup.commute_gen hij.symm hjl hij hjl (-(↑u⁻¹ : R)) r
  have htz := IndexedSteinbergGroup.commute_gen hil hjl hjl.symm hil ((u : R) * r) r
  have hxt := IndexedSteinbergGroup.commute_gen hij hil hij.symm hil (u : R) ((u : R) * r)
  rw [steinbergWeyl_def]
  calc
    (x * y * x) * z * (x * y * x)⁻¹ = x * (y * (x * z * x⁻¹) * y⁻¹) * x⁻¹ := by group
    _ = x * ((y * t * y⁻¹) * (y * z * y⁻¹)) * x⁻¹ := by
      rw [hxz]
      group
    _ = x * t * x⁻¹ := by
      rw [hyt, hyz.eq, mul_inv_cancel_right, mul_assoc z⁻¹, htz.eq, inv_mul_cancel_left]
    _ = t := by rw [hxt.eq, mul_inv_cancel_right]

/-- Conjugating `x_{il}(r)` (`l ∉ {i, j}`) by `w_{ij}(u)` gives `x_{jl}(-u⁻¹ * r)`. -/
theorem steinbergWeyl_conj_gen_left_left {R : Type*} [Ring R] {i j l : ℕ} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (u : Rˣ) (r : R) :
    steinbergWeyl hij u * gen hil r * (steinbergWeyl hij u)⁻¹ = gen hjl (-(↑u⁻¹ : R) * r) := by
  have hback := steinbergWeyl_conj_gen_right_left hij hjl hil (-u) (-(↑u⁻¹ : R) * r)
  have hmul : ((-u : Rˣ) : R) * (-(↑u⁻¹ : R) * r) = r := by
    rw [Units.val_neg, ← mul_assoc, neg_mul_neg, Units.mul_inv, one_mul]
  rw [hmul, ← steinbergWeyl_inv hij u, inv_inv] at hback
  rw [← hback]
  group

/-- Conjugating `x_{kj}(r)` (`k ∉ {i, j}`) by `w_{ij}(u)` gives `x_{ki}(r * u⁻¹)`. -/
theorem steinbergWeyl_conj_gen_right_right {R : Type*} [Ring R] {i j k : ℕ} (hij : i ≠ j)
    (hkj : k ≠ j) (hki : k ≠ i) (u : Rˣ) (r : R) :
    steinbergWeyl hij u * gen hkj r * (steinbergWeyl hij u)⁻¹ = gen hki (r * (↑u⁻¹ : R)) := by
  set x := gen hij (u : R)
  set y := gen hij.symm (-(↑u⁻¹ : R))
  set z := gen hkj r
  set t := gen hki (r * (↑u⁻¹ : R))
  have hconj_id : ∀ a b : SteinbergGroup R, a * b * a⁻¹ = ⁅b, a⁆⁻¹ * b := fun a b ↦ by
    rw [← commutatorElement_inv, commutatorElement_def]
    group
  have hxz : Commute x z := IndexedSteinbergGroup.commute_gen hij hkj hkj.symm hij (u : R) r
  have hyz : y * z * y⁻¹ = t * z := by
    rw [hconj_id, IndexedSteinbergGroup.commutatorElement_gen hkj hij.symm hki,
      IndexedSteinbergGroup.gen_inv, mul_neg, neg_neg]
  have hxt : x * t * x⁻¹ = z⁻¹ * t := by
    have hmul : (r * (↑u⁻¹ : R)) * (u : R) = r := by rw [mul_assoc, Units.inv_mul, mul_one]
    rw [hconj_id, IndexedSteinbergGroup.commutatorElement_gen hki hij hkj, hmul,
      IndexedSteinbergGroup.gen_inv, ← IndexedSteinbergGroup.gen_inv]
  have htz : Commute t z :=
    IndexedSteinbergGroup.commute_gen hki hkj hki.symm hkj (r * (↑u⁻¹ : R)) r
  rw [steinbergWeyl_def]
  calc
    (x * y * x) * z * (x * y * x)⁻¹ = x * (y * (x * z * x⁻¹) * y⁻¹) * x⁻¹ := by group
    _ = x * (t * z) * x⁻¹ := by rw [hxz.eq, mul_inv_cancel_right, hyz]
    _ = (x * t * x⁻¹) * (x * z * x⁻¹) := by group
    _ = (z⁻¹ * t) * z := by rw [hxt, hxz.eq, mul_inv_cancel_right]
    _ = t := by rw [mul_assoc, htz.eq, inv_mul_cancel_left]

/-- Conjugating `x_{ki}(r)` (`k ∉ {i, j}`) by `w_{ij}(u)` gives `x_{kj}(-(r * u))`. -/
theorem steinbergWeyl_conj_gen_left_right {R : Type*} [Ring R] {i j k : ℕ} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (u : Rˣ) (r : R) :
    steinbergWeyl hij u * gen hki r * (steinbergWeyl hij u)⁻¹ = gen hkj (-(r * (u : R))) := by
  have hback := steinbergWeyl_conj_gen_right_right hij hkj hki (-u) (-(r * (u : R)))
  have hmul : -(r * (u : R)) * (((-u)⁻¹ : Rˣ) : R) = r := by
    rw [units_val_inv_neg, neg_mul_neg, mul_assoc, Units.mul_inv, mul_one]
  rw [hmul, ← steinbergWeyl_inv hij u, inv_inv] at hback
  rw [← hback]
  group

/-- Conjugating `x_{ij}(r)` by `w_{ij}(u)` gives `x_{ji}(-u⁻¹ * r * u⁻¹)`. -/
theorem steinbergWeyl_conj_gen_same {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ)
    (r : R) :
    steinbergWeyl hij u * gen hij r * (steinbergWeyl hij u)⁻¹ =
      gen hij.symm (-(↑u⁻¹ : R) * r * (↑u⁻¹ : R)) := by
  let m := max i j + 1
  have him : i ≠ m := by omega
  have hjm : j ≠ m := by omega
  have hsplit : gen hij r = ⁅gen him r, gen hjm.symm (1 : R)⁆ := by
    rw [IndexedSteinbergGroup.commutatorElement_gen him hjm.symm hij r 1, mul_one]
  have hcomm_conj : ∀ a b g : SteinbergGroup R, g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
    intro a b g
    rw [commutatorElement_def, commutatorElement_def]
    group
  rw [hsplit, hcomm_conj, steinbergWeyl_conj_gen_left_left hij him hjm u r,
    steinbergWeyl_conj_gen_right_right hij hjm.symm him.symm u 1, one_mul,
    IndexedSteinbergGroup.commutatorElement_gen hjm him.symm hij.symm]

/-- Conjugating `x_{ji}(r)` by `w_{ij}(u)` gives `x_{ij}(-u * r * u)`. -/
theorem steinbergWeyl_conj_gen_opp {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ)
    (r : R) :
    steinbergWeyl hij u * gen hij.symm r * (steinbergWeyl hij u)⁻¹ =
      gen hij (-(u : R) * r * (u : R)) := by
  have hback := steinbergWeyl_conj_gen_same hij (-u) (-(u : R) * r * (u : R))
  have hmul : -(((-u)⁻¹ : Rˣ) : R) * (-(u : R) * r * (u : R)) * (((-u)⁻¹ : Rˣ) : R) = r := by
    rw [units_val_inv_neg, neg_neg]
    calc
      (↑u⁻¹ : R) * (-(u : R) * r * (u : R)) * -(↑u⁻¹ : R) =
        (((↑u⁻¹ : R) * (u : R)) * r) * ((u : R) * (↑u⁻¹ : R)) := by simp [mul_assoc]
      _ = r := by rw [Units.inv_mul, one_mul, Units.mul_inv, mul_one]
  rw [hmul, ← steinbergWeyl_inv hij u, inv_inv] at hback
  rw [← hback]
  group

/-- Opposite-index symmetry of Steinberg Weyl elements: `w_{ij}(u) = w_{ji}(-u⁻¹)`. -/
theorem steinbergWeyl_eq_opp {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    steinbergWeyl hij u = steinbergWeyl hij.symm (-u⁻¹) := by
  have hconj := steinbergWeyl_conj_gen_same hij u (u : R)
  rw [neg_mul, Units.inv_mul, neg_one_mul] at hconj
  have hshift := mul_inv_eq_iff_eq_mul.mp hconj
  have hinv_inv : -(((-u⁻¹)⁻¹ : Rˣ) : R) = (u : R) := by rw [units_val_inv_neg, inv_inv, neg_neg]
  apply mul_right_cancel (b := gen hij (u : R))
  rw [hshift, steinbergWeyl_def hij u, steinbergWeyl_def hij.symm (-u⁻¹), Units.val_neg, hinv_inv]
  group

/-- Conjugating `w_{ij}(v)` by `w_{ij}(u)` gives `w_{ij}(u * v⁻¹ * u)`. -/
theorem steinbergWeyl_conj_steinbergWeyl_same {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j)
    (u v : Rˣ) :
    steinbergWeyl hij u * steinbergWeyl hij v * (steinbergWeyl hij u)⁻¹ =
      steinbergWeyl hij (u * v⁻¹ * u) := by
  let t : Rˣ := -u⁻¹ * v * u⁻¹
  have ht_val : (t : R) = -(↑u⁻¹ : R) * (v : R) * (↑u⁻¹ : R) := by simp [t, mul_assoc]
  have ht_inv : -t⁻¹ = u * v⁻¹ * u := Units.ext (by simp [t, mul_inv_rev, mul_assoc])
  have ht_inv_val : -(↑t⁻¹ : R) = -(u : R) * (-(↑v⁻¹ : R)) * (u : R) := by
    have h1 := congrArg Units.val ht_inv
    simp only [Units.val_neg, Units.val_mul] at h1
    rw [h1]
    simp [mul_assoc]
  rw [steinbergWeyl_def hij v, conj_mul_three, steinbergWeyl_conj_gen_same,
    steinbergWeyl_conj_gen_opp, ← ht_val, ← ht_inv_val, ← steinbergWeyl_def hij.symm t,
    steinbergWeyl_eq_opp hij.symm t, ht_inv]

/-- Conjugating `w_{jl}(v)` (`l ∉ {i, j}`) by `w_{ij}(u)` gives `w_{il}(u * v)`. -/
theorem steinbergWeyl_conj_steinbergWeyl_right_left {R : Type*} [Ring R] {i j l : ℕ}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (u v : Rˣ) :
    steinbergWeyl hij u * steinbergWeyl hjl v * (steinbergWeyl hij u)⁻¹ =
      steinbergWeyl hil (u * v) := by
  have hinv_mul : -(↑v⁻¹ : R) * (↑u⁻¹ : R) = -(((u * v)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, Units.val_mul, neg_mul]
  rw [steinbergWeyl_def hjl v, conj_mul_three, steinbergWeyl_conj_gen_right_left hij hjl hil u,
    steinbergWeyl_conj_gen_right_right hij hjl.symm hil.symm u, hinv_mul]
  rfl

/-- Identity `w_{ij}(-v) * w_{ij}(1) = (h_{ij}(v⁻¹))⁻¹` in `SteinbergGroup R`. -/
theorem steinbergWeyl_neg_mul_one {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (v : Rˣ) :
    steinbergWeyl hij (-v) * steinbergWeyl hij 1 = (steinbergTorus hij v⁻¹)⁻¹ := by
  have hconj := steinbergWeyl_conj_steinbergWeyl_same hij 1 (-v⁻¹)
  rw [one_mul, mul_one, units_inv_neg, inv_inv] at hconj
  rw [steinbergTorus_def, mul_inv_rev, steinbergWeyl_inv, steinbergWeyl_inv, neg_neg,
    (mul_inv_eq_iff_eq_mul.mp hconj).symm]

/-- Opposite-index inversion of Steinberg torus elements: `h_{ji}(u) = (h_{ij}(u))⁻¹`. -/
theorem steinbergTorus_symm {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    steinbergTorus hij.symm u = (steinbergTorus hij u)⁻¹ := by
  have hneg_one : -((-1 : Rˣ)⁻¹) = (1 : Rˣ) := Units.ext (by simp)
  rw [steinbergTorus_def, steinbergWeyl_eq_opp hij.symm u, steinbergWeyl_eq_opp hij.symm (-1),
    hneg_one]
  simpa only [inv_inv] using steinbergWeyl_neg_mul_one hij u⁻¹

/-- Conjugating `x_{kl}(r)` (`k, l ∉ {i, j}`) by `h_{ij}(u)` fixes `x_{kl}(r)`. -/
theorem steinbergTorus_conj_gen_disjoint {R : Type*} [Ring R] {i j k l : ℕ} (hij : i ≠ j)
    (hkl : k ≠ l) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (u : Rˣ) (r : R) :
    steinbergTorus hij u * gen hkl r * (steinbergTorus hij u)⁻¹ = gen hkl r := by
  rw [steinbergTorus_conj, steinbergWeyl_conj_gen_disjoint hij hkl hki hkj hli hlj (-1) r,
    steinbergWeyl_conj_gen_disjoint hij hkl hki hkj hli hlj u r]

/-- Conjugating `x_{il}(r)` (`l ∉ {i, j}`) by `h_{ij}(u)` gives `x_{il}(u * r)`. -/
theorem steinbergTorus_conj_gen_left_left {R : Type*} [Ring R] {i j l : ℕ} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (u : Rˣ) (r : R) :
    steinbergTorus hij u * gen hil r * (steinbergTorus hij u)⁻¹ = gen hil ((u : R) * r) := by
  rw [steinbergTorus_conj, steinbergWeyl_conj_gen_left_left hij hil hjl (-1) r,
    steinbergWeyl_conj_gen_right_left hij hjl hil u]
  simp

/-- Conjugating `x_{jl}(r)` (`l ∉ {i, j}`) by `h_{ij}(u)` gives `x_{jl}(u⁻¹ * r)`. -/
theorem steinbergTorus_conj_gen_right_left {R : Type*} [Ring R] {i j l : ℕ} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (u : Rˣ) (r : R) :
    steinbergTorus hij u * gen hjl r * (steinbergTorus hij u)⁻¹ = gen hjl ((↑u⁻¹ : R) * r) := by
  rw [steinbergTorus_conj, steinbergWeyl_conj_gen_right_left hij hjl hil (-1) r,
    steinbergWeyl_conj_gen_left_left hij hil hjl u]
  simp

/-- Conjugating `x_{ki}(r)` (`k ∉ {i, j}`) by `h_{ij}(u)` gives `x_{ki}(r * u⁻¹)`. -/
theorem steinbergTorus_conj_gen_left_right {R : Type*} [Ring R] {i j k : ℕ} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (u : Rˣ) (r : R) :
    steinbergTorus hij u * gen hki r * (steinbergTorus hij u)⁻¹ = gen hki (r * (↑u⁻¹ : R)) := by
  rw [steinbergTorus_conj, steinbergWeyl_conj_gen_left_right hij hki hkj (-1) r,
    steinbergWeyl_conj_gen_right_right hij hkj hki u]
  simp

/-- Conjugating `x_{kj}(r)` (`k ∉ {i, j}`) by `h_{ij}(u)` gives `x_{kj}(r * u)`. -/
theorem steinbergTorus_conj_gen_right_right {R : Type*} [Ring R] {i j k : ℕ} (hij : i ≠ j)
    (hkj : k ≠ j) (hki : k ≠ i) (u : Rˣ) (r : R) :
    steinbergTorus hij u * gen hkj r * (steinbergTorus hij u)⁻¹ = gen hkj (r * (u : R)) := by
  rw [steinbergTorus_conj, steinbergWeyl_conj_gen_right_right hij hkj hki (-1) r,
    steinbergWeyl_conj_gen_left_right hij hki hkj u]
  simp

/-- Conjugating `x_{ij}(r)` by `h_{ij}(u)` gives `x_{ij}(u * r * u)`. -/
theorem steinbergTorus_conj_gen_same {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ)
    (r : R) :
    steinbergTorus hij u * gen hij r * (steinbergTorus hij u)⁻¹ =
      gen hij ((u : R) * r * (u : R)) := by
  rw [steinbergTorus_conj, steinbergWeyl_conj_gen_same hij (-1) r, steinbergWeyl_conj_gen_opp hij u]
  simp

/-- Conjugating `x_{ji}(r)` by `h_{ij}(u)` gives `x_{ji}(u⁻¹ * r * u⁻¹)`. -/
theorem steinbergTorus_conj_gen_opp {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ)
    (r : R) :
    steinbergTorus hij u * gen hij.symm r * (steinbergTorus hij u)⁻¹ =
      gen hij.symm ((↑u⁻¹ : R) * r * (↑u⁻¹ : R)) := by
  rw [steinbergTorus_conj, steinbergWeyl_conj_gen_opp hij (-1) r, steinbergWeyl_conj_gen_same hij u]
  simp

/-- Conjugating `w_{ij}(u)` by `w_{kj}(1)` (`k ∉ {i, j}`) shifts the second index to `w_{ik}(u)`. -/
theorem steinbergWeyl_one_conj_steinbergWeyl_right {R : Type*} [Ring R] {i j k : ℕ}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) (u : Rˣ) :
    steinbergWeyl hkj 1 * steinbergWeyl hij u * (steinbergWeyl hkj 1)⁻¹ = steinbergWeyl hik u := by
  rw [steinbergWeyl_def hij u, conj_mul_three, steinbergWeyl_conj_gen_right_right hkj hij hik 1,
    steinbergWeyl_conj_gen_right_left hkj hij.symm hik.symm 1]
  simp [steinbergWeyl_def hik u]

/-- Conjugating `w_{ij}(u)` by `w_{ki}(1)` (`k ∉ {i, j}`) shifts the first index to `w_{kj}(u)`. -/
theorem steinbergWeyl_one_conj_steinbergWeyl_left {R : Type*} [Ring R] {i j k : ℕ}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (u : Rˣ) :
    steinbergWeyl hki 1 * steinbergWeyl hij u * (steinbergWeyl hki 1)⁻¹ = steinbergWeyl hkj u := by
  rw [steinbergWeyl_def hij u, conj_mul_three, steinbergWeyl_conj_gen_right_left hki hij hkj 1,
    steinbergWeyl_conj_gen_right_right hki hij.symm hkj.symm 1]
  simp [steinbergWeyl_def hkj u]

/-- Conjugating `h_{ij}(u)` by `w_{kj}(1)` (`k ∉ {i, j}`) shifts the second index to `h_{ik}(u)`. -/
theorem steinbergWeyl_one_conj_steinbergTorus_right {R : Type*} [Ring R] {i j k : ℕ}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) (u : Rˣ) :
    steinbergWeyl hkj 1 * steinbergTorus hij u * (steinbergWeyl hkj 1)⁻¹ =
      steinbergTorus hik u := by
  have hmul : steinbergWeyl hkj 1 * steinbergTorus hij u * (steinbergWeyl hkj 1)⁻¹ =
      (steinbergWeyl hkj 1 * steinbergWeyl hij u * (steinbergWeyl hkj 1)⁻¹) *
        (steinbergWeyl hkj 1 * steinbergWeyl hij (-1) * (steinbergWeyl hkj 1)⁻¹) := by
    rw [steinbergTorus_def hij u]
    group
  rw [hmul, steinbergWeyl_one_conj_steinbergWeyl_right hij hkj hik u,
    steinbergWeyl_one_conj_steinbergWeyl_right hij hkj hik (-1), ← steinbergTorus_def]

/-- Conjugating `h_{ij}(u)` by `w_{ki}(1)` (`k ∉ {i, j}`) shifts the first index to `h_{kj}(u)`. -/
theorem steinbergWeyl_one_conj_steinbergTorus_left {R : Type*} [Ring R] {i j k : ℕ}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (u : Rˣ) :
    steinbergWeyl hki 1 * steinbergTorus hij u * (steinbergWeyl hki 1)⁻¹ =
      steinbergTorus hkj u := by
  have hmul : steinbergWeyl hki 1 * steinbergTorus hij u * (steinbergWeyl hki 1)⁻¹ =
      (steinbergWeyl hki 1 * steinbergWeyl hij u * (steinbergWeyl hki 1)⁻¹) *
        (steinbergWeyl hki 1 * steinbergWeyl hij (-1) * (steinbergWeyl hki 1)⁻¹) := by
    rw [steinbergTorus_def hij u]
    group
  rw [hmul, steinbergWeyl_one_conj_steinbergWeyl_left hij hki hkj u,
    steinbergWeyl_one_conj_steinbergWeyl_left hij hki hkj (-1), ← steinbergTorus_def]

/-- Exact telescoping law `h_{jk}(u) * h_{ij}(u) = h_{ik}(u)` in `SteinbergGroup R` for pairwise
distinct indices `i, j, k`. -/
theorem steinbergTorus_mul_steinbergTorus_adj {R : Type*} [Ring R] {i j k : ℕ}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u : Rˣ) :
    steinbergTorus hjk u * steinbergTorus hij u = steinbergTorus hik u := by
  have hconj_weyl : steinbergTorus hij u * steinbergWeyl hjk.symm 1 *
      (steinbergTorus hij u)⁻¹ = steinbergWeyl hjk.symm u := by
    rw [steinbergWeyl_def hjk.symm 1, conj_mul_three]
    simp only [Units.val_one, inv_one]
    rw [steinbergTorus_conj_gen_right_right hij hjk.symm hik.symm u 1,
      steinbergTorus_conj_gen_right_left hij hjk hik u (-1)]
    simp [steinbergWeyl_def hjk.symm u]
  have hconj_inv : steinbergWeyl hjk.symm 1 * (steinbergTorus hij u)⁻¹ *
      (steinbergWeyl hjk.symm 1)⁻¹ = (steinbergTorus hik u)⁻¹ := by
    rw [← steinbergWeyl_one_conj_steinbergTorus_right hij hjk.symm hik u]
    group
  have hcomm_eq : (steinbergTorus hjk u)⁻¹ = steinbergTorus hij u * (steinbergTorus hik u)⁻¹ := by
    rw [← steinbergTorus_symm hjk u, steinbergTorus_eq_mul_inv hjk.symm u, ← hconj_weyl]
    calc
      (steinbergTorus hij u * steinbergWeyl hjk.symm 1 * (steinbergTorus hij u)⁻¹) *
          (steinbergWeyl hjk.symm 1)⁻¹ =
        steinbergTorus hij u *
          (steinbergWeyl hjk.symm 1 * (steinbergTorus hij u)⁻¹ *
            (steinbergWeyl hjk.symm 1)⁻¹) := by
        group
      _ = steinbergTorus hij u * (steinbergTorus hik u)⁻¹ := by rw [hconj_inv]
  calc
    steinbergTorus hjk u * steinbergTorus hij u =
        ((steinbergTorus hjk u)⁻¹)⁻¹ * steinbergTorus hij u := by rw [inv_inv]
    _ = (steinbergTorus hij u * (steinbergTorus hik u)⁻¹)⁻¹ * steinbergTorus hij u := by
        rw [hcomm_eq]
    _ = steinbergTorus hik u := by group

/-- Over a commutative ring `R`, conjugating `w_{ij}(v)` by `h_{ik}(u)` (`i, j, k` pairwise
distinct) rescales the Weyl parameter to `w_{ij}(u * v)`. -/
theorem steinbergTorus_conj_steinbergWeyl_left {R : Type*} [CommRing R] {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : Rˣ) :
    steinbergTorus hik u * steinbergWeyl hij v * (steinbergTorus hik u)⁻¹ =
      steinbergWeyl hij (u * v) := by
  have hinv_mul : -(↑v⁻¹ : R) * (↑u⁻¹ : R) = -(((u * v)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, Units.val_mul, neg_mul]
  rw [steinbergWeyl_def hij v, conj_mul_three,
    steinbergTorus_conj_gen_left_left hik hij hjk.symm u (v : R),
    steinbergTorus_conj_gen_left_right hik hij.symm hjk u (-(↑v⁻¹ : R)), hinv_mul]
  rfl

/-- Special case `h_{02}(u) * w_{01}(v) * (h_{02}(u))⁻¹ = w_{01}(u * v)` over `[CommRing R]`. -/
theorem steinbergTorus_zero_two_conj_steinbergWeyl_zero_one {R : Type*} [CommRing R]
    (u v : Rˣ) :
    steinbergTorus (by decide : 0 ≠ 2) u * steinbergWeyl Nat.zero_ne_one v *
        (steinbergTorus (by decide : 0 ≠ 2) u)⁻¹ =
      steinbergWeyl Nat.zero_ne_one (u * v) :=
  steinbergTorus_conj_steinbergWeyl_left Nat.zero_ne_one (by decide) (by decide) u v

/-- Over `[CommRing R]`, for pairwise distinct `i, j, k`, the commutator `⁅h_{ij}(u), h_{ik}(v)⁆`
equals the multiplicative defect `h_{ij}(u) * h_{ij}(v) * (h_{ij}(u * v))⁻¹`. -/
theorem commutatorElement_steinbergTorus_left {R : Type*} [CommRing R] {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : Rˣ) :
    ⁅steinbergTorus hij u, steinbergTorus hik v⁆ =
      steinbergTorus hij u * steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹ := by
  have hconj_torus : steinbergTorus hik v * steinbergTorus hij u * (steinbergTorus hik v)⁻¹ =
      steinbergTorus hij (v * u) * (steinbergTorus hij v)⁻¹ := by
    have hmul : steinbergTorus hik v * steinbergTorus hij u * (steinbergTorus hik v)⁻¹ =
        (steinbergTorus hik v * steinbergWeyl hij u * (steinbergTorus hik v)⁻¹) *
          (steinbergTorus hik v * steinbergWeyl hij (-1) * (steinbergTorus hik v)⁻¹) := by
      rw [steinbergTorus_def hij u]
      group
    have hv : (steinbergWeyl hij v * steinbergWeyl hij (-1))⁻¹ =
        steinbergWeyl hij 1 * steinbergWeyl hij (-v) := by
      rw [mul_inv_rev, steinbergWeyl_inv, steinbergWeyl_inv, neg_neg]
    rw [hmul, steinbergTorus_conj_steinbergWeyl_left hij hik hjk v u,
      steinbergTorus_conj_steinbergWeyl_left hij hik hjk v (-1), mul_neg, mul_one,
      steinbergTorus_def, steinbergTorus_def, hv, mul_assoc (steinbergWeyl hij (v * u)),
      ← mul_assoc (steinbergWeyl hij (-1)), ← steinbergWeyl_inv hij 1, inv_mul_cancel, one_mul]
  have hconj_inv : steinbergTorus hik v * (steinbergTorus hij u)⁻¹ * (steinbergTorus hik v)⁻¹ =
      steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹ := by
    calc
      steinbergTorus hik v * (steinbergTorus hij u)⁻¹ * (steinbergTorus hik v)⁻¹ =
          (steinbergTorus hik v * steinbergTorus hij u * (steinbergTorus hik v)⁻¹)⁻¹ := by group
      _ = steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹ := by
          rw [hconj_torus, mul_comm v u]
          group
  calc
    ⁅steinbergTorus hij u, steinbergTorus hik v⁆ =
      steinbergTorus hij u *
        (steinbergTorus hik v * (steinbergTorus hij u)⁻¹ * (steinbergTorus hik v)⁻¹) := by
      rw [commutatorElement_def]
      group
    _ = steinbergTorus hij u * steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹ := by
      rw [hconj_inv]
      group

/-- Milnor's fundamental commutator formula `⁅h_{01}(u), h_{02}(v)⁆ = h_{01}(u) h_{01}(v)
h_{01}(u v)⁻¹` over any commutative ring `R`. -/
theorem commutatorElement_steinbergTorus_zero_one_zero_two {R : Type*} [CommRing R]
    (u v : Rˣ) :
    ⁅steinbergTorus Nat.zero_ne_one u, steinbergTorus (by decide : 0 ≠ 2) v⁆ =
      steinbergTorus Nat.zero_ne_one u * steinbergTorus Nat.zero_ne_one v *
        (steinbergTorus Nat.zero_ne_one (u * v))⁻¹ :=
  commutatorElement_steinbergTorus_left Nat.zero_ne_one (by decide) (by decide) u v

end RootConjugation

/-! ### 3. Finite-Rank Torus and Monomial Subgroups -/

section MonomialDecomposition

private lemma steinbergWeyl_congr {R : Type*} [Ring R] {i i' j j' : ℕ} (hi : i = i')
    (hj : j = j') (hij : i ≠ j) (hi'j' : i' ≠ j') (u : Rˣ) :
    steinbergWeyl hij u = steinbergWeyl hi'j' u := by
  subst hi
  subst hj
  rfl

/-- Finite-rank torus subgroup `T_m ≤ St(R)` generated by `{h_{ij}(u) : 0 ≤ i ≠ j < m, u ∈ Rˣ}`. -/
def torusSubgroup (m : ℕ) (R : Type*) [Ring R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {x | ∃ (i j : Fin m) (hij : i ≠ j) (u : Rˣ),
    steinbergTorus (Fin.val_injective.ne hij) u = x}

/-- Explicit subgroup-closure description of `torusSubgroup`. -/
theorem torusSubgroup_def (m : ℕ) (R : Type*) [Ring R] :
    torusSubgroup m R = Subgroup.closure {x | ∃ (i j : Fin m) (hij : i ≠ j) (u : Rˣ),
      steinbergTorus (Fin.val_injective.ne hij) u = x} := by
  rfl

/-- Finite-rank monomial subgroup `W_m ≤ St(R)` generated by
`{w_{ij}(u) : 0 ≤ i ≠ j < m, u ∈ Rˣ}`. -/
def monomialSubgroup (m : ℕ) (R : Type*) [Ring R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {x | ∃ (i j : Fin m) (hij : i ≠ j) (u : Rˣ),
    steinbergWeyl (Fin.val_injective.ne hij) u = x}

/-- Explicit subgroup-closure description of `monomialSubgroup`. -/
theorem monomialSubgroup_def (m : ℕ) (R : Type*) [Ring R] :
    monomialSubgroup m R = Subgroup.closure {x | ∃ (i j : Fin m) (hij : i ≠ j) (u : Rˣ),
      steinbergWeyl (Fin.val_injective.ne hij) u = x} := by
  rfl

private lemma steinbergWeyl_conj_steinbergWeyl_exists {R : Type*} [Ring R] {m : ℕ}
    {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l) (u v : Rˣ) :
    ∃ v' : Rˣ,
      steinbergWeyl (Fin.val_injective.ne hij) u *
          steinbergWeyl (Fin.val_injective.ne hkl) v *
          (steinbergWeyl (Fin.val_injective.ne hij) u)⁻¹ =
        steinbergWeyl (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hkl)) v' := by
  let hi_ne_j := Fin.val_injective.ne hij
  let hk_ne_l := Fin.val_injective.ne hkl
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne l j with rfl | hlj
    · refine ⟨-(u * v⁻¹ * u)⁻¹, ?_⟩
      rw [steinbergWeyl_conj_steinbergWeyl_same hi_ne_j u v, steinbergWeyl_eq_opp hi_ne_j]
      exact steinbergWeyl_congr (by simp) (by simp) _ _ _
    · refine ⟨-u⁻¹ * v, ?_⟩
      have hconv := steinbergWeyl_conj_steinbergWeyl_right_left hi_ne_j.symm hk_ne_l
        (Fin.val_injective.ne (Ne.symm hlj)) (-u⁻¹) v
      rw [← steinbergWeyl_eq_opp hi_ne_j u] at hconv
      exact hconv.trans (steinbergWeyl_congr (by simp)
        (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hkl.symm hlj).symm) _ _ _)
  · rcases eq_or_ne k j with rfl | hkj
    · rcases eq_or_ne l i with rfl | hli
      · refine ⟨-u * v * u, ?_⟩
        rw [steinbergWeyl_eq_opp hk_ne_l v, steinbergWeyl_conj_steinbergWeyl_same hi_ne_j u (-v⁻¹)]
        have hu_eq : u * (-v⁻¹)⁻¹ * u = -u * v * u := Units.ext (by simp [mul_assoc])
        rw [hu_eq]
        exact steinbergWeyl_congr (by simp) (by simp) _ _ _
      · refine ⟨u * v, ?_⟩
        exact (steinbergWeyl_conj_steinbergWeyl_right_left hi_ne_j hk_ne_l
          (Fin.val_injective.ne (Ne.symm hli)) u v).trans
          (steinbergWeyl_congr (by simp)
            (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hli hkl.symm).symm) _ _ _)
    · rcases eq_or_ne l i with rfl | hli
      · refine ⟨-(v * u), ?_⟩
        have hconv := steinbergWeyl_conj_steinbergWeyl_right_left hi_ne_j.symm hk_ne_l.symm
          (Fin.val_injective.ne hkj.symm) (-u⁻¹) (-v⁻¹)
        rw [← steinbergWeyl_eq_opp hi_ne_j u, ← steinbergWeyl_eq_opp hk_ne_l v,
          steinbergWeyl_eq_opp (Fin.val_injective.ne hkj.symm)] at hconv
        have hunit : -((-u⁻¹ * -v⁻¹)⁻¹) = -(v * u) := Units.ext (by simp [mul_inv_rev])
        rw [hunit] at hconv
        exact hconv.trans (steinbergWeyl_congr
          (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hki hkj).symm) (by simp) _ _ _)
      · rcases eq_or_ne l j with rfl | hlj
        · refine ⟨v * u⁻¹, ?_⟩
          have hconv := steinbergWeyl_conj_steinbergWeyl_right_left hi_ne_j hk_ne_l.symm
            (Fin.val_injective.ne hki.symm) u (-v⁻¹)
          rw [← steinbergWeyl_eq_opp hk_ne_l v,
            steinbergWeyl_eq_opp (Fin.val_injective.ne hki.symm)] at hconv
          have hunit : -((u * -v⁻¹)⁻¹) = v * u⁻¹ := Units.ext (by simp [mul_inv_rev])
          rw [hunit] at hconv
          exact hconv.trans (steinbergWeyl_congr
            (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hki hkj).symm) (by simp) _ _ _)
        · refine ⟨v, ?_⟩
          have hdisj : steinbergWeyl hi_ne_j u * steinbergWeyl hk_ne_l v *
              (steinbergWeyl hi_ne_j u)⁻¹ = steinbergWeyl hk_ne_l v := by
            rw [steinbergWeyl_def hk_ne_l v]
            have hc3 : steinbergWeyl hi_ne_j u *
                (gen hk_ne_l (v : R) * gen hk_ne_l.symm (-(↑v⁻¹ : R)) * gen hk_ne_l (v : R)) *
                (steinbergWeyl hi_ne_j u)⁻¹ =
                (steinbergWeyl hi_ne_j u * gen hk_ne_l (v : R) * (steinbergWeyl hi_ne_j u)⁻¹) *
                  (steinbergWeyl hi_ne_j u * gen hk_ne_l.symm (-(↑v⁻¹ : R)) *
                    (steinbergWeyl hi_ne_j u)⁻¹) *
                  (steinbergWeyl hi_ne_j u * gen hk_ne_l (v : R) *
                    (steinbergWeyl hi_ne_j u)⁻¹) := by group
            rw [hc3, steinbergWeyl_conj_gen_disjoint hi_ne_j hk_ne_l (Fin.val_injective.ne hki)
              (Fin.val_injective.ne hkj) (Fin.val_injective.ne hli) (Fin.val_injective.ne hlj),
              steinbergWeyl_conj_gen_disjoint hi_ne_j hk_ne_l.symm (Fin.val_injective.ne hli)
              (Fin.val_injective.ne hlj) (Fin.val_injective.ne hki) (Fin.val_injective.ne hkj)]
          exact hdisj.trans (steinbergWeyl_congr
            (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hki hkj).symm)
            (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hli hlj).symm) _ _ _)

private lemma weyl_conj_torus_mem {R : Type*} [Ring R] {m : ℕ} {i j k l : Fin m}
    (hij : i ≠ j) (hkl : k ≠ l) (u v : Rˣ) :
    steinbergWeyl (Fin.val_injective.ne hij) u * steinbergTorus (Fin.val_injective.ne hkl) v *
        (steinbergWeyl (Fin.val_injective.ne hij) u)⁻¹ ∈ torusSubgroup m R := by
  obtain ⟨v₁, hv₁⟩ := steinbergWeyl_conj_steinbergWeyl_exists hij hkl u v
  obtain ⟨v₂, hv₂⟩ := steinbergWeyl_conj_steinbergWeyl_exists hij hkl u (-1)
  have hprod : steinbergWeyl (Fin.val_injective.ne hij) u *
      steinbergTorus (Fin.val_injective.ne hkl) v *
      (steinbergWeyl (Fin.val_injective.ne hij) u)⁻¹ =
      steinbergTorus (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hkl)) v₁ *
        (steinbergTorus (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hkl)) (-v₂))⁻¹ := by
    have hsplit : steinbergWeyl (Fin.val_injective.ne hij) u *
        steinbergTorus (Fin.val_injective.ne hkl) v *
        (steinbergWeyl (Fin.val_injective.ne hij) u)⁻¹ =
        (steinbergWeyl (Fin.val_injective.ne hij) u *
            steinbergWeyl (Fin.val_injective.ne hkl) v *
            (steinbergWeyl (Fin.val_injective.ne hij) u)⁻¹) *
          (steinbergWeyl (Fin.val_injective.ne hij) u *
            steinbergWeyl (Fin.val_injective.ne hkl) (-1) *
            (steinbergWeyl (Fin.val_injective.ne hij) u)⁻¹) := by
      rw [steinbergTorus_def]
      group
    have hinv_t : (steinbergTorus (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hkl))
        (-v₂))⁻¹ =
        steinbergWeyl (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hkl)) 1 *
          steinbergWeyl (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hkl)) v₂ := by
      rw [steinbergTorus_def, mul_inv_rev, steinbergWeyl_inv, steinbergWeyl_inv, neg_neg, neg_neg]
    rw [hsplit, hv₁, hv₂, steinbergTorus_def, hinv_t, mul_assoc
      (steinbergWeyl (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hkl)) v₁),
      ← mul_assoc (steinbergWeyl _ (-1)), ← steinbergWeyl_inv _ 1, inv_mul_cancel, one_mul]
  rw [hprod]
  exact Subgroup.mul_mem _
    (Subgroup.subset_closure ⟨_, _, (Equiv.swap i j).injective.ne hkl, v₁, rfl⟩)
    (Subgroup.inv_mem _
      (Subgroup.subset_closure ⟨_, _, (Equiv.swap i j).injective.ne hkl, -v₂, rfl⟩))

/-- The finite-rank monomial subgroup `W_m` normalizes the finite-rank torus subgroup `T_m` inside
`SteinbergGroup R`. -/
theorem monomialSubgroup_le_normalizer_torusSubgroup (m : ℕ) (R : Type*) [Ring R] :
    monomialSubgroup m R ≤ Subgroup.normalizer (torusSubgroup m R : Set (SteinbergGroup R)) := by
  rw [monomialSubgroup_def, torusSubgroup_def]
  refine closure_le_normalizer_closure ?_ ?_
  · rintro _ ⟨i, j, hij, u, rfl⟩ _ ⟨k, l, hkl, v, rfl⟩
    rw [← torusSubgroup_def]
    exact weyl_conj_torus_mem hij hkl u v
  · rintro _ ⟨i, j, hij, u, rfl⟩ _ ⟨k, l, hkl, v, rfl⟩
    rw [← torusSubgroup_def]
    have h := weyl_conj_torus_mem hij hkl (-u) v
    rwa [← steinbergWeyl_inv, inv_inv] at h

/-- Auxiliary `0`-pinning factor in `SteinbergGroup R` for `weylLift`. -/
def pinZero {R : Type*} [Ring R] {n : ℕ} (p : Fin (n + 1)) : SteinbergGroup R :=
  if hp : p = 0 then 1 else steinbergWeyl (Fin.val_injective.ne (Ne.symm hp)) 1

/-- Canonical set-theoretic Weyl section `S_m → SteinbergGroup R` constructed recursively along
`Equiv.Perm.decomposeFin`. -/
def weylLift {R : Type*} [Ring R] : ∀ m : ℕ, Equiv.Perm (Fin m) → SteinbergGroup R
  | 0, _ => 1
  | n + 1, σ =>
      let pe := Equiv.Perm.decomposeFin σ
      pinZero pe.1 * IndexedSteinbergGroup.mapIndex Nat.succ_injective (weylLift n pe.2)

/-- The canonical Weyl section maps the identity permutation to `1`. -/
@[simp]
theorem weylLift_one {R : Type*} [Ring R] : ∀ m : ℕ, weylLift (R := R) m 1 = 1
  | 0 => rfl
  | n + 1 => by
    have hd1 : Equiv.Perm.decomposeFin (1 : Equiv.Perm (Fin (n + 1))) = (0, 1) := by
      apply Equiv.Perm.decomposeFin.symm.injective
      rw [Equiv.symm_apply_apply]
      ext x
      refine Fin.cases ?_ (fun y ↦ ?_) x
      · simp
      · simp
    simp [weylLift, hd1, pinZero, weylLift_one n]

private lemma mapIndex_succ_steinbergWeyl {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    IndexedSteinbergGroup.mapIndex Nat.succ_injective (steinbergWeyl hij u) =
      steinbergWeyl (Nat.succ_injective.ne hij) u := by
  rw [steinbergWeyl_def, map_mul, map_mul, IndexedSteinbergGroup.mapIndex_gen,
    IndexedSteinbergGroup.mapIndex_gen]
  rfl

private lemma mapIndex_succ_mem_torusSubgroup {R : Type*} [Ring R] {n : ℕ} {t : SteinbergGroup R}
    (ht : t ∈ torusSubgroup n R) :
    IndexedSteinbergGroup.mapIndex Nat.succ_injective t ∈ torusSubgroup (n + 1) R := by
  have hle : torusSubgroup n R ≤ (torusSubgroup (n + 1) R).comap
      (IndexedSteinbergGroup.mapIndex Nat.succ_injective) := by
    rw [torusSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, u, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, steinbergTorus_def, map_mul,
      mapIndex_succ_steinbergWeyl, mapIndex_succ_steinbergWeyl, ← steinbergTorus_def]
    exact Subgroup.subset_closure ⟨i.succ, j.succ, Fin.succ_inj.ne.mpr hij, u, rfl⟩
  exact hle ht

private lemma weyl_mul_weylLift {R : Type*} [Ring R] :
    ∀ (m : ℕ) {i j : Fin m} (hij : i ≠ j) (u : Rˣ) (σ : Equiv.Perm (Fin m)),
      ∃ t ∈ torusSubgroup m R,
        steinbergWeyl (Fin.val_injective.ne hij) u * weylLift m σ =
          t * weylLift m (Equiv.swap i j * σ)
  | 0, i, _, _, _, _ => i.elim0
  | n + 1, i, j, hij, u, σ => by
    have hnorm : ∀ g ∈ monomialSubgroup (n + 1) R, ∀ t ∈ torusSubgroup (n + 1) R,
        g * t * g⁻¹ ∈ torusSubgroup (n + 1) R := fun g hg t ht ↦
      ((Subgroup.mem_normalizer_iff.mp
        (monomialSubgroup_le_normalizer_torusSubgroup (n + 1) R hg)) t).mp ht
    have h0k : ∀ (k : Fin n) (τ : Equiv.Perm (Fin (n + 1))),
        ∃ t ∈ torusSubgroup (n + 1) R,
          steinbergWeyl (Nat.zero_ne_add_one k.1) 1 * weylLift (n + 1) τ =
            t * weylLift (n + 1) (Equiv.swap 0 k.succ * τ) := by
      intro k τ
      obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective τ
      rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨l, rfl⟩
      · have hperm : Equiv.swap 0 k.succ * Equiv.Perm.decomposeFin.symm (0, e) =
            Equiv.Perm.decomposeFin.symm (k.succ, e) := by
          ext x
          refine Fin.cases ?_ (fun y ↦ ?_) x
          · simp
          · simp
        refine ⟨1, Subgroup.one_mem _, ?_⟩
        rw [hperm, one_mul]
        simp [weylLift, pinZero, Fin.succ_ne_zero]
      · by_cases hlk : l = k
        · subst hlk
          have hperm : Equiv.swap 0 l.succ * Equiv.Perm.decomposeFin.symm (l.succ, e) =
              Equiv.Perm.decomposeFin.symm (0, e) := by
            ext x
            refine Fin.cases ?_ (fun y ↦ ?_) x
            · simp
            · simp
          have hsq : steinbergWeyl (Nat.zero_ne_add_one l.1) (1 : Rˣ) *
              steinbergWeyl (Fin.val_injective.ne (Fin.succ_ne_zero l).symm) 1 =
              (steinbergTorus (Nat.zero_ne_add_one l.1) (-1))⁻¹ := by
            change steinbergWeyl (Nat.zero_ne_add_one l.1) 1 *
                steinbergWeyl (Nat.zero_ne_add_one l.1) 1 = _
            rw [steinbergTorus_def, mul_inv_rev, steinbergWeyl_inv, neg_neg]
          refine ⟨(steinbergTorus (Nat.zero_ne_add_one l.1) (-1))⁻¹,
            Subgroup.inv_mem _ (Subgroup.subset_closure
              ⟨0, l.succ, (Fin.succ_ne_zero l).symm, -1, rfl⟩), ?_⟩
          rw [hperm]
          simp only [weylLift, Equiv.apply_symm_apply, pinZero, Fin.succ_ne_zero, ↓reduceDIte,
            one_mul]
          rw [← mul_assoc]
          exact congrArg (· * _) hsq
        · have hperm : Equiv.swap 0 k.succ * Equiv.Perm.decomposeFin.symm (l.succ, e) =
              Equiv.Perm.decomposeFin.symm (l.succ, Equiv.swap l k * e) := by
            ext x
            refine Fin.cases ?_ (fun y ↦ ?_) x
            · simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero]
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l) (Fin.succ_inj.ne.mpr hlk)]
            · simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
              rcases eq_or_ne (e y) l with hyl | hyl
              · rw [hyl, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k) (Fin.succ_inj.ne.mpr hlk).symm]
              · rcases eq_or_ne (e y) k with hyk | hyk
                · rw [hyk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
                    (Fin.succ_ne_zero k) (Fin.succ_inj.ne.mpr hlk).symm, Equiv.swap_apply_right,
                    Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne hyl hyk,
                    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hyl),
                    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hyk)]
          have hlk_val : (l : ℕ) ≠ k := Fin.val_injective.ne hlk
          have hbraid : steinbergWeyl (Nat.zero_ne_add_one k.1) (1 : Rˣ) *
              steinbergWeyl (Nat.zero_ne_add_one l.1) 1 =
              steinbergWeyl (Nat.zero_ne_add_one l.1) 1 *
                IndexedSteinbergGroup.mapIndex Nat.succ_injective
                  (steinbergWeyl hlk_val 1) := by
            have hc := steinbergWeyl_one_conj_steinbergWeyl_left (Nat.zero_ne_add_one k.1)
              (Nat.zero_ne_add_one l.1).symm (Nat.succ_injective.ne hlk_val) (1 : Rˣ)
            have hopp : steinbergWeyl (Nat.zero_ne_add_one l.1).symm (1 : Rˣ) =
                (steinbergWeyl (Nat.zero_ne_add_one l.1) 1)⁻¹ := by
              rw [steinbergWeyl_eq_opp (Nat.zero_ne_add_one l.1).symm 1, inv_one,
                steinbergWeyl_inv]
            rw [hopp, inv_inv] at hc
            rw [mapIndex_succ_steinbergWeyl, ← hc]
            group
          obtain ⟨t₀, ht₀, ih_eq⟩ := weyl_mul_weylLift n hlk (1 : Rˣ) e
          let gl := steinbergWeyl (Nat.zero_ne_add_one l.1) (1 : Rˣ)
          have hgl_mem : gl ∈ monomialSubgroup (n + 1) R :=
            Subgroup.subset_closure ⟨0, l.succ, (Fin.succ_ne_zero l).symm, 1, rfl⟩
          let t' := gl * IndexedSteinbergGroup.mapIndex Nat.succ_injective t₀ * gl⁻¹
          refine ⟨t', hnorm gl hgl_mem _ (mapIndex_succ_mem_torusSubgroup ht₀), ?_⟩
          rw [hperm]
          simp only [weylLift, Equiv.apply_symm_apply, pinZero, Fin.succ_ne_zero, ↓reduceDIte]
          change steinbergWeyl (Nat.zero_ne_add_one k.1) 1 *
              (gl * IndexedSteinbergGroup.mapIndex Nat.succ_injective (weylLift n e)) =
            t' * (gl * IndexedSteinbergGroup.mapIndex Nat.succ_injective
              (weylLift n (Equiv.swap l k * e)))
          calc
            steinbergWeyl (Nat.zero_ne_add_one k.1) 1 *
                (gl * IndexedSteinbergGroup.mapIndex Nat.succ_injective (weylLift n e)) =
              gl * IndexedSteinbergGroup.mapIndex Nat.succ_injective
                (steinbergWeyl hlk_val 1 * weylLift n e) := by
              rw [← mul_assoc, hbraid, mul_assoc, ← map_mul]
            _ = t' * (gl * IndexedSteinbergGroup.mapIndex Nat.succ_injective
                  (weylLift n (Equiv.swap l k * e))) := by
              rw [ih_eq, map_mul]
              dsimp [t']
              group
    have hreduce_u1 : ∀ {a b : Fin (n + 1)} (hab : a ≠ b) (τ : Equiv.Perm (Fin (n + 1))),
        ∃ t ∈ torusSubgroup (n + 1) R,
          steinbergWeyl (Fin.val_injective.ne hab) 1 * weylLift (n + 1) τ =
            t * weylLift (n + 1) (Equiv.swap a b * τ) := by
      intro a b hab τ
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact False.elim (hab rfl)
        · exact h0k b' τ
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · obtain ⟨t₁, ht₁, h₁⟩ := h0k a' τ
          have hw_eq : steinbergWeyl (Fin.val_injective.ne hab) (1 : Rˣ) =
              steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) *
                steinbergWeyl (Nat.zero_ne_add_one a'.1) 1 := by
            have hopp : steinbergWeyl (Fin.val_injective.ne hab) (1 : Rˣ) =
                steinbergWeyl (Nat.zero_ne_add_one a'.1) (-1) := by
              rw [steinbergWeyl_eq_opp (Fin.val_injective.ne hab) 1, inv_one]
              exact steinbergWeyl_congr rfl rfl _ _ (-1)
            rw [hopp, steinbergTorus_def, mul_assoc,
              ← steinbergWeyl_inv (Nat.zero_ne_add_one a'.1) 1, inv_mul_cancel, mul_one]
          refine ⟨steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) * t₁,
            Subgroup.mul_mem _
              (Subgroup.subset_closure ⟨0, a'.succ, (Fin.succ_ne_zero a').symm, -1, rfl⟩) ht₁, ?_⟩
          rw [hw_eq, mul_assoc, h₁, Equiv.swap_comm, ← mul_assoc]
        · have hw_conj : steinbergWeyl (Fin.val_injective.ne hab) (1 : Rˣ) =
              steinbergWeyl (Nat.zero_ne_add_one a'.1) (-1) *
                steinbergWeyl (Nat.zero_ne_add_one b'.1) 1 *
                steinbergWeyl (Nat.zero_ne_add_one a'.1) 1 := by
            have hc := steinbergWeyl_one_conj_steinbergWeyl_left (Nat.zero_ne_add_one b'.1)
              (Nat.zero_ne_add_one a'.1).symm (Fin.val_injective.ne hab) (1 : Rˣ)
            have hopp : steinbergWeyl (Nat.zero_ne_add_one a'.1).symm (1 : Rˣ) =
                steinbergWeyl (Nat.zero_ne_add_one a'.1) (-1) := by
              rw [steinbergWeyl_eq_opp (Nat.zero_ne_add_one a'.1).symm 1, inv_one]
            rw [hopp, steinbergWeyl_inv, neg_neg] at hc
            exact hc.symm
          have hga_torus : steinbergWeyl (Nat.zero_ne_add_one a'.1) (-1 : Rˣ) =
              steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) *
                steinbergWeyl (Nat.zero_ne_add_one a'.1) 1 := by
            rw [steinbergTorus_def, mul_assoc, ← steinbergWeyl_inv _ 1, inv_mul_cancel, mul_one]
          obtain ⟨t₁, ht₁, h₁⟩ := h0k a' τ
          obtain ⟨t₂, ht₂, h₂⟩ := h0k b' (Equiv.swap 0 a'.succ * τ)
          obtain ⟨t₃, ht₃, h₃⟩ := h0k a' (Equiv.swap 0 b'.succ * (Equiv.swap 0 a'.succ * τ))
          let ga := steinbergWeyl (Nat.zero_ne_add_one a'.1) (1 : Rˣ)
          let gb := steinbergWeyl (Nat.zero_ne_add_one b'.1) (1 : Rˣ)
          have hga_mem : ga ∈ monomialSubgroup (n + 1) R :=
            Subgroup.subset_closure ⟨0, a'.succ, (Fin.succ_ne_zero a').symm, 1, rfl⟩
          have hgb_mem : gb ∈ monomialSubgroup (n + 1) R :=
            Subgroup.subset_closure ⟨0, b'.succ, (Fin.succ_ne_zero b').symm, 1, rfl⟩
          have hperm_eq : Equiv.swap 0 a'.succ *
              (Equiv.swap 0 b'.succ * (Equiv.swap 0 a'.succ * τ)) =
              Equiv.swap a'.succ b'.succ * τ := by
            ext x
            simp only [Equiv.Perm.mul_apply]
            rcases eq_or_ne (τ x) 0 with hx0 | hx0
            · rw [hx0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
                (Fin.succ_ne_zero a') hab, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a').symm
                  (Fin.succ_ne_zero b').symm]
            · rcases eq_or_ne (τ x) a'.succ with hxa | hxa
              · rw [hxa, Equiv.swap_apply_right, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b') hab.symm,
                  Equiv.swap_apply_left]
              · rcases eq_or_ne (τ x) b'.succ with hxb | hxb
                · rw [hxb, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b') hab.symm,
                    Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxa,
                    Equiv.swap_apply_of_ne_of_ne hx0 hxb,
                    Equiv.swap_apply_of_ne_of_ne hx0 hxa,
                    Equiv.swap_apply_of_ne_of_ne hxa hxb]
          let T_all := steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) *
            (((ga * gb) * t₁ * (ga * gb)⁻¹) * (ga * t₂ * ga⁻¹) * t₃)
          have hT_mem : T_all ∈ torusSubgroup (n + 1) R :=
            Subgroup.mul_mem _
              (Subgroup.subset_closure ⟨0, a'.succ, (Fin.succ_ne_zero a').symm, -1, rfl⟩)
              (Subgroup.mul_mem _
                (Subgroup.mul_mem _
                  (hnorm (ga * gb) (Subgroup.mul_mem _ hga_mem hgb_mem) t₁ ht₁)
                  (hnorm ga hga_mem t₂ ht₂)) ht₃)
          refine ⟨T_all, hT_mem, ?_⟩
          rw [hw_conj, hga_torus]
          change steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) * ga * gb * ga *
              weylLift (n + 1) τ = T_all * weylLift (n + 1) (Equiv.swap a'.succ b'.succ * τ)
          calc
            steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) * ga * gb * ga * weylLift (n + 1) τ =
                steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) * ga * gb *
                  (t₁ * weylLift (n + 1) (Equiv.swap 0 a'.succ * τ)) := by
              rw [mul_assoc _ ga (weylLift (n + 1) τ), h₁]
            _ = steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) * ga *
                  ((gb * t₁ * gb⁻¹) *
                    (gb * weylLift (n + 1) (Equiv.swap 0 a'.succ * τ))) := by group
            _ = steinbergTorus (Nat.zero_ne_add_one a'.1) (-1) *
                  (((ga * gb) * t₁ * (ga * gb)⁻¹) * (ga * t₂ * ga⁻¹) *
                    (ga * weylLift (n + 1) (Equiv.swap 0 b'.succ *
                      (Equiv.swap 0 a'.succ * τ)))) := by
              rw [h₂]
              group
            _ = T_all * weylLift (n + 1) (Equiv.swap a'.succ b'.succ * τ) := by
              rw [h₃, hperm_eq]
              dsimp [T_all]
              group
    obtain ⟨t₀, ht₀, h₀⟩ := hreduce_u1 hij σ
    have hw_u : steinbergWeyl (Fin.val_injective.ne hij) u =
        steinbergTorus (Fin.val_injective.ne hij) u *
          steinbergWeyl (Fin.val_injective.ne hij) 1 := by
      rw [steinbergTorus_def, mul_assoc, ← steinbergWeyl_inv _ 1, inv_mul_cancel, mul_one]
    exact ⟨steinbergTorus (Fin.val_injective.ne hij) u * t₀,
      Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, j, hij, u, rfl⟩) ht₀,
      by rw [hw_u, mul_assoc, h₀, ← mul_assoc]⟩

/-- Uniform root-permutation conjugation of `x_{ab}(r)` by `w_{ij}(u)` on `Fin m`: conjugation
sends `x_{ab}(r)` to `x_{σ(a), σ(b)}(r')` for `σ = Equiv.swap i j` and some scalar `r' : R`. -/
theorem steinbergWeyl_conj_gen_exists {R : Type*} [Ring R] {m : ℕ} {i j a b : Fin m}
    (hij : i ≠ j) (hab : a ≠ b) (u : Rˣ) (r : R) :
    ∃ r' : R,
      steinbergWeyl (Fin.val_injective.ne hij) u * gen (Fin.val_injective.ne hab) r *
          (steinbergWeyl (Fin.val_injective.ne hij) u)⁻¹ =
        gen (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hab)) r' := by
  let hi_ne_j := Fin.val_injective.ne hij
  let ha_ne_b := Fin.val_injective.ne hab
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b j with rfl | hbj
    · refine ⟨-(↑u⁻¹ : R) * r * (↑u⁻¹ : R), ?_⟩
      exact (steinbergWeyl_conj_gen_same hi_ne_j u r).trans
        (IndexedSteinbergGroup.gen_congr (by simp) (by simp) _ _ _)
    · refine ⟨-(↑u⁻¹ : R) * r, ?_⟩
      exact (steinbergWeyl_conj_gen_left_left hi_ne_j ha_ne_b
        (Fin.val_injective.ne (Ne.symm hbj)) u r).trans
        (IndexedSteinbergGroup.gen_congr (by simp)
          (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hab.symm hbj).symm) _ _ _)
  · rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · refine ⟨-(u : R) * r * (u : R), ?_⟩
        exact (steinbergWeyl_conj_gen_opp hi_ne_j u r).trans
          (IndexedSteinbergGroup.gen_congr (by simp) (by simp) _ _ _)
      · refine ⟨(u : R) * r, ?_⟩
        exact (steinbergWeyl_conj_gen_right_left hi_ne_j ha_ne_b
          (Fin.val_injective.ne (Ne.symm hbi)) u r).trans
          (IndexedSteinbergGroup.gen_congr (by simp)
            (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hbi hab.symm).symm) _ _ _)
    · rcases eq_or_ne b i with rfl | hbi
      · refine ⟨-(r * (u : R)), ?_⟩
        exact (steinbergWeyl_conj_gen_left_right hi_ne_j ha_ne_b (Fin.val_injective.ne haj)
          u r).trans (IndexedSteinbergGroup.gen_congr
            (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hai haj).symm) (by simp) _ _ _)
      · rcases eq_or_ne b j with rfl | hbj
        · refine ⟨r * (↑u⁻¹ : R), ?_⟩
          exact (steinbergWeyl_conj_gen_right_right hi_ne_j ha_ne_b (Fin.val_injective.ne hai)
            u r).trans (IndexedSteinbergGroup.gen_congr
              (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hai haj).symm) (by simp) _ _ _)
        · refine ⟨r, ?_⟩
          exact (steinbergWeyl_conj_gen_disjoint hi_ne_j ha_ne_b (Fin.val_injective.ne hai)
            (Fin.val_injective.ne haj) (Fin.val_injective.ne hbi) (Fin.val_injective.ne hbj)
            u r).trans (IndexedSteinbergGroup.gen_congr
              (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hai haj).symm)
              (congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hbi hbj).symm) _ _ _)

/-- Monomial invariant for `w ∈ SteinbergGroup R` lifting `σ ∈ Equiv.Perm (Fin m)`: `w` lies in
the coset `torusSubgroup m R * {weylLift m σ}`, maps to `diagGL d * permutationGL σ` in `GL_m(R)`,
and conjugates elementary generators along `σ⁻¹`. -/
@[expose]
def IsMonomialFor {R : Type*} [Ring R] (m : ℕ) (w : SteinbergGroup R)
    (σ : Equiv.Perm (Fin m)) : Prop :=
  (∃ t ∈ torusSubgroup m R, t * weylLift m σ = w) ∧
  (∃ d : Fin m → Rˣ,
    SteinbergGroup.toStableGL R w =
      StableGeneralLinearGroup.of R m (diagGL d * permutationGL σ)) ∧
  (∀ (a b : Fin m) (hab : a ≠ b) (r : R), ∃ r' : R,
    w⁻¹ * gen (Fin.val_injective.ne hab) r * w =
      gen (Fin.val_injective.ne (σ.symm.injective.ne hab)) r')

/-- The identity element `1 ∈ SteinbergGroup R` satisfies `IsMonomialFor m 1 1`. -/
theorem isMonomialFor_one {R : Type*} [Ring R] (m : ℕ) :
    IsMonomialFor (R := R) m 1 1 :=
  ⟨⟨1, Subgroup.one_mem _, by rw [weylLift_one, mul_one]⟩,
    ⟨1, by rw [map_one, map_one, map_one, mul_one, map_one]⟩,
    fun _ _ _ r ↦ ⟨r, by
      rw [inv_one, one_mul, mul_one]
      exact IndexedSteinbergGroup.gen_congr rfl rfl _ _ r⟩⟩

/-- Left multiplication by `w_{ij}(u)` preserves `IsMonomialFor` while multiplying the Weyl
permutation on the left by `Equiv.swap i j`. -/
theorem isMonomialFor_weyl_mul {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (u : Rˣ) {w : SteinbergGroup R} {σ : Equiv.Perm (Fin m)} (hw : IsMonomialFor m w σ) :
    IsMonomialFor m (steinbergWeyl (Fin.val_injective.ne hij) u * w) (Equiv.swap i j * σ) := by
  obtain ⟨⟨t, ht, rfl⟩, ⟨d, hd⟩, hconj⟩ := hw
  let g := steinbergWeyl (Fin.val_injective.ne hij) u
  have hg_mem : g ∈ monomialSubgroup m R := Subgroup.subset_closure ⟨i, j, hij, u, rfl⟩
  have hpart1 : ∃ t' ∈ torusSubgroup m R,
      t' * weylLift m (Equiv.swap i j * σ) = g * (t * weylLift m σ) := by
    have ht_norm : g * t * g⁻¹ ∈ torusSubgroup m R :=
      ((Subgroup.mem_normalizer_iff.mp
        (monomialSubgroup_le_normalizer_torusSubgroup m R hg_mem)) t).mp ht
    obtain ⟨t₂, ht₂, h₂⟩ := weyl_mul_weylLift m hij u σ
    refine ⟨(g * t * g⁻¹) * t₂, Subgroup.mul_mem _ ht_norm ht₂, ?_⟩
    calc
      (g * t * g⁻¹) * t₂ * weylLift m (Equiv.swap i j * σ) =
          (g * t * g⁻¹) * (g * weylLift m σ) := by rw [mul_assoc, h₂]
      _ = g * (t * weylLift m σ) := by group
  have hpart2 : ∃ d' : Fin m → Rˣ,
      SteinbergGroup.toStableGL R (g * (t * weylLift m σ)) =
        StableGeneralLinearGroup.of R m
          (diagGL d' * permutationGL (Equiv.swap i j * σ)) := by
    let d₁ : Fin m → Rˣ := fun a ↦ if a = i then u else if a = j then -u⁻¹ else 1
    have hmove : permutationGL (k := R) (Equiv.swap i j) * diagGL d =
        diagGL (fun a ↦ d (Equiv.swap i j a)) * permutationGL (Equiv.swap i j) := by
      simpa only [Equiv.swap_apply_self] using
        (diagGL_mul_permutationGL (k := R) (Equiv.swap i j) (fun a ↦ d (Equiv.swap i j a))).symm
    refine ⟨d₁ * fun a ↦ d (Equiv.swap i j a), ?_⟩
    rw [map_mul, toStableGL_steinbergWeyl_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) u, hd,
      ← map_mul, weylGL_eq_diagGL_mul_permutationGL hij u]
    refine congrArg (StableGeneralLinearGroup.of R m) ?_
    change (diagGL d₁ * permutationGL (Equiv.swap i j)) * (diagGL d * permutationGL σ) =
      diagGL (d₁ * fun a ↦ d (Equiv.swap i j a)) * permutationGL (Equiv.swap i j * σ)
    calc
      (diagGL d₁ * permutationGL (Equiv.swap i j)) * (diagGL d * permutationGL σ) =
        diagGL d₁ * (permutationGL (Equiv.swap i j) * diagGL d) * permutationGL σ := by group
      _ = (diagGL d₁ * diagGL (fun a ↦ d (Equiv.swap i j a))) *
          (permutationGL (Equiv.swap i j) * permutationGL σ) := by
        rw [hmove]
        group
      _ = diagGL (d₁ * fun a ↦ d (Equiv.swap i j a)) * permutationGL (Equiv.swap i j * σ) := by
        rw [← map_mul diagGL, ← map_mul (permutationGL (k := R))]
  have hpart3 : ∀ (a b : Fin m) (hab : a ≠ b) (r : R), ∃ r' : R,
      (g * (t * weylLift m σ))⁻¹ * gen (Fin.val_injective.ne hab) r *
          (g * (t * weylLift m σ)) =
        gen (Fin.val_injective.ne ((Equiv.swap i j * σ).symm.injective.ne hab)) r' := by
    intro a b hab r
    obtain ⟨r₁, hr₁⟩ := steinbergWeyl_conj_gen_exists hij hab (-u) r
    obtain ⟨r₂, hr₂⟩ := hconj (Equiv.swap i j a) (Equiv.swap i j b)
      ((Equiv.swap i j).injective.ne hab) r₁
    refine ⟨r₂, ?_⟩
    have hassoc : (g * (t * weylLift m σ))⁻¹ * gen (Fin.val_injective.ne hab) r *
        (g * (t * weylLift m σ)) =
        (t * weylLift m σ)⁻¹ * (g⁻¹ * gen (Fin.val_injective.ne hab) r * g) *
          (t * weylLift m σ) := by group
    have hg_inv : g⁻¹ * gen (Fin.val_injective.ne hab) r * g =
        gen (Fin.val_injective.ne ((Equiv.swap i j).injective.ne hab)) r₁ := by
      dsimp [g]
      rw [steinbergWeyl_inv, ← hr₁, steinbergWeyl_inv, neg_neg]
    rw [hassoc, hg_inv, hr₂]
    exact IndexedSteinbergGroup.gen_congr rfl rfl _ _ r₂
  exact ⟨hpart1, hpart2, hpart3⟩

end MonomialDecomposition

/-! ### 4. Concrete Witnesses and Noncommutative Sharpness Counterexample -/

section WitnessesAndSharpness

/-- Concrete non-vacuity witness in `SteinbergGroup ℚ`: for `u = 2 ∈ ℚˣ`, both `w_{01}(2)` and
`h_{01}(2)` are nontrivial and distinct, and `h_{12}(2) * h_{01}(2) = h_{02}(2)`. -/
private theorem exists_steinbergWeyl_torus_rat_witness :
    ∃ u : ℚˣ,
      steinbergWeyl Nat.zero_ne_one u ≠ 1 ∧
      steinbergTorus Nat.zero_ne_one u ≠ 1 ∧
      steinbergWeyl Nat.zero_ne_one u ≠ steinbergTorus Nat.zero_ne_one u ∧
      steinbergTorus (by decide : 1 ≠ 2) u * steinbergTorus Nat.zero_ne_one u =
        steinbergTorus (by decide : 0 ≠ 2) u := by
  let u : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine ⟨u, ?_, ?_, ?_,
    steinbergTorus_mul_steinbergTorus_adj Nat.zero_ne_one (by decide) (by decide) u⟩
  · intro hw
    have hgl := congrArg (SteinbergGroup.toStableGL ℚ) hw
    rw [map_one, toStableGL_steinbergWeyl_of_lt (M := 2) (by omega) (by omega),
      ← map_one (StableGeneralLinearGroup.of ℚ 2)] at hgl
    have hmat : ((weylGL (show (0 : Fin 2) ≠ 1 by decide) u :
        Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 :=
      congrArg Units.val (StableGeneralLinearGroup.of_injective 2 hgl)
    have h00 := congr_fun (congr_fun hmat 0) 0
    rw [coe_weylGL_apply] at h00
    norm_num [Matrix.one_apply] at h00
  · intro ht
    have hgl := congrArg (SteinbergGroup.toStableGL ℚ) ht
    rw [map_one, toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega),
      ← map_one (StableGeneralLinearGroup.of ℚ 2),
      ← map_one (diagGL (k := ℚ) (ι := Fin 2))] at hgl
    have h0 := congr_fun (diagGL_injective (StableGeneralLinearGroup.of_injective 2 hgl)) 0
    dsimp [torusDiag] at h0
    have hval := congrArg Units.val h0
    norm_num [u] at hval
  · intro hwt
    have hgl := congrArg (SteinbergGroup.toStableGL ℚ) hwt
    rw [toStableGL_steinbergWeyl_of_lt (M := 2) (by omega) (by omega),
      toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega)] at hgl
    have hmat : ((weylGL (show (0 : Fin 2) ≠ 1 by decide) u :
        Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        ((diagGL (torusDiag (0 : Fin 2) 1 u) :
          Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) :=
      congrArg Units.val (StableGeneralLinearGroup.of_injective 2 hgl)
    have h00 := congr_fun (congr_fun hmat 0) 0
    rw [coe_weylGL_apply, diagGL_apply] at h00
    simp only [torusDiag, ↓reduceIte] at h00
    norm_num [u] at h00

/-- **Sharpness of Commutativity**: over the noncommutative ring `R = Matrix (Fin 2) (Fin 2) ℤ`,
there exist units `u, v : Rˣ` for which the torus multiplicative defect
`h_{01}(u) * h_{01}(v) * (h_{01}(u * v))⁻¹` does **not** lie in `ker(toStableGL R) = K₂(R)`. -/
theorem exists_noncomm_steinbergTorus_defect_not_mem_ker :
    ∃ u v : (Matrix (Fin 2) (Fin 2) ℤ)ˣ,
      steinbergTorus Nat.zero_ne_one u * steinbergTorus Nat.zero_ne_one v *
          (steinbergTorus Nat.zero_ne_one (u * v))⁻¹ ∉
        (SteinbergGroup.toStableGL (Matrix (Fin 2) (Fin 2) ℤ)).ker := by
  let u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)
  let v : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : ℤ)
  refine ⟨u, v, fun hmem ↦ ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one u,
    toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one v,
    toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one (u * v),
    ← map_inv, ← map_mul, ← map_mul, ← map_inv diagGL, ← map_mul diagGL, ← map_mul diagGL,
    ← map_one (StableGeneralLinearGroup.of (Matrix (Fin 2) (Fin 2) ℤ) 2)] at hmem
  have hgl := StableGeneralLinearGroup.of_injective 2 hmem
  rw [← map_one (diagGL (k := Matrix (Fin 2) (Fin 2) ℤ) (ι := Fin 2))] at hgl
  have h1 := congr_fun (diagGL_injective hgl) 1
  have h1_simp : u⁻¹ * v⁻¹ * ((u * v)⁻¹)⁻¹ = 1 := by
    simpa [torusDiag] using h1
  rw [inv_inv] at h1_simp
  have hcomm_uv : u * v = v * u := by
    calc
      u * v = v * u * (u⁻¹ * v⁻¹ * (u * v)) := by group
      _ = v * u := by rw [h1_simp, mul_one]
  have hmat : ((u * v : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) =
      ((v * u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) :=
    congrArg Units.val hcomm_uv
  have hentry := congr_fun (congr_fun hmat 0) 0
  rw [Units.val_mul, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single] at hentry
  exact absurd hentry (by decide)

end WitnessesAndSharpness

end PaperLib.Algebra.KTheory
