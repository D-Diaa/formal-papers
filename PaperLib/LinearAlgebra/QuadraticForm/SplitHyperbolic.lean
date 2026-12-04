module

public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Split Hyperbolic Quadratic Forms and Projective Quadric Point Counts

Defines the canonical split hyperbolic quadratic form
`Q_n^+(x) = ∑ i : Fin n, x_i * x_{2n - 1 - i}` on `Fin (2 * n) → R` over an arbitrary commutative
ring `R`, establishes nondegeneracy of both the quadratic form and its polar bilinear form over any
commutative ring, and computes the exact vector and projective isotropic point counts over arbitrary
finite fields under standard Lean axioms.

## Main declarations

- `QuadraticForm.splitLeftIndex`, `QuadraticForm.splitRightIndex`,
  `QuadraticForm.splitHyperbolic`: canonical split hyperbolic quadratic form on `Fin (2 * n) → R`.
- `QuadraticForm.polarBilin_splitHyperbolic_single_right`,
  `QuadraticForm.ker_polarBilin_splitHyperbolic`,
  `QuadraticForm.nondegenerate_polarBilin_splitHyperbolic`,
  `QuadraticForm.nondegenerate_splitHyperbolic`: explicit polar pairing against standard basis
  vectors via `Fin.rev` and nondegeneracy over every commutative ring `R`.
- `QuadraticForm.splitHyperbolicPairEquiv`,
  `QuadraticForm.splitHyperbolic_splitHyperbolicPairEquiv`: coordinate equivalence identifying
  `splitHyperbolic R n` with `dotProduct` on `(Fin n → R) × (Fin n → R)`.
- `QuadraticForm.card_subtype_splitHyperbolic_eq_zero`,
  `QuadraticForm.card_nonzero_splitHyperbolic_eq_zero`,
  `QuadraticForm.card_projectiveQuadric_splitHyperbolic_mul`,
  `QuadraticForm.card_projectiveQuadric_splitHyperbolic_three`,
  `QuadraticForm.card_projectiveQuadric_splitHyperbolic_zmod_two`,
  `QuadraticForm.card_compl_projectiveQuadric_splitHyperbolic_zmod_two`: exact counts of isotropic
  vectors, projective quadric points `|Q^+(2n - 1, q)|`, the `n = 3` Klein quadric count
  `(q^2 + 1)(q^2 + q + 1)`, and the `GF(2)` counts `2^(2n - 1) + 2^(n - 1) - 1` and
  `2^(2n - 1) - 2^(n - 1)`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace QuadraticForm

section Indices

/-- Left index embedding `i ↦ i` from `Fin n` into `Fin (2 * n)`. -/
def splitLeftIndex (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨i.1, by omega⟩

/-- Right anti-diagonal index embedding `i ↦ 2 * n - 1 - i` from `Fin n` into `Fin (2 * n)`. -/
def splitRightIndex (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  (splitLeftIndex n i).rev

theorem splitLeftIndex_def (n : ℕ) (i : Fin n) :
    splitLeftIndex n i = ⟨i.1, by omega⟩ := by
  rfl

@[simp]
theorem val_splitLeftIndex (n : ℕ) (i : Fin n) :
    (splitLeftIndex n i).1 = i.1 := by
  rfl

theorem splitRightIndex_def (n : ℕ) (i : Fin n) :
    splitRightIndex n i = (splitLeftIndex n i).rev := by
  rfl

@[simp]
theorem val_splitRightIndex (n : ℕ) (i : Fin n) :
    (splitRightIndex n i).1 = 2 * n - (i.1 + 1) := by
  rw [splitRightIndex_def, Fin.val_rev, val_splitLeftIndex]

@[simp]
theorem rev_splitLeftIndex (n : ℕ) (i : Fin n) :
    (splitLeftIndex n i).rev = splitRightIndex n i := by
  rw [splitRightIndex_def]

@[simp]
theorem rev_splitRightIndex (n : ℕ) (i : Fin n) :
    (splitRightIndex n i).rev = splitLeftIndex n i := by
  rw [splitRightIndex_def, Fin.rev_rev]

end Indices

section CommRing

private lemma sum_quadraticMap_apply {ι R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (s : Finset ι) (f : ι → QuadraticMap R M N)
    (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical split hyperbolic quadratic form
`x ↦ ∑ i : Fin n, x (splitLeftIndex n i) * x (splitRightIndex n i)` on `Fin (2 * n) → R`. -/
def splitHyperbolic (R : Type*) [CommRing R] (n : ℕ) : QuadraticForm R (Fin (2 * n) → R) :=
  ∑ i : Fin n, QuadraticMap.proj (R := R) (A := R) (splitLeftIndex n i) (splitRightIndex n i)

theorem splitHyperbolic_def (R : Type*) [CommRing R] (n : ℕ) :
    splitHyperbolic R n =
      ∑ i : Fin n,
        QuadraticMap.proj (R := R) (A := R) (splitLeftIndex n i) (splitRightIndex n i) := by
  rfl

section Applied

variable {R : Type*} [CommRing R]

@[simp]
theorem splitHyperbolic_apply (n : ℕ) (x : Fin (2 * n) → R) :
    splitHyperbolic R n x = ∑ i : Fin n, x (splitLeftIndex n i) * x (splitRightIndex n i) := by
  rw [splitHyperbolic_def, sum_quadraticMap_apply]
  simp [QuadraticMap.proj_apply]

theorem splitHyperbolic_zero_rank (x : Fin (2 * 0) → R) :
    splitHyperbolic R 0 x = 0 := by
  rw [splitHyperbolic_apply]
  simp

theorem splitHyperbolic_three_apply (x : Fin 6 → R) :
    splitHyperbolic R 3 x = x 0 * x 5 + x 1 * x 4 + x 2 * x 3 := by
  rw [splitHyperbolic_apply, Fin.sum_univ_three]
  have hL0 : splitLeftIndex 3 0 = 0 := Fin.ext (by simp)
  have hR0 : splitRightIndex 3 0 = 5 := Fin.ext (by simp)
  have hL1 : splitLeftIndex 3 1 = 1 := Fin.ext (by simp)
  have hR1 : splitRightIndex 3 1 = 4 := Fin.ext (by simp)
  have hL2 : splitLeftIndex 3 2 = 2 := Fin.ext (by simp)
  have hR2 : splitRightIndex 3 2 = 3 := Fin.ext (by simp)
  rw [hL0, hR0, hL1, hR1, hL2, hR2]

/-- Polar form of `splitHyperbolic R n` evaluated on two vectors. -/
@[simp]
theorem polar_splitHyperbolic (n : ℕ) (x y : Fin (2 * n) → R) :
    QuadraticMap.polar (splitHyperbolic R n) x y =
      ∑ i : Fin n,
        (x (splitLeftIndex n i) * y (splitRightIndex n i) +
          x (splitRightIndex n i) * y (splitLeftIndex n i)) := by
  dsimp only [QuadraticMap.polar]
  rw [splitHyperbolic_apply, splitHyperbolic_apply, splitHyperbolic_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Polar bilinear form of `splitHyperbolic R n` evaluated on two vectors. -/
theorem polarBilin_splitHyperbolic_apply (n : ℕ) (x y : Fin (2 * n) → R) :
    (splitHyperbolic R n).polarBilin x y =
      ∑ i : Fin n,
        (x (splitLeftIndex n i) * y (splitRightIndex n i) +
          x (splitRightIndex n i) * y (splitLeftIndex n i)) := by
  rw [QuadraticMap.polarBilin_apply_apply, polar_splitHyperbolic]

/-- Every standard basis vector `Pi.single j c` is isotropic for `splitHyperbolic R n`. -/
theorem splitHyperbolic_single (n : ℕ) (j : Fin (2 * n)) (c : R) :
    splitHyperbolic R n (Pi.single j c) = 0 := by
  classical
  rw [splitHyperbolic_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hL : splitLeftIndex n i = j
  · have hR : splitRightIndex n i ≠ j := by
      intro hR
      have h1 := congrArg Fin.val hL
      have h2 := congrArg Fin.val hR
      simp only [val_splitLeftIndex, val_splitRightIndex] at h1 h2
      omega
    simp [Pi.single_eq_of_ne hR]
  · simp [Pi.single_eq_of_ne hL]

/-- Pairing any vector `x` with the standard basis vector `Pi.single j 1` under the polar bilinear
form of `splitHyperbolic R n` extracts the anti-diagonal coordinate `x j.rev`. -/
theorem polarBilin_splitHyperbolic_single_right (n : ℕ) (x : Fin (2 * n) → R) (j : Fin (2 * n)) :
    (splitHyperbolic R n).polarBilin x (Pi.single j 1) = x j.rev := by
  classical
  rw [polarBilin_splitHyperbolic_apply]
  by_cases hj : j.1 < n
  · let i₀ : Fin n := ⟨j.1, hj⟩
    have hji₀ : splitLeftIndex n i₀ = j := Fin.ext (by simp [i₀])
    rw [Finset.sum_eq_single i₀]
    · have hne : splitRightIndex n i₀ ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [val_splitRightIndex, i₀] at hv
        omega
      rw [hji₀, Pi.single_eq_of_ne hne, Pi.single_eq_same, mul_zero, zero_add, mul_one,
        ← hji₀, rev_splitLeftIndex]
    · intro i _ hi
      have hL : splitLeftIndex n i ≠ j := by
        intro h
        apply hi
        ext
        have hv := congrArg Fin.val h
        simpa [i₀] using hv
      have hR : splitRightIndex n i ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [val_splitRightIndex] at hv
        omega
      simp [Pi.single_eq_of_ne hL, Pi.single_eq_of_ne hR]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · have hjrev : j.rev.1 < n := by
      simp only [Fin.val_rev]
      omega
    let i₀ : Fin n := ⟨j.rev.1, hjrev⟩
    have hLrev : splitLeftIndex n i₀ = j.rev := Fin.ext (by simp [i₀])
    have hji₀ : splitRightIndex n i₀ = j := by
      rw [splitRightIndex_def, hLrev, Fin.rev_rev]
    rw [Finset.sum_eq_single i₀]
    · have hne : splitLeftIndex n i₀ ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [val_splitLeftIndex, i₀, Fin.val_rev] at hv
        omega
      rw [hji₀, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero, add_zero, hLrev]
    · intro i _ hi
      have hR : splitRightIndex n i ≠ j := by
        intro h
        apply hi
        ext
        have hv' := congrArg Fin.rev h
        rw [rev_splitRightIndex] at hv'
        simpa [i₀] using congrArg Fin.val hv'
      have hL : splitLeftIndex n i ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [val_splitLeftIndex] at hv
        omega
      simp [Pi.single_eq_of_ne hL, Pi.single_eq_of_ne hR]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem

private lemma eq_zero_of_forall_polarBilin_splitHyperbolic {n : ℕ} {x : Fin (2 * n) → R}
    (hx : ∀ y : Fin (2 * n) → R, (splitHyperbolic R n).polarBilin x y = 0) : x = 0 := by
  ext j
  have h := hx (Pi.single j.rev 1)
  rwa [polarBilin_splitHyperbolic_single_right, Fin.rev_rev] at h

end Applied

/-- The polar bilinear form of `splitHyperbolic R n` has trivial kernel over every commutative
ring `R`. -/
@[simp]
theorem ker_polarBilin_splitHyperbolic (R : Type*) [CommRing R] (n : ℕ) :
    LinearMap.ker (splitHyperbolic R n).polarBilin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact eq_zero_of_forall_polarBilin_splitHyperbolic fun y ↦
    LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y

/-- The polar bilinear form of `splitHyperbolic R n` is nondegenerate over every commutative
ring `R`. -/
theorem nondegenerate_polarBilin_splitHyperbolic (R : Type*) [CommRing R] (n : ℕ) :
    (splitHyperbolic R n).polarBilin.Nondegenerate :=
  ⟨fun _ hx ↦ eq_zero_of_forall_polarBilin_splitHyperbolic hx,
   fun _ hy ↦ eq_zero_of_forall_polarBilin_splitHyperbolic fun z ↦ by
     rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
       ← QuadraticMap.polarBilin_apply_apply]
     exact hy z⟩

/-- `splitHyperbolic R n` is a nondegenerate quadratic form over every commutative ring `R`. -/
theorem nondegenerate_splitHyperbolic (R : Type*) [CommRing R] (n : ℕ) :
    (splitHyperbolic R n).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot (ker_polarBilin_splitHyperbolic R n)

/-- Linear equivalence splitting `Fin (2 * n) → R` into the first `n` coordinates and the reversed
last `n` coordinates. -/
def splitHyperbolicPairEquiv (R : Type*) [CommRing R] (n : ℕ) :
    ((Fin n → R) × (Fin n → R)) ≃ₗ[R] (Fin (2 * n) → R) where
  toFun p j := if hj : j.1 < n then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.rev.1, by simp [Fin.val_rev]; omega⟩
  map_add' p q := by
    ext j
    by_cases hj : j.1 < n <;> simp [hj]
  map_smul' r p := by
    ext j
    by_cases hj : j.1 < n <;> simp [hj]
  invFun x := (fun i ↦ x (splitLeftIndex n i), fun i ↦ x (splitRightIndex n i))
  left_inv p := by
    ext i
    · dsimp only
      split_ifs with h
      · rfl
      · exact absurd i.2 h
    · dsimp only
      split_ifs with h
      · exfalso
        simp only [val_splitRightIndex] at h
        omega
      · exact congrArg p.2 (Fin.ext (by simp only [rev_splitRightIndex, val_splitLeftIndex]))
  right_inv x := by
    ext j
    dsimp only
    split_ifs with hj
    · rfl
    · congr 1
      rw [splitRightIndex_def]
      have hL : splitLeftIndex n ⟨j.rev.1, by simp [Fin.val_rev]; omega⟩ = j.rev :=
        Fin.ext (by simp)
      rw [hL, Fin.rev_rev]

section PairEquivAPI

variable {R : Type*} [CommRing R]

/-- Evaluation of `(splitHyperbolicPairEquiv R n).symm` as a pair of coordinate slices. -/
theorem splitHyperbolicPairEquiv_symm_apply (n : ℕ) (x : Fin (2 * n) → R) :
    (splitHyperbolicPairEquiv R n).symm x =
      (fun i ↦ x (splitLeftIndex n i), fun i ↦ x (splitRightIndex n i)) := by
  rfl

@[simp]
theorem splitHyperbolicPairEquiv_left (n : ℕ) (p : (Fin n → R) × (Fin n → R)) (i : Fin n) :
    splitHyperbolicPairEquiv R n p (splitLeftIndex n i) = p.1 i := by
  exact congrFun (congrArg Prod.fst ((splitHyperbolicPairEquiv R n).symm_apply_apply p)) i

@[simp]
theorem splitHyperbolicPairEquiv_right (n : ℕ) (p : (Fin n → R) × (Fin n → R)) (i : Fin n) :
    splitHyperbolicPairEquiv R n p (splitRightIndex n i) = p.2 i := by
  exact congrFun (congrArg Prod.snd ((splitHyperbolicPairEquiv R n).symm_apply_apply p)) i

/-- Under `splitHyperbolicPairEquiv`, `splitHyperbolic R n` is the standard dot product
`(u, v) ↦ u ⬝ᵥ v`. -/
theorem splitHyperbolic_splitHyperbolicPairEquiv (n : ℕ) (p : (Fin n → R) × (Fin n → R)) :
    splitHyperbolic R n (splitHyperbolicPairEquiv R n p) = dotProduct p.1 p.2 := by
  simp [splitHyperbolic_apply, dotProduct]

end PairEquivAPI

end CommRing

section FiniteFieldCounts

variable (F : Type*) [Field F] [Fintype F]

private lemma card_ker_dotProduct_of_ne_zero {n : ℕ} {u : Fin n → F} (hu : u ≠ 0) :
    Nat.card {v : Fin n → F // dotProduct u v = 0} = Fintype.card F ^ (n - 1) := by
  classical
  have hn : 1 ≤ n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    exact hu (Subsingleton.elim _ _)
  let φ : (Fin n → F) →ₗ[F] F :=
    { toFun := fun v ↦ dotProduct u v
      map_add' := fun v w ↦ dotProduct_add u v w
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  have hsurj : Function.Surjective φ := by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ 0 := Function.ne_iff.mp hu
    intro c
    let w : Fin n → F := Pi.single i ((u i)⁻¹ * c)
    refine ⟨w, ?_⟩
    change ∑ j : Fin n, u j * w j = c
    rw [Finset.sum_eq_single i]
    · simp [w, hi]
    · intro j _ hj
      simp [w, Pi.single_eq_of_ne hj]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hrang : Module.finrank F (LinearMap.range φ) = 1 := by
    have htop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top, Module.finrank_self]
  have hker_dim : Module.finrank F (LinearMap.ker φ) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrang, Module.finrank_fin_fun] at hrn
    omega
  have hcard := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ)
  rw [hker_dim, ← Nat.card_eq_fintype_card] at hcard
  exact hcard

/-- Over any finite field `F` of cardinality `q` and for `1 ≤ n`, the number of vectors
`x : Fin (2 * n) → F` with `splitHyperbolic F n x = 0` is `q^n + (q^n - 1) * q^(n - 1)`. -/
theorem card_subtype_splitHyperbolic_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {x : Fin (2 * n) → F // splitHyperbolic F n x = 0} =
      Fintype.card F ^ n + (Fintype.card F ^ n - 1) * Fintype.card F ^ (n - 1) := by
  classical
  have _ := hn
  let e : {p : (Fin n → F) × (Fin n → F) // dotProduct p.1 p.2 = 0} ≃
      {x : Fin (2 * n) → F // splitHyperbolic F n x = 0} :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨splitHyperbolicPairEquiv F n p, by rwa [splitHyperbolic_splitHyperbolicPairEquiv]⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨(splitHyperbolicPairEquiv F n).symm x, by
          have h := splitHyperbolic_splitHyperbolicPairEquiv (R := F) n
            ((splitHyperbolicPairEquiv F n).symm x)
          rw [LinearEquiv.apply_symm_apply] at h
          exact h.symm.trans hx⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext ((splitHyperbolicPairEquiv F n).symm_apply_apply p)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext ((splitHyperbolicPairEquiv F n).apply_symm_apply x) }
  rw [← Nat.card_congr e]
  let esigma : {p : (Fin n → F) × (Fin n → F) // dotProduct p.1 p.2 = 0} ≃
      Σ u : Fin n → F, {v : Fin n → F // dotProduct u v = 0} :=
    { toFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨u, ⟨v, h⟩⟩
      invFun := fun ⟨u, ⟨v, h⟩⟩ ↦ ⟨⟨u, v⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr esigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → F))]
  have hzero : Fintype.card {v : Fin n → F // dotProduct (0 : Fin n → F) v = 0} =
      Fintype.card F ^ n := by
    have hall : ∀ v : Fin n → F, dotProduct (0 : Fin n → F) v = 0 := fun v ↦ zero_dotProduct v
    have eqv : {v : Fin n → F // dotProduct (0 : Fin n → F) v = 0} ≃ (Fin n → F) :=
      Equiv.subtypeUnivEquiv hall
    rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin]
  have hrest :
      ∑ u ∈ Finset.univ.erase (0 : Fin n → F),
        Fintype.card {v : Fin n → F // dotProduct u v = 0} =
      (Fintype.card F ^ n - 1) * Fintype.card F ^ (n - 1) := by
    have hconst : ∀ u ∈ Finset.univ.erase (0 : Fin n → F),
        Fintype.card {v : Fin n → F // dotProduct u v = 0} = Fintype.card F ^ (n - 1) := by
      intro u hu
      rw [← Nat.card_eq_fintype_card]
      exact card_ker_dotProduct_of_ne_zero F (Finset.ne_of_mem_erase hu)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [hzero, hrest]

/-- Number of nonzero isotropic vectors of `splitHyperbolic F n` (`1 ≤ n`):
`(q^n - 1) * (q^(n - 1) + 1)`. -/
theorem card_nonzero_splitHyperbolic_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {x : Fin (2 * n) → F // x ≠ 0 ∧ splitHyperbolic F n x = 0} =
      (Fintype.card F ^ n - 1) * (Fintype.card F ^ (n - 1) + 1) := by
  classical
  let Z := {x : Fin (2 * n) → F // splitHyperbolic F n x = 0}
  let z : Z := ⟨0, map_zero _⟩
  let S : Set Z := {z}
  let e : {x : Fin (2 * n) → F // x ≠ 0 ∧ splitHyperbolic F n x = 0} ≃ ↥Sᶜ :=
    { toFun := fun ⟨x, hx0, hQ⟩ ↦ ⟨⟨x, hQ⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨x, hQ⟩, hw⟩ ↦ ⟨x, fun hx0 ↦ hw (Subtype.ext hx0), hQ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum : Nat.card ↥S + Nat.card ↥Sᶜ = Nat.card Z := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl S)
  have hS : Nat.card ↥S = 1 := Nat.card_unique
  have hZ : Nat.card Z =
      Fintype.card F ^ n + (Fintype.card F ^ n - 1) * Fintype.card F ^ (n - 1) :=
    card_subtype_splitHyperbolic_eq_zero F hn
  rw [Nat.card_congr e]
  set q := Fintype.card F
  have hqn : 1 ≤ q ^ n := Nat.one_le_pow n q Fintype.card_pos
  have hSc : Nat.card ↥Sᶜ = q ^ n + (q ^ n - 1) * q ^ (n - 1) - 1 := by omega
  rw [hSc]
  have htot : 1 ≤ q ^ n + (q ^ n - 1) * q ^ (n - 1) := by omega
  zify [hqn, htot]
  ring

/-- Projective isotropic point count identity
`|Q^+(2n - 1, F)| * (|F| - 1) = (|F|^n - 1) * (|F|^(n - 1) + 1)` for `1 ≤ n`. -/
theorem card_projectiveQuadric_splitHyperbolic_mul {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↥(Projectivization.projectiveQuadric (splitHyperbolic F n)) * (Fintype.card F - 1) =
      (Fintype.card F ^ n - 1) * (Fintype.card F ^ (n - 1) + 1) := by
  classical
  let nzEquiv := Projectivization.nonZeroEquivProjectivizationProdUnits F (Fin (2 * n) → F)
  have hiff : ∀ v : {v : Fin (2 * n) → F // v ≠ 0},
      splitHyperbolic F n v.1 = 0 ↔
        (nzEquiv v).1 ∈ Projectivization.projectiveQuadric (splitHyperbolic F n) := by
    intro ⟨v, hv⟩
    have hmk : (nzEquiv ⟨v, hv⟩).1 = Projectivization.mk F v hv := rfl
    rw [hmk, Projectivization.mk_mem_projectiveQuadric_iff]
  let restrictEquiv :
      {x : Fin (2 * n) → F // x ≠ 0 ∧ splitHyperbolic F n x = 0} ≃
        ↥(Projectivization.projectiveQuadric (splitHyperbolic F n)) × Fˣ :=
    { toFun := fun x ↦
        ⟨⟨(nzEquiv ⟨x.1, x.2.1⟩).1, (hiff ⟨x.1, x.2.1⟩).mp x.2.2⟩,
          (nzEquiv ⟨x.1, x.2.1⟩).2⟩
      invFun := fun pu ↦
        let w := nzEquiv.symm (pu.1.1, pu.2)
        ⟨w.1, w.2, (hiff w).mpr (by simp [w, pu.1.2])⟩
      left_inv := fun x ↦ by
        ext1
        simp only [Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun pu ↦ by
        ext1
        · ext1
          simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
  have hcard := Nat.card_congr restrictEquiv
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units,
    card_nonzero_splitHyperbolic_eq_zero F hn] at hcard
  exact hcard.symm

/-- Over any finite field `F` of cardinality `q`, the Klein quadric `Q^+(5, q)` in `ℙ F (Fin 6 → F)`
has `(q^2 + 1) * (q^2 + q + 1)` points. -/
theorem card_projectiveQuadric_splitHyperbolic_three :
    Nat.card ↥(Projectivization.projectiveQuadric (splitHyperbolic F 3)) =
      (Fintype.card F ^ 2 + 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  have hmul := card_projectiveQuadric_splitHyperbolic_mul F (n := 3) (by omega)
  set q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hsub : 0 < q - 1 := by omega
  have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
  have hfac : (q ^ 3 - 1) * (q ^ 2 + 1) = ((q ^ 2 + 1) * (q ^ 2 + q + 1)) * (q - 1) := by
    zify [hq1, hq3]
    ring
  rw [show (3 - 1 : ℕ) = 2 from rfl, hfac] at hmul
  exact Nat.eq_of_mul_eq_mul_right hsub hmul

/-- Over `ZMod 2` and for `1 ≤ n`, the hyperbolic quadric `Q^+(2n - 1, 2)` in
`ℙ (ZMod 2) (Fin (2 * n) → ZMod 2)` has `2^(2n - 1) + 2^(n - 1) - 1` isotropic points. -/
theorem card_projectiveQuadric_splitHyperbolic_zmod_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↥(Projectivization.projectiveQuadric (splitHyperbolic (ZMod 2) n)) =
      2 ^ (2 * n - 1) + 2 ^ (n - 1) - 1 := by
  have hmul := card_projectiveQuadric_splitHyperbolic_mul (ZMod 2) hn
  rw [ZMod.card 2, show 2 - 1 = 1 from rfl, mul_one] at hmul
  rw [hmul]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have h2 : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_pow _ 2 (by omega)
  have h3 : 1 ≤ 2 ^ (2 * n - 1) + 2 ^ (n - 1) := le_add_right h2
  have hpow1 : (2 : ℤ) ^ n * (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ (2 * n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  zify [h1, h3]
  linear_combination hpow1 + hpow2

/-- Over `ZMod 2` and for `1 ≤ n`, the external locus `PG(2n - 1, 2) \ Q^+(2n - 1, 2)` has
`2^(2n - 1) - 2^(n - 1)` points. -/
theorem card_compl_projectiveQuadric_splitHyperbolic_zmod_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↥(Projectivization.projectiveQuadric (splitHyperbolic (ZMod 2) n))ᶜ =
      2 ^ (2 * n - 1) - 2 ^ (n - 1) := by
  classical
  set P := ℙ (ZMod 2) (Fin (2 * n) → ZMod 2)
  set S := Projectivization.projectiveQuadric (splitHyperbolic (ZMod 2) n)
  have htot : Nat.card P = 2 ^ (2 * n) - 1 := by
    have h := Projectivization.card (ZMod 2) (Fin (2 * n) → ZMod 2)
    rw [Nat.card_zmod, Nat.card_fun, Nat.card_fin] at h
    simpa [P] using h.symm
  have hiso : Nat.card ↥S = 2 ^ (2 * n - 1) + 2 ^ (n - 1) - 1 :=
    card_projectiveQuadric_splitHyperbolic_zmod_two hn
  have hsum : Nat.card ↥S + Nat.card ↥Sᶜ = Nat.card P := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl S)
  have hle : 2 ^ (n - 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2n : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
    rw [pow_succ']
  have hbpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by omega)
  have hpos : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_pow _ 2 (by omega)
  rw [h2n] at htot
  omega

end FiniteFieldCounts

end QuadraticForm
