module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Self-Dual Lattices, Poisson Summation, and Unitary Theta Automorphy

Adelic Poisson summation on self-dual discrete subgroups of normalized Haar covolume one,
generator-by-generator unitary theta automorphy across the Siegel Levi subgroup, Siegel unipotent
radical, unitary isometry group, and long Weyl inversion element, Bruhat closure descent,
Hermitian-moment Fourier orbital decomposition, archimedean Siegel moderate-growth bounds on
integer matrix lattices, unconditional self-dual `2 × 2` matrix lattices over `ZMod 4` and
`ZMod 9`, and sharpness counterexamples.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211, Thm. 6.
* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113 (1965).
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004), 241–277.
-/

@[expose] public section

open Finset Matrix

namespace NumberTheory.Automorphic.PoissonThetaAutomorph

/-! ### Section 1: Self-dual discrete subgroups and covolume-one Poisson summation -/

private theorem addChar_map_sum {R ι : Type*} [CommRing R] (ψ : AddChar R ℂ) (s : Finset ι)
    (f : ι → R) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, ψ.map_add_eq_mul, ih, Finset.prod_insert ha]

/-- Underlying finite set of an additive subgroup `L` inside a finite commutative group `A`. -/
noncomputable def subFinset {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A) :
    Finset A := @Finset.filter A (· ∈ L) (Classical.decPred (· ∈ L)) Finset.univ

@[scoped simp] theorem mem_subFinset {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A)
    (x : A) : x ∈ subFinset L ↔ x ∈ L := by
  unfold subFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem sum_subFinset_bij {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A)
    (g invG : A → A) (hg : ∀ x ∈ L, g x ∈ L) (hinv : ∀ x ∈ L, invG x ∈ L)
    (hleft : ∀ x ∈ L, invG (g x) = x) (hright : ∀ x ∈ L, g (invG x) = x) (f : A → ℂ) :
    (∑ x ∈ subFinset L, f (g x)) = ∑ y ∈ subFinset L, f y := by
  refine Finset.sum_bij (fun x _ ↦ g x)
    (fun x hx ↦ (mem_subFinset L _).mpr (hg x ((mem_subFinset L x).mp hx))) ?_ ?_ (fun _ _ ↦ rfl)
  · intro x₁ hx₁ x₂ hx₂ hEq
    rw [← hleft x₁ ((mem_subFinset L x₁).mp hx₁), ← hleft x₂ ((mem_subFinset L x₂).mp hx₂), hEq]
  · intro y hy
    have hyL := (mem_subFinset L y).mp hy
    exact ⟨invG y, (mem_subFinset L _).mpr (hinv y hyL), hright y hyL⟩

/-- Every additive subgroup of a finite group has positive cardinality since `0 ∈ L`. -/
theorem card_subFinset_pos {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A) :
    0 < (subFinset L).card := Finset.card_pos.mpr ⟨0, (mem_subFinset L 0).mpr L.zero_mem⟩

private theorem subFinset_top {A : Type*} [AddCommGroup A] [Fintype A] :
    subFinset (⊤ : AddSubgroup A) = Finset.univ := Finset.ext fun _ ↦ by simp

private theorem subFinset_bot {A : Type*} [AddCommGroup A] [Fintype A] :
    subFinset (⊥ : AddSubgroup A) = {0} := Finset.ext fun _ ↦ by simp

/-- Orthogonal dual subgroup `L^⊥ = {y ∈ A | ∀ x ∈ L, ψ (pair x y) = 1}`. -/
def dualSubgroup {R A : Type*} [CommRing R] [AddCommGroup A] (ψ : AddChar R ℂ)
    (pair : A →+ A →+ R) (L : AddSubgroup A) : AddSubgroup A where
  carrier := {y : A | ∀ x ∈ L, ψ (pair x y) = 1}
  zero_mem' _ _ := by simp
  add_mem' hy₁ hy₂ x hx := by rw [map_add, ψ.map_add_eq_mul, hy₁ x hx, hy₂ x hx, mul_one]
  neg_mem' hy x hx := by rw [map_neg, ψ.map_neg_eq_inv, hy x hx, inv_one]

@[scoped simp] theorem mem_dualSubgroup {R A : Type*} [CommRing R] [AddCommGroup A]
    (ψ : AddChar R ℂ) (pair : A →+ A →+ R) (L : AddSubgroup A) (y : A) :
    y ∈ dualSubgroup ψ pair L ↔ ∀ x ∈ L, ψ (pair x y) = 1 := Iff.rfl

@[scoped simp] theorem dualSubgroup_bot {R A : Type*} [CommRing R] [AddCommGroup A]
    (ψ : AddChar R ℂ) (pair : A →+ A →+ R) : dualSubgroup ψ pair (⊥ : AddSubgroup A) = ⊤ :=
  AddSubgroup.ext fun _ ↦ by simp

/-- Character-level symmetry `ψ (pair x y) = ψ (pair y x)` of a biadditive pairing. -/
def IsSymmPair {R A : Type*} [CommRing R] [AddCommGroup A] (ψ : AddChar R ℂ)
    (pair : A →+ A →+ R) : Prop := ∀ x y : A, ψ (pair x y) = ψ (pair y x)

/-- Nondegeneracy of `(ψ, pair)` on `A`: only `0 ∈ A` pairs trivially with all of `A`. -/
def IsNondegenPair {R A : Type*} [CommRing R] [AddCommGroup A] (ψ : AddChar R ℂ)
    (pair : A →+ A →+ R) : Prop := dualSubgroup ψ pair ⊤ = ⊥

/-- Self-duality `L^⊥ = L` of a discrete subgroup `L ≤ A` under `(ψ, pair)`. -/
def IsSelfDual {R A : Type*} [CommRing R] [AddCommGroup A] (ψ : AddChar R ℂ)
    (pair : A →+ A →+ R) (L : AddSubgroup A) : Prop := dualSubgroup ψ pair L = L

/-- On `y ∈ dualSubgroup ψ pair L`, the character sum over `L` equals `|L|`. -/
theorem char_sum_eq_card {R A : Type*} [CommRing R] [AddCommGroup A] [Fintype A] (ψ : AddChar R ℂ)
    (pair : A →+ A →+ R) (L : AddSubgroup A) {y : A} (hy : y ∈ dualSubgroup ψ pair L) :
    ∑ x ∈ subFinset L, ψ (pair x y) = ((subFinset L).card : ℂ) := by
  rw [Finset.sum_congr rfl fun x hx ↦ hy x ((mem_subFinset L x).mp hx), Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- Outside `dualSubgroup ψ pair L`, translation invariance annihilates the character sum. -/
theorem char_sum_eq_zero {R A : Type*} [CommRing R] [AddCommGroup A] [Fintype A] (ψ : AddChar R ℂ)
    (pair : A →+ A →+ R) (L : AddSubgroup A) {y : A} (hy : y ∉ dualSubgroup ψ pair L) :
    ∑ x ∈ subFinset L, ψ (pair x y) = 0 := by
  rw [mem_dualSubgroup] at hy
  push Not at hy
  obtain ⟨x₀, hx₀, hne⟩ := hy
  set S : ℂ := ∑ x ∈ subFinset L, ψ (pair x y)
  have hbij := sum_subFinset_bij L (fun x ↦ x + x₀) (fun x ↦ x - x₀)
    (fun _ hx ↦ L.add_mem hx hx₀) (fun _ hx ↦ L.sub_mem hx hx₀)
    (fun x _ ↦ add_sub_cancel_right x x₀) (fun x _ ↦ sub_add_cancel x x₀) (fun z ↦ ψ (pair z y))
  have hshift : S = ψ (pair x₀ y) * S := by
    calc
      S = ∑ x ∈ subFinset L, ψ (pair (x + x₀) y) := hbij.symm
      _ = ∑ x ∈ subFinset L, ψ (pair x₀ y) * ψ (pair x y) := Finset.sum_congr rfl fun _ _ ↦ by
        rw [AddMonoidHom.map_add, AddMonoidHom.add_apply, ψ.map_add_eq_mul, mul_comm]
      _ = ψ (pair x₀ y) * S := (Finset.mul_sum _ _ _).symm
  have hzero : (ψ (pair x₀ y) - 1) * S = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp hzero).resolve_left fun h1 ↦ hne (sub_eq_zero.mp h1)

/-- Double-sum identity `|A| = |L|^2` for a self-dual subgroup under a symmetric nondegenerate
character pairing. -/
theorem card_eq_sq_of_selfDual {R A : Type*} [CommRing R] [AddCommGroup A] [Fintype A]
    {ψ : AddChar R ℂ} {pair : A →+ A →+ R} {L : AddSubgroup A} (hsym : IsSymmPair ψ pair)
    (hnd : IsNondegenPair ψ pair) (hL : IsSelfDual ψ pair L) :
    Fintype.card A = (subFinset L).card ^ 2 := by
  classical
  have hleft : (∑ z : A, ∑ x ∈ subFinset L, ψ (pair x z)) = (((subFinset L).card ^ 2 : ℕ) : ℂ) := by
    have hcongr : ∀ z : A, (∑ x ∈ subFinset L, ψ (pair x z)) =
        if z ∈ subFinset L then ((subFinset L).card : ℂ) else 0 := fun z ↦ by
      by_cases hz : z ∈ L
      · simp only [(mem_subFinset L z).mpr hz, ↓reduceIte, char_sum_eq_card ψ pair L (hL.symm ▸ hz)]
      · simp only [mt (mem_subFinset L z).mp hz, ↓reduceIte,
          char_sum_eq_zero ψ pair L (fun h ↦ hz (hL ▸ h))]
    simp_rw [hcongr]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hright : (∑ z : A, ∑ x ∈ subFinset L, ψ (pair x z)) = (Fintype.card A : ℂ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ subFinset L, (∑ z : A, ψ (pair x z)) =
        if x = 0 then (Fintype.card A : ℂ) else 0 := fun x _ ↦ by
      have heq : (∑ z : A, ψ (pair x z)) = ∑ z ∈ subFinset ⊤, ψ (pair z x) := by
        rw [subFinset_top]
        exact Finset.sum_congr rfl fun z _ ↦ hsym x z
      rw [heq]
      by_cases hx0 : x = 0
      · subst hx0
        simp only [↓reduceIte]
        rw [char_sum_eq_card ψ pair ⊤ (dualSubgroup ψ pair ⊤).zero_mem, subFinset_top,
          Finset.card_univ]
      · simp only [hx0, ↓reduceIte]
        exact char_sum_eq_zero ψ pair ⊤ (hnd.symm ▸ mt AddSubgroup.mem_bot.mp hx0)
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp only [(mem_subFinset L 0).mpr L.zero_mem, ↓reduceIte]
  exact Nat.cast_injective (hright.symm.trans hleft)

/-- Self-dual normalized Haar covolume `|L| / √|A|` of a subgroup `L ≤ A`. -/
noncomputable def haarCovol {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A) : ℝ :=
  ((subFinset L).card : ℝ) / Real.sqrt (Fintype.card A : ℝ)

/-- Every self-dual subgroup under a symmetric nondegenerate pairing has `haarCovol L = 1`. -/
theorem haarCovol_eq_one {R A : Type*} [CommRing R] [AddCommGroup A] [Fintype A] {ψ : AddChar R ℂ}
    {pair : A →+ A →+ R} {L : AddSubgroup A} (hsym : IsSymmPair ψ pair)
    (hnd : IsNondegenPair ψ pair) (hL : IsSelfDual ψ pair L) : haarCovol L = 1 := by
  unfold haarCovol
  rw [card_eq_sq_of_selfDual hsym hnd hL]
  have hpos : (0 : ℝ) < ((subFinset L).card : ℝ) := Nat.cast_pos.mpr (card_subFinset_pos L)
  rw [Nat.cast_pow, Real.sqrt_sq hpos.le, div_self (ne_of_gt hpos)]

/-- Finite-adelic Fourier transform `Φ̂(y) = |L|⁻¹ ∑_{z ∈ A} Φ(z) ψ(pair z y)`. -/
noncomputable def fourierTrans {R A : Type*} [CommRing R] [AddCommGroup A] [Fintype A]
    (ψ : AddChar R ℂ) (pair : A →+ A →+ R) (L : AddSubgroup A) (Φ : A → ℂ) (y : A) : ℂ :=
  ((subFinset L).card : ℂ)⁻¹ * ∑ z : A, Φ z * ψ (pair z y)

/-- For a self-dual subgroup, the `|L|⁻¹` normalization of `fourierTrans` equals `(√|A|)⁻¹`. -/
theorem fourierTrans_sqrt {R A : Type*} [CommRing R] [AddCommGroup A] [Fintype A] {ψ : AddChar R ℂ}
    {pair : A →+ A →+ R} {L : AddSubgroup A} (hsym : IsSymmPair ψ pair)
    (hnd : IsNondegenPair ψ pair) (hL : IsSelfDual ψ pair L) (Φ : A → ℂ) (y : A) :
    fourierTrans ψ pair L Φ y =
      ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ * ∑ z : A, Φ z * ψ (pair z y) := by
  unfold fourierTrans
  rw [card_eq_sq_of_selfDual hsym hnd hL, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- Discrete subgroup sum `∑_{x ∈ L} Φ(x)`. -/
noncomputable def thetaSum {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A)
    (Φ : A → ℂ) : ℂ := ∑ x ∈ subFinset L, Φ x

/-- Covolume-one adelic Poisson summation `∑_{x ∈ L} Φ(x) = ∑_{y ∈ L} Φ̂(y)` on a self-dual
discrete subgroup `L ≤ A`. -/
theorem poisson_thetaSum {R A : Type*} [CommRing R] [AddCommGroup A] [Fintype A] {ψ : AddChar R ℂ}
    {pair : A →+ A →+ R} {L : AddSubgroup A} (hsym : IsSymmPair ψ pair)
    (hL : IsSelfDual ψ pair L) (Φ : A → ℂ) :
    thetaSum L Φ = thetaSum L (fourierTrans ψ pair L Φ) := by
  classical
  unfold thetaSum fourierTrans
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  have hcard_ne : ((subFinset L).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_subFinset_pos L))
  have hterm : ∀ z : A, ((subFinset L).card : ℂ)⁻¹ * (∑ y ∈ subFinset L, Φ z * ψ (pair z y)) =
      if z ∈ subFinset L then Φ z else 0 := fun z ↦ by
    have hsym_sum : (∑ y ∈ subFinset L, Φ z * ψ (pair z y)) =
        Φ z * ∑ y ∈ subFinset L, ψ (pair y z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hsym z y]
    rw [hsym_sum]
    by_cases hz : z ∈ L
    · simp only [(mem_subFinset L z).mpr hz, ↓reduceIte]
      rw [char_sum_eq_card ψ pair L (hL.symm ▸ hz), ← mul_assoc,
        mul_comm (((subFinset L).card : ℂ)⁻¹) (Φ z), mul_assoc, inv_mul_cancel₀ hcard_ne, mul_one]
    · simp only [mt (mem_subFinset L z).mp hz, ↓reduceIte]
      rw [char_sum_eq_zero ψ pair L (fun h ↦ hz (hL ▸ h)), mul_zero, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-! ### Section 2: Matrix lattices, Hermitian Gram pairings, and infinite `tsum` theta series -/

/-- Entrywise `m × r` matrix lattice subgroup built from a one-dimensional subgroup `L₀ ≤ R`. -/
def matrixSubgroup {R : Type*} [CommRing R] (m r : ℕ) (L₀ : AddSubgroup R) :
    AddSubgroup (Matrix (Fin m) (Fin r) R) where
  carrier := {x | ∀ i j, x i j ∈ L₀}
  zero_mem' _ _ := L₀.zero_mem
  add_mem' hx hy i j := L₀.add_mem (hx i j) (hy i j)
  neg_mem' hx i j := L₀.neg_mem (hx i j)

@[scoped simp] theorem mem_matrixSubgroup {R : Type*} [CommRing R] {m r : ℕ} (L₀ : AddSubgroup R)
    (x : Matrix (Fin m) (Fin r) R) : x ∈ matrixSubgroup m r L₀ ↔ ∀ i j, x i j ∈ L₀ := Iff.rfl

/-- Scalar star-bilinear pairing `(a, b) ↦ star a * b` on a star-ring `R`. -/
def ringPairHom {R : Type*} [CommRing R] [StarRing R] : R →+ R →+ R where
  toFun a := { toFun := fun b ↦ star a * b, map_zero' := mul_zero _, map_add' := mul_add _ }
  map_zero' := AddMonoidHom.ext fun _ ↦ by simp
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ by simp [star_add, add_mul]

@[scoped simp] theorem ringPairHom_apply {R : Type*} [CommRing R] [StarRing R] (a b : R) :
    ringPairHom a b = star a * b := rfl

/-- Quadratic Hermitian moment matrix `xᴴ * H * x` of an `m × r` matrix `x`. -/
@[scoped simp] def gramQuad {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (x : Matrix (Fin m) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  xᴴ * H * x

/-- If `H` is Hermitian (`Hᴴ = H`), then every moment matrix `gramQuad H x` is Hermitian. -/
theorem gramQuad_conjTranspose {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) R} (hH : Hᴴ = H) (x : Matrix (Fin m) (Fin r) R) :
    (gramQuad H x)ᴴ = gramQuad H x := by
  simp only [gramQuad, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH,
    Matrix.mul_assoc]

/-- Biadditive trace Gram pairing `(x, y) ↦ trace(xᴴ * H * y)` on `m × r` matrices. -/
def gramPairHom {R : Type*} [CommRing R] [StarRing R] {m r : ℕ} (H : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin r) R →+ Matrix (Fin m) (Fin r) R →+ R where
  toFun x :=
    { toFun := fun y ↦ (xᴴ * H * y).trace
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add] }
  map_zero' := AddMonoidHom.ext fun _ ↦ by simp
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ by simp [Matrix.conjTranspose_add, Matrix.add_mul]

@[scoped simp] theorem gramPairHom_apply {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (x y : Matrix (Fin m) (Fin r) R) :
    gramPairHom H x y = (xᴴ * H * y).trace := rfl

/-- When `H` is Hermitian and `ψ` is star-invariant, `gramPairHom H` is `ψ`-symmetric. -/
theorem isSymmPair_gramPair {R : Type*} [CommRing R] [StarRing R] {m : ℕ} (r : ℕ)
    {H : Matrix (Fin m) (Fin m) R} {ψ : AddChar R ℂ} (hH : Hᴴ = H)
    (hψ : ∀ z : R, ψ (star z) = ψ z) : IsSymmPair ψ (gramPairHom (r := r) H) := fun x y ↦ by
  rw [gramPairHom_apply, gramPairHom_apply, ← hψ (xᴴ * H * y).trace]
  congr 1
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]

private theorem trace_conjTranspose_one_mul {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    (x y : Matrix (Fin m) (Fin r) R) :
    (xᴴ * (1 : Matrix (Fin m) (Fin m) R) * y).trace =
      ∑ j : Fin r, ∑ i : Fin m, star (x i j) * y i j := by
  rw [Matrix.mul_one, Matrix.trace]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply]

private theorem trace_single_one_mul {R : Type*} [CommRing R] [StarRing R] {m r : ℕ} (i₀ : Fin m)
    (j₀ : Fin r) (a : R) (y : Matrix (Fin m) (Fin r) R) :
    ((Matrix.single i₀ j₀ a)ᴴ * (1 : Matrix (Fin m) (Fin m) R) * y).trace = star a * y i₀ j₀ := by
  rw [trace_conjTranspose_one_mul, Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single i₀]
    · simp
    · exact fun _ _ hi ↦ by simp [hi.symm]
    · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀
  · exact fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj.symm]
  · exact fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀

/-- Tensor-product lifting: if `L₀ ≤ R` is self-dual under `(ψ, ringPairHom)`, then
`matrixSubgroup m r L₀` is self-dual on `m × r` matrices under `gramPairHom 1`. -/
theorem isSelfDual_matrix {R : Type*} [CommRing R] [StarRing R] (m r : ℕ) {ψ : AddChar R ℂ}
    {L₀ : AddSubgroup R} (hL₀ : IsSelfDual ψ ringPairHom L₀) :
    IsSelfDual ψ (gramPairHom (r := r) (1 : Matrix (Fin m) (Fin m) R))
      (matrixSubgroup m r L₀) := by
  ext y
  rw [mem_dualSubgroup, mem_matrixSubgroup]
  refine ⟨fun hy i₀ j₀ ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hmem : y i₀ j₀ ∈ dualSubgroup ψ ringPairHom L₀ := fun a ha ↦ by
      have hE : Matrix.single i₀ j₀ a ∈ matrixSubgroup m r L₀ := fun i j ↦ by
        simp only [Matrix.single_apply]
        split_ifs
        · exact ha
        · exact L₀.zero_mem
      have hval := hy (Matrix.single i₀ j₀ a) hE
      rwa [gramPairHom_apply, trace_single_one_mul] at hval
    rwa [hL₀] at hmem
  · rw [gramPairHom_apply, trace_conjTranspose_one_mul, addChar_map_sum]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [addChar_map_sum]
    exact Finset.prod_eq_one fun i _ ↦ (hL₀.symm ▸ hy i j) (x i j) (hx i j)

/-- Tensor-product lifting of nondegeneracy from `R` to `Matrix (Fin m) (Fin r) R`. -/
theorem isNondegen_matrix {R : Type*} [CommRing R] [StarRing R] (m r : ℕ) {ψ : AddChar R ℂ}
    (hnd : IsNondegenPair ψ ringPairHom) :
    IsNondegenPair ψ (gramPairHom (r := r) (1 : Matrix (Fin m) (Fin m) R)) := by
  ext y
  rw [mem_dualSubgroup, AddSubgroup.mem_bot]
  refine ⟨fun hy ↦ Matrix.ext fun i₀ j₀ ↦ ?_, fun hy ↦ hy ▸ fun _ _ ↦ by simp⟩
  have hmem : y i₀ j₀ ∈ dualSubgroup ψ ringPairHom ⊤ := fun a _ ↦ by
    have hval := hy (Matrix.single i₀ j₀ a) trivial
    rwa [gramPairHom_apply, trace_single_one_mul] at hval
  rwa [hnd, AddSubgroup.mem_bot] at hmem

/-- Predicate that `u : Matrix (Fin m) (Fin m) R` preserves `H` (`uᴴ * H * u = H`). -/
def IsUnitaryMat {R : Type*} [CommRing R] [StarRing R] {m : ℕ} (H u : Matrix (Fin m) (Fin m) R) :
    Prop := uᴴ * H * u = H

/-- The identity matrix is `H`-unitary. -/
theorem isUnitaryMat_one {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (H : Matrix (Fin m) (Fin m) R) : IsUnitaryMat H 1 := by simp [IsUnitaryMat]

/-- Product of two `H`-unitary matrices is `H`-unitary. -/
theorem isUnitaryMat_mul {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {H u₁ u₂ : Matrix (Fin m) (Fin m) R} (hu₁ : IsUnitaryMat H u₁) (hu₂ : IsUnitaryMat H u₂) :
    IsUnitaryMat H (u₁ * u₂) := by
  unfold IsUnitaryMat at hu₁ hu₂ ⊢
  calc
    (u₁ * u₂)ᴴ * H * (u₁ * u₂) = u₂ᴴ * (u₁ᴴ * H * u₁) * u₂ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = H := by rw [hu₁, hu₂]

/-- Nonsingular inverse of an `H`-unitary matrix with unit determinant is `H`-unitary. -/
theorem isUnitaryMat_inv {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {H u : Matrix (Fin m) (Fin m) R} (hu_det : IsUnit u.det) (hu : IsUnitaryMat H u) :
    IsUnitaryMat H u⁻¹ := by
  unfold IsUnitaryMat at hu ⊢
  have hmul : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u hu_det
  have hct : (u⁻¹)ᴴ * uᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one]
  calc
    (u⁻¹)ᴴ * H * u⁻¹ = (u⁻¹)ᴴ * (uᴴ * H * u) * u⁻¹ := by rw [hu]
    _ = ((u⁻¹)ᴴ * uᴴ) * H * (u * u⁻¹) := by simp only [Matrix.mul_assoc]
    _ = H := by rw [hct, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Left multiplication by an `H`-unitary matrix preserves `gramQuad H`. -/
theorem gramQuad_unitary_mul {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    {H u : Matrix (Fin m) (Fin m) R} (hu : IsUnitaryMat H u) (x : Matrix (Fin m) (Fin r) R) :
    gramQuad H (u * x) = gramQuad H x := by
  calc
    gramQuad H (u * x) = xᴴ * (uᴴ * H * u) * x := by
      simp only [gramQuad, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = gramQuad H x := by rw [hu, gramQuad]

/-- Left multiplication by an `H`-unitary matrix preserves `gramPairHom H`. -/
theorem gramPair_unitary_mul {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    {H u : Matrix (Fin m) (Fin m) R} (hu : IsUnitaryMat H u) (x y : Matrix (Fin m) (Fin r) R) :
    gramPairHom H (u * x) (u * y) = gramPairHom H x y := by
  have hmat : (u * x)ᴴ * H * (u * y) = xᴴ * H * y := by
    calc
      (u * x)ᴴ * H * (u * y) = xᴴ * (uᴴ * H * u) * y := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = xᴴ * H * y := by rw [hu]
  rw [gramPairHom_apply, gramPairHom_apply, hmat]

/-- Unitary isometry subgroup `U(H) ≤ GL_m(R)` of matrices satisfying `uᴴ * H * u = H`. -/
def unitaryGroup {R : Type*} [CommRing R] [StarRing R] {m : ℕ} (H : Matrix (Fin m) (Fin m) R) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) R) where
  carrier := {u | IsUnitaryMat H u.1}
  one_mem' := isUnitaryMat_one H
  mul_mem' hu₁ hu₂ := isUnitaryMat_mul hu₁ hu₂
  inv_mem' {u} hu := by
    change IsUnitaryMat H (↑u⁻¹ : Matrix (Fin m) (Fin m) R)
    rw [Matrix.coe_units_inv]
    exact isUnitaryMat_inv (Matrix.isUnit_det_of_right_inverse (Units.mul_inv u)) hu

@[scoped simp] theorem mem_unitaryGroup {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (u : Matrix.GeneralLinearGroup (Fin m) R) :
    u ∈ unitaryGroup H ↔ IsUnitaryMat H u.1 := Iff.rfl

private noncomputable def leviEquiv {R : Type*} [CommRing R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (a : Matrix (Fin r) (Fin r) R) (ha : IsUnit a.det)
    (hL : ∀ x ∈ L, x * a ∈ L) (hLinv : ∀ x ∈ L, x * a⁻¹ ∈ L) : L ≃ L where
  toFun x := ⟨x.1 * a, hL x.1 x.2⟩
  invFun x := ⟨x.1 * a⁻¹, hLinv x.1 x.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv a ha, Matrix.mul_one]
  right_inv x := Subtype.ext <| by
    dsimp only
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul a ha, Matrix.mul_one]

private noncomputable def unitEquiv {R : Type*} [CommRing R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (δ : Matrix (Fin m) (Fin m) R) (hδ : IsUnit δ.det)
    (hL : ∀ x ∈ L, δ * x ∈ L) (hLinv : ∀ x ∈ L, δ⁻¹ * x ∈ L) : L ≃ L where
  toFun x := ⟨δ⁻¹ * x.1, hLinv x.1 x.2⟩
  invFun x := ⟨δ * x.1, hL x.1 x.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv δ hδ, Matrix.one_mul]
  right_inv x := Subtype.ext <| by
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul δ hδ, Matrix.one_mul]

/-- Countable/general discrete subgroup theta series `∑'_{x : L} Φ(x)`. -/
noncomputable def thetaTsum {A : Type*} [AddCommGroup A] (L : AddSubgroup A) (Φ : A → ℂ) : ℂ :=
  ∑' x : L, Φ x.1

/-- On a finite ambient group `A`, `thetaTsum` agrees identically with `thetaSum`. -/
theorem thetaTsum_eq_thetaSum {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A)
    (Φ : A → ℂ) : thetaTsum L Φ = thetaSum L Φ := by
  classical
  unfold thetaTsum thetaSum
  rw [tsum_fintype]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ (mem_subFinset L x.1).mpr x.2)
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    (fun y hy ↦ ⟨⟨y, (mem_subFinset L y).mp hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Unitary-translated infinite `tsum` theta kernel `∑'_{x : L} Φ(h⁻¹ * x)`. -/
noncomputable def unitThetaTsum {R : Type*} [CommRing R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) : ℂ :=
  ∑' x : L, Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x.1)

/-- Siegel Levi Weil operator `(ω_Levi(a) Φ)(x) = chiVal * absPow * Φ(x * a)`. -/
@[scoped simp] def leviAct {R : Type*} [CommRing R] {m r : ℕ} (chiVal absPow : ℂ)
    (a : Matrix (Fin r) (Fin r) R) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (x : Matrix (Fin m) (Fin r) R) : ℂ := chiVal * absPow * Φ (x * a)

/-- Infinite `tsum` rational `GL_r` Siegel Levi invariance when `chiVal = 1` and `absPow = 1`. -/
theorem unitThetaTsum_levi {R : Type*} [CommRing R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (a : Matrix (Fin r) (Fin r) R) (ha : IsUnit a.det)
    (hL : ∀ x ∈ L, x * a ∈ L) (hLinv : ∀ x ∈ L, x * a⁻¹ ∈ L) {chiVal absPow : ℂ}
    (hchi : chiVal = 1) (habs : absPow = 1) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R)
    (hsum : Summable (fun x : L ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x.1))) :
    Summable (fun x : L ↦ leviAct chiVal absPow a Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x.1)) ∧
      unitThetaTsum L (leviAct chiVal absPow a Φ) h = unitThetaTsum L Φ h := by
  subst hchi
  subst habs
  have hcomp : (fun x : L ↦ leviAct 1 1 a Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x.1)) =
      (fun y : L ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * y.1)) ∘ leviEquiv L a ha hL hLinv :=
    funext fun _ ↦ by simp [leviEquiv, Function.comp_apply, Matrix.mul_assoc]
  refine ⟨hcomp ▸ (leviEquiv L a ha hL hLinv).summable_iff.mpr hsum, ?_⟩
  unfold unitThetaTsum
  rw [hcomp]
  exact (leviEquiv L a ha hL hLinv).tsum_eq
    (fun y : L ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * y.1))

private theorem mul_nonsing_inv_rev {R : Type*} [CommRing R] {m : ℕ}
    {δ h : Matrix (Fin m) (Fin m) R} (hδ : IsUnit δ.det) (hh : IsUnit h.det) :
    (δ * h)⁻¹ = h⁻¹ * δ⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    calc (δ * h) * (h⁻¹ * δ⁻¹) = δ * (h * h⁻¹) * δ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv h hh, Matrix.mul_one, Matrix.mul_nonsing_inv δ hδ]

/-- Infinite `tsum` left invariance under rational unitary isometries `δ ∈ U(H)` stabilizing `L`. -/
theorem unitThetaTsum_unitary {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) R} (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (δ : Matrix (Fin m) (Fin m) R) (hδ : IsUnit δ.det) (hu : IsUnitaryMat H δ)
    (hL : ∀ x ∈ L, δ * x ∈ L) (hLinv : ∀ x ∈ L, δ⁻¹ * x ∈ L) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    {h : Matrix (Fin m) (Fin m) R} (hh : IsUnit h.det)
    (hsum : Summable (fun x : L ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x.1))) :
    (Summable (fun x : L ↦ Φ (((δ * h)⁻¹ : Matrix (Fin m) (Fin m) R) * x.1)) ∧
      IsUnitaryMat H δ⁻¹) ∧ unitThetaTsum L Φ (δ * h) = unitThetaTsum L Φ h := by
  have hcomp : (fun x : L ↦ Φ (((δ * h)⁻¹ : Matrix (Fin m) (Fin m) R) * x.1)) =
      (fun y : L ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * y.1)) ∘ unitEquiv L δ hδ hL hLinv :=
    funext fun _ ↦ by simp [unitEquiv, Function.comp_apply, mul_nonsing_inv_rev hδ hh,
      Matrix.mul_assoc]
  refine ⟨⟨hcomp ▸ (unitEquiv L δ hδ hL hLinv).summable_iff.mpr hsum, isUnitaryMat_inv hδ hu⟩, ?_⟩
  unfold unitThetaTsum
  rw [hcomp]
  exact (unitEquiv L δ hδ hL hLinv).tsum_eq
    (fun y : L ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * y.1))

/-- Triviality of an additive character `ψ : AddChar R ℂ` on a rational base subring `F₀ ≤ R`. -/
def IsRationalTriv {R : Type*} [CommRing R] (F₀ : Subring R) (ψ : AddChar R ℂ) : Prop :=
  ∀ s ∈ F₀, ψ s = 1

/-- Siegel unipotent Weil operator `(ω_Unip(b) Φ)(x) = ψ(trace(b * gramQuad H x)) * Φ(x)`. -/
@[scoped simp] def unipAct {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (ψ : AddChar R ℂ) (b : Matrix (Fin r) (Fin r) R)
    (Φ : Matrix (Fin m) (Fin r) R → ℂ) (x : Matrix (Fin m) (Fin r) R) : ℂ :=
  ψ (b * gramQuad H x).trace * Φ x

/-- Infinite `tsum` rational Siegel unipotent invariance when `ψ` vanishes on `F₀`. -/
theorem unitThetaTsum_unip {R : Type*} [CommRing R] [StarRing R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (F₀ : Subring R) {ψ : AddChar R ℂ} (hψ : IsRationalTriv F₀ ψ)
    (b : Matrix (Fin r) (Fin r) R) (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (Φ : Matrix (Fin m) (Fin r) R → ℂ) (h : Matrix (Fin m) (Fin m) R)
    (htr : ∀ x ∈ L, (b * gramQuad H ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x)).trace ∈ F₀) :
    unitThetaTsum L (unipAct H ψ b Φ) h = unitThetaTsum L Φ h := by
  unfold unitThetaTsum
  exact tsum_congr fun x ↦ by rw [unipAct, hψ _ (htr x.1 x.2), one_mul]

/-! ### Section 3: Unitary theta kernel, Weyl inversion, Bruhat closure, and Fourier orbitals -/

private theorem mat_inv_one {R : Type*} [CommRing R] {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) R)⁻¹ = 1 := by simp

/-- Finite-adelic unitary theta kernel `θ(Φ, h) = ∑_{x ∈ L} Φ(h⁻¹ * x)`. -/
noncomputable def unitTheta {R : Type*} [CommRing R] [Fintype R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) : ℂ :=
  thetaSum L (fun x ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x))

private theorem unitTheta_eq_tsum {R : Type*} [CommRing R] [Fintype R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) : unitTheta L Φ h = unitThetaTsum L Φ h :=
  (thetaTsum_eq_thetaSum L _).symm

/-- Rational Siegel Levi invariance `θ(ω_Levi(a) Φ, h) = θ(Φ, h)`. -/
theorem unitTheta_leviAct {R : Type*} [CommRing R] [Fintype R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (a : Matrix (Fin r) (Fin r) R) (ha : IsUnit a.det)
    (hL : ∀ x ∈ L, x * a ∈ L) (hLinv : ∀ x ∈ L, x * a⁻¹ ∈ L) {chiVal absPow : ℂ}
    (hchi : chiVal = 1) (habs : absPow = 1) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) :
    unitTheta L (leviAct chiVal absPow a Φ) h = unitTheta L Φ h := by
  rw [unitTheta_eq_tsum, unitTheta_eq_tsum]
  exact (unitThetaTsum_levi L a ha hL hLinv hchi habs Φ h Summable.of_finite).2

/-- Rational Siegel unipotent invariance `θ(ω_Unip(b) Φ, h) = θ(Φ, h)` when `h` stabilizes `L`. -/
theorem unitTheta_unipAct {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (F₀ : Subring R) {ψ : AddChar R ℂ} (hψ : IsRationalTriv F₀ ψ)
    (b : Matrix (Fin r) (Fin r) R) (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (htr : ∀ y ∈ L, (b * gramQuad H y).trace ∈ F₀) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) (hhL : ∀ x ∈ L, (h⁻¹ : Matrix (Fin m) (Fin m) R) * x ∈ L) :
    unitTheta L (unipAct H ψ b Φ) h = unitTheta L Φ h := by
  rw [unitTheta_eq_tsum, unitTheta_eq_tsum]
  exact unitThetaTsum_unip H F₀ hψ b L Φ h fun x hx ↦ htr _ (hhL x hx)

/-- Rational unitary left-isometry invariance `θ(Φ, δ * h) = θ(Φ, h)` when `IsUnit h.det`. -/
theorem unitTheta_unitary {R : Type*} [CommRing R] [Fintype R] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (δ : Matrix (Fin m) (Fin m) R) (hδ : IsUnit δ.det)
    (hL : ∀ x ∈ L, δ * x ∈ L) (hLinv : ∀ x ∈ L, δ⁻¹ * x ∈ L) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    {h : Matrix (Fin m) (Fin m) R} (hh : IsUnit h.det) :
    unitTheta L Φ (δ * h) = unitTheta L Φ h := by
  unfold unitTheta thetaSum
  have hcongr : ∀ x ∈ subFinset L, Φ (((δ * h)⁻¹ : Matrix (Fin m) (Fin m) R) * x) =
      Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * (δ⁻¹ * x)) :=
    fun _ _ ↦ by simp [mul_nonsing_inv_rev hδ hh, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_subFinset_bij L (fun x ↦ δ⁻¹ * x) (fun x ↦ δ * x) hLinv hL
    (fun _ _ ↦ by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv δ hδ, Matrix.one_mul])
    (fun _ _ ↦ by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul δ hδ, Matrix.one_mul])
    (fun y ↦ Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * y))

/-- Isometric `U(H)` equivariance of `fourierTrans` at `h ∈ U(H)` with unit determinant. -/
theorem fourierTrans_unitary {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (ψ : AddChar R ℂ) (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    {h : Matrix (Fin m) (Fin m) R} (hh_det : IsUnit h.det) (hh : IsUnitaryMat H h)
    (Φ : Matrix (Fin m) (Fin r) R → ℂ) (y : Matrix (Fin m) (Fin r) R) :
    fourierTrans ψ (gramPairHom H) L (fun z ↦ Φ (h⁻¹ * z)) y =
      fourierTrans ψ (gramPairHom H) L Φ (h⁻¹ * y) := by
  unfold fourierTrans
  congr 1
  let e : Matrix (Fin m) (Fin r) R ≃ Matrix (Fin m) (Fin r) R :=
    { toFun := fun w ↦ h * w, invFun := fun z ↦ h⁻¹ * z
      left_inv := fun w ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul h hh_det, Matrix.one_mul]
      right_inv := fun z ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv h hh_det, Matrix.one_mul] }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw := e.left_inv w
  have hy := e.right_inv y
  dsimp only [e, Equiv.coe_fn_mk] at hw hy ⊢
  rw [hw]
  congr 2
  conv_lhs => rw [← hy]
  exact gramPair_unitary_mul hh w (h⁻¹ * y)

/-- Long Weyl inversion operator `weylAct` scaling `fourierTrans` by `γGlob ^ r`. -/
@[scoped simp] noncomputable def weylAct {R : Type*} [CommRing R] [StarRing R] [Fintype R]
    {m r : ℕ} (H : Matrix (Fin m) (Fin m) R) (ψ : AddChar R ℂ)
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (γGlob : ℂ) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (y : Matrix (Fin m) (Fin r) R) : ℂ := γGlob ^ r * fourierTrans ψ (gramPairHom H) L Φ y

/-- Long Weyl element `w_r` theta invariance `θ(ω(w_r) Φ, h) = θ(Φ, h)` proved from covolume-one
Poisson summation, global Weil index triviality `γGlob = 1`, and `U(H)`-equivariance. -/
theorem unitTheta_weylAct {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) R} {ψ : AddChar R ℂ} {L : AddSubgroup (Matrix (Fin m) (Fin r) R)}
    (hsym : IsSymmPair ψ (gramPairHom (r := r) H)) (hL : IsSelfDual ψ (gramPairHom H) L)
    {γGlob : ℂ} (hγ : γGlob = 1) {h : Matrix (Fin m) (Fin m) R} (hh_det : IsUnit h.det)
    (hh : IsUnitaryMat H h) (Φ : Matrix (Fin m) (Fin r) R → ℂ) :
    unitTheta L (weylAct H ψ L γGlob Φ) h = unitTheta L Φ h := by
  subst hγ
  unfold unitTheta
  have hcongr : (fun y ↦ weylAct H ψ L 1 Φ (h⁻¹ * y)) =
      fourierTrans ψ (gramPairHom H) L (fun z ↦ Φ (h⁻¹ * z)) := funext fun y ↦ by
    rw [weylAct, one_pow, one_mul, fourierTrans_unitary H ψ L hh_det hh Φ y]
  rw [hcongr]
  exact (poisson_thetaSum hsym hL (fun z ↦ Φ (h⁻¹ * z))).symm

/-- Predicate that an operator `T` preserves the discrete lattice sum functional `thetaSum L`. -/
def IsLatticeInv {A : Type*} [AddCommGroup A] [Fintype A] (L : AddSubgroup A)
    (T : (A → ℂ) → (A → ℂ)) : Prop := ∀ Φ : A → ℂ, thetaSum L (T Φ) = thetaSum L Φ

/-- The global Weyl inversion operator `weylAct H ψ L 1` satisfies `IsLatticeInv`. -/
theorem isLatticeInv_weylAct {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) R} {ψ : AddChar R ℂ} {L : AddSubgroup (Matrix (Fin m) (Fin r) R)}
    (hsym : IsSymmPair ψ (gramPairHom (r := r) H)) (hL : IsSelfDual ψ (gramPairHom H) L) :
    IsLatticeInv L (weylAct H ψ L 1) := fun Φ ↦ by
  have heq : weylAct H ψ L 1 Φ = fourierTrans ψ (gramPairHom H) L Φ := funext fun _ ↦ by simp
  rw [heq]
  exact (poisson_thetaSum hsym hL Φ).symm

private theorem linEnd_one_apply {V : Type*} [AddCommMonoid V] [Module ℂ V] (x : V) :
    (1 : V →ₗ[ℂ] V) x = x := rfl

private theorem linEnd_mul_apply {V : Type*} [AddCommMonoid V] [Module ℂ V] (f g : V →ₗ[ℂ] V)
    (x : V) : (f * g) x = f (g x) := rfl

/-- Subgroup closure preservation of `IsLatticeInv` for any group representation `ω`. -/
theorem isLatticeInv_closure {A G : Type*} [AddCommGroup A] [Fintype A] [Group G]
    (L : AddSubgroup A) (ω : G →* ((A → ℂ) →ₗ[ℂ] (A → ℂ))) {S : Set G}
    (hS : ∀ s ∈ S, IsLatticeInv L (ω s)) {γ : G} (hγ : γ ∈ Subgroup.closure S) :
    IsLatticeInv L (ω γ) := by
  induction hγ using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => exact fun _ ↦ by rw [map_one, linEnd_one_apply]
  | mul x y _ _ ihx ihy => exact fun Φ ↦ by rw [map_mul, linEnd_mul_apply, ihx (ω y Φ), ihy Φ]
  | inv x _ ihx =>
    intro Φ
    rw [← ihx (ω x⁻¹ Φ), ← linEnd_mul_apply, ← map_mul, mul_inv_cancel, map_one, linEnd_one_apply]

/-- Two-variable unitary theta series `θ_Φ(g, h) = ∑_{x ∈ L} (ω(g) Φ)(h⁻¹ * x)`. -/
noncomputable def thetaSeries {R G : Type*} [CommRing R] [Fintype R] [Group G] {m r : ℕ}
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (ω : G →* ((Matrix (Fin m) (Fin r) R → ℂ) →ₗ[ℂ] (Matrix (Fin m) (Fin r) R → ℂ)))
    (Φ : Matrix (Fin m) (Fin r) R → ℂ) (g : G) (h : Matrix (Fin m) (Fin m) R) : ℂ :=
  unitTheta L (ω g Φ) h

/-- Weil's Bruhat closure automorphy theorem: if a generating set `S ⊆ G` preserves `thetaSum L`
and commutes with left `U(H)` translation, then `θ_Φ(γ * g, δ * h) = θ_Φ(g, h)` for all
`γ ∈ Subgroup.closure S` and rational `δ ∈ U(H)`. -/
theorem thetaSeries_closure {R G : Type*} [CommRing R] [StarRing R] [Fintype R] [Group G]
    {m r : ℕ} {H : Matrix (Fin m) (Fin m) R} (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (ω : G →* ((Matrix (Fin m) (Fin r) R → ℂ) →ₗ[ℂ] (Matrix (Fin m) (Fin r) R → ℂ)))
    {S : Set G} (hS_inv : ∀ s ∈ S, IsLatticeInv L (ω s))
    (hS_comm : ∀ s ∈ S, ∀ u : unitaryGroup H, ∀ Ψ : Matrix (Fin m) (Fin r) R → ℂ,
      (fun x ↦ ω s Ψ ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)) =
        ω s (fun x ↦ Ψ ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)))
    {γ : G} (hγ : γ ∈ Subgroup.closure S) (g : G) (δ : unitaryGroup H)
    (hL : ∀ x ∈ L, δ.1.1 * x ∈ L) (hLinv : ∀ x ∈ L, (δ.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x ∈ L)
    (h : unitaryGroup H) (Φ : Matrix (Fin m) (Fin r) R → ℂ) :
    thetaSeries L ω Φ (γ * g) (δ * h).1.1 = thetaSeries L ω Φ g h.1.1 := by
  have hcomm_closure : ∀ u : unitaryGroup H, ∀ Ψ : Matrix (Fin m) (Fin r) R → ℂ,
      (fun x ↦ ω γ Ψ ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)) =
        ω γ (fun x ↦ Ψ ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)) := by
    induction hγ using Subgroup.closure_induction with
    | mem s hs => exact hS_comm s hs
    | one => exact fun _ _ ↦ by rw [map_one, linEnd_one_apply, linEnd_one_apply]
    | mul x y _ _ ihx ihy =>
      intro u Ψ
      rw [map_mul, linEnd_mul_apply, ihx u (ω y Ψ), ihy u Ψ, linEnd_mul_apply]
    | inv x _ ihx =>
      intro u Ψ
      have hstep := congrArg (ω x⁻¹) (ihx u (ω x⁻¹ Ψ))
      have hc1 : ω x (ω x⁻¹ Ψ) = Ψ := by
        rw [← linEnd_mul_apply, ← map_mul, mul_inv_cancel, map_one, linEnd_one_apply]
      have hc2 : ω x⁻¹ (ω x (fun z ↦ (ω x⁻¹ Ψ) ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * z))) =
          fun z ↦ (ω x⁻¹ Ψ) ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * z) := by
        rw [← linEnd_mul_apply, ← map_mul, inv_mul_cancel, map_one, linEnd_one_apply]
      rw [hc1, hc2] at hstep
      exact hstep.symm
  have hdet : IsUnit δ.1.1.det := Matrix.isUnit_det_of_right_inverse (Units.mul_inv δ.1)
  have hhdet : IsUnit h.1.1.det := Matrix.isUnit_det_of_right_inverse (Units.mul_inv h.1)
  change thetaSeries L ω Φ (γ * g) (δ.1.1 * h.1.1) = thetaSeries L ω Φ g h.1.1
  rw [thetaSeries, unitTheta_unitary L δ.1.1 hdet hL hLinv (ω (γ * g) Φ) hhdet]
  unfold thetaSeries unitTheta
  have hfun : (fun x ↦ (ω (γ * g) Φ) ((h.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)) =
      ω γ (fun x ↦ ω g Φ ((h.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)) := by
    rw [map_mul, linEnd_mul_apply, ← hcomm_closure h (ω g Φ)]
  rw [hfun]
  exact isLatticeInv_closure L ω hS_inv hγ _

/-- Full rational automorphy `θ_Φ(γ * g, δ * h) = θ_Φ(g, h)` across all `γ : G` when Bruhat
generation `Subgroup.closure S = ⊤` holds. -/
theorem thetaSeries_bruhat_top {R G : Type*} [CommRing R] [StarRing R] [Fintype R] [Group G]
    {m r : ℕ} {H : Matrix (Fin m) (Fin m) R} (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (ω : G →* ((Matrix (Fin m) (Fin r) R → ℂ) →ₗ[ℂ] (Matrix (Fin m) (Fin r) R → ℂ)))
    {S : Set G} (hBruhat : Subgroup.closure S = ⊤) (hS_inv : ∀ s ∈ S, IsLatticeInv L (ω s))
    (hS_comm : ∀ s ∈ S, ∀ u : unitaryGroup H, ∀ Ψ : Matrix (Fin m) (Fin r) R → ℂ,
      (fun x ↦ ω s Ψ ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)) =
        ω s (fun x ↦ Ψ ((u.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x)))
    (γ g : G) (δ : unitaryGroup H) (hL : ∀ x ∈ L, δ.1.1 * x ∈ L)
    (hLinv : ∀ x ∈ L, (δ.1.1⁻¹ : Matrix (Fin m) (Fin m) R) * x ∈ L)
    (h : unitaryGroup H) (Φ : Matrix (Fin m) (Fin r) R → ℂ) :
    thetaSeries L ω Φ (γ * g) (δ * h).1.1 = thetaSeries L ω Φ g h.1.1 :=
  thetaSeries_closure L ω hS_inv hS_comm (hBruhat.symm ▸ Subgroup.mem_top γ) g δ hL hLinv h Φ

/-- `T`-th Hermitian-moment Fourier orbital partial theta series summing `Φ(h⁻¹ * x)` over
lattice vectors `x ∈ L` with `gramQuad H x = T`. -/
noncomputable def thetaOrbital {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (T : Matrix (Fin r) (Fin r) R) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) : ℂ :=
  ∑ x ∈ @Finset.filter (Matrix (Fin m) (Fin r) R) (fun x ↦ gramQuad H x = T)
    (Classical.decPred _) (subFinset L), Φ ((h⁻¹ : Matrix (Fin m) (Fin m) R) * x)

private theorem filter_classical_eq {α : Type*} (p : α → Prop) [d : DecidablePred p]
    (s : Finset α) : @Finset.filter α p (Classical.decPred p) s = @Finset.filter α p d s :=
  Finset.ext fun _ ↦ by simp only [Finset.mem_filter]

/-- Exact Hermitian-moment Fourier orbital decomposition `θ(Φ, h) = ∑_T θ_{Φ, T}(h)`. -/
theorem unitTheta_eq_orbital_sum {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (Φ : Matrix (Fin m) (Fin r) R → ℂ) (h : Matrix (Fin m) (Fin m) R) :
    unitTheta L Φ h = ∑ T : Matrix (Fin r) (Fin r) R, thetaOrbital H L T Φ h := by
  classical
  unfold unitTheta thetaSum thetaOrbital
  simp_rw [filter_classical_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Matrix (Fin r) (Fin r) R)))
    (fun _ _ ↦ Finset.mem_univ _)]

/-- Every non-Hermitian matrix `T` (`Tᴴ ≠ T`) has vanishing Fourier orbital `thetaOrbital`. -/
theorem thetaOrbital_zero_nonherm {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) R} (hH : Hᴴ = H) (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    {T : Matrix (Fin r) (Fin r) R} (hT : Tᴴ ≠ T) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) : thetaOrbital H L T Φ h = 0 := by
  classical
  unfold thetaOrbital
  rw [filter_classical_eq]
  exact Finset.sum_eq_zero fun x hx ↦
    absurd ((Finset.mem_filter.mp hx).2 ▸ gramQuad_conjTranspose hH x) hT

/-- For `m ≥ 2, r ≥ 2` over a nontrivial star-ring, the elementary off-diagonal matrix
`Matrix.single 0 1 1` is non-Hermitian and its Fourier orbital vanishes identically. -/
theorem thetaOrbital_single_zero {R : Type*} [CommRing R] [StarRing R] [Nontrivial R] [Fintype R]
    {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) {H : Matrix (Fin m) (Fin m) R} (hH : Hᴴ = H)
    (L : AddSubgroup (Matrix (Fin m) (Fin r) R)) (Φ : Matrix (Fin m) (Fin r) R → ℂ)
    (h : Matrix (Fin m) (Fin m) R) : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ ∧
      thetaOrbital H L (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1) Φ h = 0 := by
  refine ⟨by simp, thetaOrbital_zero_nonherm hH L (fun hEq ↦ ?_) Φ h⟩
  have hval := congrArg (fun M : Matrix (Fin r) (Fin r) R ↦ M ⟨0, by omega⟩ ⟨1, by omega⟩) hEq
  simp [Matrix.conjTranspose_apply] at hval

/-- Siegel unipotent Fourier eigencharacter law on each moment orbital `T` when `h ∈ U(H)`. -/
theorem thetaOrbital_unipAct {R : Type*} [CommRing R] [StarRing R] [Fintype R] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) R) (ψ : AddChar R ℂ) (L : AddSubgroup (Matrix (Fin m) (Fin r) R))
    (b T : Matrix (Fin r) (Fin r) R) {h : Matrix (Fin m) (Fin m) R} (hh_det : IsUnit h.det)
    (hh : IsUnitaryMat H h) (Φ : Matrix (Fin m) (Fin r) R → ℂ) :
    thetaOrbital H L T (unipAct H ψ b Φ) h = ψ (b * T).trace * thetaOrbital H L T Φ h := by
  classical
  unfold thetaOrbital
  rw [filter_classical_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [unipAct, gramQuad_unitary_mul (isUnitaryMat_inv hh_det hh) x, (Finset.mem_filter.mp hx).2]

/-! ### Section 4: Moderate growth on archimedean Siegel sets -/

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (hfa.trans (hfg a (Finset.mem_insert_self a t)))

/-- Euclidean squared norm `∑_{i : Fin m} x_{i, j}^2` of the `j`-th column of `x`. -/
def colSqNorm {m r : ℕ} (x : Matrix (Fin m) (Fin r) ℝ) (j : Fin r) : ℝ := ∑ i : Fin m, (x i j) ^ 2

/-- Column squared norm scales quadratically under diagonal column rescaling by `t`. -/
@[scoped simp] theorem colSqNorm_scale {m r : ℕ} (t : Fin r → ℝ) (x : Matrix (Fin m) (Fin r) ℝ)
    (j : Fin r) : colSqNorm (Matrix.of fun i k ↦ t k * x i k) j = (t j) ^ 2 * colSqNorm x j := by
  unfold colSqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_pow (t j) (x i j) 2

/-- Archimedean Gaussian Schwartz majorant `C * exp(-π ∑_j ‖x_j‖²)`. -/
noncomputable def gaussMajorant {m r : ℕ} (C : ℝ) (x : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  C * Real.exp (-Real.pi * ∑ j : Fin r, colSqNorm x j)

@[scoped simp] theorem gaussMajorant_zero {m r : ℕ} (C : ℝ) :
    gaussMajorant C (0 : Matrix (Fin m) (Fin r) ℝ) = C := by simp [gaussMajorant, colSqNorm]

/-- Archimedean Siegel diagonal torus action `(ω_∞(m(t)) Φ)(x) = (∏_j t_j^{m/2}) Φ(x · diag(t))`. -/
@[scoped simp] noncomputable def diagTorusAct (m : ℕ) {r : ℕ} (t : Fin r → ℝ)
    (Φ : Matrix (Fin m) (Fin r) ℝ → ℂ) (x : Matrix (Fin m) (Fin r) ℝ) : ℂ :=
  ((∏ j : Fin r, (t j) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * Φ (Matrix.of fun i j ↦ t j * x i j)

/-- Moderate-growth Siegel envelope `∏_{j : Fin r} (t_j^{m/2} + t_j^{-m/2})`. -/
noncomputable def siegelFactor (m : ℕ) {r : ℕ} (t : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, ((t j) ^ ((m : ℝ) / 2) + (t j) ^ (-((m : ℝ) / 2)))

/-- Strict positivity of `siegelFactor m t` for positive diagonal torus parameters `0 < t j`. -/
theorem siegelFactor_pos (m : ℕ) {r : ℕ} {t : Fin r → ℝ} (ht : ∀ j, 0 < t j) :
    0 < siegelFactor m t :=
  Finset.prod_pos fun j _ ↦ add_pos (Real.rpow_pos_of_pos (ht j) _) (Real.rpow_pos_of_pos (ht j) _)

/-- AM-GM lower bound: for `r ≥ 2` and `0 < t j`, `siegelFactor m t ≥ 2^r ≥ 4`. -/
theorem four_le_siegelFactor (m : ℕ) {r : ℕ} (hr : 2 ≤ r) {t : Fin r → ℝ} (ht : ∀ j, 0 < t j) :
    4 ≤ siegelFactor m t := by
  have h2pow : (2 : ℝ) ^ r ≤ siegelFactor m t := by
    unfold siegelFactor
    have hconst : (2 : ℝ) ^ r = ∏ _j : Fin r, (2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    refine prod_le_prod_real Finset.univ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
    set u := (t j) ^ ((m : ℝ) / 2)
    have hu : 0 < u := Real.rpow_pos_of_pos (ht j) _
    rw [Real.rpow_neg (ht j).le]
    refine le_of_mul_le_mul_right ?_ hu
    rw [add_mul, inv_mul_cancel₀ (ne_of_gt hu)]
    nlinarith [sq_nonneg (u - 1)]
  exact ((by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2) ▸ pow_le_pow_right₀ (by norm_num) hr).trans h2pow

/-- Monotonicity of the moderate-growth bound `C' * siegelFactor m t` in the constant `C'`. -/
theorem siegelBound_mono (m : ℕ) {r : ℕ} {t : Fin r → ℝ} (ht : ∀ j, 0 < t j) {C₁ C₂ : ℝ}
    (hC : C₁ ≤ C₂) : C₁ * siegelFactor m t ≤ C₂ * siegelFactor m t :=
  mul_le_mul_of_nonneg_right hC (siegelFactor_pos m ht).le

/-- On the Minkowskian Siegel domain `t_j ≥ c₀ > 0`, `siegelFactor m t` is bounded purely by the
high-height power `(1 + c₀^{-m})^r ∏_j t_j^{m/2}`. -/
theorem siegelFactor_siegelSet (m : ℕ) {r : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) {t : Fin r → ℝ}
    (ht : ∀ j, c₀ ≤ t j) :
    siegelFactor m t ≤ (1 + c₀ ^ (-(m : ℝ))) ^ r * ∏ j : Fin r, (t j) ^ ((m : ℝ) / 2) := by
  unfold siegelFactor
  have h1 : (1 + c₀ ^ (-(m : ℝ))) ^ r * ∏ j : Fin r, (t j) ^ ((m : ℝ) / 2) =
      ∏ j : Fin r, ((1 + c₀ ^ (-(m : ℝ))) * (t j) ^ ((m : ℝ) / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1]
  refine prod_le_prod_real Finset.univ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have htj : 0 < t j := lt_of_lt_of_le hc₀ (ht j)
    exact (add_pos (Real.rpow_pos_of_pos htj _) (Real.rpow_pos_of_pos htj _)).le
  · have htj : 0 < t j := lt_of_lt_of_le hc₀ (ht j)
    have hlo : c₀ ^ ((m : ℝ) / 2) ≤ (t j) ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow hc₀.le (ht j) (div_nonneg (Nat.cast_nonneg m) (by norm_num))
    have hhi : (t j) ^ (-((m : ℝ) / 2)) ≤ c₀ ^ (-((m : ℝ) / 2)) := by
      rw [Real.rpow_neg htj.le, Real.rpow_neg hc₀.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc₀ _) hlo
    have hprod : 1 ≤ c₀ ^ (-((m : ℝ) / 2)) * (t j) ^ ((m : ℝ) / 2) := by
      have hid : (1 : ℝ) = c₀ ^ (-((m : ℝ) / 2)) * c₀ ^ ((m : ℝ) / 2) := by
        rw [← Real.rpow_add hc₀, neg_add_cancel, Real.rpow_zero]
      exact hid.trans_le (mul_le_mul_of_nonneg_left hlo (Real.rpow_pos_of_pos hc₀ _).le)
    have hsplit : c₀ ^ (-((m : ℝ) / 2)) ≤ c₀ ^ (-(m : ℝ)) * (t j) ^ ((m : ℝ) / 2) := by
      have hexp : -(m : ℝ) = -((m : ℝ) / 2) + -((m : ℝ) / 2) := by ring
      rw [hexp, Real.rpow_add hc₀, mul_assoc]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hprod (Real.rpow_pos_of_pos hc₀ (-((m : ℝ) / 2))).le
    linarith

/-- Cast embedding of integer `m × r` matrices `Matrix (Fin m) (Fin r) ℤ` into real matrices. -/
@[scoped simp] def intCastMat {m r : ℕ} (x : Matrix (Fin m) (Fin r) ℤ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (x i j : ℝ)

private theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

private theorem sum_gauss_icc_le {t : ℝ} (ht : 0 < t) (M : ℕ) :
    (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-Real.pi * t ^ 2 * (k : ℝ) ^ 2)) ≤
      4 * (t⁻¹ + 1) := by
  let N : ℕ := Nat.floor t⁻¹ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hNt : 1 ≤ (N : ℝ) * t := by
    have hgt : t⁻¹ < (N : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t⁻¹
    exact (inv_mul_cancel₀ (ne_of_gt ht) ▸ mul_lt_mul_of_pos_right hgt ht).le
  have hN_le : (N : ℝ) ≤ t⁻¹ + 1 := by
    dsimp only [N]
    push_cast
    linarith [Nat.floor_le (inv_nonneg.mpr ht.le)]
  let Q : ℕ := M / N + 1
  let box : Finset (ℕ × (Fin N × Bool)) := (Finset.range Q) ×ˢ Finset.univ
  let emb : ℤ → ℕ × (Fin N × Bool) := fun k ↦
    (k.natAbs / N, (⟨k.natAbs % N, Nat.mod_lt _ hN_pos⟩, decide (0 ≤ k)))
  have hemb_inj : Set.InjOn emb (Finset.Icc (-(M : ℤ)) (M : ℤ)) := fun a _ b _ hab ↦ by
    have hdiv : a.natAbs / N = b.natAbs / N := congrArg Prod.fst hab
    have hmod : a.natAbs % N = b.natAbs % N := congrArg (fun p ↦ p.2.1.1) hab
    have hnat : a.natAbs = b.natAbs := by
      rw [← Nat.div_add_mod a.natAbs N, ← Nat.div_add_mod b.natAbs N, hdiv, hmod]
    have hsign : 0 ≤ a ↔ 0 ≤ b := decide_eq_decide.mp (congrArg (fun p ↦ p.2.2) hab)
    omega
  have hsub : Finset.image emb (Finset.Icc (-(M : ℤ)) (M : ℤ)) ⊆ box := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hinj : (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-Real.pi * t ^ 2 * (k : ℝ) ^ 2)) ≤
      ∑ p ∈ box, Real.exp (-Real.pi * t ^ 2 * ((p.1 * N + p.2.1.1 : ℕ) : ℝ) ^ 2) := by
    have hrew : (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-Real.pi * t ^ 2 * (k : ℝ) ^ 2)) =
        ∑ p ∈ Finset.image emb (Finset.Icc (-(M : ℤ)) (M : ℤ)),
          Real.exp (-Real.pi * t ^ 2 * ((p.1 * N + p.2.1.1 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_image hemb_inj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdm : (emb k).1 * N + (emb k).2.1.1 = k.natAbs := by
        dsimp only [emb]
        rw [mul_comm, Nat.div_add_mod]
      rw [hdm, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Real.exp_nonneg _)
  have hblock : (∑ p ∈ box, Real.exp (-Real.pi * t ^ 2 * ((p.1 * N + p.2.1.1 : ℕ) : ℝ) ^ 2)) ≤
      ∑ p ∈ box, Real.exp (-1) ^ p.1 := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hge_qN : (p.1 : ℝ) * (N : ℝ) ≤ ((p.1 * N + p.2.1.1 : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg p.2.1.1 : (0 : ℝ) ≤ p.2.1.1)]
    have htn : (p.1 : ℝ) ≤ t * ((p.1 * N + p.2.1.1 : ℕ) : ℝ) := by
      calc
        (p.1 : ℝ) ≤ (p.1 : ℝ) * ((N : ℝ) * t) :=
          (mul_one (p.1 : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_left hNt (Nat.cast_nonneg p.1))
        _ = t * ((p.1 : ℝ) * (N : ℝ)) := by ring
        _ ≤ t * ((p.1 * N + p.2.1.1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hge_qN ht.le
    have hsq : (p.1 : ℝ) ≤ (t * ((p.1 * N + p.2.1.1 : ℕ) : ℝ)) ^ 2 := by
      have hcast : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by
        simpa [sq] using (by exact_mod_cast Nat.le_mul_self p.1 : (p.1 : ℝ) ≤ p.1 * p.1)
      exact hcast.trans (pow_le_pow_left₀ (Nat.cast_nonneg p.1) htn 2)
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hpi_sq : (p.1 : ℝ) ≤ Real.pi * t ^ 2 * ((p.1 * N + p.2.1.1 : ℕ) : ℝ) ^ 2 :=
      (one_mul (p.1 : ℝ)).symm.trans_le ((mul_le_mul hpi hsq
        (Nat.cast_nonneg p.1) (by positivity)).trans_eq (by ring))
    linarith
  have hgeom : (∑ p ∈ box, Real.exp (-1) ^ p.1) ≤ 4 * (N : ℝ) := by
    dsimp only [box]
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    have hid : (1 - Real.exp (-1)) * (∑ q ∈ Finset.range Q, Real.exp (-1) ^ q) =
        1 - Real.exp (-1) ^ Q := by linarith [geom_sum_mul_neg (Real.exp (-1)) Q]
    have hmul : (1 / 2 : ℝ) * (∑ q ∈ Finset.range Q, Real.exp (-1) ^ q) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [exp_neg_one_le_half])
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Real.exp_nonneg _) _)).trans
        (hid ▸ sub_le_self 1 (pow_nonneg (Real.exp_nonneg _) Q))
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  linarith

private theorem rpow_half_add_pow_le (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2 : ℝ))) ^ m ≤
      2 ^ m * (t ^ ((m : ℝ) / 2) + t ^ (-((m : ℝ) / 2))) := by
  have h1 : (t ^ (1 / 2 : ℝ)) ^ m = t ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    ring_nf
  have h2 : (t ^ (-(1 / 2 : ℝ))) ^ m = t ^ (-((m : ℝ) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    ring_nf
  have hnn : 0 ≤ t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2 : ℝ)) :=
    (add_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos ht _)).le
  by_cases hge : 1 ≤ t
  · have hle := Real.rpow_le_rpow_of_exponent_le hge (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
    have hp : (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2 : ℝ))) ^ m ≤ 2 ^ m * t ^ ((m : ℝ) / 2) :=
      (mul_pow 2 (t ^ (1 / 2 : ℝ)) m ▸ pow_le_pow_left₀ hnn (by linarith) m).trans_eq (by rw [h1])
    exact hp.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_pos_of_pos ht _).le) (by positivity))
  · push Not at hge
    have hle := Real.rpow_le_rpow_of_exponent_ge ht hge.le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
    have hp : (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2 : ℝ))) ^ m ≤ 2 ^ m * t ^ (-((m : ℝ) / 2)) :=
      (mul_pow 2 (t ^ (-(1 / 2 : ℝ))) m ▸ pow_le_pow_left₀ hnn (by linarith) m).trans_eq
        (by rw [h2])
    exact hp.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_pos_of_pos ht _).le) (by positivity))

private theorem finset_sum_norm_diagTorus_le {m r : ℕ} {t : Fin r → ℝ} (ht : ∀ j, 0 < t j)
    {C : ℝ} (hC : 0 ≤ C) {Φ : Matrix (Fin m) (Fin r) ℝ → ℂ}
    (hΦ : ∀ y, ‖Φ y‖ ≤ gaussMajorant C y) (u : Finset (Matrix (Fin m) (Fin r) ℤ)) :
    (∑ x ∈ u, ‖diagTorusAct m t Φ (intCastMat x)‖) ≤
      C * (8 : ℝ) ^ (m * r) * siegelFactor m t := by
  classical
  let rowMax : Matrix (Fin m) (Fin r) ℤ → ℕ :=
    fun z ↦ Finset.univ.sup fun p : Fin m × Fin r ↦ (z p.1 p.2).natAbs
  let M : ℕ := u.sup rowMax
  let icc : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let rowBox : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦ icc
  let box : Finset (Fin m → Fin r → ℤ) := Fintype.piFinset fun _ : Fin m ↦ rowBox
  let embM : Matrix (Fin m) (Fin r) ℤ ↪ (Fin m → Fin r → ℤ) :=
    ⟨fun x i j ↦ x i j, fun a b h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j⟩
  have hu_sub : u.map embM ⊆ box := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [box, rowBox, icc, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i j
    have habs : (x i j).natAbs ≤ M :=
      (Finset.le_sup (f := fun p : Fin m × Fin r ↦ (x p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))).trans (Finset.le_sup (f := rowMax) hx)
    change -(M : ℤ) ≤ x i j ∧ x i j ≤ M
    omega
  have hprod_pos : 0 < ∏ j : Fin r, (t j) ^ ((m : ℝ) / 2) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (ht j) _
  have hterm_le : ∀ y : Fin m → Fin r → ℤ,
      ‖diagTorusAct m t Φ (intCastMat (Matrix.of y))‖ ≤
        (C * ∏ j : Fin r, (t j) ^ ((m : ℝ) / 2)) *
          ∏ i : Fin m, ∏ j : Fin r, Real.exp (-Real.pi * (t j) ^ 2 * (y i j : ℝ) ^ 2) := fun y ↦ by
    rw [diagTorusAct, norm_mul, Complex.norm_real, Real.norm_of_nonneg hprod_pos.le]
    let scaled := Matrix.of fun i j ↦ t j * intCastMat (Matrix.of y) i j
    have hmaj := hΦ scaled
    have hexp_eq : Real.exp (-Real.pi * ∑ j : Fin r, colSqNorm scaled j) =
        ∏ i : Fin m, ∏ j : Fin r, Real.exp (-Real.pi * (t j) ^ 2 * (y i j : ℝ) ^ 2) := by
      rw [(Finset.prod_congr rfl fun _ _ ↦ (Real.exp_sum Finset.univ _).symm).trans
        (Real.exp_sum Finset.univ _).symm]
      congr 1
      simp_rw [scaled, colSqNorm_scale]
      unfold colSqNorm
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [Matrix.of_apply, intCastMat]
    unfold gaussMajorant at hmaj
    rw [hexp_eq] at hmaj
    linarith [mul_le_mul_of_nonneg_left hmaj hprod_pos.le]
  have hbox_prod : (∑ y ∈ box, ∏ i : Fin m, ∏ j : Fin r,
      Real.exp (-Real.pi * (t j) ^ 2 * (y i j : ℝ) ^ 2)) =
      ∏ _i : Fin m, ∏ j : Fin r, ∑ k ∈ icc, Real.exp (-Real.pi * (t j) ^ 2 * (k : ℝ) ^ 2) :=
    (Finset.prod_univ_sum (fun _ : Fin m ↦ rowBox) (fun _ row ↦
      ∏ j : Fin r, Real.exp (-Real.pi * (t j) ^ 2 * (row j : ℝ) ^ 2))).symm.trans
      (Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_univ_sum (fun _ : Fin r ↦ icc)
        (fun j k ↦ Real.exp (-Real.pi * (t j) ^ 2 * (k : ℝ) ^ 2))).symm)
  have hu_eq : (∑ x ∈ u, ‖diagTorusAct m t Φ (intCastMat x)‖) =
      ∑ y ∈ u.map embM, ‖diagTorusAct m t Φ (intCastMat (Matrix.of y))‖ := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hu_eq]
  calc
    (∑ y ∈ u.map embM, ‖diagTorusAct m t Φ (intCastMat (Matrix.of y))‖) ≤
        ∑ y ∈ box, (C * ∏ j : Fin r, (t j) ^ ((m : ℝ) / 2)) *
          ∏ i : Fin m, ∏ j : Fin r, Real.exp (-Real.pi * (t j) ^ 2 * (y i j : ℝ) ^ 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hu_sub (fun _ _ _ ↦ norm_nonneg _)).trans
        (Finset.sum_le_sum fun y _ ↦ hterm_le y)
    _ = C * ∏ j : Fin r, ((t j) ^ ((m : ℝ) / 2) *
          (∑ k ∈ icc, Real.exp (-Real.pi * (t j) ^ 2 * (k : ℝ) ^ 2)) ^ m) := by
      rw [← Finset.mul_sum, hbox_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
    _ ≤ C * ∏ j : Fin r, ((8 : ℝ) ^ m * ((t j) ^ ((m : ℝ) / 2) + (t j) ^ (-((m : ℝ) / 2)))) := by
      refine mul_le_mul_of_nonneg_left (prod_le_prod_real Finset.univ
        (fun j _ ↦ mul_nonneg (Real.rpow_pos_of_pos (ht j) _).le
          (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) m)) fun j _ ↦ ?_) hC
      have hhalf_pow : (t j) ^ ((m : ℝ) / 2) = ((t j) ^ (1 / 2 : ℝ)) ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (ht j).le]
        ring_nf
      conv_lhs => rw [hhalf_pow, ← mul_pow]
      have hinv_eq : (t j) ^ (1 / 2 : ℝ) * (t j)⁻¹ = (t j) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (ht j)]
        ring_nf
      have hprod1d : (t j) ^ (1 / 2 : ℝ) *
          (∑ k ∈ icc, Real.exp (-Real.pi * (t j) ^ 2 * (k : ℝ) ^ 2)) ≤
            4 * ((t j) ^ (1 / 2 : ℝ) + (t j) ^ (-(1 / 2 : ℝ))) := by
        linarith [mul_le_mul_of_nonneg_left (sum_gauss_icc_le (ht j) M)
          (Real.rpow_pos_of_pos (ht j) (1 / 2 : ℝ)).le]
      have hnn_lhs : 0 ≤ (t j) ^ (1 / 2 : ℝ) *
          ∑ k ∈ icc, Real.exp (-Real.pi * (t j) ^ 2 * (k : ℝ) ^ 2) :=
        mul_nonneg (Real.rpow_pos_of_pos (ht j) _).le
          (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
      have hp1 := (pow_le_pow_left₀ hnn_lhs hprod1d m).trans_eq
        (mul_pow 4 ((t j) ^ (1 / 2 : ℝ) + (t j) ^ (-(1 / 2 : ℝ))) m)
      have h8 : (4 : ℝ) ^ m * (2 ^ m * ((t j) ^ ((m : ℝ) / 2) + (t j) ^ (-((m : ℝ) / 2)))) =
          (8 : ℝ) ^ m * ((t j) ^ ((m : ℝ) / 2) + (t j) ^ (-((m : ℝ) / 2))) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      exact (hp1.trans (mul_le_mul_of_nonneg_left (rpow_half_add_pow_le m (ht j))
        (by positivity))).trans_eq h8
    _ = C * (8 : ℝ) ^ (m * r) * siegelFactor m t := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      unfold siegelFactor
      ring

/-- Absolute summability over `Matrix (Fin m) (Fin r) ℤ` of `diagTorusAct m t Φ` for any
Gaussian-dominated function `Φ` and positive torus parameters `0 < t j`. -/
theorem summable_diagTorusAct {m r : ℕ} {t : Fin r → ℝ} (ht : ∀ j, 0 < t j) {C : ℝ} (hC : 0 ≤ C)
    {Φ : Matrix (Fin m) (Fin r) ℝ → ℂ} (hΦ : ∀ y, ‖Φ y‖ ≤ gaussMajorant C y) :
    Summable (fun x : Matrix (Fin m) (Fin r) ℤ ↦ diagTorusAct m t Φ (intCastMat x)) :=
  Summable.of_norm <| summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (finset_sum_norm_diagTorus_le ht hC hΦ)

/-- Explicit archimedean moderate-growth theorem: for any `Φ` bounded by `gaussMajorant C`
(`0 ≤ C`) and any `t : Fin r → ℝ` with `0 < t j`,
`‖∑'_{x ∈ ℤ^{m×r}} (ω_∞(m(t)) Φ)(x)‖ ≤ C * 8^{m r} * ∏_j (t_j^{m/2} + t_j^{-m/2})`. -/
theorem norm_tsum_diagTorus_le {m r : ℕ} {t : Fin r → ℝ} (ht : ∀ j, 0 < t j) {C : ℝ} (hC : 0 ≤ C)
    {Φ : Matrix (Fin m) (Fin r) ℝ → ℂ} (hΦ : ∀ y, ‖Φ y‖ ≤ gaussMajorant C y) :
    ‖∑' x : Matrix (Fin m) (Fin r) ℤ, diagTorusAct m t Φ (intCastMat x)‖ ≤
      C * (8 : ℝ) ^ (m * r) * siegelFactor m t := by
  have hsum_norm :
      Summable (fun x : Matrix (Fin m) (Fin r) ℤ ↦ ‖diagTorusAct m t Φ (intCastMat x)‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (finset_sum_norm_diagTorus_le ht hC hΦ)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) (finset_sum_norm_diagTorus_le ht hC hΦ))

/-! ### Section 5: Ground self-dual lattice producers (`ZMod 4`, `ZMod 9`) and sharpness -/

/-- Trivial star-ring instance on `ZMod n` scoped to `PoissonThetaAutomorph`. -/
scoped instance instStarZmod {n : ℕ} : StarRing (ZMod n) := starRingOfComm

private theorem card_mat_fin2 {R : Type*} [Fintype R] :
    Fintype.card (Matrix (Fin 2) (Fin 2) R) = (Fintype.card R) ^ 4 := by
  rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  ring

private theorem mem_zmult_sq {d : ℕ} (hd : 0 < d) [NeZero (d * d)] (y : ZMod (d * d)) :
    y ∈ AddSubgroup.zmultiples (d : ZMod (d * d)) ↔ (d : ZMod (d * d)) * y = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, rfl⟩
    have hd0 : (d : ZMod (d * d)) * d = 0 := by
      simpa only [Nat.cast_mul] using ZMod.natCast_self (d * d)
    rw [zsmul_eq_mul, mul_left_comm, hd0, mul_zero]
  · have hcast : ((d * y.val : ℕ) : ZMod (d * d)) = 0 := by
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hy
    obtain ⟨q, hq⟩ := Nat.dvd_of_mul_dvd_mul_left hd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    refine ⟨q, ?_⟩
    simpa only [natCast_zsmul, nsmul_eq_mul, Nat.cast_mul, mul_comm] using
      (congrArg (Nat.cast (R := ZMod (d * d))) hq).symm.trans (ZMod.natCast_zmod_val y)

private theorem isSelfDual_zmod_sq {d : ℕ} (hd : 0 < d) [NeZero (d * d)]
    {ψ : AddChar (ZMod (d * d)) ℂ} (hprim : ∀ z : ZMod (d * d), ψ z = 1 ↔ z = 0) :
    IsSelfDual ψ ringPairHom (AddSubgroup.zmultiples (d : ZMod (d * d))) := by
  ext y
  rw [mem_dualSubgroup, mem_zmult_sq hd]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hval := hy d (AddSubgroup.mem_zmultiples (d : ZMod (d * d)))
    have hstar : star (d : ZMod (d * d)) = d := rfl
    rwa [ringPairHom_apply, hstar, hprim] at hval
  · rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩
    have hstar : star (k • (d : ZMod (d * d))) = k • (d : ZMod (d * d)) := rfl
    rw [ringPairHom_apply, hstar, zsmul_eq_mul, mul_assoc, hy, mul_zero, ψ.map_zero_eq_one]

private theorem isNondegen_of_eq_one_iff {n : ℕ} {ψ : AddChar (ZMod n) ℂ}
    (hprim : ∀ z : ZMod n, ψ z = 1 ↔ z = 0) : IsNondegenPair ψ ringPairHom := by
  ext y
  rw [mem_dualSubgroup, AddSubgroup.mem_bot]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ fun _ _ ↦ by simp⟩
  have h1 := hy 1 trivial
  have hstar : star (1 : ZMod n) = 1 := rfl
  rwa [ringPairHom_apply, hstar, one_mul, hprim] at h1

/-- Standard primitive additive character `a ↦ i^{a.val}` on `ZMod 4`. -/
def zmod4Char : AddChar (ZMod 4) ℂ := AddChar.zmodChar 4 (by norm_num : Complex.I ^ 4 = 1)

private theorem zmod4Char_eq_one_iff (y : ZMod 4) : zmod4Char y = 1 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ zmod4Char.map_zero_eq_one⟩
  by_contra hne
  have hpos : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero y).mpr hne)
  have hlt : y.val < 4 := y.val_lt
  rw [zmod4Char, AddChar.zmodChar_apply] at hy
  by_cases h2 : y.val = 2
  · rw [h2, Complex.I_sq] at hy
    norm_num at hy
  · have hmod : (y.val * 2) % 4 = 2 := by omega
    have hp := congrArg (· ^ 2) hy
    rw [← pow_mul, one_pow, pow_eq_pow_mod _ (by norm_num : Complex.I ^ 4 = 1), hmod,
      Complex.I_sq] at hp
    norm_num at hp

/-- Rank-`2`, dimension-`2` self-dual matrix subgroup `2 · M_{2×2}(ZMod 4)` of cardinality `16`. -/
def zmod4Lattice : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 4)) :=
  matrixSubgroup 2 2 (AddSubgroup.zmultiples (2 : ZMod 4))

/-- Symmetry of `(zmod4Char, gramPairHom 1)` on `2 × 2` matrices over `ZMod 4`. -/
theorem isSymm_zmod4Lattice :
    IsSymmPair zmod4Char (gramPairHom (r := 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) :=
  isSymmPair_gramPair 2 Matrix.conjTranspose_one (fun _ ↦ rfl)

/-- Nondegeneracy of `(zmod4Char, gramPairHom 1)` on `2 × 2` matrices over `ZMod 4`. -/
theorem isNondegen_zmod4Lattice :
    IsNondegenPair zmod4Char (gramPairHom (r := 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) :=
  isNondegen_matrix 2 2 (isNondegen_of_eq_one_iff zmod4Char_eq_one_iff)

/-- Self-duality of `zmod4Lattice` in `Matrix (Fin 2) (Fin 2) (ZMod 4)`. -/
theorem isSelfDual_zmod4Lattice :
    IsSelfDual zmod4Char (gramPairHom (r := 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)))
      zmod4Lattice :=
  isSelfDual_matrix 2 2 (isSelfDual_zmod_sq (d := 2) (by decide) zmod4Char_eq_one_iff)

/-- Exact cardinality `|zmod4Lattice| = 16` (`16^2 = 256`). -/
theorem card_zmod4Lattice : (subFinset zmod4Lattice).card = 16 := by
  have hsq := card_eq_sq_of_selfDual isSymm_zmod4Lattice isNondegen_zmod4Lattice
    isSelfDual_zmod4Lattice
  rw [card_mat_fin2, ZMod.card] at hsq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq.symm

/-- `zmod4Lattice` has normalized Haar covolume `1`. -/
theorem covol_zmod4Lattice : haarCovol zmod4Lattice = 1 :=
  haarCovol_eq_one isSymm_zmod4Lattice isNondegen_zmod4Lattice isSelfDual_zmod4Lattice

/-- Exact covolume-one Poisson summation on `zmod4Lattice ≤ M_{2×2}(ZMod 4)`. -/
theorem poisson_zmod4Lattice (Φ : Matrix (Fin 2) (Fin 2) (ZMod 4) → ℂ) :
    thetaSum zmod4Lattice Φ = thetaSum zmod4Lattice
      (fourierTrans zmod4Char (gramPairHom (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) zmod4Lattice Φ) :=
  poisson_thetaSum isSymm_zmod4Lattice isSelfDual_zmod4Lattice Φ

/-- Standard primitive additive character `a ↦ exp(2πi · a.val / 9)` on `ZMod 9`. -/
noncomputable def zmod9Char : AddChar (ZMod 9) ℂ :=
  AddChar.zmodChar 9 (ζ := Complex.exp (2 * ↑Real.pi * Complex.I / 9)) <| by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num),
      Complex.exp_two_pi_mul_I]

private theorem zmod9Root_pow_nine : Complex.exp (2 * ↑Real.pi * Complex.I / 9) ^ 9 = 1 := by
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num),
    Complex.exp_two_pi_mul_I]

private theorem zmod9Root_cube_ne_one : Complex.exp (2 * ↑Real.pi * Complex.I / 9) ^ 3 ≠ 1 := by
  intro h
  have h1 : Complex.exp (2 * ↑Real.pi * Complex.I / 9) ^ 3 =
      Complex.exp (↑(2 * Real.pi / 3) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hre := congrArg Complex.re (h1 ▸ h)
  rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
    sub_zero, Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [(by ring : 2 * Real.pi / 3 = Real.pi - Real.pi / 3), Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  linarith

private theorem zmod9Char_eq_one_iff (y : ZMod 9) : zmod9Char y = 1 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ zmod9Char.map_zero_eq_one⟩
  by_contra hne
  have hpos : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero y).mpr hne)
  have hlt : y.val < 9 := y.val_lt
  rw [zmod9Char, AddChar.zmodChar_apply] at hy
  have hpow : ∀ e : ℕ, (y.val * e) % 9 = 3 → False := fun e hm ↦ by
    have hp := congrArg (· ^ e) hy
    rw [← pow_mul, one_pow, pow_eq_pow_mod _ zmod9Root_pow_nine, hm] at hp
    exact zmod9Root_cube_ne_one hp
  by_cases h6 : y.val = 6
  · exact hpow 2 (by omega)
  · by_cases h0 : y.val % 3 = 0
    · exact hpow 1 (by omega)
    · by_cases h1 : y.val % 3 = 1
      · exact hpow 3 (by omega)
      · exact hpow 6 (by omega)

/-- Rank-`2`, dimension-`2` odd-characteristic self-dual matrix subgroup `3 · M_{2×2}(ZMod 9)`. -/
def zmod9Lattice : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 9)) :=
  matrixSubgroup 2 2 (AddSubgroup.zmultiples (3 : ZMod 9))

/-- Self-duality of `zmod9Lattice` in `Matrix (Fin 2) (Fin 2) (ZMod 9)`. -/
theorem isSelfDual_zmod9Lattice :
    IsSelfDual zmod9Char (gramPairHom (r := 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)))
      zmod9Lattice :=
  isSelfDual_matrix 2 2 (isSelfDual_zmod_sq (d := 3) (by decide) zmod9Char_eq_one_iff)

/-- Nondegeneracy of `(zmod9Char, gramPairHom 1)` on `2 × 2` matrices over `ZMod 9`. -/
theorem isNondegen_zmod9Lattice :
    IsNondegenPair zmod9Char (gramPairHom (r := 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 9))) :=
  isNondegen_matrix 2 2 (isNondegen_of_eq_one_iff zmod9Char_eq_one_iff)

/-- Exact cardinality `|zmod9Lattice| = 81` (`81^2 = 6561`) via `card_eq_sq_of_selfDual`. -/
theorem card_zmod9Lattice : (subFinset zmod9Lattice).card = 81 := by
  have hsym := isSymmPair_gramPair (ψ := zmod9Char) 2
    (Matrix.conjTranspose_one : (1 : Matrix (Fin 2) (Fin 2) (ZMod 9))ᴴ = 1) (fun _ ↦ rfl)
  have hsq := card_eq_sq_of_selfDual hsym isNondegen_zmod9Lattice isSelfDual_zmod9Lattice
  rw [card_mat_fin2, ZMod.card] at hsq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq.symm

/-- `zmod9Lattice` has normalized Haar covolume `1`. -/
theorem covol_zmod9Lattice : haarCovol zmod9Lattice = 1 :=
  haarCovol_eq_one (isSymmPair_gramPair 2 Matrix.conjTranspose_one (fun _ ↦ rfl))
    isNondegen_zmod9Lattice isSelfDual_zmod9Lattice

/-- Exact covolume-one Poisson summation on `zmod9Lattice ≤ M_{2×2}(ZMod 9)`. -/
theorem poisson_zmod9Lattice (Φ : Matrix (Fin 2) (Fin 2) (ZMod 9) → ℂ) :
    thetaSum zmod9Lattice Φ = thetaSum zmod9Lattice
      (fourierTrans zmod9Char (gramPairHom (1 : Matrix (Fin 2) (Fin 2) (ZMod 9))) zmod9Lattice Φ) :=
  poisson_thetaSum (isSymmPair_gramPair 2 Matrix.conjTranspose_one (fun _ ↦ rfl))
    isSelfDual_zmod9Lattice Φ

/-- Non-identity `2 × 2` coordinate-swap unitary matrix over `ZMod 4`. -/
def swapMat2 : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- `swapMat2` is distinct from the identity matrix `1`. -/
theorem swapMat2_ne_one : swapMat2 ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) :=
  fun h ↦ absurd (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ M 0 0) h) (by decide)

/-- `swapMat2` is `1`-unitary (`swapMat2ᴴ * 1 * swapMat2 = 1`). -/
theorem isUnitaryMat_swapMat2 : IsUnitaryMat (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) swapMat2 := by
  unfold IsUnitaryMat
  decide

/-- Concrete Weyl `w_2` theta invariance evaluated at the non-identity unitary matrix `swapMat2`. -/
theorem weyl_zmod4_swapMat2 (Φ : Matrix (Fin 2) (Fin 2) (ZMod 4) → ℂ) :
    unitTheta zmod4Lattice
      (weylAct (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) zmod4Char zmod4Lattice 1 Φ) swapMat2 =
      unitTheta zmod4Lattice Φ swapMat2 := by
  have hdet : IsUnit swapMat2.det := by
    have hd : swapMat2.det = -1 := by simp [Matrix.det_fin_two, swapMat2]
    exact hd ▸ isUnit_one.neg
  exact unitTheta_weylAct isSymm_zmod4Lattice isSelfDual_zmod4Lattice rfl hdet
    isUnitaryMat_swapMat2 Φ

/-- Diagonal rational base subring `{(s, s) | s ∈ ZMod 4}` in `ZMod 4 × ZMod 4`. -/
def diagSubring4 : Subring (ZMod 4 × ZMod 4) :=
  RingHom.range (RingHom.prod (RingHom.id (ZMod 4)) (RingHom.id (ZMod 4)))

/-- Difference character `(u, v) ↦ zmod4Char (u - v)` vanishing on `diagSubring4`. -/
def diffChar4 : AddChar (ZMod 4 × ZMod 4) ℂ where
  toFun p := zmod4Char (p.1 - p.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    have hsub : (p + q).1 - (p + q).2 = (p.1 - p.2) + (q.1 - q.2) := by
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    rw [hsub, zmod4Char.map_add_eq_mul]

/-- `diffChar4` is nontrivial (`diffChar4 (1, 0) = i ≠ 1`). -/
theorem diffChar4_nontriv : diffChar4 (1, 0) ≠ 1 := by
  change zmod4Char (1 - 0) ≠ 1
  rw [sub_zero, ne_eq, zmod4Char_eq_one_iff]
  decide

/-- `diffChar4` vanishes identically on `diagSubring4`. -/
theorem isRationalTriv_diffChar4 : IsRationalTriv diagSubring4 diffChar4 := by
  rintro _ ⟨s, rfl⟩
  change zmod4Char (s - s) = 1
  rw [sub_self, zmod4Char.map_zero_eq_one]

/-- Sharpness counterexample 1: the non-self-dual zero sublattice `⊥ ≤ M_{2×2}(ZMod 4)` fails
unscaled covolume-one Poisson summation (`1 ≠ 256` on `Φ ≡ 1`). -/
theorem not_poisson_bot_zmod4 :
    ¬ IsSelfDual zmod4Char (gramPairHom (r := 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ⊥ ∧
      thetaSum (⊥ : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 4))) (fun _ ↦ 1) ≠
        thetaSum (⊥ : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 4)))
          (fourierTrans zmod4Char (gramPairHom (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)))
            ⊥ (fun _ ↦ 1)) := by
  refine ⟨fun hsd ↦ ?_, ?_⟩
  · rw [IsSelfDual, dualSubgroup_bot] at hsd
    have hmem : (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ (⊤ : AddSubgroup _) := trivial
    rw [hsd, AddSubgroup.mem_bot] at hmem
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ M 0 0) hmem
    exact absurd h00 (by decide)
  · rw [thetaSum, thetaSum, subFinset_bot, Finset.sum_singleton, Finset.sum_singleton,
      fourierTrans, subFinset_bot, Finset.card_singleton]
    have hsum : (∑ z : Matrix (Fin 2) (Fin 2) (ZMod 4),
        (1 : ℂ) * zmod4Char (gramPairHom 1 z 0)) = 256 := by
      rw [Finset.sum_congr rfl fun z _ ↦ (by simp : (1 : ℂ) * zmod4Char (gramPairHom 1 z 0) = 1),
        Finset.sum_const, Finset.card_univ, card_mat_fin2, ZMod.card]
      norm_num
    rw [hsum]
    norm_num

/-- Sharpness counterexample 2: a non-trivial character `zmod4Char` on the base subring `⊤`
(`¬ IsRationalTriv ⊤ zmod4Char`) breaks Siegel unipotent theta invariance. -/
theorem not_unip_invar_zmod4 :
    ¬ IsRationalTriv (⊤ : Subring (ZMod 4)) zmod4Char ∧
      ∃ Φ : Matrix (Fin 2) (Fin 2) (ZMod 4) → ℂ,
        unitTheta ⊤ (unipAct 1 zmod4Char 1 Φ) 1 ≠ unitTheta ⊤ Φ 1 := by
  refine ⟨fun htriv ↦ absurd ((zmod4Char_eq_one_iff 1).mp (htriv 1 trivial)) (by decide), ?_⟩
  classical
  let x₀ : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.single 0 0 1
  let Φ : Matrix (Fin 2) (Fin 2) (ZMod 4) → ℂ := fun x ↦ if x = x₀ then 1 else 0
  refine ⟨Φ, ?_⟩
  have hrhs : unitTheta ⊤ Φ 1 = 1 := by
    simp only [unitTheta, thetaSum, mat_inv_one, Matrix.one_mul, subFinset_top, Φ,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlhs : unitTheta ⊤ (unipAct 1 zmod4Char 1 Φ) 1 = Complex.I := by
    simp only [unitTheta, thetaSum, mat_inv_one, Matrix.one_mul, subFinset_top, unipAct, Φ,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, gramQuad]
    have htr : (x₀ᴴ * x₀).trace = 1 := by decide
    rw [htr, zmod4Char, AddChar.zmodChar_apply]
    exact pow_one Complex.I
  rw [hlhs, hrhs]
  exact fun hI ↦ by simpa using congrArg Complex.im hI

/-- Sharpness counterexample 3: violating `absPow = 1` (`absPow = 2 ≠ 1`) breaks Siegel Levi theta
invariance even at `a = 1`. -/
theorem not_levi_invar_scale :
    ∃ Φ : Matrix (Fin 2) (Fin 2) (ZMod 4) → ℂ,
      unitTheta zmod4Lattice (leviAct 1 2 1 Φ) 1 ≠ unitTheta zmod4Lattice Φ 1 := by
  classical
  let Φ : Matrix (Fin 2) (Fin 2) (ZMod 4) → ℂ := fun x ↦ if x = 0 then 1 else 0
  have h0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ subFinset zmod4Lattice :=
    (mem_subFinset zmod4Lattice 0).mpr zmod4Lattice.zero_mem
  refine ⟨Φ, ?_⟩
  have hrhs : unitTheta zmod4Lattice Φ 1 = 1 := by
    simp only [unitTheta, thetaSum, mat_inv_one, Matrix.one_mul, Φ, Finset.sum_ite_eq', h0,
      ↓reduceIte]
  have hlhs : unitTheta zmod4Lattice (leviAct 1 2 1 Φ) 1 = 2 := by
    simp only [unitTheta, thetaSum, mat_inv_one, leviAct, one_mul, Φ, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', h0, ↓reduceIte]
  rw [hlhs, hrhs]
  norm_num

end NumberTheory.Automorphic.PoissonThetaAutomorph
