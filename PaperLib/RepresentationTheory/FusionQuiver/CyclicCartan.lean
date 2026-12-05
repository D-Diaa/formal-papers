module

public import PaperLib.RingTheory.CyclicCohomology.HochschildHomology
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic

/-!
# Negative, Periodic, and Bicomplex Cyclic Homology and Exact Sequences

For a commutative ring `R` and associative unital `R`-algebra `A`, this module extends the
Hochschild mixed chain complex `(C_*(A), b, B)` of
`PaperLib.RingTheory.CyclicCohomology.HochschildHomology` to integer degrees (zero in negative
degrees) and constructs:
* negative, periodic (`2`-periodic `HP_{n+2}(A) ≃ₗ[R] HP_n(A)`), and positive `(b, B)` cyclic
  complexes `(CC^-_*, d^-)`, `(CC^{per}_*, d^{per})`, `(CC^+_*, d^+)` and their homologies
  `HC^-_*`, `HP_*`, `HC^{bic}_*`;
* Connes' negative exact sequence (`HC^-_{n+2} → HC^-_n → HH_n → HC^-_{n+1}`) and the
  Hood–Jones short and long exact sequences (`HC^-_{n+2} → HP_n → HC^{bic}_n → HC^-_{n+1}`).

Cap contraction, chain/homology Lie derivatives, and the Tamarkin–Tsygan Cartan calculus live in
`PaperLib.RepresentationTheory.FusionQuiver.CartanLieAction` and
`PaperLib.RepresentationTheory.FusionQuiver.CartanCalculus`.
-/

public section
noncomputable section

open PiTensorProduct TauCeti
open scoped BigOperators DirectSum

namespace Hochschild
universe u v w

/-! ### 1. Generic `ℤ`-graded homology and integer-indexed Hochschild mixed complex -/

section GradedHomology
variable (R : Type u) [CommRing R]
section WithComplex
variable {C : ℤ → Type w} [∀ m, AddCommGroup (C m)] [∀ m, Module R (C m)]
/-- Reindexing equivalence `C i ≃ₗ[R] C j` along `h : i = j`. -/
def gradedCast (C : ℤ → Type w) [∀ m, AddCommGroup (C m)] [∀ m, Module R (C m)]
    {i j : ℤ} (h : i = j) : C i ≃ₗ[R] C j := by subst h; exact LinearEquiv.refl R _

@[simp] theorem gradedCast_refl {i : ℤ} (x : C i) : gradedCast R C (rfl : i = i) x = x := (rfl)

@[simp] theorem gradedCast_trans {i j k : ℤ} (h₁ : i = j) (h₂ : j = k) (x : C i) :
    gradedCast R C h₂ (gradedCast R C h₁ x) = gradedCast R C (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private theorem gradedCast_of_idx {m i a : ℤ} (x : ∀ k : ℤ, C (m + a * k)) (k₁ k₂ : ℤ)
    (hk : k₁ = k₂) (h1 : m + a * k₁ = i) (h2 : i = m + a * k₂) :
    gradedCast R C h2 (gradedCast R C h1 (x k₁)) = x k₂ := by subst hk; simp

private theorem gradedCast_diff (d : ∀ m, C m →ₗ[R] C (m - 1)) {i j k : ℤ} (hi : i = j)
    (hk : j - 1 = k) (x : C i) : gradedCast R C hk (d j (gradedCast R C hi x)) =
      gradedCast R C (by omega : i - 1 = k) (d i x) := by subst hi; rfl

/-- Submodule of degree-`n` cycles `ker(d_n) ⊆ C_n`. -/
def gradedCycles (d : ∀ m, C m →ₗ[R] C (m - 1)) (n : ℤ) : Submodule R (C n) :=
  LinearMap.ker (d n)

@[simp] theorem mem_gradedCycles_iff (d : ∀ m, C m →ₗ[R] C (m - 1)) {n : ℤ} {x : C n} :
    x ∈ gradedCycles R d n ↔ d n x = 0 := Iff.rfl

/-- Submodule of degree-`n` boundaries inside `gradedCycles R d n`. -/
def gradedBoundaries (d : ∀ m, C m →ₗ[R] C (m - 1)) (n : ℤ) :
    Submodule R (gradedCycles R d n) :=
  (LinearMap.range ((gradedCast R C (by omega : n + 1 - 1 = n)).toLinearMap ∘ₗ d (n + 1))).comap
    (gradedCycles R d n).subtype

theorem mem_gradedBoundaries_iff (d : ∀ m, C m →ₗ[R] C (m - 1)) {n : ℤ}
    (z : gradedCycles R d n) : z ∈ gradedBoundaries R d n ↔
      ∃ y : C (n + 1), gradedCast R C (by omega : n + 1 - 1 = n) (d (n + 1) y) = z.1 := Iff.rfl

/-- Degree-`n` homology `H_n(C, d) = ker(d_n) / im(d_{n+1})`. -/
abbrev gradedHomology (d : ∀ m, C m →ₗ[R] C (m - 1)) (n : ℤ) : Type w :=
  gradedCycles R d n ⧸ gradedBoundaries R d n
end WithComplex

namespace gradedHomology
variable {R} {C : ℤ → Type w} [∀ m, AddCommGroup (C m)] [∀ m, Module R (C m)]
/-- Homology class of a `ℤ`-graded cycle `z`. -/
def mk {d : ∀ m, C m →ₗ[R] C (m - 1)} {n : ℤ} (z : gradedCycles R d n) :
    gradedHomology R d n := Submodule.Quotient.mk z

theorem mk_surjective (d : ∀ m, C m →ₗ[R] C (m - 1)) (n : ℤ) :
    Function.Surjective (mk (R := R) (d := d) (n := n)) := Submodule.Quotient.mk_surjective _

theorem mk_eq_zero_iff (d : ∀ m, C m →ₗ[R] C (m - 1)) {n : ℤ} (z : gradedCycles R d n) :
    mk z = 0 ↔ ∃ y : C (n + 1), gradedCast R C (by omega : n + 1 - 1 = n) (d (n + 1) y) = z.1 :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_gradedBoundaries_iff R d z)

@[simp] theorem mk_add {d : ∀ m, C m →ₗ[R] C (m - 1)} {n : ℤ} (x y : gradedCycles R d n) :
    mk (x + y) = mk x + mk y := (rfl)

@[simp] theorem mk_sub {d : ∀ m, C m →ₗ[R] C (m - 1)} {n : ℤ} (x y : gradedCycles R d n) :
    mk (x - y) = mk x - mk y := (rfl)

@[simp] theorem mk_smul {d : ∀ m, C m →ₗ[R] C (m - 1)} {n : ℤ} (r : R)
    (z : gradedCycles R d n) : mk (r • z) = r • mk z := (rfl)

/-- Universal descent map from `gradedHomology R d n`. -/
def desc (d : ∀ m, C m →ₗ[R] C (m - 1)) {n : ℤ} {M : Type*} [AddCommGroup M] [Module R M]
    (φ : gradedCycles R d n →ₗ[R] M) (hφ : ∀ z ∈ gradedBoundaries R d n, φ z = 0) :
    gradedHomology R d n →ₗ[R] M :=
  (gradedBoundaries R d n).liftQ φ fun z hz ↦ LinearMap.mem_ker.2 (hφ z hz)

@[simp] theorem desc_mk (d : ∀ m, C m →ₗ[R] C (m - 1)) {n : ℤ} {M : Type*} [AddCommGroup M]
    [Module R M] (φ : gradedCycles R d n →ₗ[R] M) (hφ : ∀ z ∈ gradedBoundaries R d n, φ z = 0)
    (z : gradedCycles R d n) : desc d φ hφ (mk z) = φ z := (rfl)

/-- Degree-reindexing equivalence on `gradedHomology`. -/
def cast (d : ∀ m, C m →ₗ[R] C (m - 1)) {m n : ℤ} (h : m = n) :
    gradedHomology R d m ≃ₗ[R] gradedHomology R d n := by subst h; exact LinearEquiv.refl R _

@[simp] theorem cast_refl (d : ∀ m, C m →ₗ[R] C (m - 1)) {m : ℤ} (x : gradedHomology R d m) :
    cast d (rfl : m = m) x = x := (rfl)

@[simp] theorem cast_mk (d : ∀ m, C m →ₗ[R] C (m - 1)) {m n : ℤ} (h : m = n)
    (z : gradedCycles R d m) :
    cast d h (mk z) = mk ⟨gradedCast R C h z.1, by subst h; exact z.2⟩ := by subst h; rfl

private theorem cast_trans {m n k : ℤ} (d : ∀ m, C m →ₗ[R] C (m - 1)) (h₁ : m = n) (h₂ : n = k)
    (x : gradedHomology R d m) : cast d h₂ (cast d h₁ x) = cast d (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- Induced map on `gradedHomology` from a linear map preserving cycles and boundaries. -/
def liftMap {C' : ℤ → Type w} [∀ m, AddCommGroup (C' m)] [∀ m, Module R (C' m)]
    (d : ∀ m, C m →ₗ[R] C (m - 1)) (d' : ∀ m, C' m →ₗ[R] C' (m - 1)) {m n : ℤ}
    (f : C m →ₗ[R] C' n) (hc : ∀ x, d m x = 0 → d' n (f x) = 0)
    (hb : ∀ z : gradedCycles R d m, z ∈ gradedBoundaries R d m →
      ∃ y : C' (n + 1), gradedCast R C' (by omega : n + 1 - 1 = n) (d' (n + 1) y) = f z.1) :
    gradedHomology R d m →ₗ[R] gradedHomology R d' n :=
  desc d (((gradedBoundaries R d' n).mkQ).comp ((f.comp (gradedCycles R d m).subtype).codRestrict
    (gradedCycles R d' n) fun z ↦ (mem_gradedCycles_iff R d').2
      (hc z.1 ((mem_gradedCycles_iff R d).1 z.2)))) fun z hz ↦ (mk_eq_zero_iff d' _).2 (hb z hz)

@[simp] theorem liftMap_mk {C' : ℤ → Type w} [∀ m, AddCommGroup (C' m)] [∀ m, Module R (C' m)]
    (d : ∀ m, C m →ₗ[R] C (m - 1)) (d' : ∀ m, C' m →ₗ[R] C' (m - 1)) {m n : ℤ}
    (f : C m →ₗ[R] C' n) (hc : ∀ x, d m x = 0 → d' n (f x) = 0)
    (hb : ∀ z : gradedCycles R d m, z ∈ gradedBoundaries R d m →
      ∃ y : C' (n + 1), gradedCast R C' (by omega : n + 1 - 1 = n) (d' (n + 1) y) = f z.1)
    (z : gradedCycles R d m) : liftMap d d' f hc hb (mk z) = mk ⟨f z.1,
      (mem_gradedCycles_iff R d').2 (hc z.1 ((mem_gradedCycles_iff R d).1 z.2))⟩ := (rfl)
end gradedHomology
end GradedHomology

section MixedComplexInt
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
/-- Reindexing equivalence `C_m(A) ≃ₗ[R] C_n(A)` along `h : m = n`. -/
def hochschildChainsCast {m n : ℕ} (h : m = n) :
    hochschildChains R A m ≃ₗ[R] hochschildChains R A n := by subst h; exact LinearEquiv.refl R _

@[simp] theorem hochschildChainsCast_refl {m : ℕ} (x : hochschildChains R A m) :
    hochschildChainsCast R A rfl x = x := (rfl)

@[simp] theorem hochschildChainsCast_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k)
    (x : hochschildChains R A m) : hochschildChainsCast R A h₂ (hochschildChainsCast R A h₁ x) =
      hochschildChainsCast R A (h₁.trans h₂) x := by subst h₁; subst h₂; rfl

theorem hochschildChainsCast_tprod {m n : ℕ} (h : m = n) (a : Fin (m + 1) → A) :
    hochschildChainsCast R A h (tprod R a) =
      tprod R (fun i : Fin (n + 1) ↦ a (finCongr (by omega : n + 1 = m + 1) i)) := by subst h; rfl

/-- `ℤ`-indexed Hochschild chain module `C_m(A)` (zero in negative degrees `m < 0`). -/
abbrev hochschildChainsInt (m : ℤ) : Type (max u v) :=
  Int.casesOn m (fun n ↦ hochschildChains R A n) (fun _ ↦ PUnit.{max u v + 1})

instance instAddCommGroupHochschildChainsInt (m : ℤ) : AddCommGroup (hochschildChainsInt R A m) :=
  Int.casesOn m (fun n ↦ inferInstanceAs (AddCommGroup (hochschildChains R A n)))
    (fun _ ↦ inferInstanceAs (AddCommGroup PUnit.{max u v + 1}))

instance instModuleHochschildChainsInt (m : ℤ) : Module R (hochschildChainsInt R A m) :=
  Int.casesOn m (fun n ↦ inferInstanceAs (Module R (hochschildChains R A n)))
    (fun _ ↦ inferInstanceAs (Module R PUnit.{max u v + 1}))

/-- Reindexing equivalence `hochschildChainsInt R A m ≃ₗ[R] hochschildChainsInt R A n`. -/
abbrev hochschildIntCast {m n : ℤ} (h : m = n) :
    hochschildChainsInt R A m ≃ₗ[R] hochschildChainsInt R A n :=
  gradedCast R (hochschildChainsInt R A) h

theorem hochschildChainsInt_eq_zero_of_neg {m : ℤ} (hm : m < 0) (x : hochschildChainsInt R A m) :
    x = 0 := by cases m with | ofNat => rw [Int.ofNat_eq_natCast] at hm; omega | negSucc => rfl

/-- `ℤ`-indexed Hochschild boundary `b_m : C_m(A) →ₗ[R] C_{m-1}(A)` (zero for `m ≤ 0`). -/
def hochschildBoundaryInt (m : ℤ) :
    hochschildChainsInt R A m →ₗ[R] hochschildChainsInt R A (m - 1) :=
  match m with
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => (hochschildIntCast R A (by simp only [Int.ofNat_eq_natCast]; omega :
      Int.ofNat n = Int.ofNat (n + 1) - 1)).toLinearMap ∘ₗ (hochschildBoundary R A n :
      hochschildChainsInt R A (Int.ofNat (n + 1)) →ₗ[R] hochschildChainsInt R A (Int.ofNat n))
  | Int.negSucc _ => 0

@[simp] theorem hochschildBoundaryInt_zero : hochschildBoundaryInt R A 0 = 0 := (rfl)

@[simp] theorem hochschildBoundaryInt_negSucc (k : ℕ) :
    hochschildBoundaryInt R A (Int.negSucc k) = 0 := (rfl)

theorem hochschildBoundaryInt_ofNat_succ (n : ℕ) (x : hochschildChains R A (n + 1)) :
    hochschildBoundaryInt R A ((n + 1 : ℕ) : ℤ) x = hochschildIntCast R A
      (by omega : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1) (hochschildBoundary R A n x) := (rfl)

/-- `ℤ`-indexed Connes operator `B_m : C_m(A) →ₗ[R] C_{m+1}(A)` (zero for `m < 0`). -/
def connesChainBInt (m : ℤ) : hochschildChainsInt R A m →ₗ[R] hochschildChainsInt R A (m + 1) :=
  match m with
  | Int.ofNat n => (hochschildIntCast R A (by simp only [Int.ofNat_eq_natCast]; omega :
      Int.ofNat (n + 1) = Int.ofNat n + 1)).toLinearMap ∘ₗ (connesChainB R A n :
      hochschildChainsInt R A (Int.ofNat n) →ₗ[R] hochschildChainsInt R A (Int.ofNat (n + 1)))
  | Int.negSucc _ => 0

@[simp] theorem connesChainBInt_negSucc (k : ℕ) : connesChainBInt R A (Int.negSucc k) = 0 := (rfl)

theorem connesChainBInt_ofNat (n : ℕ) (x : hochschildChains R A n) : connesChainBInt R A (n : ℤ) x =
    hochschildIntCast R A (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1) (connesChainB R A n x) :=
  (rfl)

section
variable {R A}
private theorem b_cast {i₁ i₂ j : ℤ} (hi : i₁ = i₂) (hj : i₂ - 1 = j)
    (x : hochschildChainsInt R A i₁) : hochschildIntCast R A hj (hochschildBoundaryInt R A i₂
      (hochschildIntCast R A hi x)) = hochschildIntCast R A (by omega : i₁ - 1 = j)
        (hochschildBoundaryInt R A i₁ x) := by subst hi; rfl

private theorem cast_b_eq {i₁ i₂ : ℤ} (hi : i₁ = i₂) (x : hochschildChainsInt R A i₁) :
    hochschildIntCast R A (by omega : i₁ - 1 = i₂ - 1) (hochschildBoundaryInt R A i₁ x) =
      hochschildBoundaryInt R A i₂ (hochschildIntCast R A hi x) := by subst hi; rfl

private theorem B_cast {i₁ i₂ j : ℤ} (hi : i₁ = i₂) (hj : i₂ + 1 = j)
    (x : hochschildChainsInt R A i₁) : hochschildIntCast R A hj (connesChainBInt R A i₂
      (hochschildIntCast R A hi x)) = hochschildIntCast R A (by omega : i₁ + 1 = j)
        (connesChainBInt R A i₁ x) := by subst hi; rfl

private theorem cast_B_eq {i₁ i₂ : ℤ} (hi : i₁ = i₂) (x : hochschildChainsInt R A i₁) :
    hochschildIntCast R A (by omega : i₁ + 1 = i₂ + 1) (connesChainBInt R A i₁ x) =
      connesChainBInt R A i₂ (hochschildIntCast R A hi x) := by subst hi; rfl
end

@[simp] theorem hochschildBoundaryInt_apply_self (m : ℤ) (x : hochschildChainsInt R A m) :
    hochschildBoundaryInt R A (m - 1) (hochschildBoundaryInt R A m x) = 0 := by
  cases m with
  | negSucc => exact hochschildChainsInt_eq_zero_of_neg R A (by omega) _
  | ofNat n =>
    rcases n with _ | _ | k
    · exact rfl
    · let x' : hochschildChains R A 1 := x
      change hochschildBoundaryInt R A (((0 + 1 : ℕ) : ℤ) - 1)
        (hochschildBoundaryInt R A ((0 + 1 : ℕ) : ℤ) x') = 0
      rw [hochschildBoundaryInt_ofNat_succ R A 0,
        ← cast_b_eq (by omega : (0 : ℤ) = ((0 + 1 : ℕ) : ℤ) - 1)]; simp
    · let x' : hochschildChains R A (k + 2) := x
      change hochschildBoundaryInt R A (((k + 1 + 1 : ℕ) : ℤ) - 1)
        (hochschildBoundaryInt R A ((k + 1 + 1 : ℕ) : ℤ) x') = 0
      rw [hochschildBoundaryInt_ofNat_succ R A (k + 1),
        ← cast_b_eq (by omega : ((k + 1 : ℕ) : ℤ) = ((k + 1 + 1 : ℕ) : ℤ) - 1),
        hochschildBoundaryInt_ofNat_succ R A k, gradedCast_trans]
      have hb := LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary R A k) x'
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hb; rw [hb, map_zero]

@[simp] theorem hochschildBoundaryInt_comp_self (m : ℤ) :
    hochschildBoundaryInt R A (m - 1) ∘ₗ hochschildBoundaryInt R A m = 0 :=
  LinearMap.ext (hochschildBoundaryInt_apply_self R A m)

@[simp] theorem connesChainBInt_apply_self (m : ℤ) (x : hochschildChainsInt R A m) :
    connesChainBInt R A (m + 1) (connesChainBInt R A m x) = 0 := by
  cases m with
  | negSucc => rw [connesChainBInt_negSucc, LinearMap.zero_apply, map_zero]
  | ofNat n =>
    let x' : hochschildChains R A n := x
    change connesChainBInt R A ((n : ℤ) + 1) (connesChainBInt R A (n : ℤ) x') = 0
    rw [connesChainBInt_ofNat R A n, ← cast_B_eq (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1),
      connesChainBInt_ofNat R A (n + 1), gradedCast_trans]
    have hB := LinearMap.congr_fun (connesChainB_comp_connesChainB R A n) x'
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hB; rw [hB, map_zero]

@[simp] theorem connesChainBInt_comp_self (m : ℤ) :
    connesChainBInt R A (m + 1) ∘ₗ connesChainBInt R A m = 0 :=
  LinearMap.ext (connesChainBInt_apply_self R A m)

theorem connesChainBInt_hochschildBoundaryInt_add (m : ℤ) (x : hochschildChainsInt R A m) :
    hochschildIntCast R A (by omega : m - 1 + 1 = m)
        (connesChainBInt R A (m - 1) (hochschildBoundaryInt R A m x)) +
      hochschildIntCast R A (by omega : m + 1 - 1 = m)
        (hochschildBoundaryInt R A (m + 1) (connesChainBInt R A m x)) = 0 := by
  cases m with
  | negSucc => exact hochschildChainsInt_eq_zero_of_neg R A (by omega) _
  | ofNat n =>
    cases n with
    | zero =>
      let x' : hochschildChains R A 0 := x
      change hochschildIntCast R A (by omega : ((0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ))
          (connesChainBInt R A (((0 : ℕ) : ℤ) - 1) (hochschildBoundaryInt R A ((0 : ℕ) : ℤ) x')) +
        hochschildIntCast R A (by omega : ((0 : ℕ) : ℤ) + 1 - 1 = ((0 : ℕ) : ℤ))
          (hochschildBoundaryInt R A (((0 : ℕ) : ℤ) + 1)
            (connesChainBInt R A ((0 : ℕ) : ℤ) x')) = 0
      rw [show hochschildBoundaryInt R A ((0 : ℕ) : ℤ) x' = 0 from rfl, map_zero, map_zero,
        zero_add, connesChainBInt_ofNat R A 0,
        ← cast_b_eq (by omega : ((0 + 1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 1),
        hochschildBoundaryInt_ofNat_succ R A 0]
      simp only [gradedCast_refl]
      have h0 := LinearMap.congr_fun (hochschildBoundary_comp_connesChainB_zero R A) x'
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
    | succ n =>
      let x' : hochschildChains R A (n + 1) := x
      change hochschildIntCast R A (by omega : ((n + 1 : ℕ) : ℤ) - 1 + 1 = ((n + 1 : ℕ) : ℤ))
          (connesChainBInt R A (((n + 1 : ℕ) : ℤ) - 1)
            (hochschildBoundaryInt R A ((n + 1 : ℕ) : ℤ) x')) +
        hochschildIntCast R A (by omega : ((n + 1 : ℕ) : ℤ) + 1 - 1 = ((n + 1 : ℕ) : ℤ))
          (hochschildBoundaryInt R A (((n + 1 : ℕ) : ℤ) + 1)
            (connesChainBInt R A ((n + 1 : ℕ) : ℤ) x')) = 0
      rw [hochschildBoundaryInt_ofNat_succ R A n,
        ← cast_B_eq (by omega : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1), connesChainBInt_ofNat R A n,
        connesChainBInt_ofNat R A (n + 1),
        ← cast_b_eq (by omega : ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1),
        hochschildBoundaryInt_ofNat_succ R A (n + 1)]
      simp only [gradedCast_trans, gradedCast_refl]
      have hBb := LinearMap.congr_fun (connesChainB_comp_hochschildBoundary_add R A n) x'
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using hBb
section
variable {R A}
private theorem b_b_cast {i₁ i₂ j : ℤ} (h1 : i₁ - 1 = i₂) (h2 : i₂ - 1 = j)
    (x : hochschildChainsInt R A i₁) :
    hochschildIntCast R A h2 (hochschildBoundaryInt R A i₂
      (hochschildIntCast R A h1 (hochschildBoundaryInt R A i₁ x))) = 0 := by
  rw [b_cast, hochschildBoundaryInt_apply_self, map_zero]

private theorem B_B_cast {i₁ i₂ j : ℤ} (h1 : i₁ + 1 = i₂) (h2 : i₂ + 1 = j)
    (x : hochschildChainsInt R A i₁) :
    hochschildIntCast R A h2 (connesChainBInt R A i₂
      (hochschildIntCast R A h1 (connesChainBInt R A i₁ x))) = 0 := by
  rw [B_cast, connesChainBInt_apply_self, map_zero]

private theorem B_b_add_cast {i j₁ j₂ k : ℤ} (h1 : i + 1 = j₁) (h2 : j₁ - 1 = k)
    (h3 : i - 1 = j₂) (h4 : j₂ + 1 = k) (x : hochschildChainsInt R A i) :
    hochschildIntCast R A h2 (hochschildBoundaryInt R A j₁
        (hochschildIntCast R A h1 (connesChainBInt R A i x))) +
      hochschildIntCast R A h4 (connesChainBInt R A j₂
        (hochschildIntCast R A h3 (hochschildBoundaryInt R A i x))) = 0 := by
  subst h1; subst h3; obtain rfl : i = k := by omega
  rw [gradedCast_refl, gradedCast_refl, add_comm]
  exact connesChainBInt_hochschildBoundaryInt_add R A i x

private theorem add_three_cancel {M : Type*} [AddCommMonoid M] {a b c : M} (ha : a = 0)
    (hbc : b + c = 0) : a + b + c = 0 := by rw [add_assoc, hbc, ha, add_zero]

private theorem add_four_cancel {M : Type*} [AddCommMonoid M] {a b c d : M} (ha : a = 0)
    (hd : d = 0) (hbc : b + c = 0) : (a + b) + (c + d) = 0 := by
  rw [ha, hd, zero_add, add_zero, hbc]
end
/-- `ℤ`-indexed Hochschild `m`-cycles inside `hochschildChainsInt R A m`. -/
abbrev hochschildCyclesInt (m : ℤ) := gradedCycles R (hochschildBoundaryInt R A) m

/-- `ℤ`-indexed Hochschild `m`-boundaries inside `hochschildCyclesInt R A m`. -/
abbrev hochschildBoundariesInt (m : ℤ) := gradedBoundaries R (hochschildBoundaryInt R A) m

/-- `ℤ`-indexed Hochschild homology `HH^{\mathbb{Z}}_m(A)` (zero for `m < 0`). -/
abbrev hochschildHomologyInt (m : ℤ) := gradedHomology R (hochschildBoundaryInt R A) m

theorem mem_hochschildCycles_of_int {n : ℕ} {x : hochschildChains R A n}
    (hx : x ∈ hochschildCyclesInt R A (n : ℤ)) : x ∈ hochschildCycles R A n := by
  cases n with
  | zero => rw [hochschildCycles_zero]; trivial
  | succ m =>
    rw [hochschildCycles_succ, LinearMap.mem_ker]
    rw [mem_gradedCycles_iff, hochschildBoundaryInt_ofNat_succ] at hx
    exact (hochschildIntCast R A _).injective (hx.trans (map_zero _).symm)

theorem mem_hochschildCyclesInt_of_nat {n : ℕ} {x : hochschildChains R A n}
    (hx : x ∈ hochschildCycles R A n) : x ∈ hochschildCyclesInt R A (n : ℤ) := by
  rw [mem_gradedCycles_iff]
  cases n with
  | zero => exact rfl
  | succ m =>
    rw [hochschildCycles_succ, LinearMap.mem_ker] at hx
    rw [hochschildBoundaryInt_ofNat_succ, hx, map_zero]

private def intToHH (n : ℕ) :
    hochschildHomologyInt R A (n : ℤ) →ₗ[R] TauCeti.hochschildHomology R A n :=
  gradedHomology.desc _
    { toFun := fun z ↦ TauCeti.hochschildHomology.mk ⟨z.1, mem_hochschildCycles_of_int R A z.2⟩
      map_add' := fun _ _ ↦ by rw [← TauCeti.hochschildHomology.mk_add]; rfl
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← TauCeti.hochschildHomology.mk_smul]; rfl }
    fun z hz ↦ (TauCeti.hochschildHomology.mk_eq_zero_iff _).2 <| by
      rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
      let y' : hochschildChains R A (n + 1) :=
        hochschildIntCast R A (by omega : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ)) y
      refine ⟨y', ?_⟩; change hochschildBoundary R A n y' = z.1
      rw [← hy, show y = hochschildIntCast R A (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1) y' from
          by simp [y'],
        b_cast, hochschildBoundaryInt_ofNat_succ]
      simp only [gradedCast_trans, gradedCast_refl]

private def hhToInt (n : ℕ) :
    TauCeti.hochschildHomology R A n →ₗ[R] hochschildHomologyInt R A (n : ℤ) :=
  TauCeti.hochschildHomology.desc
    { toFun := fun z ↦ gradedHomology.mk ⟨z.1, mem_hochschildCyclesInt_of_nat R A z.2⟩
      map_add' := fun _ _ ↦ by rw [← gradedHomology.mk_add]; rfl
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← gradedHomology.mk_smul]; rfl }
    fun y ↦ (gradedHomology.mk_eq_zero_iff _ _).2 <| by
      refine ⟨hochschildIntCast R A (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1) y, ?_⟩
      change hochschildIntCast R A (by omega : (n : ℤ) + 1 - 1 = (n : ℤ))
        (hochschildBoundaryInt R A ((n : ℤ) + 1)
          (hochschildIntCast R A (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1) y)) = _
      rw [b_cast, hochschildBoundaryInt_ofNat_succ, gradedCast_trans, gradedCast_refl]

/-- Canonical equivalence `HH^{\mathbb{Z}}_n(A) ≃ₗ[R] HH_n(A)` for `n : ℕ`. -/
def hochschildHomologyIntEquiv (n : ℕ) :
    hochschildHomologyInt R A (n : ℤ) ≃ₗ[R] TauCeti.hochschildHomology R A n :=
  LinearEquiv.ofLinearMap (intToHH R A n) (hhToInt R A n)
    (LinearMap.ext fun x ↦ by
      rcases TauCeti.hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
      change intToHH R A n (hhToInt R A n (TauCeti.hochschildHomology.mk z)) = _
      rw [hhToInt, TauCeti.hochschildHomology.desc_mk]
      change intToHH R A n (gradedHomology.mk ⟨z.1, mem_hochschildCyclesInt_of_nat R A z.2⟩) = _
      rw [intToHH, gradedHomology.desc_mk]; rfl)
    (LinearMap.ext fun x ↦ by
      rcases gradedHomology.mk_surjective _ (n : ℤ) x with ⟨z, rfl⟩
      change hhToInt R A n (intToHH R A n (gradedHomology.mk z)) = _
      rw [intToHH, gradedHomology.desc_mk]
      change hhToInt R A n
        (TauCeti.hochschildHomology.mk ⟨z.1, mem_hochschildCycles_of_int R A z.2⟩) = _
      rw [hhToInt, TauCeti.hochschildHomology.desc_mk]; rfl)

@[simp] theorem hochschildHomologyIntEquiv_mk (n : ℕ) (z : hochschildCyclesInt R A (n : ℤ)) :
    hochschildHomologyIntEquiv R A n (gradedHomology.mk z) =
      TauCeti.hochschildHomology.mk ⟨z.1, mem_hochschildCycles_of_int R A z.2⟩ := by
  rw [hochschildHomologyIntEquiv]; change intToHH R A n (gradedHomology.mk z) = _
  rw [intToHH, gradedHomology.desc_mk]; rfl

@[simp] theorem hochschildHomologyIntEquiv_symm_mk (n : ℕ) (z : hochschildCycles R A n) :
    (hochschildHomologyIntEquiv R A n).symm (TauCeti.hochschildHomology.mk z) =
      gradedHomology.mk ⟨z.1, mem_hochschildCyclesInt_of_nat R A z.2⟩ := by
  rw [hochschildHomologyIntEquiv]; change hhToInt R A n (TauCeti.hochschildHomology.mk z) = _
  rw [hhToInt, TauCeti.hochschildHomology.desc_mk]; rfl
end MixedComplexInt


/-! ### 2. Negative, periodic, and positive `(b, B)` cyclic complexes -/

section CyclicComplexes
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
/-- Degree-`n` negative cyclic chains `CC^-_n(A) = ∏_{k : ℕ} C_{n + 2k}(A)`. -/
abbrev negativeCyclicChains (n : ℤ) : Type (max u v) :=
  ∀ k : ℕ, hochschildChainsInt R A (n + 2 * (k : ℤ))

private theorem negCast_apply {m n : ℤ} (h : m = n) (x : negativeCyclicChains R A m) (k : ℕ) :
    gradedCast R (negativeCyclicChains R A) h x k =
      hochschildIntCast R A (by rw [h] : m + 2 * (k : ℤ) = n + 2 * (k : ℤ)) (x k) := by subst h; rfl

/-- Differential `d^-_n : CC^-_n(A) →ₗ[R] CC^-_{n-1}(A)`. -/
def negativeCyclicDifferential (n : ℤ) :
    negativeCyclicChains R A n →ₗ[R] negativeCyclicChains R A (n - 1) where
  toFun x k := match k with
    | 0 => hochschildIntCast R A (by omega : n + 2 * (0 : ℤ) - 1 = n - 1 + 2 * (0 : ℤ))
        (hochschildBoundaryInt R A (n + 2 * (0 : ℤ)) (x 0))
    | k + 1 => hochschildIntCast R A
          (by omega : n + 2 * ((k + 1 : ℕ) : ℤ) - 1 = n - 1 + 2 * ((k + 1 : ℕ) : ℤ))
          (hochschildBoundaryInt R A (n + 2 * ((k + 1 : ℕ) : ℤ)) (x (k + 1))) +
        hochschildIntCast R A (by omega : n + 2 * (k : ℤ) + 1 = n - 1 + 2 * ((k + 1 : ℕ) : ℤ))
          (connesChainBInt R A (n + 2 * (k : ℤ)) (x k))
  map_add' _ _ := funext fun k ↦ by cases k <;> simp only [Pi.add_apply, map_add]; abel
  map_smul' _ _ := funext fun k ↦ by cases k <;> simp [smul_add]

@[simp] theorem negativeCyclicDifferential_apply_zero (n : ℤ) (x : negativeCyclicChains R A n) :
    negativeCyclicDifferential R A n x 0 = hochschildIntCast R A
      (by omega : n + 2 * (0 : ℤ) - 1 = n - 1 + 2 * (0 : ℤ))
      (hochschildBoundaryInt R A (n + 2 * (0 : ℤ)) (x 0)) := (rfl)

@[simp] theorem negativeCyclicDifferential_apply_succ (n : ℤ) (x : negativeCyclicChains R A n)
    (k : ℕ) : negativeCyclicDifferential R A n x (k + 1) = hochschildIntCast R A
      (by omega : n + 2 * ((k + 1 : ℕ) : ℤ) - 1 = n - 1 + 2 * ((k + 1 : ℕ) : ℤ))
        (hochschildBoundaryInt R A (n + 2 * ((k + 1 : ℕ) : ℤ)) (x (k + 1))) +
      hochschildIntCast R A (by omega : n + 2 * (k : ℤ) + 1 = n - 1 + 2 * ((k + 1 : ℕ) : ℤ))
        (connesChainBInt R A (n + 2 * (k : ℤ)) (x k)) := (rfl)

@[simp] theorem negativeCyclicDifferential_apply_self (n : ℤ) (x : negativeCyclicChains R A n) :
    negativeCyclicDifferential R A (n - 1) (negativeCyclicDifferential R A n x) = 0 := by
  ext k; rcases k with _ | _ | k
  · exact b_b_cast _ _ (x 0)
  · simp only [negativeCyclicDifferential_apply_succ, negativeCyclicDifferential_apply_zero,
      map_add]
    exact add_three_cancel (b_b_cast _ _ (x 1)) (B_b_add_cast _ _ _ _ (x 0))
  · simp only [negativeCyclicDifferential_apply_succ, map_add]
    exact add_four_cancel (b_b_cast _ _ (x (k + 2))) (B_B_cast _ _ (x k))
      (B_b_add_cast _ _ _ _ (x (k + 1)))

@[simp] theorem negativeCyclicDifferential_comp_self (n : ℤ) :
    negativeCyclicDifferential R A (n - 1) ∘ₗ negativeCyclicDifferential R A n = 0 :=
  LinearMap.ext (negativeCyclicDifferential_apply_self R A n)

/-- Negative cyclic `n`-cycles inside `CC^-_n(A)`. -/
abbrev negativeCyclicCycles (n : ℤ) := gradedCycles R (negativeCyclicDifferential R A) n

/-- Negative cyclic `n`-boundaries inside `negativeCyclicCycles R A n`. -/
abbrev negativeCyclicBoundaries (n : ℤ) := gradedBoundaries R (negativeCyclicDifferential R A) n

/-- Negative cyclic homology `HC^-_n(A)`. -/
abbrev negativeCyclicHomology (n : ℤ) := gradedHomology R (negativeCyclicDifferential R A) n

/-- Degree-`n` periodic cyclic chains `CC^{per}_n(A) = ∏_{k : ℤ} C_{n + 2k}(A)`. -/
abbrev periodicCyclicChains (n : ℤ) : Type (max u v) :=
  ∀ k : ℤ, hochschildChainsInt R A (n + 2 * k)

private theorem perCast_apply {m n : ℤ} (h : m = n) (x : periodicCyclicChains R A m) (k : ℤ) :
    gradedCast R (periodicCyclicChains R A) h x k =
      hochschildIntCast R A (by rw [h] : m + 2 * k = n + 2 * k) (x k) := by subst h; rfl

/-- Differential `d^{per}_n : CC^{per}_n(A) →ₗ[R] CC^{per}_{n-1}(A)`. -/
def periodicCyclicDifferential (n : ℤ) :
    periodicCyclicChains R A n →ₗ[R] periodicCyclicChains R A (n - 1) where
  toFun x k := hochschildIntCast R A (by omega : n + 2 * k - 1 = n - 1 + 2 * k)
      (hochschildBoundaryInt R A (n + 2 * k) (x k)) + hochschildIntCast R A
      (by omega : n + 2 * (k - 1) + 1 = n - 1 + 2 * k)
      (connesChainBInt R A (n + 2 * (k - 1)) (x (k - 1)))
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, map_add]; abel
  map_smul' _ _ := funext fun _ ↦ by simp [smul_add]

@[simp] theorem periodicCyclicDifferential_apply (n : ℤ) (x : periodicCyclicChains R A n) (k : ℤ) :
    periodicCyclicDifferential R A n x k =
      hochschildIntCast R A (by omega : n + 2 * k - 1 = n - 1 + 2 * k)
        (hochschildBoundaryInt R A (n + 2 * k) (x k)) +
      hochschildIntCast R A (by omega : n + 2 * (k - 1) + 1 = n - 1 + 2 * k)
        (connesChainBInt R A (n + 2 * (k - 1)) (x (k - 1))) := (rfl)

@[simp] theorem periodicCyclicDifferential_apply_self (n : ℤ) (x : periodicCyclicChains R A n) :
    periodicCyclicDifferential R A (n - 1) (periodicCyclicDifferential R A n x) = 0 := by
  ext k; simp only [periodicCyclicDifferential_apply, map_add]
  exact add_four_cancel (b_b_cast _ _ (x k)) (B_B_cast _ _ (x (k - 1 - 1)))
    (B_b_add_cast _ _ _ _ (x (k - 1)))

@[simp] theorem periodicCyclicDifferential_comp_self (n : ℤ) :
    periodicCyclicDifferential R A (n - 1) ∘ₗ periodicCyclicDifferential R A n = 0 :=
  LinearMap.ext (periodicCyclicDifferential_apply_self R A n)

/-- Periodic cyclic `n`-cycles inside `CC^{per}_n(A)`. -/
abbrev periodicCyclicCycles (n : ℤ) := gradedCycles R (periodicCyclicDifferential R A) n

/-- Periodic cyclic `n`-boundaries inside `periodicCyclicCycles R A n`. -/
abbrev periodicCyclicBoundaries (n : ℤ) := gradedBoundaries R (periodicCyclicDifferential R A) n

/-- Periodic cyclic homology `HP_n(A)`. -/
abbrev periodicCyclicHomology (n : ℤ) := gradedHomology R (periodicCyclicDifferential R A) n

/-- Chain-level `2`-periodicity isomorphism `CC^{per}_{n+2}(A) ≃ₗ[R] CC^{per}_n(A)`. -/
def periodicCyclicChainsPeriodicity (n : ℤ) :
    periodicCyclicChains R A (n + 2) ≃ₗ[R] periodicCyclicChains R A n where
  toFun x k := hochschildIntCast R A (by omega : n + 2 + 2 * (k - 1) = n + 2 * k) (x (k - 1))
  invFun y k := hochschildIntCast R A (by omega : n + 2 * (k + 1) = n + 2 + 2 * k) (y (k + 1))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _; map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
  left_inv x := funext fun k ↦ gradedCast_of_idx R x (k + 1 - 1) k (by omega) _ _
  right_inv y := funext fun k ↦ gradedCast_of_idx R y (k - 1 + 1) k (by omega) _ _

@[simp] theorem periodicCyclicChainsPeriodicity_apply (n : ℤ)
    (x : periodicCyclicChains R A (n + 2)) (k : ℤ) : periodicCyclicChainsPeriodicity R A n x k =
      hochschildIntCast R A (by omega : n + 2 + 2 * (k - 1) = n + 2 * k) (x (k - 1)) := (rfl)

@[simp] theorem periodicCyclicChainsPeriodicity_symm_apply (n : ℤ)
    (y : periodicCyclicChains R A n) (k : ℤ) : (periodicCyclicChainsPeriodicity R A n).symm y k =
      hochschildIntCast R A (by omega : n + 2 * (k + 1) = n + 2 + 2 * k) (y (k + 1)) := (rfl)

theorem periodicCyclicChainsPeriodicity_differential (n : ℤ)
    (x : periodicCyclicChains R A (n + 2)) :
    periodicCyclicDifferential R A n (periodicCyclicChainsPeriodicity R A n x) =
      periodicCyclicChainsPeriodicity R A (n - 1) (gradedCast R (periodicCyclicChains R A)
        (by omega : n + 2 - 1 = n - 1 + 2) (periodicCyclicDifferential R A (n + 2) x)) := by
  ext k; simp only [perCast_apply, periodicCyclicDifferential_apply,
    periodicCyclicChainsPeriodicity_apply, map_add, gradedCast_trans, b_cast, B_cast]

private theorem perShift_diff_succ (n : ℤ) (y : periodicCyclicChains R A (n + 2 + 1)) :
    gradedCast R (periodicCyclicChains R A) (by omega : n + 1 - 1 = n)
        (periodicCyclicDifferential R A (n + 1) (periodicCyclicChainsPeriodicity R A (n + 1)
          (gradedCast R (periodicCyclicChains R A) (by omega : n + 2 + 1 = n + 1 + 2) y))) =
      periodicCyclicChainsPeriodicity R A n (gradedCast R (periodicCyclicChains R A)
        (by omega : n + 2 + 1 - 1 = n + 2) (periodicCyclicDifferential R A (n + 2 + 1) y)) := by
  ext k; simp only [perCast_apply, periodicCyclicDifferential_apply,
    periodicCyclicChainsPeriodicity_apply, map_add, gradedCast_trans, b_cast, B_cast]

/-- `2`-periodicity isomorphism on periodic cyclic homology `HP_{n+2}(A) ≃ₗ[R] HP_n(A)`. -/
def periodicCyclicHomologyPeriodicity (n : ℤ) :
    periodicCyclicHomology R A (n + 2) ≃ₗ[R] periodicCyclicHomology R A n :=
  LinearEquiv.ofLinearMap
    (gradedHomology.liftMap _ _ (periodicCyclicChainsPeriodicity R A n).toLinearMap
      (fun _ hx ↦ by rw [LinearEquiv.coe_toLinearMap,
        periodicCyclicChainsPeriodicity_differential, hx, map_zero, map_zero])
      fun z hz ↦ by rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩; exact
        ⟨periodicCyclicChainsPeriodicity R A (n + 1) (gradedCast R _ (by omega) y),
          by rw [perShift_diff_succ, hy]; rfl⟩)
    (gradedHomology.liftMap _ _ (periodicCyclicChainsPeriodicity R A n).symm.toLinearMap
      (fun w hw ↦ by
        have hd := periodicCyclicChainsPeriodicity_differential R A n
          ((periodicCyclicChainsPeriodicity R A n).symm w)
        rw [LinearEquiv.apply_symm_apply, hw] at hd
        exact (gradedCast R _ _).injective (((periodicCyclicChainsPeriodicity R A (n - 1)).injective
          (hd.symm.trans (map_zero _).symm)).trans (map_zero _).symm))
      fun z hz ↦ by
        rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
        refine ⟨gradedCast R _ (by omega : n + 1 + 2 = n + 2 + 1)
          ((periodicCyclicChainsPeriodicity R A (n + 1)).symm y),
          (periodicCyclicChainsPeriodicity R A n).injective ?_⟩
        have hd := perShift_diff_succ R A n (gradedCast R (periodicCyclicChains R A)
          (by omega : n + 1 + 2 = n + 2 + 1) ((periodicCyclicChainsPeriodicity R A (n + 1)).symm y))
        rw [gradedCast_trans, gradedCast_refl, LinearEquiv.apply_symm_apply] at hd
        rw [← hd, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, ← hy])
    (LinearMap.ext fun x ↦ by rcases gradedHomology.mk_surjective _ n x with ⟨_, rfl⟩; simp)
    (LinearMap.ext fun x ↦ by rcases gradedHomology.mk_surjective _ (n + 2) x with ⟨_, rfl⟩; simp)

@[simp] theorem periodicCyclicHomologyPeriodicity_mk (n : ℤ)
    (z : periodicCyclicCycles R A (n + 2)) :
    periodicCyclicHomologyPeriodicity R A n (gradedHomology.mk z) =
      gradedHomology.mk ⟨periodicCyclicChainsPeriodicity R A n z.1,
        (mem_gradedCycles_iff R _).2 (by rw [periodicCyclicChainsPeriodicity_differential,
          (mem_gradedCycles_iff R _).1 z.2, map_zero, map_zero])⟩ := (rfl)

/-- Degree-`n` positive `(b, B)`-bicomplex chains `CC^+_n(A) = ⨁_{k : ℕ} C_{n - 2k}(A)`. -/
abbrev positiveCyclicChains (n : ℤ) : Type (max u v) :=
  ⨁ k : ℕ, hochschildChainsInt R A (n - 2 * (k : ℤ))

private def posDiffTerm (n : ℤ) :
    ∀ k : ℕ, hochschildChainsInt R A (n - 2 * (k : ℤ)) →ₗ[R] positiveCyclicChains R A (n - 1)
  | 0 => DirectSum.lof R ℕ _ 0 ∘ₗ (hochschildIntCast R A (by omega)).toLinearMap ∘ₗ
      hochschildBoundaryInt R A (n - 2 * (0 : ℤ))
  | k + 1 => DirectSum.lof R ℕ _ (k + 1) ∘ₗ (hochschildIntCast R A (by omega)).toLinearMap ∘ₗ
        hochschildBoundaryInt R A (n - 2 * ((k + 1 : ℕ) : ℤ)) +
      DirectSum.lof R ℕ _ k ∘ₗ (hochschildIntCast R A (by omega)).toLinearMap ∘ₗ
        connesChainBInt R A (n - 2 * ((k + 1 : ℕ) : ℤ))

/-- Differential `d^+_n : CC^+_n(A) →ₗ[R] CC^+_{n-1}(A)` with `b(y_k) + B(y_{k+1})`. -/
def positiveCyclicDifferential (n : ℤ) :
    positiveCyclicChains R A n →ₗ[R] positiveCyclicChains R A (n - 1) :=
  DirectSum.toModule R ℕ (positiveCyclicChains R A (n - 1)) (posDiffTerm R A n)

@[simp] theorem positiveCyclicDifferential_apply (n : ℤ) (y : positiveCyclicChains R A n)
    (k : ℕ) : positiveCyclicDifferential R A n y k =
      hochschildIntCast R A (by omega : n - 2 * (k : ℤ) - 1 = n - 1 - 2 * (k : ℤ))
        (hochschildBoundaryInt R A (n - 2 * (k : ℤ)) (y k)) +
      hochschildIntCast R A (by omega : n - 2 * ((k + 1 : ℕ) : ℤ) + 1 = n - 1 - 2 * (k : ℤ))
        (connesChainBInt R A (n - 2 * ((k + 1 : ℕ) : ℤ)) (y (k + 1))) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add _ _ ihu ihv => simp only [map_add, DirectSum.add_apply, ihu, ihv]; abel
  | of j v =>
    change positiveCyclicDifferential R A n (DirectSum.lof R ℕ _ j v) k = _
    rw [positiveCyclicDifferential, DirectSum.toModule_lof]; cases j with
    | zero =>
      simp only [posDiffTerm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.lof_eq_of]
      rcases eq_or_ne (0 : ℕ) k with rfl | h <;>
        simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne, Ne.symm, *]
    | succ m =>
      simp only [posDiffTerm, LinearMap.add_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, DirectSum.add_apply, DirectSum.lof_eq_of]
      rcases eq_or_ne (m + 1) k with rfl | h1
      · simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
      · rcases eq_or_ne m k with rfl | h2 <;>
          simp [DirectSum.of_eq_of_ne, DirectSum.of_eq_same, Ne.symm, *]

@[simp] theorem positiveCyclicDifferential_apply_self (n : ℤ) (y : positiveCyclicChains R A n) :
    positiveCyclicDifferential R A (n - 1) (positiveCyclicDifferential R A n y) = 0 := by
  ext k; simp only [positiveCyclicDifferential_apply, DirectSum.zero_apply, map_add]
  exact add_four_cancel (b_b_cast _ _ (y k)) (B_B_cast _ _ (y (k + 2)))
    (B_b_add_cast _ _ _ _ (y (k + 1)))

@[simp] theorem positiveCyclicDifferential_comp_self (n : ℤ) :
    positiveCyclicDifferential R A (n - 1) ∘ₗ positiveCyclicDifferential R A n = 0 :=
  LinearMap.ext (positiveCyclicDifferential_apply_self R A n)

/-- Positive `(b, B)` `n`-cycles inside `CC^+_n(A)`. -/
abbrev positiveCyclicCycles (n : ℤ) := gradedCycles R (positiveCyclicDifferential R A) n

/-- Positive `(b, B)` `n`-boundaries inside `positiveCyclicCycles R A n`. -/
abbrev positiveCyclicBoundaries (n : ℤ) := gradedBoundaries R (positiveCyclicDifferential R A) n

/-- Bicomplex cyclic homology `HC^{bic}_n(A)`. -/
abbrev bicomplexCyclicHomology (n : ℤ) := gradedHomology R (positiveCyclicDifferential R A) n
end CyclicComplexes

/-! ### 3. Connes negative exact sequence and Hood–Jones exact sequences -/

section ExactSequences
section ShiftSES
private structure ShiftSES (R : Type u) [CommRing R] where
  CA : ℤ → Type (max u v)
  CB : ℤ → Type (max u v)
  CC : ℤ → Type (max u v)
  [addA : ∀ m, AddCommGroup (CA m)]
  [modA : ∀ m, Module R (CA m)]
  [addB : ∀ m, AddCommGroup (CB m)]
  [modB : ∀ m, Module R (CB m)]
  [addC : ∀ m, AddCommGroup (CC m)]
  [modC : ∀ m, Module R (CC m)]
  dA : ∀ m, CA m →ₗ[R] CA (m - 1)
  dB : ∀ m, CB m →ₗ[R] CB (m - 1)
  dC : ∀ m, CC m →ₗ[R] CC (m - 1)
  dA_sq : ∀ m x, dA (m - 1) (dA m x) = 0
  dB_sq : ∀ m x, dB (m - 1) (dB m x) = 0
  dC_sq : ∀ m x, dC (m - 1) (dC m x) = 0
  i : ∀ n, CA (n + 2) →ₗ[R] CB n
  p : ∀ n, CB n →ₗ[R] CC n
  lift : ∀ n, CC n →ₗ[R] CB n
  conn : ∀ n, CC n →ₗ[R] CA (n + 1)
  i_inj : ∀ n, Function.Injective (i n)
  exact_ip : ∀ n, Function.Exact (i n) (p n)
  p_lift : ∀ n c, p n (lift n c) = c
  i_diff : ∀ n x, dB n (i n x) =
    i (n - 1) (gradedCast R CA (by omega : n + 2 - 1 = n - 1 + 2) (dA (n + 2) x))
  p_diff : ∀ n x, dC n (p n x) = p (n - 1) (dB n x)
  lift_diff : ∀ n c, dB n (lift n c) =
    i (n - 1) (gradedCast R CA (by omega : n + 1 = n - 1 + 2) (conn n c)) + lift (n - 1) (dC n c)

attribute [local instance] ShiftSES.addA ShiftSES.modA ShiftSES.addB ShiftSES.modB
  ShiftSES.addC ShiftSES.modC

private theorem ShiftSES.i_cast {R : Type u} [CommRing R] (S : ShiftSES R) {m n : ℤ} (h : m = n)
    (x : S.CA (m + 2)) :
    gradedCast R S.CB h (S.i m x) = S.i n (gradedCast R S.CA (by rw [h]) x) := by subst h; rfl

private theorem ShiftSES.p_cast {R : Type u} [CommRing R] (S : ShiftSES R) {m n : ℤ} (h : m = n)
    (x : S.CB m) : gradedCast R S.CC h (S.p m x) = S.p n (gradedCast R S.CB h x) := by subst h; rfl

private theorem ShiftSES.lift_cast {R : Type u} [CommRing R] (S : ShiftSES R) {m n : ℤ} (h : m = n)
    (c : S.CC m) : gradedCast R S.CB h (S.lift m c) = S.lift n (gradedCast R S.CC h c) := by
  subst h; rfl

private theorem ShiftSES.i_diff_cast {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ)
    (x : S.CA (n + 1 + 2)) :
    gradedCast R S.CB (by omega : n + 1 - 1 = n) (S.dB (n + 1) (S.i (n + 1) x)) =
      S.i n (gradedCast R S.CA (by omega : n + 1 + 2 - 1 = n + 2) (S.dA (n + 1 + 2) x)) := by
  rw [S.i_diff, S.i_cast (by omega : n + 1 - 1 = n), gradedCast_trans]

private theorem gradedCast_d_sq (R : Type u) [CommRing R] {C : ℤ → Type w}
    [∀ m, AddCommGroup (C m)] [∀ m, Module R (C m)] (d : ∀ m, C m →ₗ[R] C (m - 1))
    (d_sq : ∀ m x, d (m - 1) (d m x) = 0) (n : ℤ) (x : C (n + 1)) :
    d n (gradedCast R C (by omega : n + 1 - 1 = n) (d (n + 1) x)) = 0 := by
  conv_lhs => rw [← gradedCast_refl R (d n _), gradedCast_diff R d (by omega : n + 1 - 1 = n) rfl]
  rw [d_sq, map_zero]

private theorem ShiftSES.conn_cyc {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ) (c : S.CC n)
    (hc : S.dC n c = 0) : S.dA (n + 1) (S.conn n c) = 0 := by
  have h0 := congrArg (gradedCast R S.CB (by omega : n - 1 - 1 = n - 2)) (S.dB_sq n (S.lift n c))
  rw [S.lift_diff, hc, map_zero, add_zero, S.i_diff, map_zero,
    S.i_cast (by omega : n - 1 - 1 = n - 2), gradedCast_trans] at h0
  have h2 := congrArg (gradedCast R S.CA (by omega : n - 2 + 2 = n + 1 - 1))
    (S.i_inj (n - 2) (h0.trans (map_zero _).symm))
  rwa [map_zero, gradedCast_trans,
    gradedCast_diff R S.dA (by omega : n + 1 = n - 1 + 2) (by omega), gradedCast_refl] at h2

private theorem ShiftSES.conn_bnd {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ)
    (z : S.CC (n + 1)) : gradedCast R S.CA (by omega : n + 1 + 1 - 1 = n + 1)
      (S.dA (n + 1 + 1) (-S.conn (n + 1) z)) =
    S.conn n (gradedCast R S.CC (by omega : n + 1 - 1 = n) (S.dC (n + 1) z)) := by
  have h0 := gradedCast_d_sq R S.dB S.dB_sq n (S.lift (n + 1) z)
  rw [S.lift_diff, map_add, S.i_cast (by omega : n + 1 - 1 = n), gradedCast_trans,
    S.lift_cast (by omega : n + 1 - 1 = n), map_add, S.i_diff, S.lift_diff,
    gradedCast_d_sq R S.dC S.dC_sq n z, map_zero, add_zero, ← map_add] at h0
  have h2 := congrArg (gradedCast R S.CA (by omega : n - 1 + 2 = n + 1))
    (S.i_inj (n - 1) (h0.trans (map_zero _).symm))
  rw [map_zero, map_add, gradedCast_trans, gradedCast_trans, gradedCast_refl,
    gradedCast_diff R S.dA (by omega : n + 1 + 1 = n + 2) (by omega)] at h2
  rw [map_neg, map_neg]; exact neg_eq_iff_add_eq_zero.2 h2

private def ShiftSES.iHom {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ) :
    gradedHomology R S.dA (n + 2) →ₗ[R] gradedHomology R S.dB n :=
  gradedHomology.liftMap S.dA S.dB (S.i n)
    (fun _ hx ↦ by rw [S.i_diff, hx, map_zero, map_zero]) fun z hz ↦ by
      rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
      exact ⟨S.i (n + 1) (gradedCast R S.CA (by omega) y), by
        rw [S.i_diff_cast, gradedCast_diff R S.dA (by omega : n + 2 + 1 = n + 1 + 2) (by omega),
          hy]⟩

private def ShiftSES.pHom {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ) :
    gradedHomology R S.dB n →ₗ[R] gradedHomology R S.dC n :=
  gradedHomology.liftMap S.dB S.dC (S.p n) (fun _ hx ↦ by rw [S.p_diff, hx, map_zero])
    fun z hz ↦ by rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩; exact ⟨S.p (n + 1) y,
      by rw [S.p_diff, S.p_cast (by omega : n + 1 - 1 = n), hy]⟩

private def ShiftSES.connHom {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ) :
    gradedHomology R S.dC n →ₗ[R] gradedHomology R S.dA (n + 1) :=
  gradedHomology.liftMap S.dC S.dA (S.conn n) (S.conn_cyc n) fun z hz ↦ by
    rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
    exact ⟨-S.conn (n + 1) y, (S.conn_bnd n y).trans (congrArg (S.conn n) hy)⟩

private theorem ShiftSES.exact_conn_i {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ) :
    Function.Exact ((gradedHomology.cast S.dA
      (by omega : n + 1 + 1 = n + 2)).toLinearMap ∘ₗ S.connHom (n + 1)) (S.iHom n) := by
  intro w; rcases gradedHomology.mk_surjective S.dA (n + 2) w with ⟨w₀, rfl⟩; constructor
  · intro hw; rw [ShiftSES.iHom, gradedHomology.liftMap_mk, gradedHomology.mk_eq_zero_iff] at hw
    rcases hw with ⟨y, hy⟩
    have hc : S.dC (n + 1) (S.p (n + 1) y) = 0 := by
      have h0 := congrArg (S.p n) hy
      rw [(S.exact_ip n _).2 ⟨w₀.1, rfl⟩, ← S.p_cast (by omega : n + 1 - 1 = n), ← S.p_diff] at h0
      exact (gradedCast R S.CC _).injective (h0.trans (map_zero _).symm)
    rcases (S.exact_ip (n + 1) (y - S.lift (n + 1) (S.p (n + 1) y))).1
      (by rw [map_sub, S.p_lift, sub_self]) with ⟨x, hx⟩
    have hd := congrArg (fun u ↦ gradedCast R S.CB (by omega : n + 1 - 1 = n) (S.dB (n + 1) u))
      (eq_add_of_sub_eq hx.symm : y = S.i (n + 1) x + S.lift (n + 1) (S.p (n + 1) y))
    rw [hy, map_add, map_add, S.i_diff_cast, S.lift_diff, map_add, hc, map_zero, map_zero,
      add_zero, S.i_cast (by omega : n + 1 - 1 = n), gradedCast_trans, ← map_add] at hd
    refine ⟨gradedHomology.mk ⟨S.p (n + 1) y, (mem_gradedCycles_iff R S.dC).2 hc⟩, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ShiftSES.connHom,
      gradedHomology.liftMap_mk, gradedHomology.cast_mk, ← sub_eq_zero, ← gradedHomology.mk_sub,
      gradedHomology.mk_eq_zero_iff]
    refine ⟨-gradedCast R S.CA (by omega : n + 1 + 2 = n + 2 + 1) x, ?_⟩
    rw [map_neg, map_neg, gradedCast_diff R S.dA (by omega : n + 1 + 2 = n + 2 + 1) (by omega),
      show gradedCast R S.CA (by omega : n + 1 + 2 - 1 = n + 2) (S.dA (n + 1 + 2) x) =
        -(gradedCast R S.CA (by omega : n + 1 + 1 = n + 2) (S.conn (n + 1) (S.p (n + 1) y)) -
          w₀.1) from by rw [S.i_inj n hd]; abel]; simp
  · rintro ⟨c, hc⟩; rcases gradedHomology.mk_surjective S.dC (n + 1) c with ⟨c₀, rfl⟩
    rw [← hc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ShiftSES.connHom, ShiftSES.iHom,
      gradedHomology.liftMap_mk, gradedHomology.cast_mk, gradedHomology.liftMap_mk,
      gradedHomology.mk_eq_zero_iff]
    exact ⟨S.lift (n + 1) c₀.1, by dsimp only; rw [S.lift_diff, (mem_gradedCycles_iff R _).1 c₀.2,
      map_zero, add_zero, S.i_cast (by omega : n + 1 - 1 = n), gradedCast_trans]⟩

private theorem ShiftSES.exact_i_p {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ) :
    Function.Exact (S.iHom n) (S.pHom n) := by
  intro w; rcases gradedHomology.mk_surjective S.dB n w with ⟨w₀, rfl⟩; constructor
  · intro hw; rw [ShiftSES.pHom, gradedHomology.liftMap_mk, gradedHomology.mk_eq_zero_iff] at hw
    rcases hw with ⟨z, hz⟩
    let w' := w₀.1 - gradedCast R S.CB (by omega : n + 1 - 1 = n) (S.dB (n + 1) (S.lift (n + 1) z))
    rcases (S.exact_ip n w').1 (by
      rw [map_sub, ← S.p_cast (by omega : n + 1 - 1 = n), ← S.p_diff, S.p_lift, hz, sub_self])
      with ⟨x, hx⟩
    have hx_cyc : S.dA (n + 2) x = 0 := by
      have h0 : S.dB n w' = 0 := by rw [map_sub, (mem_gradedCycles_iff R _).1 w₀.2,
        gradedCast_d_sq R S.dB S.dB_sq n (S.lift (n + 1) z), sub_zero]
      rw [← hx, S.i_diff] at h0
      exact (gradedCast R S.CA _).injective
        ((S.i_inj (n - 1) (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    refine ⟨gradedHomology.mk ⟨x, hx_cyc⟩, ?_⟩
    rw [ShiftSES.iHom, gradedHomology.liftMap_mk, ← sub_eq_zero, ← gradedHomology.mk_sub,
      gradedHomology.mk_eq_zero_iff]
    refine ⟨-S.lift (n + 1) z, ?_⟩
    change gradedCast R S.CB _ (S.dB (n + 1) (-S.lift (n + 1) z)) = S.i n x - w₀.1
    rw [map_neg, map_neg, hx]; exact (sub_sub_cancel_left _ _).symm
  · rintro ⟨x, hx⟩; rcases gradedHomology.mk_surjective S.dA (n + 2) x with ⟨x₀, rfl⟩
    rw [← hx, ShiftSES.iHom, ShiftSES.pHom, gradedHomology.liftMap_mk, gradedHomology.liftMap_mk]
    congr 1; exact Subtype.ext ((S.exact_ip n _).2 ⟨x₀.1, rfl⟩)

private theorem ShiftSES.exact_p_conn {R : Type u} [CommRing R] (S : ShiftSES R) (n : ℤ) :
    Function.Exact (S.pHom n) (S.connHom n) := by
  intro c; rcases gradedHomology.mk_surjective S.dC n c with ⟨c₀, rfl⟩; constructor
  · intro hc; rw [ShiftSES.connHom, gradedHomology.liftMap_mk, gradedHomology.mk_eq_zero_iff] at hc
    rcases hc with ⟨y, hy⟩
    let w := S.lift n c₀.1 - S.i n (gradedCast R S.CA (by omega : n + 1 + 1 = n + 2) y)
    have hw : S.dB n w = 0 := by
      have hy' : gradedCast R S.CA (by omega : n + 1 = n - 1 + 2) (S.conn n c₀.1) =
          gradedCast R S.CA (by omega : n + 1 + 1 - 1 = n - 1 + 2) (S.dA (n + 1 + 1) y) :=
        (congrArg (gradedCast R S.CA _) hy.symm).trans (gradedCast_trans R _ _ _)
      rw [map_sub, S.lift_diff, (mem_gradedCycles_iff R _).1 c₀.2, map_zero, add_zero, S.i_diff,
        gradedCast_diff R S.dA (by omega : n + 1 + 1 = n + 2) (by omega), hy', sub_self]
    refine ⟨gradedHomology.mk ⟨w, hw⟩, ?_⟩
    rw [ShiftSES.pHom, gradedHomology.liftMap_mk]; congr 1; apply Subtype.ext
    change S.p n w = c₀.1; rw [map_sub, S.p_lift, (S.exact_ip n _).2 ⟨_, rfl⟩, sub_zero]
  · rintro ⟨w, hw⟩; rcases gradedHomology.mk_surjective S.dB n w with ⟨w₀, rfl⟩
    rw [← hw, ShiftSES.pHom, ShiftSES.connHom, gradedHomology.liftMap_mk,
      gradedHomology.liftMap_mk, gradedHomology.mk_eq_zero_iff]
    rcases (S.exact_ip n (S.lift n (S.p n w₀.1) - w₀.1)).1
      (by rw [map_sub, S.p_lift, sub_self]) with ⟨x, hx⟩
    have hd := congrArg (S.dB n) hx
    rw [map_sub, S.lift_diff, S.p_diff, (mem_gradedCycles_iff R _).1 w₀.2, map_zero, map_zero,
      add_zero, sub_zero, S.i_diff] at hd
    refine ⟨gradedCast R S.CA (by omega : n + 2 = n + 1 + 1) x, ?_⟩
    have h2 := congrArg (gradedCast R S.CA (by omega : n - 1 + 2 = n + 1)) (S.i_inj (n - 1) hd)
    rw [gradedCast_trans, gradedCast_trans, gradedCast_refl] at h2
    rwa [gradedCast_diff R S.dA (by omega : n + 2 = n + 1 + 1) (by omega)]
end ShiftSES

variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
/-- Periodicity shift inclusion `u^-_n : CC^-_{n+2}(A) →ₗ[R] CC^-_n(A)`. -/
def negativeCyclicShift (n : ℤ) :
    negativeCyclicChains R A (n + 2) →ₗ[R] negativeCyclicChains R A n where
  toFun x
    | 0 => 0
    | k + 1 => hochschildIntCast R A
      (by omega : n + 2 + 2 * (k : ℤ) = n + 2 * ((k + 1 : ℕ) : ℤ)) (x k)
  map_add' _ _ := funext fun k ↦ by cases k <;> simp
  map_smul' _ _ := funext fun k ↦ by cases k <;> simp

@[simp] theorem negativeCyclicShift_apply_zero (n : ℤ) (x : negativeCyclicChains R A (n + 2)) :
    negativeCyclicShift R A n x 0 = 0 := (rfl)

@[simp] theorem negativeCyclicShift_apply_succ (n : ℤ) (x : negativeCyclicChains R A (n + 2))
    (k : ℕ) : negativeCyclicShift R A n x (k + 1) =
      hochschildIntCast R A (by omega : n + 2 + 2 * (k : ℤ) = n + 2 * ((k + 1 : ℕ) : ℤ))
        (x k) := (rfl)

theorem negativeCyclicShift_injective (n : ℤ) : Function.Injective (negativeCyclicShift R A n) :=
  fun _ _ h ↦ funext fun k ↦ (hochschildIntCast R A _).injective (congrFun h (k + 1))

theorem negativeCyclicShift_differential (n : ℤ) (x : negativeCyclicChains R A (n + 2)) :
    negativeCyclicDifferential R A n (negativeCyclicShift R A n x) =
      negativeCyclicShift R A (n - 1) (gradedCast R (negativeCyclicChains R A)
        (by omega : n + 2 - 1 = n - 1 + 2) (negativeCyclicDifferential R A (n + 2) x)) := by
  ext k; rcases k with _ | _ | k
  · simp
  · simp only [negativeCyclicDifferential_apply_succ, negativeCyclicShift_apply_zero,
      negativeCyclicShift_apply_succ, negCast_apply, negativeCyclicDifferential_apply_zero,
      map_zero, add_zero, gradedCast_trans, b_cast]; rfl
  · simp only [negativeCyclicDifferential_apply_succ, negativeCyclicShift_apply_succ,
      negCast_apply, map_add, gradedCast_trans, b_cast, B_cast]

/-- Canonical edge projection `CC^-_n(A) →ₗ[R] C_n(A)` taking the `k = 0` component. -/
def negativeCyclicEdgeProj (n : ℤ) :
    negativeCyclicChains R A n →ₗ[R] hochschildChainsInt R A n where
  toFun x := hochschildIntCast R A (by omega : n + 2 * (0 : ℤ) = n) (x 0)
  map_add' _ _ := map_add _ _ _; map_smul' _ _ := map_smul _ _ _

@[simp] theorem negativeCyclicEdgeProj_apply (n : ℤ) (x : negativeCyclicChains R A n) :
    negativeCyclicEdgeProj R A n x =
      hochschildIntCast R A (by omega : n + 2 * (0 : ℤ) = n) (x 0) := (rfl)

theorem negativeCyclicEdgeProj_differential (n : ℤ) (x : negativeCyclicChains R A n) :
    hochschildBoundaryInt R A n (negativeCyclicEdgeProj R A n x) =
      negativeCyclicEdgeProj R A (n - 1) (negativeCyclicDifferential R A n x) := by
  simp only [negativeCyclicEdgeProj_apply, negativeCyclicDifferential_apply_zero]
  rw [← cast_b_eq (by omega), gradedCast_trans]

private def negZeroChain (n : ℤ) : hochschildChainsInt R A n →ₗ[R] negativeCyclicChains R A n where
  toFun a
    | 0 => hochschildIntCast R A (by omega : n = n + 2 * (0 : ℤ)) a
    | _ + 1 => 0
  map_add' _ _ := funext fun k ↦ by cases k <;> simp
  map_smul' _ _ := funext fun k ↦ by cases k <;> simp

@[simp] private theorem negZeroChain_zero (n : ℤ) (a : hochschildChainsInt R A n) :
    negZeroChain R A n a 0 = hochschildIntCast R A (by omega : n = n + 2 * (0 : ℤ)) a := (rfl)

@[simp] private theorem negZeroChain_succ (n : ℤ) (a : hochschildChainsInt R A n) (k : ℕ) :
    negZeroChain R A n a (k + 1) = 0 := (rfl)

theorem negativeCyclicEdgeProj_surjective (n : ℤ) :
    Function.Surjective (negativeCyclicEdgeProj R A n) := fun a ↦
  ⟨negZeroChain R A n a, by
    rw [negativeCyclicEdgeProj_apply, negZeroChain_zero, gradedCast_trans, gradedCast_refl]⟩

theorem exact_negativeCyclicShift_negativeCyclicEdgeProj (n : ℤ) :
    Function.Exact (negativeCyclicShift R A n) (negativeCyclicEdgeProj R A n) := fun y ↦ by
  refine ⟨fun hy ↦ ⟨fun k ↦ hochschildIntCast R A
      (by omega : n + 2 * ((k + 1 : ℕ) : ℤ) = n + 2 + 2 * (k : ℤ)) (y (k + 1)), funext fun k ↦ ?_⟩,
    fun ⟨x, hx⟩ ↦ by subst hx; simp⟩
  cases k with
  | zero => exact ((hochschildIntCast R A _).injective
      ((negativeCyclicEdgeProj_apply R A n y).symm.trans (hy.trans (map_zero _).symm))).symm
  | succ => simp

/-- Chain `(B_n a, 0, 0, ...) ∈ CC^-_{n+1}(A)` used in Connes' and Hood–Jones' connecting maps. -/
def connesConnectingChain (n : ℤ) :
    hochschildChainsInt R A n →ₗ[R] negativeCyclicChains R A (n + 1) :=
  negZeroChain R A (n + 1) ∘ₗ connesChainBInt R A n

@[simp] theorem connesConnectingChain_apply_zero (n : ℤ) (a : hochschildChainsInt R A n) :
    connesConnectingChain R A n a 0 = hochschildIntCast R A
      (by omega : n + 1 = n + 1 + 2 * (0 : ℤ)) (connesChainBInt R A n a) := (rfl)

@[simp] theorem connesConnectingChain_apply_succ (n : ℤ) (a : hochschildChainsInt R A n) (k : ℕ) :
    connesConnectingChain R A n a (k + 1) = 0 := (rfl)

private theorem negLift_diff (n : ℤ) (a : hochschildChainsInt R A n) :
    negativeCyclicDifferential R A n (negZeroChain R A n a) =
      negativeCyclicShift R A (n - 1) (gradedCast R (negativeCyclicChains R A)
        (by omega : n + 1 = n - 1 + 2) (connesConnectingChain R A n a)) +
      negZeroChain R A (n - 1) (hochschildBoundaryInt R A n a) := by
  ext k; rcases k with _ | _ | k
  · simp only [negativeCyclicDifferential_apply_zero, negZeroChain_zero, Pi.add_apply,
      negativeCyclicShift_apply_zero, zero_add]; exact b_cast _ _ a
  · simp only [negativeCyclicDifferential_apply_succ, negZeroChain_succ, negZeroChain_zero,
      map_zero, zero_add, Pi.add_apply, add_zero, negativeCyclicShift_apply_succ, negCast_apply,
      connesConnectingChain_apply_zero, gradedCast_trans]; exact B_cast _ _ a
  · simp [negCast_apply]

theorem connesConnectingChain_mem_cycles (n : ℤ) {a : hochschildChainsInt R A n}
    (ha : hochschildBoundaryInt R A n a = 0) :
    connesConnectingChain R A n a ∈ negativeCyclicCycles R A (n + 1) := by
  rw [mem_gradedCycles_iff]; ext k; rcases k with _ | _ | k
  · simp only [negativeCyclicDifferential_apply_zero, connesConnectingChain_apply_zero,
      Pi.zero_apply, b_cast]
    have h0 := connesChainBInt_hochschildBoundaryInt_add R A n a
    rw [ha, map_zero, map_zero, zero_add] at h0
    have h1 := congrArg (hochschildIntCast R A (by omega : n = n + 1 - 1 + 2 * (0 : ℤ))) h0
    rwa [map_zero, gradedCast_trans] at h1
  · simp only [negativeCyclicDifferential_apply_succ, connesConnectingChain_apply_succ,
      connesConnectingChain_apply_zero, Pi.zero_apply, map_zero, zero_add]
    rw [B_cast, connesChainBInt_apply_self, map_zero]
  · simp

private def connesShiftSES : ShiftSES R where
  CA := negativeCyclicChains R A; CB := negativeCyclicChains R A; CC := hochschildChainsInt R A
  dA := negativeCyclicDifferential R A; dB := negativeCyclicDifferential R A
  dC := hochschildBoundaryInt R A; dA_sq := negativeCyclicDifferential_apply_self R A
  dB_sq := negativeCyclicDifferential_apply_self R A; dC_sq := hochschildBoundaryInt_apply_self R A
  i := negativeCyclicShift R A; p := negativeCyclicEdgeProj R A; lift := negZeroChain R A
  conn := connesConnectingChain R A; i_inj := negativeCyclicShift_injective R A
  exact_ip := exact_negativeCyclicShift_negativeCyclicEdgeProj R A
  p_lift n a := by
    rw [negativeCyclicEdgeProj_apply, negZeroChain_zero, gradedCast_trans, gradedCast_refl]
  i_diff := negativeCyclicShift_differential R A; p_diff := negativeCyclicEdgeProj_differential R A
  lift_diff := negLift_diff R A

/-- Connes' `u`-shift map `HC^-_{n+2}(A) →ₗ[R] HC^-_n(A)`. -/
def negativeCyclicShiftHomology (n : ℤ) :
    negativeCyclicHomology R A (n + 2) →ₗ[R] negativeCyclicHomology R A n :=
  (connesShiftSES R A).iHom n

/-- `ℤ`-indexed Connes edge map `HC^-_n(A) →ₗ[R] HH^{\mathbb{Z}}_n(A)`. -/
def negativeCyclicToHochschildInt (n : ℤ) :
    negativeCyclicHomology R A n →ₗ[R] hochschildHomologyInt R A n := (connesShiftSES R A).pHom n

/-- `ℤ`-indexed Connes connecting map `HH^{\mathbb{Z}}_n(A) →ₗ[R] HC^-_{n+1}(A)`. -/
def hochschildIntToNegativeCyclic (n : ℤ) :
    hochschildHomologyInt R A n →ₗ[R] negativeCyclicHomology R A (n + 1) :=
  (connesShiftSES R A).connHom n

@[simp] theorem negativeCyclicShiftHomology_mk (n : ℤ) (z : negativeCyclicCycles R A (n + 2)) :
    negativeCyclicShiftHomology R A n (gradedHomology.mk z) = gradedHomology.mk
      ⟨negativeCyclicShift R A n z.1, (mem_gradedCycles_iff R _).2 (by
        rw [negativeCyclicShift_differential, (mem_gradedCycles_iff R _).1 z.2,
          map_zero, map_zero])⟩ := (rfl)

@[simp] theorem negativeCyclicToHochschildInt_mk (n : ℤ) (z : negativeCyclicCycles R A n) :
    negativeCyclicToHochschildInt R A n (gradedHomology.mk z) = gradedHomology.mk
      ⟨negativeCyclicEdgeProj R A n z.1, (mem_gradedCycles_iff R _).2 (by
        rw [negativeCyclicEdgeProj_differential, (mem_gradedCycles_iff R _).1 z.2, map_zero])⟩ :=
  (rfl)

@[simp] theorem hochschildIntToNegativeCyclic_mk (n : ℤ) (z : hochschildCyclesInt R A n) :
    hochschildIntToNegativeCyclic R A n (gradedHomology.mk z) = gradedHomology.mk
      ⟨connesConnectingChain R A n z.1,
        connesConnectingChain_mem_cycles R A n ((mem_gradedCycles_iff R _).1 z.2)⟩ := (rfl)

theorem exact_hochschildIntToNegativeCyclic_negativeCyclicShift (n : ℤ) :
    Function.Exact ((gradedHomology.cast (negativeCyclicDifferential R A)
      (by omega : n + 1 + 1 = n + 2)).toLinearMap ∘ₗ hochschildIntToNegativeCyclic R A (n + 1))
      (negativeCyclicShiftHomology R A n) := (connesShiftSES R A).exact_conn_i n

theorem exact_negativeCyclicShift_negativeCyclicToHochschildInt (n : ℤ) :
    Function.Exact (negativeCyclicShiftHomology R A n) (negativeCyclicToHochschildInt R A n) :=
  (connesShiftSES R A).exact_i_p n

theorem exact_negativeCyclicToHochschildInt_hochschildIntToNegativeCyclic (n : ℤ) :
    Function.Exact (negativeCyclicToHochschildInt R A n) (hochschildIntToNegativeCyclic R A n) :=
  (connesShiftSES R A).exact_p_conn n

/-- `ℕ`-indexed Connes edge map `HC^-_n(A) →ₗ[R] HH_n(A)`. -/
def negativeCyclicToHochschild (n : ℕ) :
    negativeCyclicHomology R A (n : ℤ) →ₗ[R] TauCeti.hochschildHomology R A n :=
  (hochschildHomologyIntEquiv R A n).toLinearMap ∘ₗ negativeCyclicToHochschildInt R A (n : ℤ)

/-- `ℕ`-indexed Connes connecting map `HH_n(A) →ₗ[R] HC^-_{n+1}(A)`. -/
def hochschildToNegativeCyclic (n : ℕ) :
    TauCeti.hochschildHomology R A n →ₗ[R] negativeCyclicHomology R A ((n : ℤ) + 1) :=
  hochschildIntToNegativeCyclic R A (n : ℤ) ∘ₗ (hochschildHomologyIntEquiv R A n).symm.toLinearMap

@[simp] theorem negativeCyclicToHochschild_apply (n : ℕ) (x : negativeCyclicHomology R A (n : ℤ)) :
    negativeCyclicToHochschild R A n x =
      hochschildHomologyIntEquiv R A n (negativeCyclicToHochschildInt R A (n : ℤ) x) := (rfl)

@[simp] theorem hochschildToNegativeCyclic_apply (n : ℕ) (x : TauCeti.hochschildHomology R A n) :
    hochschildToNegativeCyclic R A n x =
      hochschildIntToNegativeCyclic R A (n : ℤ) ((hochschildHomologyIntEquiv R A n).symm x) := (rfl)

theorem exact_negativeCyclicShift_toHochschild (n : ℕ) :
    Function.Exact (negativeCyclicShiftHomology R A (n : ℤ)) (negativeCyclicToHochschild R A n) :=
  fun y ↦ by
    rw [negativeCyclicToHochschild_apply, LinearEquiv.map_eq_zero_iff]
    exact exact_negativeCyclicShift_negativeCyclicToHochschildInt R A (n : ℤ) y

theorem exact_negativeCyclicToHochschild_connecting (n : ℕ) :
    Function.Exact (negativeCyclicToHochschild R A n) (hochschildToNegativeCyclic R A n) :=
  fun y ↦ by
    have he := exact_negativeCyclicToHochschildInt_hochschildIntToNegativeCyclic R A (n : ℤ)
      ((hochschildHomologyIntEquiv R A n).symm y)
    simp only [hochschildToNegativeCyclic_apply, Set.mem_range, negativeCyclicToHochschild_apply]
    rw [he]; exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (LinearEquiv.eq_symm_apply _).1 hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (LinearEquiv.eq_symm_apply _).2 hx⟩⟩

private theorem hhIntToNeg_cast {m₁ m₂ : ℤ} (h : m₁ = m₂) (x : hochschildHomologyInt R A m₁) :
    gradedHomology.cast (negativeCyclicDifferential R A) (by rw [h])
      (hochschildIntToNegativeCyclic R A m₁ x) = hochschildIntToNegativeCyclic R A m₂
        (gradedHomology.cast (hochschildBoundaryInt R A) h x) := by subst h; rfl

theorem exact_hochschildToNegativeCyclic_shift (n : ℕ) :
    Function.Exact ((gradedHomology.cast (negativeCyclicDifferential R A)
      (by omega : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2)).toLinearMap
        ∘ₗ hochschildToNegativeCyclic R A (n + 1))
      (negativeCyclicShiftHomology R A (n : ℤ)) := fun w ↦ by
  have he := exact_hochschildIntToNegativeCyclic_negativeCyclicShift R A (n : ℤ) w
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  simp only [Set.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    hochschildToNegativeCyclic_apply] at he ⊢
  rw [he]; refine ⟨fun ⟨z, hz⟩ ↦ ⟨hochschildHomologyIntEquiv R A (n + 1)
    (gradedHomology.cast _ hcast.symm z), by rw [LinearEquiv.symm_apply_apply,
      ← hhIntToNeg_cast R A hcast.symm, gradedHomology.cast_trans, hz]⟩, fun ⟨z, hz⟩ ↦
    ⟨gradedHomology.cast _ hcast ((hochschildHomologyIntEquiv R A (n + 1)).symm z),
      by rw [← hhIntToNeg_cast R A hcast, gradedHomology.cast_trans, hz]⟩⟩

/-- Canonical inclusion `u : CC^-_{n+2}(A) →ₗ[R] CC^{per}_n(A)` placing `m` at `m + 1`. -/
def negativeToPeriodicChains (n : ℤ) :
    negativeCyclicChains R A (n + 2) →ₗ[R] periodicCyclicChains R A n where
  toFun x k := if hk : 0 < k then hochschildIntCast R A
    (by omega : n + 2 + 2 * ((k - 1).toNat : ℤ) = n + 2 * k) (x (k - 1).toNat) else 0
  map_add' _ _ := funext fun k ↦ by by_cases hk : 0 < k <;> simp [hk]
  map_smul' _ _ := funext fun k ↦ by by_cases hk : 0 < k <;> simp [hk]

@[simp] theorem negativeToPeriodicChains_apply_of_pos (n : ℤ)
    (x : negativeCyclicChains R A (n + 2)) {k : ℤ} (hk : 0 < k) :
    negativeToPeriodicChains R A n x k = hochschildIntCast R A
      (by omega : n + 2 + 2 * ((k - 1).toNat : ℤ) = n + 2 * k) (x (k - 1).toNat) := by
  rw [negativeToPeriodicChains, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hk]

@[simp] theorem negativeToPeriodicChains_apply_of_le (n : ℤ)
    (x : negativeCyclicChains R A (n + 2)) {k : ℤ} (hk : k ≤ 0) :
    negativeToPeriodicChains R A n x k = 0 := by
  rw [negativeToPeriodicChains, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right (not_lt.2 hk)]

private theorem negToPer_eq (n : ℤ) (x : negativeCyclicChains R A (n + 2)) {k : ℤ} {m : ℕ}
    (hk : k = (m : ℤ) + 1) : negativeToPeriodicChains R A n x k = hochschildIntCast R A
      (by omega : n + 2 + 2 * (m : ℤ) = n + 2 * k) (x m) := by
  rw [negativeToPeriodicChains_apply_of_pos R A n x (by omega)]
  have h : (k - 1).toNat = m := by omega
  subst h; rfl

theorem negativeToPeriodicChains_injective (n : ℤ) :
    Function.Injective (negativeToPeriodicChains R A n) := fun x y h ↦ funext fun m ↦ by
  have hm := congrFun h ((m : ℤ) + 1); rw [negToPer_eq R A n x rfl, negToPer_eq R A n y rfl] at hm
  exact (hochschildIntCast R A _).injective hm

theorem negativeToPeriodicChains_differential (n : ℤ) (x : negativeCyclicChains R A (n + 2)) :
    periodicCyclicDifferential R A n (negativeToPeriodicChains R A n x) =
      negativeToPeriodicChains R A (n - 1) (gradedCast R (negativeCyclicChains R A)
        (by omega : n + 2 - 1 = n - 1 + 2) (negativeCyclicDifferential R A (n + 2) x)) := by
  ext k; rcases le_or_gt k 0 with hk | hk
  · simp [hk, show k - 1 ≤ 0 by omega]
  · rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk1
    · simp only [periodicCyclicDifferential_apply, negToPer_eq R A n x (by omega : (1 : ℤ) =
        ((0 : ℕ) : ℤ) + 1), negativeToPeriodicChains_apply_of_le R A n x (by omega :
        (1 : ℤ) - 1 ≤ 0), map_zero, add_zero, negToPer_eq R A (n - 1) _ (by omega :
        (1 : ℤ) = ((0 : ℕ) : ℤ) + 1), negCast_apply,
        negativeCyclicDifferential_apply_zero, gradedCast_trans, b_cast]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 2 := ⟨(k - 2).toNat, by omega⟩
      simp only [periodicCyclicDifferential_apply,
        negToPer_eq R A n x (by omega : (m : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) + 1),
        negToPer_eq R A n x (by omega : (m : ℤ) + 2 - 1 = (m : ℤ) + 1),
        negToPer_eq R A (n - 1) _ (by omega : (m : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) + 1),
        negCast_apply, negativeCyclicDifferential_apply_succ, map_add, gradedCast_trans, b_cast,
        B_cast]

private theorem directSum_sum_apply {β : ℕ → Type*} [∀ i, AddCommMonoid (β i)]
    (s : Finset ℕ) (f : ℕ → ⨁ j : ℕ, β j) (k : ℕ) : (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]

/-- Canonical projection `π : CC^{per}_n(A) →ₗ[R] CC^+_n(A)` sending `x` to `(x_{-k})_{k : ℕ}`. -/
def periodicToPositiveChains (n : ℤ) :
    periodicCyclicChains R A n →ₗ[R] positiveCyclicChains R A n where
  toFun x := ∑ j ∈ Finset.range (n.natAbs + 1),
    DirectSum.lof R ℕ (fun i ↦ hochschildChainsInt R A (n - 2 * (i : ℤ))) j
      (hochschildIntCast R A (by omega : n + 2 * (-(j : ℤ)) = n - 2 * (j : ℤ)) (x (-j)))
  map_add' _ _ := by simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]

@[simp] theorem periodicToPositiveChains_apply (n : ℤ) (x : periodicCyclicChains R A n)
    (j : ℕ) : periodicToPositiveChains R A n x j = hochschildIntCast R A
      (by omega : n + 2 * (-(j : ℤ)) = n - 2 * (j : ℤ)) (x (-j)) := by
  rw [periodicToPositiveChains, LinearMap.coe_mk, AddHom.coe_mk, directSum_sum_apply]
  by_cases hj : j ∈ Finset.range (n.natAbs + 1)
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne,
      hij.symm]) fun h ↦ absurd hj h]; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · rw [Finset.sum_eq_zero fun i hi ↦ by simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne,
      show j ≠ i from by rw [Finset.mem_range] at hj hi; omega]]
    exact (hochschildChainsInt_eq_zero_of_neg R A (by rw [Finset.mem_range] at hj; omega) _).symm

private def liftPosPer (n : ℤ) :
    positiveCyclicChains R A n →ₗ[R] periodicCyclicChains R A n where
  toFun y k := if hk : k ≤ 0 then
    hochschildIntCast R A (by omega : n - 2 * (k.natAbs : ℤ) = n + 2 * k) (y k.natAbs) else 0
  map_add' _ _ := funext fun k ↦ by by_cases hk : k ≤ 0 <;> simp [hk, DirectSum.add_apply]
  map_smul' _ _ := funext fun k ↦ by by_cases hk : k ≤ 0 <;> simp [hk, DirectSum.smul_apply]

private theorem liftPos_of_pos {n k : ℤ} (y : positiveCyclicChains R A n) (hk : 0 < k) :
    liftPosPer R A n y k = 0 := by
  rw [liftPosPer, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right (not_le.2 hk)]

private theorem liftPos_eq (n : ℤ) (y : positiveCyclicChains R A n) {k : ℤ} {j : ℕ}
    (hk : k = -(j : ℤ)) : liftPosPer R A n y k = hochschildIntCast R A
      (by omega : n - 2 * (j : ℤ) = n + 2 * k) (y j) := by
  rw [liftPosPer, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left (by omega)]
  have h : k.natAbs = j := by omega
  subst h; rfl

theorem periodicToPositiveChains_surjective (n : ℤ) :
    Function.Surjective (periodicToPositiveChains R A n) := fun y ↦ ⟨liftPosPer R A n y,
  DFinsupp.ext fun j ↦ by
    rw [periodicToPositiveChains_apply, liftPos_eq R A n y rfl, gradedCast_trans, gradedCast_refl]⟩

private theorem cast_connesB_idx {n k : ℤ} (x : periodicCyclicChains R A n) {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) (h1 : n + 2 * m₁ + 1 = k) (h2 : n + 2 * m₂ + 1 = k) :
    hochschildIntCast R A h1 (connesChainBInt R A (n + 2 * m₁) (x m₁)) =
      hochschildIntCast R A h2 (connesChainBInt R A (n + 2 * m₂) (x m₂)) := by subst hm; rfl

theorem periodicToPositiveChains_differential (n : ℤ) (x : periodicCyclicChains R A n) :
    positiveCyclicDifferential R A n (periodicToPositiveChains R A n x) =
      periodicToPositiveChains R A (n - 1) (periodicCyclicDifferential R A n x) := by
  apply DFinsupp.ext; intro j
  simp only [positiveCyclicDifferential_apply, periodicToPositiveChains_apply,
    periodicCyclicDifferential_apply, map_add, gradedCast_trans, b_cast, B_cast]
  congr 1; exact cast_connesB_idx R A x (by omega : -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1) _ _

theorem exact_negativeToPeriodic_periodicToPositive (n : ℤ) :
    Function.Exact (negativeToPeriodicChains R A n) (periodicToPositiveChains R A n) := fun x ↦ by
  refine ⟨fun hx ↦ ⟨fun m ↦ hochschildIntCast R A
      (by omega : n + 2 * ((m : ℤ) + 1) = n + 2 + 2 * (m : ℤ)) (x (m + 1)), funext fun k ↦ ?_⟩,
    fun ⟨x, hx⟩ ↦ by subst hx; exact DFinsupp.ext fun j ↦ by simp [periodicToPositiveChains_apply,
      negativeToPeriodicChains_apply_of_le R A n x (by omega : -(j : ℤ) ≤ 0)]⟩
  rcases le_or_gt k 0 with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by omega⟩
    have hj := DFunLike.congr_fun hx j
    rw [periodicToPositiveChains_apply, DirectSum.zero_apply] at hj
    rw [negativeToPeriodicChains_apply_of_le R A n _ hk,
      (hochschildIntCast R A _).injective (hj.trans (map_zero _).symm)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [negToPer_eq R A n _ rfl, gradedCast_trans, gradedCast_refl]

/-- Connecting chain map `CC^+_n(A) →ₗ[R] CC^-_{n+1}(A)` sending `y ↦ (B_n(y_0), 0, 0, ...)`. -/
def hoodJonesConnectingChain (n : ℤ) :
    positiveCyclicChains R A n →ₗ[R] negativeCyclicChains R A (n + 1) where
  toFun y := connesConnectingChain R A n
    (hochschildIntCast R A (by omega : n - 2 * (0 : ℤ) = n) (y 0))
  map_add' _ _ := by simp only [DirectSum.add_apply, map_add]
  map_smul' _ _ := by simp only [RingHom.id_apply, DirectSum.smul_apply, map_smul]

theorem hoodJonesConnectingChain_def (n : ℤ) (y : positiveCyclicChains R A n) :
    hoodJonesConnectingChain R A n y = connesConnectingChain R A n
      (hochschildIntCast R A (by omega : n - 2 * (0 : ℤ) = n) (y 0)) := (rfl)

private theorem liftPosPer_diff (n : ℤ) (y : positiveCyclicChains R A n) :
    periodicCyclicDifferential R A n (liftPosPer R A n y) =
      negativeToPeriodicChains R A (n - 1) (gradedCast R (negativeCyclicChains R A)
        (by omega : n + 1 = n - 1 + 2) (hoodJonesConnectingChain R A n y)) +
      liftPosPer R A (n - 1) (positiveCyclicDifferential R A n y) := by
  ext k; rcases le_or_gt k 0 with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by omega⟩
    simp only [periodicCyclicDifferential_apply, liftPos_eq R A n y rfl,
      liftPos_eq R A n y (by omega : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ)),
      liftPos_eq R A (n - 1) _ rfl, Pi.add_apply,
      negativeToPeriodicChains_apply_of_le R A (n - 1) _ hk, zero_add,
      positiveCyclicDifferential_apply, map_add, gradedCast_trans, b_cast, B_cast]
  · rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk1
    · simp only [periodicCyclicDifferential_apply, liftPos_of_pos R A y (by omega : (0 : ℤ) < 1),
        liftPos_eq R A n y (by omega : (1 : ℤ) - 1 = -((0 : ℕ) : ℤ)),
        liftPos_of_pos R A (positiveCyclicDifferential R A n y) (by omega : (0 : ℤ) < 1),
        Pi.add_apply, map_zero, zero_add, add_zero, negToPer_eq R A (n - 1) _
          (by omega : (1 : ℤ) = ((0 : ℕ) : ℤ) + 1), negCast_apply, hoodJonesConnectingChain_def,
        connesConnectingChain_apply_zero, gradedCast_trans, B_cast]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 2 := ⟨(k - 2).toNat, by omega⟩
      simp [liftPos_of_pos R A y (by omega : (0 : ℤ) < (m : ℤ) + 2),
        liftPos_of_pos R A y (by omega : (0 : ℤ) < (m : ℤ) + 2 - 1),
        liftPos_of_pos R A (positiveCyclicDifferential R A n y)
          (by omega : (0 : ℤ) < (m : ℤ) + 2),
        negToPer_eq R A (n - 1) _ (by omega : (m : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) + 1),
        negCast_apply, hoodJonesConnectingChain_def]

private def hoodJonesShiftSES : ShiftSES R where
  CA := negativeCyclicChains R A; CB := periodicCyclicChains R A; CC := positiveCyclicChains R A
  dA := negativeCyclicDifferential R A; dB := periodicCyclicDifferential R A
  dC := positiveCyclicDifferential R A; dA_sq := negativeCyclicDifferential_apply_self R A
  dB_sq := periodicCyclicDifferential_apply_self R A
  dC_sq := positiveCyclicDifferential_apply_self R A; i := negativeToPeriodicChains R A
  p := periodicToPositiveChains R A; lift := liftPosPer R A; conn := hoodJonesConnectingChain R A
  i_inj := negativeToPeriodicChains_injective R A
  exact_ip := exact_negativeToPeriodic_periodicToPositive R A
  p_lift n y := DFinsupp.ext fun j ↦ by
    rw [periodicToPositiveChains_apply, liftPos_eq R A n y rfl, gradedCast_trans, gradedCast_refl]
  i_diff := negativeToPeriodicChains_differential R A
  p_diff := periodicToPositiveChains_differential R A; lift_diff := liftPosPer_diff R A

theorem hoodJonesConnectingChain_mem_cycles (n : ℤ) {y : positiveCyclicChains R A n}
    (hy : positiveCyclicDifferential R A n y = 0) :
    hoodJonesConnectingChain R A n y ∈ negativeCyclicCycles R A (n + 1) :=
  (mem_gradedCycles_iff R _).2 ((hoodJonesShiftSES R A).conn_cyc n y hy)

/-- Hood–Jones inclusion `u_* : HC^-_{n+2}(A) →ₗ[R] HP_n(A)`. -/
def negativeToPeriodicHomology (n : ℤ) :
    negativeCyclicHomology R A (n + 2) →ₗ[R] periodicCyclicHomology R A n :=
  (hoodJonesShiftSES R A).iHom n

/-- Hood–Jones projection `π_* : HP_n(A) →ₗ[R] HC^{bic}_n(A)`. -/
def periodicToPositiveHomology (n : ℤ) :
    periodicCyclicHomology R A n →ₗ[R] bicomplexCyclicHomology R A n :=
  (hoodJonesShiftSES R A).pHom n

/-- Hood–Jones connecting map `∂ : HC^{bic}_n(A) →ₗ[R] HC^-_{n+1}(A)`. -/
def hoodJonesConnecting (n : ℤ) :
    bicomplexCyclicHomology R A n →ₗ[R] negativeCyclicHomology R A (n + 1) :=
  (hoodJonesShiftSES R A).connHom n

@[simp] theorem negativeToPeriodicHomology_mk (n : ℤ) (z : negativeCyclicCycles R A (n + 2)) :
    negativeToPeriodicHomology R A n (gradedHomology.mk z) = gradedHomology.mk
      ⟨negativeToPeriodicChains R A n z.1, (mem_gradedCycles_iff R _).2 (by
        rw [negativeToPeriodicChains_differential, (mem_gradedCycles_iff R _).1 z.2,
          map_zero, map_zero])⟩ := (rfl)

@[simp] theorem periodicToPositiveHomology_mk (n : ℤ) (z : periodicCyclicCycles R A n) :
    periodicToPositiveHomology R A n (gradedHomology.mk z) = gradedHomology.mk
      ⟨periodicToPositiveChains R A n z.1, (mem_gradedCycles_iff R _).2 (by
        rw [periodicToPositiveChains_differential,
          (mem_gradedCycles_iff R _).1 z.2, map_zero])⟩ := (rfl)

@[simp] theorem hoodJonesConnecting_mk (n : ℤ) (z : positiveCyclicCycles R A n) :
    hoodJonesConnecting R A n (gradedHomology.mk z) = gradedHomology.mk
      ⟨hoodJonesConnectingChain R A n z.1,
        hoodJonesConnectingChain_mem_cycles R A n ((mem_gradedCycles_iff R _).1 z.2)⟩ := (rfl)

theorem exact_hoodJonesConnecting_negativeToPeriodic (n : ℤ) :
    Function.Exact ((gradedHomology.cast (negativeCyclicDifferential R A)
      (by omega : n + 1 + 1 = n + 2)).toLinearMap ∘ₗ hoodJonesConnecting R A (n + 1))
      (negativeToPeriodicHomology R A n) := (hoodJonesShiftSES R A).exact_conn_i n

theorem exact_negativeToPeriodic_periodicToPositiveHomology (n : ℤ) :
    Function.Exact (negativeToPeriodicHomology R A n) (periodicToPositiveHomology R A n) :=
  (hoodJonesShiftSES R A).exact_i_p n

theorem exact_periodicToPositive_hoodJonesConnecting (n : ℤ) :
    Function.Exact (periodicToPositiveHomology R A n) (hoodJonesConnecting R A n) :=
  (hoodJonesShiftSES R A).exact_p_conn n
end ExactSequences

end Hochschild
