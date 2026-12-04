module

public import PaperLib.RepresentationTheory.FusionQuiver.CyclicCartan
public import PaperLib.RepresentationTheory.FusionQuiver.HochschildGerstenhaber

/-!
# Hochschild Cap Contraction and Cohomology–Homology Cap Pairing

For a commutative ring `R` and an associative unital `R`-algebra `A`, this module constructs the
chain-level Hochschild cap contraction `ι_f : C_n(A) →ₗ[R] C_{n-p}(A)` (`Hochschild.capContraction`)
pairing algebra cochains `f ∈ C^p(A, A)` with Hochschild chains `a_0 ⊗ ⋯ ⊗ a_n ↦ (a_0 * f(a_1,
..., a_p)) ⊗ a_{p+1} ⊗ ⋯ ⊗ a_n` (`0` when `n < p`), proves the cup-product action law
`ι_f(ι_g(x)) = ι_{g ⌣ f}(x)`, unit law `ι_1 = id`, and coboundary identity
`ι_{δ f}(x) = ι_f(b x) - (-1)^p b(ι_f x)`, and descends `ι` to the cohomology–homology cap pairing
`homologyCap : HH_n(A) →ₗ[R] HH^p(A, A) →ₗ[R] HH_{n-p}(A)` under standard Lean axioms.

## Main declarations

* `Hochschild.capContraction`, `Hochschild.capContraction_of_lt`,
  `Hochschild.capContraction_tprod`, `Hochschild.capContraction_zero`,
  `Hochschild.capContraction_one`, `Hochschild.capContraction_cast`,
  `Hochschild.capContraction_hochschildCup`,
  `Hochschild.capContraction_algebraHochschildCoboundary`,
  `Hochschild.capContraction_hochschildBoundary`, `Hochschild.capContraction_mem_hochschildCycles`.
* `Hochschild.hochschildChainsCast_boundary`,
  `Hochschild.hochschildChainsCast_mem_hochschildCycles`, `Hochschild.hochschildHomologyCast`,
  `Hochschild.homologyCap`, `Hochschild.homologyCap_mk`, `Hochschild.homologyCap_of_lt`,
  `Hochschild.homologyCap_cupUnit`, `Hochschild.homologyCap_cup`,
  `Hochschild.homologyCap_cast_right`.
-/

public section
noncomputable section

open PaperLib.HochschildCohomology PiTensorProduct TauCeti
open scoped BigOperators

namespace Hochschild
universe u v

/-! ### 1. Cap contraction on Hochschild chains -/

section CapContraction
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

private def capTuple {p n : ℕ} (_h : p ≤ n) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) : Fin (n - p + 1) → A :=
  Fin.cases (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))
    (fun k : Fin (n - p) ↦ a ⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩)

private theorem capTuple_zero {p n : ℕ} (h : p ≤ n) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) :
    capTuple R A h f a 0 =
      a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) :=
  rfl

private theorem capTuple_succ {p n : ℕ} (h : p ≤ n) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) (k : Fin (n - p)) :
    capTuple R A h f a k.succ = a ⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩ :=
  rfl

private theorem capTuple_update_zero {p n : ℕ} (h : p ≤ n) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) (z : A) :
    capTuple R A h f (Function.update a 0 z) =
      Function.update (capTuple R A h f a) 0
        (z * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)) := by
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [capTuple_zero, Function.update_self]
    apply congrArg (z * ·); apply congrArg f; ext i
    rw [Function.update_of_ne (Fin.ne_of_val_ne ?_)]; simp
  · simp only [capTuple_succ, Function.update_of_ne (Fin.succ_ne_zero k)]
    have hkLt := k.isLt
    rw [Function.update_of_ne (Fin.ne_of_val_ne ?_)]; simp

private theorem capTuple_update_mid {p n : ℕ} (h : p ≤ n) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) {m : Fin (n + 1)} (hm1 : 1 ≤ (m : ℕ)) (hmp : (m : ℕ) ≤ p) (z : A) :
    capTuple R A h f (Function.update a m z) =
      Function.update (capTuple R A h f a) 0
        (a 0 * f (Function.update
          (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)
          (⟨(m : ℕ) - 1, by omega⟩ : Fin p) z)) := by
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [capTuple_zero, Function.update_self]
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
    congr 1; apply congrArg f; ext i
    have hiLt := i.isLt
    by_cases him : (i : ℕ) + 1 = (m : ℕ)
    · have hi : i = (⟨(m : ℕ) - 1, by omega⟩ : Fin p) := Fin.ext (by dsimp; omega)
      have hm' : (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) = m := Fin.ext him
      rw [hm', hi, Function.update_self, Function.update_self]
    · have hi : i ≠ (⟨(m : ℕ) - 1, by omega⟩ : Fin p) := Fin.ne_of_val_ne (by dsimp; omega)
      have hm' : (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) ≠ m := Fin.ne_of_val_ne him
      rw [Function.update_of_ne hm', Function.update_of_ne hi]
  · simp only [capTuple_succ, Function.update_of_ne (Fin.succ_ne_zero k)]
    have hkLt := k.isLt
    rw [Function.update_of_ne (Fin.ne_of_val_ne ?_)]; simp; omega

private theorem capTuple_update_tail {p n : ℕ} (h : p ≤ n) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) {m : Fin (n + 1)} (hmp : p < (m : ℕ)) (z : A) :
    capTuple R A h f (Function.update a m z) =
      Function.update (capTuple R A h f a)
        (⟨(m : ℕ) - p - 1, by omega⟩ : Fin (n - p)).succ z := by
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [capTuple_zero]
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm,
      Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
    congr 1; apply congrArg f; ext i
    have hiLt := i.isLt
    rw [Function.update_of_ne (Fin.ne_of_val_ne ?_)]; simp; omega
  · simp only [capTuple_succ]
    have hkLt := k.isLt
    by_cases hkm : (k : ℕ) + p + 1 = (m : ℕ)
    · have hk : k = (⟨(m : ℕ) - p - 1, by omega⟩ : Fin (n - p)) := Fin.ext (by dsimp; omega)
      have hm' : (⟨(k : ℕ) + p + 1, by omega⟩ : Fin (n + 1)) = m := Fin.ext hkm
      rw [hm', hk, Function.update_self, Function.update_self]
    · have hk : k.succ ≠ (⟨(m : ℕ) - p - 1, by omega⟩ : Fin (n - p)).succ :=
        Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega)
      have hm' : (⟨(k : ℕ) + p + 1, by omega⟩ : Fin (n + 1)) ≠ m := Fin.ne_of_val_ne hkm
      rw [Function.update_of_ne hm', Function.update_of_ne hk, capTuple_succ]

private def capMultilinear {p n : ℕ} (h : p ≤ n) (f : algebraHochschildCochains R A p) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) (hochschildChains R A (n - p)) where
  toFun a := tprod R (capTuple R A h f a)
  map_update_add' := @fun inst a m x y ↦ by
    obtain rfl : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
    by_cases hm0 : (m : ℕ) = 0
    · obtain rfl : m = 0 := Fin.ext hm0
      rw [capTuple_update_zero, capTuple_update_zero, capTuple_update_zero, add_mul,
        (tprod R).map_update_add]
    · by_cases hmp : (m : ℕ) ≤ p
      · have hm1 : 1 ≤ (m : ℕ) := Nat.one_le_iff_ne_zero.2 hm0
        rw [capTuple_update_mid R A h f a hm1 hmp, capTuple_update_mid R A h f a hm1 hmp,
          capTuple_update_mid R A h f a hm1 hmp, MultilinearMap.map_update_add, mul_add,
          (tprod R).map_update_add]
      · have hmgt : p < (m : ℕ) := Nat.lt_of_not_le hmp
        rw [capTuple_update_tail R A h f a hmgt, capTuple_update_tail R A h f a hmgt,
          capTuple_update_tail R A h f a hmgt, (tprod R).map_update_add]
  map_update_smul' := @fun inst a m c x ↦ by
    obtain rfl : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
    by_cases hm0 : (m : ℕ) = 0
    · obtain rfl : m = 0 := Fin.ext hm0
      rw [capTuple_update_zero, capTuple_update_zero, smul_mul_assoc, (tprod R).map_update_smul]
    · by_cases hmp : (m : ℕ) ≤ p
      · have hm1 : 1 ≤ (m : ℕ) := Nat.one_le_iff_ne_zero.2 hm0
        rw [capTuple_update_mid R A h f a hm1 hmp, capTuple_update_mid R A h f a hm1 hmp,
          MultilinearMap.map_update_smul, RingHom.id_apply, mul_smul_comm,
          (tprod R).map_update_smul, RingHom.id_apply]
      · have hmgt : p < (m : ℕ) := Nat.lt_of_not_le hmp
        rw [capTuple_update_tail R A h f a hmgt, capTuple_update_tail R A h f a hmgt,
          (tprod R).map_update_smul]

private theorem capTuple_add {p n : ℕ} (h : p ≤ n) (f g : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) :
    capTuple R A h (f + g) a =
      Function.update (capTuple R A h f a) 0
        (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) +
          a 0 * g (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)) := by
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [capTuple_zero, mul_add]
  · rw [capTuple_succ, Function.update_of_ne (Fin.succ_ne_zero k)]; rfl

private theorem capTuple_smul {p n : ℕ} (h : p ≤ n) (c : R) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) :
    capTuple R A h (c • f) a =
      Function.update (capTuple R A h f a) 0
        (c • (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))) := by
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [capTuple_zero, Function.update_self, smul_apply, mul_smul_comm]
  · rw [capTuple_succ, Function.update_of_ne (Fin.succ_ne_zero k)]; rfl

/-- Cap contraction `ι_f : C_n(A) →ₗ[R] C_{n-p}(A)` for `f ∈ C^p(A, A)` (`0` when `p > n`),
sending `a_0 ⊗ ⋯ ⊗ a_n` to `(a_0 * f(a_1, ..., a_p)) ⊗ a_{p+1} ⊗ ⋯ ⊗ a_n`. -/
def capContraction (p n : ℕ) :
    algebraHochschildCochains R A p →ₗ[R]
      hochschildChains R A n →ₗ[R] hochschildChains R A (n - p) where
  toFun f := if h : p ≤ n then PiTensorProduct.lift (capMultilinear R A h f) else 0
  map_add' f g := by
    by_cases h : p ≤ n
    · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro a
      dsimp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply]
      rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
      change tprod R (capTuple R A h (f + g) a) =
        tprod R (capTuple R A h f a) + tprod R (capTuple R A h g a)
      have hf0 : Function.update (capTuple R A h f a) 0
          (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)) =
          capTuple R A h f a := Function.update_eq_self 0 (capTuple R A h f a)
      have hg0 : Function.update (capTuple R A h f a) 0
          (a 0 * g (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)) =
          capTuple R A h g a := by
        ext j; refine Fin.cases rfl (fun k ↦ ?_) j
        rw [Function.update_of_ne (Fin.succ_ne_zero k)]; rfl
      have hmap :=
        (tprod R : MultilinearMap (RingHom.id R) (fun _ : Fin (n - p + 1) ↦ A) _).map_update_add
          (capTuple R A h f a) 0
          (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))
          (a 0 * g (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))
      rwa [← capTuple_add, hf0, hg0] at hmap
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, add_zero]
  map_smul' c f := by
    by_cases h : p ≤ n
    · rw [dite_eq_left h, dite_eq_left h, RingHom.id_apply]
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro a
      dsimp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply]
      rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
      change tprod R (capTuple R A h (c • f) a) = c • tprod R (capTuple R A h f a)
      have hf0 : Function.update (capTuple R A h f a) 0
          (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)) =
          capTuple R A h f a := Function.update_eq_self 0 (capTuple R A h f a)
      have hmap :=
        (tprod R : MultilinearMap (RingHom.id R) (fun _ : Fin (n - p + 1) ↦ A) _).map_update_smul
          (capTuple R A h f a) 0 c
          (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))
      rwa [← capTuple_smul, hf0] at hmap
    · rw [dite_eq_right h, dite_eq_right h, RingHom.id_apply, smul_zero]

@[simp] theorem capContraction_of_lt {p n : ℕ} (h : n < p) (f : algebraHochschildCochains R A p) :
    capContraction R A p n f = 0 := by
  rw [capContraction, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right (not_le.2 h)]

/-- Evaluation of `capContraction` on a pure tensor when `p ≤ n`. -/
theorem capContraction_tprod {p n : ℕ} (h : p ≤ n) (f : algebraHochschildCochains R A p)
    (a : Fin (n + 1) → A) :
    capContraction R A p n f (tprod R a) = tprod R (Fin.cases
      (a 0 * f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))
      (fun k : Fin (n - p) ↦ a ⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩)) := by
  simp only [capContraction, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h,
    PiTensorProduct.lift.tprod]
  rfl

/-- Evaluation of degree-`0` cap contraction on a pure tensor. -/
theorem capContraction_zero (n : ℕ) (f : algebraHochschildCochains R A 0)
    (a : Fin (n + 1) → A) :
    capContraction R A 0 n f (tprod R a) =
      tprod R (Function.update a 0 (a 0 * f default)) := by
  rw [capContraction_tprod R A (Nat.zero_le n) f a]
  congr 1; ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [show (fun i : Fin 0 ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) = default from
      Subsingleton.elim _ _]
  · rw [Fin.cases_succ, Function.update_of_ne (Fin.succ_ne_zero k)]; rfl

@[simp] theorem capContraction_one (n : ℕ) (x : hochschildChains R A n) :
    capContraction R A 0 n (hochschildCupUnit R A) x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, capContraction_zero, hochschildCupUnit_apply, mul_one,
      Function.update_eq_self]
  | add x y hx hy => rw [map_add, hx, hy]

/-- Compatibility of `capContraction` with cochain degree reindexing. -/
theorem capContraction_cast {p p' n : ℕ} (hp : p = p') (f : algebraHochschildCochains R A p)
    (x : hochschildChains R A n) :
    capContraction R A p' n (algebraHochschildCast R A hp f) x =
      hochschildChainsCast R A (by omega : n - p = n - p') (capContraction R A p n f x) := by
  subst hp; simp

/-- Action compatibility of cap contraction with the cochain cup product:
`ι_f(ι_g(x)) = ι_{g ⌣ f}(x)`. -/
theorem capContraction_hochschildCup {p q n : ℕ} (hpq : p + q ≤ n)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q)
    (x : hochschildChains R A n) :
    hochschildChainsCast R A (by omega : n - q - p = n - (q + p))
        (capContraction R A p (n - q) f (capContraction R A q n g x)) =
      capContraction R A (q + p) n (hochschildCup g f) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, map_smul, map_smul, map_smul,
      capContraction_tprod R A (by omega : q ≤ n),
      capContraction_tprod R A (by omega : p ≤ n - q),
      capContraction_tprod R A (by omega : q + p ≤ n),
      hochschildChainsCast_tprod]
    apply congrArg (r • ·); apply congrArg (tprod R)
    ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [finCongr_apply, Fin.cast_zero, Fin.cases_zero, hochschildCup_apply, mul_assoc]
      have hg : g (fun i : Fin q ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) =
          g (fun i : Fin q ↦ a ⟨(Fin.castAdd p i : ℕ) + 1, by
            have := (Fin.castAdd p i).isLt; omega⟩) :=
        congrArg g (funext fun i ↦ congrArg a (Fin.ext (by simp)))
      have hf : f (fun i : Fin p ↦
            Fin.cases (a 0 * g (fun i ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))
              (fun k : Fin (n - q) ↦ a ⟨(k : ℕ) + q + 1, by have := k.isLt; omega⟩)
              ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) =
          f (fun j : Fin p ↦ a ⟨(Fin.natAdd q j : ℕ) + 1, by
            have := (Fin.natAdd q j).isLt; omega⟩) := by
        apply congrArg f; ext i
        have hiLt := i.isLt
        have h1 : (⟨(i : ℕ) + 1, by omega⟩ : Fin (n - q + 1)) =
            (⟨(i : ℕ), by omega⟩ : Fin (n - q)).succ := Fin.ext rfl
        rw [h1, Fin.cases_succ]
        exact congrArg a (Fin.ext (by simp; omega))
      rw [hf, hg]
    · simp only [finCongr_apply]
      have hk' : Fin.cast (by omega : n - (q + p) + 1 = n - q - p + 1) k.succ =
          (⟨(k : ℕ), by have := k.isLt; omega⟩ : Fin (n - q - p)).succ := Fin.ext rfl
      rw [hk', Fin.cases_succ]
      exact congrArg a (Fin.ext (by simp; omega))
  | add x y hx hy => simp only [map_add, hx, hy]

section CoboundaryIdentity
variable {R A}

private theorem hochschildFace_cap_zero (p m : ℕ) (f : algebraHochschildCochains R A p)
    (a : Fin (p + m + 1 + 1) → A) :
    hochschildFace (0 : Fin (m + 2)) (fun j : Fin (m + 2) ↦
        capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j)) =
      Fin.cases (a 0 * (f (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) *
        a ⟨p + 1, by omega⟩))
        (fun k : Fin m ↦ a ⟨(k : ℕ) + p + 2, by have := k.isLt; omega⟩) := by
  rw [← Fin.castSucc_zero, hochschildFace_castSucc, Fin.castSucc_zero]
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [Fin.cases_zero]
    rw [Fin.contractNth_apply_of_eq _ _ _ 0 rfl]
    simp only [finCongr_apply, Fin.castSucc_zero, Fin.cast_zero, capTuple_zero, mul_assoc]
    congr 2
    have h1 : Fin.cast (by omega : m + 2 = p + m + 1 - p + 1) (0 : Fin (m + 1)).succ =
        (⟨0, by omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext rfl
    rw [h1, capTuple_succ]; congr 1; exact Fin.ext (by simp)
  · simp only [Fin.cases_succ]
    have hkLt := k.isLt
    rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    simp only [finCongr_apply]
    have hk' : Fin.cast (by omega : m + 2 = p + m + 1 - p + 1) k.succ.succ =
        (⟨(k : ℕ) + 1, by omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext rfl
    rw [hk', capTuple_succ]; congr 1; exact Fin.ext (by simp; omega)

private theorem hochschildFace_cap_mid (p m : ℕ) (f : algebraHochschildCochains R A p)
    (a : Fin (p + m + 1 + 1) → A) (s : Fin m) :
    hochschildFace s.succ.castSucc (fun j : Fin (m + 2) ↦
        capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j)) =
      fun j : Fin (m + 1) ↦ capTuple R A (by omega : p ≤ p + m) f
        (hochschildFace (⟨(s : ℕ) + p + 1, by have := s.isLt; omega⟩ : Fin (p + m + 1)).castSucc
          (fun t : Fin (p + m + 2) ↦ a (finCongr (by omega) t))) (finCongr (by omega) j) := by
  rw [hochschildFace_castSucc, hochschildFace_castSucc]
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [finCongr_apply, Fin.cast_zero, capTuple_zero]
    rw [Fin.contractNth_apply_of_lt _ _ _ 0 (by simp),
      Fin.contractNth_apply_of_lt _ _ _ 0 (by simp)]
    simp only [Fin.castSucc_zero, Fin.cast_zero, capTuple_zero]
    congr 1; apply congrArg f; ext i
    have hiLt := i.isLt
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]; rfl
  · simp only [finCongr_apply]
    change Fin.contractNth s.succ.castSucc (· * ·) _ k.succ =
      capTuple R A _ f (Fin.contractNth _ (· * ·) _) ⟨(k : ℕ) + 1, by omega⟩
    have hk1 : (⟨(k : ℕ) + 1, by omega⟩ : Fin (p + m - p + 1)) =
        (⟨k, by have := k.isLt; omega⟩ : Fin (p + m - p)).succ := Fin.ext rfl
    rw [hk1, capTuple_succ]
    have hsLt := s.isLt; have hkLt := k.isLt
    rcases lt_trichotomy (k : ℕ) (s : ℕ) with hks | hks | hks
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega),
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
      have hk2 : Fin.cast (by omega : m + 2 = p + m + 1 - p + 1) k.succ.castSucc =
          (⟨k, by omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext rfl
      rw [hk2, capTuple_succ]; congr 1
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega),
        Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega)]
      have ha1 : Fin.cast (by omega : m + 2 = p + m + 1 - p + 1) k.succ.castSucc =
          (⟨k, by omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext rfl
      have ha2 : Fin.cast (by omega : m + 2 = p + m + 1 - p + 1) k.succ.succ =
          (⟨(k : ℕ) + 1, by omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext rfl
      rw [ha1, ha2, capTuple_succ, capTuple_succ]
      congr 1; congr 1; exact Fin.ext (by simp; omega)
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega),
        Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
      have ha2 : Fin.cast (by omega : m + 2 = p + m + 1 - p + 1) k.succ.succ =
          (⟨(k : ℕ) + 1, by omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext rfl
      rw [ha2, capTuple_succ]; congr 1; exact Fin.ext (by simp; omega)

private theorem hochschildFace_cap_last (p m : ℕ) (f : algebraHochschildCochains R A p)
    (a : Fin (p + m + 1 + 1) → A) :
    hochschildFace (Fin.last (m + 1)) (fun j : Fin (m + 2) ↦
        capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j)) =
      fun j : Fin (m + 1) ↦ capTuple R A (by omega : p ≤ p + m) f
        (hochschildFace (Fin.last (p + m + 1))
          (fun t : Fin (p + m + 2) ↦ a (finCongr (by omega) t))) (finCongr (by omega) j) := by
  rw [hochschildFace_last, hochschildFace_last]
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [Fin.cons_zero, finCongr_apply, Fin.cast_zero, capTuple_zero, Fin.cast_last]
    have hl : (Fin.last (p + m + 1 - p) : Fin (p + m + 1 - p + 1)) =
        (⟨m, by omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext (by simp; omega)
    rw [hl, capTuple_succ, ← mul_assoc]
    have ha0 : a ⟨((⟨m, by omega⟩ : Fin (p + m + 1 - p)) : ℕ) + p + 1, by omega⟩ =
        a (Fin.last (p + m + 1)) := congrArg a (Fin.ext (by simp; omega))
    have hf0 : (fun i : Fin p ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) =
        (fun i : Fin p ↦ Fin.cons (α := fun _ ↦ A) (a (Fin.last (p + m + 1)) * a 0)
          (fun k : Fin (p + m) ↦ a (Fin.cast (by omega : p + m + 2 = p + m + 1 + 1)
            k.castSucc.succ))
          (⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (p + m + 1))) := by
      ext i; have hiLt := i.isLt
      have hi' : (⟨(i : ℕ) + 1, by omega⟩ : Fin (p + m + 1)) =
          (⟨i, by omega⟩ : Fin (p + m)).succ := Fin.ext rfl
      rw [hi', Fin.cons_succ]; congr 1
    rw [ha0, hf0]
  · simp only [Fin.cons_succ, finCongr_apply]
    change capTuple R A _ f a ⟨(k : ℕ) + 1, by omega⟩ =
      capTuple R A _ f _ ⟨(k : ℕ) + 1, by omega⟩
    have h1 : (⟨(k : ℕ) + 1, by omega⟩ : Fin (p + m + 1 - p + 1)) =
        (⟨k, by have := k.isLt; omega⟩ : Fin (p + m + 1 - p)).succ := Fin.ext rfl
    have h2 : (⟨(k : ℕ) + 1, by omega⟩ : Fin (p + m - p + 1)) =
        (⟨k, by have := k.isLt; omega⟩ : Fin (p + m - p)).succ := Fin.ext rfl
    rw [h1, h2, capTuple_succ, capTuple_succ]
    have hk' : (⟨(k : ℕ) + p + 1, by have := k.isLt; omega⟩ : Fin (p + m + 1)) =
        (⟨(k : ℕ) + p, by have := k.isLt; omega⟩ : Fin (p + m)).succ := Fin.ext rfl
    rw [hk', Fin.cons_succ]; congr 1

private theorem fin_sum_split_range {M : Type*} [AddCommGroup M] (p m : ℕ)
    (g : Fin (p + m + 2) → M) :
    ∑ i : Fin (p + m + 2), g i =
      g 0 + (∑ k : Fin p, g ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩) +
        (∑ s : Fin m, g ⟨(s : ℕ) + p + 1, by have := s.isLt; omega⟩) +
        g (Fin.last (p + m + 1)) := by
  have heq : (Finset.univ : Finset (Fin (p + m + 2))) =
      Finset.image (fun t : Fin (m + 1) ↦ ⟨(t : ℕ) + p + 1, by have := t.isLt; omega⟩)
          Finset.univ ∪
        Finset.image (fun i : Fin (p + 1) ↦ ⟨(i : ℕ), by have := i.isLt; omega⟩) Finset.univ := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    rcases le_or_gt (x : ℕ) p with hx | hx
    · exact Or.inr ⟨⟨x, by omega⟩, Fin.ext rfl⟩
    · exact Or.inl ⟨⟨(x : ℕ) - p - 1, by have := x.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hdisj : Disjoint
      (Finset.image (fun t : Fin (m + 1) ↦
          (⟨(t : ℕ) + p + 1, by have := t.isLt; omega⟩ : Fin (p + m + 2))) Finset.univ)
      (Finset.image (fun i : Fin (p + 1) ↦
          (⟨(i : ℕ), by have := i.isLt; omega⟩ : Fin (p + m + 2))) Finset.univ) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.1 hx1 with ⟨t, _, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨i, _, hi⟩
    have := congrArg Fin.val hi; dsimp at this; omega
  rw [heq, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)),
    Finset.sum_image (fun a _ b _ hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))]
  have hs1 := Fin.sum_univ_succ (fun i : Fin (p + 1) ↦ g ⟨(i : ℕ), by have := i.isLt; omega⟩)
  have hs2 := Fin.sum_univ_castSucc
    (fun t : Fin (m + 1) ↦ g ⟨(t : ℕ) + p + 1, by have := t.isLt; omega⟩)
  rw [hs1, hs2]
  have hlast : (⟨(Fin.last m : ℕ) + p + 1, by omega⟩ : Fin (p + m + 2)) =
      Fin.last (p + m + 1) := Fin.ext (by simp; omega)
  dsimp at hs1 hs2 ⊢; simp only [Fin.val_last] at hlast ⊢
  change (∑ x : Fin m, g ⟨(x : ℕ) + p + 1, _⟩) + g ⟨m + p + 1, _⟩ +
      (g 0 + ∑ x : Fin p, g ⟨(x : ℕ) + 1, _⟩) = _
  rw [hlast]; abel

private def capSlotZero {m : ℕ} (tail : Fin m → A) : A →ₗ[R] hochschildChains R A m where
  toFun u := tprod R (Fin.cases (motive := fun _ ↦ A) u tail)
  map_add' u v := by
    have hupd (w : A) :
        Function.update (Fin.cases (motive := fun _ ↦ A) (0 : A) tail) 0 w =
          Fin.cases (motive := fun _ ↦ A) w tail := by
      ext i; cases i using Fin.cases <;> simp
    have h := (tprod R).map_update_add (Fin.cases (motive := fun _ ↦ A) (0 : A) tail) 0 u v
    rwa [hupd, hupd, hupd] at h
  map_smul' r u := by
    have hupd (w : A) :
        Function.update (Fin.cases (motive := fun _ ↦ A) (0 : A) tail) 0 w =
          Fin.cases (motive := fun _ ↦ A) w tail := by
      ext i; cases i using Fin.cases <;> simp
    have h := (tprod R).map_update_smul (Fin.cases (motive := fun _ ↦ A) (0 : A) tail) 0 r u
    rwa [hupd, hupd] at h

private theorem capSlotZero_apply {m : ℕ} (tail : Fin m → A) (u : A) :
    capSlotZero tail u = tprod R (Fin.cases (motive := fun _ ↦ A) u tail) := rfl

private theorem cap_hochschildFace_zero (p m : ℕ) (f : algebraHochschildCochains R A p)
    (a : Fin (p + m + 1 + 1) → A) :
    hochschildChainsCast R A (by omega : p + m - p = m)
        (capContraction R A p (p + m) f (tprod R (hochschildFace 0 a))) =
      capSlotZero (R := R) (fun k : Fin m ↦ a ⟨(k : ℕ) + p + 2, by have := k.isLt; omega⟩)
        (a 0 * (a ⟨1, by omega⟩ *
          f (Fin.tail fun i : Fin (p + 1) ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))) := by
  rw [capContraction_tprod R A (by omega : p ≤ p + m), hochschildChainsCast_tprod,
    capSlotZero_apply, ← Fin.castSucc_zero, hochschildFace_castSucc, Fin.castSucc_zero]
  congr 1; ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [Fin.cases_zero, finCongr_apply, Fin.cast_zero]
    rw [Fin.contractNth_apply_of_eq _ _ _ 0 rfl, mul_assoc]
    apply congrArg (a 0 * ·); apply congrArg (a _ * ·); apply congrArg f; ext i
    have hiLt := i.isLt
    simp only [Fin.tail_def, Fin.val_succ]
    rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    exact congrArg a (Fin.ext (by simp))
  · simp only [finCongr_apply]
    have hkLt := k.isLt
    have hk' : Fin.cast (by omega : m + 1 = p + m - p + 1) k.succ =
        (⟨(k : ℕ), by omega⟩ : Fin (p + m - p)).succ := Fin.ext rfl
    rw [hk', Fin.cases_succ, Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    exact congrArg a (Fin.ext (by simp))

private theorem cap_hochschildFace_succ_le (p m : ℕ) (f : algebraHochschildCochains R A p)
    (a : Fin (p + m + 1 + 1) → A) (j : Fin p) :
    hochschildChainsCast R A (by omega : p + m - p = m)
        (capContraction R A p (p + m) f
          (tprod R (hochschildFace ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ a))) =
      capSlotZero (R := R) (fun k : Fin m ↦ a ⟨(k : ℕ) + p + 2, by have := k.isLt; omega⟩)
        (a 0 * f (Fin.contractNth j.castSucc (· * ·)
          (fun i : Fin (p + 1) ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))) := by
  have hjLt := j.isLt
  have hj : (⟨(j : ℕ) + 1, by omega⟩ : Fin (p + m + 2)) =
      (⟨(j : ℕ) + 1, by omega⟩ : Fin (p + m + 1)).castSucc := Fin.ext rfl
  rw [hj, hochschildFace_castSucc, capContraction_tprod R A (by omega : p ≤ p + m),
    hochschildChainsCast_tprod, capSlotZero_apply]
  congr 1; ext t; refine Fin.cases ?_ (fun k ↦ ?_) t
  · simp only [Fin.cases_zero, finCongr_apply, Fin.cast_zero]
    rw [Fin.contractNth_apply_of_lt _ _ _ 0 (by simp)]
    congr 1; apply congrArg f; ext i
    have hiLt := i.isLt
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega),
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]; rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega),
        Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega)]
      congr 1
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega),
        Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
      exact congrArg a (Fin.ext (by simp))
  · simp only [finCongr_apply]
    have hkLt := k.isLt
    have hk' : Fin.cast (by omega : m + 1 = p + m - p + 1) k.succ =
        (⟨(k : ℕ), by omega⟩ : Fin (p + m - p)).succ := Fin.ext rfl
    rw [hk', Fin.cases_succ, Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
    exact congrArg a (Fin.ext (by simp))

private theorem cap_b_cast_split (p m : ℕ) (f : algebraHochschildCochains R A p)
    (a : Fin (p + m + 1 + 1) → A) :
    hochschildChainsCast R A (by omega : p + m + 1 - p = m + 1)
        (capContraction R A p (p + m + 1) f (tprod R a)) =
      tprod R (fun j : Fin (m + 2) ↦
        capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j)) := by
  rw [capContraction_tprod R A (by omega : p ≤ p + m + 1), hochschildChainsCast_tprod]; rfl

private theorem capContraction_coboundary_add (p m : ℕ) (f : algebraHochschildCochains R A p)
    (x : hochschildChains R A (p + m + 1)) :
    hochschildChainsCast R A (by omega : p + m + 1 - (p + 1) = p + m - p)
        (capContraction R A (p + 1) (p + m + 1) (algebraHochschildCoboundary R A p f) x) =
      capContraction R A p (p + m) f (hochschildBoundary R A (p + m) x) -
        (-1 : ℤ) ^ p • hochschildBoundary R A (p + m - p)
          (hochschildChainsCast R A (by omega : p + m + 1 - p = p + m - p + 1)
            (capContraction R A p (p + m + 1) f x)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [map_smul, smul_comm ((-1 : ℤ) ^ p) r, ← smul_sub]
    congr 1
    apply (hochschildChainsCast R A (by omega : p + m - p = m)).injective
    rw [hochschildChainsCast_trans, map_sub, map_zsmul]
    have hL : hochschildChainsCast R A (by omega : p + m + 1 - (p + 1) = m)
        (capContraction R A (p + 1) (p + m + 1) (algebraHochschildCoboundary R A p f)
          (tprod R a)) =
        capSlotZero (R := R) (fun k : Fin m ↦ a ⟨(k : ℕ) + p + 2, by have := k.isLt; omega⟩)
          (a 0 * algebraHochschildCoboundary R A p f
            (fun i : Fin (p + 1) ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)) := by
      rw [capContraction_tprod R A (by omega : p + 1 ≤ p + m + 1), hochschildChainsCast_tprod,
        capSlotZero_apply]
      congr 1; ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp
      · simp only [Fin.cases_succ, finCongr_apply]; congr 1
    rw [hL, algebraHochschildCoboundary_apply_explicit, mul_add, mul_add, Finset.mul_sum,
      map_add, map_add, map_sum]
    simp only [Fin.val_zero]
    have hzero : capSlotZero (R := R)
        (fun k : Fin m ↦ a ⟨(k : ℕ) + p + 2, by have := k.isLt; omega⟩)
          (a 0 * (a ⟨1, by omega⟩ *
            f (Fin.tail fun i : Fin (p + 1) ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩))) =
        hochschildChainsCast R A (by omega : p + m - p = m)
          (capContraction R A p (p + m) f (tprod R (hochschildFace 0 a))) :=
      (cap_hochschildFace_zero p m f a).symm
    have hmid : ∑ j : Fin p, capSlotZero (R := R)
        (fun k : Fin m ↦ a ⟨(k : ℕ) + p + 2, by have := k.isLt; omega⟩)
          (a 0 * ((-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j.castSucc (· * ·)
            (fun i : Fin (p + 1) ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)))) =
        ∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          hochschildChainsCast R A (by omega : p + m - p = m)
            (capContraction R A p (p + m) f
              (tprod R (hochschildFace ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ a))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, map_zsmul, cap_hochschildFace_succ_le]
    have hlast_term : capSlotZero (R := R)
        (fun k : Fin m ↦ a ⟨(k : ℕ) + p + 2, by have := k.isLt; omega⟩)
          (a 0 * ((-1 : ℤ) ^ (p + 1) •
            (f (Fin.init fun i : Fin (p + 1) ↦ a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) *
              a ⟨(Fin.last p : ℕ) + 1, by omega⟩))) =
        -((-1 : ℤ) ^ p • tprod R (hochschildFace (0 : Fin (m + 2)) (fun j : Fin (m + 2) ↦
          capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j)))) := by
      rw [mul_smul_comm, map_zsmul, pow_succ, mul_neg_one, neg_smul, hochschildFace_cap_zero,
        capSlotZero_apply]
      apply congrArg Neg.neg; apply congrArg (((-1 : ℤ) ^ p) • ·); apply congrArg (tprod R)
      ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [Fin.cases_zero, Fin.val_last]
        congr 2
      · rfl
    rw [hzero, hmid, hlast_term, hochschildBoundary_tprod, map_sum]
    simp_rw [map_zsmul]
    rw [fin_sum_split_range p m]
    simp only [Fin.val_zero, pow_zero, one_smul, map_add, map_sum, map_zsmul]
    have hEqM : p + m - p = m := by omega
    have hRHS_b : hochschildChainsCast R A hEqM
        (hochschildBoundary R A (p + m - p) (hochschildChainsCast R A
          (by omega : p + m + 1 - p = p + m - p + 1)
            (capContraction R A p (p + m + 1) f (tprod R a)))) =
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • tprod R (hochschildFace i (fun j : Fin (m + 2) ↦
          capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j))) := by
      clear hL hzero hmid hlast_term
      have hCastB : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (y : hochschildChains R A (k₁ + 1)),
          hochschildChainsCast R A hk (hochschildBoundary R A k₁ y) =
            hochschildBoundary R A k₂ (hochschildChainsCast R A (by omega : k₁ + 1 = k₂ + 1) y) :=
        fun hk y ↦ by subst hk; simp
      rw [hCastB hEqM, hochschildChainsCast_trans, cap_b_cast_split, hochschildBoundary_tprod]
    rw [hRHS_b, Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := m)]
    have hmid_eq : ∑ s : Fin m, (-1 : ℤ) ^ ((s : ℕ) + p + 1) • hochschildChainsCast R A hEqM
          (capContraction R A p (p + m) f
            (tprod R (hochschildFace ⟨(s : ℕ) + p + 1, by have := s.isLt; omega⟩ a))) =
        (-1 : ℤ) ^ p • ∑ s : Fin m, (-1 : ℤ) ^ (s.succ : ℕ) • tprod R
          (hochschildFace s.succ.castSucc (fun j : Fin (m + 2) ↦
            capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j))) := by
      let smulHom : hochschildChains R A m →+ hochschildChains R A m :=
        ⟨⟨fun y ↦ (-1 : ℤ) ^ p • y, zsmul_zero _⟩, fun _ _ ↦ zsmul_add _ _ _⟩
      change _ = smulHom (∑ s : Fin m, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [smulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hochschildFace_cap_mid, smul_smul, Fin.val_succ, ← pow_add,
        show p + ((s : ℕ) + 1) = (s : ℕ) + p + 1 by omega]
      congr 1; rw [capContraction_tprod R A (by omega : p ≤ p + m), hochschildChainsCast_tprod]
      congr 1
    have hlast_eq : (-1 : ℤ) ^ (Fin.last (p + m + 1) : ℕ) • hochschildChainsCast R A hEqM
          (capContraction R A p (p + m) f (tprod R (hochschildFace (Fin.last (p + m + 1)) a))) =
        (-1 : ℤ) ^ p • ((-1 : ℤ) ^ (Fin.last (m + 1) : ℕ) • tprod R
          (hochschildFace (Fin.last (m + 1)) (fun j : Fin (m + 2) ↦
            capTuple R A (by omega : p ≤ p + m + 1) f a (finCongr (by omega) j)))) := by
      rw [hochschildFace_cap_last, smul_smul, Fin.val_last, Fin.val_last, ← pow_add,
        show p + (m + 1) = p + m + 1 by omega]
      congr 1; rw [capContraction_tprod R A (by omega : p ≤ p + m), hochschildChainsCast_tprod]
      congr 1
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succ_castSucc] at hmid_eq ⊢
    rw [hmid_eq, hlast_eq]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.succ_last, zsmul_add]; abel
  | add x y hx hy =>
    simp only [map_add]; rw [hx, hy]; simp only [zsmul_add]; abel

end CoboundaryIdentity

/-- Coboundary identity for cap contraction (`p ≤ n`):
`ι_{δ f}(x) = ι_f(b x) - (-1)^p • b(ι_f x)`. -/
theorem capContraction_algebraHochschildCoboundary {p n : ℕ} (hp : p ≤ n)
    (f : algebraHochschildCochains R A p) (x : hochschildChains R A (n + 1)) :
    hochschildChainsCast R A (by omega : n + 1 - (p + 1) = n - p)
        (capContraction R A (p + 1) (n + 1) (algebraHochschildCoboundary R A p f) x) =
      capContraction R A p n f (hochschildBoundary R A n x) -
        (-1 : ℤ) ^ p • hochschildBoundary R A (n - p)
          (hochschildChainsCast R A (by omega : n + 1 - p = n - p + 1)
            (capContraction R A p (n + 1) f x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
  exact capContraction_coboundary_add p m f x

/-- Cap contraction by a Hochschild `p`-cocycle anticommutes (up to `(-1)^p`) with `b`. -/
theorem capContraction_hochschildBoundary {p n : ℕ} (hp : p ≤ n)
    {f : algebraHochschildCochains R A p} (hf : f ∈ BimoduleCocycles R A A p)
    (x : hochschildChains R A (n + 1)) :
    capContraction R A p n f (hochschildBoundary R A n x) =
      (-1 : ℤ) ^ p • hochschildBoundary R A (n - p)
        (hochschildChainsCast R A (by omega : n + 1 - p = n - p + 1)
          (capContraction R A p (n + 1) f x)) := by
  have h := capContraction_algebraHochschildCoboundary R A hp f x
  have hf0 : algebraHochschildCoboundary R A p f = 0 := by
    rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 hf
  rw [hf0, map_zero, LinearMap.zero_apply, map_zero] at h
  exact (sub_eq_zero.1 h.symm)

/-- Reindexing along `m = n` intertwines the Hochschild boundary `b`. -/
theorem hochschildChainsCast_boundary {m n : ℕ} (h : m = n) (y : hochschildChains R A (m + 1)) :
    hochschildChainsCast R A h (hochschildBoundary R A m y) =
      hochschildBoundary R A n (hochschildChainsCast R A (by omega : m + 1 = n + 1) y) := by
  subst h; simp

/-- Reindexing along `m = n` preserves Hochschild cycles. -/
theorem hochschildChainsCast_mem_hochschildCycles {m n : ℕ} (h : m = n)
    {x : hochschildChains R A m} (hx : x ∈ hochschildCycles R A m) :
    hochschildChainsCast R A h x ∈ hochschildCycles R A n := by
  subst h; simpa [hochschildChainsCast_refl] using hx

/-- Cap contraction pairs a Hochschild `p`-cocycle and a Hochschild `n`-cycle to a cycle. -/
theorem capContraction_mem_hochschildCycles {p n : ℕ} {f : algebraHochschildCochains R A p}
    (hf : f ∈ BimoduleCocycles R A A p) {x : hochschildChains R A n}
    (hx : x ∈ hochschildCycles R A n) :
    capContraction R A p n f x ∈ hochschildCycles R A (n - p) := by
  by_cases hnp : n ≤ p
  · have h0 : n - p = 0 := Nat.sub_eq_zero_of_le hnp
    have hx0 : capContraction R A p n f x =
        hochschildChainsCast R A h0.symm
          (hochschildChainsCast R A h0 (capContraction R A p n f x)) := by
      simp [hochschildChainsCast_trans]
    rw [hx0]
    exact hochschildChainsCast_mem_hochschildCycles R A h0.symm
      (by rw [hochschildCycles_zero]; trivial)
  · have hp : p < n := Nat.lt_of_not_le hnp
    obtain ⟨n', hn⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    clear hnp; subst hn
    have hpn' : p ≤ n' := by omega
    rw [hochschildCycles_succ, LinearMap.mem_ker] at hx
    have hcb := capContraction_hochschildBoundary R A hpn' hf x
    rw [hx, map_zero] at hcb
    have h0 := congrArg (fun z ↦ (-1 : ℤ) ^ p • z) hcb.symm
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h0
    have hker : hochschildBoundary R A (n' - p)
        (hochschildChainsCast R A (by omega : n' + 1 - p = n' - p + 1)
          (capContraction R A p (n' + 1) f x)) = 0 := by
      simpa only [zsmul_zero] using h0
    have hm : n' - p + 1 = n' + 1 - p := by omega
    have hcyc : hochschildChainsCast R A (by omega : n' + 1 - p = n' - p + 1)
        (capContraction R A p (n' + 1) f x) ∈ hochschildCycles R A (n' - p + 1) :=
      (hochschildCycles_succ R A (n' - p)).symm ▸ LinearMap.mem_ker.2 hker
    simpa only [hochschildChainsCast_trans, hochschildChainsCast_refl] using
      hochschildChainsCast_mem_hochschildCycles R A hm hcyc

/-! ### 2. Homology cap pairing `HH_n(A) ⊗ HH^p(A, A) → HH_{n-p}(A)` -/

/-- Reindexing equivalence `HH_m(A) ≃ₗ[R] HH_n(A)` along `h : m = n`. -/
def hochschildHomologyCast {m n : ℕ} (h : m = n) :
    TauCeti.hochschildHomology R A m ≃ₗ[R] TauCeti.hochschildHomology R A n := by
  subst h; exact LinearEquiv.refl R _

@[simp] theorem hochschildHomologyCast_refl {m : ℕ} (x : TauCeti.hochschildHomology R A m) :
    hochschildHomologyCast R A rfl x = x := (rfl)

@[simp] theorem hochschildHomologyCast_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k)
    (x : TauCeti.hochschildHomology R A m) :
    hochschildHomologyCast R A h₂ (hochschildHomologyCast R A h₁ x) =
      hochschildHomologyCast R A (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

@[simp] theorem hochschildHomologyCast_mk {m n : ℕ} (h : m = n)
    (z : hochschildCycles R A m) :
    hochschildHomologyCast R A h (hochschildHomology.mk z) =
      hochschildHomology.mk ⟨hochschildChainsCast R A h z.1,
        hochschildChainsCast_mem_hochschildCycles R A h z.2⟩ := by
  subst h; rw [hochschildHomologyCast_refl]; congr 1; apply Subtype.ext; simp

private theorem capContraction_cocycle_boundary {p n : ℕ}
    {f : algebraHochschildCochains R A p} (hf : f ∈ BimoduleCocycles R A A p)
    (y : hochschildChains R A (n + 1)) :
    hochschildHomology.mk ⟨capContraction R A p n f (hochschildBoundary R A n y),
      capContraction_mem_hochschildCycles R A hf
        (hochschildBoundary_mem_hochschildCycles R A n y)⟩ = 0 := by
  rw [hochschildHomology.mk_eq_zero_iff]
  by_cases hp : p ≤ n
  · refine ⟨(-1 : ℤ) ^ p • hochschildChainsCast R A (by omega : n + 1 - p = n - p + 1)
      (capContraction R A p (n + 1) f y), ?_⟩
    rw [map_zsmul, (capContraction_hochschildBoundary R A hp hf y).symm]
  · have hn : n < p := Nat.lt_of_not_le hp
    refine ⟨0, ?_⟩
    rw [map_zero]
    have h0 : capContraction R A p n f = 0 := capContraction_of_lt R A hn f
    exact (LinearMap.congr_fun h0 (hochschildBoundary R A n y)).symm

private theorem capContraction_coboundary_cycle {q n : ℕ}
    (g : algebraHochschildCochains R A q) {x : hochschildChains R A n}
    (hx : x ∈ hochschildCycles R A n) :
    hochschildHomology.mk ⟨capContraction R A (q + 1) n (algebraHochschildCoboundary R A q g) x,
      capContraction_mem_hochschildCycles R A
        (mem_bimoduleCocycles_iff.2 (by
          rw [← algebraHochschildCoboundary_def]
          exact algebraHochschildCoboundary_apply_self R A g))
        hx⟩ = 0 := by
  rw [hochschildHomology.mk_eq_zero_iff]
  by_cases hqn : q + 1 ≤ n
  · obtain ⟨n', hn⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    subst hn
    rw [hochschildCycles_succ, LinearMap.mem_ker] at hx
    have hcb := capContraction_algebraHochschildCoboundary R A (by omega : q ≤ n') g x
    rw [hx, map_zero, zero_sub] at hcb
    have hcb' := congrArg (hochschildChainsCast R A (by omega : n' - q = n' + 1 - (q + 1))) hcb
    rw [hochschildChainsCast_trans, hochschildChainsCast_refl, map_neg, map_zsmul,
      hochschildChainsCast_boundary] at hcb'
    rw [hochschildChainsCast_trans] at hcb'
    refine ⟨-((-1 : ℤ) ^ q • hochschildChainsCast R A
      (by omega : n' + 1 - q = n' + 1 - (q + 1) + 1)
      (capContraction R A q (n' + 1) g x)), ?_⟩
    rw [map_neg, map_zsmul]
    exact hcb'.symm
  · have hn : n < q + 1 := Nat.lt_of_not_le hqn
    refine ⟨0, ?_⟩
    rw [map_zero]
    have h0 : capContraction R A (q + 1) n (algebraHochschildCoboundary R A q g) = 0 :=
      capContraction_of_lt R A hn _
    exact (LinearMap.congr_fun h0 x).symm

private def capCycleMap (p n : ℕ) (z : hochschildCycles R A n) :
    BimoduleCohomology R A A p →ₗ[R] TauCeti.hochschildHomology R A (n - p) :=
  BimoduleCohomology.desc p
    { toFun := fun f ↦ hochschildHomology.mk
        ⟨capContraction R A p n f.1 z.1, capContraction_mem_hochschildCycles R A f.2 z.2⟩
      map_add' := fun _ _ ↦ by
        rw [← hochschildHomology.mk_add]; congr 1; apply Subtype.ext; simp
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← hochschildHomology.mk_smul]; congr 1; apply Subtype.ext; simp }
    fun f hf ↦ by
      cases p with
      | zero =>
        rw [bimoduleCoboundaries_zero, Submodule.mem_bot] at hf
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hochschildHomology.mk_eq_zero_iff]
        exact ⟨0, by rw [map_zero]; dsimp; rw [hf, map_zero, LinearMap.zero_apply]⟩
      | succ q =>
        rcases mem_bimoduleCoboundaries_succ_iff.1 hf with ⟨g, hg⟩
        rw [← algebraHochschildCoboundary_def] at hg
        have heq : (⟨capContraction R A (q + 1) n f.1 z.1,
            capContraction_mem_hochschildCycles R A f.2 z.2⟩ :
              hochschildCycles R A (n - (q + 1))) =
            ⟨capContraction R A (q + 1) n (algebraHochschildCoboundary R A q g) z.1,
              capContraction_mem_hochschildCycles R A
                (mem_bimoduleCocycles_iff.2 (by
                  rw [← algebraHochschildCoboundary_def]
                  exact algebraHochschildCoboundary_apply_self R A g))
                z.2⟩ := by
          apply Subtype.ext; dsimp only; rw [hg]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [heq]
        exact capContraction_coboundary_cycle R A g z.2

@[simp] private theorem capCycleMap_mk (p n : ℕ) (z : hochschildCycles R A n)
    (f : BimoduleCocycles R A A p) :
    capCycleMap R A p n z (BimoduleCohomology.mk R A A p f) =
      hochschildHomology.mk
        ⟨capContraction R A p n f.1 z.1, capContraction_mem_hochschildCycles R A f.2 z.2⟩ := by
  rw [capCycleMap, BimoduleCohomology.desc_mk]; rfl

/-- Cap pairing `HH_n(A) →ₗ[R] HH^p(A, A) →ₗ[R] HH_{n - p}(A)` induced by `capContraction`. -/
def homologyCap (n p : ℕ) :
    TauCeti.hochschildHomology R A n →ₗ[R] BimoduleCohomology R A A p →ₗ[R]
      TauCeti.hochschildHomology R A (n - p) :=
  hochschildHomology.desc
    { toFun := capCycleMap R A p n
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun y ↦ by
        rcases BimoduleCohomology.mk_surjective R A A p y with ⟨f, rfl⟩
        simp only [LinearMap.add_apply, capCycleMap_mk, ← hochschildHomology.mk_add]
        congr 1; apply Subtype.ext; simp
      map_smul' := fun r z ↦ LinearMap.ext fun y ↦ by
        rcases BimoduleCohomology.mk_surjective R A A p y with ⟨f, rfl⟩
        simp only [RingHom.id_apply, LinearMap.smul_apply, capCycleMap_mk,
          ← hochschildHomology.mk_smul]
        congr 1; apply Subtype.ext; simp }
    fun y ↦ LinearMap.ext fun w ↦ by
      rcases BimoduleCohomology.mk_surjective R A A p w with ⟨f, rfl⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, capCycleMap_mk, LinearMap.zero_apply]
      exact capContraction_cocycle_boundary R A f.2 y

@[simp] theorem homologyCap_mk (n p : ℕ) (z : hochschildCycles R A n)
    (f : BimoduleCocycles R A A p) :
    homologyCap R A n p (hochschildHomology.mk z) (BimoduleCohomology.mk R A A p f) =
      hochschildHomology.mk
        ⟨capContraction R A p n f.1 z.1, capContraction_mem_hochschildCycles R A f.2 z.2⟩ := by
  rw [homologyCap, hochschildHomology.desc_mk]; exact capCycleMap_mk R A p n z f

@[simp] theorem homologyCap_of_lt {n p : ℕ} (h : n < p) : homologyCap R A n p = 0 := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  rcases hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A p y with ⟨f, rfl⟩
  simp only [LinearMap.zero_apply, homologyCap_mk, capContraction_of_lt R A h]
  rw [hochschildHomology.mk_eq_zero_iff]
  exact ⟨0, map_zero _⟩

private theorem cupUnit_eq_mk :
    algebraHochschildCupUnit R A = BimoduleCohomology.mk R A A 0
      ⟨hochschildCupUnit R A, hochschildCupUnit_mem_cocycles R A⟩ :=
  algebraHochschildCupUnit_def R A

/-- The cohomology unit `algebraHochschildCupUnit` acts as the identity on the right of
`homologyCap`. -/
theorem homologyCap_cupUnit (n : ℕ) (x : TauCeti.hochschildHomology R A n) :
    homologyCap R A n 0 x (algebraHochschildCupUnit R A) = x := by
  rcases hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
  rw [cupUnit_eq_mk, homologyCap_mk]
  congr 1; apply Subtype.ext; exact capContraction_one R A n z.1

/-- Associativity of the homology cap pairing with the cohomology cup product:
`(x ⌢ y₁) ⌢ y₂ = x ⌢ (y₁ ⌣ y₂)`. -/
theorem homologyCap_cup {p q n : ℕ} (hpq : p + q ≤ n) (x : TauCeti.hochschildHomology R A n)
    (y₁ : BimoduleCohomology R A A p) (y₂ : BimoduleCohomology R A A q) :
    hochschildHomologyCast R A (by omega : n - p - q = n - (p + q))
        (homologyCap R A (n - p) q (homologyCap R A n p x y₁) y₂) =
      homologyCap R A n (p + q) x (algebraHochschildCup R A y₁ y₂) := by
  rcases hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A p y₁ with ⟨f, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A q y₂ with ⟨g, rfl⟩
  rw [algebraHochschildCup_mk, homologyCap_mk, homologyCap_mk, homologyCap_mk,
    hochschildHomologyCast_mk]
  congr 1; apply Subtype.ext
  exact capContraction_hochschildCup R A (by omega : q + p ≤ n) g.1 f.1 z.1

/-- Compatibility of `homologyCap` with cohomology degree reindexing. -/
theorem homologyCap_cast_right {p p' n : ℕ} (hp : p = p')
    (x : TauCeti.hochschildHomology R A n) (y : BimoduleCohomology R A A p) :
    homologyCap R A n p' x (bimoduleCohomologyCast R A hp y) =
      hochschildHomologyCast R A (by omega : n - p = n - p') (homologyCap R A n p x y) := by
  subst hp; simp

end CapContraction
end Hochschild
