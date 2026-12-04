module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Katz–Serre–Tate Formal-Torus Coordinates for Ordinary Unitary PEL Abelian Varieties

This module formalizes the linear-algebraic and formal-power-series deformation theory of ordinary
polarized abelian varieties equipped with an action of the ring of integers of an imaginary
quadratic or CM field at an odd split prime, following H. Hida, *p-Adic Automorphic Forms on
Shimura Varieties* (Springer Monographs in Mathematics, 2004), Sections 6.3 and 8.1.2, together
with N. M. Katz, *Serre-Tate local moduli* (Springer Lecture Notes in Mathematics 868, 1981).

1. **Split-prime CM idempotent algebra and canonical unitary PEL signatures**:
   Unitary signature parameters `(r, s, p)` with `2 ≤ r`, `2 ≤ s`, and odd split prime `3 ≤ p`,
   the split CM involution `(a, b) ↦ (b, a)` on `Λ × Λ` with orthogonal idempotents `(1, 0)` and
   `(0, 1)`, and the induced endomorphism and Rosati-dual actions on `(Fin r ⊕ Fin s) → Λ`.
2. **Submodule cutout inside Katz's `(r + s) × (r + s)` Serre–Tate pairing module**:
   Equivalence between split-CM endomorphism adjointness of the Serre–Tate bilinear pairing and
   vanishing of the `r × r` and `s × s` diagonal blocks (`splitEndoSubmodule`), equivalence between
   bilinear symmetry and matrix symmetry (`polarizedSubmodule`), and the unitary PEL cutout
   `unitaryPelSubmodule = splitEndoSubmodule ⊓ polarizedSubmodule` parameterized by block matrices
   `Matrix.fromBlocks 0 T Tᵀ 0` of exact rank `r * s`, together with characteristic-zero symmetric
   and skew-symmetric off-diagonal projections.
3. **Universal rank-`(r * s)` formal-torus coordinate ring and contragredient symmetry**:
   Universal coordinates `MvPowerSeries.X (i, j)` in `MvPowerSeries (Fin r × Fin s) W`, the
   multiplicative formal-torus group law `f + g + f * g` and inverse via `MvPowerSeries.invOfUnit`,
   first-order Zariski tangent linearization, and continuous contragredient algebra duality
   `(r, s) ↔ (s, r)` intertwining `universalPelMatrix` with its transpose.
4. **Canonical ground configurations and sharpness obstructions**:
   Closed ground instances at signatures `(2, 2)` (`p = 3`) and `(2, 3)` (`p = 5`) over `ℚ`, and
   explicit obstructions for diagonal-block endomorphism failure, off-diagonal polarization
   asymmetry, and degree-two multiplicative nonlinearity.
-/

@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties.UnitarySignatureTorus

open Matrix
open scoped Matrix TensorProduct

/-! ### 1. Canonical Unitary PEL Signatures and Split-Prime CM Idempotent Algebra -/

/-- Unitary PEL signature `(r, s)` together with a split rational residue prime `p` for an
ordinary polarized abelian variety with split CM multiplication. -/
structure UnitarySignature where
  /-- Rank `r` of the holomorphic `𝔲`-component of the étale Barsotti–Tate module. -/
  r : ℕ
  /-- Rank `s` of the conjugate `𝔲^c`-component of the étale Barsotti–Tate module. -/
  s : ℕ
  /-- Rational residue prime `p` splitting in the CM field. -/
  p : ℕ

/-- Canonical unitary PEL regime: `2 ≤ r`, `2 ≤ s`, and odd prime `3 ≤ p`. -/
def IsCanonicalSig (σ : UnitarySignature) : Prop :=
  2 ≤ σ.r ∧ 2 ≤ σ.s ∧ 3 ≤ σ.p ∧ Nat.Prime σ.p

/-- Total abelian variety dimension `g = r + s` associated with `σ`. -/
def abelianDim (σ : UnitarySignature) : ℕ := σ.r + σ.s

/-- Rank `(r + s)^2` of Katz's unpolarized ambient Serre–Tate formal torus. -/
def ambientTorusRank (σ : UnitarySignature) : ℕ := (σ.r + σ.s) ^ 2

/-- Rank `2 * r * s` of the split CM endomorphism-liftable Serre–Tate submodule. -/
def splitEndoRank (σ : UnitarySignature) : ℕ := 2 * σ.r * σ.s

/-- Rank `r * s` of the unitary PEL Serre–Tate formal torus. -/
def pelTorusRank (σ : UnitarySignature) : ℕ := σ.r * σ.s

/-- Codimension `r^2 + r * s + s^2` of the unitary PEL formal torus inside the ambient torus. -/
def pelCodim (σ : UnitarySignature) : ℕ := σ.r ^ 2 + σ.r * σ.s + σ.s ^ 2

/-- Contragredient signature swap `(r, s, p) ↦ (s, r, p)` induced by exchanging `𝔲` and `𝔲^c`. -/
def swapSig (σ : UnitarySignature) : UnitarySignature := ⟨σ.s, σ.r, σ.p⟩

/-- The unitary PEL torus rank `r * s` never exceeds the ambient Serre–Tate rank `(r + s)^2`. -/
theorem pelTorusRank_le_ambient (σ : UnitarySignature) :
    pelTorusRank σ ≤ ambientTorusRank σ := by
  unfold pelTorusRank ambientTorusRank
  nlinarith

/-- Guarded natural-number codimension identity `(r + s)^2 - r * s = r^2 + r * s + s^2`. -/
theorem ambient_sub_pelTorusRank (σ : UnitarySignature)
    (hle : pelTorusRank σ ≤ ambientTorusRank σ) :
    ambientTorusRank σ - pelTorusRank σ = pelCodim σ := by
  have _ := hle
  unfold ambientTorusRank pelTorusRank pelCodim
  have hsum : (σ.r + σ.s) ^ 2 = (σ.r ^ 2 + σ.r * σ.s + σ.s ^ 2) + σ.r * σ.s := by ring
  rw [hsum, Nat.add_sub_cancel]

/-- In the canonical unitary PEL regime (`2 ≤ r`, `2 ≤ s`), `4 ≤ g` and `16 ≤ (r + s)^2`. -/
theorem canonical_dim_bounds (σ : UnitarySignature) (hσ : IsCanonicalSig σ) :
    4 ≤ abelianDim σ ∧ 16 ≤ ambientTorusRank σ := by
  rcases hσ with ⟨hr, hs, _, _⟩
  unfold abelianDim ambientTorusRank
  exact ⟨by omega, by nlinarith⟩

/-- In the canonical unitary PEL regime, `4 ≤ r * s`, `8 ≤ 2 * r * s`, and `12 ≤ pelCodim σ`. -/
theorem canonical_pel_bounds (σ : UnitarySignature) (hσ : IsCanonicalSig σ) :
    4 ≤ pelTorusRank σ ∧ 8 ≤ splitEndoRank σ ∧ 12 ≤ pelCodim σ := by
  rcases hσ with ⟨hr, hs, _, _⟩
  unfold pelTorusRank splitEndoRank pelCodim
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Guarded subtraction lower bound for canonical unitary PEL signatures: the codimension
`(r + s)^2 - r * s` is at least `12`, and `r * s < (r + s)^2`. -/
theorem canonical_sub_bounds (σ : UnitarySignature) (hσ : IsCanonicalSig σ)
    (hle : pelTorusRank σ ≤ ambientTorusRank σ) :
    12 ≤ ambientTorusRank σ - pelTorusRank σ ∧ pelTorusRank σ < ambientTorusRank σ := by
  rw [ambient_sub_pelTorusRank σ hle]
  have hpel := canonical_pel_bounds σ hσ
  rcases hσ with ⟨hr, hs, _, _⟩
  refine ⟨hpel.2.2, ?_⟩
  unfold pelTorusRank ambientTorusRank
  nlinarith

/-- Every canonical unitary PEL signature has an odd residue prime `p ≠ 2`. -/
theorem canonical_odd_prime (σ : UnitarySignature) (hσ : IsCanonicalSig σ) :
    Odd σ.p ∧ σ.p ≠ 2 := by
  rcases hσ with ⟨_, _, hp3, hprime⟩
  have hne : σ.p ≠ 2 := by omega
  exact ⟨hprime.odd_of_ne_two hne, hne⟩

/-- Contragredient signature swapping is an involution. -/
theorem swapSig_involutive (σ : UnitarySignature) : swapSig (swapSig σ) = σ := by
  cases σ
  rfl

/-- Contragredient signature swapping preserves canonical admissibility. -/
theorem swapSig_canonical (σ : UnitarySignature) (hσ : IsCanonicalSig σ) :
    IsCanonicalSig (swapSig σ) := by
  rcases hσ with ⟨hr, hs, hp3, hprime⟩
  exact ⟨hs, hr, hp3, hprime⟩

/-- Contragredient signature swapping preserves total dimension, PEL torus rank, split-endomorphism
rank, and PEL codimension. -/
theorem swapSig_invariants (σ : UnitarySignature) :
    abelianDim (swapSig σ) = abelianDim σ ∧
      pelTorusRank (swapSig σ) = pelTorusRank σ ∧
      splitEndoRank (swapSig σ) = splitEndoRank σ ∧
      pelCodim (swapSig σ) = pelCodim σ := by
  unfold swapSig abelianDim pelTorusRank splitEndoRank pelCodim
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Split-prime CM conjugation involution `(a, b) ↦ (b, a)` on `Λ × Λ` as a `Λ`-algebra
automorphism. -/
def splitConj (Λ : Type*) [CommRing Λ] : (Λ × Λ) ≃ₐ[Λ] (Λ × Λ) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv := Prod.swap_swap
  right_inv := Prod.swap_swap
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- First split-prime orthogonal idempotent `e⁺ = (1, 0) ∈ Λ × Λ` (`𝔲`-factor). -/
def ePlus (Λ : Type*) [CommRing Λ] : Λ × Λ := (1, 0)

/-- Second split-prime orthogonal idempotent `e⁻ = (0, 1) ∈ Λ × Λ` (`𝔲^c`-factor). -/
def eMinus (Λ : Type*) [CommRing Λ] : Λ × Λ := (0, 1)

/-- Explicit coordinate formula and involutivity of `splitConj`. -/
theorem splitConj_props (Λ : Type*) [CommRing Λ] (x : Λ × Λ) :
    splitConj Λ x = (x.2, x.1) ∧ splitConj Λ (splitConj Λ x) = x := by
  refine ⟨rfl, ?_⟩
  cases x
  rfl

/-- Orthogonal idempotent identities `e⁺² = e⁺`, `e⁻² = e⁻`, `e⁺ + e⁻ = 1`, and `e⁺ e⁻ = 0` in
`Λ × Λ`. -/
theorem split_idempotent_laws (Λ : Type*) [CommRing Λ] :
    ePlus Λ * ePlus Λ = ePlus Λ ∧
      eMinus Λ * eMinus Λ = eMinus Λ ∧
      ePlus Λ + eMinus Λ = 1 ∧
      ePlus Λ * eMinus Λ = 0 := by
  unfold ePlus eMinus
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Prod.ext (mul_one 1) (mul_zero 0)
  · exact Prod.ext (mul_zero 0) (mul_one 1)
  · exact Prod.ext (add_zero 1) (zero_add 1)
  · exact Prod.ext (mul_zero 1) (zero_mul 1)

/-- Split CM conjugation swaps `e⁺` and `e⁻`, and every `x ∈ Λ × Λ` decomposes as
`x.1 • e⁺ + x.2 • e⁻`. -/
theorem splitConj_idempotents_decomp (Λ : Type*) [CommRing Λ] (x : Λ × Λ) :
    splitConj Λ (ePlus Λ) = eMinus Λ ∧
      splitConj Λ (eMinus Λ) = ePlus Λ ∧
      x = x.1 • ePlus Λ + x.2 • eMinus Λ := by
  refine ⟨rfl, rfl, ?_⟩
  unfold ePlus eMinus
  ext
  · dsimp
    ring
  · dsimp
    ring

/-- Fixed-subring criterion and `Λ`-valued norm and trace under `splitConj Λ`. -/
theorem splitConj_norm_trace_fixed (Λ : Type*) [CommRing Λ] (x : Λ × Λ) :
    (splitConj Λ x = x ↔ x.1 = x.2) ∧
      x * splitConj Λ x = algebraMap Λ (Λ × Λ) (x.1 * x.2) ∧
      x + splitConj Λ x = algebraMap Λ (Λ × Λ) (x.1 + x.2) := by
  refine ⟨?_, Prod.ext rfl (mul_comm x.2 x.1), Prod.ext rfl (add_comm x.2 x.1)⟩
  constructor
  · intro h
    exact (Prod.ext_iff.mp h).2
  · intro h
    exact Prod.ext h.symm h

/-- Split CM algebra action of `Λ × Λ` on the decomposed rank-`(r + s)` étale Tate module
`(Fin r ⊕ Fin s) → Λ`, acting by `a.1` on `Fin r` and by `a.2` on `Fin s`. -/
def tateEndoAlg (Λ : Type*) [CommRing Λ] (r s : ℕ) :
    (Λ × Λ) →ₐ[Λ] (((Fin r ⊕ Fin s) → Λ) →ₗ[Λ] ((Fin r ⊕ Fin s) → Λ)) :=
  (Algebra.lmul Λ ((Fin r ⊕ Fin s) → Λ)).comp
    { toFun := fun a => Sum.elim (fun _ => a.1) (fun _ => a.2)
      map_one' := funext fun k => by cases k with | inl _ => rfl | inr _ => rfl
      map_mul' := fun _ _ => funext fun k => by cases k with | inl _ => rfl | inr _ => rfl
      map_zero' := funext fun k => by cases k with | inl _ => rfl | inr _ => rfl
      map_add' := fun _ _ => funext fun k => by cases k with | inl _ => rfl | inr _ => rfl
      commutes' := fun _ => funext fun k => by cases k with | inl _ => rfl | inr _ => rfl }

/-- Rosati conjugate-linear dual action of `Λ × Λ` on `(Fin r ⊕ Fin s) → Λ` induced by
transporting Cartier dual endomorphisms across a prime-to-`p` polarization `λ₀`. -/
def tateDualAlg (Λ : Type*) [CommRing Λ] (r s : ℕ) :
    (Λ × Λ) →ₐ[Λ] (((Fin r ⊕ Fin s) → Λ) →ₗ[Λ] ((Fin r ⊕ Fin s) → Λ)) :=
  (tateEndoAlg Λ r s).comp (splitConj Λ).toAlgHom

/-- Projection operator onto the rank-`r` `𝔲`-summand of `(Fin r ⊕ Fin s) → Λ`. -/
def projPlus (Λ : Type*) [CommRing Λ] (r s : ℕ) :
    ((Fin r ⊕ Fin s) → Λ) →ₗ[Λ] ((Fin r ⊕ Fin s) → Λ) :=
  tateEndoAlg Λ r s (ePlus Λ)

/-- Projection operator onto the rank-`s` `𝔲^c`-summand of `(Fin r ⊕ Fin s) → Λ`. -/
def projMinus (Λ : Type*) [CommRing Λ] (r s : ℕ) :
    ((Fin r ⊕ Fin s) → Λ) →ₗ[Λ] ((Fin r ⊕ Fin s) → Λ) :=
  tateEndoAlg Λ r s (eMinus Λ)

/-- Coordinate formulas for `tateEndoAlg` and `tateDualAlg` on `Sum.inl` and `Sum.inr`. -/
theorem tateEndo_and_dual_apply (Λ : Type*) [CommRing Λ] (r s : ℕ) (a : Λ × Λ)
    (v : (Fin r ⊕ Fin s) → Λ) (i : Fin r) (j : Fin s) :
    tateEndoAlg Λ r s a v (Sum.inl i) = a.1 * v (Sum.inl i) ∧
      tateEndoAlg Λ r s a v (Sum.inr j) = a.2 * v (Sum.inr j) ∧
      tateDualAlg Λ r s a v (Sum.inl i) = a.2 * v (Sum.inl i) ∧
      tateDualAlg Λ r s a v (Sum.inr j) = a.1 * v (Sum.inr j) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Precomposing `tateDualAlg` with `splitConj` recovers `tateEndoAlg`, and `tateDualAlg` swaps
the idempotent projections `projPlus` and `projMinus`. -/
theorem tateDualAlg_intertwine (Λ : Type*) [CommRing Λ] (r s : ℕ) (a : Λ × Λ) :
    tateDualAlg Λ r s (splitConj Λ a) = tateEndoAlg Λ r s a ∧
      tateDualAlg Λ r s (ePlus Λ) = projMinus Λ r s ∧
      tateDualAlg Λ r s (eMinus Λ) = projPlus Λ r s := by
  refine ⟨?_, rfl, rfl⟩
  apply LinearMap.ext
  intro v
  funext k
  cases k with
  | inl _ => rfl
  | inr _ => rfl

/-- The Tate-module projections `projPlus` and `projMinus` are orthogonal idempotents summing to
the identity endomorphism. -/
theorem projPlus_projMinus_laws (Λ : Type*) [CommRing Λ] (r s : ℕ) :
    projPlus Λ r s ∘ₗ projPlus Λ r s = projPlus Λ r s ∧
      projMinus Λ r s ∘ₗ projMinus Λ r s = projMinus Λ r s ∧
      projPlus Λ r s ∘ₗ projMinus Λ r s = 0 ∧
      projPlus Λ r s + projMinus Λ r s = LinearMap.id := by
  unfold projPlus projMinus
  have hidem := split_idempotent_laws Λ
  refine ⟨?_, ?_, ?_, ?_⟩
  · change tateEndoAlg Λ r s (ePlus Λ) * tateEndoAlg Λ r s (ePlus Λ) = tateEndoAlg Λ r s (ePlus Λ)
    rw [← map_mul, hidem.1]
  · change
      tateEndoAlg Λ r s (eMinus Λ) * tateEndoAlg Λ r s (eMinus Λ) = tateEndoAlg Λ r s (eMinus Λ)
    rw [← map_mul, hidem.2.1]
  · change tateEndoAlg Λ r s (ePlus Λ) * tateEndoAlg Λ r s (eMinus Λ) = 0
    rw [← map_mul, hidem.2.2.2, map_zero]
  · rw [← map_add, hidem.2.2.1, map_one]
    rfl

/-! ### 2. Split-CM Endomorphism and Polarization Submodule Cutout (Hida Sec. 6.3 & 8.1.2) -/

/-- Serre–Tate bilinear adjointness condition for lifting the split CM action `Λ × Λ`: the
`M`-valued bilinear pairing associated with `Q` satisfies `q(a · x, y) = q(x, a^c · y)`. -/
def IsEndoAdjoint (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {r s : ℕ}
    (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) : Prop :=
  ∀ (a : R × R) (x y : (Fin r ⊕ Fin s) → R),
    Matrix.toLinearMap₂' R Q (tateEndoAlg R r s a x) y =
      Matrix.toLinearMap₂' R Q x (tateDualAlg R r s a y)

/-- Block-matrix criterion for split CM endomorphism liftability: vanishing of both diagonal blocks
`toBlocks₁₁ Q = 0` (`r × r`) and `toBlocks₂₂ Q = 0` (`s × s`). -/
def IsSplitEndoLift {M : Type*} [Zero M] {r s : ℕ}
    (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) : Prop :=
  Q.toBlocks₁₁ = 0 ∧ Q.toBlocks₂₂ = 0

private theorem toLinearMap₂'_single_apply (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Matrix m n M) (i : m) (j : n) :
    Matrix.toLinearMap₂' R Q (Pi.single i (1 : R)) (Pi.single j (1 : R)) = Q i j :=
  congr_fun (congr_fun ((LinearMap.toMatrix₂' R).apply_symm_apply Q) i) j

private theorem tateEndo_ePlus_single_inl (R : Type*) [CommRing R] (r s : ℕ) (i : Fin r) :
    tateEndoAlg R r s (ePlus R) (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 := by
  let v : (Fin r ⊕ Fin s) → R := Pi.single (Sum.inl i) 1
  change tateEndoAlg R r s (ePlus R) v = v
  funext k
  cases k with
  | inl i' => exact one_mul (v (Sum.inl i'))
  | inr j' =>
    change (0 : R) * v (Sum.inr j') = v (Sum.inr j')
    simp [v]

private theorem tateDual_ePlus_single_inl (R : Type*) [CommRing R] (r s : ℕ) (i : Fin r) :
    tateDualAlg R r s (ePlus R) (Pi.single (Sum.inl i) 1) = 0 := by
  let v : (Fin r ⊕ Fin s) → R := Pi.single (Sum.inl i) 1
  change tateDualAlg R r s (ePlus R) v = 0
  funext k
  cases k with
  | inl i' => exact zero_mul (v (Sum.inl i'))
  | inr j' =>
    change (1 : R) * v (Sum.inr j') = 0
    simp [v]

private theorem tateEndo_eMinus_single_inr (R : Type*) [CommRing R] (r s : ℕ) (j : Fin s) :
    tateEndoAlg R r s (eMinus R) (Pi.single (Sum.inr j) 1) = Pi.single (Sum.inr j) 1 := by
  let v : (Fin r ⊕ Fin s) → R := Pi.single (Sum.inr j) 1
  change tateEndoAlg R r s (eMinus R) v = v
  funext k
  cases k with
  | inl i' =>
    change (0 : R) * v (Sum.inl i') = v (Sum.inl i')
    simp [v]
  | inr j' => exact one_mul (v (Sum.inr j'))

private theorem tateDual_eMinus_single_inr (R : Type*) [CommRing R] (r s : ℕ) (j : Fin s) :
    tateDualAlg R r s (eMinus R) (Pi.single (Sum.inr j) 1) = 0 := by
  let v : (Fin r ⊕ Fin s) → R := Pi.single (Sum.inr j) 1
  change tateDualAlg R r s (eMinus R) v = 0
  funext k
  cases k with
  | inl i' =>
    change (1 : R) * v (Sum.inl i') = 0
    rw [one_mul]
    exact Pi.single_eq_of_ne Sum.inl_ne_inr 1
  | inr j' => exact zero_mul (v (Sum.inr j'))

/-- Katz–Hida split-endomorphism cutout theorem: a Serre–Tate pairing matrix `Q` satisfies split CM
bilinear adjointness `IsEndoAdjoint R Q` if and only if both diagonal blocks `toBlocks₁₁ Q` and
`toBlocks₂₂ Q` vanish (`IsSplitEndoLift Q`). -/
theorem isEndoAdjoint_iff_splitLift (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {r s : ℕ} (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :
    IsEndoAdjoint R Q ↔ IsSplitEndoLift Q := by
  constructor
  · intro hadj
    constructor
    · ext i i'
      have h := hadj (ePlus R) (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inl i') 1)
      rw [tateEndo_ePlus_single_inl, tateDual_ePlus_single_inl, map_zero] at h
      have hsingle := toLinearMap₂'_single_apply R Q (Sum.inl i) (Sum.inl i')
      change Q (Sum.inl i) (Sum.inl i') = 0
      exact hsingle.symm.trans h
    · ext j j'
      have h := hadj (eMinus R) (Pi.single (Sum.inr j) 1) (Pi.single (Sum.inr j') 1)
      rw [tateEndo_eMinus_single_inr, tateDual_eMinus_single_inr, map_zero] at h
      have hsingle := toLinearMap₂'_single_apply R Q (Sum.inr j) (Sum.inr j')
      change Q (Sum.inr j) (Sum.inr j') = 0
      exact hsingle.symm.trans h
  · rintro ⟨h11, h22⟩ a x y
    rw [Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂'_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    cases k with
    | inl i =>
      cases l with
      | inl i' =>
        have hQ : Q (Sum.inl i) (Sum.inl i') = 0 := congr_fun (congr_fun h11 i) i'
        rw [hQ, smul_zero, smul_zero, smul_zero, smul_zero]
      | inr j' =>
        change
          (a.1 * x (Sum.inl i)) • y (Sum.inr j') • Q (Sum.inl i) (Sum.inr j') =
            x (Sum.inl i) • (a.1 * y (Sum.inr j')) • Q (Sum.inl i) (Sum.inr j')
        rw [← mul_smul, ← mul_smul]
        congr 1
        ring
    | inr j =>
      cases l with
      | inl i' =>
        change
          (a.2 * x (Sum.inr j)) • y (Sum.inl i') • Q (Sum.inr j) (Sum.inl i') =
            x (Sum.inr j) • (a.2 * y (Sum.inl i')) • Q (Sum.inr j) (Sum.inl i')
        rw [← mul_smul, ← mul_smul]
        congr 1
        ring
      | inr j' =>
        have hQ : Q (Sum.inr j) (Sum.inr j') = 0 := congr_fun (congr_fun h22 j) j'
        rw [hQ, smul_zero, smul_zero, smul_zero, smul_zero]

/-- Submodule of `(r + s) × (r + s)` Serre–Tate matrices over `M` that lift the split CM
endomorphism action (vanishing diagonal `r × r` and `s × s` blocks). -/
def splitEndoSubmodule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    Submodule R (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) where
  carrier := {Q | IsSplitEndoLift Q}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {Q₁ Q₂} h₁ h₂ := by
    refine ⟨?_, ?_⟩
    · change Q₁.toBlocks₁₁ + Q₂.toBlocks₁₁ = 0
      rw [h₁.1, h₂.1, add_zero]
    · change Q₁.toBlocks₂₂ + Q₂.toBlocks₂₂ = 0
      rw [h₁.2, h₂.2, add_zero]
  smul_mem' c {Q} h := by
    refine ⟨?_, ?_⟩
    · change c • Q.toBlocks₁₁ = 0
      rw [h.1, smul_zero]
    · change c • Q.toBlocks₂₂ = 0
      rw [h.2, smul_zero]

/-- Block and adjointness characterizations of membership in `splitEndoSubmodule`. -/
theorem mem_splitEndoSubmodule_iff (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :
    (Q ∈ splitEndoSubmodule R M r s ↔ Q.toBlocks₁₁ = 0 ∧ Q.toBlocks₂₂ = 0) ∧
      (Q ∈ splitEndoSubmodule R M r s ↔ IsEndoAdjoint R Q) :=
  ⟨Iff.rfl, (isEndoAdjoint_iff_splitLift R Q).symm⟩

/-- Off-diagonal block embedding `(B, C) ↦ Matrix.fromBlocks 0 B C 0` parameterizing arbitrary
split-CM-equivariant Serre–Tate deformations. -/
def offDiagEmbed (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    (Matrix (Fin r) (Fin s) M × Matrix (Fin s) (Fin r) M) →ₗ[R]
      Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M where
  toFun p := Matrix.fromBlocks 0 p.1 p.2 0
  map_add' p q := by simp [Matrix.fromBlocks_add]
  map_smul' c p := by simp [Matrix.fromBlocks_smul]

/-- Every off-diagonal block matrix `offDiagEmbed R M r s p` lies in `splitEndoSubmodule`. -/
theorem offDiagEmbed_mem_splitEndo (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (p : Matrix (Fin r) (Fin s) M × Matrix (Fin s) (Fin r) M) :
    offDiagEmbed R M r s p ∈ splitEndoSubmodule R M r s :=
  ⟨rfl, rfl⟩

/-- Canonical `R`-linear isomorphism between pairs of off-diagonal matrices
`Matrix (Fin r) (Fin s) M × Matrix (Fin s) (Fin r) M` and `splitEndoSubmodule R M r s`. -/
def splitEndoEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    (Matrix (Fin r) (Fin s) M × Matrix (Fin s) (Fin r) M) ≃ₗ[R] splitEndoSubmodule R M r s where
  toFun p := ⟨offDiagEmbed R M r s p, offDiagEmbed_mem_splitEndo R M r s p⟩
  map_add' p q := Subtype.ext ((offDiagEmbed R M r s).map_add p q)
  map_smul' c p := Subtype.ext ((offDiagEmbed R M r s).map_smul c p)
  invFun Q := (Q.1.toBlocks₁₂, Q.1.toBlocks₂₁)
  left_inv p := by
    cases p
    rfl
  right_inv Q := by
    apply Subtype.ext
    dsimp [offDiagEmbed]
    have hQ := Q.2
    rw [← hQ.1, ← hQ.2, Matrix.fromBlocks_toBlocks]

/-- Forward and inverse formulas for `splitEndoEquiv`. -/
theorem splitEndoEquiv_apply_symm (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (B : Matrix (Fin r) (Fin s) M) (C : Matrix (Fin s) (Fin r) M)
    (Q : splitEndoSubmodule R M r s) :
    (splitEndoEquiv R M r s (B, C)).1 = Matrix.fromBlocks 0 B C 0 ∧
      (splitEndoEquiv R M r s).symm Q = (Q.1.toBlocks₁₂, Q.1.toBlocks₂₁) :=
  ⟨rfl, rfl⟩

/-- Bilinear symmetry of the Serre–Tate pairing `q_Q(x, y) = q_Q(y, x)` corresponding to
liftability of a prime-to-`p` symmetric polarization `λ₀`. -/
def IsPairSymm (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {r s : ℕ}
    (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) : Prop :=
  ∀ x y : (Fin r ⊕ Fin s) → R,
    Matrix.toLinearMap₂' R Q x y = Matrix.toLinearMap₂' R Q y x

/-- Matrix symmetry condition `Qᵀ = Q` (`Matrix.IsSymm Q`) for prime-to-`p` polarized Serre–Tate
liftings. -/
def IsPolarizedLift {M : Type*} {r s : ℕ}
    (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) : Prop :=
  Q.IsSymm

/-- Bilinear symmetry of the Serre–Tate pairing `IsPairSymm R Q` is equivalent to matrix symmetry
`IsPolarizedLift Q`. -/
theorem isPairSymm_iff_polarized (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {r s : ℕ} (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :
    IsPairSymm R Q ↔ IsPolarizedLift Q := by
  constructor
  · intro hsymm
    apply Matrix.IsSymm.ext
    intro k l
    have h := hsymm (Pi.single l 1) (Pi.single k 1)
    have h1 := toLinearMap₂'_single_apply R Q l k
    have h2 := toLinearMap₂'_single_apply R Q k l
    exact (h1.symm.trans h).trans h2
  · intro hQ x y
    rw [Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂'_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hQ.apply k l, smul_comm (x k) (y l)]

/-- Four-block characterization of `IsPolarizedLift Q`: symmetry of `toBlocks₁₁ Q`, symmetry of
`toBlocks₂₂ Q`, and transpose duality `toBlocks₂₁ Q = (toBlocks₁₂ Q)ᵀ`. -/
theorem isPolarizedLift_blocks_iff {M : Type*} {r s : ℕ}
    (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :
    IsPolarizedLift Q ↔
      Q.toBlocks₁₁.IsSymm ∧ Q.toBlocks₂₂.IsSymm ∧ Q.toBlocks₂₁ = Q.toBlocks₁₂ᵀ := by
  unfold IsPolarizedLift
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Q]
  rw [Matrix.isSymm_fromBlocks_iff]
  constructor
  · rintro ⟨h11, h12, _, h22⟩
    exact ⟨h11, h22, h12.symm⟩
  · rintro ⟨h11, h22, h21⟩
    refine ⟨h11, h21.symm, ?_, h22⟩
    rw [h21, Matrix.transpose_transpose]

/-- Submodule of symmetric Serre–Tate matrices lifting a prime-to-`p` polarization. -/
def polarizedSubmodule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    Submodule R (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) where
  carrier := {Q | IsPolarizedLift Q}
  zero_mem' := Matrix.isSymm_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

/-- Membership in `polarizedSubmodule` is equivalent to `Matrix.IsSymm`. -/
@[scoped simp]
theorem mem_polarizedSubmodule_iff (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :
    Q ∈ polarizedSubmodule R M r s ↔ Q.IsSymm :=
  Iff.rfl

/-- Unitary PEL Serre–Tate deformation submodule: simultaneous split-CM endomorphism-liftable and
prime-to-`p` polarization-liftable Serre–Tate matrices. -/
def unitaryPelSubmodule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    Submodule R (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :=
  splitEndoSubmodule R M r s ⊓ polarizedSubmodule R M r s

/-- Canonical `R`-linear block embedding `T ↦ Matrix.fromBlocks 0 T Tᵀ 0` of `r × s` Serre–Tate
matrices into the ambient `(r + s) × (r + s)` pairing module. -/
def pelTorusEmbed (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    Matrix (Fin r) (Fin s) M →ₗ[R] Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M where
  toFun T := Matrix.fromBlocks 0 T Tᵀ 0
  map_add' T₁ T₂ := by simp [Matrix.fromBlocks_add]
  map_smul' c T := by simp [Matrix.fromBlocks_smul]

/-- Explicit block formula for `pelTorusEmbed`. -/
@[scoped simp]
theorem pelTorusEmbed_apply (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ)
    (T : Matrix (Fin r) (Fin s) M) :
    pelTorusEmbed R M r s T = Matrix.fromBlocks 0 T Tᵀ 0 :=
  rfl

/-- Every matrix in the image of `pelTorusEmbed` belongs to `unitaryPelSubmodule`, and
`pelTorusEmbed` is injective. -/
theorem pelTorusEmbed_mem_and_inj (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (T : Matrix (Fin r) (Fin s) M) :
    pelTorusEmbed R M r s T ∈ unitaryPelSubmodule R M r s ∧
      Function.Injective (pelTorusEmbed R M r s) := by
  refine ⟨⟨⟨rfl, rfl⟩, Matrix.IsSymm.fromBlocks Matrix.isSymm_zero rfl Matrix.isSymm_zero⟩, ?_⟩
  intro T₁ T₂ h
  exact congrArg Matrix.toBlocks₁₂ h

/-- Every embedded matrix `pelTorusEmbed R M r s T` satisfies `IsSplitEndoLift`,
`IsPolarizedLift`, and bilinear pairing symmetry `IsPairSymm R`. -/
theorem pelTorusEmbed_predicates (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (T : Matrix (Fin r) (Fin s) M) :
    IsSplitEndoLift (pelTorusEmbed R M r s T) ∧
      IsPolarizedLift (pelTorusEmbed R M r s T) ∧
      IsPairSymm R (pelTorusEmbed R M r s T) := by
  have hmem := (pelTorusEmbed_mem_and_inj R M r s T).1
  exact ⟨hmem.1, hmem.2, (isPairSymm_iff_polarized R _).mpr hmem.2⟩

/-- Block-level characterization of `unitaryPelSubmodule`: vanishing diagonal blocks together with
off-diagonal transpose symmetry `toBlocks₂₁ Q = (toBlocks₁₂ Q)ᵀ`. -/
theorem mem_unitaryPel_iff_blocks (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :
    Q ∈ unitaryPelSubmodule R M r s ↔
      Q.toBlocks₁₁ = 0 ∧ Q.toBlocks₂₂ = 0 ∧ Q.toBlocks₂₁ = Q.toBlocks₁₂ᵀ := by
  change (Q ∈ splitEndoSubmodule R M r s ∧ Q ∈ polarizedSubmodule R M r s) ↔ _
  rw [mem_polarizedSubmodule_iff]
  change (Q.toBlocks₁₁ = 0 ∧ Q.toBlocks₂₂ = 0) ∧ IsPolarizedLift Q ↔ _
  rw [isPolarizedLift_blocks_iff]
  constructor
  · rintro ⟨⟨h11, h22⟩, ⟨_, _, h21⟩⟩
    exact ⟨h11, h22, h21⟩
  · rintro ⟨h11, h22, h21⟩
    refine ⟨⟨h11, h22⟩, ⟨?_, ?_, h21⟩⟩
    · rw [h11]
      exact Matrix.isSymm_zero
    · rw [h22]
      exact Matrix.isSymm_zero

/-- Reconstruction identity and range theorem: every `Q ∈ unitaryPelSubmodule R M r s` equals
`pelTorusEmbed R M r s Q.toBlocks₁₂`, so `LinearMap.range (pelTorusEmbed R M r s) =
unitaryPelSubmodule R M r s`. -/
theorem eq_pelTorusEmbed_and_range (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) :
    (∀ {Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M},
        Q ∈ unitaryPelSubmodule R M r s → pelTorusEmbed R M r s Q.toBlocks₁₂ = Q) ∧
      LinearMap.range (pelTorusEmbed R M r s) = unitaryPelSubmodule R M r s := by
  have hrec :
      ∀ {Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M},
        Q ∈ unitaryPelSubmodule R M r s → pelTorusEmbed R M r s Q.toBlocks₁₂ = Q := by
    intro Q hQ
    rcases (mem_unitaryPel_iff_blocks R M r s Q).mp hQ with ⟨h11, h22, h21⟩
    rw [pelTorusEmbed_apply]
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks Q]
    rw [h11, h22, h21]
  refine ⟨hrec, ?_⟩
  ext Q
  constructor
  · rintro ⟨T, rfl⟩
    exact (pelTorusEmbed_mem_and_inj R M r s T).1
  · intro hQ
    exact ⟨Q.toBlocks₁₂, hrec hQ⟩

/-- Explicit bilinear pairing expansion of a unitary PEL Serre–Tate matrix `pelTorusEmbed T` on
vectors `x, y : (Fin r ⊕ Fin s) → R` as a symmetrized sum over `Fin r × Fin s`. -/
theorem pelTorusEmbed_pair_eval (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ)
    (T : Matrix (Fin r) (Fin s) M) (x y : (Fin r ⊕ Fin s) → R) :
    Matrix.toLinearMap₂' R (pelTorusEmbed R M r s T) x y =
      ∑ i : Fin r, ∑ j : Fin s,
        (x (Sum.inl i) * y (Sum.inr j) + x (Sum.inr j) * y (Sum.inl i)) • T i j := by
  rw [Matrix.toLinearMap₂'_apply, pelTorusEmbed_apply]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, transpose_apply, smul_zero, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_smul, mul_smul, mul_smul]

/-- Main Unitary PEL Serre–Tate Cutout Equivalence (Hida, Sec. 6.3 & Sec. 8.1.2): canonical
`R`-linear isomorphism between `r × s` matrices over `M` and `unitaryPelSubmodule R M r s`. -/
def unitaryPelEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    Matrix (Fin r) (Fin s) M ≃ₗ[R] unitaryPelSubmodule R M r s where
  toFun T := ⟨pelTorusEmbed R M r s T, (pelTorusEmbed_mem_and_inj R M r s T).1⟩
  map_add' T₁ T₂ := Subtype.ext ((pelTorusEmbed R M r s).map_add T₁ T₂)
  map_smul' c T := Subtype.ext ((pelTorusEmbed R M r s).map_smul c T)
  invFun Q := Q.1.toBlocks₁₂
  left_inv _ := rfl
  right_inv Q := Subtype.ext ((eq_pelTorusEmbed_and_range R M r s).1 Q.2)

/-- Forward and inverse formulas for `unitaryPelEquiv`. -/
theorem unitaryPelEquiv_apply_symm (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (T : Matrix (Fin r) (Fin s) M) (Q : unitaryPelSubmodule R M r s) :
    (unitaryPelEquiv R M r s T).1 = Matrix.fromBlocks 0 T Tᵀ 0 ∧
      (unitaryPelEquiv R M r s).symm Q = Q.1.toBlocks₁₂ :=
  ⟨rfl, rfl⟩

/-- Intrinsic tensor-hom parameterization of the unitary PEL Serre–Tate deformation module:
`Hom_R((Fin r → R) ⊗_R (Fin s → R), M) ≃ₗ[R] unitaryPelSubmodule R M r s`. -/
def pelTensorEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    ((Fin r → R) ⊗[R] (Fin s → R) →ₗ[R] M) ≃ₗ[R] unitaryPelSubmodule R M r s :=
  (TensorProduct.lift.equiv (RingHom.id R) (Fin r → R) (Fin s → R) M).symm.trans
    ((LinearMap.toMatrix₂' R).trans (unitaryPelEquiv R M r s))

/-- Evaluating the inverse of `pelTensorEquiv` on pure basis tensors `e_i ⊗ e_j` extracts the
`(Sum.inl i, Sum.inr j)` entry of `Q`. -/
theorem pelTensorEquiv_symm_tmul (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (Q : unitaryPelSubmodule R M r s) (i : Fin r) (j : Fin s) :
    ((pelTensorEquiv R M r s).symm Q) (Pi.single i (1 : R) ⊗ₜ[R] Pi.single j (1 : R)) =
      Q.1 (Sum.inl i) (Sum.inr j) := by
  unfold pelTensorEquiv
  simp only [LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    TensorProduct.lift.equiv_apply]
  exact toLinearMap₂'_single_apply R Q.1.toBlocks₁₂ i j

/-- Covariant functorial pushforward of `(r + s) × (r + s)` Serre–Tate matrices along an
`R`-linear map `f : M →ₗ[R] N` (modeling change of Artinian local thickening). -/
def mapPelLinear (R : Type*) [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (r s : ℕ) (f : M →ₗ[R] N) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M →ₗ[R] Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) N :=
  f.mapMatrix

/-- Entrywise pushforward `mapPelLinear` commutes with `pelTorusEmbed`, preserves
`unitaryPelSubmodule`, and lifts unitary PEL matrices surjectively along surjective `f`. -/
theorem mapPelLinear_smoothness (R : Type*) [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (r s : ℕ) {f : M →ₗ[R] N}
    (hf : Function.Surjective f) (T : Matrix (Fin r) (Fin s) M)
    {Q' : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) N} (hQ' : Q' ∈ unitaryPelSubmodule R N r s) :
    mapPelLinear R r s f (pelTorusEmbed R M r s T) = pelTorusEmbed R N r s (T.map f) ∧
      ∃ Q ∈ unitaryPelSubmodule R M r s, mapPelLinear R r s f Q = Q' := by
  have hcomm :
      ∀ U : Matrix (Fin r) (Fin s) M,
        mapPelLinear R r s f (pelTorusEmbed R M r s U) = pelTorusEmbed R N r s (U.map f) := by
    intro U
    change (Matrix.fromBlocks 0 U Uᵀ 0).map f = Matrix.fromBlocks 0 (U.map f) (U.map f)ᵀ 0
    rw [Matrix.fromBlocks_map, Matrix.transpose_map]
    simp
  refine ⟨hcomm T, ?_⟩
  let U : Matrix (Fin r) (Fin s) M := Matrix.of fun i j => Classical.choose (hf (Q'.toBlocks₁₂ i j))
  refine ⟨pelTorusEmbed R M r s U, (pelTorusEmbed_mem_and_inj R M r s U).1, ?_⟩
  rw [hcomm U]
  have hU : U.map f = Q'.toBlocks₁₂ := Matrix.ext fun i j =>
    Classical.choose_spec (hf (Q'.toBlocks₁₂ i j))
  rw [hU]
  exact (eq_pelTorusEmbed_and_range R N r s).1 hQ'

/-- Explicit `R`-linear obstruction map extracting the three independent failure blocks
`(toBlocks₁₁ Q, toBlocks₂₂ Q, toBlocks₂₁ Q - (toBlocks₁₂ Q)ᵀ)` of unitary PEL liftability. -/
def pelObstructionMap (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M →ₗ[R]
      Matrix (Fin r) (Fin r) M × Matrix (Fin s) (Fin s) M × Matrix (Fin s) (Fin r) M where
  toFun Q := (Q.toBlocks₁₁, Q.toBlocks₂₂, Q.toBlocks₂₁ - Q.toBlocks₁₂ᵀ)
  map_add' Q₁ Q₂ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change
      Q₁.toBlocks₂₁ + Q₂.toBlocks₂₁ - (Q₁.toBlocks₁₂ + Q₂.toBlocks₁₂)ᵀ =
        Q₁.toBlocks₂₁ - Q₁.toBlocks₁₂ᵀ + (Q₂.toBlocks₂₁ - Q₂.toBlocks₁₂ᵀ)
    rw [Matrix.transpose_add]
    abel_nf
  map_smul' c Q := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change c • Q.toBlocks₂₁ - (c • Q.toBlocks₁₂)ᵀ = c • (Q.toBlocks₂₁ - Q.toBlocks₁₂ᵀ)
    rw [Matrix.transpose_smul, smul_sub]

/-- The kernel of `pelObstructionMap` is precisely `unitaryPelSubmodule`, and `pelObstructionMap`
is surjective over every commutative ring `R` and `R`-module `M`. -/
theorem ker_and_surj_pelObstruction (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) :
    LinearMap.ker (pelObstructionMap R M r s) = unitaryPelSubmodule R M r s ∧
      Function.Surjective (pelObstructionMap R M r s) := by
  constructor
  · ext Q
    rw [LinearMap.mem_ker, mem_unitaryPel_iff_blocks]
    change (Q.toBlocks₁₁, Q.toBlocks₂₂, Q.toBlocks₂₁ - Q.toBlocks₁₂ᵀ) = (0, 0, 0) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq, sub_eq_zero]
  · rintro ⟨A, D, E⟩
    refine ⟨Matrix.fromBlocks A 0 E D, ?_⟩
    change (A, D, E - (0 : Matrix (Fin r) (Fin s) M)ᵀ) = (A, D, E)
    rw [Matrix.transpose_zero, sub_zero]

/-- Canonical `R`-linear isomorphism identifying the normal obstruction quotient
`Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M ⧸ unitaryPelSubmodule R M r s` with
`Matrix (Fin r) (Fin r) M × Matrix (Fin s) (Fin s) M × Matrix (Fin s) (Fin r) M`. -/
noncomputable def pelNormalQuotEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) :
    (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M ⧸ unitaryPelSubmodule R M r s) ≃ₗ[R]
      Matrix (Fin r) (Fin r) M × Matrix (Fin s) (Fin s) M × Matrix (Fin s) (Fin r) M :=
  (Submodule.quotEquivOfEq _ _ (ker_and_surj_pelObstruction R M r s).1.symm).trans
    (LinearMap.quotKerEquivOfSurjective (pelObstructionMap R M r s)
      (ker_and_surj_pelObstruction R M r s).2)

/-- Evaluating `pelNormalQuotEquiv` on the class `[Q]` yields `pelObstructionMap` at `Q`. -/
theorem pelNormalQuotEquiv_mk (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (r s : ℕ)
    (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) M) :
    pelNormalQuotEquiv R M r s (Submodule.Quotient.mk Q) = pelObstructionMap R M r s Q :=
  rfl

/-- Exact vector-valued dimension formulas for `splitEndoSubmodule K V r s` and
`unitaryPelSubmodule K V r s` over a field `K`. -/
theorem finrank_pel_vec (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (r s : ℕ)
    [FiniteDimensional K (splitEndoSubmodule K V r s)]
    [FiniteDimensional K (unitaryPelSubmodule K V r s)] :
    Module.finrank K (splitEndoSubmodule K V r s) = 2 * r * s * Module.finrank K V ∧
      Module.finrank K (unitaryPelSubmodule K V r s) = r * s * Module.finrank K V := by
  have _ := ‹FiniteDimensional K (splitEndoSubmodule K V r s)›
  have _ := ‹FiniteDimensional K (unitaryPelSubmodule K V r s)›
  constructor
  · rw [← (splitEndoEquiv K V r s).finrank_eq, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_matrix]
    simp only [Fintype.card_fin]
    ring
  · rw [← (unitaryPelEquiv K V r s).finrank_eq, Module.finrank_matrix]
    simp only [Fintype.card_fin]

/-- Exact scalar dimension formulas `dim_K (splitEndoSubmodule K K r s) = 2 * r * s` and
`dim_K (unitaryPelSubmodule K K r s) = r * s` (Hida, Sec. 8.1.2). -/
theorem finrank_unitaryPel (K : Type*) [Field K] (r s : ℕ)
    [FiniteDimensional K (splitEndoSubmodule K K r s)]
    [FiniteDimensional K (unitaryPelSubmodule K K r s)] :
    Module.finrank K (splitEndoSubmodule K K r s) = 2 * r * s ∧
      Module.finrank K (unitaryPelSubmodule K K r s) = r * s := by
  have h := finrank_pel_vec K K r s
  rw [Module.finrank_self, mul_one, mul_one] at h
  exact h

/-- Exact dimension `r^2 + r * s + s^2` of the normal obstruction quotient
`Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K ⧸ unitaryPelSubmodule K K r s`. -/
theorem finrank_quotient_pel (K : Type*) [Field K] (r s : ℕ)
    [FiniteDimensional K
      (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K ⧸ unitaryPelSubmodule K K r s)] :
    Module.finrank K
        (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K ⧸ unitaryPelSubmodule K K r s) =
      r ^ 2 + r * s + s ^ 2 := by
  have _ :=
    ‹FiniteDimensional K (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K ⧸ unitaryPelSubmodule K K r s)›
  rw [(pelNormalQuotEquiv K K r s).finrank_eq, Module.finrank_prod, Module.finrank_prod]
  rw [Module.finrank_matrix, Module.finrank_matrix, Module.finrank_matrix, Module.finrank_self]
  simp only [Fintype.card_fin]
  ring

/-- Symmetric half-sum operator `Q ↦ 2⁻¹ • (Q + Qᵀ)` projecting onto polarized Serre–Tate
matrices when `2` is invertible. -/
def pelSymmProj (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (r s : ℕ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) V →ₗ[K] Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) V where
  toFun Q := (2 : K)⁻¹ • (Q + Qᵀ)
  map_add' Q₁ Q₂ := by
    rw [Matrix.transpose_add, ← smul_add]
    congr 1
    abel
  map_smul' c Q := by
    dsimp
    rw [← smul_add, smul_comm]

/-- Skew-symmetric half-difference operator `Q ↦ 2⁻¹ • (Q - Qᵀ)` projecting onto anti-polarized
Serre–Tate matrices when `2` is invertible. -/
def pelSkewProj (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (r s : ℕ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) V →ₗ[K] Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) V where
  toFun Q := (2 : K)⁻¹ • (Q - Qᵀ)
  map_add' Q₁ Q₂ := by
    rw [Matrix.transpose_add, ← smul_add]
    congr 1
    abel
  map_smul' c Q := by
    dsimp
    rw [← smul_sub, smul_comm]

/-- Characteristic-zero orthogonal projector identities for `pelSymmProj` and `pelSkewProj`:
partition of unity, idempotence, and mutual annihilation. -/
theorem pelSymm_skew_proj_laws (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (r s : ℕ) (Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) V) :
    pelSymmProj K V r s Q + pelSkewProj K V r s Q = Q ∧
      pelSymmProj K V r s (pelSymmProj K V r s Q) = pelSymmProj K V r s Q ∧
      pelSkewProj K V r s (pelSkewProj K V r s Q) = pelSkewProj K V r s Q ∧
      pelSymmProj K V r s (pelSkewProj K V r s Q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (2 : K)⁻¹ • (Q + Qᵀ) + (2 : K)⁻¹ • (Q - Qᵀ) = Q
    rw [← smul_add]
    have hsum : Q + Qᵀ + (Q - Qᵀ) = (2 : K) • Q := by
      rw [two_smul]
      abel
    rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · change (2 : K)⁻¹ • ((2 : K)⁻¹ • (Q + Qᵀ) + ((2 : K)⁻¹ • (Q + Qᵀ))ᵀ) = (2 : K)⁻¹ • (Q + Qᵀ)
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose]
    rw [add_comm Qᵀ Q, ← two_smul K ((2 : K)⁻¹ • (Q + Qᵀ)), smul_smul, smul_smul]
    congr 1
    rw [inv_mul_cancel₀ two_ne_zero, one_mul]
  · change (2 : K)⁻¹ • ((2 : K)⁻¹ • (Q - Qᵀ) - ((2 : K)⁻¹ • (Q - Qᵀ))ᵀ) = (2 : K)⁻¹ • (Q - Qᵀ)
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_sub]
    have hsub : Q - Qᵀ - (Qᵀ - Q) = (2 : K) • (Q - Qᵀ) := by
      rw [two_smul]
      abel
    rw [hsub, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
  · change (2 : K)⁻¹ • ((2 : K)⁻¹ • (Q - Qᵀ) + ((2 : K)⁻¹ • (Q - Qᵀ))ᵀ) = 0
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_add]
    have hzero : Q - Qᵀ + (Qᵀ - Q) = 0 := by abel
    rw [hzero, smul_zero, smul_zero]

/-- On `splitEndoSubmodule K V r s`, `pelSymmProj` projects onto `unitaryPelSubmodule K V r s` via
`pelTorusEmbed K V r s (2⁻¹ • (toBlocks₁₂ Q + (toBlocks₂₁ Q)ᵀ))`, while `pelSkewProj` preserves
`splitEndoSubmodule` and equals the skew-symmetric remainder `Q - pelSymmProj K V r s Q`. -/
theorem pelSymm_skew_splitEndo (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (r s : ℕ) {Q : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) V}
    (hQ : Q ∈ splitEndoSubmodule K V r s) :
    pelSymmProj K V r s Q ∈ unitaryPelSubmodule K V r s ∧
      pelSymmProj K V r s Q = pelTorusEmbed K V r s ((2 : K)⁻¹ • (Q.toBlocks₁₂ + Q.toBlocks₂₁ᵀ)) ∧
      pelSkewProj K V r s Q ∈ splitEndoSubmodule K V r s ∧
      (Q - pelSymmProj K V r s Q)ᵀ = -(Q - pelSymmProj K V r s Q) := by
  rcases hQ with ⟨h11, h22⟩
  have hblk : Q = Matrix.fromBlocks 0 Q.toBlocks₁₂ Q.toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Q]
    rw [h11, h22]
  have hsymm_eq :
      pelSymmProj K V r s Q =
        pelTorusEmbed K V r s ((2 : K)⁻¹ • (Q.toBlocks₁₂ + Q.toBlocks₂₁ᵀ)) := by
    change (2 : K)⁻¹ • (Q + Qᵀ) = _
    conv_lhs => rw [hblk]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_add, add_zero,
      Matrix.fromBlocks_smul, smul_zero, pelTorusEmbed_apply, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose]
    rw [add_comm Q.toBlocks₂₁ Q.toBlocks₁₂ᵀ]
  have hskew_split : pelSkewProj K V r s Q ∈ splitEndoSubmodule K V r s := by
    have hqt : Qᵀ ∈ splitEndoSubmodule K V r s := by
      rw [hblk]
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
      exact ⟨rfl, rfl⟩
    exact Submodule.smul_mem _ (2 : K)⁻¹ (Submodule.sub_mem _ ⟨h11, h22⟩ hqt)
  have hrem : Q - pelSymmProj K V r s Q = pelSkewProj K V r s Q :=
    sub_eq_of_eq_add' (pelSymm_skew_proj_laws K V r s Q).1.symm
  have hskew_anti : (Q - pelSymmProj K V r s Q)ᵀ = -(Q - pelSymmProj K V r s Q) := by
    rw [hrem]
    change ((2 : K)⁻¹ • (Q - Qᵀ))ᵀ = -((2 : K)⁻¹ • (Q - Qᵀ))
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
      neg_sub]
  exact ⟨hsymm_eq ▸ (pelTorusEmbed_mem_and_inj K V r s _).1, hsymm_eq, hskew_split, hskew_anti⟩

/-! ### 3. Universal Rank-`(r * s)` Formal-Torus Coordinate Ring and Contragredient Symmetry -/

/-- Universal Serre–Tate formal-torus coordinate `T_{i,j} = X_{(i,j)}` inside the `(r * s)`-variable
power series ring `MvPowerSeries (Fin r × Fin s) W`, representing `q_{i,j} - 1`. -/
noncomputable def pelCoordVar (W : Type*) [CommRing W] (r s : ℕ) (i : Fin r) (j : Fin s) :
    MvPowerSeries (Fin r × Fin s) W :=
  MvPowerSeries.X (i, j)

/-- Universal `r × s` Serre–Tate formal coordinate matrix `(T_{i,j})` over
`MvPowerSeries (Fin r × Fin s) W`. -/
noncomputable def universalPelMatrix (W : Type*) [CommRing W] (r s : ℕ) :
    Matrix (Fin r) (Fin s) (MvPowerSeries (Fin r × Fin s) W) :=
  Matrix.of fun i j => pelCoordVar W r s i j

/-- Universal `(r + s) × (r + s)` unitary PEL Serre–Tate block matrix over
`MvPowerSeries (Fin r × Fin s) W`. -/
noncomputable def universalPelBlock (W : Type*) [CommRing W] (r s : ℕ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) (MvPowerSeries (Fin r × Fin s) W) :=
  pelTorusEmbed W (MvPowerSeries (Fin r × Fin s) W) r s (universalPelMatrix W r s)

/-- Maximal augmentation ideal `ker(constantCoeff)` cutting out the origin (the split Barsotti–Tate
lift `T = 0`, i.e. `q = 1`) of the universal unitary PEL formal torus. -/
noncomputable def pelAugIdeal (W : Type*) [CommRing W] (r s : ℕ) :
    Ideal (MvPowerSeries (Fin r × Fin s) W) :=
  RingHom.ker MvPowerSeries.constantCoeff

/-- Linear Kodaira–Spencer cotangent functional extracting the degree-one coefficient of `T_{i,j}`
from a formal power series in `MvPowerSeries (Fin r × Fin s) W`. -/
noncomputable def pelTangentCoord (W : Type*) [CommRing W] (r s : ℕ) (i : Fin r) (j : Fin s) :
    MvPowerSeries (Fin r × Fin s) W →ₗ[W] W :=
  MvPowerSeries.coeff (Finsupp.single (i, j) 1)

/-- Every universal Serre–Tate coordinate `pelCoordVar W r s i j` has zero constant term and lies
in `pelAugIdeal W r s`. -/
theorem pelCoordVar_aug_props (W : Type*) [CommRing W] (r s : ℕ) (i : Fin r) (j : Fin s) :
    MvPowerSeries.constantCoeff (pelCoordVar W r s i j) = 0 ∧
      pelCoordVar W r s i j ∈ pelAugIdeal W r s :=
  ⟨MvPowerSeries.constantCoeff_X (i, j), MvPowerSeries.constantCoeff_X (i, j)⟩

/-- Over a nontrivial coefficient ring `W`, the `r * s` formal-torus coordinate variables
`pelCoordVar W r s i j` are pairwise distinct, and Kronecker-dual to `pelTangentCoord`. -/
theorem pelCoordVar_inj_and_dual (W : Type*) [CommRing W] [Nontrivial W] (r s : ℕ)
    (i i' : Fin r) (j j' : Fin s) :
    (pelCoordVar W r s i j = pelCoordVar W r s i' j' ↔ i = i' ∧ j = j') ∧
      pelTangentCoord W r s i j (pelCoordVar W r s i' j') =
        if i = i' ∧ j = j' then 1 else 0 := by
  unfold pelCoordVar pelTangentCoord
  refine ⟨?_, ?_⟩
  · rw [MvPowerSeries.X_inj, Prod.mk.injEq]
  · rw [MvPowerSeries.coeff_index_single_X]
    simp only [Prod.mk.injEq]

/-- The universal block matrix `universalPelBlock W r s` lies in `unitaryPelSubmodule` and reduces
modulo `pelAugIdeal` to the zero matrix (the split reference lift at the origin). -/
theorem universalPelBlock_props (W : Type*) [CommRing W] (r s : ℕ) :
    universalPelBlock W r s ∈
        unitaryPelSubmodule W (MvPowerSeries (Fin r × Fin s) W) r s ∧
      (universalPelBlock W r s).map MvPowerSeries.constantCoeff = 0 := by
  refine ⟨(pelTorusEmbed_mem_and_inj W (MvPowerSeries (Fin r × Fin s) W) r s
    (universalPelMatrix W r s)).1, ?_⟩
  ext k l
  cases k with
  | inl i =>
    cases l with
    | inl _ => exact @MvPowerSeries.constantCoeff_zero (Fin r × Fin s) W _
    | inr j' => exact (pelCoordVar_aug_props W r s i j').1
  | inr j =>
    cases l with
    | inl i' => exact (pelCoordVar_aug_props W r s i' j).1
    | inr _ => exact @MvPowerSeries.constantCoeff_zero (Fin r × Fin s) W _

/-- Over a local coefficient ring `W` (such as `W(k)` or `ℤ_p`), the universal unitary PEL
Serre–Tate deformation ring `MvPowerSeries (Fin r × Fin s) W` is a local ring. -/
theorem isLocalRing_pelCoordRing (W : Type*) [CommRing W] [IsLocalRing W] (r s : ℕ) :
    IsLocalRing (MvPowerSeries (Fin r × Fin s) W) :=
  inferInstance

/-- Multiplicative formal-torus group law `Ĝ_m(f, g) = f + g + f * g` in shifted Serre–Tate
coordinates `T = q - 1`. -/
noncomputable def torusGroupLaw {σ W : Type*} [CommRing W] (f g : MvPowerSeries σ W) :
    MvPowerSeries σ W :=
  f + g + f * g

/-- Formal-torus inversion `(1 + f)⁻¹ - 1` on `MvPowerSeries σ W` constructed via
`MvPowerSeries.invOfUnit`. -/
noncomputable def torusGroupInv {σ W : Type*} [CommRing W] (f : MvPowerSeries σ W) :
    MvPowerSeries σ W :=
  MvPowerSeries.invOfUnit (1 + f) 1 - 1

/-- Multiplicative 1-unit identity, associativity, commutativity, and two-sided identity `0` for
`torusGroupLaw`. -/
theorem torusGroupLaw_axioms {σ W : Type*} [CommRing W] (f g h : MvPowerSeries σ W) :
    (1 + f) * (1 + g) = 1 + torusGroupLaw f g ∧
      torusGroupLaw (torusGroupLaw f g) h = torusGroupLaw f (torusGroupLaw g h) ∧
      torusGroupLaw f g = torusGroupLaw g f ∧
      torusGroupLaw f 0 = f := by
  unfold torusGroupLaw
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Augmentation closure and formal-group inverse identities for `torusGroupLaw` and
`torusGroupInv` on `constantCoeff = 0` power series. -/
theorem torusGroupLaw_inv_props {σ W : Type*} [CommRing W] {f g : MvPowerSeries σ W}
    (hf : MvPowerSeries.constantCoeff f = 0) (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.constantCoeff (torusGroupLaw f g) = 0 ∧
      MvPowerSeries.constantCoeff (torusGroupInv f) = 0 ∧
      torusGroupLaw f (torusGroupInv f) = 0 ∧
      torusGroupLaw (torusGroupInv f) f = 0 := by
  have haug : MvPowerSeries.constantCoeff (torusGroupLaw f g) = 0 := by
    unfold torusGroupLaw
    rw [map_add, map_add, map_mul, hf, hg, mul_zero, add_zero, add_zero]
  have hinv_aug : MvPowerSeries.constantCoeff (torusGroupInv f) = 0 := by
    unfold torusGroupInv
    rw [map_sub, MvPowerSeries.constantCoeff_invOfUnit, MvPowerSeries.constantCoeff_one]
    simp only [inv_one, Units.val_one, sub_self]
  have hright : torusGroupLaw f (torusGroupInv f) = 0 := by
    have h1 : (1 + f) * (1 + torusGroupInv f) = 1 := by
      unfold torusGroupInv
      rw [add_sub_cancel]
      apply MvPowerSeries.mul_invOfUnit
      rw [map_add, MvPowerSeries.constantCoeff_one, hf, add_zero, Units.val_one]
    rw [(torusGroupLaw_axioms f (torusGroupInv f) 0).1] at h1
    exact add_left_cancel (h1.trans (add_zero 1).symm)
  have hleft : torusGroupLaw (torusGroupInv f) f = 0 := by
    rw [(torusGroupLaw_axioms (torusGroupInv f) f 0).2.2.1]
    exact hright
  exact ⟨haug, hinv_aug, hright, hleft⟩

private theorem coeff_single_mul_of_aug {σ W : Type*} [CommRing W] (s : σ)
    {f g : MvPowerSeries σ W} (hf : MvPowerSeries.constantCoeff f = 0)
    (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.coeff (Finsupp.single s 1) (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨u, v⟩ huv
  rw [Finset.mem_antidiagonal] at huv
  have hs : u s + v s = 1 := by
    have h := congrArg (fun d : σ →₀ ℕ => d s) huv
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using h
  rcases Nat.eq_zero_or_pos (u s) with hu0 | hupos
  · have hu : u = 0 := by
      ext t
      by_cases hts : t = s
      · rw [hts, hu0, Finsupp.zero_apply]
      · have ht : u t + v t = 0 := by
          have h := congrArg (fun d : σ →₀ ℕ => d t) huv
          simpa [hts] using h
        exact Nat.eq_zero_of_add_eq_zero_right ht
    rw [hu, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf, zero_mul]
  · have hv0 : v s = 0 := by omega
    have hv : v = 0 := by
      ext t
      by_cases hts : t = s
      · rw [hts, hv0, Finsupp.zero_apply]
      · have ht : u t + v t = 0 := by
          have h := congrArg (fun d : σ →₀ ℕ => d t) huv
          simpa [hts] using h
        exact Nat.eq_zero_of_add_eq_zero_left ht
    rw [hv, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg, mul_zero]

/-- Lie algebra linearization of the formal-torus group law and inverse: on series `f, g` in
`pelAugIdeal`, `pelTangentCoord` converts `torusGroupLaw` into addition and `torusGroupInv` into
negation. -/
theorem pelTangent_linearization (W : Type*) [CommRing W] (r s : ℕ) (i : Fin r) (j : Fin s)
    {f g : MvPowerSeries (Fin r × Fin s) W} (hf : MvPowerSeries.constantCoeff f = 0)
    (hg : MvPowerSeries.constantCoeff g = 0) :
    pelTangentCoord W r s i j (torusGroupLaw f g) =
        pelTangentCoord W r s i j f + pelTangentCoord W r s i j g ∧
      pelTangentCoord W r s i j (torusGroupInv f) = -pelTangentCoord W r s i j f := by
  have hadd :
      ∀ {u v : MvPowerSeries (Fin r × Fin s) W},
        MvPowerSeries.constantCoeff u = 0 →
          MvPowerSeries.constantCoeff v = 0 →
            pelTangentCoord W r s i j (torusGroupLaw u v) =
              pelTangentCoord W r s i j u + pelTangentCoord W r s i j v := by
    intro u v hu hv
    unfold pelTangentCoord torusGroupLaw
    rw [map_add, map_add, coeff_single_mul_of_aug (i, j) hu hv, add_zero]
  refine ⟨hadd hf hg, ?_⟩
  have hinv_props := torusGroupLaw_inv_props hf hf
  have hlin := hadd hf hinv_props.2.1
  rw [hinv_props.2.2.1, map_zero] at hlin
  exact eq_neg_of_add_eq_zero_right hlin.symm

/-- Entrywise formal-torus group law on `r × s` Serre–Tate formal coordinate matrices. -/
noncomputable def pelMatrixGroupLaw {σ W : Type*} [CommRing W] {r s : ℕ}
    (T₁ T₂ : Matrix (Fin r) (Fin s) (MvPowerSeries σ W)) :
    Matrix (Fin r) (Fin s) (MvPowerSeries σ W) :=
  Matrix.of fun i j => torusGroupLaw (T₁ i j) (T₂ i j)

/-- Associativity, commutativity, and identity `0` for `pelMatrixGroupLaw`. -/
theorem pelMatrixGroupLaw_props {σ W : Type*} [CommRing W] {r s : ℕ}
    (T₁ T₂ T₃ : Matrix (Fin r) (Fin s) (MvPowerSeries σ W)) :
    pelMatrixGroupLaw (pelMatrixGroupLaw T₁ T₂) T₃ =
        pelMatrixGroupLaw T₁ (pelMatrixGroupLaw T₂ T₃) ∧
      pelMatrixGroupLaw T₁ T₂ = pelMatrixGroupLaw T₂ T₁ ∧
      pelMatrixGroupLaw T₁ 0 = T₁ := by
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.ext fun i j => (torusGroupLaw_axioms (T₁ i j) (T₂ i j) (T₃ i j)).2.1
  · exact Matrix.ext fun i j => (torusGroupLaw_axioms (T₁ i j) (T₂ i j) (T₃ i j)).2.2.1
  · exact Matrix.ext fun i j => (torusGroupLaw_axioms (T₁ i j) 0 0).2.2.2

/-- Contragredient `W`-algebra isomorphism between the universal formal-torus coordinate rings of
signatures `(r, s)` and `(s, r)` induced by `Equiv.prodComm (Fin r) (Fin s)`. -/
noncomputable def contragredientAlgEquiv (W : Type*) [CommRing W] (r s : ℕ) :
    MvPowerSeries (Fin r × Fin s) W ≃ₐ[W] MvPowerSeries (Fin s × Fin r) W :=
  MvPowerSeries.renameEquiv W (Equiv.prodComm (Fin r) (Fin s))

/-- Underlying `MvPowerSeries.rename` formula, symmetry, and variable swap for
`contragredientAlgEquiv`. -/
theorem contragredient_coord_props (W : Type*) [CommRing W] (r s : ℕ)
    (f : MvPowerSeries (Fin r × Fin s) W) (i : Fin r) (j : Fin s) :
    contragredientAlgEquiv W r s f = MvPowerSeries.rename (Equiv.prodComm (Fin r) (Fin s)) f ∧
      (contragredientAlgEquiv W r s).symm = contragredientAlgEquiv W s r ∧
      contragredientAlgEquiv W r s (pelCoordVar W r s i j) = pelCoordVar W s r j i := by
  refine ⟨rfl, rfl, ?_⟩
  change MvPowerSeries.rename (Equiv.prodComm (Fin r) (Fin s)) (MvPowerSeries.X (i, j)) =
    MvPowerSeries.X (j, i)
  exact MvPowerSeries.rename_X (Equiv.prodComm (Fin r) (Fin s)) (i, j)

/-- Contragredient signature duality intertwines `universalPelMatrix W r s` with
`(universalPelMatrix W s r)ᵀ`, intertwines `universalPelBlock W r s` under `Equiv.sumComm`
reindexing with `universalPelBlock W s r`, and preserves `torusGroupLaw`. -/
theorem contragredient_intertwine (W : Type*) [CommRing W] (r s : ℕ)
    (f g : MvPowerSeries (Fin r × Fin s) W) :
    (universalPelMatrix W r s).map (contragredientAlgEquiv W r s) = (universalPelMatrix W s r)ᵀ ∧
      ((universalPelBlock W r s).map (contragredientAlgEquiv W r s)).reindex
          (Equiv.sumComm (Fin r) (Fin s)) (Equiv.sumComm (Fin r) (Fin s)) =
        universalPelBlock W s r ∧
      contragredientAlgEquiv W r s (torusGroupLaw f g) =
        torusGroupLaw (contragredientAlgEquiv W r s f) (contragredientAlgEquiv W r s g) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.ext fun i j => (contragredient_coord_props W r s 0 i j).2.2
  · refine Matrix.ext fun k l => ?_
    cases k with
    | inl j =>
      cases l with
      | inl _ => exact map_zero (contragredientAlgEquiv W r s)
      | inr i' => exact (contragredient_coord_props W r s 0 i' j).2.2
    | inr i =>
      cases l with
      | inl j' => exact (contragredient_coord_props W r s 0 i j').2.2
      | inr _ => exact map_zero (contragredientAlgEquiv W r s)
  · unfold torusGroupLaw
    rw [map_add, map_add, map_mul]

open scoped MvPowerSeries.WithPiTopology in
/-- Equipped with the product topology on coefficients (`MvPowerSeries.WithPiTopology`),
`contragredientAlgEquiv W r s` is continuous in both directions for any topological ring `W`. -/
theorem continuous_contragredient (W : Type*) [CommRing W] [TopologicalSpace W] (r s : ℕ) :
    Continuous (contragredientAlgEquiv W r s) ∧
      Continuous (contragredientAlgEquiv W r s).symm := by
  have hcont : ∀ a b : ℕ, Continuous (contragredientAlgEquiv W a b) := by
    intro a b
    refine continuous_pi fun d => ?_
    let e : (Fin a × Fin b) ↪ (Fin b × Fin a) := (Equiv.prodComm (Fin a) (Fin b)).toEmbedding
    let eInv : (Fin b × Fin a) ↪ (Fin a × Fin b) := (Equiv.prodComm (Fin b) (Fin a)).toEmbedding
    have hd : Finsupp.embDomain e (Finsupp.embDomain eInv d) = d := by
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
      have hcomp : (e : Fin a × Fin b → Fin b × Fin a) ∘ eInv = id := by
        funext p
        cases p
        rfl
      rw [hcomp, Finsupp.mapDomain_id]
    have hfun :
        (fun f : MvPowerSeries (Fin a × Fin b) W => (contragredientAlgEquiv W a b f) d) =
          MvPowerSeries.coeff (Finsupp.embDomain eInv d) := by
      ext f
      change MvPowerSeries.coeff d (MvPowerSeries.rename e f) = _
      conv_lhs => rw [← hd]
      exact MvPowerSeries.coeff_embDomain_rename e f (Finsupp.embDomain eInv d)
    rw [hfun]
    exact MvPowerSeries.WithPiTopology.continuous_coeff W (Finsupp.embDomain eInv d)
  exact ⟨hcont r s, hcont s r⟩

/-! ### 4. Canonical Ground Configurations and Sharpness Counterexamples -/

/-- Ground configuration I: equal-rank canonical unitary PEL signature `(r, s) = (2, 2)` at split
prime `p = 3`. -/
def sigTwoTwoAtThree : UnitarySignature := ⟨2, 2, 3⟩

/-- Ground configuration II: unequal-rank canonical unitary PEL signature `(r, s) = (2, 3)` at
split prime `p = 5`. -/
def sigTwoThreeAtFive : UnitarySignature := ⟨2, 3, 5⟩

/-- Non-degenerate `2 × 2` ground Serre–Tate coordinate matrix over `ℚ` for signature `(2, 2)`. -/
def groundPelMatTwoTwo : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j => ((i.val + 1 : ℕ) : ℚ) + 2 * ((j.val + 1 : ℕ) : ℚ)

/-- Ground `4 × 4` unitary PEL Serre–Tate block matrix over `ℚ` for signature `(2, 2)`. -/
def groundPelBlockTwoTwo : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  pelTorusEmbed ℚ ℚ 2 2 groundPelMatTwoTwo

/-- Non-zero `2 × 3` ground Serre–Tate coordinate matrix over `ℚ` for signature `(2, 3)`. -/
def groundPelMatTwoThree : Matrix (Fin 2) (Fin 3) ℚ :=
  Matrix.of fun i j => ((i.val + 1 : ℕ) : ℚ) + 3 * ((j.val + 1 : ℕ) : ℚ)

/-- Ground `5 × 5` unitary PEL Serre–Tate block matrix over `ℚ` for signature `(2, 3)`. -/
def groundPelBlockTwoThree : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℚ :=
  pelTorusEmbed ℚ ℚ 2 3 groundPelMatTwoThree

/-- Explicit field values and canonical admissibility of `sigTwoTwoAtThree`. -/
theorem sigTwoTwoAtThree_props :
    sigTwoTwoAtThree.r = 2 ∧
      sigTwoTwoAtThree.s = 2 ∧
      sigTwoTwoAtThree.p = 3 ∧
      IsCanonicalSig sigTwoTwoAtThree :=
  ⟨rfl, rfl, rfl, ⟨le_rfl, le_rfl, le_rfl, by decide⟩⟩

/-- Exact rank invariants and codimension `12` for `sigTwoTwoAtThree`. -/
theorem sigTwoTwoAtThree_ranks :
    abelianDim sigTwoTwoAtThree = 4 ∧
      pelTorusRank sigTwoTwoAtThree = 4 ∧
      splitEndoRank sigTwoTwoAtThree = 8 ∧
      pelCodim sigTwoTwoAtThree = 12 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit field values and canonical admissibility of `sigTwoThreeAtFive`. -/
theorem sigTwoThreeAtFive_props :
    sigTwoThreeAtFive.r = 2 ∧
      sigTwoThreeAtFive.s = 3 ∧
      sigTwoThreeAtFive.p = 5 ∧
      IsCanonicalSig sigTwoThreeAtFive :=
  ⟨rfl, rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Exact rank invariants and codimension `19` for `sigTwoThreeAtFive`. -/
theorem sigTwoThreeAtFive_ranks :
    abelianDim sigTwoThreeAtFive = 5 ∧
      pelTorusRank sigTwoThreeAtFive = 6 ∧
      splitEndoRank sigTwoThreeAtFive = 12 ∧
      pelCodim sigTwoThreeAtFive = 19 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Ambient Serre–Tate torus ranks (`16` and `25`) and pairwise distinctness of the two ground
canonical unitary PEL signatures. -/
theorem ground_sigs_distinct :
    ambientTorusRank sigTwoTwoAtThree = 16 ∧
      ambientTorusRank sigTwoThreeAtFive = 25 ∧
      sigTwoTwoAtThree ≠ sigTwoThreeAtFive ∧
      pelTorusRank sigTwoTwoAtThree ≠ pelTorusRank sigTwoThreeAtFive := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h
    have hs := congrArg UnitarySignature.s h
    norm_num [sigTwoTwoAtThree, sigTwoThreeAtFive] at hs
  · norm_num [pelTorusRank, sigTwoTwoAtThree, sigTwoThreeAtFive]

/-- Ground `(2, 2)` and `(2, 3)` Serre–Tate block matrices: certified PEL membership and explicit
off-diagonal evaluations over `ℚ`. -/
theorem groundPelBlocks_props :
    groundPelBlockTwoTwo ∈ unitaryPelSubmodule ℚ ℚ 2 2 ∧
      groundPelMatTwoTwo 0 0 = 3 ∧
      groundPelBlockTwoThree ∈ unitaryPelSubmodule ℚ ℚ 2 3 ∧
      groundPelMatTwoThree 0 2 = 10 := by
  refine ⟨(pelTorusEmbed_mem_and_inj ℚ ℚ 2 2 groundPelMatTwoTwo).1, ?_,
    (pelTorusEmbed_mem_and_inj ℚ ℚ 2 3 groundPelMatTwoThree).1, ?_⟩
  · norm_num [groundPelMatTwoTwo]
  · norm_num [groundPelMatTwoThree]

/-- Non-vanishing of both ground unitary PEL Serre–Tate block matrices over `ℚ`. -/
theorem groundPelBlocks_ne_zero :
    groundPelBlockTwoTwo ≠ 0 ∧ groundPelBlockTwoThree ≠ 0 := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 0)
    norm_num [groundPelBlockTwoTwo, groundPelMatTwoTwo] at h00
  · intro h
    have h02 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 2)
    norm_num [groundPelBlockTwoThree, groundPelMatTwoThree] at h02

/-- Sharpness obstruction matrix I on `(r, s) = (2, 2)`: symmetric upper-left diagonal block
`Matrix.fromBlocks 1 0 0 0` lifting the polarization while obstructing the split CM action. -/
def diagObstruction : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks 1 0 0 0

/-- Positive characterization of `diagObstruction`: it belongs to `polarizedSubmodule ℚ ℚ 2 2` and
has `toBlocks₁₁ = 1` and `toBlocks₁₂ = 0`. -/
theorem diagObstruction_polarized :
    diagObstruction ∈ polarizedSubmodule ℚ ℚ 2 2 ∧
      diagObstruction.toBlocks₁₁ = 1 ∧
      diagObstruction.toBlocks₁₂ = 0 := by
  refine ⟨?_, rfl, rfl⟩
  exact Matrix.IsSymm.fromBlocks Matrix.isSymm_one Matrix.transpose_zero Matrix.isSymm_zero

/-- Sharpness counterexample I: `diagObstruction` fails `splitEndoSubmodule`, fails
`unitaryPelSubmodule`, and violates Serre–Tate CM endomorphism adjointness on `(2, 2)`. -/
theorem diagObstruction_not_pel :
    diagObstruction ∉ splitEndoSubmodule ℚ ℚ 2 2 ∧
      diagObstruction ∉ unitaryPelSubmodule ℚ ℚ 2 2 ∧
      ¬ IsEndoAdjoint ℚ diagObstruction := by
  have hnot_split : diagObstruction ∉ splitEndoSubmodule ℚ ℚ 2 2 := by
    intro h
    have h00 := congr_fun (congr_fun h.1 0) 0
    norm_num [diagObstruction] at h00
  refine ⟨hnot_split, ?_, ?_⟩
  · intro hpel
    exact hnot_split hpel.1
  · rw [isEndoAdjoint_iff_splitLift]
    exact hnot_split

/-- Sharpness obstruction matrix II on `(r, s) = (2, 3)`: asymmetric off-diagonal block matrix
`Matrix.fromBlocks 0 groundPelMatTwoThree 0 0` lifting the split CM action while obstructing the
polarization. -/
def offDiagObstruction : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℚ :=
  Matrix.fromBlocks 0 groundPelMatTwoThree 0 0

/-- Positive characterization of `offDiagObstruction`: it belongs to `splitEndoSubmodule ℚ ℚ 2 3`,
satisfies `IsEndoAdjoint ℚ`, and has upper-right block `groundPelMatTwoThree`. -/
theorem offDiagObstruction_split :
    offDiagObstruction ∈ splitEndoSubmodule ℚ ℚ 2 3 ∧
      IsEndoAdjoint ℚ offDiagObstruction ∧
      offDiagObstruction.toBlocks₁₂ = groundPelMatTwoThree := by
  have hsplit : offDiagObstruction ∈ splitEndoSubmodule ℚ ℚ 2 3 := ⟨rfl, rfl⟩
  exact ⟨hsplit, (isEndoAdjoint_iff_splitLift ℚ offDiagObstruction).mpr hsplit, rfl⟩

/-- Sharpness counterexample II: `offDiagObstruction` fails `polarizedSubmodule`, fails
`unitaryPelSubmodule`, and violates Serre–Tate bilinear symmetry on `(2, 3)`. -/
theorem offDiagObstruction_not_pel :
    offDiagObstruction ∉ polarizedSubmodule ℚ ℚ 2 3 ∧
      offDiagObstruction ∉ unitaryPelSubmodule ℚ ℚ 2 3 ∧
      ¬ IsPairSymm ℚ offDiagObstruction := by
  have hnot_pol : offDiagObstruction ∉ polarizedSubmodule ℚ ℚ 2 3 := by
    intro hsymm
    have hblk := (isPolarizedLift_blocks_iff offDiagObstruction).mp hsymm
    have h00 := congr_fun (congr_fun hblk.2.2 0) 0
    norm_num [offDiagObstruction, groundPelMatTwoThree] at h00
  refine ⟨hnot_pol, ?_, ?_⟩
  · intro hpel
    exact hnot_pol hpel.2
  · rw [isPairSymm_iff_polarized]
    exact hnot_pol

/-- Degree-two bilinear multi-index `e_{(0,0)} + e_{(0,1)}` on `Fin 2 × Fin 2` witnessing the
multiplicative cross-term of the Serre–Tate formal torus. -/
noncomputable def crossTermDegree : (Fin 2 × Fin 2) →₀ ℕ :=
  Finsupp.single ((0 : Fin 2), (0 : Fin 2)) 1 + Finsupp.single ((0 : Fin 2), (1 : Fin 2)) 1

/-- Positive evaluation of `crossTermDegree` at the two distinct indices `(0, 0)` and `(0, 1)`. -/
theorem crossTermDegree_eval :
    crossTermDegree (0, 0) = 1 ∧ crossTermDegree (0, 1) = 1 := by
  unfold crossTermDegree
  exact ⟨by simp, by simp⟩

/-- Exact degree-two coefficient comparison on `MvPowerSeries (Fin 2 × Fin 2) ℚ`: the multiplicative
group law `torusGroupLaw` has cross-term coefficient `1` at `crossTermDegree`, whereas the additive
formal group law has coefficient `0`. -/
theorem coeff_torusGroupLaw_cross :
    MvPowerSeries.coeff crossTermDegree
        (torusGroupLaw (pelCoordVar ℚ 2 2 0 0) (pelCoordVar ℚ 2 2 0 1)) = 1 ∧
      MvPowerSeries.coeff crossTermDegree
        (pelCoordVar ℚ 2 2 0 0 + pelCoordVar ℚ 2 2 0 1) = 0 := by
  have hlin0 : MvPowerSeries.coeff crossTermDegree (pelCoordVar ℚ 2 2 0 0) = 0 := by
    unfold pelCoordVar
    rw [MvPowerSeries.coeff_X, ite_eq_right_iff]
    intro h
    have h01 := congrArg (fun d : (Fin 2 × Fin 2) →₀ ℕ => d (0, 1)) h
    rw [crossTermDegree_eval.2] at h01
    simp at h01
  have hlin1 : MvPowerSeries.coeff crossTermDegree (pelCoordVar ℚ 2 2 0 1) = 0 := by
    unfold pelCoordVar
    rw [MvPowerSeries.coeff_X, ite_eq_right_iff]
    intro h
    have h00 := congrArg (fun d : (Fin 2 × Fin 2) →₀ ℕ => d (0, 0)) h
    rw [crossTermDegree_eval.1] at h00
    simp at h00
  have hadd :
      MvPowerSeries.coeff crossTermDegree (pelCoordVar ℚ 2 2 0 0 + pelCoordVar ℚ 2 2 0 1) = 0 := by
    rw [map_add, hlin0, hlin1, add_zero]
  refine ⟨?_, hadd⟩
  unfold torusGroupLaw
  rw [map_add, hadd, zero_add]
  unfold pelCoordVar
  rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul]
  exact MvPowerSeries.coeff_monomial_same crossTermDegree 1

/-- Sharpness counterexample III: on `MvPowerSeries (Fin 2 × Fin 2) ℚ`, the formal-torus group law
`torusGroupLaw` on `T_{0,0}` and `T_{0,1}` is genuinely non-linear (`≠ T_{0,0} + T_{0,1}`). -/
theorem torusGroupLaw_ne_add_two :
    torusGroupLaw (pelCoordVar ℚ 2 2 0 0) (pelCoordVar ℚ 2 2 0 1) ≠
      pelCoordVar ℚ 2 2 0 0 + pelCoordVar ℚ 2 2 0 1 := by
  intro heq
  have h := congrArg (MvPowerSeries.coeff crossTermDegree) heq
  rw [coeff_torusGroupLaw_cross.1, coeff_torusGroupLaw_cross.2] at h
  exact one_ne_zero h

end AlgebraicGeometry.AbelianVarieties.UnitarySignatureTorus
