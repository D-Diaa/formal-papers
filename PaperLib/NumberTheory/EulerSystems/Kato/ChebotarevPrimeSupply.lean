/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.LocallyConstant.Basic
public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

import Mathlib.Algebra.Group.Commutator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Big-Image Complex Conjugation, Sah Injectivity, and Chebotarev Kolyvagin Prime Supply

This module establishes the Galois-theoretic and Chebotarev density foundations for Kolyvagin–Rubin
Euler system descent on a rank-$2$ $\mathcal{O}$-lattice $T$ over a commutative ring $\mathcal{O}$
with odd residue characteristic (V. A. Kolyvagin 1990; K. Rubin, *Euler Systems*, 2000, Ch. V §5.2;
K. Kato, *Astérisque* **295**, 2004, §13; B. Mazur and K. Rubin, *Kolyvagin Systems*, Mem. AMS
**799**, 2004, §3.6):

1. **Complex conjugation eigenvalues $\{+1, -1\}$**:
   * Explicit $2 \times 2$ Cayley–Hamilton (`cayleyHamilton_fin_two`) shows every odd involution
     (`c ^ 2 = 1`, `det (ρ c) = -1`, including `AlgebraicClosure.IsArchimedeanConj` on
     `IsTotallyOddRep`) has `trace (ρ c) = 0`, `charpoly (ρ c) = (X - 1) * (X + 1)`, and
     complementary orthogonal idempotents splitting $O^2 = T^+ \oplus T^-$ whenever
     `IsUnit (2 : O)`.
2. **Mod-$\varpi^n$ Kummer dual and big-image Sah injectivity**:
   * Constructs the Cartier/Kummer dual representation `dualTwistRep ρ χ` ($g \mapsto \chi(g)
     (\rho(g)^{-1})^\top$) with $G$-equivariant dot-product pairing into $R(1)$, and defines
     `Cocycle1`, `Coboundary1`, and `Cohom1` ($H^1(G, R^2)$).
   * Under `IsUnit (2 : R)` and big image $\mathrm{SL}_2(R) \subseteq \rho(\ker \chi)$, proves Sah
     restriction injectivity onto $K = \ker\rho \cap \ker\chi$ for both $T$ and $T^*(1)$,
     Weyl-conjugate coordinate extraction, and 3-point affine simultaneous non-vanishing at a
     transvection element $\gamma = h \tau \in \ker \chi$ (`exists_bigImage_kolyvagin_element`).
3. **Chebotarev Kolyvagin prime supply over $\mathbb{Q}$**:
   * Combining Krull local constancy (`IsLocallyConstant`) with
     `NumberField.Chebotarev.infinite_frobeniusPrimeSet` yields infinitely many rational primes
     $\ell \equiv 1 \pmod{p^n}$ (avoiding any finite bad set $S$) with
     $\mathrm{Tr}(\rho(\mathrm{Frob}_\ell)) = 1 + \ell$, $\det(\rho(\mathrm{Frob}_\ell)) = \ell$
     in $O / (\varpi^n)$, and simultaneous non-vanishing (preserving exact $\varpi$-order) of both
     localizations `(c₁ Frob_ℓ) 1` and `(c₂ Frob_ℓ) 0` (`chebotarev_kolyvagin_primes_infinite`,
     `exists_chebotarev_kolyvagin_prime_avoiding`), together with a characteristic-$2$ sharpness
     obstruction (`not_sah_injective_char_two`).

## References

* V. A. Kolyvagin, *Euler systems*, The Grothendieck Festschrift, Vol. II, Progr. Math. **87**,
  Birkhäuser (1990), 435–483.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Ch. V (§5.2, Lemma 5.2.3).
* B. Mazur and K. Rubin, *Kolyvagin Systems*, Mem. Amer. Math. Soc. **168**, no. 799 (2004),
  §3.6 (Proposition 3.6.1).
-/

public section
noncomputable section

open IsDedekindDomain Matrix Matrix.GeneralLinearGroup NumberField Polynomial Submodule
open scoped BigOperators commutatorElement MatrixGroups NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ChebotarevPrimeSupply

/-! ### 1. Complex Conjugation Eigenvalues $\{+1, -1\}$ and Mod-$\varpi^n$ Kummer Duality -/

section ComplexConjugationAndKummerDual

/-- Explicit $2 \times 2$ Cayley–Hamilton identity $A^2 - \mathrm{tr}(A) A + \det(A) I = 0$ over
any commutative ring `O`. -/
theorem cayleyHamilton_fin_two {O : Type*} [CommRing O] (A : Matrix (Fin 2) (Fin 2) O) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) O) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two, Fin.sum_univ_two] <;> ring

/-- Every odd involution `c` (`c ^ 2 = 1`, `det (ρ c) = -1`) in `ρ : G →* GL (Fin 2) O` has zero
trace unconditionally over any commutative ring `O`. -/
theorem odd_involution_trace_eq_zero {G O : Type*} [Monoid G] [CommRing O]
    (ρ : G →* GL (Fin 2) O) {c : G} (hc : c ^ 2 = 1)
    (hdet : ((ρ c : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O).det = -1) :
    ((ρ c : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O).trace = 0 := by
  set A : Matrix (Fin 2) (Fin 2) O := (ρ c).val
  have hsq : A * A = 1 :=
    congrArg Units.val (by rw [← map_mul, ← sq, hc, map_one] : ρ c * ρ c = 1)
  have hch := cayleyHamilton_fin_two A
  rw [hsq, hdet, neg_one_smul] at hch
  have htrA : A.trace • A = 0 :=
    neg_eq_zero.mp (by rw [show (1 : Matrix (Fin 2) (Fin 2) O) - A.trace • A + -1 =
      -(A.trace • A) by abel] at hch; exact hch)
  have htr1 : A.trace • (1 : Matrix (Fin 2) (Fin 2) O) = 0 := by
    calc A.trace • (1 : Matrix (Fin 2) (Fin 2) O)
        = A.trace • (A * (ρ c)⁻¹.val) := by rw [Units.mul_inv]
      _ = (A.trace • A) * (ρ c)⁻¹.val := by rw [Matrix.smul_mul]
      _ = 0 := by rw [htrA, Matrix.zero_mul]
  simpa using congrFun (congrFun htr1 0) 0

/-- The characteristic polynomial of an odd involution `ρ c` is `(X - 1) * (X + 1)`. -/
theorem odd_involution_charpoly {G O : Type*} [Monoid G] [CommRing O]
    (ρ : G →* GL (Fin 2) O) {c : G} (hc : c ^ 2 = 1)
    (hdet : ((ρ c : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O).det = -1) :
    ((ρ c : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) := by
  nontriviality O
  rw [Matrix.charpoly_fin_two, odd_involution_trace_eq_zero ρ hc hdet, hdet]
  simp only [map_zero, zero_mul, sub_zero, map_neg, map_one]
  ring

/-- When `2` is a unit in `O`, an odd involution `ρ c` splits `O²` via complementary orthogonal
idempotents `e₊, e₋` into its `+1`- and `-1`-eigenspaces, both nontrivial when `Nontrivial O`. -/
theorem odd_involution_eigenspace_decomp {G O : Type*} [Monoid G] [CommRing O]
    (ρ : G →* GL (Fin 2) O) {c : G} (hc : c ^ 2 = 1)
    (hdet : ((ρ c : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O).det = -1)
    (h2 : IsUnit (2 : O)) :
    let A : Matrix (Fin 2) (Fin 2) O := (ρ c).val
    let u2 : O := ↑(h2.unit⁻¹)
    let ePlus : Matrix (Fin 2) (Fin 2) O := u2 • (1 + A)
    let eMinus : Matrix (Fin 2) (Fin 2) O := u2 • (1 - A)
    ePlus + eMinus = 1 ∧ ePlus * ePlus = ePlus ∧ eMinus * eMinus = eMinus ∧
      ePlus * eMinus = 0 ∧
      (∀ v : Fin 2 → O, A *ᵥ (ePlus *ᵥ v) = ePlus *ᵥ v) ∧
      (∀ v : Fin 2 → O, A *ᵥ (eMinus *ᵥ v) = -(eMinus *ᵥ v)) ∧
      (Nontrivial O → (∃ v : Fin 2 → O, v ≠ 0 ∧ A *ᵥ v = v) ∧
        (∃ v : Fin 2 → O, v ≠ 0 ∧ A *ᵥ v = -v)) := by
  intro A u2 ePlus eMinus
  have hu2 : u2 * 2 = 1 := by exact_mod_cast h2.unit.inv_mul
  have h2u : (2 : O) * u2 = 1 := mul_comm u2 2 ▸ hu2
  have hsq : A * A = 1 := congrArg Units.val (by rw [← map_mul, ← sq, hc, map_one] : ρ c * ρ c = 1)
  have hsum : ePlus + eMinus = 1 := by
    dsimp only [ePlus, eMinus]
    rw [← smul_add, show (1 + A) + (1 - A) = (2 : O) • (1 : Matrix (Fin 2) (Fin 2) O) by
      rw [two_smul]; abel, smul_smul, hu2, one_smul]
  have hA_plus : A * ePlus = ePlus := by
    dsimp only [ePlus]; rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hsq, add_comm]
  have hA_minus : A * eMinus = -eMinus := by
    dsimp only [eMinus]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hsq, ← smul_neg, neg_sub]
  have hp_idem : ePlus * ePlus = ePlus := by
    dsimp only [ePlus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq]
    rw [show (1 : Matrix (Fin 2) (Fin 2) O) + A + (A + 1) = (2 : O) • (1 + A) by
        rw [two_smul]; abel, smul_smul, mul_assoc, mul_comm u2 2, h2u, mul_one]
  have hm_idem : eMinus * eMinus = eMinus := by
    dsimp only [eMinus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]
    rw [show (1 : Matrix (Fin 2) (Fin 2) O) - A - (A - 1) = (2 : O) • (1 - A) by
        rw [two_smul]; abel, smul_smul, mul_assoc, mul_comm u2 2, h2u, mul_one]
  have horth : ePlus * eMinus = 0 := by
    dsimp only [ePlus, eMinus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]
    rw [show (1 : Matrix (Fin 2) (Fin 2) O) + A - (A + 1) = 0 by abel, smul_zero]
  refine ⟨hsum, hp_idem, hm_idem, horth,
    fun v ↦ by rw [Matrix.mulVec_mulVec, hA_plus],
    fun v ↦ by rw [Matrix.mulVec_mulVec, hA_minus, Matrix.neg_mulVec], fun _ ↦ ?_⟩
  have h1ne : (1 : O) ≠ -1 := fun h ↦ h2.ne_zero (by linear_combination h)
  have hA_ne_neg1 : A ≠ -1 := fun h ↦ h1ne (by
    have hd := congrArg Matrix.det h
    rw [hdet, show (-1 : Matrix (Fin 2) (Fin 2) O) = (-1 : O) • 1 from by simp,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one] at hd
    linear_combination -hd)
  have hA_ne_1 : A ≠ 1 := fun h ↦ h1ne (by
    have hd := congrArg Matrix.det h; rw [hdet, Matrix.det_one] at hd; exact hd.symm)
  have hne_mat : ∀ {B : Matrix (Fin 2) (Fin 2) O}, B ≠ 0 → ∃ v : Fin 2 → O, B *ᵥ v ≠ 0 := by
    intro B hB; by_contra! hall; apply hB; ext i j
    simpa [Matrix.mulVec_single, Matrix.col_apply] using congrFun (hall (Pi.single j 1)) i
  have hp_ne : ePlus ≠ 0 := fun h ↦ hA_ne_neg1 (by
    have h1 : (2 : O) • ePlus = 0 := by rw [h, smul_zero]
    dsimp only [ePlus] at h1; rw [smul_smul, h2u, one_smul] at h1
    exact eq_neg_of_add_eq_zero_right h1)
  have hm_ne : eMinus ≠ 0 := fun h ↦ hA_ne_1 (by
    have h1 : (2 : O) • eMinus = 0 := by rw [h, smul_zero]
    dsimp only [eMinus] at h1; rw [smul_smul, h2u, one_smul] at h1
    exact (sub_eq_zero.mp h1).symm)
  obtain ⟨vp, hvp⟩ := hne_mat hp_ne
  obtain ⟨vm, hvm⟩ := hne_mat hm_ne
  exact ⟨⟨ePlus *ᵥ vp, hvp, by rw [Matrix.mulVec_mulVec, hA_plus]⟩,
    ⟨eMinus *ᵥ vm, hvm, by rw [Matrix.mulVec_mulVec, hA_minus, Matrix.neg_mulVec]⟩⟩

/-- Specialization of the `{+1, -1}` eigenvalue decomposition to
`AlgebraicClosure.IsArchimedeanConj` and `Matrix.GeneralLinearGroup.IsTotallyOddRep`. -/
theorem archimedeanConj_totallyOdd_eigenvalues {I O : Type*} [CommRing O] [Nontrivial O]
    (c : I → (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (v₀ : I)
    (hc : AlgebraicClosure.IsArchimedeanConj (c v₀))
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) O)
    (hodd : IsTotallyOddRep c ρ) (h2 : IsUnit (2 : O)) :
    ((ρ (c v₀) : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O).trace = 0 ∧
      ((ρ (c v₀) : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + 1) ∧
      (∃ v : Fin 2 → O, v ≠ 0 ∧
        ((ρ (c v₀) : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O) *ᵥ v = v) ∧
      (∃ v : Fin 2 → O, v ≠ 0 ∧
        ((ρ (c v₀) : GL (Fin 2) O) : Matrix (Fin 2) (Fin 2) O) *ᵥ v = -v) :=
  ⟨odd_involution_trace_eq_zero ρ hc.sq_eq_one (hodd v₀),
    odd_involution_charpoly ρ hc.sq_eq_one (hodd v₀),
    (odd_involution_eigenspace_decomp ρ hc.sq_eq_one (hodd v₀) h2).2.2.2.2.2.2 inferInstance⟩

/-- Explicit central element `-I ∈ GL (Fin 2) R`. -/
@[expose] def negOneGL2 (R : Type*) [CommRing R] : GL (Fin 2) R := -1

/-- Explicit upper-triangular unipotent transvection `![![1, 1], ![0, 1]] ∈ GL (Fin 2) R`. -/
@[expose] def transvectionGL2 (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit Weyl element `![![0, -1], ![1, 0]] ∈ GL (Fin 2) R`. -/
@[expose] def weylGL2 (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![0, -1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![-1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Trace and determinant of `transvectionGL2 R` are `2` and `1`. -/
theorem transvectionGL2_trace_det (R : Type*) [CommRing R] :
    ((transvectionGL2 R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace = 2 ∧
      ((transvectionGL2 R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det = 1 :=
  ⟨by simp [transvectionGL2, Matrix.trace_fin_two]; ring,
    by simp [transvectionGL2, Matrix.det_fin_two]⟩

/-- The Kummer dual (Cartier contragredient twist) representation `ρ^*(1) : G →* GL (Fin 2) R`
defined by `g ↦ χ(g) • (ρ(g)⁻¹)ᵀ`. -/
@[expose] def dualTwistRep {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ) : G →* GL (Fin 2) R where
  toFun g :=
    { val := (χ g : R) • (ρ g)⁻¹.valᵀ
      inv := ((χ g)⁻¹ : Rˣ).val • (ρ g).valᵀ
      val_inv := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
          ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
          ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  map_one' := by ext i j; simp
  map_mul' g₁ g₂ := by
    ext i j
    change ((χ (g₁ * g₂) : R) • (ρ (g₁ * g₂))⁻¹.valᵀ) i j =
      (((χ g₁ : R) • (ρ g₁)⁻¹.valᵀ) * ((χ g₂ : R) • (ρ g₂)⁻¹.valᵀ)) i j
    rw [map_mul, Units.val_mul, map_mul, _root_.mul_inv_rev, Units.val_mul,
      Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The canonical dot-product pairing `T × T^*(1) → R(1)` is `G`-equivariant. -/
theorem dualTwistRep_pairing_equivariant {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ) (g : G) (v w : Fin 2 → R) :
    ((ρ g : Matrix (Fin 2) (Fin 2) R) *ᵥ v) ⬝ᵥ
        ((dualTwistRep ρ χ g : Matrix (Fin 2) (Fin 2) R) *ᵥ w) =
      (χ g : R) * (v ⬝ᵥ w) := by
  change ((ρ g).val *ᵥ v) ⬝ᵥ (((χ g : R) • (ρ g)⁻¹.valᵀ) *ᵥ w) = _
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- The common kernel `ρ.ker ⊓ χ.ker` lies in `(dualTwistRep ρ χ).ker`. -/
theorem ker_inf_le_ker_dualTwistRep {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ) :
    ρ.ker ⊓ χ.ker ≤ (dualTwistRep ρ χ).ker := by
  intro g ⟨hρ, hχ⟩
  have hρ1 : ρ g = 1 := hρ
  have hχ1 : χ g = 1 := hχ
  apply MonoidHom.mem_ker.mpr
  ext i j
  change ((χ g : R) • (ρ g)⁻¹.valᵀ) i j = (1 : Matrix (Fin 2) (Fin 2) R) i j
  rw [hρ1, hχ1, inv_one, Units.val_one, one_smul, Units.val_one, Matrix.transpose_one]

/-- Evaluation of `dualTwistRep ρ χ` on `ker χ` elements mapping to `-I`, `transvectionGL2`, and
`weylGL2`. -/
theorem dualTwistRep_special_elements {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ) :
    (∀ g ∈ χ.ker, ρ g = negOneGL2 R → dualTwistRep ρ χ g = negOneGL2 R) ∧
    (∀ g ∈ χ.ker, ρ g = transvectionGL2 R →
      ((dualTwistRep ρ χ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        Matrix.of ![![1, 0], ![-1, 1]]) ∧
    (∀ g ∈ χ.ker, ρ g = weylGL2 R → dualTwistRep ρ χ g = weylGL2 R) := by
  refine ⟨fun g hχ hρ ↦ ?_, fun g hχ hρ ↦ ?_, fun g hχ hρ ↦ ?_⟩
  · ext i j
    change ((χ g : R) • (ρ g)⁻¹.valᵀ) i j = (negOneGL2 R).val i j
    rw [MonoidHom.mem_ker.mp hχ, hρ, Units.val_one, one_smul]
    fin_cases i <;> fin_cases j <;> simp [negOneGL2]
  · ext i j
    change ((χ g : R) • (ρ g)⁻¹.valᵀ) i j = _
    rw [MonoidHom.mem_ker.mp hχ, hρ, Units.val_one, one_smul]
    fin_cases i <;> fin_cases j <;> simp [transvectionGL2]
  · ext i j
    change ((χ g : R) • (ρ g)⁻¹.valᵀ) i j = (weylGL2 R).val i j
    rw [MonoidHom.mem_ker.mp hχ, hρ, Units.val_one, one_smul]
    fin_cases i <;> fin_cases j <;> simp [weylGL2]

/-- If `SL₂(R) ⊆ ρ(ker χ)`, then `-I`, `transvectionGL2 R`, and `weylGL2 R` lie in `ρ(ker χ)`. -/
theorem exists_bigImage_elements_of_sl2_subset {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ)
    (hSL2 : ∀ A : Matrix.SpecialLinearGroup (Fin 2) R,
      ∃ g ∈ χ.ker, ((ρ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = (A : Matrix _ _ R)) :
    (∃ z₀ ∈ χ.ker, ρ z₀ = negOneGL2 R) ∧
      (∃ τ ∈ χ.ker, ρ τ = transvectionGL2 R) ∧
      (∃ w ∈ χ.ker, ρ w = weylGL2 R) := by
  have hmk : ∀ (u : GL (Fin 2) R), u.val.det = 1 → ∃ g ∈ χ.ker, ρ g = u := fun u hdet ↦ by
    obtain ⟨g, hg, hmat⟩ := hSL2 ⟨u.val, hdet⟩
    exact ⟨g, hg, Units.ext hmat⟩
  exact ⟨hmk (negOneGL2 R) (by simp [negOneGL2, Matrix.det_fin_two]),
    hmk (transvectionGL2 R) (transvectionGL2_trace_det R).2,
    hmk (weylGL2 R) (by simp [weylGL2, Matrix.det_fin_two])⟩

end ComplexConjugationAndKummerDual

/-! ### 2. First Cohomology, Big-Image Sah Injectivity, and Simultaneous Localization -/

section CohomologyAndSahInjectivity

/-- The `R`-submodule `Z¹(G, R²)` of 1-cocycles for `σ : G →* GL (Fin 2) R`. -/
@[expose] def Cocycle1 {G R : Type*} [Group G] [CommRing R]
    (σ : G →* GL (Fin 2) R) : Submodule R (G → Fin 2 → R) where
  carrier := {c | ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + (σ g₁).val *ᵥ c g₂}
  add_mem' {c₁ c₂} h₁ h₂ g₁ g₂ := by
    change c₁ (g₁ * g₂) + c₂ (g₁ * g₂) = (c₁ g₁ + c₂ g₁) + (σ g₁).val *ᵥ (c₁ g₂ + c₂ g₂)
    rw [h₁ g₁ g₂, h₂ g₁ g₂, Matrix.mulVec_add]; abel
  zero_mem' _ _ := by simp
  smul_mem' r {c} hc g₁ g₂ := by
    change r • c (g₁ * g₂) = r • c g₁ + (σ g₁).val *ᵥ (r • c g₂)
    rw [hc g₁ g₂, smul_add, Matrix.mulVec_smul]

/-- The `R`-submodule `B¹(G, R²) ≤ Z¹(G, R²)` of 1-coboundaries `g ↦ (σ g - 1) *ᵥ b`. -/
@[expose] def Coboundary1 {G R : Type*} [Group G] [CommRing R]
    (σ : G →* GL (Fin 2) R) : Submodule R (Cocycle1 σ) where
  carrier := {c | ∃ b : Fin 2 → R, ∀ g : G, c.1 g = ((σ g).val - 1) *ᵥ b}
  add_mem' := by
    rintro c₁ c₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    exact ⟨b₁ + b₂, fun g ↦ by change c₁.1 g + c₂.1 g = _; rw [h₁ g, h₂ g, Matrix.mulVec_add]⟩
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  smul_mem' := by
    rintro r c ⟨b, hb⟩
    exact ⟨r • b, fun g ↦ by change r • c.1 g = _; rw [hb g, Matrix.mulVec_smul]⟩

/-- The first group cohomology `R`-module `H¹(G, R²) = Z¹(G, R²) ⧸ B¹(G, R²)`. -/
abbrev Cohom1 {G R : Type*} [Group G] [CommRing R] (σ : G →* GL (Fin 2) R) : Type _ :=
  Cocycle1 σ ⧸ Coboundary1 σ

/-- Every 1-cocycle satisfies `c 1 = 0`. -/
@[simp]
theorem cocycle1_one {G R : Type*} [Group G] [CommRing R]
    {σ : G →* GL (Fin 2) R} (c : Cocycle1 σ) : c.1 1 = 0 := by
  have h := c.2 1 1
  rw [mul_one, map_one, Units.val_one, Matrix.one_mulVec] at h
  exact left_eq_add.mp h

/-- Conjugation equivariance of a 1-cocycle on `K ≤ σ.ker`: `c (g * h * g⁻¹) = σ g *ᵥ c h`. -/
theorem cocycle1_conj_of_mem_ker {G R : Type*} [Group G] [CommRing R]
    {σ : G →* GL (Fin 2) R} (c : Cocycle1 σ) {h : G} (hh : h ∈ σ.ker) (g : G) :
    c.1 (g * h * g⁻¹) = (σ g).val *ᵥ c.1 h := by
  have hinv : c.1 g⁻¹ = -((σ g)⁻¹.val *ᵥ c.1 g) := by
    have h0 : c.1 (g * g⁻¹) = 0 := by rw [mul_inv_cancel, cocycle1_one]
    rw [c.2 g g⁻¹] at h0
    have h1 := congrArg (fun v ↦ (σ g)⁻¹.val *ᵥ v) h0
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hσh : (σ h).val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hh)
  calc c.1 (g * h * g⁻¹) = c.1 (g * (h * g⁻¹)) := by rw [mul_assoc]
    _ = c.1 g + (σ g).val *ᵥ (c.1 h + (σ h).val *ᵥ c.1 g⁻¹) := by rw [c.2 g (h * g⁻¹), c.2 h g⁻¹]
    _ = c.1 g + (σ g).val *ᵥ c.1 h + (σ g).val *ᵥ c.1 g⁻¹ := by
        rw [hσh, Matrix.one_mulVec, Matrix.mulVec_add, add_assoc]
    _ = (σ g).val *ᵥ c.1 h := by
        rw [hinv, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]; abel

/-- **Big-Image Sah Coboundary Criterion**: if `IsUnit (2 : R)`, `K ≤ σ.ker`, and `z₀ : G`
satisfies `σ z₀ = -1` with `⁅z₀, g⁆ ∈ K` for all `g`, then any `c : Cocycle1 σ` vanishing on `K`
is a coboundary (`c ∈ Coboundary1 σ`). -/
theorem sah_coboundary_of_vanish_on_kernel {G R : Type*} [Group G] [CommRing R]
    {σ : G →* GL (Fin 2) R} (h2 : IsUnit (2 : R)) {K : Subgroup G} (hK : K ≤ σ.ker)
    {z₀ : G} (hz₀ : σ z₀ = negOneGL2 R) (hcomm : ∀ g : G, ⁅z₀, g⁆ ∈ K)
    {c : Cocycle1 σ} (hvan : ∀ h ∈ K, c.1 h = 0) :
    c ∈ Coboundary1 σ := by
  let u2 : R := ↑(h2.unit⁻¹)
  have hu2 : u2 * 2 = 1 := by exact_mod_cast h2.unit.inv_mul
  refine ⟨-(u2 • c.1 z₀), fun g ↦ ?_⟩
  have h1 : c.1 (z₀ * g) = c.1 z₀ - c.1 g := by
    rw [c.2 z₀ g, hz₀]
    change c.1 z₀ + (-1 : Matrix (Fin 2) (Fin 2) R) *ᵥ c.1 g = c.1 z₀ - c.1 g
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
  have h2eq : c.1 (z₀ * g) = c.1 g + (σ g).val *ᵥ c.1 z₀ := by
    have hgrp : z₀ * g = ⁅z₀, g⁆ * (g * z₀) := by group
    have hc_mem : ⁅z₀, g⁆ ∈ K := hcomm g
    have hσc : (σ ⁅z₀, g⁆).val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp (hK hc_mem))
    rw [hgrp, c.2 ⁅z₀, g⁆ (g * z₀), hvan _ hc_mem, hσc, Matrix.one_mulVec, zero_add, c.2 g z₀]
  have h2c : (2 : R) • c.1 g = ((σ g).val - 1) *ᵥ (-c.1 z₀) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg, two_smul]
    ext i
    have hi := congrFun (h1.symm.trans h2eq) i
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
    linear_combination -hi
  calc c.1 g = u2 • ((2 : R) • c.1 g) := by rw [← mul_smul, hu2, one_smul]
    _ = ((σ g).val - 1) *ᵥ (-(u2 • c.1 z₀)) := by rw [h2c, ← Matrix.mulVec_smul, smul_neg]

/-- **Sah Restriction Injectivity for `Cohom1 σ`**: if `r • [c] ≠ 0`, then `r • c` is nonzero on
`K`. -/
theorem sah_exists_mem_ker_smul_ne_zero {G R : Type*} [Group G] [CommRing R]
    {σ : G →* GL (Fin 2) R} (h2 : IsUnit (2 : R)) {K : Subgroup G} (hK : K ≤ σ.ker)
    {z₀ : G} (hz₀ : σ z₀ = negOneGL2 R) (hcomm : ∀ g : G, ⁅z₀, g⁆ ∈ K)
    {c : Cocycle1 σ} {r : R} (hr : r • (Submodule.Quotient.mk c : Cohom1 σ) ≠ 0) :
    ∃ h ∈ K, r • c.1 h ≠ 0 := by
  by_contra! hall
  apply hr
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact sah_coboundary_of_vanish_on_kernel h2 hK hz₀ hcomm (c := r • c) hall

/-- Well-defined `R`-linear evaluation `[c] ↦ c(γ) 1` on `Cohom1 ρ` at `γ` with
`ρ γ = transvectionGL2 R` (representing `T / (γ - 1) T ≃ R`). -/
@[expose] def evalAtTransvection {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (γ : G) (hγ : ρ γ = transvectionGL2 R) :
    Cohom1 ρ →ₗ[R] R :=
  Submodule.liftQ (Coboundary1 ρ)
    { toFun := fun c ↦ c.1 γ 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (by
      rintro c ⟨b, hb⟩
      rw [LinearMap.mem_ker]
      change c.1 γ 1 = 0
      rw [hb γ, hγ]
      simp [transvectionGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- Evaluation of `evalAtTransvection` on a cohomology class `[c]`. -/
@[simp]
theorem evalAtTransvection_mk {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (γ : G) (hγ : ρ γ = transvectionGL2 R) (c : Cocycle1 ρ) :
    evalAtTransvection ρ γ hγ (Submodule.Quotient.mk c) = c.1 γ 1 := rfl

/-- Well-defined `R`-linear evaluation `[c] ↦ c(γ) 0` on `Cohom1 (dualTwistRep ρ χ)` at
`γ ∈ χ.ker` with `ρ γ = transvectionGL2 R` (representing `T^*(1) / (γ - 1) T^*(1) ≃ R`). -/
@[expose] def evalDualAtTransvection {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ) (γ : G) (hχ : γ ∈ χ.ker)
    (hγ : ρ γ = transvectionGL2 R) :
    Cohom1 (dualTwistRep ρ χ) →ₗ[R] R :=
  Submodule.liftQ (Coboundary1 (dualTwistRep ρ χ))
    { toFun := fun c ↦ c.1 γ 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (by
      rintro c ⟨b, hb⟩
      rw [LinearMap.mem_ker]
      change c.1 γ 0 = 0
      rw [hb γ, (dualTwistRep_special_elements ρ χ).2.1 γ hχ hγ]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- Evaluation of `evalDualAtTransvection` on a dual cohomology class `[c]`. -/
@[simp]
theorem evalDualAtTransvection_mk {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ) (γ : G) (hχ : γ ∈ χ.ker)
    (hγ : ρ γ = transvectionGL2 R) (c : Cocycle1 (dualTwistRep ρ χ)) :
    evalDualAtTransvection ρ χ γ hχ hγ (Submodule.Quotient.mk c) = c.1 γ 0 := rfl

/-- **Three-Point Affine Simultaneous Non-Vanishing**: when `IsUnit (2 : R)`, `r₁ * b₁ ≠ 0`, and
`r₂ * b₂ ≠ 0`, some shift `k ∈ {0, 1, -1}` achieves `r₁ * (a₁ + k * b₁) ≠ 0` and
`r₂ * (a₂ + k * b₂) ≠ 0`. -/
theorem exists_shift_simultaneous_nonvanish {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {r₁ r₂ a₁ a₂ b₁ b₂ : R} (hb₁ : r₁ * b₁ ≠ 0) (hb₂ : r₂ * b₂ ≠ 0) :
    ∃ k : ℤ, (k = 0 ∨ k = 1 ∨ k = -1) ∧
      r₁ * (a₁ + (k : R) * b₁) ≠ 0 ∧ r₂ * (a₂ + (k : R) * b₂) ≠ 0 := by
  have hne : ∀ {r a b : R}, r * b ≠ 0 → ∀ {k₁ k₂ : ℤ},
      (k₁ = 0 ∨ k₁ = 1 ∨ k₁ = -1) → (k₂ = 0 ∨ k₂ = 1 ∨ k₂ = -1) → k₁ ≠ k₂ →
      r * (a + (k₁ : R) * b) = 0 → r * (a + (k₂ : R) * b) = 0 → False := by
    intro r a b hrb k₁ k₂ hk₁ hk₂ hneq h0₁ h0₂
    have hdiff : ((k₁ - k₂ : ℤ) : R) * (r * b) = 0 := by push_cast; linear_combination h0₁ - h0₂
    have hu : IsUnit ((k₁ - k₂ : ℤ) : R) := by
      rcases hk₁ with rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl
      all_goals first | exact False.elim (hneq rfl) | simp [h2, h2.neg]
    exact hrb (hu.mul_right_eq_zero.mp hdiff)
  by_cases h0 : r₁ * (a₁ + ((0 : ℤ) : R) * b₁) ≠ 0 ∧ r₂ * (a₂ + ((0 : ℤ) : R) * b₂) ≠ 0
  · exact ⟨0, Or.inl rfl, h0⟩
  by_cases h1 : r₁ * (a₁ + ((1 : ℤ) : R) * b₁) ≠ 0 ∧ r₂ * (a₂ + ((1 : ℤ) : R) * b₂) ≠ 0
  · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
  by_cases hm : r₁ * (a₁ + ((-1 : ℤ) : R) * b₁) ≠ 0 ∧ r₂ * (a₂ + ((-1 : ℤ) : R) * b₂) ≠ 0
  · exact ⟨-1, Or.inr (Or.inr rfl), hm⟩
  exfalso
  rw [not_and_or, not_not, not_not] at h0 h1 hm
  rcases h0 with h0a | h0b
  · rcases h1 with h1a | h1b
    · exact hne hb₁ (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) h0a h1a
    · rcases hm with hma | hmb
      · exact hne hb₁ (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) h0a hma
      · exact hne hb₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) h1b hmb
  · rcases h1 with h1a | h1b
    · rcases hm with hma | hmb
      · exact hne hb₁ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) h1a hma
      · exact hne hb₂ (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) h0b hmb
    · exact hne hb₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) h0b h1b

/-- **Big-Image Kolyvagin Element Selection Theorem** (Rubin 2000, Lem. 5.2.3; Mazur–Rubin 2004,
Prop. 3.6.1): under `IsUnit (2 : R)` and `SL₂(R) ⊆ ρ(ker χ)`, any two cohomology classes with
`r₁ • [c₁] ≠ 0` and `r₂ • [c₂] ≠ 0` admit `γ ∈ χ.ker` with `ρ γ = transvectionGL2 R` simultaneously
preserving non-vanishing of `r₁ * evalAtTransvection` and `r₂ * evalDualAtTransvection`. -/
theorem exists_bigImage_kolyvagin_element {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 2) R) (χ : G →* Rˣ) (h2 : IsUnit (2 : R))
    (hSL2 : ∀ A : Matrix.SpecialLinearGroup (Fin 2) R,
      ∃ g ∈ χ.ker, ((ρ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = (A : Matrix _ _ R))
    {r₁ r₂ : R} (c₁ : Cocycle1 ρ) (c₂ : Cocycle1 (dualTwistRep ρ χ))
    (hc₁ : r₁ • (Submodule.Quotient.mk c₁ : Cohom1 ρ) ≠ 0)
    (hc₂ : r₂ • (Submodule.Quotient.mk c₂ : Cohom1 (dualTwistRep ρ χ)) ≠ 0) :
    ∃ (γ : G) (hχ : γ ∈ χ.ker) (hγ : ρ γ = transvectionGL2 R),
      r₁ * evalAtTransvection ρ γ hγ (Submodule.Quotient.mk c₁) ≠ 0 ∧
      r₂ * evalDualAtTransvection ρ χ γ hχ hγ (Submodule.Quotient.mk c₂) ≠ 0 := by
  obtain ⟨⟨z₀, hz₀_χ, hz₀_ρ⟩, ⟨τ, hτ_χ, hτ_ρ⟩, ⟨w, hw_χ, hw_ρ⟩⟩ :=
    exists_bigImage_elements_of_sl2_subset ρ χ hSL2
  let K : Subgroup G := ρ.ker ⊓ χ.ker
  have hK_ρ : K ≤ ρ.ker := inf_le_left
  have hK_dual : K ≤ (dualTwistRep ρ χ).ker := ker_inf_le_ker_dualTwistRep ρ χ
  have hcommK : ∀ g : G, ⁅z₀, g⁆ ∈ K := fun g ↦
    ⟨MonoidHom.mem_ker.mpr (by
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hz₀_ρ]
        ext i j; fin_cases i <;> fin_cases j <;> simp [negOneGL2]),
      MonoidHom.mem_ker.mpr (by
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
          MonoidHom.mem_ker.mp hz₀_χ]; simp)⟩
  have hz₀_dual : dualTwistRep ρ χ z₀ = negOneGL2 R :=
    (dualTwistRep_special_elements ρ χ).1 z₀ hz₀_χ hz₀_ρ
  obtain ⟨k₁, hk₁K, hk₁_ne⟩ := sah_exists_mem_ker_smul_ne_zero h2 hK_ρ hz₀_ρ hcommK hc₁
  obtain ⟨k₂, hk₂K, hk₂_ne⟩ := sah_exists_mem_ker_smul_ne_zero h2 hK_dual hz₀_dual hcommK hc₂
  have hK_norm : K.Normal := Subgroup.normal_inf_normal ρ.ker χ.ker
  have hw_dual : dualTwistRep ρ χ w = weylGL2 R :=
    (dualTwistRep_special_elements ρ χ).2.2 w hw_χ hw_ρ
  obtain ⟨h₁, hh₁K, hh₁_ne⟩ : ∃ h₁ ∈ K, r₁ * c₁.1 h₁ 1 ≠ 0 := by
    by_cases h1 : r₁ * c₁.1 k₁ 1 ≠ 0
    · exact ⟨k₁, hk₁K, h1⟩
    · push Not at h1
      have h0 : r₁ * c₁.1 k₁ 0 ≠ 0 := fun h0 ↦ hk₁_ne (by ext i; fin_cases i; exacts [h0, h1])
      refine ⟨w * k₁ * w⁻¹, hK_norm.conj_mem k₁ hk₁K w, ?_⟩
      rw [cocycle1_conj_of_mem_ker c₁ (hK_ρ hk₁K) w, hw_ρ]
      simpa [weylGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  obtain ⟨h₂, hh₂K, hh₂_ne⟩ : ∃ h₂ ∈ K, r₂ * c₂.1 h₂ 0 ≠ 0 := by
    by_cases h0 : r₂ * c₂.1 k₂ 0 ≠ 0
    · exact ⟨k₂, hk₂K, h0⟩
    · push Not at h0
      have h1 : r₂ * c₂.1 k₂ 1 ≠ 0 := fun h1 ↦ hk₂_ne (by ext i; fin_cases i; exacts [h0, h1])
      refine ⟨w * k₂ * w⁻¹, hK_norm.conj_mem k₂ hk₂K w, ?_⟩
      rw [cocycle1_conj_of_mem_ker c₂ (hK_dual hk₂K) w, hw_dual]
      simpa [weylGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using neg_ne_zero.mpr h1
  have hadd₁ : ∀ {x y : G}, x ∈ K → c₁.1 (x * y) = c₁.1 x + c₁.1 y := fun {x y} hx ↦ by
    rw [c₁.2 x y, show (ρ x).val = 1 from congrArg Units.val (MonoidHom.mem_ker.mp (hK_ρ hx)),
      Matrix.one_mulVec]
  have hadd₂ : ∀ {x y : G}, x ∈ K → c₂.1 (x * y) = c₂.1 x + c₂.1 y := fun {x y} hx ↦ by
    rw [c₂.2 x y, show (dualTwistRep ρ χ x).val = 1 from
      congrArg Units.val (MonoidHom.mem_ker.mp (hK_dual hx)), Matrix.one_mulVec]
  obtain ⟨h₀, hh₀K, hh₀_ne₁, hh₀_ne₂⟩ :
      ∃ h₀ ∈ K, r₁ * c₁.1 h₀ 1 ≠ 0 ∧ r₂ * c₂.1 h₀ 0 ≠ 0 := by
    by_cases h12 : r₂ * c₂.1 h₁ 0 ≠ 0
    · exact ⟨h₁, hh₁K, hh₁_ne, h12⟩
    · by_cases h21 : r₁ * c₁.1 h₂ 1 ≠ 0
      · exact ⟨h₂, hh₂K, h21, hh₂_ne⟩
      · push Not at h12 h21
        refine ⟨h₁ * h₂, K.mul_mem hh₁K hh₂K, ?_, ?_⟩
        · rw [hadd₁ hh₁K, Pi.add_apply, mul_add, h21, add_zero]; exact hh₁_ne
        · rw [hadd₂ hh₁K, Pi.add_apply, mul_add, h12, zero_add]; exact hh₂_ne
  obtain ⟨k, hk_cases, hk₁, hk₂⟩ := exists_shift_simultaneous_nonvanish h2
    (a₁ := c₁.1 τ 1) (a₂ := c₂.1 τ 0) hh₀_ne₁ hh₀_ne₂
  have hinv_c₁ : c₁.1 h₀⁻¹ = -c₁.1 h₀ :=
    eq_neg_of_add_eq_zero_right (by rw [← hadd₁ hh₀K, mul_inv_cancel, cocycle1_one])
  have hinv_c₂ : c₂.1 h₀⁻¹ = -c₂.1 h₀ :=
    eq_neg_of_add_eq_zero_right (by rw [← hadd₂ hh₀K, mul_inv_cancel, cocycle1_one])
  let h : G := h₀ ^ k
  have hhK : h ∈ K := K.zpow_mem hh₀K k
  have hγ_χ : h * τ ∈ χ.ker := χ.ker.mul_mem hhK.2 hτ_χ
  have hγ_ρ : ρ (h * τ) = transvectionGL2 R := by
    rw [map_mul, MonoidHom.mem_ker.mp hhK.1, one_mul, hτ_ρ]
  have hval₁ : c₁.1 (h * τ) 1 = c₁.1 τ 1 + (k : R) * c₁.1 h₀ 1 := by
    rw [hadd₁ hhK, Pi.add_apply, add_comm]
    rcases hk_cases with rfl | rfl | rfl
    · simp [h, cocycle1_one]
    · simp [h]
    · simp [h, hinv_c₁]
  have hval₂ : c₂.1 (h * τ) 0 = c₂.1 τ 0 + (k : R) * c₂.1 h₀ 0 := by
    rw [hadd₂ hhK, Pi.add_apply, add_comm]
    rcases hk_cases with rfl | rfl | rfl
    · simp [h, cocycle1_one]
    · simp [h]
    · simp [h, hinv_c₂]
  exact ⟨h * τ, hγ_χ, hγ_ρ, by change r₁ * c₁.1 (h * τ) 1 ≠ 0; rwa [hval₁],
    by change r₂ * c₂.1 (h * τ) 0 ≠ 0; rwa [hval₂]⟩

end CohomologyAndSahInjectivity

/-! ### 3. Chebotarev Kolyvagin Prime Supply over $\mathbb{Q}$ and Sharpness at $p = 2$ -/

section ChebotarevSupply

private theorem eq_of_pow_prime_pow_eq_one_sub_mem {p ℓ n : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) {E : Type*} [Field E] [NumberField E] (Q : Ideal (𝓞 E))
    [Q.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).asIdeal]
    {x y : 𝓞 E} (hx : x ^ p ^ n = 1) (hy : y ^ p ^ n = 1) (hxy : x - y ∈ Q) : x = y := by
  let y_inv : 𝓞 E := y ^ (p ^ n - 1)
  have hy_inv : y * y_inv = 1 := by
    dsimp only [y_inv]; rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp.pos n), hy]
  let z : 𝓞 E := x * y_inv
  have hzy : z * y = x := by rw [show z * y = x * (y * y_inv) by ring, hy_inv, mul_one]
  have hz_pow : z ^ p ^ n = 1 := by
    dsimp only [z, y_inv]
    rw [mul_pow, ← pow_mul, mul_comm (p ^ n - 1) (p ^ n), pow_mul, hx, hy, one_pow, mul_one]
  have hz_mod : z - 1 ∈ Q := by
    have hmul : (x - y) * y_inv ∈ Q := Q.mul_mem_right y_inv hxy
    rwa [sub_mul, hy_inv] at hmul
  rcases mul_eq_zero.mp (by rw [geom_sum_mul, hz_pow, sub_self] :
      (∑ i ∈ Finset.range (p ^ n), z ^ i) * (z - 1) = 0) with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 := Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range (p ^ n), z ^ i) =
        ((p ^ n : ℕ) : 𝓞 E ⧸ Q) := by simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    let vℓ : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩
    have hmemQ : ((p ^ n : ℕ) : 𝓞 ℚ) ∈ Q.under (𝓞 ℚ) := by
      rw [Ideal.mem_under, map_natCast]; exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := vℓ.asIdeal)] at hmemQ
    have hmemZ : ((p ^ n : ℕ) : ℤ) ∈ vℓ.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
      rw [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (p ^ n)]
      exact Ideal.mem_map_of_mem _ hmemQ
    have hnatgen : Rat.HeightOneSpectrum.natGenerator vℓ = ℓ :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨ℓ, hℓ⟩)
    have hdvd : ℓ ∣ p ^ n := by
      rw [← hnatgen]; exact (Rat.HeightOneSpectrum.natGenerator_dvd_iff vℓ).mpr hmemZ
    exact hℓp ((hp.dvd_iff_eq hℓ.ne_one).mp (hℓ.dvd_of_dvd_pow hdvd)).symm
  · rw [← hzy, sub_eq_zero.mp hz1, one_mul]

private theorem natCard_rat_quot_asIdeal {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (𝓞 ℚ ⧸ ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).asIdeal) = ℓ := by
  let vℓ : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩
  let eInt : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hnatgen : Rat.HeightOneSpectrum.natGenerator vℓ = ℓ :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨ℓ, hℓ⟩)
  have hmap : Ideal.span {(ℓ : ℤ)} = vℓ.asIdeal.map eInt := by
    rw [← hnatgen, Rat.HeightOneSpectrum.span_natGenerator vℓ]
  let e1 : (𝓞 ℚ ⧸ vℓ.asIdeal) ≃+* (ℤ ⧸ Ideal.span {(ℓ : ℤ)}) :=
    Ideal.quotientEquiv vℓ.asIdeal (Ideal.span {(ℓ : ℤ)}) eInt hmap
  exact (Nat.card_congr e1.toEquiv).trans
    ((Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ))

/-- If `(p : O) ∈ Ideal.span {ϖ}` and `ℓ ≡ 1 [MOD p ^ n]`, then `(ℓ : O ⧸ Ideal.span {ϖ ^ n}) = 1`.
-/
theorem natCast_eq_one_of_modeq_pow {O : Type*} [CommRing O] {ϖ : O} {p n ℓ : ℕ}
    (hpϖ : (p : O) ∈ Ideal.span {ϖ}) (hmod : ℓ ≡ 1 [MOD p ^ n]) :
    (ℓ : O ⧸ Ideal.span {ϖ ^ n}) = 1 := by
  obtain ⟨q, hq⟩ : (p ^ n : ℤ) ∣ (ℓ : ℤ) - 1 := by
    simpa only [Int.natCast_pow, Int.natCast_one] using
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod).symm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hpϖ
  have hcast : ((ℓ : O) - 1) = (p : O) ^ n * (q : O) := by
    have h := congrArg (Int.cast (R := O)) hq; simpa using h
  have hdiff : ((ℓ : O) - 1) ∈ Ideal.span {ϖ ^ n} := Ideal.mem_span_singleton.mpr ⟨a ^ n * (q : O),
    by rw [hcast, ha, mul_pow, mul_assoc]⟩
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})) ℓ,
    ← map_one (Ideal.Quotient.mk (Ideal.span {ϖ ^ n}))]
  exact Ideal.Quotient.eq.mpr hdiff

/-- **Chebotarev Kolyvagin Prime Supply Theorem from Big Image** (Rubin 2000, Lem. 5.2.3 &
Thm. 2.2.2; Kolyvagin 1990; Mazur–Rubin 2004, Prop. 3.6.1):
over `(O, ϖ)` with `(p : O) ∈ (ϖ)` and `IsUnit (2 : R_n)` (`R_n = O ⧸ (ϖ ^ n)`), given locally
constant `ρ : Gal(ℚ̄/ℚ) →* GL₂(R_n)` and `χ : Gal(ℚ̄/ℚ) →* R_nˣ` with big image
`SL₂(R_n) ⊆ ρ(ker χ)` whose kernel fixes a primitive `p ^ n`-th root of unity `ζ ∈ ℚ̄`, and any
two locally constant cocycles `c₁ : Cocycle1 ρ`, `c₂ : Cocycle1 (dualTwistRep ρ χ)` with
`r₁ • [c₁] ≠ 0`, `r₂ • [c₂] ≠ 0`, there exists a finite Galois number field `E ⊆ ℚ̄` such that
infinitely many rational primes `ℓ ≠ p` satisfy `ℓ ≡ 1 [MOD p ^ n]` and admit a prime `Q ∣ (ℓ)`
of `𝓞 E` where every Frobenius lift `Frob_ℓ ∈ Gal(ℚ̄/ℚ)` satisfies
`Tr(ρ(Frob_ℓ)) = 1 + (ℓ : R_n)`, `det(ρ(Frob_ℓ)) = (ℓ : R_n)`, and simultaneous non-vanishing
`r₁ * (c₁ Frob_ℓ) 1 ≠ 0` and `r₂ * (c₂ Frob_ℓ) 0 ≠ 0`. -/
theorem chebotarev_kolyvagin_primes_infinite {O : Type*} [CommRing O] {ϖ : O}
    {p n : ℕ} [hp : Fact p.Prime] (hpϖ : (p : O) ∈ Ideal.span {ϖ})
    (h2 : IsUnit (2 : O ⧸ Ideal.span {ϖ ^ n}))
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (O ⧸ Ideal.span {ϖ ^ n}))
    (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (O ⧸ Ideal.span {ϖ ^ n})ˣ)
    (hρ_lc : IsLocallyConstant ρ) (hχ_lc : IsLocallyConstant χ)
    (ζ : AlgebraicClosure ℚ) (hζ : IsPrimitiveRoot ζ (p ^ n))
    (hχ_fix : ∀ g ∈ χ.ker, g ζ = ζ)
    (hSL2 : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (O ⧸ Ideal.span {ϖ ^ n}),
      ∃ g ∈ χ.ker, ((ρ g : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _) = A.1)
    {r₁ r₂ : O ⧸ Ideal.span {ϖ ^ n}}
    (c₁ : Cocycle1 ρ) (c₂ : Cocycle1 (dualTwistRep ρ χ))
    (hc₁_lc : IsLocallyConstant c₁.1) (hc₂_lc : IsLocallyConstant c₂.1)
    (hc₁ : r₁ • (Submodule.Quotient.mk c₁ : Cohom1 ρ) ≠ 0)
    (hc₂ : r₂ • (Submodule.Quotient.mk c₂ : Cohom1 (dualTwistRep ρ χ)) ≠ 0) :
    ∃ E : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
      let _ : NumberField E := ⟨⟩
      {ℓ : ℕ | ∃ (hℓ : ℓ.Prime), ℓ ≠ p ∧ ℓ ≡ 1 [MOD p ^ n] ∧
        ∃ Q : ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).asIdeal.primesOver
            (𝓞 E),
          ∀ (Frob_ℓ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
            IsArithFrobAt (𝓞 ℚ) (Frob_ℓ.restrictNormal E) Q.1 →
              ((ρ Frob_ℓ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _).trace =
                1 + (ℓ : O ⧸ Ideal.span {ϖ ^ n}) ∧
              ((ρ Frob_ℓ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _).det =
                (ℓ : O ⧸ Ideal.span {ϖ ^ n}) ∧
              r₁ * c₁.1 Frob_ℓ 1 ≠ 0 ∧ r₂ * c₂.1 Frob_ℓ 0 ≠ 0}.Infinite := by
  let R := O ⧸ Ideal.span {ϖ ^ n}
  let Gℚ := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
  obtain ⟨γ, hγ_χ, hγ_ρ, hγ₁, hγ₂⟩ :=
    exists_bigImage_kolyvagin_element ρ χ h2 hSL2 c₁ c₂ hc₁ hc₂
  let U : Set Gℚ := (ρ ⁻¹' {1}) ∩ (χ ⁻¹' {1}) ∩ (c₁.1 ⁻¹' {0}) ∩ (c₂.1 ⁻¹' {0})
  have hU_open : IsOpen U :=
    (((hρ_lc.isOpen_fiber 1).inter (hχ_lc.isOpen_fiber 1)).inter
      (hc₁_lc.isOpen_fiber 0)).inter (hc₂_lc.isOpen_fiber 0)
  obtain ⟨L₀, hL₀⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).mp
    (hU_open.mem_nhds ⟨⟨⟨by simp, by simp⟩, cocycle1_one c₁⟩, cocycle1_one c₂⟩)
  let E : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) :=
    L₀ ⊔ FiniteGaloisIntermediateField.adjoin ℚ {ζ}
  have hE_fix : (E.fixingSubgroup : Set Gℚ) ⊆ U := fun g hg ↦
    hL₀ (IntermediateField.fixingSubgroup_antitone (le_sup_left : L₀.1 ≤ E.1) hg)
  have hζ_mem : ζ ∈ E.1 :=
    (le_sup_right : (FiniteGaloisIntermediateField.adjoin ℚ {ζ}).1 ≤ E.1)
      (FiniteGaloisIntermediateField.subset_adjoin ℚ {ζ} rfl)
  let _ : NumberField E := ⟨⟩
  let _ : IsGalois ℚ E := E.isGalois
  refine ⟨E, ?_⟩
  let σE : E ≃ₐ[ℚ] E := γ.restrictNormal E
  let ePrimes := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  let pPrime : Nat.Primes := ⟨p, hp.out⟩
  have hS_inf : (NumberField.Chebotarev.frobeniusPrimeSet ℚ E (ConjClasses.mk σE) \
      {ePrimes.symm pPrime}).Infinite :=
    (NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ E (ConjClasses.mk σE)).sdiff
      (Set.finite_singleton _)
  let toNat : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦ (ePrimes v).1
  have htoNat_inj : Function.Injective toNat := fun a b h ↦ ePrimes.injective (Subtype.ext h)
  refine (hS_inf.image htoNat_inj.injOn).mono ?_
  rintro ℓ ⟨v, ⟨hv_frob, hv_nep⟩, rfl⟩
  have hℓ : (toNat v).Prime := (ePrimes v).2
  have hℓ_nep : toNat v ≠ p := fun heq ↦ hv_nep
    (ePrimes.injective (by rw [ePrimes.apply_symm_apply]; exact Subtype.ext heq))
  let ℓPrime : Nat.Primes := ⟨toNat v, hℓ⟩
  have hv_eq : v = ePrimes.symm ℓPrime :=
    ePrimes.injective (by rw [ePrimes.apply_symm_apply]; rfl)
  rw [hv_eq] at hv_frob
  obtain ⟨hur, _⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hv_frob
  obtain ⟨Q, hQ_frob⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
    hv_frob
  let _ : Q.1.IsPrime := Q.2.1
  let _ : Q.1.LiesOver (ePrimes.symm ℓPrime).asIdeal := Q.2.2
  have hζ_int : IsIntegral ℤ (⟨ζ, hζ_mem⟩ : E) :=
    ⟨Polynomial.X ^ p ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n hp.out.ne_zero),
      Subtype.ext (by simp [hζ.pow_eq_one])⟩
  let ζO : 𝓞 E := ⟨⟨ζ, hζ_mem⟩, hζ_int⟩
  have hσE_fix : σE • ζO = ζO := Subtype.ext <| Subtype.ext <| by
    change algebraMap E (AlgebraicClosure ℚ) ((γ.restrictNormal E) ⟨ζ, hζ_mem⟩) = ζ
    rw [AlgEquiv.restrictNormal_commutes γ E ⟨ζ, hζ_mem⟩]; exact hχ_fix γ hγ_χ
  have hQ_sub : ζO - ζO ^ (toNat v) ∈ Q.1 := by
    have h := hQ_frob ζO
    have hcard : Nat.card (𝓞 ℚ ⧸ Q.1.under (𝓞 ℚ)) = toNat v := by
      rw [← Ideal.LiesOver.over (P := Q.1) (p := (ePrimes.symm ℓPrime).asIdeal)]
      exact natCard_rat_quot_asIdeal hℓ
    rwa [MulSemiringAction.toAlgHom_apply, hσE_fix, hcard] at h
  have hζO_pow : ζO ^ p ^ n = 1 := Subtype.ext (Subtype.ext hζ.pow_eq_one)
  have hζ_eq : ζO = ζO ^ toNat v := eq_of_pow_prime_pow_eq_one_sub_mem hp.out hℓ hℓ_nep Q.1
    hζO_pow (by rw [← pow_mul, mul_comm, pow_mul, hζO_pow, one_pow]) hQ_sub
  have hmod : toNat v ≡ 1 [MOD p ^ n] := by
    have hpow : ζ ^ toNat v = ζ :=
      (congrArg (fun t : 𝓞 E ↦ ((t : E) : AlgebraicClosure ℚ)) hζ_eq).symm
    have hpow1 : ζ ^ (toNat v - 1) = 1 := mul_right_cancel₀
      (hζ.ne_zero (pow_ne_zero n hp.out.ne_zero))
      (by rw [← pow_succ, Nat.sub_add_cancel hℓ.pos, one_mul, hpow])
    obtain ⟨q, hq⟩ := hζ.dvd_of_pow_eq_one (toNat v - 1) hpow1
    have hpos : 1 ≤ toNat v := hℓ.pos
    have hval : toNat v = 1 + p ^ n * q := by omega
    change toNat v % p ^ n = 1 % p ^ n
    rw [hval, Nat.add_mul_mod_self_left]
  refine ⟨hℓ, hℓ_nep, hmod, Q, fun Frob_ℓ hFrob ↦ ?_⟩
  have hres_eq : Frob_ℓ.restrictNormal E = σE := by
    let _ : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.1 := hur Q.1
    have hQ' := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt
      (show (MulSemiringAction.toAlgHom (𝓞 ℚ) (𝓞 E) (Frob_ℓ.restrictNormal E)).IsArithFrobAt Q.1
        from hFrob)
      (show (MulSemiringAction.toAlgHom (𝓞 ℚ) (𝓞 E) σE).IsArithFrobAt Q.1 from hQ_frob)
      (Ideal.primeCompl_le_nonZeroDivisors Q.1)
    apply (galRestrict (𝓞 ℚ) ℚ E (𝓞 E)).injective; ext x
    have hQ'' := congrArg (algebraMap (𝓞 E) E) (congrArg (fun f : 𝓞 E →ₐ[𝓞 ℚ] 𝓞 E ↦ f x) hQ')
    rw [MulSemiringAction.toAlgHom_apply, MulSemiringAction.toAlgHom_apply,
      NumberField.algebraMap_smul_eq_apply, NumberField.algebraMap_smul_eq_apply] at hQ''
    simpa [galRestrict_apply, algebraMap_galRestrict_apply] using hQ''
  let k : Gℚ := Frob_ℓ * γ⁻¹
  have hkU := hE_fix ((FiniteGaloisIntermediateField.mem_fixingSubgroup_iff k E).mpr (by
    rw [map_mul, map_inv]
    change Frob_ℓ.restrictNormal E * σE⁻¹ = 1
    rw [hres_eq, mul_inv_cancel]))
  have hFrob_eq : Frob_ℓ = k * γ := by dsimp only [k]; group
  have hFrob_ρ : ρ Frob_ℓ = transvectionGL2 R := by
    rw [hFrob_eq, map_mul, hkU.1.1.1, one_mul, hγ_ρ]
  have hℓ_one : (toNat v : R) = 1 := natCast_eq_one_of_modeq_pow hpϖ hmod
  obtain ⟨htr, hdet⟩ := transvectionGL2_trace_det R
  refine ⟨by rw [hFrob_ρ, htr, hℓ_one]; ring, by rw [hFrob_ρ, hdet, hℓ_one], ?_, ?_⟩
  · rw [hFrob_eq, c₁.2 k γ, hkU.1.2, hkU.1.1.1, Units.val_one, Matrix.one_mulVec, zero_add]
    exact hγ₁
  · have hk_dual : dualTwistRep ρ χ k = 1 := ker_inf_le_ker_dualTwistRep ρ χ ⟨hkU.1.1.1, hkU.1.1.2⟩
    rw [hFrob_eq, c₂.2 k γ, hkU.2, hk_dual, Units.val_one, Matrix.one_mulVec, zero_add]
    exact hγ₂

/-- Single-prime corollary avoiding any finite bad set `S : Finset ℕ`. -/
theorem exists_chebotarev_kolyvagin_prime_avoiding {O : Type*} [CommRing O] {ϖ : O}
    {p n : ℕ} [Fact p.Prime] (hpϖ : (p : O) ∈ Ideal.span {ϖ})
    (h2 : IsUnit (2 : O ⧸ Ideal.span {ϖ ^ n}))
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (O ⧸ Ideal.span {ϖ ^ n}))
    (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (O ⧸ Ideal.span {ϖ ^ n})ˣ)
    (hρ_lc : IsLocallyConstant ρ) (hχ_lc : IsLocallyConstant χ)
    (ζ : AlgebraicClosure ℚ) (hζ : IsPrimitiveRoot ζ (p ^ n))
    (hχ_fix : ∀ g ∈ χ.ker, g ζ = ζ)
    (hSL2 : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (O ⧸ Ideal.span {ϖ ^ n}),
      ∃ g ∈ χ.ker, ((ρ g : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _) = A.1)
    {r₁ r₂ : O ⧸ Ideal.span {ϖ ^ n}}
    (c₁ : Cocycle1 ρ) (c₂ : Cocycle1 (dualTwistRep ρ χ))
    (hc₁_lc : IsLocallyConstant c₁.1) (hc₂_lc : IsLocallyConstant c₂.1)
    (hc₁ : r₁ • (Submodule.Quotient.mk c₁ : Cohom1 ρ) ≠ 0)
    (hc₂ : r₂ • (Submodule.Quotient.mk c₂ : Cohom1 (dualTwistRep ρ χ)) ≠ 0)
    (S : Finset ℕ) :
    ∃ (E : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) (ℓ : ℕ) (hℓ : ℓ.Prime),
      ℓ ∉ S ∧ ℓ ≠ p ∧ ℓ ≡ 1 [MOD p ^ n] ∧
      let _ : NumberField E := ⟨⟩
      ∃ Q : ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩).asIdeal.primesOver
          (𝓞 E),
        ∀ (Frob_ℓ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
          IsArithFrobAt (𝓞 ℚ) (Frob_ℓ.restrictNormal E) Q.1 →
            ((ρ Frob_ℓ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _).trace =
              1 + (ℓ : O ⧸ Ideal.span {ϖ ^ n}) ∧
            ((ρ Frob_ℓ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _).det =
              (ℓ : O ⧸ Ideal.span {ϖ ^ n}) ∧
            r₁ * c₁.1 Frob_ℓ 1 ≠ 0 ∧ r₂ * c₂.1 Frob_ℓ 0 ≠ 0 := by
  obtain ⟨E, hinf⟩ := chebotarev_kolyvagin_primes_infinite hpϖ h2 ρ χ hρ_lc hχ_lc ζ hζ hχ_fix
    hSL2 c₁ c₂ hc₁_lc hc₂_lc hc₁ hc₂
  obtain ⟨ℓ, ⟨hℓ, hℓp, hmod, Q, hQ⟩, hℓ_notS⟩ := (hinf.sdiff S.finite_toSet).nonempty
  exact ⟨E, ℓ, hℓ, hℓ_notS, hℓp, hmod, Q, hQ⟩

/-- **Sharpness Obstruction (Characteristic `2` Failure of Sah Vanishing)**: over `ZMod 2`,
`-I = I` yet `H¹(ZMod 2, (ZMod 2)²)` is nontrivial (showing `IsUnit (2 : R)` is essential). -/
theorem not_sah_injective_char_two :
    let ρ : Multiplicative (ZMod 2) →* GL (Fin 2) (ZMod 2) := 1
    (∃ z₀ : Multiplicative (ZMod 2), ρ z₀ = negOneGL2 (ZMod 2)) ∧
      ∃ c : Cocycle1 ρ, (Submodule.Quotient.mk c : Cohom1 ρ) ≠ 0 := by
  intro ρ
  refine ⟨⟨1, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩, ?_⟩
  let c : Cocycle1 ρ := ⟨fun g ↦ ![Multiplicative.toAdd g, 0], fun _ _ ↦ by
    ext i; fin_cases i <;> simp [ρ, Matrix.one_mulVec]⟩
  refine ⟨c, fun h0 ↦ ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero (Coboundary1 ρ)).mp h0
  have h1 := congrFun (hb (Multiplicative.ofAdd (1 : ZMod 2))) 0
  simp [c, ρ] at h1

end ChebotarevSupply

end PaperLib.NumberTheory.EulerSystems.Kato.ChebotarevPrimeSupply

end
