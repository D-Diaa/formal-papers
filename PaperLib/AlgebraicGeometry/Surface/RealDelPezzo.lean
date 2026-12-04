module

public import PaperLib.AlgebraicGeometry.Surface.Blowup
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Classification

import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Int.MulPred

/-!
# Real Del Pezzo Lattices, Galois Involutions, Quadric Blowups, and Conic Bundles

A real structure on a smooth del Pezzo surface $S$ of degree $d = 9 - r$ ($0 \le r \le 8$) acts on
the Picard lattice $\mathbb{I}_{1, r} = \mathbb{Z} \times (\mathrm{Fin}\,r \to \mathbb{Z})$ by an
involutive isometry $\sigma$ of $B_r$ fixing the canonical class $K_r = (-3, \mathbf{1})$. The
invariant sublattice $\mathrm{Pic}(S)^\sigma = \ker(\sigma - \mathrm{id})$ governs the real Picard
rank, real $(-1)$-curves, real conic bundles, and minimal models over $\mathbb{R}$.

This module establishes the domain-agnostic real del Pezzo lattice theory on top of
`PaperLib.AlgebraicGeometry.Surface.DelPezzo` and `PaperLib.AlgebraicGeometry.Surface.Blowup`:

1. **Real involutions and point-blowup actions**: `IsDelPezzoRealInvolution`, the fixed real Picard
   sublattice `delPezzoRealPicard`, the canonical $(a, b)$-point-blowup involution
   `delPezzoBlowupInvolution a b` with an explicit $\mathbb{Z}$-basis of rank $1 + a + b$, and the
   closed-form real $(-1)$-curve count
   $a + (\binom{a}{2} + b) + (\binom{a}{5} + b \binom{a}{3} + \binom{b}{2} a)$ for all
   $a + 2 b \le 6$ (yielding all $16$ exact counts for degrees $3 \le d \le 9$).
2. **Quadric lattices and the de Jonquières family**: the even hyperbolic quadric lattice
   $(\mathbb{Z} \times \mathbb{Z}, Q)$ with split ($Q^{2, 2}$, rank $2$) and spherical ($Q^{3, 1}$,
   rank $1$) real involutions, the equivariant blowup isometry identifying both
   $Q^{3, 1}(1, 0) \cong \mathbb{P}^2(0, 2)$ and $Q^{2, 2}(1, 0) \cong \mathbb{P}^2(2, 0)$, the
   de Jonquières involution $\mathbb{D}$ at $r = 5$ (real Picard rank $2$, $0$ real $(-1)$-curves,
   every $(-1)$-curve meeting its conjugate with pairing $1$), and its one-real-point blowup
   $\mathbb{D}(1, 0)$ at $r = 6$ (real Picard rank $3$, exactly $3$ real $(-1)$-curves).
3. **Conic bundles, ampleness, and elementary reduction identities**: `IsDelPezzoConicClass`,
   `IsDelPezzoAmple`, real conic bundles from intersecting conjugate $(-1)$-pairs, and exact
   intersection-number formulas for subtracting a real $(-1)$-curve, a disjoint conjugate
   $(-1)$-pair, or a conic bundle class.

## Main declarations

* `AlgebraicGeometry.IsDelPezzoRealInvolution`, `AlgebraicGeometry.delPezzoRealPicard`,
  `AlgebraicGeometry.delPezzoBlowupPerm`, `AlgebraicGeometry.delPezzoBlowupInvolution`,
  `AlgebraicGeometry.delPezzoBlowupRealEquiv`, `AlgebraicGeometry.delPezzoBlowupRealBasis`,
  `AlgebraicGeometry.finrank_delPezzoRealPicard_blowup`.
* `AlgebraicGeometry.delPezzoRealMinusOneSet`, `AlgebraicGeometry.delPezzoRealMinusOneFinset`,
  `AlgebraicGeometry.card_delPezzoRealMinusOneFinset_blowup`,
  `AlgebraicGeometry.ncard_delPezzoRealMinusOneSet_blowup`,
  `AlgebraicGeometry.ncard_delPezzoRealMinusOneSet_blowup_table`.
* `AlgebraicGeometry.quadricForm`, `AlgebraicGeometry.quadricCanonical`,
  `AlgebraicGeometry.quadricAnticanonical`, `AlgebraicGeometry.quadricSplitInvolution`,
  `AlgebraicGeometry.quadricSphereInvolution`, `AlgebraicGeometry.delPezzoTwoEquivQuadricBlowup`,
  `AlgebraicGeometry.deJonquieresInvolution`, `AlgebraicGeometry.deJonquieresBlowupInvolution`,
  `AlgebraicGeometry.finrank_delPezzoRealPicard_deJonquieres`,
  `AlgebraicGeometry.card_delPezzoRealMinusOneFinset_deJonquieres`,
  `AlgebraicGeometry.finrank_delPezzoRealPicard_deJonquieresBlowup`,
  `AlgebraicGeometry.card_delPezzoRealMinusOneFinset_deJonquieresBlowup`.
* `AlgebraicGeometry.IsDelPezzoConicClass`, `AlgebraicGeometry.IsDelPezzoAmple`,
  `AlgebraicGeometry.isDelPezzoConicClass_add_of_pairing_one`,
  `AlgebraicGeometry.delPezzoForm_sub_minusOne_self`,
  `AlgebraicGeometry.delPezzoForm_sub_disjoint_pair_self`,
  `AlgebraicGeometry.delPezzoForm_sub_conic_self`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 1. Real Galois involutions and point-blowup actions on $\mathbb{I}_{1, r}$ -/

section RealInvolutions

/-- A real structure (Galois involution) on $\mathbb{I}_{1, r}$ is an involutive $B_r$-isometry
fixing the canonical class $K_r$. -/
def IsDelPezzoRealInvolution (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) : Prop :=
  (∀ x, σ (σ x) = x) ∧
    (∀ x y, delPezzoForm r (σ x) (σ y) = delPezzoForm r x y) ∧
    σ (delPezzoCanonical r) = delPezzoCanonical r
/-- Definitional unfolding of `IsDelPezzoRealInvolution r σ`. -/
theorem isDelPezzoRealInvolution_def (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    IsDelPezzoRealInvolution r σ =
      ((∀ x, σ (σ x) = x) ∧
        (∀ x y, delPezzoForm r (σ x) (σ y) = delPezzoForm r x y) ∧
        σ (delPezzoCanonical r) = delPezzoCanonical r) := rfl
/-- Characterization of `IsDelPezzoRealInvolution r σ`. -/
@[simp, grind =] theorem isDelPezzoRealInvolution_iff {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))} :
    IsDelPezzoRealInvolution r σ ↔
      (∀ x, σ (σ x) = x) ∧
        (∀ x y, delPezzoForm r (σ x) (σ y) = delPezzoForm r x y) ∧
        σ (delPezzoCanonical r) = delPezzoCanonical r := Iff.rfl
/-- Every real involution satisfies $\sigma(\sigma(x)) = x$. -/
theorem IsDelPezzoRealInvolution.involutive {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (x : ℤ × (Fin r → ℤ)) : σ (σ x) = x := hσ.1 x
/-- Every real involution preserves `delPezzoForm r`. -/
theorem IsDelPezzoRealInvolution.map_form {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (x y : ℤ × (Fin r → ℤ)) :
    delPezzoForm r (σ x) (σ y) = delPezzoForm r x y := hσ.2.1 x y
/-- Every real involution fixes `delPezzoCanonical r`. -/
theorem IsDelPezzoRealInvolution.map_canonical {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) :
    σ (delPezzoCanonical r) = delPezzoCanonical r := hσ.2.2
/-- The inverse of a real involution coincides with itself: $\sigma^{-1} = \sigma$. -/
theorem IsDelPezzoRealInvolution.symm_eq_self {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) : σ.symm = σ :=
  LinearEquiv.ext fun x ↦ σ.injective (by rw [σ.apply_symm_apply, hσ.involutive])
/-- Every real involution fixes the anticanonical class $-K_r$. -/
theorem IsDelPezzoRealInvolution.map_anticanonical {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) :
    σ (delPezzoAnticanonical r) = delPezzoAnticanonical r := by
  rw [delPezzoAnticanonical_eq_neg_canonical, map_neg, hσ.map_canonical]
/-- Every real involution preserves Castelnuovo $(-1)$-classes. -/
theorem IsDelPezzoRealInvolution.preserves_isDelPezzoMinusOne {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (v : ℤ × (Fin r → ℤ)) :
    IsDelPezzoMinusOne r (σ v) ↔ IsDelPezzoMinusOne r v := by
  have hcan := hσ.map_form (delPezzoCanonical r) v
  rw [hσ.map_canonical] at hcan
  rw [isDelPezzoMinusOne_iff, isDelPezzoMinusOne_iff, hσ.map_form v v, hcan]
/-- Every real involution preserves primitive ADE $(-2)$-roots. -/
theorem IsDelPezzoRealInvolution.preserves_isDelPezzoRoot {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (α : ℤ × (Fin r → ℤ)) :
    IsDelPezzoRoot r (σ α) ↔ IsDelPezzoRoot r α := by
  have hcan := hσ.map_form (delPezzoCanonical r) α
  rw [hσ.map_canonical] at hcan
  rw [isDelPezzoRoot_iff, isDelPezzoRoot_iff, hσ.map_form α α, hcan]
/-- The identity linear equivalence is a real involution on $\mathbb{I}_{1, r}$. -/
theorem isDelPezzoRealInvolution_refl (r : ℕ) :
    IsDelPezzoRealInvolution r (LinearEquiv.refl ℤ (ℤ × (Fin r → ℤ))) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
/-- Conjugating a real involution by any $B_r$-isometry fixing $K_r$ yields a real involution. -/
theorem IsDelPezzoRealInvolution.conj {r : ℕ}
    {σ e : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ)
    (he_form : ∀ x y, delPezzoForm r (e x) (e y) = delPezzoForm r x y)
    (he_can : e (delPezzoCanonical r) = delPezzoCanonical r) :
    IsDelPezzoRealInvolution r ((e.symm.trans σ).trans e) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, ?_⟩
  · simp [hσ.involutive]
  · simp only [LinearEquiv.trans_apply, he_form, hσ.map_form]
    rw [← he_form (e.symm x) (e.symm y), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · have hsymm : e.symm (delPezzoCanonical r) = delPezzoCanonical r :=
      e.injective (by rw [LinearEquiv.apply_symm_apply, he_can])
    simp [hsymm, hσ.map_canonical, he_can]
/-- Positive and negative witnesses for `IsDelPezzoRealInvolution r`. -/
theorem exists_isDelPezzoRealInvolution_and_not (r : ℕ) :
    (∃ σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)), IsDelPezzoRealInvolution r σ) ∧
      (∃ σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)), ¬ IsDelPezzoRealInvolution r σ) := by
  refine ⟨⟨LinearEquiv.refl ℤ _, isDelPezzoRealInvolution_refl r⟩, ⟨LinearEquiv.neg ℤ, fun h ↦ ?_⟩⟩
  have h1 := congrArg Prod.fst h.map_canonical; simp at h1

/-- The invariant real Picard sublattice $\mathrm{Pic}^\sigma := \ker(\sigma - \mathrm{id})$. -/
def delPezzoRealPicard (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    Submodule ℤ (ℤ × (Fin r → ℤ)) :=
  LinearMap.ker (σ.toLinearMap - LinearMap.id)
/-- Definitional unfolding of `delPezzoRealPicard r σ`. -/
theorem delPezzoRealPicard_def (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    delPezzoRealPicard r σ = LinearMap.ker (σ.toLinearMap - LinearMap.id) := rfl
/-- Membership in `delPezzoRealPicard r σ` is equivalent to $\sigma(x) = x$. -/
@[simp, grind =] theorem mem_delPezzoRealPicard_iff {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))} {x : ℤ × (Fin r → ℤ)} :
    x ∈ delPezzoRealPicard r σ ↔ σ x = x := by
  rw [delPezzoRealPicard_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.id_apply, sub_eq_zero]
/-- For every real involution $\sigma$, $K_r$ lies in `delPezzoRealPicard r σ`. -/
theorem delPezzoCanonical_mem_realPicard {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) : delPezzoCanonical r ∈ delPezzoRealPicard r σ :=
  mem_delPezzoRealPicard_iff.mpr hσ.map_canonical
/-- For every real involution $\sigma$, $-K_r$ lies in `delPezzoRealPicard r σ`. -/
theorem delPezzoAnticanonical_mem_realPicard {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) : delPezzoAnticanonical r ∈ delPezzoRealPicard r σ :=
  mem_delPezzoRealPicard_iff.mpr hσ.map_anticanonical
/-- For every real involution $\sigma$, $x + \sigma(x)$ lies in `delPezzoRealPicard r σ`. -/
theorem add_map_mem_delPezzoRealPicard {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (x : ℤ × (Fin r → ℤ)) :
    x + σ x ∈ delPezzoRealPicard r σ := by
  rw [mem_delPezzoRealPicard_iff, map_add, hσ.involutive, add_comm]

/-- The set of real $(-1)$-curves
$\mathcal{E}(r)^\sigma := \{D \in \mathcal{E}(r) : \sigma D = D\}$. -/
def delPezzoRealMinusOneSet (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) : Set (ℤ × (Fin r → ℤ)) :=
  {D | IsDelPezzoMinusOne r D ∧ σ D = D}
/-- Definitional unfolding of `delPezzoRealMinusOneSet r σ`. -/
theorem delPezzoRealMinusOneSet_def (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    delPezzoRealMinusOneSet r σ = {D | IsDelPezzoMinusOne r D ∧ σ D = D} := rfl
/-- Membership criterion for `delPezzoRealMinusOneSet r σ`. -/
@[simp, grind =] theorem mem_delPezzoRealMinusOneSet_iff {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))} {D : ℤ × (Fin r → ℤ)} :
    D ∈ delPezzoRealMinusOneSet r σ ↔ IsDelPezzoMinusOne r D ∧ σ D = D := Iff.rfl
/-- Explicit finite set of real $(-1)$-curves obtained by filtering `delPezzoMinusOneFinset r`. -/
def delPezzoRealMinusOneFinset (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) : Finset (ℤ × (Fin r → ℤ)) :=
  (delPezzoMinusOneFinset r).filter fun D ↦ σ D = D
/-- Definitional unfolding of `delPezzoRealMinusOneFinset r σ`. -/
theorem delPezzoRealMinusOneFinset_def (r : ℕ)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    delPezzoRealMinusOneFinset r σ = (delPezzoMinusOneFinset r).filter fun D ↦ σ D = D := rfl
/-- For $0 \le r \le 8$, `(delPezzoRealMinusOneFinset r σ : Set _)` equals
`delPezzoRealMinusOneSet r σ`. -/
@[simp, grind =] theorem coe_delPezzoRealMinusOneFinset {r : ℕ} (hr : r ≤ 8)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    (delPezzoRealMinusOneFinset r σ : Set (ℤ × (Fin r → ℤ))) = delPezzoRealMinusOneSet r σ := by
  ext D; simp [delPezzoRealMinusOneFinset_def, mem_delPezzoMinusOneFinset_iff hr]
/-- For $0 \le r \le 8$, membership in `delPezzoRealMinusOneFinset r σ` characterizes real
$(-1)$-classes. -/
@[simp, grind =] theorem mem_delPezzoRealMinusOneFinset_iff {r : ℕ} (hr : r ≤ 8)
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))} {D : ℤ × (Fin r → ℤ)} :
    D ∈ delPezzoRealMinusOneFinset r σ ↔ IsDelPezzoMinusOne r D ∧ σ D = D := by
  rw [← Finset.mem_coe, coe_delPezzoRealMinusOneFinset hr σ, mem_delPezzoRealMinusOneSet_iff]
/-- For $0 \le r \le 8$, the set of real $(-1)$-curves is finite. -/
theorem finite_delPezzoRealMinusOneSet {r : ℕ} (hr : r ≤ 8)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    (delPezzoRealMinusOneSet r σ).Finite := by
  rw [← coe_delPezzoRealMinusOneFinset hr σ]; exact Finset.finite_toSet _
/-- For $0 \le r \le 8$, `Set.ncard` of `delPezzoRealMinusOneSet r σ` equals the finset
cardinality. -/
theorem ncard_delPezzoRealMinusOneSet_eq_card {r : ℕ} (hr : r ≤ 8)
    (σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))) :
    (delPezzoRealMinusOneSet r σ).ncard = (delPezzoRealMinusOneFinset r σ).card := by
  rw [← coe_delPezzoRealMinusOneFinset hr σ, Set.ncard_coe_finset]

end RealInvolutions

/-! ### 2. Canonical $(a, b)$-point-blowup involution, real Picard basis, and real $(-1)$-counts -/

section BlowupInvolution

/-- Index involution on `Fin (a + 2 * b)` fixing $0, \dots, a - 1$ and swapping each conjugate
pair $a + 2 k \leftrightarrow a + 2 k + 1$ ($0 \le k < b$). -/
def delPezzoBlowupPerm (a b : ℕ) : Equiv.Perm (Fin (a + 2 * b)) where
  toFun i :=
    if h1 : i.val < a then i
    else if h2 : (i.val - a) % 2 = 0 then ⟨i.val + 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  invFun i :=
    if h1 : i.val < a then i
    else if h2 : (i.val - a) % 2 = 0 then ⟨i.val + 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  left_inv i := by
    dsimp
    by_cases h1 : i.val < a
    · simp [h1]
    · by_cases h2 : (i.val - a) % 2 = 0
      · have h1' : ¬ i.val + 1 < a := by omega
        have h2' : ¬ (i.val + 1 - a) % 2 = 0 := by omega
        simp only [h1, h2, h1', h2', ↓reduceDIte]
        exact Fin.ext rfl
      · have h1' : ¬ i.val - 1 < a := by omega
        have h2' : (i.val - 1 - a) % 2 = 0 := by omega
        simp only [h1, h2, h1', h2', ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
  right_inv i := by
    dsimp
    by_cases h1 : i.val < a
    · simp [h1]
    · by_cases h2 : (i.val - a) % 2 = 0
      · have h1' : ¬ i.val + 1 < a := by omega
        have h2' : ¬ (i.val + 1 - a) % 2 = 0 := by omega
        simp only [h1, h2, h1', h2', ↓reduceDIte]
        exact Fin.ext rfl
      · have h1' : ¬ i.val - 1 < a := by omega
        have h2' : (i.val - 1 - a) % 2 = 0 := by omega
        simp only [h1, h2, h1', h2', ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)

/-- The permutation `delPezzoBlowupPerm a b` is involutive. -/
@[simp, grind =] theorem delPezzoBlowupPerm_involutive (a b : ℕ) (i : Fin (a + 2 * b)) :
    delPezzoBlowupPerm a b (delPezzoBlowupPerm a b i) = i :=
  (delPezzoBlowupPerm a b).left_inv i
/-- The inverse of `delPezzoBlowupPerm a b` is itself. -/
@[simp, grind =] theorem delPezzoBlowupPerm_symm (a b : ℕ) :
    (delPezzoBlowupPerm a b).symm = delPezzoBlowupPerm a b := rfl
/-- `delPezzoBlowupPerm a b` fixes every real index $i < a$. -/
theorem delPezzoBlowupPerm_of_lt {a b : ℕ} {i : Fin (a + 2 * b)} (hi : i.val < a) :
    delPezzoBlowupPerm a b i = i := by
  change (if h1 : i.val < a then i else _) = i; simp [hi]
/-- `delPezzoBlowupPerm a b` sends $a + 2 k$ to $a + 2 k + 1$. -/
theorem delPezzoBlowupPerm_pair_even {a b : ℕ} (k : Fin b) :
    delPezzoBlowupPerm a b ⟨a + 2 * k.val, by omega⟩ = ⟨a + 2 * k.val + 1, by omega⟩ := by
  change (if h1 : a + 2 * k.val < a then _ else
    if h2 : (a + 2 * k.val - a) % 2 = 0 then _ else _) = _
  have h1 : ¬ a + 2 * k.val < a := by omega
  have h2 : (a + 2 * k.val - a) % 2 = 0 := by omega
  simp only [h1, h2, ↓reduceDIte]
/-- `delPezzoBlowupPerm a b` sends $a + 2 k + 1$ to $a + 2 k$. -/
theorem delPezzoBlowupPerm_pair_odd {a b : ℕ} (k : Fin b) :
    delPezzoBlowupPerm a b ⟨a + 2 * k.val + 1, by omega⟩ = ⟨a + 2 * k.val, by omega⟩ := by
  change (if h1 : a + 2 * k.val + 1 < a then _ else
    if h2 : (a + 2 * k.val + 1 - a) % 2 = 0 then _ else _) = _
  have h1 : ¬ a + 2 * k.val + 1 < a := by omega
  have h2 : ¬ (a + 2 * k.val + 1 - a) % 2 = 0 := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact Fin.ext rfl
/-- An index is fixed by `delPezzoBlowupPerm a b` if and only if $i < a$. -/
@[simp] theorem delPezzoBlowupPerm_eq_self_iff {a b : ℕ} {i : Fin (a + 2 * b)} :
    delPezzoBlowupPerm a b i = i ↔ i.val < a := by
  refine ⟨fun h ↦ ?_, delPezzoBlowupPerm_of_lt⟩
  change (if h1 : i.val < a then i else _) = i at h
  split_ifs at h with h1 h2
  · exact h1
  · have := congrArg Fin.val h; simp at this
  · have := congrArg Fin.val h; simp at this; omega

/-- Canonical point-blowup real involution on $\mathbb{I}_{1, a + 2 b}$ fixing $H$ and the first
$a$ real exceptional classes while swapping the $b$ conjugate exceptional pairs. -/
def delPezzoBlowupInvolution (a b : ℕ) :
    (ℤ × (Fin (a + 2 * b) → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin (a + 2 * b) → ℤ)) where
  toFun v := (v.1, v.2 ∘ delPezzoBlowupPerm a b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := (v.1, v.2 ∘ delPezzoBlowupPerm a b)
  left_inv v := Prod.ext rfl (funext fun i ↦ by simp [Function.comp])
  right_inv v := Prod.ext rfl (funext fun i ↦ by simp [Function.comp])
/-- Evaluation formula for `delPezzoBlowupInvolution a b`. -/
@[simp, grind =] theorem delPezzoBlowupInvolution_apply (a b : ℕ)
    (v : ℤ × (Fin (a + 2 * b) → ℤ)) :
    delPezzoBlowupInvolution a b v = (v.1, v.2 ∘ delPezzoBlowupPerm a b) := rfl
/-- The inverse of `delPezzoBlowupInvolution a b` is itself. -/
@[simp, grind =] theorem delPezzoBlowupInvolution_symm (a b : ℕ) :
    (delPezzoBlowupInvolution a b).symm = delPezzoBlowupInvolution a b := rfl

/-- For every $a, b \in \mathbb{N}$, `delPezzoBlowupInvolution a b` is a real involution on
$\mathbb{I}_{1, a + 2 b}$. -/
theorem isDelPezzoRealInvolution_delPezzoBlowupInvolution (a b : ℕ) :
    IsDelPezzoRealInvolution (a + 2 * b) (delPezzoBlowupInvolution a b) := by
  refine ⟨fun v ↦ Prod.ext rfl (funext fun i ↦ by simp [Function.comp]), fun u v ↦ ?_,
    Prod.ext rfl (funext fun _ ↦ rfl)⟩
  simp only [delPezzoForm_apply, delPezzoBlowupInvolution_apply, Function.comp_apply]
  congr 1; exact Equiv.sum_comp (delPezzoBlowupPerm a b) fun i ↦ u.2 i * v.2 i

private lemma blowupPerm_val_div (a b : ℕ) (i : Fin (a + 2 * b)) :
    ((delPezzoBlowupPerm a b i).val < a ↔ i.val < a) ∧
      (¬ i.val < a → ((delPezzoBlowupPerm a b i).val - a) / 2 = (i.val - a) / 2) := by
  by_cases hi : i.val < a
  · rw [delPezzoBlowupPerm_of_lt hi]; exact ⟨Iff.rfl, fun h ↦ (h hi).elim⟩
  · by_cases hmod : (i.val - a) % 2 = 0
    · have hi' : i = ⟨a + 2 * ((i.val - a) / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      have hp := delPezzoBlowupPerm_pair_even (a := a) (b := b) ⟨(i.val - a) / 2, by omega⟩
      rw [← hi'] at hp; rw [hp]; dsimp; exact ⟨by omega, fun _ ↦ by omega⟩
    · have hi' : i = ⟨a + 2 * ((i.val - a) / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hp := delPezzoBlowupPerm_pair_odd (a := a) (b := b) ⟨(i.val - a) / 2, by omega⟩
      rw [← hi'] at hp; rw [hp]; dsimp; exact ⟨by omega, fun _ ↦ by omega⟩

/-- Explicit $\mathbb{Z}$-linear isomorphism identifying `Fin (1 + a + b) → ℤ` with the real
Picard sublattice `delPezzoRealPicard (a + 2 * b) (delPezzoBlowupInvolution a b)`. -/
def delPezzoBlowupRealEquiv (a b : ℕ) :
    (Fin (1 + a + b) → ℤ) ≃ₗ[ℤ]
      delPezzoRealPicard (a + 2 * b) (delPezzoBlowupInvolution a b) where
  toFun c :=
    ⟨(c ⟨0, by omega⟩, fun i ↦
        if h : i.val < a then c ⟨1 + i.val, by omega⟩
        else c ⟨1 + a + (i.val - a) / 2, by omega⟩), by
      rw [mem_delPezzoRealPicard_iff]
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp only [delPezzoBlowupInvolution_apply, Function.comp_apply]
      obtain ⟨hlt, hdiv⟩ := blowupPerm_val_div a b i
      by_cases hi : i.val < a
      · have hp : delPezzoBlowupPerm a b i = i := delPezzoBlowupPerm_of_lt hi
        simp [hp, hi]
      · have hp : ¬ (delPezzoBlowupPerm a b i).val < a := fun h ↦ hi (hlt.mp h)
        simp only [hi, hp, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; rw [hdiv hi])⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext; refine Prod.ext rfl (funext fun i ↦ ?_); dsimp; split_ifs <;> rfl
  map_smul' m c := by
    apply Subtype.ext; refine Prod.ext rfl (funext fun i ↦ ?_); dsimp; split_ifs <;> rfl
  invFun v j :=
    if h0 : j.val = 0 then v.1.1
    else if h1 : j.val < 1 + a then v.1.2 ⟨j.val - 1, by omega⟩
    else v.1.2 ⟨a + 2 * (j.val - 1 - a), by omega⟩
  left_inv c := by
    ext j; dsimp
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases h1 : j.val < 1 + a
      · have hlt : j.val - 1 < a := by omega
        simp only [h0, h1, hlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      · have hge : ¬ a + 2 * (j.val - 1 - a) < a := by omega
        simp only [h0, h1, hge, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv v := by
    apply Subtype.ext
    refine Prod.ext (by simp) (funext fun i ↦ ?_)
    have hv : ∀ x : Fin (a + 2 * b), v.1.2 (delPezzoBlowupPerm a b x) = v.1.2 x := fun x ↦
      congr_fun (congrArg Prod.snd (mem_delPezzoRealPicard_iff.mp v.2)) x
    dsimp
    by_cases hi : i.val < a
    · have h0 : ¬ 1 + i.val = 0 := by omega
      have h1 : 1 + i.val < 1 + a := by omega
      simp only [hi, h0, h1, ↓reduceDIte]
      exact congrArg v.1.2 (Fin.ext (by dsimp; omega))
    · have h0 : ¬ 1 + a + (i.val - a) / 2 = 0 := by omega
      have h1 : ¬ 1 + a + (i.val - a) / 2 < 1 + a := by omega
      simp only [hi, h0, h1, ↓reduceDIte]
      by_cases hmod : (i.val - a) % 2 = 0
      · exact congrArg v.1.2 (Fin.ext (by dsimp; omega))
      · have hpair : delPezzoBlowupPerm a b i = ⟨a + 2 * ((i.val - a) / 2), by omega⟩ := by
          have := delPezzoBlowupPerm_pair_odd (a := a) (b := b) ⟨(i.val - a) / 2, by omega⟩
          convert this using 2; exact Fin.ext (by dsimp; omega)
        rw [show (⟨a + 2 * (1 + a + (i.val - a) / 2 - 1 - a), _⟩ : Fin (a + 2 * b)) =
            delPezzoBlowupPerm a b i by rw [hpair]; exact Fin.ext (by dsimp; omega)]
        exact hv i

/-- Canonical $\mathbb{Z}$-basis of `delPezzoRealPicard (a + 2 * b) (delPezzoBlowupInvolution a b)`
indexed by `Fin (1 + a + b)`. -/
noncomputable def delPezzoBlowupRealBasis (a b : ℕ) :
    Module.Basis (Fin (1 + a + b)) ℤ
      (delPezzoRealPicard (a + 2 * b) (delPezzoBlowupInvolution a b)) :=
  Module.Basis.ofRepr
    ((delPezzoBlowupRealEquiv a b).symm.trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (1 + a + b))).symm)

/-- The real Picard sublattice of $\mathbb{P}^2(a, 2 b)$ has exact $\mathbb{Z}$-rank
$1 + a + b$. -/
theorem finrank_delPezzoRealPicard_blowup (a b : ℕ) :
    Module.finrank ℤ
      (delPezzoRealPicard (a + 2 * b) (delPezzoBlowupInvolution a b)) = 1 + a + b := by
  rw [Module.finrank_eq_card_basis (delPezzoBlowupRealBasis a b), Fintype.card_fin]

private lemma card_invariant_powersetCard (a b k : ℕ) :
    (((Finset.univ : Finset (Fin (a + 2 * b))).powersetCard k).filter fun s ↦
        ∀ i : Fin (a + 2 * b), delPezzoBlowupPerm a b i ∈ s ↔ i ∈ s).card =
      (((Finset.univ : Finset (Fin a)).powerset ×ˢ
          (Finset.univ : Finset (Fin b)).powerset).filter fun p ↦
        p.1.card + 2 * p.2.card = k).card := by
  let f : Finset (Fin (a + 2 * b)) → Finset (Fin a) × Finset (Fin b) := fun s ↦
    (Finset.univ.filter fun i : Fin a ↦ (⟨i.val, by omega⟩ : Fin (a + 2 * b)) ∈ s,
      Finset.univ.filter fun j : Fin b ↦ (⟨a + 2 * j.val, by omega⟩ : Fin (a + 2 * b)) ∈ s)
  let g : Finset (Fin a) × Finset (Fin b) → Finset (Fin (a + 2 * b)) := fun p ↦
    Finset.univ.filter fun i : Fin (a + 2 * b) ↦
      if h : i.val < a then ⟨i.val, h⟩ ∈ p.1 else ⟨(i.val - a) / 2, by omega⟩ ∈ p.2
  have hg_card : ∀ p : Finset (Fin a) × Finset (Fin b), (g p).card = p.1.card + 2 * p.2.card := by
    intro p
    let e0 : Fin a ↪ Fin (a + 2 * b) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let e1 : Fin b ↪ Fin (a + 2 * b) :=
      ⟨fun j ↦ ⟨a + 2 * j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega)⟩
    let e2 : Fin b ↪ Fin (a + 2 * b) :=
      ⟨fun j ↦ ⟨a + 2 * j.val + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega)⟩
    have he0 : ∀ x : Fin a, (e0 x).val = x.val := fun _ ↦ rfl
    have he1 : ∀ x : Fin b, (e1 x).val = a + 2 * x.val := fun _ ↦ rfl
    have he2 : ∀ x : Fin b, (e2 x).val = a + 2 * x.val + 1 := fun _ ↦ rfl
    have hEq : g p = p.1.map e0 ∪ (p.2.map e1 ∪ p.2.map e2) := by
      ext i
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      by_cases hi : i.val < a
      · simp only [hi, ↓reduceDIte]
        refine ⟨fun h ↦ Or.inl ⟨⟨i.val, hi⟩, h, Fin.ext (he0 _)⟩, ?_⟩
        rintro (⟨x, hx, hxi⟩ | ⟨x, _, hxi⟩ | ⟨x, _, hxi⟩)
        · convert hx using 1; exact Fin.ext ((he0 x).symm.trans (congrArg Fin.val hxi)).symm
        · have := (he1 x).symm.trans (congrArg Fin.val hxi); omega
        · have := (he2 x).symm.trans (congrArg Fin.val hxi); omega
      · simp only [hi, ↓reduceDIte]
        refine ⟨fun h ↦ Or.inr ?_, ?_⟩
        · by_cases hmod : (i.val - a) % 2 = 0
          · exact Or.inl ⟨⟨(i.val - a) / 2, by omega⟩, h, Fin.ext (by rw [he1]; dsimp; omega)⟩
          · exact Or.inr ⟨⟨(i.val - a) / 2, by omega⟩, h, Fin.ext (by rw [he2]; dsimp; omega)⟩
        · rintro (⟨x, _, hxi⟩ | ⟨x, hx, hxi⟩ | ⟨x, hx, hxi⟩)
          · have := (he0 x).symm.trans (congrArg Fin.val hxi); omega
          · have hval := (he1 x).symm.trans (congrArg Fin.val hxi)
            convert hx using 1; exact Fin.ext (by dsimp; omega)
          · have hval := (he2 x).symm.trans (congrArg Fin.val hxi)
            convert hx using 1; exact Fin.ext (by dsimp; omega)
    have hd12 : Disjoint (p.2.map e1) (p.2.map e2) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      rcases Finset.mem_map.mp hi1 with ⟨x, _, rfl⟩
      rcases Finset.mem_map.mp hi2 with ⟨y, _, h⟩
      have := (he2 y).symm.trans ((congrArg Fin.val h).trans (he1 x)); omega
    have hd0 : Disjoint (p.1.map e0) (p.2.map e1 ∪ p.2.map e2) := by
      rw [Finset.disjoint_left]; intro i hi0 hi12
      rcases Finset.mem_map.mp hi0 with ⟨x, _, rfl⟩
      rcases Finset.mem_union.mp hi12 with hi1 | hi2
      · rcases Finset.mem_map.mp hi1 with ⟨y, _, h⟩
        have := (he1 y).symm.trans ((congrArg Fin.val h).trans (he0 x)); omega
      · rcases Finset.mem_map.mp hi2 with ⟨y, _, h⟩
        have := (he2 y).symm.trans ((congrArg Fin.val h).trans (he0 x)); omega
    rw [hEq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
      Finset.card_map, Finset.card_map, Finset.card_map]; omega
  have hgf : ∀ s, (∀ i : Fin (a + 2 * b), delPezzoBlowupPerm a b i ∈ s ↔ i ∈ s) →
      g (f s) = s := by
    intro s hs; ext i
    simp only [g, f, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i.val < a
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      by_cases hmod : (i.val - a) % 2 = 0
      · convert Iff.rfl using 2; exact Fin.ext (by dsimp; omega)
      · have hp : delPezzoBlowupPerm a b i = ⟨a + 2 * ((i.val - a) / 2), by omega⟩ := by
          have := delPezzoBlowupPerm_pair_odd (a := a) (b := b) ⟨(i.val - a) / 2, by omega⟩
          convert this using 2; exact Fin.ext (by dsimp; omega)
        rw [← hp]; exact hs i
  have hfg : ∀ p : Finset (Fin a) × Finset (Fin b), f (g p) = p := by
    intro p; apply Prod.ext <;> ext i
    · simp [f, g]
    · simp only [f, g, Finset.mem_filter, Finset.mem_univ, true_and]
      have hge : ¬ a + 2 * i.val < a := by omega
      simp only [hge, ↓reduceDIte]; convert Iff.rfl using 2; exact Fin.ext (by dsimp; omega)
  have hg_inv : ∀ p (i : Fin (a + 2 * b)), delPezzoBlowupPerm a b i ∈ g p ↔ i ∈ g p := by
    intro p i
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hlt, hdiv⟩ := blowupPerm_val_div a b i
    by_cases hi : i.val < a
    · simp [delPezzoBlowupPerm_of_lt hi, hi]
    · have hp : ¬ (delPezzoBlowupPerm a b i).val < a := fun h ↦ hi (hlt.mp h)
      simp only [hi, hp, ↓reduceDIte]; convert Iff.rfl using 2; exact Fin.ext (hdiv hi).symm
  refine Finset.card_bij (fun s _ ↦ f s) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
    (fun p hp ↦ ?_)
  · rcases Finset.mem_filter.mp hs with ⟨hs_pc, hs_inv⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨⟨Finset.subset_univ _, Finset.subset_univ _⟩, ?_⟩
    rw [← hg_card (f s), hgf s hs_inv, (Finset.mem_powersetCard.mp hs_pc).2]
  · rw [← hgf s₁ (Finset.mem_filter.mp hs₁).2, ← hgf s₂ (Finset.mem_filter.mp hs₂).2, h]
  · rcases Finset.mem_filter.mp hp with ⟨_, hp_card⟩
    refine ⟨g p, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [hg_card, hp_card]⟩, hg_inv p⟩, hfg p⟩

private lemma card_pair_sum_eq (a b : ℕ) :
    (((Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin b)).powerset).filter
      fun p ↦ p.1.card + 2 * p.2.card = 1).card = a ∧
    (((Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin b)).powerset).filter
      fun p ↦ p.1.card + 2 * p.2.card = 2).card = a.choose 2 + b ∧
    (((Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin b)).powerset).filter
      fun p ↦ p.1.card + 2 * p.2.card = 5).card = a.choose 5 + b * a.choose 3 + b.choose 2 * a := by
  let P := fun i j ↦ (Finset.univ : Finset (Fin a)).powersetCard i ×ˢ
    (Finset.univ : Finset (Fin b)).powersetCard j
  have hP_card : ∀ i j, (P i j).card = a.choose i * b.choose j := fun i j ↦ by
    simp [P]
  have hdisj : ∀ {i₁ j₁ i₂ j₂}, j₁ ≠ j₂ → Disjoint (P i₁ j₁) (P i₂ j₂) := by
    intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro ⟨s, t⟩ h1 h2
    simp only [P, Finset.mem_product, Finset.mem_powersetCard] at h1 h2; omega
  refine ⟨?_, ?_, ?_⟩
  · have hEq : (((Finset.univ : Finset (Fin a)).powerset ×ˢ
        (Finset.univ : Finset (Fin b)).powerset).filter fun p ↦ p.1.card + 2 * p.2.card = 1) =
        P 1 0 := by
      ext ⟨s, t⟩; simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]; omega
    rw [hEq, hP_card]; simp
  · have hEq : (((Finset.univ : Finset (Fin a)).powerset ×ˢ
        (Finset.univ : Finset (Fin b)).powerset).filter fun p ↦ p.1.card + 2 * p.2.card = 2) =
        P 2 0 ∪ P 0 1 := by
      ext ⟨s, t⟩; simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
        Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ, true_and]; omega
    rw [hEq, Finset.card_union_of_disjoint (hdisj (by decide)), hP_card, hP_card]; simp
  · have hEq : (((Finset.univ : Finset (Fin a)).powerset ×ˢ
        (Finset.univ : Finset (Fin b)).powerset).filter fun p ↦ p.1.card + 2 * p.2.card = 5) =
        P 5 0 ∪ P 3 1 ∪ P 1 2 := by
      ext ⟨s, t⟩; simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
        Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ, true_and]; omega
    have hd : Disjoint (P 5 0 ∪ P 3 1) (P 1 2) :=
      Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩
    rw [hEq, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint (hdisj (by decide)),
      hP_card, hP_card, hP_card]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, mul_one]; ring

private lemma card_realMinusOne_slice_blowup (a b k : ℕ) (d ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hk_valid : ∀ s : Finset (Fin (a + 2 * b)), s.card = k →
      IsDelPezzoMinusOne (a + 2 * b) (d, fun i ↦ if i ∈ s then ε else 0))
    (hk_char : ∀ c : Fin (a + 2 * b) → ℤ, IsDelPezzoMinusOne (a + 2 * b) (d, c) →
      ∃ s : Finset (Fin (a + 2 * b)), s.card = k ∧ ∀ i, c i = if i ∈ s then ε else 0)
    (hr : a + 2 * b ≤ 8) :
    ((delPezzoRealMinusOneFinset (a + 2 * b) (delPezzoBlowupInvolution a b)).filter
      fun v ↦ v.1 = d).card =
    (((Finset.univ : Finset (Fin (a + 2 * b))).powersetCard k).filter fun s ↦
      ∀ i : Fin (a + 2 * b), delPezzoBlowupPerm a b i ∈ s ↔ i ∈ s).card := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  refine Finset.card_bij
    (fun v _ ↦ Finset.univ.filter fun i : Fin (a + 2 * b) ↦ v.2 i = ε)
    (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun s hs ↦ ?_)
  · rcases Finset.mem_filter.mp hv with ⟨hrm, rfl⟩
    obtain ⟨hm1, hfix⟩ := (mem_delPezzoRealMinusOneFinset_iff hr).mp hrm
    obtain ⟨s, hsc, hvs⟩ := hk_char v.2 hm1
    have hfeq : (Finset.univ.filter fun i : Fin (a + 2 * b) ↦ v.2 i = ε) = s := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvs i]
      by_cases his : i ∈ s <;> simp [his, hε0.symm]
    rw [hfeq, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hsc⟩, fun i ↦ ?_⟩
    have hfix_i := congr_fun (congrArg Prod.snd hfix) i
    simp only [delPezzoBlowupInvolution_apply, Function.comp_apply, hvs] at hfix_i
    by_cases h1 : delPezzoBlowupPerm a b i ∈ s <;> by_cases h2 : i ∈ s <;>
      simp [h1, h2, hε0, hε0.symm] at hfix_i ⊢
  · rcases Finset.mem_filter.mp hv₁ with ⟨hrm₁, hd₁⟩
    rcases Finset.mem_filter.mp hv₂ with ⟨hrm₂, hd₂⟩
    obtain ⟨hm₁, _⟩ := (mem_delPezzoRealMinusOneFinset_iff hr).mp hrm₁
    obtain ⟨hm₂, _⟩ := (mem_delPezzoRealMinusOneFinset_iff hr).mp hrm₂
    obtain ⟨s₁, _, hs₁⟩ := hk_char v₁.2 (by rwa [← hd₁])
    obtain ⟨s₂, _, hs₂⟩ := hk_char v₂.2 (by rwa [← hd₂])
    refine Prod.ext (hd₁.trans hd₂.symm) (funext fun i ↦ ?_)
    have hi : (v₁.2 i = ε) ↔ (v₂.2 i = ε) := by simpa using Finset.ext_iff.mp h i
    rw [hs₁ i, hs₂ i] at hi ⊢
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [h1, h2, hε0.symm] at hi ⊢
  · rcases Finset.mem_filter.mp hs with ⟨hs_pc, hs_inv⟩
    let v : ℤ × (Fin (a + 2 * b) → ℤ) := (d, fun i ↦ if i ∈ s then ε else 0)
    have hvm : IsDelPezzoMinusOne (a + 2 * b) v := hk_valid s (Finset.mem_powersetCard.mp hs_pc).2
    have hvfix : delPezzoBlowupInvolution a b v = v := by
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp only [v, delPezzoBlowupInvolution_apply, Function.comp_apply]
      by_cases h1 : i ∈ s
      · simp [h1, (hs_inv i).mpr h1]
      · simp [h1, mt (hs_inv i).mp h1]
    refine ⟨v, Finset.mem_filter.mpr
      ⟨(mem_delPezzoRealMinusOneFinset_iff hr).mpr ⟨hvm, hvfix⟩, rfl⟩, ?_⟩
    ext i; simp only [v, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s <;> simp [hi, hε0.symm]

private lemma isDelPezzoMinusOne_indicator_char {r k : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {c : Fin r → ℤ} (hs1 : ε * ∑ i : Fin r, c i = k) (hs2 : ∑ i : Fin r, c i ^ 2 = k) :
    ∃ s : Finset (Fin r), s.card = k ∧ ∀ i : Fin r, c i = if i ∈ s then ε else 0 := by
  let b : Fin r → ℤ := fun i ↦ -ε * c i
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hb1 : ∑ i : Fin r, b i = -(k : ℤ) := by
    rw [show ∑ i : Fin r, b i = -ε * ∑ i : Fin r, c i by
      simp [b, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]]; linear_combination -hs1
  have hb2 : ∑ i : Fin r, b i ^ 2 = (k : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ show b i ^ 2 = c i ^ 2 by
      dsimp [b]; linear_combination c i ^ 2 * hε2, hs2]
  have hsum0 : ∑ i : Fin r, b i * (b i + 1) = 0 := by
    rw [show ∑ i : Fin r, b i * (b i + 1) = (∑ i : Fin r, b i ^ 2) + ∑ i : Fin r, b i by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hb1, hb2]; omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    show 0 ≤ b i * (b i + 1) by simpa using Int.zero_le_mul_sub_units (-1) (b i)).mp hsum0
  let s : Finset (Fin r) := Finset.univ.filter fun i ↦ b i = -1
  have hb_eq : ∀ i : Fin r, b i = if i ∈ s then -1 else 0 := fun i ↦ by
    rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h0 | h1
    · simp [s, h0]
    · have hm1 : b i = -1 := by omega
      simp [s, hm1]
  have hcard : s.card = k := by
    have : ∑ i : Fin r, b i = -(s.card : ℤ) := by
      conv_lhs => arg 2; ext i; rw [hb_eq i]
      simp
    omega
  refine ⟨s, hcard, fun i ↦ ?_⟩
  have hi := hb_eq i; dsimp [b] at hi
  rcases hε with rfl | rfl <;> (by_cases his : i ∈ s <;> simp [his] at hi ⊢ <;> omega)

/-- Closed-form count of real $(-1)$-curves on $\mathbb{P}^2(a, 2 b)$ for all $a + 2 b \le 6$
(degree $3 \le d \le 9$):
$|\mathcal{E}(a + 2 b)^{\sigma_{a, b}}| = a + (\binom{a}{2} + b) + (\binom{a}{5} + b \binom{a}{3} +
\binom{b}{2} a)$. -/
theorem card_delPezzoRealMinusOneFinset_blowup {a b : ℕ} (h : a + 2 * b ≤ 6) :
    (delPezzoRealMinusOneFinset (a + 2 * b) (delPezzoBlowupInvolution a b)).card =
      a + (a.choose 2 + b) + (a.choose 5 + b * a.choose 3 + b.choose 2 * a) := by
  have hr : a + 2 * b ≤ 8 := by omega
  let S := delPezzoRealMinusOneFinset (a + 2 * b) (delPezzoBlowupInvolution a b)
  let S₀ := S.filter fun v ↦ v.1 = 0
  let S₁ := S.filter fun v ↦ v.1 = 1
  let S₂ := S.filter fun v ↦ v.1 = 2
  have hpart : S = S₀ ∪ S₁ ∪ S₂ := by
    ext ⟨d, c⟩; simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hq := quadratic_le_zero_of_isDelPezzoMinusOne
        ((mem_delPezzoRealMinusOneFinset_iff hr).mp hv).1
      have hr6 : ((a + 2 * b : ℕ) : ℤ) ≤ 6 := by exact_mod_cast h
      have hbd : 3 * d ^ 2 - 6 * d - 5 ≤ 0 := by nlinarith [sq_nonneg d]
      have hd_lo : 0 ≤ d := by nlinarith
      have hd_hi : d ≤ 2 := by nlinarith
      interval_cases d
      · exact Or.inl (Or.inl ⟨hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨hv, rfl⟩)
      · exact Or.inr ⟨hv, rfl⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hd01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro v h0 h1; simp only [S₀, S₁, Finset.mem_filter] at h0 h1; omega
  have hd012 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]; intro v h01 h2
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
  have hvalid : ∀ (k : ℕ) (d ε : ℤ), (ε = 1 ∨ ε = -1) →
      d ^ 2 - (k : ℤ) = -1 → -3 * d - (k : ℤ) * ε = -1 →
      ∀ s : Finset (Fin (a + 2 * b)), s.card = k →
        IsDelPezzoMinusOne (a + 2 * b) (d, fun i ↦ if i ∈ s then ε else 0) := by
    intro k d ε hε h1 h2 s hsc
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    rw [isDelPezzoMinusOne_iff, delPezzoForm_apply, delPezzoForm_apply]
    simp only [delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul]
    have hsq : ∑ i : Fin (a + 2 * b), (if i ∈ s then ε else 0) * (if i ∈ s then ε else 0) =
        (k : ℤ) := by
      have : ∀ i : Fin (a + 2 * b), (if i ∈ s then ε else 0) * (if i ∈ s then ε else 0) =
          if i ∈ s then (1 : ℤ) else 0 := fun i ↦ by split_ifs <;> simp [hε2]
      simp [this, hsc]
    have hlin : ∑ i : Fin (a + 2 * b), (if i ∈ s then ε else 0) = (k : ℤ) * ε := by simp [hsc]
    rw [hsq, hlin]; exact ⟨by linear_combination h1, by linear_combination h2⟩
  obtain ⟨hp1, hp2, hp5⟩ := card_pair_sum_eq a b
  have hc0 : S₀.card = a := by
    rw [card_realMinusOne_slice_blowup a b 1 0 1 (Or.inl rfl)
      (hvalid 1 0 1 (Or.inl rfl) (by norm_num) (by norm_num))
      (fun c hc ↦ by
        obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hc
        exact isDelPezzoMinusOne_indicator_char (Or.inl rfl) (by omega) (by omega)) hr,
      card_invariant_powersetCard, hp1]
  have hc1 : S₁.card = a.choose 2 + b := by
    rw [card_realMinusOne_slice_blowup a b 2 1 (-1) (Or.inr rfl)
      (hvalid 2 1 (-1) (Or.inr rfl) (by norm_num) (by norm_num))
      (fun c hc ↦ by
        obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hc
        exact isDelPezzoMinusOne_indicator_char (Or.inr rfl) (by omega) (by omega)) hr,
      card_invariant_powersetCard, hp2]
  have hc2 : S₂.card = a.choose 5 + b * a.choose 3 + b.choose 2 * a := by
    rw [card_realMinusOne_slice_blowup a b 5 2 (-1) (Or.inr rfl)
      (hvalid 5 2 (-1) (Or.inr rfl) (by norm_num) (by norm_num))
      (fun c hc ↦ by
        obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hc
        exact isDelPezzoMinusOne_indicator_char (Or.inr rfl) (by omega) (by omega)) hr,
      card_invariant_powersetCard, hp5]
  change S.card = _
  rw [hpart, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]

/-- Closed-form `Set.ncard` of real $(-1)$-curves on $\mathbb{P}^2(a, 2 b)$ for $a + 2 b \le 6$. -/
theorem ncard_delPezzoRealMinusOneSet_blowup {a b : ℕ} (h : a + 2 * b ≤ 6) :
    (delPezzoRealMinusOneSet (a + 2 * b) (delPezzoBlowupInvolution a b)).ncard =
      a + (a.choose 2 + b) + (a.choose 5 + b * a.choose 3 + b.choose 2 * a) := by
  rw [ncard_delPezzoRealMinusOneSet_eq_card (by omega), card_delPezzoRealMinusOneFinset_blowup h]

/-- Complete table of exact real $(-1)$-curve counts on $\mathbb{P}^2(a, 2 b)$ for all $16$ pairs
$(a, b)$ with $a + 2 b \le 6$ (degrees $3 \le d \le 9$). -/
theorem ncard_delPezzoRealMinusOneSet_blowup_table :
    (delPezzoRealMinusOneSet (0 + 2 * 0) (delPezzoBlowupInvolution 0 0)).ncard = 0 ∧
    (delPezzoRealMinusOneSet (1 + 2 * 0) (delPezzoBlowupInvolution 1 0)).ncard = 1 ∧
    (delPezzoRealMinusOneSet (2 + 2 * 0) (delPezzoBlowupInvolution 2 0)).ncard = 3 ∧
    (delPezzoRealMinusOneSet (0 + 2 * 1) (delPezzoBlowupInvolution 0 1)).ncard = 1 ∧
    (delPezzoRealMinusOneSet (3 + 2 * 0) (delPezzoBlowupInvolution 3 0)).ncard = 6 ∧
    (delPezzoRealMinusOneSet (1 + 2 * 1) (delPezzoBlowupInvolution 1 1)).ncard = 2 ∧
    (delPezzoRealMinusOneSet (4 + 2 * 0) (delPezzoBlowupInvolution 4 0)).ncard = 10 ∧
    (delPezzoRealMinusOneSet (2 + 2 * 1) (delPezzoBlowupInvolution 2 1)).ncard = 4 ∧
    (delPezzoRealMinusOneSet (0 + 2 * 2) (delPezzoBlowupInvolution 0 2)).ncard = 2 ∧
    (delPezzoRealMinusOneSet (5 + 2 * 0) (delPezzoBlowupInvolution 5 0)).ncard = 16 ∧
    (delPezzoRealMinusOneSet (3 + 2 * 1) (delPezzoBlowupInvolution 3 1)).ncard = 8 ∧
    (delPezzoRealMinusOneSet (1 + 2 * 2) (delPezzoBlowupInvolution 1 2)).ncard = 4 ∧
    (delPezzoRealMinusOneSet (6 + 2 * 0) (delPezzoBlowupInvolution 6 0)).ncard = 27 ∧
    (delPezzoRealMinusOneSet (4 + 2 * 1) (delPezzoBlowupInvolution 4 1)).ncard = 15 ∧
    (delPezzoRealMinusOneSet (2 + 2 * 2) (delPezzoBlowupInvolution 2 2)).ncard = 7 ∧
    (delPezzoRealMinusOneSet (0 + 2 * 3) (delPezzoBlowupInvolution 0 3)).ncard = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ncard_delPezzoRealMinusOneSet_blowup (by decide)]; decide)

/-- On $\mathbb{P}^2(1, 2)$, the two real $(-1)$-curves are explicitly $E_0$ and
$H - E_1 - E_2$. -/
theorem delPezzoRealMinusOneFinset_one_one :
    delPezzoRealMinusOneFinset (1 + 2 * 1) (delPezzoBlowupInvolution 1 1) =
      {delPezzoExceptional 3 0,
        delPezzoHyperplane 3 - delPezzoExceptional 3 1 - delPezzoExceptional 3 2} := by
  have hp0 : delPezzoBlowupPerm 1 1 0 = 0 := delPezzoBlowupPerm_of_lt (by decide)
  have hp1 : delPezzoBlowupPerm 1 1 1 = 2 := delPezzoBlowupPerm_pair_even (a := 1) (b := 1) 0
  have hp2 : delPezzoBlowupPerm 1 1 2 = 1 := delPezzoBlowupPerm_pair_odd (a := 1) (b := 1) 0
  have hmem1 : delPezzoExceptional 3 0 ∈
      delPezzoRealMinusOneFinset (1 + 2 * 1) (delPezzoBlowupInvolution 1 1) := by
    rw [mem_delPezzoRealMinusOneFinset_iff (by decide)]
    refine ⟨isDelPezzoMinusOne_exceptional 3 0, Prod.ext rfl (funext fun i ↦ ?_)⟩
    change (delPezzoExceptional 3 0).2 (delPezzoBlowupPerm 1 1 i) = (delPezzoExceptional 3 0).2 i
    fin_cases i <;> simp [hp0, hp1, hp2]
  have hmem2 : delPezzoHyperplane 3 - delPezzoExceptional 3 1 - delPezzoExceptional 3 2 ∈
      delPezzoRealMinusOneFinset (1 + 2 * 1) (delPezzoBlowupInvolution 1 1) := by
    rw [mem_delPezzoRealMinusOneFinset_iff (by decide)]
    refine ⟨⟨by decide, by decide⟩, Prod.ext rfl (funext fun i ↦ ?_)⟩
    change (delPezzoHyperplane 3 - delPezzoExceptional 3 1 - delPezzoExceptional 3 2).2
      (delPezzoBlowupPerm 1 1 i) =
      (delPezzoHyperplane 3 - delPezzoExceptional 3 1 - delPezzoExceptional 3 2).2 i
    fin_cases i <;> simp [hp0, hp1, hp2]
  have hne : delPezzoExceptional 3 0 ≠
      delPezzoHyperplane 3 - delPezzoExceptional 3 1 - delPezzoExceptional 3 2 := by
    intro h; have := congrArg Prod.fst h; simp at this
  symm
  exact Finset.eq_of_subset_of_card_le (by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmem1
    · rw [Finset.mem_singleton.mp hx]; exact hmem2) (by
    rw [Finset.card_pair hne, card_delPezzoRealMinusOneFinset_blowup (by decide)]; decide)

end BlowupInvolution

/-! ### 3. Quadric lattices ($Q^{2, 2}$, $Q^{3, 1}$), blowups, and de Jonquières involutions -/

section QuadricAndDeJonquieres

/-- Hyperbolic quadric bilinear form $Q((a_1, b_1), (a_2, b_2)) = a_1 b_2 + b_1 a_2$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def quadricForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun u v ↦ u.1 * v.2 + u.2 * v.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
/-- Evaluation formula `quadricForm u v = u.1 * v.2 + u.2 * v.1`. -/
@[simp, grind =] theorem quadricForm_apply (u v : ℤ × ℤ) :
    quadricForm u v = u.1 * v.2 + u.2 * v.1 := rfl
/-- Symmetry of the hyperbolic quadric bilinear form. -/
theorem isSymm_quadricForm : quadricForm.IsSymm where
  eq u v := by simp only [quadricForm_apply]; ring
/-- Canonical class $K_Q = (-2, -2)$ on a smooth quadric surface. -/
def quadricCanonical : ℤ × ℤ := (-2, -2)
/-- Definitional unfolding of `quadricCanonical` as `(-2, -2)`. -/
theorem quadricCanonical_def : quadricCanonical = (-2, -2) := rfl
/-- Anticanonical class $-K_Q = (2, 2)$ on a smooth quadric surface. -/
def quadricAnticanonical : ℤ × ℤ := (2, 2)
/-- Definitional unfolding of `quadricAnticanonical` as `(2, 2)`. -/
theorem quadricAnticanonical_def : quadricAnticanonical = (2, 2) := rfl
/-- The canonical self-intersection on a smooth quadric is $K_Q^2 = 8$. -/
@[grind =] theorem quadricForm_canonical_self :
    quadricForm quadricCanonical quadricCanonical = 8 := by decide
/-- The hyperbolic quadric lattice is even: $Q(v, v) = 2 v_1 v_2$. -/
theorem even_quadricForm_self (v : ℤ × ℤ) : Even (quadricForm v v) :=
  ⟨v.1 * v.2, by simp only [quadricForm_apply]; ring⟩
/-- A smooth quadric surface contains no Castelnuovo $(-1)$-classes. -/
theorem not_isMinusOneClass_quadricForm (v : ℤ × ℤ) :
    ¬ quadricForm.IsMinusOneClass quadricCanonical v := by
  intro hv; obtain ⟨k, hk⟩ := even_quadricForm_self v
  rw [LinearMap.BilinForm.isMinusOneClass_iff] at hv; omega

/-- Split real involution $\mathrm{id}$ on
$\mathrm{Pic}(Q^{2, 2}) \cong \mathbb{Z} \times \mathbb{Z}$. -/
def quadricSplitInvolution : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) := LinearEquiv.refl ℤ (ℤ × ℤ)
/-- Definitional unfolding of `quadricSplitInvolution`. -/
theorem quadricSplitInvolution_def : quadricSplitInvolution = LinearEquiv.refl ℤ (ℤ × ℤ) := rfl
/-- Evaluation of `quadricSplitInvolution` is the identity. -/
@[simp, grind =] theorem quadricSplitInvolution_apply (v : ℤ × ℤ) :
    quadricSplitInvolution v = v := rfl
/-- Spherical real involution swapping the two rulings $(a, b) \mapsto (b, a)$ on $Q^{3, 1}$. -/
def quadricSphereInvolution : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) := LinearEquiv.prodComm ℤ ℤ ℤ
/-- Definitional unfolding of `quadricSphereInvolution`. -/
theorem quadricSphereInvolution_def : quadricSphereInvolution = LinearEquiv.prodComm ℤ ℤ ℤ := rfl
/-- Evaluation of `quadricSphereInvolution` swaps coordinates: $(a, b) \mapsto (b, a)$. -/
@[simp, grind =] theorem quadricSphereInvolution_apply (v : ℤ × ℤ) :
    quadricSphereInvolution v = (v.2, v.1) := rfl
/-- `quadricSphereInvolution` is an involutive $Q$-isometry fixing `quadricCanonical`. -/
theorem quadricSphereInvolution_properties :
    (∀ v, quadricSphereInvolution (quadricSphereInvolution v) = v) ∧
      (∀ u v, quadricForm (quadricSphereInvolution u) (quadricSphereInvolution v) =
        quadricForm u v) ∧
      quadricSphereInvolution quadricCanonical = quadricCanonical :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ by simp only [quadricForm_apply, quadricSphereInvolution_apply]; ring,
    rfl⟩
/-- The real Picard sublattice of the split quadric $Q^{2, 2}$ has $\mathbb{Z}$-rank $2$. -/
theorem finrank_ker_quadricSplitInvolution :
    Module.finrank ℤ (LinearMap.ker (quadricSplitInvolution.toLinearMap - LinearMap.id)) = 2 := by
  have hker : LinearMap.ker (quadricSplitInvolution.toLinearMap - LinearMap.id) = ⊤ := by
    ext v; simp
  rw [hker, finrank_top, Module.finrank_prod, Module.finrank_self]
/-- The real Picard sublattice of the sphere quadric $Q^{3, 1}$ has $\mathbb{Z}$-rank $1$. -/
theorem finrank_ker_quadricSphereInvolution :
    Module.finrank ℤ (LinearMap.ker (quadricSphereInvolution.toLinearMap - LinearMap.id)) = 1 := by
  let e : ℤ ≃ₗ[ℤ] LinearMap.ker (quadricSphereInvolution.toLinearMap - LinearMap.id) :=
    { toFun := fun c ↦ ⟨(c, c), by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
        exact sub_self _⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ v.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, b⟩, hv⟩ ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          sub_eq_zero, quadricSphereInvolution_apply] at hv
        have hab : b = a := congrArg Prod.fst hv; subst hab; rfl }
  rw [← e.finrank_eq, Module.finrank_self]

/-- Canonical $\mathbb{Z}$-linear isometry between $\mathbb{I}_{1, 2}$ and the one-point blowup of
the hyperbolic quadric, sending $H \mapsto L_1 + L_2 - E$, $E_0 \mapsto L_1 - E$,
$E_1 \mapsto L_2 - E$. -/
def delPezzoTwoEquivQuadricBlowup :
    (delPezzoForm 2).IsometryEquiv quadricForm.pointBlowupForm where
  toFun v := ((v.1 + v.2 0, v.1 + v.2 1), -(v.1 + v.2 0 + v.2 1))
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.mk_add_mk]
    exact Prod.ext (Prod.ext (by ring) (by ring)) (by ring)
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Prod.smul_mk]
    exact Prod.ext (Prod.ext (by ring) (by ring)) (by ring)
  invFun w := (w.1.1 + w.1.2 + w.2, ![(-w.1.2 - w.2), (-w.1.1 - w.2)])
  left_inv v := Prod.ext (by ring) (funext fun i ↦ by fin_cases i <;> dsimp <;> ring)
  right_inv w := Prod.ext (Prod.ext (by dsimp; ring) (by dsimp; ring)) (by dsimp; ring)
  map_app' u v := by
    simp only [LinearMap.BilinForm.pointBlowupForm_apply, quadricForm_apply, delPezzoForm_apply,
      Fin.sum_univ_two]; ring
/-- Evaluation formula for `delPezzoTwoEquivQuadricBlowup`. -/
@[simp, grind =] theorem delPezzoTwoEquivQuadricBlowup_apply (v : ℤ × (Fin 2 → ℤ)) :
    delPezzoTwoEquivQuadricBlowup v =
      ((v.1 + v.2 0, v.1 + v.2 1), -(v.1 + v.2 0 + v.2 1)) := rfl
/-- `delPezzoTwoEquivQuadricBlowup` carries `delPezzoCanonical 2` to the blown-up quadric canonical
class `pointBlowupCanonical quadricCanonical`. -/
theorem delPezzoTwoEquivQuadricBlowup_canonical :
    delPezzoTwoEquivQuadricBlowup (delPezzoCanonical 2) =
      LinearMap.BilinForm.pointBlowupCanonical quadricCanonical := by
  rw [LinearMap.BilinForm.pointBlowupCanonical_def, quadricCanonical_def]
  simp [delPezzoTwoEquivQuadricBlowup_apply]
/-- Equivariance $Q^{3, 1}(1, 0) \cong \mathbb{P}^2(0, 2)$: `delPezzoTwoEquivQuadricBlowup`
intertwines `delPezzoBlowupInvolution 0 1` with `quadricSphereInvolution.prodCongr id`. -/
theorem delPezzoTwoEquivQuadricBlowup_equivariant_sphere (v : ℤ × (Fin 2 → ℤ)) :
    delPezzoTwoEquivQuadricBlowup (delPezzoBlowupInvolution 0 1 v) =
      (quadricSphereInvolution.prodCongr (LinearEquiv.refl ℤ ℤ))
        (delPezzoTwoEquivQuadricBlowup v) := by
  have hp0 : delPezzoBlowupPerm 0 1 0 = 1 := delPezzoBlowupPerm_pair_even (a := 0) (b := 1) 0
  have hp1 : delPezzoBlowupPerm 0 1 1 = 0 := delPezzoBlowupPerm_pair_odd (a := 0) (b := 1) 0
  simp only [delPezzoTwoEquivQuadricBlowup_apply, delPezzoBlowupInvolution_apply,
    Function.comp_apply, hp0, hp1, LinearEquiv.prodCongr_apply,
    quadricSphereInvolution_apply, LinearEquiv.refl_apply]
  exact Prod.ext rfl (by ring)
/-- Equivariance $Q^{2, 2}(1, 0) \cong \mathbb{P}^2(2, 0)$: `delPezzoTwoEquivQuadricBlowup`
intertwines `delPezzoBlowupInvolution 2 0` with `quadricSplitInvolution.prodCongr id`. -/
theorem delPezzoTwoEquivQuadricBlowup_equivariant_split (v : ℤ × (Fin 2 → ℤ)) :
    delPezzoTwoEquivQuadricBlowup (delPezzoBlowupInvolution 2 0 v) =
      (quadricSplitInvolution.prodCongr (LinearEquiv.refl ℤ ℤ))
        (delPezzoTwoEquivQuadricBlowup v) := by
  have hp0 : delPezzoBlowupPerm 2 0 0 = 0 := delPezzoBlowupPerm_of_lt (by decide)
  have hp1 : delPezzoBlowupPerm 2 0 1 = 1 := delPezzoBlowupPerm_of_lt (by decide)
  change delPezzoTwoEquivQuadricBlowup (v.1, v.2 ∘ delPezzoBlowupPerm 2 0) = _
  simp only [delPezzoTwoEquivQuadricBlowup_apply, Function.comp_apply, hp0, hp1,
    LinearEquiv.prodCongr_apply, quadricSplitInvolution_apply, LinearEquiv.refl_apply]

/-- The de Jonquières real involution on $\mathbb{I}_{1, 5}$ corresponding to the degree-$4$ real
del Pezzo surface $\mathbb{D}$ ($S(\mathbb{R}) \cong S^2 \sqcup S^2$). -/
def deJonquieresInvolution : (ℤ × (Fin 5 → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin 5 → ℤ)) where
  toFun v :=
    (3 * v.1 + 2 * v.2 0 + v.2 1 + v.2 2 + v.2 3 + v.2 4,
      fun i ↦ if i = 0 then -2 * v.1 - v.2 0 - v.2 1 - v.2 2 - v.2 3 - v.2 4
        else -v.1 - v.2 0 - v.2 i)
  map_add' u v := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (funext fun i ↦ by fin_cases i <;> (simp; ring))
  map_smul' c v := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring)
    (funext fun i ↦ by fin_cases i <;> (simp; ring))
  invFun v :=
    (3 * v.1 + 2 * v.2 0 + v.2 1 + v.2 2 + v.2 3 + v.2 4,
      fun i ↦ if i = 0 then -2 * v.1 - v.2 0 - v.2 1 - v.2 2 - v.2 3 - v.2 4
        else -v.1 - v.2 0 - v.2 i)
  left_inv v := Prod.ext (by simp; ring) (funext fun i ↦ by fin_cases i <;> (simp; ring))
  right_inv v := Prod.ext (by simp; ring) (funext fun i ↦ by fin_cases i <;> (simp; ring))
/-- Degree coordinate of `deJonquieresInvolution v`. -/
@[simp, grind =] theorem deJonquieresInvolution_fst (v : ℤ × (Fin 5 → ℤ)) :
    (deJonquieresInvolution v).1 = 3 * v.1 + 2 * v.2 0 + v.2 1 + v.2 2 + v.2 3 + v.2 4 := rfl
/-- Exceptional coordinates of `deJonquieresInvolution v`. -/
@[simp, grind =] theorem deJonquieresInvolution_snd (v : ℤ × (Fin 5 → ℤ)) (i : Fin 5) :
    (deJonquieresInvolution v).2 i =
      if i = 0 then -2 * v.1 - v.2 0 - v.2 1 - v.2 2 - v.2 3 - v.2 4
      else -v.1 - v.2 0 - v.2 i := rfl

/-- The de Jonquières involution is a real involution on $\mathbb{I}_{1, 5}$. -/
theorem isDelPezzoRealInvolution_deJonquieres :
    IsDelPezzoRealInvolution 5 deJonquieresInvolution := by
  refine ⟨deJonquieresInvolution.left_inv, fun u v ↦ ?_, ?_⟩
  · simp only [delPezzoForm_apply, Fin.sum_univ_five, deJonquieresInvolution_fst,
      deJonquieresInvolution_snd]; norm_num; ring
  · refine Prod.ext (by simp) (funext fun i ↦ ?_); fin_cases i <;> simp

/-- Explicit $\mathbb{Z}$-linear isomorphism $\mathbb{Z} \times \mathbb{Z} \simeq_{\mathbb{Z}}
\mathrm{Pic}^\sigma(\mathbb{D})$ spanned by $H - E_0$ and $2 H - E_1 - E_2 - E_3 - E_4$. -/
def deJonquieresRealPicardEquiv :
    (ℤ × ℤ) ≃ₗ[ℤ] delPezzoRealPicard 5 deJonquieresInvolution where
  toFun p :=
    ⟨(p.1 + 2 * p.2, fun i ↦ if i = 0 then -p.1 else -p.2), by
      rw [mem_delPezzoRealPicard_iff]
      exact Prod.ext (by simp; ring) (funext fun i ↦ by fin_cases i <;> (simp; ring))⟩
  map_add' p q := Subtype.ext (Prod.ext (by dsimp; ring)
    (funext fun i ↦ by fin_cases i <;> (dsimp; ring)))
  map_smul' c p := Subtype.ext (Prod.ext (by dsimp; ring)
    (funext fun i ↦ by fin_cases i <;> (dsimp; ring)))
  invFun v := (-v.1.2 0, -v.1.2 1)
  left_inv p := by simp
  right_inv v := by
    apply Subtype.ext
    have hv := mem_delPezzoRealPicard_iff.mp v.2
    have h0 := congr_fun (congrArg Prod.snd hv) 0
    have h1 := congr_fun (congrArg Prod.snd hv) 1
    have h2 := congr_fun (congrArg Prod.snd hv) 2
    have h3 := congr_fun (congrArg Prod.snd hv) 3
    have h4 := congr_fun (congrArg Prod.snd hv) 4
    simp only [deJonquieresInvolution_snd] at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    exact Prod.ext (by dsimp; omega) (funext fun i ↦ by fin_cases i <;> (dsimp; omega))

/-- The de Jonquières degree-$4$ surface $\mathbb{D}$ has real Picard rank $2$. -/
theorem finrank_delPezzoRealPicard_deJonquieres :
    Module.finrank ℤ (delPezzoRealPicard 5 deJonquieresInvolution) = 2 := by
  rw [← deJonquieresRealPicardEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Every element of `delPezzoRealPicard 5 deJonquieresInvolution` has self-intersection divisible
by $4$. -/
theorem dvd_four_delPezzoForm_self_of_mem_deJonquieres {v : ℤ × (Fin 5 → ℤ)}
    (hv : v ∈ delPezzoRealPicard 5 deJonquieresInvolution) : (4 : ℤ) ∣ delPezzoForm 5 v v := by
  obtain ⟨⟨x, y⟩, hxy⟩ := deJonquieresRealPicardEquiv.surjective ⟨v, hv⟩
  have hveq : v = (x + 2 * y, fun i ↦ if i = 0 then -x else -y) := (congrArg Subtype.val hxy).symm
  rw [hveq, delPezzoForm_apply, Fin.sum_univ_five]; exact ⟨x * y, by norm_num; ring⟩

/-- The de Jonquières surface $\mathbb{D}$ contains $0$ real $(-1)$-curves. -/
theorem card_delPezzoRealMinusOneFinset_deJonquieres :
    (delPezzoRealMinusOneFinset 5 deJonquieresInvolution).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hm1, hfix⟩ := (mem_delPezzoRealMinusOneFinset_iff (by decide)).mp hv
  obtain ⟨k, hk⟩ := dvd_four_delPezzoForm_self_of_mem_deJonquieres
    (mem_delPezzoRealPicard_iff.mpr hfix)
  rw [hm1.1] at hk; omega

/-- Exact `Set.ncard` of real $(-1)$-curves on $\mathbb{D}$ is $0$. -/
theorem ncard_delPezzoRealMinusOneSet_deJonquieres :
    (delPezzoRealMinusOneSet 5 deJonquieresInvolution).ncard = 0 := by
  rw [ncard_delPezzoRealMinusOneSet_eq_card (by decide),
    card_delPezzoRealMinusOneFinset_deJonquieres]

/-- Every $(-1)$-curve $C$ on $\mathbb{D}$ meets its conjugate $\sigma(C)$ with pairing $1$. -/
theorem delPezzoForm_deJonquieres_eq_one_of_isDelPezzoMinusOne {C : ℤ × (Fin 5 → ℤ)}
    (hC : IsDelPezzoMinusOne 5 C) : delPezzoForm 5 C (deJonquieresInvolution C) = 1 := by
  have hσ := isDelPezzoRealInvolution_deJonquieres
  obtain ⟨k, hk⟩ := dvd_four_delPezzoForm_self_of_mem_deJonquieres
    (add_map_mem_delPezzoRealPicard hσ C)
  have hCσ_self : delPezzoForm 5 (deJonquieresInvolution C) (deJonquieresInvolution C) = -1 := by
    rw [hσ.map_form]; exact hC.1
  have hsymm : delPezzoForm 5 (deJonquieresInvolution C) C =
      delPezzoForm 5 C (deJonquieresInvolution C) := delPezzoForm_comm 5 _ _
  have hexp : delPezzoForm 5 (C + deJonquieresInvolution C) (C + deJonquieresInvolution C) =
      -2 + 2 * delPezzoForm 5 C (deJonquieresInvolution C) := by
    simp only [map_add, LinearMap.add_apply, hC.1, hCσ_self, hsymm]; ring
  have hne : C ≠ deJonquieresInvolution C := fun heq ↦ by
    have hpos : 0 < (delPezzoRealMinusOneFinset 5 deJonquieresInvolution).card :=
      Finset.card_pos.mpr ⟨C, (mem_delPezzoRealMinusOneFinset_iff (by decide)).mpr ⟨hC, heq.symm⟩⟩
    rw [card_delPezzoRealMinusOneFinset_deJonquieres] at hpos; omega
  let lift : (ℤ × (Fin 5 → ℤ)) → (ℤ × (Fin 6 → ℤ)) :=
    fun v ↦ (v.1, fun i ↦ if hi : i.val < 5 then v.2 ⟨i.val, hi⟩ else 0)
  have hlift_form : ∀ u v, delPezzoForm 6 (lift u) (lift v) = delPezzoForm 5 u v := fun u v ↦ by
    simp only [lift, delPezzoForm_apply, Fin.sum_univ_six, Fin.sum_univ_five]; norm_num
  have hlift_m1 : ∀ v, IsDelPezzoMinusOne 5 v → lift v ∈ delPezzoMinusOneSet 6 := fun v hv ↦ by
    rw [mem_delPezzoMinusOneSet_iff, isDelPezzoMinusOne_iff, hlift_form, hv.1]
    refine ⟨rfl, ?_⟩
    have := hv.2
    simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
      Fin.sum_univ_six, Fin.sum_univ_five, lift] at this ⊢
    norm_num at this ⊢; omega
  have hlift_ne : lift C ≠ lift (deJonquieresInvolution C) := fun heq ↦ hne (Prod.ext
    (by simpa [lift] using congrArg Prod.fst heq) (funext fun i ↦ by
      have hi := congr_fun (congrArg Prod.snd heq) ⟨i.val, by omega⟩
      simpa [lift, i.isLt] using hi))
  have h01 := delPezzoForm_eq_zero_or_one_of_mem_delPezzoMinusOneSet_six
    (hlift_m1 C hC) (hlift_m1 _ ((hσ.preserves_isDelPezzoMinusOne C).mpr hC)) hlift_ne
  rw [hlift_form] at h01; rcases h01 with h0 | h1 <;> omega

/-- Real involution on $\mathbb{I}_{1, 6}$ for the real cubic surface $\mathbb{D}(1, 0)$ obtained
by blowing up one real point ($E_5$) on $\mathbb{D}$. -/
def deJonquieresBlowupInvolution : (ℤ × (Fin 6 → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin 6 → ℤ)) where
  toFun v :=
    (3 * v.1 + 2 * v.2 0 + v.2 1 + v.2 2 + v.2 3 + v.2 4,
      fun i ↦ if i = 0 then -2 * v.1 - v.2 0 - v.2 1 - v.2 2 - v.2 3 - v.2 4
        else if i = 5 then v.2 5 else -v.1 - v.2 0 - v.2 i)
  map_add' u v := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (funext fun i ↦ by fin_cases i <;> first | (simp; ring) | simp)
  map_smul' c v := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring)
    (funext fun i ↦ by fin_cases i <;> first | (simp; ring) | simp)
  invFun v :=
    (3 * v.1 + 2 * v.2 0 + v.2 1 + v.2 2 + v.2 3 + v.2 4,
      fun i ↦ if i = 0 then -2 * v.1 - v.2 0 - v.2 1 - v.2 2 - v.2 3 - v.2 4
        else if i = 5 then v.2 5 else -v.1 - v.2 0 - v.2 i)
  left_inv v := Prod.ext (by simp; ring)
    (funext fun i ↦ by fin_cases i <;> first | (simp; ring) | simp)
  right_inv v := Prod.ext (by simp; ring)
    (funext fun i ↦ by fin_cases i <;> first | (simp; ring) | simp)
/-- Degree coordinate of `deJonquieresBlowupInvolution v`. -/
@[simp, grind =] theorem deJonquieresBlowupInvolution_fst (v : ℤ × (Fin 6 → ℤ)) :
    (deJonquieresBlowupInvolution v).1 =
      3 * v.1 + 2 * v.2 0 + v.2 1 + v.2 2 + v.2 3 + v.2 4 := rfl
/-- Exceptional coordinates of `deJonquieresBlowupInvolution v`. -/
@[simp, grind =] theorem deJonquieresBlowupInvolution_snd (v : ℤ × (Fin 6 → ℤ)) (i : Fin 6) :
    (deJonquieresBlowupInvolution v).2 i =
      if i = 0 then -2 * v.1 - v.2 0 - v.2 1 - v.2 2 - v.2 3 - v.2 4
      else if i = 5 then v.2 5 else -v.1 - v.2 0 - v.2 i := rfl

/-- `deJonquieresBlowupInvolution` is a real involution on $\mathbb{I}_{1, 6}$. -/
theorem isDelPezzoRealInvolution_deJonquieresBlowup :
    IsDelPezzoRealInvolution 6 deJonquieresBlowupInvolution := by
  refine ⟨deJonquieresBlowupInvolution.left_inv, fun u v ↦ ?_, ?_⟩
  · simp only [delPezzoForm_apply, Fin.sum_univ_six, deJonquieresBlowupInvolution_fst,
      deJonquieresBlowupInvolution_snd]; norm_num; ring
  · refine Prod.ext (by simp) (funext fun i ↦ ?_); fin_cases i <;> simp

/-- Explicit $\mathbb{Z}$-linear isomorphism $\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}
\simeq_{\mathbb{Z}} \mathrm{Pic}^\sigma(\mathbb{D}(1, 0))$. -/
def deJonquieresBlowupRealPicardEquiv :
    (ℤ × ℤ × ℤ) ≃ₗ[ℤ] delPezzoRealPicard 6 deJonquieresBlowupInvolution where
  toFun p :=
    ⟨(p.1 + 2 * p.2.1, fun i ↦ if i = 0 then -p.1 else if i = 5 then p.2.2 else -p.2.1), by
      rw [mem_delPezzoRealPicard_iff]
      refine Prod.ext (by simp; ring) (funext fun i ↦ ?_)
      fin_cases i <;> first | (simp; ring) | simp⟩
  map_add' p q := Subtype.ext (Prod.ext (by dsimp; ring)
    (funext fun i ↦ by fin_cases i <;> first | rfl | (dsimp; ring)))
  map_smul' c p := Subtype.ext (Prod.ext (by dsimp; ring)
    (funext fun i ↦ by fin_cases i <;> first | rfl | (dsimp; ring)))
  invFun v := (-v.1.2 0, -v.1.2 1, v.1.2 5)
  left_inv p := by simp
  right_inv v := by
    apply Subtype.ext
    have hv := mem_delPezzoRealPicard_iff.mp v.2
    have h0 := congr_fun (congrArg Prod.snd hv) 0
    have h1 := congr_fun (congrArg Prod.snd hv) 1
    have h2 := congr_fun (congrArg Prod.snd hv) 2
    have h3 := congr_fun (congrArg Prod.snd hv) 3
    have h4 := congr_fun (congrArg Prod.snd hv) 4
    simp only [deJonquieresBlowupInvolution_snd] at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    exact Prod.ext (by dsimp; omega)
      (funext fun i ↦ by fin_cases i <;> first | rfl | (dsimp; omega))

/-- The real cubic surface $\mathbb{D}(1, 0)$ has real Picard rank $3$. -/
theorem finrank_delPezzoRealPicard_deJonquieresBlowup :
    Module.finrank ℤ (delPezzoRealPicard 6 deJonquieresBlowupInvolution) = 3 := by
  rw [← deJonquieresBlowupRealPicardEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]

/-- Exact enumeration of the $3$ real $(-1)$-curves on $\mathbb{D}(1, 0)$:
$E_5$, $H - E_0 - E_5$, and $2 H - E_1 - E_2 - E_3 - E_4 - E_5$. -/
theorem delPezzoRealMinusOneFinset_deJonquieresBlowup :
    delPezzoRealMinusOneFinset 6 deJonquieresBlowupInvolution =
      {delPezzoExceptional 6 5,
        (1, fun i ↦ if i = 0 ∨ i = 5 then -1 else 0),
        (2, fun i ↦ if i = 0 then 0 else -1)} := by
  ext v
  rw [mem_delPezzoRealMinusOneFinset_iff (by decide), Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hm1, hfix⟩ ↦ ?_, ?_⟩
  · obtain ⟨⟨x, y, z⟩, hxyz⟩ := deJonquieresBlowupRealPicardEquiv.surjective
      ⟨v, mem_delPezzoRealPicard_iff.mpr hfix⟩
    have hveq : v = (x + 2 * y, fun i ↦ if i = 0 then -x else if i = 5 then z else -y) :=
      (congrArg Subtype.val hxyz).symm
    rcases hm1 with ⟨hself, hcan⟩
    rw [hveq, delPezzoForm_apply, Fin.sum_univ_six] at hself hcan
    simp only [delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul] at hcan
    norm_num at hself hcan
    have hz : z = 1 - 2 * (x + y) := by omega
    rw [hz] at hself
    have hsq : x ^ 2 + y ^ 2 + (x + y - 1) ^ 2 = 1 := by nlinarith
    have hx_lo : -1 ≤ x := by nlinarith
    have hx_hi : x ≤ 1 := by nlinarith
    have hy_lo : -1 ≤ y := by nlinarith
    have hy_hi : y ≤ 1 := by nlinarith
    interval_cases x <;> interval_cases y
    all_goals try omega
    · have hz1 : z = 1 := by omega
      left; rw [hveq, hz1]; refine Prod.ext rfl (funext fun i ↦ ?_); fin_cases i <;> decide
    · have hzm1 : z = -1 := by omega
      right; right; rw [hveq, hzm1]; refine Prod.ext rfl (funext fun i ↦ ?_); fin_cases i <;> decide
    · have hzm1 : z = -1 := by omega
      right; left; rw [hveq, hzm1]; refine Prod.ext rfl (funext fun i ↦ ?_); fin_cases i <;> decide
  · rintro (rfl | rfl | rfl)
    · refine ⟨isDelPezzoMinusOne_exceptional 6 5, Prod.ext (by simp) (funext fun i ↦ ?_)⟩
      fin_cases i <;> simp
    · refine ⟨⟨by decide, by decide⟩, Prod.ext (by simp) (funext fun i ↦ ?_)⟩
      fin_cases i <;> simp
    · refine ⟨⟨by decide, by decide⟩, Prod.ext (by simp) (funext fun i ↦ ?_)⟩
      fin_cases i <;> simp

/-- The real cubic surface $\mathbb{D}(1, 0)$ contains exactly $3$ real $(-1)$-curves. -/
theorem card_delPezzoRealMinusOneFinset_deJonquieresBlowup :
    (delPezzoRealMinusOneFinset 6 deJonquieresBlowupInvolution).card = 3 := by
  let v₁ : ℤ × (Fin 6 → ℤ) := delPezzoExceptional 6 5
  let v₂ : ℤ × (Fin 6 → ℤ) := (1, fun i ↦ if i = 0 ∨ i = 5 then -1 else 0)
  let v₃ : ℤ × (Fin 6 → ℤ) := (2, fun i ↦ if i = 0 then 0 else -1)
  have h12 : v₁ ≠ v₂ := fun h ↦ by have := congrArg Prod.fst h; simp [v₁, v₂] at this
  have h13 : v₁ ≠ v₃ := fun h ↦ by have := congrArg Prod.fst h; simp [v₁, v₃] at this
  have h23 : v₂ ≠ v₃ := fun h ↦ by have := congrArg Prod.fst h; simp [v₂, v₃] at this
  rw [delPezzoRealMinusOneFinset_deJonquieresBlowup]
  change ({v₁, v₂, v₃} : Finset (ℤ × (Fin 6 → ℤ))).card = 3
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- Exact `Set.ncard` of real $(-1)$-curves on $\mathbb{D}(1, 0)$ is $3$. -/
theorem ncard_delPezzoRealMinusOneSet_deJonquieresBlowup :
    (delPezzoRealMinusOneSet 6 deJonquieresBlowupInvolution).ncard = 3 := by
  rw [ncard_delPezzoRealMinusOneSet_eq_card (by decide),
    card_delPezzoRealMinusOneFinset_deJonquieresBlowup]

end QuadricAndDeJonquieres

/-! ### 4. Real conic bundles, ampleness, and birational reduction identities -/

section ConicBundlesAndReductions

/-- A conic bundle class $C \in \mathbb{I}_{1, r}$ satisfies $B_r(C, C) = 0$ and
$B_r(C, -K_r) = 2$. -/
def IsDelPezzoConicClass (r : ℕ) (C : ℤ × (Fin r → ℤ)) : Prop :=
  delPezzoForm r C C = 0 ∧ delPezzoForm r C (delPezzoAnticanonical r) = 2
/-- Definitional unfolding of `IsDelPezzoConicClass r C`. -/
theorem isDelPezzoConicClass_def (r : ℕ) (C : ℤ × (Fin r → ℤ)) :
    IsDelPezzoConicClass r C =
      (delPezzoForm r C C = 0 ∧ delPezzoForm r C (delPezzoAnticanonical r) = 2) := rfl
/-- Characterization of `IsDelPezzoConicClass r C`. -/
@[simp, grind =] theorem isDelPezzoConicClass_iff {r : ℕ} {C : ℤ × (Fin r → ℤ)} :
    IsDelPezzoConicClass r C ↔
      delPezzoForm r C C = 0 ∧ delPezzoForm r C (delPezzoAnticanonical r) = 2 := Iff.rfl
/-- Every conic bundle class satisfies $B_r(K_r, C) = -2$. -/
theorem IsDelPezzoConicClass.map_canonical {r : ℕ} {C : ℤ × (Fin r → ℤ)}
    (hC : IsDelPezzoConicClass r C) : delPezzoForm r (delPezzoCanonical r) C = -2 := by
  have h := hC.2
  rw [delPezzoForm_comm, delPezzoAnticanonical_eq_neg_canonical, map_neg,
    LinearMap.neg_apply] at h; omega
/-- Real involutions preserve conic bundle classes. -/
theorem IsDelPezzoRealInvolution.preserves_isDelPezzoConicClass {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (C : ℤ × (Fin r → ℤ)) :
    IsDelPezzoConicClass r (σ C) ↔ IsDelPezzoConicClass r C := by
  have hanti := hσ.map_form C (delPezzoAnticanonical r)
  rw [hσ.map_anticanonical] at hanti
  rw [isDelPezzoConicClass_iff, isDelPezzoConicClass_iff, hσ.map_form C C, hanti]
/-- Anticanonical pairing of any Castelnuovo $(-1)$-class equals $1$. -/
theorem delPezzoForm_anticanonical_of_isDelPezzoMinusOne {r : ℕ} {E : ℤ × (Fin r → ℤ)}
    (hE : IsDelPezzoMinusOne r E) : delPezzoForm r E (delPezzoAnticanonical r) = 1 := by
  rw [delPezzoForm_comm, delPezzoAnticanonical_eq_neg_canonical, map_neg, LinearMap.neg_apply,
    hE.2]; norm_num
/-- If $E$ is a $(-1)$-curve meeting $\sigma(E)$ with pairing $1$, then $E + \sigma(E)$ is a real
conic bundle class. -/
theorem isDelPezzoConicClass_add_of_pairing_one {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) {E : ℤ × (Fin r → ℤ)}
    (hE : IsDelPezzoMinusOne r E) (hpair : delPezzoForm r E (σ E) = 1) :
    IsDelPezzoConicClass r (E + σ E) ∧ E + σ E ∈ delPezzoRealPicard r σ := by
  have hσE : IsDelPezzoMinusOne r (σ E) := (hσ.preserves_isDelPezzoMinusOne E).mpr hE
  have hsymm : delPezzoForm r (σ E) E = 1 := by rw [delPezzoForm_comm]; exact hpair
  refine ⟨⟨?_, ?_⟩, add_map_mem_delPezzoRealPicard hσ E⟩
  · simp only [map_add, LinearMap.add_apply, hE.1, hσE.1, hpair, hsymm]; norm_num
  · simp only [map_add, LinearMap.add_apply, delPezzoForm_anticanonical_of_isDelPezzoMinusOne hE,
      delPezzoForm_anticanonical_of_isDelPezzoMinusOne hσE]; norm_num
/-- Every pencil $H_r - E_{r, i}$ ($i \in \mathrm{Fin}\,r$) is a conic bundle class. -/
theorem isDelPezzoConicClass_hyperplane_sub_exceptional (r : ℕ) (i : Fin r) :
    IsDelPezzoConicClass r (delPezzoHyperplane r - delPezzoExceptional r i) := by
  have hH_anti : delPezzoForm r (delPezzoHyperplane r) (delPezzoAnticanonical r) = 3 := by
    simp [delPezzoForm_apply]
  have hE_anti := delPezzoForm_anticanonical_of_isDelPezzoMinusOne
    (isDelPezzoMinusOne_exceptional r i)
  refine ⟨?_, ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, delPezzoForm_hyperplane_self,
      delPezzoForm_hyperplane_exceptional, delPezzoForm_exceptional_hyperplane,
      delPezzoForm_exceptional_exceptional, ↓reduceIte]; norm_num
  · simp only [map_sub, LinearMap.sub_apply, hH_anti, hE_anti]; norm_num
/-- The plane class $H_r$ is never a conic bundle class ($B_r(H_r, H_r) = 1 \ne 0$). -/
theorem not_isDelPezzoConicClass_hyperplane (r : ℕ) :
    ¬ IsDelPezzoConicClass r (delPezzoHyperplane r) := fun h ↦ by
  have := h.1; rw [delPezzoForm_hyperplane_self] at this; omega
/-- Positive and negative witnesses for `IsDelPezzoConicClass r` for every $r \ge 1$. -/
theorem exists_isDelPezzoConicClass_and_not {r : ℕ} (hr : 1 ≤ r) :
    (∃ C : ℤ × (Fin r → ℤ), IsDelPezzoConicClass r C) ∧
      (∃ C : ℤ × (Fin r → ℤ), ¬ IsDelPezzoConicClass r C) :=
  ⟨⟨delPezzoHyperplane r - delPezzoExceptional r ⟨0, hr⟩,
      isDelPezzoConicClass_hyperplane_sub_exceptional r ⟨0, hr⟩⟩,
    ⟨delPezzoHyperplane r, not_isDelPezzoConicClass_hyperplane r⟩⟩
/-- Both extremal rays $H - E_0$ and $2 H - E_1 - E_2 - E_3 - E_4$ of $\mathbb{D}$ are real conic
bundle classes. -/
theorem isDelPezzoConicClass_deJonquieres_generators :
    (IsDelPezzoConicClass 5 (delPezzoHyperplane 5 - delPezzoExceptional 5 0) ∧
      delPezzoHyperplane 5 - delPezzoExceptional 5 0 ∈
        delPezzoRealPicard 5 deJonquieresInvolution) ∧
    (IsDelPezzoConicClass 5 (2, fun i ↦ if i = 0 then 0 else -1) ∧
      (2, fun i ↦ if i = 0 then 0 else -1) ∈
        delPezzoRealPicard 5 deJonquieresInvolution) := by
  refine ⟨⟨isDelPezzoConicClass_hyperplane_sub_exceptional 5 0, ?_⟩,
    ⟨⟨by decide, by decide⟩, ?_⟩⟩
  · rw [mem_delPezzoRealPicard_iff]
    exact Prod.ext (by simp) (funext fun i ↦ by fin_cases i <;> simp)
  · rw [mem_delPezzoRealPicard_iff]
    exact Prod.ext (by simp) (funext fun i ↦ by fin_cases i <;> simp)

/-- Numerical del Pezzo ampleness predicate on $\mathbb{I}_{1, r}$: strictly positive pairing with
every Castelnuovo $(-1)$-class and with the anticanonical class $-K_r$. -/
def IsDelPezzoAmple (r : ℕ) (D : ℤ × (Fin r → ℤ)) : Prop :=
  (∀ E, IsDelPezzoMinusOne r E → 0 < delPezzoForm r D E) ∧
    0 < delPezzoForm r D (delPezzoAnticanonical r)
/-- Definitional unfolding of `IsDelPezzoAmple r D`. -/
theorem isDelPezzoAmple_def (r : ℕ) (D : ℤ × (Fin r → ℤ)) :
    IsDelPezzoAmple r D =
      ((∀ E, IsDelPezzoMinusOne r E → 0 < delPezzoForm r D E) ∧
        0 < delPezzoForm r D (delPezzoAnticanonical r)) := rfl
/-- Characterization of `IsDelPezzoAmple r D`. -/
@[simp, grind =] theorem isDelPezzoAmple_iff {r : ℕ} {D : ℤ × (Fin r → ℤ)} :
    IsDelPezzoAmple r D ↔
      (∀ E, IsDelPezzoMinusOne r E → 0 < delPezzoForm r D E) ∧
        0 < delPezzoForm r D (delPezzoAnticanonical r) := Iff.rfl
/-- Real involutions preserve `IsDelPezzoAmple`. -/
theorem IsDelPezzoRealInvolution.preserves_isDelPezzoAmple {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (D : ℤ × (Fin r → ℤ)) :
    IsDelPezzoAmple r (σ D) ↔ IsDelPezzoAmple r D := by
  have hanti : delPezzoForm r (σ D) (delPezzoAnticanonical r) =
      delPezzoForm r D (delPezzoAnticanonical r) := by
    calc delPezzoForm r (σ D) (delPezzoAnticanonical r)
        = delPezzoForm r (σ D) (σ (delPezzoAnticanonical r)) := by rw [hσ.map_anticanonical]
      _ = delPezzoForm r D (delPezzoAnticanonical r) := hσ.map_form _ _
  refine ⟨fun ⟨hE, hK⟩ ↦ ⟨fun E hm ↦ ?_, hanti ▸ hK⟩,
    fun ⟨hE, hK⟩ ↦ ⟨fun E hm ↦ ?_, hanti.symm ▸ hK⟩⟩
  · have := hE (σ E) ((hσ.preserves_isDelPezzoMinusOne E).mpr hm)
    rwa [hσ.map_form] at this
  · have := hE (σ E) ((hσ.preserves_isDelPezzoMinusOne E).mpr hm)
    have hmap := hσ.map_form D (σ E); rw [hσ.involutive] at hmap; rwa [← hmap] at this
/-- For every $0 \le r \le 8$, the anticanonical class $-K_r$ satisfies `IsDelPezzoAmple r`. -/
theorem isDelPezzoAmple_anticanonical {r : ℕ} (hr : r ≤ 8) :
    IsDelPezzoAmple r (delPezzoAnticanonical r) := by
  refine ⟨fun E hE ↦ ?_, ?_⟩
  · rw [delPezzoForm_comm, delPezzoForm_anticanonical_of_isDelPezzoMinusOne hE]; omega
  · rw [delPezzoForm_anticanonical_self]; omega
/-- No exceptional generator $E_{r, i}$ satisfies `IsDelPezzoAmple r`. -/
theorem not_isDelPezzoAmple_exceptional (r : ℕ) (i : Fin r) :
    ¬ IsDelPezzoAmple r (delPezzoExceptional r i) := fun h ↦ by
  have hpos := h.1 (delPezzoExceptional r i) (isDelPezzoMinusOne_exceptional r i)
  rw [delPezzoForm_exceptional_exceptional] at hpos
  simp at hpos
/-- Positive and negative witnesses for `IsDelPezzoAmple r` for all $1 \le r \le 8$. -/
theorem exists_isDelPezzoAmple_and_not {r : ℕ} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    (∃ D : ℤ × (Fin r → ℤ), IsDelPezzoAmple r D) ∧
      (∃ D : ℤ × (Fin r → ℤ), ¬ IsDelPezzoAmple r D) :=
  ⟨⟨delPezzoAnticanonical r, isDelPezzoAmple_anticanonical hr8⟩,
    ⟨delPezzoExceptional r ⟨0, hr1⟩, not_isDelPezzoAmple_exceptional r ⟨0, hr1⟩⟩⟩
/-- For $r \ge 2$, any class satisfying `IsDelPezzoAmple r D` pairs with value $\ge 2$ against
every conic pencil $H_r - E_{r, i}$. -/
theorem two_le_delPezzoForm_conic_pencil_of_isDelPezzoAmple {r : ℕ} (hr : 2 ≤ r)
    {D : ℤ × (Fin r → ℤ)} (hD : IsDelPezzoAmple r D) (i : Fin r) :
    2 ≤ delPezzoForm r D (delPezzoHyperplane r - delPezzoExceptional r i) := by
  obtain ⟨j, hji⟩ : ∃ j : Fin r, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val (h.trans h0); simp at this⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  let L := delPezzoHyperplane r - delPezzoExceptional r i - delPezzoExceptional r j
  have hL : IsDelPezzoMinusOne r L := by
    have hij : i ≠ j := hji.symm
    have hH_can : delPezzoForm r (delPezzoCanonical r) (delPezzoHyperplane r) = -3 := by
      simp [delPezzoForm_apply]
    refine ⟨?_, ?_⟩
    · simp only [L, map_sub, LinearMap.sub_apply, delPezzoForm_hyperplane_self,
        delPezzoForm_hyperplane_exceptional, delPezzoForm_exceptional_hyperplane,
        delPezzoForm_exceptional_exceptional, ↓reduceIte, hij, hji]; norm_num
    · simp only [L, map_sub, hH_can, (isDelPezzoMinusOne_exceptional r i).2,
        (isDelPezzoMinusOne_exceptional r j).2]; norm_num
  have hsplit : delPezzoHyperplane r - delPezzoExceptional r i = L + delPezzoExceptional r j := by
    simp [L]
  rw [hsplit, map_add]
  have h1 := hD.1 L hL
  have h2 := hD.1 (delPezzoExceptional r j) (isDelPezzoMinusOne_exceptional r j)
  omega

/-- Reduction 1 (real $(-1)$-curve subtraction): exact self-intersection formula for $D - E$. -/
theorem delPezzoForm_sub_minusOne_self {r : ℕ} (D : ℤ × (Fin r → ℤ)) {E : ℤ × (Fin r → ℤ)}
    (hE : IsDelPezzoMinusOne r E) :
    delPezzoForm r (D - E) (D - E) = delPezzoForm r D D - 2 * delPezzoForm r D E - 1 := by
  have hsymm : delPezzoForm r E D = delPezzoForm r D E := delPezzoForm_comm r E D
  simp only [map_sub, LinearMap.sub_apply, hE.1, hsymm]; ring
/-- Reduction 1 (real $(-1)$-curve subtraction): anticanonical degree drops by $1$. -/
theorem delPezzoForm_sub_minusOne_anticanonical {r : ℕ} (D : ℤ × (Fin r → ℤ))
    {E : ℤ × (Fin r → ℤ)} (hE : IsDelPezzoMinusOne r E) :
    delPezzoForm r (D - E) (delPezzoAnticanonical r) =
      delPezzoForm r D (delPezzoAnticanonical r) - 1 := by
  simp only [map_sub, LinearMap.sub_apply, delPezzoForm_anticanonical_of_isDelPezzoMinusOne hE]
/-- Reduction 1 (real $(-1)$-curve subtraction): pairing with $E$ increases by $1$. -/
theorem delPezzoForm_sub_minusOne_right {r : ℕ} (D : ℤ × (Fin r → ℤ))
    {E : ℤ × (Fin r → ℤ)} (hE : IsDelPezzoMinusOne r E) :
    delPezzoForm r (D - E) E = delPezzoForm r D E + 1 := by
  simp only [map_sub, LinearMap.sub_apply, hE.1]; ring

/-- For a disjoint conjugate $(-1)$-pair $(E, \sigma E)$, $(E + \sigma E)^2 = -2$ and
$(-K_r) \cdot (E + \sigma E) = 2$. -/
theorem delPezzoForm_disjoint_pair_self_and_anticanonical {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) {E : ℤ × (Fin r → ℤ)}
    (hE : IsDelPezzoMinusOne r E) (hdisj : delPezzoForm r E (σ E) = 0) :
    delPezzoForm r (E + σ E) (E + σ E) = -2 ∧
      delPezzoForm r (E + σ E) (delPezzoAnticanonical r) = 2 := by
  have hσE : IsDelPezzoMinusOne r (σ E) := (hσ.preserves_isDelPezzoMinusOne E).mpr hE
  have hsymm : delPezzoForm r (σ E) E = 0 := by rw [delPezzoForm_comm]; exact hdisj
  refine ⟨?_, ?_⟩
  · simp only [map_add, LinearMap.add_apply, hE.1, hσE.1, hdisj, hsymm]; norm_num
  · simp only [map_add, LinearMap.add_apply, delPezzoForm_anticanonical_of_isDelPezzoMinusOne hE,
      delPezzoForm_anticanonical_of_isDelPezzoMinusOne hσE]; norm_num
/-- Reduction 2 (disjoint conjugate $(-1)$-pair subtraction): self-intersection of
$D - (E + \sigma E)$. -/
theorem delPezzoForm_sub_disjoint_pair_self {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (D : ℤ × (Fin r → ℤ)) {E : ℤ × (Fin r → ℤ)}
    (hE : IsDelPezzoMinusOne r E) (hdisj : delPezzoForm r E (σ E) = 0) :
    delPezzoForm r (D - (E + σ E)) (D - (E + σ E)) =
      delPezzoForm r D D - 2 * delPezzoForm r D (E + σ E) - 2 := by
  have hpair := (delPezzoForm_disjoint_pair_self_and_anticanonical hσ hE hdisj).1
  have hsymm : delPezzoForm r (E + σ E) D = delPezzoForm r D (E + σ E) := delPezzoForm_comm r _ _
  simp only [map_sub, LinearMap.sub_apply, hpair, hsymm]; ring
/-- Reduction 2 on a $\sigma$-invariant class $D$:
$(D - (E + \sigma E))^2 = D^2 - 4 B_r(D, E) - 2$. -/
theorem delPezzoForm_sub_disjoint_pair_self_of_fixed {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) {D E : ℤ × (Fin r → ℤ)}
    (hD : σ D = D) (hE : IsDelPezzoMinusOne r E) (hdisj : delPezzoForm r E (σ E) = 0) :
    delPezzoForm r (D - (E + σ E)) (D - (E + σ E)) =
      delPezzoForm r D D - 4 * delPezzoForm r D E - 2 := by
  rw [delPezzoForm_sub_disjoint_pair_self hσ D hE hdisj, map_add]
  have hEq : delPezzoForm r D (σ E) = delPezzoForm r D E := by
    calc delPezzoForm r D (σ E)
        = delPezzoForm r (σ D) (σ E) := by rw [hD]
      _ = delPezzoForm r D E := hσ.map_form D E
  rw [hEq]; ring
/-- Reduction 2 (disjoint conjugate $(-1)$-pair subtraction): anticanonical degree drops by $2$. -/
theorem delPezzoForm_sub_disjoint_pair_anticanonical {r : ℕ}
    {σ : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hσ : IsDelPezzoRealInvolution r σ) (D : ℤ × (Fin r → ℤ)) {E : ℤ × (Fin r → ℤ)}
    (hE : IsDelPezzoMinusOne r E) (hdisj : delPezzoForm r E (σ E) = 0) :
    delPezzoForm r (D - (E + σ E)) (delPezzoAnticanonical r) =
      delPezzoForm r D (delPezzoAnticanonical r) - 2 := by
  rw [map_sub, LinearMap.sub_apply,
    (delPezzoForm_disjoint_pair_self_and_anticanonical hσ hE hdisj).2]

/-- Reduction 3 (conic bundle subtraction): exact self-intersection formula for $D - C$. -/
theorem delPezzoForm_sub_conic_self {r : ℕ} (D : ℤ × (Fin r → ℤ)) {C : ℤ × (Fin r → ℤ)}
    (hC : IsDelPezzoConicClass r C) :
    delPezzoForm r (D - C) (D - C) = delPezzoForm r D D - 2 * delPezzoForm r D C := by
  have hsymm : delPezzoForm r C D = delPezzoForm r D C := delPezzoForm_comm r C D
  simp only [map_sub, LinearMap.sub_apply, hC.1, hsymm]; ring
/-- Reduction 3 (conic bundle subtraction): anticanonical degree drops by $2$. -/
theorem delPezzoForm_sub_conic_anticanonical {r : ℕ} (D : ℤ × (Fin r → ℤ)) {C : ℤ × (Fin r → ℤ)}
    (hC : IsDelPezzoConicClass r C) :
    delPezzoForm r (D - C) (delPezzoAnticanonical r) =
      delPezzoForm r D (delPezzoAnticanonical r) - 2 := by
  rw [map_sub, LinearMap.sub_apply, hC.2]
/-- Reduction 3 (conic bundle subtraction): fiber degree $B_r(D - C, C) = B_r(D, C)$ is
preserved. -/
theorem delPezzoForm_sub_conic_right {r : ℕ} (D : ℤ × (Fin r → ℤ)) {C : ℤ × (Fin r → ℤ)}
    (hC : IsDelPezzoConicClass r C) : delPezzoForm r (D - C) C = delPezzoForm r D C := by
  rw [map_sub, LinearMap.sub_apply, hC.1, sub_zero]
/-- Iterated conic bundle subtraction $D - m C$: self-intersection and anticanonical degree. -/
theorem delPezzoForm_sub_smul_conic {r : ℕ} (D : ℤ × (Fin r → ℤ)) {C : ℤ × (Fin r → ℤ)}
    (hC : IsDelPezzoConicClass r C) (m : ℤ) :
    delPezzoForm r (D - m • C) (D - m • C) = delPezzoForm r D D - 2 * m * delPezzoForm r D C ∧
      delPezzoForm r (D - m • C) (delPezzoAnticanonical r) =
        delPezzoForm r D (delPezzoAnticanonical r) - 2 * m := by
  have hsymm : delPezzoForm r C D = delPezzoForm r D C := delPezzoForm_comm r C D
  refine ⟨?_, ?_⟩
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hC.1,
      hsymm]; ring
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hC.2]
    ring

end ConicBundlesAndReductions

end AlgebraicGeometry
