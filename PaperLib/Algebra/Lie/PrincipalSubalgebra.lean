module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Algebra.Lie.Presentation.Serre

import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Principal `sl₂` and Lorentzian `so(1,2)` Subalgebras of Serre-Presented Lie Algebras

This module develops compact principal $\mathfrak{sl}_2$ ($\mathfrak{so}(3)$) and Lorentzian
principal $\mathfrak{so}(1,2)$ subalgebras of Lie algebras carrying a Chevalley--Serre system
(`TauCeti.IsSerreSystem`), Cartan $D$-vector identities and $D_k = 0$ submatrix splitting,
Cartan independence for generalized Cartan matrices, and concrete witnesses in
`Matrix.ToLieAlgebra ℝ`.

## Main declarations

* `LieAlgebra.principalH`, `LieAlgebra.principalPos`, `LieAlgebra.principalNeg`,
  `LieAlgebra.principalSubalgebra`: Chevalley linear combinations and generated Lie subalgebra.
* `LieAlgebra.lie_principalPos_principalNeg`, `LieAlgebra.lie_principalH_principalPos`,
  `LieAlgebra.lie_principalH_principalNeg`, `LieAlgebra.isSl2Triple_principal`,
  `LieAlgebra.lorentzianPrincipal_brackets`, `LieAlgebra.lorentzianPrincipal_brackets_neg`,
  `LieAlgebra.isSl2Triple_of_lorentzianPrincipal`: compact and Lorentzian principal triples.
* `LieAlgebra.principal_coeffs_pos_of_linearIndependent`,
  `LieAlgebra.lorentzianPrincipal_coeffs_neg_of_linearIndependent`,
  `LieAlgebra.principal_vecMul_eq_one_of_linearIndependent`: necessity converses.
* `Matrix.vecMul_eq_one_iff_eq_sum_inv`, `Matrix.sum_vecMul_eq_quadForm_inv`,
  `Matrix.sum_vecMul_lt_zero_of_neg`, `Matrix.not_posSemidef_of_vecMul_eq_one_of_neg`,
  `Matrix.vecMul_submatrix_eq_one_of_zero_at`, `LieAlgebra.lie_principal_eq_zero_of_disjoint`:
  Cartan $D$-vector identities and $D_k = 0$ splitting.
* `LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan`,
  `LieAlgebra.isSl2Triple_principal_aTwo`, `Matrix.lorentzianHyperbolicA1`,
  `LieAlgebra.lorentzianPrincipal_brackets_hyperbolicA1`,
  `LieAlgebra.isSl2Triple_lorentzianHyperbolicA1`: Cartan independence and concrete witnesses.
-/

public section

universe u v w

namespace LieAlgebra

section LinearCombinations

variable {B : Type u} {R : Type v} {L : Type w} [Fintype B]

section Additive

variable [AddCommMonoid L] [SMul R L]

/-- Weighted sum `∑ i, D i • H i` of Cartan generators. -/
def principalH (D : B → R) (H : B → L) : L := ∑ i, D i • H i

/-- Weighted sum `∑ i, p i • E i` of raising generators. -/
def principalPos (p : B → R) (E : B → L) : L := ∑ i, p i • E i

/-- Weighted sum `∑ i, q i • F i` of lowering generators. -/
def principalNeg (q : B → R) (F : B → L) : L := ∑ i, q i • F i

theorem principalH_def (D : B → R) (H : B → L) : principalH D H = ∑ i, D i • H i := by
  rw [principalH]

theorem principalPos_def (p : B → R) (E : B → L) : principalPos p E = ∑ i, p i • E i := by
  rw [principalPos]

theorem principalNeg_def (q : B → R) (F : B → L) : principalNeg q F = ∑ i, q i • F i := by
  rw [principalNeg]

end Additive

section ModuleAPI

variable [Semiring R] [AddCommMonoid L] [Module R L]

@[simp] theorem principalH_zero (H : B → L) :
    principalH (0 : B → R) H = 0 := by simp [principalH_def]

@[simp] theorem principalPos_zero (E : B → L) :
    principalPos (0 : B → R) E = 0 := by simp [principalPos_def]

@[simp] theorem principalNeg_zero (F : B → L) :
    principalNeg (0 : B → R) F = 0 := by simp [principalNeg_def]

@[simp] theorem principalH_add (D₁ D₂ : B → R) (H : B → L) :
    principalH (D₁ + D₂) H = principalH D₁ H + principalH D₂ H := by
  simp [principalH_def, add_smul, Finset.sum_add_distrib]

@[simp] theorem principalPos_add (p₁ p₂ : B → R) (E : B → L) :
    principalPos (p₁ + p₂) E = principalPos p₁ E + principalPos p₂ E := by
  simp [principalPos_def, add_smul, Finset.sum_add_distrib]

@[simp] theorem principalNeg_add (q₁ q₂ : B → R) (F : B → L) :
    principalNeg (q₁ + q₂) F = principalNeg q₁ F + principalNeg q₂ F := by
  simp [principalNeg_def, add_smul, Finset.sum_add_distrib]

@[simp] theorem principalH_smul (c : R) (D : B → R) (H : B → L) :
    principalH (c • D) H = c • principalH D H := by
  simp [principalH_def, Finset.smul_sum, smul_smul]

@[simp] theorem principalPos_smul (c : R) (p : B → R) (E : B → L) :
    principalPos (c • p) E = c • principalPos p E := by
  simp [principalPos_def, Finset.smul_sum, smul_smul]

@[simp] theorem principalNeg_smul (c : R) (q : B → R) (F : B → L) :
    principalNeg (c • q) F = c • principalNeg q F := by
  simp [principalNeg_def, Finset.smul_sum, smul_smul]

@[simp] theorem principalH_single [DecidableEq B] (i : B) (r : R) (H : B → L) :
    principalH (Pi.single i r) H = r • H i := by
  classical simp [principalH_def, Pi.single_apply]

@[simp] theorem principalPos_single [DecidableEq B] (i : B) (r : R) (E : B → L) :
    principalPos (Pi.single i r) E = r • E i := by
  classical simp [principalPos_def, Pi.single_apply]

@[simp] theorem principalNeg_single [DecidableEq B] (i : B) (r : R) (F : B → L) :
    principalNeg (Pi.single i r) F = r • F i := by
  classical simp [principalNeg_def, Pi.single_apply]

end ModuleAPI

section NegAndRestrict

variable [Ring R] [AddCommGroup L] [Module R L]

@[simp] theorem principalH_neg (D : B → R) (H : B → L) :
    principalH (-D) H = -principalH D H := by simp [principalH_def]

@[simp] theorem principalPos_neg (p : B → R) (E : B → L) :
    principalPos (-p) E = -principalPos p E := by simp [principalPos_def]

@[simp] theorem principalNeg_neg (q : B → R) (F : B → L) :
    principalNeg (-q) F = -principalNeg q F := by simp [principalNeg_def]

private theorem sum_subtype_eq_sum_of_zero {S : Set B} [Fintype S]
    (c : B → R) (v : B → L) (hc : ∀ i ∉ S, c i = 0) :
    ∑ i : S, c i.1 • v i.1 = ∑ i : B, c i • v i := by
  classical
  have hsub : ∑ i : S, c i.1 • v i.1 = ∑ i ∈ Finset.univ.filter (· ∈ S), c i • v i :=
    Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ by simp [i.2])
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, by simpa using hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsub]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
    rw [hc i (by simpa using hi), zero_smul]

/-- Restricting a Cartan linear combination to a support set `S` preserves the sum. -/
theorem principalH_restrict_eq {S : Set B} [Fintype S] (D : B → R) (H : B → L)
    (hD : ∀ i ∉ S, D i = 0) :
    principalH (D ∘ (Subtype.val : S → B)) (H ∘ Subtype.val) = principalH D H :=
  sum_subtype_eq_sum_of_zero D H hD

/-- Restricting a raising linear combination to a support set `S` preserves the sum. -/
theorem principalPos_restrict_eq {S : Set B} [Fintype S] (p : B → R) (E : B → L)
    (hp : ∀ i ∉ S, p i = 0) :
    principalPos (p ∘ (Subtype.val : S → B)) (E ∘ Subtype.val) = principalPos p E :=
  sum_subtype_eq_sum_of_zero p E hp

/-- Restricting a lowering linear combination to a support set `S` preserves the sum. -/
theorem principalNeg_restrict_eq {S : Set B} [Fintype S] (q : B → R) (F : B → L)
    (hq : ∀ i ∉ S, q i = 0) :
    principalNeg (q ∘ (Subtype.val : S → B)) (F ∘ Subtype.val) = principalNeg q F :=
  sum_subtype_eq_sum_of_zero q F hq

end NegAndRestrict

section Subalgebra

variable (R) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie subalgebra generated by `principalH D H`, `principalPos p E`, and
`principalNeg q F`. -/
def principalSubalgebra (D p q : B → R) (H E F : B → L) : LieSubalgebra R L :=
  LieSubalgebra.lieSpan R L {principalH D H, principalPos p E, principalNeg q F}

theorem principalSubalgebra_def (D p q : B → R) (H E F : B → L) :
    principalSubalgebra R D p q H E F =
      LieSubalgebra.lieSpan R L {principalH D H, principalPos p E, principalNeg q F} := by
  rw [principalSubalgebra]

@[simp] theorem principalH_mem_principalSubalgebra (D p q : B → R) (H E F : B → L) :
    principalH D H ∈ principalSubalgebra R D p q H E F := LieSubalgebra.subset_lieSpan (by simp)

@[simp] theorem principalPos_mem_principalSubalgebra (D p q : B → R) (H E F : B → L) :
    principalPos p E ∈ principalSubalgebra R D p q H E F := LieSubalgebra.subset_lieSpan (by simp)

@[simp] theorem principalNeg_mem_principalSubalgebra (D p q : B → R) (H E F : B → L) :
    principalNeg q F ∈ principalSubalgebra R D p q H E F := LieSubalgebra.subset_lieSpan (by simp)

end Subalgebra

end LinearCombinations

section SerreBrackets

section Generic

variable {B : Type u} {R : Type v} {L : Type w} [Fintype B] [CommRing R]
  [LieRing L] [LieAlgebra R L] {K : Matrix B B ℤ} {H E F : B → L}

/-- Unconditional bracket of weighted raising and lowering combinations in a Serre system. -/
theorem lie_principalPos_principalNeg_eq (hs : TauCeti.IsSerreSystem R K H E F)
    (p q : B → R) :
    ⁅principalPos p E, principalNeg q F⁆ = principalH (fun i ↦ p i * q i) H := by
  rw [principalPos_def, principalNeg_def, principalH_def, sum_lie]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie_sum, Finset.sum_eq_single i]
  · rw [smul_lie, lie_smul, hs.lie_E_F_self i, smul_smul]
  · intro j _ hji; rw [smul_lie, lie_smul, hs.lie_E_F_of_ne i j hji.symm, smul_zero, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Bracket of `principalPos p E` and `principalNeg q F` when `p i * q i = D i`. -/
theorem lie_principalPos_principalNeg (hs : TauCeti.IsSerreSystem R K H E F)
    {p q D : B → R} (hpq : ∀ i, p i * q i = D i) :
    ⁅principalPos p E, principalNeg q F⁆ = principalH D H := by
  rw [lie_principalPos_principalNeg_eq hs]; congr 1; ext i; exact hpq i

/-- Action of `principalH D H` on `principalPos p E` when `D ᵥ* K = 1`. -/
theorem lie_principalH_principalPos (hs : TauCeti.IsSerreSystem R K H E F)
    {D : B → R} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → R)) = 1) (p : B → R) :
    ⁅principalH D H, principalPos p E⁆ = principalPos p E := by
  rw [principalH_def, principalPos_def, sum_lie]; simp_rw [lie_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ∑ i : B, D i * (K i j : R) = 1 := by
    simpa [Matrix.vecMul_apply_eq_sum] using congr_fun hD j
  have hsmul : ∀ i : B, ⁅D i • H i, p j • E j⁆ = (D i * (K i j : R) * p j) • E j := fun i ↦ by
    rw [smul_lie, lie_smul, hs.lie_H_E_smul, smul_smul, smul_smul]; congr 1; ring
  simp_rw [hsmul, ← Finset.sum_smul, ← Finset.sum_mul, hcol, one_mul]

/-- Action of `principalH D H` on `principalNeg q F` when `D ᵥ* K = 1`. -/
theorem lie_principalH_principalNeg (hs : TauCeti.IsSerreSystem R K H E F)
    {D : B → R} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → R)) = 1) (q : B → R) :
    ⁅principalH D H, principalNeg q F⁆ = -principalNeg q F := by
  rw [principalH_def, principalNeg_def, sum_lie]
  simp_rw [lie_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ∑ i : B, D i * (K i j : R) = 1 := by
    simpa [Matrix.vecMul_apply_eq_sum] using congr_fun hD j
  have hsmul : ∀ i : B, ⁅D i • H i, q j • F j⁆ = -((D i * (K i j : R) * q j) • F j) :=
    fun i ↦ by
      rw [smul_lie, lie_smul, hs.lie_H_F_smul, neg_smul, smul_neg, smul_neg, smul_smul,
        smul_smul]
      congr 2; ring
  simp_rw [hsmul, Finset.sum_neg_distrib, ← Finset.sum_smul, ← Finset.sum_mul, hcol, one_mul]

/-- Generic `IsSl2Triple` specialization over a commutative ring admitting `s^2 = 2`. -/
theorem isSl2Triple_of_principal (hs : TauCeti.IsSerreSystem R K H E F)
    {D p q : B → R} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → R)) = 1)
    (hpq : ∀ i, p i * q i = D i) {s : R} (hs2 : s * s = 2)
    (hH : (2 : R) • principalH D H ≠ 0) :
    IsSl2Triple ((2 : R) • principalH D H) (s • principalPos p E) (s • principalNeg q F) where
  h_ne_zero := hH
  lie_e_f := by rw [smul_lie, lie_smul, lie_principalPos_principalNeg hs hpq, smul_smul, hs2]
  lie_h_e_nsmul := by
    rw [smul_lie, lie_smul, lie_principalH_principalPos hs hD p, smul_comm, two_smul, two_smul,
      smul_add]
  lie_h_f_nsmul := by
    rw [smul_lie, lie_smul, lie_principalH_principalNeg hs hD q, smul_neg, smul_comm,
      two_smul, two_smul, smul_add, neg_add]

/-- Lorentzian `so(1,2)` principal brackets with `J₃ := principalH D H` and `p i * q i = -D i`. -/
theorem lorentzianPrincipal_brackets (hs : TauCeti.IsSerreSystem R K H E F)
    {D p q : B → R} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → R)) = 1)
    (hpq : ∀ i, p i * q i = -D i) :
    let J3 := principalH D H
    let Jp := principalPos p E
    let Jm := principalNeg q F
    ⁅Jp, Jm⁆ = -J3 ∧ ⁅J3, Jp⁆ = Jp ∧ ⁅J3, Jm⁆ = -Jm :=
  ⟨(lie_principalPos_principalNeg hs hpq).trans (principalH_neg D H),
    lie_principalH_principalPos hs hD p, lie_principalH_principalNeg hs hD q⟩

/-- Sign-flipped Lorentzian `so(1,2)` brackets with `J₃' := -principalH D H`. -/
theorem lorentzianPrincipal_brackets_neg (hs : TauCeti.IsSerreSystem R K H E F)
    {D p q : B → R} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → R)) = 1)
    (hpq : ∀ i, p i * q i = -D i) :
    let J3' := -principalH D H
    let Jp := principalPos p E
    let Jm := principalNeg q F
    ⁅Jp, Jm⁆ = J3' ∧ ⁅J3', Jp⁆ = -Jp ∧ ⁅J3', Jm⁆ = Jm := by
  have h := lorentzianPrincipal_brackets hs hD hpq
  exact ⟨h.1, by simp [neg_lie, h.2.1], by simp [neg_lie, h.2.2]⟩

end Generic

section Real

variable {B : Type u} [Fintype B]

/-- Physics-normalized compact principal brackets over `ℝ` with `p i = √(D i)`. -/
theorem principal_brackets_real {L : Type w} [LieRing L] [LieAlgebra ℝ L]
    {K : Matrix B B ℤ} {H E F : B → L} (hs : TauCeti.IsSerreSystem ℝ K H E F)
    {D : B → ℝ} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → ℝ)) = 1) (hDpos : ∀ i, 0 ≤ D i) :
    let J3 := principalH D H
    let Jp := principalPos (fun i ↦ √(D i)) E
    let Jm := principalNeg (fun i ↦ √(D i)) F
    ⁅Jp, Jm⁆ = J3 ∧ ⁅J3, Jp⁆ = Jp ∧ ⁅J3, Jm⁆ = -Jm :=
  ⟨lie_principalPos_principalNeg hs fun i ↦ Real.mul_self_sqrt (hDpos i),
    lie_principalH_principalPos hs hD _, lie_principalH_principalNeg hs hD _⟩

/-- Real principal `IsSl2Triple` specialization when `D_i > 0` and `D ᵥ* K = 1`. -/
theorem isSl2Triple_principal {L : Type w} [LieRing L] [LieAlgebra ℝ L]
    {K : Matrix B B ℤ} {H E F : B → L} (hs : TauCeti.IsSerreSystem ℝ K H E F)
    {D : B → ℝ} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → ℝ)) = 1)
    (hDpos : ∀ i, 0 < D i) (hH : principalH D H ≠ 0) :
    IsSl2Triple ((2 : ℝ) • principalH D H)
      (√2 • principalPos (fun i ↦ √(D i)) E) (√2 • principalNeg (fun i ↦ √(D i)) F) :=
  isSl2Triple_of_principal hs hD (fun i ↦ Real.mul_self_sqrt (hDpos i).le)
    (Real.mul_self_sqrt (by norm_num)) (smul_ne_zero (by norm_num) hH)

/-- Real principal `IsSl2Triple` from linear independence of Cartan generators. -/
theorem isSl2Triple_principal_of_linearIndependent [Nonempty B]
    {L : Type w} [LieRing L] [LieAlgebra ℝ L] {K : Matrix B B ℤ} {H E F : B → L}
    (hs : TauCeti.IsSerreSystem ℝ K H E F) (hLi : LinearIndependent ℝ H)
    {D : B → ℝ} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → ℝ)) = 1) (hDpos : ∀ i, 0 < D i) :
    IsSl2Triple ((2 : ℝ) • principalH D H)
      (√2 • principalPos (fun i ↦ √(D i)) E) (√2 • principalNeg (fun i ↦ √(D i)) F) :=
  isSl2Triple_principal hs hD hDpos fun hz ↦ (hDpos _).ne' <| by
    rw [principalH_def] at hz
    exact (Fintype.linearIndependent_iff.mp hLi) D hz (Classical.arbitrary B)

/-- Real `IsSl2Triple` obtained from a Lorentzian principal system with `D_i < 0`. -/
theorem isSl2Triple_of_lorentzianPrincipal {L : Type w} [LieRing L] [LieAlgebra ℝ L]
    {K : Matrix B B ℤ} {H E F : B → L} (hs : TauCeti.IsSerreSystem ℝ K H E F)
    {D : B → ℝ} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → ℝ)) = 1)
    (hDneg : ∀ i, D i < 0) (hH : principalH D H ≠ 0) :
    IsSl2Triple ((2 : ℝ) • principalH D H)
      (√2 • principalPos (fun i ↦ √(-D i)) E) (-(√2) • principalNeg (fun i ↦ √(-D i)) F) where
  h_ne_zero := smul_ne_zero (by norm_num) hH
  lie_e_f := by
    have hbr := lorentzianPrincipal_brackets hs hD (p := fun i ↦ √(-D i))
      (q := fun i ↦ √(-D i)) (fun i ↦ Real.mul_self_sqrt (neg_pos.mpr (hDneg i)).le)
    rw [smul_lie, lie_smul, hbr.1]
    simp only [smul_neg, neg_smul, neg_neg, smul_smul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  lie_h_e_nsmul := by
    rw [smul_lie, lie_smul, lie_principalH_principalPos hs hD _, smul_comm, two_smul, two_smul,
      smul_add]
  lie_h_f_nsmul := by
    rw [smul_lie, lie_smul, lie_principalH_principalNeg hs hD _, smul_neg, ← neg_smul,
      smul_comm, neg_smul, two_smul, two_smul, smul_add, neg_add]

/-- Lorentzian `IsSl2Triple` from linear independence of Cartan generators. -/
theorem isSl2Triple_of_lorentzianPrincipal_of_linearIndependent [Nonempty B]
    {L : Type w} [LieRing L] [LieAlgebra ℝ L] {K : Matrix B B ℤ} {H E F : B → L}
    (hs : TauCeti.IsSerreSystem ℝ K H E F) (hLi : LinearIndependent ℝ H)
    {D : B → ℝ} (hD : Matrix.vecMul D (K.map (Int.cast : ℤ → ℝ)) = 1) (hDneg : ∀ i, D i < 0) :
    IsSl2Triple ((2 : ℝ) • principalH D H)
      (√2 • principalPos (fun i ↦ √(-D i)) E) (-(√2) • principalNeg (fun i ↦ √(-D i)) F) :=
  isSl2Triple_of_lorentzianPrincipal hs hD hDneg fun hz ↦ (hDneg _).ne <| by
    rw [principalH_def] at hz
    exact (Fintype.linearIndependent_iff.mp hLi) D hz (Classical.arbitrary B)

end Real

end SerreBrackets

section ConverseAndDisjoint

variable {B : Type u} {R : Type v} {L : Type w} [Fintype B] [CommRing R]
  [LieRing L] [LieAlgebra R L] {K : Matrix B B ℤ} {H E F : B → L}

/-- Linear independence of `H` equates `D i` to `p i * q i` whenever
`⁅principalPos p E, principalNeg q F⁆ = principalH D H`. -/
theorem principal_coeffs_eq_of_linearIndependent (hs : TauCeti.IsSerreSystem R K H E F)
    (hH : LinearIndependent R H) {p q D : B → R}
    (hbr : ⁅principalPos p E, principalNeg q F⁆ = principalH D H) (i : B) : D i = p i * q i := by
  rw [lie_principalPos_principalNeg_eq hs, principalH_def, principalH_def] at hbr
  exact ((Fintype.linearIndependent_iffₛ.mp hH) _ _ hbr i).symm

/-- Linear independence of `E` forces `D ᵥ* K = 1` when `⁅principalH D H, principalPos p E⁆ =
principalPos p E` and every `p i` is nonzero. -/
theorem principal_vecMul_eq_one_of_linearIndependent [IsCancelMulZero R]
    (hs : TauCeti.IsSerreSystem R K H E F) (hE : LinearIndependent R E) {D p : B → R}
    (hbr : ⁅principalH D H, principalPos p E⁆ = principalPos p E) (hp : ∀ i, p i ≠ 0) :
    Matrix.vecMul D (K.map (Int.cast : ℤ → R)) = 1 := by
  have heq : ∑ j : B, ((∑ i : B, D i * (K i j : R)) * p j) • E j = ∑ j : B, p j • E j := by
    calc ∑ j : B, ((∑ i : B, D i * (K i j : R)) * p j) • E j
        = ⁅principalH D H, principalPos p E⁆ := by
            rw [principalH_def, principalPos_def, sum_lie]; simp_rw [lie_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.sum_mul, Finset.sum_smul, smul_lie, lie_smul, hs.lie_H_E_smul,
              smul_smul, mul_comm (p j), mul_assoc]
      _ = ∑ j : B, p j • E j := by rw [hbr, principalPos_def]
  ext j
  have hj := (Fintype.linearIndependent_iffₛ.mp hE) _ _ heq j
  simpa [Matrix.vecMul_apply_eq_sum] using mul_right_cancel₀ (hp j) (hj.trans (one_mul _).symm)

section OrderedConverse

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Compact necessity converse: if `⁅principalPos p E, principalNeg p F⁆ = principalH D H` and
`H` is linearly independent, then `D i ≥ 0` (and `D i > 0` when `p i ≠ 0`). -/
theorem principal_coeffs_pos_of_linearIndependent (hs : TauCeti.IsSerreSystem R K H E F)
    (hH : LinearIndependent R H) {p D : B → R}
    (hbr : ⁅principalPos p E, principalNeg p F⁆ = principalH D H) :
    (∀ i, 0 ≤ D i) ∧ (∀ i, p i ≠ 0 → 0 < D i) := by
  have hD := principal_coeffs_eq_of_linearIndependent hs hH hbr
  exact ⟨fun i ↦ hD i ▸ mul_self_nonneg (p i), fun i hi ↦ hD i ▸ mul_self_pos.mpr hi⟩

/-- Lorentzian necessity converse: if `⁅principalPos p E, principalNeg p F⁆ = -principalH D H`
and `H` is linearly independent, then `D i ≤ 0` (and `D i < 0` when `p i ≠ 0`). -/
theorem lorentzianPrincipal_coeffs_neg_of_linearIndependent
    (hs : TauCeti.IsSerreSystem R K H E F) (hH : LinearIndependent R H) {p D : B → R}
    (hbr : ⁅principalPos p E, principalNeg p F⁆ = -principalH D H) :
    (∀ i, D i ≤ 0) ∧ (∀ i, p i ≠ 0 → D i < 0) := by
  rw [← principalH_neg] at hbr
  have hD := principal_coeffs_eq_of_linearIndependent hs hH hbr
  exact ⟨fun i ↦ neg_nonneg.mp (by simpa [← hD i] using mul_self_nonneg (p i)),
    fun i hi ↦ neg_pos.mp (by simpa [← hD i] using mul_self_pos.mpr hi)⟩

end OrderedConverse

/-- Chevalley combinations supported on disjoint `K`-orthogonal subsets `S₁, S₂` commute in all
nine generator-pair brackets. -/
theorem lie_principal_eq_zero_of_disjoint (hs : TauCeti.IsSerreSystem R K H E F)
    {S₁ S₂ : Set B} (hdisj : Disjoint S₁ S₂)
    (horth : ∀ i ∈ S₁, ∀ j ∈ S₂, K i j = 0 ∧ K j i = 0) {D₁ p₁ q₁ D₂ p₂ q₂ : B → R}
    (h1 : ∀ i ∉ S₁, D₁ i = 0 ∧ p₁ i = 0 ∧ q₁ i = 0)
    (h2 : ∀ j ∉ S₂, D₂ j = 0 ∧ p₂ j = 0 ∧ q₂ j = 0) :
    ⁅principalH D₁ H, principalH D₂ H⁆ = 0 ∧ ⁅principalH D₁ H, principalPos p₂ E⁆ = 0 ∧
      ⁅principalH D₁ H, principalNeg q₂ F⁆ = 0 ∧ ⁅principalPos p₁ E, principalH D₂ H⁆ = 0 ∧
      ⁅principalPos p₁ E, principalPos p₂ E⁆ = 0 ∧
      ⁅principalPos p₁ E, principalNeg q₂ F⁆ = 0 ∧ ⁅principalNeg q₁ F, principalH D₂ H⁆ = 0 ∧
      ⁅principalNeg q₁ F, principalPos p₂ E⁆ = 0 ∧ ⁅principalNeg q₁ F, principalNeg q₂ F⁆ = 0 := by
  have sz : ∀ {a b : B → R} {u v : B → L},
      (∀ i ∉ S₁, a i = 0) → (∀ j ∉ S₂, b j = 0) → (∀ i ∈ S₁, ∀ j ∈ S₂, ⁅u i, v j⁆ = 0) →
      ⁅∑ i : B, a i • u i, ∑ j : B, b j • v j⁆ = 0 := fun ha hb huv ↦ by
    rw [sum_lie]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [lie_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hi : i ∈ S₁ <;> by_cases hj : j ∈ S₂
    · rw [smul_lie, lie_smul, huv i hi j hj, smul_zero, smul_zero]
    · rw [hb j hj, zero_smul, lie_zero]
    · rw [ha i hi, zero_smul, zero_lie]
    · rw [ha i hi, zero_smul, zero_lie]
  have hne : ∀ i ∈ S₁, ∀ j ∈ S₂, i ≠ j := fun i hi j hj hij ↦
    Set.disjoint_left.mp hdisj hi (hij ▸ hj)
  exact ⟨sz (fun i hi ↦ (h1 i hi).1) (fun j hj ↦ (h2 j hj).1) (fun i _ j _ ↦ hs.lie_H_H i j),
    sz (fun i hi ↦ (h1 i hi).1) (fun j hj ↦ (h2 j hj).2.1)
      (fun i hi j hj ↦ by simp [hs.lie_H_E i j, (horth i hi j hj).1]),
    sz (fun i hi ↦ (h1 i hi).1) (fun j hj ↦ (h2 j hj).2.2)
      (fun i hi j hj ↦ by simp [hs.lie_H_F i j, (horth i hi j hj).1]),
    sz (fun i hi ↦ (h1 i hi).2.1) (fun j hj ↦ (h2 j hj).1) (fun i hi j hj ↦ by
      rw [← lie_skew, hs.lie_H_E j i, (horth i hi j hj).2, zero_smul, neg_zero]),
    sz (fun i hi ↦ (h1 i hi).2.1) (fun j hj ↦ (h2 j hj).2.1)
      (fun i hi j hj ↦ hs.lie_E_E_of_eq_zero (horth i hi j hj).1),
    sz (fun i hi ↦ (h1 i hi).2.1) (fun j hj ↦ (h2 j hj).2.2)
      (fun i hi j hj ↦ hs.lie_E_F_of_ne i j (hne i hi j hj)),
    sz (fun i hi ↦ (h1 i hi).2.2) (fun j hj ↦ (h2 j hj).1) (fun i hi j hj ↦ by
      rw [← lie_skew, hs.lie_H_F j i, (horth i hi j hj).2, zero_smul, neg_zero, neg_zero]),
    sz (fun i hi ↦ (h1 i hi).2.2) (fun j hj ↦ (h2 j hj).2.1) (fun i hi j hj ↦ by
      rw [← lie_skew, hs.lie_E_F_of_ne j i (hne i hi j hj).symm, neg_zero]),
    sz (fun i hi ↦ (h1 i hi).2.2) (fun j hj ↦ (h2 j hj).2.2)
      (fun i hi j hj ↦ hs.lie_F_F_of_eq_zero (horth i hi j hj).1)⟩

end ConverseAndDisjoint

end LieAlgebra

namespace Matrix

section CartanDVector

variable {B : Type u} {R : Type v} [Fintype B] [CommRing R]

private theorem sum_eq_dotProduct_mulVec_of_vecMul_eq_one {K : Matrix B B R} {D : B → R}
    (hD : D ᵥ* K = 1) : ∑ i, D i = D ⬝ᵥ (K *ᵥ D) := by
  rw [dotProduct_mulVec, hD]; simp [dotProduct]

/-- On a nonempty index type, if `D ᵥ* K = 1` and `∀ i, D i < 0`, then `D ⬝ᵥ (K *ᵥ D) < 0`. -/
theorem dotProduct_mulVec_lt_zero_of_vecMul_eq_one [Nonempty B] [LinearOrder R]
    [IsStrictOrderedRing R] {K : Matrix B B R} {D : B → R}
    (hD : D ᵥ* K = 1) (hneg : ∀ i, D i < 0) : D ⬝ᵥ (K *ᵥ D) < 0 := by
  rw [← sum_eq_dotProduct_mulVec_of_vecMul_eq_one hD]
  simpa [Finset.sum_neg_distrib] using
    Finset.sum_pos (fun i _ ↦ neg_pos.mpr (hneg i)) Finset.univ_nonempty

/-- Over `ℝ` on a nonempty index type, a matrix admitting `D ᵥ* K = 1` with `∀ i, D i < 0`
cannot be positive semidefinite. -/
theorem not_posSemidef_of_vecMul_eq_one_of_neg [Nonempty B] {K : Matrix B B ℝ} {D : B → ℝ}
    (hD : D ᵥ* K = 1) (hneg : ∀ i, D i < 0) : ¬ K.PosSemidef := fun hpos ↦
  (by simpa using hpos.dotProduct_mulVec_nonneg D : 0 ≤ D ⬝ᵥ (K *ᵥ D)).not_gt
    (dotProduct_mulVec_lt_zero_of_vecMul_eq_one hD hneg)

section InvDVector

variable [DecidableEq B]

/-- When `IsUnit K.det`, `D ᵥ* K = 1` holds iff `D i = ∑ j, K⁻¹ j i` for all `i`. -/
theorem vecMul_eq_one_iff_eq_sum_inv {K : Matrix B B R} (hK : IsUnit K.det) (D : B → R) :
    D ᵥ* K = 1 ↔ ∀ i, D i = ∑ j, K⁻¹ j i := by
  have hrow : (1 ᵥ* K⁻¹ : B → R) = fun i ↦ ∑ j, K⁻¹ j i := by
    ext i; simp [vecMul_apply_eq_sum]
  constructor
  · intro hD i
    have h := congr_arg (fun v ↦ v ᵥ* K⁻¹) hD
    rw [vecMul_vecMul, mul_nonsing_inv K hK, vecMul_one] at h
    simpa [hrow] using congr_fun h i
  · intro hD
    have hD' : D = (1 : B → R) ᵥ* K⁻¹ := by ext i; rw [hD i, hrow]
    rw [hD', vecMul_vecMul, nonsing_inv_mul K hK, vecMul_one]

/-- The sum of entries of `1 ᵥ* K⁻¹` equals the quadratic form `1 ⬝ᵥ K⁻¹ *ᵥ 1`. -/
theorem sum_vecMul_eq_quadForm_inv (K : Matrix B B R) :
    ∑ i, ((1 : B → R) ᵥ* K⁻¹) i = (1 : B → R) ⬝ᵥ (K⁻¹ *ᵥ (1 : B → R)) := by
  rw [dotProduct_mulVec]; simp [dotProduct]

/-- If `IsUnit K.det` and `D ᵥ* K = 1`, then `∑ i, D i = 1 ⬝ᵥ K⁻¹ *ᵥ 1`. -/
theorem sum_eq_quadForm_inv_of_vecMul_eq_one {K : Matrix B B R} {D : B → R}
    (hK : IsUnit K.det) (hD : D ᵥ* K = 1) :
    ∑ i, D i = (1 : B → R) ⬝ᵥ (K⁻¹ *ᵥ (1 : B → R)) := by
  rw [← sum_vecMul_eq_quadForm_inv K]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(vecMul_eq_one_iff_eq_sum_inv hK D).mp hD i]
  simp [vecMul_apply_eq_sum]

/-- On a nonempty index type, if `IsUnit K.det`, `D ᵥ* K = 1`, and `∀ i, D i < 0`, then
`∑ i, (1 ᵥ* K⁻¹) i < 0`. -/
theorem sum_vecMul_lt_zero_of_neg [Nonempty B] [LinearOrder R] [IsStrictOrderedRing R]
    {K : Matrix B B R} {D : B → R} (hK : IsUnit K.det) (hD : D ᵥ* K = 1)
    (hneg : ∀ i, D i < 0) : ∑ i, ((1 : B → R) ᵥ* K⁻¹) i < 0 := by
  rw [sum_vecMul_eq_quadForm_inv, ← sum_eq_quadForm_inv_of_vecMul_eq_one hK hD]
  simpa [Finset.sum_neg_distrib] using
    Finset.sum_pos (fun i _ ↦ neg_pos.mpr (hneg i)) Finset.univ_nonempty

end InvDVector

private theorem sum_subtype_filter_eq (S : Set B) [Fintype S] [DecidablePred (· ∈ S)]
    (f : B → R) : ∑ i : S, f i.1 = ∑ i ∈ Finset.univ.filter (· ∈ S), f i :=
  Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ by simp [i.2])
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, by simpa using hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Multi-node `D_k = 0` splitting: if `D ᵥ* K = 1`, `D` vanishes on `Z`, and `S` has no
incoming `K`-edges from outside `S ∪ Z`, then `(D ∘ Subtype.val) ᵥ* K|_S = 1`. -/
theorem vecMul_submatrix_eq_one_of_eq_zero_on {K : Matrix B B R} {D : B → R}
    {Z S : Set B} [Fintype S] (hD : D ᵥ* K = 1) (hZ : ∀ k ∈ Z, D k = 0)
    (hclosed : ∀ i ∉ S, ∀ j ∈ S, i ∉ Z → K i j = 0) :
    (D ∘ (Subtype.val : S → B)) ᵥ*
      (K.submatrix (Subtype.val : S → B) (Subtype.val : S → B)) = 1 := by
  classical
  ext j
  have hj : ∑ i : B, D i * K i j.1 = 1 := by simpa [vecMul_apply_eq_sum] using congr_fun hD j.1
  rw [vecMul_apply_eq_sum]; simp only [Function.comp_apply, submatrix_apply, Pi.one_apply]
  rw [sum_subtype_filter_eq S (fun i ↦ D i * K i j.1), ← hj]
  refine Finset.sum_subset (Finset.filter_subset (· ∈ S) Finset.univ) fun i _ hi ↦ ?_
  by_cases hiZ : i ∈ Z
  · rw [hZ i hiZ, zero_mul]
  · rw [hclosed i (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) j.1 j.2 hiZ,
      mul_zero]

/-- Single-node `D_k = 0` decomposition: if `D ᵥ* K = 1`, `D k = 0`, and `S : Set B` avoids
`k` and is closed under `K`-coupling outside `k`, then `(D ∘ Subtype.val) ᵥ* K|_S = 1`. -/
theorem vecMul_submatrix_eq_one_of_zero_at {K : Matrix B B R} {D : B → R} {k : B}
    {S : Set B} [Fintype S] (hD : D ᵥ* K = 1) (hk : D k = 0) (hkS : k ∉ S)
    (hclosed : ∀ i ∉ S, ∀ j ∈ S, i ≠ k → K i j = 0) :
    (D ∘ (Subtype.val : S → B)) ᵥ*
      (K.submatrix (Subtype.val : S → B) (Subtype.val : S → B)) = 1 := by
  classical
  ext j
  have hj : ∑ i : B, D i * K i j.1 = 1 := by simpa [vecMul_apply_eq_sum] using congr_fun hD j.1
  have hsub : Finset.univ.filter (· ∈ S) ⊆ Finset.univ.erase k := fun i hi ↦
    Finset.mem_erase.mpr
      ⟨fun hik ↦ hkS (hik ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ _⟩
  rw [vecMul_apply_eq_sum]; simp only [Function.comp_apply, submatrix_apply, Pi.one_apply]
  rw [sum_subtype_filter_eq S (fun i ↦ D i * K i j.1), ← hj,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ D i * K i j.1) (Finset.mem_univ k),
    hk, zero_mul, zero_add]
  refine Finset.sum_subset hsub fun i hi hiS ↦ ?_
  rw [hclosed i (fun h ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) j.1 j.2
    (Finset.mem_erase.mp hi).1, mul_zero]

end CartanDVector

end Matrix

namespace LieAlgebra

section SerreCartanIndependence

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev FreeWordAlg (B : Type u) (R : Type v) [Semiring R] :=
  MonoidAlgebra R (FreeMonoid B)

variable {B : Type u} {R : Type v} [CommRing R]

private theorem single_one_eq : MonoidAlgebra.single (1 : FreeMonoid B) (1 : R) = 1 := rfl

private noncomputable def wordLift {N : Type*} [AddCommMonoid N] [Module R N]
    (f : FreeMonoid B → N) : FreeWordAlg B R →ₗ[R] N :=
  (Finsupp.linearCombination R f).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem word_linear_ext {N : Type*} [AddCommMonoid N] [Module R N]
    {g₁ g₂ : FreeWordAlg B R →ₗ[R] N}
    (h : ∀ w : FreeMonoid B, g₁ (MonoidAlgebra.single w 1) = g₂ (MonoidAlgebra.single w 1)) :
    g₁ = g₂ := by
  have hcomp : g₁.comp (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap =
      g₂.comp (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap :=
    Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring (by simp [h w])
  exact LinearMap.ext fun x ↦ by
    simpa using LinearMap.congr_fun hcomp (MonoidAlgebra.coeffLinearEquiv R x)

private def kmWeight (K : Matrix B B ℤ) (i : B) (w : FreeMonoid B) : ℤ :=
  (w.toList.map (K i)).sum

private noncomputable def kmF (i : B) : Module.End R (FreeWordAlg B R) :=
  LinearMap.mulLeft R (MonoidAlgebra.single (FreeMonoid.of i) 1)

private noncomputable def kmH (K : Matrix B B ℤ) (Λ : B → R) (i : B) :
    Module.End R (FreeWordAlg B R) :=
  wordLift fun w ↦ (Λ i - (kmWeight K i w : R)) • MonoidAlgebra.single w 1

private theorem kmH_single (K : Matrix B B ℤ) (Λ : B → R) (i : B) (w : FreeMonoid B) :
    kmH K Λ i (MonoidAlgebra.single w 1) =
      (Λ i - (kmWeight K i w : R)) • MonoidAlgebra.single w 1 := by simp [kmH, wordLift]

private theorem kmH_mul (K : Matrix B B ℤ) (Λ : B → R) (i : B) (x y : FreeWordAlg B R) :
    kmH K Λ i (x * y) = kmH K Λ i x * y + x * kmH K Λ i y - Λ i • (x * y) := by
  have hx : ∀ x : FreeWordAlg B R, ∀ v : FreeMonoid B,
      kmH K Λ i (x * MonoidAlgebra.single v 1) =
        kmH K Λ i x * MonoidAlgebra.single v 1 + x * kmH K Λ i (MonoidAlgebra.single v 1) -
          Λ i • (x * MonoidAlgebra.single v 1) := fun x v ↦ by
    refine LinearMap.congr_fun (word_linear_ext (g₁ := (kmH K Λ i).comp
      (LinearMap.mulRight R (MonoidAlgebra.single v 1)))
      (g₂ := ((LinearMap.mulRight R (MonoidAlgebra.single v 1)).comp (kmH K Λ i) +
        LinearMap.mulRight R (kmH K Λ i (MonoidAlgebra.single v 1))) -
          Λ i • LinearMap.mulRight R (MonoidAlgebra.single v 1)) fun u ↦ ?_) x
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, kmH_single, MonoidAlgebra.single_mul_single,
      mul_one, smul_mul_assoc, mul_smul_comm, kmWeight, FreeMonoid.toList_mul, List.map_append,
      List.sum_append, Int.cast_add]
    rw [← add_smul, ← sub_smul]; congr 1; ring
  refine LinearMap.congr_fun (word_linear_ext (g₁ := (kmH K Λ i).comp (LinearMap.mulLeft R x))
    (g₂ := (LinearMap.mulLeft R (kmH K Λ i x) + (LinearMap.mulLeft R x).comp (kmH K Λ i)) -
      Λ i • LinearMap.mulLeft R x) fun v ↦ ?_) y
  simpa using hx x v

private noncomputable def kmEList [DecidableEq B] (K : Matrix B B ℤ) (Λ : B → R) (i : B) :
    List B → FreeWordAlg B R
  | [] => 0
  | j :: l =>
      (if i = j then kmH K Λ i (MonoidAlgebra.single (FreeMonoid.ofList l) 1) else 0) +
        MonoidAlgebra.single (FreeMonoid.of j) 1 * kmEList K Λ i l

private noncomputable def kmE [DecidableEq B] (K : Matrix B B ℤ) (Λ : B → R) (i : B) :
    Module.End R (FreeWordAlg B R) := wordLift fun w ↦ kmEList K Λ i w.toList

private theorem kmE_one [DecidableEq B] (K : Matrix B B ℤ) (Λ : B → R) (i : B) :
    kmE K Λ i (1 : FreeWordAlg B R) = 0 := by
  rw [← single_one_eq, kmE, wordLift]; simp [kmEList]

private theorem kmE_kmF_apply [DecidableEq B] (K : Matrix B B ℤ) (Λ : B → R) (i j : B)
    (z : FreeWordAlg B R) :
    kmE K Λ i (kmF (R := R) j z) =
      (if i = j then kmH K Λ i z else 0) + kmF (R := R) j (kmE K Λ i z) := by
  have h : (kmE K Λ i).comp (kmF (R := R) j) =
      (if i = j then kmH K Λ i else 0) + (kmF (R := R) j).comp (kmE K Λ i) :=
    word_linear_ext fun w ↦ by
      by_cases hij : i = j <;>
        simp [hij, kmE, wordLift, kmF, MonoidAlgebra.single_mul_single, kmEList,
          FreeMonoid.ofList_toList]
  have hz := LinearMap.congr_fun h z
  by_cases hij : i = j <;> simpa [hij] using hz

private theorem lie_kmH_kmH (K : Matrix B B ℤ) (Λ : B → R) (i j : B) :
    ⁅kmH K Λ i, kmH K Λ j⁆ = 0 := word_linear_ext fun w ↦ by
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.zero_apply, kmH_single, map_smul, smul_smul, sub_eq_zero]; rw [mul_comm]

private theorem lie_kmE_kmF_self [DecidableEq B] (K : Matrix B B ℤ) (Λ : B → R) (i : B) :
    ⁅kmE K Λ i, kmF (R := R) i⁆ = kmH K Λ i := by
  ext z; simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, kmE_kmF_apply]

private theorem lie_kmE_kmF_of_ne [DecidableEq B] (K : Matrix B B ℤ) (Λ : B → R)
    {i j : B} (hij : i ≠ j) : ⁅kmE K Λ i, kmF (R := R) j⁆ = 0 := by
  ext z; simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, kmE_kmF_apply, hij]

private theorem lie_kmH_kmF (K : Matrix B B ℤ) (Λ : B → R) (i j : B) :
    ⁅kmH K Λ i, kmF (R := R) j⁆ = -(K i j • kmF (R := R) j) := word_linear_ext fun w ↦ by
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.neg_apply, LinearMap.smul_apply, kmF, LinearMap.mulLeft_apply,
    MonoidAlgebra.single_mul_single, mul_one, kmH_single, map_smul, kmWeight,
    FreeMonoid.toList_of_mul, List.map_cons, List.sum_cons, Int.cast_add]
  rw [← sub_smul, ← Int.cast_smul_eq_zsmul R, ← neg_smul]; congr 1; ring

private theorem lie_kmH_kmE [DecidableEq B] (K : Matrix B B ℤ) (Λ : B → R) (i j : B) :
    ⁅kmH K Λ i, kmE K Λ j⁆ = K i j • kmE K Λ j := by
  refine word_linear_ext fun w ↦ ?_
  induction w using FreeMonoid.inductionOn' with
  | one =>
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, single_one_eq, kmE_one, map_zero, zero_sub]
    rw [← single_one_eq, kmH_single, map_smul, single_one_eq, kmE_one, smul_zero, neg_zero,
      smul_zero]
  | of_mul a u ih =>
    have hE := kmE_kmF_apply K Λ j a (MonoidAlgebra.single u 1)
    have hEF : kmF (R := R) a (MonoidAlgebra.single u 1) =
        MonoidAlgebra.single (FreeMonoid.of a * u) 1 := by
      simp [kmF, MonoidAlgebra.single_mul_single]
    have hHF := LinearMap.congr_fun (lie_kmH_kmF (R := R) K Λ i a)
      (kmE K Λ j (MonoidAlgebra.single u 1))
    have hHH := LinearMap.congr_fun (lie_kmH_kmH K Λ i j) (MonoidAlgebra.single u 1)
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hHF hHH ih ⊢
    rw [kmH_single (w := FreeMonoid.of a * u), kmWeight, FreeMonoid.toList_of_mul,
      List.map_cons, List.sum_cons, Int.cast_add, map_smul]
    rw [← hEF, hE, map_add]
    have hEu : kmE K Λ j (kmH K Λ i (MonoidAlgebra.single u 1)) =
        (Λ i - (kmWeight K i u : R)) • kmE K Λ j (MonoidAlgebra.single u 1) := by
      rw [kmH_single, map_smul]
    by_cases hja : j = a
    · subst hja
      have hHu' : kmH K Λ i (kmH K Λ j (MonoidAlgebra.single u 1)) =
          (Λ i - (kmWeight K i u : R)) • kmH K Λ j (MonoidAlgebra.single u 1) := by
        rw [sub_eq_zero.mp hHH, kmH_single, map_smul]
      simp only [↓reduceIte, ← Int.cast_smul_eq_zsmul R] at hHF ih ⊢
      dsimp only [kmWeight] at hEu hHu'
      rw [hHu', sub_eq_iff_eq_add.mp hHF, sub_eq_iff_eq_add.mp ih, hEu, map_add, map_smul,
        map_smul]
      module
    · simp only [hja, ↓reduceIte, zero_add, map_zero, ← Int.cast_smul_eq_zsmul R] at hHF ih ⊢
      dsimp only [kmWeight] at hEu
      rw [sub_eq_iff_eq_add.mp hHF, sub_eq_iff_eq_add.mp ih, hEu, map_add, map_smul, map_smul]
      module

private theorem lie_h_ad_e_pow {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {h e v : L'} {a : ℤ} (hhe : ⁅h, e⁆ = (2 : ℤ) • e) (hhv : ⁅h, v⁆ = a • v) :
    ∀ n : ℕ, ⁅h, (ad R L' e ^ n) v⁆ = (a + 2 * (n : ℤ)) • (ad R L' e ^ n) v
  | 0 => by simpa using hhv
  | n + 1 => by
    rw [pow_succ', mul_apply_eq_comp, ad_apply, leibniz_lie h, hhe,
      lie_h_ad_e_pow hhe hhv n, zsmul_lie, lie_zsmul, ← add_zsmul]
    congr 1; push_cast; ring

private theorem lie_f_ad_e_pow_succ {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {h e f v : L'} {a : ℤ} (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℤ) • e)
    (hfv : ⁅f, v⁆ = 0) (hhv : ⁅h, v⁆ = a • v) :
    ∀ n : ℕ, ⁅f, (ad R L' e ^ (n + 1)) v⁆ =
      ((n + 1 : ℤ) * (-a - (n : ℤ))) • (ad R L' e ^ n) v
  | 0 => by
    simp only [pow_one, pow_zero, one_apply_eq_self, ad_apply, Nat.cast_zero, zero_add,
      sub_zero, one_mul]
    rw [leibniz_lie f, ← lie_skew f e, hef, neg_lie, hhv, hfv, lie_zero, add_zero, neg_zsmul]
  | n + 1 => by
    rw [pow_succ' (ad R L' e) (n + 1), mul_apply_eq_comp, ad_apply,
      leibniz_lie f, ← lie_skew f e, hef, neg_lie, lie_h_ad_e_pow hhe hhv (n + 1),
      lie_f_ad_e_pow_succ hef hhe hfv hhv n, lie_zsmul]
    have hstep : ⁅e, (ad R L' e ^ n) v⁆ = (ad R L' e ^ (n + 1)) v := by
      rw [pow_succ', mul_apply_eq_comp, ad_apply]
    rw [hstep, ← neg_zsmul, ← add_zsmul]
    congr 1; push_cast; ring

private theorem lie_comm_ad_pow {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {z e w : L'} (hze : ⁅z, e⁆ = 0) :
    ∀ n : ℕ, ⁅z, (ad R L' e ^ n) w⁆ = (ad R L' e ^ n) ⁅z, w⁆
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', mul_apply_eq_comp, ad_apply, leibniz_lie z, hze, zero_lie, zero_add,
      lie_comm_ad_pow hze n]
    rw [mul_apply_eq_comp, ad_apply]

private theorem lie_serre_op_eq_zero {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {K : Matrix B B ℤ} (hdiag : ∀ i, K i i = 2) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hzero : ∀ i j, K i j = 0 → K j i = 0) {H' E' F' : B → L'}
    (hEFs : ∀ i, ⁅E' i, F' i⁆ = H' i) (hEFn : ∀ i j, i ≠ j → ⁅E' i, F' j⁆ = 0)
    (hHE : ∀ i j, ⁅H' i, E' j⁆ = K i j • E' j) (k : B) {i j : B} (hij : i ≠ j) :
    ⁅F' k, (ad R L' (E' i) ^ (-K i j).toNat) ⁅E' i, E' j⁆⁆ = 0 := by
  classical
  have h1 : (ad R L' (E' i) ^ (-K i j).toNat) ⁅E' i, E' j⁆ =
      (ad R L' (E' i) ^ ((-K i j).toNat + 1)) (E' j) := by
    rw [pow_succ, mul_apply_eq_comp, ad_apply]
  rw [h1]
  by_cases hki : k = i
  · subst hki
    have h0 := lie_f_ad_e_pow_succ (R := R) (hef := hEFs k) (hhe := by rw [hHE, hdiag k])
      (hfv := by rw [← lie_skew, hEFn j k hij.symm, neg_zero]) (hhv := hHE k j) (-K k j).toNat
    have hc : ((-K k j).toNat : ℤ) = -K k j := Int.toNat_of_nonneg (neg_nonneg.mpr (hoff k j hij))
    simpa [hc] using h0
  · rw [lie_comm_ad_pow (by rw [← lie_skew, hEFn i k (Ne.symm hki), neg_zero])
      ((-K i j).toNat + 1)]
    by_cases hkj : k = j
    · subst hkj; rw [← lie_skew (F' k), hEFs k]
      cases hm : (-K i k).toNat with
      | zero =>
        have hik0 : K i k = 0 := by have := hoff i k hij; lia
        rw [zero_add, pow_one, ad_apply, lie_neg, ← lie_skew, hHE, hzero i k hik0,
          zero_zsmul, neg_zero, neg_zero]
      | succ m =>
        rw [Nat.succ_add, pow_succ, mul_apply_eq_comp, ad_apply, lie_neg, ← lie_skew, hHE,
          neg_neg, pow_succ, mul_apply_eq_comp, ad_apply, lie_zsmul, lie_self,
          zsmul_zero, map_zero]
    · rw [← lie_skew (F' k), hEFn j k (Ne.symm hkj), neg_zero, map_zero]

private theorem serrePos_eq_zero [DecidableEq B] {K : Matrix B B ℤ} (Λ : B → R)
    (hdiag : ∀ i, K i i = 2) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hzero : ∀ i j, K i j = 0 → K j i = 0) (i j : B) :
    (ad R _ (kmE K Λ i) ^ (-K i j).toNat) ⁅kmE K Λ i, kmE K Λ j⁆ = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · refine word_linear_ext fun w ↦ ?_
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [single_one_eq]
      suffices h0 : ∀ n : ℕ, ((ad R _ (kmE K Λ i) ^ n) ⁅kmE K Λ i, kmE K Λ j⁆) 1 = 0 from h0 _
      intro n; induction n with
      | zero => simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, kmE_one]
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ad_apply, LieRing.of_associative_ring_bracket,
          LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
        simp only [ih, kmE_one, map_zero, sub_zero]
    | of_mul a u ih =>
      have hcomm := LinearMap.congr_fun (lie_serre_op_eq_zero (R := R) hdiag hoff hzero
        (lie_kmE_kmF_self K Λ) (fun _ _ ↦ lie_kmE_kmF_of_ne K Λ) (lie_kmH_kmE K Λ) a hij)
        (MonoidAlgebra.single u 1)
      have hEF : kmF (R := R) a (MonoidAlgebra.single u 1) =
          MonoidAlgebra.single (FreeMonoid.of a * u) 1 := by
        simp [kmF, MonoidAlgebra.single_mul_single]
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp] at hcomm
      rw [← hEF, ← sub_eq_zero.mp hcomm]
      simp only [ih, map_zero, LinearMap.zero_apply]

private noncomputable def lenGeTwo : Submodule R (FreeWordAlg B R) :=
  Submodule.span R {z | ∃ w : FreeMonoid B, 2 ≤ w.toList.length ∧ z = MonoidAlgebra.single w 1}

private theorem single_mul_lenGeTwo {z : FreeWordAlg B R} (hz : z ∈ lenGeTwo (B := B) (R := R))
    (a b : FreeMonoid B) :
    MonoidAlgebra.single a 1 * z * MonoidAlgebra.single b 1 ∈ lenGeTwo (B := B) (R := R) := by
  let P : Submodule R (FreeWordAlg B R) := (lenGeTwo (B := B) (R := R)).comap
    ((LinearMap.mulRight R (MonoidAlgebra.single b 1)).comp
      (LinearMap.mulLeft R (MonoidAlgebra.single a 1)))
  change z ∈ P
  refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.subset_span
    ⟨a * w * b, by simp [FreeMonoid.toList_mul, List.length_append]; omega, ?_⟩
  simp [mul_assoc, MonoidAlgebra.single_mul_single]

private theorem coeff_one_eq_zero_of_mem_lenGeTwo {z : FreeWordAlg B R}
    (hz : z ∈ lenGeTwo (B := B) (R := R)) : MonoidAlgebra.coeff z 1 = 0 := by
  let P : Submodule R (FreeWordAlg B R) := LinearMap.ker
    ((Finsupp.lapply (1 : FreeMonoid B)).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)
  change z ∈ P
  refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨w, hw, rfl⟩
  have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
  simp [P, MonoidAlgebra.coeff_single, hw1.symm]

private theorem ad_mulLeft_eq_mulLeft (a b : FreeWordAlg B R) :
    ⁅LinearMap.mulLeft R a, LinearMap.mulLeft R b⁆ = LinearMap.mulLeft R (a * b - b * a) := by
  ext x; simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, mul_assoc, sub_mul]

private noncomputable def serreNegOp (K : Matrix B B ℤ) (i j : B) :
    Module.End R (FreeWordAlg B R) :=
  (ad R _ (kmF (R := R) i) ^ (-K i j).toNat) ⁅kmF (R := R) i, kmF (R := R) j⁆

private theorem ad_kmF_eq_mulLeft (i j : B) : ∀ n : ℕ,
    ∃ y ∈ lenGeTwo (B := B) (R := R),
      (ad R (Module.End R (FreeWordAlg B R)) (kmF (R := R) i) ^ n)
        ⁅kmF (R := R) i, kmF (R := R) j⁆ = LinearMap.mulLeft R y
  | 0 => by
    refine ⟨_, Submodule.sub_mem _
      (Submodule.subset_span ⟨FreeMonoid.of i * FreeMonoid.of j, by simp, rfl⟩)
      (Submodule.subset_span ⟨FreeMonoid.of j * FreeMonoid.of i, by simp, rfl⟩), ?_⟩
    simpa [kmF] using ad_mulLeft_eq_mulLeft
      (MonoidAlgebra.single (FreeMonoid.of i) (1 : R)) (MonoidAlgebra.single (FreeMonoid.of j) 1)
  | n + 1 => by
    obtain ⟨y, hy, hny⟩ := ad_kmF_eq_mulLeft i j n
    refine ⟨MonoidAlgebra.single (FreeMonoid.of i) 1 * y -
        y * MonoidAlgebra.single (FreeMonoid.of i) 1,
      Submodule.sub_mem _
        (by simpa [single_one_eq] using single_mul_lenGeTwo hy (FreeMonoid.of i) 1)
        (by simpa [single_one_eq] using single_mul_lenGeTwo hy 1 (FreeMonoid.of i)), ?_⟩
    rw [pow_succ', mul_apply_eq_comp, ad_apply, hny]
    exact ad_mulLeft_eq_mulLeft _ y

private theorem serreNegOp_eq_mulLeft (K : Matrix B B ℤ) (i j : B) :
    serreNegOp (R := R) K i j = LinearMap.mulLeft R (serreNegOp K i j 1) ∧
      serreNegOp (R := R) K i j 1 ∈ lenGeTwo (B := B) (R := R) := by
  obtain ⟨y, hy, hny⟩ := ad_kmF_eq_mulLeft (R := R) i j (-K i j).toNat
  have h1 : serreNegOp (R := R) K i j 1 = y := by
    rw [serreNegOp, hny, LinearMap.mulLeft_apply, mul_one]
  exact ⟨by rw [serreNegOp, hny, LinearMap.mulLeft_apply, mul_one], h1 ▸ hy⟩

private noncomputable def kmIdeal (K : Matrix B B ℤ) :
    Submodule R (FreeWordAlg B R) :=
  Submodule.span R {z | ∃ i j : B, i ≠ j ∧ ∃ a b : FreeMonoid B,
    z = MonoidAlgebra.single a 1 * serreNegOp (R := R) K i j 1 * MonoidAlgebra.single b 1}

private theorem single_mul_mem_kmIdeal {K : Matrix B B ℤ}
    {z : FreeWordAlg B R} (hz : z ∈ kmIdeal (R := R) K) (c : FreeMonoid B) :
    MonoidAlgebra.single c 1 * z ∈ kmIdeal (R := R) K := by
  let P : Submodule R (FreeWordAlg B R) :=
    (kmIdeal (R := R) K).comap (LinearMap.mulLeft R (MonoidAlgebra.single c 1))
  change z ∈ P; refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨i, j, hij, a, b, rfl⟩
  refine Submodule.subset_span ⟨i, j, hij, c * a, b, ?_⟩
  simp only [LinearMap.mulLeft_apply]
  rw [← mul_assoc, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]

private theorem mul_mem_kmIdeal_left {K : Matrix B B ℤ}
    {z : FreeWordAlg B R} (hz : z ∈ kmIdeal (R := R) K) (x : FreeWordAlg B R) :
    x * z ∈ kmIdeal (R := R) K := by
  let P : Submodule R (FreeWordAlg B R) := (kmIdeal (R := R) K).comap (LinearMap.mulRight R z)
  have htop : P.mkQ = 0 := word_linear_ext fun c ↦
    (Submodule.Quotient.mk_eq_zero P).mpr (single_mul_mem_kmIdeal hz c)
  exact (Submodule.Quotient.mk_eq_zero P).mp (LinearMap.congr_fun htop x)

private theorem mul_single_mem_kmIdeal {K : Matrix B B ℤ}
    {z : FreeWordAlg B R} (hz : z ∈ kmIdeal (R := R) K) (c : FreeMonoid B) :
    z * MonoidAlgebra.single c 1 ∈ kmIdeal (R := R) K := by
  let P : Submodule R (FreeWordAlg B R) :=
    (kmIdeal (R := R) K).comap (LinearMap.mulRight R (MonoidAlgebra.single c 1))
  change z ∈ P; refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨i, j, hij, a, b, rfl⟩
  refine Submodule.subset_span ⟨i, j, hij, a, b * c, ?_⟩
  simp [mul_assoc, MonoidAlgebra.single_mul_single]

private theorem mul_mem_kmIdeal_right {K : Matrix B B ℤ}
    {z : FreeWordAlg B R} (hz : z ∈ kmIdeal (R := R) K) (y : FreeWordAlg B R) :
    z * y ∈ kmIdeal (R := R) K := by
  let P : Submodule R (FreeWordAlg B R) := (kmIdeal (R := R) K).comap (LinearMap.mulLeft R z)
  have htop : P.mkQ = 0 := word_linear_ext fun c ↦
    (Submodule.Quotient.mk_eq_zero P).mpr (mul_single_mem_kmIdeal hz c)
  exact (Submodule.Quotient.mk_eq_zero P).mp (LinearMap.congr_fun htop y)

private theorem serreNeg_mem_kmIdeal (K : Matrix B B ℤ)
    {i j : B} (hij : i ≠ j) (x : FreeWordAlg B R) :
    serreNegOp (R := R) K i j x ∈ kmIdeal (R := R) K := by
  rw [(serreNegOp_eq_mulLeft K i j).1, LinearMap.mulLeft_apply]
  have h1 : serreNegOp (R := R) K i j 1 ∈ kmIdeal (R := R) K :=
    Submodule.subset_span ⟨i, j, hij, 1, 1, by simp [single_one_eq]⟩
  exact mul_mem_kmIdeal_right h1 x

private theorem lie_kmH_ad_kmF (K : Matrix B B ℤ) (Λ : B → R) (k i j : B) :
    ∀ n : ℕ,
      ⁅kmH K Λ k, (ad R _ (kmF (R := R) i) ^ n) ⁅kmF (R := R) i, kmF (R := R) j⁆⁆ =
        (-((n + 1 : ℤ) * K k i + K k j)) •
          (ad R _ (kmF (R := R) i) ^ n) ⁅kmF (R := R) i, kmF (R := R) j⁆
  | 0 => by
    simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, zero_add, one_mul, leibniz_lie,
      lie_kmH_kmF, zsmul_lie, lie_zsmul, ← neg_zsmul, ← add_zsmul]
    congr 1; ring
  | n + 1 => by
    rw [pow_succ', mul_apply_eq_comp, ad_apply, leibniz_lie (kmH K Λ k), lie_kmH_kmF,
      lie_kmH_ad_kmF K Λ k i j n, neg_lie, zsmul_lie, lie_zsmul]
    simp only [Nat.cast_add, Nat.cast_one, ← neg_zsmul, ← add_zsmul]; congr 1; ring

private theorem kmH_mem_kmIdeal (K : Matrix B B ℤ) (Λ : B → R) (k : B)
    {z : FreeWordAlg B R} (hz : z ∈ kmIdeal (R := R) K) :
    kmH K Λ k z ∈ kmIdeal (R := R) K := by
  let P : Submodule R (FreeWordAlg B R) := (kmIdeal (R := R) K).comap (kmH K Λ k)
  change z ∈ P; refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨i, j, hij, a, b, rfl⟩
  have h1 : serreNegOp (R := R) K i j 1 ∈ kmIdeal (R := R) K :=
    Submodule.subset_span ⟨i, j, hij, 1, 1, by simp [single_one_eq]⟩
  have hH1 : ∃ c : R, kmH K Λ k (serreNegOp K i j 1) = c • serreNegOp K i j 1 := by
    have hlie := LinearMap.congr_fun (lie_kmH_ad_kmF K Λ k i j (-K i j).toNat) 1
    have hserre :
        (ad R _ (kmF (R := R) i) ^ (-K i j).toNat) ⁅kmF (R := R) i, kmF (R := R) j⁆ =
          serreNegOp (R := R) K i j := by rw [serreNegOp]
    rw [hserre] at hlie
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, LinearMap.smul_apply] at hlie
    have hone : kmH K Λ k (1 : FreeWordAlg B R) = Λ k • 1 := by
      rw [← single_one_eq, kmH_single, kmWeight, FreeMonoid.toList_one]; simp
    refine ⟨Λ k + (-((-K i j).toNat + 1 : ℤ) * K k i - K k j : ℤ), ?_⟩
    have hlie' := congrArg (· + serreNegOp (R := R) K i j (kmH K Λ k 1)) hlie
    rw [sub_add_cancel, hone, map_smul] at hlie'
    rw [hlie', ← Int.cast_smul_eq_zsmul R, ← add_smul]; congr 1; push_cast; ring
  obtain ⟨c, hc⟩ := hH1
  have hmid :
      kmH K Λ k (serreNegOp K i j 1 * MonoidAlgebra.single b 1) ∈ kmIdeal (R := R) K := by
    rw [kmH_mul, hc, smul_mul_assoc]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (mul_mem_kmIdeal_right h1 _)) (mul_mem_kmIdeal_right h1 _))
      (Submodule.smul_mem _ _ (mul_mem_kmIdeal_right h1 _))
  change kmH K Λ k (MonoidAlgebra.single a 1 * serreNegOp K i j 1 * MonoidAlgebra.single b 1) ∈
    kmIdeal (R := R) K
  rw [mul_assoc, kmH_mul, kmH_single, smul_mul_assoc, ← mul_assoc]
  exact Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (mul_mem_kmIdeal_right (single_mul_mem_kmIdeal h1 a) _))
    (mul_mem_kmIdeal_left hmid _))
    (Submodule.smul_mem _ _
      (mul_mem_kmIdeal_right (single_mul_mem_kmIdeal h1 a) (MonoidAlgebra.single b 1)))

private theorem kmE_mem_kmIdeal [DecidableEq B] {K : Matrix B B ℤ} (Λ : B → R)
    (hdiag : ∀ i, K i i = 2) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hzero : ∀ i j, K i j = 0 → K j i = 0) (k : B)
    {z : FreeWordAlg B R} (hz : z ∈ kmIdeal (R := R) K) :
    kmE K Λ k z ∈ kmIdeal (R := R) K := by
  let P : Submodule R (FreeWordAlg B R) := (kmIdeal (R := R) K).comap (kmE K Λ k)
  change z ∈ P; refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨i, j, hij, a, b, rfl⟩
  change kmE K Λ k (MonoidAlgebra.single a 1 * serreNegOp K i j 1 * MonoidAlgebra.single b 1) ∈
    kmIdeal (R := R) K
  induction a using FreeMonoid.inductionOn' with
  | one =>
    rw [single_one_eq, one_mul, ← LinearMap.mulLeft_apply R, ← (serreNegOp_eq_mulLeft K i j).1]
    have hcomm := LinearMap.congr_fun (lie_serre_op_eq_zero (R := R) hdiag hoff hzero
      (H' := fun r ↦ -kmH K Λ r) (E' := kmF (R := R)) (F' := kmE K Λ)
      (hEFs := fun r ↦ by rw [← lie_skew, lie_kmE_kmF_self])
      (hEFn := fun r s hrs ↦ by rw [← lie_skew, lie_kmE_kmF_of_ne K Λ hrs.symm, neg_zero])
      (hHE := fun r s ↦ by rw [neg_lie, lie_kmH_kmF, neg_neg]) k hij) (MonoidAlgebra.single b 1)
    have hserre :
        (ad R _ (kmF (R := R) i) ^ (-K i j).toNat) ⁅kmF (R := R) i, kmF (R := R) j⁆ =
          serreNegOp (R := R) K i j := by rw [serreNegOp]
    rw [hserre, LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, LinearMap.zero_apply, sub_eq_zero] at hcomm
    rw [hcomm]; exact serreNeg_mem_kmIdeal K hij _
  | of_mul r a' ih =>
    have hmul : MonoidAlgebra.single (FreeMonoid.of r * a') (1 : R) * serreNegOp K i j 1 *
        MonoidAlgebra.single b 1 = kmF (R := R) r (MonoidAlgebra.single a' 1 *
          serreNegOp K i j 1 * MonoidAlgebra.single b 1) := by
      simp only [kmF, LinearMap.mulLeft_apply, ← mul_assoc, MonoidAlgebra.single_mul_single,
        one_mul]
    rw [hmul, kmE_kmF_apply]
    refine Submodule.add_mem _ ?_
      (by simpa [kmF] using single_mul_mem_kmIdeal ih (FreeMonoid.of r))
    split_ifs
    · exact kmH_mem_kmIdeal K Λ k (Submodule.subset_span ⟨i, j, hij, a', b, rfl⟩)
    · exact Submodule.zero_mem _

private theorem kmIdeal_le_lenGeTwo (K : Matrix B B ℤ) :
    kmIdeal (R := R) K ≤ lenGeTwo (B := B) (R := R) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, j, _, a, b, rfl⟩
  exact single_mul_lenGeTwo (serreNegOp_eq_mulLeft K i j).2 a b

/-- For any generalized Cartan matrix `K`, the Chevalley--Serre Cartan generators
`TauCeti.serreH R K` are `R`-linearly independent in `Matrix.ToLieAlgebra R K`. -/
theorem linearIndependent_serreH_of_isGeneralizedCartan [DecidableEq B] {K : Matrix B B ℤ}
    (hdiag : ∀ i, K i i = 2) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hzero : ∀ i j, K i j = 0 → K j i = 0) : LinearIndependent R (TauCeti.serreH R K) := by
  classical
  let I := kmIdeal (B := B) (R := R) K
  let Q := FreeWordAlg B R ⧸ I
  have mkSerre : ∀ Λ : B → R, ∃ Hq Eq Fq : B → Module.End R Q,
      TauCeti.IsSerreSystem R K Hq Eq Fq ∧
        ∀ i, Hq i (I.mkQ (1 : FreeWordAlg B R)) = I.mkQ (Λ i • 1) := fun Λ ↦ by
    let Hq : B → Module.End R Q :=
      fun i ↦ I.mapQ I (kmH K Λ i) fun _ hz ↦ kmH_mem_kmIdeal K Λ i hz
    let Eq : B → Module.End R Q :=
      fun i ↦ I.mapQ I (kmE K Λ i) fun _ hz ↦ kmE_mem_kmIdeal Λ hdiag hoff hzero i hz
    let Fq : B → Module.End R Q := fun i ↦ I.mapQ I (kmF (R := R) i) fun _ hz ↦ by
      simpa [kmF] using single_mul_mem_kmIdeal hz (FreeMonoid.of i)
    have hHc : ∀ i x, I.mkQ (kmH K Λ i x) = Hq i (I.mkQ x) := fun i x ↦ (I.mapQ_apply _ _ x).symm
    have hEc : ∀ i x, I.mkQ (kmE K Λ i x) = Eq i (I.mkQ x) := fun i x ↦ (I.mapQ_apply _ _ x).symm
    have hFc : ∀ i x, I.mkQ (kmF (R := R) i x) = Fq i (I.mkQ x) :=
      fun i x ↦ (I.mapQ_apply _ _ x).symm
    have mapQ_lie :
        ∀ {A B' : Module.End R (FreeWordAlg B R)} {A' B'' : Module.End R Q},
          (∀ x, I.mkQ (A x) = A' (I.mkQ x)) → (∀ x, I.mkQ (B' x) = B'' (I.mkQ x)) →
          ∀ x, I.mkQ (⁅A, B'⁆ x) = ⁅A', B''⁆ (I.mkQ x) := fun hA hB x ↦ by
      simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, map_sub, hA, hB]
    have mapQ_ad :
        ∀ {A B' : Module.End R (FreeWordAlg B R)} {A' B'' : Module.End R Q},
          (∀ x, I.mkQ (A x) = A' (I.mkQ x)) → (∀ x, I.mkQ (B' x) = B'' (I.mkQ x)) →
          ∀ n x, I.mkQ ((ad R _ A ^ n) B' x) = (ad R _ A' ^ n) B'' (I.mkQ x) := fun hA hB n ↦ by
      induction n with
      | zero => exact hB
      | succ n ih =>
        intro x
        rw [pow_succ', mul_apply_eq_comp, ad_apply, pow_succ', mul_apply_eq_comp, ad_apply]
        exact mapQ_lie hA ih x
    refine ⟨Hq, Eq, Fq, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
    · intro i j; refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      rw [← mapQ_lie (hHc i) (hHc j), lie_kmH_kmH]; simp
    · intro i; refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      rw [← mapQ_lie (hEc i) (hFc i), lie_kmE_kmF_self, hHc i]
    · intro i j hij; refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      rw [← mapQ_lie (hEc i) (hFc j), lie_kmE_kmF_of_ne K Λ hij]; simp
    · intro i j; refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      rw [← mapQ_lie (hHc i) (hEc j), lie_kmH_kmE]
      simp only [LinearMap.smul_apply, map_zsmul, hEc j]
    · intro i j; refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      rw [← mapQ_lie (hHc i) (hFc j), lie_kmH_kmF]
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, map_neg, map_zsmul, hFc j]
    · intro i j; by_cases hij : i = j
      · subst hij; simp
      · refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
        rw [← mapQ_ad (hEc i) (mapQ_lie (hEc i) (hEc j)), serrePos_eq_zero Λ hdiag hoff hzero]
        simp
    · intro i j; by_cases hij : i = j
      · subst hij; simp
      · refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
        rw [← mapQ_ad (hFc i) (mapQ_lie (hFc i) (hFc j))]
        exact (Submodule.Quotient.mk_eq_zero I).mpr (serreNeg_mem_kmIdeal K hij x)
    · rw [← hHc, ← single_one_eq, kmH_single, kmWeight, FreeMonoid.toList_one]; simp
  rw [linearIndependent_iff']
  intro s c hc j hj
  obtain ⟨Hq, Eq, Fq, hsΛ, hHq⟩ := mkSerre (Pi.single j (1 : R))
  have hlift := congrArg (TauCeti.serreLift hsΛ) hc
  rw [map_sum, map_zero] at hlift
  have hval := LinearMap.congr_fun hlift (I.mkQ (1 : FreeWordAlg B R))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_smul,
    TauCeti.serreLift_serreH, hHq] at hval
  simp only [← map_smul, ← map_sum] at hval
  have hcoeff :
      (∑ i ∈ s, c i • ((Pi.single j (1 : R) : B → R) i • (1 : FreeWordAlg B R))) = c j • 1 := by
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1; simp [Pi.single_apply, hj]
  rw [hcoeff] at hval
  have hmem : c j • (1 : FreeWordAlg B R) ∈ lenGeTwo (B := B) (R := R) :=
    kmIdeal_le_lenGeTwo K ((Submodule.Quotient.mk_eq_zero I).mp hval)
  have hc0 := coeff_one_eq_zero_of_mem_lenGeTwo hmem
  simpa [← single_one_eq, smul_eq_mul, MonoidAlgebra.coeff_single] using hc0

end SerreCartanIndependence

end LieAlgebra

namespace Matrix

section ConcreteWitnesses

/-- The 3×3 hyperbolic generalized Cartan matrix `HA₁⁽¹⁾` obtained by extending `A₁⁽¹⁾` by one
hyperbolic node. -/
def lorentzianHyperbolicA1 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => -2 | 0, 2 => 0
    | 1, 0 => -2 | 1, 1 => 2 | 1, 2 => -1
    | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 2

theorem lorentzianHyperbolicA1_def :
    lorentzianHyperbolicA1 = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => -2 | 0, 2 => 0
      | 1, 0 => -2 | 1, 1 => 2 | 1, 2 => -1
      | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 2 := by
  rw [lorentzianHyperbolicA1]; rfl

@[simp] theorem lorentzianHyperbolicA1_apply (i j : Fin 3) :
    lorentzianHyperbolicA1 i j = match i, j with
      | 0, 0 => 2 | 0, 1 => -2 | 0, 2 => 0
      | 1, 0 => -2 | 1, 1 => 2 | 1, 2 => -1
      | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 2 := by
  rw [lorentzianHyperbolicA1]; rfl

/-- The explicit negative `D`-vector `(-9/2, -5, -2)` satisfies `D ᵥ* HA₁⁽¹⁾ = 1`. -/
theorem lorentzianHyperbolicA1_vecMul :
    ![(-9 : ℝ) / 2, -5, -2] ᵥ* (lorentzianHyperbolicA1.map (Int.cast : ℤ → ℝ)) = 1 := by
  ext j; fin_cases j <;>
    simp [vecMul_apply_eq_sum, Fin.sum_univ_three] <;> norm_num

/-- `HA₁⁽¹⁾` is not positive semidefinite over `ℝ`. -/
theorem not_posSemidef_lorentzianHyperbolicA1 :
    ¬ (lorentzianHyperbolicA1.map (Int.cast : ℤ → ℝ)).PosSemidef :=
  not_posSemidef_of_vecMul_eq_one_of_neg lorentzianHyperbolicA1_vecMul fun i ↦ by
    fin_cases i <;> norm_num

end ConcreteWitnesses

end Matrix

namespace LieAlgebra

section ConcreteWitnesses

/-- Concrete compact witness: the `A₂` Cartan matrix in `Matrix.ToLieAlgebra ℝ (CartanMatrix.A 2)`
with `D = (1, 1) > 0` yields a principal `IsSl2Triple`. -/
theorem isSl2Triple_principal_aTwo :
    IsSl2Triple
      ((2 : ℝ) • principalH (1 : Fin 2 → ℝ) (TauCeti.serreH ℝ (CartanMatrix.A 2)))
      (√2 • principalPos (1 : Fin 2 → ℝ) (TauCeti.serreE ℝ (CartanMatrix.A 2)))
      (√2 • principalNeg (1 : Fin 2 → ℝ) (TauCeti.serreF ℝ (CartanMatrix.A 2))) := by
  have hLi : LinearIndependent ℝ (TauCeti.serreH ℝ (CartanMatrix.A 2)) :=
    linearIndependent_serreH_of_isGeneralizedCartan (fun i ↦ congr_fun (CartanMatrix.A_diag 2) i)
      (CartanMatrix.A_apply_le_zero_of_ne 2) fun i j h ↦ by
        rw [(CartanMatrix.A_isSymm 2).apply]; exact h
  have hD : Matrix.vecMul (1 : Fin 2 → ℝ) ((CartanMatrix.A 2).map (Int.cast : ℤ → ℝ)) = 1 := by
    ext j; fin_cases j <;>
      simp [Matrix.vecMul_apply_eq_sum, CartanMatrix.A_two, Fin.sum_univ_two] <;> norm_num
  have h := isSl2Triple_principal_of_linearIndependent
    (TauCeti.isSerreSystem_serre ℝ (CartanMatrix.A 2)) hLi hD (fun _ ↦ zero_lt_one)
  rwa [show (fun i : Fin 2 ↦ √((1 : Fin 2 → ℝ) i)) = 1 from funext fun _ ↦ by simp] at h

private theorem linearIndependent_serreH_lorentzianHyperbolicA1 :
    LinearIndependent ℝ (TauCeti.serreH ℝ Matrix.lorentzianHyperbolicA1) :=
  linearIndependent_serreH_of_isGeneralizedCartan
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

/-- Concrete Lorentzian brackets for `Matrix.lorentzianHyperbolicA1` in `Matrix.ToLieAlgebra ℝ`. -/
theorem lorentzianPrincipal_brackets_hyperbolicA1 :
    let D : Fin 3 → ℝ := ![(-9 : ℝ) / 2, -5, -2]
    let p : Fin 3 → ℝ := fun i ↦ √(-D i)
    let J3 := principalH D (TauCeti.serreH ℝ Matrix.lorentzianHyperbolicA1)
    let Jp := principalPos p (TauCeti.serreE ℝ Matrix.lorentzianHyperbolicA1)
    let Jm := principalNeg p (TauCeti.serreF ℝ Matrix.lorentzianHyperbolicA1)
    ⁅Jp, Jm⁆ = -J3 ∧ ⁅J3, Jp⁆ = Jp ∧ ⁅J3, Jm⁆ = -Jm :=
  lorentzianPrincipal_brackets (TauCeti.isSerreSystem_serre ℝ Matrix.lorentzianHyperbolicA1)
    Matrix.lorentzianHyperbolicA1_vecMul fun i ↦ Real.mul_self_sqrt <| by
      fin_cases i <;> norm_num

/-- Concrete Lorentzian `IsSl2Triple` witness for `Matrix.lorentzianHyperbolicA1` in
`Matrix.ToLieAlgebra ℝ`. -/
theorem isSl2Triple_lorentzianHyperbolicA1 :
    let D : Fin 3 → ℝ := ![(-9 : ℝ) / 2, -5, -2]
    IsSl2Triple ((2 : ℝ) • principalH D (TauCeti.serreH ℝ Matrix.lorentzianHyperbolicA1))
      (√2 • principalPos (fun i ↦ √(-D i)) (TauCeti.serreE ℝ Matrix.lorentzianHyperbolicA1))
      (-(√2) • principalNeg (fun i ↦ √(-D i)) (TauCeti.serreF ℝ Matrix.lorentzianHyperbolicA1)) :=
  isSl2Triple_of_lorentzianPrincipal_of_linearIndependent
    (TauCeti.isSerreSystem_serre ℝ Matrix.lorentzianHyperbolicA1)
    linearIndependent_serreH_lorentzianHyperbolicA1 Matrix.lorentzianHyperbolicA1_vecMul
    fun i ↦ by fin_cases i <;> norm_num

end ConcreteWitnesses

end LieAlgebra
