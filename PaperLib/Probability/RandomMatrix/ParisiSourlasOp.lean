/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ParisiSourlasGaussian

/-!
# Parisi--Sourlas Odd Localization Operator `D_β` and Potential `Ψ_β`

Explicit square-root-free construction of the odd differential-contraction localization operator
`D_β` and odd localization potential `Ψ_β` on `DysonStepBosonCoord β c d × Λ_{2(K₀ + K₁)}` for
all three Dyson symmetry classes `β ∈ {1, 2, 4}`, together with left-block annihilation
(`parisiSourlasOp_apply_embedLeft`) and explicit coordinate action formulas.

## References

* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* F. Constantinescu, *The supersymmetric transfer matrix for linear chains with nondiagonal
  disorder*, J. Stat. Phys. **50** (1988), 1167--1177, doi:10.1007/bf01019159.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open ProbabilityTheory Superalgebra PaperLib.Superalgebra
open scoped BigOperators ExteriorAlgebra

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Explicit Operator `parisiSourlasOp` and Potential `parisiSourlasPsi` -/

private def basisX (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c) (l : Fin β) :
    DysonStepBosonCoord β c d :=
  (Pi.single m (Pi.single n (Pi.single l (1 : ℝ))), 0)

private def basisY (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma2) (n : Fin d) (l : Fin β.dual) :
    DysonStepBosonCoord β c d :=
  (0, Pi.single m (Pi.single n (Pi.single l (1 : ℝ))))

private def dualGen (K : ℕ) (p : Fin K) : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ) :=
  LinearMap.proj (Sum.inl p)

private def dualConjGen (K : ℕ) (p : Fin K) : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ) :=
  LinearMap.proj (Sum.inr p)

private def deg1 (K : ℕ) (v : Fin K ⊕ Fin K → ℂ) : ↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) :=
  ⟨ExteriorAlgebra.ι ℂ v, by
    change ExteriorAlgebra.ι ℂ v ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 1
    rw [pow_one]; exact LinearMap.mem_range_self _ v⟩

private def deg1Gen (K : ℕ) (p : Fin K) : ↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) :=
  deg1 K (Pi.single (Sum.inl p) 1)

private def deg1ConjGen (K : ℕ) (p : Fin K) : ↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) :=
  deg1 K (Pi.single (Sum.inr p) 1)

private lemma coe_deg1Gen (K : ℕ) (p : Fin K) :
    (deg1Gen K p : ComplexGrassmannAlgebra K) = grassmannGen K p := rfl

private lemma coe_deg1ConjGen (K : ℕ) (p : Fin K) :
    (deg1ConjGen K p : ComplexGrassmannAlgebra K) = grassmannConjGen K p := rfl

private lemma rightZetaIdx_inj (β : DysonIndex) (K₀ c d : ℕ)
    {m₁ m₂ : Fin β.gamma2} {n₁ n₂ : Fin c}
    (h : rightZetaIdx β K₀ c d m₁ n₁ = rightZetaIdx β K₀ c d m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hp := @rightZetaIdx_injective β K₀ c d (m₁, n₁) (m₂, n₂) h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma rightChiIdx_inj (β : DysonIndex) (K₀ c d : ℕ)
    {m₁ m₂ : Fin β.gamma1} {n₁ n₂ : Fin d}
    (h : rightChiIdx β K₀ c d m₁ n₁ = rightChiIdx β K₀ c d m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hp := @rightChiIdx_injective β K₀ c d (m₁, n₁) (m₂, n₂) h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma rightZetaIdx_ne_rightChiIdx (β : DysonIndex) (K₀ c d : ℕ)
    (m : Fin β.gamma2) (n : Fin c) (m' : Fin β.gamma1) (n' : Fin d) :
    rightZetaIdx β K₀ c d m n ≠ rightChiIdx β K₀ c d m' n' :=
  (rightChiIdx_ne_rightZetaIdx β K₀ c d m' n' m n).symm

private lemma stepCoordX_basisX (β : DysonIndex) (c d : ℕ)
    (m m' : Fin β.gamma1) (n n' : Fin c) (l l' : Fin β) :
    stepCoordX β c d m n l (basisX β c d m' n' l') =
      if m = m' ∧ n = n' ∧ l = l' then 1 else 0 := by
  rw [stepCoordX_apply]
  dsimp only [basisX]
  by_cases hm : m = m'
  · subst hm
    by_cases hn : n = n'
    · subst hn
      by_cases hl : l = l'
      · subst hl; simp
      · simp [hl]
    · simp [hn]
  · simp [hm]

private lemma stepCoordX_basisY (β : DysonIndex) (c d : ℕ)
    (m : Fin β.gamma1) (n : Fin c) (l : Fin β)
    (m' : Fin β.gamma2) (n' : Fin d) (l' : Fin β.dual) :
    stepCoordX β c d m n l (basisY β c d m' n' l') = 0 := by
  simp [stepCoordX_apply, basisY]

private lemma stepCoordY_basisX (β : DysonIndex) (c d : ℕ)
    (m : Fin β.gamma2) (n : Fin d) (l : Fin β.dual)
    (m' : Fin β.gamma1) (n' : Fin c) (l' : Fin β) :
    stepCoordY β c d m n l (basisX β c d m' n' l') = 0 := by
  simp [stepCoordY_apply, basisX]

private lemma stepCoordY_basisY (β : DysonIndex) (c d : ℕ)
    (m m' : Fin β.gamma2) (n n' : Fin d) (l l' : Fin β.dual) :
    stepCoordY β c d m n l (basisY β c d m' n' l') =
      if m = m' ∧ n = n' ∧ l = l' then 1 else 0 := by
  rw [stepCoordY_apply]
  dsimp only [basisY]
  by_cases hm : m = m'
  · subst hm
    by_cases hn : n = n'
    · subst hn
      by_cases hl : l = l'
      · subst hl; simp
      · simp [hl]
    · simp [hn]
  · simp [hm]

private lemma list_map_finRange_single {M : Type*} [AddCommMonoid M] {n : ℕ}
    (i : Fin n) (f : Fin n → M) (h0 : ∀ j : Fin n, j ≠ i → f j = 0) :
    ((List.finRange n).map f).sum = f i := by
  rw [← Fin.sum_univ_def, Finset.sum_eq_single i]
  · intro j _ hj; exact h0 j hj
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma list_map_finRange_zero {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → M) (h0 : ∀ j : Fin n, f j = 0) :
    ((List.finRange n).map f).sum = 0 := by
  rw [← Fin.sum_univ_def]
  exact Finset.sum_eq_zero fun j _ ↦ h0 j

private lemma dualGen_apply_gen (K : ℕ) (p q : Fin K) :
    dualGen K p (Pi.single (Sum.inl q) (1 : ℂ)) = if p = q then 1 else 0 := by
  simp only [dualGen, LinearMap.proj_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne]

private lemma dualGen_apply_conjGen (K : ℕ) (p q : Fin K) :
    dualGen K p (Pi.single (Sum.inr q) (1 : ℂ)) = 0 := by
  simp [dualGen, Pi.single_eq_of_ne]

private lemma dualConjGen_apply_gen (K : ℕ) (p q : Fin K) :
    dualConjGen K p (Pi.single (Sum.inl q) (1 : ℂ)) = 0 := by
  simp [dualConjGen, Pi.single_eq_of_ne]

private lemma dualConjGen_apply_conjGen (K : ℕ) (p q : Fin K) :
    dualConjGen K p (Pi.single (Sum.inr q) (1 : ℂ)) = if p = q then 1 else 0 := by
  simp only [dualConjGen, LinearMap.proj_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne]

/-- Explicit Parisi--Sourlas odd differential-contraction localization operator `D_β` on
`DysonStepBosonCoord β c d × Λ_{2(K₀ + K₁)}` for all three Dyson classes `β ∈ {1, 2, 4}`. -/
def parisiSourlasOp (β : DysonIndex) (K₀ c d : ℕ) :
    OddLocalizationOp (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d) :=
  let K := K₀ + dysonStepGrassmannRank β c d
  if h1 : (β : ℕ) = 1 then
    have hg1 : β.gamma1 = 2 := by simp [DysonIndex.gamma1_def, h1]
    have hg2 : β.gamma2 = 1 := by simp [DysonIndex.gamma2_def, h1]
    have hbd : (β.dual : ℕ) = 4 := by rw [DysonIndex.dual_def, h1]
    let m0 : Fin β.gamma1 := ⟨0, by omega⟩
    let m1 : Fin β.gamma1 := ⟨1, by omega⟩
    let b0 : Fin β.gamma2 := ⟨0, by omega⟩
    let lx0 : Fin β := ⟨0, by omega⟩
    let ly0 : Fin β.dual := ⟨0, by omega⟩
    let ly1 : Fin β.dual := ⟨1, by omega⟩
    let ly2 : Fin β.dual := ⟨2, by omega⟩
    let ly3 : Fin β.dual := ⟨3, by omega⟩
    let bX0 := (List.finRange c).map fun n ↦
      (deg1Gen K (rightZetaIdx β K₀ c d b0 n), basisX β c d m0 n lx0)
    let bX1 := (List.finRange c).map fun n ↦
      (Complex.I • deg1Gen K (rightZetaIdx β K₀ c d b0 n), basisX β c d m1 n lx0)
    let bY0 := (List.finRange d).map fun n ↦
      ((-(1 / 2 : ℂ)) • (deg1ConjGen K (rightChiIdx β K₀ c d m0 n) +
        Complex.I • deg1ConjGen K (rightChiIdx β K₀ c d m1 n)), basisY β c d b0 n ly0)
    let bY1 := (List.finRange d).map fun n ↦
      ((-(Complex.I / 2)) • (deg1ConjGen K (rightChiIdx β K₀ c d m0 n) +
        Complex.I • deg1ConjGen K (rightChiIdx β K₀ c d m1 n)), basisY β c d b0 n ly1)
    let bY2 := (List.finRange d).map fun n ↦
      ((-(1 / 2 : ℂ)) • (deg1Gen K (rightChiIdx β K₀ c d m0 n) +
        Complex.I • deg1Gen K (rightChiIdx β K₀ c d m1 n)), basisY β c d b0 n ly2)
    let bY3 := (List.finRange d).map fun n ↦
      ((Complex.I / 2) • (deg1Gen K (rightChiIdx β K₀ c d m0 n) +
        Complex.I • deg1Gen K (rightChiIdx β K₀ c d m1 n)), basisY β c d b0 n ly3)
    let fZ := (List.finRange c).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          -((u.1 m0 n lx0 : ℂ) + Complex.I * (u.1 m1 n lx0 : ℂ))),
        dualConjGen K (rightZetaIdx β K₀ c d b0 n))
    let fC0 := (List.finRange d).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          (u.2 b0 n ly0 : ℂ) + Complex.I * (u.2 b0 n ly1 : ℂ)),
        dualGen K (rightChiIdx β K₀ c d m0 n))
    let fC1 := (List.finRange d).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          Complex.I * ((u.2 b0 n ly0 : ℂ) + Complex.I * (u.2 b0 n ly1 : ℂ))),
        dualGen K (rightChiIdx β K₀ c d m1 n))
    let fCs0 := (List.finRange d).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          -((u.2 b0 n ly2 : ℂ) - Complex.I * (u.2 b0 n ly3 : ℂ))),
        dualConjGen K (rightChiIdx β K₀ c d m0 n))
    let fCs1 := (List.finRange d).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          -Complex.I * ((u.2 b0 n ly2 : ℂ) - Complex.I * (u.2 b0 n ly3 : ℂ))),
        dualConjGen K (rightChiIdx β K₀ c d m1 n))
    ⟨bX0 ++ bX1 ++ bY0 ++ bY1 ++ bY2 ++ bY3, fZ ++ fC0 ++ fC1 ++ fCs0 ++ fCs1⟩
  else if h2 : (β : ℕ) = 2 then
    have hg1 : β.gamma1 = 1 := by simp [DysonIndex.gamma1_def, h1]
    have hg2 : β.gamma2 = 1 := by simp [DysonIndex.gamma2_def, h2]
    have hbd : (β.dual : ℕ) = 2 := by rw [DysonIndex.dual_def, h2]
    let m0 : Fin β.gamma1 := ⟨0, by omega⟩
    let b0 : Fin β.gamma2 := ⟨0, by omega⟩
    let lx0 : Fin β := ⟨0, by omega⟩
    let lx1 : Fin β := ⟨1, by omega⟩
    let ly0 : Fin β.dual := ⟨0, by omega⟩
    let ly1 : Fin β.dual := ⟨1, by omega⟩
    let bX0 := (List.finRange c).map fun n ↦
      (((1 / 2 : ℂ)) • deg1Gen K (rightZetaIdx β K₀ c d b0 n), basisX β c d m0 n lx0)
    let bX1 := (List.finRange c).map fun n ↦
      ((-(Complex.I / 2)) • deg1Gen K (rightZetaIdx β K₀ c d b0 n), basisX β c d m0 n lx1)
    let bY0 := (List.finRange d).map fun n ↦
      ((-(1 / 2 : ℂ)) • deg1ConjGen K (rightChiIdx β K₀ c d m0 n), basisY β c d b0 n ly0)
    let bY1 := (List.finRange d).map fun n ↦
      ((-(Complex.I / 2)) • deg1ConjGen K (rightChiIdx β K₀ c d m0 n), basisY β c d b0 n ly1)
    let fZ := (List.finRange c).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          -((u.1 m0 n lx0 : ℂ) - Complex.I * (u.1 m0 n lx1 : ℂ))),
        dualConjGen K (rightZetaIdx β K₀ c d b0 n))
    let fC := (List.finRange d).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          (u.2 b0 n ly0 : ℂ) + Complex.I * (u.2 b0 n ly1 : ℂ)),
        dualGen K (rightChiIdx β K₀ c d m0 n))
    ⟨bX0 ++ bX1 ++ bY0 ++ bY1, fZ ++ fC⟩
  else
    have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
    have hg1 : β.gamma1 = 1 := by simp [DysonIndex.gamma1_def, h1]
    have hg2 : β.gamma2 = 2 := by simp [DysonIndex.gamma2_def, h4]
    have hbd : (β.dual : ℕ) = 1 := by rw [DysonIndex.dual_def, h4]
    let m0 : Fin β.gamma1 := ⟨0, by omega⟩
    let b0 : Fin β.gamma2 := ⟨0, by omega⟩
    let b1 : Fin β.gamma2 := ⟨1, by omega⟩
    let lx0 : Fin β := ⟨0, by omega⟩
    let lx1 : Fin β := ⟨1, by omega⟩
    let lx2 : Fin β := ⟨2, by omega⟩
    let lx3 : Fin β := ⟨3, by omega⟩
    let ly0 : Fin β.dual := ⟨0, by omega⟩
    let bX0 := (List.finRange c).map fun n ↦
      (((1 / 2 : ℂ)) • (-deg1Gen K (rightZetaIdx β K₀ c d b0 n) +
        Complex.I • deg1Gen K (rightZetaIdx β K₀ c d b1 n)), basisX β c d m0 n lx0)
    let bX1 := (List.finRange c).map fun n ↦
      ((-(Complex.I / 2)) • (-deg1Gen K (rightZetaIdx β K₀ c d b0 n) +
        Complex.I • deg1Gen K (rightZetaIdx β K₀ c d b1 n)), basisX β c d m0 n lx1)
    let bX2 := (List.finRange c).map fun n ↦
      (((1 / 2 : ℂ)) • (deg1ConjGen K (rightZetaIdx β K₀ c d b0 n) -
        Complex.I • deg1ConjGen K (rightZetaIdx β K₀ c d b1 n)), basisX β c d m0 n lx2)
    let bX3 := (List.finRange c).map fun n ↦
      (((Complex.I / 2)) • (deg1ConjGen K (rightZetaIdx β K₀ c d b0 n) -
        Complex.I • deg1ConjGen K (rightZetaIdx β K₀ c d b1 n)), basisX β c d m0 n lx3)
    let bY0 := (List.finRange d).map fun n ↦
      (deg1ConjGen K (rightChiIdx β K₀ c d m0 n), basisY β c d b0 n ly0)
    let bY1 := (List.finRange d).map fun n ↦
      ((-Complex.I) • deg1ConjGen K (rightChiIdx β K₀ c d m0 n), basisY β c d b1 n ly0)
    let fZ0 := (List.finRange c).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          (u.1 m0 n lx2 : ℂ) + Complex.I * (u.1 m0 n lx3 : ℂ)),
        dualGen K (rightZetaIdx β K₀ c d b0 n))
    let fZ1 := (List.finRange c).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          -Complex.I * ((u.1 m0 n lx2 : ℂ) + Complex.I * (u.1 m0 n lx3 : ℂ))),
        dualGen K (rightZetaIdx β K₀ c d b1 n))
    let fZs0 := (List.finRange c).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          (u.1 m0 n lx0 : ℂ) - Complex.I * (u.1 m0 n lx1 : ℂ)),
        dualConjGen K (rightZetaIdx β K₀ c d b0 n))
    let fZs1 := (List.finRange c).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          -Complex.I * ((u.1 m0 n lx0 : ℂ) - Complex.I * (u.1 m0 n lx1 : ℂ))),
        dualConjGen K (rightZetaIdx β K₀ c d b1 n))
    let fC := (List.finRange d).map fun n ↦
      ((fun u : DysonStepBosonCoord β c d ↦
          -((u.2 b0 n ly0 : ℂ) - Complex.I * (u.2 b1 n ly0 : ℂ))),
        dualGen K (rightChiIdx β K₀ c d m0 n))
    ⟨bX0 ++ bX1 ++ bX2 ++ bX3 ++ bY0 ++ bY1, fZ0 ++ fZ1 ++ fZs0 ++ fZs1 ++ fC⟩

/-- Explicit odd localization potential `Ψ_β` represented as a finite list of pairs
`(linear scalar functional, constant Grassmann element)` so that multiplication by `Ψ_β`
manifestly preserves `SchwartzSuperfunction`. -/
@[expose] def parisiSourlasPsiTerms (β : DysonIndex) (K₀ c d : ℕ) :
    List ((DysonStepBosonCoord β c d →L[ℝ] ℂ) ×
      ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d)) :=
  let K := K₀ + dysonStepGrassmannRank β c d
  if h1 : (β : ℕ) = 1 then
    have hg1 : β.gamma1 = 2 := by simp [DysonIndex.gamma1_def, h1]
    have hg2 : β.gamma2 = 1 := by simp [DysonIndex.gamma2_def, h1]
    have hbd : (β.dual : ℕ) = 4 := by rw [DysonIndex.dual_def, h1]
    let m0 : Fin β.gamma1 := ⟨0, by omega⟩
    let m1 : Fin β.gamma1 := ⟨1, by omega⟩
    let b0 : Fin β.gamma2 := ⟨0, by omega⟩
    let lx0 : Fin β := ⟨0, by omega⟩
    let ly0 : Fin β.dual := ⟨0, by omega⟩
    let ly1 : Fin β.dual := ⟨1, by omega⟩
    let ly2 : Fin β.dual := ⟨2, by omega⟩
    let ly3 : Fin β.dual := ⟨3, by omega⟩
    let tZ := (List.finRange c).map fun n ↦
      ((1 / 2 : ℂ) • (stepCoordX β c d m0 n lx0 - Complex.I • stepCoordX β c d m1 n lx0),
        grassmannConjGen K (rightZetaIdx β K₀ c d b0 n))
    let tU := (List.finRange d).map fun n ↦
      ((-(1 / 2 : ℂ)) • (stepCoordY β c d b0 n ly0 - Complex.I • stepCoordY β c d b0 n ly1),
        grassmannGen K (rightChiIdx β K₀ c d m0 n) -
          Complex.I • grassmannGen K (rightChiIdx β K₀ c d m1 n))
    let tV := (List.finRange d).map fun n ↦
      ((-(1 / 2 : ℂ)) • (stepCoordY β c d b0 n ly2 + Complex.I • stepCoordY β c d b0 n ly3),
        -grassmannConjGen K (rightChiIdx β K₀ c d m0 n) +
          Complex.I • grassmannConjGen K (rightChiIdx β K₀ c d m1 n))
    tZ ++ tU ++ tV
  else if h2 : (β : ℕ) = 2 then
    have hg1 : β.gamma1 = 1 := by simp [DysonIndex.gamma1_def, h1]
    have hg2 : β.gamma2 = 1 := by simp [DysonIndex.gamma2_def, h2]
    have hbd : (β.dual : ℕ) = 2 := by rw [DysonIndex.dual_def, h2]
    let m0 : Fin β.gamma1 := ⟨0, by omega⟩
    let b0 : Fin β.gamma2 := ⟨0, by omega⟩
    let lx0 : Fin β := ⟨0, by omega⟩
    let lx1 : Fin β := ⟨1, by omega⟩
    let ly0 : Fin β.dual := ⟨0, by omega⟩
    let ly1 : Fin β.dual := ⟨1, by omega⟩
    let tZ := (List.finRange c).map fun n ↦
      (stepCoordX β c d m0 n lx0 + Complex.I • stepCoordX β c d m0 n lx1,
        grassmannConjGen K (rightZetaIdx β K₀ c d b0 n))
    let tW := (List.finRange d).map fun n ↦
      (-(stepCoordY β c d b0 n ly0 - Complex.I • stepCoordY β c d b0 n ly1),
        grassmannGen K (rightChiIdx β K₀ c d m0 n))
    tZ ++ tW
  else
    have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
    have hg1 : β.gamma1 = 1 := by simp [DysonIndex.gamma1_def, h1]
    have hg2 : β.gamma2 = 2 := by simp [DysonIndex.gamma2_def, h4]
    have hbd : (β.dual : ℕ) = 1 := by rw [DysonIndex.dual_def, h4]
    let m0 : Fin β.gamma1 := ⟨0, by omega⟩
    let b0 : Fin β.gamma2 := ⟨0, by omega⟩
    let b1 : Fin β.gamma2 := ⟨1, by omega⟩
    let lx0 : Fin β := ⟨0, by omega⟩
    let lx1 : Fin β := ⟨1, by omega⟩
    let lx2 : Fin β := ⟨2, by omega⟩
    let lx3 : Fin β := ⟨3, by omega⟩
    let ly0 : Fin β.dual := ⟨0, by omega⟩
    let tU := (List.finRange c).map fun n ↦
      ((-(1 / 2 : ℂ)) • (stepCoordX β c d m0 n lx0 + Complex.I • stepCoordX β c d m0 n lx1),
        grassmannConjGen K (rightZetaIdx β K₀ c d b0 n) +
          Complex.I • grassmannConjGen K (rightZetaIdx β K₀ c d b1 n))
    let tV := (List.finRange c).map fun n ↦
      ((-(1 / 2 : ℂ)) • (stepCoordX β c d m0 n lx2 - Complex.I • stepCoordX β c d m0 n lx3),
        grassmannGen K (rightZetaIdx β K₀ c d b0 n) +
          Complex.I • grassmannGen K (rightZetaIdx β K₀ c d b1 n))
    let tW := (List.finRange d).map fun n ↦
      (((1 / 2 : ℂ)) • (stepCoordY β c d b0 n ly0 + Complex.I • stepCoordY β c d b1 n ly0),
        grassmannGen K (rightChiIdx β K₀ c d m0 n))
    tU ++ tV ++ tW

theorem parisiSourlasPsiTerms_orthogonal (K₀ c d : ℕ) :
    parisiSourlasPsiTerms .orthogonal K₀ c d =
      let K := K₀ + dysonStepGrassmannRank .orthogonal c d
      ((List.finRange c).map fun n ↦
        ((1 / 2 : ℂ) •
          (stepCoordX .orthogonal c d ⟨0, by decide⟩ n ⟨0, by decide⟩ -
            Complex.I • stepCoordX .orthogonal c d ⟨1, by decide⟩ n ⟨0, by decide⟩),
          grassmannConjGen K (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n))) ++
      ((List.finRange d).map fun n ↦
        ((-(1 / 2 : ℂ)) •
          (stepCoordY .orthogonal c d ⟨0, by decide⟩ n ⟨0, by simp⟩ -
            Complex.I • stepCoordY .orthogonal c d ⟨0, by decide⟩ n ⟨1, by simp⟩),
          grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) -
            Complex.I • grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n))) ++
      ((List.finRange d).map fun n ↦
        ((-(1 / 2 : ℂ)) •
          (stepCoordY .orthogonal c d ⟨0, by decide⟩ n ⟨2, by simp⟩ +
            Complex.I • stepCoordY .orthogonal c d ⟨0, by decide⟩ n ⟨3, by simp⟩),
          -grassmannConjGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) +
            Complex.I •
              grassmannConjGen K (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n))) := by
  simp only [parisiSourlasPsiTerms, DysonIndex.orthogonal_val, ↓reduceDIte]

theorem parisiSourlasPsiTerms_unitary (K₀ c d : ℕ) :
    parisiSourlasPsiTerms .unitary K₀ c d =
      let K := K₀ + dysonStepGrassmannRank .unitary c d
      ((List.finRange c).map fun n ↦
        (stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
          Complex.I • stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨1, by decide⟩,
          grassmannConjGen K (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n))) ++
      ((List.finRange d).map fun n ↦
        (-(stepCoordY .unitary c d ⟨0, by decide⟩ n ⟨0, by simp⟩ -
          Complex.I • stepCoordY .unitary c d ⟨0, by decide⟩ n ⟨1, by simp⟩),
          grassmannGen K (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ n))) := by
  simp only [parisiSourlasPsiTerms, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte]

theorem parisiSourlasPsiTerms_symplectic (K₀ c d : ℕ) :
    parisiSourlasPsiTerms .symplectic K₀ c d =
      let K := K₀ + dysonStepGrassmannRank .symplectic c d
      ((List.finRange c).map fun n ↦
        ((-(1 / 2 : ℂ)) •
          (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
            Complex.I • stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨1, by decide⟩),
          grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) +
            Complex.I •
              grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n))) ++
      ((List.finRange c).map fun n ↦
        ((-(1 / 2 : ℂ)) •
          (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨2, by decide⟩ -
            Complex.I • stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨3, by decide⟩),
          grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) +
            Complex.I •
              grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n))) ++
      ((List.finRange d).map fun n ↦
        (((1 / 2 : ℂ)) •
          (stepCoordY .symplectic c d ⟨0, by decide⟩ n ⟨0, by simp⟩ +
            Complex.I • stepCoordY .symplectic c d ⟨1, by decide⟩ n ⟨0, by simp⟩),
          grassmannGen K (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ n))) := by
  simp only [parisiSourlasPsiTerms, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte]

/-- Odd localization potential `Ψ_β(u)` evaluated from `parisiSourlasPsiTerms`. -/
@[expose] def parisiSourlasPsi (β : DysonIndex) (K₀ c d : ℕ) (u : DysonStepBosonCoord β c d) :
    ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d) :=
  ((parisiSourlasPsiTerms β K₀ c d).map fun p ↦ (p.1 u) • p.2).sum

theorem grassmannDiffAt_parisiSourlasPsi (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (parisiSourlasPsi β K₀ c d) u := by
  have hlist : ∀ L : List ((DysonStepBosonCoord β c d →L[ℝ] ℂ) ×
      ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d)),
      GrassmannDiffAt (fun y ↦ (L.map fun p ↦ (p.1 y) • p.2).sum) u := by
    intro L; induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact grassmannDiffAt_add
        (grassmannDiffAt_smul p.1.differentiableAt (grassmannDiffAt_const _ u)) ih
  exact hlist _

/-- Multiply a Schwartz superfunction on the right by `Ψ_β(u)`, producing a Schwartz
superfunction. -/
def schwartzSuperMulPsi (β : DysonIndex) (K₀ c d : ℕ)
    (G : SchwartzSuperfunction (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d)) :
    SchwartzSuperfunction (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d) :=
  ((parisiSourlasPsiTerms β K₀ c d).map fun p ↦
    (G.smulTemperate (fun u ↦ p.1 u)).mulGrassmannRight p.2).sum

@[simp]
theorem schwartzSuperMulPsi_eval (β : DysonIndex) (K₀ c d : ℕ)
    (G : SchwartzSuperfunction (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d))
    (u : DysonStepBosonCoord β c d) :
    (schwartzSuperMulPsi β K₀ c d G).eval u =
      G.eval u * parisiSourlasPsi β K₀ c d u := by
  have hlist : ∀ L : List ((DysonStepBosonCoord β c d →L[ℝ] ℂ) ×
      ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d)),
      ((L.map fun p ↦ (G.smulTemperate (fun y ↦ p.1 y)).mulGrassmannRight p.2).sum).eval u =
        G.eval u * (L.map fun p ↦ (p.1 u) • p.2).sum := by
    intro L; induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons, SchwartzSuperfunction.eval_add, ih,
        SchwartzSuperfunction.eval_mulGrassmannRight,
        SchwartzSuperfunction.eval_smulTemperate _ p.1.hasTemperateGrowth,
        smul_mul_assoc, mul_smul_comm, mul_add]
  exact hlist _

private lemma apply_coordX_sum_list {β : DysonIndex} {K₀ c d : ℕ}
    (D : OddLocalizationOp (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d))
    (m : Fin β.gamma1) (n : Fin c) (l : Fin β) (u : DysonStepBosonCoord β c d) :
    D.apply (fun y ↦ algebraMap ℂ _ (y.1 m n l : ℂ)) u =
      (D.bTerm.map fun p ↦ (stepCoordX β c d m n l p.2) •
        (p.1 : ComplexGrassmannAlgebra _)).sum := by
  have hfn : (fun y : DysonStepBosonCoord β c d ↦
      algebraMap ℂ (ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d)) (y.1 m n l : ℂ)) =
      fun y ↦ algebraMap ℂ _ (stepCoordX β c d m n l y) :=
    funext fun y ↦ by rw [stepCoordX_apply]
  rw [hfn, D.apply_algebraMap (stepCoordX β c d m n l).differentiableAt]
  congr 1; refine List.map_congr_left fun p _ ↦ ?_
  rw [ContinuousLinearMap.fderiv]

private lemma apply_coordY_sum_list {β : DysonIndex} {K₀ c d : ℕ}
    (D : OddLocalizationOp (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d))
    (m : Fin β.gamma2) (n : Fin d) (l : Fin β.dual) (u : DysonStepBosonCoord β c d) :
    D.apply (fun y ↦ algebraMap ℂ _ (y.2 m n l : ℂ)) u =
      (D.bTerm.map fun p ↦ (stepCoordY β c d m n l p.2) •
        (p.1 : ComplexGrassmannAlgebra _)).sum := by
  have hfn : (fun y : DysonStepBosonCoord β c d ↦
      algebraMap ℂ (ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d)) (y.2 m n l : ℂ)) =
      fun y ↦ algebraMap ℂ _ (stepCoordY β c d m n l y) :=
    funext fun y ↦ by rw [stepCoordY_apply]
  rw [hfn, D.apply_algebraMap (stepCoordY β c d m n l).differentiableAt]
  congr 1; refine List.map_congr_left fun p _ ↦ ?_
  rw [ContinuousLinearMap.fderiv]

private lemma apply_grassmannGen_eq {β : DysonIndex} {K₀ c d : ℕ}
    (D : OddLocalizationOp (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d))
    (p : Fin (K₀ + dysonStepGrassmannRank β c d)) (u : DysonStepBosonCoord β c d) :
    D.apply (fun _ ↦ grassmannGen _ p) u =
      algebraMap ℂ _ ((D.fTerm.map fun q ↦ q.1 u * q.2 (Pi.single (Sum.inl p) 1)).sum) :=
  D.apply_const_gen (Pi.single (Sum.inl p) 1) u

private lemma apply_grassmannConjGen_eq {β : DysonIndex} {K₀ c d : ℕ}
    (D : OddLocalizationOp (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d))
    (p : Fin (K₀ + dysonStepGrassmannRank β c d)) (u : DysonStepBosonCoord β c d) :
    D.apply (fun _ ↦ grassmannConjGen _ p) u =
      algebraMap ℂ _ ((D.fTerm.map fun q ↦ q.1 u * q.2 (Pi.single (Sum.inr p) 1)).sum) :=
  D.apply_const_gen (Pi.single (Sum.inr p) 1) u

private lemma parisiSourlasOp_apply_leftGen (β : DysonIndex) (K₀ c d : ℕ)
    (p : Fin K₀) (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply
      (fun _ ↦ grassmannGen _ (finSumFinEquiv (Sum.inl p))) u = 0 := by
  rw [apply_grassmannGen_eq]
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
      List.map_append, List.sum_append, List.map_map]
    rw [list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero])]
    simp
  · simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
      List.map_append, List.sum_append, List.map_map]
    rw [list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_castAdd])]
    simp
  · simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map]
    rw [list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightZetaIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightZetaIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_castAdd])]
    simp

private lemma parisiSourlasOp_apply_leftConjGen (β : DysonIndex) (K₀ c d : ℕ)
    (p : Fin K₀) (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply
      (fun _ ↦ grassmannConjGen _ (finSumFinEquiv (Sum.inl p))) u = 0 := by
  rw [apply_grassmannConjGen_eq]
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
      List.map_append, List.sum_append, List.map_map]
    rw [list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightChiIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightChiIdx_ne_castAdd])]
    simp
  · simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
      List.map_append, List.sum_append, List.map_map]
    rw [list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero])]
    simp
  · simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map]
    rw [list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_castAdd]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero])]
    simp

/-- Every left-block Grassmann element `embedLeft(w₀)` is annihilated by `parisiSourlasOp`. -/
theorem parisiSourlasOp_apply_embedLeft (β : DysonIndex) (K₀ c d : ℕ)
    (w₀ : ComplexGrassmannAlgebra K₀) (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply
      (fun _ ↦ ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ (dysonStepGrassmannRank β c d)) w₀)
      u = 0 := by
  let D := parisiSourlasOp β K₀ c d
  let K₁ := dysonStepGrassmannRank β c d
  induction w₀ using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes]
    simpa using D.apply_algebraMap (differentiableAt_const a) (x := u)
  | ι v =>
    have hv : v = (∑ p : Fin K₀, v (Sum.inl p) • Pi.single (Sum.inl p) (1 : ℂ)) +
        (∑ p : Fin K₀, v (Sum.inr p) • Pi.single (Sum.inr p) (1 : ℂ)) := by
      ext s
      rcases s with q | q
      · simp [Pi.single_apply]
      · simp [Pi.single_apply]
    have hι : ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (ExteriorAlgebra.ι ℂ v) =
        (∑ p : Fin K₀,
          v (Sum.inl p) • grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inl p))) +
        (∑ p : Fin K₀,
          v (Sum.inr p) • grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inl p))) := by
      conv_lhs => rw [hv]
      simp only [map_add, map_sum, map_smul, ← grassmannGen_def, ← grassmannConjGen_def,
        grassmannEmbedLeft_gen, grassmannEmbedLeft_conjGen]
    rw [hι, D.apply_add (grassmannDiffAt_const _ u) (grassmannDiffAt_const _ u),
      D.apply_sum _ (fun _ _ ↦ grassmannDiffAt_const _ u),
      D.apply_sum _ (fun _ _ ↦ grassmannDiffAt_const _ u)]
    have h1 : ∀ p : Fin K₀,
        D.apply (fun _ ↦ v (Sum.inl p) •
          grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inl p))) u = 0 := fun p ↦ by
      rw [D.apply_smul_const _ (grassmannDiffAt_const _ u), parisiSourlasOp_apply_leftGen,
        smul_zero]
    have h2 : ∀ p : Fin K₀,
        D.apply (fun _ ↦ v (Sum.inr p) •
          grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inl p))) u = 0 := fun p ↦ by
      rw [D.apply_smul_const _ (grassmannDiffAt_const _ u), parisiSourlasOp_apply_leftConjGen,
        smul_zero]
    rw [Finset.sum_eq_zero fun p _ ↦ h1 p, Finset.sum_eq_zero fun p _ ↦ h2 p, add_zero]
  | add a b iha ihb =>
    rw [map_add, D.apply_add (grassmannDiffAt_const _ u) (grassmannDiffAt_const _ u),
      iha, ihb, add_zero]
  | mul a b iha ihb =>
    rw [map_mul, D.apply_mul (grassmannDiffAt_const _ u) (grassmannDiffAt_const _ u),
      iha, ihb, zero_mul, mul_zero, add_zero]

/-! ### Section 2: Coordinate Action of `parisiSourlasOp` for `β ∈ {1, 2, 4}` -/

/-- Applying `D` to a product `f * g` when `f x` is even. -/
theorem oddLocalizationOp_apply_mul_even {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : OddLocalizationOp E K) {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x)
    (heven : f x ∈ grassmannGrading K 0) :
    D.apply (fun y ↦ f y * g y) x = D.apply f x * g x + f x * D.apply g x := by
  rw [D.apply_mul hf hg, CliffordAlgebra.involute_eq_of_mem_even (mem_evenOdd_of_mem_grading heven)]

/-- Applying `D` to a product `f * g` when `f x` is odd. -/
theorem oddLocalizationOp_apply_mul_odd {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : OddLocalizationOp E K) {f g : E → ComplexGrassmannAlgebra K} {x : E}
    (hf : GrassmannDiffAt f x) (hg : GrassmannDiffAt g x)
    (hodd : f x ∈ grassmannGrading K 1) :
    D.apply (fun y ↦ f y * g y) x = D.apply f x * g x - f x * D.apply g x := by
  rw [D.apply_mul hf hg,
    CliffordAlgebra.involute_eq_of_mem_odd (mem_evenOdd_of_mem_grading hodd),
    neg_mul, sub_eq_add_neg]

/-! #### Explicit coordinate action for `β = 2` (unitary) -/

theorem psOp_unitary_x0 (K₀ c d : ℕ) (n : Fin c) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ)) u =
      (1 / 2 : ℂ) • grassmannGen _ (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n) := by
  rw [apply_coordX_sum_list]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_single n _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
    list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
    list_map_finRange_zero _ (fun l ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
    list_map_finRange_zero _ (fun l ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
  dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1Gen]

theorem psOp_unitary_x1 (K₀ c d : ℕ) (n : Fin c) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ)) u =
      (-(Complex.I / 2)) • grassmannGen _ (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n) := by
  rw [apply_coordX_sum_list]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
    list_map_finRange_single n _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
    list_map_finRange_zero _ (fun l ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
    list_map_finRange_zero _ (fun l ↦ by
      dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
  dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1Gen]

theorem psOp_unitary_y0 (K₀ c d : ℕ) (m : Fin d) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ algebraMap ℂ _
        (y.2 ⟨0, by decide⟩ m ⟨0, by simp [DysonIndex.unitary_val]⟩ : ℂ)) u =
      (-(1 / 2 : ℂ)) • grassmannConjGen _ (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ m) := by
  rw [apply_coordY_sum_list]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
    list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
    list_map_finRange_single m _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm]),
    list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisY]; simp)]
  dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1ConjGen]

theorem psOp_unitary_y1 (K₀ c d : ℕ) (m : Fin d) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ algebraMap ℂ _
        (y.2 ⟨0, by decide⟩ m ⟨1, by simp [DysonIndex.unitary_val]⟩ : ℂ)) u =
      (-(Complex.I / 2)) • grassmannConjGen _ (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ m) := by
  rw [apply_coordY_sum_list]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
    list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
    list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
    list_map_finRange_single m _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm])]
  dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1ConjGen]

theorem psOp_unitary_zeta (K₀ c d : ℕ) (n : Fin c) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun _ ↦ grassmannGen _ (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n)) u = 0 := by
  rw [apply_grassmannGen_eq]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
    list_map_finRange_zero _ (fun m ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_rightZetaIdx])]
  simp

theorem psOp_unitary_zetaConj (K₀ c d : ℕ) (n : Fin c) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun _ ↦ grassmannConjGen _ (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n)) u =
      algebraMap ℂ _ (-((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) -
        Complex.I * (u.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ))) := by
  rw [apply_grassmannConjGen_eq]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_single n _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]
      have hne : rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ j ≠
          rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n := fun h ↦
        hj (rightZetaIdx_inj .unitary K₀ c d h).2
      simp [hne]),
    list_map_finRange_zero _ (fun m ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero])]
  dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp

theorem psOp_unitary_chi (K₀ c d : ℕ) (m : Fin d) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun _ ↦ grassmannGen _ (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ m)) u =
      algebraMap ℂ _ ((u.2 ⟨0, by decide⟩ m ⟨0, by simp [DysonIndex.unitary_val]⟩ : ℂ) +
        Complex.I * (u.2 ⟨0, by decide⟩ m ⟨1, by simp [DysonIndex.unitary_val]⟩ : ℂ)) := by
  rw [apply_grassmannGen_eq]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
    list_map_finRange_single m _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_gen]
      have hne : rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ j ≠
          rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ m := fun h ↦
        hj (rightChiIdx_inj .unitary K₀ c d h).2
      simp [hne])]
  dsimp [Function.comp]; rw [dualGen_apply_gen]; simp

theorem psOp_unitary_chiConj (K₀ c d : ℕ) (m : Fin d) (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun _ ↦ grassmannConjGen _ (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ m)) u = 0 := by
  rw [apply_grassmannConjGen_eq]
  simp only [parisiSourlasOp, DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]
      simp [rightZetaIdx_ne_rightChiIdx]),
    list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero])]
  simp

/-! #### Explicit coordinate action for `β = 1` (orthogonal) -/

theorem psOp_orth_x (K₀ c d : ℕ) (m : Fin DysonIndex.orthogonal.gamma1) (n : Fin c)
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ algebraMap ℂ _ (y.1 m n ⟨0, by decide⟩ : ℂ)) u =
      (if m.1 = 0 then (1 : ℂ) else Complex.I) •
        grassmannGen _ (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) := by
  rw [apply_coordX_sum_list]
  simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rcases m with ⟨_ | _ | m_val, hm⟩
  · rw [list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
    dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1Gen]
  · rw [list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
    dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1Gen]
  · rw [DysonIndex.gamma1_orthogonal] at hm; omega

theorem psOp_orth_y (K₀ c d : ℕ) (n : Fin d) (l : Fin DysonIndex.orthogonal.dual)
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n l : ℂ)) u =
      match l.1 with
      | 0 => (-(1 / 2 : ℂ)) •
          (grassmannConjGen _ (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) +
            Complex.I • grassmannConjGen _ (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n))
      | 1 => (-(Complex.I / 2)) •
          (grassmannConjGen _ (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) +
            Complex.I • grassmannConjGen _ (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n))
      | 2 => (-(1 / 2 : ℂ)) •
          (grassmannGen _ (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) +
            Complex.I • grassmannGen _ (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n))
      | _ => (Complex.I / 2) •
          (grassmannGen _ (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) +
            Complex.I • grassmannGen _ (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n)) := by
  rw [apply_coordY_sum_list]
  simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rcases l with ⟨_ | _ | _ | _ | l_val, hl⟩
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp)]
    dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1ConjGen]
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp)]
    dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1ConjGen]
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp)]
    dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1Gen]
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm])]
    dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1Gen]
  · rw [DysonIndex.dual_orthogonal, DysonIndex.symplectic_val] at hl; omega

theorem psOp_orth_zeta (K₀ c d : ℕ) (n : Fin c) (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun _ ↦ grassmannGen _ (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n)) u = 0 := by
  rw [apply_grassmannGen_eq]
  simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
    list_map_finRange_zero _ (fun m ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_rightZetaIdx]),
    list_map_finRange_zero _ (fun m ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_rightZetaIdx]),
    list_map_finRange_zero _ (fun m ↦ by
        dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
    list_map_finRange_zero _ (fun m ↦ by
        dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero])]
  simp

theorem psOp_orth_zetaConj (K₀ c d : ℕ) (n : Fin c)
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun _ ↦ grassmannConjGen _ (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n)) u =
      algebraMap ℂ _ (-((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) +
        Complex.I * (u.1 ⟨1, by decide⟩ n ⟨0, by decide⟩ : ℂ))) := by
  rw [apply_grassmannConjGen_eq]
  simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_single n _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]
      have hne : rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ j ≠
          rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n := fun h ↦
        hj (rightZetaIdx_inj .orthogonal K₀ c d h).2
      simp [hne]),
    list_map_finRange_zero _ (fun m ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero]),
    list_map_finRange_zero _ (fun m ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_conjGen, mul_zero]),
    list_map_finRange_zero _ (fun m ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightChiIdx_ne_rightZetaIdx]),
    list_map_finRange_zero _ (fun m ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp [rightChiIdx_ne_rightZetaIdx])]
  dsimp [Function.comp]; rw [dualConjGen_apply_conjGen]; simp

theorem psOp_orth_chi (K₀ c d : ℕ) (m : Fin DysonIndex.orthogonal.gamma1) (n : Fin d)
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun _ ↦ grassmannGen _ (rightChiIdx .orthogonal K₀ c d m n)) u =
      algebraMap ℂ _ ((if m.1 = 0 then (1 : ℂ) else Complex.I) *
        ((u.2 ⟨0, by decide⟩ n ⟨0, by simp [DysonIndex.symplectic_val]⟩ : ℂ) +
          Complex.I * (u.2 ⟨0, by decide⟩ n ⟨1, by simp [DysonIndex.symplectic_val]⟩ : ℂ))) := by
  rw [apply_grassmannGen_eq]
  simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map]
  rcases m with ⟨_ | _ | m_val, hm⟩
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n := fun h ↦
          hj (rightChiIdx_inj .orthogonal K₀ c d h).2
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n := fun h ↦ by
          have := (rightChiIdx_inj .orthogonal K₀ c d h).1
          exact absurd this (by decide)
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero])]
    dsimp [Function.comp]; rw [dualGen_apply_gen]; simp
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n := fun h ↦ by
          have := (rightChiIdx_inj .orthogonal K₀ c d h).1
          exact absurd this (by decide)
        simp [hne]),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n := fun h ↦
          hj (rightChiIdx_inj .orthogonal K₀ c d h).2
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero])]
    dsimp [Function.comp]; rw [dualGen_apply_gen]; simp
  · rw [DysonIndex.gamma1_orthogonal] at hm; omega

private lemma list_map_finRange_dualGen_conjGen_zero {K n : ℕ}
    (c : Fin n → ℂ) (idx : Fin n → Fin K) (q : Fin K) :
    ((List.finRange n).map fun j ↦
      c j * dualGen K (idx j) (Pi.single (Sum.inr q) (1 : ℂ))).sum = 0 :=
  list_map_finRange_zero _ fun j ↦ by rw [dualGen_apply_conjGen, mul_zero]

theorem psOp_orth_chiConj (K₀ c d : ℕ) (m : Fin DysonIndex.orthogonal.gamma1) (n : Fin d)
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun _ ↦ grassmannConjGen _ (rightChiIdx .orthogonal K₀ c d m n)) u =
      algebraMap ℂ _ ((if m.1 = 0 then (-1 : ℂ) else -Complex.I) *
        ((u.2 ⟨0, by decide⟩ n ⟨2, by simp [DysonIndex.symplectic_val]⟩ : ℂ) -
          Complex.I * (u.2 ⟨0, by decide⟩ n ⟨3, by simp [DysonIndex.symplectic_val]⟩ : ℂ))) := by
  rw [apply_grassmannConjGen_eq]
  simp only [parisiSourlasOp, DysonIndex.orthogonal_val, ↓reduceDIte,
    List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rcases m with ⟨_ | _ | m_val, hm⟩
  · rw [list_map_finRange_zero _ (fun j ↦ by
        rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_rightChiIdx]),
      list_map_finRange_dualGen_conjGen_zero, list_map_finRange_dualGen_conjGen_zero,
      list_map_finRange_single n _ (fun j hj ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n := fun h ↦
          hj (rightChiIdx_inj .orthogonal K₀ c d h).2
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n := fun h ↦ by
          have := (rightChiIdx_inj .orthogonal K₀ c d h).1
          exact absurd this (by decide)
        simp [hne])]
    rw [dualConjGen_apply_conjGen]; simp
  · rw [list_map_finRange_zero _ (fun j ↦ by
        rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_rightChiIdx]),
      list_map_finRange_dualGen_conjGen_zero, list_map_finRange_dualGen_conjGen_zero,
      list_map_finRange_zero _ (fun j ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n := fun h ↦ by
          have := (rightChiIdx_inj .orthogonal K₀ c d h).1
          exact absurd this (by decide)
        simp [hne]),
      list_map_finRange_single n _ (fun j hj ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ j ≠
            rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n := fun h ↦
          hj (rightChiIdx_inj .orthogonal K₀ c d h).2
        simp [hne])]
    rw [dualConjGen_apply_conjGen]; simp
  · rw [DysonIndex.gamma1_orthogonal] at hm; omega

/-! #### Explicit coordinate action for `β = 4` (symplectic) -/

theorem psOp_symp_x (K₀ c d : ℕ) (n : Fin c) (l : Fin DysonIndex.symplectic)
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n l : ℂ)) u =
      match l.1 with
      | 0 => (1 / 2 : ℂ) •
          (-grassmannGen _ (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) +
            Complex.I • grassmannGen _ (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n))
      | 1 => (-(Complex.I / 2)) •
          (-grassmannGen _ (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) +
            Complex.I • grassmannGen _ (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n))
      | 2 => (1 / 2 : ℂ) •
          (grassmannConjGen _ (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) -
            Complex.I • grassmannConjGen _ (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n))
      | _ => (Complex.I / 2) •
          (grassmannConjGen _ (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) -
            Complex.I • grassmannConjGen _ (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n)) := by
  rw [apply_coordX_sum_list]
  simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map]
  rcases l with ⟨_ | _ | _ | _ | l_val, hl⟩
  · rw [list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
    dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1Gen]
  · rw [list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
    dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1Gen]
  · rw [list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
    dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1ConjGen]
  · rw [list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordX_basisX]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordX_basisY, zero_smul])]
    dsimp [Function.comp]; rw [stepCoordX_basisX]; simp [coe_deg1ConjGen]
  · rw [DysonIndex.symplectic_val] at hl; omega

theorem psOp_symp_y (K₀ c d : ℕ) (m : Fin DysonIndex.symplectic.gamma2) (n : Fin d)
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ algebraMap ℂ _
        (y.2 m n ⟨0, by simp [DysonIndex.orthogonal_val]⟩ : ℂ)) u =
      (if m.1 = 0 then (1 : ℂ) else -Complex.I) •
        grassmannConjGen _ (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ n) := by
  rw [apply_coordY_sum_list]
  simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map]
  rcases m with ⟨_ | _ | m_val, hm⟩
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp)]
    dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1ConjGen]
  · rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [stepCoordY_basisX, zero_smul]),
      list_map_finRange_zero _ (fun j ↦ by dsimp [Function.comp]; rw [stepCoordY_basisY]; simp),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [hj.symm])]
    dsimp [Function.comp]; rw [stepCoordY_basisY]; simp [coe_deg1ConjGen]
  · rw [DysonIndex.gamma2_symplectic] at hm; omega

theorem psOp_symp_zeta (K₀ c d : ℕ) (m : Fin DysonIndex.symplectic.gamma2) (n : Fin c)
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun _ ↦ grassmannGen _ (rightZetaIdx .symplectic K₀ c d m n)) u =
      algebraMap ℂ _ ((if m.1 = 0 then (1 : ℂ) else -Complex.I) *
        ((u.1 ⟨0, by decide⟩ n ⟨2, by decide⟩ : ℂ) +
          Complex.I * (u.1 ⟨0, by decide⟩ n ⟨3, by decide⟩ : ℂ))) := by
  rw [apply_grassmannGen_eq]
  simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map]
  rcases m with ⟨_ | _ | m_val, hm⟩
  · rw [list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n := fun h ↦
          hj (rightZetaIdx_inj .symplectic K₀ c d h).2
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n := fun h ↦ by
          have := (rightZetaIdx_inj .symplectic K₀ c d h).1
          exact absurd this (by decide)
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_rightZetaIdx])]
    dsimp [Function.comp]; rw [dualGen_apply_gen]; simp
  · rw [list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n := fun h ↦ by
          have := (rightZetaIdx_inj .symplectic K₀ c d h).1
          exact absurd this (by decide)
        simp [hne]),
      list_map_finRange_single n _ (fun j hj ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n := fun h ↦
          hj (rightZetaIdx_inj .symplectic K₀ c d h).2
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
          dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
      list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualGen_apply_gen]; simp [rightChiIdx_ne_rightZetaIdx])]
    dsimp [Function.comp]; rw [dualGen_apply_gen]; simp
  · rw [DysonIndex.gamma2_symplectic] at hm; omega

theorem psOp_symp_zetaConj (K₀ c d : ℕ) (m : Fin DysonIndex.symplectic.gamma2) (n : Fin c)
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun _ ↦ grassmannConjGen _ (rightZetaIdx .symplectic K₀ c d m n)) u =
      algebraMap ℂ _ ((if m.1 = 0 then (1 : ℂ) else -Complex.I) *
        ((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) -
          Complex.I * (u.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ))) := by
  rw [apply_grassmannConjGen_eq]
  simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]
  rcases m with ⟨_ | _ | m_val, hm⟩
  · rw [list_map_finRange_dualGen_conjGen_zero, list_map_finRange_dualGen_conjGen_zero,
      list_map_finRange_single n _ (fun j hj ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n := fun h ↦
          hj (rightZetaIdx_inj .symplectic K₀ c d h).2
        simp [hne]),
      list_map_finRange_zero _ (fun j ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n := fun h ↦ by
          have := (rightZetaIdx_inj .symplectic K₀ c d h).1
          exact absurd this (by decide)
        simp [hne]),
      list_map_finRange_dualGen_conjGen_zero]
    rw [dualConjGen_apply_conjGen]; simp
  · rw [list_map_finRange_dualGen_conjGen_zero, list_map_finRange_dualGen_conjGen_zero,
      list_map_finRange_zero _ (fun j ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n := fun h ↦ by
          have := (rightZetaIdx_inj .symplectic K₀ c d h).1
          exact absurd this (by decide)
        simp [hne]),
      list_map_finRange_single n _ (fun j hj ↦ by
        rw [dualConjGen_apply_conjGen]
        have hne : rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ j ≠
            rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n := fun h ↦
          hj (rightZetaIdx_inj .symplectic K₀ c d h).2
        simp [hne]),
      list_map_finRange_dualGen_conjGen_zero]
    rw [dualConjGen_apply_conjGen]; simp
  · rw [DysonIndex.gamma2_symplectic] at hm; omega

theorem psOp_symp_chi (K₀ c d : ℕ) (m : Fin d) (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun _ ↦ grassmannGen _ (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ m)) u =
      algebraMap ℂ _ (-((u.2 ⟨0, by decide⟩ m ⟨0, by simp [DysonIndex.orthogonal_val]⟩ : ℂ) -
        Complex.I * (u.2 ⟨1, by decide⟩ m ⟨0, by simp [DysonIndex.orthogonal_val]⟩ : ℂ))) := by
  rw [apply_grassmannGen_eq]
  simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map]
  rw [list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_gen]
      simp [rightZetaIdx_ne_rightChiIdx]),
    list_map_finRange_zero _ (fun j ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_gen]
      simp [rightZetaIdx_ne_rightChiIdx]),
    list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
    list_map_finRange_zero _ (fun j ↦ by
        dsimp [Function.comp]; rw [dualConjGen_apply_gen, mul_zero]),
    list_map_finRange_single m _ (fun j hj ↦ by
      dsimp [Function.comp]; rw [dualGen_apply_gen]
      have hne : rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ j ≠
          rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ m := fun h ↦
        hj (rightChiIdx_inj .symplectic K₀ c d h).2
      simp [hne])]
  dsimp [Function.comp]; rw [dualGen_apply_gen]; simp

theorem psOp_symp_chiConj (K₀ c d : ℕ) (m : Fin d) (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun _ ↦ grassmannConjGen _ (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ m)) u = 0 := by
  rw [apply_grassmannConjGen_eq]
  simp only [parisiSourlasOp, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]
  rw [list_map_finRange_dualGen_conjGen_zero, list_map_finRange_dualGen_conjGen_zero,
    list_map_finRange_zero _ (fun j ↦ by
      rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_rightChiIdx]),
    list_map_finRange_zero _ (fun j ↦ by
      rw [dualConjGen_apply_conjGen]; simp [rightZetaIdx_ne_rightChiIdx]),
    list_map_finRange_dualGen_conjGen_zero]
  simp

end PaperLib.ProbabilityTheory
