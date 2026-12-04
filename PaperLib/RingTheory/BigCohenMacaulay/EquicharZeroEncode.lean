module

public import PaperLib.RingTheory.BigCohenMacaulay.CoordAlg
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Polynomial Encoding and Reconstruction for Equal-Characteristic Zero Reduction

This module provides the polynomial system `descEqList` encoding:
- `CoordAlgSpec` structure constants `(c, o, μ)` over `ℤ[X₀, …, X_{d-1}]`,
- monic integrality equations over `A` for the finitely many coefficients of a `ModWitness`,
- cleared-denominator `stepEq` and `solEq` equations for `ModWitness`,

and proves both forward evaluation (`eval_descEqList_eq_zero`) and finite-characteristic
`ModWitness` reconstruction (`buildModWitnessOfQuot`).
-/

@[expose] public section

universe u

namespace BigCohenMacaulay

namespace EquicharZeroBcm

open AlgebraModification

/-- Variable type for encoding `(c, o, μ, zCoords, pCoeffs)` over `ℤ[X₀, …, X_{d-1}]`. -/
inductive DescVar (r q : ℕ) (deg : Fin q → ℕ) : Type
  | cVar : DescVar r q deg
  | oVar : Fin r → DescVar r q deg
  | muVar : Fin r → Fin r → Fin r → DescVar r q deg
  | zVar : Fin q → Fin r → DescVar r q deg
  | pVar : (m : Fin q) → Fin (deg m) → DescVar r q deg
  deriving DecidableEq

noncomputable instance (r q : ℕ) (deg : Fin q → ℕ) : Fintype (DescVar r q deg) :=
  let e : DescVar r q deg ≃
      Unit ⊕ Fin r ⊕ (Fin r × Fin r × Fin r) ⊕ (Fin q × Fin r) ⊕
        ((m : Fin q) × Fin (deg m)) :=
    { toFun := fun
        | .cVar => .inl ()
        | .oVar l => .inr (.inl l)
        | .muVar i j l => .inr (.inr (.inl (i, j, l)))
        | .zVar m l => .inr (.inr (.inr (.inl (m, l))))
        | .pVar m d => .inr (.inr (.inr (.inr ⟨m, d⟩)))
      invFun := fun
        | .inl () => .cVar
        | .inr (.inl l) => .oVar l
        | .inr (.inr (.inl (i, j, l))) => .muVar i j l
        | .inr (.inr (.inr (.inl (m, l)))) => .zVar m l
        | .inr (.inr (.inr (.inr ⟨m, d⟩))) => .pVar m d
      left_inv := fun
        | .cVar => rfl
        | .oVar _ => rfl
        | .muVar _ _ _ => rfl
        | .zVar _ _ => rfl
        | .pVar _ _ => rfl
      right_inv := fun
        | .inl () => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr (.inl (_, _, _))) => rfl
        | .inr (.inr (.inr (.inl (_, _)))) => rfl
        | .inr (.inr (.inr (.inr ⟨_, _⟩))) => rfl }
  Fintype.ofEquiv _ e.symm

/-- Polynomial ring in `DescVar r q deg` over `ℤ[X_0, ..., X_{d-1}]`. -/
abbrev DescPoly (d r q : ℕ) (deg : Fin q → ℕ) :=
  MvPolynomial (DescVar r q deg) (MvPolynomial (Fin d) ℤ)

/-- Variable `c` representing the common denominator of the coordinate algebra. -/
noncomputable def cV {d r q : ℕ} {deg : Fin q → ℕ} : DescPoly d r q deg :=
  MvPolynomial.X .cVar

@[simp] lemma cV_def {d r q : ℕ} {deg : Fin q → ℕ} :
    (cV : DescPoly d r q deg) = MvPolynomial.X .cVar := rfl

/-- Variable `o l` representing the `l`-th coordinate of `1` in the coordinate algebra. -/
noncomputable def oV {d r q : ℕ} {deg : Fin q → ℕ} (l : Fin r) : DescPoly d r q deg :=
  MvPolynomial.X (.oVar l)

@[simp] lemma oV_def {d r q : ℕ} {deg : Fin q → ℕ} (l : Fin r) :
    (oV l : DescPoly d r q deg) = MvPolynomial.X (.oVar l) := rfl

/-- Variable `μ i j l` representing the structure constant multiplying `e_i * e_j` to `e_l`. -/
noncomputable def μV {d r q : ℕ} {deg : Fin q → ℕ} (i j l : Fin r) :
    DescPoly d r q deg :=
  MvPolynomial.X (.muVar i j l)

@[simp] lemma μV_def {d r q : ℕ} {deg : Fin q → ℕ} (i j l : Fin r) :
    (μV i j l : DescPoly d r q deg) = MvPolynomial.X (.muVar i j l) := rfl

/-- Variable `z m l` representing the scaled `l`-th coordinate of the `m`-th generator. -/
noncomputable def zV {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (l : Fin r) :
    DescPoly d r q deg :=
  MvPolynomial.X (.zVar m l)

@[simp] lemma zV_def {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (l : Fin r) :
    (zV m l : DescPoly d r q deg) = MvPolynomial.X (.zVar m l) := rfl

/-- Variable `p m e` representing the `e`-th coefficient of the integral relation for generator
`m`. -/
noncomputable def pV {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (e : Fin (deg m)) :
    DescPoly d r q deg :=
  MvPolynomial.X (.pVar m e)

@[simp] lemma pV_def {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (e : Fin (deg m)) :
    (pV m e : DescPoly d r q deg) = MvPolynomial.X (.pVar m e) := rfl

/-- Base ring indeterminate `X_i` embedded as a constant in `DescPoly`. -/
noncomputable def xdV {d r q : ℕ} {deg : Fin q → ℕ} (i : Fin d) :
    DescPoly d r q deg :=
  MvPolynomial.C (MvPolynomial.X i)

/-- Symbolic coordinate vector representing a witness coefficient `r' : R` scaled by `c`. -/
noncomputable def coeffV {R : Type u} [CommRing R] [DecidableEq R] (d r q : ℕ)
    (deg : Fin q → ℕ) (z : Fin q → R) (r' : R) (l : Fin r) : DescPoly d r q deg :=
  if r' = 0 then 0 else
  match lookupCoeff q z r' with
  | some m => zV m l
  | none => 0

/-- Symbolic scalar multiplication of an `r`-tuple `a` by `c^2 * s` at coordinate `l`. -/
noncomputable def scaleC {d r q : ℕ} {deg : Fin q → ℕ} (s : DescPoly d r q deg)
    (a : Fin r → DescPoly d r q deg) (l : Fin r) : DescPoly d r q deg :=
  cV ^ 2 * s * a l

/-- Symbolic `c^2`-scaled multiplicative identity at coordinate `l`. -/
noncomputable def oneC {d r q : ℕ} {deg : Fin q → ℕ} (l : Fin r) :
    DescPoly d r q deg :=
  cV ^ 2 * oV l

/-- Symbolic equation encoding coefficient `α` and coordinate `l` of `w.stepEq t`. -/
noncomputable def stepEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r) :
    DescPoly x.length r q deg :=
  scaleC (xdV ⟨(w.idx t).val, (w.idx t).isLt⟩)
    (coeffV x.length r q deg z ((w.stepA t).coeff α)) l -
  (∑ j : Fin (w.idx t).val,
    scaleC (xdV ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)
      (coeffV x.length r q deg z ((w.stepR t j).coeff α)) l) -
  (∑ s : Fin t.val, ∑ p ∈ Finset.antidiagonal α,
    ((mulStar μV (coeffV x.length r q deg z ((w.stepH t s).coeff p.1))
      (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
        if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
            (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
          coeffV x.length r q deg z ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
        else 0) l) -
    (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
      if p.2 = Finsupp.single
          (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
        scaleC (xdV ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)
          (coeffV x.length r q deg z ((w.stepH t s).coeff p.1)) l
      else 0)))

/-- Symbolic equation encoding coefficient `α` and coordinate `l` of `w.solEq`. -/
noncomputable def solEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r) :
    DescPoly x.length r q deg :=
  (if α = 0 then oneC l else 0) -
  (∑ k' : Fin x.length,
    scaleC (xdV ⟨k'.val, k'.isLt⟩) (coeffV x.length r q deg z ((w.solQ k').coeff α)) l) -
  (∑ t : Fin w.len, ∑ p ∈ Finset.antidiagonal α,
    ((mulStar μV (coeffV x.length r q deg z ((w.solK t).coeff p.1))
      (fun l' ↦ ∑ β ∈ (w.stepA t).support,
        if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
            (le_of_lt t.isLt)) β = p.2 then
          coeffV x.length r q deg z ((w.stepA t).coeff β) l'
        else 0) l) -
    (∑ j : Fin (w.idx t).val,
      if p.2 = Finsupp.single
          (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
        scaleC (xdV ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)
          (coeffV x.length r q deg z ((w.solK t).coeff p.1)) l
      else 0)))

/-- Complete list of polynomial equations encoding a coordinate algebra and modification witness
over `k'⟦X_0, ..., X_{d-1}⟧`. -/
noncomputable def descEqList {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R) :
    List (DescPoly x.length r q deg) :=
  let eqComm : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin r × Fin r × Fin r)).toList.map fun idx ↦
      μV idx.1 idx.2.1 idx.2.2 - μV idx.2.1 idx.1 idx.2.2
  let eqAssoc : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin r × Fin r × Fin r × Fin r)).toList.map fun idx ↦
      (∑ l : Fin r, μV idx.1 idx.2.1 l * μV l idx.2.2.1 idx.2.2.2) -
      (∑ l : Fin r, μV idx.2.1 idx.2.2.1 l * μV idx.1 l idx.2.2.2)
  let eqUnit : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin r × Fin r)).toList.map fun idx ↦
      (∑ i : Fin r, oV i * μV i idx.1 idx.2) -
      (if idx.1 = idx.2 then cV ^ 2 else 0)
  let eqInt : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin q × Fin r)).toList.map fun idx ↦
      powStar oV μV (zV idx.1) (deg idx.1) idx.2 +
      ∑ e : Fin (deg idx.1),
        pV idx.1 e * cV ^ (2 * (deg idx.1 - e.val)) *
          powStar oV μV (zV idx.1) e.val idx.2
  let eqStep : List (DescPoly x.length r q deg) :=
    (List.finRange w.len).flatMap fun t ↦
      ((suppStep w t).toList).flatMap fun α ↦
        List.ofFn fun l : Fin r ↦ stepEqPoly x w r q deg z t α l
  let eqSol : List (DescPoly x.length r q deg) :=
    ((suppSol w).toList).flatMap fun α ↦
      List.ofFn fun l : Fin r ↦ solEqPoly x w r q deg z α l
  eqComm ++ eqAssoc ++ eqUnit ++ eqInt ++ eqStep ++ eqSol

/-- Evaluation ring homomorphism `ℤ[X_0, ..., X_{d-1}] →+* k'⟦X_0, ..., X_{d-1}⟧`. -/
noncomputable def evPS {d : ℕ} (k' : Type u) [Field k'] :
    MvPolynomial (Fin d) ℤ →+* MvPowerSeries (Fin d) k' :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom k'))

lemma eval_xdV {d r q : ℕ} {deg : Fin q → ℕ} {k' : Type u} [Field k']
    (yV : DescVar r q deg → MvPowerSeries (Fin d) k') (i : Fin d) :
    MvPolynomial.eval₂ (evPS k') yV (xdV i) = MvPowerSeries.X i := by
  simp [xdV, evPS]

lemma eval_stepEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    {k' : Type u} [Field k'] (yV : DescVar r q deg → MvPowerSeries (Fin x.length) k')
    (f : R → Fin r → MvPowerSeries (Fin x.length) k')
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r)
    (hA : MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepA t).coeff α) l) = f ((w.stepA t).coeff α) l)
    (hR : ∀ j : Fin (w.idx t).val,
      MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepR t j).coeff α) l) = f ((w.stepR t j).coeff α) l)
    (hH : ∀ (s : Fin t.val) (p₁ : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ),
      MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepH t s).coeff p₁) l) = f ((w.stepH t s).coeff p₁) l)
    (hH' : ∀ (s : Fin t.val) (p₁ : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ)
        (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepH t s).coeff p₁) l') =
        f ((w.stepH t s).coeff p₁) l')
    (hAs : ∀ (s : Fin t.val)
        (β : VarIdx w.idx s.val (le_of_lt (lt_trans s.isLt t.isLt)) →₀ ℕ) (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV
          (coeffV x.length r q deg z
            ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l') =
        f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l') :
    MvPolynomial.eval₂ (evPS k') yV (stepEqPoly x w r q deg z t α l) =
      (yV .cVar ^ 2 * MvPowerSeries.X ⟨(w.idx t).val, (w.idx t).isLt⟩ *
        f ((w.stepA t).coeff α) l) -
      (∑ j : Fin (w.idx t).val,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
          f ((w.stepR t j).coeff α) l) -
      (∑ s : Fin t.val, ∑ p ∈ Finset.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l'))
          (f ((w.stepH t s).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
              f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
          if p.2 = Finsupp.single
              (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X
              ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ *
              f ((w.stepH t s).coeff p.1) l
          else 0))) := by
  dsimp only [stepEqPoly, scaleC, cV, μV]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, apply_ite (MvPolynomial.eval₂ (evPS k') yV),
    MvPolynomial.eval₂_zero, MvPolynomial.eval₂_X, eval_xdV]
  rw [hA]
  have h1 : (∑ j : Fin (w.idx t).val,
      yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
        MvPolynomial.eval₂ (evPS k') yV
          (coeffV x.length r q deg z ((w.stepR t j).coeff α) l)) =
      ∑ j : Fin (w.idx t).val,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
          f ((w.stepR t j).coeff α) l :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hR j]
  have h2 : (∑ s : Fin t.val, ∑ p ∈ Finset.antidiagonal α,
      (MvPolynomial.eval₂ (evPS k') yV (mulStar μV
        (coeffV x.length r q deg z ((w.stepH t s).coeff p.1))
        (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
            coeffV x.length r q deg z
              ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
          else 0) l) -
      ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
        if p.2 = Finsupp.single (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
          yV .cVar ^ 2 * MvPowerSeries.X
            ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ *
            MvPolynomial.eval₂ (evPS k') yV
              (coeffV x.length r q deg z ((w.stepH t s).coeff p.1) l)
        else 0)) =
      ∑ s : Fin t.val, ∑ p ∈ Finset.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l')) (f ((w.stepH t s).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
              f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
            else 0) l) -
        ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
          if p.2 = Finsupp.single (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X
              ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ *
              f ((w.stepH t s).coeff p.1) l
          else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    · rw [mulStar_apply]
      simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, μV_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hH' s p.1 i]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [apply_ite (MvPolynomial.eval₂ (evPS k') yV), MvPolynomial.eval₂_zero]
        split_ifs <;> simp [hAs s β j]
    · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [hH s p.1]
  rw [h1, h2]

lemma eval_solEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    {k' : Type u} [Field k'] (yV : DescVar r q deg → MvPowerSeries (Fin x.length) k')
    (f : R → Fin r → MvPowerSeries (Fin x.length) k')
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r)
    (hQ : ∀ k'' : Fin x.length,
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.solQ k'').coeff α) l) =
        f ((w.solQ k'').coeff α) l)
    (hK : ∀ (t : Fin w.len) (p₁ : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ),
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.solK t).coeff p₁) l) =
        f ((w.solK t).coeff p₁) l)
    (hK' : ∀ (t : Fin w.len) (p₁ : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.solK t).coeff p₁) l') =
        f ((w.solK t).coeff p₁) l')
    (hA : ∀ (t : Fin w.len) (β : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.stepA t).coeff β) l') =
        f ((w.stepA t).coeff β) l') :
    MvPolynomial.eval₂ (evPS k') yV (solEqPoly x w r q deg z α l) =
      (if α = 0 then yV .cVar ^ 2 * yV (.oVar l) else 0) -
      (∑ k'' : Fin x.length,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨k''.val, k''.isLt⟩ *
          f ((w.solQ k'').coeff α) l) -
      (∑ t : Fin w.len, ∑ p ∈ Finset.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l'))
          (f ((w.solK t).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA t).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt)
                (ht := le_refl w.len) (le_of_lt t.isLt)) β = p.2 then
              f ((w.stepA t).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx t).val,
          if p.2 = Finsupp.single
              (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
              f ((w.solK t).coeff p.1) l
          else 0))) := by
  dsimp only [solEqPoly, oneC, scaleC, cV, oV, μV]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    apply_ite (MvPolynomial.eval₂ (evPS k') yV), MvPolynomial.eval₂_zero,
    MvPolynomial.eval₂_X, eval_xdV]
  have h1 : (∑ k'' : Fin x.length,
      yV .cVar ^ 2 * MvPowerSeries.X ⟨k''.val, k''.isLt⟩ *
        MvPolynomial.eval₂ (evPS k') yV
          (coeffV x.length r q deg z ((w.solQ k'').coeff α) l)) =
      ∑ k'' : Fin x.length,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨k''.val, k''.isLt⟩ *
          f ((w.solQ k'').coeff α) l :=
    Finset.sum_congr rfl fun k'' _ ↦ by rw [hQ k'']
  have h2 : (∑ t : Fin w.len, ∑ p ∈ Finset.antidiagonal α,
      (MvPolynomial.eval₂ (evPS k') yV (mulStar μV
        (coeffV x.length r q deg z ((w.solK t).coeff p.1))
        (fun l' ↦ ∑ β ∈ (w.stepA t).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt)
              (ht := le_refl w.len) (le_of_lt t.isLt)) β = p.2 then
            coeffV x.length r q deg z ((w.stepA t).coeff β) l'
          else 0) l) -
      ∑ j : Fin (w.idx t).val,
        if p.2 = Finsupp.single (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
          yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
            MvPolynomial.eval₂ (evPS k') yV
              (coeffV x.length r q deg z ((w.solK t).coeff p.1) l)
        else 0)) =
      ∑ t : Fin w.len, ∑ p ∈ Finset.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l')) (f ((w.solK t).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA t).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt)
                (ht := le_refl w.len) (le_of_lt t.isLt)) β = p.2 then
              f ((w.stepA t).coeff β) l'
            else 0) l) -
        ∑ j : Fin (w.idx t).val,
          if p.2 = Finsupp.single (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
              f ((w.solK t).coeff p.1) l
          else 0) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    · rw [mulStar_apply]
      simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, μV_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hK' t p.1 i]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [apply_ite (MvPolynomial.eval₂ (evPS k') yV), MvPolynomial.eval₂_zero]
        split_ifs <;> simp [hA t β j]
    · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [hK t p.1]
  rw [h1, h2]

lemma eval_coeffV_eq {R : Type u} [CommRing R] [DecidableEq R] (d r q : ℕ)
    (deg : Fin q → ℕ) (z : Fin q → R) {k' : Type u} [Field k']
    (yV : DescVar r q deg → MvPowerSeries (Fin d) k') (r' : R) (l : Fin r) :
    MvPolynomial.eval₂ (evPS k') yV (coeffV d r q deg z r' l) =
      if r' = 0 then 0 else
      match lookupCoeff q z r' with
      | some m => yV (.zVar m l)
      | none => 0 := by
  by_cases hr0 : r' = 0
  · subst hr0
    simp [coeffV]
  · dsimp only [coeffV]
    rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim, ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim]
    cases lookupCoeff q z r' with
    | none => simp
    | some m => simp [zV]

private lemma coeff_eq_f_of_mem {R : Type u} [CommRing R] [DecidableEq R] (d r q : ℕ)
    (deg : Fin q → ℕ) (z : Fin q → R) {k' : Type u} [Field k']
    (yV : DescVar r q deg → MvPowerSeries (Fin d) k')
    (coords : R → Fin r → MvPowerSeries (Fin d) k')
    (hcoords_zero : coords 0 = 0)
    (r' : R) (l : Fin r) (hr' : r' = 0 ∨ ∃ m : Fin q, z m = r')
    (hz : ∀ m l', yV (.zVar m l') = coords (z m) l') :
    MvPolynomial.eval₂ (evPS k') yV (coeffV d r q deg z r' l) = coords r' l := by
  rw [eval_coeffV_eq]
  by_cases hr0 : r' = 0
  · subst hr0
    simp [hcoords_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim]
    obtain ⟨m₀, hm₀⟩ := hr'.resolve_left hr0
    cases hl : lookupCoeff q z r' with
    | none =>
      exfalso
      have hmem_l : m₀ ∈ (Finset.univ.filter fun m : Fin q ↦ z m = r').toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩)
      have hnil : (Finset.univ.filter fun m : Fin q ↦ z m = r').toList = [] :=
        List.head?_eq_none_iff.mp hl
      rw [hnil] at hmem_l
      simp at hmem_l
    | some m =>
      have hmem_l : m ∈ (Finset.univ.filter fun m : Fin q ↦ z m = r').toList :=
        List.mem_of_mem_head? hl
      have hm_z : z m = r' := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem_l)).2
      dsimp only
      rw [hz, hm_z]

private lemma eval_descEqList_aux {R : Type u} [CommRing R] [DecidableEq R]
    {k : Type u} [Field k] (x : List R) (w : ModWitness R x R)
    (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (c : MvPowerSeries (Fin x.length) k)
    (o : Fin r → MvPowerSeries (Fin x.length) k)
    (μ : Fin r → Fin r → Fin r → MvPowerSeries (Fin x.length) k)
    (pCoeff : (m : Fin q) → Fin (deg m) → MvPowerSeries (Fin x.length) k)
    (coords : R → Fin r → MvPowerSeries (Fin x.length) k)
    (yV : DescVar r q deg → MvPowerSeries (Fin x.length) k)
    (hyc : yV .cVar = c)
    (hyo : ∀ l, yV (.oVar l) = o l)
    (hyμ : ∀ i j l, yV (.muVar i j l) = μ i j l)
    (hyz : ∀ m l, yV (.zVar m l) = coords (z m) l)
    (hyp : ∀ m e, yV (.pVar m e) = pCoeff m e)
    (hK_spec : CoordAlgSpec (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l)))
    (hcoords_zero : coords 0 = 0)
    (hμ_comm : ∀ i j l, μ i j l = μ j i l)
    (hμ_assoc : ∀ i j k' m, ∑ l, μ i j l * μ l k' m = ∑ l, μ j k' l * μ i l m)
    (hμ_unit : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0)
    (hz_stepA : ∀ (t : Fin w.len) (α),
      (w.stepA t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepA t).coeff α)
    (hz_stepR : ∀ (t : Fin w.len) (j : Fin (w.idx t).val) (α),
      (w.stepR t j).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepR t j).coeff α)
    (hz_stepH : ∀ (t : Fin w.len) (s : Fin t.val) (α),
      (w.stepH t s).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepH t s).coeff α)
    (hz_solQ : ∀ (k' : Fin x.length) (α),
      (w.solQ k').coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solQ k').coeff α)
    (hz_solK : ∀ (t : Fin w.len) (α),
      (w.solK t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solK t).coeff α)
    (hPz_int : ∀ m : Fin q, ∀ l : Fin r,
      algebraMap (MvPowerSeries (Fin x.length) k)
        (FractionRing (MvPowerSeries (Fin x.length) k))
        (powStar o μ (coords (z m)) (deg m) l +
          ∑ e : Fin (deg m), pCoeff m e * c ^ (2 * (deg m - e.val)) *
            powStar o μ (coords (z m)) e.val l) = 0) :
    let _ := coordAlgCommRing hK_spec
    let _ := coordAlgAlgebra hK_spec
    ∀ (repR : R →+* CoordAlg (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l))),
      (∀ y : R, repR y = ⟨fun l' ↦ algebraMap _ _ (coords y l') / algebraMap _ _ c⟩) →
      (∀ k'' : Fin x.length,
        algebraMap (FractionRing (MvPowerSeries (Fin x.length) k)) _
          (algebraMap (MvPowerSeries (Fin x.length) k)
            (FractionRing (MvPowerSeries (Fin x.length) k))
            (MvPowerSeries.X ⟨k''.val, k''.isLt⟩)) = repR x[k'']) →
      ∀ P ∈ descEqList x w r q deg z, MvPolynomial.eval₂ (evPS k) yV P = 0 := by
  extract_lets instCR instAlg
  intro repR hrep_fun hrepR_X P hmem_P
  let A := MvPowerSeries (Fin x.length) k
  let K := FractionRing A
  let toK : A →+* K := algebraMap A K
  have hcoeff_of : ∀ r' l, (r' = 0 ∨ ∃ m : Fin q, z m = r') →
      MvPolynomial.eval₂ (evPS k) yV (coeffV x.length r q deg z r' l) = coords r' l :=
    fun r' l hr' ↦ coeff_eq_f_of_mem x.length r q deg z yV coords hcoords_zero r' l hr' hyz
  simp only [descEqList, List.mem_append] at hmem_P
  rcases hmem_P with (((((hComm | hAssoc) | hUnit) | hInt) | hStep) | hSol)
  · obtain ⟨⟨j₁, j₂, l⟩, _, rfl⟩ := List.mem_map.mp hComm
    dsimp only [μV]
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hyμ, hyμ]
    exact sub_eq_zero.mpr (hμ_comm j₁ j₂ l)
  · obtain ⟨⟨j₁, j₂, j₃, m⟩, _, rfl⟩ := List.mem_map.mp hAssoc
    dsimp only [μV]
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, hyμ]
    exact sub_eq_zero.mpr (hμ_assoc j₁ j₂ j₃ m)
  · obtain ⟨⟨j, l⟩, _, rfl⟩ := List.mem_map.mp hUnit
    dsimp only [oV, μV, cV]
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      apply_ite (MvPolynomial.eval₂ (evPS k) yV), MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_zero, MvPolynomial.eval₂_X, hyo, hyμ, hyc]
    exact sub_eq_zero.mpr (hμ_unit j l)
  · obtain ⟨⟨m, l⟩, _, rfl⟩ := List.mem_map.mp hInt
    have hpow : ∀ (e : ℕ) (l' : Fin r),
        MvPolynomial.eval₂ (evPS k) yV (powStar oV μV (zV m) e l') =
          powStar o μ (coords (z m)) e l' := by
      intro e
      induction e with
      | zero => intro l'; simp [powStar_zero, oV_def, hyo]
      | succ e ih =>
        intro l'
        rw [powStar_succ, mulStar_apply]
        rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ih i]
        simp [zV_def, μV_def, hyz, hyμ]
    dsimp only [pV, cV]
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hyp, hyc, hpow]
    apply IsFractionRing.injective A K
    rw [map_zero]
    exact hPz_int m l
  · obtain ⟨t, _, hstep_flat⟩ := List.mem_flatMap.mp hStep
    obtain ⟨α, _, hstep_ofFn⟩ := List.mem_flatMap.mp hstep_flat
    obtain ⟨l, _, rfl⟩ := List.mem_ofFn.mp hstep_ofFn
    have hev := eval_stepEqPoly x w r q deg z yV coords t α l
      (hcoeff_of _ l (hz_stepA t α))
      (fun j ↦ hcoeff_of _ l (hz_stepR t j α))
      (fun s p₁ ↦ hcoeff_of _ l (hz_stepH t s p₁))
      (fun s p₁ l' ↦ hcoeff_of _ l' (hz_stepH t s p₁))
      (fun s β l' ↦ hcoeff_of _ l' (hz_stepA ⟨s.val, lt_trans s.isLt t.isLt⟩ β))
    apply IsFractionRing.injective A K
    rw [map_zero, hev]
    simp only [hyc, hyμ]
    exact stepEq_coordAlg_eq_zero w toK hK_spec
      (fun k'' ↦ MvPowerSeries.X ⟨k''.val, k''.isLt⟩) coords hcoords_zero t α l
      repR hrep_fun hrepR_X
  · obtain ⟨α, _, hsol_ofFn⟩ := List.mem_flatMap.mp hSol
    obtain ⟨l, _, rfl⟩ := List.mem_ofFn.mp hsol_ofFn
    have hev := eval_solEqPoly x w r q deg z yV coords α l
      (fun k'' ↦ hcoeff_of _ l (hz_solQ k'' α))
      (fun t p₁ ↦ hcoeff_of _ l (hz_solK t p₁))
      (fun t p₁ l' ↦ hcoeff_of _ l' (hz_solK t p₁))
      (fun t β l' ↦ hcoeff_of _ l' (hz_stepA t β))
    apply IsFractionRing.injective A K
    rw [map_zero, hev]
    simp only [hyc, hyo, hyμ]
    exact solEq_coordAlg_eq_zero w toK hK_spec
      (fun k'' ↦ MvPowerSeries.X ⟨k''.val, k''.isLt⟩) coords hcoords_zero α l
      repR hrep_fun hrepR_X

lemma eval_descEqList_eq_zero {R : Type u} [CommRing R] [DecidableEq R]
    {k : Type u} [Field k] (x : List R) (w : ModWitness R x R)
    (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (c : MvPowerSeries (Fin x.length) k)
    (o : Fin r → MvPowerSeries (Fin x.length) k)
    (μ : Fin r → Fin r → Fin r → MvPowerSeries (Fin x.length) k)
    (hK_spec : CoordAlgSpec (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l)))
    (coords : R → Fin r → MvPowerSeries (Fin x.length) k)
    (hcoords_zero : coords 0 = 0)
    (hμ_comm : ∀ i j l, μ i j l = μ j i l)
    (hμ_assoc : ∀ i j k' m, ∑ l, μ i j l * μ l k' m = ∑ l, μ j k' l * μ i l m)
    (hμ_unit : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0)
    (hz_stepA : ∀ (t : Fin w.len) (α),
      (w.stepA t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepA t).coeff α)
    (hz_stepR : ∀ (t : Fin w.len) (j : Fin (w.idx t).val) (α),
      (w.stepR t j).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepR t j).coeff α)
    (hz_stepH : ∀ (t : Fin w.len) (s : Fin t.val) (α),
      (w.stepH t s).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepH t s).coeff α)
    (hz_solQ : ∀ (k' : Fin x.length) (α),
      (w.solQ k').coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solQ k').coeff α)
    (hz_solK : ∀ (t : Fin w.len) (α),
      (w.solK t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solK t).coeff α)
    (pCoeff : (m : Fin q) → Fin (deg m) → MvPowerSeries (Fin x.length) k)
    (hPz_int : ∀ m : Fin q, ∀ l : Fin r,
      algebraMap (MvPowerSeries (Fin x.length) k)
        (FractionRing (MvPowerSeries (Fin x.length) k))
        (powStar o μ (coords (z m)) (deg m) l +
          ∑ e : Fin (deg m), pCoeff m e * c ^ (2 * (deg m - e.val)) *
            powStar o μ (coords (z m)) e.val l) = 0) :
    let _ := coordAlgCommRing hK_spec
    let _ := coordAlgAlgebra hK_spec
    let yV : DescVar r q deg → MvPowerSeries (Fin x.length) k := fun
      | .cVar => c
      | .oVar l => o l
      | .muVar i j l => μ i j l
      | .zVar m l => coords (z m) l
      | .pVar m e => pCoeff m e
    ∀ (repR : R →+* CoordAlg (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l))),
      (∀ y : R, repR y = ⟨fun l' ↦ algebraMap _ _ (coords y l') / algebraMap _ _ c⟩) →
      (∀ k'' : Fin x.length,
        algebraMap (FractionRing (MvPowerSeries (Fin x.length) k)) _
          (algebraMap (MvPowerSeries (Fin x.length) k)
            (FractionRing (MvPowerSeries (Fin x.length) k))
            (MvPowerSeries.X ⟨k''.val, k''.isLt⟩)) = repR x[k'']) →
      ∀ P ∈ descEqList x w r q deg z, MvPolynomial.eval₂ (evPS k) yV P = 0 := by
  extract_lets instCR instAlg yV
  intro repR hrep_fun hrepR_X P hmem_P
  exact eval_descEqList_aux x w r q deg z c o μ pCoeff coords yV rfl (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hK_spec hcoords_zero hμ_comm hμ_assoc
    hμ_unit hz_stepA hz_stepR hz_stepH hz_solQ hz_solK hPz_int repR hrep_fun hrepR_X P hmem_P

lemma mapPolyCoeff_map {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {σ : Type*} (φ : R₂ →+* R₃) (f : R₁ → R₂) (_ : f 0 = 0)
    (P : MvPolynomial σ R₁) :
    MvPolynomial.map φ (mapPolyCoeff f P) = mapPolyCoeff (fun a ↦ φ (f a)) P := by
  classical
  rw [mapPolyCoeff_eq_sum, mapPolyCoeff_eq_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.map_monomial]

lemma buildModWitnessOfQuot {R A M E B : Type u}
    [CommRing R] [CommRing A] [CommRing M] [CommRing E] [CommRing B]
    {x : List R} (w : ModWitness R x R)
    (toM : A →+* M) (toB : A →+* B) (toE : A →+* E)
    (ι_M : M →+* E) (hinj_ME : Function.Injective ι_M)
    (halg_ME : ∀ a, ι_M (toM a) = toE a)
    (qB : M →+* B) (halg_MB : ∀ a, qB (toM a) = toB a)
    (x_A : Fin x.length → A)
    (rep_M : R → M) (rep_E : R → E)
    (hrep_ME : ∀ r', ι_M (rep_M r') = rep_E r')
    (hstep_E : ∀ t : Fin w.len,
      MvPolynomial.C (toE (x_A (w.idx t))) * mapPolyCoeff rep_E (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (toE (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
            mapPolyCoeff rep_E (w.stepR t j) =
      ∑ s : Fin t.val,
        mapPolyCoeff rep_E (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff rep_E (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (toE (x_A ⟨j.val,
                lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩))
    (hsol_E :
      (1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E) -
        ∑ k'' : Fin x.length, MvPolynomial.C (toE (x_A k'')) * mapPolyCoeff rep_E (w.solQ k'') =
      ∑ t : Fin w.len,
        mapPolyCoeff rep_E (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff rep_E (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (toE (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)) :
    Nonempty (ModWitness B (List.ofFn fun i : Fin x.length ↦ toB (x_A i)) B) := by
  let x_B := List.ofFn fun i : Fin x.length ↦ toB (x_A i)
  have hxB_len : x_B.length = x.length := List.length_ofFn
  let idx_B : Fin w.len → Fin x_B.length :=
    fun t ↦ ⟨(w.idx t).val, Nat.lt_of_lt_of_eq (w.idx t).isLt hxB_len.symm⟩
  let rep_B : R → B := fun r' ↦ qB (rep_M r')
  have hmap_ME : ∀ {σ : Type} (P : MvPolynomial σ R),
      MvPolynomial.map ι_M (mapPolyCoeff rep_M P) = mapPolyCoeff rep_E P := by
    intro σ P
    rw [mapPolyCoeff_eq_sum, mapPolyCoeff_eq_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.map_monomial, hrep_ME]
  have hmap_MB : ∀ {σ : Type} (P : MvPolynomial σ R),
      MvPolynomial.map qB (mapPolyCoeff rep_M P) = mapPolyCoeff rep_B P := by
    intro σ P
    rw [mapPolyCoeff_eq_sum, mapPolyCoeff_eq_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.map_monomial]
  change Nonempty (ModWitness B x_B B)
  refine ⟨
    { len := w.len
      idx := idx_B
      stepA := fun t ↦ mapPolyCoeff rep_B (w.stepA t)
      stepR := fun t j ↦ mapPolyCoeff rep_B (w.stepR t j)
      stepH := fun t s ↦ mapPolyCoeff rep_B (w.stepH t s)
      stepEq := fun t ↦ by
        have hM :
            MvPolynomial.C (toM (x_A (w.idx t))) * mapPolyCoeff rep_M (w.stepA t) -
              ∑ j : Fin (w.idx t).val,
                MvPolynomial.C (toM (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                  mapPolyCoeff rep_M (w.stepR t j) =
            ∑ s : Fin t.val,
              mapPolyCoeff rep_M (w.stepH t s) *
                (MvPolynomial.rename
                    (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                      (ht := le_of_lt t.isLt) (le_of_lt s.isLt))
                    (mapPolyCoeff rep_M (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
                  ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
                    MvPolynomial.C (toM (x_A ⟨j.val,
                      lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                      MvPolynomial.X ⟨s, j⟩) := by
          apply MvPolynomial.map_injective ι_M hinj_ME
          simp only [map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_rename,
            MvPolynomial.map_X, halg_ME, hmap_ME]
          exact hstep_E t
        have hB := congrArg (MvPolynomial.map qB) hM
        simp only [map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_rename,
          MvPolynomial.map_X, halg_MB, hmap_MB] at hB
        simp only [Algebra.algebraMap_self, RingHom.id_apply, List.get_eq_getElem,
          Fin.getElem_fin]
        dsimp only [x_B, idx_B]
        simp only [List.getElem_ofFn]
        exact hB
      solQ := fun k'' ↦
        mapPolyCoeff rep_B (w.solQ ⟨k''.val, Nat.lt_of_lt_of_eq k''.isLt hxB_len⟩)
      solK := fun t ↦ mapPolyCoeff rep_B (w.solK t)
      solEq := by
        have hM :
            (1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) M) -
              ∑ k'' : Fin x.length,
                MvPolynomial.C (toM (x_A k'')) * mapPolyCoeff rep_M (w.solQ k'') =
            ∑ t : Fin w.len,
              mapPolyCoeff rep_M (w.solK t) *
                (MvPolynomial.rename
                    (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                      (le_of_lt t.isLt))
                    (mapPolyCoeff rep_M (w.stepA t)) -
                  ∑ j : Fin (w.idx t).val,
                    MvPolynomial.C (toM (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                      MvPolynomial.X ⟨t, j⟩) := by
          apply MvPolynomial.map_injective ι_M hinj_ME
          simp only [map_sub, map_one, map_sum, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_rename, MvPolynomial.map_X, halg_ME, hmap_ME]
          exact hsol_E
        have hB := congrArg (MvPolynomial.map qB) hM
        simp only [map_sub, map_one, map_sum, map_mul, MvPolynomial.map_C,
          MvPolynomial.map_rename, MvPolynomial.map_X, halg_MB, hmap_MB] at hB
        have hL' :
            (∑ k'' : Fin x.length,
              MvPolynomial.C (toB (x_A k'')) * mapPolyCoeff rep_B (w.solQ k'')) =
            ∑ i : Fin x_B.length,
              MvPolynomial.C (toB (x_A ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hxB_len⟩)) *
                mapPolyCoeff rep_B (w.solQ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hxB_len⟩) := by
          rw [← (Fin.castOrderIso hxB_len).symm.sum_comp]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hL'] at hB
        simp only [Algebra.algebraMap_self, RingHom.id_apply, List.get_eq_getElem,
          Fin.getElem_fin]
        dsimp only [x_B, idx_B]
        simp only [List.getElem_ofFn]
        exact hB }⟩

end EquicharZeroBcm

end BigCohenMacaulay
