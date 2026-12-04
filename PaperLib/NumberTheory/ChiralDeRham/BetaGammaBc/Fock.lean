module

public import PaperLib.NumberTheory.ChiralDeRham.BetaGammaBc.Pairing

import PaperLib.Data.Finset.KoszulSign

/-!
# Canonical Affine Chiral de Rham Fock Realization and Weight-Zero Slice

This module constructs the canonical bosonic–fermionic Fock space realization of a `βγ`–`bc` ghost
pairing over an arbitrary commutative ring `R` and identifies its conformal-weight-`0` slice with
the classical polynomial-exterior algebraic de Rham basis:
1. **Fock space and vacuum**: `ChiralFockBasis ι`, `ChiralFockSpace ι R`, `chiralFockVacuum ι R`,
   nontriviality `instNontrivialChiralFockSpace`, and negative zero-tuple witness
   `not_isBetaGammaBcPairing_zero_fock`.
2. **Canonical bosonic and fermionic ghost fields**: Weyl bosonic fields `fockFieldA`, `fockFieldB`
   and Koszul-signed Grassmann fermionic fields `fockFieldPhi`, `fockFieldPsi` built via
   `Finset.koszulSign`, satisfying `instIsBetaGammaBcPairingFock` for `[LinearOrder ι]`.
3. **Conformal weight-zero subspace and algebraic de Rham isomorphism**: `fockOscWeight`,
   `fockBasisWeight`, `fockZeroModeEmb`, `fockBasisWeightZeroEquiv`, `chiralFockWeightZero`, and
   the canonical `R`-linear equivalence `chiralFockWeightZeroEquiv`.

## Main declarations

- `VertexOperator.ChiralFockBasis`, `VertexOperator.ChiralFockSpace`,
  `VertexOperator.chiralFockVacuum`, `VertexOperator.instNontrivialChiralFockSpace`,
  `VertexOperator.not_isBetaGammaBcPairing_zero_fock`: affine chiral de Rham Fock space and vacuum.
- `VertexOperator.fockFieldA`, `VertexOperator.fockFieldB`, `VertexOperator.fockFieldPhi`,
  `VertexOperator.fockFieldPsi`, `VertexOperator.instIsBetaGammaBcPairingFock`: canonical Fock
  realization of `IsBetaGammaBcPairing`.
- `VertexOperator.fockOscWeight`, `VertexOperator.fockBasisWeight`,
  `VertexOperator.chiralFockWeightZero`, `VertexOperator.fockZeroModeEmb`,
  `VertexOperator.fockBasisWeightZeroEquiv`, `VertexOperator.chiralFockWeightZeroEquiv`: conformal
  weight-zero algebraic de Rham isomorphism.
-/

@[expose] public section

noncomputable section

open Finset
open scoped VertexOperator

namespace VertexOperator

/-! ### Canonical affine chiral de Rham Fock space and fields -/

/-- Basis index type of the canonical affine chiral de Rham Fock space over coordinate index type
`ι`: pairs `(μ, S)` of a finitely supported bosonic multi-index `μ : (ι × (ℕ ⊕ ℕ)) →₀ ℕ` and a
finite fermionic subset `S : Finset (ι × (ℕ ⊕ ℕ))`. -/
abbrev ChiralFockBasis (ι : Type*) := ((ι × (ℕ ⊕ ℕ)) →₀ ℕ) × Finset (ι × (ℕ ⊕ ℕ))

/-- Canonical affine chiral de Rham Fock space `ChiralFockBasis ι →₀ R` over a semiring `R`. -/
abbrev ChiralFockSpace (ι R : Type*) [Semiring R] := ChiralFockBasis ι →₀ R

/-- The vacuum state `|0⟩ = Finsupp.single (0, ∅) 1` in `ChiralFockSpace ι R`. -/
def chiralFockVacuum (ι R : Type*) [Semiring R] : ChiralFockSpace ι R := Finsupp.single (0, ∅) 1

/-- Definitional unfolding of `VertexOperator.chiralFockVacuum`. -/
theorem chiralFockVacuum_def (ι R : Type*) [Semiring R] :
    chiralFockVacuum ι R = Finsupp.single (0, ∅) 1 := rfl

/-- Over any nontrivial semiring `R`, the vacuum vector `chiralFockVacuum ι R` is nonzero. -/
theorem chiralFockVacuum_ne_zero (ι R : Type*) [Semiring R] [Nontrivial R] :
    chiralFockVacuum ι R ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero

/-- `ChiralFockSpace ι R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivialChiralFockSpace (ι R : Type*) [Semiring R] [Nontrivial R] :
    Nontrivial (ChiralFockSpace ι R) :=
  ⟨⟨chiralFockVacuum ι R, 0, chiralFockVacuum_ne_zero ι R⟩⟩

/-- Negative witness on `ChiralFockSpace ι R`: over any nontrivial commutative ring `R` and
nonempty index type `ι`, the zero field tuple fails `IsBetaGammaBcPairing`. -/
theorem not_isBetaGammaBcPairing_zero_fock (ι R : Type*) [CommRing R] [Nontrivial R]
    [Nonempty ι] :
    ¬ IsBetaGammaBcPairing (0 : ι → VertexOperator R (ChiralFockSpace ι R)) 0 0 0 :=
  not_isBetaGammaBcPairing_zero

private def fockOscKey {ι : Type*} (u : ι × (ℕ ⊕ ℕ)) : Lex (ι × Lex (Bool × ℕ)) :=
  toLex (u.1, toLex (match u.2 with | Sum.inl m => (false, m) | Sum.inr k => (true, k)))

private theorem fockOscKey_injective (ι : Type*) : Function.Injective (fockOscKey (ι := ι)) := by
  rintro ⟨i, m | k⟩ ⟨j, m' | k'⟩ h <;>
    simp only [fockOscKey, toLex_inj, Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq,
      and_false, false_and] at h
  · exact Prod.ext h.1 (congrArg Sum.inl h.2.2)
  · exact Prod.ext h.1 (congrArg Sum.inr h.2.2)

private def fockOscKeyEmb (ι : Type*) : ι × (ℕ ⊕ ℕ) ↪ Lex (ι × Lex (Bool × ℕ)) :=
  ⟨fockOscKey, fockOscKey_injective ι⟩

private def oscNat {ι : Type*} : ι × (ℕ ⊕ ℕ) → ℕ
  | (_, Sum.inl m) => m
  | (_, Sum.inr k) => k

private def fockBasisBound {ι : Type*} (x : ChiralFockBasis ι) : ℕ :=
  max (x.1.support.sup oscNat) (x.2.sup oscNat) + 1

section FockPlain
variable (ι R : Type*) [CommRing R]

private theorem fockEnd_ext {F G : Module.End R (ChiralFockSpace ι R)}
    (h : ∀ x : ChiralFockBasis ι, F (Finsupp.single x 1) = G (Finsupp.single x 1)) : F = G :=
  Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (h x)

private theorem end_comm_swap {x y : Module.End R (ChiralFockSpace ι R)}
    (h : x * y - y * x = 0) : y * x - x * y = 0 :=
  LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h v
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at hv ⊢
    exact hv.symm

private theorem end_comm_neg_left {x y : Module.End R (ChiralFockSpace ι R)}
    (h : x * y - y * x = 0) : (-x) * y - y * (-x) = 0 :=
  LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.zero_apply,
      mul_apply_eq_comp, map_neg, sub_neg_eq_add] at hv ⊢
    rw [sub_eq_zero.mp hv, neg_add_cancel]

private theorem end_comm_neg_right {x y : Module.End R (ChiralFockSpace ι R)}
    (h : x * y - y * x = 0) : x * (-y) - (-y) * x = 0 :=
  end_comm_swap ι R (end_comm_neg_left ι R (end_comm_swap ι R h))

private theorem end_comm_neg_neg {x y : Module.End R (ChiralFockSpace ι R)}
    (h : x * y - y * x = 0) : (-x) * (-y) - (-y) * (-x) = 0 :=
  end_comm_neg_left ι R (end_comm_neg_right ι R h)

private theorem end_comm_neg_right_eq {x y z : Module.End R (ChiralFockSpace ι R)}
    (h : y * x - x * y = z) : x * (-y) - (-y) * x = z := LinearMap.ext fun v ↦ by
  simpa [mul_apply_eq_comp, sub_neg_eq_add, add_comm, sub_eq_add_neg] using LinearMap.congr_fun h v

private def fockBosonCreate (u : ι × (ℕ ⊕ ℕ)) : Module.End R (ChiralFockSpace ι R) :=
  Finsupp.linearCombination R fun x : ChiralFockBasis ι ↦
    Finsupp.single (x.1 + Finsupp.single u 1, x.2) (1 : R)

private def fockBosonAnnihilate (u : ι × (ℕ ⊕ ℕ)) : Module.End R (ChiralFockSpace ι R) :=
  Finsupp.linearCombination R fun x : ChiralFockBasis ι ↦
    Finsupp.single (x.1 - Finsupp.single u 1, x.2) (x.1 u : R)

private theorem fockBosonCreate_single (u : ι × (ℕ ⊕ ℕ))
    (μ : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) (S : Finset (ι × (ℕ ⊕ ℕ))) (r : R) :
    fockBosonCreate ι R u (Finsupp.single (μ, S) r) =
      Finsupp.single (μ + Finsupp.single u 1, S) r := by simp [fockBosonCreate, Finsupp.smul_single]

private theorem fockBosonAnnihilate_single (u : ι × (ℕ ⊕ ℕ))
    (μ : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) (S : Finset (ι × (ℕ ⊕ ℕ))) (r : R) :
    fockBosonAnnihilate ι R u (Finsupp.single (μ, S) r) =
      Finsupp.single (μ - Finsupp.single u 1, S) (r * (μ u : R)) := by
  simp [fockBosonAnnihilate, Finsupp.smul_single]

private theorem comm_fockBosonCreate (u v : ι × (ℕ ⊕ ℕ)) :
    fockBosonCreate ι R u * fockBosonCreate ι R v -
      fockBosonCreate ι R v * fockBosonCreate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨μ, S⟩ ↦ by
    simp [mul_apply_eq_comp, fockBosonCreate_single, add_right_comm]

private theorem comm_fockBosonAnnihilate (u v : ι × (ℕ ⊕ ℕ)) :
    fockBosonAnnihilate ι R u * fockBosonAnnihilate ι R v -
      fockBosonAnnihilate ι R v * fockBosonAnnihilate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨μ, S⟩ ↦ by
    classical
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      fockBosonAnnihilate_single, one_mul, tsub_tsub, add_comm (Finsupp.single v 1)]
    by_cases huv : u = v
    · subst huv; exact sub_self _
    · have h1 : (μ - Finsupp.single v 1 : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) u = μ u := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne huv, Nat.sub_zero]
      have h2 : (μ - Finsupp.single u 1 : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) v = μ v := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm huv), Nat.sub_zero]
      rw [h1, h2, mul_comm, sub_self]

private theorem comm_fockBosonAnnihilate_create [DecidableEq ι] (u v : ι × (ℕ ⊕ ℕ)) :
    fockBosonAnnihilate ι R u * fockBosonCreate ι R v -
      fockBosonCreate ι R v * fockBosonAnnihilate ι R u = if u = v then 1 else 0 :=
  fockEnd_ext ι R fun ⟨μ, S⟩ ↦ by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, fockBosonCreate_single,
      fockBosonAnnihilate_single, one_mul]
    by_cases huv : u = v
    · subst huv
      have hadd_sub : μ + Finsupp.single u 1 - Finsupp.single u 1 = μ := Finsupp.ext fun w ↦ by
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
      rw [ite_eq_left rfl, one_apply_eq_self, hadd_sub, Finsupp.add_apply, Finsupp.single_eq_same,
        Nat.cast_add, Nat.cast_one]
      rcases Nat.eq_zero_or_pos (μ u) with h0 | hpos
      · simp [h0]
      · have hsub_add : μ - Finsupp.single u 1 + Finsupp.single u 1 = μ := Finsupp.ext fun w ↦ by
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hw; · subst hw; omega
          · omega
        rw [hsub_add, ← Finsupp.single_sub, add_sub_cancel_left]
    · rw [ite_eq_right huv, LinearMap.zero_apply, Finsupp.add_apply,
        Finsupp.single_eq_of_ne huv, add_zero]
      rcases Nat.eq_zero_or_pos (μ u) with h0 | hpos
      · simp [h0]
      · have hcomm : μ + Finsupp.single v 1 - Finsupp.single u 1 =
            μ - Finsupp.single u 1 + Finsupp.single v 1 := Finsupp.ext fun w ↦ by
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hvw : v = w <;> by_cases huw : u = w
          · exact absurd (huw.trans hvw.symm) huv
          · simp [hvw, huw]
          · subst huw; simp only [hvw, ↓reduceIte]; omega
          · simp [hvw, huw]
        rw [hcomm, sub_self]

private theorem fockBosonAnnihilate_eq_zero_of_bound (v : ChiralFockSpace ι R)
    {u : ι × (ℕ ⊕ ℕ)} (hu : v.support.sup fockBasisBound ≤ oscNat u) :
    fockBosonAnnihilate ι R u v = 0 := by
  rw [← v.sum_single, Finsupp.sum, map_sum]
  refine sum_eq_zero fun ⟨μ, S⟩ hx ↦ ?_
  have hbx : fockBasisBound (μ, S) ≤ oscNat u := le_trans (le_sup hx) hu
  have hnot : μ u = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ by
    have := le_sup (f := oscNat) hm; simp only [fockBasisBound] at hbx; omega
  simp [fockBosonAnnihilate_single, hnot]

private theorem bddBelow_of_annihilate_bound (ann cre : ℕ → Module.End R (ChiralFockSpace ι R))
    (v : ChiralFockSpace ι R) (hann : ∀ m : ℕ, v.support.sup fockBasisBound ≤ m → ann m v = 0) :
    BddBelow (Function.support fun k : ℤ ↦
      (if 0 ≤ -k - 1 then ann (-k - 1).toNat else cre k.toNat) v) := by
  refine ⟨-((v.support.sup fockBasisBound : ℕ) : ℤ) - 1, fun k hk ↦ ?_⟩
  by_contra! hlt
  exact hk (by dsimp only; rw [ite_eq_left (by omega)]; exact hann _ (by omega))

private theorem ncoeff_of_coeff_ann_cre (ann cre : ℕ → Module.End R (ChiralFockSpace ι R))
    (hbdd : ∀ v, BddBelow (Function.support fun k : ℤ ↦
      (if 0 ≤ -k - 1 then ann (-k - 1).toNat else cre k.toNat) v)) (n : ℤ) :
    (of_coeff (fun k ↦ if 0 ≤ -k - 1 then ann (-k - 1).toNat else cre k.toNat) hbdd)[[n]] =
      if 0 ≤ n then ann n.toNat else cre (-n - 1).toNat := by
  rw [ncoeff_of_coeff]
  rcases le_or_gt 0 n with hn | hn
  · rw [ite_eq_left (by omega), ite_eq_left hn, show -(-n - 1) - 1 = n by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (not_le.mpr hn)]

/-- Canonical bosonic momentum field `a_i(z)` on `ChiralFockSpace ι R`. -/
@[no_expose] def fockFieldA (i : ι) : VertexOperator R (ChiralFockSpace ι R) :=
  of_coeff
    (fun k ↦ if 0 ≤ -k - 1 then fockBosonAnnihilate ι R (i, Sum.inl (-k - 1).toNat)
      else fockBosonCreate ι R (i, Sum.inr k.toNat))
    fun v ↦ bddBelow_of_annihilate_bound ι R
      (fun m ↦ fockBosonAnnihilate ι R (i, Sum.inl m))
      (fun m ↦ fockBosonCreate ι R (i, Sum.inr m)) v
      fun m hm ↦ fockBosonAnnihilate_eq_zero_of_bound ι R (u := (i, Sum.inl m)) v hm

/-- Canonical bosonic coordinate field `b^i(z)` on `ChiralFockSpace ι R`. -/
@[no_expose] def fockFieldB (i : ι) : VertexOperator R (ChiralFockSpace ι R) :=
  of_coeff
    (fun k ↦ if 0 ≤ -k - 1 then -fockBosonAnnihilate ι R (i, Sum.inr (-k - 1).toNat)
      else fockBosonCreate ι R (i, Sum.inl k.toNat))
    fun v ↦ bddBelow_of_annihilate_bound ι R
      (fun m ↦ -fockBosonAnnihilate ι R (i, Sum.inr m))
      (fun m ↦ fockBosonCreate ι R (i, Sum.inl m)) v
      fun m hm ↦ by simp [fockBosonAnnihilate_eq_zero_of_bound ι R (u := (i, Sum.inr m)) v hm]

private theorem ncoeff_fockFieldA (i : ι) (n : ℤ) :
    (fockFieldA ι R i)[[n]] =
      if 0 ≤ n then fockBosonAnnihilate ι R (i, Sum.inl n.toNat)
      else fockBosonCreate ι R (i, Sum.inr (-n - 1).toNat) :=
  ncoeff_of_coeff_ann_cre ι R (fun m ↦ fockBosonAnnihilate ι R (i, Sum.inl m))
    (fun m ↦ fockBosonCreate ι R (i, Sum.inr m)) _ n

private theorem ncoeff_fockFieldB (i : ι) (n : ℤ) :
    (fockFieldB ι R i)[[n]] =
      if 0 ≤ n then -fockBosonAnnihilate ι R (i, Sum.inr n.toNat)
      else fockBosonCreate ι R (i, Sum.inl (-n - 1).toNat) :=
  ncoeff_of_coeff_ann_cre ι R (fun m ↦ -fockBosonAnnihilate ι R (i, Sum.inr m))
    (fun m ↦ fockBosonCreate ι R (i, Sum.inl m)) _ n

/-- Action of the `n`-th mode of `fockFieldA ι R i` on a single basis vector
`Finsupp.single (μ, S) r`. -/
@[simp, grind =] theorem ncoeff_fockFieldA_single (i : ι) (n : ℤ)
    (μ : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) (S : Finset (ι × (ℕ ⊕ ℕ))) (r : R) :
    ((fockFieldA ι R i)[[n]]) (Finsupp.single (μ, S) r) =
      if 0 ≤ n then
        Finsupp.single (μ - Finsupp.single (i, Sum.inl n.toNat) 1, S)
          (r * (μ (i, Sum.inl n.toNat) : R))
      else
        Finsupp.single (μ + Finsupp.single (i, Sum.inr (-n - 1).toNat) 1, S) r := by
  rw [ncoeff_fockFieldA]; split_ifs <;> simp [fockBosonAnnihilate_single, fockBosonCreate_single]

/-- Action of the `n`-th mode of `fockFieldB ι R i` on a single basis vector
`Finsupp.single (μ, S) r`. -/
@[simp, grind =] theorem ncoeff_fockFieldB_single (i : ι) (n : ℤ)
    (μ : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) (S : Finset (ι × (ℕ ⊕ ℕ))) (r : R) :
    ((fockFieldB ι R i)[[n]]) (Finsupp.single (μ, S) r) =
      if 0 ≤ n then
        -Finsupp.single (μ - Finsupp.single (i, Sum.inr n.toNat) 1, S)
          (r * (μ (i, Sum.inr n.toNat) : R))
      else
        Finsupp.single (μ + Finsupp.single (i, Sum.inl (-n - 1).toNat) 1, S) r := by
  rw [ncoeff_fockFieldB]; split_ifs <;> simp [fockBosonAnnihilate_single, fockBosonCreate_single]

end FockPlain

section FockRealization
variable (ι R : Type*) [LinearOrder ι] [CommRing R]

private def fockKoszulSign (u : ι × (ℕ ⊕ ℕ)) (S : Finset (ι × (ℕ ⊕ ℕ))) : R :=
  (S.map (fockOscKeyEmb ι)).koszulSign (fockOscKeyEmb ι u)

private theorem fockKoszulSign_mul_self (u : ι × (ℕ ⊕ ℕ)) (S : Finset (ι × (ℕ ⊕ ℕ))) :
    fockKoszulSign ι R u S * fockKoszulSign ι R u S = 1 := Finset.koszulSign_mul_self _ _

private theorem fockKoszulSign_insert_self (u : ι × (ℕ ⊕ ℕ)) (S : Finset (ι × (ℕ ⊕ ℕ))) :
    fockKoszulSign ι R u (insert u S) = fockKoszulSign ι R u S := by
  simpa only [fockKoszulSign, Finset.map_insert] using
    Finset.koszulSign_insert_self (S.map (fockOscKeyEmb ι)) (fockOscKeyEmb ι u)

private theorem fockKoszulSign_erase_self (u : ι × (ℕ ⊕ ℕ)) (S : Finset (ι × (ℕ ⊕ ℕ))) :
    fockKoszulSign ι R u (S.erase u) = fockKoszulSign ι R u S := by
  simpa only [fockKoszulSign, Finset.map_erase] using
    Finset.koszulSign_erase_self (S.map (fockOscKeyEmb ι)) (fockOscKeyEmb ι u)

private theorem fockKoszulSign_anticomm {S : Finset (ι × (ℕ ⊕ ℕ))} {u v : ι × (ℕ ⊕ ℕ)}
    (hu : u ∉ S) (hv : v ∈ S) :
    fockKoszulSign ι R u S * fockKoszulSign ι R v (insert u S) +
      fockKoszulSign ι R v S * fockKoszulSign ι R u (S.erase v) = 0 := by
  simpa only [fockKoszulSign, Finset.map_insert, Finset.map_erase] using
    Finset.koszulSign_anticomm (R := R)
      ((Finset.mem_map' _).not.mpr hu) ((Finset.mem_map' _).mpr hv)

private theorem fockKoszulSign_insert_insert_anticomm {S : Finset (ι × (ℕ ⊕ ℕ))}
    {u v : ι × (ℕ ⊕ ℕ)} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    fockKoszulSign ι R u S * fockKoszulSign ι R v (insert u S) +
      fockKoszulSign ι R v S * fockKoszulSign ι R u (insert v S) = 0 := by
  simpa only [fockKoszulSign, Finset.map_insert] using
    Finset.koszulSign_insert_insert_anticomm (R := R)
      ((Finset.mem_map' _).not.mpr hu) ((Finset.mem_map' _).not.mpr hv)
      ((fockOscKeyEmb ι).injective.ne huv)

private theorem fockKoszulSign_erase_erase_anticomm {S : Finset (ι × (ℕ ⊕ ℕ))}
    {u v : ι × (ℕ ⊕ ℕ)} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    fockKoszulSign ι R u S * fockKoszulSign ι R v (S.erase u) +
      fockKoszulSign ι R v S * fockKoszulSign ι R u (S.erase v) = 0 := by
  simpa only [fockKoszulSign, Finset.map_erase] using
    Finset.koszulSign_erase_erase_anticomm (R := R)
      ((Finset.mem_map' _).mpr hu) ((Finset.mem_map' _).mpr hv)
      ((fockOscKeyEmb ι).injective.ne huv)

private def fockFermionCreate (u : ι × (ℕ ⊕ ℕ)) : Module.End R (ChiralFockSpace ι R) :=
  Finsupp.linearCombination R fun x : ChiralFockBasis ι ↦
    if u ∈ x.2 then 0 else Finsupp.single (x.1, insert u x.2) (fockKoszulSign ι R u x.2)

private def fockFermionAnnihilate (u : ι × (ℕ ⊕ ℕ)) : Module.End R (ChiralFockSpace ι R) :=
  Finsupp.linearCombination R fun x : ChiralFockBasis ι ↦
    if u ∈ x.2 then Finsupp.single (x.1, x.2.erase u) (fockKoszulSign ι R u x.2) else 0

private theorem fockFermionCreate_single (u : ι × (ℕ ⊕ ℕ))
    (μ : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) (S : Finset (ι × (ℕ ⊕ ℕ))) (r : R) :
    fockFermionCreate ι R u (Finsupp.single (μ, S) r) =
      if u ∈ S then 0 else Finsupp.single (μ, insert u S) (r * fockKoszulSign ι R u S) := by
  simp only [fockFermionCreate, Finsupp.linearCombination_single]; split_ifs <;>
    simp [Finsupp.smul_single]

private theorem fockFermionAnnihilate_single (u : ι × (ℕ ⊕ ℕ))
    (μ : (ι × (ℕ ⊕ ℕ)) →₀ ℕ) (S : Finset (ι × (ℕ ⊕ ℕ))) (r : R) :
    fockFermionAnnihilate ι R u (Finsupp.single (μ, S) r) =
      if u ∈ S then Finsupp.single (μ, S.erase u) (r * fockKoszulSign ι R u S) else 0 := by
  simp only [fockFermionAnnihilate, Finsupp.linearCombination_single]; split_ifs <;>
    simp [Finsupp.smul_single]

private theorem fockFermionCreate_sq (u : ι × (ℕ ⊕ ℕ)) :
    fockFermionCreate ι R u * fockFermionCreate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨_, _⟩ ↦ by
    simp only [mul_apply_eq_comp, LinearMap.zero_apply,
      fockFermionCreate_single]; split_ifs <;> simp [fockFermionCreate_single]

private theorem fockFermionAnnihilate_sq (u : ι × (ℕ ⊕ ℕ)) :
    fockFermionAnnihilate ι R u * fockFermionAnnihilate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨_, _⟩ ↦ by
    simp only [mul_apply_eq_comp, LinearMap.zero_apply,
      fockFermionAnnihilate_single]; split_ifs <;> simp [fockFermionAnnihilate_single]

private theorem anticomm_fockFermionCreate (u v : ι × (ℕ ⊕ ℕ)) :
    fockFermionCreate ι R u * fockFermionCreate ι R v +
      fockFermionCreate ι R v * fockFermionCreate ι R u = 0 := by
  by_cases huv : u = v
  · subst huv; rw [fockFermionCreate_sq, add_zero]
  · refine fockEnd_ext ι R fun ⟨μ, S⟩ ↦ ?_
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      fockFermionCreate_single, one_mul]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [hu, hv]
    · simp [fockFermionCreate_single, hu, hv, mem_insert_of_mem hu]
    · simp [fockFermionCreate_single, hu, hv, mem_insert_of_mem hv]
    · simp only [hu, hv, ite_false, fockFermionCreate_single, show u ∉ insert v S by simp [hu, huv],
        show v ∉ insert u S by simp [hv, Ne.symm huv], insert_comm v u S, ← Finsupp.single_add]
      rw [add_comm, fockKoszulSign_insert_insert_anticomm ι R hu hv huv, Finsupp.single_zero]

private theorem anticomm_fockFermionAnnihilate (u v : ι × (ℕ ⊕ ℕ)) :
    fockFermionAnnihilate ι R u * fockFermionAnnihilate ι R v +
      fockFermionAnnihilate ι R v * fockFermionAnnihilate ι R u = 0 := by
  by_cases huv : u = v
  · subst huv; rw [fockFermionAnnihilate_sq, add_zero]
  · refine fockEnd_ext ι R fun ⟨μ, S⟩ ↦ ?_
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      fockFermionAnnihilate_single, one_mul]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, ite_true, fockFermionAnnihilate_single, mem_erase.mpr ⟨huv, hu⟩,
        mem_erase.mpr ⟨Ne.symm huv, hv⟩, erase_right_comm, ← Finsupp.single_add]
      rw [add_comm, fockKoszulSign_erase_erase_anticomm ι R hu hv huv, Finsupp.single_zero]
    · simp [fockFermionAnnihilate_single, hu, hv,
        show v ∉ S.erase u from fun h ↦ hv (mem_of_mem_erase h)]
    · simp [fockFermionAnnihilate_single, hu, hv,
        show u ∉ S.erase v from fun h ↦ hu (mem_of_mem_erase h)]
    · simp [hu, hv]

private theorem anticomm_fockFermionCreate_annihilate (u v : ι × (ℕ ⊕ ℕ)) :
    fockFermionCreate ι R u * fockFermionAnnihilate ι R v +
      fockFermionAnnihilate ι R v * fockFermionCreate ι R u = if u = v then 1 else 0 :=
  fockEnd_ext ι R fun ⟨μ, S⟩ ↦ by
    simp only [LinearMap.add_apply, mul_apply_eq_comp, fockFermionCreate_single,
      fockFermionAnnihilate_single, one_mul]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, one_apply_eq_self]
      by_cases hu : u ∈ S
      · simp [fockFermionCreate_single, hu, insert_erase hu, fockKoszulSign_erase_self,
          fockKoszulSign_mul_self]
      · simp [fockFermionAnnihilate_single, hu, erase_insert hu, fockKoszulSign_insert_self,
          fockKoszulSign_mul_self]
    · rw [ite_eq_right huv, LinearMap.zero_apply]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp [fockFermionCreate_single, hu, hv, mem_erase.mpr ⟨huv, hu⟩]
      · simp [hu, hv]
      · have hu_er : u ∉ S.erase v := fun h ↦ hu (mem_of_mem_erase h)
        have hv_in : v ∈ insert u S := mem_insert_of_mem hv
        have hset : insert u (S.erase v) = (insert u S).erase v := by
          ext w; simp only [mem_insert, mem_erase]
          exact ⟨fun h ↦ h.elim (fun hwu ↦ ⟨hwu ▸ huv, Or.inl hwu⟩)
              (fun ⟨hwv, hws⟩ ↦ ⟨hwv, Or.inr hws⟩),
            fun ⟨hwv, h⟩ ↦ h.elim Or.inl (fun hws ↦ Or.inr ⟨hwv, hws⟩)⟩
        simp only [hu, hv, ite_true, ite_false, fockFermionCreate_single,
          fockFermionAnnihilate_single, hu_er, hv_in, hset, ← Finsupp.single_add]
        rw [add_comm, fockKoszulSign_anticomm ι R hu hv, Finsupp.single_zero]
      · have hv_in : v ∉ insert u S := by simp [hv, Ne.symm huv]
        simp [fockFermionAnnihilate_single, hu, hv, hv_in]

private theorem comm_fockBosonCreate_fockFermionCreate (u v : ι × (ℕ ⊕ ℕ)) :
    fockBosonCreate ι R u * fockFermionCreate ι R v -
      fockFermionCreate ι R v * fockBosonCreate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨_, _⟩ ↦ by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      fockBosonCreate_single, fockFermionCreate_single]
    split_ifs <;> simp [fockBosonCreate_single]

private theorem comm_fockBosonCreate_fockFermionAnnihilate (u v : ι × (ℕ ⊕ ℕ)) :
    fockBosonCreate ι R u * fockFermionAnnihilate ι R v -
      fockFermionAnnihilate ι R v * fockBosonCreate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨_, _⟩ ↦ by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      fockBosonCreate_single, fockFermionAnnihilate_single]
    split_ifs <;> simp [fockBosonCreate_single]

private theorem comm_fockBosonAnnihilate_fockFermionCreate (u v : ι × (ℕ ⊕ ℕ)) :
    fockBosonAnnihilate ι R u * fockFermionCreate ι R v -
      fockFermionCreate ι R v * fockBosonAnnihilate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨_, _⟩ ↦ by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      fockBosonAnnihilate_single, fockFermionCreate_single, one_mul]
    split_ifs <;> simp [fockBosonAnnihilate_single, mul_comm]

private theorem comm_fockBosonAnnihilate_fockFermionAnnihilate (u v : ι × (ℕ ⊕ ℕ)) :
    fockBosonAnnihilate ι R u * fockFermionAnnihilate ι R v -
      fockFermionAnnihilate ι R v * fockBosonAnnihilate ι R u = 0 :=
  fockEnd_ext ι R fun ⟨_, _⟩ ↦ by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      fockBosonAnnihilate_single, fockFermionAnnihilate_single, one_mul]
    split_ifs <;> simp [fockBosonAnnihilate_single, mul_comm]

private theorem fockFermionAnnihilate_eq_zero_of_bound (v : ChiralFockSpace ι R)
    {u : ι × (ℕ ⊕ ℕ)} (hu : v.support.sup fockBasisBound ≤ oscNat u) :
    fockFermionAnnihilate ι R u v = 0 := by
  rw [← v.sum_single, Finsupp.sum, map_sum]
  refine sum_eq_zero fun ⟨μ, S⟩ hx ↦ ?_
  have hbx : fockBasisBound (μ, S) ≤ oscNat u := le_trans (le_sup hx) hu
  have hnot : u ∉ S := fun hm ↦ by
    have := le_sup (f := oscNat) hm; simp only [fockBasisBound] at hbx; omega
  simp [fockFermionAnnihilate_single, hnot]

/-- Canonical fermionic contraction field `φ_i(z)` on `ChiralFockSpace ι R`. -/
@[no_expose] def fockFieldPhi (i : ι) : VertexOperator R (ChiralFockSpace ι R) :=
  of_coeff
    (fun k ↦ if 0 ≤ -k - 1 then fockFermionAnnihilate ι R (i, Sum.inl (-k - 1).toNat)
      else fockFermionCreate ι R (i, Sum.inr k.toNat))
    fun v ↦ bddBelow_of_annihilate_bound ι R
      (fun m ↦ fockFermionAnnihilate ι R (i, Sum.inl m))
      (fun m ↦ fockFermionCreate ι R (i, Sum.inr m)) v
      fun m hm ↦ fockFermionAnnihilate_eq_zero_of_bound ι R (u := (i, Sum.inl m)) v hm

/-- Canonical fermionic differential field `ψ^i(z)` on `ChiralFockSpace ι R`. -/
@[no_expose] def fockFieldPsi (i : ι) : VertexOperator R (ChiralFockSpace ι R) :=
  of_coeff
    (fun k ↦ if 0 ≤ -k - 1 then fockFermionAnnihilate ι R (i, Sum.inr (-k - 1).toNat)
      else fockFermionCreate ι R (i, Sum.inl k.toNat))
    fun v ↦ bddBelow_of_annihilate_bound ι R
      (fun m ↦ fockFermionAnnihilate ι R (i, Sum.inr m))
      (fun m ↦ fockFermionCreate ι R (i, Sum.inl m)) v
      fun m hm ↦ fockFermionAnnihilate_eq_zero_of_bound ι R (u := (i, Sum.inr m)) v hm

private theorem ncoeff_fockFieldPhi (i : ι) (n : ℤ) :
    (fockFieldPhi ι R i)[[n]] =
      if 0 ≤ n then fockFermionAnnihilate ι R (i, Sum.inl n.toNat)
      else fockFermionCreate ι R (i, Sum.inr (-n - 1).toNat) :=
  ncoeff_of_coeff_ann_cre ι R (fun m ↦ fockFermionAnnihilate ι R (i, Sum.inl m))
    (fun m ↦ fockFermionCreate ι R (i, Sum.inr m)) _ n

private theorem ncoeff_fockFieldPsi (i : ι) (n : ℤ) :
    (fockFieldPsi ι R i)[[n]] =
      if 0 ≤ n then fockFermionAnnihilate ι R (i, Sum.inr n.toNat)
      else fockFermionCreate ι R (i, Sum.inl (-n - 1).toNat) :=
  ncoeff_of_coeff_ann_cre ι R (fun m ↦ fockFermionAnnihilate ι R (i, Sum.inr m))
    (fun m ↦ fockFermionCreate ι R (i, Sum.inl m)) _ n

/-- Nonnegative modes of `fockFieldPhi ι R i` annihilate the Fock vacuum `chiralFockVacuum ι R`. -/
@[simp, grind =] theorem ncoeff_fockFieldPhi_vacuum_of_nonneg (i : ι) {n : ℤ} (hn : 0 ≤ n) :
    ((fockFieldPhi ι R i)[[n]]) (chiralFockVacuum ι R) = 0 := by
  simp [ncoeff_fockFieldPhi, hn, chiralFockVacuum_def, fockFermionAnnihilate_single]

/-- Nonnegative modes of `fockFieldPsi ι R i` annihilate the Fock vacuum `chiralFockVacuum ι R`. -/
@[simp, grind =] theorem ncoeff_fockFieldPsi_vacuum_of_nonneg (i : ι) {n : ℤ} (hn : 0 ≤ n) :
    ((fockFieldPsi ι R i)[[n]]) (chiralFockVacuum ι R) = 0 := by
  simp [ncoeff_fockFieldPsi, hn, chiralFockVacuum_def, fockFermionAnnihilate_single]

private theorem anticomm_fockFermion_split {u₁ u₂ v₁ v₂ : ι × (ℕ ⊕ ℕ)}
    (h1 : v₂ ≠ u₁) (h2 : u₂ ≠ v₁) (p q : Prop) [Decidable p] [Decidable q] :
    (if p then fockFermionAnnihilate ι R u₁ else fockFermionCreate ι R u₂) *
        (if q then fockFermionAnnihilate ι R v₁ else fockFermionCreate ι R v₂) +
      (if q then fockFermionAnnihilate ι R v₁ else fockFermionCreate ι R v₂) *
        (if p then fockFermionAnnihilate ι R u₁ else fockFermionCreate ι R u₂) = 0 := by
  split_ifs
  · exact anticomm_fockFermionAnnihilate ι R _ _
  · rw [add_comm, anticomm_fockFermionCreate_annihilate, ite_eq_right h1]
  · rw [anticomm_fockFermionCreate_annihilate, ite_eq_right h2]
  · exact anticomm_fockFermionCreate ι R _ _

/-- The canonical Fock fields `(fockFieldA ι R, fockFieldB ι R, fockFieldPhi ι R, fockFieldPsi ι R)`
form a faithful `IsBetaGammaBcPairing` over any commutative ring `R` and linearly ordered index
type `ι`. -/
instance instIsBetaGammaBcPairingFock :
    IsBetaGammaBcPairing (fockFieldA ι R) (fockFieldB ι R)
      (fockFieldPhi ι R) (fockFieldPsi ι R) where
  comm_a_a i j m n := by
    rw [ncoeff_fockFieldA, ncoeff_fockFieldA]
    split_ifs
    exacts [comm_fockBosonAnnihilate ι R _ _,
      by rw [comm_fockBosonAnnihilate_create, ite_eq_right (by simp)],
      end_comm_swap ι R (by rw [comm_fockBosonAnnihilate_create, ite_eq_right (by simp)]),
      comm_fockBosonCreate ι R _ _]
  comm_b_b i j m n := by
    rw [ncoeff_fockFieldB, ncoeff_fockFieldB]
    split_ifs
    exacts [end_comm_neg_neg ι R (comm_fockBosonAnnihilate ι R _ _),
      end_comm_neg_left ι R (by rw [comm_fockBosonAnnihilate_create, ite_eq_right (by simp)]),
      end_comm_neg_right ι R (end_comm_swap ι R
        (by rw [comm_fockBosonAnnihilate_create, ite_eq_right (by simp)])),
      comm_fockBosonCreate ι R _ _]
  comm_a_b_same i m n := by
    rw [ncoeff_fockFieldA, ncoeff_fockFieldB]
    rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
    · rw [ite_eq_left hm, ite_eq_left hn, ite_eq_right (by omega)]
      exact end_comm_neg_right ι R (comm_fockBosonAnnihilate ι R _ _)
    · rw [ite_eq_left hm, ite_eq_right (not_le.mpr hn), comm_fockBosonAnnihilate_create]
      simp only [Prod.mk.injEq, Sum.inl.injEq, true_and]
      congr 1; exact propext ⟨by omega, by omega⟩
    · rw [ite_eq_right (not_le.mpr hm), ite_eq_left hn]
      refine end_comm_neg_right_eq ι R ?_
      rw [comm_fockBosonAnnihilate_create]
      simp only [Prod.mk.injEq, Sum.inr.injEq, true_and]
      congr 1; exact propext ⟨by omega, by omega⟩
    · rw [ite_eq_right (not_le.mpr hm), ite_eq_right (not_le.mpr hn),
        comm_fockBosonCreate, ite_eq_right (by omega)]
  comm_a_b_ne {i j} hij m n := by
    rw [ncoeff_fockFieldA, ncoeff_fockFieldB]; split_ifs
    exacts [end_comm_neg_right ι R (comm_fockBosonAnnihilate ι R _ _),
      by rw [comm_fockBosonAnnihilate_create, ite_eq_right (by simp [hij])],
      end_comm_neg_right ι R (end_comm_swap ι R
        (by rw [comm_fockBosonAnnihilate_create, ite_eq_right (by simp [hij.symm])])),
      comm_fockBosonCreate ι R _ _]
  φ_sq i m := by
    rw [ncoeff_fockFieldPhi]; split_ifs
    exacts [fockFermionAnnihilate_sq ι R _, fockFermionCreate_sq ι R _]
  ψ_sq i m := by
    rw [ncoeff_fockFieldPsi]; split_ifs
    exacts [fockFermionAnnihilate_sq ι R _, fockFermionCreate_sq ι R _]
  anticomm_φ_φ i j m n := by
    rw [ncoeff_fockFieldPhi, ncoeff_fockFieldPhi]
    exact anticomm_fockFermion_split ι R (by simp) (by simp) _ _
  anticomm_ψ_ψ i j m n := by
    rw [ncoeff_fockFieldPsi, ncoeff_fockFieldPsi]
    exact anticomm_fockFermion_split ι R (by simp) (by simp) _ _
  anticomm_φ_ψ_same i m n := by
    rw [ncoeff_fockFieldPhi, ncoeff_fockFieldPsi]
    rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
    · rw [ite_eq_left hm, ite_eq_left hn,
        anticomm_fockFermionAnnihilate, ite_eq_right (by omega)]
    · rw [ite_eq_left hm, ite_eq_right (not_le.mpr hn), add_comm,
        anticomm_fockFermionCreate_annihilate]
      simp only [Prod.mk.injEq, Sum.inl.injEq, true_and]
      congr 1; exact propext ⟨by omega, by omega⟩
    · rw [ite_eq_right (not_le.mpr hm), ite_eq_left hn, anticomm_fockFermionCreate_annihilate]
      simp only [Prod.mk.injEq, Sum.inr.injEq, true_and]
      congr 1; exact propext ⟨by omega, by omega⟩
    · rw [ite_eq_right (not_le.mpr hm), ite_eq_right (not_le.mpr hn),
        anticomm_fockFermionCreate, ite_eq_right (by omega)]
  anticomm_φ_ψ_ne {i j} hij m n := by
    rw [ncoeff_fockFieldPhi, ncoeff_fockFieldPsi]
    exact anticomm_fockFermion_split ι R (by simp [hij.symm]) (by simp [hij]) _ _
  comm_a_φ i j m n := by
    rw [ncoeff_fockFieldA, ncoeff_fockFieldPhi]; split_ifs
    exacts [comm_fockBosonAnnihilate_fockFermionAnnihilate ι R _ _,
      comm_fockBosonAnnihilate_fockFermionCreate ι R _ _,
      comm_fockBosonCreate_fockFermionAnnihilate ι R _ _,
      comm_fockBosonCreate_fockFermionCreate ι R _ _]
  comm_a_ψ i j m n := by
    rw [ncoeff_fockFieldA, ncoeff_fockFieldPsi]; split_ifs
    exacts [comm_fockBosonAnnihilate_fockFermionAnnihilate ι R _ _,
      comm_fockBosonAnnihilate_fockFermionCreate ι R _ _,
      comm_fockBosonCreate_fockFermionAnnihilate ι R _ _,
      comm_fockBosonCreate_fockFermionCreate ι R _ _]
  comm_b_φ i j m n := by
    rw [ncoeff_fockFieldB, ncoeff_fockFieldPhi]; split_ifs
    exacts [end_comm_neg_left ι R (comm_fockBosonAnnihilate_fockFermionAnnihilate ι R _ _),
      end_comm_neg_left ι R (comm_fockBosonAnnihilate_fockFermionCreate ι R _ _),
      comm_fockBosonCreate_fockFermionAnnihilate ι R _ _,
      comm_fockBosonCreate_fockFermionCreate ι R _ _]
  comm_b_ψ i j m n := by
    rw [ncoeff_fockFieldB, ncoeff_fockFieldPsi]; split_ifs
    exacts [end_comm_neg_left ι R (comm_fockBosonAnnihilate_fockFermionAnnihilate ι R _ _),
      end_comm_neg_left ι R (comm_fockBosonAnnihilate_fockFermionCreate ι R _ _),
      comm_fockBosonCreate_fockFermionAnnihilate ι R _ _,
      comm_fockBosonCreate_fockFermionCreate ι R _ _]

end FockRealization

/-! ### Conformal weight-zero subspace and isomorphism with algebraic de Rham basis -/

section WeightZeroBasis
variable (ι : Type*)

/-- Conformal weight of a single oscillator index: `Sum.inl m ↦ m` (`b^i_{(-1 - m)}` and
`ψ^i_{(-1 - m)}`) and `Sum.inr k ↦ k + 1` (`a_{i, (-1 - k)}` and `φ_{i, (-1 - k)}`). -/
def fockOscWeight : ι × (ℕ ⊕ ℕ) → ℕ
  | (_, Sum.inl m) => m
  | (_, Sum.inr k) => k + 1

/-- Definitional unfolding of `VertexOperator.fockOscWeight`. -/
theorem fockOscWeight_def (u : ι × (ℕ ⊕ ℕ)) :
    fockOscWeight ι u = match u.2 with | Sum.inl m => m | Sum.inr k => k + 1 := by
  rcases u with ⟨_, _ | _⟩ <;> rfl

/-- Conformal weight of a `Sum.inl m` oscillator index equals `m`. -/
@[simp, grind =] theorem fockOscWeight_inl (i : ι) (m : ℕ) : fockOscWeight ι (i, Sum.inl m) = m :=
  rfl

/-- Conformal weight of a `Sum.inr k` oscillator index equals `k + 1`. -/
@[simp, grind =] theorem fockOscWeight_inr (i : ι) (k : ℕ) :
    fockOscWeight ι (i, Sum.inr k) = k + 1 := rfl

/-- Total conformal weight of a Fock basis state `(μ, S) : ChiralFockBasis ι`. -/
def fockBasisWeight (x : ChiralFockBasis ι) : ℕ :=
  (x.1.sum fun u c ↦ c * fockOscWeight ι u) + ∑ u ∈ x.2, fockOscWeight ι u

/-- Definitional unfolding of `VertexOperator.fockBasisWeight`. -/
theorem fockBasisWeight_def (x : ChiralFockBasis ι) :
    fockBasisWeight ι x =
      (x.1.sum fun u c ↦ c * fockOscWeight ι u) + ∑ u ∈ x.2, fockOscWeight ι u := rfl

/-- The vacuum basis state `(0, ∅)` has conformal weight `0`. -/
@[simp, grind =] theorem fockBasisWeight_zero_empty :
    fockBasisWeight ι (0, ∅) = 0 := by simp [fockBasisWeight]

private theorem fockOscWeight_eq_zero_iff {u : ι × (ℕ ⊕ ℕ)} :
    fockOscWeight ι u = 0 ↔ u.2 = Sum.inl 0 := by
  rcases u with ⟨i, m | k⟩ <;> simp [fockOscWeight]

/-- A Fock basis state `(μ, S)` has conformal weight `0` if and only if every oscillator in
`μ.support` and `S` has mode index `Sum.inl 0`. -/
theorem fockBasisWeight_eq_zero_iff {x : ChiralFockBasis ι} :
    fockBasisWeight ι x = 0 ↔
      (∀ u ∈ x.1.support, u.2 = Sum.inl 0) ∧ ∀ u ∈ x.2, u.2 = Sum.inl 0 := by
  simp only [fockBasisWeight, Nat.add_eq_zero_iff, Finsupp.sum, sum_eq_zero_iff, mul_eq_zero,
    Finsupp.mem_support_iff, fockOscWeight_eq_zero_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun u hu ↦ (h1 u hu).resolve_left hu, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun u hu ↦ Or.inr (h1 u hu), h2⟩⟩

/-- Embedding `i ↦ (i, Sum.inl 0)` of zero-mode coordinates into `ι × (ℕ ⊕ ℕ)`. -/
def fockZeroModeEmb : ι ↪ ι × (ℕ ⊕ ℕ) :=
  ⟨fun i ↦ (i, Sum.inl 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Definitional unfolding of `VertexOperator.fockZeroModeEmb`. -/
theorem fockZeroModeEmb_def :
    fockZeroModeEmb ι = ⟨fun i ↦ (i, Sum.inl 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := rfl

/-- Evaluation formula for `VertexOperator.fockZeroModeEmb`. -/
@[simp, grind =] theorem fockZeroModeEmb_apply (i : ι) : fockZeroModeEmb ι i = (i, Sum.inl 0) :=
  rfl

/-- Explicit bijection between conformal-weight-`0` Fock basis states and classical polynomial-
exterior de Rham basis states `(ι →₀ ℕ) × Finset ι`. -/
def fockBasisWeightZeroEquiv :
    {x : ChiralFockBasis ι // fockBasisWeight ι x = 0} ≃ (ι →₀ ℕ) × Finset ι where
  toFun x :=
    (x.1.1.comapDomain (fockZeroModeEmb ι) (fockZeroModeEmb ι).injective.injOn,
      x.1.2.preimage (fockZeroModeEmb ι) (fockZeroModeEmb ι).injective.injOn)
  invFun y :=
    ⟨(y.1.embDomain (fockZeroModeEmb ι), y.2.map (fockZeroModeEmb ι)),
      (fockBasisWeight_eq_zero_iff ι).mpr ⟨fun u hu ↦ by
        rw [Finsupp.support_embDomain, mem_map] at hu; obtain ⟨_, _, rfl⟩ := hu; rfl,
        fun u hu ↦ by rw [mem_map] at hu; obtain ⟨_, _, rfl⟩ := hu; rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨μ, S⟩, hx⟩
    obtain ⟨hμ, hS⟩ := (fockBasisWeight_eq_zero_iff ι).mp hx
    ext1; apply Prod.ext
    · ext u
      rcases u with ⟨i, m | k⟩
      · cases m with
        | zero =>
          change (μ.comapDomain (fockZeroModeEmb ι) _).embDomain (fockZeroModeEmb ι)
            (fockZeroModeEmb ι i) = μ (fockZeroModeEmb ι i)
          rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
        | succ m =>
          rw [Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨_, hj⟩; cases hj),
            Finsupp.notMem_support_iff.mp fun h ↦ by cases hμ _ h]
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨_, hj⟩; cases hj),
          Finsupp.notMem_support_iff.mp fun h ↦ by cases hμ _ h]
    · ext u
      simp only [mem_map, mem_preimage]
      refine ⟨?_, fun hu ↦ ⟨u.1, by convert hu; exact Prod.ext rfl (hS u hu).symm,
        Prod.ext rfl (hS u hu).symm⟩⟩
      rintro ⟨i, hi, rfl⟩; exact hi
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext
    (Finsupp.ext fun _ ↦ by rw [Finsupp.comapDomain_apply, Finsupp.embDomain_apply_self])
    (Finset.ext fun _ ↦ by simp)

/-- Forward evaluation formula for `VertexOperator.fockBasisWeightZeroEquiv`. -/
@[simp, grind =] theorem fockBasisWeightZeroEquiv_apply
    (x : {x : ChiralFockBasis ι // fockBasisWeight ι x = 0}) :
    fockBasisWeightZeroEquiv ι x =
      (x.1.1.comapDomain (fockZeroModeEmb ι) (fockZeroModeEmb ι).injective.injOn,
        x.1.2.preimage (fockZeroModeEmb ι) (fockZeroModeEmb ι).injective.injOn) := rfl

/-- Underlying Fock basis state produced by `(fockBasisWeightZeroEquiv ι).symm`. -/
@[simp, grind =] theorem fockBasisWeightZeroEquiv_symm_apply_coe (y : (ι →₀ ℕ) × Finset ι) :
    ((fockBasisWeightZeroEquiv ι).symm y).1 =
      (y.1.embDomain (fockZeroModeEmb ι), y.2.map (fockZeroModeEmb ι)) := rfl

end WeightZeroBasis

section WeightZeroSlice
variable (ι R : Type*) [CommRing R]

/-- The conformal-weight-`0` `R`-submodule of `ChiralFockSpace ι R`, spanned by basis states of
conformal weight `0`. -/
def chiralFockWeightZero : Submodule R (ChiralFockSpace ι R) :=
  Finsupp.supported R R {x : ChiralFockBasis ι | fockBasisWeight ι x = 0}

/-- Definitional unfolding of `VertexOperator.chiralFockWeightZero`. -/
theorem chiralFockWeightZero_def :
    chiralFockWeightZero ι R =
      Finsupp.supported R R {x : ChiralFockBasis ι | fockBasisWeight ι x = 0} := rfl

/-- Span presentation of `chiralFockWeightZero ι R` over weight-`0` basis vectors. -/
theorem chiralFockWeightZero_eq_span :
    chiralFockWeightZero ι R =
      Submodule.span R ((fun x ↦ Finsupp.single x (1 : R)) ''
        {x : ChiralFockBasis ι | fockBasisWeight ι x = 0}) :=
  Finsupp.supported_eq_span_single R _

/-- Membership characterization for the weight-`0` subspace `chiralFockWeightZero ι R`. -/
@[simp, grind =] theorem mem_chiralFockWeightZero_iff {v : ChiralFockSpace ι R} :
    v ∈ chiralFockWeightZero ι R ↔ ∀ x ∈ v.support, fockBasisWeight ι x = 0 :=
  Finsupp.mem_supported R v

/-- The Fock vacuum belongs to the conformal-weight-`0` subspace `chiralFockWeightZero ι R`. -/
theorem chiralFockVacuum_mem_weightZero : chiralFockVacuum ι R ∈ chiralFockWeightZero ι R :=
  (mem_chiralFockWeightZero_iff ι R).mpr fun _ hx ↦
    Finset.mem_singleton.mp (Finsupp.support_single_subset hx) ▸ fockBasisWeight_zero_empty ι

/-- Canonical `R`-linear isomorphism identifying the conformal-weight-`0` slice
`chiralFockWeightZero ι R` of the chiral de Rham Fock space with the classical polynomial-exterior
algebraic de Rham space `((ι →₀ ℕ) × Finset ι) →₀ R`. -/
def chiralFockWeightZeroEquiv :
    chiralFockWeightZero ι R ≃ₗ[R] (((ι →₀ ℕ) × Finset ι) →₀ R) :=
  (LinearEquiv.ofEq _ _ (chiralFockWeightZero_def ι R)).trans <|
    (Finsupp.supportedEquivFinsupp {x : ChiralFockBasis ι | fockBasisWeight ι x = 0}).trans
      (Finsupp.domLCongr (fockBasisWeightZeroEquiv ι))

/-- Definitional unfolding of `VertexOperator.chiralFockWeightZeroEquiv`. -/
theorem chiralFockWeightZeroEquiv_def :
    chiralFockWeightZeroEquiv ι R =
      (LinearEquiv.ofEq _ _ (chiralFockWeightZero_def ι R)).trans
        ((Finsupp.supportedEquivFinsupp {x : ChiralFockBasis ι | fockBasisWeight ι x = 0}).trans
          (Finsupp.domLCongr (fockBasisWeightZeroEquiv ι))) := rfl

/-- Forward coordinate formula for `VertexOperator.chiralFockWeightZeroEquiv`. -/
@[simp, grind =] theorem chiralFockWeightZeroEquiv_apply
    (v : chiralFockWeightZero ι R) (y : (ι →₀ ℕ) × Finset ι) :
    chiralFockWeightZeroEquiv ι R v y =
      v.1 (y.1.embDomain (fockZeroModeEmb ι), y.2.map (fockZeroModeEmb ι)) := by
  rw [chiralFockWeightZeroEquiv_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  change v.1 ((fockBasisWeightZeroEquiv ι).symm y).1 = _
  rw [fockBasisWeightZeroEquiv_symm_apply_coe]

/-- Inverse coordinate formula for `VertexOperator.chiralFockWeightZeroEquiv`. -/
@[simp, grind =] theorem chiralFockWeightZeroEquiv_symm_apply_coe
    (w : ((ι →₀ ℕ) × Finset ι) →₀ R) (x : ChiralFockBasis ι) :
    ((chiralFockWeightZeroEquiv ι R).symm w : ChiralFockSpace ι R) x =
      if hx : fockBasisWeight ι x = 0 then w (fockBasisWeightZeroEquiv ι ⟨x, hx⟩) else 0 := by
  classical
  rw [chiralFockWeightZeroEquiv_def, LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, Finsupp.supportedEquivFinsupp_symm_apply_coe,
    Finsupp.extendDomain_apply]
  by_cases hx : fockBasisWeight ι x = 0
  · simp [hx, Finsupp.domLCongr_symm]
  · simp [hx]

/-- Action of `(chiralFockWeightZeroEquiv ι R).symm` on a single basis element. -/
@[simp, grind =] theorem chiralFockWeightZeroEquiv_symm_single
    (y : (ι →₀ ℕ) × Finset ι) (r : R) :
    ((chiralFockWeightZeroEquiv ι R).symm (Finsupp.single y r) : ChiralFockSpace ι R) =
      Finsupp.single (y.1.embDomain (fockZeroModeEmb ι), y.2.map (fockZeroModeEmb ι)) r := by
  rw [chiralFockWeightZeroEquiv_def, LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_single, Finsupp.supportedEquivFinsupp_symm_single,
    fockBasisWeightZeroEquiv_symm_apply_coe]

/-- `chiralFockWeightZeroEquiv ι R` sends the Fock vacuum to the classical constant unit
`Finsupp.single (0, ∅) 1`. -/
@[simp, grind =] theorem chiralFockWeightZeroEquiv_vacuum :
    chiralFockWeightZeroEquiv ι R ⟨chiralFockVacuum ι R, chiralFockVacuum_mem_weightZero ι R⟩ =
      Finsupp.single (0, ∅) 1 := by
  exact LinearEquiv.injective (chiralFockWeightZeroEquiv ι R).symm
    (Subtype.ext (by simp [chiralFockVacuum_def]))

end WeightZeroSlice

end VertexOperator
