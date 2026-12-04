module

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Substitution

import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Vekslerchik Functional Representation and Miwa Bäcklund Theory of the Ablowitz--Ladik Hierarchy

Algebraic theory of Vekslerchik's functional representation of the Ablowitz--Ladik integrable
hierarchy over an arbitrary commutative difference ring `(R, Λ)` under standard Lean axioms:

1. Miwa shift homomorphisms `AblowitzLadik.miwaShiftPos`, `AblowitzLadik.miwaShiftNeg`, their
   Taylor--Hasse expansion, the Vekslerchik--Hirota bilinear system
   `AblowitzLadik.IsHirotaSolution`, and extraction of the Ablowitz--Ladik equations
   `AblowitzLadik.IsHirotaSolution.ablowitzLadik_system`.
2. Formal Miwa-shift Bäcklund transformations `AblowitzLadik.miwaPosA/Q/B`, `miwaNegA/Q/B`,
   telescoping identities, divided differences, and pairwise Bianchi permutability with
   `q`-cocycles.

## Main declarations

* `AblowitzLadik.finite_weighted_finsupp`, `AblowitzLadik.miwaShiftTerm`,
  `AblowitzLadik.miwaTailPos`, `AblowitzLadik.hasSubst_miwaTailPos`,
  `AblowitzLadik.miwaShiftPos`, `AblowitzLadik.miwaShiftNeg`, `AblowitzLadik.IsHirotaSolution`,
  `AblowitzLadik.IsHirotaSolution.tau_shift_mul`,
  `AblowitzLadik.IsHirotaSolution.ablowitzLadik_system`.
* `AblowitzLadik.miwaPosA`, `AblowitzLadik.miwaPosQ`, `AblowitzLadik.miwaPosB`,
  `AblowitzLadik.miwaNegA`, `AblowitzLadik.miwaNegQ`, `AblowitzLadik.miwaNegB`,
  `AblowitzLadik.psShift`, `AblowitzLadik.finTwoEquivUnitSum`, `AblowitzLadik.psEquiv01`,
  `AblowitzLadik.psEquiv10`, `AblowitzLadik.divDiff`,
  `AblowitzLadik.miwaPos_comm_and_q_cocycle`, `AblowitzLadik.miwaPos_comm`,
  `AblowitzLadik.miwaPos_q_cocycle`, `AblowitzLadik.miwaNeg_comm`,
  `AblowitzLadik.miwaNeg_q_cocycle`, `AblowitzLadik.miwaPos_miwaNeg_comm_and_q_cocycle`,
  `AblowitzLadik.miwaPos_miwaNeg_comm`, `AblowitzLadik.miwaPos_miwaNeg_q_cocycle`.
-/

@[expose] public section

noncomputable section

namespace AblowitzLadik

/-! ### 1. Miwa Shift Substitution and the Vekslerchik--Hirota Bilinear System -/

section MiwaShift

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma X_pow_eq_monomial_single {σ S : Type*} [CommSemiring S] (i : σ) (k : ℕ) :
    (MvPowerSeries.X i : MvPowerSeries σ S) ^ k =
      MvPowerSeries.monomial (Finsupp.single i k) (1 : S) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]

private lemma C_mul_X_pow_eq_monomial {σ S : Type*} [CommSemiring S] (r : S) (i : σ) (k : ℕ) :
    MvPowerSeries.C r * (MvPowerSeries.X i : MvPowerSeries σ S) ^ k =
      MvPowerSeries.monomial (Finsupp.single i k) r := by
  rw [X_pow_eq_monomial_single, ← MvPowerSeries.monomial_zero_eq_C,
    MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]

/-- Finiteness of `{v : ℕ →₀ ℕ | ∑ j, (j + 1) * v j = n}`. -/
theorem finite_weighted_finsupp (n : ℕ) :
    {v : ℕ →₀ ℕ | v.sum (fun j k ↦ (j + 1) * k) = n}.Finite := by
  classical
  refine (Set.Finite.image
    (fun g : (j : ℕ) → j ∈ Finset.range n → ℕ ↦
      Finsupp.onFinset (Finset.range n) (fun j ↦ if h : j ∈ Finset.range n then g j h else 0)
        (fun j hj ↦ by by_contra h; simp [h] at hj))
    (Finset.finite_toSet ((Finset.range n).pi fun _ ↦ Finset.range (n + 1)))).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq] at hv
  have hbound : ∀ j, (j + 1) * v j ≤ n := fun j ↦ by
    rw [← hv]; by_cases hj : j ∈ v.support
    · exact Finset.single_le_sum (f := fun i ↦ (i + 1) * v i) (fun _ _ ↦ Nat.zero_le _) hj
    · simp [Finsupp.notMem_support_iff.mp hj]
  refine ⟨fun j _ ↦ v j, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_pi]; intro j _
    have := hbound j; have : v j ≤ (j + 1) * v j := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
    exact Finset.mem_range.mpr (by omega)
  · ext j; simp only [Finsupp.onFinset_apply]; split_ifs with hj
    · rfl
    · by_contra hne
      have := hbound j; have : 1 ≤ v j := Nat.one_le_iff_ne_zero.mpr (Ne.symm hne)
      exact hj (Finset.mem_range.mpr (by nlinarith))

/-- Pure-shift term of the positive Miwa substitution family on `Option (ℕ ⊕ ℕ)`. -/
def miwaShiftTerm (c : R) : ℕ ⊕ ℕ → MvPowerSeries (Option (ℕ ⊕ ℕ)) R
  | Sum.inl j =>
      MvPowerSeries.C (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) * MvPowerSeries.X none ^ (j + 1)
  | Sum.inr _ => 0

private lemma hasSubst_miwaShiftTerm (c : R) : MvPowerSeries.HasSubst (miwaShiftTerm c) where
  const_coeff s := by
    cases s with
    | inl j =>
      have : MvPowerSeries.constantCoeff (miwaShiftTerm c (Sum.inl j)) = 0 := by
        simp [miwaShiftTerm, zero_pow (Nat.succ_ne_zero j)]
      rw [this]; exact IsNilpotent.zero
    | inr j => simp [miwaShiftTerm]
  coeff_zero d := by
    classical
    have hsub :
        ({s : ℕ ⊕ ℕ | ∃ j, s = Sum.inl j ∧ d = Finsupp.single none (j + 1)}).Subsingleton := by
      rintro _ ⟨j₁, rfl, h₁⟩ _ ⟨j₂, rfl, h₂⟩
      have h' := DFunLike.congr_fun (h₁.symm.trans h₂) none
      simp only [Finsupp.single_eq_same] at h'; exact congrArg Sum.inl (Nat.succ.inj h')
    refine hsub.finite.subset fun s hs ↦ ?_
    rw [Set.mem_ofPred_eq] at hs
    cases s with
    | inl j =>
      rw [miwaShiftTerm, C_mul_X_pow_eq_monomial, MvPowerSeries.coeff_monomial] at hs
      by_cases h : d = Finsupp.single (none : Option (ℕ ⊕ ℕ)) (j + 1)
      · exact ⟨j, rfl, h⟩
      · exact absurd (ite_eq_right h) hs
    | inr j => simp [miwaShiftTerm] at hs

/-- Tail substitution factoring `miwaShiftPos c` through `MvPowerSeries.taylorSubst`. -/
def miwaTailPos (c : R) : (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ) → MvPowerSeries (Option (ℕ ⊕ ℕ)) R :=
  Sum.elim (fun s ↦ MvPowerSeries.X (some s)) (miwaShiftTerm c)

/-- Unconditional substitutability of `AblowitzLadik.miwaTailPos c`. -/
theorem hasSubst_miwaTailPos (c : R) : MvPowerSeries.HasSubst (miwaTailPos c) where
  const_coeff t := by
    cases t with
    | inl s => exact (MvPowerSeries.HasSubst.X.comp_injective
        (Option.some_injective (ℕ ⊕ ℕ))).const_coeff s
    | inr s => exact (hasSubst_miwaShiftTerm c).const_coeff s
  coeff_zero d := by
    have h1 := (MvPowerSeries.HasSubst.X.comp_injective
      (R := R) (Option.some_injective (ℕ ⊕ ℕ))).coeff_zero d
    refine ((h1.image Sum.inl).union
      ((hasSubst_miwaShiftTerm c).coeff_zero d |>.image Sum.inr)).subset fun t ht ↦ ?_
    cases t with | inl s => exact Or.inl ⟨s, ht, rfl⟩ | inr s => exact Or.inr ⟨s, ht, rfl⟩

/-- Positive Miwa shift homomorphism on `MvPowerSeries (ℕ ⊕ ℕ) R` with scale `c : R`. -/
def miwaShiftPos (c : R) :
    MvPowerSeries (ℕ ⊕ ℕ) R →+* PowerSeries (MvPowerSeries (ℕ ⊕ ℕ) R) :=
  (MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R).toRingHom.comp
    ((MvPowerSeries.substAlgHom (hasSubst_miwaTailPos c)).toRingHom.comp
      (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_taylorSubst (ℕ ⊕ ℕ) R)).toRingHom)

/-- Defining formula for `AblowitzLadik.miwaShiftPos`. -/
theorem miwaShiftPos_def (c : R) :
    miwaShiftPos c =
      (MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R).toRingHom.comp
        ((MvPowerSeries.substAlgHom (hasSubst_miwaTailPos c)).toRingHom.comp
          (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_taylorSubst (ℕ ⊕ ℕ) R)).toRingHom) :=
  rfl

/-- Negative Miwa shift homomorphism on `MvPowerSeries (ℕ ⊕ ℕ) R` with scale `c : R`. -/
def miwaShiftNeg (c : R) :
    MvPowerSeries (ℕ ⊕ ℕ) R →+* PowerSeries (MvPowerSeries (ℕ ⊕ ℕ) R) :=
  (PowerSeries.map (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom).comp
    ((miwaShiftPos c).comp (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom)

/-- Defining formula for `AblowitzLadik.miwaShiftNeg`. -/
theorem miwaShiftNeg_def (c : R) :
    miwaShiftNeg c =
      (PowerSeries.map (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom).comp
        ((miwaShiftPos c).comp (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom) := rfl

private lemma miwaShiftPos_apply (c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    miwaShiftPos c f = MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R
      (MvPowerSeries.subst (miwaTailPos c)
        (MvPowerSeries.subst (MvPowerSeries.taylorSubst (ℕ ⊕ ℕ) R) f)) := by
  rw [miwaShiftPos_def]; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.substAlgHom_apply]; rfl

@[simp, grind =] theorem miwaShiftPos_C (c r : R) :
    miwaShiftPos c (MvPowerSeries.C r) = PowerSeries.C (MvPowerSeries.C r) := by
  change MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R
    (MvPowerSeries.substAlgHom (hasSubst_miwaTailPos c)
      (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_taylorSubst (ℕ ⊕ ℕ) R)
        (algebraMap R _ r))) = _
  rw [AlgHom.commutes, AlgHom.commutes]; exact MvPowerSeries.optionEquivLeft_C r

@[simp, grind =] theorem miwaShiftPos_X_inl (c : R) (j : ℕ) :
    miwaShiftPos c (MvPowerSeries.X (Sum.inl j)) =
      PowerSeries.C (MvPowerSeries.X (Sum.inl j)) +
        PowerSeries.C (MvPowerSeries.C (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹))) *
          PowerSeries.X ^ (j + 1) := by
  rw [miwaShiftPos_apply, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_taylorSubst (ℕ ⊕ ℕ) R),
    MvPowerSeries.taylorSubst_apply, MvPowerSeries.subst_add (hasSubst_miwaTailPos c),
    MvPowerSeries.subst_X (hasSubst_miwaTailPos c), MvPowerSeries.subst_X (hasSubst_miwaTailPos c)]
  change MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R (MvPowerSeries.X (some (Sum.inl j)) +
    MvPowerSeries.C (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) * MvPowerSeries.X none ^ (j + 1)) = _
  rw [map_add, map_mul, map_pow, MvPowerSeries.optionEquivLeft_X_some,
    MvPowerSeries.optionEquivLeft_C, MvPowerSeries.optionEquivLeft_X_none]

@[simp, grind =] theorem miwaShiftPos_X_inr (c : R) (j : ℕ) :
    miwaShiftPos c (MvPowerSeries.X (Sum.inr j)) = PowerSeries.C (MvPowerSeries.X (Sum.inr j)) := by
  rw [miwaShiftPos_apply, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_taylorSubst (ℕ ⊕ ℕ) R),
    MvPowerSeries.taylorSubst_apply, MvPowerSeries.subst_add (hasSubst_miwaTailPos c),
    MvPowerSeries.subst_X (hasSubst_miwaTailPos c), MvPowerSeries.subst_X (hasSubst_miwaTailPos c)]
  simp [miwaTailPos, miwaShiftTerm]

@[simp, grind =] theorem miwaShiftNeg_C (c r : R) :
    miwaShiftNeg c (MvPowerSeries.C r) = PowerSeries.C (MvPowerSeries.C r) := by
  change PowerSeries.map (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom
    (miwaShiftPos c (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.C r))) = _
  rw [MvPowerSeries.rename_C, miwaShiftPos_C, PowerSeries.map_C]
  exact congrArg PowerSeries.C (MvPowerSeries.rename_C _ r)

@[simp, grind =] theorem miwaShiftNeg_X_inl (c : R) (j : ℕ) :
    miwaShiftNeg c (MvPowerSeries.X (Sum.inl j)) = PowerSeries.C (MvPowerSeries.X (Sum.inl j)) := by
  change PowerSeries.map (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom
    (miwaShiftPos c (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.X (Sum.inl j)))) = _
  rw [MvPowerSeries.rename_X]
  change PowerSeries.map (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom
    (miwaShiftPos c (MvPowerSeries.X (Sum.inr j))) = _
  rw [miwaShiftPos_X_inr, PowerSeries.map_C]
  exact congrArg PowerSeries.C (by simp [MvPowerSeries.rename_X])

@[simp, grind =] theorem miwaShiftNeg_X_inr (c : R) (j : ℕ) :
    miwaShiftNeg c (MvPowerSeries.X (Sum.inr j)) =
      PowerSeries.C (MvPowerSeries.X (Sum.inr j)) +
        PowerSeries.C (MvPowerSeries.C (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹))) *
          PowerSeries.X ^ (j + 1) := by
  change PowerSeries.map (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom
    (miwaShiftPos c (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.X (Sum.inr j)))) = _
  rw [MvPowerSeries.rename_X]
  change PowerSeries.map (MvPowerSeries.rename (R := R) (Equiv.sumComm ℕ ℕ)).toRingHom
    (miwaShiftPos c (MvPowerSeries.X (Sum.inl j))) = _
  rw [miwaShiftPos_X_inl, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_C,
    PowerSeries.map_X]
  change PowerSeries.C (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.X (Sum.inl j))) +
    PowerSeries.C (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.C _)) * _ = _
  rw [MvPowerSeries.rename_X, MvPowerSeries.rename_C]; rfl

/-- Master Taylor--Hasse expansion for the coefficients of `AblowitzLadik.miwaShiftPos`. -/
theorem coeff_coeff_miwaShiftPos (c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) (n : ℕ)
    (a : (ℕ ⊕ ℕ) →₀ ℕ) :
    MvPowerSeries.coeff a (PowerSeries.coeff n (miwaShiftPos c f)) =
      ∑ v ∈ (finite_weighted_finsupp n).toFinset,
        MvPowerSeries.coeff a (MvPowerSeries.hasseDeriv (v.mapDomain Sum.inl) f) *
          v.prod (fun j k ↦ (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ k) := by
  classical
  rw [miwaShiftPos_apply, MvPowerSeries.coeff_coeff_optionEquivLeft,
    MvPowerSeries.coeff_subst (hasSubst_miwaTailPos c)]
  simp_rw [smul_eq_mul]
  rw [← finsum_comp_equiv Finsupp.sumFinsuppEquivProdFinsupp.symm]
  have hprod_uv : ∀ (u : (ℕ ⊕ ℕ) →₀ ℕ) (v : ℕ →₀ ℕ),
      ((u.sumElim (v.mapDomain Sum.inl)).prod fun t k ↦ miwaTailPos c t ^ k) =
        MvPowerSeries.monomial (u.optionElim (v.sum fun j k ↦ (j + 1) * k))
          (v.prod fun j k ↦ (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ k) := fun u v ↦ by
    rw [Finsupp.prod_sumElim]
    have hu : (u.prod fun s k ↦ (MvPowerSeries.X (some s) : MvPowerSeries (Option (ℕ ⊕ ℕ)) R) ^ k) =
        MvPowerSeries.monomial (u.optionElim 0) (1 : R) := by
      simp_rw [X_pow_eq_monomial_single]; rw [Finsupp.prod, MvPowerSeries.prod_monomial]
      have hsum : (∑ i ∈ u.support, Finsupp.single (some i) (u i)) = u.optionElim 0 := by
        ext x; rcases x with _ | s
        · simp
        · rw [Finsupp.optionElim_apply_some, ← Finsupp.applyAddHom_apply, map_sum]
          simp only [Finsupp.applyAddHom_apply]
          by_cases hs : s ∈ u.support
          · rw [Finset.sum_eq_single s
              (fun b _ hbs ↦ Finsupp.single_eq_of_ne (by simp [Ne.symm hbs]))
              (fun h ↦ absurd hs h)]; simp
          · rw [Finsupp.notMem_support_iff.mp hs]
            exact Finset.sum_eq_zero fun b hb ↦
              Finsupp.single_eq_of_ne (by have : b ≠ s := fun h ↦ hs (h ▸ hb); simp [Ne.symm this])
      rw [hsum, Finset.prod_const_one]
    have hv : ((v.mapDomain Sum.inl).prod fun s k ↦ miwaShiftTerm c s ^ k) =
        MvPowerSeries.monomial (Finsupp.single none (v.sum fun j k ↦ (j + 1) * k))
          (v.prod fun j k ↦ (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ k) := by
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      have hterm : ∀ j ∈ v.support, miwaShiftTerm c (Sum.inl j) ^ v j =
          MvPowerSeries.monomial (Finsupp.single none ((j + 1) * v j))
            ((c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ v j) := fun j _ ↦ by
        rw [miwaShiftTerm, mul_pow, ← map_pow, ← pow_mul, C_mul_X_pow_eq_monomial]
      rw [Finsupp.prod, Finset.prod_congr rfl hterm, MvPowerSeries.prod_monomial]
      have hs : (∑ j ∈ v.support, Finsupp.single (none : Option (ℕ ⊕ ℕ)) ((j + 1) * v j)) =
          Finsupp.single none (v.sum fun j k ↦ (j + 1) * k) := by
        ext x; rcases x with _ | s <;> simp [Finsupp.sum]
      rw [hs]; rfl
    change (u.prod fun s k ↦ MvPowerSeries.X (some s) ^ k) *
      ((v.mapDomain Sum.inl).prod fun s k ↦ miwaShiftTerm c s ^ k) = _
    rw [hu, hv, MvPowerSeries.monomial_mul_monomial, one_mul]
    have hadd : u.optionElim 0 + Finsupp.single none (v.sum fun j k ↦ (j + 1) * k) =
        u.optionElim (v.sum fun j k ↦ (j + 1) * k) := by ext x; rcases x with _ | s <;> simp
    rw [hadd]
  let F : (((ℕ ⊕ ℕ) →₀ ℕ) × ((ℕ ⊕ ℕ) →₀ ℕ)) → R := fun p ↦
    MvPowerSeries.coeff (p.1.sumElim p.2)
      (MvPowerSeries.subst (MvPowerSeries.taylorSubst (ℕ ⊕ ℕ) R) f) *
      MvPowerSeries.coeff (a.optionElim n) ((p.1.sumElim p.2).prod fun t k ↦ miwaTailPos c t ^ k)
  change ∑ᶠ p, F p = _
  let S : Finset (((ℕ ⊕ ℕ) →₀ ℕ) × ((ℕ ⊕ ℕ) →₀ ℕ)) :=
    (finite_weighted_finsupp n).toFinset.image fun v ↦ (a, v.mapDomain Sum.inl)
  have hsupp : Function.support F ⊆ (S : Set _) := by
    rintro ⟨u, w⟩ hp; simp only [Function.mem_support] at hp
    have hnr : ∀ j, w (Sum.inr j) = 0 := fun j ↦ by
      by_contra hj; apply hp; simp only [F, Finsupp.prod_sumElim]
      have hz : (w.prod fun s k ↦ miwaTailPos c (Sum.inr s) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) (by
          simp [miwaTailPos, miwaShiftTerm, zero_pow hj])
      change _ * MvPowerSeries.coeff _ (_ * (w.prod fun s k ↦ miwaTailPos c (Sum.inr s) ^ k)) = 0
      rw [hz, mul_zero, map_zero, mul_zero]
    let v : ℕ →₀ ℕ := w.comapDomain Sum.inl Sum.inl_injective.injOn
    have hw : w = v.mapDomain Sum.inl := Eq.symm <|
      Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective w fun s hs ↦ by
        cases s with
        | inl j => exact ⟨j, rfl⟩
        | inr j => exact absurd (hnr j) (Finsupp.mem_support_iff.mp hs)
    rw [hw] at hp
    have hopt : u.optionElim (v.sum fun j k ↦ (j + 1) * k) = a.optionElim n := by
      by_contra hne; apply hp
      simp only [F, hprod_uv, MvPowerSeries.coeff_monomial_ne (Ne.symm hne), mul_zero]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v,
      by simpa using DFunLike.congr_fun hopt none,
      Prod.ext (by ext s; simpa using (DFunLike.congr_fun hopt (some s)).symm) hw.symm⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image (fun _ _ _ _ h ↦
    Finsupp.mapDomain_injective Sum.inl_injective (Prod.mk.inj h).2)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
  simp only [F, MvPowerSeries.coeff_subst_taylorSubst, hprod_uv, hv,
    MvPowerSeries.coeff_monomial_same]

/-- The `ζ^0` coefficient of `miwaShiftPos c f` recovers `f`. -/
@[simp] theorem constantCoeff_miwaShiftPos (c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    PowerSeries.constantCoeff (miwaShiftPos c f) = f := by
  classical
  ext a
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_miwaShiftPos,
    Finset.sum_eq_single (0 : ℕ →₀ ℕ)]
  · simp [MvPowerSeries.hasseDeriv_zero]
  · intro v hv hne; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hle : (j + 1) * v j ≤ v.sum (fun i k ↦ (i + 1) * k) :=
      Finset.single_le_sum (f := fun i ↦ (i + 1) * v i) (fun _ _ ↦ Nat.zero_le _) hj
    have : 0 < v j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj); nlinarith
  · intro h; exact absurd (by simp) h

/-- The `ζ^1` coefficient of `miwaShiftPos c f` is `C c * ∂_{z₁} f`. -/
@[simp] theorem coeff_one_miwaShiftPos (c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    PowerSeries.coeff 1 (miwaShiftPos c f) =
      MvPowerSeries.C c * MvPowerSeries.pderiv (Sum.inl 0) f := by
  classical
  ext a
  rw [coeff_coeff_miwaShiftPos, Finset.sum_eq_single (Finsupp.single 0 1)]
  · simp [Finsupp.prod_single_index, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_pderiv, mul_comm]
  · intro v hv hne; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv; exfalso; apply hne
    have hle : ∀ i, (i + 1) * v i ≤ 1 := fun i ↦ by
      have h1 : (i + 1) * v i ≤ v.sum (fun x k ↦ (x + 1) * k) := by
        by_cases hi : i ∈ v.support
        · exact Finset.single_le_sum (f := fun x ↦ (x + 1) * v x) (fun _ _ ↦ Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      omega
    have hzero : ∀ i ≠ 0, v i = 0 := fun i hi ↦ by
      have := hle i; have : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi; nlinarith
    have hv0 : v 0 = 1 := by
      have hsub : v.support ⊆ {0} := fun i hi ↦ by
        by_contra h; exact Finsupp.mem_support_iff.mp hi (hzero i (by simpa using h))
      have hsum : v.sum (fun i k ↦ (i + 1) * k) = v 0 := by
        rw [Finsupp.sum, Finset.sum_subset hsub (fun x _ hx ↦ by
          simp [Finsupp.notMem_support_iff.mp hx])]; simp
      omega
    ext i; by_cases hi : i = 0
    · subst hi; simp [hv0]
    · simp [Finsupp.single_eq_of_ne hi, hzero i hi]
  · intro h; exact absurd (by simp [Finsupp.sum_single_index]) h

/-- The `ζ^0` coefficient of `miwaShiftNeg c f` recovers `f`. -/
@[simp] theorem constantCoeff_miwaShiftNeg (c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    PowerSeries.constantCoeff (miwaShiftNeg c f) = f := by
  rw [miwaShiftNeg_def, RingHom.comp_apply, RingHom.comp_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_miwaShiftPos]
  ext d
  have hinv : (d.equivMapDomain (Equiv.sumComm ℕ ℕ)).equivMapDomain (Equiv.sumComm ℕ ℕ) = d := by
    ext x; cases x <;> simp
  have h1 := MvPowerSeries.coeff_equivMapDomain_rename (Equiv.sumComm ℕ ℕ)
    (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) f) (d.equivMapDomain (Equiv.sumComm ℕ ℕ))
  rw [hinv] at h1
  exact h1.trans (MvPowerSeries.coeff_equivMapDomain_rename (Equiv.sumComm ℕ ℕ) f d)

/-- The `ζ^1` coefficient of `miwaShiftNeg c f` is `C c * ∂_{z̃₁} f`. -/
@[simp] theorem coeff_one_miwaShiftNeg (c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    PowerSeries.coeff 1 (miwaShiftNeg c f) =
      MvPowerSeries.C c * MvPowerSeries.pderiv (Sum.inr 0) f := by
  rw [miwaShiftNeg_def, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_map,
    coeff_one_miwaShiftPos, map_mul]
  change MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.C c) *
      MvPowerSeries.rename (Equiv.sumComm ℕ ℕ)
        (MvPowerSeries.pderiv (Sum.inl 0) (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) f)) = _
  rw [MvPowerSeries.rename_C]; congr 1; ext d
  have hinv : (d.equivMapDomain (Equiv.sumComm ℕ ℕ)).equivMapDomain (Equiv.sumComm ℕ ℕ) = d := by
    ext x; cases x <;> simp
  have h1 := MvPowerSeries.coeff_equivMapDomain_rename (Equiv.sumComm ℕ ℕ)
    (MvPowerSeries.pderiv (Sum.inl 0) (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) f))
    (d.equivMapDomain (Equiv.sumComm ℕ ℕ))
  rw [hinv] at h1; rw [h1, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
  have h2 : d.equivMapDomain (Equiv.sumComm ℕ ℕ) + Finsupp.single (Sum.inl 0) 1 =
      (d + Finsupp.single (Sum.inr 0) 1).equivMapDomain (Equiv.sumComm ℕ ℕ) := by
    ext x; cases x <;> simp [Finsupp.single_apply]
  rw [h2, MvPowerSeries.coeff_equivMapDomain_rename]; simp

/-- Ring homomorphisms between commutative `ℚ`-algebras intertwine `miwaShiftPos`. -/
theorem map_miwaShiftPos {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) (c : R)
    (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    PowerSeries.map (MvPowerSeries.map φ) (miwaShiftPos c f) =
      miwaShiftPos (φ c) (MvPowerSeries.map φ f) := by
  ext n a
  rw [PowerSeries.coeff_map, MvPowerSeries.coeff_map, coeff_coeff_miwaShiftPos,
    coeff_coeff_miwaShiftPos, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_mul, MvPowerSeries.coeff_hasseDeriv, MvPowerSeries.coeff_hasseDeriv, map_mul,
    map_natCast, MvPowerSeries.coeff_map]
  congr 1; rw [Finsupp.prod, Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, map_mul, RingHom.map_rat_algebraMap]

/-- Ring homomorphisms between commutative `ℚ`-algebras intertwine `miwaShiftNeg`. -/
theorem map_miwaShiftNeg {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) (c : R)
    (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    PowerSeries.map (MvPowerSeries.map φ) (miwaShiftNeg c f) =
      miwaShiftNeg (φ c) (MvPowerSeries.map φ f) := by
  ext n d
  rw [PowerSeries.coeff_map, miwaShiftNeg_def, miwaShiftNeg_def, RingHom.comp_apply,
    RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_map]
  have hcomm : ∀ g : MvPowerSeries (ℕ ⊕ ℕ) R,
      MvPowerSeries.map φ (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) g) =
        MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.map φ g) := fun g ↦
    (MvPowerSeries.rename_map (Equiv.sumComm ℕ ℕ) φ g).symm
  change MvPowerSeries.coeff d
      (MvPowerSeries.map φ (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ)
        (PowerSeries.coeff n (miwaShiftPos c (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) f))))) =
    MvPowerSeries.coeff d
      (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ)
        (PowerSeries.coeff n (miwaShiftPos (φ c)
          (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.map φ f)))))
  rw [hcomm, ← PowerSeries.coeff_map, map_miwaShiftPos, hcomm]

end MiwaShift

section HirotaSystem

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The six Vekslerchik--Hirota bilinear equations for the Ablowitz--Ladik hierarchy over a
difference `ℚ`-algebra `(R, Λ)` with Miwa shift parameter `c : R`. -/
def IsHirotaSolution (Λ : R ≃+* R) (c : R) (τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R) : Prop :=
  PowerSeries.C τ * miwaShiftPos c τ - PowerSeries.C ρ * miwaShiftPos c σ =
    PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) τ) *
      PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c τ) ∧
  PowerSeries.C τ * miwaShiftPos c σ - PowerSeries.C σ * miwaShiftPos c τ =
    PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) τ) *
      PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c σ) ∧
  PowerSeries.C ρ * miwaShiftPos c τ - PowerSeries.C τ * miwaShiftPos c ρ =
    PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) ρ) *
      PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c τ) ∧
  PowerSeries.C τ * miwaShiftNeg c τ - PowerSeries.C ρ * miwaShiftNeg c σ =
    PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) τ) *
      PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c τ) ∧
  PowerSeries.C τ * miwaShiftNeg c σ - PowerSeries.C σ * miwaShiftNeg c τ =
    PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) τ) *
      PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c σ) ∧
  PowerSeries.C ρ * miwaShiftNeg c τ - PowerSeries.C τ * miwaShiftNeg c ρ =
    PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) ρ) *
      PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c τ)

/-- Defining formula for `AblowitzLadik.IsHirotaSolution`. -/
theorem isHirotaSolution_def (Λ : R ≃+* R) (c : R) (τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R) :
    IsHirotaSolution Λ c τ σ ρ =
      (PowerSeries.C τ * miwaShiftPos c τ - PowerSeries.C ρ * miwaShiftPos c σ =
        PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c τ) ∧
      PowerSeries.C τ * miwaShiftPos c σ - PowerSeries.C σ * miwaShiftPos c τ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c σ) ∧
      PowerSeries.C ρ * miwaShiftPos c τ - PowerSeries.C τ * miwaShiftPos c ρ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) ρ) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c τ) ∧
      PowerSeries.C τ * miwaShiftNeg c τ - PowerSeries.C ρ * miwaShiftNeg c σ =
        PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c τ) ∧
      PowerSeries.C τ * miwaShiftNeg c σ - PowerSeries.C σ * miwaShiftNeg c τ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c σ) ∧
      PowerSeries.C ρ * miwaShiftNeg c τ - PowerSeries.C τ * miwaShiftNeg c ρ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) ρ) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c τ)) := rfl

/-- Unpacked characterization of `AblowitzLadik.IsHirotaSolution`. -/
@[simp, grind =]
theorem isHirotaSolution_iff (Λ : R ≃+* R) (c : R) (τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R) :
    IsHirotaSolution Λ c τ σ ρ ↔
      PowerSeries.C τ * miwaShiftPos c τ - PowerSeries.C ρ * miwaShiftPos c σ =
        PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c τ) ∧
      PowerSeries.C τ * miwaShiftPos c σ - PowerSeries.C σ * miwaShiftPos c τ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c σ) ∧
      PowerSeries.C ρ * miwaShiftPos c τ - PowerSeries.C τ * miwaShiftPos c ρ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) ρ) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) (miwaShiftPos c τ) ∧
      PowerSeries.C τ * miwaShiftNeg c τ - PowerSeries.C ρ * miwaShiftNeg c σ =
        PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c τ) ∧
      PowerSeries.C τ * miwaShiftNeg c σ - PowerSeries.C σ * miwaShiftNeg c τ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) τ) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c σ) ∧
      PowerSeries.C ρ * miwaShiftNeg c τ - PowerSeries.C τ * miwaShiftNeg c ρ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) ρ) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) (miwaShiftNeg c τ) := Iff.rfl

/-- Shift-product identity `Λ(τ) * Λ⁻¹(τ) = τ ^ 2 - σ * ρ` extracted at `ζ^0` from (Ha). -/
theorem IsHirotaSolution.tau_shift_mul {Λ : R ≃+* R} {c : R}
    {τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R} (h : IsHirotaSolution Λ c τ σ ρ) :
    MvPowerSeries.map (Λ : R →+* R) τ * MvPowerSeries.map (Λ.symm : R →+* R) τ =
      τ ^ 2 - σ * ρ := by
  have h0 := congrArg (PowerSeries.coeff 0) h.1
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_miwaShiftPos] at h0
  linear_combination -h0

/-- Extracting the `ζ^1` coefficients of the Vekslerchik--Hirota equations yields the
Ablowitz--Ladik differential-difference system for `a = σ * τ⁻¹` and `b = ρ * τ⁻¹`. -/
theorem IsHirotaSolution.ablowitzLadik_system {Λ : R ≃+* R} {c : R}
    {τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R} (h : IsHirotaSolution Λ c τ σ ρ) (hτ : IsUnit τ) :
    let a : MvPowerSeries (ℕ ⊕ ℕ) R := σ * ↑hτ.unit⁻¹
    let b : MvPowerSeries (ℕ ⊕ ℕ) R := ρ * ↑hτ.unit⁻¹
    MvPowerSeries.C c *
        (MvPowerSeries.pderiv (Sum.inl 0) a + MvPowerSeries.pderiv (Sum.inr 0) a) =
      (MvPowerSeries.map (Λ : R →+* R) a + MvPowerSeries.map (Λ.symm : R →+* R) a) *
        (1 - a * b) ∧
    MvPowerSeries.C c *
        (MvPowerSeries.pderiv (Sum.inl 0) b + MvPowerSeries.pderiv (Sum.inr 0) b) =
      -(MvPowerSeries.map (Λ : R →+* R) b + MvPowerSeries.map (Λ.symm : R →+* R) b) *
        (1 - a * b) := by
  intro a b
  set u := hτ.unit; set ui : MvPowerSeries (ℕ ⊕ ℕ) R := ↑u⁻¹
  have hu : (u : MvPowerSeries (ℕ ⊕ ℕ) R) = τ := hτ.unit_spec
  have hmul : τ * ui = 1 := by rw [← hu]; exact u.mul_inv
  have hL : MvPowerSeries.map (Λ : R →+* R) τ * MvPowerSeries.map (Λ : R →+* R) ui = 1 := by
    rw [← map_mul, hmul, map_one]
  have hLi : MvPowerSeries.map (Λ.symm : R →+* R) τ *
      MvPowerSeries.map (Λ.symm : R →+* R) ui = 1 := by rw [← map_mul, hmul, map_one]
  have h1ab : 1 - a * b =
      MvPowerSeries.map (Λ : R →+* R) τ * MvPowerSeries.map (Λ.symm : R →+* R) τ * ui ^ 2 := by
    dsimp only [a, b]; linear_combination -(1 + τ * ui) * hmul - ui ^ 2 * h.tau_shift_mul
  have hpderiv_quot : ∀ (i : ℕ ⊕ ℕ) (x : MvPowerSeries (ℕ ⊕ ℕ) R),
      MvPowerSeries.pderiv i (x * ui) =
        (τ * MvPowerSeries.pderiv i x - x * MvPowerSeries.pderiv i τ) * ui ^ 2 := fun i x ↦ by
    have hinv : MvPowerSeries.pderiv i ui = -ui ^ 2 * MvPowerSeries.pderiv i τ := by
      simp [ui, hu, neg_mul]
    rw [Derivation.leibniz, hinv, smul_eq_mul, smul_eq_mul]
    linear_combination -ui * MvPowerSeries.pderiv i x * hmul
  have hHb := congrArg (PowerSeries.coeff 1) h.2.1
  have hHc := congrArg (PowerSeries.coeff 1) h.2.2.1
  have hHe := congrArg (PowerSeries.coeff 1) h.2.2.2.2.1
  have hHf := congrArg (PowerSeries.coeff 1) h.2.2.2.2.2
  simp only [map_sub, PowerSeries.coeff_C_mul, coeff_one_miwaShiftPos, coeff_one_miwaShiftNeg,
    mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map, constantCoeff_miwaShiftPos, constantCoeff_miwaShiftNeg]
    at hHb hHc hHe hHf
  constructor
  · rw [hpderiv_quot (Sum.inl 0) σ, hpderiv_quot (Sum.inr 0) σ, h1ab]
    dsimp only [a]; rw [map_mul, map_mul]
    linear_combination ui ^ 2 * (hHb + hHe) -
      MvPowerSeries.map (Λ.symm : R →+* R) τ * MvPowerSeries.map (Λ : R →+* R) σ * ui ^ 2 * hL -
      MvPowerSeries.map (Λ : R →+* R) τ * MvPowerSeries.map (Λ.symm : R →+* R) σ * ui ^ 2 * hLi
  · rw [hpderiv_quot (Sum.inl 0) ρ, hpderiv_quot (Sum.inr 0) ρ, h1ab]
    dsimp only [b]; rw [map_mul, map_mul]
    linear_combination -ui ^ 2 * (hHc + hHf) +
      MvPowerSeries.map (Λ.symm : R →+* R) τ * MvPowerSeries.map (Λ : R →+* R) ρ * ui ^ 2 * hL +
      MvPowerSeries.map (Λ : R →+* R) τ * MvPowerSeries.map (Λ.symm : R →+* R) ρ * ui ^ 2 * hLi

end HirotaSystem

/-! ### 2. Miwa-Shift Bäcklund Transformations and Bianchi Permutability -/

section MiwaBacklund

variable {R : Type*} [CommRing R]

/-- Recursive coefficient sequence of the positive Miwa-shift Bäcklund series `miwaPosA`. -/
def miwaPosACoeff (Λ : R ≃+* R) (a b : R) : ℕ → R
  | 0 => a
  | n + 1 =>
      Λ (miwaPosACoeff Λ a b n) -
        b * ∑ k : Fin (n + 1), miwaPosACoeff Λ a b k.1 * Λ (miwaPosACoeff Λ a b (n - k.1))

/-- Positive Miwa-shift Bäcklund transformation `a⁺(ζ)`. -/
def miwaPosA (Λ : R ≃+* R) (a b : R) : PowerSeries R := PowerSeries.mk (miwaPosACoeff Λ a b)

/-- Defining formula for `AblowitzLadik.miwaPosA`. -/
theorem miwaPosA_def (Λ : R ≃+* R) (a b : R) :
    miwaPosA Λ a b = PowerSeries.mk (miwaPosACoeff Λ a b) := rfl

/-- Positive Miwa-shift `q`-factor `q⁺(ζ) := 1 - C b * a⁺(ζ)`. -/
def miwaPosQ (Λ : R ≃+* R) (a b : R) : PowerSeries R := 1 - PowerSeries.C b * miwaPosA Λ a b

/-- Defining formula for `AblowitzLadik.miwaPosQ`. -/
theorem miwaPosQ_def (Λ : R ≃+* R) (a b : R) :
    miwaPosQ Λ a b = 1 - PowerSeries.C b * miwaPosA Λ a b := rfl

/-- Positive Miwa-shift Bäcklund transformation `b⁺(ζ) := C b - X * C (Λ⁻¹ b) * q⁺(ζ)`. -/
def miwaPosB (Λ : R ≃+* R) (a b : R) : PowerSeries R :=
  PowerSeries.C b - PowerSeries.X * PowerSeries.C (Λ.symm b) * miwaPosQ Λ a b

/-- Defining formula for `AblowitzLadik.miwaPosB`. -/
theorem miwaPosB_def (Λ : R ≃+* R) (a b : R) :
    miwaPosB Λ a b = PowerSeries.C b - PowerSeries.X * PowerSeries.C (Λ.symm b) * miwaPosQ Λ a b :=
  rfl

/-- Negative Miwa-shift Bäcklund transformation `a⁻(ζ) := miwaPosA Λ.symm a b`. -/
def miwaNegA (Λ : R ≃+* R) (a b : R) : PowerSeries R := miwaPosA Λ.symm a b

/-- Defining formula for `AblowitzLadik.miwaNegA`. -/
theorem miwaNegA_def (Λ : R ≃+* R) (a b : R) : miwaNegA Λ a b = miwaPosA Λ.symm a b := rfl

/-- Negative Miwa-shift `q`-factor `q⁻(ζ) := miwaPosQ Λ.symm a b`. -/
def miwaNegQ (Λ : R ≃+* R) (a b : R) : PowerSeries R := miwaPosQ Λ.symm a b

/-- Defining formula for `AblowitzLadik.miwaNegQ`. -/
theorem miwaNegQ_def (Λ : R ≃+* R) (a b : R) : miwaNegQ Λ a b = miwaPosQ Λ.symm a b := rfl

/-- Negative Miwa-shift Bäcklund transformation `b⁻(ζ) := miwaPosB Λ.symm a b`. -/
def miwaNegB (Λ : R ≃+* R) (a b : R) : PowerSeries R := miwaPosB Λ.symm a b

/-- Defining formula for `AblowitzLadik.miwaNegB`. -/
theorem miwaNegB_def (Λ : R ≃+* R) (a b : R) : miwaNegB Λ a b = miwaPosB Λ.symm a b := rfl

@[simp, grind =] theorem constantCoeff_miwaPosA (Λ : R ≃+* R) (a b : R) :
    PowerSeries.constantCoeff (miwaPosA Λ a b) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, miwaPosA_def, PowerSeries.coeff_mk,
    miwaPosACoeff]

@[simp, grind =] theorem constantCoeff_miwaPosQ (Λ : R ≃+* R) (a b : R) :
    PowerSeries.constantCoeff (miwaPosQ Λ a b) = 1 - a * b := by simp [miwaPosQ_def, mul_comm]

@[simp, grind =] theorem constantCoeff_miwaPosB (Λ : R ≃+* R) (a b : R) :
    PowerSeries.constantCoeff (miwaPosB Λ a b) = b := by simp [miwaPosB_def]

@[simp, grind =] theorem constantCoeff_miwaNegA (Λ : R ≃+* R) (a b : R) :
    PowerSeries.constantCoeff (miwaNegA Λ a b) = a := constantCoeff_miwaPosA Λ.symm a b

@[simp, grind =] theorem constantCoeff_miwaNegQ (Λ : R ≃+* R) (a b : R) :
    PowerSeries.constantCoeff (miwaNegQ Λ a b) = 1 - a * b := constantCoeff_miwaPosQ Λ.symm a b

@[simp, grind =] theorem constantCoeff_miwaNegB (Λ : R ≃+* R) (a b : R) :
    PowerSeries.constantCoeff (miwaNegB Λ a b) = b := constantCoeff_miwaPosB Λ.symm a b

/-- Defining functional equation `a⁺ = C a + X * q⁺ * map Λ a⁺`. -/
theorem miwaPosA_eq (Λ : R ≃+* R) (a b : R) :
    miwaPosA Λ a b = PowerSeries.C a + PowerSeries.X * miwaPosQ Λ a b *
      PowerSeries.map (Λ : R →+* R) (miwaPosA Λ a b) := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [miwaPosA_def, PowerSeries.coeff_mk, miwaPosACoeff, map_add, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero n), zero_add, mul_assoc, PowerSeries.coeff_succ_X_mul,
      miwaPosQ_def, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_map,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    simp [miwaPosA_def]

/-- Uniqueness of formal power series solutions to the positive Miwa Bäcklund equation. -/
theorem eq_miwaPosA_of_eq (Λ : R ≃+* R) (a b : R) {f : PowerSeries R}
    (hf : f = PowerSeries.C a +
      PowerSeries.X * (1 - PowerSeries.C b * f) * PowerSeries.map (Λ : R →+* R) f) :
    f = miwaPosA Λ a b := by
  ext n; induction n using Nat.strong_induction_on with | ind n ih =>
  cases n with
  | zero =>
    have h0 := congrArg PowerSeries.constantCoeff hf
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_mul, add_zero] at h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_miwaPosA]
  | succ n =>
    have hn := congrArg (PowerSeries.coeff (n + 1)) hf
    have hm := congrArg (PowerSeries.coeff (n + 1)) (miwaPosA_eq Λ a b)
    rw [miwaPosQ_def] at hm; rw [hn, hm]
    rw [map_add, map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      zero_add, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      sub_mul, sub_mul, one_mul, one_mul, map_sub, map_sub, mul_assoc, mul_assoc,
      PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ih n (Nat.lt_succ_self n)]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ih k (Finset.mem_range.mp hk),
      ih (n - k) (Nat.lt_succ_of_le (Nat.sub_le n k))]

/-- Naturality of `miwaPosA` under difference-ring homomorphisms. -/
theorem map_miwaPosA {S : Type*} [CommRing S] {Λ : R ≃+* R} {Λ' : S ≃+* S}
    (φ : R →+* S) (hφ : ∀ x, φ (Λ x) = Λ' (φ x)) (a b : R) :
    PowerSeries.map φ (miwaPosA Λ a b) = miwaPosA Λ' (φ a) (φ b) := by
  apply eq_miwaPosA_of_eq
  have h := congrArg (PowerSeries.map φ) (miwaPosA_eq Λ a b)
  simp only [miwaPosQ_def, map_add, map_mul, map_sub, map_one, PowerSeries.map_C,
    PowerSeries.map_X] at h
  have hcomm : PowerSeries.map φ (PowerSeries.map (Λ : R →+* R) (miwaPosA Λ a b)) =
      PowerSeries.map (Λ' : S →+* S) (PowerSeries.map φ (miwaPosA Λ a b)) := by ext n; simp [hφ]
  rwa [hcomm] at h

/-- Naturality of `miwaPosQ` under difference-ring homomorphisms. -/
theorem map_miwaPosQ {S : Type*} [CommRing S] {Λ : R ≃+* R} {Λ' : S ≃+* S}
    (φ : R →+* S) (hφ : ∀ x, φ (Λ x) = Λ' (φ x)) (a b : R) :
    PowerSeries.map φ (miwaPosQ Λ a b) = miwaPosQ Λ' (φ a) (φ b) := by
  simp [miwaPosQ_def, map_miwaPosA φ hφ]

/-- Naturality of `miwaPosB` under difference-ring homomorphisms. -/
theorem map_miwaPosB {S : Type*} [CommRing S] {Λ : R ≃+* R} {Λ' : S ≃+* S}
    (φ : R →+* S) (hφ : ∀ x, φ (Λ x) = Λ' (φ x)) (a b : R) :
    PowerSeries.map φ (miwaPosB Λ a b) = miwaPosB Λ' (φ a) (φ b) := by
  have hsymm : ∀ x, φ (Λ.symm x) = Λ'.symm (φ x) := fun x ↦ by
    apply Λ'.injective; rw [← hφ, Λ.apply_symm_apply, Λ'.apply_symm_apply]
  simp [miwaPosB_def, hsymm, map_miwaPosQ φ hφ]

/-- First telescoping identity `1 - a⁺ b⁺ = q⁺ * (1 + X * C (Λ⁻¹ b) * a⁺)`. -/
theorem one_sub_miwaPosA_mul_miwaPosB (Λ : R ≃+* R) (a b : R) :
    1 - miwaPosA Λ a b * miwaPosB Λ a b =
      miwaPosQ Λ a b * (1 + PowerSeries.X * PowerSeries.C (Λ.symm b) * miwaPosA Λ a b) := by
  rw [miwaPosB_def, miwaPosQ_def]; ring

/-- Second telescoping identity `C (1 - a b) = q⁺ * (1 + X * C b * map Λ a⁺)`. -/
theorem C_one_sub_mul_eq_miwaPosQ_mul (Λ : R ≃+* R) (a b : R) :
    PowerSeries.C (1 - a * b) = miwaPosQ Λ a b *
      (1 + PowerSeries.X * PowerSeries.C b * PowerSeries.map (Λ : R →+* R) (miwaPosA Λ a b)) := by
  have ha := miwaPosA_eq Λ a b
  have hq : miwaPosQ Λ a b = 1 - PowerSeries.C b * miwaPosA Λ a b := miwaPosQ_def Λ a b
  rw [map_sub, map_one, map_mul]; linear_combination PowerSeries.C b * ha - hq

/-- Shifted telescoping identity `q⁺ * C (Λ⁻¹ (1 - a b)) = (1 - a⁺ b⁺) * map Λ⁻¹ q⁺`. -/
theorem miwaPosQ_mul_C_symm_one_sub (Λ : R ≃+* R) (a b : R) :
    miwaPosQ Λ a b * PowerSeries.C (Λ.symm (1 - a * b)) =
      (1 - miwaPosA Λ a b * miwaPosB Λ a b) *
        PowerSeries.map (Λ.symm : R →+* R) (miwaPosQ Λ a b) := by
  have h := congrArg (PowerSeries.map (Λ.symm : R →+* R)) (C_one_sub_mul_eq_miwaPosQ_mul Λ a b)
  simp only [map_mul, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
    RingEquiv.coe_toRingHom] at h
  have hba : PowerSeries.map (Λ.symm : R →+* R)
      (PowerSeries.map (Λ : R →+* R) (miwaPosA Λ a b)) = miwaPosA Λ a b := by ext n; simp
  rw [hba] at h; rw [one_sub_miwaPosA_mul_miwaPosB, h]; ring

/-- Ring equivalence `PowerSeries R ≃+* PowerSeries R` induced by `Λ : R ≃+* R`. -/
def psShift (Λ : R ≃+* R) : PowerSeries R ≃+* PowerSeries R where
  toFun := PowerSeries.map (Λ : R →+* R)
  invFun := PowerSeries.map (Λ.symm : R →+* R)
  left_inv f := by ext n; simp
  right_inv f := by ext n; simp
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem psShift_symm (Λ : R ≃+* R) : (psShift Λ).symm = psShift Λ.symm :=
  RingEquiv.ext fun _ ↦ rfl

@[simp] theorem psShift_apply (Λ : R ≃+* R) (f : PowerSeries R) :
    psShift Λ f = PowerSeries.map (Λ : R →+* R) f := rfl

@[simp] theorem psShift_toRingHom (Λ : R ≃+* R) :
    (psShift Λ : PowerSeries R →+* PowerSeries R) = PowerSeries.map (Λ : R →+* R) :=
  RingHom.ext fun _ ↦ rfl

/-- Equivalence `Fin 2 ≃ Unit ⊕ Unit` sending `0 ↦ inr ()` and `1 ↦ inl ()`. -/
def finTwoEquivUnitSum : Fin 2 ≃ Unit ⊕ Unit where
  toFun | 0 => Sum.inr () | 1 => Sum.inl ()
  invFun | Sum.inr () => 0 | Sum.inl () => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

/-- Algebra isomorphism `PowerSeries (PowerSeries R) ≃ₐ[R] MvPowerSeries (Fin 2) R` sending inner
`X` to `X 0` and outer `X` to `X 1`. -/
def psEquiv01 (S : Type*) [CommRing S] :
    PowerSeries (PowerSeries S) ≃ₐ[S] MvPowerSeries (Fin 2) S :=
  (MvPowerSeries.sumAlgEquiv S Unit Unit).symm.trans
    (MvPowerSeries.renameEquiv S finTwoEquivUnitSum.symm)

/-- Swapped algebra isomorphism `PowerSeries (PowerSeries R) ≃ₐ[R] MvPowerSeries (Fin 2) R` sending
inner `X` to `X 1` and outer `X` to `X 0`. -/
def psEquiv10 (S : Type*) [CommRing S] :
    PowerSeries (PowerSeries S) ≃ₐ[S] MvPowerSeries (Fin 2) S :=
  (psEquiv01 S).trans (MvPowerSeries.renameEquiv S (Equiv.swap (0 : Fin 2) 1))

private lemma coeff_psEquiv01 (f : PowerSeries (PowerSeries R)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (psEquiv01 R f) =
      PowerSeries.coeff (d 0) (PowerSeries.coeff (d 1) f) := by
  change MvPowerSeries.coeff d (MvPowerSeries.rename finTwoEquivUnitSum.symm
    ((MvPowerSeries.sumAlgEquiv R Unit Unit).symm f)) = _
  have hd : d = (d.equivMapDomain finTwoEquivUnitSum).equivMapDomain finTwoEquivUnitSum.symm := by
    ext s; fin_cases s <;> simp [finTwoEquivUnitSum]
  conv_lhs => rw [hd]
  rw [MvPowerSeries.coeff_equivMapDomain_rename]
  have hsum : d.equivMapDomain finTwoEquivUnitSum =
      (Finsupp.single () (d 1)).sumElim (Finsupp.single () (d 0)) := by
    ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp [finTwoEquivUnitSum]
  rw [hsum, MvPowerSeries.coeff_sumAlgEquiv_symm]; rfl

private lemma rename_swap_toMvPowerSeries_zero (g : PowerSeries R) :
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (g.toMvPowerSeries 0) =
      g.toMvPowerSeries 1 := by
  rw [PowerSeries.toMvPowerSeries_apply, PowerSeries.toMvPowerSeries_apply]
  change (MvPowerSeries.rename (R := R) (Equiv.swap (0 : Fin 2) 1)).comp
    (MvPowerSeries.rename (fun _ : Unit ↦ (0 : Fin 2))) g = _
  rw [MvPowerSeries.rename_comp_rename]; rfl

private lemma rename_swap_toMvPowerSeries_one (g : PowerSeries R) :
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (g.toMvPowerSeries 1) =
      g.toMvPowerSeries 0 := by
  rw [PowerSeries.toMvPowerSeries_apply, PowerSeries.toMvPowerSeries_apply]
  change (MvPowerSeries.rename (R := R) (Equiv.swap (0 : Fin 2) 1)).comp
    (MvPowerSeries.rename (fun _ : Unit ↦ (1 : Fin 2))) g = _
  rw [MvPowerSeries.rename_comp_rename]; rfl

@[simp] theorem psEquiv01_C (g : PowerSeries R) :
    psEquiv01 R (PowerSeries.C g) = g.toMvPowerSeries (0 : Fin 2) := by
  ext d; rw [coeff_psEquiv01, PowerSeries.coeff_C, PowerSeries.coeff_toMvPowerSeries]
  have h0 : d = Finsupp.single (0 : Fin 2) (d 0) ↔ d 1 = 0 :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h 1, fun h ↦ by ext s; fin_cases s <;> simp [h]⟩
  by_cases h1 : d 1 = 0 <;> simp [h1, h0]

@[simp] theorem psEquiv01_X : psEquiv01 R (PowerSeries.X : PowerSeries (PowerSeries R)) =
    MvPowerSeries.X (1 : Fin 2) := by
  simp [psEquiv01, PowerSeries.X, MvPowerSeries.sumAlgEquiv_symm_X, finTwoEquivUnitSum]

@[simp] theorem psEquiv10_C (g : PowerSeries R) :
    psEquiv10 R (PowerSeries.C g) = g.toMvPowerSeries (1 : Fin 2) := by
  change MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (psEquiv01 R (PowerSeries.C g)) = _
  rw [psEquiv01_C, rename_swap_toMvPowerSeries_zero]

@[simp] theorem psEquiv10_X : psEquiv10 R (PowerSeries.X : PowerSeries (PowerSeries R)) =
    MvPowerSeries.X (0 : Fin 2) := by simp [psEquiv10]

theorem map_psEquiv01 {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries (PowerSeries R)) :
    MvPowerSeries.map φ (psEquiv01 R f) = psEquiv01 S (PowerSeries.map (PowerSeries.map φ) f) := by
  ext d; rw [MvPowerSeries.coeff_map, coeff_psEquiv01, coeff_psEquiv01]; simp

theorem map_psEquiv10 {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries (PowerSeries R)) :
    MvPowerSeries.map φ (psEquiv10 R f) = psEquiv10 S (PowerSeries.map (PowerSeries.map φ) f) := by
  change MvPowerSeries.map φ (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (psEquiv01 R f)) =
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1)
      (psEquiv01 S (PowerSeries.map (PowerSeries.map φ) f))
  rw [← MvPowerSeries.rename_map, map_psEquiv01]

private lemma coeff_X_mul_fin2 (i : Fin 2) (g : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * g) =
      if 0 < d i then MvPowerSeries.coeff (d - Finsupp.single i 1) g else 0 := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single i 1 ≤ d ↔ 0 < d i :=
    ⟨fun h ↦ by have := h i; simp at this; omega, fun h s ↦ by
      simp only [Finsupp.single_apply]; split_ifs with hs
      · subst hs; omega
      · exact Nat.zero_le _⟩
  by_cases hi : 0 < d i <;> simp [hi, hle]

/-- Formal divided difference `divDiff f ∈ MvPowerSeries (Fin 2) R` satisfying
`(X 0 - X 1) * divDiff f = f(X 0) - f(X 1)`. -/
def divDiff (f : PowerSeries R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ PowerSeries.coeff (d 0 + d 1 + 1) f

theorem divDiff_mul_X_sub (f : PowerSeries R) :
    (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * divDiff f =
      f.toMvPowerSeries 0 - f.toMvPowerSeries 1 := by
  ext d
  rw [sub_mul, map_sub, map_sub, coeff_X_mul_fin2, coeff_X_mul_fin2,
    PowerSeries.coeff_toMvPowerSeries, PowerSeries.coeff_toMvPowerSeries]
  have h0 : d = Finsupp.single (0 : Fin 2) (d 0) ↔ d 1 = 0 :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h 1, fun h ↦ by ext s; fin_cases s <;> simp [h]⟩
  have h1 : d = Finsupp.single (1 : Fin 2) (d 1) ↔ d 0 = 0 :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0, fun h ↦ by ext s; fin_cases s <;> simp [h]⟩
  rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0 <;>
    rcases Nat.eq_zero_or_pos (d 1) with hd1 | hd1
  · simp [hd0, hd1]
  · rw [ite_eq_right (by omega), ite_eq_left hd1, ite_eq_right (h0.mp.mt (Nat.ne_of_gt hd1)),
      ite_eq_left (h1.mpr hd0)]
    have h : ((d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0) +
        ((d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1) + 1 = d 1 := by simp [hd0]; omega
    change 0 - PowerSeries.coeff _ f = 0 - PowerSeries.coeff (d 1) f; rw [h]
  · rw [ite_eq_left hd0, ite_eq_right (by omega), ite_eq_left (h0.mpr hd1),
      ite_eq_right (h1.mp.mt (Nat.ne_of_gt hd0))]
    have h : ((d - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0) +
        ((d - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1) + 1 = d 0 := by simp [hd1]; omega
    change PowerSeries.coeff _ f - 0 = PowerSeries.coeff (d 0) f - 0; rw [h]
  · rw [ite_eq_left hd0, ite_eq_left hd1, ite_eq_right (h0.mp.mt (Nat.ne_of_gt hd1)),
      ite_eq_right (h1.mp.mt (Nat.ne_of_gt hd0))]
    have h : ((d - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0) +
        ((d - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1) + 1 =
        ((d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0) +
        ((d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1) + 1 := by simp; omega
    change PowerSeries.coeff _ f - PowerSeries.coeff _ f = 0 - 0; rw [h, sub_self, sub_self]

private lemma X_zero_sub_X_one_mul_cancel {g₁ g₂ : MvPowerSeries (Fin 2) R}
    (h : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * g₁ =
      (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * g₂) : g₁ = g₂ := by
  suffices ∀ g : MvPowerSeries (Fin 2) R,
      (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * g = 0 → g = 0 by
    exact sub_eq_zero.mp (this (g₁ - g₂) (by rw [mul_sub, h, sub_self]))
  intro g hg
  have hstep : ∀ i j,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) g = 0 := by
    intro i; induction i with
    | zero =>
      intro j
      have h0 := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) (j + 1))) hg
      rw [sub_mul, map_sub, map_zero, coeff_X_mul_fin2, coeff_X_mul_fin2] at h0
      have hsub : Finsupp.single (1 : Fin 2) (j + 1) - Finsupp.single 1 1 = Finsupp.single 1 j := by
        ext s; fin_cases s <;> simp
      rw [ite_eq_right (by simp), ite_eq_left (by simp), hsub, zero_sub, neg_eq_zero] at h0
      simpa using h0
    | succ i ih =>
      intro j
      let d : Fin 2 →₀ ℕ := Finsupp.single 0 (i + 1) + Finsupp.single 1 (j + 1)
      have h0 := congrArg (MvPowerSeries.coeff d) hg
      rw [sub_mul, map_sub, map_zero, coeff_X_mul_fin2, coeff_X_mul_fin2] at h0
      have hd0 : d - Finsupp.single 0 1 = Finsupp.single 0 i + Finsupp.single 1 (j + 1) := by
        ext s; fin_cases s <;> simp [d]
      have hd1 : d - Finsupp.single 1 1 = Finsupp.single 0 (i + 1) + Finsupp.single 1 j := by
        ext s; fin_cases s <;> simp [d]
      rw [ite_eq_left (by simp [d]), ite_eq_left (by simp [d]), hd0, hd1, ih (j + 1), zero_sub,
        neg_eq_zero] at h0
      exact h0
  ext d; have hd : d = Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) := by
    ext s; fin_cases s <;> simp
  rw [hd, hstep, map_zero]

private lemma eq_psEquiv01_miwaPosA (Λ : R ≃+* R) (a b : PowerSeries R)
    {u : MvPowerSeries (Fin 2) R}
    (hu : u = a.toMvPowerSeries 0 + MvPowerSeries.X 1 * (1 - b.toMvPowerSeries 0 * u) *
      MvPowerSeries.map (Λ : R →+* R) u) :
    u = psEquiv01 R (miwaPosA (psShift Λ) a b) := by
  refine (AlgEquiv.symm_apply_eq (psEquiv01 R)).mp (eq_miwaPosA_of_eq _ _ _ ?_)
  apply (psEquiv01 R).injective
  have hm : psEquiv01 R (PowerSeries.map (psShift Λ : PowerSeries R →+* PowerSeries R)
      ((psEquiv01 R).symm u)) = MvPowerSeries.map (Λ : R →+* R) u := by
    rw [psShift_toRingHom, ← map_psEquiv01 (Λ : R →+* R), AlgEquiv.apply_symm_apply]
  rw [map_add, map_mul, map_mul, map_sub, map_one, map_mul, AlgEquiv.apply_symm_apply,
    psEquiv01_C, psEquiv01_C, psEquiv01_X, hm]
  exact hu

private lemma eq_psEquiv10_miwaPosA (Λ : R ≃+* R) (a b : PowerSeries R)
    {u : MvPowerSeries (Fin 2) R}
    (hu : u = a.toMvPowerSeries 1 + MvPowerSeries.X 0 * (1 - b.toMvPowerSeries 1 * u) *
      MvPowerSeries.map (Λ : R →+* R) u) :
    u = psEquiv10 R (miwaPosA (psShift Λ) a b) := by
  refine (AlgEquiv.symm_apply_eq (psEquiv10 R)).mp (eq_miwaPosA_of_eq _ _ _ ?_)
  apply (psEquiv10 R).injective
  have hm : psEquiv10 R (PowerSeries.map (psShift Λ : PowerSeries R →+* PowerSeries R)
      ((psEquiv10 R).symm u)) = MvPowerSeries.map (Λ : R →+* R) u := by
    rw [psShift_toRingHom, ← map_psEquiv10 (Λ : R →+* R), AlgEquiv.apply_symm_apply]
  rw [map_add, map_mul, map_mul, map_sub, map_one, map_mul, AlgEquiv.apply_symm_apply,
    psEquiv10_C, psEquiv10_C, psEquiv10_X, hm]
  exact hu

/-- **Positive--positive Bianchi permutability and `q`-cocycle**. -/
theorem miwaPos_comm_and_q_cocycle (Λ : R ≃+* R) {a b : R} (hab : IsUnit (1 - a * b)) :
    let a₁₂ := psEquiv01 R (miwaPosA (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let a₂₁ := psEquiv10 R (miwaPosA (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let b₁₂ := psEquiv01 R (miwaPosB (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let b₂₁ := psEquiv10 R (miwaPosB (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let q₁ := (miwaPosQ Λ a b).toMvPowerSeries (0 : Fin 2)
    let q₂ := (miwaPosQ Λ a b).toMvPowerSeries (1 : Fin 2)
    let q₁₂ := psEquiv01 R (miwaPosQ (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let q₂₁ := psEquiv10 R (miwaPosQ (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    (a₁₂ = a₂₁ ∧ b₁₂ = b₂₁) ∧
      MvPowerSeries.map (Λ.symm : R →+* R) q₁ * q₁₂ =
        MvPowerSeries.map (Λ.symm : R →+* R) q₂ * q₂₁ := by
  intro a₁₂ a₂₁ b₁₂ b₂₁ q₁ q₂ q₁₂ q₂₁
  set ζ₁ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
  set ζ₂ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
  set L := MvPowerSeries.map (σ := Fin 2) (Λ : R →+* R)
  set Li := MvPowerSeries.map (σ := Fin 2) (Λ.symm : R →+* R)
  set a₁ := (miwaPosA Λ a b).toMvPowerSeries (0 : Fin 2)
  set a₂ := (miwaPosA Λ a b).toMvPowerSeries (1 : Fin 2)
  set b₁ := (miwaPosB Λ a b).toMvPowerSeries (0 : Fin 2)
  set D := divDiff (PowerSeries.X * PowerSeries.map (Λ.symm : R →+* R) (miwaPosQ Λ a b))
  set N := divDiff
    (PowerSeries.X * PowerSeries.map (Λ.symm : R →+* R) (miwaPosQ Λ a b) * miwaPosA Λ a b)
  have hD_unit : IsUnit D := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (PowerSeries.coeff 1
      (PowerSeries.X * PowerSeries.map (Λ.symm : R →+* R) (miwaPosQ Λ a b)))
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_miwaPosQ]
    exact hab.map (Λ.symm : R →+* R)
  set Du := hD_unit.unit
  have hmul : D * (↑Du⁻¹ : MvPowerSeries (Fin 2) R) = 1 := by
    rw [← hD_unit.unit_spec]; exact Du.mul_inv
  have hLD_mul : L D * L (↑Du⁻¹ : MvPowerSeries (Fin 2) R) = 1 := by rw [← map_mul, hmul, map_one]
  have hL_Li : ∀ x, L (Li x) = x := fun x ↦ by ext d; simp [L, Li]
  have hD_diff : (ζ₁ - ζ₂) * D = ζ₁ * Li q₁ - ζ₂ * Li q₂ := by
    have h := divDiff_mul_X_sub
      (PowerSeries.X * PowerSeries.map (Λ.symm : R →+* R) (miwaPosQ Λ a b))
    simp only [map_mul, PowerSeries.toMvPowerSeries_X, ← PowerSeries.map_toMvPowerSeries] at h
    exact h
  have hN_diff : (ζ₁ - ζ₂) * N = ζ₁ * Li q₁ * a₁ - ζ₂ * Li q₂ * a₂ := by
    have h := divDiff_mul_X_sub
      (PowerSeries.X * PowerSeries.map (Λ.symm : R →+* R) (miwaPosQ Λ a b) * miwaPosA Λ a b)
    simp only [map_mul, PowerSeries.toMvPowerSeries_X, ← PowerSeries.map_toMvPowerSeries] at h
    exact h
  have hLD_diff : (ζ₁ - ζ₂) * L D = ζ₁ * q₁ - ζ₂ * q₂ := by
    have h := congrArg L hD_diff; simpa [ζ₁, ζ₂, L, hL_Li] using h
  have hLN_diff : (ζ₁ - ζ₂) * L N = a₁ - a₂ := by
    have h' : (ζ₁ - ζ₂) * L N = ζ₁ * q₁ * L a₁ - ζ₂ * q₂ * L a₂ := by
      simpa [ζ₁, ζ₂, L, hL_Li] using congrArg L hN_diff
    have ha1 := congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) (miwaPosA_eq Λ a b)
    have ha2 := congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2)) (miwaPosA_eq Λ a b)
    simp only [map_add, map_mul, PowerSeries.toMvPowerSeries_C, PowerSeries.toMvPowerSeries_X,
      ← PowerSeries.map_toMvPowerSeries] at ha1 ha2
    linear_combination h' - ha1 + ha2
  have hN_eq : N - D * a₁ = ζ₂ * Li q₂ * L N :=
    X_zero_sub_X_one_mul_cancel
      (by linear_combination hN_diff - a₁ * hD_diff - ζ₂ * Li q₂ * hLN_diff)
  have hq1_tel : (1 - b₁ * a₁) * Li q₁ = q₁ * MvPowerSeries.C (Λ.symm (1 - a * b)) := by
    have h := congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2))
      (miwaPosQ_mul_C_symm_one_sub Λ a b)
    simp only [map_mul (PowerSeries.toMvPowerSeries (0 : Fin 2)),
      map_sub (PowerSeries.toMvPowerSeries (0 : Fin 2)),
      map_one (PowerSeries.toMvPowerSeries (0 : Fin 2)),
      PowerSeries.toMvPowerSeries_C, ← PowerSeries.map_toMvPowerSeries] at h
    linear_combination -h
  have hq2_tel : Li q₂ * (1 + ζ₂ * MvPowerSeries.C (Λ.symm b) * a₂) =
      MvPowerSeries.C (Λ.symm (1 - a * b)) := by
    have h := congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2))
      (congrArg (PowerSeries.map (Λ.symm : R →+* R)) (C_one_sub_mul_eq_miwaPosQ_mul Λ a b))
    have hba : PowerSeries.map (Λ.symm : R →+* R) (PowerSeries.map (Λ : R →+* R) (miwaPosA Λ a b)) =
        miwaPosA Λ a b := by ext n; simp
    simp only [PowerSeries.map_C, map_mul, map_add, map_one, PowerSeries.map_X, hba,
      PowerSeries.toMvPowerSeries_C, PowerSeries.toMvPowerSeries_X,
      ← PowerSeries.map_toMvPowerSeries, RingEquiv.coe_toRingHom] at h
    exact h.symm
  have hb1_eq : b₁ = MvPowerSeries.C b - ζ₁ * MvPowerSeries.C (Λ.symm b) * q₁ := by
    simpa [b₁, ζ₁, q₁] using congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) (miwaPosB_def Λ a b)
  have hq2_def : q₂ = 1 - MvPowerSeries.C b * a₂ := by
    simpa [q₂, a₂] using congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2)) (miwaPosQ_def Λ a b)
  have hD_eq : D - b₁ * N = Li q₂ * L D := X_zero_sub_X_one_mul_cancel (by
    linear_combination hD_diff - b₁ * hN_diff - Li q₂ * hLD_diff + ζ₁ * hq1_tel -
      ζ₁ * q₁ * hq2_tel + ζ₂ * Li q₂ * a₂ * hb1_eq + ζ₂ * Li q₂ * hq2_def)
  have ha12_eq : a₁₂ = N * ↑Du⁻¹ := Eq.symm <| eq_psEquiv01_miwaPosA Λ _ _ (by
    have hq : 1 - b₁ * (N * ↑Du⁻¹) = Li q₂ * L D * ↑Du⁻¹ := by
      linear_combination -hmul + ↑Du⁻¹ * hD_eq
    rw [hq, map_mul]
    linear_combination a₁ * hmul + ↑Du⁻¹ * hN_eq - (ζ₂ * Li q₂ * L N * ↑Du⁻¹) * hLD_mul)
  have hq12_eq : q₁₂ = Li q₂ * L D * ↑Du⁻¹ := by
    have hqdef : q₁₂ = 1 - b₁ * a₁₂ := by
      simpa [q₁₂, b₁, a₁₂] using congrArg (psEquiv01 R)
        (miwaPosQ_def (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    rw [hqdef, ha12_eq]; linear_combination -hmul + ↑Du⁻¹ * hD_eq
  have hswap_div : ∀ f : PowerSeries R,
      MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (divDiff f) = divDiff f := fun f ↦ by
    ext d
    have h := MvPowerSeries.coeff_equivMapDomain_rename (Equiv.swap (0 : Fin 2) 1) (divDiff f)
      (d.equivMapDomain (Equiv.swap (0 : Fin 2) 1))
    have hinv : (d.equivMapDomain (Equiv.swap (0 : Fin 2) 1)).equivMapDomain
        (Equiv.swap (0 : Fin 2) 1) = d := by ext s; fin_cases s <;> simp
    rw [hinv] at h; rw [h]; change PowerSeries.coeff _ f = PowerSeries.coeff _ f
    congr 1; simp [add_comm]
  have hswap_D : MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) D = D := hswap_div _
  have hswap_N : MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) N = N := hswap_div _
  have hswap_Du :
      MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (↑Du⁻¹ : MvPowerSeries (Fin 2) R) =
      ↑Du⁻¹ := by
    have h1 : D * MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ↑Du⁻¹ = 1 := by
      rw [← hswap_D, ← map_mul, hmul, map_one]
    linear_combination -MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ↑Du⁻¹ * hmul + ↑Du⁻¹ * h1
  have hswap_L : ∀ g, MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (L g) =
      L (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) g) :=
    MvPowerSeries.rename_map (Equiv.swap (0 : Fin 2) 1) (Λ : R →+* R)
  have hswap_Li : ∀ g, MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (Li g) =
      Li (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) g) :=
    MvPowerSeries.rename_map (Equiv.swap (0 : Fin 2) 1) (Λ.symm : R →+* R)
  have hswap_a12 : a₂₁ = a₁₂ := by
    change MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) a₁₂ = a₁₂
    rw [ha12_eq, map_mul, hswap_N, hswap_Du]
  have hq21_eq : q₂₁ = Li q₁ * L D * ↑Du⁻¹ := by
    change MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) q₁₂ = _
    rw [hq12_eq, map_mul, map_mul, hswap_Li, rename_swap_toMvPowerSeries_one, hswap_L, hswap_D,
      hswap_Du]
  have hcocycle : Li q₁ * q₁₂ = Li q₂ * q₂₁ := by rw [hq12_eq, hq21_eq]; ring
  have hsum_q : ζ₁ * q₁ + ζ₂ * q₁₂ = ζ₂ * q₂ + ζ₁ * q₂₁ := by
    have hcancel : ∀ x y : MvPowerSeries (Fin 2) R, D * x = D * y → x = y := fun x y hxy ↦ by
      linear_combination (y - x) * hmul + ↑Du⁻¹ * hxy
    apply hcancel; apply X_zero_sub_X_one_mul_cancel
    have h1 : D * q₁₂ = Li q₂ * L D := by rw [hq12_eq]; linear_combination Li q₂ * L D * hmul
    have h2 : D * q₂₁ = Li q₁ * L D := by rw [hq21_eq]; linear_combination Li q₁ * L D * hmul
    linear_combination (ζ₁ * q₁ - ζ₂ * q₂) * hD_diff + (ζ₂ * Li q₂ - ζ₁ * Li q₁) * hLD_diff +
      (ζ₁ - ζ₂) * ζ₂ * h1 - (ζ₁ - ζ₂) * ζ₁ * h2
  have hb12_eq : b₁₂ = MvPowerSeries.C b - MvPowerSeries.C (Λ.symm b) * (ζ₁ * q₁ + ζ₂ * q₁₂) +
      ζ₁ * ζ₂ * MvPowerSeries.C (Λ.symm (Λ.symm b)) * (Li q₁ * q₁₂) := by
    have hbdef : b₁₂ = b₁ - ζ₂ * Li b₁ * q₁₂ := by
      have h := congrArg (psEquiv01 R) (miwaPosB_def (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
      simp only [map_sub, map_mul, psEquiv01_C, psEquiv01_X, psShift_symm, psShift_apply] at h
      rwa [← PowerSeries.map_toMvPowerSeries] at h
    have hLib1 : Li b₁ = MvPowerSeries.C (Λ.symm b) -
        ζ₁ * MvPowerSeries.C (Λ.symm (Λ.symm b)) * Li q₁ := by
      simpa [Li, ζ₁] using congrArg Li hb1_eq
    rw [hbdef, hLib1, hb1_eq]; ring
  have hb21_eq : b₂₁ = b₁₂ := by
    change MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) b₁₂ = b₁₂
    rw [hb12_eq, map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_add, map_mul,
      map_mul, MvPowerSeries.rename_C, MvPowerSeries.rename_C, MvPowerSeries.rename_C,
      MvPowerSeries.rename_X, MvPowerSeries.rename_X, hswap_Li, rename_swap_toMvPowerSeries_zero]
    change MvPowerSeries.C b - MvPowerSeries.C (Λ.symm b) * (ζ₂ * q₂ + ζ₁ * q₂₁) +
      ζ₂ * ζ₁ * MvPowerSeries.C (Λ.symm (Λ.symm b)) * (Li q₂ * q₂₁) = _
    rw [← hsum_q, ← hcocycle]; ring
  exact ⟨⟨hswap_a12.symm, hb21_eq.symm⟩, hcocycle⟩

/-- **Positive--positive Bianchi permutability** on `(a, b)`. -/
theorem miwaPos_comm (Λ : R ≃+* R) {a b : R} (hab : IsUnit (1 - a * b)) :
    psEquiv01 R (miwaPosA (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) =
      psEquiv10 R (miwaPosA (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) ∧
    psEquiv01 R (miwaPosB (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) =
      psEquiv10 R (miwaPosB (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) :=
  (miwaPos_comm_and_q_cocycle Λ hab).1

/-- **Positive--positive `q`-cocycle identity** `Λ⁻¹(q₁) * q₁₂ = Λ⁻¹(q₂) * q₂₁`. -/
theorem miwaPos_q_cocycle (Λ : R ≃+* R) {a b : R} (hab : IsUnit (1 - a * b)) :
    MvPowerSeries.map (Λ.symm : R →+* R) ((miwaPosQ Λ a b).toMvPowerSeries (0 : Fin 2)) *
        psEquiv01 R (miwaPosQ (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) =
      MvPowerSeries.map (Λ.symm : R →+* R) ((miwaPosQ Λ a b).toMvPowerSeries (1 : Fin 2)) *
        psEquiv10 R (miwaPosQ (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) :=
  (miwaPos_comm_and_q_cocycle Λ hab).2

/-- **Negative--negative Bianchi permutability** on `(a, b)`. -/
theorem miwaNeg_comm (Λ : R ≃+* R) {a b : R} (hab : IsUnit (1 - a * b)) :
    psEquiv01 R (miwaNegA (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) =
      psEquiv10 R (miwaNegA (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) ∧
    psEquiv01 R (miwaNegB (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) =
      psEquiv10 R (miwaNegB (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) := by
  simp only [miwaNegA_def, miwaNegB_def, psShift_symm]; exact miwaPos_comm Λ.symm hab

/-- **Negative--negative `q`-cocycle identity** `Λ(q̃₁) * q̃₁₂ = Λ(q̃₂) * q̃₂₁`. -/
theorem miwaNeg_q_cocycle (Λ : R ≃+* R) {a b : R} (hab : IsUnit (1 - a * b)) :
    MvPowerSeries.map (Λ : R →+* R) ((miwaNegQ Λ a b).toMvPowerSeries (0 : Fin 2)) *
        psEquiv01 R (miwaNegQ (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) =
      MvPowerSeries.map (Λ : R →+* R) ((miwaNegQ Λ a b).toMvPowerSeries (1 : Fin 2)) *
        psEquiv10 R (miwaNegQ (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) := by
  simp only [miwaNegA_def, miwaNegB_def, miwaNegQ_def, psShift_symm]
  exact miwaPos_q_cocycle Λ.symm hab

/-- **Positive--negative Bianchi permutability and mixed `q`-cocycle**. -/
theorem miwaPos_miwaNeg_comm_and_q_cocycle (Λ : R ≃+* R) (a b : R) :
    let a₁₂ := psEquiv01 R (miwaNegA (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let a₂₁ := psEquiv10 R (miwaPosA (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b))
    let b₁₂ := psEquiv01 R (miwaNegB (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let b₂₁ := psEquiv10 R (miwaPosB (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b))
    let q₁ := (miwaPosQ Λ a b).toMvPowerSeries (0 : Fin 2)
    let q₂ := (miwaNegQ Λ a b).toMvPowerSeries (1 : Fin 2)
    let q₁₂ := psEquiv01 R (miwaNegQ (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b))
    let q₂₁ := psEquiv10 R (miwaPosQ (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b))
    (a₁₂ = a₂₁ ∧ b₁₂ = b₂₁) ∧
      q₁₂ * MvPowerSeries.map (Λ.symm : R →+* R) q₂₁ =
        q₁ * MvPowerSeries.map (Λ.symm : R →+* R) q₂ := by
  intro a₁₂ a₂₁ b₁₂ b₂₁ q₁ q₂ q₁₂ q₂₁
  set ζ₁ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
  set ζ₂ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
  set L := MvPowerSeries.map (σ := Fin 2) (Λ : R →+* R)
  set Li := MvPowerSeries.map (σ := Fin 2) (Λ.symm : R →+* R)
  set a₁ := (miwaPosA Λ a b).toMvPowerSeries (0 : Fin 2)
  set b₁ := (miwaPosB Λ a b).toMvPowerSeries (0 : Fin 2)
  set a₂ := (miwaNegA Λ a b).toMvPowerSeries (1 : Fin 2)
  set b₂ := (miwaNegB Λ a b).toMvPowerSeries (1 : Fin 2)
  set N₁ := a₁ + ζ₂ * Li a₂
  set D₁ := 1 + ζ₂ * MvPowerSeries.C b * Li a₂ - ζ₁ * ζ₂ * q₁
  set N₂ := a₂ + ζ₁ * L a₁
  set D₂ := 1 + ζ₁ * MvPowerSeries.C b * L a₁ - ζ₁ * ζ₂ * q₂
  have hD₁u : IsUnit D₁ := by rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp [D₁, ζ₁, ζ₂]
  have hD₂u : IsUnit D₂ := by rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp [D₂, ζ₁, ζ₂]
  set u₁ := hD₁u.unit; set u₂ := hD₂u.unit
  have hmul₁ : D₁ * (↑u₁⁻¹ : MvPowerSeries (Fin 2) R) = 1 := by
    rw [← hD₁u.unit_spec]; exact u₁.mul_inv
  have hmul₂ : D₂ * (↑u₂⁻¹ : MvPowerSeries (Fin 2) R) = 1 := by
    rw [← hD₂u.unit_spec]; exact u₂.mul_inv
  have hL_Li : ∀ x, L (Li x) = x := fun x ↦ by ext d; simp [L, Li]
  have hLi_L : ∀ x, Li (L x) = x := fun x ↦ by ext d; simp [L, Li]
  have ha1 : a₁ = MvPowerSeries.C a + ζ₁ * q₁ * L a₁ := by
    simpa [a₁, ζ₁, q₁, L, ← PowerSeries.map_toMvPowerSeries] using
      congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) (miwaPosA_eq Λ a b)
  have ha2 : a₂ = MvPowerSeries.C a + ζ₂ * q₂ * Li a₂ := by
    simpa [a₂, ζ₂, q₂, Li, miwaNegA_def, miwaNegQ_def, ← PowerSeries.map_toMvPowerSeries] using
      congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2)) (miwaPosA_eq Λ.symm a b)
  have hq1 : q₁ = 1 - MvPowerSeries.C b * a₁ := by
    simpa [q₁, a₁] using congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) (miwaPosQ_def Λ a b)
  have hq2 : q₂ = 1 - MvPowerSeries.C b * a₂ := by
    simpa [q₂, a₂, miwaNegA_def, miwaNegQ_def] using
      congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2)) (miwaPosQ_def Λ.symm a b)
  have hb1 : b₁ = MvPowerSeries.C b - ζ₁ * MvPowerSeries.C (Λ.symm b) * q₁ := by
    simpa [b₁, ζ₁, q₁] using congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) (miwaPosB_def Λ a b)
  have hb2 : b₂ = MvPowerSeries.C b - ζ₂ * MvPowerSeries.C (Λ b) * q₂ := by
    simpa [b₂, ζ₂, q₂, miwaNegB_def, miwaNegQ_def] using
      congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2)) (miwaPosB_def Λ.symm a b)
  have hLiq2 : Li q₂ = 1 - MvPowerSeries.C (Λ.symm b) * Li a₂ := by simpa [Li] using congrArg Li hq2
  have hLq1 : L q₁ = 1 - MvPowerSeries.C (Λ b) * L a₁ := by simpa [L] using congrArg L hq1
  have hLiD2 : Li D₂ = 1 + ζ₁ * MvPowerSeries.C (Λ.symm b) * a₁ - ζ₁ * ζ₂ * Li q₂ := by
    simp [D₂, Li, ζ₁, ζ₂, hLi_L]
  have hLD1 : L D₁ = 1 + ζ₂ * MvPowerSeries.C (Λ b) * a₂ - ζ₁ * ζ₂ * L q₁ := by
    simp [D₁, L, ζ₁, ζ₂, hL_Li]
  have hLiN2 : Li N₂ = Li a₂ + ζ₁ * a₁ := by simp [N₂, Li, ζ₁, hLi_L]
  have hLN1 : L N₁ = L a₁ + ζ₂ * a₂ := by simp [N₁, L, ζ₂, hL_Li]
  have hID1 : D₁ - b₁ * N₁ = q₁ * Li D₂ := by
    dsimp only [D₁, N₁]
    linear_combination -a₁ * hb1 - ζ₂ * Li a₂ * hb1 - q₁ * hLiD2 - hq1 + ζ₁ * ζ₂ * q₁ * hLiq2
  have hID2 : N₁ - D₁ * a₁ = ζ₂ * q₁ * Li N₂ := by
    dsimp only [D₁, N₁]; linear_combination -ζ₂ * Li a₂ * hq1 - ζ₂ * q₁ * hLiN2
  have hND : N₁ * D₂ = N₂ * D₁ := by
    dsimp only [N₁, D₁, N₂, D₂]
    linear_combination (1 - ζ₁ * ζ₂) * (ha1 - ha2) +
      (ζ₁ * L a₁ + ζ₁ * ζ₂ * a₂) * hq1 - (ζ₂ * Li a₂ + ζ₁ * ζ₂ * a₁) * hq2
  have hqD : q₁ * D₂ = q₂ * D₁ := by
    dsimp only [D₁, D₂]; linear_combination hq1 - hq2 - MvPowerSeries.C b * (ha1 - ha2)
  have hID1' : D₂ - b₂ * N₂ = q₂ * L D₁ := by
    dsimp only [D₂, N₂]
    linear_combination -a₂ * hb2 - ζ₁ * L a₁ * hb2 - q₂ * hLD1 - hq2 + ζ₁ * ζ₂ * q₂ * hLq1
  have hID2' : N₂ - D₂ * a₂ = ζ₁ * q₂ * L N₁ := by
    dsimp only [D₂, N₂]; linear_combination -ζ₁ * L a₁ * hq2 - ζ₁ * q₂ * hLN1
  have hu_eq : N₁ * (↑u₁⁻¹ : MvPowerSeries (Fin 2) R) = N₂ * ↑u₂⁻¹ := by
    linear_combination -(N₁ * ↑u₁⁻¹) * hmul₂ + (↑u₁⁻¹ * ↑u₂⁻¹) * hND + (N₂ * ↑u₂⁻¹) * hmul₁
  have hLiD2_mul : Li D₂ * Li (↑u₂⁻¹ : MvPowerSeries (Fin 2) R) = 1 := by
    rw [← map_mul, hmul₂, map_one]
  have hLD1_mul : L D₁ * L (↑u₁⁻¹ : MvPowerSeries (Fin 2) R) = 1 := by
    rw [← map_mul, hmul₁, map_one]
  have ha12_eq : a₁₂ = N₁ * ↑u₁⁻¹ := by
    dsimp only [a₁₂]; rw [miwaNegA_def, psShift_symm]
    refine Eq.symm <| eq_psEquiv01_miwaPosA Λ.symm _ _ ?_
    have hq : 1 - b₁ * (N₁ * ↑u₁⁻¹) = q₁ * Li D₂ * ↑u₁⁻¹ := by
      linear_combination -hmul₁ + ↑u₁⁻¹ * hID1
    change N₁ * ↑u₁⁻¹ = a₁ + ζ₂ * (1 - b₁ * (N₁ * ↑u₁⁻¹)) * Li (N₁ * ↑u₁⁻¹)
    rw [hq, hu_eq, map_mul, ← hu_eq]
    linear_combination a₁ * hmul₁ + ↑u₁⁻¹ * hID2 - (ζ₂ * q₁ * Li N₂ * ↑u₁⁻¹) * hLiD2_mul
  have ha21_eq : a₂₁ = N₂ * ↑u₂⁻¹ := Eq.symm <| eq_psEquiv10_miwaPosA Λ _ _ (by
    have hq : 1 - b₂ * (N₂ * ↑u₂⁻¹) = q₂ * L D₁ * ↑u₂⁻¹ := by
      linear_combination -hmul₂ + ↑u₂⁻¹ * hID1'
    change N₂ * ↑u₂⁻¹ = a₂ + ζ₁ * (1 - b₂ * (N₂ * ↑u₂⁻¹)) * L (N₂ * ↑u₂⁻¹)
    rw [hq, ← hu_eq, map_mul, hu_eq]
    linear_combination a₂ * hmul₂ + ↑u₂⁻¹ * hID2' - (ζ₁ * q₂ * L N₁ * ↑u₂⁻¹) * hLD1_mul)
  have hq12_eq : q₁₂ = q₁ * Li D₂ * ↑u₁⁻¹ := by
    have hqdef : q₁₂ = 1 - b₁ * a₁₂ := by
      dsimp only [q₁₂, a₁₂]; rw [miwaNegQ_def, miwaNegA_def, psShift_symm, miwaPosQ_def]; simp [b₁]
    rw [hqdef, ha12_eq]; linear_combination -hmul₁ + ↑u₁⁻¹ * hID1
  have hq21_eq : q₂₁ = q₂ * L D₁ * ↑u₂⁻¹ := by
    have hqdef : q₂₁ = 1 - b₂ * a₂₁ := by
      simpa [q₂₁, b₂, a₂₁] using congrArg (psEquiv10 R)
        (miwaPosQ_def (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b))
    rw [hqdef, ha21_eq]; linear_combination -hmul₂ + ↑u₂⁻¹ * hID1'
  have hcocycle : q₁₂ * Li q₂₁ = q₁ * Li q₂ := by
    rw [hq12_eq, hq21_eq, map_mul, map_mul, hLi_L]
    linear_combination q₁ * Li q₂ * (Li D₂ * Li ↑u₂⁻¹) * hmul₁ + q₁ * Li q₂ * hLiD2_mul
  have hb12_eq : b₁₂ = b₂₁ := by
    have hb12_def : b₁₂ = b₁ - ζ₂ * L b₁ * q₁₂ := by
      dsimp only [b₁₂, q₁₂]; rw [miwaNegB_def, miwaNegQ_def, psShift_symm, miwaPosB_def]
      simp only [map_sub, map_mul, psEquiv01_C, psEquiv01_X, psShift_symm, psShift_apply,
        RingEquiv.symm_symm]
      rw [← PowerSeries.map_toMvPowerSeries]
    have hb21_def : b₂₁ = b₂ - ζ₁ * Li b₂ * q₂₁ := by
      have h := congrArg (psEquiv10 R) (miwaPosB_def (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b))
      simp only [map_sub, map_mul, psEquiv10_C, psEquiv10_X, psShift_symm, psShift_apply] at h
      rwa [← PowerSeries.map_toMvPowerSeries] at h
    have hLb1 : L b₁ = MvPowerSeries.C (Λ b) - ζ₁ * MvPowerSeries.C b * L q₁ := by
      simpa [L, ζ₁] using congrArg L hb1
    have hLib2 : Li b₂ = MvPowerSeries.C (Λ.symm b) - ζ₂ * MvPowerSeries.C b * Li q₂ := by
      simpa [Li, ζ₂] using congrArg Li hb2
    have hmul_eq : D₁ * D₂ * b₁₂ = D₁ * D₂ * b₂₁ := by
      rw [hb12_def, hb21_def, hq12_eq, hq21_eq]
      have h1 : D₁ * D₂ * (b₁ - ζ₂ * L b₁ * (q₁ * Li D₂ * ↑u₁⁻¹)) =
          b₁ * D₁ * D₂ - ζ₂ * L b₁ * (q₁ * D₂) * Li D₂ := by
        linear_combination -(ζ₂ * L b₁ * q₁ * Li D₂ * D₂) * hmul₁
      have h2 : D₁ * D₂ * (b₂ - ζ₁ * Li b₂ * (q₂ * L D₁ * ↑u₂⁻¹)) =
          b₂ * D₁ * D₂ - ζ₁ * Li b₂ * (q₂ * D₁) * L D₁ := by
        linear_combination -(ζ₁ * Li b₂ * q₂ * L D₁ * D₁) * hmul₂
      rw [h1, h2, hqD]
      have hL1' : L D₁ = (1 - ζ₁ * ζ₂) + ζ₂ * MvPowerSeries.C (Λ b) * N₂ := by
        dsimp only [N₂]; linear_combination hLD1 - ζ₁ * ζ₂ * hLq1
      have hLi2' : Li D₂ = (1 - ζ₁ * ζ₂) + ζ₁ * MvPowerSeries.C (Λ.symm b) * N₁ := by
        dsimp only [N₁]; linear_combination hLiD2 - ζ₁ * ζ₂ * hLiq2
      have hD1' : D₁ = (1 - ζ₁ * ζ₂) + ζ₂ * MvPowerSeries.C b * Li N₂ := by
        dsimp only [D₁]; linear_combination -ζ₁ * ζ₂ * hq1 - ζ₂ * MvPowerSeries.C b * hLiN2
      have hD2' : D₂ = (1 - ζ₁ * ζ₂) + ζ₁ * MvPowerSeries.C b * L N₁ := by
        dsimp only [D₂]; linear_combination -ζ₁ * ζ₂ * hq2 - ζ₁ * MvPowerSeries.C b * hLN1
      have hmid : b₁ * D₁ * D₂ - b₂ * D₁ * D₂ =
          q₂ * D₁ * (-ζ₁ * MvPowerSeries.C (Λ.symm b) * D₁ + ζ₂ * MvPowerSeries.C (Λ b) * D₂) := by
        linear_combination D₁ * D₂ * hb1 - D₁ * D₂ * hb2 -
          ζ₁ * MvPowerSeries.C (Λ.symm b) * D₁ * hqD
      have hdiff : MvPowerSeries.C b * (ζ₂ * Li a₂ * N₂ - ζ₁ * L a₁ * N₁) + (N₂ - N₁) = 0 := by
        dsimp only [N₁, N₂]
        linear_combination -ha1 + ha2 - ζ₁ * L a₁ * hq1 + ζ₂ * Li a₂ * hq2
      have hbrack : -ζ₁ * MvPowerSeries.C (Λ.symm b) * D₁ + ζ₂ * MvPowerSeries.C (Λ b) * D₂ -
          ζ₂ * L b₁ * Li D₂ + ζ₁ * Li b₂ * L D₁ = 0 := by
        rw [hL1', hLi2', hD1', hD2', hLb1, hLib2]
        dsimp only [N₁, N₂] at hdiff ⊢
        linear_combination ζ₁ * ζ₂ * MvPowerSeries.C b * (1 - ζ₁ * ζ₂) * (hLq1 - hLiq2) +
          ζ₁ * ζ₂ * MvPowerSeries.C b * MvPowerSeries.C (Λ b) * hLN1 -
          ζ₁ * ζ₂ * MvPowerSeries.C b * MvPowerSeries.C (Λ.symm b) * hLiN2 +
          ζ₁ * ζ₂ * MvPowerSeries.C (Λ b) * MvPowerSeries.C (Λ.symm b) * hdiff +
          ζ₁ ^ 2 * ζ₂ * MvPowerSeries.C b * MvPowerSeries.C (Λ.symm b) * (a₁ + ζ₂ * Li a₂) * hLq1 -
          ζ₁ * ζ₂ ^ 2 * MvPowerSeries.C b * MvPowerSeries.C (Λ b) * (a₂ + ζ₁ * L a₁) * hLiq2
      linear_combination hmid + q₂ * D₁ * hbrack
    linear_combination (b₂₁ - b₁₂) * hmul₁ + (b₂₁ - b₁₂) * D₁ * ↑u₁⁻¹ * hmul₂ +
      ↑u₁⁻¹ * ↑u₂⁻¹ * hmul_eq
  exact ⟨⟨by rw [ha12_eq, ha21_eq, hu_eq], hb12_eq⟩, hcocycle⟩

/-- **Positive--negative Bianchi permutability** on `(a, b)`. -/
theorem miwaPos_miwaNeg_comm (Λ : R ≃+* R) (a b : R) :
    psEquiv01 R (miwaNegA (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) =
      psEquiv10 R (miwaPosA (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) ∧
    psEquiv01 R (miwaNegB (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) =
      psEquiv10 R (miwaPosB (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b)) :=
  (miwaPos_miwaNeg_comm_and_q_cocycle Λ a b).1

/-- **Positive--negative mixed `q`-cocycle identity**
`(1 - b₁ a₁₂̃) * Λ⁻¹(1 - b̃₂ a₂̃₁) = q₁ * Λ⁻¹(q̃₂)`. -/
theorem miwaPos_miwaNeg_q_cocycle (Λ : R ≃+* R) (a b : R) :
    psEquiv01 R (miwaNegQ (psShift Λ) (miwaPosA Λ a b) (miwaPosB Λ a b)) *
        MvPowerSeries.map (Λ.symm : R →+* R)
          (psEquiv10 R (miwaPosQ (psShift Λ) (miwaNegA Λ a b) (miwaNegB Λ a b))) =
      (miwaPosQ Λ a b).toMvPowerSeries (0 : Fin 2) *
        MvPowerSeries.map (Λ.symm : R →+* R) ((miwaNegQ Λ a b).toMvPowerSeries (1 : Fin 2)) :=
  (miwaPos_miwaNeg_comm_and_q_cocycle Λ a b).2

end MiwaBacklund

end AblowitzLadik
