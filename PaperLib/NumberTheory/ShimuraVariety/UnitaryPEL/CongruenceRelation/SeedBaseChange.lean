/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

/-!
# Root-Power Polynomial Transforms and Polarized Subgroup Restriction

Algebraic building blocks for cyclic and iterated base-change compatibility of characteristic
polynomials and polarized conjugate-self-dual representations:

1. **Adams / Root-Power Polynomial Transform (`rootPowPoly`)**:
   defines the degree-`f` root-power transform `P^(f)(X) = ∏_{α ∈ roots P} (X - α^f)` over a field
   `K`, proves basic properties (monicity, roots, degree, evaluation, multiplicativity, scaling,
   constant term, reversal compatibility, and functoriality under field homomorphisms), proves the
   divisibility `P ∣ (rootPowPoly f P).comp (X ^ f)`, and deduces non-commutative annihilation
   `eval₂ φ (x ^ f) (rootPowPoly f P) = 0` and `K`-algebra annihilation
   `aeval (x ^ f) (rootPowPoly f P) = 0`.
2. **Polarized Subgroup Restriction & Frobenius Power Laws**:
   restricts automorphisms `τ`, involutions, matrix representations `ρ : G →* GL N R`, and
   characters `χ : G →* Rˣ` to `τ`-stable subgroups `H ≤ G`, preserving continuity of `τ` and `χ`
   as well as `IsConjugateSelfDual` (including the involutive and self-dual `τ = 1` cases);
   deduces Frobenius power annihilation `aeval (ρ (s ^ f)) (rootPowPoly f P) = 0` and the
   determinant power law `(ρ (s ^ f)).det = (ρ s).det ^ f`.
3. **Transitivity of `rootPowPoly` and Cumulative Tower Degrees**:
   proves two-step transitivity `rootPowPoly f₂ (rootPowPoly f₁ P) = rootPowPoly (f₁ * f₂) P`,
   list `foldl` transitivity for monic polynomials over algebraically closed fields, and step
   recurrences for cumulative inertial degrees `towerDegree`.

## Main definitions

* `PaperLib.SeedBaseChange.rootPowPoly`: degree-`f` Adams / root-power transform
  `∏_{α ∈ roots P} (X - α^f)`.
* `PaperLib.SeedBaseChange.restrictAut`, `PaperLib.SeedBaseChange.restrictInvolution`,
  `PaperLib.SeedBaseChange.restrictRep`, `PaperLib.SeedBaseChange.restrictChar`:
  restriction of automorphisms, involutions, representations, and characters to `τ`-stable
  subgroups.
* `PaperLib.SeedBaseChange.towerDegree`: cumulative degree product `∏_{i < k} f i` along an
  `m`-step tower.

## Main results

* `PaperLib.SeedBaseChange.dvd_comp_X_pow_rootPowPoly`: `P ∣ (rootPowPoly f P).comp (X ^ f)`.
* `PaperLib.SeedBaseChange.eval₂_pow_rootPowPoly_eq_zero`,
  `PaperLib.SeedBaseChange.aeval_pow_rootPowPoly_eq_zero`: annihilation of `x ^ f` by
  `rootPowPoly f P`.
* `PaperLib.SeedBaseChange.isConjugateSelfDual_restrict`: subgroup restriction preserves
  `IsConjugateSelfDual`.
* `PaperLib.SeedBaseChange.aeval_frob_pow_rootPowPoly_eq_zero`,
  `PaperLib.SeedBaseChange.det_frob_pow_eq_pow`: Frobenius power annihilation and determinant
  power law.
* `PaperLib.SeedBaseChange.rootPowPoly_rootPowPoly`, `PaperLib.SeedBaseChange.rootPowPoly_foldl`,
  `PaperLib.SeedBaseChange.rootPowPoly_towerDegree_succ`: transitivity of `rootPowPoly`.

## Relation to the literature

Arthur–Clozel (1989), *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
Ann. of Math. Studies 120; Kottwitz (1992), *Points on some Shimura varieties over finite fields*,
JAMS 5; Harris–Taylor (2001), *The Geometry and Cohomology of Some Simple Shimura Varieties*,
Ann. of Math. Studies 151; Clozel–Harris–Taylor (2008), IHES 108; Bellaïche–Chenevier (2009),
Astérisque 324; Shin (2011), Ann. of Math. 173; Caraiani (2012), Duke Math. J. 161;
Barnet-Lamb–Gee–Geraghty–Taylor (2014), Ann. of Math. 179.
-/

open scoped Matrix Polynomial Topology

public section

noncomputable section

namespace PaperLib.SeedBaseChange

open GaloisLatticeReduction

/-! ## Section 1: Adams / Root-Power Polynomial Transform & Frobenius Power Law -/

section RootPowerTransform

/-- The degree-`f` Adams / root-power transform `P^(f)(X) = ∏_{α ∈ roots P} (X - α^f)` of a
polynomial `P` over a field `K`. -/
@[expose]
def rootPowPoly {K : Type*} [Field K] (f : ℕ) (P : Polynomial K) : Polynomial K :=
  ((P.roots.map fun α : K ↦ α ^ f).map fun β : K ↦ Polynomial.X - Polynomial.C β).prod

/-- `rootPowPoly f P` is always monic. -/
lemma monic_rootPowPoly {K : Type*} [Field K] (f : ℕ) (P : Polynomial K) :
    (rootPowPoly f P).Monic := by
  rw [rootPowPoly]
  exact Polynomial.monic_multiset_prod_of_monic _ _ fun q hq ↦ by
    rcases Multiset.mem_map.mp hq with ⟨β, -, rfl⟩
    exact Polynomial.monic_X_sub_C _

/-- The root multiset of `rootPowPoly f P` is `P.roots.map (· ^ f)`. -/
@[simp]
lemma roots_rootPowPoly {K : Type*} [Field K] (f : ℕ) (P : Polynomial K) :
    (rootPowPoly f P).roots = P.roots.map fun α : K ↦ α ^ f := by
  rw [rootPowPoly, Polynomial.roots_multiset_prod_X_sub_C]

/-- The natural degree of `rootPowPoly f P` equals `P.roots.card`. -/
lemma natDegree_rootPowPoly_eq_card_roots {K : Type*} [Field K] (f : ℕ) (P : Polynomial K) :
    (rootPowPoly f P).natDegree = P.roots.card := by
  rw [rootPowPoly, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]

/-- Over an algebraically closed field `K`, `rootPowPoly f P` has the same degree as `P`. -/
lemma natDegree_rootPowPoly {K : Type*} [Field K] [IsAlgClosed K] (f : ℕ) (P : Polynomial K) :
    (rootPowPoly f P).natDegree = P.natDegree := by
  rw [natDegree_rootPowPoly_eq_card_roots, IsAlgClosed.card_roots_eq_natDegree]


/-- Evaluation formula `(rootPowPoly f P).eval x = ∏_{α ∈ roots P} (x - α^f)`. -/
lemma eval_rootPowPoly {K : Type*} [Field K] (f : ℕ) (P : Polynomial K) (x : K) :
    (rootPowPoly f P).eval x = (P.roots.map fun α : K ↦ x - α ^ f).prod := by
  rw [rootPowPoly, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  simp [Function.comp_apply]

/-- At `f = 0`, `rootPowPoly 0 P = (X - 1) ^ P.roots.card`. -/
lemma rootPowPoly_zero {K : Type*} [Field K] (P : Polynomial K) :
    rootPowPoly 0 P = (Polynomial.X - 1) ^ P.roots.card := by
  rw [rootPowPoly, Multiset.map_map]
  have hfn : ((fun β : K ↦ Polynomial.X - Polynomial.C β) ∘ fun α : K ↦ α ^ 0) =
      fun _ : K ↦ Polynomial.X - 1 := by
    funext α
    simp
  rw [hfn, Multiset.map_const', Multiset.prod_replicate]

/-- Over an algebraically closed field `K`, `rootPowPoly 1 P = P` for every monic `P`. -/
lemma rootPowPoly_one {K : Type*} [Field K] [IsAlgClosed K] {P : Polynomial K} (hP : P.Monic) :
    rootPowPoly 1 P = P := by
  rw [rootPowPoly]
  have h1 : (P.roots.map fun α : K ↦ α ^ 1) = P.roots := by simp
  rw [h1]
  simpa [hP.leadingCoeff] using
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P)))

/-- Multiplicativity of `rootPowPoly`: for nonzero `P, Q`, `rootPowPoly f (P * Q) =
rootPowPoly f P * rootPowPoly f Q`. -/
theorem rootPowPoly_mul {K : Type*} [Field K] (f : ℕ) {P Q : Polynomial K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    rootPowPoly f (P * Q) = rootPowPoly f P * rootPowPoly f Q := by
  rw [rootPowPoly, rootPowPoly, rootPowPoly, Polynomial.roots_mul (mul_ne_zero hP hQ),
    Multiset.map_add, Multiset.map_add, Multiset.prod_add]

/-- On a split product `∏ i : Fin a, (X - C (α i))`, `rootPowPoly f` raises each root to the `f`-th
power: `rootPowPoly f (∏ i, (X - C (α i))) = ∏ i, (X - C (α i ^ f))`. -/
theorem rootPowPoly_prod_X_sub_C {K : Type*} [Field K] {a : ℕ} (f : ℕ) (α : Fin a → K) :
    rootPowPoly f (∏ i : Fin a, (Polynomial.X - Polynomial.C (α i))) =
      ∏ i : Fin a, (Polynomial.X - Polynomial.C (α i ^ f)) := by
  have hmult : (∏ i : Fin a, (Polynomial.X - Polynomial.C (α i))) =
      ((Finset.univ.val.map α).map fun r : K ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [rootPowPoly, hmult, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map,
    Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

/-- Multiplying `P` by a nonzero constant `c ≠ 0` leaves `rootPowPoly f` unchanged. -/
lemma rootPowPoly_C_mul {K : Type*} [Field K] (f : ℕ) {c : K} (hc : c ≠ 0) (P : Polynomial K) :
    rootPowPoly f (Polynomial.C c * P) = rootPowPoly f P := by
  by_cases hP : P = 0
  · subst hP; simp [rootPowPoly]
  · rw [rootPowPoly, rootPowPoly, Polynomial.roots_C_mul P hc]

/-- Scaling the roots of a monic polynomial `P` by `c` scales the roots of `rootPowPoly f P` by
`c ^ f`. -/
theorem rootPowPoly_scaleRoots {K : Type*} [Field K] [IsAlgClosed K] (f : ℕ) {P : Polynomial K}
    (hP : P.Monic) (c : K) :
    rootPowPoly f (P.scaleRoots c) = (rootPowPoly f P).scaleRoots (c ^ f) := by
  have hfac : P = (P.roots.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod := by
    simpa [hP.leadingCoeff] using
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
  have hscale_prod : ∀ (s : Multiset K) (r : K),
      (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod.scaleRoots r =
        (s.map fun α : K ↦ Polynomial.X - Polynomial.C (r * α)).prod := by
    intro s r
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, Polynomial.X_sub_C_scaleRoots, ih,
        mul_comm a r]
  have hsc : P.scaleRoots c = (P.roots.map fun α : K ↦ Polynomial.X - Polynomial.C (c * α)).prod :=
    by conv_lhs => rw [hfac]; exact hscale_prod P.roots c
  have hroots_sc : (P.scaleRoots c).roots = P.roots.map fun α : K ↦ c * α := by
    rw [hsc]
    have hrew : (P.roots.map fun α : K ↦ Polynomial.X - Polynomial.C (c * α)) =
        (P.roots.map fun α : K ↦ c * α).map fun β : K ↦ Polynomial.X - Polynomial.C β := by
      rw [Multiset.map_map]; rfl
    rw [hrew, Polynomial.roots_multiset_prod_X_sub_C]
  rw [rootPowPoly, rootPowPoly, hroots_sc, hscale_prod, Multiset.map_map, Multiset.map_map,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  simp only [Function.comp_apply, mul_pow]

/-- Constant term of `rootPowPoly f P`: for monic `P` over an algebraically closed field `K`,
`(rootPowPoly f P).coeff 0 = (-1) ^ P.natDegree * ((-1) ^ P.natDegree * P.coeff 0) ^ f`. -/
theorem coeff_rootPowPoly_zero {K : Type*} [Field K] [IsAlgClosed K] (f : ℕ) {P : Polynomial K}
    (hP : P.Monic) :
    (rootPowPoly f P).coeff 0 =
      (-1 : K) ^ P.natDegree * ((-1 : K) ^ P.natDegree * P.coeff 0) ^ f := by
  have hprod_roots : P.roots.prod = (-1 : K) ^ P.natDegree * P.coeff 0 := by
    have hfac : P = (P.roots.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod := by
      simpa [hP.leadingCoeff] using
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
    have hev : P.eval 0 = (P.roots.map fun α : K ↦ -α).prod := by
      conv_lhs => rw [hfac]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ by simp [Function.comp_apply]
    have hneg : (P.roots.map fun α : K ↦ -α).prod = (-1 : K) ^ P.roots.card * P.roots.prod := by
      have hrew : (P.roots.map fun α : K ↦ -α) = P.roots.map fun α : K ↦ (-1 : K) * α := by
        refine Multiset.map_congr rfl fun α _ ↦ by ring
      rw [hrew, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id']
    rw [Polynomial.coeff_zero_eq_eval_zero, hev, hneg, IsAlgClosed.card_roots_eq_natDegree]
    have hsign : (-1 : K) ^ P.natDegree * (-1 : K) ^ P.natDegree = 1 := by rw [← mul_pow]; simp
    calc P.roots.prod
        = ((-1 : K) ^ P.natDegree * (-1 : K) ^ P.natDegree) * P.roots.prod := by
            rw [hsign, one_mul]
      _ = (-1 : K) ^ P.natDegree * ((-1 : K) ^ P.natDegree * P.roots.prod) := by ring
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_rootPowPoly]
  have hrew : (P.roots.map fun α : K ↦ 0 - α ^ f) =
      P.roots.map fun α : K ↦ (-1 : K) * α ^ f := by
    refine Multiset.map_congr rfl fun α _ ↦ by ring
  rw [hrew, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    IsAlgClosed.card_roots_eq_natDegree, Multiset.prod_map_pow, Multiset.map_id', hprod_roots]

/-- **Reversal compatibility of `rootPowPoly`**: for monic `P` over an algebraically closed field
`K` with `P.coeff 0 ≠ 0`, `(rootPowPoly f P).reverse = C ((rootPowPoly f P).coeff 0) *
rootPowPoly f P.reverse`. -/
theorem rootPowPoly_reverse_eq_C_mul {K : Type*} [Field K] [IsAlgClosed K] (f : ℕ)
    {P : Polynomial K} (hP : P.Monic) (h0 : P.coeff 0 ≠ 0) :
    (rootPowPoly f P).reverse =
      Polynomial.C ((rootPowPoly f P).coeff 0) * rootPowPoly f P.reverse := by
  have hroots_ne : ∀ α ∈ P.roots, α ≠ 0 := by
    intro α hα hα0
    subst hα0
    have hr := Polynomial.isRoot_of_mem_roots hα
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at hr
    exact h0 hr
  have hrev_formula : ∀ (Q : Polynomial K), Q.Monic → (∀ α ∈ Q.roots, α ≠ 0) →
      Q.reverse = Polynomial.C (Q.coeff 0) *
        ((Q.roots.map fun α : K ↦ α⁻¹).map fun β : K ↦ Polynomial.X - Polynomial.C β).prod := by
    intro Q hQ hQne
    have hfac : Q = (Q.roots.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod := by
      simpa [hQ.leadingCoeff] using
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          (IsAlgClosed.card_roots_eq_natDegree (p := Q))).symm
    have hcoeff0 : Q.coeff 0 = (-1 : K) ^ Q.natDegree * Q.roots.prod := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      conv_lhs => rw [hfac]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      have hrew : (Q.roots.map ((Polynomial.eval 0) ∘ fun α : K ↦ Polynomial.X - Polynomial.C α)) =
          Q.roots.map fun α : K ↦ (-1 : K) * α := by
        refine Multiset.map_congr rfl fun α _ ↦ by simp [Function.comp_apply]
      rw [hrew, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id', IsAlgClosed.card_roots_eq_natDegree]
    have hdeg_s : ∀ s : Multiset K,
        (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod.natDegree ≤ s.card := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        calc ((Polynomial.X - Polynomial.C a) *
                (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod).natDegree
            ≤ (Polynomial.X - Polynomial.C a).natDegree +
                (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + s.card := Nat.add_le_add (Polynomial.natDegree_X_sub_C_le a) ih
          _ = s.card + 1 := Nat.add_comm 1 s.card
    have href_lin (a : K) (ha : a ≠ 0) :
        Polynomial.reflect 1 (Polynomial.X - Polynomial.C a) =
          Polynomial.C (-a) * (Polynomial.X - Polynomial.C a⁻¹) := by
      ext k
      rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_sub]
      rcases k with _ | _ | k
      · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]
        simp [Polynomial.coeff_X, mul_inv_cancel₀ ha]
      · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]
        simp [Polynomial.coeff_X]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < k + 2)]
        simp [Polynomial.coeff_X]
    have href_multiset : ∀ s : Multiset K, (∀ a ∈ s, a ≠ 0) →
        Polynomial.reflect s.card (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod =
          Polynomial.C ((-1 : K) ^ s.card * s.prod) *
            ((s.map fun α : K ↦ α⁻¹).map fun β : K ↦ Polynomial.X - Polynomial.C β).prod := by
      intro s hs
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
        have hs' : ∀ b ∈ s, b ≠ 0 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
        conv_lhs => rw [Nat.add_comm s.card 1]
        rw [Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_sub_C_le a) (hdeg_s s),
          href_lin a ha, ih hs', pow_succ]
        simp only [map_mul, map_neg, map_one, map_pow]
        ring
    rw [Polynomial.reverse, ← IsAlgClosed.card_roots_eq_natDegree (p := Q)]
    conv_lhs => arg 2; rw [hfac]
    rw [href_multiset Q.roots hQne, IsAlgClosed.card_roots_eq_natDegree, ← hcoeff0]
  have hQne : ∀ β ∈ (rootPowPoly f P).roots, β ≠ 0 := by
    intro β hβ
    rw [roots_rootPowPoly] at hβ
    rcases Multiset.mem_map.mp hβ with ⟨α, hα, rfl⟩
    exact pow_ne_zero f (hroots_ne α hα)
  have hPrev : P.reverse = Polynomial.C (P.coeff 0) *
      ((P.roots.map fun α : K ↦ α⁻¹).map fun β : K ↦ Polynomial.X - Polynomial.C β).prod :=
    hrev_formula P hP hroots_ne
  have hPrev_roots : P.reverse.roots = P.roots.map fun α : K ↦ α⁻¹ := by
    rw [hPrev, Polynomial.roots_C_mul _ h0, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hrev_formula (rootPowPoly f P) (monic_rootPowPoly f P) hQne, roots_rootPowPoly]
  conv_rhs => arg 2; rw [rootPowPoly, hPrev_roots]
  congr 3
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ ↦ by simp [Function.comp_apply, inv_pow]

/-- Functoriality of `rootPowPoly` along any field homomorphism `φ : K →+* L` from an
algebraically closed field `K` (in particular along `ιℓ : ℂ ≃+* PadicAlgCl ℓ`). -/
theorem map_rootPowPoly {K L : Type*} [Field K] [IsAlgClosed K] [Field L] (φ : K →+* L)
    (f : ℕ) {P : Polynomial K} (hP : P ≠ 0) :
    (rootPowPoly f P).map φ = rootPowPoly f (P.map φ) := by
  have hfac : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
  have hlc : φ P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hmap_prod (s : Multiset K) :
      ((s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod).map φ =
        ((s.map φ).map fun β : L ↦ Polynomial.X - Polynomial.C β).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun α _ ↦ by simp [Function.comp_apply]
  have hroots_map : (P.map φ).roots = P.roots.map φ := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, hmap_prod, Polynomial.roots_C_mul _ hlc,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [rootPowPoly, rootPowPoly, hroots_map, hmap_prod]
  congr 2
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ ↦ by simp [Function.comp_apply, map_pow]

/-- **Universal Divisibility Law for Adams / Root-Power Transforms**: over an algebraically closed
field `K`, every nonzero polynomial `P` divides `(rootPowPoly f P).comp (X ^ f)`. -/
theorem dvd_comp_X_pow_rootPowPoly {K : Type*} [Field K] [IsAlgClosed K] (f : ℕ)
    {P : Polynomial K} (hP : P ≠ 0) :
    P ∣ (rootPowPoly f P).comp (Polynomial.X ^ f) := by
  have hfac : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
  have hlc : IsUnit (Polynomial.C P.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)).map Polynomial.C
  have hcomp_prod : ∀ s : Multiset K,
      ((s.map fun α : K ↦ Polynomial.X - Polynomial.C (α ^ f)).prod).comp (Polynomial.X ^ f) =
        (s.map fun α : K ↦ Polynomial.X ^ f - Polynomial.C (α ^ f)).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ih]
  have hdvd_multiset : ∀ s : Multiset K,
      (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod ∣
        (s.map fun α : K ↦ Polynomial.X ^ f - Polynomial.C (α ^ f)).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => exact dvd_rfl
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      have hlin : Polynomial.X - Polynomial.C a ∣ Polynomial.X ^ f - Polynomial.C (a ^ f) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def])
      exact mul_dvd_mul hlin ih
  rw [rootPowPoly, Multiset.map_map]
  have hrew : ((P.roots.map ((fun β : K ↦ Polynomial.X - Polynomial.C β) ∘ fun α : K ↦ α ^ f)).prod)
      = (P.roots.map fun α : K ↦ Polynomial.X - Polynomial.C (α ^ f)).prod := rfl
  rw [hrew, hcomp_prod]
  conv_lhs => rw [hfac]
  exact hlc.mul_left_dvd.mpr (hdvd_multiset P.roots)

/-- Helper: `eval₂ φ x` is multiplicative when `x` commutes with `φ(K)`. -/
private lemma eval₂_mul_of_commute {K A : Type*} [CommRing K] [Semiring A] (φ : K →+* A) (x : A)
    (hcomm : ∀ c : K, Commute (φ c) x) (p q : Polynomial K) :
    Polynomial.eval₂ φ x (p * q) = Polynomial.eval₂ φ x p * Polynomial.eval₂ φ x q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [add_mul, Polynomial.eval₂_add, Polynomial.eval₂_add, h₁, h₂, add_mul]
  | monomial n c =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [mul_add, Polynomial.eval₂_add, Polynomial.eval₂_add, h₁, h₂, mul_add]
    | monomial m d =>
      rw [Polynomial.monomial_mul_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial,
        Polynomial.eval₂_monomial, map_mul, pow_add]
      have hcd : x ^ n * φ d = φ d * x ^ n := ((hcomm d).pow_right n).eq.symm
      calc φ c * φ d * (x ^ n * x ^ m)
          = φ c * (φ d * x ^ n) * x ^ m := by simp only [mul_assoc]
        _ = φ c * (x ^ n * φ d) * x ^ m := by rw [hcd]
        _ = φ c * x ^ n * (φ d * x ^ m) := by simp only [mul_assoc]

/-- Helper: `eval₂ φ x (q.comp (X ^ f)) = eval₂ φ (x ^ f) q` when `x` commutes with `φ(K)`. -/
private lemma eval₂_comp_X_pow_of_commute {K A : Type*} [CommRing K] [Semiring A] (φ : K →+* A)
    (x : A) (hcomm : ∀ c : K, Commute (φ c) x) (f : ℕ) (q : Polynomial K) :
    Polynomial.eval₂ φ x (q.comp (Polynomial.X ^ f)) = Polynomial.eval₂ φ (x ^ f) q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [Polynomial.add_comp, Polynomial.eval₂_add, Polynomial.eval₂_add, h₁, h₂]
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.eval₂_monomial, eval₂_mul_of_commute φ x hcomm,
      Polynomial.eval₂_C, ← pow_mul, Polynomial.eval₂_X_pow, pow_mul]

/-- **Non-Commutative Annihilation under Frobenius Powers**: for any ring homomorphism `φ : K →+* A`
from an algebraically closed field `K` and any `x : A` commuting with `φ(K)` (including matrix
algebras and `Bmax`-linear crystalline `linearFrob`), if `eval₂ φ x P = 0` (`P ≠ 0`), then
`eval₂ φ (x ^ f) (rootPowPoly f P) = 0`. -/
theorem eval₂_pow_rootPowPoly_eq_zero {K A : Type*} [Field K] [IsAlgClosed K] [Semiring A]
    (φ : K →+* A) {x : A} (hcomm : ∀ c : K, Commute (φ c) x) (f : ℕ) {P : Polynomial K}
    (hP : P ≠ 0) (hkill : Polynomial.eval₂ φ x P = 0) :
    Polynomial.eval₂ φ (x ^ f) (rootPowPoly f P) = 0 := by
  obtain ⟨Q, hQ⟩ := dvd_comp_X_pow_rootPowPoly f hP
  rw [← eval₂_comp_X_pow_of_commute φ x hcomm f, hQ, eval₂_mul_of_commute φ x hcomm, hkill,
    zero_mul]

/-- **`K`-Algebra Annihilation under Powers**: in any `K`-algebra `A` over an algebraically closed
field `K`, if `Polynomial.aeval x P = 0` (`P ≠ 0`), then
`Polynomial.aeval (x ^ f) (rootPowPoly f P) = 0`. -/
theorem aeval_pow_rootPowPoly_eq_zero {K A : Type*} [Field K] [IsAlgClosed K] [Semiring A]
    [Algebra K A] {x : A} (f : ℕ) {P : Polynomial K} (hP : P ≠ 0)
    (hkill : Polynomial.aeval x P = 0) :
    Polynomial.aeval (x ^ f) (rootPowPoly f P) = 0 :=
  eval₂_pow_rootPowPoly_eq_zero (algebraMap K A) (fun c ↦ Algebra.commutes c x) f hP hkill


end RootPowerTransform

/-! ## Section 2: Polarized Subgroup Restriction & Base-Change Frobenius Laws -/

section PolarizedSubgroupBaseChange

/-- Restriction of a group automorphism `τ : G ≃* G` to a `τ`- and `τ⁻¹`-stable subgroup `H ≤ G`.
-/
@[expose]
def restrictAut {G : Type*} [Group G] (τ : G ≃* G) (H : Subgroup G)
    (hH : ∀ h ∈ H, τ h ∈ H) (hH_inv : ∀ h ∈ H, τ.symm h ∈ H) : H ≃* H where
  toFun h := ⟨τ h.val, hH h.val h.property⟩
  invFun h := ⟨τ.symm h.val, hH_inv h.val h.property⟩
  left_inv h := Subtype.ext (τ.symm_apply_apply h.val)
  right_inv h := Subtype.ext (τ.apply_symm_apply h.val)
  map_mul' h₁ h₂ := Subtype.ext (map_mul τ h₁.val h₂.val)

/-- Explicit value of `restrictAut τ H hH hH_inv`. -/
@[simp]
lemma restrictAut_apply {G : Type*} [Group G] (τ : G ≃* G) (H : Subgroup G)
    (hH : ∀ h ∈ H, τ h ∈ H) (hH_inv : ∀ h ∈ H, τ.symm h ∈ H) (h : H) :
    ((restrictAut τ H hH hH_inv h : H) : G) = τ h.val :=
  rfl

/-- Restriction of an involutive automorphism `τ : G ≃* G` (`∀ g, τ (τ g) = g`) to any `τ`-stable
subgroup `H ≤ G`. -/
@[expose]
def restrictInvolution {G : Type*} [Group G] (τ : G ≃* G) (hτ : ∀ g : G, τ (τ g) = g)
    (H : Subgroup G) (hH : ∀ h ∈ H, τ h ∈ H) : H ≃* H :=
  restrictAut τ H hH fun h hh ↦ by
    have hsymm : τ.symm h = τ h := by
      apply τ.injective
      rw [τ.apply_symm_apply, hτ h]
    rw [hsymm]
    exact hH h hh

/-- Explicit value of `restrictInvolution`. -/
@[simp]
lemma restrictInvolution_apply {G : Type*} [Group G] (τ : G ≃* G) (hτ : ∀ g : G, τ (τ g) = g)
    (H : Subgroup G) (hH : ∀ h ∈ H, τ h ∈ H) (h : H) :
    ((restrictInvolution τ hτ H hH h : H) : G) = τ h.val :=
  rfl

/-- `restrictInvolution` remains an involution on `H`. -/
lemma restrictInvolution_involutive {G : Type*} [Group G] (τ : G ≃* G)
    (hτ : ∀ g : G, τ (τ g) = g) (H : Subgroup G) (hH : ∀ h ∈ H, τ h ∈ H) (h : H) :
    restrictInvolution τ hτ H hH (restrictInvolution τ hτ H hH h) = h :=
  Subtype.ext (hτ h.val)

/-- Restriction of a matrix representation `ρ : G →* GL N R` to a subgroup `H ≤ G`. -/
@[expose]
def restrictRep {R G N : Type*} [CommRing R] [Group G] [Fintype N] [DecidableEq N]
    (ρ : G →* GL N R) (H : Subgroup G) : H →* GL N R :=
  ρ.comp H.subtype

/-- Explicit value of `restrictRep ρ H`. -/
@[simp]
lemma restrictRep_apply {R G N : Type*} [CommRing R] [Group G] [Fintype N] [DecidableEq N]
    (ρ : G →* GL N R) (H : Subgroup G) (h : H) :
    restrictRep ρ H h = ρ h.val :=
  rfl

/-- Restriction of a character `χ : G →* Rˣ` to a subgroup `H ≤ G`. -/
@[expose]
def restrictChar {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (H : Subgroup G) :
    H →* Rˣ :=
  χ.comp H.subtype

/-- Explicit value of `restrictChar χ H`. -/
@[simp]
lemma restrictChar_apply {R G : Type*} [CommRing R] [Group G] (χ : G →* Rˣ) (H : Subgroup G)
    (h : H) :
    restrictChar χ H h = χ h.val :=
  rfl


/-- Subgroup restriction preserves continuity of `χ : G →* Rˣ` as an `R`-valued function. -/
theorem continuous_restrictChar {R G : Type*} [CommRing R] [TopologicalSpace R] [Group G]
    [TopologicalSpace G] {χ : G →* Rˣ} (hχ : Continuous (fun g : G ↦ (χ g : R))) (H : Subgroup G) :
    Continuous (fun h : H ↦ (restrictChar χ H h : R)) :=
  hχ.comp continuous_subtype_val

/-- Subgroup restriction preserves continuity of a `τ`-stable automorphism `τ : G ≃* G`. -/
theorem continuous_restrictAut {G : Type*} [Group G] [TopologicalSpace G] {τ : G ≃* G}
    (hτ : Continuous τ) (H : Subgroup G) (hH : ∀ h ∈ H, τ h ∈ H) (hH_inv : ∀ h ∈ H, τ.symm h ∈ H) :
    Continuous (restrictAut τ H hH hH_inv) :=
  (hτ.comp continuous_subtype_val).subtype_mk fun h ↦ hH h.val h.property

/-- **Polarized Conjugate-Self-Duality Preservation under Subgroup Restriction**: if
`IsConjugateSelfDual τ χ ρ J` holds on `G` and `H ≤ G` is `τ`- and `τ⁻¹`-stable, then
`IsConjugateSelfDual (restrictAut τ H hH hH_inv) (restrictChar χ H) (restrictRep ρ H) J` holds on
`H`. -/
theorem isConjugateSelfDual_restrict {R G N : Type*} [CommRing R] [Group G] [Fintype N]
    [DecidableEq N] {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL N R} {J : GL N R}
    (hcsd : IsConjugateSelfDual τ χ ρ J) (H : Subgroup G)
    (hH : ∀ h ∈ H, τ h ∈ H) (hH_inv : ∀ h ∈ H, τ.symm h ∈ H) :
    IsConjugateSelfDual (restrictAut τ H hH hH_inv) (restrictChar χ H) (restrictRep ρ H) J := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢
  intro h
  exact hcsd h.val

/-- **Involution-Stable Polarized Conjugate-Self-Duality Restriction**. -/
theorem isConjugateSelfDual_restrictInvolution {R G N : Type*} [CommRing R] [Group G] [Fintype N]
    [DecidableEq N] {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g) {χ : G →* Rˣ} {ρ : G →* GL N R}
    {J : GL N R} (hcsd : IsConjugateSelfDual τ χ ρ J) (H : Subgroup G) (hH : ∀ h ∈ H, τ h ∈ H) :
    IsConjugateSelfDual (restrictInvolution τ hτ H hH) (restrictChar χ H) (restrictRep ρ H) J :=
  isConjugateSelfDual_restrict hcsd H hH _

/-- **Self-Dual Polarized Restriction (`τ = 1`)**: subgroup restriction preserves polarized
self-duality `IsConjugateSelfDual (MulEquiv.refl G) χ ρ J`. -/
theorem isConjugateSelfDual_restrict_refl {R G N : Type*} [CommRing R] [Group G] [Fintype N]
    [DecidableEq N] {χ : G →* Rˣ} {ρ : G →* GL N R} {J : GL N R}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (H : Subgroup G) :
    IsConjugateSelfDual (MulEquiv.refl H) (restrictChar χ H) (restrictRep ρ H) J :=
  isConjugateSelfDual_restrict hsd H (fun _ hh ↦ hh) (fun _ hh ↦ hh)


/-- **Frobenius Power Annihilation**: if `P ≠ 0` kills `ρ s` over an algebraically closed field
`K`, then `rootPowPoly f P` kills `ρ (s ^ f)`. -/
theorem aeval_frob_pow_rootPowPoly_eq_zero {K G N : Type*} [Field K] [IsAlgClosed K] [Group G]
    [Fintype N] [DecidableEq N] (ρ : G →* GL N K) (s : G) (f : ℕ) {P : Polynomial K} (hP : P ≠ 0)
    (hkill : Polynomial.aeval (ρ s : Matrix N N K) P = 0) :
    Polynomial.aeval (ρ (s ^ f) : Matrix N N K) (rootPowPoly f P) = 0 := by
  rw [map_pow, Units.val_pow_eq_pow_val]
  exact aeval_pow_rootPowPoly_eq_zero f hP hkill


/-- **Base-Change Frobenius Determinant Power Law**: `(ρ (s ^ f)).det = (ρ s).det ^ f`. -/
theorem det_frob_pow_eq_pow {R G N : Type*} [CommRing R] [Group G] [Fintype N] [DecidableEq N]
    (ρ : G →* GL N R) (s : G) (f : ℕ) :
    (ρ (s ^ f) : Matrix N N R).det = (ρ s : Matrix N N R).det ^ f := by
  rw [map_pow, Units.val_pow_eq_pow_val, Matrix.det_pow]


end PolarizedSubgroupBaseChange

/-! ## Section 3: Transitivity of `rootPowPoly` and Cumulative Tower Degrees -/

section SolvableTowerInduction

/-- **Two-step transitivity of `rootPowPoly`**: for any field `K`, polynomial `P : K[X]`, and
degrees `f₁, f₂ : ℕ`, `rootPowPoly f₂ (rootPowPoly f₁ P) = rootPowPoly (f₁ * f₂) P`. -/
theorem rootPowPoly_rootPowPoly {K : Type*} [Field K] (f₁ f₂ : ℕ) (P : Polynomial K) :
    rootPowPoly f₂ (rootPowPoly f₁ P) = rootPowPoly (f₁ * f₂) P := by
  rw [rootPowPoly, roots_rootPowPoly, rootPowPoly]
  congr 2
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ ↦ by simp [Function.comp_apply, pow_mul]

/-- **Arbitrary-length list transitivity of `rootPowPoly`**: for monic `P : K[X]` over an
algebraically closed field `K` and any list of inertial degrees `fs : List ℕ`, iterating
`rootPowPoly` along `fs` equals `rootPowPoly fs.prod P`. -/
theorem rootPowPoly_foldl {K : Type*} [Field K] [IsAlgClosed K] {P : Polynomial K} (hP : P.Monic)
    (fs : List ℕ) :
    fs.foldl (fun Q f ↦ rootPowPoly f Q) P = rootPowPoly fs.prod P := by
  induction fs generalizing P with
  | nil =>
    simp only [List.foldl_nil, List.prod_nil]
    exact (rootPowPoly_one hP).symm
  | cons f fs ih =>
    simp only [List.foldl_cons, List.prod_cons]
    rw [ih (monic_rootPowPoly f P), rootPowPoly_rootPowPoly]


/-- Cumulative inertial degree `∏_{i < k} f i` at level `k : Fin (m + 1)` of an `m`-step base-change
tower with step residual degrees `f : Fin m → ℕ`. -/
@[expose]
def towerDegree {m : ℕ} (f : Fin m → ℕ) (k : Fin (m + 1)) : ℕ :=
  ∏ i : Fin k.val, f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp k.isLt)⟩

/-- Base level `0` has cumulative inertial degree `towerDegree f 0 = 1`. -/
@[simp]
lemma towerDegree_zero {m : ℕ} (f : Fin m → ℕ) : towerDegree f 0 = 1 := by
  simp [towerDegree]

/-- Step recurrence `towerDegree f i.succ = towerDegree f i.castSucc * f i`. -/
lemma towerDegree_succ {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    towerDegree f i.succ = towerDegree f i.castSucc * f i := by
  dsimp only [towerDegree]
  exact Fin.prod_univ_castSucc (n := i.val)
    fun j : Fin (i.val + 1) ↦ f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.succ.isLt)⟩

/-- Step recurrence for `rootPowPoly` along `towerDegree`:
`rootPowPoly (f i) (rootPowPoly (towerDegree f i.castSucc) P) =
  rootPowPoly (towerDegree f i.succ) P`. -/
lemma rootPowPoly_towerDegree_succ {K : Type*} [Field K] {m : ℕ} (f : Fin m → ℕ) (i : Fin m)
    (P : Polynomial K) :
    rootPowPoly (f i) (rootPowPoly (towerDegree f i.castSucc) P) =
      rootPowPoly (towerDegree f i.succ) P := by
  rw [rootPowPoly_rootPowPoly, ← towerDegree_succ]


/-! ### Private Two-Step Subgroup Chain Example -/


private def bcWitnessH : Fin 3 → Subgroup (Multiplicative ℤ) :=
  ![⊤, Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ) ^ (2 : ℕ)),
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ) ^ (6 : ℕ))]


end SolvableTowerInduction

end PaperLib.SeedBaseChange
