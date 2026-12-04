module

public import PaperLib.AlgebraicGeometry.Cohomology.CartierIsomorphism
public import PaperLib.AlgebraicGeometry.Cohomology.DeligneSplittings

/-!
# Local Alexander–Whitney Cup Product and Antisymmetrized Deligne–Illusie Splitting

This module constructs the local algebraic Alexander–Whitney cup product and its antisymmetrized
splitting for a smooth `W₂(κ)`-lift `(BW, B)` of a smooth `κ`-algebra `B` in characteristic `p`:

1. **Local Alexander–Whitney product (`awProd`)**: for a `k`-simplex of local Frobenius lifts
   `F : Fin (k + 1) → FrobLift κ p BW B`, the recursive Alexander–Whitney cup product of the
   degree-`1` local cocycles `(φ(F r), h(F r, F s))` satisfies the exact Čech–de Rham cocycle
   identity `δ_F(awProd b k) + (-1)^(k + 1) d(awProd b (k + 1)) = 0`
   (`cechDiff_awProd_add_deRhamDiff`).
2. **Antisymmetrized splitting (`antiAwProd`)**: for `b < p`, antisymmetrizing `awProd` over
   `Equiv.Perm (Fin b)` and dividing by `b!` produces a `FrobTwist κ p B`-linear map
   `⋀^b Ω[FrobTwist κ p B⁄κ] → ⋀^(b - k) Ω[B⁄κ]` whose `k = 0` component lifts `invCartier κ p B b`
   on de Rham cohomology (`deRhamCohomologyMk_antiAwProd_zero`), satisfies the Čech–de Rham cocycle
   identity (`cechDiff_antiAwProd_add_deRhamDiff`), and is natural under `W₂(κ)`-algebra
   homomorphisms (`antiAwProd_naturality`).

## Main declarations

* `exterior_list_prod_perm`.
* `awProd`, `awProd_zero_zero`, `awProd_eq_zero_of_lt`, `awProd_mem_exteriorPower`,
  `awProd_zero_eq_list_prod`, `deRhamDiff_awProd_zero`, `cechDiff_awProd_add_deRhamDiff`,
  `mapExterior_awProd`.
* `antiAwProdAlt`, `antiAwProd`, `antiAwProd_ιMulti`, `antiAwProd_eq_zero_of_lt`,
  `antiAwProd_zero_ιMulti`, `antiAwProd_zero_mem_cocycle`, `deRhamCohomologyMk_antiAwProd_zero`,
  `cechDiff_antiAwProd_add_deRhamDiff`, `antiAwProd_naturality`.
-/

@[expose] public section

open TensorProduct KaehlerDifferential
open AlgebraicGeometry.Cohomology.CartierMap
open AlgebraicGeometry.Cohomology.CartierIsomorphism
open AlgebraicGeometry.Cohomology.WittLift
open AlgebraicGeometry.Cohomology.DeligneSplittings

universe u

namespace AlgebraicGeometry.Cohomology.DeligneCup

/-! ### 1. Exterior Algebra Sign Helper -/

section ExteriorSigns

variable {B : Type u} [CommRing B] {M : Type u} [AddCommGroup M] [Module B M]

/-- Permuting a product of `n` elements of `⋀^1 M` in `ExteriorAlgebra B M` multiplies by the
sign of the permutation. -/
lemma exterior_list_prod_perm {n : ℕ} (v : Fin n → ExteriorAlgebra B M)
    (hv : ∀ i, v i ∈ ⋀[B]^1 M) (π : Equiv.Perm (Fin n)) :
    (List.ofFn fun i : Fin n ↦ v (π i)).prod =
      (Equiv.Perm.sign π : ℤ) • (List.ofFn v).prod := by
  let w : Fin n → M := fun i ↦ ExteriorAlgebra.ιInv (v i)
  have hw : ∀ i, ExteriorAlgebra.ι B (w i) = v i := fun i ↦
    TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one (hv i)
  have h1 : (List.ofFn fun i : Fin n ↦ v (π i)).prod = ExteriorAlgebra.ιMulti B n (w ∘ π) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ (hw (π i)).symm))
  have h2 : (List.ofFn v).prod = ExteriorAlgebra.ιMulti B n w := by
    rw [ExteriorAlgebra.ιMulti_apply]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ (hw i).symm))
  rw [h1, h2, AlternatingMap.map_perm, Units.smul_def]

end ExteriorSigns

/-! ### 2. Local Alexander–Whitney Product on a Smooth `W₂`-Lift -/

section LocalAlexanderWhitney

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

/-- Recursive Alexander–Whitney cup product of the local degree-`1` Frobenius-lift cocycles
`(φ(F r), h(F r, F s))` evaluated on a `k`-simplex of lifts `F : Fin (k + 1) → FrobLift κ p BW B`
and `b` `1`-forms `ω : Fin b → Ω[FrobTwist κ p B⁄κ]`. -/
noncomputable def awProd {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b k : ℕ), (Fin (k + 1) → FrobLift κ p BW B) →
      (Fin b → Ω[FrobTwist κ p B⁄κ]) → ExteriorAlgebra B Ω[B⁄κ]
  | 0, 0, _, _ => 1
  | 0, _ + 1, _, _ => 0
  | b + 1, 0, F, ω =>
      (frobLiftOneForm κ p hpush (F 0) (ω 0)).1 * awProd hpush b 0 F (ω ∘ Fin.succ)
  | b + 1, k + 1, F, ω =>
      (-1 : B) ^ (k + 1) •
        ((frobLiftOneForm κ p hpush (F 0) (ω 0)).1 * awProd hpush b (k + 1) F (ω ∘ Fin.succ)) +
      (frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0)).1 *
        awProd hpush b k (F ∘ Fin.succ) (ω ∘ Fin.succ)

/-- In degree `b = 0` and simplicial degree `k = 0`, the Alexander–Whitney product `awProd`
evaluates to `1`. -/
@[simp]
lemma awProd_zero_zero {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) (F : Fin 1 → FrobLift κ p BW B)
    (ω : Fin 0 → Ω[FrobTwist κ p B⁄κ]) :
    awProd κ p hpush 0 0 F ω = 1 := rfl

/-- The local Alexander–Whitney product `awProd κ p hpush b k F ω` vanishes whenever `b < k`. -/
lemma awProd_eq_zero_of_lt {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b k : ℕ), b < k → ∀ (F : Fin (k + 1) → FrobLift κ p BW B)
      (ω : Fin b → Ω[FrobTwist κ p B⁄κ]), awProd κ p hpush b k F ω = 0
  | 0, 0, h, _, _ => by omega
  | 0, _ + 1, _, _, _ => rfl
  | b + 1, 0, h, _, _ => by omega
  | b + 1, k + 1, h, F, ω => by
    simp only [awProd]
    rw [awProd_eq_zero_of_lt hpush b (k + 1) (by omega),
      awProd_eq_zero_of_lt hpush b k (by omega),
      mul_zero, smul_zero, mul_zero, add_zero]

/-- The local Alexander–Whitney product `awProd κ p hpush b k F ω` lies in the `(b - k)`-th
exterior power `⋀[B]^(b - k) Ω[B⁄κ]`. -/
lemma awProd_mem_exteriorPower {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b k : ℕ) (F : Fin (k + 1) → FrobLift κ p BW B) (ω : Fin b → Ω[FrobTwist κ p B⁄κ]),
      awProd κ p hpush b k F ω ∈ ⋀[B]^(b - k) Ω[B⁄κ]
  | 0, 0, _, _ => by
    rw [awProd_zero_zero, Nat.sub_self, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | 0, _ + 1, _, _ => Submodule.zero_mem _
  | b + 1, 0, F, ω => by
    simp only [awProd, Nat.sub_zero]
    have h1 : (frobLiftOneForm κ p hpush (F 0) (ω 0)).1 ∈ ⋀[B]^1 Ω[B⁄κ] :=
      (frobLiftOneForm κ p hpush (F 0) (ω 0)).2
    have h2 : awProd κ p hpush b 0 F (ω ∘ Fin.succ) ∈ ⋀[B]^b Ω[B⁄κ] := by
      simpa using awProd_mem_exteriorPower hpush b 0 F (ω ∘ Fin.succ)
    have hmul := SetLike.mul_mem_graded h1 h2
    rwa [add_comm] at hmul
  | b + 1, k + 1, F, ω => by
    simp only [awProd]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
    · by_cases hkb : k + 1 ≤ b
      · have h1 := (frobLiftOneForm κ p hpush (F 0) (ω 0)).2
        have h2 := awProd_mem_exteriorPower hpush b (k + 1) F (ω ∘ Fin.succ)
        have hmul := SetLike.mul_mem_graded h1 h2
        have hdeg : 1 + (b - (k + 1)) = b + 1 - (k + 1) := by omega
        rwa [hdeg] at hmul
      · rw [awProd_eq_zero_of_lt κ p hpush b (k + 1) (by omega), mul_zero]
        exact Submodule.zero_mem _
    · by_cases hkb : k ≤ b
      · have h1 := (frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0)).2
        have h2 := awProd_mem_exteriorPower hpush b k (F ∘ Fin.succ) (ω ∘ Fin.succ)
        have hmul := SetLike.mul_mem_graded h1 h2
        have hdeg : 0 + (b - k) = b + 1 - (k + 1) := by omega
        rwa [hdeg] at hmul
      · rw [awProd_eq_zero_of_lt κ p hpush b k (by omega), mul_zero]
        exact Submodule.zero_mem _

/-- In simplicial degree `k = 0`, `awProd κ p hpush b 0 F ω` equals the product in
`ExteriorAlgebra B Ω[B⁄κ]` of the local splitting values `frobLiftOneForm κ p hpush (F 0) (ω i)`.
-/
lemma awProd_zero_eq_list_prod {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b : ℕ) (F : Fin 1 → FrobLift κ p BW B) (ω : Fin b → Ω[FrobTwist κ p B⁄κ]),
      awProd κ p hpush b 0 F ω =
        (List.ofFn fun i : Fin b ↦ (frobLiftOneForm κ p hpush (F 0) (ω i)).1).prod
  | 0, _, _ => by simp [awProd]
  | b + 1, F, ω => by
    rw [awProd, List.ofFn_succ, List.prod_cons, awProd_zero_eq_list_prod hpush b F (ω ∘ Fin.succ)]
    rfl

private lemma awProd_update_add {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b k : ℕ) (F : Fin (k + 1) → FrobLift κ p BW B) (ω : Fin b → Ω[FrobTwist κ p B⁄κ])
      (i : Fin b) (x y : Ω[FrobTwist κ p B⁄κ]),
      awProd κ p hpush b k F (Function.update ω i (x + y)) =
        awProd κ p hpush b k F (Function.update ω i x) +
          awProd κ p hpush b k F (Function.update ω i y)
  | 0, _, _, _, i, _, _ => Fin.elim0 i
  | b + 1, 0, F, ω, i, x, y => by
    refine Fin.cases ?_ ?_ i
    · simp only [awProd, Function.update_self, map_add, Submodule.coe_add, add_mul]
      have hupd : ∀ z, Function.update ω 0 z ∘ Fin.succ = ω ∘ Fin.succ := fun z ↦ by
        ext j; exact Function.update_of_ne (Fin.succ_ne_zero j) z ω
      rw [hupd, hupd, hupd]
    · intro j
      have h0 : ∀ z, Function.update ω j.succ z 0 = ω 0 := fun z ↦
        Function.update_of_ne (Fin.succ_ne_zero j).symm z ω
      have hs : ∀ z, Function.update ω j.succ z ∘ Fin.succ = Function.update (ω ∘ Fin.succ) j z :=
        fun z ↦ by
          ext r
          by_cases hr : r = j
          · subst hr; simp
          · simp [Function.update_of_ne hr, Function.update_of_ne (Fin.succ_injective _ |>.ne hr)]
      simp only [awProd, h0, hs, awProd_update_add hpush b 0 F (ω ∘ Fin.succ) j x y, mul_add]
  | b + 1, k + 1, F, ω, i, x, y => by
    refine Fin.cases ?_ ?_ i
    · have hupd : ∀ z, Function.update ω 0 z ∘ Fin.succ = ω ∘ Fin.succ := fun z ↦ by
        ext j; exact Function.update_of_ne (Fin.succ_ne_zero j) z ω
      simp only [awProd, Function.update_self, hupd, map_add, Submodule.coe_add, add_mul, smul_add]
      abel
    · intro j
      have h0 : ∀ z, Function.update ω j.succ z 0 = ω 0 := fun z ↦
        Function.update_of_ne (Fin.succ_ne_zero j).symm z ω
      have hs : ∀ z, Function.update ω j.succ z ∘ Fin.succ = Function.update (ω ∘ Fin.succ) j z :=
        fun z ↦ by
          ext r
          by_cases hr : r = j
          · subst hr; simp
          · simp [Function.update_of_ne hr, Function.update_of_ne (Fin.succ_injective _ |>.ne hr)]
      simp only [awProd, h0, hs,
        awProd_update_add hpush b (k + 1) F (ω ∘ Fin.succ) j x y,
        awProd_update_add hpush b k (F ∘ Fin.succ) (ω ∘ Fin.succ) j x y,
        mul_add, smul_add]
      abel

private lemma awProd_update_smul {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b k : ℕ) (F : Fin (k + 1) → FrobLift κ p BW B) (ω : Fin b → Ω[FrobTwist κ p B⁄κ])
      (i : Fin b) (c : FrobTwist κ p B) (x : Ω[FrobTwist κ p B⁄κ]),
      awProd κ p hpush b k F (Function.update ω i (c • x)) =
        c.val ^ p • awProd κ p hpush b k F (Function.update ω i x)
  | 0, _, _, _, i, _, _ => Fin.elim0 i
  | b + 1, 0, F, ω, i, c, x => by
    refine Fin.cases ?_ ?_ i
    · have hupd : ∀ z, Function.update ω 0 z ∘ Fin.succ = ω ∘ Fin.succ := fun z ↦ by
        ext j; exact Function.update_of_ne (Fin.succ_ne_zero j) z ω
      simp only [awProd, Function.update_self, hupd, map_smul, frobTwist_smul_exteriorPower,
        Submodule.coe_smul, smul_mul_assoc]
    · intro j
      have h0 : ∀ z, Function.update ω j.succ z 0 = ω 0 := fun z ↦
        Function.update_of_ne (Fin.succ_ne_zero j).symm z ω
      have hs : ∀ z, Function.update ω j.succ z ∘ Fin.succ = Function.update (ω ∘ Fin.succ) j z :=
        fun z ↦ by
          ext r
          by_cases hr : r = j
          · subst hr; simp
          · simp [Function.update_of_ne hr, Function.update_of_ne (Fin.succ_injective _ |>.ne hr)]
      simp only [awProd, h0, hs, awProd_update_smul hpush b 0 F (ω ∘ Fin.succ) j c x,
        mul_smul_comm]
  | b + 1, k + 1, F, ω, i, c, x => by
    refine Fin.cases ?_ ?_ i
    · have hupd : ∀ z, Function.update ω 0 z ∘ Fin.succ = ω ∘ Fin.succ := fun z ↦ by
        ext j; exact Function.update_of_ne (Fin.succ_ne_zero j) z ω
      simp only [awProd, Function.update_self, hupd, map_smul, frobTwist_smul_exteriorPower,
        Submodule.coe_smul, smul_mul_assoc, smul_add]
      rw [smul_comm ((-1 : B) ^ (k + 1)) (c.val ^ p)]
    · intro j
      have h0 : ∀ z, Function.update ω j.succ z 0 = ω 0 := fun z ↦
        Function.update_of_ne (Fin.succ_ne_zero j).symm z ω
      have hs : ∀ z, Function.update ω j.succ z ∘ Fin.succ = Function.update (ω ∘ Fin.succ) j z :=
        fun z ↦ by
          ext r
          by_cases hr : r = j
          · subst hr; simp
          · simp [Function.update_of_ne hr, Function.update_of_ne (Fin.succ_injective _ |>.ne hr)]
      simp only [awProd, h0, hs,
        awProd_update_smul hpush b (k + 1) F (ω ∘ Fin.succ) j c x,
        awProd_update_smul hpush b k (F ∘ Fin.succ) (ω ∘ Fin.succ) j c x,
        mul_smul_comm, smul_add]
      rw [smul_comm ((-1 : B) ^ (k + 1)) (c.val ^ p)]

/-- `awProd b 0` is closed under the algebraic de Rham differential. -/
lemma deRhamDiff_awProd_zero {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b : ℕ) (F : Fin 1 → FrobLift κ p BW B) (ω : Fin b → Ω[FrobTwist κ p B⁄κ]),
      deRhamDiff κ B (awProd κ p hpush b 0 F ω) = 0
  | 0, _, _ => by
    rw [awProd_zero_zero]
    have h1 : (1 : ExteriorAlgebra B Ω[B⁄κ]) = algebraMap B _ 1 := (map_one _).symm
    rw [h1, deRhamDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  | b + 1, F, ω => by
    rw [awProd, deRhamDiff_mul_of_mem_exteriorPower (frobLiftOneForm κ p hpush (F 0) (ω 0)).2]
    have hφ0 : deRhamDiff κ B (frobLiftOneForm κ p hpush (F 0) (ω 0)).1 = 0 :=
      (mem_deRhamCocycle_iff).mp (frobLiftOneForm_mem_cocycle κ p hpush (F 0) (ω 0))
    rw [hφ0, zero_mul, zero_add, deRhamDiff_awProd_zero hpush b F (ω ∘ Fin.succ),
      mul_zero, smul_zero]

private lemma fin_succAbove_zero_eq {k : ℕ} (r : Fin (k + 1)) :
    r.succ.succAbove 0 = 0 :=
  Fin.succAbove_of_castSucc_lt r.succ 0 (Fin.succ_pos r)

private lemma fin_succAbove_succ_comp {k : ℕ} (r : Fin (k + 2)) :
    (r.succ.succAbove ∘ Fin.succ : Fin (k + 1) → Fin (k + 3)) =
      Fin.succ ∘ r.succAbove := by
  ext j
  simp [Fin.succ_succAbove_succ]

private lemma neg_one_pow_smul_eq_base {B : Type u} [CommRing B] [Algebra κ B]
    (n : ℕ) (x : ExteriorAlgebra B Ω[B⁄κ]) :
    (-1 : B) ^ n • x = ((-1 : κ) ^ n) • x := by
  rw [← algebraMap_smul B ((-1 : κ) ^ n), map_pow, map_neg, map_one]

/-- **Local Čech–de Rham cocycle identity for `awProd`**: for all `b, k : ℕ` and every
`(k + 1)`-simplex of Frobenius lifts `F : Fin (k + 2) → FrobLift κ p BW B`,
`∑ r, (-1)^r • awProd b k (F ∘ r.succAbove) ω + (-1)^(k + 1) • d(awProd b (k + 1) F ω) = 0`. -/
theorem cechDiff_awProd_add_deRhamDiff {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) :
    ∀ (b k : ℕ) (F : Fin (k + 2) → FrobLift κ p BW B) (ω : Fin b → Ω[FrobTwist κ p B⁄κ]),
      (∑ r : Fin (k + 2), (-1 : B) ^ (r : ℕ) • awProd κ p hpush b k (F ∘ r.succAbove) ω) +
        (-1 : B) ^ (k + 1) • deRhamDiff κ B (awProd κ p hpush b (k + 1) F ω) = 0
  | 0, 0, F, ω => by
    simp [Fin.sum_univ_two, awProd]
  | 0, k + 1, F, ω => by
    simp [awProd]
  | b + 1, 0, F, ω => by
    let φ₀ := (frobLiftOneForm κ p hpush (F 0) (ω 0)).1
    let φ₁ := (frobLiftOneForm κ p hpush (F 1) (ω 0)).1
    let h01 := (frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0)).1
    have hdφ₀ : deRhamDiff κ B φ₀ = 0 :=
      (mem_deRhamCocycle_iff).mp (frobLiftOneForm_mem_cocycle κ p hpush (F 0) (ω 0))
    have hdh01 : deRhamDiff κ B h01 = φ₁ - φ₀ :=
      congrArg Subtype.val (deRhamGradedDiff_frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0))
    have hd0 : deRhamDiff κ B (awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ)) = 0 :=
      deRhamDiff_awProd_zero κ p hpush b (F ∘ Fin.succ) (ω ∘ Fin.succ)
    have hih := cechDiff_awProd_add_deRhamDiff hpush b 0 F (ω ∘ Fin.succ)
    rw [Fin.sum_univ_two] at hih ⊢
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, zero_add, pow_one, neg_one_smul,
      awProd, Function.comp_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one] at hih ⊢
    have h10 : (1 : Fin 2).succAbove 0 = 0 := rfl
    rw [h10]
    have hd_rhs : deRhamDiff κ B
        ((-1 : B) • (φ₀ * awProd κ p hpush b 1 F (ω ∘ Fin.succ)) +
          h01 * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ)) =
        φ₀ * deRhamDiff κ B (awProd κ p hpush b 1 F (ω ∘ Fin.succ)) +
          (φ₁ - φ₀) * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ) := by
      rw [map_add, neg_one_smul, map_neg,
        deRhamDiff_mul_of_mem_exteriorPower (frobLiftOneForm κ p hpush (F 0) (ω 0)).2,
        deRhamDiff_mul_of_mem_exteriorPower (frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0)).2,
        hdφ₀, zero_mul, zero_add, hdh01, hd0, mul_zero, pow_zero, one_smul, add_zero,
        pow_one, neg_one_smul, neg_neg]
    change φ₁ * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ) +
        -(φ₀ * awProd κ p hpush b 0 (F ∘ (1 : Fin 2).succAbove) (ω ∘ Fin.succ)) +
        -(deRhamDiff κ B ((-1 : B) • (φ₀ * awProd κ p hpush b 1 F (ω ∘ Fin.succ)) +
          h01 * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ))) = 0
    rw [hd_rhs]
    have hmul0 : φ₀ * (awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ) +
        -awProd κ p hpush b 0 (F ∘ (1 : Fin 2).succAbove) (ω ∘ Fin.succ) +
        -deRhamDiff κ B (awProd κ p hpush b 1 F (ω ∘ Fin.succ))) = 0 := by
      rw [hih, mul_zero]
    rw [mul_add, mul_add, mul_neg, mul_neg] at hmul0
    rw [sub_mul, neg_add]
    calc φ₁ * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ) +
          -(φ₀ * awProd κ p hpush b 0 (F ∘ (1 : Fin 2).succAbove) (ω ∘ Fin.succ)) +
          (-(φ₀ * deRhamDiff κ B (awProd κ p hpush b 1 F (ω ∘ Fin.succ))) +
            -(φ₁ * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ) -
              φ₀ * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ)))
        = φ₀ * awProd κ p hpush b 0 (F ∘ Fin.succ) (ω ∘ Fin.succ) +
          -(φ₀ * awProd κ p hpush b 0 (F ∘ (1 : Fin 2).succAbove) (ω ∘ Fin.succ)) +
          -(φ₀ * deRhamDiff κ B (awProd κ p hpush b 1 F (ω ∘ Fin.succ))) := by abel
      _ = 0 := hmul0
  | b + 1, k + 1, F, ω => by
    let φ₀ := (frobLiftOneForm κ p hpush (F 0) (ω 0)).1
    let φ₁ := (frobLiftOneForm κ p hpush (F 1) (ω 0)).1
    let h01 := (frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0)).1
    let h12 := (frobLiftHomotopy κ p hpush (F 1) (F 2) (ω 0)).1
    let h02 := (frobLiftHomotopy κ p hpush (F 0) (F 2) (ω 0)).1
    have hdφ₀ : deRhamDiff κ B φ₀ = 0 :=
      (mem_deRhamCocycle_iff).mp (frobLiftOneForm_mem_cocycle κ p hpush (F 0) (ω 0))
    have hdh01 : deRhamDiff κ B h01 = φ₁ - φ₀ :=
      congrArg Subtype.val (deRhamGradedDiff_frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0))
    have hcoc : h12 - h02 = -h01 := by
      have hadd : h01 + h12 = h02 :=
        congrArg Subtype.val (frobLiftHomotopy_add κ p hpush (F 0) (F 1) (F 2) (ω 0))
      rw [← hadd]
      abel
    have hih1 := cechDiff_awProd_add_deRhamDiff hpush b (k + 1) F (ω ∘ Fin.succ)
    have hih2 := cechDiff_awProd_add_deRhamDiff hpush b k (F ∘ Fin.succ) (ω ∘ Fin.succ)
    have hsum_split :
        (∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
          awProd κ p hpush (b + 1) (k + 1) (F ∘ r.succAbove) ω) =
        (∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
          ((-1 : B) ^ (k + 1) • ((frobLiftOneForm κ p hpush (F (r.succAbove 0)) (ω 0)).1 *
            awProd κ p hpush b (k + 1) (F ∘ r.succAbove) (ω ∘ Fin.succ)))) +
        (∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
          ((frobLiftHomotopy κ p hpush (F (r.succAbove 0)) (F (r.succAbove 1)) (ω 0)).1 *
            awProd κ p hpush b k (F ∘ r.succAbove ∘ Fin.succ) (ω ∘ Fin.succ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [awProd, Function.comp_apply, smul_add]
      rfl
    have hsum1 :
        (∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
          ((-1 : B) ^ (k + 1) • ((frobLiftOneForm κ p hpush (F (r.succAbove 0)) (ω 0)).1 *
            awProd κ p hpush b (k + 1) (F ∘ r.succAbove) (ω ∘ Fin.succ)))) =
        (-1 : B) ^ (k + 1) • ((φ₁ - φ₀) *
          awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)) +
        (-1 : B) ^ (k + 1) • (φ₀ * ∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
          awProd κ p hpush b (k + 1) (F ∘ r.succAbove) (ω ∘ Fin.succ)) := by
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.succ_zero_eq_one,
        fin_succAbove_zero_eq, mul_add, smul_add, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
      have htail :
          (∑ x : Fin (k + 2), (-1 : B) ^ (x.succ : ℕ) •
            ((-1 : B) ^ (k + 1) • (φ₀ * awProd κ p hpush b (k + 1)
              (F ∘ x.succ.succAbove) (ω ∘ Fin.succ)))) =
          ∑ x : Fin (k + 2), (-1 : B) ^ (k + 1) •
            ((-1 : B) ^ (x.succ : ℕ) • (φ₀ * awProd κ p hpush b (k + 1)
              (F ∘ x.succ.succAbove) (ω ∘ Fin.succ))) :=
        Finset.sum_congr rfl fun x _ ↦ smul_comm _ _ _
      rw [htail, sub_mul, smul_sub]
      change (-1 : B) ^ (k + 1) •
          (φ₁ * awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)) + _ = _
      abel
    have hsum2 :
        (∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
          ((frobLiftHomotopy κ p hpush (F (r.succAbove 0)) (F (r.succAbove 1)) (ω 0)).1 *
            awProd κ p hpush b k (F ∘ r.succAbove ∘ Fin.succ) (ω ∘ Fin.succ))) =
        -(h01 * ∑ s : Fin (k + 2), (-1 : B) ^ (s : ℕ) •
          awProd κ p hpush b k ((F ∘ Fin.succ) ∘ s.succAbove) (ω ∘ Fin.succ)) := by
      conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      have h10 : (1 : Fin (k + 3)).succAbove 0 = 0 := rfl
      have h11 : (1 : Fin (k + 3)).succAbove 1 = 2 := by
        ext; simp [Fin.succAbove]
      have h1comp : (F ∘ (1 : Fin (k + 3)).succAbove ∘ Fin.succ) =
          (F ∘ Fin.succ ∘ Fin.succ) := by
        funext j
        have hj : (1 : Fin (k + 3)).succAbove j.succ = j.succ.succ := by
          ext; simp [Fin.succAbove]
        exact congrArg F hj
      have htail :
          (∑ x : Fin (k + 1), (-1 : B) ^ (x.succ.succ : ℕ) •
            ((frobLiftHomotopy κ p hpush (F (x.succ.succ.succAbove 0))
              (F (x.succ.succ.succAbove 1)) (ω 0)).1 *
              awProd κ p hpush b k (F ∘ x.succ.succ.succAbove ∘ Fin.succ) (ω ∘ Fin.succ))) =
          -(h01 * ∑ x : Fin (k + 1), (-1 : B) ^ (x.succ : ℕ) •
            awProd κ p hpush b k ((F ∘ Fin.succ) ∘ x.succ.succAbove) (ω ∘ Fin.succ)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx0 : x.succ.succ.succAbove 0 = 0 := fin_succAbove_zero_eq x.succ
        have hx1 : x.succ.succ.succAbove 1 = 1 :=
          Fin.succAbove_of_castSucc_lt x.succ.succ 1 (by simp [Fin.lt_def])
        have hxcomp : (F ∘ x.succ.succ.succAbove ∘ Fin.succ) =
            (F ∘ Fin.succ) ∘ x.succ.succAbove := by
          funext j
          exact congrArg F (congrFun (fin_succAbove_succ_comp x.succ) j)
        rw [hx0, hx1, hxcomp, mul_smul_comm, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]
      rw [h10, h11, h1comp]
      change h12 * awProd κ p hpush b k (F ∘ Fin.succ ∘ Fin.succ) (ω ∘ Fin.succ) +
          ((-1 : B) ^ (1 : ℕ) •
            (h02 * awProd κ p hpush b k (F ∘ Fin.succ ∘ Fin.succ) (ω ∘ Fin.succ)) +
            ∑ x : Fin (k + 1), (-1 : B) ^ (x.succ.succ : ℕ) •
              ((frobLiftHomotopy κ p hpush (F (x.succ.succ.succAbove 0))
                (F (x.succ.succ.succAbove 1)) (ω 0)).1 *
                awProd κ p hpush b k (F ∘ x.succ.succ.succAbove ∘ Fin.succ) (ω ∘ Fin.succ))) =
        -(h01 * (awProd κ p hpush b k ((F ∘ Fin.succ) ∘ Fin.succ) (ω ∘ Fin.succ) +
          ∑ x : Fin (k + 1), (-1 : B) ^ (x.succ : ℕ) •
            awProd κ p hpush b k ((F ∘ Fin.succ) ∘ x.succ.succAbove) (ω ∘ Fin.succ)))
      rw [htail, pow_one, neg_one_smul, mul_add, neg_add]
      have hhead : h12 * awProd κ p hpush b k (F ∘ Fin.succ ∘ Fin.succ) (ω ∘ Fin.succ) +
          -(h02 * awProd κ p hpush b k (F ∘ Fin.succ ∘ Fin.succ) (ω ∘ Fin.succ)) =
          -(h01 * awProd κ p hpush b k (F ∘ Fin.succ ∘ Fin.succ) (ω ∘ Fin.succ)) := by
        rw [← sub_eq_add_neg, ← sub_mul, hcoc, neg_mul]
      rw [← add_assoc, hhead]
      rfl
    have hd_rhs : (-1 : B) ^ (k + 2) •
        deRhamDiff κ B (awProd κ p hpush (b + 1) (k + 2) F ω) =
        (-1 : B) ^ (k + 1) • (φ₀ * ((-1 : B) ^ (k + 2) •
          deRhamDiff κ B (awProd κ p hpush b (k + 2) F (ω ∘ Fin.succ)))) +
        (-1 : B) ^ (k + 2) • ((φ₁ - φ₀) *
          awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)) +
        -(h01 * ((-1 : B) ^ (k + 1) •
          deRhamDiff κ B (awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)))) := by
      simp only [awProd]
      rw [map_add]
      have hd_smul : deRhamDiff κ B ((-1 : B) ^ (k + 1 + 1) •
          ((frobLiftOneForm κ p hpush (F 0) (ω 0)).1 *
            awProd κ p hpush b (k + 1 + 1) F (ω ∘ Fin.succ))) =
          (-1 : B) ^ (k + 1 + 1) • deRhamDiff κ B
            ((frobLiftOneForm κ p hpush (F 0) (ω 0)).1 *
              awProd κ p hpush b (k + 1 + 1) F (ω ∘ Fin.succ)) := by
        rw [neg_one_pow_smul_eq_base κ (k + 1 + 1), (deRhamDiff κ B).map_smul,
          ← neg_one_pow_smul_eq_base κ (k + 1 + 1)]
      rw [hd_smul,
        deRhamDiff_mul_of_mem_exteriorPower (frobLiftOneForm κ p hpush (F 0) (ω 0)).2,
        deRhamDiff_mul_of_mem_exteriorPower (frobLiftHomotopy κ p hpush (F 0) (F 1) (ω 0)).2,
        hdφ₀, zero_mul, zero_add, hdh01, pow_zero, one_smul, pow_one, neg_one_smul,
        smul_add, smul_add, smul_neg, smul_neg]
      have hterm1 : (-1 : B) ^ (k + 1) • (φ₀ * ((-1 : B) ^ (k + 2) •
          deRhamDiff κ B (awProd κ p hpush b (k + 2) F (ω ∘ Fin.succ)))) =
          -(φ₀ * deRhamDiff κ B (awProd κ p hpush b (k + 2) F (ω ∘ Fin.succ))) := by
        rw [mul_smul_comm, smul_smul, ← pow_add]
        have hodd : (-1 : B) ^ (k + 1 + (k + 2)) = -1 := by
          have : k + 1 + (k + 2) = 2 * (k + 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]
          simp
        rw [hodd, neg_one_smul]
      have hterm3 : -(h01 * ((-1 : B) ^ (k + 1) •
          deRhamDiff κ B (awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)))) =
          (-1 : B) ^ (k + 2) •
            (h01 * deRhamDiff κ B (awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ))) := by
        rw [mul_smul_comm, pow_succ (-1 : B) (k + 1), mul_neg, mul_one, neg_smul]
      have hsq' : (-1 : B) ^ (k + 2) * (-1 : B) ^ (k + 2) = 1 := by
        rw [← mul_pow]; simp
      have h1 : -((-1 : B) ^ (k + 2) • ((-1 : B) ^ (k + 2) •
          (φ₀ * deRhamDiff κ B (awProd κ p hpush b (k + 2) F (ω ∘ Fin.succ))))) =
          -(φ₀ * deRhamDiff κ B (awProd κ p hpush b (k + 2) F (ω ∘ Fin.succ))) := by
        rw [smul_smul, hsq', one_smul]
      rw [hterm1, hterm3, ← h1]
      abel
    rw [hsum_split, hsum1, hsum2, hd_rhs]
    have hcancel_dh :
        (-1 : B) ^ (k + 1) • ((φ₁ - φ₀) *
          awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)) +
        (-1 : B) ^ (k + 2) • ((φ₁ - φ₀) *
          awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)) = 0 := by
      rw [pow_succ (-1 : B) (k + 1), mul_neg, mul_one, neg_smul, add_neg_cancel]
    have hzero1 :
        (-1 : B) ^ (k + 1) • (φ₀ * ∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
          awProd κ p hpush b (k + 1) (F ∘ r.succAbove) (ω ∘ Fin.succ)) +
        (-1 : B) ^ (k + 1) • (φ₀ * ((-1 : B) ^ (k + 2) •
          deRhamDiff κ B (awProd κ p hpush b (k + 2) F (ω ∘ Fin.succ)))) = 0 := by
      rw [← smul_add, ← mul_add, hih1, mul_zero, smul_zero]
    have hzero2 :
        -(h01 * ∑ s : Fin (k + 2), (-1 : B) ^ (s : ℕ) •
          awProd κ p hpush b k ((F ∘ Fin.succ) ∘ s.succAbove) (ω ∘ Fin.succ)) +
        -(h01 * ((-1 : B) ^ (k + 1) •
          deRhamDiff κ B (awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)))) = 0 := by
      rw [← neg_add, ← mul_add, hih2, mul_zero, neg_zero]
    calc _ =
        ((-1 : B) ^ (k + 1) • ((φ₁ - φ₀) *
            awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ)) +
          (-1 : B) ^ (k + 2) • ((φ₁ - φ₀) *
            awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ))) +
        ((-1 : B) ^ (k + 1) • (φ₀ * ∑ r : Fin (k + 3), (-1 : B) ^ (r : ℕ) •
            awProd κ p hpush b (k + 1) (F ∘ r.succAbove) (ω ∘ Fin.succ)) +
          (-1 : B) ^ (k + 1) • (φ₀ * ((-1 : B) ^ (k + 2) •
            deRhamDiff κ B (awProd κ p hpush b (k + 2) F (ω ∘ Fin.succ))))) +
        (-(h01 * ∑ s : Fin (k + 2), (-1 : B) ^ (s : ℕ) •
            awProd κ p hpush b k ((F ∘ Fin.succ) ∘ s.succAbove) (ω ∘ Fin.succ)) +
          -(h01 * ((-1 : B) ^ (k + 1) •
            deRhamDiff κ B (awProd κ p hpush b (k + 1) (F ∘ Fin.succ) (ω ∘ Fin.succ))))) := by
          abel
      _ = 0 := by rw [hcancel_dh, hzero1, hzero2, add_zero, add_zero]

/-- Naturality of `awProd` under compatible `W2 κ p`-algebra homomorphisms. -/
lemma mapExterior_awProd {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂]
    [CommRing B₁] [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₁] [Algebra.Smooth (W2 κ p) BW₂]
    (hpush₁ : IsW2Lift κ p BW₁ B₁) (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x)) :
    ∀ (b k : ℕ) (F₁ : Fin (k + 1) → FrobLift κ p BW₁ B₁)
      (F₂ : Fin (k + 1) → FrobLift κ p BW₂ B₂),
      (∀ r x, (F₂ r).toAlgHom (W2FrobTwist.map ρ x) = ρ ((F₁ r).toAlgHom x)) →
      ∀ (ω : Fin b → Ω[FrobTwist κ p B₁⁄κ]),
        mapExterior ρ_κ (awProd κ p hpush₁ b k F₁ ω) =
          awProd κ p hpush₂ b k F₂ (fun i ↦ mapSemilinear (frobTwistMap κ p ρ_κ) (ω i))
  | 0, 0, _, _, _, _ => map_one _
  | 0, _ + 1, _, _, _, _ => map_zero _
  | b + 1, 0, F₁, F₂, hF, ω => by
    simp only [awProd, map_mul]
    have hφ := congrArg Subtype.val
      (frobLiftOneForm_naturality κ p hpush₁ hpush₂ ρ ρ_κ hcomm (F₁ 0) (F₂ 0) (hF 0) (ω 0))
    rw [coe_mapExteriorGraded_apply] at hφ
    rw [hφ, mapExterior_awProd hpush₁ hpush₂ ρ ρ_κ hcomm b 0 F₁ F₂ hF (ω ∘ Fin.succ)]
    rfl
  | b + 1, k + 1, F₁, F₂, hF, ω => by
    simp only [awProd, map_add, map_mul, mapExterior_smul, map_pow, map_neg, map_one]
    have hφ := congrArg Subtype.val
      (frobLiftOneForm_naturality κ p hpush₁ hpush₂ ρ ρ_κ hcomm (F₁ 0) (F₂ 0) (hF 0) (ω 0))
    have hh := congrArg Subtype.val
      (frobLiftHomotopy_naturality κ p hpush₁ hpush₂ ρ ρ_κ hcomm (F₁ 0) (F₁ 1) (F₂ 0) (F₂ 1)
        (hF 0) (hF 1) (ω 0))
    rw [coe_mapExteriorGraded_apply] at hφ hh
    rw [hφ, hh,
      mapExterior_awProd hpush₁ hpush₂ ρ ρ_κ hcomm b (k + 1) F₁ F₂ hF (ω ∘ Fin.succ),
      mapExterior_awProd hpush₁ hpush₂ ρ ρ_κ hcomm b k (F₁ ∘ Fin.succ) (F₂ ∘ Fin.succ)
        (fun r x ↦ hF r.succ x) (ω ∘ Fin.succ)]
    rfl

end LocalAlexanderWhitney

/-! ### 3. Antisymmetrized Local Splitting (`antiAwProd`) for `b < p` -/

section AntisymmetrizedSplitting

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

omit [PerfectRing κ p] in
private lemma factorial_ne_zero_of_lt_prime {b : ℕ} (hb : b < p) : (b.factorial : κ) ≠ 0 := by
  intro h0
  have hdvd : p ∣ b.factorial := (CharP.cast_eq_zero_iff κ p b.factorial).mp h0
  have hle : p ≤ b := by
    have hp : p.Prime := Fact.out
    clear h0 hb
    induction b with
    | zero => exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (by have := hp.two_le; omega)
    | succ m ih =>
      rw [Nat.factorial_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos m) h1
      · exact (ih h2).trans (Nat.le_succ m)
  omega

omit [Fact p.Prime] [PerfectRing κ p] in
private lemma alternating_sum_perm_eq_zero {α : Type*} {M : Type u} [AddCommGroup M] [Module κ M]
    {b : ℕ} (hb : b < p) (f : (Fin b → α) → M)
    (v : Fin b → α) {i j : Fin b} (hvi : v i = v j) (hij : i ≠ j) :
    (∑ π : Equiv.Perm (Fin b), (Equiv.Perm.sign π : ℤ) • f (v ∘ π)) = 0 := by
  have hp2 : 2 < p := by
    have : 2 ≤ b := by
      by_contra hlt
      have : b ≤ 1 := by omega
      have hsub : Subsingleton (Fin b) := by
        refine ⟨fun x y ↦ Fin.ext ?_⟩
        omega
      exact hij (Subsingleton.elim i j)
    omega
  have h2 : (2 : κ) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff κ p 2).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  set S : M := ∑ π : Equiv.Perm (Fin b), (Equiv.Perm.sign π : ℤ) • f (v ∘ π)
  have hneg : S = -S := by
    change (∑ π : Equiv.Perm (Fin b), (Equiv.Perm.sign π : ℤ) • f (v ∘ π)) =
      -(∑ π : Equiv.Perm (Fin b), (Equiv.Perm.sign π : ℤ) • f (v ∘ π))
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun π ↦ ?_
    have hcomp : v ∘ ⇑(Equiv.swap i j * π) = v ∘ π := by
      ext r
      change v (Equiv.swap i j (π r)) = v (π r)
      by_cases hr1 : π r = i
      · rw [hr1, Equiv.swap_apply_left, hvi]
      · by_cases hr2 : π r = j
        · rw [hr2, Equiv.swap_apply_right, hvi]
        · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
    change (Equiv.Perm.sign π : ℤ) • f (v ∘ π) =
      -((Equiv.Perm.sign (Equiv.swap i j * π) : ℤ) • f (v ∘ ⇑(Equiv.swap i j * π)))
    rw [hcomp, map_mul, Equiv.Perm.sign_swap hij,
      Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, neg_smul, neg_neg]
  have h2S : (2 : κ) • S = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel S]
    exact congrArg (S + ·) hneg
  have hinv := congrArg ((2 : κ)⁻¹ • ·) h2S
  rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] at hinv
  exact hinv

/-- For `b < p`, the antisymmetrized alternating map `(Fin b → Ω[FrobTwist κ p B⁄κ]) → ⋀^(b - k)`.
-/
noncomputable def antiAwProdAlt {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) {b : ℕ} (hb : b < p) (k : ℕ)
    (F : Fin (k + 1) → FrobLift κ p BW B) :
    AlternatingMap (FrobTwist κ p B) Ω[FrobTwist κ p B⁄κ]
      ↥(⋀[B]^(b - k) Ω[B⁄κ]) (Fin b) where
  toFun v := (b.factorial : κ)⁻¹ •
    ∑ π : Equiv.Perm (Fin b), (Equiv.Perm.sign π : ℤ) •
      (⟨awProd κ p hpush b k F (v ∘ π), awProd_mem_exteriorPower κ p hpush b k F (v ∘ π)⟩ :
        ↥(⋀[B]^(b - k) Ω[B⁄κ]))
  map_update_add' := by
    intro instDec m i x y
    have hdec : instDec = instDecidableEqFin b := Subsingleton.elim _ _
    subst hdec
    have hterm : ∀ π : Equiv.Perm (Fin b),
        awProd κ p hpush b k F (Function.update m i (x + y) ∘ π) =
          awProd κ p hpush b k F (Function.update m i x ∘ π) +
            awProd κ p hpush b k F (Function.update m i y ∘ π) := fun π ↦ by
      have hupd : ∀ z, Function.update m i z ∘ π = Function.update (m ∘ π) (π.symm i) z :=
        fun z ↦ by
          ext r
          by_cases hr : r = π.symm i
          · subst hr; simp
          · have hne : π r ≠ i := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
            simp [Function.update_of_ne hr, Function.update_of_ne hne]
      rw [hupd, hupd, hupd]
      exact awProd_update_add κ p hpush b k F (m ∘ π) (π.symm i) x y
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← smul_add]
    congr 1
    exact Subtype.ext (hterm π)
  map_update_smul' := by
    intro instDec m i c x
    have hdec : instDec = instDecidableEqFin b := Subsingleton.elim _ _
    subst hdec
    have hterm : ∀ π : Equiv.Perm (Fin b),
        (⟨awProd κ p hpush b k F (Function.update m i (c • x) ∘ π),
            awProd_mem_exteriorPower κ p hpush b k F _⟩ : ↥(⋀[B]^(b - k) Ω[B⁄κ])) =
          c • ⟨awProd κ p hpush b k F (Function.update m i x ∘ π),
            awProd_mem_exteriorPower κ p hpush b k F _⟩ := fun π ↦ by
      apply Subtype.ext
      have hupd : ∀ z, Function.update m i z ∘ π = Function.update (m ∘ π) (π.symm i) z :=
        fun z ↦ by
          ext r
          by_cases hr : r = π.symm i
          · subst hr; simp
          · have hne : π r ≠ i := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
            simp [Function.update_of_ne hr, Function.update_of_ne hne]
      rw [hupd, hupd, frobTwist_smul_exteriorPower, Submodule.coe_smul]
      exact awProd_update_smul κ p hpush b k F (m ∘ π) (π.symm i) c x
    simp_rw [hterm]
    have hsm : ∀ π : Equiv.Perm (Fin b),
        (Equiv.Perm.sign π : ℤ) •
          (c • (⟨awProd κ p hpush b k F (Function.update m i x ∘ π),
            awProd_mem_exteriorPower κ p hpush b k F _⟩ : ↥(⋀[B]^(b - k) Ω[B⁄κ]))) =
        c • ((Equiv.Perm.sign π : ℤ) •
          (⟨awProd κ p hpush b k F (Function.update m i x ∘ π),
            awProd_mem_exteriorPower κ p hpush b k F _⟩ : ↥(⋀[B]^(b - k) Ω[B⁄κ]))) :=
      fun π ↦ smul_comm (Equiv.Perm.sign π : ℤ) c _
    simp_rw [hsm, ← Finset.smul_sum]
    apply Subtype.ext
    simp only [RingHom.id_apply, frobTwist_smul_exteriorPower, Submodule.coe_smul_of_tower]
    rw [← algebraMap_smul B (b.factorial : κ)⁻¹, smul_comm, algebraMap_smul]
  map_eq_zero_of_eq' v i j hvi hij := by
    rw [alternating_sum_perm_eq_zero κ p hb
      (fun w ↦ (⟨awProd κ p hpush b k F w, awProd_mem_exteriorPower κ p hpush b k F w⟩ :
        ↥(⋀[B]^(b - k) Ω[B⁄κ]))) v hvi hij, smul_zero]

/-- The antisymmetrized `FrobTwist κ p B`-linear local Deligne–Illusie map
`⋀[FrobTwist κ p B]^b Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] ⋀[B]^(b - k) Ω[B⁄κ]`
for `b < p` (and `0` for `b ≥ p`). -/
noncomputable def antiAwProd {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) (b k : ℕ) (F : Fin (k + 1) → FrobLift κ p BW B) :
    ↥(⋀[FrobTwist κ p B]^b Ω[FrobTwist κ p B⁄κ]) →ₗ[FrobTwist κ p B]
      ↥(⋀[B]^(b - k) Ω[B⁄κ]) :=
  if hb : b < p then
    exteriorPower.alternatingMapLinearEquiv (antiAwProdAlt κ p hpush hb k F)
  else 0

/-- For `b < p`, evaluating `antiAwProd κ p hpush b k F` on a pure exterior generator
`exteriorPower.ιMulti (FrobTwist κ p B) b v` gives the normalized alternating sum of `awProd` over
`Equiv.Perm (Fin b)`. -/
lemma antiAwProd_ιMulti {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) {b : ℕ} (hb : b < p) (k : ℕ)
    (F : Fin (k + 1) → FrobLift κ p BW B) (v : Fin b → Ω[FrobTwist κ p B⁄κ]) :
    (antiAwProd κ p hpush b k F (exteriorPower.ιMulti (FrobTwist κ p B) b v)).1 =
      (b.factorial : κ)⁻¹ • ∑ π : Equiv.Perm (Fin b),
        (Equiv.Perm.sign π : ℤ) • awProd κ p hpush b k F (v ∘ π) := by
  simp only [antiAwProd, hb, ↓reduceDIte, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change ((b.factorial : κ)⁻¹ • ∑ π : Equiv.Perm (Fin b), (Equiv.Perm.sign π : ℤ) •
    (⟨awProd κ p hpush b k F (v ∘ π), awProd_mem_exteriorPower κ p hpush b k F (v ∘ π)⟩ :
      ↥(⋀[B]^(b - k) Ω[B⁄κ]))).1 = _
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum]

/-- The antisymmetrized Alexander–Whitney map `antiAwProd κ p hpush b k F` vanishes whenever
`b < k`. -/
lemma antiAwProd_eq_zero_of_lt {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) {b k : ℕ} (hbk : b < k)
    (F : Fin (k + 1) → FrobLift κ p BW B)
    (x : ↥(⋀[FrobTwist κ p B]^b Ω[FrobTwist κ p B⁄κ])) :
    antiAwProd κ p hpush b k F x = 0 := by
  by_cases hb : b < p
  · have hx : x ∈ Submodule.span (FrobTwist κ p B)
        (Set.range (exteriorPower.ιMulti (FrobTwist κ p B) b)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      apply Subtype.ext
      rw [antiAwProd_ιMulti κ p hpush hb k F v]
      simp [awProd_eq_zero_of_lt κ p hpush b k hbk]
    · exact map_zero _
    · intro u w _ _ ihu ihw; rw [map_add, ihu, ihw, add_zero]
    · intro a u _ ihu; rw [map_smul, ihu, smul_zero]
  · simp only [antiAwProd, hb, ↓reduceDIte, LinearMap.zero_apply]

/-- For `b < p`, `antiAwProd b 0 F` takes `ιMulti v` to the product of `φ(F 0)(v i)`. -/
lemma antiAwProd_zero_ιMulti {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) {b : ℕ} (hb : b < p)
    (F : Fin 1 → FrobLift κ p BW B) (v : Fin b → Ω[FrobTwist κ p B⁄κ]) :
    (antiAwProd κ p hpush b 0 F (exteriorPower.ιMulti (FrobTwist κ p B) b v)).1 =
      (List.ofFn fun i : Fin b ↦ (frobLiftOneForm κ p hpush (F 0) (v i)).1).prod := by
  rw [antiAwProd_ιMulti κ p hpush hb 0 F v]
  have hterm : ∀ π : Equiv.Perm (Fin b),
      (Equiv.Perm.sign π : ℤ) • awProd κ p hpush b 0 F (v ∘ π) =
        (List.ofFn fun i : Fin b ↦ (frobLiftOneForm κ p hpush (F 0) (v i)).1).prod := fun π ↦ by
    rw [awProd_zero_eq_list_prod]
    have hperm := exterior_list_prod_perm
      (fun i : Fin b ↦ (frobLiftOneForm κ p hpush (F 0) (v i)).1)
      (fun i ↦ (frobLiftOneForm κ p hpush (F 0) (v i)).2) π
    dsimp only [Function.comp_apply]
    rw [hperm, smul_smul]
    have hsq : ((Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ)) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [hsq, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul κ, smul_smul, inv_mul_cancel₀ (factorial_ne_zero_of_lt_prime κ p hb),
    one_smul]

/-- `antiAwProd b 0 F` lands in `deRhamCocycle κ B b` for every `b`. -/
lemma antiAwProd_zero_mem_cocycle {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) (b : ℕ) (F : Fin 1 → FrobLift κ p BW B)
    (x : ↥(⋀[FrobTwist κ p B]^b Ω[FrobTwist κ p B⁄κ])) :
    antiAwProd κ p hpush b 0 F x ∈ deRhamCocycle κ B b := by
  by_cases hb : b < p
  · have hx : x ∈ Submodule.span (FrobTwist κ p B)
        (Set.range (exteriorPower.ιMulti (FrobTwist κ p B) b)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      rw [mem_deRhamCocycle_iff, antiAwProd_ιMulti κ p hpush hb 0 F v,
        map_smul, map_sum, Finset.sum_eq_zero (fun π _ ↦ by
          rw [map_zsmul, deRhamDiff_awProd_zero, smul_zero]), smul_zero]
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u w _ _ ihu ihw; rw [map_add]; exact Submodule.add_mem _ ihu ihw
    · intro a u _ ihu
      rw [map_smul]
      rw [mem_deRhamCocycle_iff] at ihu ⊢
      rw [frobTwist_smul_exteriorPower, Submodule.coe_smul,
        deRhamDiff_smul_pow_prime κ p a.val, ihu, smul_zero]
  · simp only [antiAwProd, hb, ↓reduceDIte, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- **Cohomology lift property**: for `b < p`, `antiAwProd b 0 F` lifts `invCartier κ p B b`. -/
theorem deRhamCohomologyMk_antiAwProd_zero {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) {b : ℕ} (hb : b < p) (F : Fin 1 → FrobLift κ p BW B)
    (x : ↥(⋀[FrobTwist κ p B]^b Ω[FrobTwist κ p B⁄κ])) :
    deRhamCohomologyMk κ B b
        ⟨antiAwProd κ p hpush b 0 F x, antiAwProd_zero_mem_cocycle κ p hpush b F x⟩ =
      invCartier κ p B b x := by
  have hx : x ∈ Submodule.span (FrobTwist κ p B)
      (Set.range (exteriorPower.ιMulti (FrobTwist κ p B) b)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    rw [invCartier_ιMulti]
    let z : Fin b → ↥(deRhamCocycle κ B 1) := fun i ↦
      ⟨frobLiftOneForm κ p hpush (F 0) (v i), frobLiftOneForm_mem_cocycle κ p hpush (F 0) (v i)⟩
    have hfn : (fun i ↦ invCartierOne κ p B (v i)) =
        fun i ↦ deRhamCohomologyMk κ B 1 (z i) := by
      ext i
      exact (deRhamCohomologyMk_frobLiftOneForm κ p hpush (F 0) (v i)).symm
    rw [hfn]
    have hprod : ∀ (m : ℕ) (w : Fin m → ↥(deRhamCocycle κ B 1)),
        ∃ hz : (⟨(List.ofFn fun i ↦ (w i).1.1).prod, by
          have : ∀ (l : List (ExteriorAlgebra B Ω[B⁄κ])),
              (∀ y ∈ l, y ∈ ⋀[B]^1 Ω[B⁄κ]) → l.prod ∈ ⋀[B]^l.length Ω[B⁄κ] := by
            intro l hl
            induction l with
            | nil =>
              rw [List.prod_nil, List.length_nil, ExteriorAlgebra.exteriorPower, pow_zero]
              exact Submodule.mem_one.mpr ⟨1, map_one _⟩
            | cons a t iht =>
              rw [List.prod_cons, List.length_cons, add_comm]
              exact SetLike.mul_mem_graded (hl a (by simp))
                (iht fun y hy ↦ hl y (by simp [hy]))
          simpa using this (List.ofFn fun i ↦ (w i).1.1) (by
            intro y hy; rw [List.mem_ofFn] at hy; rcases hy with ⟨i, rfl⟩; exact (w i).1.2)⟩ :
            ↥(⋀[B]^m Ω[B⁄κ])) ∈ deRhamCocycle κ B m,
          cohomologyProd κ p B m (fun i ↦ deRhamCohomologyMk κ B 1 (w i)) =
            deRhamCohomologyMk κ B m ⟨_, hz⟩ := by
      intro m w
      induction m with
      | zero =>
        refine ⟨by
          rw [mem_deRhamCocycle_iff]
          have h1 : (1 : ExteriorAlgebra B Ω[B⁄κ]) = algebraMap B _ 1 := (map_one _).symm
          change deRhamDiff κ B 1 = 0
          rw [h1, deRhamDiff_algebraMap, Derivation.map_one_eq_zero, map_zero], ?_⟩
        rfl
      | succ m ihm =>
        obtain ⟨hz, heq⟩ := ihm (w ∘ Fin.castSucc)
        have hstep : cohomologyProd κ p B (m + 1) (fun i ↦ deRhamCohomologyMk κ B 1 (w i)) =
            cohomologyMul κ p B m 1
              (cohomologyProd κ p B m (fun i ↦ deRhamCohomologyMk κ B 1 (w i.castSucc)))
              (deRhamCohomologyMk κ B 1 (w (Fin.last m))) := rfl
        have heq' : cohomologyProd κ p B m (fun i ↦ deRhamCohomologyMk κ B 1 (w i.castSucc)) =
            deRhamCohomologyMk κ B m ⟨_, hz⟩ := heq
        rw [hstep, heq', cohomologyMul_mk]
        have hlist : (List.ofFn fun i : Fin (m + 1) ↦ (w i).1.1).prod =
            (List.ofFn fun i : Fin m ↦ (w i.castSucc).1.1).prod * (w (Fin.last m)).1.1 := by
          rw [List.ofFn_succ', List.prod_concat]
        refine ⟨?_, ?_⟩
        · rw [mem_deRhamCocycle_iff]
          change deRhamDiff κ B (List.ofFn fun i : Fin (m + 1) ↦ (w i).1.1).prod = 0
          rw [hlist, deRhamDiff_mul]
          have h1 : deRhamDiff κ B (List.ofFn fun i : Fin m ↦ (w i.castSucc).1.1).prod = 0 :=
            (mem_deRhamCocycle_iff).mp hz
          have h2 : deRhamDiff κ B (w (Fin.last m)).1.1 = 0 :=
            (mem_deRhamCocycle_iff).mp (w (Fin.last m)).2
          rw [h1, h2, zero_mul, mul_zero, add_zero]
        · exact congrArg (deRhamCohomologyMk κ B (m + 1)) (Subtype.ext (Subtype.ext hlist.symm))
    obtain ⟨hz, heq⟩ := hprod b z
    rw [heq]
    exact congrArg (deRhamCohomologyMk κ B b) (Subtype.ext (Subtype.ext
      (antiAwProd_zero_ιMulti κ p hpush hb F v)))
  · have h0 : (⟨antiAwProd κ p hpush b 0 F 0, antiAwProd_zero_mem_cocycle κ p hpush b F 0⟩ :
        ↥(deRhamCocycle κ B b)) = 0 := Subtype.ext (map_zero _)
    rw [h0, map_zero, map_zero]
  · intro u w _ _ ihu ihw
    have hadd : (⟨antiAwProd κ p hpush b 0 F (u + w),
          antiAwProd_zero_mem_cocycle κ p hpush b F (u + w)⟩ : ↥(deRhamCocycle κ B b)) =
        ⟨antiAwProd κ p hpush b 0 F u, antiAwProd_zero_mem_cocycle κ p hpush b F u⟩ +
        ⟨antiAwProd κ p hpush b 0 F w, antiAwProd_zero_mem_cocycle κ p hpush b F w⟩ :=
      Subtype.ext (map_add _ u w)
    rw [hadd, map_add, ihu, ihw, map_add]
  · intro a u _ ihu
    have hsm : (⟨antiAwProd κ p hpush b 0 F (a • u),
          antiAwProd_zero_mem_cocycle κ p hpush b F (a • u)⟩ : ↥(deRhamCocycle κ B b)) =
        a • ⟨antiAwProd κ p hpush b 0 F u, antiAwProd_zero_mem_cocycle κ p hpush b F u⟩ :=
      Subtype.ext (map_smul _ a u)
    rw [hsm, ← frobTwist_smul_deRhamCohomologyMk, ihu, map_smul]

/-- **Antisymmetrized Čech–de Rham cocycle identity**: for all `b, k : ℕ` and every
`(k + 1)`-simplex of lifts `F : Fin (k + 2) → FrobLift κ p BW B`, the underlying elements in
`ExteriorAlgebra B Ω[B⁄κ]` satisfy
`∑ r, (-1)^r • (antiAwProd b k (F ∘ r.succAbove) x).1 +`
`(-1)^(k + 1) • d((antiAwProd b (k + 1) F x).1) = 0`. -/
theorem cechDiff_antiAwProd_add_deRhamDiff {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B) (b k : ℕ)
    (F : Fin (k + 2) → FrobLift κ p BW B)
    (x : ↥(⋀[FrobTwist κ p B]^b Ω[FrobTwist κ p B⁄κ])) :
    (∑ r : Fin (k + 2), (-1 : B) ^ (r : ℕ) • (antiAwProd κ p hpush b k (F ∘ r.succAbove) x).1) +
      (-1 : B) ^ (k + 1) • deRhamDiff κ B (antiAwProd κ p hpush b (k + 1) F x).1 = 0 := by
  by_cases hb : b < p
  · have hx : x ∈ Submodule.span (FrobTwist κ p B)
        (Set.range (exteriorPower.ιMulti (FrobTwist κ p B) b)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      simp_rw [antiAwProd_ιMulti κ p hpush hb]
      rw [map_smul, map_sum]
      have hpush_smul : ∀ (r : Fin (k + 2)),
          (-1 : B) ^ (r : ℕ) • ((b.factorial : κ)⁻¹ • ∑ π : Equiv.Perm (Fin b),
            (Equiv.Perm.sign π : ℤ) • awProd κ p hpush b k (F ∘ r.succAbove) (v ∘ π)) =
          (b.factorial : κ)⁻¹ • ∑ π : Equiv.Perm (Fin b), (Equiv.Perm.sign π : ℤ) •
            ((-1 : B) ^ (r : ℕ) • awProd κ p hpush b k (F ∘ r.succAbove) (v ∘ π)) := fun r ↦ by
        rw [← algebraMap_smul B (b.factorial : κ)⁻¹, smul_comm, algebraMap_smul, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun π _ ↦ smul_comm _ _ _
      simp_rw [hpush_smul]
      have hcomm2 : (-1 : B) ^ (k + 1) • ((b.factorial : κ)⁻¹ •
          ∑ π : Equiv.Perm (Fin b),
            deRhamDiff κ B ((Equiv.Perm.sign π : ℤ) • awProd κ p hpush b (k + 1) F (v ∘ π))) =
          (b.factorial : κ)⁻¹ • ∑ π : Equiv.Perm (Fin b),
            (-1 : B) ^ (k + 1) • deRhamDiff κ B
              ((Equiv.Perm.sign π : ℤ) • awProd κ p hpush b (k + 1) F (v ∘ π)) := by
        rw [← algebraMap_smul B (b.factorial : κ)⁻¹, smul_comm, algebraMap_smul, Finset.smul_sum]
      rw [hcomm2, ← Finset.smul_sum, Finset.sum_comm, ← smul_add, ← Finset.sum_add_distrib]
      have hzero : ∀ π : Equiv.Perm (Fin b),
          (∑ r : Fin (k + 2), (Equiv.Perm.sign π : ℤ) •
            ((-1 : B) ^ (r : ℕ) • awProd κ p hpush b k (F ∘ r.succAbove) (v ∘ π))) +
          (-1 : B) ^ (k + 1) • deRhamDiff κ B
            ((Equiv.Perm.sign π : ℤ) • awProd κ p hpush b (k + 1) F (v ∘ π)) = 0 := fun π ↦ by
        rw [← Finset.smul_sum, map_zsmul, smul_comm ((-1 : B) ^ (k + 1)), ← smul_add,
          cechDiff_awProd_add_deRhamDiff κ p hpush b k F (v ∘ π), smul_zero]
      rw [Finset.sum_eq_zero (fun π _ ↦ hzero π), smul_zero]
    · simp
    · intro u w _ _ ihu ihw
      simp only [map_add, Submodule.coe_add, smul_add, Finset.sum_add_distrib]
      calc _ = ((∑ r : Fin (k + 2), (-1 : B) ^ (r : ℕ) •
              (antiAwProd κ p hpush b k (F ∘ r.succAbove) u).1) +
            (-1 : B) ^ (k + 1) • deRhamDiff κ B (antiAwProd κ p hpush b (k + 1) F u).1) +
          ((∑ r : Fin (k + 2), (-1 : B) ^ (r : ℕ) •
              (antiAwProd κ p hpush b k (F ∘ r.succAbove) w).1) +
            (-1 : B) ^ (k + 1) • deRhamDiff κ B (antiAwProd κ p hpush b (k + 1) F w).1) := by abel
        _ = 0 := by rw [ihu, ihw, add_zero]
    · intro a u _ ihu
      simp only [map_smul, frobTwist_smul_exteriorPower, Submodule.coe_smul,
        deRhamDiff_smul_pow_prime κ p a.val]
      have h1 : ∀ r : Fin (k + 2),
          (-1 : B) ^ (r : ℕ) • (a.val ^ p • (antiAwProd κ p hpush b k (F ∘ r.succAbove) u).1) =
            a.val ^ p • ((-1 : B) ^ (r : ℕ) • (antiAwProd κ p hpush b k (F ∘ r.succAbove) u).1) :=
        fun r ↦ smul_comm _ _ _
      simp_rw [h1]
      rw [← Finset.smul_sum, smul_comm ((-1 : B) ^ (k + 1)), ← smul_add, ihu, smul_zero]
  · simp [antiAwProd, hb]

/-- Naturality of `antiAwProd` under compatible `W2 κ p`-algebra homomorphisms. -/
theorem antiAwProd_naturality {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂]
    [CommRing B₁] [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₁] [Algebra.Smooth (W2 κ p) BW₂]
    (hpush₁ : IsW2Lift κ p BW₁ B₁) (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x))
    (b k : ℕ) (F₁ : Fin (k + 1) → FrobLift κ p BW₁ B₁)
    (F₂ : Fin (k + 1) → FrobLift κ p BW₂ B₂)
    (hF : ∀ r x, (F₂ r).toAlgHom (W2FrobTwist.map ρ x) = ρ ((F₁ r).toAlgHom x))
    (x : ↥(⋀[FrobTwist κ p B₁]^b Ω[FrobTwist κ p B₁⁄κ])) :
    mapExteriorGraded ρ_κ (b - k) (antiAwProd κ p hpush₁ b k F₁ x) =
      antiAwProd κ p hpush₂ b k F₂ (mapExteriorGraded (frobTwistMap κ p ρ_κ) b x) := by
  by_cases hb : b < p
  · have hx : x ∈ Submodule.span (FrobTwist κ p B₁)
        (Set.range (exteriorPower.ιMulti (FrobTwist κ p B₁) b)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      have hmap : mapExteriorGraded (frobTwistMap κ p ρ_κ) b
          (exteriorPower.ιMulti (FrobTwist κ p B₁) b v) =
          exteriorPower.ιMulti (FrobTwist κ p B₂) b
            (fun i ↦ mapSemilinear (frobTwistMap κ p ρ_κ) (v i)) := by
        apply Subtype.ext
        simp only [coe_mapExteriorGraded_apply, exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_apply]
        rw [map_list_prod, List.map_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun n hn _ ↦ ?_
        simp [Function.comp_def]
      apply Subtype.ext
      rw [hmap, coe_mapExteriorGraded_apply, antiAwProd_ιMulti κ p hpush₁ hb k F₁ v,
        antiAwProd_ιMulti κ p hpush₂ hb k F₂, ← algebraMap_smul B₁ (b.factorial : κ)⁻¹,
        mapExterior_smul, ρ_κ.commutes, algebraMap_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [map_zsmul]
      congr 1
      exact mapExterior_awProd κ p hpush₁ hpush₂ ρ ρ_κ hcomm b k F₁ F₂ hF (v ∘ π)
    · rw [map_zero, map_zero, map_zero, map_zero]
    · intro u w _ _ ihu ihw
      rw [map_add, map_add, map_add, map_add, ihu, ihw]
    · intro a u _ ihu
      have h1 : mapExteriorGraded (frobTwistMap κ p ρ_κ) b (a • u) =
          frobTwistMap κ p ρ_κ a • mapExteriorGraded (frobTwistMap κ p ρ_κ) b u :=
        Subtype.ext (mapExterior_smul (frobTwistMap κ p ρ_κ) a u.1)
      have h2 : mapExteriorGraded ρ_κ (b - k) (a • antiAwProd κ p hpush₁ b k F₁ u) =
          frobTwistMap κ p ρ_κ a •
            mapExteriorGraded ρ_κ (b - k) (antiAwProd κ p hpush₁ b k F₁ u) :=
        Subtype.ext (by
          change mapExterior ρ_κ (a.val ^ p • _) = (ρ_κ a.val) ^ p • mapExterior ρ_κ _
          rw [mapExterior_smul, map_pow])
      rw [map_smul, h2, h1, map_smul, ihu]
  · simp [antiAwProd, hb]

end AntisymmetrizedSplitting

end AlgebraicGeometry.Cohomology.DeligneCup
