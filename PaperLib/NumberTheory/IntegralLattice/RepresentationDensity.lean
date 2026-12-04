/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import TauCeti.Data.ZMod.MulCastHom

/-!
# Representation Local Densities of Integral Quadratic Forms and Hanke's Lemma

Develops `modZMod` (reduction of `Q : QuadraticForm ℤ (Fin n → ℤ)` modulo any `N : ℕ` without
inverting `2`), representation local densities `repLocalDensityCount`, `repLocalDensityNorm`, and
`repLocalDensity` with `GL (Fin n) ℤ` invariance, Hanke's stabilization lemma for odd primes
`p ∤ m` (with a sharpness counterexample at `p = 3, m = 0`), and explicit mod-`p` counts and
local densities for rank-5 superspecial endomorphism lattices (`superspecialRankFiveForm`).
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `QuadraticMap.modZMod`: reduction modulo `N : ℕ` of an integral quadratic form without dividing
  by `2`.
* `QuadraticMap.repLocalDensityCount`, `QuadraticMap.repLocalDensityNorm`,
  `QuadraticMap.repLocalDensity`: mod-`p ^ a` representation counts, normalized counts, and
  representation local densities.
* `QuadraticMap.superspecialRankFiveForm`: rank-5 integral quadratic form
  `x y + ε z ^ 2 + p w ^ 2 - p ε u ^ 2`.

## Main results

* `QuadraticMap.modZMod_apply_intCast`, `QuadraticMap.modZMod_map_castHom`,
  `QuadraticMap.modZMod_comp_linearMap`: compatibility of `modZMod` with integer lifts,
  `ZMod.castHom`, and integral linear maps.
* `QuadraticMap.repLocalDensity_comp_gl`: `GL (Fin n) ℤ` invariance of `repLocalDensity`.
* `QuadraticMap.repLocalDensityCount_succ_of_odd_of_not_dvd`,
  `QuadraticMap.repLocalDensity_eq_of_odd_of_not_dvd`: Hanke's stabilization lemma for odd primes
  `p ∤ m`.
* `QuadraticMap.repLocalDensity_superspecialRankFiveForm`,
  `QuadraticMap.repLocalDensity_eq_zero_of_modZMod_eq_nonsquare_mul_sq`,
  `QuadraticMap.repLocalDensity_eq_two_of_modZMod_eq_square_mul_sq`,
  `QuadraticMap.repLocalDensity_le_two_of_modZMod_eq_mul_sq`: explicit local densities and bounds
  for rank-5 superspecial forms and degenerate rank-1 mod-`p` reductions.

## References

* J. Hanke, *Local densities and explicit bounds for representability by a quadratic form*,
  Duke Math. J. **124** (2004), no. 2, 351–388, Lemma 3.2.
* Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge Tracts in Mathematics **106**,
  Cambridge University Press, 1993, Chapter 5.
-/

public section

open Filter Topology

namespace QuadraticMap

section ModZMod

variable {n : ℕ}

private lemma exists_int_lift_vec {N m : ℕ} (v : Fin m → ZMod N) :
    ∃ x : Fin m → ℤ, (fun i ↦ (x i : ZMod N)) = v := by
  choose x hx using fun i ↦ ZMod.intCast_surjective (v i)
  exact ⟨x, funext hx⟩

/-- Reduction of an integral quadratic form `Q : QuadraticForm ℤ (Fin n → ℤ)` modulo `N : ℕ`,
defined explicitly on diagonal and upper-triangular cross terms so it works for all `N` without
requiring `2` to be invertible. -/
@[expose] def modZMod (Q : QuadraticForm ℤ (Fin n → ℤ)) (N : ℕ) :
    QuadraticForm (ZMod N) (Fin n → ZMod N) :=
  ∑ i : Fin n, (Q (Pi.single i 1) : ZMod N) • QuadraticMap.proj i i +
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      ((QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) : ℤ) : ZMod N) •
        QuadraticMap.proj i j

/-- Definitional equation for `modZMod`. -/
theorem modZMod_def (Q : QuadraticForm ℤ (Fin n → ℤ)) (N : ℕ) :
    Q.modZMod N = ∑ i : Fin n, (Q (Pi.single i 1) : ZMod N) • QuadraticMap.proj i i +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ((QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) : ℤ) : ZMod N) •
          QuadraticMap.proj i j := rfl

/-- Explicit coordinate expansion of `Q.modZMod N v`. -/
theorem modZMod_apply (Q : QuadraticForm ℤ (Fin n → ℤ)) (N : ℕ) (v : Fin n → ZMod N) :
    Q.modZMod N v = ∑ i : Fin n, (Q (Pi.single i 1) : ZMod N) * v i ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ((QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) : ℤ) : ZMod N) *
          (v i * v j) := by
  simp only [modZMod, add_apply, sum_apply, smul_apply, smul_eq_mul, QuadraticMap.proj_apply]
  simp_rw [← pow_two]

private lemma quadraticForm_int_apply_eq_sum (Q : QuadraticForm ℤ (Fin n → ℤ)) (v : Fin n → ℤ) :
    Q v =
      ∑ i : Fin n, Q (Pi.single i 1) * v i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) * (v i * v j) := by
  let e (k : Fin n) : Fin n → ℤ := Pi.single k 1
  -- Step 1: realize the upper-triangular coordinate formula via a bilinear form `B`.
  let B : LinearMap.BilinForm ℤ (Fin n → ℤ) :=
    LinearMap.mk₂ ℤ
      (fun x y ↦ ∑ i : Fin n, Q (e i) * (x i * y i) +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, QuadraticMap.polar Q (e i) (e j) * (x i * y j))
      (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; abel)
      (fun a x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel)
      (fun a x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  let Q' : QuadraticForm ℤ (Fin n → ℤ) := B.toQuadraticMap
  -- Step 2: verify `Q'` matches `Q` on basis vectors and upper-triangular polar values.
  have hQ'_single (k : Fin n) : Q' (e k) = Q (e k) := by
    have hdiag : ∀ i, Q (e i) * (e k i * e k i) = if i = k then Q (e k) else 0 := fun i ↦ by
      by_cases hi : i = k <;> simp [e, hi]
    have hoff : ∀ i, ∑ j ∈ Finset.Ioi i,
        QuadraticMap.polar Q (e i) (e j) * (e k i * e k j) = 0 := fun i ↦
      Finset.sum_eq_zero fun j hj ↦ by
        by_cases hi : i = k
        · subst hi; simp [e, (Finset.mem_Ioi.mp hj).ne']
        · simp [e, hi]
    simp [Q', B, LinearMap.BilinMap.toQuadraticMap_apply, hdiag, hoff]
  have hB_single_lt {k l : Fin n} (hkl : k < l) :
      B (e k) (e l) = QuadraticMap.polar Q (e k) (e l) ∧ B (e l) (e k) = 0 := by
    have hd (a b : Fin n) (hab : a ≠ b) : ∀ i, Q (e i) * (e a i * e b i) = 0 := fun i ↦ by
      by_cases hi : i = a <;> simp [e, hi, hab]
    have ho1 : ∑ i, ∑ j ∈ Finset.Ioi i, QuadraticMap.polar Q (e i) (e j) * (e k i * e l j) =
        QuadraticMap.polar Q (e k) (e l) := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [e, hi])
          (fun hk ↦ absurd (Finset.mem_univ k) hk),
        Finset.sum_eq_single l (fun j _ hj ↦ by simp [e, hj])
          (fun hl ↦ absurd (Finset.mem_Ioi.mpr hkl) hl)]
      simp [e]
    have ho2 : ∑ i, ∑ j ∈ Finset.Ioi i, QuadraticMap.polar Q (e i) (e j) * (e l i * e k j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        by_cases hi : i = l
        · subst hi; simp [e, (hkl.trans (Finset.mem_Ioi.mp hj)).ne']
        · simp [e, hi]
    exact ⟨by simp [B, hd k l hkl.ne, ho1], by simp [B, hd l k hkl.ne.symm, ho2]⟩
  -- Step 3: show `D := Q - Q'` vanishes on all pairs via polar bilinearity, then on `v`.
  let D : QuadraticForm ℤ (Fin n → ℤ) := Q - Q'
  have hD_single (k : Fin n) : D (e k) = 0 := by simp [D, hQ'_single k]
  have hD_polar_single (k l : Fin n) : QuadraticMap.polar D (e k) (e l) = 0 := by
    have hsub (x y) : QuadraticMap.polar D x y =
        QuadraticMap.polar Q x y - QuadraticMap.polar Q' x y := by
      simp only [QuadraticMap.polar, D, sub_apply]; ring
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · obtain ⟨h1, h2⟩ := hB_single_lt hkl
      rw [hsub, LinearMap.BilinMap.polar_toQuadraticMap, h1, h2, add_zero, sub_self]
    · simp [QuadraticMap.polar_self, hD_single k]
    · obtain ⟨h1, h2⟩ := hB_single_lt hlk
      rw [QuadraticMap.polar_comm, hsub, LinearMap.BilinMap.polar_toQuadraticMap, h1, h2,
        add_zero, sub_self]
  have hD_polar (x y : Fin n → ℤ) : QuadraticMap.polar D x y = 0 := by
    have hx : x = ∑ k, x k • e k := by ext i; simp [e, Pi.single_apply]
    have hy : y = ∑ l, y l • e l := by ext i; simp [e, Pi.single_apply]
    rw [hx, hy, ← QuadraticMap.polarBilin_apply_apply]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
      smul_eq_mul, QuadraticMap.polarBilin_apply_apply, hD_polar_single, mul_zero,
      Finset.sum_const_zero]
  have hD_zero : D v = 0 := by
    have hv : v = ∑ k, v k • e k := by ext i; simp [e, Pi.single_apply]
    rw [hv]; clear hv
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, map_zero]
    | cons a s _ ih =>
      have h := hD_polar (v a • e a) (∑ x ∈ s, v x • e x)
      rw [QuadraticMap.polar, sub_eq_zero, sub_eq_iff_eq_add] at h
      rw [Finset.sum_cons, show D (v a • e a + ∑ x ∈ s, v x • e x) =
        D (v a • e a) + D (∑ x ∈ s, v x • e x) by linarith, ih, D.map_smul, hD_single a,
        smul_zero, zero_add]
  have hQv : Q v = Q' v := sub_eq_zero.mp hD_zero
  dsimp [Q', B] at hQv
  simpa [e, pow_two] using hQv

/-- Evaluating `Q.modZMod N` on the mod-`N` reduction of `v : Fin n → ℤ` agrees with reducing
`Q v` modulo `N`. -/
@[simp]
theorem modZMod_apply_intCast (Q : QuadraticForm ℤ (Fin n → ℤ)) (N : ℕ) (v : Fin n → ℤ) :
    Q.modZMod N (fun i ↦ (v i : ZMod N)) = (Q v : ZMod N) := by
  rw [modZMod_apply, quadraticForm_int_apply_eq_sum Q v]; push_cast; rfl

/-- Reducing `Q.modZMod M` via `ZMod.castHom` agrees with `Q.modZMod N` when `N ∣ M`. -/
theorem modZMod_map_castHom {M N : ℕ} (h : N ∣ M) (Q : QuadraticForm ℤ (Fin n → ℤ))
    (v : Fin n → ZMod M) :
    Q.modZMod N (fun i ↦ ZMod.castHom h (ZMod N) (v i)) =
      ZMod.castHom h (ZMod N) (Q.modZMod M v) := by
  obtain ⟨x, rfl⟩ := exists_int_lift_vec v
  simp only [map_intCast, modZMod_apply_intCast]

/-- Polar bilinear pairing of `Q.modZMod N` on integer lifts reduces the polar pairing of `Q`. -/
theorem polar_modZMod_intCast (Q : QuadraticForm ℤ (Fin n → ℤ)) (N : ℕ) (u v : Fin n → ℤ) :
    QuadraticMap.polar (Q.modZMod N) (fun i ↦ (u i : ZMod N)) (fun i ↦ (v i : ZMod N)) =
      ((QuadraticMap.polar Q u v : ℤ) : ZMod N) := by
  rw [QuadraticMap.polar, QuadraticMap.polar,
    show (fun i ↦ (u i : ZMod N)) + (fun i ↦ (v i : ZMod N)) =
      fun i ↦ ((u + v) i : ZMod N) by ext i; simp,
    modZMod_apply_intCast, modZMod_apply_intCast, modZMod_apply_intCast]
  push_cast; ring

/-- Functoriality of `modZMod` under any linear map `Tmod` lifting
`T : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)` modulo `N`. -/
theorem modZMod_comp_linearMap_eq {m n : ℕ} (Q : QuadraticForm ℤ (Fin n → ℤ))
    (T : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (N : ℕ)
    (Tmod : (Fin m → ZMod N) →ₗ[ZMod N] (Fin n → ZMod N))
    (hT : ∀ v : Fin m → ℤ, Tmod (fun i ↦ (v i : ZMod N)) = fun j ↦ (T v j : ZMod N)) :
    (Q.comp T).modZMod N = (Q.modZMod N).comp Tmod := by
  ext w
  obtain ⟨v, rfl⟩ := exists_int_lift_vec w
  simp [hT v]

/-- Functoriality of `modZMod` under precomposition with an integral linear map `T`. -/
theorem modZMod_comp_linearMap {m n : ℕ} (Q : QuadraticForm ℤ (Fin n → ℤ))
    (T : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (N : ℕ) :
    (Q.comp T).modZMod N = (Q.modZMod N).comp
      (Matrix.toLin' ((LinearMap.toMatrix' T).map (Int.castRingHom (ZMod N)))) := by
  refine modZMod_comp_linearMap_eq Q T N _ fun v ↦ ?_; ext j
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
  have hT : T v j = (LinearMap.toMatrix' T).mulVec v j := by
    have h := congrArg (· v) (Matrix.toLin'_toMatrix' T).symm
    simp only [Matrix.toLin'_apply] at h; exact congrFun h j
  rw [hT, Matrix.mulVec, dotProduct]; push_cast; rfl

end ModZMod

section RepDensity

variable {n : ℕ}

/-- Number of vectors `v ∈ (ZMod (p ^ a)) ^ n` satisfying `Q.modZMod (p ^ a) v = m`
modulo `p ^ a`. -/
@[expose] noncomputable def repLocalDensityCount (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ)
    (a : ℕ) : ℕ :=
  Nat.card {v : Fin n → ZMod (p ^ a) // Q.modZMod (p ^ a) v = (m : ZMod (p ^ a))}

/-- Definitional equation for `repLocalDensityCount`. -/
theorem repLocalDensityCount_def (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) (a : ℕ) :
    repLocalDensityCount p Q m a =
      Nat.card {v : Fin n → ZMod (p ^ a) // Q.modZMod (p ^ a) v = (m : ZMod (p ^ a))} :=
  rfl

/-- At level `a = 0`, `repLocalDensityCount p Q m 0 = 1`. -/
@[simp]
theorem repLocalDensityCount_zero (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) :
    repLocalDensityCount p Q m 0 = 1 := by
  rw [repLocalDensityCount, pow_zero]
  let : Unique {v : Fin n → ZMod 1 // Q.modZMod 1 v = (m : ZMod 1)} :=
    ⟨⟨⟨0, Subsingleton.elim _ _⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

/-- At level `a = 1`, `repLocalDensityCount p Q m 1` is the number of solutions to
`Q.modZMod p v = m` over `ZMod p`. -/
theorem repLocalDensityCount_one_eq (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) :
    repLocalDensityCount p Q m 1 =
      Nat.card {v : Fin n → ZMod p // Q.modZMod p v = (m : ZMod p)} := by
  rw [repLocalDensityCount]
  let e := ZMod.ringEquivCongr (pow_one p)
  have he (v : Fin n → ZMod (p ^ 1)) : Q.modZMod p (fun i ↦ e (v i)) = e (Q.modZMod (p ^ 1) v) := by
    have hcast : e.toRingHom = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) :=
      RingHom.ext_zmod _ _
    change Q.modZMod p (fun i ↦ e.toRingHom (v i)) = e.toRingHom (Q.modZMod (p ^ 1) v)
    rw [hcast, modZMod_map_castHom]
  refine Nat.card_congr
    ⟨fun ⟨v, hv⟩ ↦ ⟨fun i ↦ e (v i), by rw [he, hv, ← RingEquiv.coe_toRingHom, map_intCast]⟩,
     fun ⟨w, hw⟩ ↦ ⟨fun i ↦ e.symm (w i), e.injective (by
       have h1 := he (fun i ↦ e.symm (w i)); simp only [e.apply_symm_apply] at h1
       rw [← h1, hw, ← RingEquiv.coe_toRingHom, map_intCast])⟩,
     fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ e.symm_apply_apply (v i)),
     fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦ e.apply_symm_apply (w i))⟩

/-- In rank `0`, the representation count modulo `p ^ a` is `1` when `p ^ a ∣ m` and `0`
otherwise. -/
theorem repLocalDensityCount_fin_zero (p : ℕ) (Q : QuadraticForm ℤ (Fin 0 → ℤ)) (m : ℤ)
    (a : ℕ) :
    repLocalDensityCount p Q m a = if (m : ZMod (p ^ a)) = 0 then 1 else 0 := by
  rw [repLocalDensityCount]
  have hQ (v : Fin 0 → ZMod (p ^ a)) : Q.modZMod (p ^ a) v = 0 := by
    rw [Subsingleton.elim v 0, map_zero]
  split_ifs with hm
  · let : Unique {v : Fin 0 → ZMod (p ^ a) // Q.modZMod (p ^ a) v = (m : ZMod (p ^ a))} :=
      ⟨⟨⟨0, by rw [hQ, hm]⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  · let : IsEmpty {v : Fin 0 → ZMod (p ^ a) // Q.modZMod (p ^ a) v = (m : ZMod (p ^ a))} :=
      ⟨fun ⟨v, hv⟩ ↦ hm (by rw [← hv, hQ])⟩
    exact Nat.card_of_isEmpty

/-- Invariance of `repLocalDensityCount` under `GL (Fin n) ℤ` integral change of basis. -/
theorem repLocalDensityCount_comp_gl (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) (a : ℕ)
    (g : GL (Fin n) ℤ) :
    repLocalDensityCount p (Q.comp (Matrix.toLin' g.1)) m a = repLocalDensityCount p Q m a := by
  rw [repLocalDensityCount, repLocalDensityCount]
  let gmod : GL (Fin n) (ZMod (p ^ a)) :=
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod (p ^ a))) g
  have hcomp : (Q.comp (Matrix.toLin' g.1)).modZMod (p ^ a) =
      (Q.modZMod (p ^ a)).comp (Matrix.toLin' gmod.1) := by
    simpa [gmod, Matrix.GeneralLinearGroup.map, LinearMap.toMatrix'_toLin'] using
      modZMod_comp_linearMap Q (Matrix.toLin' g.1) (p ^ a)
  refine Nat.card_congr
    ⟨fun v ↦ ⟨gmod.1.mulVec v.1, by simpa [hcomp] using v.2⟩,
     fun w ↦ ⟨gmod⁻¹.1.mulVec w.1, by
       rw [hcomp, QuadraticMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
         Units.mul_inv, Matrix.one_mulVec]; exact w.2⟩,
     fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec]),
     fun w ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])⟩

/-- Normalized representation count `p ^ (a * (1 - n)) * #{v ∈ (ZMod (p ^ a))^n : Q(v) = m}`. -/
@[expose] noncomputable def repLocalDensityNorm (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ)
    (a : ℕ) : ℝ :=
  (p : ℝ) ^ ((a : ℤ) * (1 - (n : ℤ))) * (repLocalDensityCount p Q m a : ℝ)

/-- Definitional equation for `repLocalDensityNorm`. -/
theorem repLocalDensityNorm_def (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) (a : ℕ) :
    repLocalDensityNorm p Q m a =
      (p : ℝ) ^ ((a : ℤ) * (1 - (n : ℤ))) * (repLocalDensityCount p Q m a : ℝ) :=
  rfl

/-- Normalized representation counts are nonnegative. -/
theorem repLocalDensityNorm_nonneg (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) (a : ℕ) :
    0 ≤ repLocalDensityNorm p Q m a :=
  mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

/-- Normalized representation count at level `a = 1`. -/
theorem repLocalDensityNorm_one (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) :
    repLocalDensityNorm p Q m 1 =
      (p : ℝ) ^ (1 - (n : ℤ)) * (repLocalDensityCount p Q m 1 : ℝ) := by
  simp [repLocalDensityNorm]

/-- Invariance of `repLocalDensityNorm` under `GL (Fin n) ℤ` integral change of basis. -/
theorem repLocalDensityNorm_comp_gl (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) (a : ℕ)
    (g : GL (Fin n) ℤ) :
    repLocalDensityNorm p (Q.comp (Matrix.toLin' g.1)) m a = repLocalDensityNorm p Q m a := by
  simp [repLocalDensityNorm, repLocalDensityCount_comp_gl]

/-- Representation local density `δ(p, Q, m) = lim_{a → ∞} p ^ (a * (1 - n)) * N_{p^a}(Q, m)`. -/
@[expose] noncomputable def repLocalDensity (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) :
    ℝ :=
  Filter.limUnder Filter.atTop (repLocalDensityNorm p Q m)

/-- Definitional equation for `repLocalDensity`. -/
theorem repLocalDensity_def (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ) :
    repLocalDensity p Q m = Filter.limUnder Filter.atTop (repLocalDensityNorm p Q m) :=
  rfl

/-- When the normalized local density sequence converges, its limit `repLocalDensity p Q m` is
nonnegative. -/
theorem repLocalDensity_nonneg_of_tendsto {p : ℕ} {Q : QuadraticForm ℤ (Fin n → ℤ)} {m : ℤ}
    {x : ℝ} (hx : Filter.Tendsto (repLocalDensityNorm p Q m) Filter.atTop (𝓝 x)) :
    0 ≤ repLocalDensity p Q m := by
  rw [repLocalDensity, hx.limUnder_eq]
  exact ge_of_tendsto hx (Eventually.of_forall fun a ↦ repLocalDensityNorm_nonneg p Q m a)

/-- Invariance of `repLocalDensity` under `GL (Fin n) ℤ` integral change of basis. -/
theorem repLocalDensity_comp_gl (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℤ)
    (g : GL (Fin n) ℤ) :
    repLocalDensity p (Q.comp (Matrix.toLin' g.1)) m = repLocalDensity p Q m := by
  simp only [repLocalDensity]; congr 1; ext a; exact repLocalDensityNorm_comp_gl p Q m a g

end RepDensity

section Hanke

private lemma zmod_pow_ne_zero_of_not_dvd {p : ℕ} {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) {a : ℕ}
    (ha : 1 ≤ a) : (m : ZMod (p ^ a)) ≠ 0 := fun h0 ↦
  hm ((dvd_pow_self (p : ℤ) (by omega)).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd m _).mp h0))

private lemma zmod_ne_zero_of_not_dvd {p : ℕ} {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) :
    (m : ZMod p) ≠ 0 := fun h0 ↦ hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma two_zmod_ne_zero (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := fun h20 ↦
  hp ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h20) |>.resolve_left
    (Fact.out : p.Prime).ne_one)

private lemma linearMap_surjective_of_apply_ne_zero {L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {w₀ : Fin n → ZMod p} (hw₀ : L w₀ ≠ 0) : Function.Surjective L := fun r ↦
  ⟨(r * (L w₀)⁻¹) • w₀, by
    rw [LinearMap.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw₀, mul_one]⟩

private lemma natCard_fiber_linearMap_surjective {L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hL : Function.Surjective L) (r : ZMod p) :
    Nat.card {w : Fin n → ZMod p // L w = r} = p ^ (n - 1) := by
  obtain ⟨w₁, hw₁⟩ := hL r
  have heq : {w : Fin n → ZMod p // L w = r} ≃ LinearMap.ker L :=
    ⟨fun ⟨w, hw⟩ ↦ ⟨w - w₁, by simp [LinearMap.mem_ker, hw, hw₁]⟩,
     fun ⟨k, hk⟩ ↦ ⟨k + w₁, by simp [LinearMap.mem_ker.mp hk, hw₁]⟩,
     fun ⟨_, _⟩ ↦ Subtype.ext (sub_add_cancel _ _),
     fun ⟨_, _⟩ ↦ Subtype.ext (add_sub_cancel_right _ _)⟩
  rw [Nat.card_congr heq]
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective (f := L.toAddMonoidHom) hL
  have hker : Nat.card (LinearMap.ker L) = Nat.card L.toAddMonoidHom.ker := rfl
  rw [← hker, Nat.card_zmod, Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.card_zmod]
    at hcard
  have hn : 1 ≤ n := by
    by_contra hn0; have hn' : n = 0 := by omega
    have : Subsingleton (Fin n → ZMod p) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 (hn' ▸ i)⟩
    obtain ⟨w₂, hw₂⟩ := hL 1
    exact one_ne_zero (hw₂.symm.trans (by rw [Subsingleton.elim w₂ 0, map_zero]))
  rw [show p ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]] at hcard
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos hcard

/-- **Hanke's Stabilization Lemma (counting step)**: for an odd prime `p` not dividing `m` and
`a ≥ 1`, every mod-`p ^ a` representation of `m` lifts to `p ^ (n - 1)` representations modulo
`p ^ (a + 1)`. -/
theorem repLocalDensityCount_succ_of_odd_of_not_dvd (hp : p ≠ 2)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) {a : ℕ} (ha : 1 ≤ a) :
    repLocalDensityCount p Q m (a + 1) = p ^ (n - 1) * repLocalDensityCount p Q m a := by
  by_cases hn : n = 0
  · subst hn
    simp [repLocalDensityCount_fin_zero, zmod_pow_ne_zero_of_not_dvd hm ha,
      zmod_pow_ne_zero_of_not_dvd hm (by omega : 1 ≤ a + 1)]
  have hmul : p * p ^ a = p ^ (a + 1) := (pow_succ' p a).symm
  have hdvd : p ^ a ∣ p ^ (a + 1) := pow_dvd_pow p (Nat.le_succ a)
  let cast : ZMod (p ^ (a + 1)) →+* ZMod (p ^ a) := ZMod.castHom hdvd (ZMod (p ^ a))
  let μ : ZMod p →+ ZMod (p ^ (a + 1)) := ZMod.mulCastHom (p ^ a) hmul
  have hμ_inj : Function.Injective μ :=
    ZMod.mulCastHom_injective (p ^ a) hmul (pow_ne_zero a (Fact.out : p.Prime).ne_zero)
  let S (k : ℕ) := {v : Fin n → ZMod (p ^ k) // Q.modZMod (p ^ k) v = (m : ZMod (p ^ k))}
  let π : S (a + 1) → S a := fun ⟨v, hv⟩ ↦
    ⟨fun i ↦ cast (v i), by rw [modZMod_map_castHom hdvd Q v, hv, map_intCast]⟩
  -- Step 1: show every fiber `π⁻¹(v₀)` has cardinality `p ^ (n - 1)` via Hensel linearization.
  have hfib : ∀ v₀ : S a, Nat.card {v : S (a + 1) // π v = v₀} = p ^ (n - 1) := by
    intro ⟨v₀, hv₀⟩
    obtain ⟨x₀, hx₀⟩ := exists_int_lift_vec v₀
    have hQx : (Q x₀ : ZMod (p ^ a)) = (m : ZMod (p ^ a)) := by
      rw [← modZMod_apply_intCast, hx₀, hv₀]
    have hdiff_ker : cast ((m - Q x₀ : ℤ) : ZMod (p ^ (a + 1))) = 0 := by
      rw [map_intCast, Int.cast_sub, sub_eq_zero, eq_comm]; exact hQx
    obtain ⟨r₀, hr₀⟩ := (ZMod.exact_mulCastHom_castHom (p ^ a) hmul _).mp hdiff_ker
    -- Step 2: construct the surjective mod-`p` linearized map `L := B_Q(x₀, ·) mod p`.
    let L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      QuadraticMap.polarBilin (Q.modZMod p) (fun i ↦ (x₀ i : ZMod p))
    have hL_surj : Function.Surjective L := by
      have hL_self : L (fun i ↦ (x₀ i : ZMod p)) = 2 * (m : ZMod p) := by
        simp only [L, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hQxp : (Q x₀ : ZMod p) = (m : ZMod p) := by
          simpa using congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) hQx
        rw [modZMod_apply_intCast, hQxp, mul_comm]
      have hne0 : L (fun i ↦ (x₀ i : ZMod p)) ≠ 0 := by
        rw [hL_self]; exact mul_ne_zero (two_zmod_ne_zero hp) (zmod_ne_zero_of_not_dvd hm)
      exact linearMap_surjective_of_apply_ne_zero hne0
    -- Step 3: expand `Q(x₀ + p ^ a y)` modulo `p ^ (a + 1)` using `p ^ (2a) ≡ 0`.
    have hLift_eq (y : Fin n → ℤ) :
        Q.modZMod (p ^ (a + 1)) (fun i ↦ (x₀ i : ZMod (p ^ (a + 1))) + μ (y i : ZMod p)) =
          (Q x₀ : ZMod (p ^ (a + 1))) + μ ((QuadraticMap.polar Q x₀ y : ℤ) : ZMod p) := by
      have hvec : (fun i ↦ (x₀ i : ZMod (p ^ (a + 1))) + μ (y i : ZMod p)) =
          fun i ↦ ((x₀ i + (p : ℤ) ^ a * y i : ℤ) : ZMod (p ^ (a + 1))) := by
        ext i; simp only [μ, ZMod.mulCastHom_intCast]; push_cast; ring
      rw [hvec, modZMod_apply_intCast]
      have hquad : Q (x₀ + ((p : ℤ) ^ a) • y) =
          Q x₀ + ((p : ℤ) ^ a) ^ 2 * Q y + (p : ℤ) ^ a * QuadraticMap.polar Q x₀ y := by
        rw [QuadraticMap.map_add Q, Q.map_smul, smul_eq_mul, QuadraticMap.polar_smul_right,
          smul_eq_mul]; ring
      rw [show (fun i ↦ x₀ i + (p : ℤ) ^ a * y i) = x₀ + ((p : ℤ) ^ a) • y from rfl, hquad]
      have hsq_zero : ((p : ZMod (p ^ (a + 1))) ^ a) ^ 2 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (((p : ℤ) ^ a) ^ 2) (p ^ (a + 1))).mpr
          (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega))
        simpa using h
      push_cast; rw [hsq_zero, zero_mul, add_zero]
      simp only [μ, ZMod.mulCastHom_intCast]; push_cast; ring
    -- Step 4: identify the fiber `π⁻¹(v₀)` with the affine hyperplane `{w | L w = r₀}`.
    have hker_vi (v : S (a + 1)) (hpv : π v = ⟨v₀, hv₀⟩) (i : Fin n) :
        cast (v.1 i - (x₀ i : ZMod (p ^ (a + 1)))) = 0 := by
      have hvi : cast (v.1 i) = v₀ i := congrFun (congrArg Subtype.val hpv) i
      rw [map_sub, hvi, ← congrFun hx₀ i, map_intCast, sub_self]
    let lift (v : S (a + 1)) (hpv : π v = ⟨v₀, hv₀⟩) (i : Fin n) : ZMod p :=
      Classical.choose ((ZMod.exact_mulCastHom_castHom (p ^ a) hmul _).mp (hker_vi v hpv i))
    have hlift (v : S (a + 1)) (hpv : π v = ⟨v₀, hv₀⟩) (i : Fin n) :
        μ (lift v hpv i) = v.1 i - (x₀ i : ZMod (p ^ (a + 1))) :=
      Classical.choose_spec ((ZMod.exact_mulCastHom_castHom (p ^ a) hmul _).mp (hker_vi v hpv i))
    let wLift (w : Fin n → ZMod p) (hw : L w = r₀) : S (a + 1) :=
      ⟨fun i ↦ (x₀ i : ZMod (p ^ (a + 1))) + μ (w i), by
        obtain ⟨y, hy⟩ := exists_int_lift_vec w
        rw [← hy, hLift_eq y, show ((QuadraticMap.polar Q x₀ y : ℤ) : ZMod p) = r₀ by
          rw [← polar_modZMod_intCast, hy]; exact hw, hr₀]; simp⟩
    have hwLift_π (w : Fin n → ZMod p) (hw : L w = r₀) : π (wLift w hw) = ⟨v₀, hv₀⟩ :=
      Subtype.ext (funext fun i ↦ by
        dsimp only [π, wLift]
        rw [map_add, ZMod.castHom_mulCastHom, add_zero, map_intCast, congrFun hx₀ i])
    have hequiv : {v : S (a + 1) // π v = ⟨v₀, hv₀⟩} ≃ {w : Fin n → ZMod p // L w = r₀} :=
      ⟨fun ⟨v, hpv⟩ ↦ ⟨lift v hpv, by
        obtain ⟨y, hy⟩ := exists_int_lift_vec (lift v hpv)
        have hv_eq : v.1 = fun i ↦ (x₀ i : ZMod (p ^ (a + 1))) + μ (y i : ZMod p) := by
          ext i; rw [congrFun hy i, hlift v hpv i, add_sub_cancel]
        have hQ_eq := hLift_eq y; rw [← hv_eq, v.2] at hQ_eq
        have hL_eq : L (lift v hpv) = ((QuadraticMap.polar Q x₀ y : ℤ) : ZMod p) := by
          simp only [L, QuadraticMap.polarBilin_apply_apply]
          rw [← hy, polar_modZMod_intCast]
        rw [hL_eq]; apply hμ_inj; rw [hr₀, Int.cast_sub]; linear_combination -hQ_eq⟩,
       fun ⟨w, hw⟩ ↦ ⟨wLift w hw, hwLift_π w hw⟩,
       fun ⟨v, hpv⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ by
         dsimp [wLift]; rw [hlift v hpv i, add_sub_cancel],
       fun ⟨w, hw⟩ ↦ Subtype.ext <| funext fun i ↦ hμ_inj <|
         (hlift (wLift w hw) (hwLift_π w hw) i).trans (add_sub_cancel_left _ _)⟩
    rw [Nat.card_congr hequiv]; exact natCard_fiber_linearMap_surjective hL_surj r₀
  rw [repLocalDensityCount, repLocalDensityCount]
  change Nat.card (S (a + 1)) = p ^ (n - 1) * Nat.card (S a)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Nat.card_eq_fintype_card]

/-- For an odd prime `p` not dividing `m`, the normalized local density count is constant for all
levels `a ≥ 1`, equal to its value at `a = 1`. -/
theorem repLocalDensityNorm_eq_one_of_odd_of_not_dvd (hp : p ≠ 2)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) {a : ℕ} (ha : 1 ≤ a) :
    repLocalDensityNorm p Q m a =
      (p : ℝ) ^ (1 - (n : ℤ)) * (repLocalDensityCount p Q m 1 : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  induction a, ha using Nat.le_induction with
  | base => exact repLocalDensityNorm_one p Q m
  | succ k hk ih =>
    rw [repLocalDensityNorm_def, repLocalDensityCount_succ_of_odd_of_not_dvd hp Q hm hk]
    by_cases hn : n = 0
    · subst hn
      simp [repLocalDensityCount_fin_zero, zmod_pow_ne_zero_of_not_dvd hm hk,
        zmod_pow_ne_zero_of_not_dvd hm le_rfl]
    · rw [← ih, repLocalDensityNorm_def]; push_cast
      rw [show ((k : ℤ) + 1) * (1 - (n : ℤ)) = (k : ℤ) * (1 - (n : ℤ)) + (1 - (n : ℤ)) by ring,
        zpow_add₀ hp0, show (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      field_simp

/-- For an odd prime `p` not dividing `m`, the normalized local density sequence converges to
`p ^ (1 - n) * N_p(Q, m)`. -/
theorem tendsto_repLocalDensityNorm_of_odd_of_not_dvd (hp : p ≠ 2)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) :
    Filter.Tendsto (repLocalDensityNorm p Q m) Filter.atTop
      (𝓝 ((p : ℝ) ^ (1 - (n : ℤ)) * (repLocalDensityCount p Q m 1 : ℝ))) :=
  tendsto_const_nhds.congr' <| (Filter.eventually_ge_atTop 1).mono fun _ ha ↦
    (repLocalDensityNorm_eq_one_of_odd_of_not_dvd hp Q hm ha).symm

/-- **Hanke's Stabilization Lemma**: for an odd prime `p` not dividing `m`, the representation local
density `δ(p, Q, m)` equals `p ^ (1 - n) * N_p(Q, m)`. -/
theorem repLocalDensity_eq_of_odd_of_not_dvd (hp : p ≠ 2)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) :
    repLocalDensity p Q m =
      (p : ℝ) ^ (1 - (n : ℤ)) * (repLocalDensityCount p Q m 1 : ℝ) :=
  (tendsto_repLocalDensityNorm_of_odd_of_not_dvd hp Q hm).limUnder_eq

private lemma repLocalDensityCount_sq_zero_mod (k : ℕ) :
    repLocalDensityCount 3 (QuadraticMap.proj (R := ℤ) (0 : Fin 1) 0) 0 k =
      Nat.card {x : ZMod (3 ^ k) // x ^ 2 = 0} := by
  rw [repLocalDensityCount]
  exact Nat.card_congr
    ⟨fun ⟨v, hv⟩ ↦ ⟨v 0, by rw [modZMod_apply] at hv; simpa [QuadraticMap.proj_apply] using hv⟩,
     fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, by rw [modZMod_apply]; simpa [QuadraticMap.proj_apply] using hx⟩,
     fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl),
     fun ⟨_, _⟩ ↦ Subtype.ext rfl⟩

/-- Sharpness witness for Hanke's lemma at `p ∣ m`: for `p = 3`, `Q(x) = x ^ 2`, `m = 0`, the
normalized count at level `a = 1` is `1`. -/
theorem repLocalDensityNorm_three_sq_zero_one :
    repLocalDensityNorm 3 (QuadraticMap.proj (R := ℤ) (0 : Fin 1) 0) 0 1 = 1 := by
  rw [repLocalDensityNorm_def, show repLocalDensityCount 3
    (QuadraticMap.proj (R := ℤ) (0 : Fin 1) 0) 0 1 = 1 by
      rw [repLocalDensityCount_sq_zero_mod 1, Nat.card_eq_fintype_card]; decide]
  norm_num

/-- Sharpness witness for Hanke's lemma at `p ∣ m`: for `p = 3`, `Q(x) = x ^ 2`, `m = 0`, the
normalized count at level `a = 2` is `3 ≠ 1`. -/
theorem repLocalDensityNorm_three_sq_zero_two :
    repLocalDensityNorm 3 (QuadraticMap.proj (R := ℤ) (0 : Fin 1) 0) 0 2 = 3 := by
  rw [repLocalDensityNorm_def, show repLocalDensityCount 3
    (QuadraticMap.proj (R := ℤ) (0 : Fin 1) 0) 0 2 = 3 by
      rw [repLocalDensityCount_sq_zero_mod 2, Nat.card_eq_fintype_card]; decide]
  norm_num

/-- Sharpness witness for Hanke's lemma at `p ∣ m`: the normalized counts for `p = 3`,
`Q(x) = x ^ 2`, `m = 0` differ at levels `a = 1` and `a = 2`. -/
theorem repLocalDensityNorm_three_sq_zero_ne :
    repLocalDensityNorm 3 (QuadraticMap.proj (R := ℤ) (0 : Fin 1) 0) 0 2 ≠
      repLocalDensityNorm 3 (QuadraticMap.proj (R := ℤ) (0 : Fin 1) 0) 0 1 := by
  rw [repLocalDensityNorm_three_sq_zero_two, repLocalDensityNorm_three_sq_zero_one]; norm_num

end Hanke

section SuperspecialRankFive

variable {p : ℕ} [Fact p.Prime]

/-- The rank-5 integral quadratic form `x y + ε z^2 + p w^2 - p ε u^2` attached to a superspecial
point in `A_2` in characteristic `p`. -/
@[expose] def superspecialRankFiveForm (p : ℕ) (ε : ℤ) : QuadraticForm ℤ (Fin 5 → ℤ) :=
  QuadraticMap.proj 0 1 + ε • QuadraticMap.proj 2 2 + (p : ℤ) • QuadraticMap.proj 3 3 -
    ((p : ℤ) * ε) • QuadraticMap.proj 4 4

/-- Coordinate evaluation formula for `superspecialRankFiveForm`. -/
@[simp]
theorem superspecialRankFiveForm_apply (p : ℕ) (ε : ℤ) (v : Fin 5 → ℤ) :
    superspecialRankFiveForm p ε v =
      v 0 * v 1 + ε * v 2 ^ 2 + (p : ℤ) * v 3 ^ 2 - (p : ℤ) * ε * v 4 ^ 2 := by
  simp only [superspecialRankFiveForm, sub_apply, add_apply, smul_apply, smul_eq_mul,
    QuadraticMap.proj_apply]
  ring

/-- Reduction of `superspecialRankFiveForm p ε` modulo `p`. -/
@[simp]
theorem modZMod_superspecialRankFiveForm (p : ℕ) (ε : ℤ) (v : Fin 5 → ZMod p) :
    (superspecialRankFiveForm p ε).modZMod p v = v 0 * v 1 + (ε : ZMod p) * v 2 ^ 2 := by
  obtain ⟨x, rfl⟩ := exists_int_lift_vec v
  rw [modZMod_apply_intCast, superspecialRankFiveForm_apply]
  push_cast; simp

private lemma zmod_ne_zero_of_legendreSym_eq_one {m : ℤ} (hm : legendreSym p m = 1) :
    (m : ZMod p) ≠ 0 := fun hm0 ↦ by
  have hz := (legendreSym.eq_zero_iff p m).mpr hm0; omega

private lemma not_dvd_of_legendreSym_eq_one {m : ℤ} (hm : legendreSym p m = 1) :
    ¬ ((p : ℤ) ∣ m) := fun hdvd ↦
  zmod_ne_zero_of_legendreSym_eq_one hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd)

private lemma mul_sq_ne_of_legendreSym {ε m : ℤ} (hε : legendreSym p ε = -1)
    (hm : legendreSym p m = 1) (z : ZMod p) : (ε : ZMod p) * z ^ 2 ≠ (m : ZMod p) := by
  intro h; have hm_ne := zmod_ne_zero_of_legendreSym_eq_one hm
  have hz_ne : z ≠ 0 := by rintro rfl; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at h; exact hm_ne h.symm
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hm_ne).mp hm
  refine (legendreSym.eq_neg_one_iff p).mp hε ⟨r * z⁻¹, ?_⟩
  calc (ε : ZMod p) = ((ε : ZMod p) * z ^ 2) * (z⁻¹) ^ 2 := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
    _ = (r * z⁻¹) * (r * z⁻¹) := by rw [h, hr]; ring

/-- Mod-`p` representation count for the full rank-5 superspecial form
`x y + ε z^2 + p w^2 - p ε u^2` when `ε` is a non-square and `m` is a nonzero square mod `p`. -/
theorem repLocalDensityCount_superspecialRankFiveForm_one {ε m : ℤ}
    (hε : legendreSym p ε = -1) (hm : legendreSym p m = 1) :
    repLocalDensityCount p (superspecialRankFiveForm p ε) m 1 = p ^ 3 * (p - 1) := by
  rw [repLocalDensityCount_one_eq]
  have heq : {v : Fin 5 → ZMod p //
      (superspecialRankFiveForm p ε).modZMod p v = (m : ZMod p)} ≃
      (ZMod p)ˣ × ZMod p × ZMod p × ZMod p :=
    ⟨fun ⟨v, hv⟩ ↦
      have hv' : v 0 * v 1 + (ε : ZMod p) * v 2 ^ 2 = (m : ZMod p) := by
        simpa [modZMod_superspecialRankFiveForm] using hv
      (Units.mk0 (v 0) (fun h0 ↦ mul_sq_ne_of_legendreSym hε hm (v 2) (by simpa [h0] using hv')),
        v 2, v 3, v 4),
     fun ⟨x, z, w, u⟩ ↦ ⟨fun i ↦ match i with
       | 0 => x | 1 => (x : ZMod p)⁻¹ * ((m : ZMod p) - (ε : ZMod p) * z ^ 2)
       | 2 => z | 3 => w | 4 => u, by
       rw [modZMod_superspecialRankFiveForm]; dsimp; rw [mul_inv_cancel_left₀ x.ne_zero]; ring⟩,
     fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun i ↦ by
       have hv' : v 0 * v 1 + (ε : ZMod p) * v 2 ^ 2 = (m : ZMod p) := by
         simpa [modZMod_superspecialRankFiveForm] using hv
       have hx0 : v 0 ≠ 0 := fun h0 ↦
         mul_sq_ne_of_legendreSym hε hm (v 2) (by simpa [h0] using hv')
       fin_cases i <;> simp [← eq_sub_of_add_eq hv', inv_mul_cancel_left₀ hx0]),
     fun ⟨_, _, _, _⟩ ↦ by ext <;> simp⟩
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, ZMod.card_units]; ring

/-- Local density at an odd prime `p` for the full rank-5 superspecial form when `(ε/p) = -1` and
`(m/p) = 1`. -/
theorem repLocalDensity_superspecialRankFiveForm (hp : p ≠ 2) {ε m : ℤ}
    (hε : legendreSym p ε = -1) (hm : legendreSym p m = 1) :
    repLocalDensity p (superspecialRankFiveForm p ε) m = 1 - (p : ℝ)⁻¹ := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [repLocalDensity_eq_of_odd_of_not_dvd hp _ (not_dvd_of_legendreSym_eq_one hm),
    repLocalDensityCount_superspecialRankFiveForm_one hε hm]
  push_cast [(Fact.out : p.Prime).one_lt.le]
  rw [show (-4 : ℤ) = -(4 : ℕ) by norm_num, zpow_neg, zpow_natCast]; field_simp

/-- Any integral quadratic form whose reduction modulo `p` factors as `ε * (L v)^2` with
`legendreSym p ε = -1` represents no `m` with `legendreSym p m = 1` modulo `p`. -/
theorem repLocalDensityCount_eq_zero_of_modZMod_eq_nonsquare_mul_sq
    {n : ℕ} {Q : QuadraticForm ℤ (Fin n → ℤ)} {ε m : ℤ} (hε : legendreSym p ε = -1)
    (hm : legendreSym p m = 1) (L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (hQ : ∀ v : Fin n → ZMod p, Q.modZMod p v = (ε : ZMod p) * (L v) ^ 2) :
    repLocalDensityCount p Q m 1 = 0 := by
  rw [repLocalDensityCount_one_eq]
  have : IsEmpty {v : Fin n → ZMod p // Q.modZMod p v = (m : ZMod p)} :=
    ⟨fun ⟨v, hv⟩ ↦ mul_sq_ne_of_legendreSym hε hm (L v) (by rw [← hQ v, hv])⟩
  exact Nat.card_of_isEmpty

/-- Any integral quadratic form whose reduction modulo `p` factors as `ε * (L v)^2` with
`legendreSym p ε = -1` has zero local density at an odd prime `p` for `legendreSym p m = 1`. -/
theorem repLocalDensity_eq_zero_of_modZMod_eq_nonsquare_mul_sq (hp : p ≠ 2)
    {n : ℕ} {Q : QuadraticForm ℤ (Fin n → ℤ)} {ε m : ℤ} (hε : legendreSym p ε = -1)
    (hm : legendreSym p m = 1) (L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (hQ : ∀ v : Fin n → ZMod p, Q.modZMod p v = (ε : ZMod p) * (L v) ^ 2) :
    repLocalDensity p Q m = 0 := by
  rw [repLocalDensity_eq_of_odd_of_not_dvd hp Q (not_dvd_of_legendreSym_eq_one hm),
    repLocalDensityCount_eq_zero_of_modZMod_eq_nonsquare_mul_sq hε hm L hQ]
  simp

/-- Specialization of `repLocalDensityCount_eq_zero_of_modZMod_eq_nonsquare_mul_sq` to
`Q.modZMod p v = ε * (v 2)^2` on `Fin 5 → ZMod p`. -/
theorem repLocalDensityCount_eq_zero_of_modZMod_eq_mul_sq_coord_two
    {Q : QuadraticForm ℤ (Fin 5 → ℤ)} {ε m : ℤ} (hε : legendreSym p ε = -1)
    (hm : legendreSym p m = 1)
    (hQ : ∀ v : Fin 5 → ZMod p, Q.modZMod p v = (ε : ZMod p) * v 2 ^ 2) :
    repLocalDensityCount p Q m 1 = 0 :=
  repLocalDensityCount_eq_zero_of_modZMod_eq_nonsquare_mul_sq hε hm (LinearMap.proj 2) hQ

/-- Specialization of `repLocalDensity_eq_zero_of_modZMod_eq_nonsquare_mul_sq` to
`Q.modZMod p v = ε * (v 2)^2` on `Fin 5 → ZMod p`. -/
theorem repLocalDensity_eq_zero_of_modZMod_eq_mul_sq_coord_two (hp : p ≠ 2)
    {Q : QuadraticForm ℤ (Fin 5 → ℤ)} {ε m : ℤ} (hε : legendreSym p ε = -1)
    (hm : legendreSym p m = 1)
    (hQ : ∀ v : Fin 5 → ZMod p, Q.modZMod p v = (ε : ZMod p) * v 2 ^ 2) :
    repLocalDensity p Q m = 0 :=
  repLocalDensity_eq_zero_of_modZMod_eq_nonsquare_mul_sq hp hε hm (LinearMap.proj 2) hQ

/-- Precomposing `superspecialRankFiveForm p ε` with a linear map `T` killing coordinate `0` modulo
`p` while preserving coordinate `2` modulo `p` yields local density `0` for `(m/p) = 1`. -/
theorem repLocalDensity_superspecialRankFiveForm_comp_eq_zero (hp : p ≠ 2) {ε m : ℤ}
    (hε : legendreSym p ε = -1) (hm : legendreSym p m = 1)
    (T : (Fin 5 → ℤ) →ₗ[ℤ] (Fin 5 → ℤ))
    (hT0 : ∀ v : Fin 5 → ℤ, (T v 0 : ZMod p) = 0)
    (hT2 : ∀ v : Fin 5 → ℤ, (T v 2 : ZMod p) = (v 2 : ZMod p)) :
    repLocalDensity p ((superspecialRankFiveForm p ε).comp T) m = 0 := by
  refine repLocalDensity_eq_zero_of_modZMod_eq_mul_sq_coord_two hp hε hm fun v ↦ ?_
  obtain ⟨x, rfl⟩ := exists_int_lift_vec v
  rw [modZMod_apply_intCast, QuadraticMap.comp_apply, superspecialRankFiveForm_apply]
  push_cast; simp [hT0 x, hT2 x]

private lemma zmod_mul_sq_eq_iff {c r x : ZMod p} (hc : c ≠ 0) :
    c * x ^ 2 = c * r ^ 2 ↔ x = r ∨ x = -r := by
  constructor
  · intro h
    have hdiff : c * ((x - r) * (x + r)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc) with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> simp

/-- Mod-`p` representation count for a rank-5 form reducing modulo `p` to `c * (v 0)^2` with
`legendreSym p c = 1` and `legendreSym p m = 1`. -/
theorem repLocalDensityCount_eq_two_mul_pow_four_of_modZMod_eq_square_mul_sq (hp : p ≠ 2)
    {Q : QuadraticForm ℤ (Fin 5 → ℤ)} {c m : ℤ} (hc : legendreSym p c = 1)
    (hm : legendreSym p m = 1)
    (hQ : ∀ v : Fin 5 → ZMod p, Q.modZMod p v = (c : ZMod p) * v 0 ^ 2) :
    repLocalDensityCount p Q m 1 = 2 * p ^ 4 := by
  have hc_ne := zmod_ne_zero_of_legendreSym_eq_one hc
  have hm_ne := zmod_ne_zero_of_legendreSym_eq_one hm
  obtain ⟨rc, hrc⟩ := (legendreSym.eq_one_iff p hc_ne).mp hc
  obtain ⟨rm, hrm⟩ := (legendreSym.eq_one_iff p hm_ne).mp hm
  have hrc_ne : rc ≠ 0 := by rintro rfl; simp only [mul_zero] at hrc; exact hc_ne hrc
  have hrm_ne : rm ≠ 0 := by rintro rfl; simp only [mul_zero] at hrm; exact hm_ne hrm
  let r : ZMod p := rm * rc⁻¹
  have hr_ne_neg : r ≠ -r := fun h ↦
    mul_ne_zero (two_zmod_ne_zero hp) (mul_ne_zero hrm_ne (inv_ne_zero hrc_ne))
      (by linear_combination h)
  have hmul : (c : ZMod p) * r ^ 2 = (m : ZMod p) := by
    calc (c : ZMod p) * r ^ 2 = (rc * rc⁻¹) ^ 2 * (rm * rm) := by rw [hrc]; ring
      _ = (m : ZMod p) := by rw [mul_inv_cancel₀ hrc_ne, one_pow, one_mul, hrm]
  have hsq_iff (x : ZMod p) : (c : ZMod p) * x ^ 2 = (m : ZMod p) ↔ x = r ∨ x = -r := by
    rw [← hmul]; exact zmod_mul_sq_eq_iff hc_ne
  rw [repLocalDensityCount_one_eq]
  have heq : {v : Fin 5 → ZMod p // Q.modZMod p v = (m : ZMod p)} ≃
      Bool × ZMod p × ZMod p × ZMod p × ZMod p :=
    ⟨fun ⟨v, _⟩ ↦ (decide (v 0 = r), v 1, v 2, v 3, v 4),
     fun ⟨b, x1, x2, x3, x4⟩ ↦ ⟨fun i ↦ match i with
       | 0 => if b then r else -r | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4, by
       rw [hQ]; cases b <;> simp [(hsq_iff _).mpr]⟩,
     fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun i ↦ by
       rw [hQ] at hv
       rcases (hsq_iff (v 0)).mp hv with h0 | h0 <;> fin_cases i <;> simp [h0, hr_ne_neg.symm]),
     fun ⟨b, _, _, _, _⟩ ↦ by cases b <;> simp [hr_ne_neg.symm]⟩
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_bool]; ring

/-- Local density at an odd prime `p` for a rank-5 form reducing modulo `p` to `c * (v 0)^2` with
`legendreSym p c = 1` and `legendreSym p m = 1`. -/
theorem repLocalDensity_eq_two_of_modZMod_eq_square_mul_sq (hp : p ≠ 2)
    {Q : QuadraticForm ℤ (Fin 5 → ℤ)} {c m : ℤ} (hc : legendreSym p c = 1)
    (hm : legendreSym p m = 1)
    (hQ : ∀ v : Fin 5 → ZMod p, Q.modZMod p v = (c : ZMod p) * v 0 ^ 2) :
    repLocalDensity p Q m = 2 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [repLocalDensity_eq_of_odd_of_not_dvd hp Q (not_dvd_of_legendreSym_eq_one hm),
    repLocalDensityCount_eq_two_mul_pow_four_of_modZMod_eq_square_mul_sq hp hc hm hQ]
  push_cast; rw [show (-4 : ℤ) = -(4 : ℕ) by norm_num, zpow_neg, zpow_natCast]; field_simp

/-- General mod-`p` representation bound: if `Q.modZMod p v = c * (L v) ^ 2` for a linear
functional `L` and `p ∤ m`, then `repLocalDensityCount p Q m 1 ≤ 2 * p ^ (n - 1)`. -/
theorem repLocalDensityCount_le_two_mul_pow_of_modZMod_eq_mul_sq
    {n : ℕ} {Q : QuadraticForm ℤ (Fin n → ℤ)} {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) (c : ZMod p)
    (L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (hQ : ∀ v : Fin n → ZMod p, Q.modZMod p v = c * (L v) ^ 2) :
    repLocalDensityCount p Q m 1 ≤ 2 * p ^ (n - 1) := by
  have hm_ne : (m : ZMod p) ≠ 0 := zmod_ne_zero_of_not_dvd hm
  rw [repLocalDensityCount_one_eq]
  by_cases h0 : c = 0 ∨ L = 0
  · let : IsEmpty {v : Fin n → ZMod p // Q.modZMod p v = (m : ZMod p)} :=
      ⟨fun ⟨v, hv⟩ ↦ hm_ne (by rcases h0 with rfl | rfl <;> simpa [hQ v] using hv.symm)⟩
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  push Not at h0; obtain ⟨hc, hL0⟩ := h0
  have hL_surj : Function.Surjective L := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, L w₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hL0 (LinearMap.ext hall)
    exact linearMap_surjective_of_apply_ne_zero hw₀
  let S := {v : Fin n → ZMod p // Q.modZMod p v = (m : ZMod p)}
  let R := {x : ZMod p // c * x ^ 2 = (m : ZMod p)}
  let π : S → R := fun ⟨v, hv⟩ ↦ ⟨L v, by rw [← hQ v, hv]⟩
  have hfib (r : R) : Nat.card {v : S // π v = r} = p ^ (n - 1) := by
    have heq : {v : S // π v = r} ≃ {w : Fin n → ZMod p // L w = r.1} :=
      ⟨fun ⟨⟨v, _⟩, hpv⟩ ↦ ⟨v, congrArg Subtype.val hpv⟩,
       fun ⟨w, hw⟩ ↦ ⟨⟨w, by rw [hQ, hw, r.2]⟩, Subtype.ext hw⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Nat.card_congr heq]; exact natCard_fiber_linearMap_surjective hL_surj r.1
  have hR_le : Nat.card R ≤ 2 := by
    by_cases hne : IsEmpty R
    · rw [Nat.card_of_isEmpty]; exact Nat.zero_le 2
    · rw [not_isEmpty_iff] at hne; obtain ⟨r₀⟩ := hne
      let f : R → Bool := fun r ↦ decide (r.1 = r₀.1)
      have hf : Function.Injective f := fun r₁ r₂ hr ↦ Subtype.ext <| by
        have h1 := (zmod_mul_sq_eq_iff hc).mp (r₁.2.trans r₀.2.symm)
        have h2 := (zmod_mul_sq_eq_iff hc).mp (r₂.2.trans r₀.2.symm)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all [f]
      calc Nat.card R ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
        _ = 2 := by simp
  change Nat.card S ≤ 2 * p ^ (n - 1)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ hR_le

/-- General local density bound: if `Q.modZMod p v = c * (L v) ^ 2` for a linear functional `L`,
`p ≠ 2`, and `p ∤ m`, then `repLocalDensity p Q m ≤ 2`. -/
theorem repLocalDensity_le_two_of_modZMod_eq_mul_sq (hp : p ≠ 2) {n : ℕ}
    {Q : QuadraticForm ℤ (Fin n → ℤ)} {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) (c : ZMod p)
    (L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (hQ : ∀ v : Fin n → ZMod p, Q.modZMod p v = c * (L v) ^ 2) :
    repLocalDensity p Q m ≤ 2 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [repLocalDensity_eq_of_odd_of_not_dvd hp Q hm]
  by_cases hn : n = 0
  · subst hn; simp [repLocalDensityCount_fin_zero, zmod_pow_ne_zero_of_not_dvd hm le_rfl]
  · calc (p : ℝ) ^ (1 - (n : ℤ)) * (repLocalDensityCount p Q m 1 : ℝ)
        ≤ (p : ℝ) ^ (1 - (n : ℤ)) * ((2 * p ^ (n - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (by exact_mod_cast repLocalDensityCount_le_two_mul_pow_of_modZMod_eq_mul_sq hm c L hQ)
            (zpow_nonneg hp0.le _)
      _ = 2 := by
          push_cast; rw [show (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          field_simp

/-- Rank-5 specialization of `repLocalDensityCount_le_two_mul_pow_of_modZMod_eq_mul_sq`. -/
theorem repLocalDensityCount_le_two_mul_pow_four_of_modZMod_eq
    {Q : QuadraticForm ℤ (Fin 5 → ℤ)} {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) (c : ZMod p)
    (L : (Fin 5 → ZMod p) →ₗ[ZMod p] ZMod p)
    (hQ : ∀ v : Fin 5 → ZMod p, Q.modZMod p v = c * (L v) ^ 2) :
    repLocalDensityCount p Q m 1 ≤ 2 * p ^ 4 :=
  repLocalDensityCount_le_two_mul_pow_of_modZMod_eq_mul_sq hm c L hQ

/-- Rank-5 specialization of `repLocalDensity_le_two_of_modZMod_eq_mul_sq`. -/
theorem repLocalDensity_le_two_of_modZMod_eq (hp : p ≠ 2) {Q : QuadraticForm ℤ (Fin 5 → ℤ)}
    {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) (c : ZMod p) (L : (Fin 5 → ZMod p) →ₗ[ZMod p] ZMod p)
    (hQ : ∀ v : Fin 5 → ZMod p, Q.modZMod p v = c * (L v) ^ 2) :
    repLocalDensity p Q m ≤ 2 :=
  repLocalDensity_le_two_of_modZMod_eq_mul_sq hp hm c L hQ

end SuperspecialRankFive

private lemma zmod_three_sq_ne_two (y : ZMod 3) : y * y ≠ 2 := by fin_cases y <;> decide

/-- Concrete positive witness: at `p = 3`, `ε = 2`, `m = 1`, the rank-5 superspecial form has local
density `2 / 3`. -/
theorem repLocalDensity_superspecialRankFiveForm_three_two_one :
    repLocalDensity 3 (superspecialRankFiveForm 3 2) 1 = 2 / 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hε : legendreSym 3 2 = -1 :=
    (legendreSym.eq_neg_one_iff 3).mpr fun ⟨x, hx⟩ ↦ zmod_three_sq_ne_two x hx.symm
  rw [repLocalDensity_superspecialRankFiveForm (by decide) hε (legendreSym.at_one 3)]; norm_num

end QuadraticMap
