/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Incidence.CircleGeometry.MiquelianPlane
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Analytic Representations and Combinatorics of Miquelian Möbius Planes

This module extends `PaperLib.Geometry.Incidence.CircleGeometry.MiquelianPlane` with Möbius-plane
Steiner 3-design counting, tangent-pencil cardinalities, and the classical analytic descriptions of
Miquelian circles over quadratic field extensions, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Möbius-plane counting and tangent pencils**: the tangent pencil of a circle at a point has
   cardinality `q`, and every finite Möbius plane of order `q` forms a Steiner `3`-design
   `S(3, q + 1, q^2 + 1)` satisfying `(Nat.card P).choose 3 = Nat.card C * (q + 1).choose 3`.
2. **Norm circles in separable quadratic extensions**: over any separable quadratic field extension
   `QuadraticAlgebra F a₀ b₀` (`b₀ ≠ 0 ∨ 2 ≠ 0`), conjugation defines a quadratic involution and
   every nondegenerate norm circle `normCircle c a` (`a ≠ 0`) embeds into `OnePoint` as a
   Miquelian circle via the Cayley transformation.
3. **Cross-ratio and fractional-linear circle models**: the locus where `OnePoint.crossRatio` lands
   in the base circle `miquelianBaseCircle σ` coincides with the image of `miquelianBaseCircle σ`
   under the unique fractional linear map carrying `(0, 1, ∞)` to `(a, b, c)` and with
   `circleOfThree` in `miquelianPlane σ`; every Miquelian circle containing `∞` is `{∞}` together
   with an affine line over `miquelianSubfield σ`.
4. **Small finite Miquelian Möbius planes**: concrete order-`2` (`GF(4) / GF(2)`) and order-`3`
   (`GF(9) / GF(3)`) realizations on `QuadraticAlgebra`.

## Main definitions

* `PaperLib.CircleGeometry.normCircle`: norm circle
  `{ z : L | (z - c) * star (z - c) = a * star a }` in a star-ring `L`.
* `PaperLib.CircleGeometry.quadraticAlgebraStarEquiv`: quadratic conjugation on
  `QuadraticAlgebra F a₀ b₀` as a ring automorphism.
* `PaperLib.CircleGeometry.doubleRatioCircle`: cross-ratio circle
  `{ z | OnePoint.crossRatio a b c z ∈ miquelianBaseCircle σ }`.
* `PaperLib.CircleGeometry.fractionalLinearMap`, `PaperLib.CircleGeometry.fractionalLinearCircle`:
  the unique fractional linear transformation sending `(0, 1, ∞) ↦ (a, b, c)` and its image of
  `miquelianBaseCircle σ`.

## Main results

* `PaperLib.CircleGeometry.HasOrder.card_tangentPencil`,
  `PaperLib.CircleGeometry.choose_three_points_eq_mul_choose_three_circle_of_isMobiusPlane`:
  tangent-pencil cardinality `q` and Steiner `3`-design identity.
* `PaperLib.CircleGeometry.center_add_radius_mem_normCircle`,
  `PaperLib.CircleGeometry.mem_normCircle_quadraticAlgebra_iff`,
  `PaperLib.CircleGeometry.isQuadraticInvolution_quadraticAlgebraStarEquiv`,
  `PaperLib.CircleGeometry.exists_miquelianCircle_eq_coe_normCircle`: quadratic norm-circle
  embedding into `MiquelianCircle`.
* `PaperLib.CircleGeometry.fractionalLinearMap_zero`,
  `PaperLib.CircleGeometry.fractionalLinearMap_one`,
  `PaperLib.CircleGeometry.fractionalLinearMap_infty`,
  `PaperLib.CircleGeometry.fractionalLinearMap_coe`,
  `PaperLib.CircleGeometry.doubleRatioCircle_eq_fractionalLinearCircle`,
  `PaperLib.CircleGeometry.doubleRatioCircle_eq_circleOfThree`,
  `PaperLib.CircleGeometry.miquelianCircle_eq_of_infty_mem`: equivalence of cross-ratio,
  fractional-linear, and synthetic three-point circles, plus affine lines through `∞`.
* `PaperLib.CircleGeometry.isQuadraticInvolution_gf4`,
  `PaperLib.CircleGeometry.miquelian_gf4_quadraticAlgebra_parameters`,
  `PaperLib.CircleGeometry.exists_miquelianCircle_unit_normCircle_gf4`,
  `PaperLib.CircleGeometry.isQuadraticInvolution_gf9`,
  `PaperLib.CircleGeometry.miquelian_gf9_quadraticAlgebra_parameters`: concrete order-`2` and
  order-`3` finite Miquelian witnesses.

## References

* W. Benz, *Vorlesungen über Geometrie der Algebren*, Grundlehren der mathematischen
  Wissenschaften **197**, Springer-Verlag, Berlin, 1973, doi:10.1007/978-3-642-88670-6.
* P. Dembowski, *Finite Geometries*, Ergebnisse der Mathematik und ihrer Grenzgebiete **44**,
  Springer-Verlag, Berlin, 1968, doi:10.1007/978-3-642-62012-6.
* H. Groh, *Characterization of ovoidal Laguerre planes*, Arch. Math. **20** (1969), 219–224,
  doi:10.1007/bf01899016.
* B. Polster and G. F. Steinke, *Geometries on Surfaces*, Encyclopedia of Mathematics and its
  Applications **84**, Cambridge University Press, Cambridge, 2001,
  doi:10.1017/cbo9780511549656.

## Tags

circle geometry, Möbius plane, Miquelian plane, cross-ratio, norm circle, fractional linear map
-/

public section

namespace PaperLib.CircleGeometry

open _root_.CircleGeometry
open scoped MatrixGroups OnePoint

section MobiusCounting

variable {ρ : ℕ} {P C : Type*} {CG : _root_.CircleGeometry ρ P C}

/-- The tangent pencil of a circle `c` at `p ∈ CG.circleSet c` (consisting of `c` itself together
with all circles tangent to `c` at `p`) has cardinality `q`. -/
theorem HasOrder.card_tangentPencil {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry)
    {c : C} {p : P} (hpc : p ∈ CG.circleSet c) :
    Nat.card { c' : C // c' = c ∨ CG.TangentAt c' c p } = q := by
  classical
  have _ : Finite { c' : C // CG.TangentAt c' c p } := by
    have _ := hq.finite_circle hCG
    infer_instance
  have hnot : ¬ CG.TangentAt c c p := by
    intro htan
    obtain ⟨a, b, _, ha, hb, _, hab, _, _⟩ := hCG.exists_three_mem_circleSet c
    have h1 : a = p := Set.mem_singleton_iff.mp ((CG.tangentAt_iff.mp htan).2.2 ▸ ⟨ha, ha⟩)
    have h2 : b = p := Set.mem_singleton_iff.mp ((CG.tangentAt_iff.mp htan).2.2 ▸ ⟨hb, hb⟩)
    exact hab (h1.trans h2.symm)
  let e : Option { c' : C // CG.TangentAt c' c p } ≃
      { c' : C // c' = c ∨ CG.TangentAt c' c p } :=
    { toFun := fun
        | none => ⟨c, Or.inl rfl⟩
        | some ⟨c', h⟩ => ⟨c', Or.inr h⟩
      invFun := fun ⟨c', h⟩ ↦
        if heq : c' = c then none else some ⟨c', h.resolve_left heq⟩
      left_inv := fun
        | none => by simp
        | some ⟨c', h⟩ => by
            have hne : c' ≠ c := fun heq ↦ hnot (heq ▸ h)
            simp [hne]
      right_inv := fun ⟨c', h⟩ ↦ by
        by_cases heq : c' = c
        · subst heq; simp
        · simp [heq] }
  have hcard : Nat.card { c' : C // c' = c ∨ CG.TangentAt c' c p } =
      Nat.card { c' : C // CG.TangentAt c' c p } + 1 := by
    rw [← Nat.card_congr e, Finite.card_option]
  rw [hcard, hq.card_tangentAt hCG hpc]
  have hq2 := hq.two_le
  omega

/-- Every finite Möbius plane of order `q` satisfies
`(Nat.card P).choose 3 = Nat.card C * (q + 1).choose 3`, reflecting the Steiner `3`-design
property `S(3, q + 1, q^2 + 1)`. -/
theorem choose_three_points_eq_mul_choose_three_circle_of_isMobiusPlane
    {P C : Type*} (CG : _root_.CircleGeometry 0 P C) (hCG : CG.IsMobiusPlane)
    {q : ℕ} (hq : CG.HasOrder q) :
    (Nat.card P).choose 3 = Nat.card C * (q + 1).choose 3 := by
  have hq2 : 2 ≤ q := hq.two_le
  rw [hq.card_point_zero hCG.1 rfl, hq.card_circle hCG.1]
  simp only [Nat.sub_zero]
  have hchoose3 : ∀ m : ℕ, 3 ≤ m → m.choose 3 * 6 = m * (m - 1) * (m - 2) := fun m _ ↦ by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose m 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.sub_zero, mul_one] at hdesc
    nlinarith
  have h1 := hchoose3 (q ^ 2 + 1) (by nlinarith)
  have h2 := hchoose3 (q + 1) (by omega)
  have hs1 : q ^ 2 + 1 - 1 = q ^ 2 := by omega
  have hs2 : q ^ 2 + 1 - 2 = q ^ 2 - 1 := by omega
  have hs3 : q + 1 - 1 = q := by omega
  have hs4 : q + 1 - 2 = q - 1 := by omega
  rw [hs1, hs2] at h1
  rw [hs3, hs4] at h2
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 6 by omega)
  rw [h1, show q * (q ^ 2 + 1) * (q + 1).choose 3 * 6 =
    q * (q ^ 2 + 1) * ((q + 1).choose 3 * 6) by ring, h2]
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
  ring

end MobiusCounting

section AnalyticCircles

/-- The *norm circle* with center `c` and radius parameter `a` in a star-ring `L`. -/
@[expose] def normCircle {L : Type*} [Ring L] [StarRing L] (c a : L) : Set L :=
  { z : L | (z - c) * star (z - c) = a * star a }

lemma normCircle_def {L : Type*} [Ring L] [StarRing L] (c a : L) :
    normCircle c a = { z : L | (z - c) * star (z - c) = a * star a } := rfl

/-- Membership characterization for `PaperLib.CircleGeometry.normCircle`. -/
@[simp, grind =] lemma mem_normCircle_iff {L : Type*} [Ring L] [StarRing L] {c a z : L} :
    z ∈ normCircle c a ↔ (z - c) * star (z - c) = a * star a := Iff.rfl

/-- The point `c + a` lies on `normCircle c a`. -/
theorem center_add_radius_mem_normCircle {L : Type*} [Ring L] [StarRing L] (c a : L) :
    c + a ∈ normCircle c a := by
  simp [normCircle]

/-- In a quadratic algebra, membership in `normCircle c a` is equivalent to equality of
quadratic norms `QuadraticAlgebra.norm (z - c) = QuadraticAlgebra.norm a`. -/
theorem mem_normCircle_quadraticAlgebra_iff {F : Type*} [CommRing F] {a₀ b₀ : F}
    {c a z : QuadraticAlgebra F a₀ b₀} :
    z ∈ normCircle c a ↔ QuadraticAlgebra.norm (z - c) = QuadraticAlgebra.norm a := by
  rw [mem_normCircle_iff, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.algebraMap_inj]

/-- Quadratic conjugation `star` on `QuadraticAlgebra F a₀ b₀` as a ring automorphism. -/
@[expose] def quadraticAlgebraStarEquiv (F : Type*) [CommRing F] (a₀ b₀ : F) :
    QuadraticAlgebra F a₀ b₀ ≃+* QuadraticAlgebra F a₀ b₀ :=
  QuadraticAlgebra.starAlgEquiv.toRingEquiv

@[simp, grind =] lemma quadraticAlgebraStarEquiv_apply {F : Type*} [CommRing F] (a₀ b₀ : F)
    (z : QuadraticAlgebra F a₀ b₀) :
    quadraticAlgebraStarEquiv F a₀ b₀ z = star z := rfl

private lemma quadraticAlgebra_star_omega_ne {F : Type*} [Field F] {a₀ b₀ : F}
    (hsep : b₀ ≠ 0 ∨ (2 : F) ≠ 0) :
    star (QuadraticAlgebra.omega : QuadraticAlgebra F a₀ b₀) ≠ QuadraticAlgebra.omega := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  rw [QuadraticAlgebra.re_star] at hre
  rw [QuadraticAlgebra.im_star] at him
  simp only [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, zero_add, mul_one] at hre him
  rcases hsep with hb₀ | h2
  · exact hb₀ hre
  · exact h2 (by rw [← one_add_one_eq_two]; linear_combination -him)

/-- Over a separable quadratic field extension `QuadraticAlgebra F a₀ b₀` (`b₀ ≠ 0 ∨ 2 ≠ 0`),
quadratic conjugation `quadraticAlgebraStarEquiv F a₀ b₀` is a
`CircleGeometry.IsQuadraticInvolution` whose fixed subfield is the image of `F`. -/
theorem isQuadraticInvolution_quadraticAlgebraStarEquiv {F : Type*} [Field F] {a₀ b₀ : F}
    [Fact (∀ r : F, r ^ 2 ≠ a₀ + b₀ * r)] (hsep : b₀ ≠ 0 ∨ (2 : F) ≠ 0) :
    IsQuadraticInvolution (quadraticAlgebraStarEquiv F a₀ b₀) := by
  refine ⟨fun h ↦ ?_, star_star⟩
  exact quadraticAlgebra_star_omega_ne hsep (congrArg (fun e ↦ e QuadraticAlgebra.omega) h)

private lemma quadraticAlgebra_star_eq_self_iff {F : Type*} [Field F] {a₀ b₀ : F}
    (hsep : b₀ ≠ 0 ∨ (2 : F) ≠ 0) (z : QuadraticAlgebra F a₀ b₀) :
    star z = z ↔ z ∈ Set.range (algebraMap F (QuadraticAlgebra F a₀ b₀)) := by
  constructor
  · intro hz
    have hre := congrArg QuadraticAlgebra.re hz
    have him := congrArg QuadraticAlgebra.im hz
    rw [QuadraticAlgebra.re_star] at hre
    rw [QuadraticAlgebra.im_star] at him
    have hzim : z.im = 0 := by
      rcases hsep with hb₀ | h2
      · exact (mul_eq_zero.mp (show b₀ * z.im = 0 by linear_combination hre)).resolve_left hb₀
      · exact (mul_eq_zero.mp (show (2 : F) * z.im = 0 by
          have hadd : z.im + z.im = 0 := by linear_combination -him
          simpa [two_mul] using hadd)).resolve_left h2
    refine ⟨z.re, ?_⟩
    ext
    · rfl
    · exact hzim.symm
  · rintro ⟨r, rfl⟩
    have hre : (star (algebraMap F (QuadraticAlgebra F a₀ b₀) r)).re = r := by
      rw [QuadraticAlgebra.re_star, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im]
      ring
    have him : (star (algebraMap F (QuadraticAlgebra F a₀ b₀) r)).im = 0 := by
      rw [QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_im, neg_zero]
    exact QuadraticAlgebra.ext hre him

private noncomputable def mkGL2 {G : Type*} [Field G] (a b c d : G)
    (hdet : a * d - b * c ≠ 0) : GL (Fin 2) G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)
    (by simpa [Matrix.det_fin_two] using hdet)

private lemma mkGL2_apply {G : Type*} [Field G] (a b c d : G) (hdet : a * d - b * c ≠ 0) :
    (mkGL2 a b c d hdet : Matrix (Fin 2) (Fin 2) G) =
      Matrix.of fun | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := rfl

private lemma mkGL2_upper_smul_coe {G : Type*} [Field G]
    (u v : G) (hu : u ≠ 0) (z : G) :
    pglToPermHom G (Matrix.ProjGenLinGroup.mk (mkGL2 u v 0 1 (by simpa using hu)))
      (z : OnePoint G) = ((u * z + v : G) : OnePoint G) := by
  classical
  rw [pglToPermHom_mk_coe]
  simp [mkGL2_apply]

private lemma algebraMap_add_omega_ne_zero {F : Type*} [Field F] (a₀ b₀ : F) (r : F) :
    algebraMap F (QuadraticAlgebra F a₀ b₀) r + QuadraticAlgebra.omega ≠ 0 := fun h ↦ by
  have him := congrArg QuadraticAlgebra.im h
  rw [QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_zero] at him
  simp at him

private lemma algebraMap_add_star_omega_ne_zero {F : Type*} [Field F] (a₀ b₀ : F) (r : F) :
    algebraMap F (QuadraticAlgebra F a₀ b₀) r + star QuadraticAlgebra.omega ≠ 0 := fun h ↦ by
  have him := congrArg QuadraticAlgebra.im h
  rw [QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_star,
    QuadraticAlgebra.im_zero] at him
  simp at him

private lemma cayleyMatrix_image_miquelianBaseCircle {F : Type*} [Field F] {a₀ b₀ : F}
    [Fact (∀ r : F, r ^ 2 ≠ a₀ + b₀ * r)] (hsep : b₀ ≠ 0 ∨ (2 : F) ≠ 0)
    (gC : @Matrix.GeneralLinearGroup (Fin 2) (QuadraticAlgebra F a₀ b₀)
      _ _ Field.toCommRing.toSemiring)
    (hgC : (gC : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra F a₀ b₀)) =
      Matrix.of fun
        | 0, 0 => 1 | 0, 1 => QuadraticAlgebra.omega
        | 1, 0 => 1 | 1, 1 => star QuadraticAlgebra.omega) :
    pglToPermHom (QuadraticAlgebra F a₀ b₀)
        (@Matrix.ProjGenLinGroup.mk (Fin 2) (QuadraticAlgebra F a₀ b₀)
          _ _ Field.toCommRing gC) ''
          miquelianBaseCircle (quadraticAlgebraStarEquiv F a₀ b₀) =
      ((↑) : QuadraticAlgebra F a₀ b₀ → OnePoint (QuadraticAlgebra F a₀ b₀)) ''
        normCircle (0 : QuadraticAlgebra F a₀ b₀) 1 := by
  classical
  let G := QuadraticAlgebra F a₀ b₀
  let σ := quadraticAlgebraStarEquiv F a₀ b₀
  let ω : G := QuadraticAlgebra.omega
  have hstar_fixed := quadraticAlgebra_star_eq_self_iff (a₀ := a₀) (b₀ := b₀) hsep
  have hstar_add_ne := algebraMap_add_star_omega_ne_zero a₀ b₀
  have hω_add_ne := algebraMap_add_omega_ne_zero a₀ b₀
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    cases t with
    | infty =>
      rw [pglToPermHom_mk_infty]
      simp only [hgC, Matrix.of_apply, one_ne_zero, ↓reduceIte, div_one]
      exact ⟨1, by simp [normCircle], rfl⟩
    | coe z =>
      rw [coe_mem_miquelianBaseCircle_iff, mem_miquelianSubfield_iff,
        quadraticAlgebraStarEquiv_apply, hstar_fixed] at ht
      rcases ht with ⟨r, rfl⟩
      rw [pglToPermHom_mk_coe]
      simp only [hgC, Matrix.of_apply, one_mul, hstar_add_ne r, ↓reduceIte]
      refine ⟨(algebraMap F G r + ω) / (algebraMap F G r + star ω), ?_, rfl⟩
      rw [mem_normCircle_iff, sub_zero, one_mul, star_one, star_div₀, star_add, star_add,
        star_star, (hstar_fixed (algebraMap F G r)).mpr ⟨r, rfl⟩]
      have h1 := hstar_add_ne r
      have h2 := hω_add_ne r
      field_simp
      exact div_self (mul_ne_zero h2 h1)
  · rintro ⟨z, hz, rfl⟩
    rw [mem_normCircle_iff, sub_zero, one_mul, star_one] at hz
    by_cases hz1 : z = 1
    · refine ⟨∞, infty_mem_miquelianBaseCircle σ, ?_⟩
      rw [pglToPermHom_mk_infty]
      simp [hgC, hz1]
    · have hsz1 : star z - 1 ≠ 0 := fun h ↦
        hz1 (by simpa [sub_eq_zero.mp h] using (star_star z).symm)
      have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      let w : G := (ω - z * star ω) / (z - 1)
      have hsw : star w = w := by
        simp only [w, star_div₀, star_sub, star_mul', star_star, star_one]
        rw [div_eq_div_iff hsz1 hzsub]
        linear_combination (star ω - ω) * hz
      obtain ⟨r, hr⟩ := (hstar_fixed w).mp hsw
      refine ⟨(algebraMap F G r : OnePoint G),
        coe_mem_miquelianBaseCircle_iff.mpr (mem_miquelianSubfield_iff.mpr ?_), ?_⟩
      · rw [hr, quadraticAlgebraStarEquiv_apply, hsw]
      rw [pglToPermHom_mk_coe]
      simp only [hgC, Matrix.of_apply, one_mul]
      rw [ite_eq_right (hstar_add_ne r)]
      congr 1
      rw [div_eq_iff (hstar_add_ne r), hr]
      have hw_eq : w * (z - 1) = ω - z * star ω := div_mul_cancel₀ _ hzsub
      linear_combination -hw_eq

/-- Over any separable quadratic field extension `G = QuadraticAlgebra F a₀ b₀`, every
nondegenerate norm circle `normCircle c a` (`a ≠ 0`) embeds into `OnePoint G` as a
`CircleGeometry.MiquelianCircle`. -/
theorem exists_miquelianCircle_eq_coe_normCircle
    {F : Type*} [Field F] {a₀ b₀ : F} [Fact (∀ r : F, r ^ 2 ≠ a₀ + b₀ * r)]
    (hsep : b₀ ≠ 0 ∨ (2 : F) ≠ 0) (c a : QuadraticAlgebra F a₀ b₀) (ha : a ≠ 0) :
    ∃ C : MiquelianCircle (quadraticAlgebraStarEquiv F a₀ b₀),
      C.1 = ((↑) : QuadraticAlgebra F a₀ b₀ → OnePoint (QuadraticAlgebra F a₀ b₀)) ''
        normCircle c a := by
  classical
  let G := QuadraticAlgebra F a₀ b₀
  let σ := quadraticAlgebraStarEquiv F a₀ b₀
  let ω : G := QuadraticAlgebra.omega
  -- Step 1: Map `miquelianBaseCircle σ` onto the unit norm circle via the Cayley matrix `gC`.
  let gC : GL (Fin 2) G :=
    mkGL2 1 ω 1 (star ω)
      (by rw [one_mul, mul_one, sub_ne_zero]; exact quadraticAlgebra_star_omega_ne hsep)
  have hunit : pglToPermHom G (Matrix.ProjGenLinGroup.mk gC) '' miquelianBaseCircle σ =
      ((↑) : G → OnePoint G) '' normCircle (0 : G) 1 :=
    cayleyMatrix_image_miquelianBaseCircle hsep gC (mkGL2_apply _ _ _ _ _)
  -- Step 2: Compose with the affine scaling/translation `z ↦ a * z + c`.
  let gA : GL (Fin 2) G := mkGL2 a c 0 1 (by simpa using ha)
  refine ⟨mkMiquelianCircle σ (Matrix.ProjGenLinGroup.mk gA * Matrix.ProjGenLinGroup.mk gC), ?_⟩
  change pglToPermHom G (Matrix.ProjGenLinGroup.mk gA * Matrix.ProjGenLinGroup.mk gC) ''
      miquelianBaseCircle σ = _
  rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp, hunit]
  have hsa : star a ≠ 0 := fun h ↦ ha (by simpa [h] using (star_star a).symm)
  have hasa : a * star a ≠ 0 := mul_ne_zero ha hsa
  ext x; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [mkGL2_upper_smul_coe a c ha z]
    refine ⟨a * z + c, ?_, rfl⟩
    rw [mem_normCircle_iff] at hz ⊢
    rw [sub_zero, one_mul, star_one] at hz
    have hmul : (a * z + c - c) * star (a * z + c - c) = (a * star a) * (z * star z) := by
      rw [add_sub_cancel_right, star_mul']
      ring
    rw [hmul, hz, mul_one]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨((a⁻¹ * (z - c) : G) : OnePoint G), ⟨a⁻¹ * (z - c), ?_, rfl⟩, ?_⟩
    · rw [mem_normCircle_iff] at hz ⊢
      rw [sub_zero, one_mul, star_one]
      have hsaa : star a * star a⁻¹ = 1 := by rw [← star_mul, inv_mul_cancel₀ ha, star_one]
      have hmul : (a * star a) * ((a⁻¹ * (z - c)) * star (a⁻¹ * (z - c))) = a * star a :=
        calc (a * star a) * ((a⁻¹ * (z - c)) * star (a⁻¹ * (z - c)))
            = (a * a⁻¹) * (star a * star a⁻¹) * ((z - c) * star (z - c)) := by
                rw [star_mul']; ring
          _ = 1 * 1 * (a * star a) := by rw [mul_inv_cancel₀ ha, hsaa, hz]
          _ = a * star a := by ring
      exact mul_left_cancel₀ hasa (by simpa [mul_one] using hmul)
    · rw [mkGL2_upper_smul_coe a c ha]
      simp [mul_inv_cancel_left₀ ha]

/-- The circle through `a, b, c : OnePoint E` defined by requiring `OnePoint.crossRatio a b c z`
to lie in the base circle `miquelianBaseCircle σ`. -/
@[expose] def doubleRatioCircle {E : Type*} [Field E] (σ : E ≃+* E) [DecidableEq E]
    (a b c : OnePoint E) : Set (OnePoint E) :=
  { z : OnePoint E | OnePoint.crossRatio a b c z ∈ miquelianBaseCircle σ }

lemma doubleRatioCircle_def {E : Type*} [Field E] (σ : E ≃+* E) [DecidableEq E]
    (a b c : OnePoint E) :
    doubleRatioCircle σ a b c =
      { z : OnePoint E | OnePoint.crossRatio a b c z ∈ miquelianBaseCircle σ } := rfl

/-- Membership characterization for `PaperLib.CircleGeometry.doubleRatioCircle`. -/
@[simp, grind =] lemma mem_doubleRatioCircle_iff {E : Type*} [Field E] (σ : E ≃+* E)
    [DecidableEq E] {a b c z : OnePoint E} :
    z ∈ doubleRatioCircle σ a b c ↔ OnePoint.crossRatio a b c z ∈ miquelianBaseCircle σ :=
  Iff.rfl

/-- The unique fractional linear transformation on `OnePoint E` carrying `(0, 1, ∞)` to
`(a, b, c)`. -/
@[expose] noncomputable def fractionalLinearMap {E : Type*} [Field E] [DecidableEq E]
    {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : OnePoint E → OnePoint E :=
  fun z ↦ (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose • z

/-- Evaluation of `PaperLib.CircleGeometry.fractionalLinearMap` at `0`. -/
@[simp] theorem fractionalLinearMap_zero {E : Type*} [Field E] [DecidableEq E]
    {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    fractionalLinearMap hab hbc hca ((0 : E) : OnePoint E) = a :=
  (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose_spec.1.1

/-- Evaluation of `PaperLib.CircleGeometry.fractionalLinearMap` at `1`. -/
@[simp] theorem fractionalLinearMap_one {E : Type*} [Field E] [DecidableEq E]
    {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    fractionalLinearMap hab hbc hca ((1 : E) : OnePoint E) = b :=
  (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose_spec.1.2.1

/-- Evaluation of `PaperLib.CircleGeometry.fractionalLinearMap` at `∞`. -/
@[simp] theorem fractionalLinearMap_infty {E : Type*} [Field E] [DecidableEq E]
    {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    fractionalLinearMap hab hbc hca ∞ = c :=
  (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose_spec.1.2.2

/-- Explicit rational formula for `PaperLib.CircleGeometry.fractionalLinearMap` on finite
triples. -/
theorem fractionalLinearMap_coe {E : Type*} [Field E] [DecidableEq E] {a b c : E}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (t : E) :
    fractionalLinearMap (OnePoint.coe_eq_coe.not.mpr hab)
        (OnePoint.coe_eq_coe.not.mpr hbc) (OnePoint.coe_eq_coe.not.mpr hca) (t : OnePoint E) =
      if (b - a) * t + (c - b) = 0 then ∞
      else ((c * (b - a) * t + a * (c - b)) / ((b - a) * t + (c - b)) : E) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hca' : c - a ≠ 0 := sub_ne_zero.mpr hca
  have hdet : c * (b - a) * (c - b) - a * (c - b) * (b - a) ≠ 0 := by
    have : c * (b - a) * (c - b) - a * (c - b) * (b - a) = (c - a) * (b - a) * (c - b) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hca' hba) hcb
  let M : GL (Fin 2) E := mkGL2 (c * (b - a)) (a * (c - b)) (b - a) (c - b) hdet
  have hM0 : Matrix.ProjGenLinGroup.mk M • ((0 : E) : OnePoint E) = (a : OnePoint E) := by
    rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp [M, mkGL2_apply, hcb]
  have hM1 : Matrix.ProjGenLinGroup.mk M • ((1 : E) : OnePoint E) = (b : OnePoint E) := by
    rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp only [M, mkGL2_apply, Matrix.of_apply, mul_one]
    have hden : (b - a) + (c - b) = c - a := by ring
    rw [hden]
    simp only [hca', ↓reduceIte, OnePoint.coe_eq_coe]
    rw [div_eq_iff hca']
    ring
  have hMinf : Matrix.ProjGenLinGroup.mk M • (∞ : OnePoint E) = (c : OnePoint E) := by
    rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
    simp [M, mkGL2_apply, hba]
  have hEq : (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
      (OnePoint.coe_eq_coe.not.mpr hab) (OnePoint.coe_eq_coe.not.mpr hca.symm)
      (OnePoint.coe_eq_coe.not.mpr hbc)).choose = Matrix.ProjGenLinGroup.mk M :=
    ((OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
      (OnePoint.coe_eq_coe.not.mpr hab) (OnePoint.coe_eq_coe.not.mpr hca.symm)
      (OnePoint.coe_eq_coe.not.mpr hbc)).choose_spec.2
      (Matrix.ProjGenLinGroup.mk M) ⟨hM0, hM1, hMinf⟩).symm
  rw [fractionalLinearMap, hEq, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp only [M, mkGL2_apply, Matrix.of_apply]
  by_cases h0 : (b - a) * t + (c - b) = 0 <;> simp [h0]

/-- The circle parameterized as the image of `miquelianBaseCircle σ` under
`fractionalLinearMap hab hbc hca`. -/
@[expose] noncomputable def fractionalLinearCircle {E : Type*} [Field E] (σ : E ≃+* E)
    [DecidableEq E] {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Set (OnePoint E) :=
  fractionalLinearMap hab hbc hca '' miquelianBaseCircle σ

lemma fractionalLinearCircle_def {E : Type*} [Field E] (σ : E ≃+* E) [DecidableEq E]
    {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    fractionalLinearCircle σ hab hbc hca =
      fractionalLinearMap hab hbc hca '' miquelianBaseCircle σ := rfl

/-- Membership characterization for `PaperLib.CircleGeometry.fractionalLinearCircle`. -/
@[grind =] lemma mem_fractionalLinearCircle_iff {E : Type*} [Field E] (σ : E ≃+* E)
    [DecidableEq E] {a b c z : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    z ∈ fractionalLinearCircle σ hab hbc hca ↔
      ∃ t ∈ miquelianBaseCircle σ, fractionalLinearMap hab hbc hca t = z := Iff.rfl

/-- The double-ratio circle through `(a, b, c)` coincides with the fractional linear circle. -/
theorem doubleRatioCircle_eq_fractionalLinearCircle {E : Type*} [Field E] (σ : E ≃+* E)
    [DecidableEq E] {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    doubleRatioCircle σ a b c = fractionalLinearCircle σ hab hbc hca := by
  let g := (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose
  have hspec := (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose_spec.1
  have hinv : ∀ z : OnePoint E, OnePoint.crossRatio a b c z = g⁻¹ • z := fun z ↦
    OnePoint.crossRatio_eq_smul z
      (by rw [← hspec.1, inv_smul_smul]) (by rw [← hspec.2.1, inv_smul_smul])
      (by rw [← hspec.2.2, inv_smul_smul])
  ext z
  simp only [mem_doubleRatioCircle_iff, mem_fractionalLinearCircle_iff, fractionalLinearMap, hinv]
  exact ⟨fun hz ↦ ⟨g⁻¹ • z, hz, smul_inv_smul g z⟩,
    fun ⟨t, ht, htz⟩ ↦ by dsimp only [g]; rwa [← htz, inv_smul_smul]⟩

/-- For any quadratic involution `σ : E ≃+* E`, the double-ratio circle `doubleRatioCircle σ a b c`
coincides with the underlying point set of `circleOfThree` in `CircleGeometry.miquelianPlane σ`. -/
theorem doubleRatioCircle_eq_circleOfThree {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : IsQuadraticInvolution σ) [DecidableEq E]
    {a b c : OnePoint E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    doubleRatioCircle σ a b c =
      ((miquelianPlane σ).circleOfThree (isMobiusPlane_miquelianPlane hσ).1
        ((parallel_zero_iff (miquelianPlane σ)).not.mpr hab)
        ((parallel_zero_iff (miquelianPlane σ)).not.mpr hca.symm)
        ((parallel_zero_iff (miquelianPlane σ)).not.mpr hbc)).1 := by
  let hCG := (isMobiusPlane_miquelianPlane hσ).1
  let g := (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose
  have hspec := (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hab hca.symm hbc).choose_spec.1
  have hp1 : ¬ (miquelianPlane σ).Parallel a b :=
    (parallel_zero_iff (miquelianPlane σ)).not.mpr hab
  have hp2 : ¬ (miquelianPlane σ).Parallel a c :=
    (parallel_zero_iff (miquelianPlane σ)).not.mpr hca.symm
  have hp3 : ¬ (miquelianPlane σ).Parallel b c :=
    (parallel_zero_iff (miquelianPlane σ)).not.mpr hbc
  obtain ⟨M, hMg⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have hC : (miquelianPlane σ).circleOfThree hCG hp1 hp2 hp3 = mkMiquelianCircle σ g := by
    refine ((miquelianPlane σ).eq_circleOfThree_of_mem hCG hp1 hp2 hp3 ?_ ?_ ?_).symm
    · rw [mem_miquelianPlane_circleSet]
      refine ⟨((0 : E) : OnePoint E),
        coe_mem_miquelianBaseCircle_iff.mpr (miquelianSubfield σ).zero_mem, ?_⟩
      rw [← hMg, pglToPermHom_mk_eq_smul, ← OnePoint.pglMk_smul, hMg]
      exact hspec.1
    · rw [mem_miquelianPlane_circleSet]
      refine ⟨((1 : E) : OnePoint E),
        coe_mem_miquelianBaseCircle_iff.mpr (miquelianSubfield σ).one_mem, ?_⟩
      rw [← hMg, pglToPermHom_mk_eq_smul, ← OnePoint.pglMk_smul, hMg]
      exact hspec.2.1
    · rw [mem_miquelianPlane_circleSet]
      refine ⟨∞, infty_mem_miquelianBaseCircle σ, ?_⟩
      rw [← hMg, pglToPermHom_mk_eq_smul, ← OnePoint.pglMk_smul, hMg]
      exact hspec.2.2
  rw [doubleRatioCircle_eq_fractionalLinearCircle σ hab hbc hca, hC, fractionalLinearCircle_def]
  ext x
  change (∃ w ∈ miquelianBaseCircle σ, g • w = x) ↔
    (∃ w ∈ miquelianBaseCircle σ, pglToPermHom E g w = x)
  have hact : ∀ w, g • w = pglToPermHom E g w := fun w ↦ by
    rw [← hMg, pglToPermHom_mk_eq_smul, ← OnePoint.pglMk_smul, hMg]
  simp_rw [hact]

/-- Every Miquelian circle passing through `∞` is `{∞}` together with an affine line over
`miquelianSubfield σ`. -/
theorem miquelianCircle_eq_of_infty_mem {E : Type*} [Field E] {σ : E ≃+* E}
    {B : MiquelianCircle σ} (hinf : ∞ ∈ B.1) :
    ∃ (u v : E), u ≠ 0 ∧
      B.1 = {∞} ∪ ((fun t : miquelianSubfield σ ↦ ((u * t.1 + v : E) : OnePoint E)) ''
        Set.univ) := by
  classical
  rcases B with ⟨_, g, rfl⟩
  obtain ⟨w, hw, hw_eq⟩ := hinf
  obtain ⟨k, hk⟩ := exists_pgl_onePoint_eq (∞ : OnePoint (miquelianSubfield σ))
    ((onePointSubfieldEquivBaseCircle σ).symm ⟨w, hw⟩)
  let g₁ : PGL(2, E) := g * pglSubfieldHom σ k
  have hg₁_inf : pglToPermHom E g₁ ∞ = ∞ := by
    rw [map_mul, Equiv.Perm.mul_apply]
    have h1 := congrArg (OnePoint.map (miquelianSubfield σ).subtype) hk
    rw [← pglSubfieldHom_smul_coe] at h1
    have h2 : pglToPermHom E (pglSubfieldHom σ k) ∞ = w :=
      h1.trans (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply _))
    rw [h2, hw_eq]
  obtain ⟨u, v, hu_eq⟩ := pgl_fix_infty_iff_exists_affPGL.mp hg₁_inf
  refine ⟨u.1, v, u.ne_zero, ?_⟩
  have himg : pglToPermHom E g '' miquelianBaseCircle σ =
      pglToPermHom E g₁ '' miquelianBaseCircle σ := by
    rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp, pglSubfieldHom_image_baseCircle]
  change pglToPermHom E g '' miquelianBaseCircle σ = _
  rw [himg, hu_eq]
  ext z
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | infty => exact Or.inl (affPGL_smul_infty u v)
    | coe x =>
      rw [coe_mem_miquelianBaseCircle_iff] at hx
      exact Or.inr ⟨⟨x, hx⟩, (affPGL_smul_coe u v x).symm⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨∞, infty_mem_miquelianBaseCircle σ, affPGL_smul_infty u v⟩
    · exact ⟨(t.1 : OnePoint E), coe_mem_miquelianBaseCircle_iff.mpr t.2,
        affPGL_smul_coe u v t.1⟩

end AnalyticCircles

section ConcreteMiquelianWitnesses

/-- Scoped irreducibility witness for `X^2 - X - 1` over `ZMod 2`, giving `GF(4)`. -/
scoped instance instFactIrredZModTwo : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

/-- Scoped irreducibility witness for `X^2 - 2` over `ZMod 3`, giving `GF(9)`. -/
scoped instance instFactIrredZModThree : Fact (∀ r : ZMod 3, r ^ 2 ≠ 2 + 0 * r) := ⟨by decide⟩

/-- Quadratic conjugation on `GF(4) = QuadraticAlgebra (ZMod 2) 1 1` is a
`CircleGeometry.IsQuadraticInvolution`. -/
theorem isQuadraticInvolution_gf4 :
    IsQuadraticInvolution (quadraticAlgebraStarEquiv (ZMod 2) 1 1) :=
  isQuadraticInvolution_quadraticAlgebraStarEquiv (Or.inl one_ne_zero)

private lemma natCard_miquelianSubfield_quadraticAlgebra {F : Type*} [Field F] [Finite F]
    {a₀ b₀ : F} [Fact (∀ r : F, r ^ 2 ≠ a₀ + b₀ * r)]
    (hsep : b₀ ≠ 0 ∨ (2 : F) ≠ 0) :
    Nat.card (miquelianSubfield (quadraticAlgebraStarEquiv F a₀ b₀)) = Nat.card F := by
  let G := QuadraticAlgebra F a₀ b₀
  let σ := quadraticAlgebraStarEquiv F a₀ b₀
  have hσ : IsQuadraticInvolution σ := isQuadraticInvolution_quadraticAlgebraStarEquiv hsep
  have hdeg : Module.finrank F G = 2 := QuadraticAlgebra.finrank_eq_two a₀ b₀
  let _ : Finite G := Finite.of_equiv _ (QuadraticAlgebra.equivProd a₀ b₀).symm
  have hG1 : Nat.card G = Nat.card (miquelianSubfield σ) ^ 2 := hσ.natCard_eq_sq
  have hG2 : Nat.card G = Nat.card F ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := G), hdeg]
  exact Nat.pow_left_injective two_ne_zero (hG1.symm.trans hG2)

/-- The canonical Miquelian Möbius plane over `GF(4) = QuadraticAlgebra (ZMod 2) 1 1` has
order `2`, `5` points, and `10` circles. -/
theorem miquelian_gf4_quadraticAlgebra_parameters :
    (miquelianPlane (quadraticAlgebraStarEquiv (ZMod 2) 1 1)).HasOrder 2 ∧
      Nat.card (OnePoint (QuadraticAlgebra (ZMod 2) 1 1)) = 5 ∧
      Nat.card (MiquelianCircle (quadraticAlgebraStarEquiv (ZMod 2) 1 1)) = 10 := by
  let _ : Finite (QuadraticAlgebra (ZMod 2) 1 1) :=
    Finite.of_equiv _ (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm
  have hsub : Nat.card (miquelianSubfield (quadraticAlgebraStarEquiv (ZMod 2) 1 1)) = 2 := by
    rw [natCard_miquelianSubfield_quadraticAlgebra (Or.inl one_ne_zero), Nat.card_zmod]
  refine ⟨?_, ?_, ?_⟩
  · have h := hasOrder_miquelianPlane isQuadraticInvolution_gf4
    rwa [hsub] at h
  · have h := miquelianPlane_card_point isQuadraticInvolution_gf4
    rw [hsub] at h
    exact h
  · have h := miquelianPlane_card_circle isQuadraticInvolution_gf4
    rw [hsub] at h
    exact h

/-- Non-vacuous witness that the unit norm circle in `GF(4) = QuadraticAlgebra (ZMod 2) 1 1`
embeds as a `CircleGeometry.MiquelianCircle`. -/
theorem exists_miquelianCircle_unit_normCircle_gf4 :
    ∃ C : MiquelianCircle (quadraticAlgebraStarEquiv (ZMod 2) 1 1),
      C.1 = ((↑) : QuadraticAlgebra (ZMod 2) 1 1 →
        OnePoint (QuadraticAlgebra (ZMod 2) 1 1)) '' normCircle 0 1 :=
  exists_miquelianCircle_eq_coe_normCircle (Or.inl one_ne_zero) 0 1 one_ne_zero

/-- Quadratic conjugation on `GF(9) = QuadraticAlgebra (ZMod 3) 2 0` is a
`CircleGeometry.IsQuadraticInvolution`. -/
theorem isQuadraticInvolution_gf9 :
    IsQuadraticInvolution (quadraticAlgebraStarEquiv (ZMod 3) 2 0) :=
  isQuadraticInvolution_quadraticAlgebraStarEquiv (Or.inr (by decide))

/-- The canonical Miquelian Möbius plane over `GF(9) = QuadraticAlgebra (ZMod 3) 2 0` has
order `3`, `10` points, and `30` circles. -/
theorem miquelian_gf9_quadraticAlgebra_parameters :
    (miquelianPlane (quadraticAlgebraStarEquiv (ZMod 3) 2 0)).HasOrder 3 ∧
      Nat.card (OnePoint (QuadraticAlgebra (ZMod 3) 2 0)) = 10 ∧
      Nat.card (MiquelianCircle (quadraticAlgebraStarEquiv (ZMod 3) 2 0)) = 30 := by
  let _ : Finite (QuadraticAlgebra (ZMod 3) 2 0) :=
    Finite.of_equiv _ (QuadraticAlgebra.equivProd (2 : ZMod 3) 0).symm
  have hsub : Nat.card (miquelianSubfield (quadraticAlgebraStarEquiv (ZMod 3) 2 0)) = 3 := by
    rw [natCard_miquelianSubfield_quadraticAlgebra (Or.inr (by decide)), Nat.card_zmod]
  refine ⟨?_, ?_, ?_⟩
  · have h := hasOrder_miquelianPlane isQuadraticInvolution_gf9
    rwa [hsub] at h
  · have h := miquelianPlane_card_point isQuadraticInvolution_gf9
    rw [hsub] at h
    exact h
  · have h := miquelianPlane_card_circle isQuadraticInvolution_gf9
    rw [hsub] at h
    exact h

end ConcreteMiquelianWitnesses

end PaperLib.CircleGeometry
