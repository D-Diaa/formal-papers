module

public import PaperLib.Combinatorics.Additive.FiniteFieldSphere.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition

import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

/-!
# Classification of Finite-Field Quadratic Forms and Witt Sphere Invariance

Algebraic classification of nondegenerate quadratic forms over finite fields of odd characteristic,
hyperbolic plane splitting, Witt transitivity on nonzero level sets, and isometric invariance of
affine sphere intersections.

## Main definitions

* `PaperLib.FiniteFieldSphere.stdHyperbolicForm`: the standard hyperbolic quadratic form
  `x ↦ x 0 * x 1` on `Fin 2 → R`.
* `PaperLib.FiniteFieldSphere.isometryEquivStdHyperbolicForm`: explicit isometric equivalence
  between `stdHyperbolicForm R` and `TauCeti.hyperbolicPlane R` when `2` is invertible.
* `PaperLib.FiniteFieldSphere.AffineSphere.mapIsometry`: transport of affine spheres along a
  quadratic-form isometric equivalence.

## Main results

* `PaperLib.FiniteFieldSphere.quadraticChar_eq_iff_isSquare_mul_inv` and
  `PaperLib.FiniteFieldSphere.squareClass_eq_iff_quadraticChar_eq`: square-class characterization
  via the quadratic character over finite fields.
* `PaperLib.FiniteFieldSphere.not_anisotropic_of_three_le_rank`,
  `PaperLib.FiniteFieldSphere.regularFormClass_eq_iff`, and
  `PaperLib.FiniteFieldSphere.equivalent_iff_quadraticChar_discr'_eq`: every regular Witt form
  class of rank at least `3` over a finite field of odd characteristic is isotropic, and two
  nondegenerate quadratic forms on `Fin d → F` are isometric if and only if their Gram
  discriminants have equal `quadraticChar`.
* `PaperLib.FiniteFieldSphere.equivalent_stdHyperbolicForm_of_not_anisotropic` and
  `PaperLib.FiniteFieldSphere.exists_equivalent_stdHyperbolicForm_prod`: hyperbolic equivalence for
  isotropic binary forms and orthogonal hyperbolic splitting `Q ≃ (stdHyperbolicForm F).prod Q'`
  for `3 ≤ d` with `quadraticChar F Q'.discr' = quadraticChar F (-Q.discr')`.
* `PaperLib.FiniteFieldSphere.exists_isometryEquiv_apply_eq`: Witt transitivity on nonzero level
  sets of a finite-dimensional nondegenerate quadratic form in characteristic `≠ 2`.
* `PaperLib.FiniteFieldSphere.AffineSphere.card_points_mapIsometry`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_mapIsometry`,
  `PaperLib.FiniteFieldSphere.sphereIncidences_mapIsometry`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_eq_of_center_sub_ne_zero`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_of_center_eq_of_radius_eq`, and
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_of_center_eq_of_radius_ne`: isometric
  transport of sphere cardinalities and incidences, Witt invariance of non-concentric sphere
  intersections, and exact concentric intersection formulas.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, Providence, RI, 2004.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University Press,
  Oxford, 1998.
* R. Calderbank and W. M. Kantor, *The Geometry of Two-Weight Codes*, Bull. London Math. Soc. 18
  (1986), 97–122.
* A. Iosevich and D. Koh, *Extension theorems for the Fourier transform associated with
  nondegenerate quadratic surfaces in vector spaces over finite fields*, Illinois J. Math. 52
  (2008), 611–628.
-/

public section

namespace PaperLib.FiniteFieldSphere

open Finset Matrix QuadraticMap _root_.QuadraticForm

private theorem ringChar_ne_two_of_invertible {R : Type*} [Ring R] [Nontrivial R]
    [Invertible (2 : R)] : ringChar R ≠ 2 := by
  intro h
  have h2 : ((2 : ℕ) : R) = 0 := (ringChar.spec R 2).2 (h ▸ dvd_rfl)
  rw [Nat.cast_ofNat] at h2
  exact (isUnit_of_invertible (2 : R)).ne_zero h2

/-! ### 1. Square-class bridge and classification of nondegenerate finite-field forms -/

section Classification

/-- Over a finite field, two nonzero elements have the same `quadraticChar` if and only if their
quotient `u * v⁻¹` is a square. -/
theorem quadraticChar_eq_iff_isSquare_mul_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    quadraticChar F u = quadraticChar F v ↔ IsSquare (u * v⁻¹) := by
  have huv : u * v⁻¹ ≠ 0 := mul_ne_zero hu (inv_ne_zero hv)
  have hvv : quadraticChar F (v⁻¹) * quadraticChar F v = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hv, map_one]
  rw [← quadraticChar_one_iff_isSquare huv, map_mul]
  rcases quadraticChar_dichotomy hv with hv1 | hv1 <;>
    rcases quadraticChar_dichotomy hu with hu1 | hu1
  · rw [hv1, mul_one] at hvv; simp [hu1, hv1, hvv]
  · rw [hv1, mul_one] at hvv; simp [hu1, hv1, hvv]
  · have hvinv : quadraticChar F v⁻¹ = -1 := by rw [hv1] at hvv; omega
    simp [hu1, hv1, hvinv]
  · have hvinv : quadraticChar F v⁻¹ = -1 := by rw [hv1] at hvv; omega
    simp [hu1, hv1, hvinv]

/-- Over a finite field, two units lie in the same additive square class in
`TauCeti.SquareClassGroup F` if and only if their coercions have the same `quadraticChar`. -/
theorem squareClass_eq_iff_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : Fˣ) :
    TauCeti.squareClass u = TauCeti.squareClass v ↔
      quadraticChar F (u : F) = quadraticChar F (v : F) := by
  rw [quadraticChar_eq_iff_isSquare_mul_inv u.ne_zero v.ne_zero,
    TauCeti.squareClass_eq_iff_isSquare_mul]
  have hcoe : (u : F) * (v : F)⁻¹ = ((u * v⁻¹ : Fˣ) : F) := by simp
  rw [hcoe]
  have hmul : IsSquare (u * v⁻¹) ↔ IsSquare (u * v) := by
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r * v, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r * v⁻¹, ?_⟩⟩
    · calc u * v = (u * v⁻¹) * (v * v) := by simp [mul_assoc]
        _ = (r * v) * (r * v) := by rw [hr]; ac_rfl
    · calc u * v⁻¹ = (u * v) * (v⁻¹ * v⁻¹) := by simp [mul_assoc]
        _ = (r * v⁻¹) * (r * v⁻¹) := by rw [hr]; ac_rfl
  rw [← hmul]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨(r : F), by simpa using congrArg Units.val hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨Units.mk0 r (fun h0 ↦ (u * v⁻¹).ne_zero (by simp [hr, h0])),
      Units.ext (by simpa using hr)⟩⟩

/-- Over a finite field of odd characteristic, every regular Witt form class of rank at least `3`
is isotropic (`¬ x.Anisotropic`). -/
theorem not_anisotropic_of_three_le_rank {F : Type*} [Field F] [Finite F] [Invertible (2 : F)]
    {x : TauCeti.RegularFormClass F} (hx : 3 ≤ x.rank) : ¬ x.Anisotropic := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, w⟩ := p
    rw [TauCeti.RegularFormClass.rank_mk] at hx
    rw [TauCeti.RegularFormClass.anisotropic_mk]
    let w₃ : Fin 3 → Fˣ := fun i ↦ w (Fin.castLE hx i)
    let Q₃ : _root_.QuadraticForm F (Fin 3 → F) := TauCeti.presentedForm ⟨3, w₃⟩
    have hQ₃ : Q₃.Nondegenerate := TauCeti.nondegenerate_presentedForm ⟨3, w₃⟩
    have hcard := card_filter_eq_of_odd Q₃ hQ₃ (m := 1) rfl 0
    rw [mul_zero, quadraticChar_zero, zero_mul, add_zero] at hcard
    have hcard_nat : #{v : Fin 3 → F | Q₃ v = 0} = Fintype.card F ^ 2 := by exact_mod_cast hcard
    have hgt1 : 1 < #{v : Fin 3 → F | Q₃ v = 0} := by
      rw [hcard_nat]
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      nlinarith
    obtain ⟨v, hv_mem, hv_ne⟩ := Finset.exists_mem_ne hgt1 (0 : Fin 3 → F)
    have hvQ : Q₃ v = 0 := (Finset.mem_filter.mp hv_mem).2
    let f : (Fin 3 → F) →ₗ[F] (Fin n → F) :=
      { toFun := fun u j ↦ if hj : j.1 < 3 then u ⟨j.1, hj⟩ else 0
        map_add' := fun u₁ u₂ ↦ by
          ext j; simp only [Pi.add_apply]; by_cases hj : j.1 < 3 <;> simp [hj]
        map_smul' := fun c u ↦ by
          ext j; simp only [Pi.smul_apply, RingHom.id_apply]; by_cases hj : j.1 < 3 <;> simp [hj] }
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ hu
      ext i
      have hi := congrFun hu (Fin.castLE hx i)
      simpa [f, i.isLt] using hi
    have hf_app : Q₃.IsRepresentedBy (TauCeti.presentedForm ⟨n, w⟩) := by
      refine (QuadraticMap.isRepresentedBy_iff _ _).mpr ⟨f, hf_inj, fun u ↦ ?_⟩
      rw [TauCeti.presentedForm_apply, TauCeti.presentedForm_apply]
      let emb : Fin 3 ↪ Fin n := ⟨Fin.castLE hx, Fin.castLE_injective hx⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [emb, f, i.isLt, w₃]
      · intro j _ hj
        have hj3 : ¬ j.1 < 3 := by
          intro hlt
          exact hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [f, hj3]
    exact hf_app.not_anisotropic ((QuadraticMap.not_anisotropic_iff_exists Q₃).mpr ⟨v, hv_ne, hvQ⟩)

/-- Over a finite field of odd characteristic, two anisotropic regular form classes of the same
rank and equal discriminant are equal. -/
private theorem eq_of_anisotropic_of_rank_eq_of_discr_eq {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] {a b : TauCeti.RegularFormClass F}
    (ha : a.Anisotropic) (hrank : a.rank = b.rank)
    (hd : a.discr = b.discr) : a = b := by
  have hle2 : a.rank ≤ 2 := by
    by_contra hlt
    exact not_anisotropic_of_three_le_rank (by omega) ha
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  rcases (by omega : a.rank = 0 ∨ a.rank = 1 ∨ a.rank = 2) with hr0 | hr1 | hr2
  · rw [TauCeti.RegularFormClass.rank_eq_zero_iff.mp hr0,
      TauCeti.RegularFormClass.rank_eq_zero_iff.mp (hrank.symm.trans hr0)]
  · induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        obtain ⟨np, wp⟩ := p
        obtain ⟨nq, wq⟩ := q
        rw [TauCeti.RegularFormClass.rank_mk] at hr1
        rw [TauCeti.RegularFormClass.rank_mk, TauCeti.RegularFormClass.rank_mk] at hrank
        dsimp only at hr1 hrank
        subst hr1
        obtain rfl : 1 = nq := hrank
        rw [TauCeti.RegularFormClass.discr_mk, TauCeti.RegularFormClass.discr_mk,
          Fin.prod_univ_one, Fin.prod_univ_one, TauCeti.squareClass_eq_iff_isSquare_mul] at hd
        rw [TauCeti.RegularFormClass.mk_eq_mk_iff, TauCeti.presentedForm_eq_weightedSumSquares,
          TauCeti.presentedForm_eq_weightedSumSquares]
        refine TauCeti.equivalent_weightedSumSquares_of_isSquare_div fun i ↦ ?_
        fin_cases i
        simpa [pow_two] using hd.div (IsSquare.sq (wq 0))
  · induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        obtain ⟨np, wp⟩ := p
        obtain ⟨nq, wq⟩ := q
        rw [TauCeti.RegularFormClass.rank_mk] at hr2
        rw [TauCeti.RegularFormClass.rank_mk, TauCeti.RegularFormClass.rank_mk] at hrank
        dsimp only at hr2 hrank
        subst hr2
        obtain rfl : 2 = nq := hrank
        rw [TauCeti.RegularFormClass.discr_mk, TauCeti.RegularFormClass.discr_mk,
          Fin.prod_univ_two, Fin.prod_univ_two, TauCeti.squareClass_eq_iff_isSquare_mul] at hd
        rw [TauCeti.RegularFormClass.mk_eq_mk_iff, TauCeti.presentedForm_two,
          TauCeti.presentedForm_two]
        have hrep : wp 0 ∈ unitValueSet (weightedSumSquares F ![(wq 0 : F), (wq 1 : F)]) := by
          rw [mem_unitValueSet]
          refine PaperLib.FiniteFieldSphere.QuadraticForm.represents_of_two_le
            hF (by decide) ?_ (wp 0 : F)
          rw [← TauCeti.presentedForm_two]
          exact TauCeti.nondegenerate_presentedForm ⟨2, wq⟩
        exact TauCeti.equivalent_binary_of_isSquare_of_mem_unitValueSet hd
          (TauCeti.mem_unitValueSet_binary_left (wp 0) _) hrep

/-- Over a finite field of odd characteristic, two regular Witt form classes are equal if and only
if they have the same rank and the same discriminant square class. -/
theorem regularFormClass_eq_iff {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] (x y : TauCeti.RegularFormClass F) :
    x = y ↔ x.rank = y.rank ∧ x.discr = y.discr := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hrank, hdiscr⟩ ↦ ?_⟩
  have hsd : x.signedDiscr = y.signedDiscr := by
    rw [TauCeti.RegularFormClass.signedDiscr_eq_sign_add_discr,
      TauCeti.RegularFormClass.signedDiscr_eq_sign_add_discr, hrank, hdiscr]
  have hsd_aniso : x.anisotropicPart.signedDiscr = y.anisotropicPart.signedDiscr := by
    have hx := TauCeti.RegularFormClass.signedDiscr_nsmul_hyperbolicClass_add x.wittIndex
      x.anisotropicPart
    have hy := TauCeti.RegularFormClass.signedDiscr_nsmul_hyperbolicClass_add y.wittIndex
      y.anisotropicPart
    rw [← TauCeti.RegularFormClass.wittDecomposition x] at hx
    rw [← TauCeti.RegularFormClass.wittDecomposition y] at hy
    exact hx.symm.trans (hsd.trans hy)
  have hx_le2 : x.anisotropicPart.rank ≤ 2 := by
    by_contra h
    exact not_anisotropic_of_three_le_rank (by omega)
      (TauCeti.RegularFormClass.anisotropic_anisotropicPart x)
  have hy_le2 : y.anisotropicPart.rank ≤ 2 := by
    by_contra h
    exact not_anisotropic_of_three_le_rank (by omega)
      (TauCeti.RegularFormClass.anisotropic_anisotropicPart y)
  have hrank_split := (TauCeti.RegularFormClass.rank_eq_two_mul_wittIndex_add x).symm.trans
    (hrank.trans (TauCeti.RegularFormClass.rank_eq_two_mul_wittIndex_add y))
  have haniso_rank : x.anisotropicPart.rank = y.anisotropicPart.rank := by
    by_cases hpar : x.anisotropicPart.rank = y.anisotropicPart.rank
    · exact hpar
    · exfalso
      have h02 : (x.anisotropicPart.rank = 0 ∧ y.anisotropicPart.rank = 2) ∨
          (x.anisotropicPart.rank = 2 ∧ y.anisotropicPart.rank = 0) := by omega
      rcases h02 with ⟨hx0, hy2⟩ | ⟨hx2, hy0⟩
      · have hx_zero : x.anisotropicPart = 0 := TauCeti.RegularFormClass.rank_eq_zero_iff.mp hx0
        rw [hx_zero, TauCeti.RegularFormClass.signedDiscr_zero,
          TauCeti.RegularFormClass.signedDiscr_eq_sign_add_discr, hy2, Nat.choose_self,
          one_nsmul] at hsd_aniso
        have hyd : y.anisotropicPart.discr = TauCeti.squareClass (-1 : Fˣ) := by
          have h2 := ZModModule.char_nsmul_eq_zero 2
            (TauCeti.squareClass (-1 : Fˣ) : TauCeti.SquareClassGroup F)
          rw [two_nsmul] at h2
          exact add_left_cancel (hsd_aniso.symm.trans h2.symm)
        have hy_hyp :=
          TauCeti.RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one hy2 hyd
        have hnot := TauCeti.not_anisotropic_hyperbolicClass_add (0 : TauCeti.RegularFormClass F)
        rw [add_zero, ← hy_hyp] at hnot
        exact hnot (TauCeti.RegularFormClass.anisotropic_anisotropicPart y)
      · have hy_zero : y.anisotropicPart = 0 := TauCeti.RegularFormClass.rank_eq_zero_iff.mp hy0
        rw [hy_zero, TauCeti.RegularFormClass.signedDiscr_zero,
          TauCeti.RegularFormClass.signedDiscr_eq_sign_add_discr, hx2, Nat.choose_self,
          one_nsmul] at hsd_aniso
        have hxd : x.anisotropicPart.discr = TauCeti.squareClass (-1 : Fˣ) := by
          have h2 := ZModModule.char_nsmul_eq_zero 2
            (TauCeti.squareClass (-1 : Fˣ) : TauCeti.SquareClassGroup F)
          rw [two_nsmul] at h2
          exact add_left_cancel (hsd_aniso.trans h2.symm)
        have hx_hyp :=
          TauCeti.RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one hx2 hxd
        have hnot := TauCeti.not_anisotropic_hyperbolicClass_add (0 : TauCeti.RegularFormClass F)
        rw [add_zero, ← hx_hyp] at hnot
        exact hnot (TauCeti.RegularFormClass.anisotropic_anisotropicPart x)
  have haniso_discr : x.anisotropicPart.discr = y.anisotropicPart.discr := by
    rw [TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
      TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr, haniso_rank, hsd_aniso]
  have haniso_eq : x.anisotropicPart = y.anisotropicPart :=
    eq_of_anisotropic_of_rank_eq_of_discr_eq
      (TauCeti.RegularFormClass.anisotropic_anisotropicPart x) haniso_rank haniso_discr
  have hwitt_eq : x.wittIndex = y.wittIndex := by omega
  rw [TauCeti.RegularFormClass.wittDecomposition x, TauCeti.RegularFormClass.wittDecomposition y,
    hwitt_eq, haniso_eq]

/-- **Classification of nondegenerate quadratic forms over finite fields of odd characteristic**:
two nondegenerate quadratic forms `Q₁, Q₂` on `Fin d → F` are isometric if and only if their Gram
discriminants have equal `quadraticChar`. -/
theorem equivalent_iff_quadraticChar_discr'_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d : ℕ} {Q₁ Q₂ : _root_.QuadraticForm F (Fin d → F)}
    (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔ quadraticChar F Q₁.discr' = quadraticChar F Q₂.discr' := by
  have hd₁ : Q₁.discr' ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q₁).mp hQ₁
  have hd₂ : Q₂.discr' ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q₂).mp hQ₂
  let u₁ : Fˣ := Units.mk0 Q₁.discr' hd₁
  let u₂ : Fˣ := Units.mk0 Q₂.discr' hd₂
  have hfc₁ : (TauCeti.formClass Q₁ hQ₁).discr = TauCeti.squareClass u₁ :=
    TauCeti.discr_formClass_eq_squareClass Q₁ hQ₁ (Pi.basisFun F (Fin d))
      (by simp [u₁, _root_.QuadraticForm.discr_eq_discr'])
  have hfc₂ : (TauCeti.formClass Q₂ hQ₂).discr = TauCeti.squareClass u₂ :=
    TauCeti.discr_formClass_eq_squareClass Q₂ hQ₂ (Pi.basisFun F (Fin d))
      (by simp [u₂, _root_.QuadraticForm.discr_eq_discr'])
  rw [← TauCeti.formClass_eq_iff Q₁ hQ₁ Q₂ hQ₂, regularFormClass_eq_iff,
    TauCeti.rank_formClass, TauCeti.rank_formClass, hfc₁, hfc₂,
    squareClass_eq_iff_quadraticChar_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

end Classification

/-! ### 2. Standard hyperbolic plane and hyperbolic splitting -/

section HyperbolicSplitting

/-- The standard hyperbolic quadratic form `x ↦ x 0 * x 1` on `Fin 2 → R`. -/
def stdHyperbolicForm (R : Type*) [CommRing R] : _root_.QuadraticForm R (Fin 2 → R) :=
  QuadraticMap.proj 0 1

theorem stdHyperbolicForm_def (R : Type*) [CommRing R] :
    stdHyperbolicForm R = QuadraticMap.proj 0 1 := by rfl

@[simp, grind =] theorem stdHyperbolicForm_apply {R : Type*} [CommRing R] (x : Fin 2 → R) :
    stdHyperbolicForm R x = x 0 * x 1 := by rfl

@[simp] theorem polar_stdHyperbolicForm {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    QuadraticMap.polar (stdHyperbolicForm R) x y = x 0 * y 1 + x 1 * y 0 := by
  simp only [QuadraticMap.polar, stdHyperbolicForm_apply, Pi.add_apply]
  ring

/-- Over any commutative ring in which `2` is invertible, `stdHyperbolicForm R` is
nondegenerate. -/
theorem nondegenerate_stdHyperbolicForm {R : Type*} [CommRing R] [Invertible (2 : R)] :
    (stdHyperbolicForm R).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [QuadraticMap.mem_radical_iff'] at hx
  have hx0 : x 0 * x 1 = 0 := hx.1
  have h1 : x 1 = 0 := by
    have h := hx.2 ![1, 0]
    simp only [stdHyperbolicForm_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linear_combination h - hx0
  have h0 : x 0 = 0 := by
    have h := hx.2 ![0, 1]
    simp only [stdHyperbolicForm_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linear_combination h - hx0
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Over a field of characteristic `≠ 2`, the Gram discriminant of `stdHyperbolicForm K` is
`-(2⁻¹) ^ 2`. -/
theorem discr'_stdHyperbolicForm {K : Type*} [Field K] [Invertible (2 : K)] :
    (stdHyperbolicForm K).discr' = -((2 : K)⁻¹) ^ 2 := by
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have hinv : (⅟(2 : K) : K) = (2 : K)⁻¹ := by
    apply mul_left_cancel₀ h2
    rw [mul_invOf_self, mul_inv_cancel₀ h2]
  have hassoc (x y : Fin 2 → K) :
      (stdHyperbolicForm K).associated x y = (2 : K)⁻¹ * (x 0 * y 1 + x 1 * y 0) := by
    rw [QuadraticMap.associated_apply]
    change (⅟(2 : K) : K) * QuadraticMap.polar (stdHyperbolicForm K) x y = _
    rw [hinv, polar_stdHyperbolicForm]
  rw [_root_.QuadraticForm.discr', Matrix.det_fin_two]
  simp only [_root_.QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, hassoc, Pi.single_apply,
    Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]
  ring

/-- Over a finite field of odd characteristic, `quadraticChar` of the Gram discriminant of
`stdHyperbolicForm F` equals `quadraticChar F (-1)`. -/
theorem quadraticChar_discr'_stdHyperbolicForm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] :
    quadraticChar F (stdHyperbolicForm F).discr' = quadraticChar F (-1) := by
  have h2 : (2 : F) ≠ 0 := (isUnit_of_invertible (2 : F)).ne_zero
  rw [discr'_stdHyperbolicForm, show -((2 : F)⁻¹) ^ 2 = (-1 : F) * ((2 : F)⁻¹) ^ 2 by ring,
    map_mul, quadraticChar_sq_one' (inv_ne_zero h2), mul_one]

/-- Explicit isometric equivalence between `stdHyperbolicForm R` (`x₀ * x₁`) and
`TauCeti.hyperbolicPlane R` (`x₀² - x₁²`) when `2` is invertible. -/
def isometryEquivStdHyperbolicForm {R : Type*} [CommRing R] [Invertible (2 : R)] :
    (stdHyperbolicForm R).IsometryEquiv (TauCeti.hyperbolicPlane R) where
  toFun x := ![⅟(2 : R) * (x 0 + x 1), ⅟(2 : R) * (x 0 - x 1)]
  invFun y := ![y 0 + y 1, y 0 - y 1]
  map_add' x y := by ext i; fin_cases i <;> · simp; ring
  map_smul' c x := by ext i; fin_cases i <;> · simp; ring
  left_inv x := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
    ext i
    fin_cases i <;> simp
    · linear_combination x 0 * h2
    · linear_combination x 1 * h2
  right_inv y := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
    ext i
    fin_cases i <;> simp
    · linear_combination y 0 * h2
    · linear_combination y 1 * h2
  map_app' x := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
    rw [TauCeti.hyperbolicPlane_apply, stdHyperbolicForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (⅟(2 : R) * (x 0 + x 1)) ^ 2 - (⅟(2 : R) * (x 0 - x 1)) ^ 2
        = ((2 : R) * ⅟(2 : R)) ^ 2 * (x 0 * x 1) := by ring
      _ = x 0 * x 1 := by rw [h2, one_pow, one_mul]

/-- When `2` is invertible, `stdHyperbolicForm R` is isometric to `TauCeti.hyperbolicPlane R`. -/
theorem equivalent_stdHyperbolicForm_hyperbolicPlane {R : Type*} [CommRing R]
    [Invertible (2 : R)] :
    (stdHyperbolicForm R).Equivalent (TauCeti.hyperbolicPlane R) :=
  ⟨isometryEquivStdHyperbolicForm⟩

/-- Over any field of characteristic `≠ 2`, every isotropic nondegenerate binary quadratic form on
`Fin 2 → K` is isometric to `stdHyperbolicForm K`. -/
theorem equivalent_stdHyperbolicForm_of_not_anisotropic {K : Type*} [Field K] (hK : ringChar K ≠ 2)
    {Q : _root_.QuadraticForm K (Fin 2 → K)} (hQ : Q.Nondegenerate) (hiso : ¬ Q.Anisotropic) :
    Q.Equivalent (stdHyperbolicForm K) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hK)
  have hrank : (TauCeti.formClass Q hQ).rank = 2 := by
    rw [TauCeti.rank_formClass, Module.finrank_fin_fun]
  have hnot : ¬ (TauCeti.formClass Q hQ).Anisotropic := by
    rwa [_root_.QuadraticForm.anisotropic_formClass]
  have hfc := TauCeti.RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_not_anisotropic
    hrank hnot
  rw [← TauCeti.formClass_hyperbolicPlane, TauCeti.formClass_eq_iff] at hfc
  exact hfc.trans equivalent_stdHyperbolicForm_hyperbolicPlane.symm

/-- Over a finite field of odd characteristic, every isotropic nondegenerate binary quadratic form
`Q` on `Fin 2 → F` satisfies `quadraticChar F (-Q.discr') = 1`. -/
theorem quadraticChar_neg_discr'_eq_one_of_not_anisotropic {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {Q : _root_.QuadraticForm F (Fin 2 → F)}
    (hQ : Q.Nondegenerate) (hiso : ¬ Q.Anisotropic) :
    quadraticChar F (-Q.discr') = 1 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  have heq := equivalent_stdHyperbolicForm_of_not_anisotropic hF hQ hiso
  have hchar := (equivalent_iff_quadraticChar_discr'_eq hQ nondegenerate_stdHyperbolicForm).mp heq
  rw [quadraticChar_discr'_stdHyperbolicForm] at hchar
  have hd : Q.discr' ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q).mp hQ
  rw [show -Q.discr' = (-1 : F) * Q.discr' by ring, map_mul, ← hchar, ← pow_two,
    quadraticChar_sq_one hd]

/-- **Hyperbolic splitting over finite fields of odd characteristic**: for `3 ≤ d`, every
nondegenerate quadratic form `Q` on `Fin d → F` splits orthogonally as
`(stdHyperbolicForm F).prod Q'` for a nondegenerate form `Q'` on `Fin (d - 2) → F` whose Gram
discriminant satisfies `quadraticChar F Q'.discr' = quadraticChar F (-Q.discr')`. -/
theorem exists_equivalent_stdHyperbolicForm_prod {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d : ℕ} (hd : 3 ≤ d) {Q : _root_.QuadraticForm F (Fin d → F)}
    (hQ : Q.Nondegenerate) :
    ∃ Q' : _root_.QuadraticForm F (Fin (d - 2) → F),
      Q'.Nondegenerate ∧ Nonempty (Q.IsometryEquiv ((stdHyperbolicForm F).prod Q')) ∧
        quadraticChar F Q'.discr' = quadraticChar F (-Q.discr') := by
  have hrank : 3 ≤ (TauCeti.formClass Q hQ).rank := by
    rw [TauCeti.rank_formClass, Module.finrank_fin_fun]; exact hd
  have hiso : ¬ Q.Anisotropic := by
    rw [← _root_.QuadraticForm.anisotropic_formClass Q hQ]
    exact not_anisotropic_of_three_le_rank hrank
  obtain ⟨p, hp⟩ := TauCeti.exists_hyperbolicPlane_prod_equivalent Q hQ hiso
  have hp_rank : p.1 = d - 2 := by
    have hprod_nd :=
      TauCeti.nondegenerate_hyperbolicPlane.prod (TauCeti.nondegenerate_presentedForm p)
    have hfc := congrArg TauCeti.RegularFormClass.rank
      ((TauCeti.formClass_eq_iff Q hQ _ hprod_nd).mpr hp)
    rw [TauCeti.rank_formClass, Module.finrank_fin_fun,
      TauCeti.formClass_prod _ TauCeti.nondegenerate_hyperbolicPlane _
        (TauCeti.nondegenerate_presentedForm p),
      TauCeti.RegularFormClass.rank_add, TauCeti.formClass_hyperbolicPlane,
      TauCeti.rank_hyperbolicClass, TauCeti.formClass_presentedForm,
      TauCeti.RegularFormClass.rank_mk] at hfc
    omega
  let w' : Fin (d - 2) → Fˣ := p.2 ∘ finCongr hp_rank.symm
  let Q' : _root_.QuadraticForm F (Fin (d - 2) → F) := TauCeti.presentedForm ⟨d - 2, w'⟩
  have hQ' : Q'.Nondegenerate := TauCeti.nondegenerate_presentedForm ⟨d - 2, w'⟩
  have heq_p : (TauCeti.presentedForm p).Equivalent Q' := by
    rw [TauCeti.presentedForm_eq_weightedSumSquares]
    change (weightedSumSquares F p.2).Equivalent (TauCeti.presentedForm ⟨d - 2, w'⟩)
    rw [TauCeti.presentedForm_eq_weightedSumSquares]
    exact ⟨_root_.QuadraticForm.isometryEquivWeightedSumSquaresReindex p.2 (finCongr hp_rank.symm)⟩
  have heq_full : Q.Equivalent ((stdHyperbolicForm F).prod Q') :=
    hp.trans (QuadraticMap.Equivalent.prod equivalent_stdHyperbolicForm_hyperbolicPlane.symm heq_p)
  refine ⟨Q', hQ', heq_full, ?_⟩
  have hfc_eq : TauCeti.formClass Q hQ =
      TauCeti.hyperbolicClass F + TauCeti.formClass Q' hQ' := by
    have h1 := (TauCeti.formClass_eq_iff Q hQ ((stdHyperbolicForm F).prod Q')
      (nondegenerate_stdHyperbolicForm.prod hQ')).mpr heq_full
    have h2 : TauCeti.formClass (stdHyperbolicForm F) nondegenerate_stdHyperbolicForm =
        TauCeti.hyperbolicClass F := by
      rw [← TauCeti.formClass_hyperbolicPlane]
      exact (TauCeti.formClass_eq_iff _ _ _ _).mpr equivalent_stdHyperbolicForm_hyperbolicPlane
    rw [h1, TauCeti.formClass_prod _ nondegenerate_stdHyperbolicForm _ hQ', h2]
  have hdiscr_class := congrArg TauCeti.RegularFormClass.discr hfc_eq
  rw [TauCeti.RegularFormClass.discr_add, TauCeti.RegularFormClass.discr_hyperbolicClass]
    at hdiscr_class
  have hdQ : Q.discr' ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q).mp hQ
  have hdQ' : Q'.discr' ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q').mp hQ'
  let uQ : Fˣ := Units.mk0 Q.discr' hdQ
  let uQ' : Fˣ := Units.mk0 Q'.discr' hdQ'
  have hfcQ : (TauCeti.formClass Q hQ).discr = TauCeti.squareClass uQ :=
    TauCeti.discr_formClass_eq_squareClass Q hQ (Pi.basisFun F (Fin d))
      (by simp [uQ, _root_.QuadraticForm.discr_eq_discr'])
  have hfcQ' : (TauCeti.formClass Q' hQ').discr = TauCeti.squareClass uQ' :=
    TauCeti.discr_formClass_eq_squareClass Q' hQ' (Pi.basisFun F (Fin (d - 2)))
      (by simp [uQ', _root_.QuadraticForm.discr_eq_discr'])
  rw [hfcQ, hfcQ', ← TauCeti.squareClass_mul] at hdiscr_class
  have h2z : TauCeti.squareClass uQ' = TauCeti.squareClass ((-1 : Fˣ) * uQ) := by
    have h2 := ZModModule.char_nsmul_eq_zero 2
      (TauCeti.squareClass (-1 : Fˣ) : TauCeti.SquareClassGroup F)
    rw [two_nsmul] at h2
    calc TauCeti.squareClass uQ'
        = 0 + TauCeti.squareClass uQ' := (zero_add _).symm
      _ = (TauCeti.squareClass (-1 : Fˣ) + TauCeti.squareClass (-1 : Fˣ)) +
            TauCeti.squareClass uQ' := by rw [h2]
      _ = TauCeti.squareClass (-1 : Fˣ) +
            (TauCeti.squareClass (-1 : Fˣ) + TauCeti.squareClass uQ') := by abel
      _ = TauCeti.squareClass (-1 : Fˣ) + TauCeti.squareClass ((-1 : Fˣ) * uQ') := by
            rw [TauCeti.squareClass_mul]
      _ = TauCeti.squareClass (-1 : Fˣ) + TauCeti.squareClass uQ := by rw [← hdiscr_class]
      _ = TauCeti.squareClass ((-1 : Fˣ) * uQ) := (TauCeti.squareClass_mul _ _).symm
  have hchar := (squareClass_eq_iff_quadraticChar_eq uQ' ((-1 : Fˣ) * uQ)).mp h2z
  simpa [uQ, uQ'] using hchar

end HyperbolicSplitting

/-! ### 3. Witt transitivity on nonzero level sets -/

section WittTransitivity

private def isotropicPairLinearMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (u u' : V) : (Fin 2 → K) →ₗ[K] V where
  toFun c := c 0 • u + c 1 • u'
  map_add' a b := by simp only [Pi.add_apply]; module
  map_smul' r a := by simp only [Pi.smul_apply, RingHom.id_apply]; module

private theorem isotropicPairLinearMap_injective {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : _root_.QuadraticForm K V}
    {u u' : V} (huQ : Q u = 0) (hu'Q : Q u' = 0) (hpol : QuadraticMap.polar Q u u' = 1) :
    Function.Injective (isotropicPairLinearMap (K := K) u u') := by
  intro a b hab
  have hzero : isotropicPairLinearMap (K := K) u u' (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have h1 : (a - b) 1 = 0 := by
    have h := congrArg (QuadraticMap.polar Q u) hzero
    simpa [isotropicPairLinearMap, polar_add_right, polar_smul_right, polar_self, huQ, hpol] using h
  have h0 : (a - b) 0 = 0 := by
    have h := congrArg (fun z ↦ QuadraticMap.polar Q z u') hzero
    simpa [isotropicPairLinearMap, polar_add_left, polar_smul_left, polar_self, hu'Q, hpol] using h
  have hab0 : a - b = 0 := by ext i; fin_cases i <;> simp [h0, h1]
  exact sub_eq_zero.mp hab0

private theorem range_isotropicPairLinearMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (u u' : V) :
    LinearMap.range (isotropicPairLinearMap (K := K) u u') = Submodule.span K {u, u'} := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact Submodule.mem_span_pair.mpr ⟨c 0, c 1, rfl⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨![1, 0], by simp [isotropicPairLinearMap]⟩, ⟨![0, 1], by simp [isotropicPairLinearMap]⟩⟩

private noncomputable def isotropicPairIsometryEquiv {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (Q : _root_.QuadraticForm K V) {u u' : V} (huQ : Q u = 0) (hu'Q : Q u' = 0)
    (hpol : QuadraticMap.polar Q u u' = 1) :
    (stdHyperbolicForm K).IsometryEquiv (Q.restrict (Submodule.span K {u, u'})) where
  toLinearEquiv :=
    (LinearEquiv.ofInjective (isotropicPairLinearMap (K := K) u u')
      (isotropicPairLinearMap_injective huQ hu'Q hpol)).trans
      (LinearEquiv.ofEq _ _ (range_isotropicPairLinearMap u u'))
  map_app' c := by
    change Q (c 0 • u + c 1 • u') = stdHyperbolicForm K c
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, polar_smul_left, polar_smul_right,
      huQ, hu'Q, hpol, stdHyperbolicForm_apply]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
    ring

/-- **Witt transitivity on nonzero level sets**: over any field `K` of characteristic `≠ 2`, for
any finite-dimensional `K`-vector space `V`, any nondegenerate `Q : QuadraticForm K V`, and any
nonzero vectors `u, v : V` with `Q u = Q v`, there exists an ambient isometry
`g : Q.IsometryEquiv Q` sending `u` to `v`. -/
theorem exists_isometryEquiv_apply_eq {K V : Type*} [Field K] (hK : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) {u v : V}
    (hu : u ≠ 0) (hv : v ≠ 0) (hQuv : Q u = Q v) :
    ∃ g : Q.IsometryEquiv Q, g u = v := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : NeZero (2 : K) := ⟨h2⟩
  by_cases hQv : Q v = 0
  · have huQ : Q u = 0 := hQuv.trans hQv
    obtain ⟨u', hu'Q, hpol_u⟩ :=
      QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hu huQ
    obtain ⟨v', hv'Q, hpol_v⟩ :=
      QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hv hQv
    let eu := isotropicPairIsometryEquiv Q huQ hu'Q hpol_u
    let ev := isotropicPairIsometryEquiv Q hQv hv'Q hpol_v
    have hWu : (Q.restrict (Submodule.span K {u, u'})).Nondegenerate :=
      eu.nondegenerate_iff.mp nondegenerate_stdHyperbolicForm
    let f : (Q.restrict (Submodule.span K {u, u'})).IsometryEquiv
        (Q.restrict (Submodule.span K {v, v'})) := eu.symm.trans ev
    obtain ⟨g, hg⟩ := f.exists_extension hWu
    refine ⟨g, ?_⟩
    have hu_mem : u ∈ Submodule.span K {u, u'} := Submodule.subset_span (Set.mem_insert u {u'})
    have hgu := hg ⟨u, hu_mem⟩
    have heu : eu ![1, 0] = ⟨u, hu_mem⟩ := by
      apply Subtype.ext
      change (1 : K) • u + (0 : K) • u' = u
      simp
    have hev : (ev ![1, 0] : V) = v := by
      change (1 : K) • v + (0 : K) • v' = v
      simp
    rw [hgu]
    change (ev (eu.symm ⟨u, hu_mem⟩) : V) = v
    rw [← heu, eu.symm_apply_apply, hev]
  · exact Q.exists_isometryEquiv_apply_eq_of_map_eq hQuv hQv

end WittTransitivity

/-! ### 4. Sphere isometry transport, intersection invariance, and concentric cases -/

section SphereInvariance

section MapIsometry

variable {R V₁ V₂ : Type*} [CommSemiring R] [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup V₂] [Module R V₂] {Q₁ : _root_.QuadraticForm R V₁}
  {Q₂ : _root_.QuadraticForm R V₂}

/-- Transport of affine spheres along a quadratic-form isometric equivalence
`e : Q₁.IsometryEquiv Q₂`, sending `(center, radius)` to `(e center, radius)`. -/
def AffineSphere.mapIsometry (e : Q₁.IsometryEquiv Q₂) :
    AffineSphere Q₁ ≃ AffineSphere Q₂ where
  toFun s := ⟨e s.center, s.radius⟩
  invFun s := ⟨e.symm s.center, s.radius⟩
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp

theorem AffineSphere.mapIsometry_apply (e : Q₁.IsometryEquiv Q₂) (s : AffineSphere Q₁) :
    s.mapIsometry e = ⟨e s.center, s.radius⟩ := by rfl

@[simp] theorem AffineSphere.mapIsometry_center (e : Q₁.IsometryEquiv Q₂) (s : AffineSphere Q₁) :
    (s.mapIsometry e).center = e s.center := by rfl

@[simp] theorem AffineSphere.mapIsometry_radius (e : Q₁.IsometryEquiv Q₂) (s : AffineSphere Q₁) :
    (s.mapIsometry e).radius = s.radius := by rfl

@[simp] theorem AffineSphere.mapIsometry_symm (e : Q₁.IsometryEquiv Q₂) :
    (AffineSphere.mapIsometry e).symm = AffineSphere.mapIsometry e.symm := by rfl

@[simp] theorem AffineSphere.mapIsometry_refl :
    AffineSphere.mapIsometry (QuadraticMap.IsometryEquiv.refl Q₁) = Equiv.refl _ := by
  ext s <;> rfl

/-- Functoriality of `AffineSphere.mapIsometry` under composition of isometric equivalences. -/
theorem AffineSphere.mapIsometry_trans {V₃ : Type*} [AddCommGroup V₃] [Module R V₃]
    {Q₃ : _root_.QuadraticForm R V₃} (e₁ : Q₁.IsometryEquiv Q₂) (e₂ : Q₂.IsometryEquiv Q₃) :
    (AffineSphere.mapIsometry e₁).trans (AffineSphere.mapIsometry e₂) =
      AffineSphere.mapIsometry (e₁.trans e₂) := by
  ext s <;> rfl

/-- Membership invariance of `AffineSphere.mapIsometry`: `e x ∈ s.mapIsometry e ↔ x ∈ s`. -/
@[grind =] theorem AffineSphere.mem_mapIsometry_iff (e : Q₁.IsometryEquiv Q₂)
    (s : AffineSphere Q₁) (x : V₁) :
    e x ∈ s.mapIsometry e ↔ x ∈ s := by
  rw [AffineSphere.mem_iff, AffineSphere.mem_iff, AffineSphere.mapIsometry_center,
    AffineSphere.mapIsometry_radius, ← map_sub e, e.map_app]

/-- An isometric equivalence preserves the cardinality of a sphere's point set. -/
theorem AffineSphere.card_points_mapIsometry [DecidableEq R] [Fintype V₁] [Fintype V₂]
    (e : Q₁.IsometryEquiv Q₂) (s : AffineSphere Q₁) :
    (s.mapIsometry e).points.card = s.points.card := by
  refine Finset.card_equiv e.symm.toEquiv fun y ↦ ?_
  simp only [AffineSphere.mem_points_iff]
  have hm := AffineSphere.mem_mapIsometry_iff e s (e.symm y)
  simp only [e.apply_symm_apply] at hm
  exact hm

/-- An isometric equivalence preserves pairwise intersection cardinalities of spheres. -/
theorem AffineSphere.card_inter_points_mapIsometry [DecidableEq R] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (e : Q₁.IsometryEquiv Q₂) (s₁ s₂ : AffineSphere Q₁) :
    ((s₁.mapIsometry e).points ∩ (s₂.mapIsometry e).points).card =
      (s₁.points ∩ s₂.points).card := by
  refine Finset.card_equiv e.symm.toEquiv fun y ↦ ?_
  simp only [Finset.mem_inter, AffineSphere.mem_points_iff]
  have h1 := AffineSphere.mem_mapIsometry_iff e s₁ (e.symm y)
  have h2 := AffineSphere.mem_mapIsometry_iff e s₂ (e.symm y)
  simp only [e.apply_symm_apply] at h1 h2
  exact and_congr h1 h2

/-- Point–sphere incidences are invariant under simultaneous transport along a quadratic-form
isometric equivalence. -/
theorem sphereIncidences_mapIsometry [DecidableEq R] (e : Q₁.IsometryEquiv Q₂)
    (P : Finset V₁) (S : Finset (AffineSphere Q₁)) :
    sphereIncidences (P.map e.toEquiv.toEmbedding)
        (S.map (AffineSphere.mapIsometry e).toEmbedding) =
      sphereIncidences P S := by
  rw [sphereIncidences_def, sphereIncidences_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Finset.card_equiv e.symm.toEquiv fun y ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_map_equiv]
  have hm := AffineSphere.mem_mapIsometry_iff e s (e.symm y)
  simp only [e.apply_symm_apply] at hm
  exact and_congr_right fun _ ↦ hm

end MapIsometry

/-- **Witt invariance of non-concentric sphere intersections**: over a field `K` of characteristic
`≠ 2`, for a nondegenerate quadratic form `Q` on a finite `K`-vector space `V`, any two pairs of
non-concentric spheres `(s₁, s₂)` and `(s₁', s₂')` with matching radii and equal center-difference
norms `Q (s₂.center - s₁.center) = Q (s₂'.center - s₁'.center)` have equal intersection size. -/
theorem AffineSphere.card_inter_points_eq_of_center_sub_ne_zero {K V : Type*} [Field K]
    (hK : ringChar K ≠ 2) [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    [DecidableEq K] {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate)
    {s₁ s₂ s₁' s₂' : AffineSphere Q} (hs : s₁.center ≠ s₂.center) (hs' : s₁'.center ≠ s₂'.center)
    (hr₁ : s₁.radius = s₁'.radius) (hr₂ : s₂.radius = s₂'.radius)
    (hdist : Q (s₂.center - s₁.center) = Q (s₂'.center - s₁'.center)) :
    (s₁.points ∩ s₂.points).card = (s₁'.points ∩ s₂'.points).card := by
  let u : V := s₂.center - s₁.center
  let v : V := s₂'.center - s₁'.center
  have hu : u ≠ 0 := sub_ne_zero.mpr hs.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr hs'.symm
  let _ : FiniteDimensional K V := Module.Finite.of_surjective
    (Fintype.linearCombination K (id : V → V)) fun x ↦
      ⟨Pi.single x 1, by simp [Fintype.linearCombination_apply]⟩
  obtain ⟨g, hgu⟩ := exists_isometryEquiv_apply_eq hK hQ hu hv hdist
  let φ : V ≃ V :=
    { toFun := fun x ↦ g (x - s₁.center) + s₁'.center
      invFun := fun y ↦ g.symm (y - s₁'.center) + s₁.center
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  refine Finset.card_equiv φ fun x ↦ ?_
  simp only [Finset.mem_inter, AffineSphere.mem_points_iff, AffineSphere.mem_iff, φ,
    Equiv.coe_fn_mk, add_sub_cancel_right, g.map_app, hr₁]
  refine and_congr_right fun _ ↦ ?_
  have hsub : g (x - s₁.center) + s₁'.center - s₂'.center = g (x - s₂.center) := by
    calc g (x - s₁.center) + s₁'.center - s₂'.center
        = g (x - s₁.center) - v := by simp only [v]; abel
      _ = g (x - s₁.center) - g u := by rw [hgu]
      _ = g ((x - s₁.center) - u) := (map_sub g _ _).symm
      _ = g (x - s₂.center) := by congr 1; simp only [u]; abel
  rw [hsub, g.map_app, hr₂]

/-- Concentric spheres with equal radii have intersection equal to the first sphere's point set. -/
theorem AffineSphere.points_inter_eq_left_of_center_eq_of_radius_eq {R V : Type*} [CommSemiring R]
    [AddCommGroup V] [Module R V] [DecidableEq R] [Fintype V] [DecidableEq V]
    {Q : _root_.QuadraticForm R V} {s₁ s₂ : AffineSphere Q}
    (hc : s₁.center = s₂.center) (hr : s₁.radius = s₂.radius) :
    s₁.points ∩ s₂.points = s₁.points := by
  have hs : s₁ = s₂ := AffineSphere.ext hc hr
  subst hs
  exact Finset.inter_self _

/-- Concentric spheres with equal radii intersect in `|s₁.points|` points. -/
theorem AffineSphere.card_inter_points_of_center_eq_of_radius_eq {R V : Type*} [CommSemiring R]
    [AddCommGroup V] [Module R V] [DecidableEq R] [Fintype V] [DecidableEq V]
    {Q : _root_.QuadraticForm R V} {s₁ s₂ : AffineSphere Q}
    (hc : s₁.center = s₂.center) (hr : s₁.radius = s₂.radius) :
    (s₁.points ∩ s₂.points).card = s₁.points.card := by
  rw [AffineSphere.points_inter_eq_left_of_center_eq_of_radius_eq hc hr]

/-- Concentric spheres with distinct radii are disjoint (`s₁.points ∩ s₂.points = ∅`). -/
theorem AffineSphere.points_inter_eq_empty_of_center_eq_of_radius_ne {R V : Type*} [CommSemiring R]
    [AddCommGroup V] [Module R V] [DecidableEq R] [Fintype V] [DecidableEq V]
    {Q : _root_.QuadraticForm R V} {s₁ s₂ : AffineSphere Q}
    (hc : s₁.center = s₂.center) (hr : s₁.radius ≠ s₂.radius) :
    s₁.points ∩ s₂.points = ∅ := by
  ext x
  simp only [Finset.mem_inter, AffineSphere.mem_points_iff, AffineSphere.mem_iff,
    Finset.notMem_empty, iff_false, not_and]
  intro hx₁ hx₂
  rw [hc] at hx₁
  exact hr (hx₁.symm.trans hx₂)

/-- Concentric spheres with distinct radii have empty intersection (`card = 0`). -/
theorem AffineSphere.card_inter_points_of_center_eq_of_radius_ne {R V : Type*} [CommSemiring R]
    [AddCommGroup V] [Module R V] [DecidableEq R] [Fintype V] [DecidableEq V]
    {Q : _root_.QuadraticForm R V} {s₁ s₂ : AffineSphere Q}
    (hc : s₁.center = s₂.center) (hr : s₁.radius ≠ s₂.radius) :
    (s₁.points ∩ s₂.points).card = 0 := by
  rw [AffineSphere.points_inter_eq_empty_of_center_eq_of_radius_ne hc hr, Finset.card_empty]

end SphereInvariance

/-! ### 5. Concrete classification and concentric sharpness witnesses -/

section Witnesses

/- Over `ZMod 3`, the binary forms `x₀² + x₁²` and `x₀² - x₁²` are nondegenerate and NOT
isometric because `-1` is a non-square in `ZMod 3`. -/
example :
    let Q₁ := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1] : Fin 2 → ZMod 3)
    let Q₂ := QuadraticMap.weightedSumSquares (ZMod 3) (![1, -1] : Fin 2 → ZMod 3)
    Q₁.Nondegenerate ∧ Q₂.Nondegenerate ∧ ¬ Q₁.Equivalent Q₂ := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (Ring.two_ne_zero hF)
  set Q₁ : _root_.QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) :=
    QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1] : Fin 2 → ZMod 3)
  set Q₂ : _root_.QuadraticForm (ZMod 3) (Fin 2 → ZMod 3) :=
    QuadraticMap.weightedSumSquares (ZMod 3) (![1, -1] : Fin 2 → ZMod 3)
  have hQ₁ : Q₁.Nondegenerate := QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ by
    fin_cases i <;> exact isRegular_one
  have hQ₂ : Q₂.Nondegenerate := QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ by
    fin_cases i
    · exact isRegular_one
    · exact isUnit_one.neg.isRegular
  refine ⟨hQ₁, hQ₂, ?_⟩
  rw [equivalent_iff_quadraticChar_discr'_eq hQ₁ hQ₂]
  have hd₁ : Q₁.discr' = 1 := by simp [Q₁]
  have hd₂ : Q₂.discr' = -1 := by simp [Q₂]
  rw [hd₁, hd₂]
  decide

/- Over `ZMod 5`, the binary forms `x₀² + x₁²` and `x₀² - x₁²` ARE isometric because `-1 = 2²`
is a square in `ZMod 5`. -/
example :
    let Q₁ := QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
    let Q₂ := QuadraticMap.weightedSumSquares (ZMod 5) (![1, -1] : Fin 2 → ZMod 5)
    Q₁.Nondegenerate ∧ Q₂.Nondegenerate ∧ Q₁.Equivalent Q₂ := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (Ring.two_ne_zero hF)
  set Q₁ : _root_.QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
  set Q₂ : _root_.QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    QuadraticMap.weightedSumSquares (ZMod 5) (![1, -1] : Fin 2 → ZMod 5)
  have hQ₁ : Q₁.Nondegenerate := QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ by
    fin_cases i <;> exact isRegular_one
  have hQ₂ : Q₂.Nondegenerate := QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ by
    fin_cases i
    · exact isRegular_one
    · exact isUnit_one.neg.isRegular
  refine ⟨hQ₁, hQ₂, ?_⟩
  rw [equivalent_iff_quadraticChar_discr'_eq hQ₁ hQ₂]
  have hd₁ : Q₁.discr' = 1 := by simp [Q₁]
  have hd₂ : Q₂.discr' = -1 := by simp [Q₂]
  rw [hd₁, hd₂]
  decide

/- Concentric sharpness witness over `ZMod 3` in dimension `3`: for `Q(x) = x₀² + x₁² + x₂²`,
concentric spheres `s₁ = ⟨0, 0⟩` and `s₂ = ⟨0, 1⟩` satisfy `Q (s₂.center - s₁.center) = 0`, yet
`(s₁.points ∩ s₂.points).card = 0 ≠ 3`, showing that `s₁.center ≠ s₂.center` is essential in
non-concentric intersection formulas. -/
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
    let s₁ : AffineSphere Q := ⟨0, 0⟩
    let s₂ : AffineSphere Q := ⟨0, 1⟩
    Q.Nondegenerate ∧ Q (s₂.center - s₁.center) = 0 ∧
      (s₁.points ∩ s₂.points).card = 0 ∧ (s₁.points ∩ s₂.points).card ≠ 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (Ring.two_ne_zero hF)
  set Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
  let s₁ : AffineSphere Q := ⟨0, 0⟩
  let s₂ : AffineSphere Q := ⟨0, 1⟩
  have hQ : Q.Nondegenerate := QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ by
    fin_cases i <;> exact isRegular_one
  have hcard : (s₁.points ∩ s₂.points).card = 0 :=
    AffineSphere.card_inter_points_of_center_eq_of_radius_ne rfl (by decide)
  have h0 : Q (s₂.center - s₁.center) = 0 := by
    change Q (0 - 0) = 0
    rw [sub_self, map_zero]
  exact ⟨hQ, h0, hcard, by rw [hcard]; decide⟩

end Witnesses

end PaperLib.FiniteFieldSphere
