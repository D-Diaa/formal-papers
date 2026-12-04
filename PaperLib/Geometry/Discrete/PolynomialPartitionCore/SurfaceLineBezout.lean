module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.RuledSurfaceLines

import PaperLib.AlgebraicGeometry.Variety.AffineBezout
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Squarefree Factorization, Complex Bézout Line Bounds, and Singular-Locus Lines

Develops reusable 3D affine-line and hypersurface intersection infrastructure in
`PlanarIncidence.PolynomialPartitionCore` under standard Lean axioms:
1. `exists_squarefree_factors`: squarefree decomposition of nonzero polynomials `Q ∈ ℝ[X₀, X₁, X₂]`
   into pairwise non-associated irreducible factors with total degree sum `≤ Q.totalDegree`.
2. `ncard_linesInZeroLocus_inter_real_le`: Bézout bound on real affine lines lying in
   `{y | eval y P = 0} ∩ {y | eval y G = 0}` when `P` is irreducible and `¬ P ∣ G`.
3. `squarefree_decomposition_and_singular_lines_le`: bound `|L_sing| ≤ D²` for lines contained in
   the singular locus of a squarefree degree-`≤ D` surface `Q_sf` in `ℝ³`.
4. `ncard_line_inter_zeroLocus_le` and `card_line_inter_finset_le`: Bézout point-intersection
   bounds for a line not contained in `{y | eval y Q = 0}`.
5. `card_connectedComponents_hit_by_line_le`: bound `≤ D + 1` on connected components of
   `{y | eval y Q ≠ 0}` met by a line in `ℝ³`.
6. `exists_plane_eq_zeroLocus_of_totalDegree_eq_one`: affine plane identification for degree-`1`
   trivariate real polynomials.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Set
open MvPolynomial (C X eval aeval totalDegree pderiv totalDegree_mul_of_isDomain
  isUnit_iff_totalDegree_eq_zero totalDegree_eq_zero_iff_eq_C totalDegree_pderiv_le
  totalDegree_finsetProd le_totalDegree support_map_of_injective)
open AffineSubspace (vsub_left_mem_direction_iff_mem)

/-! ### 1. Affine Line Helpers and Squarefree Factorization -/

private lemma exists_point_dir_finrank_one {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hd : Module.finrank ℝ ℓ.direction = 1) : ∃ x v : Fin 3 → ℝ, x ∈ ℓ ∧ v ∈ ℓ.direction ∧
      v ≠ 0 ∧ ∀ y : Fin 3 → ℝ, y ∈ ℓ ↔ ∃ t : ℝ, y = fun i ↦ x i + t * v i := by
  obtain ⟨x, hx⟩ : (ℓ : Set (Fin 3 → ℝ)).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hd; omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hd ▸ zero_lt_one)
  have hdir : ℝ ∙ v.1 = ℓ.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
      ((finrank_span_singleton (Subtype.coe_ne_coe.mpr hv0)).trans hd.symm)
  refine ⟨x, v.1, hx, v.2, Subtype.coe_ne_coe.mpr hv0, fun y ↦ ?_⟩
  have hmem : x -ᵥ y ∈ ℓ.direction ↔ x -ᵥ y ∈ ℝ ∙ v.1 := by rw [hdir]
  rw [← vsub_left_mem_direction_iff_mem hx, hmem, Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩⟩ <;>
    (have hi := congrFun ht i; simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply] at hi ⊢; linarith)

private lemma totalDegree_eq_of_associated {P Q : MvPolynomial (Fin 3) ℝ}
    (hPQ : Associated P Q) : P.totalDegree = Q.totalDegree := by
  obtain ⟨u, rfl⟩ := hPQ
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · have hu0 : (u : MvPolynomial (Fin 3) ℝ) ≠ 0 := u.ne_zero
    have hu_deg : (u : MvPolynomial (Fin 3) ℝ).totalDegree = 0 :=
      (isUnit_iff_totalDegree_eq_zero hu0).mp u.isUnit
    rw [totalDegree_mul_of_isDomain hP0 hu0, hu_deg, add_zero]

private lemma eval_eq_zero_iff_of_associated {P Q : MvPolynomial (Fin 3) ℝ}
    (hPQ : Associated P Q) (x : Fin 3 → ℝ) : eval x P = 0 ↔ eval x Q = 0 := by
  obtain ⟨u, rfl⟩ := hPQ
  have hu_ne : eval x (u : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    have := congrArg (eval x) u.mul_inv
    rw [map_mul, map_one] at this
    exact left_ne_zero_of_mul (this ▸ one_ne_zero)
  simp [map_mul, hu_ne]

private lemma exists_squarefree_factors_multiset (M : Multiset (MvPolynomial (Fin 3) ℝ))
    (hM : ∀ P ∈ M, Irreducible P) :
    ∃ Fs : Finset (MvPolynomial (Fin 3) ℝ),
      (∀ P ∈ Fs, Irreducible P ∧ 1 ≤ P.totalDegree) ∧
      (∀ P₁ ∈ Fs, ∀ P₂ ∈ Fs, P₁ ≠ P₂ → ¬ Associated P₁ P₂) ∧
      (∑ P ∈ Fs, P.totalDegree) ≤ M.prod.totalDegree ∧
      (∀ x : Fin 3 → ℝ, eval x M.prod = 0 ↔ ∃ P ∈ Fs, eval x P = 0) := by
  classical
  induction M using Multiset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, fun x ↦ by simp⟩
  | @cons P M ih =>
    have hP_irr : Irreducible P := hM P (Multiset.mem_cons_self _ _)
    obtain ⟨Fs, hFs_irr, hFs_na, hFs_deg, hFs_zero⟩ :=
      ih fun Q hQ ↦ hM Q (Multiset.mem_cons_of_mem hQ)
    have hMprod_ne : M.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
      (hM 0 (Multiset.mem_cons_of_mem h0)).ne_zero rfl
    have hP_deg : 1 ≤ P.totalDegree := by
      by_contra hlt
      exact hP_irr.not_isUnit ((isUnit_iff_totalDegree_eq_zero hP_irr.ne_zero).mpr (by omega))
    have hprod_deg : (P ::ₘ M).prod.totalDegree = P.totalDegree + M.prod.totalDegree := by
      rw [Multiset.prod_cons, totalDegree_mul_of_isDomain hP_irr.ne_zero hMprod_ne]
    by_cases hex : ∃ P' ∈ Fs, Associated P P'
    · obtain ⟨P', hP'_mem, hPP'⟩ := hex
      refine ⟨Fs, hFs_irr, hFs_na, hFs_deg.trans (hprod_deg ▸ Nat.le_add_left _ _), fun x ↦ ?_⟩
      rw [Multiset.prod_cons, map_mul, mul_eq_zero, hFs_zero x,
        eval_eq_zero_iff_of_associated hPP']
      exact ⟨fun h ↦ h.elim (fun hP' ↦ ⟨P', hP'_mem, hP'⟩) id,
        fun ⟨Q, hQ_mem, hQx⟩ ↦ Or.inr ⟨Q, hQ_mem, hQx⟩⟩
    · have hP_nmem : P ∉ Fs := fun hmem ↦ hex ⟨P, hmem, Associated.refl P⟩
      refine ⟨insert P Fs, fun Q hQ ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_, ?_, fun x ↦ ?_⟩
      · rcases Finset.mem_insert.mp hQ with rfl | hQm
        · exact ⟨hP_irr, hP_deg⟩
        · exact hFs_irr Q hQm
      · rcases Finset.mem_insert.mp hQ₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hQ₂ with rfl | h2
        · exact absurd rfl hne
        · exact fun ha ↦ hex ⟨Q₂, h2, ha⟩
        · exact fun ha ↦ hex ⟨Q₁, h1, ha.symm⟩
        · exact hFs_na Q₁ h1 Q₂ h2 hne
      · rw [Finset.sum_insert hP_nmem, hprod_deg]
        exact Nat.add_le_add_left hFs_deg _
      · rw [Multiset.prod_cons, map_mul, mul_eq_zero, hFs_zero x]
        simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Squarefree factorization of a nonzero real polynomial `Q ∈ ℝ[X₀, X₁, X₂]` into pairwise
non-associated irreducible factors with total degree sum bounded by `Q.totalDegree`. -/
theorem exists_squarefree_factors {Q : MvPolynomial (Fin 3) ℝ} (hQ : Q ≠ 0) :
    ∃ Fs : Finset (MvPolynomial (Fin 3) ℝ),
      (∀ P ∈ Fs, Irreducible P ∧ 1 ≤ P.totalDegree) ∧
      (∀ P₁ ∈ Fs, ∀ P₂ ∈ Fs, P₁ ≠ P₂ → ¬ Associated P₁ P₂) ∧
      (∑ P ∈ Fs, P.totalDegree) ≤ Q.totalDegree ∧
      (∀ x : Fin 3 → ℝ, eval x Q = 0 ↔ ∃ P ∈ Fs, eval x P = 0) := by
  let M := UniqueFactorizationMonoid.factors Q
  obtain ⟨Fs, hFs_irr, hFs_na, hFs_deg, hFs_zero⟩ := exists_squarefree_factors_multiset M
    fun P hP ↦ UniqueFactorizationMonoid.irreducible_of_factor P hP
  have hassoc : Associated M.prod Q := UniqueFactorizationMonoid.factors_prod hQ
  refine ⟨Fs, hFs_irr, hFs_na,
    hFs_deg.trans_eq (totalDegree_eq_of_associated hassoc), fun x ↦ ?_⟩
  rw [← eval_eq_zero_iff_of_associated hassoc x]
  exact hFs_zero x

/-! ### 2. Complex Bézout Line Bound -/

private noncomputable abbrev toℂ : ℝ →+* ℂ := algebraMap ℝ ℂ

private noncomputable def realEmbed (y : Fin 3 → ℝ) : Fin 3 → ℂ := fun i ↦ (y i : ℂ)

private lemma eval_realEmbed_map_ofReal (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    eval (realEmbed y) (P.map toℂ) = (eval y P : ℂ) :=
  (MvPolynomial.eval_map _ _ _).trans (MvPolynomial.hom_eval₂ P (RingHom.id ℝ) _ y).symm

private lemma totalDegree_map_ofReal (P : MvPolynomial (Fin 3) ℝ) :
    (P.map toℂ).totalDegree = P.totalDegree :=
  Finset.sup_congr (support_map_of_injective P toℂ.injective) fun _ _ ↦ rfl

private noncomputable def conjPoly (H : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  H.map (starRingEnd ℂ)

private lemma conjPoly_conjPoly (H : MvPolynomial (Fin 3) ℂ) : conjPoly (conjPoly H) = H := by
  ext s; simp [conjPoly, MvPolynomial.coeff_map]

private lemma irreducible_conjPoly {H : MvPolynomial (Fin 3) ℂ} (hH : Irreducible H) :
    Irreducible (conjPoly H) :=
  hH.map (MvPolynomial.mapEquiv (Fin 3)
    { toFun := starRingEnd ℂ, invFun := starRingEnd ℂ,
      left_inv := star_involutive, right_inv := star_involutive,
      map_mul' := map_mul _, map_add' := map_add _ })

private noncomputable def rePoly (H : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ H.support, MvPolynomial.monomial s (H.coeff s).re

private lemma coeff_rePoly (H : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (rePoly H).coeff s = (H.coeff s).re := by
  classical
  simp only [rePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ H.support <;> [simp [hs]; simp [hs, MvPolynomial.notMem_support_iff.mp hs]]

private lemma map_ofReal_rePoly_of_conjPoly_eq {H : MvPolynomial (Fin 3) ℂ}
    (hH : conjPoly H = H) : (rePoly H).map toℂ = H := by
  ext s; rw [MvPolynomial.coeff_map, coeff_rePoly, Complex.coe_algebraMap]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp <| by
    simpa [conjPoly, MvPolynomial.coeff_map] using
      congrArg (fun p : MvPolynomial _ ℂ ↦ p.coeff s) hH).symm

private lemma dvd_of_map_ofReal_dvd {Q P : MvPolynomial (Fin 3) ℝ}
    (h : Q.map toℂ ∣ P.map toℂ) : Q ∣ P := by
  obtain ⟨R, hR⟩ := h; refine ⟨rePoly R, ?_⟩; ext s
  have hre := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ (p.coeff s).re) hR
  rw [MvPolynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_re,
    MvPolynomial.coeff_mul, Complex.re_sum] at hre
  exact hre.trans <| (MvPolynomial.coeff_mul Q (rePoly R) s).symm ▸
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [MvPolynomial.coeff_map, Complex.coe_algebraMap, Complex.re_ofReal_mul, coeff_rePoly]

private lemma not_associated_conjPoly_of_reducible {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hnot : ¬ Irreducible (P.map toℂ)) {H : MvPolynomial (Fin 3) ℂ}
    (hH : Irreducible H) (hHP : H ∣ P.map toℂ) : ¬ Associated H (conjPoly H) := by
  rintro ⟨u, hu⟩
  obtain ⟨z, hz_eq⟩ : ∃ z : ℂ, (u : MvPolynomial (Fin 3) ℂ) = C z := ⟨_,
    totalDegree_eq_zero_iff_eq_C.mp ((isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)⟩
  have hconj : conjPoly H = C z * H := by rw [← hu, hz_eq, mul_comm]
  have hsz : star z * z = 1 := MvPolynomial.C_injective (Fin 3) ℂ <|
    mul_right_cancel₀ hH.ne_zero <| by
      rw [MvPolynomial.C_mul, mul_assoc, ← hconj,
        show C (star z) * conjPoly H = conjPoly (C z * H) by simp [conjPoly],
        ← hconj, conjPoly_conjPoly, map_one, one_mul]
  let w : ℂ := if z = -1 then Complex.I else 1 + z
  have hw : w ≠ 0 ∧ star w * z = w := by
    by_cases hz : z = -1
    · simp [w, hz, Complex.I_ne_zero]
    · exact ⟨fun h1 ↦ hz (eq_neg_of_add_eq_zero_right (by simpa [w, hz] using h1)), by
        simp only [w, hz, ↓reduceIte, star_add, star_one]; rw [add_mul, one_mul, hsz, add_comm]⟩
  let H' := C w * H
  have hQ_map : (rePoly H').map toℂ = H' := map_ofReal_rePoly_of_conjPoly_eq <| by
    simp only [H', conjPoly, map_mul, MvPolynomial.map_C, starRingEnd_apply]
    rw [show H.map (starRingEnd ℂ) = conjPoly H from rfl, hconj, ← mul_assoc, ← map_mul, hw.2]
  obtain ⟨U, hU⟩ := dvd_of_map_ofReal_dvd (Q := rePoly H') (P := P) <| by
    obtain ⟨R, hR⟩ := hHP; exact ⟨C w⁻¹ * R, by
      rw [hQ_map, hR]; dsimp [H']; rw [← mul_assoc, mul_right_comm _ H, ← map_mul,
        mul_inv_cancel₀ hw.1, map_one, one_mul]⟩
  rcases hP.isUnit_or_isUnit hU with hQu | hUu
  · exact hH.not_isUnit (isUnit_of_dvd_unit ⟨C w, mul_comm _ _⟩
      (by rw [show C w * H = H' from rfl, ← hQ_map]; exact hQu.map _))
  · have hm := congrArg (MvPolynomial.map toℂ) hU; rw [map_mul, hQ_map] at hm
    exact hnot (Associated.irreducible ⟨(((isUnit_iff_ne_zero.mpr hw.1).map C).mul
      (hUu.map (MvPolynomial.map toℂ))).unit, by rw [hm]; dsimp [H']; ring⟩ hH)

private lemma exists_conj_factorization_of_not_irreducible_complex {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 1 ≤ P.totalDegree) (hnot : ¬ Irreducible (P.map toℂ)) :
    ∃ (H : MvPolynomial (Fin 3) ℂ) (U : MvPolynomial (Fin 3) ℝ),
      Irreducible H ∧ ¬ H ∣ conjPoly H ∧ H ∣ P.map toℂ ∧ IsUnit U ∧
      P.map toℂ = H * conjPoly H * U.map toℂ := by
  let P_ℂ := P.map toℂ
  have hPℂ_ne : P_ℂ ≠ 0 :=
    fun h0 ↦ hP.ne_zero (MvPolynomial.map_injective _ toℂ.injective (by simpa [P_ℂ] using h0))
  obtain ⟨H, hH_irr, hHP⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu ↦ absurd
    (totalDegree_map_ofReal P ▸ (isUnit_iff_totalDegree_eq_zero hPℂ_ne).mp hu) (by omega)) hPℂ_ne
  have hnot_assoc := not_associated_conjPoly_of_reducible hP hnot hH_irr hHP
  have hH_not_dvd : ¬ H ∣ conjPoly H := fun ⟨V, hV⟩ ↦
    ((irreducible_conjPoly hH_irr).isUnit_or_isUnit hV).elim hH_irr.not_isUnit
      fun hVu ↦ hnot_assoc ⟨hVu.unit, hV.symm⟩
  have hprod_dvd_P : H * conjPoly H ∣ P_ℂ :=
    (hH_irr.dvd_or_isRelPrime.resolve_left hH_not_dvd).mul_dvd hHP <|
      (show P_ℂ = conjPoly P_ℂ by ext s; simp [P_ℂ, conjPoly, MvPolynomial.coeff_map]) ▸
        map_dvd (MvPolynomial.map (starRingEnd ℂ)) hHP
  have hQ₀_map : (rePoly (H * conjPoly H)).map toℂ = H * conjPoly H :=
    map_ofReal_rePoly_of_conjPoly_eq <| by
      rw [show conjPoly (H * conjPoly H) = conjPoly H * conjPoly (conjPoly H) from map_mul _ H _,
        conjPoly_conjPoly, mul_comm]
  obtain ⟨U, hU⟩ := dvd_of_map_ofReal_dvd (hQ₀_map ▸ hprod_dvd_P)
  have hU_unit : IsUnit U := (hP.isUnit_or_isUnit hU).resolve_left fun hu ↦ hH_irr.not_isUnit
    (isUnit_of_dvd_unit ⟨conjPoly H, rfl⟩ (hQ₀_map ▸ hu.map (MvPolynomial.map toℂ)))
  exact ⟨H, U, hH_irr, hH_not_dvd, hHP, hU_unit, by rw [hU, map_mul, hQ₀_map]⟩

private lemma exists_subset_of_isIrreducible_biUnion {X ι : Type*} [TopologicalSpace X]
    {Z : Set X} (hZ : IsIrreducible Z) {s : Finset ι} {F : ι → Set X}
    (hF : ∀ i ∈ s, IsClosed (F i)) (hsub : Z ⊆ ⋃ i ∈ s, F i) : ∃ i ∈ s, Z ⊆ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hZ.1; exact absurd (hsub hx) (by simp)
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at hsub
    by_cases hZa : Z ⊆ F a
    · exact ⟨a, Finset.mem_insert_self a s, hZa⟩
    · have hZs : Z ⊆ ⋃ i ∈ s, F i := by
        by_contra hnot
        obtain ⟨x, hxZ, hxa⟩ := Set.not_subset.mp hZa
        obtain ⟨y, hyZ, hys⟩ := Set.not_subset.mp hnot
        obtain ⟨z, hzZ, hza, hzs⟩ := hZ.2 _ _ (hF a (Finset.mem_insert_self a s)).isOpen_compl
          (s.finite_toSet.isClosed_biUnion fun i hi ↦
            hF i (Finset.mem_insert_of_mem hi)).isOpen_compl ⟨x, hxZ, hxa⟩ ⟨y, hyZ, hys⟩
        exact (hsub hzZ).elim hza hzs
      obtain ⟨i, hi, hZi⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) hZs
      exact ⟨i, Finset.mem_insert_of_mem hi, hZi⟩

private lemma complexLine_isClosed_and_isIrreducible (p v : Fin 3 → ℝ) (hv : v ≠ 0) :
    let L_ℂ : Set (Fin 3 → ℂ) :=
      {z : Fin 3 → ℂ | ∃ t : ℂ, z = fun i ↦ (p i : ℂ) + t * (v i : ℂ)}
    @IsClosed (Fin 3 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)) L_ℂ ∧
    @IsIrreducible (Fin 3 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)) L_ℂ := by
  intro L_ℂ
  let _ : TopologicalSpace (Fin 3 → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let f : Fin 2 → MvPolynomial (Fin 3) ℂ := fun m ↦
    C (v i₀ : ℂ) * (X (i₀.succAbove m) - C (p (i₀.succAbove m) : ℂ)) -
      C (v (i₀.succAbove m) : ℂ) * (X i₀ - C (p i₀ : ℂ))
  have hzero : L_ℂ = MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range f)) := by
    rw [MvPolynomial.zeroLocus_span]
    ext z; simp only [L_ℂ, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, MvPolynomial.aeval_eq_eval]
    constructor
    · rintro ⟨t, rfl⟩ m
      simp only [f, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        add_sub_cancel_left]
      ring
    · intro hz
      have hi₀ℂ : (v i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi₀
      refine ⟨(z i₀ - (p i₀ : ℂ)) / (v i₀ : ℂ), funext fun k ↦ ?_⟩
      rcases eq_or_ne k i₀ with rfl | hk_ne
      · rw [div_mul_cancel₀ _ hi₀ℂ, add_sub_cancel]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk_ne
        have hm := hz m
        simp only [f, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_eq_zero] at hm
        have hcross : (v i₀ : ℂ) * (z (i₀.succAbove m) - (p (i₀.succAbove m) : ℂ)) =
            (z i₀ - (p i₀ : ℂ)) * (v (i₀.succAbove m) : ℂ) := by
          linear_combination hm
        have hdiv : z (i₀.succAbove m) - (p (i₀.succAbove m) : ℂ) =
            (z i₀ - (p i₀ : ℂ)) / (v i₀ : ℂ) * (v (i₀.succAbove m) : ℂ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hi₀ℂ]; linear_combination hcross
        linear_combination hdiv
  refine ⟨hzero ▸ AlgebraicGeometry.isClosed_affineZariski_zeroLocus _, ?_⟩
  rw [AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {F G} hFG ↦ ?_⟩
  · have h1 : (1 : MvPolynomial (Fin 3) ℂ) ∈ MvPolynomial.vanishingIdeal ℂ L_ℂ :=
      htop ▸ Submodule.mem_top
    simpa using h1 (realEmbed p) ⟨0, funext fun i ↦ by simp [realEmbed]⟩
  · have heval_line (H : MvPolynomial (Fin 3) ℂ) :
        H ∈ MvPolynomial.vanishingIdeal ℂ L_ℂ ↔
          lineEvalPoly (realEmbed p) (realEmbed v) H = 0 := by
      constructor
      · intro hH
        refine Polynomial.funext fun t ↦ ?_
        rw [Polynomial.eval_zero, eval_lineEvalPoly]
        have hmem : (fun i ↦ realEmbed p i + t * realEmbed v i) ∈ L_ℂ := ⟨t, rfl⟩
        simpa [MvPolynomial.aeval_eq_eval] using hH _ hmem
      · intro h0 z hz
        obtain ⟨t, rfl⟩ := hz
        rw [MvPolynomial.aeval_eq_eval]
        change eval (fun i ↦ realEmbed p i + t * realEmbed v i) H = 0
        rw [← eval_lineEvalPoly, h0, Polynomial.eval_zero]
    rw [heval_line, lineEvalPoly_mul, mul_eq_zero] at hFG
    exact hFG.imp (heval_line F).mpr (heval_line G).mpr

private lemma complexLine_subset_of_real_eval {p v : Fin 3 → ℝ}
    (F : MvPolynomial (Fin 3) ℂ)
    (hF : ∀ t : ℝ, eval (realEmbed (fun i ↦ p i + t * v i)) F = 0) (t : ℂ) :
    eval (fun i ↦ (p i : ℂ) + t * (v i : ℂ)) F = 0 := by
  let q := lineEvalPoly (realEmbed p) (realEmbed v) F
  have hroots : Set.Infinite {z : ℂ | q.eval z = 0} := by
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro z ⟨r, rfl⟩; change q.eval (r : ℂ) = 0; dsimp [q]; rw [eval_lineEvalPoly]
    have hfun : (fun i ↦ realEmbed p i + (r : ℂ) * realEmbed v i) =
        realEmbed (fun i ↦ p i + r * v i) := by
      ext i; simp [realEmbed, Complex.ofReal_add, Complex.ofReal_mul]
    change eval (fun i ↦ realEmbed p i + (r : ℂ) * realEmbed v i) F = 0
    rw [hfun]; exact hF r
  have hq0 : q = 0 := by
    by_contra hne
    exact hroots (Set.Finite.subset (q.roots.toFinset.finite_toSet) fun z hz ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz))
  change eval (fun i ↦ realEmbed p i + t * realEmbed v i) F = 0
  rw [← eval_lineEvalPoly, show lineEvalPoly (realEmbed p) (realEmbed v) F = 0 from hq0,
    Polynomial.eval_zero]

private noncomputable def univIrrClosed {X : Type*} [TopologicalSpace X]
    (s : TopologicalSpace.IrreducibleCloseds X) :
    TopologicalSpace.IrreducibleCloseds {x : X // x ∈ (Set.univ : Set X)} where
  carrier := Subtype.val ⁻¹' (s : Set X)
  isIrreducible' := by
    let h := Homeomorph.Set.univ X
    have himg : (Subtype.val ⁻¹' (s : Set X)) = h.symm '' (s : Set X) := by
      ext ⟨x, hx⟩
      refine ⟨fun hxs ↦ ⟨x, hxs, rfl⟩, ?_⟩
      rintro ⟨y, hys, hy⟩
      obtain rfl : y = x := congrArg Subtype.val hy
      exact hys
    rw [himg]
    exact s.isIrreducible.image h.symm h.symm.continuous.continuousOn
  isClosed' := s.isClosed.preimage continuous_subtype_val

private lemma univIrrClosed_lt {X : Type*} [TopologicalSpace X]
    {s₁ s₂ : TopologicalSpace.IrreducibleCloseds X} (hlt : s₁ < s₂) :
    univIrrClosed s₁ < univIrrClosed s₂ := by
  refine lt_of_le_of_ne (fun _ hx ↦ hlt.le hx) fun heq ↦ hlt.ne ?_
  ext x
  have := congrArg (fun u : TopologicalSpace.IrreducibleCloseds
      {x : X // x ∈ (Set.univ : Set X)} ↦
      (⟨x, Set.mem_univ x⟩ : {x : X // x ∈ (Set.univ : Set X)}) ∈
        (u : Set {x : X // x ∈ (Set.univ : Set X)})) heq
  simpa [univIrrClosed] using this

private lemma ncard_commonLines_complex_le {A B : MvPolynomial (Fin 3) ℂ}
    (hA : Irreducible A) (hAB : ¬ A ∣ B) :
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ) | Module.finrank ℝ ℓ.direction = 1 ∧
      ∀ y ∈ ℓ, eval (realEmbed y) A = 0 ∧ eval (realEmbed y) B = 0}.Finite ∧
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ) | Module.finrank ℝ ℓ.direction = 1 ∧
      ∀ y ∈ ℓ, eval (realEmbed y) A = 0 ∧ eval (realEmbed y) B = 0}.ncard ≤
      A.totalDegree * B.totalDegree := by
  classical
  let Lset : Set (AffineSubspace ℝ (Fin 3 → ℝ)) :=
    {ℓ | Module.finrank ℝ ℓ.direction = 1 ∧
      ∀ y ∈ ℓ, eval (realEmbed y) A = 0 ∧ eval (realEmbed y) B = 0}
  have hB_ne : B ≠ 0 := fun h ↦ hAB (h ▸ dvd_zero A)
  let f : Fin 2 → MvPolynomial (Fin 3) ℂ := ![A, B]
  have hf_ne : ∀ i, f i ≠ 0 := fun i ↦ by fin_cases i <;> [exact hA.ne_zero; exact hB_ne]
  obtain ⟨hfin, hcomp, _, _, hcard⟩ := AlgebraicGeometry.affineBezout f hf_ne
  let V : Set (Fin 3 → ℂ) := MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range f))
  have hV_var : AlgebraicGeometry.IsAffineVariety ℂ V :=
    (AlgebraicGeometry.isAffineVariety_def V).mpr
      (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _)
  have hV_cov : V = ⋃ W ∈ hfin.toFinset, W := by
    simpa using (AlgebraicGeometry.finite_affineZariskiIrreducibleComponents_of_isAffineVariety
      hV_var).2.2
  let V_A : Set (Fin 3 → ℂ) := MvPolynomial.zeroLocus ℂ (Ideal.span {A})
  have hA_prime : Prime A := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA
  have hSpanA_prime : (Ideal.span ({A} : Set (MvPolynomial (Fin 3) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime hA.ne_zero).mpr hA_prime
  have hvanA : MvPolynomial.vanishingIdeal ℂ V_A = Ideal.span {A} :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  have hVA_irr : @IsIrreducible (Fin 3 → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)) V_A :=
    AlgebraicGeometry.isIrreducible_affineZariski_of_zeroLocus_isPrime hSpanA_prime hvanA
  have hVA_cl : @IsClosed (Fin 3 → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)) V_A :=
    AlgebraicGeometry.isClosed_affineZariski_zeroLocus _
  have hV_sub_VA : V ⊆ V_A := fun z hz ↦ by
    dsimp only [V, V_A] at hz ⊢
    rw [MvPolynomial.zeroLocus_span] at hz ⊢
    intro g hg; rw [Set.mem_singleton_iff] at hg; rw [hg]
    exact hz _ (Set.mem_range_self 0)
  let _ : TopologicalSpace (Fin 3 → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)
  have _ : T1Space (Fin 3 → ℂ) := AlgebraicGeometry.t1Space_affineZariski
  have h_line_comp : ∀ ℓ ∈ Lset, ∃ W ∈ hfin.toFinset,
      (∀ y : Fin 3 → ℝ, y ∈ ℓ ↔ realEmbed y ∈ W) := by
    intro ℓ hℓ
    obtain ⟨p, v, _, _, hv_ne, hline⟩ := exists_point_dir_finrank_one hℓ.1
    let L_ℂ : Set (Fin 3 → ℂ) :=
      {z : Fin 3 → ℂ | ∃ t : ℂ, z = fun i ↦ (p i : ℂ) + t * (v i : ℂ)}
    obtain ⟨hL_cl, hL_irr⟩ := complexLine_isClosed_and_isIrreducible p v hv_ne
    have hL_sub_V : L_ℂ ⊆ V := by
      rintro z ⟨t, rfl⟩
      dsimp only [V]
      rw [MvPolynomial.zeroLocus_span]
      rintro g ⟨i, rfl⟩; rw [MvPolynomial.aeval_eq_eval]
      fin_cases i
      · exact complexLine_subset_of_real_eval A (fun s ↦ (hℓ.2 _ ((hline _).mpr ⟨s, rfl⟩)).1) t
      · exact complexLine_subset_of_real_eval B (fun s ↦ (hℓ.2 _ ((hline _).mpr ⟨s, rfl⟩)).2) t
    obtain ⟨W, hW_mem, hLW⟩ := exists_subset_of_isIrreducible_biUnion hL_irr
      (fun W hW ↦ (AlgebraicGeometry.isAffineVariety_def W).mp
        (hcomp W (hfin.mem_toFinset.mp hW)).1) (hV_cov ▸ hL_sub_V)
    have hW_mem' := hfin.mem_toFinset.mp hW_mem
    have hW_prop := hcomp W hW_mem'
    have hW_sub_V : W ⊆ V :=
      (AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff.mp hW_mem').1.1
    have hW_sub_VA : W ⊆ V_A := hW_sub_V.trans hV_sub_VA
    have hW_ne_VA : W ≠ V_A := fun heq ↦ hAB <| by
      have hB_mem : B ∈ MvPolynomial.vanishingIdeal ℂ V_A := fun x hx ↦ by
        have hxV : x ∈ V := hW_sub_V (heq ▸ hx)
        dsimp only [V] at hxV
        rw [MvPolynomial.zeroLocus_span] at hxV
        exact hxV B ⟨1, rfl⟩
      rwa [hvanA, Ideal.mem_span_singleton] at hB_mem
    have hLW_eq : L_ℂ = W := by
      refine Set.Subset.antisymm hLW (fun z hz ↦ by_contra fun hz_not ↦ ?_)
      have hVA_ne_univ : V_A ≠ Set.univ := fun heq ↦ hA.not_isUnit <| by
        have hA_van : A ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin 3 → ℂ)) :=
          heq ▸ (MvPolynomial.le_vanishingIdeal_zeroLocus (Ideal.span {A})
            (Ideal.mem_span_singleton_self A))
        rw [MvPolynomial.vanishingIdeal_univ] at hA_van
        exact absurd (Ideal.mem_bot.mp hA_van) hA.ne_zero
      let s0 : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) :=
        ⟨{realEmbed p}, isIrreducible_singleton, isClosed_singleton⟩
      let s1 : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) := ⟨L_ℂ, hL_irr, hL_cl⟩
      let s2 : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) :=
        ⟨W, hW_prop.2, (AlgebraicGeometry.isAffineVariety_def W).mp hW_prop.1⟩
      let s3 : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) := ⟨V_A, hVA_irr, hVA_cl⟩
      let s4 : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) :=
        ⟨Set.univ, AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mpr
          (by rw [MvPolynomial.vanishingIdeal_univ]; exact Ideal.isPrime_bot),
          isClosed_univ⟩
      have h01 : s0 < s1 := lt_of_le_of_ne
        (Set.singleton_subset_iff.mpr ⟨0, funext fun i ↦ by simp [realEmbed]⟩) fun heq ↦ by
          have h1 : (fun i ↦ (p i : ℂ) + (v i : ℂ)) ∈ (s1 : Set (Fin 3 → ℂ)) :=
            ⟨1, funext fun i ↦ by simp⟩
          rw [← heq] at h1
          exact hv_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp <| by
            simpa [realEmbed] using congrFun (Set.mem_singleton_iff.mp h1) i)
      have h12 : s1 < s2 := lt_of_le_of_ne hLW fun heq ↦
        hz_not ((congrArg (fun u : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) ↦
          z ∈ (u : Set (Fin 3 → ℂ))) heq).mpr hz)
      have h23 : s2 < s3 := lt_of_le_of_ne hW_sub_VA fun heq ↦
        hW_ne_VA (congrArg (fun u : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) ↦
          (u : Set (Fin 3 → ℂ))) heq)
      have h34 : s3 < s4 := lt_of_le_of_ne (Set.subset_univ _) fun heq ↦
        hVA_ne_univ (congrArg (fun u : TopologicalSpace.IrreducibleCloseds (Fin 3 → ℂ) ↦
          (u : Set (Fin 3 → ℂ))) heq)
      let l : LTSeries
          (TopologicalSpace.IrreducibleCloseds
            {x : Fin 3 → ℂ // x ∈ (Set.univ : Set (Fin 3 → ℂ))}) :=
        ⟨4, ![univIrrClosed s0, univIrrClosed s1, univIrrClosed s2,
          univIrrClosed s3, univIrrClosed s4], fun i ↦ by
          fin_cases i <;>
            [exact univIrrClosed_lt h01; exact univIrrClosed_lt h12;
             exact univIrrClosed_lt h23; exact univIrrClosed_lt h34]⟩
      have hkr := Order.LTSeries.length_le_krullDim l
      change (4 : WithBot ℕ∞) ≤
        @topologicalKrullDim {x : Fin 3 → ℂ // x ∈ (Set.univ : Set (Fin 3 → ℂ))} _ at hkr
      rw [AlgebraicGeometry.topologicalKrullDim_subspace_eq_varietyDim
        ((AlgebraicGeometry.isAffineVariety_def Set.univ).mpr isClosed_univ) Set.univ_nonempty,
        AlgebraicGeometry.varietyDim_univ] at hkr
      norm_num at hkr
    refine ⟨W, hW_mem, fun y ↦ ?_⟩
    rw [← hLW_eq, hline y]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨(t : ℂ), funext fun i ↦ by simp [realEmbed]⟩
    · rintro ⟨t, ht⟩
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      have hti : (t : ℂ) = ((y i₀ - p i₀) / v i₀ : ℝ) := by
        have := congrFun ht i₀
        simp only [realEmbed] at this
        have hi₀ℂ : (v i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi₀
        rw [Complex.ofReal_div, Complex.ofReal_sub]
        field_simp [hi₀ℂ]
        linear_combination -this
      refine ⟨(y i₀ - p i₀) / v i₀, funext fun i ↦ ?_⟩
      have hci := congrFun ht i
      rw [hti] at hci
      exact Complex.ofReal_injective (by simpa [realEmbed] using hci)
  choose W_of hW_mem hW_eq using h_line_comp
  let g : Lset → hfin.toFinset := fun ℓ ↦ ⟨W_of ℓ.1 ℓ.2, hW_mem ℓ.1 ℓ.2⟩
  have hg_inj : Function.Injective g := fun ℓ₁ ℓ₂ h ↦ Subtype.ext (AffineSubspace.ext fun y ↦ by
    have hw : W_of ℓ₁.1 ℓ₁.2 = W_of ℓ₂.1 ℓ₂.2 := congrArg Subtype.val h
    exact (hW_eq ℓ₁.1 ℓ₁.2 y).trans (by rw [hw, ← hW_eq ℓ₂.1 ℓ₂.2 y]))
  have : Finite Lset := Finite.of_injective g hg_inj
  refine ⟨Set.finite_coe_iff.mp this, ?_⟩
  rw [Set.ncard_def]
  refine (Nat.card_le_card_of_injective g hg_inj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hcard.trans (by simp [f, Fin.prod_univ_two])

/-- Real affine-line Bézout bound: if `P : MvPolynomial (Fin 3) ℝ` is irreducible (`1 ≤ deg P`)
and `¬ (P ∣ G)`, then at most `max (P.totalDegree * G.totalDegree) (P.totalDegree ^ 2)` lines of
`linesInZeroLocus P` lie in `{y | eval y G = 0}`. -/
theorem ncard_linesInZeroLocus_inter_real_le {P G : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 1 ≤ P.totalDegree) (hndvd : ¬ (P ∣ G)) :
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y G = 0}}.Finite ∧
    {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y G = 0}}.ncard ≤
      max (P.totalDegree * G.totalDegree) (P.totalDegree ^ 2) := by
  by_cases hPc : Irreducible (P.map toℂ)
  · have hndvd_c : ¬ (P.map toℂ ∣ G.map toℂ) := fun h ↦ hndvd (dvd_of_map_ofReal_dvd h)
    obtain ⟨hfin, hcard⟩ := ncard_commonLines_complex_le hPc hndvd_c
    have hsub : {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y G = 0}} ⊆
        {ℓ : AffineSubspace ℝ (Fin 3 → ℝ) | Module.finrank ℝ ℓ.direction = 1 ∧
          ∀ y ∈ ℓ, eval (realEmbed y) (P.map toℂ) = 0 ∧
            eval (realEmbed y) (G.map toℂ) = 0} := by
      intro ℓ ⟨hℓ, hℓG⟩
      have hℓm := (mem_linesInZeroLocus_iff P ℓ).mp hℓ
      exact ⟨hℓm.1, fun y hy ↦
        ⟨by rw [eval_realEmbed_map_ofReal, hℓm.2 hy, Complex.ofReal_zero],
         by rw [eval_realEmbed_map_ofReal, hℓG hy, Complex.ofReal_zero]⟩⟩
    refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans ?_)⟩
    rw [totalDegree_map_ofReal, totalDegree_map_ofReal]
    exact le_max_left _ _
  · obtain ⟨H, U, hH_irr, hH_not_dvd, hHP, hU_unit, hP_fact⟩ :=
      exists_conj_factorization_of_not_irreducible_complex hP hdeg hPc
    obtain ⟨hfin, hcard⟩ := ncard_commonLines_complex_le hH_irr hH_not_dvd
    have hsub : {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y G = 0}} ⊆
        {ℓ : AffineSubspace ℝ (Fin 3 → ℝ) | Module.finrank ℝ ℓ.direction = 1 ∧
          ∀ y ∈ ℓ, eval (realEmbed y) H = 0 ∧ eval (realEmbed y) (conjPoly H) = 0} := by
      intro ℓ ⟨hℓ, _⟩
      have hℓm := (mem_linesInZeroLocus_iff P ℓ).mp hℓ
      refine ⟨hℓm.1, fun y hy ↦ ?_⟩
      have hev_c : eval (realEmbed y) (conjPoly H) = star (eval (realEmbed y) H) := by
        rw [conjPoly, MvPolynomial.eval_map]
        exact ((MvPolynomial.hom_eval₂ H (RingHom.id ℂ) (starRingEnd ℂ) (realEmbed y)).trans
          (congrArg (fun g ↦ MvPolynomial.eval₂ (starRingEnd ℂ) g H)
            (funext fun _ ↦ by simp [realEmbed]))).symm
      have h0 := congrArg (eval (realEmbed y)) hP_fact
      rw [eval_realEmbed_map_ofReal, hℓm.2 hy, Complex.ofReal_zero, map_mul, map_mul] at h0
      have hz := (mul_eq_zero.mp h0.symm).resolve_right
        ((hU_unit.map (MvPolynomial.map toℂ)).map (eval (realEmbed y))).ne_zero
      rw [hev_c] at hz
      have hH0 : eval (realEmbed y) H = 0 := by simpa using hz
      exact ⟨hH0, by rw [hev_c, hH0, star_zero]⟩
    have hdeg_conj : (conjPoly H).totalDegree = H.totalDegree :=
      Finset.sup_congr (support_map_of_injective H (starRingEnd ℂ).injective) fun _ _ ↦ rfl
    have hH_deg : H.totalDegree ≤ P.totalDegree := by
      obtain ⟨W, hW⟩ := hHP
      have hPℂ_ne : P.map toℂ ≠ 0 :=
        fun h0 ↦ hP.ne_zero (MvPolynomial.map_injective _ toℂ.injective (by simpa using h0))
      have ht := totalDegree_mul_of_isDomain hH_irr.ne_zero (right_ne_zero_of_mul (hW ▸ hPℂ_ne))
      rw [← hW, totalDegree_map_ofReal] at ht; omega
    refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans ?_)⟩
    rw [hdeg_conj]
    exact (Nat.mul_le_mul hH_deg hH_deg).trans (by rw [sq]; exact le_max_right _ _)

/-! ### 3. Singular-Locus Bound `|L_sing| ≤ D²` -/

private lemma exists_pderiv_ne_zero_of_one_le_deg {P : MvPolynomial (Fin 3) ℝ}
    (hdeg : 1 ≤ P.totalDegree) : ∃ i : Fin 3, pderiv i P ≠ 0 := by
  classical
  by_contra! hzero
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hdeg; omega
  have hsup_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨s, hs, hdeg_eq⟩ := Finset.exists_mem_eq_sup P.support hsup_ne
    (fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ k ↦ k)
  change P.totalDegree = s.sum fun _ k ↦ k at hdeg_eq
  have hsum_pos : 0 < ∑ i : Fin 3, s i :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa [Finsupp.sum_fintype] using hdeg.trans_eq hdeg_eq)
  obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  have hi_pos : 0 < s i := Nat.pos_of_ne_zero hi_ne
  let d : Fin 3 →₀ ℕ := s - Finsupp.single i 1
  have hds : d + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi_pos)
  have hcoeff := congrArg (fun q : MvPolynomial (Fin 3) ℝ ↦ q.coeff d) (hzero i)
  rw [MvPolynomial.coeff_pderiv, hds] at hcoeff
  have hzero_coeff : (0 : MvPolynomial (Fin 3) ℝ).coeff d = 0 := by simp
  have hdi : (d i : ℝ) + 1 = (s i : ℝ) := by
    have hsi := DFunLike.congr_fun hds i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hsi
    exact_mod_cast hsi
  rw [hdi, hzero_coeff] at hcoeff
  have hs0 : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi_pos)
  have hp0 : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  exact mul_ne_zero hp0 hs0 hcoeff

private lemma dvd_finset_prod_of_prime {α β : Type*} [CommRing α]
    {p : α} (hp : Prime p) {s : Finset β} {f : β → α}
    (hdvd : p ∣ ∏ b ∈ s, f b) : ∃ b ∈ s, p ∣ f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨b, hb, hpb⟩ := ih hps
      exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

private lemma exists_factor_subset_of_line_subset_zeroLocus
    {Fs : Finset (MvPolynomial (Fin 3) ℝ)} {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ : Module.finrank ℝ ℓ.direction = 1)
    (hsub : (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y (∏ P ∈ Fs, P) = 0}) :
    ∃ P ∈ Fs, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y P = 0} := by
  classical
  obtain ⟨x, v, _, _, _, hline⟩ := exists_point_dir_finrank_one hℓ
  have hprod0 : ∏ P ∈ Fs, lineEvalPoly x v P = 0 := by
    by_contra hne
    have hfin : ((∏ P ∈ Fs, lineEvalPoly x v P).roots.toFinset : Set ℝ).Finite :=
      Finset.finite_toSet _
    have hinf : Set.Infinite {t : ℝ | (∏ P ∈ Fs, lineEvalPoly x v P).eval t = 0} := by
      refine Set.infinite_univ.mono fun t _ ↦ ?_
      change (∏ P ∈ Fs, lineEvalPoly x v P).eval t = 0
      rw [Polynomial.eval_prod]
      have hmem := hsub ((hline _).mpr ⟨t, rfl⟩)
      simp only [Set.mem_ofPred_eq, map_prod] at hmem
      refine Finset.prod_eq_zero_iff.mpr ?_
      obtain ⟨P, hP, hPt⟩ := Finset.prod_eq_zero_iff.mp hmem
      exact ⟨P, hP, by rw [eval_lineEvalPoly]; exact hPt⟩
    exact hinf (hfin.subset fun t ht ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ht))
  obtain ⟨P, hP, hP0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  refine ⟨P, hP, fun y hy ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (hline y).mp hy
  change eval (fun i ↦ x i + t * v i) P = 0
  rw [← eval_lineEvalPoly, hP0, Polynomial.eval_zero]

/-- **Squarefree decomposition and singular-locus line bound**: for any nonzero `Q : ℝ[X₀, X₁, X₂]`
of degree at most `D` and finite family `L` of affine lines, there exists a finite set `Fs` of
pairwise non-associated irreducible polynomials with `Q_sf = ∏ P ∈ Fs, P` having the same real zero
locus as `Q`, degree at most `D`, unique smooth factor containment, factor containment for lines in
`Z(Q_sf)`, and at most `D²` lines of `L` inside the singular locus of `Q_sf`. -/
theorem squarefree_decomposition_and_singular_lines_le {D : ℕ}
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    ∃ Fs : Finset (MvPolynomial (Fin 3) ℝ),
      let Q_sf := ∏ P ∈ Fs, P
      (∀ P ∈ Fs, Irreducible P ∧ 1 ≤ P.totalDegree) ∧
      (∀ P₁ ∈ Fs, ∀ P₂ ∈ Fs, P₁ ≠ P₂ → ¬ Associated P₁ P₂) ∧
      Q_sf ≠ 0 ∧ Q_sf.totalDegree ≤ D ∧ (∑ P ∈ Fs, P.totalDegree) ≤ D ∧
      (∀ x : Fin 3 → ℝ, eval x Q = 0 ↔ eval x Q_sf = 0) ∧
      (∀ x : Fin 3 → ℝ, eval x Q_sf = 0 ↔ ∃ P ∈ Fs, eval x P = 0) ∧
      (∀ x : Fin 3 → ℝ, eval x Q_sf = 0 → (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) →
        ∃! P ∈ Fs, eval x P = 0 ∧ (∃ i : Fin 3, eval x (pderiv i P) ≠ 0)) ∧
      (∀ ℓ : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ ℓ.direction = 1 →
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0} →
        ∃ P ∈ Fs, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}) ∧
      (let _ := Classical.decPred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}
       (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆
            {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}).card ≤ D ^ 2) := by
  classical
  obtain ⟨Fs, hFs_irr, hFs_na, hFs_deg, hFs_zero⟩ := exists_squarefree_factors hQ_ne
  let Q_sf := ∏ P ∈ Fs, P
  have hQsf_ne : Q_sf ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hFs_irr P hP).1.ne_zero
  have hdeg_sum : (∑ P ∈ Fs, P.totalDegree) ≤ D := hFs_deg.trans hQ_deg
  have hQsf_deg : Q_sf.totalDegree ≤ D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans hdeg_sum
  have hzero_sf (x : Fin 3 → ℝ) : eval x Q_sf = 0 ↔ ∃ P ∈ Fs, eval x P = 0 := by
    simp only [Q_sf, map_prod, Finset.prod_eq_zero_iff]
  have hzero_eq (x : Fin 3 → ℝ) : eval x Q = 0 ↔ eval x Q_sf = 0 :=
    (hFs_zero x).trans (hzero_sf x).symm
  have hsmooth : ∀ x : Fin 3 → ℝ, eval x Q_sf = 0 →
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) →
      ∃! P ∈ Fs, eval x P = 0 ∧ (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) := by
    intro x hxQ ⟨i₀, hi₀⟩
    obtain ⟨P, hP_mem, hxP⟩ := (hzero_sf x).mp hxQ
    have hprod_P : Q_sf = P * ∏ P' ∈ Fs.erase P, P' :=
      (Finset.mul_prod_erase Fs id hP_mem).symm
    have hpderiv_eq : pderiv i₀ Q_sf =
        pderiv i₀ P * (∏ P' ∈ Fs.erase P, P') + P * pderiv i₀ (∏ P' ∈ Fs.erase P, P') := by
      rw [hprod_P, MvPolynomial.pderiv_mul]
    have hx_deriv_P : eval x (pderiv i₀ P) ≠ 0 := by
      intro h0
      apply hi₀
      rw [hpderiv_eq, map_add, map_mul, map_mul, h0, hxP, zero_mul, zero_mul, add_zero]
    refine ⟨P, ⟨hP_mem, hxP, i₀, hx_deriv_P⟩, fun P' ⟨hP'_mem, hxP', _⟩ ↦ ?_⟩
    by_contra hne
    have hprod2 : Q_sf = P * (P' * ∏ P'' ∈ (Fs.erase P).erase P', P'') :=
      hprod_P.trans (congrArg (P * ·)
        (Finset.mul_prod_erase (Fs.erase P) id (Finset.mem_erase.mpr ⟨hne, hP'_mem⟩)).symm)
    have hderiv0 : eval x (pderiv i₀ Q_sf) = 0 := by
      rw [hprod2, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      simp only [map_add, map_mul, hxP, hxP', zero_mul, mul_zero, add_zero]
    exact hi₀ hderiv0
  refine ⟨Fs, hFs_irr, hFs_na, hQsf_ne, hQsf_deg, hdeg_sum, hzero_eq, hzero_sf, hsmooth,
    fun ℓ hℓ hsub ↦ exists_factor_subset_of_line_subset_zeroLocus hℓ hsub, ?_⟩
  let L_sing := L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}
  have hL_sing_cov : L_sing ⊆ Fs.biUnion fun P ↦
      L_sing.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} := by
    intro ℓ hℓ
    obtain ⟨hℓL, hℓ_sub⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨P, hP_mem, hℓP⟩ := exists_factor_subset_of_line_subset_zeroLocus (hL ℓ hℓL)
      (fun y hy ↦ (hℓ_sub hy).1)
    exact Finset.mem_biUnion.mpr ⟨P, hP_mem, Finset.mem_filter.mpr ⟨hℓ, hℓP⟩⟩
  have hP_card : ∀ P ∈ Fs,
      (L_sing.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}).card ≤ P.totalDegree * D := by
    intro P hP_mem
    obtain ⟨hP_irr, hP_deg⟩ := hFs_irr P hP_mem
    obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_one_le_deg hP_deg
    let R_P := ∏ P' ∈ Fs.erase P, P'
    let G_P := pderiv i₀ P * R_P
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
    have hndvd_deriv : ¬ P ∣ pderiv i₀ P := fun ⟨W, hW⟩ ↦ by
      have hW_ne : W ≠ 0 := right_ne_zero_of_mul (hW ▸ hi₀)
      have ht := totalDegree_mul_of_isDomain hP_irr.ne_zero hW_ne
      have hlt : (pderiv i₀ P).totalDegree < P.totalDegree :=
        (totalDegree_pderiv_le i₀ P).trans_lt (by omega)
      rw [hW, ht] at hlt; omega
    have hndvd_R : ¬ P ∣ R_P := fun hdvd ↦ by
      obtain ⟨P', hP'_mem, hPP'⟩ := dvd_finset_prod_of_prime hP_prime hdvd
      obtain ⟨hne, hP'_Fs⟩ := Finset.mem_erase.mp hP'_mem
      obtain ⟨hP'_irr, _⟩ := hFs_irr P' hP'_Fs
      obtain ⟨u, hu⟩ := hPP'
      rcases hP'_irr.isUnit_or_isUnit hu with hPu | huu
      · exact hP_irr.not_isUnit hPu
      · exact hFs_na P hP_mem P' hP'_Fs hne.symm ⟨huu.unit, hu.symm⟩
    have hndvd_G : ¬ P ∣ G_P := fun hPG ↦
      (hP_prime.dvd_or_dvd hPG).elim hndvd_deriv hndvd_R
    have hG_deg : G_P.totalDegree ≤ D := by
      have h1 : (pderiv i₀ P).totalDegree ≤ P.totalDegree :=
        (totalDegree_pderiv_le i₀ P).trans (Nat.sub_le _ _)
      have h2 : R_P.totalDegree ≤ ∑ P' ∈ Fs.erase P, P'.totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      have hsum_eq : P.totalDegree + ∑ P' ∈ Fs.erase P, P'.totalDegree =
          ∑ P' ∈ Fs, P'.totalDegree := Finset.add_sum_erase Fs (fun Q ↦ Q.totalDegree) hP_mem
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    obtain ⟨hfin, hnc⟩ := ncard_linesInZeroLocus_inter_real_le hP_irr hP_deg hndvd_G
    let S_P := L_sing.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}
    have hsub_S : (S_P : Set (AffineSubspace ℝ (Fin 3 → ℝ))) ⊆
        {ℓ ∈ linesInZeroLocus P | (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y G_P = 0}} := by
      intro ℓ hℓ
      obtain ⟨hℓ_sing, hℓP⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hℓ)
      obtain ⟨hℓL, hℓ_sub⟩ := Finset.mem_filter.mp hℓ_sing
      refine ⟨(mem_linesInZeroLocus_iff P ℓ).mpr ⟨hL ℓ hℓL, hℓP⟩, fun y hy ↦ ?_⟩
      have hderiv0 := (hℓ_sub hy).2 i₀
      have hprod_P : Q_sf = P * R_P := (Finset.mul_prod_erase Fs id hP_mem).symm
      have hpderiv_eq : pderiv i₀ Q_sf = pderiv i₀ P * R_P + P * pderiv i₀ R_P := by
        rw [hprod_P, MvPolynomial.pderiv_mul]
      have hyP : eval y P = 0 := hℓP hy
      simp only [hpderiv_eq, map_add, map_mul, hyP, zero_mul, add_zero] at hderiv0
      dsimp only [Set.mem_ofPred_eq, G_P]; rw [map_mul]; exact hderiv0
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard hsub_S hfin).trans (hnc.trans (max_le ?_ ?_))
    · exact Nat.mul_le_mul_left _ hG_deg
    · have hPD : P.totalDegree ≤ D :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP_mem).trans hdeg_sum
      rw [sq]; exact Nat.mul_le_mul_left _ hPD
  calc L_sing.card
      ≤ (Fs.biUnion fun P ↦ L_sing.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}).card := Finset.card_le_card hL_sing_cov
    _ ≤ ∑ P ∈ Fs, (L_sing.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}).card := Finset.card_biUnion_le
    _ ≤ ∑ P ∈ Fs, P.totalDegree * D := Finset.sum_le_sum hP_card
    _ = (∑ P ∈ Fs, P.totalDegree) * D := (Finset.sum_mul _ _ _).symm
    _ ≤ D * D := Nat.mul_le_mul_right D hdeg_sum
    _ = D ^ 2 := (sq D).symm

/-! ### 4. Line Intersections, Partition Cell Hitting, and Degree-1 Planes -/

private lemma natDegree_lineEvalPoly_le {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (Q : MvPolynomial (Fin 3) R) : (lineEvalPoly x v Q).natDegree ≤ Q.totalDegree := by
  rw [lineEvalPoly_def]
  simpa [MvPolynomial.coe_eval₂Hom] using
    MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le Q (RingHom.id R) x v

/-- If a line `ℓ ⊆ ℝ³` is not contained in `{y | eval y Q = 0}`, then `ℓ ∩ {y | eval y Q = 0}`
is finite of cardinality at most `Q.totalDegree`. -/
theorem ncard_line_inter_zeroLocus_le {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {Q : MvPolynomial (Fin 3) ℝ}
    (hnot : ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0})) :
    ((ℓ : Set (Fin 3 → ℝ)) ∩ {y : Fin 3 → ℝ | eval y Q = 0}).Finite ∧
    ((ℓ : Set (Fin 3 → ℝ)) ∩ {y : Fin 3 → ℝ | eval y Q = 0}).ncard ≤ Q.totalDegree := by
  classical
  obtain ⟨x, v, _, _, _, hline⟩ := exists_point_dir_finrank_one hℓ
  let p := lineEvalPoly x v Q
  have hp_ne : p ≠ 0 := fun hp0 ↦ hnot fun y hy ↦ by
    obtain ⟨t, rfl⟩ := (hline y).mp hy
    change eval (fun i ↦ x i + t * v i) Q = 0
    rw [← eval_lineEvalPoly, show lineEvalPoly x v Q = 0 from hp0, Polynomial.eval_zero]
  let param : ℝ → Fin 3 → ℝ := fun t i ↦ x i + t * v i
  have hsub : ((ℓ : Set (Fin 3 → ℝ)) ∩ {y | eval y Q = 0}) ⊆
      param '' (p.roots.toFinset : Set ℝ) := by
    intro y ⟨hyℓ, hyQ⟩; obtain ⟨t, rfl⟩ := (hline y).mp hyℓ
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
      eval_lineEvalPoly]
    exact hyQ
  have himg : (param '' (p.roots.toFinset : Set ℝ)).Finite :=
    (p.roots.toFinset.finite_toSet).image param
  refine ⟨himg.subset hsub, (Set.ncard_le_ncard hsub himg).trans
    ((Set.ncard_image_le (p.roots.toFinset.finite_toSet)).trans ?_)⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans
    ((natDegree_lineEvalPoly_le x v Q)))

/-- A line `ℓ ⊆ ℝ³` not contained in `{y | eval y Q = 0}` contains at most `Q.totalDegree`
points of any finite subset `S ⊆ {y | eval y Q = 0}`. -/
theorem card_line_inter_finset_le {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {Q : MvPolynomial (Fin 3) ℝ}
    (hnot : ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}))
    (S : Finset (Fin 3 → ℝ)) (hSQ : ∀ y ∈ S, eval y Q = 0)
    [DecidablePred fun y : Fin 3 → ℝ ↦ y ∈ ℓ] :
    (S.filter fun y ↦ y ∈ ℓ).card ≤ Q.totalDegree := by
  obtain ⟨hfin, hcard⟩ := ncard_line_inter_zeroLocus_le hℓ hnot
  have hsub : ((S.filter fun y ↦ y ∈ ℓ : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ⊆
      (ℓ : Set (Fin 3 → ℝ)) ∩ {y | eval y Q = 0} := by
    intro y hy; obtain ⟨hyS, hyℓ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    exact ⟨hyℓ, hSQ y hyS⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub hfin).trans hcard

/-- Every affine line `ℓ ⊆ ℝ³` intersects at most `D + 1` connected components of
`{y | eval y Q ≠ 0}` when `Q.totalDegree ≤ D`. -/
theorem card_connectedComponents_hit_by_line_le {D : ℕ}
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} (hℓ : Module.finrank ℝ ℓ.direction = 1)
    [Fintype (ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0})]
    [DecidablePred fun c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0} ↦
      ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0,
        ConnectedComponents.mk (⟨y, hy⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) = c] :
    (Finset.univ.filter fun c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0} ↦
      ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0,
        ConnectedComponents.mk (⟨y, hy⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) = c).card ≤ D + 1 := by
  classical
  obtain ⟨x, v, _, _, _, hline⟩ := exists_point_dir_finrank_one hℓ
  let p := lineEvalPoly x v Q
  by_cases hp0 : p = 0
  · have hemp : (Finset.univ.filter fun c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0} ↦
        ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0,
          ConnectedComponents.mk (⟨y, hy⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) = c) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro y ⟨hyℓ, hy_ne, _⟩
      obtain ⟨t, rfl⟩ := (hline y).mp hyℓ
      apply hy_ne
      rw [← eval_lineEvalPoly, show lineEvalPoly x v Q = 0 from hp0, Polynomial.eval_zero]
    rw [hemp]; simp
  let R : Finset ℝ := p.roots.toFinset
  let idx : ℝ → ℕ := fun t ↦ (R.filter fun r ↦ r < t).card
  let γ : ℝ → Fin 3 → ℝ := fun t i ↦ x i + t * v i
  have hγ_ne (t : ℝ) (ht : p.eval t ≠ 0) : eval (γ t) Q ≠ 0 := by
    change eval (fun i ↦ x i + t * v i) Q ≠ 0
    rw [← eval_lineEvalPoly]; exact ht
  have hcont : Continuous γ := continuous_pi fun i ↦
    continuous_const.add (continuous_id.mul continuous_const)
  have hidx_eq : ∀ t₁ t₂ : ℝ, (ht₁ : p.eval t₁ ≠ 0) → (ht₂ : p.eval t₂ ≠ 0) →
      idx t₁ = idx t₂ →
      ConnectedComponents.mk (⟨γ t₁, hγ_ne t₁ ht₁⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) =
        ConnectedComponents.mk (⟨γ t₂, hγ_ne t₂ ht₂⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) := by
    suffices hle : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → (ht₁ : p.eval t₁ ≠ 0) → (ht₂ : p.eval t₂ ≠ 0) →
        idx t₁ = idx t₂ →
        ConnectedComponents.mk (⟨γ t₁, hγ_ne t₁ ht₁⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) =
          ConnectedComponents.mk (⟨γ t₂, hγ_ne t₂ ht₂⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) by
      intro t₁ t₂ ht₁ ht₂ hidx
      rcases le_total t₁ t₂ with h12 | h21
      · exact hle t₁ t₂ h12 ht₁ ht₂ hidx
      · exact (hle t₂ t₁ h21 ht₂ ht₁ hidx.symm).symm
    intro t₁ t₂ ht₁₂ ht₁ ht₂ hidx
    have hsub_R : R.filter (fun r ↦ r < t₁) ⊆ R.filter (fun r ↦ r < t₂) :=
      fun r hr ↦ by
        obtain ⟨hrR, hrt₁⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hrR, lt_of_lt_of_le hrt₁ ht₁₂⟩
    have heq_R : R.filter (fun r ↦ r < t₁) = R.filter (fun r ↦ r < t₂) :=
      Finset.eq_of_subset_of_card_le hsub_R (by exact_mod_cast hidx.ge)
    have hIcc_ne : ∀ t ∈ Set.Icc t₁ t₂, eval (γ t) Q ≠ 0 := fun t ht hev ↦ by
      rw [← eval_lineEvalPoly] at hev
      have htR : t ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hev)
      have hne2 : t ≠ t₂ := fun heq ↦ ht₂ (heq ▸ hev)
      have hlt2 : t < t₂ := lt_of_le_of_ne ht.2 hne2
      have ht_in : t ∈ R.filter (fun r ↦ r < t₁) :=
        heq_R ▸ Finset.mem_filter.mpr ⟨htR, hlt2⟩
      exact absurd (Finset.mem_filter.mp ht_in).2 (not_lt.mpr ht.1)
    let g : Set.Icc t₁ t₂ → {y : Fin 3 → ℝ | eval y Q ≠ 0} :=
      fun t ↦ ⟨γ t.1, hIcc_ne t.1 t.2⟩
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (hcont.comp continuous_subtype_val) _
    have : PreconnectedSpace (Set.Icc t₁ t₂) := Subtype.preconnectedSpace isPreconnected_Icc
    have hpre : IsPreconnected (Set.range g) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image g hg_cont.continuousOn
    have hm₁ : (⟨γ t₁, hγ_ne t₁ ht₁⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) ∈ Set.range g :=
      ⟨⟨t₁, Set.left_mem_Icc.mpr ht₁₂⟩, rfl⟩
    have hm₂ : (⟨γ t₂, hγ_ne t₂ ht₂⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) ∈ Set.range g :=
      ⟨⟨t₂, Set.right_mem_Icc.mpr ht₁₂⟩, rfl⟩
    have hcc := hpre.subset_connectedComponent hm₁ hm₂
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hcc)
  let pickComp : ℕ → Finset (ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0}) := fun j ↦
    if h : ∃ t : ℝ, p.eval t ≠ 0 ∧ idx t = j then
      {ConnectedComponents.mk (⟨γ h.choose, hγ_ne h.choose h.choose_spec.1⟩ :
        {y : Fin 3 → ℝ | eval y Q ≠ 0})}
    else ∅
  have hsub : (Finset.univ.filter fun c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0} ↦
      ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0,
        ConnectedComponents.mk (⟨y, hy⟩ : {y : Fin 3 → ℝ | eval y Q ≠ 0}) = c) ⊆
      (Finset.range (R.card + 1)).biUnion pickComp := by
    intro c hc
    obtain ⟨_, y, hyℓ, hy_ne, rfl⟩ := Finset.mem_filter.mp hc
    obtain ⟨t, rfl⟩ := (hline y).mp hyℓ
    have hpt : p.eval t ≠ 0 := by
      rw [eval_lineEvalPoly]; exact hy_ne
    have hidx_lt : idx t < R.card + 1 :=
      Nat.lt_succ_of_le (Finset.card_filter_le R _)
    refine Finset.mem_biUnion.mpr ⟨idx t, Finset.mem_range.mpr hidx_lt, ?_⟩
    have hex : ∃ t₀ : ℝ, p.eval t₀ ≠ 0 ∧ idx t₀ = idx t := ⟨t, hpt, rfl⟩
    dsimp only [pickComp]
    split_ifs
    rw [Finset.mem_singleton]
    exact hidx_eq t hex.choose hpt hex.choose_spec.1 hex.choose_spec.2.symm
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm : ∑ j ∈ Finset.range (R.card + 1), (pickComp j).card ≤ R.card + 1 := by
    calc ∑ j ∈ Finset.range (R.card + 1), (pickComp j).card
        ≤ ∑ _j ∈ Finset.range (R.card + 1), 1 := Finset.sum_le_sum fun j _ ↦ by
          dsimp [pickComp]; split_ifs <;> simp
      _ = R.card + 1 := by simp
  refine hterm.trans (Nat.succ_le_succ ?_)
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' p).trans ((natDegree_lineEvalPoly_le x v Q).trans hQ_deg))

/-- Every degree-`1` polynomial `P ∈ ℝ[X₀, X₁, X₂]` has zero locus equal to an affine plane
`H ⊆ ℝ³` (`Module.finrank ℝ H.direction = 2`). -/
theorem exists_plane_eq_zeroLocus_of_totalDegree_eq_one
    {P : MvPolynomial (Fin 3) ℝ} (hdeg : P.totalDegree = 1) :
    ∃ H : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ H.direction = 2 ∧
      (H : Set (Fin 3 → ℝ)) = {y : Fin 3 → ℝ | eval y P = 0} := by
  classical
  let a : Fin 3 → ℝ := fun i ↦ P.coeff (Finsupp.single i 1)
  let c : ℝ := -(P.coeff 0)
  have hcoeff_term (i : Fin 3) (s : Fin 3 →₀ ℕ) :
      (C (a i) * X i).coeff s = if Finsupp.single i 1 = s then a i else 0 := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs <;> simp
  have hP_eq : P = C (P.coeff 0) + ∑ i : Fin 3, C (a i) * X i := by
    ext s
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
    by_cases hs0 : ∑ i : Fin 3, s i = 0
    · have hse : s = 0 := Finsupp.ext fun i ↦
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans_eq hs0)
      subst hse
      have hne : ∀ i : Fin 3, Finsupp.single i 1 ≠ (0 : Fin 3 →₀ ℕ) :=
        fun i ↦ Finsupp.single_ne_zero.mpr one_ne_zero
      simp only [↓reduceIte, hcoeff_term]
      rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hne i), add_zero]
    · by_cases hs1 : ∑ i : Fin 3, s i = 1
      · obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs0
        have hi₀_le : s i₀ ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀)).trans_eq hs1
        have hi₀_eq : s i₀ = 1 := by omega
        have hse : s = Finsupp.single i₀ 1 := Finsupp.ext fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; simpa using hi₀_eq
          · have hle := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀)
            rw [hs1, hi₀_eq] at hle
            have hj_le : s j ≤ ∑ k ∈ Finset.univ.erase i₀, s k :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
            simp [hj]; omega
        subst hse
        have h0ne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i₀ 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h0ne), zero_add, hcoeff_term,
          Finsupp.single_left_inj one_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      · have hs_ge : 2 ≤ ∑ i : Fin 3, s i := by omega
        have hP_0 : P.coeff s = 0 := by
          by_contra hne
          have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
          have hle : ∑ i : Fin 3, s i ≤ P.totalDegree := by
            simpa [Finsupp.sum_fintype] using le_totalDegree hmem
          omega
        have h0ne : (0 : Fin 3 →₀ ℕ) ≠ s := fun h ↦ by subst h; simp at hs0
        have hsing (i : Fin 3) : Finsupp.single i 1 ≠ s := fun h ↦ by
          have := congrArg (fun u : Fin 3 →₀ ℕ ↦ ∑ j : Fin 3, u j) h
          simp at this; omega
        simp only [hP_0, ite_eq_right_iff.mpr (fun h ↦ absurd h h0ne), zero_add, hcoeff_term]
        exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hsing i)).symm
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    have ha_zero : ∀ i, a i = 0 := congrFun ha0
    have hP0 : P = C (P.coeff 0) := by
      rw [hP_eq]; simp [ha_zero]
    have ht : P.totalDegree = 0 := by rw [hP0, MvPolynomial.totalDegree_C]
    omega
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha_ne
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin 3, a i * v i
      map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  let x₀ : Fin 3 → ℝ := fun i ↦ if i = i₀ then c / a i₀ else 0
  have hx₀ : φ x₀ = c := by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, x₀, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_div_cancel₀ _ hi₀]
  let H : AffineSubspace ℝ (Fin 3 → ℝ) := AffineSubspace.mk' x₀ (LinearMap.ker φ)
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; intro r _
    refine ⟨(fun i ↦ if i = i₀ then r / a i₀ else 0), ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_div_cancel₀ _ hi₀]
  have hdim : Module.finrank ℝ H.direction = 2 := by
    rw [AffineSubspace.direction_mk']
    have hker := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hker
    omega
  refine ⟨H, hdim, ?_⟩
  ext y
  change y ∈ AffineSubspace.mk' x₀ (LinearMap.ker φ) ↔ eval y P = 0
  rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, hx₀, sub_eq_zero]
  have hev : eval y P = P.coeff 0 + φ y := by
    conv_lhs => rw [hP_eq]
    simp [φ]
  rw [hev]
  dsimp [c]
  constructor <;> intro h <;> linarith

end PaperLib.PlanarIncidence.PolynomialPartitionCore

