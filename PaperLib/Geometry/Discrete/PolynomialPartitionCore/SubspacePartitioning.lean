module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.ComplexCurvePartition
public import PaperLib.AlgebraicGeometry.Variety.AffineDimension
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Variables

import PaperLib.Geometry.Discrete.PolynomialPartitionCore.HamSandwich
import PaperLib.Geometry.RealAlgebraic.MilnorThom
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.ConnectedComponents

/-!
# Real Hypersurface Coprimality and Coordinate-Subspace Polynomial Partitioning

Develops real-hypersurface complex coprimality from partial derivatives, Noether normalization /
transcendence-basis coordinate projection for two-dimensional complex varieties, coordinate-subspace
polynomial partitioning in $\mathbb{R}^d$, and real-trace curve slicing and cell-crossing bounds
under standard Lean axioms.
-/

public section

open AlgebraicGeometry Filter Finset MvPolynomial Set Topology
namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

/-! ### 1. Real Hypersurface Coprimality and Transcendence-Basis Coordinates -/
section SubspacePartitioningAndSlicing
private lemma fin2_eta {α : Type*} (z : Fin 2 → α) : ![z 0, z 1] = z := by
  ext i; fin_cases i <;> rfl

private lemma eval_of_mem_zl {σ K : Type*} [Field K] {g : MvPolynomial σ K} {z : σ → K}
    (hz : z ∈ zeroLocus K (Ideal.span {g})) : eval z g = 0 := by
  rw [zeroLocus_span] at hz; simpa [aeval_eq_eval] using hz

private lemma eval_conjPoly_star {g : MvPolynomial (Fin 2) ℂ} {z : Fin 2 → ℂ}
    (hz : eval z g = 0) : eval ![star (z 0), star (z 1)] (conjPoly g) = 0 := by
  rw [show (![star (z 0), star (z 1)] : Fin 2 → ℂ) = star ∘ z from
    _root_.funext fun i ↦ by fin_cases i <;> rfl, eval_conjPoly,
    show star ∘ (star ∘ z) = z from _root_.funext fun _ ↦ star_star _, hz, star_zero]

private noncomputable def mapCR {σ : Type*} (φ : ℂ → ℝ) (f : MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ :=
  ∑ s ∈ f.support, monomial s (φ (f.coeff s))

private lemma coeff_mapCR {σ : Type*} {φ : ℂ → ℝ} (h0 : φ 0 = 0) (f : MvPolynomial σ ℂ)
    (m : σ →₀ ℕ) : (mapCR φ f).coeff m = φ (f.coeff m) := by
  classical
  rw [mapCR, coeff_sum]; simp only [coeff_monomial, sum_ite_eq']
  split_ifs with hm <;> [rfl; rw [notMem_support_iff.mp hm, h0]]

private lemma mapCR_re_map_mul {σ : Type*} (H : MvPolynomial σ ℝ) (W : MvPolynomial σ ℂ) :
    mapCR Complex.re (H.map (algebraMap ℝ ℂ) * W) = H * mapCR Complex.re W := by
  classical
  ext m; rw [coeff_mapCR Complex.zero_re, coeff_mul, coeff_mul, Complex.re_sum]
  refine sum_congr rfl fun ab _ ↦ ?_; rw [coeff_map, coeff_mapCR Complex.zero_re]
  simp [Complex.mul_re]

private lemma eq_map_mapCR_re_of_conjPoly_eq {σ : Type*} {G : MvPolynomial σ ℂ}
    (hG : conjPoly G = G) : (mapCR Complex.re G).map (algebraMap ℝ ℂ) = G := by
  ext m; have hm := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff m) hG
  rw [conjPoly_def, coeff_map] at hm; rw [coeff_map, coeff_mapCR Complex.zero_re]
  have him : -(G.coeff m).im = (G.coeff m).im := by simpa using congrArg Complex.im hm
  have him0 : (G.coeff m).im = 0 := by linarith
  exact Complex.ext (by simp) (by simp [him0])

private lemma degreeOf_eq_zero_of_pderiv_eq_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {i : Fin n} (hp : pderiv i p = 0) : p.degreeOf i = 0 := by
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm ↦ ?_); by_contra hpos
  let m' := m - Finsupp.single i 1
  have hm_eq : m' + Finsupp.single i 1 = m := Finsupp.ext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [m']; omega
    · simp [m', hj]
  have hc := congrArg (fun q : MvPolynomial (Fin n) ℝ ↦ q.coeff m') hp
  rw [coeff_pderiv, hm_eq, show (0 : MvPolynomial (Fin n) ℝ).coeff m' = 0 from rfl] at hc
  exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right (by positivity))

private lemma degreeOf_eq_zero_of_dvd {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} {i : Fin n}
    (hQ_ne : Q ≠ 0) (hQ : Q.degreeOf i = 0) (hPQ : P ∣ Q) : P.degreeOf i = 0 := by
  obtain ⟨W, rfl⟩ := hPQ
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hQ_ne) (right_ne_zero_of_mul hQ_ne)] at hQ; omega

/-- If `F : MvPolynomial (Fin n) ℝ` is irreducible over `ℝ` with `pderiv i₀ F ≠ 0`, and `R ≠ 0`
satisfies `pderiv i₀ R = 0`, then `F.map (algebraMap ℝ ℂ)` and `R.map (algebraMap ℝ ℂ)` are
relatively prime in `MvPolynomial (Fin n) ℂ`. -/
theorem isRelPrime_complex_of_real_irred_pderiv_ne_zero {n : ℕ} {F R : MvPolynomial (Fin n) ℝ}
    {i₀ : Fin n} (hF : Irreducible F) (hFp : pderiv i₀ F ≠ 0) (hR : R ≠ 0)
    (hRp : pderiv i₀ R = 0) : IsRelPrime (F.map (algebraMap ℝ ℂ)) (R.map (algebraMap ℝ ℂ)) := by
  classical
  let Fc := F.map (algebraMap ℝ ℂ); let Rc := R.map (algebraMap ℝ ℂ)
  have hRc_ne : Rc ≠ 0 :=
    fun h0 ↦ hR (map_injective _ (algebraMap ℝ ℂ).injective (by simpa [Rc] using h0))
  have hRc_deg0 : Rc.degreeOf i₀ = 0 := Nat.eq_zero_of_le_zero <| degreeOf_le_iff.mpr fun m hm ↦ by
    rw [support_map_of_injective R (algebraMap ℝ ℂ).injective] at hm
    exact (monomial_le_degreeOf i₀ hm).trans_eq (degreeOf_eq_zero_of_pderiv_eq_zero hRp)
  have hconj_eq (T : MvPolynomial (Fin n) ℝ) :
      conjPoly (T.map (algebraMap ℝ ℂ)) = T.map (algebraMap ℝ ℂ) := by
    ext m; rw [conjPoly_def, coeff_map, coeff_map]; simp
  intro D hDF hDR; by_contra hDu
  have hD_ne : D ≠ 0 := fun h0 ↦ hRc_ne (by
    rcases hDR with ⟨q, hq⟩; rw [show Rc = R.map (algebraMap ℝ ℂ) from rfl, hq, h0, zero_mul])
  obtain ⟨P, hP_irr, hPD⟩ := WfDvdMonoid.exists_irreducible_factor hDu hD_ne
  have hPF : P ∣ Fc := hPD.trans hDF
  have hP_deg0 : P.degreeOf i₀ = 0 := degreeOf_eq_zero_of_dvd hRc_ne hRc_deg0 (hPD.trans hDR)
  have hconj_dvd {Q S : MvPolynomial (Fin n) ℂ} (hS : conjPoly S = S) (hQS : Q ∣ S) :
      conjPoly Q ∣ S :=
    let ⟨q, hq⟩ := hQS; ⟨conjPoly q, by have h := congrArg conjPoly hq; rwa [hS, conjPoly_mul] at h⟩
  have hex_G : ∃ G : MvPolynomial (Fin n) ℂ,
      conjPoly G = G ∧ ¬ IsUnit G ∧ G ∣ Fc ∧ G.degreeOf i₀ = 0 := by
    by_cases hassoc : Associated P (conjPoly P)
    · obtain ⟨u, hu⟩ := hassoc
      let c : ℂ := (u : MvPolynomial (Fin n) ℂ).coeff 0
      have huC : (u : MvPolynomial (Fin n) ℂ) = C c := totalDegree_eq_zero_iff_eq_C.mp
        ((isUnit_iff_totalDegree_eq_zero u.isUnit.ne_zero).mp u.isUnit)
      obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hP_irr.ne_zero
      let c₀ : ℂ := P.coeff m₀; have hc₀ : c₀ ≠ 0 := mem_support_iff.mp hm₀
      let G := C c₀⁻¹ * P
      have hGm₀ : G.coeff m₀ = 1 := by simp [G, c₀, inv_mul_cancel₀ hc₀]
      have hP_eq : P = C c₀ * G := by simp [G, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc₀]
      have hG_conj_eq : conjPoly G = C (star c₀⁻¹ * c * c₀) * G := by
        change conjPoly (C c₀⁻¹ * P) = _
        rw [conjPoly_mul, conjPoly_def (C c₀⁻¹), map_C, ← hu, huC]
        conv_lhs => rw [hP_eq]
        rw [show (starRingEnd ℂ) c₀⁻¹ = star c₀⁻¹ from rfl]; simp only [C_mul, mul_assoc]; ring
      have h1 : (1 : ℂ) = star c₀⁻¹ * c * c₀ := by
        have hm := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff m₀) hG_conj_eq
        rw [conjPoly_def, coeff_map, hGm₀, map_one, coeff_C_mul, hGm₀, mul_one] at hm; exact hm
      refine ⟨G, by rw [hG_conj_eq, ← h1, map_one, one_mul],
        fun hGu ↦ hP_irr.not_isUnit (isUnit_of_mul_isUnit_right hGu),
        (associated_unit_mul_left P (C c₀⁻¹)
          (IsUnit.map C (IsUnit.mk0 c₀⁻¹ (inv_ne_zero hc₀)))).dvd_iff_dvd_left.mpr hPF,
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le i₀ (C c₀⁻¹) P).trans (by simp [hP_deg0]))⟩
    · have hPc_deg0 :=
        degreeOf_eq_zero_of_dvd hRc_ne hRc_deg0 (hconj_dvd (hconj_eq R) (hPD.trans hDR))
      refine ⟨P * conjPoly P, (by rw [conjPoly_mul, conjPoly_conjPoly, mul_comm]),
        fun hGu ↦ hP_irr.not_isUnit (isUnit_of_mul_isUnit_left hGu), ?_,
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le i₀ P (conjPoly P)).trans (by omega))⟩
      obtain ⟨W, hW⟩ := hPF
      have hPc_prime := irreducible_iff_prime.mp (irreducible_conjPoly_iff.mpr hP_irr)
      have hdvd_PW : conjPoly P ∣ P * W := by rw [← hW]; exact hconj_dvd (hconj_eq F) ⟨W, hW⟩
      rcases hPc_prime.dvd_or_dvd hdvd_PW with ⟨q, hq⟩ | ⟨q, hq⟩
      · rcases hP_irr.isUnit_or_isUnit hq with hPcu | ⟨u, rfl⟩
        · exact absurd hPcu hPc_prime.not_isUnit
        · exact absurd (Associated.symm ⟨u, hq.symm⟩) hassoc
      · exact ⟨q, by rw [hW, hq]; ring⟩
  obtain ⟨G, hG_conj, hG_nu, ⟨W, hW⟩, hG_deg0⟩ := hex_G; let H := mapCR Complex.re G
  have hHG : H.map (algebraMap ℝ ℂ) = G := eq_map_mapCR_re_of_conjPoly_eq hG_conj
  have hH_deg0 : H.degreeOf i₀ = 0 := Nat.eq_zero_of_le_zero <| degreeOf_le_iff.mpr fun m hm ↦
    (monomial_le_degreeOf i₀ (mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hm)
      (by rw [coeff_mapCR Complex.zero_re, h0, Complex.zero_re]))).trans_eq hG_deg0
  have hHF : F = H * mapCR Complex.re W := by
    have hre := congrArg (mapCR Complex.re) hW
    have hreF : mapCR Complex.re Fc = F := by
      ext m; rw [coeff_mapCR Complex.zero_re, coeff_map]; simp
    rwa [hreF, ← hHG, mapCR_re_map_mul] at hre
  rcases hF.isUnit_or_isUnit hHF with hHu | hWu
  · exact hG_nu (hHG ▸ hHu.map (MvPolynomial.map (algebraMap ℝ ℂ)))
  · have hW_deg0 : (mapCR Complex.re W).degreeOf i₀ = 0 := Nat.eq_zero_of_le_zero <|
      (degreeOf_le_totalDegree _ _).trans_eq ((isUnit_iff_totalDegree_eq_zero hWu.ne_zero).mp hWu)
    have hF_deg0 : F.degreeOf i₀ = 0 := by
      rw [hHF]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le i₀ H _).trans (by omega))
    exact hFp (pderiv_eq_zero_of_notMem_vars fun hi ↦ (mem_vars_iff_degreeOf_ne_zero.mp hi) hF_deg0)

/-- For any Zariski-irreducible subset `S ⊆ ℂⁿ` with `varietyDim ℂ S = 2`, there exist two
distinct coordinates `j₀ ≠ j₁ : Fin n` such that no nonzero real polynomial depending only on
`{j₀, j₁}` vanishes identically on `S`. -/
theorem exists_two_algIndep_coords_of_varietyDim_eq_two {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS_irr : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) S)
    (hS_dim : varietyDim ℂ S = 2) :
    ∃ j₀ j₁ : Fin n, j₀ ≠ j₁ ∧ ∀ (T : MvPolynomial (Fin n) ℝ), T ≠ 0 → T.vars ⊆ {j₀, j₁} →
      ∃ s ∈ S, eval s (T.map (algebraMap ℝ ℂ)) ≠ 0 := by
  classical
  let I := vanishingIdeal ℂ S
  have hI_prime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hS_irr
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  have _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).mpr hI_prime
  have _ := Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ I)
  have htrdeg : Algebra.trdeg ℂ A = 2 := by
    have h := TauCeti.ringKrullDim_eq_toNat_trdeg ℂ A
    rw [ringKrullDim_quotient_eq_idealDim hI_prime.ne_top, ← varietyDim_def, hS_dim] at h
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0_of_finiteType (R := ℂ) (S := A)),
      Nat.cast_injective (WithBot.coe_injective h.symm)]
    norm_num
  let G : Set A := range (fun i : Fin n ↦ Ideal.Quotient.mk I (X i))
  have htop : Algebra.adjoin ℂ G = ⊤ := eq_top_iff.mpr (by
    rintro a -; obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I a
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_eq, AlgHom.commutes]; exact algebraMap_mem _ c
    | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X _ i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩))
  have _ : Algebra.IsAlgebraic (↥(Algebra.adjoin ℂ G)) A := ⟨fun a ↦
    ⟨Polynomial.X - Polynomial.C ⟨a, htop ▸ Algebra.mem_top⟩, Polynomial.X_sub_C_ne_zero _,
      by simp [Subalgebra.algebraMap_eq]⟩⟩
  obtain ⟨B, hB_sub, hB_tb⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (A := A) G
  have hB_ncard : B.ncard = 2 := by
    rw [← Nat.card_coe_set_eq]; change (Cardinal.mk B).toNat = 2
    rw [hB_tb.cardinalMk_eq_trdeg.trans htrdeg]; norm_num
  obtain ⟨b₀, b₁, hb_ne, rfl⟩ := ncard_eq_two.mp hB_ncard
  obtain ⟨j₀, hj₀⟩ := hB_sub (Set.mem_insert b₀ {b₁})
  obtain ⟨j₁, hj₁⟩ := hB_sub (Set.mem_insert_of_mem b₀ (Set.mem_singleton b₁))
  have hj_ne : j₀ ≠ j₁ := fun h ↦ hb_ne (by rw [← hj₀, ← hj₁, h])
  let ι : Fin 2 → Fin n := ![j₀, j₁]
  have hι_inj : Function.Injective ι := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hj_ne | exact absurd h.symm hj_ne
  let e2B : Fin 2 ≃ ↥({b₀, b₁} : Set A) :=
    ⟨![⟨b₀, Set.mem_insert b₀ {b₁}⟩, ⟨b₁, Set.mem_insert_of_mem b₀ (Set.mem_singleton b₁)⟩],
      fun b ↦ if b.1 = b₀ then 0 else 1, fun i ↦ by fin_cases i <;> simp [hb_ne.symm],
      fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> [simp; simp [hb_ne.symm]]⟩
  have halg_ind : AlgebraicIndependent ℂ (fun k : Fin 2 ↦ Ideal.Quotient.mk I (X (ι k))) :=
    (show (fun k : Fin 2 ↦ Ideal.Quotient.mk I (X (ι k))) =
        ((↑) : ↥({b₀, b₁} : Set A) → A) ∘ e2B from _root_.funext fun k ↦ by
      fin_cases k <;> simp [ι, e2B, hj₀, hj₁]) ▸ (algebraicIndependent_equiv e2B).mpr hB_tb.1
  refine ⟨j₀, j₁, hj_ne, fun T hT hT_vars ↦ ?_⟩; by_contra hvan; push Not at hvan
  have hTc_ne : T.map (algebraMap ℝ ℂ) ≠ 0 :=
    fun h0 ↦ hT (map_injective _ (algebraMap ℝ ℂ).injective (by simpa using h0))
  have hvars_sub : ((T.map (algebraMap ℝ ℂ)).vars : Set (Fin n)) ⊆ range ι := fun j hj ↦ by
    rw [vars_map_of_injective T (algebraMap ℝ ℂ).injective] at hj
    rcases Finset.mem_insert.mp (hT_vars hj) with rfl | h1
    · exact ⟨0, rfl⟩
    · rw [Finset.mem_singleton.mp h1]; exact ⟨1, rfl⟩
  obtain ⟨T₀, hT₀⟩ := exists_rename_eq_of_vars_subset_range _ ι hι_inj hvars_sub
  exact (fun h0 ↦ hTc_ne (by rw [← hT₀, h0, map_zero])) <| halg_ind.eq_zero_of_aeval_eq_zero T₀ (by
    have hcomp : ((Ideal.Quotient.mkₐ ℂ I).comp (rename (R := ℂ) ι)) =
        aeval (fun k : Fin 2 ↦ Ideal.Quotient.mk I (X (ι k))) :=
      algHom_ext fun k ↦ by simp [Ideal.Quotient.mkₐ_eq_mk]
    rw [← hcomp, AlgHom.comp_apply, hT₀, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact fun s hs ↦ by simpa [aeval_eq_eval] using hvan s hs)

/-! ### 2. Coordinate-Subspace Polynomial Partitioning in `ℝ^d` -/

private noncomputable def projCoords {d k : ℕ} (ι : Fin k ↪ Fin d) (x : Fin d → ℝ) : Fin k → ℝ :=
  fun j ↦ x (ι j)

private noncomputable def monLe (k D : ℕ) : Finset (Fin k →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin k ↦ range (D + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun α ↦ α.sum (fun _ m ↦ m) ≤ D

private noncomputable def polyOf {k D : ℕ} (c : ↥(monLe k D) → ℝ) : MvPolynomial (Fin k) ℝ :=
  ∑ α : ↥(monLe k D), monomial α.1 (c α)

private lemma coeff_polyOf {k D : ℕ} (c : ↥(monLe k D) → ℝ) (α : ↥(monLe k D)) :
    (polyOf c).coeff α.1 = c α := by
  rw [polyOf, coeff_sum, sum_eq_single α
    (fun β _ hne ↦ by rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne])
    (fun h ↦ absurd (Finset.mem_univ α) h)]
  simp [coeff_monomial]

private lemma polyOf_smul_coeff {k D : ℕ} {p : MvPolynomial (Fin k) ℝ} (hp : p.totalDegree ≤ D)
    (r : ℝ) : polyOf (fun α : ↥(monLe k D) ↦ r * p.coeff α.1) = r • p := by
  have hsub : p.support ⊆ monLe k D := fun α hα ↦
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i ↦ α i, Fintype.mem_piFinset.mpr fun i ↦
      mem_range.mpr (Nat.lt_succ_of_le <| by
        have hs := (le_totalDegree hα).trans hp; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
        exact (single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hs),
      by ext i; simp⟩, (le_totalDegree hα).trans hp⟩
  ext m; change (polyOf _).coeff m = r * p.coeff m
  by_cases hm : m ∈ monLe k D
  · exact coeff_polyOf _ ⟨m, hm⟩
  · rw [notMem_support_iff.mp (fun h ↦ hm (hsub h)), mul_zero, polyOf, coeff_sum]
    exact sum_eq_zero fun β _ ↦ by
      rw [coeff_monomial]; split_ifs with h <;> [exact False.elim (hm (h ▸ β.2)); rfl]

private lemma continuous_finset_sum_eval {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_polyOf_eval (k D : ℕ) :
    Continuous fun p : (↥(monLe k D) → ℝ) × (Fin k → ℝ) ↦ eval p.2 (polyOf p.1) := by
  rw [show (fun p : (↥(monLe k D) → ℝ) × (Fin k → ℝ) ↦ eval p.2 (polyOf p.1)) =
      fun p ↦ ∑ α : ↥(monLe k D), p.1 α * eval p.2 (monomial α.1 1) from
    _root_.funext fun ⟨c, y⟩ ↦ by
      rw [polyOf, map_sum]; refine sum_congr rfl fun α _ ↦ ?_
      rw [eval_monomial, eval_monomial, one_mul, mul_comm]]
  exact continuous_finset_sum_eval Finset.univ fun α _ ↦
    ((continuous_apply α).comp continuous_fst).mul
      ((continuous_eval (p := monomial α.1 (1 : ℝ))).comp continuous_snd)

private lemma pert_injOn {d k : ℕ} (hk : 1 ≤ k) (π : (Fin d → ℝ) → (Fin k → ℝ))
    (A : Finset (Fin d → ℝ)) :
    ∃ (u : (Fin d → ℝ) → (Fin k → ℝ)) (N₀ : ℕ), ∀ n ≥ N₀,
      InjOn (fun x j ↦ π x j + (1 / ((n : ℝ) + 1)) * u x j) (A : Set (Fin d → ℝ)) := by
  classical
  let k₀ : Fin k := ⟨0, hk⟩
  let u : (Fin d → ℝ) → (Fin k → ℝ) :=
    fun x _ ↦ if hx : x ∈ A then ((A.equivFin ⟨x, hx⟩).1 : ℝ) else 0
  let bad : (Fin d → ℝ) × (Fin d → ℝ) → ℕ :=
    fun p ↦ ⌈|(u p.1 k₀ - u p.2 k₀) / (π p.2 k₀ - π p.1 k₀)|⌉₊
  refine ⟨u, (A ×ˢ A).sup bad + 1, fun n hn x hx y hy hxy ↦ ?_⟩; by_contra hne
  have hu_ne : u x k₀ - u y k₀ ≠ 0 := fun h0 ↦ hne <| by
    have hxA : x ∈ A := Finset.mem_coe.mp hx; have hyA : y ∈ A := Finset.mem_coe.mp hy
    simp only [u, hxA, hyA, ↓reduceDIte] at h0
    exact congrArg Subtype.val
      (A.equivFin.injective (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0))))
  have hm : (1 / ((n : ℝ) + 1)) * (u x k₀ - u y k₀) = π y k₀ - π x k₀ := by
    linarith [congrFun hxy k₀]
  have hpi : π y k₀ - π x k₀ ≠ 0 := fun h0 ↦
    (mul_eq_zero.mp (hm.trans h0)).elim (by positivity) hu_ne
  have hnp : (n : ℝ) + 1 = (u x k₀ - u y k₀) / (π y k₀ - π x k₀) := by
    field_simp at hm ⊢; linarith
  have hle : (n : ℝ) + 1 ≤ bad (x, y) := hnp ▸ (le_abs_self _).trans (Nat.le_ceil _)
  have hsup : bad (x, y) ≤ (A ×ˢ A).sup bad := le_sup (mem_product.mpr ⟨hx, hy⟩)
  have : (n : ℝ) + 1 ≤ (((A ×ˢ A).sup bad : ℕ) : ℝ) := hle.trans (by exact_mod_cast hsup)
  have : (((A ×ˢ A).sup bad : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

private lemma stoneTukey_projected_hamSandwich (d k D M : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hM : M + 1 ≤ (D + k).choose k) (ι : Fin k ↪ Fin d) (S : Fin M → Finset (Fin d → ℝ)) :
    ∃ R : MvPolynomial (Fin k) ℝ, R ≠ 0 ∧ R.totalDegree ≤ D ∧ ∀ i : Fin M,
      2 * (S i |>.filter fun x ↦ 0 < eval (projCoords ι x) R).card ≤ (S i).card ∧
      2 * (S i |>.filter fun x ↦ eval (projCoords ι x) R < 0).card ≤ (S i).card := by
  classical
  let π := projCoords ι
  obtain ⟨u, N₀, hf_inj⟩ := pert_injOn hk π (Finset.univ.biUnion S)
  let f : ℕ → (Fin d → ℝ) → (Fin k → ℝ) := fun n x j ↦ π x j + (1 / ((n : ℝ) + 1)) * u x j
  choose P_seq hP_ne hP_deg hP_bis using fun n : ℕ ↦
    stoneTukey_polynomial_hamSandwich k D M hD hM (fun i ↦ (S i).image (f (N₀ + n)))
  let c_seq : ℕ → ↥(monLe k D) → ℝ := fun n α ↦ (P_seq n).coeff α.1
  have hc_ne (n : ℕ) : c_seq n ≠ 0 := fun h0 ↦ hP_ne n (by
    rw [← one_smul ℝ (P_seq n), ← polyOf_smul_coeff (hP_deg n) 1, polyOf]
    exact sum_eq_zero fun α _ ↦ by
      rw [one_mul, show (P_seq n).coeff α.1 = c_seq n α from rfl, congrFun h0 α]; simp)
  have hv_mem (n : ℕ) : (‖c_seq n‖⁻¹ • c_seq n) ∈ Metric.sphere (0 : ↥(monLe k D) → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hc_ne n))]
  obtain ⟨v_lim, hv_lim_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : ↥(monLe k D) → ℝ) 1).isSeqCompact hv_mem
  let R := polyOf v_lim
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have hv0 : v_lim = 0 := _root_.funext fun α ↦ by
      have h1 := congrArg (fun p : MvPolynomial (Fin k) ℝ ↦ p.coeff α.1) h0
      rwa [coeff_polyOf, show (0 : MvPolynomial (Fin k) ℝ).coeff α.1 = 0 from rfl] at h1
    rw [mem_sphere_zero_iff_norm, hv0, norm_zero] at hv_lim_mem; norm_num at hv_lim_mem
  refine ⟨R, hR_ne, (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦
    (totalDegree_monomial_le _ _).trans (Finset.mem_filter.mp α.2).2), fun i ↦ ?_⟩
  have hf_inj_i (r : ℕ) : InjOn (f (N₀ + φ r)) (S i : Set (Fin d → ℝ)) :=
    (hf_inj (N₀ + φ r) (Nat.le_add_right _ _)).mono
      (coe_subset.mpr (subset_biUnion_of_mem S (Finset.mem_univ i)))
  have hdiv_tend : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (((N₀ + φ r : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| tendsto_atTop.mpr fun b ↦
      let ⟨N, hN⟩ := exists_nat_gt b; eventually_atTop.mpr ⟨N, fun r hr ↦ by
        have hle : (N : ℝ) ≤ (φ r : ℝ) := by exact_mod_cast hr.trans (hφ_mono.id_le r)
        push_cast; linarith⟩
  have hlim (x : Fin d → ℝ) : Tendsto (fun r ↦ ‖c_seq (φ r)‖⁻¹ *
      eval (f (N₀ + φ r) x) (P_seq (φ r))) atTop (𝓝 (eval (π x) R)) := by
    have hf_tend : Tendsto (fun r ↦ f (N₀ + φ r) x) atTop (𝓝 (π x)) := tendsto_pi_nhds.mpr
      fun j ↦ by simpa [f] using tendsto_const_nhds.add (hdiv_tend.mul tendsto_const_nhds)
    have hprod : Tendsto (fun r ↦ (‖c_seq (φ r)‖⁻¹ • c_seq (φ r), f (N₀ + φ r) x)) atTop
        (𝓝 (v_lim, π x)) := by
      rw [nhds_prod_eq]; exact hφ_tend.prodMk hf_tend
    refine (((continuous_polyOf_eval k D).tendsto (v_lim, π x)).comp hprod).congr fun r ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show (‖c_seq (φ r)‖⁻¹ • c_seq (φ r)) = fun α : ↥(monLe k D) ↦
        ‖c_seq (φ r)‖⁻¹ * (P_seq (φ r)).coeff α.1 from rfl,
      polyOf_smul_coeff (hP_deg (φ r)) (‖c_seq (φ r)‖⁻¹), Algebra.smul_def, algebraMap_eq,
      map_mul, eval_C]
  have hside : ∀ (p : ℝ → Prop) [DecidablePred p], (∀ (a b : ℝ), 0 < a → p (a * b) → p b) →
      (∀ (x : ℝ), p x → {y : ℝ | p y} ∈ 𝓝 x) →
      (∀ r : ℕ, 2 * (((S i).image (f (N₀ + φ r))).filter fun y ↦
        p (eval y (P_seq (φ r)))).card ≤ ((S i).image (f (N₀ + φ r))).card) →
      2 * ((S i).filter fun x ↦ p (eval (π x) R)).card ≤ (S i).card := by
    intro p _ hp_pos hp_open hbis; let T := (S i).filter fun x ↦ p (eval (π x) R)
    obtain ⟨r, hr⟩ := ((eventually_all_finset T).2 fun x hx ↦ by
      filter_upwards [(hlim x).eventually (hp_open _ (Finset.mem_filter.mp hx).2)] with r hr
      exact hp_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr (hc_ne (φ r)))) hr).exists
    have hcard : T.card ≤ (((S i).image (f (N₀ + φ r))).filter fun y ↦
        p (eval y (P_seq (φ r)))).card := by
      rw [filter_image, card_image_of_injOn ((hf_inj_i r).mono (filter_subset _ _))]
      exact Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hr x hx⟩
    have hbr := hbis r; rw [card_image_of_injOn (hf_inj_i r)] at hbr
    exact (Nat.mul_le_mul_left 2 hcard).trans hbr
  exact ⟨hside (0 < ·) (fun _ _ ha hab ↦ pos_of_mul_pos_right hab ha.le) (fun _ ↦ Ioi_mem_nhds)
      (fun r ↦ ((bisectsFiniteSet_iff _ _).mp (hP_bis (φ r) i)).1),
    hside (· < 0) (fun _ _ ha hab ↦ neg_of_mul_neg_right hab ha.le) (fun _ ↦ Iio_mem_nhds)
      (fun r ↦ ((bisectsFiniteSet_iff _ _).mp (hP_bis (φ r) i)).2)⟩

private noncomputable def projCell {d k s : ℕ} (ι : Fin k ↪ Fin d) (A : Finset (Fin d → ℝ))
    (P : Fin s → MvPolynomial (Fin k) ℝ) (σ : Fin s → Bool) : Finset (Fin d → ℝ) :=
  A.filter fun x ↦ ∀ j : Fin s,
    if σ j then 0 < eval (projCoords ι x) (P j) else eval (projCoords ι x) (P j) < 0

private lemma exists_projected_dyadic_step {d k : ℕ} (hk : 1 ≤ k) (ι : Fin k ↪ Fin d)
    (D_step : ℕ → ℕ) (hD_pos : ∀ j, 1 ≤ D_step j)
    (hD_choose : ∀ j, 2 ^ j + 1 ≤ (D_step j + k).choose k) :
    ∀ (s : ℕ) (A : Finset (Fin d → ℝ)), ∃ P : Fin s → MvPolynomial (Fin k) ℝ, (∀ j, P j ≠ 0) ∧
      (∀ j : Fin s, (P j).totalDegree ≤ D_step j.1) ∧
      ∀ σ : Fin s → Bool, 2 ^ s * (projCell ι A P σ).card ≤ A.card
  | 0, A => ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun _ ↦ by simp only [pow_zero, one_mul, projCell]; exact card_filter_le A _⟩
  | s + 1, A => by
      classical
      obtain ⟨P_prev, hP_ne, hP_deg, hP_cell⟩ :=
        exists_projected_dyadic_step hk ι D_step hD_pos hD_choose s A
      let e : Fin (2 ^ s) ≃ (Fin s → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
      let S : Fin (2 ^ s) → Finset (Fin d → ℝ) := fun m ↦ projCell ι A P_prev (e m)
      obtain ⟨Q, hQ_ne, hQ_deg, hQ_bis⟩ :=
        stoneTukey_projected_hamSandwich d k (D_step s) (2 ^ s) hk (hD_pos s) (hD_choose s) ι S
      let P : Fin (s + 1) → MvPolynomial (Fin k) ℝ := Fin.snoc P_prev Q
      refine ⟨P, Fin.lastCases (by simpa [P] using hQ_ne) (fun j ↦ by simpa [P] using hP_ne j),
        Fin.lastCases (by simpa [P] using hQ_deg) (fun j ↦ by simpa [P] using hP_deg j), fun σ ↦ ?_⟩
      let σ₀ := Fin.init σ; let b := σ (Fin.last s)
      have hcell_eq : projCell ι A P σ = (projCell ι A P_prev σ₀).filter
          (fun x ↦ if b then 0 < eval (projCoords ι x) Q else eval (projCoords ι x) Q < 0) := by
        ext x; rw [projCell, Finset.mem_filter, Finset.mem_filter, projCell, Finset.mem_filter,
          show (∀ j : Fin (s + 1), _) ↔ _ ∧ _ from
            ⟨fun h ↦ ⟨fun j ↦ h (Fin.castSucc j), h (Fin.last s)⟩,
             fun ⟨h1, h2⟩ ↦ Fin.lastCases h2 h1⟩]
        simp only [Fin.init_def, Fin.snoc_castSucc, Fin.snoc_last, P, σ₀, b]; tauto
      have hbis_m := hQ_bis (e.symm σ₀)
      have hhalf : 2 * (projCell ι A P σ).card ≤ (projCell ι A P_prev σ₀).card := by
        rw [hcell_eq, ← show S (e.symm σ₀) = projCell ι A P_prev σ₀ by simp [S]]
        cases hb : b <;> simp [hbis_m.1, hbis_m.2]
      exact ((by ring : 2 ^ (s + 1) * (projCell ι A P σ).card =
        2 ^ s * (2 * (projCell ι A P σ).card)).trans_le (Nat.mul_le_mul_left _ hhalf)).trans
        (hP_cell σ₀)

private lemma pow_le_choose_mul_add_aux (q d : ℕ) : (q + 1) ^ d ≤ (q * d + d).choose d := by
  have hprod : ∏ i ∈ range d, (d - i) = Nat.factorial d := by
    induction d with | zero => simp | succ d ih =>
      rw [prod_range_succ', Nat.factorial_succ]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, mul_comm]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos d)
  rw [mul_comm ((q * d + d).choose d), ← Nat.descFactorial_eq_factorial_mul_choose (q * d + d) d,
    Nat.descFactorial_eq_prod_range, ← hprod, show (q + 1) ^ d = ∏ _ ∈ range d, (q + 1) by simp,
    ← prod_mul_distrib]
  refine prod_le_prod fun i hi ↦ ?_
  have h2 := Nat.mul_le_mul_left q (Nat.sub_le d i)
  have h1 : (q + 1) * (d - i) = q * (d - i) + (d - i) := by ring
  have hi_lt := mem_range.mp hi; omega

private lemma sum_pow_div_block_k_mul_aux (k : ℕ) (hk : 0 < k) :
    ∀ m : ℕ, ∑ j ∈ range (k * m), 2 ^ (j / k) ≤ k * 2 ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Nat.mul_succ, sum_range_add]
      have hconst : ∑ x ∈ range k, 2 ^ ((k * m + x) / k) = k * 2 ^ m := by
        rw [sum_congr rfl fun x hx ↦ by
          rw [add_comm, mul_comm k m, Nat.add_mul_div_right _ _ hk,
            Nat.div_eq_of_lt (mem_range.mp hx), zero_add], sum_const, card_range, smul_eq_mul]
      exact (Nat.add_le_add (sum_pow_div_block_k_mul_aux k hk m) hconst.le).trans_eq
        (by rw [pow_succ]; ring)

private lemma subspace_comp_bd {d k D : ℕ} (hD : 1 ≤ D) (ι : Fin k ↪ Fin d)
    (R₀ : MvPolynomial (Fin k) ℝ) (hR₀_deg : R₀.totalDegree ≤ D) :
    Nat.card (ConnectedComponents {y : Fin d → ℝ | eval y (rename ι R₀) ≠ 0}) ≤
      2 * 3 ^ k * D ^ k := by
  classical
  let R := rename ι R₀
  have ⟨hfin_R0, hcard_R0⟩ :=
    PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_le_three_pow hD R₀ hR₀_deg
  let _ := hfin_R0
  have heval_R (y : Fin d → ℝ) : eval y R = eval (projCoords ι y) R₀ := eval_rename (⇑ι) y R₀
  let lift : (Fin k → ℝ) → (Fin d → ℝ) :=
    fun u i ↦ if h : i ∈ range ι then u (Classical.choose h) else 0
  have hproj_lift (u : Fin k → ℝ) : projCoords ι (lift u) = u := _root_.funext fun j ↦ by
    dsimp [projCoords, lift]; split_ifs with h'
    · exact congrArg u (ι.injective (Classical.choose_spec h'))
    · exact absurd ⟨j, rfl⟩ h'
  let ψ_base : {u : Fin k → ℝ | eval u R₀ ≠ 0} → {y : Fin d → ℝ | eval y R ≠ 0} :=
    fun u ↦ ⟨lift u.1, by dsimp only [mem_ofPred_eq]; rw [heval_R, hproj_lift]; exact u.2⟩
  have hlift_cont : Continuous lift := continuous_pi fun i ↦ by
    dsimp only [lift]
    by_cases h : i ∈ range ι
    · simp only [h, ↓reduceDIte]; exact continuous_apply _
    · simp only [h, ↓reduceDIte]; exact continuous_const
  have hψ_cont : Continuous ψ_base :=
    Continuous.subtype_mk (hlift_cont.comp continuous_subtype_val) _
  let ψ := (ConnectedComponents.continuous_coe.comp hψ_cont).connectedComponentsLift
  refine (Nat.card_le_card_of_surjective ψ fun c ↦ ?_).trans hcard_R0
  obtain ⟨⟨y, hy⟩, rfl⟩ := Quotient.exists_rep c
  have hy0 : eval (projCoords ι y) R₀ ≠ 0 := by rwa [← heval_R]
  refine ⟨ConnectedComponents.mk ⟨projCoords ι y, hy0⟩, ?_⟩
  change ConnectedComponents.mk (ψ_base ⟨projCoords ι y, hy0⟩) = ConnectedComponents.mk ⟨y, hy⟩
  rw [ConnectedComponents.coe_eq_coe']
  let H : ℝ → {z : Fin d → ℝ | eval z R ≠ 0} := fun t ↦
    ⟨fun i ↦ if i ∈ range ι then y i else (1 - t) * y i, by
      have hp : projCoords ι (fun i ↦ if i ∈ range ι then y i else (1 - t) * y i) =
          projCoords ι y := _root_.funext fun j ↦ ite_eq_left_iff.mpr fun hnj ↦ absurd ⟨j, rfl⟩ hnj
      dsimp only [mem_ofPred_eq]; rw [heval_R, hp, ← heval_R]; exact hy⟩
  have hH_cont : Continuous H := Continuous.subtype_mk (continuous_pi fun i ↦ by
    by_cases hi : i ∈ range ι <;> simp only [hi, ↓reduceIte]
    · exact continuous_const
    · exact (continuous_const.sub continuous_id).mul continuous_const) _
  have hH_1 : H 1 = ψ_base ⟨projCoords ι y, hy0⟩ := Subtype.ext (_root_.funext fun i ↦ by
    by_cases hi : i ∈ range ι
    · simp only [H, ψ_base, lift, hi, ↓reduceIte, ↓reduceDIte]
      exact congrArg y (Classical.choose_spec hi).symm
    · simp only [H, ψ_base, lift, hi, ↓reduceIte, ↓reduceDIte]; ring)
  exact hH_1 ▸ ((isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected.image H
    hH_cont.continuousOn).subset_connectedComponent
    ⟨0, left_mem_Icc.mpr zero_le_one, Subtype.ext (_root_.funext fun i ↦ by
      by_cases hi : i ∈ range ι <;> simp [H, hi])⟩
    ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩

private lemma mem_connectedComponent_sign_preserve {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf_cont : Continuous f) (hf_ne : ∀ x, f x ≠ 0) {x y : X}
    (hy : y ∈ connectedComponent x) : (0 < f x → 0 < f y) ∧ (f x < 0 → f y < 0) :=
  ⟨fun hx ↦ ((show IsClopen {z : X | 0 < f z} from
    ⟨(show {z : X | 0 < f z} = {z : X | 0 ≤ f z} from Set.ext fun z ↦
      by simp only [mem_ofPred_eq]; exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hf_ne z).symm⟩) ▸
      isClosed_Ici.preimage hf_cont, isOpen_Ioi.preimage hf_cont⟩).connectedComponent_subset hx hy),
   fun hx ↦ ((show IsClopen {z : X | f z < 0} from
    ⟨(show {z : X | f z < 0} = {z : X | f z ≤ 0} from Set.ext fun z ↦
      by simp only [mem_ofPred_eq]; exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hf_ne z)⟩) ▸
      isClosed_Iic.preimage hf_cont, isOpen_Iio.preimage hf_cont⟩).connectedComponent_subset hx hy)⟩

private lemma subspace_cell_subset_projCell {d k s : ℕ} (ι : Fin k ↪ Fin d)
    (P₀ : Finset (Fin d → ℝ)) (P : Fin s → MvPolynomial (Fin k) ℝ)
    (R : MvPolynomial (Fin d) ℝ) (hR : R = rename ι (∏ j, P j))
    (c : ConnectedComponents {y : Fin d → ℝ | eval y R ≠ 0})
    (y₀ : Fin d → ℝ) (hy₀R : eval y₀ R ≠ 0) (hy₀_c : ConnectedComponents.mk ⟨y₀, hy₀R⟩ = c)
    [DecidablePred fun p : Fin d → ℝ ↦ ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c] :
    (P₀.filter fun p ↦ ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c) ⊆
      projCell ι P₀ P (fun j ↦ decide (0 < eval (projCoords ι y₀) (P j))) := by
  classical
  intro p hp; obtain ⟨hp0, _, hp_c⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hp0, fun j ↦ ?_⟩
  have heval_R (z : Fin d → ℝ) : eval z R = eval (projCoords ι z) (∏ l : Fin s, P l) :=
    hR ▸ eval_rename (⇑ι) z _
  have hsign := mem_connectedComponent_sign_preserve
    (fun z : {y : Fin d → ℝ | eval y R ≠ 0} ↦ eval (projCoords ι z.1) (P j))
    ((continuous_eval (p := P j)).comp
      ((continuous_pi fun j ↦ continuous_apply (ι j)).comp continuous_subtype_val))
    (fun z h0 ↦ z.2 (by rw [heval_R, map_prod]; exact prod_eq_zero (Finset.mem_univ j) h0))
    (ConnectedComponents.coe_eq_coe'.mp (hp_c.trans hy₀_c.symm))
  by_cases hj : 0 < eval (projCoords ι y₀) (P j)
  · simp only [decide_eq_true hj, ↓reduceIte]; exact hsign.1 hj
  · simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte]
    exact hsign.2 (lt_of_le_of_ne (not_lt.mp hj) fun h0 ↦
      hy₀R (by rw [heval_R, map_prod]; exact prod_eq_zero (Finset.mem_univ j) h0))

/-- Coordinate-subspace polynomial partitioning in `ℝ^d`: for any coordinate subset
`J : Finset (Fin d)` of cardinality `k ≥ 1`, finite point set `P₀ ⊆ ℝ^d`, and degree `D ≥ 1`,
there exists a nonzero polynomial `R` depending only on variables in `J`, of degree `≤ D`, whose
complement `ℝ^d \ Z(R)` has at most `2 * 3^k * D^k` connected components, each containing at most
`C₁ * |P₀| / D^k` points of `P₀`. -/
theorem subspace_point_polynomial_partitioning (d k : ℕ) (hk : 1 ≤ k) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (J : Finset (Fin d)), J.card = k → ∀ (P₀ : Finset (Fin d → ℝ)) (D : ℕ),
      1 ≤ D → ∃ R : MvPolynomial (Fin d) ℝ, R.vars ⊆ J ∧ R ≠ 0 ∧ R.totalDegree ≤ D ∧
        Nat.card (ConnectedComponents {y : Fin d → ℝ | eval y R ≠ 0}) ≤ 2 * 3 ^ k * D ^ k ∧
        ∀ c : ConnectedComponents {y : Fin d → ℝ | eval y R ≠ 0},
          let _ := Classical.decPred fun p : Fin d → ℝ ↦
            ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
          ((P₀.filter fun p ↦ ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤
            C₁ * (P₀.card : ℝ) / (D : ℝ) ^ k := by
  classical
  let C₁ : ℝ := ((4 * k ^ 2 : ℕ) : ℝ) ^ k
  refine ⟨C₁, one_le_pow₀ (by exact_mod_cast (by nlinarith : 1 ≤ 4 * k ^ 2)), fun J hJ P₀ D hD ↦ ?_⟩
  let ι : Fin k ↪ Fin d := (J.orderEmbOfFin hJ).toEmbedding
  let s : ℕ := if D < 2 * k ^ 2 then 0 else k * Nat.log 2 (D / (2 * k ^ 2))
  let D_step : ℕ → ℕ := fun j ↦ 2 * k * 2 ^ (j / k)
  have hchoose (j : ℕ) : 2 ^ j + 1 ≤ (D_step j + k).choose k := by
    have hdm := Nat.div_add_mod j k; have hml := Nat.mod_lt j hk
    have hexp : j + 1 ≤ (j / k + 1) * k := by
      have : (j / k + 1) * k = k * (j / k) + k := by ring
      omega
    have hcg := pow_le_choose_mul_add_aux (2 * 2 ^ (j / k)) k
    rw [show 2 * 2 ^ (j / k) * k + k = D_step j + k by dsimp [D_step]; ring] at hcg
    have h2j : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    refine h2j.trans ((Nat.pow_le_pow_right (by norm_num) hexp).trans ?_)
    rw [pow_mul, pow_succ']; exact (Nat.pow_le_pow_left (by omega) k).trans hcg
  obtain ⟨P, hP_ne, hP_deg, hP_cell⟩ := exists_projected_dyadic_step hk ι D_step
    (fun j ↦ Nat.mul_pos (by omega) (Nat.two_pow_pos _)) hchoose s P₀
  let R₀ : MvPolynomial (Fin k) ℝ := ∏ j : Fin s, P j
  have hR₀_ne : R₀ ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hP_ne j
  have hR₀_deg : R₀.totalDegree ≤ D := by
    by_cases hsmall : D < 2 * k ^ 2
    · have hs0 : s = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hsmall h
      have hFin : IsEmpty (Fin s) := ⟨fun j ↦ by have := j.isLt; omega⟩
      dsimp only [R₀]
      rw [Finset.univ_eq_empty_iff.mpr hFin, Finset.prod_empty, totalDegree_one]
      exact Nat.zero_le D
    · have hbig : 2 * k ^ 2 ≤ D := Nat.le_of_not_lt hsmall
      let m := Nat.log 2 (D / (2 * k ^ 2))
      have hs_eq : s = k * m := ite_eq_right_iff.mpr fun h ↦ absurd h hsmall
      have hsum_deg : R₀.totalDegree ≤ ∑ j ∈ range s, D_step j := by
        refine (Fin.sum_univ_eq_sum_range D_step s) ▸ ?_; clear hs_eq hbig hsmall; dsimp only [R₀]
        induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [prod_insert ha, sum_insert ha]
          exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP_deg a) ih)
      have hpow_le := Nat.pow_log_le_self 2 (Nat.div_pos hbig (by positivity)).ne'
      have hblk : ∑ j ∈ range (k * m), D_step j ≤ 2 * k ^ 2 * 2 ^ m := by
        rw [show ∑ j ∈ range (k * m), D_step j = 2 * k * ∑ j ∈ range (k * m), 2 ^ (j / k) by
          dsimp [D_step]; rw [← mul_sum]]
        exact (Nat.mul_le_mul_left _ (sum_pow_div_block_k_mul_aux k hk m)).trans_eq (by ring)
      exact hsum_deg.trans ((hs_eq ▸ hblk).trans ((Nat.mul_le_mul_left _ hpow_le).trans
        (Nat.mul_div_le D (2 * k ^ 2))))
  have hDk_pow : (D : ℝ) ^ k ≤ C₁ * (2 : ℝ) ^ s := by
    suffices hnat : D ^ k ≤ (4 * k ^ 2) ^ k * 2 ^ s by
      rw [show C₁ = (((4 * k ^ 2) ^ k : ℕ) : ℝ) from by push_cast [C₁]; rfl]; exact_mod_cast hnat
    by_cases hsmall : D < 2 * k ^ 2
    · dsimp only [s]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hsmall h, pow_zero, mul_one]
      exact Nat.pow_le_pow_left (by omega) k
    · let m := Nat.log 2 (D / (2 * k ^ 2))
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (D / (2 * k ^ 2))
      change D / (2 * k ^ 2) < 2 ^ (m + 1) at hlt
      have hdm := Nat.div_add_mod D (2 * k ^ 2)
      have hmod := Nat.mod_lt D (by positivity : 0 < 2 * k ^ 2)
      have hmul : 2 * k ^ 2 * 2 ^ (m + 1) = 4 * k ^ 2 * 2 ^ m := by rw [pow_succ]; ring
      have hD_lt : D < 4 * k ^ 2 * 2 ^ m := by nlinarith
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsmall,
        show k * Nat.log 2 (D / (2 * k ^ 2)) = m * k from mul_comm _ _, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hD_lt.le k
  let R := rename ι R₀
  refine ⟨R, (vars_rename (⇑ι) R₀).trans fun x hx ↦
      by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact orderEmbOfFin_mem J hJ j,
    fun h0 ↦ hR₀_ne (rename_injective (⇑ι) ι.injective (by simpa [R] using h0)),
    (totalDegree_rename_le (⇑ι) R₀).trans hR₀_deg, subspace_comp_bd hD ι R₀ hR₀_deg, fun c ↦ ?_⟩
  let F_c := P₀.filter fun p ↦ ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
  have hFc_eq : ∀ inst, @Finset.filter (Fin d → ℝ)
      (fun p ↦ ∃ hp : eval p R ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c) inst P₀ = F_c :=
    fun _ ↦ by ext p; simp [F_c]
  dsimp only; rw [hFc_eq]
  by_cases hemp : F_c.Nonempty
  · obtain ⟨y₀, hy₀_mem⟩ := hemp; obtain ⟨_, hy₀R, hy₀_c⟩ := Finset.mem_filter.mp hy₀_mem
    have h2s_card : (2 : ℝ) ^ s * (F_c.card : ℝ) ≤ (P₀.card : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (2 ^ s) (Finset.card_le_card
        (subspace_cell_subset_projCell ι P₀ P R rfl c y₀ hy₀R hy₀_c))).trans (hP_cell _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) ^ k)]
    exact (mul_le_mul_of_nonneg_left hDk_pow (Nat.cast_nonneg _)).trans
      ((by ring : (F_c.card : ℝ) * (C₁ * (2 : ℝ) ^ s) =
        C₁ * ((2 : ℝ) ^ s * (F_c.card : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left h2s_card (by positivity)))
  · rw [card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp), Nat.cast_zero]; positivity

/-! ### 3. Real-Trace Curve Slicing and Cell-Crossing Bounds -/

/-- For any irreducible complex plane curve `γ ⊆ ℂ²` not contained in the real zero locus
`Z_ℝ(Q) ⊆ ℝ⁴`, the intersection `(c2ToR4 '' γ) ∩ Z_ℝ(Q)` has semialgebraic dimension at most
`1`. -/
theorem semialgebraicDim_realTraceCurve_le_one {d : ℕ} {γ : Set (Fin 2 → ℂ)}
    (hγ : IsIrredAlgebraicPlaneCurve ℂ d γ) {Q : MvPolynomial (Fin 4) ℝ}
    (hproper : ∃ z ∈ γ, eval (c2ToR4 z) Q ≠ 0) :
    TauCeti.semialgebraicDim (c2ToR4 '' γ ∩ {x : Fin 4 → ℝ | eval x Q = 0}) ≤ 1 := by
  obtain ⟨g, hg_irr, _, rfl⟩ := hγ
  rcases (c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ∩
      {x : Fin 4 → ℝ | eval x Q = 0}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, TauCeti.semialgebraicDim_empty]; exact bot_le
  · obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hxQ⟩ := hne; obtain ⟨z₁, hz₁, hz1Q⟩ := hproper
    refine antiDiag_transport_semialgebraicDim_le_one hg_irr
      ⟨![z₀ 0, z₀ 1, star (z₀ 0), star (z₀ 1)],
        ⟨by change eval ![z₀ 0, z₀ 1] g = 0; rw [fin2_eta]; exact eval_of_mem_zl hz₀,
          eval_conjPoly_star (eval_of_mem_zl hz₀)⟩,
        by dsimp only [mem_ofPred_eq]; rw [eval_r4PolyToC4Poly, fin2_eta]
           dsimp only [mem_ofPred_eq] at hxQ; rw [hxQ, Complex.ofReal_zero]⟩
      ⟨![z₁ 0, z₁ 1, star (z₁ 0), star (z₁ 1)],
        by change eval ![z₁ 0, z₁ 1] g = 0; rw [fin2_eta]; exact eval_of_mem_zl hz₁,
        eval_conjPoly_star (eval_of_mem_zl hz₁),
        by rw [eval_r4PolyToC4Poly, fin2_eta]; exact Complex.ofReal_ne_zero.mpr hz1Q⟩

/-- Cell-crossing bound for the real-trace curve `(c2ToR4 '' γ) ∩ Z_ℝ(Q)` when `γ ⊄ Z_ℝ(Q)`. -/
theorem ncard_connectedComponents_realTraceCurve_inter_ne_zero_le
    {d D D₁ : ℕ} (hD₁ : 1 ≤ D₁) {γ : Set (Fin 2 → ℂ)} (hγ : IsIrredAlgebraicPlaneCurve ℂ d γ)
    {Q : MvPolynomial (Fin 4) ℝ} (hQ_deg : Q.totalDegree ≤ D)
    (hproper : ∃ z ∈ γ, eval (c2ToR4 z) Q ≠ 0) (R : MvPolynomial (Fin 4) ℝ)
    (hR_deg : R.totalDegree ≤ D₁) :
    ({c : ConnectedComponents {y : Fin 4 → ℝ | eval y R ≠ 0} |
      ∃ y ∈ c2ToR4 '' γ ∩ {x : Fin 4 → ℝ | eval x Q = 0},
      ∃ hy : eval y R ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard ≤
      2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 (max d D) * D₁ := by
  have hdim := semialgebraicDim_realTraceCurve_le_one hγ hproper
  obtain ⟨g, _, hg_deg, rfl⟩ := hγ
  let f : Fin 3 → MvPolynomial (Fin 4) ℝ := Fin.snoc (complexCurveToR4Variety g) Q
  have hf2 : f (Fin.last 2) = Q := Fin.snoc_last _ _
  have hfj : ∀ j : Fin 2, f j.castSucc = complexCurveToR4Variety g j :=
    fun j ↦ Fin.snoc_castSucc _ _ j
  have hV_eq : c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ∩ {x : Fin 4 → ℝ | eval x Q = 0} =
      TauCeti.affineZeroLocus f := by
    ext x; rw [mem_inter_iff, mem_zeroLocus_c2ToR4_iff, TauCeti.mem_affineZeroLocus,
      TauCeti.mem_affineZeroLocus, mem_ofPred_eq]
    exact ⟨fun ⟨hx1, hx2⟩ i ↦ Fin.lastCases (hf2 ▸ hx2) (fun j ↦ (hfj j) ▸ hx1 j) i,
      fun h ↦ ⟨fun j ↦ (hfj j) ▸ h j.castSucc, hf2 ▸ h (Fin.last 2)⟩⟩
  have hf_deg : ∀ i : Fin 3, (f i).totalDegree ≤ max d D := fun i ↦ by
    fin_cases i
    · exact ((hfj 0 ▸ totalDegree_complexCurveToR4Variety_le g 0).trans hg_deg).trans
        (le_max_left d D)
    · exact ((hfj 1 ▸ totalDegree_complexCurveToR4Variety_le g 1).trans hg_deg).trans
        (le_max_left d D)
    · change (f (Fin.last 2)).totalDegree ≤ max d D
      rw [hf2]; exact hQ_deg.trans (le_max_right d D)
  have hnc := ncard_connectedComponents_inter_ne_zero_le (by omega) f hf_deg (hV_eq ▸ hdim)
    hD₁ R hR_deg
  rwa [← hV_eq, pow_one] at hnc

end SubspacePartitioningAndSlicing

end PaperLib.PlanarIncidence.PolynomialPartitionCore
