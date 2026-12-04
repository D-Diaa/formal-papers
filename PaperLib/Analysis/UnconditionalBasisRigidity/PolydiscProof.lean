module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscBasis
public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicRigidity

/-!
# Proof of the Wojtaszczyk–Kalton–Lerner Polydisc Hardy UTAP Theorem

Combines Pillar A (`PolydiscBasis.isQuasiUnconditionalBasis_polydiscWavelet` and
`PolydiscTensor.exists_polydiscWavelet_dyadicSquareNorm_equiv`) with Pillar B
(`DyadicRigidity.hasUTAPQuasiUnconditionalBasis_of_dyadicSquareEquiv` and
`DyadicDecomposition.dyadicSquarePow_binarySplitEquiv`) to establish
`NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d)` for every `0 < p < 1`,
`1 ≤ d`, and `𝕜 ∈ {ℝ, ℂ}` acting via `NormedAlgebra 𝕜 ℂ`.
-/

open scoped Topology
open Filter Finset Set

noncomputable section

public section

namespace PolydiscHardy

/-! ### Section 1: Countable enumeration and local quasi-normed space witness -/

private lemma isBounded_iff_norm_le_local {p : ℝ} {d : ℕ} [Fact (0 < p)] {K : ℝ}
    (hK : 0 ≤ K) (hadd : ∀ f g : PolydiscHardy p d, ‖f + g‖ ≤ K * (‖f‖ + ‖g‖))
    (s : Set (PolydiscHardy p d)) :
    Bornology.IsBounded s ↔ ∃ R : ℝ, ∀ f ∈ s, ‖f‖ ≤ R := by
  rw [PolydiscHardy.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
    · exact ⟨0, by simp⟩
    · refine ⟨K * (C + ‖f₀‖), fun f hf ↦ ?_⟩
      have hEq : f = (f - f₀) + f₀ := by abel
      calc
        ‖f‖ = ‖(f - f₀) + f₀‖ := by rw [← hEq]
        _ ≤ K * (‖f - f₀‖ + ‖f₀‖) := hadd (f - f₀) f₀
        _ ≤ K * (C + ‖f₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hC f hf f₀ hf₀) le_rfl) hK
  · rintro ⟨R, hR⟩
    refine ⟨K * (R + R), fun f hf g hg ↦ ?_⟩
    have hEq : f - g = f + (-g) := by abel
    calc
      ‖f - g‖ = ‖f + (-g)‖ := by rw [hEq]
      _ ≤ K * (‖f‖ + ‖-g‖) := hadd f (-g)
      _ = K * (‖f‖ + ‖g‖) := by rw [PolydiscHardy.norm_neg]
      _ ≤ K * (R + R) := mul_le_mul_of_nonneg_left (add_le_add (hR f hf) (hR g hg)) hK

private lemma isQuasiNormedSpace_local (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (d : ℕ)
    [Fact (0 < p)] [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)]
    [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] (hp1 : p ≤ 1) :
    NormedSpace.IsQuasiNormedSpace 𝕜 (PolydiscHardy p d) ((2 : ℝ) ^ (1 / p - 1)) := by
  have hp : 0 < p := Fact.out
  have hK1 : 1 ≤ (2 : ℝ) ^ (1 / p - 1) :=
    Real.one_le_rpow one_le_two (sub_nonneg.mpr ((one_le_div hp).mpr hp1))
  exact (NormedSpace.isQuasiNormedSpace_iff _ _ _).mpr
    ⟨hK1, PolydiscHardy.norm_nonneg, fun _ ↦ PolydiscHardy.norm_eq_zero,
      PolydiscHardy.norm_algebraMap_smul, PolydiscHardy.norm_add_le hp1,
      PolydiscHardy.uniformity_hasBasis,
      isBounded_iff_norm_le_local (zero_le_one.trans hK1) (PolydiscHardy.norm_add_le hp1)⟩

/-- Any nonempty dimension `1 ≤ d` gives a bijection `DyadicRect d ≃ ℕ`. -/
def dyadicRectEquivNat {d : ℕ} (hd : 1 ≤ d) : DyadicRect d ≃ ℕ := by
  have hCountR : Countable (DyadicRect d) :=
    Function.Injective.countable
      (f := fun (R : DyadicRect d) (i : Fin d) ↦ ((R i).level, ((R i).pos : ℕ)))
      fun R₁ R₂ h ↦ by
        funext i
        have hi := Prod.mk.inj (congrFun h i)
        cases h1 : R₁ i with
        | mk l1 p1 =>
          cases h2 : R₂ i with
          | mk l2 p2 =>
            rw [h1, h2] at hi
            rcases hi with ⟨rfl, hp⟩
            congr 1
            exact Fin.ext hp
  have hInfR : Infinite (DyadicRect d) :=
    Infinite.of_injective (fun (n : ℕ) (_ : Fin d) ↦ (⟨n, ⟨0, by positivity⟩⟩ : DyadicInterval))
      fun a b h ↦ by simpa using congrArg (fun R : DyadicRect d ↦ (R ⟨0, hd⟩).level) h
  exact Classical.choice (@nonempty_equiv_of_countable (DyadicRect d) ℕ hCountR hInfR
    inferInstance inferInstance)

/-! ### Section 2: Complex and real UTAP proofs for `PolydiscHardy p d` (`0 < p < 1`, `1 ≤ d`) -/

/-- Complex Wojtaszczyk–Kalton–Lerner UTAP theorem for `PolydiscHardy p d`. -/
theorem hasUTAP_complex (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℂ (PolydiscHardy p d) := by
  have hp : 0 < p := Fact.out
  let e : DyadicRect d ≃ ℕ := dyadicRectEquivNat hd
  have hu := isQuasiUnconditionalBasis_polydiscWavelet p d hp1 e
  obtain ⟨c_u, hcu, C_u, hCu, heq⟩ := exists_polydiscWavelet_dyadicSquareNorm_equiv p d hp1
  refine hasUTAPQuasiUnconditionalBasis_of_dyadicSquareEquiv
    (isQuasiNormedSpace_local ℂ d hp1.le) hd hp hp1 hu e ⟨c_u, hcu, C_u, hCu, fun F a ↦ ?_⟩
  have hrew : (∑ R ∈ F, a R • polydiscWavelet p d hp1 (e.symm (e R))) =
      ∑ R ∈ F, a R • polydiscWavelet p d hp1 R :=
    Finset.sum_congr rfl fun R _ ↦ by rw [e.symm_apply_apply]
  simpa only [hrew] using heq F a

private def evenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | .inl k => 2 * k
    | .inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then .inl (n / 2) else .inr (n / 2)
  left_inv s := by
    cases s with
    | inl k => simp
    | inr k =>
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [hdiv]
  right_inv n := by
    by_cases h : n % 2 = 0 <;> simp [h] <;> omega

/-- Real Wojtaszczyk–Kalton–Lerner UTAP theorem for `PolydiscHardy p d`. -/
theorem hasUTAP_real (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis ℝ (PolydiscHardy p d) := by
  classical
  have hp : 0 < p := Fact.out
  let e : DyadicRect d ≃ ℕ := dyadicRectEquivNat hd
  let u : ℕ → PolydiscHardy p d := fun n ↦ polydiscWavelet p d hp1 (e.symm n)
  let eu : ℕ → (PolydiscHardy p d →L[ℂ] ℂ) :=
    fun n ↦ polydiscWaveletDual p d hp1 (e.symm n)
  have huC : NormedSpace.IsQuasiUnconditionalBasis u eu :=
    isQuasiUnconditionalBasis_polydiscWavelet p d hp1 e
  have huR : NormedSpace.IsQuasiUnconditionalBasis
      (NormedSpace.quasiRealBasis u) (NormedSpace.quasiRealDual eu) :=
    huC.real_of_complex (isQuasiNormedSpace_local ℂ d hp1.le)
  let eb : DyadicRect d ⊕ DyadicRect d ≃ DyadicRect d := binarySplitEquiv hd
  let eR : DyadicRect d ≃ ℕ := (eb.symm.trans (Equiv.sumCongr e e)).trans evenOddEquiv
  obtain ⟨c_p, C_p, hcp, hCp, hpow⟩ := exists_polydiscWavelet_dyadicSquarePow_equiv p d hp1
  refine hasUTAPQuasiUnconditionalBasis_of_dyadicSquareEquiv
    (isQuasiNormedSpace_local ℝ d hp1.le) hd hp hp1 huR eR
    ⟨(c_p / 8) ^ (1 / p), Real.rpow_pos_of_pos (by positivity) _,
      (4 * C_p) ^ (1 / p), Real.rpow_pos_of_pos (by positivity) _, fun F a ↦ ?_⟩
  let F₁ : Finset (DyadicRect d) :=
    (F.image eb.symm).biUnion fun s ↦ match s with | .inl R => {R} | .inr _ => ∅
  let F₂ : Finset (DyadicRect d) :=
    (F.image eb.symm).biUnion fun s ↦ match s with | .inl _ => ∅ | .inr R => {R}
  have hmem₁ : ∀ R, R ∈ F₁ ↔ eb (.inl R) ∈ F := fun R ↦ by
    simp only [F₁, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨Q, hQ, rfl⟩, hs⟩
      cases he : eb.symm Q with
      | inl R' =>
        rw [he] at hs
        have hR : R = R' := Finset.mem_singleton.mp hs
        subst hR
        simpa [← he] using hQ
      | inr R' =>
        rw [he] at hs
        simp at hs
    · intro hR
      exact ⟨.inl R, ⟨eb (.inl R), hR, eb.symm_apply_apply _⟩, Finset.mem_singleton_self R⟩
  have hmem₂ : ∀ R, R ∈ F₂ ↔ eb (.inr R) ∈ F := fun R ↦ by
    simp only [F₂, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨Q, hQ, rfl⟩, hs⟩
      cases he : eb.symm Q with
      | inl R' =>
        rw [he] at hs
        simp at hs
      | inr R' =>
        rw [he] at hs
        have hR : R = R' := Finset.mem_singleton.mp hs
        subst hR
        simpa [← he] using hQ
    · intro hR
      exact ⟨.inr R, ⟨eb (.inr R), hR, eb.symm_apply_apply _⟩, Finset.mem_singleton_self R⟩
  have hF_eq : F = F₁.image (fun R ↦ eb (.inl R)) ∪ F₂.image (fun R ↦ eb (.inr R)) := by
    ext Q
    simp only [Finset.mem_union, Finset.mem_image, hmem₁, hmem₂]
    constructor
    · intro hQ
      cases hs : eb.symm Q with
      | inl R =>
        have hRQ : eb (.inl R) = Q := by rw [← hs, eb.apply_symm_apply]
        exact Or.inl ⟨R, by rwa [hRQ], hRQ⟩
      | inr R =>
        have hRQ : eb (.inr R) = Q := by rw [← hs, eb.apply_symm_apply]
        exact Or.inr ⟨R, by rwa [hRQ], hRQ⟩
    · rintro (⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩) <;> exact hR
  have hdisj : Disjoint (F₁.image fun R ↦ eb (.inl R)) (F₂.image fun R ↦ eb (.inr R)) := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    obtain ⟨R₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨R₂, _, heq⟩ := Finset.mem_image.mp h2
    have hcontra := eb.injective heq
    cases hcontra
  let z : DyadicRect d → ℂ := fun R ↦
    ((if R ∈ F₁ then a (eb (.inl R)) else 0 : ℝ) : ℂ) +
      Complex.I * ((if R ∈ F₂ then a (eb (.inr R)) else 0 : ℝ) : ℂ)
  have hsum_eq :
      ∑ Q ∈ F, a Q • NormedSpace.quasiRealBasis u (eR Q) =
        ∑ R ∈ F₁ ∪ F₂, z R • polydiscWavelet p d hp1 R := by
    rw [hF_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj (eb.injective h)),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj (eb.injective h))]
    have h1 :
        ∑ R ∈ F₁, a (eb (.inl R)) • NormedSpace.quasiRealBasis u (eR (eb (.inl R))) =
          ∑ R ∈ F₁ ∪ F₂,
            ((if R ∈ F₁ then a (eb (.inl R)) else 0 : ℝ) : ℂ) •
              polydiscWavelet p d hp1 R := by
      have hterm : ∀ R ∈ F₁,
          a (eb (.inl R)) • NormedSpace.quasiRealBasis u (eR (eb (.inl R))) =
            ((if R ∈ F₁ then a (eb (.inl R)) else 0 : ℝ) : ℂ) •
              polydiscWavelet p d hp1 R := fun R hR ↦ by
        have heR1 : eR (eb (.inl R)) = 2 * e R := by
          dsimp only [eR, evenOddEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
          simp
        rw [heR1, NormedSpace.quasiRealBasis_even, ite_eq_left hR, ← algebraMap_smul ℂ]
        simp [u]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset Finset.subset_union_left fun R _ hnot ↦ ?_
      rw [ite_eq_right hnot, Complex.ofReal_zero, zero_smul]
    have h2 :
        ∑ R ∈ F₂, a (eb (.inr R)) • NormedSpace.quasiRealBasis u (eR (eb (.inr R))) =
          ∑ R ∈ F₁ ∪ F₂,
            (Complex.I * ((if R ∈ F₂ then a (eb (.inr R)) else 0 : ℝ) : ℂ)) •
              polydiscWavelet p d hp1 R := by
      have hterm : ∀ R ∈ F₂,
          a (eb (.inr R)) • NormedSpace.quasiRealBasis u (eR (eb (.inr R))) =
            (Complex.I * ((if R ∈ F₂ then a (eb (.inr R)) else 0 : ℝ) : ℂ)) •
              polydiscWavelet p d hp1 R := fun R hR ↦ by
        have heR2 : eR (eb (.inr R)) = 2 * e R + 1 := by
          dsimp only [eR, evenOddEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
          simp
        rw [heR2, NormedSpace.quasiRealBasis_odd, ite_eq_left hR, ← algebraMap_smul ℂ,
          mul_comm Complex.I, mul_smul]
        simp [u]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset Finset.subset_union_right fun R _ hnot ↦ ?_
      rw [ite_eq_right hnot, Complex.ofReal_zero, mul_zero, zero_smul]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ ↦ (add_smul _ _ _).symm
  let w₁ : DyadicRect d → ℝ := fun R ↦ ‖a (eb (.inl R))‖
  let w₂ : DyadicRect d → ℝ := fun R ↦ ‖a (eb (.inr R))‖
  have hz_sq : ∀ R : DyadicRect d,
      ‖z R‖ ^ 2 =
        (if R ∈ F₁ then w₁ R ^ 2 else 0) + (if R ∈ F₂ then w₂ R ^ 2 else 0) := by
    intro R
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (z R).re = if R ∈ F₁ then a (eb (.inl R)) else 0 := by
      simp [z]
    have him : (z R).im = if R ∈ F₂ then a (eb (.inr R)) else 0 := by
      simp [z]
    rw [hre, him]
    split_ifs <;> simp [w₁, w₂, Real.norm_eq_abs, sq]
  set L : ℕ :=
    max (DyadicRect.maxLevel (F₁ ∪ F₂)) (max (DyadicRect.maxLevel F₁) (DyadicRect.maxLevel F₂))
  have hL12 : DyadicRect.maxLevel (F₁ ∪ F₂) ≤ L := le_max_left _ _
  have hL1 : DyadicRect.maxLevel F₁ ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL2 : DyadicRect.maxLevel F₂ ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsq_add : ∀ x : Fin d → Fin (2 ^ L),
      dyadicSqAt p (F₁ ∪ F₂) (fun R ↦ ‖z R‖) L x =
        dyadicSqAt p F₁ w₁ L x + dyadicSqAt p F₂ w₂ L x := fun x ↦ by
    rw [dyadicSqAt_def, dyadicSqAt_def, dyadicSqAt_def]
    have hs1 : ∑ R ∈ F₁ ∪ F₂,
        (if R.memGrid x then (if R ∈ F₁ then w₁ R ^ 2 else 0) * R.vol ^ (-(2 / p)) else 0) =
        ∑ R ∈ F₁, if R.memGrid x then w₁ R ^ 2 * R.vol ^ (-(2 / p)) else 0 := by
      trans ∑ R ∈ F₁,
          if R.memGrid x then (if R ∈ F₁ then w₁ R ^ 2 else 0) * R.vol ^ (-(2 / p)) else 0
      · symm
        refine Finset.sum_subset Finset.subset_union_left fun R _ hnot ↦ ?_
        rw [ite_eq_right hnot, zero_mul, ite_self]
      · exact Finset.sum_congr rfl fun R hR ↦ by rw [ite_eq_left hR]
    have hs2 : ∑ R ∈ F₁ ∪ F₂,
        (if R.memGrid x then (if R ∈ F₂ then w₂ R ^ 2 else 0) * R.vol ^ (-(2 / p)) else 0) =
        ∑ R ∈ F₂, if R.memGrid x then w₂ R ^ 2 * R.vol ^ (-(2 / p)) else 0 := by
      trans ∑ R ∈ F₂,
          if R.memGrid x then (if R ∈ F₂ then w₂ R ^ 2 else 0) * R.vol ^ (-(2 / p)) else 0
      · symm
        refine Finset.sum_subset Finset.subset_union_right fun R _ hnot ↦ ?_
        rw [ite_eq_right hnot, zero_mul, ite_self]
      · exact Finset.sum_congr rfl fun R hR ↦ by rw [ite_eq_left hR]
    rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [hz_sq R]
    split_ifs <;> ring
  have hpow_union_low :
      (2 : ℝ)⁻¹ * (dyadicSquarePow p F₁ w₁ + dyadicSquarePow p F₂ w₂) ≤
        dyadicSquarePow p (F₁ ∪ F₂) (fun R ↦ ‖z R‖) := by
    rw [dyadicSquarePow_eq_gridAvg p F₁ w₁ hL1, dyadicSquarePow_eq_gridAvg p F₂ w₂ hL2,
      dyadicSquarePow_eq_gridAvg p (F₁ ∪ F₂) (fun R ↦ ‖z R‖) hL12,
      ← dyadicGridAvg_add, ← dyadicGridAvg_const_mul]
    refine dyadicGridAvg_mono L fun x ↦ ?_
    rw [hsq_add x]
    have hA : (dyadicSqAt p F₁ w₁ L x) ^ (p / 2) ≤
        (dyadicSqAt p F₁ w₁ L x + dyadicSqAt p F₂ w₂ L x) ^ (p / 2) :=
      Real.rpow_le_rpow (dyadicSqAt_nonneg _ _ _ _ _)
        (le_add_of_nonneg_right (dyadicSqAt_nonneg _ _ _ _ _)) (half_pos hp).le
    have hB : (dyadicSqAt p F₂ w₂ L x) ^ (p / 2) ≤
        (dyadicSqAt p F₁ w₁ L x + dyadicSqAt p F₂ w₂ L x) ^ (p / 2) :=
      Real.rpow_le_rpow (dyadicSqAt_nonneg _ _ _ _ _)
        (le_add_of_nonneg_left (dyadicSqAt_nonneg _ _ _ _ _)) (half_pos hp).le
    linarith
  have hpow_union_high :
      dyadicSquarePow p (F₁ ∪ F₂) (fun R ↦ ‖z R‖) ≤
        dyadicSquarePow p F₁ w₁ + dyadicSquarePow p F₂ w₂ := by
    rw [dyadicSquarePow_eq_gridAvg p F₁ w₁ hL1, dyadicSquarePow_eq_gridAvg p F₂ w₂ hL2,
      dyadicSquarePow_eq_gridAvg p (F₁ ∪ F₂) (fun R ↦ ‖z R‖) hL12,
      ← dyadicGridAvg_add]
    refine dyadicGridAvg_mono L fun x ↦ ?_
    rw [hsq_add x]
    exact Real.rpow_add_le_add_rpow (dyadicSqAt_nonneg _ _ _ _ _)
      (dyadicSqAt_nonneg _ _ _ _ _) (half_pos hp).le (by linarith)
  have hbin := dyadicSquarePow_binarySplitEquiv hd hp (by linarith) F₁ F₂ (fun Q ↦ ‖a Q‖)
  rw [← hF_eq] at hbin
  have hnorm_p_low :
      (c_p / 8) * dyadicSquarePow p F (fun Q ↦ ‖a Q‖) ≤
        ‖∑ Q ∈ F, a Q • NormedSpace.quasiRealBasis u (eR Q)‖ ^ p := by
    rw [hsum_eq]
    have h1 := (hpow (F₁ ∪ F₂) z).1
    have h2 : dyadicSquarePow p F (fun Q ↦ ‖a Q‖) ≤
        4 * (dyadicSquarePow p F₁ w₁ + dyadicSquarePow p F₂ w₂) := hbin.2
    nlinarith [hcp]
  have hnorm_p_high :
      ‖∑ Q ∈ F, a Q • NormedSpace.quasiRealBasis u (eR Q)‖ ^ p ≤
        (4 * C_p) * dyadicSquarePow p F (fun Q ↦ ‖a Q‖) := by
    rw [hsum_eq]
    have h1 := (hpow (F₁ ∪ F₂) z).2
    have h2 : (4 : ℝ)⁻¹ * (dyadicSquarePow p F₁ w₁ + dyadicSquarePow p F₂ w₂) ≤
        dyadicSquarePow p F (fun Q ↦ ‖a Q‖) := hbin.1
    nlinarith [hCp]
  have hsq_id : (dyadicSquarePow p F (fun Q ↦ ‖a Q‖)) ^ (1 / p) =
      dyadicSquareNorm p F (fun Q ↦ ‖a Q‖) := by
    rw [← dyadicSquareNorm_rpow hp, ← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _),
      mul_one_div_cancel hp.ne', Real.rpow_one]
  constructor
  · have h := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (dyadicSquarePow_nonneg _ _ _)) hnorm_p_low
      (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (by positivity) (dyadicSquarePow_nonneg _ _ _), hsq_id,
      norm_rpow_inv_rpow] at h
    exact h
  · have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hnorm_p_high
      (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (by positivity) (dyadicSquarePow_nonneg _ _ _), hsq_id,
      norm_rpow_inv_rpow] at h
    exact h

/-! ### Section 3: General `RCLike 𝕜` transfer via isometric ring equivalence -/

private lemma continuous_of_isometric_ringEquiv {𝕜 𝔽 : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝔽]
    (φ : 𝕜 ≃+* 𝔽) (hiso : ∀ c : 𝕜, ‖φ c‖ = ‖c‖) : Continuous φ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  rw [← map_sub, hiso]
  exact hy

private lemma hasUTAP_of_isoRingEquiv {𝕜 𝔽 X : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝔽]
    [AddCommGroup X] [Module 𝕜 X] [Module 𝔽 X] [Norm X] [TopologicalSpace X]
    (φ : 𝕜 ≃+* 𝔽) (hiso : ∀ c : 𝕜, ‖φ c‖ = ‖c‖)
    (hsmul : ∀ (c : 𝕜) (x : X), c • x = (φ c) • x)
    (hUTAP : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝔽 X) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 X := by
  have hiso_symm : ∀ a : 𝔽, ‖φ.symm a‖ = ‖a‖ := fun a ↦ by
    rw [← hiso (φ.symm a), φ.apply_symm_apply]
  have hcont_φ : Continuous φ := continuous_of_isometric_ringEquiv φ hiso
  have hcont_symm : Continuous φ.symm := continuous_of_isometric_ringEquiv φ.symm hiso_symm
  let toF : (X →L[𝕜] 𝕜) → (X →L[𝔽] 𝔽) := fun e ↦
    { toFun := fun x ↦ φ (e x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        rw [← φ.apply_symm_apply a, ← hsmul (φ.symm a) x, map_smul, smul_eq_mul, map_mul,
          φ.apply_symm_apply, RingHom.id_apply, smul_eq_mul]
      cont := hcont_φ.comp e.continuous }
  let toK : (X →L[𝔽] 𝔽) → (X →L[𝕜] 𝕜) := fun e ↦
    { toFun := fun x ↦ φ.symm (e x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [hsmul c x, map_smul, smul_eq_mul, map_mul, φ.symm_apply_apply,
          RingHom.id_apply, smul_eq_mul]
      cont := hcont_symm.comp e.continuous }
  have hbasis_toF : ∀ {u : ℕ → X} {e : ℕ → (X →L[𝕜] 𝕜)},
      NormedSpace.IsNormalizedQuasiUnconditionalBasis u e →
      NormedSpace.IsNormalizedQuasiUnconditionalBasis u (fun n ↦ toF (e n)) := by
    intro u e hu
    rw [NormedSpace.isNormalizedQuasiUnconditionalBasis_iff,
      NormedSpace.isQuasiUnconditionalBasis_iff] at hu ⊢
    rcases hu with ⟨⟨hbio, hsum, K, hK1, hmult⟩, hnorm⟩
    refine ⟨⟨fun i j ↦ ?_, fun x ↦ ?_, K, hK1, fun x σ β hβ ↦ ?_⟩, hnorm⟩
    · change φ (e i (u j)) = if i = j then 1 else 0
      rw [hbio i j]
      split_ifs <;> simp
    · have hfun : (fun i ↦ (toF (e i) x) • u i) = fun i ↦ (e i x) • u i :=
        funext fun i ↦ (hsmul (e i x) (u i)).symm
      rw [hfun]
      exact hsum x
    · have hβ' : ∀ i ∈ σ, ‖φ.symm (β i)‖ ≤ 1 := fun i hi ↦ by
        rw [hiso_symm]; exact hβ i hi
      have hrew : (∑ i ∈ σ, (β i * toF (e i) x) • u i) =
          ∑ i ∈ σ, (φ.symm (β i) * e i x) • u i :=
        Finset.sum_congr rfl fun i _ ↦ by
          change (β i * φ (e i x)) • u i = (φ.symm (β i) * e i x) • u i
          rw [hsmul, map_mul, φ.apply_symm_apply]
      rw [hrew]
      exact hmult x σ (fun i ↦ φ.symm (β i)) hβ'
  have hbasis_toK : ∀ {u : ℕ → X} {e : ℕ → (X →L[𝔽] 𝔽)},
      NormedSpace.IsNormalizedQuasiUnconditionalBasis u e →
      NormedSpace.IsNormalizedQuasiUnconditionalBasis u (fun n ↦ toK (e n)) := by
    intro u e hu
    rw [NormedSpace.isNormalizedQuasiUnconditionalBasis_iff,
      NormedSpace.isQuasiUnconditionalBasis_iff] at hu ⊢
    rcases hu with ⟨⟨hbio, hsum, K, hK1, hmult⟩, hnorm⟩
    refine ⟨⟨fun i j ↦ ?_, fun x ↦ ?_, K, hK1, fun x σ β hβ ↦ ?_⟩, hnorm⟩
    · change φ.symm (e i (u j)) = if i = j then 1 else 0
      rw [hbio i j]
      split_ifs <;> simp
    · have hfun : (fun i ↦ (toK (e i) x) • u i) = fun i ↦ (e i x) • u i :=
        funext fun i ↦ by
          change (φ.symm (e i x)) • u i = (e i x) • u i
          rw [hsmul, φ.apply_symm_apply]
      rw [hfun]
      exact hsum x
    · have hβ' : ∀ i ∈ σ, ‖φ (β i)‖ ≤ 1 := fun i hi ↦ by
        rw [hiso]; exact hβ i hi
      have hrew : (∑ i ∈ σ, (β i * toK (e i) x) • u i) =
          ∑ i ∈ σ, (φ (β i) * e i x) • u i :=
        Finset.sum_congr rfl fun i _ ↦ by
          change (β i * φ.symm (e i x)) • u i = (φ (β i) * e i x) • u i
          rw [hsmul, map_mul, φ.apply_symm_apply]
      rw [hrew]
      exact hmult x σ (fun i ↦ φ (β i)) hβ'
  rw [NormedSpace.hasUTAPQuasiUnconditionalBasis_iff] at hUTAP ⊢
  rcases hUTAP with ⟨⟨u₀, e₀, hu₀⟩, huniq⟩
  refine ⟨⟨u₀, fun n ↦ toK (e₀ n), hbasis_toK hu₀⟩, fun u v eu ev hu hv ↦ ?_⟩
  obtain ⟨π, hπ⟩ := huniq u v (fun n ↦ toF (eu n)) (fun n ↦ toF (ev n))
    (hbasis_toF hu) (hbasis_toF hv)
  refine ⟨π, ?_⟩
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff] at hπ ⊢
  rcases hπ with ⟨⟨C₁, hC₁, hdom₁⟩, ⟨C₂, hC₂, hdom₂⟩⟩
  refine ⟨⟨C₁, hC₁, fun s a ↦ ?_⟩, ⟨C₂, hC₂, fun s a ↦ ?_⟩⟩
  · have h1 : (∑ n ∈ s, a n • u n) = ∑ n ∈ s, (φ (a n)) • u n :=
      Finset.sum_congr rfl fun n _ ↦ hsmul (a n) (u n)
    have h2 : (∑ n ∈ s, a n • (v ∘ π) n) = ∑ n ∈ s, (φ (a n)) • (v ∘ π) n :=
      Finset.sum_congr rfl fun n _ ↦ hsmul (a n) ((v ∘ π) n)
    rw [h1, h2]
    exact hdom₁ s (fun n ↦ φ (a n))
  · have h1 : (∑ n ∈ s, a n • u n) = ∑ n ∈ s, (φ (a n)) • u n :=
      Finset.sum_congr rfl fun n _ ↦ hsmul (a n) (u n)
    have h2 : (∑ n ∈ s, a n • (v ∘ π) n) = ∑ n ∈ s, (φ (a n)) • (v ∘ π) n :=
      Finset.sum_congr rfl fun n _ ↦ hsmul (a n) ((v ∘ π) n)
    rw [h1, h2]
    exact hdom₂ s (fun n ↦ φ (a n))

private lemma algebraMap_ofReal_eq (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] (r : ℝ) :
    algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 r) = (r : ℂ) := by
  let f : ℝ →+* ℂ := (algebraMap 𝕜 ℂ).comp (algebraMap ℝ 𝕜)
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    change ‖algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 y) -
      algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 x)‖ < ε
    rw [← map_sub, ← map_sub, norm_algebraMap', RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
      ← Real.norm_eq_abs]
    exact hy
  have heq : (f : ℝ → ℂ) = (Complex.ofReal : ℝ → ℂ) := by
    refine Rat.denseRange_cast.equalizer hf_cont Complex.continuous_ofReal ?_
    ext q
    simp [f]
  exact congrFun heq r

/-- Complete proof under standard Lean axioms of
`PolydiscHardy.wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis`. -/
theorem wojtaszczyk_kalton_hasUTAPQuasiUnconditionalBasis_proof
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)]
    [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d) := by
  rcases RCLike.I_mul_I (K := 𝕜) with hI0 | hI1
  · let φ : 𝕜 ≃+* ℝ :=
      { toFun := fun c ↦ RCLike.re c
        invFun := fun r ↦ algebraMap ℝ 𝕜 r
        left_inv := fun c ↦ by
          dsimp only
          have h := RCLike.re_add_im c
          rw [hI0, mul_zero, add_zero] at h
          rw [RCLike.algebraMap_eq_ofReal, h]
        right_inv := fun r ↦ by
          dsimp only
          rw [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
        map_mul' := fun c₁ c₂ ↦ by
          have h1 : c₁ = ((RCLike.re c₁ : ℝ) : 𝕜) := by
            have h := RCLike.re_add_im c₁; rw [hI0, mul_zero, add_zero] at h; exact h.symm
          have h2 : c₂ = ((RCLike.re c₂ : ℝ) : 𝕜) := by
            have h := RCLike.re_add_im c₂; rw [hI0, mul_zero, add_zero] at h; exact h.symm
          conv_lhs => rw [h1, h2]
          rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
        map_add' := fun c₁ c₂ ↦ map_add RCLike.re c₁ c₂ }
    have hiso : ∀ c : 𝕜, ‖φ c‖ = ‖c‖ := fun c ↦ by
      have hc : c = ((RCLike.re c : ℝ) : 𝕜) := by
        have h := RCLike.re_add_im c; rw [hI0, mul_zero, add_zero] at h; exact h.symm
      conv_rhs => rw [hc]
      change ‖RCLike.re c‖ = ‖((RCLike.re c : ℝ) : 𝕜)‖
      rw [RCLike.norm_ofReal, Real.norm_eq_abs]
    have hsmul : ∀ (c : 𝕜) (x : PolydiscHardy p d), c • x = (φ c) • x := fun c x ↦ by
      have hc : c = algebraMap ℝ 𝕜 (RCLike.re c) := by
        have h := RCLike.re_add_im c
        rw [hI0, mul_zero, add_zero] at h
        rw [RCLike.algebraMap_eq_ofReal, h]
      calc
        c • x = (algebraMap 𝕜 ℂ c) • x := (algebraMap_smul ℂ c x).symm
        _ = (algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 (RCLike.re c))) • x :=
          congrArg (fun a : 𝕜 ↦ (algebraMap 𝕜 ℂ a) • x) hc
        _ = ((RCLike.re c : ℝ) : ℂ) • x := by rw [algebraMap_ofReal_eq 𝕜 (RCLike.re c)]
        _ = (φ c) • x := algebraMap_smul ℂ (RCLike.re c) x
    exact hasUTAP_of_isoRingEquiv φ hiso hsmul (hasUTAP_real p d hp1 hd)
  · set α : ℂ := algebraMap 𝕜 ℂ RCLike.I
    have hα_sq : α * α = -1 := by
      change algebraMap 𝕜 ℂ RCLike.I * algebraMap 𝕜 ℂ RCLike.I = -1
      rw [← map_mul, hI1, map_neg, map_one]
    have hα_cases : α = Complex.I ∨ α = -Complex.I := by
      have hfac : (α - Complex.I) * (α + Complex.I) = 0 := by
        calc
          (α - Complex.I) * (α + Complex.I) = α * α - Complex.I * Complex.I := by ring
          _ = -1 - (-1) := by rw [hα_sq, Complex.I_mul_I]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    let s : ℝ := if α = Complex.I then 1 else -1
    have hsα : (s : ℂ) * α = Complex.I := by
      dsimp only [s]
      rcases hα_cases with h1 | h2
      · simp [h1]
      · have hne : α ≠ Complex.I := by
          rw [h2]
          intro h
          have : Complex.I + Complex.I = 0 := by
            have := congrArg (fun z : ℂ ↦ z + Complex.I) h
            simpa using this.symm
          have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination this
          exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)
        rw [ite_eq_right hne, h2]
        simp
    have hright : ∀ z : ℂ,
        algebraMap 𝕜 ℂ
          (algebraMap ℝ 𝕜 z.re + algebraMap ℝ 𝕜 (s * z.im) * RCLike.I) = z := by
      intro z
      rw [map_add, map_mul, algebraMap_ofReal_eq 𝕜 z.re, algebraMap_ofReal_eq 𝕜 (s * z.im),
        Complex.ofReal_mul]
      change (z.re : ℂ) + (s : ℂ) * (z.im : ℂ) * α = z
      calc
        (z.re : ℂ) + (s : ℂ) * (z.im : ℂ) * α
          = (z.re : ℂ) + (z.im : ℂ) * ((s : ℂ) * α) := by ring
        _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by rw [hsα]
        _ = z := Complex.re_add_im z
    let φ : 𝕜 ≃+* ℂ :=
      { toFun := fun c ↦ algebraMap 𝕜 ℂ c
        invFun := fun z ↦ algebraMap ℝ 𝕜 z.re + algebraMap ℝ 𝕜 (s * z.im) * RCLike.I
        left_inv := fun c ↦
          (RingHom.injective (algebraMap 𝕜 ℂ)) (hright (algebraMap 𝕜 ℂ c))
        right_inv := hright
        map_mul' := fun c₁ c₂ ↦ map_mul (algebraMap 𝕜 ℂ) c₁ c₂
        map_add' := fun c₁ c₂ ↦ map_add (algebraMap 𝕜 ℂ) c₁ c₂ }
    have hiso : ∀ c : 𝕜, ‖φ c‖ = ‖c‖ := fun c ↦ norm_algebraMap' ℂ c
    have hsmul : ∀ (c : 𝕜) (x : PolydiscHardy p d), c • x = (φ c) • x := fun c x ↦
      (algebraMap_smul ℂ c x).symm
    exact hasUTAP_of_isoRingEquiv φ hiso hsmul (hasUTAP_complex p d hp1 hd)

end PolydiscHardy

end
