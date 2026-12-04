/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.BinarySymPow
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import TauCeti.Analysis.Polynomial.SupNorm.Factor
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume
public import TauCeti.RingTheory.Polynomial.GaussNorm

/-!
# Symmetric-Power Absolute Minkowski First Minimum in `K²`

Applies Minkowski's convex body theorem to the `(d + 1)`-dimensional symmetric-power approximation
domain over a number field `K`, factors the resulting binary form over its splitting field `E / K`,
and combines the non-archimedean Gauss-norm identity with Gelfond's archimedean `supNorm` product
bound to establish Roy–Thunder's first minimum `exists_twistedHeight_le_of_fin_two`:
for every `ε > 0`, there exist a finite extension `E / K` (in the same universe) and a nonzero
vector `x ∈ E²` with `twistedHeight_E x ≤ (2 + ε) * twistedSubspaceDet L c Q ⊤ ^ (1 / 2)`.
-/

public section

noncomputable section

open Module MeasureTheory TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open IsDedekindDomain
open scoped NumberField Matrix Polynomial

namespace NumberField

universe u

private theorem finite_range_of_out_eq {α β : Type*} {S : Finset α} {f : α → β} {f₀ : β}
    (hf : ∀ v ∉ S, f v = f₀) : (Set.range f).Finite := by
  refine ((S.finite_toSet.image f).insert f₀).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ S
  · exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩
  · left
    exact hf v hv

/-! ### Absolute Minkowski first minimum in `K²` -/

section FinTwo

/-- Helper: `w.mult / [E : ℚ] = (v.mult / [K : ℚ]) * (localDeg K (Sum.inr w) / [E : K])` for
an infinite place `w` of `E` lying over `v = w.comap (algebraMap K E)`. -/
private theorem infinitePlace_mult_div_finrank_eq {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (w : InfinitePlace E) :
    (w.mult : ℝ) / Module.finrank ℚ E =
      ((w.comap (algebraMap K E)).mult : ℝ) / Module.finrank ℚ K *
        ((localDeg K (Sum.inr w) : ℝ) / Module.finrank K E) := by
  have h2 := normAbs_algebraMap (K := K) (E := E) (Sum.inr w) (2 : K)
  rw [map_ofNat, normAbs_inr, placeDown_inr, normAbs_inr,
    ← Real.rpow_mul (apply_nonneg _ _)] at h2
  have hw2 : w (2 : E) = 2 := by
    rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
    norm_num
  have hv2 : (w.comap (algebraMap K E)) (2 : K) = 2 := by
    rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
    norm_num
  rw [hw2, hv2] at h2
  exact (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp h2

/-- Evaluation of a binary form at `(U, 1)` in `E[X]`. -/
private theorem aeval_binForm_X_one {E : Type*} [CommRing E] (d : ℕ) (b : Fin (d + 1) → E) :
    MvPolynomial.aeval ![Polynomial.X, (1 : E[X])] (binForm d b) =
      ∑ i : Fin (d + 1), Polynomial.C (b i) * Polynomial.X ^ i.val := by
  rw [binForm_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, symPowBasis_def, map_mul, map_pow, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp [Polynomial.algebraMap_eq]

/-- Helper: Minkowski's convex body theorem applied directly to `approxDomain`. -/
private theorem exists_ne_zero_mem_approxDomain {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Module.Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (hvol : (2 : ℝ) ^ (Fintype.card ι * Module.finrank ℚ K) ≤
      approxConst S₀ L /
        (∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ Fintype.card ι) *
        Q ^ approxWeight S₀ c) :
    ∃ x : ι → K, x ≠ 0 ∧ x ∈ approxDomain S₀ L c Q := by
  classical
  let Λ : Submodule (𝓞 K) (ι → K) := approxModule S₀ L c Q
  let _ : DiscreteTopology Λ.mixedImage := discreteTopology_mixedImage_approxModule hLFin c Q
  let _ : IsZLattice ℝ Λ.mixedImage := isZLattice_mixedImage_approxModule hLFin c hQ.ne'
  let bZ := Module.Free.chooseBasis ℤ Λ.mixedImage
  have hfund : IsAddFundamentalDomain Λ.mixedImage.toAddSubgroup
      (ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ)) volume :=
    ZLattice.isAddFundamentalDomain bZ volume
  have hfinrank : Module.finrank ℝ (ι → mixedSpace K) = Fintype.card ι * Module.finrank ℚ K := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mixedEmbedding.finrank]
  have hcov_pos : 0 < ZLattice.covolume Λ.mixedImage := ZLattice.covolume_pos Λ.mixedImage volume
  have hratio := hvol.trans (le_volume_div_covolume hLInf hLFin c hQ)
  have hreal_le : ZLattice.covolume Λ.mixedImage * (2 : ℝ) ^ (Fintype.card ι * Module.finrank ℚ K) ≤
      volume.real (approxBody L c Q) := by
    rwa [le_div_iff₀ hcov_pos, mul_comm] at hratio
  have hF_eq : volume (ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume Λ.mixedImage) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ.mixedImage volume hfund,
      ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
  have hB_eq : volume (approxBody L c Q) = ENNReal.ofReal (volume.real (approxBody L c Q)) :=
    (ofReal_measureReal
      (isCompact_approxBody hLInf c Q).measure_lt_top.ne).symm
  have hmeas_le : volume (ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ)) *
        2 ^ Module.finrank ℝ (ι → mixedSpace K) ≤ volume (approxBody L c Q) := by
    rw [hF_eq, hB_eq, hfinrank]
    have h2 : (2 : ENNReal) ^ (Fintype.card ι * Module.finrank ℚ K) =
        ENNReal.ofReal ((2 : ℝ) ^ (Fintype.card ι * Module.finrank ℚ K)) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul hcov_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have _ : Countable Λ.mixedImage.toAddSubgroup :=
    inferInstanceAs (Countable Λ.mixedImage)
  have _ : Nontrivial (ι → mixedSpace K) := by
    let _ : Inhabited ι := Classical.inhabited_of_nonempty inferInstance
    have : Nontrivial (mixedSpace K) :=
      Module.nontrivial_of_finrank_pos (by rw [mixedEmbedding.finrank]; exact Module.finrank_pos)
    exact Pi.nontrivial
  obtain ⟨⟨v, hv⟩, hv0, hvBody⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      hfund (fun _ hx ↦ neg_mem_approxBody hx) (convex_approxBody L c Q)
      (isCompact_approxBody hLInf c Q) hmeas_le
  obtain ⟨x, hxMod, rfl⟩ := Submodule.mem_mixedImage.mp hv
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    subst hx0
    exact hv0 (Subtype.ext (funext fun _ ↦ map_zero _))
  · rw [approxDomain_eq S₀ L c hQ.le]
    exact ⟨hxMod, hvBody⟩

/-- Local product bound over `d` roots at a finite place `q` of `E`, via Gauss norm. -/
private theorem prod_twistedLocalHeight_inl_le_one {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {d : ℕ}
    {L : Place K → Fin 2 → Fin 2 → K} {c : Place K → Fin 2 → ℝ} {Q : ℝ} (hQ : 0 < Q)
    (q : HeightOneSpectrum (𝓞 E))
    {b : Fin (d + 1) → E} {x : Fin d → Fin 2 → E}
    (hpoly : ∑ i : Fin (d + 1), Polynomial.C (b i) * Polynomial.X ^ i.val =
      ∏ r : Fin d,
        (Polynomial.C (-(liftForms K E L (Sum.inl q) 1 ⬝ᵥ x r)) * Polynomial.X +
          Polynomial.C (liftForms K E L (Sum.inl q) 0 ⬝ᵥ x r)))
    (hb : ∀ i : Fin (d + 1),
      normAbs (Sum.inl q) (b i) ≤
        Q ^ ((i.val : ℝ) * liftWeights K E c (Sum.inl q) 1 +
          ((d - i.val : ℕ) : ℝ) * liftWeights K E c (Sum.inl q) 0)) :
    ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inl q) (x r) ≤
      1 := by
  let c0 := liftWeights K E c (Sum.inl q) 0
  let c1 := liftWeights K E c (Sum.inl q) 1
  let v : AbsoluteValue E ℝ := HeightOneSpectrum.adicAbv E q
  have hna : IsNonarchimedean v := HeightOneSpectrum.isNonarchimedean_adicAbv E q
  let Rq : ℝ := Q ^ ((Module.finrank ℚ E : ℝ) * (c0 - c1))
  have hRq_pos : 0 < Rq := Real.rpow_pos_of_pos hQ _
  let g (r : Fin d) : E[X] :=
    Polynomial.C (-(liftForms K E L (Sum.inl q) 1 ⬝ᵥ x r)) * Polynomial.X +
      Polynomial.C (liftForms K E L (Sum.inl q) 0 ⬝ᵥ x r)
  have hgauss_prod : (∏ r : Fin d, g r).gaussNorm v Rq = ∏ r : Fin d, (g r).gaussNorm v Rq := by
    have hms := Polynomial.gaussNorm_multiset_prod hna hRq_pos.le (Finset.univ.val.map g)
    simpa [Finset.prod, Multiset.map_map, Function.comp_def] using hms
  have hgauss_factor (r : Fin d) :
      (Q ^ c0 * twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inl q) (x r)) ^
          Module.finrank ℚ E ≤ (g r).gaussNorm v Rq := by
    rw [twistedLocalHeight_def, Real.mul_iSup_of_nonneg (Real.rpow_nonneg hQ.le _),
      Real.iSup_pow_of_ne_zero (fun i ↦ mul_nonneg (Real.rpow_nonneg hQ.le _)
        (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))) Module.finrank_pos.ne']
    refine ciSup_le fun i ↦ ?_
    rw [mul_pow, mul_pow, normAbs_pow_finrank, normalizedAbsValue_inl]
    fin_cases i
    · have h0 : (g r).coeff 0 = liftForms K E L (Sum.inl q) 0 ⬝ᵥ x r := by
        simp [g]
      have hle := Polynomial.le_gaussNorm v (g r) hRq_pos.le 0
      rw [h0, pow_zero, mul_one] at hle
      have hq : (Q ^ c0) ^ Module.finrank ℚ E * (Q ^ (-c0)) ^ Module.finrank ℚ E = 1 := by
        rw [← mul_pow, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, one_pow]
      calc (Q ^ c0) ^ Module.finrank ℚ E *
              (v (liftForms K E L (Sum.inl q) 0 ⬝ᵥ x r) * (Q ^ (-c0)) ^ Module.finrank ℚ E)
          = v (liftForms K E L (Sum.inl q) 0 ⬝ᵥ x r) *
              ((Q ^ c0) ^ Module.finrank ℚ E * (Q ^ (-c0)) ^ Module.finrank ℚ E) := by ring
        _ = v (liftForms K E L (Sum.inl q) 0 ⬝ᵥ x r) := by rw [hq, mul_one]
        _ ≤ (g r).gaussNorm v Rq := hle
    · have h1 : (g r).coeff 1 = -(liftForms K E L (Sum.inl q) 1 ⬝ᵥ x r) := by
        simp [g]
      have hle := Polynomial.le_gaussNorm v (g r) hRq_pos.le 1
      rw [h1, map_neg_eq_map, pow_one] at hle
      have hq : (Q ^ c0) ^ Module.finrank ℚ E * (Q ^ (-c1)) ^ Module.finrank ℚ E = Rq := by
        rw [← mul_pow, ← Real.rpow_add hQ, ← Real.rpow_natCast,
          ← Real.rpow_mul hQ.le, mul_comm, ← sub_eq_add_neg]
      calc (Q ^ c0) ^ Module.finrank ℚ E *
              (v (liftForms K E L (Sum.inl q) 1 ⬝ᵥ x r) * (Q ^ (-c1)) ^ Module.finrank ℚ E)
          = v (liftForms K E L (Sum.inl q) 1 ⬝ᵥ x r) *
              ((Q ^ c0) ^ Module.finrank ℚ E * (Q ^ (-c1)) ^ Module.finrank ℚ E) := by ring
        _ = v (liftForms K E L (Sum.inl q) 1 ⬝ᵥ x r) * Rq := by rw [hq]
        _ ≤ (g r).gaussNorm v Rq := hle
  have hgauss_lhs : (∏ r : Fin d, g r).gaussNorm v Rq ≤
      (Q ^ ((d : ℝ) * c0)) ^ Module.finrank ℚ E := by
    rw [← hpoly, Polynomial.gaussNorm_eq_iSup _ _ hRq_pos.le]
    refine ciSup_le fun k ↦ ?_
    by_cases hk : k < d + 1
    · let i : Fin (d + 1) := ⟨k, hk⟩
      have hcoeff : (∑ j : Fin (d + 1), Polynomial.C (b j) * Polynomial.X ^ j.val).coeff k =
          b i := by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp [i]
        · intro j _ hji
          rw [ite_eq_right (fun h ↦ hji (Fin.ext h.symm)), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcoeff]
      have hbi_pow : v (b i) ≤
          Q ^ ((Module.finrank ℚ E : ℝ) *
            ((i.val : ℝ) * c1 + ((d - i.val : ℕ) : ℝ) * c0)) := by
        have h1 := pow_le_pow_left₀ (normAbs_nonneg _ _) (hb i) (Module.finrank ℚ E)
        rw [normAbs_pow_finrank, normalizedAbsValue_inl, ← Real.rpow_natCast,
          ← Real.rpow_mul hQ.le, mul_comm] at h1
        exact h1
      have hRq_pow : Rq ^ k = Q ^ ((Module.finrank ℚ E : ℝ) * ((i.val : ℝ) * (c0 - c1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
        congr 1; simp only [i]; ring
      have hexp : (Module.finrank ℚ E : ℝ) *
            ((i.val : ℝ) * c1 + ((d - i.val : ℕ) : ℝ) * c0) +
          (Module.finrank ℚ E : ℝ) * ((i.val : ℝ) * (c0 - c1)) =
          (d : ℝ) * c0 * (Module.finrank ℚ E : ℝ) := by
        have hsub : ((d - i.val : ℕ) : ℝ) = (d : ℝ) - (i.val : ℝ) :=
          Nat.cast_sub (Nat.lt_succ_iff.mp i.2)
        rw [hsub]; ring
      calc v (b i) * Rq ^ k
          ≤ Q ^ ((Module.finrank ℚ E : ℝ) *
              ((i.val : ℝ) * c1 + ((d - i.val : ℕ) : ℝ) * c0)) *
              Q ^ ((Module.finrank ℚ E : ℝ) * ((i.val : ℝ) * (c0 - c1))) :=
            mul_le_mul hbi_pow (le_of_eq hRq_pow) (pow_nonneg hRq_pos.le _)
              (Real.rpow_nonneg hQ.le _)
        _ = Q ^ ((d : ℝ) * c0 * (Module.finrank ℚ E : ℝ)) := by
            rw [← Real.rpow_add hQ, hexp]
        _ = (Q ^ ((d : ℝ) * c0)) ^ Module.finrank ℚ E := by
            rw [Real.rpow_mul hQ.le, Real.rpow_natCast]
    · have hcoeff : (∑ j : Fin (d + 1), Polynomial.C (b j) * Polynomial.X ^ j.val).coeff k = 0 := by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : k ≠ j.val := by omega
        simp [hne]
      rw [hcoeff, map_zero, zero_mul]
      exact pow_nonneg (Real.rpow_nonneg hQ.le _) _
  have hprod_pow : (Q ^ ((d : ℝ) * c0) *
        ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inl q) (x r)) ^
        Module.finrank ℚ E ≤ (Q ^ ((d : ℝ) * c0)) ^ Module.finrank ℚ E := by
    have hq_d : Q ^ ((d : ℝ) * c0) = ∏ _ : Fin d, Q ^ c0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul hQ.le, mul_comm]
    rw [hq_d, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← hq_d]
    calc ∏ r : Fin d, (Q ^ c0 *
            twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inl q) (x r)) ^
            Module.finrank ℚ E
        ≤ ∏ r : Fin d, (g r).gaussNorm v Rq :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ pow_nonneg (mul_nonneg (Real.rpow_nonneg hQ.le _)
              (twistedLocalHeight_nonneg hQ.le _ _)) _)
            fun r _ ↦ hgauss_factor r
      _ = (∏ r : Fin d, g r).gaussNorm v Rq := hgauss_prod.symm
      _ ≤ (Q ^ ((d : ℝ) * c0)) ^ Module.finrank ℚ E := hgauss_lhs
  have hbase_le : Q ^ ((d : ℝ) * c0) *
      ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inl q) (x r) ≤
      Q ^ ((d : ℝ) * c0) := by
    exact le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (Real.rpow_nonneg hQ.le _) hprod_pow
  exact le_of_mul_le_mul_left (by simpa using hbase_le) (Real.rpow_pos_of_pos hQ _)

/-- Local product bound over `d` roots at an infinite place `w` of `E`, via Gelfond's supNorm
factor bound `Polynomial.prod_supNorm_le_two_pow_mul_supNorm_prod`. -/
private theorem prod_twistedLocalHeight_inr_le {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {d : ℕ}
    {L : Place K → Fin 2 → Fin 2 → K} {c : Place K → Fin 2 → ℝ} {Q T : ℝ}
    (hQ : 0 < Q) (hT : 0 < T) (w : InfinitePlace E)
    {b : Fin (d + 1) → E} {x : Fin d → Fin 2 → E}
    (hpoly : ∑ i : Fin (d + 1), Polynomial.C (b i) * Polynomial.X ^ i.val =
      ∏ r : Fin d,
        (Polynomial.C (-(liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r)) * Polynomial.X +
          Polynomial.C (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r)))
    (hb : ∀ i : Fin (d + 1),
      w (b i) ≤ T * Q ^ (((Module.finrank ℚ E : ℝ) / w.mult) *
        ((i.val : ℝ) * liftWeights K E c (Sum.inr w) 1 +
          ((d - i.val : ℕ) : ℝ) * liftWeights K E c (Sum.inr w) 0))) :
    ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inr w) (x r) ≤
      ((2 : ℝ) ^ d * T) ^ ((w.mult : ℝ) / Module.finrank ℚ E) := by
  let c0 := liftWeights K E c (Sum.inr w) 0
  let c1 := liftWeights K E c (Sum.inr w) 1
  let α_w : ℝ := (w.mult : ℝ) / Module.finrank ℚ E
  have hα_pos : 0 < α_w := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.mult_ne_zero))
    (Nat.cast_pos.mpr Module.finrank_pos)
  have hα_inv : α_w⁻¹ = (Module.finrank ℚ E : ℝ) / w.mult := inv_div _ _
  let Rw : ℝ := Q ^ (α_w⁻¹ * (c0 - c1))
  have hRw_pos : 0 < Rw := Real.rpow_pos_of_pos hQ _
  let g (r : Fin d) : E[X] :=
    Polynomial.C (-(liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r)) * Polynomial.X +
      Polynomial.C (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r)
  let f (r : Fin d) : ℂ[X] :=
    ((g r).map w.embedding).comp (Polynomial.C (Rw : ℂ) * Polynomial.X)
  have hprod_f : ∏ r : Fin d, f r =
      ((∑ i : Fin (d + 1), Polynomial.C (b i) * Polynomial.X ^ i.val).map w.embedding).comp
        (Polynomial.C (Rw : ℂ) * Polynomial.X) := by
    have hmap : (∏ r : Fin d, g r).map w.embedding = ∏ r : Fin d, (g r).map w.embedding :=
      map_prod (Polynomial.mapRingHom w.embedding) g Finset.univ
    rw [hpoly, hmap]
    exact (map_prod (Polynomial.compRingHom (Polynomial.C (Rw : ℂ) * Polynomial.X))
      (fun r ↦ (g r).map w.embedding) Finset.univ).symm
  have hprod_f_sum : ∏ r : Fin d, f r =
      ∑ i : Fin (d + 1), Polynomial.C (w.embedding (b i) * (Rw : ℂ) ^ i.val) *
        Polynomial.X ^ i.val := by
    rw [hprod_f, Polynomial.map_sum, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  have hdeg_le : (∏ r : Fin d, f r).natDegree ≤ d := by
    rw [hprod_f_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le i.val).trans (Nat.lt_succ_iff.mp i.2))
  have hsup_prod : (∏ r : Fin d, f r).supNorm ≤ T * Q ^ (α_w⁻¹ * ((d : ℝ) * c0)) := by
    obtain ⟨k, hk⟩ := (∏ r : Fin d, f r).exists_eq_supNorm
    rw [hk, hprod_f_sum]
    by_cases hkd : k < d + 1
    · let i : Fin (d + 1) := ⟨k, hkd⟩
      have hcoeff : (∑ j : Fin (d + 1), Polynomial.C (w.embedding (b j) * (Rw : ℂ) ^ j.val) *
          Polynomial.X ^ j.val).coeff k = w.embedding (b i) * (Rw : ℂ) ^ i.val := by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp [i]
        · intro j _ hji
          rw [ite_eq_right (fun h ↦ hji (Fin.ext h.symm)), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcoeff, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq, Complex.norm_real,
        Real.norm_of_nonneg hRw_pos.le]
      have hRw_pow : Rw ^ i.val = Q ^ (α_w⁻¹ * ((i.val : ℝ) * (c0 - c1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
        congr 1; ring
      have hexp : α_w⁻¹ * ((i.val : ℝ) * c1 + ((d - i.val : ℕ) : ℝ) * c0) +
            α_w⁻¹ * ((i.val : ℝ) * (c0 - c1)) = α_w⁻¹ * ((d : ℝ) * c0) := by
        have hsub : ((d - i.val : ℕ) : ℝ) = (d : ℝ) - (i.val : ℝ) :=
          Nat.cast_sub (Nat.lt_succ_iff.mp i.2)
        rw [hsub]; ring
      calc w (b i) * Rw ^ i.val
          ≤ T * Q ^ (α_w⁻¹ * ((i.val : ℝ) * c1 + ((d - i.val : ℕ) : ℝ) * c0)) *
              Q ^ (α_w⁻¹ * ((i.val : ℝ) * (c0 - c1))) := by
            rw [← hRw_pow]
            exact mul_le_mul_of_nonneg_right (by simpa [hα_inv] using hb i)
              (pow_nonneg hRw_pos.le _)
        _ = T * Q ^ (α_w⁻¹ * ((d : ℝ) * c0)) := by
            rw [mul_assoc, ← Real.rpow_add hQ, hexp]
    · have hcoeff : (∑ j : Fin (d + 1), Polynomial.C (w.embedding (b j) * (Rw : ℂ) ^ j.val) *
          Polynomial.X ^ j.val).coeff k = 0 := by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : k ≠ j.val := by omega
        simp [hne]
      rw [hcoeff, norm_zero]
      exact mul_nonneg hT.le (Real.rpow_nonneg hQ.le _)
  have hfactor (r : Fin d) :
      Q ^ c0 * twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inr w) (x r) ≤
        (f r).supNorm ^ α_w := by
    rw [twistedLocalHeight_def, Real.mul_iSup_of_nonneg (Real.rpow_nonneg hQ.le _)]
    refine ciSup_le fun i ↦ ?_
    have hf_eq : f r = Polynomial.C (-(w.embedding (liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r)) * Rw) *
        Polynomial.X + Polynomial.C (w.embedding (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r)) := by
      simp only [f, g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [map_neg, ← mul_assoc, ← Polynomial.C_mul]
    fin_cases i
    · have h0 : ‖(f r).coeff 0‖ = w (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r) := by
        rw [hf_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          ite_eq_right (by decide : (0 : ℕ) ≠ 1), ite_eq_left rfl, zero_add,
          InfinitePlace.norm_embedding_eq]
      have hle : w (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r) ≤ (f r).supNorm := by
        rw [← h0]; exact (f r).le_supNorm 0
      have hrpow := Real.rpow_le_rpow (apply_nonneg w _) hle hα_pos.le
      rw [← normAbs_inr] at hrpow
      calc Q ^ c0 * (normAbs (Sum.inr w) (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r) * Q ^ (-c0))
          = normAbs (Sum.inr w) (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r) *
              (Q ^ c0 * Q ^ (-c0)) := by ring
        _ = normAbs (Sum.inr w) (liftForms K E L (Sum.inr w) 0 ⬝ᵥ x r) := by
            rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ (f r).supNorm ^ α_w := hrpow
    · have h1 : ‖(f r).coeff 1‖ = w (liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r) * Rw := by
        rw [hf_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero,
          norm_mul, norm_neg, InfinitePlace.norm_embedding_eq, Complex.norm_real,
          Real.norm_of_nonneg hRw_pos.le]
      have hle : w (liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r) * Rw ≤ (f r).supNorm := by
        rw [← h1]; exact (f r).le_supNorm 1
      have hrpow := Real.rpow_le_rpow
        (mul_nonneg (apply_nonneg w _) hRw_pos.le) hle hα_pos.le
      rw [Real.mul_rpow (apply_nonneg w _) hRw_pos.le, ← normAbs_inr] at hrpow
      have hRw_α : Rw ^ α_w = Q ^ (c0 - c1) := by
        rw [← Real.rpow_mul hQ.le]
        congr 1
        field_simp [hα_pos.ne']
      rw [hRw_α] at hrpow
      calc Q ^ c0 * (normAbs (Sum.inr w) (liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r) * Q ^ (-c1))
          = normAbs (Sum.inr w) (liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r) *
              (Q ^ c0 * Q ^ (-c1)) := by ring
        _ = normAbs (Sum.inr w) (liftForms K E L (Sum.inr w) 1 ⬝ᵥ x r) * Q ^ (c0 - c1) := by
            rw [← Real.rpow_add hQ, sub_eq_add_neg]
        _ ≤ (f r).supNorm ^ α_w := hrpow
  have hgelfond := Polynomial.prod_supNorm_le_two_pow_mul_supNorm_prod Finset.univ f
  have h2pow : (2 : ℝ) ^ (∏ r : Fin d, f r).natDegree ≤ (2 : ℝ) ^ d :=
    pow_le_pow_right₀ one_le_two hdeg_le
  have hprod_sup : ∏ r : Fin d, (f r).supNorm ≤
      (2 : ℝ) ^ d * (T * Q ^ (α_w⁻¹ * ((d : ℝ) * c0))) :=
    hgelfond.trans (mul_le_mul h2pow hsup_prod (Polynomial.supNorm_nonneg _) (by positivity))
  have hprod_rpow := Real.rpow_le_rpow
    (Finset.prod_nonneg fun r _ ↦ (f r).supNorm_nonneg) hprod_sup hα_pos.le
  rw [← Real.finsetProd_rpow _ _ (fun r _ ↦ (f r).supNorm_nonneg),
    ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ.le _),
    ← Real.rpow_mul hQ.le, mul_comm (α_w⁻¹ * _), ← mul_assoc, mul_inv_cancel₀ hα_pos.ne',
    one_mul] at hprod_rpow
  have hq_d : Q ^ ((d : ℝ) * c0) = ∏ _ : Fin d, Q ^ c0 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hQ.le, mul_comm]
  have hlhs : Q ^ ((d : ℝ) * c0) *
      ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inr w) (x r) ≤
      ((2 : ℝ) ^ d * T) ^ α_w * Q ^ ((d : ℝ) * c0) := by
    calc Q ^ ((d : ℝ) * c0) *
          ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inr w) (x r)
        = ∏ r : Fin d,
            (Q ^ c0 *
              twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inr w) (x r)) := by
          rw [hq_d, Finset.prod_mul_distrib]
      _ ≤ ∏ r : Fin d, (f r).supNorm ^ α_w :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hQ.le _)
              (twistedLocalHeight_nonneg hQ.le _ _))
            fun r _ ↦ hfactor r
      _ ≤ ((2 : ℝ) ^ d * T) ^ α_w * Q ^ ((d : ℝ) * c0) := hprod_rpow
  rw [mul_comm (Q ^ _)] at hlhs
  exact le_of_mul_le_mul_right hlhs (Real.rpow_pos_of_pos hQ _)

/-- **Absolute Minkowski First Minimum in `K²`** (Roy–Thunder):
for any `ε > 0`, linear forms `L` (`coordForms` outside `S`), weights `c` (`0` outside `S`),
and `Q > 0`, there exist a finite extension `E / K` (in the same universe) and a nonzero vector
`x : Fin 2 → E` with
`twistedHeight (liftForms K E L) (liftWeights K E c) Q x ≤ (2 + ε) * Δ(⊤)^(1/2)`. -/
theorem exists_twistedHeight_le_of_fin_two {K : Type u} [Field K] [NumberField K]
    {S : Finset (Place K)} {L : Place K → Fin 2 → Fin 2 → K} {c : Place K → Fin 2 → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K 2 v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (x : Fin 2 → E),
      x ≠ 0 ∧
      twistedHeight (liftForms K E L) (liftWeights K E c) Q x ≤
        (2 + ε) * twistedSubspaceDet L c Q ⊤ ^ ((1 : ℝ) / 2) := by
  classical
  -- Enlarge `S` to `S_all` containing all infinite places.
  let S_all : Finset (Place K) := S ∪ Finset.univ.image Sum.inr
  have hS_sub : S ⊆ S_all := Finset.subset_union_left
  have hLout' : ∀ v ∉ S_all, L v = coordForms K 2 v := fun v hv ↦ hLout v (fun h ↦ hv (hS_sub h))
  have hcout' : ∀ v ∉ S_all, c v = 0 := fun v hv ↦ hcout v (fun h ↦ hv (hS_sub h))
  let S₀ : Finset (FinitePlace K) :=
    S_all.biUnion fun v ↦ match v with
      | Sum.inl p => {FinitePlace.mk p}
      | Sum.inr _ => ∅
  have hmem_S₀ (p : FinitePlace K) : p ∈ S₀ ↔ Sum.inl p.maximalIdeal ∈ S_all := by
    simp only [S₀, Finset.mem_biUnion]
    constructor
    · rintro ⟨q | w, hq, hp⟩
      · rw [Finset.mem_singleton] at hp
        subst hp
        simpa [FinitePlace.maximalIdeal_mk] using hq
      · simp at hp
    · intro h
      refine ⟨Sum.inl p.maximalIdeal, h, ?_⟩
      simp [FinitePlace.mk_maximalIdeal]
  have hS_all_eq : S_all = Finset.univ.image Sum.inr ∪
      S₀.image (fun p : FinitePlace K ↦ Sum.inl p.maximalIdeal) := by
    ext v
    cases v with
    | inl p =>
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        reduceCtorEq, exists_false, false_or]
      constructor
      · intro hp
        exact ⟨FinitePlace.mk p, (hmem_S₀ _).mpr (by simpa [FinitePlace.maximalIdeal_mk] using hp),
          by simp [FinitePlace.maximalIdeal_mk]⟩
      · rintro ⟨q, hq, hqp⟩
        have h1 := Sum.inl.inj hqp
        subst h1
        exact (hmem_S₀ q).mp hq
    | inr w =>
      simp [S_all]
  have hS_disj : Disjoint (Finset.univ.image (Sum.inr : InfinitePlace K → Place K))
      (S₀.image (fun p : FinitePlace K ↦ (Sum.inl p.maximalIdeal : Place K))) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨w, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨p, _, hp⟩
    exact Sum.inl_ne_inr hp
  have hinj_fin : Function.Injective (fun p : FinitePlace K ↦ (Sum.inl p.maximalIdeal : Place K)) :=
    fun p₁ p₂ h ↦ FinitePlace.equivHeightOneSpectrum.injective (Sum.inl.inj h)
  -- Positivity of `Δ₂ = twistedSubspaceDet L c Q ⊤`.
  let Δ₂ : ℝ := twistedSubspaceDet L c Q ⊤
  have hΔ₂_eq : Δ₂ = deltaL (fun v ↦ Matrix.of (L v)) *
      Q ^ (-∑ v ∈ S_all, ∑ i : Fin 2, c v i) :=
    twistedSubspaceDet_top hL hLout' hcout' hQ
  have hunitL (v : Place K) : IsUnit (Matrix.of (L v)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr <| by
      rw [← Pi.basisFun_det_apply]
      exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin 2))).mp
        ⟨hL v, (hL v).span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hdet_ne (v : Place K) : (Matrix.of (L v)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hunitL v))
  have hdelta_pos : 0 < deltaL (fun v ↦ Matrix.of (L v)) := by
    rw [deltaL_def, finprod_eq_prod _ (hasFiniteMulSupport_normAbs_det hunitL
      (finite_range_of_out_eq (f₀ := Matrix.of fun i : Fin 2 ↦ Pi.single i (1 : K)) fun v hv ↦ by
        rw [hLout' v hv]; ext i j; exact congrFun (coordForms_apply v i) j))]
    exact Finset.prod_pos fun v _ ↦ normAbs_pos v (hdet_ne v)
  have hΔ₂_pos : 0 < Δ₂ := by
    rw [hΔ₂_eq]
    exact mul_pos hdelta_pos (Real.rpow_pos_of_pos hQ _)
  -- The `(K, S₀)`-constant `C₁` independent of `d`.
  let C₀ : ℝ := 2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K /
      √|(discr K : ℝ)|
  have hC₀_pos : 0 < C₀ := by
    refine div_pos (mul_pos (pow_pos zero_lt_two _) (pow_pos (by positivity) _)) ?_
    rw [Real.sqrt_pos, abs_pos, Int.cast_ne_zero]
    exact NumberField.discr_ne_zero K
  let P_S₀ : ℝ := ∏ p ∈ S₀, (p.maximalIdeal.asIdeal.absNorm : ℝ)
  have hP_pos : 0 < P_S₀ := Finset.prod_pos fun p _ ↦ by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm p.maximalIdeal).pos
  let C₁ : ℝ := C₀ / P_S₀
  have hC₁_pos : 0 < C₁ := div_pos hC₀_pos hP_pos
  let Kconst : ℝ := 2 * C₁ ^ (-(1 : ℝ) / Module.finrank ℚ K)
  have hKconst_pos : 0 < Kconst := mul_pos zero_lt_two (Real.rpow_pos_of_pos hC₁_pos _)
  -- Choose `d ≥ 1` large enough that `Kconst ^ (1 / d) ≤ 1 + ε / 2`.
  have hexists_d : ∃ d : ℕ, 1 ≤ d ∧ Kconst ^ ((1 : ℝ) / d) ≤ 1 + ε / 2 := by
    have hlog_pos : 0 < Real.log (1 + ε / 2) := Real.log_pos (by linarith)
    obtain ⟨d0, hd0⟩ := exists_nat_gt (|Real.log Kconst| / Real.log (1 + ε / 2))
    refine ⟨max 1 d0, le_max_left _ _, ?_⟩
    have hd_pos : (0 : ℝ) < (max 1 d0 : ℕ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_left 1 d0))
    have hd_gt : |Real.log Kconst| / Real.log (1 + ε / 2) < (max 1 d0 : ℕ) :=
      lt_of_lt_of_le hd0 (by exact_mod_cast le_max_right 1 d0)
    rw [Real.rpow_def_of_pos hKconst_pos, ← Real.exp_log (by linarith : (0 : ℝ) < 1 + ε / 2),
      Real.exp_le_exp]
    have h1 : Real.log Kconst / (max 1 d0 : ℕ) ≤ Real.log (1 + ε / 2) := by
      rw [div_le_iff₀ hd_pos]
      have h2 := (div_lt_iff₀ hlog_pos).mp hd_gt
      exact (le_abs_self _).trans (by linarith)
    simpa [one_div, div_eq_mul_inv] using h1
  obtain ⟨d, hd1, hd_bound⟩ := hexists_d
  let T : ℝ := Kconst * Δ₂ ^ ((d : ℝ) / 2)
  have hT_pos : 0 < T := mul_pos hKconst_pos (Real.rpow_pos_of_pos hΔ₂_pos _)
  have hInf_ne_Fin (w : InfinitePlace K) (p : FinitePlace K) : w.1 ≠ p.1 := by
    intro h
    have hw2 : w.1 (2 : K) = 2 := by
      change w (2 : K) = 2
      rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; norm_num
    have hp2 : p.1 (2 : K) ≤ 1 := by
      have hmk : p = FinitePlace.mk p.maximalIdeal := (FinitePlace.mk_maximalIdeal p).symm
      change p (2 : K) ≤ 1
      rw [hmk, FinitePlace.mk_apply, FinitePlace.norm_embedding]
      exact_mod_cast HeightOneSpectrum.adicAbv_natCast_le_one K p.maximalIdeal 2
    linarith [h ▸ hw2]
  -- Define symmetric-power linear forms `L_dom` and exponents `c_dom` on `Fin (d + 1)`.
  let matSym (v : Place K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
    symPowMat d (adj2 (Matrix.of (L v)))
  let M_d : ℕ := d * (d + 1) / 2
  have hM_d_real : (M_d : ℝ) = (d : ℝ) * (d + 1 : ℝ) / 2 := by
    have heven : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
    have h2 : (2 : ℝ) * (M_d : ℝ) = (d : ℝ) * (d + 1 : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' heven
    linarith
  have hmatSym_det_sq (v : Place K) :
      (matSym v).det ^ 2 = ((Matrix.of (L v)).det ^ M_d) ^ 2 := by
    rw [det_symPowMat_sq, det_adj2]
  have hmatSym_det_ne (v : Place K) : (matSym v).det ≠ 0 := by
    intro h0
    have hsq := hmatSym_det_sq v
    rw [h0, zero_pow two_ne_zero] at hsq
    exact hdet_ne v (eq_zero_of_pow_eq_zero (sq_eq_zero_iff.mp hsq.symm))
  have habv_matSym_det (abv : AbsoluteValue K ℝ) (v : Place K) :
      abv (matSym v).det = abv (Matrix.of (L v)).det ^ M_d := by
    have h := congrArg abv (hmatSym_det_sq v)
    simp only [map_pow] at h
    exact (pow_left_inj₀ (abv.nonneg _) (pow_nonneg (abv.nonneg _) _) two_ne_zero).mp h
  let L_dom : AbsoluteValue K ℝ → Fin (d + 1) → Module.Dual K (Fin (d + 1) → K) := fun abv ↦
    if hw : ∃ w : InfinitePlace K, w.1 = abv then
      dotForms matSym (Sum.inr hw.choose)
    else if hp : ∃ p : FinitePlace K, p.1 = abv then
      dotForms matSym (Sum.inl hp.choose.maximalIdeal)
    else 0
  have hL_dom_inf (w : InfinitePlace K) : L_dom w.1 = dotForms matSym (Sum.inr w) := by
    have hex : ∃ w' : InfinitePlace K, w'.1 = w.1 := ⟨w, rfl⟩
    simp only [L_dom, dite_eq_left hex]
    rw [Subtype.ext hex.choose_spec]
  have hL_dom_fin (p : FinitePlace K) :
      L_dom p.1 = dotForms matSym (Sum.inl p.maximalIdeal) := by
    have hno : ¬ ∃ w : InfinitePlace K, w.1 = p.1 := fun ⟨w, hw⟩ ↦ hInf_ne_Fin w p hw
    have hex : ∃ p' : FinitePlace K, p'.1 = p.1 := ⟨p, rfl⟩
    simp only [L_dom, dite_eq_right hno, dite_eq_left hex]
    rw [Subtype.ext hex.choose_spec]
  have hdet_pi_dotForms (v : Place K) :
      LinearMap.det (LinearMap.pi (dotForms matSym v)) = (matSym v).det := by
    have hpi : LinearMap.pi (dotForms matSym v) = Matrix.toLin' (matSym v) := by
      ext x i; simp [dotForm_apply, Matrix.mulVec, dotProduct]
    rw [hpi, LinearMap.det_toLin']
  have hLI_dotForms (v : Place K) : LinearIndependent K (dotForms matSym v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hker : ∀ x, ∑ j, g j * (matSym v *ᵥ x) j = 0 := fun x ↦ by
      simpa [dotForm_apply, Matrix.mulVec, dotProduct] using LinearMap.congr_fun hg x
    have hunit_sym : IsUnit (matSym v).det := isUnit_iff_ne_zero.mpr (hmatSym_det_ne v)
    let x : Fin (d + 1) → K := (matSym v)⁻¹ *ᵥ Pi.single i 1
    have hx : matSym v *ᵥ x = Pi.single i 1 := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit_sym, Matrix.one_mulVec]
    have hi := hker x
    rw [hx] at hi
    simpa [Pi.single_apply] using hi
  have hLInf_dom : ∀ w : InfinitePlace K, LinearIndependent K (L_dom w.1) := fun w ↦ by
    rw [hL_dom_inf]; exact hLI_dotForms _
  have hLFin_dom : ∀ p ∈ S₀, LinearIndependent K (L_dom p.1) := fun p _ ↦ by
    rw [hL_dom_fin]; exact hLI_dotForms _
  -- Exponents `c_dom` with base `Real.exp 1`.
  let c_dom : AbsoluteValue K ℝ → Fin (d + 1) → ℝ := fun abv i ↦
    if hw : ∃ w : InfinitePlace K, w.1 = abv then
      Real.log T + ((Module.finrank ℚ K : ℝ) / hw.choose.mult) *
        ((i.val : ℝ) * c (Sum.inr hw.choose) 1 +
          ((d - i.val : ℕ) : ℝ) * c (Sum.inr hw.choose) 0) * Real.log Q
    else if hp : ∃ p : FinitePlace K, p.1 = abv then
      (Module.finrank ℚ K : ℝ) *
        ((i.val : ℝ) * c (Sum.inl hp.choose.maximalIdeal) 1 +
          ((d - i.val : ℕ) : ℝ) * c (Sum.inl hp.choose.maximalIdeal) 0) * Real.log Q
    else 0
  have hc_dom_inf (w : InfinitePlace K) (i : Fin (d + 1)) :
      c_dom w.1 i = Real.log T + ((Module.finrank ℚ K : ℝ) / w.mult) *
        ((i.val : ℝ) * c (Sum.inr w) 1 + ((d - i.val : ℕ) : ℝ) * c (Sum.inr w) 0) * Real.log Q := by
    have hex : ∃ w' : InfinitePlace K, w'.1 = w.1 := ⟨w, rfl⟩
    simp only [c_dom, dite_eq_left hex]
    rw [Subtype.ext hex.choose_spec]
  have hc_dom_fin (p : FinitePlace K) (i : Fin (d + 1)) :
      c_dom p.1 i = (Module.finrank ℚ K : ℝ) *
        ((i.val : ℝ) * c (Sum.inl p.maximalIdeal) 1 +
          ((d - i.val : ℕ) : ℝ) * c (Sum.inl p.maximalIdeal) 0) * Real.log Q := by
    have hno : ¬ ∃ w : InfinitePlace K, w.1 = p.1 := fun ⟨w, hw⟩ ↦ hInf_ne_Fin w p hw
    have hex : ∃ p' : FinitePlace K, p'.1 = p.1 := ⟨p, rfl⟩
    simp only [c_dom, dite_eq_right hno, dite_eq_left hex]
    rw [Subtype.ext hex.choose_spec]
  -- Evaluate `approxWeight S₀ c_dom`.
  have hsum_c_split : ∑ v ∈ S_all, ∑ j : Fin 2, c v j =
      (∑ w : InfinitePlace K, (c (Sum.inr w) 0 + c (Sum.inr w) 1)) +
        ∑ p ∈ S₀, (c (Sum.inl p.maximalIdeal) 0 + c (Sum.inl p.maximalIdeal) 1) := by
    rw [hS_all_eq, Finset.sum_union hS_disj, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj_fin h)]
    simp only [Fin.sum_univ_two]
  have hweight : approxWeight S₀ c_dom =
      (Module.finrank ℚ K : ℝ) * (d + 1 : ℝ) * Real.log T +
        (Module.finrank ℚ K : ℝ) * (M_d : ℝ) * (∑ v ∈ S_all, ∑ j : Fin 2, c v j) * Real.log Q := by
    rw [approxWeight_def]
    have hinf_sum : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i : Fin (d + 1), c_dom w.1 i =
        (Module.finrank ℚ K : ℝ) * (d + 1 : ℝ) * Real.log T +
          (Module.finrank ℚ K : ℝ) * (M_d : ℝ) *
            (∑ w : InfinitePlace K, (c (Sum.inr w) 0 + c (Sum.inr w) 1)) * Real.log Q := by
      have hterm (w : InfinitePlace K) :
          (w.mult : ℝ) * ∑ i : Fin (d + 1), c_dom w.1 i =
            (w.mult : ℝ) * ((d + 1 : ℝ) * Real.log T) +
              (Module.finrank ℚ K : ℝ) * (M_d : ℝ) *
                (c (Sum.inr w) 0 + c (Sum.inr w) 1) * Real.log Q := by
        simp_rw [hc_dom_inf]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, sum_fin_succ_real_val, sum_fin_succ_real_sub_val]
        have hwm : (w.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w.mult_ne_zero
        push_cast
        field_simp [hwm]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
      rw [hmult]
      ring
    have hfin_sum : ∑ p ∈ S₀, ∑ i : Fin (d + 1), c_dom p.1 i =
        (Module.finrank ℚ K : ℝ) * (M_d : ℝ) *
          (∑ p ∈ S₀, (c (Sum.inl p.maximalIdeal) 0 + c (Sum.inl p.maximalIdeal) 1)) *
          Real.log Q := by
      have hterm (p : FinitePlace K) :
          ∑ i : Fin (d + 1), c_dom p.1 i =
            (Module.finrank ℚ K : ℝ) * (M_d : ℝ) *
              (c (Sum.inl p.maximalIdeal) 0 + c (Sum.inl p.maximalIdeal) 1) * Real.log Q := by
        simp_rw [hc_dom_fin]
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, sum_fin_succ_real_val, sum_fin_succ_real_sub_val]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hinf_sum, hfin_sum, hsum_c_split]
    ring
  -- Evaluate `approxConst S₀ L_dom`.
  have hdet_prod : (∏ w : InfinitePlace K,
        w (LinearMap.det (LinearMap.pi (L_dom w.1))) ^ w.mult) *
        (∏ p ∈ S₀, p (LinearMap.det (LinearMap.pi (L_dom p.1)))) =
      deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d) := by
    have hinf_p : ∏ w : InfinitePlace K,
        w (LinearMap.det (LinearMap.pi (L_dom w.1))) ^ w.mult =
        ∏ w : InfinitePlace K,
          normalizedAbsValue (Sum.inr w) (Matrix.of (L (Sum.inr w))).det ^ M_d := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [hL_dom_inf, hdet_pi_dotForms]
      change w.1 (matSym (Sum.inr w)).det ^ w.mult = _
      rw [habv_matSym_det w.1, normalizedAbsValue_inr, ← pow_mul, mul_comm M_d, pow_mul]
      rfl
    have hfin_p : ∏ p ∈ S₀, p (LinearMap.det (LinearMap.pi (L_dom p.1))) =
        ∏ p ∈ S₀,
          normalizedAbsValue (Sum.inl p.maximalIdeal)
            (Matrix.of (L (Sum.inl p.maximalIdeal))).det ^ M_d := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hL_dom_fin, hdet_pi_dotForms]
      change p.1 (matSym (Sum.inl p.maximalIdeal)).det = _
      rw [habv_matSym_det p.1, normalizedAbsValue_inl]
      congr 1
      have hmk : p = FinitePlace.mk p.maximalIdeal := (FinitePlace.mk_maximalIdeal p).symm
      change p (Matrix.of (L (Sum.inl p.maximalIdeal))).det = _
      conv_lhs => rw [hmk]
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, FinitePlace.maximalIdeal_mk]
    rw [hinf_p, hfin_p, Finset.prod_pow, Finset.prod_pow, ← mul_pow, pow_mul]
    congr 1
    have hsupp : Function.mulSupport (fun v : Place K ↦ normAbs v (Matrix.of (L v)).det) ⊆
        (S_all : Set (Place K)) := fun v hv ↦ by
      by_contra hvS
      have hvS' : v ∉ S_all := by simpa using hvS
      have h1 : Matrix.of (L v) = 1 := by
        ext i j; rw [hLout' v hvS']
        simp [coordForms_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
      exact hv (by simp [h1])
    rw [deltaL_def, finprod_eq_prod_of_mulSupport_subset _ hsupp, ← Finset.prod_pow]
    simp_rw [normAbs_pow_finrank]
    rw [hS_all_eq, Finset.prod_union hS_disj, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ hinj_fin h)]
  have hconst_eq : approxConst S₀ L_dom /
        (∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ Fintype.card (Fin (d + 1))) =
      C₁ ^ (d + 1) / deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d) := by
    rw [approxConst_eq_discr, hdet_prod, Fintype.card_fin, Finset.prod_pow, div_right_comm,
      ← div_pow]
  -- Verify Minkowski's volume condition for `approxDomain S₀ L_dom c_dom (Real.exp 1)`.
  have hvol : (2 : ℝ) ^ (Fintype.card (Fin (d + 1)) * Module.finrank ℚ K) ≤
      approxConst S₀ L_dom /
        (∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ Fintype.card (Fin (d + 1))) *
        (Real.exp 1) ^ approxWeight S₀ c_dom := by
    rw [hconst_eq, Fintype.card_fin, hweight, Real.exp_one_rpow, Real.exp_add]
    have hTpow : Real.exp ((Module.finrank ℚ K : ℝ) * (d + 1 : ℝ) * Real.log T) =
        T ^ ((d + 1) * Module.finrank ℚ K) := by
      rw [mul_comm _ (Real.log T), ← Real.rpow_def_of_pos hT_pos,
        show (Module.finrank ℚ K : ℝ) * (d + 1 : ℝ) =
          (((d + 1) * Module.finrank ℚ K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hQpow : Real.exp ((Module.finrank ℚ K : ℝ) * (M_d : ℝ) *
          (∑ v ∈ S_all, ∑ j : Fin 2, c v j) * Real.log Q) =
        (Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ (-(Module.finrank ℚ K * M_d : ℝ)) := by
      rw [mul_comm _ (Real.log Q), ← Real.rpow_def_of_pos hQ, ← Real.rpow_mul hQ.le]
      congr 1; ring
    rw [hTpow, hQpow]
    have hT_expand : T ^ ((d + 1) * Module.finrank ℚ K) =
        (2 : ℝ) ^ ((d + 1) * Module.finrank ℚ K) * C₁ ^ (-(d + 1 : ℝ)) *
          Δ₂ ^ ((Module.finrank ℚ K : ℝ) * (M_d : ℝ)) := by
      simp only [T, Kconst, mul_pow]
      rw [← Real.rpow_natCast (C₁ ^ _), ← Real.rpow_mul hC₁_pos.le,
        ← Real.rpow_natCast (Δ₂ ^ _), ← Real.rpow_mul hΔ₂_pos.le]
      congr 1
      · congr 1
        congr 1
        have hK0 : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
        push_cast; field_simp [hK0]
      · congr 1
        rw [hM_d_real]; push_cast; ring
    have hΔ_expand : Δ₂ ^ ((Module.finrank ℚ K : ℝ) * (M_d : ℝ)) =
        deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d) *
          (Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ ((Module.finrank ℚ K * M_d : ℝ)) := by
      rw [hΔ₂_eq, Real.mul_rpow hdelta_pos.le (Real.rpow_nonneg hQ.le _),
        show (Module.finrank ℚ K : ℝ) * (M_d : ℝ) = ((Module.finrank ℚ K * M_d : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
    have hC1_cancel : C₁ ^ (d + 1) * C₁ ^ (-(d + 1 : ℝ)) = 1 := by
      rw [← Real.rpow_natCast C₁, ← Real.rpow_add hC₁_pos]
      push_cast; simp
    have hQ_cancel : (Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ ((Module.finrank ℚ K * M_d : ℝ)) *
        (Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ (-(Module.finrank ℚ K * M_d : ℝ)) = 1 := by
      rw [← Real.rpow_add (Real.rpow_pos_of_pos hQ _), add_neg_cancel, Real.rpow_zero]
    have hdel_ne : deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d) ≠ 0 :=
      pow_ne_zero _ hdelta_pos.ne'
    rw [hT_expand, hΔ_expand]
    have heq : C₁ ^ (d + 1) / deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d) *
        ((2 : ℝ) ^ ((d + 1) * Module.finrank ℚ K) * C₁ ^ (-(d + 1 : ℝ)) *
          (deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d) *
            (Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ ((Module.finrank ℚ K * M_d : ℝ))) *
          (Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ (-(Module.finrank ℚ K * M_d : ℝ))) =
        (2 : ℝ) ^ ((d + 1) * Module.finrank ℚ K) := by
      calc _ = (2 : ℝ) ^ ((d + 1) * Module.finrank ℚ K) *
            (C₁ ^ (d + 1) * C₁ ^ (-(d + 1 : ℝ))) *
            (deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d) /
              deltaL (fun v ↦ Matrix.of (L v)) ^ (Module.finrank ℚ K * M_d)) *
            ((Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ ((Module.finrank ℚ K * M_d : ℝ)) *
              (Q ^ (-∑ v ∈ S_all, ∑ j : Fin 2, c v j)) ^ (-(Module.finrank ℚ K * M_d : ℝ))) := by
            ring
        _ = (2 : ℝ) ^ ((d + 1) * Module.finrank ℚ K) := by
            rw [hC1_cancel, div_self hdel_ne, hQ_cancel]; ring
    exact le_of_eq heq.symm
  -- Apply Minkowski's theorem to obtain a nonzero binary form `a : Fin (d + 1) → K`.
  obtain ⟨a, ha0, haDom⟩ :=
    exists_ne_zero_mem_approxDomain hLInf_dom hLFin_dom c_dom (Real.exp_pos 1) hvol
  obtain ⟨haInf, haFin, haOut⟩ := mem_approxDomain.mp haDom
  -- Split `binForm d a` over its splitting field `E / K`.
  obtain ⟨E, _, hNF_E, _, α, β, hx_ne, hsplit⟩ := exists_binary_form_splitting hd1 ha0
  let x : Fin d → Fin 2 → E := fun r ↦ ![β r, -α r]
  -- Evaluate the transformed binary form at every place `u : Place E`.
  have hpoly_u (u : Place E) :
      ∑ i : Fin (d + 1), Polynomial.C (liftVec K E (matSym (placeDown K u) *ᵥ a) i) *
          Polynomial.X ^ i.val =
        ∏ r : Fin d,
          (Polynomial.C (-(liftForms K E L u 1 ⬝ᵥ x r)) * Polynomial.X +
            Polynomial.C (liftForms K E L u 0 ⬝ᵥ x r)) := by
    let v := placeDown K u
    have hmatE : (matSym v).map (algebraMap K E) =
        symPowMat d (adj2 (Matrix.of (liftForms K E L u))) := by
      rw [symPowMat_map, adj2_map]
      congr 2
    have hvec : liftVec K E (matSym v *ᵥ a) =
        symPowMat d (adj2 (Matrix.of (liftForms K E L u))) *ᵥ liftVec K E a := by
      rw [← hmatE]
      ext i
      simp only [liftVec_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    have hbin : binForm d (liftVec K E (matSym v *ᵥ a)) =
        ∏ r : Fin d,
          (MvPolynomial.C (-(liftForms K E L u 1 ⬝ᵥ x r)) * MvPolynomial.X 0 +
            MvPolynomial.C (liftForms K E L u 0 ⬝ᵥ x r) * MvPolynomial.X 1) := by
      rw [hvec, ← symPowAlgHom_binForm, hsplit, map_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact symPowAlgHom_adj2_linear (Matrix.of (liftForms K E L u)) (α r) (β r)
    have heval := congrArg (MvPolynomial.aeval ![Polynomial.X, (1 : E[X])]) hbin
    rw [aeval_binForm_X_one, map_prod] at heval
    rw [heval]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [Polynomial.algebraMap_eq]
  -- Local product bound at every place `u : Place E`.
  have hlocal_fin (q : HeightOneSpectrum (𝓞 E)) :
      ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inl q) (x r) ≤
        1 := by
    refine prod_twistedLocalHeight_inl_le_one hQ q (hpoly_u (Sum.inl q)) fun i ↦ ?_
    let p : HeightOneSpectrum (𝓞 K) := q.under (𝓞 K)
    have hdown : placeDown K (Sum.inl q) = Sum.inl p := placeDown_inl K q
    rw [hdown]
    change normAbs (Sum.inl q) (algebraMap K E ((matSym (Sum.inl p) *ᵥ a) i)) ≤ _
    rw [normAbs_algebraMap, hdown]
    have hnorm_p : normAbs (Sum.inl p) ((matSym (Sum.inl p) *ᵥ a) i) ≤
        Q ^ ((i.val : ℝ) * c (Sum.inl p) 1 + ((d - i.val : ℕ) : ℝ) * c (Sum.inl p) 0) := by
      let fp : FinitePlace K := FinitePlace.mk p
      by_cases hpS : fp ∈ S₀
      · have hle := haFin fp hpS i
        rw [hL_dom_fin, hc_dom_fin, FinitePlace.maximalIdeal_mk, Real.exp_one_rpow] at hle
        have hdot : dotForms matSym (Sum.inl p) i a = (matSym (Sum.inl p) *ᵥ a) i :=
          dotForm_apply _ _
        rw [hdot] at hle
        have hfp_eq : fp ((matSym (Sum.inl p) *ᵥ a) i) =
            HeightOneSpectrum.adicAbv K p ((matSym (Sum.inl p) *ᵥ a) i) := by
          rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
        rw [hfp_eq] at hle
        rw [normAbs_inl]
        have hexp_nn : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) := by positivity
        have hrpow := Real.rpow_le_rpow (AbsoluteValue.nonneg _ _) hle hexp_nn
        refine hrpow.trans_eq ?_
        rw [mul_comm _ (Real.log Q), ← Real.rpow_def_of_pos hQ, ← Real.rpow_mul hQ.le]
        congr 1
        have hK0 : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
        field_simp [hK0]
      · have hp_notS : Sum.inl p ∉ S_all := fun h ↦
          hpS ((hmem_S₀ fp).mpr (by simpa [fp, FinitePlace.maximalIdeal_mk] using h))
        have hL1 : Matrix.of (L (Sum.inl p)) = 1 := by
          ext j k; rw [hLout' _ hp_notS]
          simp [coordForms_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        have hmat1 : matSym (Sum.inl p) = 1 := by
          simp only [matSym, hL1, adj2_one, symPowMat_one]
        have hc0 : c (Sum.inl p) = 0 := hcout' _ hp_notS
        have hle := haOut fp hpS i
        have hfp_eq : fp (a i) = HeightOneSpectrum.adicAbv K p (a i) := by
          rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
        rw [hfp_eq] at hle
        rw [hmat1, Matrix.one_mulVec, hc0, normAbs_inl]
        simp only [Pi.zero_apply, mul_zero, add_zero, Real.rpow_zero]
        exact Real.rpow_le_one (AbsoluteValue.nonneg _ _) hle
          (one_div_nonneg.mpr (Nat.cast_nonneg _))
    have hdeg_nonneg : 0 ≤ (localDeg K (Sum.inl q) : ℝ) / Module.finrank K E := by positivity
    calc normAbs (Sum.inl p) ((matSym (Sum.inl p) *ᵥ a) i) ^
            ((localDeg K (Sum.inl q) : ℝ) / Module.finrank K E)
        ≤ (Q ^ ((i.val : ℝ) * c (Sum.inl p) 1 + ((d - i.val : ℕ) : ℝ) * c (Sum.inl p) 0)) ^
            ((localDeg K (Sum.inl q) : ℝ) / Module.finrank K E) :=
          Real.rpow_le_rpow (normAbs_nonneg _ _) hnorm_p hdeg_nonneg
      _ = Q ^ ((i.val : ℝ) * liftWeights K E c (Sum.inl q) 1 +
            ((d - i.val : ℕ) : ℝ) * liftWeights K E c (Sum.inl q) 0) := by
          rw [← Real.rpow_mul hQ.le]
          congr 1
          simp only [liftWeights_apply, hdown]
          ring
  have hlocal_inf (w : InfinitePlace E) :
      ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q (Sum.inr w) (x r) ≤
        ((2 : ℝ) ^ d * T) ^ ((w.mult : ℝ) / Module.finrank ℚ E) := by
    refine prod_twistedLocalHeight_inr_le hQ hT_pos w (hpoly_u (Sum.inr w)) fun i ↦ ?_
    let v0 : InfinitePlace K := w.comap (algebraMap K E)
    have hdown : placeDown K (Sum.inr w) = Sum.inr v0 := placeDown_inr K w
    rw [hdown]
    change w (algebraMap K E ((matSym (Sum.inr v0) *ᵥ a) i)) ≤ _
    have hw_eq : w (algebraMap K E ((matSym (Sum.inr v0) *ᵥ a) i)) =
        v0 ((matSym (Sum.inr v0) *ᵥ a) i) := rfl
    rw [hw_eq]
    have hle := haInf v0 i
    rw [hL_dom_inf, hc_dom_inf, Real.exp_one_rpow, Real.exp_add, Real.exp_log hT_pos] at hle
    have hdot : dotForms matSym (Sum.inr v0) i a = (matSym (Sum.inr v0) *ᵥ a) i :=
      dotForm_apply _ _
    rw [hdot] at hle
    refine hle.trans_eq ?_
    congr 1
    rw [mul_comm _ (Real.log Q), ← Real.rpow_def_of_pos hQ]
    congr 1
    have hmult_eq : (w.mult : ℝ) / Module.finrank ℚ E =
        (v0.mult : ℝ) / Module.finrank ℚ K *
          ((localDeg K (Sum.inr w) : ℝ) / Module.finrank K E) :=
      infinitePlace_mult_div_finrank_eq (K := K) (E := E) w
    have hwm_ne : (w.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w.mult_ne_zero
    have hvm_ne : (v0.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v0.mult_ne_zero
    have hK_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hE_ne : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hKE_ne : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hratio : ((Module.finrank ℚ E : ℝ) / w.mult) *
        ((localDeg K (Sum.inr w) : ℝ) / Module.finrank K E) =
        (Module.finrank ℚ K : ℝ) / v0.mult := by
      field_simp [hwm_ne, hvm_ne, hK_ne, hE_ne, hKE_ne] at hmult_eq ⊢
      linarith
    simp only [liftWeights_apply, hdown]
    calc ((Module.finrank ℚ K : ℝ) / v0.mult) *
            ((i.val : ℝ) * c (Sum.inr v0) 1 + ((d - i.val : ℕ) : ℝ) * c (Sum.inr v0) 0)
        = ((Module.finrank ℚ E : ℝ) / w.mult) *
            ((localDeg K (Sum.inr w) : ℝ) / Module.finrank K E) *
            ((i.val : ℝ) * c (Sum.inr v0) 1 + ((d - i.val : ℕ) : ℝ) * c (Sum.inr v0) 0) := by
          rw [hratio]
      _ = ((Module.finrank ℚ E : ℝ) / w.mult) *
            ((i.val : ℝ) *
                (((localDeg K (Sum.inr w) : ℝ) / Module.finrank K E) * c (Sum.inr v0) 1) +
              ((d - i.val : ℕ) : ℝ) *
                (((localDeg K (Sum.inr w) : ℝ) / Module.finrank K E) * c (Sum.inr v0) 0)) := by
          ring
  -- Multiply over all places of `E`.
  have hL_E : ∀ u : Place E, LinearIndependent E (liftForms K E L u) :=
    liftForms_linearIndependent hL
  have hLout_E : ∀ u ∉ liftPlaces K S, liftForms K E L u = coordForms E 2 u :=
    fun _ hu ↦ liftForms_out hLout hu
  have hcout_E : ∀ u ∉ liftPlaces K S, liftWeights K E c u = 0 :=
    fun _ hu ↦ liftWeights_out hcout hu
  have hfin_r (r : Fin d) :
      Function.HasFiniteMulSupport
        (fun u : Place E ↦ twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q u (x r)) :=
    hasFiniteMulSupport_twistedLocalHeight hL_E
      (finite_range_of_out_eq (f₀ := fun i : Fin 2 ↦ Pi.single i (1 : E)) fun u hu ↦ by
        rw [hLout_E u hu]; ext i j; exact congrFun (coordForms_apply u i) j)
      (hasFiniteSupport_of_out_eq_zero hcout_E) (hx_ne r)
  have hfin_prod :
      Function.HasFiniteMulSupport
        (fun u : Place E ↦
          ∏ r : Fin d, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q u (x r)) :=
    Function.HasFiniteMulSupport.prod hfin_r Finset.univ
  have hfin_arch := hasFiniteMulSupport_placeArchFactor (K := E) ((2 : ℝ) ^ d * T)
  have hprod_global :
      ∏ r : Fin d, twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r) ≤
        (2 : ℝ) ^ d * T := by
    calc ∏ r : Fin d, twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r)
        = ∏ r : Fin d, ∏ᶠ u : Place E,
            twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q u (x r) :=
          Finset.prod_congr rfl fun r _ ↦ twistedHeight_of_ne_zero (hx_ne r)
      _ = ∏ᶠ u : Place E, ∏ r : Fin d,
            twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q u (x r) :=
          (finprod_prod_comm Finset.univ _ (fun r _ ↦ hfin_r r)).symm
      _ ≤ ∏ᶠ u : Place E, placeArchFactor ((2 : ℝ) ^ d * T) u := by
          refine finprod_le_finprod₀ hfin_prod
            (fun u ↦ Finset.prod_nonneg fun r _ ↦ twistedLocalHeight_nonneg hQ.le u (x r))
            hfin_arch fun u ↦ ?_
          cases u with
          | inl q => simpa [placeArchFactor_inl] using hlocal_fin q
          | inr w => simpa [placeArchFactor_inr] using hlocal_inf w
      _ = (2 : ℝ) ^ d * T := finprod_placeArchFactor_eq (by positivity)
  -- Pick `r₀ : Fin d` minimizing `twistedHeight`.
  have hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd1⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_min⟩ :=
    Finset.exists_min_image Finset.univ
      (fun r : Fin d ↦ twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r)) hne_d
  have hr₀_pow :
      twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r₀) ^ d ≤ (2 : ℝ) ^ d * T := by
    calc twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r₀) ^ d
        = ∏ _ : Fin d, twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r₀) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ r : Fin d, twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ twistedHeight_nonneg hQ.le _) fun r _ ↦
            hr₀_min r (Finset.mem_univ r)
      _ ≤ (2 : ℝ) ^ d * T := hprod_global
  refine ⟨E, inferInstance, hNF_E, inferInstance, x r₀, hx_ne r₀, ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hr₀_rpow := Real.rpow_le_rpow
    (pow_nonneg (twistedHeight_nonneg hQ.le _) _) hr₀_pow (one_div_nonneg.mpr hd_pos.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (twistedHeight_nonneg hQ.le _),
    mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hr₀_rpow
  calc twistedHeight (liftForms K E L) (liftWeights K E c) Q (x r₀)
      ≤ ((2 : ℝ) ^ d * (Kconst * Δ₂ ^ ((d : ℝ) / 2))) ^ ((1 : ℝ) / d) := hr₀_rpow
    _ = 2 * Kconst ^ ((1 : ℝ) / d) * Δ₂ ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hKconst_pos.le (Real.rpow_nonneg hΔ₂_pos.le _),
          ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
          mul_one_div_cancel hd_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hΔ₂_pos.le, ← mul_assoc]
        congr 2
        field_simp [hd_pos.ne']
    _ ≤ 2 * (1 + ε / 2) * Δ₂ ^ ((1 : ℝ) / 2) := by
        gcongr
    _ = (2 + ε) * Δ₂ ^ ((1 : ℝ) / 2) := by ring

end FinTwo

end NumberField
