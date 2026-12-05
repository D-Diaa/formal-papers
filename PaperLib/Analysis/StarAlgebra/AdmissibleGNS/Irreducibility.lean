/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.AdmissibleGNS.RadonNikodym

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Algebra.Star.Basic
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.StarAlgebra.GNS.FiniteDimensional

/-!
# Segal's Pure-Functional Irreducibility Equivalence and Matrix Witnesses

Building on `PaperLib.Analysis.StarAlgebra.AdmissibleGNS.RadonNikodym`, this module proves
Segal's three-way equivalence (`IsAdmissible.tfae_isPure`) for a nonzero Hilbert-admissible
positive functional `φ` on a unital complex $*$-algebra: purity (`φ.IsPure`), triviality of the
GNS commutant (`φ.gnsCommutant hφ = Set.range (algebraMap ℂ _)`), and topological irreducibility
of `φ.boundedRepresentation hφ`.

It also proves automatic admissibility on finite-dimensional complex $*$-algebras
(`isAdmissible_of_finiteDimensional`) and furnishes concrete $M_2(\mathbb{C})$ separation witnesses:
the pure diagonal vector state `matrixVecZeroFunctional` and the faithful impure normalized trace
`matrixNormTraceFunctional`.

## Main declarations

* `TauCeti.StarPositiveFunctional.hilbertCyclicVector_ne_zero_of_ne_zero`,
  `TauCeti.StarPositiveFunctional.nontrivial_hilbertGNS_of_ne_zero`: nontriviality of the GNS
  Hilbert space for a nonzero positive functional.
* `TauCeti.StarPositiveFunctional.IsAdmissible.tfae_isPure`,
  `TauCeti.StarPositiveFunctional.IsAdmissible.isPure_iff_gnsCommutant_eq_range_algebraMap`,
  `TauCeti.StarPositiveFunctional.IsAdmissible.isPure_iff_forall_isClosed_invariant`:
  Segal's pure-functional irreducibility equivalence and its pairwise corollaries.
* `TauCeti.StarPositiveFunctional.isAdmissible_of_finiteDimensional`: automatic admissibility in
  finite dimensions.
* `TauCeti.StarPositiveFunctional.matrixVecZeroFunctional`,
  `TauCeti.StarPositiveFunctional.isPure_matrixVecZeroFunctional`,
  `TauCeti.StarPositiveFunctional.matrixNormTraceFunctional`,
  `TauCeti.StarPositiveFunctional.not_isPure_matrixNormTraceFunctional`: pure and faithful impure
  admissible states on $M_2(\mathbb{C})$.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProduct InnerProductSpace NNReal

namespace TauCeti.StarPositiveFunctional

section HilbertCLMHelpers
private theorem clm_algebraMap_nonneg_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (c : ℂ) : (0 : H →L[ℂ] H) ≤ algebraMap ℂ (H →L[ℂ] H) c ↔ 0 ≤ c := by
  rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.nonneg_iff_isPositive,
    ← ContinuousLinearMap.isPositive_toLinearMap_iff, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_one]
  exact LinearMap.isPositive_one.isPositive_smul_iff (one_ne_zero' (H →ₗ[ℂ] H))

private theorem clm_algebraMap_le_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (c d : ℂ) :
    algebraMap ℂ (H →L[ℂ] H) c ≤ algebraMap ℂ (H →L[ℂ] H) d ↔ c ≤ d := by
  rw [← sub_nonneg, ← map_sub, clm_algebraMap_nonneg_iff (H := H), sub_nonneg]

private theorem clm_shifted_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    0 ≤ (((2 * ‖T‖ + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (T + (‖T‖ : ℂ) • (1 : H →L[ℂ] H)) ∧
      (((2 * ‖T‖ + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (T + (‖T‖ : ℂ) • (1 : H →L[ℂ] H)) ≤ 1 := by
  have hpos {X : H →L[ℂ] H} {r : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) : 0 ≤ (r : ℂ) • X :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr <|
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hX).smul_of_nonneg (Complex.zero_le_real.mpr hr)
  have hMeq (s : ℝ) : algebraMap ℝ (H →L[ℂ] H) s = (s : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ s, Complex.coe_algebraMap]
  have hd : 0 < 2 * ‖T‖ + 1 := by linarith [norm_nonneg T]
  refine ⟨hpos (by rw [← hMeq]; simpa [sub_neg_eq_add] using
      sub_nonneg.mpr hT.neg_algebraMap_norm_le_self) (inv_nonneg.mpr hd.le), sub_nonneg.mp ?_⟩
  have hle : T + (‖T‖ : ℂ) • 1 ≤ ((2 * ‖T‖ + 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← hMeq, ← hMeq, map_add, two_mul, map_add, map_one]
    exact (add_le_add_left hT.le_algebraMap_norm_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hs := hpos (sub_nonneg.mpr hle) (inv_nonneg.mpr hd.le)
  rwa [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one,
    one_smul] at hs

private theorem clm_selfAdjoint_mem_range_of_irreducible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {S : Set (H →L[ℂ] H)}
    (hirr : ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ x ∈ S, ∀ ξ ∈ K, x ξ ∈ K) → K = ⊥ ∨ K = ⊤)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hcomm : ∀ x ∈ S, Commute T x) :
    T ∈ Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  by_contra hnot
  obtain ⟨t₁, ht₁⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) T hT
  have hex_ne : ∃ t₂ ∈ spectrum ℝ T, t₂ ≠ t₁ := by
    by_contra! hall; apply hnot; refine ⟨(t₁ : ℂ), ?_⟩
    have hId : cfc (fun t : ℝ ↦ t) T = cfc (fun _ : ℝ ↦ t₁) T := cfc_congr fun t ht ↦ hall t ht
    rw [cfc_id' ℝ T, cfc_const t₁ T] at hId; rw [hId]; simp [Algebra.algebraMap_eq_smul_one]
  obtain ⟨t₂, ht₂, hne⟩ := hex_ne
  let a : ℝ := min t₁ t₂; let b : ℝ := max t₁ t₂; let s : ℝ := (a + b) / 2
  have ha_mem : a ∈ spectrum ℝ T := by
    rcases min_cases t₁ t₂ with ⟨h, -⟩ | ⟨h, -⟩ <;> rwa [show a = min t₁ t₂ from rfl, h]
  have hb_mem : b ∈ spectrum ℝ T := by
    rcases max_cases t₁ t₂ with ⟨h, -⟩ | ⟨h, -⟩ <;> rwa [show b = max t₁ t₂ from rfl, h]
  have has : a < s := by dsimp [a, b, s]; linarith [min_lt_max.mpr hne.symm]
  have hsb : s < b := by dsimp [a, b, s]; linarith [min_lt_max.mpr hne.symm]
  let f : ℝ → ℝ := fun t ↦ max 0 (s - t); let g : ℝ → ℝ := fun t ↦ max 0 (t - s)
  have hf_cont : Continuous f := continuous_const.max (continuous_const.sub continuous_id)
  have hg_cont : Continuous g := continuous_const.max (continuous_id.sub continuous_const)
  let F : H →L[ℂ] H := cfc f T; let G : H →L[ℂ] H := cfc g T
  have hGF : G * F = 0 := by
    dsimp [F, G]
    rw [← cfc_mul g f T hg_cont.continuousOn hf_cont.continuousOn, cfc_congr (g := (0 : ℝ → ℝ))
      (fun t _ ↦ by
        dsimp [f, g]; rcases le_total t s with hts | hst
        · rw [max_eq_left (sub_nonpos.mpr hts), zero_mul]
        · rw [max_eq_left (sub_nonpos.mpr hst), mul_zero]), cfc_zero ℝ T]
  have hne0 (h : ℝ → ℝ) (hh : Continuous h) {x : ℝ} (hx : x ∈ spectrum ℝ T) (hpos : 0 < h x) :
      cfc h T ≠ 0 := fun h0 ↦ by
    have hsp : h x ∈ spectrum ℝ (cfc h T) := by
      rw [cfc_map_spectrum h T hT hh.continuousOn]; exact ⟨x, hx, rfl⟩
    rw [h0, spectrum.zero_eq] at hsp; exact hpos.ne' (Set.mem_singleton_iff.mp hsp)
  have hF_ne : F ≠ 0 := hne0 f hf_cont ha_mem (lt_max_of_lt_right (sub_pos.mpr has))
  have hG_ne : G ≠ 0 := hne0 g hg_cont hb_mem (lt_max_of_lt_right (sub_pos.mpr hsb))
  let K : Submodule ℂ H := F.range.topologicalClosure
  have hK_inv : ∀ x ∈ S, ∀ ξ ∈ K, x ξ ∈ K := fun x hx ξ hξ ↦ by
    rw [← SetLike.mem_coe] at hξ ⊢; rw [Submodule.topologicalClosure_coe] at hξ
    refine closure_minimal (fun _ ↦ ?_)
      (F.range.isClosed_topologicalClosure.preimage x.continuous) hξ
    rintro ⟨η, rfl⟩; change x (F η) ∈ K
    rw [show x (F η) = F (x η) from DFunLike.congr_fun ((hcomm x hx).cfc_real f).symm η]
    exact Submodule.le_topologicalClosure _ ⟨x η, rfl⟩
  rcases hirr K F.range.isClosed_topologicalClosure hK_inv with hK_bot | hK_top
  · exact hF_ne <| ContinuousLinearMap.ext fun η ↦ by
      have hmem : F η ∈ K := Submodule.le_topologicalClosure _ ⟨η, rfl⟩
      rwa [hK_bot, Submodule.mem_bot] at hmem
  · refine hG_ne <| ContinuousLinearMap.ext fun η ↦ LinearMap.mem_ker.mp ?_
    exact Submodule.topologicalClosure_minimal _ (by
      rintro _ ⟨ζ, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        ← mul_apply_eq_comp, hGF]; rfl) G.isClosed_ker (hK_top ▸ Submodule.mem_top)
end HilbertCLMHelpers

section SegalIrreducibility
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- For a nonzero positive functional `φ`, `φ.hilbertCyclicVector` is nonzero. -/
theorem hilbertCyclicVector_ne_zero_of_ne_zero {φ : StarPositiveFunctional A} (h0 : φ ≠ 0) :
    φ.hilbertCyclicVector ≠ 0 := fun hcyc ↦
  h0 <| φ.apply_one_eq_zero_iff.mp <| by
    rw [← φ.inner_hilbertCyclicVector_self, hcyc, inner_zero_left]

/-- For a nonzero positive functional `φ`, `φ.HilbertGNS` is nontrivial. -/
theorem nontrivial_hilbertGNS_of_ne_zero {φ : StarPositiveFunctional A} (h0 : φ ≠ 0) :
    Nontrivial φ.HilbertGNS :=
  ⟨φ.hilbertCyclicVector, 0, φ.hilbertCyclicVector_ne_zero_of_ne_zero h0⟩

private theorem selfAdjoint_mem_range_algebraMap_of_isPure {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (hpure : φ.IsPure) {H : φ.HilbertGNS →L[ℂ] φ.HilbertGNS}
    (hH_sa : IsSelfAdjoint H) (hH_comm : H ∈ φ.gnsCommutant hφ) :
    H ∈ Set.range (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) := by
  have hNT : Nontrivial φ.HilbertGNS := φ.nontrivial_hilbertGNS_of_ne_zero hpure.1
  let M : ℝ := ‖H‖
  have hdenom_pos : 0 < 2 * M + 1 := by linarith [norm_nonneg H]
  let S : φ.HilbertGNS →L[ℂ] φ.HilbertGNS :=
    (((2 * M + 1)⁻¹ : ℝ) : ℂ) • (H + (M : ℂ) • (1 : φ.HilbertGNS →L[ℂ] φ.HilbertGNS))
  obtain ⟨hS_pos, hS_le_one⟩ := clm_shifted_bounds (H := φ.HilbertGNS) hH_sa
  have hS_comm : S ∈ φ.gnsCommutant hφ :=
    φ.smul_mem_gnsCommutant _ <| φ.add_mem_gnsCommutant hH_comm <| by
      simpa only [Algebra.algebraMap_eq_smul_one] using φ.algebraMap_mem_gnsCommutant hφ (M : ℂ)
  obtain ⟨c, hc_le, hc_eq⟩ := hpure.2 (φ.functionalOfCommutant hφ S hS_comm hS_pos)
    (φ.functionalOfCommutant_le_self hφ S hS_comm hS_pos hS_le_one)
  let C_op : φ.HilbertGNS →L[ℂ] φ.HilbertGNS :=
    algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) ((c : ℝ) : ℂ)
  have hC_pos : 0 ≤ C_op :=
    (clm_algebraMap_nonneg_iff (H := φ.HilbertGNS) _).mpr (Complex.zero_le_real.mpr c.2)
  have hC_le_one : C_op ≤ 1 := by
    rw [← map_one (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)),
      clm_algebraMap_le_iff (H := φ.HilbertGNS), ← Complex.ofReal_one, Complex.real_le_real]
    exact hc_le
  have hPhi_eq : φ.commutantUnitIntervalOrderIso hφ ⟨S, hS_comm, hS_pos, hS_le_one⟩ =
      φ.commutantUnitIntervalOrderIso hφ
        ⟨C_op, φ.algebraMap_mem_gnsCommutant hφ _, hC_pos, hC_le_one⟩ := by
    apply Subtype.ext; ext a
    rw [commutantUnitIntervalOrderIso_apply, commutantUnitIntervalOrderIso_apply,
      ← φ.functionalOfCommutant_apply hφ S hS_comm hS_pos a,
      DFunLike.congr_fun hc_eq a, nnreal_smul_apply, NNReal.smul_def, Complex.real_smul]
    change (c : ℂ) * φ a = (innerSL ℂ φ.hilbertCyclicVector) (C_op (φ.hilbertClassMap a))
    rw [show C_op (φ.hilbertClassMap a) = ((c : ℝ) : ℂ) • φ.hilbertClassMap a by
        rw [show C_op = ((c : ℝ) : ℂ) • 1 from Algebra.algebraMap_eq_smul_one _, smul_apply,
          one_apply_eq_self],
      map_smul, innerSL_apply_apply, φ.inner_hilbertCyclicVector_hilbertClassMap, smul_eq_mul]
  have hSC : S = C_op :=
    congrArg Subtype.val ((φ.commutantUnitIntervalOrderIso hφ).injective hPhi_eq)
  refine ⟨(((2 * M + 1) * (c : ℝ) - M : ℝ) : ℂ), ?_⟩
  have hinv : ((2 * M + 1 : ℝ) : ℂ) • S = H + (M : ℂ) • 1 := by
    change ((2 * M + 1 : ℝ) : ℂ) • (((2 * M + 1)⁻¹ : ℝ) : ℂ) • (H + (M : ℂ) • 1) = _
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hdenom_pos.ne',
      Complex.ofReal_one, one_smul]
  rw [Algebra.algebraMap_eq_smul_one, show H = ((2 * M + 1 : ℝ) : ℂ) • C_op - (M : ℂ) • 1 by
    rw [← hSC, hinv, add_sub_cancel_right],
    show C_op = ((c : ℝ) : ℂ) • 1 from Algebra.algebraMap_eq_smul_one _, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

private theorem gnsCommutant_eq_range_algebraMap_of_selfAdjoint {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible)
    (hsa : ∀ H : φ.HilbertGNS →L[ℂ] φ.HilbertGNS, IsSelfAdjoint H → H ∈ φ.gnsCommutant hφ →
      H ∈ Set.range (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS))) :
    φ.gnsCommutant hφ = Set.range (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) := by
  refine Set.Subset.antisymm (fun T hT ↦ ?_) fun _ ↦ ?_
  · have hre_comm : (realPart T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) ∈ φ.gnsCommutant hφ := fun a ↦ by
      rw [realPart_apply_coe, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hT a,
        φ.star_mem_gnsCommutant hT a]
    have him_comm : (imaginaryPart T : φ.HilbertGNS →L[ℂ] φ.HilbertGNS) ∈ φ.gnsCommutant hφ :=
      fun a ↦ by
        rw [imaginaryPart_apply_coe, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, sub_mul, mul_sub, hT a, φ.star_mem_gnsCommutant hT a]
    obtain ⟨c₁, hc₁⟩ := hsa (realPart T) (realPart T).2 hre_comm
    obtain ⟨c₂, hc₂⟩ := hsa (imaginaryPart T) (imaginaryPart T).2 him_comm
    refine ⟨c₁ + Complex.I * c₂, ?_⟩
    rw [map_add, map_mul, hc₁, hc₂, ← Algebra.smul_def, realPart_add_I_smul_imaginaryPart]
  · rintro ⟨c, rfl⟩; exact φ.algebraMap_mem_gnsCommutant hφ c

/-- **Segal's pure-functional irreducibility theorem (`List.TFAE` form).** For a nonzero
Hilbert-admissible positive functional `φ` on a unital complex $*$-algebra `A`, purity, triviality
of the GNS commutant, and topological irreducibility of `φ.boundedRepresentation hφ` are
equivalent. -/
theorem IsAdmissible.tfae_isPure {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible)
    (h0 : φ ≠ 0) :
    List.TFAE
      [φ.IsPure,
       φ.gnsCommutant hφ = Set.range (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)),
       ∀ K : Submodule ℂ φ.HilbertGNS, IsClosed (K : Set φ.HilbertGNS) →
         (∀ a : A, ∀ ξ ∈ K, φ.boundedRepresentation hφ a ξ ∈ K) → K = ⊥ ∨ K = ⊤] := by
  have hNT : Nontrivial φ.HilbertGNS := φ.nontrivial_hilbertGNS_of_ne_zero h0
  tfae_have 1 → 2 := fun hpure ↦
    gnsCommutant_eq_range_algebraMap_of_selfAdjoint hφ fun H hH_sa hH_comm ↦
      selfAdjoint_mem_range_algebraMap_of_isPure hφ hpure hH_sa hH_comm
  tfae_have 2 → 3 := by
    intro hcomm_triv K hK_closed hK_inv
    have hK_compl : CompleteSpace K := hK_closed.completeSpace_coe
    have hK_orth : K.HasOrthogonalProjection := .ofCompleteSpace K
    have hP_comm : K.starProjection ∈ φ.gnsCommutant hφ := fun a ↦ by
      refine (Submodule.isReducing_coe_iff_commute_starProjection.mp ?_).eq
      rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
      refine ⟨(Module.End.mem_invtSubmodule _).mpr (hK_inv a), ?_⟩
      rw [← ContinuousLinearMap.star_eq_adjoint, ← StarHomClass.map_star]
      exact (Module.End.mem_invtSubmodule _).mpr (hK_inv (star a))
    rw [hcomm_triv] at hP_comm; obtain ⟨c, hc⟩ := hP_comm
    have hcidem : c * c = c := RingHom.injective (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS))
      (by rw [map_mul, hc]; exact K.isIdempotentElem_starProjection.eq)
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hcidem) with rfl | hc1
    · left; rw [map_zero] at hc; rw [← K.range_starProjection, ← hc]; exact LinearMap.range_zero
    · right; rw [sub_eq_zero.mp hc1, map_one] at hc
      rw [← K.range_starProjection, ← hc]; exact LinearMap.range_id
  tfae_have 3 → 2 := fun hirr ↦
    gnsCommutant_eq_range_algebraMap_of_selfAdjoint hφ fun T hT hT_comm ↦
      clm_selfAdjoint_mem_range_of_irreducible (H := φ.HilbertGNS)
        (S := Set.range (φ.boundedRepresentation hφ))
        (fun K hK hinv ↦ hirr K hK fun a ξ hξ ↦ hinv _ ⟨a, rfl⟩ ξ hξ)
        hT (by rintro _ ⟨a, rfl⟩; exact hT_comm a)
  tfae_have 2 → 1 := by
    intro hcomm_triv; refine ⟨h0, fun ψ hψ ↦ ?_⟩
    let T := φ.radonNikodymOperator ψ
    have hT_comm : T ∈ φ.gnsCommutant hφ := φ.radonNikodymOperator_mem_gnsCommutant hφ hψ
    rw [hcomm_triv] at hT_comm; obtain ⟨c, hc⟩ := hT_comm
    have hc_pos : 0 ≤ c := (clm_algebraMap_nonneg_iff (H := φ.HilbertGNS) c).mp
      (hc.symm ▸ φ.radonNikodymOperator_nonneg ψ)
    have hc_le : c ≤ 1 := (clm_algebraMap_le_iff (H := φ.HilbertGNS) c 1).mp <| by
      rw [hc, map_one]; exact φ.radonNikodymOperator_le_one hψ
    let c₀ : ℝ≥0 := ⟨c.re, hc_pos.1⟩
    refine ⟨c₀, (Complex.le_def.mp hc_le).1, ext fun a ↦ ?_⟩
    rw [← φ.functionalOfCommutant_radonNikodymOperator hφ hψ, functionalOfCommutant_apply]
    change ⟪φ.hilbertCyclicVector, T (φ.hilbertClassMap a)⟫_ℂ = _
    rw [← hc, show c = ((c₀ : ℝ) : ℂ) from Complex.ext rfl hc_pos.2.symm,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right,
      φ.inner_hilbertCyclicVector_hilbertClassMap, nnreal_smul_apply, NNReal.smul_def,
      Complex.real_smul]
  tfae_finish

/-- Pairwise equivalence (1) ↔ (2) in Segal's theorem. -/
theorem IsAdmissible.isPure_iff_gnsCommutant_eq_range_algebraMap {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (h0 : φ ≠ 0) :
    φ.IsPure ↔ φ.gnsCommutant hφ = Set.range (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) :=
  (hφ.tfae_isPure h0).out 1 2

/-- Pairwise equivalence (1) ↔ (3) in Segal's theorem. -/
theorem IsAdmissible.isPure_iff_forall_isClosed_invariant {φ : StarPositiveFunctional A}
    (hφ : φ.IsAdmissible) (h0 : φ ≠ 0) :
    φ.IsPure ↔ ∀ K : Submodule ℂ φ.HilbertGNS, IsClosed (K : Set φ.HilbertGNS) →
      (∀ a : A, ∀ ξ ∈ K, φ.boundedRepresentation hφ a ξ ∈ K) → K = ⊥ ∨ K = ⊤ :=
  (hφ.tfae_isPure h0).out 1 3

/-- Pairwise equivalence (2) ↔ (3) in Segal's theorem. -/
theorem IsAdmissible.gnsCommutant_eq_range_algebraMap_iff_forall_isClosed_invariant
    {φ : StarPositiveFunctional A} (hφ : φ.IsAdmissible) (h0 : φ ≠ 0) :
    φ.gnsCommutant hφ = Set.range (algebraMap ℂ (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)) ↔
      ∀ K : Submodule ℂ φ.HilbertGNS, IsClosed (K : Set φ.HilbertGNS) →
        (∀ a : A, ∀ ξ ∈ K, φ.boundedRepresentation hφ a ξ ∈ K) → K = ⊥ ∨ K = ⊤ :=
  (hφ.tfae_isPure h0).out 2 3

/-- Every positive functional on a finite-dimensional complex $*$-algebra is Hilbert-admissible. -/
theorem isAdmissible_of_finiteDimensional [FiniteDimensional ℂ A]
    (φ : StarPositiveFunctional A) : φ.IsAdmissible := by
  have hSMul : SMulCommClass ℂ A A := ⟨fun c x y ↦ (TauCeti.mul_smul_comm_of_starModule c x y).symm⟩
  exact fun a ↦ (φ.leftMul a).continuous_of_finiteDimensional
end SegalIrreducibility

section MatrixWitnesses
/-- The diagonal vector state $\omega_0(M) = M_{0,0}$ on $M_2(\mathbb{C})$. -/
def matrixVecZeroFunctional : StarPositiveFunctional (Matrix (Fin 2) (Fin 2) ℂ) where
  toLinearMap := { toFun M := M 0 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  square_nonneg M := by
    change 0 ≤ (star M * M) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply]
    exact add_nonneg (star_mul_self_nonneg (M 0 0)) (star_mul_self_nonneg (M 1 0))

/-- Pointwise evaluation `matrixVecZeroFunctional M = M 0 0`. -/
@[simp, grind =] theorem matrixVecZeroFunctional_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixVecZeroFunctional M = M 0 0 := rfl

/-- `matrixVecZeroFunctional` is an admissible state on $M_2(\mathbb{C})$. -/
theorem isAdmissibleState_matrixVecZeroFunctional :
    matrixVecZeroFunctional.IsAdmissibleState :=
  ⟨isAdmissible_of_finiteDimensional matrixVecZeroFunctional, by simp⟩

/-- `matrixVecZeroFunctional` is a pure positive functional on $M_2(\mathbb{C})$. -/
theorem isPure_matrixVecZeroFunctional : matrixVecZeroFunctional.IsPure := by
  refine ⟨by rw [ne_eq, ← apply_one_eq_zero_iff]; simp, fun ψ hψ ↦ ?_⟩
  let E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ Matrix.single i j (1 : ℂ)
  have hE_sq (i j : Fin 2) : star (E i j) * E i j = E j j := by
    ext r s; fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [E, Matrix.mul_apply, Matrix.single]
  have hψ_E11 : ψ (E 1 1) = 0 := by
    rw [← hE_sq 1 1]
    exact le_antisymm ((hψ (E 1 1)).trans_eq (by rw [hE_sq 1 1]; simp [E])) (ψ.square_nonneg _)
  have hψ_E01 : ψ (E 0 1) = 0 := by
    have hcs := ψ.norm_apply_sq_le (E 0 1)
    rw [hE_sq 0 1, hψ_E11, Complex.zero_re, mul_zero] at hcs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have hψ_E10 : ψ (E 1 0) = 0 := by
    have h10 : E 1 0 = star (E 0 1) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [E, Matrix.single]
    rw [h10, ψ.map_star, hψ_E01, star_zero]
  have hψ_E00_nonneg : 0 ≤ ψ (E 0 0) := hE_sq 0 0 ▸ ψ.square_nonneg (E 0 0)
  have hψ_E00_le : ψ (E 0 0) ≤ 1 := by
    have h := hψ (E 0 0); rw [hE_sq 0 0] at h; simpa [E] using h
  let c : ℝ≥0 := ⟨(ψ (E 0 0)).re, hψ_E00_nonneg.1⟩
  have hc_eq : (c : ℂ) = ψ (E 0 0) := Complex.ext rfl hψ_E00_nonneg.2
  refine ⟨c, (Complex.le_def.mp hψ_E00_le).1, ext fun M ↦ ?_⟩
  conv_lhs => rw [show M = M 0 0 • E 0 0 + M 0 1 • E 0 1 + M 1 0 • E 1 0 + M 1 1 • E 1 1 by
    ext r s; fin_cases r <;> fin_cases s <;> simp [E]]
  simp only [map_add, map_smul, hψ_E01, hψ_E10, hψ_E11, smul_eq_mul, nnreal_smul_apply,
    NNReal.smul_def, Complex.real_smul, matrixVecZeroFunctional_apply, ← hc_eq]
  ring

/-- The normalized trace $\tau(M) = \frac{1}{2}(M_{0,0} + M_{1,1})$ on $M_2(\mathbb{C})$. -/
def matrixNormTraceFunctional : StarPositiveFunctional (Matrix (Fin 2) (Fin 2) ℂ) where
  toLinearMap :=
    { toFun M := (2 : ℂ)⁻¹ * (M 0 0 + M 1 1)
      map_add' M N := by simp only [Matrix.add_apply]; ring
      map_smul' c M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  square_nonneg M := by
    change 0 ≤ (2 : ℂ)⁻¹ * ((star M * M) 0 0 + (star M * M) 1 1)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.star_apply]
    have hhalf : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
      rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact mul_nonneg hhalf (add_nonneg
      (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
      (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)))

/-- Pointwise evaluation `matrixNormTraceFunctional M = (2 : ℂ)⁻¹ * (M 0 0 + M 1 1)`. -/
@[simp, grind =] theorem matrixNormTraceFunctional_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixNormTraceFunctional M = (2 : ℂ)⁻¹ * (M 0 0 + M 1 1) := rfl

/-- `matrixNormTraceFunctional` is an admissible state on $M_2(\mathbb{C})$. -/
theorem isAdmissibleState_matrixNormTraceFunctional :
    matrixNormTraceFunctional.IsAdmissibleState :=
  ⟨isAdmissible_of_finiteDimensional matrixNormTraceFunctional, by norm_num⟩

/-- `matrixNormTraceFunctional` is faithful: its GNS null submodule is `⊥`. -/
@[simp] theorem matrixNormTraceFunctional_nullSubmodule_eq_bot :
    matrixNormTraceFunctional.nullSubmodule = ⊥ := by
  rw [eq_bot_iff]; intro M hM
  rw [mem_nullSubmodule_iff_apply_star_mul_self_eq_zero] at hM
  change (2 : ℂ)⁻¹ * ((star M * M) 0 0 + (star M * M) 1 1) = 0 at hM
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hM
  simp only [Matrix.star_apply] at hM
  have hre := congrArg Complex.re ((mul_eq_zero.mp hM).resolve_left (inv_ne_zero (by norm_num)))
  simp only [Complex.add_re, Complex.zero_re, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  have hsq0 (x y z w : ℝ) (h : x ^ 2 + y ^ 2 + (z ^ 2 + w ^ 2) = 0) : x = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w])
  ext i j; fin_cases i <;> fin_cases j
  · exact norm_eq_zero.mp (hsq0 ‖M 0 0‖ ‖M 1 0‖ ‖M 0 1‖ ‖M 1 1‖ hre)
  · exact norm_eq_zero.mp (hsq0 ‖M 0 1‖ ‖M 0 0‖ ‖M 1 0‖ ‖M 1 1‖ (by linarith))
  · exact norm_eq_zero.mp (hsq0 ‖M 1 0‖ ‖M 0 0‖ ‖M 0 1‖ ‖M 1 1‖ (by linarith))
  · exact norm_eq_zero.mp (hsq0 ‖M 1 1‖ ‖M 0 0‖ ‖M 1 0‖ ‖M 0 1‖ (by linarith))

/-- The faithful normalized trace `matrixNormTraceFunctional` on $M_2(\mathbb{C})$ is not pure. -/
theorem not_isPure_matrixNormTraceFunctional : ¬ matrixNormTraceFunctional.IsPure := by
  intro hpure
  let ψ : StarPositiveFunctional (Matrix (Fin 2) (Fin 2) ℂ) := (2⁻¹ : ℝ≥0) • matrixVecZeroFunctional
  have hψ_le : ψ ≤ matrixNormTraceFunctional := fun M ↦ by
    simp only [ψ, nnreal_smul_apply, NNReal.smul_def, Complex.real_smul, NNReal.coe_inv,
      NNReal.coe_ofNat, matrixVecZeroFunctional_apply, matrixNormTraceFunctional_apply,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) ?_
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply]
      exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)
    · rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
  obtain ⟨c, _, hc_eq⟩ := hpure.2 ψ hψ_le
  have h00 := DFunLike.congr_fun hc_eq (Matrix.single 0 0 (1 : ℂ))
  have h11 := DFunLike.congr_fun hc_eq (Matrix.single 1 1 (1 : ℂ))
  have hs00 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) 1 1 = 0 := by simp [Matrix.single]
  have hs11 : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) 0 0 = 0 := by simp [Matrix.single]
  simp only [ψ, nnreal_smul_apply, NNReal.smul_def, Complex.real_smul, NNReal.coe_inv,
    NNReal.coe_ofNat, matrixVecZeroFunctional_apply, matrixNormTraceFunctional_apply,
    Matrix.single_apply_same, hs00, hs11, add_zero, zero_add, mul_one, mul_zero] at h00 h11
  rw [(mul_eq_zero.mp h11.symm).resolve_right (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0)),
    zero_mul] at h00
  norm_num at h00
end MatrixWitnesses

end TauCeti.StarPositiveFunctional
