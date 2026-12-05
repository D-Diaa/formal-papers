/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.SegalBargmann
public import PaperLib.Analysis.SymmetricFock.WeylInversion

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Contraction Second Quantization Trace Class and Gaussian Weyl Representation

Finite-mode symmetric tensor sector dimension bounds (`Nat.multichoose n k`), positivity and
trace-class membership of contraction second quantizations $\Gamma(r I_{\mathbb{C}^n})$ for
$0 \le r < 1$, and their Gaussian-weighted strong Weyl integral representation on
`SymFock (EuclideanSpace ℂ (Fin n))`.

## Main declarations

* `SymmetricFock.finrank_symSector_le`
* `SymmetricFock.mem_traceClass_secondQuantContraction_smul`
* `SymmetricFock.strongIntegral_gaussian_weylOp_eq_secondQuantContraction`
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Set Submodule TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private abbrev ESp (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev Fock (n : ℕ) := SymFock (ESp n)

private abbrev TC (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule

private lemma inner_self_ofReal {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (z : K) : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl

private lemma isPos_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {T : K →L[ℂ] K} :
    T.IsPositive ↔ (∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) ∧ ∀ x, 0 ≤ (⟪x, T x⟫_ℂ).re := by
  rw [ContinuousLinearMap.isPositive_def]
  exact and_congr Iff.rfl (forall_congr' fun x ↦ by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
      inner_conj_symm])

private def symCreate (n : ℕ) : ∀ k : ℕ, Sym (Fin n) k → SymSector (ESp n) k
  | 0, _ => symPow 0 0
  | k + 1, s =>
    let hne : (s : Multiset (Fin n)).toFinset.Nonempty :=
      let ⟨a, ha⟩ := Sym.exists_mem s; ⟨a, Multiset.mem_toFinset.mpr ha⟩
    let a := (s : Multiset (Fin n)).toFinset.min' hne
    createSector k (EuclideanSpace.single a 1) (symCreate n k (s.erase a
      (Multiset.mem_toFinset.mp ((s : Multiset (Fin n)).toFinset.min'_mem hne))))

private lemma symCreate_cons (n : ℕ) : ∀ (k : ℕ) (j : Fin n) (t : Sym (Fin n) k),
    symCreate n (k + 1) (j ::ₛ t) = createSector k (EuclideanSpace.single j 1) (symCreate n k t)
  | k, j, t => by
    let s := j ::ₛ t
    have hne : (s : Multiset (Fin n)).toFinset.Nonempty :=
      ⟨j, Multiset.mem_toFinset.mpr (Sym.mem_cons_self j t)⟩
    let a := (s : Multiset (Fin n)).toFinset.min' hne
    have ha : a ∈ s := Multiset.mem_toFinset.mp ((s : Multiset (Fin n)).toFinset.min'_mem hne)
    change createSector k (EuclideanSpace.single a 1) (symCreate n k (s.erase a ha)) = _
    by_cases haj : a = j
    · refine congrArg₂ (fun x y ↦ createSector k (EuclideanSpace.single x 1) (symCreate n k y))
        haj (Sym.coe_injective ?_)
      rw [Sym.coe_erase, haj]; exact Multiset.erase_cons_head j _
    · have hat : a ∈ t := (Sym.mem_cons.mp ha).resolve_left haj
      cases k with
      | zero => exact (Sym.notMem_nil a (Subsingleton.elim t Sym.nil ▸ hat)).elim
      | succ m =>
        let u := t.erase a hat
        have ht : a ::ₛ u = t := Sym.cons_erase hat
        have her : s.erase a ha = j ::ₛ u := Sym.coe_injective <| by
          rw [Sym.coe_erase]; change (j ::ₘ (t : Multiset (Fin n))).erase a = j ::ₘ (u : Multiset _)
          rw [show (t : Multiset (Fin n)) = a ::ₘ (u : Multiset (Fin n)) from
            congrArg Sym.toMultiset ht.symm, Multiset.cons_swap j a, Multiset.erase_cons_head]
        have hcomm := DFunLike.congr_fun (createSector_comm m (EuclideanSpace.single a (1 : ℂ))
          (EuclideanSpace.single j 1)) (symCreate n m u)
        simp only [ContinuousLinearMap.comp_apply] at hcomm
        rw [her, symCreate_cons n m j u, hcomm, ← symCreate_cons n m a u, ht]

private lemma symPow_mem_span_symCreate (n : ℕ) : ∀ (k : ℕ) (f : ESp n),
    symPow k f ∈ Submodule.span ℂ (Set.range (symCreate n k))
  | 0, f => by rw [symPow_zero_eq_const f 0]; exact Submodule.subset_span ⟨Sym.nil, rfl⟩
  | k + 1, f => by
    have hf_sum : f = ∑ j : Fin n, f.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    have haux : ∀ s : Finset (Fin n),
        createSector k (∑ j ∈ s, f.ofLp j • EuclideanSpace.single j (1 : ℂ)) =
          ∑ j ∈ s, f.ofLp j • createSector k (EuclideanSpace.single j (1 : ℂ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => change createSector k 0 = 0; rw [createSector_zero_vec]
      | insert j t hjt ih =>
        rw [Finset.sum_insert hjt, Finset.sum_insert hjt, createSector_add_vec,
          createSector_smul_vec, ih]
    have hc : createSector k f (symPow k f) ∈ Submodule.span ℂ (Set.range (symCreate n (k + 1))) :=
      by
      rw [show createSector k f = ∑ j : Fin n, f.ofLp j •
        createSector k (EuclideanSpace.single j (1 : ℂ)) by rw [← haux Finset.univ, ← hf_sum],
        sum_apply]
      refine sum_mem fun j _ ↦ smul_mem _ _ <| Submodule.span_induction
        (fun _ ⟨t, ht⟩ ↦ ht ▸ symCreate_cons n k j t ▸ Submodule.subset_span ⟨j ::ₛ t, rfl⟩)
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun c _ _ hx ↦ by rw [map_smul]; exact smul_mem _ c hx)
        (symPow_mem_span_symCreate n k f)
    rw [createSector_symPow_self] at hc
    have hne : ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsm := smul_mem _ (((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ)⁻¹) hc
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm

/-- Every `k`-particle symmetric sector of `EuclideanSpace ℂ (Fin n)` has complex dimension at most
`Nat.multichoose n k`. -/
theorem finrank_symSector_le (n k : ℕ) :
    Module.finrank ℂ (SymSector (EuclideanSpace ℂ (Fin n)) k) ≤ Nat.multichoose n k := by
  let S := Submodule.span ℂ (Set.range (symCreate n k))
  have hsub : Submodule.span ℂ (Set.range (symPow (H := ESp n) k)) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact symPow_mem_span_symCreate n k f)
  have htop : S = ⊤ := top_unique <| by
    rw [← topologicalClosure_span_range_symPow (H := ESp n) k]
    intro x hx
    change x ∈ ((Submodule.span ℂ (Set.range (symPow (H := ESp n) k))).topologicalClosure :
      Set _) at hx
    rw [Submodule.topologicalClosure_coe] at hx
    exact closure_minimal hsub S.isClosed_of_finiteDimensional hx
  exact ((LinearEquiv.ofTop S htop).finrank_eq.symm.trans_le
    (finrank_range_le_card (symCreate n k))).trans_eq (Sym.card_sym_fin_eq_multichoose n k)

private lemma multichoose_le_pow : ∀ n k : ℕ, Nat.multichoose n k ≤ (k + 1) ^ n
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [Nat.multichoose_succ_succ]
    calc Nat.multichoose n (k + 1) + Nat.multichoose (n + 1) k
        ≤ (k + 2) ^ n + (k + 1) * (k + 1) ^ n := by
          rw [← pow_succ']; exact add_le_add (multichoose_le_pow n (k + 1)) (multichoose_le_pow _ k)
      _ ≤ (k + 2) ^ n + (k + 1) * (k + 2) ^ n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) n)) _
      _ = (k + 2) ^ (n + 1) := by rw [pow_succ']; ring

private abbrev FockIdx (n : ℕ) := Σ k : ℕ, Fin (Module.finrank ℂ (SymSector (ESp n) k))

private def fockBasis (n : ℕ) : HilbertBasis (FockIdx n) ℂ (Fock n) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p : FockIdx n ↦ sectorIncl p.1 (stdOrthonormalBasis ℂ (SymSector (ESp n) p.1) p.2))
    ⟨fun p ↦ (norm_sectorIncl p.1 _).trans ((stdOrthonormalBasis ℂ _).orthonormal.1 p.2),
      fun {p q} hpq ↦ by
        rcases p with ⟨k₁, i₁⟩; rcases q with ⟨k₂, i₂⟩
        rcases eq_or_ne k₁ k₂ with rfl | hne
        · rw [inner_sectorIncl_left, sectorIncl_apply_same]
          exact (stdOrthonormalBasis ℂ _).orthonormal.2 fun hi ↦ hpq (Sigma.ext rfl (heq_of_eq hi))
        · rw [inner_sectorIncl_left, sectorIncl_apply_of_ne hne, inner_zero_right]⟩
    ((Submodule.eq_bot_iff _).mpr fun Ψ hΨ ↦ lp.ext <| funext fun k ↦ by
      let b := stdOrthonormalBasis ℂ (SymSector (ESp n) k)
      refine b.repr.map_eq_zero_iff.mp (by
        ext i; rw [b.repr_apply_apply, WithLp.ofLp_zero, Pi.zero_apply]
        simpa [inner_sectorIncl_left] using
          (Submodule.mem_orthogonal _ _).mp hΨ _ (Submodule.subset_span ⟨⟨k, i⟩, rfl⟩)))

private lemma fockBasis_apply (n : ℕ) (p : FockIdx n) :
    fockBasis n p = sectorIncl p.1 (stdOrthonormalBasis ℂ (SymSector (ESp n) p.1) p.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p

private lemma norm_smul_id_le_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖(s : ℂ) • ContinuousLinearMap.id ℂ H‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hs0).trans (by simpa using hs1)

private lemma secondQuantContraction_smul_id_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {c : ℂ} (hc : ‖c • ContinuousLinearMap.id ℂ H‖ ≤ 1)
    (Ψ : SymFock H) (k : ℕ) :
    secondQuantContraction (c • ContinuousLinearMap.id ℂ H) hc Ψ k = (c ^ k) • Ψ k := by
  rw [secondQuantContraction_apply,
    show symMap k (c • ContinuousLinearMap.id ℂ H) =
      (c ^ k) • ContinuousLinearMap.id ℂ (SymSector H k) from
      ext_symSector_clm fun f ↦ by simp [symPow_smul],
    smul_apply, ContinuousLinearMap.id_apply]

private lemma secondQuantContraction_smul_id_basis (n : ℕ) {c : ℂ}
    (hc : ‖c • ContinuousLinearMap.id ℂ (ESp n)‖ ≤ 1) (p : FockIdx n) :
    secondQuantContraction (c • ContinuousLinearMap.id ℂ (ESp n)) hc (fockBasis n p) =
      (c ^ p.1) • fockBasis n p := by
  ext m; rw [secondQuantContraction_smul_id_apply, lp.coeFn_smul, Pi.smul_apply, fockBasis_apply]
  rcases eq_or_ne m p.1 with rfl | hne
  · rfl
  · simp [sectorIncl_apply_of_ne hne]

private lemma summable_fockIdx_pow (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : FockIdx n ↦ r ^ p.1) := by
  refine (summable_sigma_of_nonneg (fun _ ↦ pow_nonneg hr0 _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have hdom : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ n * r ^ k) := by
    by_cases hr_zero : r = 0
    · subst hr_zero; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [zero_pow (Finset.notMem_singleton.mp hk)]
    · exact (((summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ n * r ^ m) 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one n (by rwa [Real.norm_of_nonneg hr0]))).mul_left
        r⁻¹).congr fun k ↦ by rw [pow_succ']; field_simp [hr_zero]
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ pow_nonneg hr0 _) (fun k ↦ ?_) hdom
  rw [tsum_fintype]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (finrank_symSector_le n k).trans (multichoose_le_pow n k)) (pow_nonneg hr0 k)

private lemma isPos_secondQuant_real {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : ℝ} (hnorm : ‖(s : ℂ) • ContinuousLinearMap.id ℂ H‖ ≤ 1) (hs0 : 0 ≤ s) :
    (secondQuantContraction ((s : ℂ) • ContinuousLinearMap.id ℂ H) hnorm).IsPositive := by
  let S := secondQuantContraction ((s : ℂ) • ContinuousLinearMap.id ℂ H) hnorm
  refine isPos_iff.mpr ⟨fun Ψ Φ ↦ ?_, fun Ψ ↦ ?_⟩
  · rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun k ↦ by
      change ⟪(S Ψ) k, Φ k⟫_ℂ = ⟪Ψ k, (S Φ) k⟫_ℂ
      rw [secondQuantContraction_smul_id_apply, secondQuantContraction_smul_id_apply,
        inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal]
  · rw [lp.inner_eq_tsum]; change 0 ≤ Complex.reCLM (∑' k : ℕ, ⟪Ψ k, (S Ψ) k⟫_ℂ)
    rw [Complex.reCLM.map_tsum (lp.summable_inner Ψ (S Ψ))]
    refine tsum_nonneg fun k ↦ ?_
    have hterm : ⟪Ψ k, (S Ψ) k⟫_ℂ = ((s ^ k * ‖Ψ k‖ ^ 2 : ℝ) : ℂ) := by
      rw [secondQuantContraction_smul_id_apply, inner_smul_right, inner_self_ofReal]
      push_cast; rfl
    rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]; positivity

/-- For `0 ≤ r < 1`, the contraction second quantization
`secondQuantContraction ((r : ℂ) • id) _` on `SymFock (EuclideanSpace ℂ (Fin n))` is positive and
belongs to the trace-class ideal. -/
theorem mem_traceClass_secondQuantContraction_smul (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (secondQuantContraction ((r : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hr0).trans
            (by simpa using hr1.le))).IsPositive ∧
    secondQuantContraction ((r : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hr0).trans
            (by simpa using hr1.le)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymFock (EuclideanSpace ℂ (Fin n)))
        (SymFock (EuclideanSpace ℂ (Fin n)))).finiteSubmodule := by
  have hnorm_r := norm_smul_id_le_one (H := ESp n) hr0 hr1.le
  refine ⟨isPos_secondQuant_real hnorm_r hr0, ?_⟩
  have hsr0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hnorm_sr := norm_smul_id_le_one (H := ESp n) hsr0 (Real.sqrt_le_one.mpr hr1.le)
  let S := secondQuantContraction ((Real.sqrt r : ℂ) • ContinuousLinearMap.id ℂ (ESp n)) hnorm_sr
  have hS_adj : S.adjoint = S := (isPos_secondQuant_real hnorm_sr hsr0).isSelfAdjoint
  have hSS : S.adjoint ∘L S =
      secondQuantContraction ((r : ℂ) • ContinuousLinearMap.id ℂ (ESp n)) hnorm_r := by
    rw [hS_adj]; ext Ψ k
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, secondQuantContraction_smul_id_apply,
      secondQuantContraction_smul_id_apply, secondQuantContraction_smul_id_apply, smul_smul,
      ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hr0]
  have hS_hs : S.IsHilbertSchmidt := by
    rw [S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top (fockBasis n),
      S.hilbertSchmidtEnergy_ne_top_iff_summable (fockBasis n)]
    refine (summable_fockIdx_pow n hr0 hr1).congr fun p ↦ ?_
    rw [secondQuantContraction_smul_id_basis, norm_smul, (fockBasis n).orthonormal.1 p,
      mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsr0, ← pow_mul, mul_comm p.1 2,
      pow_mul, Real.sq_sqrt hr0]
  exact hSS ▸ hS_hs.adjoint.comp_mem_traceClass hS_hs

private lemma integrable_weylOp_neg_smul (n : ℕ) {φ : ESp n → ℂ} (hφ : Continuous φ)
    {α C : ℝ} (hα : 0 < α) (hφ_le : ∀ z, ‖φ z‖ ≤ C * Real.exp (-α * ‖z‖ ^ 2)) (Φ : Fock n) :
    Integrable (fun z : ESp n ↦ φ z • weylOp (-z) Φ) volume := by
  refine (integrable_exp_neg_mul_norm_sq_add n hα 0 (C * ‖Φ‖)).mono'
    (hφ.smul ((continuous_weylOp_apply Φ).comp continuous_neg)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map, zero_mul, add_zero]
  exact (mul_le_mul_of_nonneg_right (hφ_le z) (norm_nonneg Φ)).trans_eq (by ring)

private def weylIntegralCLM (n : ℕ) {φ : ESp n → ℂ} (hφ : Continuous φ) {α C : ℝ}
    (hα : 0 < α) (hφ_le : ∀ z, ‖φ z‖ ≤ C * Real.exp (-α * ‖z‖ ^ 2)) : Fock n →L[ℂ] Fock n :=
  let M := (1 / Real.pi ^ n) * ∫ z : ESp n, C * Real.exp (-α * ‖z‖ ^ 2 + 0 * ‖z‖)
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ (1 / (Real.pi : ℂ) ^ n) • ∫ z : ESp n, φ z • weylOp (-z) Φ
      map_add' := fun Φ₁ Φ₂ ↦ by
        simp_rw [map_add, smul_add]
        rw [integral_add (integrable_weylOp_neg_smul n hφ hα hφ_le Φ₁)
          (integrable_weylOp_neg_smul n hφ hα hφ_le Φ₂), smul_add]
      map_smul' := fun c Φ ↦ by
        have hsm : (fun z : ESp n ↦ φ z • weylOp (-z) (c • Φ)) =
            fun z ↦ c • (φ z • weylOp (-z) Φ) := funext fun z ↦ by rw [map_smul, smul_comm]
        rw [hsm, integral_smul, smul_comm, RingHom.id_apply] }
    |M| fun Φ ↦ by
      have hnorm : ‖∫ z : ESp n, φ z • weylOp (-z) Φ‖ ≤
          (∫ z : ESp n, C * Real.exp (-α * ‖z‖ ^ 2 + 0 * ‖z‖)) * ‖Φ‖ := by
        rw [← integral_mul_const]
        refine (norm_integral_le_integral_norm _).trans (integral_mono
          (integrable_weylOp_neg_smul n hφ hα hφ_le Φ).norm
          ((integrable_exp_neg_mul_norm_sq_add n hα 0 C).mul_const ‖Φ‖) fun z ↦ ?_)
        rw [norm_smul, LinearIsometryEquiv.norm_map, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (hφ_le z) (norm_nonneg Φ)
      change ‖(1 / (Real.pi : ℂ) ^ n) • ∫ z : ESp n, φ z • weylOp (-z) Φ‖ ≤ |M| * ‖Φ‖
      rw [norm_smul, norm_div, norm_one, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans
        ((by dsimp [M]; ring : _ = M * ‖Φ‖).trans_le
          (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg Φ)))

private lemma inner_weylIntegralCLM {n : ℕ} {φ : ESp n → ℂ} (hφ : Continuous φ) {α C : ℝ}
    (hα : 0 < α) (hφ_le : ∀ z, ‖φ z‖ ≤ C * Real.exp (-α * ‖z‖ ^ 2)) (X Y : Fock n) :
    ⟪X, weylIntegralCLM n hφ hα hφ_le Y⟫_ℂ =
      (1 / (Real.pi : ℂ) ^ n) * ∫ z : ESp n, φ z * ⟪X, weylOp (-z) Y⟫_ℂ := by
  change ⟪X, (1 / (Real.pi : ℂ) ^ n) • ∫ z, φ z • weylOp (-z) Y⟫_ℂ = _
  rw [inner_smul_right, ← integral_inner (integrable_weylOp_neg_smul n hφ hα hφ_le Y) X]
  exact congrArg ((1 / (Real.pi : ℂ) ^ n) * ·)
    (integral_congr_ae (ae_of_all _ fun z ↦ by change ⟪X, φ z • weylOp (-z) Y⟫_ℂ = _
                                               rw [inner_smul_right]))

/-- **Gaussian Strong Weyl Integral for Contraction Second Quantization**: for `0 ≤ r < 1`,
`secondQuantContraction ((r : ℂ) • id) _ Ψ` equals the Gaussian-weighted strong integral of
`weylOp (-z) Ψ` over `EuclideanSpace ℂ (Fin n)`. -/
theorem strongIntegral_gaussian_weylOp_eq_secondQuantContraction (n : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ((1 / (Real.pi ^ n * (1 - r) ^ n) : ℝ) : ℂ) •
        (∫ z : EuclideanSpace ℂ (Fin n),
          (Real.exp (-((1 + r) / (2 * (1 - r))) * ‖z‖ ^ 2) : ℂ) • weylOp (-z) Ψ) =
      secondQuantContraction ((r : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))
        (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
            exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hr0).trans
              (by simpa using hr1.le)) Ψ := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let α : ℝ := (1 + r) / (2 * (1 - r)); have hα : 0 < α := by dsimp [α]; positivity
  let cR : ℝ := 1 / (1 - r) ^ n
  let φ : ESp n → ℂ := fun z ↦ (cR : ℂ) * (Real.exp (-α * ‖z‖ ^ 2) : ℂ)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_le : ∀ z, ‖φ z‖ ≤ cR * Real.exp (-α * ‖z‖ ^ 2) := fun z ↦ by
    dsimp [φ]; rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm_r := norm_smul_id_le_one (H := ESp n) hr0 hr1.le
  have hL_eq : weylIntegralCLM n hφ_cont hα hφ_le =
      secondQuantContraction ((r : ℂ) • ContinuousLinearMap.id ℂ (ESp n)) hnorm_r := by
    refine hom_ext_expVec fun v ↦ eq_of_forall_inner_expVec_right fun u ↦ ?_
    rw [← inner_conj_symm (weylIntegralCLM n hφ_cont hα hφ_le (expVec v)),
      ← inner_conj_symm (secondQuantContraction _ hnorm_r (expVec v))]
    congr 1; rw [inner_weylIntegralCLM]
    let β : ℝ := 1 / (1 - r); have hβ : 0 < β := one_div_pos.mpr h1mr
    let a : Fin n → ℂ := fun j ↦ -conj (u.ofLp j); let b : Fin n → ℂ := fun j ↦ v.ofLp j
    have h1mr_c : (1 - (r : ℂ)) ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr h1mr.ne'
    have hfun : (fun z : ESp n ↦ φ z * ⟪expVec u, weylOp (-z) (expVec v)⟫_ℂ) =
        fun z ↦ (cR : ℂ) * Complex.exp (-(β : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
          (∑ j : Fin n, (a j * z.ofLp j + b j * conj (z.ofLp j))) + ⟪u, v⟫_ℂ) := funext fun z ↦ by
      dsimp only [φ]
      rw [weylOp_expVec, inner_smul_right, inner_expVec, norm_neg, inner_neg_left, sub_neg_eq_add,
        show v + -z = v - z from (sub_eq_add_neg v z).symm, inner_sub_right, Complex.ofReal_exp,
        mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      have hαβ : ((-α * ‖z‖ ^ 2 : ℝ) : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) / 2 =
          -(β : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by dsimp [α, β]; push_cast; field_simp [h1mr_c]; ring
      have hlin : ⟪z, v⟫_ℂ - ⟪u, z⟫_ℂ = ∑ j : Fin n, (a j * z.ofLp j + b j * conj (z.ofLp j)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, a, b, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linear_combination hαβ + hlin
    rw [hfun, integral_const_mul, integral_euclidComplex_gaussian_linear n hβ a b ⟪u, v⟫_ℂ,
      secondQuantContraction_expVec, inner_expVec, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hpre : (1 / (Real.pi : ℂ) ^ n) * ((cR : ℂ) * (((Real.pi / β) ^ n : ℝ) : ℂ)) = 1 := by
      dsimp [cR, β]; push_cast
      rw [show (Real.pi : ℂ) / (1 / (1 - (r : ℂ))) = (Real.pi : ℂ) * (1 - (r : ℂ)) by
        field_simp [hpi, h1mr_c], mul_pow]
      field_simp [pow_ne_zero n hpi, pow_ne_zero n h1mr_c]
    rw [← mul_assoc (cR : ℂ), ← mul_assoc (1 / (Real.pi : ℂ) ^ n), hpre, one_mul]
    congr 1
    have hsum_ab : ∑ j : Fin n, a j * b j = -⟪u, v⟫_ℂ := by
      simp only [a, b, PiLp.inner_apply, RCLike.inner_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_ab]; dsimp [β]; push_cast; field_simp [h1mr_c]; ring
  have happ := DFunLike.congr_fun hL_eq Ψ
  change ((1 / (Real.pi : ℂ) ^ n) • ∫ z, φ z • weylOp (-z) Ψ) = _ at happ
  have hrew : (fun z : ESp n ↦ φ z • weylOp (-z) Ψ) =
      fun z ↦ (cR : ℂ) • ((Real.exp (-α * ‖z‖ ^ 2) : ℂ) • weylOp (-z) Ψ) :=
    funext fun z ↦ by dsimp [φ]; rw [← smul_smul]; rfl
  rw [hrew, integral_smul, smul_smul] at happ
  have hcoef : (1 / (Real.pi : ℂ) ^ n) * (cR : ℂ) =
      ((1 / (Real.pi ^ n * (1 - r) ^ n) : ℝ) : ℂ) := by dsimp [cR]; push_cast; ring
  rwa [hcoef] at happ

end SymmetricFock

end
