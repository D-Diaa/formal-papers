/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.ContractionTrace
public import PaperLib.Analysis.SymmetricFock.SegalBargmann
public import PaperLib.Analysis.SymmetricFock.WeylInversion

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Quantum Bochner Theorem on Finite-Mode Bosonic Fock Spaces

Quantum Bochner functions on complex inner product spaces and the
Hudson–Parthasarathy–Cushen–Hudson quantum Bochner theorem identifying quantum Bochner functions
on `EuclideanSpace ℂ (Fin n)` with quantum characteristic functions of unique normal quantum
states on `SymFock (EuclideanSpace ℂ (Fin n))`.

## Main declarations

* `SymmetricFock.IsQuantumBochner`, `SymmetricFock.isQuantumBochner_def`,
  `SymmetricFock.isQuantumBochner_iff`
* `SymmetricFock.quantum_bochner`,
  `SymmetricFock.existsUnique_isQuantumState_quantumCharFun_eq`
* `SymmetricFock.convex_setOf_isQuantumBochner`, `SymmetricFock.isQuantumBochner_vacuum`,
  `SymmetricFock.not_isQuantumBochner_const_two`
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Set Submodule TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Topology Matrix

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private abbrev ESp (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev Fock (n : ℕ) := SymFock (ESp n)

private abbrev TC (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule

private lemma mem_tc {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : K →L[ℂ] K} : T ∈ TC K ↔ T.nuclearENorm < ∞ := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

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

/-! ### 1. Quantum Bochner Functions on Arbitrary Complex Hilbert Spaces -/

section ArbitraryHilbert
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A function `f : H → ℂ` on a complex inner product space is a **quantum Bochner function** if
`f` is continuous, normalized by `f 0 = 1`, and has positive semidefinite twisted Weyl kernel
`weylKernel f`. -/
def IsQuantumBochner (f : H → ℂ) : Prop :=
  Continuous f ∧ f 0 = 1 ∧ Matrix.PosSemidef (weylKernel f)

/-- Unfolding lemma for `SymmetricFock.IsQuantumBochner`. -/
theorem isQuantumBochner_def (f : H → ℂ) :
    IsQuantumBochner f = (Continuous f ∧ f 0 = 1 ∧ Matrix.PosSemidef (weylKernel f)) := by
  unfold IsQuantumBochner; rfl

@[simp, grind =]
theorem isQuantumBochner_iff (f : H → ℂ) :
    IsQuantumBochner f ↔ Continuous f ∧ f 0 = 1 ∧ Matrix.PosSemidef (weylKernel f) := by
  unfold IsQuantumBochner; exact Iff.rfl

private lemma isQuantumBochner_of_state {ρ : SymFock H →L[ℂ] SymFock H}
    (hρ : ρ.IsQuantumState) : IsQuantumBochner (quantumCharFun ρ) :=
  ⟨continuous_quantumCharFun hρ.mem_traceClass, (quantumCharFun_zero ρ).trans hρ.operatorTrace,
    posSemidef_weylKernel_quantumCharFun hρ.isPositive hρ.mem_traceClass⟩

private lemma posSemidef_sum {α β : Type*} {M : Matrix α α ℂ} (hM : M.PosSemidef)
    (S : Finset β) (p : β → α) (w : β → ℂ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, conj (w i) * M (p i) (p j) * w j := by
  have h := (hM.submatrix fun i : S ↦ p i.1).dotProduct_mulVec_nonneg fun i : S ↦ w i.1
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, RCLike.star_def,
    Finset.mul_sum, Finset.univ_eq_attach] at h
  rw [Finset.sum_attach (f := fun i ↦ ∑ j ∈ S.attach, conj (w i) * (M (p i) (p j.1) * w j.1))]
    at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finset.sum_attach (f := fun j ↦ conj (w i) * (M (p i) (p j) * w j))]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma bochner_neg_and_norm {f : H → ℂ} (hf : IsQuantumBochner f) :
    (∀ z, f (-z) = conj (f z)) ∧ ∀ z, ‖f z‖ ≤ 1 := by
  have hneg : ∀ z, f (-z) = conj (f z) := fun z ↦ by
    simpa [weylKernel_def] using congrArg (starRingEnd ℂ) (hf.2.2.1.apply 0 z)
  refine ⟨hneg, fun z ↦ ?_⟩
  have hq := (Complex.nonneg_iff.mp (posSemidef_sum hf.2.2 (Finset.univ : Finset Bool)
    (fun b ↦ if b then z else 0) (fun b ↦ if b then -conj (f z) else 1))).1
  have him : (⟪z, z⟫_ℂ).im = 0 := by rw [inner_self_ofReal z, Complex.ofReal_im]
  simp only [Fintype.sum_bool, ↓reduceIte, weylKernel_def, Bool.false_eq_true, sub_zero,
    zero_sub, inner_zero_left, inner_zero_right, Complex.zero_im, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, map_neg, starRingEnd_self_apply, map_one, one_mul, sub_self,
    neg_zero, hf.2.1, hneg z, him] at hq
  have hre : (-f z * -conj (f z) + -f z * conj (f z) + (f z * -conj (f z) + 1)).re =
      1 - ‖f z‖ ^ 2 := by
    rw [show -f z * -conj (f z) + -f z * conj (f z) + (f z * -conj (f z) + 1) =
      -(f z * conj (f z)) + 1 by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re]; ring
  nlinarith [norm_nonneg (f z), hq, hre]

/-- The set of quantum Bochner functions on `H` is convex over `ℝ`. -/
theorem convex_setOf_isQuantumBochner : Convex ℝ {f : H → ℂ | IsQuantumBochner f} := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  refine ⟨(hf₁.1.const_smul a).add (hf₂.1.const_smul b),
    by simp [hf₁.2.1, hf₂.2.1, ← Complex.ofReal_add, hab], ?_⟩
  have hw : weylKernel (a • f₁ + b • f₂) =
      (a : ℂ) • weylKernel f₁ + (b : ℂ) • weylKernel f₂ := by
    ext z₁ z₂; simp only [weylKernel_def, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; ring
  exact hw ▸ (hf₁.2.2.smul (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)).add
    (hf₂.2.2.smul (Complex.nonneg_iff.mpr ⟨hb, rfl⟩))

/-- The vacuum Gaussian `z ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2)` is a quantum Bochner function
on every complex inner product space `H`. -/
theorem isQuantumBochner_vacuum :
    IsQuantumBochner (fun z : H ↦ Complex.exp (-(((‖z‖ ^ 2 : ℝ) : ℂ) / 2))) := by
  have hq : quantumCharFun (rankOne ℂ (vacuum : SymFock H) vacuum) =
      fun z : H ↦ Complex.exp (-(((‖z‖ ^ 2 : ℝ) : ℂ) / 2)) := funext fun z ↦ by
    rw [quantumCharFun_rankOne, weylOp_vacuum, ← expVec_zero_vec, inner_smul_right, inner_expVec,
      inner_zero_left, Complex.exp_zero, mul_one]
  exact hq ▸ isQuantumBochner_of_state (ContinuousLinearMap.isQuantumState_rankOne norm_vacuum)

/-- Non-normalized constant functions such as `z ↦ 2` are not quantum Bochner functions. -/
theorem not_isQuantumBochner_const_two : ¬ IsQuantumBochner (fun _ : H ↦ (2 : ℂ)) := fun h ↦ by
  have := h.2.1; norm_num at this

end ArbitraryHilbert

/-! ### 2. Private Fock Basis and Weyl Integral Helpers -/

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

/-! ### 3. Quantum Bochner Theorem on Finite-Mode Symmetric Fock Spaces -/

section QuantumBochnerTheorem

private lemma mem_traceClass_of_isPos_bdd_diag {K ι : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K} (hT : T.IsPositive)
    (b : HilbertBasis ι ℂ K) {M : ℝ}
    (hM : ∀ s : Finset ι, ∑ i ∈ s, (⟪b i, T (b i)⟫_ℂ).re ≤ M) : T ∈ TC K := by
  classical
  rw [mem_tc]
  refine lt_of_le_of_lt (b := ENNReal.ofReal M) ?_ ENNReal.ofReal_lt_top
  rw [T.nuclearENorm_eq_iSup_kyFanGauge]; refine iSup_le fun _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (hT.kyFanGauge_le_iff.mpr fun m _ v hv ↦ ?_)
  let p : Finset ι → Fin m → K := fun s j ↦ ∑ i ∈ s, ⟪b i, v j⟫_ℂ • b i
  have hp_lim : ∀ j : Fin m, Tendsto (fun s : Finset ι ↦ p s j) atTop (𝓝 (v j)) := fun j ↦ by
    have hs := b.hasSum_repr (v j); simp only [b.repr_apply_apply] at hs; exact hs
  refine le_of_tendsto' (tendsto_finsetSum _ fun j _ ↦
    Complex.continuous_re.continuousAt.tendsto.comp
      ((hp_lim j).inner ((T.continuous.tendsto _).comp (hp_lim j)))) fun s ↦ ?_
  let U : Submodule ℂ K := Submodule.span ℂ (b '' (s : Set ι))
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image b)
  obtain ⟨r, u, hC_eq⟩ :=
    ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp (hT.orthogonalProjectionOnto_comp U)
  have hU_exp : ∀ w ∈ U, w = ∑ i ∈ s, ⟪b i, w⟫_ℂ • b i := fun w hw ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by
        simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib, ← hx, ← hy])
      (fun _ _ _ hx ↦ by simp_rw [inner_smul_right, mul_smul, ← Finset.smul_sum, ← hx]) hw
    rintro _ ⟨i₀, hi₀, rfl⟩
    have hterm : ∀ i ∈ s, ⟪b i, b i₀⟫_ℂ • b i = if i = i₀ then b i₀ else 0 := fun i _ ↦ by
      rw [orthonormal_iff_ite.mp b.orthonormal i i₀]; split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    exact (ite_eq_left (Finset.mem_coe.mp hi₀)).symm
  have hC_quad : ∀ y : U, (⟪(y : K), T (y : K)⟫_ℂ).re = ∑ l : Fin r, ‖⟪u l, y⟫_ℂ‖ ^ 2 := fun y ↦ by
    have hcomp : ⟪(y : K), T (y : K)⟫_ℂ =
        ⟪y, (U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL) y⟫_ℂ := by
      rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, Submodule.subtypeL_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [hcomp, hC_eq, sum_apply, inner_sum]
    have h2 : ∀ l : Fin r, ⟪y, rankOne ℂ (u l) (u l) y⟫_ℂ = ((‖⟪u l, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      fun l ↦ by rw [rankOne_apply, inner_smul_right, ← inner_conj_symm y (u l), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    simp_rw [h2, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hp_mem : ∀ j : Fin m, p s j ∈ U := fun j ↦
    sum_mem fun i hi ↦ smul_mem U _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hp_in : ∀ (l : Fin r) (j : Fin m), ⟪u l, (⟨p s j, hp_mem j⟩ : U)⟫_ℂ = ⟪(u l : K), v j⟫_ℂ :=
    fun l j ↦ by
      change ⟪(u l : K), ∑ i ∈ s, ⟪b i, v j⟫_ℂ • b i⟫_ℂ = _
      conv_rhs => rw [hU_exp (u l : K) (u l).2]
      rw [inner_sum, sum_inner]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
  have hu_norm : ∀ l : Fin r, ‖(u l : K)‖ ^ 2 = ∑ i ∈ s, ‖⟪(u l : K), b i⟫_ℂ‖ ^ 2 := fun l ↦ by
    have hc : ((‖(u l : K)‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ((‖⟪(u l : K), b i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_ofReal (u l : K)]; nth_rw 1 [hU_exp (u l : K) (u l).2]; rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_left, Complex.conj_mul', norm_inner_symm]; push_cast; rfl
    exact_mod_cast hc
  calc ∑ j : Fin m, (⟪p s j, T (p s j)⟫_ℂ).re
      = ∑ j : Fin m, ∑ l : Fin r, ‖⟪(u l : K), v j⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simpa [hp_in] using hC_quad ⟨p s j, hp_mem j⟩
    _ = ∑ l : Fin r, ∑ j : Fin m, ‖⟪v j, (u l : K)⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [norm_inner_symm]
    _ ≤ ∑ l : Fin r, ‖(u l : K)‖ ^ 2 := Finset.sum_le_sum fun l _ ↦ hv.sum_inner_products_le _
    _ = ∑ i ∈ s, ∑ l : Fin r, ‖⟪(u l : K), b i⟫_ℂ‖ ^ 2 := by simp_rw [hu_norm]; rw [Finset.sum_comm]
    _ = ∑ i ∈ s, (⟪b i, T (b i)⟫_ℂ).re := Finset.sum_congr rfl fun i hi ↦
        (hC_quad ⟨b i, Submodule.subset_span ⟨i, hi, rfl⟩⟩).symm
    _ ≤ M := hM s

private lemma continuous_coherentState_fin (n : ℕ) : Continuous (coherentState (H := ESp n)) := by
  rw [funext coherentState_def]; have := continuous_expVec (H := ESp n); fun_prop

private lemma exists_tendsto_expVec_span (n : ℕ) (Z : Fock n) :
    ∃ u : ℕ → Fock n, (∀ m, u m ∈ Submodule.span ℂ (Set.range (expVec (H := ESp n)))) ∧
      Tendsto u atTop (𝓝 Z) :=
  mem_closure_iff_seq_limit.mp (dense_span_range_expVec Z)

private lemma integral_inner_coherentState_span (n : ℕ) {Φ Ψ : Fock n}
    (hΦ : Φ ∈ Submodule.span ℂ (Set.range (expVec (H := ESp n))))
    (hΨ : Ψ ∈ Submodule.span ℂ (Set.range (expVec (H := ESp n)))) :
    Integrable (fun v : ESp n ↦ ⟪Φ, coherentState v⟫_ℂ * ⟪coherentState v, Ψ⟫_ℂ) volume ∧
      (1 / (Real.pi : ℂ) ^ n) *
        (∫ v : ESp n, ⟪Φ, coherentState v⟫_ℂ * ⟪coherentState v, Ψ⟫_ℂ) = ⟪Φ, Ψ⟫_ℂ := by
  have hexp : ∀ f g : ESp n,
      Integrable (fun v ↦ ⟪expVec f, coherentState v⟫_ℂ * ⟪coherentState v, expVec g⟫_ℂ) volume ∧
        (1 / (Real.pi : ℂ) ^ n) *
          (∫ v, ⟪expVec f, coherentState v⟫_ℂ * ⟪coherentState v, expVec g⟫_ℂ) =
          ⟪expVec f, expVec g⟫_ℂ := fun f g ↦ by
    let a : Fin n → ℂ := fun j ↦ conj (f.ofLp j); let b : Fin n → ℂ := fun j ↦ g.ofLp j
    have hfun : (fun v : ESp n ↦ ⟪expVec f, coherentState v⟫_ℂ * ⟪coherentState v, expVec g⟫_ℂ) =
        fun v ↦ Complex.exp (-((1 : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
          (∑ j : Fin n, (a j * v.ofLp j + b j * conj (v.ofLp j))) + 0) := funext fun v ↦ by
      rw [coherentState_def, inner_smul_right, inner_smul_left, inner_expVec, inner_expVec,
        ← Complex.exp_conj, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, mul_mul_mul_comm,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlin : ⟪f, v⟫_ℂ + ⟪v, g⟫_ℂ =
          ∑ j : Fin n, (conj (f.ofLp j) * v.ofLp j + g.ofLp j * conj (v.ofLp j)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Complex.ofReal_one]; linear_combination hlin
    refine ⟨(integrable_exp_neg_mul_norm_sq_add n zero_lt_one (‖f‖ + ‖g‖) 1).mono'
      (((continuous_const.inner (continuous_coherentState_fin n)).mul
        ((continuous_coherentState_fin n).inner continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_), ?_⟩
    · rw [congrFun hfun v, Complex.norm_exp, one_mul]; refine Real.exp_le_exp.mpr ?_
      have hlin : (∑ j : Fin n, (a j * v.ofLp j + b j * conj (v.ofLp j))) =
          ⟪f, v⟫_ℂ + ⟪v, g⟫_ℂ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, a, b, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin, add_zero]; simp only [Complex.add_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_one_mul]
      linarith [(Complex.re_le_norm ⟪f, v⟫_ℂ).trans (norm_inner_le_norm f v),
        (Complex.re_le_norm ⟪v, g⟫_ℂ).trans (norm_inner_le_norm v g)]
    · rw [hfun, integral_euclidComplex_gaussian_linear n zero_lt_one a b 0, div_one,
        Complex.ofReal_pow]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hab : (∑ j : Fin n, a j * b j) / ((1 : ℝ) : ℂ) + 0 = ⟪f, g⟫_ℂ := by
        simp only [Complex.ofReal_one, div_one, add_zero, a, b, PiLp.inner_apply,
          RCLike.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hab, inner_expVec]; field_simp [hpi]
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hΦ
  · rintro _ ⟨f, rfl⟩
    refine Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact hexp f g) (by simp) ?_ ?_ hΨ
    · intro x y _ _ hx hy; simp_rw [inner_add_right, mul_add]
      exact ⟨hx.1.add hy.1, by rw [integral_add hx.1 hy.1, mul_add, hx.2, hy.2]⟩
    · intro c x _ hx
      have hsm : (fun v ↦ ⟪expVec f, coherentState v⟫_ℂ * ⟪coherentState v, c • x⟫_ℂ) =
          fun v ↦ c * (⟪expVec f, coherentState v⟫_ℂ * ⟪coherentState v, x⟫_ℂ) :=
        funext fun v ↦ by rw [inner_smul_right]; ring
      rw [hsm]; exact ⟨hx.1.const_mul c, by
        rw [integral_const_mul, ← mul_assoc, mul_comm _ c, mul_assoc, hx.2, inner_smul_right]⟩
  · intro x y _ _ hx hy; simp_rw [inner_add_left, add_mul]
    exact ⟨hx.1.add hy.1, by rw [integral_add hx.1 hy.1, mul_add, hx.2, hy.2]⟩
  · intro c x _ hx
    have hsm : (fun v ↦ ⟪c • x, coherentState v⟫_ℂ * ⟪coherentState v, Ψ⟫_ℂ) =
        fun v ↦ conj c * (⟪x, coherentState v⟫_ℂ * ⟪coherentState v, Ψ⟫_ℂ) :=
      funext fun v ↦ by rw [inner_smul_left]; ring
    rw [hsm]; exact ⟨hx.1.const_mul _, by
      rw [integral_const_mul, ← mul_assoc, mul_comm _ (conj c), mul_assoc, hx.2, inner_smul_left]⟩

private lemma integrable_norm_sq_inner_coherentState (n : ℕ) (Ψ : Fock n) :
    Integrable (fun v : ESp n ↦ ‖⟪coherentState v, Ψ⟫_ℂ‖ ^ 2) volume ∧
      (∫ v : ESp n, ‖⟪coherentState v, Ψ⟫_ℂ‖ ^ 2) ≤ Real.pi ^ n * ‖Ψ‖ ^ 2 := by
  let S := Submodule.span ℂ (Set.range (expVec (H := ESp n)))
  have hS_eq : ∀ Φ ∈ S, Integrable (fun v ↦ ‖⟪coherentState v, Φ⟫_ℂ‖ ^ 2) volume ∧
      (∫ v, ‖⟪coherentState v, Φ⟫_ℂ‖ ^ 2) = Real.pi ^ n * ‖Φ‖ ^ 2 := fun Φ hΦ ↦ by
    obtain ⟨hint, hval⟩ := integral_inner_coherentState_span n hΦ hΦ
    have hre : (fun v ↦ Complex.reCLM (⟪Φ, coherentState v⟫_ℂ * ⟪coherentState v, Φ⟫_ℂ)) =
        fun v ↦ ‖⟪coherentState v, Φ⟫_ℂ‖ ^ 2 := funext fun v ↦ by
      rw [Complex.reCLM_apply, ← inner_conj_symm Φ (coherentState v), Complex.conj_mul']; norm_cast
    refine ⟨hre ▸ Complex.reCLM.integrable_comp hint, ?_⟩
    have hc := Complex.reCLM.integral_comp_comm hint; rw [hre, Complex.reCLM_apply] at hc
    have hpi : (Real.pi : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hval' : (∫ v, ⟪Φ, coherentState v⟫_ℂ * ⟪coherentState v, Φ⟫_ℂ) =
        ((Real.pi ^ n * ‖Φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← inner_self_ofReal Φ, ← hval]; field_simp [hpi]
    rw [hc, hval', Complex.ofReal_re]
  obtain ⟨uSeq, huS, hu_lim⟩ := exists_tendsto_expVec_span n Ψ
  have hmeas : Measurable (fun v ↦ ‖⟪coherentState v, Ψ⟫_ℂ‖ ^ 2) :=
    (((continuous_coherentState_fin n).inner continuous_const).norm.pow 2).measurable
  have hlint : (∫⁻ v, ENNReal.ofReal (‖⟪coherentState v, Ψ⟫_ℂ‖ ^ 2)) ≤
      ENNReal.ofReal (Real.pi ^ n * ‖Ψ‖ ^ 2) := by
    have hpt : ∀ v, ENNReal.ofReal (‖⟪coherentState v, Ψ⟫_ℂ‖ ^ 2) =
        liminf (fun m ↦ ENNReal.ofReal (‖⟪coherentState v, uSeq m⟫_ℂ‖ ^ 2)) atTop := fun v ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds.inner hu_lim).norm.pow 2)).liminf_eq.symm
    simp_rw [hpt]
    calc _ ≤ liminf (fun m ↦ ∫⁻ v, ENNReal.ofReal (‖⟪coherentState v, uSeq m⟫_ℂ‖ ^ 2)) atTop :=
          lintegral_liminf_le fun m ↦ ENNReal.measurable_ofReal.comp
            (((continuous_coherentState_fin n).inner continuous_const).norm.pow 2).measurable
      _ = liminf (fun m ↦ ENNReal.ofReal (Real.pi ^ n * ‖uSeq m‖ ^ 2)) atTop := by
          congr 1; ext m
          rw [← ofReal_integral_eq_lintegral_ofReal (hS_eq _ (huS m)).1
            (ae_of_all _ fun _ ↦ sq_nonneg _), (hS_eq _ (huS m)).2]
      _ = ENNReal.ofReal (Real.pi ^ n * ‖Ψ‖ ^ 2) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_const_nhds.mul (hu_lim.norm.pow 2))).liminf_eq
  have hint : Integrable (fun v ↦ ‖⟪coherentState v, Ψ⟫_ℂ‖ ^ 2) volume :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

private lemma integral_inner_coherentState_mul (n : ℕ) (Φ Ψ : Fock n) :
    Integrable (fun v : ESp n ↦ ⟪Φ, coherentState v⟫_ℂ * ⟪coherentState v, Ψ⟫_ℂ) volume ∧
      (1 / (Real.pi : ℂ) ^ n) *
        (∫ v : ESp n, ⟪Φ, coherentState v⟫_ℂ * ⟪coherentState v, Ψ⟫_ℂ) = ⟪Φ, Ψ⟫_ℂ := by
  have hint_prod : ∀ X Y : Fock n,
      Integrable (fun v ↦ ⟪X, coherentState v⟫_ℂ * ⟪coherentState v, Y⟫_ℂ) volume := fun X Y ↦
    (((integrable_norm_sq_inner_coherentState n X).1.add
      (integrable_norm_sq_inner_coherentState n Y).1).div_const 2).mono'
      (((continuous_const.inner (continuous_coherentState_fin n)).mul
        ((continuous_coherentState_fin n).inner continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [norm_mul, norm_inner_symm X]
        change ‖⟪coherentState v, X⟫_ℂ‖ * ‖⟪coherentState v, Y⟫_ℂ‖ ≤
          (‖⟪coherentState v, X⟫_ℂ‖ ^ 2 + ‖⟪coherentState v, Y⟫_ℂ‖ ^ 2) / 2
        nlinarith [sq_nonneg (‖⟪coherentState v, X⟫_ℂ‖ - ‖⟪coherentState v, Y⟫_ℂ‖)])
  refine ⟨hint_prod Φ Ψ, ?_⟩
  let B : Fock n → Fock n → ℂ := fun X Y ↦
    (1 / (Real.pi : ℂ) ^ n) * ∫ v, ⟪X, coherentState v⟫_ℂ * ⟪coherentState v, Y⟫_ℂ
  have hB_le : ∀ X Y, ‖B X Y‖ ≤ ‖X‖ * ‖Y‖ := fun X Y ↦ by
    have hamgm : ∀ A B', ‖B A B'‖ ≤ (‖A‖ ^ 2 + ‖B'‖ ^ 2) / 2 := fun A B' ↦ by
      have hA := integrable_norm_sq_inner_coherentState n A
      have hB' := integrable_norm_sq_inner_coherentState n B'
      have hmono : (∫ v, ‖⟪A, coherentState v⟫_ℂ * ⟪coherentState v, B'⟫_ℂ‖) ≤
          ((∫ v, ‖⟪coherentState v, A⟫_ℂ‖ ^ 2) + ∫ v, ‖⟪coherentState v, B'⟫_ℂ‖ ^ 2) / 2 := by
        rw [← integral_add hA.1 hB'.1, ← integral_div]
        refine integral_mono (hint_prod A B').norm ((hA.1.add hB'.1).div_const 2) fun v ↦ ?_
        rw [norm_mul, norm_inner_symm A]
        nlinarith [sq_nonneg (‖⟪coherentState v, A⟫_ℂ‖ - ‖⟪coherentState v, B'⟫_ℂ‖)]
      dsimp [B]; rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      calc (1 / Real.pi ^ n) * ‖∫ v, ⟪A, coherentState v⟫_ℂ * ⟪coherentState v, B'⟫_ℂ‖
          ≤ (1 / Real.pi ^ n) * ((Real.pi ^ n * ‖A‖ ^ 2 + Real.pi ^ n * ‖B'‖ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
              (hmono.trans (by linarith [hA.2, hB'.2]))) (by positivity)
        _ = (‖A‖ ^ 2 + ‖B'‖ ^ 2) / 2 := by field_simp [(pow_pos Real.pi_pos n).ne']
    have hscale : ∀ t : ℝ, 0 < t →
        ‖B X Y‖ ≤ (t ^ 2 * ‖X‖ ^ 2 + t⁻¹ ^ 2 * ‖Y‖ ^ 2) / 2 := fun t ht ↦ by
      have heq : B X Y = B ((t : ℂ) • X) (((t⁻¹ : ℝ) : ℂ) • Y) := by
        dsimp [B]; congr 1; refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        change ⟪X, coherentState v⟫_ℂ * ⟪coherentState v, Y⟫_ℂ =
          ⟪(t : ℂ) • X, coherentState v⟫_ℂ * ⟪coherentState v, ((t⁻¹ : ℝ) : ℂ) • Y⟫_ℂ
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
      rw [heq]; refine (hamgm _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (inv_pos.mpr ht).le, mul_pow, mul_pow]
    by_cases hX0 : ‖X‖ = 0
    · rw [hX0, zero_mul]
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        (by simpa using (((tendsto_inv_atTop_nhds_zero_nat.comp
          (tendsto_add_atTop_nat 1)).pow 2).mul_const (‖Y‖ ^ 2)).div_const 2)
        fun k ↦ by simpa [hX0] using hscale ((k : ℝ) + 1) (by positivity)
    · by_cases hY0 : ‖Y‖ = 0
      · rw [hY0, mul_zero]
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds
          (by simpa using (((tendsto_inv_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1)).pow 2).mul_const (‖X‖ ^ 2)).div_const 2)
          fun k ↦ by simpa [hY0] using hscale (((k : ℝ) + 1)⁻¹) (by positivity)
      · have hXp : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)
        have hYp : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg Y) (Ne.symm hY0)
        refine (hscale (Real.sqrt (‖Y‖ / ‖X‖)) (by positivity)).trans_eq ?_
        rw [Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
        field_simp [hXp.ne', hYp.ne']; ring
  obtain ⟨u, huS, hu_lim⟩ := exists_tendsto_expVec_span n Φ
  obtain ⟨w, hwS, hw_lim⟩ := exists_tendsto_expVec_span n Ψ
  have hB_diff : ∀ m, B (u m) (w m) - B Φ Ψ = B (u m - Φ) Ψ + B (u m) (w m - Ψ) := fun m ↦ by
    dsimp [B]; rw [← mul_sub, ← mul_add, ← integral_sub (hint_prod (u m) (w m)) (hint_prod Φ Ψ),
      ← integral_add (hint_prod (u m - Φ) Ψ) (hint_prod (u m) (w m - Ψ))]
    congr 2; funext v; rw [inner_sub_left, inner_sub_right]; ring
  have hB_lim : Tendsto (fun m ↦ B (u m) (w m)) atTop (𝓝 (B Φ Ψ)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using
        ((hu_lim.sub_const Φ).norm.mul_const ‖Ψ‖).add (hu_lim.norm.mul (hw_lim.sub_const Ψ).norm)))
    rw [hB_diff m]; exact (norm_add_le _ _).trans (add_le_add (hB_le _ _) (hB_le _ _))
  exact tendsto_nhds_unique
    (hB_lim.congr fun m ↦ (integral_inner_coherentState_span n (huS m) (hwS m)).2)
    (hu_lim.inner hw_lim)

private lemma operatorTrace_eq_integral_coherentState (n : ℕ) {T : Fock n →L[ℂ] Fock n}
    (hT : T ∈ TC (Fock n)) :
    (1 / (Real.pi : ℂ) ^ n) * (∫ v : ESp n, ⟪coherentState v, T (coherentState v)⟫_ℂ) =
      T.operatorTrace := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, _, _, _⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  let b := fockBasis n
  let F : FockIdx n → ESp n → ℂ := fun p v ↦
    ⟪S₁.adjoint (b p), coherentState v⟫_ℂ * ⟪coherentState v, S₂.adjoint (b p)⟫_ℂ
  have hterm : ∀ v, ⟪coherentState v, (S₂.adjoint ∘L S₁) (coherentState v)⟫_ℂ =
      ∑' p : FockIdx n, F p v := fun v ↦ by
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, ← b.tsum_inner_mul_inner]
    exact tsum_congr fun p ↦ by
      dsimp [F]; rw [ContinuousLinearMap.adjoint_inner_left, mul_comm,
        ContinuousLinearMap.adjoint_inner_right]
  have htsum_ne : (∑' p : FockIdx n, ∫⁻ v, ‖F p v‖ₑ ∂volume) ≠ ∞ := by
    let w : FockIdx n → ℝ := fun p ↦
      (Real.pi ^ n / 2) * (‖S₁.adjoint (b p)‖ ^ 2 + ‖S₂.adjoint (b p)‖ ^ 2)
    have hw_sum : Summable w :=
      ((hS₁.adjoint.summable_norm_sq_apply b).add (hS₂.adjoint.summable_norm_sq_apply b)).mul_left _
    refine ne_of_lt (lt_of_le_of_lt (b := ∑' p, ENNReal.ofReal (w p)) (tsum_le_tsum fun p ↦ ?_)
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by dsimp [w]; positivity) hw_sum]
          exact ENNReal.ofReal_lt_top))
    have h1 := integrable_norm_sq_inner_coherentState n (S₁.adjoint (b p))
    have h2 := integrable_norm_sq_inner_coherentState n (S₂.adjoint (b p))
    calc (∫⁻ v, ‖F p v‖ₑ)
        ≤ ∫⁻ v, ENNReal.ofReal ((‖⟪coherentState v, S₁.adjoint (b p)⟫_ℂ‖ ^ 2 +
            ‖⟪coherentState v, S₂.adjoint (b p)⟫_ℂ‖ ^ 2) / 2) :=
          lintegral_mono fun v ↦ by
            rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
            dsimp [F]; rw [norm_mul, norm_inner_symm (S₁.adjoint (b p))]
            nlinarith [sq_nonneg
              (‖⟪coherentState v, S₁.adjoint (b p)⟫_ℂ‖ - ‖⟪coherentState v, S₂.adjoint (b p)⟫_ℂ‖)]
      _ = ENNReal.ofReal (∫ v, (‖⟪coherentState v, S₁.adjoint (b p)⟫_ℂ‖ ^ 2 +
            ‖⟪coherentState v, S₂.adjoint (b p)⟫_ℂ‖ ^ 2) / 2) :=
          (ofReal_integral_eq_lintegral_ofReal ((h1.1.add h2.1).div_const 2)
            (ae_of_all _ fun _ ↦
              div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two)).symm
      _ ≤ ENNReal.ofReal (w p) := ENNReal.ofReal_le_ofReal (by
          rw [integral_div, integral_add h1.1 h2.1]; dsimp [w]; linarith [h1.2, h2.2])
  simp_rw [hterm]
  rw [integral_tsum (fun p ↦ (integral_inner_coherentState_mul n _ _).1.aestronglyMeasurable)
      htsum_ne, ← tsum_mul_left, hS₂.adjoint.operatorTrace_comp_comm hS₁,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (hS₁.comp_mem_traceClass hS₂.adjoint) b]
  refine tsum_congr fun p ↦ ?_
  rw [(integral_inner_coherentState_mul n _ _).2, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.adjoint_inner_left]

private lemma quantumCharFun_secondQuant (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : ESp n) :
    quantumCharFun (secondQuantContraction ((r : ℂ) • ContinuousLinearMap.id ℂ (ESp n))
      (norm_smul_id_le_one hr0 hr1.le)) w =
      ((1 / (1 - r) ^ n : ℝ) : ℂ) * (Real.exp (-((1 + r) / (2 * (1 - r))) * ‖w‖ ^ 2) : ℂ) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let Γr := secondQuantContraction
    ((r : ℂ) • ContinuousLinearMap.id ℂ (ESp n)) (norm_smul_id_le_one hr0 hr1.le)
  have hΓ_fin : Γr.nuclearENorm < ∞ :=
    mem_tc.mp (mem_traceClass_secondQuantContraction_smul n hr0 hr1).2
  rw [quantumCharFun_def, ← operatorTrace_eq_integral_coherentState n
    (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hΓ_fin (weylCLM w))]
  let a : Fin n → ℂ := fun j ↦ -conj (w.ofLp j); let b : Fin n → ℂ := fun j ↦ (r : ℂ) * w.ofLp j
  let c : ℂ := -(((‖w‖ ^ 2 : ℝ) : ℂ) / 2)
  have hfun : (fun v : ESp n ↦ ⟪coherentState v, (Γr ∘L weylCLM w) (coherentState v)⟫_ℂ) =
      fun v ↦ Complex.exp (-((1 - r : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
        (∑ j : Fin n, (a j * v.ofLp j + b j * conj (v.ofLp j))) + c) := funext fun v ↦ by
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, weylCLM_apply, coherentState_def,
      map_smul, weylOp_expVec, map_smul, map_smul, secondQuantContraction_expVec, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_expVec, ← Complex.exp_conj, map_div₀, map_neg,
      Complex.conj_ofReal, map_ofNat, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_add_right, inner_self_ofReal, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlin : (r : ℂ) * ⟪v, w⟫_ℂ - ⟪w, v⟫_ℂ =
        ∑ j : Fin n, (a j * v.ofLp j + b j * conj (v.ofLp j)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, a, b, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [c]; push_cast; linear_combination hlin
  rw [hfun, integral_euclidComplex_gaussian_linear n h1mr a b c]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1mr_c : (1 - (r : ℂ)) ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr h1mr.ne'
  have hpre : (1 / (Real.pi : ℂ) ^ n) * (((Real.pi / (1 - r)) ^ n : ℝ) : ℂ) =
      ((1 / (1 - r) ^ n : ℝ) : ℂ) := by
    push_cast; rw [← one_div_pow, ← one_div_pow, ← mul_pow]; congr 1; field_simp [hpi, h1mr_c]
  rw [← mul_assoc, hpre, Complex.ofReal_exp]; congr 1
  have hab : ∑ j : Fin n, a j * b j = -(r : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_w : ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin n, conj (w.ofLp j) * w.ofLp j := by
      rw [← inner_self_ofReal w, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, mul_comm]
    rw [hnorm_w, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [a, b]; ring
  rw [hab, Complex.ofReal_sub, Complex.ofReal_one]; congr 1
  dsimp [c]; push_cast; field_simp [h1mr_c]; ring

private lemma operatorTrace_comp_weylIntegralCLM (n : ℕ) {A : Fock n →L[ℂ] Fock n}
    (hA : A ∈ TC (Fock n)) {φ : ESp n → ℂ} (hφ : Continuous φ) {α C : ℝ} (hα : 0 < α)
    (hφ_le : ∀ z, ‖φ z‖ ≤ C * Real.exp (-α * ‖z‖ ^ 2)) :
    (A ∘L weylIntegralCLM n hφ hα hφ_le).operatorTrace =
      (1 / (Real.pi : ℂ) ^ n) * ∫ z : ESp n, φ z * (A ∘L weylCLM (-z)).operatorTrace := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, _, _, _⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hA
  let b := fockBasis n; let L := weylIntegralCLM n hφ hα hφ_le
  have htr : ∀ B : Fock n →L[ℂ] Fock n, ((S₂.adjoint ∘L S₁) ∘L B).operatorTrace =
      ∑' p : FockIdx n, ⟪S₁.adjoint (b p), B (S₂.adjoint (b p))⟫_ℂ := fun B ↦ by
    rw [show (S₂.adjoint ∘L S₁) ∘L B = S₂.adjoint ∘L (S₁ ∘L B) from rfl,
      hS₂.adjoint.operatorTrace_comp_comm (hS₁.comp_right B),
      ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
        ((hS₁.comp_right B).comp_mem_traceClass hS₂.adjoint) b]
    exact tsum_congr fun p ↦ by
      change ⟪b p, S₁ (B (S₂.adjoint (b p)))⟫_ℂ = _; rw [← ContinuousLinearMap.adjoint_inner_left]
  let F : FockIdx n → ESp n → ℂ :=
    fun p z ↦ φ z * ⟪S₁.adjoint (b p), weylOp (-z) (S₂.adjoint (b p))⟫_ℂ
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) volume := fun p ↦
    (hφ.mul (continuous_const.inner
      ((continuous_weylOp_apply _).comp continuous_neg))).aestronglyMeasurable
  have htsum_ne : (∑' p : FockIdx n, ∫⁻ z, ‖F p z‖ₑ ∂volume) ≠ ∞ := by
    let w : FockIdx n → ℝ := fun p ↦ ‖S₁.adjoint (b p)‖ * ‖S₂.adjoint (b p)‖
    have hw_sum : Summable w := Summable.of_nonneg_of_le (fun _ ↦ by dsimp [w]; positivity)
      (fun p ↦ by dsimp [w]; nlinarith [sq_nonneg (‖S₁.adjoint (b p)‖ - ‖S₂.adjoint (b p)‖)])
      ((hS₁.adjoint.summable_norm_sq_apply b).add (hS₂.adjoint.summable_norm_sq_apply b))
    let G : ESp n → ℝ := fun z ↦ |C| * Real.exp (-α * ‖z‖ ^ 2 + 0 * ‖z‖)
    have hG_meas : Measurable (fun z ↦ ENNReal.ofReal (G z)) :=
      ENNReal.measurable_ofReal.comp (by dsimp [G]; fun_prop)
    have hG_fin : (∫⁻ z, ENNReal.ofReal (G z)) < ∞ :=
      (lintegral_mono fun z ↦ by rw [Real.eNorm_eq_ofReal (by dsimp [G]; positivity)]).trans_lt
        (integrable_exp_neg_mul_norm_sq_add n hα 0 |C|).hasFiniteIntegral
    have hw_fin : (∑' p, ENNReal.ofReal (w p)) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [w]; positivity) hw_sum]
      exact ENNReal.ofReal_lt_top
    refine ne_of_lt (lt_of_le_of_lt (b := (∑' p, ENNReal.ofReal (w p)) *
      ∫⁻ z, ENNReal.ofReal (G z)) ?_ (ENNReal.mul_lt_top hw_fin hG_fin))
    rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun p ↦ ?_
    rw [← lintegral_const_mul _ hG_meas]; refine lintegral_mono fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (by dsimp [w]; positivity), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [F, G, w]; rw [norm_mul, zero_mul, add_zero]
    have h1 : ‖φ z‖ ≤ |C| * Real.exp (-α * ‖z‖ ^ 2) :=
      (hφ_le z).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have h2 : ‖⟪S₁.adjoint (b p), weylOp (-z) (S₂.adjoint (b p))⟫_ℂ‖ ≤
        ‖S₁.adjoint (b p)‖ * ‖S₂.adjoint (b p)‖ :=
      (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have h_each : ∀ p : FockIdx n, ⟪S₁.adjoint (b p), L (S₂.adjoint (b p))⟫_ℂ =
      (1 / (Real.pi : ℂ) ^ n) * ∫ z : ESp n, F p z := fun p ↦
    inner_weylIntegralCLM hφ hα hφ_le (S₁.adjoint (b p)) (S₂.adjoint (b p))
  rw [htr L]; simp_rw [h_each, tsum_mul_left, ← integral_tsum hF_meas htsum_ne]
  congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [F]; rw [tsum_mul_left, htr (weylCLM (-z))]
  exact congrArg (φ z * ·) (tsum_congr fun p ↦ by rw [weylCLM_apply])

private def rSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

private lemma rSeq_nonneg (k : ℕ) : 0 ≤ rSeq k := by
  dsimp [rSeq]; rw [sub_nonneg]; exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma rSeq_lt_one (k : ℕ) : rSeq k < 1 := by
  dsimp [rSeq]; linarith [show 0 < 1 / ((k : ℝ) + 2) by positivity]

private lemma tendsto_rSeq : Tendsto rSeq atTop (𝓝 1) := by
  change Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))

private def gammaSeq (n k : ℕ) : Fock n →L[ℂ] Fock n :=
  secondQuantContraction ((rSeq k : ℂ) • ContinuousLinearMap.id ℂ (ESp n))
    (norm_smul_id_le_one (rSeq_nonneg k) (rSeq_lt_one k).le)

private lemma gammaSeq_mem_tc (n k : ℕ) : gammaSeq n k ∈ TC (Fock n) :=
  (mem_traceClass_secondQuantContraction_smul n (rSeq_nonneg k) (rSeq_lt_one k)).2

private def approxGauss (n k : ℕ) (u : ESp n) : ℝ :=
  (1 / (Real.pi ^ n * (1 - rSeq k) ^ n)) *
    Real.exp (-((1 + rSeq k) / (2 * (1 - rSeq k))) * ‖u‖ ^ 2)

private lemma approxGauss_nonneg (n k : ℕ) (u : ESp n) : 0 ≤ approxGauss n k u := by
  have := sub_pos.mpr (rSeq_lt_one k); dsimp [approxGauss]; positivity

private lemma approxGauss_int (n k : ℕ) (w : ESp n) :
    Integrable (fun z ↦ approxGauss n k (w - z)) volume ∧
      (∫ z, approxGauss n k (w - z)) = (2 / (1 + rSeq k)) ^ n := by
  have h1mr : 0 < 1 - rSeq k := sub_pos.mpr (rSeq_lt_one k)
  have hr0 := rSeq_nonneg k
  let α : ℝ := (1 + rSeq k) / (2 * (1 - rSeq k)); have hα : 0 < α := by dsimp [α]; positivity
  have hu_int : Integrable (approxGauss n k) volume :=
    (integrable_exp_neg_mul_norm_sq_add n hα 0 (1 / (Real.pi ^ n * (1 - rSeq k) ^ n))).congr
      (ae_of_all _ fun u ↦ by dsimp [approxGauss, α]; simp)
  refine ⟨hu_int.comp_sub_left w, ?_⟩
  rw [integral_sub_left_eq_self (approxGauss n k) volume w]
  refine Complex.ofReal_injective ?_
  change (Complex.ofRealCLM (∫ u, approxGauss n k u) : ℂ) = _
  rw [← Complex.ofRealCLM.integral_comp_comm hu_int]
  have hfn : (fun u ↦ Complex.ofRealCLM (approxGauss n k u)) = fun u ↦
      ((1 / (Real.pi ^ n * (1 - rSeq k) ^ n) : ℝ) : ℂ) *
        Complex.exp (-(α : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) +
          (∑ _ : Fin n, ((0 : ℂ) * u.ofLp ‹_› + (0 : ℂ) * conj (u.ofLp ‹_›))) + 0) :=
    funext fun u ↦ by dsimp [approxGauss, α]; simp [Complex.ofReal_exp]
  rw [hfn, integral_const_mul,
    integral_euclidComplex_gaussian_linear n hα (fun _ ↦ 0) (fun _ ↦ 0) 0]
  simp only [zero_mul, Finset.sum_const_zero, zero_div, add_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_mul]
  congr 1; dsimp [α]
  have h2 : Real.pi / ((1 + rSeq k) / (2 * (1 - rSeq k))) =
      Real.pi * (1 - rSeq k) * (2 / (1 + rSeq k)) := by
    field_simp [(by linarith : 1 + rSeq k ≠ 0), h1mr.ne']
  rw [h2, mul_pow, mul_pow, one_div_mul_eq_div]; field_simp [Real.pi_pos.ne', h1mr.ne']

private lemma tendsto_div_add_rSeq_pow (n : ℕ) :
    Tendsto (fun k ↦ (2 / (1 + rSeq k)) ^ n) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).div (tendsto_const_nhds.add tendsto_rSeq)
    (by norm_num : (1 + (1 : ℝ)) ≠ 0)).pow n
  norm_num at h; exact h

private lemma gammaSeq_diagonal_trace (n k : ℕ) (T : Fock n →L[ℂ] Fock n) :
    (gammaSeq n k ∘L T).operatorTrace =
      ∑' p : FockIdx n, ((rSeq k) ^ p.1 : ℂ) * ⟪fockBasis n p, T (fockBasis n p)⟫_ℂ := by
  let b := fockBasis n
  have hcomp := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
    (mem_tc.mp (gammaSeq_mem_tc n k)) T
  have hadj : (gammaSeq n k).adjoint = gammaSeq n k :=
    ContinuousLinearMap.IsPositive.isSelfAdjoint
      (mem_traceClass_secondQuantContraction_smul n (rSeq_nonneg k) (rSeq_lt_one k)).1
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hcomp b]
  refine tsum_congr fun p ↦ ?_
  change ⟪b p, gammaSeq n k (T (b p))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, gammaSeq,
    secondQuantContraction_smul_id_basis, inner_smul_left, map_pow, Complex.conj_ofReal,
    ← Complex.ofReal_pow]

private lemma tendsto_operatorTrace_comp_gammaSeq (n : ℕ) {T : Fock n →L[ℂ] Fock n}
    (hT : T ∈ TC (Fock n)) :
    Tendsto (fun k ↦ (T ∘L gammaSeq n k).operatorTrace) atTop (𝓝 T.operatorTrace) := by
  let b := fockBasis n
  have hrw : ∀ k, (T ∘L gammaSeq n k).operatorTrace =
      ∑' p : FockIdx n, ((rSeq k) ^ p.1 : ℂ) * ⟪b p, T (b p)⟫_ℂ := fun k ↦ by
    rw [← ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hT (gammaSeq n k),
      gammaSeq_diagonal_trace]
  simp_rw [hrw, ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b]
  refine tendsto_tsum_of_dominated_convergence
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hT b)
    (fun p ↦ by simpa using ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_rSeq.pow p.1)).mul tendsto_const_nhds)
    (Eventually.of_forall fun k p ↦ by
      rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (rSeq_nonneg k) _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (rSeq_nonneg k) (rSeq_lt_one k).le))

private lemma operatorTrace_weyl_gammaSeq_neg (n k : ℕ) (w z : ESp n) :
    (1 / (Real.pi : ℂ) ^ n) * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace =
      Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)) * (approxGauss n k (w - z) : ℂ) := by
  have hΓ := gammaSeq_mem_tc n k
  have hwΓ := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top
    (mem_tc.mp hΓ) (weylCLM w)
  have hc1 := ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hwΓ (weylCLM (-z))
  have hc2 := ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hΓ
    (weylCLM (-z) ∘L weylCLM w)
  have hcomp_w : weylCLM (-z) ∘L weylCLM w =
      Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)) • weylCLM (w - z) := by
    ext Ψ; rw [ContinuousLinearMap.coe_comp, Function.comp_apply, weylCLM_apply, weylCLM_apply,
      weylOp_comp_apply, smul_apply, weylCLM_apply, add_comm (-z) w, sub_eq_add_neg]
  have hlin : gammaSeq n k ∘L (Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)) • weylCLM (w - z)) =
      Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)) • (gammaSeq n k ∘L weylCLM (w - z)) := by
    ext Ψ; simp
  have hq := quantumCharFun_secondQuant n (rSeq_nonneg k) (rSeq_lt_one k) (w - z)
  change quantumCharFun (gammaSeq n k) (w - z) = _ at hq
  rw [← hc1, show weylCLM (-z) ∘L (weylCLM w ∘L gammaSeq n k) =
    (weylCLM (-z) ∘L weylCLM w) ∘L gammaSeq n k from rfl, hc2, hcomp_w, hlin,
    ContinuousLinearMap.operatorTrace_smul, ← quantumCharFun_def, hq]
  dsimp [approxGauss]; push_cast; ring

private lemma weyl_approx_kernel_eq (n k : ℕ) (w : ESp n) (g : ESp n → ℂ) :
    (fun z ↦ (1 / (Real.pi : ℂ) ^ n) *
      (g z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace)) = fun z ↦
      g z * Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)) * (approxGauss n k (w - z) : ℂ) :=
  funext fun z ↦ by
    rw [← mul_assoc, mul_comm (1 / (Real.pi : ℂ) ^ n) (g z), mul_assoc,
      operatorTrace_weyl_gammaSeq_neg, mul_assoc]

private lemma tendsto_weyl_approx_id (n : ℕ) {g : ESp n → ℂ} (hg : Continuous g)
    (hg_le : ∀ z, ‖g z‖ ≤ 1) (w : ESp n) :
    Tendsto (fun k ↦ (1 / (Real.pi : ℂ) ^ n) *
      ∫ z, g z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace) atTop (𝓝 (g w)) := by
  let h : ESp n → ℂ := fun z ↦ g z * Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ))
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hh_le : ∀ z, ‖h z‖ ≤ 1 := fun z ↦ by
    dsimp [h]; rw [norm_mul, Complex.norm_exp]; simp [hg_le z]
  have hh_w : h w = g w := by
    have him : (⟪-w, w⟫_ℂ).im = 0 := by
      rw [inner_neg_left, inner_self_ofReal w, ← Complex.ofReal_neg, Complex.ofReal_im]
    dsimp [h]; rw [him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hrew : ∀ k, (1 / (Real.pi : ℂ) ^ n) *
      (∫ z, g z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace) =
      ∫ z, h z * (approxGauss n k (w - z) : ℂ) := fun k ↦ by
    rw [← integral_const_mul, weyl_approx_kernel_eq]
  simp_rw [hrew, ← hh_w]
  have hK_one : Tendsto (fun k ↦ ∫ z, h w * (approxGauss n k (w - z) : ℂ)) atTop (𝓝 (h w)) := by
    have h_eq : ∀ k, (∫ z, h w * (approxGauss n k (w - z) : ℂ)) =
        h w * (((2 / (1 + rSeq k)) ^ n : ℝ) : ℂ) := fun k ↦ by
      rw [integral_const_mul]
      congr 1
      change ∫ z : ESp n, (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (approxGauss n k (w - z)) = _
      rw [Complex.ofRealCLM.integral_comp_comm (approxGauss_int n k w).1,
        (approxGauss_int n k w).2]
      rfl
    simp_rw [h_eq]
    simpa using (tendsto_const_nhds (x := h w)).mul
      ((Complex.continuous_ofReal.tendsto 1).comp (tendsto_div_add_rSeq_pow n))
  have hint_diff : ∀ k, Integrable (fun z ↦ (h z - h w) * (approxGauss n k (w - z) : ℂ)) volume :=
    fun k ↦ ((approxGauss_int n k w).1.const_mul 2).mono'
      ((hh_cont.sub continuous_const).mul (Complex.continuous_ofReal.comp
        (by dsimp [approxGauss]; fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (approxGauss_nonneg n k _)]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hh_le z, hh_le w]))
          (approxGauss_nonneg n k _))
  suffices hdiff : Tendsto (fun k ↦ ∫ z, (h z - h w) * (approxGauss n k (w - z) : ℂ)) atTop (𝓝 0)
      by
    have hsum := hdiff.add hK_one; rw [zero_add] at hsum
    refine hsum.congr fun k ↦ ?_
    have hi2 : Integrable (fun z ↦ h w * (approxGauss n k (w - z) : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp (approxGauss_int n k w).1).const_mul (h w)
    rw [← integral_add (hint_diff k) hi2]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := w))
    (ε / (2 * (2 : ℝ) ^ n)) (by positivity)
  have hexp_int : Integrable (fun z : ESp n ↦ Real.exp (-1 * ‖w - z‖ ^ 2)) volume := by
    have h1 := (integrable_exp_neg_mul_norm_sq_add n zero_lt_one 0 1).comp_sub_left w
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [one_mul, zero_mul, add_zero]
  let C_int := ∫ z : ESp n, Real.exp (-1 * ‖w - z‖ ^ 2)
  let tail : ℕ → ℝ := fun k ↦ 2 * (((k : ℝ) + 2) ^ n / Real.pi ^ n) * Real.exp (-(k : ℝ) * δ ^ 2)
  have htail_lim : Tendsto (fun k ↦ tail k * C_int) atTop (𝓝 0) := by
    have hq : ‖Real.exp (-δ ^ 2)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
    have hshift := (summable_pow_mul_geometric_of_norm_lt_one n hq).tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat 2)
    have heq : (fun k : ℕ ↦ tail k * C_int) = fun k ↦
        (2 * C_int / (Real.pi ^ n * (Real.exp (-δ ^ 2)) ^ 2)) *
          (((k + 2 : ℕ) : ℝ) ^ n * (Real.exp (-δ ^ 2)) ^ (k + 2)) := funext fun k ↦ by
      dsimp [tail]; rw [show Real.exp (-(k : ℝ) * δ ^ 2) = Real.exp (-δ ^ 2) ^ k from by
        rw [← Real.exp_nat_mul]; congr 1; ring, pow_add]
      push_cast; field_simp [pow_ne_zero 2 (Real.exp_pos _).ne', (pow_pos Real.pi_pos n).ne']
    rw [heq]; simpa using hshift.const_mul _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hpt : ∀ z, ‖(h z - h w) * (approxGauss n k (w - z) : ℂ)‖ ≤
      (ε / (2 * (2 : ℝ) ^ n)) * approxGauss n k (w - z) +
        tail k * Real.exp (-1 * ‖w - z‖ ^ 2) := fun z ↦ by
    have htail_nn : 0 ≤ tail k * Real.exp (-1 * ‖w - z‖ ^ 2) := by dsimp [tail]; positivity
    have hmain_nn : 0 ≤ (ε / (2 * (2 : ℝ) ^ n)) * approxGauss n k (w - z) :=
      mul_nonneg (by positivity) (approxGauss_nonneg n k _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (approxGauss_nonneg n k _)]
    by_cases hz : dist z w < δ
    · exact (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hδ_ball hz).le)
        (approxGauss_nonneg n k _)).trans (le_add_of_nonneg_right htail_nn)
    · rw [not_lt, dist_eq_norm, norm_sub_rev] at hz
      have h1mr_eq : 1 - rSeq k = 1 / ((k : ℝ) + 2) := by dsimp [rSeq]; ring
      have hα_ge : (k : ℝ) + 1 ≤ (1 + rSeq k) / (2 * (1 - rSeq k)) := by
        rw [h1mr_eq]; dsimp [rSeq]
        have hval : (1 + (1 - 1 / ((k : ℝ) + 2))) / (2 * (1 / ((k : ℝ) + 2))) =
            (k : ℝ) + 3 / 2 := by field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; ring
        linarith
      have hK_le : approxGauss n k (w - z) ≤
          (((k : ℝ) + 2) ^ n / Real.pi ^ n * Real.exp (-(k : ℝ) * δ ^ 2)) *
            Real.exp (-1 * ‖w - z‖ ^ 2) := by
        dsimp [approxGauss]
        rw [h1mr_eq, show 1 / (Real.pi ^ n * (1 / ((k : ℝ) + 2)) ^ n) =
          ((k : ℝ) + 2) ^ n / Real.pi ^ n by rw [one_div_pow, mul_one_div, one_div_div],
          mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : δ ^ 2 ≤ ‖w - z‖ ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_pos hδ, abs_of_nonneg (norm_nonneg _)])
        have h1 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        have h2 := mul_le_mul_of_nonneg_right (h1mr_eq ▸ hα_ge) (sq_nonneg ‖w - z‖)
        linarith
      exact ((mul_le_mul ((norm_sub_le _ _).trans (by linarith [hh_le z, hh_le w])) hK_le
        (approxGauss_nonneg n k _) zero_le_two).trans_eq (by dsimp [tail]; ring)).trans
        (le_add_of_nonneg_left hmain_nn)
  rw [dist_zero_right]
  have hi1 : Integrable (fun z ↦ (ε / (2 * (2 : ℝ) ^ n)) * approxGauss n k (w - z)) volume :=
    (approxGauss_int n k w).1.const_mul _
  have hi2 : Integrable (fun z ↦ tail k * Real.exp (-1 * ‖w - z‖ ^ 2)) volume :=
    hexp_int.const_mul _
  have hint_le : ‖∫ z, (h z - h w) * (approxGauss n k (w - z) : ℂ)‖ ≤
      (ε / (2 * (2 : ℝ) ^ n)) * (2 / (1 + rSeq k)) ^ n + tail k * C_int := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hint_diff k).norm (hi1.add hi2) hpt).trans_eq ?_)
    change (∫ z, (ε / (2 * (2 : ℝ) ^ n)) * approxGauss n k (w - z) +
      tail k * Real.exp (-1 * ‖w - z‖ ^ 2)) = _
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, (approxGauss_int n k w).2]
  have h1_le : (ε / (2 * (2 : ℝ) ^ n)) * (2 / (1 + rSeq k)) ^ n ≤ ε / 2 := by
    have hr_le : (2 / (1 + rSeq k)) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by have := rSeq_nonneg k; positivity)
        (div_le_self zero_le_two (by linarith [rSeq_nonneg k])) n
    exact (mul_le_mul_of_nonneg_left hr_le (by positivity)).trans_eq (by field_simp)
  have h2_lt : tail k * C_int < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN k hk)
  linarith

private def smoothFun {n : ℕ} (f : ESp n → ℂ) (δ : ℝ) (z : ESp n) : ℂ :=
  f z * (Real.exp (-δ * ‖z‖ ^ 2) : ℂ)

private lemma smoothFun_bochner {n : ℕ} {f : ESp n → ℂ} (hf : IsQuantumBochner f) {δ : ℝ}
    (hδ : 0 < δ) : IsQuantumBochner (smoothFun f δ) := by
  refine ⟨by have := hf.1; unfold smoothFun; fun_prop,
    by unfold smoothFun; simp [hf.2.1], ?_⟩
  let _ : InnerProductSpace ℝ (ESp n) := InnerProductSpace.rclikeToReal ℂ _
  have hhad := hf.2.2.hadamard (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := ESp n) hδ.le)
  have heq : (weylKernel f ⊙ fun z z' : ESp n ↦ Complex.exp (-((δ * ‖z - z'‖ ^ 2 : ℝ) : ℂ))) =
      weylKernel (smoothFun f δ) := by
    ext z z'; change weylKernel f z z' * Complex.exp (-((δ * ‖z - z'‖ ^ 2 : ℝ) : ℂ)) = _
    rw [weylKernel_def, weylKernel_def, norm_sub_rev z z']
    dsimp [smoothFun]
    rw [show Complex.exp (-((δ * ‖z' - z‖ ^ 2 : ℝ) : ℂ)) = (Real.exp (-δ * ‖z' - z‖ ^ 2) : ℂ) from
      by rw [Complex.ofReal_exp]; congr 1; push_cast; ring]; ring
  exact heq ▸ hhad

private lemma smoothFun_le {n : ℕ} {f : ESp n → ℂ} (hf : IsQuantumBochner f) {δ : ℝ} (z : ESp n) :
    ‖smoothFun f δ z‖ ≤ 1 * Real.exp (-δ * ‖z‖ ^ 2) := by
  dsimp [smoothFun]; rw [one_mul, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ((bochner_neg_and_norm hf).2 z)

private lemma re_integral_weylKernel_nonneg (n : ℕ) {f : ESp n → ℂ} (hf : IsQuantumBochner f)
    {g : ESp n → ℂ} (hg : Continuous g)
    (hint : Integrable (fun p : ESp n × ESp n ↦ g p.1 * weylKernel f (-p.1) (-p.2) * conj (g p.2))
      (volume.prod volume)) :
    0 ≤ (∫ p, g p.1 * weylKernel f (-p.1) (-p.2) * conj (g p.2) ∂(volume.prod volume)).re := by
  classical
  let F : ESp n × ESp n → ℂ := fun p ↦ g p.1 * weylKernel f (-p.1) (-p.2) * conj (g p.2)
  have h_union : (⋃ m : ℕ, Metric.closedBall (0 : ESp n) m ×ˢ Metric.closedBall (0 : ESp n) m) =
      Set.univ := by
    ext ⟨u, v⟩; simp only [Set.mem_iUnion, Set.mem_prod, Metric.mem_closedBall, dist_zero_right,
      Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_ge (max ‖u‖ ‖v‖)
    exact ⟨m, (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  have hball_lim : Tendsto (fun m : ℕ ↦ (∫ p in Metric.closedBall (0 : ESp n) (m : ℝ) ×ˢ
      Metric.closedBall (0 : ESp n) (m : ℝ), F p ∂(volume.prod volume)).re) atTop
      (𝓝 (∫ p, F p ∂(volume.prod volume)).re) := by
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    have ht := tendsto_setIntegral_of_monotone (μ := volume.prod volume)
      (s := fun m : ℕ ↦ Metric.closedBall (0 : ESp n) m ×ˢ Metric.closedBall (0 : ESp n) m)
      (fun _ ↦ measurableSet_closedBall.prod measurableSet_closedBall)
      (fun _ _ hm ↦ Set.prod_mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm))
        (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm)))
      (by rw [h_union]; exact hint.integrableOn)
    rwa [h_union, setIntegral_univ] at ht
  refine ge_of_tendsto hball_lim (Eventually.of_forall fun m ↦ ?_)
  let B : Set (ESp n) := Metric.closedBall 0 (m : ℝ)
  let μ : Measure (ESp n) := volume.restrict B
  have hfm : IsFiniteMeasure μ := ⟨by simpa [μ] using MeasureTheory.measure_closedBall_lt_top⟩
  rw [← Measure.prod_restrict,
    MeasureTheory.integral_prod F (by rw [Measure.prod_restrict]; exact hint.integrableOn)]
  obtain ⟨x₀, _, hx₀⟩ := (ProperSpace.isCompact_closedBall (0 : ESp n) ((m : ℝ) + 1)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hg.continuousOn.norm
  let C : ℝ := ‖g x₀‖
  have hC : ∀ u : ESp n, ‖u‖ ≤ (m : ℝ) + 1 → ‖g u‖ ≤ C := fun u hu ↦
    hx₀ (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hu))
  have hf_cont : Continuous f := hf.1
  have hF_cont : Continuous F := by dsimp [F]; simp_rw [weylKernel_def]; fun_prop
  have hF_bd : ∀ u v : ESp n, ‖u‖ ≤ (m : ℝ) + 1 → ‖v‖ ≤ (m : ℝ) + 1 → ‖F (u, v)‖ ≤ C * C :=
    fun u v hu hv ↦ by
      dsimp [F]; rw [norm_mul, norm_mul, RCLike.norm_conj, weylKernel_def, norm_mul,
        Complex.norm_exp, show (Complex.I * ((⟪-u, -v⟫_ℂ).im : ℂ)).re = 0 by simp, Real.exp_zero,
        mul_one]
      have h1 : ‖g u‖ * ‖f (-v - -u)‖ ≤ C * 1 :=
        mul_le_mul (hC u hu) ((bochner_neg_and_norm hf).2 _) (norm_nonneg _) (norm_nonneg _)
      rw [mul_one] at h1
      exact mul_le_mul h1 (hC v hv) (norm_nonneg _) (norm_nonneg (g x₀))
  let s : ℕ → SimpleFunc (ESp n) (ESp n) :=
    (stronglyMeasurable_id (α := ESp n)).approxBounded ((m : ℝ) + 1)
  have hs_norm : ∀ k u, ‖s k u‖ ≤ (m : ℝ) + 1 := fun k u ↦
    stronglyMeasurable_id.norm_approxBounded_le (by positivity) k u
  have hs_lim : ∀ᵐ u ∂μ, Tendsto (fun k ↦ s k u) atTop (𝓝 u) :=
    ae_restrict_of_forall_mem measurableSet_closedBall fun u hu ↦
      stronglyMeasurable_id.tendsto_approxBounded_of_norm_le
        (by rw [Metric.mem_closedBall, dist_zero_right] at hu; change ‖u‖ ≤ _; linarith)
  have hs_meas : ∀ (sn : SimpleFunc (ESp n) (ESp n)) (hfn : ESp n → ℂ),
      AEStronglyMeasurable (fun x ↦ hfn (sn x)) μ := fun sn hfn ↦ by
    have hm : (fun x ↦ hfn (sn x)) = ⇑(sn.map hfn) :=
      funext fun x ↦ (SimpleFunc.map_apply hfn sn x).symm
    rw [hm]; exact (sn.map hfn).aestronglyMeasurable
  have hs_int : ∀ (sn : SimpleFunc (ESp n) (ESp n)) (hfn : ESp n → ℂ),
      ∫ u, hfn (sn u) ∂μ = ∑ u ∈ sn.range, μ.real (sn ⁻¹' {u}) • hfn u := fun sn hfn ↦ by
    have hm : (fun x ↦ hfn (sn x)) = ⇑(sn.map hfn) :=
      funext fun x ↦ (SimpleFunc.map_apply hfn sn x).symm
    rw [hm, SimpleFunc.integral_eq_sum _ (SimpleFunc.integrable_of_isFiniteMeasure _),
      SimpleFunc.range_map]
    refine Finset.sum_image' _ fun b _ ↦ ?_
    rw [measureReal_def, SimpleFunc.map_preimage_singleton,
      ← sn.sum_measure_preimage_singleton {b_1 ∈ sn.range | hfn b_1 = hfn b},
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _, Finset.sum_smul]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [← (Finset.mem_filter.mp hu).2, measureReal_def]
  have hinner : ∀ᵐ u ∂μ,
      Tendsto (fun k ↦ ∫ v, F (s k u, s k v) ∂μ) atTop (𝓝 (∫ v, F (u, v) ∂μ)) := by
    filter_upwards [hs_lim] with u hu
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ C * C)
      (fun k ↦ hs_meas (s k) fun v ↦ F (s k u, v)) (integrable_const _)
      (fun k ↦ ae_of_all _ fun v ↦ hF_bd _ _ (hs_norm k u) (hs_norm k v))
      (by filter_upwards [hs_lim] with v hv; exact (hF_cont.tendsto _).comp (hu.prodMk_nhds hv))
  have houter : Tendsto (fun k ↦ ∫ u, ∫ v, F (s k u, s k v) ∂μ ∂μ) atTop
      (𝓝 (∫ u, ∫ v, F (u, v) ∂μ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (C * C) * μ.real Set.univ)
      (fun k ↦ hs_meas (s k) fun u ↦ ∫ v, F (u, s k v) ∂μ) (integrable_const _)
      (fun k ↦ ae_of_all _ fun u ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun v ↦
        hF_bd _ _ (hs_norm k u) (hs_norm k v)))
      hinner
  refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp houter) fun k ↦ ?_
  have hsum_eq : (∫ u, ∫ v, F (s k u, s k v) ∂μ ∂μ) =
      ∑ u ∈ (s k).range, ∑ v ∈ (s k).range,
        ((μ.real (s k ⁻¹' {u}) : ℂ) * (μ.real (s k ⁻¹' {v}) : ℂ) * F (u, v)) := by
    have hin : ∀ u, ∫ v, F (s k u, s k v) ∂μ =
        ∑ v ∈ (s k).range, μ.real (s k ⁻¹' {v}) • F (s k u, v) := fun u ↦
      hs_int (s k) fun v ↦ F (s k u, v)
    simp_rw [hin]
    rw [integral_finsetSum _ fun v _ ↦ by
      let f0 : ESp n → ℂ := fun u ↦ μ.real (s k ⁻¹' {v}) • F (u, v)
      have hm : (fun u ↦ μ.real (s k ⁻¹' {v}) • F (s k u, v)) = ⇑((s k).map f0) :=
        funext fun u ↦ (SimpleFunc.map_apply f0 (s k) u).symm
      rw [hm]; exact SimpleFunc.integrable_of_isFiniteMeasure _]
    have houter_sum : ∀ v ∈ (s k).range,
        ∫ u, μ.real (s k ⁻¹' {v}) • F (s k u, v) ∂μ =
          ∑ u ∈ (s k).range, μ.real (s k ⁻¹' {u}) • (μ.real (s k ⁻¹' {v}) • F (u, v)) :=
      fun v _ ↦ hs_int (s k) fun u ↦ μ.real (s k ⁻¹' {v}) • F (u, v)
    rw [Finset.sum_congr rfl houter_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Complex.real_smul]; ring
  change 0 ≤ (∫ u, ∫ v, F (s k u, s k v) ∂μ ∂μ).re
  rw [hsum_eq]
  let c_wt : ESp n → ℂ := fun u ↦ (μ.real (s k ⁻¹' {u}) : ℂ) * conj (g u)
  have hrew : (∑ u ∈ (s k).range, ∑ v ∈ (s k).range,
      ((μ.real (s k ⁻¹' {u}) : ℂ) * (μ.real (s k ⁻¹' {v}) : ℂ) * F (u, v))) =
      ∑ u ∈ (s k).range, ∑ v ∈ (s k).range, conj (c_wt u) * weylKernel f (-u) (-v) * c_wt v :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      dsimp [c_wt, F]; rw [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  exact hrew ▸ (Complex.nonneg_iff.mp (posSemidef_sum hf.2.2 (s k).range (-·) c_wt)).1

private lemma isPos_weylSmooth (n : ℕ) {f : ESp n → ℂ} (hf : IsQuantumBochner f) {δ : ℝ}
    (hδ : 0 < δ) :
    (weylIntegralCLM n (smoothFun_bochner hf hδ).1 hδ (smoothFun_le hf)).IsPositive := by
  have hfδ := smoothFun_bochner hf hδ
  let ρδ := weylIntegralCLM n hfδ.1 hδ (smoothFun_le hf)
  refine isPos_iff.mpr ⟨fun Ψ Φ ↦ ?_, fun Ψ ↦ ?_⟩
  · rw [← inner_conj_symm (ρδ Ψ) Φ]; symm
    have hint_conj : Integrable (fun z ↦ smoothFun f δ z * ⟪Φ, weylOp (-z) Ψ⟫_ℂ) volume :=
      (integrable_exp_neg_mul_norm_sq_add n hδ 0 (‖Φ‖ * ‖Ψ‖)).mono'
        (hfδ.1.mul (continuous_const.inner
          ((continuous_weylOp_apply Ψ).comp continuous_neg))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, zero_mul, add_zero]
          have h2 : ‖⟪Φ, weylOp (-z) Ψ⟫_ℂ‖ ≤ ‖Φ‖ * ‖Ψ‖ :=
            (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
          exact (mul_le_mul (smoothFun_le hf z) h2 (norm_nonneg _) (by positivity)).trans_eq
            (by ring))
    have hconj_int : conj (∫ z, smoothFun f δ z * ⟪Φ, weylOp (-z) Ψ⟫_ℂ) =
        ∫ z, conj (smoothFun f δ z * ⟪Φ, weylOp (-z) Ψ⟫_ℂ) := integral_conj.symm
    rw [inner_weylIntegralCLM, inner_weylIntegralCLM, map_mul,
      show conj (1 / (Real.pi : ℂ) ^ n) = 1 / (Real.pi : ℂ) ^ n by simp]
    change _ = 1 / (Real.pi : ℂ) ^ n * conj (∫ z, smoothFun f δ z * ⟪Φ, weylOp (-z) Ψ⟫_ℂ)
    rw [hconj_int,
      ← MeasureTheory.integral_neg_eq_self
        (fun z ↦ conj (smoothFun f δ z * ⟪Φ, weylOp (-z) Ψ⟫_ℂ)) volume]
    congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have h2 : ⟪Φ, weylOp z Ψ⟫_ℂ = conj ⟪Ψ, weylOp (-z) Φ⟫_ℂ := by
      rw [← weylCLM_apply z, ← ContinuousLinearMap.adjoint_adjoint (weylCLM z),
        ContinuousLinearMap.adjoint_inner_right, weylCLM_adjoint, weylCLM_apply, inner_conj_symm]
    have hneg : smoothFun f δ (-z) = conj (smoothFun f δ z) := (bochner_neg_and_norm hfδ).1 z
    have hc1 : conj (smoothFun f δ (-z)) = smoothFun f δ z := by rw [hneg, starRingEnd_self_apply]
    have hc2 : conj ⟪Φ, weylOp z Ψ⟫_ℂ = ⟪Ψ, weylOp (-z) Φ⟫_ℂ := by
      rw [h2, starRingEnd_self_apply]
    dsimp only; rw [neg_neg, map_mul, hc1, hc2]
  · have hcombo : ∀ c : ESp n →₀ ℂ, 0 ≤ (⟪expCombo c, ρδ (expCombo c)⟫_ℂ).re := fun c ↦ by
      classical
      let Φ := expCombo c; let g : ESp n → ℂ := fun u ↦ ⟪coherentState u, Φ⟫_ℂ
      have hg_cont : Continuous g := (continuous_coherentState_fin n).inner continuous_const
      have hg_int : Integrable g volume := by
        have hexp : Φ = ∑ p ∈ c.support, c p • expVec p := by
          change ((expComboDom c : (numberOpSqrt (H := ESp n)).domain) : Fock n) = _
          rw [expComboDom_eq_sum]; exact map_sum (Submodule.subtype _) _ _
        rw [show g = fun u ↦ ∑ p ∈ c.support, c p * ⟪coherentState u, expVec p⟫_ℂ from
          funext fun u ↦ by dsimp [g]; rw [hexp, inner_sum]; simp_rw [inner_smul_right]]
        refine MeasureTheory.integrable_finsetSum _ fun p _ ↦
          (integrable_exp_neg_mul_norm_sq_add n (α := 1 / 2) (by norm_num) ‖p‖ ‖c p‖).mono'
            (continuous_const.mul ((continuous_coherentState_fin n).inner
              continuous_const)).aestronglyMeasurable
            (ae_of_all _ fun u ↦ by
              rw [coherentState_def, inner_smul_left, inner_expVec, norm_mul, norm_mul,
                Complex.norm_conj, Complex.norm_exp, Complex.norm_exp]
              simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
              rw [← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (by linarith [(Complex.re_le_norm ⟪u, p⟫_ℂ).trans (norm_inner_le_norm u p)]))
                (norm_nonneg _))
      let F : ESp n × ESp n → ℂ :=
        fun p ↦ g p.1 * weylKernel (smoothFun f δ) (-p.1) (-p.2) * conj (g p.2)
      have hint_ker : Integrable (fun p : ESp n × ESp n ↦ conj (g p.1) * smoothFun f δ (p.2 - p.1)
          * Complex.exp (-Complex.I * ((⟪p.1, p.2⟫_ℂ).im : ℂ)) * g p.2) (volume.prod volume) :=
        ((hg_int.norm.mul_prod hg_int.norm)).mono'
          ((Complex.continuous_conj.comp (hg_cont.comp continuous_fst)).mul
            (hfδ.1.comp (continuous_snd.sub continuous_fst)) |>.mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp (continuous_fst.inner continuous_snd))))) |>.mul
            (hg_cont.comp continuous_snd)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp,
              show (-Complex.I * ((⟪p.1, p.2⟫_ℂ).im : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((bochner_neg_and_norm hfδ).2 _) (norm_nonneg _)) (norm_nonneg _)).trans_eq
              (by ring))
      have hconj_F : ∀ p : ESp n × ESp n, conj (conj (g p.1) * smoothFun f δ (p.2 - p.1) *
          Complex.exp (-Complex.I * ((⟪p.1, p.2⟫_ℂ).im : ℂ)) * g p.2) = F p := fun ⟨u, v⟩ ↦ by
        have hneg : conj (smoothFun f δ (v - u)) = smoothFun f δ (u - v) := by
          rw [← (bochner_neg_and_norm hfδ).1 (v - u), neg_sub]
        have him : (⟪-u, -v⟫_ℂ).im = (⟪u, v⟫_ℂ).im := by
          rw [inner_neg_left, inner_neg_right, neg_neg]
        dsimp [F]; rw [weylKernel_def, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, him]
        simp only [map_mul, starRingEnd_self_apply, ← Complex.exp_conj, map_neg,
          Complex.conj_I, neg_neg, Complex.conj_ofReal, hneg]; ring
      have hint_F : Integrable F (volume.prod volume) :=
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hint_ker).congr
          (ae_of_all _ fun p ↦ hconj_F p)
      have hinner_u : ∀ u : ESp n, ⟪Φ, coherentState u⟫_ℂ * ⟪coherentState u, ρδ Φ⟫_ℂ =
          (1 / (Real.pi : ℂ) ^ n) * ∫ v : ESp n, conj (g u) * smoothFun f δ (v - u) *
            Complex.exp (-Complex.I * ((⟪u, v⟫_ℂ).im : ℂ)) * g v := fun u ↦ by
        rw [show ⟪Φ, coherentState u⟫_ℂ = conj (g u) from (inner_conj_symm _ _).symm,
          inner_weylIntegralCLM]
        have hshift : (∫ z : ESp n, smoothFun f δ z * ⟪coherentState u, weylOp (-z) Φ⟫_ℂ) =
            ∫ z : ESp n, smoothFun f δ z * Complex.exp (-Complex.I * ((⟪u, z⟫_ℂ).im : ℂ)) *
              g (u + z) := integral_congr_ae (ae_of_all _ fun z ↦ by
          have him : (⟪z, u⟫_ℂ).im = -(⟪u, z⟫_ℂ).im := by
            rw [← inner_conj_symm z u, Complex.conj_im]
          dsimp only
          rw [← weylCLM_apply (-z), ← ContinuousLinearMap.adjoint_inner_left, weylCLM_adjoint,
            neg_neg, weylCLM_apply, ← weylOp_vacuum_eq_coherentState u, weylOp_comp_apply,
            weylOp_vacuum_eq_coherentState, inner_smul_left, ← Complex.exp_conj, map_mul,
            map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, him, add_comm z u]
          dsimp [g]; simp [mul_assoc])
        have hcv : (∫ z : ESp n, smoothFun f δ z *
            Complex.exp (-Complex.I * ((⟪u, z⟫_ℂ).im : ℂ)) * g (u + z)) =
            ∫ v : ESp n, smoothFun f δ (v - u) *
              Complex.exp (-Complex.I * ((⟪u, v⟫_ℂ).im : ℂ)) * g v := by
          rw [← integral_sub_right_eq_self (μ := volume) (fun z ↦ smoothFun f δ z *
            Complex.exp (-Complex.I * ((⟪u, z⟫_ℂ).im : ℂ)) * g (u + z)) u]
          refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
          dsimp only; rw [add_sub_cancel, inner_sub_right, Complex.sub_im,
            show (⟪u, u⟫_ℂ).im = 0 from by rw [inner_self_ofReal u, Complex.ofReal_im], sub_zero]
        rw [hshift, hcv, ← mul_assoc, mul_comm (conj (g u)) (1 / (Real.pi : ℂ) ^ n), mul_assoc,
          ← integral_const_mul]
        exact congrArg ((1 / (Real.pi : ℂ) ^ n) * ·)
          (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
      have hpair : ⟪Φ, ρδ Φ⟫_ℂ = ((1 / Real.pi ^ (2 * n) : ℝ) : ℂ) * ∫ p : ESp n × ESp n,
          conj (g p.1) * smoothFun f δ (p.2 - p.1) *
            Complex.exp (-Complex.I * ((⟪p.1, p.2⟫_ℂ).im : ℂ)) * g p.2 ∂(volume.prod volume) := by
        rw [← (integral_inner_coherentState_mul n Φ (ρδ Φ)).2]
        simp_rw [hinner_u, integral_const_mul, integral_prod _ hint_ker, ← mul_assoc]
        congr 1; rw [← one_div_pow, ← one_div_pow, ← mul_pow, pow_mul]; push_cast; ring
      have heq_re : (⟪Φ, ρδ Φ⟫_ℂ).re =
          (1 / Real.pi ^ (2 * n)) * (∫ p, F p ∂(volume.prod volume)).re := by
        rw [hpair, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        have h1 : (∫ p, F p ∂(volume.prod volume)) = conj (∫ p, conj (g p.1) *
            smoothFun f δ (p.2 - p.1) * Complex.exp (-Complex.I * ((⟪p.1, p.2⟫_ℂ).im : ℂ)) *
              g p.2 ∂(volume.prod volume)) := by
          rw [← integral_conj]; exact integral_congr_ae (ae_of_all _ fun p ↦ (hconj_F p).symm)
        rw [h1, Complex.conj_re]
      rw [heq_re]; exact mul_nonneg (by positivity)
        (re_integral_weylKernel_nonneg n hfδ hg_cont hint_F)
    have hclosed : IsClosed {Φ : Fock n | 0 ≤ (⟪Φ, ρδ Φ⟫_ℂ).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_id.inner ρδ.continuous))
    exact (hclosed.closure_subset_iff.mpr (Set.range_subset_iff.mpr hcombo))
      ((denseRange_expCombo (H := ESp n)).closure_eq ▸ Set.mem_univ Ψ)

private lemma isQuantumState_weylSmooth (n : ℕ) {f : ESp n → ℂ} (hf : IsQuantumBochner f)
    {δ : ℝ} (hδ : 0 < δ) :
    (weylIntegralCLM n (smoothFun_bochner hf hδ).1 hδ (smoothFun_le hf)).IsQuantumState ∧
      quantumCharFun (weylIntegralCLM n (smoothFun_bochner hf hδ).1 hδ (smoothFun_le hf)) =
        smoothFun f δ := by
  have hfδ := smoothFun_bochner hf hδ
  let ρδ := weylIntegralCLM n hfδ.1 hδ (smoothFun_le hf)
  have hρ_pos := isPos_weylSmooth n hf hδ
  have hfδ_1 := (bochner_neg_and_norm hfδ).2
  have hpair : ∀ (k : ℕ) (w : ESp n), ((weylCLM w ∘L gammaSeq n k) ∘L ρδ).operatorTrace =
      (1 / (Real.pi : ℂ) ^ n) *
        ∫ z, smoothFun f δ z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace :=
    fun k w ↦ operatorTrace_comp_weylIntegralCLM n
      (ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top
        (mem_tc.mp (gammaSeq_mem_tc n k)) (weylCLM w)) hfδ.1 hδ (smoothFun_le hf)
  have hdiag_le : ∀ s : Finset (FockIdx n),
      ∑ p ∈ s, (⟪fockBasis n p, ρδ (fockBasis n p)⟫_ℂ).re ≤ 1 := fun s ↦ by
    let b := fockBasis n
    refine le_of_tendsto_of_tendsto' (by simpa using tendsto_finsetSum s (f := fun p k ↦
      rSeq k ^ p.1 * (⟪b p, ρδ (b p)⟫_ℂ).re) fun p _ ↦ (tendsto_rSeq.pow p.1).mul_const _)
      (tendsto_div_add_rSeq_pow n) fun k ↦ ?_
    have htr_re : ((gammaSeq n k ∘L ρδ).operatorTrace).re ≤ (2 / (1 + rSeq k)) ^ n := by
      have h0 := hpair k 0; rw [weylCLM_zero, ContinuousLinearMap.id_comp] at h0; rw [h0]
      have hrew : (1 / (Real.pi : ℂ) ^ n) *
          ∫ z : ESp n, smoothFun f δ z * (gammaSeq n k ∘L weylCLM (-z)).operatorTrace =
          ∫ z : ESp n, smoothFun f δ z * (approxGauss n k (0 - z) : ℂ) := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have h1 := operatorTrace_weyl_gammaSeq_neg n k 0 z
        rw [weylCLM_zero, ContinuousLinearMap.id_comp, inner_zero_right, Complex.zero_im,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h1
        exact (mul_left_comm (1 / (Real.pi : ℂ) ^ n) (smoothFun f δ z) _).trans
          (congrArg (smoothFun f δ z * ·) h1)
      rw [hrew]
      have hbd : ∀ z, ‖smoothFun f δ z * (approxGauss n k (0 - z) : ℂ)‖ ≤
          approxGauss n k (0 - z) := fun z ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (approxGauss_nonneg n k _)]
        exact mul_le_of_le_one_left (approxGauss_nonneg n k _) (hfδ_1 z)
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
        ((integral_mono ((approxGauss_int n k 0).1.mono'
          (hfδ.1.mul (Complex.continuous_ofReal.comp
            (by dsimp [approxGauss]; fun_prop))).aestronglyMeasurable
          (ae_of_all _ hbd)).norm (approxGauss_int n k 0).1 hbd).trans_eq
          (approxGauss_int n k 0).2))
    have hdiag_sum : ∑ p ∈ s, rSeq k ^ p.1 * (⟪b p, ρδ (b p)⟫_ℂ).re ≤
        ((gammaSeq n k ∘L ρδ).operatorTrace).re := by
      rw [gammaSeq_diagonal_trace n k ρδ]
      have hbd_p : ∀ p : FockIdx n,
          ‖((rSeq k : ℂ) ^ p.1) * ⟪b p, ρδ (b p)⟫_ℂ‖ ≤ ‖ρδ‖ * rSeq k ^ p.1 := fun p ↦ by
        have hb1 := b.orthonormal.1 p
        rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (rSeq_nonneg k) _), mul_comm ‖ρδ‖]
        exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by
          rw [hb1, one_mul]; exact (ρδ.le_opNorm _).trans_eq (by rw [hb1, mul_one])))
          (pow_nonneg (rSeq_nonneg k) _)
      have hsumm_c : Summable fun p : FockIdx n ↦ ((rSeq k : ℂ) ^ p.1) * ⟪b p, ρδ (b p)⟫_ℂ :=
        ((summable_fockIdx_pow n (rSeq_nonneg k) (rSeq_lt_one k)).mul_left ‖ρδ‖).of_norm_bounded
          hbd_p
      have hre : (∑' p : FockIdx n, ((rSeq k : ℂ) ^ p.1) * ⟪b p, ρδ (b p)⟫_ℂ).re =
          ∑' p : FockIdx n, rSeq k ^ p.1 * (⟪b p, ρδ (b p)⟫_ℂ).re := by
        change Complex.reCLM (∑' p, _) = _
        rw [Complex.reCLM.map_tsum hsumm_c]; refine tsum_congr fun p ↦ ?_
        rw [← Complex.ofReal_pow, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]
      exact (Complex.reCLM.summable hsumm_c).congr (fun p ↦ by
        rw [← Complex.ofReal_pow, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]) |>.sum_le_tsum s fun p _ ↦
        mul_nonneg (pow_nonneg (rSeq_nonneg k) _) (hρ_pos.re_inner_nonneg_right (b p))
    exact hdiag_sum.trans htr_re
  have hρ_tc : ρδ ∈ TC (Fock n) := mem_traceClass_of_isPos_bdd_diag hρ_pos (fockBasis n) hdiag_le
  have hchar : quantumCharFun ρδ = smoothFun f δ := funext fun w ↦ by
    have h1 : Tendsto (fun k ↦ ((weylCLM w ∘L gammaSeq n k) ∘L ρδ).operatorTrace) atTop
        (𝓝 (quantumCharFun ρδ w)) := by
      have hcomm : ∀ k, ((weylCLM w ∘L gammaSeq n k) ∘L ρδ).operatorTrace =
          ((ρδ ∘L weylCLM w) ∘L gammaSeq n k).operatorTrace := fun k ↦ by
        rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ_tc
          (weylCLM w ∘L gammaSeq n k), ContinuousLinearMap.comp_assoc]
      simp_rw [hcomm, quantumCharFun_def]
      exact tendsto_operatorTrace_comp_gammaSeq n
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
          (mem_tc.mp hρ_tc) (weylCLM w))
    exact tendsto_nhds_unique (h1.congr fun k ↦ hpair k w)
      (tendsto_weyl_approx_id n hfδ.1 hfδ_1 w)
  refine ⟨(ContinuousLinearMap.isQuantumState_iff ρδ).mpr ⟨hρ_pos, hρ_tc, ?_⟩, hchar⟩
  have hz := congrFun hchar 0; rw [quantumCharFun_zero] at hz
  exact hz.trans (by dsimp [smoothFun]; simp [hf.2.1])

/-- **Finite-Mode Quantum Bochner Theorem** (Hudson–Parthasarathy–Cushen–Hudson): a function
`f : EuclideanSpace ℂ (Fin n) → ℂ` is a quantum Bochner function if and only if it is the quantum
characteristic function of a normal quantum state `ρ` on `SymFock (EuclideanSpace ℂ (Fin n))`. -/
theorem quantum_bochner {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsQuantumBochner f ↔
      ∃ ρ : SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)),
        ρ.IsQuantumState ∧ quantumCharFun ρ = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨ρ, hρ, hq⟩ ↦ hq ▸ isQuantumBochner_of_state hρ⟩
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hf_le := (bochner_neg_and_norm hf).2
  let ρSeq : ℕ → Fock n →L[ℂ] Fock n :=
    fun m ↦ weylIntegralCLM n (smoothFun_bochner hf (hδ_pos m)).1 (hδ_pos m) (smoothFun_le hf)
  have hρ_st : ∀ m, (ρSeq m).IsQuantumState ∧ quantumCharFun (ρSeq m) = smoothFun f (δ m) :=
    fun m ↦ isQuantumState_weylSmooth n hf (hδ_pos m)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨ρW, ⟨ρ, _, hρ_eq⟩, hρW_lim⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (E := Fock n) 0 1)
    (𝒰.map fun m ↦ ContinuousLinearMapWOT.ofCLM (ρSeq m))
    (Filter.le_principal_iff.mpr (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun m ↦
      ⟨ρSeq m, mem_closedBall_zero_iff.mpr (hρ_st m).1.norm_le_one, rfl⟩)))
  have hρ_lim : ∀ Φ Ψ : Fock n, Tendsto (fun m ↦ ⟪Φ, ρSeq m Ψ⟫_ℂ) 𝒰 (𝓝 ⟪Φ, ρ Ψ⟫_ℂ) :=
    fun Φ Ψ ↦ by
      have hw := ContinuousLinearMapWOT.le_nhds_iff_forall_inner_apply_le_nhds.mp
        (hρ_eq ▸ hρW_lim) Ψ Φ
      rwa [Ultrafilter.coe_map] at hw
  have hρ_pos : ρ.IsPositive := isPos_iff.mpr ⟨fun Ψ Φ ↦ by
    have h1 : Tendsto (fun m ↦ ⟪ρSeq m Ψ, Φ⟫_ℂ) 𝒰 (𝓝 ⟪ρ Ψ, Φ⟫_ℂ) := by
      simpa [inner_conj_symm, Function.comp_def] using
        (Complex.continuous_conj.tendsto _).comp (hρ_lim Φ Ψ)
    exact tendsto_nhds_unique (h1.congr fun m ↦
      (ContinuousLinearMap.isPositive_def.mp (hρ_st m).1.isPositive).1 Ψ Φ) (hρ_lim Ψ Φ),
    fun Ψ ↦ ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hρ_lim Ψ Ψ))
      (Filter.Eventually.of_forall fun m ↦ (hρ_st m).1.isPositive.re_inner_nonneg_right Ψ)⟩
  have hρ_tc : ρ ∈ TC (Fock n) :=
    mem_traceClass_of_isPos_bdd_diag hρ_pos (fockBasis n) (M := 1) fun s ↦ by
      refine le_of_tendsto (tendsto_finsetSum s fun p _ ↦
        Complex.continuous_re.continuousAt.tendsto.comp (hρ_lim _ _))
        (Filter.Eventually.of_forall fun m ↦ ?_)
      have htr := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
        (hρ_st m).1.mem_traceClass (fockBasis n)
      have hs := (ContinuousLinearMap.hasSummableDiagonalTrace_iff _ _).mp
        (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass (hρ_st m).1.mem_traceClass
          (fockBasis n))
      have h1_le := (Complex.reCLM.summable hs).sum_le_tsum s fun p _ ↦
        (hρ_st m).1.isPositive.re_inner_nonneg_right (fockBasis n p)
      have hre_tsum : ((ρSeq m).operatorTrace).re =
          ∑' p : FockIdx n, (⟪fockBasis n p, ρSeq m (fockBasis n p)⟫_ℂ).re := by
        rw [← htr]; change Complex.reCLM (∑' p, _) = _; rw [Complex.reCLM.map_tsum hs]; rfl
      change ∑ p ∈ s, (⟪fockBasis n p, ρSeq m (fockBasis n p)⟫_ℂ).re ≤
        ∑' p : FockIdx n, (⟪fockBasis n p, ρSeq m (fockBasis n p)⟫_ℂ).re at h1_le
      rwa [← hre_tsum, (hρ_st m).1.operatorTrace, Complex.one_re] at h1_le
  have htr_lim : ∀ (k : ℕ) (w : ESp n),
      Tendsto (fun m ↦ (ρSeq m ∘L (weylCLM w ∘L gammaSeq n k)).operatorTrace) 𝒰
        (𝓝 (ρ ∘L (weylCLM w ∘L gammaSeq n k)).operatorTrace) := fun k w ↦ by
    let b := fockBasis n
    have hT_tc := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top
      (mem_tc.mp (gammaSeq_mem_tc n k)) (weylCLM w)
    have hcomm : ∀ A : Fock n →L[ℂ] Fock n, (A ∘L (weylCLM w ∘L gammaSeq n k)).operatorTrace =
        ∑' p : FockIdx n, ((rSeq k : ℂ) ^ p.1) * ⟪b p, (A ∘L weylCLM w) (b p)⟫_ℂ := fun A ↦ by
      rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hT_tc A]
      have hΓA := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
        (mem_tc.mp (gammaSeq_mem_tc n k)) A
      change (weylCLM w ∘L (gammaSeq n k ∘L A)).operatorTrace = _
      rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hΓA (weylCLM w),
        ContinuousLinearMap.comp_assoc (gammaSeq n k) A (weylCLM w),
        gammaSeq_diagonal_trace n k (A ∘L weylCLM w)]
    rw [hcomm ρ]
    refine (tendsto_tsum_of_dominated_convergence
      (summable_fockIdx_pow n (rSeq_nonneg k) (rSeq_lt_one k))
      (fun p ↦ tendsto_const_nhds.mul (hρ_lim (b p) (weylCLM w (b p))))
      (Eventually.of_forall fun m p ↦ ?_)).congr fun m ↦ (hcomm (ρSeq m)).symm
    have hb1 := b.orthonormal.1 p
    have h1 : ‖⟪b p, (ρSeq m ∘L weylCLM w) (b p)⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by
      rw [hb1, one_mul, ContinuousLinearMap.coe_comp, Function.comp_apply]
      simpa using ((ρSeq m).le_opNorm _).trans (mul_le_mul (hρ_st m).1.norm_le_one
        (((weylCLM w).le_opNorm _).trans (mul_le_mul (norm_weylCLM_le_one w) hb1.le
          (norm_nonneg _) zero_le_one)) (norm_nonneg _) zero_le_one))
    rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (rSeq_nonneg k) _)]
    exact mul_le_of_le_one_right (pow_nonneg (rSeq_nonneg k) _) h1
  have hchar_eq : ∀ w : ESp n, quantumCharFun ρ w = f w := fun w ↦ by
    have h1 : Tendsto (fun k ↦ (ρ ∘L (weylCLM w ∘L gammaSeq n k)).operatorTrace) atTop
        (𝓝 (quantumCharFun ρ w)) := by
      simp_rw [show ∀ k, (ρ ∘L (weylCLM w ∘L gammaSeq n k)).operatorTrace =
        ((ρ ∘L weylCLM w) ∘L gammaSeq n k).operatorTrace from fun _ ↦ rfl, quantumCharFun_def]
      exact tendsto_operatorTrace_comp_gammaSeq n
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
          (mem_tc.mp hρ_tc) (weylCLM w))
    have h_eq_k : ∀ k : ℕ, (ρ ∘L (weylCLM w ∘L gammaSeq n k)).operatorTrace =
        (1 / (Real.pi : ℂ) ^ n) *
          ∫ z, f z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace :=
      fun k ↦ by
        have hm_eq : ∀ m : ℕ, (ρSeq m ∘L (weylCLM w ∘L gammaSeq n k)).operatorTrace =
            (1 / (Real.pi : ℂ) ^ n) *
              ∫ z, smoothFun f (δ m) z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace
            := fun m ↦ by
          have hT_tc := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top
            (mem_tc.mp (gammaSeq_mem_tc n k)) (weylCLM w)
          rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hT_tc (ρSeq m)]
          exact operatorTrace_comp_weylIntegralCLM n hT_tc
            (smoothFun_bochner hf (hδ_pos m)).1 (hδ_pos m) (smoothFun_le hf)
        have h_int_lim : Tendsto (fun m : ℕ ↦ (1 / (Real.pi : ℂ) ^ n) *
            ∫ z, smoothFun f (δ m) z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace)
            atTop (𝓝 ((1 / (Real.pi : ℂ) ^ n) *
              ∫ z, f z * ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace)) := by
          simp_rw [fun m ↦ show (1 / (Real.pi : ℂ) ^ n) * ∫ z, smoothFun f (δ m) z *
            ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace =
            ∫ z, smoothFun f (δ m) z * Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)) *
              (approxGauss n k (w - z) : ℂ) from
              by rw [← integral_const_mul, weyl_approx_kernel_eq],
            show (1 / (Real.pi : ℂ) ^ n) * ∫ z, f z *
              ((weylCLM w ∘L gammaSeq n k) ∘L weylCLM (-z)).operatorTrace =
              ∫ z, f z * Complex.exp (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)) *
                (approxGauss n k (w - z) : ℂ) from
              by rw [← integral_const_mul, weyl_approx_kernel_eq]]
          refine tendsto_integral_of_dominated_convergence (fun z ↦ approxGauss n k (w - z))
            (fun m ↦ by
              have := (smoothFun_bochner hf (hδ_pos m)).1
              dsimp [approxGauss]; fun_prop)
            (approxGauss_int n k w).1 (fun m ↦ ae_of_all _ fun z ↦ by
              rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
                Real.norm_of_nonneg (approxGauss_nonneg n k _),
                show (-Complex.I * ((⟪-z, w⟫_ℂ).im : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
              refine mul_le_of_le_one_left (approxGauss_nonneg n k _)
                ((smoothFun_le hf z).trans ?_)
              have hnonpos : -(δ m * ‖z‖ ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
              simpa [neg_mul] using Real.exp_le_one_iff.mpr hnonpos)
            (ae_of_all _ fun z ↦ by
              have h0 : Tendsto (fun m : ℕ ↦ Real.exp (-δ m * ‖z‖ ^ 2)) atTop (𝓝 1) := by
                have hexp1 : Tendsto (fun m : ℕ ↦ Real.exp (-((1 / ((m : ℝ) + 1)) * ‖z‖ ^ 2)))
                    atTop (𝓝 (Real.exp (-(0 * ‖z‖ ^ 2)))) :=
                  Real.continuous_exp.continuousAt.tendsto.comp
                    ((((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                      (tendsto_natCast_atTop_atTop.atTop_add
                        (tendsto_const_nhds (x := (1 : ℝ))))).mul_const (‖z‖ ^ 2)).neg)
                simpa [δ] using hexp1
              have hf0 : Tendsto (fun m : ℕ ↦ smoothFun f (δ m) z) atTop (𝓝 (f z)) := by
                simpa [smoothFun] using (tendsto_const_nhds (x := f z)).mul
                  ((Complex.continuous_ofReal.tendsto 1).comp h0)
              exact (hf0.mul tendsto_const_nhds).mul tendsto_const_nhds)
        exact tendsto_nhds_unique (htr_lim k w)
          ((h_int_lim.mono_left (Ultrafilter.of_le atTop)).congr fun m ↦ (hm_eq m).symm)
    exact tendsto_nhds_unique (h1.congr h_eq_k) (tendsto_weyl_approx_id n hf.1 hf_le w)
  refine ⟨ρ, (ContinuousLinearMap.isQuantumState_iff ρ).mpr ⟨hρ_pos, hρ_tc, ?_⟩, funext hchar_eq⟩
  have hz := hchar_eq 0; rw [quantumCharFun_zero] at hz; exact hz.trans hf.2.1

/-- Uniqueness and existence of the normal quantum state representing a finite-mode quantum
Bochner function `f : EuclideanSpace ℂ (Fin n) → ℂ`. -/
theorem existsUnique_isQuantumState_quantumCharFun_eq {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsQuantumBochner f) :
    ∃! ρ : SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)),
      ρ.IsQuantumState ∧ quantumCharFun ρ = f := by
  obtain ⟨ρ, hρ, hq⟩ := (quantum_bochner f).mp hf
  exact ⟨ρ, ⟨hρ, hq⟩, fun ρ' ⟨hρ', hq'⟩ ↦
    eq_of_quantumCharFun_eq hρ'.mem_traceClass hρ.mem_traceClass (fun z ↦ by rw [hq', hq])⟩

end QuantumBochnerTheorem

end SymmetricFock

end
