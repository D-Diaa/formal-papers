/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Simplicial
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.SimplicialVolume

import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Gromov's $\ell^1$–$\ell^\infty$ Kronecker Duality and Simplicial Volume Formula

Over $\mathbb{R}$, the Kronecker evaluation pairing
$\langle \cdot, \cdot \rangle \colon H^n(X; \mathbb{R}) \times H_n(X; \mathbb{R}) \to \mathbb{R}$
combined with the bounded cohomology comparison homomorphism
$c^n \colon H_b^n(X; \mathbb{R}) \to H^n(X; \mathbb{R})$ satisfies
$|\langle c^n(\alpha), \beta \rangle| \le \|\alpha\|_\infty \cdot \|\beta\|_1$. Applying the real
Hahn–Banach extension theorem produces a unit-seminorm bounded cohomology class attaining
$\|\beta\|_1$, expressing the $\ell^1$-seminorm on simplicial and singular homology—and hence
Gromov's simplicial volume $\|M\|$ of any compact oriented manifold without boundary—as the
supremum of Kronecker pairings against bounded cohomology classes of seminorm at most $1$.

## Main declarations

* `PaperLib.SSet.abs_kronecker_boundedCohomologyComparison_le`,
  `PaperLib.SSet.exists_boundedCohomology_kronecker_eq_homologyL1Seminorm`,
  `PaperLib.SSet.homologyL1Seminorm_eq_sSup_kronecker`,
  `PaperLib.SSet.homologyL1Seminorm_eq_zero_iff_forall_kronecker_eq_zero`.
* `PaperLib.SSet.realHomologyEquiv`, `PaperLib.SSet.homologyL1Seminorm_realHomologyEquiv`.
* `PaperLib.TopCat.abs_singularKronecker_boundedSingularCohomologyComparison_le`,
  `PaperLib.TopCat.exists_boundedSingularCohomology_singularKronecker_eq_homologyL1Seminorm`,
  `PaperLib.TopCat.homologyL1Seminorm_eq_sSup_singularKronecker`,
  `PaperLib.TopCat.homologyL1Seminorm_eq_zero_iff_forall_singularKronecker_eq_zero`.
* `PaperLib.HomologicalOrientation.realSingularFundamentalClass`,
  `PaperLib.HomologicalOrientation.simplicialVolume_eq_sSup_singularKronecker`,
  `PaperLib.HomologicalOrientation.simplicialVolume_eq_zero_iff_forall_singularKronecker_eq_zero`,
  `PaperLib.HomologicalOrientation.simplicialVolume_pos_of_singularKronecker_ne_zero`.
-/

public section
noncomputable section
open CategoryTheory Limits Module AlgebraicTopology
open scoped Simplicial

namespace PaperLib.SSet
section GromovDuality
variable (X : _root_.SSet.{0})

private def chainL1RealSeminorm (n : ℕ) : Seminorm ℝ ((X.chainComplex (ModuleCat.of ℝ ℝ)).X n) :=
  Seminorm.ofSMulLE (X.chainL1Norm (k := ℝ) (V := ℝ) (n := n))
    X.chainL1Norm_zero X.chainL1Norm_add_le fun r _ ↦ by
      rw [_root_.SSet.chainL1Norm_def, _root_.SSet.chainL1Norm_def, map_smul,
        Finsupp.sum_of_support_subset (r • _) Finsupp.support_smul _ (fun _ _ ↦ norm_zero),
        Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, le_rfl]

private def homologyL1RealSeminorm (n : ℕ) :
    Seminorm ℝ (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ) :=
  Seminorm.ofSMulLE X.homologyL1Seminorm X.homologyL1Seminorm_zero X.homologyL1Seminorm_add_le
    fun r β ↦ X.le_mul_homologyL1Seminorm (norm_nonneg r) fun z hz ↦
      (X.homologyL1Seminorm_le_chainL1Norm (r • z) (by rw [map_smul, hz])).trans_eq
        (by rw [map_smul]; exact map_smul_eq_mul (chainL1RealSeminorm X n) r _)

private lemma abs_cochain_apply_le_chainL1Norm {n : ℕ} (φ : (cochainComplex X ℝ ℝ).X n) {C : ℝ}
    (hφ : ∀ σ : X _⦋n⦌, ‖cochainEval X σ φ‖ ≤ C)
    (c : (X.chainComplex (ModuleCat.of ℝ ℝ)).X n) :
    |ConcreteCategory.hom (X := (X.chainComplex (ModuleCat.of ℝ ℝ)).X n)
      (Y := ModuleCat.of ℝ ℝ) φ c| ≤ C * X.chainL1Norm c := by
  classical
  let L : (X.chainComplex (ModuleCat.of ℝ ℝ)).X n →ₗ[ℝ] ℝ :=
    ConcreteCategory.hom (X := (X.chainComplex (ModuleCat.of ℝ ℝ)).X n) (Y := ModuleCat.of ℝ ℝ) φ
  change |L c| ≤ C * X.chainL1Norm c; let e := X.chainsLinearEquivFinsupp (k := ℝ) ℝ n
  rw [← e.symm_apply_apply c, _root_.SSet.chainL1Norm_def, e.apply_symm_apply]; generalize e c = f
  induction f using Finsupp.induction with
  | zero => simp
  | single_add σ v f hσ hv ih =>
    have hdisj : Disjoint (Finsupp.single σ v).support f.support := by
      rw [Finsupp.support_single σ hv, Finset.disjoint_singleton_left]; exact hσ
    rw [Finsupp.sum_add_index_of_disjoint hdisj,
      Finsupp.sum_single_index (h := fun _ x ↦ ‖x‖) norm_zero, mul_add, map_add, map_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    have h1 : e.symm (Finsupp.single σ v) = v • X.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ 1 := by
      dsimp [e]; rw [_root_.SSet.chainsLinearEquivFinsupp_symm_single,
        ← map_smul (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom v (1 : ℝ), smul_eq_mul, mul_one]
    rw [h1, L.map_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [cochainEval_def] using hφ σ) (abs_nonneg v)

/-- **Gromov's `ℓ¹`–`ℓ∞` Kronecker duality inequality**: `|⟨c^n(α), β⟩| ≤ ‖α‖_∞ · ‖β‖_1`. -/
theorem abs_kronecker_boundedCohomologyComparison_le (n : ℕ) (α : boundedCohomology X ℝ ℝ n)
    (β : (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ)) :
    |TauCeti.ChainComplex.kronecker ℝ (X.chainComplex (ModuleCat.of ℝ ℝ)) (ModuleCat.of ℝ ℝ) n
      (boundedCohomologyComparison X ℝ ℝ n α) β| ≤
      boundedCohomologySeminorm X α * X.homologyL1Seminorm β := by
  rw [mul_comm]
  refine le_mul_boundedCohomologySeminorm X (X.homologyL1Seminorm_nonneg β) fun zφ hzφ ↦ ?_
  rw [mul_comm]; refine X.le_mul_homologyL1Seminorm
    (cochainSupSeminorm_nonneg X n ((boundedCochainComplex X ℝ ℝ).iCycles n zφ).1) fun zc hzc ↦ ?_
  subst hzφ hzc; rw [boundedCohomologyComparison_def,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    TauCeti.ChainComplex.kronecker_homologyπ_homologyπ,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, boundedCochainInclusion_f_apply]
  exact abs_cochain_apply_le_chainL1Norm X _
    (norm_cochainEval_le_cochainSupSeminorm X
      ((mem_boundedCochainSubmodule X ℝ ℝ).1 ((boundedCochainComplex X ℝ ℝ).iCycles n zφ).2)) _

private lemma exists_dual_attaining_homologyL1Seminorm (n : ℕ)
    (β : (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ)) :
    ∃ g : (X.chainComplex (ModuleCat.of ℝ ℝ)).X n →ₗ[ℝ] ℝ, (∀ c, |g c| ≤ X.chainL1Norm c) ∧
      (∀ w, g ((X.chainComplex (ModuleCat.of ℝ ℝ)).d (n + 1) n w) = 0) ∧
      ∀ z : (X.chainComplex (ModuleCat.of ℝ ℝ)).cycles n,
        (X.chainComplex (ModuleCat.of ℝ ℝ)).homologyπ n z = β →
          g ((X.chainComplex (ModuleCat.of ℝ ℝ)).iCycles n z) = X.homologyL1Seminorm β := by
  let K := X.chainComplex (ModuleCat.of ℝ ℝ); let pH := homologyL1RealSeminorm X n
  by_cases hd : X.homologyL1Seminorm β = 0
  · exact ⟨0, fun _ ↦ by simp [X.chainL1Norm_nonneg], fun _ ↦ rfl, fun _ _ ↦ by simp [hd]⟩
  · have hβ0 : β ≠ 0 := fun h0 ↦ hd (by rw [h0, X.homologyL1Seminorm_zero])
    let eβ := LinearEquiv.toSpanNonzeroSingleton ℝ _ β hβ0
    let f₀ : Submodule.span ℝ {β} →ₗ[ℝ] ℝ := pH β • eβ.symm.toLinearMap
    have hf₀_self : f₀ ⟨β, Submodule.mem_span_singleton_self β⟩ = pH β := by
      have h1 : eβ.symm ⟨β, Submodule.mem_span_singleton_self β⟩ = (1 : ℝ) :=
        eβ.symm_apply_eq.2 (Subtype.ext (one_smul ℝ β).symm)
      change pH β * eβ.symm ⟨β, Submodule.mem_span_singleton_self β⟩ = pH β; rw [h1, mul_one]
    have hf₀_le (y : Submodule.span ℝ {β}) : f₀ y ≤ pH y := by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 y.2
      rw [show y = t • ⟨β, Submodule.mem_span_singleton_self β⟩ from Subtype.ext ht.symm,
        map_smul, Submodule.coe_smul, map_smul_eq_mul, Real.norm_eq_abs, hf₀_self, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self t) (apply_nonneg pH β)
    obtain ⟨ℓ, hℓ_ext, hℓ_norm⟩ := Module.Dual.exists_extension_of_le_seminorm_real _ f₀ hf₀_le
    let eZ := LinearEquiv.ofInjective (K.iCycles n).hom (K.moduleCat_iCycles_injective n)
    have heZ (z : K.cycles n) : eZ.symm ⟨(K.iCycles n).hom z, z, rfl⟩ = z :=
      eZ.symm_apply_eq.2 rfl
    let fZ : LinearMap.range (K.iCycles n).hom →ₗ[ℝ] ℝ :=
      (ℓ.comp (K.homologyπ n).hom).comp eZ.symm.toLinearMap
    have hfZ_le (y : LinearMap.range (K.iCycles n).hom) : fZ y ≤ chainL1RealSeminorm X n y := by
      obtain ⟨z, hz⟩ := y.2
      rw [show y = ⟨(K.iCycles n).hom z, z, rfl⟩ from Subtype.ext hz.symm]
      change ℓ (K.homologyπ n (eZ.symm ⟨(K.iCycles n).hom z, z, rfl⟩)) ≤ _; rw [heZ]
      exact (le_abs_self _).trans ((hℓ_norm _).trans (X.homologyL1Seminorm_le_chainL1Norm z rfl))
    obtain ⟨g, hg_ext, hg_norm⟩ := Module.Dual.exists_extension_of_le_seminorm_real _ fZ hfZ_le
    have hg_z (z : K.cycles n) : g (K.iCycles n z) = ℓ (K.homologyπ n z) :=
      (hg_ext ⟨(K.iCycles n).hom z, z, rfl⟩).trans
        (by change ℓ (K.homologyπ n (eZ.symm _)) = _; rw [heZ])
    refine ⟨g, hg_norm, fun w ↦ ?_, fun z hz ↦ ?_⟩
    · rw [← K.moduleCat_iCycles_toCycles_apply, hg_z,
        ← ModuleCat.comp_apply (K.toCycles (n + 1) n), K.toCycles_comp_homologyπ]; simp
    · rw [hg_z, hz]; exact (hℓ_ext ⟨β, Submodule.mem_span_singleton_self β⟩).trans hf₀_self

/-- **Hahn–Banach attainment for Gromov duality**: every `β ∈ H_n(X; ℝ)` admits `α ∈ H_b^n(X; ℝ)`
with `‖α‖_∞ ≤ 1` and `⟨c^n(α), β⟩ = ‖β‖_1`. -/
theorem exists_boundedCohomology_kronecker_eq_homologyL1Seminorm (n : ℕ)
    (β : (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ)) :
    ∃ α : boundedCohomology X ℝ ℝ n, boundedCohomologySeminorm X α ≤ 1 ∧
      TauCeti.ChainComplex.kronecker ℝ (X.chainComplex (ModuleCat.of ℝ ℝ)) (ModuleCat.of ℝ ℝ) n
        (boundedCohomologyComparison X ℝ ℝ n α) β = X.homologyL1Seminorm β := by
  obtain ⟨g, hg_norm, hg_d, hg_val⟩ := exists_dual_attaining_homologyL1Seminorm X n β
  let φ₀ : (cochainComplex X ℝ ℝ).X n := ModuleCat.ofHom g
  have hφ₀_le (σ : X _⦋n⦌) : ‖cochainEval X σ φ₀‖ ≤ 1 := by
    have h1 := hg_norm (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ (1 : ℝ))
    rw [X.chainL1Norm_ιChainComplex, norm_one] at h1
    rw [cochainEval_def, Real.norm_eq_abs]; exact h1
  have hφ₀_bdd : IsBoundedCochain X n φ₀ := (isBoundedCochain_iff X n φ₀).2 ⟨1, zero_le_one, hφ₀_le⟩
  let φb : (boundedCochainComplex X ℝ ℝ).X n :=
    ⟨φ₀, (mem_boundedCochainSubmodule X ℝ ℝ).2 hφ₀_bdd⟩
  have hφb_d : (boundedCochainComplex X ℝ ℝ).d n (n + 1) φb = 0 := by
    apply Subtype.ext; rw [boundedCochainComplex_d_val X ℝ ℝ n (n + 1) φb]
    refine cochain_ext fun τ ↦ ?_
    change cochainEval X τ ((cochainComplex X ℝ ℝ).d n (n + 1) φ₀) =
      cochainEval X τ (0 : (cochainComplex X ℝ ℝ).X (n + 1))
    rw [cochainEval_def, cochainEval_zero]
    exact hg_d (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) τ (1 : ℝ))
  let zb := (boundedCochainComplex X ℝ ℝ).moduleCatCyclesMk φb (n + 1)
    (CochainComplex.next ℕ n) hφb_d
  have hiz : ((boundedCochainComplex X ℝ ℝ).iCycles n zb).1 = φ₀ :=
    congrArg Subtype.val ((boundedCochainComplex X ℝ ℝ).iCycles_moduleCatCyclesMk n
      φb (n + 1) (CochainComplex.next ℕ n) hφb_d)
  refine ⟨(boundedCochainComplex X ℝ ℝ).homologyπ n zb,
    (boundedCohomologySeminorm_le_cochainSupSeminorm X zb rfl).trans ?_, ?_⟩
  · rw [hiz, cochainSupSeminorm_le_iff X hφ₀_bdd zero_le_one]; exact hφ₀_le
  · obtain ⟨zc, rfl⟩ := (X.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_homologyπ_surjective n β
    rw [boundedCohomologyComparison_def, HomologicalComplex.moduleCat_homologyMap_homologyπ,
      TauCeti.ChainComplex.kronecker_homologyπ_homologyπ,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, boundedCochainInclusion_f_apply, hiz]
    exact hg_val zc rfl

/-- **Gromov's exact `ℓ¹`–`ℓ∞` duality formula**: `‖β‖_1 = sup_{‖α‖_∞ ≤ 1} |⟨c^n(α), β⟩|`. -/
theorem homologyL1Seminorm_eq_sSup_kronecker (n : ℕ)
    (β : (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ)) :
    X.homologyL1Seminorm β = sSup ((fun α : boundedCohomology X ℝ ℝ n ↦
      |TauCeti.ChainComplex.kronecker ℝ (X.chainComplex (ModuleCat.of ℝ ℝ))
        (ModuleCat.of ℝ ℝ) n (boundedCohomologyComparison X ℝ ℝ n α) β|) ''
      Set.ofPred (fun α : boundedCohomology X ℝ ℝ n ↦ boundedCohomologySeminorm X α ≤ 1)) := by
  obtain ⟨α₀, hα₀_le, hα₀_eq⟩ :=
    exists_boundedCohomology_kronecker_eq_homologyL1Seminorm X n β
  have hbound (α : boundedCohomology X ℝ ℝ n) (hα : boundedCohomologySeminorm X α ≤ 1) :
      |TauCeti.ChainComplex.kronecker ℝ (X.chainComplex (ModuleCat.of ℝ ℝ))
        (ModuleCat.of ℝ ℝ) n (boundedCohomologyComparison X ℝ ℝ n α) β| ≤
        X.homologyL1Seminorm β :=
    (abs_kronecker_boundedCohomologyComparison_le X n α β).trans
      ((mul_le_mul_of_nonneg_right hα (X.homologyL1Seminorm_nonneg β)).trans_eq (one_mul _))
  have hbdd : BddAbove ((fun α : boundedCohomology X ℝ ℝ n ↦
      |TauCeti.ChainComplex.kronecker ℝ (X.chainComplex (ModuleCat.of ℝ ℝ))
        (ModuleCat.of ℝ ℝ) n (boundedCohomologyComparison X ℝ ℝ n α) β|) ''
      Set.ofPred (fun α : boundedCohomology X ℝ ℝ n ↦ boundedCohomologySeminorm X α ≤ 1)) :=
    ⟨X.homologyL1Seminorm β, fun _ ⟨α, hα, h⟩ ↦ h ▸ hbound α hα⟩
  refine le_antisymm ?_ (csSup_le ⟨_, ⟨α₀, hα₀_le, rfl⟩⟩ fun _ ⟨α, hα, h⟩ ↦ h ▸ hbound α hα)
  rw [← abs_of_nonneg (X.homologyL1Seminorm_nonneg β), ← hα₀_eq]
  exact le_csSup hbdd ⟨α₀, hα₀_le, rfl⟩

/-- Vanishing criterion: `‖β‖_1 = 0` iff every bounded cohomology class pairs trivially with `β`. -/
theorem homologyL1Seminorm_eq_zero_iff_forall_kronecker_eq_zero (n : ℕ)
    (β : (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ)) :
    X.homologyL1Seminorm β = 0 ↔ ∀ α : boundedCohomology X ℝ ℝ n,
      TauCeti.ChainComplex.kronecker ℝ (X.chainComplex (ModuleCat.of ℝ ℝ)) (ModuleCat.of ℝ ℝ) n
        (boundedCohomologyComparison X ℝ ℝ n α) β = 0 := by
  refine ⟨fun h0 α ↦ ?_, fun hall ↦ ?_⟩
  · have hle := abs_kronecker_boundedCohomologyComparison_le X n α β
    rw [h0, mul_zero, abs_nonpos_iff] at hle; exact hle
  · obtain ⟨α, -, hα⟩ := exists_boundedCohomology_kronecker_eq_homologyL1Seminorm X n β
    rw [← hα, hall α]
end GromovDuality

section RealHomologyEquiv
private def realChainIntEquiv (X : _root_.SSet.{0}) (n : ℕ) :
    ((X.chainComplex (ModuleCat.of ℝ ℝ)).X n) ≃ₗ[ℤ] ((X.chainComplex (ModuleCat.of ℤ ℝ)).X n) :=
  ((X.chainsLinearEquivFinsupp (k := ℝ) ℝ n).restrictScalars ℤ).trans
    (X.chainsLinearEquivFinsupp (k := ℤ) ℝ n).symm

private lemma realChainIntEquiv_ι (X : _root_.SSet.{0}) {n : ℕ} (σ : X _⦋n⦌) (v : ℝ) :
    realChainIntEquiv X n (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ v) =
      X.ιChainComplex (R := ModuleCat.of ℤ ℝ) σ v := by
  change (X.chainsLinearEquivFinsupp (k := ℤ) ℝ n).symm
    (X.chainsLinearEquivFinsupp (k := ℝ) ℝ n (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ v)) = _
  rw [X.chainsLinearEquivFinsupp_ιChainComplex (k := ℝ) σ v,
    X.chainsLinearEquivFinsupp_symm_single (k := ℤ) σ v]

private lemma chainL1Norm_realChainIntEquiv (X : _root_.SSet.{0}) {n : ℕ}
    (c : (X.chainComplex (ModuleCat.of ℝ ℝ)).X n) :
    X.chainL1Norm (realChainIntEquiv X n c) = X.chainL1Norm c := by
  simp [_root_.SSet.chainL1Norm_def, realChainIntEquiv, LinearEquiv.restrictScalars_apply]

private lemma realChainIntEquiv_comm_d (X : _root_.SSet.{0}) (i j : ℕ)
    (c : (X.chainComplex (ModuleCat.of ℝ ℝ)).X i) :
    (X.chainComplex (ModuleCat.of ℤ ℝ)).d i j (realChainIntEquiv X i c) =
      realChainIntEquiv X j ((X.chainComplex (ModuleCat.of ℝ ℝ)).d i j c) := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · simp only [ComplexShape.down_Rel] at hij; subst hij
    let e1 := X.chainsLinearEquivFinsupp (k := ℝ) ℝ (j + 1)
    rw [← e1.symm_apply_apply c]; generalize e1 c = f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single τ v =>
      dsimp [e1]; rw [_root_.SSet.chainsLinearEquivFinsupp_symm_single, realChainIntEquiv_ι,
        ← ConcreteCategory.comp_apply, _root_.SSet.ιChainComplex_d, ← ConcreteCategory.comp_apply,
        _root_.SSet.ιChainComplex_d]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change (-1 : ℤ) ^ (idx : ℕ) • X.ιChainComplex (R := ModuleCat.of ℤ ℝ) (X.δ idx τ) v =
        (-1 : ℤ) ^ (idx : ℕ) • realChainIntEquiv X j
          (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) (X.δ idx τ) v)
      rw [realChainIntEquiv_ι]
  · rw [(X.chainComplex (ModuleCat.of ℤ ℝ)).shape i j hij,
      (X.chainComplex (ModuleCat.of ℝ ℝ)).shape i j hij]; simp

private def mapHomologyOfChainEquiv {R S : Type} [CommRing R] [CommRing S]
    {K : ChainComplex (ModuleCat.{0} R) ℕ} {L : ChainComplex (ModuleCat.{0} S) ℕ} (n : ℕ)
    (e : ∀ i, K.X i ≃+ L.X i) (he : ∀ i j c, L.d i j (e i c) = e j (K.d i j c)) :
    K.homology n →+ L.homology n :=
  let fc : K.cycles n →+ L.homology n :=
    { toFun z := L.homologyπ n (L.moduleCatCyclesMk (e n (K.iCycles n z))
        ((ComplexShape.down ℕ).next n) rfl
        (by rw [he, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero]))
      map_zero' := by
        rw [← map_zero (L.homologyπ n).hom]; congr 1; apply L.moduleCat_iCycles_injective n; simp
      map_add' _ _ := by
        rw [← map_add]; congr 1; apply L.moduleCat_iCycles_injective n; simp [map_add] }
  let hp := K.moduleCat_homologyπ_surjective n
  have h0 (z : K.cycles n) (hz : K.homologyπ n z = 0) : fc z = 0 := by
    obtain ⟨w, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n) z).1 hz
    dsimp [fc]; rw [L.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n)]
    exact ⟨e (n + 1) w, L.moduleCat_iCycles_injective n (by
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
        HomologicalComplex.iCycles_moduleCatCyclesMk,
        HomologicalComplex.moduleCat_iCycles_toCycles_apply, he])⟩
  have hc (z : K.cycles n) : fc (Function.surjInv hp (K.homologyπ n z)) = fc z :=
    sub_eq_zero.1 (map_sub fc _ _ ▸ h0 _ (by rw [map_sub, Function.surjInv_eq hp, sub_self]))
  { toFun b := fc (Function.surjInv hp b), map_zero' := by simpa using hc 0
    map_add' b₁ b₂ := by
      obtain ⟨z₁, rfl⟩ := hp b₁; obtain ⟨z₂, rfl⟩ := hp b₂
      rw [← map_add, hc, hc, hc, map_add] }

private lemma mapHomologyOfChainEquiv_homologyπ {R S : Type} [CommRing R] [CommRing S]
    {K : ChainComplex (ModuleCat.{0} R) ℕ} {L : ChainComplex (ModuleCat.{0} S) ℕ} (n : ℕ)
    (e : ∀ i, K.X i ≃+ L.X i) (he : ∀ i j c, L.d i j (e i c) = e j (K.d i j c))
    (z : K.cycles n) : mapHomologyOfChainEquiv n e he (K.homologyπ n z) =
      L.homologyπ n (L.moduleCatCyclesMk (e n (K.iCycles n z))
        ((ComplexShape.down ℕ).next n) rfl
        (by rw [he, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero])) := by
  dsimp [mapHomologyOfChainEquiv]; let hp := K.moduleCat_homologyπ_surjective n
  refine sub_eq_zero.1 ?_
  obtain ⟨w, hw⟩ := (K.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n) _).1
    (show K.homologyπ n (Function.surjInv hp (K.homologyπ n z) - z) = 0 by
      rw [map_sub, Function.surjInv_eq hp, sub_self])
  rw [← map_sub (L.homologyπ n).hom, L.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n)]
  refine ⟨e (n + 1) w, L.moduleCat_iCycles_injective n ?_⟩
  rw [map_sub, HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk, ← map_sub (e n), ← map_sub (K.iCycles n).hom,
    ← hw, HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply, he]

/-- Canonical `ℤ`-linear equivalence identifying `H_n(X; ℝ)` over `ℤ` and over `ℝ` while
preserving the `ℓ¹`-seminorm. -/
def realHomologyEquiv (X : _root_.SSet.{0}) (n : ℕ) :
    (X.homology (ModuleCat.of ℤ ℝ) n : ModuleCat.{0} ℤ) ≃ₗ[ℤ]
      (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ) :=
  have hsymm (i j : ℕ) (c : (X.chainComplex (ModuleCat.of ℤ ℝ)).X i) :
      (X.chainComplex (ModuleCat.of ℝ ℝ)).d i j ((realChainIntEquiv X i).symm c) =
        (realChainIntEquiv X j).symm ((X.chainComplex (ModuleCat.of ℤ ℝ)).d i j c) :=
    (realChainIntEquiv X j).injective (by
      rw [LinearEquiv.apply_symm_apply, ← realChainIntEquiv_comm_d, LinearEquiv.apply_symm_apply])
  AddEquiv.toIntLinearEquiv
    { toFun := mapHomologyOfChainEquiv (K := X.chainComplex (ModuleCat.of ℤ ℝ))
        (L := X.chainComplex (ModuleCat.of ℝ ℝ)) n
        (fun i ↦ (realChainIntEquiv X i).symm.toAddEquiv) hsymm
      invFun := mapHomologyOfChainEquiv (K := X.chainComplex (ModuleCat.of ℝ ℝ))
        (L := X.chainComplex (ModuleCat.of ℤ ℝ)) n
        (fun i ↦ (realChainIntEquiv X i).toAddEquiv) (realChainIntEquiv_comm_d X)
      map_add' := AddMonoidHom.map_add _
      left_inv b := by
        obtain ⟨z, rfl⟩ := (X.chainComplex (ModuleCat.of ℤ ℝ)).moduleCat_homologyπ_surjective n b
        rw [mapHomologyOfChainEquiv_homologyπ, mapHomologyOfChainEquiv_homologyπ]; congr 1
        apply (X.chainComplex (ModuleCat.of ℤ ℝ)).moduleCat_iCycles_injective n; simp
      right_inv b := by
        obtain ⟨z, rfl⟩ := (X.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_homologyπ_surjective n b
        rw [mapHomologyOfChainEquiv_homologyπ, mapHomologyOfChainEquiv_homologyπ]; congr 1
        apply (X.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_iCycles_injective n; simp }

/-- `PaperLib.SSet.realHomologyEquiv` preserves the `ℓ¹`-seminorm on simplicial homology. -/
@[simp] theorem homologyL1Seminorm_realHomologyEquiv (X : _root_.SSet.{0}) (n : ℕ)
    (β : (X.homology (ModuleCat.of ℤ ℝ) n : ModuleCat.{0} ℤ)) :
    X.homologyL1Seminorm (realHomologyEquiv X n β) = X.homologyL1Seminorm β := by
  have hsymm (i j : ℕ) (c : (X.chainComplex (ModuleCat.of ℤ ℝ)).X i) :
      (X.chainComplex (ModuleCat.of ℝ ℝ)).d i j ((realChainIntEquiv X i).symm c) =
        (realChainIntEquiv X j).symm ((X.chainComplex (ModuleCat.of ℤ ℝ)).d i j c) :=
    (realChainIntEquiv X j).injective (by
      rw [LinearEquiv.apply_symm_apply, ← realChainIntEquiv_comm_d, LinearEquiv.apply_symm_apply])
  refine le_antisymm (X.le_homologyL1Seminorm fun z hz ↦ ?_) (X.le_homologyL1Seminorm fun z hz ↦ ?_)
  · let z' := (X.chainComplex (ModuleCat.of ℝ ℝ)).moduleCatCyclesMk
      ((realChainIntEquiv X n).symm ((X.chainComplex (ModuleCat.of ℤ ℝ)).iCycles n z))
      ((ComplexShape.down ℕ).next n) rfl
      (by rw [hsymm, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero])
    have hπ : (X.chainComplex (ModuleCat.of ℝ ℝ)).homologyπ n z' = realHomologyEquiv X n β := by
      rw [← hz, realHomologyEquiv]; dsimp [AddEquiv.toIntLinearEquiv]
      exact (mapHomologyOfChainEquiv_homologyπ (K := X.chainComplex (ModuleCat.of ℤ ℝ))
        (L := X.chainComplex (ModuleCat.of ℝ ℝ)) n
        (fun i ↦ (realChainIntEquiv X i).symm.toAddEquiv) hsymm z).symm
    refine (X.homologyL1Seminorm_le_chainL1Norm z' hπ).trans_eq ?_
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, ← chainL1Norm_realChainIntEquiv X]
    exact congrArg X.chainL1Norm (LinearEquiv.apply_symm_apply (realChainIntEquiv X n) _)
  · let z' := (X.chainComplex (ModuleCat.of ℤ ℝ)).moduleCatCyclesMk
      (realChainIntEquiv X n ((X.chainComplex (ModuleCat.of ℝ ℝ)).iCycles n z))
      ((ComplexShape.down ℕ).next n) rfl
      (by rw [realChainIntEquiv_comm_d X, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero])
    have hπ : (X.chainComplex (ModuleCat.of ℤ ℝ)).homologyπ n z' = β := by
      have h1 : (realHomologyEquiv X n).symm ((X.chainComplex (ModuleCat.of ℝ ℝ)).homologyπ n z) =
          β := (congrArg _ hz).trans (LinearEquiv.symm_apply_apply _ β)
      rw [← h1, realHomologyEquiv]; dsimp [AddEquiv.toIntLinearEquiv]
      exact (mapHomologyOfChainEquiv_homologyπ (K := X.chainComplex (ModuleCat.of ℝ ℝ))
        (L := X.chainComplex (ModuleCat.of ℤ ℝ)) n
        (fun i ↦ (realChainIntEquiv X i).toAddEquiv) (realChainIntEquiv_comm_d X) z).symm
    refine (X.homologyL1Seminorm_le_chainL1Norm z' hπ).trans_eq ?_
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; exact chainL1Norm_realChainIntEquiv X _

/-- The inverse of `PaperLib.SSet.realHomologyEquiv` preserves the `ℓ¹`-seminorm. -/
@[simp] theorem homologyL1Seminorm_realHomologyEquiv_symm (X : _root_.SSet.{0}) (n : ℕ)
    (β : (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ)) :
    X.homologyL1Seminorm ((realHomologyEquiv X n).symm β) = X.homologyL1Seminorm β := by
  simpa using (homologyL1Seminorm_realHomologyEquiv X n ((realHomologyEquiv X n).symm β)).symm
end RealHomologyEquiv
end PaperLib.SSet

namespace PaperLib.TopCat
section SingularGromovDuality
variable (X : _root_.TopCat.{0}) (n : ℕ)

/-- Singular Kronecker duality inequality: `|⟨c^n(α), β⟩| ≤ ‖α‖_∞ · ‖β‖_1`. -/
theorem abs_singularKronecker_boundedSingularCohomologyComparison_le
    (α : boundedSingularCohomology X ℝ ℝ n)
    (β : (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj X)) :
    |X.singularKronecker ℝ n (boundedSingularCohomologyComparison X ℝ ℝ n α) β| ≤
      boundedSingularCohomologySeminorm X α *
        (_root_.TopCat.toSSet.obj X).homologyL1Seminorm β := by
  rw [_root_.TopCat.singularKronecker_def]
  exact PaperLib.SSet.abs_kronecker_boundedCohomologyComparison_le
    (_root_.TopCat.toSSet.obj X) n α β

/-- Hahn–Banach attainment for singular homology over `ℝ`. -/
theorem exists_boundedSingularCohomology_singularKronecker_eq_homologyL1Seminorm
    (β : (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj X)) :
    ∃ α : boundedSingularCohomology X ℝ ℝ n, boundedSingularCohomologySeminorm X α ≤ 1 ∧
      X.singularKronecker ℝ n (boundedSingularCohomologyComparison X ℝ ℝ n α) β =
        (_root_.TopCat.toSSet.obj X).homologyL1Seminorm β := by
  rw [_root_.TopCat.singularKronecker_def]
  exact PaperLib.SSet.exists_boundedCohomology_kronecker_eq_homologyL1Seminorm
    (_root_.TopCat.toSSet.obj X) n β

/-- Gromov's exact `ℓ¹`–`ℓ∞` duality formula on topological spaces. -/
theorem homologyL1Seminorm_eq_sSup_singularKronecker
    (β : (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj X)) :
    (_root_.TopCat.toSSet.obj X).homologyL1Seminorm β = sSup
      ((fun α : boundedSingularCohomology X ℝ ℝ n ↦
        |X.singularKronecker ℝ n (boundedSingularCohomologyComparison X ℝ ℝ n α) β|) ''
      Set.ofPred (fun α : boundedSingularCohomology X ℝ ℝ n ↦
        boundedSingularCohomologySeminorm X α ≤ 1)) := by
  rw [_root_.TopCat.singularKronecker_def]
  exact PaperLib.SSet.homologyL1Seminorm_eq_sSup_kronecker (_root_.TopCat.toSSet.obj X) n β

/-- On any topological space `X`, a real singular homology class `β ∈ H_n(X; ℝ)` has `ℓ¹`-seminorm
`0` if and only if every bounded singular cohomology class pairs trivially with `β`. -/
theorem homologyL1Seminorm_eq_zero_iff_forall_singularKronecker_eq_zero
    (β : (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj X)) :
    (_root_.TopCat.toSSet.obj X).homologyL1Seminorm β = 0 ↔
      ∀ α : boundedSingularCohomology X ℝ ℝ n,
        X.singularKronecker ℝ n (boundedSingularCohomologyComparison X ℝ ℝ n α) β = 0 := by
  rw [_root_.TopCat.singularKronecker_def]
  exact PaperLib.SSet.homologyL1Seminorm_eq_zero_iff_forall_kronecker_eq_zero
    (_root_.TopCat.toSSet.obj X) n β
end SingularGromovDuality
end PaperLib.TopCat

namespace PaperLib.HomologicalOrientation
section SimplicialVolumeDuality
variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hn : finrank ℝ E = n) [CompactSpace M]

/-- The real fundamental class `[M]_ℝ ∈ H_n(M; ℝ)` of `(M, o)` as an `ℝ`-homology class. -/
def realSingularFundamentalClass :
    (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj
      (_root_.TopCat.of M)) :=
  PaperLib.SSet.realHomologyEquiv (_root_.TopCat.toSSet.obj (_root_.TopCat.of M)) n
    (o.realFundamentalClass hn)

/-- Definitional characterization of `realSingularFundamentalClass` via `realHomologyEquiv`. -/
theorem realSingularFundamentalClass_def : realSingularFundamentalClass o hn =
    PaperLib.SSet.realHomologyEquiv (_root_.TopCat.toSSet.obj (_root_.TopCat.of M)) n
      (o.realFundamentalClass hn) := by rfl

/-- Reversing the orientation negates the real singular fundamental class. -/
@[simp] theorem realSingularFundamentalClass_neg :
    realSingularFundamentalClass (-o) hn = -realSingularFundamentalClass o hn := by
  rw [realSingularFundamentalClass_def, realSingularFundamentalClass_def,
    TauCeti.HomologicalOrientation.realFundamentalClass_neg, map_neg]; rfl

/-- The `ℓ¹`-seminorm of the real singular fundamental class equals the simplicial volume. -/
@[simp] theorem homologyL1Seminorm_realSingularFundamentalClass :
    (_root_.TopCat.toSSet.obj (_root_.TopCat.of M)).homologyL1Seminorm
        (realSingularFundamentalClass o hn) =
      o.simplicialVolume hn := by
  rw [realSingularFundamentalClass_def, PaperLib.SSet.homologyL1Seminorm_realHomologyEquiv,
    o.simplicialVolume_def]

/-- **Gromov's simplicial volume duality formula**: `‖M‖ = sup_{‖α‖_∞ ≤ 1} |⟨c^n(α), [M]_ℝ⟩|`. -/
theorem simplicialVolume_eq_sSup_singularKronecker : o.simplicialVolume hn =
    sSup ((fun α : PaperLib.TopCat.boundedSingularCohomology (_root_.TopCat.of M) ℝ ℝ n ↦
      |(_root_.TopCat.of M).singularKronecker ℝ n
        (PaperLib.TopCat.boundedSingularCohomologyComparison (_root_.TopCat.of M) ℝ ℝ n α)
        (realSingularFundamentalClass o hn)|) ''
      Set.ofPred (fun α : PaperLib.TopCat.boundedSingularCohomology (_root_.TopCat.of M) ℝ ℝ n ↦
        PaperLib.TopCat.boundedSingularCohomologySeminorm (_root_.TopCat.of M) α ≤ 1)) := by
  rw [← homologyL1Seminorm_realSingularFundamentalClass o hn]
  exact PaperLib.TopCat.homologyL1Seminorm_eq_sSup_singularKronecker (_root_.TopCat.of M) n _

/-- `‖M‖ = 0` iff every bounded singular cohomology class pairs trivially with `[M]_ℝ`. -/
theorem simplicialVolume_eq_zero_iff_forall_singularKronecker_eq_zero :
    o.simplicialVolume hn = 0 ↔
      ∀ α : PaperLib.TopCat.boundedSingularCohomology (_root_.TopCat.of M) ℝ ℝ n,
        (_root_.TopCat.of M).singularKronecker ℝ n
          (PaperLib.TopCat.boundedSingularCohomologyComparison (_root_.TopCat.of M) ℝ ℝ n α)
          (realSingularFundamentalClass o hn) = 0 := by
  rw [← homologyL1Seminorm_realSingularFundamentalClass o hn]
  exact PaperLib.TopCat.homologyL1Seminorm_eq_zero_iff_forall_singularKronecker_eq_zero
    (_root_.TopCat.of M) n (realSingularFundamentalClass o hn)

/-- Nonzero pairing `⟨c^n(α), [M]_ℝ⟩ ≠ 0` implies both `‖α‖_∞ > 0` and `‖M‖ > 0`. -/
theorem simplicialVolume_pos_of_singularKronecker_ne_zero
    {α : PaperLib.TopCat.boundedSingularCohomology (_root_.TopCat.of M) ℝ ℝ n}
    (hα : (_root_.TopCat.of M).singularKronecker ℝ n
      (PaperLib.TopCat.boundedSingularCohomologyComparison (_root_.TopCat.of M) ℝ ℝ n α)
      (realSingularFundamentalClass o hn) ≠ 0) :
    0 < PaperLib.TopCat.boundedSingularCohomologySeminorm (_root_.TopCat.of M) α ∧
      0 < o.simplicialVolume hn := by
  have hle := PaperLib.TopCat.abs_singularKronecker_boundedSingularCohomologyComparison_le
    (_root_.TopCat.of M) n α (realSingularFundamentalClass o hn)
  rw [homologyL1Seminorm_realSingularFundamentalClass o hn] at hle
  have hmul : 0 < PaperLib.TopCat.boundedSingularCohomologySeminorm (_root_.TopCat.of M) α *
      o.simplicialVolume hn :=
    (abs_pos.2 hα).trans_le hle
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have h0 : PaperLib.TopCat.boundedSingularCohomologySeminorm (_root_.TopCat.of M) α = 0 :=
      le_antisymm (not_lt.1 hnot)
        (PaperLib.SSet.boundedCohomologySeminorm_nonneg
          (_root_.TopCat.toSSet.obj (_root_.TopCat.of M)) α)
    rw [h0, zero_mul] at hmul; exact lt_irrefl 0 hmul
  · by_contra hnot
    have h0 := le_antisymm (not_lt.1 hnot) (o.simplicialVolume_nonneg hn)
    rw [h0, mul_zero] at hmul; exact lt_irrefl 0 hmul
end SimplicialVolumeDuality
end PaperLib.HomologicalOrientation
