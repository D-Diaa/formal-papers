module

public import PaperLib.Analysis.LocallyConvex.NormalWaveFront

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Normed.Module.Cone

/-!
# Compact Support Localization and Microlocal Uniform Order Bounds on Wave Front Spaces

This module proves the localization and uniform microlocal decay bounds needed for the web and
Mackey convergence structure of Dabrowski–Brouder's normal wave front distribution space
`WaveFrontDistribution Ω Γ` (`PaperLib.Analysis.LocallyConvex.NormalWaveFront`):

1. **Exhausting compact supports and boundedness localization**:
   `exists_compactExhaustion_testFunction` constructs an exhausting sequence of compact subsets
   `K : ℕ → Compacts E` of `Ω` with `K m ⊆ interior (K (m + 1))`, and
   `exists_loc_of_isVonNBounded` proves that every von Neumann bounded subset of `𝓓(Ω, ℝ)` is
   supported and bounded in some Fréchet step `𝓓^{⊤}_{K m}(E, ℝ)`.
2. **Countable covering triples and uniform microlocal bounds**:
   `exists_countable_disjointWaveFrontTriples` extracts a countable family of disjoint wave front
   triples `(χ_j, V_j)` covering `(Ω × (E \ {0})) \ Γ`, and
   `exists_microlocal_bound_of_uniform_order` bounds any microlocal seminorm by a single Fréchet
   step norm plus a finite linear combination of microlocal seminorms from the countable family.

## Main declarations

- `testDualBall`, `testDualBall_mem_nhds`: dyadic seminorm balls in `𝓓^{⊤}_{K}(E, ℝ)`.
- `exists_compactExhaustion_testFunction`: exhausting sequence of compact subsets of `Ω`.
- `exists_loc_of_isVonNBounded`: localization of von Neumann bounded subsets of `𝓓(Ω, ℝ)` to a
  single Fréchet step `𝓓^{⊤}_{K m}(E, ℝ)`.
- `exists_countable_disjointWaveFrontTriples`: countable covering family of disjoint wave front
  triples for closed conic wave front sets `Γ`.
- `exists_microlocal_bound_of_uniform_order`: domination of arbitrary microlocal seminorms by a
  Fréchet step and finitely many countable-family microlocal seminorms.
-/

public section

noncomputable section

open Bornology Filter Function Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology ContDiff CompactConvergenceCLM Pointwise

section DualAndBoundedLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative seminorm ball of order `k` in `𝓓^{⊤}_{K}(E, ℝ)` of radius `(1 / 2) ^ (k + 1)`. -/
def testDualBall (K : Compacts E) (k : ℕ) : Set 𝓓^{⊤}_{K}(E, ℝ) :=
  {f : 𝓓^{⊤}_{K}(E, ℝ) | ∀ i ≤ k, ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i f ≤
    (1 / 2 : ℝ) ^ (k + 1)}

omit [FiniteDimensional ℝ E] in
@[simp] theorem mem_testDualBall_iff {K : Compacts E} {k : ℕ} {f : 𝓓^{⊤}_{K}(E, ℝ)} :
    f ∈ testDualBall K k ↔
      ∀ i ≤ k, ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i f ≤ (1 / 2 : ℝ) ^ (k + 1) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
lemma testDualBall_mem_nhds (K : Compacts E) (k : ℕ) :
    testDualBall K k ∈ 𝓝 (0 : 𝓓^{⊤}_{K}(E, ℝ)) := by
  refine ((ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K).mem_nhds_iff 0 _).mpr
    ⟨Finset.Iic k, (1 / 2 : ℝ) ^ (k + 1), by positivity, fun f hf i hi ↦ ?_⟩
  rw [Seminorm.mem_ball_zero] at hf
  exact (Seminorm.le_def.mp
    (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) (Finset.mem_Iic.mpr hi))
    f).trans hf.le


lemma exists_compactExhaustion_testFunction (Ω : Opens E) :
    ∃ (K : ℕ → Compacts E) (_hKΩ : ∀ m, (K m : Set E) ⊆ Ω),
      (∀ m, (K m : Set E) ⊆ interior (K (m + 1) : Set E)) ∧
      (∀ C : Set E, IsCompact C → C ⊆ Ω → ∃ m, C ⊆ K m) := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let L : CompactExhaustion Ω := CompactExhaustion.choice Ω
  refine ⟨fun m ↦ ⟨Subtype.val '' L m, (L.isCompact m).image continuous_subtype_val⟩,
    fun m _ ⟨x, _, hxy⟩ ↦ hxy ▸ x.2, fun m ↦ (image_mono (L.subset_interior_succ m)).trans
      ((Ω.isOpen.isOpenMap_subtype_val _ isOpen_interior).subset_interior_iff.mpr
        (image_mono interior_subset)), fun C hC hCΩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := L.exists_superset_of_isCompact
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hC (by rw [Subtype.range_coe]; exact hCΩ))
  exact ⟨m, fun x hx ↦ ⟨⟨x, hCΩ hx⟩, hm hx, rfl⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma prod_norm_le_one {i : ℕ} {v : Fin i → E}
    (hv : ∀ j, v j ∈ Metric.closedBall (0 : E) 1) : ∏ j : Fin i, ‖v j‖ ≤ 1 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have h0 := hv 0; rw [Metric.mem_closedBall, dist_zero_right] at h0
    exact (mul_le_mul_of_nonneg_right h0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans
      (by rw [one_mul]; exact ih fun j ↦ hv j.succ)

omit [FiniteDimensional ℝ E] in
private lemma continuous_eval_supportedIn (C : Compacts E) (x₀ : E) :
    Continuous fun f : 𝓓^{⊤}_{C}(E, ℝ) ↦ f x₀ := by
  let ev : 𝓓^{⊤}_{C}(E, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f x₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine continuous_of_continuousAt_zero ev ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
  refine ((ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ C).mem_nhds_iff 0 _).mpr
    ⟨{0}, ε, hε, fun f hf ↦ ?_⟩
  rw [Finset.sup_singleton, Seminorm.mem_ball_zero] at hf
  have h0 : ‖f x₀‖ ≤ ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ C 0 f := by
    let g₀ := ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ 0 f
    have heq : f x₀ = g₀ x₀ (fun _ ↦ 0) := by simp [g₀]
    rw [heq, ContDiffMapSupportedIn.seminorm_apply]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by simpa using g₀.norm_coe_le_norm x₀)
  change dist (ev f) 0 < ε; rw [dist_zero_right]; exact h0.trans_lt hf

omit [FiniteDimensional ℝ E] in
private lemma exists_support_subset_of_isVonNBounded {Ω : Opens E} (K : ℕ → Compacts E)
    (hK_int : ∀ m, (K m : Set E) ⊆ interior (K (m + 1) : Set E))
    (hK_cov : ∀ C : Set E, IsCompact C → C ⊆ Ω → ∃ m, C ⊆ K m)
    {B : Set 𝓓(Ω, ℝ)} (hB : Bornology.IsVonNBounded ℝ B) :
    ∃ m : ℕ, ∀ φ ∈ B, tsupport (φ : E → ℝ) ⊆ K m := by
  classical
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun j ↦ (hK_int j).trans interior_subset
  by_contra! hnot
  have hstep : ∀ p : ℕ × 𝓓(Ω, ℝ), ∃ (m' : ℕ) (φ' : 𝓓(Ω, ℝ)),
      p.1 < m' ∧ tsupport (p.2 : E → ℝ) ⊆ K m' ∧ φ' ∈ B ∧ ¬ tsupport (φ' : E → ℝ) ⊆ K m' := by
    rintro ⟨m, φ⟩
    obtain ⟨m₀, hm₀⟩ := hK_cov (tsupport (φ : E → ℝ)) φ.hasCompactSupport φ.tsupport_subset
    obtain ⟨φ', hφ'B, hφ'not⟩ := hnot (max (m + 1) m₀)
    exact ⟨max (m + 1) m₀, φ', by omega, hm₀.trans (hK_mono (le_max_right _ _)), hφ'B, hφ'not⟩
  obtain ⟨φ₀, hφ₀B, hφ₀not⟩ := hnot 0
  let seq : ℕ → ℕ × 𝓓(Ω, ℝ) :=
    Nat.rec (0, φ₀) fun _ prev ↦ ((hstep prev).choose, (hstep prev).choose_spec.choose)
  let m : ℕ → ℕ := fun k ↦ (seq k).1
  let φ : ℕ → 𝓓(Ω, ℝ) := fun k ↦ (seq k).2
  have hm_strict : StrictMono m :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (seq k)).choose_spec.choose_spec.1
  have hsupp_next (k) : tsupport (φ k : E → ℝ) ⊆ K (m (k + 1)) :=
    (hstep (seq k)).choose_spec.choose_spec.2.1
  have hφ_mem : ∀ k, φ k ∈ B := Nat.rec hφ₀B fun k _ ↦ (hstep (seq k)).choose_spec.choose_spec.2.2.1
  have hφ_not : ∀ k, ¬ tsupport (φ k : E → ℝ) ⊆ K (m k) :=
    Nat.rec hφ₀not fun k _ ↦ (hstep (seq k)).choose_spec.choose_spec.2.2.2
  have hx_ex : ∀ k : ℕ, ∃ x : E, x ∉ K (m k) ∧ φ k x ≠ 0 := fun k ↦ by
    obtain ⟨x, hx_supp, hxK⟩ :=
      not_subset.mp fun hsub ↦ hφ_not k ((K (m k)).isCompact.isClosed.closure_subset_iff.mpr hsub)
    exact ⟨x, hxK, hx_supp⟩
  choose x hxK hxφ_ne using hx_ex
  have hupper_zero (j k : ℕ) (hkj : k < j) : φ k (x j) = 0 := by
    by_contra hne
    exact hxK j (hK_mono (hm_strict.monotone (Nat.succ_le_of_lt hkj))
      (hsupp_next k (subset_tsupport _ hne)))
  let c : ℕ → ℝ := Nat.lt_wfRel.wf.fix fun k rec ↦
    ((k : ℝ) + 1 + ∑ j : Fin k, |rec j.1 j.2 * φ k (x j.1)|) / |φ k (x k)|
  have hc_eq : ∀ k : ℕ, c k =
      ((k : ℝ) + 1 + ∑ j : Fin k, |c j.1 * φ k (x j.1)|) / |φ k (x k)| := WellFounded.fix_eq _ _
  have hsumm : ∀ ψ : 𝓓(Ω, ℝ), Summable fun j : ℕ ↦ c j * ψ (x j) := fun ψ ↦ by
    obtain ⟨M, hM⟩ := hK_cov (tsupport (ψ : E → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset
    refine summable_of_ne_finset_zero (s := Finset.range M) fun j hj ↦ ?_
    have h0 : ψ (x j) = 0 := by
      by_contra hne
      exact hxK j (hK_mono ((not_lt.mp (Finset.mem_range.not.mp hj)).trans (hm_strict.id_le j))
        (hM (subset_tsupport _ hne)))
    rw [h0, mul_zero]
  let T_lin : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ ∑' j : ℕ, c j * ψ (x j)
      map_add' := fun _ _ ↦ by simp only [add_apply, mul_add]; exact (hsumm _).tsum_add (hsumm _)
      map_smul' := fun r ψ ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun j : ℕ ↦ c j * (r * ψ (x j))) = fun j ↦ r * (c j * ψ (x j)) from
          funext fun j ↦ by ring, tsum_mul_left] }
  have hT_cont : Continuous T_lin := by
    rw [TestFunction.continuous_iff_continuous_comp]; intro C hC
    obtain ⟨M₀, hM₀⟩ := hK_cov C C.isCompact hC
    rw [show (⇑T_lin ∘ ofSupportedIn hC) =
        fun f : 𝓓^{⊤}_{C}(E, ℝ) ↦ ∑ j ∈ Finset.range M₀, c j * f (x j) from funext fun f ↦ by
      change ∑' j : ℕ, c j * ofSupportedIn hC f (x j) = _
      rw [tsum_eq_sum (s := Finset.range M₀)]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [coe_ofSupportedIn]
      · intro j hj
        have hnotC : x j ∉ (C : Set E) := fun hxC ↦ hxK j
          (hK_mono ((not_lt.mp (Finset.mem_range.not.mp hj)).trans (hm_strict.id_le j)) (hM₀ hxC))
        simp [coe_ofSupportedIn, notMem_support.mp fun hsup ↦ hnotC (f.support_subset hsup)]]
    induction Finset.range M₀ using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_eval_supportedIn C (x a))).add ih
  obtain ⟨B_bound, hB_bound⟩ := isBounded_iff_forall_norm_le.mp
    ((NormedSpace.isVonNBounded_iff ℝ).mp (hB.image (⟨T_lin, hT_cont⟩ : 𝓓(Ω, ℝ) →L[ℝ] ℝ)))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt B_bound
  have hsum_eq : T_lin (φ K₀) = (∑ j : Fin K₀, c j.1 * φ K₀ (x j.1)) + c K₀ * φ K₀ (x K₀) := by
    change ∑' j : ℕ, c j * φ K₀ (x j) = _
    rw [tsum_eq_sum (s := Finset.range (K₀ + 1)), Finset.sum_range_succ,
      Finset.sum_fin_eq_sum_range]
    · exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by
        rw [dite_eq_left]; exact Finset.mem_range.mp hj)
    · intro j hj; rw [hupper_zero j K₀ (by have := Finset.mem_range.not.mp hj; omega), mul_zero]
  have hdiag : ((K₀ : ℝ) + 1 + ∑ j : Fin K₀, |c j.1 * φ K₀ (x j.1)|) ≤ ‖c K₀ * φ K₀ (x K₀)‖ := by
    rw [hc_eq K₀, Real.norm_eq_abs, abs_mul, abs_div, abs_abs,
      div_mul_cancel₀ _ (abs_ne_zero.mpr (hxφ_ne K₀))]
    exact le_abs_self _
  have hoff : ‖∑ j : Fin K₀, c j.1 * φ K₀ (x j.1)‖ ≤ ∑ j : Fin K₀, |c j.1 * φ K₀ (x j.1)| := by
    simpa [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin K₀))
      fun j ↦ c j.1 * φ K₀ (x j.1)
  have htri : ‖c K₀ * φ K₀ (x K₀)‖ ≤ ‖T_lin (φ K₀)‖ + ‖∑ j : Fin K₀, c j.1 * φ K₀ (x j.1)‖ := by
    rw [show c K₀ * φ K₀ (x K₀) = T_lin (φ K₀) - ∑ j : Fin K₀, c j.1 * φ K₀ (x j.1) by
      rw [hsum_eq]; ring]
    exact norm_sub_le _ _
  linarith [hB_bound (T_lin (φ K₀)) (mem_image_of_mem (⟨T_lin, hT_cont⟩ : 𝓓(Ω, ℝ) →L[ℝ] ℝ)
    (hφ_mem K₀))]

omit [FiniteDimensional ℝ E] in
private noncomputable def evalIteratedFDerivLM {F : Type*} [FunLike F E ℝ] [AddCommGroup F]
    [Module ℝ F] (hadd : ∀ f₁ f₂ : F, (⇑(f₁ + f₂) : E → ℝ) = ⇑f₁ + ⇑f₂)
    (hsmul : ∀ (r : ℝ) (f : F), (⇑(r • f) : E → ℝ) = r • ⇑f)
    (hcd : ∀ f : F, ContDiff ℝ ∞ (f : E → ℝ)) (i : ℕ) (x : E) (v : Fin i → E) : F →ₗ[ℝ] ℝ where
  toFun f := iteratedFDeriv ℝ i f x v
  map_add' f₁ f₂ := by
    rw [hadd, iteratedFDeriv_add_apply ((hcd f₁).contDiffAt.of_le (by simp))
      ((hcd f₂).contDiffAt.of_le (by simp))]; rfl
  map_smul' r f := by
    change iteratedFDeriv ℝ i (⇑(r • f)) x v = r * iteratedFDeriv ℝ i f x v
    rw [hsmul, iteratedFDeriv_const_smul_apply ((hcd f).contDiffAt.of_le (by simp))]; rfl

omit [FiniteDimensional ℝ E] in
private noncomputable def evalIteratedFDerivCLM (Ω : Opens E) (i : ℕ)
    (x : E) (v : Fin i → E) : 𝓓(Ω, ℝ) →L[ℝ] ℝ :=
  let g₀ := evalIteratedFDerivLM (F := 𝓓(Ω, ℝ)) (fun _ _ ↦ FunLike.coe_add _ _)
    (fun _ _ ↦ rfl) (fun φ ↦ φ.contDiff) i x v
  ⟨g₀, (TestFunction.continuous_iff_continuous_comp g₀).mpr fun C _ ↦ by
    let lmC := evalIteratedFDerivLM (F := 𝓓^{⊤}_{C}(E, ℝ)) (fun _ _ ↦ FunLike.coe_add _ _)
      (fun _ _ ↦ rfl) (fun g ↦ g.contDiff) i x v
    refine continuous_of_continuousAt_zero lmC ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
    let M_v : ℝ := ∏ j : Fin i, ‖v j‖
    refine ((ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ C).mem_nhds_iff 0 _).mpr
      ⟨{i}, ε / (M_v + 1), by positivity, fun g hg ↦ ?_⟩
    rw [Finset.sup_singleton, Seminorm.mem_ball_zero] at hg
    have hle := (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ (K := C) (i := i)
        (f := g) (x := x)) (by positivity : 0 ≤ M_v))
    change dist (lmC g) 0 < ε; rw [dist_zero_right]
    calc ‖iteratedFDeriv ℝ i g x v‖ ≤ ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ C i g * M_v := hle
      _ ≤ (ε / (M_v + 1)) * M_v := mul_le_mul_of_nonneg_right hg.le (by positivity)
      _ < (ε / (M_v + 1)) * (M_v + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)⟩

omit [FiniteDimensional ℝ E] in
private noncomputable def iteratedFDerivBallFamily (Ω : Opens E) (K : Compacts E) (i : ℕ)
    (p : {x : E // x ∈ (K : Set E)} × (Fin i → Metric.closedBall (0 : E) 1)) :
    𝓓(Ω, ℝ) →L[ℝ] ℝ :=
  evalIteratedFDerivCLM Ω i p.1.1 (fun j ↦ (p.2 j).1)

omit [FiniteDimensional ℝ E] in
private lemma exists_seminorm_bound_preimage_ofSupportedIn {Ω : Opens E} {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {B : Set 𝓓(Ω, ℝ)} (hB : Bornology.IsVonNBounded ℝ B) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓓^{⊤}_{K}(E, ℝ), ofSupportedInCLM ℝ hKΩ f ∈ B →
      ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i f < C := by
  have : BarrelledSpace ℝ 𝓓(Ω, ℝ) := barrelledSpace_testFunction Ω
  have hpt : ∀ (_ : Unit) (φ : 𝓓(Ω, ℝ)), BddAbove (range fun p :
      {x : E // x ∈ (K : Set E)} × (Fin i → Metric.closedBall (0 : E) 1) ↦
        (normSeminorm ℝ ℝ) (iteratedFDerivBallFamily Ω K i p φ)) := fun _ φ ↦ by
    have : CompactSpace {x : E // x ∈ (K : Set E)} := isCompact_iff_compactSpace.mp K.isCompact
    obtain ⟨M_φ, hM_φ⟩ := (isCompact_range
      (f := fun x : {x : E // x ∈ (K : Set E)} ↦ ‖iteratedFDeriv ℝ i φ x.1‖)
      ((φ.contDiff.continuous_iteratedFDeriv (hm := by simp)).norm.comp
        continuous_subtype_val)).bddAbove
    refine ⟨max M_φ 0, forall_mem_range.mpr fun p ↦ ?_⟩
    rw [coe_normSeminorm]
    exact ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (prod_norm_le_one fun j ↦ (p.2 j).2))).trans
      ((hM_φ (mem_range_self p.1)).trans (le_max_left _ _))
  obtain ⟨U, hU_nhds, hU_dist⟩ :=
    ((norm_withSeminorms ℝ ℝ).banach_steinhaus (𝓕 := iteratedFDerivBallFamily Ω K i) hpt)
      {p : ℝ × ℝ | dist p.1 p.2 < 1} (Metric.uniformity_basis_dist.mem_of_mem zero_lt_one)
  have hV_nhds : {φ : 𝓓(Ω, ℝ) | ∀ p, ‖iteratedFDerivBallFamily Ω K i p φ‖ < 1} ∈
      𝓝 (0 : 𝓓(Ω, ℝ)) := by
    filter_upwards [hU_nhds] with φ hφ p
    simpa [dist_zero_right] using hU_dist (a := (0, φ)) (by simpa using hφ) p
  obtain ⟨r, hr_pos, hrB⟩ := (hB hV_nhds).exists_pos
  refine ⟨r + 1, by positivity, fun f hfB' ↦ ?_⟩
  have hbound_f : ∀ x ∈ (K : Set E), ‖iteratedFDeriv ℝ i f x‖ ≤ r := fun x hxK ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound hr_pos.le fun v ↦ ?_
    by_cases hv0 : ∃ j, v j = 0
    · obtain ⟨j₀, hj₀⟩ := hv0
      simp [(iteratedFDeriv ℝ i f x).map_coord_zero j₀ hj₀,
        mul_nonneg hr_pos.le (Finset.prod_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (v j))]
    · push Not at hv0
      obtain ⟨ψ, hψV, hψ_eq⟩ := hrB r (by rw [Real.norm_of_nonneg hr_pos.le]) hfB'
      dsimp only at hψ_eq
      let w : Fin i → Metric.closedBall (0 : E) 1 := fun j ↦ ⟨‖v j‖⁻¹ • v j, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 j))]⟩
      have h_scale : iteratedFDeriv ℝ i f x v =
          (∏ j : Fin i, ‖v j‖) * iteratedFDeriv ℝ i f x (fun j ↦ (w j).1) := by
        conv_lhs => rw [show v = fun j ↦ ‖v j‖ • (w j).1 from funext fun j ↦ by
          simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv0 j))]]
        rw [(iteratedFDeriv ℝ i f x).map_smul_univ]; rfl
      rw [h_scale, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (v j))]
      have hle_r : |iteratedFDeriv ℝ i f x (fun j ↦ (w j).1)| ≤ r := by
        have hofSupp : iteratedFDeriv ℝ i (ofSupportedInCLM ℝ hKΩ f) x (fun j ↦ (w j).1) =
            iteratedFDeriv ℝ i f x (fun j ↦ (w j).1) := rfl
        have hsm : (⇑(r • ψ) : E → ℝ) = r • ⇑ψ := rfl
        rw [← hofSupp, ← hψ_eq, hsm,
          iteratedFDeriv_const_smul_apply (ψ.contDiff.contDiffAt.of_le (by simp)),
          smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le
          (by simpa [iteratedFDerivBallFamily, evalIteratedFDerivCLM, evalIteratedFDerivLM,
            Real.norm_eq_abs] using (hψV (⟨x, hxK⟩, w)).le)
      nlinarith [Finset.prod_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (v j)]
  linarith [(ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hr_pos.le i f).mpr hbound_f]

omit [FiniteDimensional ℝ E] in
lemma exists_loc_of_isVonNBounded {Ω : Opens E} (K : ℕ → Compacts E)
    (hKΩ : ∀ m, (K m : Set E) ⊆ Ω)
    (hK_int : ∀ m, (K m : Set E) ⊆ interior (K (m + 1) : Set E))
    (hK_cov : ∀ C : Set E, IsCompact C → C ⊆ Ω → ∃ m, C ⊆ K m)
    {B : Set 𝓓(Ω, ℝ)} (hB : Bornology.IsVonNBounded ℝ B) :
    ∃ (m : ℕ) (B' : Set 𝓓^{⊤}_{K m}(E, ℝ)),
      Bornology.IsVonNBounded ℝ B' ∧ B ⊆ (ofSupportedInCLM ℝ (hKΩ m)) '' B' := by
  obtain ⟨m, hm⟩ := exists_support_subset_of_isVonNBounded K hK_int hK_cov hB
  let B' : Set 𝓓^{⊤}_{K m}(E, ℝ) := {f : 𝓓^{⊤}_{K m}(E, ℝ) | ofSupportedInCLM ℝ (hKΩ m) f ∈ B}
  refine ⟨m, B', ?_, fun φ hφB ↦ ?_⟩
  · rw [(ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤
        (K m)).isVonNBounded_iff_finset_seminorm_bounded]
    intro I
    choose C hC_pos hC using exists_seminorm_bound_preimage_ofSupportedIn (hKΩ m) hB
    have hC_nonneg : 0 ≤ ∑ i ∈ I, C i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    refine ⟨(∑ i ∈ I, C i) + 1, by linarith, fun f hfB' ↦ ?_⟩
    have hsup_le : (I.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ (K m))) f ≤ ∑ i ∈ I, C i :=
      Seminorm.finset_sup_apply_le hC_nonneg fun i hi ↦
        (hC i f hfB').le.trans (Finset.single_le_sum (fun j _ ↦ (hC_pos j).le) hi)
    linarith
  · let f : 𝓓^{⊤}_{K m}(E, ℝ) :=
      ContDiffMapSupportedIn.of_support_subset φ.contDiff ((subset_tsupport _).trans (hm φ hφB))
    have hf_eq : ofSupportedInCLM ℝ (hKΩ m) f = φ := by
      ext x; simp [f, coe_ofSupportedInCLM, ContDiffMapSupportedIn.coe_of_support_subset]
    exact ⟨f, show ofSupportedInCLM ℝ (hKΩ m) f ∈ B by rwa [hf_eq], hf_eq⟩

end DualAndBoundedLocalization

section CountableCoverAndUniformMicrolocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_countable_disjointWaveFrontTriples {Ω : Opens E} {Γ : Set (E × E)}
    (hΓ : IsClosedConicWaveFront Ω Γ) :
    ∃ (χ_seq : ℕ → 𝓓(Ω, ℂ)) (V_seq : ℕ → Set E),
      (∀ j, IsDisjointWaveFrontTriple Ω Γ (χ_seq j) (V_seq j)) ∧
      ∀ (x₀ ξ₀ : E), x₀ ∈ Ω → ξ₀ ≠ 0 → (x₀, ξ₀) ∉ Γ →
        ∃ j : ℕ, χ_seq j x₀ ≠ 0 ∧ ξ₀ ∈ interior (V_seq j) := by
  classical
  let U : Set (E × E) := ((Ω : Set E) ×ˢ {0}ᶜ) \ Γ
  rcases U.eq_empty_or_nonempty with hU_empty | hU_nonempty
  · let χ_zero : 𝓓(Ω, ℂ) := 0
    have hdisj : IsDisjointWaveFrontTriple Ω Γ χ_zero (∅ : Set E) := by
      refine ⟨⟨by simp, by simp, fun _ _ _ h ↦ h.elim⟩, ?_⟩
      have : tsupport (χ_zero : E → ℂ) = ∅ := by
        rw [tsupport_eq_empty_iff]; ext x; rfl
      simp [this]
    refine ⟨fun _ ↦ χ_zero, fun _ ↦ ∅, fun _ ↦ hdisj, fun x₀ ξ₀ hx₀ hξ₀ hx₀Γ ↦ ?_⟩
    exfalso
    have hmem : (x₀, ξ₀) ∈ U := ⟨⟨hx₀, hξ₀⟩, hx₀Γ⟩
    rw [hU_empty] at hmem; exact hmem
  · have hex : ∀ p : U, ∃ (χ : 𝓓(Ω, ℂ)) (V W : Set E),
        IsDisjointWaveFrontTriple Ω Γ χ V ∧ χ p.1.1 = 1 ∧ IsOpen W ∧ p.1.2 ∈ W ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ W, t • η ∈ W) ∧ W ⊆ V :=
      fun p ↦ exists_disjointWaveFrontTriple_nhds hΓ p.2.1.1 p.2.1.2 p.2.2
    choose χ₀ V₀ W₀ hχV₀ hχ_one hWo hξW _ hWV using hex
    let O : U → Set (E × E) := fun p ↦ {x : E | χ₀ p x ≠ 0} ×ˢ W₀ p
    have hO_open : ∀ p : U, IsOpen (O p) := fun p ↦
      (isOpen_ne_fun (χ₀ p).continuous continuous_const).prod (hWo p)
    obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable O hO_open
    have hT_ne : T.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hU_nonempty
      have hp₀_mem : p₀ ∈ ⋃ p : U, O p := mem_iUnion.mpr
        ⟨⟨p₀, hp₀⟩, by simp [O, hχ_one ⟨p₀, hp₀⟩, hξW ⟨p₀, hp₀⟩]⟩
      rw [← hT_eq] at hp₀_mem
      obtain ⟨p, hpT, _⟩ := mem_iUnion₂.mp hp₀_mem
      exact ⟨p, hpT⟩
    obtain ⟨f, hf⟩ := hT_cnt.exists_eq_range hT_ne
    refine ⟨fun j ↦ χ₀ (f j), fun j ↦ V₀ (f j), fun j ↦ hχV₀ (f j),
      fun x₀ ξ₀ hx₀ hξ₀ hx₀Γ ↦ ?_⟩
    have hmem : (x₀, ξ₀) ∈ ⋃ p : U, O p := mem_iUnion.mpr
      ⟨⟨(x₀, ξ₀), ⟨⟨hx₀, hξ₀⟩, hx₀Γ⟩⟩, by simp [O, hχ_one _, hξW _]⟩
    rw [← hT_eq] at hmem
    obtain ⟨p, hpT, hpO⟩ := mem_iUnion₂.mp hmem
    have hp_range : p ∈ range f := by rwa [← hf]
    obtain ⟨j, rfl⟩ := hp_range
    exact ⟨j, hpO.1, (hWo (f j)).subset_interior_iff.mpr (hWV (f j)) hpO.2⟩

private lemma exists_const_one_add_norm_pow_mul_norm_le_of_hasSum
    {E' ι : Type*} [NormedAddCommGroup E'] {v : ι → E'} {a : ι → ℂ}
    (ha : ∀ j : ℕ, Summable fun i ↦ (1 + ‖v i‖) ^ j * ‖a i‖)
    {k : ℕ} {Γ Γ' : Set E'} {c : ℝ} (hc : 0 < c)
    (hΓ' : ∀ η ∈ Γ', Metric.closedBall η (c * ‖η‖) ⊆ Γ) {N : ℕ} :
    ∃ D ≥ 0, ∀ {F : E' → ℂ} {C₀ C₁ : ℝ}, 0 ≤ C₀ → 0 ≤ C₁ →
      (∀ ζ, ‖F ζ‖ ≤ C₀ * (1 + ‖ζ‖) ^ k) →
      (∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖F η‖ ≤ C₁) →
      ∀ η ∈ Γ', ∀ s, HasSum (fun i ↦ a i * F (η - v i)) s →
        (1 + ‖η‖) ^ N * ‖s‖ ≤
          D * (C₁ + C₀) * ∑' i, (1 + ‖v i‖) ^ (N + 2 * k) * ‖a i‖ := by
  let c' : ℝ := min c (1 / 2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hc'half : c' ≤ 1 / 2 := min_le_right _ _
  let D : ℝ := max (2 ^ N) (c'⁻¹ ^ (N + k))
  have hD : 0 ≤ D := le_max_of_le_left (by positivity)
  refine ⟨D, hD, fun {F C₀ C₁} hC₀ hC₁ hF hC₁_decay η hη s hs ↦ ?_⟩
  have hDC : 0 ≤ D * (C₁ + C₀) := by positivity
  have hterm (i : ι) :
      (1 + ‖η‖) ^ N * ‖F (η - v i)‖ ≤ D * (C₁ + C₀) * (1 + ‖v i‖) ^ (N + 2 * k) := by
    have h1 : 1 ≤ (1 + ‖v i‖) ^ (N + 2 * k) := one_le_pow₀ (by linarith [norm_nonneg (v i)])
    by_cases hv : ‖v i‖ ≤ c' * ‖η‖
    · have hmem : η - v i ∈ Γ := by
        refine hΓ' η hη (Metric.mem_closedBall.2 ?_)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hv.trans (by gcongr; exact min_le_left _ _)
      have hle : 1 + ‖η‖ ≤ 2 * (1 + ‖η - v i‖) := by
        have htri := norm_sub_norm_le η (v i)
        have hv' : ‖v i‖ ≤ (1 / 2 : ℝ) * ‖η‖ := hv.trans (mul_le_mul_of_nonneg_right hc'half
          (norm_nonneg _))
        linarith [norm_nonneg η]
      calc (1 + ‖η‖) ^ N * ‖F (η - v i)‖
          ≤ (2 * (1 + ‖η - v i‖)) ^ N * ‖F (η - v i)‖ := by gcongr
        _ = 2 ^ N * ((1 + ‖η - v i‖) ^ N * ‖F (η - v i)‖) := by rw [mul_pow]; ring
        _ ≤ 2 ^ N * C₁ := by gcongr; exact hC₁_decay _ hmem
        _ ≤ D * (C₁ + C₀) := by
            have hD1 : 2 ^ N ≤ D := le_max_left _ _
            nlinarith
        _ ≤ D * (C₁ + C₀) * (1 + ‖v i‖) ^ (N + 2 * k) := le_mul_of_one_le_right hDC h1
    · push Not at hv
      have hle : 1 + ‖η‖ ≤ c'⁻¹ * (1 + ‖v i‖) := by
        rw [le_inv_mul_iff₀ hc']
        have hc'1 : c' ≤ 1 := hc'half.trans (by norm_num)
        nlinarith [norm_nonneg η]
      have hFle : ‖F (η - v i)‖ ≤ C₀ * ((1 + ‖η‖) ^ k * (1 + ‖v i‖) ^ k) := by
        refine (hF _).trans ?_
        rw [← mul_pow]; gcongr
        nlinarith [norm_sub_le η (v i), norm_nonneg η, norm_nonneg (v i)]
      calc (1 + ‖η‖) ^ N * ‖F (η - v i)‖
          ≤ (1 + ‖η‖) ^ N * (C₀ * ((1 + ‖η‖) ^ k * (1 + ‖v i‖) ^ k)) := by gcongr
        _ = C₀ * ((1 + ‖η‖) ^ (N + k) * (1 + ‖v i‖) ^ k) := by ring
        _ ≤ C₀ * ((c'⁻¹ * (1 + ‖v i‖)) ^ (N + k) * (1 + ‖v i‖) ^ k) := by gcongr
        _ = c'⁻¹ ^ (N + k) * C₀ * (1 + ‖v i‖) ^ (N + 2 * k) := by rw [mul_pow]; ring
        _ ≤ D * (C₁ + C₀) * (1 + ‖v i‖) ^ (N + 2 * k) := by
            have hD2 : c'⁻¹ ^ (N + k) ≤ D := le_max_right _ _
            gcongr; nlinarith
  have hp : 0 < (1 + ‖η‖) ^ N := by positivity
  have hbound := hs.norm_le_of_bounded
    (((ha (N + 2 * k)).hasSum.mul_left (D * (C₁ + C₀))).div_const _) fun i ↦ by
      rw [norm_mul, le_div_iff₀ hp]
      calc ‖a i‖ * ‖F (η - v i)‖ * (1 + ‖η‖) ^ N
          = ‖a i‖ * ((1 + ‖η‖) ^ N * ‖F (η - v i)‖) := by ring
        _ ≤ ‖a i‖ * (D * (C₁ + C₀) * (1 + ‖v i‖) ^ (N + 2 * k)) := by
            gcongr ‖a i‖ * ?_; exact hterm i
        _ = D * (C₁ + C₀) * ((1 + ‖v i‖) ^ (N + 2 * k) * ‖a i‖) := by ring
  rw [le_div_iff₀ hp] at hbound
  linarith

omit [FiniteDimensional ℝ E] in
private lemma exists_smooth_quotient {Ω : Opens E} (φ ψ : 𝓓(Ω, ℂ)) {U : Set E}
    (hUo : IsOpen U) (hψU : tsupport (ψ : E → ℂ) ⊆ U) (hφU : ∀ x ∈ U, φ x ≠ 0) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ ∀ x : E, ψ x = φ x * g x := by
  classical
  let g : E → ℂ := fun x ↦ if x ∈ U then ψ x / φ x else 0
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxU : x ∈ U
    · have hinv : ContDiffAt ℝ ∞ (fun y ↦ (φ y)⁻¹) x :=
        φ.contDiff.contDiffAt.fun_inv (hφU x hxU)
      exact (ψ.contDiff.contDiffAt.mul hinv).congr_of_eventuallyEq
        (by filter_upwards [hUo.mem_nhds hxU] with y hy
            simp [g, hy, div_eq_mul_inv])
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxU (hψU h)] with y hy
      by_cases hyU : y ∈ U
      · simp [g, hyU, hy]
      · simp [g, hyU]
  · by_cases hxU : x ∈ U
    · simp [g, hxU, mul_div_cancel₀ _ (hφU x hxU)]
    · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hψU h)
      simp [g, hxU, hψx]

private lemma exists_hasSum_localFourier_fixed {Ω : Opens E} (φ ψ : 𝓓(Ω, ℂ)) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hψ : ∀ x, ψ x = φ x * g x) :
    ∃ (L : Submodule ℤ E) (a : L → ℂ),
      (∀ j : ℕ, Summable fun m : L ↦ (1 + ‖(m : E)‖) ^ j * ‖a m‖) ∧
        ∀ (T : 𝓓'(Ω, ℂ)) (η : E),
          HasSum (fun m : L ↦ a m * T.localFourier φ (η - m)) (T.localFourier ψ η) := by
  borelize E
  obtain ⟨K₁, hK₁, hφK₁, hK₁Ω⟩ :=
    exists_compact_between φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂Ω⟩ := exists_compact_between hK₁ Ω.isOpen hK₁Ω
  obtain ⟨χ₁, hχ₁, -, hχ₁1, -, hχ₁s⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_cutoff isOpen_interior hφK₁
  obtain ⟨χ₂, hχ₂, -, hχ₂1, -, hχ₂s⟩ := hK₁.exists_contDiff_cutoff isOpen_interior hK₁K₂
  let K : Compacts E := ⟨K₂, hK₂⟩
  have hKΩ : (K : Set E) ⊆ Ω := hK₂Ω
  have hχ₁φ {x : E} (hx : φ x ≠ 0) : χ₁ x = 1 := interior_subset (hχ₁1 (subset_tsupport _ hx))
  have hχ₂K₁ {x : E} (hx : x ∈ K₁) : χ₂ x = 1 := interior_subset (hχ₂1 hx)
  have hχ₁K₁ : tsupport χ₁ ⊆ K₁ := hχ₁s.trans interior_subset
  have hχ₁g : ContDiff ℝ ∞ fun x ↦ (χ₁ x : ℂ) * g x := by
    simpa [Complex.real_smul] using
      hg.contDiff_smul_of_tsupport_subset Ω.isOpen hχ₁.contDiffOn (hχ₁K₁.trans hK₁Ω)
  have hχ₂c : ContDiff ℝ ∞ fun x ↦ (χ₂ x : ℂ) := Complex.ofRealCLM.contDiff.comp hχ₂
  have hfK : support (fun x ↦ (χ₁ x : ℂ) * g x) ⊆ K₂ := fun x hx ↦
    interior_subset (hK₁K₂ (hχ₁K₁ (subset_tsupport _ (by simpa using left_ne_zero_of_mul hx))))
  have hχK : support (fun x ↦ (χ₂ x : ℂ)) ⊆ K₂ := fun x hx ↦
    interior_subset (hχ₂s (subset_tsupport _ (by simpa using hx)))
  let f : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset hχ₁g hfK
  let χ : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset hχ₂c hχK
  have hχ : EqOn χ 1 (support f) := fun x hx ↦ by
    have hx' : χ₁ x ≠ 0 := by
      simpa [f, ContDiffMapSupportedIn.coe_of_support_subset] using left_ne_zero_of_mul hx
    simp [χ, ContDiffMapSupportedIn.coe_of_support_subset, hχ₂K₁ (hχ₁K₁ (subset_tsupport _ hx'))]
  obtain ⟨L, _, _, hL⟩ := ZLattice.exists_forall_add_mem_eq_zero_of_isBounded hK₂.isBounded
  have hexp := ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L f χ
    (fun x hx ℓ h ↦ Subtype.ext (hL x hx ℓ ℓ.2 h)) hχ
  refine ⟨ZLattice.dual L, fun m ↦ (ZLattice.covolume L : ℂ)⁻¹ *
      FourierTransform.fourier (f : E → ℂ) m,
    fun j ↦ ?_, fun T η ↦ ?_⟩
  · have hdecay := ContDiffMapSupportedIn.summable_one_add_norm_pow_mul_norm_fourier
      (ZLattice.dual L) f j
    refine (hdecay.mul_left ‖(ZLattice.covolume L : ℂ)⁻¹‖).congr fun m ↦ ?_
    rw [norm_mul]; ring
  · let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L
      (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff ∘L
        ofSupportedInCLM ℂ hKΩ ∘L ContDiffMapSupportedIn.modulateCLM (-η))
    have hΛ (h : 𝓓_{K}(E, ℂ)) : Λ h = T.complexPairing
        (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff
          (ofSupportedIn hKΩ (h.modulate (-η)))) := by
      simp only [Λ, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM,
        ContDiffMapSupportedIn.modulateCLM_apply]
    have h1 : Λ f = T.localFourier ψ η := by
      rw [hΛ, Distribution.localFourier_eq_complexPairing_mul_modulate T hKΩ (φ := φ) (f := f)
        fun x ↦ ?_]
      by_cases hx : φ x = 0
      · simp [hψ, hx]
      · simp [f, ContDiffMapSupportedIn.coe_of_support_subset, hψ, hχ₁φ hx]
    have h2 (m : ZLattice.dual L) (a : ℂ) :
        Λ (a • χ.modulate m) = a * T.localFourier φ (η - m) := by
      rw [map_smul, smul_eq_mul, hΛ, ContDiffMapSupportedIn.modulate_modulate,
        Distribution.localFourier_eq_complexPairing_mul_modulate T hKΩ (φ := φ) (f := χ)
          fun x ↦ ?_, neg_sub, sub_eq_add_neg]
      by_cases hx : φ x = 0
      · simp [hx]
      · simp [χ, ContDiffMapSupportedIn.coe_of_support_subset,
          hχ₂K₁ (hφK₁.trans interior_subset (subset_tsupport _ hx))]
    have hmap := hexp.map Λ Λ.continuous
    rw [h1] at hmap
    convert hmap using 1
    ext m
    exact (h2 m _).symm

omit [FiniteDimensional ℝ E] in
private lemma exists_norm_localFourier_le_of_uniform_order {Ω : Opens E} (φ : 𝓓(Ω, ℂ))
    {C : Compacts E} (hCΩ : (C : Set E) ⊆ Ω) (hφC : tsupport (φ : E → ℂ) ⊆ C) (r₀ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (T : 𝓓'(Ω, ℂ)) {B₀ : ℝ}, 0 ≤ B₀ →
      (∀ f ∈ testDualBall C r₀, ‖T (ofSupportedInCLM ℝ hCΩ f)‖ ≤ B₀) →
      ∀ η : E, ‖T.localFourier φ η‖ ≤ M * B₀ * (1 + ‖η‖) ^ r₀ := by
  let φC : 𝓓_{C}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset φ.contDiff
    ((subset_tsupport _).trans hφC)
  let S : ℝ := ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ C r₀ φC
  let M_scl : ℝ := (2 : ℝ) ^ (r₀ + 1) * S * (2 * Real.pi) ^ r₀ + 1
  let M : ℝ := 2 * M_scl
  have hM_scl_nonneg : 0 ≤ M_scl := by positivity
  refine ⟨M, by positivity, fun T {B₀} hB₀ hT_ord η ↦ ?_⟩
  let gC : 𝓓_{C}(E, ℂ) := φC.modulate (-η)
  have hfg : ∀ x : E, φC x = φ x := fun x ↦ by
    simp [φC, ContDiffMapSupportedIn.coe_of_support_subset]
  have hlf : T.localFourier φ η = T.complexPairing (ofSupportedIn hCΩ gC) :=
    Distribution.localFourier_eq_complexPairing_modulate T hCΩ hfg η
  have hbound_part (L : ℂ →L[ℝ] ℝ) (hLnorm : ‖L‖ ≤ 1) :
      ‖T (ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM L gC))‖ ≤
        M_scl * B₀ * (1 + ‖η‖) ^ r₀ := by
    let ψL : 𝓓^{⊤}_{C}(E, ℝ) := ContDiffMapSupportedIn.postcompCLM L gC
    let K_η : ℝ := (2 : ℝ) ^ (r₀ + 1) * (S * (1 + ‖η‖) ^ r₀ * (2 * Real.pi) ^ r₀) + 1
    have hK_pos : 0 < K_η := by positivity
    have hmem_ball : (K_η⁻¹ • ψL) ∈ testDualBall C r₀ := by
      intro i hi
      have hL_eq : (ψL : 𝓓^{⊤}_{C}(E, ℝ)) = ContDiffMapSupportedIn.postcompLM L gC := rfl
      have hpost := ContDiffMapSupportedIn.seminorm_postcompLM_le (n := ⊤) (K := C) ℝ L gC
        (i := i)
      have hmod : ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ C i gC ≤
          ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ C i φC * (1 + 2 * Real.pi * ‖-η‖) ^ i :=
        ContDiffMapSupportedIn.seminorm_modulate_le φC (-η) i
      have hsup_mono : ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ C i φC ≤ S :=
        Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun j hj ↦
          Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 ((Finset.mem_Iic.1 hj).trans hi))
      have hpow1 : 1 ≤ 1 + 2 * Real.pi * ‖η‖ := by
        have := Real.pi_pos; nlinarith [norm_nonneg η]
      have h2pi : (1 + 2 * Real.pi * ‖η‖) ^ r₀ ≤ (2 * Real.pi) ^ r₀ * (1 + ‖η‖) ^ r₀ := by
        rw [← mul_pow]; gcongr; nlinarith [Real.two_le_pi, norm_nonneg η]
      have hsem_le : ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ C i ψL ≤
          S * (1 + ‖η‖) ^ r₀ * (2 * Real.pi) ^ r₀ := by
        calc ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ C i ψL
            ≤ ‖L‖ * ContDiffMapSupportedIn.seminorm ℝ E ℂ ⊤ C i gC := by
              rw [hL_eq]; exact hpost
          _ ≤ 1 * ContDiffMapSupportedIn.seminorm ℝ E ℂ ⊤ C i gC :=
              mul_le_mul_of_nonneg_right hLnorm (apply_nonneg _ _)
          _ = ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ C i gC := one_mul _
          _ ≤ S * (1 + 2 * Real.pi * ‖η‖) ^ i := by
              rw [norm_neg] at hmod
              exact hmod.trans (mul_le_mul_of_nonneg_right hsup_mono (by positivity))
          _ ≤ S * (1 + 2 * Real.pi * ‖η‖) ^ r₀ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hpow1 hi) (apply_nonneg _ _)
          _ ≤ S * ((2 * Real.pi) ^ r₀ * (1 + ‖η‖) ^ r₀) :=
              mul_le_mul_of_nonneg_left h2pi (apply_nonneg _ _)
          _ = S * (1 + ‖η‖) ^ r₀ * (2 * Real.pi) ^ r₀ := by ring
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos)]
      calc K_η⁻¹ * ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ C i ψL
          ≤ K_η⁻¹ * (S * (1 + ‖η‖) ^ r₀ * (2 * Real.pi) ^ r₀) :=
            mul_le_mul_of_nonneg_left hsem_le (inv_pos.mpr hK_pos).le
        _ ≤ K_η⁻¹ * (K_η * (1 / 2 : ℝ) ^ (r₀ + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hK_pos).le
            dsimp [K_η]
            have hinv : ((2 : ℝ) ^ (r₀ + 1)) * (1 / 2 : ℝ) ^ (r₀ + 1) = 1 := by
              rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
            have hhalf_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r₀ + 1) := by positivity
            rw [add_mul, mul_assoc ((2 : ℝ) ^ (r₀ + 1)), mul_comm _ ((1 / 2 : ℝ) ^ (r₀ + 1)),
              ← mul_assoc ((2 : ℝ) ^ (r₀ + 1)), hinv, one_mul]
            linarith
        _ = (1 / 2 : ℝ) ^ (r₀ + 1) := by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    have hT_sm : K_η⁻¹ * ‖T (ofSupportedInCLM ℝ hCΩ ψL)‖ ≤ B₀ := by
      have h1 := hT_ord (K_η⁻¹ • ψL) hmem_ball
      have h2 : T (ofSupportedInCLM ℝ hCΩ (K_η⁻¹ • ψL)) =
          K_η⁻¹ • T (ofSupportedInCLM ℝ hCΩ ψL) := by
        rw [(ofSupportedInCLM ℝ hCΩ).map_smul, map_smul]
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos)] at h1
      exact h1
    rw [inv_mul_le_iff₀ hK_pos, mul_comm] at hT_sm
    have hpow_ge : 1 ≤ (1 + ‖η‖) ^ r₀ := one_le_pow₀ (by linarith [norm_nonneg η])
    have hK_le : K_η ≤ M_scl * (1 + ‖η‖) ^ r₀ := by
      dsimp [K_η, M_scl]
      nlinarith
    calc ‖T (ofSupportedInCLM ℝ hCΩ ψL)‖ ≤ B₀ * K_η := hT_sm
      _ ≤ B₀ * (M_scl * (1 + ‖η‖) ^ r₀) := mul_le_mul_of_nonneg_left hK_le hB₀
      _ = M_scl * B₀ * (1 + ‖η‖) ^ r₀ := by ring
  have hof_post (L : ℂ →L[ℝ] ℝ) :
      TestFunction.postcompCLM (𝕜 := ℝ) L (ofSupportedIn hCΩ gC) =
        ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM L gC) := by
    ext x; rfl
  rw [hlf, Distribution.complexPairing_apply, hof_post Complex.reCLM, hof_post Complex.imCLM]
  have htri : ‖T (ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM Complex.reCLM gC)) +
      Complex.I * T (ofSupportedInCLM ℝ hCΩ
        (ContDiffMapSupportedIn.postcompCLM Complex.imCLM gC))‖ ≤
      ‖T (ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM Complex.reCLM gC))‖ +
      ‖T (ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM Complex.imCLM gC))‖ := by
    simpa [norm_mul, Complex.norm_I] using norm_add_le
      (T (ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM Complex.reCLM gC)))
      (Complex.I * T (ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM Complex.imCLM gC)))
  have hre := hbound_part Complex.reCLM Complex.reCLM_norm.le
  have him := hbound_part Complex.imCLM Complex.imCLM_norm.le
  calc ‖T (ofSupportedInCLM ℝ hCΩ (ContDiffMapSupportedIn.postcompCLM Complex.reCLM gC)) +
        Complex.I * T (ofSupportedInCLM ℝ hCΩ
          (ContDiffMapSupportedIn.postcompCLM Complex.imCLM gC))‖
      ≤ M_scl * B₀ * (1 + ‖η‖) ^ r₀ + M_scl * B₀ * (1 + ‖η‖) ^ r₀ :=
        htri.trans (add_le_add hre him)
    _ = M * B₀ * (1 + ‖η‖) ^ r₀ := by dsimp [M]; ring

omit [FiniteDimensional ℝ E] in
private lemma localFourier_finset_sum {Ω : Opens E} {ι : Type*} (T : 𝓓'(Ω, ℂ)) (s : Finset ι)
    (f : ι → 𝓓(Ω, ℂ)) (η : E) :
    T.localFourier (∑ i ∈ s, f i) η = ∑ i ∈ s, T.localFourier (f i) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Distribution.localFourier_add_cutoff, ih]

lemma exists_microlocal_bound_of_uniform_order {Ω : Opens E} {Γ : Set (E × E)}
    (K : ℕ → Compacts E) (hKΩ : ∀ m, (K m : Set E) ⊆ Ω)
    (hK_int : ∀ m, (K m : Set E) ⊆ interior (K (m + 1) : Set E))
    (hK_cov : ∀ C : Set E, IsCompact C → C ⊆ Ω → ∃ m, C ⊆ K m)
    (χ_seq : ℕ → 𝓓(Ω, ℂ)) (V_seq : ℕ → Set E)
    (hχV_seq : ∀ j, IsDisjointWaveFrontTriple Ω Γ (χ_seq j) (V_seq j))
    (hcov : ∀ (x₀ ξ₀ : E), x₀ ∈ Ω → ξ₀ ≠ 0 → (x₀, ξ₀) ∉ Γ →
      ∃ j : ℕ, χ_seq j x₀ ≠ 0 ∧ ξ₀ ∈ interior (V_seq j))
    {N : ℕ} {χ : 𝓓(Ω, ℂ)} {V : Set E} (hχV : IsDisjointWaveFrontTriple Ω Γ χ V) :
    ∃ (I : Finset ℕ) (m : ℕ), ∀ (r₀ : ℕ), ∃ (M₀ M₁ : ℝ), 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      ∀ (u : WaveFrontDistribution Ω Γ) {B₀ : ℝ}, 0 ≤ B₀ →
        (∀ f ∈ testDualBall (K m) r₀, ‖u.val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ B₀) →
        microlocalSeminorm Ω Γ N χ V hχV u ≤
          M₀ * B₀ + M₁ * ∑ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u := by
  classical
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun j ↦ (hK_int j).trans interior_subset
  rcases V.eq_empty_or_nonempty with rfl | hV_ne
  · refine ⟨∅, 0, fun _ ↦ ⟨0, 0, le_rfl, le_rfl, fun u {B₀} _ _ ↦ ?_⟩⟩
    simp
  have hpoint : ∀ p : ↥(tsupport (χ : E → ℂ) ×ˢ (V ∩ Metric.sphere (0 : E) 1)),
      ∃ (j : ℕ) (U W : Set E) (c : ℝ),
        IsOpen U ∧ p.1.1 ∈ U ∧ (∀ x ∈ U, χ_seq j x ≠ 0) ∧
        IsOpen W ∧ p.1.2 ∈ W ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ W, t • η ∈ W) ∧
        0 < c ∧ ∀ η ∈ W, Metric.closedBall η (c * ‖η‖) ⊆ V_seq j := by
    rintro ⟨⟨x, ζ⟩, hx, hζ⟩
    have hxΩ : x ∈ Ω := χ.tsupport_subset hx
    have hζ0 : ζ ≠ 0 := hχV.1.ne_zero hζ.1
    have hxζΓ : (x, ζ) ∉ Γ := fun hmem ↦ by
      have he : (x, ζ) ∈ (tsupport (χ : E → ℂ) ×ˢ V) ∩ Γ := ⟨⟨hx, hζ.1⟩, hmem⟩
      rw [hχV.2] at he; exact he
    obtain ⟨j, hjx, hjζ⟩ := hcov x ζ hxΩ hζ0 hxζΓ
    obtain ⟨W₀, hW₀o, hζW₀, hW₀cone, c, hc, hW₀sub⟩ :=
      (isOpen_interior : IsOpen (interior (V_seq j))).exists_cone_closedBall_subset
        (fun t ht η hη ↦ (((isOpen_interior (s := V_seq j)).preimage
          (continuous_const_smul t⁻¹)).subset_interior_iff.mpr
          (fun ξ hξ ↦ by
            have hV : t⁻¹ • ξ ∈ V_seq j := interior_subset hξ
            simpa [smul_smul, mul_inv_cancel₀ ht.ne'] using
              (hχV_seq j).1.2.2 t ht (t⁻¹ • ξ) hV))
          (by simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hη)) hjζ
    let U : Set E := {y : E | χ_seq j y ≠ 0}
    have hUo : IsOpen U := isOpen_ne_fun (χ_seq j).continuous continuous_const
    exact ⟨j, U, W₀, c, hUo, hjx, fun y hy ↦ hy, hW₀o, hζW₀, hW₀cone, hc,
      fun η hη ↦ (hW₀sub η hη).trans interior_subset⟩
  choose jp U_p W_p c_p hUo_p hxU_p hχ_ne_p hWo_p hζW_p hWcone_p hc_p hWsub_p using hpoint
  have hopen_sphere (ζ : ↥(V ∩ Metric.sphere (0 : E) 1)) :
      ∃ W_ζ : Set E, IsOpen W_ζ ∧ ζ.1 ∈ W_ζ ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ W_ζ, t • η ∈ W_ζ) ∧
        ∃ (sx : Finset ↥(tsupport (χ : E → ℂ))),
          (tsupport (χ : E → ℂ) ⊆ ⋃ x ∈ sx, U_p ⟨(x.1, ζ.1), x.2, ζ.2⟩) ∧
          ∀ x ∈ sx, W_ζ ⊆ W_p ⟨(x.1, ζ.1), x.2, ζ.2⟩ := by
    obtain ⟨sx, hsx⟩ := χ.hasCompactSupport.elim_finite_subcover
      (fun x : ↥(tsupport (χ : E → ℂ)) ↦ U_p ⟨(x.1, ζ.1), x.2, ζ.2⟩)
      (fun x ↦ hUo_p ⟨(x.1, ζ.1), x.2, ζ.2⟩)
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxU_p ⟨(y, ζ.1), hy, ζ.2⟩⟩)
    let W_ζ : Set E := ⋂ x ∈ sx, W_p ⟨(x.1, ζ.1), x.2, ζ.2⟩
    have hW_ζo : IsOpen W_ζ := isOpen_biInter_finset fun x _ ↦ hWo_p ⟨(x.1, ζ.1), x.2, ζ.2⟩
    have hζW_ζ : ζ.1 ∈ W_ζ := mem_iInter₂.mpr fun x _ ↦ hζW_p ⟨(x.1, ζ.1), x.2, ζ.2⟩
    have hW_ζc : ∀ t : ℝ, 0 < t → ∀ η ∈ W_ζ, t • η ∈ W_ζ := fun t ht η hη ↦
      mem_iInter₂.mpr fun x hx ↦ hWcone_p ⟨(x.1, ζ.1), x.2, ζ.2⟩ t ht η (mem_iInter₂.mp hη x hx)
    exact ⟨W_ζ, hW_ζo, hζW_ζ, hW_ζc, sx, hsx, fun x hx ↦ biInter_subset_of_mem hx⟩
  choose W_ζ hW_ζo hζW_ζ hW_ζcone sx hsx_cov hsx_sub using hopen_sphere
  obtain ⟨sz, hsz_cov⟩ := hχV.1.isCompact_inter_sphere.elim_finite_subcover
    (fun ζ : ↥(V ∩ Metric.sphere (0 : E) 1) ↦ W_ζ ζ) hW_ζo
    (fun ζ hζ ↦ mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hζW_ζ ⟨ζ, hζ⟩⟩)
  have hsub_ζ (ζ : sz) :
      ∃ (t : Finset (sx ζ.1)) (ψ : t → 𝓓(Ω, ℂ)),
        (∀ i, tsupport (ψ i : E → ℂ) ⊆ U_p ⟨(i.1.1.1, ζ.1.1), i.1.1.2, ζ.1.2⟩) ∧
        ∑ i : t, ψ i = χ := by
    obtain ⟨t, ψ, hψ_supp, hψ_sum, -⟩ := TestFunction.exists_sum_subordinate χ
      (fun x : sx ζ.1 ↦ U_p ⟨(x.1.1, ζ.1.1), x.1.2, ζ.1.2⟩)
      (fun x ↦ hUo_p ⟨(x.1.1, ζ.1.1), x.1.2, ζ.1.2⟩) fun y hy ↦ by
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hsx_cov ζ.1 hy)
        exact mem_iUnion.mpr ⟨⟨x, hx⟩, hyx⟩
    exact ⟨t, ψ, hψ_supp, hψ_sum⟩
  choose t_ζ ψ_ζ hψ_ζ_supp hψ_ζ_sum using hsub_ζ
  let I : Finset ℕ := sz.attach.biUnion fun ζ ↦
    (t_ζ ζ).image fun i ↦ jp ⟨(i.1.1, ζ.1.1), i.1.2, ζ.1.2⟩
  let m : ℕ :=
    (I.image fun j ↦ (hK_cov (tsupport (χ_seq j : E → ℂ)) (χ_seq j).hasCompactSupport
      (χ_seq j).tsupport_subset).choose).sup id
  have hm_sub : ∀ j ∈ I, tsupport (χ_seq j : E → ℂ) ⊆ K m := fun j hj ↦
    (hK_cov (tsupport (χ_seq j : E → ℂ)) (χ_seq j).hasCompactSupport
      (χ_seq j).tsupport_subset).choose_spec.trans
      (hK_mono (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hj)))
  refine ⟨I, m, fun r₀ ↦ ?_⟩
  have hpiece : ∀ (ζ : sz) (i : t_ζ ζ),
      ∃ C₀ D_i S_a : ℝ, 0 ≤ C₀ ∧ 0 ≤ D_i ∧ 0 ≤ S_a ∧
        ∀ (u : WaveFrontDistribution Ω Γ) {B₀ : ℝ}, 0 ≤ B₀ →
          (∀ f ∈ testDualBall (K m) r₀, ‖u.val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ B₀) →
          ∀ η ∈ W_ζ ζ.1,
            (1 + ‖η‖) ^ N * ‖u.val.localFourier (ψ_ζ ζ i) η‖ ≤
              D_i * S_a * (microlocalSeminorm Ω Γ N
                (χ_seq (jp ⟨(i.1.1.1, ζ.1.1), i.1.1.2, ζ.1.2⟩))
                (V_seq (jp ⟨(i.1.1.1, ζ.1.1), i.1.1.2, ζ.1.2⟩))
                (hχV_seq (jp ⟨(i.1.1.1, ζ.1.1), i.1.1.2, ζ.1.2⟩)) u + C₀ * B₀) := by
    intro ζ i
    let p : ↥(tsupport (χ : E → ℂ) ×ˢ (V ∩ Metric.sphere (0 : E) 1)) :=
      ⟨(i.1.1.1, ζ.1.1), i.1.1.2, ζ.1.2⟩
    let j : ℕ := jp p
    have hjI : j ∈ I := Finset.mem_biUnion.mpr
      ⟨ζ, Finset.mem_attach sz ζ, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
    obtain ⟨g, hg, hψ_eq⟩ := exists_smooth_quotient (χ_seq j) (ψ_ζ ζ i)
      (hUo_p p) (hψ_ζ_supp ζ i) (hχ_ne_p p)
    obtain ⟨L, a, ha, hsum⟩ := exists_hasSum_localFourier_fixed (χ_seq j) (ψ_ζ ζ i)
      hg.contDiffOn hψ_eq
    obtain ⟨C₀, hC₀_nonneg, hF⟩ := exists_norm_localFourier_le_of_uniform_order (χ_seq j)
      (hKΩ m) (hm_sub j hjI) r₀
    have hW_sub : ∀ η ∈ W_ζ ζ.1, Metric.closedBall η (c_p p * ‖η‖) ⊆ V_seq j := fun η hη ↦
      hWsub_p p η (hsx_sub ζ.1 i.1.1 i.1.2 hη)
    obtain ⟨D_i, hD_i_nonneg, hD_bound⟩ := exists_const_one_add_norm_pow_mul_norm_le_of_hasSum
      (v := fun l : L ↦ (l : E)) ha (k := r₀) (hc := hc_p p) hW_sub (N := N)
    let S_a : ℝ := ∑' l : L, (1 + ‖(l : E)‖) ^ (N + 2 * r₀) * ‖a l‖
    have hS_a_nonneg : 0 ≤ S_a := tsum_nonneg fun l ↦ by positivity
    refine ⟨C₀, D_i, S_a, hC₀_nonneg, hD_i_nonneg, hS_a_nonneg, fun u {B₀} hB₀ hT_ord η hηW ↦ ?_⟩
    have hF_u : ∀ ζ', ‖u.val.localFourier (χ_seq j) ζ'‖ ≤ (C₀ * B₀) * (1 + ‖ζ'‖) ^ r₀ :=
      fun ζ' ↦ hF u.val hB₀ hT_ord ζ'
    have hdec_u : ∀ ξ ∈ V_seq j,
        (1 + ‖ξ‖) ^ N * ‖u.val.localFourier (χ_seq j) ξ‖ ≤
          microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u := fun ξ hξV ↦ by
      rw [microlocalSeminorm_apply]
      exact le_csSup (bddAbove_microlocalSeminorm_image u.2 (hχV_seq j) N)
        (mem_image_of_mem _ hξV)
    have hml_nonneg : 0 ≤ microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u :=
      apply_nonneg _ _
    have hD_res := hD_bound (mul_nonneg hC₀_nonneg hB₀) hml_nonneg hF_u hdec_u η hηW
      (u.val.localFourier (ψ_ζ ζ i) η) (hsum u.val η)
    change (1 + ‖η‖) ^ N * ‖u.val.localFourier (ψ_ζ ζ i) η‖ ≤
      D_i * (microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u + C₀ * B₀) * S_a at hD_res
    calc (1 + ‖η‖) ^ N * ‖u.val.localFourier (ψ_ζ ζ i) η‖
        ≤ D_i * (microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u + C₀ * B₀) * S_a :=
          hD_res
      _ = D_i * S_a * (microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u + C₀ * B₀) := by
          ring
  choose C_p D_p S_p hC_p_nonneg hD_p_nonneg hS_p_nonneg hpiece_bound using hpiece
  let M₀ : ℝ := ∑ ζ : sz, ∑ i : t_ζ ζ, D_p ζ i * S_p ζ i * C_p ζ i
  let M₁ : ℝ := ∑ ζ : sz, ∑ i : t_ζ ζ, D_p ζ i * S_p ζ i
  have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun ζ _ ↦
    Finset.sum_nonneg fun i _ ↦ by positivity [hD_p_nonneg ζ i, hS_p_nonneg ζ i, hC_p_nonneg ζ i]
  have hM₁_nonneg : 0 ≤ M₁ := Finset.sum_nonneg fun ζ _ ↦
    Finset.sum_nonneg fun i _ ↦ by positivity [hD_p_nonneg ζ i, hS_p_nonneg ζ i]
  refine ⟨M₀, M₁, hM₀_nonneg, hM₁_nonneg, fun u {B₀} hB₀ hT_ord ↦ ?_⟩
  rw [microlocalSeminorm_apply]
  refine csSup_le (hV_ne.image _) (forall_mem_image.mpr fun η hηV ↦ ?_)
  obtain ⟨ζ, hζsz, hηW⟩ := mem_iUnion₂.mp (hsz_cov (hχV.1.div_norm_mem_inter_sphere hηV))
  have hη_ne : η ≠ 0 := hχV.1.ne_zero hηV
  have hη_eq : ‖η‖ • (‖η‖⁻¹ • η) = η := by
    rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hη_ne).ne', one_smul]
  have hηW' : η ∈ W_ζ ζ := hη_eq ▸ hW_ζcone ζ ‖η‖ (norm_pos_iff.mpr hη_ne) (‖η‖⁻¹ • η) hηW
  let ζ' : sz := ⟨ζ, hζsz⟩
  have hlf_sum : u.val.localFourier χ η = ∑ i : t_ζ ζ', u.val.localFourier (ψ_ζ ζ' i) η := by
    conv_lhs => rw [← hψ_ζ_sum ζ']
    exact localFourier_finset_sum u.val Finset.univ (ψ_ζ ζ') η
  have hζ_bound : (1 + ‖η‖) ^ N * ‖u.val.localFourier χ η‖ ≤
      (∑ i : t_ζ ζ', D_p ζ' i * S_p ζ' i * C_p ζ' i) * B₀ +
        (∑ i : t_ζ ζ', D_p ζ' i * S_p ζ' i) *
          ∑ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u := by
    calc (1 + ‖η‖) ^ N * ‖u.val.localFourier χ η‖
        = (1 + ‖η‖) ^ N * ‖∑ i : t_ζ ζ', u.val.localFourier (ψ_ζ ζ' i) η‖ := by rw [hlf_sum]
      _ ≤ (1 + ‖η‖) ^ N * ∑ i : t_ζ ζ', ‖u.val.localFourier (ψ_ζ ζ' i) η‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ i : t_ζ ζ', (1 + ‖η‖) ^ N * ‖u.val.localFourier (ψ_ζ ζ' i) η‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ i : t_ζ ζ', D_p ζ' i * S_p ζ' i *
            (microlocalSeminorm Ω Γ N
              (χ_seq (jp ⟨(i.1.1.1, ζ'.1.1), i.1.1.2, ζ'.1.2⟩))
              (V_seq (jp ⟨(i.1.1.1, ζ'.1.1), i.1.1.2, ζ'.1.2⟩))
              (hχV_seq (jp ⟨(i.1.1.1, ζ'.1.1), i.1.1.2, ζ'.1.2⟩)) u + C_p ζ' i * B₀) :=
          Finset.sum_le_sum fun i _ ↦ hpiece_bound ζ' i u hB₀ hT_ord η hηW'
      _ ≤ ∑ i : t_ζ ζ', (D_p ζ' i * S_p ζ' i * C_p ζ' i * B₀ + D_p ζ' i * S_p ζ' i *
            ∑ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmemI : jp ⟨(i.1.1.1, ζ'.1.1), i.1.1.2, ζ'.1.2⟩ ∈ I := Finset.mem_biUnion.mpr
            ⟨ζ', Finset.mem_attach sz ζ', Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
          have hle_sum : microlocalSeminorm Ω Γ N
                (χ_seq (jp ⟨(i.1.1.1, ζ'.1.1), i.1.1.2, ζ'.1.2⟩))
                (V_seq (jp ⟨(i.1.1.1, ζ'.1.1), i.1.1.2, ζ'.1.2⟩))
                (hχV_seq (jp ⟨(i.1.1.1, ζ'.1.1), i.1.1.2, ζ'.1.2⟩)) u ≤
              ∑ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u :=
            Finset.single_le_sum
              (f := fun j ↦ microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u)
              (fun j _ ↦ apply_nonneg _ _) hmemI
          have hcoeff : 0 ≤ D_p ζ' i * S_p ζ' i :=
            mul_nonneg (hD_p_nonneg ζ' i) (hS_p_nonneg ζ' i)
          nlinarith
      _ = (∑ i : t_ζ ζ', D_p ζ' i * S_p ζ' i * C_p ζ' i) * B₀ +
            (∑ i : t_ζ ζ', D_p ζ' i * S_p ζ' i) *
              ∑ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have hsum_nonneg : 0 ≤ ∑ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u :=
    Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _
  have hM₀_le : (∑ i : t_ζ ζ', D_p ζ' i * S_p ζ' i * C_p ζ' i) ≤ M₀ :=
    Finset.single_le_sum (s := (Finset.univ : Finset sz))
      (f := fun ζ'' : sz ↦ ∑ i : t_ζ ζ'', D_p ζ'' i * S_p ζ'' i * C_p ζ'' i)
      (fun ζ'' _ ↦ Finset.sum_nonneg fun i _ ↦
        by positivity [hD_p_nonneg ζ'' i, hS_p_nonneg ζ'' i, hC_p_nonneg ζ'' i])
      (Finset.mem_univ ζ')
  have hM₁_le : (∑ i : t_ζ ζ', D_p ζ' i * S_p ζ' i) ≤ M₁ :=
    Finset.single_le_sum (s := (Finset.univ : Finset sz))
      (f := fun ζ'' : sz ↦ ∑ i : t_ζ ζ'', D_p ζ'' i * S_p ζ'' i)
      (fun ζ'' _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hD_p_nonneg ζ'' i) (hS_p_nonneg ζ'' i))
      (Finset.mem_univ ζ')
  exact hζ_bound.trans (add_le_add (mul_le_mul_of_nonneg_right hM₀_le hB₀)
    (mul_le_mul_of_nonneg_right hM₁_le hsum_nonneg))

end CountableCoverAndUniformMicrolocal
