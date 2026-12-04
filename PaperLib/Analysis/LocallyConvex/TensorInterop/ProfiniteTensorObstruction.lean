/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.Periodization
public import PaperLib.Analysis.LocallyConvex.StrictInductive.Basic

/-!
# Profinite Tensor Obstruction, Non-Bornologicity, and Sequential Continuity

This module proves non-Lie profinite projective-tensor obstruction, non-bornologicity, and
sequential-continuity results for the Cantor strict LF-space
$\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})$ and the non-normable Fréchet space
$\mathcal{S}_E(\mathbb{R}_{>0})$:

1. **Grothendieck's non-commutation caveat (`grothendieck_caveat_cantor_expSchwartzPos`)**:
   the canonical inductive-limit map
   $\varinjlim_m (F_m \widehat{\otimes}_\pi \mathcal{S}_E(\mathbb{R}_{>0})) \to
   F \widehat{\otimes}_\pi \mathcal{S}_E(\mathbb{R}_{>0})$ fails to be a continuous linear
   equivalence for $F = \mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})$.
2. **Cylinder projections and density (`cantorTruncProjCLM`, `cantorLayerCLM`,
   `continuous_tsum_cantorLayer_seminorm`, `exists_continuous_seminorm_sup_cantorTruncProj`,
   `tendsto_cantorTruncProj_completedProjectiveTensor`)**:
   continuous cylinder truncation projections on
   $\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})$,
   equicontinuity of truncations, and convergence of `(cantorTruncProjCLM n ⊗̂ id) u` to `u`.
3. **Single-step support of bounded sets and non-bornologicity
   (`exists_layer_vanish_of_isVonNBounded_completedProjectiveTensor`,
   `exists_step_fix_of_isVonNBounded_completedProjectiveTensor`,
   `not_bornologicalSpace_completedProjectiveTensor_cantor_expSchwartzPos`)**:
   every von Neumann bounded subset of
   $\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \widehat{\otimes}_\pi
   \mathcal{S}_E(\mathbb{R}_{>0})$ is supported on a single finite cylinder step, so the
   completed projective tensor product is **not** bornological.
4. **Sequential continuity of extended periodization
   (`seqContinuous_periodize_completedProjectiveTensor_cantor`)**:
   on $(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \times \mathbb{R}_{>0}$, the periodization
   operator $\Phi_\gamma$ extends to a sequentially continuous $\mathbb{C}$-linear map
   $\widetilde{\Phi}_\gamma : \mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})
   \widehat{\otimes}_\pi \mathcal{S}_E(\mathbb{R}_{>0}) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$.

All proofs use only standard Lean axioms.

## References

- J. Dieudonné and L. Schwartz, *La dualité dans les espaces (F) et (LF)*, Ann. Inst. Fourier 1
  (1949), 61–101.
- A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  16 (1955).
- H. Jarchow, *Locally Convex Spaces*, Mathematische Leitfäden, B. G. Teubner, Stuttgart, 1981.
- R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer-Verlag, London, 2002.
- J. Taskinen, *The projective tensor product of Fréchet-Montel spaces*, Studia Math. 91 (1988),
  17–30.
-/

public section

noncomputable section

open Bornology Filter Function LocallyConvex MeasureTheory Set Topology
open scoped ComplexOrder ContDiff NNReal Uniformity

namespace PaperLib.Analysis.LocallyConvex

open PeriodicSchauder ModulatedBruhat

section ProfiniteObstruction

/-- Local uniform space instance on `cantorStep m` matching `cantorStepUniform m`. -/
local instance (priority := high) cantorStepUniformInst (m : ℕ) :
    UniformSpace (SchwartzBruhatCompact.cantorStep m) :=
  SchwartzBruhatCompact.cantorStepUniform m

/-- Local topology instance on `cantorStep m` matching
`(cantorStepUniform m).toTopologicalSpace`. -/
local instance (priority := high) cantorStepTopologicalSpaceInst (m : ℕ) :
    TopologicalSpace (SchwartzBruhatCompact.cantorStep m) :=
  (SchwartzBruhatCompact.cantorStepUniform m).toTopologicalSpace

/-- Local topology instance on `cantorStrictLFSequence.step m` matching its Fréchet uniform
structure. -/
local instance (priority := high) cantorStrictLFStepTopologicalSpaceInst (m : ℕ) :
    TopologicalSpace (SchwartzBruhatCompact.cantorStrictLFSequence.step m) :=
  (SchwartzBruhatCompact.cantorStrictLFSequence.stepUniform m).toTopologicalSpace

private theorem continuous_cantorStep_subtype (m : ℕ) :
    Continuous (SchwartzBruhatCompact.cantorStep m).subtype := by
  have hc := _root_.LocallyConvex.strictInductiveTopology_continuous_subtype
    SchwartzBruhatCompact.cantorStep
    (fun k ↦ (SchwartzBruhatCompact.cantorStepUniform k).toTopologicalSpace) m
  change @Continuous (SchwartzBruhatCompact.cantorStep m)
    (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
    (SchwartzBruhatCompact.cantorStepUniform m).toTopologicalSpace
    SchwartzBruhatCompact.cantorStrictLFSequence.topology
    (SchwartzBruhatCompact.cantorStep m).subtype at hc
  rwa [SchwartzBruhatCompact.cantorStrictLFSequence_topology_eq] at hc

/-! ### Instantiation of Grothendieck's caveat -/

/-- **Grothendieck's caveat on the Cantor strict LF-space**:
for $F = \mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})$ and
$E = \mathcal{S}_E(\mathbb{R}_{>0})$, the canonical map
$\varinjlim_m (F_m \widehat{\otimes}_\pi \mathcal{S}_E(\mathbb{R}_{>0})) \to
\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \widehat{\otimes}_\pi
\mathcal{S}_E(\mathbb{R}_{>0})$ is **not** a continuous linear equivalence. -/
theorem grothendieck_caveat_cantor_expSchwartzPos
    {I : Type*} [AddCommGroup I] [Module ℂ I] [Module ℝ I] [IsScalarTower ℝ ℂ I]
    (j : ∀ m : ℕ,
      SchwartzBruhatCompact.cantorStrictLFSequence.StepTensor ExpSchwartzPos m →ₗ[ℂ] I)
    (e :
      let _ : TopologicalSpace I := _root_.LocallyConvex.finalLocallyConvexTopology j
      I ≃L[ℂ] CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
        ExpSchwartzPos)
    (hcompat : ∀ (m : ℕ)
      (u : SchwartzBruhatCompact.cantorStrictLFSequence.StepTensor ExpSchwartzPos m),
      e (j m u) = CompletedProjectiveTensor.map
        { toLinearMap := (SchwartzBruhatCompact.cantorStep m).subtype
          cont := by
            have hc := _root_.LocallyConvex.strictInductiveTopology_continuous_subtype
              SchwartzBruhatCompact.cantorStep
              (fun k ↦ (SchwartzBruhatCompact.cantorStepUniform k).toTopologicalSpace) m
            change @Continuous (SchwartzBruhatCompact.cantorStep m)
              (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
              (SchwartzBruhatCompact.cantorStepUniform m).toTopologicalSpace
              SchwartzBruhatCompact.cantorStrictLFSequence.topology
              (SchwartzBruhatCompact.cantorStep m).subtype at hc
            rwa [SchwartzBruhatCompact.cantorStrictLFSequence_topology_eq] at hc }
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) u) : False := by
  have htop := SchwartzBruhatCompact.cantorStrictLFSequence_topology_eq
  have _ : IsFrechetSpace ℂ ExpSchwartzPos := ExpSchwartzPos.isFrechetSpace
  have hclosed : ∀ m : ℕ, @IsClosed (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      SchwartzBruhatCompact.cantorStrictLFSequence.topology
      (SchwartzBruhatCompact.cantorStep m : Set (SchwartzBruhatCompact (ℕ → DiscreteZMod2))) :=
    fun m ↦ by rw [htop]; exact SchwartzBruhatCompact.isClosed_cantorStep m
  let tI : TopologicalSpace I := _root_.LocallyConvex.finalLocallyConvexTopology j
  have hgen : ∀ (tF : TopologicalSpace (SchwartzBruhatCompact (ℕ → DiscreteZMod2)))
      (htF : SchwartzBruhatCompact.cantorStrictLFSequence.topology = tF)
      (e₀ : let _ := tF; let _ := tI
          I ≃L[ℂ] CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
            ExpSchwartzPos)
      (hc₀ : ∀ (m : ℕ)
          (u : SchwartzBruhatCompact.cantorStrictLFSequence.StepTensor ExpSchwartzPos m),
          let _ := tF; let _ := tI
          e₀ (j m u) = CompletedProjectiveTensor.map
            { toLinearMap := (SchwartzBruhatCompact.cantorStep m).subtype
              cont := by
                have hc := _root_.LocallyConvex.strictInductiveTopology_continuous_subtype
                  SchwartzBruhatCompact.cantorStep
                  (fun k ↦ (SchwartzBruhatCompact.cantorStepUniform k).toTopologicalSpace) m
                change @Continuous (SchwartzBruhatCompact.cantorStep m)
                  (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
                  (SchwartzBruhatCompact.cantorStepUniform m).toTopologicalSpace
                  SchwartzBruhatCompact.cantorStrictLFSequence.topology
                  (SchwartzBruhatCompact.cantorStep m).subtype at hc
                change @Continuous (SchwartzBruhatCompact.cantorStep m)
                  (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
                  (SchwartzBruhatCompact.cantorStepUniform m).toTopologicalSpace tF
                  (SchwartzBruhatCompact.cantorStep m).subtype
                rwa [htF] at hc }
            (ContinuousLinearMap.id ℂ ExpSchwartzPos) u), False := by
    rintro _ rfl e₀ hc₀
    exact grothendieck_not_continuousLinearEquiv_inductive_completedProjectiveTensor
      (𝕜 := ℂ) (E := ExpSchwartzPos) SchwartzBruhatCompact.cantorStrictLFSequence hclosed
      not_isNormableSpace_expSchwartzPos j e₀ hc₀
  exact hgen inferInstance htop e hcompat

/-! ### Cylinder truncation projections, equicontinuity, and bounded sets -/

/-- Canonical continuous projection onto `cantorStep m` by truncating coordinates `i ≥ m` to `1`. -/
@[expose] def cantorTruncProjCLM (m : ℕ) :
    SchwartzBruhatCompact (ℕ → DiscreteZMod2) →L[ℂ]
      SchwartzBruhatCompact (ℕ → DiscreteZMod2) :=
  SchwartzBruhatCompact.pullbackCLM
    { toFun := fun x i ↦ if i < m then x i else 1
      map_one' := funext fun i ↦ by split_ifs <;> rfl
      map_mul' := fun x y ↦ funext fun i ↦ by by_cases hi : i < m <;> simp [hi]
      continuous_toFun := continuous_pi fun i ↦ by
        by_cases h : i < m
        · simp only [h, ↓reduceIte]; exact continuous_apply i
        · simp only [h, ↓reduceIte]; exact continuous_const }

/-- Pointwise evaluation of `cantorTruncProjCLM m`. -/
@[simp] theorem cantorTruncProjCLM_toFun (m : ℕ)
    (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (x : ℕ → DiscreteZMod2) :
    (cantorTruncProjCLM m f).toFun x = f.toFun (fun i ↦ if i < m then x i else 1) := rfl

/-- The image of `cantorTruncProjCLM m` lies in `cantorStep m`. -/
theorem cantorTruncProjCLM_mem (m : ℕ) (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :
    cantorTruncProjCLM m f ∈ SchwartzBruhatCompact.cantorStep m := fun x y hxy ↦ by
  simp only [cantorTruncProjCLM_toFun]; congr 1; funext i; by_cases h : i < m <;> simp [h, hxy i]

/-- `cantorTruncProjCLM m` fixes every element of `cantorStep m`. -/
theorem cantorTruncProjCLM_eq_self_of_mem {m : ℕ}
    {f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)}
    (hf : f ∈ SchwartzBruhatCompact.cantorStep m) :
    cantorTruncProjCLM m f = f := by
  apply SchwartzBruhatCompact.ext; intro x
  rw [cantorTruncProjCLM_toFun]
  exact hf _ _ fun i hi ↦ by simp [hi]

/-- Compatibility `cantorTruncProjCLM m ∘ cantorTruncProjCLM n = cantorTruncProjCLM m`
for `m ≤ n`. -/
theorem cantorTruncProjCLM_comp_of_le {m n : ℕ} (hmn : m ≤ n) :
    (cantorTruncProjCLM m).comp (cantorTruncProjCLM n) = cantorTruncProjCLM m := by
  ext f x; simp only [ContinuousLinearMap.comp_apply, cantorTruncProjCLM_toFun]
  congr 1; funext i
  by_cases hm : i < m
  · simp [hm, lt_of_lt_of_le hm hmn]
  · simp [hm]

/-- Continuous projection onto the $m$-th cylinder increment
$\Delta_m = \mathrm{cantorTruncProjCLM}(m+1) - \mathrm{cantorTruncProjCLM}(m)$. -/
@[expose] def cantorLayerCLM (m : ℕ) :
    SchwartzBruhatCompact (ℕ → DiscreteZMod2) →L[ℂ]
      SchwartzBruhatCompact (ℕ → DiscreteZMod2) :=
  cantorTruncProjCLM (m + 1) - cantorTruncProjCLM m

/-- `cantorLayerCLM m` vanishes on `cantorStep m`. -/
theorem cantorLayerCLM_eq_zero_of_mem {m : ℕ}
    {f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)}
    (hf : f ∈ SchwartzBruhatCompact.cantorStep m) :
    cantorLayerCLM m f = 0 := by
  have h1 : cantorTruncProjCLM m f = f := cantorTruncProjCLM_eq_self_of_mem hf
  have h2 : cantorTruncProjCLM (m + 1) f = f :=
    cantorTruncProjCLM_eq_self_of_mem (fun x y hxy ↦ hf x y fun i hi ↦ hxy i (Nat.lt_succ_of_lt hi))
  change cantorTruncProjCLM (m + 1) f - cantorTruncProjCLM m f = 0
  rw [h1, h2, sub_self]

/-- Helper: a seminorm on `SchwartzBruhatCompact (ℕ → DiscreteZMod2)` that is continuous on every
`cantorStep m` is continuous on the inductive limit topology. -/
private theorem continuous_seminorm_of_continuous_on_cantorStep
    (p : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)))
    (hstep : ∀ m : ℕ, Continuous (fun x : SchwartzBruhatCompact.cantorStep m ↦ p x.1)) :
    Continuous p := by
  rw [← SchwartzBruhatCompact.cantorStrictLFSequence_topology_eq]
  exact (_root_.LocallyConvex.strictInductiveTopology_continuous_seminorm_iff
    SchwartzBruhatCompact.cantorStep
    (fun m ↦ (SchwartzBruhatCompact.cantorStepUniform m).toTopologicalSpace)
    (fun m ↦
      let _ := SchwartzBruhatCompact.cantorStepUniform m
      (IsUniformAddGroup.comap (SchwartzBruhatCompact.cantorStepEvalLM m).toAddMonoidHom)
        |>.isTopologicalAddGroup)
    p).2 hstep

/-- Any sequence of continuous seminorms `q k` gives a continuous seminorm
`p(f) = ∑'_k q_k(Δ_k f)` on `SchwartzBruhatCompact (ℕ → DiscreteZMod2)`. -/
theorem continuous_tsum_cantorLayer_seminorm
    (q : ℕ → Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)))
    (hq : ∀ m : ℕ, Continuous (q m)) :
    ∃ p : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
      Continuous p ∧
      ∀ (m : ℕ) (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
        f ∈ SchwartzBruhatCompact.cantorStep m →
        p f = ∑ k ∈ Finset.range m, q k (cantorLayerCLM k f) := by
  let pfun : SchwartzBruhatCompact (ℕ → DiscreteZMod2) → ℝ := fun f ↦
    ∑' k : ℕ, q k (cantorLayerCLM k f)
  have hfin : ∀ (m : ℕ) (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
      f ∈ SchwartzBruhatCompact.cantorStep m →
      pfun f = ∑ k ∈ Finset.range m, q k (cantorLayerCLM k f) := fun m f hf ↦ by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hle : m ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    have hfk : f ∈ SchwartzBruhatCompact.cantorStep k := fun x y hxy ↦
      hf x y fun i hi ↦ hxy i (lt_of_lt_of_le hi hle)
    rw [cantorLayerCLM_eq_zero_of_mem hfk, map_zero]
  let p : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :=
    { toFun := pfun
      map_zero' := by rw [hfin 0 0 (Submodule.zero_mem _)]; simp
      add_le' := fun f g ↦ by
        obtain ⟨mf, hmf⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
        obtain ⟨mg, hmg⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step g
        let M := max mf mg
        have hfM : f ∈ SchwartzBruhatCompact.cantorStep M :=
          SchwartzBruhatCompact.cantorStrictLFSequence.mono (le_max_left _ _) hmf
        have hgM : g ∈ SchwartzBruhatCompact.cantorStep M :=
          SchwartzBruhatCompact.cantorStrictLFSequence.mono (le_max_right _ _) hmg
        rw [hfin M (f + g) (Submodule.add_mem _ hfM hgM), hfin M f hfM, hfin M g hgM,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by rw [map_add]; exact map_add_le_add (q k) _ _
      neg' := fun f ↦ by
        obtain ⟨m, hm⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
        rw [hfin m (-f) (Submodule.neg_mem _ hm), hfin m f hm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_neg, map_neg_eq_map]
      smul' := fun c f ↦ by
        obtain ⟨m, hm⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
        rw [hfin m (c • f) (Submodule.smul_mem _ c hm), hfin m f hm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul_eq_mul] }
  refine ⟨p, continuous_seminorm_of_continuous_on_cantorStep p fun m ↦ ?_, hfin⟩
  have heq : (fun x : SchwartzBruhatCompact.cantorStep m ↦ p x.1) =
      fun x ↦ ∑ k ∈ Finset.range m, q k (cantorLayerCLM k x.1) := funext fun x ↦ hfin m x.1 x.2
  rw [heq]
  exact _root_.continuous_finsetSum (Finset.range m)
    fun k _ ↦ (hq k).comp ((cantorLayerCLM k).continuous.comp (continuous_cantorStep_subtype m))

/-- Equicontinuity of the truncation projections `{cantorTruncProjCLM n}`: for every continuous
seminorm `p`, `p'(f) = ⨆ n, p(cantorTruncProjCLM n f)` is again a continuous seminorm dominating
`p(cantorTruncProjCLM n f)` for all `n`. -/
theorem exists_continuous_seminorm_sup_cantorTruncProj
    (p : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))) (hp : Continuous p) :
    ∃ p' : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
      Continuous p' ∧ ∀ (n : ℕ) (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
        p (cantorTruncProjCLM n f) ≤ p' f := by
  have hbnd : ∀ f : SchwartzBruhatCompact (ℕ → DiscreteZMod2),
      BddAbove (Set.range fun n : ℕ ↦ p (cantorTruncProjCLM n f)) := fun f ↦ by
    obtain ⟨m, hm⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
    refine ⟨((Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
      fun k ↦ p (cantorTruncProjCLM k f)), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ m
    · exact Finset.le_sup' (fun k ↦ p (cantorTruncProjCLM k f))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    · have hfn : f ∈ SchwartzBruhatCompact.cantorStep n :=
        SchwartzBruhatCompact.cantorStrictLFSequence.mono (le_of_not_ge hn) hm
      have heq_n : p (cantorTruncProjCLM n f) = p (cantorTruncProjCLM m f) := by
        rw [cantorTruncProjCLM_eq_self_of_mem hfn, cantorTruncProjCLM_eq_self_of_mem hm]
      change p (cantorTruncProjCLM n f) ≤ _
      rw [heq_n]
      exact Finset.le_sup' (fun k ↦ p (cantorTruncProjCLM k f))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hsup_eq : ∀ (m : ℕ) (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
      f ∈ SchwartzBruhatCompact.cantorStep m →
      (⨆ n : ℕ, p (cantorTruncProjCLM n f)) =
        (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
          fun k ↦ p (cantorTruncProjCLM k f) := fun m f hm ↦ by
    refine le_antisymm (ciSup_le fun n ↦ ?_) (Finset.sup'_le _ _ fun k _ ↦ le_ciSup (hbnd f) k)
    by_cases hn : n ≤ m
    · exact Finset.le_sup' (fun k ↦ p (cantorTruncProjCLM k f))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    · have hfn : f ∈ SchwartzBruhatCompact.cantorStep n :=
        SchwartzBruhatCompact.cantorStrictLFSequence.mono (le_of_not_ge hn) hm
      have heq_n : p (cantorTruncProjCLM n f) = p (cantorTruncProjCLM m f) := by
        rw [cantorTruncProjCLM_eq_self_of_mem hfn, cantorTruncProjCLM_eq_self_of_mem hm]
      rw [heq_n]
      exact Finset.le_sup' (fun k ↦ p (cantorTruncProjCLM k f))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
  let p' : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :=
    { toFun := fun f ↦ ⨆ n : ℕ, p (cantorTruncProjCLM n f)
      map_zero' := by rw [hsup_eq 0 0 (Submodule.zero_mem _)]; simp
      add_le' := fun f g ↦ ciSup_le fun n ↦ by
        rw [map_add]
        exact (map_add_le_add p _ _).trans (add_le_add (le_ciSup (hbnd f) n) (le_ciSup (hbnd g) n))
      neg' := fun f ↦ congrArg iSup (funext fun n ↦ by rw [map_neg, map_neg_eq_map])
      smul' := fun c f ↦ by
        obtain ⟨m, hm⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
        rw [hsup_eq m (c • f) (Submodule.smul_mem _ c hm), hsup_eq m f hm]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun k hk ↦ ?_
          rw [map_smul, map_smul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j ↦ p (cantorTruncProjCLM j f)) hk) (norm_nonneg c)
        · by_cases hc : ‖c‖ = 0
          · rw [hc, zero_mul]
            exact le_trans (apply_nonneg _ _)
              (Finset.le_sup' (fun j ↦ p (cantorTruncProjCLM j (c • f)))
                (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
          · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
            rw [← le_div_iff₀' hc_pos]
            refine Finset.sup'_le _ _ fun k hk ↦ ?_
            rw [le_div_iff₀' hc_pos, ← map_smul_eq_mul, ← map_smul]
            exact Finset.le_sup' (fun j ↦ p (cantorTruncProjCLM j (c • f))) hk }
  refine ⟨p', continuous_seminorm_of_continuous_on_cantorStep p' fun m ↦ ?_,
    fun n f ↦ le_ciSup (hbnd f) n⟩
  have heq : (fun x : SchwartzBruhatCompact.cantorStep m ↦ p' x.1) =
      fun x ↦ (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        fun k ↦ p (cantorTruncProjCLM k x.1) := funext fun x ↦ hsup_eq m x.1 x.2
  rw [heq]
  have hcomp_cont : ∀ k : ℕ, Continuous (fun x : SchwartzBruhatCompact.cantorStep m ↦
      p (cantorTruncProjCLM k x.1)) := fun k ↦
    (hp.comp (cantorTruncProjCLM k).continuous).comp (continuous_cantorStep_subtype m)
  have hsup_step : ∀ (N : ℕ), Continuous (fun x : SchwartzBruhatCompact.cantorStep m ↦
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun k ↦ p (cantorTruncProjCLM k x.1)) := fun N ↦ by
    induction N with
    | zero => simpa using hcomp_cont 0
    | succ N ih =>
      have hEq : (fun x : SchwartzBruhatCompact.cantorStep m ↦
          (Finset.range (N + 2)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ (N + 1))⟩
            fun k ↦ p (cantorTruncProjCLM k x.1)) =
          fun x ↦ max
            ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
              fun k ↦ p (cantorTruncProjCLM k x.1))
            (p (cantorTruncProjCLM (N + 1) x.1)) := funext fun x ↦ by
        refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (max_le (Finset.sup'_le _ _
          fun k hk ↦ Finset.le_sup' (fun j ↦ p (cantorTruncProjCLM j x.1))
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))
          (Finset.le_sup' (fun j ↦ p (cantorTruncProjCLM j x.1))
            (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))))
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
        · exact le_max_of_le_left (Finset.le_sup' (fun j ↦ p (cantorTruncProjCLM j x.1))
            (Finset.mem_range.mpr hlt))
        · exact le_max_right _ _
      rw [hEq]
      exact ih.max (hcomp_cont (N + 1))
  exact hsup_step m

/-- For every `u ∈ CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) E`,
the cylinder truncations `(cantorTruncProjCLM n ⊗̂ id) u` converge to `u`. -/
theorem tendsto_cantorTruncProj_completedProjectiveTensor
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (u : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) E) :
    Tendsto (fun n : ℕ ↦ CompletedProjectiveTensor.map (cantorTruncProjCLM n)
      (ContinuousLinearMap.id ℂ E) u) atTop (𝓝 u) := by
  have hwp := (ProjectiveTensor.withSeminorms (𝕜 := ℂ)
    (E := SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (F := E)).completion
  rw [hwp.tendsto_nhds _ u]
  intro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ε hε
  obtain ⟨p', hp', hple⟩ := exists_continuous_seminorm_sup_cantorTruncProj p hp
  let pmax : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) := p ⊔ p'
  have hpmax : Continuous pmax := hp.max hp'
  have hdense := UniformSpace.Completion.denseRange_coe
    (α := ProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) E)
  obtain ⟨a, ha⟩ := hdense.exists_mem_open (isOpen_lt
    ((CompletedProjectiveTensor.continuous_seminorm hpmax hq).comp
      (continuous_id.sub continuous_const)) continuous_const)
    ⟨u, by change CompletedProjectiveTensor.seminorm hpmax hq (u - u) < ε / 2
           rw [sub_self, map_zero]; positivity⟩
  have ha_dist : CompletedProjectiveTensor.seminorm hpmax hq
      ((a : CompletedProjectiveTensor ℂ _ E) - u) < ε / 2 := ha
  have ha_fix : ∃ N : ℕ, ∀ n ≥ N,
      CompletedProjectiveTensor.map (cantorTruncProjCLM n) (ContinuousLinearMap.id ℂ E)
        (a : CompletedProjectiveTensor ℂ _ E) = (a : CompletedProjectiveTensor ℂ _ E) := by
    obtain ⟨t, ht⟩ := TensorProduct.exists_finset a.toTensorProduct
    choose m_of hm_of using fun pair : SchwartzBruhatCompact (ℕ → DiscreteZMod2) × E ↦
      SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step pair.1
    refine ⟨t.sup m_of, fun n hn ↦ ?_⟩
    have ha_eq : (a : CompletedProjectiveTensor ℂ _ E) =
        ∑ pair ∈ t, CompletedProjectiveTensor.tmul ℂ _ E pair.1 pair.2 := by
      have ha_pt : a = ∑ pair ∈ t, ProjectiveTensor.tmul ℂ _ E pair.1 pair.2 := by
        apply ProjectiveTensor.ext
        rw [ht]
        change ∑ x ∈ t, x.1 ⊗ₜ[ℂ] x.2 =
          (ProjectiveTensor.equiv ℂ _ _) (∑ pair ∈ t, ProjectiveTensor.tmul ℂ _ E pair.1 pair.2)
        rw [map_sum]
        rfl
      rw [ha_pt]
      exact map_sum (UniformSpace.Completion.toComplL (S := ℂ)) _ t
    rw [ha_eq, map_sum]
    refine Finset.sum_congr rfl fun pair hpair ↦ ?_
    rw [CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.id_apply]
    have hmem_n : pair.1 ∈ SchwartzBruhatCompact.cantorStep n :=
      SchwartzBruhatCompact.cantorStrictLFSequence.mono
        ((Finset.le_sup (f := m_of) hpair).trans hn) (hm_of pair)
    rw [cantorTruncProjCLM_eq_self_of_mem hmem_n]
  obtain ⟨N, hN⟩ := ha_fix
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  change CompletedProjectiveTensor.seminorm hp hq
    (CompletedProjectiveTensor.map (cantorTruncProjCLM n) (ContinuousLinearMap.id ℂ E) u - u) < ε
  have hsplit :
      CompletedProjectiveTensor.map (cantorTruncProjCLM n) (ContinuousLinearMap.id ℂ E) u - u =
      CompletedProjectiveTensor.map (cantorTruncProjCLM n) (ContinuousLinearMap.id ℂ E)
        (u - (a : CompletedProjectiveTensor ℂ _ E)) +
      ((a : CompletedProjectiveTensor ℂ _ E) - u) := by
    rw [map_sub, hN n hn]; abel
  rw [hsplit]
  have h1 : CompletedProjectiveTensor.seminorm hp hq
      (CompletedProjectiveTensor.map (cantorTruncProjCLM n) (ContinuousLinearMap.id ℂ E)
        (u - (a : CompletedProjectiveTensor ℂ _ E))) ≤
      CompletedProjectiveTensor.seminorm hpmax hq ((a : CompletedProjectiveTensor ℂ _ E) - u) := by
    have hmap_le : ∀ w : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) E,
        CompletedProjectiveTensor.seminorm hp hq
          (CompletedProjectiveTensor.map (cantorTruncProjCLM n) (ContinuousLinearMap.id ℂ E) w) ≤
        CompletedProjectiveTensor.seminorm hpmax hq w := fun w ↦ by
      induction w using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le
          ((CompletedProjectiveTensor.continuous_seminorm hp hq).comp
            (CompletedProjectiveTensor.map (cantorTruncProjCLM n)
              (ContinuousLinearMap.id ℂ E)).continuous)
          (CompletedProjectiveTensor.continuous_seminorm hpmax hq)
      | ih b =>
        rw [CompletedProjectiveTensor.map_coe, CompletedProjectiveTensor.seminorm_coe,
          CompletedProjectiveTensor.seminorm_coe]
        refine (Seminorm.projectiveTensor_map_le (p₁ := p') (p₂ := p) (q₁ := q) (q₂ := q)
          (f := (cantorTruncProjCLM n).toLinearMap) (g := LinearMap.id)
          (C₁ := 1) (C₂ := 1)
          (fun f ↦ by simpa using hple n f) (fun e ↦ by simp) b.toTensorProduct).trans ?_
        rw [one_mul, one_mul]
        exact Seminorm.projectiveTensor_mono (le_sup_right : p' ≤ pmax) le_rfl b.toTensorProduct
    have hneg := hmap_le (u - (a : CompletedProjectiveTensor ℂ _ E))
    have hnorm_neg :
        CompletedProjectiveTensor.seminorm hpmax hq (u - (a : CompletedProjectiveTensor ℂ _ E)) =
        CompletedProjectiveTensor.seminorm hpmax hq
          ((a : CompletedProjectiveTensor ℂ _ E) - u) := by
      rw [← neg_sub (a : CompletedProjectiveTensor ℂ _ E) u]
      exact map_neg_eq_map _ _
    exact hneg.trans_eq hnorm_neg
  have h2 : CompletedProjectiveTensor.seminorm hp hq ((a : CompletedProjectiveTensor ℂ _ E) - u) ≤
      CompletedProjectiveTensor.seminorm hpmax hq ((a : CompletedProjectiveTensor ℂ _ E) - u) := by
    have hmono : ∀ w : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) E,
        CompletedProjectiveTensor.seminorm hp hq w ≤
          CompletedProjectiveTensor.seminorm hpmax hq w := fun w ↦ by
      induction w using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le (CompletedProjectiveTensor.continuous_seminorm hp hq)
          (CompletedProjectiveTensor.continuous_seminorm hpmax hq)
      | ih b =>
        rw [CompletedProjectiveTensor.seminorm_coe, CompletedProjectiveTensor.seminorm_coe]
        exact Seminorm.projectiveTensor_mono (le_sup_left : p ≤ pmax) le_rfl b.toTensorProduct
    exact hmono _
  calc CompletedProjectiveTensor.seminorm hp hq _
      ≤ CompletedProjectiveTensor.seminorm hp hq _ +
          CompletedProjectiveTensor.seminorm hp hq _ := map_add_le_add _ _ _
    _ ≤ CompletedProjectiveTensor.seminorm hpmax hq ((a : CompletedProjectiveTensor ℂ _ E) - u) +
          CompletedProjectiveTensor.seminorm hpmax hq ((a : CompletedProjectiveTensor ℂ _ E) - u) :=
        add_le_add h1 h2
    _ < ε / 2 + ε / 2 := add_lt_add ha_dist ha_dist
    _ = ε := add_halves ε

private def evalExpSchwartzPosCLM (t : ℝ≥0ˣ) : ExpSchwartzPos →L[ℂ] ℂ where
  toFun g := g.toFun t
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := by
    have heq : (fun g : ExpSchwartzPos ↦ g.toFun t) =
        (fun f : ExpSchwartzReal ↦ f.toFun Fin.elim0 () (logNNRealUnitsHomeomorph t)) ∘
          expSchwartzPosEquivReal := funext fun g ↦ by
      change g.toFun t = (expSchwartzPosEquivReal g).eval (logNNRealUnitsHomeomorph t)
      rw [expSchwartzPosEquivReal_eval, logNNRealUnitsHomeomorph_apply, expNNRealUnits_log]
    rw [heq]
    exact (ExpSchwartzTorusReal.continuous_eval Fin.elim0 () (logNNRealUnitsHomeomorph t)).comp
      expSchwartzPosEquivReal.continuous

@[simp] private theorem evalExpSchwartzPosCLM_apply (t : ℝ≥0ˣ) (g : ExpSchwartzPos) :
    evalExpSchwartzPosCLM t g = g.toFun t := rfl

/-- Continuous bilinear point evaluation `(f, g) ↦ f(x) * g(t)` extended to
`CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →L[ℂ]
ℂ`. -/
private def evalTensorCantorCLM (x : ℕ → DiscreteZMod2) (t : ℝ≥0ˣ) :
    CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos →L[ℂ] ℂ :=
  let evF : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →L[ℂ] ℂ :=
    ⟨{ toFun := fun f ↦ f.toFun x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      SchwartzBruhatCompact.continuous_eval x⟩
  let evE : ExpSchwartzPos →L[ℂ] ℂ := evalExpSchwartzPosCLM t
  let B_xt : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →ₗ[ℂ] ExpSchwartzPos →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (evF f) • evE.toLinearMap
      map_add' := fun _ _ ↦ by ext _; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext _; simp [mul_assoc] }
  let L_xt :
      ProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →ₗ[ℂ] ℂ :=
    (TensorProduct.lift B_xt).comp (ProjectiveTensor.equiv ℂ _ _).toLinearMap
  have hL_cont : Continuous L_xt := by
    refine WithSeminorms.continuous_of_isBounded
      (ProjectiveTensor.withSeminorms (𝕜 := ℂ)
        (E := SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (F := ExpSchwartzPos))
      (norm_withSeminorms ℂ ℂ) L_xt fun _ ↦ ?_
    let qF : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :=
      (normSeminorm ℂ ℂ).comp evF.toLinearMap
    let qE : Seminorm ℂ ExpSchwartzPos := (normSeminorm ℂ ℂ).comp evE.toLinearMap
    refine ⟨{(⟨qF, continuous_norm.comp evF.continuous⟩,
      ⟨qE, continuous_norm.comp evE.continuous⟩)}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    refine Seminorm.le_def.2 fun u ↦ ?_
    have hle := Seminorm.apply_lift_le_mul_projectiveTensor qF qE (normSeminorm ℂ ℂ) B_xt
      (fun f g ↦ by change ‖evF f * evE g‖ ≤ 1 * ‖evF f‖ * ‖evE g‖; rw [norm_mul, one_mul])
      u.toTensorProduct
    rwa [one_mul] at hle
  (ContinuousLinearMap.mk L_xt hL_cont).fromCompletion

private theorem evalTensorCantorCLM_tmul (x : ℕ → DiscreteZMod2) (t : ℝ≥0ˣ)
    (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (g : ExpSchwartzPos) :
    evalTensorCantorCLM x t (CompletedProjectiveTensor.tmul ℂ _ _ f g) = f.toFun x * g.toFun t := by
  dsimp only [evalTensorCantorCLM]
  rw [CompletedProjectiveTensor.tmul_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  simp

/-- Shared coordinate torus homomorphism `(ℕ → DiscreteZMod2) →ₜ* 𝕋^n`. -/
def cantorCoordTorusHom (n : ℕ) : TorusHom (ℕ → DiscreteZMod2) where
  dim := n
  proj :=
    { toFun := fun g ↦ Multiplicative.ofAdd fun i : Fin n ↦
        Multiplicative.toAdd (circleMulEquivUnitAddCircle
          (SchwartzBruhatCompact.cantorCoordChar i.1 g))
      map_one' := by apply Multiplicative.toAdd.injective; ext i; simp [map_one]
      map_mul' := fun g₁ g₂ ↦ by apply Multiplicative.toAdd.injective; ext i; simp [map_mul]
      continuous_toFun := continuous_pi fun i ↦
        circleMulEquivUnitAddCircle.continuous.comp
          (SchwartzBruhatCompact.cantorCoordChar i.1).continuous }

/-- Shared smooth cylinder polynomial on `𝕋^n` for `v : Fin n → DiscreteZMod2`. -/
def cantorCylinderPoly (n : ℕ) (v : Fin n → DiscreteZMod2) : SmoothTorusFin n Unit :=
  let pad : ℕ → DiscreteZMod2 := fun i ↦ if h : i < n then v ⟨i, h⟩ else 1
  { toFun := fun z _ ↦
      ∏ i : Fin n, ((1 + ((SchwartzBruhatCompact.cantorCoordChar i.1 pad : Circle) : ℂ) *
        Complex.exp ((2 * Real.pi * z i : ℝ) * Complex.I)) / 2)
    periodic' := fun z k _ ↦ Finset.prod_congr rfl fun i _ ↦ by
      have hadd : ((2 * Real.pi * (z i + (k i : ℝ)) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * z i : ℝ) : ℂ) * Complex.I +
            (k i : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    smooth' := fun _ ↦ contDiff_prod fun i _ ↦
      ((contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff)).mul
          contDiff_const)))).div_const 2) }

private theorem cantorCoordTorusHom_proj_eq (n : ℕ) (x : ℕ → DiscreteZMod2) :
    (cantorCoordTorusHom n).proj x =
      Multiplicative.ofAdd (fun i : Fin n ↦
        (((ZMod.val (Multiplicative.toAdd (x i.1)) : ℝ) / 2 : ℝ) : UnitAddCircle)) := by
  apply Multiplicative.toAdd.injective; ext i
  change Multiplicative.toAdd (circleMulEquivUnitAddCircle
    (AddCircle.toCircle (((ZMod.val (Multiplicative.toAdd (x i.1)) : ℝ) / 2 : ℝ) :
      UnitAddCircle))) = _
  rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
  rfl

/-- Indicator function in `SchwartzBruhatCompact (ℕ → DiscreteZMod2)` of the cylinder set matching
`v : Fin n → DiscreteZMod2` on the first `n` coordinates. -/
private def cantorCylinderInd (n : ℕ) (v : Fin n → DiscreteZMod2) :
    SchwartzBruhatCompact (ℕ → DiscreteZMod2) :=
  SchwartzBruhatCompact.stepMap (cantorCoordTorusHom n) (cantorCylinderPoly n v)

private theorem cantorCylinderInd_toFun (n : ℕ) (v : Fin n → DiscreteZMod2)
    (x : ℕ → DiscreteZMod2) :
    (cantorCylinderInd n v).toFun x =
      by classical exact if (∀ i : Fin n, x i.1 = v i) then 1 else 0 := by
  classical
  let pad : ℕ → DiscreteZMod2 := fun i ↦ if h : i < n then v ⟨i, h⟩ else 1
  let z : Fin n → ℝ := fun i ↦ (ZMod.val (Multiplicative.toAdd (x i.1)) : ℝ) / 2
  change (SmoothTorusFin.evalTorus (cantorCylinderPoly n v)
    ((cantorCoordTorusHom n).proj x, ())) = _
  rw [cantorCoordTorusHom_proj_eq n x, SmoothTorusFin.evalTorus_mk]
  have hzmod_cases : ∀ a : DiscreteZMod2,
      Multiplicative.toAdd a = (0 : ZMod 2) ∨ Multiplicative.toAdd a = (1 : ZMod 2) := fun a ↦ by
    have hlt : ZMod.val (Multiplicative.toAdd a) < 2 := ZMod.val_lt (Multiplicative.toAdd a)
    have h01 : ZMod.val (Multiplicative.toAdd a) = 0 ∨ ZMod.val (Multiplicative.toAdd a) = 1 := by
      omega
    have hval1 : ZMod.val (1 : ZMod 2) = 1 := rfl
    rcases h01 with h0 | h1
    · exact Or.inl (ZMod.val_injective 2 (h0.trans ZMod.val_zero.symm))
    · exact Or.inr (ZMod.val_injective 2 (h1.trans hval1.symm))
  have hchar_val : ∀ a : DiscreteZMod2,
      ((AddCircle.toCircle (((ZMod.val (Multiplicative.toAdd a) : ℝ) / 2 : ℝ) :
        UnitAddCircle) : Circle) : ℂ) = if Multiplicative.toAdd a = 0 then 1 else -1 := fun a ↦ by
    rcases hzmod_cases a with h0 | h1
    · simp only [h0, ↓reduceIte, ZMod.val_zero, Nat.cast_zero, zero_div]
      have := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := 0)
      rw [fourier_one] at this; rw [this]; simp
    · simp only [h1, one_ne_zero, ↓reduceIte, ZMod.val_one, Nat.cast_one]
      have := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := (1 : ℝ) / 2)
      rw [fourier_one] at this; rw [this]
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (((1 : ℝ) / 2 : ℝ) : ℂ) /
          ((1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_pi_mul_I]
  have hfactor : ∀ i : Fin n,
      (1 + ((SchwartzBruhatCompact.cantorCoordChar i.1 pad : Circle) : ℂ) *
        Complex.exp ((2 * Real.pi * z i : ℝ) * Complex.I)) / 2 =
      if x i.1 = v i then 1 else 0 := fun i ↦ by
    have hexp_x : Complex.exp ((2 * Real.pi * z i : ℝ) * Complex.I) =
        ((SchwartzBruhatCompact.cantorCoordChar i.1 x : Circle) : ℂ) := by
      have htc := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := z i)
      rw [fourier_one] at htc
      change Complex.exp _ = (AddCircle.toCircle (z i : UnitAddCircle) : ℂ)
      rw [htc]; congr 1; push_cast; ring
    rw [hexp_x]
    have hpad_i : pad i.1 = v i := by simp [pad, i.2]
    have hcx : ((SchwartzBruhatCompact.cantorCoordChar i.1 x : Circle) : ℂ) =
        if Multiplicative.toAdd (x i.1) = 0 then 1 else -1 := hchar_val (x i.1)
    have hcv : ((SchwartzBruhatCompact.cantorCoordChar i.1 pad : Circle) : ℂ) =
        if Multiplicative.toAdd (v i) = 0 then 1 else -1 := by
      have hc := hchar_val (v i)
      change ((AddCircle.toCircle
        (((ZMod.val (Multiplicative.toAdd (pad i.1)) : ℝ) / 2 : ℝ) : UnitAddCircle) :
          Circle) : ℂ) = _
      rwa [hpad_i]
    rw [hcx, hcv]
    rcases hzmod_cases (x i.1) with hx0 | hx1 <;> rcases hzmod_cases (v i) with hv0 | hv1
    · have heq : x i.1 = v i := Multiplicative.toAdd.injective (hx0.trans hv0.symm)
      simp [heq, hv0]
    · have hne : x i.1 ≠ v i := fun h ↦ by
        have := congrArg Multiplicative.toAdd h
        rw [hx0, hv1] at this; exact zero_ne_one this
      simp [hne, hx0, hv1]
    · have hne : x i.1 ≠ v i := fun h ↦ by
        have := congrArg Multiplicative.toAdd h
        rw [hx1, hv0] at this; exact one_ne_zero this
      simp [hne, hx1, hv0]
    · have heq : x i.1 = v i := Multiplicative.toAdd.injective (hx1.trans hv1.symm)
      simp [heq, hv1]
  change (∏ i : Fin n, ((1 + ((SchwartzBruhatCompact.cantorCoordChar i.1 pad : Circle) : ℂ) *
      Complex.exp ((2 * Real.pi * z i : ℝ) * Complex.I)) / 2)) = _
  simp_rw [hfactor]
  by_cases hall_eq : ∀ i : Fin n, x i.1 = v i
  · simp [hall_eq]
  · rw [ite_eq_right hall_eq]
    push Not at hall_eq
    obtain ⟨i₀, hi₀⟩ := hall_eq
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

private theorem cantorStep_eq_sum_cylinderInd (n : ℕ)
    {f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)} (hf : f ∈ SchwartzBruhatCompact.cantorStep n) :
    f = ∑ v : Fin n → DiscreteZMod2,
      f.toFun (fun i ↦ if h : i < n then v ⟨i, h⟩ else 1) • cantorCylinderInd n v := by
  classical
  apply SchwartzBruhatCompact.ext; intro x
  let evX : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ g.toFun x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsum : (∑ v : Fin n → DiscreteZMod2,
      f.toFun (fun i ↦ if h : i < n then v ⟨i, h⟩ else 1) • cantorCylinderInd n v).toFun x =
      ∑ v : Fin n → DiscreteZMod2,
        f.toFun (fun i ↦ if h : i < n then v ⟨i, h⟩ else 1) * (cantorCylinderInd n v).toFun x := by
    change evX (∑ v : Fin n → DiscreteZMod2,
      f.toFun (fun i ↦ if h : i < n then v ⟨i, h⟩ else 1) • cantorCylinderInd n v) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ rfl
  rw [hsum]
  simp_rw [cantorCylinderInd_toFun]
  let vx : Fin n → DiscreteZMod2 := fun i ↦ x i.1
  rw [Finset.sum_eq_single vx]
  · rw [ite_eq_left (fun i ↦ rfl), mul_one]
    exact hf x _ fun i hi ↦ by simp [vx, hi]
  · intro v _ hne
    have hnot : ¬ ∀ i : Fin n, x i.1 = v i := fun h ↦ hne (funext fun i ↦ (h i).symm)
    rw [ite_eq_right hnot, mul_zero]
  · intro h; exact absurd (Finset.mem_univ vx) h

/-- Finite-dimensional cylinder coordinate map on `CompletedProjectiveTensor`. -/
def cantorCylinderCoordCLM (n : ℕ) (v : Fin n → DiscreteZMod2)
    (P : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →L[ℂ]
      SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :
    CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →L[ℂ]
      ExpSchwartzPos :=
  let pad : ℕ → DiscreteZMod2 := fun i ↦ if h : i < n then v ⟨i, h⟩ else 1
  let evv : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →L[ℂ] ℂ :=
    ⟨{ toFun := fun f ↦ (P f).toFun pad, map_add' := fun _ _ ↦ by simp,
       map_smul' := fun _ _ ↦ by simp },
      (SchwartzBruhatCompact.continuous_eval pad).comp P.continuous⟩
  let Bv : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →ₗ[ℂ] ExpSchwartzPos →ₗ[ℂ] ExpSchwartzPos :=
    { toFun := fun f ↦ (evv f) • LinearMap.id
      map_add' := fun _ _ ↦ by ext _; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext _; simp [mul_smul] }
  let Lv : ProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →ₗ[ℂ]
      ExpSchwartzPos :=
    (TensorProduct.lift Bv).comp (ProjectiveTensor.equiv ℂ _ _).toLinearMap
  have hLv : Continuous Lv := by
    refine WithSeminorms.continuous_of_isBounded
      (ProjectiveTensor.withSeminorms (𝕜 := ℂ)
        (E := SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (F := ExpSchwartzPos))
      (ExpSchwartzPos.withSeminorms ℂ) Lv fun ⟨α, d⟩ ↦ ?_
    let qF : Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :=
      (normSeminorm ℂ ℂ).comp evv.toLinearMap
    let qE : Seminorm ℂ ExpSchwartzPos := ExpSchwartzPos.seminormFamily ℂ (α, d)
    refine ⟨{(⟨qF, continuous_norm.comp evv.continuous⟩,
      ⟨qE, (ExpSchwartzPos.withSeminorms ℂ).continuous_seminorm (α, d)⟩)}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    refine Seminorm.le_def.2 fun z ↦ ?_
    have hle := Seminorm.apply_lift_le_mul_projectiveTensor qF qE qE Bv
      (fun f g ↦ by change qE (evv f • g) ≤ 1 * ‖evv f‖ * qE g; rw [map_smul_eq_mul, one_mul])
      z.toTensorProduct
    rwa [one_mul] at hle
  (ContinuousLinearMap.mk Lv hLv).fromCompletion

private theorem cantorCylinderCoordCLM_tmul (n : ℕ) (v : Fin n → DiscreteZMod2)
    (P : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →L[ℂ]
      SchwartzBruhatCompact (ℕ → DiscreteZMod2))
    (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (g : ExpSchwartzPos) :
    cantorCylinderCoordCLM n v P (CompletedProjectiveTensor.tmul ℂ _ _ f g) =
      (P f).toFun (fun i ↦ if h : i < n then v ⟨i, h⟩ else 1) • g := by
  dsimp only [cantorCylinderCoordCLM]
  rw [CompletedProjectiveTensor.tmul_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private def tmulLeftCantorCLM (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :
    ExpSchwartzPos →L[ℂ]
      CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos where
  toLinearMap := CompletedProjectiveTensor.tmul ℂ _ _ f
  cont := (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_right f)

/-- Decomposition of `(P ⊗̂ id) u` as a finite sum of pure tensors whenever `P` lands in
`cantorStep n`. -/
private theorem map_eq_sum_cylinderInd (n : ℕ)
    (P : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →L[ℂ]
      SchwartzBruhatCompact (ℕ → DiscreteZMod2))
    (hP : ∀ f, P f ∈ SchwartzBruhatCompact.cantorStep n)
    (u : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos) :
    CompletedProjectiveTensor.map P (ContinuousLinearMap.id ℂ ExpSchwartzPos) u =
      ∑ v : Fin n → DiscreteZMod2,
        CompletedProjectiveTensor.tmul ℂ _ _ (cantorCylinderInd n v)
          (cantorCylinderCoordCLM n v P u) := by
  have hclm : CompletedProjectiveTensor.map P (ContinuousLinearMap.id ℂ ExpSchwartzPos) =
      ∑ v : Fin n → DiscreteZMod2,
        (tmulLeftCantorCLM (cantorCylinderInd n v)).comp (cantorCylinderCoordCLM n v P) := by
    apply CompletedProjectiveTensor.continuousLinearMap_ext
    intro f g
    rw [CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.id_apply, sum_apply]
    nth_rw 1 [cantorStep_eq_sum_cylinderInd n (hP f)]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, cantorCylinderCoordCLM_tmul]
    change CompletedProjectiveTensor.tmul ℂ _ _
        ((P f).toFun (fun i ↦ if h : i < n then v ⟨i, h⟩ else 1) • cantorCylinderInd n v) g =
      CompletedProjectiveTensor.tmul ℂ _ _ (cantorCylinderInd n v)
        ((P f).toFun (fun i ↦ if h : i < n then v ⟨i, h⟩ else 1) • g)
    rw [map_smul, LinearMap.smul_apply]
    exact ((CompletedProjectiveTensor.tmul ℂ _ _ (cantorCylinderInd n v)).map_smul _ g).symm
  have hval := DFunLike.congr_fun hclm u
  rw [sum_apply] at hval
  exact hval.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- Every von Neumann bounded subset `B` of
`CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos` is
eventually annihilated by the cylinder layer projections `(cantorLayerCLM k ⊗̂ id)`. -/
theorem exists_layer_vanish_of_isVonNBounded_completedProjectiveTensor
    {B : Set (CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos)}
    (hB : IsVonNBounded ℂ B) :
    ∃ M : ℕ, ∀ k ≥ M, ∀ u ∈ B,
      CompletedProjectiveTensor.map (cantorLayerCLM k)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) u = 0 := by
  classical
  by_contra! hall
  choose k_of hk_ge u_of hu_B hne using hall
  let seqK : ℕ → ℕ := Nat.rec (k_of 0) fun n prev ↦ k_of (prev + 1)
  have hseqK_strict : StrictMono seqK := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hk_ge (seqK n + 1))
  let seqU : ℕ → CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos := fun n ↦ Nat.rec (u_of 0) (fun m _ ↦ u_of (seqK m + 1)) n
  have hseqU_B : ∀ n, seqU n ∈ B := fun n ↦ by
    cases n with
    | zero => exact hu_B 0
    | succ m => exact hu_B (seqK m + 1)
  have hseqU_ne : ∀ n,
      CompletedProjectiveTensor.map (cantorLayerCLM (seqK n))
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) (seqU n) ≠ 0 := fun n ↦ by
    cases n with
    | zero => exact hne 0
    | succ m => exact hne (seqK m + 1)
  have hpick_pt : ∀ n : ℕ, ∃ (x : ℕ → DiscreteZMod2) (t : ℝ≥0ˣ),
      evalTensorCantorCLM x t (CompletedProjectiveTensor.map (cantorLayerCLM (seqK n))
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) (seqU n)) ≠ 0 := fun n ↦ by
    by_contra! hall0
    apply hseqU_ne n
    have hmem : ∀ f, cantorLayerCLM (seqK n) f ∈ SchwartzBruhatCompact.cantorStep (seqK n + 1) :=
      fun f ↦ Submodule.sub_mem _ (cantorTruncProjCLM_mem (seqK n + 1) f)
        (fun a b hab ↦ cantorTruncProjCLM_mem (seqK n) f a b fun i hi ↦
          hab i (Nat.lt_succ_of_lt hi))
    rw [map_eq_sum_cylinderInd (seqK n + 1) (cantorLayerCLM (seqK n)) hmem (seqU n)]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hcoord0 :
        cantorCylinderCoordCLM (seqK n + 1) v (cantorLayerCLM (seqK n)) (seqU n) = 0 := by
      apply ExpSchwartzPos.ext; intro t
      let pad : ℕ → DiscreteZMod2 := fun i ↦ if h : i < seqK n + 1 then v ⟨i, h⟩ else 1
      have hev : (evalExpSchwartzPosCLM t).comp
          (cantorCylinderCoordCLM (seqK n + 1) v (cantorLayerCLM (seqK n))) =
          (evalTensorCantorCLM pad t).comp (CompletedProjectiveTensor.map (cantorLayerCLM (seqK n))
            (ContinuousLinearMap.id ℂ ExpSchwartzPos)) := by
        apply CompletedProjectiveTensor.continuousLinearMap_ext
        intro f g
        simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
          ContinuousLinearMap.id_apply, evalTensorCantorCLM_tmul, cantorCylinderCoordCLM_tmul,
          evalExpSchwartzPosCLM_apply, ExpSchwartzPos.smul_toFun]
        rfl
      have hval := DFunLike.congr_fun hev (seqU n)
      simp only [ContinuousLinearMap.comp_apply, evalExpSchwartzPosCLM_apply] at hval
      rw [hval]
      exact hall0 pad t
    rw [hcoord0, map_zero]
  choose x_of t_of hval_ne using hpick_pt
  let cval : ℕ → ℝ := fun n ↦
    ‖evalTensorCantorCLM (x_of n) (t_of n) (CompletedProjectiveTensor.map (cantorLayerCLM (seqK n))
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) (seqU n))‖
  have hcval_pos : ∀ n, 0 < cval n := fun n ↦ norm_pos_iff.mpr (hval_ne n)
  let rE : Seminorm ℂ ExpSchwartzPos := ExpSchwartzPos.seminormFamily ℂ (0, 0)
  have hrE_cont : Continuous rE := (ExpSchwartzPos.withSeminorms ℂ).continuous_seminorm (0, 0)
  have hqLayer_ex : ∃ qLayer : ℕ → Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
      (∀ k, Continuous (qLayer k)) ∧
      ∀ (N : ℕ) (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)),
        qLayer (seqK N) (cantorLayerCLM (seqK N) f) =
          (((N : ℝ) + 1) / cval N) * ‖(cantorLayerCLM (seqK N) f).toFun (x_of N)‖ := by
    let qBase : ℕ → Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) := fun n ↦
      let scale : ℝ≥0 := ⟨((n : ℝ) + 1) / cval n, by positivity⟩
      let evX : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →ₗ[ℂ] ℂ :=
        { toFun := fun f ↦ f.toFun (x_of n), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
      scale • ((normSeminorm ℂ ℂ).comp evX)
    let qLayer : ℕ → Seminorm ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :=
      Function.extend seqK qBase (fun _ ↦ 0)
    refine ⟨qLayer, fun k ↦ (Classical.em (∃ n : ℕ, seqK n = k)).elim
      (fun ⟨n, hn⟩ ↦ by
        subst hn; dsimp only [qLayer]
        rw [hseqK_strict.injective.extend_apply]
        exact continuous_const.mul (continuous_norm.comp
          (SchwartzBruhatCompact.continuous_eval (x_of n))))
      (fun h ↦ by
        dsimp only [qLayer]
        rw [Function.extend_apply' _ _ _ h]; exact continuous_const),
      fun N f ↦ by
        dsimp only [qLayer]
        rw [hseqK_strict.injective.extend_apply]; rfl⟩
  obtain ⟨qLayer, hqLayer_cont, hqLayer_apply⟩ := hqLayer_ex
  obtain ⟨pF_glob, hpF_glob_cont, hpF_glob_eq⟩ :=
    continuous_tsum_cantorLayer_seminorm qLayer hqLayer_cont
  obtain ⟨C, hC⟩ :=
    (CompletedProjectiveTensor.seminorm hpF_glob_cont hrE_cont).isBornivorous_of_continuous
      (CompletedProjectiveTensor.continuous_seminorm hpF_glob_cont hrE_cont) B hB
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hle_N : ((N : ℝ) + 1) ≤
      CompletedProjectiveTensor.seminorm hpF_glob_cont hrE_cont (seqU N) := by
    let φN : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
        ExpSchwartzPos →L[ℂ] ℂ :=
      (((N : ℝ) + 1) / cval N : ℝ) •
        ((evalTensorCantorCLM (x_of N) (t_of N)).comp
          (CompletedProjectiveTensor.map (cantorLayerCLM (seqK N))
            (ContinuousLinearMap.id ℂ ExpSchwartzPos)))
    have hφN_le : ∀ u, ‖φN u‖ ≤ CompletedProjectiveTensor.seminorm hpF_glob_cont hrE_cont u := by
      intro u
      induction u using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le (continuous_norm.comp φN.continuous)
          (CompletedProjectiveTensor.continuous_seminorm hpF_glob_cont hrE_cont)
      | ih a =>
        rw [CompletedProjectiveTensor.seminorm_coe]
        let B_N : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →ₗ[ℂ] ExpSchwartzPos →ₗ[ℂ] ℂ :=
          { toFun := fun f ↦
              { toFun := fun g ↦ (((((N : ℝ) + 1) / cval N : ℝ) : ℂ)) *
                  ((cantorLayerCLM (seqK N) f).toFun (x_of N) * g.toFun (t_of N))
                map_add' := fun _ _ ↦ by simp [mul_add]
                map_smul' := fun _ _ ↦ by simp; ring }
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul, mul_add]
            map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
        have hφN_eq : φN (a : CompletedProjectiveTensor ℂ _ _) =
            TensorProduct.lift B_N a.toTensorProduct := by
          have hlin : (φN.comp (UniformSpace.Completion.toComplL (S := ℂ))).toLinearMap =
              (TensorProduct.lift B_N).comp (ProjectiveTensor.equiv ℂ _ _).toLinearMap := by
            apply ProjectiveTensor.linearMap_ext
            intro f g
            have hlhs : (φN.comp (UniformSpace.Completion.toComplL (S := ℂ))).toLinearMap
                (ProjectiveTensor.tmul ℂ _ _ f g) =
                (((N : ℝ) + 1) / cval N : ℝ) •
                  evalTensorCantorCLM (x_of N) (t_of N)
                    (CompletedProjectiveTensor.tmul ℂ _ _ (cantorLayerCLM (seqK N) f) g) := by
              change φN (CompletedProjectiveTensor.tmul ℂ _ _ f g) = _
              simp [φN]
            have hrhs : ((TensorProduct.lift B_N).comp (ProjectiveTensor.equiv ℂ _ _).toLinearMap)
                (ProjectiveTensor.tmul ℂ _ _ f g) =
                (((((N : ℝ) + 1) / cval N : ℝ) : ℂ)) *
                  ((cantorLayerCLM (seqK N) f).toFun (x_of N) * g.toFun (t_of N)) := rfl
            rw [hlhs, hrhs, evalTensorCantorCLM_tmul, Complex.real_smul]
          exact DFunLike.congr_fun hlin a
        rw [hφN_eq]
        have hle := Seminorm.apply_lift_le_mul_projectiveTensor pF_glob rE (normSeminorm ℂ ℂ) B_N
          (C := 1) (fun f g ↦ ?_) a.toTensorProduct
        · rw [one_mul] at hle; exact hle
        · change ‖(((((N : ℝ) + 1) / cval N : ℝ) : ℂ)) *
              ((cantorLayerCLM (seqK N) f).toFun (x_of N) * g.toFun (t_of N))‖ ≤
            1 * pF_glob f * rE g
          rw [one_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by positivity) (hcval_pos N).le)]
          have hg_le : ‖g.toFun (t_of N)‖ ≤ rE g := by
            have h1 := ExpSchwartzTorusReal.norm_toFun_le_seminorm (expSchwartzPosEquivReal g) 0
              Fin.elim0 () (logNNRealUnitsHomeomorph (t_of N))
            have heval : (expSchwartzPosEquivReal g).toFun Fin.elim0 ()
                (logNNRealUnitsHomeomorph (t_of N)) = g.toFun (t_of N) := by
              change (expSchwartzPosEquivReal g).eval (logNNRealUnitsHomeomorph (t_of N)) =
                g.toFun (t_of N)
              rw [expSchwartzPosEquivReal_eval, logNNRealUnitsHomeomorph_apply, expNNRealUnits_log]
            have hsem : ExpSchwartzTorusReal.seminorm ℂ 0 PUnit 0 0 (expSchwartzPosEquivReal g) =
                rE g := rfl
            have hexp0 : Real.exp ((0 : ℕ) * |logNNRealUnitsHomeomorph (t_of N)|) = 1 := by simp
            rwa [heval, hsem, hexp0, one_mul] at h1
          have hf_le : (((N : ℝ) + 1) / cval N) * ‖(cantorLayerCLM (seqK N) f).toFun (x_of N)‖ ≤
              pF_glob f := by
            obtain ⟨mf, hmf⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
            let M := max mf (seqK N + 1)
            have hfM : f ∈ SchwartzBruhatCompact.cantorStep M :=
              SchwartzBruhatCompact.cantorStrictLFSequence.mono (le_max_left _ _) hmf
            rw [hpF_glob_eq M f hfM, ← hqLayer_apply N f]
            exact Finset.single_le_sum (f := fun k ↦ qLayer k (cantorLayerCLM k f))
              (fun k _ ↦ apply_nonneg (qLayer k) _)
              (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self (seqK N))
                (le_max_right mf (seqK N + 1))))
          calc (((N : ℝ) + 1) / cval N) *
                (‖(cantorLayerCLM (seqK N) f).toFun (x_of N)‖ * ‖g.toFun (t_of N)‖)
              = ((((N : ℝ) + 1) / cval N) * ‖(cantorLayerCLM (seqK N) f).toFun (x_of N)‖) *
                  ‖g.toFun (t_of N)‖ := by ring
            _ ≤ pF_glob f * rE g := mul_le_mul hf_le hg_le (norm_nonneg _) (apply_nonneg _ _)
    have hnorm_φN : ‖φN (seqU N)‖ = (N : ℝ) + 1 := by
      change ‖(((N : ℝ) + 1) / cval N : ℝ) •
        evalTensorCantorCLM (x_of N) (t_of N) (CompletedProjectiveTensor.map
          (cantorLayerCLM (seqK N)) (ContinuousLinearMap.id ℂ ExpSchwartzPos) (seqU N))‖ = _
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) (hcval_pos N).le)]
      exact div_mul_cancel₀ _ (hcval_pos N).ne'
    rw [← hnorm_φN]
    exact hφN_le (seqU N)
  have hle_C : CompletedProjectiveTensor.seminorm hpF_glob_cont hrE_cont (seqU N) ≤ C :=
    hC ⟨seqU N, hseqU_B N, rfl⟩
  linarith

/-- **Bounded sets lie in a single cylinder step**: every von Neumann bounded subset `B` of
`CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos` satisfies
`u = (cantorTruncProjCLM M ⊗̂ id) u` for all `u ∈ B` for a single uniform `M : ℕ`. -/
theorem exists_step_fix_of_isVonNBounded_completedProjectiveTensor
    {B : Set (CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos)}
    (hB : IsVonNBounded ℂ B) :
    ∃ M : ℕ, ∀ u ∈ B,
      CompletedProjectiveTensor.map (cantorTruncProjCLM M)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) u = u := by
  obtain ⟨M, hM⟩ := exists_layer_vanish_of_isVonNBounded_completedProjectiveTensor hB
  refine ⟨M, fun u hu ↦ ?_⟩
  have hlim := tendsto_cantorTruncProj_completedProjectiveTensor u
  have hconst : Tendsto (fun n : ℕ ↦ CompletedProjectiveTensor.map (cantorTruncProjCLM n)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) u) atTop
      (𝓝 (CompletedProjectiveTensor.map (cantorTruncProjCLM M)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    symm
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hstep : cantorTruncProjCLM (k + 1) = cantorTruncProjCLM k + cantorLayerCLM k := by
        ext f x; simp [cantorLayerCLM]
      rw [hstep, CompletedProjectiveTensor.map_add_left, add_apply,
        ih, hM k hk u hu, add_zero]
  exact tendsto_nhds_unique hconst hlim

/-- Monotonicity of cylinder step invariance on `CompletedProjectiveTensor`. -/
private theorem cantorTruncProj_map_fix_mono {m n : ℕ} (hmn : m ≤ n)
    {u : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos}
    (hum : CompletedProjectiveTensor.map (cantorTruncProjCLM m)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) u = u) :
    CompletedProjectiveTensor.map (cantorTruncProjCLM n)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) u = u := by
  have hcomp : (CompletedProjectiveTensor.map (cantorTruncProjCLM n)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos)).comp
    (CompletedProjectiveTensor.map (cantorTruncProjCLM m)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos)) =
    CompletedProjectiveTensor.map (cantorTruncProjCLM m)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) := by
    apply CompletedProjectiveTensor.continuousLinearMap_ext; intro f g
    simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
      ContinuousLinearMap.id_apply]
    rw [cantorTruncProjCLM_eq_self_of_mem
      (SchwartzBruhatCompact.cantorStrictLFSequence.mono hmn (cantorTruncProjCLM_mem m f))]
  have h := DFunLike.congr_fun hcomp u
  simpa only [ContinuousLinearMap.comp_apply, hum] using h

/-- General cylinder-compatible extension theorem: any sequence of continuous linear maps
`Φstep m : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos
→L[ℂ] W` compatible with `cantorTruncProjCLM` glues uniquely to a linear map on the completed
projective tensor product that maps bounded sets to bounded sets and is sequentially continuous. -/
private theorem exists_compatible_linearMap_of_cantorStepCLM
    {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (Φstep : ℕ → CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos →L[ℂ] W)
    (hcomp_step : ∀ {m n : ℕ}, m ≤ n →
      (Φstep n).comp (CompletedProjectiveTensor.map (cantorTruncProjCLM m)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos)) = Φstep m) :
    ∃ Φext : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
        ExpSchwartzPos →ₗ[ℂ] W,
      (∀ (m : ℕ) (u : CompletedProjectiveTensor ℂ
          (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos),
        CompletedProjectiveTensor.map (cantorTruncProjCLM m)
          (ContinuousLinearMap.id ℂ ExpSchwartzPos) u = u →
        Φext u = Φstep m u) ∧
      SeqContinuous Φext := by
  have hstab : ∀ u, ∃ m : ℕ, CompletedProjectiveTensor.map (cantorTruncProjCLM m)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) u = u := fun u ↦ by
    obtain ⟨m, hm⟩ := exists_step_fix_of_isVonNBounded_completedProjectiveTensor
      (isVonNBounded_singleton (𝕜 := ℂ) u)
    exact ⟨m, hm u (Set.mem_singleton u)⟩
  let Φfun : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos → W := fun u ↦ Φstep (hstab u).choose u
  have hΦ_eq : ∀ (m : ℕ) (u : CompletedProjectiveTensor ℂ
      (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos),
      CompletedProjectiveTensor.map (cantorTruncProjCLM m)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) u = u →
      Φfun u = Φstep m u := fun m u hum ↦ by
    let m₀ := (hstab u).choose
    have hm₀ := (hstab u).choose_spec
    have h1 : Φstep (max m m₀) u = Φstep m₀ u := by
      have h := DFunLike.congr_fun (hcomp_step (le_max_right m m₀)) u
      change Φstep (max m m₀) (CompletedProjectiveTensor.map (cantorTruncProjCLM m₀)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) u) = Φstep m₀ u at h
      rwa [hm₀] at h
    have h2 : Φstep (max m m₀) u = Φstep m u := by
      have h := DFunLike.congr_fun (hcomp_step (le_max_left m m₀)) u
      change Φstep (max m m₀) (CompletedProjectiveTensor.map (cantorTruncProjCLM m)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) u) = Φstep m u at h
      rwa [hum] at h
    exact h1.symm.trans h2
  let Φext : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos →ₗ[ℂ] W :=
    { toFun := Φfun
      map_add' := fun u v ↦ by
        obtain ⟨mu, hmu⟩ := hstab u
        obtain ⟨mv, hmv⟩ := hstab v
        let K := max mu mv
        have huK := cantorTruncProj_map_fix_mono (le_max_left mu mv) hmu
        have hvK := cantorTruncProj_map_fix_mono (le_max_right mu mv) hmv
        have huvK : CompletedProjectiveTensor.map (cantorTruncProjCLM K)
            (ContinuousLinearMap.id ℂ ExpSchwartzPos) (u + v) = u + v := by
          rw [map_add, huK, hvK]
        rw [hΦ_eq K (u + v) huvK, hΦ_eq K u huK, hΦ_eq K v hvK, map_add]
      map_smul' := fun c u ↦ by
        obtain ⟨mu, hmu⟩ := hstab u
        have hcu : CompletedProjectiveTensor.map (cantorTruncProjCLM mu)
            (ContinuousLinearMap.id ℂ ExpSchwartzPos) (c • u) = c • u := by
          rw [map_smul, hmu]
        rw [hΦ_eq mu (c • u) hcu, hΦ_eq mu u hmu, map_smul]; rfl }
  refine ⟨Φext, hΦ_eq, fun seq u hseq ↦ ?_⟩
  have hB : IsVonNBounded ℂ (Set.range seq ∪ {u}) :=
    (hseq.isVonNBounded_range ℂ).union (isVonNBounded_singleton (𝕜 := ℂ) u)
  obtain ⟨K, hK⟩ := exists_step_fix_of_isVonNBounded_completedProjectiveTensor hB
  have huK := hK u (Or.inr (Set.mem_singleton u))
  have hseqK : ∀ n, CompletedProjectiveTensor.map (cantorTruncProjCLM K)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) (seq n) = seq n :=
    fun n ↦ hK (seq n) (Or.inl ⟨n, rfl⟩)
  have hEq_seq : (Φext ∘ seq) = (Φstep K ∘ seq) :=
    funext fun n ↦ hΦ_eq K (seq n) (hseqK n)
  rw [hEq_seq, show Φext u = Φstep K u from hΦ_eq K u huK]
  exact (Φstep K).continuous.continuousAt.tendsto.comp hseq

/-- **Non-bornologicity in the non-Lie profinite case**:
$\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \widehat{\otimes}_\pi
\mathcal{S}_E(\mathbb{R}_{>0})$ is **not** a bornological space. -/
theorem not_bornologicalSpace_completedProjectiveTensor_cantor_expSchwartzPos :
    ¬ BornologicalSpace ℂ
      (CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos) := by
  intro hborn
  have htop := SchwartzBruhatCompact.cantorStrictLFSequence_topology_eq
  have _ : IsFrechetSpace ℂ ExpSchwartzPos := ExpSchwartzPos.isFrechetSpace
  have hclosed : ∀ m : ℕ, @IsClosed (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      SchwartzBruhatCompact.cantorStrictLFSequence.topology
      (SchwartzBruhatCompact.cantorStep m : Set (SchwartzBruhatCompact (ℕ → DiscreteZMod2))) := by
    intro m; rw [htop]; exact SchwartzBruhatCompact.isClosed_cantorStep m
  obtain ⟨Λ, hΛ_step, hΛ_not⟩ := exists_inductive_continuous_not_projectiveTensor_continuous
    (𝕜 := ℂ) (E := ExpSchwartzPos) SchwartzBruhatCompact.cantorStrictLFSequence hclosed
    not_isNormableSpace_expSchwartzPos
  have hΛ_not' : ¬ Continuous Λ := by
    revert hΛ_not; rw [htop]; intro h; exact h
  have hΨ_step : ∀ m : ℕ, ∃ Ψ : CompletedProjectiveTensor ℂ
      (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →L[ℂ] ℂ,
      ∀ (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (g : ExpSchwartzPos),
        Ψ (CompletedProjectiveTensor.tmul ℂ _ _ f g) =
          Λ (ProjectiveTensor.tmul ℂ _ _ (cantorTruncProjCLM m f) g) := fun m ↦ by
    let P := cantorTruncProjCLM m
    let cCLM : (Fin m → DiscreteZMod2) → CompletedProjectiveTensor ℂ
        (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →L[ℂ] ℂ := fun v ↦
      let evG : ExpSchwartzPos →ₗ[ℂ] ℂ :=
        { toFun := fun g ↦ Λ (ProjectiveTensor.tmul ℂ _ _ (cantorCylinderInd m v) g)
          map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add]
          map_smul' := fun c g ↦ by rw [map_smul, map_smul]; rfl }
      have hevG_cont : Continuous evG := by
        have _ : IsFrechetSpace ℂ (SchwartzBruhatCompact.cantorStep m) :=
          SchwartzBruhatCompact.cantorStrictLFSequence.stepFrechet m
        have _ : IsUniformAddGroup (SchwartzBruhatCompact.cantorStep m) :=
          IsFrechetSpace.isUniformAddGroup (𝕜 := ℂ)
        have hind_mem : cantorCylinderInd m v ∈ SchwartzBruhatCompact.cantorStep m :=
          fun x y hxy ↦ by
            rw [cantorCylinderInd_toFun, cantorCylinderInd_toFun]
            congr 1; exact propext ⟨fun h i ↦ (hxy i.1 i.2).symm.trans (h i),
              fun h i ↦ (hxy i.1 i.2).trans (h i)⟩
        let indM : SchwartzBruhatCompact.cantorStep m := ⟨cantorCylinderInd m v, hind_mem⟩
        have htmul_cont : Continuous
            (ProjectiveTensor.tmul ℂ (SchwartzBruhatCompact.cantorStep m) ExpSchwartzPos indM) :=
          ProjectiveTensor.continuous_tmul_right indM
        let _ : TopologicalSpace (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :=
          SchwartzBruhatCompact.cantorStrictLFSequence.topology
        let inclM : SchwartzBruhatCompact.cantorStep m →L[ℂ]
            SchwartzBruhatCompact (ℕ → DiscreteZMod2) :=
          SchwartzBruhatCompact.cantorStrictLFSequence.inclCLM m
        have hstep_m : Continuous (Λ.comp (ProjectiveTensor.map inclM
            (ContinuousLinearMap.id ℂ ExpSchwartzPos)).toLinearMap) := hΛ_step m
        have heq : (evG : ExpSchwartzPos → ℂ) =
            (Λ.comp (ProjectiveTensor.map inclM
              (ContinuousLinearMap.id ℂ ExpSchwartzPos)).toLinearMap) ∘
              ProjectiveTensor.tmul ℂ (SchwartzBruhatCompact.cantorStep m) ExpSchwartzPos indM :=
          funext fun g ↦ by
            change Λ (ProjectiveTensor.tmul ℂ _ _ (cantorCylinderInd m v) g) =
              Λ (ProjectiveTensor.map inclM _ (ProjectiveTensor.tmul ℂ _ _ indM g))
            rw [ProjectiveTensor.map_tmul]; rfl
        rw [heq]
        exact hstep_m.comp htmul_cont
      (ContinuousLinearMap.mk evG hevG_cont).comp (cantorCylinderCoordCLM m v P)
    refine ⟨∑ v : Fin m → DiscreteZMod2, cCLM v, fun f g ↦ ?_⟩
    rw [sum_apply]
    have hPf : P f = ∑ v : Fin m → DiscreteZMod2,
        (P f).toFun (fun i ↦ if h : i < m then v ⟨i, h⟩ else 1) • cantorCylinderInd m v :=
      cantorStep_eq_sum_cylinderInd m (cantorTruncProjCLM_mem m f)
    rw [hPf, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change Λ (ProjectiveTensor.tmul ℂ _ _ (cantorCylinderInd m v)
      (cantorCylinderCoordCLM m v P (CompletedProjectiveTensor.tmul ℂ _ _ f g))) = _
    rw [cantorCylinderCoordCLM_tmul, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
  choose Ψ hΨ using hΨ_step
  have hΨ_comp : ∀ {m n : ℕ}, m ≤ n →
      (Ψ n).comp (CompletedProjectiveTensor.map (cantorTruncProjCLM m)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos)) = Ψ m := fun {m n} hmn ↦ by
    apply CompletedProjectiveTensor.continuousLinearMap_ext; intro f g
    simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
      ContinuousLinearMap.id_apply, hΨ]
    rw [cantorTruncProjCLM_eq_self_of_mem
      (SchwartzBruhatCompact.cantorStrictLFSequence.mono hmn (cantorTruncProjCLM_mem m f))]
  obtain ⟨Λhat, hΛhat_eq, -⟩ := exists_compatible_linearMap_of_cantorStepCLM Ψ hΨ_comp
  have hΛhat_cont : Continuous Λhat := by
    refine BornologicalSpace.continuous_of_isVonNBounded_image_locallyConvex Λhat fun B hB ↦ ?_
    obtain ⟨M, hM⟩ := exists_step_fix_of_isVonNBounded_completedProjectiveTensor hB
    have hEq : Λhat '' B = (Ψ M) '' B := by
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨u, hu, hz⟩ ↦ ⟨u, hu, (hΛhat_eq M u (hM u hu)).symm.trans hz⟩,
             fun ⟨u, hu, hz⟩ ↦ ⟨u, hu, (hΛhat_eq M u (hM u hu)).trans hz⟩⟩
    rw [hEq]
    exact hB.image (Ψ M)
  have hΛ_eq : Λ = Λhat.comp (UniformSpace.Completion.toComplL (S := ℂ)).toLinearMap := by
    apply ProjectiveTensor.linearMap_ext; intro f g
    obtain ⟨m, hm⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
    have hfix : CompletedProjectiveTensor.map (cantorTruncProjCLM m)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos) (CompletedProjectiveTensor.tmul ℂ _ _ f g) =
        CompletedProjectiveTensor.tmul ℂ _ _ f g := by
      rw [CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.id_apply,
        cantorTruncProjCLM_eq_self_of_mem hm]
    change Λ (ProjectiveTensor.tmul ℂ _ _ f g) = Λhat (CompletedProjectiveTensor.tmul ℂ _ _ f g)
    rw [hΛhat_eq m _ hfix, hΨ m f g, cantorTruncProjCLM_eq_self_of_mem hm]
  apply hΛ_not'
  rw [hΛ_eq]
  exact hΛhat_cont.comp (UniformSpace.Completion.continuous_coe _)

/-! ### Sequential continuity of the extended periodization map -/

/-- Cylinder torus homomorphism on `modulatedGroupProfiniteProd.kerMod` onto `𝕋^m`. -/
def cantorKerTorusHom (m : ℕ) : TorusHom modulatedGroupProfiniteProd.kerMod :=
  (cantorCoordTorusHom m).comp
    { toFun := fun g ↦ g.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val }

private theorem cantorKerTorusHom_proj_eq (m : ℕ) (x : (ℕ → DiscreteZMod2) × ℝ≥0ˣ) :
    (cantorKerTorusHom m).proj (modulatedGroupProfiniteProd.logSplitEquiv x).1 =
      Multiplicative.ofAdd (fun i : Fin m ↦
        (((ZMod.val (Multiplicative.toAdd (x.1 i.1)) : ℝ) / 2 : ℝ) : UnitAddCircle)) := by
  have hfst : (modulatedGroupProfiniteProd.logSplitEquiv x).1.1.1 = x.1 := by
    rw [modulatedGroupProfiniteProd.logSplitEquiv_fst,
      modulatedGroupProfiniteProd.coe_splitEquiv_fst]
    change (x * (ModulatedGroup.sectionHom (G := (ℕ → DiscreteZMod2) × ℝ≥0ˣ)
      (ModulatedGroup.modulus (G := (ℕ → DiscreteZMod2) × ℝ≥0ˣ) x))⁻¹).1 = x.1
    rw [modulus_compactProd, sectionHom_compactProd]
    change x.1 * (1 : ℕ → DiscreteZMod2)⁻¹ = x.1
    simp
  have hcomp : (cantorKerTorusHom m).proj (modulatedGroupProfiniteProd.logSplitEquiv x).1 =
      (cantorCoordTorusHom m).proj (modulatedGroupProfiniteProd.logSplitEquiv x).1.1.1 := rfl
  rw [hcomp, hfst]
  exact cantorCoordTorusHom_proj_eq m x.1

/-- Pointwise exponential-decay bound on derivatives of `poly(z) * f(u)`. -/
theorem mulSmoothTorusReal_pointwise_bound {m : ℕ} (poly : SmoothTorusFin m Unit)
    (f : ExpSchwartzReal) (α k : ℕ) {Mf : ℝ}
    (hMf : ∀ j ≤ k, ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f ≤ Mf)
    (p : (Fin m → ℝ) × ℝ) :
    Real.exp ((α : ℝ) * |p.2|) *
      ‖iteratedFDeriv ℝ k (fun x : (Fin m → ℝ) × ℝ ↦ poly.toFun x.1 () * f.eval x.2) p‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        SmoothTorusFin.seminorm ℂ m Unit i poly) * Mf := by
  let fstCLM : ((Fin m → ℝ) × ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ
  let sndCLM : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ
  have hfst_le : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [fstCLM] using norm_fst_le x
  have hsnd_le : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [sndCLM] using norm_snd_le x
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k)
    ((poly.smooth' ()).comp fstCLM.contDiff) (f.contDiff_eval.comp sndCLM.contDiff) p
    (WithTop.coe_le_coe.2 le_top)
  calc Real.exp ((α : ℝ) * |p.2|) *
        ‖iteratedFDeriv ℝ k (fun x : (Fin m → ℝ) × ℝ ↦
          poly.slice () (fstCLM x) * f.eval (sndCLM x)) p‖
      ≤ Real.exp ((α : ℝ) * |p.2|) * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (poly.slice () ∘ fstCLM) p‖ *
            ‖iteratedFDeriv ℝ (k - i) (f.eval ∘ sndCLM) p‖ :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (poly.slice () ∘ fstCLM) p‖ *
            (Real.exp ((α : ℝ) * |p.2|) *
              ‖iteratedFDeriv ℝ (k - i) (f.eval ∘ sndCLM) p‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * SmoothTorusFin.seminorm ℂ m Unit i poly * Mf := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := fstCLM.norm_iteratedFDeriv_comp_right_le (poly.smooth' ()) p (i := i)
          (WithTop.coe_le_coe.2 le_top)
        have hg_bd : ‖iteratedFDeriv ℝ i (poly.slice () ∘ fstCLM) p‖ ≤
            SmoothTorusFin.seminorm ℂ m Unit i poly :=
          (h1.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hfst_le)
            (norm_nonneg _)).trans_eq (mul_one _))).trans
            (SmoothTorusFin.le_seminorm ℂ i poly () p.1)
        have h2 := sndCLM.norm_iteratedFDeriv_comp_right_le f.contDiff_eval p (i := k - i)
          (WithTop.coe_le_coe.2 le_top)
        have hf_bd : Real.exp ((α : ℝ) * |p.2|) *
            ‖iteratedFDeriv ℝ (k - i) (f.eval ∘ sndCLM) p‖ ≤ Mf := by
          have h2' : ‖iteratedFDeriv ℝ (k - i) (f.eval ∘ sndCLM) p‖ ≤
              ‖iteratedDeriv (k - i) f.eval p.2‖ := by
            rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact h2.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hsnd_le)
              (norm_nonneg _)).trans_eq (mul_one _))
          exact (mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le).trans
            ((norm_iteratedDeriv_slice_le f α (k - i) Fin.elim0 p.2).trans
              (hMf (k - i) (Nat.sub_le k i)))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg_bd (Nat.cast_nonneg _)) hf_bd
          (by positivity) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          SmoothTorusFin.seminorm ℂ m Unit i poly) * Mf := by rw [Finset.sum_mul]

/-- Continuous linear multiplication of `f : ExpSchwartzReal` by `poly : SmoothTorusFin m Unit`. -/
def mulSmoothTorusRealCLM {m : ℕ} (poly : SmoothTorusFin m Unit) :
    ExpSchwartzReal →L[ℂ] ExpSchwartzTorusReal m Unit :=
  let lm : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzTorusReal m Unit :=
    { toFun := fun f ↦
        { toFun := fun z _ u ↦ poly.toFun z () * f.eval u
          periodic' := fun z k _ u ↦ by rw [poly.periodic' z k ()]
          smooth' := fun _ ↦
            ((poly.smooth' ()).comp contDiff_fst).mul (f.contDiff_eval.comp contDiff_snd)
          decay' := fun α k ↦
            let Mf : ℝ := ∑ j ∈ Finset.range (k + 1), ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f
            ⟨(∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              SmoothTorusFin.seminorm ℂ m Unit i poly) * Mf, fun _ p ↦
              mulSmoothTorusReal_pointwise_bound poly f α k
                (fun j hj ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) p⟩ }
      map_add' := fun _ _ ↦ ExpSchwartzTorusReal.ext fun _ _ _ ↦ mul_add _ _ _
      map_smul' := fun c f ↦ ExpSchwartzTorusReal.ext fun z _ u ↦ by
        change poly.toFun z () * (c * f.eval u) = c * (poly.toFun z () * f.eval u); ring }
  { toLinearMap := lm
    cont := WithSeminorms.continuous_of_isBounded (ExpSchwartzTorusReal.withSeminorms ℂ)
      (ExpSchwartzTorusReal.withSeminorms ℂ) lm fun ⟨α, k⟩ ↦ by
      let s : Finset (ℕ × ℕ) := (Finset.range (k + 1)).image fun j ↦ (α, j)
      let C : ℝ≥0 := ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        SmoothTorusFin.seminorm ℂ m Unit i poly,
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)⟩
      refine ⟨s, C, Seminorm.le_def.2 fun f ↦ ?_⟩
      let Mf : ℝ := (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit)) f
      have hMf0 : 0 ≤ Mf := apply_nonneg _ f
      have hMf : ∀ j ≤ k, ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f ≤ Mf := fun j hj ↦ by
        have hmem : (α, j) ∈ s :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
        exact (Finset.le_sup (f := ExpSchwartzTorusReal.seminormFamily ℂ 0 PUnit) hmem) f
      exact ExpSchwartzTorusReal.seminorm_le_bound ℂ α k (lm f)
        (mul_nonneg C.2 hMf0) fun _ p ↦ mulSmoothTorusReal_pointwise_bound poly f α k hMf p }

/-- Step-level continuous linear inclusion
$\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \widehat{\otimes}_\pi
\mathcal{S}_E(\mathbb{R}_{>0}) \to_L \mathcal{S}_E((\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})
\times \mathbb{R}_{>0})$ after truncating to cylinder step `m`. -/
def cantorTruncToExpSchwartzCLM (m : ℕ) :
    CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →L[ℂ]
      ExpSchwartzModulated modulatedGroupProfiniteProd :=
  let M := modulatedGroupProfiniteProd
  let liftInd : (Fin m → DiscreteZMod2) → ExpSchwartzPos →L[ℂ] ExpSchwartzModulated M := fun v ↦
    ((ExpSchwartzModulated.stepCLM M (cantorKerTorusHom m)).comp
      (mulSmoothTorusRealCLM (cantorCylinderPoly m v))).comp
      expSchwartzPosEquivReal.toContinuousLinearMap
  ∑ v : Fin m → DiscreteZMod2, (liftInd v).comp (cantorCylinderCoordCLM m v (cantorTruncProjCLM m))

/-- Pointwise action of `cantorTruncToExpSchwartzCLM m` on pure tensors. -/
theorem cantorTruncToExpSchwartzCLM_tmul (m : ℕ)
    (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (g : ExpSchwartzPos)
    (x : (ℕ → DiscreteZMod2) × ℝ≥0ˣ) :
    (cantorTruncToExpSchwartzCLM m (CompletedProjectiveTensor.tmul ℂ _ _ f g)).toFun x =
      (cantorTruncProjCLM m f).toFun x.1 * g.toFun x.2 := by
  let M := modulatedGroupProfiniteProd
  let evX : ExpSchwartzModulated M →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ h.toFun x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsum : (cantorTruncToExpSchwartzCLM m (CompletedProjectiveTensor.tmul ℂ _ _ f g)).toFun x =
      ∑ v : Fin m → DiscreteZMod2,
        (cantorTruncProjCLM m f).toFun (fun i ↦ if h : i < m then v ⟨i, h⟩ else 1) *
          (cantorCylinderInd m v).toFun x.1 * g.toFun x.2 := by
    let term : (Fin m → DiscreteZMod2) →
        CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) ExpSchwartzPos →L[ℂ]
          ExpSchwartzModulated M := fun v ↦
      ((((ExpSchwartzModulated.stepCLM M (cantorKerTorusHom m)).comp
        (mulSmoothTorusRealCLM (cantorCylinderPoly m v))).comp
          expSchwartzPosEquivReal.toContinuousLinearMap)).comp
        (cantorCylinderCoordCLM m v (cantorTruncProjCLM m))
    have hdef : cantorTruncToExpSchwartzCLM m (CompletedProjectiveTensor.tmul ℂ _ _ f g) =
        ∑ v : Fin m → DiscreteZMod2, term v (CompletedProjectiveTensor.tmul ℂ _ _ f g) :=
      sum_apply Finset.univ term (CompletedProjectiveTensor.tmul ℂ _ _ f g)
    change evX (cantorTruncToExpSchwartzCLM m (CompletedProjectiveTensor.tmul ℂ _ _ f g)) = _
    rw [hdef, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [term, ContinuousLinearMap.comp_apply, cantorCylinderCoordCLM_tmul, map_smul]
    change ((cantorTruncProjCLM m f).toFun (fun i ↦ if h : i < m then v ⟨i, h⟩ else 1)) *
      (@evalTorusReal m
        (mulSmoothTorusRealCLM (cantorCylinderPoly m v) (expSchwartzPosEquivReal g))
        ((cantorKerTorusHom m).proj (M.logSplitEquiv x).1) (M.logMod x)) = _
    rw [mul_assoc]; congr 1
    rw [cantorKerTorusHom_proj_eq m x, evalTorusReal_mk]
    have hpoly_val : (cantorCylinderPoly m v).toFun
        (fun i ↦ (ZMod.val (Multiplicative.toAdd (x.1 i.1)) : ℝ) / 2) () =
        (cantorCylinderInd m v).toFun x.1 := by
      change _ = (SmoothTorusFin.evalTorus (cantorCylinderPoly m v)
        ((cantorCoordTorusHom m).proj x.1, ()))
      rw [cantorCoordTorusHom_proj_eq m x.1, SmoothTorusFin.evalTorus_mk]
    have hg_val : (expSchwartzPosEquivReal g).eval (M.logMod x) = g.toFun x.2 := by
      rw [expSchwartzPosEquivReal_eval, M.logMod_def]
      change g.toFun (expNNRealUnits (logNNRealUnitsHomeomorph
        (ModulatedGroup.modulus (G := (ℕ → DiscreteZMod2) × ℝ≥0ˣ) x))) = _
      rw [modulus_compactProd, logNNRealUnitsHomeomorph_apply, expNNRealUnits_log]
    change (cantorCylinderPoly m v).toFun
      (fun i ↦ (ZMod.val (Multiplicative.toAdd (x.1 i.1)) : ℝ) / 2) () *
      (expSchwartzPosEquivReal g).eval (M.logMod x) = _
    rw [hpoly_val, hg_val]
  rw [hsum, ← Finset.sum_mul]
  congr 1
  have hdecomp := congrArg (fun h : SchwartzBruhatCompact (ℕ → DiscreteZMod2) ↦ h.toFun x.1)
    (cantorStep_eq_sum_cylinderInd m (cantorTruncProjCLM_mem m f))
  let ev1 : SchwartzBruhatCompact (ℕ → DiscreteZMod2) →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ h.toFun x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsum1 : (∑ v : Fin m → DiscreteZMod2,
      (cantorTruncProjCLM m f).toFun (fun i ↦ if h : i < m then v ⟨i, h⟩ else 1) •
        cantorCylinderInd m v).toFun x.1 =
      ∑ v : Fin m → DiscreteZMod2,
        (cantorTruncProjCLM m f).toFun (fun i ↦ if h : i < m then v ⟨i, h⟩ else 1) *
          (cantorCylinderInd m v).toFun x.1 := by
    change ev1 (∑ v : Fin m → DiscreteZMod2,
      (cantorTruncProjCLM m f).toFun (fun i ↦ if h : i < m then v ⟨i, h⟩ else 1) •
        cantorCylinderInd m v) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ rfl
  rw [← hsum1, ← hdecomp]

/-- **Sequentially continuous extension of $\Phi_\gamma$**:
for the non-Lie profinite modulated group $G = (\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \times
\mathbb{R}_{>0}$ and any $\gamma \in G$ with $|\gamma|_G > 1$, the periodization operator
$\Phi_\gamma$ extends to a **sequentially continuous** $\mathbb{C}$-linear map
$\widetilde{\Phi}_\gamma : \mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})
\widehat{\otimes}_\pi \mathcal{S}_E(\mathbb{R}_{>0}) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$
agreeing with $\Phi_\gamma$ on all pure tensors $f \otimes g$. -/
theorem seqContinuous_periodize_completedProjectiveTensor_cantor
    (γ : (ℕ → DiscreteZMod2) × ℝ≥0ˣ)
    (hγ : 1 < nnrealUnitsToReal (modulatedGroupProfiniteProd.mod γ)) :
    ∃ Φext : CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
        ExpSchwartzPos →ₗ[ℂ]
        SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ),
      SeqContinuous Φext ∧
      ∀ (f : SchwartzBruhatCompact (ℕ → DiscreteZMod2)) (g : ExpSchwartzPos)
        (x : (ℕ → DiscreteZMod2) × ℝ≥0ˣ),
        (Φext (CompletedProjectiveTensor.tmul ℂ _ _ f g)).toFun
            (ModulatedGroup.quotientZPowMk γ x) =
          ∑' k : ℤ, f.toFun ((γ ^ k * x).1) * g.toFun ((γ ^ k * x).2) := by
  let M := modulatedGroupProfiniteProd
  let Φstep : ℕ → CompletedProjectiveTensor ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      ExpSchwartzPos →L[ℂ] SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ) :=
    fun m ↦ (periodizeCLM M γ hγ).comp (cantorTruncToExpSchwartzCLM m)
  have hcomp_step : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Φstep n).comp (CompletedProjectiveTensor.map (cantorTruncProjCLM m)
        (ContinuousLinearMap.id ℂ ExpSchwartzPos)) = Φstep m := fun {m n} hmn ↦ by
    apply CompletedProjectiveTensor.continuousLinearMap_ext; intro f g
    apply SchwartzBruhatCompact.ext; intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul,
      ContinuousLinearMap.id_apply, Φstep]
    change (periodizeCLM M γ hγ _).toFun (ModulatedGroup.quotientZPowMk γ x) =
      (periodizeCLM M γ hγ _).toFun (ModulatedGroup.quotientZPowMk γ x)
    rw [periodizeCLM_toFun, periodizeCLM_toFun]
    refine tsum_congr fun k ↦ ?_
    rw [cantorTruncToExpSchwartzCLM_tmul, cantorTruncToExpSchwartzCLM_tmul,
      cantorTruncProjCLM_eq_self_of_mem
        (SchwartzBruhatCompact.cantorStrictLFSequence.mono hmn (cantorTruncProjCLM_mem m f))]
  obtain ⟨Φext, hΦ_eq, hΦ_seq⟩ := exists_compatible_linearMap_of_cantorStepCLM Φstep hcomp_step
  refine ⟨Φext, hΦ_seq, fun f g x ↦ ?_⟩
  obtain ⟨m, hm⟩ := SchwartzBruhatCompact.cantorStrictLFSequence.exists_mem_step f
  have hfix : CompletedProjectiveTensor.map (cantorTruncProjCLM m)
      (ContinuousLinearMap.id ℂ ExpSchwartzPos) (CompletedProjectiveTensor.tmul ℂ _ _ f g) =
      CompletedProjectiveTensor.tmul ℂ _ _ f g := by
    rw [CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.id_apply,
      cantorTruncProjCLM_eq_self_of_mem hm]
  rw [hΦ_eq m _ hfix]
  change (periodizeCLM M γ hγ (cantorTruncToExpSchwartzCLM m
    (CompletedProjectiveTensor.tmul ℂ _ _ f g))).toFun (ModulatedGroup.quotientZPowMk γ x) = _
  rw [periodizeCLM_toFun]
  refine tsum_congr fun k ↦ ?_
  rw [cantorTruncToExpSchwartzCLM_tmul, cantorTruncProjCLM_eq_self_of_mem hm]

end ProfiniteObstruction

end PaperLib.Analysis.LocallyConvex
