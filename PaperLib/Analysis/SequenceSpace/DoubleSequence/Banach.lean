/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SequenceSpace.DoubleSequence.Spaces
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Banach and Seminormed Double Sequence Spaces

This module equips the classical double sequence spaces with their canonical Banach and seminormed
structures on top of Mathlib's `lp` spaces and `TauCeti`'s `C₀(ℕ × ℕ, 𝕜)`:

* Closed Banach submodules `BoundedPringsheimConvSeq 𝕜` ($\mathcal{C}_{bp}$),
  `BoundedPringsheimNullSeq 𝕜` ($\mathcal{C}_{bp0}$), `RegularConvSeq 𝕜` ($\mathcal{C}_r$), and
  `RegularNullSeq 𝕜` ($\mathcal{C}_r \cap \mathcal{C}_{p0}$) inside
  `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞` ($\mathcal{M}_u$), plus the isometric embedding of
  `C₀(ℕ × ℕ, 𝕜)` ($c_{r0}$).
* Continuous Pringsheim limit functional `pringsheimLimCLM` and the canonical decomposition of
  regularly convergent double sequences into `C₀(ℕ × ℕ, 𝕜)` plus `C₀(ℕ, 𝕜)` row/column limits
  plus constant limit (`eq_decompose_regularConv`).
* Banach spaces `BSSeq 𝕜` ($\mathcal{BS} \simeq_{\ell i} \mathcal{M}_u$),
  `CSBPSeq 𝕜` ($\mathcal{CS}_{bp} \simeq_{\ell i} \mathcal{C}_{bp}$),
  `CSRSeq 𝕜` ($\mathcal{CS}_r \simeq_{\ell i} \mathcal{C}_r$), and
  `BVSeq 𝕜` ($\mathcal{BV} \simeq_{\ell i} \mathcal{L}_u$).
* Móricz's seminorm `moriczSeminorm` on `PringsheimConvSeq 𝕜` ($\mathcal{C}_p$) and its tail
  limit-supremum identity.

## Main definitions

* `PaperLib.DoubleSequence.doubleBoundedToSeqLM`, `PaperLib.DoubleSequence.doubleC0ToLpLI`,
  `PaperLib.DoubleSequence.BoundedPringsheimConvSeq`,
  `PaperLib.DoubleSequence.BoundedPringsheimNullSeq`,
  `PaperLib.DoubleSequence.RegularConvSeq`, `PaperLib.DoubleSequence.RegularNullSeq`,
  `PaperLib.DoubleSequence.doubleC0ToRegularNullLI`, `PaperLib.DoubleSequence.pringsheimLimCLM`,
  `PaperLib.DoubleSequence.regularRowDiffC0`, `PaperLib.DoubleSequence.regularColDiffC0`,
  `PaperLib.DoubleSequence.regularCoreC0`: closed Banach subspaces of
  `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`, `C₀(ℕ × ℕ, 𝕜)` embedding, continuous Pringsheim limit functional,
  and component projections on `RegularConvSeq 𝕜`.
* `PaperLib.DoubleSequence.BSSeq`, `PaperLib.DoubleSequence.BSSeq.equivLpInfty`,
  `PaperLib.DoubleSequence.CSBPSeq`, `PaperLib.DoubleSequence.csBPSeqEquiv`,
  `PaperLib.DoubleSequence.CSRSeq`, `PaperLib.DoubleSequence.csRSeqEquiv`,
  `PaperLib.DoubleSequence.BVSeq`, `PaperLib.DoubleSequence.BVSeq.equivLpOne`,
  `PaperLib.DoubleSequence.PringsheimConvSeq`, `PaperLib.DoubleSequence.moriczSeminorm`:
  Banach spaces of double series and bounded variation sequences, and Móricz's seminorm on
  $\mathcal{C}_p$.

## Main results

* `PaperLib.DoubleSequence.isClosed_boundedPringsheimConvSeq`,
  `PaperLib.DoubleSequence.isClosed_boundedPringsheimNullSeq`,
  `PaperLib.DoubleSequence.isClosed_regularConvSeq`,
  `PaperLib.DoubleSequence.isClosed_regularNullSeq`,
  `PaperLib.DoubleSequence.isClosed_csBPSeq`, `PaperLib.DoubleSequence.isClosed_csRSeq`:
  closedness and completeness of the classical double sequence and double series subspaces.
* `PaperLib.DoubleSequence.eq_decompose_regularConv`,
  `PaperLib.DoubleSequence.tendsto_iSup_tail_eq_moriczSeminorm`: canonical $C_0$ decomposition of
  regularly convergent double sequences and Móricz's tail limit-supremum identity.

## References

* G. H. Hardy, *On the Convergence of Certain Multiple Series*, Proc. London Math. Soc. (2) **1**
  (1904), 124–128, `doi:10.1112/plms/s2-1.1.124`.
* G. M. Robison, *Divergent double sequences and series*, Trans. Amer. Math. Soc. **28** (1926),
  50–73, `doi:10.1090/s0002-9947-1926-1501332-5`.
* F. Móricz, *Extensions of the spaces c and c0 from single to double sequences*,
  Acta Math. Hungar. **57** (1991), no. 1–2, 129–136, `doi:10.1007/bf01903811`.
* J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, Springer (1985),
  `doi:10.1007/978-1-4757-3828-5`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press
  (2000), `doi:10.1093/oso/9780198501657.001.0001`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace PaperLib.DoubleSequence

variable (𝕜 : Type*) [RCLike 𝕜]

/-! ### Section 1: Closed Banach subspaces of `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞` and `C₀(ℕ × ℕ, 𝕜)` -/

/-- Canonical linear embedding of `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞` (`M_u`) into `ℕ → ℕ → 𝕜`. -/
@[expose] def doubleBoundedToSeqLM : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ →ₗ[𝕜] (ℕ → ℕ → 𝕜) where
  toFun x m n := x (m, n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem doubleBoundedToSeqLM_apply (x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) (m n : ℕ) :
    doubleBoundedToSeqLM 𝕜 x m n = x (m, n) := (rfl)

theorem doubleBoundedToSeqLM_injective : Function.Injective (doubleBoundedToSeqLM 𝕜) :=
  fun _ _ h ↦ lp.ext <| funext fun ⟨m, n⟩ ↦ congrFun (congrFun h m) n

theorem range_doubleBoundedToSeqLM :
    Set.range (doubleBoundedToSeqLM 𝕜) = {x | MemBoundedDoubleSeq x} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact memℓp_infty_iff.1 f.2
  · intro hx
    refine ⟨⟨Function.uncurry x, memℓp_infty hx⟩, rfl⟩

/-- Canonical linear isometric embedding of `C₀(ℕ × ℕ, 𝕜)` (`c_{r0}`) into
`lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`. -/
@[expose] def doubleC0ToLpLI : C₀(ℕ × ℕ, 𝕜) →ₗᵢ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ :=
  ZeroAtInftyContinuousMap.toLpInfty 𝕜

@[simp]
theorem doubleC0ToLpLI_apply (f : C₀(ℕ × ℕ, 𝕜)) (p : ℕ × ℕ) :
    doubleC0ToLpLI 𝕜 f p = f p :=
  ZeroAtInftyContinuousMap.toLpInfty_apply (𝕜 := 𝕜) f p

theorem range_doubleC0ToLpLI_seq :
    {x : ℕ → ℕ → 𝕜 | ∃ f : C₀(ℕ × ℕ, 𝕜), doubleBoundedToSeqLM 𝕜 (doubleC0ToLpLI 𝕜 f) = x} =
      {x | MemCofiniteNull x} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    have hfun : Function.uncurry (doubleBoundedToSeqLM 𝕜 (doubleC0ToLpLI 𝕜 f)) = ⇑f := by
      ext ⟨m, n⟩
      exact doubleC0ToLpLI_apply 𝕜 f (m, n)
    rw [Set.mem_ofPred_eq, memCofiniteNull_def, hfun]
    exact f.tendsto_cofinite
  · intro hx
    rw [Set.mem_ofPred_eq, memCofiniteNull_def] at hx
    refine ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (Function.uncurry x) hx, ?_⟩
    ext m n
    rw [doubleBoundedToSeqLM_apply, doubleC0ToLpLI_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    rfl

/-- The closed Banach subspace `C_{bp} ⊂ M_u` of bounded Pringsheim-convergent double sequences.
-/
@[expose] def BoundedPringsheimConvSeq : Submodule 𝕜 (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) where
  carrier := {x | MemPringsheimConv (doubleBoundedToSeqLM 𝕜 x)}
  add_mem' hx hy := by
    simpa only [Set.mem_ofPred_eq, map_add] using MemPringsheimConv.add hx hy
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  smul_mem' c x hx := by
    simpa only [Set.mem_ofPred_eq, map_smul] using MemPringsheimConv.smul c hx

@[simp]
theorem mem_boundedPringsheimConvSeq_iff (x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) :
    x ∈ BoundedPringsheimConvSeq 𝕜 ↔ MemPringsheimConv (doubleBoundedToSeqLM 𝕜 x) := Iff.rfl

private theorem isClosed_memPringsheimConv :
    IsClosed {x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ | MemPringsheimConv (doubleBoundedToSeqLM 𝕜 x)} := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  rw [Set.mem_ofPred_eq, memPringsheimConv_iff_strict]
  have hlim' : Tendsto u atTop (𝓝 x) := hlim
  have hcauchy : CauchySeq (fun m ↦ (Function.uncurry (doubleBoundedToSeqLM 𝕜 x)) (m, m)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim' (ε / 3) (by positivity)
    have hKx : dist (u K) x < ε / 3 := hK K le_rfl
    obtain ⟨L, hL⟩ := hu K
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1
      (Metric.tendsto_nhds.1 hL (ε / 6) (by positivity))
    obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.1 hp
    obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.1 hq
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm1 : dist (x (m, m)) (u K (m, m)) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (m, m)).trans_lt
        (by rwa [← dist_eq_norm])
    have hn3 : dist (u K (n, n)) (x (n, n)) < ε / 3 := by
      rw [dist_eq_norm]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (n, n)).trans_lt
        (by rwa [← dist_eq_norm])
    have hmn : dist (u K (m, m)) (u K (n, n)) < ε / 3 := by
      have hm' := hpq (hN₁ m ((le_max_left _ _).trans hm)) (hN₂ m ((le_max_right _ _).trans hm))
      have hn' := hpq (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))
      calc dist (u K (m, m)) (u K (n, n))
          ≤ dist (u K (m, m)) L + dist L (u K (n, n)) := dist_triangle _ _ _
        _ = dist (u K (m, m)) L + dist (u K (n, n)) L := by rw [dist_comm L _]
        _ < ε / 6 + ε / 6 := add_lt_add hm' hn'
        _ = ε / 3 := by ring
    calc dist (x (m, m)) (x (n, n))
        ≤ dist (x (m, m)) (u K (m, m)) + dist (u K (m, m)) (x (n, n)) := dist_triangle _ _ _
      _ ≤ dist (x (m, m)) (u K (m, m)) + (dist (u K (m, m)) (u K (n, n)) +
          dist (u K (n, n)) (x (n, n))) := add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hm1 (add_lt_add hmn hn3)
      _ = ε := by ring
  obtain ⟨Lx, hLx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Lx, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim' (ε / 4) (by positivity)
  have hKx : dist (u K) x < ε / 4 := hK K le_rfl
  obtain ⟨Luk, hLuk⟩ := hu K
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1
    (Metric.tendsto_nhds.1 hLuk (ε / 8) (by positivity))
  obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.1 hp
  obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.1 hq
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hLx (ε / 4) (by positivity)
  let N₀ := max N₁ (max N₂ N₃)
  refine ⟨N₀, fun m n hm hn ↦ ?_⟩
  have h_diag : dist (x (m, n)) (x (N₀ + 1, N₀ + 1)) < 3 * (ε / 4) := by
    have h1 : dist (x (m, n)) (u K (m, n)) < ε / 4 := by
      rw [dist_comm, dist_eq_norm]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (m, n)).trans_lt
        (by rwa [← dist_eq_norm])
    have h3 : dist (u K (N₀ + 1, N₀ + 1)) (x (N₀ + 1, N₀ + 1)) < ε / 4 := by
      rw [dist_eq_norm]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (N₀ + 1, N₀ + 1)).trans_lt
        (by rwa [← dist_eq_norm])
    have h2 : dist (u K (m, n)) (u K (N₀ + 1, N₀ + 1)) < ε / 4 := by
      have hm1 : N₁ ≤ m := (le_max_left _ _).trans hm.le
      have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn.le
      have hN1 : N₁ ≤ N₀ + 1 := (le_max_left _ _).trans (Nat.le_succ _)
      have hN2 : N₂ ≤ N₀ + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
      calc dist (u K (m, n)) (u K (N₀ + 1, N₀ + 1))
          ≤ dist (u K (m, n)) Luk + dist Luk (u K (N₀ + 1, N₀ + 1)) := dist_triangle _ _ _
        _ = dist (u K (m, n)) Luk + dist (u K (N₀ + 1, N₀ + 1)) Luk := by rw [dist_comm Luk _]
        _ < ε / 8 + ε / 8 := add_lt_add (hpq (hN₁ m hm1) (hN₂ n hn2)) (hpq (hN₁ _ hN1) (hN₂ _ hN2))
        _ = ε / 4 := by ring
    calc dist (x (m, n)) (x (N₀ + 1, N₀ + 1))
        ≤ dist (x (m, n)) (u K (m, n)) + dist (u K (m, n)) (x (N₀ + 1, N₀ + 1)) :=
          dist_triangle _ _ _
      _ ≤ dist (x (m, n)) (u K (m, n)) + (dist (u K (m, n)) (u K (N₀ + 1, N₀ + 1)) +
          dist (u K (N₀ + 1, N₀ + 1)) (x (N₀ + 1, N₀ + 1))) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 4 + (ε / 4 + ε / 4) := add_lt_add h1 (add_lt_add h2 h3)
      _ = 3 * (ε / 4) := by ring
  have h4 : dist (x (N₀ + 1, N₀ + 1)) Lx < ε / 4 :=
    hN₃ (N₀ + 1) (((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _))
  calc dist (x (m, n)) Lx ≤ dist (x (m, n)) (x (N₀ + 1, N₀ + 1)) +
      dist (x (N₀ + 1, N₀ + 1)) Lx := dist_triangle _ _ _
    _ < 3 * (ε / 4) + ε / 4 := add_lt_add h_diag h4
    _ = ε := by ring

/-- `BoundedPringsheimConvSeq 𝕜` is closed in `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`. -/
theorem isClosed_boundedPringsheimConvSeq :
    IsClosed (BoundedPringsheimConvSeq 𝕜 : Set (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞)) :=
  isClosed_memPringsheimConv 𝕜

instance instCompleteSpaceBoundedPringsheimConvSeq : CompleteSpace (BoundedPringsheimConvSeq 𝕜) :=
  (isClosed_boundedPringsheimConvSeq 𝕜).completeSpace_coe

/-- The closed Banach subspace `C_{bp0} ⊂ M_u` of bounded Pringsheim-null double sequences. -/
@[expose] def BoundedPringsheimNullSeq : Submodule 𝕜 (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) where
  carrier := {x | MemPringsheimNull (doubleBoundedToSeqLM 𝕜 x)}
  add_mem' hx hy := by
    rw [Set.mem_ofPred_eq, memPringsheimNull_def] at hx hy ⊢
    simpa only [map_add, Function.uncurry_def, Pi.add_apply, add_zero] using hx.add hy
  zero_mem' := tendsto_const_nhds
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq, memPringsheimNull_def] at hx ⊢
    simpa only [map_smul, Function.uncurry_def, Pi.smul_apply, smul_zero] using hx.const_smul c

@[simp]
theorem mem_boundedPringsheimNullSeq_iff (x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) :
    x ∈ BoundedPringsheimNullSeq 𝕜 ↔ MemPringsheimNull (doubleBoundedToSeqLM 𝕜 x) := Iff.rfl

/-- `BoundedPringsheimNullSeq 𝕜` is closed in `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`. -/
theorem isClosed_boundedPringsheimNullSeq :
    IsClosed (BoundedPringsheimNullSeq 𝕜 : Set (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞)) := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  rw [SetLike.mem_coe, mem_boundedPringsheimNullSeq_iff, memPringsheimNull_def, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by positivity)
  have hKx : dist (u K) x < ε / 2 := hK K le_rfl
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1
    (Metric.tendsto_nhds.1 (hu K) (ε / 2) (by positivity))
  obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.1 hp
  obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.1 hq
  rw [Filter.eventually_prod_iff]
  refine ⟨fun m ↦ N₁ ≤ m, eventually_ge_atTop N₁, fun n ↦ N₂ ≤ n, eventually_ge_atTop N₂,
    @fun m hm n hn ↦ ?_⟩
  have h1 : dist (x (m, n)) (u K (m, n)) < ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (m, n)).trans_lt
      (by rwa [← dist_eq_norm])
  have h2 : dist (u K (m, n)) 0 < ε / 2 := hpq (hN₁ m hm) (hN₂ n hn)
  exact (dist_triangle (x (m, n)) (u K (m, n)) 0).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves ε))

instance instCompleteSpaceBoundedPringsheimNullSeq : CompleteSpace (BoundedPringsheimNullSeq 𝕜) :=
  (isClosed_boundedPringsheimNullSeq 𝕜).completeSpace_coe

/-- The closed Banach subspace `C_r ⊂ M_u` of regularly convergent double sequences. -/
@[expose] def RegularConvSeq : Submodule 𝕜 (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) where
  carrier := {x | MemRegularConv (doubleBoundedToSeqLM 𝕜 x)}
  add_mem' hx hy := by
    simpa only [Set.mem_ofPred_eq, map_add] using MemRegularConv.add hx hy
  zero_mem' := ⟨⟨0, tendsto_const_nhds⟩, fun _ ↦ ⟨0, tendsto_const_nhds⟩,
    fun _ ↦ ⟨0, tendsto_const_nhds⟩⟩
  smul_mem' c x hx := by
    simpa only [Set.mem_ofPred_eq, map_smul] using MemRegularConv.smul c hx

@[simp]
theorem mem_regularConvSeq_iff (x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) :
    x ∈ RegularConvSeq 𝕜 ↔ MemRegularConv (doubleBoundedToSeqLM 𝕜 x) := Iff.rfl

private theorem isClosed_singleRowConv (m : ℕ) :
    IsClosed {x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ | ∃ r, Tendsto (fun n ↦ x (m, n)) atTop (𝓝 r)} := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ cauchySeq_tendsto_of_complete <|
    Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  have hKx : dist (u K) x < ε / 3 := hK K le_rfl
  obtain ⟨r, hr⟩ := hu K
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hr.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun a ha b hb ↦ ?_⟩
  have h1 : dist (x (m, a)) (u K (m, a)) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (m, a)).trans_lt
      (by rwa [← dist_eq_norm])
  have h3 : dist (u K (m, b)) (x (m, b)) < ε / 3 := by
    rw [dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (m, b)).trans_lt
      (by rwa [← dist_eq_norm])
  calc dist (x (m, a)) (x (m, b))
      ≤ dist (x (m, a)) (u K (m, a)) + dist (u K (m, a)) (x (m, b)) := dist_triangle _ _ _
    _ ≤ dist (x (m, a)) (u K (m, a)) + (dist (u K (m, a)) (u K (m, b)) +
        dist (u K (m, b)) (x (m, b))) := add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add (hN a ha b hb) h3)
    _ = ε := by ring

private theorem isClosed_singleColConv (n : ℕ) :
    IsClosed {x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ | ∃ c, Tendsto (fun m ↦ x (m, n)) atTop (𝓝 c)} := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ cauchySeq_tendsto_of_complete <|
    Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  have hKx : dist (u K) x < ε / 3 := hK K le_rfl
  obtain ⟨c, hc⟩ := hu K
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun a ha b hb ↦ ?_⟩
  have h1 : dist (x (a, n)) (u K (a, n)) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (a, n)).trans_lt
      (by rwa [← dist_eq_norm])
  have h3 : dist (u K (b, n)) (x (b, n)) < ε / 3 := by
    rw [dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) (b, n)).trans_lt
      (by rwa [← dist_eq_norm])
  calc dist (x (a, n)) (x (b, n))
      ≤ dist (x (a, n)) (u K (a, n)) + dist (u K (a, n)) (x (b, n)) := dist_triangle _ _ _
    _ ≤ dist (x (a, n)) (u K (a, n)) + (dist (u K (a, n)) (u K (b, n)) +
        dist (u K (b, n)) (x (b, n))) := add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add (hN a ha b hb) h3)
    _ = ε := by ring

/-- `RegularConvSeq 𝕜` is closed in `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`. -/
theorem isClosed_regularConvSeq :
    IsClosed (RegularConvSeq 𝕜 : Set (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞)) := by
  have heq : (RegularConvSeq 𝕜 : Set (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞)) =
      {x | MemPringsheimConv (doubleBoundedToSeqLM 𝕜 x)} ∩
        (⋂ m, {x | ∃ r, Tendsto (fun n ↦ x (m, n)) atTop (𝓝 r)}) ∩
        (⋂ n, {x | ∃ c, Tendsto (fun m ↦ x (m, n)) atTop (𝓝 c)}) := by
    ext x
    simp only [SetLike.mem_coe, mem_regularConvSeq_iff, memRegularConv_def, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, doubleBoundedToSeqLM_apply]
    tauto
  rw [heq]
  exact ((isClosed_memPringsheimConv 𝕜).inter (isClosed_iInter (isClosed_singleRowConv 𝕜))).inter
    (isClosed_iInter (isClosed_singleColConv 𝕜))

instance instCompleteSpaceRegularConvSeq : CompleteSpace (RegularConvSeq 𝕜) :=
  (isClosed_regularConvSeq 𝕜).completeSpace_coe

/-- The closed Banach subspace `C_r ∩ C_{p0} ⊂ M_u`. -/
@[expose] def RegularNullSeq : Submodule 𝕜 (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) :=
  RegularConvSeq 𝕜 ⊓ BoundedPringsheimNullSeq 𝕜

@[simp]
theorem mem_regularNullSeq_iff (x : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞) :
    x ∈ RegularNullSeq 𝕜 ↔ MemRegularNull (doubleBoundedToSeqLM 𝕜 x) := Iff.rfl

/-- `RegularNullSeq 𝕜` is closed in `lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`. -/
theorem isClosed_regularNullSeq :
    IsClosed (RegularNullSeq 𝕜 : Set (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞)) :=
  (isClosed_regularConvSeq 𝕜).inter (isClosed_boundedPringsheimNullSeq 𝕜)

instance instCompleteSpaceRegularNullSeq : CompleteSpace (RegularNullSeq 𝕜) :=
  (isClosed_regularNullSeq 𝕜).completeSpace_coe

/-- Canonical isometric embedding of `C₀(ℕ × ℕ, 𝕜)` into `RegularNullSeq 𝕜`. -/
@[expose] def doubleC0ToRegularNullLI : C₀(ℕ × ℕ, 𝕜) →ₗᵢ[𝕜] RegularNullSeq 𝕜 where
  toFun f := ⟨doubleC0ToLpLI 𝕜 f,
    (MemCofiniteNull.memRegularNull (by
      have hfn : Function.uncurry (doubleBoundedToSeqLM 𝕜 (doubleC0ToLpLI 𝕜 f)) = ⇑f := by
        ext ⟨m, n⟩
        exact doubleC0ToLpLI_apply 𝕜 f (m, n)
      rw [memCofiniteNull_def, hfn]
      exact f.tendsto_cofinite))⟩
  map_add' f g := Subtype.ext ((doubleC0ToLpLI 𝕜).map_add f g)
  map_smul' c f := Subtype.ext ((doubleC0ToLpLI 𝕜).map_smul c f)
  norm_map' f := (doubleC0ToLpLI 𝕜).norm_map f

@[simp]
theorem doubleC0ToRegularNullLI_apply (f : C₀(ℕ × ℕ, 𝕜)) (p : ℕ × ℕ) :
    (doubleC0ToRegularNullLI 𝕜 f).1 p = f p :=
  doubleC0ToLpLI_apply 𝕜 f p

/-- The continuous Pringsheim limit functional `x ↦ p-lim x` on `BoundedPringsheimConvSeq 𝕜`. -/
@[expose] def pringsheimLimCLM : BoundedPringsheimConvSeq 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun x := pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1)
      map_add' x y := by
        simpa only [Submodule.coe_add, map_add] using pringsheimLim_add x.2 y.2
      map_smul' c x := by
        simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using pringsheimLim_smul c x.2 }
    1
    fun x ↦ by
      rw [one_mul]
      exact le_of_tendsto (tendsto_pringsheimLim x.2).norm
        (Eventually.of_forall fun p ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 p)

@[simp]
theorem pringsheimLimCLM_apply (x : BoundedPringsheimConvSeq 𝕜) :
    pringsheimLimCLM 𝕜 x = pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1) := (rfl)

theorem pringsheimLimCLM_eq_of_tendsto {x : BoundedPringsheimConvSeq 𝕜} {L : 𝕜}
    (hx : Tendsto (Function.uncurry (doubleBoundedToSeqLM 𝕜 x.1)) (atTop ×ˢ atTop) (𝓝 L)) :
    pringsheimLimCLM 𝕜 x = L :=
  pringsheimLim_eq_of_tendsto hx

/-- Centered row limits `m ↦ lim_n x_{mn} - p-lim x` in `C₀(ℕ, 𝕜)` for `x ∈ RegularConvSeq 𝕜`.
-/
@[expose] def regularRowDiffC0 (x : RegularConvSeq 𝕜) : C₀(ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun m ↦ atTop.limUnder (fun n ↦ x.1 (m, n)) - pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1)) <| by
      rw [Nat.cofinite_eq_atTop]
      have hrow : Tendsto (fun m ↦ atTop.limUnder fun n ↦ doubleBoundedToSeqLM 𝕜 x.1 m n)
          atTop (𝓝 (pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1))) := x.2.tendsto_rowLim
      simpa only [doubleBoundedToSeqLM_apply, sub_self] using
        hrow.sub (tendsto_const_nhds (x := pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1)))

@[simp]
theorem regularRowDiffC0_apply (x : RegularConvSeq 𝕜) (m : ℕ) :
    regularRowDiffC0 𝕜 x m =
      atTop.limUnder (fun n ↦ x.1 (m, n)) - pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1) := by
  rw [regularRowDiffC0, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Centered column limits `n ↦ lim_m x_{mn} - p-lim x` in `C₀(ℕ, 𝕜)` for
`x ∈ RegularConvSeq 𝕜`. -/
@[expose] def regularColDiffC0 (x : RegularConvSeq 𝕜) : C₀(ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun n ↦ atTop.limUnder (fun m ↦ x.1 (m, n)) - pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1)) <| by
      rw [Nat.cofinite_eq_atTop]
      have hcol : Tendsto (fun n ↦ atTop.limUnder fun m ↦ doubleBoundedToSeqLM 𝕜 x.1 m n)
          atTop (𝓝 (pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1))) := x.2.tendsto_colLim
      simpa only [doubleBoundedToSeqLM_apply, sub_self] using
        hcol.sub (tendsto_const_nhds (x := pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1)))

@[simp]
theorem regularColDiffC0_apply (x : RegularConvSeq 𝕜) (n : ℕ) :
    regularColDiffC0 𝕜 x n =
      atTop.limUnder (fun m ↦ x.1 (m, n)) - pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1) := by
  rw [regularColDiffC0, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Core cofinite-null component `w_{mn} = x_{mn} - r_m - c_n + p-lim x` in `C₀(ℕ × ℕ, 𝕜)` for
`x ∈ RegularConvSeq 𝕜`. -/
@[expose] def regularCoreC0 (x : RegularConvSeq 𝕜) : C₀(ℕ × ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun p ↦ x.1 p - atTop.limUnder (fun n ↦ x.1 (p.1, n)) -
      atTop.limUnder (fun m ↦ x.1 (m, p.2)) + pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1)) <| by
      set L := pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1)
      have hfn : Function.uncurry (fun m n ↦ x.1 (m, n) - atTop.limUnder (fun j ↦ x.1 (m, j)) -
          atTop.limUnder (fun i ↦ x.1 (i, n)) + L) =
          fun p : ℕ × ℕ ↦ x.1 p - atTop.limUnder (fun j ↦ x.1 (p.1, j)) -
            atTop.limUnder (fun i ↦ x.1 (i, p.2)) + L := rfl
      rw [← hfn]
      refine memCofiniteNull_iff.2 ⟨?_, ?_, ?_⟩
      · have hL : Tendsto (fun p : ℕ × ℕ ↦ x.1 p) (atTop ×ˢ atTop) (𝓝 L) :=
          tendsto_pringsheimLim x.2.1
        have h1 : Tendsto (fun p : ℕ × ℕ ↦ atTop.limUnder fun j ↦ x.1 (p.1, j))
            (atTop ×ˢ atTop) (𝓝 L) := x.2.tendsto_rowLim.comp tendsto_fst
        have h2 : Tendsto (fun p : ℕ × ℕ ↦ atTop.limUnder fun i ↦ x.1 (i, p.2))
            (atTop ×ˢ atTop) (𝓝 L) := x.2.tendsto_colLim.comp tendsto_snd
        rw [memPringsheimNull_def]
        have hlim := ((hL.sub h1).sub h2).add (tendsto_const_nhds (x := L))
        rw [sub_self, zero_sub, neg_add_cancel] at hlim
        exact hlim
      · intro m
        obtain ⟨r, hr⟩ := x.2.2.1 m
        have hrm : Tendsto (fun j ↦ x.1 (m, j)) atTop
            (𝓝 (atTop.limUnder fun j ↦ x.1 (m, j))) := tendsto_nhds_limUnder ⟨r, hr⟩
        have h2 : Tendsto (fun j ↦ atTop.limUnder fun i ↦ x.1 (i, j)) atTop (𝓝 L) :=
          x.2.tendsto_colLim
        have hlim := ((hrm.sub (tendsto_const_nhds (x := atTop.limUnder fun j ↦ x.1 (m, j)))).sub
          h2).add (tendsto_const_nhds (x := L))
        rw [sub_self, zero_sub, neg_add_cancel] at hlim
        exact hlim
      · intro n
        obtain ⟨c, hc⟩ := x.2.2.2 n
        have hcn : Tendsto (fun i ↦ x.1 (i, n)) atTop
            (𝓝 (atTop.limUnder fun i ↦ x.1 (i, n))) := tendsto_nhds_limUnder ⟨c, hc⟩
        have h1 : Tendsto (fun i ↦ atTop.limUnder fun j ↦ x.1 (i, j)) atTop (𝓝 L) :=
          x.2.tendsto_rowLim
        have hlim := ((hcn.sub h1).sub
          (tendsto_const_nhds (x := atTop.limUnder fun i ↦ x.1 (i, n)))).add
          (tendsto_const_nhds (x := L))
        rw [show atTop.limUnder (fun i ↦ x.1 (i, n)) - L -
          atTop.limUnder (fun i ↦ x.1 (i, n)) + L = 0 by ring] at hlim
        exact hlim

@[simp]
theorem regularCoreC0_apply (x : RegularConvSeq 𝕜) (p : ℕ × ℕ) :
    regularCoreC0 𝕜 x p =
      x.1 p - atTop.limUnder (fun n ↦ x.1 (p.1, n)) -
        atTop.limUnder (fun m ↦ x.1 (m, p.2)) + pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1) := by
  rw [regularCoreC0, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

theorem eq_decompose_regularConv (x : RegularConvSeq 𝕜) (m n : ℕ) :
    x.1 (m, n) = regularCoreC0 𝕜 x (m, n) + regularRowDiffC0 𝕜 x m +
      regularColDiffC0 𝕜 x n + pringsheimLim (doubleBoundedToSeqLM 𝕜 x.1) := by
  simp only [regularCoreC0_apply, regularRowDiffC0_apply, regularColDiffC0_apply]
  ring

/-! ### Section 2: Series, bounded-variation, and Pringsheim seminorm spaces -/

section SeriesAndBVBanach

/-- The Banach space `BS` of double series with bounded rectangular partial sums, equipped with the
supremum partial-sum norm. -/
@[ext]
structure BSSeq where
  /-- Underlying double sequence of terms. -/
  seq : ℕ → ℕ → 𝕜
  /-- Boundedness of the rectangular partial sums. -/
  mem : MemBSDoubleSeq seq

namespace BSSeq

instance : Zero (BSSeq 𝕜) := ⟨⟨0, ⟨0, Set.forall_mem_range.2 fun p ↦ by simp⟩⟩⟩

instance : Add (BSSeq 𝕜) := ⟨fun x y ↦ ⟨x.seq + y.seq, by
  simpa only [memBSDoubleSeq_def, show partialSum2D (x.seq + y.seq) =
    partialSum2D x.seq + partialSum2D y.seq from funext₂ (partialSum2D_add x.seq y.seq)]
    using x.mem.add y.mem⟩⟩

instance : Neg (BSSeq 𝕜) := ⟨fun x ↦ ⟨-x.seq, by
  simpa only [memBSDoubleSeq_def, show partialSum2D (-x.seq) = -partialSum2D x.seq from
    funext₂ (partialSum2D_neg x.seq)] using x.mem.neg⟩⟩

instance : Sub (BSSeq 𝕜) := ⟨fun x y ↦ ⟨x.seq - y.seq, by
  simpa only [memBSDoubleSeq_def, show partialSum2D (x.seq - y.seq) =
    partialSum2D x.seq - partialSum2D y.seq from funext₂ (partialSum2D_sub x.seq y.seq)]
    using x.mem.sub y.mem⟩⟩

instance : SMul ℕ (BSSeq 𝕜) := ⟨fun n x ↦ ⟨fun i j ↦ n • x.seq i j, by
  have hfn : partialSum2D (fun i j ↦ n • x.seq i j) =
      fun i j ↦ (n : 𝕜) * partialSum2D x.seq i j := by
    ext i j; rw [partialSum2D_smul, nsmul_eq_mul]
  rw [memBSDoubleSeq_def, hfn]
  exact x.mem.smul (n : 𝕜)⟩⟩

instance : SMul ℤ (BSSeq 𝕜) := ⟨fun n x ↦ ⟨fun i j ↦ n • x.seq i j, by
  have hfn : partialSum2D (fun i j ↦ n • x.seq i j) =
      fun i j ↦ (n : 𝕜) * partialSum2D x.seq i j := by
    ext i j; rw [partialSum2D_smul, zsmul_eq_mul]
  rw [memBSDoubleSeq_def, hfn]
  exact x.mem.smul (n : 𝕜)⟩⟩

instance : SMul 𝕜 (BSSeq 𝕜) := ⟨fun c x ↦ ⟨c • x.seq, by
  simpa only [memBSDoubleSeq_def, show partialSum2D (c • x.seq) =
    c • partialSum2D x.seq from funext₂ (partialSum2D_smul c x.seq)] using x.mem.smul c⟩⟩

instance instAddCommGroup : AddCommGroup (BSSeq 𝕜) :=
  Function.Injective.addCommGroup BSSeq.seq (fun _ _ h ↦ BSSeq.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module 𝕜 (BSSeq 𝕜) :=
  Function.Injective.module 𝕜
    ({ toFun := BSSeq.seq, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
    (fun _ _ h ↦ BSSeq.ext h) (fun _ _ ↦ rfl)

/-- Partial-sum linear bijection `BSSeq 𝕜 →ₗ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`. -/
@[expose] def partialSumLM : BSSeq 𝕜 →ₗ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ where
  toFun x := ⟨Function.uncurry (partialSum2D x.seq), memℓp_infty x.mem⟩
  map_add' x y := lp.ext <| funext fun ⟨m, n⟩ ↦ partialSum2D_add x.seq y.seq m n
  map_smul' c x := lp.ext <| funext fun ⟨m, n⟩ ↦ partialSum2D_smul c x.seq m n

theorem partialSumLM_injective : Function.Injective (partialSumLM 𝕜) := fun x y h ↦ by
  apply BSSeq.ext
  have heq : partialSum2D x.seq = partialSum2D y.seq := funext₂ fun m n ↦
    congrArg (fun f : lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ ↦ f (m, n)) h
  ext m n
  rw [← backwardDiff2D_partialSum2D x.seq m n, ← backwardDiff2D_partialSum2D y.seq m n, heq]

instance instNormedAddCommGroup : NormedAddCommGroup (BSSeq 𝕜) :=
  NormedAddCommGroup.induced (BSSeq 𝕜) (lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞)
    (partialSumLM 𝕜).toAddMonoidHom (partialSumLM_injective 𝕜)

instance instNormedSpace : NormedSpace 𝕜 (BSSeq 𝕜) where
  norm_smul_le c x := by
    change ‖partialSumLM 𝕜 (c • x)‖ ≤ ‖c‖ * ‖partialSumLM 𝕜 x‖
    rw [map_smul]
    exact norm_smul_le c (partialSumLM 𝕜 x)

/-- Isometric linear equivalence `BS ≃ₗᵢ[𝕜] M_u` (`lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞`). -/
@[expose] def equivLpInfty : BSSeq 𝕜 ≃ₗᵢ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) ∞ :=
  LinearIsometryEquiv.ofSurjective
    { partialSumLM 𝕜 with norm_map' := fun _ ↦ rfl }
    fun s ↦ ⟨⟨backwardDiff2D (doubleBoundedToSeqLM 𝕜 s), by
        have hfn : partialSum2D (backwardDiff2D (doubleBoundedToSeqLM 𝕜 s)) =
            doubleBoundedToSeqLM 𝕜 s := funext₂ (sum_backwardDiff2D_eq _)
        rw [memBSDoubleSeq_def, hfn]
        exact memℓp_infty_iff.1 s.2⟩,
      lp.ext <| funext fun ⟨m, n⟩ ↦ sum_backwardDiff2D_eq (doubleBoundedToSeqLM 𝕜 s) m n⟩

instance instCompleteSpace : CompleteSpace (BSSeq 𝕜) :=
  (equivLpInfty 𝕜).toIsometryEquiv.completeSpace_iff.2 inferInstance

end BSSeq

/-- The closed Banach subspace `CS_{bp} ⊂ BS` of bounded Pringsheim-convergent double series. -/
@[expose] def CSBPSeq : Submodule 𝕜 (BSSeq 𝕜) :=
  (BoundedPringsheimConvSeq 𝕜).comap (BSSeq.equivLpInfty 𝕜).toLinearMap

@[simp]
theorem mem_csBPSeq_iff (x : BSSeq 𝕜) :
    x ∈ CSBPSeq 𝕜 ↔ MemCSDoubleSeq .boundedPringsheim x.seq := by
  change BSSeq.equivLpInfty 𝕜 x ∈ BoundedPringsheimConvSeq 𝕜 ↔ _
  rw [mem_boundedPringsheimConvSeq_iff, memCSDoubleSeq_def, memDoubleConv_boundedPringsheim,
    memBoundedPringsheimConv_def]
  have hfn : doubleBoundedToSeqLM 𝕜 (BSSeq.equivLpInfty 𝕜 x) = partialSum2D x.seq := rfl
  rw [hfn]
  exact ⟨fun h ↦ ⟨h, x.mem⟩, fun h ↦ h.1⟩

/-- `CSBPSeq 𝕜` is closed in `BSSeq 𝕜`. -/
theorem isClosed_csBPSeq : IsClosed (CSBPSeq 𝕜 : Set (BSSeq 𝕜)) :=
  (isClosed_boundedPringsheimConvSeq 𝕜).preimage (BSSeq.equivLpInfty 𝕜).continuous

instance instCompleteSpaceCSBPSeq : CompleteSpace (CSBPSeq 𝕜) :=
  (isClosed_csBPSeq 𝕜).completeSpace_coe

/-- Isometric linear equivalence `CS_{bp} ≃ₗᵢ[𝕜] C_{bp}`. -/
@[expose] def csBPSeqEquiv : CSBPSeq 𝕜 ≃ₗᵢ[𝕜] BoundedPringsheimConvSeq 𝕜 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun x := ⟨BSSeq.equivLpInfty 𝕜 x.1, x.2⟩
          map_add' x y := Subtype.ext ((BSSeq.equivLpInfty 𝕜).map_add x.1 y.1)
          map_smul' c x := Subtype.ext ((BSSeq.equivLpInfty 𝕜).map_smul c x.1) }
      norm_map' x := (BSSeq.equivLpInfty 𝕜).norm_map x.1 }
    fun y ↦ ⟨⟨(BSSeq.equivLpInfty 𝕜).symm y.1, by
      change BSSeq.equivLpInfty 𝕜 ((BSSeq.equivLpInfty 𝕜).symm y.1) ∈ BoundedPringsheimConvSeq 𝕜
      simpa only [LinearIsometryEquiv.apply_symm_apply] using y.2⟩,
      Subtype.ext ((BSSeq.equivLpInfty 𝕜).apply_symm_apply y.1)⟩

/-- The closed Banach subspace `CS_r ⊂ BS` of regularly convergent double series. -/
@[expose] def CSRSeq : Submodule 𝕜 (BSSeq 𝕜) :=
  (RegularConvSeq 𝕜).comap (BSSeq.equivLpInfty 𝕜).toLinearMap

@[simp]
theorem mem_csRSeq_iff (x : BSSeq 𝕜) :
    x ∈ CSRSeq 𝕜 ↔ MemCSDoubleSeq .regular x.seq := by
  change BSSeq.equivLpInfty 𝕜 x ∈ RegularConvSeq 𝕜 ↔ _
  rw [mem_regularConvSeq_iff, memCSDoubleSeq_def, memDoubleConv_regular]
  rfl

theorem csRSeq_le_csBPSeq : CSRSeq 𝕜 ≤ CSBPSeq 𝕜 := fun x hx ↦ by
  rw [mem_csBPSeq_iff]
  exact MemCSDoubleSeq.memCSDoubleSeq_bp ((mem_csRSeq_iff 𝕜 x).1 hx)

/-- `CSRSeq 𝕜` is closed in `BSSeq 𝕜`. -/
theorem isClosed_csRSeq : IsClosed (CSRSeq 𝕜 : Set (BSSeq 𝕜)) :=
  (isClosed_regularConvSeq 𝕜).preimage (BSSeq.equivLpInfty 𝕜).continuous

instance instCompleteSpaceCSRSeq : CompleteSpace (CSRSeq 𝕜) :=
  (isClosed_csRSeq 𝕜).completeSpace_coe

/-- Isometric linear equivalence `CS_r ≃ₗᵢ[𝕜] C_r`. -/
@[expose] def csRSeqEquiv : CSRSeq 𝕜 ≃ₗᵢ[𝕜] RegularConvSeq 𝕜 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun x := ⟨BSSeq.equivLpInfty 𝕜 x.1, x.2⟩
          map_add' x y := Subtype.ext ((BSSeq.equivLpInfty 𝕜).map_add x.1 y.1)
          map_smul' c x := Subtype.ext ((BSSeq.equivLpInfty 𝕜).map_smul c x.1) }
      norm_map' x := (BSSeq.equivLpInfty 𝕜).norm_map x.1 }
    fun y ↦ ⟨⟨(BSSeq.equivLpInfty 𝕜).symm y.1, by
      change BSSeq.equivLpInfty 𝕜 ((BSSeq.equivLpInfty 𝕜).symm y.1) ∈ RegularConvSeq 𝕜
      simpa only [LinearIsometryEquiv.apply_symm_apply] using y.2⟩,
      Subtype.ext ((BSSeq.equivLpInfty 𝕜).apply_symm_apply y.1)⟩

/-- The Banach space `BV` of double sequences of bounded variation, equipped with the `L_1` norm
of `∇ x`. -/
@[ext]
structure BVSeq where
  /-- Underlying double sequence. -/
  seq : ℕ → ℕ → 𝕜
  /-- Absolute summability of `∇ seq`. -/
  mem : MemBVDoubleSeq seq

namespace BVSeq

instance : Zero (BVSeq 𝕜) := ⟨⟨0, by rw [memBVDoubleSeq_def, memL1DoubleSeq_def]; simp⟩⟩

instance : Add (BVSeq 𝕜) := ⟨fun x y ↦ ⟨x.seq + y.seq, by
  have hsum := x.mem.add y.mem
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [backwardDiff2D_add]
  exact norm_add_le _ _⟩⟩

instance : Neg (BVSeq 𝕜) := ⟨fun x ↦ ⟨-x.seq, by
  have hfn : backwardDiff2D (-x.seq) = -backwardDiff2D x.seq := funext₂ (backwardDiff2D_neg x.seq)
  simpa only [memBVDoubleSeq_def, memL1DoubleSeq_def, hfn, Pi.neg_apply, norm_neg] using x.mem⟩⟩

instance : Sub (BVSeq 𝕜) := ⟨fun x y ↦ ⟨x.seq - y.seq, by
  have hsum := x.mem.add y.mem
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [backwardDiff2D_sub]
  exact norm_sub_le _ _⟩⟩

instance : SMul ℕ (BVSeq 𝕜) := ⟨fun n x ↦ ⟨fun i j ↦ n • x.seq i j, by
  rw [memBVDoubleSeq_def, memL1DoubleSeq_def]
  refine (x.mem.mul_left ‖(n : 𝕜)‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [backwardDiff2D_smul, nsmul_eq_mul, norm_mul]⟩⟩

instance : SMul ℤ (BVSeq 𝕜) := ⟨fun n x ↦ ⟨fun i j ↦ n • x.seq i j, by
  rw [memBVDoubleSeq_def, memL1DoubleSeq_def]
  refine (x.mem.mul_left ‖(n : 𝕜)‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [backwardDiff2D_smul, zsmul_eq_mul, norm_mul]⟩⟩

instance : SMul 𝕜 (BVSeq 𝕜) := ⟨fun c x ↦ ⟨fun i j ↦ c • x.seq i j, by
  rw [memBVDoubleSeq_def, memL1DoubleSeq_def]
  refine (x.mem.mul_left ‖c‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [backwardDiff2D_smul, smul_eq_mul, norm_mul]⟩⟩

instance instAddCommGroup : AddCommGroup (BVSeq 𝕜) :=
  Function.Injective.addCommGroup BVSeq.seq (fun _ _ h ↦ BVSeq.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module 𝕜 (BVSeq 𝕜) :=
  Function.Injective.module 𝕜
    ({ toFun := BVSeq.seq, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
    (fun _ _ h ↦ BVSeq.ext h) (fun _ _ ↦ rfl)

/-- Backward-difference linear injection `BVSeq 𝕜 →ₗ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) 1`. -/
@[expose] def backwardDiffLM : BVSeq 𝕜 →ₗ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) 1 where
  toFun x := ⟨Function.uncurry (backwardDiff2D x.seq), memℓp_gen (by
    rw [ENNReal.toReal_one]
    simp_rw [Real.rpow_one]
    exact (memL1DoubleSeq_def _).1 ((memBVDoubleSeq_def _).1 x.mem))⟩
  map_add' x y := lp.ext <| funext fun ⟨k, l⟩ ↦ backwardDiff2D_add x.seq y.seq k l
  map_smul' c x := lp.ext <| funext fun ⟨k, l⟩ ↦ backwardDiff2D_smul c x.seq k l

@[simp]
theorem backwardDiffLM_apply (x : BVSeq 𝕜) (p : ℕ × ℕ) :
    backwardDiffLM 𝕜 x p = backwardDiff2D x.seq p.1 p.2 := (rfl)

theorem backwardDiffLM_injective : Function.Injective (backwardDiffLM 𝕜) := fun x y h ↦ by
  apply BVSeq.ext
  have heq : backwardDiff2D x.seq = backwardDiff2D y.seq := funext₂ fun k l ↦ by
    simpa [backwardDiffLM_apply] using congrArg (fun f : lp (fun _ : ℕ × ℕ ↦ 𝕜) 1 ↦ f (k, l)) h
  ext k l
  rw [← sum_backwardDiff2D_eq x.seq k l, ← sum_backwardDiff2D_eq y.seq k l, heq]

instance instNormedAddCommGroup : NormedAddCommGroup (BVSeq 𝕜) :=
  NormedAddCommGroup.induced (BVSeq 𝕜) (lp (fun _ : ℕ × ℕ ↦ 𝕜) 1)
    (backwardDiffLM 𝕜).toAddMonoidHom (backwardDiffLM_injective 𝕜)

instance instNormedSpace : NormedSpace 𝕜 (BVSeq 𝕜) where
  norm_smul_le c x := by
    change ‖backwardDiffLM 𝕜 (c • x)‖ ≤ ‖c‖ * ‖backwardDiffLM 𝕜 x‖
    rw [map_smul]
    exact norm_smul_le c (backwardDiffLM 𝕜 x)

/-- Isometric linear equivalence `BV ≃ₗᵢ[𝕜] L_u` (`lp (fun _ : ℕ × ℕ ↦ 𝕜) 1`). -/
@[expose] def equivLpOne : BVSeq 𝕜 ≃ₗᵢ[𝕜] lp (fun _ : ℕ × ℕ ↦ 𝕜) 1 :=
  LinearIsometryEquiv.ofSurjective
    { backwardDiffLM 𝕜 with norm_map' := fun _ ↦ rfl }
    fun y ↦ ⟨⟨partialSum2D (fun m n ↦ y (m, n)), by
        have hy := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 y.2
        rw [memBVDoubleSeq_def, memL1DoubleSeq_def]
        simpa using hy⟩,
      lp.ext <| funext fun ⟨k, l⟩ ↦ by
        change backwardDiffLM 𝕜 _ (k, l) = y (k, l)
        rw [backwardDiffLM_apply]
        exact backwardDiff2D_partialSum2D (fun m n ↦ y (m, n)) k l⟩

instance instCompleteSpace : CompleteSpace (BVSeq 𝕜) :=
  (equivLpOne 𝕜).toIsometryEquiv.completeSpace_iff.2 inferInstance

end BVSeq

/-- The linear subspace `C_p ⊂ (ℕ → ℕ → 𝕜)` of Pringsheim-convergent double sequences. -/
@[expose] def PringsheimConvSeq : Submodule 𝕜 (ℕ → ℕ → 𝕜) where
  carrier := {x | MemPringsheimConv x}
  add_mem' hx hy := hx.add hy
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  smul_mem' c _ hx := hx.smul c

@[simp]
theorem mem_pringsheimConvSeq_iff (x : ℕ → ℕ → 𝕜) :
    x ∈ PringsheimConvSeq 𝕜 ↔ MemPringsheimConv x := Iff.rfl

/-- Móricz's seminorm on `C_p`: `p(x) = ‖p-lim_{m,n → ∞} x_{mn}‖`. -/
@[expose] def moriczSeminorm : Seminorm 𝕜 (PringsheimConvSeq 𝕜) where
  toFun x := ‖pringsheimLim x.1‖
  map_zero' := by
    have hz : pringsheimLim (0 : ℕ → ℕ → 𝕜) = 0 := pringsheimLim_eq_of_tendsto tendsto_const_nhds
    simp [hz]
  add_le' x y := by
    change ‖pringsheimLim (x.1 + y.1)‖ ≤ ‖pringsheimLim x.1‖ + ‖pringsheimLim y.1‖
    rw [pringsheimLim_add x.2 y.2]
    exact norm_add_le _ _
  neg' x := by
    change ‖pringsheimLim (-x.1)‖ = ‖pringsheimLim x.1‖
    rw [pringsheimLim_neg x.2, norm_neg]
  smul' c x := by
    change ‖pringsheimLim (c • x.1)‖ = ‖c‖ * ‖pringsheimLim x.1‖
    rw [pringsheimLim_smul c x.2, norm_smul]

/-- Móricz's limit-supremum identity on `C_p`:
`lim_{N → ∞} sup_{m, n ≥ N} ‖x_{mn}‖ = ‖p-lim_{m,n → ∞} x_{mn}‖`. -/
theorem tendsto_iSup_tail_eq_moriczSeminorm (x : PringsheimConvSeq 𝕜) :
    Tendsto (fun N : ℕ ↦ sSup (Set.range fun p : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} ↦
      ‖x.1 p.1.1 p.1.2‖)) atTop (𝓝 (moriczSeminorm 𝕜 x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L := pringsheimLim x.1
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1
    (Metric.tendsto_nhds.1 (tendsto_pringsheimLim x.2) (ε / 2) (by positivity))
  obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.1 hp
  obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.1 hq
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hle : ∀ q : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2}, ‖x.1 q.1.1 q.1.2‖ ≤ ‖L‖ + ε / 2 := by
    rintro ⟨⟨m, n⟩, hm, hn⟩
    have hd : dist (x.1 m n) L < ε / 2 :=
      hpq (hN₁ m ((le_max_left _ _).trans (hN.trans hm)))
        (hN₂ n ((le_max_right _ _).trans (hN.trans hn)))
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (x.1 m n) L]
  have hbdd : BddAbove (Set.range fun q : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} ↦
      ‖x.1 q.1.1 q.1.2‖) :=
    ⟨‖L‖ + ε / 2, Set.forall_mem_range.2 hle⟩
  have hup : sSup (Set.range fun q : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} ↦ ‖x.1 q.1.1 q.1.2‖) ≤
      ‖L‖ + ε / 2 :=
    csSup_le ⟨_, ⟨⟨(N, N), le_rfl, le_rfl⟩, rfl⟩⟩ (Set.forall_mem_range.2 hle)
  have hlo : ‖L‖ - ε / 2 ≤
      sSup (Set.range fun q : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} ↦ ‖x.1 q.1.1 q.1.2‖) := by
    let p₀ : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2} := ⟨(N, N), le_rfl, le_rfl⟩
    have hd : dist (x.1 N N) L < ε / 2 :=
      hpq (hN₁ _ (le_trans (le_max_left _ _) hN)) (hN₂ _ (le_trans (le_max_right _ _) hN))
    rw [dist_eq_norm] at hd
    have hnorm : ‖L‖ - ε / 2 ≤ ‖x.1 p₀.1.1 p₀.1.2‖ := by
      linarith [norm_sub_norm_le L (x.1 N N), norm_sub_rev L (x.1 N N)]
    exact hnorm.trans (le_csSup hbdd ⟨p₀, rfl⟩)
  rw [Real.dist_eq, abs_lt]
  change -ε < _ - ‖L‖ ∧ _ - ‖L‖ < ε
  constructor <;> linarith

end SeriesAndBVBanach

end PaperLib.DoubleSequence
