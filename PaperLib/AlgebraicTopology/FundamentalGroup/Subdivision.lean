/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.Topology.Homotopy.Path

import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Uniform Lebesgue Subdivision and Cover Generation of Fundamental Groupoids

Let `X` be a topological space and `U : ι → Set X` a neighbourhood cover (`∀ x, ∃ i, U i ∈ 𝓝 x`).
Building on `TauCeti.Topology.UnitInterval`, `TauCeti.Topology.Homotopy.Path`,
`TauCeti.Topology.MetricSpace.Lebesgue`, `TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic`, and
`TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration`, this module exposes the uniform
`N`-piece subdivision points of `unitInterval` and proves subpath-composition, uniform Lebesgue
subdivision, and finite-chain cover-generation properties for `FundamentalGroupoid X`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform subdivision points (`unitInterval.uniformPartitionPt`,
   `unitInterval.uniformPartition`)**: for `N, k : ℕ`, `uniformPartitionPt N k` is the `k`-th point
   of the uniform `N`-step subdivision of `[0, 1]` clipped at `1`, taking value `k / N` for
   `k ≤ N`, monotone in `k`, and assembling for `N ≠ 0` into `unitInterval.Partition N`.
2. **Subpath composition and uniform `N`-piece concatenation**: consecutive affine subpaths compose
   in `FundamentalGroupoid X` (and inside `FundamentalGroupoid V` whenever an interval containing
   `a, b, c` maps into `V`), and for every `N ≥ 1` the `N`-piece uniform concatenation and
   `Functor.OfSequence.map` composite both reconstruct `⟦γ⟧`.
3. **Uniform Lebesgue subdivision and cover generation**: every path and continuous square into `X`
   admits a uniform `1 / N` mesh subordinate to any neighbourhood cover `U`, and every morphism in
   `FundamentalGroupoid X` factors as a finite `N`-piece composite of morphisms lifted along the
   subspace inclusions `ContinuousMap.subtypeVal (U i)`.

## Main definitions

- `unitInterval.uniformPartitionPt`: `k`-th point of the uniform `N`-step subdivision of
  `unitInterval`, clipped at `1` via `Set.Icc.addNSMul`.
- `unitInterval.uniformPartition`: uniform `N`-segment `unitInterval.Partition N` for `N ≠ 0`.

## Main results

- `unitInterval.uniformPartitionPt_def`, `unitInterval.coe_uniformPartitionPt`,
  `unitInterval.uniformPartitionPt_zero`, `unitInterval.uniformPartitionPt_self`,
  `unitInterval.uniformPartitionPt_eq_one`, `unitInterval.monotone_uniformPartitionPt`,
  `unitInterval.abs_sub_uniformPartitionPt_le`, `unitInterval.uniformPartition_t`: evaluation,
  monotonicity, and `1 / N` mesh bounds for uniform subdivision points.
- `FundamentalGroupoid.mk_subpath_comp`, `FundamentalGroupoid.mk_subpath_codRestrict_comp`,
  `FundamentalGroupoid.mk_subpath_codRestrict_comp_of_mem_Icc_inf_sup`,
  `FundamentalGroupoid.mk_concat_subpath_uniformPartitionPt`,
  `FundamentalGroupoid.ofSequence_map_mk_subpath_uniformPartitionPt`,
  `FundamentalGroupoid.ofSequence_map_mk_subpath_uniformPartitionPt_eq_mk`: ambient and subspace
  subpath composition and `N`-piece uniform concatenation factorization in `FundamentalGroupoid`.
- `Path.exists_uniformPartition_mem_of_nhds`,
  `ContinuousMap.exists_uniformPartition_square_mem_of_nhds`: uniform Lebesgue subdivision for
  paths and continuous squares.
- `FundamentalGroupoid.mem_arrows_iSup_im_map_subtypeVal`,
  `FundamentalGroupoid.exists_uniformPartition_factorization_of_nhds`: subgroupoid cover
  generation and explicit finite-chain arrow factorization over a neighbourhood cover.
- `FundamentalGroupoid.exists_nontrivial_proper_uniformPartition_subdivision`: nontrivial
  two-open-set Lebesgue subdivision witness on `ℝ`.

## References

- R. Brown, *Topology and Groupoids*, BookSurge, 2006, `ISBN 1-4196-2722-8`, `Zbl 1093.55001`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, `ISBN 978-0-13-181629-9`,
  `Zbl 0951.54001`.

## Tags

unit interval, uniform subdivision, Lebesgue number, subpath, fundamental groupoid, cover generation
-/

public section

noncomputable section

open CategoryTheory Set Topology Metric

/-! ### Uniform Subdivision Points of the Unit Interval -/

namespace unitInterval

/-- The `k`-th point of the uniform `N`-piece subdivision of `unitInterval`, clipped at `1` for
`k ≥ N` via `Set.Icc.addNSMul`. -/
@[expose]
def uniformPartitionPt (N k : ℕ) : unitInterval :=
  Set.Icc.addNSMul zero_le_one (1 / (N : ℝ)) k

/-- Explicit definition of `unitInterval.uniformPartitionPt`. -/
theorem uniformPartitionPt_def (N k : ℕ) :
    uniformPartitionPt N k = Set.Icc.addNSMul zero_le_one (1 / (N : ℝ)) k :=
  rfl

/-- For `k ≤ N`, `unitInterval.uniformPartitionPt N k` coerces to `(k : ℝ) / N`. -/
@[simp, grind =]
theorem coe_uniformPartitionPt {N k : ℕ} (hk : k ≤ N) :
    (uniformPartitionPt N k : ℝ) = k / N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp only [uniformPartitionPt, Nat.cast_zero, div_zero, Std.le_refl, Icc.coe_addNSMul,
      nsmul_zero, add_zero, zero_le_one, inf_of_le_right]
  · rw [uniformPartitionPt, Set.Icc.addNSMul, projIcc_of_mem]
    · simp only [div_eq_mul_inv, one_mul, nsmul_eq_mul, zero_add]
    · simp only [zero_add, nsmul_eq_mul, mem_Icc]
      refine ⟨by positivity, ?_⟩
      rw [mul_one_div, div_le_one (by exact_mod_cast hN)]
      exact_mod_cast hk

/-- The `0`-th uniform subdivision point of `unitInterval` is `0`. -/
@[simp, grind =]
theorem uniformPartitionPt_zero (N : ℕ) : uniformPartitionPt N 0 = 0 :=
  Subtype.ext (by
    simp only [uniformPartitionPt, one_div, inv_nonneg, Nat.cast_nonneg, Icc.coe_addNSMul,
      zero_nsmul, add_zero, zero_le_one, inf_of_le_right, Icc.coe_zero])

/-- For `N ≠ 0`, the `N`-th uniform subdivision point of `unitInterval` is `1`. -/
@[simp, grind =]
theorem uniformPartitionPt_self {N : ℕ} (hN : N ≠ 0) : uniformPartitionPt N N = 1 :=
  Subtype.ext (by
    rw [coe_uniformPartitionPt le_rfl]
    simp only [ne_eq, Nat.cast_eq_zero, hN, not_false_eq_true, div_self, Icc.coe_one])

/-- Beyond `k = N` (for `N ≠ 0`), `unitInterval.uniformPartitionPt N k` clips at `1`. -/
theorem uniformPartitionPt_eq_one {N k : ℕ} (hN : N ≠ 0) (hk : N ≤ k) :
    uniformPartitionPt N k = 1 := by
  rw [uniformPartitionPt, Set.Icc.addNSMul, projIcc_of_right_le]
  · rfl
  · rw [zero_add, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hk

/-- The sequence `k ↦ unitInterval.uniformPartitionPt N k` is monotone. -/
theorem monotone_uniformPartitionPt (N : ℕ) : Monotone (uniformPartitionPt N) :=
  Set.Icc.monotone_addNSMul zero_le_one (by positivity)

/-- Every point `t` in the `k`-th subinterval `[t_k, t_{k+1}]` lies within `1 / N` of `t_k`. -/
theorem abs_sub_uniformPartitionPt_le {N k : ℕ} {t : unitInterval}
    (ht : t ∈ Set.Icc (uniformPartitionPt N k) (uniformPartitionPt N (k + 1))) :
    |(t : ℝ) - uniformPartitionPt N k| ≤ 1 / N :=
  Set.Icc.abs_sub_addNSMul_le zero_le_one (by positivity) k ht

/-- The uniform `N`-segment partition `0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_N = 1` of `unitInterval` for `N ≠ 0`. -/
@[expose]
def uniformPartition (N : ℕ) (hN : N ≠ 0) : Partition N where
  t j := uniformPartitionPt N j
  mono _ _ hij := monotone_uniformPartitionPt N hij
  t_zero := uniformPartitionPt_zero N
  t_last := uniformPartitionPt_self hN

/-- The `j`-th vertex of `unitInterval.uniformPartition N hN` is `uniformPartitionPt N j`. -/
@[simp, grind =]
theorem uniformPartition_t {N : ℕ} (hN : N ≠ 0) (j : Fin (N + 1)) :
    (uniformPartition N hN).t j = uniformPartitionPt N j :=
  rfl

end unitInterval

/-! ### Subpath Composition and Uniform Concatenation Factorization -/

namespace FundamentalGroupoid

variable {X : Type*} [TopologicalSpace X]

/-- **Subpath composition in `FundamentalGroupoid X`.** For any path `γ : Path x y` and parameters
`a, b, c : unitInterval`, the morphisms `⟦γ.subpath a b⟧` and `⟦γ.subpath b c⟧` compose to
`⟦γ.subpath a c⟧`. -/
theorem mk_subpath_comp {x y : X} (γ : Path x y) (a b c : unitInterval) :
    fromPath (Path.Homotopic.Quotient.mk (γ.subpath a b)) ≫
        fromPath (Path.Homotopic.Quotient.mk (γ.subpath b c)) =
      fromPath (Path.Homotopic.Quotient.mk (γ.subpath a c)) := by
  rw [comp_eq]
  exact Path.Homotopic.Quotient.subpath_cast_trans γ a b c rfl rfl rfl

/-- **Subspace subpath composition in `FundamentalGroupoid V`.** Whenever `γ` maps an interval
`[lo, hi]` into `V : Set X` and `a, b, c ∈ [lo, hi]`, the corestricted subpaths compose in
`FundamentalGroupoid V` to the corestriction of `γ.subpath a c`. -/
theorem mk_subpath_codRestrict_comp {V : Set X} {x y : X} (γ : Path x y)
    {lo hi a b c : unitInterval} (hγ : ∀ s ∈ Set.Icc lo hi, γ s ∈ V)
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) (hc : c ∈ Set.Icc lo hi) :
    fromPath (Path.Homotopic.Quotient.mk
        ((γ.subpath a b).codRestrict (x := ⟨γ a, hγ a ha⟩) (y := ⟨γ b, hγ b hb⟩)
          (Path.subpath_apply_mem hγ ha hb))) ≫
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.subpath b c).codRestrict (x := ⟨γ b, hγ b hb⟩) (y := ⟨γ c, hγ c hc⟩)
          (Path.subpath_apply_mem hγ hb hc))) =
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.subpath a c).codRestrict (x := ⟨γ a, hγ a ha⟩) (y := ⟨γ c, hγ c hc⟩)
          (Path.subpath_apply_mem hγ ha hc))) := by
  have hlohi : lo ≤ hi := ha.1.trans ha.2
  obtain ⟨a', rfl⟩ : ∃ a', Icc.convexComb lo hi a' = a := ⟨_, (Icc.eq_convexComb ha.1 ha.2).symm⟩
  obtain ⟨b', rfl⟩ : ∃ b', Icc.convexComb lo hi b' = b := ⟨_, (Icc.eq_convexComb hb.1 hb.2).symm⟩
  obtain ⟨c', rfl⟩ : ∃ c', Icc.convexComb lo hi c' = c := ⟨_, (Icc.eq_convexComb hc.1 hc.2).symm⟩
  let g : C(unitInterval, X) := γ.toContinuousMap.comp ⟨_, Icc.continuous_convexComb lo hi⟩
  let g' : C(unitInterval, V) := ⟨fun t ↦ ⟨g t,
    hγ _ ⟨Icc.le_convexComb hlohi t, Icc.convexComb_le hlohi t⟩⟩,
    g.continuous.codRestrict _⟩
  let p : Path (g' 0) (g' 1) := Path.id.map g'.continuous
  have hp : ∀ t, (p t : X) = γ (Icc.convexComb lo hi t) := fun _ ↦ rfl
  have hpa : (⟨γ (Icc.convexComb lo hi a'), hγ _ ha⟩ : V) = p a' := Subtype.ext (hp a').symm
  have hpb : (⟨γ (Icc.convexComb lo hi b'), hγ _ hb⟩ : V) = p b' := Subtype.ext (hp b').symm
  have hpc : (⟨γ (Icc.convexComb lo hi c'), hγ _ hc⟩ : V) = p c' := Subtype.ext (hp c').symm
  rw [comp_eq, ← Path.cast_subpath_eq_codRestrict γ p hp a' b',
    ← Path.cast_subpath_eq_codRestrict γ p hp b' c',
    ← Path.cast_subpath_eq_codRestrict γ p hp a' c']
  exact Path.Homotopic.Quotient.subpath_cast_trans p a' b' c' hpa hpb hpc

/-- Specialization of `FundamentalGroupoid.mk_subpath_codRestrict_comp` to the minimal spanning
interval `[a ⊓ b ⊓ c, a ⊔ b ⊔ c]`. -/
theorem mk_subpath_codRestrict_comp_of_mem_Icc_inf_sup {V : Set X} {x y : X} (γ : Path x y)
    {a b c : unitInterval} (hγ : ∀ s ∈ Set.Icc (a ⊓ b ⊓ c) (a ⊔ b ⊔ c), γ s ∈ V) :
    let ha : a ∈ Set.Icc (a ⊓ b ⊓ c) (a ⊔ b ⊔ c) :=
      ⟨inf_le_of_left_le inf_le_left, le_sup_of_le_left le_sup_left⟩
    let hb : b ∈ Set.Icc (a ⊓ b ⊓ c) (a ⊔ b ⊔ c) :=
      ⟨inf_le_of_left_le inf_le_right, le_sup_of_le_left le_sup_right⟩
    let hc : c ∈ Set.Icc (a ⊓ b ⊓ c) (a ⊔ b ⊔ c) := ⟨inf_le_right, le_sup_right⟩
    fromPath (Path.Homotopic.Quotient.mk
        ((γ.subpath a b).codRestrict (x := ⟨γ a, hγ a ha⟩) (y := ⟨γ b, hγ b hb⟩)
          (Path.subpath_apply_mem hγ ha hb))) ≫
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.subpath b c).codRestrict (x := ⟨γ b, hγ b hb⟩) (y := ⟨γ c, hγ c hc⟩)
          (Path.subpath_apply_mem hγ hb hc))) =
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.subpath a c).codRestrict (x := ⟨γ a, hγ a ha⟩) (y := ⟨γ c, hγ c hc⟩)
          (Path.subpath_apply_mem hγ ha hc))) :=
  mk_subpath_codRestrict_comp γ hγ
    ⟨inf_le_of_left_le inf_le_left, le_sup_of_le_left le_sup_left⟩
    ⟨inf_le_of_left_le inf_le_right, le_sup_of_le_left le_sup_right⟩
    ⟨inf_le_right, le_sup_right⟩

private lemma conj_eqToHom_fromPath_subpath_zero_one {x y : X} (γ : Path x y)
    {t₀ t₁ : unitInterval} (ht₀ : t₀ = 0) (ht₁ : t₁ = 1) :
    eqToHom (congrArg mk (show x = γ t₀ by rw [ht₀, γ.source])) ≫
        fromPath (Path.Homotopic.Quotient.mk (γ.subpath t₀ t₁)) ≫
        eqToHom (congrArg mk (show γ t₁ = y by rw [ht₁, γ.target])) =
      fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hx : x = γ t₀ := by rw [ht₀, γ.source]
  have hy : y = γ t₁ := by rw [ht₁, γ.target]
  rw [conj_eqToHom hx hy, ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk ?_
  ext t
  rw [Path.cast_coe, ht₀, ht₁, Path.subpath_zero_one, Path.cast_coe]

/-- **Uniform `N`-piece `Path.concat` factorization in `FundamentalGroupoid X`.** For any `N ≥ 1`,
concatenating the `N` uniform subpaths `γ.subpath (t_k) (t_{k+1})` (`0 ≤ k < N`) via `Path.concat`
recovers the morphism `⟦γ⟧` up to endpoint `eqToHom`. -/
theorem mk_concat_subpath_uniformPartitionPt {x y : X} (γ : Path x y) {N : ℕ} (hN : 1 ≤ N) :
    eqToHom (congrArg mk (show x = γ (unitInterval.uniformPartitionPt N ((0 : Fin (N + 1)) : ℕ)) by
        rw [Fin.val_zero, unitInterval.uniformPartitionPt_zero, γ.source])) ≫
      fromPath (Path.Homotopic.Quotient.mk
        (Path.concat (fun j : Fin (N + 1) ↦ γ (unitInterval.uniformPartitionPt N j))
          (fun k : Fin N ↦ γ.subpath (unitInterval.uniformPartitionPt N k.castSucc)
            (unitInterval.uniformPartitionPt N k.succ)))) ≫
      eqToHom (congrArg mk (show γ (unitInterval.uniformPartitionPt N (Fin.last N : ℕ)) = y by
        rw [Fin.val_last, unitInterval.uniformPartitionPt_self (Nat.one_le_iff_ne_zero.mp hN),
          γ.target])) =
      fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  have hconcat :
      fromPath (Path.Homotopic.Quotient.mk
        (Path.concat (fun j : Fin (N + 1) ↦ γ (unitInterval.uniformPartitionPt N j))
          (fun k : Fin N ↦ γ.subpath (unitInterval.uniformPartitionPt N k.castSucc)
            (unitInterval.uniformPartitionPt N k.succ)))) =
      fromPath (Path.Homotopic.Quotient.mk
        (γ.subpath (unitInterval.uniformPartitionPt N ((0 : Fin (N + 1)) : ℕ))
          (unitInterval.uniformPartitionPt N (Fin.last N : ℕ)))) :=
    Path.Homotopic.Quotient.eq.mpr
      (Path.Homotopic.concat_subpath γ fun j : Fin (N + 1) ↦ unitInterval.uniformPartitionPt N j)
  rw [hconcat]
  exact conj_eqToHom_fromPath_subpath_zero_one γ
    (by rw [Fin.val_zero, unitInterval.uniformPartitionPt_zero])
    (by rw [Fin.val_last, unitInterval.uniformPartitionPt_self hN0])

/-- Categorical `Functor.OfSequence.map` composite of consecutive uniform subpaths from index `a`
to index `b` (`a ≤ b`). -/
theorem ofSequence_map_mk_subpath_uniformPartitionPt {x y : X} (γ : Path x y) (N : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    Functor.OfSequence.map
        (fun k ↦ fromPath (Path.Homotopic.Quotient.mk
          (γ.subpath (unitInterval.uniformPartitionPt N k)
            (unitInterval.uniformPartitionPt N (k + 1)))))
        a b hab =
      fromPath (Path.Homotopic.Quotient.mk
        (γ.subpath (unitInterval.uniformPartitionPt N a)
          (unitInterval.uniformPartitionPt N b))) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Functor.OfSequence.map_id, id_eq_path_refl, Path.Homotopic.Quotient.subpath_self]
    rfl
  | succ b hab ih =>
    rw [Functor.OfSequence.map_comp _ a b (b + 1) hab b.le_succ, ih,
      Functor.OfSequence.map_le_succ, mk_subpath_comp]

/-- **Uniform `N`-piece categorical composite factorization in `FundamentalGroupoid X`.** For any
`N ≥ 1`, the `N`-fold categorical composite of `⟦γ.subpath (t_k) (t_{k+1})⟧` from `0` to `N` via
`Functor.OfSequence.map` equals `⟦γ⟧` up to endpoint `eqToHom`. -/
theorem ofSequence_map_mk_subpath_uniformPartitionPt_eq_mk {x y : X} (γ : Path x y) {N : ℕ}
    (hN : 1 ≤ N) :
    eqToHom (congrArg mk (show x = γ (unitInterval.uniformPartitionPt N 0) by
        rw [unitInterval.uniformPartitionPt_zero, γ.source])) ≫
      Functor.OfSequence.map
        (fun k ↦ fromPath (Path.Homotopic.Quotient.mk
          (γ.subpath (unitInterval.uniformPartitionPt N k)
            (unitInterval.uniformPartitionPt N (k + 1)))))
        0 N (Nat.zero_le N) ≫
      eqToHom (congrArg mk (show γ (unitInterval.uniformPartitionPt N N) = y by
        rw [unitInterval.uniformPartitionPt_self (Nat.one_le_iff_ne_zero.mp hN), γ.target])) =
      fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  rw [ofSequence_map_mk_subpath_uniformPartitionPt]
  exact conj_eqToHom_fromPath_subpath_zero_one γ
    (unitInterval.uniformPartitionPt_zero N)
    (unitInterval.uniformPartitionPt_self hN0)

end FundamentalGroupoid

/-! ### Uniform Lebesgue Subdivision for Paths and Squares, and Cover Generation -/

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- **Uniform Lebesgue subdivision for paths.** Given a neighbourhood cover `U` of `X` and any path
`γ : Path x y`, there exists `N₀ ≥ 1` such that for every `N ≥ N₀` and every `k < N`, the `k`-th
uniform subinterval `[t_k, t_{k+1}]` maps into a single cover member `U i`. -/
theorem exists_uniformPartition_mem_of_nhds {ι : Type*} {U : ι → Set X}
    (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) {x y : X} (γ : Path x y) :
    ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ k < N, ∃ i,
      ∀ t ∈ Set.Icc (unitInterval.uniformPartitionPt N k)
        (unitInterval.uniformPartitionPt N (k + 1)), γ t ∈ U i := by
  obtain ⟨δ, hδ, h⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds isCompact_univ
    (c := fun i ↦ γ ⁻¹' U i) fun t _ ↦
      (hU (γ t)).imp fun _ ↦ γ.continuous.continuousAt.preimage_mem_nhds
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), fun N hN k _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := h (unitInterval.uniformPartitionPt N k) (mem_univ _)
  refine ⟨i, fun t ht ↦ hi ?_⟩
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
  exact (unitInterval.abs_sub_uniformPartitionPt_le ht).trans_lt <|
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)).trans_lt hn

end Path

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- **Uniform Lebesgue subdivision for continuous squares.** Given a neighbourhood cover `U` of `X`
and any continuous map `H : C(unitInterval × unitInterval, X)`, there exists `N ≥ 1` such that for
all `l < N` and `k < N`, the subsquare `[t_l, t_{l+1}] × [t_k, t_{k+1}]` maps into a single cover
member `U i`. -/
theorem exists_uniformPartition_square_mem_of_nhds {ι : Type*} {U : ι → Set X}
    (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) (H : C(unitInterval × unitInterval, X)) :
    ∃ N ≥ 1, ∀ l < N, ∀ k < N, ∃ i,
      ∀ t ∈ Set.Icc (unitInterval.uniformPartitionPt N l)
        (unitInterval.uniformPartitionPt N (l + 1)),
      ∀ s ∈ Set.Icc (unitInterval.uniformPartitionPt N k)
        (unitInterval.uniformPartitionPt N (k + 1)), H (t, s) ∈ U i := by
  obtain ⟨δ, hδ, h⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds isCompact_univ
    (c := fun i ↦ H ⁻¹' U i) fun ts _ ↦
      (hU (H ts)).imp fun _ ↦ H.continuous.continuousAt.preimage_mem_nhds
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hN : (1 / ((n + 1 : ℕ) : ℝ)) < δ := by exact_mod_cast hn
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), fun l _ k _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := h
    (unitInterval.uniformPartitionPt (n + 1) l, unitInterval.uniformPartitionPt (n + 1) k)
    (mem_univ _)
  refine ⟨i, fun t ht s hs ↦ hi ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
    Real.dist_eq]
  exact ⟨(unitInterval.abs_sub_uniformPartitionPt_le ht).trans_lt hN,
    (unitInterval.abs_sub_uniformPartitionPt_le hs).trans_lt hN⟩

end ContinuousMap

namespace FundamentalGroupoid

variable {X : Type*} [TopologicalSpace X]

/-- Every arrow `f : a ⟶ b` of `FundamentalGroupoid X` belongs to the subgroupoid supremum
generated by the images of the subspace inclusion functors of a neighbourhood cover `U`. -/
theorem mem_arrows_iSup_im_map_subtypeVal {ι : Type*} {U : ι → Set X}
    (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) {a b : FundamentalGroupoid X} (f : a ⟶ b) :
    f ∈ (⨆ i, Subgroupoid.im (map (ContinuousMap.subtypeVal (U i)))
      (ContinuousMap.fundamentalGroupoid_map_obj_injective
        (ContinuousMap.subtypeVal (U i)) Subtype.val_injective)).arrows a b := by
  rw [TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top hU]
  trivial

/-- **Explicit finite-chain arrow factorization over a neighbourhood cover.** Every morphism
`f : a ⟶ b` in `FundamentalGroupoid X` is represented by a path `γ` admitting an `N ≥ 1` uniform
partition into pieces `0 ≤ k < N` whose `N`-fold composite equals `f` and each of which lifts to a
morphism in `FundamentalGroupoid (U i)` mapped forward by `ContinuousMap.subtypeVal (U i)`. -/
theorem exists_uniformPartition_factorization_of_nhds {ι : Type*} {U : ι → Set X}
    (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) {a b : FundamentalGroupoid X} (f : a ⟶ b) :
    ∃ (γ : Path a.as b.as) (N : ℕ) (hN : 1 ≤ N),
      f = eqToHom (show a = mk (γ (unitInterval.uniformPartitionPt N 0)) by
          cases a; exact congrArg mk (by rw [unitInterval.uniformPartitionPt_zero, γ.source])) ≫
        Functor.OfSequence.map
          (fun k ↦ fromPath (Path.Homotopic.Quotient.mk
            (γ.subpath (unitInterval.uniformPartitionPt N k)
              (unitInterval.uniformPartitionPt N (k + 1)))))
          0 N (Nat.zero_le N) ≫
        eqToHom (show mk (γ (unitInterval.uniformPartitionPt N N)) = b by
          cases b
          exact congrArg mk (by
            rw [unitInterval.uniformPartitionPt_self (Nat.one_le_iff_ne_zero.mp hN), γ.target])) ∧
      ∀ k < N, ∃ (i : ι) (hx : γ (unitInterval.uniformPartitionPt N k) ∈ U i)
        (hy : γ (unitInterval.uniformPartitionPt N (k + 1)) ∈ U i)
        (g : mk (⟨γ (unitInterval.uniformPartitionPt N k), hx⟩ : U i) ⟶
          mk ⟨γ (unitInterval.uniformPartitionPt N (k + 1)), hy⟩),
        (map (ContinuousMap.subtypeVal (U i))).map g =
          fromPath (Path.Homotopic.Quotient.mk
            (γ.subpath (unitInterval.uniformPartitionPt N k)
              (unitInterval.uniformPartitionPt N (k + 1)))) := by
  rcases a with ⟨x⟩
  rcases b with ⟨y⟩
  induction f using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨N, hN, hfine⟩ := Path.exists_uniformPartition_mem_of_nhds hU γ
  refine ⟨γ, N, hN, (ofSequence_map_mk_subpath_uniformPartitionPt_eq_mk γ hN).symm,
    fun k hk ↦ ?_⟩
  obtain ⟨i, hi⟩ := hfine N le_rfl k hk
  have hle : unitInterval.uniformPartitionPt N k ≤ unitInterval.uniformPartitionPt N (k + 1) :=
    unitInterval.monotone_uniformPartitionPt N k.le_succ
  have hx : γ (unitInterval.uniformPartitionPt N k) ∈ U i := hi _ ⟨le_rfl, hle⟩
  have hy : γ (unitInterval.uniformPartitionPt N (k + 1)) ∈ U i := hi _ ⟨hle, le_rfl⟩
  have hmem : ∀ u, γ.subpath (unitInterval.uniformPartitionPt N k)
      (unitInterval.uniformPartitionPt N (k + 1)) u ∈ U i :=
    Path.subpath_apply_mem hi ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  refine ⟨i, hx, hy,
    Path.Homotopic.Quotient.mk
      ((γ.subpath (unitInterval.uniformPartitionPt N k)
        (unitInterval.uniformPartitionPt N (k + 1))).codRestrict
        (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) hmem), ?_⟩
  rw [map_map, ← Path.Homotopic.Quotient.mk_map]
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_codRestrict _ hmem)

/-- **Non-vacuity witness for Lebesgue subdivision**: on the nontrivial space `ℝ` covered by two
overlapping open half-lines `(-∞, 2/3)` and `(1/3, ∞)`, the standard path from `0` to `1` does not
lie in either cover member alone, yet admits a uniform partition (`N ≥ 2`) whose pieces lie inside
individual cover members. -/
theorem exists_nontrivial_proper_uniformPartition_subdivision :
    ∃ (U : Bool → Set ℝ) (γ : Path (0 : ℝ) 1),
      Nontrivial ℝ ∧
      (∀ x : ℝ, ∃ b : Bool, U b ∈ 𝓝 x) ∧
      (∀ b : Bool, ¬ Set.range γ ⊆ U b) ∧
      ∃ N ≥ 2, ∀ k < N, ∃ b : Bool,
        ∀ t ∈ Set.Icc (unitInterval.uniformPartitionPt N k)
          (unitInterval.uniformPartitionPt N (k + 1)), γ t ∈ U b := by
  let U : Bool → Set ℝ := fun b ↦ if b then Set.Ioi (1 / 3 : ℝ) else Set.Iio (2 / 3 : ℝ)
  let γ : Path (0 : ℝ) 1 :=
    { toFun := fun t : unitInterval ↦ (t : ℝ)
      continuous_toFun := continuous_subtype_val
      source' := rfl
      target' := rfl }
  have hU : ∀ x : ℝ, ∃ b : Bool, U b ∈ 𝓝 x := fun x ↦ by
    rcases lt_or_ge x (2 / 3 : ℝ) with hx | hx
    · exact ⟨false, isOpen_Iio.mem_nhds hx⟩
    · exact ⟨true, isOpen_Ioi.mem_nhds (show (1 / 3 : ℝ) < x by linarith)⟩
  have hnot : ∀ b : Bool, ¬ Set.range γ ⊆ U b := by
    intro b hb
    cases b
    · have h1 : (1 : ℝ) ∈ Set.Iio (2 / 3 : ℝ) := hb ⟨1, rfl⟩
      linarith [Set.mem_Iio.mp h1]
    · have h0 : (0 : ℝ) ∈ Set.Ioi (1 / 3 : ℝ) := hb ⟨0, rfl⟩
      linarith [Set.mem_Ioi.mp h0]
  obtain ⟨N₀, _, hfine⟩ := Path.exists_uniformPartition_mem_of_nhds hU γ
  refine ⟨U, γ, inferInstance, hU, hnot, max N₀ 2, le_max_right N₀ 2,
    fun k hk ↦ hfine (max N₀ 2) (le_max_left N₀ 2) k hk⟩

end FundamentalGroupoid

end

end
