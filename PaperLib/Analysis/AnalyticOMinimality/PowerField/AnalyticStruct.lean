/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticQE
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.Bridge

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The O-Minimal Structure `ℝ_an`, Puiseux Selection, and Restricted Power Expansion

Combines compact-cube reduction (`CubeReduce`) with the Denef–van den Dries Weierstrass
quantifier-elimination and Puiseux-witness theorem (`AnalyticQE`) to construct the geometric
o-minimal structure `Real.analyticOMinimalStructure` (`ℝ_an`) expanding
`Real.restrictedAnalyticDivFamily`, `Real.restrictedAnalyticFamily`, and
`Real.restrictedPowerFamily K`, and proves Puiseux curve selection, polynomial boundedness,
and `definableExponents = ℚ` for `ℝ_an`.

## Main declarations

* `Real.isQFDefinableIn_proj_append_anDiv`, `Real.isQFDefinableIn_proj_snoc_anDiv`:
  full quantifier elimination for `Real.restrictedAnalyticDivFamily`.
* `Real.exists_puiseux_witness_of_isQFDefinableIn_anDiv`:
  Puiseux witness selection for projections of QF-definable sets in `restrictedAnalyticDivFamily`.
* `Real.analyticOMinimalStructure`: the geometric o-minimal structure `ℝ_an` on `ℝ`.
* `Real.analyticOMinimalStructure_isExpansion_restrictedAnalyticDivFamily`,
  `Real.analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily`,
  `Real.analyticOMinimalStructure_isExpansion_restrictedPowerFamily`,
  `Real.analyticOMinimalStructure_isExpansion_finiteRestrictedPowerFamily`:
  expansion theorems for restricted analytic and restricted power families.
* `Real.isPuiseuxAtZero_of_isDefinableFun_analytic`,
  `Real.isPolynomiallyBounded_analyticOMinimalStructure`,
  `Real.definableExponents_analyticOMinimalStructure`:
  Puiseux expansion, polynomial boundedness, and rational definable exponents of `ℝ_an`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

namespace Real

/-! ### 1. Full Quantifier Elimination and Puiseux Witness Selection for `ℝ_an` -/

/-- **Full Quantifier Elimination for `Real.restrictedAnalyticDivFamily`**:
the coordinate projection of any quantifier-free definable subset of `ℝ^{n+m}` in
`restrictedAnalyticDivFamily` is quantifier-free definable in `restrictedAnalyticDivFamily`. -/
theorem isQFDefinableIn_proj_append_anDiv {n m : ℕ} {S : Set (Fin (n + m) → ℝ)}
    (hS : IsQFDefinableIn restrictedAnalyticDivFamily S) :
    IsQFDefinableIn restrictedAnalyticDivFamily
      {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ S} := by
  obtain ⟨B, p, G, T, M, F, Φ, _, hG_qf, hT_tf, hF_an, hcover, _⟩ :=
    exists_cubeAnalyticProj_cover_of_isQFDefinableIn_anDiv hS
  have heq : {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ S} =
      ⋃ β : Fin B, G β ∩ {x : Fin n → ℝ | (fun i ↦ T β i x) ∈ CubeAnalyticProj (F β) (Φ β)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact hcover x
  rw [heq]
  refine isQFDefinableIn_iUnion fun β ↦ (hG_qf β).inter ?_
  exact isQFDefinableIn_preimage_isTermFun
    (cubeAnalyticProj_qe_and_puiseux (m + p) (F β) (Φ β) (hF_an β)).1 (hT_tf β)

/-- Single-coordinate (`Fin.snoc`) projection elimination for `Real.restrictedAnalyticDivFamily`. -/
theorem isQFDefinableIn_proj_snoc_anDiv {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (hS : IsQFDefinableIn restrictedAnalyticDivFamily S) :
    IsQFDefinableIn restrictedAnalyticDivFamily
      {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S} := by
  have heq : {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S} =
      {x : Fin n → ℝ | ∃ y : Fin 1 → ℝ, Fin.append x y ∈ S} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun _ ↦ t, ?_⟩
      convert ht using 1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        have h : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
        rw [h, Fin.append_right]
      · rw [Fin.snoc_castSucc]
        have h : j.castSucc = Fin.castAdd 1 j := by ext; rfl
        rw [h, Fin.append_left]
    · rintro ⟨y, hy⟩
      refine ⟨y 0, ?_⟩
      convert hy using 1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        have h : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
        rw [h, Fin.append_right]
      · rw [Fin.snoc_castSucc]
        have h : j.castSucc = Fin.castAdd 1 j := by ext; rfl
        rw [h, Fin.append_left]
  rw [heq]
  exact isQFDefinableIn_proj_append_anDiv hS

/-- **Uniform-Denominator Puiseux Witness Selection for `Real.restrictedAnalyticDivFamily`**:
for every QF-definable set `S ⊆ ℝ^{n+m}`, there exists `K > 0` depending only on `S` such that
whenever a tuple of `IsPuiseuxWith p` germs `g` eventually lies in the projection of `S`, there
is an `IsPuiseuxWith (p * K)` witness `y` at `0⁺`. -/
theorem exists_uniform_puiseux_witness_of_isQFDefinableIn_anDiv {n m : ℕ}
    {S : Set (Fin (n + m) → ℝ)} (hS : IsQFDefinableIn restrictedAnalyticDivFamily S) :
    ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ {g : Fin n → ℝ → ℝ},
      (∀ i, IsPuiseuxWith p (g i)) →
      (∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : Fin m → ℝ, Fin.append (fun i ↦ g i t) y ∈ S) →
      ∃ y : Fin m → ℝ → ℝ, (∀ j, IsPuiseuxWith (p * K) (y j)) ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, Fin.append (fun i ↦ g i t) (fun j ↦ y j t) ∈ S := by
  obtain ⟨B, p0, G, T, M, F, Φ, invY, hG_qf, hT_tf, hF_an, hcover, hwit⟩ :=
    exists_cubeAnalyticProj_cover_of_isQFDefinableIn_anDiv hS
  let Piece : Fin B → Set (Fin n → ℝ) := fun β ↦
    G β ∩ {x : Fin n → ℝ | (fun i ↦ T β i x) ∈ CubeAnalyticProj (F β) (Φ β)}
  have hPiece_qf : ∀ β, IsQFDefinableIn restrictedAnalyticDivFamily (Piece β) := fun β ↦
    (hG_qf β).inter (isQFDefinableIn_preimage_isTermFun
      (cubeAnalyticProj_qe_and_puiseux (m + p0) (F β) (Φ β) (hF_an β)).1 (hT_tf β))
  choose Kβ hKβ_pos hKβ_puis using fun β : Fin B ↦
    (cubeAnalyticProj_qe_and_puiseux (m + p0) (F β) (Φ β) (hF_an β)).2
  let K : ℕ := ∏ β : Fin B, Kβ β
  have hK_pos : 0 < K := Finset.prod_pos fun β _ ↦ hKβ_pos β
  refine ⟨K, hK_pos, fun p hp g hg hev ↦ ?_⟩
  have hev_union : ∀ᶠ t : ℝ in 𝓝[>] 0, (fun i ↦ g i t) ∈ ⋃ β : Fin B, Piece β :=
    hev.mono fun t ht ↦ by
      obtain ⟨β, hGβ, hCube⟩ := (hcover (fun i ↦ g i t)).mp ht
      exact Set.mem_iUnion.mpr ⟨β, hGβ, hCube⟩
  obtain ⟨β, hβ_ev⟩ := eventually_mem_exists_of_iUnion_isQF hPiece_qf
    (fun i ↦ (hg i).toIsPuiseuxAtZero) hev_union
  let gT : Fin n → ℝ → ℝ := fun i t ↦ T β i (fun r ↦ g r t)
  have hgT_puis : ∀ i, IsPuiseuxWith p (gT i) := fun i ↦
    IsPuiseuxWith.comp_isTermFun_anDiv hp (hT_tf β i) hg
  have hgT_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (fun i ↦ gT i t) ∈ CubeAnalyticProj (F β) (Φ β) :=
    hβ_ev.mono fun t ht ↦ ht.2
  obtain ⟨u, hu_puis, hu_ev⟩ := hKβ_puis β p hp gT hgT_puis hgT_ev
  have hdvd : p * Kβ β ∣ p * K :=
    mul_dvd_mul_left p (Finset.dvd_prod_of_mem Kβ (Finset.mem_univ β))
  have hpK : 0 < p * K := Nat.mul_pos hp hK_pos
  let y : Fin m → ℝ → ℝ := fun j t ↦
    if invY β j then (u (Fin.castAdd p0 j) t)⁻¹ else u (Fin.castAdd p0 j) t
  have hy_puis : ∀ j, IsPuiseuxWith (p * K) (y j) := fun j ↦ by
    dsimp only [y]
    have huj : IsPuiseuxWith (p * K) (u (Fin.castAdd p0 j)) :=
      (hu_puis (Fin.castAdd p0 j)).of_dvd hdvd hpK
    cases invY β j
    · simpa only [Bool.false_eq_true, ↓reduceIte] using huj
    · simpa only [↓reduceIte] using huj.inv
  refine ⟨y, hy_puis, ?_⟩
  filter_upwards [hβ_ev, hu_ev] with t ht_piece ⟨hu_cube, hu_Φ⟩
  exact (hwit β (fun i ↦ g i t) (fun l ↦ u l t) ht_piece.1 hu_cube hu_Φ).2

/-- **Puiseux Witness Selection for `Real.restrictedAnalyticDivFamily`**:
if a tuple of Puiseux germs `g : Fin n → ℝ → ℝ` eventually lies in the projection of a QF-definable
set `S ⊆ ℝ^{n+m}`, then there is a Puiseux germ witness `y : Fin m → ℝ → ℝ` such that
`Fin.append (g · t) (y · t) ∈ S` for all sufficiently small `t > 0`. -/
theorem exists_puiseux_witness_of_isQFDefinableIn_anDiv {n m : ℕ}
    {S : Set (Fin (n + m) → ℝ)} (hS : IsQFDefinableIn restrictedAnalyticDivFamily S)
    {g : Fin n → ℝ → ℝ} (hg : ∀ i, IsPuiseuxAtZero (g i))
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : Fin m → ℝ, Fin.append (fun i ↦ g i t) y ∈ S) :
    ∃ y : Fin m → ℝ → ℝ, (∀ j, IsPuiseuxAtZero (y j)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, Fin.append (fun i ↦ g i t) (fun j ↦ y j t) ∈ S := by
  obtain ⟨K, _, hK⟩ := exists_uniform_puiseux_witness_of_isQFDefinableIn_anDiv hS
  choose p hp using fun i ↦ isPuiseuxAtZero_iff_exists_isPuiseuxWith.mp (hg i)
  let P : ℕ := ∏ i : Fin n, p i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ (hp i).pos
  have hgP : ∀ i, IsPuiseuxWith P (g i) := fun i ↦
    (hp i).of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) hP
  obtain ⟨y, hy, hy_ev⟩ := hK P hP hgP hev
  exact ⟨y, fun j ↦ (hy j).toIsPuiseuxAtZero, hy_ev⟩

/-! ### 2. The Geometric O-Minimal Structure `ℝ_an` -/

/-- The geometric o-minimal structure `ℝ_an` on `ℝ`, whose definable sets are the quantifier-free
definable sets of `Real.restrictedAnalyticDivFamily`. -/
def analyticOMinimalStructure : Real.OMinimalStructure :=
  ⟨fun n ↦ {A : Set (Fin n → ℝ) | IsQFDefinableIn restrictedAnalyticDivFamily A},
    isOMinimalCollection_iff.mpr
      ⟨fun _ ↦ IsQFDefinableIn.empty,
       fun _ _ hA ↦ hA.compl,
       fun _ _ _ hA hB ↦ hA.union hB,
       fun _ _ hA ↦ isQFDefinableIn_preimage_isTermFun hA (fun i ↦ IsTermFun.proj i.castSucc),
       fun _ _ hA ↦ isQFDefinableIn_preimage_isTermFun hA (fun i ↦ IsTermFun.proj i.succ),
       fun _ _ hA ↦ isQFDefinableIn_proj_snoc_anDiv hA,
       fun _ i j ↦ IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.proj j),
       fun _ P ↦ IsQFDefinableIn.eqLocus (IsTermFun.of_mvPolynomial _ P) IsTermFun.zero,
       fun A hA ↦ isFiniteUnionOfPointsAndIntervals_of_isQFDefinableIn_anDiv <| by
         have hA' : IsQFDefinableIn restrictedAnalyticDivFamily A := hA
         convert hA' using 1
         ext x
         have hx : ![x 0] = x := funext fun i ↦ by fin_cases i; rfl
         simp [hx]⟩⟩

lemma analyticOMinimalStructure_definableSets_def (n : ℕ) :
    analyticOMinimalStructure.definableSets n =
      {A : Set (Fin n → ℝ) | IsQFDefinableIn restrictedAnalyticDivFamily A} := rfl

@[simp, grind =] lemma mem_analyticOMinimalStructure_definableSets_iff {n : ℕ}
    {A : Set (Fin n → ℝ)} :
    A ∈ analyticOMinimalStructure.definableSets n ↔
      IsQFDefinableIn restrictedAnalyticDivFamily A := Iff.rfl

lemma analyticOMinimalStructure_isDefinable_iff {n : ℕ}
    {A : Set (Fin n → ℝ)} :
    analyticOMinimalStructure.IsDefinable A ↔
      IsQFDefinableIn restrictedAnalyticDivFamily A := Iff.rfl

/-- `ℝ_an` expands `Real.restrictedAnalyticDivFamily`. -/
theorem analyticOMinimalStructure_isExpansion_restrictedAnalyticDivFamily :
    analyticOMinimalStructure.IsExpansion restrictedAnalyticDivFamily := by
  intro n f hf
  rw [OMinimalStructure.isDefinableFun_iff, analyticOMinimalStructure_isDefinable_iff]
  have hgraph : {z : Fin (n + 1) → ℝ | Fin.init z ∈ Set.univ ∧ z (Fin.last n) = f (Fin.init z)} =
      {z : Fin (n + 1) → ℝ | z (Fin.last n) = f (fun i ↦ z i.castSucc)} := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, true_and]
    rfl
  rw [hgraph]
  exact IsQFDefinableIn.eqLocus (IsTermFun.proj (Fin.last n))
    (IsTermFun.apply f hf (fun i z ↦ z i.castSucc) (fun i ↦ IsTermFun.proj i.castSucc))

/-- `ℝ_an` expands `Real.restrictedAnalyticFamily`. -/
theorem analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily :
    analyticOMinimalStructure.IsExpansion restrictedAnalyticFamily :=
  analyticOMinimalStructure_isExpansion_restrictedAnalyticDivFamily.mono
    restrictedAnalyticFamily_subset_anDiv

/-- For every real exponent `r : ℝ`, `x ↦ (x 0) ^ r` is real-analytic on
`{x : Fin 1 → ℝ | 0 < x 0}`. -/
private lemma analyticOnNhd_rpow_coord (r : ℝ) :
    AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ ↦ (x 0) ^ r) {x : Fin 1 → ℝ | (0 : ℝ) < x 0} := by
  intro x hx
  have hproj : AnalyticAt ℝ (fun z : Fin 1 → ℝ ↦ z 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt x
  have hlog : AnalyticAt ℝ (fun z : Fin 1 → ℝ ↦ Real.log (z 0)) x :=
    (analyticAt_log hx).comp_of_eq hproj rfl
  have hexp : AnalyticAt ℝ (fun z : Fin 1 → ℝ ↦ Real.exp (Real.log (z 0) * r)) x :=
    analyticAt_rexp.comp (hlog.mul analyticAt_const)
  have hev : (fun z : Fin 1 → ℝ ↦ Real.exp (Real.log (z 0) * r)) =ᶠ[𝓝 x]
      (fun z : Fin 1 → ℝ ↦ (z 0) ^ r) := by
    have hpos : ∀ᶠ z : Fin 1 → ℝ in 𝓝 x, (0 : ℝ) < z 0 :=
      (continuous_apply (0 : Fin 1)).continuousAt.eventually (Ioi_mem_nhds hx)
    exact hpos.mono fun z hz ↦ (Real.rpow_def_of_pos hz r).symm
  exact hexp.congr hev

/-- Every compactly restricted unary power function `restrictedPowerUnaryFun r` is globally
definable in `ℝ_an`. -/
theorem isDefinableFun_restrictedPowerUnaryFun_analytic (r : ℝ) :
    analyticOMinimalStructure.IsDefinableFun Set.univ (restrictedPowerUnaryFun r) := by
  let a : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let b : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
  have hab : ∀ i : Fin 1, a i < b i := fun _ ↦ by norm_num [a, b]
  have hU_open : IsOpen {x : Fin 1 → ℝ | (0 : ℝ) < x 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hBox_sub : compactBox a b ⊆ {x : Fin 1 → ℝ | (0 : ℝ) < x 0} := fun x hx ↦ by
    have h0 := (mem_compactBox_iff.mp hx) 0
    dsimp only [a] at h0
    change (0 : ℝ) < x 0
    linarith [h0.1]
  have hBox_fun : analyticOMinimalStructure.IsDefinableFun (compactBox a b)
      (fun x : Fin 1 → ℝ ↦ (x 0) ^ r) :=
    OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
      analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily
      hab hU_open hBox_sub (analyticOnNhd_rpow_coord r)
  have hBox_def : analyticOMinimalStructure.IsDefinable (compactBox a b) :=
    hBox_fun.definable_domain
  have hOut_fun : analyticOMinimalStructure.IsDefinableFun (compactBox a b)ᶜ (fun _ ↦ (0 : ℝ)) :=
    OMinimalStructure.IsDefinableFun.const hBox_def.compl 0
  have huniv : compactBox a b ∪ (compactBox a b)ᶜ = Set.univ := Set.union_compl_self _
  rw [← huniv]
  refine hBox_fun.glue hOut_fun (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have h0 := (mem_compactBox_iff.mp hx) 0
    dsimp only [a, b] at h0
    simp only [restrictedPowerUnaryFun_apply, h0.1, h0.2, and_self, ↓reduceIte]
  · have hnot : ¬ ((1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2) := fun h ↦
      hx.1 (mem_compactBox_iff.mpr fun i ↦ by fin_cases i; exact h)
    simp only [restrictedPowerUnaryFun_apply, hnot, ↓reduceIte]

/-- `ℝ_an` expands `Real.restrictedPowerFamily K` for every subfield `K : Subfield ℝ`. -/
theorem analyticOMinimalStructure_isExpansion_restrictedPowerFamily (K : Subfield ℝ) :
    analyticOMinimalStructure.IsExpansion (restrictedPowerFamily K) := by
  intro n f hf
  rcases n with _ | _ | n
  · exact hf.elim
  · rcases hf with ⟨r, _, rfl⟩
    exact isDefinableFun_restrictedPowerUnaryFun_analytic r
  · exact hf.elim

/-- `ℝ_an` expands `Real.finiteRestrictedPowerFamily S` for every `S : Finset ℝ`. -/
theorem analyticOMinimalStructure_isExpansion_finiteRestrictedPowerFamily (S : Finset ℝ) :
    analyticOMinimalStructure.IsExpansion (finiteRestrictedPowerFamily S) := by
  intro n f hf
  rcases n with _ | _ | n
  · exact hf.elim
  · rcases hf with ⟨r, _, rfl⟩
    exact isDefinableFun_restrictedPowerUnaryFun_analytic r
  · exact hf.elim

/-! ### 3. Puiseux Selection, Polynomial Boundedness, and Exponents of `ℝ_an` -/

/-- Uniform-denominator Puiseux witness selection for definable sets of `ℝ_an`. -/
theorem exists_uniform_puiseux_witness_of_isDefinable_analytic {n m : ℕ}
    {S : Set (Fin (n + m) → ℝ)} (hS : analyticOMinimalStructure.IsDefinable S) :
    ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ {g : Fin n → ℝ → ℝ},
      (∀ i, IsPuiseuxWith p (g i)) →
      (∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : Fin m → ℝ, Fin.append (fun i ↦ g i t) y ∈ S) →
      ∃ y : Fin m → ℝ → ℝ, (∀ j, IsPuiseuxWith (p * K) (y j)) ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, Fin.append (fun i ↦ g i t) (fun j ↦ y j t) ∈ S :=
  exists_uniform_puiseux_witness_of_isQFDefinableIn_anDiv hS

/-- **Uniform Puiseux Denominator for `ℝ_an`-Definable Families**: for every `ℝ_an`-definable
function `f : U ⊆ ℝ^{n+1} → ℝ`, there exists a single positive integer `P` (independent of the
parameter `x : Fin n → ℝ`) such that whenever `Fin.snoc x t ∈ U` for all small `t > 0`, the
slice `t ↦ f (Fin.snoc x t)` admits a convergent Puiseux expansion at `0⁺` of denominator `P`. -/
theorem exists_uniform_puiseux_denom_of_isDefinableFun_analytic {n : ℕ}
    {U : Set (Fin (n + 1) → ℝ)} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : analyticOMinimalStructure.IsDefinableFun U f) :
    ∃ P : ℕ, 0 < P ∧ ∀ x : Fin n → ℝ,
      (∀ᶠ t : ℝ in 𝓝[>] 0, Fin.snoc x t ∈ U) →
      IsPuiseuxWith P (fun t ↦ f (Fin.snoc x t)) := by
  have hS : analyticOMinimalStructure.IsDefinable
      {z : Fin ((n + 1) + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last (n + 1)) = f (Fin.init z)} := hf
  obtain ⟨P, hP_pos, hP⟩ := exists_uniform_puiseux_witness_of_isDefinable_analytic hS
  refine ⟨P, hP_pos, fun x hx ↦ ?_⟩
  let g : Fin (n + 1) → ℝ → ℝ := fun i t ↦ Fin.snoc (α := fun _ ↦ ℝ) x t i
  have hg : ∀ i, IsPuiseuxWith 1 (g i) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [g, Fin.snoc_last] using isPuiseuxWith_id one_pos
    · simpa only [g, Fin.snoc_castSucc] using isPuiseuxWith_const one_pos (x j)
  have hinit_append : ∀ (u : Fin (n + 1) → ℝ) (y : Fin 1 → ℝ),
      Fin.init (Fin.append u y) = u := fun u y ↦ funext fun i ↦ by
    have h : i.castSucc = Fin.castAdd 1 i := rfl
    simp only [Fin.init, h, Fin.append_left]
  have hlast_append : ∀ (u : Fin (n + 1) → ℝ) (y : Fin 1 → ℝ),
      Fin.append u y (Fin.last (n + 1)) = y 0 := fun u y ↦ by
    have h : Fin.last (n + 1) = Fin.natAdd (n + 1) (0 : Fin 1) := rfl
    rw [h, Fin.append_right]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : Fin 1 → ℝ,
      Fin.append (fun i ↦ g i t) y ∈
        {z : Fin ((n + 1) + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last (n + 1)) = f (Fin.init z)} :=
    hx.mono fun t ht ↦ ⟨fun _ ↦ f (Fin.snoc x t), by
      simp only [mem_ofPred_eq, hinit_append, hlast_append]
      exact ⟨ht, rfl⟩⟩
  obtain ⟨y, hy_puis, hy_ev⟩ := hP 1 one_pos hg hev
  have hy0 : IsPuiseuxWith P (y 0) := by simpa only [one_mul] using hy_puis 0
  refine hy0.congr (hy_ev.mono fun t ht ↦ ?_)
  have hEq := ht.2
  simp only [hinit_append, hlast_append] at hEq
  exact hEq

/-- Puiseux witness selection for definable sets of `ℝ_an`. -/
theorem exists_puiseux_witness_of_isDefinable_analytic {n m : ℕ}
    {S : Set (Fin (n + m) → ℝ)} (hS : analyticOMinimalStructure.IsDefinable S)
    {g : Fin n → ℝ → ℝ} (hg : ∀ i, IsPuiseuxAtZero (g i))
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : Fin m → ℝ, Fin.append (fun i ↦ g i t) y ∈ S) :
    ∃ y : Fin m → ℝ → ℝ, (∀ j, IsPuiseuxAtZero (y j)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, Fin.append (fun i ↦ g i t) (fun j ↦ y j t) ∈ S :=
  exists_puiseux_witness_of_isQFDefinableIn_anDiv hS hg hev

/-- Every function `f : ℝ → ℝ` definable on some interval `(0, a)` in `ℝ_an` has a convergent
Puiseux expansion at `0⁺`. -/
theorem isPuiseuxAtZero_of_isDefinableFun_analytic {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : analyticOMinimalStructure.IsDefinableFun
      {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < a} (fun x ↦ f (x 0))) :
    IsPuiseuxAtZero f := by
  have hS : analyticOMinimalStructure.IsDefinable
      {z : Fin (1 + 1) → ℝ | Fin.init z ∈ {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < a} ∧
        z (Fin.last 1) = f (Fin.init z 0)} := hf
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : Fin 1 → ℝ,
      Fin.append (fun _ : Fin 1 ↦ t) y ∈
        {z : Fin (1 + 1) → ℝ | Fin.init z ∈ {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < a} ∧
          z (Fin.last 1) = f (Fin.init z 0)} := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with t ht0 hta
    refine ⟨fun _ ↦ f t, ?_, ?_⟩
    · simp only [Fin.init]
      have h0 : (0 : Fin 1).castSucc = Fin.castAdd 1 (0 : Fin 1) := rfl
      rw [h0, Fin.append_left]
      exact ⟨ht0, hta⟩
    · have h0 : (0 : Fin 1).castSucc = Fin.castAdd 1 (0 : Fin 1) := rfl
      have h1 : Fin.last 1 = Fin.natAdd 1 (0 : Fin 1) := rfl
      simp only [Fin.init, h0, h1, Fin.append_left, Fin.append_right]
  obtain ⟨y, hy_puis, hy_ev⟩ := exists_puiseux_witness_of_isDefinable_analytic hS
    (g := fun _ t ↦ t) (fun _ ↦ isPuiseuxAtZero_id) hev
  refine isPuiseuxAtZero_congr ?_ (hy_puis 0)
  refine hy_ev.mono fun t ht ↦ ?_
  have h0 : (0 : Fin 1).castSucc = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h1 : Fin.last 1 = Fin.natAdd 1 (0 : Fin 1) := rfl
  have hEq := ht.2
  simp only [Fin.init, h0, h1, Fin.append_left, Fin.append_right] at hEq
  exact hEq

/-- Every eventually definable unary function `f` in `ℝ_an` satisfies
`IsPuiseuxAtZero (fun s ↦ f s⁻¹)`. -/
theorem isPuiseuxAtZero_comp_inv_of_isEventuallyDefinableFun_analytic {f : ℝ → ℝ}
    (hf : analyticOMinimalStructure.IsEventuallyDefinableFun f) :
    IsPuiseuxAtZero (fun s : ℝ ↦ f s⁻¹) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < M⁻¹}
  have hU : analyticOMinimalStructure.IsDefinable U :=
    (OMinimalStructure.IsDefinable.const_lt_coord _ 0 0).inter
      (OMinimalStructure.IsDefinable.coord_lt_const _ 0 M⁻¹)
  have hinv_fun : analyticOMinimalStructure.IsDefinableFun U (fun x ↦ (x 0)⁻¹) :=
    (OMinimalStructure.IsDefinableFun.proj hU 0).inv fun _ hx ↦ hx.1.ne'
  have hinv_map : analyticOMinimalStructure.IsDefinableMap U (fun x ↦ ![(x 0)⁻¹]) :=
    OMinimalStructure.isDefinableMap_iff.mpr ⟨hU, fun i ↦ by fin_cases i; exact hinv_fun⟩
  have hcomp : analyticOMinimalStructure.IsDefinableFun U (fun x ↦ f (x 0)⁻¹) :=
    (ha.comp_map hinv_map fun x hx ↦ by
      change a < (x 0)⁻¹
      exact haM.trans ((lt_inv_comm₀ hx.1 hM).mp hx.2)).congr fun _ _ ↦ rfl
  exact isPuiseuxAtZero_of_isDefinableFun_analytic (inv_pos.mpr hM) hcomp

/-- `ℝ_an` is polynomially bounded. -/
theorem isPolynomiallyBounded_analyticOMinimalStructure :
    analyticOMinimalStructure.IsPolynomiallyBounded := by
  intro f hf
  have hg : IsPuiseuxAtZero (fun s : ℝ ↦ f s⁻¹) :=
    isPuiseuxAtZero_comp_inv_of_isEventuallyDefinableFun_analytic hf
  by_cases h0 : (fun s : ℝ ↦ f s⁻¹) =ᶠ[𝓝[>] 0] 0
  · refine ⟨0, ?_⟩
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually h0] with t ht
    have hft : f t = 0 := by simpa only [inv_inv, Pi.zero_apply] using ht
    simp [hft]
  · obtain ⟨q, c, _, hlim⟩ := hg.tendsto_div_rpow h0
    have hlim_top : Tendsto (fun t : ℝ ↦ f t * t ^ (q : ℝ)) atTop (𝓝 c) := by
      have hcomp := hlim.comp tendsto_inv_atTop_nhdsGT_zero
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, inv_inv, Real.inv_rpow ht.le, div_inv_eq_mul]
    have habs_lim : Tendsto (fun t : ℝ ↦ |f t * t ^ (q : ℝ)|) atTop (𝓝 |c|) :=
      hlim_top.abs
    have hbdd : ∀ᶠ t : ℝ in atTop, |f t * t ^ (q : ℝ)| ≤ |c| + 1 :=
      (habs_lim.eventually (Iio_mem_nhds (lt_add_one |c|))).mono fun _ ht ↦ ht.le
    let N : ℕ := Nat.ceil (-(q : ℝ)) + 1
    have hqN : -(q : ℝ) + 1 ≤ (N : ℝ) := by
      have h1 : -(q : ℝ) ≤ (Nat.ceil (-(q : ℝ)) : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    refine ⟨N, ?_⟩
    filter_upwards [hbdd, eventually_ge_atTop (max (|c| + 1) 1)] with t ht_bd ht_big
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht_big
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hc_le : |c| + 1 ≤ t := le_trans (le_max_left _ _) ht_big
    have hft : |f t| = |f t * t ^ (q : ℝ)| * t ^ (-(q : ℝ)) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _), mul_assoc,
        ← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hft]
    calc |f t * t ^ (q : ℝ)| * t ^ (-(q : ℝ))
        ≤ (|c| + 1) * t ^ (-(q : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_bd (Real.rpow_pos_of_pos htpos _).le
      _ ≤ t * t ^ (-(q : ℝ)) :=
          mul_le_mul_of_nonneg_right hc_le (Real.rpow_pos_of_pos htpos _).le
      _ = t ^ (-(q : ℝ) + 1) := by
          rw [mul_comm, ← Real.rpow_add_one htpos.ne']
      _ ≤ t ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hqN
      _ = t ^ N := Real.rpow_natCast t N

/-- The definable exponents of `ℝ_an` are precisely the rational numbers `ℚ ⊆ ℝ`. -/
theorem definableExponents_analyticOMinimalStructure :
    analyticOMinimalStructure.definableExponents = Set.range (Rat.cast : ℚ → ℝ) := by
  refine Subset.antisymm (fun r hr ↦ ?_) (by
    rintro _ ⟨q, rfl⟩
    exact OMinimalStructure.ratCast_mem_definableExponents analyticOMinimalStructure q)
  have hg : IsPuiseuxAtZero (fun s : ℝ ↦ (s⁻¹) ^ r) :=
    isPuiseuxAtZero_comp_inv_of_isEventuallyDefinableFun_analytic
      (OMinimalStructure.mem_definableExponents_iff.mp hr)
  have hnz : ¬ (fun s : ℝ ↦ (s⁻¹) ^ r) =ᶠ[𝓝[>] 0] 0 := by
    intro h0
    obtain ⟨s, hs0, hseq⟩ := (Filter.Eventually.and (f := 𝓝[>] (0 : ℝ))
      self_mem_nhdsWithin h0).exists
    exact (Real.rpow_pos_of_pos (inv_pos.mpr hs0) r).ne' hseq
  obtain ⟨q, c, hc_ne, hlim⟩ := hg.tendsto_div_rpow hnz
  have hlim_pow : Tendsto (fun t : ℝ ↦ t ^ (r + (q : ℝ))) atTop (𝓝 c) := by
    have hcomp := hlim.comp tendsto_inv_atTop_nhdsGT_zero
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, inv_inv, Real.inv_rpow ht.le, div_inv_eq_mul,
      ← Real.rpow_add ht]
  have hrq : r + (q : ℝ) = 0 := by
    rcases lt_trichotomy (r + (q : ℝ)) 0 with hlt | heq | hgt
    · have h0 : Tendsto (fun t : ℝ ↦ t ^ (r + (q : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (neg_pos.mpr hlt)).congr fun t ↦ by rw [neg_neg]
      exact absurd (tendsto_nhds_unique hlim_pow h0) hc_ne
    · exact heq
    · have htop : Tendsto (fun t : ℝ ↦ t ^ (r + (q : ℝ))) atTop atTop :=
        tendsto_rpow_atTop hgt
      exact absurd (not_tendsto_nhds_of_tendsto_atTop htop c) (not_not.mpr hlim_pow)
  exact ⟨-q, by push_cast; linarith⟩

end Real
