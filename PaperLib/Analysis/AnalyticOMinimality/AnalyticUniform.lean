module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticSelect
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation

import PaperLib.Analysis.AnalyticOMinimality.AnalyticFamily
import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimal
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
import PaperLib.ModelTheory.OMinimality.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Puiseux, Polynomial Boundedness, and Vanishing-Order Bounds for `ℝ_{an, D}`

Establishes the uniform quantitative finiteness properties of `Real.anDivOMinimalStructure`
from the piecewise `L^*`-term representation (`AnalyticSelect.lean`):

- `FirstOrder.Language.exists_puiseux_denom_of_isTermFun_meromorphic`: every `L^*`-term
  function `τ : (Fin (k + 1) → ℝ) → ℝ` admits a parameter-independent Puiseux denominator `N ≥ 1`.
- `Real.isPolynomiallyBounded_anDivOMinimalStructure` and
  `Real.definableExponents_anDivOMinimalStructure`: `ℝ_{an, D}` is polynomially bounded with
  definable exponents equal to `ℚ`.
- `Real.exists_uniform_poly_bound_anDiv`: uniform polynomial growth exponent across any definable
  parameter family.
- `Real.exists_uniform_vanishing_order_anDiv`: uniform Łojasiewicz vanishing-order exponent at `0+`
  across any definable parameter family.
- `Real.exists_uniform_puiseux_analytic_anDiv`: uniform Puiseux denominator making every bounded
  parameter curve real-analytic at `0`.
-/

@[expose] public section

open Filter Topology

namespace FirstOrder.Language

/-! ### 1. Uniform Puiseux Denominators for `L^*`-Term Functions -/

/-- Every `Real.anDivRootFamily`-term function `τ : (Fin (k + 1) → ℝ) → ℝ` admits a uniform
denominator `N ≥ 1` (independent of `w : Fin k → ℝ` and `φ`) such that for every germ `φ`
meromorphic at `0+`, `u ↦ τ (Fin.snoc w (φ (u ^ N)))` is meromorphic at `0+`. -/
theorem exists_puiseux_denom_of_isTermFun_meromorphic {k : ℕ}
    {τ : (Fin (k + 1) → ℝ) → ℝ} (hτ : IsTermFun Real.anDivRootFamily τ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (w : Fin k → ℝ) (φ : ℝ → ℝ), Real.IsMeromorphicAtPosZero φ →
        Real.IsMeromorphicAtPosZero (fun u ↦ τ (Fin.snoc w (φ (u ^ N)))) := by
  induction hτ with
  | proj i =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact ⟨1, le_refl 1, fun w φ hφ ↦ by simpa only [pow_one, Fin.snoc_last] using hφ⟩
    · exact ⟨1, le_refl 1, fun w φ _ ↦ by
        simpa only [Fin.snoc_castSucc] using Real.IsMeromorphicAtPosZero.const (w j)⟩
  | const r =>
    exact ⟨1, le_refl 1, fun _ _ _ ↦ Real.IsMeromorphicAtPosZero.const r⟩
  | @add f g _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁, h₁⟩
    rcases ih₂ with ⟨N₂, hN₂, h₂⟩
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun w φ hφ ↦ ?_⟩
    have hm₁ : Real.IsMeromorphicAtPosZero (fun u ↦ f (Fin.snoc w (φ (u ^ (N₁ * N₂))))) := by
      have := h₁ w (fun v ↦ φ (v ^ N₂)) (hφ.comp_pow hN₂)
      simpa only [pow_mul] using this
    have hm₂ : Real.IsMeromorphicAtPosZero (fun u ↦ g (Fin.snoc w (φ (u ^ (N₁ * N₂))))) := by
      have := h₂ w (fun v ↦ φ (v ^ N₁)) (hφ.comp_pow hN₁)
      have hpow : ∀ u : ℝ, (u ^ N₂) ^ N₁ = u ^ (N₁ * N₂) := fun u ↦ by
        rw [← pow_mul, Nat.mul_comm]
      simpa only [hpow] using this
    exact hm₁.add hm₂
  | @mul f g _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁, h₁⟩
    rcases ih₂ with ⟨N₂, hN₂, h₂⟩
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun w φ hφ ↦ ?_⟩
    have hm₁ : Real.IsMeromorphicAtPosZero (fun u ↦ f (Fin.snoc w (φ (u ^ (N₁ * N₂))))) := by
      have := h₁ w (fun v ↦ φ (v ^ N₂)) (hφ.comp_pow hN₂)
      simpa only [pow_mul] using this
    have hm₂ : Real.IsMeromorphicAtPosZero (fun u ↦ g (Fin.snoc w (φ (u ^ (N₁ * N₂))))) := by
      have := h₂ w (fun v ↦ φ (v ^ N₁)) (hφ.comp_pow hN₁)
      have hpow : ∀ u : ℝ, (u ^ N₂) ^ N₁ = u ^ (N₁ * N₂) := fun u ↦ by
        rw [← pow_mul, Nat.mul_comm]
      simpa only [hpow] using this
    exact hm₁.mul hm₂
  | @apply m g hg args _ ih =>
    choose N hN_pos hN_mero using ih
    let N₀ : ℕ := ∏ j : Fin m, N j
    have hN₀_pos : 1 ≤ N₀ := Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hN_pos j)
    have harg_mero : ∀ (j : Fin m) (w : Fin k → ℝ) (φ : ℝ → ℝ),
        Real.IsMeromorphicAtPosZero φ →
        Real.IsMeromorphicAtPosZero (fun u ↦ args j (Fin.snoc w (φ (u ^ N₀)))) := by
      intro j w φ hφ
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ j)
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hq
        exact Nat.ne_of_gt hN₀_pos hq
      have hm := hN_mero j w (fun v ↦ φ (v ^ q)) (hφ.comp_pow hq_pos)
      have hpow : ∀ u : ℝ, (u ^ N j) ^ q = u ^ N₀ := fun u ↦ by rw [← pow_mul, ← hq]
      simpa only [hpow] using hm
    rcases hg with (hg_an | hg_div) | hg_inv
    · obtain ⟨h, hh_an, rfl⟩ := Real.mem_restrictedAnalyticFamily_iff.mp hg_an
      exact ⟨N₀, hN₀_pos, fun w φ hφ ↦
        Real.IsMeromorphicAtPosZero.comp_restrictedAnalytic hh_an
          (fun j ↦ harg_mero j w φ hφ)⟩
    · rcases m with _ | _ | _ | m
      · exact False.elim hg_div
      · exact False.elim hg_div
      · change g ∈ ({Real.wResDivFun} : Set _) at hg_div
        rcases Set.mem_singleton_iff.mp hg_div with rfl
        refine ⟨N₀, hN₀_pos, fun w φ hφ ↦ ?_⟩
        have hcomp := Real.IsMeromorphicAtPosZero.comp_restrictedDiv
          (harg_mero 0 w φ hφ) (harg_mero 1 w φ hφ)
        refine hcomp.congr (Filter.Eventually.of_forall fun u ↦ ?_)
        simp only [Real.wRestrDiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      · exact False.elim hg_div
    · rcases m with _ | _ | m
      · exact False.elim hg_inv
      · change g ∈ ({Real.wInvFun} : Set _) ∪
          {f | ∃ d : ℕ, 1 ≤ d ∧ f = Real.nthRootUnaryFun d} at hg_inv
        rcases hg_inv with hinv | ⟨d, hd, rfl⟩
        · rcases Set.mem_singleton_iff.mp hinv with rfl
          refine ⟨N₀, hN₀_pos, fun w φ hφ ↦ ?_⟩
          have hcomp := Real.IsMeromorphicAtPosZero.comp_invUnary (harg_mero 0 w φ hφ)
          refine hcomp.congr (Filter.Eventually.of_forall fun u ↦ ?_)
          simp only [Real.wInvFun_apply, Matrix.cons_val_zero]
          rfl
        · refine ⟨N₀ * d, Nat.mul_pos hN₀_pos hd, fun w φ hφ ↦ ?_⟩
          have hcomp := Real.IsMeromorphicAtPosZero.comp_nthRoot_pow (harg_mero 0 w φ hφ) hd
          refine hcomp.congr (Filter.Eventually.of_forall fun u ↦ ?_)
          have hpow : (u ^ d) ^ N₀ = u ^ (N₀ * d) := by rw [← pow_mul, Nat.mul_comm]
          simp only [Real.nthRootUnaryFun_apply, Matrix.cons_val_zero, hpow]
          rfl
      · exact False.elim hg_inv

/-- Specialization of `exists_puiseux_denom_of_isTermFun_meromorphic` at `0+` (`φ = id`). -/
theorem exists_puiseux_denom_of_isTermFun_atZero {k : ℕ}
    {τ : (Fin (k + 1) → ℝ) → ℝ} (hτ : IsTermFun Real.anDivRootFamily τ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ w : Fin k → ℝ, Real.IsMeromorphicAtPosZero (fun u ↦ τ (Fin.snoc w (u ^ N))) := by
  obtain ⟨N, hN, hm⟩ := exists_puiseux_denom_of_isTermFun_meromorphic hτ
  exact ⟨N, hN, fun w ↦ hm w id Real.IsMeromorphicAtPosZero.id⟩

/-- Specialization of `exists_puiseux_denom_of_isTermFun_meromorphic` at `+∞` (`φ = inv`). -/
theorem exists_puiseux_denom_of_isTermFun_atTop {k : ℕ}
    {τ : (Fin (k + 1) → ℝ) → ℝ} (hτ : IsTermFun Real.anDivRootFamily τ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ w : Fin k → ℝ, Real.IsMeromorphicAtPosZero (fun u ↦ τ (Fin.snoc w ((u ^ N)⁻¹))) := by
  obtain ⟨N, hN, hm⟩ := exists_puiseux_denom_of_isTermFun_meromorphic hτ
  exact ⟨N, hN, fun w ↦ hm w (fun u ↦ u⁻¹) Real.IsMeromorphicAtPosZero.inv_id⟩

end FirstOrder.Language

namespace Real

/-! ### 2. O-Minimal Dichotomy and Finite Pigeonhole at `+∞` and `0+` -/

private lemma eventually_mem_or_notMem_atTop_of_fupi {A : Set ℝ}
    (hA : A.IsFiniteUnionOfPointsAndIntervals) :
    (∀ᶠ t in atTop, t ∈ A) ∨ (∀ᶠ t in atTop, t ∉ A) := by
  obtain ⟨M, hM⟩ := hA.finite_frontier.bddAbove
  have hcov : Set.Ioi M ⊆ interior A ∪ interior Aᶜ := by
    intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hcl : x ∈ closure A := by
      rw [closure_eq_compl_interior_compl]
      exact hnot.2
    have hfr : x ∈ frontier A := ⟨hcl, hnot.1⟩
    exact not_lt.mpr (hM hfr) hx
  have hdisj : Disjoint (interior A) (interior Aᶜ) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ interior_subset h2 (interior_subset h1)
  rcases isPreconnected_Ioi.subset_or_subset isOpen_interior isOpen_interior hdisj hcov with
    hsub | hsub
  · left
    exact Filter.eventually_atTop.mpr ⟨M + 1, fun t ht ↦
      interior_subset (hsub (show M < t by linarith))⟩
  · right
    exact Filter.eventually_atTop.mpr ⟨M + 1, fun t ht ↦
      interior_subset (hsub (show M < t by linarith))⟩

private lemma eventually_mem_or_notMem_nhdsGT_zero_of_fupi {A : Set ℝ}
    (hA : A.IsFiniteUnionOfPointsAndIntervals) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ A) ∨ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∉ A) := by
  classical
  have hfin : (frontier A ∩ Set.Ioi (0 : ℝ)).Finite := hA.finite_frontier.inter_of_left _
  obtain ⟨δ, hδ, hno⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, x ∉ frontier A := by
    by_cases hne : (frontier A ∩ Set.Ioi (0 : ℝ)).Nonempty
    · have hne' : hfin.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, hfin.mem_toFinset.mpr hx⟩
      let δ := hfin.toFinset.min' hne'
      have hδ_mem : δ ∈ frontier A ∩ Set.Ioi (0 : ℝ) :=
        hfin.mem_toFinset.mp (Finset.min'_mem _ hne')
      refine ⟨δ, hδ_mem.2, fun x hx hfr ↦ ?_⟩
      have hle : δ ≤ x := Finset.min'_le _ x (hfin.mem_toFinset.mpr ⟨hfr, hx.1⟩)
      linarith [hx.2]
    · refine ⟨1, zero_lt_one, fun x hx hfr ↦ hne ⟨x, hfr, hx.1⟩⟩
  have hcov : Set.Ioo (0 : ℝ) δ ⊆ interior A ∪ interior Aᶜ := by
    intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hcl : x ∈ closure A := by
      rw [closure_eq_compl_interior_compl]
      exact hnot.2
    exact hno x hx ⟨hcl, hnot.1⟩
  have hdisj : Disjoint (interior A) (interior Aᶜ) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ interior_subset h2 (interior_subset h1)
  rcases isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hdisj hcov with
    hsub | hsub
  · left
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun x hx ↦ interior_subset (hsub hx)
  · right
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun x hx ↦ interior_subset (hsub hx)

private lemma exists_eventually_mem_atTop_of_fin_cover {R : ℕ} {S : Fin R → Set ℝ}
    (hS : ∀ r, (S r).IsFiniteUnionOfPointsAndIntervals)
    (hcov : ∀ᶠ t in atTop, ∃ r : Fin R, t ∈ S r) :
    ∃ r : Fin R, ∀ᶠ t in atTop, t ∈ S r := by
  by_contra hall
  have hnot : ∀ r : Fin R, ∀ᶠ t in atTop, t ∉ S r := fun r ↦
    (eventually_mem_or_notMem_atTop_of_fupi (hS r)).resolve_left fun hr ↦ hall ⟨r, hr⟩
  have hnone : ∀ᶠ t in atTop, ∀ r : Fin R, t ∉ S r := Filter.eventually_all.mpr hnot
  obtain ⟨t, ⟨r, hr⟩, htr⟩ := (hcov.and hnone).exists
  exact htr r hr

private lemma exists_eventually_mem_nhdsGT_zero_of_fin_cover {R : ℕ} {S : Fin R → Set ℝ}
    (hS : ∀ r, (S r).IsFiniteUnionOfPointsAndIntervals)
    (hcov : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ r : Fin R, ε ∈ S r) :
    ∃ r : Fin R, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ S r := by
  by_contra hall
  have hnot : ∀ r : Fin R, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∉ S r := fun r ↦
    (eventually_mem_or_notMem_nhdsGT_zero_of_fupi (hS r)).resolve_left fun hr ↦ hall ⟨r, hr⟩
  have hnone : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r : Fin R, ε ∉ S r := Filter.eventually_all.mpr hnot
  obtain ⟨ε, ⟨r, hr⟩, hεr⟩ := (hcov.and hnone).exists
  exact hεr r hr

/-! ### 3. Definability Helpers in `Real.anDivOMinimalStructure` -/

private lemma isDefinableFun_of_isTermFun_anDivRootFamily {n : ℕ} {τ : (Fin n → ℝ) → ℝ}
    (hτ : FirstOrder.Language.IsTermFun Real.anDivRootFamily τ) :
    Real.anDivOMinimalStructure.IsDefinableFun Set.univ τ := by
  rw [Real.OMinimalStructure.isDefinableFun_iff, Real.anDivOMinimalStructure_isDefinable_iff]
  have hdef := FirstOrder.Language.definable_graph_empty_of_isTermFun hτ
  have huniv : (Set.univ : Set ℝ).Definable (FirstOrder.Language.realExpansion Real.anDivRootFamily)
      {z : Fin (n + 1) → ℝ | z (Fin.last n) = τ (Fin.init z)} :=
    hdef.mono (Set.empty_subset _)
  convert huniv using 1
  ext z; simp

private lemma isDefinableMap_snoc_const (D : Real.OMinimalStructure) {k : ℕ} (w : Fin k → ℝ) :
    D.IsDefinableMap Set.univ (fun x : Fin 1 → ℝ ↦ Fin.snoc w (x 0)) := by
  refine ⟨Real.OMinimalStructure.IsDefinable.univ D 1, fun i ↦ ?_⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using
      Real.OMinimalStructure.IsDefinableFun.proj (Real.OMinimalStructure.IsDefinable.univ D 1) 0
  · simpa only [Fin.snoc_castSucc] using
      Real.OMinimalStructure.IsDefinableFun.const (Real.OMinimalStructure.IsDefinable.univ D 1)
        (w j)

private lemma isDefinable_snoc_const_preimage {D : Real.OMinimalStructure} {k : ℕ}
    {A : Set (Fin (k + 1) → ℝ)} (hA : D.IsDefinable A) (w : Fin k → ℝ) :
    D.IsDefinable {x : Fin 1 → ℝ | Fin.snoc w (x 0) ∈ A} := by
  let S : Set (Fin (1 + (k + 1)) → ℝ) :=
    {z | (fun i : Fin (k + 1) ↦ z (Fin.natAdd 1 i)) ∈ A} ∩
      {z | z (Fin.natAdd 1 (Fin.last k)) = z (Fin.castAdd (k + 1) 0)} ∩
      ⋂ j : Fin k, {z | z (Fin.natAdd 1 j.castSucc) = w j}
  have h1 : D.IsDefinable {z : Fin (1 + (k + 1)) → ℝ |
      (fun i : Fin (k + 1) ↦ z (Fin.natAdd 1 i)) ∈ A} := hA.preimage_coord (Fin.natAdd 1)
  have h2 : D.IsDefinable {z : Fin (1 + (k + 1)) → ℝ |
      z (Fin.natAdd 1 (Fin.last k)) = z (Fin.castAdd (k + 1) 0)} :=
    Real.OMinimalStructure.IsDefinable.eq_coord D _ _
  have h3 : D.IsDefinable (⋂ j : Fin k, {z : Fin (1 + (k + 1)) → ℝ |
      z (Fin.natAdd 1 j.castSucc) = w j}) := by
    have hfin : ∀ j : Fin k, D.IsDefinable {z : Fin (1 + (k + 1)) → ℝ |
        z (Fin.natAdd 1 j.castSucc) = w j} := fun j ↦
      (Real.OMinimalStructure.IsDefinable.poly_zero D
        (MvPolynomial.X (Fin.natAdd 1 j.castSucc) - MvPolynomial.C (w j))).of_eq
        (by ext z; simp [sub_eq_zero])
    induction k with
    | zero => exact (Real.OMinimalStructure.IsDefinable.univ D _).of_eq (by ext; simp)
    | succ k' _ =>
      -- Direct finite intersection via Finset induction on `Fin (k' + 1)`
      have hbi : ∀ (s : Finset (Fin (k' + 1))),
          D.IsDefinable (⋂ j ∈ s, {z : Fin (1 + (k' + 1 + 1)) → ℝ |
            z (Fin.natAdd 1 j.castSucc) = w j}) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => exact (Real.OMinimalStructure.IsDefinable.univ D _).of_eq (by ext; simp)
        | insert a s _ ihs =>
          exact ((hfin a).inter ihs).of_eq (by ext z; simp)
      exact (hbi Finset.univ).of_eq (by ext z; simp)
  refine ((h1.inter h2).inter h3).exists_append.of_eq (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Fin.append_right,
    Fin.append_left]
  refine ⟨fun ⟨y, ⟨hyA, hylast⟩, hyj⟩ ↦ ?_, fun hxA ↦
    ⟨Fin.snoc w (x 0), ⟨hxA, by simp⟩, fun j ↦ by simp⟩⟩
  have hyeq : y = Fin.snoc w (x 0) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hylast
    · simpa using hyj j
  rwa [← hyeq]

private lemma isDefinable_eqLocus_snoc {D : Real.OMinimalStructure} {k : ℕ}
    {U : Set (Fin (k + 1) → ℝ)} {f τ : (Fin (k + 1) → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hτ : D.IsDefinableFun Set.univ τ) (w : Fin k → ℝ) :
    D.IsDefinable {x : Fin 1 → ℝ | Fin.snoc w (x 0) ∈ U ∧
      f (Fin.snoc w (x 0)) = τ (Fin.snoc w (x 0))} := by
  let Uw : Set (Fin 1 → ℝ) := {x | Fin.snoc w (x 0) ∈ U}
  have hUw : D.IsDefinable Uw := isDefinable_snoc_const_preimage hf.definable_domain w
  have hm : D.IsDefinableMap Uw (fun x : Fin 1 → ℝ ↦ Fin.snoc w (x 0)) :=
    ⟨hUw, fun i ↦ ((isDefinableMap_snoc_const D w).2 i).mono hUw (Set.subset_univ _)⟩
  have hfw : D.IsDefinableFun Uw (fun x ↦ f (Fin.snoc w (x 0))) :=
    hf.comp_map hm (fun _ hx ↦ hx)
  have hτw : D.IsDefinableFun Uw (fun x ↦ τ (Fin.snoc w (x 0))) :=
    hτ.comp_map hm (fun _ _ ↦ trivial)
  refine ((hfw.sub hτw).inter
    (Real.OMinimalStructure.IsDefinable.poly_zero D
      (MvPolynomial.X (Fin.last 1)))).exists_snoc.of_eq (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
    MvPolynomial.eval_X]
  exact ⟨fun ⟨y, ⟨hxU, hy⟩, hy0⟩ ↦ ⟨hxU, sub_eq_zero.mp (hy.symm.trans hy0)⟩,
    fun ⟨hxU, heq⟩ ↦ ⟨0, ⟨hxU, by rw [heq, sub_self]⟩, rfl⟩⟩

/-! ### 4. Puiseux Asymptotics, Polynomial Boundedness, and Rational Exponents -/

private lemma tendsto_inv_pow_atTop {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun u : ℝ ↦ (u ^ N)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
  have hpow : Tendsto (fun u : ℝ ↦ u ^ N) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hu ↦ pow_pos hu N)
    have hcont : Continuous (fun u : ℝ ↦ u ^ N) := continuous_pow N
    simpa [zero_pow (by omega : N ≠ 0)] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_inv_nhdsGT_zero.comp hpow

private lemma tendsto_rpow_neg_inv_nhdsGT_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun t : ℝ ↦ t ^ (-(1 : ℝ) / (N : ℝ))) atTop (𝓝[>] (0 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := tendsto_rpow_neg_atTop (div_pos zero_lt_one hN_pos)
    simpa only [neg_div] using h
  · exact Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ Real.rpow_pos_of_pos (by linarith) _⟩

/-- **Uniform Puiseux Normal Form at `+∞`**: every definable parameter family
`f : (Fin (k + 1) → ℝ) → ℝ` in `Real.anDivOMinimalStructure` admits a parameter-independent
denominator `N ≥ 1` such that for every `w`, `t ↦ f (Fin.snoc w t)` either vanishes eventually
or is asymptotic to `c * t ^ (-m / N)` for some `m : ℤ` and `c ≠ 0`. -/
theorem exists_uniform_puiseux_atTop_anDiv {k : ℕ} {U : Set (Fin (k + 1) → ℝ)}
    {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : Real.anDivOMinimalStructure.IsDefinableFun U f) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ w : Fin k → ℝ, (∀ᶠ t in atTop, Fin.snoc w t ∈ U) →
        (∀ᶠ t in atTop, f (Fin.snoc w t) = 0) ∨
        ∃ (m : ℤ) (c : ℝ), c ≠ 0 ∧
          Tendsto (fun t : ℝ ↦ f (Fin.snoc w t) / t ^ (-(m : ℝ) / (N : ℝ))) atTop (𝓝 c) := by
  obtain ⟨R, τ, hτ_term, hτ_cov⟩ :=
    FirstOrder.Language.exists_fin_termFun_of_definableFun_anDiv hf
  choose Nr hNr_pos hNr_mero using fun r ↦
    FirstOrder.Language.exists_puiseux_denom_of_isTermFun_atTop (hτ_term r)
  let N : ℕ := ∏ r : Fin R, Nr r
  have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (Finset.prod_pos fun r _ ↦ hNr_pos r)
  have hN_mero : ∀ (r : Fin R) (w : Fin k → ℝ),
      Real.IsMeromorphicAtPosZero (fun u ↦ τ r (Fin.snoc w ((u ^ N)⁻¹))) := by
    intro r w
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem Nr (Finset.mem_univ r)
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hq
      exact Nat.ne_of_gt hN_pos hq
    have hm := (hNr_mero r w).comp_pow hq_pos
    have hpow : ∀ u : ℝ, (u ^ q) ^ Nr r = u ^ N := fun u ↦ by
      rw [← pow_mul, Nat.mul_comm, ← hq]
    simpa only [hpow] using hm
  refine ⟨N, hN_pos, fun w hwU ↦ ?_⟩
  let S : Fin R → Set ℝ := fun r ↦
    {t : ℝ | Fin.snoc w t ∈ U ∧ f (Fin.snoc w t) = τ r (Fin.snoc w t)}
  have hS_fupi : ∀ r, (S r).IsFiniteUnionOfPointsAndIntervals := fun r ↦ by
    have hdef := isDefinable_eqLocus_snoc hf
      (isDefinableFun_of_isTermFun_anDivRootFamily (hτ_term r)) w
    convert hdef.isFiniteUnionOfPointsAndIntervals_fin_one using 1
    ext t; simp [S]
  have hcov : ∀ᶠ t in atTop, ∃ r : Fin R, t ∈ S r := by
    filter_upwards [hwU] with t ht
    obtain ⟨r, hr⟩ := hτ_cov (Fin.snoc w t) ht
    exact ⟨r, ht, hr⟩
  obtain ⟨r, hr_ev⟩ := exists_eventually_mem_atTop_of_fin_cover hS_fupi hcov
  have hfw_eq : ∀ᶠ t in atTop, f (Fin.snoc w t) = τ r (Fin.snoc w t) :=
    hr_ev.mono fun _ h ↦ h.2
  have hmero : Real.IsMeromorphicAtPosZero (fun u ↦ f (Fin.snoc w ((u ^ N)⁻¹))) :=
    (hN_mero r w).congr (((tendsto_inv_pow_atTop hN_pos).eventually hfw_eq).mono fun _ h ↦ h.symm)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hback : ∀ t : ℝ, 0 < t → ((t ^ (-(1 : ℝ) / (N : ℝ))) ^ N)⁻¹ = t := fun t ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, neg_div, neg_mul,
      one_div_mul_cancel hN_real_pos.ne', Real.rpow_neg_one, inv_inv]
  rcases hmero.exists_zpow_mul_analyticAt with h0 | ⟨m, h, hh_an, hh0, hfeq⟩
  · left
    have hev := (tendsto_rpow_neg_inv_nhdsGT_zero hN_pos).eventually h0
    filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with t ht0 htpos
    simpa only [hback t htpos] using ht0
  · right
    refine ⟨m, h 0, hh0, ?_⟩
    have htend_h : Tendsto (fun t : ℝ ↦ h (t ^ (-(1 : ℝ) / (N : ℝ)))) atTop (𝓝 (h 0)) :=
      (hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp
        (tendsto_rpow_neg_inv_nhdsGT_zero hN_pos)
    refine htend_h.congr' ?_
    have hev := (tendsto_rpow_neg_inv_nhdsGT_zero hN_pos).eventually hfeq
    filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with t hteq htpos
    have hpow_m : (t ^ (-(1 : ℝ) / (N : ℝ))) ^ m = t ^ (-(m : ℝ) / (N : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul htpos.le]
      congr 1; ring
    rw [hback t htpos, hpow_m] at hteq
    rw [hteq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos htpos _).ne']

/-- `Real.anDivOMinimalStructure` is polynomially bounded. -/
theorem isPolynomiallyBounded_anDivOMinimalStructure :
    Real.anDivOMinimalStructure.IsPolynomiallyBounded := by
  intro f ⟨a, ha⟩
  have ha' : Real.anDivOMinimalStructure.IsDefinableFun
      {z : Fin (0 + 1) → ℝ | a < z 0} (fun z ↦ f (z 0)) := ha
  obtain ⟨N, hN, hpuiseux⟩ := exists_uniform_puiseux_atTop_anDiv ha'
  have hwU : ∀ᶠ t in atTop, Fin.snoc (Fin.elim0 : Fin 0 → ℝ) t ∈ {z : Fin 1 → ℝ | a < z 0} := by
    filter_upwards [Filter.eventually_gt_atTop a] with t ht
    simpa only [Set.mem_ofPred_eq, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] using ht
  have hsnoc0 : ∀ t : ℝ, Fin.snoc (α := fun _ ↦ ℝ) (Fin.elim0 : Fin 0 → ℝ) t 0 = t := fun t ↦ by
    change Fin.snoc (α := fun _ ↦ ℝ) (Fin.elim0 : Fin 0 → ℝ) t (Fin.last 0) = t
    exact Fin.snoc_last (α := fun _ ↦ ℝ) t (fun i ↦ Fin.elim0 i)
  rcases hpuiseux Fin.elim0 hwU with h0 | ⟨m, c, _, hlim⟩
  · refine ⟨0, ?_⟩
    filter_upwards [h0] with t ht
    rw [hsnoc0 t] at ht
    simp [ht]
  · obtain ⟨M, hM⟩ := exists_nat_gt (-(m : ℝ) / (N : ℝ) + 1)
    refine ⟨M, ?_⟩
    have hlim' : Tendsto (fun t : ℝ ↦ f t / t ^ (-(m : ℝ) / (N : ℝ))) atTop (𝓝 c) := by
      simpa only [hsnoc0] using hlim
    have hbdd : ∀ᶠ t in atTop, |f t / t ^ (-(m : ℝ) / (N : ℝ))| ≤ |c| + 1 := by
      have hball : ∀ᶠ t in atTop, |f t / t ^ (-(m : ℝ) / (N : ℝ)) - c| < 1 :=
        (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim' 1 zero_lt_one)).mono
          fun t ht ↦ by simpa [Real.dist_eq] using ht
      filter_upwards [hball] with t ht
      have htri := abs_sub_abs_le_abs_sub (f t / t ^ (-(m : ℝ) / (N : ℝ))) c
      linarith
    filter_upwards [hbdd, Filter.eventually_ge_atTop (max (|c| + 1) 1)] with t ht htlarge
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) htlarge
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have htc : |c| + 1 ≤ t := le_trans (le_max_left _ _) htlarge
    have hrpow_pos : 0 < t ^ (-(m : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos htpos _
    rw [abs_div, abs_of_pos hrpow_pos, div_le_iff₀ hrpow_pos] at ht
    have hpow_le : t ^ (-(m : ℝ) / (N : ℝ) + 1) ≤ t ^ (M : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 hM.le
    rw [Real.rpow_natCast] at hpow_le
    calc |f t| ≤ (|c| + 1) * t ^ (-(m : ℝ) / (N : ℝ)) := ht
      _ ≤ t * t ^ (-(m : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_right htc hrpow_pos.le
      _ = t ^ (-(m : ℝ) / (N : ℝ) + 1) := by
          rw [Real.rpow_add htpos, Real.rpow_one, mul_comm]
      _ ≤ t ^ M := hpow_le

/-- The definable exponents of `Real.anDivOMinimalStructure` are precisely the rational numbers. -/
theorem definableExponents_anDivOMinimalStructure :
    Real.anDivOMinimalStructure.definableExponents = Set.range (Rat.cast : ℚ → ℝ) := by
  ext α
  refine ⟨fun hα ↦ ?_, ?_⟩
  · rcases hα with ⟨a, ha⟩
    obtain ⟨N, hN, hpuiseux⟩ := exists_uniform_puiseux_atTop_anDiv
      (k := 0) (U := {z : Fin 1 → ℝ | a < z 0}) (f := fun z ↦ (z 0) ^ α) ha
    have hwU : ∀ᶠ t in atTop, Fin.snoc (Fin.elim0 : Fin 0 → ℝ) t ∈ {z : Fin 1 → ℝ | a < z 0} := by
      filter_upwards [Filter.eventually_gt_atTop a] with t ht
      simpa only [Set.mem_ofPred_eq, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] using ht
    have hsnoc0 : ∀ t : ℝ, Fin.snoc (α := fun _ ↦ ℝ) (Fin.elim0 : Fin 0 → ℝ) t 0 = t := fun t ↦ by
      change Fin.snoc (α := fun _ ↦ ℝ) (Fin.elim0 : Fin 0 → ℝ) t (Fin.last 0) = t
      exact Fin.snoc_last (α := fun _ ↦ ℝ) t (fun i ↦ Fin.elim0 i)
    rcases hpuiseux Fin.elim0 hwU with h0 | ⟨m, c, hc, hlim⟩
    · exfalso
      obtain ⟨t, ht0, htpos⟩ := (h0.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
      rw [hsnoc0 t] at ht0
      exact (Real.rpow_pos_of_pos htpos α).ne' ht0
    · let q : ℚ := (-m : ℚ) / (N : ℚ)
      have hq : (q : ℝ) = -(m : ℝ) / (N : ℝ) := by push_cast [q]; rfl
      refine ⟨q, ?_⟩
      rw [hq]
      have hlim0 : Tendsto (fun t : ℝ ↦ t ^ α / t ^ (-(m : ℝ) / (N : ℝ))) atTop (𝓝 c) := by
        simpa only [hsnoc0] using hlim
      have hlim' : Tendsto (fun t : ℝ ↦ t ^ (α - -(m : ℝ) / (N : ℝ))) atTop (𝓝 c) := by
        refine hlim0.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.rpow_sub ht]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < α - -(m : ℝ) / (N : ℝ) := sub_pos.mpr hlt
        have hinf : Tendsto (fun t : ℝ ↦ t ^ (α - -(m : ℝ) / (N : ℝ))) atTop atTop :=
          tendsto_rpow_atTop hpos
        exact not_tendsto_nhds_of_tendsto_atTop hinf c hlim'
      · have hneg : 0 < -(α - -(m : ℝ) / (N : ℝ)) := by linarith
        have hzero : Tendsto (fun t : ℝ ↦ t ^ (α - -(m : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
          have := tendsto_rpow_neg_atTop hneg
          simpa only [neg_neg] using this
        exact hc (tendsto_nhds_unique hlim' hzero)
  · rintro ⟨q, rfl⟩
    exact Real.OMinimalStructure.ratCast_mem_definableExponents _ q

/-! ### 5. Uniform Polynomial Growth, Vanishing-Order, and Puiseux Analyticity -/

private lemma isDefinable_doublingRatioLimit {D : Real.OMinimalStructure} {k : ℕ}
    {U : Set (Fin (k + 1) → ℝ)} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) :
    D.IsDefinable {z : Fin 1 → ℝ | ∃ w : Fin k → ℝ,
      (∃ M : ℝ, ∀ t : ℝ, M < t → Fin.snoc w t ∈ U ∧ f (Fin.snoc w t) ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : ℝ, M < t →
        Fin.snoc w t ∈ U ∧ Fin.snoc w (2 * t) ∈ U ∧
        |f (Fin.snoc w (2 * t)) - z 0 * f (Fin.snoc w t)| ≤ ε * |f (Fin.snoc w t)|} := by
  -- Variables for the first conjunct: `(lam, w, M, t)` in `Fin (1 + k + 1 + 1) → ℝ`
  -- Variables for the second conjunct: `(lam, w, ε, M, t)` in `Fin (1 + k + 1 + 1 + 1) → ℝ`
  let D1 : ℕ := 1 + k
  -- Helper: `U` and `f` lifted to `(lam, w, M, t)`
  have hU_def : D.IsDefinable U := hf.definable_domain
  let idxWT1 : Fin (k + 1) → Fin (D1 + 1 + 1) :=
    Fin.lastCases (Fin.last (D1 + 1)) fun j ↦ (Fin.castSucc (Fin.castSucc (Fin.natAdd 1 j)))
  have hUnz1 : D.IsDefinable {v : Fin (D1 + 1 + 1) → ℝ |
      v ∘ idxWT1 ∈ U ∧ f (v ∘ idxWT1) ≠ 0} := by
    let V1 := {v : Fin (D1 + 1 + 1) → ℝ | v ∘ idxWT1 ∈ U}
    have hV1 : D.IsDefinable V1 := hU_def.preimage_coord idxWT1
    have hmap1 : D.IsDefinableMap V1 (fun v ↦ v ∘ idxWT1) :=
      ⟨hV1, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hV1 (idxWT1 i)⟩
    have hf1 : D.IsDefinableFun V1 (fun v ↦ f (v ∘ idxWT1)) :=
      hf.comp_map hmap1 (fun _ hv ↦ hv)
    have hzero : D.IsDefinable {v : Fin (D1 + 1 + 1) → ℝ | v ∈ V1 ∧ f (v ∘ idxWT1) = 0} :=
      (hf1.inter (Real.OMinimalStructure.IsDefinable.poly_zero D
        (MvPolynomial.X (Fin.last _)))).exists_snoc.of_eq (Set.ext fun v ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
            MvPolynomial.eval_X]
          exact ⟨fun ⟨y, ⟨hv, hy⟩, hy0⟩ ↦ ⟨hv, hy.symm.trans hy0⟩,
            fun ⟨hv, h0⟩ ↦ ⟨0, ⟨hv, h0.symm⟩, rfl⟩⟩)
    exact (hV1.sdiff hzero).of_eq (by
      ext v; simp only [V1, Set.mem_sdiff, Set.mem_ofPred_eq, not_and]; tauto)
  have hCond1 : D.IsDefinable {u : Fin D1 → ℝ |
      ∃ M : ℝ, ∀ t : ℝ, M < t →
        Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) t ∈ U ∧
        f (Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) t) ≠ 0} := by
    have hlt : D.IsDefinable {v : Fin (D1 + 1 + 1) → ℝ |
        v (Fin.castSucc (Fin.last D1)) < v (Fin.last (D1 + 1))} :=
      Real.OMinimalStructure.IsDefinable.lt_coord D _ _
    refine ((hlt.compl.union hUnz1).forall_snoc.exists_snoc).of_eq (Set.ext fun u ↦ ?_)
    have hcomp : ∀ (M t : ℝ),
        Fin.snoc (Fin.snoc u M) t ∘ idxWT1 = Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) t := by
      intro M t; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [idxWT1]
      · dsimp only [Function.comp_apply, idxWT1]
        rw [Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, not_lt, hcomp,
      Fin.snoc_castSucc, Fin.snoc_last, or_iff_not_imp_left, not_le]
  -- Second conjunct on `u : Fin D1 → ℝ` (encoding `(lam, w)`):
  let D2 : ℕ := D1 + 1 + 1 + 1
  let idxLam : Fin D2 := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castAdd k 0)))
  let idxEps : Fin D2 := Fin.castSucc (Fin.castSucc (Fin.last D1))
  let idxM : Fin D2 := Fin.castSucc (Fin.last (D1 + 1))
  let idxT : Fin D2 := Fin.last (D1 + 1 + 1)
  let idxW : Fin k → Fin D2 := fun j ↦
    Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.natAdd 1 j)))
  let idxWT2 : Fin (k + 1) → Fin D2 := Fin.lastCases idxT idxW
  have hV2 : D.IsDefinable {v : Fin D2 → ℝ | v ∘ idxWT2 ∈ U} := hU_def.preimage_coord idxWT2
  have h2t_map : D.IsDefinableMap (Set.univ : Set (Fin D2 → ℝ))
      (fun v ↦ Fin.snoc (fun j : Fin k ↦ v (idxW j)) (2 * v idxT)) := by
    refine ⟨Real.OMinimalStructure.IsDefinable.univ D D2, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using
        (Real.OMinimalStructure.IsDefinableFun.const
          (Real.OMinimalStructure.IsDefinable.univ D D2) 2).mul
          (Real.OMinimalStructure.IsDefinableFun.proj
            (Real.OMinimalStructure.IsDefinable.univ D D2) idxT)
    · simpa only [Fin.snoc_castSucc] using
        Real.OMinimalStructure.IsDefinableFun.proj
          (Real.OMinimalStructure.IsDefinable.univ D D2) (idxW j)
  -- Pull back `U` along the definable map `v ↦ Fin.snoc w (2 * t)`.
  have hV2_double : D.IsDefinable {v : Fin D2 → ℝ |
      Fin.snoc (fun j : Fin k ↦ v (idxW j)) (2 * v idxT) ∈ U} := by
    have hchar : D.IsDefinableFun U (fun _ ↦ (0 : ℝ)) :=
      Real.OMinimalStructure.IsDefinableFun.const hU_def 0
    -- Use `(v, y)` with `y = Fin.snoc w (2 * t) ∈ U`:
    let S2 : Set (Fin (D2 + (k + 1)) → ℝ) :=
      {z | (fun i : Fin (k + 1) ↦ z (Fin.natAdd D2 i)) ∈ U} ∩
        {z | z (Fin.natAdd D2 (Fin.last k)) = 2 * z (Fin.castAdd (k + 1) idxT)} ∩
        ⋂ j : Fin k, {z | z (Fin.natAdd D2 j.castSucc) = z (Fin.castAdd (k + 1) (idxW j))}
    have hS2_1 : D.IsDefinable {z : Fin (D2 + (k + 1)) → ℝ |
        (fun i : Fin (k + 1) ↦ z (Fin.natAdd D2 i)) ∈ U} := hU_def.preimage_coord (Fin.natAdd D2)
    have hS2_2 : D.IsDefinable {z : Fin (D2 + (k + 1)) → ℝ |
        z (Fin.natAdd D2 (Fin.last k)) = 2 * z (Fin.castAdd (k + 1) idxT)} :=
      (Real.OMinimalStructure.IsDefinable.poly_zero D
        (MvPolynomial.X (Fin.natAdd D2 (Fin.last k)) -
          MvPolynomial.C 2 * MvPolynomial.X (Fin.castAdd (k + 1) idxT))).of_eq
        (by ext z; simp [sub_eq_zero])
    have hS2_3 : D.IsDefinable (⋂ j : Fin k, {z : Fin (D2 + (k + 1)) → ℝ |
        z (Fin.natAdd D2 j.castSucc) = z (Fin.castAdd (k + 1) (idxW j))}) := by
      have hfin : ∀ j : Fin k, D.IsDefinable {z : Fin (D2 + (k + 1)) → ℝ |
          z (Fin.natAdd D2 j.castSucc) = z (Fin.castAdd (k + 1) (idxW j))} := fun j ↦
        Real.OMinimalStructure.IsDefinable.eq_coord D _ _
      have hbi : ∀ (s : Finset (Fin k)),
          D.IsDefinable (⋂ j ∈ s, {z : Fin (D2 + (k + 1)) → ℝ |
            z (Fin.natAdd D2 j.castSucc) = z (Fin.castAdd (k + 1) (idxW j))}) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => exact (Real.OMinimalStructure.IsDefinable.univ D _).of_eq (by ext; simp)
        | insert a s _ ihs => exact ((hfin a).inter ihs).of_eq (by ext z; simp)
      exact (hbi Finset.univ).of_eq (by ext z; simp)
    refine ((hS2_1.inter hS2_2).inter hS2_3).exists_append.of_eq (Set.ext fun v ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Fin.append_right,
      Fin.append_left]
    refine ⟨fun ⟨y, ⟨hyU, hylast⟩, hyj⟩ ↦ ?_, fun hvU ↦
      ⟨Fin.snoc (fun j ↦ v (idxW j)) (2 * v idxT), ⟨hvU, by simp⟩, fun j ↦ by simp⟩⟩
    have hyeq : y = Fin.snoc (fun j ↦ v (idxW j)) (2 * v idxT) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hylast
      · simpa using hyj j
    rwa [← hyeq]
  let Vboth := {v : Fin D2 → ℝ | v ∘ idxWT2 ∈ U} ∩
    {v : Fin D2 → ℝ | Fin.snoc (fun j : Fin k ↦ v (idxW j)) (2 * v idxT) ∈ U}
  have hVboth : D.IsDefinable Vboth := hV2.inter hV2_double
  have hf_t : D.IsDefinableFun Vboth (fun v ↦ f (v ∘ idxWT2)) :=
    hf.comp_map ⟨hVboth, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hVboth (idxWT2 i)⟩
      (fun _ hv ↦ hv.1)
  have hf_2t : D.IsDefinableFun Vboth
      (fun v ↦ f (Fin.snoc (fun j : Fin k ↦ v (idxW j)) (2 * v idxT))) :=
    hf.comp_map ⟨hVboth, fun i ↦ ((h2t_map.2 i).mono hVboth (Set.subset_univ _))⟩
      (fun _ hv ↦ hv.2)
  have hlam_fun : D.IsDefinableFun Vboth (fun v ↦ v idxLam) :=
    Real.OMinimalStructure.IsDefinableFun.proj hVboth idxLam
  have heps_fun : D.IsDefinableFun Vboth (fun v ↦ v idxEps) :=
    Real.OMinimalStructure.IsDefinableFun.proj hVboth idxEps
  have hdiff_fun : D.IsDefinableFun Vboth
      (fun v ↦ |f (Fin.snoc (fun j : Fin k ↦ v (idxW j)) (2 * v idxT)) -
          v idxLam * f (v ∘ idxWT2)| - v idxEps * |f (v ∘ idxWT2)|) :=
    ((hf_2t.sub (hlam_fun.mul hf_t)).abs).sub (heps_fun.mul hf_t.abs)
  have hineq2 : D.IsDefinable {v : Fin D2 → ℝ | v ∈ Vboth ∧
      |f (Fin.snoc (fun j : Fin k ↦ v (idxW j)) (2 * v idxT)) -
        v idxLam * f (v ∘ idxWT2)| ≤ v idxEps * |f (v ∘ idxWT2)|} := by
    refine (hdiff_fun.inter
      (Real.OMinimalStructure.IsDefinable.coord_le_const D (Fin.last D2) 0)).exists_snoc.of_eq
      (Set.ext fun v ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last]
    refine ⟨fun ⟨y, ⟨hv, hy⟩, hy0⟩ ↦ ⟨hv, sub_nonpos.mp (hy ▸ hy0)⟩,
      fun ⟨hv, hle⟩ ↦ ⟨_, ⟨hv, rfl⟩, sub_nonpos.mpr hle⟩⟩
  have hCond2 : D.IsDefinable {u : Fin D1 → ℝ |
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : ℝ, M < t →
        Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) t ∈ U ∧
        Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) (2 * t) ∈ U ∧
        |f (Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) (2 * t)) -
          u (Fin.castAdd k 0) * f (Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) t)| ≤
        ε * |f (Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) t)|} := by
    have hltM : D.IsDefinable {v : Fin D2 → ℝ | v idxM < v idxT} :=
      Real.OMinimalStructure.IsDefinable.lt_coord D idxM idxT
    have hposEps : D.IsDefinable {v : Fin (D1 + 1) → ℝ | 0 < v (Fin.last D1)} :=
      Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last D1)
    have hinner := ((hltM.compl.union hineq2).forall_snoc).exists_snoc
    refine ((hposEps.compl.union hinner).forall_snoc).of_eq (Set.ext fun u ↦ ?_)
    have hsnoc_idxW : ∀ (ε M t : ℝ) (j : Fin k),
        Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) u ε) M) t (idxW j) = u (Fin.natAdd 1 j) := by
      intro ε M t j
      dsimp only [idxW]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hsnoc_wt2 : ∀ (ε M t : ℝ),
        Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) u ε) M) t ∘ idxWT2 =
          Fin.snoc (fun j : Fin k ↦ u (Fin.natAdd 1 j)) t := by
      intro ε M t; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [idxWT2, idxT]
      · dsimp only [Function.comp_apply, idxWT2]
        rw [Fin.lastCases_castSucc, hsnoc_idxW, Fin.snoc_castSucc]
    have hsnoc_lam : ∀ (ε M t : ℝ),
        Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) u ε) M) t idxLam = u (Fin.castAdd k 0) := by
      intro ε M t
      dsimp only [idxLam]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hsnoc_eps : ∀ (ε M t : ℝ),
        Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) u ε) M) t idxEps = ε := by
      intro ε M t
      dsimp only [idxEps]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hsnoc_M : ∀ (ε M t : ℝ),
        Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) u ε) M) t idxM = M := by
      intro ε M t
      dsimp only [idxM]
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    have hsnoc_T : ∀ (ε M t : ℝ),
        Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) u ε) M) t idxT = t := by
      intro ε M t
      dsimp only [idxT]
      rw [Fin.snoc_last]
    simp only [D1, D2, Set.mem_ofPred, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
      Vboth, Fin.snoc_last, or_iff_not_imp_left, not_not, and_assoc]
    refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ exists_congr fun M ↦
      forall_congr' fun t ↦ ?_
    simp only [hsnoc_M, hsnoc_T, hsnoc_wt2, hsnoc_idxW, hsnoc_lam, hsnoc_eps]
  refine (hCond1.inter hCond2).exists_append.of_eq (Set.ext fun z ↦ ?_)
  simp only [D1, Set.mem_ofPred, Set.mem_inter_iff]
  refine exists_congr fun w ↦ ?_
  have h1 : Fin.append z w (Fin.castAdd k 0) = z 0 := Fin.append_left z w 0
  have h2 : (fun j : Fin k ↦ Fin.append z w (Fin.natAdd 1 j)) = w :=
    funext fun j ↦ Fin.append_right z w j
  rw [h1, h2]

/-- **Uniform Polynomial Growth Bound for `ℝ_{an, D}`**: for every definable family
`f : (Fin (k + 1) → ℝ) → ℝ` in `Real.anDivOMinimalStructure`, there exists a single exponent
`E : ℕ` independent of the parameter `w : Fin k → ℝ` such that `|f (w, t)| ≤ t ^ E` eventually. -/
theorem exists_uniform_poly_bound_anDiv {k : ℕ} {U : Set (Fin (k + 1) → ℝ)}
    {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : Real.anDivOMinimalStructure.IsDefinableFun U f) :
    ∃ E : ℕ, ∀ w : Fin k → ℝ, (∀ᶠ t in atTop, Fin.snoc w t ∈ U) →
      ∀ᶠ t in atTop, |f (Fin.snoc w t)| ≤ t ^ E := by
  let Λ : Set ℝ := {lam : ℝ | ∃ w : Fin k → ℝ,
    (∃ M : ℝ, ∀ t : ℝ, M < t → Fin.snoc w t ∈ U ∧ f (Fin.snoc w t) ≠ 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : ℝ, M < t →
      Fin.snoc w t ∈ U ∧ Fin.snoc w (2 * t) ∈ U ∧
      |f (Fin.snoc w (2 * t)) - lam * f (Fin.snoc w t)| ≤ ε * |f (Fin.snoc w t)|}
  have hΛ_fupi : Λ.IsFiniteUnionOfPointsAndIntervals := by
    have hdef := isDefinable_doublingRatioLimit hf
    convert hdef.isFiniteUnionOfPointsAndIntervals_fin_one using 1
    ext lam; simp [Λ]
  obtain ⟨N, hN, hpuiseux⟩ := exists_uniform_puiseux_atTop_anDiv hf
  have hΛ_sub : Λ ⊆ Set.range (fun q : ℚ ↦ (2 : ℝ) ^ (q : ℝ)) := by
    rintro lam ⟨w, ⟨M₀, hM₀⟩, hlim⟩
    have hwU : ∀ᶠ t in atTop, Fin.snoc w t ∈ U :=
      Filter.eventually_atTop.mpr ⟨M₀ + 1, fun t ht ↦ (hM₀ t (by linarith)).1⟩
    have hwnz : ∀ᶠ t in atTop, f (Fin.snoc w t) ≠ 0 :=
      Filter.eventually_atTop.mpr ⟨M₀ + 1, fun t ht ↦ (hM₀ t (by linarith)).2⟩
    rcases hpuiseux w hwU with h0 | ⟨m, c, hc, hcp⟩
    · exfalso
      obtain ⟨t, ht0, htnz⟩ := (h0.and hwnz).exists
      exact htnz ht0
    · let q : ℚ := (-m : ℚ) / (N : ℚ)
      have hq : (q : ℝ) = -(m : ℝ) / (N : ℝ) := by push_cast [q]; rfl
      refine ⟨q, ?_⟩
      -- Show `f(w, 2t) / f(w, t) → lam` AND `→ 2^q`.
      have htend_lam : Tendsto (fun t : ℝ ↦ f (Fin.snoc w (2 * t)) / f (Fin.snoc w t))
          atTop (𝓝 lam) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M₁, hM₁⟩ := hlim (ε / 2) (half_pos hε)
        refine ⟨max M₀ M₁ + 1, fun t ht ↦ ?_⟩
        have ht0 : M₀ < t := by linarith [le_max_left M₀ M₁]
        have ht1 : M₁ < t := by linarith [le_max_right M₀ M₁]
        have hnz : f (Fin.snoc w t) ≠ 0 := (hM₀ t ht0).2
        have hbd := (hM₁ t ht1).2.2
        rw [Real.dist_eq, show f (Fin.snoc w (2 * t)) / f (Fin.snoc w t) - lam =
          (f (Fin.snoc w (2 * t)) - lam * f (Fin.snoc w t)) / f (Fin.snoc w t) by
            field_simp [hnz]]
        rw [abs_div, div_lt_iff₀ (abs_pos.mpr hnz)]
        have habs_pos : 0 < |f (Fin.snoc w t)| := abs_pos.mpr hnz
        nlinarith
      have h2t : Tendsto (fun t : ℝ ↦ (2 : ℝ) * t) atTop atTop :=
        Tendsto.const_mul_atTop zero_lt_two tendsto_id
      have hcp2 : Tendsto
          (fun t : ℝ ↦ f (Fin.snoc w (2 * t)) / (2 * t) ^ (-(m : ℝ) / (N : ℝ))) atTop (𝓝 c) :=
        hcp.comp h2t
      have htend_2q : Tendsto (fun t : ℝ ↦ f (Fin.snoc w (2 * t)) / f (Fin.snoc w t))
          atTop (𝓝 ((2 : ℝ) ^ (q : ℝ))) := by
        have hquot : Tendsto (fun t : ℝ ↦
            ((f (Fin.snoc w (2 * t)) / (2 * t) ^ (-(m : ℝ) / (N : ℝ))) /
              (f (Fin.snoc w t) / t ^ (-(m : ℝ) / (N : ℝ)))) * (2 : ℝ) ^ (q : ℝ))
            atTop (𝓝 ((c / c) * (2 : ℝ) ^ (q : ℝ))) :=
          (hcp2.div hcp hc).mul_const _
        rw [div_self hc, one_mul] at hquot
        refine hquot.congr' ?_
        filter_upwards [hwnz, Filter.eventually_gt_atTop (0 : ℝ)] with t hnz htpos
        rw [hq, Real.mul_rpow zero_le_two htpos.le]
        have h2p : (2 : ℝ) ^ (-(m : ℝ) / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        have htp : t ^ (-(m : ℝ) / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
        field_simp [hnz, h2p, htp]
      exact tendsto_nhds_unique htend_2q htend_lam
  have hΛ_count : Λ.Countable := (Set.countable_range _).mono hΛ_sub
  have hΛ_fin : Λ.Finite := by
    by_contra hinf
    obtain ⟨u, v, huv, hsub⟩ := hΛ_fupi.infinite_iff_exists_Ioo_subset.mp hinf
    have hcnt : (Set.Ioo u v).Countable := hΛ_count.mono hsub
    have hle : Cardinal.mk (Set.Ioo u v) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [Cardinal.mk_Ioo_real huv] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  obtain ⟨B, hB⟩ := hΛ_fin.bddAbove
  obtain ⟨E, hE⟩ := exists_nat_gt (max B 0)
  have h2E : B < (2 : ℝ) ^ E := by
    have hpow : (E : ℝ) < (2 : ℝ) ^ E := by exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_left B 0]
  refine ⟨E, fun w hwU ↦ ?_⟩
  rcases hpuiseux w hwU with h0 | ⟨m, c, hc, hcp⟩
  · filter_upwards [h0, Filter.eventually_ge_atTop (1 : ℝ)] with t ht0 ht1
    rw [ht0, abs_zero]
    exact pow_nonneg (by linarith) E
  · let q : ℚ := (-m : ℚ) / (N : ℚ)
    have hq : (q : ℝ) = -(m : ℝ) / (N : ℝ) := by push_cast [q]; rfl
    have hwnz : ∀ᶠ t in atTop, f (Fin.snoc w t) ≠ 0 := by
      have hne0 : ∀ᶠ t in atTop, f (Fin.snoc w t) / t ^ (-(m : ℝ) / (N : ℝ)) ≠ 0 :=
        hcp.eventually_ne hc
      filter_upwards [hne0, Filter.eventually_gt_atTop (0 : ℝ)] with t ht _ h0
      exact ht (by rw [h0, zero_div])
    have h2t : Tendsto (fun t : ℝ ↦ (2 : ℝ) * t) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two tendsto_id
    have hcp2 : Tendsto
        (fun t : ℝ ↦ f (Fin.snoc w (2 * t)) / (2 * t) ^ (-(m : ℝ) / (N : ℝ))) atTop (𝓝 c) :=
      hcp.comp h2t
    have htend_2q : Tendsto (fun t : ℝ ↦ f (Fin.snoc w (2 * t)) / f (Fin.snoc w t))
        atTop (𝓝 ((2 : ℝ) ^ (q : ℝ))) := by
      have hquot : Tendsto (fun t : ℝ ↦
          ((f (Fin.snoc w (2 * t)) / (2 * t) ^ (-(m : ℝ) / (N : ℝ))) /
            (f (Fin.snoc w t) / t ^ (-(m : ℝ) / (N : ℝ)))) * (2 : ℝ) ^ (q : ℝ))
          atTop (𝓝 ((c / c) * (2 : ℝ) ^ (q : ℝ))) :=
        (hcp2.div hcp hc).mul_const _
      rw [div_self hc, one_mul] at hquot
      refine hquot.congr' ?_
      filter_upwards [hwnz, Filter.eventually_gt_atTop (0 : ℝ)] with t hnz htpos
      rw [hq, Real.mul_rpow zero_le_two htpos.le]
      have h2p : (2 : ℝ) ^ (-(m : ℝ) / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      have htp : t ^ (-(m : ℝ) / (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
      field_simp [hnz, h2p, htp]
    have hmem_Λ : (2 : ℝ) ^ (q : ℝ) ∈ Λ := by
      refine ⟨w, ?_, fun ε hε ↦ ?_⟩
      · obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hwU.and hwnz)
        exact ⟨M₀, fun t ht ↦ hM₀ t ht.le⟩
      · have hdist : ∀ᶠ t in atTop,
            |f (Fin.snoc w (2 * t)) / f (Fin.snoc w t) - (2 : ℝ) ^ (q : ℝ)| < ε :=
          (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp htend_2q ε hε)).mono
            fun t ht ↦ by simpa [Real.dist_eq] using ht
        have hev := hwU.and ((h2t.eventually hwU).and (hwnz.and hdist))
        obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev
        refine ⟨M₁, fun t ht ↦ ?_⟩
        obtain ⟨h1, h2, hnz, hd⟩ := hM₁ t ht.le
        refine ⟨h1, h2, ?_⟩
        have habs_pos : 0 < |f (Fin.snoc w t)| := abs_pos.mpr hnz
        have hmul := (mul_lt_mul_of_pos_right hd habs_pos).le
        have heq : |f (Fin.snoc w (2 * t)) / f (Fin.snoc w t) - (2 : ℝ) ^ (q : ℝ)| *
            |f (Fin.snoc w t)| =
            |f (Fin.snoc w (2 * t)) - (2 : ℝ) ^ (q : ℝ) * f (Fin.snoc w t)| := by
          rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hnz]
        rwa [heq] at hmul
    have h2q_lt : (2 : ℝ) ^ (q : ℝ) < (2 : ℝ) ^ (E : ℝ) := by
      rw [Real.rpow_natCast]
      exact lt_of_le_of_lt (hB hmem_Λ) h2E
    have hq_lt_E : (q : ℝ) < (E : ℝ) := by
      by_contra hge
      push Not at hge
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hge
      linarith
    have hdiff_pos : 0 < (E : ℝ) - (q : ℝ) := sub_pos.mpr hq_lt_E
    have hbdd : ∀ᶠ t in atTop, |f (Fin.snoc w t) / t ^ (q : ℝ)| ≤ |c| + 1 := by
      have hball : ∀ᶠ t in atTop, |f (Fin.snoc w t) / t ^ (q : ℝ) - c| < 1 :=
        (Filter.eventually_atTop.mpr
          (Metric.tendsto_atTop.mp (by simpa only [← hq] using hcp) 1 zero_lt_one)).mono
            fun t ht ↦ by simpa [Real.dist_eq] using ht
      filter_upwards [hball] with t ht
      have htri := abs_sub_abs_le_abs_sub (f (Fin.snoc w t) / t ^ (q : ℝ)) c
      linarith
    have hgrow : ∀ᶠ t in atTop, |c| + 1 ≤ t ^ ((E : ℝ) - (q : ℝ)) :=
      (tendsto_rpow_atTop hdiff_pos).eventually (Filter.eventually_ge_atTop (|c| + 1))
    filter_upwards [hbdd, hgrow, Filter.eventually_gt_atTop (0 : ℝ)] with t hbd hgr htpos
    have htp : 0 < t ^ (q : ℝ) := Real.rpow_pos_of_pos htpos _
    rw [abs_div, abs_of_pos htp, div_le_iff₀ htp] at hbd
    calc |f (Fin.snoc w t)| ≤ (|c| + 1) * t ^ (q : ℝ) := hbd
      _ ≤ t ^ ((E : ℝ) - (q : ℝ)) * t ^ (q : ℝ) := mul_le_mul_of_nonneg_right hgr htp.le
      _ = t ^ (E : ℝ) := by rw [← Real.rpow_add htpos, sub_add_cancel]
      _ = t ^ E := Real.rpow_natCast t E

/-- **Uniform Vanishing-Order Bound at `0+`**: for every definable family
`f : (Fin (k + 1) → ℝ) → ℝ` in `Real.anDivOMinimalStructure`, there exists `E : ℕ` independent of
`w : Fin k → ℝ` such that `ε ↦ f (w, ε)` either vanishes on `(0, δ)` or satisfies
`ε ^ E ≤ |f (w, ε)|` near `0+`. -/
theorem exists_uniform_vanishing_order_anDiv {k : ℕ} {U : Set (Fin (k + 1) → ℝ)}
    {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : Real.anDivOMinimalStructure.IsDefinableFun U f) :
    ∃ E : ℕ, ∀ w : Fin k → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), Fin.snoc w ε ∈ U) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), f (Fin.snoc w ε) = 0) ∨
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ E ≤ |f (Fin.snoc w ε)|) := by
  let D := Real.anDivOMinimalStructure
  let hU_def : D.IsDefinable U := hf.definable_domain
  let Vpos : Set (Fin (k + 1) → ℝ) := {z | 0 < z (Fin.last k)}
  have hVpos : D.IsDefinable Vpos :=
    Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last k)
  let invMap : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
    fun z ↦ Fin.snoc (Fin.init z) (z (Fin.last k))⁻¹
  have hinvMap : D.IsDefinableMap Vpos invMap := by
    refine ⟨hVpos, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [invMap, Fin.snoc_last] using
        (Real.OMinimalStructure.IsDefinableFun.proj hVpos (Fin.last k)).inv
          (fun _ hz ↦ ne_of_gt hz)
    · simpa only [invMap, Fin.snoc_castSucc, Fin.init] using
        Real.OMinimalStructure.IsDefinableFun.proj hVpos j.castSucc
  -- Pull back `U` along `invMap`:
  let Uinv : Set (Fin (k + 1) → ℝ) := {z | z ∈ Vpos ∧ invMap z ∈ U}
  have hUinv : D.IsDefinable Uinv := by
    have hS1 : D.IsDefinable {z : Fin ((k + 1) + (k + 1)) → ℝ |
        (fun i : Fin (k + 1) ↦ z (Fin.castAdd (k + 1) i)) ∈ Vpos} :=
      hVpos.preimage_coord (Fin.castAdd (k + 1))
    have hS2 : D.IsDefinable {z : Fin ((k + 1) + (k + 1)) → ℝ |
        (fun i : Fin (k + 1) ↦ z (Fin.natAdd (k + 1) i)) ∈ U} :=
      hU_def.preimage_coord (Fin.natAdd (k + 1))
    have hS3 : D.IsDefinable {z : Fin ((k + 1) + (k + 1)) → ℝ |
        z (Fin.castAdd (k + 1) (Fin.last k)) * z (Fin.natAdd (k + 1) (Fin.last k)) = 1} :=
      (Real.OMinimalStructure.IsDefinable.poly_zero D
        (MvPolynomial.X (Fin.castAdd (k + 1) (Fin.last k)) *
          MvPolynomial.X (Fin.natAdd (k + 1) (Fin.last k)) - 1)).of_eq
        (by ext z; simp [sub_eq_zero])
    have hS4 : D.IsDefinable (⋂ j : Fin k, {z : Fin ((k + 1) + (k + 1)) → ℝ |
        z (Fin.natAdd (k + 1) j.castSucc) = z (Fin.castAdd (k + 1) j.castSucc)}) := by
      have hfin : ∀ j : Fin k, D.IsDefinable {z : Fin ((k + 1) + (k + 1)) → ℝ |
          z (Fin.natAdd (k + 1) j.castSucc) = z (Fin.castAdd (k + 1) j.castSucc)} := fun j ↦
        Real.OMinimalStructure.IsDefinable.eq_coord D _ _
      have hbi : ∀ (s : Finset (Fin k)),
          D.IsDefinable (⋂ j ∈ s, {z : Fin ((k + 1) + (k + 1)) → ℝ |
            z (Fin.natAdd (k + 1) j.castSucc) = z (Fin.castAdd (k + 1) j.castSucc)}) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => exact (Real.OMinimalStructure.IsDefinable.univ D _).of_eq (by ext; simp)
        | insert a s _ ihs => exact ((hfin a).inter ihs).of_eq (by ext z; simp)
      exact (hbi Finset.univ).of_eq (by ext z; simp)
    refine (((hS1.inter hS2).inter hS3).inter hS4).exists_append.of_eq (Set.ext fun z ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Fin.append_left,
      Fin.append_right]
    refine ⟨fun ⟨y, ⟨⟨hzV, hyU⟩, hmul⟩, hyj⟩ ↦ ⟨hzV, ?_⟩, fun ⟨hzV, hinvU⟩ ↦
      ⟨invMap z, ⟨⟨hzV, hinvU⟩, ?_⟩, fun j ↦ by simp [invMap, Fin.init]⟩⟩
    · have hyeq : y = invMap z := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [invMap, Fin.snoc_last]
          exact eq_inv_of_mul_eq_one_right hmul
        · simpa [invMap, Fin.init] using hyj j
      rwa [← hyeq]
    · have hzpos : 0 < z (Fin.last k) := hzV
      simp [invMap, mul_inv_cancel₀ (ne_of_gt hzpos)]
  have hfinv : D.IsDefinableFun Uinv (fun z ↦ f (invMap z)) :=
    hf.comp_map ⟨hUinv, fun i ↦ (hinvMap.2 i).mono hUinv (fun _ h ↦ h.1)⟩ (fun _ h ↦ h.2)
  have hzero : D.IsDefinable {z : Fin (k + 1) → ℝ | z ∈ Uinv ∧ f (invMap z) = 0} :=
    (hfinv.inter (Real.OMinimalStructure.IsDefinable.poly_zero D
      (MvPolynomial.X (Fin.last (k + 1))))).exists_snoc.of_eq (Set.ext fun z ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
          MvPolynomial.eval_X]
        exact ⟨fun ⟨y, ⟨hz, hy⟩, hy0⟩ ↦ ⟨hz, hy.symm.trans hy0⟩,
          fun ⟨hz, h0⟩ ↦ ⟨0, ⟨hz, h0.symm⟩, rfl⟩⟩)
  let Unz : Set (Fin (k + 1) → ℝ) := Uinv \ {z | z ∈ Uinv ∧ f (invMap z) = 0}
  have hUnz : D.IsDefinable Unz := hUinv.sdiff hzero
  have hg : D.IsDefinableFun Unz (fun z ↦ (f (invMap z))⁻¹) :=
    (hfinv.mono hUnz Set.sdiff_subset).inv fun z hz h0 ↦ hz.2 ⟨hz.1, h0⟩
  obtain ⟨E, hE⟩ := exists_uniform_poly_bound_anDiv hg
  refine ⟨E, fun w hwU ↦ ?_⟩
  let Z0 : Set ℝ := {ε : ℝ | Fin.snoc w ε ∈ U ∧ f (Fin.snoc w ε) = 0}
  have hZ0_fupi : Z0.IsFiniteUnionOfPointsAndIntervals := by
    have hdef := isDefinable_eqLocus_snoc hf
      (Real.OMinimalStructure.IsDefinableFun.const
        (Real.OMinimalStructure.IsDefinable.univ D (k + 1)) 0) w
    convert hdef.isFiniteUnionOfPointsAndIntervals_fin_one using 1
    ext ε; simp [Z0]
  rcases eventually_mem_or_notMem_nhdsGT_zero_of_fupi hZ0_fupi with h0 | hnz
  · exact Or.inl (h0.mono fun _ h ↦ h.2)
  · right
    have hwnz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (Fin.snoc w ε) ≠ 0 := by
      filter_upwards [hwU, hnz] with ε hU hnot h0
      exact hnot ⟨hU, h0⟩
    have hinv_tend : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero
    have hwUnz : ∀ᶠ t in atTop, Fin.snoc w t ∈ Unz := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        hinv_tend.eventually hwU, hinv_tend.eventually hwnz] with t htpos htU htnz
      have hmap : invMap (Fin.snoc w t) = Fin.snoc w t⁻¹ := by
        simp [invMap]
      have hVmem : Fin.snoc w t ∈ Vpos := by
        change 0 < Fin.snoc (α := fun _ ↦ ℝ) w t (Fin.last k)
        rw [Fin.snoc_last]
        exact htpos
      exact ⟨⟨hVmem, by rwa [hmap]⟩, fun h ↦ htnz (by simpa [hmap] using h.2)⟩
    have hbd_top := hE w hwUnz
    have hbd_zero := tendsto_inv_nhdsGT_zero.eventually hbd_top
    filter_upwards [hbd_zero, hwnz, eventually_nhdsWithin_of_forall fun _ (h : (0 : ℝ) < _) ↦ h]
      with ε hbd hne hεpos
    have hmap : invMap (Fin.snoc w ε⁻¹) = Fin.snoc w ε := by
      simp [invMap]
    rw [hmap, abs_inv, inv_pow] at hbd
    exact (inv_le_inv₀ (abs_pos.mpr hne) (pow_pos hεpos E)).mp hbd

/-- **Uniform Puiseux Analyticity for Bounded Definable Curves**: for every definable family
`γ : (Fin (k + 1) → ℝ) → ℝ` in `Real.anDivOMinimalStructure`, there exists a parameter-independent
`N ≥ 1` such that every bounded curve `ε ↦ γ (w, ε)` becomes real-analytic at `0` after the
substitution `ε = u ^ N`. -/
theorem exists_uniform_puiseux_analytic_anDiv {k : ℕ} {U : Set (Fin (k + 1) → ℝ)}
    {γ : (Fin (k + 1) → ℝ) → ℝ}
    (hγ : Real.anDivOMinimalStructure.IsDefinableFun U γ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ w : Fin k → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), Fin.snoc w ε ∈ U) →
        (∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |γ (Fin.snoc w ε)| ≤ M) →
        ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧
          ∀ᶠ u in 𝓝[>] (0 : ℝ), γ (Fin.snoc w (u ^ N)) = h u := by
  obtain ⟨R, τ, hτ_term, hτ_cov⟩ :=
    FirstOrder.Language.exists_fin_termFun_of_definableFun_anDiv hγ
  choose Nr hNr_pos hNr_mero using fun r ↦
    FirstOrder.Language.exists_puiseux_denom_of_isTermFun_atZero (hτ_term r)
  let N : ℕ := ∏ r : Fin R, Nr r
  have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (Finset.prod_pos fun r _ ↦ hNr_pos r)
  have hN_mero : ∀ (r : Fin R) (w : Fin k → ℝ),
      Real.IsMeromorphicAtPosZero (fun u ↦ τ r (Fin.snoc w (u ^ N))) := by
    intro r w
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem Nr (Finset.mem_univ r)
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hq
      exact Nat.ne_of_gt hN_pos hq
    have hm := (hNr_mero r w).comp_pow hq_pos
    have hpow : ∀ u : ℝ, (u ^ q) ^ Nr r = u ^ N := fun u ↦ by
      rw [← pow_mul, Nat.mul_comm, ← hq]
    simpa only [hpow] using hm
  have hpow_tend : Tendsto (fun u : ℝ ↦ u ^ N) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hu ↦ pow_pos hu N)
    have hcont : Continuous (fun u : ℝ ↦ u ^ N) := continuous_pow N
    simpa [zero_pow (by omega : N ≠ 0)] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨N, hN_pos, fun w hwU ⟨M, hM⟩ ↦ ?_⟩
  let S : Fin R → Set ℝ := fun r ↦
    {ε : ℝ | Fin.snoc w ε ∈ U ∧ γ (Fin.snoc w ε) = τ r (Fin.snoc w ε)}
  have hS_fupi : ∀ r, (S r).IsFiniteUnionOfPointsAndIntervals := fun r ↦ by
    have hdef := isDefinable_eqLocus_snoc hγ
      (isDefinableFun_of_isTermFun_anDivRootFamily (hτ_term r)) w
    convert hdef.isFiniteUnionOfPointsAndIntervals_fin_one using 1
    ext ε; simp [S]
  have hcov : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ r : Fin R, ε ∈ S r := by
    filter_upwards [hwU] with ε hε
    obtain ⟨r, hr⟩ := hτ_cov (Fin.snoc w ε) hε
    exact ⟨r, hε, hr⟩
  obtain ⟨r, hr_ev⟩ := exists_eventually_mem_nhdsGT_zero_of_fin_cover hS_fupi hcov
  have hγw_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), γ (Fin.snoc w ε) = τ r (Fin.snoc w ε) :=
    hr_ev.mono fun _ h ↦ h.2
  have hmero : Real.IsMeromorphicAtPosZero (fun u ↦ γ (Fin.snoc w (u ^ N))) :=
    (hN_mero r w).congr ((hpow_tend.eventually hγw_eq).mono fun _ h ↦ h.symm)
  have hbdd : ∀ᶠ u in 𝓝[>] (0 : ℝ), |γ (Fin.snoc w (u ^ N))| ≤ max M 0 :=
    (hpow_tend.eventually hM).mono fun _ h ↦ le_trans h (le_max_left M 0)
  obtain ⟨h, hh_an, _, hheq⟩ := hmero.exists_analyticAt_of_bounded (le_max_right M 0) hbdd
  exact ⟨h, hh_an, hheq⟩

end Real
