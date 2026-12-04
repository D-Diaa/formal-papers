module

public import PaperLib.Analysis.Matrix.OrderedSchur
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Analysis.Normed.Group.CompatibleNorm

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Spectral Splitting and Schur-Scaled Adapted Norms

For finite-dimensional real linear operators `T : E →L[ℝ] E`, this module constructs the
center-stable / unstable spectral splitting along `‖μ‖ ≤ 1` vs `1 < ‖μ‖`, and develops
Schur-scaled adapted norms achieving sharp operator-norm bounds near the spectral radius even in
the presence of unit-modulus eigenvalues and defective Jordan blocks.
-/

@[expose] public section

open scoped ComplexConjugate NNReal Uniformity

/-! ### Real polynomial factorization along `star`-invariant predicates -/

namespace Polynomial

private noncomputable def realPartPoly (g : ℂ[X]) : ℝ[X] :=
  ∑ n ∈ g.support, C (g.coeff n).re * X ^ n

private lemma realPartPoly_coeff (g : ℂ[X]) (n : ℕ) :
    (realPartPoly g).coeff n = (g.coeff n).re := by
  dsimp only [realPartPoly]; simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · exact congrArg Complex.re (notMem_support_iff.mp hn).symm

private lemma map_realPartPoly_eq_of_map_conj {g : ℂ[X]}
    (hg : g.map (starRingEnd ℂ) = g) : (realPartPoly g).map (algebraMap ℝ ℂ) = g := by
  ext n
  have hn : starRingEnd ℂ (g.coeff n) = g.coeff n := by
    simpa only [Polynomial.coeff_map] using congrArg (fun q : ℂ[X] ↦ q.coeff n) hg
  rw [Polynomial.coeff_map, Complex.coe_algebraMap, realPartPoly_coeff]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hn).symm

private lemma multiset_map_conj_filter {m : Multiset ℂ} {P : ℂ → Prop} [DecidablePred P]
    (hm : m.map (starRingEnd ℂ) = m) (hP : ∀ z : ℂ, P (star z) ↔ P z) :
    (m.filter P).map (starRingEnd ℂ) = m.filter P := by
  calc (m.filter P).map (starRingEnd ℂ)
      = (m.filter fun z ↦ P (starRingEnd ℂ z)).map (starRingEnd ℂ) :=
        congrArg (Multiset.map (starRingEnd ℂ)) (Multiset.filter_congr fun z _ ↦ (hP z).symm)
    _ = (m.map (starRingEnd ℂ)).filter P := (Multiset.filter_map P (starRingEnd ℂ) m).symm
    _ = m.filter P := by rw [hm]

private lemma prod_X_sub_C_map_conj (m : Multiset ℂ) (hm : m.map (starRingEnd ℂ) = m) :
    ((m.map fun μ : ℂ ↦ X - C μ).prod).map (starRingEnd ℂ) =
      (m.map fun μ : ℂ ↦ X - C μ).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  have hfn : ((fun q : ℂ[X] ↦ q.map (starRingEnd ℂ)) ∘ fun μ : ℂ ↦ X - C μ) =
      (fun μ : ℂ ↦ X - C μ) ∘ starRingEnd ℂ := by
    ext μ; simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hfn, ← Multiset.map_map (fun μ : ℂ ↦ X - C μ) (starRingEnd ℂ) m, hm]

/-- **Factorization of a monic real polynomial along a `star`-invariant predicate.** -/
theorem exists_isCoprime_monic_mul_eq_of_star_invariant {p : ℝ[X]} (hp : p.Monic)
    (P : ℂ → Prop) [DecidablePred P] (hP : ∀ z : ℂ, P (star z) ↔ P z) :
    ∃ f₁ f₂ : ℝ[X], f₁.Monic ∧ f₂.Monic ∧ IsCoprime f₁ f₂ ∧ f₁ * f₂ = p ∧
      f₁.aroots ℂ = (p.aroots ℂ).filter P ∧
      f₂.aroots ℂ = (p.aroots ℂ).filter (fun z ↦ ¬ P z) := by
  let m₁ := (p.aroots ℂ).filter P; let m₂ := (p.aroots ℂ).filter (fun z ↦ ¬ P z)
  let g₁ : ℂ[X] := (m₁.map fun μ : ℂ ↦ X - C μ).prod
  let g₂ : ℂ[X] := (m₂.map fun μ : ℂ ↦ X - C μ).prod
  have hpℂ_conj : (p.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = p.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; congr 1; ext x; simp
  have hroots_conj : (p.aroots ℂ).map (starRingEnd ℂ) = p.aroots ℂ := by
    rw [Polynomial.aroots_def, ← Splits.roots_map (IsAlgClosed.splits _) (starRingEnd ℂ),
      hpℂ_conj]
  let f₁ := realPartPoly g₁; let f₂ := realPartPoly g₂
  have hf₁_map : f₁.map (algebraMap ℝ ℂ) = g₁ := map_realPartPoly_eq_of_map_conj
    (prod_X_sub_C_map_conj m₁ (multiset_map_conj_filter hroots_conj hP))
  have hf₂_map : f₂.map (algebraMap ℝ ℂ) = g₂ := map_realPartPoly_eq_of_map_conj
    (prod_X_sub_C_map_conj m₂ (multiset_map_conj_filter hroots_conj fun z ↦ not_congr (hP z)))
  have hf₁_mon : f₁.Monic := (monic_map_iff (f := algebraMap ℝ ℂ)).mp <|
    hf₁_map ▸ monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hf₂_mon : f₂.Monic := (monic_map_iff (f := algebraMap ℝ ℂ)).mp <|
    hf₂_map ▸ monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hg₁_roots : f₁.aroots ℂ = m₁ :=
    Polynomial.aroots_def f₁ ℂ ▸ hf₁_map ▸ Polynomial.roots_multiset_prod_X_sub_C m₁
  have hg₂_roots : f₂.aroots ℂ = m₂ :=
    Polynomial.aroots_def f₂ ℂ ▸ hf₂_map ▸ Polynomial.roots_multiset_prod_X_sub_C m₂
  have hmul : f₁ * f₂ = p := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [Polynomial.map_mul, hf₁_map, hf₂_map]
    have hadd : g₁ * g₂ = ((p.aroots ℂ).map fun μ : ℂ ↦ X - C μ).prod := by
      dsimp only [g₁, g₂, m₁, m₂]
      rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not P (p.aroots ℂ)]
    rw [hadd, Polynomial.aroots_def]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map (algebraMap ℝ ℂ))).symm
  have hcop : IsCoprime f₁ f₂ :=
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ f₁ f₂).2 fun z ↦ by
      by_cases hz : aeval z f₁ = 0
      · right; intro hz₂
        have h1 : z ∈ m₁ := hg₁_roots ▸ mem_aroots.mpr ⟨hf₁_mon.ne_zero, hz⟩
        have h2 : z ∈ m₂ := hg₂_roots ▸ mem_aroots.mpr ⟨hf₂_mon.ne_zero, hz₂⟩
        exact (Multiset.mem_filter.mp h2).2 (Multiset.mem_filter.mp h1).2
      · exact Or.inl hz
  exact ⟨f₁, f₂, hf₁_mon, hf₂_mon, hcop, hmul, hg₁_roots, hg₂_roots⟩

/-- **Norm-circle factorization of a monic real polynomial.** -/
theorem exists_isCoprime_monic_mul_eq_norm_le {p : ℝ[X]} (hp : p.Monic) (ρ : ℝ) :
    ∃ f₁ f₂ : ℝ[X], f₁.Monic ∧ f₂.Monic ∧ IsCoprime f₁ f₂ ∧ f₁ * f₂ = p ∧
      f₁.natDegree = ((p.aroots ℂ).filter (fun μ ↦ ‖μ‖ ≤ ρ)).card ∧
      f₂.natDegree = ((p.aroots ℂ).filter (fun μ ↦ ρ < ‖μ‖)).card ∧
      (∀ μ : ℂ, aeval μ f₁ = 0 → ‖μ‖ ≤ ρ) ∧ (∀ μ : ℂ, aeval μ f₂ = 0 → ρ < ‖μ‖) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hcop, hmul, hr₁, hr₂⟩ :=
    exists_isCoprime_monic_mul_eq_of_star_invariant hp (fun μ : ℂ ↦ ‖μ‖ ≤ ρ)
      fun z ↦ by simp only [RCLike.norm_conj, Complex.star_def]
  have hr₂' : f₂.aroots ℂ = (p.aroots ℂ).filter (fun μ ↦ ρ < ‖μ‖) :=
    hr₂.trans (Multiset.filter_congr fun z _ ↦ not_le)
  refine ⟨f₁, f₂, hf₁, hf₂, hcop, hmul, ?_, ?_, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [← hr₁, Polynomial.aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  · rw [← hr₂', Polynomial.aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  · exact (Multiset.mem_filter.mp (show μ ∈ (p.aroots ℂ).filter (fun z ↦ ‖z‖ ≤ ρ) from
      hr₁ ▸ mem_aroots.mpr ⟨hf₁.ne_zero, hμ⟩)).2
  · exact (Multiset.mem_filter.mp (show μ ∈ (p.aroots ℂ).filter (fun z ↦ ρ < ‖z‖) from
      hr₂' ▸ mem_aroots.mpr ⟨hf₂.ne_zero, hμ⟩)).2

end Polynomial

namespace Matrix

open Polynomial in
/-- **Unit-circle factorization of the characteristic polynomial of a real square matrix.** -/
theorem exists_charpoly_factorization_norm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ f₁ f₂ : ℝ[X], f₁.Monic ∧ f₂.Monic ∧ IsCoprime f₁ f₂ ∧ f₁ * f₂ = A.charpoly ∧
      f₁.natDegree = ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun μ ↦ ‖μ‖ ≤ 1)).card ∧
      f₂.natDegree = ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun μ ↦ 1 < ‖μ‖)).card ∧
      (∀ μ : ℂ, Polynomial.aeval μ f₁ = 0 → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, Polynomial.aeval μ f₂ = 0 → 1 < ‖μ‖) := by
  simpa only [Polynomial.aroots_def] using
    Polynomial.exists_isCoprime_monic_mul_eq_norm_le (Matrix.charpoly_monic A) 1

end Matrix

/-! ### Center-stable root count, spectral projection, and invariant splitting -/

namespace Dynamics

section RootCount

open Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]

/-- Algebraic multiplicity of complex eigenvalues of `T : E →ₗ[ℝ] E` having modulus `≤ 1`. -/
noncomputable def centerStableRootCount (T : E →ₗ[ℝ] E) : ℕ := by
  classical
  exact (T.charpoly.aroots ℂ |>.filter (fun μ ↦ ‖μ‖ ≤ 1)).card

/-- Definitional unfolding of `Dynamics.centerStableRootCount`. -/
theorem centerStableRootCount_def (T : E →ₗ[ℝ] E) :
    centerStableRootCount T = @Multiset.card ℂ (@Multiset.filter ℂ (fun μ ↦ ‖μ‖ ≤ 1)
      (Classical.decPred _) (T.charpoly.aroots ℂ)) := rfl

/-- Matrix-basis evaluation of `Dynamics.centerStableRootCount`. -/
theorem centerStableRootCount_eq_matrix {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (T : E →ₗ[ℝ] E) :
    centerStableRootCount T =
      (((LinearMap.toMatrix b b T).charpoly.map (algebraMap ℝ ℂ)).roots.filter
        (fun μ ↦ ‖μ‖ ≤ 1)).card := by
  classical
  rw [centerStableRootCount, ← LinearMap.charpoly_toMatrix T b, Polynomial.aroots_def]

/-- Center-stable and strictly unstable eigenvalue multiplicities sum to `finrank ℝ E`. -/
theorem centerStableRootCount_add_unstableRootCount (T : E →ₗ[ℝ] E) :
    centerStableRootCount T +
      (T.charpoly.aroots ℂ |>.filter (fun μ ↦ 1 < ‖μ‖)).card = Module.finrank ℝ E := by
  classical
  have hsplit := Multiset.filter_add_not (fun μ : ℂ ↦ ‖μ‖ ≤ 1) (T.charpoly.aroots ℂ)
  rw [Multiset.filter_congr (p := fun μ ↦ ¬ ‖μ‖ ≤ 1) (q := fun μ ↦ 1 < ‖μ‖)
    fun μ _ ↦ not_le] at hsplit
  have hcard := congrArg Multiset.card hsplit
  rw [Multiset.card_add, Polynomial.aroots_def,
    ← (IsAlgClosed.splits (T.charpoly.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    LinearMap.charpoly_natDegree] at hcard
  simpa only [centerStableRootCount] using hcard

/-- The center-stable algebraic multiplicity is bounded by `Module.finrank ℝ E`. -/
theorem centerStableRootCount_le_finrank (T : E →ₗ[ℝ] E) :
    centerStableRootCount T ≤ Module.finrank ℝ E :=
  (centerStableRootCount_add_unstableRootCount T) ▸ Nat.le_add_right _ _

/-- If `T` has a complex characteristic root of modulus `> 1`, then
`centerStableRootCount T < Module.finrank ℝ E`. -/
theorem centerStableRootCount_lt_finrank_of_eigenvalue_gt_one (T : E →ₗ[ℝ] E) {μ : ℂ}
    (hμ : Polynomial.aeval μ T.charpoly = 0) (hnorm : 1 < ‖μ‖) :
    centerStableRootCount T < Module.finrank ℝ E := by
  classical
  have hmem : μ ∈ (T.charpoly.aroots ℂ).filter (fun z ↦ 1 < ‖z‖) := Multiset.mem_filter.mpr
    ⟨(Polynomial.mem_aroots.mpr ⟨(LinearMap.charpoly_monic T).ne_zero, hμ⟩), hnorm⟩
  have hpos : 0 < ((T.charpoly.aroots ℂ).filter (fun z ↦ 1 < ‖z‖)).card :=
    Multiset.card_pos.mpr fun h0 ↦ by rw [h0] at hmem; simp at hmem
  have hsum := centerStableRootCount_add_unstableRootCount T; omega

end RootCount

section IdempotentSplitting

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Canonical topological linear equivalence `E ≃L[ℝ] range P × range (1 - P)` induced by a
continuous linear idempotent `P : E →L[ℝ] E`. -/
def idempotentSplittingCLE [IsTopologicalAddGroup E] (P : E →L[ℝ] E) (hP : IsIdempotentElem P) :
    E ≃L[ℝ] LinearMap.range (P : E →ₗ[ℝ] E) ×
      LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) where
  toFun v := (⟨P v, v, rfl⟩, ⟨(1 - P) v, v, rfl⟩)
  invFun p := (p.1 : E) + (p.2 : E)
  left_inv v := by change P v + (1 - P) v = v; rw [sub_apply, one_apply_eq_self, add_sub_cancel]
  right_inv p := by
    rcases p with ⟨⟨x, ux, hux⟩, ⟨y, vy, hvy⟩⟩
    change P ux = x at hux; change (1 - P) vy = y at hvy
    have hxP : P x = x := hux ▸ DFunLike.congr_fun hP.eq ux
    have hyP : P y = 0 := by
      have h0 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.eq, sub_self]
      rw [← hvy]; simpa only [mul_apply_eq_comp, zero_apply] using DFunLike.congr_fun h0 vy
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change P (x + y) = x; rw [map_add, hxP, hyP, add_zero]
    · change (1 - P) (x + y) = y
      rw [sub_apply, one_apply_eq_self, map_add, hxP, hyP, add_zero, add_sub_cancel_left]
  map_add' u v := Prod.ext (Subtype.ext (P.map_add u v)) (Subtype.ext ((1 - P).map_add u v))
  map_smul' c v := Prod.ext (Subtype.ext (P.map_smul c v)) (Subtype.ext ((1 - P).map_smul c v))
  continuous_toFun := (P.continuous.subtype_mk _).prodMk ((1 - P).continuous.subtype_mk _)
  continuous_invFun := continuous_subtype_val.fst'.add continuous_subtype_val.snd'

@[grind =]
theorem idempotentSplittingCLE_apply [IsTopologicalAddGroup E] (P : E →L[ℝ] E)
    (hP : IsIdempotentElem P) (v : E) :
    idempotentSplittingCLE P hP v = (⟨P v, v, rfl⟩, ⟨(1 - P) v, v, rfl⟩) := rfl

@[grind =]
theorem idempotentSplittingCLE_symm_apply [IsTopologicalAddGroup E] (P : E →L[ℝ] E)
    (hP : IsIdempotentElem P) (p : LinearMap.range (P : E →ₗ[ℝ] E) ×
      LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) :
    (idempotentSplittingCLE P hP).symm p = (p.1 : E) + (p.2 : E) := rfl

/-- Restriction of `T : E →L[ℝ] E` to `range P` when `T` commutes with `P`. -/
def restrictIdempotentCLM (T P : E →L[ℝ] E) (hTP : Commute T P) :
    LinearMap.range (P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (P : E →ₗ[ℝ] E) where
  toFun x := ⟨T (x : E), let ⟨u, hu⟩ := x.2; ⟨T u, hu ▸ (DFunLike.congr_fun hTP.eq u).symm⟩⟩
  map_add' _ _ := Subtype.ext (T.map_add _ _)
  map_smul' _ _ := Subtype.ext (T.map_smul _ _)
  cont := (T.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem restrictIdempotentCLM_apply (T P : E →L[ℝ] E) (hTP : Commute T P)
    (x : LinearMap.range (P : E →ₗ[ℝ] E)) : (restrictIdempotentCLM T P hTP x : E) = T x := rfl

/-- Restriction of `T : E ≃L[ℝ] E` to `range P` when `T` commutes with `P`. -/
def restrictIdempotentCLE (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (hTP : Commute (T : E →L[ℝ] E) P) :
    LinearMap.range (P : E →ₗ[ℝ] E) ≃L[ℝ] LinearMap.range (P : E →ₗ[ℝ] E) :=
  have hTsP : Commute (T.symm : E →L[ℝ] E) P :=
    ContinuousLinearMap.ext fun v ↦ T.injective <| by
      simpa only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe, T.apply_symm_apply] using
        (DFunLike.congr_fun hTP.eq (T.symm v)).symm
  { toFun := restrictIdempotentCLM (T : E →L[ℝ] E) P hTP
    invFun := restrictIdempotentCLM (T.symm : E →L[ℝ] E) P hTsP
    left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply (x : E))
    right_inv := fun x ↦ Subtype.ext (T.apply_symm_apply (x : E))
    map_add' := fun _ _ ↦ map_add _ _ _
    map_smul' := fun _ _ ↦ map_smul _ _ _
    continuous_toFun := (restrictIdempotentCLM (T : E →L[ℝ] E) P hTP).continuous
    continuous_invFun := (restrictIdempotentCLM (T.symm : E →L[ℝ] E) P hTsP).continuous }

@[simp, grind =]
theorem restrictIdempotentCLE_apply (T : E ≃L[ℝ] E) (P : E →L[ℝ] E)
    (hTP : Commute (T : E →L[ℝ] E) P) (x : LinearMap.range (P : E →ₗ[ℝ] E)) :
    (restrictIdempotentCLE T P hTP x : E) = T x := rfl

@[simp, grind =]
theorem restrictIdempotentCLE_symm_apply (T : E ≃L[ℝ] E) (P : E →L[ℝ] E)
    (hTP : Commute (T : E →L[ℝ] E) P) (x : LinearMap.range (P : E →ₗ[ℝ] E)) :
    ((restrictIdempotentCLE T P hTP).symm x : E) = T.symm x := rfl

end IdempotentSplitting

section SpectralProjection

open Polynomial

private lemma aeval_eigenvector {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W]
    {M : W →ₗ[𝕜] W} {z : 𝕜} {v : W} (hv : M v = z • v) (f : 𝕜[X]) :
    (aeval M f) v = (aeval z f) • v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (M ^ k) v = z ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ, mul_comm]
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, hpow,
      smul_smul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm a]

private lemma aroots_subset_of_aeval_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {L : V →ₗ[ℝ] V} {f : ℝ[X]} (hf : aeval L f = 0)
    {z : ℂ} (hz : z ∈ L.charpoly.aroots ℂ) : aeval z f = 0 := by
  have hz_root : (L.baseChange ℂ).charpoly.IsRoot z := by
    rw [LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact (Polynomial.mem_aroots.mp hz).2
  obtain ⟨v, hv_eig⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly (L.baseChange ℂ) z).mpr
    hz_root).exists_hasEigenvector
  have hbase_f : aeval (L.baseChange ℂ) (f.map (algebraMap ℝ ℂ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    change aeval ((Module.End.baseChangeHom ℝ ℂ V) L) f = 0
    rw [Polynomial.aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V) L f, hf, map_zero]
  have hact := aeval_eigenvector hv_eig.apply_eq_smul (f.map (algebraMap ℝ ℂ))
  rw [hbase_f, LinearMap.zero_apply, Polynomial.aeval_map_algebraMap] at hact
  exact (smul_eq_zero.mp hact.symm).resolve_right hv_eig.2

private lemma aeval_restrictIdempotent_coe {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T P : E →L[ℝ] E) (hTP : Commute T P) (g : ℝ[X])
    (x : LinearMap.range (P : E →ₗ[ℝ] E)) :
    ((aeval (restrictIdempotentCLM T P hTP).toLinearMap g x :
      LinearMap.range (P : E →ₗ[ℝ] E)) : E) = (aeval (T : E →ₗ[ℝ] E) g) (x : E) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (((restrictIdempotentCLM T P hTP).toLinearMap ^ k) x : E) =
        (((T : E →ₗ[ℝ] E) ^ k) (x : E)) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]; symm; rw [pow_succ', mul_apply_eq_comp]; symm
        change ((restrictIdempotentCLM T P hTP _ : _) : E) = _
        rw [restrictIdempotentCLM_apply, ih]; rfl
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      SetLike.val_smul, hpow]

private lemma finrank_eq_of_aroots_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {L : V →ₗ[ℝ] V} {f : ℝ[X]} (h : L.charpoly.aroots ℂ = f.aroots ℂ) :
    Module.finrank ℝ V = f.natDegree := by
  rw [← LinearMap.charpoly_natDegree L,
    ← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    (IsAlgClosed.splits _).natDegree_eq_card_roots, ← Polynomial.aroots_def, h,
    Polynomial.aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]

/-- **Center-stable / unstable spectral splitting of a finite-dimensional real linear map.** -/
theorem exists_centerStable_splitting {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) :
    ∃ (P : E →L[ℝ] E), IsIdempotentElem P ∧ ∃ (hTP : Commute T P),
      let hT1P : Commute T (1 - P) := Commute.sub_right (Commute.one_right T) hTP
      Module.finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) =
        centerStableRootCount (T : E →ₗ[ℝ] E) ∧
      Module.finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) =
        ((T : E →ₗ[ℝ] E).charpoly.aroots ℂ |>.filter (fun μ ↦ 1 < ‖μ‖)).card ∧
      (∀ μ : ℂ, Polynomial.aeval μ
        (restrictIdempotentCLM T P hTP).toLinearMap.charpoly = 0 → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, Polynomial.aeval μ
        (restrictIdempotentCLM T (1 - P) hT1P).toLinearMap.charpoly = 0 → 1 < ‖μ‖) := by
  classical
  let T_lm : E →ₗ[ℝ] E := (T : E →ₗ[ℝ] E)
  obtain ⟨f₁, f₂, hf₁, hf₂, ⟨a, b, hbez⟩, hmul, hd₁, hd₂, hr₁, hr₂⟩ :=
    Polynomial.exists_isCoprime_monic_mul_eq_norm_le (LinearMap.charpoly_monic T_lm) 1
  let P_lm : E →ₗ[ℝ] E := aeval T_lm (b * f₂); let P : E →L[ℝ] E := P_lm.toContinuousLinearMap
  have hch' : aeval T_lm f₂ * aeval T_lm f₁ = 0 := by
    rw [← map_mul, mul_comm, hmul, LinearMap.aeval_self_charpoly]
  have h1P : 1 - P_lm = aeval T_lm (a * f₁) :=
    (eq_sub_of_add_eq (by rw [← map_add, hbez, map_one])).symm
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]; ext v
    have hmul0 : (1 - P_lm) * P_lm = 0 := by
      rw [h1P, ← map_mul, show a * f₁ * (b * f₂) = a * b * (f₁ * f₂) by ring, map_mul, hmul,
        LinearMap.aeval_self_charpoly, mul_zero]
    have hv := LinearMap.congr_fun hmul0 v
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.zero_apply, sub_eq_zero] at hv
    exact hv.symm
  have hTP : Commute T P := by
    rw [Commute, SemiconjBy]; ext v
    have hcomm : T_lm * aeval T_lm (b * f₂) = aeval T_lm (b * f₂) * T_lm := by
      calc T_lm * aeval T_lm (b * f₂)
          = aeval T_lm (X : ℝ[X]) * aeval T_lm (b * f₂) := by rw [aeval_X]
        _ = aeval T_lm (b * f₂) * aeval T_lm (X : ℝ[X]) := by rw [← map_mul, ← map_mul, mul_comm]
        _ = aeval T_lm (b * f₂) * T_lm := by rw [aeval_X]
    exact LinearMap.congr_fun hcomm v
  have hT1P : Commute T (1 - P) := Commute.sub_right (Commute.one_right T) hTP
  let T_cs := restrictIdempotentCLM T P hTP; let T_u := restrictIdempotentCLM T (1 - P) hT1P
  have hcs_ann : aeval T_cs.toLinearMap f₁ = 0 := by
    ext ⟨_, u, hu⟩; change ((aeval T_cs.toLinearMap f₁ ⟨_, u, hu⟩ : _) : E) = 0
    rw [aeval_restrictIdempotent_coe]; dsimp only; rw [← hu]
    exact LinearMap.congr_fun (by
      rw [← map_mul, show f₁ * (b * f₂) = b * (f₁ * f₂) by ring, map_mul, hmul,
        LinearMap.aeval_self_charpoly, mul_zero] : aeval T_lm f₁ * P_lm = 0) u
  have hu_ann : aeval T_u.toLinearMap f₂ = 0 := by
    ext ⟨_, u, hu⟩; change ((aeval T_u.toLinearMap f₂ ⟨_, u, hu⟩ : _) : E) = 0
    rw [aeval_restrictIdempotent_coe]; dsimp only; rw [← hu]
    exact LinearMap.congr_fun (by
      rw [h1P, ← map_mul, show f₂ * (a * f₁) = a * (f₂ * f₁) by ring, map_mul, map_mul, hch',
        mul_zero] : aeval T_lm f₂ * (1 - P_lm) = 0) u
  have hcs_roots : ∀ μ : ℂ, aeval μ T_cs.toLinearMap.charpoly = 0 → ‖μ‖ ≤ 1 := fun μ hμ ↦
    hr₁ μ (aroots_subset_of_aeval_zero hcs_ann
      (Polynomial.mem_aroots.mpr ⟨(LinearMap.charpoly_monic _).ne_zero, hμ⟩))
  have hu_roots : ∀ μ : ℂ, aeval μ T_u.toLinearMap.charpoly = 0 → 1 < ‖μ‖ := fun μ hμ ↦
    hr₂ μ (aroots_subset_of_aeval_zero hu_ann
      (Polynomial.mem_aroots.mpr ⟨(LinearMap.charpoly_monic _).ne_zero, hμ⟩))
  let e := (idempotentSplittingCLE P hP_idem).toLinearEquiv
  have hconj : e.conj T_lm = T_cs.toLinearMap.prodMap T_u.toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_; rcases p with ⟨⟨x, ux, hux⟩, ⟨y, uy, huy⟩⟩
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.prodMap_apply]
    have hPx : P (T x) = T x := by
      have hxP : P x = x := hux ▸ DFunLike.congr_fun hP_idem.eq ux
      simpa only [mul_apply_eq_comp, hxP] using (DFunLike.congr_fun hTP.eq x).symm
    have hPy : P (T y) = 0 := by
      have h0 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP_idem.eq, sub_self]
      have hp0 : P ((1 - P) uy) = 0 := by
        simpa only [mul_apply_eq_comp, zero_apply] using DFunLike.congr_fun h0 uy
      have hcomm := DFunLike.congr_fun hTP.eq ((1 - P) uy)
      simp only [mul_apply_eq_comp] at hcomm
      rw [← huy]; change P (T ((1 - P) uy)) = 0; rw [← hcomm, hp0, map_zero]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change P (T (x + y)) = T x; rw [map_add, map_add, hPx, hPy, add_zero]
    · change (1 - P) (T (x + y)) = T y
      rw [sub_apply, one_apply_eq_self, map_add, map_add, hPx, hPy, add_zero, add_sub_cancel_left]
  have hchar_mul : T_cs.toLinearMap.charpoly * T_u.toLinearMap.charpoly = f₁ * f₂ := by
    rw [← LinearMap.charpoly_prodMap, ← hconj, LinearEquiv.charpoly_conj, hmul]
  have haroots_eq : T_cs.toLinearMap.charpoly.aroots ℂ + T_u.toLinearMap.charpoly.aroots ℂ =
      f₁.aroots ℂ + f₂.aroots ℂ := by
    simp only [Polynomial.aroots_def]
    rw [← Polynomial.roots_mul (mul_ne_zero ((LinearMap.charpoly_monic _).map _).ne_zero
        ((LinearMap.charpoly_monic _).map _).ne_zero),
      ← Polynomial.map_mul, hchar_mul, Polynomial.map_mul,
      Polynomial.roots_mul (mul_ne_zero (hf₁.map _).ne_zero (hf₂.map _).ne_zero)]
  have hfilter := congrArg (Multiset.filter (fun μ : ℂ ↦ ‖μ‖ ≤ 1)) haroots_eq
  rw [Multiset.filter_add, Multiset.filter_add,
    Multiset.filter_eq_self.mpr fun μ hμ ↦ hcs_roots μ (Polynomial.mem_aroots.mp hμ).2,
    Multiset.filter_eq_nil.mpr fun μ hμ ↦ not_le.mpr (hu_roots μ (Polynomial.mem_aroots.mp hμ).2),
    add_zero, Multiset.filter_eq_self.mpr fun μ hμ ↦ hr₁ μ (Polynomial.mem_aroots.mp hμ).2,
    Multiset.filter_eq_nil.mpr fun μ hμ ↦ not_le.mpr (hr₂ μ (Polynomial.mem_aroots.mp hμ).2),
    add_zero] at hfilter
  exact ⟨P, hP_idem, hTP, (finrank_eq_of_aroots_eq hfilter).trans hd₁,
    (finrank_eq_of_aroots_eq (add_left_cancel (hfilter ▸ haroots_eq))).trans hd₂,
    hcs_roots, hu_roots⟩

end SpectralProjection

/-! ### Schur + diagonal scaling adapted norms -/

section SchurAdaptedNorm

open Matrix

/-- Unitary-Schur diagonally scaled coordinate map `V →ₗ[ℝ] (Fin k → ℂ)`. -/
noncomputable def schurCoordMap {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (U : Matrix (Fin k) (Fin k) ℂ) (τ : ℝ) :
    V →ₗ[ℝ] (Fin k → ℂ) where
  toFun v i := ((τ⁻¹ ^ (i : ℕ) : ℝ) : ℂ) *
    (star U *ᵥ fun j : Fin k ↦ ((b.equivFun v j : ℝ) : ℂ)) i
  map_add' u v := by
    ext i
    have hadd : (fun j : Fin k ↦ ((b.equivFun (u + v) j : ℝ) : ℂ)) =
        (fun j ↦ ((b.equivFun u j : ℝ) : ℂ)) + fun j ↦ ((b.equivFun v j : ℝ) : ℂ) :=
      funext fun j ↦ by simp only [map_add, Pi.add_apply, Complex.ofReal_add]
    simp only [hadd, Matrix.mulVec_add, Pi.add_apply, mul_add]
  map_smul' c v := by
    ext i
    have hsm : (fun j : Fin k ↦ ((b.equivFun (c • v) j : ℝ) : ℂ)) =
        (c : ℂ) • fun j ↦ ((b.equivFun v j : ℝ) : ℂ) :=
      funext fun j ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      Complex.real_smul]; ring

/-- Left inverse `schurCoordInv : (Fin k → ℂ) →ₗ[ℝ] V` to `Dynamics.schurCoordMap`. -/
noncomputable def schurCoordInv {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (U : Matrix (Fin k) (Fin k) ℂ) (τ : ℝ) :
    (Fin k → ℂ) →ₗ[ℝ] V where
  toFun z := b.equivFun.symm fun j : Fin k ↦
    ((U *ᵥ fun i : Fin k ↦ ((τ ^ (i : ℕ) : ℝ) : ℂ) * z i) j).re
  map_add' z w := by
    have hadd : (fun i : Fin k ↦ ((τ ^ (i : ℕ) : ℝ) : ℂ) * (z + w) i) =
        (fun i : Fin k ↦ ((τ ^ (i : ℕ) : ℝ) : ℂ) * z i) +
          fun i : Fin k ↦ ((τ ^ (i : ℕ) : ℝ) : ℂ) * w i :=
      funext fun i ↦ by dsimp only [Pi.add_apply]; rw [mul_add]
    rw [← map_add b.equivFun.symm]; congr 1; ext j; rw [hadd, Matrix.mulVec_add]; rfl
  map_smul' c z := by
    have hsm : (fun i : Fin k ↦ ((τ ^ (i : ℕ) : ℝ) : ℂ) * (c • z) i) =
        (c : ℂ) • fun i : Fin k ↦ ((τ ^ (i : ℕ) : ℝ) : ℂ) * z i :=
      funext fun i ↦ by dsimp only [Pi.smul_apply]; rw [Complex.real_smul]; ring
    rw [RingHom.id_apply, ← map_smul b.equivFun.symm]; congr 1; ext j
    rw [hsm, Matrix.mulVec_smul]; simp only [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

/-- Left-inverse identity `schurCoordInv b U τ (schurCoordMap b U τ v) = v`. -/
theorem schurCoordInv_schurCoordMap {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) {U : Matrix (Fin k) (Fin k) ℂ}
    (hU : U ∈ unitaryGroup (Fin k) ℂ) {τ : ℝ} (hτ : 0 < τ) (v : V) :
    schurCoordInv b U τ (schurCoordMap b U τ v) = v := by
  have hmul : (fun i : Fin k ↦ ((τ ^ (i : ℕ) : ℝ) : ℂ) * schurCoordMap b U τ v i) =
      star U *ᵥ fun j : Fin k ↦ ((b.equivFun v j : ℝ) : ℂ) := by
    ext i; dsimp only [schurCoordMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hτ.ne', one_pow,
      Complex.ofReal_one, one_mul]
  dsimp only [schurCoordInv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hmul, Matrix.mulVec_mulVec, mem_unitaryGroup_iff.mp hU, Matrix.one_mulVec]
  simp only [Complex.ofReal_re, LinearEquiv.symm_apply_apply]

section AddGroupNormDef

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Schur + diagonal-scaled additive group norm on `V` via `b`, `U`, and `τ > 0`. -/
noncomputable def schurAdaptedAddGroupNorm {k : ℕ} (b : Module.Basis (Fin k) ℝ V)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ unitaryGroup (Fin k) ℂ)
    {τ : ℝ} (hτ : 0 < τ) : AddGroupNorm V where
  toFun v := ‖schurCoordMap b U τ v‖
  map_zero' := by simp
  add_le' u v := by rw [map_add]; exact norm_add_le _ _
  neg' v := by rw [map_neg, norm_neg]
  eq_zero_of_map_eq_zero' v hv :=
    (schurCoordInv_schurCoordMap b hU hτ v).symm.trans (by rw [norm_eq_zero.mp hv, map_zero])

@[simp, grind =]
theorem schurAdaptedAddGroupNorm_apply {k : ℕ} (b : Module.Basis (Fin k) ℝ V)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ unitaryGroup (Fin k) ℂ)
    {τ : ℝ} (hτ : 0 < τ) (v : V) :
    schurAdaptedAddGroupNorm b U hU hτ v = ‖schurCoordMap b U τ v‖ := rfl

/-- Real homogeneity of `Dynamics.schurAdaptedAddGroupNorm`. -/
theorem schurAdaptedAddGroupNorm_smul {k : ℕ} (b : Module.Basis (Fin k) ℝ V)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ unitaryGroup (Fin k) ℂ)
    {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (v : V) :
    schurAdaptedAddGroupNorm b U hU hτ (c • v) = |c| * schurAdaptedAddGroupNorm b U hU hτ v := by
  simp only [schurAdaptedAddGroupNorm_apply, map_smul, norm_smul, Real.norm_eq_abs]

end AddGroupNormDef

section UniformityAndBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Upper norm-equivalence bound `schurAdaptedAddGroupNorm b U hU hτ v ≤ C * ‖v‖`. -/
theorem schurAdaptedAddGroupNorm_le_mul_norm [FiniteDimensional ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U ∈ unitaryGroup (Fin k) ℂ) {τ : ℝ} (hτ : 0 < τ) (v : V) :
    schurAdaptedAddGroupNorm b U hU hτ v ≤ ‖(schurCoordMap b U τ).toContinuousLinearMap‖ * ‖v‖ :=
  (schurCoordMap b U τ).toContinuousLinearMap.le_opNorm v

/-- Lower norm-equivalence bound `‖v‖ ≤ D * schurAdaptedAddGroupNorm b U hU hτ v`. -/
theorem norm_le_mul_schurAdaptedAddGroupNorm {k : ℕ} (b : Module.Basis (Fin k) ℝ V)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ unitaryGroup (Fin k) ℂ)
    {τ : ℝ} (hτ : 0 < τ) (v : V) :
    ‖v‖ ≤ ‖(schurCoordInv b U τ).toContinuousLinearMap‖ *
      schurAdaptedAddGroupNorm b U hU hτ v := by
  conv_lhs => rw [← schurCoordInv_schurCoordMap b hU hτ v]
  exact (schurCoordInv b U τ).toContinuousLinearMap.le_opNorm _

/-- `Dynamics.schurAdaptedAddGroupNorm` induces the original norm uniformity on `V`. -/
theorem uniformity_eq_schurAdaptedAddGroupNorm [FiniteDimensional ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U ∈ unitaryGroup (Fin k) ℂ) {τ : ℝ} (hτ : 0 < τ) :
    𝓤 V = @uniformity V
      (schurAdaptedAddGroupNorm b U hU hτ).toNormedAddCommGroup.toUniformSpace :=
  AddGroupNorm.uniformity_eq_of_le (schurAdaptedAddGroupNorm b U hU hτ)
    (C := ‖(schurCoordMap b U τ).toContinuousLinearMap‖₊)
    (D := ‖(schurCoordInv b U τ).toContinuousLinearMap‖₊)
    (schurAdaptedAddGroupNorm_le_mul_norm b U hU hτ)
    (norm_le_mul_schurAdaptedAddGroupNorm b U hU hτ)

/-- Adapted `NormedAddCommGroup V` preserving the original uniformity, topology, and `+`. -/
noncomputable abbrev schurAdaptedNormedAddCommGroup [FiniteDimensional ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U ∈ unitaryGroup (Fin k) ℂ) {τ : ℝ} (hτ : 0 < τ) : NormedAddCommGroup V :=
  { toAddCommGroup := inferInstanceAs (AddCommGroup V)
    toMetricSpace := ((schurAdaptedAddGroupNorm b U hU hτ).toNormedAddCommGroupOfUniformity
      (uniformity_eq_schurAdaptedAddGroupNorm b U hU hτ)).toMetricSpace
    norm := schurAdaptedAddGroupNorm b U hU hτ, dist_eq := fun _ _ ↦ rfl }

/-- Adapted `NormedSpace ℝ V` instance matching `Dynamics.schurAdaptedNormedAddCommGroup`. -/
@[instance_reducible] noncomputable def schurAdaptedNormedSpace [FiniteDimensional ℝ V] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U ∈ unitaryGroup (Fin k) ℂ) {τ : ℝ} (hτ : 0 < τ) :
    @NormedSpace ℝ V _ (schurAdaptedNormedAddCommGroup b U hU hτ).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ V _ (schurAdaptedNormedAddCommGroup b U hU hτ).toSeminormedAddCommGroup
    (inferInstanceAs (Module ℝ V)) fun c v ↦ by
      rw [Real.norm_eq_abs]; exact (schurAdaptedAddGroupNorm_smul b U hU hτ c v).le

/-- **One-step Schur + diagonal-scaling operator bound**: `N (S v) ≤ (ρ + ε) * N v`. -/
theorem schurAdaptedAddGroupNorm_apply_le {k : ℕ} (b : Module.Basis (Fin k) ℝ V)
    (S : V →L[ℝ] V) (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ unitaryGroup (Fin k) ℂ)
    (htri : (star U * (LinearMap.toMatrix b b (S : V →ₗ[ℝ] V)).map (algebraMap ℝ ℂ) *
      U).IsUpperTriangular) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hdiag : ∀ i : Fin k,
      ‖(star U * (LinearMap.toMatrix b b (S : V →ₗ[ℝ] V)).map (algebraMap ℝ ℂ) * U) i i‖ ≤ ρ)
    (v : V) :
    let R := star U * (LinearMap.toMatrix b b (S : V →ₗ[ℝ] V)).map (algebraMap ℝ ℂ) * U
    let B : ℝ := ∑ i : Fin k, ∑ j : Fin k, ‖R i j‖
    let τ : ℝ := min 1 (ε / (B + 1))
    let hτ : 0 < τ := lt_min zero_lt_one (div_pos hε (by positivity))
    schurAdaptedAddGroupNorm b U hU hτ (S v) ≤
      (ρ + ε) * schurAdaptedAddGroupNorm b U hU hτ v := by
  intro R B τ hτ
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hτ_le_one : τ ≤ 1 := min_le_left _ _; have hτ_le_eps : τ ≤ ε / (B + 1) := min_le_right _ _
  let z := schurCoordMap b U τ v; let coords : Fin k → ℂ := fun j ↦ ((b.equivFun v j : ℝ) : ℂ)
  have hS_coord : (fun j : Fin k ↦ ((b.equivFun (S v) j : ℝ) : ℂ)) =
      (LinearMap.toMatrix b b (S : V →ₗ[ℝ] V)).map (algebraMap ℝ ℂ) *ᵥ coords := by
    ext j
    have hmv : b.equivFun (S v) = LinearMap.toMatrix b b (S : V →ₗ[ℝ] V) *ᵥ b.equivFun v :=
      (LinearMap.toMatrix_mulVec_repr b b (S : V →ₗ[ℝ] V) v).symm
    rw [hmv]; change ((∑ l : Fin k, LinearMap.toMatrix b b (S : V →ₗ[ℝ] V) j l *
      b.equivFun v l : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [coords, Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_mul]
  have hy_rec : (star U *ᵥ coords) = fun j : Fin k ↦ ((τ ^ (j : ℕ) : ℝ) : ℂ) * z j := by
    ext j; dsimp only [z, schurCoordMap, LinearMap.coe_mk, AddHom.coe_mk, coords]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hτ.ne', one_pow,
      Complex.ofReal_one, one_mul]
  have hSv_coord : schurCoordMap b U τ (S v) = fun i : Fin k ↦
      ∑ j : Fin k, ((τ⁻¹ ^ (i : ℕ) * τ ^ (j : ℕ) : ℝ) : ℂ) * R i j * z j := by
    ext i; dsimp only [schurCoordMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hmulR : (star U *ᵥ
        ((LinearMap.toMatrix b b (S : V →ₗ[ℝ] V)).map (algebraMap ℝ ℂ) *ᵥ coords)) =
        R *ᵥ (star U *ᵥ coords) := by
      conv_lhs => rhs; rw [← Matrix.one_mulVec coords, ← mem_unitaryGroup_iff.mp hU]
      simp only [R, ← Matrix.mulVec_mulVec]
    rw [hS_coord, hmulR, hy_rec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]; ring
  rw [schurAdaptedAddGroupNorm_apply, schurAdaptedAddGroupNorm_apply]
  change ‖schurCoordMap b U τ (S v)‖ ≤ (ρ + ε) * ‖z‖
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg z))]
  intro i; rw [hSv_coord]; refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : Fin k, ‖((τ⁻¹ ^ (i : ℕ) * τ ^ (j : ℕ) : ℝ) : ℂ) * R i j * z j‖ ≤
      if j = i then ρ * ‖z‖ else τ * ‖R i j‖ * ‖z‖ := fun j ↦ by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hτ.le) _) (pow_nonneg hτ.le _))]
    rcases lt_trichotomy j i with hji | rfl | hij
    · have h0 : R i j = 0 := htri hji
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne, h0, norm_zero, mul_zero, mul_zero,
        zero_mul]; positivity
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← mul_pow, inv_mul_cancel₀ hτ.ne',
        one_pow, one_mul]
      exact mul_le_mul (hdiag j) (norm_le_pi_norm z j) (norm_nonneg _) hρ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne']
      have hpow : τ⁻¹ ^ (i : ℕ) * τ ^ (j : ℕ) ≤ τ := by
        rw [show (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) by omega, pow_add, ← mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow, one_mul]
        exact (pow_le_pow_of_le_one hτ.le hτ_le_one (by omega)).trans_eq (pow_one τ)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (norm_le_pi_norm z j) (norm_nonneg _) (mul_nonneg hτ.le (norm_nonneg _))
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  have hsplit : (∑ j : Fin k, if j = i then ρ * ‖z‖ else τ * ‖R i j‖ * ‖z‖) =
      ρ * ‖z‖ + ∑ j ∈ Finset.univ.erase i, τ * ‖R i j‖ * ‖z‖ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
  have hsum_le : ∑ j ∈ Finset.univ.erase i, τ * ‖R i j‖ * ‖z‖ ≤
      ∑ j : Fin k, τ * ‖R i j‖ * ‖z‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦ by positivity
  have hrow : ∑ j : Fin k, ‖R i j‖ ≤ B := Finset.single_le_sum
    (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hτB : τ * B ≤ ε := calc
    τ * B ≤ (ε / (B + 1)) * B := mul_le_mul_of_nonneg_right hτ_le_eps hB
    _ = ε * (B / (B + 1)) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
    _ = ε := mul_one ε
  rw [hsplit]
  calc ρ * ‖z‖ + ∑ j ∈ Finset.univ.erase i, τ * ‖R i j‖ * ‖z‖
      ≤ ρ * ‖z‖ + ∑ j : Fin k, τ * ‖R i j‖ * ‖z‖ := add_le_add le_rfl hsum_le
    _ = (ρ + τ * ∑ j : Fin k, ‖R i j‖) * ‖z‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (ρ + τ * B) * ‖z‖ := mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrow hτ.le)) (norm_nonneg _)
    _ ≤ (ρ + ε) * ‖z‖ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hτB) (norm_nonneg _)

/-- Converts `∀ v, N (S v) ≤ C * N v` into `‖S‖ ≤ C` in the adapted norm. -/
theorem opNorm_le_of_schurAdaptedNorm {W : Type*} [instG : NormedAddCommGroup W]
    [instS : NormedSpace ℝ W] (N : AddGroupNorm W)
    (hU : 𝓤 W = @uniformity W N.toNormedAddCommGroup.toUniformSpace)
    (hsmul : ∀ (c : ℝ) (v : W), N (c • v) = |c| * N v)
    (S : W →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C) (hS : ∀ v : W, N (S v) ≤ C * N v) :
    let g : NormedAddCommGroup W :=
      { toAddCommGroup := instG.toAddCommGroup
        toMetricSpace := (N.toNormedAddCommGroupOfUniformity hU).toMetricSpace
        norm := N, dist_eq := fun _ _ ↦ rfl }
    let gs : @NormedSpace ℝ W _ g.toSeminormedAddCommGroup :=
      @NormedSpace.mk ℝ W _ g.toSeminormedAddCommGroup instS.toModule fun c v ↦ by
        rw [Real.norm_eq_abs]; exact (hsmul c v).le
    @norm (W →L[ℝ] W)
      (@ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ W W g g _ _ gs gs _ _).toNorm S ≤ C := by
  intro g gs; let := g; let := gs; exact ContinuousLinearMap.opNorm_le_bound S hC hS

/-- **Existence of a Schur-scaled adapted norm achieving `ρ + ε`**. -/
theorem exists_schurAdaptedNorm [FiniteDimensional ℝ V] (S : V →L[ℝ] V) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hspec : ∀ μ : ℂ, Polynomial.aeval μ (S : V →ₗ[ℝ] V).charpoly = 0 → ‖μ‖ ≤ ρ) :
    ∃ (N : AddGroupNorm V) (_ : 𝓤 V = @uniformity V N.toNormedAddCommGroup.toUniformSpace),
      (∀ (c : ℝ) (v : V), N (c • v) = |c| * N v) ∧ (∀ v : V, N (S v) ≤ (ρ + ε) * N v) := by
  let k := Module.finrank ℝ V; let b : Module.Basis (Fin k) ℝ V := Module.finBasis ℝ V
  let M_ℂ := (LinearMap.toMatrix b b (S : V →ₗ[ℝ] V)).map (algebraMap ℝ ℂ)
  obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M_ℂ
  let R := star U * M_ℂ * U
  have hdiag : ∀ i : Fin k, ‖R i i‖ ≤ ρ := fun i ↦ by
    have hmem : R i i ∈ M_ℂ.charpoly.roots := by
      rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix] at hmem
    exact hspec (R i i) (Polynomial.mem_aroots.mp (by rwa [Polynomial.aroots_def])).2
  let B : ℝ := ∑ i : Fin k, ∑ j : Fin k, ‖R i j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let τ : ℝ := min 1 (ε / (B + 1)); have hτ : 0 < τ := lt_min zero_lt_one (div_pos hε (by linarith))
  exact ⟨schurAdaptedAddGroupNorm b U hU hτ, uniformity_eq_schurAdaptedAddGroupNorm b U hU hτ,
    schurAdaptedAddGroupNorm_smul b U hU hτ,
    fun v ↦ schurAdaptedAddGroupNorm_apply_le b S U hU htri hρ hε hdiag v⟩

end UniformityAndBounds

section CenterStableUnstableAdapted

private lemma aeval_symm_charpoly_eq_zero_of_linearEquiv {V : Type*} [AddCommGroup V]
    [Module ℝ V] [Module.Finite ℝ V] (L : V ≃ₗ[ℝ] V) (z : ℂ)
    (hz : Polynomial.aeval z (L.symm : V →ₗ[ℝ] V).charpoly = 0) :
    z ≠ 0 ∧ Polynomial.aeval z⁻¹ (L : V →ₗ[ℝ] V).charpoly = 0 := by
  have hz_root : ((L.symm : V →ₗ[ℝ] V).baseChange ℂ).charpoly.IsRoot z := by
    rw [LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hz
  obtain ⟨v, hv_eig⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly
    ((L.symm : V →ₗ[ℝ] V).baseChange ℂ) z).mpr hz_root).exists_hasEigenvector
  have hcomp : ((L : V →ₗ[ℝ] V).baseChange ℂ).comp ((L.symm : V →ₗ[ℝ] V).baseChange ℂ) =
      LinearMap.id := by
    change (Module.End.baseChangeHom ℝ ℂ V) (L : V →ₗ[ℝ] V) *
      (Module.End.baseChangeHom ℝ ℂ V) (L.symm : V →ₗ[ℝ] V) = 1
    rw [← map_mul, show (L : V →ₗ[ℝ] V) * (L.symm : V →ₗ[ℝ] V) = 1 from by ext x; simp,
      map_one]
  have hv_eq : v = z • ((L : V →ₗ[ℝ] V).baseChange ℂ) v := by
    calc v = ((L : V →ₗ[ℝ] V).baseChange ℂ) (((L.symm : V →ₗ[ℝ] V).baseChange ℂ) v) := by
          simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
            (LinearMap.congr_fun hcomp v).symm
      _ = z • ((L : V →ₗ[ℝ] V).baseChange ℂ) v := by rw [hv_eig.apply_eq_smul, map_smul]
  have hz_ne : z ≠ 0 := fun hz0 ↦ hv_eig.2 (by rw [hz0, zero_smul] at hv_eq; exact hv_eq)
  have hv_eig' : Module.End.HasEigenvector ((L : V →ₗ[ℝ] V).baseChange ℂ) z⁻¹ v :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by
      calc ((L : V →ₗ[ℝ] V).baseChange ℂ) v
          = z⁻¹ • (z • ((L : V →ₗ[ℝ] V).baseChange ℂ) v) := by
            rw [smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
        _ = z⁻¹ • v := by rw [← hv_eq]), hv_eig.2⟩
  have hz_inv_root : ((L : V →ₗ[ℝ] V).baseChange ℂ).charpoly.IsRoot z⁻¹ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly ((L : V →ₗ[ℝ] V).baseChange ℂ) z⁻¹).mp
      (Module.End.hasEigenvalue_of_hasEigenvector hv_eig')
  rw [LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    at hz_inv_root
  exact ⟨hz_ne, hz_inv_root⟩

/-- **Simultaneous Schur-adapted norms on the center-stable and unstable subspaces** of an
automorphism `T : E ≃L[ℝ] E`, giving `α * (1 + δ) < 1`, `N_cs (T_cs x) ≤ (1 + δ) * N_cs x`, and
`N_u (T_u⁻¹ y) ≤ α * N_u y`. -/
theorem exists_centerStableUnstableAdaptedNorms {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T : E ≃L[ℝ] E) :
    ∃ (P : E →L[ℝ] E), IsIdempotentElem P ∧ ∃ (hTP : Commute (T : E →L[ℝ] E) P)
      (N_cs : AddGroupNorm (LinearMap.range (P : E →ₗ[ℝ] E)))
      (_ : 𝓤 (LinearMap.range (P : E →ₗ[ℝ] E)) =
        @uniformity _ N_cs.toNormedAddCommGroup.toUniformSpace)
      (N_u : AddGroupNorm (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)))
      (_ : 𝓤 (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) =
        @uniformity _ N_u.toNormedAddCommGroup.toUniformSpace)
      (δ α : ℝ), 0 < δ ∧ 0 < α ∧ α < 1 ∧ α * (1 + δ) < 1 ∧
      Module.finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) =
        centerStableRootCount (T : E →ₗ[ℝ] E) ∧
      (∀ (c : ℝ) (x : LinearMap.range (P : E →ₗ[ℝ] E)), N_cs (c • x) = |c| * N_cs x) ∧
      (∀ (c : ℝ) (y : LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)),
        N_u (c • y) = |c| * N_u y) ∧
      (∀ x : LinearMap.range (P : E →ₗ[ℝ] E),
        N_cs (restrictIdempotentCLM (T : E →L[ℝ] E) P hTP x) ≤ (1 + δ) * N_cs x) ∧
      (∀ y : LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E),
        N_u ((restrictIdempotentCLE T (1 - P)
          (Commute.sub_right (Commute.one_right _) hTP)).symm y) ≤ α * N_u y) := by
  classical
  obtain ⟨P, hP, hTP, hdim_cs, _, hcs_spec, hu_spec⟩ :=
    exists_centerStable_splitting (T : E →L[ℝ] E)
  have hT1P : Commute (T : E →L[ℝ] E) (1 - P) := Commute.sub_right (Commute.one_right _) hTP
  let T_cs := restrictIdempotentCLM (T : E →L[ℝ] E) P hTP
  let T_u_cle := restrictIdempotentCLE T (1 - P) hT1P
  let T_u_inv : LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) →L[ℝ]
      LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) := (T_u_cle.symm : _ →L[ℝ] _)
  have hinv_lm : T_u_inv.toLinearMap = (T_u_cle.toLinearEquiv.symm :
      LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) →ₗ[ℝ]
        LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) := rfl
  have hu_inv_spec : ∀ z : ℂ, Polynomial.aeval z T_u_inv.toLinearMap.charpoly = 0 →
      ‖z‖ < 1 := fun z hz ↦ by
    rw [hinv_lm] at hz
    obtain ⟨hz_ne, hz_inv⟩ :=
      aeval_symm_charpoly_eq_zero_of_linearEquiv T_u_cle.toLinearEquiv z hz
    have hgt : 1 < ‖z⁻¹‖ := hu_spec z⁻¹ hz_inv
    rw [norm_inv] at hgt; exact (one_lt_inv₀ (norm_pos_iff.mpr hz_ne)).mp hgt
  let s : Finset ℂ := (T_u_inv.toLinearMap.charpoly.aroots ℂ).toFinset
  have hrho : ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧
      ∀ z : ℂ, Polynomial.aeval z T_u_inv.toLinearMap.charpoly = 0 → ‖z‖ ≤ ρ₀ := by
    by_cases hne : s.Nonempty
    · refine ⟨s.sup' hne fun z ↦ ‖z‖, ?_, ?_, fun z hz ↦ ?_⟩
      · obtain ⟨z₀, hz₀⟩ := hne; exact (norm_nonneg z₀).trans (Finset.le_sup' _ hz₀)
      · rw [Finset.sup'_lt_iff]
        exact fun z hz ↦ hu_inv_spec z (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hz)).2
      · exact Finset.le_sup' (fun w ↦ ‖w‖) (Multiset.mem_toFinset.mpr
          (Polynomial.mem_aroots.mpr ⟨(LinearMap.charpoly_monic _).ne_zero, hz⟩))
    · refine ⟨0, le_rfl, zero_lt_one, fun z hz ↦ absurd ⟨z, Multiset.mem_toFinset.mpr
        (Polynomial.mem_aroots.mpr ⟨(LinearMap.charpoly_monic _).ne_zero, hz⟩)⟩ hne⟩
  obtain ⟨ρ₀, hρ₀_nonneg, hρ₀_lt, hρ₀_spec⟩ := hrho
  let ε_u : ℝ := (1 - ρ₀) / 2; have hε_u : 0 < ε_u := div_pos (sub_pos.mpr hρ₀_lt) two_pos
  let α : ℝ := ρ₀ + ε_u; have hα_pos : 0 < α := add_pos_of_nonneg_of_pos hρ₀_nonneg hε_u
  have hα_lt : α < 1 := by dsimp only [α, ε_u]; linarith
  let δ : ℝ := (1 - α) / (2 * α)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hα_lt) (mul_pos two_pos hα_pos)
  have hαδ_lt : α * (1 + δ) < 1 := by
    have hmul : α * (1 + δ) = (1 + α) / 2 := by dsimp only [δ]; field_simp [hα_pos.ne']; ring
    linarith
  obtain ⟨N_cs, hU_cs, hsmul_cs, hT_cs_bd⟩ :=
    exists_schurAdaptedNorm T_cs zero_le_one hδ_pos hcs_spec
  obtain ⟨N_u, hU_u, hsmul_u, hT_u_bd⟩ :=
    exists_schurAdaptedNorm T_u_inv hρ₀_nonneg hε_u hρ₀_spec
  exact ⟨P, hP, hTP, N_cs, hU_cs, N_u, hU_u, δ, α, hδ_pos, hα_pos, hα_lt, hαδ_lt,
    hdim_cs, hsmul_cs, hsmul_u, hT_cs_bd, hT_u_bd⟩

end CenterStableUnstableAdapted

end SchurAdaptedNorm

/-! ### Concrete `[Nontrivial]` splitting and shear sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` splitting witness for `T_d (x₀, x₁) = (x₀, 2 * x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem diagOneTwoSplitting_witness :
    let T_d : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 2 * x 1)
        invFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else (2 : ℝ)⁻¹ * x 1)
        left_inv := fun x ↦ by ext i; fin_cases i <;> simp
        right_inv := fun x ↦ by ext i; fin_cases i <;> simp
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring
        continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
              one_ne_zero, ↓reduceIte] <;> fun_prop)
        continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
              one_ne_zero, ↓reduceIte] <;> fun_prop) }
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    (T_d : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - 2) ∧
    centerStableRootCount (T_d : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 ∧
    ∃ (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsIdempotentElem P ∧
      ∃ (hTP : Commute (T_d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) P)
        (N_cs : AddGroupNorm (LinearMap.range P.toLinearMap))
        (N_u : AddGroupNorm (LinearMap.range (1 - P).toLinearMap))
        (δ α : ℝ),
        𝓤 (LinearMap.range P.toLinearMap) =
          @uniformity _ N_cs.toNormedAddCommGroup.toUniformSpace ∧
        𝓤 (LinearMap.range (1 - P).toLinearMap) =
          @uniformity _ N_u.toNormedAddCommGroup.toUniformSpace ∧
        0 < δ ∧ 0 < α ∧ α < 1 ∧ α * (1 + δ) < 1 ∧
        Module.finrank ℝ (LinearMap.range P.toLinearMap) = 1 ∧
        Module.finrank ℝ (LinearMap.range (1 - P).toLinearMap) = 1 ∧
        (∀ (c : ℝ) (x : LinearMap.range P.toLinearMap), N_cs (c • x) = |c| * N_cs x) ∧
        (∀ (c : ℝ) (y : LinearMap.range (1 - P).toLinearMap), N_u (c • y) = |c| * N_u y) ∧
        (∀ x : LinearMap.range P.toLinearMap,
          N_cs (restrictIdempotentCLM
            (T_d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) P hTP x) ≤
              (1 + δ) * N_cs x) ∧
        (∀ y : LinearMap.range (1 - P).toLinearMap,
          N_u ((restrictIdempotentCLE T_d (1 - P)
            (Commute.sub_right (Commute.one_right _) hTP)).symm y) ≤ α * N_u y) := by
  intro T_d
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℝ) else 2) else 0
  have hchar : (T_d : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - 2) := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.charpoly_toMatrix
      (T_d : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis
        (T_d : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, T_d, A, b, EuclideanSpace.basisFun_apply]
    rw [hmat, Matrix.charpoly_fin_two]
    simp [A, Matrix.trace, Matrix.det_fin_two, map_add, map_ofNat]; ring
  have hcnt : centerStableRootCount
      (T_d : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
    classical
    have hmap : ((Polynomial.X - 1) * (Polynomial.X - 2) : Polynomial ℝ).map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (2 : ℂ)) := by
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_ofNat, Polynomial.C_1, map_ofNat]
    rw [centerStableRootCount, hchar, Polynomial.aroots_def, hmap,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        (Polynomial.X_sub_C_ne_zero 2)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [norm_one]
  obtain ⟨P, hP, hTP, N_cs, hU_cs, N_u, hU_u, δ, α, hδ, hα, hα1, hαδ, hdim, hsm_cs, hsm_u,
      hT_cs, hT_u⟩ := exists_centerStableUnstableAdaptedNorms T_d
  have hdim_sum : Module.finrank ℝ (LinearMap.range P.toLinearMap) +
      Module.finrank ℝ (LinearMap.range (1 - P).toLinearMap) = 2 := by
    rw [← Module.finrank_prod, (idempotentSplittingCLE P hP).toLinearEquiv.finrank_eq.symm,
      finrank_euclideanSpace_fin]
  refine ⟨inferInstance, hchar, hcnt, P, hP, hTP, N_cs, N_u, δ, α, hU_cs, hU_u, hδ, hα, hα1, hαδ,
    by omega, by omega, hsm_cs, hsm_u, hT_cs, hT_u⟩

/-- **Shear sharpness witness**: `S(x₀, x₁) = (x₀ + x₁, x₁)` has all complex eigenvalues `1`,
fails `‖S‖ ≤ 1 + δ` in the sup norm for `δ < 1`, yet satisfies `N (S v) ≤ (1 + δ) * N v` in a
Schur-scaled adapted norm for every `δ > 0`. -/
theorem shearTwo_eigenvalues_and_schur_witness :
    let S : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x i ↦ if i = 0 then x 0 + x 1 else x 1
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring
        cont := continuous_pi fun i ↦ by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
            one_ne_zero, ↓reduceIte]
          · fun_prop
          · fun_prop }
    Nontrivial (Fin 2 → ℝ) ∧
    (∀ μ : ℂ, Polynomial.aeval μ (S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).charpoly = 0 →
      ‖μ‖ ≤ 1) ∧
    (∀ δ : ℝ, δ < 1 → ¬ ‖S‖ ≤ 1 + δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ (N : AddGroupNorm (Fin 2 → ℝ))
      (_ : 𝓤 (Fin 2 → ℝ) = @uniformity (Fin 2 → ℝ) N.toNormedAddCommGroup.toUniformSpace),
      ∀ v : Fin 2 → ℝ, N (S v) ≤ (1 + δ) * N v) := by
  intro S
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ℝ) else if j = 1 then 1 else 0
  have hchar : (S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).charpoly = (Polynomial.X - 1) ^ 2 := by
    let b := Pi.basisFun ℝ (Fin 2)
    rw [← LinearMap.charpoly_toMatrix (S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) b]
    have hmat : LinearMap.toMatrix b b (S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, A, b]
    rw [hmat, Matrix.charpoly_fin_two]; simp [A, Matrix.trace, Matrix.det_fin_two, sq]; ring
  have hspec : ∀ μ : ℂ,
      Polynomial.aeval μ (S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).charpoly = 0 → ‖μ‖ ≤ 1 := by
    intro μ hμ
    rw [hchar, map_pow, map_sub, Polynomial.aeval_X, map_one, pow_eq_zero_iff (by decide)] at hμ
    rw [sub_eq_zero.mp hμ, norm_one]
  refine ⟨inferInstance, hspec, ?_, ?_⟩
  · intro δ hδ hle
    let v : Fin 2 → ℝ := fun _ ↦ 1
    have hSv : 2 ≤ ‖S v‖ := by
      have h0 : ‖S v 0‖ = 2 := by change ‖(1 : ℝ) + 1‖ = 2; norm_num
      exact h0 ▸ norm_le_pi_norm (S v) 0
    have hbd := S.le_opNorm v; rw [show ‖v‖ = 1 by simp [v], mul_one] at hbd; linarith
  · intro δ hδ; obtain ⟨N, hU, _, hS⟩ := exists_schurAdaptedNorm S zero_le_one hδ hspec
    exact ⟨N, hU, hS⟩

end Witnesses

end Dynamics
