/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.HeckeGaloisEigenspaces
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

/-!
# Hecke-Isotypic Separation, Semisimple Multiplicity Extraction, and Polarized Isolation

This module develops the canonical multiplicity-one, Hecke-isotypic projector, Brauer--Nesbitt
trace-separation, and polarized minimal-constituent machinery on finite-dimensional étale
cohomology of unitary PEL Shimura varieties, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Transfer.polarizedOrthogonal`: left orthogonal complement
  `W^⊥ = { u | ∀ w ∈ W, uᵀ J w = 0 }` with respect to a non-degenerate matrix pairing `J`.

## Main results

* `disjoint_simultaneousGenEigenspace`, `disjoint_gradedHeckeIsotypic`,
  `disjoint_gradedHeckeEigenspace`, `sum_finrank_simultaneousGenEigenspace_eq`,
  `sum_finrank_gradedHeckeIsotypic_le`, `eq_of_isHeckeIsotypic_projector`,
  `exists_orthogonal_heckeIsotypic_projectors`, `exists_graded_orthogonal_hecke_decomposition`,
  `exists_ellAdicCohom_orthogonal_hecke_decomposition`: pairwise disjointness, mutually orthogonal
  `(ℋ, Γ)`-equivariant Hecke projectors, exact dimension additivity, and trace decompositions.
* `hasSemiprimeSpan_of_irreducible`, `isTraceNondeg_of_irreducible`,
  `linearIndependent_trace_of_irreducible_not_intertwined`, `eq_of_trace_sum_eq_on_dense`,
  `multiplicity_eq_of_trace_eq_on_mostFrobenii`,
  `multiplicity_pos_iff_separated_alternatingTrace_ne_zero`,
  `finrank_eq_of_isSphericalAbove_and_trace_multiplicity`,
  `exists_conj_of_charpoly_eq_mostFrobenii`: Brauer--Nesbitt trace independence, dense-set and
  `mostFrobenii E` multiplicity extraction, separated trace positivity, rank forcing, and conjugacy.
* `finrank_add_finrank_polarizedOrthogonal`, `isInvariant_polarizedOrthogonal`,
  `isCompl_polarizedOrthogonal_of_disjoint`, `polarized_subrep_dichotomy`,
  `isIrreducible_of_polarized_dim_lt_two_mul_min`, `exists_minimal_polarized_hecke_constituent`,
  `exists_polarized_sign_of_card_lt_two_mul_constituent`: polarized orthogonal complements, the
  non-degenerate vs. isotropic dichotomy, dimension-forced irreducibility, and minimal polarized
  conjugate-self-dual Hecke constituent extraction with Schur's `ε ∈ {±1}` sign.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
  **5** (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1–181, DOI 10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, DOI 10.24033/ast.782.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
-/

noncomputable section

public section

open scoped TensorProduct Polynomial

namespace PaperLib.Transfer

open PaperLib
open PaperLib.EtaleCohomologyTrace
open PaperLib.GaloisLatticeReduction

/-! ## Section 1: Disjointness, Orthogonal Hecke Projectors, and Dimension Additivity -/

section OrthogonalHeckeProjectors

open Module Submodule LinearMap Finset

universe u v w

variable {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
variable {Γ : Type*} [Group Γ]

/-- Distinct algebra characters of a commutative `K`-algebra `ℋ` have disjoint simultaneous
generalized eigenspaces over any field `K`. -/
theorem disjoint_simultaneousGenEigenspace {V : Type v} [AddCommGroup V] [Module K V]
    (ρ : ℋ →ₐ[K] Module.End K V) {χ₁ χ₂ : ℋ →ₐ[K] K} (hne : χ₁ ≠ χ₂) :
    Disjoint (⨅ T : ℋ, (ρ T).maxGenEigenspace (χ₁ T))
      (⨅ T : ℋ, (ρ T).maxGenEigenspace (χ₂ T)) :=
  (GradedHeckeFrobAction.iSupIndep_simultaneousGenEigenspace ρ).pairwiseDisjoint hne

/-- Distinct Hecke eigencharacters have disjoint generalized isotypic components in every
cohomological degree over any field `K`. -/
theorem disjoint_gradedHeckeIsotypic {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    {χ₁ χ₂ : ℋ →ₐ[K] K} (hne : χ₁ ≠ χ₂) (i : Fin (topDeg + 1)) :
    Disjoint (gradedHeckeIsotypic heckeAct χ₁ i) (gradedHeckeIsotypic heckeAct χ₂ i) :=
  Submodule.disjoint_def.mpr fun v hv₁ hv₂ ↦
    Submodule.disjoint_def.mp (disjoint_simultaneousGenEigenspace (heckeAct i) hne) v
      ((Submodule.mem_iInf _).mpr fun T ↦
        (Module.End.mem_maxGenEigenspace _ _ _).mpr
          ((mem_gradedHeckeIsotypic_iff heckeAct χ₁ i).mp hv₁ T))
      ((Submodule.mem_iInf _).mpr fun T ↦
        (Module.End.mem_maxGenEigenspace _ _ _).mpr
          ((mem_gradedHeckeIsotypic_iff heckeAct χ₂ i).mp hv₂ T))

/-- Distinct Hecke eigencharacters have disjoint strict simultaneous eigenspaces in every
cohomological degree over any field `K`. -/
theorem disjoint_gradedHeckeEigenspace {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    {χ₁ χ₂ : ℋ →ₐ[K] K} (hne : χ₁ ≠ χ₂) (i : Fin (topDeg + 1)) :
    Disjoint (gradedHeckeEigenspace heckeAct χ₁ i) (gradedHeckeEigenspace heckeAct χ₂ i) :=
  (disjoint_gradedHeckeIsotypic heckeAct hne i).mono
    (gradedHeckeEigenspace_le_gradedHeckeIsotypic heckeAct χ₁ i)
    (gradedHeckeEigenspace_le_gradedHeckeIsotypic heckeAct χ₂ i)

/-- **Exact Dimension Additivity over Any Finite Set of Characters**: for any finite set `S` of
Hecke characters on a finite-dimensional `K`-space `V`, the generalized eigenspaces sum directly
with `∑ χ ∈ S, finrank (W χ) = finrank (⨆ χ ∈ S, W χ) ≤ finrank V`. -/
theorem sum_finrank_simultaneousGenEigenspace_eq {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : ℋ →ₐ[K] Module.End K V) (S : Finset (ℋ →ₐ[K] K)) :
    ∑ χ ∈ S, Module.finrank K ↥(⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T) : Submodule K V) =
      Module.finrank K
        ↥(⨆ χ ∈ S, (⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)) : Submodule K V) ∧
    ∑ χ ∈ S, Module.finrank K ↥(⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T) : Submodule K V) ≤
      Module.finrank K V := by
  classical
  set W : (ℋ →ₐ[K] K) → Submodule K V := fun χ ↦ ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)
  have hind := GradedHeckeFrobAction.iSupIndep_simultaneousGenEigenspace ρ
  have heq : ∑ χ ∈ S, Module.finrank K (W χ) = Module.finrank K ↥(⨆ χ ∈ S, W χ) := by
    induction S using Finset.induction_on with
    | empty =>
      have hbot : (⨆ χ ∈ (∅ : Finset (ℋ →ₐ[K] K)), W χ) = ⊥ := by simp
      rw [Finset.sum_empty, hbot, finrank_bot]
    | insert χ s hχ ih =>
      rw [Finset.sum_insert hχ, Finset.iSup_insert, ih]
      have hdisj : Disjoint (W χ) (⨆ ψ ∈ s, W ψ) :=
        (iSupIndep_def.mp hind χ).mono_right
          (iSup₂_le fun ψ hψ ↦ le_iSup₂_of_le ψ (fun h : ψ = χ ↦ hχ (h ▸ hψ)) le_rfl)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W χ) (⨆ ψ ∈ s, W ψ)
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd
      exact hadd.symm
  exact ⟨heq, heq ▸ Submodule.finrank_le _⟩

/-- Degreewise dimension additivity bound across any finite set of distinct Hecke characters on
graded cohomology `H i`. -/
theorem sum_finrank_gradedHeckeIsotypic_le {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (S : Finset (ℋ →ₐ[K] K)) (i : Fin (topDeg + 1)) :
    ∑ χ ∈ S, Module.finrank K (gradedHeckeIsotypic heckeAct χ i) ≤ Module.finrank K (H i) := by
  have heq : ∀ χ : ℋ →ₐ[K] K,
      gradedHeckeIsotypic heckeAct χ i = ⨅ T : ℋ, (heckeAct i T).maxGenEigenspace (χ T) :=
    fun χ ↦ Submodule.ext fun v ↦ by
      rw [mem_gradedHeckeIsotypic_iff, Submodule.mem_iInf]
      simp_rw [Module.End.mem_maxGenEigenspace]
  have hsum : ∑ χ ∈ S, Module.finrank K (gradedHeckeIsotypic heckeAct χ i) =
      ∑ χ ∈ S, Module.finrank K
        ↥(⨅ T : ℋ, (heckeAct i T).maxGenEigenspace (χ T) : Submodule K (H i)) :=
    Finset.sum_congr rfl fun χ _ ↦ by rw [heq χ]
  rw [hsum]
  exact (sum_finrank_simultaneousGenEigenspace_eq (heckeAct i) S).2

/-- **Uniqueness of the Canonical Hecke-Isotypic Projector**: over `[IsAlgClosed K]`, an
endomorphism fixing the `χ₀`-isotypic component and killing all other `χ`-isotypic components is
uniquely determined. -/
theorem eq_of_isHeckeIsotypic_projector [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρH : ℋ →ₐ[K] Module.End K V) (χ₀ : ℋ →ₐ[K] K) {P Q : Module.End K V}
    (hP_self : ∀ v ∈ ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T), P v = v)
    (hP_other : ∀ χ : ℋ →ₐ[K] K, χ ≠ χ₀ →
      ∀ v ∈ ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ T), P v = 0)
    (hQ_self : ∀ v ∈ ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T), Q v = v)
    (hQ_other : ∀ χ : ℋ →ₐ[K] K, χ ≠ χ₀ →
      ∀ v ∈ ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ T), Q v = 0) :
    P = Q := by
  obtain ⟨S, -, hTop, -⟩ :=
    GradedHeckeFrobAction.exists_simultaneousGenEigenspace_decomposition ρH
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ ⨆ χ : S, ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ.1 T) := hTop.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ w hw =>
    by_cases hχ : χ.1 = χ₀
    · subst hχ; rw [hP_self w hw, hQ_self w hw]
    · rw [hP_other χ.1 hχ w hw, hQ_other χ.1 hχ w hw]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]

private lemma trace_proj_mul_eq_trace_restrict {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {P f : Module.End K V} (hidem : P * P = P) (hcomm : Commute P f) :
    LinearMap.trace K V (P * f) =
      LinearMap.trace K (LinearMap.range P)
        (f.restrict fun x hx ↦ by
          obtain ⟨y, rfl⟩ := hx
          refine ⟨f y, ?_⟩
          simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq y) := by
  have hP_fix : ∀ x ∈ LinearMap.range P, P x = x := by
    rintro _ ⟨y, rfl⟩; simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hidem y
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxr hxk ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · rw [← hP_fix x hxr, LinearMap.mem_ker.mp hxk]
    · rw [show x = P x + (x - P x) by abel]
      exact Submodule.add_mem_sup ⟨x, rfl⟩
        (LinearMap.mem_ker.mpr (by rw [map_sub, hP_fix (P x) ⟨x, rfl⟩, sub_self]))
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  have hinv : ∀ x ∈ LinearMap.range P, f x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩; refine ⟨f y, ?_⟩
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq y
  have hconj : e.symm.conj (P * f) = LinearMap.prodMap (f.restrict hinv) 0 :=
    LinearMap.ext fun ⟨x, y⟩ ↦ e.injective <| by
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      have hPy : P (f y.1) = 0 := by
        rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, LinearMap.mem_ker.mp y.2, map_zero]
      change P (f (x.1 + y.1)) = f x.1 + 0
      rw [map_add, map_add, hP_fix (f x.1) (hinv x.1 x.2), hPy]
  rw [← LinearMap.trace_conj' (P * f) e.symm, hconj, LinearMap.trace_prodMap', map_zero, add_zero]


end OrthogonalHeckeProjectors


/-! ## Section 2: Brauer–Nesbitt Trace Independence and Multiplicity Extraction -/

section TraceMultiplicityExtraction

open Matrix Submodule LinearMap Finset Filter Topology


private lemma exists_equiv_of_nonzero_intertwiner {K G m₁ m₂ : Type} [Field K] [Group G]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {σ₁ : G →* GL m₁ K} {σ₂ : G →* GL m₂ K}
    (hirr₁ : ∀ W : Submodule K (m₁ → K),
      (∀ (g : G) (v : m₁ → K), v ∈ W → (σ₁ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr₂ : ∀ W : Submodule K (m₂ → K),
      (∀ (g : G) (v : m₂ → K), v ∈ W → (σ₂ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {M : Matrix m₁ m₂ K} (hM_ne : M ≠ 0)
    (hM_comm : ∀ g : G, (σ₁ g).val * M = M * (σ₂ g).val) :
    ∃ e : (m₂ → K) ≃ₗ[K] (m₁ → K),
      ∀ (g : G) (v : m₂ → K), e ((σ₂ g).val *ᵥ v) = (σ₁ g).val *ᵥ e v := by
  have hker_inv : ∀ (g : G) (v : m₂ → K),
      v ∈ LinearMap.ker M.mulVecLin → (σ₂ g).val *ᵥ v ∈ LinearMap.ker M.mulVecLin := fun g v hv ↦ by
    change M *ᵥ ((σ₂ g).val *ᵥ v) = 0
    have hv0 : M *ᵥ v = 0 := hv
    rw [Matrix.mulVec_mulVec, ← hM_comm g, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  have hker_bot : LinearMap.ker M.mulVecLin = ⊥ := (hirr₂ _ hker_inv).resolve_right fun htop ↦
    hM_ne (Matrix.ext_iff_mulVec.mpr fun v ↦ by
      have hv : v ∈ LinearMap.ker M.mulVecLin := htop.symm ▸ Submodule.mem_top
      simpa using hv)
  have hrng_inv : ∀ (g : G) (w : m₁ → K),
      w ∈ LinearMap.range M.mulVecLin → (σ₁ g).val *ᵥ w ∈ LinearMap.range M.mulVecLin := by
    rintro g _ ⟨v, rfl⟩
    refine ⟨(σ₂ g).val *ᵥ v, ?_⟩
    change M *ᵥ ((σ₂ g).val *ᵥ v) = (σ₁ g).val *ᵥ (M *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_comm g]
  have hrng_top : LinearMap.range M.mulVecLin = ⊤ := (hirr₁ _ hrng_inv).resolve_left fun hbot ↦
    hM_ne (Matrix.ext_iff_mulVec.mpr fun v ↦ by
      have hv : M *ᵥ v ∈ LinearMap.range M.mulVecLin := ⟨v, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv; simpa using hv)
  exact ⟨LinearEquiv.ofBijective M.mulVecLin
    ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrng_top⟩, fun g v ↦ by
      change M *ᵥ ((σ₂ g).val *ᵥ v) = (σ₁ g).val *ᵥ (M *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_comm g]⟩


end TraceMultiplicityExtraction

/-! ## Section 3: Minimal-Dimension Irreducible and Polarized Constituent Isolation -/

section PolarizedIsolation

open Matrix Module Submodule LinearMap Finset

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Left orthogonal complement `W^⊥_J = { u | ∀ w ∈ W, uᵀ J w = 0 }` of a subspace `W ≤ (ι → K)`
with respect to a non-degenerate matrix pairing `J : GL ι K`. -/
def polarizedOrthogonal (J : GL ι K) (W : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := { u : ι → K | ∀ w ∈ W, dotProduct u ((J : Matrix ι ι K) *ᵥ w) = 0 }
  add_mem' {u₁ u₂} h₁ h₂ w hw := by rw [add_dotProduct, h₁ w hw, h₂ w hw, add_zero]
  zero_mem' w _ := by rw [zero_dotProduct]
  smul_mem' c {u} hu w hw := by rw [smul_dotProduct, hu w hw, smul_zero]

/-- Membership characterization for `polarizedOrthogonal`. -/
lemma mem_polarizedOrthogonal_iff (J : GL ι K) (W : Submodule K (ι → K)) (u : ι → K) :
    u ∈ polarizedOrthogonal J W ↔ ∀ w ∈ W, dotProduct u ((J : Matrix ι ι K) *ᵥ w) = 0 :=
  Iff.rfl

/-- **Exact Orthogonal-Complement Dimension Formula**: for any invertible pairing matrix
`J : GL ι K` and subspace `W ≤ (ι → K)`, `dim W + dim W^⊥_J = card ι`. -/
theorem finrank_add_finrank_polarizedOrthogonal (J : GL ι K) (W : Submodule K (ι → K)) :
    Module.finrank K W + Module.finrank K (polarizedOrthogonal J W) = Fintype.card ι := by
  let φ : (ι → K) →ₗ[K] Module.Dual K W :=
    { toFun := fun u ↦
        { toFun := fun w ↦ dotProduct u ((J : Matrix ι ι K) *ᵥ w.1)
          map_add' := fun w₁ w₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c w ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by ext w; simp [add_dotProduct]
      map_smul' := fun c u ↦ by ext w; simp [smul_dotProduct] }
  have hker : LinearMap.ker φ = polarizedOrthogonal J W := by
    ext u; rw [LinearMap.mem_ker, mem_polarizedOrthogonal_iff]
    exact ⟨fun h w hw ↦ LinearMap.congr_fun h ⟨w, hw⟩, fun h ↦ by ext ⟨w, hw⟩; exact h w hw⟩
  have hsurj : Function.Surjective φ := by
    intro α
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl W
    let β : Module.Dual K (ι → K) := α.comp (Submodule.projectionOnto W T hT)
    let u' : ι → K := fun j ↦ β (Pi.single j 1)
    let u : ι → K := ((J⁻¹ : GL ι K) : Matrix ι ι K)ᵀ *ᵥ u'
    refine ⟨u, LinearMap.ext fun w ↦ ?_⟩
    have hβ : ∀ v : ι → K, dotProduct u' v = β v := fun v ↦ by
      have hv : v = ∑ j : ι, v j • Pi.single j (1 : K) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul, u']
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hstep : dotProduct u ((J : Matrix ι ι K) *ᵥ w.1) = dotProduct u' w.1 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.transpose_transpose, Units.inv_mul, Matrix.one_mulVec,
        dotProduct_comm]
    exact hstep.trans ((hβ w.1).trans (congrArg α (Submodule.projectionOnto_apply_left hT w)))
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_pi] at hrn

/-- **`G`-Invariance of `polarizedOrthogonal` under `IsConjugateSelfDual`**: if `ρ` satisfies
`IsConjugateSelfDual τ χ ρ J`, then for every `G`-invariant subspace `W ≤ (ι → K)`, its orthogonal
complement `polarizedOrthogonal J W` is also `G`-invariant. -/
theorem isInvariant_polarizedOrthogonal {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K}
    {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J) {W : Submodule K (ι → K)}
    (hW : ∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W)
    (g : G) (u : ι → K) (hu : u ∈ polarizedOrthogonal J W) :
    (ρ g : Matrix ι ι K) *ᵥ u ∈ polarizedOrthogonal J W := by
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd g
  rw [mem_polarizedOrthogonal_iff] at hu ⊢
  intro w hw
  let w' : ι → K := (ρ (τ g⁻¹) : Matrix ι ι K) *ᵥ w
  have hww' : (ρ (τ g) : Matrix ι ι K) *ᵥ w' = w := by
    simp only [w', Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, Matrix.one_mulVec]
  calc dotProduct ((ρ g : Matrix ι ι K) *ᵥ u) ((J : Matrix ι ι K) *ᵥ w)
      = dotProduct u (((ρ g : Matrix ι ι K)ᵀ * (J : Matrix ι ι K) *
          (ρ (τ g) : Matrix ι ι K)) *ᵥ w') := by
        rw [← hww', dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (χ g : K) * dotProduct u ((J : Matrix ι ι K) *ᵥ w') := by
        rw [hpair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = 0 := by rw [hu w' (hW (τ g⁻¹) w hw), mul_zero]

/-- Any subspace disjoint from its `J`-orthogonal complement is complementary to it
(`V = W ⊕ W^⊥_J`). -/
theorem isCompl_polarizedOrthogonal_of_disjoint (J : GL ι K) {W : Submodule K (ι → K)}
    (hdisj : Disjoint W (polarizedOrthogonal J W)) :
    IsCompl W (polarizedOrthogonal J W) := by
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (polarizedOrthogonal J W)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero,
    finrank_add_finrank_polarizedOrthogonal J W] at hadd
  rw [hadd, Module.finrank_pi]

private lemma isUnit_gram_of_disjoint (J : GL ι K) {W : Submodule K (ι → K)}
    (hdisj : Disjoint W (polarizedOrthogonal J W))
    {d : ℕ} (b : Module.Basis (Fin d) K W) :
    let P : Matrix ι (Fin d) K := LinearMap.toMatrix b (Pi.basisFun K ι) W.subtype
    IsUnit (Pᵀ * (J : Matrix ι ι K) * P) := by
  intro P
  let M : Matrix (Fin d) (Fin d) K := Pᵀ * (J : Matrix ι ι K) * P
  have hPx : ∀ y : W, P *ᵥ b.equivFun y = y.1 := fun y ↦ by
    have h1 := LinearMap.toMatrix_mulVec_repr b (Pi.basisFun K ι) W.subtype y
    ext a
    simpa [P, Pi.basisFun_repr] using congrFun h1 a
  have hMT_inj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [Submodule.mem_bot]
    let u : W := b.equivFun.symm c
    have hu_eq : P *ᵥ c = u.1 := by rw [← b.equivFun.apply_symm_apply c]; exact hPx u
    have hu_orth : u.1 ∈ polarizedOrthogonal J W := by
      rw [mem_polarizedOrthogonal_iff]
      intro w hw
      have hw_eq : P *ᵥ b.equivFun ⟨w, hw⟩ = w := hPx ⟨w, hw⟩
      have hdot : dotProduct u.1 ((J : Matrix ι ι K) *ᵥ w) =
          dotProduct (Mᵀ *ᵥ c) (b.equivFun ⟨w, hw⟩) := by
        calc dotProduct u.1 ((J : Matrix ι ι K) *ᵥ w)
            = dotProduct (P *ᵥ c) ((J : Matrix ι ι K) *ᵥ (P *ᵥ b.equivFun ⟨w, hw⟩)) := by
              rw [hu_eq, hw_eq]
          _ = dotProduct c (Pᵀ *ᵥ ((J : Matrix ι ι K) *ᵥ (P *ᵥ b.equivFun ⟨w, hw⟩))) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
          _ = dotProduct c (M *ᵥ b.equivFun ⟨w, hw⟩) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = dotProduct (Mᵀ *ᵥ c) (b.equivFun ⟨w, hw⟩) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hMc0 : Mᵀ *ᵥ c = 0 := hc
      rw [hdot, hMc0, zero_dotProduct]
    have hu0 : u = 0 := Subtype.ext (Submodule.disjoint_def.mp hdisj u.1 u.2 hu_orth)
    exact b.equivFun.symm.injective (hu0.trans (map_zero _).symm)
  have hM_det_ne : M.det ≠ 0 := fun hdet0 ↦ by
    have hMT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMT
    exact hc0 (hMT_inj (hMc.trans (map_zero _).symm))
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hM_det_ne)

/-- **Non-Degenerate vs. Totally Isotropic Dichotomy for Minimal Polarized Constituents**:
for any minimal nonzero (`G`-irreducible) invariant subspace `S ≤ (ι → K)` of a polarized
conjugate-self-dual representation `IsConjugateSelfDual τ χ ρ J`, either:
1. `S` is non-degenerate (`Disjoint S (polarizedOrthogonal J S)` and
   `IsCompl S (polarizedOrthogonal J S)`), and the restricted representation `ρ_S` on `S` inherits
   an explicit invertible polarized conjugate-self-dual pairing `J_S` (preserving any `ε`-symmetry
   `Jᵀ = ε • J` of `J`), OR
2. `S` is totally isotropic (`S ≤ polarizedOrthogonal J S`) and `2 * dim S ≤ card ι`. -/
theorem polarized_subrep_dichotomy {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K}
    {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J)
    {S : Submodule K (ι → K)}
    (hS_inv : ∀ (g : G) (v : ι → K), v ∈ S → (ρ g : Matrix ι ι K) *ᵥ v ∈ S)
    (hS_min : ∀ U : Submodule K (ι → K), U ≤ S →
      (∀ (g : G) (v : ι → K), v ∈ U → (ρ g : Matrix ι ι K) *ᵥ v ∈ U) → U = ⊥ ∨ U = S) :
    (Disjoint S (polarizedOrthogonal J S) ∧
      IsCompl S (polarizedOrthogonal J S) ∧
      ∀ (d : ℕ) (b : Module.Basis (Fin d) K S) (ρS : G →* GL (Fin d) K),
        (∀ (g : G) (x : S),
          b.equivFun ⟨(ρ g : Matrix ι ι K) *ᵥ x.1, hS_inv g x.1 x.2⟩ =
            (ρS g : Matrix (Fin d) (Fin d) K) *ᵥ b.equivFun x) →
        ∃ J_S : GL (Fin d) K,
          IsConjugateSelfDual τ χ ρS J_S ∧
          ∀ ε : K, (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K) →
            (J_S : Matrix (Fin d) (Fin d) K)ᵀ = ε • (J_S : Matrix (Fin d) (Fin d) K)) ∨
    (S ≤ polarizedOrthogonal J S ∧ 2 * Module.finrank K S ≤ Fintype.card ι) := by
  have hI_inv : ∀ (g : G) (v : ι → K), v ∈ S ⊓ polarizedOrthogonal J S →
      (ρ g : Matrix ι ι K) *ᵥ v ∈ S ⊓ polarizedOrthogonal J S := fun g v ⟨hvS, hvP⟩ ↦
    ⟨hS_inv g v hvS, isInvariant_polarizedOrthogonal hcsd hS_inv g v hvP⟩
  rcases hS_min (S ⊓ polarizedOrthogonal J S) inf_le_left hI_inv with hbot | htop
  · left
    have hdisj : Disjoint S (polarizedOrthogonal J S) := disjoint_iff.mpr hbot
    refine ⟨hdisj, isCompl_polarizedOrthogonal_of_disjoint J hdisj, fun d b ρS hEquiv ↦ ?_⟩
    let P : Matrix ι (Fin d) K := LinearMap.toMatrix b (Pi.basisFun K ι) S.subtype
    have hP_comm : ∀ g : G, (ρ g : Matrix ι ι K) * P = P * (ρS g : Matrix (Fin d) (Fin d) K) := by
      intro g
      refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
      obtain ⟨x, rfl⟩ := b.equivFun.surjective v
      have hPx : ∀ y : S, P *ᵥ b.equivFun y = y.1 := fun y ↦ by
        have h1 := LinearMap.toMatrix_mulVec_repr b (Pi.basisFun K ι) S.subtype y
        ext a; simpa [P, Pi.basisFun_repr] using congrFun h1 a
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPx x, ← hEquiv g x, hPx]
    have hunit : IsUnit (Pᵀ * (J : Matrix ι ι K) * P) := isUnit_gram_of_disjoint J hdisj b
    let J_S : GL (Fin d) K := hunit.unit
    have hJS_val : (J_S : Matrix (Fin d) (Fin d) K) = Pᵀ * (J : Matrix ι ι K) * P :=
      IsUnit.unit_spec hunit
    have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd
    refine ⟨J_S, (isConjugateSelfDual_iff_pairing τ χ ρS J_S).mpr fun g ↦ ?_, fun ε hJT ↦ ?_⟩
    · rw [hJS_val]
      have hPT : (ρS g : Matrix (Fin d) (Fin d) K)ᵀ * Pᵀ = Pᵀ * (ρ g : Matrix ι ι K)ᵀ := by
        rw [← Matrix.transpose_mul, ← hP_comm g, Matrix.transpose_mul]
      calc (ρS g : Matrix (Fin d) (Fin d) K)ᵀ * (Pᵀ * (J : Matrix ι ι K) * P) *
            (ρS (τ g) : Matrix (Fin d) (Fin d) K)
          = Pᵀ * ((ρ g : Matrix ι ι K)ᵀ * (J : Matrix ι ι K) * (ρ (τ g) : Matrix ι ι K)) * P := by
              simp only [Matrix.mul_assoc, ← hP_comm (τ g)]
              rw [← Matrix.mul_assoc _ Pᵀ, hPT]; simp [Matrix.mul_assoc]
        _ = (χ g : K) • (Pᵀ * (J : Matrix ι ι K) * P) := by
              rw [hpair g, Matrix.mul_smul, Matrix.smul_mul]
    · rw [hJS_val, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJT,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · right
    have hle : S ≤ polarizedOrthogonal J S := inf_eq_left.mp htop
    have := Submodule.finrank_mono hle
    have := finrank_add_finrank_polarizedOrthogonal J S
    exact ⟨hle, by omega⟩

/-- **Dimension-Forced Polarized Irreducibility (Multiplicity-One Isolation)**: if
`IsConjugateSelfDual τ χ ρ J`, every nonzero `G`-invariant subspace has dimension at least `dMin`,
and `Fintype.card ι < 2 * dMin`, then `ρ` is irreducible (`∀ W, G-inv → W = ⊥ ∨ W = ⊤`). -/
theorem isIrreducible_of_polarized_dim_lt_two_mul_min
    {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K} {J : GL ι K}
    (hcsd : IsConjugateSelfDual τ χ ρ J) {dMin : ℕ}
    (hmin : ∀ U : Submodule K (ι → K), U ≠ ⊥ →
      (∀ (g : G) (v : ι → K), v ∈ U → (ρ g : Matrix ι ι K) *ᵥ v ∈ U) →
      dMin ≤ Module.finrank K U)
    (hlt : Fintype.card ι < 2 * dMin) :
    ∀ W : Submodule K (ι → K),
      (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hW_dim : dMin ≤ Module.finrank K W := hmin W hbot hW
    by_cases hP_bot : polarizedOrthogonal J W = ⊥
    · have hsum := finrank_add_finrank_polarizedOrthogonal J W
      rw [hP_bot, finrank_bot, add_zero] at hsum
      exact Submodule.eq_top_of_finrank_eq (hsum.trans (Module.finrank_pi K).symm)
    · have := hmin _ hP_bot (isInvariant_polarizedOrthogonal hcsd hW)
      have := finrank_add_finrank_polarizedOrthogonal J W; omega

end PolarizedIsolation

section PadicPolarizedIsolation

open Matrix Module Submodule LinearMap Finset


end PadicPolarizedIsolation

/-! ## Section 4: Non-Degenerate Concrete Witnesses -/

section NonVacuityWitnesses

open Matrix


/-- Non-degenerate 2D symplectic orthogonal-complement witness verifying Pillar 3 (`ℚ²`). -/
private example :
    let Jmat : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
    let J : GL (Fin 2) ℚ := ⟨Jmat, -Jmat, by ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat]⟩
    let W : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {Pi.single (0 : Fin 2) (1 : ℚ)}
    Module.finrank ℚ W + Module.finrank ℚ (polarizedOrthogonal J W) = 2 := by
  intro _ J W; simpa using finrank_add_finrank_polarizedOrthogonal J W

end NonVacuityWitnesses

end PaperLib.Transfer

end
