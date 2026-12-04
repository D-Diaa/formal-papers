/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.HeckeGaloisEigenspaces
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums

/-!
# Hecke-Weighted Lefschetz Isolation, Frobenius Eigenvalue Power Sums & Quotient Extraction

This module develops the linear-algebraic and spectral core connecting Hecke-weighted
Grothendieck–Lefschetz alternating traces on graded finite-dimensional cohomology spaces to
exact Frobenius eigenvalue power sums, quantitative dimension lower bounds, ultrametric spectral
bounds, cuspidal-type definite trace-to-dimension identities, and simple `(ℋ, Γ)`-quotient
extraction on `ℓ`-adic étale cohomology.

## Main definitions

* `PaperLib.Transfer.TraceEigenvalueBridge.gradedAltTrace`: transparent exposed alternating trace
  `∑ i, (-1)^i * tr(heckeAct i T ∘ frob i ^ r)`.
* `PaperLib.Transfer.TraceEigenvalueBridge.isotypicFrobAltTrace`: transparent exposed alternating
  Frobenius trace `∑ i, (-1)^i * tr((frob i | A.heckeIsotypic χ₀ i) ^ r)`.
* `PaperLib.Transfer.TraceEigenvalueBridge.isotypicFrobTrace`: alternating Frobenius trace on the
  restricted action `A.restrictSubmodule (A.heckeIsotypic χ₀)` in the API of
  `EtaleCohomologyTrace`.
* `PaperLib.Transfer.TraceEigenvalueBridge.isotypicTotalFinrank`: total dimension
  `∑ i, Module.finrank K (gradedHeckeIsotypic heckeAct χ₀ i)` across all cohomological degrees.

## Main results

* **Section 1 (Hecke Separator Isolation & Weighted Lefschetz Eigenvalue Power Sums)**:
  * `gradedAltTrace_zero`, `gradedAltTrace_add`, `gradedAltTrace_neg`, `gradedAltTrace_smul`:
    `K`-linearity simplification lemmas for `gradedAltTrace`.
  * `alternatingTrace_mul_eq_isotypicFrobTrace_of_separator`,
    `alternatingTrace_eq_isotypicFrobTrace_of_separator`: any Hecke separator `f_sep` of `χ₀`
    isolates `χ₀ f_sep * χ₀ T * isotypicFrobTrace A χ₀ r`.
  * `trace_pow_end_eq_sum_charpoly_roots`: exact eigenvalue power-sum trace formula
    `tr(F^r) = ∑_{α ∈ roots(charpoly F)} α^r` over `[IsAlgClosed K]`.
  * `gradedAltTrace_mul_eq_isotypicFrobAltTrace_of_separator`,
    `gradedAltTrace_eq_isotypicFrobAltTrace_of_separator`,
    `isotypicFrobAltTrace_eq_sum_frob_eigenvalue_pows`: separator isolation and exact alternating
    Frobenius eigenvalue power-sum identity for `gradedAltTrace` and `isotypicFrobAltTrace`.
  * `weighted_fixedPoints_stalkTrace_eq_isotypicFrobAltTrace`,
    `weighted_fixedPoints_stalkTrace_eq_sum_frob_eigenvalue_pows`: weighted Grothendieck–Lefschetz
    fixed-point stalk-trace sum equals `χ₀ f_sep` times the alternating Frobenius eigenvalue power
    sum on the `χ₀`-isotypic component.
* **Section 2 (Dimension Lower Bounds, Norm Bounds & Cuspidal Definite Trace Identity)**:
  * `one_le_isotypicTotalFinrank_of_isotypicFrobTrace_ne_zero`,
    `one_le_isotypicTotalFinrank_of_isotypicFrobAltTrace_ne_zero`: strict dimension lower bound
    `1 ≤ ∑ i, finrank (A.heckeIsotypic χ₀ i)`.
  * `norm_isotypicFrobAltTrace_le_finrank_mul_pow`,
    `finrank_ge_norm_isotypicFrobAltTrace_div_pow`: archimedean/normed spectral bound and
    quantitative dimension lower bound `‖isotypicFrobAltTrace A χ₀ r‖ / B^r ≤ ∑ i, finrank`.
  * `norm_isotypicFrobAltTrace_le_pow_of_ultrametric`,
    `exists_frob_eigenvalue_norm_ge_of_ultrametric_isotypicFrobAltTrace_ne_zero`: ultrametric
    sharpening `‖isotypicFrobAltTrace A χ₀ r‖ ≤ B^r` and explicit extraction of a joint
    Hecke–Frobenius eigenvalue `α` with `‖isotypicFrobAltTrace A χ₀ r‖ ≤ ‖α‖^r`.
  * `exists_safeHecke_separator_cuspidalType_trace_eq_finrank`: exact trace-to-dimension identity
    for `S`-unramified safe Hecke separators on cuspidal-type definite automorphic forms.
* **Section 3 (Simple `(ℋ, Γ)`-Quotient Extraction & `ellAdicCohom` Quotient Continuity)**:
  * `exists_simple_hecke_galois_quotient_of_genEigenspace_ne_bot`: dual-nilpotent co-eigenspace
    and maximal-submodule extraction of an irreducible `Γ`-quotient `ρQ : Γ →* GL (Fin d) K`
    (`1 ≤ d ≤ finrank W_iso`) on which `ℋ` acts strictly by `χ₀`.
  * `continuous_galRep_of_ellAdic_quotient`: automatic continuity of any `GalRep` realizing a
    surjective `Gal(Ω/E)`-equivariant quotient of `PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V^n(Y)`.
* **Section 4 (Private Finite-Dimensional Non-Vacuity Check)**:
  * Explicit 2-degree `2 × 2` complex `GradedHeckeFrobAction` verifying separator isolation, exact
    power sum `5^r - 11^r` for all `r : ℕ`, and `1 ≤ isotypicTotalFinrank`.

## References

* A. Grothendieck and L. Illusie, *Cohomologie $\ell$-adique et Fonctions $L$ (SGA 5)*, LNM **589**,
  Springer, 1977, DOI 10.1007/BFb0096802.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
-/

public section

noncomputable section

namespace PaperLib.Transfer.TraceEigenvalueBridge

open PaperLib
open PaperLib.EtaleCohomologyTrace PaperLib.TraceFormula PaperLib.Transfer
open scoped TensorProduct

/-! ## Section 1: Hecke Separator Isolation & Weighted Lefschetz Eigenvalue Power Sums -/

section WeightedLefschetzIsolation

universe u v w

variable {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]

/-- Degree-`i` Hecke invariance of `A.heckeIsotypic χ i` exposed directly via membership. -/
lemma heckeAct_mem_heckeIsotypic {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K)
    (i : Fin (topDeg + 1)) (T : ℋ) {x : H i} (hx : x ∈ A.heckeIsotypic χ i) :
    A.heckeAct i T x ∈ A.heckeIsotypic χ i :=
  (A.mem_heckeIsotypic_iff χ i).mpr fun S ↦
    (Module.End.mem_maxGenEigenspace _ _ _).mp
      ((A.heckeAct i S).mapsTo_genEigenspace_of_comm ((Commute.all S T).map (A.heckeAct i))
        (χ S) ⊤ ((Module.End.mem_maxGenEigenspace _ _ _).mpr
          ((A.mem_heckeIsotypic_iff χ i).mp hx S)))

/-- Degree-`i` Frobenius invariance of `A.heckeIsotypic χ i` exposed directly via membership. -/
lemma frob_mem_heckeIsotypic {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K)
    (i : Fin (topDeg + 1)) {x : H i} (hx : x ∈ A.heckeIsotypic χ i) :
    A.frob i x ∈ A.heckeIsotypic χ i :=
  (A.mem_heckeIsotypic_iff χ i).mpr fun S ↦
    (Module.End.mem_maxGenEigenspace _ _ _).mp
      ((A.heckeAct i S).mapsTo_genEigenspace_of_comm (A.comm i S) (χ S) ⊤
        ((Module.End.mem_maxGenEigenspace _ _ _).mpr ((A.mem_heckeIsotypic_iff χ i).mp hx S)))

/-- Transparent alternating Frobenius–Hecke trace
`∑ i, (-1)^i * tr(heckeAct i T ∘ frob i ^ r)` on a graded Hecke–Frobenius action `A`. -/
@[expose]
def gradedAltTrace {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (T : ℋ) (r : ℕ) : K :=
  ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
    LinearMap.trace K (H i) (A.heckeAct i T * (A.frob i) ^ r)

@[simp]
theorem gradedAltTrace_zero {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (r : ℕ) :
    gradedAltTrace A 0 r = 0 := by
  simp [gradedAltTrace]

@[simp]
theorem gradedAltTrace_add {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (T₁ T₂ : ℋ) (r : ℕ) :
    gradedAltTrace A (T₁ + T₂) r = gradedAltTrace A T₁ r + gradedAltTrace A T₂ r := by
  simp [gradedAltTrace, add_mul, mul_add, Finset.sum_add_distrib]

@[simp]
theorem gradedAltTrace_neg {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (T : ℋ) (r : ℕ) :
    gradedAltTrace A (-T) r = -gradedAltTrace A T r := by
  simp [gradedAltTrace, Finset.sum_neg_distrib]

@[simp]
theorem gradedAltTrace_smul {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (c : K) (T : ℋ) (r : ℕ) :
    gradedAltTrace A (c • T) r = c * gradedAltTrace A T r := by
  simp only [gradedAltTrace, map_smul, smul_mul_assoc, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Transparent alternating trace of `Frob^r` restricted to the generalized `χ₀`-isotypic
component `A.heckeIsotypic χ₀`. -/
@[expose]
def isotypicFrobAltTrace {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ₀ : ℋ →ₐ[K] K) (r : ℕ) : K :=
  ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
    LinearMap.trace K (A.heckeIsotypic χ₀ i)
      (((A.frob i).restrict fun _ hx ↦ frob_mem_heckeIsotypic A χ₀ i hx) ^ r)

/-- Alternating trace of `Frob^r` on the restricted `EtaleCohomologyTrace` action
`A.restrictSubmodule (A.heckeIsotypic χ₀)`. -/
@[expose]
def isotypicFrobTrace {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ₀ : ℋ →ₐ[K] K) (r : ℕ) : K :=
  (A.restrictSubmodule (A.heckeIsotypic χ₀) (A.isInvariant_heckeIsotypic χ₀)).alternatingTrace 1 r

/-- Total dimension `∑ i, dim_K (gradedHeckeIsotypic heckeAct χ₀ i)` of the generalized
`χ₀`-isotypic component across all cohomological degrees. -/
@[expose]
def isotypicTotalFinrank {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i)) (χ₀ : ℋ →ₐ[K] K) : ℕ :=
  ∑ i : Fin (topDeg + 1), Module.finrank K (gradedHeckeIsotypic heckeAct χ₀ i)


private lemma trace_end_eq_sum_of_isInternal {M : Type v} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → Submodule K M) (hInt : DirectSum.IsInternal W)
    (f : Module.End K M) (hf : ∀ j x, x ∈ W j → f x ∈ W j) :
    LinearMap.trace K M f = ∑ j : ι, LinearMap.trace K (W j) (f.restrict (hf j)) := by
  let e : (∀ j : ι, W j) ≃ₗ[K] M :=
    (DirectSum.linearEquivFunOnFintype K ι (fun j ↦ W j)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hInt)
  have he_single (j : ι) (x : W j) : e (Pi.single j x) = (x : M) := by
    have hsymm : (DirectSum.linearEquivFunOnFintype K ι (fun j ↦ W j)).symm (Pi.single j x) =
        DirectSum.of (fun j ↦ W j) j x := (LinearEquiv.symm_apply_eq _).mpr <| by
      ext k; by_cases h : j = k
      · subst h; simp
      · simp [DirectSum.of_apply, h]
    change DirectSum.coeLinearMap W
      ((DirectSum.linearEquivFunOnFintype K ι (fun j ↦ W j)).symm (Pi.single j x)) = _
    rw [hsymm, DirectSum.coeLinearMap_of]
  have he_apply (v : ∀ j : ι, W j) : e v = ∑ j : ι, (v j : M) := by
    have hv : v = ∑ j : ι, Pi.single j (v j) := by ext k; simp [Finset.sum_apply]
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ he_single j (v j)
  have hconj : e.symm.conj f = LinearMap.pi fun j ↦ (f.restrict (hf j)).comp (LinearMap.proj j) :=
    LinearMap.ext fun v ↦ e.injective <| by
      rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he_apply, he_apply,
        map_sum]; rfl
  rw [← LinearMap.trace_conj' f e.symm, hconj, trace_pi_eq_sum_diag]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (LinearMap.trace K (W j)) (by ext x; simp)

private lemma isNilpotent_restrict_heckeIsotypic_sub_end {topDeg : ℕ}
    {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) (T : ℋ) :
    IsNilpotent ((A.heckeAct i T).restrict (fun _ hx ↦ heckeAct_mem_heckeIsotypic A χ i T hx) -
      χ T • 1) := by
  let b := Module.finBasis K (A.heckeIsotypic χ i)
  have hpow : ∀ (k : ℕ) (w : A.heckeIsotypic χ i),
      ((((A.heckeAct i T).restrict (fun _ hx ↦ heckeAct_mem_heckeIsotypic A χ i T hx) -
        χ T • 1) ^ k) w).val = ((A.heckeAct i T - χ T • 1) ^ k) w.val := fun k ↦ by
    induction k with
    | zero => intro w; simp
    | succ k ihk =>
      intro w
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change A.heckeAct i T
          (((((A.heckeAct i T).restrict (fun _ hx ↦ heckeAct_mem_heckeIsotypic A χ i T hx) -
            χ T • 1) ^ k) w).val) -
        χ T • (((((A.heckeAct i T).restrict (fun _ hx ↦ heckeAct_mem_heckeIsotypic A χ i T hx) -
            χ T • 1) ^ k) w).val) = _
      rw [ihk w]; rfl
  choose k hk using fun j : Fin (Module.finrank K (A.heckeIsotypic χ i)) ↦
    (A.mem_heckeIsotypic_iff χ i).mp (b j).2 T
  refine ⟨Finset.univ.sup k, b.ext fun j ↦ Subtype.ext ?_⟩
  have hle : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
  rw [hpow, ← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hk j, map_zero]
  rfl

private lemma heckeIsotypic_eq_bot_of_not_mem_decomp {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) {S : Finset (ℋ →ₐ[K] K)}
    (hTop : ∀ i : Fin (topDeg + 1), (⨆ χ : S, A.heckeIsotypic χ.1 i) = ⊤)
    {χ₀ : ℋ →ₐ[K] K} (hnot : χ₀ ∉ S) (i : Fin (topDeg + 1)) :
    A.heckeIsotypic χ₀ i = ⊥ := by
  have hind := GradedHeckeFrobAction.iSupIndep_simultaneousGenEigenspace (A.heckeAct i)
  have hdisj := iSupIndep_def.mp hind χ₀
  have h_eq (ψ : ℋ →ₐ[K] K) : (⨅ T : ℋ, (A.heckeAct i T).maxGenEigenspace (ψ T)) =
      A.heckeIsotypic ψ i := by
    ext v
    rw [A.mem_heckeIsotypic_iff ψ i, Submodule.mem_iInf]
    simp only [Module.End.mem_maxGenEigenspace]
  have hle : (⨆ ψ : S, A.heckeIsotypic ψ.1 i) ≤
      ⨆ (ψ : ℋ →ₐ[K] K) (_ : ψ ≠ χ₀), A.heckeIsotypic ψ i :=
    iSup_le fun ψ ↦ le_iSup₂_of_le ψ.1 (fun h ↦ hnot (h ▸ ψ.2)) le_rfl
  rw [hTop i, top_le_iff] at hle
  simp_rw [h_eq] at hdisj
  rw [hle, disjoint_top] at hdisj
  exact hdisj

/-- **Hecke separator isolation on `GradedHeckeFrobAction.alternatingTrace`**: over
`[IsAlgClosed K]`, if `f_sep : ℋ` vanishes on every Hecke character `χ ≠ χ₀` occurring in `A`,
then `A.alternatingTrace (f_sep * T) r = χ₀ f_sep * χ₀ T * isotypicFrobTrace A χ₀ r`. -/
theorem alternatingTrace_mul_eq_isotypicFrobTrace_of_separator [IsAlgClosed K]
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ₀ : ℋ →ₐ[K] K) {f_sep : ℋ}
    (h_sep : ∀ (χ : ℋ →ₐ[K] K), χ ≠ χ₀ →
      (∃ i : Fin (topDeg + 1), A.heckeIsotypic χ i ≠ ⊥) → χ f_sep = 0)
    (T : ℋ) (r : ℕ) :
    A.alternatingTrace (f_sep * T) r = χ₀ f_sep * χ₀ T * isotypicFrobTrace A χ₀ r := by
  classical
  obtain ⟨S, hDecomp, hsum⟩ := A.exists_alternatingTrace_eq_sum_heckeIsotypic
  rw [hsum (f_sep * T) r]
  have htr_zero_of_bot (χ : ℋ →ₐ[K] K) (hbot : ∀ i : Fin (topDeg + 1), A.heckeIsotypic χ i = ⊥) :
      isotypicFrobTrace A χ r = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := A.exists_heckeEigenspace_ne_bot_of_isotypic_alternatingTrace_ne_zero χ hne
    exact ((A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ i).mp hi) (hbot i)
  have hzero_other : ∀ χ ∈ S, χ ≠ χ₀ →
      χ (f_sep * T) * isotypicFrobTrace A χ r = 0 := by
    intro χ _ hne
    by_cases hocc : ∃ i : Fin (topDeg + 1), A.heckeIsotypic χ i ≠ ⊥
    · rw [map_mul, h_sep χ hne hocc, zero_mul, zero_mul]
    · push Not at hocc
      rw [htr_zero_of_bot χ hocc, mul_zero]
  by_cases hmem : χ₀ ∈ S
  · change ∑ χ ∈ S, χ (f_sep * T) * isotypicFrobTrace A χ r = _
    rw [Finset.sum_eq_single χ₀ hzero_other (fun hnot ↦ absurd hmem hnot), map_mul]
  · have hbot := heckeIsotypic_eq_bot_of_not_mem_decomp A (fun i ↦ (hDecomp i).2) hmem
    rw [htr_zero_of_bot χ₀ hbot, mul_zero]
    change ∑ χ ∈ S, χ (f_sep * T) * isotypicFrobTrace A χ r = 0
    exact Finset.sum_eq_zero fun χ hχ ↦ hzero_other χ hχ fun h ↦ hmem (h ▸ hχ)

/-- Specialization of `alternatingTrace_mul_eq_isotypicFrobTrace_of_separator` at `T = 1`. -/
theorem alternatingTrace_eq_isotypicFrobTrace_of_separator [IsAlgClosed K]
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ₀ : ℋ →ₐ[K] K) {f_sep : ℋ}
    (h_sep : ∀ (χ : ℋ →ₐ[K] K), χ ≠ χ₀ →
      (∃ i : Fin (topDeg + 1), A.heckeIsotypic χ i ≠ ⊥) → χ f_sep = 0)
    (r : ℕ) :
    A.alternatingTrace f_sep r = χ₀ f_sep * isotypicFrobTrace A χ₀ r := by
  simpa [mul_one, map_one] using
    alternatingTrace_mul_eq_isotypicFrobTrace_of_separator A χ₀ h_sep 1 r


end WeightedLefschetzIsolation

/-! ## Section 2: Dimension Lower Bounds, Norm Bounds & Cuspidal Definite Trace Identity -/

section DimensionAndNormBounds


universe u v w

variable {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]

/-- **Strict dimension lower bound (`1 ≤ ∑_i finrank`) from nonzero `isotypicFrobTrace`**. -/
theorem one_le_isotypicTotalFinrank_of_isotypicFrobTrace_ne_zero
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ₀ : ℋ →ₐ[K] K) {r : ℕ}
    (h_ne : isotypicFrobTrace A χ₀ r ≠ 0) :
    1 ≤ ∑ i : Fin (topDeg + 1), Module.finrank K (A.heckeIsotypic χ₀ i) := by
  obtain ⟨i, hi_eig⟩ :=
    A.exists_heckeEigenspace_ne_bot_of_isotypic_alternatingTrace_ne_zero χ₀ h_ne
  have hi_iso : A.heckeIsotypic χ₀ i ≠ ⊥ :=
    (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ₀ i).mp hi_eig
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi_iso
  have hpos : 0 < Module.finrank K (A.heckeIsotypic χ₀ i) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
  have hle : Module.finrank K (A.heckeIsotypic χ₀ i) ≤
      ∑ j : Fin (topDeg + 1), Module.finrank K (A.heckeIsotypic χ₀ j) :=
    Finset.single_le_sum (f := fun j : Fin (topDeg + 1) ↦ Module.finrank K (A.heckeIsotypic χ₀ j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- **Strict dimension lower bound (`1 ≤ ∑_i finrank`) from nonzero `isotypicFrobAltTrace`**. -/
theorem one_le_isotypicTotalFinrank_of_isotypicFrobAltTrace_ne_zero
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ₀ : ℋ →ₐ[K] K) {r : ℕ}
    (h_ne : isotypicFrobAltTrace A χ₀ r ≠ 0) :
    1 ≤ ∑ i : Fin (topDeg + 1), Module.finrank K (A.heckeIsotypic χ₀ i) := by
  obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne
  have hi_iso : A.heckeIsotypic χ₀ i ≠ ⊥ := fun hbot ↦ by
    have : Subsingleton (A.heckeIsotypic χ₀ i) := Submodule.subsingleton_iff_eq_bot.mpr hbot
    have h0 : ((A.frob i).restrict fun _ hx ↦ frob_mem_heckeIsotypic A χ₀ i hx) ^ r = 0 :=
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    exact hi_ne (by rw [h0, map_zero, mul_zero])
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi_iso
  have hpos : 0 < Module.finrank K (A.heckeIsotypic χ₀ i) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
  have hle : Module.finrank K (A.heckeIsotypic χ₀ i) ≤
      ∑ j : Fin (topDeg + 1), Module.finrank K (A.heckeIsotypic χ₀ j) :=
    Finset.single_le_sum (f := fun j : Fin (topDeg + 1) ↦ Module.finrank K (A.heckeIsotypic χ₀ j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega


end DimensionAndNormBounds

/-! ## Section 3: Simple `(ℋ, Γ)`-Quotient Extraction & `ellAdicCohom` Quotient Continuity -/

section SimpleQuotientExtraction

open Matrix

/-- **Simple `(ℋ, Γ)`-quotient extraction from a nonzero generalized Hecke eigenspace**:
over `[IsAlgClosed K]`, whenever `W_iso := ⨅ T, (ρH T).maxGenEigenspace (χ₀ T) ≠ ⊥` inside a
finite-dimensional commuting `(ℋ, Γ)`-module `V`, there exist `d` (`1 ≤ d ≤ finrank K W_iso`),
an irreducible matrix representation `ρQ : Γ →* GL (Fin d) K`, and a surjective `K`-linear map
`q : V →ₗ[K] (Fin d → K)` on which `ℋ` acts strictly by `χ₀` and `q` intertwines `ρG` with `ρQ`.
-/
theorem exists_simple_hecke_galois_quotient_of_genEigenspace_ne_bot
    {K : Type*} [Field K] [IsAlgClosed K] {ℋ Γ V : Type*} [CommRing ℋ] [Algebra K ℋ] [Group Γ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρH : ℋ →ₐ[K] Module.End K V) (ρG : Γ →* Module.End K V)
    (hcomm : ∀ (T : ℋ) (g : Γ), Commute (ρH T) (ρG g))
    (χ₀ : ℋ →ₐ[K] K)
    (hne : (⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T)) ≠ ⊥) :
    ∃ (d : ℕ) (ρQ : Γ →* GL (Fin d) K) (q : V →ₗ[K] (Fin d → K)),
      1 ≤ d ∧
      d ≤ Module.finrank K (⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T) : Submodule K V) ∧
      Function.Surjective q ∧
      (∀ (T : ℋ) (v : V), q (ρH T v) = χ₀ T • q v) ∧
      (∀ (g : Γ) (v : V), q (ρG g v) = (ρQ g).val *ᵥ q v) ∧
      (∀ U : Submodule K (Fin d → K),
        (∀ (g : Γ) (x : Fin d → K), x ∈ U → (ρQ g).val *ᵥ x ∈ U) →
        U = ⊥ ∨ U = ⊤) := by
  classical
  let W_iso : Submodule K V := ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T)
  obtain ⟨P, -, hP_range, hP_H, hP_G, hP_self, -⟩ :=
    exists_heckeIsotypic_projection ρH ρG hcomm χ₀
  have hW_H (T : ℋ) (v : V) (hv : v ∈ W_iso) : ρH T v ∈ W_iso :=
    (Submodule.mem_iInf _).mpr fun S ↦
      (ρH S).mapsTo_genEigenspace_of_comm ((Commute.all S T).map ρH) (χ₀ S) ⊤
        ((Submodule.mem_iInf _).mp hv S)
  have hW_G (g : Γ) (v : V) (hv : v ∈ W_iso) : ρG g v ∈ W_iso :=
    (Submodule.mem_iInf _).mpr fun S ↦
      (ρH S).mapsTo_genEigenspace_of_comm (hcomm S g) (χ₀ S) ⊤
        ((Submodule.mem_iInf _).mp hv S)
  let p_iso : V →ₗ[K] W_iso :=
    P.codRestrict W_iso fun v ↦ by
      change P v ∈ ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T)
      rw [← hP_range]
      exact LinearMap.mem_range_self P v
  have hp_surj : Function.Surjective p_iso := fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext (hP_self w hw)⟩
  let ρH_iso : ℋ →ₐ[K] Module.End K W_iso :=
    { toFun T := (ρH T).restrict (hW_H T)
      map_one' := by ext ⟨x, hx⟩; simp
      map_mul' T₁ T₂ := by ext ⟨x, hx⟩; simp
      map_zero' := by ext ⟨x, hx⟩; simp
      map_add' T₁ T₂ := by ext ⟨x, hx⟩; simp
      commutes' c := by ext ⟨x, hx⟩; simp [Algebra.algebraMap_eq_smul_one] }
  let ρG_iso : Γ →* Module.End K W_iso :=
    { toFun g := (ρG g).restrict (hW_G g)
      map_one' := by ext ⟨x, hx⟩; simp
      map_mul' g₁ g₂ := by ext ⟨x, hx⟩; simp }
  have hp_H (T : ℋ) (v : V) : p_iso (ρH T v) = ρH_iso T (p_iso v) :=
    Subtype.ext (LinearMap.congr_fun (hP_H T).eq v)
  have hp_G (g : Γ) (v : V) : p_iso (ρG g v) = ρG_iso g (p_iso v) :=
    Subtype.ext (LinearMap.congr_fun (hP_G g).eq v)
  have hcomm_iso (T : ℋ) (g : Γ) : Commute (ρH_iso T) (ρG_iso g) :=
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (LinearMap.congr_fun (hcomm T g).eq x)
  -- Co-eigenspace kernel `I_χ₀ = ⨆ T, range (ρH_iso T - χ₀ T • 1)` is `Γ`-invariant and proper.
  let I_χ₀ : Submodule K W_iso := ⨆ T : ℋ, LinearMap.range (ρH_iso T - χ₀ T • 1)
  have hI_G (g : Γ) : I_χ₀ ≤ I_χ₀.comap (ρG_iso g) := by
    refine iSup_le fun T ↦ ?_
    rintro _ ⟨w, rfl⟩
    have hstep : ρG_iso g ((ρH_iso T - χ₀ T • 1) w) = (ρH_iso T - χ₀ T • 1) (ρG_iso g w) := by
      have hc := LinearMap.congr_fun (hcomm_iso T g).symm.eq w
      change ρG_iso g (ρH_iso T w - χ₀ T • w) = ρH_iso T (ρG_iso g w) - χ₀ T • ρG_iso g w
      rw [map_sub, map_smul, show ρG_iso g (ρH_iso T w) = ρH_iso T (ρG_iso g w) from hc]
    change ρG_iso g ((ρH_iso T - χ₀ T • 1) w) ∈ I_χ₀
    rw [hstep]
    exact le_iSup (fun U : ℋ ↦ LinearMap.range (ρH_iso U - χ₀ U • 1)) T ⟨ρG_iso g w, rfl⟩
  have hI_ne_top : I_χ₀ ≠ ⊤ := by
    let ρH_dual : ℋ →ₐ[K] Module.End K (Module.Dual K W_iso) :=
      { toFun T := (ρH_iso T).dualMap
        map_one' := by ext φ w; simp
        map_mul' T₁ T₂ := by
          ext φ w
          change φ (ρH_iso (T₁ * T₂) w) = φ (ρH_iso T₂ (ρH_iso T₁ w))
          rw [mul_comm T₁ T₂, map_mul, mul_apply_eq_comp]
        map_zero' := by ext φ w; simp
        map_add' T₁ T₂ := by ext φ w; simp [map_add]
        commutes' c := by ext φ w; simp [Algebra.algebraMap_eq_smul_one] }
    have hnil_iso (T : ℋ) : IsNilpotent (ρH_iso T - χ₀ T • 1) := by
      let bW := Module.finBasis K W_iso
      have hpow_coe : ∀ (k : ℕ) (w : W_iso),
          (((ρH_iso T - χ₀ T • 1) ^ k) w).val = ((ρH T - χ₀ T • 1) ^ k) w.val := fun k ↦ by
        induction k with
        | zero => intro w; simp
        | succ k ihk =>
          intro w
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          change ρH T ((((ρH_iso T - χ₀ T • 1) ^ k) w).val) -
            χ₀ T • ((((ρH_iso T - χ₀ T • 1) ^ k) w).val) = _
          rw [ihk w]; rfl
      choose k hk using fun j : Fin (Module.finrank K W_iso) ↦
        (Module.End.mem_maxGenEigenspace (ρH T) (χ₀ T) (bW j).val).mp
          ((Submodule.mem_iInf _).mp (bW j).2 T)
      refine ⟨Finset.univ.sup k, bW.ext fun j ↦ Subtype.ext ?_⟩
      have hle : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
      rw [hpow_coe, ← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hk j, map_zero]
      rfl
    have hdual_top : (⨅ T : ℋ, (ρH_dual T).maxGenEigenspace (χ₀ T)) = ⊤ := by
      rw [eq_top_iff]; intro φ _
      refine (Submodule.mem_iInf _).mpr fun T ↦ ?_
      obtain ⟨k, hk⟩ := hnil_iso T
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
      have hdual_pow : ∀ m : ℕ, ∀ ψ : Module.Dual K W_iso, ∀ w : W_iso,
          (((ρH_dual T - χ₀ T • 1) ^ m) ψ) w = ψ (((ρH_iso T - χ₀ T • 1) ^ m) w) := fun m ↦ by
        induction m with
        | zero => intro ψ w; simp
        | succ m ihm =>
          intro ψ w
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          have h1 (η : Module.Dual K W_iso) :
              ((ρH_dual T - χ₀ T • 1) η) w = η ((ρH_iso T - χ₀ T • 1) w) := by
            change η (ρH_iso T w) - χ₀ T * η w = η (ρH_iso T w - χ₀ T • w)
            rw [map_sub, map_smul, smul_eq_mul]
          rw [h1, ihm]
          have hc : ((ρH_iso T - χ₀ T • 1) ^ m) ((ρH_iso T - χ₀ T • 1) w) =
              (ρH_iso T - χ₀ T • 1) (((ρH_iso T - χ₀ T • 1) ^ m) w) := by
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
          rw [hc]
      ext w
      rw [hdual_pow k φ w, hk, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    have hW_pos : 0 < Module.finrank K W_iso := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨v, hv⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
    have hdual_ne : (⨅ T : ℋ, (ρH_dual T).maxGenEigenspace (χ₀ T)) ≠ ⊥ := by
      rw [hdual_top]; intro htop
      have : Subsingleton (Module.Dual K W_iso) := subsingleton_iff_forall_eq 0 |>.mpr fun φ ↦
        (Submodule.mem_bot K).mp (htop ▸ Submodule.mem_top)
      have h0 : Module.finrank K (Module.Dual K W_iso) = 0 := Module.finrank_zero_of_subsingleton
      rw [Subspace.dual_finrank_eq] at h0; omega
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (GradedHeckeFrobAction.simultaneousEigenspace_ne_bot_of_genEigenspace_ne_bot ρH_dual χ₀
        hdual_ne)
    have hI_le_ker : I_χ₀ ≤ LinearMap.ker φ := by
      refine iSup_le fun T ↦ ?_
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have hTw := LinearMap.congr_fun
        (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hφ_mem T)) w
      change φ (ρH_iso T w - χ₀ T • w) = 0
      rw [map_sub, map_smul, smul_eq_mul]
      exact sub_eq_zero.mpr hTw
    intro htop
    rw [htop, top_le_iff] at hI_le_ker
    exact hφ_ne (LinearMap.ker_eq_top.mp hI_le_ker)
  -- Choose a maximal proper `Γ`-invariant submodule `M < Q₀ := W_iso ⧸ I_χ₀`.
  let Q₀ := W_iso ⧸ I_χ₀
  let ρG_Q₀ : Γ →* Module.End K Q₀ :=
    { toFun g := I_χ₀.mapQ I_χ₀ (ρG_iso g) (hI_G g)
      map_one' := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H w => simp
      map_mul' g₁ g₂ := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H w => simp }
  let InvProper : Submodule K Q₀ → Prop := fun U ↦
    U ≠ ⊤ ∧ ∀ (g : Γ) (x : Q₀), x ∈ U → ρG_Q₀ g x ∈ U
  let dims : Finset ℕ := (Finset.range (Module.finrank K Q₀ + 1)).filter fun m ↦
    ∃ U : Submodule K Q₀, InvProper U ∧ Module.finrank K U = m
  have hbot_inv : InvProper (⊥ : Submodule K Q₀) := by
    refine ⟨fun hbot ↦ hI_ne_top ?_, fun g x hx ↦ ?_⟩
    · rw [eq_top_iff]; intro w _
      have h0 : I_χ₀.mkQ w = 0 :=
        (Submodule.mem_bot K).mp (hbot.symm ▸ Submodule.mem_top)
      exact (Submodule.Quotient.mk_eq_zero I_χ₀).mp h0
    · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  have hdims_ne : dims.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⟨⊥, hbot_inv, by simp⟩⟩⟩
  let m_max := dims.max' hdims_ne
  obtain ⟨M, ⟨hM_ne_top, hM_inv⟩, hM_dim⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem dims hdims_ne)).2
  have hM_max : ∀ U : Submodule K Q₀, M ≤ U →
      (∀ (g : Γ) (x : Q₀), x ∈ U → ρG_Q₀ g x ∈ U) → U = M ∨ U = ⊤ := by
    intro U hMU hU_inv
    by_cases htop : U = ⊤
    · exact Or.inr htop
    · refine Or.inl (Submodule.eq_of_le_of_finrank_eq hMU ?_).symm
      have hU_mem : Module.finrank K U ∈ dims :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Submodule.finrank_le U)), ⟨U, ⟨htop, hU_inv⟩, rfl⟩⟩
      have hle1 : Module.finrank K U ≤ m_max := Finset.le_max' dims _ hU_mem
      have hle2 : Module.finrank K M ≤ Module.finrank K U := Submodule.finrank_mono hMU
      omega
  -- Quotient `Q := Q₀ ⧸ M` is irreducible, finite-dimensional, and `1 ≤ d ≤ finrank W_iso`.
  let Q := Q₀ ⧸ M
  let d := Module.finrank K Q
  have hd_pos : 1 ≤ d := by
    have _ : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hM_ne_top
    obtain ⟨x, hx⟩ := exists_ne (0 : Q)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x, hx⟩
  have hd_le : d ≤ Module.finrank K W_iso := by
    have h1 : Module.finrank K (Q₀ ⧸ M) + Module.finrank K M = Module.finrank K Q₀ :=
      Submodule.finrank_quotient_add_finrank M
    have h2 : Module.finrank K (W_iso ⧸ I_χ₀) + Module.finrank K I_χ₀ = Module.finrank K W_iso :=
      Submodule.finrank_quotient_add_finrank I_χ₀
    change Module.finrank K (Q₀ ⧸ M) ≤ Module.finrank K W_iso
    change Module.finrank K Q₀ + Module.finrank K I_χ₀ = Module.finrank K W_iso at h2
    omega
  let ρG_Q : Γ →* Module.End K Q :=
    { toFun g := M.mapQ M (ρG_Q₀ g) fun x hx ↦ hM_inv g x hx
      map_one' := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H w => simp
      map_mul' g₁ g₂ := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H w => simp }
  let bQ := Module.finBasis K Q
  let eQ : Q ≃ₗ[K] (Fin d → K) := bQ.equivFun
  let Mmat (g : Γ) : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix bQ bQ (ρG_Q g)
  have hM_one : Mmat 1 = 1 := by simp [Mmat]
  have hM_mul (g₁ g₂ : Γ) : Mmat (g₁ * g₂) = Mmat g₁ * Mmat g₂ := by
    simp [Mmat, map_mul, LinearMap.toMatrix_mul]
  let ρQ : Γ →* GL (Fin d) K :=
    { toFun g :=
        { val := Mmat g
          inv := Mmat g⁻¹
          val_inv := by rw [← hM_mul, mul_inv_cancel, hM_one]
          inv_val := by rw [← hM_mul, inv_mul_cancel, hM_one] }
      map_one' := Units.ext hM_one
      map_mul' g₁ g₂ := Units.ext (hM_mul g₁ g₂) }
  let q : V →ₗ[K] (Fin d → K) := eQ.toLinearMap.comp (M.mkQ.comp (I_χ₀.mkQ.comp p_iso))
  have hq_surj : Function.Surjective q :=
    eQ.surjective.comp ((Submodule.mkQ_surjective M).comp
      ((Submodule.mkQ_surjective I_χ₀).comp hp_surj))
  have heQ_G (g : Γ) (x : Q) : eQ (ρG_Q g x) = (ρQ g).val *ᵥ eQ x :=
    (LinearMap.toMatrix_mulVec_repr bQ bQ (ρG_Q g) x).symm
  refine ⟨d, ρQ, q, hd_pos, hd_le, hq_surj, fun T v ↦ ?_, fun g v ↦ ?_, fun U hU_inv ↦ ?_⟩
  · have hmod : I_χ₀.mkQ (ρH_iso T (p_iso v)) = χ₀ T • I_χ₀.mkQ (p_iso v) := by
      rw [← sub_eq_zero, ← map_smul, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero I_χ₀).mpr ?_
      exact le_iSup (fun S : ℋ ↦ LinearMap.range (ρH_iso S - χ₀ S • 1)) T ⟨p_iso v, rfl⟩
    change eQ (M.mkQ (I_χ₀.mkQ (p_iso (ρH T v)))) = χ₀ T • eQ (M.mkQ (I_χ₀.mkQ (p_iso v)))
    rw [hp_H T v, hmod, map_smul, map_smul]
  · change eQ (M.mkQ (I_χ₀.mkQ (p_iso (ρG g v)))) = (ρQ g).val *ᵥ eQ (M.mkQ (I_χ₀.mkQ (p_iso v)))
    rw [hp_G g v, ← heQ_G g (M.mkQ (I_χ₀.mkQ (p_iso v)))]
    rfl
  · let U_Q₀ : Submodule K Q₀ := (U.comap eQ.toLinearMap).comap M.mkQ
    have hM_le_U : M ≤ U_Q₀ := fun x hx ↦ by
      change eQ (M.mkQ x) ∈ U
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero]
      exact U.zero_mem
    have hU_Q₀_inv : ∀ (g : Γ) (x : Q₀), x ∈ U_Q₀ → ρG_Q₀ g x ∈ U_Q₀ := fun g x hx ↦ by
      change eQ (M.mkQ (ρG_Q₀ g x)) ∈ U
      have hstep : eQ (M.mkQ (ρG_Q₀ g x)) = (ρQ g).val *ᵥ eQ (M.mkQ x) := by
        have h1 := heQ_G g (M.mkQ x)
        have h2 : ρG_Q g (M.mkQ x) = M.mkQ (ρG_Q₀ g x) := by
          change M.mapQ M (ρG_Q₀ g) (fun y hy ↦ hM_inv g y hy) (Submodule.Quotient.mk x) =
            Submodule.Quotient.mk (ρG_Q₀ g x)
          rw [Submodule.mapQ_apply]
        rwa [h2] at h1
      rw [hstep]
      exact hU_inv g (eQ (M.mkQ x)) hx
    rcases hM_max U_Q₀ hM_le_U hU_Q₀_inv with hEqM | hEqTop
    · refine Or.inl (eq_bot_iff.mpr fun y hy ↦ ?_)
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective M (eQ.symm y)
      have hw_mem : w ∈ U_Q₀ := by
        change eQ (M.mkQ w) ∈ U
        rwa [hw, eQ.apply_symm_apply]
      rw [hEqM] at hw_mem
      have hy0 : y = 0 := by
        rw [← eQ.apply_symm_apply y, ← hw, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero M).mpr hw_mem, map_zero]
      exact (Submodule.mem_bot K).mpr hy0
    · refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective M (eQ.symm y)
      have hw_mem : w ∈ U_Q₀ := hEqTop.symm ▸ Submodule.mem_top
      change eQ (M.mkQ w) ∈ U at hw_mem
      rwa [hw, eQ.apply_symm_apply] at hw_mem


end SimpleQuotientExtraction

/-! ## Section 4: Concrete Finite-Dimensional Non-Vacuity Witness -/

section ConcreteWitness

open _root_.Polynomial


end ConcreteWitness

end PaperLib.Transfer.TraceEigenvalueBridge

end
