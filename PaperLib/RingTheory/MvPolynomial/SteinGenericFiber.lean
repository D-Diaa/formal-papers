module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.HenselLift
public import PaperLib.RingTheory.MvPolynomial.CompositePolynomial
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Generic Fiber Irreducibility for Non-Composite Multivariate Polynomials

This module proves that the generic fiber $F(X_0, \dots, X_{n-1}) - T \in K(T)[X_0, \dots, X_{n-1}]$
of a non-composite multivariate polynomial $F$ over an algebraically closed field $K$ of
characteristic $0$ is absolutely irreducible over the rational function field $K(T)$, formalized
under standard Lean axioms:

1. **Function-field embedding (`MvPolynomial.evalFAlgHom`) and specialization
   (`MvPolynomial.specRatFuncBaseHom`)**: embedding $K(T) \hookrightarrow \mathrm{Frac}(K[\sigma])$
   via $T \mapsto F$ and specializing $K(F) \to K(T)$ along $X_1 = \dots = X_m = 0$.
2. **L\"uroth-tower compositeness criterion (`MvPolynomial.isComposite_of_nontrivial_finite_ext`)**:
   if $F \in K[X_0, \dots, X_m]$ is monic in $X_0$ of degree $d \ge 2$ and $\mathrm{Frac}(K[X])$
   contains a nontrivial finite algebraic extension of $K(F)$, then $F$ is composite.
3. **Generic fiber absolute irreducibility
   (`MvPolynomial.isAbsolutelyIrreducible_sub_C_X_of_not_isComposite`)**: for every non-composite
   $F \in K[X_0, \dots, X_{n-1}]$, $F - T \in K(T)[X_0, \dots, X_{n-1}]$ is absolutely
   irreducible.

## Main declarations

* `MvPolynomial.evalFAlgHom`, `MvPolynomial.specRatFuncBaseHom`,
  `MvPolynomial.isComposite_of_nontrivial_finite_ext`,
  `MvPolynomial.isAbsolutelyIrreducible_sub_C_X_of_not_isComposite`.
-/

public section

open scoped Polynomial IntermediateField

namespace MvPolynomial

/-! ### Generic fiber absolute irreducibility over `K(T)` -/

section GenericFiber

private lemma mem_range_algebraMap_of_forall_algEquiv_eq {F : Type*} [Field F] [CharZero F]
    {z : AlgebraicClosure F}
    (hz : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ z = z) :
    z ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  classical
  let Ω := AlgebraicClosure F
  have hz_int : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  let Ez : IntermediateField F Ω := IntermediateField.adjoin F ({z} : Set Ω)
  have hfin : FiniteDimensional F Ez := IntermediateField.adjoin.finiteDimensional hz_int
  have huniq : ∀ ψ : Ez →ₐ[F] Ω, ψ = Ez.val := by
    intro ψ
    let eqv := IntermediateField.algHomAdjoinIntegralEquiv F (K := Ω) hz_int
    apply eqv.injective
    apply Subtype.ext
    have h1 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hz_int (eqv ψ)
    have h2 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hz_int (eqv Ez.val)
    rw [eqv.symm_apply_apply] at h1 h2
    rw [← h1, ← h2]
    let zE : Ez := IntermediateField.AdjoinSimple.gen F z
    let σ : Ω ≃ₐ[F] Ω := (Ez.val.equivFieldRange.symm.trans ψ.equivFieldRange).liftNormal Ω
    have hσ := AlgHom.liftNormal_equivFieldRange_apply (M := Ω) Ez.val ψ zE
    exact hσ.symm.trans (hz σ)
  have hsub : Subsingleton (Ez →ₐ[F] Ω) := ⟨fun φ ψ ↦ (huniq φ).trans (huniq ψ).symm⟩
  have hne : Nonempty (Ez →ₐ[F] Ω) := ⟨Ez.val⟩
  have hcard : Fintype.card (Ez →ₐ[F] Ω) = 1 := Fintype.card_eq_one_iff.mpr ⟨Ez.val, huniq⟩
  have hfinrank : Module.finrank F Ez = 1 := by
    rw [← AlgHom.card_of_normal (F := F) (L := Ez) (M := Ω), hcard]
  have hdeg : (minpoly F z).natDegree = 1 := by
    rw [← IntermediateField.adjoin.finrank hz_int]; exact hfinrank
  have hmonic : (minpoly F z).Monic := minpoly.monic hz_int
  have hX : minpoly F z = Polynomial.X + Polynomial.C ((minpoly F z).coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero,
        zero_add, ← hdeg]
      exact hmonic.leadingCoeff
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C_succ,
        add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have haev := minpoly.aeval F z
  rw [hX, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg,
    ← map_neg] at haev
  exact ⟨-(minpoly F z).coeff 0, haev.symm⟩

private lemma aeval_ne_zero_of_totalDegree_pos {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF : 1 ≤ F.totalDegree) {p : Polynomial K} (hp : p ≠ 0) :
    Polynomial.aeval F p ≠ 0 := by
  rcases Nat.eq_zero_or_pos p.natDegree with hp0 | hp_pos
  · have hpC := Polynomial.eq_C_of_natDegree_eq_zero hp0
    have hc : p.coeff 0 ≠ 0 := fun h ↦ hp (by rw [hpC, h, map_zero])
    rw [hpC, Polynomial.aeval_C, algebraMap_eq]
    exact fun h0 ↦ hc (by simpa using congrArg (fun q : MvPolynomial σ K ↦ q.coeff 0) h0)
  · intro h0
    have htd := totalDegree_aeval_eq hF hp
    rw [h0, totalDegree_zero] at htd
    have hmul : 0 < p.natDegree * F.totalDegree := Nat.mul_pos hp_pos hF
    omega

private lemma evalFAlgHom_mem_nzd {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF : 1 ≤ F.totalDegree) :
    nonZeroDivisors (Polynomial K) ≤ Submonoid.comap
      ((IsScalarTower.toAlgHom K (MvPolynomial σ K)
        (FractionRing (MvPolynomial σ K))).comp (Polynomial.aeval F))
      (nonZeroDivisors (FractionRing (MvPolynomial σ K))) :=
  fun _ hp ↦ mem_nonZeroDivisors_iff_ne_zero.mpr <|
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ K)
      (FractionRing (MvPolynomial σ K)))).mpr
      (aeval_ne_zero_of_totalDegree_pos hF (mem_nonZeroDivisors_iff_ne_zero.mp hp))

/-- Embed `K(T)` into `Frac(K[σ])` via `T ↦ F` when `1 ≤ F.totalDegree`. -/
noncomputable def evalFAlgHom {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF : 1 ≤ F.totalDegree) :
    RatFunc K →ₐ[K] FractionRing (MvPolynomial σ K) :=
  RatFunc.liftAlgHom
    ((IsScalarTower.toAlgHom K (MvPolynomial σ K)
      (FractionRing (MvPolynomial σ K))).comp (Polynomial.aeval F))
    (evalFAlgHom_mem_nzd hF)

private lemma evalFAlgHom_algebraMap_poly {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF : 1 ≤ F.totalDegree) (p : Polynomial K) :
    evalFAlgHom hF (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
        (Polynomial.aeval F p) := by
  unfold evalFAlgHom
  rw [RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    map_one, div_one]; rfl

private lemma evalFAlgHom_X {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF : 1 ≤ F.totalDegree) :
    evalFAlgHom hF RatFunc.X =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) F := by
  rw [← RatFunc.algebraMap_X, evalFAlgHom_algebraMap_poly, Polynomial.aeval_X]

private lemma clear_denom_poly_over_fieldRange {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF1 : 1 ≤ F.totalDegree)
    (μ : Polynomial (evalFAlgHom hF1).fieldRange) :
    ∃ (D : Polynomial K) (c : ℕ → Polynomial K), D.Monic ∧
      ∀ k < μ.natDegree + 1,
        (evalFAlgHom hF1).equivFieldRange (algebraMap (Polynomial K) (RatFunc K) D) * μ.coeff k =
          (evalFAlgHom hF1).equivFieldRange (algebraMap (Polynomial K) (RatFunc K) (c k)) := by
  classical
  let ι := evalFAlgHom hF1
  let D : Polynomial K :=
    ∏ j ∈ Finset.range (μ.natDegree + 1), (ι.equivFieldRange.symm (μ.coeff j)).denom
  let c (k : ℕ) : Polynomial K := (ι.equivFieldRange.symm (μ.coeff k)).num *
    ∏ j ∈ (Finset.range (μ.natDegree + 1)).erase k, (ι.equivFieldRange.symm (μ.coeff j)).denom
  refine ⟨D, c, Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ RatFunc.monic_denom _, fun k hk ↦ ?_⟩
  apply Subtype.ext
  let rk := ι.equivFieldRange.symm (μ.coeff k)
  have hrk : ι rk = (μ.coeff k : FractionRing (MvPolynomial σ K)) :=
    congrArg Subtype.val (ι.equivFieldRange.apply_symm_apply (μ.coeff k))
  have hD_fac : D = rk.denom *
      ∏ j ∈ (Finset.range (μ.natDegree + 1)).erase k,
        (ι.equivFieldRange.symm (μ.coeff j)).denom :=
    (Finset.mul_prod_erase (Finset.range (μ.natDegree + 1)) _ (Finset.mem_range.mpr hk)).symm
  have hden_ne : ι (algebraMap (Polynomial K) (RatFunc K) rk.denom) ≠ 0 := by
    rw [evalFAlgHom_algebraMap_poly]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (aeval_ne_zero_of_totalDegree_pos hF1 (RatFunc.denom_ne_zero rk))
  have hnum_eq : ι (algebraMap (Polynomial K) (RatFunc K) rk.num) =
      ι (algebraMap (Polynomial K) (RatFunc K) rk.denom) *
        (μ.coeff k : FractionRing (MvPolynomial σ K)) := by
    have hnd := congrArg ι (RatFunc.num_div_denom rk)
    rw [map_div₀] at hnd
    exact ((div_eq_iff hden_ne).mp (hnd.trans hrk)).trans (mul_comm _ _)
  change ι (algebraMap (Polynomial K) (RatFunc K) D) *
      (μ.coeff k : FractionRing (MvPolynomial σ K)) =
    ι (algebraMap (Polynomial K) (RatFunc K) (c k))
  dsimp only [c]; rw [hD_fac, map_mul, map_mul, map_mul, map_mul, hnum_eq]; ring

private lemma isIntegral_clear_denom_primitive {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF1 : 1 ≤ F.totalDegree)
    {E_KF : IntermediateField (evalFAlgHom hF1).fieldRange (FractionRing (MvPolynomial σ K))}
    [Algebra.IsIntegral (evalFAlgHom hF1).fieldRange E_KF]
    (θ₀ : E_KF) :
    ∃ (θ₁ : E_KF),
      ((evalFAlgHom hF1).fieldRange⟮θ₀⟯ ≤ (evalFAlgHom hF1).fieldRange⟮θ₁⟯) ∧
      IsIntegral (MvPolynomial σ K) θ₁.1 := by
  classical
  let ι := evalFAlgHom hF1
  let KF := ι.fieldRange
  let R_X := MvPolynomial σ K
  let F_frac := FractionRing R_X
  let μ₀ := minpoly KF θ₀
  have hμ₀_monic : μ₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ₀)
  let N₀ := μ₀.natDegree
  obtain ⟨D₀_p, c₀_p, hD₀_monic, hc₀_spec⟩ := clear_denom_poly_over_fieldRange hF1 μ₀
  let d_KF : KF := ι.equivFieldRange (algebraMap (Polynomial K) (RatFunc K) D₀_p)
  have hd_KF_val : (d_KF : F_frac) = algebraMap R_X F_frac (Polynomial.aeval F D₀_p) :=
    evalFAlgHom_algebraMap_poly hF1 D₀_p
  have hd_KF_ne : d_KF ≠ 0 := fun h0 ↦
    (map_ne_zero_iff _ (IsFractionRing.injective R_X F_frac)).mpr
      (aeval_ne_zero_of_totalDegree_pos hF1 hD₀_monic.ne_zero)
      (hd_KF_val.symm.trans (congrArg Subtype.val h0))
  let θ₁ : E_KF := algebraMap KF E_KF d_KF * θ₀
  refine ⟨θ₁, ?_, ?_⟩
  · rw [IntermediateField.adjoin_simple_le_iff]
    rw [show θ₀ = algebraMap KF E_KF d_KF⁻¹ * θ₁ by
      dsimp only [θ₁]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_KF_ne, map_one, one_mul]]
    exact mul_mem (KF⟮θ₁⟯.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self KF θ₁)
  · let P_int : Polynomial R_X := Polynomial.X ^ N₀ + ∑ i : Fin N₀,
      Polynomial.C ((Polynomial.aeval F D₀_p) ^ (N₀ - 1 - (i : ℕ)) *
        Polynomial.aeval F (c₀_p i)) * Polynomial.X ^ (i : ℕ)
    refine ⟨P_int, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    change (Polynomial.eval₂RingHom (algebraMap R_X F_frac) θ₁.1) P_int = 0
    dsimp only [P_int]
    rw [map_add, map_pow, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hsum_eq : (∑ x : Fin N₀, Polynomial.eval₂ (algebraMap R_X F_frac) θ₁.1
        (Polynomial.C ((Polynomial.aeval F D₀_p) ^ (N₀ - 1 - (x : ℕ)) *
          Polynomial.aeval F (c₀_p x)) * Polynomial.X ^ (x : ℕ))) =
        ∑ k ∈ Finset.range N₀, (d_KF : F_frac) ^ N₀ * ((μ₀.coeff k : F_frac) * θ₀.1 ^ k) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.eval₂ (algebraMap R_X F_frac) θ₁.1
        (Polynomial.C ((Polynomial.aeval F D₀_p) ^ (N₀ - 1 - k) *
          Polynomial.aeval F (c₀_p k)) * Polynomial.X ^ k)) N₀]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hck := congrArg Subtype.val (hc₀_spec k (by omega))
      change (d_KF : F_frac) * (μ₀.coeff k : F_frac) =
        ι (algebraMap (Polynomial K) (RatFunc K) (c₀_p k)) at hck
      rw [evalFAlgHom_algebraMap_poly] at hck
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow,
        ← hd_KF_val, ← hck]
      change (d_KF : F_frac) ^ (N₀ - 1 - k) * ((d_KF : F_frac) * (μ₀.coeff k : F_frac)) *
          ((d_KF : F_frac) * θ₀.1) ^ k = _
      have hpow : (d_KF : F_frac) ^ N₀ =
          (d_KF : F_frac) ^ (N₀ - 1 - k) * (d_KF : F_frac) * (d_KF : F_frac) ^ k := by
        rw [← pow_succ, ← pow_add, show N₀ - 1 - k + 1 + k = N₀ by omega]
      rw [hpow, mul_pow]; ring
    have haev0 : Polynomial.aeval θ₀.1 μ₀ = 0 := by
      have h2 := congrArg (E_KF.val : E_KF →+* F_frac) (minpoly.aeval KF θ₀)
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h2
      simpa [Polynomial.aeval_def] using h2
    have hmul0 : (d_KF : F_frac) ^ N₀ * Polynomial.aeval θ₀.1 μ₀ = 0 := by rw [haev0, mul_zero]
    rw [Polynomial.aeval_eq_sum_range' (n := N₀ + 1) (by omega), Finset.sum_range_succ,
      mul_add, Finset.mul_sum, show μ₀.coeff N₀ = 1 from hμ₀_monic.leadingCoeff, one_smul,
      add_comm] at hmul0
    have hsum_smul : (∑ x ∈ Finset.range N₀, (d_KF : F_frac) ^ N₀ *
        ((μ₀.coeff x : F_frac) * θ₀.1 ^ x)) =
        ∑ x ∈ Finset.range N₀, (d_KF : F_frac) ^ N₀ * (μ₀.coeff x • θ₀.1 ^ x) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def]; rfl
    rw [hsum_eq, hsum_smul, ← hmul0]
    congr 1; change ((d_KF : F_frac) * θ₀.1) ^ N₀ = _; rw [mul_pow]

private lemma specRatFuncBaseHom_mem_nzd {K : Type*} [Field K] {m d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (m + 1)) K} (hdeg : F.totalDegree = d)
    (hlead : F.coeff (Finsupp.single 0 d) = 1) :
    nonZeroDivisors (Polynomial K) ≤ Submonoid.comap
      ((Algebra.ofId (Polynomial K) (RatFunc K)).restrictScalars K |>.comp
        (Polynomial.aeval (fiberPoly F (0 : Fin m → K))))
      (nonZeroDivisors (RatFunc K)) := by
  let f₀ : Polynomial K := fiberPoly F (0 : Fin m → K)
  have hf₀_deg : f₀.natDegree = d := fiberPoly_natDegree hdeg.le hlead (0 : Fin m → K)
  refine fun p hp ↦ mem_nonZeroDivisors_iff_ne_zero.mpr <|
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr <| ?_
  change p.aeval f₀ ≠ 0
  rw [← Polynomial.comp_eq_aeval]
  have hp_ne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
  rcases Nat.eq_zero_or_pos p.natDegree with hp0 | hp_pos
  · have hpC := Polynomial.eq_C_of_natDegree_eq_zero hp0
    rw [hpC, Polynomial.C_comp]
    exact Polynomial.C_ne_zero.mpr fun h ↦ hp_ne (by rw [hpC, h, map_zero])
  · intro h0
    have hcd := Polynomial.natDegree_comp (p := p) (q := f₀)
    rw [h0, Polynomial.natDegree_zero, hf₀_deg] at hcd
    have hmul : 0 < p.natDegree * d := Nat.mul_pos hp_pos (by omega)
    omega

/-- Specialization `K(F) →ₐ[K] K(T)` at `X₁ = ⋯ = X_m = 0` when `F` is monic of degree `d` in
`X₀`. -/
noncomputable def specRatFuncBaseHom {K : Type*} [Field K] {m d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (m + 1)) K} (hF1 : 1 ≤ F.totalDegree)
    (hdeg : F.totalDegree = d) (hlead : F.coeff (Finsupp.single 0 d) = 1) :
    (evalFAlgHom hF1).fieldRange →ₐ[K] RatFunc K :=
  (RatFunc.liftAlgHom
    ((Algebra.ofId (Polynomial K) (RatFunc K)).restrictScalars K |>.comp
      (Polynomial.aeval (fiberPoly F (0 : Fin m → K))))
    (specRatFuncBaseHom_mem_nzd hd hdeg hlead)).comp
    (evalFAlgHom hF1).equivFieldRange.symm.toAlgHom

private lemma specRatFuncBaseHom_poly {K : Type*} [Field K] {m d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (m + 1)) K} (hF1 : 1 ≤ F.totalDegree)
    (hdeg : F.totalDegree = d) (hlead : F.coeff (Finsupp.single 0 d) = 1) (p : Polynomial K) :
    specRatFuncBaseHom hd hF1 hdeg hlead
        ((evalFAlgHom hF1).equivFieldRange (algebraMap (Polynomial K) (RatFunc K) p)) =
      algebraMap (Polynomial K) (RatFunc K)
        (aeval (Fin.cases Polynomial.X (fun _ ↦ 0)) (Polynomial.aeval F p)) := by
  rw [specRatFuncBaseHom, AlgHom.comp_apply]
  change RatFunc.liftAlgHom _ _
      ((evalFAlgHom hF1).equivFieldRange.symm
        ((evalFAlgHom hF1).equivFieldRange (algebraMap (Polynomial K) (RatFunc K) p))) = _
  rw [(evalFAlgHom hF1).equivFieldRange.symm_apply_apply, RatFunc.liftAlgHom_apply,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]
  refine congrArg (algebraMap (Polynomial K) (RatFunc K)) ?_
  have hf₀_eq : fiberPoly F (0 : Fin m → K) =
      aeval (Fin.cases Polynomial.X (fun _ ↦ 0)) F := by
    rw [fiberPoly_eq_eval₂]
    suffices ∀ H : MvPolynomial (Fin (m + 1)) K,
        eval₂ (Polynomial.C.comp (algebraMap K K))
          (Fin.cases Polynomial.X (fun _ : Fin m ↦ Polynomial.C (0 : K))) H =
        aeval (Fin.cases Polynomial.X (fun _ ↦ 0)) H from this F
    intro H; induction H using MvPolynomial.induction_on with
    | C c => rw [eval₂_C, RingHom.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
        aeval_C, Polynomial.algebraMap_eq]
    | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [eval₂_mul, map_mul, hp, eval₂_X, aeval_X]
      cases i using Fin.cases <;> simp
  change (Polynomial.aeval (fiberPoly F (0 : Fin m → K))) p = _
  rw [hf₀_eq, Polynomial.aeval_algHom_apply]

private noncomputable def adjoinRootLiftAlgHom {K KF E : Type*} [Field K] [Field KF] [Field E]
    [Algebra K KF] [Algebra KF E] [Algebra K E] [IsScalarTower K KF E]
    (θ : E) (hθ_int : IsIntegral KF θ) (hθ_top : KF⟮θ⟯ = ⊤)
    (φ_KF : KF →ₐ[K] RatFunc K) (g_rat : RatFunc K)
    (hg : Polynomial.eval₂ φ_KF.toRingHom g_rat (minpoly KF θ) = 0) :
    E →ₐ[K] RatFunc K :=
  let lift_adj : AdjoinRoot (minpoly KF θ) →+* RatFunc K :=
    AdjoinRoot.lift φ_KF.toRingHom g_rat hg
  let eqv_adj : AdjoinRoot (minpoly KF θ) ≃ₐ[KF] E :=
    (IntermediateField.adjoinRootEquivAdjoin KF hθ_int).trans
      ((IntermediateField.equivOfEq hθ_top).trans IntermediateField.topEquiv)
  { lift_adj.comp eqv_adj.symm.toRingHom with
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K KF E c]
      have h1 : eqv_adj.symm (algebraMap KF E (algebraMap K KF c)) =
          AdjoinRoot.of (minpoly KF θ) (algebraMap K KF c) :=
        eqv_adj.symm.commutes (algebraMap K KF c)
      change lift_adj (eqv_adj.symm (algebraMap KF E (algebraMap K KF c))) = _
      rw [h1, AdjoinRoot.lift_of]
      exact φ_KF.commutes c }

private lemma adjoinRootLiftAlgHom_algebraMap {K KF E : Type*} [Field K] [Field KF] [Field E]
    [Algebra K KF] [Algebra KF E] [Algebra K E] [IsScalarTower K KF E]
    (θ : E) (hθ_int : IsIntegral KF θ) (hθ_top : KF⟮θ⟯ = ⊤)
    (φ_KF : KF →ₐ[K] RatFunc K) (g_rat : RatFunc K)
    (hg : Polynomial.eval₂ φ_KF.toRingHom g_rat (minpoly KF θ) = 0) (x : KF) :
    adjoinRootLiftAlgHom θ hθ_int hθ_top φ_KF g_rat hg (algebraMap KF E x) = φ_KF x := by
  let eqv_adj : AdjoinRoot (minpoly KF θ) ≃ₐ[KF] E :=
    (IntermediateField.adjoinRootEquivAdjoin KF hθ_int).trans
      ((IntermediateField.equivOfEq hθ_top).trans IntermediateField.topEquiv)
  have h1 : eqv_adj.symm (algebraMap KF E x) = AdjoinRoot.of (minpoly KF θ) x :=
    eqv_adj.symm.commutes x
  change AdjoinRoot.lift φ_KF.toRingHom g_rat hg (eqv_adj.symm (algebraMap KF E x)) = _
  rw [h1, AdjoinRoot.lift_of]; rfl

private lemma exists_spec_ratFunc_of_integral_gen {K : Type*} [Field K] {m d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (m + 1)) K} (hF1 : 1 ≤ F.totalDegree)
    (hdeg : F.totalDegree = d) (hlead : F.coeff (Finsupp.single 0 d) = 1)
    {E_KF : IntermediateField (evalFAlgHom hF1).fieldRange
      (FractionRing (MvPolynomial (Fin (m + 1)) K))}
    [Algebra.IsIntegral (evalFAlgHom hF1).fieldRange E_KF]
    (θ₁ : E_KF) (hθ₁_top : (evalFAlgHom hF1).fieldRange⟮θ₁⟯ = ⊤)
    (G : MvPolynomial (Fin (m + 1)) K)
    (hG_eq : algebraMap (MvPolynomial (Fin (m + 1)) K)
      (FractionRing (MvPolynomial (Fin (m + 1)) K)) G = θ₁.1) :
    ∃ ι_E : E_KF →ₐ[K] RatFunc K,
      ι_E (algebraMap (evalFAlgHom hF1).fieldRange E_KF
        ((evalFAlgHom hF1).equivFieldRange RatFunc.X)) =
        algebraMap (Polynomial K) (RatFunc K) (fiberPoly F (0 : Fin m → K)) := by
  classical
  let KT := RatFunc K
  let R_X := MvPolynomial (Fin (m + 1)) K
  let F_frac := FractionRing R_X
  let ι := evalFAlgHom hF1
  let KF := ι.fieldRange
  have hinj_RX_Fp : Function.Injective (algebraMap R_X F_frac) :=
    IsFractionRing.injective R_X F_frac
  let ev₀ : R_X →ₐ[K] Polynomial K := aeval (Fin.cases Polynomial.X (fun _ ↦ 0))
  let φ_KF : KF →ₐ[K] KT := specRatFuncBaseHom hd hF1 hdeg hlead
  let μ₁ : Polynomial KF := minpoly KF θ₁
  let N₁ := μ₁.natDegree
  obtain ⟨Q_den, c₁_p, hQ_den_monic, hc₁_spec⟩ := clear_denom_poly_over_fieldRange hF1 μ₁
  let q_KF : KF := ι.equivFieldRange (algebraMap (Polynomial K) KT Q_den)
  let g_rat : KT := algebraMap (Polynomial K) KT (ev₀ G)
  have hg_eval0 : Polynomial.eval₂ φ_KF.toRingHom g_rat μ₁ = 0 := by
    have hq_φ_ne : φ_KF q_KF ≠ 0 := (map_ne_zero_iff φ_KF φ_KF.injective).mpr fun h0 ↦
      (map_ne_zero_iff _ hinj_RX_Fp).mpr (aeval_ne_zero_of_totalDegree_pos hF1 hQ_den_monic.ne_zero)
        ((evalFAlgHom_algebraMap_poly hF1 Q_den).symm.trans (congrArg Subtype.val h0))
    apply mul_left_cancel₀ hq_φ_ne
    rw [mul_zero]
    have hRX_rel : ∑ k ∈ Finset.range (N₁ + 1), Polynomial.aeval F (c₁_p k) * G ^ k = 0 := by
      apply hinj_RX_Fp; rw [map_zero, map_sum]
      have hval0 : (q_KF : F_frac) * (Polynomial.aeval θ₁ μ₁ : E_KF).1 = 0 := by
        rw [minpoly.aeval KF θ₁, ZeroMemClass.coe_zero, mul_zero]
      have hval_sum : (Polynomial.aeval θ₁ μ₁ : E_KF).1 =
          ∑ k ∈ Finset.range (N₁ + 1), (μ₁.coeff k : F_frac) * θ₁.1 ^ k := by
        rw [Polynomial.aeval_eq_sum_range' (n := N₁ + 1) (by omega)]
        change (E_KF.val : E_KF →+* F_frac) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Algebra.smul_def, map_mul, map_pow]; rfl
      rw [hval_sum, Finset.mul_sum] at hval0; rw [← hval0]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hck := congrArg Subtype.val (hc₁_spec k (Finset.mem_range.mp hk))
      change (q_KF : F_frac) * (μ₁.coeff k : F_frac) = ι (algebraMap (Polynomial K) KT (c₁_p k))
        at hck
      rw [evalFAlgHom_algebraMap_poly] at hck
      rw [map_mul, map_pow, hG_eq, ← hck]; ring
    have hev_rel := congrArg (fun p ↦ algebraMap (Polynomial K) KT (ev₀ p)) hRX_rel
    rw [map_zero, map_zero, map_sum, map_sum] at hev_rel
    have hsum_ev : φ_KF q_KF * Polynomial.eval₂ φ_KF.toRingHom g_rat μ₁ =
        ∑ k ∈ Finset.range (N₁ + 1),
          algebraMap (Polynomial K) KT (ev₀ (Polynomial.aeval F (c₁_p k))) * g_rat ^ k := by
      have hpoly_sum : Polynomial.eval₂ φ_KF.toRingHom g_rat μ₁ =
          ∑ k ∈ Finset.range (N₁ + 1), φ_KF (μ₁.coeff k) * g_rat ^ k := by
        simpa using Polynomial.eval₂_eq_sum_range' (n := N₁ + 1) φ_KF.toRingHom
          (Nat.lt_succ_self N₁) g_rat
      rw [hpoly_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hφ_ck : φ_KF q_KF * φ_KF (μ₁.coeff k) =
          algebraMap (Polynomial K) KT (ev₀ (Polynomial.aeval F (c₁_p k))) := by
        rw [← map_mul, hc₁_spec k (Finset.mem_range.mp hk)]
        exact specRatFuncBaseHom_poly hd hF1 hdeg hlead (c₁_p k)
      rw [← mul_assoc, hφ_ck]
    have hsum_rx : (∑ k ∈ Finset.range (N₁ + 1),
        algebraMap (Polynomial K) KT (ev₀ (Polynomial.aeval F (c₁_p k) * G ^ k))) =
        ∑ k ∈ Finset.range (N₁ + 1),
          algebraMap (Polynomial K) KT (ev₀ (Polynomial.aeval F (c₁_p k))) * g_rat ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, map_mul, map_pow]
    exact hsum_ev.trans (hsum_rx.symm.trans hev_rel)
  refine ⟨adjoinRootLiftAlgHom θ₁ (Algebra.IsIntegral.isIntegral θ₁) hθ₁_top φ_KF g_rat hg_eval0,
    ?_⟩
  rw [adjoinRootLiftAlgHom_algebraMap, ← RatFunc.algebraMap_X]
  refine (specRatFuncBaseHom_poly hd hF1 hdeg hlead Polynomial.X).trans ?_
  rw [Polynomial.aeval_X, fiberPoly_eq_eval₂]
  suffices ∀ H : R_X, ev₀ H =
      eval₂ (Polynomial.C.comp (algebraMap K K))
        (Fin.cases Polynomial.X (fun _ : Fin m ↦ Polynomial.C (0 : K))) H from
    congrArg (algebraMap (Polynomial K) KT) (this F)
  intro H; induction H using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Polynomial.algebraMap_eq, eval₂_C, RingHom.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, eval₂_mul, hp, aeval_X, eval₂_X]
    cases i using Fin.cases <;> simp

private lemma mobius_eq_bot_of_deg_le_one {K : Type*} [Field K] {E : Type*} [Field E]
    [Algebra K E] (e_tot : RatFunc K ≃ₐ[K] E) (R_rat : RatFunc K)
    (hR_not_K : R_rat ∉ Set.range (algebraMap K (RatFunc K)))
    (hP1 : R_rat.num.natDegree ≤ 1) (hQ1 : R_rat.denom.natDegree ≤ 1)
    {KF : Type*} [Field KF] [Algebra K KF] [Algebra KF E] [IsScalarTower K KF E]
    (hR_mem : e_tot R_rat ∈ Set.range (algebraMap KF E)) (y : E) :
    y ∈ Set.range (algebraMap KF E) := by
  let KT := RatFunc K
  have hlin_eq (H : Polynomial K) (hH : H.natDegree ≤ 1) :
      H = Polynomial.C (H.coeff 1) * Polynomial.X + Polynomial.C (H.coeff 0) := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        ite_eq_right_iff.mpr (by omega), mul_zero, Polynomial.coeff_C_succ, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let p₁ := R_rat.num.coeff 1; let p₀ := R_rat.num.coeff 0
  let q₁ := R_rat.denom.coeff 1; let q₀ := R_rat.denom.coeff 0
  have hden_ne : algebraMap (Polynomial K) KT R_rat.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) KT)).mpr
      (RatFunc.denom_ne_zero R_rat)
  have hCr (c : K) : algebraMap (Polynomial K) KT (Polynomial.C c) = algebraMap K KT c := by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) KT c]
  have hmul_eq : algebraMap K KT p₁ * RatFunc.X + algebraMap K KT p₀ =
      R_rat * (algebraMap K KT q₁ * RatFunc.X + algebraMap K KT q₀) := by
    have h0 := (div_eq_iff hden_ne).mp (RatFunc.num_div_denom R_rat)
    nth_rw 1 [hlin_eq R_rat.num hP1] at h0
    nth_rw 1 [hlin_eq R_rat.denom hQ1] at h0
    rw [map_add, map_mul, RatFunc.algebraMap_X, hCr p₁, hCr p₀,
      map_add, map_mul, RatFunc.algebraMap_X, hCr q₁, hCr q₀] at h0
    exact h0
  have hmob : (R_rat * algebraMap K KT q₁ - algebraMap K KT p₁) * RatFunc.X =
      algebraMap K KT p₀ - R_rat * algebraMap K KT q₀ := by linear_combination -hmul_eq
  have hdenom_mob : R_rat * algebraMap K KT q₁ - algebraMap K KT p₁ ≠ 0 := by
    intro h0; have hsub := sub_eq_zero.mp h0
    by_cases hq₁ : q₁ = 0
    · rw [hq₁, map_zero, mul_zero] at hsub
      have hp₁ : p₁ = 0 := (map_eq_zero_iff _ (algebraMap K KT).injective).mp hsub.symm
      have hmul₀ : algebraMap K KT p₀ = R_rat * algebraMap K KT q₀ := by
        calc algebraMap K KT p₀
            = algebraMap K KT p₁ * RatFunc.X + algebraMap K KT p₀ := by
                rw [hp₁, map_zero, zero_mul, zero_add]
          _ = R_rat * (algebraMap K KT q₁ * RatFunc.X + algebraMap K KT q₀) := hmul_eq
          _ = R_rat * algebraMap K KT q₀ := by rw [hq₁, map_zero, zero_mul, zero_add]
      have hq₀ : algebraMap K KT q₀ ≠ 0 := fun hq₀0 ↦ hden_ne <| by
        have hQd : R_rat.denom = Polynomial.C q₀ := by
          rw [hlin_eq R_rat.denom hQ1, show R_rat.denom.coeff 1 = q₁ from rfl, hq₁,
            map_zero, zero_mul, zero_add]
        rw [hQd, hCr q₀, hq₀0]
      exact hR_not_K ⟨p₀ * q₀⁻¹, by
        rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact ((eq_div_iff hq₀).mpr hmul₀.symm).symm⟩
    · have hq₁_KT : algebraMap K KT q₁ ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K KT).injective).mpr hq₁
      exact hR_not_K ⟨p₁ * q₁⁻¹, by
        rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact ((eq_div_iff hq₁_KT).mpr hsub).symm⟩
  have hX_mob : RatFunc.X = (algebraMap K KT p₀ - R_rat * algebraMap K KT q₀) *
      (R_rat * algebraMap K KT q₁ - algebraMap K KT p₁)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hdenom_mob, mul_comm]; exact hmob
  have hK_mem (c : K) : e_tot (algebraMap K KT c) ∈ Set.range (algebraMap KF E) := by
    rw [e_tot.commutes, IsScalarTower.algebraMap_apply K KF E c]; exact ⟨algebraMap K KF c, rfl⟩
  have hmem_sub {a b : E} (ha : a ∈ Set.range (algebraMap KF E))
      (hb : b ∈ Set.range (algebraMap KF E)) : a - b ∈ Set.range (algebraMap KF E) := by
    rcases ha with ⟨a', rfl⟩; rcases hb with ⟨b', rfl⟩; exact ⟨a' - b', map_sub _ _ _⟩
  have hmem_mul {a b : E} (ha : a ∈ Set.range (algebraMap KF E))
      (hb : b ∈ Set.range (algebraMap KF E)) : a * b ∈ Set.range (algebraMap KF E) := by
    rcases ha with ⟨a', rfl⟩; rcases hb with ⟨b', rfl⟩; exact ⟨a' * b', map_mul _ _ _⟩
  have hmem_inv {a : E} (ha : a ∈ Set.range (algebraMap KF E)) :
      a⁻¹ ∈ Set.range (algebraMap KF E) := by
    rcases ha with ⟨a', rfl⟩; exact ⟨a'⁻¹, map_inv₀ _ _⟩
  have heX_mem : e_tot RatFunc.X ∈ Set.range (algebraMap KF E) := by
    rw [hX_mob, map_mul, map_sub, map_inv₀, map_sub, map_mul, map_mul]
    exact hmem_mul (hmem_sub (hK_mem p₀) (hmem_mul hR_mem (hK_mem q₀)))
      (hmem_inv (hmem_sub (hmem_mul hR_mem (hK_mem q₁)) (hK_mem p₁)))
  have hpoly_mem (P : Polynomial K) :
      e_tot (algebraMap (Polynomial K) KT P) ∈ Set.range (algebraMap KF E) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rcases hp with ⟨p', hp'⟩; rcases hq with ⟨q', hq'⟩
      exact ⟨p' + q', by rw [map_add, map_add, map_add, hp', hq']⟩
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) KT a,
        map_mul, map_pow]
      rcases hK_mem a with ⟨a', ha'⟩; rcases heX_mem with ⟨x', hx'⟩
      exact ⟨a' * x' ^ n, by rw [map_mul, map_pow, ha', hx']⟩
  rw [← e_tot.apply_symm_apply y, ← RatFunc.num_div_denom (e_tot.symm y), map_div₀]
  rcases hpoly_mem (e_tot.symm y).num with ⟨u', hu'⟩
  rcases hpoly_mem (e_tot.symm y).denom with ⟨v', hv'⟩
  exact ⟨u' / v', by rw [map_div₀, hu', hv']⟩

private lemma isComposite_of_integral_alg_eq {K : Type*} [Field K] {σ : Type*}
    {F : MvPolynomial σ K} (φ : Polynomial K) (hφ_deg : 2 ≤ φ.natDegree)
    (Z : FractionRing (MvPolynomial σ K))
    (hZ_eq : Polynomial.aeval Z φ =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) F) :
    F.IsComposite := by
  let R_X := MvPolynomial σ K
  let F_frac := FractionRing R_X
  have hφ_ne : φ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hφ_deg; omega
  have hlc_ne : φ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hφ_ne
  let Mφ := φ.natDegree
  have hMφ_pos : 0 < Mφ := by dsimp only [Mφ]; omega
  let P_mon : Polynomial R_X := Polynomial.X ^ Mφ +
    ((∑ i : Fin Mφ,
      Polynomial.C (C (φ.leadingCoeff⁻¹ * φ.coeff i) : R_X) * Polynomial.X ^ (i : ℕ)) -
      Polynomial.C (C φ.leadingCoeff⁻¹ * F))
  have hlt : (((∑ i : Fin Mφ,
      Polynomial.C (C (φ.leadingCoeff⁻¹ * φ.coeff i) : R_X) * Polynomial.X ^ (i : ℕ)) -
      Polynomial.C (C φ.leadingCoeff⁻¹ * F))).degree < ↑Mφ :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_sum_fin_lt _)
      (Polynomial.degree_C_le.trans_lt (WithBot.coe_pos.mpr hMφ_pos)))
  have hz_int : IsIntegral R_X Z := by
    refine ⟨P_mon, Polynomial.monic_X_pow_add hlt, ?_⟩
    change (Polynomial.eval₂RingHom (algebraMap R_X F_frac) Z) P_mon = 0
    dsimp only [P_mon]
    rw [map_add, map_sub, map_pow, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    have hsum_P : (∑ x : Fin Mφ, Polynomial.eval₂ (algebraMap R_X F_frac) Z
        (Polynomial.C (C (φ.leadingCoeff⁻¹ * φ.coeff (x : ℕ))) * Polynomial.X ^ (x : ℕ))) =
        ∑ k ∈ Finset.range Mφ,
          algebraMap K F_frac φ.leadingCoeff⁻¹ * (φ.coeff k • Z ^ k) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.eval₂ (algebraMap R_X F_frac) Z
        (Polynomial.C (C (φ.leadingCoeff⁻¹ * φ.coeff i)) * Polynomial.X ^ i)) Mφ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, ← algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K R_X F_frac, map_mul, Algebra.smul_def, mul_assoc]
    have hφ_sum := hZ_eq
    conv_lhs at hφ_sum =>
      rw [Polynomial.aeval_eq_sum_range' (n := Mφ + 1) (by omega), Finset.sum_range_succ]
    have hmul := congrArg (fun x ↦ algebraMap K F_frac φ.leadingCoeff⁻¹ * x) hφ_sum
    rw [mul_add, Finset.mul_sum, Algebra.smul_def (φ.coeff Mφ),
      show φ.coeff Mφ = φ.leadingCoeff from rfl, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hlc_ne, map_one, one_mul] at hmul
    have hC_F : algebraMap R_X F_frac (C φ.leadingCoeff⁻¹ * F) =
        algebraMap K F_frac φ.leadingCoeff⁻¹ * algebraMap R_X F_frac F := by
      rw [map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply K R_X F_frac]
    rw [hsum_P, hC_F, ← hmul]; ring
  obtain ⟨ψ, hψ⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R_X) (K := F_frac)).mp hz_int
  have hcomp := (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R_X F_frac) ψ φ).symm
  change (IsScalarTower.toAlgHom K R_X F_frac) (Polynomial.aeval ψ φ) =
    Polynomial.aeval (algebraMap R_X F_frac ψ) φ at hcomp
  rw [hψ, hZ_eq] at hcomp
  exact isComposite_iff.mpr ⟨φ, ψ, hφ_deg, IsFractionRing.injective R_X F_frac hcomp.symm⟩

/-- If a finite nontrivial intermediate extension `E / K(F)` lies inside `Frac(K[X₀, …, X_m])` for
a polynomial `F` monic in `X₀` of degree `d ≥ 2`, then `F` is composite. -/
theorem isComposite_of_nontrivial_finite_ext
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (m + 1)) K} (hF1 : 1 ≤ F.totalDegree)
    (hdeg : F.totalDegree = d) (hlead : F.coeff (Finsupp.single 0 d) = 1)
    (E_KF : IntermediateField (evalFAlgHom hF1).fieldRange
      (FractionRing (MvPolynomial (Fin (m + 1)) K)))
    (hE_fin : FiniteDimensional (evalFAlgHom hF1).fieldRange E_KF)
    (hE_ne_bot : E_KF ≠ ⊥) : F.IsComposite := by
  classical
  have _ : FiniteDimensional (evalFAlgHom hF1).fieldRange E_KF := hE_fin
  let KT := RatFunc K
  let R_X := MvPolynomial (Fin (m + 1)) K
  let F_frac := FractionRing R_X
  let ι := evalFAlgHom hF1
  let KF := ι.fieldRange
  have _ : Algebra.IsIntegral KF E_KF := Algebra.IsIntegral.of_finite KF E_KF
  have _ : Algebra.IsSeparable KF E_KF := Algebra.IsSeparable.of_integral KF E_KF
  obtain ⟨θ₀, hθ₀_top⟩ := Field.exists_primitive_element KF E_KF
  obtain ⟨θ₁, hθ₀_le, hθ₁_int⟩ := isIntegral_clear_denom_primitive hF1 θ₀
  have hθ₁_top : KF⟮θ₁⟯ = ⊤ := eq_top_iff.mpr (hθ₀_top ▸ hθ₀_le)
  obtain ⟨G, hG_eq⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R_X) (K := F_frac)).mp hθ₁_int
  obtain ⟨ι_E, hι_E_f⟩ :=
    exists_spec_ratFunc_of_integral_gen hd hF1 hdeg hlead θ₁ hθ₁_top G hG_eq
  let f₀ : Polynomial K := fiberPoly F (0 : Fin m → K)
  have hf₀_deg : f₀.natDegree = d := fiberPoly_natDegree hdeg.le hlead (0 : Fin m → K)
  let f_KF : KF := ι.equivFieldRange RatFunc.X
  let f_E : E_KF := algebraMap KF E_KF f_KF
  have hf_E_val : (f_E : F_frac) = algebraMap R_X F_frac F := evalFAlgHom_X hF1
  have hf₀_not_K : algebraMap (Polynomial K) KT f₀ ∉ Set.range (algebraMap K KT) := by
    rintro ⟨c, hc⟩
    have hc' : algebraMap (Polynomial K) KT (Polynomial.C c) = algebraMap (Polynomial K) KT f₀ := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, hc]
    have hcd := congrArg Polynomial.natDegree (IsFractionRing.injective (Polynomial K) KT hc')
    rw [Polynomial.natDegree_C, hf₀_deg] at hcd; omega
  let E' : IntermediateField K KT := ι_E.fieldRange
  have hE'_ne_bot : E' ≠ ⊥ := fun hbot ↦ hf₀_not_K <| by
    have hmem : ι_E f_E ∈ E' := ⟨f_E, rfl⟩
    rw [hbot, IntermediateField.mem_bot, hι_E_f] at hmem; exact hmem
  let e_Lur : KT ≃ₐ[K] E' := RatFunc.Luroth.algEquiv hE'_ne_bot
  let e_tot : KT ≃ₐ[K] E_KF := e_Lur.trans ι_E.equivFieldRange.symm
  let R_rat : KT := e_tot.symm f_E
  have he_tot_R : e_tot R_rat = f_E := e_tot.apply_symm_apply f_E
  have he_Lur_R : (e_Lur R_rat : KT) = algebraMap (Polynomial K) KT f₀ := by
    have h1 : ι_E (e_tot R_rat) = (e_Lur R_rat : KT) :=
      congrArg Subtype.val (ι_E.equivFieldRange.apply_symm_apply (e_Lur R_rat))
    rw [← h1, he_tot_R, hι_E_f]
  let z_gen : KT := RatFunc.Luroth.generator E'
  have hz_nc : z_gen ∉ Set.range (algebraMap K KT) := fun ⟨c, hc⟩ ↦
    RatFunc.Luroth.transcendental_generator hE'_ne_bot
      (by change IsAlgebraic K z_gen; rw [← hc]; exact isAlgebraic_algebraMap c)
  have heval_R : Polynomial.aeval z_gen R_rat.num / Polynomial.aeval z_gen R_rat.denom =
      algebraMap (Polynomial K) KT f₀ :=
    (RatFunc.Luroth.algEquiv_apply hE'_ne_bot R_rat).symm.trans he_Lur_R
  have hQ_eval_ne : Polynomial.aeval z_gen R_rat.denom ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at heval_R
    have hf₀_ne : f₀ ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hf₀_deg; omega
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) KT)).mpr hf₀_ne heval_R.symm
  have hR_not_K : R_rat ∉ Set.range (algebraMap K KT) := fun ⟨c, hc⟩ ↦ hf₀_not_K <| by
    rw [← he_Lur_R, ← hc]; exact ⟨c, (e_Lur.commutes c) ▸ rfl⟩
  have hdeg_gt : ¬ (R_rat.num.natDegree ≤ 1 ∧ R_rat.denom.natDegree ≤ 1) := by
    rintro ⟨hP1, hQ1⟩
    apply hE_ne_bot; rw [eq_bot_iff]; intro y _
    obtain ⟨c, hc⟩ :=
      mobius_eq_bot_of_deg_le_one e_tot R_rat hR_not_K hP1 hQ1 ⟨f_KF, he_tot_R.symm⟩ ⟨y, ‹_›⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨Z'_rat, φ, hφ_deg, hφ_eq⟩ :=
    exists_poly_comp_of_ratFunc_eval_eq_poly hz_nc hdeg_gt hQ_eval_ne heval_R
  let toFp : KT →ₐ[K] F_frac := E_KF.val.restrictScalars K |>.comp e_tot.toAlgHom
  have htoFp_eq : Polynomial.aeval (toFp Z'_rat) φ = algebraMap R_X F_frac F := by
    have h1 := (Polynomial.aeval_algHom_apply toFp Z'_rat φ).symm
    change toFp (Polynomial.aeval Z'_rat φ) = Polynomial.aeval (toFp Z'_rat) φ at h1
    rw [← h1, hφ_eq]
    change (e_tot R_rat : F_frac) = _
    rw [he_tot_R, hf_E_val]
  exact isComposite_of_integral_alg_eq φ hφ_deg (toFp Z'_rat) htoFp_eq

private lemma irreducible_map_sub_C_X_algClosure_of_monic
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (m + 1)) K} (hF : ¬ F.IsComposite)
    (hdeg : F.totalDegree = d) (hlead : F.coeff (Finsupp.single 0 d) = 1) :
    Irreducible (F.map (algebraMap K (AlgebraicClosure (RatFunc K))) -
      C (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X)) := by
  classical
  have hF1 : 1 ≤ F.totalDegree := by omega
  let KT := RatFunc K; let L := AlgebraicClosure KT
  let t_L : L := algebraMap KT L RatFunc.X
  let F_L : MvPolynomial (Fin (m + 1)) L := F.map (algebraMap K L) - C t_L
  have hF_L_deg : F_L.totalDegree = d := (totalDegree_map_sub_C_eq hF1 t_L).trans hdeg
  have hF_L_ne : F_L ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hF_L_deg; omega
  have hF_L_nu : ¬ IsUnit F_L := fun hu ↦ by have h0 := totalDegree_eq_zero_of_isUnit hu; omega
  by_contra hred
  have hex_prod : ∃ P₁ P₂ : MvPolynomial (Fin (m + 1)) L,
      F_L = P₁ * P₂ ∧ ¬ IsUnit P₁ ∧ ¬ IsUnit P₂ := by
    by_contra hall; push Not at hall
    exact hred ⟨hF_L_nu, fun P₁ P₂ hEq ↦ by
      by_contra hb; push Not at hb; exact hb.2 (hall P₁ P₂ hEq hb.1)⟩
  obtain ⟨P₁, P₂, hP₁₂_eq, hP₁_nu, hP₂_nu⟩ := hex_prod
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ hF_L_ne (by rw [hP₁₂_eq, h0, zero_mul])
  have hP₂_ne : P₂ ≠ 0 := fun h0 ↦ hF_L_ne (by rw [hP₁₂_eq, h0, mul_zero])
  have hP₁_pos :=
    Nat.pos_of_ne_zero ((isUnit_iff_totalDegree_eq_zero_of_field hP₁_ne).not.mp hP₁_nu)
  have hP₂_pos :=
    Nat.pos_of_ne_zero ((isUnit_iff_totalDegree_eq_zero_of_field hP₂_ne).not.mp hP₂_nu)
  have hP_sum : P₁.totalDegree + P₂.totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hP₁_ne hP₂_ne, ← hP₁₂_eq, hF_L_deg]
  let R_X := MvPolynomial (Fin (m + 1)) K
  let F_frac := FractionRing R_X; let Ω := AlgebraicClosure F_frac
  have hinj_RX_Fp : Function.Injective (algebraMap R_X F_frac) :=
    IsFractionRing.injective R_X F_frac
  have hinj_Fp_Ω : Function.Injective (algebraMap F_frac Ω) := (algebraMap F_frac Ω).injective
  have hinj_RX_Ω : Function.Injective (algebraMap R_X Ω) := by
    rw [IsScalarTower.algebraMap_eq R_X F_frac Ω]; exact hinj_Fp_Ω.comp hinj_RX_Fp
  let ι := evalFAlgHom hF1
  let j : L →+* Ω :=
    let _ : Algebra KT Ω := ((algebraMap F_frac Ω).comp ι.toRingHom).toAlgebra
    (IsAlgClosed.lift (M := Ω) (R := KT) (S := L)).toRingHom
  have hj_KT (q : KT) : j (algebraMap KT L q) = algebraMap F_frac Ω (ι q) := by
    let _ : Algebra KT Ω := ((algebraMap F_frac Ω).comp ι.toRingHom).toAlgebra
    exact (IsAlgClosed.lift (M := Ω) (R := KT) (S := L)).commutes q
  have hj_K (c : K) : j (algebraMap K L c) = algebraMap K Ω c := by
    rw [IsScalarTower.algebraMap_apply K KT L c, hj_KT, ι.commutes,
      IsScalarTower.algebraMap_apply K F_frac Ω c]
  have hj_t : j t_L = algebraMap R_X Ω F := by
    rw [hj_KT, evalFAlgHom_X, ← IsScalarTower.algebraMap_apply R_X F_frac Ω F]
  let F_Fp : MvPolynomial (Fin (m + 1)) F_frac :=
    F.map (algebraMap K F_frac) - C (algebraMap R_X F_frac F)
  have hF_Ω_Fp : F_L.map j = F_Fp.map (algebraMap F_frac Ω) := by
    dsimp only [F_L, F_Fp]
    rw [map_sub, map_sub, MvPolynomial.map_map, MvPolynomial.map_map, map_C, map_C, hj_t,
      IsScalarTower.algebraMap_apply R_X F_frac Ω F,
      show j.comp (algebraMap K L) = (algebraMap F_frac Ω).comp (algebraMap K F_frac) by
        ext c; exact (hj_K c).trans (IsScalarTower.algebraMap_apply K F_frac Ω c)]
  have hF_Ω_K : F_L.map j = F.map (algebraMap K Ω) - C (algebraMap R_X Ω F) := by
    dsimp only [F_L]
    rw [map_sub, MvPolynomial.map_map, map_C, hj_t,
      show j.comp (algebraMap K L) = algebraMap K Ω by ext c; exact hj_K c]
  let x_gen : Fin (m + 1) → Ω := fun i ↦ algebraMap R_X Ω (X i)
  have heval_map_K (H : R_X) : eval x_gen (H.map (algebraMap K Ω)) = algebraMap R_X Ω H := by
    induction H using MvPolynomial.induction_on with
    | C c => rw [map_C, eval_C, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply K R_X Ω]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, x_gen]
  have hev_F_Ω : eval x_gen (F_L.map j) = 0 := by
    rw [hF_Ω_K, map_sub, heval_map_K, eval_C, sub_self]
  have hpderiv_F_ne : pderiv 0 F ≠ 0 := fun h0 ↦ by
    have hc : (pderiv 0 F).coeff (Finsupp.single 0 (d - 1)) = 0 := by simp [h0]
    rw [coeff_pderiv, show Finsupp.single (0 : Fin (m + 1)) (d - 1) +
      Finsupp.single 0 1 = Finsupp.single 0 d by rw [← Finsupp.single_add]; congr 1; omega] at hc
    rw [hlead, one_mul, Finsupp.single_eq_same,
      show ((d - 1 : ℕ) : K) + 1 = (d : K) by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  have hpderiv_F_Ω : eval x_gen (pderiv 0 (F_L.map j)) ≠ 0 := by
    rw [hF_Ω_K, map_sub, pderiv_C, sub_zero, pderiv_map, heval_map_K]
    exact (map_ne_zero_iff (algebraMap R_X Ω) hinj_RX_Ω).mpr hpderiv_F_ne
  have hex_D : ∃ k : ℕ, ∃ D : MvPolynomial (Fin (m + 1)) L,
      D.totalDegree = k ∧ D ∣ F_L ∧ eval x_gen (D.map j) = 0 := by
    have hprod0 : eval x_gen (P₁.map j) * eval x_gen (P₂.map j) = 0 := by
      rw [← map_mul, ← map_mul, ← hP₁₂_eq, hev_F_Ω]
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exact ⟨P₁.totalDegree, P₁, rfl, ⟨P₂, hP₁₂_eq⟩, h1⟩
    · exact ⟨P₂.totalDegree, P₂, rfl, ⟨P₁, hP₁₂_eq.trans (mul_comm _ _)⟩, h2⟩
  let k₀ := Nat.find hex_D
  obtain ⟨D₀, hD₀_deg, hD₀_dvd, hD₀_ev⟩ := Nat.find_spec hex_D
  have hk₀_lt : k₀ < d := by
    have hprod0 : eval x_gen (P₁.map j) * eval x_gen (P₂.map j) = 0 := by
      rw [← map_mul, ← map_mul, ← hP₁₂_eq, hev_F_Ω]
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · have hle := Nat.find_min' hex_D ⟨P₁, rfl, ⟨P₂, hP₁₂_eq⟩, h1⟩; omega
    · have hle := Nat.find_min' hex_D ⟨P₂, rfl, ⟨P₁, hP₁₂_eq.trans (mul_comm _ _)⟩, h2⟩; omega
  have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ hF_L_ne (zero_dvd_iff.mp (h0 ▸ hD₀_dvd))
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hC := totalDegree_eq_zero_iff_eq_C.mp (by omega : D₀.totalDegree = 0)
    have hc_ne : D₀.coeff 0 ≠ 0 := fun h ↦ hD₀_ne (by rw [hC, h, map_zero])
    rw [hC, map_C, eval_C] at hD₀_ev
    exact (map_ne_zero_iff j j.injective).mpr hc_ne hD₀_ev
  have hD₀_irr : Irreducible D₀ := by
    refine ⟨fun hu ↦ by have h0 := totalDegree_eq_zero_of_isUnit hu; omega, fun U V hUV ↦ ?_⟩
    by_contra hboth; push Not at hboth; obtain ⟨hU_nu, hV_nu⟩ := hboth
    have hU_ne : U ≠ 0 := fun h0 ↦ hD₀_ne (by rw [hUV, h0, zero_mul])
    have hV_ne : V ≠ 0 := fun h0 ↦ hD₀_ne (by rw [hUV, h0, mul_zero])
    have hU_pos :=
      Nat.pos_of_ne_zero ((isUnit_iff_totalDegree_eq_zero_of_field hU_ne).not.mp hU_nu)
    have hV_pos :=
      Nat.pos_of_ne_zero ((isUnit_iff_totalDegree_eq_zero_of_field hV_ne).not.mp hV_nu)
    have hsum : U.totalDegree + V.totalDegree = k₀ := by
      rw [← totalDegree_mul_of_isDomain hU_ne hV_ne, ← hUV, hD₀_deg]
    have hp0 : eval x_gen (U.map j) * eval x_gen (V.map j) = 0 := by
      rw [← map_mul, ← map_mul, ← hUV, hD₀_ev]
    rcases mul_eq_zero.mp hp0 with h1 | h2
    · exact Nat.find_min hex_D (m := U.totalDegree) (by omega)
        ⟨U, rfl, dvd_trans ⟨V, hUV⟩ hD₀_dvd, h1⟩
    · exact Nat.find_min hex_D (m := V.totalDegree) (by omega)
        ⟨V, rfl, dvd_trans ⟨U, hUV.trans (mul_comm _ _)⟩ hD₀_dvd, h2⟩
  obtain ⟨s₀, hs₀_mem⟩ := support_nonempty.mpr hD₀_ne
  have hs₀_ne : D₀.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀_mem
  let A : MvPolynomial (Fin (m + 1)) L := C (D₀.coeff s₀)⁻¹ * D₀
  have hA_s₀ : A.coeff s₀ = 1 := by simp [A, coeff_C_mul, inv_mul_cancel₀ hs₀_ne]
  have hA_irr : Irreducible A :=
    (Associated.irreducible_iff ⟨Units.map C.toMonoidHom (Units.mk0 (D₀.coeff s₀)⁻¹
      (inv_ne_zero hs₀_ne)), by simp [A, mul_comm]⟩).mp hD₀_irr
  have hA_deg : A.totalDegree = k₀ :=
    (totalDegree_C_mul_of_ne_zero (inv_ne_zero hs₀_ne) hD₀_ne).trans hD₀_deg
  obtain ⟨B_raw, hFL_raw⟩ := hD₀_dvd
  let B : MvPolynomial (Fin (m + 1)) L := C (D₀.coeff s₀) * B_raw
  have hFL_AB : F_L = A * B := by
    calc F_L = 1 * (D₀ * B_raw) := by rw [one_mul, hFL_raw]
      _ = (C (D₀.coeff s₀)⁻¹ * C (D₀.coeff s₀)) * (D₀ * B_raw) := by
          rw [← C_mul, inv_mul_cancel₀ hs₀_ne, C_1]
      _ = A * B := by dsimp only [A, B]; ring
  have hB_ne : B ≠ 0 := fun h0 ↦ hF_L_ne (by rw [hFL_AB, h0, mul_zero])
  have hB_pos : 1 ≤ B.totalDegree := by
    have hsum := totalDegree_mul_of_isDomain hA_irr.ne_zero hB_ne
    rw [← hFL_AB, hF_L_deg, hA_deg] at hsum; omega
  let A_Ω := A.map j; let B_Ω := B.map j
  have hA_Ω_irr : Irreducible A_Ω := by
    let _ : Algebra L Ω := j.toAlgebra; exact irreducible_map_of_isAlgClosed hA_irr
  have hA_Ω_ev : eval x_gen A_Ω = 0 := by
    dsimp only [A_Ω, A]; rw [map_mul, map_C, map_mul, hD₀_ev, mul_zero]
  have hF_Ω_AB : F_L.map j = A_Ω * B_Ω := by rw [hFL_AB, map_mul]
  have hB_Ω_ev_ne : eval x_gen B_Ω ≠ 0 := fun hB0 ↦ hpderiv_F_Ω <| by
    rw [hF_Ω_AB, pderiv_mul, map_add, map_mul, map_mul, hA_Ω_ev, hB0, mul_zero, zero_mul, add_zero]
  have hA_Ω_s₀ : A_Ω.coeff s₀ = 1 := by rw [coeff_map, hA_s₀, map_one]
  have hGal_inv (σ : Ω ≃ₐ[F_frac] Ω) :
      A_Ω.map σ.toRingHom = A_Ω ∧ B_Ω.map σ.toRingHom = B_Ω := by
    have hF_fix : (F_L.map j).map σ.toRingHom = F_L.map j := by
      rw [hF_Ω_Fp, MvPolynomial.map_map,
        show σ.toRingHom.comp (algebraMap F_frac Ω) = algebraMap F_frac Ω by
          ext x; exact σ.commutes x]
    have hx_fix (i : Fin (m + 1)) : σ (x_gen i) = x_gen i := by
      dsimp only [x_gen]; rw [IsScalarTower.algebraMap_apply R_X F_frac Ω (X i)]; exact σ.commutes _
    have hAσ_ev : eval x_gen (A_Ω.map σ.toRingHom) = 0 := by
      rw [eval_map]
      have hev : σ.toRingHom (eval₂ (RingHom.id Ω) x_gen A_Ω) = eval₂ σ.toRingHom x_gen A_Ω := by
        rw [hom_eval₂, RingHom.comp_id,
          show (fun i ↦ σ.toRingHom (x_gen i)) = x_gen from _root_.funext hx_fix]
      rw [← hev, show eval₂ (RingHom.id Ω) x_gen A_Ω = eval x_gen A_Ω from rfl, hA_Ω_ev, map_zero]
    have hAσ_irr : Irreducible (A_Ω.map σ.toRingHom) :=
      (MulEquiv.irreducible_iff (mapEquiv _ σ.toRingEquiv)).mpr hA_Ω_irr
    have hprod_eq : (A_Ω.map σ.toRingHom) * (B_Ω.map σ.toRingHom) = A_Ω * B_Ω := by
      rw [← map_mul, ← hF_Ω_AB, hF_fix, hF_Ω_AB]
    have hdvd_A : A_Ω.map σ.toRingHom ∣ A_Ω :=
      ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hAσ_irr).dvd_or_dvd
        ⟨B_Ω.map σ.toRingHom, hprod_eq.symm⟩).resolve_right
        fun ⟨Q, hQ⟩ ↦ hB_Ω_ev_ne (by rw [hQ, map_mul, hAσ_ev, zero_mul])
    obtain ⟨u, hu⟩ := hAσ_irr.associated_of_dvd hA_Ω_irr hdvd_A
    have hu_C : (u : MvPolynomial (Fin (m + 1)) Ω) =
        C ((u : MvPolynomial (Fin (m + 1)) Ω).coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp (totalDegree_eq_zero_of_isUnit u.isUnit)
    have hcs₀ := congrArg (fun q ↦ q.coeff s₀) hu
    rw [hu_C, mul_comm, coeff_C_mul, coeff_map, hA_Ω_s₀, map_one, mul_one] at hcs₀
    have hA_eq : A_Ω.map σ.toRingHom = A_Ω := by
      calc A_Ω.map σ.toRingHom = A_Ω.map σ.toRingHom * C 1 := by rw [C_1, mul_one]
        _ = A_Ω.map σ.toRingHom * u := by rw [hu_C, hcs₀]
        _ = A_Ω := hu
    refine ⟨hA_eq, ?_⟩
    rw [hA_eq] at hprod_eq
    exact mul_left_cancel₀ hA_Ω_irr.ne_zero hprod_eq
  obtain ⟨A_F, hAF_map⟩ := exists_map_eq_of_coeff_mem_range (algebraMap F_frac Ω) A_Ω fun s _ ↦
    mem_range_algebraMap_of_forall_algEquiv_eq fun σ ↦ by
      have h := congrArg (fun q ↦ q.coeff s) (hGal_inv σ).1; rwa [coeff_map] at h
  obtain ⟨B_F, hBF_map⟩ := exists_map_eq_of_coeff_mem_range (algebraMap F_frac Ω) B_Ω fun s _ ↦
    mem_range_algebraMap_of_forall_algEquiv_eq fun σ ↦ by
      have h := congrArg (fun q ↦ q.coeff s) (hGal_inv σ).2; rwa [coeff_map] at h
  have hFp_AB : F_Fp = A_F * B_F := by
    apply map_injective (algebraMap F_frac Ω) hinj_Fp_Ω
    rw [map_mul, hAF_map, hBF_map, ← hF_Ω_AB, hF_Ω_Fp]
  have hAF_pos : 1 ≤ A_F.totalDegree := by
    have hmap_td : (A_F.map (algebraMap F_frac Ω)).totalDegree = A_F.totalDegree := by
      rw [totalDegree, totalDegree, support_map_of_injective _ hinj_Fp_Ω]
    have hA_td : A_Ω.totalDegree = A.totalDegree := by
      rw [totalDegree, totalDegree, support_map_of_injective _ j.injective]
    rw [← hmap_td, hAF_map, hA_td]; omega
  have hBF_pos : 1 ≤ B_F.totalDegree := by
    have hmap_td : (B_F.map (algebraMap F_frac Ω)).totalDegree = B_F.totalDegree := by
      rw [totalDegree, totalDegree, support_map_of_injective _ hinj_Fp_Ω]
    have hB_td : B_Ω.totalDegree = B.totalDegree := by
      rw [totalDegree, totalDegree, support_map_of_injective _ j.injective]
    rw [← hmap_td, hBF_map, hB_td]; omega
  let KF := ι.fieldRange
  have hint_of_eq_j {x : F_frac} {y : L} (hxy : algebraMap F_frac Ω x = j y) :
      IsIntegral KF x := by
    have hy_int : IsIntegral KT y := Algebra.IsIntegral.isIntegral y
    refine ⟨(minpoly KT y).map ι.equivFieldRange.toRingHom, (minpoly.monic hy_int).map _, ?_⟩
    apply hinj_Fp_Ω
    have haev := congrArg j (minpoly.aeval KT y)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at haev
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hxy, ← haev]
    congr 1; ext q; exact (hj_KT q).symm
  let S_fin : Finset F_frac := A_F.support.image A_F.coeff ∪ B_F.support.image B_F.coeff
  have hS_int : ∀ x ∈ (S_fin : Set F_frac), IsIntegral KF x := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
    · exact hint_of_eq_j (by rw [← coeff_map, hAF_map, coeff_map])
    · exact hint_of_eq_j (by rw [← coeff_map, hBF_map, coeff_map])
  let E_KF : IntermediateField KF F_frac := IntermediateField.adjoin KF (S_fin : Set F_frac)
  have hE_fin : FiniteDimensional KF E_KF := IntermediateField.finiteDimensional_adjoin hS_int
  have hE_ne_bot : E_KF ≠ ⊥ := by
    intro hbot
    have hmem_KF {P : MvPolynomial (Fin (m + 1)) F_frac}
        (hsub : ∀ s ∈ P.support, P.coeff s ∈ S_fin) :
        ∀ s ∈ P.support, P.coeff s ∈ Set.range ι.toRingHom := fun s hs ↦ by
      have hE : P.coeff s ∈ E_KF := IntermediateField.subset_adjoin KF _ (hsub s hs)
      rw [hbot] at hE; obtain ⟨c, hc⟩ := hE; obtain ⟨q, hq⟩ := c.2; exact ⟨q, hq.trans hc⟩
    obtain ⟨A_KT, hAKT⟩ := exists_map_eq_of_coeff_mem_range ι.toRingHom A_F
      (hmem_KF fun s hs ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
    obtain ⟨B_KT, hBKT⟩ := exists_map_eq_of_coeff_mem_range ι.toRingHom B_F
      (hmem_KF fun s hs ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
    have hF_KT_eq : F.map (algebraMap K KT) - C RatFunc.X = A_KT * B_KT := by
      apply map_injective ι.toRingHom ι.injective
      rw [map_sub, MvPolynomial.map_map, map_C, show ι.toRingHom RatFunc.X = ι RatFunc.X from rfl,
        evalFAlgHom_X, map_mul, hAKT, hBKT, ← hFp_AB]
      dsimp only [F_Fp]
      rw [show ι.toRingHom.comp (algebraMap K KT) = algebraMap K F_frac by
        ext c; exact ι.commutes c]
    have hAKT_deg : A_KT.totalDegree = A_F.totalDegree := by
      rw [← hAKT, totalDegree, totalDegree, support_map_of_injective _ ι.injective]
    have hBKT_deg : B_KT.totalDegree = B_F.totalDegree := by
      rw [← hBKT, totalDegree, totalDegree, support_map_of_injective _ ι.injective]
    rcases (irreducible_map_sub_C_X (F := F) hF1).isUnit_or_isUnit hF_KT_eq with hu | hu <;>
      (have h0 := totalDegree_eq_zero_of_isUnit hu; omega)
  exact hF (isComposite_of_nontrivial_finite_ext hd hF1 hdeg hlead E_KF hE_fin hE_ne_bot)

/-- **Generic fiber absolute irreducibility**: over an algebraically closed field `K` of
characteristic `0`, if `F ∈ K[X₀, …, X_{n-1}]` is non-composite, then `F(X) - T` is absolutely
irreducible over the rational function field `K(T)`. -/
theorem isAbsolutelyIrreducible_sub_C_X_of_not_isComposite
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {F : MvPolynomial (Fin n) K} (hF : ¬ F.IsComposite) :
    (F.map (algebraMap K (RatFunc K)) - C RatFunc.X).IsAbsolutelyIrreducible := by
  have hd_pos : 1 ≤ F.totalDegree := totalDegree_pos_of_not_isComposite hF
  rcases n with _ | m
  · exfalso
    rw [show F.totalDegree = 0 by
      classical
      rw [totalDegree]
      refine Finset.sup_eq_zero.mpr fun s _ ↦ ?_
      rw [Subsingleton.elim s 0]; simp] at hd_pos
    omega
  · set KT := RatFunc K; set L := AlgebraicClosure KT
    rw [isAbsolutelyIrreducible_iff_of_isAlgClosed L, map_sub, MvPolynomial.map_map, map_C,
      ← IsScalarTower.algebraMap_eq K KT L]
    set d := F.totalDegree
    rcases eq_or_ne d 1 with hd1 | hd_ne1
    · exact irreducible_of_totalDegree_eq_one_of_field
        ((totalDegree_map_sub_C_eq hd_pos _).trans hd1)
    · obtain ⟨e, he_deg, he_lead⟩ :=
        exists_algEquiv_coeff_single_zero_eq_one (by omega) (rfl : F.totalDegree = d)
      have he_ncomp : ¬ (e F).IsComposite := fun hc ↦ hF ((isComposite_algEquiv_iff e).mp hc)
      have hirr :=
        irreducible_map_sub_C_X_algClosure_of_monic (by omega) he_ncomp he_deg he_lead
      rw [← liftMvAlgEquiv_map_sub_C (A := L) e F] at hirr
      exact (MulEquiv.irreducible_iff (liftMvAlgEquiv (A := L) e).toRingEquiv).mp hirr

end GenericFiber


end MvPolynomial
