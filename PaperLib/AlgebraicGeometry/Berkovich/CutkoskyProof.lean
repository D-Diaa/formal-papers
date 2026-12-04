module

public import PaperLib.AlgebraicGeometry.Positivity.Volume
public import PaperLib.AlgebraicGeometry.Variety.Basic

import PaperLib.AlgebraicGeometry.Berkovich.CartierSeries
import PaperLib.AlgebraicGeometry.Berkovich.LeafMultiplicity
import PaperLib.AlgebraicGeometry.Berkovich.ValuationExtension.ExtensionData
import PaperLib.AlgebraicGeometry.Berkovich.ValuationExtension.MinpolyBounds
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ValuationExtension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Proof of Cutkosky's Volume-as-a-Limit Theorem

This module completes the proof under standard Lean axioms of Cutkosky's volume-as-a-limit
theorem
(`AlgebraicGeometry.CutkoskyProof.cutkosky_volume_limit_proof`) for every proper algebraic variety
$X$ over an arbitrary field $k$ and every Picard line-bundle class $a \in \mathrm{Pic}(X)$:

1. **Noether Normalization & Valuation Setup** (`exists_noetherNormalization_extension`,
   `exists_cartier_valuation_setup`): on a proper variety $X$ of dimension $d \ge 1$, apply
   Noether normalization to the coordinate ring of an affine chart $U_0$ of a Cartier trivializing
   cover, extend the lexicographic flag valuation on $k(X_0, \dots, X_{d-1})$ to a rank-$d$
   valuation $v$ on $k(X)$ with finite residue degree $[k_v : k] < \infty$, and combine the
   valuative criterion of properness (`exists_chart_range_le_valuationSubring`) with the valuation
   characterization of integral closure (`iInf_valuationSubring_superset`) to establish uniform
   boundedness of the rescaled valuation semigroup of the Cartier linear series $W_\bullet$.
2. **Universal Finite Cohomology & Polynomial Growth Bound**
   (`finiteCohomology_and_finrank_poly_bound`): deduce $\dim_k H^0(X, a^m) < \infty$ for all
   $m \in \mathbb{N}$ and $\dim_k H^0(X, a^m) \le C (m + 1)^{\dim_k X}$ on every proper variety
   $X$ over $k$ (both $d = 0$ and $d \ge 1$).
3. **Full Group Generation & Convergence** (`cutkosky_volume_limit_proof`): when
   $\mathrm{vol}^{\infty}_{k,d}(X, a) = 0$, the volume ratio converges trivially to $0$. When
   $\mathrm{vol}^{\infty}_{k,d}(X, a) > 0$, clear denominators of the local Cartier equations and
   valuation-basis functions on every chart $U_i$, apply the universal degree-$(d-1)$ polynomial
   bound to the finitely many integral closed subvarieties corresponding to the minimal primes of
   those denominators, extract a nonzero global section $s \in H^0(X, mD)$ vanishing on all of
   them, take a uniform radical power $h = f^N$ to generate the full lattice
   $\Gamma \times \mathbb{Z}$, and conclude convergence by
   `tendsto_finrank_div_pow_of_finite_residueField`.

## Main declarations

- `AlgebraicGeometry.CutkoskyProof.finiteCohomology_and_finrank_poly_bound`: universal
  finite-dimensionality of $H^0(X, a^m)$ and degree-$\mathrm{dim}_k X$ polynomial section-growth
  bound on proper varieties over arbitrary fields.
- `AlgebraicGeometry.CutkoskyProof.cutkosky_volume_limit_proof`: proof in Lean under standard
  Lean axioms of Cutkosky's volume-as-a-limit theorem on proper varieties over arbitrary fields.
-/

open AlgebraicGeometry CategoryTheory Filter MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass
open scoped ENNReal NNReal Topology

universe u

namespace AlgebraicGeometry.CutkoskyProof

public section

noncomputable section

/-! ### Part 1: Integral Closure via Valuation Subrings and Noether Normalization -/

section AlgebraicSetup

/-- An element of a field `K` that lies in every valuation subring of `K` containing the image
of `R` is integral over `R`. -/
private lemma mem_integralClosure_of_forall_valuationSubring {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {x : K}
    (hx : ∀ V : ValuationSubring K, (algebraMap R K).range ≤ V.toSubring → x ∈ V) :
    x ∈ integralClosure R K := by
  let S : Subring K := (algebraMap R K).range
  have hxS : x ∈ integralClosure S K := by
    have hmem :
        x ∈ ⨅ V : {V : ValuationSubring K // (S : Set K) ⊆ V.toSubring}, V.1.toSubring := by
      rw [Subring.mem_iInf]
      rintro ⟨V, hV⟩
      exact hx V hV
    rw [iInf_valuationSubring_superset, Subring.closure_eq] at hmem
    exact hmem
  obtain ⟨p, hp, hpeval⟩ := hxS
  let n : ℕ := p.natDegree
  have hex : ∀ j : ℕ, ∃ r : R, algebraMap R K r = (p.coeff j : K) := fun j ↦ (p.coeff j).2
  choose r hr using hex
  let q : Polynomial R :=
    Polynomial.X ^ n + ∑ j ∈ Finset.range n, Polynomial.C (r j) * Polynomial.X ^ j
  refine ⟨q, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (n : WithBot ℕ))]
    intro j hj
    exact (Polynomial.degree_C_mul_X_pow_le j _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  · have hq : Polynomial.aeval x q = Polynomial.aeval x p := by
      have h1 : Polynomial.aeval x q =
          x ^ n + ∑ j ∈ Finset.range n, algebraMap R K (r j) * x ^ j := by
        simp [q, map_add, map_sum, map_pow, map_mul]
      rw [h1, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul,
        add_comm (∑ _ ∈ _, _)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hr j, Algebra.smul_def]
      rfl
    exact hq.trans hpeval

/-- In a field extension `K / F`, the inverse of a nonzero element `y` integral over `F` lies in
the `F`-span of the powers of `y` (hence in any `F`-submodule containing all powers of `y`). -/
private lemma inv_mem_span_of_isIntegral {F K : Type*} [Field F] [Field K] [Algebra F K]
    {S : Set K} {y : K} (hy0 : y ≠ 0) (hyint : _root_.IsIntegral F y)
    (hpow : ∀ m : ℕ, y ^ m ∈ S) :
    y⁻¹ ∈ Submodule.span F S := by
  let p : Polynomial F := minpoly F y
  have hp_irr : Irreducible p := minpoly.irreducible hyint
  have hp0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨q, hq⟩ := hX_dvd
    rcases hp_irr.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · have hq0 : Polynomial.aeval y q ≠ 0 := by
        obtain ⟨c, hc, hqc⟩ := Polynomial.isUnit_iff.mp hu
        rw [← hqc, Polynomial.aeval_C]
        exact (_root_.map_ne_zero _).mpr hc.ne_zero
      have haev : Polynomial.aeval y p = 0 := minpoly.aeval F y
      rw [hq, map_mul, Polynomial.aeval_X] at haev
      exact (mul_ne_zero hy0 hq0) haev
  have hdiv : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) :=
    (Polynomial.X_mul_divX_add p).symm
  have haev : y * Polynomial.aeval y p.divX + algebraMap F K (p.coeff 0) = 0 := by
    have h : Polynomial.aeval y p = 0 := minpoly.aeval F y
    rw [hdiv, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    exact h
  have hinv_eq : y⁻¹ = (-(p.coeff 0)⁻¹) • Polynomial.aeval y p.divX := by
    have hcK : algebraMap F K (p.coeff 0) ≠ 0 := (_root_.map_ne_zero _).mpr hp0
    have hmul : y * ((-(p.coeff 0)⁻¹) • Polynomial.aeval y p.divX) = 1 := by
      rw [Algebra.smul_def, map_neg, map_inv₀]
      have h1 : y * Polynomial.aeval y p.divX = -algebraMap F K (p.coeff 0) :=
        eq_neg_of_add_eq_zero_left haev
      calc y * (-(algebraMap F K (p.coeff 0))⁻¹ * Polynomial.aeval y p.divX)
          = -(algebraMap F K (p.coeff 0))⁻¹ * (y * Polynomial.aeval y p.divX) := by ring
        _ = -(algebraMap F K (p.coeff 0))⁻¹ * (-algebraMap F K (p.coeff 0)) := by rw [h1]
        _ = (algebraMap F K (p.coeff 0))⁻¹ * algebraMap F K (p.coeff 0) := by ring
        _ = 1 := inv_mul_cancel₀ hcK
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hinv_eq]
  refine Submodule.smul_mem _ _ ?_
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hpow j))

/-- Noether normalization on a nonempty affine open chart `U₀` of a proper variety `X` over `k`:
embeds `MvPolynomial (Fin (X.varietyDim k)) k` into `Γ(X, U₀) ⊆ X.functionField` such that
`X.functionField` is finite over `FractionRing (MvPolynomial (Fin (X.varietyDim k)) k)` and
`Γ(X, U₀)` lies in the integral closure of `MvPolynomial (Fin (X.varietyDim k)) k`. -/
private lemma exists_noetherNormalization_extension (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k]
    (U₀ : X.affineOpens) [Nonempty U₀.1] :
    have : IsIntegral X := hX.toIsIntegral
    ∃ (_ : Algebra (MvPolynomial (Fin (X.varietyDim k)) k) X.functionField)
      (_ : IsScalarTower k (MvPolynomial (Fin (X.varietyDim k)) k) X.functionField)
      (_ : Algebra (FractionRing (MvPolynomial (Fin (X.varietyDim k)) k)) X.functionField)
      (_ : IsScalarTower (MvPolynomial (Fin (X.varietyDim k)) k)
        (FractionRing (MvPolynomial (Fin (X.varietyDim k)) k)) X.functionField)
      (_ : IsScalarTower k (FractionRing (MvPolynomial (Fin (X.varietyDim k)) k)) X.functionField)
      (_ : FiniteDimensional
        (FractionRing (MvPolynomial (Fin (X.varietyDim k)) k)) X.functionField),
      (X.germToFunctionField U₀.1).hom.range ≤
        (integralClosure (MvPolynomial (Fin (X.varietyDim k)) k) X.functionField).toSubring := by
  let : IsIntegral X := hX.toIsIntegral
  let : LocallyOfFiniteType (X ↘ Spec (.of k)) := hX.toLocallyOfFiniteType
  let A := Γ(X, U₀.1)
  let K := X.functionField
  let d := X.varietyDim k
  let φk : k →+* A :=
    ((X ↘ Spec (.of k)).appLE ⊤ U₀.1 le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let : Algebra k A := φk.toAlgebra
  have : Algebra.FiniteType k A := (X ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE U₀.2
  have : IsScalarTower k A K :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k X U₀.1)
  have : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen X U₀.1 U₀.2
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  have hs_eq : s = d := by
    have hdim1 : ringKrullDim A = Nat.card (Fin s) :=
      TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
        g.toRingHom hginj hgfin.to_isIntegral
    have hdim2 : ringKrullDim A = (Algebra.trdeg k K).toNat :=
      TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A K
    have h3 : (s : WithBot ℕ∞) = ((Algebra.trdeg k K).toNat : WithBot ℕ∞) := by
      simpa only [Nat.card_fin] using hdim1.symm.trans hdim2
    have h4 : s = (Algebra.trdeg k K).toNat := by exact_mod_cast h3
    exact h4.trans (Scheme.varietyDim_def k X).symm
  let R := MvPolynomial (Fin d) k
  let F := FractionRing R
  let ren : R ≃ₐ[k] MvPolynomial (Fin s) k := MvPolynomial.renameEquiv k (finCongr hs_eq).symm
  let g' : R →ₐ[k] A := g.comp ren.toAlgHom
  have hginj' : Function.Injective g' := hginj.comp ren.injective
  have hgfin' : g'.toRingHom.Finite :=
    RingHom.Finite.comp hgfin (RingHom.Finite.of_surjective _ ren.surjective)
  let : Algebra R A := g'.toRingHom.toAlgebra
  have : Module.Finite R A := RingHom.finite_algebraMap.mp hgfin'
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  let : Algebra R K := ((algebraMap A K).comp g'.toRingHom).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq' rfl
  have : IsScalarTower k R K := .of_algebraMap_eq fun c ↦ by
    change algebraMap k K c = algebraMap A K (g' (algebraMap k R c))
    rw [g'.commutes, IsScalarTower.algebraMap_apply k A K]
  have hRK_inj : Function.Injective (algebraMap R K) :=
    (IsFractionRing.injective A K).comp hginj'
  have hRK_nzd : ∀ r : nonZeroDivisors R, IsUnit (algebraMap R K r) := fun r ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦
      nonZeroDivisors.ne_zero r.2 (hRK_inj (h0.trans (map_zero _).symm))
  let : Algebra F K := (IsLocalization.lift hRK_nzd).toAlgebra
  have : IsScalarTower R F K :=
    .of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq hRK_nzd r).symm
  have : IsScalarTower k F K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k R F, ← IsScalarTower.algebraMap_apply R F K,
      ← IsScalarTower.algebraMap_apply k R K]
  -- Prove `FiniteDimensional F K` using a finite `R`-generating set of `A`.
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := A)
  have hspan_range : Set.range (algebraMap A K) ⊆
      (Submodule.span F ((t.image (algebraMap A K) : Finset K) : Set K) : Set K) := by
    rintro _ ⟨u, rfl⟩
    have hu : u ∈ Submodule.span R (t : Set A) := ht.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro a ha
      exact Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨a, ha, rfl⟩)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      have hsmul : algebraMap A K (r • a) = (algebraMap R F r) • algebraMap A K a := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R F K,
          IsScalarTower.algebraMap_apply R A K]
      rw [hsmul]
      exact Submodule.smul_mem _ _ ha
  have hspan_top : Submodule.span F ((t.image (algebraMap A K) : Finset K) : Set K) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective A x
    have hden0 : algebraMap A K den ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero hden ((IsFractionRing.injective A K)
        (h0.trans (map_zero _).symm))
    have hden_int : _root_.IsIntegral F (algebraMap A K den) := by
      have hintR : _root_.IsIntegral R (algebraMap A K den) :=
        (Algebra.IsIntegral.isIntegral den).map (IsScalarTower.toAlgHom R A K)
      obtain ⟨p, hp, hpeval⟩ := hintR
      refine ⟨p.map (algebraMap R F), hp.map (algebraMap R F), ?_⟩
      rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq R F K]
      exact hpeval
    have hinv_mem : (algebraMap A K den)⁻¹ ∈
        Submodule.span F (Set.range (algebraMap A K)) :=
      inv_mem_span_of_isIntegral hden0 hden_int fun m ↦ ⟨den ^ m, map_pow _ _ _⟩
    have hdiv_mem : algebraMap A K num / algebraMap A K den ∈
        Submodule.span F (Set.range (algebraMap A K)) := by
      rw [div_eq_mul_inv]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hinv_mem
      · rintro _ ⟨u, rfl⟩
        exact Submodule.subset_span ⟨num * u, map_mul _ _ _⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    exact Submodule.span_le.mpr hspan_range hdiv_mem
  have hfd : FiniteDimensional F K :=
    Module.Finite.of_fg_top ⟨t.image (algebraMap A K), hspan_top⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfd, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (Algebra.IsIntegral.isIntegral u).map (IsScalarTower.toAlgHom R A K)

end AlgebraicSetup

/-! ### Part 2: Cartier-Valuation Setup and Universal Polynomial Growth Bound -/

section BoundednessAndPolyBound

/-- For a proper variety `X` of dimension `d ≥ 1` and a Picard class `a`, packages a Cartier cover
representing `a`, a rank-`d` valuation `v` on `k(X)` with finite residue degree `[k_v : k] < ∞`,
boundedness of the rescaled valuation semigroup of `cartierSeries`, and triviality of valuations on
`cartierSeries ... 0`. -/
private lemma exists_cartier_valuation_setup (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k]
    (hd : have : IsIntegral X := hX.toIsIntegral; 0 < X.varietyDim k) (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    ∃ (D : Scheme.CartierDivisor X) (_ : D.toLineBundleClass = a)
      (r : ℕ) (_ : 0 < r)
      (U : Fin r → X.affineOpens) (hU_ne : ∀ i : Fin r, Nonempty (U i).1)
      (_ : ∀ x : X, ∃ i : Fin r, x ∈ (U i).1)
      (g : Fin r → X.functionFieldˣ)
      (_ : ∀ (i : Fin r) (_ : Nonempty (U i).1),
        Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g i)) = D |_ (U i).1)
      (V : ValuationSubring X.functionField)
      (hk : ∀ c : k, algebraMap k X.functionField c ∈ V)
      (e : ValGroup V ≃+ (Fin (X.varietyDim k) → ℤ)),
      FiniteDimensional k
        (IsLocalRing.ResidueField (algebraValuationOfValuationSubring V hk).valuationSubring) ∧
      Bornology.IsBounded
        (((algebraValuationOfValuationSubring V hk).seriesSemigroup
          (cartierSeries k U hU_ne g)).rescaledPoints
            ((intPiCastAddHom (X.varietyDim k)).comp e.toAddMonoidHom)) ∧
      ((algebraValuationOfValuationSubring V hk).toLinearValuation.restrict
        (cartierSeries k U hU_ne g 0)).valueSet ⊆ {0} := by
  let : IsIntegral X := hX.toIsIntegral
  let d : ℕ := X.varietyDim k
  let K := X.functionField
  let R := MvPolynomial (Fin d) k
  let F := FractionRing R
  obtain ⟨D, r, hr, U, g, hDa, hU_ne, hcover, hg0, hg⟩ := exists_cartierDivisor_affineCover k a
  let : Nonempty (U ⟨0, hr⟩).1 := hU_ne ⟨0, hr⟩
  obtain ⟨instAlgR, instTowKR, instAlgF, instTowRF, instTowKF, instFdFK, hU0_int⟩ :=
    exists_noetherNormalization_extension k (U ⟨0, hr⟩)
  let : Algebra R K := instAlgR
  have : IsScalarTower k R K := instTowKR
  let : Algebra F K := instAlgF
  have : IsScalarTower R F K := instTowRF
  have : IsScalarTower k F K := instTowKF
  have : FiniteDimensional F K := instFdFK
  obtain ⟨V, hkV, e, C_val, hC_nonneg, hres_fin, hval_bound⟩ :=
    PaperLib.AlgebraicGeometry.CutkoskyProof.exists_valuation_extension_data k d hd K
  let v := algebraValuationOfValuationSubring V hkV
  let W := cartierSeries k U hU_ne g
  -- Uniform power `Q` clearing denominators of `(g i)⁻¹` over `degInfSubring k d`.
  let tF : F := (algebraMap R F (MvPolynomial.X ⟨0, hd⟩))⁻¹
  let tK : K := algebraMap F K tF
  have htF_mem : tF ∈ degInfSubring k d := inv_X_mem_degInfSubring k d hd
  have htK_int : tK ∈ integralClosure (degInfSubring k d) K :=
    algebraMap_mem (integralClosure (degInfSubring k d) K) ⟨tF, htF_mem⟩
  have hex_q : ∀ i : Fin r,
      ∃ q : ℕ, tK ^ q * ((g i)⁻¹ : K) ∈ integralClosure (degInfSubring k d) K :=
    fun i ↦ exists_pow_inv_X_mul_mem_integralClosure_degInfSubring k d hd ((g i)⁻¹ : K)
  choose q hq using hex_q
  let Q : ℕ := (Finset.univ : Finset (Fin r)).sup q
  have hQ_int : ∀ i : Fin r,
      tK ^ Q * ((g i)⁻¹ : K) ∈ integralClosure (degInfSubring k d) K := by
    intro i
    have hle : q i ≤ Q := Finset.le_sup (Finset.mem_univ i)
    have hmul : tK ^ Q * ((g i)⁻¹ : K) = tK ^ (Q - q i) * (tK ^ q i * ((g i)⁻¹ : K)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hmul]
    exact (integralClosure (degInfSubring k d) K).mul_mem
      ((integralClosure (degInfSubring k d) K).pow_mem htK_int _) (hq i)
  -- Integrality over `R` and `degInfSubring k d` for sections in `W m`.
  have hW_intR : ∀ {m : ℕ} {f : K}, f ∈ W m → f ∈ integralClosure R K := by
    intro m f hf
    have h0 := mem_cartierSeries_iff.mp hf ⟨0, hr⟩
    rw [hg0, Units.val_one, one_pow, one_mul] at h0
    exact hU0_int h0
  have hW_intInf : ∀ {m : ℕ} {f : K}, f ∈ W m →
      tK ^ (Q * m) * f ∈ integralClosure (degInfSubring k d) K := by
    intro m f hf
    refine mem_integralClosure_of_forall_valuationSubring fun V' hV' ↦ ?_
    have hkV' : ∀ c : k, algebraMap k K c ∈ V' := fun c ↦ by
      have hcF : algebraMap k F c ∈ degInfSubring k d := algebraMap_mem_degInfSubring k d c
      have hce :
          algebraMap k K c = algebraMap (degInfSubring k d) K ⟨algebraMap k F c, hcF⟩ := by
        change algebraMap k K c = algebraMap F K (algebraMap k F c)
        exact IsScalarTower.algebraMap_apply k F K c
      rw [hce]
      exact hV' ⟨⟨algebraMap k F c, hcF⟩, rfl⟩
    obtain ⟨i, hiV'⟩ := exists_chart_range_le_valuationSubring k U hU_ne hcover V' hkV'
    have hfi : (g i : K) ^ m * f ∈ V' := hiV' (mem_cartierSeries_iff.mp hf i)
    have hgiV' : tK ^ Q * ((g i)⁻¹ : K) ∈ V' := by
      have hint_V' : _root_.IsIntegral V' (tK ^ Q * ((g i)⁻¹ : K)) := by
        obtain ⟨p, hp, hpeval⟩ := hQ_int i
        let φV : (degInfSubring k d) →+* V' :=
          (algebraMap (degInfSubring k d) K).codRestrict V'.toSubring
            fun z ↦ hV' ⟨z, rfl⟩
        refine ⟨p.map φV, hp.map φV, ?_⟩
        have hcomp : (algebraMap V' K).comp φV = algebraMap (degInfSubring k d) K := by
          ext z; rfl
        rw [Polynomial.eval₂_map, hcomp]
        exact hpeval
      exact (Subring.isIntegrallyClosedIn_iff (A := K) (S := V'.toSubring)).mp
        (inferInstanceAs (IsIntegrallyClosedIn V' K)) hint_V'
    have heq : tK ^ (Q * m) * f = (tK ^ Q * ((g i)⁻¹ : K)) ^ m * ((g i : K) ^ m * f) := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc (((g i)⁻¹ : K) ^ m), ← mul_pow,
        inv_mul_cancel₀ (g i).ne_zero, one_pow, one_mul]
    rw [heq]
    exact V'.toSubring.mul_mem (V'.toSubring.pow_mem hgiV' m) hfi
  -- Deduce boundedness of rescaled points and `{0}` bound for `m = 0`.
  have hbdd : Bornology.IsBounded
      ((v.seriesSemigroup W).rescaledPoints ((intPiCastAddHom d).comp e.toAddMonoidHom)) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ))
      (r := C_val * (Q : ℝ))).subset ?_
    intro p hp
    rw [AddSubmonoid.mem_rescaledPoints_iff] at hp
    obtain ⟨m, hm, γ, hγ, rfl⟩ := hp
    obtain ⟨f, hfW, hvf⟩ := hγ
    have hf0 : f ≠ 0 := fun h0 ↦ by
      rw [h0, v.map_zero] at hvf
      exact WithTop.coe_ne_top hvf.symm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (mul_nonneg hC_nonneg (Nat.cast_nonneg Q))]
    intro i
    have hbi := hval_bound (Q * m) hf0 (hW_intR hfW) (hW_intInf hfW) γ hvf i
    rw [Nat.cast_mul] at hbi
    simp only [Pi.smul_apply, smul_eq_mul, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, intPiCastAddHom_apply, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos hm_pos]
    calc (m : ℝ)⁻¹ * |((e γ i : ℤ) : ℝ)|
        ≤ (m : ℝ)⁻¹ * (C_val * ((Q : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr hm_pos.le)
      _ = C_val * (Q : ℝ) := by field_simp [hm_pos.ne']
  have hval0 : (v.toLinearValuation.restrict (W 0)).valueSet ⊆ {0} := by
    intro γ hγ
    rw [LinearValuation.mem_valueSet_iff] at hγ
    obtain ⟨⟨f, hfW⟩, hvf⟩ := hγ
    change v f = (γ : WithTop (ValGroup V)) at hvf
    have hf0' : f ≠ 0 := fun h0 ↦ by
      rw [h0, v.map_zero] at hvf
      exact WithTop.coe_ne_top hvf.symm
    have hfInf0 : tK ^ 0 * f ∈ integralClosure (degInfSubring k d) K := by
      simpa only [mul_zero] using hW_intInf hfW
    have he0 : e γ = 0 := by
      ext i
      have hbi := hval_bound 0 hf0' (hW_intR hfW) hfInf0 γ hvf i
      simp only [Nat.cast_zero, mul_zero, abs_nonpos_iff, Int.cast_eq_zero] at hbi
      exact hbi
    rw [Set.mem_singleton_iff]
    exact e.injective (he0.trans e.map_zero.symm)
  exact ⟨D, hDa, r, hr, U, hU_ne, hcover, g, hg, V, hkV, e, hres_fin, hbdd, hval0⟩

/-- **Universal Finite Cohomology and Polynomial Section-Growth Bound**: on every proper variety
`X` over an arbitrary field `k`, every Picard line-bundle class `a` has finite-dimensional
`0`-th cohomology `H^0(X, a^m)` for all `m`, bounded by `C * (m + 1) ^ (X.varietyDim k)`. -/
theorem finiteCohomology_and_finrank_poly_bound (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k] (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    (∀ m : ℕ, FiniteCohomology k 0 (a ^ m)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
        (cohomologyFinrank k 0 (a ^ m) : ℝ) ≤ C * ((m : ℝ) + 1) ^ (X.varietyDim k) := by
  let : IsIntegral X := hX.toIsIntegral
  by_cases hd0 : X.varietyDim k = 0
  · exact ⟨(finiteCohomology_and_limit_of_varietyDim_eq_zero k hd0 a).1,
      exists_finrank_bound_of_varietyDim_eq_zero k hd0 a⟩
  have hd : 0 < X.varietyDim k := Nat.pos_of_ne_zero hd0
  obtain ⟨D, hDa, r, _, U, hU_ne, hcover, g, hg, V, hkV, e, hres_fin, hbdd, hval0⟩ :=
    exists_cartier_valuation_setup k hd a
  let v := algebraValuationOfValuationSubring V hkV
  let W := cartierSeries k U hU_ne g
  have : FiniteDimensional k (IsLocalRing.ResidueField v.valuationSubring) := hres_fin
  obtain ⟨hfd_pos, C₁, hC₁_nonneg, hC₁⟩ :=
    PaperLib.AlgebraicGeometry.CutkoskyProof.finiteDimensional_and_finrank_bound_of_isBounded
      v e W hbdd
  have hfd0 : FiniteDimensional k (W 0) :=
    (PaperLib.AlgebraicGeometry.CutkoskyProof.finiteDimensional_and_finrank_eq_sum_leaf
      (v.toLinearValuation.restrict (W 0))
      ((Set.finite_singleton (0 : ValGroup V)).subset hval0)
      fun γ _ ↦
        (PaperLib.AlgebraicGeometry.CutkoskyProof.finiteDimensional_and_finrank_restrict_leaf_le
          v (W 0) γ).1).1
  have hfd_all : ∀ m : ℕ, FiniteCohomology k 0 (a ^ m) := fun m ↦ by
    rw [finiteCohomology_pow_iff_finiteDimensional_cartierSeries k hDa U hU_ne hcover g hg m]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hfd0
    · exact hfd_pos m hm
  let C : ℝ := max C₁ (Module.finrank k (W 0) : ℝ)
  refine ⟨hfd_all, C, le_trans hC₁_nonneg (le_max_left _ _), fun m ↦ ?_⟩
  rw [cohomologyFinrank_pow_eq_finrank_cartierSeries k hDa U hU_ne hcover g hg m]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    exact le_max_right _ _
  · calc (Module.finrank k (W m) : ℝ)
        ≤ C₁ * (m : ℝ) ^ (X.varietyDim k) := hC₁ m hm
      _ ≤ C * ((m : ℝ) + 1) ^ (X.varietyDim k) := by
          refine mul_le_mul (le_max_left _ _) ?_ (by positivity)
            (le_trans hC₁_nonneg (le_max_left _ _))
          exact pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) _

end BoundednessAndPolyBound

/-! ### Part 3: Full Group Generation and Cutkosky's Volume-as-a-Limit Theorem -/

section MainTheorem

/-- **Cutkosky's Volume-as-a-Limit Theorem (proof under standard Lean axioms)**: on every proper
algebraic variety `X` over an arbitrary field `k` of algebraic dimension `d = X.varietyDim k`,
every Picard line-bundle class `a` has finite-dimensional `0`-th cohomology `H^0(X, a^m)` for all
`m ∈ ℕ`, and its normalized volume ratio `d! · h^0_k(X, a^m) / m^d` converges to a finite real
limit. -/
theorem cutkosky_volume_limit_proof (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k] (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    (∀ m : ℕ, FiniteCohomology k 0 (a ^ m)) ∧
      ∃ v : ℝ, Filter.Tendsto
        (fun m : ℕ ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ) *
          ((X.varietyDim k).factorial : ℝ) / ((m : ℝ) ^ (X.varietyDim k)))
        Filter.atTop (𝓝 v) := by
  let : IsIntegral X := hX.toIsIntegral
  let : LocallyOfFiniteType (X ↘ Spec (.of k)) := hX.toLocallyOfFiniteType
  by_cases hd0 : X.varietyDim k = 0
  · exact finiteCohomology_and_limit_of_varietyDim_eq_zero k hd0 a
  have hd : 0 < X.varietyDim k := Nat.pos_of_ne_zero hd0
  refine ⟨(finiteCohomology_and_finrank_poly_bound k a).1, ?_⟩
  let d : ℕ := X.varietyDim k
  let volTerm : ℕ → ℝ :=
    fun m ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)
  let ennTerm : ℕ → ℝ≥0∞ :=
    fun m ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) *
      (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)
  have hofReal :
      ∀ {m : ℕ}, 1 ≤ m → ENNReal.ofReal (volTerm m) = ennTerm m := fun {m} hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hm) d
    simp only [volTerm, ennTerm, ENNReal.ofReal_div_of_pos hm_pos,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (Nat.cast_nonneg m)]
  -- Case 1: `ennrealVolume = 0`, so the nonnegative volume ratio converges to `0`.
  by_cases hvol0 : ennrealVolume k d a = 0
  · refine ⟨0, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hlt : Filter.limsup ennTerm atTop < ENNReal.ofReal (ε / 2) := by
      rw [ennrealVolume_def] at hvol0
      rw [hvol0]
      exact ENNReal.ofReal_pos.mpr (half_pos hε)
    have hev := Filter.eventually_lt_of_limsup_lt hlt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨max M 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
    have hmlt : ENNReal.ofReal (volTerm m) < ENNReal.ofReal (ε / 2) := by
      rw [hofReal hm1]
      exact hM m ((le_max_left M 1).trans hm)
    have hval_lt : volTerm m < ε / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hmlt
    have hval_nn : 0 ≤ volTerm m := by
      dsimp only [volTerm]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
    linarith
  -- Case 2: `0 < ennrealVolume`, so full group generation holds via minimal primes of denominators.
  have _hvol_pos : 0 < ennrealVolume k d a := pos_iff_ne_zero.mpr hvol0
  obtain ⟨D, hDa, r, _hr, U, hU_ne, hcover, g, hg, V, hkV, e, hres_fin, hbdd, -⟩ :=
    exists_cartier_valuation_setup k hd a
  let v := algebraValuationOfValuationSubring V hkV
  let W := cartierSeries k U hU_ne g
  have : FiniteDimensional k (IsLocalRing.ResidueField v.valuationSubring) := hres_fin
  -- Step 1: Pick `x ℓ ∈ k(X)` realizing the standard basis of `ValGroup V`.
  choose x hx using fun ℓ : Fin d ↦
    algebraValuationOfValuationSubring_surjective V hkV (e.symm (Pi.single ℓ 1))
  -- Step 2: On each affine chart `U i`, clear denominators of `g i` and all `x ℓ`.
  have hex_B : ∀ i : Fin r, ∃ B : Γ(X, (U i).1), B ≠ 0 ∧
      have := hU_ne i
      X.germToFunctionField (U i).1 B * (g i : X.functionField) ∈
        (X.germToFunctionField (U i).1).hom.range ∧
      ∀ ℓ : Fin d, X.germToFunctionField (U i).1 B * x ℓ ∈
        (X.germToFunctionField (U i).1).hom.range := by
    intro i
    let : Nonempty (U i).1 := hU_ne i
    have : IsFractionRing Γ(X, (U i).1) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X (U i).1 (U i).2
    obtain ⟨ng, dg, hdg, hdg_eq⟩ :=
      IsFractionRing.div_surjective Γ(X, (U i).1) (g i : X.functionField)
    have hex_x : ∀ ℓ : Fin d, ∃ nx dx : Γ(X, (U i).1),
        dx ∈ nonZeroDivisors Γ(X, (U i).1) ∧
        algebraMap Γ(X, (U i).1) X.functionField nx /
          algebraMap Γ(X, (U i).1) X.functionField dx = x ℓ :=
      fun ℓ ↦ IsFractionRing.div_surjective Γ(X, (U i).1) (x ℓ)
    choose nx dx hdx hdx_eq using hex_x
    let B : Γ(X, (U i).1) := dg * ∏ ℓ : Fin d, dx ℓ
    have hB0 : B ≠ 0 := by
      refine mul_ne_zero (nonZeroDivisors.ne_zero hdg) ?_
      exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ nonZeroDivisors.ne_zero (hdx ℓ)
    refine ⟨B, hB0, ?_, fun ℓ ↦ ?_⟩
    · refine ⟨ng * ∏ ℓ : Fin d, dx ℓ, ?_⟩
      have hdgK : (X.germToFunctionField (U i).1) dg ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero hdg (X.germToFunctionField_injective (U i).1
          (h0.trans (map_zero _).symm))
      change (X.germToFunctionField (U i).1) (ng * ∏ ℓ : Fin d, dx ℓ) =
        (X.germToFunctionField (U i).1) (dg * ∏ ℓ : Fin d, dx ℓ) * (g i : X.functionField)
      rw [← hdg_eq]
      change (X.germToFunctionField (U i).1) (ng * ∏ ℓ : Fin d, dx ℓ) =
        (X.germToFunctionField (U i).1) (dg * ∏ ℓ : Fin d, dx ℓ) *
          ((X.germToFunctionField (U i).1) ng / (X.germToFunctionField (U i).1) dg)
      rw [map_mul, map_mul]
      field_simp [hdgK]
    · let Pother : Γ(X, (U i).1) := ∏ l ∈ Finset.univ.erase ℓ, dx l
      refine ⟨dg * (nx ℓ * Pother), ?_⟩
      have hdxK : (X.germToFunctionField (U i).1) (dx ℓ) ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero (hdx ℓ) (X.germToFunctionField_injective (U i).1
          (h0.trans (map_zero _).symm))
      have hprod : (∏ l : Fin d, dx l) = dx ℓ * Pother :=
        (Finset.mul_prod_erase Finset.univ dx (Finset.mem_univ ℓ)).symm
      change (X.germToFunctionField (U i).1) (dg * (nx ℓ * Pother)) =
        (X.germToFunctionField (U i).1) (dg * ∏ l : Fin d, dx l) * x ℓ
      rw [hprod, ← hdx_eq ℓ]
      change (X.germToFunctionField (U i).1) (dg * (nx ℓ * Pother)) =
        (X.germToFunctionField (U i).1) (dg * (dx ℓ * Pother)) *
          ((X.germToFunctionField (U i).1) (nx ℓ) / (X.germToFunctionField (U i).1) (dx ℓ))
      simp only [map_mul]
      field_simp [hdxK]
  choose B hB0 hBg hBx using hex_B
  -- Step 3: Collect the finitely many minimal primes of `(B i)` and apply the degree-`(d-1)` bound.
  have hfin_mp : ∀ i : Fin r, (Ideal.span ({B i} : Set Γ(X, (U i).1))).minimalPrimes.Finite := by
    intro i
    let φk : k →+* Γ(X, (U i).1) :=
      ((X ↘ Spec (.of k)).appLE ⊤ (U i).1 le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    let : Algebra k Γ(X, (U i).1) := φk.toAlgebra
    have : Algebra.FiniteType k Γ(X, (U i).1) :=
      (X ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE (U i).2
    have : IsNoetherianRing Γ(X, (U i).1) := Algebra.FiniteType.isNoetherianRing k Γ(X, (U i).1)
    exact Ideal.finite_minimalPrimes_of_isNoetherianRing Γ(X, (U i).1) _
  let Idx := Σ i : Fin r, (Ideal.span ({B i} : Set Γ(X, (U i).1))).minimalPrimes
  have hfin_idx : Finite Idx := by
    let : ∀ i : Fin r, Finite (Ideal.span ({B i} : Set Γ(X, (U i).1))).minimalPrimes :=
      fun i ↦ (hfin_mp i).to_subtype
    exact inferInstance
  let : Fintype Idx := Fintype.ofFinite Idx
  let pSpec (j : Idx) : PrimeSpectrum Γ(X, (U j.1).1) := ⟨j.2.1, j.2.2.1.1⟩
  let I_idx (j : Idx) : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {(U j.1).2.fromSpec (pSpec j)}, isClosed_closure⟩
  let Z (j : Idx) : Scheme.{u} := (I_idx j).subscheme
  let ι (j : Idx) : Z j ⟶ X := (I_idx j).subschemeι
  have hZ_bound : ∀ j : Idx,
      (∀ m : ℕ,
        FiniteDimensional k Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤)) ∧
      ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ m : ℕ,
        (Module.finrank k Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) : ℝ) ≤
          Cj * ((m : ℝ) + 1) ^ (d - 1) := by
    intro j
    let : Nonempty (U j.1).1 := hU_ne j.1
    have : IsIntegral (Z j) :=
      Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton _
    have : (Z j).IsProperVarietyOver k := Scheme.IsProperVarietyOver.of_isClosedImmersion k (ι j)
    have hp_ne : (pSpec j).asIdeal ≠ ⊥ := by
      intro hbot
      have hmem : B j.1 ∈ j.2.1 := j.2.2.1.2 (Ideal.subset_span (Set.mem_singleton _))
      change B j.1 ∈ (pSpec j).asIdeal at hmem
      rw [hbot, Ideal.mem_bot] at hmem
      exact hB0 j.1 hmem
    have hrange : Set.range (ι j) ≠ Set.univ :=
      range_subschemeι_vanishingIdeal_closure_fromSpec_ne_univ (U j.1) (pSpec j) hp_ne
    have hdim_lt : (Z j).varietyDim k < d :=
      Scheme.varietyDim_lt_of_isClosedImmersion k (ι j) hrange
    have hdim_le : (Z j).varietyDim k ≤ d - 1 := Nat.le_sub_one_of_lt hdim_lt
    obtain ⟨hfinZ, Cj, hCj_nn, hCj⟩ :=
      finiteCohomology_and_finrank_poly_bound k (LineBundleClass.pullback (ι j) a)
    have hclass : ∀ m : ℕ, (LineBundleClass.pullback (ι j) a) ^ m =
        LineBundleClass.mk ((InvertibleSheaf.pullback (ι j)).obj (m • D).toInvertibleSheaf) := by
      intro m
      rw [← LineBundleClass.pullbackHom_apply, ← map_pow, LineBundleClass.pullbackHom_apply,
        ← hDa, toLineBundleClass_pow_eq_mk_nsmul, LineBundleClass.pullback_mk]
    refine ⟨fun m ↦ ?_, Cj, hCj_nn, fun m ↦ ?_⟩
    · have h1 := hfinZ m
      rw [hclass m, finiteCohomology_zero_mk_iff, InvertibleSheaf.pullback_obj_obj,
        Scheme.CartierDivisor.toInvertibleSheaf_obj] at h1
      exact h1
    · have h2 := hCj m
      rw [hclass m, cohomologyFinrank_zero_mk_eq_finrank_globalSections,
        InvertibleSheaf.pullback_obj_obj, Scheme.CartierDivisor.toInvertibleSheaf_obj] at h2
      calc (Module.finrank k Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) : ℝ)
          ≤ Cj * ((m : ℝ) + 1) ^ ((Z j).varietyDim k) := h2
        _ ≤ Cj * ((m : ℝ) + 1) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1) hdim_le) hCj_nn
  have hfinZ : ∀ (j : Idx) (m : ℕ),
      FiniteDimensional k Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) :=
    fun j m ↦ (hZ_bound j).1 m
  choose CZ hCZ_nn hCZ using fun j : Idx ↦ (hZ_bound j).2
  -- Step 4: Use `0 < ennrealVolume` to find `m ≥ 1` where `h^0(mD)` beats `∑_j h^0(Z_j, mD)`.
  obtain ⟨c, hc_pos, hc_lt⟩ :
      ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < ennrealVolume k d a := by
    by_cases htop : ennrealVolume k d a = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · have htr : 0 < (ennrealVolume k d a).toReal := ENNReal.toReal_pos hvol0 htop
      refine ⟨(ennrealVolume k d a).toReal / 2, half_pos htr, ?_⟩
      calc ENNReal.ofReal ((ennrealVolume k d a).toReal / 2)
          < ENNReal.ofReal (ennrealVolume k d a).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff htr).mpr (half_lt_self htr)
        _ = ennrealVolume k d a := ENNReal.ofReal_toReal htop
  let C_tot : ℝ := ∑ j : Idx, CZ j
  have hC_tot_nn : 0 ≤ C_tot := Finset.sum_nonneg fun j _ ↦ hCZ_nn j
  let M₀ : ℕ := Nat.ceil (C_tot * (2 : ℝ) ^ (d - 1) * (d.factorial : ℝ) / c) + 1
  have hfreq : ∃ᶠ m : ℕ in atTop, ENNReal.ofReal c < ennTerm m := by
    rw [ennrealVolume_def] at hc_lt
    exact Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
  obtain ⟨m, hm_ge, hm_lt⟩ := Filter.frequently_atTop.mp hfreq M₀
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm_ge
  have hfin_mD : FiniteDimensional k Γ((m • D).sheaf, ⊤) := by
    have h1 := (finiteCohomology_and_finrank_poly_bound k a).1 m
    rw [← hDa, toLineBundleClass_pow_eq_mk_nsmul, finiteCohomology_zero_mk_iff,
      Scheme.CartierDivisor.toInvertibleSheaf_obj] at h1
    exact h1
  have hrank_gt :
      ∑ j : Idx, Module.finrank k Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) <
        Module.finrank k Γ((m • D).sheaf, ⊤) := by
    have hvol_gt : c < volTerm m := by
      rw [← hofReal hm1] at hm_lt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_pos.le).mp hm_lt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hsum_le :
        (∑ j : Idx,
          (Module.finrank k
            Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) : ℝ)) ≤
          C_tot * ((m : ℝ) + 1) ^ (d - 1) := by
      calc
        ∑ j : Idx,
            (Module.finrank k Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) : ℝ)
          ≤ ∑ j : Idx, CZ j * ((m : ℝ) + 1) ^ (d - 1) := Finset.sum_le_sum fun j _ ↦ hCZ j m
        _ = C_tot * ((m : ℝ) + 1) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hbound_lt : C_tot * ((m : ℝ) + 1) ^ (d - 1) <
        c * (m : ℝ) ^ d / (d.factorial : ℝ) := by
      have hm_gt : C_tot * (2 : ℝ) ^ (d - 1) * (d.factorial : ℝ) / c < (m : ℝ) := by
        have h1 : C_tot * (2 : ℝ) ^ (d - 1) * (d.factorial : ℝ) / c ≤
            (Nat.ceil (C_tot * (2 : ℝ) ^ (d - 1) * (d.factorial : ℝ) / c) : ℝ) :=
          Nat.le_ceil _
        have h2 : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
        simp only [M₀, Nat.cast_add, Nat.cast_one] at h2
        linarith
      have hmul1 : C_tot * (2 : ℝ) ^ (d - 1) < c * (m : ℝ) / (d.factorial : ℝ) := by
        rw [div_lt_iff₀ hc_pos] at hm_gt
        rw [lt_div_iff₀ hfac_pos]
        linarith
      have hpow_d : (m : ℝ) ^ d = (m : ℝ) * (m : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d - 1) := pow_pos hm_pos _
      calc C_tot * ((m : ℝ) + 1) ^ (d - 1)
          ≤ C_tot * (2 * (m : ℝ)) ^ (d - 1) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ _) hC_tot_nn
            have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
            linarith
        _ = (C_tot * (2 : ℝ) ^ (d - 1)) * (m : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
        _ < (c * (m : ℝ) / (d.factorial : ℝ)) * (m : ℝ) ^ (d - 1) :=
            mul_lt_mul_of_pos_right hmul1 hpow_pos
        _ = c * (m : ℝ) ^ d / (d.factorial : ℝ) := by rw [hpow_d]; ring
    have hcoh_gt :
        c * (m : ℝ) ^ d / (d.factorial : ℝ) < (cohomologyFinrank k 0 (a ^ m) : ℝ) := by
      dsimp only [volTerm] at hvol_gt
      rw [lt_div_iff₀ (pow_pos hm_pos d)] at hvol_gt
      rw [div_lt_iff₀ hfac_pos]
      exact hvol_gt
    have hfin_eq : cohomologyFinrank k 0 (a ^ m) = Module.finrank k Γ((m • D).sheaf, ⊤) := by
      rw [← hDa, toLineBundleClass_pow_eq_mk_nsmul,
        cohomologyFinrank_zero_mk_eq_finrank_globalSections,
        Scheme.CartierDivisor.toInvertibleSheaf_obj]
    have hlt_real :
        ((∑ j : Idx,
            Module.finrank k
              Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) : ℕ) : ℝ) <
          (Module.finrank k Γ((m • D).sheaf, ⊤) : ℝ) := by
      rw [Nat.cast_sum, ← hfin_eq]
      exact (hsum_le.trans_lt hbound_lt).trans hcoh_gt
    exact_mod_cast hlt_real
  -- Step 5: Pick a nonzero global section `s` vanishing on every `Z j`.
  let Φ : Γ((m • D).sheaf, ⊤) →ₗ[k]
      ((j : Idx) → Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤)) :=
    LinearMap.pi fun j ↦ pullbackGlobalSectionsLinearMap k (ι j) (m • D).sheaf
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have : ∀ j : Idx,
        FiniteDimensional k Γ((Scheme.Modules.pullback (ι j)).obj (m • D).sheaf, ⊤) :=
      fun j ↦ hfinZ j m
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype] at hle
    omega
  obtain ⟨s, hs0, hΦs⟩ : ∃ s : Γ((m • D).sheaf, ⊤), s ≠ 0 ∧ Φ s = 0 := by
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨s, hΦs, hs0⟩ := hnot_inj
    exact ⟨s, hs0, hΦs⟩
  -- Step 6: Lift `s` to `f ∈ W m \ {0}` and take a uniform radical power `h = f ^ N`.
  let eW := globalSectionsCartierEquiv k U hU_ne hcover g hg m
  let f : X.functionField := (eW s).1
  have hfW : f ∈ W m := (eW s).2
  have hf0 : f ≠ 0 := fun h0 ↦
    hs0 (eW.injective (Subtype.ext (by simpa only [map_zero, ZeroMemClass.coe_zero] using h0)))
  have hex_a : ∀ i : Fin r, ∃ ai : Γ(X, (U i).1),
      have := hU_ne i
      X.germToFunctionField (U i).1 ai = (g i : X.functionField) ^ m * f ∧
      ∃ ni : ℕ, ai ^ ni ∈ Ideal.span ({B i} : Set Γ(X, (U i).1)) := by
    intro i
    let : Nonempty (U i).1 := hU_ne i
    obtain ⟨ai, hai⟩ := mem_cartierSeries_iff.mp hfW i
    have hai' : X.germToFunctionField (U i).1 ai = (g i : X.functionField) ^ m * f := hai
    have hrad : ai ∈ (Ideal.span ({B i} : Set Γ(X, (U i).1))).radical := by
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro p hp
      let j : Idx := ⟨i, ⟨p, hp⟩⟩
      have hgm : Scheme.rationalUnitClass X (U i).1 (Additive.ofMul ((g i) ^ m)) =
          (m • D) |_ (U i).1 :=
        rationalUnitClass_nsmul_eq (hg i (hU_ne i)) m
      have hzero_j : (I_idx j).subschemeι.pullbackSectionsLE (m • D).sheaf ⊤ ⊤
          (fun _ _ ↦ trivial) s = 0 := by
        rw [← pullbackGlobalSectionsLinearMap_apply k (ι j) (m • D).sheaf s]
        exact congrFun hΦs j
      have hfeq : f =
          have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
          Scheme.rationalFunctionsEquiv ⊤ ((m • D).sheafι.app ⊤ s) :=
        globalSectionsCartierEquiv_apply_val k U hU_ne hcover g hg m s
      have hai_eq :
          have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
          X.germToFunctionField (U i).1 ai =
            (((g i) ^ m : X.functionFieldˣ) : X.functionField) *
              Scheme.rationalFunctionsEquiv ⊤ ((m • D).sheafι.app ⊤ s) :=
        hai'.trans (congrArg₂ (· * ·) (Units.val_pow_eq_pow_val (g i) m).symm hfeq)
      have hmem_I := mem_ideal_of_pullbackGlobalSections_eq_zero
        (m • D) (U i) ((g i) ^ m) hgm (I_idx j) s ai hai_eq hzero_j
      rw [vanishingIdeal_closure_fromSpec_ideal (U i) (pSpec j)] at hmem_I
      exact hmem_I
    exact ⟨ai, hai', hrad⟩
  choose ai hai_eq ni hni using hex_a
  let N : ℕ := (Finset.univ : Finset (Fin r)).sup ni + 1
  have hN_ge : ∀ i : Fin r, ni i ≤ N :=
    fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  have hai_span : ∀ i : Fin r, ai i ^ N ∈ Ideal.span ({B i} : Set Γ(X, (U i).1)) := by
    intro i
    have hpow : ai i ^ N = ai i ^ (N - ni i) * ai i ^ ni i := by
      rw [← pow_add, Nat.sub_add_cancel (hN_ge i)]
    rw [hpow]
    exact Ideal.mul_mem_left _ _ (hni i)
  let h : X.functionField := f ^ N
  have hh0 : h ≠ 0 := pow_ne_zero N hf0
  have hh_mN : h ∈ W (m * N) := by
    rw [mem_cartierSeries_iff]
    intro i
    let : Nonempty (U i).1 := hU_ne i
    have heq : (g i : X.functionField) ^ (m * N) * h = ((g i : X.functionField) ^ m * f) ^ N := by
      rw [mul_pow, ← pow_mul]
    rw [heq]
    exact (X.germToFunctionField (U i).1).hom.range.pow_mem (mem_cartierSeries_iff.mp hfW i) N
  have hh_mN1 : h ∈ W (m * N + 1) := by
    rw [mem_cartierSeries_iff]
    intro i
    let : Nonempty (U i).1 := hU_ne i
    obtain ⟨ci, hci⟩ := Ideal.mem_span_singleton.mp (hai_span i)
    have heq : (g i : X.functionField) ^ (m * N + 1) * h =
        X.germToFunctionField (U i).1 ci *
          (X.germToFunctionField (U i).1 (B i) * (g i : X.functionField)) := by
      calc (g i : X.functionField) ^ (m * N + 1) * h
          = ((g i : X.functionField) ^ m * f) ^ N * (g i : X.functionField) := by
              rw [pow_succ, mul_pow, ← pow_mul]; ring
        _ = (X.germToFunctionField (U i).1 (ai i)) ^ N * (g i : X.functionField) := by
              rw [hai_eq i]
        _ = X.germToFunctionField (U i).1 (ai i ^ N) * (g i : X.functionField) := by
              rw [map_pow]
        _ = X.germToFunctionField (U i).1 (B i * ci) * (g i : X.functionField) := by
              rw [hci]
        _ = X.germToFunctionField (U i).1 ci *
              (X.germToFunctionField (U i).1 (B i) * (g i : X.functionField)) := by
              rw [map_mul]; ring
    rw [heq]
    exact (X.germToFunctionField (U i).1).hom.range.mul_mem ⟨ci, rfl⟩ (hBg i)
  have hhx_mN : ∀ ℓ : Fin d, h * x ℓ ∈ W (m * N) := by
    intro ℓ
    rw [mem_cartierSeries_iff]
    intro i
    let : Nonempty (U i).1 := hU_ne i
    obtain ⟨ci, hci⟩ := Ideal.mem_span_singleton.mp (hai_span i)
    have heq : (g i : X.functionField) ^ (m * N) * (h * x ℓ) =
        X.germToFunctionField (U i).1 ci * (X.germToFunctionField (U i).1 (B i) * x ℓ) := by
      calc (g i : X.functionField) ^ (m * N) * (h * x ℓ)
          = ((g i : X.functionField) ^ m * f) ^ N * x ℓ := by
              rw [mul_pow, ← pow_mul]; ring
        _ = (X.germToFunctionField (U i).1 (ai i)) ^ N * x ℓ := by rw [hai_eq i]
        _ = X.germToFunctionField (U i).1 (ai i ^ N) * x ℓ := by rw [map_pow]
        _ = X.germToFunctionField (U i).1 (B i * ci) * x ℓ := by rw [hci]
        _ = X.germToFunctionField (U i).1 ci *
              (X.germToFunctionField (U i).1 (B i) * x ℓ) := by rw [map_mul]; ring
    rw [heq]
    exact (X.germToFunctionField (U i).1).hom.range.mul_mem ⟨ci, rfl⟩ (hBx i ℓ)
  -- Step 7: Show `v.seriesSemigroup W` generates `ValGroup V × ℤ` and conclude.
  have hgen : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) ''
        (v.seriesSemigroup W : Set (ValGroup V × ℕ))) = ⊤ := by
    let G := AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (v.seriesSemigroup W : Set (ValGroup V × ℕ)))
    obtain ⟨γh, hvh⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero hh0
    rw [v.toLinearValuation_apply] at hvh
    have hmem_mN : (γh, ((m * N : ℕ) : ℤ)) ∈ G :=
      AddSubgroup.subset_closure ⟨(γh, m * N), ⟨h, hh_mN, hvh⟩, rfl⟩
    have hmem_mN1 : (γh, ((m * N + 1 : ℕ) : ℤ)) ∈ G :=
      AddSubgroup.subset_closure ⟨(γh, m * N + 1), ⟨h, hh_mN1, hvh⟩, rfl⟩
    have h01 : ((0 : ValGroup V), (1 : ℤ)) ∈ G := by
      have hsub := G.sub_mem hmem_mN1 hmem_mN
      have heq : (γh, ((m * N + 1 : ℕ) : ℤ)) - (γh, ((m * N : ℕ) : ℤ)) = (0, 1) := by
        ext <;> simp
      rwa [heq] at hsub
    have hbasis : ∀ ℓ : Fin d, (e.symm (Pi.single ℓ 1), (0 : ℤ)) ∈ G := by
      intro ℓ
      have hvhx : v (h * x ℓ) = ((γh + e.symm (Pi.single ℓ 1) : ValGroup V) : WithTop _) := by
        rw [v.map_mul, hvh, hx ℓ, WithTop.coe_add]
      have hmem_hx : (γh + e.symm (Pi.single ℓ 1), ((m * N : ℕ) : ℤ)) ∈ G :=
        AddSubgroup.subset_closure
          ⟨(γh + e.symm (Pi.single ℓ 1), m * N), ⟨h * x ℓ, hhx_mN ℓ, hvhx⟩, rfl⟩
      have hsub := G.sub_mem hmem_hx hmem_mN
      have heq :
          (γh + e.symm (Pi.single ℓ 1), ((m * N : ℕ) : ℤ)) - (γh, ((m * N : ℕ) : ℤ)) =
          (e.symm (Pi.single ℓ 1), 0) := by
        ext <;> simp
      rwa [heq] at hsub
    refine top_unique fun ⟨γ, z⟩ _ ↦ ?_
    have hγ_sum : γ = ∑ ℓ : Fin d, (e γ ℓ) • e.symm (Pi.single ℓ 1) := by
      apply e.injective
      rw [map_sum]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hp_eq : (γ, z) =
        (∑ ℓ : Fin d, (e γ ℓ) • (e.symm (Pi.single ℓ 1), (0 : ℤ))) +
          z • ((0 : ValGroup V), (1 : ℤ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
        simpa only [Prod.smul_fst] using hγ_sum
      · rw [Prod.snd_add, Prod.snd_sum]
        simp only [Prod.smul_snd, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
          mul_one]
    rw [hp_eq]
    refine G.add_mem ?_ (G.zsmul_mem h01 z)
    exact G.sum_mem fun ℓ _ ↦ G.zsmul_mem (hbasis ℓ) (e γ ℓ)
  obtain ⟨L, hL⟩ :=
    PaperLib.AlgebraicGeometry.CutkoskyProof.tendsto_finrank_div_pow_of_finite_residueField
      v e W hbdd hgen
  refine ⟨L, hL.congr fun m ↦ ?_⟩
  rw [cohomologyFinrank_pow_eq_finrank_cartierSeries k hDa U hU_ne hcover g hg m]

end MainTheorem

end

end

end AlgebraicGeometry.CutkoskyProof
