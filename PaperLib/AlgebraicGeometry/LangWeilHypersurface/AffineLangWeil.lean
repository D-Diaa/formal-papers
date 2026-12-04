module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineDichotomy

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.UltraproductZeroLocus

/-!
# Uniform Multi-Equation Affine Lang--Weil Discretization over Finite Fields

Pure-proof under standard Lean axioms of the uniform multi-equation affine Lang--Weil
discretization theorem over
arbitrary finite fields: for fixed $(n, m, d)$ (or bounded complexity $|\sigma|, |\iota|,
\deg(P_j) \le M$), there exist $C_{\mathrm{mult}} \ge 1$ and $E_{\mathrm{err}} \ge 0$ such that
for every finite field $F$ of cardinality $q = |F|$ and every polynomial family $P$, either
$|Z_F(P)| = 0$ or there exist $1 \le c \le C_{\mathrm{mult}}$ and $0 \le \dim \le |\sigma|$ with
\[
  \bigl||Z_F(P)| - c\, q^{\dim}\bigr| \;\le\; E_{\mathrm{err}}\, q^{\dim - 1/2},
  \qquad\text{equivalently}\qquad
  \biggl|\frac{|Z_F(P)|}{q^{\dim}} - c\biggr| \;\le\; \frac{E_{\mathrm{err}}}{\sqrt{q}}.
\]

## Main declarations

* `MvPolynomial.exists_affineCommonZeroCard_eq_zero_or_langWeil_discretization`,
  `MvPolynomial.exists_affineCommonZeroCard_langWeil_discretization`,
  `MvPolynomial.exists_affineCommonZeroCard_div_pow_sub_le_div_sqrt`: uniform discretization for
  fixed $(n, m, d)$.
* `MvPolynomial.exists_affineCommonZeroCard_eq_zero_or_langWeil_of_complexity_le`,
  `MvPolynomial.exists_affineCommonZeroCard_langWeil_of_complexity_le`,
  `MvPolynomial.exists_affineCommonZeroCard_div_pow_of_complexity_le`: bounded-complexity
  discretization over arbitrary finite index types.
* `MvPolynomial.affineCommonZeroCard_empty_witness`,
  `MvPolynomial.affineCommonZeroCard_two_points_witness`,
  `MvPolynomial.affineCommonZeroCard_two_lines_witness`,
  `MvPolynomial.exists_affineCommonZero_langWeil_regime_witnesses`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open Filter
open scoped Cardinal TensorProduct IntermediateField.algebraAdjoinAdjoin

universe u v w

namespace MvPolynomial

/-! ### 1. Transcendence dimension of prime and radical ideals -/

section TranscendenceDimension

private noncomputable def primeDim {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭)).toNat

private lemma primeDim_cast_eq_trdeg {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) K)) :
    ((primeDim 𝔭 : ℕ) : Cardinal) = Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭) :=
  Cardinal.cast_toNat_of_lt_aleph0 <|
    (trdeg_le_of_surjective (Ideal.Quotient.mkₐ K 𝔭) Ideal.Quotient.mk_surjective).trans_lt
      (by rw [MvPolynomial.trdeg_of_isDomain]; simp)

private lemma primeDim_le {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) K)) : primeDim 𝔭 ≤ n := by
  have hle : ((primeDim 𝔭 : ℕ) : Cardinal) ≤ (n : Cardinal) := by
    rw [primeDim_cast_eq_trdeg]
    exact (trdeg_le_of_surjective (Ideal.Quotient.mkₐ K 𝔭) Ideal.Quotient.mk_surjective).trans
      (by rw [MvPolynomial.trdeg_of_isDomain]; simp)
  exact_mod_cast hle

private lemma trdeg_fractionRing_eq {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) K)) [𝔭.IsPrime] :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭)) =
      Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭) := by
  let A := MvPolynomial (Fin n) K ⧸ 𝔭; let L := FractionRing A
  have : Algebra.IsAlgebraic A L := ⟨fun z ↦ by
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hzb⟩ := IsLocalization.surj (nonZeroDivisors A) z
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, fun h0 ↦ ?_, by
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [mul_comm, hzb, sub_self]⟩
    exact nonZeroDivisors.ne_zero hb
      (by simpa using congrArg (fun p : Polynomial A ↦ p.coeff 1) h0)⟩
  have hadd : Algebra.trdeg K A + Algebra.trdeg A L = Algebra.trdeg K L := trdeg_add_eq K A
  rw [trdeg_eq_zero (R := A) (A := L), add_zero] at hadd; exact hadd.symm

private lemma optionEquivLeft_rename_some {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) : optionEquivLeft R σ (rename Option.some f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add _ _ hx hy => simp [map_add, hx, hy]
  | mul_X _ _ hx => simp [map_mul, hx, optionEquivLeft_X_some]

private lemma primeDim_lt_of_lt {K : Type*} [Field K] {n : ℕ}
    {𝔭 𝔮 : Ideal (MvPolynomial (Fin n) K)} [𝔭.IsPrime] [𝔮.IsPrime] (hlt : 𝔭 < 𝔮) :
    primeDim 𝔮 < primeDim 𝔭 := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ 𝔭; let B := MvPolynomial (Fin n) K ⧸ 𝔮
  let π : A →ₐ[K] B := Ideal.Quotient.factorₐ K hlt.le
  have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective hlt.le
  obtain ⟨g, hg𝔮, hg𝔭⟩ := IsConcreteLE.exists_of_lt hlt
  set a : A := Ideal.Quotient.mk 𝔭 g
  have ha_ne : a ≠ 0 := fun h0 ↦ hg𝔭 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hπa : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg𝔮
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K B
  let liftB : t → A := fun x ↦ Function.surjInv hπ_surj x.1
  have hπ_aeval : ∀ f : MvPolynomial t K, π (aeval liftB f) = aeval ((↑) : t → B) f :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext (R := K) (f := π.comp (aeval liftB))
      (g := aeval ((↑) : t → B)) fun x ↦ by simp [liftB, Function.surjInv_eq hπ_surj x.1])
  let v : Option t → A := Option.elim' a liftB
  have hsplit : ∀ P : MvPolynomial (Option t) K, aeval v P = 0 →
      (optionEquivLeft K t P).coeff 0 = 0 ∧
        P = X none * (optionEquivLeft K t).symm (optionEquivLeft K t P).divX := by
    intro P h0; set p := optionEquivLeft K t P
    have hP : X none * (optionEquivLeft K t).symm p.divX + rename Option.some (p.coeff 0) = P :=
      (optionEquivLeft K t).injective <| by
        rw [map_add, map_mul, optionEquivLeft_X_none, (optionEquivLeft K t).apply_symm_apply,
          optionEquivLeft_rename_some]; exact Polynomial.X_mul_divX_add p
    have hπ0 : aeval ((↑) : t → B) (p.coeff 0) = 0 := by
      have h1 : π (aeval v (X none * (optionEquivLeft K t).symm p.divX +
          rename Option.some (p.coeff 0))) = 0 := by rw [hP, h0, map_zero]
      rw [map_add, map_mul, aeval_X, map_add, map_mul] at h1
      change π a * π _ + π (aeval v (rename Option.some (p.coeff 0))) = 0 at h1
      rwa [hπa, zero_mul, zero_add, aeval_rename, show v ∘ Option.some = liftB from rfl,
        hπ_aeval] at h1
    have hc0 : p.coeff 0 = 0 := (algebraicIndependent_iff.mp ht.1) _ hπ0
    exact ⟨hc0, by rw [← hP, hc0, map_zero, add_zero]⟩
  have h_aeval_zero : ∀ (d : ℕ) (P : MvPolynomial (Option t) K),
      (optionEquivLeft K t P).natDegree ≤ d → aeval v P = 0 → P = 0 := by
    intro d; induction d with
    | zero =>
      intro P hdeg h0
      exact (optionEquivLeft K t).injective <| by
        rw [map_zero, Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg),
          (hsplit P h0).1, map_zero]
    | succ d ih =>
      intro P hdeg h0
      set Q := (optionEquivLeft K t).symm (optionEquivLeft K t P).divX
      have hP : P = X none * Q := (hsplit P h0).2
      have hQ0 : aeval v Q = 0 := (mul_eq_zero.mp (by
        simpa [v, aeval_X, map_mul] using (hP ▸ h0 : aeval v (X none * Q) = 0) :
        a * aeval v Q = 0)).resolve_left ha_ne
      have hQdeg : (optionEquivLeft K t Q).natDegree ≤ d := by
        rw [(optionEquivLeft K t).apply_symm_apply, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      rw [hP, ih Q hQdeg hQ0, mul_zero]
  have hcard : #(Option t) ≤ Algebra.trdeg K A :=
    (algebraicIndependent_iff.mpr fun P hP ↦ h_aeval_zero _ P le_rfl hP).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, ht.cardinalMk_eq_trdeg, ← primeDim_cast_eq_trdeg 𝔮,
    ← primeDim_cast_eq_trdeg 𝔭] at hcard
  exact_mod_cast Cardinal.natCast_add_one_le_iff.mp hcard

private noncomputable def idealDim {K : Type*} [Field K] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).toFinset.sup primeDim

private noncomputable def topCount {K : Type*} [Field K] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).toFinset.filter
    fun 𝔭 ↦ primeDim 𝔭 = idealDim J).card

private lemma idealDim_le {K : Type*} [Field K] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) K)) : idealDim J ≤ n :=
  Finset.sup_le fun 𝔭 _ ↦ primeDim_le 𝔭

private lemma exists_max_minimalPrime {K : Type*} [Field K] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤) :
    ∃ 𝔭 ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).toFinset,
      primeDim 𝔭 = idealDim J := by
  obtain ⟨𝔐, h𝔐, hJle⟩ := Ideal.exists_le_maximal J hJ
  have : 𝔐.IsPrime := h𝔐.isPrime
  obtain ⟨𝔭₀, h𝔭₀, _⟩ := Ideal.exists_minimalPrimes_le hJle
  obtain ⟨𝔭, h𝔭, hmax⟩ := Finset.exists_mem_eq_sup _
    ⟨𝔭₀, (Set.Finite.mem_toFinset _).mpr h𝔭₀⟩ primeDim
  exact ⟨𝔭, h𝔭, hmax.symm⟩

private lemma one_le_topCount {K : Type*} [Field K] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤) : 1 ≤ topCount J := by
  obtain ⟨𝔭, h𝔭, hmax⟩ := exists_max_minimalPrime hJ
  exact Finset.card_pos.mpr ⟨𝔭, Finset.mem_filter.mpr ⟨h𝔭, hmax⟩⟩

private lemma idealDim_lt_primeDim_of_lt {K : Type*} [Field K] {n : ℕ}
    {𝔭 J : Ideal (MvPolynomial (Fin n) K)} [𝔭.IsPrime] (hlt : 𝔭 < J) (hJ : J ≠ ⊤) :
    idealDim J < primeDim 𝔭 := by
  obtain ⟨𝔮, h𝔮, hmax⟩ := exists_max_minimalPrime hJ
  have h𝔮_min := (Set.Finite.mem_toFinset _).mp h𝔮
  have : 𝔮.IsPrime := h𝔮_min.1.1
  exact hmax ▸ primeDim_lt_of_lt (hlt.trans_le h𝔮_min.1.2)

private lemma vanishingIdeal_inter_minimalPrime_eq {K : Type*} [Field K] {n : ℕ}
    {Z : Set (Fin n → K)} {𝔭 : Ideal (MvPolynomial (Fin n) K)}
    (h𝔭 : 𝔭 ∈ (vanishingIdeal K Z).minimalPrimes) :
    vanishingIdeal K (Z ∩ zeroLocus K 𝔭) = 𝔭 := by
  classical
  set J := vanishingIdeal K Z
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) J
  have hcov : Z ⊆ ⋃ 𝔮 ∈ J.minimalPrimes, (Z ∩ zeroLocus K 𝔮) := fun x hx ↦ by
    have hle : J ≤ vanishingIdeal K {x} :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
    obtain ⟨𝔮, h𝔮, h𝔮le⟩ := Ideal.exists_minimalPrimes_le hle
    exact Set.mem_biUnion h𝔮 ⟨hx, mem_zeroLocus_iff.mpr fun f hf ↦
      (mem_vanishingIdeal_singleton_iff x f).mp (h𝔮le hf)⟩
  have h𝔭prime : 𝔭.IsPrime := h𝔭.1.1
  refine le_antisymm (fun f hf ↦ ?_) (fun f hf ↦
    mem_vanishingIdeal_iff.mpr fun x hx ↦ (mem_zeroLocus_iff.mp hx.2) f hf)
  set S := hfin.toFinset.erase 𝔭
  choose g hg using show ∀ 𝔮 ∈ S, ∃ g, g ∈ 𝔮 ∧ g ∉ 𝔭 from fun 𝔮 h𝔮 ↦ by
    by_contra! hle
    exact (Finset.mem_erase.mp h𝔮).1
      (le_antisymm hle (h𝔭.2 (hfin.mem_toFinset.mp (Finset.mem_erase.mp h𝔮).2).1 hle))
  have hprod_mem : f * ∏ 𝔮 ∈ S.attach, g 𝔮.1 𝔮.2 ∈ J := by
    rw [mem_vanishingIdeal_iff]; intro x hx
    obtain ⟨𝔮, h𝔮, hx𝔮⟩ := Set.mem_iUnion₂.mp (hcov hx)
    rw [map_mul]
    by_cases hEq : 𝔮 = 𝔭
    · subst hEq; rw [(mem_vanishingIdeal_iff.mp hf) x hx𝔮, zero_mul]
    · have h𝔮S : 𝔮 ∈ S := Finset.mem_erase.mpr ⟨hEq, hfin.mem_toFinset.mpr h𝔮⟩
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_attach S ⟨𝔮, h𝔮S⟩)
        ((mem_zeroLocus_iff.mp hx𝔮.2) (g 𝔮 h𝔮S) (hg 𝔮 h𝔮S).1), mul_zero]
  exact (h𝔭prime.mem_or_mem (h𝔭.1.2 hprod_mem)).resolve_right fun hmem ↦ by
    obtain ⟨⟨𝔮, h𝔮S⟩, -, hmem_g⟩ := h𝔭prime.prod_mem_iff.mp hmem
    exact (hg 𝔮 h𝔮S).2 hmem_g

end TranscendenceDimension

/-! ### 2. Two-sided birational hypersurface model over a perfect field -/

section TwoSidedBirationalModel

private lemma isAbsolutelyIrreducible_of_quotient_injective_regular {K L : Type*} [Field K]
    [Field L] [Algebra K L] [Algebra.IsRegularExtension K L] {σ : Type*}
    {H : MvPolynomial σ K} (hH0 : H ≠ 0)
    (φ : MvPolynomial σ K ⧸ Ideal.span {H} →ₐ[K] L) (hφ : Function.Injective φ) :
    H.IsAbsolutelyIrreducible := by
  classical
  let Kbar := AlgebraicClosure K
  have : IsDomain (L ⊗[K] Kbar) := Algebra.IsRegularExtension.isDomain_tensorProduct Kbar
  have : IsDomain ((MvPolynomial σ K ⧸ Ideal.span {H}) ⊗[K] Kbar) :=
    Function.Injective.isDomain (Algebra.TensorProduct.map φ (AlgHom.id K Kbar)).toRingHom
      (Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap hφ)
  let e1 :=
    Algebra.TensorProduct.quotientTensorEquiv (R := K) K Kbar (MvPolynomial σ K) (Ideal.span {H})
  let e2 : MvPolynomial σ K ⊗[K] Kbar ≃ₐ[K] MvPolynomial σ Kbar :=
    (Algebra.TensorProduct.comm K (MvPolynomial σ K) Kbar).trans
      ((MvPolynomial.algebraTensorAlgEquiv K Kbar).restrictScalars K)
  have hmap : Ideal.span {H.map (algebraMap K Kbar)} =
      ((Ideal.span {H}).map (algebraMap (MvPolynomial σ K) (MvPolynomial σ K ⊗[K] Kbar))).map
        (e2.toRingEquiv : MvPolynomial σ K ⊗[K] Kbar →+* MvPolynomial σ Kbar) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    congr 1; ext d; simp [e2, MvPolynomial.algebraTensorAlgEquiv_tmul]
  have hdomQ : IsDomain (MvPolynomial σ Kbar ⧸ Ideal.span {H.map (algebraMap K Kbar)}) :=
    (e1.toRingEquiv.trans (Ideal.quotientEquiv _ _ e2.toRingEquiv hmap)).symm.toMulEquiv.isDomain _
  have hHK : H.map (algebraMap K Kbar) ≠ 0 := fun h0 ↦
    hH0 (map_injective _ (algebraMap K Kbar).injective (by simpa using h0))
  rw [isAbsolutelyIrreducible_iff]
  exact ((Ideal.span_singleton_prime hHK).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdomQ))
    |>.irreducible

private lemma exists_clear_poly_denom {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (f : Polynomial F) :
    ∃ (g : Polynomial R) (r0 : R), r0 ≠ 0 ∧
      Polynomial.C (algebraMap R F r0) * f = g.map (algebraMap R F) := by
  classical
  let m0 := IsLocalization.commonDenom (nonZeroDivisors R) f.support f.coeff
  let g : Polynomial R := ∑ j ∈ f.support.attach, Polynomial.monomial j.1
    (IsLocalization.integerMultiple (nonZeroDivisors R) f.support f.coeff j)
  refine ⟨g, m0.1, nonZeroDivisors.ne_zero m0.2, ?_⟩
  ext j; rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases hj : j ∈ f.support
  · have hg_j : g.coeff j =
        IsLocalization.integerMultiple (nonZeroDivisors R) f.support f.coeff ⟨j, hj⟩ := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h))
        (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]; simp
    rw [hg_j, IsLocalization.map_integerMultiple]; exact (Algebra.smul_def m0.1 (f.coeff j)).symm
  · have hg0 : g.coeff j = 0 := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : k.1 = j ↦ hj (h ▸ k.2)
    rw [Polynomial.notMem_support_iff.mp hj, hg0, mul_zero, map_zero]

private lemma aeval_quotient_X {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K) :
    aeval (fun i ↦ algebraMap (MvPolynomial (Fin n) K ⧸ 𝔭)
      (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (X i))) f =
      algebraMap (MvPolynomial (Fin n) K ⧸ 𝔭)
        (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 f) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (R := K)
    (g := (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K ⧸ 𝔭) _).comp
      (Ideal.Quotient.mkₐ K 𝔭)) fun i ↦ by simp) f

private lemma exists_hypersurface_coords {K : Type*} [Field K] [PerfectField K]
    {n : ℕ} {𝔭 : Ideal (MvPolynomial (Fin n) K)} [𝔭.IsPrime]
    (hic : IsIntegrallyClosedIn K (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭))) :
    let s := primeDim 𝔭
    ∃ (vL : Fin (s + 1) → FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭))
      (H : MvPolynomial (Fin (s + 1)) K) (a : Fin n → MvPolynomial (Fin (s + 1)) K)
      (b : MvPolynomial (Fin (s + 1)) K),
      H.IsAbsolutelyIrreducible ∧ (Ideal.span {H}).IsPrime ∧ primeDim (Ideal.span {H}) ≤ s ∧
      aeval vL b ≠ 0 ∧ (∀ f, aeval vL f = 0 ↔ H ∣ f) ∧
      (∀ i : Fin n, aeval vL (a i) / aeval vL b =
        algebraMap (MvPolynomial (Fin n) K ⧸ 𝔭) _ (Ideal.Quotient.mk 𝔭 (X i))) := by
  classical
  let s := primeDim 𝔭; let A := MvPolynomial (Fin n) K ⧸ 𝔭; let L := FractionRing A
  have : Algebra.EssFiniteType K A := inferInstance
  have : Algebra.EssFiniteType A L :=
    Algebra.EssFiniteType.of_isLocalization (S := L) (nonZeroDivisors A)
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.comp K A L
  have : Algebra.IsRegularExtension K L :=
    (Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField K L).mpr hic
  obtain ⟨t, ht_tb, ht_sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  have ht_card : t.card = s := by
    have h1 : (t.card : Cardinal) = Algebra.trdeg K L := by
      rw [← ht_tb.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset]
    rw [trdeg_fractionRing_eq 𝔭, ← primeDim_cast_eq_trdeg 𝔭] at h1; exact_mod_cast h1
  let e_t : t ≃ Fin s := t.equivFinOfCardEq ht_card
  let tf : Fin s → L := fun l ↦ (e_t.symm l : L)
  have hrange_tf : Set.range tf = (t : Set L) := by
    ext x; simp only [Set.mem_range, tf, Finset.mem_coe]
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (e_t.symm l).2, fun hx ↦ ⟨e_t ⟨x, hx⟩, by simp⟩⟩
  have htf_indep : AlgebraicIndependent K tf := ht_tb.1.comp e_t.symm e_t.symm.injective
  let Rring := Algebra.adjoin K (Set.range tf)
  let Efield := IntermediateField.adjoin K (Set.range tf)
  have : Algebra.IsAlgebraic Efield L := by
    have h1 := ht_tb.isAlgebraic_field
    rwa [show Set.range ((↑) : t → L) = Set.range tf by
      rw [hrange_tf]; exact Subtype.range_coe_subtype] at h1
  have : Algebra.EssFiniteType Efield L := Algebra.EssFiniteType.of_comp K Efield L
  have : Module.Finite Efield L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsSeparable Efield L := by
    rwa [show Efield = IntermediateField.adjoin K (t : Set L) by simp only [Efield, hrange_tf]]
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element Efield L
  have : IsIntegrallyClosed Rring := IsIntegrallyClosed.of_equiv htf_indep.aevalEquiv.toRingEquiv
  have : IsFractionRing Rring Efield := inferInstance
  obtain ⟨⟨m₀, hm₀⟩, hy_int⟩ :=
    (Algebra.IsIntegral.isIntegral (R := Efield) α).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors Rring) α
  set y : L := (⟨m₀, hm₀⟩ : nonZeroDivisors Rring) • α
  have hy_top : IntermediateField.adjoin Efield {y} = ⊤ := by
    have hm₀_ne : (m₀ : L) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hm₀ (Subtype.ext h0)
    rw [eq_top_iff, ← hα_top, IntermediateField.adjoin_le_iff]; intro z hz
    rw [Set.mem_singleton_iff] at hz
    have hm₀_E : (m₀ : L) ∈ Efield := IntermediateField.algebra_adjoin_le_adjoin K _ m₀.2
    rw [show z = (algebraMap Efield L ⟨m₀.1, hm₀_E⟩)⁻¹ * y by
      rw [hz]; change α = (m₀.1)⁻¹ * (m₀.1 * α); rw [inv_mul_cancel_left₀ hm₀_ne]]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y))
  let eqR : MvPolynomial (Fin s) K ≃ₐ[K] Rring := htf_indep.aevalEquiv
  let pR : Polynomial Rring := minpoly Rring y
  let H0 : MvPolynomial (Option (Fin s)) K :=
    (optionEquivLeft K (Fin s)).symm (pR.map eqR.symm.toRingHom)
  have hH0_opt : optionEquivLeft K (Fin s) H0 = pR.map eqR.symm.toRingHom :=
    (optionEquivLeft K (Fin s)).apply_symm_apply _
  let v0 : Option (Fin s) → L := Option.elim' y tf
  let xL : Fin n → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
  have haeval_eq : ∀ f : MvPolynomial (Option (Fin s)) K,
      aeval v0 f =
        Polynomial.aeval y ((optionEquivLeft K (Fin s) f).map eqR.toRingHom) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [aeval_C, optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
      change algebraMap K L c = algebraMap Rring L (eqR (C c))
      rw [show C c = algebraMap K _ c from rfl, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply K Rring L]
    | add _ _ hp hq => simp [map_add, hp, hq]
    | mul_X _ i hp => cases i with
      | none => simp [map_mul, hp, optionEquivLeft_X_none, v0]
      | some l =>
        simp only [map_mul, hp, optionEquivLeft_X_some, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.aeval_C, aeval_X, v0, Option.elim'_some]
        congr 1; have h := htf_indep.algebraMap_aevalEquiv (X l); rw [aeval_X] at h; exact h.symm
  have hcomp_LR : eqR.symm.toRingHom.comp eqR.toRingHom = RingHom.id _ :=
    RingHom.ext fun z ↦ eqR.symm_apply_apply z
  have hcomp_RL : eqR.toRingHom.comp eqR.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun z ↦ eqR.apply_symm_apply z
  have hdvd0 : ∀ f : MvPolynomial (Option (Fin s)) K, aeval v0 f = 0 ↔ H0 ∣ f := fun f ↦ by
    rw [haeval_eq f, minpoly.isIntegrallyClosed_dvd_iff hy_int]; constructor
    · rintro ⟨q, hq⟩
      refine ⟨(optionEquivLeft K (Fin s)).symm (q.map eqR.symm.toRingHom),
        (optionEquivLeft K (Fin s)).injective ?_⟩
      rw [map_mul, hH0_opt, (optionEquivLeft K (Fin s)).apply_symm_apply, ← Polynomial.map_mul,
        ← hq, Polynomial.map_map, hcomp_LR, Polynomial.map_id]
    · rintro ⟨q, rfl⟩; refine ⟨(optionEquivLeft K (Fin s) q).map eqR.toRingHom, ?_⟩
      rw [map_mul, hH0_opt, Polynomial.map_mul, Polynomial.map_map, hcomp_RL, Polynomial.map_id]
  choose a0 b0 hb0_ne ha0_eq using show ∀ i : Fin n, ∃ (ai : MvPolynomial (Option (Fin s)) K)
      (bi : MvPolynomial (Fin s) K), bi ≠ 0 ∧ aeval v0 ai = aeval tf bi * xL i from fun i ↦ by
    have hmem : xL i ∈ Algebra.adjoin Efield ({y} : Set L) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), hy_top]; trivial
    obtain ⟨gE, hgE⟩ := (Algebra.adjoin_singleton_eq_range_aeval Efield y).symm ▸ hmem
    obtain ⟨gR, bR, hbR_ne, hgR⟩ := exists_clear_poly_denom (R := Rring) (F := Efield) gE
    refine ⟨(optionEquivLeft K (Fin s)).symm (gR.map eqR.symm.toRingHom), eqR.symm bR,
      fun h0 ↦ hbR_ne (eqR.symm.injective (by simpa using h0)), ?_⟩
    rw [haeval_eq, (optionEquivLeft K (Fin s)).apply_symm_apply, Polynomial.map_map,
      hcomp_RL, Polynomial.map_id, ← Polynomial.aeval_map_algebraMap Efield y gR, ← hgR,
      map_mul, Polynomial.aeval_C, show Polynomial.aeval y gE = xL i from hgE,
      ← IsScalarTower.algebraMap_apply Rring Efield L]
    congr 1; simpa [eqR] using htf_indep.algebraMap_aevalEquiv (eqR.symm bR)
  let bbase : MvPolynomial (Fin s) K := ∏ i : Fin n, b0 i
  let eOpt : Option (Fin s) ≃ Fin (s + 1) := Fintype.equivFinOfCardEq (by simp)
  let vL : Fin (s + 1) → L := v0 ∘ eOpt.symm; let H : MvPolynomial (Fin (s + 1)) K := rename eOpt H0
  let b : MvPolynomial (Fin (s + 1)) K := rename eOpt (rename Option.some bbase)
  let a : Fin n → MvPolynomial (Fin (s + 1)) K := fun i ↦
    rename eOpt (a0 i * rename Option.some (∏ j ∈ Finset.univ.erase i, b0 j))
  have haev_ren : ∀ f : MvPolynomial (Option (Fin s)) K, aeval vL (rename eOpt f) = aeval v0 f :=
    fun f ↦ by rw [aeval_rename]; congr 1; ext idx; simp [vL]
  have hdvd : ∀ f : MvPolynomial (Fin (s + 1)) K, aeval vL f = 0 ↔ H ∣ f := fun f ↦ by
    rw [show aeval vL f = aeval v0 (rename eOpt.symm f) by
      rw [← haev_ren (rename eOpt.symm f), rename_rename]; simp, hdvd0]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨rename eOpt q, by rw [← map_mul, ← hq, rename_rename]; simp⟩,
      fun ⟨q, hq⟩ ↦ ⟨rename eOpt.symm q, by rw [hq, map_mul, rename_rename]; simp⟩⟩
  let φ : MvPolynomial (Fin (s + 1)) K ⧸ Ideal.span {H} →ₐ[K] L :=
    Ideal.Quotient.liftₐ (Ideal.span {H}) (aeval vL) fun f hf ↦ by
      have hker : Ideal.span {H} ≤ RingHom.ker (aeval vL).toRingHom :=
        (Ideal.span_singleton_le_iff_mem _).mpr ((hdvd H).mpr dvd_rfl)
      exact hker hf
  have hφ_inj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((hdvd f).mp hz))
  have hH_ne0 : H ≠ 0 := fun h0 ↦ ((minpoly.monic hy_int).map eqR.symm.toRingHom).ne_zero <| by
    have hH00 : H0 = 0 := rename_injective _ eOpt.injective (by simpa [H] using h0)
    rw [← hH0_opt, hH00, map_zero]
  have hdim_le : primeDim (Ideal.span {H}) ≤ s := by
    have hle : ((primeDim (Ideal.span {H}) : ℕ) : Cardinal) ≤ (s : Cardinal) := by
      rw [primeDim_cast_eq_trdeg, primeDim_cast_eq_trdeg 𝔭, ← trdeg_fractionRing_eq 𝔭]
      exact trdeg_le_of_injective φ hφ_inj
    exact_mod_cast hle
  have hb_vL_ne : aeval vL b ≠ 0 := by
    rw [haev_ren, aeval_rename, show v0 ∘ Option.some = tf from rfl]
    exact fun h0 ↦ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb0_ne i)
      ((algebraicIndependent_iff_injective_aeval.mp htf_indep) (h0.trans (map_zero _).symm))
  refine ⟨vL, H, a, b, isAbsolutelyIrreducible_of_quotient_injective_regular hH_ne0 φ hφ_inj,
    (Ideal.Quotient.isDomain_iff_prime _).mp (Function.Injective.isDomain φ.toRingHom hφ_inj),
    hdim_le, hb_vL_ne, hdvd, fun i ↦ ?_⟩
  rw [div_eq_iff hb_vL_ne, haev_ren, haev_ren, map_mul, aeval_rename, aeval_rename]
  have hsplit : bbase = b0 i * ∏ j ∈ Finset.univ.erase i, b0 j :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  change aeval v0 (a0 i) * aeval tf (∏ j ∈ Finset.univ.erase i, b0 j) = xL i * aeval tf bbase
  rw [ha0_eq i, hsplit, map_mul]; ring

private lemma exists_twoSided_birational_model {K : Type*} [Field K] [PerfectField K]
    {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) K)
    {𝔭 : Ideal (MvPolynomial (Fin n) K)} [𝔭.IsPrime]
    (hJeq : vanishingIdeal K {x : Fin n → K | ∀ j, eval x (P j) = 0} = 𝔭) :
    let s := primeDim 𝔭
    ∃ (H : MvPolynomial (Fin (s + 1)) K)
      (a : Fin n → MvPolynomial (Fin (s + 1)) K) (b W_H : MvPolynomial (Fin (s + 1)) K)
      (cFin : Fin (s + 1) → MvPolynomial (Fin n) K) (d W : MvPolynomial (Fin n) K),
      H.IsAbsolutelyIrreducible ∧ (Ideal.span {H}).IsPrime ∧ primeDim (Ideal.span {H}) ≤ s ∧
      W_H ∉ Ideal.span {H} ∧ W ∉ 𝔭 ∧
      (∀ v : Fin (s + 1) → K, eval v H = 0 → eval v W_H ≠ 0 →
        let x : Fin n → K := fun i ↦ eval v (a i) / eval v b
        (∀ j, eval x (P j) = 0) ∧ eval v b ≠ 0 ∧ eval x d ≠ 0 ∧
        ∀ t, eval x (cFin t) / eval x d = v t) ∧
      (∀ x : Fin n → K, (∀ j, eval x (P j) = 0) → eval x W ≠ 0 →
        let v : Fin (s + 1) → K := fun t ↦ eval x (cFin t) / eval x d
        eval x d ≠ 0 ∧ eval v H = 0 ∧ eval v b ≠ 0 ∧
        ∀ i, eval v (a i) / eval v b = x i) := by
  classical
  let s := primeDim 𝔭; let A := MvPolynomial (Fin n) K ⧸ 𝔭; let L := FractionRing A
  let xL : Fin n → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
  obtain ⟨vL, H, a, b, hH_abs, hH_prime, hdim_le, hb_vL_ne, hdvd, ha_div_b⟩ :=
    exists_hypersurface_coords (isIntegrallyClosedIn_fractionRing_of_eq_vanishingIdeal hJeq)
  have hmem_iff : ∀ f : MvPolynomial (Fin n) K, f ∈ 𝔭 ↔ aeval xL f = 0 := fun f ↦ by
    rw [aeval_quotient_X 𝔭, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h ↦ by rw [h, map_zero],
      fun h ↦ IsFractionRing.injective A L (h.trans (map_zero _).symm)⟩
  choose c' d' hd'_not hc'_eq using show ∀ t : Fin (s + 1), ∃ c d : MvPolynomial (Fin n) K,
      d ∉ 𝔭 ∧ aeval xL c = vL t * aeval xL d from fun t ↦ by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hzd⟩ := IsLocalization.surj (nonZeroDivisors A) (vL t)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨d, hd_eq⟩ := Ideal.Quotient.mk_surjective den
    exact ⟨c, d, fun hm ↦ nonZeroDivisors.ne_zero hden
      (by rw [← hd_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm),
      by rw [aeval_quotient_X 𝔭 c, aeval_quotient_X 𝔭 d, hd_eq, hzd]⟩
  let d : MvPolynomial (Fin n) K := ∏ t : Fin (s + 1), d' t
  have hd_not : d ∉ 𝔭 := fun hmem ↦ by
    obtain ⟨t, -, ht⟩ := (inferInstance : 𝔭.IsPrime).prod_mem_iff.mp hmem; exact hd'_not t ht
  let cFin : Fin (s + 1) → MvPolynomial (Fin n) K := fun t ↦
    c' t * ∏ t' ∈ Finset.univ.erase t, d' t'
  have hd_xL_ne : aeval xL d ≠ 0 := fun h0 ↦ hd_not ((hmem_iff d).mpr h0)
  have hc_eq : ∀ t : Fin (s + 1), aeval xL (cFin t) = vL t * aeval xL d := fun t ↦ by
    have hsplit : d = d' t * ∏ t' ∈ Finset.univ.erase t, d' t' :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
    simp only [cFin, hsplit, map_mul, hc'_eq t]; ring
  have hsubst_vL : ∀ f : MvPolynomial (Fin n) K,
      aeval vL (rationalSubst f a b) = (aeval vL b) ^ f.totalDegree * aeval xL f := fun f ↦ by
    rw [aeval_rationalSubst f a b vL hb_vL_ne]; simp_rw [ha_div_b]; rfl
  have hpull_xL : ∀ g : MvPolynomial (Fin (s + 1)) K,
      aeval xL (rationalSubst g cFin d) = (aeval xL d) ^ g.totalDegree * aeval vL g := fun g ↦ by
    rw [aeval_rationalSubst g cFin d xL hd_xL_ne]
    congr 1; exact congrArg (fun u ↦ aeval u g) (funext fun t ↦ by
      rw [hc_eq t, mul_div_cancel_right₀ _ hd_xL_ne])
  let W_H := b * rationalSubst d a b; let Bpull := rationalSubst b cFin d; let W := d * Bpull
  have hWH_not : W_H ∉ Ideal.span {H} := fun hmem ↦ by
    have h0 := (hdvd W_H).mpr (Ideal.mem_span_singleton.mp hmem)
    rw [map_mul, hsubst_vL d] at h0
    exact mul_ne_zero hb_vL_ne (mul_ne_zero (pow_ne_zero _ hb_vL_ne) hd_xL_ne) h0
  have hW_not : W ∉ 𝔭 := fun hmem ↦ (inferInstance : 𝔭.IsPrime).mem_or_mem hmem |>.elim hd_not
    fun hB ↦ mul_ne_zero (pow_ne_zero _ hd_xL_ne) hb_vL_ne (hpull_xL b ▸ (hmem_iff Bpull).mp hB)
  have hH_van : ∀ (f : MvPolynomial (Fin (s + 1)) K) (v : Fin (s + 1) → K),
      eval v H = 0 → aeval vL f = 0 → eval v f = 0 := fun f v hvH hf0 ↦ by
    obtain ⟨q, hq⟩ := (hdvd f).mp hf0; rw [hq, map_mul, hvH, zero_mul]
  refine ⟨H, a, b, W_H, cFin, d, W, hH_abs, hH_prime, hdim_le, hWH_not, hW_not, ?_, ?_⟩
  · intro v hvH hvW
    have hvb : eval v b ≠ 0 := left_ne_zero_of_mul (by simpa [W_H, map_mul] using hvW)
    have hvD : eval v (rationalSubst d a b) ≠ 0 :=
      right_ne_zero_of_mul (by simpa [W_H, map_mul] using hvW)
    set x : Fin n → K := fun i ↦ eval v (a i) / eval v b
    have hxd : eval x d ≠ 0 :=
      right_ne_zero_of_mul (by rwa [eval_rationalSubst d a b v hvb] at hvD)
    refine ⟨fun j ↦ ?_, hvb, hxd, fun t ↦ ?_⟩
    · have hPj : P j ∈ 𝔭 := hJeq ▸ mem_vanishingIdeal_iff.mpr fun z hz ↦ by
        rw [aeval_eq_eval]; exact hz j
      have h0 := hH_van (rationalSubst (P j) a b) v hvH
        (by rw [hsubst_vL, (hmem_iff _).mp hPj, mul_zero])
      rw [eval_rationalSubst (P j) a b v hvb] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hvb)
    · have h0 := hH_van (b ^ d.totalDegree * rationalSubst (cFin t) a b -
          X t * b ^ (cFin t).totalDegree * rationalSubst d a b) v hvH (by
        simp only [map_sub, map_mul, map_pow, aeval_X, hsubst_vL, hc_eq t]; ring)
      simp only [map_sub, map_mul, map_pow, eval_X, sub_eq_zero] at h0
      rw [eval_rationalSubst (cFin t) a b v hvb, eval_rationalSubst d a b v hvb] at h0
      exact (div_eq_iff hxd).mpr (mul_left_cancel₀
        (pow_ne_zero (d.totalDegree + (cFin t).totalDegree) hvb)
        (by rw [pow_add]; linear_combination h0))
  · intro x hxP hxW
    have hxd : eval x d ≠ 0 := left_ne_zero_of_mul (by simpa [W, map_mul] using hxW)
    have hxB : eval x Bpull ≠ 0 := right_ne_zero_of_mul (by simpa [W, map_mul] using hxW)
    set v : Fin (s + 1) → K := fun t ↦ eval x (cFin t) / eval x d
    have hx_van : ∀ f ∈ 𝔭, eval x f = 0 := fun f hf ↦ by
      rw [← aeval_eq_eval]; exact (mem_vanishingIdeal_iff.mp (hJeq.symm ▸ hf)) x hxP
    have hvH : eval v H = 0 := by
      have h0 := hx_van _ ((hmem_iff _).mpr (by rw [hpull_xL H, (hdvd H).mpr dvd_rfl, mul_zero]))
      rw [eval_rationalSubst H cFin d x hxd] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hxd)
    have hBx : eval x Bpull = (eval x d) ^ b.totalDegree * eval v b :=
      eval_rationalSubst b cFin d x hxd
    have hvb : eval v b ≠ 0 := right_ne_zero_of_mul (hBx ▸ hxB)
    refine ⟨hxd, hvH, hvb, fun i ↦ ?_⟩
    have hinv : d ^ (a i).totalDegree * X i * Bpull -
        d ^ b.totalDegree * rationalSubst (a i) cFin d ∈ 𝔭 := by
      rw [hmem_iff, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, aeval_X,
        hpull_xL b, hpull_xL (a i)]
      have ha_eq : xL i * aeval vL b = aeval vL (a i) := (eq_div_iff hb_vL_ne).mp (ha_div_b i).symm
      linear_combination (aeval xL d) ^ (a i).totalDegree * (aeval xL d) ^ b.totalDegree * ha_eq
    have h0 := hx_van _ hinv
    simp only [map_sub, map_mul, map_pow, eval_X, sub_eq_zero] at h0
    rw [hBx, eval_rationalSubst (a i) cFin d x hxd] at h0
    exact (div_eq_iff hvb).mpr (mul_left_cancel₀
      (pow_ne_zero ((a i).totalDegree + b.totalDegree) hxd)
      (by rw [pow_add]; linear_combination h0)).symm

end TwoSidedBirationalModel

/-! ### 3. Finite-field counting and Bonferroni union bounds -/

section FiniteFieldCounting

private lemma card_subtype_split_le {α β : Type*} [Finite α] [Finite β]
    (p q : α → Prop) (r : β → Prop) (f : {a // p a ∧ ¬ q a} → {b // r b})
    (hf : Function.Injective f) :
    Nat.card {a // p a} ≤ Nat.card {b // r b} + Nat.card {a // p a ∧ q a} := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 := Fintype.card_le_of_injective f hf
  have h2 : Fintype.card {a // p a} ≤
      Fintype.card {a // p a ∧ ¬ q a} + Fintype.card {a // p a ∧ q a} := by
    simp only [Fintype.card_subtype]
    exact (Finset.card_le_card fun a ha ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      by_cases hq : q a <;> tauto).trans (Finset.card_union_le _ _)
  omega

private lemma card_le_add_bad_of_section {F : Type*} [Field F] [Fintype F]
    {σ₁ σ₂ ι₁ ι₂ : Type*} [Fintype σ₁] [Fintype σ₂]
    (P₁ : ι₁ → MvPolynomial σ₁ F) (W : MvPolynomial σ₁ F) (P₂ : ι₂ → MvPolynomial σ₂ F)
    (a : σ₂ → MvPolynomial σ₁ F) (b : MvPolynomial σ₁ F)
    (c : σ₁ → MvPolynomial σ₂ F) (d : MvPolynomial σ₂ F)
    (hsec : ∀ x : σ₁ → F, (∀ j, eval x (P₁ j) = 0) → eval x W ≠ 0 →
      let y : σ₂ → F := fun i ↦ eval x (a i) / eval x b
      (∀ j, eval y (P₂ j) = 0) ∧ ∀ t, eval y (c t) / eval y d = x t) :
    affineCommonZeroCard F P₁ ≤ affineCommonZeroCard F P₂ +
      Nat.card {x : σ₁ → F // (∀ j, eval x (P₁ j) = 0) ∧ eval x W = 0} := by
  rw [affineCommonZeroCard_eq_natCard, affineCommonZeroCard_eq_natCard]
  refine card_subtype_split_le _ _ _
    (fun x ↦ ⟨fun i ↦ eval x.1 (a i) / eval x.1 b, (hsec x.1 x.2.1 x.2.2).1⟩) fun x₁ x₂ hEq ↦ ?_
  have hfun : (fun i ↦ eval x₁.1 (a i) / eval x₁.1 b) = (fun i ↦ eval x₂.1 (a i) / eval x₂.1 b) :=
    congrArg Subtype.val hEq
  apply Subtype.ext; ext t
  rw [← (hsec x₁.1 x₁.2.1 x₁.2.2).2 t, ← (hsec x₂.1 x₂.2.1 x₂.2.2).2 t, hfun]

private lemma sum_card_le_card_biUnion_add_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (A : α → Finset β) :
    ∑ i ∈ s, (A i).card ≤
      (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.sum_insert ha, Finset.erase_insert ha]
    have hunion := (Finset.card_union_add_card_inter (A a) (s.biUnion A)).symm
    have hinter : (A a ∩ s.biUnion A).card ≤ ∑ j ∈ s, (A a ∩ A j).card := by
      rw [Finset.inter_biUnion]; exact Finset.card_biUnion_le
    have htail : ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card ≤
        ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, (A i ∩ A j).card :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset
        (Finset.erase_subset_erase i (Finset.subset_insert a s))
    omega

end FiniteFieldCounting

/-! ### 4. Ultraproduct Łoś helpers and strong-induction Lang--Weil asymptotics -/

section UltraproductAsymptotics

private def IsUltraLift (u : Ultrafilter ℕ) {F : ℕ → Type} [∀ k, CommRing (F k)] {σ : Type*}
    (f : MvPolynomial σ ((u : Filter ℕ).Product F))
    (fk : (k : ℕ) → MvPolynomial σ (F k)) : Prop :=
  (∀ e, f.coeff e = (((fun k ↦ (fk k).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F))) ∧
    ∀ᶠ k in (u : Filter ℕ), (fk k).support ⊆ f.support

private lemma isUltraLift_of_exists_lift {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, CommRing (F k)] {σ : Type*} [Finite σ]
    (f : MvPolynomial σ ((u : Filter ℕ).Product F)) :
    ∃ fk : (k : ℕ) → MvPolynomial σ (F k), IsUltraLift u f fk ∧
      (∀ k, (fk k).support ⊆ f.support) ∧ (∀ k, (fk k).totalDegree ≤ f.totalDegree) := by
  let _ := Fintype.ofFinite σ
  obtain ⟨fk, hc, hs, hd⟩ := UltraMvPoly.exists_lift_mvPoly f
  exact ⟨fk, ⟨hc, Eventually.of_forall hs⟩, hs, hd⟩

private lemma eval_of_isUltraLift {u : Ultrafilter ℕ} {F : ℕ → Type} [∀ k, CommRing (F k)]
    {σ : Type*} [Finite σ] {f : MvPolynomial σ ((u : Filter ℕ).Product F)}
    {fk : (k : ℕ) → MvPolynomial σ (F k)} (h : IsUltraLift u f fk) (xk : (k : ℕ) → σ → F k) :
    eval (fun i ↦ ((fun k ↦ xk k i : (k : ℕ) → F k) : (u : Filter ℕ).Product F)) f =
      (((fun k ↦ eval (xk k) (fk k) : (k : ℕ) → F k) : (u : Filter ℕ).Product F)) := by
  classical
  let _ := Fintype.ofFinite σ
  let K := (u : Filter ℕ).Product F
  have hterms : ∀ e ∈ f.support,
      f.coeff e * ∏ i : σ, (((fun k ↦ xk k i : (k : ℕ) → F k) : K)) ^ e i =
        (((fun k ↦ (fk k).coeff e * ∏ i : σ, xk k i ^ e i : (k : ℕ) → F k) : K)) := by
    intro e _; rw [h.1 e]
    have hprod : (∏ i : σ, (((fun k ↦ xk k i : (k : ℕ) → F k) : K)) ^ e i) =
        (((fun k ↦ ∏ i : σ, xk k i ^ e i : (k : ℕ) → F k) : K)) := by
      rw [show (∏ i : σ, (((fun k ↦ xk k i : (k : ℕ) → F k) : K)) ^ e i) =
        ∏ i : σ, (((fun k ↦ xk k i ^ e i : (k : ℕ) → F k) : K)) from
        Finset.prod_congr rfl fun _ _ ↦ rfl,
        ← UltraMvPoly.coe_prod (u := u) (F := F) Finset.univ (fun i k ↦ xk k i ^ e i)]
      congr 1; ext k; simp [Finset.prod_apply]
    rw [hprod, ← Filter.Product.coe_mul]; rfl
  rw [eval_eq', Finset.sum_congr rfl hterms, ← Filter.Product.coe_sum, Filter.Product.coe_eq]
  filter_upwards [h.2] with k hsub
  simp only [Finset.sum_apply, eval_eq']
  exact (Finset.sum_subset hsub fun e _ hnot ↦ by rw [notMem_support_iff.mp hnot, zero_mul]).symm

private lemma coe_div_of_ne_zero {u : Ultrafilter ℕ} {F : ℕ → Type} [∀ k, Field (F k)]
    (a b : (k : ℕ) → F k) (hb : ((b : (u : Filter ℕ).Product F)) ≠ 0) :
    ((a : (u : Filter ℕ).Product F)) / ((b : (u : Filter ℕ).Product F)) =
      (((fun k ↦ a k / b k : (k : ℕ) → F k) : (u : Filter ℕ).Product F)) := by
  have hb_ev : ∀ᶠ k in (u : Filter ℕ), b k ≠ 0 :=
    (u.eventually_not (p := fun k ↦ b k = 0)).mpr fun h0 ↦ hb (Filter.Product.coe_eq.mpr h0)
  rw [div_eq_iff hb, ← Filter.Product.coe_mul, Filter.Product.coe_eq]
  exact hb_ev.mono fun k hk ↦ (div_mul_cancel₀ (a k) hk).symm

private lemma ultra_choose_point {u : Ultrafilter ℕ} {F : ℕ → Type} [∀ k, CommRing (F k)]
    {n r : ℕ} {P : Fin r → MvPolynomial (Fin n) ((u : Filter ℕ).Product F)}
    {Pk : (k : ℕ) → Fin r → MvPolynomial (Fin n) (F k)}
    (hP : ∀ j, IsUltraLift u (P j) (fun k ↦ Pk k j))
    (Q : (k : ℕ) → (Fin n → F k) → Prop)
    (h : ¬ ∀ᶠ k in (u : Filter ℕ), ∀ x : Fin n → F k, (∀ j, eval x (Pk k j) = 0) → Q k x) :
    ∃ xk : (k : ℕ) → Fin n → F k,
      (∀ j, eval (fun i ↦
        ((fun k ↦ xk k i : (k : ℕ) → F k) : (u : Filter ℕ).Product F)) (P j) = 0) ∧
      ∀ᶠ k in (u : Filter ℕ), (∀ j, eval (xk k) (Pk k j) = 0) ∧ ¬ Q k (xk k) := by
  classical
  rw [← Ultrafilter.eventually_not] at h
  have hbad : ∀ᶠ k in (u : Filter ℕ), ∃ x : Fin n → F k, (∀ j, eval x (Pk k j) = 0) ∧ ¬ Q k x :=
    h.mono fun k hk ↦ by push Not at hk; exact hk
  let xk : (k : ℕ) → Fin n → F k := fun k ↦
    if hx : ∃ x : Fin n → F k, (∀ j, eval x (Pk k j) = 0) ∧ ¬ Q k x then hx.choose else 0
  refine ⟨xk, fun j ↦ ?_, hbad.mono fun k hk ↦ by
    simp only [xk, dite_eq_left hk]; exact hk.choose_spec⟩
  rw [eval_of_isUltraLift (hP j) xk, ← Filter.Product.coe_zero, Filter.Product.coe_eq]
  exact hbad.mono fun k hk ↦ by simp only [xk, dite_eq_left hk]; exact hk.choose_spec.1 j

private lemma eventually_eval_eq_zero_of_mem_vanishingIdeal {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, Field (F k)] {n r : ℕ}
    {P : Fin r → MvPolynomial (Fin n) ((u : Filter ℕ).Product F)}
    {Pk : (k : ℕ) → Fin r → MvPolynomial (Fin n) (F k)}
    (hP : ∀ j, IsUltraLift u (P j) (fun k ↦ Pk k j))
    {g : MvPolynomial (Fin n) ((u : Filter ℕ).Product F)}
    {gk : (k : ℕ) → MvPolynomial (Fin n) (F k)} (hg : IsUltraLift u g gk)
    (hmem : g ∈ vanishingIdeal ((u : Filter ℕ).Product F)
      {x : Fin n → (u : Filter ℕ).Product F | ∀ j, eval x (P j) = 0}) :
    ∀ᶠ k in (u : Filter ℕ), ∀ x : Fin n → F k,
      (∀ j, eval x (Pk k j) = 0) → eval x (gk k) = 0 := by
  by_contra hnot
  obtain ⟨xk, hxK, hbad⟩ := ultra_choose_point hP (fun k x ↦ eval x (gk k) = 0) hnot
  have hg0 : eval (fun i ↦
      ((fun k ↦ xk k i : (k : ℕ) → F k) : (u : Filter ℕ).Product F)) g = 0 := by
    rw [← aeval_eq_eval]; exact (mem_vanishingIdeal_iff.mp hmem) _ hxK
  rw [eval_of_isUltraLift hg xk, ← Filter.Product.coe_zero, Filter.Product.coe_eq] at hg0
  obtain ⟨k, hkbad, hkg0⟩ := (hbad.and hg0).exists
  exact hkbad.2 hkg0

private lemma ultraproduct_empty_of_top {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, Field (F k)] [∀ k, Fintype (F k)] {n r : ℕ}
    {P : Fin r → MvPolynomial (Fin n) ((u : Filter ℕ).Product F)}
    {Pk : (k : ℕ) → Fin r → MvPolynomial (Fin n) (F k)}
    (hP : ∀ j, IsUltraLift u (P j) (fun k ↦ Pk k j))
    (htop : vanishingIdeal ((u : Filter ℕ).Product F)
      {x : Fin n → (u : Filter ℕ).Product F | ∀ j, eval x (P j) = 0} = ⊤) :
    ∀ᶠ k in (u : Filter ℕ), affineCommonZeroCard (F k) (Pk k) = 0 := by
  have h1ev := eventually_eval_eq_zero_of_mem_vanishingIdeal hP
    (g := (1 : MvPolynomial (Fin n) _)) (gk := fun _ ↦ (1 : MvPolynomial (Fin n) _))
    ⟨fun e ↦ by simp only [coeff_one]; split_ifs <;> rfl,
      Eventually.of_forall fun _ e he ↦ by
        simp only [mem_support_iff, coeff_one] at he ⊢; split_ifs at he ⊢ <;> simp_all⟩
    (by rw [htop]; trivial)
  filter_upwards [h1ev] with k hk
  rw [affineCommonZeroCard_eq_natCard, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨x, hx⟩ ↦ one_ne_zero (by have h1 := hk x hx; rw [map_one] at h1; exact h1)⟩

private lemma rpow_le_rpow_of_nat_lt {q d D : ℕ} (hq : 1 ≤ q) (h : d < D) :
    (q : ℝ) ^ d ≤ (q : ℝ) ^ ((D : ℝ) - 1 / 2) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) ?_
  have : (d : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast h
  linarith

private lemma rpow_sub_half_le_of_lt {q d D : ℕ} (hq : 1 ≤ q) (h : d < D) :
    (q : ℝ) ^ ((d : ℝ) - 1 / 2) ≤ (q : ℝ) ^ ((D : ℝ) - 1 / 2) := by
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) ?_
  have : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast h.le
  linarith

private def UltraLangWeilAt (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ k, Field (F k)]
    [∀ k, Fintype (F k)] (D : ℕ) : Prop :=
  ∀ (n r : ℕ) (P : Fin r → MvPolynomial (Fin n) ((u : Filter ℕ).Product F))
    (Pk : (k : ℕ) → Fin r → MvPolynomial (Fin n) (F k)),
    (∀ j, IsUltraLift u (P j) (fun k ↦ Pk k j)) →
    let J := vanishingIdeal ((u : Filter ℕ).Product F)
      {x : Fin n → (u : Filter ℕ).Product F | ∀ j, eval x (P j) = 0}
    J ≠ ⊤ → idealDim J = D →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ k in (u : Filter ℕ),
      |(affineCommonZeroCard (F k) (Pk k) : ℝ) -
        (topCount J : ℝ) * (Fintype.card (F k) : ℝ) ^ D| ≤
        E * (Fintype.card (F k) : ℝ) ^ ((D : ℝ) - 1 / 2)

private lemma ultraproduct_lower_dim_bound {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, Field (F k)] [∀ k, Fintype (F k)] {D n r : ℕ}
    (ih : ∀ d < D, UltraLangWeilAt u F d)
    (P : Fin r → MvPolynomial (Fin n) ((u : Filter ℕ).Product F))
    (Pk : (k : ℕ) → Fin r → MvPolynomial (Fin n) (F k))
    (hP : ∀ j, IsUltraLift u (P j) (fun k ↦ Pk k j))
    (hdim : vanishingIdeal ((u : Filter ℕ).Product F)
        {x : Fin n → (u : Filter ℕ).Product F | ∀ j, eval x (P j) = 0} = ⊤ ∨
      idealDim (vanishingIdeal ((u : Filter ℕ).Product F)
        {x : Fin n → (u : Filter ℕ).Product F | ∀ j, eval x (P j) = 0}) < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in (u : Filter ℕ),
      (affineCommonZeroCard (F k) (Pk k) : ℝ) ≤
        C * (Fintype.card (F k) : ℝ) ^ ((D : ℝ) - 1 / 2) := by
  set J := vanishingIdeal ((u : Filter ℕ).Product F)
    {x : Fin n → (u : Filter ℕ).Product F | ∀ j, eval x (P j) = 0}
  by_cases htop : J = ⊤
  · exact ⟨0, le_rfl, (ultraproduct_empty_of_top hP htop).mono fun k hk ↦ by simp [hk]⟩
  · have hlt : idealDim J < D := hdim.resolve_left htop
    obtain ⟨E, hEnn, hEev⟩ := ih (idealDim J) hlt n r P Pk hP htop rfl
    refine ⟨(topCount J : ℝ) + E, by positivity, hEev.mono fun k hk ↦ ?_⟩
    have h1 := (abs_le.mp hk).2
    have h2 := rpow_le_rpow_of_nat_lt (Fintype.card_pos (α := F k)) hlt
    have h3 := rpow_sub_half_le_of_lt (Fintype.card_pos (α := F k)) hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) (topCount J)]

private lemma eventually_rational_section {u : Ultrafilter ℕ} {F : ℕ → Type} [∀ k, Field (F k)]
    {n₁ n₂ r₁ r₂ : ℕ}
    {P₁ : Fin r₁ → MvPolynomial (Fin n₁) ((u : Filter ℕ).Product F)}
    {P₁k : (k : ℕ) → Fin r₁ → MvPolynomial (Fin n₁) (F k)}
    (hP₁ : ∀ j, IsUltraLift u (P₁ j) (fun k ↦ P₁k k j))
    {W : MvPolynomial (Fin n₁) ((u : Filter ℕ).Product F)}
    {Wk : (k : ℕ) → MvPolynomial (Fin n₁) (F k)} (hW : IsUltraLift u W Wk)
    {P₂ : Fin r₂ → MvPolynomial (Fin n₂) ((u : Filter ℕ).Product F)}
    {P₂k : (k : ℕ) → Fin r₂ → MvPolynomial (Fin n₂) (F k)}
    (hP₂ : ∀ j, IsUltraLift u (P₂ j) (fun k ↦ P₂k k j))
    {a : Fin n₂ → MvPolynomial (Fin n₁) ((u : Filter ℕ).Product F)}
    {ak : Fin n₂ → (k : ℕ) → MvPolynomial (Fin n₁) (F k)}
    (ha : ∀ i, IsUltraLift u (a i) (ak i))
    {b : MvPolynomial (Fin n₁) ((u : Filter ℕ).Product F)}
    {bk : (k : ℕ) → MvPolynomial (Fin n₁) (F k)} (hb : IsUltraLift u b bk)
    {c : Fin n₁ → MvPolynomial (Fin n₂) ((u : Filter ℕ).Product F)}
    {ck : Fin n₁ → (k : ℕ) → MvPolynomial (Fin n₂) (F k)}
    (hc : ∀ t, IsUltraLift u (c t) (ck t))
    {d : MvPolynomial (Fin n₂) ((u : Filter ℕ).Product F)}
    {dk : (k : ℕ) → MvPolynomial (Fin n₂) (F k)} (hd : IsUltraLift u d dk)
    (hK : ∀ x : Fin n₁ → (u : Filter ℕ).Product F, (∀ j, eval x (P₁ j) = 0) → eval x W ≠ 0 →
      let y : Fin n₂ → (u : Filter ℕ).Product F := fun i ↦ eval x (a i) / eval x b
      (∀ j, eval y (P₂ j) = 0) ∧ eval x b ≠ 0 ∧ eval y d ≠ 0 ∧
      ∀ t, eval y (c t) / eval y d = x t) :
    ∀ᶠ k in (u : Filter ℕ), ∀ x : Fin n₁ → F k, (∀ j, eval x (P₁k k j) = 0) → eval x (Wk k) ≠ 0 →
      let y : Fin n₂ → F k := fun i ↦ eval x (ak i k) / eval x (bk k)
      (∀ j, eval y (P₂k k j) = 0) ∧ ∀ t, eval y (ck t k) / eval y (dk k) = x t := by
  let K := (u : Filter ℕ).Product F
  by_contra hnot
  obtain ⟨xk, hxP₁, hbad⟩ := ultra_choose_point hP₁ (fun k x ↦ eval x (Wk k) ≠ 0 →
    let y : Fin n₂ → F k := fun i ↦ eval x (ak i k) / eval x (bk k)
    (∀ j, eval y (P₂k k j) = 0) ∧ ∀ t, eval y (ck t k) / eval y (dk k) = x t) hnot
  let xK : Fin n₁ → K := fun t ↦ ((fun k ↦ xk k t : (k : ℕ) → F k) : K)
  have hbad' : ∀ᶠ k in (u : Filter ℕ), eval (xk k) (Wk k) ≠ 0 ∧
      let y : Fin n₂ → F k := fun i ↦ eval (xk k) (ak i k) / eval (xk k) (bk k)
      ¬ ((∀ j, eval y (P₂k k j) = 0) ∧ ∀ t, eval y (ck t k) / eval y (dk k) = xk k t) :=
    hbad.mono fun k hk ↦ by push Not at hk; exact hk.2
  have hxW : eval xK W ≠ 0 := fun h0 ↦ by
    rw [eval_of_isUltraLift hW xk, ← Filter.Product.coe_zero, Filter.Product.coe_eq] at h0
    obtain ⟨k, hk, hW0⟩ := (hbad'.and h0).exists; exact hk.1 hW0
  obtain ⟨hyP₂, hxb, hyd, hinv⟩ := hK xK hxP₁ hxW
  let yk : (k : ℕ) → Fin n₂ → F k := fun k i ↦ eval (xk k) (ak i k) / eval (xk k) (bk k)
  have hxb_coe : (((fun k ↦ eval (xk k) (bk k) : (k : ℕ) → F k) : K)) ≠ 0 := by
    rwa [← eval_of_isUltraLift hb xk]
  have hyK_eq : (fun i ↦ eval xK (a i) / eval xK b) =
      fun i ↦ ((fun k ↦ yk k i : (k : ℕ) → F k) : K) := funext fun i ↦ by
    rw [eval_of_isUltraLift (ha i) xk, eval_of_isUltraLift hb xk]
    exact coe_div_of_ne_zero _ _ hxb_coe
  have hyd_coe : (((fun k ↦ eval (yk k) (dk k) : (k : ℕ) → F k) : K)) ≠ 0 := by
    rwa [← eval_of_isUltraLift hd yk, ← hyK_eq]
  have h1 : ∀ᶠ k in (u : Filter ℕ), ∀ j, eval (yk k) (P₂k k j) = 0 :=
    ((Finset.eventually_all Finset.univ).mpr fun j _ ↦ Filter.Product.coe_eq.mp <| by
      rw [← eval_of_isUltraLift (hP₂ j) yk, ← hyK_eq, hyP₂ j]; rfl).mono fun k hk j ↦
      hk j (Finset.mem_univ j)
  have h2 : ∀ᶠ k in (u : Filter ℕ), ∀ t, eval (yk k) (ck t k) / eval (yk k) (dk k) = xk k t :=
    ((Finset.eventually_all Finset.univ).mpr fun t _ ↦ Filter.Product.coe_eq.mp <| by
      rw [← coe_div_of_ne_zero _ _ hyd_coe, ← eval_of_isUltraLift (hc t) yk,
        ← eval_of_isUltraLift hd yk, ← hyK_eq]; exact hinv t).mono fun k hk t ↦
      hk t (Finset.mem_univ t)
  obtain ⟨k, hkbad, hk1, hk2⟩ := (hbad'.and (h1.and h2)).exists
  exact hkbad.2 ⟨hk1, hk2⟩

private lemma ultraproduct_langWeil_of_isPrime {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, Field (F k)] [∀ k, Fintype (F k)] {D n r : ℕ}
    (ih : ∀ d < D, UltraLangWeilAt u F d)
    {P : Fin r → MvPolynomial (Fin n) ((u : Filter ℕ).Product F)}
    {Pk : (k : ℕ) → Fin r → MvPolynomial (Fin n) (F k)}
    (hP : ∀ j, IsUltraLift u (P j) (fun k ↦ Pk k j))
    (𝔭 : Ideal (MvPolynomial (Fin n) ((u : Filter ℕ).Product F))) [𝔭.IsPrime]
    (hJeq : vanishingIdeal ((u : Filter ℕ).Product F)
      {x : Fin n → (u : Filter ℕ).Product F | ∀ j, eval x (P j) = 0} = 𝔭)
    (hle : primeDim 𝔭 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ k in (u : Filter ℕ),
      |(affineCommonZeroCard (F k) (Pk k) : ℝ) - (Fintype.card (F k) : ℝ) ^ primeDim 𝔭| ≤
        E * (Fintype.card (F k) : ℝ) ^ ((primeDim 𝔭 : ℝ) - 1 / 2) := by
  classical
  let K := (u : Filter ℕ).Product F
  have : PerfectField K := UltraMvPoly.perfectField_of_finite
  set s := primeDim 𝔭
  have ih_s : ∀ d < s, UltraLangWeilAt u F d := fun d hd ↦ ih d (hd.trans_le hle)
  obtain ⟨H, a, b, W_H, cFin, dP, W, hH_abs, hH_prime, hdim_H, hWH_not, hW_not, hfwd, hrev⟩ :=
    exists_twoSided_birational_model P hJeq
  obtain ⟨Hk, hH_lift, hH_s, hH_d⟩ := isUltraLift_of_exists_lift (u := u) H
  choose ak ha_lift _ _ using fun i : Fin n ↦ isUltraLift_of_exists_lift (u := u) (a i)
  obtain ⟨bk, hb_lift, _, _⟩ := isUltraLift_of_exists_lift (u := u) b
  obtain ⟨WHk, hWH_lift, _, _⟩ := isUltraLift_of_exists_lift (u := u) W_H
  choose cFink hc_lift _ _ using fun t : Fin (s + 1) ↦ isUltraLift_of_exists_lift (u := u) (cFin t)
  obtain ⟨dk, hd_lift, _, _⟩ := isUltraLift_of_exists_lift (u := u) dP
  obtain ⟨Wk, hW_lift, _, _⟩ := isUltraLift_of_exists_lift (u := u) W
  have hHk_abs := UltraMvPoly.eventually_isAbsolutelyIrreducible_of_lift hH_abs Hk hH_lift.1 hH_s
  have hfwd_ev := eventually_rational_section (P₁ := ![H]) (P₁k := fun k ↦ ![Hk k])
    (fun j ↦ by fin_cases j; exact hH_lift) hWH_lift hP ha_lift hb_lift hc_lift hd_lift
    (fun v hvH hvW ↦ hfwd v (by simpa using hvH 0) hvW)
  have hrev_ev := eventually_rational_section hP hW_lift (P₂ := ![H]) (P₂k := fun k ↦ ![Hk k])
    (fun j ↦ by fin_cases j; exact hH_lift) hc_lift hd_lift ha_lift hb_lift
    (fun x hxP hxW ↦ by
      obtain ⟨hxd, hvH, hvb, hinv⟩ := hrev x hxP hxW
      exact ⟨fun j ↦ by fin_cases j; simpa using hvH, hxd, hvb, hinv⟩)
  obtain ⟨C_fwd, hCfwd_nn, hCfwd_ev⟩ := ultraproduct_lower_dim_bound ih_s ![H, W_H]
    (fun k ↦ ![Hk k, WHk k]) (fun j ↦ by fin_cases j <;> first | exact hH_lift | exact hWH_lift) (by
      set JH := vanishingIdeal K {v : Fin (s + 1) → K | ∀ j : Fin 2, eval v (![H, W_H] j) = 0}
      by_cases htop : JH = ⊤
      · exact Or.inl htop
      · refine Or.inr ((idealDim_lt_primeDim_of_lt ?_ htop).trans_le hdim_H)
        have hleH : Ideal.span {H} ≤ JH := (Ideal.span_singleton_le_iff_mem _).mpr <|
          mem_vanishingIdeal_iff.mpr fun v hv ↦ by rw [aeval_eq_eval]; exact hv 0
        exact lt_of_le_of_ne hleH fun hEq ↦ hWH_not (hEq ▸ mem_vanishingIdeal_iff.mpr fun v hv ↦ by
          rw [aeval_eq_eval]; exact hv 1))
  let WP : Fin (r + 1) → MvPolynomial (Fin n) K := Fin.cons W P
  obtain ⟨C_rev, hCrev_nn, hCrev_ev⟩ := ultraproduct_lower_dim_bound ih_s WP
    (fun k ↦ Fin.cons (Wk k) (Pk k)) (fun j ↦ Fin.cases hW_lift hP j) (by
      set J' := vanishingIdeal K {x : Fin n → K | ∀ j, eval x (WP j) = 0}
      by_cases htop : J' = ⊤
      · exact Or.inl htop
      · exact Or.inr (idealDim_lt_primeDim_of_lt
          (lt_of_le_of_ne (hJeq ▸ vanishingIdeal_anti_mono fun x hx j ↦ hx (Fin.succ j))
            fun hEq ↦ hW_not (hEq ▸ mem_vanishingIdeal_iff.mpr fun x hx ↦ by
              rw [aeval_eq_eval]; exact hx 0)) htop))
  set δ := H.totalDegree
  set Ccm : ℝ := (δ : ℝ) ^ 2 + 5 * (δ : ℝ) ^ ((13 : ℝ) / 3)
  refine ⟨Ccm + C_fwd + C_rev, by positivity, ?_⟩
  filter_upwards [hHk_abs, hfwd_ev, hrev_ev, hCfwd_ev, hCrev_ev] with
    k hkab hkfwd hkrev hkCfwd hkCrev
  have hH_card : affineCommonZeroCard (F k) (![Hk k]) = affineHypersurfaceCard (F k) (Hk k) := by
    rw [affineCommonZeroCard_eq_natCard, affineHypersurfaceCard_eq_natCard]
    exact Nat.card_congr
      { toFun := fun v ↦ ⟨v.1, v.2 0⟩
        invFun := fun v ↦ ⟨v.1, fun j ↦ by fin_cases j; exact v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hlo : affineHypersurfaceCard (F k) (Hk k) ≤ affineCommonZeroCard (F k) (Pk k) +
      affineCommonZeroCard (F k) (![Hk k, WHk k]) := by
    rw [← hH_card, affineCommonZeroCard_eq_natCard (P := ![Hk k, WHk k])]
    refine (card_le_add_bad_of_section ![Hk k] (WHk k) (Pk k) (fun i ↦ ak i k) (bk k)
      (fun t ↦ cFink t k) (dk k) hkfwd).trans (Nat.add_le_add_left (le_of_eq (Nat.card_congr
        { toFun := fun v ↦ ⟨v.1, fun j ↦ by fin_cases j <;> first | exact v.2.1 0 | exact v.2.2⟩
          invFun := fun v ↦ ⟨v.1, fun j ↦ by fin_cases j; exact v.2 0, v.2 1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })) _)
  have hhi : affineCommonZeroCard (F k) (Pk k) ≤ affineHypersurfaceCard (F k) (Hk k) +
      affineCommonZeroCard (F k) (Fin.cons (Wk k) (Pk k)) := by
    rw [← hH_card, affineCommonZeroCard_eq_natCard (P := Fin.cons (Wk k) (Pk k))]
    refine (card_le_add_bad_of_section (Pk k) (Wk k) ![Hk k] (fun t ↦ cFink t k) (dk k)
      (fun i ↦ ak i k) (bk k) hkrev).trans (Nat.add_le_add_left (le_of_eq (Nat.card_congr
        { toFun := fun x ↦ ⟨x.1, Fin.cases x.2.2 x.2.1⟩
          invFun := fun x ↦ ⟨x.1, fun j ↦ x.2 (Fin.succ j), x.2 0⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })) _)
  have hcm := abs_affineHypersurfaceCard_sub_pow_le_mul_rpow (F := F k) (σ := Fin (s + 1)) hkab
  rw [Fintype.card_fin, show s + 1 - 1 = s from rfl,
    show (((s + 1 : ℕ) : ℝ) - 3 / 2) = (s : ℝ) - 1 / 2 by push_cast; ring] at hcm
  have hCcm_le : (((Hk k).totalDegree : ℝ) - 1) * (((Hk k).totalDegree : ℝ) - 2) +
      5 * ((Hk k).totalDegree : ℝ) ^ ((13 : ℝ) / 3) ≤ Ccm := by
    have h1 : (1 : ℝ) ≤ ((Hk k).totalDegree : ℝ) := by exact_mod_cast hkab.totalDegree_pos
    have hleδ : ((Hk k).totalDegree : ℝ) ≤ (δ : ℝ) := Nat.cast_le.mpr (hH_d k)
    exact add_le_add (by nlinarith) (by gcongr)
  have hcm_bound := hcm.trans (mul_le_mul_of_nonneg_right hCcm_le (by positivity))
  have hloR : (affineHypersurfaceCard (F k) (Hk k) : ℝ) ≤
      (affineCommonZeroCard (F k) (Pk k) : ℝ) +
        (affineCommonZeroCard (F k) (![Hk k, WHk k]) : ℝ) := by exact_mod_cast hlo
  have hhiR : (affineCommonZeroCard (F k) (Pk k) : ℝ) ≤
      (affineHypersurfaceCard (F k) (Hk k) : ℝ) +
        (affineCommonZeroCard (F k) (Fin.cons (Wk k) (Pk k)) : ℝ) := by exact_mod_cast hhi
  rw [abs_le] at hcm_bound ⊢
  constructor <;> nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (F k)))
    ((s : ℝ) - 1 / 2)]

private lemma bonferroni_langWeil_bound {α β : Type*} [Fintype α] [DecidableEq β]
    {q D : ℕ} (hq : 1 ≤ q) (Z : Finset β) (A : α → Finset β) (dim : α → ℕ)
    (Ep : α → ℝ) (Epair : α → α → ℝ) (hEp_nn : ∀ i, 0 ≤ Ep i) (hEpair_nn : ∀ i j, 0 ≤ Epair i j)
    (hdim : ∀ i, dim i ≤ D) (hZ_union : Z = Finset.univ.biUnion A)
    (hEp : ∀ i, |((A i).card : ℝ) - (q : ℝ) ^ dim i| ≤ Ep i * (q : ℝ) ^ ((dim i : ℝ) - 1 / 2))
    (hEpair : ∀ i j, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ Epair i j * (q : ℝ) ^ ((D : ℝ) - 1 / 2)) :
    |(Z.card : ℝ) - ((Finset.univ.filter fun i ↦ dim i = D).card : ℝ) * (q : ℝ) ^ D| ≤
      ((∑ i, (1 + Ep i)) + ∑ i, ∑ j, Epair i j) * (q : ℝ) ^ ((D : ℝ) - 1 / 2) := by
  classical
  have hqr_nn : (0 : ℝ) ≤ (q : ℝ) ^ ((D : ℝ) - 1 / 2) := by positivity
  have hZ_le : (Z.card : ℝ) ≤ ∑ i, ((A i).card : ℝ) := by
    exact_mod_cast (hZ_union ▸ Finset.card_biUnion_le (s := Finset.univ) (t := A))
  have hZ_ge : (∑ i, ((A i).card : ℝ)) -
      (∑ i, ∑ j, Epair i j) * (q : ℝ) ^ ((D : ℝ) - 1 / 2) ≤ (Z.card : ℝ) := by
    have hnatR : (∑ i, ((A i).card : ℝ)) ≤
        (Z.card : ℝ) + ∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℝ) := by
      simpa [← hZ_union] using (Nat.cast_le (α := ℝ)).mpr
        (sum_card_le_card_biUnion_add_pairs (Finset.univ : Finset α) A)
    have hpairs : (∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℝ)) ≤
        (∑ i, ∑ j, Epair i j) * (q : ℝ) ^ ((D : ℝ) - 1 / 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun j hj ↦ hEpair i j (Finset.mem_erase.mp hj).1.symm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun j _ _ ↦ mul_nonneg (hEpair_nn i j) hqr_nn)
    linarith
  have htop_eq : ((Finset.univ.filter fun i ↦ dim i = D).card : ℝ) * (q : ℝ) ^ D =
      ∑ i, if dim i = D then (q : ℝ) ^ D else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsum_abs : |(∑ i, ((A i).card : ℝ)) -
      ((Finset.univ.filter fun i ↦ dim i = D).card : ℝ) * (q : ℝ) ^ D| ≤
      (∑ i, (1 + Ep i)) * (q : ℝ) ^ ((D : ℝ) - 1 / 2) := by
    rw [htop_eq, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hEq : dim i = D
    · rw [ite_eq_left hEq, ← hEq]
      exact (hEp i).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [ite_eq_right hEq, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      have hltD : dim i < D := lt_of_le_of_ne (hdim i) hEq
      have h1 := (abs_le.mp (hEp i)).2
      have h2 := rpow_le_rpow_of_nat_lt hq hltD
      have h3 := rpow_sub_half_le_of_lt hq hltD
      nlinarith [hEp_nn i]
  have hpair_nn : 0 ≤ (∑ i, ∑ j, Epair i j) * (q : ℝ) ^ ((D : ℝ) - 1 / 2) :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hEpair_nn i j) hqr_nn
  rw [abs_le] at hsum_abs ⊢; rw [add_mul]; constructor <;> linarith

private lemma ultraproduct_langWeil {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, Field (F k)] [∀ k, Fintype (F k)] (D : ℕ) : UltraLangWeilAt u F D := by
  classical
  let K := (u : Filter ℕ).Product F
  refine Nat.strong_induction_on D fun D ih n r P Pk hP hJne hDim ↦ ?_
  set J := vanishingIdeal K {x : Fin n → K | ∀ j, eval x (P j) = 0}
  set Mfin := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).toFinset
  choose sG G Gk hGspan hGlift using show ∀ 𝔭 : Ideal (MvPolynomial (Fin n) K), ∃ (s : ℕ)
      (G : Fin s → MvPolynomial (Fin n) K) (Gk : (k : ℕ) → Fin s → MvPolynomial (Fin n) (F k)),
      Ideal.span (Set.range G) = 𝔭 ∧ ∀ j, IsUltraLift u (G j) (fun k ↦ Gk k j) from fun 𝔭 ↦ by
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔭
    let eS := S.equivFin
    let G : Fin S.card → MvPolynomial (Fin n) K := fun j ↦ (eS.symm j).1
    choose Gk hGk _ _ using fun j : Fin S.card ↦ isUltraLift_of_exists_lift (u := u) (G j)
    refine ⟨S.card, G, fun k j ↦ Gk j k, ?_, hGk⟩
    rw [show Set.range G = (S : Set (MvPolynomial (Fin n) K)) by
      ext f; simp only [Set.mem_range, G, Finset.mem_coe]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eS.symm j).2, fun hf ↦ ⟨eS ⟨f, hf⟩, by simp⟩⟩]
    exact hS
  have hvan_p : ∀ 𝔭 ∈ Mfin,
      vanishingIdeal K {x : Fin n → K | ∀ j, eval x (G 𝔭 j) = 0} = 𝔭 := fun 𝔭 h𝔭 ↦ by
    have hZ_eq : {x : Fin n → K | ∀ j, eval x (G 𝔭 j) = 0} = zeroLocus K 𝔭 := by
      have hsp : Ideal.span (Set.range (G 𝔭)) = 𝔭 := hGspan 𝔭
      ext x; rw [Set.mem_ofPred_eq, mem_zeroLocus_iff]
      refine ⟨fun hx f hf ↦ ?_, fun hx j ↦ ?_⟩
      · rw [← hsp] at hf; rw [aeval_eq_eval]
        exact Submodule.span_induction (p := fun f _ ↦ eval x f = 0)
          (by rintro _ ⟨j, rfl⟩; exact hx j) (by simp)
          (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ hb ↦ by simp [hb]) hf
      · rw [← aeval_eq_eval]
        exact hx (G 𝔭 j) (le_of_eq hsp (Ideal.subset_span ⟨j, rfl⟩))
    rw [hZ_eq]
    exact le_antisymm ((vanishingIdeal_anti_mono Set.inter_subset_right).trans_eq
      (vanishingIdeal_inter_minimalPrime_eq ((Set.Finite.mem_toFinset _).mp h𝔭)))
      (fun f hf ↦ mem_vanishingIdeal_iff.mpr fun x hx ↦ (mem_zeroLocus_iff.mp hx) f hf)
  have hsub_ev : ∀ᶠ k in (u : Filter ℕ), ∀ 𝔭 ∈ Mfin, ∀ x : Fin n → F k,
      (∀ j, eval x (Gk 𝔭 k j) = 0) → ∀ j, eval x (Pk k j) = 0 :=
    ((Finset.eventually_all Mfin).mpr fun 𝔭 h𝔭 ↦
      (Finset.eventually_all Finset.univ).mpr fun j _ ↦
        eventually_eval_eq_zero_of_mem_vanishingIdeal (hGlift 𝔭) (hP j) (by
          rw [hvan_p 𝔭 h𝔭]
          exact ((Set.Finite.mem_toFinset _).mp h𝔭).1.2
            (mem_vanishingIdeal_iff.mpr fun x hx ↦ by rw [aeval_eq_eval]; exact hx j))).mono
      fun k hk 𝔭 h𝔭 x hx j ↦ hk 𝔭 h𝔭 j (Finset.mem_univ j) x hx
  have hcov_ev : ∀ᶠ k in (u : Filter ℕ), ∀ x : Fin n → F k,
      (∀ j, eval x (Pk k j) = 0) → ∃ 𝔭 ∈ Mfin, ∀ j, eval x (Gk 𝔭 k j) = 0 := by
    by_contra hnot
    obtain ⟨xk, hxK_Z, hbad⟩ := ultra_choose_point hP
      (fun k x ↦ ∃ 𝔭 ∈ Mfin, ∀ j, eval x (Gk 𝔭 k j) = 0) hnot
    let xK : Fin n → K := fun i ↦ ((fun k ↦ xk k i : (k : ℕ) → F k) : K)
    have hle_pt : J ≤ vanishingIdeal K {xK} :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr (show xK ∈ {x : Fin n → K | ∀ j,
        eval x (P j) = 0} from hxK_Z))
    obtain ⟨𝔭, h𝔭min, h𝔭le⟩ := Ideal.exists_minimalPrimes_le hle_pt
    have hall0 : ∀ᶠ k in (u : Filter ℕ), ∀ j, eval (xk k) (Gk 𝔭 k j) = 0 :=
      ((Finset.eventually_all Finset.univ).mpr fun j : Fin (sG 𝔭) ↦ fun _ ↦
        Filter.Product.coe_eq.mp ((eval_of_isUltraLift (hGlift 𝔭 j) xk).symm.trans
          ((show eval xK (G 𝔭 j) = 0 by
            have hsp : Ideal.span (Set.range (G 𝔭)) = 𝔭 := hGspan 𝔭
            rw [← aeval_eq_eval]; exact (mem_vanishingIdeal_singleton_iff xK (G 𝔭 j)).mp
              (h𝔭le (le_of_eq hsp (Ideal.subset_span ⟨j, rfl⟩)))).trans
            Filter.Product.coe_zero.symm))).mono fun k hk j ↦ hk j (Finset.mem_univ j)
    obtain ⟨k, hkbad, hk0⟩ := (hbad.and hall0).exists
    exact hkbad.2 ⟨𝔭, (Set.Finite.mem_toFinset _).mpr h𝔭min, hk0⟩
  choose Ep hEp_nn hEp_ev using fun 𝔭 : Mfin ↦ by
    have : 𝔭.1.IsPrime := ((Set.Finite.mem_toFinset _).mp 𝔭.2).1.1
    exact ultraproduct_langWeil_of_isPrime ih (hGlift 𝔭.1) 𝔭.1 (hvan_p 𝔭.1 𝔭.2)
      (hDim ▸ Finset.le_sup (f := primeDim) 𝔭.2)
  choose Epair hEpair_nn hEpair_ev using show ∀ 𝔭 𝔮 : Mfin,
      ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ k in (u : Filter ℕ), 𝔭 ≠ 𝔮 →
        (affineCommonZeroCard (F k) (Fin.append (Gk 𝔭.1 k) (Gk 𝔮.1 k)) : ℝ) ≤
          E * (Fintype.card (F k) : ℝ) ^ ((D : ℝ) - 1 / 2) from fun 𝔭 𝔮 ↦ by
    by_cases hne : 𝔭 ≠ 𝔮
    · obtain ⟨E, hEnn, hEev⟩ := ultraproduct_lower_dim_bound ih (Fin.append (G 𝔭.1) (G 𝔮.1))
        (fun k ↦ Fin.append (Gk 𝔭.1 k) (Gk 𝔮.1 k))
        (fun j ↦ Fin.addCases (fun a ↦ by simpa using hGlift 𝔭.1 a)
          (fun b ↦ by simpa using hGlift 𝔮.1 b) j) (by
          set Jpq :=
            vanishingIdeal K {x : Fin n → K | ∀ j, eval x (Fin.append (G 𝔭.1) (G 𝔮.1) j) = 0}
          by_cases htop : Jpq = ⊤
          · exact Or.inl htop
          · have h𝔭min := (Set.Finite.mem_toFinset _).mp 𝔭.2
            have h𝔮min := (Set.Finite.mem_toFinset _).mp 𝔮.2
            have : 𝔭.1.IsPrime := h𝔭min.1.1
            have hple : 𝔭.1 ≤ Jpq := hvan_p 𝔭.1 𝔭.2 ▸ vanishingIdeal_anti_mono fun x hx a ↦ by
              simpa using hx (Fin.castAdd (sG 𝔮.1) a)
            have hqle : 𝔮.1 ≤ Jpq := hvan_p 𝔮.1 𝔮.2 ▸ vanishingIdeal_anti_mono fun x hx b ↦ by
              simpa using hx (Fin.natAdd (sG 𝔭.1) b)
            have hplt : 𝔭.1 < Jpq := lt_of_le_of_ne hple fun hEq ↦ by
              have hq_le_p : 𝔮.1 ≤ 𝔭.1 := hEq.symm ▸ hqle
              exact hne (Subtype.ext (le_antisymm (h𝔭min.2 h𝔮min.1 hq_le_p) hq_le_p))
            exact Or.inr ((idealDim_lt_primeDim_of_lt hplt htop).trans_le
              (hDim ▸ Finset.le_sup (f := primeDim) 𝔭.2)))
      exact ⟨E, hEnn, hEev.mono fun k hk _ ↦ hk⟩
    · exact ⟨0, le_rfl, Eventually.of_forall fun _ h ↦ absurd h hne⟩
  have hEpair_all := ((Finset.eventually_all Finset.univ).mpr fun 𝔭 _ ↦
    (Finset.eventually_all Finset.univ).mpr fun 𝔮 _ ↦ hEpair_ev 𝔭 𝔮).mono fun k hk 𝔭 𝔮 ↦
      hk 𝔭 (Finset.mem_univ 𝔭) 𝔮 (Finset.mem_univ 𝔮)
  have hEp_all := ((Finset.eventually_all Finset.univ).mpr fun 𝔭 _ ↦ hEp_ev 𝔭).mono fun k hk 𝔭 ↦
    hk 𝔭 (Finset.mem_univ 𝔭)
  refine ⟨(∑ 𝔭 : Mfin, (1 + Ep 𝔭)) + ∑ 𝔭 : Mfin, ∑ 𝔮 : Mfin, Epair 𝔭 𝔮,
    add_nonneg (Finset.sum_nonneg fun 𝔭 _ ↦ by linarith [hEp_nn 𝔭])
      (Finset.sum_nonneg fun 𝔭 _ ↦ Finset.sum_nonneg fun 𝔮 _ ↦ hEpair_nn 𝔭 𝔮), ?_⟩
  filter_upwards [hsub_ev, hcov_ev, hEp_all, hEpair_all] with k hksub hkcov hkEp hkEpair
  let A : Mfin → Finset (Fin n → F k) := fun 𝔭 ↦ affineCommonZeroFinset (F k) (Gk 𝔭.1 k)
  have hZ_union : affineCommonZeroFinset (F k) (Pk k) = Finset.univ.biUnion A := by
    ext x; simp only [mem_affineCommonZeroFinset_iff, Finset.mem_biUnion, Finset.mem_univ,
      true_and, A, Subtype.exists]
    exact ⟨fun hx ↦ let ⟨𝔭, h𝔭, h⟩ := hkcov x hx; ⟨𝔭, h𝔭, h⟩,
      fun ⟨𝔭, h𝔭, hx⟩ ↦ hksub 𝔭 h𝔭 x hx⟩
  have hcard_inter : ∀ 𝔭 𝔮 : Mfin,
      (A 𝔭 ∩ A 𝔮).card = affineCommonZeroCard (F k) (Fin.append (Gk 𝔭.1 k) (Gk 𝔮.1 k)) :=
    fun 𝔭 𝔮 ↦ by
    rw [show A 𝔭 ∩ A 𝔮 = affineCommonZeroFinset (F k) (Fin.append (Gk 𝔭.1 k) (Gk 𝔮.1 k)) by
      ext x; simp only [Finset.mem_inter, A, mem_affineCommonZeroFinset_iff]
      exact ⟨fun ⟨h1, h2⟩ j ↦ Fin.addCases (by simpa using h1) (by simpa using h2) j,
        fun h ↦ ⟨fun a ↦ by simpa using h (Fin.castAdd _ a),
          fun b ↦ by simpa using h (Fin.natAdd _ b)⟩⟩, card_affineCommonZeroFinset]
  have htop_card : (Finset.univ.filter fun 𝔭 : Mfin ↦ primeDim 𝔭.1 = D).card = topCount J := by
    rw [topCount, hDim]
    exact Finset.card_bij (fun (𝔭 : Mfin) _ ↦ 𝔭.1)
      (fun 𝔭 h𝔭 ↦ Finset.mem_filter.mpr ⟨𝔭.2, (Finset.mem_filter.mp h𝔭).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun 𝔭 h𝔭 ↦ ⟨⟨𝔭, (Finset.mem_filter.mp h𝔭).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h𝔭).2⟩, rfl⟩)
  have hbon := bonferroni_langWeil_bound (Fintype.card_pos (α := F k))
    (affineCommonZeroFinset (F k) (Pk k)) A (fun 𝔭 ↦ primeDim 𝔭.1) Ep Epair
    hEp_nn hEpair_nn (fun 𝔭 ↦ (Finset.le_sup (f := primeDim) 𝔭.2).trans_eq hDim) hZ_union
    (fun 𝔭 ↦ by rw [card_affineCommonZeroFinset]; exact hkEp 𝔭)
    (fun 𝔭 𝔮 hne ↦ by rw [hcard_inter]; exact hkEpair 𝔭 𝔮 hne)
  rwa [card_affineCommonZeroFinset, htop_card] at hbon

end UltraproductAsymptotics

/-! ### 5. Uniform multi-equation affine Lang--Weil discretization theorems -/

section MainTheorems

private lemma exists_affineCommonZeroCard_eq_zero_or_langWeil_type0 (n m d : ℕ) :
    ∃ (C_mult : ℕ) (E_err : ℝ), 1 ≤ C_mult ∧ 0 ≤ E_err ∧
      ∀ (F : Type) [Field F] [Fintype F] (P : Fin m → MvPolynomial (Fin n) F),
        (∀ j, (P j).totalDegree ≤ d) →
        affineCommonZeroCard F P = 0 ∨
          ∃ (c dim : ℕ), 1 ≤ c ∧ c ≤ C_mult ∧ dim ≤ n ∧
            |(affineCommonZeroCard F P : ℝ) - (c : ℝ) * (Fintype.card F : ℝ) ^ dim| ≤
              E_err * (Fintype.card F : ℝ) ^ ((dim : ℝ) - 1 / 2) := by
  by_contra! hfail
  choose F hField hFintype Pk hPdeg hZne hZfail using show ∀ k : ℕ, ∃ (Fk : Type)
      (_ : Field Fk) (_ : Fintype Fk) (Pk : Fin m → MvPolynomial (Fin n) Fk),
      (∀ j, (Pk j).totalDegree ≤ d) ∧ affineCommonZeroCard Fk Pk ≠ 0 ∧
      ∀ c dim : ℕ, 1 ≤ c → c ≤ k + 1 → dim ≤ n →
        ((k + 1 : ℕ) : ℝ) * (Fintype.card Fk : ℝ) ^ ((dim : ℝ) - 1 / 2) <
          |(affineCommonZeroCard Fk Pk : ℝ) - (c : ℝ) * (Fintype.card Fk : ℝ) ^ dim| from fun k ↦ by
    obtain ⟨Fk, _, _, Pk, hdeg, hne, hgt⟩ :=
      hfail (k + 1) ((k + 1 : ℕ) : ℝ) (Nat.succ_pos k) (Nat.cast_nonneg _)
    exact ⟨Fk, inferInstance, inferInstance, Pk, hdeg, hne, hgt⟩
  let : ∀ k, Field (F k) := hField; let : ∀ k, Fintype (F k) := hFintype
  let u : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hu_ge : ∀ N : ℕ, ∀ᶠ k in (u : Filter ℕ), N ≤ k := fun N ↦
    Ultrafilter.of_le cofinite
      (Filter.mem_cofinite.mpr ((Set.finite_lt_nat N).subset fun k hk ↦ by simpa using hk))
  let K := (u : Filter ℕ).Product F
  let P : Fin m → MvPolynomial (Fin n) K :=
    fun j ↦ UltraMvPoly.ofMvPoly (u := u) d (fun k ↦ Pk k j)
  have hP_lift : ∀ j : Fin m, IsUltraLift u (P j) (fun k ↦ Pk k j) := fun j ↦ by
    classical
    have hc := UltraMvPoly.coeff_ofMvPoly (u := u) (fun k ↦ Pk k j) (fun k ↦ hPdeg k j)
    refine ⟨hc, ?_⟩
    have h2 := (Finset.eventually_all
        ((boundedMonomials n d).filter fun e ↦ e ∉ (P j).support)).mpr fun e he ↦
      Filter.Product.coe_eq.mp ((hc e).symm.trans
        ((notMem_support_iff.mp (Finset.mem_filter.mp he).2).trans Filter.Product.coe_zero.symm))
    filter_upwards [h2] with k hk e he
    by_contra hnot
    exact mem_support_iff.mp he (hk e (Finset.mem_filter.mpr
      ⟨mem_boundedMonomials_of_sum_le ((le_totalDegree he).trans (hPdeg k j)), hnot⟩))
  let J := vanishingIdeal K {x : Fin n → K | ∀ j, eval x (P j) = 0}
  by_cases hJtop : J = ⊤
  · obtain ⟨k, hk0⟩ := (ultraproduct_empty_of_top hP_lift hJtop).exists; exact hZne k hk0
  · obtain ⟨E, hEnn, hEev⟩ := ultraproduct_langWeil (u := u) (F := F) (idealDim J) n m P Pk
      hP_lift hJtop rfl
    obtain ⟨N, hN⟩ := exists_nat_gt (max (topCount J : ℝ) E)
    obtain ⟨k, hkN, hkE⟩ := ((hu_ge N).and hEev).exists
    have hc_le : topCount J ≤ k + 1 := by
      have : topCount J < N := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hN
      omega
    have hE_le : E ≤ ((k + 1 : ℕ) : ℝ) := by
      have h1 : E < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have h2 : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + 1)
      linarith
    have hcontra := hZfail k (topCount J) (idealDim J) (one_le_topCount hJtop) hc_le (idealDim_le J)
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (F k)))
      ((idealDim J : ℝ) - 1 / 2)]

private def FinCarrierLW (n : ℕ) : Type := Fin n

private instance instFintypeFinCarrierLW (n : ℕ) : Fintype (FinCarrierLW n) :=
  inferInstanceAs (Fintype (Fin n))

private lemma langWeil_unified_of_branch {N q C n : ℕ} {E : ℝ} (hE0 : 0 ≤ E)
    (h : N = 0 ∨ ∃ (c dim : ℕ), 1 ≤ c ∧ c ≤ C ∧ dim ≤ n ∧
      |(N : ℝ) - (c : ℝ) * (q : ℝ) ^ dim| ≤ E * (q : ℝ) ^ ((dim : ℝ) - 1 / 2)) :
    ∃ (c dim : ℕ), c ≤ C ∧ dim ≤ n ∧ (c = 0 ↔ N = 0) ∧
      |(N : ℝ) - (c : ℝ) * (q : ℝ) ^ dim| ≤ E * (q : ℝ) ^ ((dim : ℝ) - 1 / 2) := by
  by_cases h0 : N = 0
  · refine ⟨0, 0, Nat.zero_le C, Nat.zero_le n, by simp [h0], ?_⟩
    simp only [h0, Nat.cast_zero, zero_mul, sub_self, abs_zero]; positivity
  · obtain ⟨c, dim, hc1, hcC, hdim, hbound⟩ := h.resolve_left h0
    exact ⟨c, dim, hcC, hdim, ⟨fun hc0 ↦ by omega, fun hN0 ↦ absurd hN0 h0⟩, hbound⟩

private lemma div_pow_sub_le_div_sqrt_of_abs_sub_le {q : ℕ} (hq : 0 < q) {N c dim : ℕ} {E : ℝ}
    (h : |(N : ℝ) - (c : ℝ) * (q : ℝ) ^ dim| ≤ E * (q : ℝ) ^ ((dim : ℝ) - 1 / 2)) :
    |(N : ℝ) / (q : ℝ) ^ dim - (c : ℝ)| ≤ E / Real.sqrt (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqdim_pos : (0 : ℝ) < (q : ℝ) ^ dim := pow_pos hq_pos dim
  have hrpow : (q : ℝ) ^ ((dim : ℝ) - 1 / 2) = (q : ℝ) ^ dim / Real.sqrt (q : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_neg hq_pos.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hrpow] at h
  rw [show (N : ℝ) / (q : ℝ) ^ dim - (c : ℝ) = ((N : ℝ) - (c : ℝ) * (q : ℝ) ^ dim) / (q : ℝ) ^ dim
    by field_simp [hqdim_pos.ne'], abs_div, abs_of_pos hqdim_pos, div_le_iff₀ hqdim_pos]
  calc |(N : ℝ) - (c : ℝ) * (q : ℝ) ^ dim|
    _ ≤ E * ((q : ℝ) ^ dim / Real.sqrt (q : ℝ)) := h
    _ = E / Real.sqrt (q : ℝ) * (q : ℝ) ^ dim := by ring

/-- **Uniform Multi-Equation Affine Lang--Weil Discretization** (nonempty-branch form for fixed
$(n, m, d)$ over any finite field $F$). -/
theorem exists_affineCommonZeroCard_eq_zero_or_langWeil_discretization (n m d : ℕ) :
    ∃ (C_mult : ℕ) (E_err : ℝ), 1 ≤ C_mult ∧ 0 ≤ E_err ∧
      ∀ (F : Type u) [Field F] [Fintype F] (P : Fin m → MvPolynomial (Fin n) F),
        (∀ j, (P j).totalDegree ≤ d) →
        affineCommonZeroCard F P = 0 ∨
          ∃ (c dim : ℕ), 1 ≤ c ∧ c ≤ C_mult ∧ dim ≤ n ∧
            |(affineCommonZeroCard F P : ℝ) - (c : ℝ) * (Fintype.card F : ℝ) ^ dim| ≤
              E_err * (Fintype.card F : ℝ) ^ ((dim : ℝ) - 1 / 2) := by
  obtain ⟨C, E, hC1, hE0, hCE⟩ := exists_affineCommonZeroCard_eq_zero_or_langWeil_type0 n m d
  refine ⟨C, E, hC1, hE0, fun F _ _ P hdeg ↦ ?_⟩
  let e : F ≃ FinCarrierLW (Fintype.card F) := Fintype.equivFin F
  let _ : Field (FinCarrierLW (Fintype.card F)) := e.symm.field
  let φ : F ≃+* FinCarrierLW (Fintype.card F) := e.symm.ringEquiv.symm
  have hres := hCE (FinCarrierLW (Fintype.card F)) (fun j ↦ (P j).map φ.toRingHom) fun j ↦
    (Finset.sup_le fun m₀ hm₀ ↦
      le_totalDegree (support_map_subset φ.toRingHom (P j) hm₀)).trans (hdeg j)
  rwa [affineCommonZeroCard_map_ringEquiv F φ P, ← Fintype.card_congr e] at hres

/-- **Uniform Multi-Equation Affine Lang--Weil Discretization** (unified $0 \le c \le C$ form with
$c = 0 \iff |Z_F(P)| = 0$). -/
theorem exists_affineCommonZeroCard_langWeil_discretization (n m d : ℕ) :
    ∃ (C_mult : ℕ) (E_err : ℝ), 1 ≤ C_mult ∧ 0 ≤ E_err ∧
      ∀ (F : Type u) [Field F] [Fintype F] (P : Fin m → MvPolynomial (Fin n) F),
        (∀ j, (P j).totalDegree ≤ d) →
        ∃ (c dim : ℕ), c ≤ C_mult ∧ dim ≤ n ∧
          (c = 0 ↔ affineCommonZeroCard F P = 0) ∧
          |(affineCommonZeroCard F P : ℝ) - (c : ℝ) * (Fintype.card F : ℝ) ^ dim| ≤
            E_err * (Fintype.card F : ℝ) ^ ((dim : ℝ) - 1 / 2) := by
  obtain ⟨C, E, hC1, hE0, hCE⟩ :=
    exists_affineCommonZeroCard_eq_zero_or_langWeil_discretization.{u} n m d
  exact ⟨C, E, hC1, hE0, fun F _ _ P hdeg ↦ langWeil_unified_of_branch hE0 (hCE F P hdeg)⟩

/-- **Uniform Multi-Equation Affine Lang--Weil Discretization** (normalized
$\bigl||Z_F(P)| / |F|^{\dim} - c\bigr| \le E_{\mathrm{err}} / \sqrt{|F|}$ form). -/
theorem exists_affineCommonZeroCard_div_pow_sub_le_div_sqrt (n m d : ℕ) :
    ∃ (C_mult : ℕ) (E_err : ℝ), 1 ≤ C_mult ∧ 0 ≤ E_err ∧
      ∀ (F : Type u) [Field F] [Fintype F] (P : Fin m → MvPolynomial (Fin n) F),
        (∀ j, (P j).totalDegree ≤ d) →
        ∃ (c dim : ℕ), c ≤ C_mult ∧ dim ≤ n ∧
          (c = 0 ↔ affineCommonZeroCard F P = 0) ∧
          |(affineCommonZeroCard F P : ℝ) / (Fintype.card F : ℝ) ^ dim - (c : ℝ)| ≤
            E_err / Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨C, E, hC1, hE0, hCE⟩ := exists_affineCommonZeroCard_langWeil_discretization.{u} n m d
  refine ⟨C, E, hC1, hE0, fun F _ _ P hdeg ↦ ?_⟩
  obtain ⟨c, dim, hcC, hdim, hiff, hbound⟩ := hCE F P hdeg
  exact ⟨c, dim, hcC, hdim, hiff, div_pow_sub_le_div_sqrt_of_abs_sub_le Fintype.card_pos hbound⟩

private lemma affineCommonZeroCard_reindex {F : Type*} [CommSemiring F] [Fintype F]
    {σ τ ι κ : Type*} [Fintype σ] [Fintype τ] (eσ : σ ≃ τ) (eι : ι ≃ κ)
    (P : ι → MvPolynomial σ F) :
    affineCommonZeroCard F (fun j : κ ↦ rename eσ (P (eι.symm j))) =
      affineCommonZeroCard F P := by
  rw [affineCommonZeroCard_eq_natCard, affineCommonZeroCard_eq_natCard]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.1 ∘ eσ, fun j ↦ by
        have h := x.2 (eι j); simp only [Equiv.symm_apply_apply, eval_rename] at h; exact h⟩
      invFun := fun x ↦ ⟨x.1 ∘ eσ.symm, fun j ↦ by
        rw [eval_rename, show (x.1 ∘ eσ.symm) ∘ eσ = x.1 by ext i; simp]; exact x.2 (eι.symm j)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }

/-- **Uniform Bounded-Complexity Affine Lang--Weil Discretization** (nonempty-branch form on
arbitrary finite variable and equation index types with $|\sigma|, |\iota|, \deg(P_j) \le M$). -/
theorem exists_affineCommonZeroCard_eq_zero_or_langWeil_of_complexity_le (M : ℕ) :
    ∃ (C_mult : ℕ) (E_err : ℝ), 1 ≤ C_mult ∧ 0 ≤ E_err ∧
      ∀ (F : Type u) [Field F] [Fintype F] {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
        (P : ι → MvPolynomial σ F),
        Fintype.card σ ≤ M → Fintype.card ι ≤ M → (∀ j, (P j).totalDegree ≤ M) →
        affineCommonZeroCard F P = 0 ∨
          ∃ (c dim : ℕ), 1 ≤ c ∧ c ≤ C_mult ∧ dim ≤ Fintype.card σ ∧
            |(affineCommonZeroCard F P : ℝ) - (c : ℝ) * (Fintype.card F : ℝ) ^ dim| ≤
              E_err * (Fintype.card F : ℝ) ^ ((dim : ℝ) - 1 / 2) := by
  classical
  choose Cfn Efn hCfn hEfn hSpec using fun p : Fin (M + 1) × Fin (M + 1) ↦
    exists_affineCommonZeroCard_eq_zero_or_langWeil_discretization.{u} p.1.1 p.2.1 M
  refine ⟨max 1 (Finset.univ.sup Cfn), ∑ p, Efn p, le_max_left _ _,
    Finset.sum_nonneg fun p _ ↦ hEfn p, fun F _ _ σ ι _ _ P hσ hι hdeg ↦ ?_⟩
  let p : Fin (M + 1) × Fin (M + 1) :=
    (⟨Fintype.card σ, Nat.lt_succ_of_le hσ⟩, ⟨Fintype.card ι, Nat.lt_succ_of_le hι⟩)
  let eσ := Fintype.equivFin σ; let eι := Fintype.equivFin ι
  have hcard := affineCommonZeroCard_reindex eσ eι P
  rcases hSpec p F (fun j ↦ rename eσ (P (eι.symm j))) fun j ↦ by
      rw [show (rename eσ (P (eι.symm j))).totalDegree = (P (eι.symm j)).totalDegree from
        totalDegree_renameEquiv eσ _]; exact hdeg (eι.symm j) with
    h0 | ⟨c, dim, hc1, hcC, hdim, hbound⟩
  · exact Or.inl (hcard ▸ h0)
  · refine Or.inr ⟨c, dim, hc1,
      hcC.trans ((Finset.le_sup (f := Cfn) (Finset.mem_univ p)).trans (le_max_right _ _)), hdim, ?_⟩
    rw [← hcard]
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun q _ ↦ hEfn q) (Finset.mem_univ p)) (by positivity))

/-- **Uniform Bounded-Complexity Affine Lang--Weil Discretization** (unified $0 \le c \le C$ form
with $c = 0 \iff |Z_F(P)| = 0$ on arbitrary finite index types). -/
theorem exists_affineCommonZeroCard_langWeil_of_complexity_le (M : ℕ) :
    ∃ (C_mult : ℕ) (E_err : ℝ), 1 ≤ C_mult ∧ 0 ≤ E_err ∧
      ∀ (F : Type u) [Field F] [Fintype F] {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
        (P : ι → MvPolynomial σ F),
        Fintype.card σ ≤ M → Fintype.card ι ≤ M → (∀ j, (P j).totalDegree ≤ M) →
        ∃ (c dim : ℕ), c ≤ C_mult ∧ dim ≤ Fintype.card σ ∧
          (c = 0 ↔ affineCommonZeroCard F P = 0) ∧
          |(affineCommonZeroCard F P : ℝ) - (c : ℝ) * (Fintype.card F : ℝ) ^ dim| ≤
            E_err * (Fintype.card F : ℝ) ^ ((dim : ℝ) - 1 / 2) := by
  obtain ⟨C, E, hC1, hE0, hCE⟩ :=
    exists_affineCommonZeroCard_eq_zero_or_langWeil_of_complexity_le.{u, v, w} M
  exact ⟨C, E, hC1, hE0, fun F _ _ _ _ _ _ P hσ hι hdeg ↦
    langWeil_unified_of_branch hE0 (hCE F P hσ hι hdeg)⟩

/-- **Uniform Bounded-Complexity Affine Lang--Weil Discretization** (normalized
$\bigl||Z_F(P)| / |F|^{\dim} - c\bigr| \le E_{\mathrm{err}} / \sqrt{|F|}$ form). -/
theorem exists_affineCommonZeroCard_div_pow_of_complexity_le (M : ℕ) :
    ∃ (C_mult : ℕ) (E_err : ℝ), 1 ≤ C_mult ∧ 0 ≤ E_err ∧
      ∀ (F : Type u) [Field F] [Fintype F] {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
        (P : ι → MvPolynomial σ F),
        Fintype.card σ ≤ M → Fintype.card ι ≤ M → (∀ j, (P j).totalDegree ≤ M) →
        ∃ (c dim : ℕ), c ≤ C_mult ∧ dim ≤ Fintype.card σ ∧
          (c = 0 ↔ affineCommonZeroCard F P = 0) ∧
          |(affineCommonZeroCard F P : ℝ) / (Fintype.card F : ℝ) ^ dim - (c : ℝ)| ≤
            E_err / Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨C, E, hC1, hE0, hCE⟩ :=
    exists_affineCommonZeroCard_langWeil_of_complexity_le.{u, v, w} M
  refine ⟨C, E, hC1, hE0, fun F _ _ _ _ _ _ P hσ hι hdeg ↦ ?_⟩
  obtain ⟨c, dim, hcC, hdim, hiff, hbound⟩ := hCE F P hσ hι hdeg
  exact ⟨c, dim, hcC, hdim, hiff, div_pow_sub_le_div_sqrt_of_abs_sub_le Fintype.card_pos hbound⟩

end MainTheorems

/-! ### 6. Concrete `[Nontrivial]` finite-field witnesses -/

section LangWeilWitnesses

/-- Empty-locus ($c = 0$) witness: $1 = 0$ in $F^2$ has $0$ rational zeros. -/
theorem affineCommonZeroCard_empty_witness (F : Type u) [Field F] [Fintype F] :
    affineCommonZeroCard F (![(1 : MvPolynomial (Fin 2) F)] : Fin 1 → MvPolynomial (Fin 2) F) =
      0 := by
  rw [affineCommonZeroCard_eq_natCard, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨x, hx⟩ ↦ by have h := hx (0 : Fin 1); simp at h⟩

/-- Zero-dimensional ($\dim = 0$, $c = 2$) witness: $X_0(X_0 - 1) = 0, X_1 = 0$ in $F^2$ has
exactly $2$ rational zeros across every finite field $F$. -/
theorem affineCommonZeroCard_two_points_witness (F : Type u) [Field F] [Fintype F] :
    affineCommonZeroCard F
      (![X 0 * (X 0 - 1), X 1] : Fin 2 → MvPolynomial (Fin 2) F) = 2 := by
  classical
  let e : {x : Fin 2 → F // ∀ j : Fin 2, eval x (![X 0 * (X 0 - 1), X 1] j) = 0} ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 0 = 0)
      invFun := fun b ↦ ⟨if b then ![0, 0] else ![1, 0], fun j ↦ by
        cases b <;> fin_cases j <;> simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have h0 : x 0 = 0 ∨ x 0 = 1 := by
          have h := hx 0
          simp only [Matrix.cons_val_zero, map_mul, map_sub, eval_X, map_one,
            mul_eq_zero, sub_eq_zero] at h; exact h
        have h1 : x 1 = 0 := by have h := hx 1; simpa using h
        apply Subtype.ext; ext i; rcases h0 with hx0 | hx0 <;> fin_cases i <;> simp [hx0, h1]
      right_inv := fun b ↦ by cases b <;> simp [one_ne_zero] }
  rw [affineCommonZeroCard_eq_natCard, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Reducible one-dimensional ($\dim = 1$, $c = 2$) witness: $X_0(X_0 - 1) = 0$ in $F^2$ has
exactly $2 |F|$ rational zeros across every finite field $F$. -/
theorem affineCommonZeroCard_two_lines_witness (F : Type u) [Field F] [Fintype F] :
    affineCommonZeroCard F
      (![X 0 * (X 0 - 1)] : Fin 1 → MvPolynomial (Fin 2) F) = 2 * Fintype.card F := by
  classical
  let e : {x : Fin 2 → F // ∀ j : Fin 1, eval x (![X 0 * (X 0 - 1)] j) = 0} ≃ Bool × F :=
    { toFun := fun x ↦ (decide (x.1 0 = 0), x.1 1)
      invFun := fun p ↦ ⟨![if p.1 then 0 else 1, p.2], fun j ↦ by
        fin_cases j; cases p.1 <;> simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have h0 : x 0 = 0 ∨ x 0 = 1 := by
          have h := hx 0
          simp only [Matrix.cons_val_zero, map_mul, map_sub, eval_X, map_one,
            mul_eq_zero, sub_eq_zero] at h; exact h
        apply Subtype.ext; ext i; rcases h0 with hx0 | hx0 <;> fin_cases i <;> simp [hx0]
      right_inv := fun ⟨b, _⟩ ↦ by cases b <;> simp [one_ne_zero] }
  rw [affineCommonZeroCard_eq_natCard, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool]

/-- Combined `[Nontrivial]` non-vacuity witness realizing empty ($c = 0$), zero-dimensional
($\dim = 0, c = 2$), and reducible one-dimensional ($\dim = 1, c = 2$) regimes in $F^2$. -/
theorem exists_affineCommonZero_langWeil_regime_witnesses (F : Type u) [Field F] [Fintype F] :
    (∃ P : Fin 1 → MvPolynomial (Fin 2) F,
        (∀ j, (P j).totalDegree ≤ 2) ∧ affineCommonZeroCard F P = 0) ∧
      (∃ Q : Fin 2 → MvPolynomial (Fin 2) F,
        (∀ j, (Q j).totalDegree ≤ 2) ∧ affineCommonZeroCard F Q = 2) ∧
      (∃ R : Fin 1 → MvPolynomial (Fin 2) F,
        (∀ j, (R j).totalDegree ≤ 2) ∧ affineCommonZeroCard F R = 2 * Fintype.card F) := by
  have hdeg_quad : (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) F).totalDegree ≤ 2 := by
    have h1 : (X 0 : MvPolynomial (Fin 2) F).totalDegree = 1 := totalDegree_X 0
    have h2 : (X 0 - 1 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp [h1])
    exact (totalDegree_mul _ _).trans (by omega)
  refine ⟨⟨![1], fun j ↦ by fin_cases j; simp, affineCommonZeroCard_empty_witness F⟩,
    ⟨![X 0 * (X 0 - 1), X 1], fun j ↦ by
      fin_cases j
      · exact hdeg_quad
      · simp [totalDegree_X],
      affineCommonZeroCard_two_points_witness F⟩,
    ⟨![X 0 * (X 0 - 1)], fun j ↦ by fin_cases j; exact hdeg_quad,
      affineCommonZeroCard_two_lines_witness F⟩⟩

end LangWeilWitnesses

end MvPolynomial
