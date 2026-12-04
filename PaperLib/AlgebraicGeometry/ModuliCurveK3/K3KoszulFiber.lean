module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Bezout Generic Fibers and Local Algebraic Independence

This module supplies the two commutative-algebra primitives used in Saint-Donat's general
projection argument on complex projective K3 surfaces:

1. **Bezout generic fiber and cotangent surjectivity** (`exists_primitive_separable_localization`,
   `card_algHom_fiber_of_bezout`, `cotangent_surjective_of_bezout`): for a finite extension of
   `ℂ`-domains `A ⊆ B`, inverting a single nonzero `h ∈ A` presents `B_h ≃ₐ[A_h] A_h[X] / (P)`
   with `U * P + V * P' = 1`, yielding exact fiber cardinality `d = [Frac B : Frac A]` and
   cotangent surjectivity `𝔪_p · B_h + 𝔪_q² = 𝔪_q` at every `ℂ`-point.
2. **Local algebraic independence from cotangent span** (`algIndep_of_span_cotangent_local`,
   `algIndep_of_cotangent_span_algHom`): in a Noetherian local domain of Krull dimension `≥ 2`,
   any two elements spanning `𝔪 / 𝔪²` are algebraically independent over `ℂ` by Nakayama's lemma
   and Krull's principal ideal theorem.
-/

public section

open scoped Polynomial

namespace AlgebraicGeometry.K3Projective

noncomputable section

/-! ### 2. Bezout Generic Fiber and Cotangent Surjectivity -/

section BezoutFiber

/-- **Bezout presentation of a finite extension of `ℂ`-domains**: if `A ⊆ B` is a finite
extension of `ℂ`-domains with fraction-field degree `d = [Frac B : Frac A]`, then there exists
a nonzero element `h ∈ A` such that `B_h ≃ₐ[A_h] A_h[X] ⧸ (P)` for a monic polynomial
`P ∈ A_h[X]` of degree `d` satisfying a Bezout identity `U * P + V * P' = 1` in `A_h[X]`. -/
theorem exists_primitive_separable_localization
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra ℂ A] [Algebra A B]
    [FaithfulSMul A B] [Module.Finite A B] :
    ∃ (h : A) (_ : h ≠ 0),
      let Ah := Localization.Away h
      let Bh := Localization.Away (algebraMap A B h)
      let _ : Algebra Ah Bh :=
        (IsLocalization.map Bh (algebraMap A B)
          (show Submonoid.powers h ≤
              (Submonoid.powers (algebraMap A B h)).comap (algebraMap A B) from
            Submonoid.powers_le.mpr (Submonoid.mem_powers (algebraMap A B h)))).toAlgebra
      let _ : Algebra (FractionRing A) (FractionRing B) :=
        (IsFractionRing.lift
          (g := (algebraMap B (FractionRing B)).comp (algebraMap A B))
          ((IsFractionRing.injective B (FractionRing B)).comp
            (FaithfulSMul.algebraMap_injective A B))).toAlgebra
      ∃ (P U V : Polynomial Ah),
        P.Monic ∧
        P.natDegree = Module.finrank (FractionRing A) (FractionRing B) ∧
        U * P + V * Polynomial.derivative P = 1 ∧
        Nonempty ((Polynomial Ah ⧸ Ideal.span ({P} : Set (Polynomial Ah))) ≃ₐ[Ah] Bh) := by
  classical
  let K := FractionRing A
  let L := FractionRing B
  have hAB_inj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  let hKL_hom : K →+* L :=
    IsFractionRing.lift (g := (algebraMap B L).comp (algebraMap A B))
      ((IsFractionRing.injective B L).comp hAB_inj)
  let _ : Algebra K L := hKL_hom.toAlgebra
  have htower_AKL : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap B L (algebraMap A B a) = hKL_hom (algebraMap A K a)
    exact (IsFractionRing.lift_algebraMap (A := A) (K := K)
      (g := (algebraMap B L).comp (algebraMap A B))
      ((IsFractionRing.injective B L).comp hAB_inj) a).symm
  -- Every nonzero element of `B` divides a nonzero element of `A` (by integrality of `B / A`).
  have hex_A_mul : ∀ b : B, b ≠ 0 → ∃ c : B, ∃ a : A, a ≠ 0 ∧ b * c = algebraMap A B a := by
    intro b hb
    have hint : IsIntegral A b := Algebra.IsIntegral.isIntegral b
    have hex_p : ∃ n : ℕ, ∃ p : Polynomial A,
        p ≠ 0 ∧ p.natDegree = n ∧ Polynomial.aeval b p = 0 := by
      obtain ⟨p, hp_mon, hp0⟩ := hint
      exact ⟨p.natDegree, p, hp_mon.ne_zero, rfl, hp0⟩
    let n := Nat.find hex_p
    obtain ⟨p, hp_ne, hp_deg, hp0⟩ := Nat.find_spec hex_p
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨q, rfl⟩ := hdvd
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul hp_ne
      have hq0 : Polynomial.aeval b q = 0 := by
        rw [map_mul, Polynomial.aeval_X] at hp0
        exact (mul_eq_zero.mp hp0).resolve_left hb
      have hq_deg : q.natDegree < n := by
        change q.natDegree < Nat.find hex_p
        rw [← hp_deg, Polynomial.natDegree_X_mul hq_ne]
        omega
      exact Nat.find_min hex_p hq_deg ⟨q, hq_ne, rfl, hq0⟩
    have hsplit : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
      rw [add_comm]; exact (Polynomial.X_mul_divX_add p).symm
    have hev := congrArg (Polynomial.aeval b) hsplit
    rw [hp0, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    refine ⟨-Polynomial.aeval b p.divX, p.coeff 0, hc0, ?_⟩
    rw [mul_neg]
    exact neg_eq_of_add_eq_zero_left hev.symm
  -- Thus `L` is spanned over `K` by any finite `A`-generating set of `B`, so `FiniteDimensional`.
  obtain ⟨_, sB, hsB⟩ := Module.Finite.exists_fin (R := A) (M := B)
  have hspanL : Submodule.span K (Set.range (fun i ↦ algebraMap B L (sB i))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨b₁, ⟨b₂, hb₂⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) x
    dsimp only
    have hb₂_ne : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
    obtain ⟨c, a, ha_ne, hbc⟩ := hex_A_mul b₂ hb₂_ne
    have hmem : b₁ * c ∈ Submodule.span A (Set.range sB) := hsB ▸ Submodule.mem_top
    have haK_ne : algebraMap A K a ≠ 0 :=
      fun h0 ↦ ha_ne ((IsFractionRing.injective A K) (h0.trans (map_zero _).symm))
    have hx_eq : IsLocalization.mk' L b₁ ⟨b₂, hb₂⟩ =
        (algebraMap A K a)⁻¹ • algebraMap B L (b₁ * c) := by
      rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply A K L,
        IsScalarTower.algebraMap_apply A B L, ← hbc, map_mul, map_mul]
      have hb2L : algebraMap B L b₂ ≠ 0 :=
        fun h0 ↦ hb₂_ne ((IsFractionRing.injective B L) (h0.trans (map_zero _).symm))
      have hcL : algebraMap B L c ≠ 0 := by
        intro hc0
        have hc_zero : c = 0 := (IsFractionRing.injective B L) (hc0.trans (map_zero _).symm)
        have h0 : algebraMap A B a = 0 := by rw [← hbc, hc_zero, mul_zero]
        exact ha_ne (hAB_inj (h0.trans (map_zero _).symm))
      rw [IsFractionRing.mk'_eq_div]
      field_simp
    rw [hx_eq]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun r u _ hu ↦ by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
          IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hu) hmem
    rcases hy with ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have _ : FiniteDimensional K L :=
    Module.Finite.of_fg_top (Submodule.fg_def.mpr
      ⟨Set.range (fun i ↦ algebraMap B L (sB i)), Set.finite_range _, hspanL⟩)
  -- Characteristic zero ⇒ `K → L` is separable ⇒ primitive element `α₀ ∈ L`, scale into `B`.
  have _ : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  have _ : CharZero K := IsFractionRing.charZero A
  have _ : Algebra.IsSeparable K L := inferInstance
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨b₁, ⟨b₂, hb₂⟩⟩, hα₀_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) α₀
  dsimp only at hα₀_eq
  obtain ⟨c, a, ha_ne, hbc⟩ := hex_A_mul b₂ (nonZeroDivisors.ne_zero hb₂)
  let α : B := b₁ * c
  have hα_rel : algebraMap B L α = algebraMap K L (algebraMap A K a) * α₀ := by
    rw [← hα₀_eq, IsFractionRing.mk'_eq_div, ← IsScalarTower.algebraMap_apply A K L,
      IsScalarTower.algebraMap_apply A B L, ← hbc, map_mul, map_mul]
    have hb2L : algebraMap B L b₂ ≠ 0 :=
      fun h0 ↦ (nonZeroDivisors.ne_zero hb₂)
        ((IsFractionRing.injective B L) (h0.trans (map_zero _).symm))
    field_simp
  have hα_prim : IntermediateField.adjoin K ({algebraMap B L α} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have haK_ne : algebraMap A K a ≠ 0 :=
      fun h0 ↦ ha_ne ((IsFractionRing.injective A K) (h0.trans (map_zero _).symm))
    have hα₀_eq' : α₀ = algebraMap K L (algebraMap A K a)⁻¹ * algebraMap B L α := by
      rw [hα_rel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ haK_ne, map_one, one_mul]
    rw [hα₀_eq']
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  -- Minimal polynomial `P₀` of `α` over `K` is monic, separable, of degree `finrank K L`.
  let P₀ : Polynomial K := minpoly K (algebraMap B L α)
  have hP₀_mon : P₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hP₀_deg : P₀.natDegree = Module.finrank K L := by
    have h1 := IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := K) (algebraMap B L α))
    rw [hα_prim, IntermediateField.finrank_top'] at h1
    exact h1.symm
  have hP₀_sep : P₀.Separable := Algebra.IsSeparable.isSeparable K (algebraMap B L α)
  obtain ⟨U₀, V₀, hUV₀⟩ := hP₀_sep
  -- Express each generator `sB i` of `B` over `A` as `Q₀ i (α)` for `Q₀ i ∈ K[X]`.
  have hex_Q : ∀ i, ∃ q : Polynomial K, Polynomial.aeval (algebraMap B L α) q =
      algebraMap B L (sB i) := fun i ↦ by
    have hmem : algebraMap B L (sB i) ∈ Algebra.adjoin K ({algebraMap B L α} : Set L) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsIntegral.isIntegral (R := K) (algebraMap B L α)).isAlgebraic, hα_prim]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose Q₀ hQ₀ using hex_Q
  -- Helper: any polynomial `F ∈ K[X]` has a common nonzero denominator `d ∈ A`.
  have hex_denom : ∀ F : Polynomial K, ∃ d : A, d ≠ 0 ∧
      ∀ k : ℕ, ∃ r : A, algebraMap A K r = algebraMap A K d * F.coeff k := fun F ↦ by
    have hcoeff : ∀ k : ℕ, ∃ d : A, d ≠ 0 ∧ ∃ r : A,
        algebraMap A K r = algebraMap A K d * F.coeff k := fun k ↦ by
      obtain ⟨⟨r, ⟨d, hd⟩⟩, hmk⟩ :=
        IsLocalization.mk'_surjective (nonZeroDivisors A) (F.coeff k)
      dsimp only at hmk
      refine ⟨d, nonZeroDivisors.ne_zero hd, r, ?_⟩
      rw [← hmk, IsFractionRing.mk'_eq_div]
      have hdK : algebraMap A K d ≠ 0 :=
        fun h0 ↦ nonZeroDivisors.ne_zero hd
          ((IsFractionRing.injective A K) (h0.trans (map_zero _).symm))
      field_simp
    choose dc hdc_ne rc hrc using hcoeff
    let d : A := ∏ k ∈ F.support, dc k
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdc_ne k
    refine ⟨d, hd_ne, fun k ↦ ?_⟩
    by_cases hk : k ∈ F.support
    · let d' : A := ∏ j ∈ F.support.erase k, dc j
      have hd_eq : d = d' * dc k := by
        dsimp [d, d']
        rw [Finset.prod_erase_mul _ _ hk]
      refine ⟨d' * rc k, ?_⟩
      rw [map_mul, hrc k, ← mul_assoc, ← map_mul, ← hd_eq]
    · have h0 : F.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      exact ⟨0, by simp [h0]⟩
  obtain ⟨dP, hdP_ne, hdP⟩ := hex_denom P₀
  obtain ⟨dU, hdU_ne, hdU⟩ := hex_denom U₀
  obtain ⟨dV, hdV_ne, hdV⟩ := hex_denom V₀
  choose dQ hdQ_ne hdQ using fun i ↦ hex_denom (Q₀ i)
  let h : A := dP * dU * dV * ∏ i, dQ i
  have hh_ne : h ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hdP_ne hdU_ne) hdV_ne)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdQ_ne i)
  refine ⟨h, hh_ne, ?_⟩
  let Ah := Localization.Away h
  let Bh := Localization.Away (algebraMap A B h)
  let fABh : Ah →+* Bh :=
    IsLocalization.map Bh (algebraMap A B)
      (Submonoid.powers_le.mpr (Submonoid.mem_powers (algebraMap A B h)) :
        Submonoid.powers h ≤ (Submonoid.powers (algebraMap A B h)).comap (algebraMap A B))
  let _ : Algebra Ah Bh := fABh.toAlgebra
  -- Embed `Ah ↪ K` and `Bh ↪ L` compatibly with `fABh`.
  have hh_mem_nzd : h ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hh_ne
  let iAh : Ah →+* K := IsLocalization.Away.lift h (IsLocalization.map_units K ⟨h, hh_mem_nzd⟩)
  have hiAh_eq : ∀ a : A, iAh (algebraMap A Ah a) = algebraMap A K a :=
    fun a ↦ IsLocalization.Away.lift_eq h _ a
  have hiAh_inj : Function.Injective iAh := by
    intro x y hxy
    obtain ⟨⟨a₁, m₁⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
    obtain ⟨⟨a₂, m₂⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) y
    dsimp only at hxy ⊢
    have hm_ne : ∀ m : Submonoid.powers h, (m : A) ≠ 0 := fun ⟨_, n, hn⟩ ↦
      hn ▸ pow_ne_zero n hh_ne
    have hne : ∀ m : Submonoid.powers h, algebraMap A K m ≠ 0 := fun m h0 ↦
      hm_ne m ((IsFractionRing.injective A K) (h0.trans (map_zero _).symm))
    have hspec : ∀ (a : A) (m : Submonoid.powers h),
        algebraMap A K m * iAh (IsLocalization.mk' Ah a m) = algebraMap A K a := fun a m ↦ by
      have hs := congrArg iAh (IsLocalization.mk'_spec' Ah a m)
      rwa [map_mul, hiAh_eq, hiAh_eq] at hs
    have h1 : iAh (IsLocalization.mk' Ah a₁ m₁) = algebraMap A K a₁ / algebraMap A K m₁ :=
      (eq_div_iff (hne m₁)).mpr (by rw [mul_comm]; exact hspec a₁ m₁)
    have h2 : iAh (IsLocalization.mk' Ah a₂ m₂) = algebraMap A K a₂ / algebraMap A K m₂ :=
      (eq_div_iff (hne m₂)).mpr (by rw [mul_comm]; exact hspec a₂ m₂)
    rw [h1, h2] at hxy
    have heqA : a₁ * m₂ = a₂ * m₁ := IsFractionRing.injective A K (by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff (hne m₁) (hne m₂)).mp hxy)
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap A Ah) (by rw [mul_comm (m₂ : A), mul_comm (m₁ : A)]; exact heqA)
  have hABh_ne : algebraMap A B h ≠ 0 :=
    fun h0 ↦ hh_ne (hAB_inj (h0.trans (map_zero _).symm))
  let iBh : Bh →+* L :=
    IsLocalization.Away.lift (algebraMap A B h)
      (IsLocalization.map_units L ⟨algebraMap A B h, mem_nonZeroDivisors_of_ne_zero hABh_ne⟩)
  have hiBh_eq : ∀ b : B, iBh (algebraMap B Bh b) = algebraMap B L b :=
    fun b ↦ IsLocalization.Away.lift_eq (algebraMap A B h) _ b
  have hiBh_comp : iBh.comp fABh = hKL_hom.comp iAh := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    ext a
    simp only [RingHom.comp_apply, fABh, IsLocalization.map_eq, hiBh_eq, hiAh_eq]
    exact (IsFractionRing.lift_algebraMap (A := A) (K := K)
      (g := (algebraMap B L).comp (algebraMap A B))
      ((IsFractionRing.injective B L).comp hAB_inj) a).symm
  -- Lift any polynomial over `K` whose denominator divides `h` to `Ah[X]`.
  let invh : Ah := IsLocalization.mk' Ah 1 ⟨h, Submonoid.mem_powers h⟩
  have hinv_A : iAh invh = (algebraMap A K h)⁻¹ := by
    have hspec := congrArg iAh (IsLocalization.mk'_spec' Ah 1 ⟨h, Submonoid.mem_powers h⟩)
    rw [map_mul, hiAh_eq, hiAh_eq, map_one] at hspec
    exact eq_inv_of_mul_eq_one_right hspec
  have hlift_poly : ∀ (F : Polynomial K) (d : A) (hd : d ∣ h)
      (hF : ∀ k, ∃ r : A, algebraMap A K r = algebraMap A K d * F.coeff k),
      ∃ Fh : Polynomial Ah, Fh.map iAh = F := by
    intro F d ⟨m, hm⟩ hF
    choose r hr using hF
    let Fh : Polynomial Ah := ∑ k ∈ F.support,
      Polynomial.monomial k (algebraMap A Ah (m * r k) * invh)
    refine ⟨Fh, ?_⟩
    ext k
    rw [Polynomial.coeff_map]
    simp only [Fh, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
    by_cases hk : k ∈ F.support
    · simp only [hk, ↓reduceIte]
      rw [map_mul, hiAh_eq, hinv_A, map_mul, hr k, ← mul_assoc, ← map_mul, mul_comm m d, ← hm]
      have hhK : algebraMap A K h ≠ 0 :=
        fun h0 ↦ hh_ne ((IsFractionRing.injective A K) (h0.trans (map_zero _).symm))
      rw [mul_comm (algebraMap A K h), mul_assoc, mul_inv_cancel₀ hhK, mul_one]
    · simp only [hk, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hk]
  obtain ⟨P, hP_map⟩ := hlift_poly P₀ dP ⟨dU * dV * ∏ i, dQ i, by dsimp [h]; ring⟩ hdP
  obtain ⟨U, hU_map⟩ := hlift_poly U₀ dU ⟨dP * dV * ∏ i, dQ i, by dsimp [h]; ring⟩ hdU
  obtain ⟨V, hV_map⟩ := hlift_poly V₀ dV ⟨dP * dU * ∏ i, dQ i, by dsimp [h]; ring⟩ hdV
  have hdQ_dvd : ∀ i, dQ i ∣ h := fun i ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem dQ (Finset.mem_univ i)) _
  choose Q hQ_map using fun i ↦ hlift_poly (Q₀ i) (dQ i) (hdQ_dvd i) (hdQ i)
  have hP_deg : P.natDegree = Module.finrank K L := by
    rw [← hP₀_deg, ← hP_map, Polynomial.natDegree_map_eq_of_injective hiAh_inj]
  have hP_mon : P.Monic := by
    rw [Polynomial.Monic, ← hiAh_inj.eq_iff, map_one,
      ← Polynomial.leadingCoeff_map_of_injective hiAh_inj, hP_map]
    exact hP₀_mon
  have hUV : U * P + V * Polynomial.derivative P = 1 := by
    apply Polynomial.map_injective iAh hiAh_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      hU_map, hP_map, hV_map, Polynomial.map_one]
    exact hUV₀
  -- Define `φ : Ah[X] →ₐ[Ah] Bh` sending `X ↦ algebraMap B Bh α`; prove `ker φ = (P)`, surjective.
  let αh : Bh := algebraMap B Bh α
  let φ : Polynomial Ah →ₐ[Ah] Bh := Polynomial.aeval αh
  have hφ_comp : ∀ F : Polynomial Ah,
      iBh (φ F) = Polynomial.aeval (algebraMap B L α) (F.map iAh) := fun F ↦ by
    induction F using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp only [φ, Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow]
      congr 1
      · change iBh (fABh c) = hKL_hom (iAh c)
        exact RingHom.congr_fun hiBh_comp c
      · congr 1
        exact hiBh_eq α
  have hiBh_inj : Function.Injective iBh := by
    intro x y hxy
    obtain ⟨⟨x₁, m₁⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A B h)) x
    obtain ⟨⟨x₂, m₂⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A B h)) y
    dsimp only at hxy ⊢
    have hm_ne : ∀ m : Submonoid.powers (algebraMap A B h), (m : B) ≠ 0 := fun ⟨_, n, hn⟩ ↦
      hn ▸ pow_ne_zero n hABh_ne
    have hne : ∀ m : Submonoid.powers (algebraMap A B h), algebraMap B L m ≠ 0 := fun m h0 ↦
      hm_ne m ((IsFractionRing.injective B L) (h0.trans (map_zero _).symm))
    have hspec : ∀ (b : B) (m : Submonoid.powers (algebraMap A B h)),
        algebraMap B L m * iBh (IsLocalization.mk' Bh b m) = algebraMap B L b := fun b m ↦ by
      have hs := congrArg iBh (IsLocalization.mk'_spec' Bh b m)
      rwa [map_mul, hiBh_eq, hiBh_eq] at hs
    have h1 : iBh (IsLocalization.mk' Bh x₁ m₁) = algebraMap B L x₁ / algebraMap B L m₁ :=
      (eq_div_iff (hne m₁)).mpr (by rw [mul_comm]; exact hspec x₁ m₁)
    have h2 : iBh (IsLocalization.mk' Bh x₂ m₂) = algebraMap B L x₂ / algebraMap B L m₂ :=
      (eq_div_iff (hne m₂)).mpr (by rw [mul_comm]; exact hspec x₂ m₂)
    rw [h1, h2] at hxy
    have heqB : x₁ * (m₂ : B) = x₂ * (m₁ : B) := IsFractionRing.injective B L (by
      have hm1 : algebraMap B L (x₁ * (m₂ : B)) = algebraMap B L x₁ * algebraMap B L m₂ :=
        map_mul _ _ _
      have hm2 : algebraMap B L (x₂ * (m₁ : B)) = algebraMap B L x₂ * algebraMap B L m₁ :=
        map_mul _ _ _
      rw [hm1, hm2]
      exact (div_eq_div_iff (hne m₁) (hne m₂)).mp hxy)
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap B Bh) (by rw [mul_comm (m₂ : B), mul_comm (m₁ : B)]; exact heqB)
  have hφP : φ P = 0 := by
    apply hiBh_inj
    rw [hφ_comp, hP_map, map_zero]
    exact minpoly.aeval K (algebraMap B L α)
  have hφ_surj : Function.Surjective φ := by
    have hgen : ∀ i, algebraMap B Bh (sB i) ∈ Set.range φ := fun i ↦ by
      refine ⟨Q i, hiBh_inj ?_⟩
      rw [hφ_comp, hQ_map i, hQ₀ i, hiBh_eq]
    have hB_mem : ∀ b : B, algebraMap B Bh b ∈ φ.range := fun b ↦ by
      have hb : b ∈ Submodule.span A (Set.range sB) := hsB ▸ Submodule.mem_top
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun a₀ u _ hu ↦ by
          have hmul : algebraMap B Bh (a₀ • u) =
              algebraMap B Bh (algebraMap A B a₀) * algebraMap B Bh u := by
            rw [Algebra.smul_def, map_mul]
          rw [hmul]
          have ha_mem : algebraMap B Bh (algebraMap A B a₀) ∈ φ.range := by
            refine ⟨Polynomial.C (algebraMap A Ah a₀), ?_⟩
            change Polynomial.aeval αh (Polynomial.C (algebraMap A Ah a₀)) = _
            rw [Polynomial.aeval_C]
            exact IsLocalization.map_eq _ a₀
          exact mul_mem ha_mem hu) hb
      rcases hy with ⟨i, rfl⟩
      exact hgen i
    intro y
    obtain ⟨⟨b, m⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A B h)) y
    dsimp only
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨Fb, hFb⟩ := hB_mem b
    refine ⟨Polynomial.C (invh ^ n) * Fb, ?_⟩
    have hFb' : φ Fb = algebraMap B Bh b := hFb
    have hmul : φ (Polynomial.C (invh ^ n) * Fb) = fABh (invh ^ n) * algebraMap B Bh b := by
      rw [map_mul, hFb']
      change Polynomial.aeval αh (Polynomial.C (invh ^ n)) * _ = _
      rw [Polynomial.aeval_C]
      rfl
    rw [hmul, IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
    congr 1
    apply hiBh_inj
    have hfi : iBh (fABh invh) = algebraMap K L (iAh invh) := RingHom.congr_fun hiBh_comp invh
    rw [map_pow, map_pow, hfi, hinv_A, map_inv₀,
      ← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, inv_pow]
    have hspec := congrArg iBh (IsLocalization.mk'_spec' Bh 1 m)
    rw [map_mul, hiBh_eq, hiBh_eq, map_one] at hspec
    have hm_eq : algebraMap B L m = algebraMap B L (algebraMap A B h) ^ n := by
      rw [← map_pow]
      exact congrArg (algebraMap B L) hn.symm
    rw [hm_eq] at hspec
    exact (eq_inv_of_mul_eq_one_right hspec).symm
  have hker : RingHom.ker φ.toRingHom = Ideal.span ({P} : Set (Polynomial Ah)) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hφP))
    intro F hF
    rw [Ideal.mem_span_singleton]
    have hdiv := Polynomial.modByMonic_add_div F P
    let r := F %ₘ P
    have hr0 : φ r = 0 := by
      have h1 : φ r + φ (P * (F /ₘ P)) = φ F := (map_add φ r (P * (F /ₘ P))).symm.trans
        (congrArg φ hdiv)
      have h2 : φ (P * (F /ₘ P)) = 0 := by rw [map_mul, hφP, zero_mul]
      rw [h2, add_zero] at h1
      exact h1.trans hF
    have hr_map0 : r.map iAh = 0 := by
      have hev : Polynomial.aeval (algebraMap B L α) (r.map iAh) = 0 := by
        rw [← hφ_comp, hr0, map_zero]
      by_contra hr_ne
      have hdeg_lt : (r.map iAh).natDegree < P₀.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective hiAh_inj, hP₀_deg, ← hP_deg]
        exact Polynomial.natDegree_modByMonic_lt F hP_mon (by
          intro hP1
          have : (0 : Bh) = 1 := by rw [← hφP, hP1, map_one]
          have : iBh 0 = iBh 1 := congrArg iBh this
          simp at this)
      exact not_le_of_gt hdeg_lt
        (Polynomial.natDegree_le_of_dvd (minpoly.dvd K (algebraMap B L α) hev) hr_ne)
    have hr_eq0 : r = 0 :=
      Polynomial.map_injective iAh hiAh_inj (hr_map0.trans (Polynomial.map_zero iAh).symm)
    change r + P * (F /ₘ P) = F at hdiv
    rw [hr_eq0, zero_add] at hdiv
    exact ⟨F /ₘ P, hdiv.symm⟩
  refine ⟨P, U, V, hP_mon, hP_deg, hUV, ⟨?_⟩⟩
  exact (Ideal.quotientEquivAlgOfEq Ah hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hφ_surj)

/-- **Bezout exact fiber cardinality**: if `B ≃ₐ[A] A[X] ⧸ (P)` where `P ∈ A[X]` is monic of
degree `d` satisfying `U * P + V * P' = 1`, then every `ℂ`-point `ev : A →ₐ[ℂ] ℂ` has
exact fiber cardinality `d` in `B →ₐ[ℂ] ℂ`. -/
theorem card_algHom_fiber_of_bezout
    {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    {P U V : Polynomial A} (hP_mon : P.Monic)
    (hUV : U * P + V * Polynomial.derivative P = 1)
    (e : (Polynomial A ⧸ Ideal.span ({P} : Set (Polynomial A))) ≃ₐ[A] B)
    (ev : A →ₐ[ℂ] ℂ) :
    ∃ F : Finset (B →ₐ[ℂ] ℂ),
      F.card = P.natDegree ∧
      ∀ ψ : B →ₐ[ℂ] ℂ, ψ ∈ F ↔ ψ.comp (IsScalarTower.toAlgHom ℂ A B) = ev := by
  classical
  let Pev : Polynomial ℂ := P.map ev.toRingHom
  have hPev_mon : Pev.Monic := hP_mon.map ev.toRingHom
  have hPev_deg : Pev.natDegree = P.natDegree := hP_mon.natDegree_map ev.toRingHom
  have hPev_sep : Pev.Separable := by
    change IsCoprime Pev (Polynomial.derivative Pev)
    refine ⟨U.map ev.toRingHom, V.map ev.toRingHom, ?_⟩
    have h := congrArg (Polynomial.map ev.toRingHom) hUV
    simpa [Pev, Polynomial.derivative_map] using h
  have hroots_nodup : Pev.roots.Nodup := Polynomial.nodup_roots hPev_sep
  have hroots_card : Pev.roots.card = P.natDegree := by
    rw [← hPev_deg, (IsAlgClosed.splits Pev).natDegree_eq_card_roots]
  -- Map each root `lam ∈ Pev.roots.toFinset` to a `ℂ`-algebra hom `B →ₐ[ℂ] ℂ`.
  let liftRoot : ℂ → (Polynomial A →ₐ[ℂ] ℂ) := fun lam ↦
    Polynomial.aevalTower ev lam
  have hker_root : ∀ lam ∈ Pev.roots.toFinset,
      Ideal.span ({P} : Set (Polynomial A)) ≤ RingHom.ker (liftRoot lam).toRingHom := by
    intro lam hlam
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change Polynomial.eval₂ ev.toRingHom lam P = 0
    rw [← Polynomial.eval_map]
    exact (Polynomial.mem_roots hPev_mon.ne_zero).mp (Multiset.mem_toFinset.mp hlam)
  let mkHom : ∀ lam : ℂ,
      Ideal.span ({P} : Set (Polynomial A)) ≤ RingHom.ker (liftRoot lam).toRingHom →
      (B →ₐ[ℂ] ℂ) := fun lam hle ↦
    (Ideal.Quotient.liftₐ (Ideal.span ({P} : Set (Polynomial A))) (liftRoot lam)
      fun a ha ↦ RingHom.mem_ker.mp (hle ha)).comp (e.symm.restrictScalars ℂ).toAlgHom
  let F : Finset (B →ₐ[ℂ] ℂ) :=
    Pev.roots.toFinset.attach.image fun r ↦ mkHom r.1 (hker_root r.1 r.2)
  have hmk_X : ∀ (lam : ℂ) (hle : _),
      mkHom lam hle (e (Ideal.Quotient.mk _ Polynomial.X)) = lam := by
    intro lam hle
    change (Ideal.Quotient.liftₐ _ (liftRoot lam)
        (fun a ha ↦ RingHom.mem_ker.mp (hle ha)))
      (e.symm (e (Ideal.Quotient.mk _ Polynomial.X))) = lam
    rw [AlgEquiv.symm_apply_apply]
    exact Polynomial.aevalTower_X ev lam
  have hmk_comp : ∀ (lam : ℂ) (hle : _),
      (mkHom lam hle).comp (IsScalarTower.toAlgHom ℂ A B) = ev := by
    intro lam hle
    ext a
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', mkHom]
    have ha : e.symm (algebraMap A B a) = Ideal.Quotient.mk _ (Polynomial.C a) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply, show Ideal.Quotient.mk _ (Polynomial.C a) =
        algebraMap A _ a from rfl, AlgEquiv.commutes]
    change (Ideal.Quotient.liftₐ _ (liftRoot lam) _) (e.symm (algebraMap A B a)) = ev a
    rw [ha]
    exact Polynomial.aevalTower_C ev lam a
  refine ⟨F, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
    · intro r₁ r₂ heq
      apply Subtype.ext
      have h1 := congrArg (fun φ : B →ₐ[ℂ] ℂ ↦ φ (e (Ideal.Quotient.mk _ Polynomial.X))) heq
      dsimp only at h1
      rwa [hmk_X r₁.1 (hker_root r₁.1 r₁.2), hmk_X r₂.1 (hker_root r₂.1 r₂.2)] at h1
  · intro ψ
    constructor
    · intro hψ
      rcases Finset.mem_image.mp hψ with ⟨r, _, rfl⟩
      exact hmk_comp r.1 (hker_root r.1 r.2)
    · intro hψ_comp
      let lam : ℂ := ψ (e (Ideal.Quotient.mk _ Polynomial.X))
      have hψ_poly : ∀ Q : Polynomial A,
          ψ (e (Ideal.Quotient.mk _ Q)) = liftRoot lam Q := fun Q ↦ by
        induction Q using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n a =>
          have ha : e (Ideal.Quotient.mk _ (Polynomial.C a)) = algebraMap A B a := by
            change e (algebraMap A _ a) = _
            exact e.commutes a
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, map_mul,
            map_pow, ha]
          have hev_a : ψ (algebraMap A B a) = ev a := AlgHom.congr_fun hψ_comp a
          rw [hev_a]
          simp [liftRoot, lam]
      have hlam_root : lam ∈ Pev.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPev_mon.ne_zero]
        have h0 : ψ (e (Ideal.Quotient.mk _ P)) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, map_zero]
        rw [hψ_poly P] at h0
        change Polynomial.eval₂ ev.toRingHom lam P = 0 at h0
        rw [Polynomial.IsRoot.def, Polynomial.eval_map]
        exact h0
      refine Finset.mem_image.mpr ⟨⟨lam, hlam_root⟩, Finset.mem_attach _ _, ?_⟩
      ext b
      obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (e.symm b)
      have hb : b = e (Ideal.Quotient.mk _ Q) := by rw [hQ, AlgEquiv.apply_symm_apply]
      rw [hb, hψ_poly Q]
      change (Ideal.Quotient.liftₐ _ (liftRoot lam)
          (fun a ha ↦ RingHom.mem_ker.mp (hker_root lam hlam_root ha)))
        (e.symm (e (Ideal.Quotient.mk _ Q))) = liftRoot lam Q
      rw [AlgEquiv.symm_apply_apply]
      rfl

/-- **Bezout cotangent surjectivity**: under the same hypotheses as `card_algHom_fiber_of_bezout`,
for any `ψ : B →ₐ[ℂ] ℂ` extending `ev : A →ₐ[ℂ] ℂ`, writing `𝔪_p = ker ev` and `𝔪_q = ker ψ`,
we have `Ideal.map (algebraMap A B) 𝔪_p ⊔ 𝔪_q ^ 2 = 𝔪_q`. -/
theorem cotangent_surjective_of_bezout
    {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    {P U V : Polynomial A}
    (hUV : U * P + V * Polynomial.derivative P = 1)
    (e : (Polynomial A ⧸ Ideal.span ({P} : Set (Polynomial A))) ≃ₐ[A] B)
    (ev : A →ₐ[ℂ] ℂ) (ψ : B →ₐ[ℂ] ℂ)
    (hψ : ψ.comp (IsScalarTower.toAlgHom ℂ A B) = ev) :
    Ideal.map (algebraMap A B) (RingHom.ker ev.toRingHom) ⊔
      (RingHom.ker ψ.toRingHom) ^ 2 = RingHom.ker ψ.toRingHom := by
  let 𝔪p : Ideal A := RingHom.ker ev.toRingHom
  let 𝔪q : Ideal B := RingHom.ker ψ.toRingHom
  have hle : Ideal.map (algebraMap A B) 𝔪p ⊔ 𝔪q ^ 2 ≤ 𝔪q := by
    refine sup_le ?_ (Ideal.pow_le_self (by norm_num))
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change ψ (algebraMap A B a) = 0
    rw [show ψ (algebraMap A B a) = ev a from AlgHom.congr_fun hψ a]
    exact ha
  refine le_antisymm hle ?_
  -- Let `α = e(X) ∈ B` and `lam = ψ(α) ∈ ℂ`, so `α - lam ∈ 𝔪q`.
  let α : B := e (Ideal.Quotient.mk _ Polynomial.X)
  let lam : ℂ := ψ α
  have hαlam : α - algebraMap ℂ B lam ∈ 𝔪q := by
    change ψ (α - algebraMap ℂ B lam) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  let J : Ideal B := Ideal.map (algebraMap A B) 𝔪p ⊔ 𝔪q ^ 2
  -- Key helper: `e(F) - (F.map ev).eval α ∈ Ideal.map (algebraMap A B) 𝔪p`.
  have hsplit_poly : ∀ F : Polynomial A,
      e (Ideal.Quotient.mk _ F) - Polynomial.aeval α (F.map ev.toRingHom) ∈
        Ideal.map (algebraMap A B) 𝔪p := by
    intro F
    induction F using Polynomial.induction_on' with
    | add p q hp hq =>
      have heq : e (Ideal.Quotient.mk _ (p + q)) -
          Polynomial.aeval α ((p + q).map ev.toRingHom) =
          (e (Ideal.Quotient.mk _ p) - Polynomial.aeval α (p.map ev.toRingHom)) +
          (e (Ideal.Quotient.mk _ q) - Polynomial.aeval α (q.map ev.toRingHom)) := by
        simp only [map_add, Polynomial.map_add]; ring
      rw [heq]
      exact add_mem hp hq
    | monomial n a =>
      have ha_mem : a - algebraMap ℂ A (ev a) ∈ 𝔪p := by
        change ev (a - algebraMap ℂ A (ev a)) = 0
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have heq : e (Ideal.Quotient.mk _ (Polynomial.monomial n a)) -
          Polynomial.aeval α ((Polynomial.monomial n a).map ev.toRingHom) =
          algebraMap A B (a - algebraMap ℂ A (ev a)) * α ^ n := by
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, map_sub,
          ← IsScalarTower.algebraMap_apply ℂ A B, sub_mul]
        congr 1
        have hCa : e (Ideal.Quotient.mk _ (Polynomial.C a)) = algebraMap A B a := by
          change e (algebraMap A _ a) = _
          exact e.commutes a
        rw [hCa]
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha_mem)
  -- Second-order Taylor expansion in `ℂ[X]` around `lam`.
  have htaylor : ∀ G : Polynomial ℂ, ∃ R : Polynomial ℂ,
      G = Polynomial.C (G.eval lam) + Polynomial.C ((Polynomial.derivative G).eval lam) *
        (Polynomial.X - Polynomial.C lam) + (Polynomial.X - Polynomial.C lam) ^ 2 * R := by
    intro G
    let Xl : Polynomial ℂ := Polynomial.X - Polynomial.C lam
    have h1 : Xl ∣ (G - Polynomial.C (G.eval lam)) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    obtain ⟨Q₁, hQ₁⟩ := h1
    have hG_eq : G = Polynomial.C (G.eval lam) + Xl * Q₁ := eq_add_of_sub_eq' hQ₁
    have hderiv_val : (Polynomial.derivative G).eval lam = Q₁.eval lam := by
      have hd := congrArg Polynomial.derivative hG_eq
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Xl, Polynomial.derivative_sub, Polynomial.derivative_X,
        sub_zero, one_mul] at hd
      have he := congrArg (Polynomial.eval lam) hd
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] using he
    have h2 : Xl ∣ (Q₁ - Polynomial.C (Q₁.eval lam)) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    obtain ⟨R, hR⟩ := h2
    refine ⟨R, ?_⟩
    have hQ₁_eq : Q₁ = Polynomial.C (Q₁.eval lam) + Xl * R := eq_add_of_sub_eq' hR
    rw [hderiv_val]
    conv_lhs => rw [hG_eq, hQ₁_eq]
    dsimp only [Xl]
    ring
  -- Apply Taylor expansion to `Pev := P.map ev`: `Pev(lam) = 0`, `Pev'(lam) ≠ 0`, so `α - lam ∈ J`.
  let Pev : Polynomial ℂ := P.map ev.toRingHom
  have hPev_lam : Pev.eval lam = 0 := by
    have h0 : e (Ideal.Quotient.mk _ P) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    have hmem : -Polynomial.aeval α Pev ∈ Ideal.map (algebraMap A B) 𝔪p := by
      simpa [h0, Pev] using hsplit_poly P
    have hmem_q : Polynomial.aeval α Pev ∈ 𝔪q := by
      have := hle (Submodule.mem_sup_left hmem)
      exact (Ideal.neg_mem_iff 𝔪q).mp this
    have hψ_eval : ψ (Polynomial.aeval α Pev) = Pev.eval lam := by
      simpa [lam] using (Polynomial.aeval_algHom_apply ψ α Pev).symm
    rw [← hψ_eval]
    exact hmem_q
  have hPev_deriv_ne : (Polynomial.derivative Pev).eval lam ≠ 0 := by
    intro h0
    have h1 := congrArg (fun F : Polynomial A ↦ (F.map ev.toRingHom).eval lam) hUV
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one] at h1
    change ((U.map ev.toRingHom) * Pev +
      (V.map ev.toRingHom) * Polynomial.derivative Pev).eval lam =
      (1 : Polynomial ℂ).eval lam at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      hPev_lam, h0, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hαlam_mem_J : α - algebraMap ℂ B lam ∈ J := by
    obtain ⟨R, hR⟩ := htaylor Pev
    have h0 : e (Ideal.Quotient.mk _ P) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    have hPev_mem : Polynomial.aeval α Pev ∈ Ideal.map (algebraMap A B) 𝔪p := by
      have hmem : -Polynomial.aeval α Pev ∈ Ideal.map (algebraMap A B) 𝔪p := by
        simpa [h0, Pev] using hsplit_poly P
      exact (Ideal.neg_mem_iff _).mp hmem
    have hev_eq := congrArg (Polynomial.aeval α) hR
    simp only [hPev_lam, map_zero, zero_add, map_add, map_mul, map_sub, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X] at hev_eq
    have hsq_mem : (α - algebraMap ℂ B lam) ^ 2 * Polynomial.aeval α R ∈ 𝔪q ^ 2 :=
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hαlam 2)
    have hlin_mem : algebraMap ℂ B ((Polynomial.derivative Pev).eval lam) *
        (α - algebraMap ℂ B lam) ∈ J := by
      have hsub : algebraMap ℂ B ((Polynomial.derivative Pev).eval lam) *
          (α - algebraMap ℂ B lam) =
          Polynomial.aeval α Pev - (α - algebraMap ℂ B lam) ^ 2 * Polynomial.aeval α R := by
        rw [hev_eq]; ring
      rw [hsub]
      exact sub_mem (Submodule.mem_sup_left hPev_mem) (Submodule.mem_sup_right hsq_mem)
    have hmul :=
      Ideal.mul_mem_left J (algebraMap ℂ B ((Polynomial.derivative Pev).eval lam)⁻¹) hlin_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hPev_deriv_ne, map_one, one_mul] at hmul
  -- Now for any `b ∈ 𝔪q`, write `b = e(F)` and decompose via `hsplit_poly` + `(X - lam)`.
  intro b hb
  obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective (e.symm b)
  have hb_eq : b = e (Ideal.Quotient.mk _ F) := by rw [hF, AlgEquiv.apply_symm_apply]
  let Fev : Polynomial ℂ := F.map ev.toRingHom
  have hFev_lam : Fev.eval lam = 0 := by
    have h1 : b - Polynomial.aeval α Fev ∈ 𝔪q :=
      hle (Submodule.mem_sup_left (hb_eq ▸ hsplit_poly F))
    have h2 : Polynomial.aeval α Fev ∈ 𝔪q := by
      have : Polynomial.aeval α Fev = b - (b - Polynomial.aeval α Fev) := by ring
      rw [this]; exact sub_mem hb h1
    have hψ_eval : ψ (Polynomial.aeval α Fev) = Fev.eval lam := by
      simpa [lam] using (Polynomial.aeval_algHom_apply ψ α Fev).symm
    rw [← hψ_eval]
    exact h2
  have hdvd : (Polynomial.X - Polynomial.C lam) ∣ Fev :=
    Polynomial.dvd_iff_isRoot.mpr hFev_lam
  obtain ⟨S, hS⟩ := hdvd
  have hFev_J : Polynomial.aeval α Fev ∈ J := by
    rw [hS, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact Ideal.mul_mem_right _ _ hαlam_mem_J
  have hb_decomp : b = (b - Polynomial.aeval α Fev) + Polynomial.aeval α Fev := by ring
  rw [hb_decomp]
  exact add_mem (Submodule.mem_sup_left (hb_eq ▸ hsplit_poly F)) hFev_J

end BezoutFiber

/-! ### 3. Local Algebraic Independence from Cotangent Span via Krull's Principal Ideal Theorem -/

section LocalAlgIndep

/-- **Local algebraic independence from cotangent span**: in a Noetherian local `ℂ`-algebra
domain `(R, 𝔪)` with `2 ≤ 𝔪.height`, any two elements `x₁, x₂ ∈ 𝔪` satisfying
`Ideal.span {x₁, x₂} ⊔ 𝔪 ^ 2 = 𝔪` are algebraically independent over `ℂ`. -/
theorem algIndep_of_span_cotangent_local
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [Algebra ℂ R]
    (hht : (2 : ℕ∞) ≤ (IsLocalRing.maximalIdeal R).height)
    {x₁ x₂ : R} (hx₁ : x₁ ∈ IsLocalRing.maximalIdeal R) (hx₂ : x₂ ∈ IsLocalRing.maximalIdeal R)
    (hspan : Ideal.span ({x₁, x₂} : Set R) ⊔ (IsLocalRing.maximalIdeal R) ^ 2 =
      IsLocalRing.maximalIdeal R)
    {F : Polynomial (Polynomial ℂ)} (hF : F ≠ 0) :
    F.eval₂ (Polynomial.aeval x₁).toRingHom x₂ ≠ 0 := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  -- Step 1: Nakayama's lemma gives `Ideal.span {x₁, x₂} = 𝔪`.
  have h𝔪_eq : Ideal.span ({x₁, x₂} : Set R) = 𝔪 := by
    refine le_antisymm (Ideal.span_le.mpr (Set.pair_subset hx₁ hx₂)) ?_
    refine Submodule.le_of_le_smul_of_le_jacobson (I := 𝔪)
      (IsNoetherian.noetherian 𝔪)
      (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]) ?_
    rw [smul_eq_mul, ← sq, hspan]
  -- Step 2: `x₁ ≠ 0` (otherwise `𝔪 = (x₂)` has height `≤ 1` by Krull's PIT).
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have h𝔪_prin : 𝔪 = Ideal.span ({x₂} : Set R) := by
      rw [← h𝔪_eq, h0, Ideal.span_insert_zero]
    have hmin : 𝔪 ∈ (Ideal.span ({x₂} : Set R)).minimalPrimes := by
      rw [← h𝔪_prin]
      exact ⟨⟨inferInstance, le_rfl⟩, fun Q hQ _ ↦ hQ.2⟩
    have hle1 : 𝔪.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span ({x₂} : Set R)) 𝔪 hmin
    have h21 : (2 : ℕ∞) ≤ 1 := hht.trans hle1
    norm_num at h21
  -- Step 3: Assume `F.eval₂ (aeval x₁) x₂ = 0`, factor out highest power of `X`.
  intro hF0
  have hex_G : ∃ G : Polynomial (Polynomial ℂ),
      G ≠ 0 ∧ (∃ j : ℕ, (G.coeff j).eval 0 ≠ 0) ∧
      G.eval₂ (Polynomial.aeval x₁).toRingHom x₂ = 0 := by
    have hwf : ∀ m : ℕ, ∀ G : Polynomial (Polynomial ℂ), G ≠ 0 →
        (∃ j : ℕ, G.coeff j ≠ 0 ∧ (G.coeff j).natTrailingDegree = m) →
        G.eval₂ (Polynomial.aeval x₁).toRingHom x₂ = 0 →
        ∃ G' : Polynomial (Polynomial ℂ), G' ≠ 0 ∧ (∃ j : ℕ, (G'.coeff j).eval 0 ≠ 0) ∧
          G'.eval₂ (Polynomial.aeval x₁).toRingHom x₂ = 0 := by
      intro m
      induction m with
      | zero =>
        intro G hG ⟨j, hj_ne, hj_tr⟩ hG0
        refine ⟨G, hG, ⟨j, ?_⟩, hG0⟩
        intro h0
        have hc0 : (G.coeff j).coeff 0 = 0 := by
          rwa [Polynomial.coeff_zero_eq_eval_zero]
        have hdvd : Polynomial.X ∣ G.coeff j := Polynomial.X_dvd_iff.mpr hc0
        have hpos : 0 < (G.coeff j).natTrailingDegree := by
          obtain ⟨q, hq⟩ := hdvd
          have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hj_ne)
          rw [hq, Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero hq_ne,
            Polynomial.natTrailingDegree_X]
          omega
        omega
      | succ m ih =>
        intro G hG ⟨j, hj_ne, hj_tr⟩ hG0
        by_cases hall : ∀ i : ℕ, (G.coeff i).eval 0 = 0
        · let G₁ : Polynomial (Polynomial ℂ) :=
            ∑ i ∈ G.support, Polynomial.monomial i (G.coeff i).divX
          have hG_eq : G = Polynomial.C Polynomial.X * G₁ := by
            refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
            rw [Polynomial.coeff_C_mul]
            simp only [G₁, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
              Finset.sum_ite_eq']
            by_cases hi : i ∈ G.support
            · simp only [hi, ↓reduceIte]
              have hc0 : (G.coeff i).coeff 0 = 0 := by
                rw [Polynomial.coeff_zero_eq_eval_zero]; exact hall i
              simpa [hc0] using (Polynomial.X_mul_divX_add (G.coeff i)).symm
            · simp only [hi, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hi]
          have hG₁_ne : G₁ ≠ 0 := right_ne_zero_of_mul (hG_eq ▸ hG)
          have hG₁0 : G₁.eval₂ (Polynomial.aeval x₁).toRingHom x₂ = 0 := by
            rw [hG_eq, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hG0
            have hX : (Polynomial.aeval (R := ℂ) x₁).toRingHom Polynomial.X = x₁ :=
              Polynomial.aeval_X x₁
            rw [hX] at hG0
            exact (mul_eq_zero.mp hG0).resolve_left hx₁_ne
          have hj_supp : j ∈ G.support := Polynomial.mem_support_iff.mpr hj_ne
          have hG₁_j : G₁.coeff j = (G.coeff j).divX := by
            simp only [G₁, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
              Finset.sum_ite_eq', hj_supp, ↓reduceIte]
          have hGj_eq : G.coeff j = Polynomial.X * G₁.coeff j := by
            have := congrArg (fun p ↦ p.coeff j) hG_eq
            rwa [Polynomial.coeff_C_mul] at this
          have hG₁_j_ne : G₁.coeff j ≠ 0 := right_ne_zero_of_mul (hGj_eq ▸ hj_ne)
          have htr_j : (G₁.coeff j).natTrailingDegree = m := by
            have h1 := Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero hG₁_j_ne
            rw [Polynomial.natTrailingDegree_X, ← hGj_eq, hj_tr] at h1
            omega
          exact ih G₁ hG₁_ne ⟨j, hG₁_j_ne, htr_j⟩ hG₁0
        · push Not at hall
          exact ⟨G, hG, hall, hG0⟩
    have hj_ex : ∃ j : ℕ, F.coeff j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hF (AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ by simp [hall j]))
    obtain ⟨j, hj_ne⟩ := hj_ex
    exact hwf (F.coeff j).natTrailingDegree F hF ⟨j, hj_ne, rfl⟩ hF0
  obtain ⟨G, hG_ne, hex_j, hG0⟩ := hex_G
  let d := Nat.find hex_j
  have hd_spec : (G.coeff d).eval 0 ≠ 0 := Nat.find_spec hex_j
  have hd_min : ∀ j < d, (G.coeff j).eval 0 = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex_j hj)
  -- Helper: `(p.aeval x₁) - algebraMap ℂ R (p.eval 0) ∈ Ideal.span {x₁}`.
  have haeval_sub : ∀ p : Polynomial ℂ,
      Polynomial.aeval x₁ p - algebraMap ℂ R (p.eval 0) ∈ Ideal.span ({x₁} : Set R) := fun p ↦ by
    have hsplit : p - Polynomial.C (p.eval 0) = Polynomial.X * p.divX := by
      have h0 : p.coeff 0 = p.eval 0 := Polynomial.coeff_zero_eq_eval_zero p
      rw [← h0]; exact sub_eq_of_eq_add (Polynomial.X_mul_divX_add p).symm
    have hev := congrArg (Polynomial.aeval x₁) hsplit
    rw [map_sub, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at hev
    rw [hev]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  -- Step 4: `1 ≤ d` (if `d = 0`, `G(x₁, x₂) ∈ c₀ + 𝔪` cannot be `0`).
  have hd_pos : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    rw [hd0] at hd_spec
    have hG_mem : G.eval₂ (Polynomial.aeval x₁).toRingHom x₂ -
        algebraMap ℂ R ((G.coeff 0).eval 0) ∈ 𝔪 := by
      rw [Polynomial.eval₂_eq_sum_range]
      cases hdeg : G.natDegree + 1 with
      | zero => omega
      | succ k =>
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_sub_assoc]
        refine add_mem ?_ ?_
        · refine Submodule.sum_mem 𝔪 fun i _ ↦ ?_
          rw [pow_succ']
          exact Ideal.mul_mem_left 𝔪 _ (Ideal.mul_mem_right _ 𝔪 hx₂)
        · exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx₁)) (haeval_sub (G.coeff 0))
    rw [hG0, zero_sub, Ideal.neg_mem_iff] at hG_mem
    have hunit : IsUnit (algebraMap ℂ R ((G.coeff 0).eval 0)) :=
      (IsUnit.mk0 _ hd_spec).map (algebraMap ℂ R)
    exact (IsLocalRing.notMem_maximalIdeal.mpr hunit) hG_mem
  -- Step 5: Split `G = ∑_{j < d} + x₂^d * u` where `u ∉ 𝔪` (unit!), hence `x₂^d ∈ (x₁)`.
  have hsum_lo : ∑ j ∈ Finset.range d,
      (Polynomial.aeval x₁ (G.coeff j)) * x₂ ^ j ∈ Ideal.span ({x₁} : Set R) := by
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    have h0 : (G.coeff j).eval 0 = 0 := hd_min j hj_lt
    have hmem : Polynomial.aeval x₁ (G.coeff j) ∈ Ideal.span ({x₁} : Set R) := by
      simpa [h0] using haeval_sub (G.coeff j)
    exact Ideal.mul_mem_right _ _ hmem
  have hd_le_deg : d ≤ G.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    intro h0
    rw [h0, Polynomial.eval_zero] at hd_spec
    exact hd_spec rfl
  let u : R := ∑ k ∈ Finset.range (G.natDegree + 1 - d),
    (Polynomial.aeval x₁ (G.coeff (d + k))) * x₂ ^ k
  have hG_decomp : G.eval₂ (Polynomial.aeval x₁).toRingHom x₂ =
      (∑ j ∈ Finset.range d, (Polynomial.aeval x₁ (G.coeff j)) * x₂ ^ j) + x₂ ^ d * u := by
    rw [Polynomial.eval₂_eq_sum_range,
      show G.natDegree + 1 = d + (G.natDegree + 1 - d) by omega,
      Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Polynomial.aeval x₁ (G.coeff (d + k)) * x₂ ^ (d + k) = _
    rw [pow_add]
    ring
  have hu_unit : IsUnit u := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hu_mem
    have hu_sub : u - algebraMap ℂ R ((G.coeff d).eval 0) ∈ 𝔪 := by
      obtain ⟨m, hm_eq⟩ : ∃ m, G.natDegree + 1 - d = m + 1 := ⟨G.natDegree - d, by omega⟩
      dsimp only [u]
      rw [hm_eq, Finset.sum_range_succ', add_zero, pow_zero, mul_one, add_sub_assoc]
      refine add_mem ?_ ?_
      · refine Submodule.sum_mem 𝔪 fun i _ ↦ ?_
        rw [pow_succ']
        exact Ideal.mul_mem_left 𝔪 _ (Ideal.mul_mem_right _ 𝔪 hx₂)
      · exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx₁)) (haeval_sub (G.coeff d))
    have hc_mem : algebraMap ℂ R ((G.coeff d).eval 0) ∈ 𝔪 := by
      have : algebraMap ℂ R ((G.coeff d).eval 0) =
          u - (u - algebraMap ℂ R ((G.coeff d).eval 0)) := by ring
      rw [this]
      exact sub_mem hu_mem hu_sub
    exact (IsLocalRing.notMem_maximalIdeal.mpr
      ((IsUnit.mk0 _ hd_spec).map (algebraMap ℂ R))) hc_mem
  have hx₂_pow : x₂ ^ d ∈ Ideal.span ({x₁} : Set R) := by
    have hx₂u : x₂ ^ d * u ∈ Ideal.span ({x₁} : Set R) := by
      have heq : x₂ ^ d * u = -(∑ j ∈ Finset.range d,
          (Polynomial.aeval x₁ (G.coeff j)) * x₂ ^ j) := by
        rw [hG_decomp] at hG0
        exact eq_neg_of_add_eq_zero_right hG0
      rw [heq]
      exact (Ideal.span ({x₁} : Set R)).neg_mem hsum_lo
    obtain ⟨uinv, huinv⟩ := hu_unit
    have hmul := Ideal.mul_mem_right (↑uinv⁻¹ : R) _ hx₂u
    rw [mul_assoc, ← huinv, Units.mul_inv, mul_one] at hmul
    exact hmul
  -- Step 6: `𝔪 ≤ (x₁).radical`, so `𝔪` is minimal over `(x₁)`, contradicting `2 ≤ 𝔪.height`.
  have h𝔪_min : 𝔪 ∈ (Ideal.span ({x₁} : Set R)).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx₁)⟩,
      fun Q hQ _ ↦ ?_⟩
    have _ : Q.IsPrime := hQ.1
    rw [← h𝔪_eq, Ideal.span_le]
    rintro y (rfl | rfl)
    · exact hQ.2 (Ideal.subset_span rfl)
    · exact hQ.1.mem_of_pow_mem d (hQ.2 hx₂_pow)
  have hle1 : 𝔪.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span ({x₁} : Set R)) 𝔪 h𝔪_min
  have h21 : (2 : ℕ∞) ≤ 1 := hht.trans hle1
  norm_num at h21

/-- Affine version of `algIndep_of_span_cotangent_local`: on a Noetherian `ℂ`-algebra domain `B`
with a `ℂ`-point `ψ : B →ₐ[ℂ] ℂ` whose kernel `𝔪 = ker ψ` has height `≥ 2`, any `x₁, x₂ ∈ 𝔪`
spanning `𝔪 / 𝔪²` are algebraically independent over `ℂ`. -/
theorem algIndep_of_cotangent_span_algHom
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra ℂ B]
    (ψ : B →ₐ[ℂ] ℂ)
    (hht : (2 : ℕ∞) ≤ (RingHom.ker ψ.toRingHom).height)
    {x₁ x₂ : B} (hx₁ : x₁ ∈ RingHom.ker ψ.toRingHom) (hx₂ : x₂ ∈ RingHom.ker ψ.toRingHom)
    (hspan : Ideal.span ({x₁, x₂} : Set B) ⊔ (RingHom.ker ψ.toRingHom) ^ 2 =
      RingHom.ker ψ.toRingHom)
    {F : Polynomial (Polynomial ℂ)} (hF : F ≠ 0) :
    F.eval₂ (Polynomial.aeval x₁).toRingHom x₂ ≠ 0 := by
  let 𝔪 := RingHom.ker ψ.toRingHom
  have _ : 𝔪.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ψ.toRingHom fun c ↦ ⟨algebraMap ℂ B c, by simp⟩
  let R := Localization.AtPrime 𝔪
  have _ : IsDomain R := IsLocalization.isDomain_localization 𝔪.primeCompl_le_nonZeroDivisors
  have _ : IsNoetherianRing R := IsLocalization.isNoetherianRing 𝔪.primeCompl R inferInstance
  let f : B →ₐ[ℂ] R := IsScalarTower.toAlgHom ℂ B R
  have hR_ht : (2 : ℕ∞) ≤ (IsLocalRing.maximalIdeal R).height := by
    have h1 := IsLocalization.height_under 𝔪.primeCompl (A := R) (IsLocalRing.maximalIdeal R)
    rw [IsLocalization.AtPrime.under_maximalIdeal R 𝔪] at h1
    rwa [← h1]
  have hf_map : 𝔪.map f.toRingHom = IsLocalRing.maximalIdeal R :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hx₁' : f x₁ ∈ IsLocalRing.maximalIdeal R :=
    hf_map ▸ Ideal.mem_map_of_mem f.toRingHom hx₁
  have hx₂' : f x₂ ∈ IsLocalRing.maximalIdeal R :=
    hf_map ▸ Ideal.mem_map_of_mem f.toRingHom hx₂
  have hspan' : Ideal.span ({f x₁, f x₂} : Set R) ⊔ (IsLocalRing.maximalIdeal R) ^ 2 =
      IsLocalRing.maximalIdeal R := by
    have hm := congrArg (Ideal.map f.toRingHom) hspan
    rw [Ideal.map_sup, Ideal.map_span, Set.image_pair, Ideal.map_pow, hf_map] at hm
    exact hm
  intro hF0
  have hF0' : F.eval₂ (Polynomial.aeval (R := ℂ) (f x₁)).toRingHom (f x₂) = 0 := by
    have hcomp : f.toRingHom.comp (Polynomial.aeval (R := ℂ) x₁).toRingHom =
        (Polynomial.aeval (R := ℂ) (f x₁)).toRingHom := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, f, IsScalarTower.coe_toAlgHom']
        exact (IsScalarTower.algebraMap_apply ℂ B R c).symm
      · simp [f]
    have h := congrArg f.toRingHom hF0
    rw [Polynomial.hom_eval₂, hcomp, map_zero] at h
    exact h
  exact algIndep_of_span_cotangent_local hR_ht hx₁' hx₂' hspan' hF hF0'

end LocalAlgIndep

end

end AlgebraicGeometry.K3Projective

