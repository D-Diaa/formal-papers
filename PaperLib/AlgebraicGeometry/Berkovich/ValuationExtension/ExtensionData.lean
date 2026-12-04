module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ValuationExtension.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.AlgebraicGeometry.Berkovich.ValuationExtension.MinpolyBounds
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Valuation-Extension Package for Finite Extensions of Rational Function Fields

Assembles the full valuation-extension theorem `exists_valuation_extension_data`: for a field `k`,
a positive integer `d`, and a finite field extension `K / FractionRing (MvPolynomial (Fin d) k)`,
extends `(lexFlagValFrac k d).valuationSubring` to a valuation subring `V` on `K` with finite
residue degree over `k`, a free abelian group isomorphism `e : ValGroup V ≃+ (Fin d → ℤ)`, and a
uniform coordinate bound `|e γ i| ≤ C * M` for nonzero elements integral over
`MvPolynomial (Fin d) k` and controlled at infinity by `degInfSubring k d`.

## Main results

- `PaperLib.AlgebraicGeometry.CutkoskyProof.exists_valuation_extension_data`: valuation-extension
  package with finite residue degree, rank-`d` free abelian value group identification, and uniform
  coordinate bound.

## References

- S. D. Cutkosky, *Asymptotic multiplicities of graded families of ideals and linear series*,
  Adv. Math. **264** (2014), 55–113 (DOI: `10.1016/j.aim.2014.07.004`).
- F.-V. Kuhlmann, *Value groups, residue fields, and bad places of rational function fields*,
  Trans. Amer. Math. Soc. **356** (2004), no. 11, 4559–4600
  (DOI: `10.1090/S0002-9947-04-03463-4`).
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer-Verlag, Berlin, 2009
  (DOI: `10.1007/978-3-540-76878-4`).
- S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, Springer-Verlag, Berlin, 1984
  (DOI: `10.1007/978-3-642-52229-1`).
-/

open AlgebraicGeometry.CutkoskyProof

public section

universe u

namespace PaperLib.AlgebraicGeometry.CutkoskyProof

section ExtensionData

/-- Valuation-extension package for a finite extension `K` of
`FractionRing (MvPolynomial (Fin d) k)` with `0 < d`: yields a valuation subring
`V : ValuationSubring K` containing `k` (`hk`), an additive isomorphism
`e : ValGroup V ≃+ (Fin d → ℤ)`, and a constant `C ≥ 0` such that the residue field of
`(algebraValuationOfValuationSubring V hk).valuationSubring` is `FiniteDimensional k` and every
nonzero `f ∈ integralClosure (MvPolynomial (Fin d) k) K` with
`(X 0)⁻¹ ^ M * f ∈ integralClosure (degInfSubring k d) K` has valuation `γ` satisfying
`|((e γ i : ℤ) : ℝ)| ≤ C * M` for all `i : Fin d`. -/
theorem exists_valuation_extension_data (k : Type u) [Field k] (d : ℕ) (hd : 0 < d)
    (K : Type u) [Field K] [Algebra k K]
    [Algebra (MvPolynomial (Fin d) k) K]
    [Algebra (FractionRing (MvPolynomial (Fin d) k)) K]
    [IsScalarTower (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin d) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) k)) K] :
    ∃ (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V)
      (e : ValGroup V ≃+ (Fin d → ℤ)) (C : ℝ),
      0 ≤ C ∧
      FiniteDimensional k
        (IsLocalRing.ResidueField (algebraValuationOfValuationSubring V hk).valuationSubring) ∧
      ∀ (M : ℕ) {f : K}, f ≠ 0 →
        f ∈ integralClosure (MvPolynomial (Fin d) k) K →
        (algebraMap (FractionRing (MvPolynomial (Fin d) k)) K
          ((algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
            (MvPolynomial.X ⟨0, hd⟩))⁻¹)) ^ M * f ∈ integralClosure (degInfSubring k d) K →
        ∀ γ : ValGroup V,
          algebraValuationOfValuationSubring V hk f = (γ : WithTop (ValGroup V)) →
          ∀ i : Fin d, |((e γ i : ℤ) : ℝ)| ≤ C * (M : ℝ) := by
  classical
  let R := MvPolynomial (Fin d) k
  let F := FractionRing R
  let v₀ := lexFlagValFrac k d
  let V₀ : ValuationSubring F := v₀.valuationSubring
  obtain ⟨V, hVcomap⟩ := exists_valuationSubring_comap_eq (F := F) (K := K) V₀
  have hk : ∀ c : k, algebraMap k K c ∈ V := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k F K, ← ValuationSubring.mem_comap, hVcomap]
    rw [v₀.mem_valuationSubring_iff]
    by_cases hc : c = 0
    · simp [hc]
    · rw [v₀.map_algebraMap_of_ne_zero hc]
  let v := algebraValuationOfValuationSubring V hk
  have hv_subring : v.valuationSubring = V :=
    valuationSubring_algebraValuationOfValuationSubring V hk
  have hval_le_iff : ∀ x y : F, v₀ x ≤ v₀ y ↔ v (algebraMap F K x) ≤ v (algebraMap F K y) := by
    intro x y
    by_cases hx : x = 0
    · subst hx
      simp only [v₀.map_zero, map_zero, v.map_zero, top_le_iff, v₀.map_eq_top_iff, v.map_eq_top_iff,
        map_eq_zero]
    by_cases hy : y = 0
    · subst hy
      simp only [v₀.map_zero, map_zero, v.map_zero, le_top]
    have h1 : v₀ x ≤ v₀ y ↔ y / x ∈ V₀ := by
      rw [v₀.mem_valuationSubring_iff, div_eq_mul_inv, v₀.map_mul]
      obtain ⟨α, hα⟩ := v₀.toLinearValuation.exists_coe_eq_of_ne_zero hx
      obtain ⟨β, hβ⟩ := v₀.toLinearValuation.exists_coe_eq_of_ne_zero hy
      rw [v₀.toLinearValuation_apply] at hα hβ
      rw [hα, hβ, v₀.map_inv_of_eq hx hα, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_le_coe, WithTop.coe_le_coe, ← sub_eq_add_neg, sub_nonneg]
    have h2 : v (algebraMap F K x) ≤ v (algebraMap F K y) ↔
        algebraMap F K (y / x) ∈ V := by
      have hmemV : algebraMap F K (y / x) ∈ v.valuationSubring ↔ algebraMap F K (y / x) ∈ V := by
        rw [hv_subring]
      rw [← hmemV, v.mem_valuationSubring_iff, map_div₀, div_eq_mul_inv, v.map_mul]
      have hxK : algebraMap F K x ≠ 0 := (_root_.map_ne_zero _).mpr hx
      have hyK : algebraMap F K y ≠ 0 := (_root_.map_ne_zero _).mpr hy
      obtain ⟨α, hα⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero hxK
      obtain ⟨β, hβ⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero hyK
      rw [v.toLinearValuation_apply] at hα hβ
      rw [hα, hβ, v.map_inv_of_eq hxK hα, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_le_coe, WithTop.coe_le_coe, ← sub_eq_add_neg, sub_nonneg]
    rw [h1, h2, ← ValuationSubring.mem_comap, hVcomap]
  have hval_eq_iff : ∀ x y : F, v₀ x = v₀ y ↔ v (algebraMap F K x) = v (algebraMap F K y) :=
    fun x y ↦ by rw [le_antisymm_iff, le_antisymm_iff, hval_le_iff, hval_le_iff]
  have hex_x : ∀ γ : Lex (Fin d →₀ ℤ), ∃ x : F, v₀ x = (γ : WithTop _) :=
    lexFlagValFrac_surjective k d
  have hex_v : ∀ γ : Lex (Fin d →₀ ℤ), ∃ δ : ValGroup V,
      v (algebraMap F K (Classical.choose (hex_x γ))) = (δ : WithTop _) := fun γ ↦ by
    have hx : Classical.choose (hex_x γ) ≠ 0 := fun h0 ↦ by
      have hspec := Classical.choose_spec (hex_x γ)
      rw [h0, v₀.map_zero] at hspec
      exact WithTop.coe_ne_top hspec.symm
    exact v.toLinearValuation.exists_coe_eq_of_ne_zero ((_root_.map_ne_zero _).mpr hx)
  let ι₀_fun : Lex (Fin d →₀ ℤ) → ValGroup V := fun γ ↦ Classical.choose (hex_v γ)
  have hι₀_spec : ∀ (x : F) (γ : Lex (Fin d →₀ ℤ)),
      v₀ x = (γ : WithTop _) → v (algebraMap F K x) = (ι₀_fun γ : WithTop _) := by
    intro x γ hx
    have hspec1 := Classical.choose_spec (hex_x γ)
    have hspec2 := Classical.choose_spec (hex_v γ)
    exact ((hval_eq_iff x _).mp (hx.trans hspec1.symm)).trans hspec2
  let ι₀ : Lex (Fin d →₀ ℤ) →+ ValGroup V :=
    { toFun := ι₀_fun
      map_zero' := WithTop.coe_eq_coe.mp ((hι₀_spec 1 0 v₀.map_one).symm.trans (by simp))
      map_add' := fun α β ↦ by
        obtain ⟨x, hx⟩ := hex_x α
        obtain ⟨y, hy⟩ := hex_x β
        have hxy : v₀ (x * y) = ((α + β : Lex (Fin d →₀ ℤ)) : WithTop _) := by
          rw [v₀.map_mul, hx, hy, WithTop.coe_add]
        have h1 := hι₀_spec (x * y) (α + β) hxy
        rw [map_mul, v.map_mul, hι₀_spec x α hx, hι₀_spec y β hy, ← WithTop.coe_add] at h1
        exact WithTop.coe_eq_coe.mp h1.symm }
  have hι₀_inj : Function.Injective ι₀ := fun α β h ↦ by
    obtain ⟨x, hx⟩ := hex_x α
    obtain ⟨y, hy⟩ := hex_x β
    have hvxy : v (algebraMap F K x) = v (algebraMap F K y) := by
      rw [hι₀_spec x α hx, hι₀_spec y β hy]; exact congrArg WithTop.some h
    have hv₀xy := (hval_eq_iff x y).mpr hvxy
    rw [hx, hy, WithTop.coe_eq_coe] at hv₀xy
    exact hv₀xy
  have hres_fin : FiniteDimensional k (IsLocalRing.ResidueField v.valuationSubring) :=
    finiteDimensional_residueField_extension k d K V hk hVcomap hval_le_iff
  -- Step B: Finite ramification index `e_ram := Nat.card (ValGroup V ⧸ ι₀.range) ≤ [K : F]`.
  let Γ₀ : AddSubgroup (ValGroup V) := ι₀.range
  have hquot_fin : Finite (ValGroup V ⧸ Γ₀) := by
    have hcard_le : ∀ s : Finset (ValGroup V ⧸ Γ₀), s.card ≤ Module.finrank F K := by
      intro s
      have hex_rep : ∀ q : s, ∃ γ : ValGroup V,
          (QuotientAddGroup.mk γ : ValGroup V ⧸ Γ₀) = q.1 :=
        fun q ↦ QuotientAddGroup.mk_surjective q.1
      choose γrep hγrep using hex_rep
      have hex_elem : ∀ q : s, ∃ x : K, v x = (γrep q : WithTop (ValGroup V)) :=
        fun q ↦ algebraValuationOfValuationSubring_surjective V hk (γrep q)
      choose xrep hxrep using hex_elem
      have hliF : LinearIndependent F xrep := by
        refine linearIndependent_iff'.mpr fun t c hsum i hit ↦ by_contradiction fun hci ↦ ?_
        let t' := t.filter fun q ↦ c q ≠ 0
        have ht'_nonempty : t'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hit, hci⟩⟩
        have hsum' : ∑ q ∈ t', c q • xrep q = 0 := by
          rw [← hsum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : c q = 0 <;> simp [hq]
        obtain ⟨q₀, hq₀, hmin⟩ :=
          t'.exists_min_image (fun q ↦ v (c q • xrep q)) ht'_nonempty
        have hcq₀ : c q₀ ≠ 0 := (Finset.mem_filter.mp hq₀).2
        have hx₀ : xrep q₀ ≠ 0 := fun h0 ↦ by
          have := hxrep q₀; rw [h0, v.map_zero] at this; exact WithTop.coe_ne_top this.symm
        have hstrict : ∀ q ∈ t', q ≠ q₀ → v (c q₀ • xrep q₀) < v (c q • xrep q) := by
          intro q hq hne
          refine lt_of_le_of_ne (hmin q hq) fun heq ↦ hne ?_
          have hcq : c q ≠ 0 := (Finset.mem_filter.mp hq).2
          obtain ⟨α₀, hα₀⟩ := v₀.toLinearValuation.exists_coe_eq_of_ne_zero hcq₀
          obtain ⟨α, hα⟩ := v₀.toLinearValuation.exists_coe_eq_of_ne_zero hcq
          rw [v₀.toLinearValuation_apply] at hα₀ hα
          rw [Algebra.smul_def, Algebra.smul_def, v.map_mul, v.map_mul,
            hι₀_spec (c q₀) α₀ hα₀, hι₀_spec (c q) α hα, hxrep q₀, hxrep q,
            ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at heq
          have heq' : ι₀ α₀ + γrep q₀ = ι₀ α + γrep q := heq
          have hdiff : γrep q - γrep q₀ = ι₀ (α₀ - α) := by
            rw [map_sub]
            exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq'.symm)
          have hqeq : (q : ValGroup V ⧸ Γ₀) = q₀ := by
            rw [← hγrep q, ← hγrep q₀, QuotientAddGroup.eq, show -γrep q + γrep q₀ =
              -(γrep q - γrep q₀) by abel, hdiff]
            exact Γ₀.neg_mem ⟨α₀ - α, rfl⟩
          exact Subtype.ext hqeq
        have hmin_eq := v.toLinearValuation.map_sum_eq_of_lt (f := fun q ↦ c q • xrep q)
          hq₀ (smul_ne_zero hcq₀ hx₀) hstrict
        rw [hsum', v.toLinearValuation_apply, v.map_zero, eq_comm, v.toLinearValuation_apply,
          v.map_eq_top_iff] at hmin_eq
        exact smul_ne_zero hcq₀ hx₀ hmin_eq
      simpa only [Fintype.card_coe] using hliF.fintype_card_le_finrank
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hcard⟩ := Infinite.exists_subset_card_eq (ValGroup V ⧸ Γ₀) (Module.finrank F K + 1)
    have := hcard_le s
    omega
  let e_ram : ℕ := Nat.card (ValGroup V ⧸ Γ₀)
  have he_pos : 0 < e_ram := Nat.card_pos
  have hmul_mem : ∀ γ : ValGroup V, e_ram • γ ∈ Γ₀ := fun γ ↦ by
    have hq0 : e_ram • (QuotientAddGroup.mk γ : ValGroup V ⧸ Γ₀) = 0 :=
      card_nsmul_eq_zero'
    have hq0' : (QuotientAddGroup.mk (e_ram • γ) : ValGroup V ⧸ Γ₀) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul] at hq0; exact hq0
    exact (QuotientAddGroup.eq_zero_iff (e_ram • γ)).mp hq0'
  -- Step C: Construct `ψ : ValGroup V →ₗ[ℤ] (Fin d → ℤ)` and `e : ValGroup V ≃+ (Fin d → ℤ)`.
  let eqFinsupp : Lex (Fin d →₀ ℤ) ≃+ (Fin d → ℤ) := lexFinsuppToPiIntAddEquiv d
  let ψ_fun : ValGroup V → (Fin d → ℤ) := fun γ ↦
    eqFinsupp (Classical.choose (hmul_mem γ))
  have hψ_spec : ∀ (γ : ValGroup V) (α : Lex (Fin d →₀ ℤ)),
      ι₀ α = e_ram • γ → ψ_fun γ = eqFinsupp α := by
    intro γ α hα
    have hspec := Classical.choose_spec (hmul_mem γ)
    exact congrArg eqFinsupp (hι₀_inj (hspec.trans hα.symm))
  let ψ_add : ValGroup V →+ (Fin d → ℤ) :=
    { toFun := ψ_fun
      map_zero' := by rw [hψ_spec 0 0 (by simp), map_zero]
      map_add' := fun γ₁ γ₂ ↦ by
        obtain ⟨α₁, hα₁⟩ := hmul_mem γ₁
        obtain ⟨α₂, hα₂⟩ := hmul_mem γ₂
        rw [hψ_spec γ₁ α₁ hα₁, hψ_spec γ₂ α₂ hα₂,
          hψ_spec (γ₁ + γ₂) (α₁ + α₂) (by rw [map_add, hα₁, hα₂, smul_add]), map_add] }
  let ψ : ValGroup V →ₗ[ℤ] (Fin d → ℤ) := ψ_add.toIntLinearMap
  have hψ_inj : Function.Injective ψ := fun γ₁ γ₂ h ↦ by
    obtain ⟨α₁, hα₁⟩ := hmul_mem γ₁
    obtain ⟨α₂, hα₂⟩ := hmul_mem γ₂
    have h1 : eqFinsupp α₁ = eqFinsupp α₂ := by
      have := h
      change ψ_fun γ₁ = ψ_fun γ₂ at this
      rwa [hψ_spec γ₁ α₁ hα₁, hψ_spec γ₂ α₂ hα₂] at this
    have hαeq : α₁ = α₂ := eqFinsupp.injective h1
    have hsmul_eq : e_ram • γ₁ = e_ram • γ₂ := hα₁.symm.trans (hαeq ▸ hα₂)
    rcases lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
    · exact absurd hsmul_eq (nsmul_lt_nsmul_right he_pos.ne' hlt).ne
    · exact heq
    · exact absurd hsmul_eq.symm (nsmul_lt_nsmul_right he_pos.ne' hgt).ne
  have hψ_ι₀ : ∀ α : Lex (Fin d →₀ ℤ), ψ (ι₀ α) = (e_ram : ℤ) • eqFinsupp α := fun α ↦ by
    change ψ_fun (ι₀ α) = _
    rw [hψ_spec (ι₀ α) (e_ram • α) (by rw [map_nsmul]), map_nsmul, natCast_zsmul]
  let N : Submodule ℤ (Fin d → ℤ) := LinearMap.range ψ
  obtain ⟨r, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) N
  have hr_eq : r = d := by
    have hle1 : r ≤ d := by
      have h1 : Module.finrank ℤ N = r :=
        (Module.finrank_eq_card_basis bN).trans (Fintype.card_fin r)
      have h2 : Module.finrank ℤ (Fin d → ℤ) = d := Module.finrank_fin_fun ℤ
      have hle : Module.finrank ℤ N ≤ Module.finrank ℤ (Fin d → ℤ) := Submodule.finrank_le N
      omega
    have hle2 : d ≤ r := by
      let emb : (Fin d → ℤ) →ₗ[ℤ] N :=
        { toFun := fun u ↦ ⟨(e_ram : ℤ) • u, ⟨ι₀ (eqFinsupp.symm u), by
            rw [hψ_ι₀, eqFinsupp.apply_symm_apply]⟩⟩
          map_add' := fun u₁ u₂ ↦ Subtype.ext (smul_add _ _ _)
          map_smul' := fun c u ↦ Subtype.ext (smul_comm _ _ _) }
      have hemb_inj : Function.Injective emb := fun u₁ u₂ h ↦ by
        have h1 : (e_ram : ℤ) • u₁ = (e_ram : ℤ) • u₂ := congrArg Subtype.val h
        ext i
        have hi : (e_ram : ℤ) * u₁ i = (e_ram : ℤ) * u₂ i := congrFun h1 i
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr he_pos.ne') hi
      have h1 : Module.finrank ℤ N = r :=
        (Module.finrank_eq_card_basis bN).trans (Fintype.card_fin r)
      have h2 : Module.finrank ℤ (Fin d → ℤ) = d := Module.finrank_fin_fun ℤ
      have hle := LinearMap.finrank_le_finrank_of_injective hemb_inj
      omega
    exact le_antisymm hle1 hle2
  let bN' : Module.Basis (Fin d) ℤ N := bN.reindex (finCongr hr_eq)
  let e_lin : ValGroup V ≃ₗ[ℤ] (Fin d → ℤ) :=
    (LinearEquiv.ofInjective ψ hψ_inj).trans bN'.equivFun
  let e : ValGroup V ≃+ (Fin d → ℤ) := e_lin.toAddEquiv
  -- Step D: Compare `e` with `ψ` over `ℝ` via an `ℝ`-linear equivalence `B_r`.
  let A_z : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) := ψ.comp e_lin.symm.toLinearMap
  have hA_surj_q : ∀ u : Fin d → ℤ, ∃ w : Fin d → ℤ, A_z w = (e_ram : ℤ) • u := fun u ↦ by
    refine ⟨e_lin (ι₀ (eqFinsupp.symm u)), ?_⟩
    simp only [A_z, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, hψ_ι₀, eqFinsupp.apply_symm_apply]
  let A_r : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x j ↦ ∑ l : Fin d, ((A_z (Pi.single l 1) j : ℤ) : ℝ) * x l
      map_add' := fun x y ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring }
  have hAr_int : ∀ w : Fin d → ℤ, ∀ j : Fin d,
      A_r (fun l ↦ (w l : ℝ)) j = ((A_z w j : ℤ) : ℝ) := by
    intro w j
    have hw : w = ∑ l : Fin d, w l • Pi.single l (1 : ℤ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    simp only [A_r, LinearMap.coe_mk, AddHom.coe_mk, map_zsmul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_comm]
  have hAr_surj : Function.Surjective A_r := by
    intro y
    have hex_col : ∀ i : Fin d, ∃ w : Fin d → ℤ, A_z w = (e_ram : ℤ) • Pi.single i 1 :=
      fun i ↦ hA_surj_q (Pi.single i 1)
    choose wcol hwcol using hex_col
    refine ⟨fun l ↦ ∑ i : Fin d, (y i / (e_ram : ℝ)) * (wcol i l : ℝ), ?_⟩
    ext j
    have hlin : A_r (fun l ↦ ∑ i : Fin d, (y i / (e_ram : ℝ)) * (wcol i l : ℝ)) j =
        ∑ i : Fin d, (y i / (e_ram : ℝ)) * A_r (fun l ↦ (wcol i l : ℝ)) j := by
      have hvec : (fun l ↦ ∑ i : Fin d, (y i / (e_ram : ℝ)) * (wcol i l : ℝ)) =
          ∑ i : Fin d, (y i / (e_ram : ℝ)) • (fun l ↦ (wcol i l : ℝ)) := by
        ext l; simp [Finset.sum_apply]
      rw [hvec, map_sum]
      simp [Finset.sum_apply, map_smul]
    rw [hlin]
    have heR : (e_ram : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    calc ∑ i : Fin d, (y i / (e_ram : ℝ)) * A_r (fun l ↦ (wcol i l : ℝ)) j
        = ∑ i : Fin d, (y i / (e_ram : ℝ)) * ((A_z (wcol i) j : ℤ) : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hAr_int]
      _ = ∑ i : Fin d, (y i / (e_ram : ℝ)) *
            ((e_ram : ℝ) * (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hwcol i]; simp
      _ = ∑ i : Fin d, y i * (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [heR]
      _ = y j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              rw [Pi.single_eq_of_ne (Ne.symm hij)]
              simp
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
  let B_r : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofBijective A_r ⟨LinearMap.injective_iff_surjective.mpr hAr_surj, hAr_surj⟩
  let invBound : ℝ :=
    ∑ i : Fin d, ∑ j : Fin d, |B_r.symm (Pi.single j 1) i|
  let n_ext : ℕ := Module.finrank F K
  let C : ℝ := invBound * (e_ram : ℝ) * (n_ext : ℝ)
  have hC_nonneg : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨V, hk, e, C, hC_nonneg, hres_fin, ?_⟩
  intro M f hf0 hfR hfInf γ hvf i
  have hψ_bound : ∀ l : Fin d, |((ψ γ l : ℤ) : ℝ)| ≤ (e_ram : ℝ) * (n_ext : ℝ) * (M : ℝ) :=
    fun l ↦ minpoly_psi_coord_bound k d hd K V hk ι₀ hι₀_spec e_ram ψ hψ_ι₀ M hf0 hfR hfInf hvf l
  have hBe : B_r (fun l ↦ ((e γ l : ℤ) : ℝ)) = fun l ↦ ((ψ γ l : ℤ) : ℝ) := by
    ext l
    change A_r (fun j ↦ ((e γ j : ℤ) : ℝ)) l = _
    rw [hAr_int (e γ) l]
    have : A_z (e γ) = ψ γ := by simp [A_z, e]
    rw [this]
  have he_eq : (fun l ↦ ((e γ l : ℤ) : ℝ)) = B_r.symm (fun l ↦ ((ψ γ l : ℤ) : ℝ)) := by
    rw [← hBe, LinearEquiv.symm_apply_apply]
  have hdecomp : (fun l ↦ ((ψ γ l : ℤ) : ℝ)) =
      ∑ j : Fin d, ((ψ γ j : ℤ) : ℝ) • Pi.single j (1 : ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have hei : ((e γ i : ℤ) : ℝ) =
      ∑ j : Fin d, ((ψ γ j : ℤ) : ℝ) * B_r.symm (Pi.single j 1) i := by
    have h1 := congrFun he_eq i
    rw [hdecomp, map_sum] at h1
    simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] using h1
  rw [hei]
  calc |∑ j : Fin d, ((ψ γ j : ℤ) : ℝ) * B_r.symm (Pi.single j 1) i|
      ≤ ∑ j : Fin d, |((ψ γ j : ℤ) : ℝ) * B_r.symm (Pi.single j 1) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |((ψ γ j : ℤ) : ℝ)| * |B_r.symm (Pi.single j 1) i| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin d, ((e_ram : ℝ) * (n_ext : ℝ) * (M : ℝ)) * |B_r.symm (Pi.single j 1) i| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hψ_bound j) (abs_nonneg _)
    _ = (∑ j : Fin d, |B_r.symm (Pi.single j 1) i|) * ((e_ram : ℝ) * (n_ext : ℝ) * (M : ℝ)) := by
          rw [← Finset.mul_sum, mul_comm]
    _ ≤ invBound * ((e_ram : ℝ) * (n_ext : ℝ) * (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.single_le_sum
            (f := fun r : Fin d ↦ ∑ j : Fin d, |B_r.symm (Pi.single j 1) r|)
            (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    _ = C * (M : ℝ) := by dsimp only [C]; ring

end ExtensionData

end PaperLib.AlgebraicGeometry.CutkoskyProof
