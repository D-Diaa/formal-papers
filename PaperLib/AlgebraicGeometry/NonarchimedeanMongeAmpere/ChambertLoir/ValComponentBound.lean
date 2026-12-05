module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValComponentEval

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.AmplePositivity
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialFiberFormula
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Helper Lemmas for Component Bounds of `valSnapperSheaf`

Provides algebraic and sheaf-theoretic helper lemmas used to bound valuation-ring lengths on
components of the special fiber of a proper flat model.

## Main results

- `AlgebraicGeometry.ValComponentBound.valLength_le_of_inj`: monotonicity of `valLength` under
  injective `K°`-linear maps.
- `AlgebraicGeometry.ValComponentBound.injective_quotPi_of_stalk_linearIndependent`: criterion for
  injecting `(K° ⧸ π K°)^N` into a `π`-torsion module from residue-field linear independence.
- `AlgebraicGeometry.ValComponentBound.compositionSeries_linearIndependent`: constructs a linearly
  independent family in a local `κ`-algebra from a composition series and residue-field data.
- `AlgebraicGeometry.ValComponentBound.valLength_quotPi`,
  `AlgebraicGeometry.ValComponentBound.valChi_eq_valLength_sections_of_higher_vanishing`,
  `AlgebraicGeometry.ValComponentBound.fwdDiff_eulerCharThrough_eq_snapperIntersection`:
  valuation-length, Euler-characteristic, and `fwdDiff` identities.
- `AlgebraicGeometry.ValComponentBound.exists_specialFiber_lift_of_mem_topSpecialFiberPoints`,
  `AlgebraicGeometry.ValComponentBound.injective_stalk_algebraMap_model`: stalk properties of
  proper flat models at top special-fiber points.
- `AlgebraicGeometry.ValComponentBound.stalk_invertible_coord_equiv`,
  `AlgebraicGeometry.ValComponentBound.stalk_mult_compat`,
  `AlgebraicGeometry.ValComponentBound.stalk_pullback_compat`,
  `AlgebraicGeometry.ValComponentBound.stalk_tensorPowLeftSection_compat`: stalk trivialization
  compatibility lemmas for invertible sheaves.
- `AlgebraicGeometry.ValComponentBound.stalkMapLinear_tensor_surjective`: tensoring two
  stalk-surjective morphisms of `Y.Modules` remains stalk-surjective.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.ValComponentBound

section ValuationInjection

/-- Monotonicity of `valLength` under injective `K°`-linear maps of finitely presented torsion
modules. -/
theorem valLength_le_of_inj (K : Type u) [NormedField K] [IsUltrametricDist K]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module (NormedField.valuationSubring K) M₁]
    [Module (NormedField.valuationSubring K) M₂]
    (f : M₁ →ₗ[NormedField.valuationSubring K] M₂) (hf : Function.Injective f)
    (hfp₁ : Module.FinitePresentation (NormedField.valuationSubring K) M₁)
    (hfp₂ : Module.FinitePresentation (NormedField.valuationSubring K) M₂)
    (ht₁ : IsTorsion (NormedField.valuationSubring K) M₁)
    (ht₂ : IsTorsion (NormedField.valuationSubring K) M₂) :
    valLength K M₁ hfp₁ ht₁ ≤ valLength K M₂ hfp₂ ht₂ := by
  let R := NormedField.valuationSubring K
  let Q := M₂ ⧸ LinearMap.range f
  have _ : Module.Finite R M₁ := inferInstance
  have hfg : (LinearMap.range f).FG := by
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map f
  have hfpQ : Module.FinitePresentation R Q :=
    Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _)
      (by rw [Submodule.ker_mkQ]; exact hfg)
  have htQ : IsTorsion R Q :=
    isTorsion_of_surjective (LinearMap.range f).mkQ (Submodule.mkQ_surjective _) ht₂
  have hadd := valLength_add_of_shortExact K f (LinearMap.range f).mkQ hf
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
    hfp₁ hfp₂ hfpQ ht₁ ht₂ htQ
  have hnn : 0 ≤ valLength K Q hfpQ htQ := valLength_nonneg K Q hfpQ htQ
  linarith

/-- Valuation-ring `a`-cancellation injection criterion: if `ys : Fin N → P` maps through
`P →ₗ[R] A_ξ →ₗ[R] A_s` where `A_ξ` is `R`-torsion-free, `α p = 0` lifts to `π • t` in `A_ξ`,
`maximalIdeal R` kills `A_s`, and the images of `ys` in `A_s` are `κ`-linearly independent,
then `(R ⧸ π R)^N` injects `R`-linearly into any `π`-torsion module `Q`. -/
lemma injective_quotPi_of_stalk_linearIndependent (K : Type u) [NormedField K]
    [IsUltrametricDist K] {π : NormedField.valuationSubring K}
    (hπ0 : (π : K) ≠ 0)
    {P Q A_ξ A_s : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup A_ξ] [AddCommGroup A_s]
    [Module (NormedField.valuationSubring K) P]
    [Module (NormedField.valuationSubring K) Q]
    [Module (NormedField.valuationSubring K) A_ξ]
    [Module (NormedField.valuationSubring K) A_s]
    [Module (IsLocalRing.ResidueField (NormedField.valuationSubring K)) A_s]
    [IsScalarTower (NormedField.valuationSubring K)
      (IsLocalRing.ResidueField (NormedField.valuationSubring K)) A_s]
    (hπQ : ∀ q₀ : Q, π • q₀ = 0)
    (htf : ∀ (a : NormedField.valuationSubring K) (x : A_ξ), a ≠ 0 → a • x = 0 → x = 0)
    (α : P →ₗ[NormedField.valuationSubring K] Q)
    (ι_ξ : P →ₗ[NormedField.valuationSubring K] A_ξ)
    (red : A_ξ →ₗ[NormedField.valuationSubring K] A_s)
    (hmod : ∀ p : P, α p = 0 → ∃ t : A_ξ, ι_ξ p = π • t)
    (hkill : ∀ (r : NormedField.valuationSubring K) (t : A_ξ),
      r ∈ IsLocalRing.maximalIdeal (NormedField.valuationSubring K) → red (r • t) = 0)
    {N : ℕ} (ys : Fin N → P)
    (hli : LinearIndependent (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (fun i ↦ red (ι_ξ (ys i)))) :
    let R := NormedField.valuationSubring K
    let Ksub := LinearMap.range (π • LinearMap.id : (Fin N → R) →ₗ[R] (Fin N → R))
    ∃ f : ((Fin N → R) ⧸ Ksub) →ₗ[R] Q, Function.Injective f := by
  intro R Ksub
  let κ := IsLocalRing.ResidueField R
  let q : (Fin N → R) →ₗ[R] Q :=
    { toFun := fun c ↦ ∑ i : Fin N, c i • α (ys i)
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hker : Ksub ≤ LinearMap.ker q := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i : Fin N, (π * c i) • α (ys i) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_comm, mul_smul, hπQ, smul_zero]
  let f : ((Fin N → R) ⧸ Ksub) →ₗ[R] Q := Ksub.liftQ q hker
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun u hu ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective Ksub u
  have hqc : q c = 0 := by simpa [f] using hu
  by_contra hne
  have hc_not : c ∉ Ksub := fun hm ↦ hne ((Submodule.Quotient.mk_eq_zero Ksub).mpr hm)
  have hj_ex : ∃ j : Fin N, ¬ ∃ r : R, π * r = c j := by
    by_contra hall
    push Not at hall
    choose r hr using hall
    exact hc_not ⟨r, funext hr⟩
  obtain ⟨j, hj⟩ := hj_ex
  have hπ_lt_j : ‖(π : K)‖ < ‖(c j : K)‖ := by
    by_contra hle
    push Not at hle
    have hnorm_div : ‖(c j : K) / (π : K)‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hle (norm_nonneg _)
    let r : R := ⟨(c j : K) / (π : K), hnorm_div⟩
    apply hj
    refine ⟨r, Subtype.ext ?_⟩
    change (π : K) * ((c j : K) / (π : K)) = (c j : K)
    exact mul_div_cancel₀ _ hπ0
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖(c i : K)‖)
    ⟨j, Finset.mem_univ j⟩
  let a : R := c i₀
  have hπ_lt_a : ‖(π : K)‖ < ‖(a : K)‖ := lt_of_lt_of_le hπ_lt_j (hi₀_max j (Finset.mem_univ j))
  have haK0 : (a : K) ≠ 0 := fun hz ↦ by
    rw [hz, norm_zero] at hπ_lt_a
    linarith [norm_nonneg (π : K)]
  have ha0 : a ≠ 0 := fun hz ↦ haK0 (congrArg Subtype.val hz)
  let d : Fin N → R := fun i ↦ ⟨(c i : K) / (a : K), by
    change ‖(c i : K) / (a : K)‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (hi₀_max i (Finset.mem_univ i)) (norm_nonneg _)⟩
  have hcd : ∀ i : Fin N, c i = a * d i := fun i ↦ Subtype.ext (by
    change (c i : K) = (a : K) * ((c i : K) / (a : K))
    exact (mul_div_cancel₀ _ haK0).symm)
  have hdi₀ : d i₀ = 1 := Subtype.ext (div_self haK0)
  let π' : R := ⟨(π : K) / (a : K), by
    change ‖(π : K) / (a : K)‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ hπ_lt_a.le (norm_nonneg _)⟩
  have hπ_eq : π = a * π' := Subtype.ext (by
    change (π : K) = (a : K) * ((π : K) / (a : K))
    exact (mul_div_cancel₀ _ haK0).symm)
  have hπ'_max : π' ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu_unit
    have hnorm1 : ‖(π' : K)‖ = 1 := norm_unit_valuationSubring hu_unit.unit
    have hdiv_lt : ‖(π' : K)‖ < 1 := by
      change ‖(π : K) / (a : K)‖ < 1
      rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hπ_lt_a)]
      exact hπ_lt_a
    linarith
  have hα_sum : α (∑ i : Fin N, c i • ys i) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact hqc
  obtain ⟨t, ht⟩ := hmod _ hα_sum
  have ha_eq : a • (∑ i : Fin N, d i • ι_ξ (ys i) - π' • t) = 0 := by
    rw [smul_sub, Finset.smul_sum]
    have h1 : (∑ i : Fin N, a • (d i • ι_ξ (ys i))) = ι_ξ (∑ i : Fin N, c i • ys i) := by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_smul, ← hcd i]
    have h2 : a • (π' • t) = π • t := by rw [← mul_smul, ← hπ_eq]
    rw [h1, h2, ht, sub_self]
  have hrel := sub_eq_zero.mp (htf a _ ha0 ha_eq)
  have hred := congrArg red hrel
  rw [map_sum, hkill π' t hπ'_max] at hred
  have hκ_sum : ∑ i : Fin N, IsLocalRing.residue R (d i) • red (ι_ξ (ys i)) = 0 := by
    rw [← hred]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact algebraMap_smul κ (d i) (red (ι_ξ (ys i)))
  have hc0 := (linearIndependent_iff'.mp hli) Finset.univ (fun i ↦ IsLocalRing.residue R (d i))
    hκ_sum i₀ (Finset.mem_univ i₀)
  rw [hdi₀, map_one] at hc0
  exact one_ne_zero hc0

end ValuationInjection

section CompositionSeriesHelpers

private lemma compositionSeries_monotone {A : Type*} [CommRing A]
    (s : CompositionSeries (Submodule A A)) :
    ∀ {i j : Fin (s.length + 1)}, i ≤ j → s i ≤ s j := by
  intro i j hij
  rcases Nat.exists_eq_add_of_le (Fin.le_def.mp hij) with ⟨k, hk⟩
  induction k generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq; exact le_rfl
  | succ k ih =>
    have hj0 : 0 < j.1 := by omega
    let j' : Fin (s.length + 1) := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
    have hij' : i ≤ j' := Fin.le_def.mpr (by dsimp [j']; omega)
    have hstep := (s.step ⟨j.1 - 1, by omega⟩).le
    have hj_eq : (⟨j.1 - 1, by omega⟩ : Fin s.length).succ = j :=
      Fin.ext (Nat.sub_add_cancel hj0)
    have hj'_eq : (⟨j.1 - 1, by omega⟩ : Fin s.length).castSucc = j' := Fin.ext rfl
    rw [hj_eq, hj'_eq] at hstep
    exact (@ih j' hij' (by dsimp [j']; omega)).trans hstep

private lemma compositionSeries_maximalIdeal_mul_mem {A : Type*} [CommRing A] [IsLocalRing A]
    (s : CompositionSeries (Submodule A A)) (k : Fin s.length)
    {g : A} (hg_in : g ∈ s k.succ) (hg_out : g ∉ s k.castSucc) :
    (∀ r ∈ IsLocalRing.maximalIdeal A, r * g ∈ s k.castSucc) ∧
    (∀ c : A, c * g ∈ s k.castSucc → c ∈ IsLocalRing.maximalIdeal A) := by
  let J : Ideal A := Submodule.comap (LinearMap.mulLeft A g) (s k.castSucc)
  have h1 : (1 : A) ∉ J := by simpa [J] using hg_out
  have hJ_max : J.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨h1, fun K b hJK hb_not hbK ↦ ?_⟩
    have hbg_out : b * g ∉ s k.castSucc := fun hm ↦
      hb_not (by simpa [J, mul_comm b g] using hm)
    have hbg_in : b * g ∈ s k.succ := Ideal.mul_mem_left _ b hg_in
    have hcov : CovBy (s k.castSucc) (s k.succ) := s.step k
    have hlt : s k.castSucc < s k.castSucc ⊔ Ideal.span {b * g} := by
      refine lt_of_le_of_ne le_sup_left fun heq ↦ hbg_out ?_
      rw [heq]
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    have hle : s k.castSucc ⊔ Ideal.span {b * g} ≤ s k.succ :=
      sup_le hcov.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbg_in))
    have heq_top : s k.castSucc ⊔ Ideal.span {b * g} = s k.succ := by
      rcases lt_or_eq_of_le hle with hlt2 | heq2
      · exact (hcov.2 hlt hlt2).elim
      · exact heq2
    have hg_mem : g ∈ s k.castSucc ⊔ Ideal.span {b * g} := heq_top.symm ▸ hg_in
    rw [Submodule.mem_sup] at hg_mem
    obtain ⟨u, hu, _, hv, huv⟩ := hg_mem
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have h1cb : (1 - c * b) * g ∈ s k.castSucc := by
      have heq1 : (1 - c * b) * g = u := by
        have h' : u + (b * g) * c = g := huv
        linear_combination -h'
      rwa [heq1]
    have h1cb_K : 1 - c * b ∈ K := hJK (by simpa [J, mul_comm (1 - c * b) g] using h1cb)
    have hcb_K : c * b ∈ K := K.mul_mem_left c hbK
    simpa using K.add_mem h1cb_K hcb_K
  have hJ_eq : J = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal hJ_max
  refine ⟨fun r hr ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← hJ_eq] at hr
    simpa [J, mul_comm r g] using hr
  · have hcJ : c ∈ J := by simpa [J, mul_comm c g] using hc
    rwa [hJ_eq] at hcJ

/-- If `s` is a composition series of `A` of length `m`, `g : Fin m → A` picks generators
`g k ∈ s (k+1) \ s k`, `u : Fin m → Aˣ` are units, and for each `k` the family `b k : Fin (r k) → A`
has `κ`-linearly independent images in `ResidueField A`, then the combined family
`(k, j) ↦ b k j * (u k : A) * g k` is `κ`-linearly independent in `A`. -/
lemma compositionSeries_linearIndependent {κ A : Type*} [Field κ] [CommRing A] [IsLocalRing A]
    [Algebra κ A] (s : CompositionSeries (Submodule A A))
    (g : Fin s.length → A)
    (hg_in : ∀ k : Fin s.length, g k ∈ s k.succ)
    (hg_out : ∀ k : Fin s.length, g k ∉ s k.castSucc)
    (u : Fin s.length → Aˣ)
    {r : Fin s.length → ℕ}
    (b : ∀ k : Fin s.length, Fin (r k) → A)
    (hb_li : ∀ k : Fin s.length,
      LinearIndependent κ (fun j ↦ IsLocalRing.residue A (b k j))) :
    LinearIndependent κ
      (fun p : Σ k : Fin s.length, Fin (r k) ↦ b p.1 p.2 * (u p.1 : A) * g p.1) := by
  classical
  rw [linearIndependent_iff']
  intro S c hsum
  have hdesc : ∀ t : ℕ,
      ∀ k : Fin s.length, s.length - t ≤ k.1 → ∀ j : Fin (r k), ⟨k, j⟩ ∈ S → c ⟨k, j⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro k hk
      omega
    | succ t ih =>
      intro k hk j hjS
      by_cases hlt : s.length - t ≤ k.1
      · exact ih k hlt j hjS
      · have hpk : k.1 = s.length - (t + 1) := by omega
        let c_ext : (Σ k : Fin s.length, Fin (r k)) → κ := fun p ↦ if p ∈ S then c p else 0
        have hsum_all : ∑ k' : Fin s.length, ∑ j' : Fin (r k'),
            c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k') = 0 := by
          rw [← Fintype.sum_sigma']
          have hsub : (∑ p : Σ k' : Fin s.length, Fin (r k'),
              c_ext p • (b p.1 p.2 * (u p.1 : A) * g p.1)) =
              ∑ p ∈ S, c p • (b p.1 p.2 * (u p.1 : A) * g p.1) := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · exact Finset.sum_congr rfl fun p hp ↦ by simp [c_ext, hp]
            · intro p _ hp_not; simp [c_ext, hp_not]
          exact hsub.trans hsum
        have hzero_above : ∀ k' : Fin s.length, k.1 < k'.1 → ∀ j' : Fin (r k'),
            c_ext ⟨k', j'⟩ = 0 := fun k' hk' j' ↦ by
          dsimp only [c_ext]
          split_ifs with hm
          · exact ih k' (by omega) j' hm
          · rfl
        have hmem_below : ∀ k' : Fin s.length, k'.1 < k.1 →
            (∑ j' : Fin (r k'), c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k')) ∈
              s k.castSucc := by
          intro k' hk'
          refine Submodule.sum_mem _ fun j' _ ↦ ?_
          rw [Algebra.smul_def]
          refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
          have hle : s k'.succ ≤ s k.castSucc :=
            compositionSeries_monotone s (Fin.le_def.mpr (by simp [Fin.succ]; omega))
          exact hle (hg_in k')
        have hsplit : ∑ k' : Fin s.length,
            (∑ j' : Fin (r k'), c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k')) =
            (∑ k' ∈ Finset.univ.filter (fun k' : Fin s.length ↦ k'.1 < k.1),
              ∑ j' : Fin (r k'), c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k')) +
            (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • (b k j' * (u k : A) * g k)) := by
          have htop : ∀ k' : Fin s.length, k.1 < k'.1 →
              (∑ j' : Fin (r k'), c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k')) = 0 :=
            fun k' hk' ↦ Finset.sum_eq_zero fun j' _ ↦ by rw [hzero_above k' hk' j', zero_smul]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k' : Fin s.length ↦ k'.1 < k.1)]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩)]
          have hrem : ∑ k' ∈ (Finset.univ.filter (fun k' : Fin s.length ↦ ¬ k'.1 < k.1)).erase k,
              (∑ j' : Fin (r k'), c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k')) = 0 := by
            refine Finset.sum_eq_zero fun k' hk' ↦ ?_
            have hk'm := Finset.mem_erase.mp hk'
            have hk'f := (Finset.mem_filter.mp hk'm.2).2
            exact htop k' (lt_of_le_of_ne (not_lt.mp hk'f) (Fin.val_ne_of_ne hk'm.1).symm)
          rw [hrem, add_zero]
        rw [hsplit] at hsum_all
        have hbelow_sum : (∑ k' ∈ Finset.univ.filter (fun k' : Fin s.length ↦ k'.1 < k.1),
            ∑ j' : Fin (r k'), c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k')) ∈ s k.castSucc :=
          Submodule.sum_mem _ fun k' hk' ↦ hmem_below k' (Finset.mem_filter.mp hk').2
        have hk_sum_mem : (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • (b k j' * (u k : A) * g k)) ∈
            s k.castSucc := by
          have heq : (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • (b k j' * (u k : A) * g k)) =
              -(∑ k' ∈ Finset.univ.filter (fun k' : Fin s.length ↦ k'.1 < k.1),
                ∑ j' : Fin (r k'), c_ext ⟨k', j'⟩ • (b k' j' * (u k' : A) * g k')) :=
            eq_neg_of_add_eq_zero_right hsum_all
          rw [heq]
          exact Submodule.neg_mem _ hbelow_sum
        have hfac : (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • b k j') * (u k : A) * g k ∈
            s k.castSucc := by
          have heq : (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • b k j') * (u k : A) * g k =
              ∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • (b k j' * (u k : A) * g k) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def]
            ring
          rwa [heq]
        have hmax_mem : (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • b k j') * (u k : A) ∈
            IsLocalRing.maximalIdeal A :=
          (compositionSeries_maximalIdeal_mul_mem s k (hg_in k) (hg_out k)).2 _ hfac
        have hmax_mem' : (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • b k j') ∈
            IsLocalRing.maximalIdeal A := by
          have h1 := Ideal.mul_mem_right (((u k)⁻¹ : Aˣ) : A) _ hmax_mem
          simpa [mul_assoc] using h1
        have hres0 : ∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • IsLocalRing.residue A (b k j') = 0 := by
          have h0 : IsLocalRing.residue A (∑ j' : Fin (r k), c_ext ⟨k, j'⟩ • b k j') = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmax_mem'
          rw [map_sum] at h0
          have hres_eq : ∀ x : κ,
              IsLocalRing.residue A (algebraMap κ A x) =
                algebraMap κ (IsLocalRing.ResidueField A) x := fun _ ↦ rfl
          simpa only [Algebra.smul_def, map_mul, hres_eq] using h0
        have hc_j := (linearIndependent_iff'.mp (hb_li k)) Finset.univ
          (fun j' ↦ c_ext ⟨k, j'⟩) hres0 j (Finset.mem_univ j)
        simpa [c_ext, hjS] using hc_j
  intro p hpS
  exact hdesc s.length p.1 (by simp) p.2 hpS

end CompositionSeriesHelpers

section ValLengthAndEulerHelpers

lemma valLength_quotPi (K : Type u) [NormedField K] [IsUltrametricDist K]
    {π : NormedField.valuationSubring K} (hπ0 : π ≠ 0) (N : ℕ) :
    let R := NormedField.valuationSubring K
    let Ksub : Submodule R (Fin N → R) := LinearMap.range (π • LinearMap.id)
    have hfp : Module.FinitePresentation R ((Fin N → R) ⧸ Ksub) := by
      refine Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective Ksub) ?_
      dsimp only [Ksub]
      rw [Submodule.ker_mkQ, ← Submodule.map_top]
      exact Module.Finite.fg_top.map _
    have ht : ValLength.IsTorsion R ((Fin N → R) ⧸ Ksub) := by
      rw [ValLength.isTorsion_iff]
      refine ⟨π, hπ0, fun u ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Ksub u
      change Ksub.mkQ (π • x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    valLength K ((Fin N → R) ⧸ Ksub) hfp ht = (-Real.log ‖(π : K)‖) * (N : ℝ) := by
  classical
  intro R Ksub hfp ht
  induction N with
  | zero =>
    have _ : Subsingleton ((Fin 0 → R) ⧸ Ksub) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Ksub a
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective Ksub b
      have hxy : x = y := funext fun i ↦ Fin.elim0 i
      rw [hxy]
    rw [valLength_subsingleton, Nat.cast_zero, mul_zero]
  | succ N ih =>
    let KsubN : Submodule R (Fin N → R) := LinearMap.range (π • LinearMap.id)
    have hfpN : Module.FinitePresentation R ((Fin N → R) ⧸ KsubN) := by
      refine Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective KsubN) ?_
      dsimp only [KsubN]
      rw [Submodule.ker_mkQ, ← Submodule.map_top]
      exact Module.Finite.fg_top.map _
    have htN : ValLength.IsTorsion R ((Fin N → R) ⧸ KsubN) := by
      rw [ValLength.isTorsion_iff]
      refine ⟨π, hπ0, fun u ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective KsubN u
      change KsubN.mkQ (π • x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    let Q1 := R ⧸ Ideal.span {π}
    have hfp1 : Module.FinitePresentation R Q1 :=
      Module.finitePresentation_of_surjective (Ideal.span {π}).mkQ
        (Ideal.span {π}).mkQ_surjective
        (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span (Set.finite_singleton π))
    have ht1 : ValLength.IsTorsion R Q1 := ValLength.isTorsion_quotient_span_singleton hπ0
    let ι0 : (Fin N → R) →ₗ[R] (Fin (N + 1) → R) :=
      { toFun := fun x ↦ Fin.snoc x 0
        map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        map_smul' := fun r x ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i <;> simp [smul_eq_mul] }
    have hι0_le : KsubN ≤ Submodule.comap ι0 Ksub := by
      rintro x ⟨y, rfl⟩
      refine ⟨Fin.snoc y 0, ?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [ι0]
      · intro j; simp [ι0]
    let f : ((Fin N → R) ⧸ KsubN) →ₗ[R] ((Fin (N + 1) → R) ⧸ Ksub) :=
      KsubN.mapQ Ksub ι0 hι0_le
    let evLast : (Fin (N + 1) → R) →ₗ[R] R := LinearMap.proj (Fin.last N)
    have hev_le : Ksub ≤ Submodule.comap evLast (Ideal.span {π}) := by
      rintro x ⟨y, rfl⟩
      rw [Submodule.mem_comap, Ideal.mem_span_singleton]
      exact ⟨y (Fin.last N), rfl⟩
    let g : ((Fin (N + 1) → R) ⧸ Ksub) →ₗ[R] Q1 :=
      Ksub.mapQ (Ideal.span {π}) evLast hev_le
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective KsubN u
      have hx_mem : Fin.snoc x 0 ∈ Ksub := by
        change Ksub.mkQ (ι0 x) = 0 at hu
        exact (Submodule.Quotient.mk_eq_zero Ksub).mp hu
      obtain ⟨y, hy⟩ := hx_mem
      have hyN : π • (fun j : Fin N ↦ y j.castSucc) = x := by
        funext j
        simpa [Fin.snoc_castSucc] using congrFun hy j.castSucc
      exact (Submodule.Quotient.mk_eq_zero KsubN).mpr ⟨fun j ↦ y j.castSucc, hyN⟩
    have hg_surj : Function.Surjective g := by
      intro q
      obtain ⟨r, rfl⟩ := (Ideal.span {π}).mkQ_surjective q
      refine ⟨Ksub.mkQ (Fin.snoc 0 r), ?_⟩
      change (Ideal.span {π}).mkQ (evLast (Fin.snoc 0 r)) = _
      simp [evLast]
    have hex : LinearMap.range f = LinearMap.ker g := by
      ext u
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Ksub u
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective KsubN v
        have hdiff : x - Fin.snoc y 0 ∈ Ksub := by
          have hv' : Ksub.mkQ (ι0 y) = Ksub.mkQ x := hv
          rw [← Submodule.Quotient.mk_eq_zero Ksub, ← Submodule.mkQ_apply, map_sub]
          change Ksub.mkQ x - Ksub.mkQ (ι0 y) = 0
          rw [hv', sub_self]
        obtain ⟨z, hz⟩ := hdiff
        have hz_last := congrFun hz (Fin.last N)
        simp only [Pi.sub_apply, Fin.snoc_last, sub_zero] at hz_last
        change (Ideal.span {π}).mkQ (x (Fin.last N)) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact ⟨z (Fin.last N), hz_last.symm⟩
      · intro hx
        change (Ideal.span {π}).mkQ (x (Fin.last N)) = 0 at hx
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
        obtain ⟨c, hc⟩ := hx
        let y : Fin N → R := fun j ↦ x j.castSucc
        refine ⟨KsubN.mkQ y, ?_⟩
        change Ksub.mkQ (ι0 y) = Ksub.mkQ x
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨Fin.snoc 0 (-c), ?_⟩
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [ι0, hc, smul_eq_mul, mul_neg]
        · intro j; simp [ι0, y]
    rw [valLength_add_of_shortExact K f g hf_inj hg_surj hex hfpN hfp hfp1 htN ht ht1,
      ih, valLength_quotient_span_singleton K hπ0, Nat.cast_succ, mul_add, mul_one]

lemma fwdDiff_shift (f : ℕ → ℝ) (k₀ k n : ℕ) :
    fwdDiff (fun m ↦ f (m + k₀)) k n = fwdDiff f k (n + k₀) := by
  induction k generalizing n with
  | zero => simp [fwdDiff_zero]
  | succ k ih =>
    rw [fwdDiff_succ, fwdDiff_succ, ih (n + 1), ih n, Nat.add_right_comm]

lemma valChi_eq_valLength_sections_of_higher_vanishing
    (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [CompactSpace 𝒳] (𝒢 : 𝒳.Modules)
    (hcoh : ∀ q : ℕ, Module.IsCoherent (NormedField.valuationSubring K)
      (Scheme.Modules.Cohomology 𝒢 q))
    (ht : ValEuler.IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒢)
    (hvan : ∀ q : ℕ, 0 < q → Subsingleton (Scheme.Modules.Cohomology 𝒢 q)) :
    let R := NormedField.valuationSubring K
    let e0 := Scheme.Modules.cohomologyZeroBaseLinearEquiv R 𝒳 𝒢
    have _ : Module.FinitePresentation R (Scheme.Modules.Cohomology 𝒢 0) :=
      (hcoh 0).toFinitePresentation
    have hfp0 : Module.FinitePresentation R Γ(𝒢, ⊤) :=
      Module.finitePresentation_of_surjective e0.toLinearMap e0.surjective
        (by rw [LinearMap.ker_eq_bot.mpr e0.injective]; exact Submodule.fg_bot)
    have ht0 : ValLength.IsTorsion R Γ(𝒢, ⊤) :=
      ValLength.isTorsion_of_linearEquiv e0 (ValEuler.isBaseTorsion_cohomology ht 0)
    ValEuler.valChi K 𝒳 𝒢 hcoh ht = valLength K Γ(𝒢, ⊤) hfp0 ht0 := by
  intro R e0 hfp_c0 hfp0 ht0
  rw [ValEuler.valChi_def]
  have hsum : ∑ q ∈ Finset.range (ValEuler.cechCoverCount 𝒳 + 1),
      (-1 : ℝ) ^ q * valLength K (Scheme.Modules.Cohomology 𝒢 q)
        (hcoh q).toFinitePresentation (ValEuler.isBaseTorsion_cohomology ht q) =
      (-1 : ℝ) ^ 0 * valLength K (Scheme.Modules.Cohomology 𝒢 0)
        (hcoh 0).toFinitePresentation (ValEuler.isBaseTorsion_cohomology ht 0) := by
    refine Finset.sum_eq_single 0 (fun q _ hq0 ↦ ?_) (fun hnot ↦ ?_)
    · have _ : Subsingleton (Scheme.Modules.Cohomology 𝒢 q) :=
        hvan q (Nat.pos_of_ne_zero hq0)
      rw [valLength_subsingleton, mul_zero]
    · exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  rw [hsum, pow_zero, one_mul]
  exact valLength_eq_of_linearEquiv K e0 hfp_c0 hfp0
    (ValEuler.isBaseTorsion_cohomology ht 0) ht0

lemma fwdDiff_eulerCharThrough_eq_snapperIntersection
    (κ : Type u) [Field κ] {V : Scheme.{u}} [V.Over (Spec (.of κ))]
    [IsProper (V ↘ Spec (.of κ))] {d : ℕ}
    (hd : topologicalKrullDim V ≤ (d : WithBot ℕ∞)) (A : InvertibleSheaf V) :
    ∀ m : ℕ,
      fwdDiff (fun n ↦
          ((LineBundleClass.eulerCharThrough κ d (LineBundleClass.mk A ^ n) : ℤ) : ℝ)) d m =
        (snapperIntersection κ d (fun _ ↦ A) : ℝ) := by
  have _ : IsNoetherian V :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of κ))
  have _ : (𝟙_ V.Modules).IsCoherent := inferInstance
  let φ : ℕ → ℕ → ℤ := fun k m ↦
    snapperSheaf κ d k ((A.npow m).obj ⊗ 𝟙_ V.Modules) (fun _ ↦ A)
  have htop_eq : ∀ m : ℕ, φ d m = snapperIntersection κ d (fun _ ↦ A) := fun m ↦ by
    dsimp only [φ]
    rw [snapperSheaf_tensor_left κ hd hd (A.npow m) (𝟙_ V.Modules) (fun _ ↦ A),
      snapperSheaf_unit_eq_snapperIntersection]
  have hstep : ∀ n m : ℕ, φ (n + 1) (m + 1) = φ n (m + 1) - φ n m := fun n m ↦ by
    dsimp only [φ]
    rw [snapperSheaf_succ κ d n ((A.npow (m + 1)).obj ⊗ 𝟙_ V.Modules) (fun _ ↦ A)]
    have hmk : LineBundleClass.mk (A.dual.tensorProduct (A.npow (m + 1))) =
        LineBundleClass.mk (A.npow m) := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, InvertibleSheaf.mk_npow,
        InvertibleSheaf.mk_npow, pow_succ']
      simp only [← mul_assoc, inv_mul_cancel, one_mul]
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    have eF : A.dual.obj ⊗ ((A.npow (m + 1)).obj ⊗ 𝟙_ V.Modules) ≅
        (A.npow m).obj ⊗ 𝟙_ V.Modules :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso ((InvertibleSheaf.tensorProductObjIso A.dual _).symm ≪≫ eL) (𝟙_ V.Modules)
    rw [snapperSheaf_congr_iso κ d n eF]
    rfl
  have hφ0 : ∀ m : ℕ,
      φ 0 m = LineBundleClass.eulerCharThrough κ d (LineBundleClass.mk A ^ m) := fun m ↦ by
    dsimp only [φ]
    rw [snapperSheaf_def]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [Finset.eq_empty_of_isEmpty]
    rw [huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty]
    have e : 𝟙_ V.Modules ⊗ ((A.npow m).obj ⊗ 𝟙_ V.Modules) ≅ (A.npow m).obj :=
      λ_ _ ≪≫ ρ_ _
    have h1 : (1 : LineBundleClass V) = LineBundleClass.mk (InvertibleSheaf.trivial V) :=
      LineBundleClass.mk_trivial.symm
    rw [h1, eulerCharTensorClass_mk,
      ← InvertibleSheaf.mk_npow A m, LineBundleClass.eulerCharThrough_mk]
    exact Scheme.Modules.eulerCharBelow_congr κ
      (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit V) _ ≪≫ e) (d + 1)
  have hfwd : ∀ k m : ℕ,
      fwdDiff (fun n ↦
          ((LineBundleClass.eulerCharThrough κ d (LineBundleClass.mk A ^ n) : ℤ) : ℝ)) k m =
        (φ k (m + k) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [fwdDiff_zero, Nat.add_zero, hφ0 m]
    | succ k ih =>
      intro m
      rw [fwdDiff_succ, ih (m + 1), ih m]
      have hs := congrArg (Int.cast (R := ℝ)) (hstep k (m + k))
      push_cast at hs
      have heq1 : m + 1 + k = m + k + 1 := by omega
      have heq2 : m + (k + 1) = m + k + 1 := by omega
      rw [heq1, heq2, hs]
  intro m
  rw [hfwd d m, htop_eq (m + d)]

lemma eulerCharThrough_eq_finrank_sections_of_higher_vanishing
    (κ : Type u) [Field κ] {V : Scheme.{u}} [V.Over (Spec (.of κ))]
    (d : ℕ) (A : InvertibleSheaf V) (n : ℕ)
    (hvan : ∀ q : ℕ, 0 < q → Subsingleton (Scheme.Modules.Cohomology (A.npow n).obj q)) :
    LineBundleClass.eulerCharThrough κ d (LineBundleClass.mk A ^ n) =
      (Module.finrank κ Γ((A.npow n).obj, ⊤) : ℤ) := by
  rw [LineBundleClass.eulerCharThrough_def]
  have hsum : ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q *
      ((PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank κ q
        (LineBundleClass.mk A ^ n) : ℕ) : ℤ) =
      (-1 : ℤ) ^ 0 * ((PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank κ 0
        (LineBundleClass.mk A ^ n) : ℕ) : ℤ) := by
    refine Finset.sum_eq_single 0 (fun q _ hq0 ↦ ?_) (fun hnot ↦ ?_)
    · have _ : Subsingleton (Scheme.Modules.Cohomology (A.npow n).obj q) :=
        hvan q (Nat.pos_of_ne_zero hq0)
      rw [← InvertibleSheaf.mk_npow A n,
        PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_mk,
        Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    · exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  rw [hsum, pow_zero, one_mul, ← InvertibleSheaf.mk_npow A n,
    PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_mk,
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv κ V (A.npow n).obj).finrank_eq]

end ValLengthAndEulerHelpers

section ModelStalkHelpers

lemma exists_specialFiber_lift_of_mem_topSpecialFiberPoints
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ξ : 𝒳} (hmem : ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳) :
    ∃ z : specialFiber (NormedField.valuationSubring K) 𝒳,
      specialFiberFst (NormedField.valuationSubring K) 𝒳 z = ξ ∧ IsMax z := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let 𝒳s := specialFiber R 𝒳
  let fst : 𝒳s ⟶ 𝒳 := specialFiberFst R 𝒳
  let snd : 𝒳s ⟶ Spec (.of κ) := specialFiberSnd R 𝒳
  have hpb_s : IsPullback fst snd p𝒳 iκ := IsPullback.of_hasPullback p𝒳 iκ
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst := MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
  have hξ := closedPoint_of_mem_topSpecialFiberPoints h𝒳 hmem
  have hmax := maximal_of_mem_topSpecialFiberPoints h𝒳 hmem
  have hrange : Set.range fst = {w : 𝒳 | p𝒳 w = IsLocalRing.closedPoint R} := by
    rw [show fst = pullback.fst p𝒳 iκ from rfl, Scheme.Pullback.range_fst]
    ext w
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx⟩
      have hbot : x.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right x.isPrime.ne_top
      rw [← hx]
      apply PrimeSpectrum.ext
      ext r
      change IsLocalRing.residue R r ∈ x.asIdeal ↔ r ∈ IsLocalRing.maximalIdeal R
      rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]
    · intro hw
      refine ⟨IsLocalRing.closedPoint κ, ?_⟩
      rw [hw]
      apply PrimeSpectrum.ext
      ext r
      have hbot : (IsLocalRing.closedPoint κ).asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint κ).isPrime.ne_top
      change IsLocalRing.residue R r ∈ (IsLocalRing.closedPoint κ).asIdeal ↔
        r ∈ IsLocalRing.maximalIdeal R
      rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]
  have hξ_mem : ξ ∈ Set.range fst := hrange.symm ▸ hξ
  obtain ⟨z, hz⟩ := hξ_mem
  refine ⟨z, hz, fun w hle ↦ ?_⟩
  have hsp : w ⤳ z := Scheme.le_iff_specializes.mp hle
  have hsp_𝒳 : fst w ⤳ fst z := hsp.map fst.continuous
  have hle_𝒳 : fst z ≤ fst w := Scheme.le_iff_specializes.mpr hsp_𝒳
  have hw_closed : p𝒳 (fst w) = IsLocalRing.closedPoint R := by
    have hmem_range : fst w ∈ Set.range fst := ⟨w, rfl⟩
    rwa [hrange] at hmem_range
  have hback_𝒳 : fst w ≤ fst z := hz.symm ▸ hmax.2 hw_closed (hz.symm ▸ hle_𝒳)
  have hsp_back : fst z ⤳ fst w := Scheme.le_iff_specializes.mp hback_𝒳
  have hsp_s_back : z ⤳ w := fst.isClosedEmbedding.isInducing.specializes_iff.mp hsp_back
  exact Scheme.le_iff_specializes.mpr hsp_s_back

lemma injective_stalk_algebraMap_model
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ξ : 𝒳) :
    let R := NormedField.valuationSubring K
    (∀ (a : R) (x : 𝒳.presheaf.stalk ξ), a ≠ 0 → a • x = 0 → x = 0) := by
  intro R
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsDomain (𝒳.presheaf.stalk ξ) := .of_bot_isPrime _
  have hspec :
      Spec.map (CommRingCat.ofHom (algebraMap R 𝒳.functionField) ≫ j.functionFieldMap) =
        Spec.map (CommRingCat.ofHom ((algebraMap K X.functionField).comp R.subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc, h𝒳.isPullback.w,
      ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
      NormedField.specValuationSubringMap_def, ← Spec.map_comp]
    rfl
  have hff_compat : ∀ c : R,
      j.functionFieldMap (algebraMap R 𝒳.functionField c) =
        algebraMap K X.functionField (c : K) :=
    fun c ↦ ConcreteCategory.congr_hom (Spec.map_injective hspec) c
  have hstalk_sp : ∀ c : R,
      𝒳.presheaf.stalkSpecializes (genericPoint_specializes ξ)
          (algebraMap R (𝒳.presheaf.stalk ξ) c) =
        algebraMap R 𝒳.functionField c := fun c ↦ by
    rw [Scheme.algebraMap_stalk_eq_baseRingToStalk,
      Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToStalk_apply, Scheme.baseRingToFunctionField_apply]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply 𝒳.presheaf trivial
      (genericPoint_specializes ξ) _
  have hinj_R : Function.Injective (algebraMap R (𝒳.presheaf.stalk ξ)) := by
    intro a b hab
    have h1 := congrArg (𝒳.presheaf.stalkSpecializes (genericPoint_specializes ξ)) hab
    rw [hstalk_sp, hstalk_sp] at h1
    have h2 := congrArg j.functionFieldMap h1
    rw [hff_compat, hff_compat] at h2
    exact Subtype.ext (RingHom.injective (algebraMap K X.functionField) h2)
  intro a x ha0 hax
  rw [Algebra.smul_def, mul_eq_zero] at hax
  rcases hax with ha_eq0 | hx0
  · exact absurd (hinj_R (ha_eq0.trans (map_zero _).symm)) ha0
  · exact hx0

end ModelStalkHelpers

section StalkCoordinateCompat

lemma stalk_invertible_coord_equiv {Y : Scheme.{u}} (L : InvertibleSheaf Y) (x : Y) :
    Nonempty (L.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x) := by
  obtain ⟨eL⟩ := ValPositivity.stalk_invertible_linearEquiv L x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := (𝟙_ Y.Modules).moduleSectionStalk η
  have _ := (𝟙_ Y.Modules).isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have _ := (𝟙_ Y.Modules).isLocalizedModule_germₗ η hU
  let eU : (𝟙_ Y.Modules).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x :=
    IsLocalizedModule.mapEquiv (hU.primeIdealOf η).asIdeal.primeCompl
      ((𝟙_ Y.Modules).germₗ η) (Algebra.linearMap Γ(Y, U) (Y.presheaf.stalk x))
      (Y.presheaf.stalk x) (LinearEquiv.refl Γ(Y, U) Γ(Y, U))
  exact ⟨eL.trans eU⟩

lemma stalk_iso_compat {Y : Scheme.{u}} {M N : Y.Modules} (x : Y)
    (eM : M.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eN : N.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (φ : M ≅ N) :
    ∃ u : (Y.presheaf.stalk x)ˣ, ∀ m : M.presheaf.stalk x,
      eN (stalkMapLinear x φ.hom m) = (u : Y.presheaf.stalk x) * eM m := by
  let equivφ : M.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] N.presheaf.stalk x :=
    LinearEquiv.ofLinearMap (stalkMapLinear x φ.hom) (stalkMapLinear x φ.inv)
      (by rw [ValLocalizationEval.stalkMapLinear_comp, φ.inv_hom_id,
        ValLocalizationEval.stalkMapLinear_id])
      (by rw [ValLocalizationEval.stalkMapLinear_comp, φ.hom_inv_id,
        ValLocalizationEval.stalkMapLinear_id])
  let ψ : Y.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x :=
    eM.symm.trans (equivφ.trans eN)
  have h1 : ψ 1 * ψ.symm 1 = 1 := by
    have hsm : ψ (ψ.symm 1 • (1 : Y.presheaf.stalk x)) = ψ.symm 1 • ψ 1 := ψ.map_smul _ _
    rw [smul_eq_mul, mul_one, ψ.apply_symm_apply, smul_eq_mul, mul_comm] at hsm
    exact hsm.symm
  let u : (Y.presheaf.stalk x)ˣ := ⟨ψ 1, ψ.symm 1, h1, (mul_comm _ _).trans h1⟩
  refine ⟨u, fun m ↦ ?_⟩
  have hm : ψ (eM m) = eN (stalkMapLinear x φ.hom m) := by
    change eN (equivφ (eM.symm (eM m))) = eN (stalkMapLinear x φ.hom m)
    rw [eM.symm_apply_apply]
    rfl
  rw [← hm]
  have hsm : ψ (eM m • (1 : Y.presheaf.stalk x)) = eM m • ψ 1 := ψ.map_smul _ _
  rw [smul_eq_mul, mul_one, smul_eq_mul] at hsm
  exact hsm.trans (mul_comm (eM m) (ψ 1))

lemma isUnit_stalk_coord_of_mem_nonvanishingLocus {Y : Scheme.{u}}
    (L : InvertibleSheaf Y) (x : Y)
    (eL : L.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    {U : Y.Opens} (hxU : x ∈ U) (s : Γ(L.obj, U))
    (hx_nv : x ∈ L.obj.nonvanishingLocus s) :
    IsUnit (eL (L.obj.presheaf.germ U x hxU s)) := by
  obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  let W : Y.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let iWU : W ⟶ U := homOfLE inf_le_left
  let iWV : W ⟶ V := homOfLE inf_le_right
  let sW : Γ(L.obj, W) := L.obj.presheaf.map iWU.op s
  let c : Γ(Y, W) := Scheme.Modules.trivializationCoordinate L.obj tr iWV sW
  have hnv : W ⊓ L.obj.nonvanishingLocus s = Y.basicOpen c :=
    (Scheme.Modules.nonvanishingLocus_map (M := L.obj) iWU s).symm.trans
      (Scheme.Modules.nonvanishingLocus_eq_basicOpen tr iWV sW)
  have hx_basic : x ∈ Y.basicOpen c := (SetLike.ext_iff.mp hnv x).mp ⟨hxW, hx_nv⟩
  have hc_unit : IsUnit (Y.presheaf.germ W x hxW c) :=
    (Scheme.mem_basicOpen Y c x hxW).mp hx_basic
  let gW : Γ(L.obj, W) :=
    L.obj.presheaf.map iWV.op (Scheme.Modules.trivializationGenerator L.obj tr)
  have hsW : sW = c • gW :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj tr iWV sW
  have hgerm_eq : L.obj.presheaf.germ U x hxU s =
      Y.presheaf.germ W x hxW c • L.obj.presheaf.germ W x hxW gW := by
    have hres : L.obj.presheaf.germ U x hxU s = L.obj.presheaf.germ W x hxW sW :=
      (ConcreteCategory.congr_hom (L.obj.presheaf.germ_res iWU x hxW) s).symm
    rw [hres, hsW, L.obj.germ_smul]
  have hcoord : eL (L.obj.presheaf.germ U x hxU s) =
      Y.presheaf.germ W x hxW c * eL (L.obj.presheaf.germ W x hxW gW) := by
    rw [hgerm_eq, eL.map_smul, smul_eq_mul]
  have hgen_surj : ∀ m : L.obj.presheaf.stalk x,
      ∃ r : Y.presheaf.stalk x, r • L.obj.presheaf.germ W x hxW gW = m := by
    intro m
    obtain ⟨U', hxU', t', rfl⟩ := L.obj.presheaf.exists_germ_eq m
    let W' : Y.Opens := W ⊓ U'
    have hxW' : x ∈ W' := ⟨hxW, hxU'⟩
    let jW : W' ⟶ W := homOfLE inf_le_left
    let jU' : W' ⟶ U' := homOfLE inf_le_right
    let jV : W' ⟶ V := jW ≫ iWV
    let d : Γ(Y, W') :=
      Scheme.Modules.trivializationCoordinate L.obj tr jV (L.obj.presheaf.map jU'.op t')
    have ht' : L.obj.presheaf.map jU'.op t' =
        d • L.obj.presheaf.map jV.op (Scheme.Modules.trivializationGenerator L.obj tr) :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj tr jV _
    refine ⟨Y.presheaf.germ W' x hxW' d, ?_⟩
    have hres_g : L.obj.presheaf.germ W x hxW gW =
        L.obj.presheaf.germ W' x hxW'
          (L.obj.presheaf.map jV.op (Scheme.Modules.trivializationGenerator L.obj tr)) := by
      dsimp only [gW, jV]
      rw [op_comp, Functor.map_comp_apply,
        ← TopCat.Presheaf.germ_res_apply L.obj.presheaf jW x hxW' _]
    have hres_t' : L.obj.presheaf.germ U' x hxU' t' =
        L.obj.presheaf.germ W' x hxW' (L.obj.presheaf.map jU'.op t') :=
      (ConcreteCategory.congr_hom (L.obj.presheaf.germ_res jU' x hxW') t').symm
    rw [hres_g, hres_t', ht', L.obj.germ_smul]
  obtain ⟨r, hr⟩ := hgen_surj (eL.symm 1)
  have h1 : r * eL (L.obj.presheaf.germ W x hxW gW) = 1 := by
    have hr' := congrArg eL hr
    rw [eL.map_smul, smul_eq_mul, eL.apply_symm_apply] at hr'
    exact hr'
  have hg_unit : IsUnit (eL (L.obj.presheaf.germ W x hxW gW)) :=
    (Units.mkOfMulEqOne _ r ((mul_comm _ r).trans h1)).isUnit
  rw [hcoord]
  exact hc_unit.mul hg_unit

lemma stalk_mult_compat {Y : Scheme.{u}} (L₁ L₂ : InvertibleSheaf Y) (x : Y)
    (e₁ : L₁.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (e₂ : L₂.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (e₁₂ : (L₁.tensorProduct L₂).obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      Y.presheaf.stalk x) :
    ∃ u : (Y.presheaf.stalk x)ˣ, ∀ {U : Y.Opens} (hxU : x ∈ U)
      (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)),
      e₁₂ ((L₁.tensorProduct L₂).obj.presheaf.germ U x hxU
          (InvertibleSheaf.tmulSection L₁ L₂ U s₁ s₂)) =
        e₁ (L₁.obj.presheaf.germ U x hxU s₁) * e₂ (L₂.obj.presheaf.germ U x hxU s₂) *
          (u : Y.presheaf.stalk x) := by
  obtain ⟨V₁, t₁, hx₁⟩ := Scheme.Modules.exists_mem_trivialization L₁.obj x
  obtain ⟨V₂, t₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization L₂.obj x
  let V := V₁ ⊓ V₂
  have hxV : x ∈ V := ⟨hx₁, hx₂⟩
  let iV₁ : V ⟶ V₁ := homOfLE inf_le_left
  let iV₂ : V ⟶ V₂ := homOfLE inf_le_right
  let g₁ : Γ(L₁.obj, V) :=
    L₁.obj.presheaf.map iV₁.op (Scheme.Modules.trivializationGenerator L₁.obj t₁)
  let g₂ : Γ(L₂.obj, V) :=
    L₂.obj.presheaf.map iV₂.op (Scheme.Modules.trivializationGenerator L₂.obj t₂)
  have hnv₁ : x ∈ L₁.obj.nonvanishingLocus g₁ := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨hxV, hx₁⟩
  have hnv₂ : x ∈ L₂.obj.nonvanishingLocus g₂ := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨hxV, hx₂⟩
  have hnv₁₂ : x ∈ (L₁.tensorProduct L₂).obj.nonvanishingLocus
      (InvertibleSheaf.tmulSection L₁ L₂ V g₁ g₂) := by
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
    exact ⟨hnv₁, hnv₂⟩
  have hu₁ := isUnit_stalk_coord_of_mem_nonvanishingLocus L₁ x e₁ hxV g₁ hnv₁
  have hu₂ := isUnit_stalk_coord_of_mem_nonvanishingLocus L₂ x e₂ hxV g₂ hnv₂
  have hu₁₂ := isUnit_stalk_coord_of_mem_nonvanishingLocus (L₁.tensorProduct L₂) x e₁₂
    hxV (InvertibleSheaf.tmulSection L₁ L₂ V g₁ g₂) hnv₁₂
  let u : (Y.presheaf.stalk x)ˣ := hu₁₂.unit * (hu₁.unit * hu₂.unit)⁻¹
  refine ⟨u, fun {U} hxU s₁ s₂ ↦ ?_⟩
  let W := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let iWU : W ⟶ U := homOfLE inf_le_left
  let iWV : W ⟶ V := homOfLE inf_le_right
  let iWV₁ : W ⟶ V₁ := iWV ≫ iV₁
  let iWV₂ : W ⟶ V₂ := iWV ≫ iV₂
  let a₁ : Γ(Y, W) :=
    Scheme.Modules.trivializationCoordinate L₁.obj t₁ iWV₁ (L₁.obj.presheaf.map iWU.op s₁)
  let a₂ : Γ(Y, W) :=
    Scheme.Modules.trivializationCoordinate L₂.obj t₂ iWV₂ (L₂.obj.presheaf.map iWU.op s₂)
  have hs₁ : L₁.obj.presheaf.map iWU.op s₁ = a₁ • L₁.obj.presheaf.map iWV.op g₁ := by
    have h1 := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L₁.obj t₁
      iWV₁ (L₁.obj.presheaf.map iWU.op s₁)
    dsimp only [g₁, iWV₁] at h1 ⊢
    rw [op_comp, Functor.map_comp_apply] at h1
    exact h1
  have hs₂ : L₂.obj.presheaf.map iWU.op s₂ = a₂ • L₂.obj.presheaf.map iWV.op g₂ := by
    have h2 := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L₂.obj t₂
      iWV₂ (L₂.obj.presheaf.map iWU.op s₂)
    dsimp only [g₂, iWV₂] at h2 ⊢
    rw [op_comp, Functor.map_comp_apply] at h2
    exact h2
  have hprod_W : (L₁.tensorProduct L₂).obj.presheaf.map iWU.op
        (InvertibleSheaf.tmulSection L₁ L₂ U s₁ s₂) =
      (a₁ * a₂) • (L₁.tensorProduct L₂).obj.presheaf.map iWV.op
        (InvertibleSheaf.tmulSection L₁ L₂ V g₁ g₂) := by
    rw [InvertibleSheaf.map_tmulSection, hs₁, hs₂, InvertibleSheaf.tmulSection_smul_left,
      InvertibleSheaf.tmulSection_smul_right, smul_smul, InvertibleSheaf.map_tmulSection]
  have hg₁_eq : e₁ (L₁.obj.presheaf.germ U x hxU s₁) =
      Y.presheaf.germ W x hxW a₁ * (hu₁.unit : Y.presheaf.stalk x) := by
    rw [← TopCat.Presheaf.germ_res_apply L₁.obj.presheaf iWU x hxW s₁, hs₁, L₁.obj.germ_smul,
      TopCat.Presheaf.germ_res_apply L₁.obj.presheaf iWV x hxW g₁, e₁.map_smul, smul_eq_mul]
    rfl
  have hg₂_eq : e₂ (L₂.obj.presheaf.germ U x hxU s₂) =
      Y.presheaf.germ W x hxW a₂ * (hu₂.unit : Y.presheaf.stalk x) := by
    rw [← TopCat.Presheaf.germ_res_apply L₂.obj.presheaf iWU x hxW s₂, hs₂, L₂.obj.germ_smul,
      TopCat.Presheaf.germ_res_apply L₂.obj.presheaf iWV x hxW g₂, e₂.map_smul, smul_eq_mul]
    rfl
  have hg₁₂_eq : e₁₂ ((L₁.tensorProduct L₂).obj.presheaf.germ U x hxU
      (InvertibleSheaf.tmulSection L₁ L₂ U s₁ s₂)) =
      Y.presheaf.germ W x hxW a₁ * Y.presheaf.germ W x hxW a₂ *
        (hu₁₂.unit : Y.presheaf.stalk x) := by
    rw [← TopCat.Presheaf.germ_res_apply (L₁.tensorProduct L₂).obj.presheaf iWU x hxW _,
      hprod_W, (L₁.tensorProduct L₂).obj.germ_smul, map_mul,
      TopCat.Presheaf.germ_res_apply (L₁.tensorProduct L₂).obj.presheaf iWV x hxW _,
      e₁₂.map_smul, smul_eq_mul]
    rfl
  rw [hg₁₂_eq, hg₁_eq, hg₂_eq]
  have hu_eq : (hu₁.unit : Y.presheaf.stalk x) * (hu₂.unit : Y.presheaf.stalk x) *
      (u : Y.presheaf.stalk x) = (hu₁₂.unit : Y.presheaf.stalk x) := by
    have hmul : (hu₁.unit * hu₂.unit) * u = hu₁₂.unit := by
      dsimp only [u]
      rw [mul_comm hu₁₂.unit (hu₁.unit * hu₂.unit)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    simpa [Units.val_mul] using congrArg Units.val hmul
  calc Y.presheaf.germ W x hxW a₁ * Y.presheaf.germ W x hxW a₂ * (hu₁₂.unit : Y.presheaf.stalk x)
      = Y.presheaf.germ W x hxW a₁ * Y.presheaf.germ W x hxW a₂ *
          ((hu₁.unit : Y.presheaf.stalk x) * (hu₂.unit : Y.presheaf.stalk x) *
            (u : Y.presheaf.stalk x)) := by rw [hu_eq]
    _ = (Y.presheaf.germ W x hxW a₁ * (hu₁.unit : Y.presheaf.stalk x)) *
          (Y.presheaf.germ W x hxW a₂ * (hu₂.unit : Y.presheaf.stalk x)) *
          (u : Y.presheaf.stalk x) := by ring

lemma stalk_pullback_compat {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (L : InvertibleSheaf Z) (y : Y)
    (eZ : L.obj.presheaf.stalk (φ y) ≃ₗ[Z.presheaf.stalk (φ y)] Z.presheaf.stalk (φ y))
    (eY : ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.stalk y ≃ₗ[Y.presheaf.stalk y]
      Y.presheaf.stalk y) :
    ∃ u : (Y.presheaf.stalk y)ˣ, ∀ {U : Z.Opens} (hyU : φ y ∈ U) (s : Γ(L.obj, U)),
      eY (((InvertibleSheaf.pullback φ).obj L).obj.presheaf.germ (φ ⁻¹ᵁ U) y hyU
          (φ.pullbackSections L.obj U s)) =
        φ.stalkMap y (eZ (L.obj.presheaf.germ U (φ y) hyU s)) *
          (u : Y.presheaf.stalk y) := by
  let LY : InvertibleSheaf Y := (InvertibleSheaf.pullback φ).obj L
  obtain ⟨V, tr, hyV⟩ := Scheme.Modules.exists_mem_trivialization L.obj (φ y)
  let g : Γ(L.obj, V) := Scheme.Modules.trivializationGenerator L.obj tr
  have hnvZ : φ y ∈ L.obj.nonvanishingLocus g := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hyV
  have hnvY : y ∈ LY.obj.nonvanishingLocus (φ.pullbackSections L.obj V g) := by
    rw [InvertibleSheaf.nonvanishingLocus_pullbackSections]; exact hnvZ
  have hyV' : y ∈ φ ⁻¹ᵁ V := hyV
  have huZ := isUnit_stalk_coord_of_mem_nonvanishingLocus L (φ y) eZ hyV g hnvZ
  have huY := isUnit_stalk_coord_of_mem_nonvanishingLocus LY y eY hyV'
    (φ.pullbackSections L.obj V g) hnvY
  let huZ_Y : (Y.presheaf.stalk y)ˣ := Units.map (φ.stalkMap y).hom huZ.unit
  let u : (Y.presheaf.stalk y)ˣ := huY.unit * huZ_Y⁻¹
  refine ⟨u, fun {U} hyU s ↦ ?_⟩
  let W : Z.Opens := U ⊓ V
  have hyW : φ y ∈ W := ⟨hyU, hyV⟩
  let iWU : W ⟶ U := homOfLE inf_le_left
  let iWV : W ⟶ V := homOfLE inf_le_right
  let a : Γ(Z, W) :=
    Scheme.Modules.trivializationCoordinate L.obj tr iWV (L.obj.presheaf.map iWU.op s)
  have hsW : L.obj.presheaf.map iWU.op s =
      a • L.obj.presheaf.map iWV.op g :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj tr iWV _
  have hpbW : LY.obj.presheaf.map ((Opens.map φ.base).map iWU).op
        (φ.pullbackSections L.obj U s) =
      φ.app W a • LY.obj.presheaf.map ((Opens.map φ.base).map iWV).op
        (φ.pullbackSections L.obj V g) := by
    erw [Scheme.Hom.pullbackSections_restrict, hsW, map_smulₛₗ,
      ← Scheme.Hom.pullbackSections_restrict]
    rfl
  have hgZ_eq : eZ (L.obj.presheaf.germ U (φ y) hyU s) =
      Z.presheaf.germ W (φ y) hyW a * (huZ.unit : Z.presheaf.stalk (φ y)) := by
    rw [← TopCat.Presheaf.germ_res_apply L.obj.presheaf iWU (φ y) hyW s, hsW,
      L.obj.germ_smul, TopCat.Presheaf.germ_res_apply L.obj.presheaf iWV (φ y) hyW g,
      eZ.map_smul, smul_eq_mul]
    rfl
  have hyW' : y ∈ φ ⁻¹ᵁ W := hyW
  have hyU' : y ∈ φ ⁻¹ᵁ U := hyU
  have hgY_eq : eY (LY.obj.presheaf.germ (φ ⁻¹ᵁ U) y hyU' (φ.pullbackSections L.obj U s)) =
      φ.stalkMap y (Z.presheaf.germ W (φ y) hyW a) * (huY.unit : Y.presheaf.stalk y) := by
    have hres_s : LY.obj.presheaf.germ (φ ⁻¹ᵁ U) y hyU' (φ.pullbackSections L.obj U s) =
        LY.obj.presheaf.germ (φ ⁻¹ᵁ W) y hyW'
          (LY.obj.presheaf.map ((Opens.map φ.base).map iWU).op (φ.pullbackSections L.obj U s)) :=
      (TopCat.Presheaf.germ_res_apply LY.obj.presheaf ((Opens.map φ.base).map iWU) y hyW' _).symm
    have hres_g : LY.obj.presheaf.germ (φ ⁻¹ᵁ V) y hyV' (φ.pullbackSections L.obj V g) =
        LY.obj.presheaf.germ (φ ⁻¹ᵁ W) y hyW'
          (LY.obj.presheaf.map ((Opens.map φ.base).map iWV).op (φ.pullbackSections L.obj V g)) :=
      (TopCat.Presheaf.germ_res_apply LY.obj.presheaf ((Opens.map φ.base).map iWV) y hyW' _).symm
    rw [hres_s, hpbW, LY.obj.germ_smul, ← hres_g, eY.map_smul, smul_eq_mul,
      Scheme.Hom.germ_stalkMap_apply φ W y hyW a]
    rfl
  rw [hgY_eq, hgZ_eq, map_mul]
  have hu_eq : (φ.stalkMap y (huZ.unit : Z.presheaf.stalk (φ y))) *
      (u : Y.presheaf.stalk y) = (huY.unit : Y.presheaf.stalk y) := by
    have hmul : huZ_Y * u = huY.unit := by
      dsimp only [u]
      rw [mul_comm huY.unit huZ_Y⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    have hmul' := congrArg Units.val hmul
    simpa [huZ_Y] using hmul'
  calc φ.stalkMap y (Z.presheaf.germ W (φ y) hyW a) * (huY.unit : Y.presheaf.stalk y)
      = φ.stalkMap y (Z.presheaf.germ W (φ y) hyW a) *
          (φ.stalkMap y (huZ.unit : Z.presheaf.stalk (φ y)) * (u : Y.presheaf.stalk y)) := by
        rw [hu_eq]
    _ = (φ.stalkMap y (Z.presheaf.germ W (φ y) hyW a) *
          φ.stalkMap y (huZ.unit : Z.presheaf.stalk (φ y))) * (u : Y.presheaf.stalk y) := by ring

lemma stalk_tensorPowLeftSection_compat {Y : Scheme.{u}}
    (L M : InvertibleSheaf Y) (x : Y) (k : ℕ)
    (eL : L.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eM : M.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (eLMk : (InvertibleSheaf.tensorPowLeft L M k).obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      Y.presheaf.stalk x) :
    ∃ u : (Y.presheaf.stalk x)ˣ, ∀ {U : Y.Opens} (hxU : x ∈ U)
      (s : Γ(L.obj, U)) (t : Γ(M.obj, U)),
      eLMk ((InvertibleSheaf.tensorPowLeft L M k).obj.presheaf.germ U x hxU
          (InvertibleSheaf.tensorPowLeftSection L M k U s t)) =
        (eL (L.obj.presheaf.germ U x hxU s)) ^ k * eM (M.obj.presheaf.germ U x hxU t) *
          (u : Y.presheaf.stalk x) := by
  induction k with
  | zero =>
    change M.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x at eLMk
    obtain ⟨u, hu⟩ := stalk_iso_compat x eM eLMk (Iso.refl _)
    refine ⟨u, fun {U} hxU s t ↦ ?_⟩
    have hgerm : M.obj.presheaf.germ U x hxU
        (InvertibleSheaf.tensorPowLeftSection L M 0 U s t) =
        stalkMapLinear x (𝟙 M.obj) (M.obj.presheaf.germ U x hxU t) := by
      rw [InvertibleSheaf.tensorPowLeftSection_zero, stalkMapLinear_germ]
      rfl
    erw [hgerm, hu]
    rw [pow_zero, one_mul, mul_comm]
  | succ k ih =>
    change (L.tensorProduct (InvertibleSheaf.tensorPowLeft L M k)).obj.presheaf.stalk x ≃ₗ[
      Y.presheaf.stalk x] Y.presheaf.stalk x at eLMk
    obtain ⟨e'⟩ := stalk_invertible_coord_equiv (InvertibleSheaf.tensorPowLeft L M k) x
    obtain ⟨u₁, hu₁⟩ := ih e'
    obtain ⟨u₂, hu₂⟩ :=
      stalk_mult_compat L (InvertibleSheaf.tensorPowLeft L M k) x eL e' eLMk
    refine ⟨u₁ * u₂, fun {U} hxU s t ↦ ?_⟩
    rw [InvertibleSheaf.tensorPowLeftSection_succ]
    erw [hu₂ hxU, hu₁ hxU]
    rw [Units.val_mul]
    ring

end StalkCoordinateCompat

section TensorStalkSurjection

private noncomputable def tensorStalkLinearEquiv {Y : Scheme.{u}} (M N : Y.Modules) (x : Y) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      M.presheaf.stalk x ⊗[Y.presheaf.stalk x] N.presheaf.stalk x :=
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let e₁ := LinearEquiv.ofLinearMap (stalkMapLinear x iso.hom) (stalkMapLinear x iso.inv)
    (by erw [ValLocalizationEval.stalkMapLinear_comp, iso.inv_hom_id,
      ValLocalizationEval.stalkMapLinear_id])
    (by erw [ValLocalizationEval.stalkMapLinear_comp, iso.hom_inv_id,
      ValLocalizationEval.stalkMapLinear_id])
  let e₂ := SheafOfModules.tensorStalkEquiv Y.sheaf M N x
  { toFun := fun z ↦ e₂ (e₁ z)
    invFun := fun z ↦ e₁.symm (e₂.symm z)
    map_add' := fun a b ↦
      (congrArg e₂ (e₁.map_add a b)).trans (e₂.map_add (e₁ a) (e₁ b))
    map_smul' := fun r a ↦ (congrArg e₂ (e₁.map_smul r a)).trans (e₂.map_smul r (e₁ a))
    left_inv := fun z ↦
      (congrArg e₁.symm (e₂.symm_apply_apply (e₁ z))).trans (e₁.symm_apply_apply z)
    right_inv := fun z ↦
      (congrArg e₂ (e₁.apply_symm_apply (e₂.symm z))).trans (e₂.apply_symm_apply z) }

private lemma stalkMapLinear_eq_stalkMapCommRing {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) :
    (stalkMapLinear x f : M.presheaf.stalk x → N.presheaf.stalk x) =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val := by
  funext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [stalkMapLinear_germ]
  erw [PresheafOfModules.stalkMapCommRing_germ]
  rfl

private lemma tensorStalkLinearEquiv_naturality_aux {Y : Scheme.{u}}
    {M M' N N' : SheafOfModules (SheafOfModules.ringCatSheaf Y.sheaf)}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y)
    (m : ↑(TopCat.Presheaf.stalk (M ⊗ N).val.presheaf x)) :
    (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
        (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
          (M'.tensorUnderlyingIso N' ≪≫
            (SheafOfModules.tensorProductIso Y.sheaf M' N').symm).hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m)) =
      TensorProduct.map
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk M'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val)
        (show ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk N'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val)
        ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x)
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
            (M.tensorUnderlyingIso N ≪≫
              (SheafOfModules.tensorProductIso Y.sheaf M N).symm).hom.val
            m)) := by
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (M ⊗ N).val.presheaf m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  let φ : SheafOfModules.tensorProduct Y.sheaf M N ⟶
      SheafOfModules.tensorProduct Y.sheaf M' N' :=
    (SheafOfModules.tensorProductIso Y.sheaf M N).hom ≫
      (PresheafOfModules.sheafification (𝟙 (SheafOfModules.ringCatSheaf Y.sheaf).obj)).map
        (f.val ⊗ₘ g.val) ≫
      (SheafOfModules.tensorProductIso Y.sheaf M' N').inv
  have hnat_u := SheafOfModules.tensorUnderlyingIso_naturality f g
  have hcomp : (f ⊗ₘ g) ≫ iso'.hom = iso.hom ≫ φ := by
    dsimp only [iso, iso', φ, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, hnat_u]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hsec :
      iso'.hom.val.app (Opposite.op U) ((f ⊗ₘ g).val.app (Opposite.op U) s) =
        φ.val.app (Opposite.op U) (iso.hom.val.app (Opposite.op U) s) :=
    congrArg (fun k ↦ k.val.app (Opposite.op U) s) hcomp
  have hg1 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x (f ⊗ₘ g).val U hxU s
  have hg2 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso'.hom.val U hxU
    ((f ⊗ₘ g).val.app (Opposite.op U) s)
  have hg3 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso.hom.val U hxU s
  have hg4 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x φ.val U hxU
    (iso.hom.val.app (Opposite.op U) s)
  have h1 :
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) =
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) := by
    refine (congrArg
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val) hg1).trans ?_
    refine hg2.trans ?_
    refine (congrArg
      (TopCat.Presheaf.germ (SheafOfModules.tensorProduct Y.sheaf M' N').val.presheaf U x hxU)
      hsec).trans ?_
    refine hg4.symm.trans ?_
    exact congrArg (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val) hg3.symm
  refine (congrArg (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x) h1).trans ?_
  exact LinearMap.congr_fun (SheafOfModules.tensorStalkEquiv_naturality Y.sheaf M N x f g)
    (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
      (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s))

private lemma tensorStalkLinearEquiv_naturality {Y : Scheme.{u}} {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y) :
    (tensorStalkLinearEquiv M' N' x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ g)) =
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)).comp
        (tensorStalkLinearEquiv M N x).toLinearMap := by
  ext m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  change (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
      (stalkMapLinear x iso'.hom (stalkMapLinear x (f ⊗ₘ g) m)) =
    TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)
      ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x) (stalkMapLinear x iso.hom m))
  have hnat := tensorStalkLinearEquiv_naturality_aux f g x m
  have hf :
      (show (M.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] M'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val) =
      stalkMapLinear x f := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing x f) z).symm
  have hg :
      (show (N.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] N'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val) =
      stalkMapLinear x g := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing x g) z).symm
  have h1 : stalkMapLinear x (f ⊗ₘ g) m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x (f ⊗ₘ g)) m
  have h2 : ∀ z, stalkMapLinear x iso'.hom z =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val z :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x iso'.hom)
  have h3 : stalkMapLinear x iso.hom m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x iso.hom) m
  erw [h1, h2, h3, ← hf, ← hg]
  exact hnat

/-- Tensoring two stalk-surjective morphisms of `Y.Modules` remains stalk-surjective. -/
theorem stalkMapLinear_tensor_surjective {Y : Scheme.{u}} {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y)
    (hf : Function.Surjective (stalkMapLinear x f))
    (hg : Function.Surjective (stalkMapLinear x g)) :
    Function.Surjective (stalkMapLinear x (f ⊗ₘ g)) := by
  intro q
  obtain ⟨z, hz⟩ :=
    (TensorProduct.map_surjective hf hg) (tensorStalkLinearEquiv M' N' x q)
  let m := (tensorStalkLinearEquiv M N x).symm z
  have hnat := LinearMap.congr_fun (tensorStalkLinearEquiv_naturality f g x) m
  have hz' : tensorStalkLinearEquiv M N x m = z :=
    (tensorStalkLinearEquiv M N x).apply_symm_apply z
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hnat
  rw [hz', hz] at hnat
  exact ⟨m, (tensorStalkLinearEquiv M' N' x).injective hnat⟩

end TensorStalkSurjection

end AlgebraicGeometry.ValComponentBound
