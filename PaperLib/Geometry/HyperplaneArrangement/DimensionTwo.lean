/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Multiarrangement

/-!
# Two-Dimensional Central Multiarrangements: Balancedness and Freeness

Develops the foundational theory of central multiarrangements `(A, k)` in a `2`-dimensional vector
space `V` over a field `K`:
- **Balancedness and multiplicity congruence**: `IsBalancedMulti`, invariance under linear
  equivalences (`isBalancedMulti_mapCentral_iff`), minimum arrangement cardinality
  `three_le_card_of_isBalancedMulti_nonempty`, and pointwise multiplicity congruence for
  `logDerMultiSubmodule` and `multiExponents`.
- **Ziegler's `2`-dimensional freeness theorem**: `isFreeMultiCoord_fin_two` and
  `isFreeMultiCentral_of_finrank_eq_two`, proving that every central `2`-multiarrangement over
  an arbitrary field `K` is free.

## Main declarations

* `IsBalancedMulti`, `isBalancedMulti_iff`, `isBalancedMulti_iff_rat`,
  `isBalancedMulti_mapCentral_iff`, `three_le_card_of_isBalancedMulti_nonempty`.
* `logDerMultiSubmodule_congr`, `coordMultiExponents_congr`, `multiExponents_congr`,
  `exists_pair_of_multiExponents_finrank_two`.
* `isFreeMultiCoord_fin_two`, `isFreeMultiCentral_of_finrank_eq_two`.
* `normalize_line_to_zero`, `linearPoly_eq_C_mul_X_zero_of_hyperplane_eq`,
  `pow_dvd_deriv_linearPoly_iff_X_zero`, `det_saitoMatrix_fin_two`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

section BalancedAndCongr
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A central multiarrangement `(A, k)` is *balanced* if `k H < |k| / 2` for every `H ∈ A`,
expressed in natural-number arithmetic as `2 * k H < ∑ J ∈ A, k J`. -/
def IsBalancedMulti (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) : Prop :=
  ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J

lemma isBalancedMulti_def (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsBalancedMulti A k ↔ ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J := Iff.rfl

@[simp, grind =] theorem isBalancedMulti_iff {A : Finset (ℙ K (Dual K V))}
    {k : ℙ K (Dual K V) → ℕ} :
    IsBalancedMulti A k ↔ ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J := Iff.rfl

/-- Characterization of `IsBalancedMulti A k` via rational division `(k H : ℚ) < |k| / 2`. -/
theorem isBalancedMulti_iff_rat {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ} :
    IsBalancedMulti A k ↔ ∀ H ∈ A, (k H : ℚ) < (∑ J ∈ A, k J : ℚ) / 2 := by
  rw [isBalancedMulti_iff]
  refine forall₂_congr fun H _ ↦ ?_
  have hcast : (2 * k H : ℚ) < (∑ J ∈ A, k J : ℚ) ↔ 2 * k H < ∑ J ∈ A, k J := by
    exact_mod_cast Iff.rfl
  rw [← hcast]
  constructor <;> intro h <;> linarith

/-- Linear equivalences preserve `IsBalancedMulti`. -/
theorem isBalancedMulti_mapCentral_iff [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsBalancedMulti (mapCentral e A) (k ∘ mapDual e.symm) ↔ IsBalancedMulti A k := by
  classical
  have hsum : ∑ H' ∈ mapCentral e A, (k ∘ mapDual e.symm) H' = ∑ J ∈ A, k J := by
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    change k (mapDual e.symm (mapDual e J)) = k J
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  simp only [isBalancedMulti_iff, hsum, mem_mapCentral_iff]
  refine ⟨fun h H hH ↦ ?_, fun h H' hH' ↦ h _ hH'⟩
  simpa [← mapDual_symm] using h (mapDual e H) (by simpa [← mapDual_symm] using hH)

/-- Any nonempty balanced central multiarrangement contains at least `3` hyperplanes. -/
theorem three_le_card_of_isBalancedMulti_nonempty {A : Finset (ℙ K (Dual K V))}
    (hne : A.Nonempty) {k : ℙ K (Dual K V) → ℕ} (hbal : IsBalancedMulti A k) :
    3 ≤ A.card := by
  classical
  by_contra hlt
  have hle : A.card ≤ 2 := by omega
  rcases eq_or_lt_of_le hle with h2 | h1
  · obtain ⟨H₀, H₁, hne12, rfl⟩ := Finset.card_eq_two.mp h2
    have h0 := hbal H₀ (Finset.mem_insert_self H₀ {H₁})
    have h1 := hbal H₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self H₁))
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne12), Finset.sum_singleton] at h0 h1
    omega
  · have hcard0 : A.card ≠ 0 := Finset.card_pos.mpr hne |>.ne'
    obtain ⟨H₀, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    have h0 := hbal H₀ (Finset.mem_singleton_self H₀)
    rw [Finset.sum_singleton] at h0
    omega

/-- Pointwise equal multiplicities on `A` yield identical logarithmic derivation submodules. -/
theorem logDerMultiSubmodule_congr {σ : Type*} [Fintype σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {k₁ k₂ : ℙ K (Dual K (σ → K)) → ℕ}
    (hk : ∀ H ∈ A, k₁ H = k₂ H) :
    logDerMultiSubmodule A k₁ = logDerMultiSubmodule A k₂ := by
  ext θ
  simp only [mem_logDerMultiSubmodule_iff]
  exact forall₂_congr fun H hH ↦ by rw [hk H hH]

/-- Pointwise equal multiplicities on `A` yield identical coordinate multi-exponents. -/
theorem coordMultiExponents_congr {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {k₁ k₂ : ℙ K (Dual K (σ → K)) → ℕ}
    (hk : ∀ H ∈ A, k₁ H = k₂ H) :
    coordMultiExponents A k₁ = coordMultiExponents A k₂ := by
  have hQ : multiDefiningPoly A k₁ = multiDefiningPoly A k₂ := by
    simp only [multiDefiningPoly_def]
    exact Finset.prod_congr rfl fun H hH ↦ by rw [hk H hH]
  have hfree : IsFreeMultiCoord A k₁ ↔ IsFreeMultiCoord A k₂ := by
    simp only [isFreeMultiCoord_def, logDerMultiSubmodule_congr hk, hQ]
  by_cases h1 : IsFreeMultiCoord A k₁
  · obtain ⟨θ, d, hθd, hdet⟩ := (isFreeMultiCoord_def A k₁).mp h1
    rw [coordMultiExponents_eq_of_saito hθd hdet,
      coordMultiExponents_eq_of_saito (fun j ↦ ⟨(logDerMultiSubmodule_congr hk) ▸ (hθd j).1,
        (hθd j).2⟩) (hQ ▸ hdet)]
  · rw [coordMultiExponents_of_not_isFreeMultiCoord h1,
      coordMultiExponents_of_not_isFreeMultiCoord (mt hfree.mpr h1)]

/-- Pointwise equal multiplicities on `A` yield identical multi-exponents. -/
theorem multiExponents_congr [Module.Finite K V]
    {A : Finset (ℙ K (Dual K V))} {k₁ k₂ : ℙ K (Dual K V) → ℕ}
    (hk : ∀ H ∈ A, k₁ H = k₂ H) :
    multiExponents A k₁ = multiExponents A k₂ := by
  let e := (Module.finBasis K V).equivFun
  rw [multiExponents_eq_coordMultiExponents e, multiExponents_eq_coordMultiExponents e]
  refine coordMultiExponents_congr fun H' hH' ↦ ?_
  obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
  simp [← mapDual_symm, hk H hH]

/-- Any free `2`-multiarrangement has multi-exponents `{d₁, d₂}` with `d₁ ≤ d₂` and
`d₁ + d₂ = ∑ H ∈ A, k H`. -/
theorem exists_pair_of_multiExponents_finrank_two [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hfree : IsFreeMultiCentral A k) :
    ∃ d₁ d₂ : ℕ, d₁ ≤ d₂ ∧ multiExponents A k = {d₁, d₂} ∧ d₁ + d₂ = ∑ H ∈ A, k H := by
  have hcard : (multiExponents A k).card = 2 := hfree.card_multiExponents.trans hdim
  have hsum : (multiExponents A k).sum = ∑ H ∈ A, k H := hfree.sum_multiExponents
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
  rcases le_total a b with h | h
  · refine ⟨a, b, h, hab, ?_⟩
    simpa [hab] using hsum
  · refine ⟨b, a, h, hab.trans (Multiset.pair_comm a b), ?_⟩
    simpa [hab, add_comm] using hsum

end BalancedAndCongr

section DimensionTwoFreeness
variable {K V : Type*} [Field K]

private lemma exists_coord_ne_zero' {σ : Type*} [Finite σ] [DecidableEq σ]
    {α : Dual K (σ → K)} (hα : α ≠ 0) : ∃ i : σ, α (Pi.single i 1) ≠ 0 := by
  cases nonempty_fintype σ
  by_contra h
  push Not at h
  apply hα
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = ∑ i : σ, v i • Pi.single i (1 : K) := funext fun j ↦ by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp [h]

private noncomputable def shearToCoordEquiv' {σ : Type*} [DecidableEq σ]
    (α : Dual K (σ → K)) (i₀ : σ) (hi₀ : α (Pi.single i₀ 1) ≠ 0) :
    (σ → K) ≃ₗ[K] (σ → K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun v j ↦ if j = i₀ then α v else v j
      map_add' := fun u v ↦ funext fun j ↦ by by_cases h : j = i₀ <;> simp [h]
      map_smul' := fun c v ↦ funext fun j ↦ by by_cases h : j = i₀ <;> simp [h] }
    { toFun := fun w j ↦
        if j = i₀ then (α (Pi.single i₀ 1))⁻¹ * (w i₀ - α (fun k ↦ if k = i₀ then 0 else w k))
        else w j
      map_add' := fun u v ↦ funext fun j ↦ by
        by_cases h : j = i₀
        · subst h
          have hadd : (fun k : σ ↦ if k = j then (0 : K) else u k + v k) =
              (fun k ↦ if k = j then 0 else u k) + (fun k ↦ if k = j then 0 else v k) :=
            funext fun k ↦ by by_cases hk : k = j <;> simp [hk]
          simp only [↓reduceIte, Pi.add_apply]
          rw [hadd, map_add]
          ring
        · simp [h]
      map_smul' := fun c v ↦ funext fun j ↦ by
        by_cases h : j = i₀
        · subst h
          have hsmul : (fun k : σ ↦ if k = j then (0 : K) else c • v k) =
              c • (fun k ↦ if k = j then 0 else v k) :=
            funext fun k ↦ by by_cases hk : k = j <;> simp [hk, smul_eq_mul]
          simp only [↓reduceIte, Pi.smul_apply, RingHom.id_apply]
          rw [hsmul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        · simp [h] }
    (LinearMap.ext fun w ↦ funext fun j ↦ by
      dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      by_cases h : j = i₀
      · subst h
        simp only [↓reduceIte]
        have hdecomp : (fun k : σ ↦ if k = j then
            (α (Pi.single j 1))⁻¹ * (w j - α (fun l ↦ if l = j then 0 else w l)) else w k) =
            ((α (Pi.single j 1))⁻¹ * (w j - α (fun l ↦ if l = j then 0 else w l))) •
              Pi.single j (1 : K) + (fun l ↦ if l = j then 0 else w l) :=
          funext fun k ↦ by by_cases hk : k = j <;> simp [hk]
        rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm _ (α (Pi.single j 1)),
          mul_inv_cancel_left₀ hi₀, sub_add_cancel]
      · simp [h])
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      by_cases h : j = i₀
      · subst h
        simp only [↓reduceIte]
        have hdecomp : v = v j • Pi.single j (1 : K) + (fun k : σ ↦ if k = j then 0 else v k) :=
          funext fun k ↦ by by_cases hk : k = j <;> simp [hk]
        have ha : α v = v j * α (Pi.single j 1) + α (fun k ↦ if k = j then 0 else v k) := by
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul, smul_eq_mul]
        have hrest : (fun k : σ ↦ if k = j then (0 : K) else if k = j then α v else v k) =
            (fun k : σ ↦ if k = j then 0 else v k) :=
          funext fun k ↦ by by_cases hk : k = j <;> simp [hk]
        rw [hrest, ha, add_sub_cancel_right, mul_comm (v j), inv_mul_cancel_left₀ hi₀]
      · simp [h])

private lemma shearToCoordEquiv_dual' {σ : Type*} [DecidableEq σ]
    (α : Dual K (σ → K)) (i₀ : σ) (hi₀ : α (Pi.single i₀ 1) ≠ 0) :
    α.comp (shearToCoordEquiv' α i₀ hi₀).symm.toLinearMap = LinearMap.proj (R := K) i₀ :=
  LinearMap.ext fun w ↦ by
    have h := congrFun ((shearToCoordEquiv' α i₀ hi₀).apply_symm_apply w) i₀
    simpa [shearToCoordEquiv'] using h

/-- Any line `H₀` in `ℙ K (Dual K (Fin 2 → K))` is mapped by a linear equivalence to
`ker (LinearMap.proj 0)`. -/
lemma normalize_line_to_zero (H₀ : ℙ K (Dual K (Fin 2 → K))) :
    ∃ e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      hyperplane (mapDual e H₀) = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero' H₀.rep_ne_zero
  let e₁ := shearToCoordEquiv' H₀.rep i₀ hi₀
  let e₂ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ 0)
  refine ⟨e₁.trans e₂, ?_⟩
  ext w
  rw [mapDual_trans, Equiv.trans_apply, hyperplane_mapDual, hyperplane_mapDual,
    Submodule.mem_map_equiv, Submodule.mem_map_equiv, mem_hyperplane_iff_rep,
    LinearMap.mem_ker, LinearMap.proj_apply]
  have hd := LinearMap.congr_fun (shearToCoordEquiv_dual' H₀.rep i₀ hi₀) (e₂.symm w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply] at hd
  rw [show H₀.rep (e₁.symm (e₂.symm w)) = (e₂.symm w) i₀ from hd]
  simp [e₂]

private lemma X_pow_dvd_iff_forall_mem_support {σ : Type*}
    (i : σ) (r : ℕ) (P : MvPolynomial σ K) :
    (X i : MvPolynomial σ K) ^ r ∣ P ↔ ∀ μ ∈ P.support, r ≤ μ i := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial]
  constructor
  · rintro ⟨Q, rfl⟩ μ hμ
    rw [MvPolynomial.as_sum Q, Finset.mul_sum] at hμ
    by_contra hlt
    have hcoeff : (∑ ν ∈ Q.support, MvPolynomial.monomial (Finsupp.single i r) (1 : K) *
        MvPolynomial.monomial ν (Q.coeff ν)).coeff μ = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have hi := DFunLike.congr_fun heq i
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
        omega
      · rfl
    rw [MvPolynomial.mem_support_iff] at hμ
    exact hμ hcoeff
  · intro hr
    refine ⟨∑ μ ∈ P.support, MvPolynomial.monomial (μ - Finsupp.single i r) (P.coeff μ), ?_⟩
    rw [Finset.mul_sum]
    have hterm : ∀ μ ∈ P.support, MvPolynomial.monomial (Finsupp.single i r) (1 : K) *
        MvPolynomial.monomial (μ - Finsupp.single i r) (P.coeff μ) =
        MvPolynomial.monomial μ (P.coeff μ) := fun μ hμ ↦ by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
      congr 2
      refine Finsupp.ext fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        have h1 := hr μ hμ
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji
        · exact absurd hji (Ne.symm hj)
        · omega
    rw [Finset.sum_congr rfl hterm, ← MvPolynomial.as_sum]

private lemma exists_coeff_dvd_pow_succ_of_isHomogeneous_of_pow_dvd
    {P : MvPolynomial (Fin 2) K} {d r : ℕ}
    (hP : P.IsHomogeneous d) (hdvd : (X 0 : MvPolynomial (Fin 2) K) ^ r ∣ P) :
    (d < r ∧ (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ P) ∨
      (r ≤ d ∧ ∃ c : K, (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣
        P - C c * (X 0 : MvPolynomial (Fin 2) K) ^ r *
          (X 1 : MvPolynomial (Fin 2) K) ^ (d - r)) := by
  have hsupp : ∀ μ ∈ P.support, r ≤ μ 0 ∧ μ 0 + μ 1 = d := fun μ hμ ↦ by
    have h01 := hP (MvPolynomial.mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at h01
    exact ⟨(X_pow_dvd_iff_forall_mem_support 0 r P).mp hdvd μ hμ, by simpa using h01⟩
  by_cases hdr : d < r
  · refine Or.inl ⟨hdr, (X_pow_dvd_iff_forall_mem_support 0 (r + 1) P).mpr fun μ hμ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hsupp μ hμ
    omega
  · have hrd : r ≤ d := by omega
    refine Or.inr ⟨hrd, P.coeff (Finsupp.single 0 r + Finsupp.single 1 (d - r)), ?_⟩
    set μ₀ : Fin 2 →₀ ℕ := Finsupp.single 0 r + Finsupp.single 1 (d - r)
    set Q : MvPolynomial (Fin 2) K :=
      P - C (P.coeff μ₀) * (X 0 : MvPolynomial (Fin 2) K) ^ r *
        (X 1 : MvPolynomial (Fin 2) K) ^ (d - r)
    have hmon : C (P.coeff μ₀) * (X 0 : MvPolynomial (Fin 2) K) ^ r *
        (X 1 : MvPolynomial (Fin 2) K) ^ (d - r) = MvPolynomial.monomial μ₀ (P.coeff μ₀) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [X_pow_dvd_iff_forall_mem_support]
    intro μ hμ
    have hμ_ne : μ ≠ μ₀ := fun heq ↦ by
      rw [heq, MvPolynomial.mem_support_iff] at hμ
      dsimp only [Q] at hμ
      rw [hmon] at hμ
      exact hμ (by simp)
    have hμ_supp : μ ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hμ ⊢
      dsimp only [Q] at hμ
      rw [hmon] at hμ
      simpa [hμ_ne.symm] using hμ
    obtain ⟨hr1, hr2⟩ := hsupp μ hμ_supp
    by_contra hlt
    have hμ0 : μ 0 = r := by omega
    have hμ1 : μ 1 = d - r := by omega
    apply hμ_ne
    ext j
    fin_cases j
    · simp [μ₀, hμ0]
    · simp [μ₀, hμ1]

/-- If `H.hyperplane = ker (LinearMap.proj 0)` in `Fin 2 → K`, then `linearPoly H.rep = C c * X 0`
for some `c : Kˣ`. -/
lemma linearPoly_eq_C_mul_X_zero_of_hyperplane_eq
    {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : hyperplane H = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2))) :
    ∃ c : Kˣ, linearPoly H.rep = C (c : K) * X 0 := by
  have hne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  have hmk : Projectivization.mk K H.rep H.rep_ne_zero =
      Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) hne := by
    apply hyperplane_injective
    simpa [hyperplane_mk, H.mk_rep] using hH
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ H.rep_ne_zero hne).mp hmk
  refine ⟨c, ?_⟩
  rw [← hc, Units.smul_def, linearPoly_smul, linearPoly_proj]

/-- If `H.hyperplane = ker (LinearMap.proj 0)`, divisibility by `linearPoly H.rep ^ r` in
`θ (linearPoly H.rep)` reduces to divisibility by `X 0 ^ r` in `θ (X 0)`. -/
lemma pow_dvd_deriv_linearPoly_iff_X_zero {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : hyperplane H = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2))) (r : ℕ)
    (θ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    linearPoly H.rep ^ r ∣ θ (linearPoly H.rep) ↔ (X 0 : MvPolynomial (Fin 2) K) ^ r ∣ θ (X 0) := by
  have hne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  have hmk : Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) hne = H := by
    apply hyperplane_injective
    simpa [hyperplane_mk] using hH.symm
  simpa [linearPoly_proj] using (dvd_deriv_linearPoly_pow_iff_of_mk_eq hne hmk r θ).symm

/-- Determinant of the `2 × 2` Saito matrix `saitoMatrix ![θ₀, θ₁]`. -/
lemma det_saitoMatrix_fin_two
    (θ₀ θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    (saitoMatrix ![θ₀, θ₁]).det = θ₀ (X 0) * θ₁ (X 1) - θ₁ (X 0) * θ₀ (X 1) := by
  rw [Matrix.det_fin_two]
  simp [saitoMatrix_apply]

private lemma isFreeMultiCoord_fin_two_of_sum_eq (N : ℕ) :
    ∀ (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ),
      ∑ H ∈ A, k H = N → IsFreeMultiCoord A k := by
  classical
  induction N with
  | zero =>
    intro A k hsum
    have hk0 : ∀ H ∈ A, k H = 0 := fun H hH ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hH).trans hsum.le)
    have hsub : logDerMultiSubmodule A k = logDerMultiSubmodule A (fun _ ↦ 0) :=
      logDerMultiSubmodule_congr hk0
    rw [isFreeMultiCoord_def, hsub]
    have hQ : multiDefiningPoly A k = 1 := by
      rw [multiDefiningPoly_def]
      exact Finset.prod_eq_one fun H hH ↦ by rw [hk0 H hH, pow_zero]
    rw [hQ]
    exact ⟨fun j ↦ pderiv j, fun _ ↦ 0, fun j ↦ ⟨by simp, isHomogeneousDeriv_pderiv j⟩,
      by
        have hmat : saitoMatrix (fun j : Fin 2 ↦ pderiv (R := K) j) = 1 :=
          Matrix.ext fun i j ↦ by simp [saitoMatrix_apply, MvPolynomial.pderiv_X, Matrix.one_apply,
            Pi.single_apply]
        rw [hmat, Matrix.det_one]⟩
  | succ N ih =>
    intro A k hsum
    have hex : ∃ H₀ ∈ A, 0 < k H₀ := by
      by_contra hall
      push Not at hall
      have hz : ∑ H ∈ A, k H = 0 := Finset.sum_eq_zero fun H hH ↦ Nat.eq_zero_of_le_zero (hall H hH)
      omega
    obtain ⟨H₀, hH₀, hk₀⟩ := hex
    let k' : ℙ K (Dual K (Fin 2 → K)) → ℕ := fun H ↦ if H = H₀ then k H - 1 else k H
    have hsum' : ∑ H ∈ A, k' H = N := by
      have h1 := Finset.add_sum_erase A k hH₀
      have h2 := Finset.add_sum_erase A k' hH₀
      have heq : ∑ H ∈ A.erase H₀, k' H = ∑ H ∈ A.erase H₀, k H :=
        Finset.sum_congr rfl fun H hH ↦ by simp [k', Finset.ne_of_mem_erase hH]
      change k' H₀ + ∑ H ∈ A.erase H₀, k' H = ∑ H ∈ A, k' H at h2
      have hk'0 : k' H₀ = k H₀ - 1 := by simp [k']
      omega
    obtain ⟨e, he⟩ := normalize_line_to_zero (K := K) H₀
    rw [← isFreeMultiCoord_mapCentral_iff e]
    set B := mapCentral e A
    set m : ℙ K (Dual K (Fin 2 → K)) → ℕ := k ∘ mapDual e.symm
    set m' : ℙ K (Dual K (Fin 2 → K)) → ℕ := k' ∘ mapDual e.symm
    set H₀' := mapDual e H₀
    have hH₀' : H₀' ∈ B := (mem_mapCentral_iff_exists e).mpr ⟨H₀, hH₀, rfl⟩
    have hm_eq_k : m H₀' = k H₀ := by simp [m, H₀', ← mapDual_symm]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m H₀' ≠ 0)
    have hm'_eq : ∀ H' : ℙ K (Dual K (Fin 2 → K)), m' H' = if H' = H₀' then r else m H' := by
      intro H'
      by_cases hH : H' = H₀'
      · subst hH
        dsimp only [H₀']
        simp [m', m, k', ← mapDual_symm]
        omega
      · have hne : mapDual e.symm H' ≠ H₀ := fun heq ↦
          hH (by simpa [H₀', ← mapDual_symm] using congrArg (mapDual e) heq)
        simp [m', m, k', hH, hne]
    have hfree' : IsFreeMultiCoord B m' :=
      (isFreeMultiCoord_mapCentral_iff e A k').mpr (ih A k' hsum')
    rw [isFreeMultiCoord_def] at hfree'
    obtain ⟨θ, d, hθd, hdet⟩ := hfree'
    have hdet_ne : (saitoMatrix θ).det ≠ 0 := fun h0 ↦ multiDefiningPoly_ne_zero B m'
      (by obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm)
    have hdiv_r : ∀ j : Fin 2, (X 0 : MvPolynomial (Fin 2) K) ^ r ∣ θ j (X 0) := fun j ↦ by
      have hmr : m' H₀' = r := by simp [hm'_eq]
      rw [← pow_dvd_deriv_linearPoly_iff_X_zero he r (θ j), ← hmr]
      exact (mem_logDerMultiSubmodule_iff.mp (hθd j).1) H₀' hH₀'
    have step_pair : ∀ (η₀ η₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
        (e₀ e₁ : ℕ),
        (η₀ ∈ logDerMultiSubmodule B m ∧ IsHomogeneousDeriv η₀ e₀) →
        (η₁ ∈ logDerMultiSubmodule B m ∧ IsHomogeneousDeriv η₁ e₁) →
        Associated (saitoMatrix ![η₀, η₁]).det (X 0 * (saitoMatrix θ).det) →
        IsFreeMultiCoord B m := by
      intro η₀ η₁ e₀ e₁ h0 h1 hdet_η
      have hQ : Associated (X 0 * multiDefiningPoly B m') (multiDefiningPoly B m) := by
        rw [multiDefiningPoly_def, multiDefiningPoly_def, ← Finset.mul_prod_erase B _ hH₀',
          ← Finset.mul_prod_erase B _ hH₀']
        have hm'0 : m' H₀' = r := by simp [hm'_eq]
        rw [hm'0, hr]
        obtain ⟨u, hu⟩ := linearPoly_eq_C_mul_X_zero_of_hyperplane_eq he
        have hhead : Associated (X 0 * linearPoly H₀'.rep ^ r) (linearPoly H₀'.rep ^ (r + 1)) := by
          rw [pow_succ, hu, mul_comm (X 0)]
          have hunit : Associated (X 0 : MvPolynomial (Fin 2) K) (C (u : K) * X 0) :=
            ⟨Units.map (C : K →+* MvPolynomial (Fin 2) K).toMonoidHom u, by simp [mul_comm]⟩
          exact hunit.mul_left _
        have htail : ∏ H' ∈ B.erase H₀', linearPoly H'.rep ^ m' H' =
            ∏ H' ∈ B.erase H₀', linearPoly H'.rep ^ m H' :=
          Finset.prod_congr rfl fun H' hH' ↦ by
            simp [hm'_eq H', Finset.ne_of_mem_erase hH']
        rw [← mul_assoc, htail]
        exact hhead.mul_right _
      exact (isFreeMultiCoord_def B m).mpr
        ⟨![η₀, η₁], ![e₀, e₁], fun j ↦ by fin_cases j <;> assumption,
          hdet_η.trans ((hdet.mul_left (X 0)).trans hQ)⟩
    have x0_smul_mem : ∀ j : Fin 2, (X 0 : MvPolynomial (Fin 2) K) • θ j ∈
        logDerMultiSubmodule B m := fun j ↦ by
      rw [mem_logDerMultiSubmodule_iff]
      intro H' hH'
      by_cases hH : H' = H₀'
      · subst hH
        rw [hr, pow_dvd_deriv_linearPoly_iff_X_zero he (r + 1)]
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, pow_succ']
        exact mul_dvd_mul_left (X 0) (hdiv_r j)
      · have hm_eq : m H' = m' H' := by simp [hm'_eq, hH]
        rw [hm_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact dvd_mul_of_dvd_right ((mem_logDerMultiSubmodule_iff.mp (hθd j).1) H' hH') (X 0)
    have mem_of_dvd_succ : ∀ (η : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)),
        η ∈ logDerMultiSubmodule B m' →
        (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ η (X 0) →
        η ∈ logDerMultiSubmodule B m := by
      intro η hηm' hηx
      rw [mem_logDerMultiSubmodule_iff]
      intro H' hH'
      by_cases hH : H' = H₀'
      · subst hH
        rw [hr, pow_dvd_deriv_linearPoly_iff_X_zero he (r + 1) η]
        exact hηx
      · have hm_eq : m H' = m' H' := by simp [hm'_eq, hH]
        rw [hm_eq]
        exact (mem_logDerMultiSubmodule_iff.mp hηm') H' hH'
    rcases exists_coeff_dvd_pow_succ_of_isHomogeneous_of_pow_dvd
        ((isHomogeneousDeriv_iff.mp (hθd 0).2) 0) (hdiv_r 0) with ⟨_, h0_dvd⟩ | ⟨hr0, c₀, hc₀⟩
    · exact step_pair (θ 0) ((X 0 : MvPolynomial (Fin 2) K) • θ 1) (d 0) (d 1 + 1)
        ⟨mem_of_dvd_succ (θ 0) (hθd 0).1 h0_dvd, (hθd 0).2⟩
        ⟨x0_smul_mem 1, by simpa [add_comm] using
          isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd 1).2⟩
        (by
          rw [det_saitoMatrix_fin_two]
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hdet_eq : θ 0 (X 0) * (X 0 * θ 1 (X 1)) - X 0 * θ 1 (X 0) * θ 0 (X 1) =
              X 0 * (saitoMatrix θ).det := by
            rw [Matrix.det_fin_two]
            simp only [saitoMatrix_apply]
            ring
          rw [hdet_eq])
    · by_cases hc₀_zero : c₀ = 0
      · have h0_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ θ 0 (X 0) := by
          simpa [hc₀_zero] using hc₀
        exact step_pair (θ 0) ((X 0 : MvPolynomial (Fin 2) K) • θ 1) (d 0) (d 1 + 1)
          ⟨mem_of_dvd_succ (θ 0) (hθd 0).1 h0_dvd, (hθd 0).2⟩
          ⟨x0_smul_mem 1, by simpa [add_comm] using
            isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd 1).2⟩
          (by
            rw [det_saitoMatrix_fin_two]
            simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            have hdet_eq : θ 0 (X 0) * (X 0 * θ 1 (X 1)) - X 0 * θ 1 (X 0) * θ 0 (X 1) =
                X 0 * (saitoMatrix θ).det := by
              rw [Matrix.det_fin_two]
              simp only [saitoMatrix_apply]
              ring
            rw [hdet_eq])
      · rcases exists_coeff_dvd_pow_succ_of_isHomogeneous_of_pow_dvd
            ((isHomogeneousDeriv_iff.mp (hθd 1).2) 0) (hdiv_r 1) with ⟨_, h1_dvd⟩ | ⟨hr1, c₁, hc₁⟩
        · exact step_pair ((X 0 : MvPolynomial (Fin 2) K) • θ 0) (θ 1) (d 0 + 1) (d 1)
            ⟨x0_smul_mem 0, by simpa [add_comm] using
              isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd 0).2⟩
            ⟨mem_of_dvd_succ (θ 1) (hθd 1).1 h1_dvd, (hθd 1).2⟩
            (by
              rw [det_saitoMatrix_fin_two]
              simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
              have hdet_eq : X 0 * θ 0 (X 0) * θ 1 (X 1) - θ 1 (X 0) * (X 0 * θ 0 (X 1)) =
                  X 0 * (saitoMatrix θ).det := by
                rw [Matrix.det_fin_two]
                simp only [saitoMatrix_apply]
                ring
              rw [hdet_eq])
        · by_cases hc₁_zero : c₁ = 0
          · have h1_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ θ 1 (X 0) := by
              simpa [hc₁_zero] using hc₁
            exact step_pair ((X 0 : MvPolynomial (Fin 2) K) • θ 0) (θ 1) (d 0 + 1) (d 1)
              ⟨x0_smul_mem 0, by simpa [add_comm] using
                isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd 0).2⟩
              ⟨mem_of_dvd_succ (θ 1) (hθd 1).1 h1_dvd, (hθd 1).2⟩
              (by
                rw [det_saitoMatrix_fin_two]
                simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
                have hdet_eq : X 0 * θ 0 (X 0) * θ 1 (X 1) - θ 1 (X 0) * (X 0 * θ 0 (X 1)) =
                    X 0 * (saitoMatrix θ).det := by
                  rw [Matrix.det_fin_two]
                  simp only [saitoMatrix_apply]
                  ring
                rw [hdet_eq])
          · rcases le_total (d 0) (d 1) with hd01 | hd10
            · let f : MvPolynomial (Fin 2) K := C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0)
              let η₁ := θ 1 - f • θ 0
              have hf_hom : f.IsHomogeneous (d 1 - d 0) := by
                simpa only [one_mul] using
                  ((MvPolynomial.isHomogeneous_X K 1).pow (d 1 - d 0)).C_mul (c₁ * c₀⁻¹)
              have hη₁_hom : IsHomogeneousDeriv η₁ (d 1) := by
                have hfsm := isHomogeneousDeriv_smul hf_hom (hθd 0).2
                rw [show d 1 - d 0 + d 0 = d 1 by omega] at hfsm
                rw [isHomogeneousDeriv_iff]
                intro i
                simpa [η₁, sub_eq_add_neg] using
                  (isHomogeneousDeriv_iff.mp (hθd 1).2 i).add (isHomogeneousDeriv_iff.mp hfsm i).neg
              have hη₁_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ η₁ (X 0) := by
                have hpow : X 1 ^ (d 1 - d 0) * X 1 ^ (d 0 - r) =
                    (X 1 : MvPolynomial (Fin 2) K) ^ (d 1 - r) := by
                  rw [← pow_add, show d 1 - d 0 + (d 0 - r) = d 1 - r by omega]
                have hpoly : η₁ (X 0) =
                    (θ 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) -
                      f * (θ 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) := by
                  simp only [η₁, f, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
                    Pi.smul_apply, smul_eq_mul]
                  calc θ 1 (X 0) - C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0) * θ 0 (X 0)
                      = (θ 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) -
                          C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0) *
                            (θ 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) +
                          C c₁ * X 0 ^ r * X 1 ^ (d 1 - r) -
                          C (c₁ * c₀⁻¹ * c₀) * X 0 ^ r *
                            (X 1 ^ (d 1 - d 0) * X 1 ^ (d 0 - r)) := by
                        rw [map_mul (C : K →+* MvPolynomial (Fin 2) K) (c₁ * c₀⁻¹) c₀]
                        ring
                    _ = (θ 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) -
                          C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0) *
                            (θ 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) := by
                        rw [inv_mul_cancel_right₀ hc₀_zero, hpow, add_sub_cancel_right]
                rw [hpoly]
                exact dvd_sub hc₁ (dvd_mul_of_dvd_right hc₀ f)
              exact step_pair ((X 0 : MvPolynomial (Fin 2) K) • θ 0) η₁ (d 0 + 1) (d 1)
                ⟨x0_smul_mem 0, by simpa [add_comm] using
                  isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd 0).2⟩
                ⟨mem_of_dvd_succ η₁ ((logDerMultiSubmodule B m').sub_mem (hθd 1).1
                  ((logDerMultiSubmodule B m').smul_mem f (hθd 0).1)) hη₁_dvd, hη₁_hom⟩
                (by
                  rw [det_saitoMatrix_fin_two]
                  simp only [η₁, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
                    smul_eq_mul]
                  have hdet_eq : X 0 * θ 0 (X 0) * (θ 1 (X 1) - f * θ 0 (X 1)) -
                      (θ 1 (X 0) - f * θ 0 (X 0)) * (X 0 * θ 0 (X 1)) =
                      X 0 * (saitoMatrix θ).det := by
                    rw [Matrix.det_fin_two]
                    simp only [saitoMatrix_apply]
                    ring
                  rw [hdet_eq])
            · let f : MvPolynomial (Fin 2) K := C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1)
              let η₀ := θ 0 - f • θ 1
              have hf_hom : f.IsHomogeneous (d 0 - d 1) := by
                simpa only [one_mul] using
                  ((MvPolynomial.isHomogeneous_X K 1).pow (d 0 - d 1)).C_mul (c₀ * c₁⁻¹)
              have hη₀_hom : IsHomogeneousDeriv η₀ (d 0) := by
                have hfsm := isHomogeneousDeriv_smul hf_hom (hθd 1).2
                rw [show d 0 - d 1 + d 1 = d 0 by omega] at hfsm
                rw [isHomogeneousDeriv_iff]
                intro i
                simpa [η₀, sub_eq_add_neg] using
                  (isHomogeneousDeriv_iff.mp (hθd 0).2 i).add (isHomogeneousDeriv_iff.mp hfsm i).neg
              have hη₀_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ η₀ (X 0) := by
                have hpow : X 1 ^ (d 0 - d 1) * X 1 ^ (d 1 - r) =
                    (X 1 : MvPolynomial (Fin 2) K) ^ (d 0 - r) := by
                  rw [← pow_add, show d 0 - d 1 + (d 1 - r) = d 0 - r by omega]
                have hpoly : η₀ (X 0) =
                    (θ 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) -
                      f * (θ 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) := by
                  simp only [η₀, f, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
                    Pi.smul_apply, smul_eq_mul]
                  calc θ 0 (X 0) - C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1) * θ 1 (X 0)
                      = (θ 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) -
                          C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1) *
                            (θ 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) +
                          C c₀ * X 0 ^ r * X 1 ^ (d 0 - r) -
                          C (c₀ * c₁⁻¹ * c₁) * X 0 ^ r *
                            (X 1 ^ (d 0 - d 1) * X 1 ^ (d 1 - r)) := by
                        rw [map_mul (C : K →+* MvPolynomial (Fin 2) K) (c₀ * c₁⁻¹) c₁]
                        ring
                    _ = (θ 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) -
                          C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1) *
                            (θ 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) := by
                        rw [inv_mul_cancel_right₀ hc₁_zero, hpow, add_sub_cancel_right]
                rw [hpoly]
                exact dvd_sub hc₀ (dvd_mul_of_dvd_right hc₁ f)
              exact step_pair η₀ ((X 0 : MvPolynomial (Fin 2) K) • θ 1) (d 0) (d 1 + 1)
                ⟨mem_of_dvd_succ η₀ ((logDerMultiSubmodule B m').sub_mem (hθd 0).1
                  ((logDerMultiSubmodule B m').smul_mem f (hθd 1).1)) hη₀_dvd, hη₀_hom⟩
                ⟨x0_smul_mem 1, by simpa [add_comm] using
                  isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd 1).2⟩
                (by
                  rw [det_saitoMatrix_fin_two]
                  simp only [η₀, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
                    smul_eq_mul]
                  have hdet_eq : (θ 0 (X 0) - f * θ 1 (X 0)) * (X 0 * θ 1 (X 1)) -
                      X 0 * θ 1 (X 0) * (θ 0 (X 1) - f * θ 1 (X 1)) =
                      X 0 * (saitoMatrix θ).det := by
                    rw [Matrix.det_fin_two]
                    simp only [saitoMatrix_apply]
                    ring
                  rw [hdet_eq])

/-- **Ziegler's coordinate `2`-dimensional freeness theorem**: over an arbitrary field `K`, every
central multiarrangement on `Fin 2 → K` is free. -/
theorem isFreeMultiCoord_fin_two (A : Finset (ℙ K (Dual K (Fin 2 → K))))
    (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) : IsFreeMultiCoord A k :=
  isFreeMultiCoord_fin_two_of_sum_eq (∑ H ∈ A, k H) A k rfl

/-- **Ziegler's `2`-dimensional freeness theorem**: over an arbitrary field `K`, every central
multiarrangement in a `2`-dimensional vector space `V` is free. -/
theorem isFreeMultiCentral_of_finrank_eq_two [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k := by
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  rw [isFreeMultiCentral_iff_of_equiv e]
  exact isFreeMultiCoord_fin_two (mapCentral e A) (k ∘ mapDual e.symm)

end DimensionTwoFreeness

end HyperplaneArrangement
