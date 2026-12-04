module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.ConvolutionAlgebra
public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.MinisculeCosetCount
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The Normalized Harish-Chandra–Satake Constant-Term Transform

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2`, fraction field
`F`, and uniformizer `ϖ`, this module defines the normalized Harish-Chandra–Satake constant-term
transform `satakeConstantTransform` from `SphericalHeckeAlgebra 𝒪 F n` into the `n`-variable
Laurent polynomial algebra `AddMonoidAlgebra ℂ (Fin n → ℤ)`, establishes its unipotent orbital
coefficient formula, `ℂ`-algebra homomorphism property, dominance upper-triangularity, nonvanishing
diagonal leading coefficient `(q^(1/2)) ^ τ(λ)`, injectivity, commutativity of the spherical Hecke
algebra, explicit miniscule evaluations `𝒮(T_k) = (q^(1/2))^(k(n - k)) e_k(X)` and
`𝒮(T_n⁻¹) = (X_0 ⋯ X_{n-1})⁻¹`, generation by `{T_1, ..., T_n, T_n⁻¹}`, `S_n`-symmetry of the
image (`satakeSymmetricTransform`), concrete rank-`2` `2`-adic and `3`-adic evaluations, and
unnormalized asymmetry sharpness for `n ≥ 2` under standard Lean axioms.

## Main declarations

* `SphericalHecke.coweightPermAddEquiv`, `SphericalHecke.laurentPermEquiv`,
  `SphericalHecke.symmetricLaurentSubalgebra`: `S_n`-symmetric Laurent polynomial subalgebra.
* `SphericalHecke.sqrtResidueCard`, `SphericalHecke.modularHalfWeight`,
  `SphericalHecke.weightedConstantTransform`, `SphericalHecke.satakeConstantTransform`,
  `SphericalHecke.unnormalizedConstantTransform`.
* `SphericalHecke.coeff_satakeConstantTransform_doubleCosetIndicator`,
  `SphericalHecke.coweightDominates_of_coeff_satake_cartanHecke_ne_zero`,
  `SphericalHecke.coeff_self_satake_cartanHecke`,
  `SphericalHecke.satakeConstantTransform_injective`,
  `SphericalHecke.SphericalHeckeAlgebra.mul_comm`,
  `SphericalHecke.instCommRingSphericalHeckeAlgebra`.
* `SphericalHecke.esymmLaurent`, `SphericalHecke.satakeConstantTransform_minisculeHecke`,
  `SphericalHecke.satakeConstantTransform_centralInvHecke`,
  `SphericalHecke.adjoin_miniscule_and_centralInv_eq_top`,
  `SphericalHecke.satakeConstantTransform_mem_symmetric`,
  `SphericalHecke.satakeSymmetricTransform`, `SphericalHecke.satakeSymmetricTransform_injective`.
* `SphericalHecke.padicTwoSatakePolynomial`, `SphericalHecke.padicThreeSatakePolynomial`,
  `SphericalHecke.unnormalizedConstantTransform_minisculeOne_not_symmetric`.
-/

@[expose] public section

noncomputable section

namespace SphericalHecke

/-! ### 1. Laurent Polynomials, Modular Half-Weight, and the Constant-Term Transform -/

/-- Coordinate permutation `μ ↦ μ ∘ σ⁻¹` as an additive automorphism of `Fin n → ℤ`. -/
def coweightPermAddEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun μ i := μ (σ.symm i)
  invFun μ i := μ (σ i)
  left_inv μ := funext fun i ↦ by simp
  right_inv μ := funext fun i ↦ by simp
  map_add' _ _ := funext fun _ ↦ rfl

/-- `S_n`-action by `ℂ`-algebra automorphisms on the Laurent polynomial algebra
`AddMonoidAlgebra ℂ (Fin n → ℤ)` permuting the variables `X_i ↦ X_{σ(i)}`. -/
def laurentPermEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  AddMonoidAlgebra.domCongr ℂ ℂ (coweightPermAddEquiv n σ)

@[scoped simp]
theorem laurentPermEquiv_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) (c : ℂ) :
    laurentPermEquiv n σ (AddMonoidAlgebra.single μ c) =
      AddMonoidAlgebra.single (fun i ↦ μ (σ.symm i)) c :=
  AddMonoidAlgebra.domCongr_single (coweightPermAddEquiv n σ) μ c

/-- Subalgebra `ℂ[X_0^{±1}, ..., X_{n-1}^{±1}]^{S_n}` of `S_n`-symmetric Laurent polynomials. -/
def symmetricLaurentSubalgebra (n : ℕ) : Subalgebra ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ)) where
  carrier := {P | ∀ σ : Equiv.Perm (Fin n), laurentPermEquiv n σ P = P}
  mul_mem' hP hQ σ := by rw [map_mul, hP σ, hQ σ]
  one_mem' σ := map_one (laurentPermEquiv n σ)
  add_mem' hP hQ σ := by rw [map_add, hP σ, hQ σ]
  zero_mem' σ := map_zero (laurentPermEquiv n σ)
  algebraMap_mem' c σ := AlgEquiv.commutes (laurentPermEquiv n σ) c

/-- Positive square root `q^(1/2) ∈ ℂˣ` of the residue field cardinality `q = residueCard 𝒪`. -/
def sqrtResidueCard (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] : ℂˣ :=
  have hq_pos : (0 : ℝ) < (residueCard 𝒪 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_residueCard 𝒪)
  have hsqrt_ne : (Complex.ofReal (Real.sqrt (residueCard 𝒪 : ℝ)) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact Real.sqrt_ne_zero'.mpr hq_pos
  Units.mk0 (Complex.ofReal (Real.sqrt (residueCard 𝒪 : ℝ))) hsqrt_ne

/-- Squaring `sqrtResidueCard 𝒪` recovers `(residueCard 𝒪 : ℂ)`. -/
theorem sqrtResidueCard_sq (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] :
    ((sqrtResidueCard 𝒪 : ℂ) ^ 2) = (residueCard 𝒪 : ℂ) := by
  have hq_nonneg : (0 : ℝ) ≤ (residueCard 𝒪 : ℝ) := Nat.cast_nonneg (residueCard 𝒪)
  change (Complex.ofReal (Real.sqrt (residueCard 𝒪 : ℝ))) ^ 2 = (residueCard 𝒪 : ℂ)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hq_nonneg, Complex.ofReal_natCast]

/-- Even integer powers of `sqrtResidueCard 𝒪` evaluate to powers of `residueCard 𝒪`. -/
theorem sqrtResidueCard_zpow_two_mul (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] (m : ℕ) :
    ((sqrtResidueCard 𝒪 ^ (2 * (m : ℤ)) : ℂˣ) : ℂ) = ((residueCard 𝒪 ^ m : ℕ) : ℂ) := by
  rw [Units.val_zpow_eq_zpow_val, zpow_mul, zpow_ofNat, sqrtResidueCard_sq, zpow_natCast,
    Nat.cast_pow]

/-- Borel modular half-density weight `δ_B^(1/2)(μ) = (q^(1/2))^(-τ(μ)) ∈ ℂˣ`. -/
def modularHalfWeight (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] {n : ℕ} (μ : Fin n → ℤ) : ℂˣ :=
  sqrtResidueCard 𝒪 ^ (-weylDoubleSum μ)

@[scoped simp]
theorem modularHalfWeight_zero (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] {n : ℕ} :
    modularHalfWeight 𝒪 (0 : Fin n → ℤ) = 1 := by
  simp [modularHalfWeight]

/-- Multiplicativity of `modularHalfWeight` under coweight addition. -/
theorem modularHalfWeight_add (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] {n : ℕ} (μ ν : Fin n → ℤ) :
    modularHalfWeight 𝒪 (μ + ν) = modularHalfWeight 𝒪 μ * modularHalfWeight 𝒪 ν := by
  rw [modularHalfWeight, modularHalfWeight, modularHalfWeight, weylDoubleSum_add, neg_add,
    zpow_add]

/-- Weighted Iwasawa constant-term `ℂ`-algebra homomorphism associated to any multiplicative weight
`w : (Fin n → ℤ) → ℂ` satisfying `w 0 = 1` and `w (μ + ν) = w μ * w ν`. -/
def weightedConstantTransform (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ)
    (w : (Fin n → ℤ) → ℂ) (hw0 : w 0 = 1) (hw_add : ∀ μ ν, w (μ + ν) = w μ * w ν) :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) where
  toFun f :=
    f.toCosetFinsupp.sum fun q c ↦
      AddMonoidAlgebra.single (iwasawaWeight 𝒪 F q) (c * w (iwasawaWeight 𝒪 F q))
  map_one' := by
    rw [SphericalHeckeAlgebra.toCosetFinsupp_one,
      Finsupp.sum_single_index (by rw [zero_mul, AddMonoidAlgebra.single_zero]),
      iwasawaWeight_one, hw0, one_mul]
    rfl
  map_mul' f₁ f₂ := by
    change (f₁.toCosetFinsupp.sum fun p c₁ ↦
        c₁ • Finsupp.equivMapDomain (MulAction.toPerm (Quotient.out p))
          f₂.toCosetFinsupp).sum
        (fun q c ↦ AddMonoidAlgebra.single (iwasawaWeight 𝒪 F q) (c * w (iwasawaWeight 𝒪 F q))) =
      (f₁.toCosetFinsupp.sum fun p c₁ ↦
        AddMonoidAlgebra.single (iwasawaWeight 𝒪 F p) (c₁ * w (iwasawaWeight 𝒪 F p))) *
      (f₂.toCosetFinsupp.sum fun r c₂ ↦
        AddMonoidAlgebra.single (iwasawaWeight 𝒪 F r) (c₂ * w (iwasawaWeight 𝒪 F r)))
    rw [Finsupp.sum_sum_index
      (fun _ ↦ by rw [zero_mul, AddMonoidAlgebra.single_zero])
      (fun _ _ _ ↦ by rw [add_mul, AddMonoidAlgebra.single_add]),
      Finsupp.sum_mul]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun _ ↦ by rw [zero_mul, AddMonoidAlgebra.single_zero]),
      Finsupp.mul_sum]
    obtain ⟨b_p, hb_p, k_p, hk_p, hout_p⟩ :=
      exists_borel_mul_integralGL (𝒪 := 𝒪) (Quotient.out p)
    have hperm_eq :
        MulAction.toPerm (Quotient.out p) =
          (MulAction.toPerm b_p : Equiv.Perm (GL (Fin n) F ⧸ integralGL 𝒪 F n)) *
            MulAction.toPerm k_p := by
      ext q
      simp [hout_p, mul_smul]
    have hf₂_kp :
        Finsupp.equivMapDomain (MulAction.toPerm k_p) f₂.toCosetFinsupp =
          f₂.toCosetFinsupp := by
      ext r
      simp only [Finsupp.equivMapDomain_apply, MulAction.toPerm_symm_apply]
      exact f₂.left_invariant' k_p⁻¹ ((integralGL 𝒪 F n).inv_mem hk_p) r
    have hmap_bp :
        Finsupp.equivMapDomain (MulAction.toPerm (Quotient.out p)) f₂.toCosetFinsupp =
          Finsupp.equivMapDomain (MulAction.toPerm b_p) f₂.toCosetFinsupp := by
      rw [hperm_eq, Equiv.Perm.mul_def, Finsupp.equivMapDomain_trans, hf₂_kp]
    rw [hmap_bp, Finsupp.sum_equivMapDomain]
    have hout_eq : QuotientGroup.mk (Quotient.out p) = p := Quotient.out_eq p
    have hwp : iwasawaWeight 𝒪 F p = borelWeight 𝒪 F ⟨b_p, hb_p⟩ := by
      have hp_eq : p = QuotientGroup.mk b_p := by
        rw [← hout_eq, hout_p, QuotientGroup.eq]
        simpa [mul_assoc] using (integralGL 𝒪 F n).inv_mem hk_p
      rw [hp_eq, iwasawaWeight_mk_of_mem_borel hb_p]
    refine Finsupp.sum_congr fun r _ ↦ ?_
    have hwr :
        iwasawaWeight 𝒪 F ((MulAction.toPerm b_p) r) =
          iwasawaWeight 𝒪 F p + iwasawaWeight 𝒪 F r := by
      change iwasawaWeight 𝒪 F (b_p • r) = _
      rw [iwasawaWeight_smul_of_mem_borel hb_p r, hwp]
    rw [hwr, hw_add, AddMonoidAlgebra.single_mul_single]
    congr 1
    simp only [smul_eq_mul]
    ring
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ :=
    Finsupp.sum_add_index'
      (fun _ ↦ by rw [zero_mul, AddMonoidAlgebra.single_zero])
      (fun _ _ _ ↦ by rw [add_mul, AddMonoidAlgebra.single_add])
  commutes' c := by
    change (c • (1 : SphericalHeckeAlgebra 𝒪 F n)).toCosetFinsupp.sum
        (fun q a ↦ AddMonoidAlgebra.single (iwasawaWeight 𝒪 F q) (a * w (iwasawaWeight 𝒪 F q))) =
      algebraMap ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ)) c
    rw [SphericalHeckeAlgebra.toCosetFinsupp_smul, SphericalHeckeAlgebra.toCosetFinsupp_one,
      Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.sum_single_index (by rw [zero_mul, AddMonoidAlgebra.single_zero]),
      iwasawaWeight_one, hw0, mul_one, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
    simp

/-- The normalized Harish-Chandra–Satake constant-term `ℂ`-algebra homomorphism
`𝒮 : SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ)`. -/
def satakeConstantTransform (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  weightedConstantTransform 𝒪 F n (fun μ ↦ (modularHalfWeight 𝒪 μ : ℂ))
    (by simp) (fun μ ν ↦ by simp [modularHalfWeight_add])

/-- The unnormalized constant-term `ℂ`-algebra homomorphism omitting `δ_B^(1/2)`. -/
def unnormalizedConstantTransform (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  weightedConstantTransform 𝒪 F n (fun _ ↦ 1) rfl (fun _ _ ↦ (mul_one 1).symm)

/-- Defining finite coset sum of `satakeConstantTransform`. -/
theorem satakeConstantTransform_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (f : SphericalHeckeAlgebra 𝒪 F n) :
    satakeConstantTransform 𝒪 F n f =
      f.toCosetFinsupp.sum fun q c ↦
        AddMonoidAlgebra.single (iwasawaWeight 𝒪 F q)
          (c * (modularHalfWeight 𝒪 (iwasawaWeight 𝒪 F q) : ℂ)) :=
  rfl

/-! ### 2. Orbital Formula, Upper-Triangularity, Injectivity, and Commutativity -/

private theorem coeff_weightedConstantTransform_doubleCosetIndicator {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (w : (Fin n → ℤ) → ℂ) (hw0 : w 0 = 1)
    (hw_add : ∀ μ ν, w (μ + ν) = w μ * w ν) (g : GL (Fin n) F) (μ : Fin n → ℤ) :
    (weightedConstantTransform 𝒪 F n w hw0 hw_add (doubleCosetIndicator 𝒪 F g)).coeff μ =
      w μ * (Nat.card (unipotentOrbitalSet 𝒪 F hϖ g μ) : ℂ) := by
  classical
  let h := doubleCosetIndicator 𝒪 F g
  change (h.toCosetFinsupp.sum fun q c ↦
      AddMonoidAlgebra.single (iwasawaWeight 𝒪 F q) (c * w (iwasawaWeight 𝒪 F q))).coeff μ = _
  rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  let S_supp := h.toCosetFinsupp.support.filter (fun q ↦ iwasawaWeight 𝒪 F q = μ)
  have hsum_filter :
      (h.toCosetFinsupp.sum fun q c ↦
        if iwasawaWeight 𝒪 F q = μ then c * w (iwasawaWeight 𝒪 F q) else 0) =
      ∑ q ∈ S_supp, w μ := by
    rw [Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    by_cases hwq : iwasawaWeight 𝒪 F q = μ
    · rw [ite_eq_left hwq, ite_eq_left hwq, hwq]
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx_ne : h x ≠ 0 := Finsupp.mem_support_iff.mp hq
      have hx1 : h x = 1 := by
        rw [doubleCosetIndicator_apply] at hx_ne ⊢
        by_cases hx_dc : x ∈ glDoubleCoset 𝒪 F g
        · exact ite_eq_left hx_dc
        · exact False.elim (hx_ne (ite_eq_right hx_dc))
      change h x * w μ = w μ
      rw [hx1, one_mul]
    · rw [ite_eq_right hwq, ite_eq_right hwq]
  rw [hsum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hfin_orb : (unipotentOrbitalSet 𝒪 F hϖ g μ).Finite :=
    finite_unipotentOrbitalSet hϖ g μ
  let OrbFin : Finset (unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n) := hfin_orb.toFinset
  have hset_eq : (OrbFin : Set (unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n)) =
      unipotentOrbitalSet 𝒪 F hϖ g μ := by
    ext uq
    exact Set.Finite.mem_toFinset hfin_orb
  have hcard_orb : Nat.card (unipotentOrbitalSet 𝒪 F hϖ g μ) = OrbFin.card := by
    rw [← hset_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard_orb]
  congr 1
  refine Finset.card_bij
    (fun q hq ↦ (unipotentFiberEquiv hϖ μ).symm ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq_supp, hq_wt⟩ := Finset.mem_filter.mp hq
    rw [Set.Finite.mem_toFinset]
    let uq := (unipotentFiberEquiv hϖ μ).symm ⟨q, hq_wt⟩
    change uq ∈ unipotentOrbitalSet 𝒪 F hϖ g μ
    obtain ⟨u, hu_eq⟩ := QuotientGroup.mk_surjective uq
    rw [← hu_eq, mem_unipotentOrbitalSet_mk]
    have hfib_app : (unipotentFiberEquiv hϖ μ (QuotientGroup.mk u)).1 = q := by
      rw [hu_eq]
      exact congrArg Subtype.val ((unipotentFiberEquiv hϖ μ).apply_symm_apply ⟨q, hq_wt⟩)
    have hmk_eq :
        (QuotientGroup.mk (uniformizerDiag F hϖ μ * u.1) : GL (Fin n) F ⧸ integralGL 𝒪 F n) = q :=
      hfib_app
    have hval_ne : h (uniformizerDiag F hϖ μ * u.1) ≠ 0 := by
      rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, hmk_eq]
      exact Finsupp.mem_support_iff.mp hq_supp
    rw [doubleCosetIndicator_apply] at hval_ne
    by_contra hnot
    exact hval_ne (ite_eq_right hnot)
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 := congrArg (unipotentFiberEquiv hϖ μ) heq
    simp only [Equiv.apply_symm_apply] at h1
    exact congrArg Subtype.val h1
  · intro uq huq
    have huq_mem : uq ∈ unipotentOrbitalSet 𝒪 F hϖ g μ :=
      (Set.Finite.mem_toFinset hfin_orb).mp huq
    let q_sub := unipotentFiberEquiv hϖ μ uq
    refine ⟨q_sub.1, Finset.mem_filter.mpr ⟨?_, q_sub.2⟩, ?_⟩
    · rw [Finsupp.mem_support_iff]
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective uq
      have hu_dc : uniformizerDiag F hϖ μ * u.1 ∈ glDoubleCoset 𝒪 F g :=
        (mem_unipotentOrbitalSet_mk hϖ g μ u).mp huq_mem
      change h (uniformizerDiag F hϖ μ * u.1) ≠ 0
      rw [doubleCosetIndicator_apply, ite_eq_left hu_dc]
      exact one_ne_zero
    · exact (unipotentFiberEquiv hϖ μ).symm_apply_apply uq

/-- Unipotent orbital formula for the `μ`-th Laurent coefficient of `𝒮(1_{K_n g K_n})`. -/
theorem coeff_satakeConstantTransform_doubleCosetIndicator {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) (μ : Fin n → ℤ) :
    (satakeConstantTransform 𝒪 F n (doubleCosetIndicator 𝒪 F g)).coeff μ =
      (modularHalfWeight 𝒪 μ : ℂ) * (Nat.card (unipotentOrbitalSet 𝒪 F hϖ g μ) : ℂ) :=
  coeff_weightedConstantTransform_doubleCosetIndicator hϖ _ _ _ g μ

/-- Unipotent orbital formula for `unnormalizedConstantTransform` on `doubleCosetIndicator`. -/
theorem coeff_unnormalizedConstantTransform_doubleCosetIndicator {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) (μ : Fin n → ℤ) :
    (unnormalizedConstantTransform 𝒪 F n (doubleCosetIndicator 𝒪 F g)).coeff μ =
      (Nat.card (unipotentOrbitalSet 𝒪 F hϖ g μ) : ℂ) := by
  simpa [unnormalizedConstantTransform] using
    coeff_weightedConstantTransform_doubleCosetIndicator hϖ (fun _ ↦ (1 : ℂ)) rfl
      (fun _ _ ↦ (mul_one 1).symm) g μ

/-- Dominance upper-triangularity of `𝒮(1_{K_n ϖ^λ K_n})`: every nonzero monomial exponent `μ` is
dominated by `λ`. -/
theorem coweightDominates_of_coeff_satake_cartanHecke_ne_zero {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} {lam μ : Fin n → ℤ} (hlam : Antitone lam)
    (hne : (satakeConstantTransform 𝒪 F n (cartanHecke F hϖ lam)).coeff μ ≠ 0) :
    CoweightDominates μ lam := by
  rw [cartanHecke_def, coeff_satakeConstantTransform_doubleCosetIndicator hϖ] at hne
  have hcard_ne : Nat.card (unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) μ) ≠ 0 := by
    intro h0
    apply hne
    rw [h0, Nat.cast_zero, mul_zero]
  have hnonempty : (unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) μ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hcard_ne
    exact hcard_ne Nat.card_of_isEmpty
  obtain ⟨uq, huq⟩ := hnonempty
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective uq
  exact coweightDominates_of_uniformizerDiag_mul_unipotent_mem hϖ hlam u.2
    ((mem_unipotentOrbitalSet_mk hϖ _ μ u).mp huq)

/-- Nonvanishing diagonal leading coefficient of `𝒮(1_{K_n ϖ^λ K_n})` at `μ = λ`:
it equals `(q^(1/2)) ^ τ(λ) ≠ 0`. -/
theorem coeff_self_satake_cartanHecke {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    (satakeConstantTransform 𝒪 F n (cartanHecke F hϖ lam)).coeff lam =
      ((sqrtResidueCard 𝒪 ^ weylDoubleSum lam : ℂˣ) : ℂ) := by
  rw [cartanHecke_def, coeff_satakeConstantTransform_doubleCosetIndicator hϖ,
    natCard_unipotentOrbitalSet_cartan hϖ hlam, ← sqrtResidueCard_zpow_two_mul 𝒪]
  have hw_nonneg : 0 ≤ weylDoubleSum lam := weylDoubleSum_nonneg_of_antitone hlam
  have htoNat : ((weylDoubleSum lam).toNat : ℤ) = weylDoubleSum lam :=
    Int.toNat_of_nonneg hw_nonneg
  rw [htoNat, modularHalfWeight, ← Units.val_mul, ← zpow_add]
  congr 2
  ring

private theorem coeff_finset_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (μ : Fin n → ℤ) :
    (∑ x ∈ s, g x).coeff μ = ∑ x ∈ s, (g x).coeff μ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-- Injectivity of the normalized Harish-Chandra–Satake constant-term transform in all ranks. -/
theorem satakeConstantTransform_injective (𝒪 F : Type*)
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    Function.Injective (satakeConstantTransform 𝒪 F n) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro f hf0
  by_contra hf_ne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨S_c, hS_spec, hf_sum⟩ := eq_sum_cartanHecke (𝒪 := 𝒪) (F := F) hϖ f
  have hS_nonempty : S_c.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hf_sum
    exact hf_ne hf_sum
  have hfin_max :
      ∃ lam_star ∈ S_c, ∀ lam ∈ S_c, CoweightDominates lam_star lam → lam = lam_star := by
    classical
    revert hS_nonempty
    refine Finset.induction_on S_c (fun h ↦ False.elim (Finset.not_nonempty_empty h)) ?_
    intro a s _ ih _
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_s, hm_max⟩ := ih hs
      by_cases hma : CoweightDominates m a
      · refine ⟨a, Finset.mem_insert_self a s, fun b hb h_ab ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb_s
        · rfl
        · have h_mb : CoweightDominates m b := hma.trans h_ab
          have hbm : b = m := hm_max b hb_s h_mb
          subst hbm
          exact CoweightDominates.antisymm hma h_ab
      · refine ⟨m, Finset.mem_insert_of_mem hm_s, fun b hb h_mb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb_s
        · exact False.elim (hma h_mb)
        · exact hm_max b hb_s h_mb
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun b hb _ ↦ Finset.mem_singleton.mp hb⟩
  obtain ⟨lam_star, hstar_mem, hstar_max⟩ := hfin_max
  have hcoeff0 : (satakeConstantTransform 𝒪 F n f).coeff lam_star = 0 := by
    rw [hf0]
    rfl
  rw [hf_sum, map_sum, coeff_finset_sum_apply] at hcoeff0
  have hsingle_term :
      (∑ lam ∈ S_c,
        (satakeConstantTransform 𝒪 F n
          (f (uniformizerDiag F hϖ lam) • cartanHecke F hϖ lam)).coeff lam_star) =
      f (uniformizerDiag F hϖ lam_star) *
        ((sqrtResidueCard 𝒪 ^ weylDoubleSum lam_star : ℂˣ) : ℂ) := by
    rw [Finset.sum_eq_single lam_star]
    · rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        coeff_self_satake_cartanHecke hϖ (hS_spec lam_star hstar_mem).1]
    · intro lam hlam hne_lam
      rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      by_cases hcoeff_ne :
          (satakeConstantTransform 𝒪 F n (cartanHecke F hϖ lam)).coeff lam_star = 0
      · rw [hcoeff_ne, mul_zero]
      · have hdom := coweightDominates_of_coeff_satake_cartanHecke_ne_zero hϖ
          (hS_spec lam hlam).1 hcoeff_ne
        exact False.elim (hne_lam (hstar_max lam hlam hdom))
    · intro hnot
      exact False.elim (hnot hstar_mem)
  rw [hsingle_term] at hcoeff0
  exact mul_ne_zero (hS_spec lam_star hstar_mem).2
    (Units.ne_zero (sqrtResidueCard 𝒪 ^ weylDoubleSum lam_star)) hcoeff0

/-- Commutativity of coset convolution in `SphericalHeckeAlgebra 𝒪 F n`. -/
theorem SphericalHeckeAlgebra.mul_comm {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (f₁ f₂ : SphericalHeckeAlgebra 𝒪 F n) :
    f₁ * f₂ = f₂ * f₁ := by
  apply satakeConstantTransform_injective 𝒪 F n
  rw [map_mul, map_mul, CommMagma.mul_comm]

/-- Commutative ring structure on `SphericalHeckeAlgebra 𝒪 F n` over a DVR with finite residue
field. -/
scoped instance instCommRingSphericalHeckeAlgebra {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} :
    CommRing (SphericalHeckeAlgebra 𝒪 F n) where
  __ := instRingSphericalHeckeAlgebra
  mul_comm := SphericalHeckeAlgebra.mul_comm

/-! ### 3. Miniscule Evaluations, Generation, and `S_n`-Symmetry -/

/-- The `k`-th elementary symmetric Laurent polynomial `e_k(X_0, ..., X_{n-1})` inside
`AddMonoidAlgebra ℂ (Fin n → ℤ)`. -/
def esymmLaurent (n k : ℕ) : AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    AddMonoidAlgebra.single (indicatorCoweight S) 1

/-- Definitional formula for `esymmLaurent`. -/
theorem esymmLaurent_def (n k : ℕ) :
    esymmLaurent n k =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        AddMonoidAlgebra.single (indicatorCoweight S) 1 :=
  rfl

/-- Every elementary symmetric Laurent polynomial `esymmLaurent n k` is `S_n`-symmetric. -/
theorem esymmLaurent_mem_symmetric (n k : ℕ) :
    esymmLaurent n k ∈ symmetricLaurentSubalgebra n := by
  intro σ
  unfold esymmLaurent
  rw [map_sum]
  simp_rw [laurentPermEquiv_single]
  have hind_perm : ∀ S : Finset (Fin n),
      (fun i ↦ indicatorCoweight S (σ.symm i)) = indicatorCoweight (S.map σ.toEmbedding) := by
    intro S
    funext i
    simp only [indicatorCoweight_def, Finset.mem_map_equiv]
  simp_rw [hind_perm]
  refine Finset.sum_bij (fun S _ ↦ S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hS.2⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hT.2⟩
    · ext i
      simp
  · intro _ _
    rfl

/-- Explicit Satake evaluation on every miniscule Hecke operator (`0 ≤ k ≤ n`):
`𝒮(T_k) = (q^(1/2))^(k(n - k)) • e_k(X_0, ..., X_{n-1})`. -/
theorem satakeConstantTransform_minisculeHecke {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n k : ℕ} (hk : k ≤ n) :
    satakeConstantTransform 𝒪 F n (minisculeHecke F hϖ n k) =
      ((sqrtResidueCard 𝒪 : ℂ) ^ (k * (n - k))) • esymmLaurent n k := by
  ext μ
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, esymmLaurent, coeff_finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [minisculeHecke_def, cartanHecke_def, coeff_satakeConstantTransform_doubleCosetIndicator hϖ]
  by_cases hex : ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, indicatorCoweight S = μ
  · obtain ⟨S, hS_mem, rfl⟩ := hex
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
    have hrhs_one :
        (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          if indicatorCoweight T = indicatorCoweight S then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hTS
        have hne_ind : indicatorCoweight T ≠ indicatorCoweight S := by
          intro heq
          apply hTS
          ext i
          have hi := congrFun heq i
          dsimp only [indicatorCoweight_def] at hi
          by_cases hiT : i ∈ T
          · by_cases hiS : i ∈ S
            · simp [hiT, hiS]
            · simp [hiT, hiS] at hi
          · by_cases hiS : i ∈ S
            · simp [hiT, hiS] at hi
            · simp [hiT, hiS]
        exact ite_eq_right hne_ind
      · intro hnot
        exact False.elim (hnot hS_mem)
    rw [hrhs_one, mul_one, ← hS_card, natCard_unipotentOrbitalSet_miniscule hϖ S,
      ← sqrtResidueCard_zpow_two_mul 𝒪, modularHalfWeight, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, ← zpow_add₀ (Units.ne_zero (sqrtResidueCard 𝒪)),
      weylDoubleSum_indicatorCoweight]
    have hexp_clean :
        -((subsetInversionCount S : ℤ) - (subsetCoinversionCount S : ℤ)) +
          2 * (subsetInversionCount S : ℤ) =
        ((S.card * (n - S.card) : ℕ) : ℤ) := by
      have hpart := subsetInversion_add_coinversion S
      omega
    rw [hexp_clean, zpow_natCast]
  · push Not at hex
    have hrhs_zero :
        (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          if indicatorCoweight T = μ then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun T hT ↦ ite_eq_right (hex T hT)
    rw [hrhs_zero, mul_zero]
    have hempty :
        unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ (minisculeCoweight n k)) μ = ∅ := by
      ext uq
      simp only [Set.mem_empty_iff_false, iff_false]
      intro huq
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective uq
      have hmem_dc := (mem_unipotentOrbitalSet_mk hϖ _ μ u).mp huq
      obtain ⟨S, ⟨hScard, hμS⟩, _⟩ := exists_finset_of_mem_miniscule_doubleCoset hϖ hk u.2 hmem_dc
      exact hex S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) hμS.symm
    rw [hempty, Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]

/-- Explicit Satake evaluation on `T_n⁻¹`: `𝒮(T_n⁻¹) = (X_0 ⋯ X_{n-1})⁻¹`. -/
theorem satakeConstantTransform_centralInvHecke {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    satakeConstantTransform 𝒪 F n (centralInvHecke F hϖ n) =
      AddMonoidAlgebra.single (fun _ ↦ -1) 1 := by
  have h1 :
      minisculeHecke F hϖ n n * centralInvHecke F hϖ n = 1 :=
    minisculeHecke_self_mul_centralInvHecke hϖ n
  have hmap := congrArg (satakeConstantTransform 𝒪 F n) h1
  rw [map_mul, map_one, satakeConstantTransform_minisculeHecke hϖ le_rfl, Nat.sub_self,
    mul_zero, pow_zero, one_smul] at hmap
  have he_n : esymmLaurent n n = AddMonoidAlgebra.single (fun _ ↦ 1) 1 := by
    unfold esymmLaurent
    have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      ext S
      rw [Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      · rintro rfl
        simp
    rw [hpow, Finset.sum_singleton]
    congr 1
    funext i
    simp [indicatorCoweight_def]
  rw [he_n] at hmap
  have hmul_inv :
      AddMonoidAlgebra.single (fun _ : Fin n ↦ (1 : ℤ)) (1 : ℂ) *
        AddMonoidAlgebra.single (fun _ : Fin n ↦ (-1 : ℤ)) (1 : ℂ) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : ((fun _ : Fin n ↦ (1 : ℤ)) + fun _ ↦ (-1 : ℤ)) = 0 := by
      ext _
      simp
    rw [h0]
    rfl
  calc
    satakeConstantTransform 𝒪 F n (centralInvHecke F hϖ n)
      = (AddMonoidAlgebra.single (fun _ : Fin n ↦ (-1 : ℤ)) (1 : ℂ) *
          AddMonoidAlgebra.single (fun _ : Fin n ↦ (1 : ℤ)) (1 : ℂ)) *
          satakeConstantTransform 𝒪 F n (centralInvHecke F hϖ n) := by
          rw [CommMagma.mul_comm (AddMonoidAlgebra.single (fun _ : Fin n ↦ (-1 : ℤ)) 1),
            hmul_inv, one_mul]
    _ = AddMonoidAlgebra.single (fun _ : Fin n ↦ (-1 : ℤ)) (1 : ℂ) *
          (AddMonoidAlgebra.single (fun _ : Fin n ↦ (1 : ℤ)) (1 : ℂ) *
            satakeConstantTransform 𝒪 F n (centralInvHecke F hϖ n)) := by
          rw [mul_assoc]
    _ = AddMonoidAlgebra.single (fun _ ↦ -1) 1 := by
          rw [hmap, mul_one]

private theorem eq_of_coweightDominates_add {n : ℕ} {a b μ₁ μ₂ : Fin n → ℤ}
    (ha : CoweightDominates a μ₁) (hb : CoweightDominates b μ₂) (hab : a + b = μ₁ + μ₂) :
    a = μ₁ ∧ b = μ₂ := by
  have ha_rev : CoweightDominates μ₁ a := by
    refine ⟨ha.1.symm, fun r hr ↦ ?_⟩
    have h1 := ha.2 r hr
    have h2 := hb.2 r hr
    have hsum_ab :
        (∑ j : Fin r, a (Fin.castLE hr j)) + (∑ j : Fin r, b (Fin.castLE hr j)) =
          (∑ j : Fin r, μ₁ (Fin.castLE hr j)) + (∑ j : Fin r, μ₂ (Fin.castLE hr j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ congrFun hab (Fin.castLE hr j)
    linarith
  have ha_eq : a = μ₁ := CoweightDominates.antisymm ha ha_rev
  subst ha_eq
  exact ⟨rfl, add_left_cancel hab⟩

private theorem coeff_mul_dominant_eq {n : ℕ}
    {P Q : AddMonoidAlgebra ℂ (Fin n → ℤ)} {μ₁ μ₂ : Fin n → ℤ}
    (hP : ∀ ν, P.coeff ν ≠ 0 → CoweightDominates ν μ₁)
    (hQ : ∀ ν, Q.coeff ν ≠ 0 → CoweightDominates ν μ₂) :
    (P * Q).coeff (μ₁ + μ₂) = P.coeff μ₁ * Q.coeff μ₂ := by
  have hPQ :
      P * Q =
        P.coeff.sum fun a c₁ ↦
          Q.coeff.sum fun b c₂ ↦ AddMonoidAlgebra.single (a + b) (c₁ * c₂) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P, ← AddMonoidAlgebra.sum_coeff_single Q]
    rw [Finsupp.sum_mul]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun b _ ↦ ?_
    exact AddMonoidAlgebra.single_mul_single a b _ _
  have hexpand :
      (P * Q).coeff (μ₁ + μ₂) =
        P.coeff.support.sum fun a ↦
          Q.coeff.support.sum fun b ↦
            if a + b = μ₁ + μ₂ then P.coeff a * Q.coeff b else 0 := by
    rw [hPQ, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hexpand]
  by_cases hP0 : P.coeff μ₁ = 0
  · rw [hP0, zero_mul]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    by_cases hab : a + b = μ₁ + μ₂
    · have ha_eq :=
        (eq_of_coweightDominates_add
          (hP a (Finsupp.mem_support_iff.mp ha))
          (hQ b (Finsupp.mem_support_iff.mp hb)) hab).1
      subst ha_eq
      exact False.elim ((Finsupp.mem_support_iff.mp ha) hP0)
    · exact ite_eq_right hab
  · by_cases hQ0 : Q.coeff μ₂ = 0
    · rw [hQ0, mul_zero]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      by_cases hab : a + b = μ₁ + μ₂
      · have hb_eq :=
          (eq_of_coweightDominates_add
            (hP a (Finsupp.mem_support_iff.mp ha))
            (hQ b (Finsupp.mem_support_iff.mp hb)) hab).2
        subst hb_eq
        exact False.elim ((Finsupp.mem_support_iff.mp hb) hQ0)
      · exact ite_eq_right hab
    · rw [Finset.sum_eq_single μ₁]
      · rw [Finset.sum_eq_single μ₂]
        · exact ite_eq_left rfl
        · intro b _ hb_ne
          have hnot : μ₁ + b ≠ μ₁ + μ₂ := fun h ↦ hb_ne (add_left_cancel h)
          exact ite_eq_right hnot
        · intro hnot
          exact False.elim (hnot (Finsupp.mem_support_iff.mpr hQ0))
      · intro a ha ha_ne
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        by_cases hab : a + b = μ₁ + μ₂
        · have ha_eq :=
            (eq_of_coweightDominates_add
              (hP a (Finsupp.mem_support_iff.mp ha))
              (hQ b (Finsupp.mem_support_iff.mp hb)) hab).1
          exact False.elim (ha_ne ha_eq)
        · exact ite_eq_right hab
      · intro hnot
        exact False.elim (hnot (Finsupp.mem_support_iff.mpr hP0))

/-- The miniscule operators `{T_1, ..., T_n}` together with `T_n⁻¹` generate the entire spherical
Hecke algebra `SphericalHeckeAlgebra 𝒪 F n` as a unital `ℂ`-algebra. -/
theorem adjoin_miniscule_and_centralInv_eq_top {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    Algebra.adjoin ℂ
      ((Set.range fun k : Fin n ↦ minisculeHecke F hϖ n (k.val + 1)) ∪
        {centralInvHecke F hϖ n}) = ⊤ := by
  let GenSet : Set (SphericalHeckeAlgebra 𝒪 F n) :=
    (Set.range fun k : Fin n ↦ minisculeHecke F hϖ n (k.val + 1)) ∪ {centralInvHecke F hϖ n}
  let A_sub : Subalgebra ℂ (SphericalHeckeAlgebra 𝒪 F n) := Algebra.adjoin ℂ GenSet
  have hT_mem : ∀ k : Fin n, minisculeHecke F hϖ n (k.val + 1) ∈ A_sub :=
    fun k ↦ Algebra.subset_adjoin (Set.mem_union_left _ ⟨k, rfl⟩)
  have hInv_mem : centralInvHecke F hϖ n ∈ A_sub :=
    Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  let BoundedBy : (Fin n → ℕ) → SphericalHeckeAlgebra 𝒪 F n → Prop := fun γ f ↦
    ∀ β : Fin n → ℤ, Antitone β → f (uniformizerDiag F hϖ β) ≠ 0 →
      (∀ i, 0 ≤ β i) ∧ CoweightDominates β (fun i ↦ (γ i : ℤ))
  have hBounded_one : BoundedBy 0 1 := by
    intro β hβ hne
    have hmem_one : uniformizerDiag F hϖ β ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ 0) := by
      classical
      rw [uniformizerDiag_zero]
      rw [← doubleCosetIndicator_one 𝒪 F, doubleCosetIndicator_apply] at hne
      by_contra hnot
      exact hne (ite_eq_right hnot)
    have hβ0 : β = 0 :=
      eq_of_antitone_doubleCoset_eq hϖ hβ (fun _ _ _ ↦ le_rfl) hmem_one
    subst hβ0
    exact ⟨fun _ ↦ le_rfl, CoweightDominates.refl _⟩
  have hBounded_mul : ∀ {γ₁ γ₂ : Fin n → ℕ} {f₁ f₂ : SphericalHeckeAlgebra 𝒪 F n},
      BoundedBy γ₁ f₁ → BoundedBy γ₂ f₂ → BoundedBy (γ₁ + γ₂) (f₁ * f₂) := by
    intro γ₁ γ₂ f₁ f₂ h₁ h₂ β hβ hne
    rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp,
      SphericalHeckeAlgebra.toCosetFinsupp_mul_apply] at hne
    have hex_p : ∃ p ∈ f₁.toCosetFinsupp.support,
        f₁.toCosetFinsupp p *
          f₂.toCosetFinsupp
            ((Quotient.out p)⁻¹ • QuotientGroup.mk (uniformizerDiag F hϖ β)) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hne (Finset.sum_eq_zero hnone)
    obtain ⟨p, _, hprod_ne⟩ := hex_p
    let y : GL (Fin n) F := Quotient.out p
    let z : GL (Fin n) F := y⁻¹ * uniformizerDiag F hϖ β
    have hfy_ne : f₁ y ≠ 0 := by
      have hm : QuotientGroup.mk y = p := Quotient.out_eq p
      change f₁.toCosetFinsupp (QuotientGroup.mk y) ≠ 0
      rw [hm]
      exact left_ne_zero_of_mul hprod_ne
    have hfz_ne : f₂ z ≠ 0 := right_ne_zero_of_mul hprod_ne
    let β₁ := cartanWeight F hϖ y
    let β₂ := cartanWeight F hϖ z
    obtain ⟨hβ₁_anti, hy_dc⟩ := cartanWeight_spec F hϖ y
    obtain ⟨hβ₂_anti, hz_dc⟩ := cartanWeight_spec F hϖ z
    have hf₁_β₁ : f₁ (uniformizerDiag F hϖ β₁) ≠ 0 := by
      rwa [← f₁.apply_eq_of_mem_doubleCoset hy_dc]
    have hf₂_β₂ : f₂ (uniformizerDiag F hϖ β₂) ≠ 0 := by
      rwa [← f₂.apply_eq_of_mem_doubleCoset hz_dc]
    obtain ⟨hβ₁_ge, hβ₁_dom⟩ := h₁ β₁ hβ₁_anti hf₁_β₁
    obtain ⟨hβ₂_ge, hβ₂_dom⟩ := h₂ β₂ hβ₂_anti hf₂_β₂
    have hyz_prod : y * z ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ β) := by
      have hyz : y * z = uniformizerDiag F hϖ β := by simp [z]
      rw [hyz]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    have hβ_ge : ∀ i, 0 ≤ β i :=
      nonneg_of_mem_mul_doubleCoset hϖ hβ₁_ge hβ₂_ge hy_dc hz_dc hyz_prod
    have hβ_dom12 : CoweightDominates β (β₁ + β₂) :=
      coweightDominates_of_mem_mul_doubleCoset hϖ hβ₁_anti hβ₂_anti hβ hy_dc hz_dc hyz_prod
    have hcast_add :
        (fun i ↦ ((γ₁ + γ₂) i : ℤ)) = (fun i ↦ (γ₁ i : ℤ)) + (fun i ↦ (γ₂ i : ℤ)) := by
      funext i
      exact Nat.cast_add (γ₁ i) (γ₂ i)
    rw [hcast_add]
    exact ⟨hβ_ge, hβ_dom12.trans (hβ₁_dom.add hβ₂_dom)⟩
  have hBounded_pow : ∀ {γ : Fin n → ℕ} {f : SphericalHeckeAlgebra 𝒪 F n} (e : ℕ),
      BoundedBy γ f → BoundedBy (e • γ) (f ^ e) := by
    intro γ f e hf
    induction e with
    | zero =>
      rw [zero_smul, pow_zero]
      exact hBounded_one
    | succ d ih =>
      rw [succ_nsmul, pow_succ]
      exact hBounded_mul ih hf
  have hBounded_T : ∀ k : Fin n,
      BoundedBy (fun i ↦ if i.val < k.val + 1 then 1 else 0)
        (minisculeHecke F hϖ n (k.val + 1)) := by
    intro k β hβ hne
    classical
    rw [minisculeHecke_def, cartanHecke_def, doubleCosetIndicator_apply] at hne
    have hmem_dc :
        uniformizerDiag F hϖ β ∈
          glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (minisculeCoweight n (k.val + 1))) := by
      by_contra hnot
      exact hne (ite_eq_right hnot)
    have hβ_eq : β = minisculeCoweight n (k.val + 1) :=
      eq_of_antitone_doubleCoset_eq hϖ hβ (antitone_minisculeCoweight n (k.val + 1)) hmem_dc
    subst hβ_eq
    have hcast_eq :
        (fun i : Fin n ↦ ((if i.val < k.val + 1 then (1 : ℕ) else 0 : ℕ) : ℤ)) =
          minisculeCoweight n (k.val + 1) := by
      funext i
      dsimp only [minisculeCoweight_def]
      split_ifs
      · rfl
      · rfl
    rw [hcast_eq]
    refine ⟨fun i ↦ ?_, CoweightDominates.refl _⟩
    dsimp only [minisculeCoweight_def]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hCartan_nonneg_mem : ∀ d : ℕ, ∀ α : Fin n → ℕ,
      Antitone α → TauCeti.dominanceDefect (α ∘ Fin.rev) = d →
      cartanHecke F hϖ (fun i ↦ (α i : ℤ)) ∈ A_sub := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro α hα hdef
      let exp_vec : Fin n → ℕ := fun k ↦
        if hk1 : k.val + 1 < n then α k - α ⟨k.val + 1, hk1⟩ else α k
      let min_nat : Fin n → Fin n → ℕ := fun k j ↦ if j.val < k.val + 1 then 1 else 0
      have hsum_exp : ∑ k : Fin n, exp_vec k • min_nat k = α := by
        have htail : ∀ (r : ℕ) (j : Fin n), n - 1 - j.val = r →
            (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.val ≤ k.val), exp_vec k) = α j := by
          intro r
          induction r with
          | zero =>
            intro j hj
            have hj_last : j.val + 1 ≥ n := by
              have hlt := j.isLt
              omega
            have hfilt : Finset.univ.filter (fun k : Fin n ↦ j.val ≤ k.val) = {j} := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              have hk_lt := k.isLt
              omega
            rw [hfilt, Finset.sum_singleton]
            have hnot : ¬ j.val + 1 < n := by omega
            simp [exp_vec, hnot]
          | succ r₁ ihr =>
            intro j hj
            have hj_lt : j.val + 1 < n := by
              have hlt := j.isLt
              omega
            let j_next : Fin n := ⟨j.val + 1, hj_lt⟩
            have hfilt_ins :
                Finset.univ.filter (fun k : Fin n ↦ j.val ≤ k.val) =
                  insert j (Finset.univ.filter (fun k : Fin n ↦ j_next.val ≤ k.val)) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, j_next]
              omega
            have hj_not_in :
                j ∉ Finset.univ.filter (fun k : Fin n ↦ j_next.val ≤ k.val) := by
              simp [j_next]
            rw [hfilt_ins, Finset.sum_insert hj_not_in, ihr j_next (by
              dsimp [j_next]
              omega)]
            have hle_next : α j_next ≤ α j := hα (Fin.le_def.mpr (Nat.le_succ j.val))
            have hexp_j : exp_vec j = α j - α j_next := dite_eq_left hj_lt
            rw [hexp_j]
            omega
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, min_nat, mul_ite, mul_one,
          mul_zero]
        rw [← Finset.sum_filter]
        have hfilt_eq :
            Finset.univ.filter (fun k : Fin n ↦ j.val < k.val + 1) =
              Finset.univ.filter (fun k : Fin n ↦ j.val ≤ k.val) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hfilt_eq]
        exact htail (n - 1 - j.val) j rfl
      let P_α : SphericalHeckeAlgebra 𝒪 F n :=
        ∏ k : Fin n, minisculeHecke F hϖ n (k.val + 1) ^ exp_vec k
      have hP_mem : P_α ∈ A_sub :=
        Subalgebra.prod_mem A_sub fun k _ ↦ Subalgebra.pow_mem A_sub (hT_mem k) (exp_vec k)
      have hP_bound : BoundedBy α P_α := by
        rw [← hsum_exp]
        have hfin_prod : ∀ s : Finset (Fin n),
            BoundedBy (∑ k ∈ s, exp_vec k • min_nat k)
              (∏ k ∈ s, minisculeHecke F hϖ n (k.val + 1) ^ exp_vec k) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.prod_empty]
            exact hBounded_one
          | insert k s hk ihs =>
            rw [Finset.sum_insert hk, Finset.prod_insert hk]
            exact hBounded_mul (hBounded_pow (exp_vec k) (hBounded_T k)) ihs
        exact hfin_prod Finset.univ
      have hSat_P_lead :
          (satakeConstantTransform 𝒪 F n P_α).coeff (fun i ↦ (α i : ℤ)) ≠ 0 := by
        have hfactor_dom : ∀ s : Finset (Fin n),
            (∀ ν, (satakeConstantTransform 𝒪 F n
              (∏ k ∈ s, minisculeHecke F hϖ n (k.val + 1) ^ exp_vec k)).coeff ν ≠ 0 →
              CoweightDominates ν
                (fun i ↦ ((∑ k ∈ s, exp_vec k • min_nat k) i : ℤ))) ∧
            (satakeConstantTransform 𝒪 F n
              (∏ k ∈ s, minisculeHecke F hϖ n (k.val + 1) ^ exp_vec k)).coeff
              (fun i ↦ ((∑ k ∈ s, exp_vec k • min_nat k) i : ℤ)) ≠ 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.prod_empty, map_one]
            have h0 : (fun i : Fin n ↦ ((0 : Fin n → ℕ) i : ℤ)) = 0 := rfl
            rw [h0]
            refine ⟨fun ν hν ↦ ?_, ?_⟩
            · have hν0 : ν = 0 := by
                by_contra hne0
                have hc0 : (1 : AddMonoidAlgebra ℂ (Fin n → ℤ)).coeff ν = 0 := by
                  change (Finsupp.single (0 : Fin n → ℤ) (1 : ℂ)) ν = 0
                  exact Finsupp.single_eq_of_ne hne0
                exact hν hc0
              subst hν0
              exact CoweightDominates.refl 0
            · change (Finsupp.single (0 : Fin n → ℤ) (1 : ℂ)) 0 ≠ 0
              simp
          | insert k s hk ihs =>
            have hpow_step : ∀ e : ℕ,
                (∀ ν, (satakeConstantTransform 𝒪 F n
                  (minisculeHecke F hϖ n (k.val + 1) ^ e)).coeff ν ≠ 0 →
                  CoweightDominates ν (fun i ↦ ((e • min_nat k) i : ℤ))) ∧
                (satakeConstantTransform 𝒪 F n
                  (minisculeHecke F hϖ n (k.val + 1) ^ e)).coeff
                  (fun i ↦ ((e • min_nat k) i : ℤ)) ≠ 0 := by
              intro e
              induction e with
              | zero =>
                rw [zero_smul, pow_zero, map_one]
                have h0 : (fun i : Fin n ↦ ((0 : Fin n → ℕ) i : ℤ)) = 0 := rfl
                rw [h0]
                refine ⟨fun ν hν ↦ ?_, ?_⟩
                · have hν0 : ν = 0 := by
                    by_contra hne0
                    have hc0 : (1 : AddMonoidAlgebra ℂ (Fin n → ℤ)).coeff ν = 0 :=
                      Finsupp.single_eq_of_ne hne0
                    exact hν hc0
                  subst hν0
                  exact CoweightDominates.refl 0
                · change (Finsupp.single (0 : Fin n → ℤ) (1 : ℂ)) 0 ≠ 0
                  simp
              | succ e₁ ihe =>
                have hmin_eq :
                    (fun i : Fin n ↦ (min_nat k i : ℤ)) =
                      minisculeCoweight n (k.val + 1) := by
                  funext i
                  dsimp only [min_nat, minisculeCoweight_def]
                  split_ifs
                  · rfl
                  · rfl
                have hT1_dom : ∀ ν,
                    (satakeConstantTransform 𝒪 F n
                      (minisculeHecke F hϖ n (k.val + 1))).coeff ν ≠ 0 →
                    CoweightDominates ν (fun i ↦ (min_nat k i : ℤ)) := by
                  intro ν hν
                  rw [hmin_eq]
                  exact coweightDominates_of_coeff_satake_cartanHecke_ne_zero hϖ
                    (antitone_minisculeCoweight n (k.val + 1)) hν
                have hT1_lead :
                    (satakeConstantTransform 𝒪 F n (minisculeHecke F hϖ n (k.val + 1))).coeff
                      (fun i ↦ (min_nat k i : ℤ)) ≠ 0 := by
                  rw [hmin_eq, minisculeHecke_def,
                    coeff_self_satake_cartanHecke hϖ (antitone_minisculeCoweight n (k.val + 1))]
                  exact Units.ne_zero _
                have hcast_e :
                    (fun i : Fin n ↦ (((e₁ + 1) • min_nat k) i : ℤ)) =
                      (fun i ↦ ((e₁ • min_nat k) i : ℤ)) + (fun i ↦ (min_nat k i : ℤ)) := by
                  funext i
                  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
                    Nat.cast_one]
                  ring
                refine ⟨fun ν hν ↦ ?_, ?_⟩
                · have hbound := hBounded_pow (e₁ + 1) (hBounded_T k)
                  obtain ⟨S_e, hS_e, he_eq⟩ := eq_sum_cartanHecke (𝒪 := 𝒪) (F := F) hϖ
                    (minisculeHecke F hϖ n (k.val + 1) ^ (e₁ + 1))
                  rw [he_eq, map_sum, coeff_finset_sum_apply] at hν
                  have hex_b : ∃ β ∈ S_e,
                      (satakeConstantTransform 𝒪 F n
                        ((minisculeHecke F hϖ n (k.val + 1) ^ (e₁ + 1))
                          (uniformizerDiag F hϖ β) • cartanHecke F hϖ β)).coeff ν ≠ 0 := by
                    by_contra hnone
                    push Not at hnone
                    exact hν (Finset.sum_eq_zero hnone)
                  obtain ⟨β, hβ_m, hβ_ne⟩ := hex_b
                  rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hβ_ne
                  exact (coweightDominates_of_coeff_satake_cartanHecke_ne_zero hϖ
                    (hS_e β hβ_m).1 (right_ne_zero_of_mul hβ_ne)).trans
                    (hbound β (hS_e β hβ_m).1 (hS_e β hβ_m).2).2
                · rw [pow_succ, map_mul, hcast_e, coeff_mul_dominant_eq ihe.1 hT1_dom]
                  exact mul_ne_zero ihe.2 hT1_lead
            have hk_step := hpow_step (exp_vec k)
            have hcast_ins :
                (fun i : Fin n ↦ ((∑ j ∈ insert k s, exp_vec j • min_nat j) i : ℤ)) =
                  (fun i ↦ ((exp_vec k • min_nat k) i : ℤ)) +
                    (fun i ↦ ((∑ j ∈ s, exp_vec j • min_nat j) i : ℤ)) := by
              funext i
              simp only [Finset.sum_insert hk, Pi.add_apply, Nat.cast_add]
            refine ⟨fun ν hν ↦ ?_, ?_⟩
            · rw [Finset.prod_insert hk, map_mul] at hν
              let P₁ := satakeConstantTransform 𝒪 F n
                (minisculeHecke F hϖ n (k.val + 1) ^ exp_vec k)
              let P₂ := satakeConstantTransform 𝒪 F n
                (∏ j ∈ s, minisculeHecke F hϖ n (j.val + 1) ^ exp_vec j)
              have hex_ab : ∃ a ∈ P₁.coeff.support, ∃ b ∈ P₂.coeff.support, a + b = ν := by
                by_contra hnone
                push Not at hnone
                have hP12 :
                    P₁ * P₂ =
                      P₁.coeff.sum fun a c₁ ↦
                        P₂.coeff.sum fun b c₂ ↦ AddMonoidAlgebra.single (a + b) (c₁ * c₂) := by
                  conv_lhs =>
                    rw [← AddMonoidAlgebra.sum_coeff_single P₁,
                      ← AddMonoidAlgebra.sum_coeff_single P₂]
                  rw [Finsupp.sum_mul]
                  refine Finsupp.sum_congr fun a _ ↦ ?_
                  rw [Finsupp.mul_sum]
                  exact Finsupp.sum_congr fun b _ ↦ AddMonoidAlgebra.single_mul_single a b _ _
                have hc0 : (P₁ * P₂).coeff ν = 0 := by
                  rw [hP12, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
                  refine Finset.sum_eq_zero fun a ha ↦ ?_
                  rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
                  refine Finset.sum_eq_zero fun b hb ↦ ?_
                  rw [AddMonoidAlgebra.coeff_single]
                  exact Finsupp.single_eq_of_ne (hnone a ha b hb).symm
                exact hν hc0
              obtain ⟨a, ha, b, hb, rfl⟩ := hex_ab
              rw [hcast_ins]
              exact (hk_step.1 a (Finsupp.mem_support_iff.mp ha)).add
                (ihs.1 b (Finsupp.mem_support_iff.mp hb))
            · rw [Finset.prod_insert hk, map_mul, hcast_ins,
                coeff_mul_dominant_eq hk_step.1 ihs.1]
              exact mul_ne_zero hk_step.2 ihs.2
        have huniv := (hfactor_dom Finset.univ).2
        rwa [hsum_exp] at huniv
      obtain ⟨S_p, hS_p, hP_eq⟩ := eq_sum_cartanHecke (𝒪 := 𝒪) (F := F) hϖ P_α
      let α_z : Fin n → ℤ := fun i ↦ (α i : ℤ)
      have hP_α_ne : P_α (uniformizerDiag F hϖ α_z) ≠ 0 := by
        intro hc0
        apply hSat_P_lead
        rw [hP_eq, map_sum, coeff_finset_sum_apply]
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        by_cases hβα : β = α_z
        · subst hβα
          rw [hc0, zero_mul]
        · by_cases hcoeff0 :
            (satakeConstantTransform 𝒪 F n (cartanHecke F hϖ β)).coeff α_z = 0
          · rw [hcoeff0, mul_zero]
          · have h1 := coweightDominates_of_coeff_satake_cartanHecke_ne_zero hϖ
              (hS_p β hβ).1 hcoeff0
            have h2 := (hP_bound β (hS_p β hβ).1 (hS_p β hβ).2).2
            exact False.elim (hβα (CoweightDominates.antisymm h2 h1))
      have hα_in_S : α_z ∈ S_p := by
        by_contra hnot
        have hval0 : P_α (uniformizerDiag F hϖ α_z) = 0 := by
          classical
          rw [hP_eq]
          have hsum_eval :
              (∑ lam ∈ S_p, P_α (uniformizerDiag F hϖ lam) • cartanHecke F hϖ lam)
                (uniformizerDiag F hϖ α_z) =
              ∑ lam ∈ S_p,
                P_α (uniformizerDiag F hϖ lam) *
                  (cartanHecke F hϖ lam) (uniformizerDiag F hϖ α_z) := by
            have hlin : ∀ s : Finset (Fin n → ℤ),
                (∑ lam ∈ s, P_α (uniformizerDiag F hϖ lam) • cartanHecke F hϖ lam)
                  (uniformizerDiag F hϖ α_z) =
                ∑ lam ∈ s,
                  P_α (uniformizerDiag F hϖ lam) *
                    (cartanHecke F hϖ lam) (uniformizerDiag F hϖ α_z) := by
              intro s
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha,
                  SphericalHeckeAlgebra.apply_eq_toCosetFinsupp,
                  SphericalHeckeAlgebra.toCosetFinsupp_add, Finsupp.add_apply,
                  SphericalHeckeAlgebra.toCosetFinsupp_smul, Finsupp.smul_apply, smul_eq_mul,
                  ← SphericalHeckeAlgebra.apply_eq_toCosetFinsupp,
                  ← SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, ihs]
            exact hlin S_p
          rw [hsum_eval]
          refine Finset.sum_eq_zero fun β hβ ↦ ?_
          rw [cartanHecke_def, doubleCosetIndicator_apply]
          have hnot_dc :
              uniformizerDiag F hϖ α_z ∉ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ β) := by
            intro hmem_dc
            have hα_anti : Antitone α_z := fun _ _ hij ↦ Int.ofNat_le.mpr (hα hij)
            have heq := eq_of_antitone_doubleCoset_eq hϖ hα_anti (hS_p β hβ).1 hmem_dc
            exact hnot (heq ▸ hβ)
          rw [ite_eq_right hnot_dc, mul_zero]
        exact hP_α_ne hval0
      have hrest_mem :
          (∑ β ∈ S_p.erase α_z,
            P_α (uniformizerDiag F hϖ β) • cartanHecke F hϖ β) ∈ A_sub := by
        refine Subalgebra.sum_mem A_sub fun β hβ ↦ ?_
        obtain ⟨hβ_ne_α, hβ_in_S⟩ := Finset.mem_erase.mp hβ
        obtain ⟨hβ_anti, hβ_val_ne⟩ := hS_p β hβ_in_S
        obtain ⟨hβ_ge, hβ_dom⟩ := hP_bound β hβ_anti hβ_val_ne
        let β_nat : Fin n → ℕ := fun i ↦ (β i).toNat
        have hβ_cast : (fun i ↦ (β_nat i : ℤ)) = β :=
          funext fun i ↦ Int.toNat_of_nonneg (hβ_ge i)
        have hβ_nat_anti : Antitone β_nat := by
          intro i j hij
          have hle := hβ_anti hij
          have hi0 := hβ_ge i
          have hj0 := hβ_ge j
          dsimp only [β_nat]
          omega
        have hdom_rev : TauCeti.Dominates (α ∘ Fin.rev) (β_nat ∘ Fin.rev) := by
          rw [← coweightDominates_iff_dominates_rev, hβ_cast]
          exact hβ_dom
        have hrev_ne : α ∘ Fin.rev ≠ β_nat ∘ Fin.rev := by
          intro heq
          apply hβ_ne_α
          rw [← hβ_cast]
          funext i
          have hi := congrFun heq (Fin.rev i)
          simp only [Function.comp_apply, Fin.rev_rev] at hi
          exact congrArg Nat.cast hi.symm
        have hdef_lt :
            TauCeti.dominanceDefect (β_nat ∘ Fin.rev) < d := by
          rw [← hdef]
          exact TauCeti.Dominates.dominanceDefect_lt hdom_rev hrev_ne
        have hcart_mem : cartanHecke F hϖ β ∈ A_sub := by
          rw [← hβ_cast]
          exact ih _ hdef_lt β_nat hβ_nat_anti rfl
        exact Subalgebra.smul_mem A_sub hcart_mem _
      have hsplit :
          P_α (uniformizerDiag F hϖ α_z) • cartanHecke F hϖ α_z =
            P_α - ∑ β ∈ S_p.erase α_z, P_α (uniformizerDiag F hϖ β) • cartanHecke F hϖ β := by
        rw [eq_sub_iff_add_eq,
          Finset.add_sum_erase S_p
            (fun β ↦ P_α (uniformizerDiag F hϖ β) • cartanHecke F hϖ β) hα_in_S]
        exact hP_eq.symm
      have hsmul_mem : P_α (uniformizerDiag F hϖ α_z) • cartanHecke F hϖ α_z ∈ A_sub := by
        rw [hsplit]
        exact Subalgebra.sub_mem A_sub hP_mem hrest_mem
      have hinv_smul :=
        Subalgebra.smul_mem A_sub hsmul_mem (P_α (uniformizerDiag F hϖ α_z))⁻¹
      rwa [inv_smul_smul₀ hP_α_ne] at hinv_smul
  rw [eq_top_iff]
  intro f _
  obtain ⟨S_f, hS_f, hf_eq⟩ := eq_sum_cartanHecke (𝒪 := 𝒪) (F := F) hϖ f
  rw [hf_eq]
  refine Subalgebra.sum_mem A_sub fun lam hlam ↦ ?_
  apply Subalgebra.smul_mem A_sub _ _
  have hlam_anti : Antitone lam := (hS_f lam hlam).1
  let M : ℕ := Finset.univ.sup (fun i : Fin n ↦ (-lam i).toNat)
  let α : Fin n → ℕ := fun i ↦ (lam i + (M : ℤ)).toNat
  have hlam_M : ∀ i : Fin n, 0 ≤ lam i + (M : ℤ) := by
    intro i
    have hle : (-lam i).toNat ≤ M :=
      Finset.le_sup (f := fun j : Fin n ↦ (-lam j).toNat) (Finset.mem_univ i)
    omega
  have hα_anti : Antitone α := by
    intro i j hij
    have hle := hlam_anti hij
    dsimp only [α]
    omega
  have hα_mem : cartanHecke F hϖ (fun i ↦ (α i : ℤ)) ∈ A_sub :=
    hCartan_nonneg_mem _ α hα_anti rfl
  have hshift_back :
      cartanHecke F hϖ lam =
        cartanHecke F hϖ (fun i ↦ (α i : ℤ)) * centralInvHecke F hϖ n ^ M := by
    have hpow_inv : ∀ m : ℕ,
        cartanHecke F hϖ (fun i ↦ (α i : ℤ)) * centralInvHecke F hϖ n ^ m =
          cartanHecke F hϖ ((fun i ↦ (α i : ℤ)) + fun _ ↦ -(m : ℤ)) := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, mul_one]
        rfl
      | succ m₁ ihm =>
        rw [pow_succ, ← mul_assoc, ihm, centralInvHecke_def, cartanHecke_mul_centralHecke]
        congr 1
        ext _
        simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]
        ring
    rw [hpow_inv M]
    congr 1
    funext i
    have hi := Int.toNat_of_nonneg (hlam_M i)
    dsimp only [Pi.add_apply]
    linarith
  rw [hshift_back]
  exact Subalgebra.mul_mem A_sub hα_mem (Subalgebra.pow_mem A_sub hInv_mem M)

/-- The image of `satakeConstantTransform 𝒪 F n` lies inside the `S_n`-symmetric Laurent
polynomial subalgebra `symmetricLaurentSubalgebra n`. -/
theorem satakeConstantTransform_mem_symmetric {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (f : SphericalHeckeAlgebra 𝒪 F n) :
    satakeConstantTransform 𝒪 F n f ∈ symmetricLaurentSubalgebra n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  let preSub : Subalgebra ℂ (SphericalHeckeAlgebra 𝒪 F n) :=
    (symmetricLaurentSubalgebra n).comap (satakeConstantTransform 𝒪 F n)
  suffices htop : preSub = ⊤ by
    have hf_mem : f ∈ preSub := htop ▸ Algebra.mem_top
    exact hf_mem
  rw [eq_top_iff, ← adjoin_miniscule_and_centralInv_eq_top (𝒪 := 𝒪) (F := F) hϖ n,
    Algebra.adjoin_le_iff]
  rintro x (⟨k, rfl⟩ | rfl)
  · change satakeConstantTransform 𝒪 F n (minisculeHecke F hϖ n (k.val + 1)) ∈
      symmetricLaurentSubalgebra n
    rw [satakeConstantTransform_minisculeHecke hϖ (Nat.succ_le_of_lt k.isLt)]
    exact Subalgebra.smul_mem (symmetricLaurentSubalgebra n)
      (esymmLaurent_mem_symmetric n (k.val + 1)) _
  · change satakeConstantTransform 𝒪 F n (centralInvHecke F hϖ n) ∈
      symmetricLaurentSubalgebra n
    rw [satakeConstantTransform_centralInvHecke hϖ n]
    intro σ
    rw [laurentPermEquiv_single]

/-- Co-restricted normalized Harish-Chandra–Satake `ℂ`-algebra homomorphism into the symmetric
Laurent polynomial subalgebra `symmetricLaurentSubalgebra n`. -/
def satakeSymmetricTransform (𝒪 F : Type*)
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] symmetricLaurentSubalgebra n :=
  (satakeConstantTransform 𝒪 F n).codRestrict (symmetricLaurentSubalgebra n)
    satakeConstantTransform_mem_symmetric

@[scoped simp]
theorem coe_satakeSymmetricTransform_apply {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (f : SphericalHeckeAlgebra 𝒪 F n) :
    (satakeSymmetricTransform 𝒪 F n f : AddMonoidAlgebra ℂ (Fin n → ℤ)) =
      satakeConstantTransform 𝒪 F n f :=
  rfl

/-- Injectivity of `satakeSymmetricTransform 𝒪 F n`. -/
theorem satakeSymmetricTransform_injective (𝒪 F : Type*)
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    Function.Injective (satakeSymmetricTransform 𝒪 F n) := by
  intro f₁ f₂ h
  apply satakeConstantTransform_injective 𝒪 F n
  exact congrArg Subtype.val h

/-! ### 4. Concrete `p`-Adic Satake Evaluations and Normalization Sharpness -/

/-- Closed concrete `2`-adic rank-`2` Satake polynomial `𝒮(T_1) ∈ symmetricLaurentSubalgebra 2`. -/
def padicTwoSatakePolynomial : symmetricLaurentSubalgebra 2 :=
  let hPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let finInst : Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    Finite.of_equiv (ZMod 2) (@PadicInt.residueField 2 hPrime).symm.toEquiv
  @satakeSymmetricTransform ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ 2 padicTwoMinisculeHecke

/-- Closed concrete `3`-adic rank-`2` Satake polynomial `𝒮(T_1) ∈ symmetricLaurentSubalgebra 2`. -/
def padicThreeSatakePolynomial : symmetricLaurentSubalgebra 2 :=
  let hPrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let finInst : Finite (ℤ_[3] ⧸ IsLocalRing.maximalIdeal ℤ_[3]) :=
    Finite.of_equiv (ZMod 3) (@PadicInt.residueField 3 hPrime).symm.toEquiv
  @satakeSymmetricTransform ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ 2 padicThreeMinisculeHecke

/-- Explicit evaluation `padicTwoSatakePolynomial = √2 • e_1(X_0, X_1)`. -/
theorem coe_padicTwoSatakePolynomial :
    (padicTwoSatakePolynomial : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) =
      Complex.ofReal (Real.sqrt 2) • esymmLaurent 2 1 := by
  let hPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let finInst : Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    Finite.of_equiv (ZMod 2) (@PadicInt.residueField 2 hPrime).symm.toEquiv
  change @satakeConstantTransform ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ 2 padicTwoMinisculeHecke = _
  have heval := @satakeConstantTransform_minisculeHecke ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _
    _ (@PadicInt.irreducible_p 2 hPrime) 2 1 (by norm_num)
  change @satakeConstantTransform ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ 2 padicTwoMinisculeHecke = _
    at heval
  rw [heval]
  congr 1
  norm_num
  have hcard : @residueCard ℤ_[2] _ (@IsDiscreteValuationRing.toIsLocalRing ℤ_[2] _ _ _) = 2 :=
    padicTwo_iwasawaWeight_ne_zero.1
  change Complex.ofReal
      (Real.sqrt ((@residueCard ℤ_[2] _ (@IsDiscreteValuationRing.toIsLocalRing ℤ_[2] _ _ _) : ℕ) :
        ℝ)) = Complex.ofReal (Real.sqrt 2)
  rw [hcard]
  norm_num

/-- Explicit evaluation `padicThreeSatakePolynomial = √3 • e_1(X_0, X_1)`. -/
theorem coe_padicThreeSatakePolynomial :
    (padicThreeSatakePolynomial : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) =
      Complex.ofReal (Real.sqrt 3) • esymmLaurent 2 1 := by
  let hPrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let finInst : Finite (ℤ_[3] ⧸ IsLocalRing.maximalIdeal ℤ_[3]) :=
    Finite.of_equiv (ZMod 3) (@PadicInt.residueField 3 hPrime).symm.toEquiv
  change @satakeConstantTransform ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ 2 padicThreeMinisculeHecke = _
  have heval := @satakeConstantTransform_minisculeHecke ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _
    _ (@PadicInt.irreducible_p 3 hPrime) 2 1 (by norm_num)
  change @satakeConstantTransform ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ 2 padicThreeMinisculeHecke = _
    at heval
  rw [heval]
  congr 1
  norm_num
  have hcard : @residueCard ℤ_[3] _ (@IsDiscreteValuationRing.toIsLocalRing ℤ_[3] _ _ _) = 3 :=
    padicThree_iwasawaWeight_ne_zero.1
  change Complex.ofReal
      (Real.sqrt ((@residueCard ℤ_[3] _ (@IsDiscreteValuationRing.toIsLocalRing ℤ_[3] _ _ _) : ℕ) :
        ℝ)) = Complex.ofReal (Real.sqrt 3)
  rw [hcard]
  norm_num

/-- Sharpness of the modular half-density normalization: for every rank `n ≥ 2`, the unnormalized
constant-term transform `𝒮_unnorm(T_1)` is NOT `S_n`-symmetric (`coeff_{e_0} = q^(n-1) ≠ 1 =
coeff_{e_{n-1}}`). -/
theorem unnormalizedConstantTransform_minisculeOne_not_symmetric {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (hn : 2 ≤ n) :
    unnormalizedConstantTransform 𝒪 F n (minisculeHecke F hϖ n 1) ∉
      symmetricLaurentSubalgebra n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i_last : Fin n := ⟨n - 1, by omega⟩
  let S₀ : Finset (Fin n) := {i₀}
  let S_last : Finset (Fin n) := {i_last}
  have hc0 :
      (unnormalizedConstantTransform 𝒪 F n (minisculeHecke F hϖ n 1)).coeff
        (indicatorCoweight S₀) = ((residueCard 𝒪 ^ (n - 1) : ℕ) : ℂ) := by
    rw [minisculeHecke_def, cartanHecke_def,
      coeff_unnormalizedConstantTransform_doubleCosetIndicator hϖ]
    have hcard0 : S₀.card = 1 := Finset.card_singleton i₀
    rw [← hcard0, natCard_unipotentOrbitalSet_miniscule hϖ S₀]
    congr 1
    congr 1
    rw [subsetInversionCount_def]
    have hcard_gt :
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ∈ S₀ ∧ p.2 ∉ S₀)).card =
        (Finset.univ.filter (fun j : Fin n ↦ i₀ < j)).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S₀,
          Finset.mem_singleton] at hp ⊢
        rcases hp with ⟨hab, rfl, _⟩
        exact hab
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
        simp only [Finset.mem_filter, S₀, Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext (hp₁.2.2.1.trans hp₂.2.2.1.symm) hb
      · intro j hj
        have hij : i₀ < j := (Finset.mem_filter.mp hj).2
        refine ⟨(i₀, j), ?_, rfl⟩
        simp [S₀, hij, hij.ne']
    rw [hcard_gt, card_filter_gt_fin i₀]
    simp [i₀, S₀]
  have hclast :
      (unnormalizedConstantTransform 𝒪 F n (minisculeHecke F hϖ n 1)).coeff
        (indicatorCoweight S_last) = 1 := by
    rw [minisculeHecke_def, cartanHecke_def,
      coeff_unnormalizedConstantTransform_doubleCosetIndicator hϖ]
    have hcard_l : S_last.card = 1 := Finset.card_singleton i_last
    rw [← hcard_l, natCard_unipotentOrbitalSet_miniscule hϖ S_last]
    have hinv0 : subsetInversionCount S_last = 0 := by
      rw [subsetInversionCount_def]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ _ ⟨hab, ha, _⟩
      rw [Finset.mem_singleton] at ha
      subst ha
      have hlt : n - 1 < b.val := hab
      have hbn : b.val < n := b.isLt
      omega
    rw [hinv0, pow_zero, Nat.cast_one]
  intro hsymm
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i_last
  have hσ_eq := congrArg (fun P ↦ P.coeff (indicatorCoweight S_last)) (hsymm σ)
  rw [laurentPermEquiv, AddMonoidAlgebra.coeff_domCongr] at hσ_eq
  have hperm_ind :
      (coweightPermAddEquiv n σ).symm (indicatorCoweight S_last) = indicatorCoweight S₀ := by
    funext x
    change indicatorCoweight S_last (σ x) = indicatorCoweight S₀ x
    dsimp only [indicatorCoweight_def, S_last, S₀, σ]
    by_cases hx0 : x = i₀
    · subst hx0
      simp [Equiv.swap_apply_left]
    · by_cases hxl : x = i_last
      · subst hxl
        have hne : i_last ≠ i₀ := by
          intro h
          have hv := congrArg Fin.val h
          simp [i_last, i₀] at hv
          omega
        simp [Equiv.swap_apply_right, hne, hne.symm]
      · have hswap : Equiv.swap i₀ i_last x = x := Equiv.swap_apply_of_ne_of_ne hx0 hxl
        simp [hswap, hx0, hxl]
  rw [hperm_ind, hc0, hclast] at hσ_eq
  have hq_ge2 : 2 ≤ residueCard 𝒪 := two_le_residueCard 𝒪
  have hpow_gt1 : 1 < residueCard 𝒪 ^ (n - 1) := by
    have hn1 : 1 ≤ n - 1 := by omega
    calc
      1 < 2 ^ 1 := by norm_num
      _ ≤ residueCard 𝒪 ^ 1 := Nat.pow_le_pow_left hq_ge2 1
      _ ≤ residueCard 𝒪 ^ (n - 1) :=
        Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by norm_num) hq_ge2) hn1
  have hnat_eq : residueCard 𝒪 ^ (n - 1) = 1 := by exact_mod_cast hσ_eq
  omega

end SphericalHecke
