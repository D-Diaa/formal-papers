module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.PlumbingAlgebra
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Series

/-!
# Local Laurent Expansions and Elliptic Riemann--Roch Plumbing Helpers

This file supplies the single-component elliptic-curve ingredients for formal plumbing of a chain
of elliptic curves over an algebraically closed field `K` of arbitrary characteristic:

* `AlgebraicGeometry.placeLaurentHom`: the canonical `K`-algebra embedding `E →ₐ[K] K⸨X⸩` at a
  place `P` of `E / K` with uniformizer `u`, preserving valuations and orders.
* `AlgebraicGeometry.placeCoeffLinear`: the `m`-th Laurent coefficient as a `K`-linear map.
* `AlgebraicGeometry.ellipticPoleDegree`: the characteristic-safe pole degree `d₀ ∈ {4, 5}`
  satisfying `4 ≤ d₀` and `(d₀ : K) ≠ 0`.
* `AlgebraicGeometry.exists_principal_part_lift_zero_const`: Riemann--Roch surjectivity onto
  prescribed principal parts (and `0`-th coefficients) at `p` and `q` in `L_E(d O + n p + n q)`.
* `AlgebraicGeometry.exists_elliptic_base_function`: produces `fE ∈ L_E(d₀ O)` with
  `O.ord fE = -d₀`, `p.ord fE = 1`, and `q.ord fE = 1`.
* `AlgebraicGeometry.elliptic_mul_decomp`: division with remainder
  `L_E(d₀ m O) = fE · L_E(d₀ (m - 1) O) + L_E(2 d₀ O)` for `m ≥ 3`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section PlaceLaurent

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]

/-- The `K`-algebra embedding `E →ₐ[K] LaurentSeries K` induced by a place `P` of a function
field `E / K` over an algebraically closed field `K` and a uniformizer `u` (`P.ord u = 1`). -/
noncomputable def placeLaurentHom (hE : IsFunctionField K E) (P : Place K E) {u : E}
    (hu : P.ord u = 1) : E →ₐ[K] LaurentSeries K :=
  (P.completionEquivLaurentSeries (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE)
    hu).toAlgHom.comp P.completionEmbedding

/-- `placeLaurentHom` is injective (as a homomorphism between fields). -/
theorem injective_placeLaurentHom (hE : IsFunctionField K E) (P : Place K E) {u : E}
    (hu : P.ord u = 1) : Function.Injective (placeLaurentHom hE P hu) :=
  (placeLaurentHom hE P hu).toRingHom.injective

/-- `placeLaurentHom` sends the chosen uniformizer `u` to the Laurent variable `X`. -/
@[simp]
theorem placeLaurentHom_uniformizer (hE : IsFunctionField K E) (P : Place K E) {u : E}
    (hu : P.ord u = 1) :
    placeLaurentHom hE P hu u = ((PowerSeries.X : PowerSeries K) : LaurentSeries K) :=
  P.completionEquivLaurentSeries_uniformizer
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) hu

/-- `placeLaurentHom` preserves the normalized valuation. -/
@[simp]
theorem valuation_placeLaurentHom (hE : IsFunctionField K E) (P : Place K E) {u : E}
    (hu : P.ord u = 1) (x : E) :
    Valued.v (placeLaurentHom hE P hu x) = P.valuation x := by
  change Valued.v (P.completionEquivLaurentSeries
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) hu (P.completionEmbedding x)) = _
  rw [P.valuation_completionEquivLaurentSeries, P.completionPlace_valuation,
    P.valuation_completionEmbedding]

/-- `placeLaurentHom` preserves the additive order on nonzero elements. -/
@[simp]
theorem order_placeLaurentHom (hE : IsFunctionField K E) (P : Place K E) {u : E}
    (hu : P.ord u = 1) {x : E} (hx : x ≠ 0) :
    (placeLaurentHom hE P hu x).order = P.ord x := by
  have hne : placeLaurentHom hE P hu x ≠ 0 :=
    fun h0 ↦ hx ((injective_placeLaurentHom hE P hu) (by rwa [map_zero]))
  have hv := valuation_placeLaurentHom hE P hu x
  rw [LaurentSeries.valuation_eq_exp_neg_order hne, P.valuation_eq_exp_neg_ord hx] at hv
  have hneg := WithZero.exp_injective hv
  omega

/-- Laurent coefficients strictly below `P.ord x` vanish for `x ≠ 0`. -/
theorem coeff_placeLaurentHom_eq_zero_of_lt_ord (hE : IsFunctionField K E) (P : Place K E)
    {u : E} (hu : P.ord u = 1) {x : E} {m : ℤ} (hx : x ≠ 0) (hm : m < P.ord x) :
    (placeLaurentHom hE P hu x).coeff m = 0 := by
  rw [← order_placeLaurentHom hE P hu hx] at hm
  exact HahnSeries.coeff_eq_zero_of_lt_order hm

/-- If every Laurent coefficient of `placeLaurentHom hE P hu x` in degree `< k` vanishes and
`x ≠ 0`, then `k ≤ P.ord x`. -/
theorem le_ord_of_forall_coeff_placeLaurentHom_eq_zero (hE : IsFunctionField K E) (P : Place K E)
    {u : E} (hu : P.ord u = 1) {x : E} (hx : x ≠ 0) (k : ℤ)
    (h : ∀ m : ℤ, m < k → (placeLaurentHom hE P hu x).coeff m = 0) :
    k ≤ P.ord x := by
  rw [← order_placeLaurentHom hE P hu hx]
  by_contra hlt
  push Not at hlt
  have hne : placeLaurentHom hE P hu x ≠ 0 :=
    fun h0 ↦ hx ((injective_placeLaurentHom hE P hu) (by rwa [map_zero]))
  exact (HahnSeries.coeff_order_eq_zero.not.mpr hne) (h _ hlt)

/-- The `m`-th Laurent coefficient at `P` as a `K`-linear functional `E →ₗ[K] K`. -/
noncomputable def placeCoeffLinear (hE : IsFunctionField K E) (P : Place K E) {u : E}
    (hu : P.ord u = 1) (m : ℤ) : E →ₗ[K] K :=
  (P.completionLaurentCoeff (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) hu m).comp
    P.completionEmbedding.toLinearMap

@[simp]
theorem placeCoeffLinear_apply (hE : IsFunctionField K E) (P : Place K E) {u : E}
    (hu : P.ord u = 1) (m : ℤ) (x : E) :
    placeCoeffLinear hE P hu m x = (placeLaurentHom hE P hu x).coeff m := by
  simp [placeCoeffLinear, placeLaurentHom, Place.completionLaurentCoeff_apply]

end PlaceLaurent

/-- Characteristic-safe base pole degree on an elliptic curve: `4` when `char K ≠ 2`, and `5`
when `char K = 2`. Always satisfies `4 ≤ ellipticPoleDegree K` and
`((ellipticPoleDegree K : ℕ) : K) ≠ 0`. -/
noncomputable def ellipticPoleDegree (K : Type u) [Field K] : ℕ := by
  classical
  exact if (2 : K) ≠ 0 then 4 else 5

/-- `ellipticPoleDegree K` is always at least `4`. -/
theorem four_le_ellipticPoleDegree (K : Type u) [Field K] :
    4 ≤ ellipticPoleDegree K := by
  unfold ellipticPoleDegree
  split_ifs <;> omega

/-- `ellipticPoleDegree K` is always nonzero in `K` (guaranteeing separability in all
characteristics). -/
theorem ellipticPoleDegree_cast_ne_zero (K : Type u) [Field K] :
    ((ellipticPoleDegree K : ℕ) : K) ≠ 0 := by
  unfold ellipticPoleDegree
  split_ifs with h2
  · have h4 : ((4 : ℕ) : K) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2 h2
  · push Not at h2
    have h5 : ((5 : ℕ) : K) = 2 * 2 + 1 := by norm_num
    rw [h5, h2]
    simp

section EllipticHelpers

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]

private theorem dim_riemannRoch_eq_degree_of_genus_one (hE : IsFunctionField K E)
    (hgE : genus K E = 1) (D : Divisor K E) (hpos : 0 < Divisor.degree D) :
    (Divisor.dim D : ℤ) = Divisor.degree D :=
  Divisor.dim_eq_degree_of_genus_eq_one hE isIntegrallyClosedIn_of_isAlgClosed hgE hpos

/-- On a genus-`1` function field `E / K` (`IsAlgClosed K`) with distinct places `O, p, q`,
for any `d ≥ 4` and `n : ℕ`, the coefficients of degree `0, -1, ..., -n` at both `p` and `q`
can be prescribed arbitrarily by an element of `L_E(d • O + n • p + n • q)`. -/
theorem exists_principal_part_lift_zero_const (hE : IsFunctionField K E) (hgE : genus K E = 1)
    {O p q : Place K E} (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {up uq : E} (hup : p.ord up = 1) (huq : q.ord uq = 1)
    {d : ℕ} (hd : 4 ≤ d) (n : ℕ)
    (αp αq : Fin (n + 1) → K) :
    ∃ f : E,
      f ∈ riemannRochSpace
        ((d : ℤ) • WeilDivisor.ofPoint O + (n : ℤ) • WeilDivisor.ofPoint p +
          (n : ℤ) • WeilDivisor.ofPoint q) ∧
      (∀ k : Fin (n + 1), (placeLaurentHom hE p hup f).coeff (-(k.1 : ℤ)) = αp k) ∧
      (∀ k : Fin (n + 1), (placeLaurentHom hE q huq f).coeff (-(k.1 : ℤ)) = αq k) := by
  let D : Divisor K E :=
    (d : ℤ) • WeilDivisor.ofPoint O + (n : ℤ) • WeilDivisor.ofPoint p +
      (n : ℤ) • WeilDivisor.ofPoint q
  let Dsub : Divisor K E :=
    (d : ℤ) • WeilDivisor.ofPoint O - WeilDivisor.ofPoint p - WeilDivisor.ofPoint q
  have hdegO : Divisor.degree (WeilDivisor.ofPoint O) = 1 := by
    rw [Divisor.degree_ofPoint, O.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]
    rfl
  have hdegp : Divisor.degree (WeilDivisor.ofPoint p) = 1 := by
    rw [Divisor.degree_ofPoint, p.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]
    rfl
  have hdegq : Divisor.degree (WeilDivisor.ofPoint q) = 1 := by
    rw [Divisor.degree_ofPoint, q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]
    rfl
  have hdegD : Divisor.degree D = (d : ℤ) + 2 * (n : ℤ) := by
    simp only [D, map_add, map_zsmul, hdegO, hdegp, hdegq, smul_eq_mul, mul_one]
    ring
  have hdegDsub : Divisor.degree Dsub = (d : ℤ) - 2 := by
    simp only [Dsub, map_sub, map_zsmul, hdegO, hdegp, hdegq, smul_eq_mul, mul_one]
    ring
  let φ : riemannRochSpace D →ₗ[K] (Fin (n + 1) → K) × (Fin (n + 1) → K) :=
    { toFun := fun f ↦
        (fun k ↦ placeCoeffLinear hE p hup (-(k.1 : ℤ)) f.1,
         fun k ↦ placeCoeffLinear hE q huq (-(k.1 : ℤ)) f.1)
      map_add' := fun f g ↦ by ext k <;> simp
      map_smul' := fun c f ↦ by ext k <;> simp }
  have hker_le : LinearMap.ker φ ≤
      Submodule.comap (riemannRochSpace D).subtype (riemannRochSpace Dsub) := by
    intro f hf
    rw [LinearMap.mem_ker] at hf
    change f.1 ∈ riemannRochSpace Dsub
    by_cases hf0 : f.1 = 0
    · rw [hf0]; exact Submodule.zero_mem _
    rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
    intro P
    have hD_P := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp f.2 P
    by_cases hPp : P = p
    · rw [hPp] at hD_P ⊢
      have hDp : D.coeff p = (n : ℤ) := by
        simp [D, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
          WeilDivisor.coeff_ofPoint_of_ne hpq]
      have hDsubp : Dsub.coeff p = -1 := by
        simp [Dsub, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
          WeilDivisor.coeff_ofPoint_of_ne hpq]
      rw [hDsubp]
      have hord_ge : 1 ≤ p.ord f.1 := by
        refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE p hup hf0 1 fun m hm ↦ ?_
        by_cases hmlt : m < -(n : ℤ)
        · exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hf0 (by omega)
        · push Not at hmlt
          have hk_lt : (-m).toNat < n + 1 := by omega
          have hk_eq : -(((-m).toNat : ℕ) : ℤ) = m := by omega
          have h0 := congrFun (congrArg Prod.fst hf) ⟨(-m).toNat, hk_lt⟩
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, placeCoeffLinear_apply,
            Prod.fst_zero, Pi.zero_apply] at h0
          rwa [hk_eq] at h0
      omega
    · by_cases hPq : P = q
      · rw [hPq] at hD_P ⊢
        have hDq : D.coeff q = (n : ℤ) := by
          simp [D, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
            WeilDivisor.coeff_ofPoint_of_ne hpq.symm]
        have hDsubq : Dsub.coeff q = -1 := by
          simp [Dsub, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
            WeilDivisor.coeff_ofPoint_of_ne hpq.symm]
        rw [hDsubq]
        have hord_ge : 1 ≤ q.ord f.1 := by
          refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE q huq hf0 1 fun m hm ↦ ?_
          by_cases hmlt : m < -(n : ℤ)
          · exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hf0 (by omega)
          · push Not at hmlt
            have hk_lt : (-m).toNat < n + 1 := by omega
            have hk_eq : -(((-m).toNat : ℕ) : ℤ) = m := by omega
            have h0 := congrFun (congrArg Prod.snd hf) ⟨(-m).toNat, hk_lt⟩
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, placeCoeffLinear_apply,
              Prod.snd_zero, Pi.zero_apply] at h0
            rwa [hk_eq] at h0
        omega
      · have hPeq : Dsub.coeff P = D.coeff P := by
          simp [D, Dsub, WeilDivisor.coeff_ofPoint_of_ne hPp, WeilDivisor.coeff_ofPoint_of_ne hPq]
        rw [hPeq]
        exact hD_P
  have : FiniteDimensional K (riemannRochSpace D) := finiteDimensional_riemannRochSpace hE D
  have : FiniteDimensional K (riemannRochSpace Dsub) := finiteDimensional_riemannRochSpace hE Dsub
  have hdimD : Module.finrank K (riemannRochSpace D) = d + 2 * n := by
    have := dim_riemannRoch_eq_degree_of_genus_one hE hgE D (by omega)
    rw [Divisor.dim_def, hdegD] at this
    omega
  have hdimDsub : Module.finrank K (riemannRochSpace Dsub) = d - 2 := by
    have := dim_riemannRoch_eq_degree_of_genus_one hE hgE Dsub (by omega)
    rw [Divisor.dim_def, hdegDsub] at this
    omega
  have hker_dim : Module.finrank K (LinearMap.ker φ) ≤ d - 2 := by
    have h1 := Submodule.finrank_mono hker_le
    let f_emb : Submodule.comap (riemannRochSpace D).subtype (riemannRochSpace Dsub) →ₗ[K]
        riemannRochSpace Dsub :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf_inj : Function.Injective f_emb := fun x y h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : riemannRochSpace Dsub ↦ (z : E)) h))
    have h2 := LinearMap.finrank_le_finrank_of_injective hf_inj
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hcod : Module.finrank K ((Fin (n + 1) → K) × (Fin (n + 1) → K)) = 2 * n + 2 := by
    simp [Module.finrank_prod]
    omega
  have hrange_eq : Module.finrank K (LinearMap.range φ) =
      Module.finrank K ((Fin (n + 1) → K) × (Fin (n + 1) → K)) := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    omega
  have hrange_top : LinearMap.range φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrange_eq
  have hmem : (αp, αq) ∈ LinearMap.range φ := by rw [hrange_top]; trivial
  obtain ⟨⟨f, hfD⟩, hf_eq⟩ := hmem
  refine ⟨f, hfD, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h := congrFun (congrArg Prod.fst hf_eq) k
    simpa [φ] using h
  · have h := congrFun (congrArg Prod.snd hf_eq) k
    simpa [φ] using h

/-- Existence of a base function `fE ∈ L_E(d₀ · O)` with exact pole order `d₀` at `O` and simple
zeros at `p` and `q` (`O.ord fE = -d₀`, `p.ord fE = 1`, `q.ord fE = 1`). -/
theorem exists_elliptic_base_function (hE : IsFunctionField K E) (hgE : genus K E = 1)
    {O p q : Place K E} (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q) :
    let d0 := ellipticPoleDegree K
    ∃ fE : E,
      fE ∈ riemannRochSpace ((d0 : ℤ) • WeilDivisor.ofPoint O) ∧
      O.ord fE = -(d0 : ℤ) ∧ p.ord fE = 1 ∧ q.ord fE = 1 := by
  intro d0
  have hd0 : 4 ≤ d0 := four_le_ellipticPoleDegree K
  have hdegO : Divisor.degree (WeilDivisor.ofPoint O) = 1 := by
    rw [Divisor.degree_ofPoint, O.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]; rfl
  have hdegp : Divisor.degree (WeilDivisor.ofPoint p) = 1 := by
    rw [Divisor.degree_ofPoint, p.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]; rfl
  have hdegq : Divisor.degree (WeilDivisor.ofPoint q) = 1 := by
    rw [Divisor.degree_ofPoint, q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]; rfl
  let D : Divisor K E := (d0 : ℤ) • WeilDivisor.ofPoint O - WeilDivisor.ofPoint p -
    WeilDivisor.ofPoint q
  let DO : Divisor K E := ((d0 : ℤ) - 1) • WeilDivisor.ofPoint O - WeilDivisor.ofPoint p -
    WeilDivisor.ofPoint q
  let Dp : Divisor K E := (d0 : ℤ) • WeilDivisor.ofPoint O - (2 : ℤ) • WeilDivisor.ofPoint p -
    WeilDivisor.ofPoint q
  let Dq : Divisor K E := (d0 : ℤ) • WeilDivisor.ofPoint O - WeilDivisor.ofPoint p -
    (2 : ℤ) • WeilDivisor.ofPoint q
  have : FiniteDimensional K (riemannRochSpace D) := finiteDimensional_riemannRochSpace hE D
  have : FiniteDimensional K (riemannRochSpace DO) := finiteDimensional_riemannRochSpace hE DO
  have : FiniteDimensional K (riemannRochSpace Dp) := finiteDimensional_riemannRochSpace hE Dp
  have : FiniteDimensional K (riemannRochSpace Dq) := finiteDimensional_riemannRochSpace hE Dq
  have hdimD : Module.finrank K (riemannRochSpace D) = d0 - 2 := by
    have hdeg : Divisor.degree D = (d0 : ℤ) - 2 := by
      simp only [D, map_sub, map_zsmul, hdegO, hdegp, hdegq, smul_eq_mul, mul_one]; ring
    have := dim_riemannRoch_eq_degree_of_genus_one hE hgE D (by omega)
    rw [Divisor.dim_def, hdeg] at this; omega
  have hdimDO : Module.finrank K (riemannRochSpace DO) = d0 - 3 := by
    have hdeg : Divisor.degree DO = (d0 : ℤ) - 3 := by
      simp only [DO, map_sub, map_zsmul, hdegO, hdegp, hdegq, smul_eq_mul, mul_one]; ring
    have := dim_riemannRoch_eq_degree_of_genus_one hE hgE DO (by omega)
    rw [Divisor.dim_def, hdeg] at this; omega
  have hdimDp : Module.finrank K (riemannRochSpace Dp) = d0 - 3 := by
    have hdeg : Divisor.degree Dp = (d0 : ℤ) - 3 := by
      simp only [Dp, map_sub, map_zsmul, hdegO, hdegp, hdegq, smul_eq_mul, mul_one]; ring
    have := dim_riemannRoch_eq_degree_of_genus_one hE hgE Dp (by omega)
    rw [Divisor.dim_def, hdeg] at this; omega
  have hdimDq : Module.finrank K (riemannRochSpace Dq) = d0 - 3 := by
    have hdeg : Divisor.degree Dq = (d0 : ℤ) - 3 := by
      simp only [Dq, map_sub, map_zsmul, hdegO, hdegp, hdegq, smul_eq_mul, mul_one]; ring
    have := dim_riemannRoch_eq_degree_of_genus_one hE hgE Dq (by omega)
    rw [Divisor.dim_def, hdeg] at this; omega
  have hneO : ∃ v ∈ riemannRochSpace D, v ∉ riemannRochSpace DO := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show riemannRochSpace D ≤ riemannRochSpace DO from hall)
    omega
  have hnep : ∃ v ∈ riemannRochSpace D, v ∉ riemannRochSpace Dp := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show riemannRochSpace D ≤ riemannRochSpace Dp from hall)
    omega
  have hneq : ∃ v ∈ riemannRochSpace D, v ∉ riemannRochSpace Dq := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show riemannRochSpace D ≤ riemannRochSpace Dq from hall)
    omega
  obtain ⟨vO, hvO_D, hvO_not⟩ := hneO
  obtain ⟨vp, hvp_D, hvp_not⟩ := hnep
  obtain ⟨vq, hvq_D, hvq_not⟩ := hneq
  have huniq : ∀ (H : Submodule K E) (x y : E), (x ∉ H ∨ y ∉ H) →
      ∀ c₁ c₂ : K, c₁ ≠ c₂ → x + c₁ • y ∈ H → x + c₂ • y ∈ H → False := by
    intro H x y hxy c₁ c₂ hne h1 h2
    have hsub : (c₁ - c₂) • y ∈ H := by
      have := H.sub_mem h1 h2
      rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
    have hy : y ∈ H := by
      have := H.smul_mem (c₁ - c₂)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
    have hx : x ∈ H := by
      have := H.sub_mem h1 (H.smul_mem c₁ hy)
      rwa [add_sub_cancel_right] at this
    exact hxy.elim (fun h ↦ h hx) (fun h ↦ h hy)
  have h_avoid2 : ∃ c : K,
      vO + c • vp ∉ riemannRochSpace DO ∧ vO + c • vp ∉ riemannRochSpace Dp := by
    classical
    obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq K 3
    by_contra hall; push Not at hall
    have hle1 : (S.filter fun c ↦ vO + c • vp ∈ riemannRochSpace DO).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
      exact huniq _ vO vp (Or.inl hvO_not) a b hne (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
    have hle2 : (S.filter fun c ↦ vO + c • vp ∈ riemannRochSpace Dp).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
      exact huniq _ vO vp (Or.inr hvp_not) a b hne (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
    have hcov : S ⊆ (S.filter fun c ↦ vO + c • vp ∈ riemannRochSpace DO) ∪
        (S.filter fun c ↦ vO + c • vp ∈ riemannRochSpace Dp) := by
      intro c hc
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : vO + c • vp ∈ riemannRochSpace DO
      · exact Or.inl ⟨hc, h1⟩
      · exact Or.inr ⟨hc, hall c h1⟩
    have := Finset.card_le_card hcov
    have := Finset.card_union_le (S.filter fun c ↦ vO + c • vp ∈ riemannRochSpace DO)
      (S.filter fun c ↦ vO + c • vp ∈ riemannRochSpace Dp)
    omega
  obtain ⟨c₁, hwO, hwp⟩ := h_avoid2
  let w : E := vO + c₁ • vp
  have hwD : w ∈ riemannRochSpace D :=
    (riemannRochSpace D).add_mem hvO_D ((riemannRochSpace D).smul_mem c₁ hvp_D)
  have h_avoid3 : ∃ c : K,
      w + c • vq ∉ riemannRochSpace DO ∧
      w + c • vq ∉ riemannRochSpace Dp ∧
      w + c • vq ∉ riemannRochSpace Dq := by
    classical
    obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq K 4
    by_contra hall; push Not at hall
    have hleO : (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace DO).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
      exact huniq _ w vq (Or.inl hwO) a b hne (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
    have hlep : (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dp).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
      exact huniq _ w vq (Or.inl hwp) a b hne (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
    have hleq : (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dq).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
      exact huniq _ w vq (Or.inr hvq_not) a b hne (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
    have hcov : S ⊆ (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace DO) ∪
        ((S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dp) ∪
         (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dq)) := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : w + c • vq ∈ riemannRochSpace DO
      · exact Or.inl ⟨hc, h1⟩
      · by_cases h2 : w + c • vq ∈ riemannRochSpace Dp
        · exact Or.inr (Or.inl ⟨hc, h2⟩)
        · exact Or.inr (Or.inr ⟨hc, hall c h1 h2⟩)
    have := Finset.card_le_card hcov
    have := Finset.card_union_le
      (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace DO)
      ((S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dp) ∪
       (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dq))
    have := Finset.card_union_le
      (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dp)
      (S.filter fun c ↦ w + c • vq ∈ riemannRochSpace Dq)
    omega
  obtain ⟨c₂, hfO, hfp, hfq⟩ := h_avoid3
  let fE : E := w + c₂ • vq
  have hfD : fE ∈ riemannRochSpace D :=
    (riemannRochSpace D).add_mem hwD ((riemannRochSpace D).smul_mem c₂ hvq_D)
  have hf_ne : fE ≠ 0 := fun h0 ↦ hfO (by
    change fE ∈ riemannRochSpace DO; rw [h0]; exact Submodule.zero_mem _)
  have hD_le_O : D ≤ (d0 : ℤ) • WeilDivisor.ofPoint O := fun P ↦ by
    change D.coeff P ≤ ((d0 : ℤ) • WeilDivisor.ofPoint O).coeff P
    by_cases hPp : P = p
    · rw [hPp]
      simp [D, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
        WeilDivisor.coeff_ofPoint_of_ne hpq]
    · by_cases hPq : P = q
      · rw [hPq]
        simp [D, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
          WeilDivisor.coeff_ofPoint_of_ne hpq.symm]
      · simp [D, WeilDivisor.coeff_ofPoint_of_ne hPp, WeilDivisor.coeff_ofPoint_of_ne hPq]
  refine ⟨fE, riemannRochSpace_mono hD_le_O hfD, ?_, ?_, ?_⟩
  · have hge := (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hfD O
    have hDO_O : D.coeff O = (d0 : ℤ) := by
      simp [D, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp,
        WeilDivisor.coeff_ofPoint_of_ne hOq]
    rw [hDO_O] at hge
    have hle : O.ord fE ≤ -(d0 : ℤ) := by
      by_contra hgt; push Not at hgt
      apply hfO
      change fE ∈ riemannRochSpace DO
      rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]
      intro P
      by_cases hPO : P = O
      · rw [hPO]
        have : DO.coeff O = (d0 : ℤ) - 1 := by
          simp [DO, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp,
            WeilDivisor.coeff_ofPoint_of_ne hOq]
        omega
      · have hPeq : DO.coeff P = D.coeff P := by
          simp [DO, D, WeilDivisor.coeff_ofPoint_of_ne hPO]
        rw [hPeq]
        exact (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hfD P
    omega
  · have hge := (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hfD p
    have hDp_p : D.coeff p = -1 := by
      simp [D, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
        WeilDivisor.coeff_ofPoint_of_ne hpq]
    rw [hDp_p] at hge
    have hle : p.ord fE ≤ 1 := by
      by_contra hgt; push Not at hgt
      apply hfp
      change fE ∈ riemannRochSpace Dp
      rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]
      intro P
      by_cases hPp : P = p
      · rw [hPp]
        have : Dp.coeff p = -2 := by
          simp [Dp, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
            WeilDivisor.coeff_ofPoint_of_ne hpq]
        omega
      · have hPeq : Dp.coeff P = D.coeff P := by
          simp [Dp, D, WeilDivisor.coeff_ofPoint_of_ne hPp]
        rw [hPeq]
        exact (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hfD P
    omega
  · have hge := (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hfD q
    have hDq_q : D.coeff q = -1 := by
      simp [D, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
        WeilDivisor.coeff_ofPoint_of_ne hpq.symm]
    rw [hDq_q] at hge
    have hle : q.ord fE ≤ 1 := by
      by_contra hgt; push Not at hgt
      apply hfq
      change fE ∈ riemannRochSpace Dq
      rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]
      intro P
      by_cases hPq : P = q
      · rw [hPq]
        have : Dq.coeff q = -2 := by
          simp [Dq, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
            WeilDivisor.coeff_ofPoint_of_ne hpq.symm]
        omega
      · have hPeq : Dq.coeff P = D.coeff P := by
          simp [Dq, D, WeilDivisor.coeff_ofPoint_of_ne hPq]
        rw [hPeq]
        exact (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hfD P
    omega

/-- **Division with remainder in `L_E(d₀ m · O)`**: for any `fE ∈ L_E(d₀ · O)` with
`O.ord fE = -d₀` (`d₀ ≥ 4`) and any `m ≥ 3`, every `h ∈ L_E(d₀ m · O)` can be written as
`h = fE * q + r` with `q ∈ L_E(d₀ (m - 1) · O)` and `r ∈ L_E(2 d₀ · O)`. -/
theorem elliptic_mul_decomp (hE : IsFunctionField K E) (hgE : genus K E = 1)
    {O : Place K E} {d0 : ℕ} (hd0 : 4 ≤ d0) {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((d0 : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(d0 : ℤ)) :
    ∀ {m : ℕ}, 3 ≤ m →
    ∀ h ∈ riemannRochSpace (((d0 * m : ℕ) : ℤ) • WeilDivisor.ofPoint O),
      ∃ q ∈ riemannRochSpace (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O),
      ∃ r ∈ riemannRochSpace (((2 * d0 : ℕ) : ℤ) • WeilDivisor.ofPoint O),
        h = fE * q + r := by
  intro m hm h hh
  have hfE_ne : fE ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at hfE_ord; omega
  have hdegO : Divisor.degree (WeilDivisor.ofPoint O) = 1 := by
    rw [Divisor.degree_ofPoint, O.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]; rfl
  have hgen : ∀ (N : ℕ) (w : E),
      w ∈ riemannRochSpace ((N : ℤ) • WeilDivisor.ofPoint O) →
      N ≤ d0 * m →
      ∃ q ∈ riemannRochSpace (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O),
      ∃ r ∈ riemannRochSpace (((2 * d0 : ℕ) : ℤ) • WeilDivisor.ofPoint O),
        w = fE * q + r := by
    intro N
    induction N with
    | zero =>
      intro w hw _
      refine ⟨0, Submodule.zero_mem _, w, ?_, by ring⟩
      exact riemannRochSpace_mono
        (fun P ↦ by
          change ((0 : ℕ) : ℤ) * (WeilDivisor.ofPoint O).coeff P ≤
            (((2 * d0 : ℕ) : ℤ) * (WeilDivisor.ofPoint O).coeff P)
          by_cases hPO : P = O
          · rcases hPO with rfl; simp [WeilDivisor.coeff_ofPoint_self]
          · simp [WeilDivisor.coeff_ofPoint_of_ne hPO]) hw
    | succ N ih =>
      intro w hw hNle
      by_cases hsmall : N + 1 ≤ 2 * d0
      · refine ⟨0, Submodule.zero_mem _, w, ?_, by ring⟩
        exact riemannRochSpace_mono
          (fun P ↦ by
            change (((N + 1 : ℕ) : ℤ) * (WeilDivisor.ofPoint O).coeff P) ≤
              (((2 * d0 : ℕ) : ℤ) * (WeilDivisor.ofPoint O).coeff P)
            by_cases hPO : P = O
            · rcases hPO with rfl; simp [WeilDivisor.coeff_ofPoint_self]; omega
            · simp [WeilDivisor.coeff_ofPoint_of_ne hPO]) hw
      · push Not at hsmall
        set k : ℕ := N + 1 - d0
        have hk_ge : 2 ≤ k := by omega
        have hk_le : k ≤ d0 * (m - 1) := by
          have : d0 * m = d0 * (m - 1) + d0 := by
            have : m = (m - 1) + 1 := by omega
            conv_lhs => rw [this, mul_add, mul_one]
          omega
        have hex_g : ∃ g ∈ riemannRochSpace ((k : ℤ) • WeilDivisor.ofPoint O),
            g ∉ riemannRochSpace (((k - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O) := by
          by_contra hall; push Not at hall
          have : FiniteDimensional K (riemannRochSpace ((k : ℤ) • WeilDivisor.ofPoint O)) :=
            finiteDimensional_riemannRochSpace hE _
          have : FiniteDimensional K
              (riemannRochSpace (((k - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O)) :=
            finiteDimensional_riemannRochSpace hE _
          have hdimk : Module.finrank K
              (riemannRochSpace ((k : ℤ) • WeilDivisor.ofPoint O)) = k := by
            have := dim_riemannRoch_eq_degree_of_genus_one hE hgE
              ((k : ℤ) • WeilDivisor.ofPoint O) (by simp [hdegO]; omega)
            rw [Divisor.dim_def] at this
            simp only [map_zsmul, hdegO, smul_eq_mul, mul_one] at this; omega
          have hdimk1 : Module.finrank K
              (riemannRochSpace (((k - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O)) = k - 1 := by
            have := dim_riemannRoch_eq_degree_of_genus_one hE hgE
              (((k - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O) (by simp [hdegO]; omega)
            rw [Divisor.dim_def] at this
            simp only [map_zsmul, hdegO, smul_eq_mul, mul_one] at this; omega
          have hle := Submodule.finrank_mono (show riemannRochSpace
              ((k : ℤ) • WeilDivisor.ofPoint O) ≤
              riemannRochSpace (((k - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O) from hall)
          omega
        obtain ⟨g, hg_mem, hg_not⟩ := hex_g
        have hg_ne : g ≠ 0 := fun h0 ↦ hg_not (by rw [h0]; exact Submodule.zero_mem _)
        have hg_ord : O.ord g = -(k : ℤ) := by
          have hge := (mem_riemannRochSpace_iff_neg_le_ord hg_ne).mp hg_mem O
          simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hge
          have hle : O.ord g ≤ -(k : ℤ) := by
            by_contra hgt; push Not at hgt
            apply hg_not
            rw [mem_riemannRochSpace_iff_neg_le_ord hg_ne]
            intro P
            by_cases hPO : P = O
            · rw [hPO]; simp [WeilDivisor.coeff_ofPoint_self]; omega
            · have hP := (mem_riemannRochSpace_iff_neg_le_ord hg_ne).mp hg_mem P
              simpa [WeilDivisor.coeff_ofPoint_of_ne hPO] using hP
          omega
        have hfg_mem : fE * g ∈ riemannRochSpace
            (((N + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O) := by
          have hfg_ne : fE * g ≠ 0 := mul_ne_zero hfE_ne hg_ne
          rw [mem_riemannRochSpace_iff_neg_le_ord hfg_ne]
          intro P
          rw [P.ord_mul hfE_ne hg_ne]
          have h1 := (mem_riemannRochSpace_iff_neg_le_ord hfE_ne).mp hfE_mem P
          have h2 := (mem_riemannRochSpace_iff_neg_le_ord hg_ne).mp hg_mem P
          by_cases hPO : P = O
          · rw [hPO] at h1 h2 ⊢
            simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at h1 h2 ⊢
            omega
          · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPO,
              mul_zero] at h1 h2 ⊢
            omega
        have hfg_ord : O.ord (fE * g) = -((N + 1 : ℕ) : ℤ) := by
          rw [O.ord_mul hfE_ne hg_ne, hfE_ord, hg_ord]; omega
        obtain ⟨uO, huO, _⟩ := O.exists_ord_eq_one_and_forall_mem_ord_eq_zero (s := ∅)
        have hfg_coeff_ne :
            (placeLaurentHom hE O huO (fE * g)).coeff (-((N + 1 : ℕ) : ℤ)) ≠ 0 := by
          have hne : placeLaurentHom hE O huO (fE * g) ≠ 0 :=
            fun h0 ↦ (mul_ne_zero hfE_ne hg_ne)
              ((injective_placeLaurentHom hE O huO) (by rwa [map_zero]))
          have hord := order_placeLaurentHom hE O huO (mul_ne_zero hfE_ne hg_ne)
          rw [hfg_ord] at hord
          rw [← hord]
          exact HahnSeries.coeff_order_eq_zero.not.mpr hne
        let c : K := (placeLaurentHom hE O huO w).coeff (-((N + 1 : ℕ) : ℤ)) *
          ((placeLaurentHom hE O huO (fE * g)).coeff (-((N + 1 : ℕ) : ℤ)))⁻¹
        let w' : E := w - c • (fE * g)
        have hw'_mem : w' ∈ riemannRochSpace ((N : ℤ) • WeilDivisor.ofPoint O) := by
          have hw'_big : w' ∈ riemannRochSpace
              (((N + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O) :=
            Submodule.sub_mem (riemannRochSpace (((N + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint O))
              hw (Submodule.smul_mem _ c hfg_mem)
          by_cases hw'0 : w' = 0
          · rw [hw'0]; exact Submodule.zero_mem _
          rw [mem_riemannRochSpace_iff_neg_le_ord hw'0]
          intro P
          by_cases hPO : P = O
          · rw [hPO]
            simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
            have hge : -(N : ℤ) ≤ O.ord w' := by
              refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE O huO hw'0 (-(N : ℤ))
                fun j hj ↦ ?_
              by_cases hjlt : j < -((N + 1 : ℕ) : ℤ)
              · have hge' := (mem_riemannRochSpace_iff_neg_le_ord hw'0).mp hw'_big O
                simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hge'
                exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE O huO hw'0 (by omega)
              · have hjeq : j = -((N + 1 : ℕ) : ℤ) := by omega
                subst hjeq
                have hlin := map_sub (placeCoeffLinear hE O huO (-((N + 1 : ℕ) : ℤ))) w
                  (c • (fE * g))
                rw [map_smul, placeCoeffLinear_apply, placeCoeffLinear_apply,
                  placeCoeffLinear_apply] at hlin
                change (placeLaurentHom hE O huO (w - c • (fE * g))).coeff _ = _
                rw [hlin, smul_eq_mul]
                dsimp only [c]
                rw [mul_assoc, inv_mul_cancel₀ hfg_coeff_ne, mul_one, sub_self]
            omega
          · have hP := (mem_riemannRochSpace_iff_neg_le_ord hw'0).mp hw'_big P
            simpa [WeilDivisor.coeff_ofPoint_of_ne hPO] using hP
        obtain ⟨q', hq', r, hr, hw'_eq⟩ := ih w' hw'_mem (by omega)
        have hg_big : g ∈ riemannRochSpace
            (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O) :=
          riemannRochSpace_mono
            (fun P ↦ by
              change ((k : ℤ) * (WeilDivisor.ofPoint O).coeff P) ≤
                (((d0 * (m - 1) : ℕ) : ℤ) * (WeilDivisor.ofPoint O).coeff P)
              by_cases hPO : P = O
              · rw [hPO]; simp [WeilDivisor.coeff_ofPoint_self]; omega
              · simp [WeilDivisor.coeff_ofPoint_of_ne hPO]) hg_mem
        refine ⟨q' + c • g, (riemannRochSpace _).add_mem hq'
            ((riemannRochSpace _).smul_mem c hg_big), r, hr, ?_⟩
        calc w = w' + c • (fE * g) := by dsimp [w']; ring
          _ = (fE * q' + r) + c • (fE * g) := by rw [hw'_eq]
          _ = fE * (q' + c • g) + r := by
              rw [mul_add, mul_smul_comm]; ring
  exact hgen (d0 * m) h hh le_rfl

end EllipticHelpers

end AlgebraicGeometry
