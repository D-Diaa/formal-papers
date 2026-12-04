module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurveModelSpec
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DedekindCert
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DedekindExtract
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwoChartGenus

/-!
# Dedekind Affine Chart Specialization Certificates

This file packages the specialization transfer of a Dedekind affine chart
`R = holomorphyRing {P | x ∈ P.integers}` of a function field `F / Ω` (over an algebraically
closed field `Ω`) to `R_k = holomorphyRing {Q | x_k ∈ Q.integers}` of a specialized function
field `F_k / k` along a ring specialization `(σ, Φ)`:

* `AlgebraicGeometry.exists_dedekind_chart_spec_cert`: extracts the factored trace discriminant
  and `DedekindExtract` ramification certificates into a finite set `S_chart ⊆ Ω`, transfers
  them through `Φ` to a `k[X]`-free subalgebra `R0 ⊆ F_k`, proves `IsDedekindDomain R0` and
  unramifiedness via `DedekindCert`, and identifies `R0 = R_k` via
  `TwoChartGenus.integralClosure_eq_holomorphyRing_of_dedekind`.
-/

@[expose] public section

universe u

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix

namespace AlgebraicGeometry

section DedekindChartSpec

/-- Private helper: if a Dedekind `k`-subalgebra `R0 ⊆ F_k` contains `x_k` and admits a
`Polynomial k`-basis `eR0` spanning `F_k` over `k⟮x_k⟯`, then `R0` equals the affine holomorphy
ring `holomorphyRing {Q | x_k ∈ Q.integers}`. -/
private theorem dedekind_subalgebra_eq_holomorphyRing {k F_k : Type u} [Field k] [Field F_k]
    [Algebra k F_k] (hFk : IsFunctionField k F_k) {x_k : F_k} (hxk_tr : Transcendental k x_k)
    (R0 : Subalgebra k F_k) (hx_in_R0 : x_k ∈ R0)
    [Algebra (Polynomial k) R0]
    (hXR0 : ∀ (p : Polynomial k) (r : R0),
      ((p • r : R0) : F_k) = Polynomial.aeval x_k p * (r : F_k))
    {m : ℕ} (eR0 : Module.Basis (Fin m) (Polynomial k) R0)
    (hDed_R0 : IsDedekindDomain R0)
    (he_span_k : Submodule.span k⟮x_k⟯ (Set.range fun i : Fin m ↦ (eR0 i : F_k)) = ⊤) :
    R0 = holomorphyRing {Q : Place k F_k | x_k ∈ Q.integers} := by
  classical
  have _ : IsDedekindDomain R0 := hDed_R0
  have hR0_int : ∀ r : R0, _root_.IsIntegral (Algebra.adjoin k ({x_k} : Set F_k)) (r : F_k) := by
    let B_k := Algebra.adjoin k ({x_k} : Set F_k)
    let e_poly_k : Polynomial k ≃ₐ[k] B_k := Polynomial.algEquivOfTranscendental k x_k hxk_tr
    have hB_le : B_k ≤ R0 := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx_in_R0)
    let _ : Algebra B_k R0 := (Subalgebra.inclusion hB_le).toRingHom.toAlgebra
    have _ : IsScalarTower B_k R0 F_k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hfin_B : Module.Finite B_k R0 := by
      refine ⟨⟨Finset.univ.image eR0, ?_⟩⟩
      rw [eq_top_iff]
      intro r _
      have hr : r = ∑ i : Fin m, (e_poly_k (eR0.repr r i)) • eR0 i := by
        apply Subtype.ext
        conv_lhs => rw [← eR0.sum_repr r]
        change R0.val _ = R0.val _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((eR0.repr r i • eR0 i : R0) : F_k) =
          ((e_poly_k (eR0.repr r i) : B_k) : F_k) * (eR0 i : F_k)
        rw [hXR0]
        congr 1
        symm
        induction (eR0.repr r i) using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, Subalgebra.coe_add, ih₁, ih₂, map_add]
        | monomial n a =>
          have hC : ((e_poly_k (Polynomial.C a) : B_k) : F_k) = algebraMap k F_k a := by
            have h1 : e_poly_k (Polynomial.C a) = algebraMap k B_k a := AlgEquiv.commutes e_poly_k a
            rw [h1]; rfl
          have hX : ((e_poly_k Polynomial.X : B_k) : F_k) = x_k := by
            simp [e_poly_k, Polynomial.algEquivOfTranscendental]
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
            Subalgebra.coe_pow, hC, hX, Polynomial.aeval_mul, Polynomial.aeval_C,
            Polynomial.aeval_X_pow]
      rw [hr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hR0_alg_int : Algebra.IsIntegral B_k R0 := Algebra.IsIntegral.of_finite B_k R0
    intro r
    exact (hR0_alg_int.isIntegral r).map (IsScalarTower.toAlgHom B_k R0 F_k)
  have _ : IsFractionRing R0 F_k := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, hr⟩
      have hr0 : (r : F_k) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hr (Subtype.ext h0)
      exact isUnit_iff_ne_zero.mpr hr0
    · intro z
      have hz_span : z ∈ Submodule.span k⟮x_k⟯ (Set.range fun i : Fin m ↦ (eR0 i : F_k)) :=
        he_span_k.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz_span
      obtain ⟨c, hc⟩ := hz_span
      let eRFk : RatFunc k ≃ₐ[k] k⟮x_k⟯ := RatFunc.algEquivOfTranscendental x_k hxk_tr
      have heRFk_poly : ∀ p : Polynomial k,
          (eRFk (algebraMap (Polynomial k) (RatFunc k) p) : F_k) = Polynomial.aeval x_k p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, map_add, map_add]
          change (eRFk (algebraMap (Polynomial k) (RatFunc k) p₁) : F_k) +
            (eRFk (algebraMap (Polynomial k) (RatFunc k) p₂) : F_k) = _
          rw [ih₁, ih₂]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
          have hC : eRFk (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a)) =
              algebraMap k k⟮x_k⟯ a := by
            have h1 : algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a) =
                algebraMap k (RatFunc k) a := rfl
            rw [h1, AlgEquiv.commutes]
          have hX : (eRFk (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) : F_k) = x_k := by
            rw [RatFunc.algebraMap_X]
            exact RatFunc.algEquivOfTranscendental_X x_k hxk_tr
          change (eRFk (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a)) : F_k) *
              (eRFk (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) : F_k) ^ n = _
          rw [hC, hX, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]; rfl
      let den : Fin m → Polynomial k := fun i ↦ (eRFk.symm (c i)).denom
      let num : Fin m → Polynomial k := fun i ↦ (eRFk.symm (c i)).num
      let Dp : Polynomial k := ∏ i : Fin m, den i
      have hDp_ne : Dp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero _
      have hDp_x_ne : Polynomial.aeval x_k Dp ≠ 0 := fun h0 ↦ hxk_tr ⟨Dp, hDp_ne, h0⟩
      let dR0 : R0 := algebraMap (Polynomial k) R0 Dp
      have hdR0_val : (dR0 : F_k) = Polynomial.aeval x_k Dp := by
        have h := hXR0 Dp 1
        rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h; exact h
      have hdR0_mem : dR0 ∈ nonZeroDivisors R0 :=
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hDp_x_ne (hdR0_val ▸ congrArg Subtype.val h0)
      choose qi hqi using fun i : Fin m ↦ Finset.dvd_prod_of_mem den (Finset.mem_univ i)
      let nR0 : R0 := ∑ i : Fin m, (qi i * num i) • eR0 i
      refine ⟨(nR0, ⟨dR0, hdR0_mem⟩), ?_⟩
      change z * (dR0 : F_k) = R0.val nR0
      rw [mul_comm, hdR0_val, ← hc,
        Finsupp.sum_fintype c (fun i a ↦ a • (eR0 i : F_k)) (fun _ ↦ zero_smul _ _),
        Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.aeval x_k Dp * ((c i : F_k) * (eR0 i : F_k)) =
        (((qi i * num i) • eR0 i : R0) : F_k)
      rw [hXR0]
      have hci : (c i : F_k) * Polynomial.aeval x_k (den i) = Polynomial.aeval x_k (num i) := by
        have h1 := RatFunc.num_div_denom (eRFk.symm (c i))
        have h2 : eRFk.symm (c i) * algebraMap (Polynomial k) (RatFunc k) (den i) =
            algebraMap (Polynomial k) (RatFunc k) (num i) := by
          nth_rw 1 [← h1]
          exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
            (RatFunc.denom_ne_zero _))
        have h3 := congrArg (fun w ↦ (eRFk w : F_k)) h2
        rw [map_mul, Subalgebra.coe_mul, AlgEquiv.apply_symm_apply, heRFk_poly, heRFk_poly] at h3
        exact h3
      dsimp only [Dp]
      rw [hqi i, map_mul, map_mul]
      calc Polynomial.aeval x_k (den i) * Polynomial.aeval x_k (qi i) *
            ((c i : F_k) * (eR0 i : F_k))
          = Polynomial.aeval x_k (qi i) * ((c i : F_k) * Polynomial.aeval x_k (den i)) *
              (eR0 i : F_k) := by
            ring
        _ = Polynomial.aeval x_k (qi i) * Polynomial.aeval x_k (num i) * (eR0 i : F_k) := by
            rw [hci]
    · intro r₁ r₂ h
      exact ⟨1, by simp [Subtype.ext h]⟩
  exact integralClosure_eq_holomorphyRing_of_dedekind hFk R0 hx_in_R0 hR0_int

/-- Private helper: transfer a single ramification certificate at a root `a₀ ∈ A` from `R` to
`R0` via the specialization homomorphism `Φ : S_A →+* F_k`. -/
private theorem transfer_ramification_at_root {Ω F k F_k : Type u}
    [Field Ω] [Field F] [Algebra Ω F] [Field k] [Field F_k] [Algebra k F_k]
    {A : Subring Ω} (σ : A →+* k) {S_A : Subring F} (Φ : S_A →+* F_k)
    (hΦ_A : ∀ c : A, ∃ hc : algebraMap Ω F c.1 ∈ S_A,
      Φ ⟨algebraMap Ω F c.1, hc⟩ = algebraMap k F_k (σ c))
    {x : F} {x_k : F_k} (hx_mem : x ∈ S_A) (hΦx : Φ ⟨x, hx_mem⟩ = x_k)
    {R : Subalgebra Ω F} [Algebra (Polynomial Ω) R]
    (hXR : ∀ (p : Polynomial Ω) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    {R0 : Subalgebra k F_k} [Algebra (Polynomial k) R0] [IsScalarTower k (Polynomial k) R0]
    (hXR0 : ∀ (p : Polynomial k) (r : R0),
      ((p • r : R0) : F_k) = Polynomial.aeval x_k p * (r : F_k))
    {m t : ℕ} (e : Module.Basis (Fin m) (Polynomial Ω) R)
    (eR0 : Module.Basis (Fin m) (Polynomial k) R0)
    (he_mem : ∀ i : Fin m, (e i : F) ∈ S_A)
    (heR0_val : ∀ i : Fin m, (eR0 i : F_k) = Φ ⟨(e i : F), he_mem i⟩)
    (a₀ : A) (eRam : Fin t → ℕ) (heRam : ∀ j, 1 ≤ eRam j)
    (ε π sEl wEl zEl qEl : Fin t → R) (uEl : Fin t → Ω) (huEl : ∀ j, uEl j ≠ 0)
    (q_sum1 : R) (hq_sum1 : ∑ j : Fin t, ε j - 1 =
      algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) * q_sum1)
    (q_orth : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → R)
    (hq_orth : ∀ j₁ j₂ (hne : j₁ ≠ j₂), ε j₁ * ε j₂ =
      algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) * q_orth j₁ j₂ hne)
    (q_pow : Fin t → R)
    (hq_pow : ∀ j, π j ^ eRam j =
      algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) * q_pow j)
    (hsplit : ∀ j, sEl j * algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) =
      wEl j * π j ^ eRam j)
    (hunit : ∀ j, sEl j * ε j = algebraMap Ω R (uEl j) * ε j + π j * zEl j +
      algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) * qEl j)
    (cBase : Fin m → ∀ j : Fin t, Fin (eRam j) → Ω) (qBase : Fin m → R)
    (hspan : ∀ i : Fin m, e i = (∑ j : Fin t, ∑ l : Fin (eRam j),
      algebraMap Ω R (cBase i j l) * (ε j * π j ^ l.1)) +
      algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) * qBase i)
    (hu_in : ∀ j, uEl j ∈ A) (huinv_in : ∀ j, (uEl j)⁻¹ ∈ A)
    (hcBase_in : ∀ i j l, cBase i j l ∈ A)
    (q_sum1_k : R0) (hq_sum1_mem : (q_sum1 : F) ∈ S_A)
    (hq_sum1_val : (q_sum1_k : F_k) = Φ ⟨(q_sum1 : F), hq_sum1_mem⟩)
    (εk πk sElk wElk zElk qElk qpowk : Fin t → R0)
    (hε_mem : ∀ j, (ε j : F) ∈ S_A) (hε_val : ∀ j, (εk j : F_k) = Φ ⟨(ε j : F), hε_mem j⟩)
    (hπ_mem : ∀ j, (π j : F) ∈ S_A) (hπ_val : ∀ j, (πk j : F_k) = Φ ⟨(π j : F), hπ_mem j⟩)
    (hsEl_mem : ∀ j, (sEl j : F) ∈ S_A)
    (hsEl_val : ∀ j, (sElk j : F_k) = Φ ⟨(sEl j : F), hsEl_mem j⟩)
    (hwEl_mem : ∀ j, (wEl j : F) ∈ S_A)
    (hwEl_val : ∀ j, (wElk j : F_k) = Φ ⟨(wEl j : F), hwEl_mem j⟩)
    (hzEl_mem : ∀ j, (zEl j : F) ∈ S_A)
    (hzEl_val : ∀ j, (zElk j : F_k) = Φ ⟨(zEl j : F), hzEl_mem j⟩)
    (hqEl_mem : ∀ j, (qEl j : F) ∈ S_A)
    (hqEl_val : ∀ j, (qElk j : F_k) = Φ ⟨(qEl j : F), hqEl_mem j⟩)
    (hqpow_mem : ∀ j, (q_pow j : F) ∈ S_A)
    (hqpow_val : ∀ j, (qpowk j : F_k) = Φ ⟨(q_pow j : F), hqpow_mem j⟩)
    (qorthk : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → R0)
    (hqorth_mem : ∀ j₁ j₂ (hne : j₁ ≠ j₂), (q_orth j₁ j₂ hne : F) ∈ S_A)
    (hqorth_val : ∀ j₁ j₂ (hne : j₁ ≠ j₂),
      (qorthk j₁ j₂ hne : F_k) = Φ ⟨(q_orth j₁ j₂ hne : F), hqorth_mem j₁ j₂ hne⟩)
    (qBasek : Fin m → R0) (hqBase_mem : ∀ i, (qBase i : F) ∈ S_A)
    (hqBase_val : ∀ i, (qBasek i : F_k) = Φ ⟨(qBase i : F), hqBase_mem i⟩) :
    ∃ (t' : ℕ) (eRam' : Fin t' → ℕ) (ε' π' sEl' wEl' zEl' qEl' : Fin t' → R0) (uEl' : Fin t' → k),
      (∀ j, 1 ≤ eRam' j) ∧
      (∀ j, uEl' j ≠ 0) ∧
      (∃ q : R0, (∑ j, ε' j) - 1 =
        algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) * q) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∃ q : R0, ε' j₁ * ε' j₂ =
        algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) * q) ∧
      (∀ j, ∃ q : R0, π' j ^ eRam' j =
        algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) * q) ∧
      (∀ j, sEl' j * algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) =
        wEl' j * π' j ^ eRam' j) ∧
      (∀ j, sEl' j * ε' j =
        algebraMap k R0 (uEl' j) * ε' j + π' j * zEl' j +
        algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) * qEl' j) ∧
      (∀ y : R0, ∃ (c : ∀ j : Fin t', Fin (eRam' j) → k) (q : R0),
        y = (∑ j : Fin t', ∑ l : Fin (eRam' j),
          algebraMap k R0 (c j l) * (ε' j * π' j ^ l.1)) +
          algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) * q) := by
  let uElk : Fin t → k := fun j ↦ σ ⟨uEl j, hu_in j⟩
  let cBasek : Fin m → ∀ j : Fin t, Fin (eRam j) → k :=
    fun i j l ↦ σ ⟨cBase i j l, hcBase_in i j l⟩
  obtain ⟨ha_mem, hΦa⟩ := hΦ_A a₀
  have hxa_mem : x - algebraMap Ω F a₀.1 ∈ S_A := S_A.sub_mem hx_mem ha_mem
  have hΦxa : Φ ⟨x - algebraMap Ω F a₀.1, hxa_mem⟩ = x_k - algebraMap k F_k (σ a₀) := by
    have hsub : (⟨x - algebraMap Ω F a₀.1, hxa_mem⟩ : S_A) =
        ⟨x, hx_mem⟩ - ⟨algebraMap Ω F a₀.1, ha_mem⟩ := Subtype.ext rfl
    rw [hsub, map_sub, hΦx, hΦa]
  have hxa_R : ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) : R) : F) =
      x - algebraMap Ω F a₀.1 := by
    have h1 := hXR (Polynomial.X - Polynomial.C a₀.1) 1
    rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
    rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hxa_R0 :
      ((algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) : R0) : F_k) =
      x_k - algebraMap k F_k (σ a₀) := by
    have h1 := hXR0 (Polynomial.X - Polynomial.C (σ a₀)) 1
    rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
    rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  refine ⟨t, eRam, εk, πk, sElk, wElk, zElk, qElk, uElk,
    heRam, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 : σ (⟨uEl j, hu_in j⟩ * ⟨(uEl j)⁻¹, huinv_in j⟩) = 1 := by
      have : (⟨uEl j, hu_in j⟩ : A) * ⟨(uEl j)⁻¹, huinv_in j⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ (huEl j))
      rw [this, map_one]
    rw [map_mul] at h1
    exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  · refine ⟨q_sum1_k, Subtype.ext ?_⟩
    change R0.val ((∑ j : Fin t, εk j) - 1) =
      R0.val (algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) * q_sum1_k)
    rw [map_sub, map_sum, map_one, map_mul]
    change (∑ j : Fin t, (εk j : F_k)) - 1 =
      ((algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) : R0) : F_k) *
        (q_sum1_k : F_k)
    rw [hxa_R0, hq_sum1_val, ← hΦxa]
    simp_rw [hε_val]
    rw [← map_one Φ, ← map_sum Φ, ← map_sub Φ, ← map_mul Φ]
    congr 1; apply Subtype.ext
    change S_A.subtype ((∑ j : Fin t, ⟨(ε j : F), hε_mem j⟩) - 1) =
      (x - algebraMap Ω F a₀.1) * (q_sum1 : F)
    rw [map_sub, map_sum, map_one]
    have hSval : ∀ j : Fin t, S_A.subtype ⟨(ε j : F), hε_mem j⟩ = (ε j : F) := fun _ ↦ rfl
    simp_rw [hSval]
    have h := congrArg R.val hq_sum1
    rw [map_sub, map_sum, map_one, map_mul] at h
    exact (by simpa only [Subalgebra.coe_val, hxa_R] using h)
  · intro j₁ j₂ hne
    refine ⟨qorthk j₁ j₂ hne, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hε_val, hε_val, hxa_R0, hqorth_val, ← hΦxa,
      ← map_mul Φ, ← map_mul Φ]
    congr 1; apply Subtype.ext
    change (ε j₁ : F) * (ε j₂ : F) = (x - algebraMap Ω F a₀.1) * (q_orth j₁ j₂ hne : F)
    have h := congrArg R.val (hq_orth j₁ j₂ hne)
    rw [map_mul, map_mul] at h
    change (ε j₁ : F) * (ε j₂ : F) =
      ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) : R) : F) *
        (q_orth j₁ j₂ hne : F) at h
    rw [hxa_R] at h; exact h
  · intro j
    refine ⟨qpowk j, Subtype.ext ?_⟩
    rw [Subalgebra.coe_pow, Subalgebra.coe_mul, hπ_val, hxa_R0, hqpow_val, ← hΦxa,
      ← map_pow Φ, ← map_mul Φ]
    congr 1; apply Subtype.ext
    change (π j : F) ^ eRam j = (x - algebraMap Ω F a₀.1) * (q_pow j : F)
    have h := congrArg R.val (hq_pow j)
    rw [map_pow, map_mul] at h
    change (π j : F) ^ eRam j =
      ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) : R) : F) *
        (q_pow j : F) at h
    rw [hxa_R] at h; exact h
  · intro j
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, hsEl_val, hwEl_val, hπ_val,
      hxa_R0, ← hΦxa, ← map_pow Φ, ← map_mul Φ, ← map_mul Φ]
    congr 1; apply Subtype.ext
    change (sEl j : F) * (x - algebraMap Ω F a₀.1) = (wEl j : F) * (π j : F) ^ eRam j
    have h := congrArg R.val (hsplit j)
    rw [map_mul, map_mul, map_pow] at h
    change (sEl j : F) *
      ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) : R) : F) =
      (wEl j : F) * (π j : F) ^ eRam j at h
    rw [hxa_R] at h; exact h
  · intro j
    obtain ⟨hu_mem, hΦu⟩ := hΦ_A ⟨uEl j, hu_in j⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_mul, Subalgebra.coe_mul, hsEl_val, hε_val, hπ_val, hzEl_val,
      hqEl_val, hxa_R0, ← hΦxa]
    have hscal : ((algebraMap k R0 (uElk j) : R0) : F_k) = Φ ⟨algebraMap Ω F (uEl j), hu_mem⟩ :=
      hΦu.symm
    rw [hscal, ← map_mul Φ, ← map_mul Φ, ← map_mul Φ, ← map_mul Φ, ← map_add Φ, ← map_add Φ]
    congr 1; apply Subtype.ext
    change (sEl j : F) * (ε j : F) =
      algebraMap Ω F (uEl j) * (ε j : F) + (π j : F) * (zEl j : F) +
        (x - algebraMap Ω F a₀.1) * (qEl j : F)
    have h := congrArg R.val (hunit j)
    rw [map_mul, map_add, map_add, map_mul, map_mul, map_mul] at h
    change (sEl j : F) * (ε j : F) =
      algebraMap Ω F (uEl j) * (ε j : F) + (π j : F) * (zEl j : F) +
        ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) : R) : F) *
          (qEl j : F) at h
    rw [hxa_R] at h; exact h
  · refine ramification_span_of_basis_span eR0 (σ a₀) eRam εk πk cBasek qBasek ?_
    intro i
    apply Subtype.ext
    change (eR0 i : F_k) = R0.val
      ((∑ j : Fin t, ∑ l : Fin (eRam j),
        algebraMap k R0 (cBasek i j l) * (εk j * πk j ^ l.1)) +
        algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) * qBasek i)
    rw [map_add, map_sum, map_mul, heR0_val]
    change Φ ⟨(e i : F), he_mem i⟩ =
      (∑ j : Fin t, R0.val (∑ l : Fin (eRam j),
        algebraMap k R0 (cBasek i j l) * (εk j * πk j ^ l.1))) +
      ((algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ a₀)) : R0) : F_k) *
        (qBasek i : F_k)
    rw [hxa_R0, hqBase_val, ← hΦxa]
    let sSum : S_A := ∑ j : Fin t, ∑ l : Fin (eRam j),
      ⟨algebraMap Ω F (cBase i j l), (hΦ_A ⟨cBase i j l, hcBase_in i j l⟩).choose⟩ *
        (⟨(ε j : F), hε_mem j⟩ * ⟨(π j : F), hπ_mem j⟩ ^ l.1)
    have hsum_eq :
        (∑ j : Fin t, R0.val (∑ l : Fin (eRam j),
          algebraMap k R0 (cBasek i j l) * (εk j * πk j ^ l.1))) = Φ sSum := by
      dsimp only [sSum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow]
      have hΦc := (hΦ_A ⟨cBase i j l, hcBase_in i j l⟩).choose_spec
      change ((algebraMap k R0 (cBasek i j l) : R0) : F_k) *
          ((εk j : F_k) * (πk j : F_k) ^ l.1) = _
      rw [hε_val j, hπ_val j, hΦc]; rfl
    rw [hsum_eq, ← map_mul Φ, ← map_add Φ]
    congr 1; apply Subtype.ext
    have hsSum_val : (sSum : F) = ∑ j : Fin t, ∑ l : Fin (eRam j),
        algebraMap Ω F (cBase i j l) * ((ε j : F) * (π j : F) ^ l.1) := by
      change S_A.subtype sSum = _
      dsimp only [sSum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, map_mul, map_pow]; rfl
    change (e i : F) = (sSum : F) + (x - algebraMap Ω F a₀.1) * (qBase i : F)
    rw [hsSum_val]
    have h := congrArg R.val (hspan i)
    rw [map_add, map_sum, map_mul] at h
    have hRsum : ∑ j : Fin t, R.val (∑ l : Fin (eRam j),
        algebraMap Ω R (cBase i j l) * (ε j * π j ^ l.1)) =
        ∑ j : Fin t, ∑ l : Fin (eRam j),
          algebraMap Ω F (cBase i j l) * ((ε j : F) * (π j : F) ^ l.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, map_mul, map_pow]; rfl
    rw [hRsum] at h
    change (e i : F) = (∑ j : Fin t, ∑ l : Fin (eRam j),
        algebraMap Ω F (cBase i j l) * ((ε j : F) * (π j : F) ^ l.1)) +
      ((algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C a₀.1) : R) : F) *
        (qBase i : F) at h
    rw [hxa_R] at h; exact h

/-- Private helper: transport a `Polynomial k`-basis and unramifiedness criterion across an
equality of `k`-subalgebras `R0 = R_k`. -/
private theorem transfer_unramified_of_subalgebra_eq {k F_k : Type u} [Field k] [Field F_k]
    [Algebra k F_k] {x_k : F_k} {R0 R_k : Subalgebra k F_k} (hR0_eq_Rk : R0 = R_k)
    [Algebra (Polynomial k) R0] (hXR0 : ∀ (p : Polynomial k) (r : R0),
      ((p • r : R0) : F_k) = Polynomial.aeval x_k p * (r : F_k))
    [Algebra (Polynomial k) R_k] (hXRk : ∀ (p : Polynomial k) (r : R_k),
      ((p • r : R_k) : F_k) = Polynomial.aeval x_k p * (r : F_k))
    {m : ℕ} (eR0 : Module.Basis (Fin m) (Polynomial k) R0)
    (P_disc : Polynomial k)
    (hunram_R0 : ∀ (α : k) (𝔪 : Ideal R0) (_ : 𝔪.IsMaximal),
      algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C α) ∈ 𝔪 →
      P_disc.eval α ≠ 0 →
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
        Ideal.span (Set.singleton (algebraMap R0 (Localization.AtPrime 𝔪)
          (algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C α))))) :
    ∃ (e_k : Module.Basis (Fin m) (Polynomial k) R_k),
      (∀ i : Fin m, (e_k i : F_k) = (eR0 i : F_k)) ∧
      (∀ (α : k) (𝔪 : Ideal R_k) (_ : 𝔪.IsMaximal),
        algebraMap (Polynomial k) R_k ((Polynomial.X : Polynomial k) - Polynomial.C α) ∈ 𝔪 →
        P_disc.eval α ≠ 0 →
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
          Ideal.span (Set.singleton (algebraMap R_k (Localization.AtPrime 𝔪)
            (algebraMap (Polynomial k) R_k
              ((Polynomial.X : Polynomial k) - Polynomial.C α))))) := by
  let e_alg : R0 ≃ₐ[Polynomial k] R_k :=
    { toFun := fun r ↦ ⟨r.1, hR0_eq_Rk ▸ r.2⟩
      invFun := fun r ↦ ⟨r.1, hR0_eq_Rk.symm ▸ r.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun p ↦ Subtype.ext (by
        have h1 := hXR0 p 1
        have h2 := hXRk p 1
        rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1 h2
        exact h1.trans h2.symm) }
  let e_k : Module.Basis (Fin m) (Polynomial k) R_k := eR0.map e_alg.toLinearEquiv
  refine ⟨e_k, fun i ↦ rfl, ?_⟩
  intro α 𝔪 h𝔪 hXα hDα
  let 𝔪0 : Ideal R0 := 𝔪.comap e_alg.toRingHom
  have h𝔪0_max : 𝔪0.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective e_alg.toRingHom e_alg.surjective
  have hXα0 : algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C α) ∈ 𝔪0 := by
    change e_alg (algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C α)) ∈ 𝔪
    rwa [e_alg.commutes]
  have hunram0 := hunram_R0 α 𝔪0 h𝔪0_max hXα0 hDα
  have hM : Submonoid.map e_alg.toRingEquiv.toMonoidHom 𝔪0.primeCompl = 𝔪.primeCompl := by
    ext r
    rw [Submonoid.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hr
      refine ⟨e_alg.symm r, ?_, e_alg.apply_symm_apply r⟩
      change e_alg (e_alg.symm r) ∉ 𝔪
      simpa using hr
  let locEquiv : Localization.AtPrime 𝔪0 ≃+* Localization.AtPrime 𝔪 :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime 𝔪0) (Localization.AtPrime 𝔪)
      e_alg.toRingEquiv hM
  have hloc_map : ∀ r : R0,
      locEquiv (algebraMap R0 (Localization.AtPrime 𝔪0) r) =
        algebraMap R_k (Localization.AtPrime 𝔪) (e_alg r) := fun r ↦
    IsLocalization.ringEquivOfRingEquiv_eq hM r
  have hmax_eq : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪0)).map locEquiv.toRingHom := by
    ext z
    rw [Ideal.mem_map_iff_of_surjective locEquiv.toRingHom locEquiv.surjective]
    constructor
    · intro hz
      refine ⟨locEquiv.symm z, ?_, locEquiv.apply_symm_apply z⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
      intro hu
      exact hz (by simpa using hu.map locEquiv.toRingHom)
    · rintro ⟨w, hw, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hw ⊢
      intro hu
      exact hw (by simpa using hu.map locEquiv.symm.toRingHom)
  rw [hmax_eq, hunram0, Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = algebraMap R0 (Localization.AtPrime 𝔪0)
        (algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C α)) := hx
    rw [hx']
    change locEquiv _ ∈ _
    rw [hloc_map, e_alg.commutes]
    rfl
  · intro hz
    have hz' : z = algebraMap R_k (Localization.AtPrime 𝔪)
        (algebraMap (Polynomial k) R_k (Polynomial.X - Polynomial.C α)) := hz
    refine ⟨algebraMap R0 (Localization.AtPrime 𝔪0)
      (algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C α)), rfl, ?_⟩
    change locEquiv _ = z
    rw [hloc_map, e_alg.commutes, hz']

/-- **Dedekind affine chart specialization**: given a separable affine holomorphy ring
`R = holomorphyRing {P | x ∈ 𝒪_P}` of `F / Ω` with `Polynomial Ω`-basis `e` of size `m` and
nonzero trace discriminant, extracts a finite certificate set `S_chart ⊆ Ω` and factored
discriminant `(c₀, s, a, d)` such that:
1. `R` satisfies the `DedekindCert` unramifiedness criterion away from the roots of the
   discriminant; and
2. under any specialization `(σ, Φ)` compatible with `S_chart` and sending `e` to a spanning set
   of `F_k / k(x_k)`, `R_k = holomorphyRing {Q | x_k ∈ 𝒪_Q}` admits a `Polynomial k`-basis `e_k`
   matching `Φ ∘ e` and satisfies the `DedekindCert` unramifiedness criterion away from the
   specialized discriminant roots. -/
theorem exists_dedekind_chart_spec_cert {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) {x : F} (hx_tr : Transcendental Ω x)
    {R : Subalgebra Ω F} (hR_eq : R = holomorphyRing {P : Place Ω F | x ∈ P.integers})
    [Algebra (Polynomial Ω) R] [IsScalarTower Ω (Polynomial Ω) R]
    (hXR : ∀ (p : Polynomial Ω) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    {m : ℕ} (e : Module.Basis (Fin m) (Polynomial Ω) R)
    (hD_ne : (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial Ω) R (e i * e j)).det ≠ 0) :
    ∃ (c₀ : Ω) (s : ℕ) (a : Fin s → Ω) (d : Fin s → ℕ) (S_chart : Finset Ω)
      (hc₀_in : c₀ ∈ S_chart) (ha_in : ∀ r : Fin s, a r ∈ S_chart),
      c₀ ≠ 0 ∧ c₀⁻¹ ∈ S_chart ∧
      (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial Ω) R (e i * e j)).det =
        Polynomial.C c₀ * ∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r ∧
      (∀ (α : Ω) (𝔪 : Ideal R) (_ : 𝔪.IsMaximal),
        algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C α) ∈ 𝔪 →
        (Polynomial.C c₀ * ∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r).eval α ≠ 0 →
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
          Ideal.span (Set.singleton (algebraMap R (Localization.AtPrime 𝔪)
            (algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C α))))) ∧
      ∀ {k F_k : Type u} [Field k] [IsAlgClosed k] [Field F_k] [Algebra k F_k]
        (_ : IsFunctionField k F_k) {A : Subring Ω} (hS : ∀ c ∈ S_chart, c ∈ A)
        (σ : A →+* k) {S_A : Subring F} (Φ : S_A →+* F_k)
        (_ : ∀ c : A, ∃ hc : algebraMap Ω F c.1 ∈ S_A,
          Φ ⟨algebraMap Ω F c.1, hc⟩ = algebraMap k F_k (σ c))
        {x_k : F_k} (_ : Transcendental k x_k) (_ : Module.finrank k⟮x_k⟯ F_k = m)
        (hx_mem : x ∈ S_A) (_ : Φ ⟨x, hx_mem⟩ = x_k)
        (he_mem : ∀ i : Fin m, (e i : F) ∈ S_A)
        (_ : Submodule.span k⟮x_k⟯ (Set.range fun i : Fin m ↦ Φ ⟨(e i : F), he_mem i⟩) = ⊤),
        let R_k : Subalgebra k F_k := holomorphyRing {Q : Place k F_k | x_k ∈ Q.integers}
        ∀ [Algebra (Polynomial k) R_k] [IsScalarTower k (Polynomial k) R_k]
          (_ : ∀ (p : Polynomial k) (r : R_k),
            ((p • r : R_k) : F_k) = Polynomial.aeval x_k p * (r : F_k)),
          ∃ (e_k : Module.Basis (Fin m) (Polynomial k) R_k),
            (∀ i : Fin m, (e_k i : F_k) = Φ ⟨(e i : F), he_mem i⟩) ∧
            (∀ (α : k) (𝔪 : Ideal R_k) (_ : 𝔪.IsMaximal),
              algebraMap (Polynomial k) R_k ((Polynomial.X : Polynomial k) - Polynomial.C α) ∈ 𝔪 →
              (Polynomial.C (σ ⟨c₀, hS c₀ hc₀_in⟩) *
                ∏ r : Fin s,
                  ((Polynomial.X : Polynomial k) -
                    Polynomial.C (σ ⟨a r, hS (a r) (ha_in r)⟩)) ^ d r).eval α ≠ 0 →
              IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
                Ideal.span (Set.singleton (algebraMap R_k (Localization.AtPrime 𝔪)
                  (algebraMap (Polynomial k) R_k
                    ((Polynomial.X : Polynomial k) - Polynomial.C α))))) := by
  classical
  have _ : IsDedekindDomain R := by
    rw [hR_eq]; exact Function.const _ (isDedekindDomain_holomorphyRing_setOf_mem hF x) hx_tr
  obtain ⟨c₀, s, a, d, hc₀, hD_eq, hram_ex⟩ := exists_dedekind_ramification_cert e hD_ne
  have hunram_Ω : ∀ (α : Ω) (𝔪 : Ideal R) (_ : 𝔪.IsMaximal),
      algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C α) ∈ 𝔪 →
      (Polynomial.C c₀ * ∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r).eval α ≠ 0 →
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) =
        Ideal.span (Set.singleton (algebraMap R (Localization.AtPrime 𝔪)
          (algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C α)))) :=
    (isDedekindDomain_of_discriminant_and_ramified_certs e c₀ hc₀ a d hD_eq fun r ↦ by
      obtain ⟨t, eRam, ε, π, sEl, wEl, zEl, qEl, uEl, cBase, qBase,
        heRam, huEl, h1, h2, h3, h4, h5, hspan⟩ := hram_ex r
      exact ⟨t, eRam, ε, π, sEl, wEl, zEl, qEl, uEl, heRam, huEl, h1, h2, h3, h4, h5,
        ramification_span_of_basis_span e (a r) eRam ε π cBase qBase hspan⟩).2
  choose t eRam ε π sEl wEl zEl qEl uEl cBase qBase heRam huEl hsum1 horth hpow hsplit hunit
    hspan using hram_ex
  choose q_sum1 hq_sum1 using hsum1
  choose q_orth hq_orth using fun r j₁ j₂ hne ↦ horth r j₁ j₂ hne
  choose q_pow hq_pow using hpow
  let coordsOf : R → Finset Ω := fun y ↦
    Finset.univ.biUnion fun i : Fin m ↦
      (e.repr y i).support.image (e.repr y i).coeff
  let S_struct : Finset Ω :=
    coordsOf (1 : R) ∪
    (Finset.univ.biUnion fun i : Fin m ↦ Finset.univ.biUnion fun j : Fin m ↦ coordsOf (e i * e j))
  let S_disc : Finset Ω := {c₀, c₀⁻¹} ∪ Finset.univ.image a
  let S_ram : Finset Ω :=
    Finset.univ.biUnion fun r : Fin s ↦
      coordsOf (q_sum1 r) ∪
      (Finset.univ.biUnion fun j : Fin (t r) ↦
        coordsOf (ε r j) ∪ coordsOf (π r j) ∪ coordsOf (sEl r j) ∪
        coordsOf (wEl r j) ∪ coordsOf (zEl r j) ∪ coordsOf (qEl r j) ∪
        coordsOf (q_pow r j) ∪ {uEl r j, (uEl r j)⁻¹}) ∪
      (Finset.univ.biUnion fun j₁ : Fin (t r) ↦ Finset.univ.biUnion fun j₂ : Fin (t r) ↦
        if hne : j₁ ≠ j₂ then coordsOf (q_orth r j₁ j₂ hne) else ∅) ∪
      (Finset.univ.biUnion fun i : Fin m ↦
        coordsOf (qBase r i) ∪
        (Finset.univ.biUnion fun j : Fin (t r) ↦
          Finset.univ.image fun l : Fin (eRam r j) ↦ cBase r i j l))
  let S_chart : Finset Ω := S_struct ∪ S_disc ∪ S_ram
  have hc₀_in : c₀ ∈ S_chart :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
  have hc₀inv_in : c₀⁻¹ ∈ S_chart :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
  have ha_in : ∀ r : Fin s, a r ∈ S_chart := fun r ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  refine ⟨c₀, s, a, d, S_chart, hc₀_in, ha_in, hc₀, hc₀inv_in, hD_eq, hunram_Ω, ?_⟩
  intro k F_k _ _ _ _ hFk A hS σ S_A Φ hΦ_A x_k hxk_tr hxk_fr hx_mem hΦx he_mem he_span_k
    R_k algPolyRk towerRk hXRk
  let ekVal : Fin m → F_k := fun i ↦ Φ ⟨(e i : F), he_mem i⟩
  have hlift_poly : ∀ (p : Polynomial Ω),
      (∀ n ∈ p.support, p.coeff n ∈ A) →
      ∃ pA : Polynomial A, pA.map A.subtype = p := fun p hp ↦
    exists_poly_lift_subring A p fun n ↦ by
      by_cases hn : n ∈ p.support
      · exact hp n hn
      · rw [Polynomial.notMem_support_iff.mp hn]; exact A.zero_mem
  have hspec_R : ∀ (y : R), (∀ c ∈ coordsOf y, c ∈ A) →
      ∃ (hy_mem : (y : F) ∈ S_A) (c : Fin m → Polynomial k),
        Φ ⟨(y : F), hy_mem⟩ = ∑ i : Fin m, Polynomial.aeval x_k (c i) * ekVal i ∧
        ∀ i : Fin m, ∃ pA : Polynomial A, pA.map A.subtype = e.repr y i ∧ pA.map σ = c i := by
    intro y hy
    choose pA hpA using fun i : Fin m ↦
      hlift_poly (e.repr y i) fun n hn ↦ hy _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hn⟩)
    choose haev hΦaev using fun i : Fin m ↦ specRingHom_aeval_mem Φ hΦ_A hx_mem hΦx (pA i)
    have hy_exp : (y : F) = ∑ i : Fin m, Polynomial.aeval x ((pA i).map A.subtype) * (e i : F) := by
      have h1 := congrArg R.val (e.sum_repr y).symm
      rw [map_sum] at h1
      change R.val y = _
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (((e.repr y i) • e i : R) : F) = _
      rw [hXR, hpA i]
    have hy_mem : (y : F) ∈ S_A := by
      rw [hy_exp]
      exact S_A.sum_mem fun i _ ↦ S_A.mul_mem (haev i) (he_mem i)
    refine ⟨hy_mem, fun i ↦ (pA i).map σ, ?_, fun i ↦ ⟨pA i, hpA i, rfl⟩⟩
    have hsub : (⟨(y : F), hy_mem⟩ : S_A) =
        ∑ i : Fin m, ⟨Polynomial.aeval x ((pA i).map A.subtype), haev i⟩ *
          ⟨(e i : F), he_mem i⟩ := by
      apply Subtype.ext
      change (y : F) = S_A.subtype _
      rw [map_sum]
      exact hy_exp
    rw [hsub, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hΦaev i]
  have h1_coords : ∀ c ∈ coordsOf (1 : R), c ∈ A := fun c hc ↦
    hS c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc)))
  have hmul_coords : ∀ i j : Fin m, ∀ c ∈ coordsOf (e i * e j), c ∈ A := fun i j c hc ↦
    hS c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hc⟩⟩))))
  obtain ⟨h1_mem, c1_k, hc1_eq, _⟩ := hspec_R (1 : R) h1_coords
  choose hmul_mem M_k hMk_eq hMk_lift using fun i j : Fin m ↦ hspec_R (e i * e j) (hmul_coords i j)
  have h1_in : (1 : F_k) = ∑ i : Fin m, Polynomial.aeval x_k (c1_k i) * ekVal i := by
    have h1 : (⟨((1 : R) : F), h1_mem⟩ : S_A) = 1 := Subtype.ext rfl
    rw [← map_one Φ, ← h1]; exact hc1_eq
  have hmul_in : ∀ i j : Fin m,
      ekVal i * ekVal j = ∑ l : Fin m, Polynomial.aeval x_k (M_k i j l) * ekVal l := fun i j ↦ by
    have hsub : (⟨((e i * e j : R) : F), hmul_mem i j⟩ : S_A) =
        ⟨(e i : F), he_mem i⟩ * ⟨(e j : F), he_mem j⟩ := Subtype.ext rfl
    rw [← hMk_eq i j, hsub, map_mul]
  let R0 : Subalgebra k F_k :=
    { carrier := {z : F_k | ∃ c : Fin m → Polynomial k,
        z = ∑ i : Fin m, Polynomial.aeval x_k (c i) * ekVal i}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨c1_k, h1_in⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.add_apply, map_add, add_mul]
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨fun l ↦ ∑ i : Fin m, ∑ j : Fin m, c₁ i * c₂ j * M_k i j l, ?_⟩
        calc (∑ i : Fin m, Polynomial.aeval x_k (c₁ i) * ekVal i) *
              (∑ j : Fin m, Polynomial.aeval x_k (c₂ j) * ekVal j)
            = ∑ i : Fin m, ∑ j : Fin m,
                Polynomial.aeval x_k (c₁ i) * Polynomial.aeval x_k (c₂ j) *
                  (ekVal i * ekVal j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
                Polynomial.aeval x_k (c₁ i * c₂ j * M_k i j l) * ekVal l := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hmul_in i j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [map_mul]; ring
          _ = ∑ l : Fin m, Polynomial.aeval x_k
                (∑ i : Fin m, ∑ j : Fin m, c₁ i * c₂ j * M_k i j l) * ekVal l := by
              rw [Finset.sum_comm]
              trans ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
                  Polynomial.aeval x_k (c₁ i * c₂ j * M_k i j l) * ekVal l
              · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [map_sum, Finset.sum_mul, Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_sum, Finset.sum_mul]
      algebraMap_mem' := fun a ↦ ⟨fun i ↦ Polynomial.C a * c1_k i, by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one]
        conv_lhs => rw [← mul_one (algebraMap k F_k a), h1_in]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, mul_assoc]⟩ }
  have hx_in_R0 : x_k ∈ R0 := ⟨fun i ↦ Polynomial.X * c1_k i, by
    conv_lhs => rw [← mul_one x_k, h1_in]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_X, mul_assoc]⟩
  let _ : Algebra (Polynomial k) R0 :=
    (Polynomial.aeval (⟨x_k, hx_in_R0⟩ : R0)).toRingHom.toAlgebra
  have hXR0 : ∀ (p : Polynomial k) (r : R0),
      ((p • r : R0) : F_k) = Polynomial.aeval x_k p * (r : F_k) := by
    intro p r
    change ((Polynomial.aeval (⟨x_k, hx_in_R0⟩ : R0) p * r : R0) : F_k) = _
    rw [Subalgebra.coe_mul]
    congr 1
    exact (Polynomial.aeval_algHom_apply R0.val ⟨x_k, hx_in_R0⟩ p).symm
  have _ : IsScalarTower k (Polynomial k) R0 :=
    IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext (by
      change algebraMap k F_k a =
        ((Polynomial.aeval (⟨x_k, hx_in_R0⟩ : R0) (Polynomial.C a) : R0) : F_k)
      rw [Polynomial.aeval_C]; rfl)
  have hek_li_kx : LinearIndependent k⟮x_k⟯ ekVal := by
    have _ : FiniteDimensional k⟮x_k⟯ F_k := hFk.finiteDimensional_adjoin hxk_tr
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq he_span_k.symm)
      (by rw [Fintype.card_fin, hxk_fr])
  let ekR0 : Fin m → R0 := fun i ↦ ⟨ekVal i, ⟨fun j ↦ if j = i then 1 else 0, by simp⟩⟩
  have hekR0_li : LinearIndependent (Polynomial k) ekR0 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlin : ∑ i : Fin m,
        (⟨Polynomial.aeval x_k (c i), aeval_mem_adjoin_simple x_k (c i)⟩ : k⟮x_k⟯) • ekVal i =
        0 := by
      have hval := congrArg R0.val hc
      rw [map_sum, map_zero] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = ((c i • ekR0 i : R0) : F_k)
      rw [hXR0]; rfl
    have hall := Fintype.linearIndependent_iff.mp hek_li_kx _ hlin
    intro i
    have hi0 : Polynomial.aeval x_k (c i) = 0 := congrArg Subtype.val (hall i)
    by_contra hne
    exact hxk_tr ⟨c i, hne, hi0⟩
  have hekR0_span : ⊤ ≤ Submodule.span (Polynomial k) (Set.range ekR0) := by
    rintro ⟨z, c, rfl⟩ _
    have hzeq : (⟨∑ i : Fin m, Polynomial.aeval x_k (c i) * ekVal i, ⟨c, rfl⟩⟩ : R0) =
        ∑ i : Fin m, c i • ekR0 i := by
      apply Subtype.ext
      change ∑ i : Fin m, Polynomial.aeval x_k (c i) * ekVal i = R0.val _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = ((c i • ekR0 i : R0) : F_k)
      rw [hXR0]
    rw [hzeq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let eR0 : Module.Basis (Fin m) (Polynomial k) R0 := Module.Basis.mk hekR0_li hekR0_span
  have heR0_val : ∀ i : Fin m, (eR0 i : F_k) = ekVal i := fun i ↦ by simp [eR0, ekR0]
  have htrace_R : ∀ i j : Fin m,
      Algebra.trace (Polynomial Ω) R (e i * e j) =
        ∑ l : Fin m, ∑ p : Fin m, e.repr (e i * e j) p * e.repr (e p * e l) l := by
    intro i j
    rw [Algebra.trace_eq_matrix_trace e, Matrix.trace]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
    conv_lhs => rw [← e.sum_repr (e i * e j)]
    rw [Finset.sum_mul]
    change (Finsupp.applyAddHom l) (e.repr _) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_assoc, LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
      smul_eq_mul]
  have htrace_R0 : ∀ i j : Fin m,
      Algebra.trace (Polynomial k) R0 (eR0 i * eR0 j) =
        ∑ l : Fin m, ∑ p : Fin m, M_k i j p * M_k p l l := by
    intro i j
    have hrepr_mul : ∀ a b c : Fin m, eR0.repr (eR0 a * eR0 b) c = M_k a b c := by
      intro a b c
      have h1 : eR0 a * eR0 b = ∑ l : Fin m, M_k a b l • eR0 l := by
        apply Subtype.ext
        change (eR0 a : F_k) * (eR0 b : F_k) = R0.val _
        rw [map_sum, heR0_val, heR0_val, hmul_in a b]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        change _ = ((M_k a b l • eR0 l : R0) : F_k)
        rw [hXR0, heR0_val]
      rw [h1]
      change (Finsupp.applyAddHom c) (eR0.repr _) = _
      rw [map_sum, map_sum]
      simp [Finsupp.single_apply]
    rw [Algebra.trace_eq_matrix_trace eR0, Matrix.trace]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
    conv_lhs => rw [← eR0.sum_repr (eR0 i * eR0 j)]
    rw [Finset.sum_mul]
    change (Finsupp.applyAddHom l) (eR0.repr _) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_assoc, LinearEquiv.map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
      smul_eq_mul, hrepr_mul i j p, hrepr_mul p l l]
  choose MA hMA_Ω hMA_k using fun i j p ↦ hMk_lift i j p
  let TrA : Matrix (Fin m) (Fin m) (Polynomial A) :=
    Matrix.of fun i j ↦ ∑ l : Fin m, ∑ p : Fin m, MA i j p * MA p l l
  have hTr_Ω : (Polynomial.mapRingHom A.subtype).mapMatrix TrA =
      Matrix.of fun i j ↦ Algebra.trace (Polynomial Ω) R (e i * e j) := by
    ext i j
    simp only [TrA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_sum, Polynomial.map_mul, hMA_Ω, htrace_R]
  have hTr_k : (Polynomial.mapRingHom σ).mapMatrix TrA =
      Matrix.of fun i j ↦ Algebra.trace (Polynomial k) R0 (eR0 i * eR0 j) := by
    ext i j
    simp only [TrA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_sum, Polynomial.map_mul, hMA_k, htrace_R0]
  let c₀A : A := ⟨c₀, hS c₀ hc₀_in⟩
  let aA : Fin s → A := fun r ↦ ⟨a r, hS (a r) (ha_in r)⟩
  let DA : Polynomial A :=
    Polynomial.C c₀A * ∏ r : Fin s, (Polynomial.X - Polynomial.C (aA r)) ^ d r
  have hdetA : TrA.det = DA := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    change Polynomial.mapRingHom A.subtype TrA.det = _
    rw [RingHom.map_det, hTr_Ω, hD_eq]
    simp [DA, c₀A, aA, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub]
  have hD_k : (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial k) R0 (eR0 i * eR0 j)).det =
      Polynomial.C (σ c₀A) * ∏ r : Fin s, (Polynomial.X - Polynomial.C (σ (aA r))) ^ d r := by
    rw [← hTr_k, ← RingHom.map_det, hdetA]
    simp [DA, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub]
  have hc₀_k_ne : σ c₀A ≠ 0 := by
    have h1 : σ (c₀A * ⟨c₀⁻¹, hS c₀⁻¹ hc₀inv_in⟩) = 1 := by
      have : c₀A * ⟨c₀⁻¹, hS c₀⁻¹ hc₀inv_in⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hc₀)
      rw [this, map_one]
    rw [map_mul] at h1
    exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hmap_R0 : ∀ (y : R) (_ : ∀ c ∈ coordsOf y, c ∈ A),
      ∃ yk : R0, ∃ hy_mem : (y : F) ∈ S_A, (yk : F_k) = Φ ⟨(y : F), hy_mem⟩ := fun y hy ↦ by
    obtain ⟨hy_mem, c, hc, _⟩ := hspec_R y hy
    exact ⟨⟨Φ ⟨(y : F), hy_mem⟩, ⟨c, hc⟩⟩, hy_mem, rfl⟩
  have hram_R0 : ∀ r : Fin s,
      ∃ (t' : ℕ) (eRam' : Fin t' → ℕ) (ε' π' sEl' wEl' zEl' qEl' : Fin t' → R0) (uEl' : Fin t' → k),
        (∀ j, 1 ≤ eRam' j) ∧
        (∀ j, uEl' j ≠ 0) ∧
        (∃ q : R0, (∑ j, ε' j) - 1 =
          algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ (aA r))) * q) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∃ q : R0, ε' j₁ * ε' j₂ =
          algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ (aA r))) * q) ∧
        (∀ j, ∃ q : R0, π' j ^ eRam' j =
          algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ (aA r))) * q) ∧
        (∀ j, sEl' j * algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ (aA r))) =
          wEl' j * π' j ^ eRam' j) ∧
        (∀ j, sEl' j * ε' j =
          algebraMap k R0 (uEl' j) * ε' j + π' j * zEl' j +
          algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ (aA r))) * qEl' j) ∧
        (∀ y : R0, ∃ (c : ∀ j : Fin t', Fin (eRam' j) → k) (q : R0),
          y = (∑ j : Fin t', ∑ l : Fin (eRam' j),
            algebraMap k R0 (c j l) * (ε' j * π' j ^ l.1)) +
            algebraMap (Polynomial k) R0 (Polynomial.X - Polynomial.C (σ (aA r))) * q) := by
    intro r
    have hr_in : ∀ c, c ∈ (coordsOf (q_sum1 r) ∪
        (Finset.univ.biUnion fun j : Fin (t r) ↦
          coordsOf (ε r j) ∪ coordsOf (π r j) ∪ coordsOf (sEl r j) ∪
          coordsOf (wEl r j) ∪ coordsOf (zEl r j) ∪ coordsOf (qEl r j) ∪
          coordsOf (q_pow r j) ∪ {uEl r j, (uEl r j)⁻¹}) ∪
        (Finset.univ.biUnion fun j₁ : Fin (t r) ↦ Finset.univ.biUnion fun j₂ : Fin (t r) ↦
          if hne : j₁ ≠ j₂ then coordsOf (q_orth r j₁ j₂ hne) else ∅) ∪
        (Finset.univ.biUnion fun i : Fin m ↦
          coordsOf (qBase r i) ∪
          (Finset.univ.biUnion fun j : Fin (t r) ↦
            Finset.univ.image fun l : Fin (eRam r j) ↦ cBase r i j l))) → c ∈ A :=
      fun c hc ↦ hS c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hc⟩))
    have hq_sum1_c : ∀ c ∈ coordsOf (q_sum1 r), c ∈ A := fun c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc)))
    have hε_c : ∀ j, ∀ c ∈ coordsOf (ε r j), c ∈ A := fun j c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hc]⟩))))
    have hπ_c : ∀ j, ∀ c ∈ coordsOf (π r j), c ∈ A := fun j c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hc]⟩))))
    have hsEl_c : ∀ j, ∀ c ∈ coordsOf (sEl r j), c ∈ A := fun j c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hc]⟩))))
    have hwEl_c : ∀ j, ∀ c ∈ coordsOf (wEl r j), c ∈ A := fun j c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hc]⟩))))
    have hzEl_c : ∀ j, ∀ c ∈ coordsOf (zEl r j), c ∈ A := fun j c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hc]⟩))))
    have hqEl_c : ∀ j, ∀ c ∈ coordsOf (qEl r j), c ∈ A := fun j c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hc]⟩))))
    have hqpow_c : ∀ j, ∀ c ∈ coordsOf (q_pow r j), c ∈ A := fun j c hc ↦
      hr_in c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hc]⟩))))
    have huEl_c : ∀ j, uEl r j ∈ A := fun j ↦
      hr_in _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩))))
    have huElinv_c : ∀ j, (uEl r j)⁻¹ ∈ A := fun j ↦
      hr_in _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩))))
    have hqorth_c : ∀ j₁ j₂ (hne : j₁ ≠ j₂), ∀ c ∈ coordsOf (q_orth r j₁ j₂ hne), c ∈ A :=
      fun j₁ j₂ hne c hc ↦ hr_in c (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁,
          Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ j₂, by simp [hne, hc]⟩⟩)))
    have hqBase_c : ∀ i, ∀ c ∈ coordsOf (qBase r i), c ∈ A := fun i c hc ↦
      hr_in c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_union_left _ hc⟩))
    have hcBase_c : ∀ i j l, cBase r i j l ∈ A := fun i j l ↦
      hr_in _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩)⟩))
    obtain ⟨q_sum1_k, hq_sum1_mem, hq_sum1_val⟩ := hmap_R0 (q_sum1 r) hq_sum1_c
    choose εk hε_mem hε_val using fun j ↦ hmap_R0 (ε r j) (hε_c j)
    choose πk hπ_mem hπ_val using fun j ↦ hmap_R0 (π r j) (hπ_c j)
    choose sElk hsEl_mem hsEl_val using fun j ↦ hmap_R0 (sEl r j) (hsEl_c j)
    choose wElk hwEl_mem hwEl_val using fun j ↦ hmap_R0 (wEl r j) (hwEl_c j)
    choose zElk hzEl_mem hzEl_val using fun j ↦ hmap_R0 (zEl r j) (hzEl_c j)
    choose qElk hqEl_mem hqEl_val using fun j ↦ hmap_R0 (qEl r j) (hqEl_c j)
    choose qpowk hqpow_mem hqpow_val using fun j ↦ hmap_R0 (q_pow r j) (hqpow_c j)
    choose qorthk hqorth_mem hqorth_val using fun j₁ j₂ hne ↦
      hmap_R0 (q_orth r j₁ j₂ hne) (hqorth_c j₁ j₂ hne)
    choose qBasek hqBase_mem hqBase_val using fun i ↦ hmap_R0 (qBase r i) (hqBase_c i)
    exact transfer_ramification_at_root σ Φ hΦ_A hx_mem hΦx hXR hXR0 e eR0 he_mem heR0_val
      (aA r) (eRam r) (heRam r) (ε r) (π r) (sEl r) (wEl r) (zEl r) (qEl r) (uEl r) (huEl r)
      (q_sum1 r) (hq_sum1 r) (q_orth r) (hq_orth r) (q_pow r) (hq_pow r)
      (hsplit r) (hunit r) (cBase r) (qBase r) (hspan r) huEl_c huElinv_c hcBase_c
      q_sum1_k hq_sum1_mem hq_sum1_val εk πk sElk wElk zElk qElk qpowk
      hε_mem hε_val hπ_mem hπ_val hsEl_mem hsEl_val hwEl_mem hwEl_val
      hzEl_mem hzEl_val hqEl_mem hqEl_val hqpow_mem hqpow_val
      qorthk hqorth_mem hqorth_val qBasek hqBase_mem hqBase_val
  obtain ⟨hDed_R0, hunram_R0⟩ :=
    isDedekindDomain_of_discriminant_and_ramified_certs eR0 (σ c₀A) hc₀_k_ne
      (fun r ↦ σ (aA r)) d hD_k hram_R0
  have hR0_eq_Rk : R0 = R_k :=
    dedekind_subalgebra_eq_holomorphyRing hFk hxk_tr R0 hx_in_R0 hXR0 eR0 hDed_R0
      (by simpa only [heR0_val] using he_span_k)
  obtain ⟨e_k, hek_eq, hunram_k⟩ :=
    transfer_unramified_of_subalgebra_eq hR0_eq_Rk hXR0 hXRk eR0
      (Polynomial.C (σ c₀A) *
        ∏ r : Fin s, ((Polynomial.X : Polynomial k) - Polynomial.C (σ (aA r))) ^ d r)
      hunram_R0
  exact ⟨e_k, fun i ↦ (hek_eq i).trans (heR0_val i), hunram_k⟩

end DedekindChartSpec

end AlgebraicGeometry
