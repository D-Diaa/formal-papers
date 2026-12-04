module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Filtration
public import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

/-!
# Affine Blowup Charts of Two-Dimensional Regular Local Rings

This module develops the commutative algebra of affine quadratic blowup charts `R[v/u]` of a
two-dimensional regular local `ℂ`-algebra `R` with regular parameters `(u, v)` and residue field
`ℂ`:
- `blowup_quotient_algHom`: the surjective `ℂ`-algebra homomorphism `ψ : R[v/u] →ₐ[ℂ] ℂ[X]` with
  kernel `(u)`, Noetherianity of `R[v/u]`, and maximality of `𝔪₁ = (u, v/u)`;
- `blowup_localization_regular`: regularity and dimension 2 of `R[v/u]_{𝔪₁}` with residue field `ℂ`;
- `exists_strict_transform_in_blowup` and `blowup_localization_fractionRing`: strict transforms and
  fraction-ring compatibility for localizations of `R[v/u]`.
-/

public section

open Polynomial

namespace AlgebraicGeometry.K3Projective

noncomputable section

/-! ### Quadratic Blowup Algebra -/

section BlowupAlgebra

/-- Over a Noetherian local `ℂ`-algebra `R` with residue field `ℂ`, any finitely generated
`R`-module annihilated by a power of the maximal ideal is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_of_pow_maximalIdeal_smul_eq_bot
    {R M : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M] [Module.Finite R M]
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap ℂ R)))
    {N : ℕ} (hpow : (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R M) = ⊥) :
    FiniteDimensional ℂ M := by
  induction N generalizing M with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hpow
    have hsub : Subsingleton M := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : (1 : R) • x ∈ (⊥ : Submodule R M) := hpow ▸ Submodule.smul_mem_smul
        (show (1 : R) ∈ (⊤ : Ideal R) from trivial) (show x ∈ (⊤ : Submodule R M) from trivial)
      have hy : (1 : R) • y ∈ (⊥ : Submodule R M) := hpow ▸ Submodule.smul_mem_smul
        (show (1 : R) ∈ (⊤ : Ideal R) from trivial) (show y ∈ (⊤ : Submodule R M) from trivial)
      rw [one_smul, Submodule.mem_bot] at hx hy
      exact hx.trans hy.symm
    infer_instance
  | succ n ih =>
    let N₁ : Submodule R M := IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)
    have hN₁_fg : N₁.FG := IsNoetherian.noetherian N₁
    have _ : Module.Finite R N₁ := Module.Finite.iff_fg.mpr hN₁_fg
    have hN₁_pow : (IsLocalRing.maximalIdeal R ^ n) • (⊤ : Submodule R N₁) = ⊥ := by
      rw [eq_bot_iff]
      refine Submodule.smul_le.mpr fun r hr y _ ↦ ?_
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hmem : r • (y : M) ∈ (IsLocalRing.maximalIdeal R ^ (n + 1)) • (⊤ : Submodule R M) := by
        rw [pow_succ, mul_smul]
        exact Submodule.smul_mem_smul hr y.2
      rw [hpow, Submodule.mem_bot] at hmem
      exact hmem
    have _ : FiniteDimensional ℂ N₁ := ih hN₁_pow
    let Q := M ⧸ N₁
    have hQ_fin : Module.Finite R Q := inferInstance
    obtain ⟨s, hs⟩ := Module.finite_def.mp hQ_fin
    have _ : FiniteDimensional ℂ Q := by
      refine Module.finite_def.mpr ⟨s, eq_top_iff.mpr fun q _ ↦ ?_⟩
      have hqR : q ∈ Submodule.span R (s : Set Q) := hs.symm ▸ trivial
      refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx)
        (Submodule.zero_mem _) (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ ?_) hqR
      obtain ⟨c, hc⟩ := hres (IsLocalRing.residue R r)
      have hsub : r - algebraMap ℂ R c ∈ IsLocalRing.maximalIdeal R := by
        rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, sub_eq_zero]
        exact hc.symm
      have hkill : (r - algebraMap ℂ R c) • x = 0 := by
        induction x using Submodule.Quotient.induction_on with
        | H m =>
          change Submodule.Quotient.mk ((r - algebraMap ℂ R c) • m) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul hsub trivial
      have hreq : r • x = c • x := by
        have h1 : (r - algebraMap ℂ R c) • x = r • x - c • x := by
          rw [sub_smul, algebraMap_smul]
        exact sub_eq_zero.mp (h1.symm.trans hkill)
      rw [hreq]
      exact Submodule.smul_mem _ c hx
    let N₁C : Submodule ℂ M := N₁.restrictScalars ℂ
    have _ : FiniteDimensional ℂ N₁C := ‹FiniteDimensional ℂ N₁›
    let fQ : (M ⧸ N₁C) →ₗ[ℂ] Q :=
      Submodule.liftQ N₁C ((N₁.mkQ).restrictScalars ℂ) fun x hx ↦
        (Submodule.Quotient.mk_eq_zero N₁).mpr hx
    have hfQ_bij : Function.Bijective fQ := by
      refine ⟨fun a b hab ↦ ?_, fun q ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N₁C a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N₁C b
        have hxy : Submodule.Quotient.mk (p := N₁) (x - y) = 0 := by
          rw [Submodule.Quotient.mk_sub, sub_eq_zero]
          exact hab
        exact (Submodule.Quotient.eq N₁C).mpr ((Submodule.Quotient.mk_eq_zero N₁).mp hxy)
      · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N₁ q
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    let eQ : (M ⧸ N₁C) ≃ₗ[ℂ] Q := LinearEquiv.ofBijective fQ hfQ_bij
    have _ : FiniteDimensional ℂ (M ⧸ N₁C) := Module.Finite.equiv eQ.symm
    exact Module.Finite.of_submodule_quotient N₁C

/-- In a two-dimensional regular local ring `R` with regular parameters `(u, v)`, `u` is prime
and does not divide `v`. -/
theorem prime_and_not_dvd_of_span_pair_eq_maximalIdeal
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R) :
    Prime u ∧ ¬ u ∣ v ∧ u ≠ 0 := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have hprin : ¬ (IsLocalRing.maximalIdeal R).IsPrincipal := by
    intro h
    obtain ⟨t, ht⟩ := h.principal
    have hle : (IsLocalRing.maximalIdeal R).spanFinrank ≤ 1 := by
      rw [ht]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite {t})).trans (by simp)
    have hdim1 : ringKrullDim R ≤ 1 :=
      (ringKrullDim_le_spanFinrank_maximalIdeal R).trans (by exact_mod_cast hle)
    rw [hdim] at hdim1
    exact absurd hdim1 (by decide)
  have hum : u ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
  have hvm : v ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
  have hvnot : v ∉ Ideal.span {u} := by
    intro hvu
    apply hprin
    refine ⟨⟨u, ?_⟩⟩
    rw [← huv]
    refine le_antisymm ?_ (Ideal.span_mono (by simp))
    rw [Ideal.span_le]
    rintro y (hy | hy)
    · rw [hy]; exact Ideal.mem_span_singleton_self u
    · rw [hy]; exact hvu
  have hu2 : u ∉ IsLocalRing.maximalIdeal R ^ 2 := by
    intro hu2'
    have hsp : IsLocalRing.maximalIdeal R ≤
        Ideal.span {v} ⊔ IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal R := by
      rw [smul_eq_mul, ← pow_two, ← huv, Ideal.span_le]
      rintro y (hy | hy)
      · rw [hy]; exact Submodule.mem_sup_right (huv ▸ hu2')
      · rw [hy]; exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self v)
    have hnak : IsLocalRing.maximalIdeal R = Ideal.span {v} := by
      refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hvm)
      exact Submodule.le_of_le_smul_of_le_jacobson
        ((IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing)
        (le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm) hsp
    exact hprin ⟨⟨v, hnak⟩⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu2 (Ideal.zero_mem _)
  have hup : (Ideal.span {u}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hum hu2
  have huprime : Prime u := (Ideal.span_singleton_prime hu0).mp hup
  have hndiv : ¬ u ∣ v := fun hd ↦ hvnot (Ideal.mem_span_singleton.mpr hd)
  exact ⟨huprime, hndiv, hu0⟩

/-- In a local ring with maximal ideal `(u, v)`, `𝔪^(n+1) = (u) * 𝔪^n + (v^(n+1))`. -/
private lemma maximalIdeal_pow_succ_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R) (n : ℕ) :
    IsLocalRing.maximalIdeal R ^ (n + 1) =
      Ideal.span {u} * IsLocalRing.maximalIdeal R ^ n + Ideal.span {v ^ (n + 1)} := by
  have hm_split : IsLocalRing.maximalIdeal R = Ideal.span {u} + Ideal.span {v} := by
    rw [← huv, Ideal.span_insert, Submodule.add_eq_sup]
  induction n with
  | zero =>
    rw [pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top, pow_one, hm_split]
  | succ k ih =>
    have hstep : IsLocalRing.maximalIdeal R ^ (k + 2) =
        (Ideal.span {u} + Ideal.span {v}) *
          (Ideal.span {u} * IsLocalRing.maximalIdeal R ^ k + Ideal.span {v ^ (k + 1)}) := by
      rw [pow_succ', ih]
      exact congrArg (· * _) hm_split
    rw [hstep, add_mul, mul_add, mul_add]
    have hvv : Ideal.span {v} * Ideal.span {v ^ (k + 1)} = Ideal.span {v ^ (k + 2)} := by
      rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ']
    have hvu : Ideal.span {v} * (Ideal.span {u} * IsLocalRing.maximalIdeal R ^ k) =
        Ideal.span {u} * (Ideal.span {v} * IsLocalRing.maximalIdeal R ^ k) := by
      rw [← mul_assoc, mul_comm (Ideal.span {v}), mul_assoc]
    have h2 : Ideal.span {u} * IsLocalRing.maximalIdeal R ^ k +
        Ideal.span {v} * IsLocalRing.maximalIdeal R ^ k + Ideal.span {v ^ (k + 1)} =
        IsLocalRing.maximalIdeal R ^ (k + 1) := by
      rw [← add_mul, ← hm_split, ← pow_succ']
      refine sup_eq_left.mpr ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have hvm : v ∈ IsLocalRing.maximalIdeal R := by
        rw [← huv]; exact Ideal.subset_span (by simp)
      exact Ideal.pow_mem_pow hvm (k + 1)
    calc Ideal.span {u} * (Ideal.span {u} * IsLocalRing.maximalIdeal R ^ k) +
          Ideal.span {u} * Ideal.span {v ^ (k + 1)} +
          (Ideal.span {v} * (Ideal.span {u} * IsLocalRing.maximalIdeal R ^ k) +
            Ideal.span {v} * Ideal.span {v ^ (k + 1)})
        = Ideal.span {u} * (Ideal.span {u} * IsLocalRing.maximalIdeal R ^ k +
            Ideal.span {v} * IsLocalRing.maximalIdeal R ^ k + Ideal.span {v ^ (k + 1)}) +
          Ideal.span {v ^ (k + 2)} := by
            rw [hvv, hvu, mul_add, mul_add]
            ac_rfl
      _ = Ideal.span {u} * IsLocalRing.maximalIdeal R ^ (k + 1) + Ideal.span {v ^ (k + 2)} := by
            rw [h2]

/-- If `u * x ∈ 𝔪^(n+1)` for a regular parameter `u`, then `x ∈ 𝔪^n`. -/
private lemma mem_pow_maximalIdeal_of_mul_param_mem
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {n : ℕ} {x : R} (hx : u * x ∈ IsLocalRing.maximalIdeal R ^ (n + 1)) :
    x ∈ IsLocalRing.maximalIdeal R ^ n := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨huprime, hndiv, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  rw [maximalIdeal_pow_succ_eq huv n] at hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  have ha' : a ∈ Ideal.span {u} • (IsLocalRing.maximalIdeal R ^ n) := ha
  have hu_dvd_a : ∃ y ∈ IsLocalRing.maximalIdeal R ^ n, a = u * y := by
    refine Submodule.smul_induction_on ha' (fun r hr m hm ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ ?_)
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨q * m, Ideal.mul_mem_left _ q hm, by simp [smul_eq_mul, mul_assoc]⟩
    · obtain ⟨y₁, hy₁, rfl⟩ := h₁
      obtain ⟨y₂, hy₂, rfl⟩ := h₂
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, (mul_add u y₁ y₂).symm⟩
  obtain ⟨y, hy, rfl⟩ := hu_dvd_a
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hmul : u * (x - y) = v ^ (n + 1) * c := by
    rw [mul_sub, ← hab]
    ring
  have hdvd : u ∣ v ^ (n + 1) * c := ⟨x - y, hmul.symm⟩
  have hndiv_pow : ¬ u ∣ v ^ (n + 1) := fun h ↦ hndiv (huprime.dvd_of_dvd_pow h)
  have hdvd_c : u ∣ c := (huprime.dvd_or_dvd hdvd).resolve_left hndiv_pow
  obtain ⟨d, rfl⟩ := hdvd_c
  have hxy : x - y = v ^ (n + 1) * d := mul_left_cancel₀ hu0 (by rw [hmul]; ring)
  have hx_eq : x = y + v ^ (n + 1) * d := eq_add_of_sub_eq' hxy
  rw [hx_eq]
  have hvm : v ∈ IsLocalRing.maximalIdeal R := by
    rw [← huv]; exact Ideal.subset_span (by simp)
  have hvn : v ^ (n + 1) * d ∈ IsLocalRing.maximalIdeal R ^ n := by
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hvm n))
  exact Submodule.add_mem _ hy hvn

/-- Iterated version: `u^e * x ∈ 𝔪^(k + e) → x ∈ 𝔪^k`. -/
private lemma mem_pow_maximalIdeal_of_pow_mul_param_mem
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {k e : ℕ} {x : R} (hx : u ^ e * x ∈ IsLocalRing.maximalIdeal R ^ (k + e)) :
    x ∈ IsLocalRing.maximalIdeal R ^ k := by
  induction e generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    have hx' : u * (u ^ m * x) ∈ IsLocalRing.maximalIdeal R ^ ((k + m) + 1) := by
      have : u ^ (m + 1) * x = u * (u ^ m * x) := by rw [pow_succ', mul_assoc]
      rw [← this]
      simpa [Nat.add_assoc] using hx
    exact ih (mem_pow_maximalIdeal_of_mul_param_mem hdim huv hx')

/-- Kernel of the blowup evaluation map `R[X] → R[v/u] ⊆ K` is generated by `C u * X - C v`. -/
private lemma ker_aeval_div_param {R K : Type*} [CommRing R] [IsRegularLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hdim : ringKrullDim R = 2) {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R) :
    RingHom.ker (Polynomial.aeval (R := R) (algebraMap R K v / algebraMap R K u)).toRingHom =
      Ideal.span {Polynomial.C u * Polynomial.X - Polynomial.C v} := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨huprime, hndiv, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  apply le_antisymm
  · intro P hP
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hP
    induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
    | ind n ih =>
      by_cases hP0 : P = 0
      · subst hP0; exact Ideal.zero_mem _
      rcases n with _ | m
      · have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
        rw [hPeq, Polynomial.aeval_C] at hP
        have h0 : P.coeff 0 = 0 := IsFractionRing.injective R K (hP.trans (map_zero _).symm)
        rw [hPeq, h0, map_zero]
        exact Ideal.zero_mem _
      · have hsum0 : algebraMap R K (∑ j ∈ Finset.range (m + 2),
            P.coeff j * v ^ j * u ^ (m + 1 - j)) = 0 := by
          have haev : Polynomial.aeval (algebraMap R K v / algebraMap R K u) P =
              ∑ j ∈ Finset.range (m + 2),
                algebraMap R K (P.coeff j) * (algebraMap R K v / algebraMap R K u) ^ j := by
            rw [Polynomial.aeval_eq_sum_range' (n := m + 2) (by omega)]
            simp [Algebra.smul_def]
          have hmul0 : (algebraMap R K u) ^ (m + 1) *
              Polynomial.aeval (algebraMap R K v / algebraMap R K u) P = 0 := by
            rw [hP, mul_zero]
          rw [haev, Finset.mul_sum] at hmul0
          rw [map_sum]
          refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hmul0
          have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [map_mul, map_mul, map_pow, map_pow, div_pow]
          have hpow : (algebraMap R K u) ^ (m + 1) =
              (algebraMap R K u) ^ (m + 1 - j) * (algebraMap R K u) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjle]
          rw [hpow]
          field_simp [huK]
        have hsumR : ∑ j ∈ Finset.range (m + 2), P.coeff j * v ^ j * u ^ (m + 1 - j) = 0 :=
          IsFractionRing.injective R K (hsum0.trans (map_zero _).symm)
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsumR
        have hu_dvd_top : u ∣ P.coeff (m + 1) * v ^ (m + 1) := by
          have heq : P.coeff (m + 1) * v ^ (m + 1) =
              -(∑ j ∈ Finset.range (m + 1), P.coeff j * v ^ j * u ^ (m + 1 - j)) :=
            eq_neg_of_add_eq_zero_right hsumR
          rw [heq]
          refine dvd_neg.mpr (Finset.dvd_sum fun j hj ↦ ?_)
          have hjlt : j < m + 1 := Finset.mem_range.mp hj
          obtain ⟨t, ht⟩ : ∃ t, m + 1 - j = t + 1 := ⟨m - j, by omega⟩
          rw [ht, pow_succ]
          exact ⟨P.coeff j * v ^ j * u ^ t, by ring⟩
        have hndiv_pow : ¬ u ∣ v ^ (m + 1) := fun h ↦ hndiv (huprime.dvd_of_dvd_pow h)
        obtain ⟨c, hc⟩ := (huprime.dvd_or_dvd hu_dvd_top).resolve_right hndiv_pow
        let lin : R[X] := Polynomial.C u * Polynomial.X - Polynomial.C v
        let Q : R[X] := P - Polynomial.C c * Polynomial.X ^ m * lin
        have hQev : Polynomial.aeval (algebraMap R K v / algebraMap R K u) Q = 0 := by
          simp only [Q, lin, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hP]
          field_simp [huK]
          ring
        have hQdeg : Q.natDegree < m + 1 := by
          by_cases hQ0 : Q = 0
          · rw [hQ0, Polynomial.natDegree_zero]; omega
          refine (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr ?_
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro d hd
          have hlin_c : (Polynomial.C c * Polynomial.X ^ m * lin).coeff d =
              (Polynomial.C (c * u) * Polynomial.X ^ (m + 1) -
                Polynomial.C (c * v) * Polynomial.X ^ m).coeff d := by
            congr 1
            dsimp only [lin]
            simp only [map_mul, pow_succ]
            ring_nf
          rw [Polynomial.coeff_sub, hlin_c, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
          rcases hd.eq_or_lt with rfl | hgt
          · have hne : m + 1 ≠ m := by omega
            simp only [↓reduceIte, hne, sub_zero]
            rw [hc, mul_comm, sub_self]
          · have hP0d : P.coeff d = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hne1 : d ≠ m + 1 := by omega
            have hne2 : d ≠ m := by omega
            simp [hP0d, hne1, hne2]
        have hQmem : Q ∈ Ideal.span {lin} := ih Q.natDegree hQdeg hQev rfl
        have hPeq : P = Q + Polynomial.C c * Polynomial.X ^ m * lin := by simp [Q]
        rw [hPeq]
        exact Ideal.add_mem _ hQmem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self lin))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    field_simp [huK]
    ring

/-- If an element `r : R` becomes divisible by `u^k` in `S_u = R[v/u]`, then `r ∈ 𝔪^k` in `R`. -/
theorem mem_pow_maximalIdeal_of_mem_span_pow_param
    {R K : Type*} [CommRing R] [IsRegularLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hdim : ringKrullDim R = 2) {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {r : R} {k : ℕ}
    (hr : algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) r ∈
      Ideal.span {algebraMap R _ (u ^ k)}) :
    r ∈ IsLocalRing.maximalIdeal R ^ k := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let w : K := algebraMap R K v / algebraMap R K u
  let Su := Algebra.adjoin R ({w} : Set K)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hr
  have hrange : (q : K) ∈ (Polynomial.aeval (R := R) w).range := by
    have : Algebra.adjoin R ({w} : Set K) = (Polynomial.aeval (R := R) w).range :=
      Algebra.adjoin_singleton_eq_range_aeval R w
    exact this ▸ q.2
  obtain ⟨P, hP⟩ := hrange
  change Polynomial.aeval w P = (q : K) at hP
  let e := P.natDegree
  have heqK : algebraMap R K (u ^ e * r) =
      algebraMap R K (u ^ k * ∑ j ∈ Finset.range (e + 1), P.coeff j * v ^ j * u ^ (e - j)) := by
    have hqK : algebraMap R K r = algebraMap R K (u ^ k) * (q : K) := congrArg Subtype.val hq
    rw [map_mul, hqK, ← hP, Polynomial.aeval_eq_sum_range' (n := e + 1) (Nat.lt_succ_self e),
      map_mul, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    change algebraMap R K u ^ e * (algebraMap R K u ^ k *
        (algebraMap R K (P.coeff j) * (algebraMap R K v / algebraMap R K u) ^ j)) = _
    rw [div_pow]
    have hpow : (algebraMap R K u) ^ e = (algebraMap R K u) ^ (e - j) * (algebraMap R K u) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hpow]
    field_simp [huK]
  have heqR : u ^ e * r = u ^ k * ∑ j ∈ Finset.range (e + 1), P.coeff j * v ^ j * u ^ (e - j) :=
    IsFractionRing.injective R K heqK
  have hum : u ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
  have hvm : v ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
  have hmem : u ^ e * r ∈ IsLocalRing.maximalIdeal R ^ (k + e) := by
    rw [heqR, pow_add]
    refine Ideal.mul_mem_mul (Ideal.pow_mem_pow hum k) (Ideal.sum_mem _ fun j hj ↦ ?_)
    have hjle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hvu : v ^ j * u ^ (e - j) ∈ IsLocalRing.maximalIdeal R ^ e := by
      have hde : j + (e - j) = e := Nat.add_sub_of_le hjle
      have h1 : v ^ j * u ^ (e - j) ∈ IsLocalRing.maximalIdeal R ^ (j + (e - j)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hvm j) (Ideal.pow_mem_pow hum (e - j))
      rwa [hde] at h1
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ (P.coeff j) hvu
  exact mem_pow_maximalIdeal_of_pow_mul_param_mem hdim huv hmem

/-- Over a finite-dimensional `ℂ`-algebra `Q` and a prime ideal `𝔪` of a ring `S` surjecting onto
`Q`, the localization map `Q → S_𝔪 ⧸ (ker (S → Q)) S_𝔪` is surjective. -/
theorem surjective_quotient_to_localization
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (I : Ideal S) (𝔪 : Ideal S) [𝔪.IsPrime]
    (hfd : FiniteDimensional ℂ (S ⧸ I)) :
    Function.Surjective
      (Ideal.quotientMap (I.map (algebraMap S (Localization.AtPrime 𝔪)))
        (algebraMap S (Localization.AtPrime 𝔪)) Ideal.le_comap_map) := by
  let Q := S ⧸ I
  let L := Localization.AtPrime 𝔪
  let J := I.map (algebraMap S L)
  let φ : Q →+* L ⧸ J := Ideal.quotientMap J (algebraMap S L) Ideal.le_comap_map
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨g, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl x
  let f : ℕ → Submodule ℂ Q := fun n ↦
    LinearMap.range (Algebra.lmul ℂ Q (Ideal.Quotient.mk I s) ^ n)
  have hanti : Antitone f := by
    intro m n hmn
    rintro y ⟨q, rfl⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    refine ⟨(Algebra.lmul ℂ Q (Ideal.Quotient.mk I s) ^ d) q, ?_⟩
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_add, add_comm]
  have hne : ∃ k : ℕ, f (k + 1) = f k := by
    by_contra hall
    push Not at hall
    have hstrict : ∀ k, Module.finrank ℂ (f (k + 1)) < Module.finrank ℂ (f k) := fun k ↦
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hanti (Nat.le_succ k)) (hall k))
    have hle : ∀ k, Module.finrank ℂ (f k) + k ≤ Module.finrank ℂ (f 0) := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm => have := hstrict m; omega
    have := hle (Module.finrank ℂ (f 0) + 1)
    omega
  obtain ⟨k, hk⟩ := hne
  have hmem : (Algebra.lmul ℂ Q (Ideal.Quotient.mk I s) ^ k) 1 ∈ f (k + 1) :=
    hk.symm ▸ ⟨1, rfl⟩
  obtain ⟨q₀, hq₀⟩ := hmem
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q₀
  have hpow_apply : ∀ (n : ℕ) (a : Q),
      (Algebra.lmul ℂ Q (Ideal.Quotient.mk I s) ^ n) a = (Ideal.Quotient.mk I s) ^ n * a := by
    intro n a
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp, ihm]
      change Ideal.Quotient.mk I s * (Ideal.Quotient.mk I s ^ m * a) = _
      rw [← mul_assoc, ← pow_succ']
  rw [hpow_apply (k + 1), hpow_apply k, mul_one] at hq₀
  have hφeq : φ (Ideal.Quotient.mk I s) ^ (k + 1) * φ (Ideal.Quotient.mk I t) =
      φ (Ideal.Quotient.mk I s) ^ k := by
    have := congrArg φ hq₀
    simpa only [map_mul, map_pow] using this
  have hs_unit : IsUnit (Ideal.Quotient.mk J (algebraMap S L s)) :=
    (IsLocalization.map_units L ⟨s, hs⟩).map (Ideal.Quotient.mk J)
  have hφs : φ (Ideal.Quotient.mk I s) = Ideal.Quotient.mk J (algebraMap S L s) := rfl
  have hφt : φ (Ideal.Quotient.mk I t) = Ideal.Quotient.mk J (algebraMap S L t) := rfl
  rw [hφs, hφt, pow_succ, mul_assoc] at hφeq
  have hinv : Ideal.Quotient.mk J (algebraMap S L s) * Ideal.Quotient.mk J (algebraMap S L t) =
      1 := by
    have hpow_unit : IsUnit (Ideal.Quotient.mk J (algebraMap S L s) ^ k) := hs_unit.pow k
    exact hpow_unit.mul_left_cancel (by rw [mul_one]; exact hφeq)
  refine ⟨Ideal.Quotient.mk I (g * t), ?_⟩
  change Ideal.Quotient.mk J (algebraMap S L (g * t)) =
    Ideal.Quotient.mk J (IsLocalization.mk' L g ⟨s, hs⟩)
  apply hs_unit.mul_left_cancel
  have hspec : algebraMap S L s * IsLocalization.mk' L g ⟨s, hs⟩ = algebraMap S L g :=
    IsLocalization.mk'_spec' L g ⟨s, hs⟩
  calc Ideal.Quotient.mk J (algebraMap S L s) * Ideal.Quotient.mk J (algebraMap S L (g * t))
      = Ideal.Quotient.mk J (algebraMap S L g) *
          (Ideal.Quotient.mk J (algebraMap S L s) * Ideal.Quotient.mk J (algebraMap S L t)) := by
            rw [map_mul, map_mul]
            ring
    _ = Ideal.Quotient.mk J (algebraMap S L g) := by rw [hinv, mul_one]
    _ = Ideal.Quotient.mk J (algebraMap S L s * IsLocalization.mk' L g ⟨s, hs⟩) := by rw [hspec]
    _ = Ideal.Quotient.mk J (algebraMap S L s) *
          Ideal.Quotient.mk J (IsLocalization.mk' L g ⟨s, hs⟩) := map_mul _ _ _

/-- Construct the surjective `ℂ`-algebra homomorphism `ψ : R[v/u] →ₐ[ℂ] ℂ[X]` with kernel `(u)`,
Noetherianity of `R[v/u]`, and maximality of `𝔪₁ = (u, v/u)`. -/
theorem blowup_quotient_algHom
    {R K : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    (hres : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap ℂ R)))
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R) :
    let w : K := algebraMap R K v / algebraMap R K u
    let Su := Algebra.adjoin R ({w} : Set K)
    let uS : Su := algebraMap R Su u
    let wS : Su := ⟨w, Algebra.subset_adjoin rfl⟩
    let 𝔪₁ : Ideal Su := Ideal.span {uS, wS}
    ∃ (ψ : Su →ₐ[ℂ] ℂ[X]),
      Function.Surjective ψ ∧
      RingHom.ker ψ.toRingHom = Ideal.span {uS} ∧
      ψ wS = Polynomial.X ∧
      IsNoetherianRing Su ∧
      𝔪₁.IsMaximal ∧
      (∀ r : R, ∃ c : ℂ, ψ (algebraMap R Su r) = Polynomial.C c ∧
        r - algebraMap ℂ R c ∈ IsLocalRing.maximalIdeal R) := by
  intro w Su uS wS 𝔪₁
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨huprime, hndiv, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have hum : u ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
  have hvm : v ∈ IsLocalRing.maximalIdeal R := by rw [← huv]; exact Ideal.subset_span (by simp)
  let resC : ℂ →+* IsLocalRing.ResidueField R :=
    (IsLocalRing.residue R).comp (algebraMap ℂ R)
  have hresC_bij : Function.Bijective resC := ⟨resC.injective, hres⟩
  let eRes : ℂ ≃+* IsLocalRing.ResidueField R := RingEquiv.ofBijective resC hresC_bij
  let ρ : R →ₐ[ℂ] ℂ :=
    { toRingHom := eRes.symm.toRingHom.comp (IsLocalRing.residue R)
      commutes' := fun c ↦ by
        change eRes.symm (resC c) = c
        exact eRes.symm_apply_apply c }
  have hρ_ker : RingHom.ker ρ.toRingHom = IsLocalRing.maximalIdeal R := by
    ext r
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← IsLocalRing.ker_residue]
    change eRes.symm (IsLocalRing.residue R r) = 0 ↔ IsLocalRing.residue R r = 0
    exact eRes.symm.map_eq_zero_iff
  have hρ_surj : Function.Surjective ρ := fun c ↦ ⟨algebraMap ℂ R c, ρ.commutes c⟩
  let evR : R[X] →ₐ[R] Su := Polynomial.aeval wS
  have hev_val : ∀ P : R[X], (evR P : K) = Polynomial.aeval w P := fun P ↦ by
    have hcomp : Su.val.comp evR = Polynomial.aeval w := by
      apply Polynomial.algHom_ext
      simp [evR, wS]
    exact AlgHom.congr_fun hcomp P
  have hev_surj : Function.Surjective evR := by
    intro y
    have hmem : (y : K) ∈ (Polynomial.aeval (R := R) w).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact y.2
    obtain ⟨P, hP⟩ := hmem
    change Polynomial.aeval w P = (y : K) at hP
    exact ⟨P, Subtype.ext ((hev_val P).trans hP)⟩
  have hev_ker : RingHom.ker evR.toRingHom =
      Ideal.span {Polynomial.C u * Polynomial.X - Polynomial.C v} := by
    have hker := ker_aeval_div_param (K := K) hdim huv
    rw [← hker]
    ext P
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨fun h ↦ by rw [← hev_val P, h]; rfl, fun h ↦ Subtype.ext ((hev_val P).trans h)⟩
  let ψ₀ : R[X] →ₐ[ℂ] ℂ[X] := Polynomial.mapAlgHom ρ
  have hψ₀_surj : Function.Surjective ψ₀ := Polynomial.map_surjective ρ.toRingHom hρ_surj
  have hρ_zero : ∀ r ∈ IsLocalRing.maximalIdeal R, ρ r = 0 := fun r hr ↦ by
    have : r ∈ RingHom.ker ρ.toRingHom := hρ_ker.symm ▸ hr
    exact this
  have hker_le : RingHom.ker evR.toRingHom ≤ RingHom.ker ψ₀.toRingHom := by
    rw [hev_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    simp [ψ₀, hρ_zero u hum, hρ_zero v hvm]
  let evC : R[X] →ₐ[ℂ] Su := evR.restrictScalars ℂ
  let qEquiv : (R[X] ⧸ RingHom.ker evC.toRingHom) ≃ₐ[ℂ] Su :=
    Ideal.quotientKerAlgEquivOfSurjective (f := evC) hev_surj
  let ψ : Su →ₐ[ℂ] ℂ[X] :=
    (Ideal.Quotient.liftₐ (RingHom.ker evC.toRingHom) ψ₀
      (fun a ha ↦ hker_le ha)).comp qEquiv.symm.toAlgHom
  have hψ_ev : ∀ P : R[X], ψ (evR P) = ψ₀ P := fun P ↦ by
    have hq : qEquiv.symm (evR P) = Ideal.Quotient.mk _ P := by
      apply qEquiv.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change (Ideal.Quotient.liftₐ (RingHom.ker evC.toRingHom) ψ₀
      (fun a ha ↦ hker_le ha)) (qEquiv.symm (evR P)) = ψ₀ P
    rw [hq]
    rfl
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨P, rfl⟩ := hψ₀_surj q
    exact ⟨evR P, hψ_ev P⟩
  have hψ_w : ψ wS = Polynomial.X := by
    have hw : evR Polynomial.X = wS := Polynomial.aeval_X wS
    rw [← hw, hψ_ev]
    simp [ψ₀]
  have huw_eq : uS * wS = algebraMap R Su v := by
    apply Subtype.ext
    change algebraMap R K u * (algebraMap R K v / algebraMap R K u) = algebraMap R K v
    exact mul_div_cancel₀ _ huK
  have hψ_ker : RingHom.ker ψ.toRingHom = Ideal.span {uS} := by
    apply le_antisymm
    · intro y hy
      obtain ⟨P, rfl⟩ := hev_surj y
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_ev] at hy
      have hcoeff : ∀ j, P.coeff j ∈ IsLocalRing.maximalIdeal R := fun j ↦ by
        rw [← hρ_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have hj := congrArg (fun q : ℂ[X] ↦ q.coeff j) hy
        simpa [ψ₀] using hj
      have hmem_sum : evR P = ∑ j ∈ Finset.range (P.natDegree + 1),
          algebraMap R Su (P.coeff j) * wS ^ j := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]
      rw [hmem_sum]
      refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ ?_
      have hcm := hcoeff j
      rw [← huv, Ideal.span_insert, Submodule.mem_sup] at hcm
      obtain ⟨a, ha, b, hb, hab⟩ := hcm
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [← hab, map_add, map_mul, map_mul, ← huw_eq]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self uS)) ?_
      rw [mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self uS)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      have hu_ev : evR (Polynomial.C u) = uS := Polynomial.aeval_C wS u
      rw [← hu_ev, hψ_ev]
      simp [ψ₀, hρ_zero u hum]
  have hnoeth_Su : IsNoetherianRing Su := by
    have _ : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
    exact isNoetherianRing_of_surjective R[X] Su evR.toRingHom hev_surj
  let ev0 : Su →ₐ[ℂ] ℂ := (Polynomial.aeval (R := ℂ) (0 : ℂ)).comp ψ
  have hev0_surj : Function.Surjective ev0 := fun c ↦ ⟨algebraMap ℂ Su c, ev0.commutes c⟩
  have h𝔪₁_ker : 𝔪₁ = RingHom.ker ev0.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have hu0' : ψ uS = 0 := by
          have : uS ∈ RingHom.ker ψ.toRingHom := hψ_ker.symm ▸ Ideal.mem_span_singleton_self uS
          exact this
        simp [ev0, hu0']
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp [ev0, hψ_w]
    · intro y hy
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hy
      have hX_dvd : Polynomial.X ∣ ψ y := Polynomial.X_dvd_iff.mpr <| by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa [ev0] using hy
      obtain ⟨q, hq⟩ := hX_dvd
      obtain ⟨z, hz⟩ := hψ_surj q
      have hdiff : y - wS * z ∈ RingHom.ker ψ.toRingHom := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, hψ_w,
          hz, hq, sub_self]
      rw [hψ_ker] at hdiff
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hdiff
      have hyeq : y = uS * t + wS * z := by linear_combination ht
      rw [hyeq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have h𝔪₁_max : 𝔪₁.IsMaximal := by
    rw [h𝔪₁_ker]
    exact RingHom.ker_isMaximal_of_surjective ev0.toRingHom hev0_surj
  have hψ_const : ∀ r : R, ∃ c : ℂ, ψ (algebraMap R Su r) = Polynomial.C c ∧
      r - algebraMap ℂ R c ∈ IsLocalRing.maximalIdeal R := fun r ↦ by
    refine ⟨ρ r, ?_, ?_⟩
    · have hr_ev : evR (Polynomial.C r) = algebraMap R Su r := Polynomial.aeval_C wS r
      rw [← hr_ev, hψ_ev]
      simp [ψ₀]
    · rw [← hρ_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
        ρ.commutes]
      simp [Algebra.algebraMap_self]
  exact ⟨ψ, hψ_surj, hψ_ker, hψ_w, hnoeth_Su, h𝔪₁_max, hψ_const⟩

/-- Localization of `Su = R[v/u]` at `𝔪₁ = (u, v/u)` is a 2-dimensional regular local `ℂ`-algebra
with residue field `ℂ`. -/
theorem blowup_localization_regular
    {R K : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {ψ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K) →ₐ[ℂ] ℂ[X]}
    (hψ_ker : RingHom.ker ψ.toRingHom =
      Ideal.span
        {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u})
    (hψ_w : ψ ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩ = Polynomial.X)
    (hnoeth_Su : IsNoetherianRing
      (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)))
    (h𝔪₁_max : (Ideal.span
      {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u,
       ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩}).IsMaximal) :
    let w : K := algebraMap R K v / algebraMap R K u
    let Su := Algebra.adjoin R ({w} : Set K)
    let uS : Su := algebraMap R Su u
    let wS : Su := ⟨w, Algebra.subset_adjoin rfl⟩
    let 𝔪₁ : Ideal Su := Ideal.span {uS, wS}
    let _ : 𝔪₁.IsPrime := h𝔪₁_max.isPrime
    let R₁ := Localization.AtPrime 𝔪₁
    IsRegularLocalRing R₁ ∧ ringKrullDim R₁ = 2 ∧
      Function.Surjective ((IsLocalRing.residue R₁).comp (algebraMap ℂ R₁)) := by
  intro w Su uS wS 𝔪₁ _ R₁
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have _ : IsNoetherianRing R₁ := IsLocalization.isNoetherianRing 𝔪₁.primeCompl R₁ hnoeth_Su
  have hmax_span : IsLocalRing.maximalIdeal R₁ =
      Ideal.span {algebraMap Su R₁ uS, algebraMap Su R₁ wS} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪₁ R₁, Ideal.map_span]
    simp
  have hspan_le : (IsLocalRing.maximalIdeal R₁).spanFinrank ≤ 2 := by
    rw [hmax_span]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have huS_prime : (Ideal.span {uS}).IsPrime := by
    rw [← hψ_ker]
    exact RingHom.ker_isPrime ψ.toRingHom
  have huS_le : Ideal.span {uS} ≤ 𝔪₁ :=
    (Ideal.span_singleton_le_iff_mem 𝔪₁).mpr (Ideal.subset_span (by simp))
  have huS_disj : Disjoint (𝔪₁.primeCompl : Set Su) (Ideal.span {uS} : Set Su) :=
    Set.disjoint_left.mpr fun a (ha1 : a ∉ 𝔪₁) (ha2 : a ∈ Ideal.span {uS}) ↦ ha1 (huS_le ha2)
  have huS_lt_𝔪₁ : Ideal.span {uS} < 𝔪₁ := lt_of_le_of_ne huS_le fun h ↦ by
    have hw_mem : wS ∈ Ideal.span {uS} := h ▸ Ideal.subset_span (by simp)
    rw [← hψ_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_w] at hw_mem
    exact Polynomial.X_ne_zero hw_mem
  let p₁ : Ideal R₁ := Ideal.map (algebraMap Su R₁) (Ideal.span {uS})
  have hp₁_prime : p₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint 𝔪₁.primeCompl R₁ (Ideal.span {uS}) huS_prime huS_disj
  have hp₁_ne_bot : p₁ ≠ ⊥ := by
    intro h
    have hu_in : algebraMap Su R₁ uS ∈ p₁ :=
      Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    rw [h, Ideal.mem_bot] at hu_in
    have hinj : Function.Injective (algebraMap Su R₁) :=
      IsLocalization.injective R₁ 𝔪₁.primeCompl_le_nonZeroDivisors
    exact huK (congrArg Subtype.val (hinj (hu_in.trans (map_zero _).symm)))
  have hp₁_lt_max : p₁ < IsLocalRing.maximalIdeal R₁ := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp₁_prime.ne_top) fun h ↦ ?_
    have hcomap := congrArg (Ideal.under Su) h
    rw [IsLocalization.under_map_of_isPrime_disjoint 𝔪₁.primeCompl R₁ huS_prime huS_disj,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪₁ R₁,
      IsLocalization.under_map_of_isPrime_disjoint 𝔪₁.primeCompl R₁ h𝔪₁_max.isPrime
        disjoint_compl_left] at hcomap
    exact huS_lt_𝔪₁.ne hcomap
  have htwo_le : (2 : WithBot ℕ∞) ≤ ringKrullDim R₁ := by
    let c : LTSeries (PrimeSpectrum R₁) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p₁, hp₁_prime⟩,
          ⟨IsLocalRing.maximalIdeal R₁, (IsLocalRing.maximalIdeal.isMaximal R₁).isPrime⟩]
        step := fun i ↦ by
          fin_cases i
          · exact bot_lt_iff_ne_bot.mpr hp₁_ne_bot
          · exact hp₁_lt_max }
    have hle := Order.LTSeries.length_le_krullDim c
    simpa [ringKrullDim, c] using hle
  have hdim_le : ringKrullDim R₁ ≤ 2 :=
    (ringKrullDim_le_spanFinrank_maximalIdeal R₁).trans (by exact_mod_cast hspan_le)
  have hdim_eq : ringKrullDim R₁ = 2 := le_antisymm hdim_le htwo_le
  have hreg : IsRegularLocalRing R₁ :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R₁
      (by rw [hdim_eq]; exact_mod_cast hspan_le)
  let ev0 : Su →ₐ[ℂ] ℂ := (Polynomial.aeval (R := ℂ) (0 : ℂ)).comp ψ
  have h𝔪₁_le_ker : 𝔪₁ ≤ RingHom.ker ev0.toRingHom := by
    rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hu0' : ψ uS = 0 := by
        have : uS ∈ RingHom.ker ψ.toRingHom := hψ_ker.symm ▸ Ideal.mem_span_singleton_self uS
        exact this
      simp [ev0, hu0']
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hw0' : ψ wS = Polynomial.X := hψ_w
      simp [ev0, hw0']
  have h𝔪₁_eq_ker : 𝔪₁ = RingHom.ker ev0.toRingHom :=
    h𝔪₁_max.eq_of_le (RingHom.ker_isPrime ev0.toRingHom).ne_top h𝔪₁_le_ker
  have hres₁ : Function.Surjective ((IsLocalRing.residue R₁).comp (algebraMap ℂ R₁)) := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨⟨g, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪₁.primeCompl z
    have hs0 : ev0 s ≠ 0 := fun h ↦ hs (h𝔪₁_eq_ker.symm ▸ h)
    let c : ℂ := ev0 g / ev0 s
    refine ⟨c, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      IsLocalRing.ker_residue]
    have hdiff : algebraMap ℂ Su c * s - g ∈ 𝔪₁ := by
      rw [h𝔪₁_eq_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
        ev0.commutes]
      simp [c, hs0]
    have hmul : algebraMap Su R₁ s *
        (algebraMap ℂ R₁ c - IsLocalization.mk' R₁ g ⟨s, hs⟩) =
        algebraMap Su R₁ (algebraMap ℂ Su c * s - g) := by
      have hspec : algebraMap Su R₁ s * IsLocalization.mk' R₁ g ⟨s, hs⟩ = algebraMap Su R₁ g :=
        IsLocalization.mk'_spec' R₁ g ⟨s, hs⟩
      rw [mul_sub, hspec, map_sub, map_mul, ← IsScalarTower.algebraMap_apply ℂ Su R₁, mul_comm]
    have hmem : algebraMap Su R₁ s * (algebraMap ℂ R₁ c - IsLocalization.mk' R₁ g ⟨s, hs⟩) ∈
        IsLocalRing.maximalIdeal R₁ := by
      rw [hmul, ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪₁ R₁]
      exact Ideal.mem_map_of_mem _ hdiff
    have hs_unit : IsUnit (algebraMap Su R₁ s) := IsLocalization.map_units R₁ ⟨s, hs⟩
    have hmem2 := Ideal.mul_mem_left _ ((hs_unit.unit⁻¹ : R₁ˣ) : R₁) hmem
    have hinv_eq : ((hs_unit.unit⁻¹ : R₁ˣ) : R₁) * algebraMap Su R₁ s = 1 := by
      have h1 : ((hs_unit.unit⁻¹ : R₁ˣ) : R₁) * (hs_unit.unit : R₁) = 1 := by
        exact_mod_cast Units.inv_mul hs_unit.unit
      rwa [hs_unit.unit_spec] at h1
    rw [← mul_assoc, hinv_eq, one_mul] at hmem2
    exact hmem2
  exact ⟨hreg, hdim_eq, hres₁⟩

/-- Any nonzero element of the maximal ideal of a Noetherian local ring has a positive exact
order `k ≥ 1` with `a ∈ 𝔪^k \ 𝔪^(k+1)`. -/
theorem exists_ord_maximalIdeal
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {a : R} (ha_mem : a ∈ IsLocalRing.maximalIdeal R) (ha0 : a ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ a ∈ IsLocalRing.maximalIdeal R ^ k ∧
      a ∉ IsLocalRing.maximalIdeal R ^ (k + 1) := by
  have hinf : ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hex : Set.Nonempty {n : ℕ | a ∉ IsLocalRing.maximalIdeal R ^ n} := by
    by_contra hall
    rw [Set.not_nonempty_iff_eq_empty] at hall
    have hmem : ∀ n : ℕ, a ∈ IsLocalRing.maximalIdeal R ^ n := fun n ↦ by
      by_contra hnot
      have : n ∈ ({n : ℕ | a ∉ IsLocalRing.maximalIdeal R ^ n} : Set ℕ) := hnot
      rw [hall] at this
      exact this
    have hbot : a ∈ (⊥ : Ideal R) := by
      rw [← hinf, Submodule.mem_iInf]
      exact hmem
    exact ha0 (Ideal.mem_bot.mp hbot)
  obtain ⟨m, hm_not, hm_min⟩ := wellFounded_lt.has_min _ hex
  change a ∉ IsLocalRing.maximalIdeal R ^ m at hm_not
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hle1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0, pow_zero, Ideal.one_eq_top] at hm_not
      exact hm_not trivial
    · rw [h1, pow_one] at hm_not
      exact hm_not ha_mem
  have hprev : a ∈ IsLocalRing.maximalIdeal R ^ (m - 1) := by
    by_contra hnot
    exact hm_min (m - 1) hnot (show m - 1 < m by omega)
  refine ⟨m - 1, by omega, hprev, ?_⟩
  have hsucc : m - 1 + 1 = m := by omega
  rwa [hsucc]

/-- Every element `r ∈ 𝔪^m \ 𝔪^(m+1)` factors in `Su = R[v/u]` as `r = u^m * r₁` with `ψ r₁ ≠ 0`
and `(ψ r₁).natDegree ≤ m`. -/
theorem exists_strict_transform_in_blowup
    {R K : Type} [CommRing R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    (hdim : ringKrullDim R = 2)
    {u v : R} (huv : Ideal.span {u, v} = IsLocalRing.maximalIdeal R)
    {ψ : Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K) →ₐ[ℂ] ℂ[X]}
    (hψ_ker : RingHom.ker ψ.toRingHom =
      Ideal.span
        {algebraMap R (Algebra.adjoin R ({algebraMap R K v / algebraMap R K u} : Set K)) u})
    (hψ_w : ψ ⟨algebraMap R K v / algebraMap R K u, Algebra.subset_adjoin rfl⟩ = Polynomial.X)
    (hψ_const : ∀ r : R, ∃ c : ℂ, ψ (algebraMap R _ r) = Polynomial.C c ∧
      r - algebraMap ℂ R c ∈ IsLocalRing.maximalIdeal R)
    {r : R} {m : ℕ} (hr_in : r ∈ IsLocalRing.maximalIdeal R ^ m)
    (hr_not : r ∉ IsLocalRing.maximalIdeal R ^ (m + 1)) :
    let w : K := algebraMap R K v / algebraMap R K u
    let Su := Algebra.adjoin R ({w} : Set K)
    let uS : Su := algebraMap R Su u
    ∃ r₁ : Su, algebraMap R Su r = uS ^ m * r₁ ∧ ψ r₁ ≠ 0 ∧ (ψ r₁).natDegree ≤ m := by
  intro w Su uS
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  obtain ⟨_, _, hu0⟩ := prime_and_not_dvd_of_span_pair_eq_maximalIdeal hdim huv
  have huK : algebraMap R K u ≠ 0 :=
    fun h ↦ hu0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let wS : Su := ⟨w, Algebra.subset_adjoin rfl⟩
  have huw : uS * wS = algebraMap R Su v := by
    apply Subtype.ext
    change algebraMap R K u * (algebraMap R K v / algebraMap R K u) = algebraMap R K v
    exact mul_div_cancel₀ _ huK
  have hm_poly : ∀ n : ℕ, ∀ z ∈ IsLocalRing.maximalIdeal R ^ n,
      ∃ r₁ : Su, algebraMap R Su z = uS ^ n * r₁ ∧ (ψ r₁).natDegree ≤ n := by
    intro n
    induction n with
    | zero =>
      intro z _
      refine ⟨algebraMap R Su z, by simp, ?_⟩
      obtain ⟨c, hc, _⟩ := hψ_const z
      rw [hc, Polynomial.natDegree_C]
    | succ k ih =>
      intro z hz
      rw [maximalIdeal_pow_succ_eq huv k, Submodule.add_eq_sup, Submodule.mem_sup] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      have ha_ind : ∀ y ∈ Ideal.span {u} * IsLocalRing.maximalIdeal R ^ k,
          ∃ q : Su, algebraMap R Su y = uS ^ (k + 1) * q ∧ (ψ q).natDegree ≤ k := by
        intro y hy
        refine Submodule.mul_induction_on hy ?_ ?_
        · intro x hx t ht
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
          obtain ⟨t₁, ht₁, hdeg⟩ := ih t ht
          refine ⟨algebraMap R Su c * t₁, ?_, ?_⟩
          · rw [map_mul, map_mul, ht₁, pow_succ']
            change algebraMap R Su u * algebraMap R Su c * (uS ^ k * t₁) =
              uS * uS ^ k * (algebraMap R Su c * t₁)
            ring
          · rw [map_mul]
            obtain ⟨c₀, hc₀, _⟩ := hψ_const c
            rw [hc₀]
            exact (Polynomial.natDegree_C_mul_le c₀ (ψ t₁)).trans hdeg
        · intro y₁ y₂ ⟨q₁, hq₁, hd₁⟩ ⟨q₂, hq₂, hd₂⟩
          refine ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂, mul_add], ?_⟩
          rw [map_add]
          exact Polynomial.natDegree_add_le_of_degree_le hd₁ hd₂
      obtain ⟨q₁, hq₁, hd₁⟩ := ha_ind a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hbv : algebraMap R Su (v ^ (k + 1) * c) =
          uS ^ (k + 1) * (algebraMap R Su c * wS ^ (k + 1)) := by
        rw [map_mul, map_pow, ← huw, mul_pow]
        ring
      refine ⟨q₁ + algebraMap R Su c * wS ^ (k + 1), by rw [map_add, hq₁, hbv, mul_add], ?_⟩
      rw [map_add, map_mul, map_pow]
      obtain ⟨c₀, hc₀, _⟩ := hψ_const c
      have hw0' : ψ wS = Polynomial.X := hψ_w
      rw [hc₀, hw0']
      have hd₂ : (Polynomial.C c₀ * Polynomial.X ^ (k + 1)).natDegree ≤ k + 1 :=
        (Polynomial.natDegree_C_mul_le c₀ _).trans (by simp)
      exact Polynomial.natDegree_add_le_of_degree_le (hd₁.trans (Nat.le_succ k)) hd₂
  obtain ⟨r₁, hr₁, hdeg⟩ := hm_poly m r hr_in
  refine ⟨r₁, hr₁, ?_, hdeg⟩
  intro hψ0
  have hr₁_ker : r₁ ∈ RingHom.ker ψ.toRingHom := hψ0
  rw [hψ_ker, Ideal.mem_span_singleton] at hr₁_ker
  obtain ⟨r₂, rfl⟩ := hr₁_ker
  have hmem : algebraMap R Su r ∈ Ideal.span {algebraMap R Su (u ^ (m + 1))} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨r₂, ?_⟩
    rw [hr₁, map_pow, pow_succ]
    change uS ^ m * (uS * r₂) = uS ^ m * uS * r₂
    ring
  exact hr_not (mem_pow_maximalIdeal_of_mem_span_pow_param hdim huv hmem)

/-- Any localization of `Su = R[v/u]` at a prime ideal `P` embeds into `K` as a fraction ring
compatible with the `ℂ`-algebra structure. -/
theorem blowup_localization_fractionRing
    {R K : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K] [IsScalarTower ℂ R K]
    {w : K} (P : Ideal (Algebra.adjoin R ({w} : Set K))) [P.IsPrime] :
    let Su := Algebra.adjoin R ({w} : Set K)
    let L := Localization.AtPrime P
    ∃ (alg : Algebra L K),
      @IsScalarTower ℂ L K _ alg.toSMul _ ∧
      @IsScalarTower Su L K _ alg.toSMul _ ∧
      @IsFractionRing L _ K _ alg := by
  intro Su L
  have hunit : ∀ s : P.primeCompl, IsUnit (algebraMap Su K s) := fun ⟨s, hs⟩ ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ hs (by
      have hs0 : s = 0 := Subtype.ext h0
      rw [hs0]
      exact Ideal.zero_mem P)
  let φ : L →+* K := IsLocalization.lift hunit
  let alg : Algebra L K := φ.toAlgebra
  have hφ_su : ∀ y : Su, φ (algebraMap Su L y) = (y : K) := fun y ↦
    IsLocalization.lift_eq hunit y
  have hst_Su : @IsScalarTower Su L K _ alg.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq' Su L K _ _ _ _ alg _ (RingHom.ext fun y ↦ (hφ_su y).symm)
  have hst_C : @IsScalarTower ℂ L K _ alg.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq' ℂ L K _ _ _ _ alg _ <| RingHom.ext fun c ↦ by
      change algebraMap ℂ K c = φ (algebraMap Su L (algebraMap ℂ Su c))
      rw [hφ_su]
      rfl
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
    obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
    have hx : φ (IsLocalization.mk' L x s) * (s : K) = (x : K) := by
      have h1 : (s : K) = φ (algebraMap Su L s) := (hφ_su s).symm
      rw [h1, ← map_mul, mul_comm, IsLocalization.mk'_spec', hφ_su]
    have hy : φ (IsLocalization.mk' L y t) * (t : K) = (y : K) := by
      have h1 : (t : K) = φ (algebraMap Su L t) := (hφ_su t).symm
      rw [h1, ← map_mul, mul_comm, IsLocalization.mk'_spec', hφ_su]
    have hxyK : ((t.1 * x : Su) : K) = ((s.1 * y : Su) : K) := by
      change (t.1 : K) * (x : K) = (s.1 : K) * (y : K)
      rw [← hx, ← hy, hab]
      ring
    have hxy : x * t.1 = y * s.1 := Subtype.ext (by simpa [mul_comm] using hxyK)
    exact IsLocalization.mk'_eq_of_eq (by simpa [mul_comm] using hxy.symm)
  have hfrac : @IsFractionRing L _ K _ alg :=
    { map_units := fun ⟨r, hr⟩ ↦ by
        change IsUnit (φ r)
        refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
        have hr0 : r = 0 := hφ_inj (h0.trans (map_zero φ).symm)
        have h10 : (1 : L) = 0 := (mem_nonZeroDivisors_iff.mp hr).2 1 (by rw [hr0, mul_zero])
        exact zero_ne_one h10.symm
      surj := fun z ↦ by
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) z
        have hb0 : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
        have hbL : algebraMap Su L (algebraMap R Su b.1) ∈ nonZeroDivisors L := by
          rw [mem_nonZeroDivisors_iff_ne_zero]
          intro h0
          have hK := congrArg φ h0
          rw [hφ_su, map_zero] at hK
          exact hb0 (IsFractionRing.injective R K (hK.trans (map_zero _).symm))
        refine ⟨(algebraMap Su L (algebraMap R Su a), ⟨_, hbL⟩), ?_⟩
        change z * φ (algebraMap Su L (algebraMap R Su b.1)) =
          φ (algebraMap Su L (algebraMap R Su a))
        rw [hφ_su, hφ_su]
        exact hab
      exists_of_eq := fun {x y} hxy ↦ ⟨1, by simp [hφ_inj hxy]⟩ }
  exact ⟨alg, hst_C, hst_Su, hfrac⟩

end BlowupAlgebra

end

end AlgebraicGeometry.K3Projective
