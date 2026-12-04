module

public import PaperLib.RingTheory.Noncommutative.DifferentialCalculus

/-!
# Integrable Differential Calculi and Brzeziński–Sitarz's Characterization

Building on `PaperLib.RingTheory.Noncommutative.DifferentialCalculus`, this module formalizes
twisted `A`-bimodule isomorphisms `Θ_m : 𝒜 m ≃ ^ν(ℐ_{n - m} A)`, integrable differential
calculi, and Brzeziński–Sitarz's four-way characterization (`isIntegrable_tfae`).

## Main declarations

- `DifferentialCalculus.IsTwistedBimoduleEquiv`, `DifferentialCalculus.IsIntegrable`,
  `DifferentialCalculus.piVolumeIntegralForm`, `DifferentialCalculus.isIntegrable_tfae`.
-/

public section

namespace DifferentialCalculus

universe u v w

section Integrability

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {Ω : Type w} [Ring Ω] [Algebra k Ω]

/-- Predicate asserting that `Θ : 𝒜 p ≃ₗ[k] IntegralForm ι 𝒜 q` is an `A`-bimodule isomorphism
into the `ν`-twisted left module `^ν(ℐ_q A)`. -/
def IsTwistedBimoduleEquiv {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) (ν : A ≃ₐ[k] A) {p q : ℕ}
    (Θ : 𝒜 p ≃ₗ[k] IntegralForm ι 𝒜 q) : Prop :=
  (∀ (a : A) (x : 𝒜 p),
    Θ ⟨ι a * x.1, by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) x.2⟩ =
      IntegralForm.leftMul (ν a) (Θ x)) ∧
  (∀ (x : 𝒜 p) (a : A),
    Θ ⟨x.1 * ι a, by
      simpa only [add_zero] using SetLike.mul_mem_graded x.2 (ι_mem_degZero hc a)⟩ =
      IntegralForm.rightMul hc (Θ x) a)

/-- An `n`-dimensional differential calculus `(ι, 𝒜, d)` is integrable if it admits a divergence
`nab`, a `k`-algebra automorphism `ν` of `A`, and `A`-bimodule isomorphisms
`Θ_m : 𝒜 m ≃ ^ν(ℐ_{n - m} A)` (`0 ≤ m ≤ n`) intertwining `d` with `∇_{n - m - 1}`. -/
def IsIntegrable {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) (n : ℕ) : Prop :=
  ∃ (nab : Divergence hc) (ν : A ≃ₐ[k] A)
    (Θ : ∀ m : ℕ, m ≤ n → (𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m))),
    (∀ (m : ℕ) (hm : m ≤ n), IsTwistedBimoduleEquiv hc ν (Θ m hm)) ∧
    (∀ (m : ℕ) (hm : m < n) (x : 𝒜 m),
      Θ (m + 1) hm ⟨d x.1, by simpa using hc.toIsDGAlgebra.map_mem x.2⟩ =
        Divergence.higherDivergence nab (n - (m + 1))
          (IntegralForm.castEquiv (by omega : n - m = (n - (m + 1)) + 1) (Θ m hm.le x)))

/-- Viewing `piVolume hω : 𝒜 n → A` as an integral `n`-form in `IntegralForm ι 𝒜 n`. -/
noncomputable def piVolumeIntegralForm {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (_hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) : IntegralForm ι 𝒜 n where
  toFun := piVolume hω
  map_add' := piVolume_add hω
  map_mul_right' η a hη := piVolume_mul_right hω η a hη

@[simp]
theorem piVolumeIntegralForm_apply {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) (η : 𝒜 n) :
    piVolumeIntegralForm hc hω η = piVolume hω η := by
  rfl

private lemma zsmul_rightMul {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {m : ℕ} (z : ℤ)
    (φ : IntegralForm ι 𝒜 m) (a : A) :
    IntegralForm.rightMul hc (z • φ) a = z • IntegralForm.rightMul hc φ a := by
  ext η
  simp only [IntegralForm.rightMul_apply, IntegralForm.zsmul_apply]

private lemma zsmul_leftMul {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {m : ℕ} (z : ℤ) (a : A) (φ : IntegralForm ι 𝒜 m) :
    IntegralForm.leftMul a (z • φ) = z • IntegralForm.leftMul a φ := by
  ext η
  simp only [IntegralForm.leftMul_apply, IntegralForm.zsmul_apply, mul_smul_comm]

private lemma wedgeAct_zsmul_left {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {r p q : ℕ} (hr : p + q = r) (z : ℤ) (φ : IntegralForm ι 𝒜 r) (ω : 𝒜 p) :
    IntegralForm.wedgeAct hr (z • φ) ω = z • IntegralForm.wedgeAct hr φ ω := by
  ext η
  simp only [IntegralForm.wedgeAct_apply, IntegralForm.zsmul_apply]

private lemma negOnePow_sq_zsmul {M : Type*} [AddCommGroup M] (e : ℤ) (x : M) :
    ((e.negOnePow : ℤ) • ((e.negOnePow : ℤ) • x)) = x := by
  rw [← mul_smul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul,
    Units.val_one, one_smul]

private lemma higherDivergence_cast {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} {hc : IsDifferentialCalculus ι 𝒜 d}
    (nab : Divergence hc) {a b : ℕ} (hab : a = b) (φ : IntegralForm ι 𝒜 (a + 1)) (ω : 𝒜 b) :
    Divergence.higherDivergence nab b
        (IntegralForm.castEquiv (congrArg (· + 1) hab) φ) ω =
      Divergence.higherDivergence nab a φ ⟨ω.1, hab ▸ ω.2⟩ := by
  subst hab
  rw [IntegralForm.castEquiv_refl]

private lemma integrable_step_one {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ}
    (nab : Divergence hc) (ν : A ≃ₐ[k] A)
    (Θ : ∀ m : ℕ, m ≤ n → (𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m)))
    (hbi : ∀ (m : ℕ) (hm : m ≤ n), IsTwistedBimoduleEquiv hc ν (Θ m hm))
    (hcomm : ∀ (m : ℕ) (hm : m < n) (x : 𝒜 m),
      Θ (m + 1) hm ⟨d x.1, by simpa using hc.toIsDGAlgebra.map_mem x.2⟩ =
        Divergence.higherDivergence nab (n - (m + 1))
          (IntegralForm.castEquiv (by omega : n - m = (n - (m + 1)) + 1) (Θ m hm.le x)))
    {p : ℕ} (hp : p + 1 ≤ n) (ω' : 𝒜 p) (a : A) :
    Θ (p + 1) hp ⟨ω'.1 * d (ι a), by
        rw [Nat.cast_add, Nat.cast_one]
        exact SetLike.mul_mem_graded ω'.2 (d_ι_mem_degOne hc a)⟩ =
      ((((n : ℤ) - 1)).negOnePow : ℤ) •
        IntegralForm.wedgeAct (by omega : 1 + (n - (p + 1)) = n - p)
          (Θ p (by omega) ω') ⟨d (ι a), d_ι_mem_degOne hc a⟩ := by
  have hp_lt : p < n := by omega
  have hmem_ωa : ω'.1 * ι a ∈ 𝒜 ↑p := by
    simpa only [add_zero] using SetLike.mul_mem_graded ω'.2 (ι_mem_degZero hc a)
  have hmem_dωa : d (ω'.1 * ι a) ∈ 𝒜 ↑(p + 1) := by
    simpa [Nat.cast_add] using hc.toIsDGAlgebra.map_mem hmem_ωa
  have hmem_dω : d ω'.1 ∈ 𝒜 ↑(p + 1) := by simpa using hc.toIsDGAlgebra.map_mem ω'.2
  have hmem_dω_a : d ω'.1 * ι a ∈ 𝒜 ↑(p + 1) := by
    simpa only [add_zero] using SetLike.mul_mem_graded hmem_dω (ι_mem_degZero hc a)
  have hmem_ω_da : ω'.1 * d (ι a) ∈ 𝒜 ↑(p + 1) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact SetLike.mul_mem_graded ω'.2 (d_ι_mem_degOne hc a)
  have hleib : (⟨d (ω'.1 * ι a), hmem_dωa⟩ : 𝒜 (p + 1)) =
      ⟨d ω'.1 * ι a, hmem_dω_a⟩ +
        ((p : ℤ).negOnePow : ℤ) • ⟨ω'.1 * d (ι a), hmem_ω_da⟩ := by
    ext
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
      hc.toIsDGAlgebra.leibniz ω'.2 (ι a), Units.smul_def]
  have hR_dω : Θ (p + 1) hp ⟨d ω'.1 * ι a, hmem_dω_a⟩ =
      IntegralForm.rightMul hc (Θ (p + 1) hp ⟨d ω'.1, hmem_dω⟩) a :=
    (hbi (p + 1) hp).2 ⟨d ω'.1, hmem_dω⟩ a
  have hway1 : Θ (p + 1) hp ⟨d (ω'.1 * ι a), hmem_dωa⟩ =
      IntegralForm.rightMul hc (Θ (p + 1) hp ⟨d ω'.1, hmem_dω⟩) a +
        ((p : ℤ).negOnePow : ℤ) • Θ (p + 1) hp ⟨ω'.1 * d (ι a), hmem_ω_da⟩ := by
    rw [hleib, map_add, map_zsmul, hR_dω]
  have hway2_rhs : IntegralForm.castEquiv (by omega : n - p = (n - (p + 1)) + 1)
      (Θ p hp_lt.le ⟨ω'.1 * ι a, hmem_ωa⟩) =
      IntegralForm.wedgeAct (by omega : 0 + ((n - (p + 1)) + 1) = n - p)
        (Θ p hp_lt.le ω') ⟨ι a, ι_mem_degZero hc a⟩ := by
    rw [(hbi p hp_lt.le).2 ω' a]
    ext η
    simp only [IntegralForm.castEquiv_apply, IntegralForm.wedgeAct_apply,
      IntegralForm.rightMul_apply]
  have hway2 := hcomm p hp_lt ⟨ω'.1 * ι a, hmem_ωa⟩
  rw [hway2_rhs, Divergence.higherDivergence_wedgeAct nab
    (r := n - p) (m := 0) (n := n - (p + 1)) (by omega)] at hway2
  have hleft_match : Θ (p + 1) hp ⟨d ω'.1, hmem_dω⟩ =
      Divergence.higherDivergence nab (n - (p + 1))
        (IntegralForm.castEquiv (by omega : n - p = (n - (p + 1)) + 1) (Θ p hp_lt.le ω')) :=
    hcomm p hp_lt ω'
  have hterm1 : IntegralForm.rightMul hc (Θ (p + 1) hp ⟨d ω'.1, hmem_dω⟩) a =
      IntegralForm.wedgeAct (rfl : 0 + (n - (p + 1)) = 0 + (n - (p + 1)))
        (Divergence.higherDivergence nab (0 + (n - (p + 1)))
          (IntegralForm.castEquiv (by omega : n - p = (0 + (n - (p + 1))) + 1)
            (Θ p hp_lt.le ω')))
        ⟨ι a, ι_mem_degZero hc a⟩ := by
    rw [hleft_match]
    ext η
    simp only [IntegralForm.rightMul_apply, IntegralForm.wedgeAct_apply]
    have hcast : IntegralForm.castEquiv (by omega : n - p = (0 + (n - (p + 1))) + 1)
        (Θ p hp_lt.le ω') =
        IntegralForm.castEquiv (congrArg (· + 1) (Nat.zero_add (n - (p + 1))).symm)
          (IntegralForm.castEquiv (by omega : n - p = (n - (p + 1)) + 1)
            (Θ p hp_lt.le ω')) := by
      ext ξ; simp [IntegralForm.castEquiv_apply]
    rw [hcast, higherDivergence_cast nab (Nat.zero_add (n - (p + 1))).symm]
  have hterm2 : IntegralForm.wedgeAct (by omega : (0 + 1) + (n - (p + 1)) = n - p)
      (Θ p hp_lt.le ω')
      ⟨d (ι a), by simpa using hc.toIsDGAlgebra.map_mem (ι_mem_degZero hc a)⟩ =
      IntegralForm.wedgeAct (by omega : 1 + (n - (p + 1)) = n - p)
        (Θ p hp_lt.le ω') ⟨d (ι a), d_ι_mem_degOne hc a⟩ := by
    ext η
    simp only [IntegralForm.wedgeAct_apply]
  have heq : ((p : ℤ).negOnePow : ℤ) • Θ (p + 1) hp ⟨ω'.1 * d (ι a), hmem_ω_da⟩ =
      ((((0 : ℕ) + (n - (p + 1) : ℕ) : ℤ).negOnePow : ℤ)) •
        IntegralForm.wedgeAct (by omega : 1 + (n - (p + 1)) = n - p)
          (Θ p hp_lt.le ω') ⟨d (ι a), d_ι_mem_degOne hc a⟩ := by
    have heq_full := hway1.symm.trans hway2
    rw [hterm1, hterm2] at heq_full
    exact add_left_cancel heq_full
  have hcalc : Θ (p + 1) hp ⟨ω'.1 * d (ι a), hmem_ω_da⟩ =
      ((p : ℤ).negOnePow : ℤ) • (((((0 : ℕ) + (n - (p + 1) : ℕ) : ℤ).negOnePow : ℤ)) •
        IntegralForm.wedgeAct (by omega : 1 + (n - (p + 1)) = n - p)
          (Θ p hp_lt.le ω') ⟨d (ι a), d_ι_mem_degOne hc a⟩) := by
    rw [← heq, negOnePow_sq_zsmul]
  rw [hcalc, ← mul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have hexp : (p : ℤ) + ((0 : ℕ) + (n - (p + 1) : ℕ) : ℤ) = ((n : ℤ) - 1) := by omega
  rw [hexp]

private lemma integrable_one_to_two {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ}
    (nab : Divergence hc) (ν : A ≃ₐ[k] A)
    (Θ : ∀ m : ℕ, m ≤ n → (𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m)))
    (hbi : ∀ (m : ℕ) (hm : m ≤ n), IsTwistedBimoduleEquiv hc ν (Θ m hm))
    (hcomm : ∀ (m : ℕ) (hm : m < n) (x : 𝒜 m),
      Θ (m + 1) hm ⟨d x.1, by simpa using hc.toIsDGAlgebra.map_mem x.2⟩ =
        Divergence.higherDivergence nab (n - (m + 1))
          (IntegralForm.castEquiv (by omega : n - m = (n - (m + 1)) + 1) (Θ m hm.le x))) :
    ∀ (q p : ℕ) (hpq : p + q ≤ n) (ω' : 𝒜 p) (ω'' : 𝒜 q),
      Θ (p + q) hpq ⟨ω'.1 * ω''.1, by
          rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω'.2 ω''.2⟩ =
        ((((n : ℤ) - 1) * (q : ℤ)).negOnePow : ℤ) •
          IntegralForm.wedgeAct (by omega : q + (n - (p + q)) = n - p)
            (Θ p (by omega) ω') ω'' := by
  intro q
  induction q with
  | zero =>
    intro p hpq ω' ω''
    obtain ⟨a, ha⟩ := exists_ι_eq_of_mem_degZero hc ω''.2
    have hω'' : ω'' = ⟨ι a, ι_mem_degZero hc a⟩ := Subtype.ext ha.symm
    subst hω''
    have hcast : Θ (p + 0) hpq ⟨ω'.1 * ι a, by
        simpa only [Nat.cast_zero, add_zero] using
          SetLike.mul_mem_graded ω'.2 (ι_mem_degZero hc a)⟩ =
        Θ p (by omega) ⟨ω'.1 * ι a, by
          simpa only [add_zero] using SetLike.mul_mem_graded ω'.2 (ι_mem_degZero hc a)⟩ := rfl
    rw [hcast, (hbi p (by omega)).2 ω' a]
    simp only [Nat.cast_zero, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    ext η
    simp only [IntegralForm.rightMul_apply, IntegralForm.wedgeAct_apply]
  | succ q ih =>
    intro p hpq ω' ω''
    have hmem_den : ω''.1 ∈ densitySubmodule ι d (q + 1) := by
      rw [← hc.dense (q + 1)]; exact ω''.2
    rw [densitySubmodule_def] at hmem_den
    have hP : ∀ y ∈ Submodule.span k { x : Ω | ∃ (a : A) (b : Fin (q + 1) → A),
        x = ι a * (List.ofFn fun i ↦ d (ι (b i))).prod }, ∀ (hy : y ∈ 𝒜 ↑(q + 1)),
        Θ (p + (q + 1)) hpq ⟨ω'.1 * y, by
            simpa only [Nat.cast_add, Nat.cast_one] using SetLike.mul_mem_graded ω'.2 hy⟩ =
          ((((n : ℤ) - 1) * ((q + 1 : ℕ) : ℤ)).negOnePow : ℤ) •
            IntegralForm.wedgeAct (by omega : (q + 1) + (n - (p + (q + 1))) = n - p)
              (Θ p (by omega) ω') ⟨y, hy⟩ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, b, rfl⟩
        intro hz_mem
        let b_init : Fin q → A := fun i ↦ b (Fin.castSucc i)
        let last_b : A := b (Fin.last q)
        let w : Ω := ι a * (List.ofFn fun i : Fin q ↦ d (ι (b_init i))).prod
        have hw_mem : w ∈ 𝒜 ↑q := by
          rw [hc.dense q, densitySubmodule_def]
          exact Submodule.subset_span ⟨a, b_init, rfl⟩
        have hlist : (List.ofFn fun i : Fin (q + 1) ↦ d (ι (b i))).prod =
            (List.ofFn fun i : Fin q ↦ d (ι (b_init i))).prod * d (ι last_b) := by
          rw [List.ofFn_succ', List.prod_concat]
        have hz_eq : ι a * (List.ofFn fun i : Fin (q + 1) ↦ d (ι (b i))).prod =
            w * d (ι last_b) := by
          simp only [w, hlist, mul_assoc]
        have hωw_mem : ω'.1 * w ∈ 𝒜 ↑(p + q) := by
          rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω'.2 hw_mem
        have hωwd_mem : (ω'.1 * w) * d (ι last_b) ∈ 𝒜 ↑((p + q) + 1) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact SetLike.mul_mem_graded hωw_mem (d_ι_mem_degOne hc last_b)
        have hωz_eq : (⟨ω'.1 * (ι a * (List.ofFn fun i : Fin (q + 1) ↦ d (ι (b i))).prod), by
            simpa only [Nat.cast_add, Nat.cast_one] using
              SetLike.mul_mem_graded ω'.2 hz_mem⟩ : 𝒜 (p + (q + 1))) =
            ⟨(ω'.1 * w) * d (ι last_b), hωwd_mem⟩ := Subtype.ext (by simp only [hz_eq, mul_assoc])
        have hstep1 := integrable_step_one hc nab ν Θ hbi hcomm (p := p + q) (by omega)
          ⟨ω'.1 * w, hωw_mem⟩ last_b
        have hstep2 := ih p (by omega) ω' ⟨w, hw_mem⟩
        have hwa_eq : IntegralForm.wedgeAct (by omega : 1 + (n - (p + q + 1)) = n - (p + q))
            (Θ (p + q) (by omega) ⟨ω'.1 * w, hωw_mem⟩)
            ⟨d (ι last_b), d_ι_mem_degOne hc last_b⟩ =
            ((((n : ℤ) - 1) * (q : ℤ)).negOnePow : ℤ) •
              IntegralForm.wedgeAct (by omega : (q + 1) + (n - (p + (q + 1))) = n - p)
                (Θ p (by omega) ω') ⟨ι a * (List.ofFn fun i ↦ d (ι (b i))).prod, hz_mem⟩ := by
          rw [hstep2, wedgeAct_zsmul_left]
          congr 1
          ext η
          simp only [IntegralForm.wedgeAct_apply]
          exact (Θ p (by omega) ω').congr_val (by simp only [hz_eq, mul_assoc])
        have hcast_lhs : Θ (p + (q + 1)) hpq
            ⟨ω'.1 * (ι a * (List.ofFn fun i : Fin (q + 1) ↦ d (ι (b i))).prod), by
              simpa only [Nat.cast_add, Nat.cast_one] using
                SetLike.mul_mem_graded ω'.2 hz_mem⟩ =
            Θ ((p + q) + 1) (by omega) ⟨(ω'.1 * w) * d (ι last_b), hωwd_mem⟩ :=
          congrArg (Θ (p + (q + 1)) hpq) hωz_eq
        rw [hcast_lhs, hstep1, hwa_eq, ← mul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        have hexp : ((n : ℤ) - 1) + ((n : ℤ) - 1) * (q : ℤ) =
            ((n : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp]
      | zero =>
        intro hy0
        have h1 : (⟨ω'.1 * 0, by
            simpa only [Nat.cast_add, Nat.cast_one] using
              SetLike.mul_mem_graded ω'.2 hy0⟩ : 𝒜 (p + (q + 1))) = 0 := Subtype.ext (by simp)
        have h2 : (⟨0, hy0⟩ : 𝒜 (q + 1)) = 0 := rfl
        rw [h1, map_zero, h2]
        ext η
        simp only [IntegralForm.zero_apply, IntegralForm.zsmul_apply, IntegralForm.wedgeAct_apply]
        have hdeg : (↑(n - p) : ℤ) = ↑(q + 1) + ↑(n - (p + (q + 1))) := by
          rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
        have h0_mem : (0 : Ω) * η.1 ∈ 𝒜 ↑(n - p) := by
          rw [hdeg]; exact SetLike.mul_mem_graded hy0 η.2
        have h0 : (⟨(0 : 𝒜 (q + 1)).1 * η.1, by
            rw [Submodule.coe_zero]; exact h0_mem⟩ : 𝒜 ↑(n - p)) = 0 := Subtype.ext (by simp)
        rw [h0, IntegralForm.map_zero, smul_zero]
      | add y₁ y₂ hy₁_den hy₂_den ih₁ ih₂ =>
        intro hy12
        have hy₁ : y₁ ∈ 𝒜 ↑(q + 1) := by
          rw [hc.dense (q + 1), densitySubmodule_def]; exact hy₁_den
        have hy₂ : y₂ ∈ 𝒜 ↑(q + 1) := by
          rw [hc.dense (q + 1), densitySubmodule_def]; exact hy₂_den
        have hsum1 : (⟨ω'.1 * (y₁ + y₂), by
            simpa only [Nat.cast_add, Nat.cast_one] using
              SetLike.mul_mem_graded ω'.2 hy12⟩ : 𝒜 (p + (q + 1))) =
            ⟨ω'.1 * y₁, by
              simpa only [Nat.cast_add, Nat.cast_one] using
                SetLike.mul_mem_graded ω'.2 hy₁⟩ +
            ⟨ω'.1 * y₂, by
              simpa only [Nat.cast_add, Nat.cast_one] using
                SetLike.mul_mem_graded ω'.2 hy₂⟩ :=
          Subtype.ext (by simp [mul_add])
        have hsum2 : (⟨y₁ + y₂, hy12⟩ : 𝒜 (q + 1)) = ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
        rw [hsum1, map_add, ih₁ hy₁, ih₂ hy₂, hsum2, IntegralForm.wedgeAct_add_right, zsmul_add]
      | smul c y hy_den ih_y =>
        intro hcy
        have hy : y ∈ 𝒜 ↑(q + 1) := by
          rw [hc.dense (q + 1), densitySubmodule_def]; exact hy_den
        have hsm1 : (⟨ω'.1 * (c • y), by
            simpa only [Nat.cast_add, Nat.cast_one] using
              SetLike.mul_mem_graded ω'.2 hcy⟩ : 𝒜 (p + (q + 1))) =
            c • ⟨ω'.1 * y, by
              simpa only [Nat.cast_add, Nat.cast_one] using
                SetLike.mul_mem_graded ω'.2 hy⟩ :=
          Subtype.ext (by simp [Algebra.mul_smul_comm])
        have hsm2 : (⟨c • y, hcy⟩ : 𝒜 (q + 1)) = c • ⟨y, hy⟩ := rfl
        rw [hsm1, map_smul, ih_y hy, hsm2]
        ext η
        simp only [IntegralForm.smul_apply, IntegralForm.zsmul_apply, IntegralForm.wedgeAct_apply]
        have hdeg : (↑(n - p) : ℤ) = ↑(q + 1) + ↑(n - (p + (q + 1))) := by
          rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
        have hcy_mem : (c • (⟨y, hy⟩ : 𝒜 (q + 1))).1 * η.1 ∈ 𝒜 ↑(n - p) := by
          rw [hdeg]; exact SetLike.mul_mem_graded hcy η.2
        have hyη_mem : y * η.1 ∈ 𝒜 ↑(n - p) := by
          rw [hdeg]; exact SetLike.mul_mem_graded hy η.2
        have hsm3 : (⟨(c • (⟨y, hy⟩ : 𝒜 (q + 1))).1 * η.1, hcy_mem⟩ : 𝒜 ↑(n - p)) =
            c • ⟨y * η.1, hyη_mem⟩ :=
          Subtype.ext (by simp [Algebra.smul_mul_assoc])
        rw [hsm3, IntegralForm.map_smul hc, smul_comm]
    exact hP ω''.1 hmem_den ω''.2

private lemma wedgeAct_top_bijective {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) :
    Function.Bijective (fun ω' : 𝒜 n ↦
      IntegralForm.wedgeAct (by omega : n + (n - n) = n) (piVolumeIntegralForm hc hω) ω') := by
  have hsub : ∀ ω' : 𝒜 n, IntegralForm.castEquiv (Nat.sub_self n)
      (IntegralForm.wedgeAct (by omega : n + (n - n) = n) (piVolumeIntegralForm hc hω) ω') =
      (IntegralForm.zeroEquiv hc).symm (piVolume hω ω') := by
    intro ω'
    ext η
    have hη0 : η.1 ∈ 𝒜 0 := by simp
    obtain ⟨b, hb⟩ := exists_ι_eq_of_mem_degZero hc hη0
    have hη : η = ⟨ι b, ι_mem_degZero hc b⟩ := Subtype.ext hb.symm
    rw [hη, IntegralForm.castEquiv_apply, IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply,
      IntegralForm.zeroEquiv_symm_apply]
    exact piVolume_mul_right hω ω' b _
  have heq : (IntegralForm.castEquiv (Nat.sub_self n)) ∘ (fun ω' : 𝒜 n ↦
      IntegralForm.wedgeAct (by omega : n + (n - n) = n) (piVolumeIntegralForm hc hω) ω') =
      (IntegralForm.zeroEquiv hc).symm ∘ piVolume hω := funext hsub
  have hcomp : Function.Bijective ((IntegralForm.castEquiv (Nat.sub_self n)) ∘
      (fun ω' : 𝒜 n ↦ IntegralForm.wedgeAct (by omega : n + (n - n) = n)
        (piVolumeIntegralForm hc hω) ω')) := by
    rw [heq]
    refine Function.Bijective.comp (IntegralForm.zeroEquiv hc).symm.bijective ?_
    refine ⟨piVolume_injective hω, fun a ↦ ⟨⟨ω * ι a, by
      simpa only [add_zero] using SetLike.mul_mem_graded hω.mem (ι_mem_degZero hc a)⟩,
      piVolume_mul_ι hc hω a⟩⟩
  exact (Function.Bijective.of_comp_iff' (IntegralForm.castEquiv (Nat.sub_self n)).bijective _).mp
    hcomp

private lemma tfae_three_to_four {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} :
    (∃ (ν : A ≃ₐ[k] A) (ϑ : IntegralForm ι 𝒜 n),
      (∀ (a : A) (x : 𝒜 n), ϑ ⟨ι a * x.1, by
          simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) x.2⟩ =
          ν a * ϑ x) ∧
      (∀ (m : ℕ) (_hm : m ≤ n), Function.Bijective (fun ω' : 𝒜 m ↦
        IntegralForm.wedgeAct (by omega : m + (n - m) = n) ϑ ω'))) →
    ∃ (ω : Ω) (hω : IsVolumeForm ι 𝒜 n ω),
      ∀ (m : ℕ) (_hm : m < n), Function.Bijective (fun ω' : 𝒜 m ↦
        IntegralForm.wedgeAct (by omega : m + (n - m) = n) (piVolumeIntegralForm hc hω) ω') := by
  rintro ⟨ν, ϑ, hν, hbij⟩
  have hϑ_bij : Function.Bijective (ϑ : 𝒜 n → A) := by
    have hsub : (ϑ : 𝒜 n → A) = IntegralForm.zeroEquiv hc ∘
        IntegralForm.castEquiv (Nat.sub_self n) ∘
        (fun ω' : 𝒜 n ↦ IntegralForm.wedgeAct (by omega : n + (n - n) = n) ϑ ω') := by
      ext η
      simp only [Function.comp_apply, IntegralForm.zeroEquiv_apply, IntegralForm.castEquiv_apply,
        IntegralForm.wedgeAct_apply]
      exact ϑ.congr_val (mul_one _).symm
    rw [hsub]
    exact (IntegralForm.zeroEquiv hc).bijective.comp
      ((IntegralForm.castEquiv (Nat.sub_self n)).bijective.comp (hbij n le_rfl))
  obtain ⟨ω₀, hω₀⟩ := hϑ_bij.2 1
  have hvol : IsVolumeForm ι 𝒜 n ω₀.1 :=
    { mem := ω₀.2
      right_free := fun η hη ↦ by
        refine ⟨ϑ ⟨η, hη⟩, ?_, fun b hb ↦ ?_⟩
        · dsimp only
          have hmem : ω₀.1 * ι (ϑ ⟨η, hη⟩) ∈ 𝒜 n := by
            simpa only [add_zero] using SetLike.mul_mem_graded ω₀.2 (ι_mem_degZero hc _)
          have hval := ϑ.map_mul_right ω₀ (ϑ ⟨η, hη⟩) hmem
          rw [hω₀, one_mul] at hval
          exact congrArg Subtype.val (hϑ_bij.1 hval.symm)
        · have hmem : ω₀.1 * ι b ∈ 𝒜 n := by
            simpa only [add_zero] using SetLike.mul_mem_graded ω₀.2 (ι_mem_degZero hc b)
          have hval := congrArg ϑ (Subtype.ext hb : (⟨η, hη⟩ : 𝒜 n) = ⟨ω₀.1 * ι b, hmem⟩)
          rw [ϑ.map_mul_right ω₀ b hmem, hω₀, one_mul] at hval
          exact hval.symm
      left_free := fun η hη ↦ by
        refine ⟨ν.symm (ϑ ⟨η, hη⟩), ?_, fun b hb ↦ ?_⟩
        · dsimp only
          have hmem : ι (ν.symm (ϑ ⟨η, hη⟩)) * ω₀.1 ∈ 𝒜 n := by
            simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc _) ω₀.2
          have hval := hν (ν.symm (ϑ ⟨η, hη⟩)) ω₀
          rw [AlgEquiv.apply_symm_apply, hω₀, mul_one] at hval
          exact congrArg Subtype.val (hϑ_bij.1 hval.symm)
        · have hmem : ι b * ω₀.1 ∈ 𝒜 n := by
            simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc b) ω₀.2
          have hval := congrArg ϑ (Subtype.ext hb : (⟨η, hη⟩ : 𝒜 n) = ⟨ι b * ω₀.1, hmem⟩)
          rw [hν b ω₀, hω₀, mul_one] at hval
          exact ν.injective (by simpa [AlgEquiv.apply_symm_apply] using hval.symm) }
  have hpi_eq : piVolumeIntegralForm hc hvol = ϑ := by
    ext η
    simp only [piVolumeIntegralForm_apply]
    have hη := mul_ι_piVolume hvol η
    have hmem : ω₀.1 * ι (piVolume hvol η) ∈ 𝒜 n := by
      simpa only [add_zero] using SetLike.mul_mem_graded ω₀.2 (ι_mem_degZero hc _)
    have heq : η = ⟨ω₀.1 * ι (piVolume hvol η), hmem⟩ := Subtype.ext hη.symm
    calc piVolume hvol η = 1 * piVolume hvol η := (one_mul _).symm
      _ = ϑ ω₀ * piVolume hvol η := by rw [hω₀]
      _ = ϑ ⟨ω₀.1 * ι (piVolume hvol η), hmem⟩ := (ϑ.map_mul_right ω₀ _ hmem).symm
      _ = ϑ η := by rw [← heq]
  refine ⟨ω₀.1, hvol, fun m hm ↦ ?_⟩
  rw [hpi_eq]
  exact hbij m hm.le

private lemma tfae_four_to_one {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (hn : HasDimension 𝒜 n) :
    (∃ (ω : Ω) (hω : IsVolumeForm ι 𝒜 n ω),
      ∀ (m : ℕ) (_hm : m < n), Function.Bijective (fun ω' : 𝒜 m ↦
        IntegralForm.wedgeAct (by omega : m + (n - m) = n) (piVolumeIntegralForm hc hω) ω')) →
    IsIntegrable hc n := by
  rintro ⟨ω, hω, hbij_lt⟩
  have hbij : ∀ (m : ℕ) (_hm : m ≤ n), Function.Bijective (fun ω' : 𝒜 m ↦
      IntegralForm.wedgeAct (by omega : m + (n - m) = n) (piVolumeIntegralForm hc hω) ω') := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact hbij_lt m hlt
    · exact wedgeAct_top_bijective hc hω
  let ellMap : ∀ (m : ℕ) (hm : m ≤ n), 𝒜 m →ₗ[k] IntegralForm ι 𝒜 (n - m) := fun m hm ↦
    { toFun := fun ω' ↦
        IntegralForm.wedgeAct (by omega : m + (n - m) = n) (piVolumeIntegralForm hc hω) ω'
      map_add' := fun ω₁ ω₂ ↦ IntegralForm.wedgeAct_add_right _ _ _ _
      map_smul' := fun c ω' ↦ by
        ext η
        simp only [RingHom.id_apply, IntegralForm.smul_apply, IntegralForm.wedgeAct_apply,
          piVolumeIntegralForm_apply]
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by
          rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
        have hc_mem : (c • ω').1 * η.1 ∈ 𝒜 ↑n := by
          rw [hdeg]; exact SetLike.mul_mem_graded (c • ω').2 η.2
        have hω_mem : ω'.1 * η.1 ∈ 𝒜 ↑n := by
          rw [hdeg]; exact SetLike.mul_mem_graded ω'.2 η.2
        have hsm : (⟨(c • ω').1 * η.1, hc_mem⟩ : 𝒜 n) = c • ⟨ω'.1 * η.1, hω_mem⟩ :=
          Subtype.ext (by simp [Algebra.smul_mul_assoc])
        rw [hsm, piVolume_smul] }
  let ellEquiv : ∀ (m : ℕ) (hm : m ≤ n), 𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m) := fun m hm ↦
    LinearEquiv.ofBijective (ellMap m hm) (hbij m hm)
  let Θ : ∀ (m : ℕ) (hm : m ≤ n), 𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m) := fun m hm ↦
    { toFun := fun ω' ↦
        ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • ellEquiv m hm ω'
      invFun := fun φ ↦
        (ellEquiv m hm).symm
          (((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • φ)
      left_inv := fun ω' ↦ by simp only [negOnePow_sq_zsmul, LinearEquiv.symm_apply_apply]
      right_inv := fun φ ↦ by simp only [LinearEquiv.apply_symm_apply, negOnePow_sq_zsmul]
      map_add' := fun ω₁ ω₂ ↦ by simp only [map_add, zsmul_add]
      map_smul' := fun c ω' ↦ by
        ext ξ
        simp only [RingHom.id_apply, IntegralForm.smul_apply, IntegralForm.zsmul_apply]
        rw [(ellEquiv m hm).map_smul, IntegralForm.smul_apply, smul_comm] }
  have hΘ_apply : ∀ (m : ℕ) (hm : m ≤ n) (x : 𝒜 m) (η : 𝒜 ↑(n - m))
      (hmem : x.1 * η.1 ∈ 𝒜 ↑n := by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by
          rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 η.2),
      Θ m hm x η =
        ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) •
          piVolume hω ⟨x.1 * η.1, hmem⟩ :=
    fun m hm x η hmem ↦ by
      change ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) •
          ((ellEquiv m hm x) η) = _
      dsimp only [ellEquiv]
      rw [LinearEquiv.ofBijective_apply]
      simp only [ellMap, LinearMap.coe_mk, AddHom.coe_mk, IntegralForm.wedgeAct_apply,
        piVolumeIntegralForm_apply]
  have hbi : ∀ (m : ℕ) (hm : m ≤ n), IsTwistedBimoduleEquiv hc (nuVolume hc hω) (Θ m hm) := by
    intro m hm
    have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by
      rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
    constructor
    · intro a x
      ext η
      have hmem : x.1 * η.1 ∈ 𝒜 ↑n := by rw [hdeg]; exact SetLike.mul_mem_graded x.2 η.2
      have hax : ι a * x.1 ∈ 𝒜 ↑m := by
        simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) x.2
      have hmem1 : (ι a * x.1) * η.1 ∈ 𝒜 ↑n := by
        rw [hdeg]; exact SetLike.mul_mem_graded hax η.2
      have hmem2 : ι a * (x.1 * η.1) ∈ 𝒜 ↑n := by
        simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) hmem
      rw [IntegralForm.leftMul_apply, hΘ_apply m hm _ η hmem1, hΘ_apply m hm x η hmem]
      have heq : (⟨(ι a * x.1) * η.1, hmem1⟩ : 𝒜 n) = ⟨ι a * (x.1 * η.1), hmem2⟩ :=
        Subtype.ext (mul_assoc _ _ _)
      rw [heq, piVolume_mul_left hc hω a ⟨x.1 * η.1, hmem⟩ hmem2, mul_smul_comm]
    · intro x a
      ext η
      have hxa : x.1 * ι a ∈ 𝒜 ↑m := by
        simpa only [add_zero] using SetLike.mul_mem_graded x.2 (ι_mem_degZero hc a)
      have haη : ι a * η.1 ∈ 𝒜 ↑(n - m) := by
        simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) η.2
      have hmem1 : (x.1 * ι a) * η.1 ∈ 𝒜 ↑n := by
        rw [hdeg]; exact SetLike.mul_mem_graded hxa η.2
      have hmem2 : x.1 * (ι a * η.1) ∈ 𝒜 ↑n := by
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 haη
      rw [IntegralForm.rightMul_apply, hΘ_apply m hm _ η hmem1,
        hΘ_apply m hm x ⟨ι a * η.1, haη⟩ hmem2]
      exact congrArg (fun z ↦ ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • z)
        (congrArg (piVolume hω) (Subtype.ext (mul_assoc _ _ _)))
  cases n with
  | zero =>
    have hA1 : 𝒜 1 = ⊥ := hn.vanish 1 Nat.zero_lt_one
    let nab : Divergence hc :=
      { toLinearMap := 0
        leibniz' := fun φ a ↦ by
          have hd0 : d (ι a) = 0 := by
            have hmem := d_ι_mem_degOne hc a
            rw [hA1, Submodule.mem_bot] at hmem
            exact hmem
          have h0 : (⟨d (ι a), d_ι_mem_degOne hc a⟩ : 𝒜 1) = 0 := Subtype.ext hd0
          simp [h0] }
    exact ⟨nab, nuVolume hc hω, Θ, hbi, fun m hm _ ↦ by omega⟩
  | succ n' =>
    let n1 : ℕ := n' + 1
    let dTop : 𝒜 n' →ₗ[k] 𝒜 n1 :=
      { toFun := fun η ↦ ⟨d η.1, by simpa [n1] using hc.toIsDGAlgebra.map_mem η.2⟩
        map_add' := fun η₁ η₂ ↦ Subtype.ext (map_add d η₁.1 η₂.1)
        map_smul' := fun c η ↦ Subtype.ext (map_smul d c η.1) }
    let piLin : 𝒜 n1 →ₗ[k] A :=
      { toFun := piVolume hω
        map_add' := piVolume_add hω
        map_smul' := piVolume_smul hω }
    let Θnm1 : 𝒜 n' ≃ₗ[k] IntegralForm ι 𝒜 1 :=
      (Θ n' (Nat.le_succ n')).trans (IntegralForm.castEquiv (by omega : n1 - n' = 1))
    let nabMap : IntegralForm ι 𝒜 1 →ₗ[k] A := piLin ∘ₗ dTop ∘ₗ Θnm1.symm.toLinearMap
    let nab : Divergence hc :=
      { toLinearMap := nabMap
        leibniz' := fun φ a ↦ by
          let η : 𝒜 n' := Θnm1.symm φ
          have hη_eq : Θnm1 η = φ := Θnm1.apply_symm_apply φ
          have hright : Θnm1 ⟨η.1 * ι a, by
              simpa only [add_zero] using SetLike.mul_mem_graded η.2 (ι_mem_degZero hc a)⟩ =
              IntegralForm.rightMul hc φ a := by
            have hR := (hbi n' (Nat.le_succ n')).2 η a
            ext ξ
            have hRξ := congrArg (fun ψ ↦ ψ ⟨ξ.1, by
              have : 1 = n1 - n' := by omega
              exact this ▸ ξ.2⟩) hR
            rw [IntegralForm.rightMul_apply] at hRξ
            have h1eq : (↑(1 : ℕ) : ℤ) = ↑(n1 - n') := by omega
            have h1 : (Θnm1 ⟨η.1 * ι a, by
                simpa only [add_zero] using SetLike.mul_mem_graded η.2 (ι_mem_degZero hc a)⟩) ξ =
                (Θ n' (Nat.le_succ n') ⟨η.1 * ι a, by
                  simpa only [add_zero] using SetLike.mul_mem_graded η.2 (ι_mem_degZero hc a)⟩)
                  ⟨ξ.1, h1eq ▸ ξ.2⟩ := by
              dsimp only [Θnm1]
              rw [LinearEquiv.trans_apply, IntegralForm.castEquiv_apply]
            have h2 : φ ⟨ι a * ξ.1, by
                simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) ξ.2⟩ =
                (Θ n' (Nat.le_succ n') η) ⟨ι a * ξ.1, h1eq ▸ (by
                  simpa only [zero_add] using
                    SetLike.mul_mem_graded (ι_mem_degZero hc a) ξ.2)⟩ := by
              rw [← hη_eq]
              dsimp only [Θnm1]
              rw [LinearEquiv.trans_apply, IntegralForm.castEquiv_apply]
            rw [IntegralForm.rightMul_apply, h1, h2, hRξ]
          have hsymm_right : Θnm1.symm (IntegralForm.rightMul hc φ a) =
              ⟨η.1 * ι a, by
                simpa only [add_zero] using SetLike.mul_mem_graded η.2 (ι_mem_degZero hc a)⟩ := by
            rw [← hright, LinearEquiv.symm_apply_apply]
          have hleib_η : d (η.1 * ι a) =
              d η.1 * ι a + ((n' : ℤ).negOnePow : ℤ) • (η.1 * d (ι a)) := by
            simpa [Units.smul_def] using hc.toIsDGAlgebra.leibniz η.2 (ι a)
          have hda_mem : η.1 * d (ι a) ∈ 𝒜 n1 := by
            rw [Nat.cast_add, Nat.cast_one]
            exact SetLike.mul_mem_graded η.2 (d_ι_mem_degOne hc a)
          have hdη_mem : d η.1 ∈ 𝒜 n1 := by
            simpa [n1] using hc.toIsDGAlgebra.map_mem η.2
          have hdη_a_mem : d η.1 * ι a ∈ 𝒜 n1 := by
            simpa only [add_zero] using SetLike.mul_mem_graded hdη_mem (ι_mem_degZero hc a)
          change piLin (dTop (Θnm1.symm (IntegralForm.rightMul hc φ a))) =
            piLin (dTop η) * a + φ ⟨d (ι a), d_ι_mem_degOne hc a⟩
          rw [hsymm_right]
          have hd_split : dTop ⟨η.1 * ι a, by
              simpa only [add_zero] using SetLike.mul_mem_graded η.2 (ι_mem_degZero hc a)⟩ =
              ⟨d η.1 * ι a, hdη_a_mem⟩ +
                ((n' : ℤ).negOnePow : ℤ) • ⟨η.1 * d (ι a), hda_mem⟩ :=
            Subtype.ext hleib_η
          rw [hd_split, map_add, map_zsmul]
          have h1 : piLin ⟨d η.1 * ι a, hdη_a_mem⟩ = piLin (dTop η) * a :=
            piVolume_mul_right hω (dTop η) a hdη_a_mem
          have h2 : φ ⟨d (ι a), d_ι_mem_degOne hc a⟩ =
              ((n' : ℤ).negOnePow : ℤ) • piVolume hω ⟨η.1 * d (ι a), hda_mem⟩ := by
            rw [← hη_eq]
            dsimp only [Θnm1]
            rw [LinearEquiv.trans_apply, IntegralForm.castEquiv_apply,
              hΘ_apply n' (Nat.le_succ n') η ⟨d (ι a), _⟩ hda_mem]
            have hexp : ((n1 : ℤ) - 1) * ((n1 - n' : ℕ) : ℤ) = (n' : ℤ) := by
              have h1 : n1 - n' = 1 := by omega
              rw [h1, Nat.cast_one, mul_one]; omega
            rw [hexp]
          rw [h1, h2]
          rfl }
    refine ⟨nab, nuVolume hc hω, Θ, hbi, fun m hm x ↦ ?_⟩
    ext η
    rw [Divergence.higherDivergence_apply]
    have hxη_mem : x.1 * η.1 ∈ 𝒜 ↑n' := by
      have hdeg : (↑n' : ℤ) = ↑m + ↑(n1 - (m + 1)) := by omega
      rw [hdeg]; exact SetLike.mul_mem_graded x.2 η.2
    have hwedge_eq : IntegralForm.wedgeAct (rfl : (n1 - (m + 1)) + 1 = (n1 - (m + 1)) + 1)
        (IntegralForm.castEquiv (by omega : n1 - m = (n1 - (m + 1)) + 1)
          (Θ m hm.le x)) η =
        ((((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ)).negOnePow : ℤ) •
          Θnm1 ⟨x.1 * η.1, hxη_mem⟩ := by
      ext ξ
      have hdeg1 : (↑n1 : ℤ) = ↑m + ↑(n1 - m) := by
        rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
      have hmem_lhs : x.1 * (η.1 * ξ.1) ∈ 𝒜 ↑n1 := by
        rw [hdeg1]
        exact SetLike.mul_mem_graded x.2 (by
          have hdeg2 : (↑(n1 - m) : ℤ) = ↑(n1 - (m + 1)) + 1 := by omega
          rw [hdeg2]; exact SetLike.mul_mem_graded η.2 ξ.2)
      have hmem_rhs : (x.1 * η.1) * ξ.1 ∈ 𝒜 ↑n1 := by
        have hdeg3 : (↑n1 : ℤ) = ↑n' + 1 := by omega
        rw [hdeg3]; exact SetLike.mul_mem_graded hxη_mem ξ.2
      rw [IntegralForm.wedgeAct_apply, IntegralForm.castEquiv_apply,
        hΘ_apply m hm.le x ⟨η.1 * ξ.1, _⟩ hmem_lhs, IntegralForm.zsmul_apply]
      dsimp only [Θnm1]
      rw [LinearEquiv.trans_apply, IntegralForm.castEquiv_apply,
        hΘ_apply n' (Nat.le_succ n') ⟨x.1 * η.1, hxη_mem⟩ ⟨ξ.1, _⟩ hmem_rhs]
      have heq_elem : (⟨x.1 * (η.1 * ξ.1), hmem_lhs⟩ : 𝒜 n1) = ⟨(x.1 * η.1) * ξ.1, hmem_rhs⟩ :=
        Subtype.ext (mul_assoc _ _ _).symm
      rw [heq_elem, ← mul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      have hexp : ((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ) +
          ((n1 : ℤ) - 1) * ((n1 - n' : ℕ) : ℤ) =
          ((n1 : ℤ) - 1) * ((n1 - m : ℕ) : ℤ) := by
        have h1 : (n1 - (m + 1) : ℕ) + (n1 - n' : ℕ) = n1 - m := by omega
        rw [← mul_add, ← Nat.cast_add, h1]
      rw [hexp]
    have hdxη_all : d (x.1 * η.1) ∈ 𝒜 ↑n1 := by
      have h1 := hc.toIsDGAlgebra.map_mem hxη_mem
      have : (↑n' + 1 : ℤ) = n1 := by omega
      rwa [this] at h1
    have hnab_val : nab (IntegralForm.wedgeAct (rfl : (n1 - (m + 1)) + 1 = (n1 - (m + 1)) + 1)
        (IntegralForm.castEquiv (by omega : n1 - m = (n1 - (m + 1)) + 1) (Θ m hm.le x)) η) =
        ((((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ)).negOnePow : ℤ) •
          piVolume hω ⟨d (x.1 * η.1), hdxη_all⟩ := by
      rw [hwedge_eq]
      change nabMap _ = _
      dsimp [nabMap]
      rw [map_zsmul, LinearEquiv.symm_apply_apply, map_zsmul, map_zsmul]
      rfl
    have hdxη_mem : d x.1 * η.1 ∈ 𝒜 ↑n1 := by
      have hdeg : (↑n1 : ℤ) = ↑(m + 1) + ↑(n1 - (m + 1)) := by omega
      rw [hdeg]; exact SetLike.mul_mem_graded (by simpa using hc.toIsDGAlgebra.map_mem x.2) η.2
    have hxdη_mem : x.1 * d η.1 ∈ 𝒜 ↑n1 := by
      have hdeg : (↑n1 : ℤ) = ↑m + ↑(n1 - m) := by
        rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
      rw [hdeg]
      exact SetLike.mul_mem_graded x.2 (by
        have hdη := hc.toIsDGAlgebra.map_mem η.2
        have : (↑(n1 - (m + 1)) + 1 : ℤ) = ↑(n1 - m) := by omega
        rwa [this] at hdη)
    have hleib_xη : (⟨d (x.1 * η.1), hdxη_all⟩ : 𝒜 n1) =
        ⟨d x.1 * η.1, hdxη_mem⟩ + ((m : ℤ).negOnePow : ℤ) • ⟨x.1 * d η.1, hxdη_mem⟩ :=
      Subtype.ext (by simp [hc.toIsDGAlgebra.leibniz x.2 η.1, Units.smul_def])
    have hpi_add : piVolume hω (⟨d x.1 * η.1, hdxη_mem⟩ +
        ((m : ℤ).negOnePow : ℤ) • ⟨x.1 * d η.1, hxdη_mem⟩) =
        piVolume hω ⟨d x.1 * η.1, hdxη_mem⟩ +
          ((m : ℤ).negOnePow : ℤ) • piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩ := by
      change piLin (_ + _) = _
      rw [map_add, map_zsmul]
      rfl
    have hterm_rhs : (Θ m hm.le x) ⟨d η.1, by
          have hdη := hc.toIsDGAlgebra.map_mem η.2
          have : (↑(n1 - (m + 1)) + 1 : ℤ) = ↑(n1 - m) := by omega
          rwa [this] at hdη⟩ =
        ((((n1 : ℤ) - 1) * ((n1 - m : ℕ) : ℤ)).negOnePow : ℤ) •
          piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩ :=
      hΘ_apply m hm.le x ⟨d η.1, _⟩ hxdη_mem
    have hcancel : ((((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ)).negOnePow : ℤ) •
          (((m : ℤ).negOnePow : ℤ) • piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩) +
        ((((n1 - (m + 1) + 1 : ℕ) : ℤ).negOnePow : ℤ)) •
          ((((((n1 : ℤ) - 1) * ((n1 - m : ℕ) : ℤ)).negOnePow : ℤ)) •
            piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩) = 0 := by
      rw [← mul_smul, ← mul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
        ← Int.negOnePow_add, ← add_zsmul]
      let e1 : ℤ := ((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ) + (m : ℤ)
      let e2 : ℤ := ((n1 - (m + 1) + 1 : ℕ) : ℤ) + ((n1 : ℤ) - 1) * ((n1 - m : ℕ) : ℤ)
      have hdiff : e2 = e1 + (2 * ((n1 : ℤ) - m) - 1) := by
        dsimp [e1, e2]
        have hm1 : ((n1 - m : ℕ) : ℤ) + m = n1 := by
          exact_mod_cast (by omega : n1 - m + m = n1)
        have hm2 : ((n1 - (m + 1) : ℕ) : ℤ) + (m + 1) = n1 := by
          exact_mod_cast (by omega : n1 - (m + 1) + (m + 1) = n1)
        have h1 : ((n1 - (m + 1) : ℕ) : ℤ) = (n1 : ℤ) - (m + 1) := eq_sub_of_add_eq hm2
        have h2 : ((n1 - m : ℕ) : ℤ) = (n1 : ℤ) - m := eq_sub_of_add_eq hm1
        rw [h1, h2]
        ring
      have hneg : (e2.negOnePow : ℤ) = -(e1.negOnePow : ℤ) := by
        rw [hdiff, Int.negOnePow_add e1 _, sub_eq_add_neg,
          Int.negOnePow_add (2 * ((n1 : ℤ) - m)) (-1), Int.negOnePow_two_mul, one_mul,
          Int.negOnePow_neg, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
          mul_neg_one]
      change ((e1.negOnePow : ℤ) + (e2.negOnePow : ℤ)) • piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩ = 0
      rw [hneg, add_neg_cancel, zero_zsmul]
    rw [hnab_val, hleib_xη, hpi_add, IntegralForm.castEquiv_apply, zsmul_add]
    have hmatch_rhs : ((Θ m hm.le x) ⟨(⟨d η.1, by
        rw [Nat.cast_add, Nat.cast_one]
        exact hc.toIsDGAlgebra.map_mem η.2⟩ : 𝒜 ↑(n1 - (m + 1) + 1)).1,
        by
          have hdη := hc.toIsDGAlgebra.map_mem η.2
          have : (↑(n1 - (m + 1)) + 1 : ℤ) = ↑(n1 - m) := by omega
          rwa [this] at hdη⟩) =
        ((((n1 : ℤ) - 1) * ((n1 - m : ℕ) : ℤ)).negOnePow : ℤ) •
          piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩ := hterm_rhs
    rw [hmatch_rhs]
    calc (Θ (m + 1) hm ⟨d x.1, by simpa using hc.toIsDGAlgebra.map_mem x.2⟩) η
        = ((((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ)).negOnePow : ℤ) •
            piVolume hω ⟨d x.1 * η.1, hdxη_mem⟩ :=
          hΘ_apply (m + 1) hm ⟨d x.1, _⟩ η hdxη_mem
      _ = ((((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ)).negOnePow : ℤ) •
            piVolume hω ⟨d x.1 * η.1, hdxη_mem⟩ + 0 := (add_zero _).symm
      _ = ((((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ)).negOnePow : ℤ) •
            piVolume hω ⟨d x.1 * η.1, hdxη_mem⟩ +
          (((((n1 : ℤ) - 1) * ((n1 - (m + 1) : ℕ) : ℤ)).negOnePow : ℤ) •
              (((m : ℤ).negOnePow : ℤ) • piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩) +
            ((((n1 - (m + 1) + 1 : ℕ) : ℤ).negOnePow : ℤ)) •
              ((((((n1 : ℤ) - 1) * ((n1 - m : ℕ) : ℤ)).negOnePow : ℤ)) •
                piVolume hω ⟨x.1 * d η.1, hxdη_mem⟩)) := by
          rw [hcancel]
      _ = _ := by abel

private lemma Θ_cast_eq {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n a b : ℕ}
    (Θ : ∀ m : ℕ, m ≤ n → (𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m)))
    (hab : a = b) (ha : a ≤ n) (hb : b ≤ n) (hna : n - a = 0) (hnb : n - b = 0)
    (x : 𝒜 a) (y : 𝒜 b) (hxy : x.1 = y.1) :
    IntegralForm.zeroEquiv hc (IntegralForm.castEquiv hna (Θ a ha x)) =
      IntegralForm.zeroEquiv hc (IntegralForm.castEquiv hnb (Θ b hb y)) := by
  subst hab
  have hx : x = y := Subtype.ext hxy
  subst hx
  rfl

/-- Four-way equivalence characterizing integrability of an `n`-dimensional differential calculus
`(ι, 𝒜, d)` via twisted `A`-bimodule isomorphisms and volume forms. -/
theorem isIntegrable_tfae {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (hn : HasDimension 𝒜 n) :
    List.TFAE
      [ IsIntegrable hc n,
        ∃ (ν : A ≃ₐ[k] A) (Θ : ∀ m : ℕ, m ≤ n → (𝒜 m ≃ₗ[k] IntegralForm ι 𝒜 (n - m))),
          (∀ (m : ℕ) (hm : m ≤ n), IsTwistedBimoduleEquiv hc ν (Θ m hm)) ∧
          (∀ (p q : ℕ) (hpq : p + q ≤ n) (ω' : 𝒜 p) (ω'' : 𝒜 q),
            Θ (p + q) hpq ⟨ω'.1 * ω''.1, by
              rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω'.2 ω''.2⟩ =
              ((((n : ℤ) - 1) * (q : ℤ)).negOnePow : ℤ) •
                IntegralForm.wedgeAct (by omega : q + (n - (p + q)) = n - p)
                  (Θ p (by omega) ω') ω''),
        ∃ (ν : A ≃ₐ[k] A) (ϑ : IntegralForm ι 𝒜 n),
          (∀ (a : A) (x : 𝒜 n), ϑ ⟨ι a * x.1, by
              simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) x.2⟩ =
              ν a * ϑ x) ∧
          (∀ (m : ℕ) (_hm : m ≤ n), Function.Bijective (fun ω' : 𝒜 m ↦
            IntegralForm.wedgeAct (by omega : m + (n - m) = n) ϑ ω')),
        ∃ (ω : Ω) (hω : IsVolumeForm ι 𝒜 n ω),
          ∀ (m : ℕ) (_hm : m < n), Function.Bijective (fun ω' : 𝒜 m ↦
            IntegralForm.wedgeAct (by omega : m + (n - m) = n)
              (piVolumeIntegralForm hc hω) ω') ] := by
  tfae_have 1 → 2 := by
    rintro ⟨nab, ν, Θ, hbi, hcomm⟩
    exact ⟨ν, Θ, hbi, fun p q hpq ω' ω'' ↦
      integrable_one_to_two hc nab ν Θ hbi hcomm q p (by omega) ω' ω''⟩
  tfae_have 2 → 3 := by
    rintro ⟨ν, Θ, hbi, hprod⟩
    let ϑFun : 𝒜 n → A := fun x ↦ IntegralForm.zeroEquiv hc
      (IntegralForm.castEquiv (Nat.sub_self n) (Θ n le_rfl x))
    let ϑ : IntegralForm ι 𝒜 n :=
      { toFun := ϑFun
        map_add' := fun x y ↦ by simp [ϑFun]
        map_mul_right' := fun x a hx ↦ by
          dsimp [ϑFun]
          rw [(hbi n le_rfl).2 x a]
          simp only [IntegralForm.zeroEquiv_apply, IntegralForm.castEquiv_apply,
            IntegralForm.rightMul_apply]
          have h1_mem : (1 : Ω) ∈ 𝒜 0 := by simpa using SetLike.one_mem_graded 𝒜
          have h0eq : (0 : ℤ) = ↑(n - n) := by simp
          have h1_mem' : (1 : Ω) ∈ 𝒜 ↑(n - n) := h0eq ▸ h1_mem
          have h1a_mem' : (1 : Ω) * ι a ∈ 𝒜 ↑(n - n) := by
            rw [← h0eq]
            simpa only [add_zero] using SetLike.mul_mem_graded h1_mem (ι_mem_degZero hc a)
          have harg : (⟨ι a * (1 : Ω), by
              rw [← h0eq]
              simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) h1_mem⟩ :
              𝒜 ↑(n - n)) = ⟨(1 : Ω) * ι a, h1a_mem'⟩ := Subtype.ext (by simp)
          rw [harg, (Θ n le_rfl x).map_mul_right ⟨1, h1_mem'⟩ a h1a_mem'] }
    have hϑ_apply : ∀ z : 𝒜 n, ϑ z = IntegralForm.zeroEquiv hc
        (IntegralForm.castEquiv (Nat.sub_self n) (Θ n le_rfl z)) := fun _ ↦ rfl
    refine ⟨ν, ϑ, fun a x ↦ ?_, fun m hm ↦ ?_⟩
    · rw [hϑ_apply, hϑ_apply, (hbi n le_rfl).1 a x]
      simp only [IntegralForm.zeroEquiv_apply, IntegralForm.castEquiv_apply,
        IntegralForm.leftMul_apply]
    · have hrel : ∀ ω' : 𝒜 m, IntegralForm.wedgeAct (by omega : m + (n - m) = n) ϑ ω' =
          ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • Θ m hm ω' := by
        intro ω'
        ext η
        simp only [IntegralForm.wedgeAct_apply, IntegralForm.zsmul_apply]
        have hp := hprod m (n - m) (by omega) ω' η
        rw [hϑ_apply]
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by
          rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
        have hze : IntegralForm.zeroEquiv hc (IntegralForm.castEquiv (Nat.sub_self n)
            (Θ n le_rfl ⟨ω'.1 * η.1, by rw [hdeg]; exact SetLike.mul_mem_graded ω'.2 η.2⟩)) =
            IntegralForm.zeroEquiv hc (IntegralForm.castEquiv
              (by omega : n - (m + (n - m)) = 0)
              (Θ (m + (n - m)) (by omega) ⟨ω'.1 * η.1, by
                rw [Nat.cast_add]; exact SetLike.mul_mem_graded ω'.2 η.2⟩)) :=
          Θ_cast_eq hc Θ (by omega : n = m + (n - m)) le_rfl (by omega)
            (Nat.sub_self n) (by omega) _ _ rfl
        rw [hze, hp, map_zsmul, map_zsmul, IntegralForm.zeroEquiv_apply,
          IntegralForm.castEquiv_apply, IntegralForm.wedgeAct_apply]
        congr 1
        exact (Θ m hm ω').congr_val (mul_one η.1)
      have heq_fn : (fun ω' : 𝒜 m ↦ IntegralForm.wedgeAct (by omega : m + (n - m) = n) ϑ ω') =
          (fun φ : IntegralForm ι 𝒜 (n - m) ↦
            ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • φ) ∘ (Θ m hm) :=
        funext hrel
      rw [heq_fn]
      refine Function.Bijective.comp ⟨fun φ₁ φ₂ h ↦ ?_, fun ψ ↦ ⟨((((n : ℤ) - 1) *
          ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • ψ, negOnePow_sq_zsmul _ _⟩⟩ (Θ m hm).bijective
      dsimp only at h
      calc φ₁ = ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) •
            (((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • φ₁) :=
              (negOnePow_sq_zsmul _ _).symm
        _ = ((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) •
            (((((n : ℤ) - 1) * ((n - m : ℕ) : ℤ)).negOnePow : ℤ) • φ₂) := by rw [h]
        _ = φ₂ := negOnePow_sq_zsmul _ _
  tfae_have 3 → 4 := tfae_three_to_four hc
  tfae_have 4 → 1 := tfae_four_to_one hc hn
  tfae_finish

end Integrability

end DifferentialCalculus
