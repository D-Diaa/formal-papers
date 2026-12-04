module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Laurent Series Indeterminate, Domain Scaling, and Arithmetic-Progression Huffing

Reusable $q$-series operators and ultrametric convergence bridges on formal Laurent series
`R⸨X⸩` (`LaurentSeries R`):

1. The Laurent indeterminate `LaurentSeries.qVar`, its integer powers, coefficient shifts, and
   `X`-adic valuations over a field.
2. The domain-scaling ring homomorphism `LaurentSeries.expandLaurent` sending $X \mapsto X^M$ for
   $M \ne 0$, its injectivity, range characterization, valuation scaling, continuity, and
   compatibility with infinite sums and products.
3. The $M$-huffing operator `LaurentSeries.huffing` extracting coefficients at indices divisible
   by $M$, its $R$-linear map bundle `LaurentSeries.huffingLinearMap`, module-projection
   identities with `LaurentSeries.expandLaurent`, residue-class vanishing criteria, continuity,
   and termwise coefficient extraction `LaurentSeries.coeff_tsum` via `finsum`.

## Main declarations

* `LaurentSeries.qVar`, `LaurentSeries.qVar_zpow`, `LaurentSeries.coeff_qVar_zpow_mul`,
  `LaurentSeries.valuation_qVar`, `LaurentSeries.valuation_qVar_zpow`,
  `LaurentSeries.valuation_neg_one_zpow_mul_qVar_zpow`.
* `LaurentSeries.expandLaurent`, `LaurentSeries.coeff_expandLaurent_mul`,
  `LaurentSeries.coeff_expandLaurent_of_not_dvd`, `LaurentSeries.expandLaurent_injective`,
  `LaurentSeries.expandLaurent_comp`, `LaurentSeries.mem_range_expandLaurent_iff`,
  `LaurentSeries.valuation_expandLaurent`, `LaurentSeries.continuous_expandLaurent`,
  `LaurentSeries.expandLaurent_tsum`, `LaurentSeries.expandLaurent_tprod`.
* `LaurentSeries.huffing`, `LaurentSeries.huffingLinearMap`,
  `LaurentSeries.mem_range_expandLaurent_iff_huffing_eq_self`,
  `LaurentSeries.huffing_mul_of_huffing_eq_self`, `LaurentSeries.huffing_mul_expandLaurent`,
  `LaurentSeries.huffing_eq_zero_of_mul_expandLaurent_eq_zero`,
  `LaurentSeries.huffing_qVar_zpow_mul_expandLaurent_eq_zero`,
  `LaurentSeries.huffing_qVar_neg_zpow_mul_eq_zero_iff`,
  `LaurentSeries.continuous_huffing`, `LaurentSeries.huffing_tsum`.
* `LaurentSeries.valuation_lt_one_iff_le_ofAdd_neg_one`,
  `LaurentSeries.tendsto_pow_atTop_nhds_zero_of_valuation_lt_one`,
  `LaurentSeries.finite_support_coeff_of_summable`, `LaurentSeries.coeff_tsum`.
-/

public section

namespace LaurentSeries

open Filter
open scoped Topology WithZero

/-! ### The Laurent Indeterminate `qVar` -/

/-- The formal Laurent series indeterminate $X \in R(\!(X)\!)$, realized as the monomial
`HahnSeries.single 1 1`. -/
noncomputable def qVar (R : Type*) [Zero R] [One R] : R⸨X⸩ := HahnSeries.single 1 1

/-- Explicit unfolding of `LaurentSeries.qVar` as `HahnSeries.single 1 1`. -/
theorem qVar_def (R : Type*) [Zero R] [One R] : qVar R = HahnSeries.single 1 1 := by rfl

/-- Coefficient of `LaurentSeries.qVar` at exponent `n`. -/
@[simp] theorem coeff_qVar {R : Type*} [Zero R] [One R] (n : ℤ) :
    (qVar R).coeff n = if n = 1 then 1 else 0 := by
  by_cases h : n = 1 <;> simp [qVar_def, h]

/-- Over a field `K`, the Laurent indeterminate `qVar K` is nonzero. -/
@[simp] theorem qVar_ne_zero (K : Type*) [Field K] : qVar K ≠ 0 := by
  rw [qVar_def]; exact HahnSeries.single_ne_zero one_ne_zero

/-- Every integer power of `qVar K` is the corresponding monomial `HahnSeries.single n 1`. -/
theorem qVar_zpow (K : Type*) [Field K] (n : ℤ) : qVar K ^ n = HahnSeries.single n 1 := by
  rw [qVar_def]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.single_pow, nsmul_one, one_pow]
  | negSucc m =>
    rw [zpow_negSucc, HahnSeries.single_pow, nsmul_one, one_pow, HahnSeries.inv_single, inv_one,
      Int.negSucc_eq]
    congr 1

/-- Coefficient of an integer power `qVar K ^ k` at exponent `n`. -/
@[simp] theorem coeff_qVar_zpow (K : Type*) [Field K] (k n : ℤ) :
    (qVar K ^ k).coeff n = if n = k then 1 else 0 := by
  by_cases h : n = k <;> simp [qVar_zpow, h]

/-- Left multiplication by `qVar K ^ k` shifts Laurent coefficients by `-k`. -/
@[simp] theorem coeff_qVar_zpow_mul {K : Type*} [Field K] (k : ℤ) (f : K⸨X⸩) (n : ℤ) :
    (qVar K ^ k * f).coeff n = f.coeff (n - k) := by
  rw [qVar_zpow, ← sub_add_cancel n k, HahnSeries.coeff_single_mul_add, one_mul,
    add_sub_cancel_right]

/-- Right multiplication by `qVar K ^ k` shifts Laurent coefficients by `-k`. -/
@[simp] theorem coeff_mul_qVar_zpow {K : Type*} [Field K] (f : K⸨X⸩) (k n : ℤ) :
    (f * qVar K ^ k).coeff n = f.coeff (n - k) := by
  rw [mul_comm, coeff_qVar_zpow_mul]

/-- The `X`-adic valuation of `qVar K` is $\mathrm{ofAdd}(-1)$. -/
theorem valuation_qVar (K : Type*) [Field K] :
    Valued.v (qVar K) = Multiplicative.ofAdd (-1 : ℤ) := by
  rw [qVar_def]; exact valuation_single_zpow K 1

/-- The `X`-adic valuation of `qVar K ^ n` is $\mathrm{ofAdd}(-n)$. -/
theorem valuation_qVar_zpow (K : Type*) [Field K] (n : ℤ) :
    Valued.v (qVar K ^ n) = Multiplicative.ofAdd (-n) := by
  rw [qVar_zpow]; exact valuation_single_zpow K n

/-- Positive integer powers of `qVar K` have `X`-adic valuation strictly less than $1$. -/
theorem valuation_qVar_zpow_lt_one {K : Type*} [Field K] {n : ℤ} (hn : 0 < n) :
    Valued.v (qVar K ^ n) < 1 := by
  rw [valuation_qVar_zpow, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero,
    Multiplicative.ofAdd_lt]
  omega

/-- Multiplying `qVar K ^ n` by any integer power of `-1` preserves its `X`-adic valuation. -/
theorem valuation_neg_one_zpow_mul_qVar_zpow {K : Type*} [Field K] (m n : ℤ) :
    Valued.v ((-1 : K⸨X⸩) ^ m * qVar K ^ n) = Multiplicative.ofAdd (-n) := by
  rw [map_mul, map_zpow₀, Valuation.map_neg, Valuation.map_one, one_zpow, one_mul,
    valuation_qVar_zpow]

private lemma nhds_zero_mem_of_ne_zero {K : Type*} [Field K] {c : ℤᵐ⁰} (hc : c ≠ 0) :
    {x : K⸨X⸩ | Valued.v x < c} ∈ 𝓝 (0 : K⸨X⸩) := by
  obtain ⟨y, hy⟩ := valuation_surjective K c
  have hy_res : Valued.v.restrict y ≠ 0 := fun h0 ↦
    hc (hy ▸ MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff.mp h0)
  rw [Valued.mem_nhds_zero]
  refine ⟨Units.mk0 (Valued.v.restrict y) hy_res, fun x hx ↦ ?_⟩
  rwa [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff, hy] at hx

private lemma tendsto_zero_of_forall_ne_zero {α K : Type*} [Field K] {l : Filter α} {f : α → K⸨X⸩}
    (h : ∀ c : ℤᵐ⁰, c ≠ 0 → ∀ᶠ i in l, Valued.v (f i) < c) : Tendsto f l (𝓝 0) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  let c : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hc : c ≠ 0 := fun h0 ↦ γ.ne_zero (by simp [c] at h0)
  refine (h c hc).mono fun i hi ↦ hγ ?_
  rwa [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]

/-- In `K⸨X⸩`, having valuation strictly less than $1$ is equivalent to having valuation at most
$\mathrm{ofAdd}(-1)$. -/
theorem valuation_lt_one_iff_le_ofAdd_neg_one {K : Type*} [Field K] {x : K⸨X⸩} :
    Valued.v x < 1 ↔ Valued.v x ≤ Multiplicative.ofAdd (-1 : ℤ) := by
  rcases eq_or_ne (Valued.v x) 0 with hx | hx
  · simp [hx]
  · obtain ⟨m, hm⟩ := Multiplicative.ofAdd.surjective (WithZero.unzero hx)
    rw [← WithZero.coe_unzero hx, ← hm, ← WithZero.coe_one, WithZero.coe_lt_coe,
      WithZero.coe_le_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt, Multiplicative.ofAdd_le]
    omega

/-- If `Valued.v q < 1` in `K⸨X⸩`, then `q ^ k` tends to `0` as $k \to \infty$. -/
theorem tendsto_pow_atTop_nhds_zero_of_valuation_lt_one {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : Valued.v q < 1) : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) := by
  have hq' : Valued.v q ≤ WithZero.exp (-1 : ℤ) :=
    valuation_lt_one_iff_le_ofAdd_neg_one.mp hq
  refine tendsto_zero_of_forall_ne_zero fun c hc ↦ ?_
  obtain ⟨m, hm⟩ := Multiplicative.ofAdd.surjective (WithZero.unzero hc)
  rw [← WithZero.coe_unzero hc, ← hm, eventually_atTop]
  refine ⟨(-m + 1).toNat, fun k hk ↦ ?_⟩
  have hpow : Valued.v (q ^ k) ≤ WithZero.exp (-(k : ℤ)) := by
    calc
      Valued.v (q ^ k) = Valued.v q ^ k := map_pow _ q k
      _ ≤ WithZero.exp (-1 : ℤ) ^ k := pow_le_pow_left' hq' k
      _ = WithZero.exp (-(k : ℤ)) := by
        rw [← WithZero.exp_nsmul, smul_neg, nsmul_one]
  refine lt_of_le_of_lt hpow ?_
  change (WithZero.coe (Multiplicative.ofAdd (-(k : ℤ)))) < WithZero.coe (Multiplicative.ofAdd m)
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  omega

/-! ### Domain Scaling `expandLaurent` -/

/-- The domain-scaling ring homomorphism $f(X) \mapsto f(X^M)$ on `R⸨X⸩` for `M ≠ 0`. -/
noncomputable def expandLaurent {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0) :
    R⸨X⸩ →+* R⸨X⸩ :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (M : ℤ))
    (mul_right_injective₀ (Nat.cast_ne_zero.mpr hM))
    (fun _ _ ↦ mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)))

/-- Explicit unfolding of `LaurentSeries.expandLaurent` via `HahnSeries.embDomainRingHom`. -/
theorem expandLaurent_def {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0) :
    expandLaurent (R := R) M hM =
      HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (M : ℤ))
        (mul_right_injective₀ (Nat.cast_ne_zero.mpr hM))
        (fun _ _ ↦ mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))) := by
  rfl

/-- Coefficient of `expandLaurent M hM f` at a multiple `(M : ℤ) * n`. -/
@[simp] theorem coeff_expandLaurent_mul {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0)
    (f : R⸨X⸩) (n : ℤ) : (expandLaurent M hM f).coeff ((M : ℤ) * n) = f.coeff n := by
  let emb : ℤ ↪o ℤ :=
    ⟨⟨AddMonoidHom.mulLeft (M : ℤ), mul_right_injective₀ (Nat.cast_ne_zero.mpr hM)⟩,
      mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))⟩
  change (HahnSeries.embDomain emb f).coeff (emb n) = f.coeff n
  exact HahnSeries.embDomain_coeff

/-- Coefficients of `expandLaurent M hM f` vanish at exponents not divisible by `M`. -/
theorem coeff_expandLaurent_of_not_dvd {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0)
    (f : R⸨X⸩) {n : ℤ} (hn : ¬ (M : ℤ) ∣ n) : (expandLaurent M hM f).coeff n = 0 := by
  let emb : ℤ ↪o ℤ :=
    ⟨⟨AddMonoidHom.mulLeft (M : ℤ), mul_right_injective₀ (Nat.cast_ne_zero.mpr hM)⟩,
      mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))⟩
  change (HahnSeries.embDomain emb f).coeff n = 0
  exact HahnSeries.embDomain_of_notMem_range fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩

/-- `expandLaurent M hM` is injective for every `M ≠ 0`. -/
theorem expandLaurent_injective {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0) :
    Function.Injective (expandLaurent M hM : R⸨X⸩ → R⸨X⸩) := fun f g hfg ↦ by
  ext n; rw [← coeff_expandLaurent_mul M hM f n, hfg, coeff_expandLaurent_mul]

/-- `expandLaurent M hM f` vanishes if and only if `f` vanishes. -/
@[simp] theorem expandLaurent_eq_zero_iff {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0)
    (f : R⸨X⸩) : expandLaurent M hM f = 0 ↔ f = 0 :=
  (expandLaurent_injective M hM).eq_iff' (map_zero _)

/-- Action of `expandLaurent M hM` on a monomial `HahnSeries.single n c`. -/
@[simp] theorem expandLaurent_single {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0)
    (n : ℤ) (c : R) :
    expandLaurent M hM (HahnSeries.single n c) = HahnSeries.single ((M : ℤ) * n) c := by
  let emb : ℤ ↪o ℤ :=
    ⟨⟨AddMonoidHom.mulLeft (M : ℤ), mul_right_injective₀ (Nat.cast_ne_zero.mpr hM)⟩,
      mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))⟩
  change HahnSeries.embDomain emb (HahnSeries.single n c) = HahnSeries.single (emb n) c
  exact HahnSeries.embDomain_single

/-- Action of `expandLaurent M hM` on `qVar K`. -/
@[simp] theorem expandLaurent_qVar {K : Type*} [Field K] (M : ℕ) (hM : M ≠ 0) :
    expandLaurent M hM (qVar K) = qVar K ^ (M : ℤ) := by
  rw [qVar_zpow, qVar_def, expandLaurent_single, mul_one]

/-- Action of `expandLaurent M hM` on an integer power `qVar K ^ k`. -/
theorem expandLaurent_qVar_zpow {K : Type*} [Field K] (M : ℕ) (hM : M ≠ 0) (k : ℤ) :
    expandLaurent M hM (qVar K ^ k) = qVar K ^ ((M : ℤ) * k) := by
  rw [map_zpow₀, expandLaurent_qVar, ← zpow_mul]

/-- Composition law `expandLaurent M (expandLaurent N f) = expandLaurent (M * N) f`. -/
theorem expandLaurent_comp {R : Type*} [NonAssocSemiring R] (M N : ℕ) (hM : M ≠ 0) (hN : N ≠ 0)
    (f : R⸨X⸩) :
    expandLaurent M hM (expandLaurent N hN f) =
      expandLaurent (M * N) (mul_ne_zero hM hN) f := by
  ext n
  by_cases hMN : ((M * N : ℕ) : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hMN
    rw [coeff_expandLaurent_mul (M * N) (mul_ne_zero hM hN) f k, Nat.cast_mul, mul_assoc,
      coeff_expandLaurent_mul M hM _ ((N : ℤ) * k), coeff_expandLaurent_mul N hN f k]
  · rw [coeff_expandLaurent_of_not_dvd (M * N) (mul_ne_zero hM hN) f hMN]
    by_cases hMdvd : (M : ℤ) ∣ n
    · obtain ⟨r, rfl⟩ := hMdvd
      rw [coeff_expandLaurent_mul M hM _ r]
      exact coeff_expandLaurent_of_not_dvd N hN f fun ⟨k, hk⟩ ↦
        hMN ⟨k, by rw [hk, Nat.cast_mul, mul_assoc]⟩
    · exact coeff_expandLaurent_of_not_dvd M hM _ hMdvd

/-- A Laurent series belongs to the range of `expandLaurent M hM` if and only if all of its
coefficients at indices not divisible by `M` vanish. -/
theorem mem_range_expandLaurent_iff {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0)
    (f : R⸨X⸩) :
    f ∈ Set.range (expandLaurent M hM) ↔ ∀ n : ℤ, ¬ (M : ℤ) ∣ n → f.coeff n = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ n hn; exact coeff_expandLaurent_of_not_dvd M hM g hn
  · intro hf
    have hbdd : BddBelow (Function.support fun k : ℤ ↦ f.coeff ((M : ℤ) * k)) := by
      refine ⟨min f.order 0, fun k hk ↦ ?_⟩
      by_contra hlt; rw [not_le] at hlt
      have hk0 : k < 0 := lt_of_lt_of_le hlt (min_le_right _ _)
      have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hM)
      have hMk : (M : ℤ) * k < f.order := by
        linarith [mul_le_mul_of_nonpos_right hM1 (le_of_lt hk0), min_le_left f.order 0]
      exact hk (HahnSeries.coeff_eq_zero_of_lt_order hMk)
    refine ⟨HahnSeries.ofSuppBddBelow (fun k ↦ f.coeff ((M : ℤ) * k)) hbdd, ?_⟩
    ext n
    by_cases hdvd : (M : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd; rw [coeff_expandLaurent_mul]; rfl
    · rw [coeff_expandLaurent_of_not_dvd M hM _ hdvd, hf n hdvd]

section ExpandLaurentTopology
variable {K : Type*} [Field K]

/-- Domain scaling raises the `X`-adic valuation to the $M$-th power:
`Valued.v (expandLaurent M hM x) = Valued.v x ^ M`. -/
theorem valuation_expandLaurent (M : ℕ) (hM : M ≠ 0) (x : K⸨X⸩) :
    Valued.v (expandLaurent M hM x) = Valued.v x ^ M := by
  by_cases hx : x = 0
  · subst hx; simp [zero_pow hM]
  · have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hx
    obtain ⟨m, hm⟩ := Multiplicative.ofAdd.surjective (WithZero.unzero hvx)
    have hval : Valued.v x = WithZero.exp m := by
      change Valued.v x = WithZero.coe (Multiplicative.ofAdd m)
      rw [hm, WithZero.coe_unzero hvx]
    have hpow : WithZero.exp m ^ M = WithZero.exp ((M : ℤ) * m) := by
      rw [← WithZero.exp_nsmul, nsmul_eq_mul]
    rw [hval, hpow]
    have hMpos : (0 : ℤ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hle_x : Valued.v x ≤ WithZero.exp (-(-m)) := by simpa using hval.le
    have hnot_lt_x : ¬ Valued.v x ≤ WithZero.exp (-(-m + 1)) := by
      rw [hval, WithZero.exp_le_exp]; omega
    have hcoeff_zero : ∀ k : ℤ, k < -m → x.coeff k = 0 :=
      (valuation_le_iff_coeff_lt_eq_zero K).mp hle_x
    have hle_exp : Valued.v (expandLaurent M hM x) ≤ WithZero.exp (-(-((M : ℤ) * m))) := by
      rw [valuation_le_iff_coeff_lt_eq_zero]
      intro n hn
      by_cases hdvd : (M : ℤ) ∣ n
      · obtain ⟨k, rfl⟩ := hdvd
        rw [coeff_expandLaurent_mul]
        exact hcoeff_zero k ((mul_lt_mul_iff_right₀ hMpos).mp (by linarith))
      · exact coeff_expandLaurent_of_not_dvd M hM x hdvd
    have hxm_ne : x.coeff (-m) ≠ 0 := fun h0 ↦ hnot_lt_x <| by
      rw [valuation_le_iff_coeff_lt_eq_zero]
      intro k hk
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hk) with hlt | rfl
      · exact hcoeff_zero k hlt
      · exact h0
    have hnot_lt_exp :
        ¬ Valued.v (expandLaurent M hM x) ≤ WithZero.exp (-(-((M : ℤ) * m) + 1)) := by
      rw [valuation_le_iff_coeff_lt_eq_zero]; push Not
      exact ⟨(M : ℤ) * (-m), by linarith [mul_neg (M : ℤ) m], by rwa [coeff_expandLaurent_mul]⟩
    have hexp_ne : Valued.v (expandLaurent M hM x) ≠ 0 :=
      (Valuation.ne_zero_iff Valued.v).mpr ((expandLaurent_eq_zero_iff M hM x).not.mpr hx)
    obtain ⟨r, hr⟩ := Multiplicative.ofAdd.surjective (WithZero.unzero hexp_ne)
    have hexp : Valued.v (expandLaurent M hM x) = WithZero.exp r := by
      change Valued.v (expandLaurent M hM x) = WithZero.coe (Multiplicative.ofAdd r)
      rw [hr, WithZero.coe_unzero hexp_ne]
    rw [hexp] at hle_exp hnot_lt_exp ⊢
    rw [WithZero.exp_le_exp] at hle_exp hnot_lt_exp
    congr 1; omega

/-- `expandLaurent M hM` preserves strict inequality `Valued.v x < 1`. -/
theorem valuation_expandLaurent_lt_one (M : ℕ) (hM : M ≠ 0) {x : K⸨X⸩} (hx : Valued.v x < 1) :
    Valued.v (expandLaurent M hM x) < 1 := by
  rw [valuation_expandLaurent]; exact pow_lt_one₀ zero_le hx hM

/-- `expandLaurent M hM` is continuous with respect to the `X`-adic topology on `K⸨X⸩`. -/
theorem continuous_expandLaurent (M : ℕ) (hM : M ≠ 0) :
    Continuous (expandLaurent M hM : K⸨X⸩ → K⸨X⸩) := by
  refine continuous_of_continuousAt_zero (expandLaurent M hM).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  refine tendsto_zero_of_forall_ne_zero fun c hc ↦ ?_
  have hmin : min c (1 : ℤᵐ⁰) ≠ 0 := by simp [hc]
  refine Filter.mem_of_superset (nhds_zero_mem_of_ne_zero hmin) fun x hx ↦ ?_
  have hxc : Valued.v x < c := lt_of_lt_of_le hx (min_le_left _ _)
  have hx1 : Valued.v x ≤ 1 := le_of_lt (lt_of_lt_of_le hx (min_le_right _ _))
  change Valued.v (expandLaurent M hM x) < c
  rw [valuation_expandLaurent]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
  rw [pow_succ']
  calc
    Valued.v x * Valued.v x ^ k ≤ Valued.v x * 1 :=
      mul_le_mul_right (pow_le_one₀ zero_le hx1) _
    _ = Valued.v x := mul_one _
    _ < c := hxc

/-- `expandLaurent M hM` preserves `HasSum`. -/
theorem hasSum_expandLaurent {ι : Type*} (M : ℕ) (hM : M ≠ 0) {f : ι → K⸨X⸩} {g : K⸨X⸩}
    (hf : HasSum f g) : HasSum (fun i ↦ expandLaurent M hM (f i)) (expandLaurent M hM g) :=
  hf.map (expandLaurent M hM).toAddMonoidHom (continuous_expandLaurent M hM)

/-- `expandLaurent M hM` commutes with `tsum` on summable families. -/
theorem expandLaurent_tsum {ι : Type*} (M : ℕ) (hM : M ≠ 0) {f : ι → K⸨X⸩} (hf : Summable f) :
    expandLaurent M hM (∑' i, f i) = ∑' i, expandLaurent M hM (f i) :=
  (hasSum_expandLaurent M hM hf.hasSum).tsum_eq.symm

/-- `expandLaurent M hM` preserves `HasProd`. -/
theorem hasProd_expandLaurent {ι : Type*} (M : ℕ) (hM : M ≠ 0) {f : ι → K⸨X⸩} {g : K⸨X⸩}
    (hf : HasProd f g) : HasProd (fun i ↦ expandLaurent M hM (f i)) (expandLaurent M hM g) :=
  hf.map (expandLaurent M hM).toMonoidHom (continuous_expandLaurent M hM)

/-- `expandLaurent M hM` commutes with `tprod` on multipliable families. -/
theorem expandLaurent_tprod {ι : Type*} (M : ℕ) (hM : M ≠ 0) {f : ι → K⸨X⸩}
    (hf : Multipliable f) : expandLaurent M hM (∏' i, f i) = ∏' i, expandLaurent M hM (f i) :=
  (hasProd_expandLaurent M hM hf.hasProd).tprod_eq.symm

end ExpandLaurentTopology

/-! ### Arithmetic-Progression Huffing Operator `huffing` -/

section HuffingBasic

private lemma isPWO_huffing_support {R : Type*} [Zero R] (M : ℕ) (f : R⸨X⸩) :
    (Function.support fun n : ℤ ↦ if (M : ℤ) ∣ n then f.coeff n else 0).IsPWO :=
  f.isPWO_support.mono fun n hn ↦ by
    rw [HahnSeries.mem_support]; intro h0; apply hn; dsimp only; split_ifs <;> simp [h0]

/-- The $M$-huffing operator on `R⸨X⸩`, retaining coefficients at exponents divisible by `M`
and annihilating all other coefficients. -/
def huffing {R : Type*} [Zero R] (M : ℕ) (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.mk (fun n ↦ if (M : ℤ) ∣ n then f.coeff n else 0) (isPWO_huffing_support M f)

/-- Explicit coefficient-function characterization of `LaurentSeries.huffing`. -/
theorem huffing_def {R : Type*} [Zero R] (M : ℕ) (f : R⸨X⸩) :
    (huffing M f).coeff = fun n ↦ if (M : ℤ) ∣ n then f.coeff n else 0 := by rfl

/-- Coefficient of `huffing M f` at exponent `n`. -/
@[simp] theorem coeff_huffing {R : Type*} [Zero R] (M : ℕ) (f : R⸨X⸩) (n : ℤ) :
    (huffing M f).coeff n = if (M : ℤ) ∣ n then f.coeff n else 0 := by rfl

/-- `huffing M` maps `0` to `0`. -/
@[simp] theorem huffing_zero {R : Type*} [Zero R] (M : ℕ) : huffing M (0 : R⸨X⸩) = 0 := by
  ext n; simp

/-- `huffing M` preserves addition. -/
@[simp] theorem huffing_add {R : Type*} [AddMonoid R] (M : ℕ) (f g : R⸨X⸩) :
    huffing M (f + g) = huffing M f + huffing M g := by
  ext n; by_cases h : (M : ℤ) ∣ n <;> simp [h]

/-- `huffing M` commutes with negation. -/
@[simp] theorem huffing_neg {R : Type*} [AddGroup R] (M : ℕ) (f : R⸨X⸩) :
    huffing M (-f) = -huffing M f := by
  ext n; by_cases h : (M : ℤ) ∣ n <;> simp [h]

/-- `huffing M` preserves subtraction. -/
@[simp] theorem huffing_sub {R : Type*} [AddGroup R] (M : ℕ) (f g : R⸨X⸩) :
    huffing M (f - g) = huffing M f - huffing M g := by
  ext n; by_cases h : (M : ℤ) ∣ n <;> simp [h]

/-- `huffing M` commutes with scalar multiplication. -/
@[simp] theorem huffing_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (M : ℕ) (c : S)
    (f : R⸨X⸩) : huffing M (c • f) = c • huffing M f := by
  ext n; by_cases h : (M : ℤ) ∣ n <;> simp [h]

/-- `huffing M` distributes over finite sums. -/
theorem huffing_sum {ι R : Type*} [AddCommMonoid R] (M : ℕ) (s : Finset ι) (f : ι → R⸨X⸩) :
    huffing M (∑ i ∈ s, f i) = ∑ i ∈ s, huffing M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, huffing_add, ih, Finset.sum_insert ha]

/-- `huffing M` is idempotent. -/
@[simp] theorem huffing_idem {R : Type*} [Zero R] (M : ℕ) (f : R⸨X⸩) :
    huffing M (huffing M f) = huffing M f := by
  ext n; by_cases h : (M : ℤ) ∣ n <;> simp [h]

/-- The $M$-huffing operator bundled as an $R$-linear endomorphism of `V⸨X⸩`. -/
def huffingLinearMap (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (M : ℕ) : V⸨X⸩ →ₗ[R] V⸨X⸩ where
  toFun := huffing M
  map_add' := huffing_add M
  map_smul' := huffing_smul M

/-- Explicit unfolding of `LaurentSeries.huffingLinearMap`. -/
theorem huffingLinearMap_def (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (M : ℕ) : (huffingLinearMap R M : V⸨X⸩ → V⸨X⸩) = huffing M := by rfl

/-- Evaluation of `LaurentSeries.huffingLinearMap` on a Laurent series `f`. -/
@[simp] theorem huffingLinearMap_apply (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (M : ℕ) (f : V⸨X⸩) : huffingLinearMap R M f = huffing M f := by rfl

/-- Action of `huffing M` on a monomial `HahnSeries.single n c`. -/
@[simp] theorem huffing_single {R : Type*} [Zero R] (M : ℕ) (n : ℤ) (c : R) :
    huffing M (HahnSeries.single n c) =
      if (M : ℤ) ∣ n then HahnSeries.single n c else 0 := by
  ext k; by_cases hM : (M : ℤ) ∣ n <;> by_cases hk : k = n <;> simp [hM, hk]

/-- `expandLaurent M hM f` is fixed by `huffing M`. -/
@[simp] theorem huffing_expandLaurent {R : Type*} [NonAssocSemiring R] (M : ℕ) (hM : M ≠ 0)
    (f : R⸨X⸩) : huffing M (expandLaurent M hM f) = expandLaurent M hM f := by
  ext n; rw [coeff_huffing]; split_ifs with hdvd
  · rfl
  · exact (coeff_expandLaurent_of_not_dvd M hM f hdvd).symm

/-- A Laurent series lies in `Set.range (expandLaurent M hM)` if and only if it is fixed by
`huffing M`. -/
theorem mem_range_expandLaurent_iff_huffing_eq_self {R : Type*} [NonAssocSemiring R] (M : ℕ)
    (hM : M ≠ 0) (f : R⸨X⸩) :
    f ∈ Set.range (expandLaurent M hM) ↔ huffing M f = f := by
  rw [mem_range_expandLaurent_iff, HahnSeries.ext_iff, funext_iff]
  refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [coeff_huffing]; split_ifs with hdvd
    · rfl
    · exact (h n hdvd).symm
  · have hn' := h n
    rw [coeff_huffing, ite_eq_right_iff.mpr fun hdvd ↦ (hn hdvd).elim] at hn'
    exact hn'.symm

end HuffingBasic

section HuffingMul

/-- Right module-projection law: if `huffing M F = F`, then
`huffing M (g * F) = huffing M g * F`. -/
theorem huffing_mul_of_huffing_eq_self {R : Type*} [Semiring R] (M : ℕ) (g F : R⸨X⸩)
    (hF : huffing M F = F) : huffing M (g * F) = huffing M g * F := by
  have hF_zero : ∀ j : ℤ, ¬ (M : ℤ) ∣ j → F.coeff j = 0 := fun j hj ↦ by
    simpa [coeff_huffing, hj] using (congr_arg (fun s : R⸨X⸩ ↦ s.coeff j) hF).symm
  have hsupp : (huffing M g).support ⊆ g.support := fun i hi ↦ by
    rw [HahnSeries.mem_support, coeff_huffing] at hi
    rw [HahnSeries.mem_support]; intro h0; simp [h0] at hi
  ext n
  rw [coeff_huffing, HahnSeries.coeff_mul_left' g.isPWO_support hsupp]
  split_ifs with hdvd
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rcases Finset.mem_antidiagonal.mp hij with ⟨_, hFij, rfl⟩
    have hdvd2 : (M : ℤ) ∣ ij.2 := by by_contra hnd; exact hFij (hF_zero ij.2 hnd)
    have hdvd1 : (M : ℤ) ∣ ij.1 := by simpa using dvd_sub hdvd hdvd2
    simp [coeff_huffing, hdvd1]
  · symm
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rcases Finset.mem_antidiagonal.mp hij with ⟨_, hFij, rfl⟩
    have hdvd2 : (M : ℤ) ∣ ij.2 := by by_contra hnd; exact hFij (hF_zero ij.2 hnd)
    have hnd1 : ¬ (M : ℤ) ∣ ij.1 := fun hdvd1 ↦ hdvd (dvd_add hdvd1 hdvd2)
    simp [coeff_huffing, hnd1]

/-- Left module-projection law: if `huffing M F = F`, then
`huffing M (F * g) = F * huffing M g`. -/
theorem huffing_mul_of_huffing_eq_self_left {R : Type*} [Semiring R] (M : ℕ) (F g : R⸨X⸩)
    (hF : huffing M F = F) : huffing M (F * g) = F * huffing M g := by
  have hF_zero : ∀ i : ℤ, ¬ (M : ℤ) ∣ i → F.coeff i = 0 := fun i hi ↦ by
    simpa [coeff_huffing, hi] using (congr_arg (fun s : R⸨X⸩ ↦ s.coeff i) hF).symm
  have hsupp : (huffing M g).support ⊆ g.support := fun j hj ↦ by
    rw [HahnSeries.mem_support, coeff_huffing] at hj
    rw [HahnSeries.mem_support]; intro h0; simp [h0] at hj
  ext n
  rw [coeff_huffing, HahnSeries.coeff_mul_right' g.isPWO_support hsupp]
  split_ifs with hdvd
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rcases Finset.mem_antidiagonal.mp hij with ⟨hFij, _, rfl⟩
    have hdvd1 : (M : ℤ) ∣ ij.1 := by by_contra hnd; exact hFij (hF_zero ij.1 hnd)
    have hdvd2 : (M : ℤ) ∣ ij.2 := by simpa using dvd_sub hdvd hdvd1
    simp [coeff_huffing, hdvd2]
  · symm
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rcases Finset.mem_antidiagonal.mp hij with ⟨hFij, _, rfl⟩
    have hdvd1 : (M : ℤ) ∣ ij.1 := by by_contra hnd; exact hFij (hF_zero ij.1 hnd)
    have hnd2 : ¬ (M : ℤ) ∣ ij.2 := fun hdvd2 ↦ hdvd (dvd_add hdvd1 hdvd2)
    simp [coeff_huffing, hnd2]

/-- Right projection formula for `huffing` and `expandLaurent`. -/
theorem huffing_mul_expandLaurent {R : Type*} [Semiring R] (M : ℕ) (hM : M ≠ 0) (g f : R⸨X⸩) :
    huffing M (g * expandLaurent M hM f) = huffing M g * expandLaurent M hM f :=
  huffing_mul_of_huffing_eq_self M g (expandLaurent M hM f) (huffing_expandLaurent M hM f)

/-- Left projection formula for `huffing` and `expandLaurent`. -/
theorem huffing_expandLaurent_mul {R : Type*} [Semiring R] (M : ℕ) (hM : M ≠ 0) (f g : R⸨X⸩) :
    huffing M (expandLaurent M hM f * g) = expandLaurent M hM f * huffing M g :=
  huffing_mul_of_huffing_eq_self_left M (expandLaurent M hM f) g (huffing_expandLaurent M hM f)

end HuffingMul

section HuffingField
variable {K : Type*} [Field K]

/-- Over a field, if `f ≠ 0` and `huffing M (g * expandLaurent M hM f) = 0`, then
`huffing M g = 0`. -/
theorem huffing_eq_zero_of_mul_expandLaurent_eq_zero {M : ℕ} (hM : M ≠ 0) {g f : K⸨X⸩}
    (hf : f ≠ 0) (h : huffing M (g * expandLaurent M hM f) = 0) : huffing M g = 0 := by
  rw [huffing_mul_expandLaurent] at h
  exact (mul_eq_zero.mp h).resolve_right ((expandLaurent_eq_zero_iff M hM f).not.mpr hf)

/-- If `w` is not divisible by `M`, then `qVar K ^ w * expandLaurent M hM f` lies in the kernel
of `huffing M`. -/
theorem huffing_qVar_zpow_mul_expandLaurent_eq_zero {M : ℕ} (hM : M ≠ 0) {w : ℤ}
    (hw : ¬ (M : ℤ) ∣ w) (f : K⸨X⸩) :
    huffing M (qVar K ^ w * expandLaurent M hM f) = 0 := by
  rw [huffing_mul_expandLaurent, qVar_zpow, huffing_single,
    ite_eq_right_iff.mpr fun hdvd ↦ (hw hdvd).elim, zero_mul]

/-- `huffing M (qVar K ^ (-w) * g) = 0` holds if and only if all coefficients of `g` along the
residue class `M * n + w` vanish. -/
theorem huffing_qVar_neg_zpow_mul_eq_zero_iff (M : ℕ) (w : ℤ) (g : K⸨X⸩) :
    huffing M (qVar K ^ (-w) * g) = 0 ↔ ∀ n : ℤ, g.coeff ((M : ℤ) * n + w) = 0 := by
  rw [HahnSeries.ext_iff, funext_iff]
  constructor
  · intro h n
    have hn := h ((M : ℤ) * n)
    rw [coeff_huffing, ite_eq_left_iff.mpr fun hnd ↦ (hnd (dvd_mul_right (M : ℤ) n)).elim,
      coeff_qVar_zpow_mul, sub_neg_eq_add, HahnSeries.coeff_zero] at hn
    exact hn
  · intro h k
    rw [coeff_huffing, HahnSeries.coeff_zero]
    split_ifs with hdvd
    · obtain ⟨n, rfl⟩ := hdvd; rw [coeff_qVar_zpow_mul, sub_neg_eq_add]; exact h n
    · rfl

/-- The $M$-huffing operator does not increase the `X`-adic valuation. -/
theorem valuation_huffing_le (M : ℕ) (f : K⸨X⸩) : Valued.v (huffing M f) ≤ Valued.v f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hvf : Valued.v f ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hf
    rw [valuation_le_iff_coeff_lt_log_eq_zero K hvf]
    have hself : ∀ n : ℤ, n < -WithZero.log (Valued.v f) → f.coeff n = 0 :=
      (valuation_le_iff_coeff_lt_log_eq_zero K hvf).mp le_rfl
    intro n hn; rw [coeff_huffing]; split_ifs
    · exact hself n hn
    · rfl

/-- `huffing M` is continuous with respect to the `X`-adic topology on `K⸨X⸩`. -/
theorem continuous_huffing (M : ℕ) : Continuous (huffing M : K⸨X⸩ → K⸨X⸩) := by
  refine continuous_of_continuousAt_zero (AddMonoidHom.mk' (huffing M) (huffing_add M)) ?_
  rw [ContinuousAt, AddMonoidHom.mk'_apply, huffing_zero]
  refine tendsto_zero_of_forall_ne_zero fun c hc ↦ ?_
  refine Filter.mem_of_superset (nhds_zero_mem_of_ne_zero hc) fun x hx ↦ ?_
  exact lt_of_le_of_lt (valuation_huffing_le M x) hx

/-- `huffing M` preserves `HasSum`. -/
theorem hasSum_huffing {ι : Type*} (M : ℕ) {f : ι → K⸨X⸩} {g : K⸨X⸩} (hf : HasSum f g) :
    HasSum (fun i ↦ huffing M (f i)) (huffing M g) :=
  hf.map (AddMonoidHom.mk' (huffing M) (huffing_add M)) (continuous_huffing M)

/-- `huffing M` commutes with `tsum` on summable families. -/
theorem huffing_tsum {ι : Type*} (M : ℕ) {f : ι → K⸨X⸩} (hf : Summable f) :
    huffing M (∑' i, f i) = ∑' i, huffing M (f i) :=
  (hasSum_huffing M hf.hasSum).tsum_eq.symm

/-- For a summable family in `K⸨X⸩` and any fixed exponent `n : ℤ`, only finitely many terms
have a nonzero `n`-th coefficient. -/
theorem finite_support_coeff_of_summable {ι : Type*} {f : ι → K⸨X⸩} (hf : Summable f) (n : ℤ) :
    (Function.support fun i ↦ (f i).coeff n).Finite := by
  have hc : (WithZero.exp (-(n + 1)) : ℤᵐ⁰) ≠ 0 := WithZero.coe_ne_zero
  have hev : ∀ᶠ i in cofinite, f i ∈ {x : K⸨X⸩ | Valued.v x < WithZero.exp (-(n + 1))} :=
    hf.tendsto_cofinite_zero (nhds_zero_mem_of_ne_zero hc)
  rw [eventually_cofinite] at hev
  exact hev.subset fun i hi hmem ↦
    hi (coeff_zero_of_lt_valuation K (le_of_lt hmem) (lt_add_one n))

/-- Termwise coefficient extraction for summable Laurent series families via `finsum`. -/
theorem coeff_tsum {ι : Type*} {f : ι → K⸨X⸩} (hf : Summable f) (n : ℤ) :
    (∑' i, f i).coeff n = ∑ᶠ i, (f i).coeff n := by
  classical
  have hfin := finite_support_coeff_of_summable hf n
  let S : Finset ι := hfin.toFinset
  have hS : ∀ᶠ t : Finset ι in atTop, S ⊆ t := eventually_atTop.mpr ⟨S, fun _ ht ↦ ht⟩
  have hlim :
      ∀ᶠ t : Finset ι in atTop,
        Valued.v ((∑ i ∈ t, f i) - ∑' i, f i) < WithZero.exp (-(n + 1)) := by
    have hnhds :
        {x : K⸨X⸩ | Valued.v (x - ∑' i, f i) < WithZero.exp (-(n + 1))} ∈ 𝓝 (∑' i, f i) := by
      rw [Valued.mem_nhds]
      have hne : Valued.v.restrict (HahnSeries.single (n + 1) (1 : K)) ≠ 0 := fun h0 ↦
        (Valuation.ne_zero_iff Valued.v).mpr (HahnSeries.single_ne_zero one_ne_zero)
          (MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff.mp h0)
      refine ⟨Units.mk0 (Valued.v.restrict (HahnSeries.single (n + 1) (1 : K))) hne,
        fun x hx ↦ ?_⟩
      rwa [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff,
        valuation_single_zpow] at hx
    exact hf.hasSum hnhds
  obtain ⟨t, htS, htlim⟩ := (hS.and hlim).exists
  have hcoeff_eq : (∑ i ∈ t, f i).coeff n = (∑' i, f i).coeff n :=
    eq_coeff_of_valuation_sub_lt K (le_of_lt htlim) (lt_add_one n)
  rw [← hcoeff_eq, HahnSeries.coeff_sum]
  symm
  rw [finsum_eq_sum (fun i ↦ (f i).coeff n) hfin]
  exact Finset.sum_subset htS fun i _ hiS ↦ by simpa [S, Function.mem_support] using hiS

end HuffingField

end LaurentSeries
