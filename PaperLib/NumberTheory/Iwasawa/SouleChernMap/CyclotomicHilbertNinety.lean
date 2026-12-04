module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.SteinbergNormDescent
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent

/-!
# Coprime Cyclotomic Descent, Root-of-Unity $K_2$-Torsion Symbols, and Tate's Divisible Diagram

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Iwasawa.SouleChernMap.SteinbergNormDescent`, this module formalizes
Tate's prime-power Bockstein snake ladder, projective-limit $p$-primary torsion comparison, and
combined cyclotomic-descent synthesis, following J. Tate (*Invent. Math.* **36**, 1976, §2
Proposition 2.3, §3 Theorem 3.1, §5 Theorem 5.1, and §6 Theorems 6.1–6.2) and C. Soulé
(*Invent. Math.* **55**, 1979, §III):

1. **Prime-power Bockstein exactness and divisible ladder propagation**: prime-power transitions
   `quotBocksteinIn` and `quotBocksteinOut` on $K / p^n K$, middle exactness and torsion kernel
   identification, inductive injectivity/surjectivity/bijectivity propagation from $h_1$ to all
   $h_n$ (`tate_injective_of_bockstein_ladder`, `tate_surjective_of_bockstein_ladder`,
   `tate_bijective_of_bockstein_ladder`), and $p$-divisible universal-coefficient specialization
   (`tate_injective_of_pDivisible_univCoeff`, `tate_bijective_of_pDivisible_univCoeff`).
2. **Projective-limit completion and $p$-primary torsion isomorphisms**: infinitely $p$-divisible
   subgroup `pInfSubgroup`, $p$-adic completion `pAdicProjLim`, completion kernel identification
   `ker_toPAdicProjLim`, bounded-reduced-exponent torsion isomorphisms
   (`reducedPPowerTorsionEquivProjLim`, `pPowerTorsionEquivProjLimOfBounded`), and Tate's Theorems
   3.1, 6.1, and 6.2 comparisons (`tateReducedPPowerTorsionEquivProjLim`,
   `tateThm62TorsionEquivCotorsion`).
3. **Combined cyclotomic-descent, root-of-unity torsion, and divisible Bockstein synthesis**:
   prime-cyclotomic transfer–restriction isomorphisms over $\mathbb{Z}/p^n\mathbb{Z}$ and
   $\mathbb{Z}_p$ (`cyclotomicGalZModTransferEquiv`, `cyclotomicGalPadicTransferEquiv`),
   inclusion of prime-power root-of-unity torsion symbols into $K_2^{\mathrm{M}}(E)[p^\infty]$
   (`rootTorsionSymbol_mem_pPowerTorsion`), and end-to-end mod-$p$-to-$p^\infty$ universal-coeff
   isomorphism (`tateDivisibleUnivCoeffProjLimEquiv`).
4. **Concrete witnesses and sharpness counterexamples**: $p^\infty \mathbb{Z} = \bot$ and
   injectivity of $\mathbb{Z} \hookrightarrow \widehat{\mathbb{Z}}_p$, $p^\infty \mathbb{Q} = \top$,
   nontrivial finite torsion isomorphism on $\mathbb{Z}/p\mathbb{Z}$, and sharpness of
   left-exactness $0 \to H_1 \xrightarrow{j_n} H_{n + 1}$ on $K = \mathbb{Z}/p^2\mathbb{Z}$
   (`bockstein_counterexample_not_injective_h2`).

## Main declarations

* `Iwasawa.CyclotomicHilbertNinety.quotBocksteinIn`,
  `Iwasawa.CyclotomicHilbertNinety.quotBocksteinOut`,
  `Iwasawa.CyclotomicHilbertNinety.exact_quotBocksteinIn_quotBocksteinOut`,
  `Iwasawa.CyclotomicHilbertNinety.ker_quotBocksteinIn_eq_map_torsionBy`.
* `Iwasawa.CyclotomicHilbertNinety.tate_injective_of_bockstein_ladder`,
  `Iwasawa.CyclotomicHilbertNinety.tate_surjective_of_bockstein_ladder`,
  `Iwasawa.CyclotomicHilbertNinety.tate_bijective_of_bockstein_ladder`,
  `Iwasawa.CyclotomicHilbertNinety.univCoeffTorsionEquiv`,
  `Iwasawa.CyclotomicHilbertNinety.tate_injective_of_pDivisible_univCoeff`,
  `Iwasawa.CyclotomicHilbertNinety.tate_bijective_of_pDivisible_univCoeff`.
* `Iwasawa.CyclotomicHilbertNinety.pInfSubgroup`,
  `Iwasawa.CyclotomicHilbertNinety.invLimSubmodule`,
  `Iwasawa.CyclotomicHilbertNinety.pAdicProjLim`,
  `Iwasawa.CyclotomicHilbertNinety.toPAdicProjLim`,
  `Iwasawa.CyclotomicHilbertNinety.reducedPPowerTorsionEquivProjLim`,
  `Iwasawa.CyclotomicHilbertNinety.pPowerTorsionEquivProjLimOfBounded`,
  `Iwasawa.CyclotomicHilbertNinety.tateReducedPPowerTorsionEquivProjLim`,
  `Iwasawa.CyclotomicHilbertNinety.tateThm62TorsionEquivCotorsion`.
* `Iwasawa.CyclotomicHilbertNinety.cyclotomicGalZModTransferEquiv`,
  `Iwasawa.CyclotomicHilbertNinety.cyclotomicGalPadicTransferEquiv`,
  `Iwasawa.CyclotomicHilbertNinety.rootTorsionSymbol_mem_pPowerTorsion`,
  `Iwasawa.CyclotomicHilbertNinety.tateDivisibleUnivCoeffProjLimEquiv`.
* `Iwasawa.CyclotomicHilbertNinety.pInfSubgroup_int_eq_bot`,
  `Iwasawa.CyclotomicHilbertNinety.pInfSubgroup_rat_eq_top`,
  `Iwasawa.CyclotomicHilbertNinety.zmodPPowTorsionEquivProjLim`,
  `Iwasawa.CyclotomicHilbertNinety.bockstein_counterexample_not_injective_h2`.
-/

public section

open Function Representation Submodule
open scoped Pointwise Cyclotomic

namespace PaperLib.NumberTheory.Iwasawa.CyclotomicHilbertNinety

/-! ### 1. Prime-Power Bockstein Exactness and Divisible Ladder Propagation -/

section TateBocksteinLadder

private theorem mem_zsmul_top_iff {K : Type*} [AddCommGroup K] (r : ℤ) (x : K) :
    x ∈ r • (⊤ : Submodule ℤ K) ↔ ∃ y : K, r • y = x := by
  constructor
  · rintro ⟨y, -, hy⟩
    simp only [DistribSMul.toLinearMap_apply] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_pointwise_smul y r ⊤ trivial

/-- Prime-power Bockstein inclusion $\iota_{K, p, m, n} : K / p^m K \toₗ[\mathbb{Z}]
K / p^{n + m} K$ sending $[x]_{p^m} \mapsto [p^n \cdot x]_{p^{n + m}}$. -/
@[expose]
noncomputable def quotBocksteinIn (K : Type*) [AddCommGroup K] (p m n : ℕ) :
    QuotSMulTop (p ^ m : ℤ) K →ₗ[ℤ] QuotSMulTop (p ^ (n + m) : ℤ) K :=
  Submodule.liftQ ((p ^ m : ℤ) • (⊤ : Submodule ℤ K))
    (((p ^ (n + m) : ℤ) • (⊤ : Submodule ℤ K)).mkQ ∘ₗ LinearMap.lsmul ℤ K (p ^ n : ℤ)) <| by
      intro x hx
      obtain ⟨y, rfl⟩ := (mem_zsmul_top_iff (p ^ m : ℤ) x).mp hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.lsmul_apply, smul_smul, ← pow_add]
      exact (mem_zsmul_top_iff (p ^ (n + m) : ℤ) _).mpr ⟨y, rfl⟩

/-- Evaluation of `quotBocksteinIn` on $[x]_{p^m}$. -/
@[simp]
theorem quotBocksteinIn_mk (K : Type*) [AddCommGroup K] (p m n : ℕ) (x : K) :
    quotBocksteinIn K p m n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((p ^ n : ℤ) • x) := rfl

/-- Prime-power Bockstein reduction $\pi_{K, p, m, n} : K / p^{n + m} K \toₗ[\mathbb{Z}]
K / p^n K$ sending $[x]_{p^{n + m}} \mapsto [x]_{p^n}$. -/
@[expose]
noncomputable def quotBocksteinOut (K : Type*) [AddCommGroup K] (p m n : ℕ) :
    QuotSMulTop (p ^ (n + m) : ℤ) K →ₗ[ℤ] QuotSMulTop (p ^ n : ℤ) K :=
  Submodule.factor <| by
    intro x hx
    obtain ⟨y, rfl⟩ := (mem_zsmul_top_iff (p ^ (n + m) : ℤ) x).mp hx
    rw [pow_add, mul_smul]
    exact (mem_zsmul_top_iff (p ^ n : ℤ) _).mpr ⟨(p ^ m : ℤ) • y, rfl⟩

/-- Evaluation of `quotBocksteinOut` on $[x]_{p^{n + m}}$. -/
@[simp]
theorem quotBocksteinOut_mk (K : Type*) [AddCommGroup K] (p m n : ℕ) (x : K) :
    quotBocksteinOut K p m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- Surjectivity of `quotBocksteinOut K p m n`. -/
theorem quotBocksteinOut_surjective (K : Type*) [AddCommGroup K] (p m n : ℕ) :
    Surjective (quotBocksteinOut K p m n) := fun q ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- Middle exactness of $K / p^m K \xrightarrow{\iota_{m, n}} K / p^{n + m} K
\xrightarrow{\pi_{m, n}} K / p^n K$. -/
theorem exact_quotBocksteinIn_quotBocksteinOut (K : Type*) [AddCommGroup K] (p m n : ℕ) :
    Exact (quotBocksteinIn K p m n) (quotBocksteinOut K p m n) := fun q ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [quotBocksteinOut_mk, Submodule.Quotient.mk_eq_zero, mem_zsmul_top_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← hz, quotBocksteinIn_mk, quotBocksteinOut_mk, Submodule.Quotient.mk_eq_zero,
      mem_zsmul_top_iff]
    exact ⟨y, rfl⟩

/-- Kernel characterization: $\ker(\iota_{K, p, m, n})$ equals the image of $K[p^n]$ in
$K / p^m K$. -/
theorem ker_quotBocksteinIn_eq_map_torsionBy (K : Type*) [AddCommGroup K] (p m n : ℕ) :
    LinearMap.ker (quotBocksteinIn K p m n) =
      (Submodule.torsionBy ℤ K (p ^ n : ℤ)).map
        ((p ^ m : ℤ) • (⊤ : Submodule ℤ K)).mkQ := by
  ext q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, quotBocksteinIn_mk, Submodule.Quotient.mk_eq_zero, mem_zsmul_top_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨y - (p ^ m : ℤ) • z, ?_, ?_⟩
    · rw [SetLike.mem_coe, Submodule.mem_torsionBy_iff, smul_sub, smul_smul, ← pow_add, hz,
        sub_self]
    · rw [Submodule.mkQ_apply, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff,
        mem_zsmul_top_iff]
      exact ⟨z, rfl⟩
  · rintro ⟨t, ht, hteq⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq, mem_zsmul_top_iff] at hteq
    obtain ⟨z, hz⟩ := hteq
    refine ⟨-z, ?_⟩
    have ht0 : (p ^ n : ℤ) • t = 0 := (Submodule.mem_torsionBy_iff (p ^ n : ℤ) t).mp ht
    have hy_eq : y = t - (p ^ m : ℤ) • z := by rw [hz]; abel
    rw [hy_eq, smul_sub, ht0, zero_sub, smul_neg, smul_smul, ← pow_add]

/-- **Tate's Bockstein injectivity propagation (Tate 1976, Prop. 2.3 / Thm. 6.1)**: if $h_1$ is
injective and each $j_n : H_1 \to+ H_{n + 1}$ ($n \ge 1$) is injective, then $h_n$ is injective for
all $n \ge 1$. -/
theorem tate_injective_of_bockstein_ladder {K : Type*} [AddCommGroup K] {p : ℕ}
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (j : ∀ n, H 1 →+ H (n + 1)) (q : ∀ n, H (n + 1) →+ H n)
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x, h (n + 1) (quotBocksteinIn K p 1 n x) = j n (h 1 x))
    (hcomm_out : ∀ n, 1 ≤ n → ∀ y, q n (h (n + 1) y) = h n (quotBocksteinOut K p 1 n y))
    (hh₁ : Injective (h 1)) (hj : ∀ n, 1 ≤ n → Injective (j n)) :
    ∀ n, 1 ≤ n → Injective (h n) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero => exact hh₁
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    refine (injective_iff_map_eq_zero (h ((k + 1) + 1))).mpr fun u hu ↦ ?_
    have hqu : h (k + 1) (quotBocksteinOut K p 1 (k + 1) u) = 0 := by
      rw [← hcomm_out (k + 1) hk1 u, hu, map_zero]
    have hout0 := (injective_iff_map_eq_zero (h (k + 1))).mp ih _ hqu
    obtain ⟨v, rfl⟩ := (exact_quotBocksteinIn_quotBocksteinOut K p 1 (k + 1) u).mp hout0
    have hjv : j (k + 1) (h 1 v) = 0 := (hcomm_in (k + 1) hk1 v).symm.trans hu
    have hv0 : v = 0 :=
      (injective_iff_map_eq_zero (h 1)).mp hh₁ v
        ((injective_iff_map_eq_zero (j (k + 1))).mp (hj (k + 1) hk1) _ hjv)
    rw [hv0, map_zero]

/-- **Tate's Bockstein surjectivity propagation (Tate 1976, Prop. 2.3)**: if $h_1$ is surjective
and $(j_n, q_n)$ is exact for all $n \ge 1$, then $h_n$ and $q_n$ are surjective for all $n \ge 1$.
-/
theorem tate_surjective_of_bockstein_ladder {K : Type*} [AddCommGroup K] {p : ℕ}
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (j : ∀ n, H 1 →+ H (n + 1)) (q : ∀ n, H (n + 1) →+ H n)
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x, h (n + 1) (quotBocksteinIn K p 1 n x) = j n (h 1 x))
    (hcomm_out : ∀ n, 1 ≤ n → ∀ y, q n (h (n + 1) y) = h n (quotBocksteinOut K p 1 n y))
    (hh₁ : Surjective (h 1)) (hex : ∀ n, 1 ≤ n → Exact (j n) (q n)) :
    (∀ n, 1 ≤ n → Surjective (h n)) ∧ (∀ n, 1 ≤ n → Surjective (q n)) := by
  have hsurj : ∀ n, 1 ≤ n → Surjective (h n) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction k with
    | zero => exact hh₁
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      intro z
      obtain ⟨xbar, hxbar⟩ := ih (q (k + 1) z)
      obtain ⟨xtilde, rfl⟩ := quotBocksteinOut_surjective K p 1 (k + 1) xbar
      have hker : q (k + 1) (z - h ((k + 1) + 1) xtilde) = 0 := by
        rw [map_sub, hcomm_out (k + 1) hk1 xtilde, hxbar, sub_self]
      obtain ⟨w, hw⟩ := (hex (k + 1) hk1 (z - h ((k + 1) + 1) xtilde)).mp hker
      obtain ⟨v, rfl⟩ := hh₁ w
      refine ⟨xtilde + quotBocksteinIn K p 1 (k + 1) v, ?_⟩
      rw [map_add, hcomm_in (k + 1) hk1 v, hw, add_sub_cancel]
  refine ⟨hsurj, fun n hn y ↦ ?_⟩
  obtain ⟨xbar, rfl⟩ := hsurj n hn y
  obtain ⟨xtilde, rfl⟩ := quotBocksteinOut_surjective K p 1 n xbar
  exact ⟨h (n + 1) xtilde, hcomm_out n hn xtilde⟩

/-- **Tate's Bockstein bijectivity propagation**: if $h_1$ is bijective and
$0 \to H_1 \xrightarrow{j_n} H_{n + 1} \xrightarrow{q_n} H_n$ is exact for all $n \ge 1$, then
$h_n$ is bijective for all $n \ge 1$. -/
theorem tate_bijective_of_bockstein_ladder {K : Type*} [AddCommGroup K] {p : ℕ}
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (j : ∀ n, H 1 →+ H (n + 1)) (q : ∀ n, H (n + 1) →+ H n)
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x, h (n + 1) (quotBocksteinIn K p 1 n x) = j n (h 1 x))
    (hcomm_out : ∀ n, 1 ≤ n → ∀ y, q n (h (n + 1) y) = h n (quotBocksteinOut K p 1 n y))
    (hh₁ : Bijective (h 1)) (hj : ∀ n, 1 ≤ n → Injective (j n))
    (hex : ∀ n, 1 ≤ n → Exact (j n) (q n)) :
    ∀ n, 1 ≤ n → Bijective (h n) := fun n hn ↦
  ⟨tate_injective_of_bockstein_ladder h j q hcomm_in hcomm_out hh₁.1 hj n hn,
    (tate_surjective_of_bockstein_ladder h j q hcomm_in hcomm_out hh₁.2 hex).1 n hn⟩

/-- If $A$ is $p$-divisible ($\forall a,\; \exists b,\; p \cdot b = a$), then $A / p^n A$ is
`Subsingleton` for every $n \in \mathbb{N}$. -/
theorem subsingleton_quotSMulTop_pow_of_pDivisible {A : Type*} [AddCommGroup A] {p : ℕ}
    (hdiv : ∀ a : A, ∃ b : A, p • b = a) (n : ℕ) :
    Subsingleton (QuotSMulTop (p ^ n : ℤ) A) := by
  have hpow : ∀ (m : ℕ) (a : A), ∃ b : A, (p ^ m : ℤ) • b = a := fun m ↦ by
    induction m with
    | zero => exact fun a ↦ ⟨a, by simp⟩
    | succ m ih =>
      intro a
      obtain ⟨b, hb⟩ := ih a
      obtain ⟨c, hc⟩ := hdiv b
      refine ⟨c, ?_⟩
      rw [pow_succ, mul_smul, natCast_zsmul, hc, hb]
  refine (subsingleton_iff_forall_eq 0).mpr fun q ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨b, hb⟩ := hpow n a
  rw [Submodule.Quotient.mk_eq_zero, mem_zsmul_top_iff]
  exact ⟨b, hb⟩

/-- In an exact sequence $A / p^n A \xrightarrow{\delta} H \xrightarrow{\rho} B[p^n] \to 0$ with
$A$ $p$-divisible, $\rho$ upgrades to an isomorphism $H \simeq+ B[p^n]$. -/
@[expose]
noncomputable def univCoeffTorsionEquiv {A H B : Type*} [AddCommGroup A] [AddCommGroup H]
    [AddCommGroup B] {p : ℕ} (hdiv : ∀ a : A, ∃ b : A, p • b = a) (n : ℕ)
    (δ : QuotSMulTop (p ^ n : ℤ) A →+ H)
    (ρ : H →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : Exact δ ρ) (hsurj : Surjective ρ) :
    H ≃+ Submodule.torsionBy ℤ B (p ^ n : ℤ) :=
  have hSub : Subsingleton (QuotSMulTop (p ^ n : ℤ) A) :=
    subsingleton_quotSMulTop_pow_of_pDivisible hdiv n
  AddEquiv.ofBijective ρ
    ⟨(injective_iff_map_eq_zero ρ).mpr fun x hx ↦ by
        obtain ⟨z, rfl⟩ := (hex x).mp hx
        rw [Subsingleton.elim z 0, map_zero],
      hsurj⟩

/-- Evaluation of `univCoeffTorsionEquiv` agrees with $\rho$. -/
@[simp]
theorem univCoeffTorsionEquiv_apply {A H B : Type*} [AddCommGroup A] [AddCommGroup H]
    [AddCommGroup B] {p : ℕ} (hdiv : ∀ a : A, ∃ b : A, p • b = a) (n : ℕ)
    (δ : QuotSMulTop (p ^ n : ℤ) A →+ H)
    (ρ : H →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : Exact δ ρ) (hsurj : Surjective ρ) (x : H) :
    univCoeffTorsionEquiv hdiv n δ ρ hex hsurj x = ρ x := rfl

private def torsionIncludePow (B : Type*) [AddCommGroup B] (p n : ℕ) :
    Submodule.torsionBy ℤ B (p ^ 1 : ℤ) →+ Submodule.torsionBy ℤ B (p ^ (n + 1) : ℤ) where
  toFun x := ⟨x.1, (Submodule.mem_torsionBy_iff _ _).mpr <| by
    have hx1 : (p ^ 1 : ℤ) • x.1 = 0 := (Submodule.mem_torsionBy_iff _ _).mp x.2
    rw [pow_add, mul_smul, hx1, smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Transition homomorphism $B[p^{n + 1}] \xrightarrow{\cdot p} B[p^n]$ in the $p$-power torsion
inverse system. -/
@[expose]
def torsionMulP (B : Type*) [AddCommGroup B] (p n : ℕ) :
    Submodule.torsionBy ℤ B (p ^ (n + 1) : ℤ) →+ Submodule.torsionBy ℤ B (p ^ n : ℤ) where
  toFun x := ⟨(p : ℤ) • x.1, (Submodule.mem_torsionBy_iff _ _).mpr <| by
    rw [← mul_smul, ← pow_succ]
    exact (Submodule.mem_torsionBy_iff _ _).mp x.2⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ x.1 y.1)

/-- Coercion of `torsionMulP B p n x` to $B$ equals $p \cdot x$. -/
@[simp]
theorem coe_torsionMulP_apply (B : Type*) [AddCommGroup B] (p n : ℕ)
    (x : Submodule.torsionBy ℤ B (p ^ (n + 1) : ℤ)) :
    (torsionMulP B p n x : B) = (p : ℤ) • x.1 := rfl

private theorem exists_univCoeff_bockstein_bridge {K A B : Type*} [AddCommGroup K]
    [AddCommGroup A] [AddCommGroup B] {p : ℕ} (hdiv : ∀ a : A, ∃ b : A, p • b = a)
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (δ : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ H n)
    (ρ : ∀ n, H n →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : ∀ n, 1 ≤ n → Exact (δ n) (ρ n))
    (hsurj : ∀ n, 1 ≤ n → Surjective (ρ n))
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      (ρ (n + 1) (h (n + 1) (quotBocksteinIn K p 1 n x)) : B) = (ρ 1 (h 1 x) : B))
    (hcomm_out : ∀ n, 1 ≤ n → ∀ y,
      (ρ n (h n (quotBocksteinOut K p 1 n y)) : B) = (p : ℤ) • (ρ (n + 1) (h (n + 1) y) : B)) :
    ∃ (j : ∀ n, H 1 →+ H (n + 1)) (q : ∀ n, H (n + 1) →+ H n),
      (∀ n, 1 ≤ n → ∀ x, h (n + 1) (quotBocksteinIn K p 1 n x) = j n (h 1 x)) ∧
      (∀ n, 1 ≤ n → ∀ y, q n (h (n + 1) y) = h n (quotBocksteinOut K p 1 n y)) ∧
      (∀ n, 1 ≤ n → Injective (j n)) ∧
      (∀ n, 1 ≤ n → Exact (j n) (q n)) := by
  let e : ∀ n (hn : 1 ≤ n), H n ≃+ Submodule.torsionBy ℤ B (p ^ n : ℤ) :=
    fun n hn ↦ univCoeffTorsionEquiv hdiv n (δ n) (ρ n) (hex n hn) (hsurj n hn)
  let j : ∀ n, H 1 →+ H (n + 1) := fun n ↦
    (e (n + 1) (Nat.le_add_left 1 n)).symm.toAddMonoidHom.comp
      ((torsionIncludePow B p n).comp (e 1 le_rfl).toAddMonoidHom)
  let q : ∀ n, H (n + 1) →+ H n
    | 0 => 0
    | m + 1 =>
      (e (m + 1) (Nat.le_add_left 1 m)).symm.toAddMonoidHom.comp
        ((torsionMulP B p (m + 1)).comp
          (e (m + 1 + 1) (Nat.le_add_left 1 (m + 1))).toAddMonoidHom)
  refine ⟨j, q, ?_, ?_, ?_, ?_⟩
  · intro n hn x
    apply (e (n + 1) (Nat.le_add_left 1 n)).injective
    simp only [j, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply,
      e, univCoeffTorsionEquiv_apply]
    exact Subtype.ext (hcomm_in n hn x)
  · intro n hn y
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    apply (e (m + 1) (Nat.le_add_left 1 m)).injective
    simp only [q, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply,
      e, univCoeffTorsionEquiv_apply]
    exact Subtype.ext (hcomm_out (m + 1) hn y).symm
  · intro n _ u v huv
    have hsub : torsionIncludePow B p n (e 1 le_rfl u) =
        torsionIncludePow B p n (e 1 le_rfl v) :=
      (e (n + 1) (Nat.le_add_left 1 n)).symm.injective huv
    have hval : (e 1 le_rfl u : B) = (e 1 le_rfl v : B) :=
      congrArg (Subtype.val : Submodule.torsionBy ℤ B (p ^ (n + 1) : ℤ) → B) hsub
    exact (e 1 le_rfl).injective (Subtype.ext hval)
  · intro n hn w
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨fun hqw ↦ ?_, ?_⟩
    · have hmul0 : torsionMulP B p (m + 1) (e (m + 1 + 1) (Nat.le_add_left 1 (m + 1)) w) = 0 :=
        (injective_iff_map_eq_zero _).mp (e (m + 1) (Nat.le_add_left 1 m)).symm.injective _ hqw
      have hpw : (p ^ 1 : ℤ) • (e (m + 1 + 1) (Nat.le_add_left 1 (m + 1)) w : B) = 0 := by
        rw [pow_one]; exact congrArg Subtype.val hmul0
      refine ⟨(e 1 le_rfl).symm ⟨_, (Submodule.mem_torsionBy_iff _ _).mpr hpw⟩, ?_⟩
      apply (e (m + 1 + 1) (Nat.le_add_left 1 (m + 1))).injective
      simp only [j, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply]
      rfl
    · rintro ⟨u, rfl⟩
      simp only [q, j, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply]
      have hpu : (p : ℤ) • (e 1 le_rfl u : B) = 0 := by
        simpa only [pow_one] using
          (Submodule.mem_torsionBy_iff (p ^ 1 : ℤ) (e 1 le_rfl u : B)).mp (e 1 le_rfl u).2
      rw [show torsionMulP B p (m + 1) (torsionIncludePow B p (m + 1) (e 1 le_rfl u)) = 0 from
        Subtype.ext hpu, map_zero]

/-- **Divisible universal-coefficient injectivity criterion (Tate 1976, Prop. 2.3 / Thm. 6.1)**:
if $A$ is $p$-divisible in exact sequences $A / p^n A \xrightarrow{\delta_n} H_n
\xrightarrow{\rho_n} B[p^n] \to 0$ compatible with $B[p] \hookrightarrow B[p^{n+1}]
\xrightarrow{\cdot p} B[p^n]$, then $h_1$ injective implies $h_n$ injective for all $n \ge 1$. -/
theorem tate_injective_of_pDivisible_univCoeff {K A B : Type*} [AddCommGroup K] [AddCommGroup A]
    [AddCommGroup B] {p : ℕ} (hdiv : ∀ a : A, ∃ b : A, p • b = a)
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (δ : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ H n)
    (ρ : ∀ n, H n →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : ∀ n, 1 ≤ n → Exact (δ n) (ρ n))
    (hsurj : ∀ n, 1 ≤ n → Surjective (ρ n))
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      (ρ (n + 1) (h (n + 1) (quotBocksteinIn K p 1 n x)) : B) = (ρ 1 (h 1 x) : B))
    (hcomm_out : ∀ n, 1 ≤ n → ∀ y,
      (ρ n (h n (quotBocksteinOut K p 1 n y)) : B) = (p : ℤ) • (ρ (n + 1) (h (n + 1) y) : B))
    (hh₁ : Injective (h 1)) :
    ∀ n, 1 ≤ n → Injective (h n) := by
  obtain ⟨j, q, hci, hco, hj, -⟩ :=
    exists_univCoeff_bockstein_bridge hdiv δ ρ hex hsurj h hcomm_in hcomm_out
  exact tate_injective_of_bockstein_ladder h j q hci hco hh₁ hj

/-- **Divisible universal-coefficient bijectivity criterion**: under the hypotheses of
`tate_injective_of_pDivisible_univCoeff`, if $h_1$ is bijective, then $h_n$ is bijective for all
$n \ge 1$. -/
theorem tate_bijective_of_pDivisible_univCoeff {K A B : Type*} [AddCommGroup K] [AddCommGroup A]
    [AddCommGroup B] {p : ℕ} (hdiv : ∀ a : A, ∃ b : A, p • b = a)
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (δ : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ H n)
    (ρ : ∀ n, H n →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : ∀ n, 1 ≤ n → Exact (δ n) (ρ n))
    (hsurj : ∀ n, 1 ≤ n → Surjective (ρ n))
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      (ρ (n + 1) (h (n + 1) (quotBocksteinIn K p 1 n x)) : B) = (ρ 1 (h 1 x) : B))
    (hcomm_out : ∀ n, 1 ≤ n → ∀ y,
      (ρ n (h n (quotBocksteinOut K p 1 n y)) : B) = (p : ℤ) • (ρ (n + 1) (h (n + 1) y) : B))
    (hh₁ : Bijective (h 1)) :
    ∀ n, 1 ≤ n → Bijective (h n) := by
  obtain ⟨j, q, hci, hco, hj, hex'⟩ :=
    exists_univCoeff_bockstein_bridge hdiv δ ρ hex hsurj h hcomm_in hcomm_out
  exact tate_bijective_of_bockstein_ladder h j q hci hco hh₁ hj hex'

end TateBocksteinLadder

/-! ### 2. Projective-Limit Completion and Tate's $p$-Primary Torsion Isomorphisms -/

section TateProjLimTorsion

/-- The infinitely $p$-divisible subgroup $p^\infty K = \bigcap_{n \in \mathbb{N}} p^n K$. -/
@[expose]
def pInfSubgroup (p : ℕ) (K : Type*) [AddCommGroup K] : Submodule ℤ K :=
  ⨅ n : ℕ, (p ^ n : ℤ) • (⊤ : Submodule ℤ K)

/-- Membership in `pInfSubgroup p K` holds iff $x \in p^n K$ for every $n \in \mathbb{N}$. -/
theorem mem_pInfSubgroup_iff {p : ℕ} {K : Type*} [AddCommGroup K] {x : K} :
    x ∈ pInfSubgroup p K ↔ ∀ n : ℕ, x ∈ (p ^ n : ℤ) • (⊤ : Submodule ℤ K) :=
  Submodule.mem_iInf _

/-- Projective limit $\varprojlim_{n \in \mathbb{N}} H_n$ of an inverse system $(H_n, q_n)$. -/
@[expose]
def invLimSubmodule {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] (q : ∀ n, H (n + 1) →+ H n) :
    Submodule ℤ (∀ n : ℕ, H n) where
  carrier := {z | ∀ n : ℕ, q n (z (n + 1)) = z n}
  zero_mem' n := map_zero (q n)
  add_mem' {x y} hx hy n := by rw [Pi.add_apply, map_add, hx n, hy n, Pi.add_apply]
  smul_mem' c {x} hx n := by rw [Pi.smul_apply, map_zsmul, hx n, Pi.smul_apply]

/-- The $p$-adic projective-limit completion $\widehat{K}_p = \varprojlim_n K / p^n K$ as a
$\mathbb{Z}$-submodule of $\prod_{n \in \mathbb{N}} K / p^n K$. -/
noncomputable abbrev pAdicProjLim (p : ℕ) (K : Type*) [AddCommGroup K] :
    Submodule ℤ (∀ n : ℕ, QuotSMulTop (p ^ n : ℤ) K) :=
  invLimSubmodule (H := fun n ↦ QuotSMulTop (p ^ n : ℤ) K)
    (fun n ↦ (quotBocksteinOut K p 1 n).toAddMonoidHom)

/-- Canonical completion homomorphism $c_K : K \toₗ[\mathbb{Z}] \widehat{K}_p$. -/
@[expose]
noncomputable def toPAdicProjLim (p : ℕ) (K : Type*) [AddCommGroup K] :
    K →ₗ[ℤ] pAdicProjLim p K where
  toFun x := ⟨fun n ↦ (Submodule.Quotient.mk x : QuotSMulTop (p ^ n : ℤ) K), fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `toPAdicProjLim p K x` at level $n$ is $[x]_{p^n}$. -/
@[simp]
theorem toPAdicProjLim_apply_coe (p : ℕ) (K : Type*) [AddCommGroup K] (x : K) (n : ℕ) :
    (toPAdicProjLim p K x).1 n = (Submodule.Quotient.mk x : QuotSMulTop (p ^ n : ℤ) K) := rfl

/-- The kernel of $c_K : K \to \widehat{K}_p$ equals $p^\infty K$. -/
@[simp]
theorem ker_toPAdicProjLim (p : ℕ) (K : Type*) [AddCommGroup K] :
    LinearMap.ker (toPAdicProjLim p K) = pInfSubgroup p K := by
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff, funext_iff, mem_pInfSubgroup_iff]
  refine forall_congr' fun n ↦ ?_
  rw [toPAdicProjLim_apply_coe, Submodule.coe_zero, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]

/-- Induced homomorphism $\overline{c}_K : K[p^\infty] / (K[p^\infty] \cap p^\infty K)
\toₗ[\mathbb{Z}] \widehat{K}_p[p^\infty]$. -/
@[expose]
noncomputable def reducedPPowerTorsionToProjLim (p : ℕ) (K : Type*) [AddCommGroup K] :
    (TauCeti.pPowerTorsion p ℤ K ⧸
        (pInfSubgroup p K).comap (TauCeti.pPowerTorsion p ℤ K).subtype) →ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (pAdicProjLim p K) :=
  Submodule.liftQ ((pInfSubgroup p K).comap (TauCeti.pPowerTorsion p ℤ K).subtype)
    (((toPAdicProjLim p K).comp (TauCeti.pPowerTorsion p ℤ K).subtype).codRestrict
      (TauCeti.pPowerTorsion p ℤ (pAdicProjLim p K)) fun x ↦
        TauCeti.mapsTo_pPowerTorsion (toPAdicProjLim p K) x.2)
    fun x hx ↦ by
      rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.coe_zero, ← LinearMap.mem_ker, ker_toPAdicProjLim]
      exact hx

/-- Unconditional injectivity of $\overline{c}_K : K[p^\infty] / (K[p^\infty] \cap p^\infty K)
\hookrightarrow \widehat{K}_p[p^\infty]$. -/
theorem reducedPPowerTorsionToProjLim_injective (p : ℕ) (K : Type*) [AddCommGroup K] :
    Injective (reducedPPowerTorsionToProjLim p K) := by
  refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, ← ker_toPAdicProjLim]
  exact congrArg Subtype.val hq

/-- If $p^e \cdot K[p^\infty] \subseteq p^\infty K$, then $K[p^\infty] \cap p^n K =
K[p^\infty] \cap p^\infty K$ for all $n \ge e$. -/
theorem pPowerTorsion_inf_pow_eq_inf_pInf {p : ℕ} {K : Type*} [AddCommGroup K] {e : ℕ}
    (hbound : ∀ y ∈ TauCeti.pPowerTorsion p ℤ K, p ^ e • y ∈ pInfSubgroup p K)
    {n : ℕ} (hne : e ≤ n) :
    TauCeti.pPowerTorsion p ℤ K ⊓ (p ^ n : ℤ) • (⊤ : Submodule ℤ K) =
      TauCeti.pPowerTorsion p ℤ K ⊓ pInfSubgroup p K := by
  refine le_antisymm ?_ (inf_le_inf_left _ fun x hx ↦ mem_pInfSubgroup_iff.mp hx n)
  rintro x ⟨hxt, hxn⟩
  refine ⟨hxt, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hne
  obtain ⟨z, rfl⟩ := (mem_zsmul_top_iff (p ^ (e + d) : ℤ) x).mp hxn
  obtain ⟨k, hk⟩ := TauCeti.mem_pPowerTorsion_iff.mp hxt
  have hzt : (p ^ d : ℤ) • z ∈ TauCeti.pPowerTorsion p ℤ K := by
    rw [TauCeti.mem_pPowerTorsion_iff]
    refine ⟨k + e, ?_⟩
    rw [← natCast_zsmul, Nat.cast_pow, smul_smul, ← pow_add,
      show k + e + d = k + (e + d) by omega, pow_add, mul_smul, ← Nat.cast_pow, natCast_zsmul]
    exact hk
  have hb := hbound ((p ^ d : ℤ) • z) hzt
  rwa [← natCast_zsmul, Nat.cast_pow, smul_smul, ← pow_add] at hb

/-- When $p^e \cdot y = 0$ for all $y \in K[p^\infty]$, $K[p^\infty] \cap p^\infty K = \bot$. -/
theorem pPowerTorsion_inf_pInf_eq_bot_of_bounded {p : ℕ} {K : Type*} [AddCommGroup K] {e : ℕ}
    (hzero : ∀ y ∈ TauCeti.pPowerTorsion p ℤ K, p ^ e • y = 0) :
    TauCeti.pPowerTorsion p ℤ K ⊓ pInfSubgroup p K = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxt, hxp⟩
  rw [Submodule.mem_bot]
  obtain ⟨z, hz⟩ := (mem_zsmul_top_iff (p ^ e : ℤ) x).mp (mem_pInfSubgroup_iff.mp hxp e)
  have hzeq : p ^ e • z = x := by
    rw [← natCast_zsmul, Nat.cast_pow]; exact hz
  obtain ⟨k, hk⟩ := TauCeti.mem_pPowerTorsion_iff.mp hxt
  have hzt : z ∈ TauCeti.pPowerTorsion p ℤ K := by
    rw [TauCeti.mem_pPowerTorsion_iff]
    refine ⟨k + e, ?_⟩
    rw [pow_add, mul_smul, hzeq]
    exact hk
  rw [← hzeq]
  exact hzero z hzt

private theorem pAdicProjLim_compat_add {p : ℕ} {K : Type*} [AddCommGroup K]
    (z : pAdicProjLim p K) (m : ℕ) :
    ∀ d : ℕ, quotBocksteinOut K p d m (z.1 (m + d)) = z.1 m
  | 0 => by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z.1 m)
    change quotBocksteinOut K p 0 m (z.1 m) = z.1 m
    rw [← hx]; rfl
  | d + 1 => by
    have hstep : z.1 (m + d) = quotBocksteinOut K p 1 (m + d) (z.1 (m + d + 1)) :=
      (z.2 (m + d)).symm
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z.1 (m + d + 1))
    have hcomp : quotBocksteinOut K p d m (quotBocksteinOut K p 1 (m + d) (z.1 (m + d + 1))) =
        quotBocksteinOut K p (d + 1) m (z.1 (m + (d + 1))) := by
      change quotBocksteinOut K p d m (quotBocksteinOut K p 1 (m + d) (z.1 (m + d + 1))) =
        quotBocksteinOut K p (d + 1) m (z.1 (m + d + 1))
      rw [← hx]; rfl
    rw [← hcomp, ← hstep, pAdicProjLim_compat_add z m d]

private theorem pAdicProjLim_compat_le {p : ℕ} {K : Type*} [AddCommGroup K]
    (z : pAdicProjLim p K) {a b : ℕ} (hab : a ≤ b) (x : K)
    (hx : (Submodule.Quotient.mk x : QuotSMulTop (p ^ b : ℤ) K) = z.1 b) :
    (Submodule.Quotient.mk x : QuotSMulTop (p ^ a : ℤ) K) = z.1 a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [← pAdicProjLim_compat_add z a d, ← hx, quotBocksteinOut_mk]

/-- **Bounded reduced-exponent torsion isomorphism**: if $p^e \cdot K[p^\infty] \subseteq
p^\infty K$, then $\overline{c}_K : K[p^\infty] / (K[p^\infty] \cap p^\infty K) \simeqₗ[\mathbb{Z}]
\widehat{K}_p[p^\infty]$ is an isomorphism. -/
@[expose]
noncomputable def reducedPPowerTorsionEquivProjLim {p : ℕ} {K : Type*} [AddCommGroup K] {e : ℕ}
    (hbound : ∀ y ∈ TauCeti.pPowerTorsion p ℤ K, p ^ e • y ∈ pInfSubgroup p K) :
    (TauCeti.pPowerTorsion p ℤ K ⧸
        (pInfSubgroup p K).comap (TauCeti.pPowerTorsion p ℤ K).subtype) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (pAdicProjLim p K) :=
  LinearEquiv.ofBijective (reducedPPowerTorsionToProjLim p K)
    ⟨reducedPPowerTorsionToProjLim_injective p K, fun z ↦ by
      obtain ⟨k, hk⟩ := TauCeti.mem_pPowerTorsion_iff.mp z.2
      have hlift : ∀ m : ℕ, ∃ t ∈ TauCeti.pPowerTorsion p ℤ K,
          (Submodule.Quotient.mk t : QuotSMulTop (p ^ m : ℤ) K) = z.1.1 m := fun m ↦ by
        obtain ⟨xm, hxm⟩ := Submodule.Quotient.mk_surjective _ (z.1.1 (m + k))
        have hk_m : (Submodule.Quotient.mk (p ^ k • xm) :
            QuotSMulTop (p ^ (m + k) : ℤ) K) = 0 := by
          have hzk : (p ^ k • z.1).1 (m + k) = 0 := by rw [hk]; rfl
          change p ^ k • (Submodule.Quotient.mk xm : QuotSMulTop (p ^ (m + k) : ℤ) K) = 0
          rw [hxm]; exact hzk
        rw [Submodule.Quotient.mk_eq_zero, mem_zsmul_top_iff] at hk_m
        obtain ⟨wm, hwm⟩ := hk_m
        have hwm' : (p ^ (m + k) : ℤ) • wm = (p ^ k : ℤ) • xm := by
          rw [hwm, ← natCast_zsmul, Nat.cast_pow]
        refine ⟨xm - (p ^ m : ℤ) • wm, TauCeti.mem_pPowerTorsion_iff.mpr ⟨k, ?_⟩, ?_⟩
        · rw [← natCast_zsmul, Nat.cast_pow, smul_sub, smul_smul, ← pow_add, Nat.add_comm k m,
            hwm', sub_self]
        · have hxm_m : (Submodule.Quotient.mk xm : QuotSMulTop (p ^ m : ℤ) K) = z.1.1 m :=
            pAdicProjLim_compat_le z.1 (Nat.le_add_right m k) xm hxm
          refine Eq.trans ?_ hxm_m
          rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff, mem_zsmul_top_iff]
          exact ⟨wm, rfl⟩
      choose t ht_tor ht_eq using hlift
      refine ⟨Submodule.Quotient.mk ⟨t e, ht_tor e⟩, Subtype.ext (Subtype.ext (funext fun n ↦ ?_))⟩
      change (Submodule.Quotient.mk (t e) : QuotSMulTop (p ^ n : ℤ) K) = z.1.1 n
      by_cases hne : n ≤ e
      · exact pAdicProjLim_compat_le z.1 hne (t e) (ht_eq e)
      · have htn_e : (Submodule.Quotient.mk (t n) : QuotSMulTop (p ^ e : ℤ) K) = z.1.1 e :=
          pAdicProjLim_compat_le z.1 (Nat.le_of_not_ge hne) (t n) (ht_eq n)
        have hred : (Submodule.Quotient.mk (t n) : QuotSMulTop (p ^ e : ℤ) K) =
            Submodule.Quotient.mk (t e) := htn_e.trans (ht_eq e).symm
        have hdiff_inf : t n - t e ∈
            TauCeti.pPowerTorsion p ℤ K ⊓ (p ^ e : ℤ) • (⊤ : Submodule ℤ K) :=
          ⟨sub_mem (ht_tor n) (ht_tor e), (Submodule.Quotient.eq _).mp hred⟩
        rw [pPowerTorsion_inf_pow_eq_inf_pInf hbound le_rfl] at hdiff_inf
        have hdiff_n : t e - t n ∈ (p ^ n : ℤ) • (⊤ : Submodule ℤ K) := by
          rw [← neg_sub]; exact neg_mem (mem_pInfSubgroup_iff.mp hdiff_inf.2 n)
        exact ((Submodule.Quotient.eq _).mpr hdiff_n).trans (ht_eq n)⟩

/-- Direct isomorphism $K[p^\infty] \simeqₗ[\mathbb{Z}] \widehat{K}_p[p^\infty]$ when
$p^e \cdot K[p^\infty] = 0$. -/
@[expose]
noncomputable def pPowerTorsionEquivProjLimOfBounded {p : ℕ} {K : Type*} [AddCommGroup K] {e : ℕ}
    (hzero : ∀ y ∈ TauCeti.pPowerTorsion p ℤ K, p ^ e • y = 0) :
    TauCeti.pPowerTorsion p ℤ K ≃ₗ[ℤ] TauCeti.pPowerTorsion p ℤ (pAdicProjLim p K) := by
  have hcomap : (pInfSubgroup p K).comap (TauCeti.pPowerTorsion p ℤ K).subtype = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    have hmem : x.1 ∈ TauCeti.pPowerTorsion p ℤ K ⊓ pInfSubgroup p K := ⟨x.2, hx⟩
    rw [pPowerTorsion_inf_pInf_eq_bot_of_bounded hzero, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  exact (Submodule.quotEquivOfEqBot _ hcomap).symm.trans
    (reducedPPowerTorsionEquivProjLim (e := e) fun y hy ↦ by rw [hzero y hy]; exact zero_mem _)

/-- **Tate's projective-limit torsion comparison (Tate 1976, Theorems 3.1 & 6.1)**: under
$p^e \cdot K[p^\infty] \subseteq p^\infty K$ and compatible bijections $h_n : K / p^n K
\xrightarrow{\sim} H_n$ ($n \ge 1$, $H_0$ `Subsingleton`), induces $K[p^\infty] /
(K[p^\infty] \cap p^\infty K) \simeqₗ[\mathbb{Z}] (\varprojlim_n H_n)[p^\infty]$. -/
@[expose]
noncomputable def tateReducedPPowerTorsionEquivProjLim {p : ℕ} {K : Type*} [AddCommGroup K]
    {e : ℕ} (hbound : ∀ y ∈ TauCeti.pPowerTorsion p ℤ K, p ^ e • y ∈ pInfSubgroup p K)
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [Subsingleton (H 0)]
    (q : ∀ n, H (n + 1) →+ H n)
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (hbij : ∀ n, 1 ≤ n → Bijective (h n))
    (hcomm : ∀ n, 1 ≤ n → ∀ y, q n (h (n + 1) y) = h n (quotBocksteinOut K p 1 n y)) :
    (TauCeti.pPowerTorsion p ℤ K ⧸
        (pInfSubgroup p K).comap (TauCeti.pPowerTorsion p ℤ K).subtype) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (invLimSubmodule q) := by
  have hSub0 : Subsingleton (QuotSMulTop (p ^ 0 : ℤ) K) :=
    subsingleton_quotSMulTop_pow_of_pDivisible (p := 1) (fun a ↦ ⟨a, one_smul ℕ a⟩) 0
  let eqv : ∀ n : ℕ, QuotSMulTop (p ^ n : ℤ) K ≃+ H n
    | 0 =>
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ Subsingleton.elim _ x
        right_inv := fun y ↦ Subsingleton.elim _ y
        map_add' := fun _ _ ↦ (add_zero 0).symm }
    | m + 1 => AddEquiv.ofBijective (h (m + 1)) (hbij (m + 1) (Nat.le_add_left 1 m))
  have heqv_compat : ∀ (n : ℕ) (y : QuotSMulTop (p ^ (n + 1) : ℤ) K),
      q n (eqv (n + 1) y) = eqv n (quotBocksteinOut K p 1 n y) := fun n y ↦ by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ m => exact hcomm (m + 1) (Nat.le_add_left 1 m) y
  let limEquiv : pAdicProjLim p K ≃ₗ[ℤ] invLimSubmodule q :=
    { toFun z := ⟨fun n ↦ eqv n (z.1 n), fun n ↦ (heqv_compat n (z.1 (n + 1))).trans
        (congrArg (eqv n) (z.2 n))⟩
      invFun w := ⟨fun n ↦ (eqv n).symm (w.1 n), fun n ↦ (eqv n).injective <| by
        change eqv n (quotBocksteinOut K p 1 n ((eqv (n + 1)).symm (w.1 (n + 1)))) =
          eqv n ((eqv n).symm (w.1 n))
        rw [AddEquiv.apply_symm_apply, ← w.2 n,
          ← heqv_compat n ((eqv (n + 1)).symm (w.1 (n + 1))), AddEquiv.apply_symm_apply]⟩
      left_inv z := Subtype.ext (funext fun n ↦ (eqv n).symm_apply_apply (z.1 n))
      right_inv w := Subtype.ext (funext fun n ↦ (eqv n).apply_symm_apply (w.1 n))
      map_add' z₁ z₂ := Subtype.ext (funext fun n ↦ map_add (eqv n) (z₁.1 n) (z₂.1 n))
      map_smul' c z := Subtype.ext (funext fun n ↦ map_zsmul (eqv n) c (z.1 n)) }
  let torLimEquiv : TauCeti.pPowerTorsion p ℤ (pAdicProjLim p K) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (invLimSubmodule q) :=
    { toFun x := ⟨limEquiv x.1, TauCeti.mapsTo_pPowerTorsion limEquiv.toLinearMap x.2⟩
      invFun y := ⟨limEquiv.symm y.1, TauCeti.mapsTo_pPowerTorsion limEquiv.symm.toLinearMap y.2⟩
      left_inv x := Subtype.ext (limEquiv.symm_apply_apply x.1)
      right_inv y := Subtype.ext (limEquiv.apply_symm_apply y.1)
      map_add' x₁ x₂ := Subtype.ext (map_add limEquiv x₁.1 x₂.1)
      map_smul' c x := Subtype.ext (map_smul limEquiv c x.1) }
  exact (reducedPPowerTorsionEquivProjLim hbound).trans torLimEquiv

/-- **Tate's Theorem 6.2 cotorsion comparison**: under compatible bijections $h_n : K / p^n K
\xrightarrow{\sim} H_n$ and $g_n : A / p^n A \xrightarrow{\sim} H_n$ with $A = A[p^\infty]$,
$p^e \cdot K[p^\infty] \subseteq p^\infty K$, and $p^{e'} \cdot A \subseteq p^\infty A$, induces
$K[p^\infty] / (K[p^\infty] \cap p^\infty K) \simeqₗ[\mathbb{Z}] A / p^\infty A$. -/
@[expose]
noncomputable def tateThm62TorsionEquivCotorsion {p : ℕ} {K A : Type*} [AddCommGroup K]
    [AddCommGroup A] {e e' : ℕ}
    (hboundK : ∀ y ∈ TauCeti.pPowerTorsion p ℤ K, p ^ e • y ∈ pInfSubgroup p K)
    (hAtor : ∀ a : A, a ∈ TauCeti.pPowerTorsion p ℤ A)
    (hboundA : ∀ a : A, p ^ e' • a ∈ pInfSubgroup p A)
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [Subsingleton (H 0)]
    (q : ∀ n, H (n + 1) →+ H n)
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (hbij : ∀ n, 1 ≤ n → Bijective (h n))
    (hcomm : ∀ n, 1 ≤ n → ∀ y, q n (h (n + 1) y) = h n (quotBocksteinOut K p 1 n y))
    (g : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ H n)
    (gbij : ∀ n, 1 ≤ n → Bijective (g n))
    (gcomm : ∀ n, 1 ≤ n → ∀ y, q n (g (n + 1) y) = g n (quotBocksteinOut A p 1 n y)) :
    (TauCeti.pPowerTorsion p ℤ K ⧸
        (pInfSubgroup p K).comap (TauCeti.pPowerTorsion p ℤ K).subtype) ≃ₗ[ℤ]
      (A ⧸ pInfSubgroup p A) := by
  let eK := tateReducedPPowerTorsionEquivProjLim hboundK q h hbij hcomm
  let eA := tateReducedPPowerTorsionEquivProjLim (fun a _ ↦ hboundA a) q g gbij gcomm
  let fTop : TauCeti.pPowerTorsion p ℤ A →ₗ[ℤ] A ⧸ pInfSubgroup p A :=
    (pInfSubgroup p A).mkQ.comp (TauCeti.pPowerTorsion p ℤ A).subtype
  have hfTop_surj : Surjective fTop := fun qA ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qA
    exact ⟨⟨a, hAtor a⟩, rfl⟩
  have hfTop_ker : LinearMap.ker fTop =
      (pInfSubgroup p A).comap (TauCeti.pPowerTorsion p ℤ A).subtype := by
    ext x
    simp only [fTop, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.coe_subtype, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  let topEquiv := (Submodule.quotEquivOfEq _ _ hfTop_ker.symm).trans
    (fTop.quotKerEquivOfSurjective hfTop_surj)
  exact eK.trans (eA.symm.trans topEquiv)

end TateProjLimTorsion

/-! ### 3. Combined Cyclotomic Descent, Root-of-Unity Torsion, and Divisible Synthesis -/

section CombinedCyclotomicSynthesis

/-- **Prime-cyclotomic transfer–restriction isomorphism over $\mathbb{Z}/p^n\mathbb{Z}$**: for
$L = F(\zeta_p)$ with primitive $p$-th root of unity $\zeta_p$, any transfer–restriction pair for
$\Delta = \mathrm{Gal}(L/F)$ on a `ZMod (p ^ n)`-module induces $A \simeqₗ[\mathbb{Z}/p^n\mathbb{Z}]
M^\Delta$. -/
@[expose]
noncomputable def cyclotomicGalZModTransferEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : ℕ} (hp : p.Prime) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (n : ℕ)
    [Fintype (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E))]
    {A M : Type*} [AddCommGroup A] [Module (ZMod (p ^ n)) A]
    [AddCommGroup M] [Module (ZMod (p ^ n)) M]
    (ρ : Representation (ZMod (p ^ n))
      (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F] IntermediateField.adjoin F ({ζ} : Set E)) M)
    (res : A →ₗ[ZMod (p ^ n)] M) (cor : M →ₗ[ZMod (p ^ n)] A)
    (hres_inv : ∀ δ a, ρ δ (res a) = res a)
    (hcr : ∀ a : A, cor (res a) =
      (Fintype.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
        IntermediateField.adjoin F ({ζ} : Set E)) : ZMod (p ^ n)) • a)
    (hrc : ∀ m : M, res (cor m) = ρ.norm m) :
    A ≃ₗ[ZMod (p ^ n)] ρ.invariants := by
  have hcard : IsUnit (Fintype.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E)) : ZMod (p ^ n)) := by
    rw [← Nat.card_eq_fintype_card]
    exact SteinbergNormDescent.isUnit_card_gal_adjoin_zmod_pow hp hζ n
  exact SteinbergNormDescent.ambientTransferRestrictionEquiv ρ hcard res cor hres_inv hcr hrc

/-- **Prime-cyclotomic transfer–restriction isomorphism over $\mathbb{Z}_p$**: for $L = F(\zeta_p)$
with primitive $p$-th root of unity $\zeta_p$, any transfer–restriction pair for
$\Delta = \mathrm{Gal}(L/F)$ on a $\mathbb{Z}_p$-module induces $A \simeqₗ[\mathbb{Z}_p] M^\Delta$.
-/
@[expose]
noncomputable def cyclotomicGalPadicTransferEquiv {F E : Type*} [Field F] [Field E]
    [Algebra F E] {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    [Fintype (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E))]
    {A M : Type*} [AddCommGroup A] [Module ℤ_[p] A] [AddCommGroup M] [Module ℤ_[p] M]
    (ρ : Representation ℤ_[p]
      (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F] IntermediateField.adjoin F ({ζ} : Set E)) M)
    (res : A →ₗ[ℤ_[p]] M) (cor : M →ₗ[ℤ_[p]] A)
    (hres_inv : ∀ δ a, ρ δ (res a) = res a)
    (hcr : ∀ a : A, cor (res a) =
      (Fintype.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
        IntermediateField.adjoin F ({ζ} : Set E)) : ℤ_[p]) • a)
    (hrc : ∀ m : M, res (cor m) = ρ.norm m) :
    A ≃ₗ[ℤ_[p]] ρ.invariants := by
  have hcard : IsUnit (Fintype.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E)) : ℤ_[p]) := by
    rw [← Nat.card_eq_fintype_card]
    exact SteinbergNormDescent.isUnit_card_gal_adjoin_padicInt hζ
  exact SteinbergNormDescent.ambientTransferRestrictionEquiv ρ hcard res cor hres_inv hcr hrc

/-- Every prime-power root-of-unity torsion symbol $\theta_\zeta(x)$ ($\zeta^{p^n} = 1$) lies in
the $p$-primary torsion $K_2^{\mathrm{M}}(E)[p^\infty]$. -/
theorem rootTorsionSymbol_mem_pPowerTorsion {E : Type*} [CommRing E] {p n : ℕ} (ζ : Eˣ)
    (hζ : ζ ^ (p ^ n) = 1) (x : Additive Eˣ) :
    (SteinbergNormDescent.rootTorsionSymbol ζ hζ x : MilnorKTheory.MilnorKGroup E 2) ∈
      TauCeti.pPowerTorsion p ℤ (MilnorKTheory.MilnorKGroup E 2) :=
  TauCeti.mem_pPowerTorsion_iff.mpr
    ⟨n, SteinbergNormDescent.mem_milnorKTwoTorsion_iff.mp
      (SteinbergNormDescent.rootTorsionSymbol ζ hζ x).2⟩

/-- **End-to-end divisible universal-coefficient mod-$p$-to-$p^\infty$ isomorphism (Tate 1976,
Theorems 3.1 & 6.1)**: bijectivity of $h_1 : K / p K \to H_1$ in a $p$-divisible universal-coeff
tower yields $K[p^\infty] / (K[p^\infty] \cap p^\infty K) \simeqₗ[\mathbb{Z}]
(\varprojlim_n B[p^n])[p^\infty]$. -/
@[expose]
noncomputable def tateDivisibleUnivCoeffProjLimEquiv {K A B : Type*} [AddCommGroup K]
    [AddCommGroup A] [AddCommGroup B] {p e : ℕ}
    (hdiv : ∀ a : A, ∃ b : A, p • b = a)
    (hbound : ∀ y ∈ TauCeti.pPowerTorsion p ℤ K, p ^ e • y ∈ pInfSubgroup p K)
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (δ : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ H n)
    (ρ : ∀ n, H n →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : ∀ n, 1 ≤ n → Exact (δ n) (ρ n))
    (hsurj : ∀ n, 1 ≤ n → Surjective (ρ n))
    (h : ∀ n, QuotSMulTop (p ^ n : ℤ) K →+ H n)
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      (ρ (n + 1) (h (n + 1) (quotBocksteinIn K p 1 n x)) : B) = (ρ 1 (h 1 x) : B))
    (hcomm_out : ∀ n, 1 ≤ n → ∀ y,
      (ρ n (h n (quotBocksteinOut K p 1 n y)) : B) = (p : ℤ) • (ρ (n + 1) (h (n + 1) y) : B))
    (hh₁ : Bijective (h 1)) :
    (TauCeti.pPowerTorsion p ℤ K ⧸
        (pInfSubgroup p K).comap (TauCeti.pPowerTorsion p ℤ K).subtype) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ
        (invLimSubmodule (H := fun n ↦ Submodule.torsionBy ℤ B (p ^ n : ℤ)) (torsionMulP B p)) := by
  have hbij_all : ∀ n, 1 ≤ n → Bijective (h n) :=
    tate_bijective_of_pDivisible_univCoeff hdiv δ ρ hex hsurj h hcomm_in hcomm_out hh₁
  have hSubB0 : Subsingleton (Submodule.torsionBy ℤ B (p ^ 0 : ℤ)) :=
    (subsingleton_iff_forall_eq 0).mpr fun x ↦ Subtype.ext <| by
      rw [Submodule.coe_zero]
      simpa only [pow_zero, one_smul] using (Submodule.mem_torsionBy_iff (p ^ 0 : ℤ) x.1).mp x.2
  refine @tateReducedPPowerTorsionEquivProjLim p K _ e hbound
    (fun n ↦ Submodule.torsionBy ℤ B (p ^ n : ℤ)) _ hSubB0 (torsionMulP B p)
    (fun n ↦ (ρ n).comp (h n)) (fun n hn ↦ ?_) (fun n hn y ↦ ?_)
  · exact (univCoeffTorsionEquiv hdiv n (δ n) (ρ n) (hex n hn) (hsurj n hn)).bijective.comp
      (hbij_all n hn)
  · exact Subtype.ext (hcomm_out n hn y).symm

end CombinedCyclotomicSynthesis

/-! ### 4. Concrete Witnesses and Bockstein Propagation Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- For every prime $p$, $p^\infty \mathbb{Z} = \bot$. -/
theorem pInfSubgroup_int_eq_bot {p : ℕ} (hp : p.Prime) :
    pInfSubgroup p ℤ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  obtain ⟨y, hy⟩ := (mem_zsmul_top_iff (p ^ x.natAbs : ℤ) x).mp
    (mem_pInfSubgroup_iff.mp hx x.natAbs)
  have hmul : (p : ℤ) ^ x.natAbs * y = x := by
    rwa [← smul_eq_mul]
  have habs : p ^ x.natAbs * y.natAbs = x.natAbs := by
    have h := congrArg Int.natAbs hmul
    rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  have hdvd : p ^ x.natAbs ∣ x.natAbs := ⟨y.natAbs, habs.symm⟩
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
  have hle : p ^ x.natAbs ≤ x.natAbs := Nat.le_of_dvd hpos hdvd
  have hlt : x.natAbs < p ^ x.natAbs := Nat.lt_pow_self hp.one_lt
  omega

/-- For every prime $p$, the canonical completion map $\mathbb{Z} \to \widehat{\mathbb{Z}}_p$ is
injective. -/
theorem toPAdicProjLim_int_injective {p : ℕ} (hp : p.Prime) :
    Injective (toPAdicProjLim p ℤ) := by
  rw [← LinearMap.ker_eq_bot, ker_toPAdicProjLim, pInfSubgroup_int_eq_bot hp]

/-- For every prime $p$, the additive group $\mathbb{Q}$ is $p$-divisible. -/
theorem pDivisible_rat {p : ℕ} (hp : p.Prime) : ∀ q : ℚ, ∃ r : ℚ, p • r = q := fun q ↦
  ⟨q / (p : ℚ), by
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hp.ne_zero)⟩

/-- For every prime $p$, $p^\infty \mathbb{Q} = \top$. -/
theorem pInfSubgroup_rat_eq_top {p : ℕ} (hp : p.Prime) :
    pInfSubgroup p ℚ = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rw [mem_pInfSubgroup_iff]
  intro n
  have hSub := subsingleton_quotSMulTop_pow_of_pDivisible (pDivisible_rat hp) n
  exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)

/-- Concrete finite $p$-primary torsion isomorphism
$(\mathbb{Z}/p\mathbb{Z})[p^\infty] \simeqₗ[\mathbb{Z}]
\widehat{(\mathbb{Z}/p\mathbb{Z})}_p[p^\infty]$. -/
@[expose]
noncomputable def zmodPPowTorsionEquivProjLim (p : ℕ) :
    TauCeti.pPowerTorsion p ℤ (ZMod p) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (pAdicProjLim p (ZMod p)) :=
  pPowerTorsionEquivProjLimOfBounded (e := 1) fun y _ ↦ by
    rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Non-vacuity witness: $\widehat{(\mathbb{Z}/p\mathbb{Z})}_p[p^\infty]$ is nontrivial for every
prime $p$. -/
theorem nontrivial_pAdicProjLim_torsion_zmod {p : ℕ} [Fact p.Prime] :
    Nontrivial (TauCeti.pPowerTorsion p ℤ (pAdicProjLim p (ZMod p))) := by
  have h1 : (1 : ZMod p) ∈ TauCeti.pPowerTorsion p ℤ (ZMod p) :=
    TauCeti.mem_pPowerTorsion_iff.mpr ⟨1, by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]⟩
  have hne : (⟨1, h1⟩ : TauCeti.pPowerTorsion p ℤ (ZMod p)) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
  exact ⟨⟨zmodPPowTorsionEquivProjLim p ⟨1, h1⟩, 0,
    fun h0 ↦ hne ((zmodPPowTorsionEquivProjLim p).injective (h0.trans (map_zero _).symm))⟩⟩

/-- Family of mod-$p$ reduction maps $(\mathbb{Z}/p^2\mathbb{Z}) / p^n \to+ \mathbb{Z}/p\mathbb{Z}$
($n \ge 1$, $0$ at $n = 0$) witnessing sharpness of left-exactness in Bockstein propagation. -/
@[expose]
noncomputable def bocksteinCounterMap (p : ℕ) :
    ∀ n : ℕ, QuotSMulTop (p ^ n : ℤ) (ZMod (p ^ 2)) →+ ZMod p
  | 0 => 0
  | m + 1 =>
    (Submodule.liftQ ((p ^ (m + 1) : ℤ) • (⊤ : Submodule ℤ (ZMod (p ^ 2))))
      (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toIntLinearMap <| by
        intro x hx
        obtain ⟨y, rfl⟩ := (mem_zsmul_top_iff (p ^ (m + 1) : ℤ) x).mp hx
        rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, map_zsmul, pow_succ, mul_smul, natCast_zsmul, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul, smul_zero]).toAddMonoidHom

/-- **Sharpness of left-exactness in `tate_injective_of_bockstein_ladder`**: on
$K = \mathbb{Z}/p^2\mathbb{Z}$ with $H_n = \mathbb{Z}/p\mathbb{Z}$ ($n \ge 1$), $j_n = 0$, and
$q_n = \mathrm{id}$, $h_1$ is bijective, both Bockstein squares commute, and $(j_n, q_n)$ is exact,
yet $j_1$ and $h_2$ fail to be injective. -/
theorem bockstein_counterexample_not_injective_h2 {p : ℕ} [Fact p.Prime] :
    Bijective (bocksteinCounterMap p 1) ∧
    (∀ n, 1 ≤ n → ∀ x,
      bocksteinCounterMap p (n + 1) (quotBocksteinIn (ZMod (p ^ 2)) p 1 n x) =
        (0 : ZMod p →+ ZMod p) (bocksteinCounterMap p 1 x)) ∧
    (∀ n, 1 ≤ n → ∀ y,
      AddMonoidHom.id (ZMod p) (bocksteinCounterMap p (n + 1) y) =
        bocksteinCounterMap p n (quotBocksteinOut (ZMod (p ^ 2)) p 1 n y)) ∧
    (∀ n, 1 ≤ n → Exact (0 : ZMod p →+ ZMod p) (AddMonoidHom.id (ZMod p))) ∧
    ¬ Injective (0 : ZMod p →+ ZMod p) ∧
    ¬ Injective (bocksteinCounterMap p 2) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0 at hq
      have hcast : ((x.val : ℕ) : ZMod p) = 0 := by
        simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hq
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
      rw [Submodule.Quotient.mk_eq_zero, mem_zsmul_top_iff]
      refine ⟨(k : ZMod (p ^ 2)), ?_⟩
      rw [pow_one, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
    · exact ⟨Submodule.Quotient.mk (z.val : ZMod (p ^ 2)), by
        change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (z.val : ZMod (p ^ 2)) = z
        rw [map_natCast, ZMod.natCast_zmod_val]⟩
  · intro n hn q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      ((p ^ (m + 1) : ℤ) • x) = 0
    rw [map_zsmul, pow_succ, mul_smul, natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      smul_zero]
  · intro n hn q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  · intro _ _ z
    exact ⟨fun hz ↦ ⟨0, hz.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩
  · exact fun hinj ↦ one_ne_zero (hinj (rfl : (0 : ZMod p →+ ZMod p) 1 = (0 : ZMod p →+ ZMod p) 0))
  · intro hinj
    let u : QuotSMulTop (p ^ 2 : ℤ) (ZMod (p ^ 2)) := Submodule.Quotient.mk (p : ZMod (p ^ 2))
    have hu_map : bocksteinCounterMap p 2 u = bocksteinCounterMap p 2 0 := by
      rw [map_zero]
      change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (p : ZMod (p ^ 2)) = 0
      rw [map_natCast, ZMod.natCast_self]
    have hu0 : u = 0 := hinj hu_map
    rw [Submodule.Quotient.mk_eq_zero, mem_zsmul_top_iff] at hu0
    obtain ⟨y, hy⟩ := hu0
    rw [← Nat.cast_pow, natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hy
    have hp_dvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hy.symm
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp_dvd
    have hlt : p < p ^ 2 := by nlinarith [hp.one_lt]
    omega

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa.CyclotomicHilbertNinety
