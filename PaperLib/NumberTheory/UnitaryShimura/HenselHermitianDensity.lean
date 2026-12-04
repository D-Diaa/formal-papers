module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.SesquilinearGramCount
public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.HenselTowerLift
public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.QuadraticHenselLift
public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.GaussWhittakerSum
public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.SplitEulerDensity

/-!
# Local Representation Densities, Whittaker--Weil Integrals, and Unramified Euler Products

Headline synthesis module for local Hermitian representation densities, Jacobian Hensel lifting,
finite-ring Gauss--Whittaker character sums, local Whittaker--Weil singular integrals, and
unramified Shimura--Kudla--Rallis Euler products, following Shimura (1997, Chapter 19) and Kudla
and Rallis (1988, Sections 2-4):

1. **Stabilized Local Whittaker--Weil--Euler Identity**: proves that across all precision levels
   $k \ge 1$, the truncated local Whittaker--Weil singular integral coincides with the stabilized
   local representation density and equals the closed-form unramified Euler factor, both at split
   places ($\varepsilon = +1$, arbitrary rank $m \le n$) and at odd inert places in rank one
   ($\varepsilon = -1$, $m = n = 1$).
2. **Partial Global Euler Products and Shifted Dirichlet $L$-Factors**: defines the partial
   unramified Shimura--Siegel--Weil Euler product $\mathcal{P}_S(\chi, n, m)$ and shifted
   reciprocal Dirichlet $L$-product $\Lambda_S^{\mathrm{inv}}(\chi, n, m)$, proving disjoint
   multiplicativity, Fubini factorization into $m$ shifted $L$-factors, strict positivity, and
   exact global matching with finite products of local Whittaker--Weil singular integrals.
3. **Concrete Multi-Prime, Multi-Rank Witnesses and Three-Way Sharpness**: evaluates split and
   inert Gaussian counts, densities, Whittaker integrals, and mixed Euler products explicitly across
   $S = \{3, 5, 7\}$ and $(n, m) \in \{(1, 1), (2, 1), (2, 2)\}$, and synthesizes unconditional
   sharpness counterexamples for each hypothesis (singular $k = 1 \to 2$ non-stabilization,
   ramified norm obstruction, ramified trace-pairing degeneracy, and $m > n$ vanishing).

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HenselHermitianDensity.splitWhittakerIntegral_eq_eulerFactor`
- `UnitaryShimura.HenselHermitianDensity.inert_rankOne_whittakerIntegral_eq_eulerFactor`
- `UnitaryShimura.HenselHermitianDensity.partialShimuraEulerProduct`
- `UnitaryShimura.HenselHermitianDensity.shiftedReciprocalLProduct`
- `UnitaryShimura.HenselHermitianDensity.partialShimuraEulerProduct_union_disjoint`
- `UnitaryShimura.HenselHermitianDensity.partialShimuraEulerProduct_eq_shiftedReciprocalL`
- `UnitaryShimura.HenselHermitianDensity.partialShimuraEulerProduct_pos`
- `UnitaryShimura.HenselHermitianDensity.global_split_whittakerProduct_eq_eulerProduct`
- `UnitaryShimura.HenselHermitianDensity.split_rankTwo_witnesses_p3_p5`
- `UnitaryShimura.HenselHermitianDensity.inert_gaussian_witnesses_p3_p7`
- `UnitaryShimura.HenselHermitianDensity.gaussian_mixed_euler_product_3_5_7`
- `UnitaryShimura.HenselHermitianDensity.local_siegel_weil_three_way_sharpness`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Chapter 19 (`\label{sec:hhd-headline-synthesis}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Sections 2-4.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HenselHermitianDensity

open Matrix

/-! ### 1. Stabilized Local Whittaker--Weil--Euler Identity -/

/-- **Split Local Whittaker--Weil--Euler Identity**:
For every prime `p`, `m ≤ n`, `k ≥ 1`, and integral `T₀` with `T₀ mod p ∈ GL_m(𝔽_p)`,
`W_{p, k}^{sp}(I_n, T₀) = (α_{p, k}^{sp}(I_n, T₀) : ℂ) = (ℰ_p^{sp}(n, m) : ℂ)`
`= ∏_{j = 0}^{m - 1} (1 - (p : ℂ)^{-(n - j)}) ≠ 0`. -/
theorem splitWhittakerIntegral_eq_eulerFactor {p n m k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hmn : m ≤ n) (T₀ : Matrix (Fin m) (Fin m) ℤ)
    (hT_unit : IsUnit (T₀.map (Int.castRingHom (ZMod p)))) :
    splitWhittakerIntegral p n m k 1 T₀ = (splitLocalDensity p n m k 1 T₀ : ℂ) ∧
      splitWhittakerIntegral p n m k 1 T₀ = (splitEulerFactor p n m : ℂ) ∧
      splitWhittakerIntegral p n m k 1 T₀ =
        (∏ j ∈ Finset.range m, (1 - ((p : ℂ) ^ (n - j))⁻¹)) ∧
      splitWhittakerIntegral p n m k 1 T₀ ≠ 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hm2 : m ≤ 2 * n := by omega
  have hw_eq := splitWhittakerIntegral_eq_density hp_pos hm2 (k := k) 1 T₀
  rcases splitLocalDensity_eq_eulerFactor (k := k) hk hmn T₀ hT_unit with ⟨hd_eq, he_pos⟩
  have he_ne_q : splitEulerFactor p n m ≠ 0 := ne_of_gt he_pos
  have he_ne_c : (splitEulerFactor p n m : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr he_ne_q
  have hprod_c : (splitEulerFactor p n m : ℂ) =
      ∏ j ∈ Finset.range m, (1 - ((p : ℂ) ^ (n - j))⁻¹) := by
    rw [splitEulerFactor_eq_prod]
    push_cast
    rfl
  have hw_euler : splitWhittakerIntegral p n m k 1 T₀ = (splitEulerFactor p n m : ℂ) := by
    rw [hw_eq, hd_eq]
  exact ⟨hw_eq, hw_euler, hw_euler.trans hprod_c, hw_euler ▸ he_ne_c⟩

/-- Helper lemma: irreducibility of `x² + t x + ν` on `ZMod p` (`p ≠ 2`) implies `t² - 4 ν` is a
unit in `ZMod p`. -/
theorem isUnit_disc_of_quad_irreducible {t ν : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2)
    (hirr : ∀ x : ZMod p, x ^ 2 + (t : ZMod p) * x + (ν : ZMod p) ≠ 0) :
    IsUnit ((t : ZMod p) ^ 2 - 4 * (ν : ZMod p)) := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  rw [isUnit_iff_ne_zero]
  intro hdisc0
  let u₂ : ZMod p := (2 : ZMod p)⁻¹
  have hu₂ : 2 * u₂ = 1 := mul_inv_cancel₀ h2_ne
  let x₀ : ZMod p := -(u₂ * (t : ZMod p))
  have hx₀_zero : x₀ ^ 2 + (t : ZMod p) * x₀ + (ν : ZMod p) = 0 := by
    have h4_ne : (4 : ZMod p) ≠ 0 := by
      have h4eq : (4 : ZMod p) = 2 * 2 := by ring
      rw [h4eq]
      exact mul_ne_zero h2_ne h2_ne
    have h4x : 4 * (x₀ ^ 2 + (t : ZMod p) * x₀ + (ν : ZMod p)) = 0 := by
      dsimp only [x₀]
      calc
        4 * ((-(u₂ * (t : ZMod p))) ^ 2 + (t : ZMod p) * (-(u₂ * (t : ZMod p))) + (ν : ZMod p))
            = ((2 * u₂) ^ 2 - 2 * (2 * u₂)) * (t : ZMod p) ^ 2 + 4 * (ν : ZMod p) := by ring
        _ = (1 ^ 2 - 2 * 1) * (t : ZMod p) ^ 2 + 4 * (ν : ZMod p) := by rw [hu₂]
        _ = -((t : ZMod p) ^ 2 - 4 * (ν : ZMod p)) := by ring
        _ = 0 := by rw [hdisc0, neg_zero]
    exact (mul_eq_zero.mp h4x).resolve_left h4_ne
  exact hirr x₀ hx₀_zero

/-- **Odd Inert Rank-One Local Whittaker--Weil--Euler Identity**:
For every odd prime `p ≠ 2` with `x² + t x + ν ≠ 0` on `ZMod p` and every `k ≥ 1`,
`t² - 4 ν ∈ (ZMod p)ˣ` and
`W_{p, k}^{t, ν}(I_1, I_1) = (α_{p, k}^{t, ν}(I_1, I_1) : ℂ) = (ℰ_p(-1, 1, 1) : ℂ)`
`= 1 + (p : ℂ)⁻¹ ≠ 0`. -/
theorem inert_rankOne_whittakerIntegral_eq_eulerFactor {t ν : ℤ} {p k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hirr : ∀ x : ZMod p, x ^ 2 + (t : ZMod p) * x + (ν : ZMod p) ≠ 0) :
    IsUnit ((t : ZMod p) ^ 2 - 4 * (ν : ZMod p)) ∧
      quadWhittakerIntegral t ν p 1 1 k 1 1 = (quadLocalDensity t ν p 1 1 k 1 1 : ℂ) ∧
      quadWhittakerIntegral t ν p 1 1 k 1 1 = (shimuraLocalEulerFactor (-1) p 1 1 : ℂ) ∧
      quadWhittakerIntegral t ν p 1 1 k 1 1 = 1 + (p : ℂ)⁻¹ ∧
      quadWhittakerIntegral t ν p 1 1 k 1 1 ≠ 0 := by
  have hdisc := isUnit_disc_of_quad_irreducible hp2 hirr
  have h1_sym : (1 : Matrix (Fin 1) (Fin 1) ℤ).transpose = 1 := Matrix.transpose_one
  have hw_eq := quadWhittakerIntegral_eq_density hp2 hk (le_refl 1) hdisc h1_sym h1_sym
  rcases inert_rankOne_density_eq_eulerFactor (k := k) hp2 hk hirr with ⟨hd_eq, he_val⟩
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have he_pos : 0 < shimuraLocalEulerFactor (-1) p 1 1 := by
    rw [he_val]
    exact add_pos zero_lt_one (inv_pos.mpr hp_pos_q)
  have he_ne_c : (shimuraLocalEulerFactor (-1) p 1 1 : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (ne_of_gt he_pos)
  have hw_euler : quadWhittakerIntegral t ν p 1 1 k 1 1 =
      (shimuraLocalEulerFactor (-1) p 1 1 : ℂ) := by
    rw [hw_eq, hd_eq]
  have hw_inv : quadWhittakerIntegral t ν p 1 1 k 1 1 = 1 + (p : ℂ)⁻¹ := by
    rw [hw_euler, he_val]
    push_cast
    rfl
  exact ⟨hdisc, hw_eq, hw_euler, hw_inv, hw_euler ▸ he_ne_c⟩

/-! ### 2. Partial Global Shimura--Siegel--Weil Euler Products and Shifted $L$-Factors -/

/-- Partial unramified Shimura--Siegel--Weil Euler product
`𝒫_S(χ, n, m) = ∏_{p ∈ S} ℰ_p(χ(p), n, m) ∈ ℚ`. -/
def partialShimuraEulerProduct (χ : ℕ → ℚ) (n m : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, shimuraLocalEulerFactor (χ p) p n m

theorem partialShimuraEulerProduct_def (χ : ℕ → ℚ) (n m : ℕ) (S : Finset ℕ) :
    partialShimuraEulerProduct χ n m S =
      ∏ p ∈ S, shimuraLocalEulerFactor (χ p) p n m :=
  rfl

/-- Empty-set producer for `partialShimuraEulerProduct` (producer #1). -/
@[scoped simp]
theorem partialShimuraEulerProduct_empty (χ : ℕ → ℚ) (n m : ℕ) :
    partialShimuraEulerProduct χ n m ∅ = 1 := by
  simp [partialShimuraEulerProduct]

/-- Singleton producer for `partialShimuraEulerProduct` (producer #2). -/
@[scoped simp]
theorem partialShimuraEulerProduct_singleton (χ : ℕ → ℚ) (n m p : ℕ) :
    partialShimuraEulerProduct χ n m {p} = shimuraLocalEulerFactor (χ p) p n m := by
  simp [partialShimuraEulerProduct]

/-- Rank-zero producer for `partialShimuraEulerProduct` (producer #3). -/
@[scoped simp]
theorem partialShimuraEulerProduct_zero_rank (χ : ℕ → ℚ) (n : ℕ) (S : Finset ℕ) :
    partialShimuraEulerProduct χ n 0 S = 1 := by
  simp [partialShimuraEulerProduct]

/-- Shifted reciprocal Dedekind--Dirichlet $L$-product
`Λ_S^{inv}(χ, n, m) = ∏_{j = 0}^{m - 1} ∏_{p ∈ S} (1 - χ(p)^{n - j} p^{-(n - j)}) ∈ ℚ`. -/
def shiftedReciprocalLProduct (χ : ℕ → ℚ) (n m : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ j ∈ Finset.range m, ∏ p ∈ S, (1 - (χ p) ^ (n - j) * ((p : ℚ) ^ (n - j))⁻¹)

theorem shiftedReciprocalLProduct_def (χ : ℕ → ℚ) (n m : ℕ) (S : Finset ℕ) :
    shiftedReciprocalLProduct χ n m S =
      ∏ j ∈ Finset.range m, ∏ p ∈ S, (1 - (χ p) ^ (n - j) * ((p : ℚ) ^ (n - j))⁻¹) :=
  rfl

/-- Empty-set producer for `shiftedReciprocalLProduct` (producer #1). -/
@[scoped simp]
theorem shiftedReciprocalLProduct_empty (χ : ℕ → ℚ) (n m : ℕ) :
    shiftedReciprocalLProduct χ n m ∅ = 1 := by
  simp [shiftedReciprocalLProduct]

/-- Rank-zero producer for `shiftedReciprocalLProduct` (producer #2). -/
@[scoped simp]
theorem shiftedReciprocalLProduct_zero_rank (χ : ℕ → ℚ) (n : ℕ) (S : Finset ℕ) :
    shiftedReciprocalLProduct χ n 0 S = 1 := by
  simp [shiftedReciprocalLProduct]

/-- Step recursion in target rank `m` for `shiftedReciprocalLProduct`. -/
theorem shiftedReciprocalLProduct_succ (χ : ℕ → ℚ) (n m : ℕ) (S : Finset ℕ) :
    shiftedReciprocalLProduct χ n (m + 1) S =
      shiftedReciprocalLProduct χ n m S *
        ∏ p ∈ S, (1 - (χ p) ^ (n - m) * ((p : ℚ) ^ (n - m))⁻¹) := by
  rw [shiftedReciprocalLProduct_def, shiftedReciprocalLProduct_def, Finset.prod_range_succ]

/-- **Disjoint Prime-Set Multiplicativity** of `partialShimuraEulerProduct`. -/
theorem partialShimuraEulerProduct_union_disjoint (χ : ℕ → ℚ) (n m : ℕ)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) :
    partialShimuraEulerProduct χ n m (S₁ ∪ S₂) =
      partialShimuraEulerProduct χ n m S₁ * partialShimuraEulerProduct χ n m S₂ := by
  rw [partialShimuraEulerProduct_def, partialShimuraEulerProduct_def,
    partialShimuraEulerProduct_def, Finset.prod_union hdisj]

/-- **Fubini Decomposition into $m$ Shifted Dirichlet--Hecke Euler Products**:
`𝒫_S(χ, n, m) = Λ_S^{inv}(χ, n, m)`. -/
theorem partialShimuraEulerProduct_eq_shiftedReciprocalL (χ : ℕ → ℚ) (n m : ℕ)
    (S : Finset ℕ) :
    partialShimuraEulerProduct χ n m S = shiftedReciprocalLProduct χ n m S := by
  rw [partialShimuraEulerProduct_def, shiftedReciprocalLProduct_def]
  simp_rw [shimuraLocalEulerFactor_def]
  exact Finset.prod_comm

/-- **Strict Positivity** of `partialShimuraEulerProduct` over unramified primes (`χ(p) ∈ {±1}`). -/
theorem partialShimuraEulerProduct_pos {χ : ℕ → ℚ} {n m : ℕ}
    (hmn : m ≤ n) {S : Finset ℕ}
    (hp2 : ∀ p ∈ S, 2 ≤ p)
    (hχ : ∀ p ∈ S, χ p = 1 ∨ χ p = -1) :
    0 < partialShimuraEulerProduct χ n m S := by
  rw [partialShimuraEulerProduct_def]
  exact Finset.prod_pos (fun p hp =>
    shimuraLocalEulerFactor_sign_pos (hχ p hp) (hp2 p hp) hmn)

/-- **Global Split Whittaker--Euler Product Identity**:
Over any finite set `S` of primes at which `T₀ mod p ∈ GL_m(𝔽_p)` and any level assignment
`k(p) ≥ 1`, both the finite product of stabilized local densities and the finite product of
truncated local Whittaker--Weil singular integrals equal `(𝒫_S(1, n, m) : ℂ) ≠ 0`. -/
theorem global_split_whittakerProduct_eq_eulerProduct {n m : ℕ} (hmn : m ≤ n)
    (T₀ : Matrix (Fin m) (Fin m) ℤ) (S : Finset ℕ) (k : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hk : ∀ p ∈ S, 1 ≤ k p)
    (hunit : ∀ p ∈ S, IsUnit (T₀.map (Int.castRingHom (ZMod p)))) :
    (∏ p ∈ S.attach,
        @splitWhittakerIntegral p.1 n m (k p.1)
          ⟨pow_ne_zero (k p.1) (hprime p.1 p.2).ne_zero⟩ 1 T₀) =
      (partialShimuraEulerProduct (fun _ => 1) n m S : ℂ) ∧
    (∏ p ∈ S.attach,
        (@splitLocalDensity p.1 n m (k p.1)
          ⟨pow_ne_zero (k p.1) (hprime p.1 p.2).ne_zero⟩ 1 T₀ : ℂ)) =
      (partialShimuraEulerProduct (fun _ => 1) n m S : ℂ) ∧
    0 < partialShimuraEulerProduct (fun _ => 1) n m S := by
  have heuler_one : partialShimuraEulerProduct (fun _ => 1) n m S =
      ∏ p ∈ S, splitEulerFactor p n m := by
    rw [partialShimuraEulerProduct_def]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [splitEulerFactor_def]
  have hpos : 0 < partialShimuraEulerProduct (fun _ => 1) n m S := by
    rw [heuler_one]
    exact Finset.prod_pos (fun p hp => splitEulerFactor_pos (hprime p hp).two_le hmn)
  have hw_prod : (∏ p ∈ S.attach,
      @splitWhittakerIntegral p.1 n m (k p.1)
        ⟨pow_ne_zero (k p.1) (hprime p.1 p.2).ne_zero⟩ 1 T₀) =
      (partialShimuraEulerProduct (fun _ => 1) n m S : ℂ) := by
    have hterm : ∀ p : {q // q ∈ S},
        @splitWhittakerIntegral p.1 n m (k p.1)
          ⟨pow_ne_zero (k p.1) (hprime p.1 p.2).ne_zero⟩ 1 T₀ =
        (splitEulerFactor p.1 n m : ℂ) := by
      intro p
      exact (@splitWhittakerIntegral_eq_eulerFactor p.1 n m (k p.1)
        ⟨hprime p.1 p.2⟩ (hk p.1 p.2) hmn T₀ (hunit p.1 p.2)).2.1
    rw [Finset.prod_congr rfl (fun p _ => hterm p),
      Finset.prod_attach S (fun q => (splitEulerFactor q n m : ℂ)), heuler_one]
    push_cast
    rfl
  have hd_prod : (∏ p ∈ S.attach,
      (@splitLocalDensity p.1 n m (k p.1)
        ⟨pow_ne_zero (k p.1) (hprime p.1 p.2).ne_zero⟩ 1 T₀ : ℂ)) =
      (partialShimuraEulerProduct (fun _ => 1) n m S : ℂ) := by
    have hterm : ∀ p : {q // q ∈ S},
        (@splitLocalDensity p.1 n m (k p.1)
          ⟨pow_ne_zero (k p.1) (hprime p.1 p.2).ne_zero⟩ 1 T₀ : ℂ) =
        (splitEulerFactor p.1 n m : ℂ) := by
      intro p
      exact congrArg Rat.cast ((@splitLocalDensity_eq_eulerFactor p.1 n m (k p.1)
        ⟨hprime p.1 p.2⟩ (hk p.1 p.2) hmn T₀ (hunit p.1 p.2)).1)
    rw [Finset.prod_congr rfl (fun p _ => hterm p),
      Finset.prod_attach S (fun q => (splitEulerFactor q n m : ℂ)), heuler_one]
    push_cast
    rfl
  exact ⟨hw_prod, hd_prod, hpos⟩

/-! ### 3. Explicit Multi-Prime, Multi-Rank Witnesses Across $S = \{3, 5, 7\}$ -/

/-- **Explicit Split Rank-$(2, 2)$ and Rank-$(2, 1)$ Witnesses at $p = 3, 5$**:
Evaluates exact modulo-$p$ counts, stabilized rational local densities, and local Whittaker--Weil
integrals across all levels $k \ge 1$. -/
theorem split_rankTwo_witnesses_p3_p5 {k : ℕ} [NeZero (3 ^ k)] [NeZero (5 ^ k)]
    (hk : 1 ≤ k) :
    splitBilinearFactorCount
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 48 ∧
      splitLocalDensity 3 2 2 k 1 1 = (16 / 27 : ℚ) ∧
      splitWhittakerIntegral 3 2 2 k 1 1 = (16 / 27 : ℂ) ∧
      splitBilinearFactorCount
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 480 ∧
      splitLocalDensity 5 2 2 k 1 1 = (96 / 125 : ℚ) ∧
      splitBilinearFactorCount
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
        (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 24 ∧
      splitLocalDensity 3 2 1 k 1 1 = (8 / 9 : ℚ) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1_u3_2 : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 3))) := by
    have hm : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 3)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hm]
    exact isUnit_one
  have h1_u5_2 : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 5))) := by
    have hm : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 5)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hm]
    exact isUnit_one
  have h1_u3_1 : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod 3))) := by
    have hm : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod 3)) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hm]
    exact isUnit_one
  have hc3_22 : splitBilinearFactorCount
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 48 := by
    rw [@splitBilinearFactorCount_id_eq 3 2 2 hp3 (le_refl 2)]
    simp [Finset.prod_range_succ]
  have he3_22 : splitEulerFactor 3 2 2 = (16 / 27 : ℚ) := by
    rw [splitEulerFactor_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    norm_num
  have hd3_22 : splitLocalDensity 3 2 2 k 1 1 = (16 / 27 : ℚ) := by
    rw [(@splitLocalDensity_eq_eulerFactor 3 2 2 k hp3 hk (le_refl 2) 1 h1_u3_2).1, he3_22]
  have hw3_22 : splitWhittakerIntegral 3 2 2 k 1 1 = (16 / 27 : ℂ) := by
    rw [(@splitWhittakerIntegral_eq_eulerFactor 3 2 2 k hp3 hk (le_refl 2) 1 h1_u3_2).2.1,
      he3_22]
    norm_num
  have hc5_22 : splitBilinearFactorCount
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 480 := by
    rw [@splitBilinearFactorCount_id_eq 5 2 2 hp5 (le_refl 2)]
    simp [Finset.prod_range_succ]
  have he5_22 : splitEulerFactor 5 2 2 = (96 / 125 : ℚ) := by
    rw [splitEulerFactor_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    norm_num
  have hd5_22 : splitLocalDensity 5 2 2 k 1 1 = (96 / 125 : ℚ) := by
    rw [(@splitLocalDensity_eq_eulerFactor 5 2 2 k hp5 hk (le_refl 2) 1 h1_u5_2).1, he5_22]
  have hc3_21 : splitBilinearFactorCount
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 24 := by
    rw [@splitBilinearFactorCount_id_eq 3 2 1 hp3 (by decide)]
    simp
  have hd3_21 : splitLocalDensity 3 2 1 k 1 1 = (8 / 9 : ℚ) := by
    rw [(@splitLocalDensity_eq_eulerFactor 3 2 1 k hp3 hk (by decide) 1 h1_u3_1).1,
      splitEulerFactor_rank_one]
    norm_num
  exact ⟨hc3_22, hd3_22, hw3_22, hc5_22, hd5_22, hc3_21, hd3_21⟩

/-- **Explicit Inert Gaussian Integer $\mathbb{Z}[i]$ ($t = 0, \nu = 1$) Witnesses at $p = 3, 7$**:
Evaluates exact norm-one torus counts (`4` and `8`), stabilized local densities (`4/3` and `8/7`),
and local Whittaker--Weil integrals across all levels $k \ge 1$. -/
theorem inert_gaussian_witnesses_p3_p7 {k : ℕ} [NeZero (3 ^ k)] [NeZero (7 ^ k)]
    (hk : 1 ≤ k) :
    gramRepCount (quadConj 0 1 3)
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 3))
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 3)) = 4 ∧
      quadLocalDensity 0 1 3 1 1 k 1 1 = (4 / 3 : ℚ) ∧
      quadWhittakerIntegral 0 1 3 1 1 k 1 1 = (4 / 3 : ℂ) ∧
      gramRepCount (quadConj 0 1 7)
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 7))
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 7)) = 8 ∧
      quadLocalDensity 0 1 7 1 1 k 1 1 = (8 / 7 : ℚ) ∧
      quadWhittakerIntegral 0 1 7 1 1 k 1 1 = (8 / 7 : ℂ) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hirr3 : ∀ x : ZMod 3, x ^ 2 + ((0 : ℤ) : ZMod 3) * x + ((1 : ℤ) : ZMod 3) ≠ 0 := by
    decide +revert
  have hirr7 : ∀ x : ZMod 7, x ^ 2 + ((0 : ℤ) : ZMod 7) * x + ((1 : ℤ) : ZMod 7) ≠ 0 := by
    decide +revert
  have hc3 : gramRepCount (quadConj 0 1 3)
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 3))
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 3)) = 4 :=
    @inert_rankOne_unit_count 0 1 3 hp3 (by decide) hirr3
  have hd3 : quadLocalDensity 0 1 3 1 1 k 1 1 = (4 / 3 : ℚ) := by
    rcases @inert_rankOne_density_eq_eulerFactor 0 1 3 k hp3 (by decide) hk hirr3 with ⟨h1, h2⟩
    rw [h1, h2]
    norm_num
  have hw3 : quadWhittakerIntegral 0 1 3 1 1 k 1 1 = (4 / 3 : ℂ) := by
    rw [(@inert_rankOne_whittakerIntegral_eq_eulerFactor 0 1 3 k hp3 (by decide) hk hirr3).2.2.2.1]
    norm_num
  have hc7 : gramRepCount (quadConj 0 1 7)
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 7))
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 1 7)) = 8 :=
    @inert_rankOne_unit_count 0 1 7 hp7 (by decide) hirr7
  have hd7 : quadLocalDensity 0 1 7 1 1 k 1 1 = (8 / 7 : ℚ) := by
    rcases @inert_rankOne_density_eq_eulerFactor 0 1 7 k hp7 (by decide) hk hirr7 with ⟨h1, h2⟩
    rw [h1, h2]
    norm_num
  have hw7 : quadWhittakerIntegral 0 1 7 1 1 k 1 1 = (8 / 7 : ℂ) := by
    rw [(@inert_rankOne_whittakerIntegral_eq_eulerFactor 0 1 7 k hp7 (by decide) hk hirr7).2.2.2.1]
    norm_num
  exact ⟨hc3, hd3, hw3, hc7, hd7, hw7⟩

/-- **Mixed Split/Inert Gaussian Partial Euler Product Over $S = \{3, 5, 7\}$**:
For the modulo-$4$ Dirichlet character $\chi_{-4}(n)$ ($0$ for $2 \mid n$, $+1$ for
$n \equiv 1 \pmod 4$, and $-1$ for $n \equiv 3 \pmod 4$), the partial Euler product evaluates to
`128 / 105` and matches the three-prime product of stabilized local Whittaker--Weil integrals
across all $k \ge 1$. -/
theorem gaussian_mixed_euler_product_3_5_7 {k : ℕ}
    [NeZero (3 ^ k)] [NeZero (5 ^ k)] [NeZero (7 ^ k)] (hk : 1 ≤ k) :
    let χ₄ : ℕ → ℚ := fun n => if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
    partialShimuraEulerProduct χ₄ 1 1 ({3, 5, 7} : Finset ℕ) = (128 / 105 : ℚ) ∧
      shiftedReciprocalLProduct χ₄ 1 1 ({3, 5, 7} : Finset ℕ) = (128 / 105 : ℚ) ∧
      quadWhittakerIntegral 0 1 3 1 1 k 1 1 *
          splitWhittakerIntegral 5 1 1 k 1 1 *
          quadWhittakerIntegral 0 1 7 1 1 k 1 1 = (128 / 105 : ℂ) := by
  intro χ₄
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3_not_57 : (3 : ℕ) ∉ ({5, 7} : Finset ℕ) := by decide
  have h5_not_7 : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
  have hprod_val : partialShimuraEulerProduct χ₄ 1 1 ({3, 5, 7} : Finset ℕ) =
      (128 / 105 : ℚ) := by
    rw [partialShimuraEulerProduct_def, Finset.prod_insert h3_not_57,
      Finset.prod_insert h5_not_7, Finset.prod_singleton]
    simp only [χ₄, shimuraLocalEulerFactor_rank_one]
    norm_num
  have hshift_val : shiftedReciprocalLProduct χ₄ 1 1 ({3, 5, 7} : Finset ℕ) =
      (128 / 105 : ℚ) := by
    rw [← partialShimuraEulerProduct_eq_shiftedReciprocalL, hprod_val]
  have h1_u5_1 : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod 5))) := by
    have hm : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom (ZMod 5)) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hm]
    exact isUnit_one
  have hw5 : splitWhittakerIntegral 5 1 1 k 1 1 = (4 / 5 : ℂ) := by
    rw [(@splitWhittakerIntegral_eq_eulerFactor 5 1 1 k hp5 hk (le_refl 1) 1 h1_u5_1).2.1,
      splitEulerFactor_rank_one]
    norm_num
  rcases inert_gaussian_witnesses_p3_p7 hk with ⟨_, _, hw3, _, _, hw7⟩
  have hw_prod : quadWhittakerIntegral 0 1 3 1 1 k 1 1 *
      splitWhittakerIntegral 5 1 1 k 1 1 *
      quadWhittakerIntegral 0 1 7 1 1 k 1 1 = (128 / 105 : ℂ) := by
    rw [hw3, hw5, hw7]
    norm_num
  exact ⟨hprod_val, hshift_val, hw_prod⟩

/-! ### 4. Three-Way Sharpness Synthesis for the Local Siegel--Weil Formula -/

/-- **Three-Way Sharpness of the Unramified Local Siegel--Weil Formula**:
1. *Singular non-stabilization (`det T = 0`)*: `W_{p, 2}^{sp}(I_1, 0) - W_{p, 1}^{sp}(I_1, 0)`
   `= (p - 1) / p ≠ 0` for every prime `p`.
2. *Ramified norm obstruction (`p ∣ Δ`)*: at `p = 3` in `ℤ[√-3]`, the unimodular target
   `diag(2)` has zero local density at every level `k ≥ 1`.
3. *Ramified Gauss--Whittaker character non-orthogonality*: for every odd prime `q ≠ 2`, in
   `(ℤ/qℤ)[√-q]` at `m = 2`, a nonzero Hermitian matrix has character sum `q ^ 4 ≠ 0` over `Herm_2`.
4. *Rank-bound sharpness (`n < m`)*: for every prime `p` and `k ≥ 1`, `W_{p, k}^{sp}(I_1, I_2) = 0`
   while `W_{p, k}^{sp}(I_2, I_2) ≠ 0`. -/
theorem local_siegel_weil_three_way_sharpness (p k : ℕ) [Fact p.Prime]
    [NeZero (p ^ k)] [NeZero (3 ^ k)] (hk : 1 ≤ k) :
    let T₂ : Matrix (Fin 1) (Fin 1) ℤ := Matrix.diagonal (fun _ : Fin 1 => 2)
    (splitWhittakerIntegral p 1 1 2 1 0 - splitWhittakerIntegral p 1 1 1 1 0 =
        ((p : ℂ) - 1) / (p : ℂ) ∧
      splitWhittakerIntegral p 1 1 1 1 0 ≠ splitWhittakerIntegral p 1 1 2 1 0) ∧
    quadLocalDensity 0 3 3 1 1 k 1 T₂ = 0 ∧
    (∀ (q : ℕ) [Fact q.Prime], q ≠ 2 →
      ∃ E_ram : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (q : ℤ) q),
        E_ram ≠ 0 ∧ IsSigmaHermitian (quadConj 0 (q : ℤ) q) E_ram ∧
        (∑ Y ∈ Finset.univ.filter
            (fun Y : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (q : ℤ) q) =>
              sesquilinearAdjoint (quadConj 0 (q : ℤ) q) Y = Y),
          ZMod.stdAddChar (quadMatrixPairing Y E_ram)) = (q : ℂ) ^ 4) ∧
    (splitWhittakerIntegral p 1 2 k 1 1 = 0 ∧
      splitWhittakerIntegral p 2 2 k 1 1 ≠ 0) := by
  intro T₂
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  -- Clause 1: Singular non-stabilization at `T = 0`.
  have hsing : splitWhittakerIntegral p 1 1 2 1 0 - splitWhittakerIntegral p 1 1 1 1 0 =
      ((p : ℂ) - 1) / (p : ℂ) ∧
      splitWhittakerIntegral p 1 1 1 1 0 ≠ splitWhittakerIntegral p 1 1 2 1 0 := by
    have hw1 := splitWhittakerIntegral_eq_density hp_pos (by decide : 1 ≤ 2 * 1) (k := 1) 1 0
    have hw2 := splitWhittakerIntegral_eq_density hp_pos (by decide : 1 ≤ 2 * 1) (k := 2) 1 0
    rcases singular_zero_target_density_ne p with ⟨hd_diff, _, hd_ne⟩
    have hdiff_c : splitWhittakerIntegral p 1 1 2 1 0 - splitWhittakerIntegral p 1 1 1 1 0 =
        ((p : ℂ) - 1) / (p : ℂ) := by
      rw [hw2, hw1, ← Rat.cast_sub, hd_diff]
      push_cast
      rfl
    have hne_c : splitWhittakerIntegral p 1 1 1 1 0 ≠ splitWhittakerIntegral p 1 1 2 1 0 := by
      rw [hw1, hw2]
      exact fun h => hd_ne (Rat.cast_injective h)
    exact ⟨hdiff_c, hne_c⟩
  -- Clause 2: Ramified norm obstruction across all levels `k ≥ 1`.
  have hram_dens : quadLocalDensity 0 3 3 1 1 k 1 T₂ = 0 :=
    (ramified_tower_empty_all_levels hk).2
  -- Clause 3: Ramified trace-pairing non-orthogonality at `m = 2`.
  have hram_char : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 →
      ∃ E_ram : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (q : ℤ) q),
        E_ram ≠ 0 ∧ IsSigmaHermitian (quadConj 0 (q : ℤ) q) E_ram ∧
        (∑ Y ∈ Finset.univ.filter
            (fun Y : Matrix (Fin 2) (Fin 2) (QuadQuotient 0 (q : ℤ) q) =>
              sesquilinearAdjoint (quadConj 0 (q : ℤ) q) Y = Y),
          ZMod.stdAddChar (quadMatrixPairing Y E_ram)) = (q : ℂ) ^ 4 := by
    intro q _ hq2
    rcases ramified_trace_pairing_degenerate hq2 with ⟨E_ram, hne, hherm, _, hsum⟩
    exact ⟨E_ram, hne, hherm, hsum⟩
  -- Clause 4: Overdetermined `n = 1 < m = 2` vanishing vs `n = m = 2` nonvanishing.
  have h1_u2 : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod p))) := by
    have hm : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod p)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hm]
    exact isUnit_one
  have hover0 : splitWhittakerIntegral p 1 2 k 1 1 = 0 := by
    rw [splitWhittakerIntegral_eq_density hp_pos (le_refl 2) (k := k) 1 1,
      (splitBilinearFactorCount_overdetermined_eq_zero (by decide : 1 < 2) hk 1 1 h1_u2).2,
      Rat.cast_zero]
  have hcrit_ne : splitWhittakerIntegral p 2 2 k 1 1 ≠ 0 :=
    (splitWhittakerIntegral_eq_eulerFactor (k := k) hk (le_refl 2) 1 h1_u2).2.2.2
  exact ⟨hsing, hram_dens, hram_char, hover0, hcrit_ne⟩

end UnitaryShimura.HenselHermitianDensity
