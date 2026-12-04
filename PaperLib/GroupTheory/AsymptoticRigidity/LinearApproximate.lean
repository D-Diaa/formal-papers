module

public import PaperLib.Combinatorics.Additive.SumFree
public import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Linear Approximate Subgroups of Complex General Linear Groups

Quantitative nilpotent coset structure for finite approximate subgroups of complex general linear
groups $\mathrm{GL}_n(\mathbb{C})$, following Breuillard, Green, and Tao (*Geom. Funct. Anal.*
21(4), 2011, 774–819):

1. **Breuillard–Green–Tao theorem over $\mathbb{C}$ (`breuillard_green_tao_complex`)**: for every
   dimension $n \ge 2$, there exist constants $c > 0$ and $\varepsilon \in (0, 1)$ such that every
   finite $k$-approximate subgroup $X \subseteq \mathrm{GL}_n(\mathbb{C})$ meets some left coset
   $g H$ of a nilpotent subgroup $H \le \mathrm{GL}_n(\mathbb{C})$ of nilpotency step at most
   $n - 1$ in at least $\varepsilon |X| / k^c$ elements.
2. **Low-dimensional base cases and step-bound sharpness under standard Lean axioms**:
   - `breuillard_green_tao_complex_zero`: unconditional dimension-$0$ base case with nilpotency
     step $0$ on the trivial group $\mathrm{GL}_0(\mathbb{C})$.
   - `breuillard_green_tao_complex_one`: unconditional dimension-$1$ base case with nilpotency
     step $1$ on the commutative group $\mathrm{GL}_1(\mathbb{C}) \cong \mathbb{C}^\times$.
   - `not_breuillard_green_tao_complex_one_step_zero`: sharpness of the hypothesis $n \ge 2$ for
     the step bound $n - 1$, proved by embedding finite cyclic subgroups of primitive $m$-th roots
     of unity into $\mathrm{GL}_1(\mathbb{C})$ as $1$-approximate subgroups while every step-$0$
     nilpotent subgroup is trivial.
3. **Unified all-dimension and `Finset` / subgroup-intersection corollaries**:
   `breuillard_green_tao_complex_max_one`, `breuillard_green_tao_complex_finset`,
   `breuillard_green_tao_complex_max_one_finset`, and
   `breuillard_green_tao_complex_sq_inter_subgroup`.
4. **Uniform product-free subset conjecture in $\mathrm{GL}_n(\mathbb{C})$**:
   `UniformMulFreeConjecture`, `uniformMulFreeConjecture_def`, `uniformMulFreeConjecture_iff`, and
   the unconditional dimension-$0$ base case `uniformMulFreeConjecture_zero`.

## Main declarations

* `Matrix.GeneralLinearGroup.breuillard_green_tao_complex`: Breuillard–Green–Tao `megatheorem`
  pillar over $\mathbb{C}$ for $n \ge 2$.
* `Matrix.GeneralLinearGroup.breuillard_green_tao_complex_zero`: dimension-$0$ base case under
  standard Lean axioms.
* `Matrix.GeneralLinearGroup.breuillard_green_tao_complex_one`: dimension-$1$ step-$1$ base case
  under standard Lean axioms.
* `Matrix.GeneralLinearGroup.not_breuillard_green_tao_complex_one_step_zero`: dimension-$1$
  step-$0$ sharpness counterexample under standard Lean axioms.
* `Matrix.GeneralLinearGroup.breuillard_green_tao_complex_max_one`: unified all-$n$ theorem with
  nilpotency step $\max(1, n - 1)$.
* `Matrix.GeneralLinearGroup.breuillard_green_tao_complex_finset`,
  `Matrix.GeneralLinearGroup.breuillard_green_tao_complex_max_one_finset`,
  `Matrix.GeneralLinearGroup.breuillard_green_tao_complex_sq_inter_subgroup`: `Finset` and
  nilpotent subgroup-intersection corollaries.
* `Matrix.GeneralLinearGroup.UniformMulFreeConjecture`,
  `Matrix.GeneralLinearGroup.uniformMulFreeConjecture_zero`: Stonestrom's uniform product-free
  density conjecture in $\mathrm{GL}_n(\mathbb{C})$ and its unconditional dimension-$0$ case.
-/

public section

open scoped Pointwise commutatorElement

namespace Matrix.GeneralLinearGroup

/-! ### Part 1: Breuillard–Green–Tao Megatheorem Pillar over `ℂ` (`n ≥ 2`) -/

/-- **Breuillard–Green–Tao Linear Approximate Subgroup Theorem over `ℂ`** (Breuillard, Green,
and Tao, *Geom. Funct. Anal.* 21(4), 2011, 774–819): for every dimension `n ≥ 2`, there exist
constants `c > 0` and `ε ∈ (0, 1)` such that every finite `k`-approximate subgroup
`X ⊆ GL_n(ℂ)` meets some left coset `g • H` of a nilpotent subgroup `H ≤ GL_n(ℂ)` of nilpotency
step at most `n - 1` in at least `ε * X.ncard / k ^ c` elements. -/
megatheorem breuillard_green_tao_complex {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)},
        X.Finite → IsApproximateSubgroup k X →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin n) ℂ),
          Group.IsNilpotentOfStep H (n - 1) ∧
          ε * (X.ncard : ℝ) / k ^ c ≤
            ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard : ℝ)

/-! ### Part 2: Low-Dimensional Base Cases and Step-Bound Sharpness Under Standard Lean Axioms -/

private lemma half_mul_div_rpow_one_le {k : ℝ} (hk : 1 ≤ k) (m : ℕ) :
    (1 / 2 : ℝ) * (m : ℝ) / k ^ (1 : ℝ) ≤ (m : ℝ) := by
  rw [Real.rpow_one]
  have hk0 : 0 < k := by linarith
  rw [div_le_iff₀ hk0]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma inter_one_smul_top_eq {G : Type*} [Group G] (X : Set G) :
    X ∩ (1 : G) • ((⊤ : Subgroup G) : Set G) = X := by
  rw [one_smul, Subgroup.coe_top, Set.inter_univ]

private lemma isNilpotentOfStep_zero_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    Group.IsNilpotentOfStep G 0 := by
  rw [Group.isNilpotentOfStep_iff, Group.lowerCentralSeriesOne_one, eq_bot_iff]
  intro x _
  rw [Subgroup.mem_bot]
  exact Subsingleton.elim x 1

private lemma subsingleton_gl_fin_zero :
    Subsingleton (Matrix.GeneralLinearGroup (Fin 0) ℂ) := by
  refine ⟨fun A B ↦ Units.ext ?_⟩
  ext i
  exact Fin.elim0 i

private lemma mul_comm_gl_fin_one (A B : Matrix.GeneralLinearGroup (Fin 1) ℂ) :
    A * B = B * A := by
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private lemma isNilpotentOfStep_one_top_gl_fin_one :
    Group.IsNilpotentOfStep (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) 1 := by
  rw [Group.isNilpotentOfStep_iff, Group.lowerCentralSeriesOne_two_eq_commutator, eq_bot_iff,
    commutator_def, Subgroup.commutator_le]
  rintro x - y -
  rw [Subgroup.mem_bot, commutatorElement_def]
  apply Subtype.ext
  change x.1 * y.1 * x.1⁻¹ * y.1⁻¹ = 1
  rw [mul_comm_gl_fin_one x.1 y.1]
  group

/-- **Dimension-`0` base case under standard Lean axioms**: on the trivial group `GL_0(ℂ)`, every
finite `k`-approximate subgroup `X` meets `1 • ⊤` in all of `X`, where `⊤` has nilpotency step
`0`. -/
theorem breuillard_green_tao_complex_zero :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Set (Matrix.GeneralLinearGroup (Fin 0) ℂ)},
        X.Finite → IsApproximateSubgroup k X →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin 0) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin 0) ℂ),
          Group.IsNilpotentOfStep H 0 ∧
          ε * (X.ncard : ℝ) / k ^ c ≤
            ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin 0) ℂ))).ncard : ℝ) := by
  refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun {_} {X} _ hX ↦ ?_⟩
  have hsub : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) ℂ) := subsingleton_gl_fin_zero
  have hsub_top : Subsingleton (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 0) ℂ)) :=
    ⟨fun x y ↦ Subtype.ext (hsub.elim x.1 y.1)⟩
  refine ⟨⊤, 1, @isNilpotentOfStep_zero_of_subsingleton _ _ hsub_top, ?_⟩
  rw [inter_one_smul_top_eq]
  exact half_mul_div_rpow_one_le hX.one_le X.ncard

/-- **Dimension-`1` base case under standard Lean axioms**: because `GL_1(ℂ)` is commutative,
`⊤ ≤ GL_1(ℂ)` is nilpotent of step at most `1`, so every finite `k`-approximate subgroup
`X ⊆ GL_1(ℂ)` meets `1 • ⊤` in all of `X`. -/
theorem breuillard_green_tao_complex_one :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ)},
        X.Finite → IsApproximateSubgroup k X →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin 1) ℂ),
          Group.IsNilpotentOfStep H 1 ∧
          ε * (X.ncard : ℝ) / k ^ c ≤
            ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ))).ncard : ℝ) := by
  refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun {_} {X} _ hX ↦ ?_⟩
  refine ⟨⊤, 1, isNilpotentOfStep_one_top_gl_fin_one, ?_⟩
  rw [inter_one_smul_top_eq]
  exact half_mul_div_rpow_one_le hX.one_le X.ncard

private lemma coe_eq_singleton_one_of_isNilpotentOfStep_zero {G : Type*} [Group G]
    {H : Subgroup G} (hH : Group.IsNilpotentOfStep H 0) :
    (H : Set G) = {1} := by
  rw [Group.isNilpotentOfStep_iff, Group.lowerCentralSeriesOne_one] at hH
  ext x
  simp only [SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ H.one_mem⟩
  have hmem : (⟨x, hx⟩ : H) ∈ (⊤ : Subgroup H) := Subgroup.mem_top _
  rw [hH, Subgroup.mem_bot] at hmem
  exact congrArg Subtype.val hmem

private lemma ncard_inter_smul_le_one_of_isNilpotentOfStep_zero {G : Type*} [Group G]
    (X : Set G) {H : Subgroup G} (g : G) (hH : Group.IsNilpotentOfStep H 0) :
    (X ∩ g • (H : Set G)).ncard ≤ 1 := by
  rw [coe_eq_singleton_one_of_isNilpotentOfStep_zero hH, Set.smul_set_singleton, smul_eq_mul,
    mul_one]
  exact (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_singleton g)).trans
    (by simp [Set.ncard_singleton])

private noncomputable def rootOfUnityGL1 (m : ℕ) (hm : m ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 1) ℂ :=
  Matrix.GeneralLinearGroup.scalar (Fin 1)
    ((Complex.isPrimitiveRoot_exp m hm).isUnit hm).unit

private lemma coe_rootOfUnityGL1_apply (m : ℕ) (hm : m ≠ 0) :
    rootOfUnityGL1 m hm 0 0 = Complex.exp (2 * Real.pi * Complex.I / m) := by
  simp [rootOfUnityGL1]

private lemma rootOfUnityGL1_pow_eq_one_iff (m : ℕ) (hm : m ≠ 0) (j : ℕ) :
    rootOfUnityGL1 m hm ^ j = 1 ↔ m ∣ j := by
  have hζ := Complex.isPrimitiveRoot_exp m hm
  refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · apply hζ.dvd_of_pow_eq_one
    have hentry : (rootOfUnityGL1 m hm ^ j) 0 0 = (1 : Matrix.GeneralLinearGroup (Fin 1) ℂ) 0 0 :=
      by rw [h]
    have hpow : ∀ k : ℕ, (rootOfUnityGL1 m hm ^ k) 0 0 =
        (Complex.exp (2 * Real.pi * Complex.I / m)) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, ih,
          coe_rootOfUnityGL1_apply]
    simpa [hpow j] using hentry
  · rw [hq, pow_mul]
    have h1 : rootOfUnityGL1 m hm ^ m = 1 := by
      dsimp [rootOfUnityGL1]
      rw [← map_pow]
      have hu : ((hζ.isUnit hm).unit : ℂˣ) ^ m = 1 := by
        ext
        simpa [Units.val_pow_eq_pow_val] using hζ.pow_eq_one
      rw [hu, map_one]
    rw [h1, one_pow]

private lemma exists_one_approx_subgroup_gl_fin_one_ncard (m : ℕ) (hm : m ≠ 0) :
    ∃ X : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ),
      X.Finite ∧ IsApproximateSubgroup 1 X ∧ X.ncard = m := by
  classical
  let u := rootOfUnityGL1 m hm
  let K : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := Subgroup.zpowers u
  let S : Finset (Matrix.GeneralLinearGroup (Fin 1) ℂ) :=
    (Finset.range m).image (fun j : ℕ ↦ u ^ j)
  have hu_pow : u ^ m = 1 := (rootOfUnityGL1_pow_eq_one_iff m hm m).mpr (dvd_refl m)
  have hSK : (S : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ)) = (K : Set _) := by
    ext x
    simp only [S, K, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨(j : ℤ), zpow_natCast u j⟩
    · rintro ⟨z, rfl⟩
      have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm.bot_lt
      let r : ℕ := (z % (m : ℤ)).toNat
      have hr_nonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr hm)
      have hr_eq : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
      have hr_lt : r < m := by
        have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_pos
        omega
      refine ⟨r, hr_lt, ?_⟩
      have hz : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod z (m : ℤ)
        omega
      conv_rhs => rw [hz]
      rw [zpow_add, zpow_mul, zpow_natCast, hu_pow, one_zpow, one_mul, zpow_natCast]
  have haux : ∀ {a b : ℕ}, a ≤ b → b < m → u ^ a = u ^ b → a = b := by
    intro a b hle hb hab
    have hsub : u ^ (b - a) = 1 := by
      apply mul_left_cancel (a := u ^ a)
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hab]
    have hdvd : m ∣ b - a := (rootOfUnityGL1_pow_eq_one_iff m hm (b - a)).mp hsub
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hinj : Set.InjOn (fun j : ℕ ↦ u ^ j) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp only at hij
    rcases le_total i j with hle | hle
    · exact haux hle hj hij
    · exact (haux hle hi hij.symm).symm
  refine ⟨(K : Set _), hSK ▸ S.finite_toSet, IsApproximateSubgroup.subgroup, ?_⟩
  rw [← hSK, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- **Sharpness of `2 ≤ n` in `breuillard_green_tao_complex` under standard Lean axioms**: at
dimension `n = 1`, replacing the abelian step bound `1` by `n - 1 = 0` is false, because finite
cyclic subgroups of `GL_1(ℂ)` generated by primitive `m`-th roots of unity are `1`-approximate
subgroups of arbitrarily large cardinality `m`, whereas every step-`0` nilpotent subgroup has
cardinality `1`. -/
theorem not_breuillard_green_tao_complex_one_step_zero :
    ¬ ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ)},
        X.Finite → IsApproximateSubgroup k X →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin 1) ℂ),
          Group.IsNilpotentOfStep H 0 ∧
          ε * (X.ncard : ℝ) / k ^ c ≤
            ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ))).ncard : ℝ) := by
  rintro ⟨c, ε, _, hε, _, hBGT⟩
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / ε)
  have hm_pos : 0 < (m : ℝ) := lt_trans (one_div_pos.mpr hε) hm_gt
  have hm_ne : m ≠ 0 := by
    intro hm0
    simp [hm0] at hm_pos
  obtain ⟨X, hXfin, hXapprox, hXcard⟩ := exists_one_approx_subgroup_gl_fin_one_ncard m hm_ne
  obtain ⟨H, g, hH0, hbound⟩ := hBGT hXfin hXapprox
  have hle1 : ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ))).ncard : ℝ) ≤ 1 := by
    exact_mod_cast ncard_inter_smul_le_one_of_isNilpotentOfStep_zero X g hH0
  rw [hXcard, Real.one_rpow, div_one] at hbound
  have hgt1 : 1 < ε * (m : ℝ) := (div_lt_iff₀' hε).mp hm_gt
  linarith

/-! ### Part 3: All-Dimension, `Finset`, and Subgroup-Intersection Corollaries -/

/-- **Unified all-dimension Breuillard–Green–Tao theorem over `ℂ`**: for every `n : ℕ` (including
`n = 0` and `n = 1`), there exist constants `c > 0` and `ε ∈ (0, 1)` such that every finite
`k`-approximate subgroup `X ⊆ GL_n(ℂ)` meets some left coset `g • H` of a nilpotent subgroup
`H ≤ GL_n(ℂ)` of nilpotency step at most `max 1 (n - 1)` in at least `ε * X.ncard / k ^ c`
elements. -/
@[megatheorem_corollary]
theorem breuillard_green_tao_complex_max_one (n : ℕ) :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)},
        X.Finite → IsApproximateSubgroup k X →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin n) ℂ),
          Group.IsNilpotentOfStep H (max 1 (n - 1)) ∧
          ε * (X.ncard : ℝ) / k ^ c ≤
            ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard : ℝ) := by
  rcases n with _ | _ | m
  · obtain ⟨c, ε, hc, hε0, hε1, h0⟩ := breuillard_green_tao_complex_zero
    refine ⟨c, ε, hc, hε0, hε1, fun hXfin hX ↦ ?_⟩
    obtain ⟨H, g, hH, hcard⟩ := h0 hXfin hX
    exact ⟨H, g, hH.mono (Nat.zero_le _), hcard⟩
  · simpa using breuillard_green_tao_complex_one
  · have hn : 2 ≤ m + 2 := by omega
    have hmax : max 1 (m + 2 - 1) = m + 2 - 1 := by omega
    rw [hmax]
    exact breuillard_green_tao_complex hn

/-- **`Finset` formulation of `breuillard_green_tao_complex`** (`n ≥ 2`): every `Finset`
`k`-approximate subgroup `X` of `GL_n(ℂ)` meets a left coset `g • H` of a step-`(n - 1)` nilpotent
subgroup `H ≤ GL_n(ℂ)` in at least `ε * #X / k ^ c` elements. -/
@[megatheorem_corollary]
theorem breuillard_green_tao_complex_finset {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Finset (Matrix.GeneralLinearGroup (Fin n) ℂ)},
        IsApproximateSubgroup k (X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin n) ℂ),
          Group.IsNilpotentOfStep H (n - 1) ∧
          ε * (X.card : ℝ) / k ^ c ≤
            (((X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∩
              g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard : ℝ) := by
  obtain ⟨c, ε, hc, hε0, hε1, hBGT⟩ := breuillard_green_tao_complex hn
  refine ⟨c, ε, hc, hε0, hε1, fun {_} {X} hX ↦ ?_⟩
  obtain ⟨H, g, hH, hcard⟩ := hBGT X.finite_toSet hX
  rw [Set.ncard_coe_finset] at hcard
  exact ⟨H, g, hH, hcard⟩

/-- **All-dimension `Finset` formulation of `breuillard_green_tao_complex_max_one`**: for every
`n : ℕ`, every `Finset` `k`-approximate subgroup `X` of `GL_n(ℂ)` meets a left coset `g • H` of a
step-`max 1 (n - 1)` nilpotent subgroup `H ≤ GL_n(ℂ)` in at least `ε * #X / k ^ c` elements. -/
@[megatheorem_corollary]
theorem breuillard_green_tao_complex_max_one_finset (n : ℕ) :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Finset (Matrix.GeneralLinearGroup (Fin n) ℂ)},
        IsApproximateSubgroup k (X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin n) ℂ),
          Group.IsNilpotentOfStep H (max 1 (n - 1)) ∧
          ε * (X.card : ℝ) / k ^ c ≤
            (((X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∩
              g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard : ℝ) := by
  obtain ⟨c, ε, hc, hε0, hε1, hBGT⟩ := breuillard_green_tao_complex_max_one n
  refine ⟨c, ε, hc, hε0, hε1, fun {_} {X} hX ↦ ?_⟩
  obtain ⟨H, g, hH, hcard⟩ := hBGT X.finite_toSet hX
  rw [Set.ncard_coe_finset] at hcard
  exact ⟨H, g, hH, hcard⟩

/-- **Subgroup-intersection form of the Breuillard–Green–Tao theorem over `ℂ`** (`n ≥ 2`): for
every finite `k`-approximate subgroup `X ⊆ GL_n(ℂ)`, there exists a step-`(n - 1)` nilpotent
subgroup `H ≤ GL_n(ℂ)` such that `X ^ 2 ∩ H` is a finite `k ^ 3`-approximate subgroup of
cardinality at least `ε * X.ncard / k ^ c`. -/
@[megatheorem_corollary]
theorem breuillard_green_tao_complex_sq_inter_subgroup {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)},
        X.Finite → IsApproximateSubgroup k X →
        ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
          Group.IsNilpotentOfStep H (n - 1) ∧
          IsApproximateSubgroup (k ^ 3)
            (X ^ 2 ∩ (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))) ∧
          ε * (X.ncard : ℝ) / k ^ c ≤
            ((X ^ 2 ∩ (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard : ℝ) := by
  obtain ⟨c, ε, hc, hε0, hε1, hBGT⟩ := breuillard_green_tao_complex hn
  refine ⟨c, ε, hc, hε0, hε1, fun {k} {X} hXfin hX ↦ ?_⟩
  obtain ⟨H, g, hH, hcard⟩ := hBGT hXfin hX
  refine ⟨H, hH, hX.sq_inter_subgroup H, ?_⟩
  have hXpos : 0 < (X.ncard : ℝ) := by
    exact_mod_cast Set.ncard_pos hXfin |>.mpr ⟨1, hX.one_mem⟩
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hX.one_le
  have hrpow_pos : 0 < k ^ c := Real.rpow_pos_of_pos hkpos c
  have hinter_pos :
      0 < ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hε0 hXpos) hrpow_pos) hcard
  have hinter_ne :
      (g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))) ∩ X ≠ ∅ := by
    rw [Set.inter_comm]
    intro hemp
    simp [hemp] at hinter_pos
  rcases hX.smul_subgroup_inter_eq_empty_or_subset H g with hemp | ⟨g₀, -, hsub⟩
  · exact absurd hemp hinter_ne
  · have hfin_sq :
        (X ^ 2 ∩ (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).Finite := by
      rw [sq]
      exact (hXfin.mul hXfin).inter_of_left _
    have hle :
        (X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard ≤
          (X ^ 2 ∩ (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard := by
      rw [Set.inter_comm]
      calc ((g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))) ∩ X).ncard
          ≤ (g₀ • (X ^ 2 ∩ (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)))).ncard :=
            Set.ncard_le_ncard hsub (hfin_sq.map _)
        _ = (X ^ 2 ∩ (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard :=
            Set.ncard_image_of_injective _ (MulAction.injective g₀)
    exact hcard.trans (by exact_mod_cast hle)

/-! ### Part 4: Uniform Product-Free Density Conjecture in `GL_n(ℂ)` -/

/-- **Stonestrom's Conjecture on Uniform Product-Free Density in `GL_n(ℂ)`**
(Atticus Stonestrom, *Discrete Mathematics* **346**(10), 113532, 2023): there exists a constant
`δ > 0` (depending only on `n`) such that every finite subset
`X : Finset (Matrix.GeneralLinearGroup (Fin n) ℂ)` distinct from `{1}` contains a product-free
subset `P ⊆ X` of cardinality `#P ≥ δ * #X`. -/
def UniformMulFreeConjecture (n : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ X : Finset (Matrix.GeneralLinearGroup (Fin n) ℂ),
      (X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ≠ {1} →
      ∃ P ⊆ X, Set.IsMulFree (P : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∧
        δ * (X.card : ℝ) ≤ (P.card : ℝ)

/-- Definitional equality for `Matrix.GeneralLinearGroup.UniformMulFreeConjecture`. -/
theorem uniformMulFreeConjecture_def (n : ℕ) :
    UniformMulFreeConjecture n =
      (∃ δ : ℝ, 0 < δ ∧
        ∀ X : Finset (Matrix.GeneralLinearGroup (Fin n) ℂ),
          (X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ≠ {1} →
          ∃ P ⊆ X, Set.IsMulFree (P : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∧
            δ * (X.card : ℝ) ≤ (P.card : ℝ)) := by rfl

/-- Characterization of `Matrix.GeneralLinearGroup.UniformMulFreeConjecture`. -/
@[simp, grind =]
theorem uniformMulFreeConjecture_iff {n : ℕ} :
    UniformMulFreeConjecture n ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ X : Finset (Matrix.GeneralLinearGroup (Fin n) ℂ),
          (X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ≠ {1} →
          ∃ P ⊆ X, Set.IsMulFree (P : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∧
            δ * (X.card : ℝ) ≤ (P.card : ℝ) := by rfl

/-- Unconditional dimension-`0` base case under standard Lean axioms: `UniformMulFreeConjecture 0`
holds because `GL_0(ℂ)` is trivial, so the empty set is its only finite subset distinct from
`{1}`. -/
theorem uniformMulFreeConjecture_zero : UniformMulFreeConjecture 0 := by
  have hsub : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) ℂ) := subsingleton_gl_fin_zero
  refine ⟨1 / 2, by norm_num, fun X hX ↦ ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  · exfalso
    apply hX
    ext y
    simp only [Finset.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ hsub.elim y 1, fun _ ↦ hsub.elim y x ▸ hx⟩

end Matrix.GeneralLinearGroup
