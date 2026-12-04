module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Ramified and Dyadic Local Index Factors for Definite Hermitian Lattices

This module develops the smooth integral group scheme invariants and explicit local mass index
factors $e_v(L_v) \in \mathbb{Q}_{>0}$ for local Hermitian lattices $L_v = \bigoplus_{i=1}^r L_i$
of arbitrary rank $n \ge 1$ at tame odd ramified places ($v \nmid 2$) and wild dyadic ramified
places ($v \mid 2$) of a CM extension $E/F$, following Theorem 10.20 of Gan and Yu (2000), the
dyadic group-scheme classification of Cho (2015), and Theorem 3.3.9 of Kirschmer (2016).

## Main definitions and theorems

* Classical finite group orders over $\mathbb{F}_q$ (`glOrder`, `symplecticOrder`, `unitaryOrder`,
  `oddSpecialOrthogonalOrder`, `evenSpecialOrthogonalOrder`), strict positivity for $q \ge 2$,
  signed integer product formulas, and `symplecticOrder_eq_mul_evenSpecialOrthogonalOrder`.
* Local ramification regimes (`RamificationRegime`), ramified local places (`LocalRamifiedPlace`,
  `IsRamifiedPlace`), special-fiber block geometries (`BlockSpecialFiberKind`), modular Jordan
  blocks (`JordanBlock`, `IsCompatibleBlock`), and multi-block Jordan splittings
  (`RamifiedJordanSplitting`, `IsJordanSplitting`).
* Smooth integral model invariants: `reductiveQuotientOrder`, `reductiveQuotientDim`,
  `componentExponent`, `componentGroupOrder`, `moyPrasadExponent`, `localAutomorphismDensity`,
  `referenceDensity`, and the positive rational local index factor `localIndexFactor`.
* Closed unimodular evaluations across all ranks $n \ge 1$ and all ramified regimes, tame
  component counting, uniform $\pi_F$-scaling invariance, wild dyadic norm-conductor component
  drops, higher-rank ground producers, and sharpness counterexamples.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

/-! ### 1. Finite Classical Group Orders over $\mathbb{F}_q$ -/

/-- Order $|\mathrm{GL}_m(\mathbb{F}_q)| = \prod_{j=0}^{m-1} (q^m - q^j)$ over $\mathbb{F}_q$. -/
def glOrder (q m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, (q ^ m - q ^ j)

/-- Order $|\mathrm{Sp}_{2m}(\mathbb{F}_q)| = q^{m^2} \prod_{j=1}^m (q^{2j} - 1)$ over
$\mathbb{F}_q$. -/
def symplecticOrder (q m : ℕ) : ℕ :=
  q ^ (m ^ 2) * ∏ j ∈ Finset.range m, (q ^ (2 * (j + 1)) - 1)

/-- Individual polynomial factor $q^j - (-1)^j$ in $|\mathrm{U}_m(\mathbb{F}_{q^2}/\mathbb{F}_q)|$.
-/
def unitaryFactor (q j : ℕ) : ℕ :=
  if j % 2 = 0 then q ^ j - 1 else q ^ j + 1

/-- Order $|\mathrm{U}_m(\mathbb{F}_{q^2}/\mathbb{F}_q)| = q^{\binom{m}{2}} \prod_{j=1}^m
(q^j - (-1)^j)$ of the finite unitary group over $\mathbb{F}_{q^2}/\mathbb{F}_q$. -/
def unitaryOrder (q m : ℕ) : ℕ :=
  q ^ (m * (m - 1) / 2) * ∏ j ∈ Finset.range m, unitaryFactor q (j + 1)

/-- Discriminant / Arf sign $\varepsilon \in \{+1, -1\}$ classifying split (`plus`) versus
non-split (`minus`) even-dimensional orthogonal spaces over $\mathbb{F}_q$. -/
inductive OrthogonalSign : Type where
  | plus : OrthogonalSign
  | minus : OrthogonalSign

/-- Explicit decidable equality on `OrthogonalSign`. -/
scoped instance instDecidableEqOrthogonalSign : DecidableEq OrthogonalSign
  | .plus, .plus => isTrue rfl
  | .plus, .minus => isFalse nofun
  | .minus, .plus => isFalse nofun
  | .minus, .minus => isTrue rfl

/-- Integer sign value $+1$ or $-1$ attached to an `OrthogonalSign`. -/
def OrthogonalSign.signInt : OrthogonalSign → ℤ
  | .plus => 1
  | .minus => -1

/-- Group multiplication on `OrthogonalSign` under orthogonal direct sum of even-rank spaces. -/
def OrthogonalSign.mul : OrthogonalSign → OrthogonalSign → OrthogonalSign
  | .plus, s => s
  | .minus, .plus => .minus
  | .minus, .minus => .plus

/-- Order $|\mathrm{SO}_{2m+1}(\mathbb{F}_q)| = q^{m^2} \prod_{j=1}^m (q^{2j} - 1)$ in odd rank. -/
def oddSpecialOrthogonalOrder (q m : ℕ) : ℕ :=
  symplecticOrder q m

/-- Middle torus factor $q^m - \varepsilon$ in $|\mathrm{SO}_{2m}^\varepsilon(\mathbb{F}_q)|$. -/
def evenTorusFactor (q m : ℕ) : OrthogonalSign → ℕ
  | .plus => q ^ m - 1
  | .minus => q ^ m + 1

/-- Complementary factor $q^m + \varepsilon$ appearing in
$|\mathrm{Sp}_{2m}(\mathbb{F}_q)| / (q^m |\mathrm{SO}_{2m}^\varepsilon(\mathbb{F}_q)|)$. -/
def evenCofactor (q m : ℕ) : OrthogonalSign → ℕ
  | .plus => q ^ m + 1
  | .minus => q ^ m - 1

/-- Order $|\mathrm{SO}_{2m}^\varepsilon(\mathbb{F}_q)| = q^{m(m-1)} (q^m - \varepsilon)
\prod_{j=1}^{m-1} (q^{2j} - 1)$ for $m \ge 1$ (and $1$ for $m = 0$). -/
def evenSpecialOrthogonalOrder (q m : ℕ) (ε : OrthogonalSign) : ℕ :=
  if m = 0 then 1
  else q ^ (m * (m - 1)) * evenTorusFactor q m ε *
    ∏ j ∈ Finset.range (m - 1), (q ^ (2 * (j + 1)) - 1)

/-- Symplectic local Euler factor $\prod_{j=1}^m (1 - q^{-2j}) \in \mathbb{Q}$ at a ramified place.
-/
def eulerSymplecticProduct (q m : ℕ) : ℚ :=
  ∏ j ∈ Finset.range m, (1 - ((q : ℚ) ^ (2 * (j + 1)))⁻¹)

@[scoped simp]
theorem signInt_plus : OrthogonalSign.plus.signInt = 1 := rfl

@[scoped simp]
theorem signInt_minus : OrthogonalSign.minus.signInt = -1 := rfl

theorem signInt_mul : ∀ (ε₁ ε₂ : OrthogonalSign),
    (ε₁.mul ε₂).signInt = ε₁.signInt * ε₂.signInt
  | .plus, .plus | .plus, .minus | .minus, .plus | .minus, .minus => rfl

theorem signInt_sq : ∀ (ε : OrthogonalSign), ε.signInt ^ 2 = 1
  | .plus | .minus => rfl

@[scoped simp]
theorem glOrder_zero (q : ℕ) : glOrder q 0 = 1 := by simp [glOrder]

theorem glOrder_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) : 0 < glOrder q m := by
  unfold glOrder
  apply Finset.prod_pos
  intro j hj
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hj))

@[scoped simp]
theorem symplecticOrder_zero (q : ℕ) : symplecticOrder q 0 = 1 := by simp [symplecticOrder]

theorem symplecticOrder_one (q : ℕ) : symplecticOrder q 1 = q * (q ^ 2 - 1) := by
  simp [symplecticOrder]

theorem symplecticOrder_succ (q m : ℕ) :
    symplecticOrder q (m + 1) =
      q ^ (2 * m + 1) * (q ^ (2 * (m + 1)) - 1) * symplecticOrder q m := by
  unfold symplecticOrder
  rw [Finset.prod_range_succ]
  have hexp : (m + 1) ^ 2 = (2 * m + 1) + m ^ 2 := by ring
  rw [hexp, pow_add]
  ring

theorem symplecticOrder_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) : 0 < symplecticOrder q m := by
  unfold symplecticOrder
  apply Nat.mul_pos (Nat.pow_pos (by omega))
  apply Finset.prod_pos
  intro j _
  exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))

@[scoped simp]
theorem unitaryOrder_zero (q : ℕ) : unitaryOrder q 0 = 1 := by simp [unitaryOrder]

theorem unitaryFactor_pos {q : ℕ} (hq : 2 ≤ q) (j : ℕ) (hj : 1 ≤ j) : 0 < unitaryFactor q j := by
  unfold unitaryFactor
  split_ifs
  · exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  · positivity

theorem unitaryOrder_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) : 0 < unitaryOrder q m := by
  unfold unitaryOrder
  refine Nat.mul_pos (Nat.pow_pos (by omega)) (Finset.prod_pos fun j _ => ?_)
  exact unitaryFactor_pos hq (j + 1) (by omega)

theorem unitaryFactor_coe_int {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    (unitaryFactor q j : ℤ) = (q : ℤ) ^ j - (-1 : ℤ) ^ j := by
  unfold unitaryFactor
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hmod : (2 * k) % 2 = 0 := by omega
    have hle : 1 ≤ q ^ (2 * k) := Nat.one_le_pow (2 * k) q (by omega)
    simp only [hmod, ↓reduceIte, Nat.cast_sub hle, pow_mul (-1 : ℤ) 2 k]
    norm_num
  · have hmod : ¬ ((2 * k + 1) % 2 = 0) := by omega
    simp only [hmod, ↓reduceIte, pow_add (-1 : ℤ) (2 * k) 1, pow_mul (-1 : ℤ) 2 k]
    push_cast
    ring

theorem unitaryOrder_coe_int {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (unitaryOrder q m : ℤ) =
      (q : ℤ) ^ (m * (m - 1) / 2) *
        ∏ j ∈ Finset.range m, ((q : ℤ) ^ (j + 1) - (-1 : ℤ) ^ (j + 1)) := by
  unfold unitaryOrder
  push_cast
  exact congrArg _ (Finset.prod_congr rfl fun j _ => unitaryFactor_coe_int hq (j + 1))

@[scoped simp]
theorem oddSpecialOrthogonalOrder_eq (q m : ℕ) :
    oddSpecialOrthogonalOrder q m = symplecticOrder q m := rfl

theorem oddSpecialOrthogonalOrder_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    0 < oddSpecialOrthogonalOrder q m := symplecticOrder_pos hq m

@[scoped simp]
theorem evenSpecialOrthogonalOrder_zero (q : ℕ) (ε : OrthogonalSign) :
    evenSpecialOrthogonalOrder q 0 ε = 1 := by simp [evenSpecialOrthogonalOrder]

theorem evenTorusFactor_pos {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ∀ (ε : OrthogonalSign), 0 < evenTorusFactor q m ε
  | .plus => Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  | .minus => Nat.succ_pos (q ^ m)

theorem evenSpecialOrthogonalOrder_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (ε : OrthogonalSign) :
    0 < evenSpecialOrthogonalOrder q m ε := by
  unfold evenSpecialOrthogonalOrder
  split_ifs with hm
  · norm_num
  · refine Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (evenTorusFactor_pos hq (by omega) ε))
      (Finset.prod_pos fun _ _ => Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega)))

theorem evenTorusFactor_mul_evenCofactor {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (ε : OrthogonalSign) :
    evenTorusFactor q m ε * evenCofactor q m ε = q ^ (2 * m) - 1 := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have h2 : 1 ≤ q ^ (2 * m) := Nat.one_le_pow (2 * m) q (by omega)
  cases ε
  all_goals
    dsimp only [evenTorusFactor, evenCofactor]
    zify [h1, h2]
    ring

theorem evenCofactor_coe_rat {q m : ℕ} (hq : 2 ≤ q) (ε : OrthogonalSign) :
    (evenCofactor q m ε : ℚ) = (q : ℚ) ^ m + (ε.signInt : ℚ) := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  cases ε
  · simp [evenCofactor]
  · simp only [evenCofactor, signInt_minus, Nat.cast_sub h1]
    push_cast
    ring

/-- Fundamental classical order identity
$|\mathrm{Sp}_{2m}(\mathbb{F}_q)| = q^m (q^m + \varepsilon)
|\mathrm{SO}_{2m}^\varepsilon(\mathbb{F}_q)|$ for $m \ge 1$ and $q \ge 2$. -/
theorem symplecticOrder_eq_mul_evenSpecialOrthogonalOrder {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (ε : OrthogonalSign) :
    symplecticOrder q m = q ^ m * evenCofactor q m ε * evenSpecialOrthogonalOrder q m ε := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  unfold symplecticOrder evenSpecialOrthogonalOrder
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  rw [Finset.prod_range_succ]
  have htor := evenTorusFactor_mul_evenCofactor hq (k + 1) ε
  have hexp : (k + 1) ^ 2 = (k + 1) + (k + 1) * k := by ring
  calc
    q ^ ((k + 1) ^ 2) *
        ((∏ j ∈ Finset.range k, (q ^ (2 * (j + 1)) - 1)) * (q ^ (2 * (k + 1)) - 1))
      = q ^ ((k + 1) ^ 2) * (evenTorusFactor q (k + 1) ε * evenCofactor q (k + 1) ε) *
          ∏ j ∈ Finset.range k, (q ^ (2 * (j + 1)) - 1) := by
        rw [htor]
        ring
    _ = q ^ (k + 1) * evenCofactor q (k + 1) ε *
          (q ^ ((k + 1) * k) * evenTorusFactor q (k + 1) ε *
            ∏ j ∈ Finset.range k, (q ^ (2 * (j + 1)) - 1)) := by
        rw [hexp, pow_add]
        ring

@[scoped simp]
theorem eulerSymplecticProduct_zero (q : ℕ) : eulerSymplecticProduct q 0 = 1 := by
  simp [eulerSymplecticProduct]

theorem eulerSymplecticProduct_succ (q m : ℕ) :
    eulerSymplecticProduct q (m + 1) =
      eulerSymplecticProduct q m * (1 - ((q : ℚ) ^ (2 * (m + 1)))⁻¹) :=
  Finset.prod_range_succ _ m

/-- Exact rational identity expressing $\prod_{j=1}^m (1 - q^{-2j})$ as
$|\mathrm{Sp}_{2m}(\mathbb{F}_q)| / q^{m(2m+1)}$ for any $q \ge 2$ and $m \ge 0$. -/
theorem eulerSymplecticProduct_eq_symplecticOrder_div {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    eulerSymplecticProduct q m =
      (symplecticOrder q m : ℚ) / (q : ℚ) ^ (m * (2 * m + 1)) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  induction m with
  | zero => simp [eulerSymplecticProduct, symplecticOrder]
  | succ k ih =>
    rw [eulerSymplecticProduct_succ, ih, symplecticOrder_succ]
    have hsub : 1 ≤ q ^ (2 * (k + 1)) := Nat.one_le_pow (2 * (k + 1)) q (by omega)
    push_cast [Nat.cast_sub hsub]
    have hexp : (k + 1) * (2 * (k + 1) + 1) = k * (2 * k + 1) + (2 * k + 1) + 2 * (k + 1) := by
      ring
    rw [hexp, pow_add, pow_add]
    field_simp [hq0]
    ring

theorem eulerSymplecticProduct_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    0 < eulerSymplecticProduct q m := by
  rw [eulerSymplecticProduct_eq_symplecticOrder_div hq m]
  exact div_pos (by exact_mod_cast symplecticOrder_pos hq m) (by positivity)

/-! ### 2. Ramification Regimes, Local Places, and Jordan Splittings -/

/-- Local ramification regime of a quadratic CM completion $E_v / F_v$:
`tameOdd` ($d_v = 1$), `wildDyadicUnit k₀` ($d_v = 2 k_0$), or `wildDyadicPrime k₀`
($d_v = 2 k_0 + 1$). -/
inductive RamificationRegime : Type where
  | tameOdd : RamificationRegime
  | wildDyadicUnit : ℕ → RamificationRegime
  | wildDyadicPrime : ℕ → RamificationRegime

/-- Explicit decidable equality on `RamificationRegime`. -/
scoped instance instDecidableEqRamificationRegime : DecidableEq RamificationRegime
  | .tameOdd, .tameOdd => isTrue rfl
  | .tameOdd, .wildDyadicUnit _ => isFalse nofun
  | .tameOdd, .wildDyadicPrime _ => isFalse nofun
  | .wildDyadicUnit _, .tameOdd => isFalse nofun
  | .wildDyadicUnit a, .wildDyadicUnit b =>
      if h : a = b then isTrue (h ▸ rfl)
      else isFalse fun heq => h (RamificationRegime.wildDyadicUnit.inj heq)
  | .wildDyadicUnit _, .wildDyadicPrime _ => isFalse nofun
  | .wildDyadicPrime _, .tameOdd => isFalse nofun
  | .wildDyadicPrime _, .wildDyadicUnit _ => isFalse nofun
  | .wildDyadicPrime a, .wildDyadicPrime b =>
      if h : a = b then isTrue (h ▸ rfl)
      else isFalse fun heq => h (RamificationRegime.wildDyadicPrime.inj heq)

/-- Valuation $d_v = v_{\mathfrak{P}_v}(\mathfrak{d}_{E_v/F_v}) \ge 1$ of the relative different. -/
def RamificationRegime.differentExponent : RamificationRegime → ℕ
  | .tameOdd => 1
  | .wildDyadicUnit k => 2 * k
  | .wildDyadicPrime k => 2 * k + 1

@[scoped simp]
theorem differentExponent_tameOdd : RamificationRegime.tameOdd.differentExponent = 1 := rfl

@[scoped simp]
theorem differentExponent_wildDyadicUnit (k : ℕ) :
    (RamificationRegime.wildDyadicUnit k).differentExponent = 2 * k := rfl

@[scoped simp]
theorem differentExponent_wildDyadicPrime (k : ℕ) :
    (RamificationRegime.wildDyadicPrime k).differentExponent = 2 * k + 1 := rfl

/-- Local invariants of a finite place $v$ of $F$ that ramifies in $E$. -/
structure LocalRamifiedPlace : Type where
  /-- Residue field cardinality $q = |\mathcal{O}_{F_v}/\mathfrak{p}_v|$. -/
  residueCard : ℕ
  /-- Tame odd or wild dyadic ramification regime of $E_v/F_v$. -/
  regime : RamificationRegime

/-- Arithmetic compatibility predicate for a ramified local place $v$. -/
def IsRamifiedPlace (v : LocalRamifiedPlace) : Prop :=
  2 ≤ v.residueCard ∧
    match v.regime with
    | .tameOdd => v.residueCard % 2 = 1
    | .wildDyadicUnit k => v.residueCard % 2 = 0 ∧ 1 ≤ k
    | .wildDyadicPrime k => v.residueCard % 2 = 0 ∧ 1 ≤ k

theorem differentExponent_pos_of_isRamifiedPlace {v : LocalRamifiedPlace}
    (hv : IsRamifiedPlace v) : 1 ≤ v.regime.differentExponent := by
  rcases v with ⟨_, _ | k | k⟩
  · simp
  · have hk := hv.2.2
    simp only [differentExponent_wildDyadicUnit]
    omega
  · have hk := hv.2.2
    simp only [differentExponent_wildDyadicPrime]
    omega

private theorem two_le_differentExponent_of_ne_tameOdd {v : LocalRamifiedPlace}
    (hv : IsRamifiedPlace v) (ht : v.regime ≠ .tameOdd) : 2 ≤ v.regime.differentExponent := by
  rcases v with ⟨_, _ | k | k⟩
  · exact False.elim (ht rfl)
  · have hk := hv.2.2
    simp only [differentExponent_wildDyadicUnit]
    omega
  · have hk := hv.2.2
    simp only [differentExponent_wildDyadicPrime]
    omega

/-- Special-fiber reductive geometry of an $\mathfrak{P}_v^{s_i}$-modular Hermitian Jordan block
in the smooth integral group scheme of Gan and Yu (2000) and Cho (2015). -/
inductive BlockSpecialFiberKind : Type where
  | orthogonal : OrthogonalSign → BlockSpecialFiberKind
  | symplecticConnected : BlockSpecialFiberKind
  | dyadicOddNorm : ℤ → BlockSpecialFiberKind

/-- Single modular component $L_i$ in a local Jordan splitting of a Hermitian lattice. -/
structure JordanBlock : Type where
  /-- $\mathfrak{P}_v$-valuation $s_i \in \mathbb{Z}$ of the modular scale ideal. -/
  scale : ℤ
  /-- Positive $\mathcal{O}_{E_v}$-rank $n_i \ge 1$ of the modular component. -/
  rank : ℕ
  /-- Reductive special-fiber classification and dyadic norm parameter of $L_i$. -/
  fiberKind : BlockSpecialFiberKind

/-- Jacobowitz–Cho–Kirschmer compatibility condition for a modular Jordan block $B$. -/
def IsCompatibleBlock (v : LocalRamifiedPlace) (B : JordanBlock) : Prop :=
  1 ≤ B.rank ∧
    match B.fiberKind with
    | .orthogonal ε =>
        (B.scale + (v.regime.differentExponent : ℤ)) % 2 ≠ 0 ∧
          (v.regime = .tameOdd ∨ B.rank % 2 = 0) ∧
          (B.rank % 2 = 1 → ε = .plus)
    | .symplecticConnected =>
        (B.scale + (v.regime.differentExponent : ℤ)) % 2 = 0 ∧ B.rank % 2 = 0
    | .dyadicOddNorm u =>
        v.regime ≠ .tameOdd ∧
          B.scale ≤ 2 * u ∧
          2 * u + 2 ≤ B.scale + (v.regime.differentExponent : ℤ) ∧
          (B.rank % 2 = 1 → B.scale = 2 * u)

theorem scale_mul_rank_even_of_isCompatibleBlock {v : LocalRamifiedPlace} {B : JordanBlock}
    (hB : IsCompatibleBlock v B) : (B.scale * (B.rank : ℤ)) % 2 = 0 := by
  have heven_rk (hr : B.rank % 2 = 0) : (B.scale * (B.rank : ℤ)) % 2 = 0 := by
    have hr2 : B.rank = 2 * (B.rank / 2) := by omega
    rw [hr2]
    push_cast
    rw [← Int.mul_assoc, Int.mul_comm B.scale 2, Int.mul_assoc]
    exact Int.mul_emod_right 2 _
  rcases hB with ⟨_, hkind⟩
  cases hk : B.fiberKind with
  | orthogonal ε =>
    rw [hk] at hkind
    rcases hkind with ⟨hodd, htame | hev, _⟩
    · rw [htame, differentExponent_tameOdd] at hodd
      have hs2 : B.scale = 2 * (B.scale / 2) := by omega
      rw [hs2, Int.mul_assoc]
      exact Int.mul_emod_right 2 _
    · exact heven_rk hev
  | symplecticConnected =>
    rw [hk] at hkind
    exact heven_rk hkind.2
  | dyadicOddNorm u =>
    rw [hk] at hkind
    by_cases hr : B.rank % 2 = 1
    · rw [hkind.2.2.2 hr, Int.mul_assoc]
      exact Int.mul_emod_right 2 _
    · exact heven_rk (by omega)

/-- Complete Jordan decomposition $L_v = \bigoplus_{i=1}^r L_i$ of a nondegenerate Hermitian lattice
over a ramified local place $v$. -/
structure RamifiedJordanSplitting : Type where
  /-- Underlying ramified local place $v$. -/
  place : LocalRamifiedPlace
  /-- Ordered list of modular Jordan blocks $L_1, \dots, L_r$. -/
  blocks : List JordanBlock

/-- Total rank $n = \sum_{i=1}^r n_i$ of a local Jordan splitting. -/
def RamifiedJordanSplitting.totalRank (S : RamifiedJordanSplitting) : ℕ :=
  (S.blocks.map JordanBlock.rank).sum

/-- Total $\mathfrak{P}_v$-valuation $\sum_{i=1}^r s_i n_i$ of the Gram determinant of $L_v$. -/
def RamifiedJordanSplitting.detValuation (S : RamifiedJordanSplitting) : ℤ :=
  (S.blocks.map (fun B => B.scale * (B.rank : ℤ))).sum

/-- Half determinant valuation $(\sum_{i=1}^r s_i n_i) / 2 = v_{\mathfrak{p}_v}(\det L_v)$. -/
def RamifiedJordanSplitting.halfDetValuation (S : RamifiedJordanSplitting) : ℤ :=
  S.detValuation / 2

/-- Structural predicate characterizing a genuine local Jordan splitting. -/
def IsJordanSplitting (S : RamifiedJordanSplitting) : Prop :=
  IsRamifiedPlace S.place ∧
    S.blocks ≠ [] ∧
    List.IsChain (· < ·) (S.blocks.map JordanBlock.scale) ∧
    ∀ B ∈ S.blocks, IsCompatibleBlock S.place B

theorem totalRank_pos_of_isJordanSplitting {S : RamifiedJordanSplitting}
    (hS : IsJordanSplitting S) : 1 ≤ S.totalRank := by
  rcases hS with ⟨_, hne, _, hcompat⟩
  cases hb : S.blocks with
  | nil => exact False.elim (hne hb)
  | cons B rest =>
    unfold RamifiedJordanSplitting.totalRank
    rw [hb, List.map_cons, List.sum_cons]
    have h1 : 1 ≤ B.rank := (hcompat B (by simp [hb])).1
    omega

private theorem list_sum_even_of_forall_even :
    ∀ (xs : List ℤ), (∀ x ∈ xs, x % 2 = 0) → xs.sum % 2 = 0
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.sum_cons]
    have hx : x % 2 = 0 := h x (by simp)
    have hxs : xs.sum % 2 = 0 := list_sum_even_of_forall_even xs (fun y hy => h y (by simp [hy]))
    omega

theorem two_mul_halfDetValuation_eq {S : RamifiedJordanSplitting} (hS : IsJordanSplitting S) :
    2 * S.halfDetValuation = S.detValuation := by
  rcases hS with ⟨_, _, _, hcompat⟩
  unfold RamifiedJordanSplitting.halfDetValuation RamifiedJordanSplitting.detValuation
  have heven : (S.blocks.map (fun B => B.scale * (B.rank : ℤ))).sum % 2 = 0 := by
    apply list_sum_even_of_forall_even
    intro x hx
    rcases List.mem_map.mp hx with ⟨B, hBmem, rfl⟩
    exact scale_mul_rank_even_of_isCompatibleBlock (hcompat B hBmem)
  omega

/-! ### 3. Smooth Group Scheme Orders, Component Index, and Local Mass Factor -/

/-- Valuation $u_i = v_{\mathfrak{p}_v}(\mathfrak{n}(L_i))$ of the norm ideal of a Jordan block. -/
def blockNormValuation (v : LocalRamifiedPlace) (B : JordanBlock) : ℤ :=
  match B.fiberKind with
  | .orthogonal _ => (B.scale + (v.regime.differentExponent : ℤ)) / 2
  | .symplecticConnected => (B.scale + (v.regime.differentExponent : ℤ)) / 2
  | .dyadicOddNorm u => u

/-- Order $|G_i^{\mathrm{red}}(k_v)|$ of the reductive quotient contributed by a single block $B$
over $\mathbb{F}_q$ (Gan and Yu 2000, Thm. 10.20 and Cho 2015, Main Theorem). -/
def blockReductiveOrder (q : ℕ) (B : JordanBlock) : ℕ :=
  match B.fiberKind with
  | .orthogonal ε =>
      if B.rank % 2 = 1 then oddSpecialOrthogonalOrder q (B.rank / 2)
      else evenSpecialOrthogonalOrder q (B.rank / 2) ε
  | .symplecticConnected => symplecticOrder q (B.rank / 2)
  | .dyadicOddNorm _ =>
      if B.rank % 2 = 1 then symplecticOrder q (B.rank / 2)
      else symplecticOrder q (B.rank / 2 - 1)

/-- Dimension $\dim_{\mathbb{F}_q} G_i^{\mathrm{red}}$ of a block's reductive quotient. -/
def blockReductiveDim (B : JordanBlock) : ℕ :=
  match B.fiberKind with
  | .orthogonal _ => B.rank * (B.rank - 1) / 2
  | .symplecticConnected => B.rank * (B.rank + 1) / 2
  | .dyadicOddNorm _ =>
      if B.rank % 2 = 1 then (B.rank - 1) * B.rank / 2
      else (B.rank - 2) * (B.rank - 1) / 2

/-- Boolean indicator of whether a single block $B$ has a disconnected special fiber on its own. -/
def blockHasDisconnectedFiber (B : JordanBlock) : Bool :=
  match B.fiberKind with
  | .orthogonal _ => true
  | .symplecticConnected => false
  | .dyadicOddNorm _ => true

/-- Order $|G_{L_v}^0(k_v) / R_u(G_{L_v}^0(k_v))| = \prod_{i=1}^r |G_i^{\mathrm{red}}(k_v)|$
of the special-fiber reductive quotient of $G_{L_v}$. -/
def reductiveQuotientOrder (S : RamifiedJordanSplitting) : ℕ :=
  (S.blocks.map (blockReductiveOrder S.place.residueCard)).prod

/-- Total algebraic dimension $\sum_{i=1}^r \dim G_i^{\mathrm{red}}$ of the reductive quotient. -/
def reductiveQuotientDim (S : RamifiedJordanSplitting) : ℕ :=
  (S.blocks.map blockReductiveDim).sum

/-- Recursive computation of the component group exponent $b(L_v)$ accounting for wild dyadic
norm-conductor coupling when $u(B_{i+1}) - u(B_i) < d_v$. -/
def blocksComponentExp (v : LocalRamifiedPlace) : List JordanBlock → ℕ
  | [] => 0
  | [B] => if blockHasDisconnectedFiber B then 1 else 0
  | B₁ :: B₂ :: rest =>
      let tail := blocksComponentExp v (B₂ :: rest)
      if blockHasDisconnectedFiber B₁ then
        if blockHasDisconnectedFiber B₂ &&
            decide (blockNormValuation v B₂ - blockNormValuation v B₁ <
              (v.regime.differentExponent : ℤ)) then
          tail
        else
          tail + 1
      else
        tail

@[scoped simp]
theorem blocksComponentExp_nil (v : LocalRamifiedPlace) : blocksComponentExp v [] = 0 := rfl

@[scoped simp]
theorem blocksComponentExp_singleton (v : LocalRamifiedPlace) (B : JordanBlock) :
    blocksComponentExp v [B] = if blockHasDisconnectedFiber B then 1 else 0 := rfl

/-- Component group exponent $b(L_v) \ge 0$ in $[G_{L_v}(k_v) : G_{L_v}^0(k_v)] = 2^{b(L_v)}$. -/
def componentExponent (S : RamifiedJordanSplitting) : ℕ :=
  blocksComponentExp S.place S.blocks

/-- Component group index $[G_{L_v}(k_v) : G_{L_v}^0(k_v)] = 2^{b(L_v)}$. -/
def componentGroupOrder (S : RamifiedJordanSplitting) : ℕ :=
  2 ^ componentExponent S

/-- Recursive Moy–Prasad / Gan–Yu–Cho congruence volume exponent. -/
def blocksMoyPrasadExp (v : LocalRamifiedPlace) : List JordanBlock → ℤ
  | [] => 0
  | B :: rest =>
      let tailRank : ℤ := ((rest.map JordanBlock.rank).sum : ℤ)
      B.scale * (B.rank : ℤ) * tailRank +
        (B.rank : ℤ) * blockNormValuation v B +
        ((B.rank * (B.rank - 1) / 2 : ℕ) : ℤ) * B.scale +
        blocksMoyPrasadExp v rest

@[scoped simp]
theorem blocksMoyPrasadExp_nil (v : LocalRamifiedPlace) : blocksMoyPrasadExp v [] = 0 := rfl

/-- Moy–Prasad smooth integral volume shift $E_{\mathrm{MP}}(L_v) \in \mathbb{Z}$. -/
def moyPrasadExponent (S : RamifiedJordanSplitting) : ℤ :=
  blocksMoyPrasadExp S.place S.blocks

/-- Reference functional-equation & covolume $q$-exponent
$E_{\mathrm{ref}}(L_v) = n \cdot v_{\mathfrak{p}_v}(\det L_v) +
\mathbf{1}_{2 \mid n} \frac{n}{2} d_v$. -/
def referenceExponent (S : RamifiedJordanSplitting) : ℤ :=
  (S.totalRank : ℤ) * S.halfDetValuation +
    if S.totalRank % 2 = 0 then
      ((S.totalRank / 2 : ℕ) : ℤ) * (S.place.regime.differentExponent : ℤ)
    else
      0

/-- Stabilized local automorphism density
$\beta_v(L_v) = 2^{b(L_v)} q^{E_{\mathrm{MP}}(L_v) - D_{\mathrm{red}}(L_v)}
|G_{L_v}^{\mathrm{red}}(k_v)| \in \mathbb{Q}$. -/
def localAutomorphismDensity (S : RamifiedJordanSplitting) : ℚ :=
  (componentGroupOrder S : ℚ) *
    (S.place.residueCard : ℚ) ^ (moyPrasadExponent S - (reductiveQuotientDim S : ℤ)) *
    (reductiveQuotientOrder S : ℚ)

/-- Local reference Euler density
$\lambda_v(L_v) = q^{E_{\mathrm{ref}}(L_v)} \prod_{j=1}^{\lfloor n/2 \rfloor}
(1 - q^{-2j}) \in \mathbb{Q}$. -/
def referenceDensity (S : RamifiedJordanSplitting) : ℚ :=
  (S.place.residueCard : ℚ) ^ referenceExponent S *
    eulerSymplecticProduct S.place.residueCard (S.totalRank / 2)

/-- Local ramified or dyadic mass index factor $e_v(L_v) = \lambda_v(L_v) / \beta_v(L_v)$
appearing in the definite Hermitian mass formula (Kirschmer 2016, Thm. 3.3.9). -/
def localIndexFactor (S : RamifiedJordanSplitting) : ℚ :=
  referenceDensity S / localAutomorphismDensity S

theorem blockReductiveOrder_pos {q : ℕ} (hq : 2 ≤ q) (B : JordanBlock) :
    0 < blockReductiveOrder q B := by
  unfold blockReductiveOrder
  cases B.fiberKind with
  | orthogonal ε =>
    split_ifs
    · exact oddSpecialOrthogonalOrder_pos hq (B.rank / 2)
    · exact evenSpecialOrthogonalOrder_pos hq (B.rank / 2) ε
  | symplecticConnected => exact symplecticOrder_pos hq (B.rank / 2)
  | dyadicOddNorm _ =>
    split_ifs
    · exact symplecticOrder_pos hq (B.rank / 2)
    · exact symplecticOrder_pos hq (B.rank / 2 - 1)

private theorem list_prod_pos : ∀ (xs : List ℕ), (∀ x ∈ xs, 0 < x) → 0 < xs.prod
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (list_prod_pos xs (fun y hy => h y (by simp [hy])))

theorem reductiveQuotientOrder_pos {S : RamifiedJordanSplitting}
    (hq : 2 ≤ S.place.residueCard) : 0 < reductiveQuotientOrder S :=
  list_prod_pos _ fun x hx => by
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact blockReductiveOrder_pos hq B

@[scoped simp]
theorem componentGroupOrder_pos (S : RamifiedJordanSplitting) : 0 < componentGroupOrder S := by
  unfold componentGroupOrder
  positivity

theorem localAutomorphismDensity_pos {S : RamifiedJordanSplitting}
    (hq : 2 ≤ S.place.residueCard) : 0 < localAutomorphismDensity S := by
  unfold localAutomorphismDensity
  refine mul_pos (mul_pos (by exact_mod_cast componentGroupOrder_pos S) ?_)
    (by exact_mod_cast reductiveQuotientOrder_pos hq)
  exact zpow_pos (by exact_mod_cast (by omega : 0 < S.place.residueCard)) _

theorem referenceDensity_pos {S : RamifiedJordanSplitting}
    (hq : 2 ≤ S.place.residueCard) : 0 < referenceDensity S :=
  mul_pos (zpow_pos (by exact_mod_cast (by omega : 0 < S.place.residueCard)) _)
    (eulerSymplecticProduct_pos hq (S.totalRank / 2))

/-- Strict positivity $e_v(L_v) > 0$ of the local mass index factor for all $q \ge 2$. -/
theorem localIndexFactor_pos {S : RamifiedJordanSplitting}
    (hq : 2 ≤ S.place.residueCard) : 0 < localIndexFactor S :=
  div_pos (referenceDensity_pos hq) (localAutomorphismDensity_pos hq)

theorem localIndexFactor_pos_of_isJordanSplitting {S : RamifiedJordanSplitting}
    (hS : IsJordanSplitting S) : 0 < localIndexFactor S :=
  localIndexFactor_pos hS.1.1

/-! ### 4. Tame Component Counting & Uniform $\pi_F$-Scaling Invariance -/

private theorem tame_even_scale_of_orthogonal {v : LocalRamifiedPlace} {B : JordanBlock}
    (htame : v.regime = .tameOdd) (hB : IsCompatibleBlock v B)
    (hdisc : blockHasDisconnectedFiber B = true) :
    B.scale % 2 = 0 ∧ blockNormValuation v B = B.scale / 2 := by
  rcases hB with ⟨_, hkind⟩
  cases hk : B.fiberKind with
  | orthogonal _ =>
    rw [hk] at hkind
    have hodd := hkind.1
    rw [htame, differentExponent_tameOdd] at hodd
    simp only [blockNormValuation, hk, htame, differentExponent_tameOdd]
    omega
  | symplecticConnected => simp [blockHasDisconnectedFiber, hk] at hdisc
  | dyadicOddNorm _ =>
    rw [hk] at hkind
    exact False.elim (hkind.1 htame)

private theorem blocksComponentExp_eq_count_aux {v : LocalRamifiedPlace}
    (htame : v.regime = .tameOdd) :
    ∀ (bs : List JordanBlock), List.IsChain (· < ·) (bs.map JordanBlock.scale) →
      (∀ B ∈ bs, IsCompatibleBlock v B) →
      blocksComponentExp v bs = bs.countP blockHasDisconnectedFiber
  | [], _, _ => rfl
  | [_], _, _ => by simp [List.countP_cons, List.countP_nil]
  | B₁ :: B₂ :: rest, hchain, hcompat => by
    simp only [List.map_cons, List.isChain_cons_cons] at hchain
    have ih := blocksComponentExp_eq_count_aux htame (B₂ :: rest) hchain.2
      fun B hB => hcompat B (by simp [hB])
    unfold blocksComponentExp
    rw [ih]
    cases hd₁ : blockHasDisconnectedFiber B₁ with
    | false => simp [hd₁]
    | true =>
      cases hd₂ : blockHasDisconnectedFiber B₂ with
      | false => simp [hd₁, hd₂]
      | true =>
        have hB₁ := tame_even_scale_of_orthogonal htame (hcompat B₁ (by simp)) hd₁
        have hB₂ := tame_even_scale_of_orthogonal htame (hcompat B₂ (by simp)) hd₂
        have hlt : B₁.scale < B₂.scale := hchain.1
        have hnotlt : ¬ (blockNormValuation v B₂ - blockNormValuation v B₁ <
            (v.regime.differentExponent : ℤ)) := by
          rw [hB₁.2, hB₂.2, htame, differentExponent_tameOdd]
          omega
        simp [hd₁, hd₂, hnotlt]

/-- **Gan–Yu Theorem 10.20 (Tame Component Exponent)**:
At every tame odd ramified place ($v \nmid 2$, $d_v = 1$), adjacent Jordan blocks never couple
across the norm conductor, so $b(L_v)$ equals the exact number of orthogonal blocks. -/
theorem componentExponent_eq_count_of_tameOdd {S : RamifiedJordanSplitting}
    (hS : IsJordanSplitting S) (htame : S.place.regime = .tameOdd) :
    componentExponent S = S.blocks.countP blockHasDisconnectedFiber :=
  blocksComponentExp_eq_count_aux htame S.blocks hS.2.2.1 hS.2.2.2

/-- Shifts a modular Jordan block by $\pi_F^c$ ($s_i \mapsto s_i + 2c$, $u_i \mapsto u_i + c$). -/
def shiftBlock (c : ℤ) (B : JordanBlock) : JordanBlock :=
  { scale := B.scale + 2 * c
    rank := B.rank
    fiberKind := match B.fiberKind with
      | .orthogonal ε => .orthogonal ε
      | .symplecticConnected => .symplecticConnected
      | .dyadicOddNorm u => .dyadicOddNorm (u + c) }

/-- Shifts every block of a local Jordan splitting by $\pi_F^c$. -/
def shiftSplitting (c : ℤ) (S : RamifiedJordanSplitting) : RamifiedJordanSplitting :=
  { place := S.place, blocks := S.blocks.map (shiftBlock c) }

theorem blockNormValuation_shiftBlock (v : LocalRamifiedPlace) (c : ℤ) :
    ∀ (B : JordanBlock), blockNormValuation v (shiftBlock c B) = blockNormValuation v B + c
  | ⟨_, _, .orthogonal _⟩ => by
    dsimp only [shiftBlock, blockNormValuation]
    omega
  | ⟨_, _, .symplecticConnected⟩ => by
    dsimp only [shiftBlock, blockNormValuation]
    omega
  | ⟨_, _, .dyadicOddNorm _⟩ => rfl

theorem blockReductiveOrder_shiftBlock (q : ℕ) (c : ℤ) :
    ∀ (B : JordanBlock), blockReductiveOrder q (shiftBlock c B) = blockReductiveOrder q B
  | ⟨_, _, .orthogonal _⟩ | ⟨_, _, .symplecticConnected⟩ | ⟨_, _, .dyadicOddNorm _⟩ => rfl

theorem blockReductiveDim_shiftBlock (c : ℤ) :
    ∀ (B : JordanBlock), blockReductiveDim (shiftBlock c B) = blockReductiveDim B
  | ⟨_, _, .orthogonal _⟩ | ⟨_, _, .symplecticConnected⟩ | ⟨_, _, .dyadicOddNorm _⟩ => rfl

theorem blockHasDisconnectedFiber_shiftBlock (c : ℤ) :
    ∀ (B : JordanBlock), blockHasDisconnectedFiber (shiftBlock c B) = blockHasDisconnectedFiber B
  | ⟨_, _, .orthogonal _⟩ | ⟨_, _, .symplecticConnected⟩ | ⟨_, _, .dyadicOddNorm _⟩ => rfl

@[scoped simp]
theorem totalRank_shiftSplitting (c : ℤ) (S : RamifiedJordanSplitting) :
    (shiftSplitting c S).totalRank = S.totalRank := by
  unfold shiftSplitting RamifiedJordanSplitting.totalRank
  rw [List.map_map]
  rfl

@[scoped simp]
theorem reductiveQuotientOrder_shiftSplitting (c : ℤ) (S : RamifiedJordanSplitting) :
    reductiveQuotientOrder (shiftSplitting c S) = reductiveQuotientOrder S := by
  unfold shiftSplitting reductiveQuotientOrder
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun B _ =>
    blockReductiveOrder_shiftBlock S.place.residueCard c B)

@[scoped simp]
theorem reductiveQuotientDim_shiftSplitting (c : ℤ) (S : RamifiedJordanSplitting) :
    reductiveQuotientDim (shiftSplitting c S) = reductiveQuotientDim S := by
  unfold shiftSplitting reductiveQuotientDim
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun B _ => blockReductiveDim_shiftBlock c B)

private theorem blocksComponentExp_map_shiftBlock (v : LocalRamifiedPlace) (c : ℤ) :
    ∀ (bs : List JordanBlock),
      blocksComponentExp v (bs.map (shiftBlock c)) = blocksComponentExp v bs
  | [] => rfl
  | [_] => by simp [blockHasDisconnectedFiber_shiftBlock]
  | B₁ :: B₂ :: rest => by
    have ih := blocksComponentExp_map_shiftBlock v c (B₂ :: rest)
    simp only [List.map_cons] at ih
    simp only [List.map_cons, blocksComponentExp, ih, blockHasDisconnectedFiber_shiftBlock,
      blockNormValuation_shiftBlock, add_sub_add_right_eq_sub]

@[scoped simp]
theorem componentGroupOrder_shiftSplitting (c : ℤ) (S : RamifiedJordanSplitting) :
    componentGroupOrder (shiftSplitting c S) = componentGroupOrder S :=
  congrArg (2 ^ ·) (blocksComponentExp_map_shiftBlock S.place c S.blocks)

private theorem two_mul_choose_two_int (n : ℕ) :
    2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | m
    · simp
    · have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hmul : 2 * (m + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
      rw [hsub, hmul, Nat.mul_div_right _ (by omega)]
      push_cast
      ring
  · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hmul : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [hsub, hmul, Nat.mul_div_right _ (by omega)]
    push_cast
    ring

private theorem blocksMoyPrasadExp_map_shiftBlock (v : LocalRamifiedPlace) (c : ℤ) :
    ∀ (bs : List JordanBlock),
      blocksMoyPrasadExp v (bs.map (shiftBlock c)) =
        blocksMoyPrasadExp v bs + c * (((bs.map JordanBlock.rank).sum : ℤ) ^ 2)
  | [] => by simp
  | B :: rest => by
    have ih := blocksMoyPrasadExp_map_shiftBlock v c rest
    have hrk : (shiftBlock c B).rank = B.rank := rfl
    have hsc : (shiftBlock c B).scale = B.scale + 2 * c := rfl
    have hmap_rank : (rest.map (shiftBlock c)).map JordanBlock.rank =
        rest.map JordanBlock.rank := by simp [Function.comp_def, shiftBlock]
    simp only [List.map_cons, List.sum_cons, blocksMoyPrasadExp, hsc, hrk,
      blockNormValuation_shiftBlock, hmap_rank, ih, Nat.cast_add]
    have hchoose := two_mul_choose_two_int B.rank
    linear_combination c * hchoose

private theorem detValuation_map_shiftBlock (c : ℤ) :
    ∀ (bs : List JordanBlock),
      ((bs.map (shiftBlock c)).map (fun B => B.scale * (B.rank : ℤ))).sum =
        (bs.map (fun B => B.scale * (B.rank : ℤ))).sum +
          (c * ((bs.map JordanBlock.rank).sum : ℤ)) * 2
  | [] => by simp
  | B :: rest => by
    have hrk : (shiftBlock c B).rank = B.rank := rfl
    have hsc : (shiftBlock c B).scale = B.scale + 2 * c := rfl
    simp only [List.map_cons, List.sum_cons, hsc, hrk, detValuation_map_shiftBlock c rest]
    push_cast
    ring

/-- Uniform $\pi_F^c$-scaling invariance of $e_v(L_v)$ across arbitrary multi-block splittings. -/
theorem localIndexFactor_shiftSplitting {S : RamifiedJordanSplitting}
    (hq : 2 ≤ S.place.residueCard) (c : ℤ) :
    localIndexFactor (shiftSplitting c S) = localIndexFactor S := by
  have hq0 : (S.place.residueCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : S.place.residueCard ≠ 0)
  have hmp : moyPrasadExponent (shiftSplitting c S) =
      moyPrasadExponent S + c * ((S.totalRank : ℤ) ^ 2) :=
    blocksMoyPrasadExp_map_shiftBlock S.place c S.blocks
  have hdet : (shiftSplitting c S).halfDetValuation =
      S.halfDetValuation + c * (S.totalRank : ℤ) := by
    unfold RamifiedJordanSplitting.halfDetValuation RamifiedJordanSplitting.detValuation
    unfold shiftSplitting RamifiedJordanSplitting.totalRank
    dsimp only
    rw [detValuation_map_shiftBlock c S.blocks]
    exact Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)
  have hp : (shiftSplitting c S).place = S.place := rfl
  have href : referenceExponent (shiftSplitting c S) =
      referenceExponent S + c * ((S.totalRank : ℤ) ^ 2) := by
    unfold referenceExponent
    rw [totalRank_shiftSplitting, hdet, hp]
    ring
  unfold localIndexFactor referenceDensity localAutomorphismDensity
  rw [hp, totalRank_shiftSplitting, componentGroupOrder_shiftSplitting,
    reductiveQuotientOrder_shiftSplitting, reductiveQuotientDim_shiftSplitting, hmp, href]
  have hexp : moyPrasadExponent S + c * (S.totalRank : ℤ) ^ 2 - (reductiveQuotientDim S : ℤ) =
      (moyPrasadExponent S - (reductiveQuotientDim S : ℤ)) + c * (S.totalRank : ℤ) ^ 2 := by ring
  rw [zpow_add₀ hq0, hexp, zpow_add₀ hq0]
  have hzne : (S.place.residueCard : ℚ) ^ (c * (S.totalRank : ℤ) ^ 2) ≠ 0 :=
    zpow_ne_zero _ hq0
  have hdne : (componentGroupOrder S : ℚ) *
      (S.place.residueCard : ℚ) ^ (moyPrasadExponent S - (reductiveQuotientDim S : ℤ)) *
      (reductiveQuotientOrder S : ℚ) ≠ 0 :=
    ne_of_gt (localAutomorphismDensity_pos hq)
  field_simp [hzne, hdne]

/-! ### 5. Unimodular Gan–Yu & Kirschmer Theorem 3.3.9 Closed Evaluations -/

/-- Master reduction for any scale-$0$ single-block unimodular splitting $\langle v, [B] \rangle$.
-/
private theorem localIndexFactor_unimodular_single {v : LocalRamifiedPlace}
    (hq : 2 ≤ v.residueCard) (B : JordanBlock) (hs0 : B.scale = 0) :
    localIndexFactor { place := v, blocks := [B] } =
      (symplecticOrder v.residueCard (B.rank / 2) : ℚ) /
        ((componentGroupOrder { place := v, blocks := [B] } : ℚ) *
          (blockReductiveOrder v.residueCard B : ℚ)) *
        (v.residueCard : ℚ) ^
          ((if B.rank % 2 = 0 then
              ((B.rank / 2 : ℕ) : ℤ) * (v.regime.differentExponent : ℤ)
            else 0) -
            (((B.rank / 2) * (2 * (B.rank / 2) + 1) : ℕ) : ℤ) -
            ((B.rank : ℤ) * blockNormValuation v B - (blockReductiveDim B : ℤ))) := by
  have hq0 : (v.residueCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : v.residueCard ≠ 0)
  have htr : ({ place := v, blocks := [B] } : RamifiedJordanSplitting).totalRank = B.rank := by
    simp [RamifiedJordanSplitting.totalRank]
  have hred : reductiveQuotientOrder { place := v, blocks := [B] } =
      blockReductiveOrder v.residueCard B := by simp [reductiveQuotientOrder]
  have hdim : reductiveQuotientDim { place := v, blocks := [B] } = blockReductiveDim B := by
    simp [reductiveQuotientDim]
  have hmp : moyPrasadExponent { place := v, blocks := [B] } =
      (B.rank : ℤ) * blockNormValuation v B := by
    simp [moyPrasadExponent, blocksMoyPrasadExp, hs0]
  have href : referenceExponent { place := v, blocks := [B] } =
      if B.rank % 2 = 0 then
        ((B.rank / 2 : ℕ) : ℤ) * (v.regime.differentExponent : ℤ)
      else 0 := by
    unfold referenceExponent
    rw [htr]
    have hd0 : ({ place := v, blocks := [B] } : RamifiedJordanSplitting).halfDetValuation = 0 := by
      simp [RamifiedJordanSplitting.halfDetValuation, RamifiedJordanSplitting.detValuation, hs0]
    rw [hd0, mul_zero, zero_add]
  unfold localIndexFactor referenceDensity localAutomorphismDensity
  dsimp only
  rw [htr, href, hmp, hdim, hred, eulerSymplecticProduct_eq_symplecticOrder_div hq (B.rank / 2)]
  rw [← zpow_natCast (v.residueCard : ℚ) ((B.rank / 2) * (2 * (B.rank / 2) + 1))]
  have hbo_ne : (blockReductiveOrder v.residueCard B : ℚ) ≠ 0 :=
    by exact_mod_cast ne_of_gt (blockReductiveOrder_pos hq B)
  have hc_ne : (componentGroupOrder { place := v, blocks := [B] } : ℚ) ≠ 0 :=
    by exact_mod_cast ne_of_gt (componentGroupOrder_pos _)
  simp only [zpow_sub₀ hq0]
  have hz_e : (v.residueCard : ℚ) ^ (((B.rank / 2) * (2 * (B.rank / 2) + 1) : ℕ) : ℤ) ≠ 0 :=
    zpow_ne_zero _ hq0
  have hz_u : (v.residueCard : ℚ) ^ ((B.rank : ℤ) * blockNormValuation v B) ≠ 0 :=
    zpow_ne_zero _ hq0
  have hz_d : (v.residueCard : ℚ) ^ (blockReductiveDim B : ℤ) ≠ 0 := zpow_ne_zero _ hq0
  field_simp [hbo_ne, hc_ne, hz_e, hz_u, hz_d]

/-- Canonical unimodular odd-rank ($n = 2m + 1$) local Jordan splitting at any ramified place $v$.
-/
def unimodularOddRankSplitting (v : LocalRamifiedPlace) (m : ℕ) : RamifiedJordanSplitting :=
  { place := v
    blocks :=
      [ { scale := 0, rank := 2 * m + 1
          fiberKind := if v.regime = .tameOdd then .orthogonal .plus else .dyadicOddNorm 0 } ] }

theorem isJordanSplitting_unimodularOddRankSplitting {v : LocalRamifiedPlace}
    (hv : IsRamifiedPlace v) (m : ℕ) :
    IsJordanSplitting (unimodularOddRankSplitting v m) := by
  refine ⟨hv, by simp [unimodularOddRankSplitting], by simp [unimodularOddRankSplitting], ?_⟩
  intro B hB
  simp only [unimodularOddRankSplitting, List.mem_singleton] at hB
  subst hB
  have hp : (unimodularOddRankSplitting v m).place = v := rfl
  rw [hp]
  unfold IsCompatibleBlock
  dsimp only
  refine ⟨by omega, ?_⟩
  by_cases ht : v.regime = .tameOdd
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    have hd : 2 ≤ v.regime.differentExponent := two_le_differentExponent_of_ne_tameOdd hv ht
    exact ⟨ht, by omega, by omega, fun _ => rfl⟩

@[scoped simp]
theorem totalRank_unimodularOddRankSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    (unimodularOddRankSplitting v m).totalRank = 2 * m + 1 := by
  simp [unimodularOddRankSplitting, RamifiedJordanSplitting.totalRank]

theorem reductiveQuotientOrder_unimodularOddRankSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    reductiveQuotientOrder (unimodularOddRankSplitting v m) =
      symplecticOrder v.residueCard m := by
  unfold unimodularOddRankSplitting reductiveQuotientOrder blockReductiveOrder
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  split_ifs
  · simp [hmod, hdiv, oddSpecialOrthogonalOrder]
  · simp [hmod, hdiv]

theorem componentGroupOrder_unimodularOddRankSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    componentGroupOrder (unimodularOddRankSplitting v m) = 2 := by
  unfold unimodularOddRankSplitting componentGroupOrder componentExponent
  by_cases ht : v.regime = .tameOdd
  all_goals simp [ht, blockHasDisconnectedFiber]

/-- **Gan–Yu Theorem 10.20 & Kirschmer Theorem 3.3.9 (Odd-Rank Unimodular Case)**:
At every ramified place $v$ with $q \ge 2$ and every $m \ge 0$, $e_v(I_{2m+1}) = 1 / 2$. -/
theorem localIndexFactor_unimodularOddRankSplitting {v : LocalRamifiedPlace}
    (hv : IsRamifiedPlace v) (m : ℕ) :
    localIndexFactor (unimodularOddRankSplitting v m) = 1 / 2 := by
  have hq : 2 ≤ v.residueCard := hv.1
  have hcomp := componentGroupOrder_unimodularOddRankSplitting v m
  unfold unimodularOddRankSplitting at hcomp ⊢
  rw [localIndexFactor_unimodular_single hq _ rfl, hcomp]
  have hmod1 : (2 * m + 1) % 2 = 1 := by omega
  have hmod0 : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hbo : blockReductiveOrder v.residueCard
      { scale := 0, rank := 2 * m + 1,
        fiberKind := if v.regime = .tameOdd then .orthogonal .plus else .dyadicOddNorm 0 } =
      symplecticOrder v.residueCard m := by
    by_cases ht : v.regime = .tameOdd
    · simp [blockReductiveOrder, ht, hmod1, hdiv, oddSpecialOrthogonalOrder]
    · simp [blockReductiveOrder, ht, hmod1, hdiv]
  have hu0 : blockNormValuation v
      { scale := 0, rank := 2 * m + 1,
        fiberKind := if v.regime = .tameOdd then .orthogonal .plus else .dyadicOddNorm 0 } = 0 := by
    by_cases ht : v.regime = .tameOdd
    all_goals simp [blockNormValuation, ht]
  have hdim : blockReductiveDim
      { scale := 0, rank := 2 * m + 1,
        fiberKind := if v.regime = .tameOdd then .orthogonal .plus else .dyadicOddNorm 0 } =
      m * (2 * m + 1) := by
    have h1 : (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) := by ring
    have h2 : (2 * m) * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
    by_cases ht : v.regime = .tameOdd
    · simp only [blockReductiveDim, ht, ↓reduceIte, Nat.add_sub_cancel]
      rw [h1, Nat.mul_div_right _ (by omega)]
    · simp only [blockReductiveDim, ht, ↓reduceIte, hmod1, Nat.add_sub_cancel]
      rw [h2, Nat.mul_div_right _ (by omega)]
  rw [hbo, hu0, hdim]
  simp only [hmod0, ↓reduceIte, hdiv, mul_zero, zero_sub, sub_neg_eq_add]
  have hexp0 : -((m * (2 * m + 1) : ℕ) : ℤ) + ((m * (2 * m + 1) : ℕ) : ℤ) = 0 := by ring
  rw [hexp0, zpow_zero, mul_one]
  have hs_ne : (symplecticOrder v.residueCard m : ℚ) ≠ 0 :=
    by exact_mod_cast ne_of_gt (symplecticOrder_pos hq m)
  field_simp [hs_ne]
  norm_num

/-- Trace-minimal orthogonal unimodular even-rank ($n = 2m$) splitting at a place $v$ with odd
different exponent $d_v = 2 k_0 + 1$. -/
def unimodularOrthogonalEvenSplitting (v : LocalRamifiedPlace) (m : ℕ) (ε : OrthogonalSign) :
    RamifiedJordanSplitting :=
  { place := v, blocks := [ { scale := 0, rank := 2 * m, fiberKind := .orthogonal ε } ] }

theorem reductiveQuotientOrder_unimodularOrthogonalEvenSplitting (v : LocalRamifiedPlace)
    (m : ℕ) (ε : OrthogonalSign) :
    reductiveQuotientOrder (unimodularOrthogonalEvenSplitting v m ε) =
      evenSpecialOrthogonalOrder v.residueCard m ε := by
  unfold unimodularOrthogonalEvenSplitting reductiveQuotientOrder blockReductiveOrder
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hmod, hdiv]

theorem componentGroupOrder_unimodularOrthogonalEvenSplitting (v : LocalRamifiedPlace)
    (m : ℕ) (ε : OrthogonalSign) :
    componentGroupOrder (unimodularOrthogonalEvenSplitting v m ε) = 2 := rfl

/-- **Gan–Yu Theorem 10.20 & Kirschmer Theorem 3.3.9 (Even-Rank Orthogonal Trace-Minimal Case)**:
At any ramified place $v$ with odd different exponent $d_v = 2 k_0 + 1$ and $m \ge 1$, a
trace-minimal unimodular lattice of rank $2m$ and sign $\varepsilon$ has
$e_v(L_v) = (q^m + \varepsilon) / 2$. -/
theorem localIndexFactor_unimodularOrthogonalEvenSplitting {v : LocalRamifiedPlace}
    (hq : 2 ≤ v.residueCard) {m k₀ : ℕ} (hm : 1 ≤ m)
    (hd : v.regime.differentExponent = 2 * k₀ + 1) (ε : OrthogonalSign) :
    localIndexFactor (unimodularOrthogonalEvenSplitting v m ε) =
      ((v.residueCard : ℚ) ^ m + (ε.signInt : ℚ)) / 2 := by
  have hq0 : (v.residueCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : v.residueCard ≠ 0)
  have hcomp := componentGroupOrder_unimodularOrthogonalEvenSplitting v m ε
  unfold unimodularOrthogonalEvenSplitting at hcomp ⊢
  rw [localIndexFactor_unimodular_single hq _ rfl]
  have hmod0 : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  have hbo : blockReductiveOrder v.residueCard
      { scale := 0, rank := 2 * m, fiberKind := .orthogonal ε } =
      evenSpecialOrthogonalOrder v.residueCard m ε := by simp [blockReductiveOrder, hdiv]
  have hu : blockNormValuation v { scale := 0, rank := 2 * m, fiberKind := .orthogonal ε } =
      (k₀ : ℤ) := by
    simp only [blockNormValuation, zero_add, hd]
    omega
  have hdim : blockReductiveDim { scale := 0, rank := 2 * m, fiberKind := .orthogonal ε } =
      m * (2 * m - 1) := by
    have hmul : (2 * m) * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    dsimp only [blockReductiveDim]
    rw [hmul, Nat.mul_div_right _ (by omega)]
  rw [hcomp, hbo, hu, hdim]
  simp only [hdiv, hmod0, ↓reduceIte, hd]
  rw [symplecticOrder_eq_mul_evenSpecialOrthogonalOrder hq hm ε]
  push_cast [evenCofactor_coe_rat hq ε]
  have hexp : (m : ℤ) * (2 * (k₀ : ℤ) + 1) - (m : ℤ) * (2 * (m : ℤ) + 1) -
      (2 * (m : ℤ) * (k₀ : ℤ) - (m : ℤ) * ((2 * m - 1 : ℕ) : ℤ)) = -(m : ℤ) := by
    have hsub_m : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
    rw [hsub_m]
    ring
  rw [hexp, zpow_neg, zpow_natCast]
  have hso_ne : (evenSpecialOrthogonalOrder v.residueCard m ε : ℚ) ≠ 0 :=
    by exact_mod_cast ne_of_gt (evenSpecialOrthogonalOrder_pos hq m ε)
  have hpm_ne : (v.residueCard : ℚ) ^ m ≠ 0 := pow_ne_zero _ hq0
  field_simp [hso_ne, hpm_ne]

/-- Trace-minimal connected symplectic unimodular even-rank ($n = 2m$) splitting at a wild dyadic
ramified-unit place $v$ ($d_v = 2 k_0$). -/
def unimodularSymplecticEvenSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    RamifiedJordanSplitting :=
  { place := v, blocks := [ { scale := 0, rank := 2 * m, fiberKind := .symplecticConnected } ] }

theorem componentGroupOrder_unimodularSymplecticEvenSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    componentGroupOrder (unimodularSymplecticEvenSplitting v m) = 1 := rfl

/-- **Cho (2015) & Kirschmer Theorem 3.3.9 (Even-Rank Connected Symplectic Trace-Minimal Case)**:
At any wild dyadic ramified-unit place $v$ ($d_v = 2 k_0$, $q \ge 2$) and $m \ge 0$, a
trace-minimal unimodular lattice of rank $2m$ has $e_v(L_v) = 1$. -/
theorem localIndexFactor_unimodularSymplecticEvenSplitting {v : LocalRamifiedPlace}
    (hq : 2 ≤ v.residueCard) {m k₀ : ℕ} (hd : v.regime.differentExponent = 2 * k₀) :
    localIndexFactor (unimodularSymplecticEvenSplitting v m) = 1 := by
  have hcomp := componentGroupOrder_unimodularSymplecticEvenSplitting v m
  unfold unimodularSymplecticEvenSplitting at hcomp ⊢
  rw [localIndexFactor_unimodular_single hq _ rfl]
  have hmod0 : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  have hbo : blockReductiveOrder v.residueCard
      { scale := 0, rank := 2 * m, fiberKind := .symplecticConnected } =
      symplecticOrder v.residueCard m := by simp [blockReductiveOrder, hdiv]
  have hu : blockNormValuation v
      { scale := 0, rank := 2 * m, fiberKind := .symplecticConnected } = (k₀ : ℤ) := by
    simp only [blockNormValuation, zero_add, hd]
    omega
  have hdim : blockReductiveDim
      { scale := 0, rank := 2 * m, fiberKind := .symplecticConnected } = m * (2 * m + 1) := by
    have hmul : (2 * m) * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
    dsimp only [blockReductiveDim]
    rw [hmul, Nat.mul_div_right _ (by omega)]
  rw [hcomp, hbo, hu, hdim]
  simp only [hdiv, hmod0, ↓reduceIte, hd, Nat.cast_one, one_mul]
  have hexp : (m : ℤ) * ((2 * k₀ : ℕ) : ℤ) - ((m * (2 * m + 1) : ℕ) : ℤ) -
      (((2 * m : ℕ) : ℤ) * (k₀ : ℤ) - ((m * (2 * m + 1) : ℕ) : ℤ)) = 0 := by
    push_cast
    ring
  rw [hexp, zpow_zero, mul_one]
  exact div_self (by exact_mod_cast ne_of_gt (symplecticOrder_pos hq m))

/-- Odd-norm unimodular even-rank ($n = 2m$) splitting $I_{2m}$ at a wild dyadic place $v$. -/
def unimodularDyadicOddEvenSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    RamifiedJordanSplitting :=
  { place := v, blocks := [ { scale := 0, rank := 2 * m, fiberKind := .dyadicOddNorm 0 } ] }

theorem reductiveQuotientOrder_unimodularDyadicOddEvenSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    reductiveQuotientOrder (unimodularDyadicOddEvenSplitting v m) =
      symplecticOrder v.residueCard (m - 1) := by
  unfold unimodularDyadicOddEvenSplitting reductiveQuotientOrder blockReductiveOrder
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hmod, hdiv]

theorem componentGroupOrder_unimodularDyadicOddEvenSplitting (v : LocalRamifiedPlace) (m : ℕ) :
    componentGroupOrder (unimodularDyadicOddEvenSplitting v m) = 2 := rfl

/-- **Cho (2015) & Kirschmer Theorem 3.3.9 (Even-Rank Wild Dyadic Odd-Norm Case)**:
At any wild dyadic ramified place $v$ ($q \ge 2$, $d_v \ge 2$) and $m \ge 1$, the odd-norm
unimodular lattice $I_{2m}$ has reductive subquotient $\mathrm{Sp}_{2m-2}(\mathbb{F}_q)$,
component index $2$, and $e_v(I_{2m}) = q^{m(d_v - 2)} (q^{2m} - 1) / 2$. -/
theorem localIndexFactor_unimodularDyadicOddEvenSplitting {v : LocalRamifiedPlace}
    (hq : 2 ≤ v.residueCard) {m : ℕ} (hm : 1 ≤ m)
    (hd : 2 ≤ v.regime.differentExponent) :
    localIndexFactor (unimodularDyadicOddEvenSplitting v m) =
      (v.residueCard : ℚ) ^ (m * (v.regime.differentExponent - 2)) *
        ((v.residueCard : ℚ) ^ (2 * m) - 1) / 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hq0 : (v.residueCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : v.residueCard ≠ 0)
  have hcomp := componentGroupOrder_unimodularDyadicOddEvenSplitting v (k + 1)
  unfold unimodularDyadicOddEvenSplitting at hcomp ⊢
  rw [localIndexFactor_unimodular_single hq _ rfl]
  have hmod0 : (2 * (k + 1)) % 2 = 0 := by omega
  have hmod1 : ¬ ((2 * (k + 1)) % 2 = 1) := by omega
  have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
  have hbo : blockReductiveOrder v.residueCard
      { scale := 0, rank := 2 * (k + 1), fiberKind := .dyadicOddNorm 0 } =
      symplecticOrder v.residueCard k := by simp [blockReductiveOrder, hdiv]
  have hu : blockNormValuation v
      { scale := 0, rank := 2 * (k + 1), fiberKind := .dyadicOddNorm 0 } = 0 := rfl
  have hdim : blockReductiveDim
      { scale := 0, rank := 2 * (k + 1), fiberKind := .dyadicOddNorm 0 } =
      k * (2 * k + 1) := by
    have hsub1 : 2 * (k + 1) - 2 = 2 * k := by omega
    have hsub2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hmul : (2 * k) * (2 * k + 1) = 2 * (k * (2 * k + 1)) := by ring
    simp only [blockReductiveDim, hmod1, ↓reduceIte, hsub1, hsub2]
    rw [hmul, Nat.mul_div_right _ (by omega)]
  rw [hcomp, hbo, hu, hdim]
  simp only [hdiv, hmod0, ↓reduceIte, mul_zero, zero_sub, sub_neg_eq_add]
  rw [symplecticOrder_succ v.residueCard k]
  have h1le : 1 ≤ v.residueCard ^ (2 * (k + 1)) :=
    Nat.one_le_pow (2 * (k + 1)) v.residueCard (by omega)
  push_cast [Nat.cast_sub h1le]
  have hexp : ((k : ℤ) + 1) * (v.regime.differentExponent : ℤ) -
      ((k : ℤ) + 1) * (2 * ((k : ℤ) + 1) + 1) + (k : ℤ) * (2 * (k : ℤ) + 1) =
      (((k + 1) * (v.regime.differentExponent - 2) : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) := by
    have hd_sub : ((v.regime.differentExponent - 2 : ℕ) : ℤ) =
        (v.regime.differentExponent : ℤ) - 2 := by omega
    push_cast
    rw [hd_sub]
    ring
  rw [hexp, zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  have hs_ne : (symplecticOrder v.residueCard k : ℚ) ≠ 0 :=
    by exact_mod_cast ne_of_gt (symplecticOrder_pos hq k)
  have hp_ne : (v.residueCard : ℚ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hq0
  field_simp [hs_ne, hp_ne]

/-! ### 6. Two-Block Jordan Splittings & Wild Dyadic Norm-Conductor Drop -/

/-- Rank-2 diagonal Jordan splitting $\langle 1 \rangle \perp \langle \pi_F^c \rangle$ ($c \ge 1$)
with block scales $s_1 = 0 < s_2 = 2c$ and block ranks $n_1 = n_2 = 1$. -/
def twoBlockDiagSplitting (v : LocalRamifiedPlace) (c : ℕ) : RamifiedJordanSplitting :=
  { place := v
    blocks :=
      [ { scale := 0, rank := 1,
          fiberKind := if v.regime = .tameOdd then .orthogonal .plus else .dyadicOddNorm 0 }
      , { scale := 2 * (c : ℤ), rank := 1,
          fiberKind :=
            if v.regime = .tameOdd then .orthogonal .plus else .dyadicOddNorm (c : ℤ) } ] }

theorem isJordanSplitting_twoBlockDiagSplitting {v : LocalRamifiedPlace}
    (hv : IsRamifiedPlace v) {c : ℕ} (hc : 1 ≤ c) :
    IsJordanSplitting (twoBlockDiagSplitting v c) := by
  refine ⟨hv, by simp [twoBlockDiagSplitting], ?_, ?_⟩
  · simp only [twoBlockDiagSplitting, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    omega
  · intro B hB
    simp only [twoBlockDiagSplitting, List.mem_cons, List.not_mem_nil, or_false] at hB
    have hp : (twoBlockDiagSplitting v c).place = v := rfl
    rw [hp]
    rcases hB with rfl | rfl
    all_goals
      unfold IsCompatibleBlock
      dsimp only
      by_cases ht : v.regime = .tameOdd
      · simp [ht]
      · have hd2 := two_le_differentExponent_of_ne_tameOdd hv ht
        simp only [ht, ↓reduceIte]
        exact ⟨le_rfl, ht, by omega, by omega, fun _ => by simp⟩

/-- **Cho (2015) Wild Dyadic Norm-Conductor Component-Drop Theorem**:
On $\langle 1 \rangle \perp \langle \pi_F^c \rangle$, the component group index is $2$ when
$c < d_v$ and $4$ when $c \ge d_v$. -/
theorem componentGroupOrder_twoBlockDiagSplitting {v : LocalRamifiedPlace} (c : ℕ) :
    componentGroupOrder (twoBlockDiagSplitting v c) =
      if c < v.regime.differentExponent then 2 else 4 := by
  unfold twoBlockDiagSplitting componentGroupOrder componentExponent blocksComponentExp
  by_cases ht : v.regime = .tameOdd
  · simp only [ht, ↓reduceIte, differentExponent_tameOdd, Nat.cast_one, blockHasDisconnectedFiber,
      blockNormValuation, zero_add, blocksComponentExp_singleton]
    have hdiv : (2 * (c : ℤ) + 1) / 2 = (c : ℤ) := by omega
    have hdiv0 : (1 : ℤ) / 2 = 0 := by omega
    rw [hdiv, hdiv0]
    by_cases hc0 : c = 0
    · subst hc0
      norm_num
    · have hnot2 : ¬ (c < 1) := by omega
      simp [hc0, hnot2]
  · simp only [ht, ↓reduceIte, blockHasDisconnectedFiber, blockNormValuation, sub_zero,
      blocksComponentExp_singleton]
    by_cases hlt : c < v.regime.differentExponent
    · have hltz : (c : ℤ) < (v.regime.differentExponent : ℤ) := by exact_mod_cast hlt
      simp [hlt, hltz]
    · have hnotz : ¬ ((c : ℤ) < (v.regime.differentExponent : ℤ)) := by omega
      simp [hlt, hnotz]

theorem localIndexFactor_twoBlockDiagSplitting {v : LocalRamifiedPlace}
    (hvalid : IsRamifiedPlace v) {c : ℕ} (hc : 1 ≤ c) :
    localIndexFactor (twoBlockDiagSplitting v c) =
      (v.residueCard : ℚ) ^ (c + v.regime.differentExponent - 2) *
        ((v.residueCard : ℚ) ^ 2 - 1) /
        (if c < v.regime.differentExponent then (2 : ℚ) else 4) := by
  have hq : 2 ≤ v.residueCard := hvalid.1
  have hq0 : (v.residueCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : v.residueCard ≠ 0)
  have hd_pos : 1 ≤ v.regime.differentExponent := differentExponent_pos_of_isRamifiedPlace hvalid
  have hred : reductiveQuotientOrder (twoBlockDiagSplitting v c) = 1 := by
    by_cases ht : v.regime = .tameOdd
    · simp [twoBlockDiagSplitting, reductiveQuotientOrder, blockReductiveOrder, ht,
        oddSpecialOrthogonalOrder, symplecticOrder]
    · simp [twoBlockDiagSplitting, reductiveQuotientOrder, blockReductiveOrder, ht, symplecticOrder]
  have hdim : reductiveQuotientDim (twoBlockDiagSplitting v c) = 0 := by
    by_cases ht : v.regime = .tameOdd
    all_goals simp [twoBlockDiagSplitting, reductiveQuotientDim, blockReductiveDim, ht]
  have hmp : moyPrasadExponent (twoBlockDiagSplitting v c) = (c : ℤ) := by
    by_cases ht : v.regime = .tameOdd
    · simp only [twoBlockDiagSplitting, moyPrasadExponent, ht, ↓reduceIte, blocksMoyPrasadExp,
        blockNormValuation, differentExponent_tameOdd, Nat.cast_one, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, mul_zero, zero_add, one_mul, Nat.sub_self, zero_mul]
      omega
    · simp [twoBlockDiagSplitting, moyPrasadExponent, ht, blocksMoyPrasadExp, blockNormValuation]
  have href : referenceExponent (twoBlockDiagSplitting v c) =
      2 * (c : ℤ) + (v.regime.differentExponent : ℤ) := by
    unfold referenceExponent twoBlockDiagSplitting RamifiedJordanSplitting.totalRank
    unfold RamifiedJordanSplitting.halfDetValuation RamifiedJordanSplitting.detValuation
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one,
      mul_one, zero_add]
    have hdiv : 2 * (c : ℤ) / 2 = (c : ℤ) := by omega
    simp only [hdiv, ↓reduceIte]
    push_cast
    ring
  unfold localIndexFactor referenceDensity localAutomorphismDensity
  have htr : (twoBlockDiagSplitting v c).totalRank / 2 = 1 := by
    simp [twoBlockDiagSplitting, RamifiedJordanSplitting.totalRank]
  have hp : (twoBlockDiagSplitting v c).place = v := rfl
  rw [hp, htr, href, hmp, hdim, hred, componentGroupOrder_twoBlockDiagSplitting,
    eulerSymplecticProduct_eq_symplecticOrder_div hq 1, symplecticOrder_one]
  have h1le : 1 ≤ v.residueCard ^ 2 := Nat.one_le_pow 2 v.residueCard (by omega)
  push_cast [Nat.cast_sub h1le]
  simp only [mul_one, sub_zero]
  have hcomp_ne : (if c < v.regime.differentExponent then (2 : ℚ) else 4) ≠ 0 := by
    split_ifs
    all_goals norm_num
  have hz_c : (v.residueCard : ℚ) ^ (c : ℤ) = (v.residueCard : ℚ) ^ c := zpow_natCast _ c
  have hz_top : (v.residueCard : ℚ) ^ (2 * (c : ℤ) + (v.regime.differentExponent : ℤ)) =
      (v.residueCard : ℚ) ^ (c + v.regime.differentExponent - 2) *
        (v.residueCard : ℚ) ^ c * (v.residueCard : ℚ) ^ 2 := by
    rw [← zpow_natCast (v.residueCard : ℚ) (c + v.regime.differentExponent - 2),
      ← zpow_natCast (v.residueCard : ℚ) c, ← zpow_natCast (v.residueCard : ℚ) 2,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    omega
  rw [hz_c, hz_top]
  have hpc_ne : (v.residueCard : ℚ) ^ c ≠ 0 := pow_ne_zero _ hq0
  field_simp [hq0, hpc_ne, hcomp_ne]

/-! ### 7. Concrete Higher-Rank Ground Producers & Sharpness Counterexamples -/

/-- Closed ground local place for $E = \mathbb{Q}(i)$ at $p = 2$ ($q = 2$, $d_2 = 2$). -/
def gaussianDyadicPlace : LocalRamifiedPlace :=
  { residueCard := 2, regime := .wildDyadicUnit 1 }

/-- Closed ground local place for $E = \mathbb{Q}(\sqrt{-3})$ at $p = 3$ ($q = 3$, $d_3 = 1$). -/
def eisensteinTamePlace : LocalRamifiedPlace :=
  { residueCard := 3, regime := .tameOdd }

theorem isRamifiedPlace_gaussianDyadicPlace : IsRamifiedPlace gaussianDyadicPlace := by
  simp [IsRamifiedPlace, gaussianDyadicPlace]

theorem isRamifiedPlace_eisensteinTamePlace : IsRamifiedPlace eisensteinTamePlace := by
  simp [IsRamifiedPlace, eisensteinTamePlace]

/-- Closed rank-2 ground `JordanBlock`: non-split block $I_2$ over $\mathbb{Z}_3[\omega]$. -/
def eisensteinUnimodularBlockTwo : JordanBlock :=
  { scale := 0, rank := 2, fiberKind := .orthogonal .minus }

/-- Closed rank-3 ground `JordanBlock`: odd-norm unimodular block $I_3$ over $\mathbb{Z}_2[i]$. -/
def gaussianOddBlockThree : JordanBlock := { scale := 0, rank := 3, fiberKind := .dyadicOddNorm 0 }

/-- Closed rank-4 ground `JordanBlock`: even unimodular $E_8$-type block over $\mathbb{Z}_2[i]$. -/
def gaussianEvenBlockFour : JordanBlock :=
  { scale := 0, rank := 4, fiberKind := .symplecticConnected }

theorem isCompatibleBlock_eisensteinUnimodularBlockTwo :
    IsCompatibleBlock eisensteinTamePlace eisensteinUnimodularBlockTwo := by
  simp [IsCompatibleBlock, eisensteinTamePlace, eisensteinUnimodularBlockTwo]

theorem isCompatibleBlock_gaussianOddBlockThree :
    IsCompatibleBlock gaussianDyadicPlace gaussianOddBlockThree := by
  simp [IsCompatibleBlock, gaussianDyadicPlace, gaussianOddBlockThree]

theorem isCompatibleBlock_gaussianEvenBlockFour :
    IsCompatibleBlock gaussianDyadicPlace gaussianEvenBlockFour := by
  simp [IsCompatibleBlock, gaussianDyadicPlace, gaussianEvenBlockFour]

/-- Closed rank-2 ground `RamifiedJordanSplitting`: $I_2$ over $\mathbb{Z}_2[i]$ ($e_2 = 3/2$). -/
def gaussianUnimodularSplittingTwo : RamifiedJordanSplitting :=
  unimodularDyadicOddEvenSplitting gaussianDyadicPlace 1

/-- Closed rank-3 ground `RamifiedJordanSplitting`: $I_3$ over $\mathbb{Z}_2[i]$ ($e_2 = 1/2$). -/
def gaussianUnimodularSplittingThree : RamifiedJordanSplitting :=
  unimodularOddRankSplitting gaussianDyadicPlace 1

/-- Closed rank-4 ground `RamifiedJordanSplitting`: $I_4$ over $\mathbb{Z}_2[i]$ ($e_2 = 15/2$). -/
def gaussianUnimodularSplittingFour : RamifiedJordanSplitting :=
  unimodularDyadicOddEvenSplitting gaussianDyadicPlace 2

/-- Closed rank-2 two-block `RamifiedJordanSplitting`: $\mathrm{diag}(1, 3)$ over
$\mathbb{Z}_3[\omega]$ ($e_3 = 2$). -/
def eisensteinTwoBlockSplitting : RamifiedJordanSplitting :=
  twoBlockDiagSplitting eisensteinTamePlace 1

theorem isJordanSplitting_gaussianUnimodularSplittingThree :
    IsJordanSplitting gaussianUnimodularSplittingThree :=
  isJordanSplitting_unimodularOddRankSplitting isRamifiedPlace_gaussianDyadicPlace 1

theorem isJordanSplitting_eisensteinTwoBlockSplitting :
    IsJordanSplitting eisensteinTwoBlockSplitting :=
  isJordanSplitting_twoBlockDiagSplitting isRamifiedPlace_eisensteinTamePlace le_rfl

theorem localIndexFactor_gaussianUnimodularSplittingTwo :
    localIndexFactor gaussianUnimodularSplittingTwo = 3 / 2 := by
  rw [gaussianUnimodularSplittingTwo,
    localIndexFactor_unimodularDyadicOddEvenSplitting (by decide) (by omega) (by decide)]
  norm_num [gaussianDyadicPlace]

theorem localIndexFactor_gaussianUnimodularSplittingThree :
    localIndexFactor gaussianUnimodularSplittingThree = 1 / 2 :=
  localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_gaussianDyadicPlace 1

theorem localIndexFactor_gaussianUnimodularSplittingFour :
    localIndexFactor gaussianUnimodularSplittingFour = 15 / 2 := by
  rw [gaussianUnimodularSplittingFour,
    localIndexFactor_unimodularDyadicOddEvenSplitting (by decide) (by omega) (by decide)]
  norm_num [gaussianDyadicPlace]

theorem localIndexFactor_eisensteinTwoBlockSplitting :
    localIndexFactor eisensteinTwoBlockSplitting = 2 := by
  rw [eisensteinTwoBlockSplitting,
    localIndexFactor_twoBlockDiagSplitting isRamifiedPlace_eisensteinTamePlace (by omega)]
  norm_num [eisensteinTamePlace]

/-- Connected-component naive index factor obtained by omitting $[G_{L_v}(k_v) : G_{L_v}^0(k_v)]$.
-/
def connectedOnlyIndexFactor (S : RamifiedJordanSplitting) : ℚ :=
  referenceDensity S / ((S.place.residueCard : ℚ) ^
    (moyPrasadExponent S - (reductiveQuotientDim S : ℤ)) * (reductiveQuotientOrder S : ℚ))

theorem connectedOnlyIndexFactor_eq_mul_componentGroupOrder {S : RamifiedJordanSplitting}
    (hq : 2 ≤ S.place.residueCard) :
    connectedOnlyIndexFactor S = (componentGroupOrder S : ℚ) * localIndexFactor S := by
  have hq0 : (S.place.residueCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : S.place.residueCard ≠ 0)
  have hz_ne : (S.place.residueCard : ℚ) ^
      (moyPrasadExponent S - (reductiveQuotientDim S : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  have hr_ne : (reductiveQuotientOrder S : ℚ) ≠ 0 :=
    by exact_mod_cast ne_of_gt (reductiveQuotientOrder_pos hq)
  have hc_ne : (componentGroupOrder S : ℚ) ≠ 0 :=
    by exact_mod_cast ne_of_gt (componentGroupOrder_pos S)
  unfold connectedOnlyIndexFactor localIndexFactor localAutomorphismDensity
  field_simp [hz_ne, hr_ne, hc_ne]

/-- **Sharpness of Component Group Index $2^{b(L_v)}$ in Higher Ranks**:
Omitting $2^{b(L_v)}$ doubles the rank-3 Gaussian unimodular factor from $1/2$ to $1$ and inflates
the rank-2 two-block Eisenstein factor fourfold from $2$ to $8$. -/
theorem connectedOnlyIndexFactor_sharpness_higher_rank :
    connectedOnlyIndexFactor gaussianUnimodularSplittingThree = 1 ∧
      connectedOnlyIndexFactor gaussianUnimodularSplittingThree ≠
        localIndexFactor gaussianUnimodularSplittingThree ∧
      connectedOnlyIndexFactor eisensteinTwoBlockSplitting = 8 ∧
      connectedOnlyIndexFactor eisensteinTwoBlockSplitting ≠
        localIndexFactor eisensteinTwoBlockSplitting := by
  have h1 : connectedOnlyIndexFactor gaussianUnimodularSplittingThree = 1 := by
    rw [connectedOnlyIndexFactor_eq_mul_componentGroupOrder (by decide),
      localIndexFactor_gaussianUnimodularSplittingThree, gaussianUnimodularSplittingThree,
      componentGroupOrder_unimodularOddRankSplitting]
    norm_num
  have h2 : connectedOnlyIndexFactor eisensteinTwoBlockSplitting = 8 := by
    rw [connectedOnlyIndexFactor_eq_mul_componentGroupOrder (by decide),
      localIndexFactor_eisensteinTwoBlockSplitting, eisensteinTwoBlockSplitting,
      componentGroupOrder_twoBlockDiagSplitting]
    norm_num [eisensteinTamePlace]
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [h1, localIndexFactor_gaussianUnimodularSplittingThree]
    norm_num
  · rw [h2, localIndexFactor_eisensteinTwoBlockSplitting]
    norm_num

/-- **Sharpness of the Wild Dyadic $\mathrm{Sp}_{2m-2}(\mathbb{F}_q)$ Subquotient in Rank 4**:
Replacing the wild dyadic odd-norm factor $15/2$ of $I_4$ over $\mathbb{Z}_2[i]$ by the naive
orthogonal formula gives $5/2 \ne 15/2$. -/
theorem dyadicOddEven_rank_four_ne_tameOrthogonal_formula :
    localIndexFactor gaussianUnimodularSplittingFour = 15 / 2 ∧
      localIndexFactor (unimodularOrthogonalEvenSplitting gaussianDyadicPlace 2 .plus) ≠
        localIndexFactor gaussianUnimodularSplittingFour := by
  refine ⟨localIndexFactor_gaussianUnimodularSplittingFour, ?_⟩
  rw [localIndexFactor_gaussianUnimodularSplittingFour, unimodularOrthogonalEvenSplitting,
    localIndexFactor_unimodular_single (by decide) _ rfl]
  unfold componentGroupOrder componentExponent blocksComponentExp blockReductiveOrder
  unfold blockNormValuation blockReductiveDim blockHasDisconnectedFiber
  unfold evenSpecialOrthogonalOrder evenTorusFactor symplecticOrder gaussianDyadicPlace
  norm_num [Finset.prod_range_succ]

end NumberTheory.HermitianLattices
