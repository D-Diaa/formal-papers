module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Local Tame Power Residue Symbols, Euler's Criterion, and DVR Radical Exactness

Let $R$ be a discrete valuation ring with fraction field $K$, normalized discrete valuation
$v_R : K^\times \to \mathbb{Z}$, and finite residue field $\kappa = R / \mathfrak{m}$ of
cardinality $q$. Whenever a positive integer $m$ divides $q - 1$, raising units of $\kappa^\times$
to the exponent $(q - 1) / m$ defines a surjective group homomorphism
$\chi_{\kappa, m} : \kappa^\times \to \mu_m(\kappa)$ onto the cyclic group of $m$-th roots of unity
in $\kappa$, whose kernel is precisely $(\kappa^\times)^m$ (Euler's $m$-th power criterion).

Composing Milnor's tame symbol $\partial_R : K^\times \times K^\times \to \kappa^\times$ with
$\chi_{\kappa, m}$ yields the **tame $m$-th power residue symbol**
$(a, b)_{\mathrm{tame}, m} \in \mu_m(\kappa)$ (Milnor, *Introduction to Algebraic K-Theory*, §11,
and Moore, *Publ. Math. IHÉS* 35 (1968), §2–§3). We prove that $(a, b)_{\mathrm{tame}, m}$ is a
surjective Steinberg symbol, descend it to a surjective homomorphism on
$\mathrm{Multiplicative}(K_2^{\mathrm{M}}(K))$, establish its closed uniformizer formulas and
DVR radical criterion characterizing its left kernel by $m \mid v_R(a)$ together with $m$-th power
solvability of the unramified unit part in $\kappa^\times$, and supply concrete $p$-adic witnesses
over $\mathbb{Q}_5$ ($m = 4$), $\mathbb{Q}_7$ ($m = 3$), and $\mathbb{Q}_3$ ($m = 2$) alongside a
sharpness counterexample when $m \nmid q - 1$.

## Main declarations

- `NumberTheory.KTheory.TamePowerSymbol.finiteFieldPowerResidueHom`,
  `NumberTheory.KTheory.TamePowerSymbol.natCard_rootsOfUnity_eq`,
  `NumberTheory.KTheory.TamePowerSymbol.card_rootsOfUnity_eq`,
  `NumberTheory.KTheory.TamePowerSymbol.natCard_rootsOfUnity_eq_iff`,
  `NumberTheory.KTheory.TamePowerSymbol.finiteFieldPowerResidueHom_surjective`,
  `NumberTheory.KTheory.TamePowerSymbol.finiteFieldPowerResidueHom_eq_one_iff`,
  `NumberTheory.KTheory.TamePowerSymbol.ker_finiteFieldPowerResidueHom`.
- `NumberTheory.KTheory.TamePowerSymbol.tamePowerSymbol`,
  `NumberTheory.KTheory.TamePowerSymbol.isSteinbergSymbol_tamePowerSymbol`,
  `NumberTheory.KTheory.TamePowerSymbol.tamePowerK2Hom`,
  `NumberTheory.KTheory.TamePowerSymbol.tamePowerK2Hom_surjective`.
- `NumberTheory.KTheory.TamePowerSymbol.tamePowerSymbol_units_map`,
  `NumberTheory.KTheory.TamePowerSymbol.tamePowerSymbol_unit_irreducible`,
  `NumberTheory.KTheory.TamePowerSymbol.tamePowerSymbol_irreducible_unit`,
  `NumberTheory.KTheory.TamePowerSymbol.unramifiedUnitPart`,
  `NumberTheory.KTheory.TamePowerSymbol.forall_tamePowerSymbol_eq_one_iff_of_irreducible`,
  `NumberTheory.KTheory.TamePowerSymbol.forall_tamePowerSymbol_eq_one_iff`.
- `NumberTheory.KTheory.TamePowerSymbol.padicTamePowerSymbol`,
  `NumberTheory.KTheory.TamePowerSymbol.padicTamePowerK2Hom`,
  `NumberTheory.KTheory.TamePowerSymbol.orderOf_padicTamePowerSymbol_two_five`,
  `NumberTheory.KTheory.TamePowerSymbol.two_nsmul_symbol₂_two_five_ne_zero`,
  `NumberTheory.KTheory.TamePowerSymbol.orderOf_padicTamePowerSymbol_three_seven`,
  `NumberTheory.KTheory.TamePowerSymbol.orderOf_padicTamePowerSymbol_neg_one_three`,
  `NumberTheory.KTheory.TamePowerSymbol.bijective_powMonoidHom_three_zmod_five`,
  `NumberTheory.KTheory.TamePowerSymbol.subsingleton_rootsOfUnity_three_zmod_five`.
-/

@[expose] public section

namespace NumberTheory.KTheory.TamePowerSymbol

/-! ### 1. Cyclic Residue $m$-th Power Projection and Euler's Criterion -/

section FiniteFieldPowerResidue

/-- Every element of `rootsOfUnity m M` has $m$-th power equal to $1$. -/
private theorem rootsOfUnity_pow_eq_one {M : Type*} [CommMonoid M] (m : ℕ)
    (ζ : rootsOfUnity m M) :
    ζ ^ m = 1 :=
  Subtype.ext ζ.2

/-- Integer multiples of $m$ annihilate every element of `rootsOfUnity m M`. -/
private theorem rootsOfUnity_zpow_mul_left_eq_one {M : Type*} [CommMonoid M] (m : ℕ)
    (ζ : rootsOfUnity m M) (k : ℤ) :
    ζ ^ ((m : ℤ) * k) = 1 := by
  rw [zpow_mul, zpow_natCast, rootsOfUnity_pow_eq_one, one_zpow]

/-- Over a finite field $F$ of cardinality $q$ with $m \mid q - 1$, raising any unit
$u \in F^\times$ to $(q - 1) / m$ produces an $m$-th root of unity in $F$. -/
theorem pow_div_mem_rootsOfUnity (F : Type*) [Field F] [Fintype F] (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card F - 1) (u : Fˣ) :
    u ^ ((Fintype.card F - 1) / m) ∈ rootsOfUnity m F := by
  rw [mem_rootsOfUnity_iff_mem_nthRoots, Polynomial.mem_nthRoots (NeZero.pos m),
    Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel hm]
  exact FiniteField.pow_card_sub_one_eq_one (u : F) u.ne_zero

/-- The **cyclic $m$-th power residue homomorphism** $\chi_{F, m} : F^\times \to \mu_m(F)$ sending
$u \mapsto u^{(|F| - 1) / m}$ for a finite field $F$ when $m \mid |F| - 1$. -/
def finiteFieldPowerResidueHom (F : Type*) [Field F] [Fintype F] (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card F - 1) : Fˣ →* rootsOfUnity m F where
  toFun u := ⟨u ^ ((Fintype.card F - 1) / m), pow_div_mem_rootsOfUnity F m hm u⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' u v := Subtype.ext (mul_pow u v _)

/-- Explicit unfolding of `finiteFieldPowerResidueHom` on elements. -/
theorem finiteFieldPowerResidueHom_def (F : Type*) [Field F] [Fintype F] (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card F - 1) (u : Fˣ) :
    finiteFieldPowerResidueHom F m hm u =
      ⟨u ^ ((Fintype.card F - 1) / m), pow_div_mem_rootsOfUnity F m hm u⟩ :=
  rfl

/-- Coercing `finiteFieldPowerResidueHom F m hm u` to $F^\times$ gives $u^{(|F| - 1) / m}$. -/
@[simp]
theorem coe_finiteFieldPowerResidueHom_apply (F : Type*) [Field F] [Fintype F] (m : ℕ)
    [NeZero m] (hm : m ∣ Fintype.card F - 1) (u : Fˣ) :
    ((finiteFieldPowerResidueHom F m hm u : rootsOfUnity m F) : Fˣ) =
      u ^ ((Fintype.card F - 1) / m) :=
  rfl

/-- Coercing `finiteFieldPowerResidueHom F m hm u` to $F$ gives $(u : F)^{(|F| - 1) / m}$. -/
@[simp]
theorem val_finiteFieldPowerResidueHom_apply (F : Type*) [Field F] [Fintype F] (m : ℕ)
    [NeZero m] (hm : m ∣ Fintype.card F - 1) (u : Fˣ) :
    (((finiteFieldPowerResidueHom F m hm u : rootsOfUnity m F) : Fˣ) : F) =
      (u : F) ^ ((Fintype.card F - 1) / m) :=
  Units.val_pow_eq_pow_val u ((Fintype.card F - 1) / m)

private lemma natCard_units_eq_card_sub_one (F : Type*) [Field F] [Fintype F] :
    Nat.card Fˣ = Fintype.card F - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units]

/-- Over a finite field $F$ with $m \mid |F| - 1$, any cyclic generator $g$ of $F^\times$ maps under
$\chi_{F, m}$ to an element of exact multiplicative order $m$ in $\mu_m(F)$. -/
theorem exists_orderOf_finiteFieldPowerResidueHom_eq (F : Type*) [Field F] [Fintype F]
    (m : ℕ) [NeZero m] (hm : m ∣ Fintype.card F - 1) :
    ∃ g : Fˣ, orderOf (finiteFieldPowerResidueHom F m hm g) = m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨g, ?_⟩
  have hord_g : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, natCard_units_eq_card_sub_one]
  set e : ℕ := (Fintype.card F - 1) / m
  have hem : e * m = Fintype.card F - 1 := Nat.div_mul_cancel hm
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have he_ne : e ≠ 0 := by
    intro he0
    rw [he0, zero_mul] at hem
    omega
  rw [← Subgroup.orderOf_coe]
  change orderOf (g ^ e) = m
  rw [orderOf_pow' g he_ne, hord_g, ← hem, Nat.gcd_eq_right (dvd_mul_right e m),
    Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero he_ne)]

/-- Over a finite field $F$ with $m \mid |F| - 1$, `Nat.card (rootsOfUnity m F) = m`. -/
theorem natCard_rootsOfUnity_eq (F : Type*) [Field F] [Fintype F] (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card F - 1) :
    Nat.card (rootsOfUnity m F) = m := by
  obtain ⟨g, hg⟩ := exists_orderOf_finiteFieldPowerResidueHom_eq F m hm
  apply le_antisymm (card_rootsOfUnity F m)
  calc
    m = orderOf (finiteFieldPowerResidueHom F m hm g) := hg.symm
    _ ≤ Nat.card (rootsOfUnity m F) := Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)

/-- Over a finite field $F$ with $m \mid |F| - 1$, `Fintype.card (rootsOfUnity m F) = m`. -/
theorem card_rootsOfUnity_eq (F : Type*) [Field F] [Fintype F] (m : ℕ) [NeZero m]
    [Fintype (rootsOfUnity m F)] (hm : m ∣ Fintype.card F - 1) :
    Fintype.card (rootsOfUnity m F) = m := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_rootsOfUnity_eq F m hm

/-- Over a finite field $F$ and $m \ge 1$, the group $\mu_m(F)$ has cardinality $m$ if and only if
$m \mid |F| - 1$. -/
theorem natCard_rootsOfUnity_eq_iff (F : Type*) [Field F] [Fintype F] (m : ℕ) [NeZero m] :
    Nat.card (rootsOfUnity m F) = m ↔ m ∣ Fintype.card F - 1 := by
  refine ⟨fun hcard ↦ ?_, natCard_rootsOfUnity_eq F m⟩
  rw [← hcard, ← natCard_units_eq_card_sub_one F]
  exact Subgroup.card_subgroup_dvd_card (rootsOfUnity m F)

/-- **Surjectivity of the cyclic $m$-th power residue projection** $\chi_{F, m} : F^\times \to
\mu_m(F)$ when $m \mid |F| - 1$. -/
theorem finiteFieldPowerResidueHom_surjective (F : Type*) [Field F] [Fintype F]
    (m : ℕ) [NeZero m] (hm : m ∣ Fintype.card F - 1) :
    Function.Surjective (finiteFieldPowerResidueHom F m hm) := by
  obtain ⟨g, hg⟩ := exists_orderOf_finiteFieldPowerResidueHom_eq F m hm
  set ζ := finiteFieldPowerResidueHom F m hm g
  have hcard_zp : Nat.card (Subgroup.zpowers ζ) = Nat.card (rootsOfUnity m F) := by
    rw [Nat.card_zpowers, hg, natCard_rootsOfUnity_eq F m hm]
  have htop : Subgroup.zpowers ζ = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zp
  rw [← MonoidHom.range_eq_top]
  apply eq_top_iff.mpr
  rw [← htop, Subgroup.zpowers_le]
  exact ⟨g, rfl⟩

/-- **Euler's $m$-th power criterion** for finite fields: when $m \mid |F| - 1$, a unit
$u \in F^\times$ satisfies $\chi_{F, m}(u) = 1$ if and only if $u$ is an $m$-th power in
$F^\times$. -/
theorem finiteFieldPowerResidueHom_eq_one_iff (F : Type*) [Field F] [Fintype F]
    (m : ℕ) [NeZero m] (hm : m ∣ Fintype.card F - 1) (u : Fˣ) :
    finiteFieldPowerResidueHom F m hm u = 1 ↔ ∃ c : Fˣ, c ^ m = u := by
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, natCard_units_eq_card_sub_one]
    obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
    set e : ℕ := (Fintype.card F - 1) / m
    have hem : m * e = Fintype.card F - 1 := by
      rw [mul_comm]
      exact Nat.div_mul_cancel hm
    have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
    have he_pos : 0 < e := by
      by_contra! he0
      rw [Nat.le_zero.mp he0, mul_zero] at hem
      omega
    have hpow1 : g ^ (k * e) = 1 := by
      rw [pow_mul]
      exact congrArg Subtype.val hu
    have hdvd : m * e ∣ k * e := by
      rw [hem, ← hord_g]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    obtain ⟨r, hr⟩ := Nat.dvd_of_mul_dvd_mul_right he_pos hdvd
    refine ⟨g ^ r, ?_⟩
    rw [← pow_mul, mul_comm r m, ← hr]
  · rintro ⟨c, rfl⟩
    rw [map_pow]
    exact rootsOfUnity_pow_eq_one m _

/-- Range formulation of Euler's $m$-th power criterion: $u^{(|F| - 1) / m} = 1$ in $F^\times$ if
and only if $u$ belongs to `MonoidHom.range (powMonoidHom m)`. -/
theorem pow_card_sub_one_div_eq_one_iff_mem_range_powMonoidHom (F : Type*) [Field F] [Fintype F]
    (m : ℕ) [NeZero m] (hm : m ∣ Fintype.card F - 1) (u : Fˣ) :
    u ^ ((Fintype.card F - 1) / m) = 1 ↔ u ∈ MonoidHom.range (powMonoidHom m) := by
  have hsub : u ^ ((Fintype.card F - 1) / m) = 1 ↔ finiteFieldPowerResidueHom F m hm u = 1 :=
    (Subtype.ext_iff (a1 := finiteFieldPowerResidueHom F m hm u) (a2 := 1)).symm
  rw [hsub, finiteFieldPowerResidueHom_eq_one_iff]
  rfl

/-- Exactness at the middle term of $F^\times \xrightarrow{(-)^m} F^\times \xrightarrow{\chi_{F, m}}
\mu_m(F) \to 1$: the kernel of `finiteFieldPowerResidueHom F m hm` equals the image of
`powMonoidHom m`. -/
theorem ker_finiteFieldPowerResidueHom (F : Type*) [Field F] [Fintype F] (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card F - 1) :
    (finiteFieldPowerResidueHom F m hm).ker = (powMonoidHom m).range := by
  ext u
  rw [MonoidHom.mem_ker, finiteFieldPowerResidueHom_eq_one_iff]
  rfl

end FiniteFieldPowerResidue

/-! ### 2. The Power-Tame Steinberg Symbol and Induced Milnor $K_2$ Homomorphism -/

section TamePowerSymbol

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Fintype (IsLocalRing.ResidueField R)]

/-- **Local tame $m$-th power residue symbol** $(a, b)_{\mathrm{tame}, m} \in \mu_m(\kappa)$ on the
fraction field $K$ of a discrete valuation ring $R$ with finite residue field $\kappa$ when
$m \mid |\kappa| - 1$ (Milnor §11, Moore §2). -/
noncomputable def tamePowerSymbol (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    rootsOfUnity m (IsLocalRing.ResidueField R) :=
  finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm (TauCeti.tameSymbol R K a b)

/-- Explicit unfolding of `tamePowerSymbol` as `finiteFieldPowerResidueHom` composed with
`TauCeti.tameSymbol`. -/
theorem tamePowerSymbol_def (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    tamePowerSymbol R K m hm a b =
      finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm
        (TauCeti.tameSymbol R K a b) :=
  rfl

/-- Coercing `tamePowerSymbol R K m hm a b` to $\kappa^\times$ raises $\partial_R(a, b)$ to the
exponent $(|\kappa| - 1) / m$. -/
@[simp]
theorem coe_tamePowerSymbol_apply (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    ((tamePowerSymbol R K m hm a b : rootsOfUnity m (IsLocalRing.ResidueField R)) :
        (IsLocalRing.ResidueField R)ˣ) =
      TauCeti.tameSymbol R K a b ^
        ((Fintype.card (IsLocalRing.ResidueField R) - 1) / m) :=
  rfl

/-- **Steinberg property of the tame $m$-th power symbol**: `tamePowerSymbol R K m hm` is a
Steinberg symbol from $K^\times \times K^\times$ into $\mu_m(\kappa)$. -/
theorem isSteinbergSymbol_tamePowerSymbol (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) :
    TauCeti.IsSteinbergSymbol (tamePowerSymbol R K m hm) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  have hs := TauCeti.isSteinbergSymbol_tameSymbol R K
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · simp only [tamePowerSymbol, hs.map_mul_left, map_mul]
  · simp only [tamePowerSymbol, hs.map_mul_right, map_mul]
  · simp only [tamePowerSymbol, hs.map_steinberg a h, map_one]

/-- Left multiplicativity of the tame $m$-th power symbol. -/
theorem tamePowerSymbol_mul_left (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a₁ a₂ b : Kˣ) :
    tamePowerSymbol R K m hm (a₁ * a₂) b =
      tamePowerSymbol R K m hm a₁ b * tamePowerSymbol R K m hm a₂ b :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_mul_left a₁ a₂ b

/-- Right multiplicativity of the tame $m$-th power symbol. -/
theorem tamePowerSymbol_mul_right (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b₁ b₂ : Kˣ) :
    tamePowerSymbol R K m hm a (b₁ * b₂) =
      tamePowerSymbol R K m hm a b₁ * tamePowerSymbol R K m hm a b₂ :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_mul_right a b₁ b₂

/-- Left triviality at $1$: $(1, b)_{\mathrm{tame}, m} = 1$. -/
@[simp]
theorem tamePowerSymbol_one_left (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (b : Kˣ) :
    tamePowerSymbol R K m hm 1 b = 1 :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_one_left b

/-- Right triviality at $1$: $(a, 1)_{\mathrm{tame}, m} = 1$. -/
@[simp]
theorem tamePowerSymbol_one_right (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a : Kˣ) :
    tamePowerSymbol R K m hm a 1 = 1 :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_one_right a

/-- Left inversion law: $(a^{-1}, b)_{\mathrm{tame}, m} = (a, b)_{\mathrm{tame}, m}^{-1}$. -/
theorem tamePowerSymbol_inv_left (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    tamePowerSymbol R K m hm a⁻¹ b = (tamePowerSymbol R K m hm a b)⁻¹ :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_inv_left a b

/-- Right inversion law: $(a, b^{-1})_{\mathrm{tame}, m} = (a, b)_{\mathrm{tame}, m}^{-1}$. -/
theorem tamePowerSymbol_inv_right (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    tamePowerSymbol R K m hm a b⁻¹ = (tamePowerSymbol R K m hm a b)⁻¹ :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_inv_right a b

/-- Left natural power law: $(a^n, b)_{\mathrm{tame}, m} = (a, b)_{\mathrm{tame}, m}^n$. -/
theorem tamePowerSymbol_pow_left (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) (n : ℕ) :
    tamePowerSymbol R K m hm (a ^ n) b = (tamePowerSymbol R K m hm a b) ^ n :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_pow_left a b n

/-- Right natural power law: $(a, b^n)_{\mathrm{tame}, m} = (a, b)_{\mathrm{tame}, m}^n$. -/
theorem tamePowerSymbol_pow_right (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) (n : ℕ) :
    tamePowerSymbol R K m hm a (b ^ n) = (tamePowerSymbol R K m hm a b) ^ n :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_pow_right a b n

/-- Left integer power law: $(a^n, b)_{\mathrm{tame}, m} = (a, b)_{\mathrm{tame}, m}^n$. -/
theorem tamePowerSymbol_zpow_left (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) (n : ℤ) :
    tamePowerSymbol R K m hm (a ^ n) b = (tamePowerSymbol R K m hm a b) ^ n :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_zpow_left a b n

/-- Right integer power law: $(a, b^n)_{\mathrm{tame}, m} = (a, b)_{\mathrm{tame}, m}^n$. -/
theorem tamePowerSymbol_zpow_right (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) (n : ℤ) :
    tamePowerSymbol R K m hm a (b ^ n) = (tamePowerSymbol R K m hm a b) ^ n :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_zpow_right a b n

/-- Left $m$-th power annihilation: $(a^m, b)_{\mathrm{tame}, m} = 1$. -/
@[simp]
theorem tamePowerSymbol_pow_m_left (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    tamePowerSymbol R K m hm (a ^ m) b = 1 := by
  rw [tamePowerSymbol_pow_left, rootsOfUnity_pow_eq_one]

/-- Right $m$-th power annihilation: $(a, b^m)_{\mathrm{tame}, m} = 1$. -/
@[simp]
theorem tamePowerSymbol_pow_m_right (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    tamePowerSymbol R K m hm a (b ^ m) = 1 := by
  rw [tamePowerSymbol_pow_right, rootsOfUnity_pow_eq_one]

/-- Symmetric Steinberg relation: whenever $(a : K) + b = 1$, $(a, b)_{\mathrm{tame}, m} = 1$. -/
theorem tamePowerSymbol_eq_one_of_add_eq_one (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) {a b : Kˣ}
    (hab : (a : K) + (b : K) = 1) :
    tamePowerSymbol R K m hm a b = 1 := by
  have hb_eq : (b : K) = (1 : K) - a := eq_sub_of_add_eq' hab
  have hne : (1 : K) - a ≠ 0 := hb_eq ▸ b.ne_zero
  have hunit : b = Units.mk0 ((1 : K) - a) hne := Units.ext hb_eq
  rw [hunit]
  exact (isSteinbergSymbol_tamePowerSymbol R K m hm).map_steinberg a hne

/-- Milnor anti-diagonal identity: $(a, -a)_{\mathrm{tame}, m} = 1$. -/
@[simp]
theorem tamePowerSymbol_neg_self (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a : Kˣ) :
    tamePowerSymbol R K m hm a (-a) = 1 :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_neg_self a

/-- Skew-symmetry: $(b, a)_{\mathrm{tame}, m} = (a, b)_{\mathrm{tame}, m}^{-1}$. -/
theorem tamePowerSymbol_symm (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    tamePowerSymbol R K m hm b a = (tamePowerSymbol R K m hm a b)⁻¹ :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_symm a b

/-- Diagonal identity: $(a, a)_{\mathrm{tame}, m} = (a, -1)_{\mathrm{tame}, m}$. -/
theorem tamePowerSymbol_self_eq_neg_one (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a : Kˣ) :
    tamePowerSymbol R K m hm a a = tamePowerSymbol R K m hm a (-1) :=
  (isSteinbergSymbol_tamePowerSymbol R K m hm).map_self a

/-- **Induced Milnor $K_2$ tame $m$-th power homomorphism**
$\Theta_{R, m} : \mathrm{Multiplicative}(K_2^{\mathrm{M}}(K)) \to \mu_m(\kappa)$, obtained via
`MilnorKTheory.steinbergSymbolEquiv`. -/
noncomputable def tamePowerK2Hom (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) :
    Multiplicative (MilnorKTheory.MilnorKGroup K 2) →*
      rootsOfUnity m (IsLocalRing.ResidueField R) :=
  (MilnorKTheory.steinbergSymbolEquiv K
    (rootsOfUnity m (IsLocalRing.ResidueField R))).symm
    ⟨tamePowerSymbol R K m hm, isSteinbergSymbol_tamePowerSymbol R K m hm⟩

/-- Explicit unfolding of `tamePowerK2Hom`. -/
theorem tamePowerK2Hom_def (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) :
    tamePowerK2Hom R K m hm =
      (MilnorKTheory.steinbergSymbolEquiv K
        (rootsOfUnity m (IsLocalRing.ResidueField R))).symm
        ⟨tamePowerSymbol R K m hm, isSteinbergSymbol_tamePowerSymbol R K m hm⟩ :=
  rfl

/-- Evaluating `tamePowerK2Hom R K m hm` on `Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)`
recovers `tamePowerSymbol R K m hm a b`. -/
@[simp]
theorem tamePowerK2Hom_ofAdd_symbol₂ (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (a b : Kˣ) :
    tamePowerK2Hom R K m hm (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      tamePowerSymbol R K m hm a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ K
    (rootsOfUnity m (IsLocalRing.ResidueField R))
    ⟨tamePowerSymbol R K m hm, isSteinbergSymbol_tamePowerSymbol R K m hm⟩ a b

/-- Factorization of `tamePowerK2Hom` as `finiteFieldPowerResidueHom` composed with the Bass–Tate
tame residue homomorphism `MilnorKTheory.tameHom`. -/
theorem tamePowerK2Hom_eq_comp_tameHom (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) :
    tamePowerK2Hom R K m hm =
      (finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm).comp
        (MilnorKTheory.tameHom R K) := by
  apply (MilnorKTheory.steinbergSymbolEquiv K
    (rootsOfUnity m (IsLocalRing.ResidueField R))).injective
  ext u v
  simp [tamePowerSymbol]

/-- **Surjectivity of the Milnor $K_2$ tame $m$-th power homomorphism** onto $\mu_m(\kappa)$. -/
theorem tamePowerK2Hom_surjective (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) :
    Function.Surjective (tamePowerK2Hom R K m hm) := by
  rw [tamePowerK2Hom_eq_comp_tameHom]
  exact (finiteFieldPowerResidueHom_surjective _ m hm).comp
    (MilnorKTheory.tameHom_surjective R K)

/-- Surjectivity of `tamePowerSymbol` as a binary pairing onto $\mu_m(\kappa)$. -/
theorem tamePowerSymbol_surjective (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1)
    (ζ : rootsOfUnity m (IsLocalRing.ResidueField R)) :
    ∃ a b : Kˣ, tamePowerSymbol R K m hm a b = ζ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  obtain ⟨κu, hκu⟩ := finiteFieldPowerResidueHom_surjective
    (IsLocalRing.ResidueField R) m hm ζ
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (b := (κu : IsLocalRing.ResidueField R))
  have hr_unit : IsUnit r :=
    (IsLocalRing.residue_ne_zero_iff_isUnit r).mp (hr.symm ▸ κu.ne_zero)
  refine ⟨Units.map (algebraMap R K : R →* K) hr_unit.unit,
    Units.mk0 (algebraMap R K ϖ) hπ, ?_⟩
  rw [tamePowerSymbol_def, TauCeti.tameSymbol_unit_irreducible R K hr_unit.unit hϖ hπ]
  have hu_eq : Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
      hr_unit.unit = κu := Units.ext (by simpa using hr)
  rw [hu_eq, hκu]

end TamePowerSymbol

/-! ### 3. Explicit Uniformizer Formulas and the DVR Radical Criterion (Milnor §11, Moore §2) -/

section UniformizerAndRadical

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Fintype (IsLocalRing.ResidueField R)]

/-- **Unramified triviality**: the tame $m$-th power symbol vanishes identically on pairs of units
of $R$. -/
@[simp]
theorem tamePowerSymbol_units_map (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (u v : Rˣ) :
    tamePowerSymbol R K m hm
      (Units.map (algebraMap R K : R →* K) u)
      (Units.map (algebraMap R K : R →* K) v) = 1 := by
  rw [tamePowerSymbol_def, TauCeti.tameSymbol_units_map, map_one]

/-- **Unit–uniformizer formula**: for $u \in R^\times$ and any irreducible uniformizer
$\varpi \in R$, $(\iota^\times(u), \varpi)_{\mathrm{tame}, m} = \chi_{\kappa, m}(\bar{u})$. -/
@[simp]
theorem tamePowerSymbol_unit_irreducible (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (u : Rˣ)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    tamePowerSymbol R K m hm
      (Units.map (algebraMap R K : R →* K) u)
      (Units.mk0 (algebraMap R K ϖ) hπ) =
      finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm
        (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u) := by
  rw [tamePowerSymbol_def, TauCeti.tameSymbol_unit_irreducible R K u hϖ hπ]

/-- Explicit residue-field value of $(\iota^\times(u), \varpi)_{\mathrm{tame}, m}$ as
$(\mathrm{residue}_R(u))^{(|\kappa| - 1) / m} \in \kappa$. -/
theorem val_tamePowerSymbol_unit_irreducible (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1) (u : Rˣ)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    (((tamePowerSymbol R K m hm
        (Units.map (algebraMap R K : R →* K) u)
        (Units.mk0 (algebraMap R K ϖ) hπ) :
          rootsOfUnity m (IsLocalRing.ResidueField R)) :
            (IsLocalRing.ResidueField R)ˣ) : IsLocalRing.ResidueField R) =
      (IsLocalRing.residue R (u : R)) ^
        ((Fintype.card (IsLocalRing.ResidueField R) - 1) / m) := by
  rw [tamePowerSymbol_unit_irreducible R K m hm u hϖ hπ, val_finiteFieldPowerResidueHom_apply]
  rfl

/-- **Uniformizer–unit formula**: for any irreducible uniformizer $\varpi \in R$ and
$u \in R^\times$, $(\varpi, \iota^\times(u))_{\mathrm{tame}, m} = \chi_{\kappa, m}(\bar{u})^{-1}$.
-/
@[simp]
theorem tamePowerSymbol_irreducible_unit (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) (u : Rˣ) :
    tamePowerSymbol R K m hm
      (Units.mk0 (algebraMap R K ϖ) hπ)
      (Units.map (algebraMap R K : R →* K) u) =
      (finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm
        (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u))⁻¹ := by
  rw [tamePowerSymbol_def, TauCeti.tameSymbol_irreducible_unit R K hϖ hπ u, map_inv]

/-- Explicit residue-field value of $(\varpi, \iota^\times(u))_{\mathrm{tame}, m}$ as
$((\mathrm{residue}_R(u))^{(|\kappa| - 1) / m})^{-1} \in \kappa$. -/
theorem val_tamePowerSymbol_irreducible_unit (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) (u : Rˣ) :
    (((tamePowerSymbol R K m hm
        (Units.mk0 (algebraMap R K ϖ) hπ)
        (Units.map (algebraMap R K : R →* K) u) :
          rootsOfUnity m (IsLocalRing.ResidueField R)) :
            (IsLocalRing.ResidueField R)ˣ) : IsLocalRing.ResidueField R) =
      ((IsLocalRing.residue R (u : R)) ^
        ((Fintype.card (IsLocalRing.ResidueField R) - 1) / m))⁻¹ := by
  rw [tamePowerSymbol_irreducible_unit R K m hm hϖ hπ u, Subgroup.coe_inv,
    Units.val_inv_eq_inv_val, val_finiteFieldPowerResidueHom_apply]
  rfl

/-- Diagonal uniformizer formula: $(\varpi, \varpi)_{\mathrm{tame}, m} = \chi_{\kappa, m}(-1)$. -/
@[simp]
theorem tamePowerSymbol_irreducible_self (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    tamePowerSymbol R K m hm
      (Units.mk0 (algebraMap R K ϖ) hπ)
      (Units.mk0 (algebraMap R K ϖ) hπ) =
      finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm (-1) := by
  rw [tamePowerSymbol_def, TauCeti.tameSymbol_irreducible_self R K hϖ hπ]

/-- General closed uniformizer formula for `tamePowerSymbol` when
$a = \iota^\times(u) \varpi^\alpha$ and $b = \iota^\times(w) \varpi^\beta$. -/
theorem tamePowerSymbol_of_irreducible (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    {u w : Rˣ} {α β : ℤ} {a b : Kˣ}
    (ha : a = Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ α)
    (hb : b = Units.map (algebraMap R K : R →* K) w * Units.mk0 (algebraMap R K ϖ) hπ ^ β) :
    tamePowerSymbol R K m hm a b =
      (finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm (-1)) ^ (α * β) *
        (finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm
          (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)) ^ β *
        (finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm
          (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w)) ^ (-α) := by
  rw [tamePowerSymbol_def, TauCeti.tameSymbol_of_irreducible R K hϖ hπ ha hb,
    map_mul, map_mul, map_zpow, map_zpow, map_zpow]

omit [Fintype (IsLocalRing.ResidueField R)] in
/-- Removing the uniformizer power $\varpi^{v_R(a)}$ from $a \in K^\times$ produces a unit of
discrete additive valuation zero. -/
theorem dvrAddVal_mul_zpow_neg_eq_zero {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) (a : Kˣ) :
    TauCeti.dvrAddVal R
      (a * Units.mk0 (algebraMap R K ϖ) hπ ^ (-TauCeti.dvrAddVal R a)) = 0 := by
  rw [TauCeti.dvrAddVal_mul, TauCeti.dvrAddVal_zpow, TauCeti.dvrAddVal_irreducible R hϖ hπ,
    mul_one, add_neg_cancel]

omit [Fintype (IsLocalRing.ResidueField R)] in
/-- Relative to an irreducible uniformizer $\varpi \in R$, `unramifiedUnitPart R K hϖ hπ a` is the
unique unit $u_a \in R^\times$ satisfying $a = \iota^\times(u_a) \varpi^{v_R(a)}$ in $K^\times$. -/
noncomputable def unramifiedUnitPart {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) (a : Kˣ) : Rˣ :=
  (TauCeti.existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
    (dvrAddVal_mul_zpow_neg_eq_zero R K hϖ hπ a)).choose

omit [Fintype (IsLocalRing.ResidueField R)] in
/-- Explicit unfolding of `unramifiedUnitPart`. -/
theorem unramifiedUnitPart_def {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) (a : Kˣ) :
    unramifiedUnitPart R K hϖ hπ a =
      (TauCeti.existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
        (dvrAddVal_mul_zpow_neg_eq_zero R K hϖ hπ a)).choose :=
  rfl

omit [Fintype (IsLocalRing.ResidueField R)] in
/-- Canonical uniformizer decomposition $a = \iota^\times(u_a) \varpi^{v_R(a)}$ in $K^\times$. -/
theorem units_map_unramifiedUnitPart_mul_zpow {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) (a : Kˣ) :
    Units.map (algebraMap R K : R →* K) (unramifiedUnitPart R K hϖ hπ a) *
      Units.mk0 (algebraMap R K ϖ) hπ ^ TauCeti.dvrAddVal R a = a := by
  have hspec := (TauCeti.existsUnique_units_map_eq_of_dvrAddVal_eq_zero R
    (dvrAddVal_mul_zpow_neg_eq_zero R K hϖ hπ a)).choose_spec.1
  dsimp only at hspec
  rw [unramifiedUnitPart_def, hspec, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- **DVR Radical / Nondegeneracy Criterion (uniformizer-presentation form)**: for
$a = \iota^\times(u) \varpi^\alpha \in K^\times$, one has $(a, b)_{\mathrm{tame}, m} = 1$ for every
$b \in K^\times$ if and only if $(m : \mathbb{Z}) \mid \alpha$ and $\bar{u} \in \kappa^\times$ is an
$m$-th power in $\kappa^\times$. -/
theorem forall_tamePowerSymbol_eq_one_iff_of_irreducible (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0)
    {u : Rˣ} {α : ℤ} {a : Kˣ}
    (ha : a = Units.map (algebraMap R K : R →* K) u *
      Units.mk0 (algebraMap R K ϖ) hπ ^ α) :
    (∀ b : Kˣ, tamePowerSymbol R K m hm a b = 1) ↔
      (m : ℤ) ∣ α ∧
        ∃ c : (IsLocalRing.ResidueField R)ˣ,
          c ^ m = Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u := by
  have hs := isSteinbergSymbol_tamePowerSymbol R K m hm
  set π : Kˣ := Units.mk0 (algebraMap R K ϖ) hπ
  constructor
  · intro hall
    have hdiv : (m : ℤ) ∣ α := by
      obtain ⟨g, hg⟩ := exists_orderOf_finiteFieldPowerResidueHom_eq
        (IsLocalRing.ResidueField R) m hm
      obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (b := (g : IsLocalRing.ResidueField R))
      have hr_unit : IsUnit r :=
        (IsLocalRing.residue_ne_zero_iff_isUnit r).mp (hr.symm ▸ g.ne_zero)
      let w : Rˣ := hr_unit.unit
      have hw_res : Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) w = g :=
        Units.ext (by simpa [w] using hr)
      have hb : Units.map (algebraMap R K : R →* K) w =
          Units.map (algebraMap R K : R →* K) w * π ^ (0 : ℤ) := by simp
      have hval := hall (Units.map (algebraMap R K : R →* K) w)
      rw [tamePowerSymbol, TauCeti.tameSymbol_of_irreducible R K hϖ hπ ha hb] at hval
      simp only [mul_zero, zpow_zero, one_mul, zpow_neg, hw_res] at hval
      rw [map_inv, map_zpow, inv_eq_one] at hval
      have hpow_abs : (finiteFieldPowerResidueHom (IsLocalRing.ResidueField R) m hm g) ^
          α.natAbs = 1 := by
        rcases Int.natAbs_eq α with hα | hα
        · rw [hα, zpow_natCast] at hval
          exact hval
        · rw [hα, zpow_neg, zpow_natCast, inv_eq_one] at hval
          exact hval
      have hdvd_nat : m ∣ α.natAbs := by
        rw [← hg]
        exact orderOf_dvd_iff_pow_eq_one.mpr hpow_abs
      exact Int.natCast_dvd.mpr hdvd_nat
    refine ⟨hdiv, ?_⟩
    obtain ⟨k, hk⟩ := hdiv
    have hπ_kill : ∀ b : Kˣ, tamePowerSymbol R K m hm (π ^ α) b = 1 := fun b ↦ by
      rw [hk, hs.map_zpow_left]
      exact rootsOfUnity_zpow_mul_left_eq_one m (tamePowerSymbol R K m hm π b) k
    have hu_pi : tamePowerSymbol R K m hm (Units.map (algebraMap R K : R →* K) u) π = 1 := by
      have h1 := hall π
      rw [ha, hs.map_mul_left, hπ_kill π, mul_one] at h1
      exact h1
    rw [tamePowerSymbol, TauCeti.tameSymbol_unit_irreducible R K u hϖ hπ,
      finiteFieldPowerResidueHom_eq_one_iff] at hu_pi
    exact hu_pi
  · rintro ⟨⟨k, rfl⟩, hc⟩ b
    obtain ⟨β, w, hb_smul⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ b.ne_zero
    have hb : b = Units.map (algebraMap R K : R →* K) w * π ^ β :=
      Units.ext (by simpa [π, Units.smul_def, Algebra.smul_def] using hb_smul)
    rw [ha, hs.map_mul_left, hs.map_zpow_left,
      rootsOfUnity_zpow_mul_left_eq_one m (tamePowerSymbol R K m hm π b) k, mul_one,
      hb, hs.map_mul_right, hs.map_zpow_right]
    have huw : tamePowerSymbol R K m hm (Units.map (algebraMap R K : R →* K) u)
        (Units.map (algebraMap R K : R →* K) w) = 1 :=
      tamePowerSymbol_units_map R K m hm u w
    have huπ : tamePowerSymbol R K m hm (Units.map (algebraMap R K : R →* K) u) π = 1 := by
      rw [tamePowerSymbol_unit_irreducible R K m hm u hϖ hπ, finiteFieldPowerResidueHom_eq_one_iff]
      exact hc
    rw [huw, huπ, one_zpow, mul_one]

/-- **DVR Radical / Nondegeneracy Criterion (Milnor §11, Moore §2)**: given an irreducible
uniformizer $\varpi \in R$, an element $a \in K^\times$ pairs trivially with every $b \in K^\times$
under `tamePowerSymbol R K m hm` if and only if $m \mid |v_R(a)|$ and the residue class of
`unramifiedUnitPart R K hϖ hπ a` has an $m$-th root in $\kappa^\times$. -/
theorem forall_tamePowerSymbol_eq_one_iff (m : ℕ) [NeZero m]
    (hm : m ∣ Fintype.card (IsLocalRing.ResidueField R) - 1)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) (a : Kˣ) :
    (∀ b : Kˣ, tamePowerSymbol R K m hm a b = 1) ↔
      m ∣ (TauCeti.dvrAddVal R a).natAbs ∧
        ∃ c : (IsLocalRing.ResidueField R)ˣ,
          c ^ m = Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R)
            (unramifiedUnitPart R K hϖ hπ a) := by
  have ha := (units_map_unramifiedUnitPart_mul_zpow R K hϖ hπ a).symm
  rw [forall_tamePowerSymbol_eq_one_iff_of_irreducible R K m hm hϖ hπ ha, Int.natCast_dvd]

end UniformizerAndRadical

/-! ### 4. Concrete $p$-adic Witnesses and Coprime-Exponent Sharpness -/

section PadicSpecialization

/-- Explicit `Fintype` structure on `IsLocalRing.ResidueField ℤ_[p]` transported along
`PadicInt.residueField : IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p` without declaring a global
instance on `IsLocalRing.ResidueField`. -/
@[instance_reducible]
noncomputable def padicResidueFintype (p : ℕ) [Fact p.Prime] :
    Fintype (IsLocalRing.ResidueField ℤ_[p]) :=
  Fintype.ofEquiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv

/-- Explicit unfolding of `padicResidueFintype`. -/
theorem padicResidueFintype_def (p : ℕ) [Fact p.Prime] :
    padicResidueFintype p =
      Fintype.ofEquiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv :=
  rfl

/-- The residue field of $\mathbb{Z}_p$ equipped with `padicResidueFintype p` has cardinality
$p$. -/
@[simp]
theorem card_padicResidueFintype (p : ℕ) [Fact p.Prime] :
    @Fintype.card (IsLocalRing.ResidueField ℤ_[p]) (padicResidueFintype p) = p := by
  rw [@Fintype.card_congr _ _ (padicResidueFintype p) inferInstance
    (PadicInt.residueField (p := p)).toEquiv, ZMod.card]

/-- Divisibility transport `m ∣ p - 1 → m ∣ |κ(ℤ_[p])| - 1` along `card_padicResidueFintype`. -/
theorem dvd_card_padicResidueFintype_sub_one {p m : ℕ} [Fact p.Prime] (hm : m ∣ p - 1) :
    m ∣ @Fintype.card (IsLocalRing.ResidueField ℤ_[p]) (padicResidueFintype p) - 1 := by
  rwa [card_padicResidueFintype]

/-- The **$p$-adic tame $m$-th power symbol** on $\mathbb{Q}_p^\times \times \mathbb{Q}_p^\times$
into $\mu_m(\kappa_{\mathbb{Z}_p})$ for $m \mid p - 1$. -/
noncomputable def padicTamePowerSymbol (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    rootsOfUnity m (IsLocalRing.ResidueField ℤ_[p]) :=
  @tamePowerSymbol ℤ_[p] ℚ_[p] _ _ _ _ _ _ (padicResidueFintype p) m _
    (dvd_card_padicResidueFintype_sub_one hm) a b

/-- Explicit unfolding of `padicTamePowerSymbol`. -/
theorem padicTamePowerSymbol_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    padicTamePowerSymbol p m hm a b =
      @tamePowerSymbol ℤ_[p] ℚ_[p] _ _ _ _ _ _ (padicResidueFintype p) m _
        (dvd_card_padicResidueFintype_sub_one hm) a b :=
  rfl

/-- Induced Milnor $K_2(\mathbb{Q}_p)$ homomorphism into $\mu_m(\kappa_{\mathbb{Z}_p})$ for
$m \mid p - 1$. -/
noncomputable def padicTamePowerK2Hom (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    Multiplicative (MilnorKTheory.MilnorKGroup ℚ_[p] 2) →*
      rootsOfUnity m (IsLocalRing.ResidueField ℤ_[p]) :=
  @tamePowerK2Hom ℤ_[p] ℚ_[p] _ _ _ _ _ _ (padicResidueFintype p) m _
    (dvd_card_padicResidueFintype_sub_one hm)

/-- Explicit unfolding of `padicTamePowerK2Hom`. -/
theorem padicTamePowerK2Hom_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    padicTamePowerK2Hom p m hm =
      @tamePowerK2Hom ℤ_[p] ℚ_[p] _ _ _ _ _ _ (padicResidueFintype p) m _
        (dvd_card_padicResidueFintype_sub_one hm) :=
  rfl

/-- Evaluation of `padicTamePowerK2Hom` on `Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)`. -/
@[simp]
theorem padicTamePowerK2Hom_ofAdd_symbol₂ (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    padicTamePowerK2Hom p m hm (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      padicTamePowerSymbol p m hm a b :=
  @tamePowerK2Hom_ofAdd_symbol₂ ℤ_[p] ℚ_[p] _ _ _ _ _ _ (padicResidueFintype p) m _
    (dvd_card_padicResidueFintype_sub_one hm) a b

/-- Bridge formula comparing `padicTamePowerSymbol p m hm` on $(c, p) \in \mathbb{Q}_p^\times
\times \mathbb{Q}_p^\times$ ($p \nmid c$) with `finiteFieldPowerResidueHom (ZMod p) m` via the
canonical isomorphism `PadicInt.residueField`. -/
theorem restrictRootsOfUnity_padicTamePowerSymbol_intCast_prime (p : ℕ) [Fact p.Prime]
    (m : ℕ) [NeZero m] (hm : m ∣ p - 1) (c : ℤ) (hc_qp : (c : ℚ_[p]) ≠ 0)
    (hc_mod : (c : ZMod p) ≠ 0) (hm_zmod : m ∣ Fintype.card (ZMod p) - 1) :
    ((PadicInt.residueField (p := p)).toMulEquiv.restrictRootsOfUnity m)
      (padicTamePowerSymbol p m hm (Units.mk0 (c : ℚ_[p]) hc_qp)
        (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))) =
      finiteFieldPowerResidueHom (ZMod p) m hm_zmod (Units.mk0 (c : ZMod p) hc_mod) := by
  let _ : Fintype (IsLocalRing.ResidueField ℤ_[p]) := padicResidueFintype p
  have hres_eq : PadicInt.residueField (IsLocalRing.residue ℤ_[p] (c : ℤ_[p])) = (c : ZMod p) := by
    rw [map_intCast, map_intCast]
  have hres_ne : IsLocalRing.residue ℤ_[p] (c : ℤ_[p]) ≠ 0 := by
    intro h0
    apply hc_mod
    rw [← hres_eq, h0, map_zero]
  have hc_unit : IsUnit (c : ℤ_[p]) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (c : ℤ_[p])).mp hres_ne
  let u : ℤ_[p]ˣ := hc_unit.unit
  have hu_qp : Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u =
      Units.mk0 (c : ℚ_[p]) hc_qp := by
    ext
    change algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) = (c : ℚ_[p])
    rw [hc_unit.unit_spec]
    simp
  have hp_ne : algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
      PadicInt.irreducible_p.ne_zero
  have hp_unit : Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) hp_ne =
      Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) := by
    ext
    simp
  rw [← hu_qp, ← hp_unit]
  have hsym : padicTamePowerSymbol p m hm
      (Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u)
      (Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) hp_ne) =
      finiteFieldPowerResidueHom (IsLocalRing.ResidueField ℤ_[p]) m
        (dvd_card_padicResidueFintype_sub_one hm)
        (Units.map (IsLocalRing.residue ℤ_[p] : ℤ_[p] →* IsLocalRing.ResidueField ℤ_[p]) u) := by
    simp only [padicTamePowerSymbol, tamePowerSymbol,
      TauCeti.tameSymbol_unit_irreducible ℤ_[p] ℚ_[p] u PadicInt.irreducible_p hp_ne]
  rw [hsym]
  apply Subtype.ext
  apply Units.ext
  simp only [MulEquiv.restrictRootsOfUnity_coe_apply, coe_finiteFieldPowerResidueHom_apply,
    card_padicResidueFintype, ZMod.card, Units.val_pow_eq_pow_val, Units.coe_map,
    MonoidHom.coe_ofClass, map_pow, Units.val_mk0]
  rw [hc_unit.unit_spec]
  exact congrArg (· ^ ((p - 1) / m)) hres_eq

end PadicSpecialization

section ConcreteWitnesses

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete finite-field witness ($p = 5, m = 4$): the quartic power-residue image of $2 \in
(\mathbb{Z}/5\mathbb{Z})^\times$ has exact multiplicative order $4$. -/
theorem orderOf_finiteFieldPowerResidueHom_two_zmod_five :
    orderOf (finiteFieldPowerResidueHom (ZMod 5) 4 (by decide)
      (Units.mk0 (2 : ZMod 5) (by decide))) = 4 := by
  rw [← Subgroup.orderOf_coe]
  set u : (ZMod 5)ˣ :=
    (Units.mk0 (2 : ZMod 5) (by decide)) ^ ((Fintype.card (ZMod 5) - 1) / 4)
  have hprim : IsPrimitiveRoot u 4 := by
    refine IsPrimitiveRoot.mk_of_lt u (by decide) (by decide) fun l hl0 hlt ↦ ?_
    interval_cases l
    all_goals decide
  exact hprim.eq_orderOf.symm

/-- Concrete finite-field witness ($p = 7, m = 3$): the cubic power-residue image of $3 \in
(\mathbb{Z}/7\mathbb{Z})^\times$ has exact multiplicative order $3$. -/
theorem orderOf_finiteFieldPowerResidueHom_three_zmod_seven :
    orderOf (finiteFieldPowerResidueHom (ZMod 7) 3 (by decide)
      (Units.mk0 (3 : ZMod 7) (by decide))) = 3 := by
  rw [← Subgroup.orderOf_coe]
  set u : (ZMod 7)ˣ :=
    (Units.mk0 (3 : ZMod 7) (by decide)) ^ ((Fintype.card (ZMod 7) - 1) / 3)
  have hprim : IsPrimitiveRoot u 3 := by
    refine IsPrimitiveRoot.mk_of_lt u (by decide) (by decide) fun l hl0 hlt ↦ ?_
    interval_cases l
    all_goals decide
  exact hprim.eq_orderOf.symm

/-- Concrete finite-field witness ($p = 3, m = 2$): the quadratic power-residue image of $-1 \in
(\mathbb{Z}/3\mathbb{Z})^\times$ has exact multiplicative order $2$. -/
theorem orderOf_finiteFieldPowerResidueHom_neg_one_zmod_three :
    orderOf (finiteFieldPowerResidueHom (ZMod 3) 2 (by decide) (-1 : (ZMod 3)ˣ)) = 2 := by
  rw [← Subgroup.orderOf_coe]
  set u : (ZMod 3)ˣ := (-1 : (ZMod 3)ˣ) ^ ((Fintype.card (ZMod 3) - 1) / 2)
  have hprim : IsPrimitiveRoot u 2 := by
    refine IsPrimitiveRoot.mk_of_lt u (by decide) (by decide) fun l hl0 hlt ↦ ?_
    interval_cases l
    decide
  exact hprim.eq_orderOf.symm

/-- The group $\mu_4(\kappa_{\mathbb{Z}_5})$ of $4$-th roots of unity in the residue field of
$\mathbb{Z}_5$ has exact cardinality $4$. -/
theorem natCard_rootsOfUnity_padicInt_five :
    Nat.card (rootsOfUnity 4 (IsLocalRing.ResidueField ℤ_[5])) = 4 :=
  @natCard_rootsOfUnity_eq (IsLocalRing.ResidueField ℤ_[5]) _ (padicResidueFintype 5) 4 _
    (dvd_card_padicResidueFintype_sub_one (by decide))

/-- Surjectivity of the $5$-adic quartic tame power symbol onto the $4$-element group
$\mu_4(\kappa_{\mathbb{Z}_5})$. -/
theorem padicTamePowerSymbol_five_surjective :
    ∀ ζ : rootsOfUnity 4 (IsLocalRing.ResidueField ℤ_[5]),
      ∃ a b : ℚ_[5]ˣ, padicTamePowerSymbol 5 4 (by decide) a b = ζ :=
  @tamePowerSymbol_surjective ℤ_[5] ℚ_[5] _ _ _ _ _ _ (padicResidueFintype 5) 4 _
    (dvd_card_padicResidueFintype_sub_one (by decide))

/-- Surjectivity of `padicTamePowerK2Hom 5 4` from $K_2^{\mathrm{M}}(\mathbb{Q}_5)$ onto
$\mu_4(\kappa_{\mathbb{Z}_5})$. -/
theorem padicTamePowerK2Hom_five_surjective :
    Function.Surjective (padicTamePowerK2Hom 5 4 (by decide)) :=
  @tamePowerK2Hom_surjective ℤ_[5] ℚ_[5] _ _ _ _ _ _ (padicResidueFintype 5) 4 _
    (dvd_card_padicResidueFintype_sub_one (by decide))

/-- Concrete $5$-adic witness ($m = 4$): $(2, 5)_{\mathrm{tame}, 4} \in
\mu_4(\kappa_{\mathbb{Z}_5})$ has exact multiplicative order $4$. -/
theorem orderOf_padicTamePowerSymbol_two_five :
    orderOf (padicTamePowerSymbol 5 4 (by decide)
      (Units.mk0 (2 : ℚ_[5]) (by norm_num))
      (Units.mk0 (5 : ℚ_[5]) (by norm_num))) = 4 := by
  let e := (PadicInt.residueField (p := 5)).toMulEquiv.restrictRootsOfUnity 4
  rw [← MulEquiv.orderOf_eq e]
  have heval := restrictRootsOfUnity_padicTamePowerSymbol_intCast_prime 5 4 (by decide) 2
    (by norm_num) (by decide) (by decide)
  change orderOf (e _) = 4
  have harg : Units.mk0 (2 : ℚ_[5]) (by norm_num) =
      Units.mk0 ((2 : ℤ) : ℚ_[5]) (by norm_num) := Units.ext (by norm_num)
  have hparg : Units.mk0 (5 : ℚ_[5]) (by norm_num) =
      Units.mk0 ((5 : ℕ) : ℚ_[5]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime 5).ne_zero) :=
    Units.ext (by norm_num)
  have hmod : Units.mk0 ((2 : ℤ) : ZMod 5) (by decide) =
      Units.mk0 (2 : ZMod 5) (by decide) := Units.ext rfl
  rw [harg, hparg, heval, hmod]
  exact orderOf_finiteFieldPowerResidueHom_two_zmod_five

/-- Non-$2$-torsion witness in $K_2^{\mathrm{M}}(\mathbb{Q}_5)$: the element $2 \cdot \{2, 5\}$ is
nonzero in `MilnorKTheory.MilnorKGroup ℚ_[5] 2`, detected by `orderOf (2, 5)_{tame, 4} = 4`. -/
theorem two_nsmul_symbol₂_two_five_ne_zero :
    2 • MilnorKTheory.symbol₂
      (Units.mk0 (2 : ℚ_[5]) (by norm_num))
      (Units.mk0 (5 : ℚ_[5]) (by norm_num)) ≠ 0 := by
  intro hzero
  set a : ℚ_[5]ˣ := Units.mk0 (2 : ℚ_[5]) (by norm_num)
  set b : ℚ_[5]ˣ := Units.mk0 (5 : ℚ_[5]) (by norm_num)
  have hmap : padicTamePowerK2Hom 5 4 (by decide)
      (Multiplicative.ofAdd (2 • MilnorKTheory.symbol₂ a b)) = 1 := by
    rw [hzero, ofAdd_zero, map_one]
  rw [ofAdd_nsmul, map_pow, padicTamePowerK2Hom_ofAdd_symbol₂] at hmap
  have hdvd : 4 ∣ 2 := by
    rw [← orderOf_padicTamePowerSymbol_two_five]
    exact orderOf_dvd_iff_pow_eq_one.mpr hmap
  revert hdvd
  decide

/-- Concrete $7$-adic witness ($m = 3$): $(3, 7)_{\mathrm{tame}, 3} \in
\mu_3(\kappa_{\mathbb{Z}_7})$ has exact multiplicative order $3$. -/
theorem orderOf_padicTamePowerSymbol_three_seven :
    orderOf (padicTamePowerSymbol 7 3 (by decide)
      (Units.mk0 (3 : ℚ_[7]) (by norm_num))
      (Units.mk0 (7 : ℚ_[7]) (by norm_num))) = 3 := by
  let e := (PadicInt.residueField (p := 7)).toMulEquiv.restrictRootsOfUnity 3
  rw [← MulEquiv.orderOf_eq e]
  have heval := restrictRootsOfUnity_padicTamePowerSymbol_intCast_prime 7 3 (by decide) 3
    (by norm_num) (by decide) (by decide)
  change orderOf (e _) = 3
  have harg : Units.mk0 (3 : ℚ_[7]) (by norm_num) =
      Units.mk0 ((3 : ℤ) : ℚ_[7]) (by norm_num) := Units.ext (by norm_num)
  have hparg : Units.mk0 (7 : ℚ_[7]) (by norm_num) =
      Units.mk0 ((7 : ℕ) : ℚ_[7]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime 7).ne_zero) :=
    Units.ext (by norm_num)
  have hmod : Units.mk0 ((3 : ℤ) : ZMod 7) (by decide) =
      Units.mk0 (3 : ZMod 7) (by decide) := Units.ext rfl
  rw [harg, hparg, heval, hmod]
  exact orderOf_finiteFieldPowerResidueHom_three_zmod_seven

/-- Concrete $3$-adic witness ($m = 2$): $(-1, 3)_{\mathrm{tame}, 2} \in
\mu_2(\kappa_{\mathbb{Z}_3})$ has exact multiplicative order $2$. -/
theorem orderOf_padicTamePowerSymbol_neg_one_three :
    orderOf (padicTamePowerSymbol 3 2 (by decide)
      (-1 : ℚ_[3]ˣ)
      (Units.mk0 (3 : ℚ_[3]) (by norm_num))) = 2 := by
  let e := (PadicInt.residueField (p := 3)).toMulEquiv.restrictRootsOfUnity 2
  rw [← MulEquiv.orderOf_eq e]
  have heval := restrictRootsOfUnity_padicTamePowerSymbol_intCast_prime 3 2 (by decide) (-1)
    (by norm_num) (by decide) (by decide)
  change orderOf (e _) = 2
  have harg : (-1 : ℚ_[3]ˣ) = Units.mk0 ((-1 : ℤ) : ℚ_[3]) (by norm_num) :=
    Units.ext (by norm_num)
  have hparg : Units.mk0 (3 : ℚ_[3]) (by norm_num) =
      Units.mk0 ((3 : ℕ) : ℚ_[3]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime 3).ne_zero) :=
    Units.ext (by norm_num)
  have hmod : Units.mk0 ((-1 : ℤ) : ZMod 3) (by decide) = (-1 : (ZMod 3)ˣ) :=
    Units.ext (by decide)
  rw [harg, hparg, heval, hmod]
  exact orderOf_finiteFieldPowerResidueHom_neg_one_zmod_three

/-- Sharpness of $m \mid |F| - 1$: for $m = 3$ and $F = \mathbb{Z}/5\mathbb{Z}$, $3 \nmid 5 - 1$. -/
theorem not_three_dvd_card_zmod_five_sub_one :
    ¬ 3 ∣ Fintype.card (ZMod 5) - 1 := by
  rw [ZMod.card]
  decide

/-- Sharpness witness ($m = 3, F = \mathbb{Z}/5\mathbb{Z}$): when $3 \nmid |\mathbb{F}_5| - 1$, the
cubing map $x \mapsto x^3$ is a group automorphism (bijection) of $(\mathbb{Z}/5\mathbb{Z})^\times$.
-/
theorem bijective_powMonoidHom_three_zmod_five :
    Function.Bijective (powMonoidHom 3 : (ZMod 5)ˣ →* (ZMod 5)ˣ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨powMonoidHom 3, fun u ↦ ?_, fun u ↦ ?_⟩
  · revert u
    decide
  · revert u
    decide

/-- Sharpness witness ($m = 3, F = \mathbb{Z}/5\mathbb{Z}$): because $3 \nmid 5 - 1$, the subgroup
$\mu_3(\mathbb{Z}/5\mathbb{Z})$ of cube roots of unity is trivial (`Subsingleton`). -/
theorem subsingleton_rootsOfUnity_three_zmod_five :
    Subsingleton (rootsOfUnity 3 (ZMod 5)) := by
  refine ⟨fun ζ₁ ζ₂ ↦ ?_⟩
  have h1 : ζ₁ = 1 := by
    apply Subtype.ext
    exact bijective_powMonoidHom_three_zmod_five.1
      (by change (ζ₁ : (ZMod 5)ˣ) ^ 3 = (1 : (ZMod 5)ˣ) ^ 3
          rw [ζ₁.2, one_pow])
  have h2 : ζ₂ = 1 := by
    apply Subtype.ext
    exact bijective_powMonoidHom_three_zmod_five.1
      (by change (ζ₂ : (ZMod 5)ˣ) ^ 3 = (1 : (ZMod 5)ˣ) ^ 3
          rw [ζ₂.2, one_pow])
  exact h1.trans h2.symm

/-- Explicit cardinality witness for sharpness: $|\mu_3(\mathbb{Z}/5\mathbb{Z})| = 1 \ne 3$. -/
theorem natCard_rootsOfUnity_three_zmod_five :
    Nat.card (rootsOfUnity 3 (ZMod 5)) = 1 := by
  have _ : Subsingleton (rootsOfUnity 3 (ZMod 5)) :=
    subsingleton_rootsOfUnity_three_zmod_five
  exact Nat.card_unique

end ConcreteWitnesses

end NumberTheory.KTheory.TamePowerSymbol
