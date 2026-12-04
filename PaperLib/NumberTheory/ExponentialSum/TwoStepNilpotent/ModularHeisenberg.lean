module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Arithmetic Heisenberg Quotients, Chinese Remainder Decomposition, and Nilmanifold Phases

For an associative unital ring $R$, the coordinatewise map `TauCeti.HeisenbergGroup.map` makes the
Heisenberg group $H(R)$ functorial in ring homomorphisms. Extending this functoriality to ring
isomorphisms and direct products yields the Chinese Remainder Theorem isomorphism
$
  H(\mathbb{Z}/mn\mathbb{Z}) \;\simeq^*\; H(\mathbb{Z}/m\mathbb{Z}) \times H(\mathbb{Z}/n\mathbb{Z})
$
for coprime natural numbers $m, n$, together with the exact cardinality formula
$|H(\mathbb{Z}/N\mathbb{Z})| = N^3$ and the odd-versus-dyadic exponent dichotomy:
$H(\mathbb{Z}/n\mathbb{Z})$ satisfies $g^n = 1$ for every odd $n \in \mathbb{N}$ (hence has
exponent $p$ for every odd prime $p$), whereas $H(\mathbb{Z}/2\mathbb{Z})$ has an element
$(1, 1, 0)$ of order $4$ and group exponent $4$.

Over the integers, the kernel of reduction $H(\mathbb{Z}) \to H(\mathbb{Z}/N\mathbb{Z})$ defines
the principal congruence subgroup $\Gamma(N) \trianglelefteq H(\mathbb{Z})$ of elements with all
three coordinates divisible by $N$, with quotient $H(\mathbb{Z}) / \Gamma(N) \simeq^*
H(\mathbb{Z}/N\mathbb{Z})$ of index $N^3$. Over any ordered ring $R$ equipped with a `FloorRing R`
structure (such as $\mathbb{Q}$ or $\mathbb{R}$), every $g \in H(R)$ admits a unique Malcev
fundamental domain factorization
$
  g \;=\; H(\iota)(\Lambda(g)) \cdot \mathcal{F}(g),
  \qquad \Lambda(g) \in H(\mathbb{Z}),\; \mathcal{F}(g) \in [0, 1)_R^3,
$
characterizing left $H(\mathbb{Z})$-orbits on the nilmanifold $H(\mathbb{Z}) \backslash H(R)$ and
realizing every quadratic Weyl polynomial phase $\bigl\{\frac{n(n - 1)}{2}\alpha + n\beta +
\delta\bigr\}$ along the vertical coordinate of the nilmanifold orbit $n \mapsto
\mathcal{F}((\alpha, 1, \beta)^n (0, 0, \delta))$.

## Main declarations

- `PaperLib.HeisenbergGroup.mapEquiv`, `PaperLib.HeisenbergGroup.prodMulEquiv`,
  `PaperLib.HeisenbergGroup.chineseRemainder`: ring-isomorphism functoriality, product
  decomposition, and Chinese Remainder Theorem isomorphism for modular Heisenberg groups.
- `PaperLib.HeisenbergGroup.card_zmod`, `PaperLib.HeisenbergGroup.fintypeCard_zmod`: cardinalities
  of $H(\mathbb{Z}/N\mathbb{Z})$.
- `PaperLib.HeisenbergGroup.pow_char_eq_one_of_odd`,
  `PaperLib.HeisenbergGroup.pow_eq_one_of_odd_zmod`,
  `PaperLib.HeisenbergGroup.exponent_zmod_of_odd_prime`,
  `PaperLib.HeisenbergGroup.orderOf_mk_one_one_zero_zmod_two`,
  `PaperLib.HeisenbergGroup.pow_four_zmod_two_eq_one`,
  `PaperLib.HeisenbergGroup.exponent_zmod_two`: odd-characteristic $n$-th power triviality and the
  odd-prime versus dyadic ($p = 2$) group exponent dichotomy.
- `PaperLib.HeisenbergGroup.congruenceSubgroup`,
  `PaperLib.HeisenbergGroup.mem_congruenceSubgroup_iff`,
  `PaperLib.HeisenbergGroup.quotientCongruenceSubgroupMulEquiv`,
  `PaperLib.HeisenbergGroup.index_congruenceSubgroup`: principal congruence subgroups
  $\Gamma(N) \trianglelefteq H(\mathbb{Z})$, divisibility characterization, modular quotient
  isomorphism, and index $N^3$.
- `PaperLib.HeisenbergGroup.zpow_mk`: explicit integer-power formula for $g^n$ ($n \in \mathbb{Z}$)
  in $H(R)$ over any ring $R$.
- `PaperLib.HeisenbergGroup.heisenbergFloor`, `PaperLib.HeisenbergGroup.heisenbergFract`,
  `PaperLib.HeisenbergGroup.IsInFundamentalDomain`,
  `PaperLib.HeisenbergGroup.existsUnique_mul_isInFundamentalDomain`,
  `PaperLib.HeisenbergGroup.heisenbergFract_eq_iff`,
  `PaperLib.HeisenbergGroup.heisenbergFract_quadraticOrbit_z`: Malcev fundamental domain
  factorization, left $H(\mathbb{Z})$-orbit invariance, and quadratic Weyl polynomial phase
  realization.

## References

- Terence Tao, *Higher Order Fourier Analysis*, American Mathematical Society, 2012,
  DOI `10.1090/gsm/142`.
- Louis Auslander and Richard Tolimieri, *Abelian Harmonic Analysis, Theta Functions and Function
  Algebras on a Nilmanifold*, Springer, 1975, DOI `10.1007/bfb0069850`.
- Ben Green and Terence Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*,
  Annals of Mathematics (2012), DOI `10.4007/annals.2012.175.2.2`.
- Roger Howe, *On the role of the Heisenberg group in harmonic analysis*, Bulletin of the American
  Mathematical Society (1980), DOI `10.1090/s0273-0979-1980-14825-9`.
-/

public section

namespace PaperLib

namespace HeisenbergGroup

open TauCeti (HeisenbergGroup)
open TauCeti.HeisenbergGroup

/-! ### Product Functoriality and Chinese Remainder Theorem -/

section ProductAndCRT

/-- A ring isomorphism $e : R \simeq^{+*} S$ induces a multiplicative group isomorphism
$H(e) : H(R) \simeq^* H(S)$ acting coordinatewise via `TauCeti.HeisenbergGroup.map`. -/
def mapEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    HeisenbergGroup R ≃* HeisenbergGroup S where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv a := by ext <;> simp
  right_inv b := by ext <;> simp
  map_mul' := (map e.toRingHom).map_mul

/-- Explicit coercion formula identifying `PaperLib.HeisenbergGroup.mapEquiv e` with
`TauCeti.HeisenbergGroup.map e.toRingHom`. -/
theorem mapEquiv_def {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    (mapEquiv e : HeisenbergGroup R → HeisenbergGroup S) = map e.toRingHom :=
  by rfl

/-- Coordinatewise evaluation formula for `PaperLib.HeisenbergGroup.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (a : HeisenbergGroup R) :
    mapEquiv e a = ⟨e a.x, e a.y, e a.z⟩ := by
  change map e.toRingHom a = ⟨e a.x, e a.y, e a.z⟩
  rw [map_apply]
  rfl

/-- Compatibility of `PaperLib.HeisenbergGroup.mapEquiv` with ring-isomorphism inversion. -/
@[simp, grind =]
theorem mapEquiv_symm {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    (mapEquiv e).symm = mapEquiv e.symm :=
  by rfl

/-- Compatibility of `PaperLib.HeisenbergGroup.mapEquiv` with the identity ring isomorphism. -/
@[simp]
theorem mapEquiv_refl (R : Type*) [Ring R] :
    mapEquiv (RingEquiv.refl R) = MulEquiv.refl (HeisenbergGroup R) := by
  ext <;> simp

/-- Compatibility of `PaperLib.HeisenbergGroup.mapEquiv` with composition of ring isomorphisms. -/
@[simp]
theorem mapEquiv_trans {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext <;> simp

/-- Canonical multiplicative group isomorphism $H(R \times S) \simeq^* H(R) \times H(S)$ over any
pair of rings $R$ and $S$. -/
def prodMulEquiv (R S : Type*) [Ring R] [Ring S] :
    HeisenbergGroup (R × S) ≃* HeisenbergGroup R × HeisenbergGroup S where
  toFun a := (⟨a.x.1, a.y.1, a.z.1⟩, ⟨a.x.2, a.y.2, a.z.2⟩)
  invFun p := ⟨(p.1.x, p.2.x), (p.1.y, p.2.y), (p.1.z, p.2.z)⟩
  left_inv a := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' a b := by ext <;> rfl

/-- Function-level formula for `PaperLib.HeisenbergGroup.prodMulEquiv`. -/
theorem prodMulEquiv_def (R S : Type*) [Ring R] [Ring S] :
    (prodMulEquiv R S : HeisenbergGroup (R × S) → HeisenbergGroup R × HeisenbergGroup S) =
      fun a ↦ (⟨a.x.1, a.y.1, a.z.1⟩, ⟨a.x.2, a.y.2, a.z.2⟩) :=
  by rfl

/-- Applying `PaperLib.HeisenbergGroup.prodMulEquiv` projects each coordinate to $H(R)$ and
$H(S)$. -/
@[simp, grind =]
theorem prodMulEquiv_apply {R S : Type*} [Ring R] [Ring S] (a : HeisenbergGroup (R × S)) :
    prodMulEquiv R S a = (⟨a.x.1, a.y.1, a.z.1⟩, ⟨a.x.2, a.y.2, a.z.2⟩) :=
  by rfl

/-- Applying `(PaperLib.HeisenbergGroup.prodMulEquiv R S).symm` pairs coordinates from $H(R)$ and
$H(S)$. -/
@[simp, grind =]
theorem prodMulEquiv_symm_apply {R S : Type*} [Ring R] [Ring S]
    (p : HeisenbergGroup R × HeisenbergGroup S) :
    (prodMulEquiv R S).symm p = ⟨(p.1.x, p.2.x), (p.1.y, p.2.y), (p.1.z, p.2.z)⟩ :=
  by rfl

/-- **Chinese Remainder Theorem for modular Heisenberg groups**: for coprime natural numbers
$m$ and $n$, reduction modulo $m$ and modulo $n$ induces a canonical group isomorphism
$H(\mathbb{Z}/mn\mathbb{Z}) \simeq^* H(\mathbb{Z}/m\mathbb{Z}) \times H(\mathbb{Z}/n\mathbb{Z})$. -/
def chineseRemainder {m n : ℕ} (h : m.Coprime n) :
    HeisenbergGroup (ZMod (m * n)) ≃* HeisenbergGroup (ZMod m) × HeisenbergGroup (ZMod n) :=
  (mapEquiv (ZMod.chineseRemainder h)).trans (prodMulEquiv (ZMod m) (ZMod n))

/-- Explicit factorization of `PaperLib.HeisenbergGroup.chineseRemainder` through
`ZMod.chineseRemainder` and `PaperLib.HeisenbergGroup.prodMulEquiv`. -/
theorem chineseRemainder_def {m n : ℕ} (h : m.Coprime n) :
    chineseRemainder h =
      (mapEquiv (ZMod.chineseRemainder h)).trans (prodMulEquiv (ZMod m) (ZMod n)) :=
  by rfl

/-- The first component of `PaperLib.HeisenbergGroup.chineseRemainder` is reduction modulo $m$. -/
@[simp, grind =]
theorem fst_chineseRemainder_apply {m n : ℕ} (h : m.Coprime n)
    (a : HeisenbergGroup (ZMod (m * n))) :
    (chineseRemainder h a).1 = map (ZMod.castHom (dvd_mul_right m n) (ZMod m)) a := by
  rw [chineseRemainder_def]
  ext <;> simp only [prodMulEquiv_apply, MulEquiv.trans_apply, mapEquiv_apply,
    ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
    Prod.fst_zmod_cast, Prod.snd_zmod_cast, map_apply]

/-- The second component of `PaperLib.HeisenbergGroup.chineseRemainder` is reduction modulo $n$. -/
@[simp, grind =]
theorem snd_chineseRemainder_apply {m n : ℕ} (h : m.Coprime n)
    (a : HeisenbergGroup (ZMod (m * n))) :
    (chineseRemainder h a).2 = map (ZMod.castHom (dvd_mul_left n m) (ZMod n)) a := by
  rw [chineseRemainder_def]
  ext <;> simp only [prodMulEquiv_apply, MulEquiv.trans_apply, mapEquiv_apply,
    ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
    Prod.fst_zmod_cast, Prod.snd_zmod_cast, map_apply]

/-- For every natural number $N \in \mathbb{N}$ (including $N = 0$, where $\mathbb{Z}/0\mathbb{Z} =
\mathbb{Z}$ has `Nat.card` equal to $0 = 0^3$), `Nat.card (HeisenbergGroup (ZMod N)) = N ^ 3`. -/
@[simp]
theorem card_zmod (N : ℕ) : Nat.card (HeisenbergGroup (ZMod N)) = N ^ 3 := by
  rw [card_eq, Nat.card_zmod]

/-- For every nonzero natural number $N$, the finite modular Heisenberg group
$H(\mathbb{Z}/N\mathbb{Z})$ has cardinality $N^3$. -/
@[simp]
theorem fintypeCard_zmod (N : ℕ) [NeZero N] : Fintype.card (HeisenbergGroup (ZMod N)) = N ^ 3 := by
  rw [← Nat.card_eq_fintype_card, card_zmod]

end ProductAndCRT

/-! ### Odd versus Dyadic Exponent Dichotomy -/

section ExponentDichotomy

/-- Over any ring $R$ of odd characteristic $n$, every element $g \in H(R)$ satisfies $g^n = 1$. -/
theorem pow_char_eq_one_of_odd {R : Type*} [Ring R] (n : ℕ) [CharP R n] (hn : Odd n)
    (g : HeisenbergGroup R) : g ^ n = 1 := by
  obtain ⟨k, hk⟩ := hn
  have hchoose : (2 * k + 1).choose 2 = (2 * k + 1) * k := by
    rw [Nat.choose_two_right]
    have hmul : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      change (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k)
      ring
    rw [hmul, Nat.mul_div_cancel_left _ two_pos]
  have hchoose' : n.choose 2 = n * k := by rw [hk, hchoose]
  rw [pow_eq, hchoose']
  ext <;> simp [nsmul_eq_mul, CharP.cast_eq_zero]

/-- For every odd natural number $n \in \mathbb{N}$, every element of $H(\mathbb{Z}/n\mathbb{Z})$
satisfies $g^n = 1$. -/
theorem pow_eq_one_of_odd_zmod {n : ℕ} (hn : Odd n) (g : HeisenbergGroup (ZMod n)) :
    g ^ n = 1 :=
  pow_char_eq_one_of_odd n hn g

/-- For every odd prime $p$, the modular Heisenberg group $H(\mathbb{Z}/p\mathbb{Z})$ has group
exponent $p$. -/
@[simp]
theorem exponent_zmod_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Monoid.exponent (HeisenbergGroup (ZMod p)) = p := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdvd : Monoid.exponent (HeisenbergGroup (ZMod p)) ∣ p :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (pow_eq_one_of_odd_zmod hodd)
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exfalso
    have : Fact p.Prime := ⟨hp⟩
    have hsub : Subsingleton (HeisenbergGroup (ZMod p)) := Monoid.exp_eq_one_iff.mp h1
    have hne : (⟨1, 0, 0⟩ : HeisenbergGroup (ZMod p)) ≠ 1 := by
      intro h
      exact one_ne_zero (congrArg HeisenbergGroup.x h)
    exact hne (Subsingleton.elim _ _)
  · exact hp_eq

/-- Every element $g \in H(\mathbb{Z}/2\mathbb{Z})$ satisfies $g^4 = 1$. -/
theorem pow_four_zmod_two_eq_one (g : HeisenbergGroup (ZMod 2)) : g ^ 4 = 1 := by
  have h4 : (4 : ZMod 2) = 0 := by decide
  have h6 : (((4 : ℕ).choose 2 : ℕ) : ZMod 2) = 0 := by decide
  rw [pow_eq]
  ext <;> simp [nsmul_eq_mul, h4, h6]

/-- At the dyadic prime $p = 2$, the element $(1, 1, 0) \in H(\mathbb{Z}/2\mathbb{Z})$ has exact
order $4$. -/
theorem orderOf_mk_one_one_zero_zmod_two :
    orderOf (⟨1, 1, 0⟩ : HeisenbergGroup (ZMod 2)) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change orderOf (⟨1, 1, 0⟩ : HeisenbergGroup (ZMod 2)) = 2 ^ 2
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ (pow_four_zmod_two_eq_one _)
  intro h2
  have hz := congrArg HeisenbergGroup.z h2
  rw [pow_one, pow_eq] at hz
  simp only [nsmul_eq_mul, mul_zero, zero_add, Nat.choose_self, mul_one, one_z] at hz
  exact one_ne_zero hz

/-- At the dyadic prime $p = 2$, the modular Heisenberg group $H(\mathbb{Z}/2\mathbb{Z})$ has group
exponent $4$. -/
@[simp]
theorem exponent_zmod_two : Monoid.exponent (HeisenbergGroup (ZMod 2)) = 4 := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one pow_four_zmod_two_eq_one
  · rw [← orderOf_mk_one_one_zero_zmod_two]
    exact Monoid.order_dvd_exponent _

end ExponentDichotomy

/-! ### Principal Congruence Subgroups of `HeisenbergGroup ℤ` -/

section CongruenceSubgroups

/-- The **principal congruence subgroup** $\Gamma(N) \trianglelefteq H(\mathbb{Z})$ of level
$N \in \mathbb{N}$, defined as the kernel of canonical coordinatewise reduction
$H(\mathbb{Z}) \to H(\mathbb{Z}/N\mathbb{Z})$. -/
def congruenceSubgroup (N : ℕ) : Subgroup (HeisenbergGroup ℤ) :=
  (map (Int.castRingHom (ZMod N))).ker

/-- Explicit kernel formula for `PaperLib.HeisenbergGroup.congruenceSubgroup`. -/
theorem congruenceSubgroup_def (N : ℕ) :
    congruenceSubgroup N = (map (Int.castRingHom (ZMod N))).ker :=
  by rfl

/-- For every $N \in \mathbb{N}$, the principal congruence subgroup $\Gamma(N)$ is normal in
$H(\mathbb{Z})$. -/
instance normal_congruenceSubgroup (N : ℕ) : (congruenceSubgroup N).Normal := by
  rw [congruenceSubgroup_def]
  infer_instance

/-- An element $\gamma \in H(\mathbb{Z})$ belongs to the principal congruence subgroup $\Gamma(N)$
if and only if $N$ divides all three coordinates $\gamma_x, \gamma_y, \gamma_z$ in $\mathbb{Z}$. -/
@[grind =]
theorem mem_congruenceSubgroup_iff {N : ℕ} {γ : HeisenbergGroup ℤ} :
    γ ∈ congruenceSubgroup N ↔ (N : ℤ) ∣ γ.x ∧ (N : ℤ) ∣ γ.y ∧ (N : ℤ) ∣ γ.z := by
  rw [congruenceSubgroup_def, MonoidHom.mem_ker, HeisenbergGroup.ext_iff]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- First isomorphism theorem for the principal congruence subgroup: canonical reduction induces a
group isomorphism $H(\mathbb{Z}) / \Gamma(N) \simeq^* H(\mathbb{Z}/N\mathbb{Z})$. -/
noncomputable def quotientCongruenceSubgroupMulEquiv (N : ℕ) :
    HeisenbergGroup ℤ ⧸ congruenceSubgroup N ≃* HeisenbergGroup (ZMod N) :=
  QuotientGroup.quotientKerEquivOfSurjective (map (Int.castRingHom (ZMod N)))
    (map_surjective ZMod.intCast_surjective)

/-- Evaluating `PaperLib.HeisenbergGroup.quotientCongruenceSubgroupMulEquiv` on a coset
representative reduces its coordinates modulo $N$. -/
@[simp, grind =]
theorem quotientCongruenceSubgroupMulEquiv_mk (N : ℕ) (γ : HeisenbergGroup ℤ) :
    quotientCongruenceSubgroupMulEquiv N (QuotientGroup.mk γ) =
      map (Int.castRingHom (ZMod N)) γ :=
  by rfl

/-- For every $N \in \mathbb{N}$, the principal congruence subgroup $\Gamma(N)$ has index $N^3$ in
$H(\mathbb{Z})$ (with natural index $0 = 0^3$ at $N = 0$). -/
@[simp]
theorem index_congruenceSubgroup (N : ℕ) : (congruenceSubgroup N).index = N ^ 3 := by
  rw [Subgroup.index, Nat.card_congr (quotientCongruenceSubgroupMulEquiv N).toEquiv, card_zmod]

end CongruenceSubgroups

/-! ### Integer Power Formula in `HeisenbergGroup R` -/

section ZPow

private lemma ediv_two_step (m : ℤ) :
    (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
  have h : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by ring
  rw [h, Int.add_mul_ediv_left _ _ (by decide)]

private lemma ediv_two_pred (m : ℤ) :
    (m - 1) * (m - 1 - 1) / 2 = m * (m - 1) / 2 - (m - 1) := by
  have h : (m - 1) * (m - 1 - 1) = m * (m - 1) + 2 * (-(m - 1)) := by ring
  rw [h, Int.add_mul_ediv_left _ _ (by decide)]
  ring

/-- **Integral power formula for the Heisenberg group**: over any ring $R$, for every
$g \in H(R)$ and every integer $n \in \mathbb{Z}$,
$
  g^n \;=\; \bigl(n \cdot g_x,\; n \cdot g_y,\; n \cdot g_z + (n(n - 1)/2) \cdot (g_x g_y)\bigr).
$ -/
theorem zpow_mk {R : Type*} [Ring R] (g : HeisenbergGroup R) (n : ℤ) :
    g ^ n = ⟨n • g.x, n • g.y, n • g.z + (n * (n - 1) / 2) • (g.x * g.y)⟩ := by
  induction n using Int.induction_on with
  | zero => ext <;> simp
  | succ m ih =>
    have hm : ((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2 = (m : ℤ) * ((m : ℤ) - 1) / 2 + (m : ℤ) :=
      ediv_two_step m
    rw [zpow_add_one, ih, hm]
    ext <;> simp [zsmul_eq_mul, add_mul, mul_assoc]
    abel
  | pred m ih =>
    have hm : (-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2 =
        (-(m : ℤ)) * (-(m : ℤ) - 1) / 2 - (-(m : ℤ) - 1) :=
      ediv_two_pred (-(m : ℤ))
    have hmul : (-(m : ℤ)) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) := by ring
    rw [zpow_sub_one, ih, hm]
    ext
    · simp only [mul_x, inv_x, zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
        Int.cast_one, sub_mul, one_mul]
      abel
    · simp only [mul_y, inv_y, zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
        Int.cast_one, sub_mul, one_mul]
      abel
    · rw [hmul]
      simp only [mul_z, inv_z, inv_y, zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
        Int.cast_one, mul_neg, sub_mul, neg_mul, one_mul, mul_assoc]
      abel

/-- The $x$-coordinate of $g^n$ in `HeisenbergGroup R` is $n \cdot g_x$ for all
$n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem zpow_x {R : Type*} [Ring R] (g : HeisenbergGroup R) (n : ℤ) :
    (g ^ n).x = n • g.x := by
  rw [zpow_mk]

/-- The $y$-coordinate of $g^n$ in `HeisenbergGroup R` is $n \cdot g_y$ for all
$n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem zpow_y {R : Type*} [Ring R] (g : HeisenbergGroup R) (n : ℤ) :
    (g ^ n).y = n • g.y := by
  rw [zpow_mk]

/-- The $z$-coordinate of $g^n$ in `HeisenbergGroup R` is
$n \cdot g_z + (n(n - 1)/2) \cdot (g_x g_y)$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem zpow_z {R : Type*} [Ring R] (g : HeisenbergGroup R) (n : ℤ) :
    (g ^ n).z = n • g.z + (n * (n - 1) / 2) • (g.x * g.y) := by
  rw [zpow_mk]

end ZPow

/-! ### Malcev Fundamental Domain Factorization and Quadratic Weyl Phase Nilsequences -/

section MalcevDefs

variable {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]

/-- **Malcev lattice floor** $\Lambda : H(R) \to H(\mathbb{Z})$ on an ordered ring $R$ with integer
floor, sending $(x, y, z)$ to $(\lfloor x \rfloor, \lfloor y \rfloor, \lfloor z - \lfloor x \rfloor
\{y\} \rfloor)$. -/
def heisenbergFloor (g : HeisenbergGroup R) : HeisenbergGroup ℤ :=
  ⟨⌊g.x⌋, ⌊g.y⌋, ⌊g.z - ⌊g.x⌋ * Int.fract g.y⌋⟩

/-- Explicit triple formula for `PaperLib.HeisenbergGroup.heisenbergFloor`. -/
theorem heisenbergFloor_def (g : HeisenbergGroup R) :
    heisenbergFloor g = ⟨⌊g.x⌋, ⌊g.y⌋, ⌊g.z - ⌊g.x⌋ * Int.fract g.y⌋⟩ :=
  by rfl

/-- The $x$-coordinate of `heisenbergFloor g` is $\lfloor g_x \rfloor$. -/
@[simp, grind =]
theorem heisenbergFloor_x (g : HeisenbergGroup R) : (heisenbergFloor g).x = ⌊g.x⌋ :=
  by rfl

/-- The $y$-coordinate of `heisenbergFloor g` is $\lfloor g_y \rfloor$. -/
@[simp, grind =]
theorem heisenbergFloor_y (g : HeisenbergGroup R) : (heisenbergFloor g).y = ⌊g.y⌋ :=
  by rfl

/-- The $z$-coordinate of `heisenbergFloor g` is
$\lfloor g_z - \lfloor g_x \rfloor \{g_y\} \rfloor$. -/
@[simp, grind =]
theorem heisenbergFloor_z (g : HeisenbergGroup R) :
    (heisenbergFloor g).z = ⌊g.z - ⌊g.x⌋ * Int.fract g.y⌋ :=
  by rfl

/-- **Malcev fundamental domain fractional part** $\mathcal{F} : H(R) \to H(R)$, sending
$(x, y, z)$ to $(\{x\}, \{y\}, \{z - \lfloor x \rfloor \{y\}\})$. -/
def heisenbergFract (g : HeisenbergGroup R) : HeisenbergGroup R :=
  ⟨Int.fract g.x, Int.fract g.y, Int.fract (g.z - ⌊g.x⌋ * Int.fract g.y)⟩

/-- Explicit triple formula for `PaperLib.HeisenbergGroup.heisenbergFract`. -/
theorem heisenbergFract_def (g : HeisenbergGroup R) :
    heisenbergFract g = ⟨Int.fract g.x, Int.fract g.y, Int.fract (g.z - ⌊g.x⌋ * Int.fract g.y)⟩ :=
  by rfl

/-- The $x$-coordinate of `heisenbergFract g` is $\{g_x\}$. -/
@[simp, grind =]
theorem heisenbergFract_x (g : HeisenbergGroup R) : (heisenbergFract g).x = Int.fract g.x :=
  by rfl

/-- The $y$-coordinate of `heisenbergFract g` is $\{g_y\}$. -/
@[simp, grind =]
theorem heisenbergFract_y (g : HeisenbergGroup R) : (heisenbergFract g).y = Int.fract g.y :=
  by rfl

/-- The $z$-coordinate of `heisenbergFract g` is $\{g_z - \lfloor g_x \rfloor \{g_y\}\}$. -/
@[simp, grind =]
theorem heisenbergFract_z (g : HeisenbergGroup R) :
    (heisenbergFract g).z = Int.fract (g.z - ⌊g.x⌋ * Int.fract g.y) :=
  by rfl

/-- Malcev factorization identity: every $g \in H(R)$ equals
$H(\iota)(\Lambda(g)) \cdot \mathcal{F}(g)$, where $\iota : \mathbb{Z} \to R$ is the canonical
integer cast homomorphism. -/
theorem map_intCast_heisenbergFloor_mul_heisenbergFract (g : HeisenbergGroup R) :
    map (Int.castRingHom R) (heisenbergFloor g) * heisenbergFract g = g := by
  ext
  · simp only [mul_x, map_apply, heisenbergFloor_x, heisenbergFract_x, Int.coe_castRingHom]
    exact Int.floor_add_fract g.x
  · simp only [mul_y, map_apply, heisenbergFloor_y, heisenbergFract_y, Int.coe_castRingHom]
    exact Int.floor_add_fract g.y
  · simp only [mul_z, map_apply, heisenbergFloor_x, heisenbergFloor_z, heisenbergFract_y,
      heisenbergFract_z, Int.coe_castRingHom]
    calc
      (⌊g.z - ⌊g.x⌋ * Int.fract g.y⌋ : R) +
          Int.fract (g.z - ⌊g.x⌋ * Int.fract g.y) + ⌊g.x⌋ * Int.fract g.y
          = (g.z - ⌊g.x⌋ * Int.fract g.y) + ⌊g.x⌋ * Int.fract g.y := by
            rw [Int.floor_add_fract]
      _ = g.z := sub_add_cancel _ _

/-- **Quadratic Weyl polynomial phase realization**: along the Heisenberg orbit
$n \mapsto (\alpha, 1, \beta)^n \cdot (0, 0, \delta)$ ($n \in \mathbb{Z}$), the vertical coordinate
of the Malcev fractional part equals $\bigl\{\frac{n(n - 1)}{2}\alpha + n\beta + \delta\bigr\}$. -/
theorem heisenbergFract_quadraticOrbit_z (α β δ : R) (n : ℤ) :
    (heisenbergFract ((⟨α, 1, β⟩ : HeisenbergGroup R) ^ n * ⟨0, 0, δ⟩)).z =
      Int.fract (((n * (n - 1) / 2 : ℤ) : R) * α + (n : R) * β + δ) := by
  rw [heisenbergFract_z]
  simp only [mul_x, mul_y, mul_z, zpow_x, zpow_y, zpow_z, add_zero, mul_zero, mul_one,
    zsmul_eq_mul, Int.fract_intCast, sub_zero]
  congr 1
  abel

end MalcevDefs

section FundamentalDomainPred

variable {R : Type*} [Ring R] [LinearOrder R]

/-- Predicate asserting that $f \in H(R)$ lies in the half-open Malcev fundamental cube
$[0, 1)_R^3$. -/
def IsInFundamentalDomain (f : HeisenbergGroup R) : Prop :=
  f.x ∈ Set.Ico (0 : R) 1 ∧ f.y ∈ Set.Ico (0 : R) 1 ∧ f.z ∈ Set.Ico (0 : R) 1

/-- Unfolding equivalence for `PaperLib.HeisenbergGroup.IsInFundamentalDomain`. -/
@[grind =]
theorem isInFundamentalDomain_iff (f : HeisenbergGroup R) :
    IsInFundamentalDomain f ↔
      f.x ∈ Set.Ico (0 : R) 1 ∧ f.y ∈ Set.Ico (0 : R) 1 ∧ f.z ∈ Set.Ico (0 : R) 1 :=
  by rfl

/-- In any linearly ordered ring $R$, the element $(1, 0, 0) \in H(R)$ lies outside the fundamental
domain $[0, 1)_R^3$. -/
theorem not_isInFundamentalDomain_mk_one_zero_zero :
    ¬ IsInFundamentalDomain (⟨1, 0, 0⟩ : HeisenbergGroup R) := by
  rw [isInFundamentalDomain_iff]
  rintro ⟨⟨_, hlt⟩, _, _⟩
  exact lt_irrefl (1 : R) hlt

end FundamentalDomainPred

section MalcevUniqueness

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R] [FloorRing R]

/-- For every $g \in H(R)$, the Malcev fractional part $\mathcal{F}(g)$ belongs to the fundamental
domain $[0, 1)_R^3$. -/
theorem heisenbergFract_isInFundamentalDomain (g : HeisenbergGroup R) :
    IsInFundamentalDomain (heisenbergFract g) :=
  ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
   ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
   ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- Uniqueness of the Malcev fundamental domain decomposition: if $g = H(\iota)(\gamma) \cdot f$
with $\gamma \in H(\mathbb{Z})$ and $f \in [0, 1)_R^3$, then $\gamma = \Lambda(g)$ and
$f = \mathcal{F}(g)$. -/
theorem eq_heisenbergFloor_and_heisenbergFract_of_mul_isInFundamentalDomain
    {γ : HeisenbergGroup ℤ} {f g : HeisenbergGroup R}
    (hf : IsInFundamentalDomain f)
    (hmul : map (Int.castRingHom R) γ * f = g) :
    γ = heisenbergFloor g ∧ f = heisenbergFract g := by
  obtain ⟨hfx, hfy, hfz⟩ := hf
  have hx_eq : (γ.x : R) + f.x = g.x := by
    simpa using congrArg HeisenbergGroup.x hmul
  have hy_eq : (γ.y : R) + f.y = g.y := by
    simpa using congrArg HeisenbergGroup.y hmul
  have hz_eq : (γ.z : R) + f.z + (γ.x : R) * f.y = g.z := by
    simpa using congrArg HeisenbergGroup.z hmul
  have hγx : γ.x = ⌊g.x⌋ := by
    rw [← hx_eq, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hfx, add_zero]
  have hγy : γ.y = ⌊g.y⌋ := by
    rw [← hy_eq, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hfy, add_zero]
  have hfx_eq : f.x = Int.fract g.x := by
    rw [← hx_eq, Int.fract_intCast_add, Int.fract_eq_self.mpr hfx]
  have hfy_eq : f.y = Int.fract g.y := by
    rw [← hy_eq, Int.fract_intCast_add, Int.fract_eq_self.mpr hfy]
  have hw_eq : (γ.z : R) + f.z = g.z - ⌊g.x⌋ * Int.fract g.y := by
    rw [← hγx, ← hfy_eq, ← hz_eq]
    abel
  have hγz : γ.z = ⌊g.z - ⌊g.x⌋ * Int.fract g.y⌋ := by
    rw [← hw_eq, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hfz, add_zero]
  have hfz_eq : f.z = Int.fract (g.z - ⌊g.x⌋ * Int.fract g.y) := by
    rw [← hw_eq, Int.fract_intCast_add, Int.fract_eq_self.mpr hfz]
  exact ⟨HeisenbergGroup.ext hγx hγy hγz, HeisenbergGroup.ext hfx_eq hfy_eq hfz_eq⟩

/-- **Existence and uniqueness of the Malcev fundamental domain factorization**: every
$g \in H(R)$ admits a unique pair $(\gamma, f) \in H(\mathbb{Z}) \times H(R)$ with
$f \in [0, 1)_R^3$ and $H(\iota)(\gamma) \cdot f = g$. -/
theorem existsUnique_mul_isInFundamentalDomain (g : HeisenbergGroup R) :
    ∃! p : HeisenbergGroup ℤ × HeisenbergGroup R,
      IsInFundamentalDomain p.2 ∧ map (Int.castRingHom R) p.1 * p.2 = g := by
  refine ⟨(heisenbergFloor g, heisenbergFract g),
    ⟨heisenbergFract_isInFundamentalDomain g,
     map_intCast_heisenbergFloor_mul_heisenbergFract g⟩, ?_⟩
  rintro ⟨γ, f⟩ ⟨hf, hmul⟩
  obtain ⟨rfl, rfl⟩ := eq_heisenbergFloor_and_heisenbergFract_of_mul_isInFundamentalDomain hf hmul
  rfl

/-- Left $H(\mathbb{Z})$-invariance of the Malcev fractional part $\mathcal{F}$ along
`TauCeti.HeisenbergGroup.map (Int.castRingHom R)`. -/
@[grind =]
theorem heisenbergFract_map_intCast_mul (γ : HeisenbergGroup ℤ) (g : HeisenbergGroup R) :
    heisenbergFract (map (Int.castRingHom R) γ * g) = heisenbergFract g := by
  have hmul :
      map (Int.castRingHom R) (γ * heisenbergFloor g) * heisenbergFract g =
        map (Int.castRingHom R) γ * g := by
    rw [map_mul, mul_assoc, map_intCast_heisenbergFloor_mul_heisenbergFract]
  exact (eq_heisenbergFloor_and_heisenbergFract_of_mul_isInFundamentalDomain
    (heisenbergFract_isInFundamentalDomain g) hmul).2.symm

/-- Simp-normal-form left $H(\mathbb{Z})$-invariance of the Malcev fractional part $\mathcal{F}$ on
explicit integer-cast triples. -/
@[simp, grind =]
theorem heisenbergFract_mk_intCast_mul (x y z : ℤ) (g : HeisenbergGroup R) :
    heisenbergFract ((⟨x, y, z⟩ : HeisenbergGroup R) * g) = heisenbergFract g := by
  simpa using heisenbergFract_map_intCast_mul ⟨x, y, z⟩ g

/-- Two elements $g_1, g_2 \in H(R)$ have the same Malcev fractional part if and only if they lie
in the same left $H(\mathbb{Z})$-orbit. -/
theorem heisenbergFract_eq_iff (g₁ g₂ : HeisenbergGroup R) :
    heisenbergFract g₁ = heisenbergFract g₂ ↔
      ∃ γ : HeisenbergGroup ℤ, g₁ = map (Int.castRingHom R) γ * g₂ := by
  refine ⟨fun h ↦ ⟨heisenbergFloor g₁ * (heisenbergFloor g₂)⁻¹, ?_⟩, ?_⟩
  · calc
      g₁ = map (Int.castRingHom R) (heisenbergFloor g₁) * heisenbergFract g₁ :=
          (map_intCast_heisenbergFloor_mul_heisenbergFract g₁).symm
      _ = map (Int.castRingHom R) (heisenbergFloor g₁) * heisenbergFract g₂ := by rw [h]
      _ = map (Int.castRingHom R) (heisenbergFloor g₁) *
            ((map (Int.castRingHom R) (heisenbergFloor g₂))⁻¹ *
              (map (Int.castRingHom R) (heisenbergFloor g₂) * heisenbergFract g₂)) := by group
      _ = map (Int.castRingHom R) (heisenbergFloor g₁ * (heisenbergFloor g₂)⁻¹) * g₂ := by
          rw [map_intCast_heisenbergFloor_mul_heisenbergFract, map_mul, map_inv, mul_assoc]
  · rintro ⟨γ, rfl⟩
    exact heisenbergFract_map_intCast_mul γ g₂

end MalcevUniqueness

section FundamentalDomainWitnesses

/-- In any strictly linearly ordered ring $R$, the identity element $1 = (0, 0, 0) \in H(R)$ lies
in the fundamental domain $[0, 1)_R^3$. -/
theorem isInFundamentalDomain_one {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsInFundamentalDomain (1 : HeisenbergGroup R) := by
  rw [isInFundamentalDomain_iff]
  exact ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for
`PaperLib.HeisenbergGroup.IsInFundamentalDomain` on $H(\mathbb{Q})$. -/
private theorem exists_nontrivial_isInFundamentalDomain_witnesses :
    Nontrivial (HeisenbergGroup ℚ) ∧
      IsInFundamentalDomain (1 : HeisenbergGroup ℚ) ∧
      ¬ IsInFundamentalDomain (⟨1, 0, 0⟩ : HeisenbergGroup ℚ) :=
  ⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ one_ne_zero (congrArg HeisenbergGroup.x h)⟩,
   isInFundamentalDomain_one, not_isInFundamentalDomain_mk_one_zero_zero⟩

end FundamentalDomainWitnesses

end HeisenbergGroup

end PaperLib
