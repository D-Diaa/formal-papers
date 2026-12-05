module

public import PaperLib.Dynamics.Polynomial.RationalIterate
public import PaperLib.GroupTheory.GroupAction.TruncatedTree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.IntermediateField

import Mathlib.FieldTheory.Normal.Closure

/-!
# Iterated Galois Groups and Arboreal Representations of Rational Maps

Let $K$ be a field, let $(p, q) \in K[X]^2$ be a coprime rational map pair of formal degree $d$
(`Polynomial.IsRationalMapPair d p q`), and let $t$ be transcendental over $K$ in an extension
$L / K$. Writing $(p_n, q_n)$ for the $n$-th dehomogenized iterate pair (`Polynomial.iterateP`,
`Polynomial.iterateQ`), the $n$-th iterated preimage polynomial $F_n(X) := p_n(X) - t\,q_n(X)$
(`Polynomial.iteratedPreimagePoly`) governs the $n$-th preimage fiber of $t$ under $\phi = p/q$:

1. **Iterated preimage polynomials, degree $d^n$, and affine fibers**: nonvanishing, degree $d^n$,
   identification of `rootSet` with `Polynomial.iteratedPreimage`, finiteness of projective
   preimages of $t$, and transcendence over $K$ of every iterated preimage.
2. **Irreducibility, separability, and exact $d^n$ preimage count**: irreducibility over
   `RatFunc K` and $K(t)$ for $1 \le d^n$ via Gauss's lemma and bivariate swap; characteristic-free
   separability criterion `F_n.Separable ↔ p_n' ≠ 0 ∨ q_n' ≠ 0`; unconditional separability and
   `# f^{-n}(t) = d^n` in characteristic zero, for $p' \neq 0$, and for $X^d + c$ when
   $\mathrm{char}(K) \nmid d$.
3. **Preimage-tree parent map and regular $d$-ary branching**: Galois-equivariant parent map
   $z \mapsto p(z)/q(z)$, fiber divisibility $(p - w q) \mid F_{n+1}$, downward inheritance of
   splitting and separability, and exact $d$-element child fibers.
4. **Preimage-tree labelings, infinite preimage field, and arboreal Galois homomorphisms**:
   `Polynomial.PreimageTreeLabeling`, `Polynomial.TruncatedPreimageTreeLabeling`, the normal
   infinite preimage field `Polynomial.iteratedPreimageField`, and the arboreal representations
   `Polynomial.arborealGalHom : (E ≃ₐ[L] E) →* TreeAut (Fin d)` and
   `Polynomial.truncatedArborealGalHom : (E ≃ₐ[L] E) →* TruncatedTreeAut (Fin d) n`, with
   faithfulness, level-transitivity from irreducibility, and `TreeAut.truncHom` compatibility.
5. **Positive and sharpness witnesses**: $X^2 + 1$ over $\mathbb{Q}(t)$ and $\mathbb{F}_3(t)$, plus
   degree-$0$, non-coprime, and characteristic-$2$ sharpness counterexamples.

## Main declarations

* `Polynomial.iteratedPreimagePoly`, `Polynomial.iteratedPreimagePoly_ne_zero`,
  `Polynomial.natDegree_iteratedPreimagePoly`,
  `Polynomial.rootSet_iteratedPreimagePoly_eq_iteratedPreimage`,
  `Polynomial.transcendental_of_mem_rootSet_iteratedPreimagePoly`
* `Polynomial.irreducible_iteratedPreimagePoly_ratFunc`,
  `Polynomial.irreducible_iteratedPreimagePoly_adjoin`,
  `Polynomial.separable_iteratedPreimagePoly_iff`,
  `Polynomial.separable_iteratedPreimagePoly_of_charZero`,
  `Polynomial.separable_iteratedPreimagePoly_one_right_of_derivative_ne_zero`,
  `Polynomial.separable_iteratedPreimagePoly_X_pow_add_C`,
  `Polynomial.card_rootSet_iteratedPreimagePoly`, `Polynomial.card_iteratedPreimage_eq_pow`,
  `Polynomial.card_rootSet_iteratedPreimagePoly_of_charZero`,
  `Polynomial.card_rootSet_iteratedPreimagePoly_X_pow_add_C`
* `Polynomial.iteratedPreimageParent`, `Polynomial.iteratedPreimageParent_algEquiv`,
  `Polynomial.iteratedPreimageParent_eq_iff`, `Polynomial.iteratedPreimagePoly_one_dvd_map_succ`,
  `Polynomial.splits_iteratedPreimagePoly_of_succ`,
  `Polynomial.separable_iteratedPreimagePoly_of_succ`,
  `Polynomial.card_fiber_iteratedPreimageParent`
* `Polynomial.PreimageTreeLabeling`, `Polynomial.TruncatedPreimageTreeLabeling`,
  `Polynomial.nonempty_preimageTreeLabeling`, `Polynomial.nonempty_truncatedPreimageTreeLabeling`,
  `Polynomial.iteratedPreimageField`, `Polynomial.normal_iteratedPreimageField`,
  `Polynomial.arborealGalHom`, `Polynomial.truncatedArborealGalHom`,
  `Polynomial.truncHom_arborealGalHom`, `Polynomial.arborealGalHom_injective`,
  `Polynomial.truncatedArborealGalHom_injective`, `Polynomial.Gal.truncatedArborealHom`,
  `Polynomial.Gal.truncatedArborealHom_injective`,
  `Polynomial.isPretransitive_level_arborealGalHom_range`,
  `Polynomial.isPretransitive_bottom_truncatedArborealGalHom_range`,
  `Polynomial.Gal.truncHom_arborealGalHom_eq_restrict`
-/

@[expose] public section

open IntermediateField

namespace Polynomial

/-! ### 1. Iterated Preimage Polynomials, Degree, and Affine Fiber Identification -/

section IteratedPreimagePoly

variable {K L M : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- The $n$-th iterated preimage polynomial $p_n(X) - t\,q_n(X) \in L[X]$ associated to a pair
$(p, q) \in K[X]^2$ of formal degree $d$ and a target parameter $t \in L$. -/
noncomputable def iteratedPreimagePoly (d : ℕ) (p q : K[X]) (n : ℕ) (t : L) : L[X] :=
  (iterateP d p q n).map (algebraMap K L) - C t * (iterateQ d p q n).map (algebraMap K L)

/-- Definitional unfolding of `Polynomial.iteratedPreimagePoly`. -/
lemma iteratedPreimagePoly_def (d : ℕ) (p q : K[X]) (n : ℕ) (t : L) :
    iteratedPreimagePoly d p q n t =
      (iterateP d p q n).map (algebraMap K L) - C t * (iterateQ d p q n).map (algebraMap K L) :=
  rfl

/-- At level $n = 0$, the iterated preimage polynomial is $X - t$. -/
@[simp, grind =]
lemma iteratedPreimagePoly_zero (d : ℕ) (p q : K[X]) (t : L) :
    iteratedPreimagePoly d p q 0 t = X - C t := by simp [iteratedPreimagePoly_def]

/-- At level $n = 1$, when $\deg p, \deg q \le d$, `iteratedPreimagePoly` is $p(X) - t\,q(X)$. -/
lemma iteratedPreimagePoly_one {d : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (t : L) :
    iteratedPreimagePoly d p q 1 t = p.map (algebraMap K L) - C t * q.map (algebraMap K L) := by
  rw [iteratedPreimagePoly_def, iterateP_one hp, iterateQ_one p hq]

/-- For a polynomial map ($q = 1$) with $\deg p \le d$, `iteratedPreimagePoly` is
$p^{[n]}(X) - t$. -/
lemma iteratedPreimagePoly_one_right {d : ℕ} {p : K[X]} (hp : p.natDegree ≤ d) (n : ℕ) (t : L) :
    iteratedPreimagePoly d p 1 n t = (p.polyIterate n).map (algebraMap K L) - C t := by
  rw [iteratedPreimagePoly_def, iterateP_one_right hp, iterateQ_one_right,
    Polynomial.map_one, mul_one]

/-- Base change of `Polynomial.iteratedPreimagePoly` along an algebra homomorphism $L \to M$. -/
lemma map_iteratedPreimagePoly [CommRing M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (d : ℕ) (p q : K[X]) (n : ℕ) (t : L) :
    (iteratedPreimagePoly d p q n t).map (algebraMap L M) =
      iteratedPreimagePoly d p q n (algebraMap L M t) := by
  simp only [iteratedPreimagePoly_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- Algebra evaluation of `Polynomial.iteratedPreimagePoly` at $z \in M$. -/
lemma aeval_iteratedPreimagePoly [CommRing M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (d : ℕ) (p q : K[X]) (n : ℕ) (t : L) (z : M) :
    aeval z (iteratedPreimagePoly d p q n t) =
      aeval z (iterateP d p q n) - algebraMap L M t * aeval z (iterateQ d p q n) := by
  simp [iteratedPreimagePoly_def, aeval_map_algebraMap]

/-- Homogenized composition identity $\Phi_{d^n}(F_n; p, q) = F_{n+1}$ when
$\deg p, \deg q \le d$. -/
lemma homComp_iteratedPreimagePoly {d : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (n : ℕ) (t : L) :
    homComp (d ^ n) (iteratedPreimagePoly d p q n t)
      (p.map (algebraMap K L)) (q.map (algebraMap K L)) =
      iteratedPreimagePoly d p q (n + 1) t := by
  rw [iteratedPreimagePoly_def, homComp_sub, homComp_C_mul, ← map_homComp, ← map_homComp,
    ← iterateP_succ' hp hq n, ← iterateQ_succ' hp hq n, iteratedPreimagePoly_def]

end IteratedPreimagePoly

section DegreeAndFibers

variable {K L E : Type*} [Field K] [Field L] [Algebra K L]

private lemma notMem_range_of_transcendental {t : L} (ht : Transcendental K t) :
    t ∉ Set.range (algebraMap K L) := by
  rintro ⟨c, rfl⟩; exact ht (isAlgebraic_algebraMap c)

private lemma coeff_map_sub_C_mul_map_ne_zero {p q : K[X]} {t : L}
    (ht : t ∉ Set.range (algebraMap K L)) {k : ℕ} (hk : p.coeff k ≠ 0 ∨ q.coeff k ≠ 0) :
    (p.map (algebraMap K L) - C t * q.map (algebraMap K L)).coeff k ≠ 0 := by
  simp only [coeff_sub, coeff_map, coeff_C_mul]
  intro heq
  have heq' : algebraMap K L (p.coeff k) = t * algebraMap K L (q.coeff k) := sub_eq_zero.mp heq
  by_cases hqk : q.coeff k = 0
  · rw [hqk, map_zero, mul_zero] at heq'
    exact hk.elim (fun h ↦ h ((map_eq_zero_iff _ (algebraMap K L).injective).mp heq'))
      (fun h ↦ h hqk)
  · exact ht ⟨p.coeff k / q.coeff k, by
      rw [map_div₀, div_eq_iff ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hqk)]
      exact heq'⟩

/-- If $p \neq 0$ or $q \neq 0$ in $K[X]$ and $t \in L \setminus K$, then
$p(X) - t\,q(X) \neq 0$ in $L[X]$. -/
theorem ne_zero_map_sub_C_mul_map_of_notMem_range {p q : K[X]} (hne : p ≠ 0 ∨ q ≠ 0)
    {t : L} (ht : t ∉ Set.range (algebraMap K L)) :
    p.map (algebraMap K L) - C t * q.map (algebraMap K L) ≠ 0 := fun h0 ↦
  hne.elim
    (fun hp ↦ coeff_map_sub_C_mul_map_ne_zero ht (Or.inl (leadingCoeff_ne_zero.mpr hp))
      (by rw [h0, coeff_zero]))
    (fun hq ↦ coeff_map_sub_C_mul_map_ne_zero ht (Or.inr (leadingCoeff_ne_zero.mpr hq))
      (by rw [h0, coeff_zero]))

/-- If $p, q \in K[X]$ and $t \in L \setminus K$, then
$\deg(p(X) - t\,q(X)) = \max(\deg p, \deg q)$. -/
theorem natDegree_map_sub_C_mul_map_of_notMem_range {p q : K[X]}
    {t : L} (ht : t ∉ Set.range (algebraMap K L)) :
    (p.map (algebraMap K L) - C t * q.map (algebraMap K L)).natDegree =
      max p.natDegree q.natDegree := by
  refine le_antisymm ((natDegree_sub_le _ _).trans (max_le_max natDegree_map_le
    ((natDegree_C_mul_le _ _).trans natDegree_map_le))) ?_
  rcases Nat.eq_zero_or_pos (max p.natDegree q.natDegree) with h0 | hpos
  · omega
  · rcases max_choice p.natDegree q.natDegree with hm | hm
    · refine le_natDegree_of_ne_zero (coeff_map_sub_C_mul_map_ne_zero ht (Or.inl ?_))
      rw [hm]; exact leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [hm, h0, natDegree_zero] at hpos; omega
    · refine le_natDegree_of_ne_zero (coeff_map_sub_C_mul_map_ne_zero ht (Or.inr ?_))
      rw [hm]; exact leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [hm, h0, natDegree_zero] at hpos; omega

/-- For a rational map pair $(p, q)$ of formal degree $d$ and $t \in L$ transcendental over $K$,
the $n$-th iterated preimage polynomial is nonzero for every $n \in \mathbb{N}$. -/
theorem iteratedPreimagePoly_ne_zero {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (n : ℕ) {t : L} (ht : Transcendental K t) : iteratedPreimagePoly d p q n t ≠ 0 :=
  ne_zero_map_sub_C_mul_map_of_notMem_range (h.iterate n).ne_zero_or_ne_zero
    (notMem_range_of_transcendental ht)

/-- For a rational map pair $(p, q)$ of formal degree $d$ and $t \in L$ transcendental over $K$,
the $n$-th iterated preimage polynomial has natural degree $d^n$. -/
theorem natDegree_iteratedPreimagePoly {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (n : ℕ) {t : L} (ht : Transcendental K t) :
    (iteratedPreimagePoly d p q n t).natDegree = d ^ n := by
  rw [iteratedPreimagePoly_def,
    natDegree_map_sub_C_mul_map_of_notMem_range (notMem_range_of_transcendental ht),
    h.max_natDegree_iterate n]

variable [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

private lemma aeval_iterateQ_ne_zero_of_root {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (n : ℕ) {t : L} {z : E} (hz : aeval z (iteratedPreimagePoly d p q n t) = 0) :
    aeval z (iterateQ d p q n) ≠ 0 := by
  intro hq0
  rw [aeval_iteratedPreimagePoly, hq0, mul_zero, sub_zero] at hz
  obtain ⟨a, b, hab⟩ := h.isCoprime_iterate n
  have h1 := congrArg (aeval z) hab; simp [hz, hq0] at h1

/-- For a rational map pair $(p, q)$ and transcendental $t \in L$, the root set of
`iteratedPreimagePoly d p q n t` in $E$ equals the affine fiber
`Polynomial.iteratedPreimage E d p q n (algebraMap L E t)`. -/
theorem rootSet_iteratedPreimagePoly_eq_iteratedPreimage {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t) :
    (iteratedPreimagePoly d p q n t).rootSet E =
      iteratedPreimage E d p q n (algebraMap L E t) := by
  ext z
  rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht), mem_iteratedPreimage_iff,
    ← evalP1_iterate h n, evalP1_finite (natDegree_iterateP_le d p q n)
      (natDegree_iterateQ_le d p q n)]
  constructor
  · intro hz
    have hqne := aeval_iterateQ_ne_zero_of_root h n hz
    rw [P1.mkHom_of_ne_zero _ hqne, aeval_iteratedPreimagePoly, sub_eq_zero] at *
    exact congrArg P1.finite (div_eq_of_eq_mul hqne hz)
  · intro hz
    by_cases hq0 : aeval z (iterateQ d p q n) = 0
    · rw [hq0, P1.mkHom_zero_right] at hz; exact (P1.infty_ne_finite _ hz).elim
    · rw [P1.mkHom_of_ne_zero _ hq0] at hz
      rw [aeval_iteratedPreimagePoly, sub_eq_zero, ← P1.finite_injective hz, div_mul_cancel₀ _ hq0]

/-- When $t \in L$ is transcendental over $K$, every projective preimage of $\iota(t)$ is finite
and comes from a root of `iteratedPreimagePoly d p q n t`. -/
theorem mem_iteratedPreimageP1_iff_exists_mem_rootSet_iteratedPreimagePoly {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t) (β : P1 E) :
    β ∈ iteratedPreimageP1 E d p q n (P1.finite (algebraMap L E t)) ↔
      ∃ z ∈ (iteratedPreimagePoly d p q n t).rootSet E, β = P1.finite z := by
  rw [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h n ht]
  cases β with
  | infty =>
    refine ⟨fun hinf ↦ False.elim ?_, fun ⟨_, _, hne⟩ ↦ (P1.infty_ne_finite _ hne).elim⟩
    rw [mem_iteratedPreimageP1_iff, ← evalP1_iterate h n, evalP1_infty] at hinf
    by_cases hqd : (iterateQ d p q n).coeff (d ^ n) = 0
    · rw [hqd, map_zero, P1.mkHom_zero_right] at hinf; exact P1.infty_ne_finite _ hinf
    · rw [P1.mkHom_of_ne_zero _ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hqd)] at hinf
      have hval := P1.finite_injective hinf
      rw [← map_div₀, IsScalarTower.algebraMap_apply K L E] at hval
      exact notMem_range_of_transcendental ht ⟨_, (algebraMap L E).injective hval⟩
  | finite z => exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨_, hz', heq⟩ ↦ P1.finite_injective heq ▸ hz'⟩

/-- Every $n$-th iterated preimage $w \in E$ of a transcendental element $t \in L$ is itself
transcendental over $K$. -/
theorem transcendental_of_mem_rootSet_iteratedPreimagePoly {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t) {w : E}
    (hw : w ∈ (iteratedPreimagePoly d p q n t).rootSet E) : Transcendental K w := by
  intro halg
  have hzero : aeval w (iteratedPreimagePoly d p q n t) = 0 := aeval_eq_zero_of_mem_rootSet hw
  have hqne := aeval_iterateQ_ne_zero_of_root h n hzero
  rw [aeval_iteratedPreimagePoly, sub_eq_zero] at hzero
  have : Algebra.IsAlgebraic K K⟮w⟯ := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  let u : K⟮w⟯ := aeval (AdjoinSimple.gen K w) (iterateP d p q n) /
    aeval (AdjoinSimple.gen K w) (iterateQ d p q n)
  have hu : (u : E) = algebraMap L E t := by
    simp [u, div_eq_of_eq_mul hqne hzero]
  exact ht ((isAlgebraic_algebraMap_iff (algebraMap L E).injective).mp <| hu ▸
    (isAlgebraic_algebraMap_iff K⟮w⟯.val.injective).mpr (Algebra.IsAlgebraic.isAlgebraic u))

end DegreeAndFibers

/-! ### 2. Irreducibility, Separability, and Exact $d^n$ Preimage Count -/

section IrreducibilityAndSeparability

variable {K L E : Type*} [Field K]

/-- For coprime $p, q \in K[X]$ with $\max(\deg p, \deg q) \ge 1$, $p(X) - T\,q(X)$ is irreducible
over `RatFunc K`. -/
theorem irreducible_map_sub_C_X_mul_map {p q : K[X]} (hcop : IsCoprime p q)
    (hdeg : 1 ≤ max p.natDegree q.natDegree) :
    Irreducible (p.map (algebraMap K (RatFunc K)) -
      C (RatFunc.X : RatFunc K) * q.map (algebraMap K (RatFunc K))) := by
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [isCoprime_zero_right] at hcop
    simp [natDegree_eq_zero_of_isUnit hcop] at hdeg
  let φ : K[X][X] := p.map (algebraMap K K[X]) - C X * q.map (algebraMap K K[X])
  have hφ_swap : φ = Bivariate.swap (C p - X * C q) := by
    simp only [X_mul_C, Bivariate.swap_apply, aevalAeval, aevalAevalEquiv, Equiv.coe_fn_mk,
      AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_aeval_eq_eval, Function.comp_apply,
      aeval_sub, aeval_C, algebraMap_def, coe_mapRingHom, map_mul, aeval_X, eval_sub,
      eval_map_algebraMap, Polynomial.eval_mul, Polynomial.eval_C, φ]
    rw [mul_comm]; rfl
  have hφ_irr : Irreducible φ := by
    rw [hφ_swap, MulEquiv.irreducible_iff]
    convert irreducible_C_mul_X_add_C (neg_ne_zero.mpr hq0)
      ((IsCoprime.neg_right_iff p q).mpr hcop).symm.isRelPrime using 1
    rw [add_comm, X_mul_C, map_neg, neg_mul]; exact sub_eq_add_neg (C p) (C q * X)
  have hφ_map : φ.map (algebraMap K[X] (RatFunc K)) =
      p.map (algebraMap K (RatFunc K)) -
        C (RatFunc.X : RatFunc K) * q.map (algebraMap K (RatFunc K)) := by
    simp only [φ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, RatFunc.algebraMap_X]
  have hφ_prim : φ.IsPrimitive := hφ_irr.isPrimitive fun h0 ↦ by
    have hle := natDegree_map_le (f := algebraMap K[X] (RatFunc K)) (p := φ)
    rw [hφ_map, h0, nonpos_iff_eq_zero,
      natDegree_map_sub_C_mul_map_of_notMem_range
        (notMem_range_of_transcendental (RatFunc.transcendental_X (K := K)))] at hle
    omega
  rwa [← hφ_map, ← hφ_prim.irreducible_iff_irreducible_map_fraction_map]

/-- For a rational map pair $(p, q)$ of formal degree $d$ with $1 \le d^n$, `iteratedPreimagePoly`
is irreducible over `RatFunc K` at `RatFunc.X`. -/
theorem irreducible_iteratedPreimagePoly_ratFunc {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) {n : ℕ} (hdn : 1 ≤ d ^ n) :
    Irreducible (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)) :=
  irreducible_map_sub_C_X_mul_map (h.isCoprime_iterate n)
    (by rw [h.max_natDegree_iterate n]; exact hdn)

/-- For a rational map pair $(p, q)$ of formal degree $d$ with $1 \le d^n$ and $t \in L$
transcendental over $K$, `iteratedPreimagePoly` is irreducible over $K(t)$. -/
theorem irreducible_iteratedPreimagePoly_adjoin [Field L] [Algebra K L] {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) {n : ℕ} (hdn : 1 ≤ d ^ n) {t : L} (ht : Transcendental K t) :
    Irreducible (iteratedPreimagePoly d p q n (AdjoinSimple.gen K t)) := by
  let e : RatFunc K ≃ₐ[K] K⟮t⟯ := RatFunc.algEquivOfTranscendental t ht
  have hmap : (iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).mapEquiv e.toRingEquiv =
      iteratedPreimagePoly d p q n (AdjoinSimple.gen K t) := by
    have hcomp : (e : RatFunc K →+* K⟮t⟯).comp (algebraMap K (RatFunc K)) = algebraMap K K⟮t⟯ :=
      RingHom.ext fun c ↦ e.commutes c
    simp only [iteratedPreimagePoly_def, mapEquiv_apply, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_map]
    change (iterateP d p q n).map ((e : RatFunc K →+* K⟮t⟯).comp (algebraMap K (RatFunc K))) -
        C (e RatFunc.X) *
          (iterateQ d p q n).map ((e : RatFunc K →+* K⟮t⟯).comp (algebraMap K (RatFunc K))) = _
    rw [hcomp, show e RatFunc.X = AdjoinSimple.gen K t from
      Subtype.ext (RatFunc.algEquivOfTranscendental_X t ht)]
  rw [← hmap, MulEquiv.irreducible_iff]; exact irreducible_iteratedPreimagePoly_ratFunc h hdn

private lemma map_iteratedPreimagePoly_adjoin [Field L] [Algebra K L]
    (d : ℕ) (p q : K[X]) (n : ℕ) (t : L) :
    (iteratedPreimagePoly d p q n (AdjoinSimple.gen K t)).map (algebraMap K⟮t⟯ L) =
      iteratedPreimagePoly d p q n t := by
  simpa using map_iteratedPreimagePoly (K := K) (L := K⟮t⟯) (M := L) d p q n
    (AdjoinSimple.gen K t)

/-- Exact characteristic-free separability criterion: for $d > 0$ and transcendental $t \in L$,
`iteratedPreimagePoly d p q n t` is separable iff $p_n' \neq 0$ or $q_n' \neq 0$. -/
theorem separable_iteratedPreimagePoly_iff [Field L] [Algebra K L] {d : ℕ} (hd : 0 < d)
    {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t) :
    (iteratedPreimagePoly d p q n t).Separable ↔
      (iterateP d p q n).derivative ≠ 0 ∨ (iterateQ d p q n).derivative ≠ 0 := by
  have hirr := irreducible_iteratedPreimagePoly_adjoin h (n := n) (one_le_pow₀ hd) ht
  rw [← map_iteratedPreimagePoly_adjoin d p q n t, separable_map,
    separable_iff_derivative_ne_zero hirr]
  have hderiv : (iteratedPreimagePoly d p q n (AdjoinSimple.gen K t)).derivative =
      (iterateP d p q n).derivative.map (algebraMap K K⟮t⟯) -
        C (AdjoinSimple.gen K t) * (iterateQ d p q n).derivative.map (algebraMap K K⟮t⟯) := by
    simp [iteratedPreimagePoly_def, derivative_map]
  rw [hderiv]
  have ht' : AdjoinSimple.gen K t ∉ Set.range (algebraMap K K⟮t⟯) := fun ⟨c, hc⟩ ↦
    notMem_range_of_transcendental ht ⟨c, congrArg Subtype.val hc⟩
  refine ⟨fun hne ↦ ?_, fun hne ↦ ne_zero_map_sub_C_mul_map_of_notMem_range hne ht'⟩
  by_contra hboth; push Not at hboth; simp [hboth.1, hboth.2] at hne

/-- In characteristic zero, for $d > 0$ and transcendental $t \in L$, `iteratedPreimagePoly` is
separable over $L$. -/
theorem separable_iteratedPreimagePoly_of_charZero [CharZero K] [Field L] [Algebra K L]
    {d : ℕ} (hd : 0 < d) {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ)
    {t : L} (ht : Transcendental K t) : (iteratedPreimagePoly d p q n t).Separable := by
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮t⟯).injective
  rw [← map_iteratedPreimagePoly_adjoin d p q n t, separable_map]
  exact (irreducible_iteratedPreimagePoly_adjoin h (one_le_pow₀ hd) ht).separable

/-- Over any field $K$, if $p' \neq 0$, then $(p^{[n]})' \neq 0$ for every $n \in \mathbb{N}$. -/
theorem derivative_polyIterate_ne_zero {p : K[X]} (hp' : p.derivative ≠ 0) (n : ℕ) :
    (p.polyIterate n).derivative ≠ 0 := by
  have hp_deg : 1 ≤ p.natDegree := Nat.pos_of_ne_zero fun hdeg0 ↦
    hp' (by rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C])
  induction n with
  | zero => simp [polyIterate_zero]
  | succ n ih =>
    rw [polyIterate_succ, derivative_comp]; refine mul_ne_zero ih fun hcomp0 ↦ ?_
    have hdeg_it : (p.polyIterate n).natDegree ≠ 0 := by
      rw [natDegree_polyIterate]; exact Nat.ne_of_gt (one_le_pow₀ hp_deg)
    rcases Nat.eq_zero_or_pos p.derivative.natDegree with hd0 | hdpos
    · have hp_c := eq_C_of_natDegree_eq_zero hd0
      rw [hp_c, C_comp] at hcomp0; exact hp' (hp_c.trans hcomp0)
    · have hnd := congrArg natDegree hcomp0
      rw [natDegree_comp, natDegree_zero] at hnd; exact Nat.mul_ne_zero hdpos.ne' hdeg_it hnd

/-- Over any field $K$, if $p \in K[X]$ has $\deg p = d$ and $p' \neq 0$, then $p^{[n]}(X) - t$
is separable over $L$ for every $n \in \mathbb{N}$ and transcendental $t \in L$. -/
theorem separable_iteratedPreimagePoly_one_right_of_derivative_ne_zero [Field L] [Algebra K L]
    {d : ℕ} {p : K[X]} (hpdeg : p.natDegree = d) (hp' : p.derivative ≠ 0) (n : ℕ)
    {t : L} (ht : Transcendental K t) : (iteratedPreimagePoly d p 1 n t).Separable := by
  have hd : 0 < d := hpdeg ▸ Nat.pos_of_ne_zero fun h0 ↦
    hp' (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  rw [separable_iteratedPreimagePoly_iff hd ⟨Or.inr one_ne_zero, by simp [hpdeg],
    isCoprime_one_right⟩ n ht]
  exact Or.inl (by rw [iterateP_one_right hpdeg.le]; exact derivative_polyIterate_ne_zero hp' n)

/-- For $d > 0$ and any $c \in K$, $(X^d + c, 1)$ is a rational map pair of formal degree $d$. -/
theorem isRationalMapPair_X_pow_add_C_one {d : ℕ} (hd : 0 < d) (c : K) :
    IsRationalMapPair d (X ^ d + C c : K[X]) 1 := by
  have hdeg : (X ^ d + C c : K[X]).natDegree = d := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow d
    · rw [natDegree_C, natDegree_X_pow]; exact hd
  exact ⟨Or.inr one_ne_zero, by simp [hdeg], isCoprime_one_right⟩

/-- For a unicritical polynomial $X^d + c$ ($d > 0$) over any field $K$ with $(d : K) \neq 0$,
`iteratedPreimagePoly` is separable over $L$ for every $n \in \mathbb{N}$ and transcendental
$t \in L$. -/
theorem separable_iteratedPreimagePoly_X_pow_add_C [Field L] [Algebra K L]
    {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0) (c : K) (n : ℕ)
    {t : L} (ht : Transcendental K t) :
    (iteratedPreimagePoly d (X ^ d + C c) 1 n t).Separable := by
  have hdeg : (X ^ d + C c : K[X]).natDegree = d := by
    have hp := (isRationalMapPair_X_pow_add_C_one hd c).natDegree_left_le
    have hq : (X ^ d + C c : K[X]).natDegree ≥ d := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hd),
        natDegree_X_pow]
    omega
  have hderiv : (X ^ d + C c : K[X]).derivative ≠ 0 := fun h0 ↦ hdK <| by
    have hc := congrArg (fun f : K[X] ↦ f.coeff (d - 1)) h0
    simpa [derivative_X_pow, coeff_C_mul_X_pow] using hc
  exact separable_iteratedPreimagePoly_one_right_of_derivative_ne_zero hdeg hderiv n ht

section Counting

variable [Field L] [Algebra K L] [Field E] [Algebra L E]

/-- Whenever `iteratedPreimagePoly d p q n t` is separable and splits in $E$, its root set in $E$
has exact cardinality $d^n$. -/
theorem card_rootSet_iteratedPreimagePoly {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsep : (iteratedPreimagePoly d p q n t).Separable)
    (hsplit : ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits) :
    Nat.card ((iteratedPreimagePoly d p q n t).rootSet E) = d ^ n := by
  rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep hsplit,
    natDegree_iteratedPreimagePoly h n ht]

/-- In characteristic zero, for $d > 0$ and transcendental $t \in L$, the $n$-th preimage root set
in any splitting extension $E / L$ has exact cardinality $d^n$. -/
theorem card_rootSet_iteratedPreimagePoly_of_charZero [CharZero K] {d : ℕ} (hd : 0 < d)
    {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsplit : ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits) :
    Nat.card ((iteratedPreimagePoly d p q n t).rootSet E) = d ^ n :=
  card_rootSet_iteratedPreimagePoly h n ht
    (separable_iteratedPreimagePoly_of_charZero hd h n ht) hsplit

/-- For $X^d + c$ ($d > 0$, $(d : K) \neq 0$) and transcendental $t \in L$, the $n$-th preimage
root set in any splitting extension $E / L$ has exact cardinality $d^n$. -/
theorem card_rootSet_iteratedPreimagePoly_X_pow_add_C {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0)
    (c : K) (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsplit : ((iteratedPreimagePoly d (X ^ d + C c) 1 n t).map (algebraMap L E)).Splits) :
    Nat.card ((iteratedPreimagePoly d (X ^ d + C c) 1 n t).rootSet E) = d ^ n :=
  card_rootSet_iteratedPreimagePoly (isRationalMapPair_X_pow_add_C_one hd c) n ht
    (separable_iteratedPreimagePoly_X_pow_add_C hd hdK c n ht) hsplit

/-- Whenever `iteratedPreimagePoly d p q n t` is separable and splits in $E$, the affine iterated
preimage fiber `Polynomial.iteratedPreimage E d p q n (algebraMap L E t)` has cardinality $d^n$. -/
theorem card_iteratedPreimage_eq_pow [Algebra K E] [IsScalarTower K L E]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsep : (iteratedPreimagePoly d p q n t).Separable)
    (hsplit : ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits) :
    Nat.card (iteratedPreimage E d p q n (algebraMap L E t)) = d ^ n := by
  rw [← rootSet_iteratedPreimagePoly_eq_iteratedPreimage h n ht]
  exact card_rootSet_iteratedPreimagePoly h n ht hsep hsplit

end Counting

end IrreducibilityAndSeparability

/-! ### 3. Preimage-Tree Parent Map and Regular $d$-ary Branching -/

section ParentAndBranching

variable {K L E : Type*} [Field K] [Field L] [Algebra K L]
variable [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

/-- For every level-$(n+1)$ preimage $z \in E$ of a transcendental target $t$, $q(z) \neq 0$. -/
lemma aeval_denom_ne_zero_of_mem_rootSet_iteratedPreimagePoly {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) {t : L} (ht : Transcendental K t) (n : ℕ) {z : E}
    (hz : z ∈ (iteratedPreimagePoly d p q (n + 1) t).rootSet E) : aeval z q ≠ 0 := by
  intro hqz
  rw [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h (n + 1) ht, mem_iteratedPreimage_iff,
    Function.iterate_succ_apply, evalP1_finite h.natDegree_left_le h.natDegree_right_le, hqz,
    P1.mkHom_zero_right] at hz
  obtain ⟨_, _, hne⟩ :=
    (mem_iteratedPreimageP1_iff_exists_mem_rootSet_iteratedPreimagePoly h n ht P1.infty).mp hz
  exact P1.infty_ne_finite _ hne

/-- Applying $z \mapsto p(z)/q(z)$ maps level-$(n+1)$ roots into level-$n$ roots. -/
lemma eval_div_mem_rootSet_iteratedPreimagePoly {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) {t : L} (ht : Transcendental K t) (n : ℕ) {z : E}
    (hz : z ∈ (iteratedPreimagePoly d p q (n + 1) t).rootSet E) :
    aeval z p / aeval z q ∈ (iteratedPreimagePoly d p q n t).rootSet E := by
  have hqne := aeval_denom_ne_zero_of_mem_rootSet_iteratedPreimagePoly h ht n hz
  rw [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h (n + 1) ht, mem_iteratedPreimage_iff,
    Function.iterate_succ_apply, evalP1_finite h.natDegree_left_le h.natDegree_right_le,
    P1.mkHom_of_ne_zero _ hqne] at hz
  rwa [rootSet_iteratedPreimagePoly_eq_iteratedPreimage h n ht, mem_iteratedPreimage_iff]

/-- Preimage-tree parent map $z \mapsto p(z)/q(z)$ from level $n + 1$ to level $n$. -/
noncomputable def iteratedPreimageParent {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) (n : ℕ)
    (z : (iteratedPreimagePoly d p q (n + 1) t).rootSet E) :
    (iteratedPreimagePoly d p q n t).rootSet E :=
  ⟨aeval (z : E) p / aeval (z : E) q, eval_div_mem_rootSet_iteratedPreimagePoly h ht n z.2⟩

/-- Definitional unfolding of `Polynomial.iteratedPreimageParent`. -/
lemma iteratedPreimageParent_def {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) (n : ℕ)
    (z : (iteratedPreimagePoly d p q (n + 1) t).rootSet E) :
    iteratedPreimageParent h ht n z =
      ⟨aeval (z : E) p / aeval (z : E) q, eval_div_mem_rootSet_iteratedPreimagePoly h ht n z.2⟩ :=
  rfl

/-- Ambient field coercion of `Polynomial.iteratedPreimageParent`: $z \mapsto p(z)/q(z)$. -/
@[simp, grind =]
lemma coe_iteratedPreimageParent {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) (n : ℕ)
    (z : (iteratedPreimagePoly d p q (n + 1) t).rootSet E) :
    (iteratedPreimageParent h ht n z : E) = aeval (z : E) p / aeval (z : E) q := rfl

/-- For a polynomial map ($q = 1$), `Polynomial.iteratedPreimageParent` acts by $z \mapsto p(z)$. -/
lemma coe_iteratedPreimageParent_one_right {d : ℕ} {p : K[X]} (h : IsRationalMapPair d p 1)
    {t : L} (ht : Transcendental K t) (n : ℕ)
    (z : (iteratedPreimagePoly d p 1 (n + 1) t).rootSet E) :
    (iteratedPreimageParent h ht n z : E) = aeval (z : E) p := by simp

/-- Any $L$-algebra automorphism $\sigma : E \simeq_L E$ maps every root of $f \in L[X]$ into
`f.rootSet E`. -/
lemma algEquiv_mem_rootSet (f : L[X]) (σ : E ≃ₐ[L] E) {z : E} (hz : z ∈ f.rootSet E) :
    σ z ∈ f.rootSet E := by
  rw [mem_rootSet] at hz ⊢
  exact ⟨hz.1, by simpa using (aeval_algHom_apply σ.toAlgHom z f).trans (by rw [hz.2, map_zero])⟩

/-- Permutation of `f.rootSet E` induced by an $L$-algebra automorphism $\sigma : E \simeq_L E$. -/
noncomputable def algEquivRootPerm (f : L[X]) (σ : E ≃ₐ[L] E) : Equiv.Perm (f.rootSet E) where
  toFun z := ⟨σ z.1, algEquiv_mem_rootSet f σ z.2⟩
  invFun z := ⟨σ.symm z.1, algEquiv_mem_rootSet f σ.symm z.2⟩
  left_inv z := Subtype.ext (σ.symm_apply_apply z.1)
  right_inv z := Subtype.ext (σ.apply_symm_apply z.1)

/-- Coercion of `algEquivRootPerm f σ z` to $E$ evaluates $\sigma(z)$. -/
@[simp, grind =]
lemma coe_algEquivRootPerm (f : L[X]) (σ : E ≃ₐ[L] E) (z : f.rootSet E) :
    (algEquivRootPerm f σ z : E) = σ z.1 := rfl

/-- Galois equivariance of `Polynomial.iteratedPreimageParent` under every
$\sigma \in \mathrm{Aut}_L(E)$. -/
theorem iteratedPreimageParent_algEquiv {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) (n : ℕ) (σ : E ≃ₐ[L] E)
    (z : (iteratedPreimagePoly d p q (n + 1) t).rootSet E) :
    iteratedPreimageParent h ht n (algEquivRootPerm _ σ z) =
      algEquivRootPerm _ σ (iteratedPreimageParent h ht n z) := by
  apply Subtype.ext
  let σK : E ≃ₐ[K] E := σ.restrictScalars K
  simp only [coe_iteratedPreimageParent, coe_algEquivRootPerm, map_div₀]
  rw [show aeval (σ (z : E)) p = σ (aeval (z : E) p) from
    by simpa [σK] using (aeval_algHom_apply σK.toAlgHom (z : E) p)]
  rw [show aeval (σ (z : E)) q = σ (aeval (z : E) q) from
    by simpa [σK] using (aeval_algHom_apply σK.toAlgHom (z : E) q)]

/-- Fiber characterization: a level-$(n+1)$ preimage $z$ has parent $w$ iff $z$ is a root of the
single-step fiber polynomial $p(X) - w\,q(X) \in E[X]$. -/
theorem iteratedPreimageParent_eq_iff {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) (n : ℕ)
    (z : (iteratedPreimagePoly d p q (n + 1) t).rootSet E)
    (w : (iteratedPreimagePoly d p q n t).rootSet E) :
    iteratedPreimageParent h ht n z = w ↔
      (z : E) ∈ (iteratedPreimagePoly d p q 1 (w : E)).rootSet E := by
  have hw_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h n ht w.2
  have hqne := aeval_denom_ne_zero_of_mem_rootSet_iteratedPreimagePoly h ht n z.2
  rw [Subtype.ext_iff, coe_iteratedPreimageParent,
    mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 1 hw_tr),
    iteratedPreimagePoly_one h.natDegree_left_le h.natDegree_right_le,
    aeval_sub, aeval_map_algebraMap, aeval_mul, aeval_C, aeval_map_algebraMap,
    Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, div_eq_iff hqne, mul_comm]

/-- For every level-$n$ root $w \in E$ of $F_n$, the single-step fiber polynomial $p(X) - w\,q(X)$
divides $F_{n+1}$ in $E[X]$ whenever $1 \le d^n$. -/
theorem iteratedPreimagePoly_one_dvd_map_succ {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) {n : ℕ} (hdn : 1 ≤ d ^ n) {t : L} (ht : Transcendental K t)
    {w : E} (hw : w ∈ (iteratedPreimagePoly d p q n t).rootSet E) :
    iteratedPreimagePoly d p q 1 w ∣
      (iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L E) := by
  have htE : Transcendental K (algebraMap L E t) :=
    (transcendental_algebraMap_iff (algebraMap L E).injective).mpr ht
  set Fn : E[X] := iteratedPreimagePoly d p q n (algebraMap L E t)
  have hroot : IsRoot Fn w := by
    have h0 := aeval_eq_zero_of_mem_rootSet hw
    rwa [aeval_def, ← eval_map, map_iteratedPreimagePoly] at h0
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hroot
  have hg_ne : g ≠ 0 := fun hg0 ↦
    iteratedPreimagePoly_ne_zero h n htE (by change Fn = 0; rw [hg, hg0, mul_zero])
  have hg_deg : g.natDegree = d ^ n - 1 := by
    have hdeg := congrArg natDegree hg
    rw [natDegree_iteratedPreimagePoly h n htE, natDegree_mul (X_sub_C_ne_zero w) hg_ne,
      natDegree_X_sub_C] at hdeg
    omega
  rw [map_iteratedPreimagePoly,
    ← homComp_iteratedPreimagePoly (K := K) (L := E) h.natDegree_left_le h.natDegree_right_le n]
  change iteratedPreimagePoly d p q 1 w ∣ homComp (d ^ n) Fn (p.map _) (q.map _)
  rw [hg, ← show 1 + (d ^ n - 1) = d ^ n by omega, homComp_mul (natDegree_X_sub_C_le w) hg_deg.le,
    homComp_X_sub_C, iteratedPreimagePoly_one h.natDegree_left_le h.natDegree_right_le]
  exact dvd_mul_right _ _

/-- Downward inheritance of splitting: when $d > 0$ and $F_{n+1}$ splits over $E$, then $F_n$
splits over $E$. -/
theorem splits_iteratedPreimagePoly_of_succ {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsplit : ((iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L E)).Splits) :
    ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits := by
  let Ω := AlgebraicClosure E
  refine Splits.of_splits_algebraMap (R := E) (A := Ω) (IsAlgClosed.splits _) fun r hr ↦ ?_
  have hr_root : r ∈ (iteratedPreimagePoly d p q n t).rootSet Ω := by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht)]
    simpa [aeval_map_algebraMap] using aeval_eq_zero_of_mem_rootSet hr
  have hr_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h n ht hr_root
  have hdvd := iteratedPreimagePoly_one_dvd_map_succ (E := Ω) h (one_le_pow₀ hd) ht hr_root
  have hdeg1 : (iteratedPreimagePoly d p q 1 r).degree ≠ 0 := by
    rw [degree_eq_natDegree (iteratedPreimagePoly_ne_zero h 1 hr_tr),
      natDegree_iteratedPreimagePoly h 1 hr_tr, pow_one]; exact_mod_cast Nat.ne_of_gt hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (iteratedPreimagePoly d p q 1 r) hdeg1
  have hz_succ : IsRoot ((iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L Ω)) z :=
    eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp hsplit
  have hmap_succ : (iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L Ω) =
      ((iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L E)).map (algebraMap E Ω) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hz_mem : z ∈ Set.range (algebraMap E Ω) := by
    rw [hmap_succ, hs, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      IsRoot.def, eval_mul, eval_C, eval_multiset_prod, mul_eq_zero] at hz_succ
    have hlc : ((iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L E)).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_ne_zero, map_iteratedPreimagePoly]
      exact iteratedPreimagePoly_ne_zero h (n + 1)
        ((transcendental_algebraMap_iff (algebraMap L E).injective).mpr ht)
    have hprod0 := hz_succ.resolve_left ((map_ne_zero_iff _ (algebraMap E Ω).injective).mpr hlc)
    simp only [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    obtain ⟨_, ⟨_, ⟨a, _, rfl⟩, rfl⟩, hf0⟩ := hprod0
    exact ⟨a, (sub_eq_zero.mp (by simpa using hf0)).symm⟩
  obtain ⟨zE, rfl⟩ := hz_mem
  have hz_root : algebraMap E Ω zE ∈ (iteratedPreimagePoly d p q (n + 1) t).rootSet Ω := by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (n + 1) ht)]
    simpa [IsRoot.def, eval_map_algebraMap] using hz_succ
  have hpar : (iteratedPreimageParent h ht n ⟨algebraMap E Ω zE, hz_root⟩ : Ω) = r :=
    congrArg Subtype.val <|
      (iteratedPreimageParent_eq_iff h ht n ⟨algebraMap E Ω zE, hz_root⟩ ⟨r, hr_root⟩).mpr (by
        rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 1 hr_tr)]
        simpa [IsRoot.def, aeval_def, eval₂_eq_eval_map] using hz)
  refine ⟨aeval zE p / aeval zE q, ?_⟩
  change algebraMap E Ω (aeval zE p / aeval zE q) = r
  rw [← hpar, coe_iteratedPreimageParent, map_div₀]
  congr 1 <;> simpa using (aeval_algHom_apply (IsScalarTower.toAlgHom K E Ω) zE _).symm

/-- Downward inheritance of separability: when $d > 0$ and $F_{n+1}$ is separable over $L$, then
$F_n$ is separable over $L$. -/
theorem separable_iteratedPreimagePoly_of_succ {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsep : (iteratedPreimagePoly d p q (n + 1) t).Separable) :
    (iteratedPreimagePoly d p q n t).Separable := by
  classical
  let Ω := AlgebraicClosure L
  have htΩ : Transcendental K (algebraMap L Ω t) :=
    (transcendental_algebraMap_iff (algebraMap L Ω).injective).mpr ht
  rw [← separable_map (algebraMap L Ω), map_iteratedPreimagePoly] at hsep ⊢
  set Fn : Ω[X] := iteratedPreimagePoly d p q n (algebraMap L Ω t)
  have hFn_ne : Fn ≠ 0 := iteratedPreimagePoly_ne_zero h n htΩ
  rw [← nodup_roots_iff_of_splits hFn_ne (IsAlgClosed.splits Fn), Multiset.nodup_iff_count_le_one]
  intro w; by_contra hgt
  obtain ⟨g, hg⟩ := (le_rootMultiplicity_iff hFn_ne).mp (by rw [← count_roots]; omega :
    2 ≤ Fn.rootMultiplicity w)
  have hg_ne : g ≠ 0 := fun hg0 ↦ hFn_ne (by rw [hg, hg0, mul_zero])
  have hX2_deg : ((X - C w : Ω[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hdeg := congrArg natDegree hg
  rw [natDegree_iteratedPreimagePoly h n htΩ,
    natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero w)) hg_ne, hX2_deg] at hdeg
  have hsq_succ : (iteratedPreimagePoly d p q 1 w) ^ 2 ∣
      iteratedPreimagePoly d p q (n + 1) (algebraMap L Ω t) := by
    rw [← homComp_iteratedPreimagePoly (K := K) (L := Ω) h.natDegree_left_le h.natDegree_right_le n]
    change _ ∣ homComp (d ^ n) Fn (p.map _) (q.map _)
    rw [hg, ← show 2 + g.natDegree = d ^ n by omega, homComp_mul hX2_deg.le le_rfl,
      homComp_X_sub_C_pow_eq, iteratedPreimagePoly_one h.natDegree_left_le h.natDegree_right_le]
    exact dvd_mul_right _ _
  have hw_root : w ∈ (iteratedPreimagePoly d p q n t).rootSet Ω := by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht)]
    have hroot : IsRoot Fn w := (mem_roots hFn_ne).mp (Multiset.count_pos.mp (by omega))
    simpa [Fn, IsRoot.def, aeval_def, eval₂_eq_eval_map, map_iteratedPreimagePoly] using hroot
  have hw_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h n ht hw_root
  have hnotunit : ¬ IsUnit (iteratedPreimagePoly d p q 1 w) := by
    rw [isUnit_iff_degree_eq_zero,
      degree_eq_natDegree (iteratedPreimagePoly_ne_zero h 1 hw_tr),
      natDegree_iteratedPreimagePoly h 1 hw_tr, pow_one]; exact_mod_cast Nat.ne_of_gt hd
  exact hnotunit (hsep.squarefree _ (by rwa [← sq]))

/-- **Regular $d$-ary branching**: when $d > 0$ and `iteratedPreimagePoly d p q (n + 1) t` is
separable and splits over $E$, every level-$n$ preimage $w$ has exactly $d$ children at level
$n + 1$. -/
theorem card_fiber_iteratedPreimageParent {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsep : (iteratedPreimagePoly d p q (n + 1) t).Separable)
    (hsplit : ((iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L E)).Splits)
    (w : (iteratedPreimagePoly d p q n t).rootSet E) :
    Nat.card {z : (iteratedPreimagePoly d p q (n + 1) t).rootSet E //
      iteratedPreimageParent h ht n z = w} = d := by
  have hw_tr := transcendental_of_mem_rootSet_iteratedPreimagePoly h n ht w.2
  have hdvd := iteratedPreimagePoly_one_dvd_map_succ h (one_le_pow₀ hd) ht w.2
  have hsep1 := ((separable_map (algebraMap L E)).mpr hsep).of_dvd hdvd
  have hsplit1 : ((iteratedPreimagePoly d p q 1 (w : E)).map (algebraMap E E)).Splits := by
    simpa [Polynomial.map_id] using
      hsplit.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (n + 1) ht)) hdvd
  calc Nat.card {z : (iteratedPreimagePoly d p q (n + 1) t).rootSet E //
        iteratedPreimageParent h ht n z = w}
      = Nat.card ((iteratedPreimagePoly d p q 1 (w : E)).rootSet E) := Nat.card_congr
        { toFun := fun ⟨z, hz⟩ ↦ ⟨z.1, (iteratedPreimageParent_eq_iff h ht n z w).mp hz⟩
          invFun := fun ⟨x, hx⟩ ↦
            have hx_succ : x ∈ (iteratedPreimagePoly d p q (n + 1) t).rootSet E := by
              rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (n + 1) ht),
                aeval_def, ← eval_map]
              exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by
                simpa [IsRoot.def, aeval_def, eval₂_eq_eval_map] using
                  aeval_eq_zero_of_mem_rootSet hx)
            ⟨⟨x, hx_succ⟩, (iteratedPreimageParent_eq_iff h ht n ⟨x, hx_succ⟩ w).mpr hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    _ = d := by
        rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep1 hsplit1,
          natDegree_iteratedPreimagePoly h 1 hw_tr, pow_one]

end ParentAndBranching

/-! ### 4. Preimage-Tree Labelings, Infinite Preimage Field, and Arboreal Galois Homomorphisms -/

section TreeLabelingsAndArborealHom

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A finite-depth **preimage-tree labeling** of depth $n$ identifying length-$k$ words over
`Fin d` ($0 \le k \le n$) with level-$k$ preimage fibers in $E$, compatible with the parent map. -/
@[ext]
structure TruncatedPreimageTreeLabeling {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) (E : Type*) [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] (n : ℕ) where
  /-- Bijection identifying length-$k$ words ($k \le n$) with level-$k$ preimages in $E$. -/
  levelEquiv : ∀ k : Fin (n + 1),
    List.Vector (Fin d) k.1 ≃ (iteratedPreimagePoly d p q k.1 t).rootSet E
  /-- Parent compatibility: moving to the parent drops the last letter of the word. -/
  parent_levelEquiv : ∀ (k : ℕ) (hk : k < n) (v : List.Vector (Fin d) k) (x : Fin d),
    iteratedPreimageParent h ht k
      (levelEquiv ⟨k + 1, Nat.succ_lt_succ hk⟩ ⟨v.toList ++ [x], by simp⟩) =
      levelEquiv ⟨k, Nat.lt_succ_of_lt hk⟩ v

/-- An infinite **preimage-tree labeling** identifying length-$n$ words over `Fin d` with level-$n$
preimage fibers in $E$ for all $n \in \mathbb{N}$, compatible with the parent map. -/
@[ext]
structure PreimageTreeLabeling {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) (E : Type*) [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] where
  /-- Bijection identifying length-$n$ words over `Fin d` with level-$n$ preimages in $E$. -/
  levelEquiv : ∀ n : ℕ, List.Vector (Fin d) n ≃ (iteratedPreimagePoly d p q n t).rootSet E
  /-- Parent compatibility: moving to the parent drops the last letter of the word. -/
  parent_levelEquiv : ∀ (n : ℕ) (v : List.Vector (Fin d) n) (x : Fin d),
    iteratedPreimageParent h ht n
      (levelEquiv (n + 1) ⟨v.toList ++ [x], by simp⟩) = levelEquiv n v

variable {E : Type*} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

/-- Restrict an infinite preimage-tree labeling to depth $n$. -/
def PreimageTreeLabeling.truncate {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} (T : PreimageTreeLabeling h ht E) (n : ℕ) :
    TruncatedPreimageTreeLabeling h ht E n where
  levelEquiv k := T.levelEquiv k.1
  parent_levelEquiv k _ v x := T.parent_levelEquiv k v x

/-- Restrict a depth-$n$ truncated preimage-tree labeling to depth $m \le n$. -/
def TruncatedPreimageTreeLabeling.castLE {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {m n : ℕ} (hmn : m ≤ n)
    (T : TruncatedPreimageTreeLabeling h ht E n) :
    TruncatedPreimageTreeLabeling h ht E m where
  levelEquiv k := T.levelEquiv (Fin.castLE (Nat.add_le_add_right hmn 1) k)
  parent_levelEquiv k hk v x := T.parent_levelEquiv k (lt_of_lt_of_le hk hmn) v x

private def vectorSnocEquiv (X : Type*) (n : ℕ) :
    List.Vector X n × X ≃ List.Vector X (n + 1) where
  toFun vx := ⟨vx.1.toList ++ [vx.2], by simp⟩
  invFun w :=
    have hne : w.toList ≠ [] := List.ne_nil_of_length_pos (by simp)
    (⟨w.toList.dropLast, by simp⟩, w.toList.getLast hne)
  left_inv := fun ⟨⟨l, _⟩, x⟩ ↦ Prod.ext (List.Vector.eq _ _ (by simp [List.Vector.toList]))
    (by simp [List.Vector.toList])
  right_inv := fun ⟨l, hl⟩ ↦ List.Vector.eq _ _ (by
    simpa [List.Vector.toList] using List.dropLast_append_getLast
      (List.ne_nil_of_length_pos (by omega : 0 < l.length)))

private noncomputable def levelZeroEquiv {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    {t : L} (ht : Transcendental K t) :
    List.Vector (Fin d) 0 ≃ (iteratedPreimagePoly d p q 0 t).rootSet E where
  toFun _ := ⟨algebraMap L E t, by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 0 ht), iteratedPreimagePoly_zero,
      aeval_sub, aeval_X, aeval_C, sub_self]⟩
  invFun _ := List.Vector.nil
  left_inv _ := List.Vector.eq_of_length_zero rfl _ _
  right_inv z := Subtype.ext <| by
    have hz0 : aeval (z : E) (X - C t) = 0 := by
      simpa [iteratedPreimagePoly_zero] using aeval_eq_zero_of_mem_rootSet z.2
    rw [aeval_sub, aeval_X, aeval_C, sub_eq_zero] at hz0; exact hz0.symm

private noncomputable def liftLevelEquiv {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) {t : L} (ht : Transcendental K t) (n : ℕ)
    (hsep : (iteratedPreimagePoly d p q (n + 1) t).Separable)
    (hsplit : ((iteratedPreimagePoly d p q (n + 1) t).map (algebraMap L E)).Splits)
    (e : List.Vector (Fin d) n ≃ (iteratedPreimagePoly d p q n t).rootSet E) :
    {e' : List.Vector (Fin d) (n + 1) ≃ (iteratedPreimagePoly d p q (n + 1) t).rootSet E //
      ∀ (v : List.Vector (Fin d) n) (x : Fin d),
        iteratedPreimageParent h ht n (e' ⟨v.toList ++ [x], by simp⟩) = e v} := by
  classical
  let φ : ∀ w : (iteratedPreimagePoly d p q n t).rootSet E,
      Fin d ≃ {z // iteratedPreimageParent h ht n z = w} := fun w ↦
    (Finite.equivFinOfCardEq
      (card_fiber_iteratedPreimageParent (E := E) hd h n ht hsep hsplit w)).symm
  let sigEquiv : (List.Vector (Fin d) n × Fin d) ≃
      Σ w : (iteratedPreimagePoly d p q n t).rootSet E,
        {z // iteratedPreimageParent h ht n z = w} :=
    (Equiv.sigmaEquivProd _ _).symm.trans
      (Equiv.sigmaCongr e (fun v ↦ φ (e v) :
        ∀ v, Fin d ≃ {z // iteratedPreimageParent h ht n z = e v}))
  refine ⟨(vectorSnocEquiv (Fin d) n).symm.trans
    (sigEquiv.trans (Equiv.sigmaFiberEquiv (iteratedPreimageParent h ht n))), fun v x ↦ ?_⟩
  have hsnoc : (vectorSnocEquiv (Fin d) n).symm ⟨v.toList ++ [x], by simp⟩ = (v, x) :=
    (vectorSnocEquiv (Fin d) n).symm_apply_apply (v, x)
  change iteratedPreimageParent h ht n
    (Equiv.sigmaFiberEquiv (iteratedPreimageParent h ht n)
      (sigEquiv ((vectorSnocEquiv (Fin d) n).symm ⟨v.toList ++ [x], by simp⟩))) = e v
  rw [hsnoc]; exact (φ (e v) x).2

private noncomputable def buildInfiniteEquiv {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) {t : L} (ht : Transcendental K t)
    (hsep : ∀ n : ℕ, (iteratedPreimagePoly d p q n t).Separable)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits) :
    ∀ n : ℕ, List.Vector (Fin d) n ≃ (iteratedPreimagePoly d p q n t).rootSet E
  | 0 => levelZeroEquiv h ht
  | n + 1 =>
    (liftLevelEquiv hd h ht n (hsep (n + 1)) (hsplit (n + 1))
      (buildInfiniteEquiv hd h ht hsep hsplit n)).1

/-- **Existence of an infinite preimage-tree labeling** under separability and splitting at every
level ($d > 0$). -/
theorem nonempty_preimageTreeLabeling {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) {t : L} (ht : Transcendental K t)
    (hsep : ∀ n : ℕ, (iteratedPreimagePoly d p q n t).Separable)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits) :
    Nonempty (PreimageTreeLabeling h ht E) :=
  ⟨⟨buildInfiniteEquiv hd h ht hsep hsplit, fun n v x ↦
    (liftLevelEquiv hd h ht n (hsep (n + 1)) (hsplit (n + 1))
      (buildInfiniteEquiv hd h ht hsep hsplit n)).2 v x⟩⟩

/-- **Existence of a finite-depth preimage-tree labeling** whenever $d > 0$ and
`iteratedPreimagePoly d p q n t` is separable and splits over $E$. -/
theorem nonempty_truncatedPreimageTreeLabeling {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) {t : L} (ht : Transcendental K t)
    (hsep : (iteratedPreimagePoly d p q n t).Separable)
    (hsplit : ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits) :
    Nonempty (TruncatedPreimageTreeLabeling h ht E n) := by
  induction n with
  | zero =>
    refine ⟨⟨fun k ↦ ?_, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩⟩
    match k with | ⟨0, _⟩ => exact levelZeroEquiv h ht
  | succ m ih =>
    obtain ⟨T⟩ := ih (separable_iteratedPreimagePoly_of_succ hd h m ht hsep)
      (splits_iteratedPreimagePoly_of_succ hd h m ht hsplit)
    let lifted := liftLevelEquiv hd h ht m hsep hsplit (T.levelEquiv (Fin.last m))
    let f : ∀ k : Fin (m + 2),
        List.Vector (Fin d) k.1 ≃ (iteratedPreimagePoly d p q k.1 t).rootSet E := fun k ↦
      if hk : k.1 ≤ m then T.levelEquiv ⟨k.1, Nat.lt_succ_of_le hk⟩
      else (by omega : k.1 = m + 1) ▸ lifted.1
    refine ⟨⟨f, fun k hk v x ↦ ?_⟩⟩
    by_cases hkm : k < m
    · simp only [f, show k + 1 ≤ m from hkm, show k ≤ m from le_of_lt hkm, ↓reduceDIte]
      exact T.parent_levelEquiv k hkm v x
    · obtain rfl : k = m := by omega
      simp only [f, show ¬ k + 1 ≤ k by omega, le_rfl, ↓reduceDIte]; exact lifted.2 v x

/-- The **infinite preimage field** $K_\infty = L(\bigcup_{n \ge 0} f^{-n}(t))$ inside
`AlgebraicClosure L`. -/
noncomputable def iteratedPreimageField (d : ℕ) (p q : K[X]) (t : L) :
    IntermediateField L (AlgebraicClosure L) :=
  ⨆ n : ℕ, IntermediateField.adjoin L
    ((iteratedPreimagePoly d p q n t).rootSet (AlgebraicClosure L))

/-- Definitional unfolding of `Polynomial.iteratedPreimageField`. -/
lemma iteratedPreimageField_def (d : ℕ) (p q : K[X]) (t : L) :
    iteratedPreimageField d p q t =
      ⨆ n : ℕ, IntermediateField.adjoin L
        ((iteratedPreimagePoly d p q n t).rootSet (AlgebraicClosure L)) := rfl

/-- The infinite preimage field `iteratedPreimageField d p q t` is a normal extension of $L$. -/
instance normal_iteratedPreimageField (d : ℕ) (p q : K[X]) (t : L) :
    Normal L (iteratedPreimageField d p q t) := by
  rw [iteratedPreimageField_def]
  exact IntermediateField.normal_iSup (h := fun n ↦
    Normal.of_isSplittingField (p := iteratedPreimagePoly d p q n t)
      (hFEp := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)))

/-- Every $n$-th iterated preimage polynomial splits over `iteratedPreimageField d p q t`. -/
theorem splits_iteratedPreimagePoly_iteratedPreimageField (d : ℕ) (p q : K[X]) (t : L) (n : ℕ) :
    ((iteratedPreimagePoly d p q n t).map
      (algebraMap L (iteratedPreimageField d p q t))).Splits := by
  have hle : IntermediateField.adjoin L
      ((iteratedPreimagePoly d p q n t).rootSet (AlgebraicClosure L)) ≤
      iteratedPreimageField d p q t :=
    le_iSup (fun m ↦ IntermediateField.adjoin L
      ((iteratedPreimagePoly d p q m t).rootSet (AlgebraicClosure L))) n
  have hsp := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((iteratedPreimagePoly d p q n t).map (algebraMap L (AlgebraicClosure L))))
  have hmaps : (iteratedPreimagePoly d p q n t).map
      (algebraMap L (iteratedPreimageField d p q t)) =
      ((iteratedPreimagePoly d p q n t).map (algebraMap L _)).map
        (IntermediateField.inclusion hle).toRingHom := by rw [Polynomial.map_map]; rfl
  rw [hmaps]; exact hsp.splits.map (IntermediateField.inclusion hle).toRingHom

/-- `iteratedPreimageField d p q t` is generated over $L$ by the union of all level-$n$ root
sets. -/
theorem adjoin_iUnion_rootSet_iteratedPreimageField_eq_top (d : ℕ) (p q : K[X]) (t : L) :
    IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet (iteratedPreimageField d p q t)) = ⊤ := by
  set Kinf := iteratedPreimageField d p q t
  rw [eq_top_iff]; intro x _
  have hx_mem : (x : AlgebraicClosure L) ∈ IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet (AlgebraicClosure L)) := by
    rw [IntermediateField.adjoin_iUnion]; exact x.2
  have hsub : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet (AlgebraicClosure L)) ≤
      (IntermediateField.adjoin L
        (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet Kinf)).map Kinf.val := by
    rw [IntermediateField.adjoin_le_iff]; rintro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hyK : y ∈ Kinf := le_iSup (fun m ↦ IntermediateField.adjoin L
      ((iteratedPreimagePoly d p q m t).rootSet (AlgebraicClosure L))) n
      (IntermediateField.subset_adjoin L _ hn)
    refine ⟨⟨y, hyK⟩, IntermediateField.subset_adjoin L _ (Set.mem_iUnion.mpr ⟨n, ?_⟩), rfl⟩
    rw [mem_rootSet] at hn ⊢
    exact ⟨hn.1, Kinf.val.injective (by
      simpa using (aeval_algHom_apply Kinf.val (⟨y, hyK⟩ : Kinf)
        (iteratedPreimagePoly d p q n t)).symm.trans hn.2)⟩
  obtain ⟨y, hy, hyx⟩ := hsub hx_mem
  exact Subtype.ext hyx ▸ hy

/-- Whenever $d > 0$ and every `iteratedPreimagePoly d p q n t` is separable,
`iteratedPreimageField d p q t` admits an infinite preimage-tree labeling. -/
theorem nonempty_preimageTreeLabeling_iteratedPreimageField {d : ℕ} (hd : 0 < d) {p q : K[X]}
    (h : IsRationalMapPair d p q) {t : L} (ht : Transcendental K t)
    (hsep : ∀ n : ℕ, (iteratedPreimagePoly d p q n t).Separable) :
    Nonempty (PreimageTreeLabeling h ht (iteratedPreimageField d p q t)) :=
  nonempty_preimageTreeLabeling hd h ht hsep
    (splits_iteratedPreimagePoly_iteratedPreimageField d p q t)

/-! #### Arboreal Galois Homomorphisms -/

private lemma vector_perm_congr_length {X : Type*} (p : ∀ n : ℕ, Equiv.Perm (List.Vector X n))
    {n m : ℕ} (h : m = n) (u : List.Vector X n) (hu : u.toList.length = m) :
    (p m ⟨u.toList, hu⟩).toList = (p n u).toList := by
  subst h; congr 1

private lemma listOfLevelPerms_comp {X : Type*} {p q : ∀ n : ℕ, Equiv.Perm (List.Vector X n)}
    (hpq : ∀ n : ℕ, p n * q n = 1) (w : List X) :
    (p (q w.length ⟨w, rfl⟩).toList.length
      ⟨(q w.length ⟨w, rfl⟩).toList, rfl⟩).toList = w := by
  rw [vector_perm_congr_length p (List.Vector.toList_length _) (q w.length ⟨w, rfl⟩) rfl]
  exact congrArg List.Vector.toList (show (p w.length * q w.length) ⟨w, rfl⟩ = ⟨w, rfl⟩ by
    rw [hpq w.length]; rfl)

private lemma listOfLevelPerms_mul_eq {X : Type*} {p q r : ∀ n : ℕ, Equiv.Perm (List.Vector X n)}
    (hpqr : ∀ n : ℕ, r n = p n * q n) (w : List X) :
    (r w.length ⟨w, rfl⟩).toList =
      (p (q w.length ⟨w, rfl⟩).toList.length ⟨(q w.length ⟨w, rfl⟩).toList, rfl⟩).toList := by
  rw [vector_perm_congr_length p (List.Vector.toList_length _) (q w.length ⟨w, rfl⟩) rfl,
    hpqr w.length]; rfl

private lemma prefix_of_parent_compat {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {n : ℕ}
    (e_k : List.Vector (Fin d) n ≃ (iteratedPreimagePoly d p q n t).rootSet E)
    (e_succ : List.Vector (Fin d) (n + 1) ≃ (iteratedPreimagePoly d p q (n + 1) t).rootSet E)
    (hpar : ∀ (v : List.Vector (Fin d) n) (x : Fin d),
      iteratedPreimageParent h ht n (e_succ ⟨v.toList ++ [x], by simp⟩) = e_k v)
    (σ : E ≃ₐ[L] E) (v : List.Vector (Fin d) n) (x : Fin d) :
    (e_k.symm (algEquivRootPerm _ σ (e_k v))).toList <+:
      (e_succ.symm (algEquivRootPerm _ σ (e_succ ⟨v.toList ++ [x], by simp⟩))).toList := by
  set w := e_succ.symm (algEquivRootPerm _ σ (e_succ ⟨v.toList ++ [x], by simp⟩))
  obtain ⟨⟨u, y⟩, hwu⟩ := (vectorSnocEquiv (Fin d) n).surjective w
  have hw_list : w.toList = u.toList ++ [y] := by rw [← hwu]; rfl
  have hu_eq : u = e_k.symm (algEquivRootPerm _ σ (e_k v)) := by
    apply e_k.injective
    rw [Equiv.apply_symm_apply, ← hpar u y,
      show e_succ ⟨u.toList ++ [y], by simp⟩ = e_succ w from
        congrArg e_succ (List.Vector.eq _ _ hw_list.symm),
      Equiv.apply_symm_apply, iteratedPreimageParent_algEquiv, hpar v x]
  rw [hw_list, hu_eq]; exact List.prefix_append _ _

private lemma prefix_of_parent_compat_list {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} (T : PreimageTreeLabeling h ht E)
    (σ : E ≃ₐ[L] E) (v s : List (Fin d)) (x : Fin d) :
    ((T.levelEquiv (v ++ s).length).symm.permCongr (algEquivRootPerm _ σ) ⟨v ++ s, rfl⟩).toList <+:
      ((T.levelEquiv (v ++ (s ++ [x])).length).symm.permCongr
        (algEquivRootPerm _ σ) ⟨v ++ (s ++ [x]), rfl⟩).toList := by
  have hlen : (v ++ s).length + 1 = (v ++ (s ++ [x])).length := by simp [Nat.add_assoc]
  have hstep := prefix_of_parent_compat (T.levelEquiv (v ++ s).length)
    (T.levelEquiv ((v ++ s).length + 1)) (T.parent_levelEquiv (v ++ s).length)
    σ ⟨v ++ s, rfl⟩ x
  let u2 : List.Vector (Fin d) ((v ++ s).length + 1) :=
    ⟨(v ++ s) ++ [x], by simp only [List.length_append, List.length_singleton]⟩
  have hvc := vector_perm_congr_length
    (fun m ↦ (T.levelEquiv m).symm.permCongr (algEquivRootPerm _ σ))
    hlen.symm u2 (by simp [u2])
  have heq : (⟨u2.toList, by simp [u2]⟩ :
      List.Vector (Fin d) (v ++ (s ++ [x])).length) = ⟨v ++ (s ++ [x]), rfl⟩ :=
    List.Vector.eq _ _ (by simp [u2, List.append_assoc])
  rw [heq] at hvc
  rw [hvc]
  exact hstep

omit [Algebra K E] [IsScalarTower K L E] in
private lemma permCongr_algEquivRootPerm_one {d : ℕ} {p q : K[X]} {t : L} {n : ℕ}
    (e : List.Vector (Fin d) n ≃ (iteratedPreimagePoly d p q n t).rootSet E) :
    e.symm.permCongr (algEquivRootPerm _ (1 : E ≃ₐ[L] E)) = 1 := by
  ext v; simp [algEquivRootPerm]

omit [Algebra K E] [IsScalarTower K L E] in
private lemma permCongr_algEquivRootPerm_mul {d : ℕ} {p q : K[X]} {t : L} {n : ℕ}
    (e : List.Vector (Fin d) n ≃ (iteratedPreimagePoly d p q n t).rootSet E) (σ τ : E ≃ₐ[L] E) :
    e.symm.permCongr (algEquivRootPerm _ (σ * τ)) =
      e.symm.permCongr (algEquivRootPerm _ σ) * e.symm.permCongr (algEquivRootPerm _ τ) := by
  ext v; simp [algEquivRootPerm]

end TreeLabelingsAndArborealHom

end Polynomial

end

public section

namespace Polynomial

section TreeLabelingsAndArborealHom

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {E : Type*} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

/-- **Arboreal Galois representation**: given a preimage-tree labeling `T`, every automorphism
$\sigma \in \mathrm{Aut}_L(E)$ induces a rooted tree automorphism in `TreeAut (Fin d)`. -/
noncomputable def arborealGalHom {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} (T : PreimageTreeLabeling h ht E) :
    (E ≃ₐ[L] E) →* TreeAut (Fin d) where
  toFun σ :=
    ⟨{ toFun := fun w ↦ ((T.levelEquiv w.length).symm.permCongr
         (algEquivRootPerm _ σ) ⟨w, rfl⟩).toList
       invFun := fun w ↦ ((T.levelEquiv w.length).symm.permCongr
         (algEquivRootPerm _ σ⁻¹) ⟨w, rfl⟩).toList
       left_inv := listOfLevelPerms_comp
         (p := fun n ↦ (T.levelEquiv n).symm.permCongr (algEquivRootPerm _ σ⁻¹))
         (q := fun n ↦ (T.levelEquiv n).symm.permCongr (algEquivRootPerm _ σ)) fun n ↦ by
         rw [← permCongr_algEquivRootPerm_mul, inv_mul_cancel, permCongr_algEquivRootPerm_one]
       right_inv := listOfLevelPerms_comp
         (p := fun n ↦ (T.levelEquiv n).symm.permCongr (algEquivRootPerm _ σ))
         (q := fun n ↦ (T.levelEquiv n).symm.permCongr (algEquivRootPerm _ σ⁻¹)) fun n ↦ by
         rw [← permCongr_algEquivRootPerm_mul, mul_inv_cancel, permCongr_algEquivRootPerm_one] },
      fun w ↦ List.Vector.toList_length _,
      fun {v w} ⟨s, hs⟩ ↦ by
        subst hs
        induction s using List.reverseRecOn with
        | nil => simp
        | append_singleton s x ih =>
          exact (ih (List.prefix_append _ _)).trans (prefix_of_parent_compat_list T σ v s x)⟩
  map_one' := TreeAut.ext fun w ↦ by
    change ((T.levelEquiv w.length).symm.permCongr (algEquivRootPerm _ (1 : E ≃ₐ[L] E))
      ⟨w, rfl⟩).toList = w
    rw [permCongr_algEquivRootPerm_one]; rfl
  map_mul' σ τ := TreeAut.ext fun w ↦
    listOfLevelPerms_mul_eq (fun n ↦ permCongr_algEquivRootPerm_mul (T.levelEquiv n) σ τ) w

/-- Explicit level-$n$ action formula for `Polynomial.arborealGalHom`. -/
@[simp, grind =]
theorem levelHom_arborealGalHom {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} (T : PreimageTreeLabeling h ht E)
    (n : ℕ) (σ : E ≃ₐ[L] E) (v : List.Vector (Fin d) n) :
    T.levelEquiv n (TreeAut.levelHom n (arborealGalHom T σ) v) =
      ⟨σ (T.levelEquiv n v : E), algEquiv_mem_rootSet _ σ (T.levelEquiv n v).2⟩ := by
  have h1 : (TreeAut.levelHom n (arborealGalHom T σ) v).toList =
      ((T.levelEquiv n).symm (algEquivRootPerm _ σ (T.levelEquiv n v))).toList := by
    rw [TreeAut.levelHom_toList]; rcases v with ⟨l, rfl⟩; rfl
  rw [List.Vector.eq _ _ h1, Equiv.apply_symm_apply]; rfl

private lemma truncatedArborealGalHom_isTruncated {d : ℕ} {p q : K[X]}
    {h : IsRationalMapPair d p q} {t : L} {ht : Transcendental K t} {n : ℕ}
    (T : TruncatedPreimageTreeLabeling h ht E n) (σ : E ≃ₐ[L] E) :
    IsTruncatedTreeAut (fun k ↦ (T.levelEquiv k).symm.permCongr (algEquivRootPerm _ σ)) := by
  intro i j v w hvw
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
    (show i.1 ≤ j.1 by simpa [v.toList_length, w.toList_length] using hvw.length_le)
  suffices hgen : ∀ (m : ℕ) (j : Fin (n + 1)) (w : List.Vector (Fin d) j.1),
      j.1 = i.1 + m → v.toList <+: w.toList →
      ((T.levelEquiv i).symm.permCongr (algEquivRootPerm _ σ) v).toList <+:
        ((T.levelEquiv j).symm.permCongr (algEquivRootPerm _ σ) w).toList from
    hgen m j w hm hvw
  intro m
  induction m with
  | zero =>
    intro j w hj hvw'
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    have hw_eq : w = v := List.Vector.eq _ _ <| by
      rw [List.prefix_iff_eq_take, v.toList_length] at hvw'
      exact (List.take_of_length_le (by simp [w.toList_length])).symm.trans hvw'.symm
    subst hw_eq; exact List.prefix_rfl
  | succ m ih =>
    intro j w hj hvw'
    have hm1 : i.1 + m < n := by have := j.2; omega
    let j' : Fin (n + 1) := ⟨i.1 + m, Nat.lt_succ_of_lt hm1⟩
    have hj_eq : j = ⟨(i.1 + m) + 1, Nat.succ_lt_succ hm1⟩ := Fin.ext (by omega)
    subst hj_eq
    obtain ⟨⟨u', x⟩, hu'⟩ := (vectorSnocEquiv (Fin d) (i.1 + m)).surjective w
    have hw_list : w.toList = u'.toList ++ [x] := by rw [← hu']; rfl
    have hvu' : v.toList <+: u'.toList := by
      rw [List.prefix_iff_eq_take] at hvw' ⊢
      rwa [hw_list, List.take_append_of_le_length (by simp [v.toList_length, u'.toList_length])]
        at hvw'
    refine (ih j' u' rfl hvu').trans ?_
    have hstep := prefix_of_parent_compat (T.levelEquiv j')
      (T.levelEquiv ⟨i.1 + m + 1, Nat.succ_lt_succ hm1⟩) (T.parent_levelEquiv (i.1 + m) hm1)
      σ u' x
    simpa [Equiv.permCongr_apply,
      show (⟨u'.toList ++ [x], by simp⟩ : List.Vector (Fin d) (i.1 + m + 1)) = w from
        List.Vector.eq _ _ hw_list.symm] using hstep

/-- **Finite-depth arboreal Galois representation**: given a depth-$n$ preimage-tree labeling
`T`, every $\sigma \in \mathrm{Aut}_L(E)$ induces a truncated tree automorphism in
`TruncatedTreeAut (Fin d) n`. -/
noncomputable def truncatedArborealGalHom {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {n : ℕ} (T : TruncatedPreimageTreeLabeling h ht E n) :
    (E ≃ₐ[L] E) →* TruncatedTreeAut (Fin d) n where
  toFun σ := ⟨_, truncatedArborealGalHom_isTruncated T σ⟩
  map_one' := TruncatedTreeAut.ext fun k v ↦ by
    rw [TruncatedTreeAut.levelHom_def]
    change ((T.levelEquiv k).symm.permCongr (algEquivRootPerm _ (1 : E ≃ₐ[L] E)) v) = v
    rw [permCongr_algEquivRootPerm_one]; rfl
  map_mul' σ τ := TruncatedTreeAut.ext fun k v ↦ by
    simp only [TruncatedTreeAut.levelHom_def]
    change ((T.levelEquiv k).symm.permCongr (algEquivRootPerm _ (σ * τ)) v) =
      ((T.levelEquiv k).symm.permCongr (algEquivRootPerm _ σ)
        ((T.levelEquiv k).symm.permCongr (algEquivRootPerm _ τ) v))
    rw [permCongr_algEquivRootPerm_mul]; rfl

/-- Explicit level-$k$ action formula for `Polynomial.truncatedArborealGalHom`. -/
@[simp, grind =]
theorem levelHom_truncatedArborealGalHom {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {n : ℕ} (T : TruncatedPreimageTreeLabeling h ht E n)
    (k : Fin (n + 1)) (σ : E ≃ₐ[L] E) (v : List.Vector (Fin d) k.1) :
    T.levelEquiv k (TruncatedTreeAut.levelHom k (truncatedArborealGalHom T σ) v) =
      ⟨σ (T.levelEquiv k v : E), algEquiv_mem_rootSet _ σ (T.levelEquiv k v).2⟩ := by
  rw [TruncatedTreeAut.levelHom_def]
  change T.levelEquiv k (((T.levelEquiv k).symm.permCongr (algEquivRootPerm _ σ)) v) = _
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl

/-- **Exact compatibility with `TreeAut.truncHom`**: truncating `arborealGalHom T σ` to depth $n$
equals `truncatedArborealGalHom (T.truncate n) σ`. -/
@[simp, grind =]
theorem truncHom_arborealGalHom {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} (T : PreimageTreeLabeling h ht E) (n : ℕ) (σ : E ≃ₐ[L] E) :
    TreeAut.truncHom n (arborealGalHom T σ) = truncatedArborealGalHom (T.truncate n) σ := by
  refine TruncatedTreeAut.ext fun k v ↦ (T.levelEquiv k.1).injective ?_
  rw [TruncatedTreeAut.levelHom_truncHom, levelHom_arborealGalHom]
  exact (levelHom_truncatedArborealGalHom (T.truncate n) k σ v).symm

/-- **Exact compatibility with `TruncatedTreeAut.castLE`**: restricting
`truncatedArborealGalHom T σ` from depth $n$ to depth $m \le n$ equals
`truncatedArborealGalHom (T.castLE hmn) σ`. -/
@[simp, grind =]
theorem castLE_truncatedArborealGalHom {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {m n : ℕ} (hmn : m ≤ n)
    (T : TruncatedPreimageTreeLabeling h ht E n) (σ : E ≃ₐ[L] E) :
    TruncatedTreeAut.castLE hmn (truncatedArborealGalHom T σ) =
      truncatedArborealGalHom (T.castLE hmn) σ := by
  refine TruncatedTreeAut.ext fun k v ↦ ((T.castLE hmn).levelEquiv k).injective ?_
  rw [TruncatedTreeAut.levelHom_castLE, levelHom_truncatedArborealGalHom]
  exact levelHom_truncatedArborealGalHom T (Fin.castLE (Nat.add_le_add_right hmn 1) k) σ v

private lemma algEquiv_eq_of_eqOn_adjoin_eq_top {S : Set E}
    (hgen : IntermediateField.adjoin L S = ⊤) {σ τ : E ≃ₐ[L] E}
    (heq : ∀ x ∈ S, σ x = τ x) : σ = τ := by
  let eqF : IntermediateField L E :=
    { carrier := {x : E | σ x = τ x}
      add_mem' := fun hx hy ↦ by
        change σ (_ + _) = τ (_ + _); rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
      zero_mem' := by change σ 0 = τ 0; simp
      mul_mem' := fun hx hy ↦ by
        change σ (_ * _) = τ (_ * _); rw [map_mul, map_mul]
        exact congrArg₂ (· * ·) hx hy
      one_mem' := by change σ 1 = τ 1; simp
      inv_mem' := fun {x} hx ↦ by
        change σ x⁻¹ = τ x⁻¹; rw [map_inv₀, map_inv₀]
        exact congrArg Inv.inv (by simpa using hx)
      algebraMap_mem' := fun c ↦ by
        change σ (algebraMap L E c) = τ (algebraMap L E c); simp }
  exact DFunLike.ext _ _ fun x ↦
    (hgen ▸ IntermediateField.adjoin_le_iff.mpr heq : (⊤ : IntermediateField L E) ≤ eqF)
      IntermediateField.mem_top

/-- **Faithfulness of `arborealGalHom`**: when $E$ is generated over $L$ by all iterated
preimages $\bigcup_{n \ge 0} f^{-n}(t)$, `arborealGalHom T` is injective. -/
theorem arborealGalHom_injective {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} (T : PreimageTreeLabeling h ht E)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d p q n t).rootSet E) = ⊤) :
    Function.Injective (arborealGalHom T) := fun σ τ hστ ↦
  algEquiv_eq_of_eqOn_adjoin_eq_top hgen fun x hx ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v, hv⟩ := (T.levelEquiv n).surjective ⟨x, hn⟩
    have h1 := levelHom_arborealGalHom T n σ v
    rw [hστ] at h1
    have hval := congrArg (fun z : (iteratedPreimagePoly d p q n t).rootSet E ↦ (z : E))
      (h1.symm.trans (levelHom_arborealGalHom T n τ v))
    simpa [congrArg Subtype.val hv] using hval

/-- **Faithfulness of `truncatedArborealGalHom`**: when $E$ is generated over $L$ by the level-$n$
preimages, `truncatedArborealGalHom T` is injective. -/
theorem truncatedArborealGalHom_injective {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {n : ℕ} (T : TruncatedPreimageTreeLabeling h ht E n)
    (hgen : IntermediateField.adjoin L ((iteratedPreimagePoly d p q n t).rootSet E) = ⊤) :
    Function.Injective (truncatedArborealGalHom T) := fun σ τ hστ ↦
  algEquiv_eq_of_eqOn_adjoin_eq_top hgen fun x hx ↦ by
    obtain ⟨v, hv⟩ := (T.levelEquiv (Fin.last n)).surjective ⟨x, hx⟩
    have h1 := levelHom_truncatedArborealGalHom T (Fin.last n) σ v
    rw [hστ] at h1
    have hval := congrArg
      (fun z : (iteratedPreimagePoly d p q (Fin.last n).1 t).rootSet E ↦ (z : E))
      (h1.symm.trans (levelHom_truncatedArborealGalHom T (Fin.last n) τ v))
    simpa [congrArg Subtype.val hv] using hval

/-- Finite-level arboreal Galois representation
$\mathrm{Gal}_L(F_n) \to \mathrm{Aut}((\mathrm{Fin}\,d)^{[n]})$ on the splitting field of $F_n$. -/
noncomputable def Gal.truncatedArborealHom {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {n : ℕ}
    (T : TruncatedPreimageTreeLabeling h ht (iteratedPreimagePoly d p q n t).SplittingField n) :
    (iteratedPreimagePoly d p q n t).Gal →* TruncatedTreeAut (Fin d) n :=
  truncatedArborealGalHom T

/-- Unfolding `Gal.truncatedArborealHom` as `truncatedArborealGalHom`. -/
@[simp, grind =]
theorem Gal.truncatedArborealHom_apply {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {n : ℕ}
    (T : TruncatedPreimageTreeLabeling h ht (iteratedPreimagePoly d p q n t).SplittingField n)
    (σ : (iteratedPreimagePoly d p q n t).Gal) :
    Gal.truncatedArborealHom T σ = truncatedArborealGalHom T σ := by rfl

/-- **Faithfulness on the level-$n$ splitting field**: `Gal.truncatedArborealHom T` is injective. -/
theorem Gal.truncatedArborealHom_injective {d : ℕ} {p q : K[X]} {h : IsRationalMapPair d p q}
    {t : L} {ht : Transcendental K t} {n : ℕ}
    (T : TruncatedPreimageTreeLabeling h ht (iteratedPreimagePoly d p q n t).SplittingField n) :
    Function.Injective (Gal.truncatedArborealHom T) :=
  Polynomial.truncatedArborealGalHom_injective T <| eq_top_iff.mpr fun x _ ↦
    IntermediateField.algebra_adjoin_le_adjoin L _ (by rw [SplittingField.adjoin_rootSet]; trivial)

private lemma exists_gal_apply_root_eq [Normal L E] (f : L[X]) (hf : Irreducible f)
    (hsplit : (f.map (algebraMap L E)).Splits) (x y : f.rootSet E) :
    ∃ σ : E ≃ₐ[L] E, σ x.1 = y.1 := by
  have : Fact ((f.map (algebraMap L E)).Splits) := ⟨hsplit⟩
  obtain ⟨τ, hτ⟩ := (Polynomial.Gal.galAction_isPretransitive f E hf).exists_smul_eq x y
  obtain ⟨σ, rfl⟩ := Polynomial.Gal.restrict_surjective f E τ
  exact ⟨σ, by rw [← Polynomial.Gal.galActionHom_restrict f E σ]; exact congrArg Subtype.val hτ⟩

/-- **Level-transitivity of `arborealGalHom`**: whenever $E / L$ is normal and $F_n$ is
irreducible and splits in $E$, `(arborealGalHom T).range` acts transitively on level $n$. -/
theorem isPretransitive_level_arborealGalHom_range {d : ℕ} {p q : K[X]}
    {h : IsRationalMapPair d p q} {t : L} {ht : Transcendental K t} [Normal L E]
    (T : PreimageTreeLabeling h ht E) (n : ℕ)
    (hsplit : ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits)
    (hirr : Irreducible (iteratedPreimagePoly d p q n t)) :
    MulAction.IsPretransitive (arborealGalHom T).range (List.Vector (Fin d) n) := ⟨fun u v ↦ by
  obtain ⟨σ, hσ⟩ := exists_gal_apply_root_eq _ hirr hsplit (T.levelEquiv n u) (T.levelEquiv n v)
  refine ⟨⟨arborealGalHom T σ, σ, rfl⟩, (T.levelEquiv n).injective ?_⟩
  change T.levelEquiv n (TreeAut.levelHom n (arborealGalHom T σ) u) = T.levelEquiv n v
  rw [levelHom_arborealGalHom]; exact Subtype.ext hσ⟩

/-- **Level-transitivity of `truncatedArborealGalHom` on bottom level**: whenever $E / L$ is normal
and $F_n$ is irreducible over $L$ and splits in $E$, `(truncatedArborealGalHom T).range` acts
transitively on `List.Vector (Fin d) n`. -/
theorem isPretransitive_bottom_truncatedArborealGalHom_range {d : ℕ} {p q : K[X]}
    {h : IsRationalMapPair d p q} {t : L} {ht : Transcendental K t} [Normal L E]
    {n : ℕ} (T : TruncatedPreimageTreeLabeling h ht E n)
    (hsplit : ((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits)
    (hirr : Irreducible (iteratedPreimagePoly d p q n t)) :
    MulAction.IsPretransitive (truncatedArborealGalHom T).range (List.Vector (Fin d) n) :=
  ⟨fun u v ↦ by
    obtain ⟨σ, hσ⟩ := exists_gal_apply_root_eq _ hirr hsplit
      (T.levelEquiv (Fin.last n) u) (T.levelEquiv (Fin.last n) v)
    refine ⟨⟨truncatedArborealGalHom T σ, σ, rfl⟩, (T.levelEquiv (Fin.last n)).injective ?_⟩
    rw [Subgroup.smul_def,
      TruncatedTreeAut.smul_eq_levelPerm le_rfl (truncatedArborealGalHom T σ) u]
    change T.levelEquiv (Fin.last n)
      (TruncatedTreeAut.levelHom (Fin.last n) (truncatedArborealGalHom T σ) u) = _
    rw [levelHom_truncatedArborealGalHom]
    exact Subtype.ext hσ⟩

/-- **Compatibility across splitting fields via `TreeAut.truncHom` and `Polynomial.Gal.restrict`**:
intertwining the bottom-level labelings along $\mathrm{Split}_L(F_n) \hookrightarrow E$ makes
`TreeAut.truncHom n ∘ arborealGalHom T` coincide with
`Gal.truncatedArborealHom T_n ∘ Gal.restrict F_n E`. -/
theorem Gal.truncHom_arborealGalHom_eq_restrict {d : ℕ} {p q : K[X]}
    {h : IsRationalMapPair d p q} {t : L} {ht : Transcendental K t}
    (T : PreimageTreeLabeling h ht E) (n : ℕ)
    [Fact (((iteratedPreimagePoly d p q n t).map (algebraMap L E)).Splits)]
    (T_n : TruncatedPreimageTreeLabeling h ht (iteratedPreimagePoly d p q n t).SplittingField n)
    (hcompat : ∀ (v : List.Vector (Fin d) n),
      (IsScalarTower.toAlgHom L (iteratedPreimagePoly d p q n t).SplittingField E)
        (T_n.levelEquiv (Fin.last n) v : (iteratedPreimagePoly d p q n t).SplittingField) =
        (T.levelEquiv n v : E))
    (σ : E ≃ₐ[L] E) :
    TreeAut.truncHom n (arborealGalHom T σ) =
      Gal.truncatedArborealHom T_n
        (Polynomial.Gal.restrict (iteratedPreimagePoly d p q n t) E σ) := by
  apply TruncatedTreeAut.bottomHom_injective; ext1 v; apply (T.levelEquiv n).injective
  rw [TruncatedTreeAut.bottomHom_truncHom, levelHom_arborealGalHom,
    Gal.truncatedArborealHom_apply]
  apply Subtype.ext; change σ (T.levelEquiv n v : E) = _; rw [← hcompat]
  let ι := IsScalarTower.toAlgHom L (iteratedPreimagePoly d p q n t).SplittingField E
  let σr := Polynomial.Gal.restrict (iteratedPreimagePoly d p q n t) E σ
  have h1 : (T_n.levelEquiv (Fin.last n)
        (TruncatedTreeAut.bottomHom (truncatedArborealGalHom T_n σr) v) :
        (iteratedPreimagePoly d p q n t).SplittingField) =
      σr (T_n.levelEquiv (Fin.last n) v : _) :=
    congrArg Subtype.val (levelHom_truncatedArborealGalHom T_n (Fin.last n) σr v)
  have h2 : ι (σr (T_n.levelEquiv (Fin.last n) v : _)) =
      σ (ι (T_n.levelEquiv (Fin.last n) v : _)) := by
    simp only [ι, IsScalarTower.coe_toAlgHom', σr, Polynomial.Gal.restrict]
    exact AlgEquiv.restrictNormal_commutes σ _ _
  calc σ (ι (T_n.levelEquiv (Fin.last n) v : _))
      = ι (σr (T_n.levelEquiv (Fin.last n) v : _)) := h2.symm
    _ = ι (T_n.levelEquiv (Fin.last n)
          (TruncatedTreeAut.bottomHom (truncatedArborealGalHom T_n σr) v) : _) := by rw [← h1]
    _ = (T.levelEquiv n (TruncatedTreeAut.bottomHom (truncatedArborealGalHom T_n σr) v) : E) :=
          hcompat _

end TreeLabelingsAndArborealHom

/-! ### 5. Positive and Sharpness Witnesses -/

section Witnesses

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma ratFunc_rat_algebra_eq :
    (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
      RatFunc.instAlgebraOfPolynomial ℚ ℚ :=
  Algebra.algebra_ext _ _ fun _ ↦ congrFun (congrArg DFunLike.coe (Subsingleton.elim _ _)) _

/-- Transcendence of `RatFunc.X` over `ℚ` under the canonical `RatFunc ℚ` algebra instance. -/
lemma transcendental_ratFunc_X_rat : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  convert RatFunc.transcendental_X (K := ℚ); exact ratFunc_rat_algebra_eq

/-- Concrete positive witness: $(X^2 + 1, 1)$ over $\mathbb{Q}$ is a rational map pair of degree
$2$. -/
theorem isRationalMapPair_X_sq_add_one_one_rat :
    IsRationalMapPair 2 (X ^ 2 + 1 : ℚ[X]) 1 := by
  simpa [map_one] using isRationalMapPair_X_pow_add_C_one (K := ℚ) (d := 2) (by omega) 1

/-- Over $\mathbb{Q}(t)$, every iterated preimage polynomial of $X^2 + 1$ is irreducible. -/
theorem irreducible_iteratedPreimagePoly_X_sq_add_one_rat (n : ℕ) :
    Irreducible (iteratedPreimagePoly 2 (X ^ 2 + 1 : ℚ[X]) 1 n (RatFunc.X : RatFunc ℚ)) := by
  convert irreducible_iteratedPreimagePoly_ratFunc isRationalMapPair_X_sq_add_one_one_rat
    (n := n) (one_le_pow₀ (by omega))
  exact ratFunc_rat_algebra_eq

/-- Over $\mathbb{Q}(t)$, the $n$-th iterated preimage fiber of $t$ under $X^2 + 1$ inside
`AlgebraicClosure (RatFunc ℚ)` has exact cardinality $2^n$. -/
theorem card_rootSet_iteratedPreimagePoly_X_sq_add_one_rat (n : ℕ) :
    Nat.card ((iteratedPreimagePoly 2 (X ^ 2 + 1 : ℚ[X]) 1 n
      (RatFunc.X : RatFunc ℚ)).rootSet (AlgebraicClosure (RatFunc ℚ))) = 2 ^ n :=
  card_rootSet_iteratedPreimagePoly_of_charZero (by omega)
    isRationalMapPair_X_sq_add_one_one_rat n transcendental_ratFunc_X_rat (IsAlgClosed.splits _)

/-- Over $\mathbb{Q}(t)$, the infinite preimage field of $X^2 + 1$ admits a full binary
preimage-tree labeling. -/
theorem nonempty_preimageTreeLabeling_X_sq_add_one_rat :
    Nonempty (PreimageTreeLabeling isRationalMapPair_X_sq_add_one_one_rat
      transcendental_ratFunc_X_rat
      (iteratedPreimageField 2 (X ^ 2 + 1 : ℚ[X]) 1 (RatFunc.X : RatFunc ℚ))) :=
  nonempty_preimageTreeLabeling_iteratedPreimageField (by omega)
    isRationalMapPair_X_sq_add_one_one_rat transcendental_ratFunc_X_rat
    (fun n ↦ separable_iteratedPreimagePoly_of_charZero (by omega)
      isRationalMapPair_X_sq_add_one_one_rat n transcendental_ratFunc_X_rat)

/-- Positive-characteristic witness: over $\mathbb{F}_3(t)$ ($\mathrm{char} = 3 \nmid 2$), every
iterated preimage fiber of $X^2 + 1$ has cardinality $2^n$. -/
theorem card_rootSet_iteratedPreimagePoly_X_sq_add_one_zmod3 (n : ℕ) :
    Nat.card ((iteratedPreimagePoly 2 (X ^ 2 + 1 : (ZMod 3)[X]) 1 n
      (RatFunc.X : RatFunc (ZMod 3))).rootSet (AlgebraicClosure (RatFunc (ZMod 3)))) = 2 ^ n := by
  have hd3 : ((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  simpa [map_one] using
    card_rootSet_iteratedPreimagePoly_X_pow_add_C (K := ZMod 3) (L := RatFunc (ZMod 3))
      (E := AlgebraicClosure (RatFunc (ZMod 3))) (d := 2) (by omega) hd3 1 n
      (RatFunc.transcendental_X (K := ZMod 3)) (IsAlgClosed.splits _)

/-- Degree-$0$ sharpness witness: for $(1, 1)$ over $\mathbb{Q}$,
`iteratedPreimagePoly 0 1 1 1 RatFunc.X` is a nonzero constant, hence not irreducible. -/
theorem not_irreducible_iteratedPreimagePoly_deg_zero :
    ¬ Irreducible (iteratedPreimagePoly 0 (1 : ℚ[X]) 1 1 (RatFunc.X : RatFunc ℚ)) := by
  intro hirr
  have hval : iteratedPreimagePoly 0 (1 : ℚ[X]) 1 1 (RatFunc.X : RatFunc ℚ) =
      C (1 - (RatFunc.X : RatFunc ℚ)) := by
    rw [iteratedPreimagePoly_one (by simp) (by simp)]; simp [map_sub]
  have hne : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 := fun h0 ↦ transcendental_ratFunc_X_rat <| by
    have h1 : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) 1 := by
      rw [map_one]; exact (sub_eq_zero.mp h0).symm
    exact h1 ▸ isAlgebraic_algebraMap (1 : ℚ)
  exact (hval ▸ hirr).not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))

/-- Non-coprime sharpness witness: for $(X^2, X)$ over $\mathbb{Q}$,
`iteratedPreimagePoly 2 (X ^ 2) X 1 RatFunc.X = X * (X - C RatFunc.X)` is reducible. -/
theorem not_irreducible_iteratedPreimagePoly_noncoprime :
    ¬ Irreducible (iteratedPreimagePoly 2 (X ^ 2 : ℚ[X]) X 1 (RatFunc.X : RatFunc ℚ)) := by
  intro hirr
  have hfac : iteratedPreimagePoly 2 (X ^ 2 : ℚ[X]) X 1 (RatFunc.X : RatFunc ℚ) =
      X * (X - C (RatFunc.X : RatFunc ℚ)) := by
    rw [iteratedPreimagePoly_one (natDegree_X_pow_le 2) (by simp)]
    simp only [Polynomial.map_pow, Polynomial.map_X]; ring
  rcases (hfac ▸ hirr).isUnit_or_isUnit rfl with hX | hXsub <;>
    exact absurd (natDegree_eq_zero_of_isUnit ‹_›) (by simp)

/-- Characteristic-$p$ sharpness witness: over $\mathbb{F}_2(t)$ ($\mathrm{char} = 2 \mid 2$),
`iteratedPreimagePoly 2 (X ^ 2 + 1) 1 1 RatFunc.X` is inseparable. -/
theorem not_separable_iteratedPreimagePoly_char_two :
    ¬ (iteratedPreimagePoly 2 (X ^ 2 + 1 : (ZMod 2)[X]) 1 1
      (RatFunc.X : RatFunc (ZMod 2))).Separable := by
  have hpair : IsRationalMapPair 2 (X ^ 2 + 1 : (ZMod 2)[X]) 1 := by
    simpa [map_one] using isRationalMapPair_X_pow_add_C_one (K := ZMod 2) (d := 2) (by omega) 1
  rw [separable_iteratedPreimagePoly_iff (by omega) hpair 1
    (RatFunc.transcendental_X (K := ZMod 2))]
  push Not; refine ⟨?_, by simp⟩
  rw [iterateP_one hpair.natDegree_left_le, derivative_add, derivative_X_pow, derivative_one]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2]; simp

end Witnesses
end Polynomial
end
