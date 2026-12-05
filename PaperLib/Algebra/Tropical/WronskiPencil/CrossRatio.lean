module

public import PaperLib.Dynamics.Polynomial.ProjectiveLine

/-!
# Marked Point Cross-Ratios, Curve Polynomials, and Speyer Schubert Families

This module develops marked-point symbols, ordered distinct triples, open moduli
$\mathcal{M}_{0,n+3}(F)$, cross-ratio Möbius normalizations on `P1 F`, curve polynomials of marked
projective configurations, and general Speyer Schubert loci and open/compact families across
ordered marked triples, all proved under standard Lean axioms.

## Main declarations

* `SpeyerMark`, `SpeyerMark.equivSum`, `SpeyerMark.evalP1`,
  `SpeyerMark.relativeDim_eq_zero_int`, `SpeyerMark.relativeDim_eq_zero_nat`, `SpeyerTriple`,
  `SpeyerTriple.std`, `SpeyerTriple.zeroMarkInfty`
* `openModuliM0`, `P1.finiteCoord`, `P1.crossRatioCoeffs`, `P1.crossRatioDet`, `P1.crossRatioMap`,
  `P1.crossRatioInvMap`, `P1.crossRatioEquiv`, `P1.bijective_crossRatioMap`
* `P1.linearFactor`, `P1.curvePoly`, `P1.eq_curvePoly_of_monic_of_natDegree_le_of_dvd`,
  `P1.existsUnique_monic_natDegree_le_dvd_eq_curvePoly`
* `speyerLocus`, `speyerCompactFamily`, `speyerOpenFamily`
* `exists_mem_openModuliM0_rat`, `exists_not_mem_openModuliM0_rat`
-/

@[expose] public section

open scoped Polynomial Finset

/-! ### Marked symbols, ordered distinct triples, and relative dimension zero -/

/-- The set $A_1 = \{0, 1, \infty\} \sqcup \{a_1, \dots, a_n\}$ of $n + 3$ marked symbols indexing
Speyer's Grassmannian Schubert problem on $\mathcal{M}_{0,n+3}$. -/
inductive SpeyerMark (n : ℕ) : Type
  /-- Distinguished marked symbol $0 \in A_1$. -/
  | zero : SpeyerMark n
  /-- Distinguished marked symbol $1 \in A_1$. -/
  | one : SpeyerMark n
  /-- Distinguished marked symbol $\infty \in A_1$. -/
  | infty : SpeyerMark n
  /-- The $j$-th variable marked symbol $a_j \in A_1$ ($j \in \mathrm{Fin}\, n$). -/
  | mark (j : Fin n) : SpeyerMark n
  deriving DecidableEq

namespace SpeyerMark

variable {n : ℕ}

/-- Default element `SpeyerMark.zero` of `SpeyerMark n`. -/
instance : Inhabited (SpeyerMark n) := ⟨.zero⟩

/-- `SpeyerMark n` is nontrivial since `zero ≠ one`. -/
instance : Nontrivial (SpeyerMark n) := ⟨⟨.zero, .one, fun h ↦ by cases h⟩⟩

/-- The constructor `SpeyerMark.mark` is injective. -/
theorem mark_injective : Function.Injective (@SpeyerMark.mark n) := fun _ _ h ↦
  SpeyerMark.mark.inj h

/-- Two variable markings `mark i` and `mark j` are equal if and only if `i = j`. -/
@[grind =] theorem mark_inj {i j : Fin n} : (mark i : SpeyerMark n) = mark j ↔ i = j :=
  mark_injective.eq_iff

variable (n) in
/-- Canonical equivalence `SpeyerMark n ≃ Fin 3 ⊕ Fin n` separating $\{0, 1, \infty\}$ from the $n$
variable markings. -/
def equivSum : SpeyerMark n ≃ Fin 3 ⊕ Fin n where
  toFun | .zero => .inl 0 | .one => .inl 1 | .infty => .inl 2 | .mark j => .inr j
  invFun | .inl 0 => .zero | .inl 1 => .one | .inl 2 => .infty | .inr j => .mark j
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · rfl

/-- `SpeyerMark.equivSum n` sends `.zero` to `.inl 0`. -/
@[simp] theorem equivSum_zero : equivSum n .zero = .inl 0 := rfl

/-- `SpeyerMark.equivSum n` sends `.one` to `.inl 1`. -/
@[simp] theorem equivSum_one : equivSum n .one = .inl 1 := rfl

/-- `SpeyerMark.equivSum n` sends `.infty` to `.inl 2`. -/
@[simp] theorem equivSum_infty : equivSum n .infty = .inl 2 := rfl

/-- `SpeyerMark.equivSum n` sends `.mark j` to `.inr j`. -/
@[simp] theorem equivSum_mark (j : Fin n) : equivSum n (.mark j) = .inr j := rfl

/-- Canonical `Fintype` structure on `SpeyerMark n` induced via `SpeyerMark.equivSum`. -/
instance : Fintype (SpeyerMark n) := Fintype.ofEquiv (Fin 3 ⊕ Fin n) (equivSum n).symm

/-- The cardinality of `SpeyerMark n` is $n + 3$. -/
@[simp] theorem card_speyerMark (n : ℕ) : Fintype.card (SpeyerMark n) = n + 3 := by
  rw [Fintype.card_congr (equivSum n), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- Sum decomposition over `SpeyerMark n` into `.zero`, `.one`, `.infty`, and `Fin n`. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : SpeyerMark n → M) :
    ∑ s : SpeyerMark n, f s = f .zero + f .one + f .infty + ∑ j : Fin n, f (.mark j) := by
  rw [← (equivSum n).symm.sum_comp f, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp [equivSum, add_assoc]

/-- **Relative dimension zero identity over `ℤ`**: for partition weights $\alpha(0) = 0$,
$\alpha(1) = 0$, $\alpha(\infty) = d m - n$, and $\alpha(a_j) = 1$, the relative dimension
$d m - \sum_{s \in A_1} \alpha(s)$ vanishes. -/
theorem relativeDim_eq_zero_int (d m : ℕ) {α : SpeyerMark n → ℤ}
    (h0 : α .zero = 0) (h1 : α .one = 0) (hinf : α .infty = (d * m : ℤ) - n)
    (hmark : ∀ j : Fin n, α (.mark j) = 1) :
    (d * m : ℤ) - ∑ s : SpeyerMark n, α s = 0 := by
  rw [sum_univ, h0, h1, hinf, Finset.sum_congr rfl fun j _ ↦ hmark j]; simp

/-- **Relative dimension zero identity over `ℕ`**: when $n \le d m$ and partition weights satisfy
$\alpha(0) = 0$, $\alpha(1) = 0$, $\alpha(\infty) = d m - n$, and $\alpha(a_j) = 1$, we have
$\sum_{s \in A_1} \alpha(s) = d m$ and $d m - \sum_{s \in A_1} \alpha(s) = 0$. -/
theorem relativeDim_eq_zero_nat {d m : ℕ} (hn : n ≤ d * m) {α : SpeyerMark n → ℕ}
    (h0 : α .zero = 0) (h1 : α .one = 0) (hinf : α .infty = d * m - n)
    (hmark : ∀ j : Fin n, α (.mark j) = 1) :
    ∑ s : SpeyerMark n, α s = d * m ∧ d * m - ∑ s : SpeyerMark n, α s = 0 := by
  have hsum : ∑ s : SpeyerMark n, α s = d * m := by
    rw [sum_univ, h0, h1, hinf, Finset.sum_congr rfl fun j _ ↦ hmark j]; simp; omega
  exact ⟨hsum, by omega⟩

/-- Evaluates a marked symbol in `SpeyerMark n` at a tuple `a : Fin n → P1 F`, mapping `zero`,
`one`, `infty`, and `mark j` to `P1.finite 0`, `P1.finite 1`, `P1.infty`, and `a j`. -/
def evalP1 {F : Type*} [Zero F] [One F] (a : Fin n → P1 F) : SpeyerMark n → P1 F
  | .zero => P1.finite 0 | .one => P1.finite 1 | .infty => P1.infty | .mark j => a j

/-- Evaluation of `.zero` under `SpeyerMark.evalP1 a` is `P1.finite 0`. -/
@[simp, grind =] theorem evalP1_zero {F : Type*} [Zero F] [One F] (a : Fin n → P1 F) :
    evalP1 a .zero = P1.finite 0 := rfl

/-- Evaluation of `.one` under `SpeyerMark.evalP1 a` is `P1.finite 1`. -/
@[simp, grind =] theorem evalP1_one {F : Type*} [Zero F] [One F] (a : Fin n → P1 F) :
    evalP1 a .one = P1.finite 1 := rfl

/-- Evaluation of `.infty` under `SpeyerMark.evalP1 a` is `P1.infty`. -/
@[simp, grind =] theorem evalP1_infty {F : Type*} [Zero F] [One F] (a : Fin n → P1 F) :
    evalP1 a .infty = P1.infty := rfl

/-- Evaluation of `.mark j` under `SpeyerMark.evalP1 a` is `a j`. -/
@[simp, grind =] theorem evalP1_mark {F : Type*} [Zero F] [One F] (a : Fin n → P1 F) (j : Fin n) :
    evalP1 a (.mark j) = a j := rfl

end SpeyerMark

/-- The type $A_3$ of ordered triples $(p, q, r)$ of pairwise distinct symbols in `SpeyerMark n`. -/
abbrev SpeyerTriple (n : ℕ) : Type :=
  {t : SpeyerMark n × SpeyerMark n × SpeyerMark n //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

namespace SpeyerTriple

variable {n : ℕ}

/-- First component $p$ of an ordered distinct triple $t = (p, q, r)$. -/
def fst (t : SpeyerTriple n) : SpeyerMark n := t.1.1

/-- Second component $q$ of an ordered distinct triple $t = (p, q, r)$. -/
def snd (t : SpeyerTriple n) : SpeyerMark n := t.1.2.1

/-- Third component $r$ of an ordered distinct triple $t = (p, q, r)$. -/
def trd (t : SpeyerTriple n) : SpeyerMark n := t.1.2.2

/-- Definitional projection of `SpeyerTriple.fst`. -/
theorem fst_def (t : SpeyerTriple n) : t.fst = t.1.1 := rfl

/-- Definitional projection of `SpeyerTriple.snd`. -/
theorem snd_def (t : SpeyerTriple n) : t.snd = t.1.2.1 := rfl

/-- Definitional projection of `SpeyerTriple.trd`. -/
theorem trd_def (t : SpeyerTriple n) : t.trd = t.1.2.2 := rfl

/-- Distinctness of the first and second components of `t : SpeyerTriple n`. -/
theorem fst_ne_snd (t : SpeyerTriple n) : t.fst ≠ t.snd := t.2.1

/-- Distinctness of the first and third components of `t : SpeyerTriple n`. -/
theorem fst_ne_trd (t : SpeyerTriple n) : t.fst ≠ t.trd := t.2.2.1

/-- Distinctness of the second and third components of `t : SpeyerTriple n`. -/
theorem snd_ne_trd (t : SpeyerTriple n) : t.snd ≠ t.trd := t.2.2.2

/-- The distinguished reference triple $(0, 1, \infty) \in A_3$. -/
def std (n : ℕ) : SpeyerTriple n :=
  ⟨(.zero, .one, .infty), by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h⟩

/-- Default element `SpeyerTriple.std n` of `SpeyerTriple n`. -/
instance : Inhabited (SpeyerTriple n) := ⟨std n⟩

/-- First component of `SpeyerTriple.std n` is `.zero`. -/
@[simp] theorem std_fst (n : ℕ) : (std n).fst = .zero := rfl

/-- Second component of `SpeyerTriple.std n` is `.one`. -/
@[simp] theorem std_snd (n : ℕ) : (std n).snd = .one := rfl

/-- Third component of `SpeyerTriple.std n` is `.infty`. -/
@[simp] theorem std_trd (n : ℕ) : (std n).trd = .infty := rfl

/-- The marked chart triple $(0, a_j, \infty) \in A_3$ associated with $j \in \mathrm{Fin}\, n$. -/
def zeroMarkInfty (j : Fin n) : SpeyerTriple n :=
  ⟨(.zero, .mark j, .infty), by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h⟩

/-- First component of `SpeyerTriple.zeroMarkInfty j` is `.zero`. -/
@[simp] theorem zeroMarkInfty_fst (j : Fin n) : (zeroMarkInfty j).fst = .zero := rfl

/-- Second component of `SpeyerTriple.zeroMarkInfty j` is `.mark j`. -/
@[simp] theorem zeroMarkInfty_snd (j : Fin n) : (zeroMarkInfty j).snd = .mark j := rfl

/-- Third component of `SpeyerTriple.zeroMarkInfty j` is `.infty`. -/
@[simp] theorem zeroMarkInfty_trd (j : Fin n) : (zeroMarkInfty j).trd = .infty := rfl

end SpeyerTriple

/-! ### Open moduli $\mathcal{M}_{0,n+3}(F)$, cross-ratio Möbius maps, and curve polynomials -/

/-- The open moduli locus $\mathcal{M}_{0,n+3}(F) \subseteq \mathbb{P}^1(F)^n$ of injective tuples
of marked points avoiding $0$, $1$, and $\infty$. -/
def openModuliM0 (F : Type*) [Field F] (n : ℕ) : Set (Fin n → P1 F) :=
  {a | Function.Injective a ∧ ∀ j, a j ≠ P1.finite 0 ∧ a j ≠ P1.finite 1 ∧ a j ≠ P1.infty}

/-- Explicit set-builder formula for `openModuliM0`. -/
theorem openModuliM0_def (F : Type*) [Field F] (n : ℕ) :
    openModuliM0 F n =
      {a | Function.Injective a ∧ ∀ j, a j ≠ P1.finite 0 ∧ a j ≠ P1.finite 1 ∧ a j ≠ P1.infty} :=
  rfl

/-- Membership characterization for `openModuliM0 F n`. -/
@[simp, grind =] theorem mem_openModuliM0_iff {F : Type*} [Field F] {n : ℕ} {a : Fin n → P1 F} :
    a ∈ openModuliM0 F n ↔
      Function.Injective a ∧ ∀ j, a j ≠ P1.finite 0 ∧ a j ≠ P1.finite 1 ∧ a j ≠ P1.infty := Iff.rfl

/-- At $n = 0$, the unique empty tuple belongs to `openModuliM0 F 0`. -/
@[simp] theorem openModuliM0_zero (F : Type*) [Field F] : openModuliM0 F 0 = Set.univ := by
  ext a; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

/-- A tuple `a : Fin n → P1 F` belongs to `openModuliM0 F n` if and only if the full $(n + 3)$-point
evaluation `SpeyerMark.evalP1 a : SpeyerMark n → P1 F` is injective. -/
theorem mem_openModuliM0_iff_injective_evalP1 {F : Type*} [Field F] {n : ℕ} {a : Fin n → P1 F} :
    a ∈ openModuliM0 F n ↔ Function.Injective (SpeyerMark.evalP1 a) := by
  constructor
  · rintro ⟨hinj, hne⟩ s₁ s₂ hs
    cases s₁ <;> cases s₂ <;> simp only [SpeyerMark.evalP1, P1.finite_inj] at hs
    all_goals try rfl
    all_goals try cases hs
    · exact absurd hs zero_ne_one
    · exact absurd hs.symm (hne _).1
    · exact absurd hs one_ne_zero
    · exact absurd hs.symm (hne _).2.1
    · exact absurd hs.symm (hne _).2.2
    · exact absurd hs (hne _).1
    · exact absurd hs (hne _).2.1
    · exact absurd hs (hne _).2.2
    · exact congrArg SpeyerMark.mark (hinj hs)
  · intro hinj
    refine ⟨fun i j hij ↦ SpeyerMark.mark_injective (hinj hij), fun j ↦ ⟨?_, ?_, ?_⟩⟩
    · intro h0
      have h0' : SpeyerMark.evalP1 a (.mark j) = SpeyerMark.evalP1 a .zero := h0
      cases hinj h0'
    · intro h1
      have h1' : SpeyerMark.evalP1 a (.mark j) = SpeyerMark.evalP1 a .one := h1
      cases hinj h1'
    · intro hinf
      have hinf' : SpeyerMark.evalP1 a (.mark j) = SpeyerMark.evalP1 a .infty := hinf
      cases hinj hinf'

namespace P1

/-- Extracts the affine coordinate of `P1.finite c`, defaulting to `0` at `P1.infty`. -/
def finiteCoord {K : Type*} [Zero K] : P1 K → K
  | finite c => c | infty => 0

/-- The affine coordinate of `P1.finite c` is `c`. -/
@[simp, grind =] theorem finiteCoord_finite {K : Type*} [Zero K] (c : K) :
    (finite c).finiteCoord = c := rfl

/-- The default affine coordinate of `P1.infty` is `0`. -/
@[simp, grind =] theorem finiteCoord_infty {K : Type*} [Zero K] :
    (infty : P1 K).finiteCoord = 0 := rfl

/-- Reconstructing `P1.finite z.finiteCoord` yields `z` whenever `z ≠ P1.infty`. -/
theorem finite_finiteCoord {K : Type*} [Zero K] {z : P1 K} (hz : z ≠ infty) :
    finite z.finiteCoord = z := by
  cases z
  · rfl
  · exact absurd rfl hz

section CrossRatioMap

variable {F : Type*} [Field F]

/-- Homogeneous $2 \times 2$ Möbius normalization coefficients $(\alpha, \beta, \gamma, \delta)$
sending a pairwise distinct triple $(p, q, r) \in \mathbb{P}^1(F)^3$ to $(0, 1, \infty)$ (and
returning $(1, 0, 0, 0)$ when $(p, q, r)$ is degenerate). -/
noncomputable def crossRatioCoeffs (p q r : P1 F) : F × F × F × F := by
  classical
  exact if p ≠ q ∧ p ≠ r ∧ q ≠ r then
    match p, q, r with
    | finite u, finite v, infty => (1, -u, 0, v - u)
    | finite u, infty, finite w => (1, -u, 1, -w)
    | infty, finite v, finite w => (0, v - w, 1, -w)
    | finite u, finite v, finite w => (v - w, -(u * (v - w)), v - u, -(w * (v - u)))
    | _, _, _ => (1, 0, 0, 0)
  else (1, 0, 0, 0)

/-- Explicit unfolding of `P1.crossRatioCoeffs` on `(finite u, finite v, infty)` when `u ≠ v`. -/
theorem crossRatioCoeffs_finite_finite_infty {u v : F} (huv : u ≠ v) :
    crossRatioCoeffs (finite u) (finite v) infty = (1, -u, 0, v - u) := by
  have h : (finite u : P1 F) ≠ finite v ∧ (finite u : P1 F) ≠ infty ∧ (finite v : P1 F) ≠ infty :=
    ⟨fun hc ↦ huv (finite.inj hc), finite_ne_infty u, finite_ne_infty v⟩
  classical simp [crossRatioCoeffs, h]

/-- On the reference triple `(0, 1, ∞)`, `P1.crossRatioCoeffs` returns the identity matrix
`(1, 0, 0, 1)`. -/
@[simp] theorem crossRatioCoeffs_zero_one_infty :
    crossRatioCoeffs (finite (0 : F)) (finite 1) infty = (1, 0, 0, 1) := by
  rw [crossRatioCoeffs_finite_finite_infty zero_ne_one]; simp

/-- Determinant $\alpha \delta - \beta \gamma$ of `P1.crossRatioCoeffs p q r`. -/
noncomputable def crossRatioDet (p q r : P1 F) : F :=
  let c := crossRatioCoeffs p q r
  c.1 * c.2.2.2 - c.2.1 * c.2.2.1

/-- Master algebraic specification of `P1.crossRatioCoeffs p q r` on distinct $(p, q, r)$. -/
theorem crossRatioCoeffs_spec {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let c := crossRatioCoeffs p q r
    crossRatioDet p q r ≠ 0 ∧
      c.1 * p.toVec 0 + c.2.1 * p.toVec 1 = 0 ∧
      c.1 * q.toVec 0 + c.2.1 * q.toVec 1 = c.2.2.1 * q.toVec 0 + c.2.2.2 * q.toVec 1 ∧
      c.2.2.1 * r.toVec 0 + c.2.2.2 * r.toVec 1 = 0 := by
  have h : p ≠ q ∧ p ≠ r ∧ q ≠ r := ⟨hpq, hpr, hqr⟩
  cases p with
  | finite u =>
    cases q with
    | finite v =>
      have huv : v - u ≠ 0 := sub_ne_zero.mpr (mt finite_inj.mpr hpq.symm)
      cases r with
      | finite w =>
        have hvw : v - w ≠ 0 := sub_ne_zero.mpr (mt finite_inj.mpr hqr)
        have huw : u - w ≠ 0 := sub_ne_zero.mpr (mt finite_inj.mpr hpr)
        classical
        simp only [crossRatioDet, crossRatioCoeffs, ite_eq_left h, toVec_finite,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨?_, by ring, by ring, by ring⟩
        convert mul_ne_zero (mul_ne_zero hvw huv) huw using 1; ring
      | infty => classical simpa [crossRatioDet, crossRatioCoeffs, h] using ⟨huv, by ring⟩
    | infty =>
      cases r with
      | finite w =>
        have huw : u - w ≠ 0 := sub_ne_zero.mpr (mt finite_inj.mpr hpr)
        classical
        simp only [crossRatioDet, crossRatioCoeffs, ite_eq_left h, toVec_finite, toVec_infty,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by convert huw using 1; ring, by ring, by ring, by ring⟩
      | infty => exact absurd rfl hqr
  | infty =>
    cases q with
    | finite v =>
      cases r with
      | finite w =>
        have hwv : w - v ≠ 0 := sub_ne_zero.mpr (mt finite_inj.mpr hqr.symm)
        classical
        simp only [crossRatioDet, crossRatioCoeffs, ite_eq_left h, toVec_finite, toVec_infty,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by convert hwv using 1; ring, by ring, by ring, by ring⟩
      | infty => exact absurd rfl hpr
    | infty => exact absurd rfl hpq

/-- Whenever $p, q, r \in \mathbb{P}^1(F)$ are pairwise distinct, `P1.crossRatioDet p q r ≠ 0`. -/
theorem crossRatioDet_ne_zero {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    crossRatioDet p q r ≠ 0 := (crossRatioCoeffs_spec hpq hpr hqr).1

/-- For an invertible $2 \times 2$ matrix, the homogeneous pair at any `z : P1 F` is nonzero. -/
theorem linear_pair_ne_zero {α β γ δ : F} (hdet : α * δ - β * γ ≠ 0) (z : P1 F) :
    α * z.toVec 0 + β * z.toVec 1 ≠ 0 ∨ γ * z.toVec 0 + δ * z.toVec 1 ≠ 0 := by
  by_contra! h0
  have hv0 : z.toVec 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination δ * h0.1 - β * h0.2 :
      (α * δ - β * γ) * z.toVec 0 = 0)).resolve_left hdet
  have hv1 : z.toVec 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination α * h0.2 - γ * h0.1 :
      (α * δ - β * γ) * z.toVec 1 = 0)).resolve_left hdet
  exact z.toVec_ne_zero (by ext i; fin_cases i <;> assumption)

/-- The cross-ratio Möbius map $\phi_{p,q,r} : \mathbb{P}^1(F) \to \mathbb{P}^1(F)$ sending a
pairwise distinct triple $(p, q, r)$ to $(0, 1, \infty)$ (and sending every point to $\infty$ when
$(p, q, r)$ is degenerate). -/
noncomputable def crossRatioMap (p q r : P1 F) (z : P1 F) : P1 F :=
  let c := crossRatioCoeffs p q r
  mkHom (c.1 * z.toVec 0 + c.2.1 * z.toVec 1) (c.2.2.1 * z.toVec 0 + c.2.2.2 * z.toVec 1)

/-- Explicit homogeneous defining formula for `P1.crossRatioMap`. -/
theorem crossRatioMap_def (p q r z : P1 F) :
    crossRatioMap p q r z =
      let c := crossRatioCoeffs p q r
      mkHom (c.1 * z.toVec 0 + c.2.1 * z.toVec 1)
        (c.2.2.1 * z.toVec 0 + c.2.2.2 * z.toVec 1) := rfl

/-- Normalization `P1.crossRatioMap (finite 0) (finite 1) infty z = z`. -/
@[simp] theorem crossRatioMap_zero_one_infty (z : P1 F) :
    crossRatioMap (finite 0) (finite 1) infty z = z := by simp [crossRatioMap]

/-- Whenever $(p, q, r)$ is not pairwise distinct, `P1.crossRatioMap p q r z = P1.infty`. -/
theorem crossRatioMap_of_not_pairwise {p q r : P1 F} (h : ¬ (p ≠ q ∧ p ≠ r ∧ q ≠ r)) (z : P1 F) :
    crossRatioMap p q r z = infty := by classical simp [crossRatioMap, crossRatioCoeffs, h]

/-- Whenever $p, q, r \in \mathbb{P}^1(F)$ are pairwise distinct,
`P1.crossRatioMap p q r p = P1.finite 0`. -/
theorem crossRatioMap_first {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    crossRatioMap p q r p = finite 0 := by
  obtain ⟨hdet, hp0, _, _⟩ := crossRatioCoeffs_spec hpq hpr hqr
  have hden := (linear_pair_ne_zero hdet p).resolve_left (not_not.mpr hp0)
  rw [crossRatioMap_def]; dsimp only; rw [hp0, mkHom_of_ne_zero _ hden, zero_div]

/-- Whenever $p, q, r \in \mathbb{P}^1(F)$ are pairwise distinct,
`P1.crossRatioMap p q r q = P1.finite 1`. -/
theorem crossRatioMap_second {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    crossRatioMap p q r q = finite 1 := by
  obtain ⟨hdet, _, hq_eq, _⟩ := crossRatioCoeffs_spec hpq hpr hqr
  have hden : (crossRatioCoeffs p q r).2.2.1 * q.toVec 0 +
      (crossRatioCoeffs p q r).2.2.2 * q.toVec 1 ≠ 0 := by
    rcases linear_pair_ne_zero hdet q with h1 | h2
    · rwa [hq_eq] at h1
    · exact h2
  rw [crossRatioMap_def]; dsimp only; rw [hq_eq, mkHom_of_ne_zero _ hden, div_self hden]

/-- For all $p, q, r \in \mathbb{P}^1(F)$, `P1.crossRatioMap p q r r = P1.infty`. -/
@[simp] theorem crossRatioMap_third (p q r : P1 F) : crossRatioMap p q r r = infty := by
  by_cases h : p ≠ q ∧ p ≠ r ∧ q ≠ r
  · obtain ⟨_, _, _, hr0⟩ := crossRatioCoeffs_spec h.1 h.2.1 h.2.2
    rw [crossRatioMap_def]; dsimp only; rw [hr0, mkHom_zero_right]
  · exact crossRatioMap_of_not_pairwise h r

/-- Adjugate inverse Möbius map sending $(0, 1, \infty)$ back to $(p, q, r)$. -/
noncomputable def crossRatioInvMap (p q r : P1 F) (w : P1 F) : P1 F :=
  let c := crossRatioCoeffs p q r
  mkHom (c.2.2.2 * w.toVec 0 - c.2.1 * w.toVec 1) (-c.2.2.1 * w.toVec 0 + c.1 * w.toVec 1)

/-- Composing a $2 \times 2$ linear fractional map of nonzero determinant with its adjugate on
`P1 F` recovers the identity. -/
theorem mkHom_comp_adjugate {α β γ δ : F} (hdet : α * δ - β * γ ≠ 0) (z : P1 F) :
    mkHom (δ * (mkHom (α * z.toVec 0 + β * z.toVec 1) (γ * z.toVec 0 + δ * z.toVec 1)).toVec 0 -
        β * (mkHom (α * z.toVec 0 + β * z.toVec 1) (γ * z.toVec 0 + δ * z.toVec 1)).toVec 1)
      (-γ * (mkHom (α * z.toVec 0 + β * z.toVec 1) (γ * z.toVec 0 + δ * z.toVec 1)).toVec 0 +
        α * (mkHom (α * z.toVec 0 + β * z.toVec 1) (γ * z.toVec 0 + δ * z.toVec 1)).toVec 1) =
      z := by
  obtain ⟨u, hu⟩ := exists_smul_toVec_mkHom (linear_pair_ne_zero hdet z)
  set q := mkHom (α * z.toVec 0 + β * z.toVec 1) (γ * z.toVec 0 + δ * z.toVec 1)
  have hu0 : (u : F) * q.toVec 0 = α * z.toVec 0 + β * z.toVec 1 := hu 0
  have hu1 : (u : F) * q.toVec 1 = γ * z.toVec 0 + δ * z.toVec 1 := hu 1
  rw [← mkHom_mul_left _ _ u.ne_zero,
    show (u : F) * (δ * q.toVec 0 - β * q.toVec 1) = (α * δ - β * γ) * z.toVec 0 by
      linear_combination δ * hu0 - β * hu1,
    show (u : F) * (-γ * q.toVec 0 + α * q.toVec 1) = (α * δ - β * γ) * z.toVec 1 by
      linear_combination -γ * hu0 + α * hu1,
    mkHom_mul_left _ _ hdet, mkHom_toVec]

/-- Explicit equivalence `P1 F ≃ P1 F` induced by `P1.crossRatioMap p q r` when $p, q, r$ are
pairwise distinct. -/
noncomputable def crossRatioEquiv {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    P1 F ≃ P1 F where
  toFun := crossRatioMap p q r
  invFun := crossRatioInvMap p q r
  left_inv z := mkHom_comp_adjugate (crossRatioDet_ne_zero hpq hpr hqr) z
  right_inv w := by
    dsimp only [crossRatioMap, crossRatioInvMap]
    set c := crossRatioCoeffs p q r
    have hdet' : c.2.2.2 * c.1 - (-c.2.1) * (-c.2.2.1) ≠ 0 := by
      convert crossRatioDet_ne_zero hpq hpr hqr using 1; dsimp only [crossRatioDet]; ring
    simpa [sub_eq_add_neg] using
      mkHom_comp_adjugate (α := c.2.2.2) (β := -c.2.1) (γ := -c.2.2.1) (δ := c.1) hdet' w

/-- Forward application of `P1.crossRatioEquiv` evaluates `P1.crossRatioMap`. -/
@[simp] theorem crossRatioEquiv_apply {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (z : P1 F) : crossRatioEquiv hpq hpr hqr z = crossRatioMap p q r z := rfl

/-- Inverse application of `P1.crossRatioEquiv` evaluates `P1.crossRatioInvMap`. -/
@[simp] theorem crossRatioEquiv_symm_apply {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (w : P1 F) : (crossRatioEquiv hpq hpr hqr).symm w = crossRatioInvMap p q r w := rfl

/-- Whenever $p, q, r \in \mathbb{P}^1(F)$ are pairwise distinct, `P1.crossRatioMap p q r` is
bijective on `P1 F`. -/
theorem bijective_crossRatioMap {p q r : P1 F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Function.Bijective (crossRatioMap p q r) := (crossRatioEquiv hpq hpr hqr).bijective

/-- Affine four-point formula for `P1.crossRatioMap` on pairwise distinct finite points
`u, v, w` evaluated at `finite x` with `x ≠ w`. -/
theorem crossRatioMap_finite {u v w x : F} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hxw : x ≠ w) :
    crossRatioMap (finite u) (finite v) (finite w) (finite x) =
      finite ((x - u) * (v - w) / ((x - w) * (v - u))) := by
  have h : (finite u : P1 F) ≠ finite v ∧ (finite u : P1 F) ≠ finite w ∧
      (finite v : P1 F) ≠ finite w :=
    ⟨mt finite_inj.mp huv, mt finite_inj.mp huw, mt finite_inj.mp hvw⟩
  have hden : (v - u) * x + -(w * (v - u)) * 1 ≠ 0 := by
    rw [show (v - u) * x + -(w * (v - u)) * 1 = (v - u) * (x - w) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr huv.symm) (sub_ne_zero.mpr hxw)
  have hden2 : (x - w) * (v - u) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hxw) (sub_ne_zero.mpr huv.symm)
  classical
  simp only [crossRatioMap, crossRatioCoeffs, ite_eq_left h, toVec_finite,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mkHom_of_ne_zero _ hden, finite_inj, div_eq_div_iff hden hden2]; ring

end CrossRatioMap

section CurvePolySemiring

variable {F : Type*} [CommSemiring F]

/-- The linear factor $\ell(z) \in F[X]$ associated with $z \in \mathbb{P}^1(F)$, sending
`P1.finite c` to $X + c$ and `P1.infty` to $1$. -/
noncomputable def linearFactor : P1 F → F[X]
  | finite c => Polynomial.X + Polynomial.C c
  | infty => 1

/-- Explicit piecewise formula for `P1.linearFactor`. -/
theorem linearFactor_def (z : P1 F) :
    linearFactor z = match z with | finite c => Polynomial.X + Polynomial.C c | infty => 1 := rfl

/-- The linear factor at `P1.finite c` is $X + c$. -/
@[simp, grind =] theorem linearFactor_finite (c : F) :
    linearFactor (finite c) = Polynomial.X + Polynomial.C c := rfl

/-- The linear factor at `P1.infty` is $1$. -/
@[simp, grind =] theorem linearFactor_infty : linearFactor (infty : P1 F) = 1 := rfl

/-- Every `P1.linearFactor z` is a monic polynomial. -/
theorem monic_linearFactor (z : P1 F) : (linearFactor z).Monic := by
  cases z with | finite c => exact Polynomial.monic_X_add_C c | infty => exact Polynomial.monic_one

/-- Every `P1.linearFactor z` has degree at most $1$. -/
theorem natDegree_linearFactor_le (z : P1 F) : (linearFactor z).natDegree ≤ 1 := by
  cases z with
  | finite c => nontriviality F; rw [linearFactor_finite, Polynomial.natDegree_X_add_C]
  | infty => simp

/-- The curve polynomial $\mathrm{pol}(a, X) = \prod_{j=0}^{n-1} \ell(a_j) \in F[X]$ associated
with a tuple $a : \mathrm{Fin}\, n \to \mathbb{P}^1(F)$. -/
noncomputable def curvePoly {n : ℕ} (a : Fin n → P1 F) : F[X] :=
  ∏ j : Fin n, linearFactor (a j)

/-- Explicit product formula for `P1.curvePoly`. -/
theorem curvePoly_def {n : ℕ} (a : Fin n → P1 F) : curvePoly a = ∏ j : Fin n, linearFactor (a j) :=
  rfl

/-- The curve polynomial of the empty tuple is $1$. -/
@[simp] theorem curvePoly_fin_zero (a : Fin 0 → P1 F) : curvePoly a = 1 := by simp [curvePoly]

/-- Curve polynomial of an all-finite tuple `j ↦ P1.finite (c j)`. -/
theorem curvePoly_finite {n : ℕ} (c : Fin n → F) :
    curvePoly (fun j ↦ finite (c j)) = ∏ j : Fin n, (Polynomial.X + Polynomial.C (c j)) := by
  simp [curvePoly]

/-- `P1.curvePoly a` is always monic. -/
theorem monic_curvePoly {n : ℕ} (a : Fin n → P1 F) : (curvePoly a).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ monic_linearFactor (a j)

/-- `P1.curvePoly a` has `natDegree ≤ n`. -/
theorem natDegree_curvePoly_le {n : ℕ} (a : Fin n → P1 F) : (curvePoly a).natDegree ≤ n := by
  rw [curvePoly_def]
  refine (Polynomial.natDegree_prod_le Finset.univ fun j ↦ linearFactor (a j)).trans ?_
  simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ natDegree_linearFactor_le (a j)

/-- Over a nontrivial commutative semiring, `P1.curvePoly (fun j ↦ P1.finite (c j))` has exact
degree $n$. -/
theorem natDegree_curvePoly_finite [Nontrivial F] {n : ℕ} (c : Fin n → F) :
    (curvePoly (fun j ↦ finite (c j))).natDegree = n := by
  rw [curvePoly_finite,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (c j)]; simp

/-- Each linear factor $X + c_j$ divides `P1.curvePoly (fun k ↦ P1.finite (c k))`. -/
theorem dvd_curvePoly_finite {n : ℕ} (c : Fin n → F) (j : Fin n) :
    Polynomial.X + Polynomial.C (c j) ∣ curvePoly (fun k ↦ finite (c k)) := by
  rw [curvePoly_finite]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

end CurvePolySemiring

section CurvePolyDomain

variable {F : Type*} [CommRing F] [IsDomain F] {n : ℕ}

private theorem prod_X_add_C_dvd_of_injective {c : Fin n → F} (hc : Function.Injective c)
    {W : F[X]} (s : Finset (Fin n)) (hdvd : ∀ j ∈ s, Polynomial.X + Polynomial.C (c j) ∣ W) :
    (∏ j ∈ s, (Polynomial.X + Polynomial.C (c j))) ∣ W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
    obtain ⟨Q, hQ⟩ := ih fun j hj ↦ hdvd j (Finset.mem_insert_of_mem hj)
    have hj₀_dvd : Polynomial.X - Polynomial.C (-c j₀) ∣ W := by
      simpa [sub_eq_add_neg] using hdvd j₀ (Finset.mem_insert_self j₀ s)
    have heval0 : W.eval (-c j₀) = 0 := Polynomial.dvd_iff_isRoot.mp hj₀_dvd
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at heval0
    have hprod_ne : (∏ x ∈ s, (Polynomial.X + Polynomial.C (c x)).eval (-c j₀)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro j hj
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro hsum; have hcj : c j = c j₀ := by linear_combination hsum
      exact hj₀ (hc hcj ▸ hj)
    have hQ0 : Q.eval (-c j₀) = 0 := (mul_eq_zero.mp heval0).resolve_left hprod_ne
    rcases (show Polynomial.X + Polynomial.C (c j₀) ∣ Q by
      simpa [sub_eq_add_neg] using (Polynomial.dvd_iff_isRoot (a := -c j₀)).mpr hQ0) with ⟨R, rfl⟩
    exact ⟨R, by rw [Finset.prod_insert hj₀, hQ]; ring⟩

/-- **Uniqueness of the curve polynomial**: over an integral domain (in particular any field $F$),
for pairwise distinct $c_1, \dots, c_n \in F$, any monic polynomial $W \in F[X]$ of degree at most
$n$ divisible by $X + c_j$ for all $j$ equals `P1.curvePoly (fun j ↦ P1.finite (c j))`. -/
theorem eq_curvePoly_of_monic_of_natDegree_le_of_dvd {c : Fin n → F} (hc : Function.Injective c)
    {W : F[X]} (hW_monic : W.Monic) (hW_deg : W.natDegree ≤ n)
    (hdvd : ∀ j : Fin n, Polynomial.X + Polynomial.C (c j) ∣ W) :
    W = curvePoly (fun j ↦ finite (c j)) := by
  have hprod_dvd : curvePoly (fun j ↦ finite (c j)) ∣ W := by
    rw [curvePoly_finite]; exact prod_X_add_C_dvd_of_injective hc Finset.univ fun j _ ↦ hdvd j
  rcases hprod_dvd with ⟨R, hR⟩
  have hP_monic : (curvePoly (fun j ↦ finite (c j))).Monic := monic_curvePoly _
  have hR_monic : R.Monic := by rw [hR] at hW_monic; exact hP_monic.of_mul_monic_left hW_monic
  have hdeg_add : (curvePoly (fun j ↦ finite (c j)) * R).natDegree = n + R.natDegree := by
    rw [hP_monic.natDegree_mul hR_monic, natDegree_curvePoly_finite]
  have hR_deg : R.natDegree = 0 := by rw [hR] at hW_deg; omega
  rw [hR, Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg, mul_one]

/-- Existence and uniqueness formulation of `P1.eq_curvePoly_of_monic_of_natDegree_le_of_dvd`:
`P1.curvePoly (fun j ↦ P1.finite (c j))` is the unique monic polynomial of degree at most $n$
divisible by $X + c_j$ for all $j$. -/
theorem existsUnique_monic_natDegree_le_dvd_eq_curvePoly {c : Fin n → F}
    (hc : Function.Injective c) :
    ∃! W : F[X], W.Monic ∧ W.natDegree ≤ n ∧
      ∀ j : Fin n, Polynomial.X + Polynomial.C (c j) ∣ W :=
  ⟨curvePoly (fun j ↦ finite (c j)),
    ⟨monic_curvePoly _, natDegree_curvePoly_le _, dvd_curvePoly_finite c⟩,
    fun _ ⟨hm, hd, hdv⟩ ↦ eq_curvePoly_of_monic_of_natDegree_le_of_dvd hc hm hd hdv⟩

end CurvePolyDomain

end P1

/-! ### General Speyer Schubert loci and open/compact families -/

section SpeyerFamily

variable {n : ℕ} {Λ G B : Type*}

/-- The Speyer Schubert locus $\widetilde{X}_\lambda(s) \subseteq (A_3 \to \mathcal{G}) \times
\mathcal{B}$ associated with chart Schubert loci $X_0, X_1, X_\infty : \Lambda \to
\mathrm{Set}\,\mathcal{G}$ inside $\widetilde{\mathcal{G}}$. -/
def speyerLocus (X₀ X₁ Xinfty : Λ → Set G) (Gtilde : Set ((SpeyerTriple n → G) × B))
    (lam : Λ) (s : SpeyerMark n) : Set ((SpeyerTriple n → G) × B) :=
  {y ∈ Gtilde | ∀ t : SpeyerTriple n,
    (t.fst = s → y.1 t ∈ X₀ lam) ∧ (t.snd = s → y.1 t ∈ X₁ lam) ∧ (t.trd = s → y.1 t ∈ Xinfty lam)}

/-- Explicit defining formula for `speyerLocus`. -/
theorem speyerLocus_def (X₀ X₁ Xinfty : Λ → Set G) (Gtilde : Set ((SpeyerTriple n → G) × B))
    (lam : Λ) (s : SpeyerMark n) :
    speyerLocus X₀ X₁ Xinfty Gtilde lam s =
      {y ∈ Gtilde | ∀ t : SpeyerTriple n,
        (t.fst = s → y.1 t ∈ X₀ lam) ∧ (t.snd = s → y.1 t ∈ X₁ lam) ∧
          (t.trd = s → y.1 t ∈ Xinfty lam)} := rfl

/-- Membership characterization for `speyerLocus`. -/
@[simp, grind =] theorem mem_speyerLocus_iff {X₀ X₁ Xinfty : Λ → Set G}
    {Gtilde : Set ((SpeyerTriple n → G) × B)} {lam : Λ} {s : SpeyerMark n}
    {y : (SpeyerTriple n → G) × B} :
    y ∈ speyerLocus X₀ X₁ Xinfty Gtilde lam s ↔
      y ∈ Gtilde ∧ ∀ t : SpeyerTriple n,
        (t.fst = s → y.1 t ∈ X₀ lam) ∧ (t.snd = s → y.1 t ∈ X₁ lam) ∧
          (t.trd = s → y.1 t ∈ Xinfty lam) := Iff.rfl

/-- Every `speyerLocus` is contained in the ambient family `Gtilde`. -/
theorem speyerLocus_subset (X₀ X₁ Xinfty : Λ → Set G) (Gtilde : Set ((SpeyerTriple n → G) × B))
    (lam : Λ) (s : SpeyerMark n) : speyerLocus X₀ X₁ Xinfty Gtilde lam s ⊆ Gtilde :=
  fun _ hy ↦ hy.1

/-- Speyer's compactified family $\overline{\mathcal{Y}}^\lambda :=
\widetilde{X}_{\lambda^\vee}(\infty) \cap \bigcap_{j=1}^n \widetilde{X}_\square(a_j)$. -/
def speyerCompactFamily (X₀ X₁ Xinfty : Λ → Set G)
    (Gtilde : Set ((SpeyerTriple n → G) × B)) (lamDual box : Λ) :
    Set ((SpeyerTriple n → G) × B) :=
  speyerLocus X₀ X₁ Xinfty Gtilde lamDual .infty ∩
    ⋂ j : Fin n, speyerLocus X₀ X₁ Xinfty Gtilde box (.mark j)

/-- Explicit intersection formula for `speyerCompactFamily`. -/
theorem speyerCompactFamily_def (X₀ X₁ Xinfty : Λ → Set G)
    (Gtilde : Set ((SpeyerTriple n → G) × B)) (lamDual box : Λ) :
    speyerCompactFamily X₀ X₁ Xinfty Gtilde lamDual box =
      speyerLocus X₀ X₁ Xinfty Gtilde lamDual .infty ∩
        ⋂ j : Fin n, speyerLocus X₀ X₁ Xinfty Gtilde box (.mark j) := rfl

/-- Membership characterization for `speyerCompactFamily`. -/
@[simp, grind =] theorem mem_speyerCompactFamily_iff {X₀ X₁ Xinfty : Λ → Set G}
    {Gtilde : Set ((SpeyerTriple n → G) × B)} {lamDual box : Λ}
    {y : (SpeyerTriple n → G) × B} :
    y ∈ speyerCompactFamily X₀ X₁ Xinfty Gtilde lamDual box ↔
      y ∈ speyerLocus X₀ X₁ Xinfty Gtilde lamDual .infty ∧
        ∀ j : Fin n, y ∈ speyerLocus X₀ X₁ Xinfty Gtilde box (.mark j) := by
  simp [speyerCompactFamily]

/-- `speyerCompactFamily` is contained in the ambient family `Gtilde`. -/
theorem speyerCompactFamily_subset (X₀ X₁ Xinfty : Λ → Set G)
    (Gtilde : Set ((SpeyerTriple n → G) × B)) (lamDual box : Λ) :
    speyerCompactFamily X₀ X₁ Xinfty Gtilde lamDual box ⊆ Gtilde := fun _ hy ↦ hy.1.1

/-- Speyer's open Schubert family $\mathcal{Y}^\lambda$ restricted over an open base locus
`Bopen : Set B`. -/
def speyerOpenFamily (X₀ X₁ Xinfty : Λ → Set G)
    (Gtilde : Set ((SpeyerTriple n → G) × B)) (Bopen : Set B) (lamDual box : Λ) :
    Set ((SpeyerTriple n → G) × B) :=
  {y ∈ speyerCompactFamily X₀ X₁ Xinfty Gtilde lamDual box | y.2 ∈ Bopen}

/-- Explicit set-builder formula for `speyerOpenFamily`. -/
theorem speyerOpenFamily_def (X₀ X₁ Xinfty : Λ → Set G)
    (Gtilde : Set ((SpeyerTriple n → G) × B)) (Bopen : Set B) (lamDual box : Λ) :
    speyerOpenFamily X₀ X₁ Xinfty Gtilde Bopen lamDual box =
      {y ∈ speyerCompactFamily X₀ X₁ Xinfty Gtilde lamDual box | y.2 ∈ Bopen} := rfl

/-- Membership characterization for `speyerOpenFamily`. -/
@[simp, grind =] theorem mem_speyerOpenFamily_iff {X₀ X₁ Xinfty : Λ → Set G}
    {Gtilde : Set ((SpeyerTriple n → G) × B)} {Bopen : Set B} {lamDual box : Λ}
    {y : (SpeyerTriple n → G) × B} :
    y ∈ speyerOpenFamily X₀ X₁ Xinfty Gtilde Bopen lamDual box ↔
      y ∈ speyerCompactFamily X₀ X₁ Xinfty Gtilde lamDual box ∧ y.2 ∈ Bopen := Iff.rfl

/-- `speyerOpenFamily` is contained in `speyerCompactFamily`. -/
theorem speyerOpenFamily_subset_compact (X₀ X₁ Xinfty : Λ → Set G)
    (Gtilde : Set ((SpeyerTriple n → G) × B)) (Bopen : Set B) (lamDual box : Λ) :
    speyerOpenFamily X₀ X₁ Xinfty Gtilde Bopen lamDual box ⊆
      speyerCompactFamily X₀ X₁ Xinfty Gtilde lamDual box := fun _ hy ↦ hy.1

end SpeyerFamily

/-! ### Open moduli witnesses over `ℚ` -/

section OpenModuliWitnesses

/-- Concrete positive witness in `openModuliM0 ℚ 2`: `![P1.finite 2, P1.finite 3] ∈ M_{0,5}(ℚ)`. -/
theorem exists_mem_openModuliM0_rat : ∃ a : Fin 2 → P1 ℚ, a ∈ openModuliM0 ℚ 2 := by
  refine ⟨![P1.finite 2, P1.finite 3], ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro j; fin_cases j <;> simp

/-- Concrete negative witness for `openModuliM0 ℚ 2`: `![P1.finite 0, P1.finite 2]` hits $0$. -/
theorem exists_not_mem_openModuliM0_rat : ∃ a : Fin 2 → P1 ℚ, a ∉ openModuliM0 ℚ 2 :=
  ⟨![P1.finite 0, P1.finite 2], fun h ↦ (h.2 0).1 rfl⟩

end OpenModuliWitnesses
