module

public import PaperLib.Dynamics.Polynomial.ProjectiveLine
public import TauCeti.GroupTheory.Perm.Partition

import PaperLib.NumberTheory.Chebotarev.Gassmann.Basic
import TauCeti.Data.ZMod.OrderOf

/-!
# Finite Projective Line Cardinality and Cycle Structures on Cyclic Groups

This module establishes the finiteness and cardinality API for the projective line
$\mathbb{P}^1(K) = K \sqcup \{\infty\}$, together with the bijectivity criteria, fixed-point
formulas, and complete cycle decompositions (`Equiv.Perm.fullCycleType`) of modular multiplication
maps $x \mapsto m x$ on $\mathbb{Z}/N\mathbb{Z}$ and power maps $g \mapsto g^m$ on finite cyclic
groups. These cyclic-group permutation invariants underlie the Qureshi–Panario cycle-structure
theorem for Rédei permutations over $\mathbb{P}^1(\mathbb{F}_q)$.

## Main definitions

* `PaperLib.P1.instFintype`: canonical `Fintype` instance on $\mathbb{P}^1(K)$.
* `PaperLib.ZMod.mulMap`, `PaperLib.ZMod.mulPerm`: the modular multiplication map $x \mapsto m x$
  on $\mathbb{Z}/N\mathbb{Z}$ and its induced permutation for $\gcd(m, N) = 1$.
* `PaperLib.IsCyclic.powMap`, `PaperLib.IsCyclic.powPerm`: the power map $g \mapsto g^m$ on a
  group $G$ and its induced permutation on a finite cyclic group for $\gcd(m, |G|) = 1$.

## Main results

* `PaperLib.P1.card_p1`, `PaperLib.P1.natCard_p1`: cardinality identities
  $|\mathbb{P}^1(K)| = |K| + 1$.
* `PaperLib.ZMod.bijective_mulMap_iff`, `PaperLib.ZMod.mulMap_eq_iff`,
  `PaperLib.ZMod.mulPerm_eq_iff`: bijectivity characterization $\gcd(m, N) = 1$ and congruence
  criterion $m \equiv n \pmod N$.
* `PaperLib.ZMod.natCard_fixedPoints_mulMap`, `PaperLib.ZMod.natCard_fixedBy_mulPerm_pow`,
  `PaperLib.ZMod.fullCycleType_mulPerm`, `PaperLib.ZMod.fullCycleType_mulPerm_eq_iff`: fixed-point
  counts $\gcd(m - 1, N)$ and $\gcd(m^r - 1, N)$, Ahmad's divisor-sum full cycle decomposition
  $\sum_{d \mid N} \frac{\varphi(d)}{o_d(m)} \cdot \{o_d(m)\}$, and Deng's fixed-point equality
  criterion for `PaperLib.ZMod.mulPerm`.
* `PaperLib.IsCyclic.bijective_powMap_iff`, `PaperLib.IsCyclic.powMap_eq_iff`,
  `PaperLib.IsCyclic.powPerm_eq_iff`, `PaperLib.IsCyclic.natCard_fixedPoints_powMap`,
  `PaperLib.IsCyclic.natCard_fixedBy_powPerm_pow`,
  `PaperLib.IsCyclic.fullCycleType_powPerm_eq_mulPerm`, `PaperLib.IsCyclic.fullCycleType_powPerm`,
  `PaperLib.IsCyclic.fullCycleType_powPerm_eq_iff`: the corresponding power-map and permutation
  theory $g \mapsto g^m$ on finite cyclic groups $G$, transported along a cyclic generator
  equivalence $\mathbb{Z}/|G|\mathbb{Z} \simeq G$.

## References

* S. Ahmad, *Cycle structure of automorphisms of finite cyclic groups*,
  J. Combinatorial Theory 6 (1969), 370–374, doi:10.1016/s0021-9800(69)80032-3.
* C. Qureshi and D. Panario, *Rédei Actions on Finite Fields and Multiplication Map in Cyclic
  Group*, SIAM J. Discrete Math. 29 (2015), 1486–1503, doi:10.1137/140993338.
* G. L. Mullen and D. Panario, *Handbook of Finite Fields*, CRC Press, 2013,
  doi:10.1201/b15006.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  GTM 84, Springer, 1990, doi:10.1007/978-1-4757-2103-4.
-/

public section

namespace PaperLib

/-! ### 1. Finite Projective Line Cardinality -/

namespace P1

variable {K : Type*}

private def equivOption (K : Type*) : _root_.P1 K ≃ Option K where
  toFun
    | .finite x => some x
    | .infty => none
  invFun
    | some x => .finite x
    | none => .infty
  left_inv z := by cases z <;> rfl
  right_inv o := by cases o <;> rfl

/-- Canonical `Fintype` structure on $\mathbb{P}^1(K)$ transported from `Option K`. -/
@[instance_reducible]
def instFintype [Fintype K] : Fintype (_root_.P1 K) :=
  Fintype.ofEquiv (Option K) (equivOption K).symm

attribute [instance] instFintype

/-- For a `Fintype` $K$, the cardinality of $\mathbb{P}^1(K)$ equals $|K| + 1$. -/
@[simp]
theorem card_p1 [Fintype K] : Fintype.card (_root_.P1 K) = Fintype.card K + 1 := by
  rw [Fintype.card_congr (equivOption K), Fintype.card_option]

/-- For a finite type $K$, `Nat.card (P1 K)` equals `Nat.card K + 1`. -/
@[simp]
theorem natCard_p1 [Finite K] : Nat.card (_root_.P1 K) = Nat.card K + 1 := by
  cases nonempty_fintype K
  simp

end P1

/-! ### 2. Modular Multiplication Maps and Permutations on `ZMod N` -/

namespace ZMod

section Basic

/-- Left multiplication by the residue class of $m \in \mathbb{N}$ as a self-map $x \mapsto m x$
on $\mathbb{Z}/N\mathbb{Z}$. -/
def mulMap (N m : ℕ) : _root_.ZMod N → _root_.ZMod N :=
  fun x ↦ (m : _root_.ZMod N) * x

/-- Function-level unfolding of `PaperLib.ZMod.mulMap`. -/
theorem mulMap_def (N m : ℕ) : mulMap N m = fun x ↦ (m : _root_.ZMod N) * x := by rfl

/-- Pointwise evaluation of `PaperLib.ZMod.mulMap N m` at $x \in \mathbb{Z}/N\mathbb{Z}$. -/
@[simp, grind =]
theorem mulMap_apply (N m : ℕ) (x : _root_.ZMod N) :
    mulMap N m x = (m : _root_.ZMod N) * x := by rfl

/-- Multiplication by $0$ on $\mathbb{Z}/N\mathbb{Z}$ is the constant zero map. -/
@[simp]
theorem mulMap_zero (N : ℕ) : mulMap N 0 = fun _ ↦ 0 := by
  ext x
  simp

/-- Multiplication by $1$ on $\mathbb{Z}/N\mathbb{Z}$ is the identity map. -/
@[simp]
theorem mulMap_one (N : ℕ) : mulMap N 1 = id := by
  ext x
  simp

/-- Multiplicativity of `PaperLib.ZMod.mulMap` under composition: multiplying by $m n$ equals
multiplying by $n$ followed by $m$. -/
theorem mulMap_mul (N m n : ℕ) : mulMap N (m * n) = mulMap N m ∘ mulMap N n := by
  ext x
  simp [mul_assoc]

/-- The $r$-th iterate of `PaperLib.ZMod.mulMap N m` equals
`PaperLib.ZMod.mulMap N (m ^ r)`. -/
@[simp]
theorem mulMap_iterate (N m r : ℕ) : (mulMap N m)^[r] = mulMap N (m ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ, ih, pow_succ, mulMap_mul]

/-- Two modular multiplication maps `PaperLib.ZMod.mulMap N m` and `PaperLib.ZMod.mulMap N n`
are equal if and only if $m \equiv n \pmod N$. -/
theorem mulMap_eq_iff {N m n : ℕ} : mulMap N m = mulMap N n ↔ m ≡ n [MOD N] := by
  rw [← _root_.ZMod.natCast_eq_natCast_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext x; simp [h]⟩
  simpa using congrFun h 1

end Basic

section NeZero

variable {N m n : ℕ} [NeZero N]

/-- For positive $N$, the modular multiplication map $x \mapsto m x$ on $\mathbb{Z}/N\mathbb{Z}$
is bijective if and only if $\gcd(m, N) = 1$. -/
theorem bijective_mulMap_iff : Function.Bijective (mulMap N m) ↔ Nat.Coprime m N := by
  refine ⟨fun hbij ↦ ?_, fun hcop ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hbij.2 1
    rw [mulMap_apply] at hy
    exact (_root_.ZMod.isUnit_iff_coprime m N).mp (IsUnit.of_mul_eq_one y hy)
  · let u : (_root_.ZMod N)ˣ := _root_.ZMod.unitOfCoprime m hcop
    have heq : mulMap N m = fun x ↦ (u : _root_.ZMod N) * x := by
      ext x
      simp [u]
    rw [heq]
    exact (Units.mulLeft u).bijective

/-- The permutation of $\mathbb{Z}/N\mathbb{Z}$ induced by $x \mapsto m x$ when
$\gcd(m, N) = 1$. -/
noncomputable def mulPerm (hcop : Nat.Coprime m N) : Equiv.Perm (_root_.ZMod N) :=
  Equiv.ofBijective (mulMap N m) (bijective_mulMap_iff.mpr hcop)

/-- Definitional unfolding of `PaperLib.ZMod.mulPerm` via `Equiv.ofBijective`. -/
theorem mulPerm_def (hcop : Nat.Coprime m N) :
    mulPerm hcop = Equiv.ofBijective (mulMap N m) (bijective_mulMap_iff.mpr hcop) := by rfl

/-- Pointwise evaluation of `PaperLib.ZMod.mulPerm` at $x \in \mathbb{Z}/N\mathbb{Z}$. -/
@[simp, grind =]
theorem mulPerm_apply (hcop : Nat.Coprime m N) (x : _root_.ZMod N) :
    mulPerm hcop x = (m : _root_.ZMod N) * x := by rfl

/-- Coercing `PaperLib.ZMod.mulPerm` to a function recovers `PaperLib.ZMod.mulMap N m`. -/
theorem coe_mulPerm (hcop : Nat.Coprime m N) :
    (mulPerm hcop : _root_.ZMod N → _root_.ZMod N) = mulMap N m := by rfl

/-- For $m = 1$, `PaperLib.ZMod.mulPerm` is the identity permutation of
$\mathbb{Z}/N\mathbb{Z}$. -/
@[simp]
theorem mulPerm_one (hcop : Nat.Coprime 1 N) : mulPerm hcop = 1 := by
  ext x
  simp

/-- Group-law compatibility of `PaperLib.ZMod.mulPerm` with multiplication of coprime
multipliers. -/
theorem mulPerm_mul (hm : Nat.Coprime m N) (hn : Nat.Coprime n N) :
    mulPerm (hm.mul_left hn) = mulPerm hm * mulPerm hn := by
  ext x
  simp [mul_assoc]

/-- Pointwise evaluation of the $r$-th power of `PaperLib.ZMod.mulPerm` on
$\mathbb{Z}/N\mathbb{Z}$. -/
@[simp, grind =]
theorem mulPerm_pow_apply (hcop : Nat.Coprime m N) (r : ℕ) (x : _root_.ZMod N) :
    (mulPerm hcop ^ r) x = (m : _root_.ZMod N) ^ r * x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, mulPerm_apply, pow_succ', mul_assoc]

/-- The $r$-th power of `PaperLib.ZMod.mulPerm hcop` equals
`PaperLib.ZMod.mulPerm (hcop.pow_left r)`. -/
theorem mulPerm_pow (hcop : Nat.Coprime m N) (r : ℕ) :
    mulPerm hcop ^ r = mulPerm (hcop.pow_left r) := by
  ext x
  simp

/-- Two modular multiplication permutations `PaperLib.ZMod.mulPerm hm` and
`PaperLib.ZMod.mulPerm hn` are equal if and only if $m \equiv n \pmod N$. -/
theorem mulPerm_eq_iff (hm : Nat.Coprime m N) (hn : Nat.Coprime n N) :
    mulPerm hm = mulPerm hn ↔ m ≡ n [MOD N] := by
  rw [Equiv.ext_iff, ← funext_iff, coe_mulPerm, coe_mulPerm, mulMap_eq_iff]

/-- For positive $N$ and every integer $m \ge 1$, the number of fixed points of $x \mapsto m x$ in
$\mathbb{Z}/N\mathbb{Z}$ equals $\gcd(m - 1, N)$. -/
theorem natCard_fixedPoints_mulMap (hm : 1 ≤ m) :
    Nat.card (Function.fixedPoints (mulMap N m)) = Nat.gcd (m - 1) N := by
  have hmem (x : _root_.ZMod N) :
      x ∈ Function.fixedPoints (mulMap N m) ↔
        x ∈ (nsmulAddMonoidHom (m - 1) : _root_.ZMod N →+ _root_.ZMod N).ker := by
    rw [Function.mem_fixedPoints_iff, mulMap_apply, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
      nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one, sub_mul, one_mul, sub_eq_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivProp (funext fun x ↦ propext (hmem x))),
    IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]

/-- For positive $N$, $\gcd(m, N) = 1$, and any positive integer $r \ge 1$, the number of points in
$\mathbb{Z}/N\mathbb{Z}$ fixed by `(PaperLib.ZMod.mulPerm hcop) ^ r` equals
$\gcd(m^r - 1, N)$. -/
theorem natCard_fixedBy_mulPerm_pow (hcop : Nat.Coprime m N) {r : ℕ} (hr : 0 < r) :
    Nat.card (MulAction.fixedBy (_root_.ZMod N) (mulPerm hcop ^ r)) = Nat.gcd (m ^ r - 1) N := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.coprime_zero_left] at hcop
    subst hcop
    rw [zero_pow hr.ne']
    have htop : MulAction.fixedBy (_root_.ZMod 1) (mulPerm hcop ^ r) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim _ _
    rw [htop, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_zmod]
    rfl
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hset : MulAction.fixedBy (_root_.ZMod N) (mulPerm hcop ^ r) =
        Function.fixedPoints (mulMap N (m ^ r)) := by
      ext x
      rw [MulAction.mem_fixedBy, Equiv.Perm.smul_def, mulPerm_pow_apply,
        Function.mem_fixedPoints_iff, mulMap_apply, Nat.cast_pow]
    rw [hset, natCard_fixedPoints_mulMap (Nat.one_le_pow r m hm)]

/-- Full cycle decomposition of the modular multiplication permutation $x \mapsto m x$ on
$\mathbb{Z}/N\mathbb{Z}$ for $\gcd(m, N) = 1$: each divisor $d \mid N$ contributes
$\varphi(d) / o_d(m)$ cycles of length $o_d(m)$, where $o_d(m)$ is the multiplicative order of $m$
in $(\mathbb{Z}/d\mathbb{Z})^\times$. -/
theorem fullCycleType_mulPerm (hcop : Nat.Coprime m N) :
    (mulPerm hcop).fullCycleType =
      ∑ d ∈ N.divisors,
        Multiset.replicate
          (Nat.totient d / orderOf (m : _root_.ZMod d))
          (orderOf (m : _root_.ZMod d)) := by
  rcases eq_or_ne N 1 with rfl | hN1
  · have hperm : mulPerm hcop = (1 : Equiv.Perm (_root_.ZMod 1)) := Subsingleton.elim _ _
    have hord : orderOf (m : _root_.ZMod 1) = 1 :=
      orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
    rw [hperm, Equiv.Perm.fullCycleType_one, _root_.ZMod.card, Nat.divisors_one,
      Finset.sum_singleton, hord, Nat.totient_one, Nat.div_one]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hN1 (Nat.coprime_zero_left N |>.mp
      (hm0 ▸ hcop))
    have hord_info (d : ℕ) (hd : d ∈ N.divisors) :
        0 < orderOf (m : _root_.ZMod d) ∧ orderOf (m : _root_.ZMod d) ∣ Nat.totient d := by
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have : NeZero d := ⟨hd_pos.ne'⟩
      have hcop_d : Nat.Coprime m d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      let u : (_root_.ZMod d)ˣ := _root_.ZMod.unitOfCoprime m hcop_d
      have hord_u : orderOf (m : _root_.ZMod d) = orderOf u := by
        rw [← _root_.ZMod.coe_unitOfCoprime m hcop_d, orderOf_units]
      rw [hord_u]
      refine ⟨orderOf_pos u, ?_⟩
      rw [← _root_.ZMod.card_units_eq_totient]
      exact orderOf_dvd_card
    set μ : Multiset ℕ :=
      ∑ d ∈ N.divisors,
        Multiset.replicate
          (Nat.totient d / orderOf (m : _root_.ZMod d))
          (orderOf (m : _root_.ZMod d))
    have h0_lhs : 0 ∉ (mulPerm hcop).fullCycleType :=
      fun h0 ↦ (Equiv.Perm.pos_of_mem_fullCycleType h0).ne' rfl
    have h0_rhs : 0 ∉ μ := by
      rw [← Multiset.count_eq_zero, Multiset.count_sum']
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp only [Multiset.count_replicate, (hord_info d hd).1.ne', ↓reduceIte]
    refine Multiset.eq_of_zero_notMem_of_forall_sum_divisors_mul_count_eq h0_lhs h0_rhs
      fun r hr ↦ ?_
    rw [← Equiv.Perm.natCard_fixedBy_pow_eq_sum_divisors_fullCycleType (mulPerm hcop) hr,
      natCard_fixedBy_mulPerm_pow hcop hr]
    symm
    calc ∑ k ∈ r.divisors, k * μ.count k
        = ∑ k ∈ r.divisors, ∑ d ∈ N.divisors,
            k * (Multiset.replicate (d.totient / orderOf (m : _root_.ZMod d))
              (orderOf (m : _root_.ZMod d))).count k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Multiset.count_sum', Finset.mul_sum]
      _ = ∑ d ∈ N.divisors, ∑ k ∈ r.divisors,
            if orderOf (m : _root_.ZMod d) = k then d.totient else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Multiset.count_replicate]
          split_ifs with heq
          · subst heq
            exact Nat.mul_div_cancel' (hord_info d hd).2
          · exact mul_zero k
      _ = ∑ d ∈ N.divisors,
            if orderOf (m : _root_.ZMod d) ∈ r.divisors then d.totient else 0 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_ite_eq]
      _ = ∑ d ∈ (Nat.gcd (m ^ r - 1) N).divisors, d.totient := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d
          rw [Finset.mem_filter, Nat.mem_divisors, and_iff_left (NeZero.ne N), Nat.mem_divisors,
            and_iff_left hr.ne', ← _root_.ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hm_pos r,
            and_comm, ← Nat.dvd_gcd_iff, Nat.mem_divisors,
            and_iff_left (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)).ne']
      _ = Nat.gcd (m ^ r - 1) N := Nat.sum_totient _

/-- Two modular multiplication permutations on $\mathbb{Z}/N_1\mathbb{Z}$ and
$\mathbb{Z}/N_2\mathbb{Z}$ have the same full cycle type if and only if
$\gcd(m_1^r - 1, N_1) = \gcd(m_2^r - 1, N_2)$ for all integers $r \ge 1$. -/
theorem fullCycleType_mulPerm_eq_iff {N₁ N₂ m₁ m₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (h₁ : Nat.Coprime m₁ N₁) (h₂ : Nat.Coprime m₂ N₂) :
    (mulPerm h₁).fullCycleType = (mulPerm h₂).fullCycleType ↔
      ∀ r : ℕ, 0 < r → Nat.gcd (m₁ ^ r - 1) N₁ = Nat.gcd (m₂ ^ r - 1) N₂ := by
  rw [Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq]
  refine forall₂_congr fun r hr ↦ ?_
  rw [natCard_fixedBy_mulPerm_pow h₁ hr, natCard_fixedBy_mulPerm_pow h₂ hr]

end NeZero

end ZMod

/-! ### 3. Power Maps and Permutations on Finite Cyclic Groups -/

namespace IsCyclic

section Group

variable {G : Type*} [Group G]

/-- The $m$-th power map $g \mapsto g^m$ on a group $G$. -/
def powMap (m : ℕ) (g : G) : G :=
  g ^ m

/-- Function-level unfolding of `PaperLib.IsCyclic.powMap`. -/
theorem powMap_def (m : ℕ) : powMap (G := G) m = fun g ↦ g ^ m := by rfl

/-- Pointwise evaluation of `PaperLib.IsCyclic.powMap m` at $g \in G$. -/
@[simp, grind =]
theorem powMap_apply (m : ℕ) (g : G) : powMap m g = g ^ m := by rfl

/-- The $0$-th power map on $G$ sends every element to $1$. -/
@[simp]
theorem powMap_zero : powMap (G := G) 0 = fun _ ↦ 1 := by
  ext g
  simp

/-- The $1$-st power map on $G$ is the identity map. -/
@[simp]
theorem powMap_one : powMap (G := G) 1 = id := by
  ext g
  simp

/-- Multiplicativity of `PaperLib.IsCyclic.powMap` under composition: raising to $m n$ equals
raising to $n$ followed by $m$. -/
theorem powMap_mul (m n : ℕ) : powMap (G := G) (m * n) = powMap m ∘ powMap n := by
  ext g
  rw [Function.comp_apply, powMap_apply, powMap_apply, powMap_apply, ← pow_mul, Nat.mul_comm]

/-- The $r$-th iterate of `PaperLib.IsCyclic.powMap m` equals
`PaperLib.IsCyclic.powMap (m ^ r)`. -/
@[simp]
theorem powMap_iterate (m r : ℕ) : (powMap (G := G) m)^[r] = powMap (m ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ, ih, pow_succ, powMap_mul]

end Group

section Cyclic

variable {G : Type*} [Group G] [_root_.IsCyclic G]

/-- Underlying equivalence `ZMod (Nat.card G) ≃ G` induced by a generator of the cyclic group $G$,
intertwining `PaperLib.ZMod.mulMap` with `PaperLib.IsCyclic.powMap`. -/
private noncomputable def zmodEquiv : _root_.ZMod (Nat.card G) ≃ G :=
  Multiplicative.ofAdd.trans (zmodCyclicMulEquiv ‹_root_.IsCyclic G›).toEquiv

private lemma zmodEquiv_mulMap (m : ℕ) (x : _root_.ZMod (Nat.card G)) :
    zmodEquiv (G := G) (ZMod.mulMap (Nat.card G) m x) = powMap m (zmodEquiv x) := by
  simp [zmodEquiv, ← map_pow, ← ofAdd_nsmul]

/-- On any cyclic group $G$, the power maps $g \mapsto g^m$ and $g \mapsto g^n$ agree if and only
if $m \equiv n \pmod{\mathrm{Nat.card}\,G}$. -/
theorem powMap_eq_iff {m n : ℕ} :
    powMap (G := G) m = powMap (G := G) n ↔ m ≡ n [MOD Nat.card G] := by
  rw [← ZMod.mulMap_eq_iff]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ funext fun g ↦ ?_⟩
  · apply (zmodEquiv (G := G)).injective
    rw [zmodEquiv_mulMap, zmodEquiv_mulMap, congrFun h]
  · obtain ⟨x, rfl⟩ := (zmodEquiv (G := G)).surjective g
    rw [← zmodEquiv_mulMap, ← zmodEquiv_mulMap, congrFun h]

end Cyclic

section FiniteCyclic

variable {G : Type*} [Group G] [Finite G] [_root_.IsCyclic G] {m n : ℕ}

/-- On a finite cyclic group $G$, the power map $g \mapsto g^m$ is bijective if and only if
$\gcd(m, |G|) = 1$. -/
theorem bijective_powMap_iff :
    Function.Bijective (powMap (G := G) m) ↔ Nat.Coprime m (Nat.card G) := by
  rw [← ZMod.bijective_mulMap_iff]
  have hcomp : powMap (G := G) m ∘ zmodEquiv (G := G) =
      zmodEquiv (G := G) ∘ ZMod.mulMap (Nat.card G) m :=
    funext fun x ↦ (zmodEquiv_mulMap m x).symm
  rw [← (zmodEquiv (G := G)).bijective.of_comp_iff (powMap (G := G) m), hcomp,
    (zmodEquiv (G := G)).bijective.of_comp_iff']

/-- The permutation of a finite cyclic group $G$ induced by $g \mapsto g^m$ when
$\gcd(m, |G|) = 1$. -/
noncomputable def powPerm (hcop : Nat.Coprime m (Nat.card G)) : Equiv.Perm G :=
  Equiv.ofBijective (powMap m) (bijective_powMap_iff.mpr hcop)

/-- Definitional unfolding of `PaperLib.IsCyclic.powPerm` via `Equiv.ofBijective`. -/
theorem powPerm_def (hcop : Nat.Coprime m (Nat.card G)) :
    powPerm hcop = Equiv.ofBijective (powMap m) (bijective_powMap_iff.mpr hcop) := by rfl

/-- Pointwise evaluation of `PaperLib.IsCyclic.powPerm` at $g \in G$. -/
@[simp, grind =]
theorem powPerm_apply (hcop : Nat.Coprime m (Nat.card G)) (g : G) :
    powPerm hcop g = g ^ m := by rfl

/-- Coercing `PaperLib.IsCyclic.powPerm` to a function recovers `PaperLib.IsCyclic.powMap m`. -/
theorem coe_powPerm (hcop : Nat.Coprime m (Nat.card G)) :
    (powPerm hcop : G → G) = powMap m := by rfl

/-- For $m = 1$, `PaperLib.IsCyclic.powPerm` is the identity permutation of $G$. -/
@[simp]
theorem powPerm_one (hcop : Nat.Coprime 1 (Nat.card G)) : powPerm hcop = 1 := by
  ext g
  simp

/-- Group-law compatibility of `PaperLib.IsCyclic.powPerm` with multiplication of coprime
exponents. -/
theorem powPerm_mul (hm : Nat.Coprime m (Nat.card G)) (hn : Nat.Coprime n (Nat.card G)) :
    powPerm (hm.mul_left hn) = powPerm hm * powPerm hn := by
  ext g
  rw [Equiv.Perm.mul_apply, powPerm_apply, powPerm_apply, powPerm_apply, ← pow_mul, Nat.mul_comm]

/-- Pointwise evaluation of the $r$-th power of `PaperLib.IsCyclic.powPerm` on $G$. -/
@[simp, grind =]
theorem powPerm_pow_apply (hcop : Nat.Coprime m (Nat.card G)) (r : ℕ) (g : G) :
    (powPerm hcop ^ r) g = g ^ (m ^ r) := by
  induction r generalizing g with
  | zero => simp
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, powPerm_apply, pow_succ, pow_mul]

/-- The $r$-th power of `PaperLib.IsCyclic.powPerm hcop` equals
`PaperLib.IsCyclic.powPerm (hcop.pow_left r)`. -/
theorem powPerm_pow (hcop : Nat.Coprime m (Nat.card G)) (r : ℕ) :
    powPerm hcop ^ r = powPerm (hcop.pow_left r) := by
  ext g
  simp

/-- Two power permutations `PaperLib.IsCyclic.powPerm hm` and `PaperLib.IsCyclic.powPerm hn` on a
finite cyclic group $G$ are equal if and only if $m \equiv n \pmod{|G|}$. -/
theorem powPerm_eq_iff (hm : Nat.Coprime m (Nat.card G)) (hn : Nat.Coprime n (Nat.card G)) :
    powPerm hm = powPerm hn ↔ m ≡ n [MOD Nat.card G] := by
  rw [Equiv.ext_iff, ← funext_iff, coe_powPerm, coe_powPerm, powMap_eq_iff]

/-- On a finite cyclic group $G$, for every integer $m \ge 1$, the number of fixed points of
$g \mapsto g^m$ equals $\gcd(m - 1, |G|)$. -/
theorem natCard_fixedPoints_powMap (hm : 1 ≤ m) :
    Nat.card (Function.fixedPoints (powMap (G := G) m)) = Nat.gcd (m - 1) (Nat.card G) := by
  let e : Function.fixedPoints (ZMod.mulMap (Nat.card G) m) ≃
      Function.fixedPoints (powMap (G := G) m) :=
    { toFun := fun x ↦
        ⟨zmodEquiv x.1, by rw [Function.mem_fixedPoints_iff, ← zmodEquiv_mulMap, x.2]⟩
      invFun := fun g ↦ ⟨zmodEquiv.symm g.1, zmodEquiv.injective (by
        rw [zmodEquiv_mulMap, zmodEquiv.apply_symm_apply]
        exact g.2)⟩
      left_inv := fun x ↦ Subtype.ext (zmodEquiv.symm_apply_apply x.1)
      right_inv := fun g ↦ Subtype.ext (zmodEquiv.apply_symm_apply g.1) }
  rw [← Nat.card_congr e, ZMod.natCard_fixedPoints_mulMap hm]

/-- On a finite cyclic group $G$ with $\gcd(m, |G|) = 1$ and $r \ge 1$, the number of elements
fixed by `(PaperLib.IsCyclic.powPerm hcop) ^ r` equals $\gcd(m^r - 1, |G|)$. -/
theorem natCard_fixedBy_powPerm_pow (hcop : Nat.Coprime m (Nat.card G)) {r : ℕ} (hr : 0 < r) :
    Nat.card (MulAction.fixedBy G (powPerm hcop ^ r)) = Nat.gcd (m ^ r - 1) (Nat.card G) := by
  let e : MulAction.fixedBy (_root_.ZMod (Nat.card G)) (ZMod.mulPerm hcop ^ r) ≃
      MulAction.fixedBy G (powPerm hcop ^ r) :=
    { toFun := fun x ↦ ⟨zmodEquiv x.1, by
        have hx : (ZMod.mulPerm hcop ^ r) x.1 = x.1 := x.2
        have hstep : zmodEquiv (ZMod.mulMap (Nat.card G) (m ^ r) x.1) = zmodEquiv x.1 := by
          simpa using congrArg (zmodEquiv (G := G)) hx
        rw [zmodEquiv_mulMap, powMap_apply] at hstep
        simpa [MulAction.mem_fixedBy] using hstep⟩
      invFun := fun g ↦ ⟨zmodEquiv.symm g.1, by
        have hg : (powPerm hcop ^ r) g.1 = g.1 := g.2
        rw [powPerm_pow_apply] at hg
        change (ZMod.mulPerm hcop ^ r) (zmodEquiv.symm g.1) = zmodEquiv.symm g.1
        apply (zmodEquiv (G := G)).injective
        rw [ZMod.mulPerm_pow_apply, ← Nat.cast_pow, ← ZMod.mulMap_apply, zmodEquiv_mulMap,
          zmodEquiv.apply_symm_apply, powMap_apply, hg]⟩
      left_inv := fun x ↦ Subtype.ext (zmodEquiv.symm_apply_apply x.1)
      right_inv := fun g ↦ Subtype.ext (zmodEquiv.apply_symm_apply g.1) }
  rw [← Nat.card_congr e, ZMod.natCard_fixedBy_mulPerm_pow hcop hr]

end FiniteCyclic

section FintypeCyclic

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [_root_.IsCyclic G] {m : ℕ}

/-- Conjugating `PaperLib.ZMod.mulPerm` along a cyclic generator equivalence
$\mathbb{Z}/|G|\mathbb{Z} \simeq G$ shows that `PaperLib.IsCyclic.powPerm` has the exact same full
cycle type as `PaperLib.ZMod.mulPerm`. -/
theorem fullCycleType_powPerm_eq_mulPerm (hcop : Nat.Coprime m (Nat.card G)) :
    (powPerm (G := G) hcop).fullCycleType = (ZMod.mulPerm hcop).fullCycleType := by
  have hcongr : powPerm (G := G) hcop = (zmodEquiv (G := G)).permCongr (ZMod.mulPerm hcop) := by
    ext g
    rw [Equiv.permCongr_apply, ZMod.coe_mulPerm, zmodEquiv_mulMap, Equiv.apply_symm_apply,
      coe_powPerm]
  rw [hcongr, Equiv.Perm.fullCycleType_permCongr]

/-- Full cycle decomposition of the power permutation $g \mapsto g^m$ on a finite cyclic group $G$
for $\gcd(m, |G|) = 1$: each divisor $d \mid |G|$ contributes $\varphi(d) / o_d(m)$ cycles of
length $o_d(m)$. -/
theorem fullCycleType_powPerm (hcop : Nat.Coprime m (Nat.card G)) :
    (powPerm (G := G) hcop).fullCycleType =
      ∑ d ∈ (Nat.card G).divisors,
        Multiset.replicate
          (Nat.totient d / orderOf (m : _root_.ZMod d))
          (orderOf (m : _root_.ZMod d)) := by
  rw [fullCycleType_powPerm_eq_mulPerm, ZMod.fullCycleType_mulPerm]

/-- Two power permutations on finite cyclic groups $G_1$ and $G_2$ have the same full cycle type if
and only if $\gcd(m_1^r - 1, |G_1|) = \gcd(m_2^r - 1, |G_2|)$ for all integers $r \ge 1$. -/
theorem fullCycleType_powPerm_eq_iff {G₁ G₂ : Type*} [Group G₁] [Fintype G₁] [DecidableEq G₁]
    [_root_.IsCyclic G₁] [Group G₂] [Fintype G₂] [DecidableEq G₂] [_root_.IsCyclic G₂]
    {m₁ m₂ : ℕ} (h₁ : Nat.Coprime m₁ (Nat.card G₁)) (h₂ : Nat.Coprime m₂ (Nat.card G₂)) :
    (powPerm (G := G₁) h₁).fullCycleType = (powPerm (G := G₂) h₂).fullCycleType ↔
      ∀ r : ℕ, 0 < r →
        Nat.gcd (m₁ ^ r - 1) (Nat.card G₁) = Nat.gcd (m₂ ^ r - 1) (Nat.card G₂) := by
  rw [fullCycleType_powPerm_eq_mulPerm, fullCycleType_powPerm_eq_mulPerm,
    ZMod.fullCycleType_mulPerm_eq_iff]

end FintypeCyclic

end IsCyclic

/-! ### 4. Concrete Positive and Negative Witnesses -/

namespace ZMod

/-- Concrete positive witness: multiplication by $3$ on $\mathbb{Z}/10\mathbb{Z}$ is bijective. -/
theorem bijective_mulMap_ten_three : Function.Bijective (mulMap 10 3) :=
  bijective_mulMap_iff.mpr (by decide)

/-- Concrete negative witness: multiplication by $2$ on $\mathbb{Z}/10\mathbb{Z}$ is not
bijective. -/
theorem not_bijective_mulMap_ten_two : ¬ Function.Bijective (mulMap 10 2) := by
  rw [bijective_mulMap_iff]
  decide

/-- Concrete benchmark calculation: the permutation $x \mapsto 3 x$ on $\mathbb{Z}/10\mathbb{Z}$
decomposes into two fixed points and two $4$-cycles, giving full cycle type $\{1, 1, 4, 4\}$. -/
theorem fullCycleType_mulPerm_ten_three :
    (mulPerm (N := 10) (m := 3) rfl).fullCycleType = {1, 1, 4, 4} := by
  have hdiv : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
  have hord1 : orderOf ((3 : ℕ) : _root_.ZMod 1) = 1 :=
    orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
  have hord2 : orderOf ((3 : ℕ) : _root_.ZMod 2) = 1 := orderOf_eq_one_iff.mpr (by decide)
  have hord5 : orderOf ((3 : ℕ) : _root_.ZMod 5) = 4 :=
    orderOf_eq_iff (by norm_num) |>.mpr
      ⟨by decide, fun m hm4 hm0 ↦ by interval_cases m <;> decide⟩
  have hord10 : orderOf ((3 : ℕ) : _root_.ZMod 10) = 4 :=
    orderOf_eq_iff (by norm_num) |>.mpr
      ⟨by decide, fun m hm4 hm0 ↦ by interval_cases m <;> decide⟩
  rw [fullCycleType_mulPerm, hdiv]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [hord1, hord2, hord5, hord10]
  have ht1 : Nat.totient 1 = 1 := by decide
  have ht2 : Nat.totient 2 = 1 := by decide
  have ht5 : Nat.totient 5 = 4 := by decide
  have ht10 : Nat.totient 10 = 4 := by decide
  rw [ht1, ht2, ht5, ht10]
  rfl

/-- Concrete non-vacuity witness: $x \mapsto 3 x$ and $x \mapsto 7 x$ are distinct permutations of
$\mathbb{Z}/10\mathbb{Z}$ that share the same full cycle type $\{1, 1, 4, 4\}$. -/
theorem fullCycleType_mulPerm_ten_three_eq_seven :
    (mulPerm (N := 10) (m := 3) rfl).fullCycleType =
      (mulPerm (N := 10) (m := 7) rfl).fullCycleType ∧
    mulPerm (N := 10) (m := 3) rfl ≠ mulPerm (N := 10) (m := 7) rfl := by
  refine ⟨?_, ?_⟩
  · have hinv : mulPerm (N := 10) (m := 7) rfl = (mulPerm (N := 10) (m := 3) rfl)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← mulPerm_mul, ← mulPerm_one (N := 10) rfl, mulPerm_eq_iff]
      decide
    rw [hinv, Equiv.Perm.fullCycleType_inv]
  · rw [ne_eq, mulPerm_eq_iff]
    decide

end ZMod

namespace IsCyclic

/-- Concrete positive witness: cubing $u \mapsto u^3$ on the cyclic group
$(\mathbb{Z}/5\mathbb{Z})^\times$ of order $4$ is bijective. -/
theorem bijective_powMap_units_zmod_five_three :
    Function.Bijective (powMap (G := (_root_.ZMod 5)ˣ) 3) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [bijective_powMap_iff, Nat.card_eq_fintype_card, _root_.ZMod.card_units_eq_totient]
  decide

/-- Concrete negative witness: squaring $u \mapsto u^2$ on the cyclic group
$(\mathbb{Z}/5\mathbb{Z})^\times$ of order $4$ is not bijective. -/
theorem not_bijective_powMap_units_zmod_five_two :
    ¬ Function.Bijective (powMap (G := (_root_.ZMod 5)ˣ) 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [bijective_powMap_iff, Nat.card_eq_fintype_card, _root_.ZMod.card_units_eq_totient]
  decide

end IsCyclic

end PaperLib
