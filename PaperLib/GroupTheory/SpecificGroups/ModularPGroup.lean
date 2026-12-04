module

public import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic

import TauCeti.Data.ZMod.Two

/-!
# Quasihamiltonian Dichotomy for Modular Maximal-Cyclic $p$-Groups

This module establishes the quasihamiltonian and subgroup-lattice modularity dichotomy for
`ModularMaximalCyclicGroup p k` ($\mathrm{Mod}_{p, k} = M(p^{k+2}, p, 1 + p^{k+1})$ of order
$p^{k+3}$ for prime $p$ and $k \in \mathbb{N}$):

1. **Cyclic-subgroup criterion**: a group $G$ is quasihamiltonian iff every pair of cyclic
   subgroups permutes (`Group.isQuasihamiltonian_iff_forall_zpowers`).
2. **Semidirect power formulas**: $(i, j)^m = (i(m + \binom{m}{2}\tilde{\jmath} p^{k+1}),\, m j)$
   for all $p, k, m \in \mathbb{N}$, specializing to $(i, j)^p = (p i, 0)$ for odd $p$ and to
   $(i, j)^2 = (2 i (1 + \tilde{\jmath} 2^k), 0)$ for $p = 2$, where $1 + \tilde{\jmath} 2^k$ is a
   unit whenever $0 < k$.
3. **Exceptional parameter $(2, 0)$**: `ModularMaximalCyclicGroup 2 0` is explicitly isomorphic to
   `DihedralGroup 4` (`ModularMaximalCyclicGroup.mulEquivDihedralFour`), hence has non-modular
   subgroup lattice, is not quasihamiltonian, and has subgroup commutativity degree $< 1$.
4. **Four-way dichotomy and witnesses**: for prime $p$ and $k \in \mathbb{N}$, quasihamiltonianity,
   subgroup commutativity degree $1$, and subgroup-lattice modularity are each equivalent to
   $p \neq 2 \lor 0 < k$ (`ModularMaximalCyclicGroup.tfae_isQuasihamiltonian`), while the generators
   $a, s$ never commute elementwise and $\langle s \rangle$ is never normal. Concrete witnesses are
   provided at $(3, 0)$ (order $27$), $(2, 1)$ (order $16$), and $(2, 0)$ (order $8$).

## Main declarations

* `Group.isQuasihamiltonian_iff_forall_zpowers`: cyclic-subgroup criterion for quasihamiltonianity.
* `ModularMaximalCyclicGroup.instFinite`: finiteness instance for `p ≠ 0`.
* `ModularMaximalCyclicGroup.left_pow`, `ModularMaximalCyclicGroup.pow_eq`,
  `ModularMaximalCyclicGroup.pow_mk`, `ModularMaximalCyclicGroup.pow_of_odd`,
  `ModularMaximalCyclicGroup.pow_mk_of_odd`, `ModularMaximalCyclicGroup.sq_two`,
  `ModularMaximalCyclicGroup.sq_mk_two`,
  `ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow`: semidirect power formulas.
* `ModularMaximalCyclicGroup.mulEquivDihedralFour`,
  `ModularMaximalCyclicGroup.not_isModularLattice_two_zero`,
  `ModularMaximalCyclicGroup.not_isQuasihamiltonian_two_zero`,
  `ModularMaximalCyclicGroup.subgroupCommutativityDegree_two_zero_lt_one`,
  `ModularMaximalCyclicGroup.subgroupCommutativityDegree_two_zero_ne_one`: isomorphism
  $\mathrm{Mod}_{2, 0} \simeq* D_4$ and non-modularity / non-quasihamiltonianity at $(2, 0)$.
* `ModularMaximalCyclicGroup.isQuasihamiltonian_of_ne_two_or_pos`,
  `ModularMaximalCyclicGroup.isQuasihamiltonian_iff`,
  `ModularMaximalCyclicGroup.subgroupCommutativityDegree_eq_one_iff`,
  `ModularMaximalCyclicGroup.isModularLattice_iff`,
  `ModularMaximalCyclicGroup.tfae_isQuasihamiltonian`: four-way quasihamiltonian dichotomy.
* `ModularMaximalCyclicGroup.commutator_zpowers_a_s_ne_bot`,
  `ModularMaximalCyclicGroup.not_normal_zpowers_s`,
  `ModularMaximalCyclicGroup.not_isDedekind`: non-commutativity of generators and non-Dedekindness.
* `ModularMaximalCyclicGroup.nat_card_three_zero`,
  `ModularMaximalCyclicGroup.isQuasihamiltonian_three_zero`,
  `ModularMaximalCyclicGroup.isModularLattice_three_zero`,
  `ModularMaximalCyclicGroup.subgroupCommutativityDegree_three_zero`,
  `ModularMaximalCyclicGroup.nat_card_two_one`,
  `ModularMaximalCyclicGroup.isQuasihamiltonian_two_one`,
  `ModularMaximalCyclicGroup.isModularLattice_two_one`,
  `ModularMaximalCyclicGroup.subgroupCommutativityDegree_two_one`,
  `ModularMaximalCyclicGroup.nat_card_two_zero`: witnesses at $(3, 0)$, $(2, 1)$, and $(2, 0)$.
-/

public section

open scoped Pointwise commutatorElement

/-! ### 1. Cyclic-Subgroup Criterion for Quasihamiltonian Groups -/

namespace Group

/-- A group $G$ is quasihamiltonian if and only if every pair of cyclic subgroups
$\langle x \rangle, \langle y \rangle \le G$ permutes. -/
theorem isQuasihamiltonian_iff_forall_zpowers {G : Type*} [Group G] :
    IsQuasihamiltonian G ↔
      ∀ x y : G, Subgroup.ArePermutable (Subgroup.zpowers x) (Subgroup.zpowers y) := by
  refine ⟨fun h x y ↦ h (Subgroup.zpowers x) (Subgroup.zpowers y), fun h H K ↦ ?_⟩
  rw [Subgroup.arePermutable_iff]
  ext g
  simp only [Set.mem_mul, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hmem : x * y ∈ (Subgroup.zpowers x : Set G) * (Subgroup.zpowers y : Set G) :=
      Set.mul_mem_mul (Subgroup.mem_zpowers x) (Subgroup.mem_zpowers y)
    rw [Subgroup.arePermutable_iff.mp (h x y)] at hmem
    rcases Set.mem_mul.mp hmem with ⟨b, hb, a, ha, hab⟩
    exact ⟨b, Subgroup.zpowers_le.mpr hy hb, a, Subgroup.zpowers_le.mpr hx ha, hab⟩
  · rintro ⟨y, hy, x, hx, rfl⟩
    have hmem : y * x ∈ (Subgroup.zpowers y : Set G) * (Subgroup.zpowers x : Set G) :=
      Set.mul_mem_mul (Subgroup.mem_zpowers y) (Subgroup.mem_zpowers x)
    rw [Subgroup.arePermutable_iff.mp (h y x)] at hmem
    rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, Subgroup.zpowers_le.mpr hx ha, b, Subgroup.zpowers_le.mpr hy hb, hab⟩

end Group

namespace ModularMaximalCyclicGroup

/-- Whenever `p ≠ 0`, `ModularMaximalCyclicGroup p k` is finite (its cardinality is
$p^{k+3} \neq 0$). -/
instance instFinite {p k : ℕ} [NeZero p] : Finite (ModularMaximalCyclicGroup p k) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card]; exact pow_ne_zero _ (NeZero.ne p))

/-! ### 2. Semidirect Power Formulas -/

section PowerFormulas

private lemma p_pow_k_add_one_sq (p k : ℕ) :
    ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
  rcases eq_or_ne p 0 with rfl | _
  · simp [zero_pow (Nat.succ_ne_zero _)]
  · rw [← pow_mul]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))

private lemma action_apply_toAdd_eq {p k : ℕ} (y : Multiplicative (ZMod p))
    (x : Multiplicative (ZMod (p ^ (k + 2)))) :
    Multiplicative.toAdd
        (SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k) y x) =
      (1 + ((Multiplicative.toAdd y).val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * Multiplicative.toAdd x := by
  rw [SplitMetacyclicGroup.action_apply_toAdd]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hu : scaleUnit 0 k = 1 := by ext; simp [zero_pow (Nat.succ_ne_zero _)]
    simp [hu, zero_pow (Nat.succ_ne_zero _)]
  · have : NeZero p := ⟨hp0⟩
    rw [ZMod.cast_eq_val, zpow_natCast, val_scaleUnit_pow]

private lemma action_pow_toAdd {p k : ℕ} (y : Multiplicative (ZMod p)) (m : ℕ)
    (x : Multiplicative (ZMod (p ^ (k + 2)))) :
    Multiplicative.toAdd
        (SplitMetacyclicGroup.action (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)
          (y ^ m) x) =
      (1 + (m : ZMod (p ^ (k + 2))) *
          ((Multiplicative.toAdd y).val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * Multiplicative.toAdd x := by
  have hp_sq := p_pow_k_add_one_sq p k
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ y m, map_mul, MulAut.mul_apply, ih, action_apply_toAdd_eq, Nat.cast_add,
      Nat.cast_one]
    set c : ZMod (p ^ (k + 2)) := ((Multiplicative.toAdd y).val : ZMod (p ^ (k + 2)))
    set q : ZMod (p ^ (k + 2)) := (p : ZMod (p ^ (k + 2))) ^ (k + 1)
    calc (1 + (m : ZMod (p ^ (k + 2))) * c * q) * ((1 + c * q) * Multiplicative.toAdd x)
        = (1 + ((m : ZMod (p ^ (k + 2))) + 1) * c * q) * Multiplicative.toAdd x +
            (m : ZMod (p ^ (k + 2))) * c ^ 2 * q ^ 2 * Multiplicative.toAdd x := by ring
      _ = (1 + ((m : ZMod (p ^ (k + 2))) + 1) * c * q) * Multiplicative.toAdd x := by
            rw [hp_sq, mul_zero, zero_mul, add_zero]

/-- Additive left coordinate of the $m$-th power of $g \in \mathrm{Mod}_{p, k}$ for arbitrary
$p, k, m \in \mathbb{N}$:
$\mathrm{toAdd}((g^m).\mathrm{left}) = i (m + \binom{m}{2}\tilde{\jmath}\, p^{k+1})$. -/
theorem left_pow {p k : ℕ} (g : ModularMaximalCyclicGroup p k) (m : ℕ) :
    Multiplicative.toAdd (g ^ m).left =
      Multiplicative.toAdd g.left *
        ((m : ZMod (p ^ (k + 2))) +
          (m.choose 2 : ZMod (p ^ (k + 2))) *
            ((Multiplicative.toAdd g.right).val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hright : (g ^ m).right = g.right ^ m :=
      map_pow SemidirectProduct.rightHom g m
    rw [pow_succ g m, SemidirectProduct.mul_left, toAdd_mul, ih, hright, action_pow_toAdd,
      Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_add,
      Nat.cast_one]
    ring

/-- General $m$-th power formula in `ModularMaximalCyclicGroup p k` for all
$p, k, m \in \mathbb{N}$: $(i, j)^m = (i(m + \binom{m}{2}\tilde{\jmath}\, p^{k+1}),\, j^m)$. -/
theorem pow_eq {p k : ℕ} (g : ModularMaximalCyclicGroup p k) (m : ℕ) :
    g ^ m =
      ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left *
          ((m : ZMod (p ^ (k + 2))) +
            (m.choose 2 : ZMod (p ^ (k + 2))) *
              ((Multiplicative.toAdd g.right).val : ZMod (p ^ (k + 2))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1))),
        g.right ^ m⟩ :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective (by rw [left_pow, toAdd_ofAdd]))
    (map_pow SemidirectProduct.rightHom g m)

/-- Coordinate form of the $m$-th power formula in `ModularMaximalCyclicGroup p k` on
`⟨ofAdd i, ofAdd j⟩`. -/
theorem pow_mk {p k : ℕ} (i : ZMod (p ^ (k + 2))) (j : ZMod p) (m : ℕ) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup p k) ^ m =
      ⟨Multiplicative.ofAdd (i *
          ((m : ZMod (p ^ (k + 2))) +
            (m.choose 2 : ZMod (p ^ (k + 2))) * (j.val : ZMod (p ^ (k + 2))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1))),
        Multiplicative.ofAdd ((m : ZMod p) * j)⟩ := by
  rw [pow_eq]
  refine SemidirectProduct.ext rfl (Multiplicative.toAdd.injective ?_)
  simp [nsmul_eq_mul]

/-- $p$-th power formula in `ModularMaximalCyclicGroup p k` for odd $p$:
$g^p = (p i, 0)$ for every $g = (i, j) \in \mathrm{Mod}_{p, k}$. -/
theorem pow_of_odd {p k : ℕ} (hp : Odd p) (g : ModularMaximalCyclicGroup p k) :
    g ^ p = SemidirectProduct.inl
      (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left)) := by
  have hdvd_choose : p ∣ p.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp odd_one).two_dvd]
    exact dvd_mul_right p _
  obtain ⟨q, hq⟩ := hdvd_choose
  have hzero : (p.choose 2 : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 := by
    rw [hq, Nat.cast_mul, mul_right_comm, ← pow_succ', ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hright : g.right ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  rw [pow_eq]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hright
  simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
  calc Multiplicative.toAdd g.left *
        ((p : ZMod (p ^ (k + 2))) +
          (p.choose 2 : ZMod (p ^ (k + 2))) *
            ((Multiplicative.toAdd g.right).val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1))
      = (p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left +
          Multiplicative.toAdd g.left *
            ((Multiplicative.toAdd g.right).val : ZMod (p ^ (k + 2))) *
            ((p.choose 2 : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by ring
    _ = (p : ZMod (p ^ (k + 2))) * Multiplicative.toAdd g.left := by
          rw [hzero, mul_zero, add_zero]

/-- Coordinate form of the $p$-th power formula for odd $p$:
$(i, j)^p = (p i, 0)$ in `ModularMaximalCyclicGroup p k`. -/
theorem pow_mk_of_odd {p k : ℕ} (hp : Odd p) (i : ZMod (p ^ (k + 2))) (j : ZMod p) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup p k) ^ p =
      SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) * i)) := by
  simpa using pow_of_odd hp
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup p k)

/-- Squaring formula in `ModularMaximalCyclicGroup 2 k` for arbitrary $k \in \mathbb{N}$:
$(i, j)^2 = (2 i (1 + \tilde{\jmath}\, 2^k), 0)$. -/
theorem sq_two (k : ℕ) (g : ModularMaximalCyclicGroup 2 k) :
    g ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd
      (2 * Multiplicative.toAdd g.left *
        (1 + ((Multiplicative.toAdd g.right).val : ZMod (2 ^ (k + 2))) *
          (2 : ZMod (2 ^ (k + 2))) ^ k))) := by
  have hright : g.right ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  rw [pow_eq]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hright
  simp only [SemidirectProduct.left_inl, toAdd_ofAdd, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  rw [pow_succ (2 : ZMod (2 ^ (k + 2))) k]
  ring

/-- Coordinate form of the squaring formula in `ModularMaximalCyclicGroup 2 k`:
$(i, j)^2 = (2 i (1 + \tilde{\jmath}\, 2^k), 0)$. -/
theorem sq_mk_two (k : ℕ) (i : ZMod (2 ^ (k + 2))) (j : ZMod 2) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup 2 k) ^ 2 =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (2 * i * (1 + (j.val : ZMod (2 ^ (k + 2))) * (2 : ZMod (2 ^ (k + 2))) ^ k))) := by
  simpa using sq_two k
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup 2 k)

/-- For $0 < k$ and every $j \in \mathbb{Z}/2\mathbb{Z}$, the factor $1 + \tilde{\jmath}\, 2^k$
appearing in the squaring formula for `ModularMaximalCyclicGroup 2 k` is a unit in
$\mathbb{Z}/2^{k+2}\mathbb{Z}$. -/
theorem isUnit_one_add_val_mul_two_pow {k : ℕ} (hk : 0 < k) (j : ZMod 2) :
    IsUnit (1 + (j.val : ZMod (2 ^ (k + 2))) * (2 : ZMod (2 ^ (k + 2))) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have heq : 1 + (j.val : ZMod (2 ^ (m + 1 + 2))) * (2 : ZMod (2 ^ (m + 1 + 2))) ^ (m + 1) =
      2 * ((j.val : ZMod (2 ^ (m + 1 + 2))) * (2 : ZMod (2 ^ (m + 1 + 2))) ^ m) + 1 := by
    rw [pow_succ (2 : ZMod (2 ^ (m + 1 + 2))) m]
    ring
  rw [heq]
  exact ZMod.isUnit_two_mul_add isUnit_one

end PowerFormulas

/-! ### 3. Exceptional Parameter `(2, 0)` and Isomorphism with `DihedralGroup 4` -/

section TwoZero

/-- Explicit group isomorphism `ModularMaximalCyclicGroup 2 0 ≃* DihedralGroup 4` sending
$(i, 0) \mapsto r_i$ and $(i, 1) \mapsto sr_{-i}$. -/
@[expose] def mulEquivDihedralFour : ModularMaximalCyclicGroup 2 0 ≃* DihedralGroup 4 where
  toFun g :=
    if Multiplicative.toAdd g.right = 0 then DihedralGroup.r (Multiplicative.toAdd g.left)
    else DihedralGroup.sr (-Multiplicative.toAdd g.left)
  invFun
    | .r i => ⟨Multiplicative.ofAdd i, 1⟩
    | .sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩
  left_inv := by
    rintro ⟨a, b⟩
    rcases Multiplicative.eq_one_or_eq_ofAdd_one b with rfl | rfl
    · refine SemidirectProduct.ext ?_ rfl
      simp
    · refine SemidirectProduct.ext ?_ ?_
      · change Multiplicative.ofAdd (-(-Multiplicative.toAdd a)) = a
        rw [neg_neg, ofAdd_toAdd]
      · rfl
  right_inv := by
    rintro (i | i)
    · rfl
    · change DihedralGroup.sr (-(-i)) = DihedralGroup.sr i
      rw [neg_neg]
  map_mul' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hact : ∀ x : Multiplicative (ZMod 4),
        Multiplicative.toAdd (SplitMetacyclicGroup.action (2 ^ (0 + 2)) 2
          (scaleUnit 2 0) (scaleUnit_pow 2 0) (Multiplicative.ofAdd 1) x) =
          -Multiplicative.toAdd x := fun x ↦ by
      rw [action_apply_toAdd_eq]
      change (1 + ((1 : ZMod 2).val : ZMod 4) * (2 : ZMod 4) ^ 1) * Multiplicative.toAdd x =
        -Multiplicative.toAdd x
      rw [show (1 + ((1 : ZMod 2).val : ZMod 4) * (2 : ZMod 4) ^ 1) = -1 by decide, neg_one_mul]
    rcases Multiplicative.eq_one_or_eq_ofAdd_one b₁ with rfl | rfl <;>
      rcases Multiplicative.eq_one_or_eq_ofAdd_one b₂ with rfl | rfl
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_one, map_one,
        MulAut.one_apply, toAdd_one, ↓reduceIte, toAdd_mul, DihedralGroup.r_mul_r]
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, one_mul, map_one,
        MulAut.one_apply, toAdd_one, toAdd_ofAdd, ↓reduceIte,
        show (1 : ZMod 2) ≠ 0 by decide, toAdd_mul, DihedralGroup.r_mul_sr]
      exact congrArg DihedralGroup.sr (by ring)
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_one, toAdd_one,
        toAdd_ofAdd, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, toAdd_mul, hact,
        DihedralGroup.sr_mul_r]
      exact congrArg DihedralGroup.sr (by ring)
    · have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        rw [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide, ofAdd_zero]
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, h11, toAdd_one,
        toAdd_ofAdd, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, toAdd_mul, hact,
        DihedralGroup.sr_mul_sr]
      exact congrArg DihedralGroup.r (by ring)

/-- Definitional formula for `ModularMaximalCyclicGroup.mulEquivDihedralFour`. -/
theorem mulEquivDihedralFour_def (g : ModularMaximalCyclicGroup 2 0) :
    mulEquivDihedralFour g =
      if Multiplicative.toAdd g.right = 0 then DihedralGroup.r (Multiplicative.toAdd g.left)
      else DihedralGroup.sr (-Multiplicative.toAdd g.left) := rfl

/-- `mulEquivDihedralFour` sends the canonical base generator `a` to the rotation `r 1`. -/
@[simp, grind =]
theorem mulEquivDihedralFour_a :
    mulEquivDihedralFour (SplitMetacyclicGroup.a _ _ (scaleUnit 2 0) (scaleUnit_pow 2 0)) =
      DihedralGroup.r 1 := rfl

/-- `mulEquivDihedralFour` sends the canonical acting generator `s` to the reflection `sr 0`. -/
@[simp, grind =]
theorem mulEquivDihedralFour_s :
    mulEquivDihedralFour (SplitMetacyclicGroup.s _ _ (scaleUnit 2 0) (scaleUnit_pow 2 0)) =
      DihedralGroup.sr 0 := by
  change (if (1 : ZMod 2) = 0 then DihedralGroup.r 0 else DihedralGroup.sr (-0)) =
    DihedralGroup.sr 0
  rw [ite_eq_right (by decide), neg_zero]

/-- Inverse evaluation of `mulEquivDihedralFour` on a rotation `r i`. -/
@[simp, grind =]
theorem mulEquivDihedralFour_symm_r (i : ZMod 4) :
    mulEquivDihedralFour.symm (DihedralGroup.r i) =
      SemidirectProduct.inl (Multiplicative.ofAdd i) := rfl

/-- Inverse evaluation of `mulEquivDihedralFour` on a reflection `sr i`. -/
@[simp, grind =]
theorem mulEquivDihedralFour_symm_sr (i : ZMod 4) :
    mulEquivDihedralFour.symm (DihedralGroup.sr i) =
      ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩ := rfl

/-- The subgroup lattice of `ModularMaximalCyclicGroup 2 0` ($\simeq* D_4$) is not modular. -/
theorem not_isModularLattice_two_zero :
    ¬ IsModularLattice (Subgroup (ModularMaximalCyclicGroup 2 0)) :=
  fun h ↦ Subgroup.not_isModularLattice_subgroup_dihedralGroup_four
    ((Order.isModularLattice_congr mulEquivDihedralFour.mapSubgroup).mp h)

/-- `ModularMaximalCyclicGroup 2 0` ($\simeq* D_4$) is not quasihamiltonian. -/
theorem not_isQuasihamiltonian_two_zero :
    ¬ Group.IsQuasihamiltonian (ModularMaximalCyclicGroup 2 0) :=
  fun h ↦ not_isModularLattice_two_zero h.isModularLattice

/-- `ModularMaximalCyclicGroup 2 0` does not have subgroup commutativity degree `1`. -/
theorem subgroupCommutativityDegree_two_zero_ne_one :
    Group.subgroupCommutativityDegree (ModularMaximalCyclicGroup 2 0) ≠ 1 :=
  mt Group.subgroupCommutativityDegree_eq_one_iff.mp not_isQuasihamiltonian_two_zero

/-- `ModularMaximalCyclicGroup 2 0` has subgroup commutativity degree strictly less than `1`. -/
theorem subgroupCommutativityDegree_two_zero_lt_one :
    Group.subgroupCommutativityDegree (ModularMaximalCyclicGroup 2 0) < 1 :=
  lt_of_le_of_ne Group.subgroupCommutativityDegree_le_one
    subgroupCommutativityDegree_two_zero_ne_one

end TwoZero

/-! ### 4. Quasihamiltonian Dichotomy and Four-Way Equivalence -/

section Dichotomy

private lemma commutator_le_zpowers_of_not_dvd {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k)
    {g : ModularMaximalCyclicGroup p k} (hndvd : ¬ p ∣ (Multiplicative.toAdd g.left).val) :
    commutator (ModularMaximalCyclicGroup p k) ≤ Subgroup.zpowers g := by
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hi_unit : IsUnit (Multiplicative.toAdd g.left) := by
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (k + 2)
  have hex_unit : ∃ u : (ZMod (p ^ (k + 2)))ˣ,
      g ^ p = SemidirectProduct.inl
        (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) * (u : ZMod (p ^ (k + 2))))) := by
    rcases eq_or_ne p 2 with rfl | hp2
    · have hk : 0 < k := h.resolve_left (by decide)
      have hu : IsUnit (Multiplicative.toAdd g.left *
          (1 + ((Multiplicative.toAdd g.right).val : ZMod (2 ^ (k + 2))) *
            (2 : ZMod (2 ^ (k + 2))) ^ k)) :=
        hi_unit.mul (isUnit_one_add_val_mul_two_pow hk (Multiplicative.toAdd g.right))
      refine ⟨hu.unit, ?_⟩
      rw [sq_two, IsUnit.unit_spec, Nat.cast_ofNat, ← mul_assoc]
    · refine ⟨hi_unit.unit, ?_⟩
      rw [pow_of_odd (hp.odd_of_ne_two hp2), IsUnit.unit_spec]
  obtain ⟨u, hgp⟩ := hex_unit
  rw [commutator_eq_zpowers, Subgroup.zpowers_le]
  have hmem :
      ((g ^ p) ^ (p ^ k)) ^ (ZMod.cast (((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) : ℤ)
        ∈ Subgroup.zpowers g :=
    zpow_mem (pow_mem (pow_mem (Subgroup.mem_zpowers g) p) (p ^ k)) _
  have heq :
      ((g ^ p) ^ (p ^ k)) ^ (ZMod.cast (((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) : ℤ)
        = SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) ^ (k + 1))) := by
    rw [hgp, ← map_pow, ← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, toAdd_pow, toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul,
      ZMod.intCast_zmod_cast, Nat.cast_pow]
    calc (((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) *
            ((p : ZMod (p ^ (k + 2))) ^ k *
              ((p : ZMod (p ^ (k + 2))) * (u : ZMod (p ^ (k + 2)))))
        = (p : ZMod (p ^ (k + 2))) ^ (k + 1) *
            ((u : ZMod (p ^ (k + 2))) * ((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) := by
            rw [pow_succ (p : ZMod (p ^ (k + 2))) k]; ring
      _ = (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by rw [Units.mul_inv, mul_one]
  rwa [heq] at hmem

private lemma mem_center_inl_of_dvd {p k : ℕ} (hp : p.Prime)
    {x : Multiplicative (ZMod (p ^ (k + 2)))} (hx : p ∣ (Multiplicative.toAdd x).val) :
    (SemidirectProduct.inl x : ModularMaximalCyclicGroup p k) ∈
      Subgroup.center (ModularMaximalCyclicGroup p k) := by
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨q, hq⟩ := hx
  rw [center_eq_zpowers hp k, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  refine ⟨(q : ZMod (p ^ (k + 2))), SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl⟩
  simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
  rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hq, Nat.cast_mul]

private lemma commute_of_dvd {p k : ℕ} (hp : p.Prime) {x y : ModularMaximalCyclicGroup p k}
    (hx : p ∣ (Multiplicative.toAdd x.left).val) (hy : p ∣ (Multiplicative.toAdd y.left).val) :
    Commute x y := by
  have hx_eq : x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right :=
    SemidirectProduct.ext (by simp) (by simp)
  have hy_eq : y = SemidirectProduct.inl y.left * SemidirectProduct.inr y.right :=
    SemidirectProduct.ext (by simp) (by simp)
  have hzx := mem_center_inl_of_dvd hp hx
  have hzy := mem_center_inl_of_dvd hp hy
  have hcx : ∀ z : ModularMaximalCyclicGroup p k, Commute (SemidirectProduct.inl x.left) z :=
    fun z ↦ (Subgroup.mem_center_iff.mp hzx z).symm
  have hcy : ∀ z : ModularMaximalCyclicGroup p k, Commute z (SemidirectProduct.inl y.left) :=
    fun z ↦ Subgroup.mem_center_iff.mp hzy z
  have hrinr : Commute (SemidirectProduct.inr x.right : ModularMaximalCyclicGroup p k)
      (SemidirectProduct.inr y.right) :=
    (Commute.all x.right y.right).map SemidirectProduct.inr
  rw [hx_eq, hy_eq]
  exact (hcx _).mul_left ((hcy _).mul_right hrinr)

/-- Whenever $p$ is prime and $p \neq 2 \lor 0 < k$, `ModularMaximalCyclicGroup p k` is
quasihamiltonian (every pair of subgroups permutes). -/
theorem isQuasihamiltonian_of_ne_two_or_pos {p k : ℕ} (hp : p.Prime) (h : p ≠ 2 ∨ 0 < k) :
    Group.IsQuasihamiltonian (ModularMaximalCyclicGroup p k) := by
  rw [Group.isQuasihamiltonian_iff_forall_zpowers]
  intro x y
  by_cases hx : p ∣ (Multiplicative.toAdd x.left).val
  · by_cases hy : p ∣ (Multiplicative.toAdd y.left).val
    · refine Subgroup.ArePermutable.of_commutator_eq_bot ?_
      rw [eq_bot_iff, Subgroup.commutator_le]
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact ((commute_of_dvd hp hx hy).zpow_left m).zpow_right n
    · have : (Subgroup.zpowers y).Normal :=
        Subgroup.Normal.of_commutator_le (G := ModularMaximalCyclicGroup p k)
          (commutator_le_zpowers_of_not_dvd hp h hy)
      exact Subgroup.ArePermutable.of_normal_right _
  · have : (Subgroup.zpowers x).Normal :=
      Subgroup.Normal.of_commutator_le (G := ModularMaximalCyclicGroup p k)
        (commutator_le_zpowers_of_not_dvd hp h hx)
    exact Subgroup.ArePermutable.of_normal_left _

/-- **Quasihamiltonian dichotomy for modular maximal-cyclic $p$-groups**: for every prime $p$ and
$k \in \mathbb{N}$, the following four properties of `ModularMaximalCyclicGroup p k` are
equivalent:
1. `ModularMaximalCyclicGroup p k` is quasihamiltonian;
2. its subgroup commutativity degree equals `1`;
3. its subgroup lattice `Subgroup (ModularMaximalCyclicGroup p k)` is modular;
4. `p ≠ 2 ∨ 0 < k` (equivalently, `(p, k) ≠ (2, 0)`). -/
theorem tfae_isQuasihamiltonian {p k : ℕ} (hp : p.Prime) :
    let _ := finite hp k
    List.TFAE
      [ Group.IsQuasihamiltonian (ModularMaximalCyclicGroup p k),
        Group.subgroupCommutativityDegree (ModularMaximalCyclicGroup p k) = 1,
        IsModularLattice (Subgroup (ModularMaximalCyclicGroup p k)),
        p ≠ 2 ∨ 0 < k ] := by
  intro _
  tfae_have 1 ↔ 2 := Group.subgroupCommutativityDegree_eq_one_iff.symm
  tfae_have 1 → 3 := Group.IsQuasihamiltonian.isModularLattice
  tfae_have 3 → 4 := by
    intro hmod
    by_contra h
    push Not at h
    rcases h with ⟨rfl, hk0⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk0
    exact not_isModularLattice_two_zero hmod
  tfae_have 4 → 1 := isQuasihamiltonian_of_ne_two_or_pos hp
  tfae_finish

/-- For every prime $p$ and $k \in \mathbb{N}$, `ModularMaximalCyclicGroup p k` is quasihamiltonian
if and only if $p \neq 2 \lor 0 < k$. -/
theorem isQuasihamiltonian_iff {p k : ℕ} (hp : p.Prime) :
    Group.IsQuasihamiltonian (ModularMaximalCyclicGroup p k) ↔ p ≠ 2 ∨ 0 < k :=
  (tfae_isQuasihamiltonian (k := k) hp).out 1 4

/-- For every prime $p$ and $k \in \mathbb{N}$, `ModularMaximalCyclicGroup p k` has subgroup
commutativity degree `1` if and only if $p \neq 2 \lor 0 < k$. -/
theorem subgroupCommutativityDegree_eq_one_iff {p k : ℕ} (hp : p.Prime) :
    let _ := finite hp k
    Group.subgroupCommutativityDegree (ModularMaximalCyclicGroup p k) = 1 ↔ p ≠ 2 ∨ 0 < k :=
  (tfae_isQuasihamiltonian (k := k) hp).out 2 4

/-- For every prime $p$ and $k \in \mathbb{N}$, `Subgroup (ModularMaximalCyclicGroup p k)` is a
modular lattice if and only if $p \neq 2 \lor 0 < k$. -/
theorem isModularLattice_iff {p k : ℕ} (hp : p.Prime) :
    IsModularLattice (Subgroup (ModularMaximalCyclicGroup p k)) ↔ p ≠ 2 ∨ 0 < k :=
  (tfae_isQuasihamiltonian (k := k) hp).out 3 4

end Dichotomy

/-! ### 5. Non-Commutativity of Generators, Non-Dedekindness, and Concrete Witnesses -/

section Witnesses

private lemma p_pow_k_add_one_ne_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p : ZMod (p ^ (k + 2))) ^ (k + 1) ≠ 0 := by
  intro h0
  have hdvd : p ^ (k + 2) ∣ p ^ (k + 1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h0)
  have hle : k + 2 ≤ k + 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

private lemma commutatorElement_s_a (p k : ℕ) :
    ⁅SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k),
      SplitMetacyclicGroup.a (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) ^ (k + 1))) := by
  have h := SplitMetacyclicGroup.commutatorElement_s_inl (p ^ (k + 2)) p (scaleUnit p k)
    (scaleUnit_pow p k) 1
  simpa only [SplitMetacyclicGroup.a_def, val_scaleUnit, add_sub_cancel_left, mul_one] using h

/-- For every prime $p$ and $k \in \mathbb{N}$, the cyclic subgroups generated by the canonical
generators $a = (1, 0)$ and $s = (0, 1)$ of `ModularMaximalCyclicGroup p k` do not commute
elementwise (their commutator subgroup is nontrivial). -/
theorem commutator_zpowers_a_s_ne_bot {p k : ℕ} (hp : p.Prime) :
    ⁅Subgroup.zpowers
        (SplitMetacyclicGroup.a (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)),
      Subgroup.zpowers
        (SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k))⁆ ≠ ⊥ := by
  intro hbot
  have hcomm_eq :
      ⁅SplitMetacyclicGroup.a (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k),
        SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)⁆ = 1 :=
    Subgroup.mem_bot.mp (hbot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_zpowers _)
      (Subgroup.mem_zpowers _))
  have hsa : ⁅SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k),
      SplitMetacyclicGroup.a (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)⁆ = 1 := by
    rw [← commutatorElement_inv, hcomm_eq, inv_one]
  have h0 := congrArg (fun z : ModularMaximalCyclicGroup p k ↦ Multiplicative.toAdd z.left)
    ((commutatorElement_s_a p k).symm.trans hsa)
  simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one] at h0
  exact p_pow_k_add_one_ne_zero hp k h0

/-- For every prime $p$ and $k \in \mathbb{N}$, the acting cyclic subgroup $\langle s \rangle$ of
`ModularMaximalCyclicGroup p k` is not normal. -/
theorem not_normal_zpowers_s {p k : ℕ} (hp : p.Prime) :
    ¬ (Subgroup.zpowers
        (SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k))).Normal := by
  intro hnorm
  let a : ModularMaximalCyclicGroup p k :=
    SplitMetacyclicGroup.a (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)
  let s : ModularMaximalCyclicGroup p k :=
    SplitMetacyclicGroup.s (p ^ (k + 2)) p (scaleUnit p k) (scaleUnit_pow p k)
  have hconj : a * s⁻¹ * a⁻¹ ∈ Subgroup.zpowers s :=
    hnorm.conj_mem s⁻¹ (inv_mem (Subgroup.mem_zpowers s)) a
  have hcomm : ⁅s, a⁆ ∈ Subgroup.zpowers s := by
    have hmul : s * (a * s⁻¹ * a⁻¹) = ⁅s, a⁆ := by rw [commutatorElement_def]; group
    exact hmul ▸ (Subgroup.zpowers s).mul_mem (Subgroup.mem_zpowers s) hconj
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hcomm
  have hsz : s ^ z = SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ZMod p)) ^ z) := by
    dsimp only [s]; rw [SplitMetacyclicGroup.s_def, map_zpow]
  have hleft := congrArg (fun g : ModularMaximalCyclicGroup p k ↦ Multiplicative.toAdd g.left)
    ((commutatorElement_s_a p k).symm.trans (hz.symm.trans hsz))
  simp only [SemidirectProduct.left_inl, SemidirectProduct.left_inr, toAdd_ofAdd,
    toAdd_one] at hleft
  exact p_pow_k_add_one_ne_zero hp k hleft

/-- For every prime $p$ and $k \in \mathbb{N}$, `ModularMaximalCyclicGroup p k` is not a Dedekind
group (giving a family of non-Dedekind quasihamiltonian $p$-groups whenever
$p \neq 2 \lor 0 < k$). -/
theorem not_isDedekind {p k : ℕ} (hp : p.Prime) :
    ¬ Group.IsDedekind (ModularMaximalCyclicGroup p k) :=
  fun h ↦ not_normal_zpowers_s hp (Group.isDedekind_iff.mp h _)

/-- Concrete witness at $(3, 0)$: `ModularMaximalCyclicGroup 3 0` has order `27`. -/
theorem nat_card_three_zero : Nat.card (ModularMaximalCyclicGroup 3 0) = 27 := by
  rw [nat_card]; norm_num

/-- Concrete witness at $(3, 0)$: `ModularMaximalCyclicGroup 3 0` (order `27`, non-Dedekind) is
quasihamiltonian. -/
theorem isQuasihamiltonian_three_zero :
    Group.IsQuasihamiltonian (ModularMaximalCyclicGroup 3 0) :=
  isQuasihamiltonian_of_ne_two_or_pos (by decide : Nat.Prime 3) (Or.inl (by decide))

/-- Concrete witness at $(3, 0)$: `Subgroup (ModularMaximalCyclicGroup 3 0)` is a modular
lattice. -/
theorem isModularLattice_three_zero :
    IsModularLattice (Subgroup (ModularMaximalCyclicGroup 3 0)) :=
  isQuasihamiltonian_three_zero.isModularLattice

/-- Concrete witness at $(3, 0)$: `ModularMaximalCyclicGroup 3 0` has subgroup commutativity
degree `1`. -/
theorem subgroupCommutativityDegree_three_zero :
    Group.subgroupCommutativityDegree (ModularMaximalCyclicGroup 3 0) = 1 :=
  Group.subgroupCommutativityDegree_eq_one_iff.mpr isQuasihamiltonian_three_zero

/-- Concrete witness at $(2, 1)$: `ModularMaximalCyclicGroup 2 1` has order `16`. -/
theorem nat_card_two_one : Nat.card (ModularMaximalCyclicGroup 2 1) = 16 := by
  rw [nat_card]; norm_num

/-- Concrete witness at $(2, 1)$: `ModularMaximalCyclicGroup 2 1` (order `16`, non-Dedekind) is
quasihamiltonian. -/
theorem isQuasihamiltonian_two_one :
    Group.IsQuasihamiltonian (ModularMaximalCyclicGroup 2 1) :=
  isQuasihamiltonian_of_ne_two_or_pos (by decide : Nat.Prime 2) (Or.inr Nat.one_pos)

/-- Concrete witness at $(2, 1)$: `Subgroup (ModularMaximalCyclicGroup 2 1)` is a modular
lattice. -/
theorem isModularLattice_two_one :
    IsModularLattice (Subgroup (ModularMaximalCyclicGroup 2 1)) :=
  isQuasihamiltonian_two_one.isModularLattice

/-- Concrete witness at $(2, 1)$: `ModularMaximalCyclicGroup 2 1` has subgroup commutativity
degree `1`. -/
theorem subgroupCommutativityDegree_two_one :
    Group.subgroupCommutativityDegree (ModularMaximalCyclicGroup 2 1) = 1 :=
  Group.subgroupCommutativityDegree_eq_one_iff.mpr isQuasihamiltonian_two_one

/-- Concrete witness at $(2, 0)$: `ModularMaximalCyclicGroup 2 0` ($\simeq* D_4$) has order `8`. -/
theorem nat_card_two_zero : Nat.card (ModularMaximalCyclicGroup 2 0) = 8 := by
  rw [nat_card]; norm_num

end Witnesses

end ModularMaximalCyclicGroup
