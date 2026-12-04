module

public import PaperLib.Dynamics.Surface.Subdivision

/-!
# Twisted Sheet (Slit) Origami Coverings and Corner Holonomy

This module develops combinatorial twisted sheet (slit) origami coverings
`Dynamics.Origami.slitCover` on `Sq × K` defined by edge monodromy cocycles
`α β : Sq → Equiv.Perm K` over an arbitrary base origami `O : Origami Sq` and sheet set `K`,
together with single-step, `ℤ`-iterated, and full vertex holonomy permutations, the fiber
monodromy subgroup, multiplicative vertex ramification and relative branching formulas, the
unconditional bijection between holonomy orbits and vertex fibers, the fiber-monodromy
connectedness characterization, and the concrete connected genus-$2$ slit cover of the $2 \times 2$
torus origami.

## Main declarations

- `Dynamics.Origami.slitCover`, `Dynamics.Origami.slitProj`,
  `Dynamics.Origami.isCovering_slitProj`: twisted sheet (slit) origami covering $O(\alpha, \beta)$
  on `Sq × K` and its canonical base covering `Prod.fst`.
- `Dynamics.Origami.cornerStepHolonomy`, `Dynamics.Origami.cornerIterHolonomy`,
  `Dynamics.Origami.vertexHolonomy`, `Dynamics.Origami.fiberMonodromySubgroup`: single-step,
  `ℤ`-iterated, and full vertex holonomy permutations in `Equiv.Perm K`, cocycle law, corner
  commutator iterate formula, and fiber monodromy subgroup $M_{s_0}(O(\alpha, \beta))$.
- `Dynamics.Origami.vertexRamification_slitCover_vertexMk`,
  `Dynamics.Origami.vertexBranchingIndex_slitProj_vertexMk`,
  `Dynamics.Origami.slitVertexFiberEquiv`, `Dynamics.Origami.isConnected_slitCover_iff`,
  `Dynamics.Origami.isConnected_slitCover_of_isPretransitive_vertexHolonomy`: multiplicative period
  formula, relative branching index, unconditional vertex-fiber orbit bijection, and connectedness
  characterizations.
- `Dynamics.Origami.torusTwoSlitOrigami`, `Dynamics.Origami.isConnected_torusTwoSlitOrigami`,
  `Dynamics.Origami.card_vertices_torusTwoSlitOrigami`,
  `Dynamics.Origami.genus_torusTwoSlitOrigami`,
  `Dynamics.Origami.not_isConnected_torusTwoTrivialSlit`: connected degree-$2$, genus-$2$ slit
  cover of $T_2$ with $6$ vertices, and disconnected trivial-cocycle witness.
-/

@[expose] public section

namespace Dynamics

namespace Origami

section SlitCoverBasic

variable {Sq K : Type*}

/-- Horizontal gluing permutation on `Sq × K` twisted by `α : Sq → Equiv.Perm K`, sending `(s, k)`
to `(O.σa s, α s k)`. -/
def slitCoverσa (O : Origami Sq) (α : Sq → Equiv.Perm K) : Equiv.Perm (Sq × K) where
  toFun p := (O.σa p.1, α p.1 p.2)
  invFun p := (O.σa⁻¹ p.1, (α (O.σa⁻¹ p.1))⁻¹ p.2)
  left_inv p := Prod.ext (O.σa.symm_apply_apply p.1) (by simp)
  right_inv p := Prod.ext (O.σa.apply_symm_apply p.1) (by simp)

/-- Pointwise evaluation of `O.slitCoverσa α` on `(s, k)`. -/
lemma slitCoverσa_def (O : Origami Sq) (α : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    O.slitCoverσa α (s, k) = (O.σa s, α s k) := rfl

/-- Vertical gluing permutation on `Sq × K` twisted by `β : Sq → Equiv.Perm K`, sending `(s, k)`
to `(O.σb s, β s k)`. -/
def slitCoverσb (O : Origami Sq) (β : Sq → Equiv.Perm K) : Equiv.Perm (Sq × K) where
  toFun p := (O.σb p.1, β p.1 p.2)
  invFun p := (O.σb⁻¹ p.1, (β (O.σb⁻¹ p.1))⁻¹ p.2)
  left_inv p := Prod.ext (O.σb.symm_apply_apply p.1) (by simp)
  right_inv p := Prod.ext (O.σb.apply_symm_apply p.1) (by simp)

/-- Pointwise evaluation of `O.slitCoverσb β` on `(s, k)`. -/
lemma slitCoverσb_def (O : Origami Sq) (β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    O.slitCoverσb β (s, k) = (O.σb s, β s k) := rfl

/-- Twisted sheet (slit) origami covering $O(\alpha, \beta)$ on `Sq × K` with horizontal and
vertical edge monodromy cocycles `α β : Sq → Equiv.Perm K`. -/
def slitCover (O : Origami Sq) (α β : Sq → Equiv.Perm K) : Origami (Sq × K) :=
  ⟨O.slitCoverσa α, O.slitCoverσb β⟩

/-- Definitional formula for `O.slitCover α β`. -/
lemma slitCover_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) :
    O.slitCover α β = ⟨O.slitCoverσa α, O.slitCoverσb β⟩ := rfl

/-- Evaluation of `(O.slitCover α β).σa` on `(s, k)`. -/
@[simp, grind =]
lemma slitCover_σa_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    (O.slitCover α β).σa (s, k) = (O.σa s, α s k) := rfl

/-- Evaluation of `(O.slitCover α β).σb` on `(s, k)`. -/
@[simp, grind =]
lemma slitCover_σb_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    (O.slitCover α β).σb (s, k) = (O.σb s, β s k) := rfl

/-- Evaluation of `(O.slitCover α β).σa⁻¹` on `(s, k)`. -/
@[simp, grind =]
lemma slitCover_σa_inv_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    (O.slitCover α β).σa⁻¹ (s, k) = (O.σa⁻¹ s, (α (O.σa⁻¹ s))⁻¹ k) := rfl

/-- Evaluation of `(O.slitCover α β).σb⁻¹` on `(s, k)`. -/
@[simp, grind =]
lemma slitCover_σb_inv_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    (O.slitCover α β).σb⁻¹ (s, k) = (O.σb⁻¹ s, (β (O.σb⁻¹ s))⁻¹ k) := rfl

/-- Canonical first-coordinate base projection $p_1 : \mathrm{Sq} \times K \to \mathrm{Sq}$
sending `(s, k)` to `s`. -/
def slitProj (Sq K : Type*) : Sq × K → Sq := Prod.fst

/-- Definitional equality `slitProj Sq K = Prod.fst`. -/
lemma slitProj_def (Sq K : Type*) : slitProj Sq K = Prod.fst := rfl

/-- Evaluation of `slitProj Sq K` on `(s, k)`. -/
@[simp, grind =]
lemma slitProj_apply (s : Sq) (k : K) : slitProj Sq K (s, k) = s := rfl

/-- For every base origami `O` and cocycles `α, β`, `Origami.slitProj Sq K` is an origami covering
from `O.slitCover α β` onto `O`. -/
theorem isCovering_slitProj (O : Origami Sq) (α β : Sq → Equiv.Perm K) :
    IsCovering (O.slitCover α β) O (slitProj Sq K) := by
  rw [isCovering_iff]
  exact ⟨fun ⟨s, k⟩ ↦ rfl, fun ⟨s, k⟩ ↦ rfl⟩

end SlitCoverBasic

section CornerAndVertexHolonomy

variable {Sq K : Type*}

/-- Single-step corner holonomy permutation
$h_{\alpha, \beta}(s) := \alpha(\sigma_c(s))^{-1}\, \beta(\sigma_a(\sigma_c(s)))^{-1}\,
\alpha(\sigma_b(s))\, \beta(s) \in \mathrm{Sym}(K)$ around the upper-right corner of `s : Sq`. -/
def cornerStepHolonomy (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) : Equiv.Perm K :=
  (α (O.cornerPerm s))⁻¹ * (β (O.σa (O.cornerPerm s)))⁻¹ * α (O.σb s) * β s

/-- Definitional formula for `O.cornerStepHolonomy α β s`. -/
lemma cornerStepHolonomy_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    O.cornerStepHolonomy α β s =
      (α (O.cornerPerm s))⁻¹ * (β (O.σa (O.cornerPerm s)))⁻¹ * α (O.σb s) * β s := rfl

/-- Pointwise evaluation of `O.cornerStepHolonomy α β s` on a sheet `k : K`. -/
@[simp, grind =]
lemma cornerStepHolonomy_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    O.cornerStepHolonomy α β s k =
      (α (O.cornerPerm s))⁻¹ ((β (O.σa (O.cornerPerm s)))⁻¹ (α (O.σb s) (β s k))) := rfl

private lemma cornerStepHolonomy_eq_inv_mul (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    O.cornerStepHolonomy α β s =
      (α (O.cornerPerm s))⁻¹ * (β (O.σb⁻¹ (O.σa (O.σb s))))⁻¹ * α (O.σb s) * β s := by
  have hs : O.σa (O.cornerPerm s) = O.σb⁻¹ (O.σa (O.σb s)) := by
    rw [cornerPerm_apply]; simp
  rw [cornerStepHolonomy_def, hs]

/-- Explicit single-step corner commutator formula on `O.slitCover α β`:
`(O.slitCover α β).cornerPerm (s, k) = (O.cornerPerm s, O.cornerStepHolonomy α β s k)`. -/
@[grind =]
theorem cornerPerm_slitCover_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    (O.slitCover α β).cornerPerm (s, k) = (O.cornerPerm s, O.cornerStepHolonomy α β s k) := by
  rw [cornerPerm_apply, slitCover_σb_apply, slitCover_σa_apply, slitCover_σb_inv_apply,
    slitCover_σa_inv_apply]
  have hc : O.σa⁻¹ (O.σb⁻¹ (O.σa (O.σb s))) = O.cornerPerm s := rfl
  refine Prod.ext rfl ?_
  rw [hc, O.cornerStepHolonomy_eq_inv_mul α β s]
  rfl

/-- Auxiliary `ℕ`-indexed iterated corner holonomy along forward `O.cornerPerm`-orbits. -/
def cornerIterHolonomyNat (O : Origami Sq) (α β : Sq → Equiv.Perm K) : ℕ → Sq → Equiv.Perm K
  | 0 => Function.const Sq 1
  | n + 1 => fun s ↦
      O.cornerStepHolonomy α β ((O.cornerPerm ^ n) s) * O.cornerIterHolonomyNat α β n s

/-- Definitional recurrence for `O.cornerIterHolonomyNat α β`. -/
lemma cornerIterHolonomyNat_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) (n : ℕ) (s : Sq) :
    O.cornerIterHolonomyNat α β n s =
      match n with
      | 0 => 1
      | m + 1 => O.cornerStepHolonomy α β ((O.cornerPerm ^ m) s) *
          O.cornerIterHolonomyNat α β m s := by
  cases n <;> rfl

/-- Integer-indexed iterated corner holonomy $h_{\alpha, \beta}^{(z)}(s) \in \mathrm{Sym}(K)$
($z \in \mathbb{Z}$), satisfying $h^{(0)}(s) = 1$,
$h^{(n+1)}(s) = h(\sigma_c^n(s))\, h^{(n)}(s)$, and
$h^{(-m)}(s) = (h^{(m)}(\sigma_c^{-m}(s)))^{-1}$ for $m \ge 1$. -/
def cornerIterHolonomy (O : Origami Sq) (α β : Sq → Equiv.Perm K) (z : ℤ) (s : Sq) :
    Equiv.Perm K :=
  match z with
  | Int.ofNat n => O.cornerIterHolonomyNat α β n s
  | Int.negSucc m =>
      (O.cornerIterHolonomyNat α β (m + 1) ((O.cornerPerm ^ (-(m + 1 : ℤ))) s))⁻¹

/-- Definitional formula for `O.cornerIterHolonomy α β`. -/
lemma cornerIterHolonomy_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) (z : ℤ) (s : Sq) :
    O.cornerIterHolonomy α β z s =
      match z with
      | Int.ofNat n => O.cornerIterHolonomyNat α β n s
      | Int.negSucc m =>
          (O.cornerIterHolonomyNat α β (m + 1) ((O.cornerPerm ^ (-(m + 1 : ℤ))) s))⁻¹ := rfl

/-- Zero-step iterated corner holonomy is the identity permutation. -/
@[simp, grind =]
lemma cornerIterHolonomy_zero (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    O.cornerIterHolonomy α β 0 s = 1 := rfl

/-- Forward step recurrence for `O.cornerIterHolonomy α β` at `((n + 1 : ℕ) : ℤ)`. -/
@[grind =]
lemma cornerIterHolonomy_natCast_succ (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (n : ℕ) (s : Sq) :
    O.cornerIterHolonomy α β ((n + 1 : ℕ) : ℤ) s =
      O.cornerStepHolonomy α β ((O.cornerPerm ^ n) s) * O.cornerIterHolonomy α β n s := rfl

/-- Forward step recurrence for `O.cornerIterHolonomy α β` at `(n : ℤ) + 1`. -/
@[simp, grind =]
lemma cornerIterHolonomy_natCast_add_one (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (n : ℕ) (s : Sq) :
    O.cornerIterHolonomy α β ((n : ℤ) + 1) s =
      O.cornerStepHolonomy α β ((O.cornerPerm ^ n) s) * O.cornerIterHolonomy α β n s := rfl

/-- One-step iterated corner holonomy equals `O.cornerStepHolonomy α β s`. -/
@[simp, grind =]
lemma cornerIterHolonomy_one (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    O.cornerIterHolonomy α β 1 s = O.cornerStepHolonomy α β s :=
  mul_one (O.cornerStepHolonomy α β s)

/-- Negative-integer evaluation of `O.cornerIterHolonomy α β` at `Int.negSucc m`. -/
@[simp, grind =]
lemma cornerIterHolonomy_negSucc (O : Origami Sq) (α β : Sq → Equiv.Perm K) (m : ℕ) (s : Sq) :
    O.cornerIterHolonomy α β (Int.negSucc m) s =
      (O.cornerIterHolonomy α β ((m + 1 : ℕ) : ℤ) ((O.cornerPerm ^ (-(m + 1 : ℤ))) s))⁻¹ := rfl

/-- Natural-power iterate formula for `(O.slitCover α β).cornerPerm`. -/
theorem cornerPerm_slitCover_pow_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (n : ℕ) (s : Sq) (k : K) :
    ((O.slitCover α β).cornerPerm ^ n) (s, k) =
      ((O.cornerPerm ^ n) s, O.cornerIterHolonomy α β n s k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cornerPerm_slitCover_apply, pow_succ',
      Equiv.Perm.mul_apply, O.cornerIterHolonomy_natCast_succ α β n s, Equiv.Perm.mul_apply]

/-- Integer-power iterate formula for `(O.slitCover α β).cornerPerm`: for all $z \in \mathbb{Z}$,
`((O.slitCover α β).cornerPerm ^ z) (s, k) = ((O.cornerPerm ^ z) s, cornerIterHolonomy z s k)`. -/
@[grind =]
theorem cornerPerm_slitCover_zpow_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (z : ℤ) (s : Sq) (k : K) :
    ((O.slitCover α β).cornerPerm ^ z) (s, k) =
      ((O.cornerPerm ^ z) s, O.cornerIterHolonomy α β z s k) := by
  cases z with
  | ofNat n => exact O.cornerPerm_slitCover_pow_apply α β n s k
  | negSucc m =>
    apply ((O.slitCover α β).cornerPerm ^ (m + 1)).injective
    have hz : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
    have h1 : ((O.slitCover α β).cornerPerm ^ (m + 1 : ℕ)) *
        ((O.slitCover α β).cornerPerm ^ Int.negSucc m) = 1 := by
      rw [← zpow_natCast, ← zpow_add, hz, zpow_zero]
    have h2 : (O.cornerPerm ^ (m + 1 : ℕ)) * (O.cornerPerm ^ Int.negSucc m) = 1 := by
      rw [← zpow_natCast, ← zpow_add, hz, zpow_zero]
    have hlhs : ((O.slitCover α β).cornerPerm ^ (m + 1))
        (((O.slitCover α β).cornerPerm ^ Int.negSucc m) (s, k)) = (s, k) := by
      rw [← Equiv.Perm.mul_apply, h1, Equiv.Perm.one_apply]
    have hb : (O.cornerPerm ^ (m + 1)) ((O.cornerPerm ^ Int.negSucc m) s) = s := by
      rw [← Equiv.Perm.mul_apply, h2, Equiv.Perm.one_apply]
    rw [hlhs, cornerPerm_slitCover_pow_apply, hb, cornerIterHolonomy_negSucc]
    have hexp : (-(m + 1 : ℤ)) = Int.negSucc m := by omega
    rw [hexp]
    refine Prod.ext rfl ?_
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Cocycle law for `O.cornerIterHolonomy α β` over $\mathbb{Z}$:
$h^{(z_1 + z_2)}(s) = h^{(z_1)}(\sigma_c^{z_2}(s))\, h^{(z_2)}(s)$. -/
theorem cornerIterHolonomy_add (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (z₁ z₂ : ℤ) (s : Sq) :
    O.cornerIterHolonomy α β (z₁ + z₂) s =
      O.cornerIterHolonomy α β z₁ ((O.cornerPerm ^ z₂) s) * O.cornerIterHolonomy α β z₂ s := by
  ext k
  have h := O.cornerPerm_slitCover_zpow_apply α β (z₁ + z₂) s k
  rw [zpow_add, Equiv.Perm.mul_apply, O.cornerPerm_slitCover_zpow_apply,
    O.cornerPerm_slitCover_zpow_apply] at h
  exact (Prod.mk.inj h).2.symm

/-- Negation inversion law for `O.cornerIterHolonomy α β`: for every $z \in \mathbb{Z}$,
$h^{(-z)}(s) = (h^{(z)}(\sigma_c^{-z}(s)))^{-1}$. -/
@[simp, grind =]
lemma cornerIterHolonomy_neg (O : Origami Sq) (α β : Sq → Equiv.Perm K) (z : ℤ) (s : Sq) :
    O.cornerIterHolonomy α β (-z) s =
      (O.cornerIterHolonomy α β z ((O.cornerPerm ^ (-z)) s))⁻¹ := by
  have h := O.cornerIterHolonomy_add α β z (-z) s
  rw [add_neg_cancel, cornerIterHolonomy_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma cornerIterHolonomy_mul_of_pow_eq (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    {e : ℕ} {s : Sq} (hs : (O.cornerPerm ^ e) s = s) (q : ℤ) :
    O.cornerIterHolonomy α β (q * (e : ℤ)) s = (O.cornerIterHolonomy α β e s) ^ q := by
  have hnat : ∀ n : ℕ, O.cornerIterHolonomy α β ((n : ℤ) * (e : ℤ)) s =
      (O.cornerIterHolonomy α β e s) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpe : (O.cornerPerm ^ ((n : ℤ) * (e : ℤ))) s = s := by
        rw [mul_comm, zpow_mul, zpow_natCast]
        exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hs n
      have hsplit : ((n + 1 : ℕ) : ℤ) * (e : ℤ) = (e : ℤ) + (n : ℤ) * (e : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      rw [hsplit, O.cornerIterHolonomy_add, hpe, ih, pow_succ']
  cases q with
  | ofNat n => simpa using hnat n
  | negSucc m =>
    have hsplit : Int.negSucc m * (e : ℤ) = -(((m + 1 : ℕ) : ℤ) * (e : ℤ)) := by
      rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul]
    have hpe : (O.cornerPerm ^ (-(((m + 1 : ℕ) : ℤ) * (e : ℤ)))) s = s := by
      rw [← hsplit, mul_comm, zpow_mul, zpow_natCast]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hs (Int.negSucc m)
    rw [hsplit, O.cornerIterHolonomy_neg, hpe, hnat (m + 1), zpow_negSucc]

/-- Full vertex holonomy permutation
$H_{\alpha, \beta}(s) := h_{\alpha, \beta}^{(e(s))}(s) \in \mathrm{Sym}(K)$ at `s : Sq`, where
$e(s) = e_O([s]_O)$ is the corner period of `s` ($0$ if `s` has infinite corner orbit). -/
noncomputable def vertexHolonomy (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    Equiv.Perm K :=
  O.cornerIterHolonomy α β (O.vertexRamification (O.vertexMk s)) s

/-- Definitional formula for `O.vertexHolonomy α β s`. -/
lemma vertexHolonomy_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    O.vertexHolonomy α β s =
      O.cornerIterHolonomy α β (O.vertexRamification (O.vertexMk s)) s := rfl

/-- Evaluating `(O.slitCover α β).cornerPerm` at one full base period `e_O([s]_O)` fixes `s` and
acts on `K` by `O.vertexHolonomy α β s`. -/
theorem cornerPerm_slitCover_pow_ramification_apply (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (s : Sq) (k : K) :
    ((O.slitCover α β).cornerPerm ^ O.vertexRamification (O.vertexMk s)) (s, k) =
      (s, O.vertexHolonomy α β s k) := by
  rw [cornerPerm_slitCover_pow_apply, ← vertexHolonomy_def]
  refine Prod.ext ?_ rfl
  rw [vertexRamification_vertexMk]
  exact O.cornerPerm.pow_minimalPeriod s

/-- Iterating `(O.slitCover α β).cornerPerm` by `q * e_O([s]_O)` ($q \in \mathbb{Z}$) fixes `s`
and acts on `K` by `O.vertexHolonomy α β s ^ q`. -/
theorem cornerPerm_slitCover_zpow_mul_ramification_apply (O : Origami Sq)
    (α β : Sq → Equiv.Perm K) (q : ℤ) (s : Sq) (k : K) :
    ((O.slitCover α β).cornerPerm ^ (q * (O.vertexRamification (O.vertexMk s) : ℤ))) (s, k) =
      (s, (O.vertexHolonomy α β s ^ q) k) := by
  have hs : (O.cornerPerm ^ O.vertexRamification (O.vertexMk s)) s = s := by
    rw [vertexRamification_vertexMk]
    exact O.cornerPerm.pow_minimalPeriod s
  have hbz : (O.cornerPerm ^ (q * (O.vertexRamification (O.vertexMk s) : ℤ))) s = s := by
    rw [mul_comm, zpow_mul, zpow_natCast]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hs q
  rw [cornerPerm_slitCover_zpow_apply, hbz, O.cornerIterHolonomy_mul_of_pow_eq α β hs q,
    ← vertexHolonomy_def]

/-- Fiber monodromy subgroup $M_{s_0}(O(\alpha, \beta)) \le \mathrm{Sym}(K)$ consisting of all
sheet permutations induced on `{s₀} × K` by elements of `(O.slitCover α β).monodromySubgroup`. -/
def fiberMonodromySubgroup (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s₀ : Sq) :
    Subgroup (Equiv.Perm K) where
  carrier :=
    {γ : Equiv.Perm K |
      ∃ g ∈ (O.slitCover α β).monodromySubgroup, ∀ k : K, g (s₀, k) = (s₀, γ k)}
  mul_mem' {γ₁ γ₂} := by
    rintro ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    exact ⟨g₁ * g₂, Subgroup.mul_mem (O.slitCover α β).monodromySubgroup hg₁ hg₂, fun k ↦ by
      rw [Equiv.Perm.mul_apply, h₂, h₁, Equiv.Perm.mul_apply]⟩
  one_mem' := ⟨1, Subgroup.one_mem (O.slitCover α β).monodromySubgroup, fun k ↦ Prod.ext rfl rfl⟩
  inv_mem' {γ} := by
    rintro ⟨g, hg, h⟩
    refine ⟨g⁻¹, Subgroup.inv_mem (O.slitCover α β).monodromySubgroup hg, fun k ↦ ?_⟩
    apply g.injective
    simp [h]

/-- Definitional carrier formula for `O.fiberMonodromySubgroup α β s₀`. -/
lemma fiberMonodromySubgroup_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s₀ : Sq) :
    (O.fiberMonodromySubgroup α β s₀ : Set (Equiv.Perm K)) =
      {γ : Equiv.Perm K |
        ∃ g ∈ (O.slitCover α β).monodromySubgroup, ∀ k : K, g (s₀, k) = (s₀, γ k)} := rfl

/-- Membership criterion in `O.fiberMonodromySubgroup α β s₀`. -/
@[simp, grind =]
lemma mem_fiberMonodromySubgroup_iff (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (s₀ : Sq) (γ : Equiv.Perm K) :
    γ ∈ O.fiberMonodromySubgroup α β s₀ ↔
      ∃ g ∈ (O.slitCover α β).monodromySubgroup, ∀ k : K, g (s₀, k) = (s₀, γ k) := Iff.rfl

/-- Full vertex holonomy `O.vertexHolonomy α β s₀` belongs to `O.fiberMonodromySubgroup α β s₀`. -/
theorem vertexHolonomy_mem_fiberMonodromySubgroup (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (s₀ : Sq) :
    O.vertexHolonomy α β s₀ ∈ O.fiberMonodromySubgroup α β s₀ :=
  ⟨(O.slitCover α β).cornerPerm ^ O.vertexRamification (O.vertexMk s₀),
    Subgroup.pow_mem (O.slitCover α β).monodromySubgroup
      (O.slitCover α β).cornerPerm_mem_monodromySubgroup _,
    O.cornerPerm_slitCover_pow_ramification_apply α β s₀⟩

end CornerAndVertexHolonomy

section RamificationFiberAndConnectedness

variable {Sq K : Type*}

/-- Minimal period product formula for `(O.slitCover α β).cornerPerm`: for arbitrary `Sq` and `K`,
the minimal period of `(s, k)` equals
`Function.minimalPeriod O.cornerPerm s * Function.minimalPeriod (O.vertexHolonomy α β s) k`. -/
@[simp, grind =]
theorem minimalPeriod_cornerPerm_slitCover (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (s : Sq) (k : K) :
    Function.minimalPeriod (O.slitCover α β).cornerPerm (s, k) =
      Function.minimalPeriod O.cornerPerm s *
        Function.minimalPeriod (O.vertexHolonomy α β s) k := by
  set e := Function.minimalPeriod O.cornerPerm s
  set d := Function.minimalPeriod (O.vertexHolonomy α β s) k
  have hs : (O.cornerPerm ^ e) s = s := O.cornerPerm.pow_minimalPeriod s
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast, (O.slitCover α β).cornerPerm.minimalPeriod_dvd_iff_zpow_eq,
      Nat.cast_mul, mul_comm (e : ℤ) (d : ℤ),
      show (e : ℤ) = (O.vertexRamification (O.vertexMk s) : ℤ) by
        rw [vertexRamification_vertexMk],
      O.cornerPerm_slitCover_zpow_mul_ramification_apply α β d s k, zpow_natCast,
      (O.vertexHolonomy α β s).pow_minimalPeriod k]
  · set P := Function.minimalPeriod (O.slitCover α β).cornerPerm (s, k)
    have hP : ((O.slitCover α β).cornerPerm ^ P) (s, k) = (s, k) :=
      (O.slitCover α β).cornerPerm.pow_minimalPeriod (s, k)
    rw [cornerPerm_slitCover_pow_apply] at hP
    have heP : (e : ℤ) ∣ (P : ℤ) := by
      rw [O.cornerPerm.minimalPeriod_dvd_iff_zpow_eq, zpow_natCast]
      exact (Prod.mk.inj hP).1
    rcases Int.natCast_dvd_natCast.mp heP with ⟨q, hq⟩
    have hkP : O.cornerIterHolonomy α β ((q : ℤ) * (e : ℤ)) s k = k := by
      rw [← Nat.cast_mul, mul_comm q e, ← hq]
      exact (Prod.mk.inj hP).2
    rw [O.cornerIterHolonomy_mul_of_pow_eq α β hs q, zpow_natCast] at hkP
    have heq_vh : O.cornerIterHolonomy α β e s = O.vertexHolonomy α β s := by
      rw [vertexHolonomy_def, vertexRamification_vertexMk]
    rw [heq_vh] at hkP
    have hdq : (d : ℤ) ∣ (q : ℤ) := by
      rw [(O.vertexHolonomy α β s).minimalPeriod_dvd_iff_zpow_eq, zpow_natCast]
      exact hkP
    rw [hq]
    exact Nat.mul_dvd_mul_left e (Int.natCast_dvd_natCast.mp hdq)

/-- Upstairs vertex ramification product formula on `O.slitCover α β` (valid for arbitrary `Sq` and
`K`): `e_{O(α, β)}([(s, k)]) = e_O([s]_O) * Function.minimalPeriod (O.vertexHolonomy α β s) k`. -/
@[grind =]
theorem vertexRamification_slitCover_vertexMk (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (s : Sq) (k : K) :
    (O.slitCover α β).vertexRamification ((O.slitCover α β).vertexMk (s, k)) =
      O.vertexRamification (O.vertexMk s) * Function.minimalPeriod (O.vertexHolonomy α β s) k := by
  rw [vertexRamification_vertexMk, vertexRamification_vertexMk, minimalPeriod_cornerPerm_slitCover]

/-- When `0 < O.vertexRamification (O.vertexMk s)`, the relative vertex branching index of
`[(s, k)]` along `isCovering_slitProj` equals `Function.minimalPeriod (O.vertexHolonomy α β s) k`.
-/
theorem vertexBranchingIndex_slitProj_vertexMk_of_pos (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    {s : Sq} (hs : 0 < O.vertexRamification (O.vertexMk s)) (k : K) :
    (isCovering_slitProj O α β).vertexBranchingIndex ((O.slitCover α β).vertexMk (s, k)) =
      Function.minimalPeriod (O.vertexHolonomy α β s) k := by
  rw [IsCovering.vertexBranchingIndex_def, (isCovering_slitProj O α β).vertexMap_vertexMk,
    slitProj_apply, vertexRamification_slitCover_vertexMk, Nat.mul_div_right _ hs]

/-- On a finite base square set `Sq`, the relative vertex branching index of `[(s, k)]` along
`isCovering_slitProj` equals `Function.minimalPeriod (O.vertexHolonomy α β s) k`. -/
@[grind =]
theorem vertexBranchingIndex_slitProj_vertexMk [Finite Sq] (O : Origami Sq)
    (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    (isCovering_slitProj O α β).vertexBranchingIndex ((O.slitCover α β).vertexMk (s, k)) =
      Function.minimalPeriod (O.vertexHolonomy α β s) k :=
  O.vertexBranchingIndex_slitProj_vertexMk_of_pos α β (O.vertexRamification_pos (O.vertexMk s)) k

/-- Forward orbit map `(O.vertexHolonomy α β s).OrbitQuotient → (p₁)_*⁻¹([s]_O)` sending `[k]` to
`⟨[(s, k)], rfl⟩`. -/
noncomputable def slitVertexFiberMap (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq)
    (ω : (O.vertexHolonomy α β s).OrbitQuotient) :
    {u : (O.slitCover α β).Vertices // (isCovering_slitProj O α β).vertexMap u = O.vertexMk s} :=
  Quotient.liftOn ω (fun k ↦ ⟨(O.slitCover α β).vertexMk (s, k), rfl⟩) fun k₁ k₂ h ↦ Subtype.ext <|
    by
      rcases h with ⟨q, rfl⟩
      exact ((O.slitCover α β).vertexMk_eq_iff (s, k₁) (s, (O.vertexHolonomy α β s ^ q) k₁)).mpr
        ⟨q * (O.vertexRamification (O.vertexMk s) : ℤ),
          O.cornerPerm_slitCover_zpow_mul_ramification_apply α β q s k₁⟩

/-- Evaluation of `O.slitVertexFiberMap α β s` on an orbit class `[k]`. -/
lemma slitVertexFiberMap_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) (k : K) :
    O.slitVertexFiberMap α β s ((O.vertexHolonomy α β s).mkOrbitQuotient k) =
      ⟨(O.slitCover α β).vertexMk (s, k), rfl⟩ := rfl

/-- Bijectivity of `O.slitVertexFiberMap α β s` onto the vertex fiber over `O.vertexMk s`. -/
lemma bijective_slitVertexFiberMap (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    Function.Bijective (O.slitVertexFiberMap α β s) := by
  refine ⟨fun ω₁ ω₂ h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨k₁, rfl⟩ := (O.vertexHolonomy α β s).mkOrbitQuotient_surjective ω₁
    obtain ⟨k₂, rfl⟩ := (O.vertexHolonomy α β s).mkOrbitQuotient_surjective ω₂
    have hv : (O.slitCover α β).vertexMk (s, k₁) = (O.slitCover α β).vertexMk (s, k₂) :=
      congrArg Subtype.val h
    rcases ((O.slitCover α β).vertexMk_eq_iff (s, k₁) (s, k₂)).mp hv with ⟨z, hz⟩
    rw [cornerPerm_slitCover_zpow_apply] at hz
    have hbs : (O.cornerPerm ^ z) s = s := (Prod.mk.inj hz).1
    have hdvd : (O.vertexRamification (O.vertexMk s) : ℤ) ∣ z := by
      rw [vertexRamification_vertexMk, O.cornerPerm.minimalPeriod_dvd_iff_zpow_eq]
      exact hbs
    rcases hdvd with ⟨q, hq⟩
    have hz' := O.cornerPerm_slitCover_zpow_mul_ramification_apply α β q s k₁
    rw [mul_comm, ← hq, cornerPerm_slitCover_zpow_apply] at hz'
    have hk : (O.vertexHolonomy α β s ^ q) k₁ = k₂ :=
      (Prod.mk.inj hz').2.symm.trans (Prod.mk.inj hz).2
    exact ((O.vertexHolonomy α β s).mkOrbitQuotient_eq_iff k₁ k₂).mpr ⟨q, hk⟩
  · obtain ⟨⟨t, k⟩, rfl⟩ := (O.slitCover α β).vertexMk_surjective u
    rw [(isCovering_slitProj O α β).vertexMap_vertexMk, slitProj_apply, vertexMk_eq_iff] at hu
    rcases hu with ⟨z, hz⟩
    refine ⟨(O.vertexHolonomy α β s).mkOrbitQuotient
      (O.cornerIterHolonomy α β z t k), Subtype.ext ?_⟩
    rw [slitVertexFiberMap_def, vertexMk_eq_iff]
    refine ⟨-z, ?_⟩
    have hst : (O.cornerPerm ^ (-z)) s = t := by
      apply (O.cornerPerm ^ z).injective
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply, hz]
    rw [cornerPerm_slitCover_zpow_apply, O.cornerIterHolonomy_neg α β z s, hst,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Explicit unconditional bijection between the orbit quotient
`(O.vertexHolonomy α β s).OrbitQuotient` and the vertex fiber `(p₁)_*⁻¹([s]_O)` in
`(O.slitCover α β).Vertices`. -/
noncomputable def slitVertexFiberEquiv (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    (O.vertexHolonomy α β s).OrbitQuotient ≃
      {u : (O.slitCover α β).Vertices // (isCovering_slitProj O α β).vertexMap u = O.vertexMk s} :=
  Equiv.ofBijective (O.slitVertexFiberMap α β s) (O.bijective_slitVertexFiberMap α β s)

/-- Definitional formula for `O.slitVertexFiberEquiv α β s`. -/
lemma slitVertexFiberEquiv_def (O : Origami Sq) (α β : Sq → Equiv.Perm K) (s : Sq) :
    O.slitVertexFiberEquiv α β s =
      Equiv.ofBijective (O.slitVertexFiberMap α β s) (O.bijective_slitVertexFiberMap α β s) := rfl

/-- Evaluation of `O.slitVertexFiberEquiv α β s` on an orbit class `[k]`. -/
@[simp, grind =]
lemma slitVertexFiberEquiv_mkOrbitQuotient (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (s : Sq) (k : K) :
    O.slitVertexFiberEquiv α β s ((O.vertexHolonomy α β s).mkOrbitQuotient k) =
      ⟨(O.slitCover α β).vertexMk (s, k), rfl⟩ := rfl

/-- Evaluation of `(O.slitVertexFiberEquiv α β s).symm` on a fiber element `⟨[(s, k)], rfl⟩`. -/
@[simp, grind =]
lemma slitVertexFiberEquiv_symm_vertexMk (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    (s : Sq) (k : K) :
    (O.slitVertexFiberEquiv α β s).symm ⟨(O.slitCover α β).vertexMk (s, k), rfl⟩ =
      (O.vertexHolonomy α β s).mkOrbitQuotient k :=
  ((O.slitVertexFiberEquiv α β s).symm_apply_eq).mpr rfl

private lemma exists_wreath_decomp_of_mem_monodromySubgroup
    (O : Origami Sq) (α β : Sq → Equiv.Perm K)
    {g : Equiv.Perm (Sq × K)} (hg : g ∈ (O.slitCover α β).monodromySubgroup) :
    ∃ h ∈ O.monodromySubgroup, ∃ τ : Sq → Equiv.Perm K,
      ∀ (s : Sq) (k : K), g (s, k) = (h s, τ s k) := by
  rw [monodromySubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | rfl
    · exact ⟨O.σa, O.σa_mem_monodromySubgroup, α, fun s k ↦ rfl⟩
    · exact ⟨O.σb, O.σb_mem_monodromySubgroup, β, fun s k ↦ rfl⟩
  | one => exact ⟨1, Subgroup.one_mem O.monodromySubgroup, Function.const Sq 1, fun s k ↦ rfl⟩
  | mul u v hu hv ihu ihv =>
    rcases ihu with ⟨hu', hmu, τu, hequ⟩
    rcases ihv with ⟨hv', hmv, τv, heqv⟩
    refine ⟨hu' * hv', Subgroup.mul_mem O.monodromySubgroup hmu hmv,
      fun s ↦ τu (hv' s) * τv s, fun s k ↦ ?_⟩
    rw [Equiv.Perm.mul_apply, heqv, hequ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  | inv u hu ihu =>
    rcases ihu with ⟨hu', hmu, τu, hequ⟩
    refine ⟨hu'⁻¹, Subgroup.inv_mem O.monodromySubgroup hmu,
      fun s ↦ (τu (hu'⁻¹ s))⁻¹, fun s k ↦ ?_⟩
    apply u.injective
    rw [Equiv.Perm.inv_def, u.apply_symm_apply, hequ]
    simp

/-- Over a connected base origami `O` with nonempty sheet set `K`, `(O.slitCover α β).IsConnected`
holds if and only if `O.fiberMonodromySubgroup α β s₀` acts pretransitively on `K`. -/
theorem isConnected_slitCover_iff [Nonempty K] {O : Origami Sq}
    (α β : Sq → Equiv.Perm K) (hO : O.IsConnected) (s₀ : Sq) :
    (O.slitCover α β).IsConnected ↔
      MulAction.IsPretransitive (O.fiberMonodromySubgroup α β s₀) K := by
  constructor
  · intro hconn
    refine ⟨fun k₁ k₂ ↦ ?_⟩
    obtain ⟨g, hg, hgk⟩ := hconn.exists_monodromy_apply (s₀, k₁) (s₀, k₂)
    obtain ⟨h, hh, τ, hdecomp⟩ := exists_wreath_decomp_of_mem_monodromySubgroup O α β hg
    have heq : (h s₀, τ s₀ k₁) = (s₀, k₂) := (hdecomp s₀ k₁).symm.trans hgk
    have hs₀ : h s₀ = s₀ := (Prod.mk.inj heq).1
    exact ⟨⟨τ s₀, g, hg, fun k ↦ (hdecomp s₀ k).trans (Prod.ext hs₀ rfl)⟩, (Prod.mk.inj heq).2⟩
  · intro htrans
    obtain ⟨k₀⟩ := ‹Nonempty K›
    rw [isConnected_iff]
    refine ⟨⟨(s₀, k₀)⟩, ⟨fun ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ ↦ ?_⟩⟩
    set hp := isCovering_slitProj O α β
    set g₁ := hp.fiberTransportPerm hO s₁ s₀
    set g₂ := hp.fiberTransportPerm hO s₂ s₀
    have hg₁ := hp.fiberTransportPerm_mem_monodromySubgroup hO s₁ s₀
    have hg₂ := hp.fiberTransportPerm_mem_monodromySubgroup hO s₂ s₀
    have hp₁ : (g₁ (s₁, k₁)).1 = s₀ := (hp.map_fiberTransportPerm_iff hO s₁ s₀ (s₁, k₁)).mp rfl
    have hp₂ : (g₂ (s₂, k₂)).1 = s₀ := (hp.map_fiberTransportPerm_iff hO s₂ s₀ (s₂, k₂)).mp rfl
    obtain ⟨⟨γ, hγ⟩, hk⟩ := htrans.exists_smul_eq (g₁ (s₁, k₁)).2 (g₂ (s₂, k₂)).2
    rcases hγ with ⟨g₀, hg₀, hgk⟩
    have hk' : γ (g₁ (s₁, k₁)).2 = (g₂ (s₂, k₂)).2 := hk
    refine ⟨⟨g₂⁻¹ * g₀ * g₁,
      Subgroup.mul_mem (O.slitCover α β).monodromySubgroup
        (Subgroup.mul_mem (O.slitCover α β).monodromySubgroup
          (Subgroup.inv_mem (O.slitCover α β).monodromySubgroup hg₂) hg₀) hg₁⟩, ?_⟩
    change g₂⁻¹ (g₀ (g₁ (s₁, k₁))) = (s₂, k₂)
    have heq₁ : g₁ (s₁, k₁) = (s₀, (g₁ (s₁, k₁)).2) := Prod.ext hp₁ rfl
    have heq₂ : g₂ (s₂, k₂) = (s₀, (g₂ (s₂, k₂)).2) := Prod.ext hp₂ rfl
    rw [heq₁, hgk, hk', ← heq₂, Equiv.Perm.inv_def, g₂.symm_apply_apply]

/-- Sufficient criterion for connectedness of `O.slitCover α β`: if `O` is connected, `K` is
nonempty, and `Subgroup.zpowers (O.vertexHolonomy α β s₀)` acts pretransitively on `K`, then
`(O.slitCover α β).IsConnected`. -/
theorem isConnected_slitCover_of_isPretransitive_vertexHolonomy [Nonempty K] {O : Origami Sq}
    {α β : Sq → Equiv.Perm K} (hO : O.IsConnected) (s₀ : Sq)
    (htrans : MulAction.IsPretransitive (Subgroup.zpowers (O.vertexHolonomy α β s₀)) K) :
    (O.slitCover α β).IsConnected := by
  rw [O.isConnected_slitCover_iff α β hO s₀]
  refine ⟨fun k₁ k₂ ↦ ?_⟩
  obtain ⟨⟨γ, hγ⟩, hk⟩ := htrans.exists_smul_eq k₁ k₂
  exact ⟨⟨γ, Subgroup.zpowers_le.mpr (O.vertexHolonomy_mem_fiberMonodromySubgroup α β s₀) hγ⟩, hk⟩

/-- Cycle-form corollary of `isConnected_slitCover_of_isPretransitive_vertexHolonomy`: if `O` is
connected, `K` is nonempty, and all pairs in `K` lie in the same cycle of
`O.vertexHolonomy α β s₀`, then `(O.slitCover α β).IsConnected`. -/
theorem isConnected_slitCover_of_forall_sameCycle_vertexHolonomy [Nonempty K] {O : Origami Sq}
    {α β : Sq → Equiv.Perm K} (hO : O.IsConnected) (s₀ : Sq)
    (hcyc : ∀ k₁ k₂ : K, (O.vertexHolonomy α β s₀).SameCycle k₁ k₂) :
    (O.slitCover α β).IsConnected := by
  refine isConnected_slitCover_of_isPretransitive_vertexHolonomy hO s₀ ⟨fun k₁ k₂ ↦ ?_⟩
  rcases hcyc k₁ k₂ with ⟨q, hq⟩
  exact ⟨⟨O.vertexHolonomy α β s₀ ^ q, q, rfl⟩, hq⟩

end RamificationFiberAndConnectedness

section TorusTwoSlitWitness

/-- Explicit vertex holonomy formula on `Origami.torus m` at `(i, j)`. -/
@[simp, grind =]
theorem vertexHolonomy_torus {K : Type*} (m : ℕ) (α β : ZMod m × ZMod m → Equiv.Perm K)
    (i j : ZMod m) :
    (torus m).vertexHolonomy α β (i, j) =
      (α (i, j))⁻¹ * (β (i, j + 1))⁻¹ * α (i + 1, j) * β (i, j) := by
  rw [vertexHolonomy_def, vertexRamification_torus, Nat.cast_one, cornerIterHolonomy_one,
    cornerStepHolonomy_def, cornerPerm_torus, Equiv.Perm.one_apply, torus_σa_apply, torus_σb_apply]

/-- Degree-$2$ slit cover $T_2(\alpha, \beta)$ of `Origami.torus 2` on `(ZMod 2 × ZMod 2) × Fin 2`
with horizontal cocycle swapping sheets at `(0, 0)` (and `1` elsewhere) and trivial vertical
cocycle. -/
def torusTwoSlitOrigami : Origami ((ZMod 2 × ZMod 2) × Fin 2) :=
  (torus 2).slitCover
    (fun p ↦ if p = (0, 0) then Equiv.swap 0 1 else 1)
    (Function.const (ZMod 2 × ZMod 2) 1)

/-- Definitional formula for `Origami.torusTwoSlitOrigami`. -/
lemma torusTwoSlitOrigami_def :
    torusTwoSlitOrigami =
      (torus 2).slitCover
        (fun p ↦ if p = (0, 0) then Equiv.swap 0 1 else 1)
        (Function.const (ZMod 2 × ZMod 2) 1) := rfl

private lemma vertexHolonomy_torusTwoSlit_eq (p : ZMod 2 × ZMod 2) :
    (torus 2).vertexHolonomy (fun q ↦ if q = (0, 0) then Equiv.swap (0 : Fin 2) 1 else 1)
      (Function.const (ZMod 2 × ZMod 2) 1) p =
      if p.2 = 0 then Equiv.swap 0 1 else 1 := by
  rcases p with ⟨i, j⟩
  rw [vertexHolonomy_torus]
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private lemma natCard_orbitQuotient_swap_fin_two :
    Nat.card (Equiv.swap (0 : Fin 2) 1).OrbitQuotient = 1 := by
  have huniq : Unique (Equiv.swap (0 : Fin 2) 1).OrbitQuotient :=
    { default := (Equiv.swap (0 : Fin 2) 1).mkOrbitQuotient 0
      uniq := fun ω ↦ by
        obtain ⟨k, rfl⟩ := (Equiv.swap (0 : Fin 2) 1).mkOrbitQuotient_surjective ω
        rw [Equiv.Perm.mkOrbitQuotient_eq_iff]
        fin_cases k
        · exact ⟨0, rfl⟩
        · exact ⟨1, by decide⟩ }
  exact Nat.card_unique

private lemma natCard_orbitQuotient_one_fin_two :
    Nat.card (1 : Equiv.Perm (Fin 2)).OrbitQuotient = 2 := by
  have heq : (1 : Equiv.Perm (Fin 2)).OrbitQuotient ≃ Fin 2 :=
    { toFun := fun ω ↦ Quotient.liftOn ω id fun k₁ k₂ h ↦ by
        rcases h with ⟨q, rfl⟩; simp
      invFun := (1 : Equiv.Perm (Fin 2)).mkOrbitQuotient
      left_inv := fun ω ↦ by
        obtain ⟨k, rfl⟩ := (1 : Equiv.Perm (Fin 2)).mkOrbitQuotient_surjective ω; rfl
      right_inv := fun k ↦ rfl }
  simpa using Nat.card_congr heq

/-- `Origami.torusTwoSlitOrigami` is connected. -/
theorem isConnected_torusTwoSlitOrigami : torusTwoSlitOrigami.IsConnected := by
  rw [torusTwoSlitOrigami_def]
  refine isConnected_slitCover_of_forall_sameCycle_vertexHolonomy (isConnected_torus 2) (0, 0) ?_
  rw [vertexHolonomy_torusTwoSlit_eq]
  intro k₁ k₂
  fin_cases k₁ <;> fin_cases k₂
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, rfl⟩

/-- `Origami.torusTwoSlitOrigami` has $6$ vertices (`2` ramified of order `2` and `4` unramified).
-/
@[simp, grind =]
theorem card_vertices_torusTwoSlitOrigami :
    Fintype.card torusTwoSlitOrigami.Vertices = 6 := by
  classical
  set α₁ : ZMod 2 × ZMod 2 → Equiv.Perm (Fin 2) :=
    fun p ↦ if p = (0, 0) then Equiv.swap 0 1 else 1
  set β₁ : ZMod 2 × ZMod 2 → Equiv.Perm (Fin 2) := Function.const (ZMod 2 × ZMod 2) 1
  let hp := isCovering_slitProj (torus 2) α₁ β₁
  have hpart : torusTwoSlitOrigami.Vertices ≃
      (p : ZMod 2 × ZMod 2) × {u : ((torus 2).slitCover α₁ β₁).Vertices //
        hp.vertexMap u = (torus 2).vertexMk p} := by
    calc torusTwoSlitOrigami.Vertices
        ≃ (v : (torus 2).Vertices) × {u : ((torus 2).slitCover α₁ β₁).Vertices //
            hp.vertexMap u = v} := (Equiv.sigmaFiberEquiv hp.vertexMap).symm
      _ ≃ (p : ZMod 2 × ZMod 2) × {u : ((torus 2).slitCover α₁ β₁).Vertices //
            hp.vertexMap u = (torus 2).vertexMk p} :=
          Equiv.sigmaCongrLeft' (torusVerticesEquivProd 2)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr hpart, Nat.card_sigma]
  have hfib : ∀ p : ZMod 2 × ZMod 2,
      Nat.card {u : ((torus 2).slitCover α₁ β₁).Vertices //
        hp.vertexMap u = (torus 2).vertexMk p} = if p.2 = 0 then 1 else 2 := fun p ↦ by
    rw [← Nat.card_congr ((torus 2).slitVertexFiberEquiv α₁ β₁ p),
      vertexHolonomy_torusTwoSlit_eq]
    split_ifs
    · exact natCard_orbitQuotient_swap_fin_two
    · exact natCard_orbitQuotient_one_fin_two
  simp_rw [hfib]
  decide

/-- `Origami.torusTwoSlitOrigami` has topological genus $2$. -/
@[simp, grind =]
theorem genus_torusTwoSlitOrigami : torusTwoSlitOrigami.genus = 2 := by
  rw [genus_of_nonempty, card_vertices_torusTwoSlitOrigami, Fintype.card_prod,
    Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- Disconnected witness: the trivial-cocycle degree-$2$ cover of `Origami.torus 2` on
`(ZMod 2 × ZMod 2) × Fin 2` is not connected. -/
theorem not_isConnected_torusTwoTrivialSlit :
    ¬ ((torus 2).slitCover (Function.const (ZMod 2 × ZMod 2) (1 : Equiv.Perm (Fin 2)))
        (Function.const (ZMod 2 × ZMod 2) 1)).IsConnected := by
  set α₀ := Function.const (ZMod 2 × ZMod 2) (1 : Equiv.Perm (Fin 2))
  rw [(torus 2).isConnected_slitCover_iff α₀ α₀ (isConnected_torus 2) (0, 0)]
  intro htrans
  obtain ⟨⟨γ, g, hg, hgk⟩, h01⟩ := htrans.exists_smul_eq (0 : Fin 2) 1
  have hpres : ∀ u ∈ ((torus 2).slitCover α₀ α₀).monodromySubgroup,
      ∀ q : (ZMod 2 × ZMod 2) × Fin 2, (u q).2 = q.2 := by
    intro u hu
    rw [monodromySubgroup_def] at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      rintro ⟨p, k⟩
      rcases hx with rfl | rfl <;> rfl
    | one => intro q; rfl
    | mul x y hx hy ihx ihy =>
      intro q
      exact (ihx (y q)).trans (ihy q)
    | inv x hx ihx =>
      intro q
      have h := ihx (x⁻¹ q)
      rw [Equiv.Perm.inv_def, x.apply_symm_apply] at h
      exact h.symm
  have hk0 : γ 0 = 0 := by
    have h := congrArg Prod.snd (hgk 0)
    exact h.symm.trans (hpres g hg ((0, 0), 0))
  have h1 : γ 0 = 1 := h01
  exact absurd (hk0.symm.trans h1) (by decide)

end TorusTwoSlitWitness

end Origami

end Dynamics
