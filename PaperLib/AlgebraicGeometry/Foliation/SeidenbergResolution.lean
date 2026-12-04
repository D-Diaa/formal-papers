module

public import PaperLib.AlgebraicGeometry.Foliation.SingularityIndex
public import Mathlib.Algebra.Algebra.Rat

/-!
# Seidenberg Resolution of Surface Foliation Singularities

At a singular point of an algebraic surface foliation over a field of characteristic zero whose
linearization has a nonzero eigenvalue pair $p = (\lambda_1, \lambda_2) \ne (0, 0)$ (excluding
nilpotent or zero linear parts), failure of reducedness (neither nondegenerate nor a saddle-node)
forces $p$ to have a positive rational ratio and hence to take the coprime positive-integer form
$p = (a \mu, b \mu)$ with $a, b \ge 1$, $\gcd(a, b) = 1$, and $\mu \in k^\times$. Each affine
point blowup performs a Euclidean subtraction step on the positive integer weights $(a, b)$ while
producing a reduced singularity on the complementary branch. This module formalizes single-branch
Seidenberg orbits, global multiset blowup transitions, Euclidean resonance reduction, and
finite-step resolution to reduced singularities both along chosen orbits and across arbitrary
finite multisets of nonzero eigenvalue pairs avoiding $(0, 0)$.

## Main declarations

- `AlgebraicGeometry.BlowupBranch`, `AlgebraicGeometry.BlowupBranch.compl`,
  `AlgebraicGeometry.blowupEigenpairBranch`, `AlgebraicGeometry.blowupEigenpairBranch_def`:
  two-valued point-blowup branch selector, complementary branch involution, and branch-indexed
  eigenvalue transformation.
- `AlgebraicGeometry.seidenbergOrbit`: single-branch Seidenberg blowup orbit stabilizing once a
  reduced eigenvalue pair is reached.
- `AlgebraicGeometry.SeidenbergMultisetStep`, `AlgebraicGeometry.seidenbergMultisetStep_def`:
  one-step multiset blowup relation replacing a non-reduced pair $p$ by both infinitely near
  branches $p^{(1)}$ and $p^{(2)}$.
- `AlgebraicGeometry.exists_coprime_pos_mul_of_not_isReducedEigenpair`: coprime positive-integer
  resonance factorization $p = (a \mu, b \mu)$ of non-reduced nonzero pairs over fields of
  characteristic zero.
- `AlgebraicGeometry.isNondegenerateEigenpair_blowupEigenpair₂_of_lt`,
  `AlgebraicGeometry.blowupEigenpair₁_natCast_mul_of_lt`,
  `AlgebraicGeometry.isNondegenerateEigenpair_blowupEigenpair₁_of_lt`,
  `AlgebraicGeometry.blowupEigenpair₂_natCast_mul_of_lt`,
  `AlgebraicGeometry.isSaddleNodeEigenpair_blowupEigenpair₁_self`,
  `AlgebraicGeometry.isSaddleNodeEigenpair_blowupEigenpair₂_self`: the three Euclidean subtraction
  and equal-weight saddle-node cases of a point blowup.
- `AlgebraicGeometry.exists_seidenbergOrbit_eventually_isReducedEigenpair`: finite-step
  stabilization of a single-branch Seidenberg orbit with reduced complementary branches.
- `AlgebraicGeometry.exists_reflTransGen_seidenbergMultisetStep_isReducedEigenpair`: finite-step
  global multiset Seidenberg resolution for every finite multiset avoiding $(0, 0)$, illustrated on
  the two-step resolution of $\{(2, 1)\}$ over $\mathbb{Q}$.
-/

public section

namespace AlgebraicGeometry

/-! ### Blowup Branch Selector, Single-Branch Orbits, and Multiset Blowup Steps -/

section BranchSelector

/-- Two-valued selector for the first and second affine charts of a surface point blowup. -/
inductive BlowupBranch
  /-- The first affine blowup chart $(X_0, X_1) = (u_0, u_0 u_1)$. -/
  | first
  /-- The second affine blowup chart $(X_0, X_1) = (v_0 v_1, v_1)$. -/
  | second
  deriving DecidableEq, Repr

/-- `BlowupBranch` is a two-element finite type. -/
instance instFintypeBlowupBranch : Fintype BlowupBranch where
  elems := {.first, .second}
  complete b := by cases b <;> simp

/-- Complementary affine point-blowup branch $\bar{b}$ swapping `first` and `second`. -/
def BlowupBranch.compl : BlowupBranch → BlowupBranch
  | .first => .second
  | .second => .first

/-- Definitional unfolding of `AlgebraicGeometry.BlowupBranch.compl`. -/
theorem BlowupBranch.compl_def (b : BlowupBranch) :
    b.compl = match b with | .first => .second | .second => .first := by
  rfl

/-- The complementary branch of `BlowupBranch.first` is `BlowupBranch.second`. -/
@[simp, grind =]
theorem BlowupBranch.compl_first : BlowupBranch.first.compl = .second := by
  rfl

/-- The complementary branch of `BlowupBranch.second` is `BlowupBranch.first`. -/
@[simp, grind =]
theorem BlowupBranch.compl_second : BlowupBranch.second.compl = .first := by
  rfl

/-- Taking the complementary blowup branch twice is the identity. -/
@[simp, grind =]
theorem BlowupBranch.compl_compl (b : BlowupBranch) : b.compl.compl = b := by
  cases b <;> rfl

variable {k : Type*} [CommRing k]

/-- Branch-indexed point-blowup eigenvalue transformation $p^{(b)}$, equal to $p^{(1)}$ on `first`
and $p^{(2)}$ on `second`. -/
def blowupEigenpairBranch (b : BlowupBranch) (p : k × k) : k × k :=
  match b with
  | .first => blowupEigenpair₁ p
  | .second => blowupEigenpair₂ p

/-- Definitional unfolding of `AlgebraicGeometry.blowupEigenpairBranch`. -/
theorem blowupEigenpairBranch_def (b : BlowupBranch) (p : k × k) :
    blowupEigenpairBranch b p =
      match b with
      | .first => blowupEigenpair₁ p
      | .second => blowupEigenpair₂ p := by
  rfl

/-- Selecting the first blowup branch yields `AlgebraicGeometry.blowupEigenpair₁`. -/
@[simp, grind =]
theorem blowupEigenpairBranch_first (p : k × k) :
    blowupEigenpairBranch .first p = blowupEigenpair₁ p := by
  rfl

/-- Selecting the second blowup branch yields `AlgebraicGeometry.blowupEigenpair₂`. -/
@[simp, grind =]
theorem blowupEigenpairBranch_second (p : k × k) :
    blowupEigenpairBranch .second p = blowupEigenpair₂ p := by
  rfl

end BranchSelector

section OrbitAndMultiset

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- Single-branch Seidenberg blowup orbit $(p_n)_{n \in \mathbb{N}}$ starting at $p_0 = p$ along a
branch sequence $b : \mathbb{N} \to \{1, 2\}$, stabilizing once $p_n$ is reduced and otherwise
stepping to $p_n^{(b_n)}$. -/
noncomputable def seidenbergOrbit (p : k × k) (b : ℕ → BlowupBranch) : ℕ → k × k
  | 0 => p
  | n + 1 => by
      classical
      exact if IsReducedEigenpair (seidenbergOrbit p b n) then
        seidenbergOrbit p b n
      else
        blowupEigenpairBranch (b n) (seidenbergOrbit p b n)

/-- The Seidenberg blowup orbit starts at $p_0 = p$. -/
@[simp, grind =]
theorem seidenbergOrbit_zero (p : k × k) (b : ℕ → BlowupBranch) :
    seidenbergOrbit p b 0 = p := by
  rfl

/-- Explicit step equation for `seidenbergOrbit p b (n + 1)`. -/
theorem seidenbergOrbit_succ (p : k × k) (b : ℕ → BlowupBranch) (n : ℕ)
    [Decidable (IsReducedEigenpair (seidenbergOrbit p b n))] :
    seidenbergOrbit p b (n + 1) =
      if IsReducedEigenpair (seidenbergOrbit p b n) then
        seidenbergOrbit p b n
      else
        blowupEigenpairBranch (b n) (seidenbergOrbit p b n) := by
  rw [seidenbergOrbit]
  congr

/-- If $p_n$ is reduced, the Seidenberg orbit stabilizes at step $n + 1$: $p_{n+1} = p_n$. -/
theorem seidenbergOrbit_succ_of_isReducedEigenpair {p : k × k} {b : ℕ → BlowupBranch} {n : ℕ}
    (h : IsReducedEigenpair (seidenbergOrbit p b n)) :
    seidenbergOrbit p b (n + 1) = seidenbergOrbit p b n := by
  classical
  rw [seidenbergOrbit, ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]

/-- If $p_n$ is not reduced, the Seidenberg orbit advances along branch $b_n$:
$p_{n+1} = p_n^{(b_n)}$. -/
theorem seidenbergOrbit_succ_of_not_isReducedEigenpair {p : k × k} {b : ℕ → BlowupBranch} {n : ℕ}
    (h : ¬ IsReducedEigenpair (seidenbergOrbit p b n)) :
    seidenbergOrbit p b (n + 1) = blowupEigenpairBranch (b n) (seidenbergOrbit p b n) := by
  classical
  rw [seidenbergOrbit, ite_eq_right_iff.mpr fun hred ↦ (h hred).elim]

/-- If $p_N$ is reduced, then $p_m = p_N$ for every $m \ge N$. -/
theorem seidenbergOrbit_eq_of_isReducedEigenpair {p : k × k} {b : ℕ → BlowupBranch} {N m : ℕ}
    (hN : IsReducedEigenpair (seidenbergOrbit p b N)) (hm : N ≤ m) :
    seidenbergOrbit p b m = seidenbergOrbit p b N := by
  induction hm with
  | refl => rfl
  | @step m _ ih =>
    have hm_red : IsReducedEigenpair (seidenbergOrbit p b m) := ih.symm ▸ hN
    rw [seidenbergOrbit_succ_of_isReducedEigenpair hm_red, ih]

/-- If $p$ is already reduced, the entire Seidenberg orbit is constant at $p$. -/
theorem seidenbergOrbit_eq_self_of_isReducedEigenpair {p : k × k} (b : ℕ → BlowupBranch)
    (hp : IsReducedEigenpair p) (n : ℕ) :
    seidenbergOrbit p b n = p := by
  simpa using seidenbergOrbit_eq_of_isReducedEigenpair (p := p) (b := b) (N := 0)
    (by simpa using hp) (Nat.zero_le n)

/-- Tail-shift formula for a Seidenberg orbit starting at a non-reduced pair $p$:
$p_{n+1}$ coincides with step $n$ of the orbit from $p^{(b_0)}$ along
$(b_{m+1})_{m \in \mathbb{N}}$. -/
theorem seidenbergOrbit_succ_eq {p : k × k} (b : ℕ → BlowupBranch)
    (hp : ¬ IsReducedEigenpair p) (n : ℕ) :
    seidenbergOrbit p b (n + 1) =
      seidenbergOrbit (blowupEigenpairBranch (b 0) p) (fun m ↦ b (m + 1)) n := by
  induction n with
  | zero =>
    rw [seidenbergOrbit_succ_of_not_isReducedEigenpair (by simpa using hp), seidenbergOrbit_zero,
      seidenbergOrbit_zero]
  | succ n ih =>
    by_cases hred : IsReducedEigenpair (seidenbergOrbit p b (n + 1))
    · have hred' : IsReducedEigenpair
          (seidenbergOrbit (blowupEigenpairBranch (b 0) p) (fun m ↦ b (m + 1)) n) :=
        ih ▸ hred
      rw [seidenbergOrbit_succ_of_isReducedEigenpair hred,
        seidenbergOrbit_succ_of_isReducedEigenpair hred', ih]
    · have hred' : ¬ IsReducedEigenpair
          (seidenbergOrbit (blowupEigenpairBranch (b 0) p) (fun m ↦ b (m + 1)) n) :=
        ih ▸ hred
      rw [seidenbergOrbit_succ_of_not_isReducedEigenpair hred,
        seidenbergOrbit_succ_of_not_isReducedEigenpair hred', ih]

/-- One-step multiset Seidenberg blowup transition $S \leadsto S'$, replacing a chosen non-reduced
eigenvalue pair $p \in S$ by its two infinitely near point-blowup branches $p^{(1)}$ and
$p^{(2)}$. -/
def SeidenbergMultisetStep (S S' : Multiset (k × k)) : Prop :=
  ∃ (S₀ : Multiset (k × k)) (p : k × k),
    ¬ IsReducedEigenpair p ∧ S = S₀ + {p} ∧ S' = S₀ + {blowupEigenpair₁ p, blowupEigenpair₂ p}

/-- Definitional unfolding of `AlgebraicGeometry.SeidenbergMultisetStep`. -/
theorem seidenbergMultisetStep_def (S S' : Multiset (k × k)) :
    SeidenbergMultisetStep S S' =
      (∃ (S₀ : Multiset (k × k)) (p : k × k),
        ¬ IsReducedEigenpair p ∧ S = S₀ + {p} ∧
          S' = S₀ + {blowupEigenpair₁ p, blowupEigenpair₂ p}) := by
  rfl

/-- Characterization of `AlgebraicGeometry.SeidenbergMultisetStep`: $S \leadsto S'$ holds if and
only if $S = S_0 + \{p\}$ for a non-reduced pair $p$ and $S' = S_0 + \{p^{(1)}, p^{(2)}\}$. -/
theorem seidenbergMultisetStep_iff {S S' : Multiset (k × k)} :
    SeidenbergMultisetStep S S' ↔
      ∃ (S₀ : Multiset (k × k)) (p : k × k),
        ¬ IsReducedEigenpair p ∧ S = S₀ + {p} ∧
          S' = S₀ + {blowupEigenpair₁ p, blowupEigenpair₂ p} := by
  rfl

/-- Singleton multiset Seidenberg step $\{p\} \leadsto \{p^{(1)}, p^{(2)}\}$ for any non-reduced
pair $p$. -/
theorem seidenbergMultisetStep_singleton {p : k × k} (hp : ¬ IsReducedEigenpair p) :
    SeidenbergMultisetStep ({p} : Multiset (k × k))
      {blowupEigenpair₁ p, blowupEigenpair₂ p} :=
  ⟨0, p, hp, (zero_add _).symm, (zero_add _).symm⟩

/-- Adding a bystander multiset $U$ on the left preserves a single `SeidenbergMultisetStep`. -/
theorem SeidenbergMultisetStep.add_left (U : Multiset (k × k)) {S S' : Multiset (k × k)}
    (h : SeidenbergMultisetStep S S') :
    SeidenbergMultisetStep (U + S) (U + S') := by
  rcases h with ⟨S₀, p, hp, rfl, rfl⟩
  exact ⟨U + S₀, p, hp, (add_assoc U S₀ {p}).symm, (add_assoc U S₀ _).symm⟩

/-- Adding a bystander multiset $U$ on the right preserves a single `SeidenbergMultisetStep`. -/
theorem SeidenbergMultisetStep.add_right (U : Multiset (k × k)) {S S' : Multiset (k × k)}
    (h : SeidenbergMultisetStep S S') :
    SeidenbergMultisetStep (S + U) (S' + U) := by
  rw [add_comm S U, add_comm S' U]
  exact h.add_left U

/-- Adding a bystander multiset $U$ on the left preserves multi-step Seidenberg blowup chains. -/
theorem reflTransGen_seidenbergMultisetStep_add_left (U : Multiset (k × k))
    {S T : Multiset (k × k)} (h : Relation.ReflTransGen SeidenbergMultisetStep S T) :
    Relation.ReflTransGen SeidenbergMultisetStep (U + S) (U + T) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.add_left U)

/-- Adding a bystander multiset $U$ on the right preserves multi-step Seidenberg blowup chains. -/
theorem reflTransGen_seidenbergMultisetStep_add_right (U : Multiset (k × k))
    {S T : Multiset (k × k)} (h : Relation.ReflTransGen SeidenbergMultisetStep S T) :
    Relation.ReflTransGen SeidenbergMultisetStep (S + U) (T + U) := by
  rw [add_comm S U, add_comm T U]
  exact reflTransGen_seidenbergMultisetStep_add_left U h

/-- Two independent multi-step Seidenberg blowup chains concatenate across multiset addition. -/
theorem reflTransGen_seidenbergMultisetStep_add {S₁ T₁ S₂ T₂ : Multiset (k × k)}
    (h₁ : Relation.ReflTransGen SeidenbergMultisetStep S₁ T₁)
    (h₂ : Relation.ReflTransGen SeidenbergMultisetStep S₂ T₂) :
    Relation.ReflTransGen SeidenbergMultisetStep (S₁ + S₂) (T₁ + T₂) :=
  (reflTransGen_seidenbergMultisetStep_add_right S₂ h₁).trans
    (reflTransGen_seidenbergMultisetStep_add_left T₁ h₂)

/-- The empty multiset admits no outgoing `SeidenbergMultisetStep`. -/
theorem not_seidenbergMultisetStep_zero (S' : Multiset (k × k)) :
    ¬ SeidenbergMultisetStep 0 S' := by
  rintro ⟨S₀, p, -, h0, -⟩
  have hmem : p ∈ (0 : Multiset (k × k)) := by
    rw [h0]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self p))
  exact Multiset.notMem_zero p hmem

/-- Over any $\mathbb{Q}$-algebra, $\{(1, 1)\} \leadsto \{(1, 0), (0, 1)\}$ is a valid
`SeidenbergMultisetStep`. -/
theorem seidenbergMultisetStep_one_one :
    SeidenbergMultisetStep ({((1 : k), 1)} : Multiset (k × k)) {(1, 0), (0, 1)} := by
  simpa [sub_self] using
    seidenbergMultisetStep_singleton (not_isReducedEigenpair_one_one (k := k))

/-- Over any nontrivial $\mathbb{Q}$-algebra, $\{(1, 1)\}$ steps in one `SeidenbergMultisetStep`
to an everywhere-reduced multiset $\{(1, 0), (0, 1)\}$. -/
theorem seidenbergMultisetStep_one_one_and_isReducedEigenpair [Nontrivial k] :
    SeidenbergMultisetStep ({((1 : k), 1)} : Multiset (k × k)) {(1, 0), (0, 1)} ∧
      ∀ q ∈ ({((1 : k), 0), (0, 1)} : Multiset (k × k)), IsReducedEigenpair q := by
  refine ⟨seidenbergMultisetStep_one_one, ?_⟩
  intro q hq
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact isReducedEigenpair_one_zero
  · exact isReducedEigenpair_zero_one

end OrbitAndMultiset

/-! ### Euclidean Resonance Reduction and Finite-Step Seidenberg Resolution -/

section EuclideanNatCastMul

variable {k : Type*} [CommRing k]

/-- Euclidean blowup step (i), active branch: when $a < b$, the first blowup branch $p^{(1)}$ of
$p = (a \mu, b \mu)$ equals $(a \mu, (b - a) \mu)$ with positive integer weight $1 \le b - a$
and strictly smaller weight sum $a + (b - a) = b < a + b$. -/
theorem blowupEigenpair₁_natCast_mul_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (μ : kˣ) :
    blowupEigenpair₁ (((a : k) * (μ : k), (b : k) * (μ : k))) =
      ((a : k) * (μ : k), ((b - a : ℕ) : k) * (μ : k)) ∧
      1 ≤ b - a ∧ a + (b - a) = b ∧ b < a + b := by
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [blowupEigenpair₁_mk, ← sub_mul, Nat.cast_sub hab.le]

/-- Euclidean blowup step (ii), active branch: when $b < a$, the second blowup branch $p^{(2)}$ of
$p = (a \mu, b \mu)$ equals $((a - b) \mu, b \mu)$ with positive integer weight $1 \le a - b$
and strictly smaller weight sum $(a - b) + b = a < a + b$. -/
theorem blowupEigenpair₂_natCast_mul_of_lt {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) (μ : kˣ) :
    blowupEigenpair₂ (((a : k) * (μ : k), (b : k) * (μ : k))) =
      (((a - b : ℕ) : k) * (μ : k), (b : k) * (μ : k)) ∧
      1 ≤ a - b ∧ (a - b) + b = a ∧ a < a + b := by
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [blowupEigenpair₂_mk, ← sub_mul, Nat.cast_sub hba.le]

end EuclideanNatCastMul

section CharZeroResolution

variable {k : Type*} [Field k] [CharZero k]

/-- Over a field of characteristic zero, every nonzero non-reduced eigenvalue pair
$p = (\lambda_1, \lambda_2) \ne (0, 0)$ factors as $p = (a \mu, b \mu)$ for coprime integers
$a, b \ge 1$ and a unit $\mu \in k^\times$. -/
theorem exists_coprime_pos_mul_of_not_isReducedEigenpair {p : k × k} (hp0 : p ≠ (0, 0))
    (hred : ¬ IsReducedEigenpair p) :
    ∃ (a b : ℕ) (μ : kˣ), 1 ≤ a ∧ 1 ≤ b ∧ a.Coprime b ∧
      p = ((a : k) * (μ : k), (b : k) * (μ : k)) := by
  rw [isReducedEigenpair_iff, not_or] at hred
  rcases hred with ⟨hnot_nd, hnot_sn⟩
  have hp1 : p.1 ≠ 0 := by
    intro h1
    apply hp0
    ext
    · exact h1
    · by_contra h2
      exact hnot_sn (isSaddleNodeEigenpair_iff.mpr (Or.inr ⟨h2, h1⟩))
  have hp2 : p.2 ≠ 0 := by
    intro h2
    exact hnot_sn (isSaddleNodeEigenpair_iff.mpr (Or.inl ⟨hp1, h2⟩))
  have hrat : HasPosRatRatio p := by
    by_contra hnr
    exact hnot_nd (isNondegenerateEigenpair_iff.mpr ⟨hp1, hp2, hnr⟩)
  rcases hasPosRatRatio_iff.mp hrat with ⟨q, hq, hqp⟩
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_pos : 0 < q.den := q.den_pos
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_ge : 1 ≤ a := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hnum_pos.ne')
  have hb_ge : 1 ≤ b := Nat.succ_le_of_lt hden_pos
  have hcop : a.Coprime b := q.reduced
  have hb_ne : (b : k) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  let μ : kˣ := Units.mk0 (p.2 / (b : k)) (div_ne_zero hp2 hb_ne)
  refine ⟨a, b, μ, ha_ge, hb_ge, hcop, ?_⟩
  have hμ2 : (b : k) * (μ : k) = p.2 := mul_div_cancel₀ p.2 hb_ne
  have hnum_eq : (q.num : k) = (a : k) := by
    have hnat : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    exact_mod_cast hnat.symm
  have hq_cast : (q : k) = (a : k) / (b : k) := by
    rw [Rat.cast_def, hnum_eq]
  have hμ1 : (a : k) * (μ : k) = p.1 := by
    rw [hqp, Rat.smul_def, hq_cast]
    change (a : k) * (p.2 / (b : k)) = (a : k) / (b : k) * p.2
    ring
  ext
  · exact hμ1.symm
  · exact hμ2.symm

/-- Every positive-integer multiple pair $(a \mu, b \mu)$ ($a, b \ge 1$, $\mu \in k^\times$)
has positive rational ratio $q = a / b > 0$ and therefore is not reduced. -/
theorem not_isReducedEigenpair_natCast_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (μ : kˣ) :
    ¬ IsReducedEigenpair (((a : k) * (μ : k), (b : k) * (μ : k))) := by
  have ha0 : (a : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (a : k) * (μ : k) ≠ 0 := mul_ne_zero ha0 μ.ne_zero
  have h2 : (b : k) * (μ : k) ≠ 0 := mul_ne_zero hb0 μ.ne_zero
  have hrat : HasPosRatRatio (((a : k) * (μ : k), (b : k) * (μ : k))) := by
    rw [hasPosRatRatio_iff]
    refine ⟨(a : ℚ) / (b : ℚ), div_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (by omega)), ?_⟩
    rw [Rat.smul_def]
    push_cast
    calc
      (a : k) * (μ : k) = ((a : k) / (b : k)) * (b : k) * (μ : k) := by
        rw [div_mul_cancel₀ _ hb0]
      _ = (a : k) / (b : k) * ((b : k) * (μ : k)) := mul_assoc _ _ _
  rw [isReducedEigenpair_iff, isNondegenerateEigenpair_iff, isSaddleNodeEigenpair_iff]
  rintro (⟨-, -, hnr⟩ | ⟨-, h20⟩ | ⟨-, h10⟩)
  · exact hnr hrat
  · exact h2 h20
  · exact h1 h10

/-- Euclidean blowup step (i), complementary branch: when $a < b$ and $\mu \in k^\times$,
the second blowup branch $p^{(2)} = ((a - b) \mu, b \mu)$ of $p = (a \mu, b \mu)$ is
nondegenerate. -/
theorem isNondegenerateEigenpair_blowupEigenpair₂_of_lt {a b : ℕ} (hab : a < b) (μ : kˣ) :
    IsNondegenerateEigenpair (blowupEigenpair₂ (((a : k) * (μ : k), (b : k) * (μ : k)))) := by
  rw [blowupEigenpair₂_mk, isNondegenerateEigenpair_iff]
  have hb_pos : 0 < b := Nat.zero_lt_of_lt hab
  have hsub_ne : (a : k) - (b : k) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hab.ne)
  have hb_ne : (b : k) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  refine ⟨?_, mul_ne_zero hb_ne μ.ne_zero, ?_⟩
  · rw [← sub_mul]
    exact mul_ne_zero hsub_ne μ.ne_zero
  · rw [hasPosRatRatio_iff]
    rintro ⟨q, hq, heq⟩
    dsimp only at heq
    rw [← sub_mul, Rat.smul_def, ← mul_assoc] at heq
    have hcancel : (a : k) - (b : k) = (q : k) * (b : k) := mul_right_cancel₀ μ.ne_zero heq
    have hcast : (((a : ℚ) - (b : ℚ) : ℚ) : k) = ((q * (b : ℚ) : ℚ) : k) := by
      push_cast
      exact hcancel
    have hq_eq : (a : ℚ) - (b : ℚ) = q * (b : ℚ) := Rat.cast_injective hcast
    have hlt_rat : (a : ℚ) < (b : ℚ) := Nat.cast_lt.mpr hab
    have hb_rat_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
    have hprod_pos : (0 : ℚ) < q * (b : ℚ) := mul_pos hq hb_rat_pos
    linarith

/-- Euclidean blowup step (ii), complementary branch: when $b < a$ and $\mu \in k^\times$,
the first blowup branch $p^{(1)} = (a \mu, (b - a) \mu)$ of $p = (a \mu, b \mu)$ is
nondegenerate. -/
theorem isNondegenerateEigenpair_blowupEigenpair₁_of_lt {a b : ℕ} (hba : b < a) (μ : kˣ) :
    IsNondegenerateEigenpair (blowupEigenpair₁ (((a : k) * (μ : k), (b : k) * (μ : k)))) := by
  rw [blowupEigenpair₁_mk, isNondegenerateEigenpair_iff]
  have ha_pos : 0 < a := Nat.zero_lt_of_lt hba
  have ha_ne : (a : k) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hsub_ne : (b : k) - (a : k) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hba.ne)
  refine ⟨mul_ne_zero ha_ne μ.ne_zero, ?_, ?_⟩
  · rw [← sub_mul]
    exact mul_ne_zero hsub_ne μ.ne_zero
  · rw [hasPosRatRatio_iff]
    rintro ⟨q, hq, heq⟩
    dsimp only at heq
    rw [← sub_mul, Rat.smul_def, ← mul_assoc] at heq
    have hcancel : (a : k) = (q : k) * ((b : k) - (a : k)) := mul_right_cancel₀ μ.ne_zero heq
    have hcast : ((a : ℚ) : k) = ((q * ((b : ℚ) - (a : ℚ)) : ℚ) : k) := by
      push_cast
      exact hcancel
    have hq_eq : (a : ℚ) = q * ((b : ℚ) - (a : ℚ)) := Rat.cast_injective hcast
    have hlt_rat : (b : ℚ) < (a : ℚ) := Nat.cast_lt.mpr hba
    have ha_rat_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha_pos
    have hprod_neg : q * ((b : ℚ) - (a : ℚ)) < 0 := mul_neg_of_pos_of_neg hq (by linarith)
    linarith

/-- Euclidean blowup step (iii), first branch: when $a \ge 1$ and $\mu \in k^\times$, the first
blowup branch $p^{(1)} = (a \mu, 0)$ of $p = (a \mu, a \mu)$ is a saddle-node. -/
theorem isSaddleNodeEigenpair_blowupEigenpair₁_self {a : ℕ} (ha : 1 ≤ a) (μ : kˣ) :
    IsSaddleNodeEigenpair (blowupEigenpair₁ (((a : k) * (μ : k), (a : k) * (μ : k)))) := by
  rw [blowupEigenpair₁_mk, sub_self, isSaddleNodeEigenpair_iff]
  exact Or.inl ⟨mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) μ.ne_zero, rfl⟩

/-- Euclidean blowup step (iii), second branch: when $a \ge 1$ and $\mu \in k^\times$, the
second blowup branch $p^{(2)} = (0, a \mu)$ of $p = (a \mu, a \mu)$ is a saddle-node. -/
theorem isSaddleNodeEigenpair_blowupEigenpair₂_self {a : ℕ} (ha : 1 ≤ a) (μ : kˣ) :
    IsSaddleNodeEigenpair (blowupEigenpair₂ (((a : k) * (μ : k), (a : k) * (μ : k)))) := by
  rw [blowupEigenpair₂_mk, sub_self, isSaddleNodeEigenpair_iff]
  exact Or.inr ⟨mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) μ.ne_zero, rfl⟩

private lemma exists_orbit_natCast_mul_aux :
    ∀ (s : ℕ) {a b : ℕ} (μ : kˣ), 1 ≤ a → 1 ≤ b → a + b = s →
      ∃ (bseq : ℕ → BlowupBranch) (N : ℕ),
        (∀ n < N, IsReducedEigenpair
          (blowupEigenpairBranch (bseq n).compl
            (seidenbergOrbit (((a : k) * (μ : k), (b : k) * (μ : k))) bseq n))) ∧
        ∀ m ≥ N, IsReducedEigenpair
          (seidenbergOrbit (((a : k) * (μ : k), (b : k) * (μ : k))) bseq m) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b μ ha hb hsum
    have hnot : ¬ IsReducedEigenpair (((a : k) * (μ : k), (b : k) * (μ : k))) :=
      not_isReducedEigenpair_natCast_mul ha hb μ
    rcases lt_trichotomy a b with hab | rfl | hba
    · rcases ih b (by omega) (a := a) (b := b - a) μ ha (by omega) (by omega) with
        ⟨b', N', hcomp', htail'⟩
      let bseq : ℕ → BlowupBranch := Nat.rec .first (fun m _ ↦ b' m)
      have hb0 : bseq 0 = .first := rfl
      have hbsucc : (fun m ↦ bseq (m + 1)) = b' := rfl
      have hp1 : blowupEigenpairBranch (bseq 0) (((a : k) * (μ : k), (b : k) * (μ : k))) =
          ((a : k) * (μ : k), ((b - a : ℕ) : k) * (μ : k)) := by
        rw [hb0, blowupEigenpairBranch_first]
        exact (blowupEigenpair₁_natCast_mul_of_lt ha hab μ).1
      refine ⟨bseq, N' + 1, ?_, ?_⟩
      · intro n hn
        cases n with
        | zero =>
          rw [seidenbergOrbit_zero, hb0, BlowupBranch.compl_first, blowupEigenpairBranch_second]
          exact (isNondegenerateEigenpair_blowupEigenpair₂_of_lt hab μ).isReducedEigenpair
        | succ n =>
          have hn' : n < N' := Nat.lt_of_succ_lt_succ hn
          rw [seidenbergOrbit_succ_eq bseq hnot n, hp1, hbsucc]
          exact hcomp' n hn'
      · intro m hm
        cases m with
        | zero => omega
        | succ m =>
          have hm' : m ≥ N' := Nat.le_of_succ_le_succ hm
          rw [seidenbergOrbit_succ_eq bseq hnot m, hp1, hbsucc]
          exact htail' m hm'
    · let bseq : ℕ → BlowupBranch := fun _ ↦ .first
      refine ⟨bseq, 1, ?_, ?_⟩
      · intro n hn
        have hn0 : n = 0 := by omega
        subst hn0
        rw [seidenbergOrbit_zero, BlowupBranch.compl_first, blowupEigenpairBranch_second]
        exact (isSaddleNodeEigenpair_blowupEigenpair₂_self ha μ).isReducedEigenpair
      · intro m hm
        have hp1_red : IsReducedEigenpair
            (seidenbergOrbit (((a : k) * (μ : k), (a : k) * (μ : k))) bseq 1) := by
          rw [seidenbergOrbit_succ_of_not_isReducedEigenpair (by simpa using hnot),
            seidenbergOrbit_zero, blowupEigenpairBranch_first]
          exact (isSaddleNodeEigenpair_blowupEigenpair₁_self ha μ).isReducedEigenpair
        rw [seidenbergOrbit_eq_of_isReducedEigenpair hp1_red hm]
        exact hp1_red
    · rcases ih a (by omega) (a := a - b) (b := b) μ (by omega) hb (by omega) with
        ⟨b', N', hcomp', htail'⟩
      let bseq : ℕ → BlowupBranch := Nat.rec .second (fun m _ ↦ b' m)
      have hb0 : bseq 0 = .second := rfl
      have hbsucc : (fun m ↦ bseq (m + 1)) = b' := rfl
      have hp2 : blowupEigenpairBranch (bseq 0) (((a : k) * (μ : k), (b : k) * (μ : k))) =
          (((a - b : ℕ) : k) * (μ : k), (b : k) * (μ : k)) := by
        rw [hb0, blowupEigenpairBranch_second]
        exact (blowupEigenpair₂_natCast_mul_of_lt hb hba μ).1
      refine ⟨bseq, N' + 1, ?_, ?_⟩
      · intro n hn
        cases n with
        | zero =>
          rw [seidenbergOrbit_zero, hb0, BlowupBranch.compl_second, blowupEigenpairBranch_first]
          exact (isNondegenerateEigenpair_blowupEigenpair₁_of_lt hba μ).isReducedEigenpair
        | succ n =>
          have hn' : n < N' := Nat.lt_of_succ_lt_succ hn
          rw [seidenbergOrbit_succ_eq bseq hnot n, hp2, hbsucc]
          exact hcomp' n hn'
      · intro m hm
        cases m with
        | zero => omega
        | succ m =>
          have hm' : m ≥ N' := Nat.le_of_succ_le_succ hm
          rw [seidenbergOrbit_succ_eq bseq hnot m, hp2, hbsucc]
          exact htail' m hm'

/-- Single-branch Seidenberg resolution: for every nonzero eigenvalue pair $p \in k^2$ over a
field of characteristic zero, there exist a branch sequence $b : \mathbb{N} \to \{1, 2\}$ and a
step bound $N \in \mathbb{N}$ such that every discarded complementary branch $p_n^{(\bar{b}_n)}$
($n < N$) is reduced and every orbit element $p_m$ ($m \ge N$) is reduced. -/
theorem exists_seidenbergOrbit_eventually_isReducedEigenpair {p : k × k} (hp0 : p ≠ (0, 0)) :
    ∃ (b : ℕ → BlowupBranch) (N : ℕ),
      (∀ n < N, IsReducedEigenpair
        (blowupEigenpairBranch (b n).compl (seidenbergOrbit p b n))) ∧
      ∀ m ≥ N, IsReducedEigenpair (seidenbergOrbit p b m) := by
  by_cases hred : IsReducedEigenpair p
  · refine ⟨fun _ ↦ .first, 0, ?_, ?_⟩
    · intro n hn
      omega
    · intro m _
      rw [seidenbergOrbit_eq_self_of_isReducedEigenpair _ hred m]
      exact hred
  · rcases exists_coprime_pos_mul_of_not_isReducedEigenpair hp0 hred with
      ⟨a, b, μ, ha, hb, -, rfl⟩
    exact exists_orbit_natCast_mul_aux (a + b) μ ha hb rfl

private lemma exists_multiset_natCast_mul_aux :
    ∀ (s : ℕ) {a b : ℕ} (μ : kˣ), 1 ≤ a → 1 ≤ b → a + b = s →
      ∃ T : Multiset (k × k),
        Relation.ReflTransGen SeidenbergMultisetStep
          ({((a : k) * (μ : k), (b : k) * (μ : k))} : Multiset (k × k)) T ∧
        ∀ q ∈ T, IsReducedEigenpair q := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b μ ha hb hsum
    let p : k × k := ((a : k) * (μ : k), (b : k) * (μ : k))
    have hnot : ¬ IsReducedEigenpair p := not_isReducedEigenpair_natCast_mul ha hb μ
    have hstep0 : SeidenbergMultisetStep ({p} : Multiset (k × k))
        {blowupEigenpair₁ p, blowupEigenpair₂ p} :=
      seidenbergMultisetStep_singleton hnot
    rcases lt_trichotomy a b with hab | rfl | hba
    · rcases ih b (by omega) (a := a) (b := b - a) μ ha (by omega) (by omega) with
        ⟨T', hchain', hred'⟩
      have hp1 : blowupEigenpair₁ p = ((a : k) * (μ : k), ((b - a : ℕ) : k) * (μ : k)) :=
        (blowupEigenpair₁_natCast_mul_of_lt ha hab μ).1
      have hp2_red : IsReducedEigenpair (blowupEigenpair₂ p) :=
        (isNondegenerateEigenpair_blowupEigenpair₂_of_lt hab μ).isReducedEigenpair
      have hpair_eq : ({blowupEigenpair₁ p, blowupEigenpair₂ p} : Multiset (k × k)) =
          {blowupEigenpair₁ p} + {blowupEigenpair₂ p} :=
        (Multiset.singleton_add _ _).symm
      have hchain1 : Relation.ReflTransGen SeidenbergMultisetStep
          ({blowupEigenpair₁ p} + {blowupEigenpair₂ p}) (T' + {blowupEigenpair₂ p}) := by
        rw [hp1]
        exact reflTransGen_seidenbergMultisetStep_add_right {blowupEigenpair₂ p} hchain'
      refine ⟨T' + {blowupEigenpair₂ p}, ?_, ?_⟩
      · exact (Relation.ReflTransGen.single hstep0).trans (hpair_eq ▸ hchain1)
      · intro q hq
        rcases Multiset.mem_add.mp hq with hqT | hq2
        · exact hred' q hqT
        · rw [Multiset.mem_singleton.mp hq2]
          exact hp2_red
    · refine ⟨{blowupEigenpair₁ p, blowupEigenpair₂ p}, Relation.ReflTransGen.single hstep0, ?_⟩
      intro q hq
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact (isSaddleNodeEigenpair_blowupEigenpair₁_self ha μ).isReducedEigenpair
      · exact (isSaddleNodeEigenpair_blowupEigenpair₂_self ha μ).isReducedEigenpair
    · rcases ih a (by omega) (a := a - b) (b := b) μ (by omega) hb (by omega) with
        ⟨T', hchain', hred'⟩
      have hp2 : blowupEigenpair₂ p = (((a - b : ℕ) : k) * (μ : k), (b : k) * (μ : k)) :=
        (blowupEigenpair₂_natCast_mul_of_lt hb hba μ).1
      have hp1_red : IsReducedEigenpair (blowupEigenpair₁ p) :=
        (isNondegenerateEigenpair_blowupEigenpair₁_of_lt hba μ).isReducedEigenpair
      have hpair_eq : ({blowupEigenpair₁ p, blowupEigenpair₂ p} : Multiset (k × k)) =
          {blowupEigenpair₁ p} + {blowupEigenpair₂ p} :=
        (Multiset.singleton_add _ _).symm
      have hchain2 : Relation.ReflTransGen SeidenbergMultisetStep
          ({blowupEigenpair₁ p} + {blowupEigenpair₂ p}) ({blowupEigenpair₁ p} + T') := by
        rw [hp2]
        exact reflTransGen_seidenbergMultisetStep_add_left {blowupEigenpair₁ p} hchain'
      refine ⟨{blowupEigenpair₁ p} + T', ?_, ?_⟩
      · exact (Relation.ReflTransGen.single hstep0).trans (hpair_eq ▸ hchain2)
      · intro q hq
        rcases Multiset.mem_add.mp hq with hq1 | hqT
        · rw [Multiset.mem_singleton.mp hq1]
          exact hp1_red
        · exact hred' q hqT

/-- Singleton multiset Seidenberg resolution: every nonzero eigenvalue pair $p \ne (0, 0)$ over a
field of characteristic zero resolves in finitely many multiset blowup steps to an
everywhere-reduced multiset. -/
theorem exists_reflTransGen_seidenbergMultisetStep_singleton {p : k × k} (hp0 : p ≠ (0, 0)) :
    ∃ T : Multiset (k × k),
      Relation.ReflTransGen SeidenbergMultisetStep ({p} : Multiset (k × k)) T ∧
      ∀ q ∈ T, IsReducedEigenpair q := by
  by_cases hred : IsReducedEigenpair p
  · refine ⟨{p}, Relation.ReflTransGen.refl, ?_⟩
    intro q hq
    rwa [Multiset.mem_singleton.mp hq]
  · rcases exists_coprime_pos_mul_of_not_isReducedEigenpair hp0 hred with
      ⟨a, b, μ, ha, hb, -, rfl⟩
    exact exists_multiset_natCast_mul_aux (a + b) μ ha hb rfl

/-- Global multiset Seidenberg resolution: for every finite multiset $S$ of elements of $k^2$
over a field of characteristic zero satisfying $(0, 0) \notin S$, there exists a finite sequence
of multiset Seidenberg blowup steps from $S$ to a multiset $T$ all of whose elements are
reduced. -/
theorem exists_reflTransGen_seidenbergMultisetStep_isReducedEigenpair (S : Multiset (k × k))
    (hS : (0, 0) ∉ S) :
    ∃ T : Multiset (k × k),
      Relation.ReflTransGen SeidenbergMultisetStep S T ∧
      ∀ q ∈ T, IsReducedEigenpair q := by
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨0, Relation.ReflTransGen.refl, fun q hq ↦ (Multiset.notMem_zero q hq).elim⟩
  | @cons p S₀ ih =>
    have hp0 : p ≠ (0, 0) := fun hp ↦ hS (hp ▸ Multiset.mem_cons_self p S₀)
    have hS₀ : (0, 0) ∉ S₀ := fun h0 ↦ hS (Multiset.mem_cons_of_mem h0)
    rcases exists_reflTransGen_seidenbergMultisetStep_singleton hp0 with ⟨Tp, hTp, hredp⟩
    rcases ih hS₀ with ⟨TS₀, hTS₀, hredS₀⟩
    refine ⟨Tp + TS₀, ?_, ?_⟩
    · rw [← Multiset.singleton_add]
      exact reflTransGen_seidenbergMultisetStep_add hTp hTS₀
    · intro q hq
      rcases Multiset.mem_add.mp hq with hqp | hqS
      · exact hredp q hqp
      · exact hredS₀ q hqS

end CharZeroResolution

/-! ### Explicit Two-Step Resolution Witness for $(2, 1)$ over $\mathbb{Q}$ -/

section RatTwoOneWitness

/-- Over $\mathbb{Q}$, the $(2, 1)$ resonance is not reduced. -/
theorem not_isReducedEigenpair_two_one_rat : ¬ IsReducedEigenpair ((2 : ℚ), 1) := by
  have heq : ((2 : ℚ), (1 : ℚ)) =
      (((2 : ℕ) : ℚ) * ((1 : ℚˣ) : ℚ), ((1 : ℕ) : ℚ) * ((1 : ℚˣ) : ℚ)) := by
    norm_num
  rw [heq]
  exact not_isReducedEigenpair_natCast_mul (a := 2) (b := 1) (by decide) (by decide) 1

/-- First multiset Seidenberg blowup step resolving $\{(2, 1)\} \leadsto \{(2, -1), (1, 1)\}$
over $\mathbb{Q}$. -/
theorem seidenbergMultisetStep_two_one_rat :
    SeidenbergMultisetStep ({((2 : ℚ), 1)} : Multiset (ℚ × ℚ)) {(2, -1), (1, 1)} := by
  rw [seidenbergMultisetStep_iff]
  refine ⟨0, (2, 1), not_isReducedEigenpair_two_one_rat, (zero_add _).symm, ?_⟩
  rw [zero_add, blowupEigenpair₁_mk, blowupEigenpair₂_mk]
  norm_num

/-- Second multiset Seidenberg blowup step resolving
$\{(2, -1), (1, 1)\} \leadsto \{(2, -1), (1, 0), (0, 1)\}$ over $\mathbb{Q}$. -/
theorem seidenbergMultisetStep_two_neg_one_one_one_rat :
    SeidenbergMultisetStep ({((2 : ℚ), -1), (1, 1)} : Multiset (ℚ × ℚ))
      {(2, -1), (1, 0), (0, 1)} := by
  rw [seidenbergMultisetStep_iff]
  refine ⟨{(2, -1)}, (1, 1), not_isReducedEigenpair_one_one, ?_, ?_⟩
  · exact (Multiset.singleton_add _ _).symm
  · rw [blowupEigenpair₁_mk, blowupEigenpair₂_mk, sub_self]
    exact (Multiset.singleton_add _ _).symm

/-- After the two-step resolution of $\{(2, 1)\}$ over $\mathbb{Q}$, $(2, -1)$ is nondegenerate
and $(1, 0)$, $(0, 1)$ are saddle-nodes (hence every element is reduced). -/
theorem isReducedEigenpair_resolution_two_one_rat :
    IsNondegenerateEigenpair ((2 : ℚ), -1) ∧
      IsSaddleNodeEigenpair ((1 : ℚ), 0) ∧
      IsSaddleNodeEigenpair ((0 : ℚ), 1) := by
  refine ⟨?_, isSaddleNodeEigenpair_one_zero, isSaddleNodeEigenpair_zero_one⟩
  rw [isNondegenerateEigenpair_iff, hasPosRatRatio_iff]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨q, hq, heq⟩
  simp only [smul_eq_mul, mul_neg, mul_one] at heq
  linarith

end RatTwoOneWitness

end AlgebraicGeometry
