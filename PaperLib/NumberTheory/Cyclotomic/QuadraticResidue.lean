module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Unit Quadratic Residues, Prime-Power Lifting, and Gaussian Quadratic Periods

This module develops unit quadratic residues and nonresidues in $\mathbb{Z}/m\mathbb{Z}$, their
partition of $(\mathbb{Z}/m\mathbb{Z})^\times$, Euler's criterion and Legendre symbol
characterizations at primes, Hensel lifting and additive lift decompositions modulo odd prime
powers $p^s$, the Chinese Remainder Theorem reduced-residue sum-set for coprime moduli, and the
foundational evaluation and Galois action API of the Gaussian quadratic periods $\mathscr{R}(\beta)$
and $\mathscr{N}(\beta)$.

## Main declarations

- `ZMod.IsQuadResidue`, `ZMod.IsQuadNonresidue`, `ZMod.unitFinset`, `ZMod.quadResidues`,
  `ZMod.quadNonresidues`: unit quadratic residue/nonresidue predicates and finsets in `ZMod m`.
- `ZMod.isQuadResidue_iff_pow_sub_one_div_two_eq_one`,
  `ZMod.isQuadNonresidue_iff_pow_sub_one_div_two_eq_neg_one`,
  `ZMod.isQuadResidue_intCast_iff_legendreSym_eq_one`: Euler's criterion and Legendre symbol laws.
- `ZMod.isQuadResidue_iff_castHom_prime_pow`, `ZMod.quadResidues_prime_pow_eq_image`,
  `ZMod.card_quadResidues_prime_pow`: Hensel lifting and $\varphi(p^k)/2$ cardinalities mod $p^k$.
- `ZMod.unitFinset_mul_eq_image_add`: Chinese Remainder Theorem reduced-residue sum-set.
- `ZMod.quadPeriodRes`, `ZMod.quadPeriodNonres`, `ZMod.quadPeriodRes_add_quadPeriodNonres`,
  `ZMod.quadPeriodRes_pow_of_mem_quadResidues`, `ZMod.quadPeriodRes_pow_of_mem_quadNonresidues`:
  Gaussian quadratic periods, their sum $-1$, and Galois power-shift invariance and transposition.
-/

public section

open scoped Finset

namespace ZMod

section UnitQuadResidues

/-- An element $x \in \mathbb{Z}/m\mathbb{Z}$ is a unit quadratic residue modulo $m$ if $x$ is both
a unit and a square in $\mathbb{Z}/m\mathbb{Z}$. -/
def IsQuadResidue {m : ℕ} (x : ZMod m) : Prop := IsUnit x ∧ IsSquare x

/-- An element $x \in \mathbb{Z}/m\mathbb{Z}$ is a unit quadratic nonresidue modulo $m$ if $x$ is a
unit that is not a square in $\mathbb{Z}/m\mathbb{Z}$. -/
def IsQuadNonresidue {m : ℕ} (x : ZMod m) : Prop := IsUnit x ∧ ¬ IsSquare x

/-- Characterization of `ZMod.IsQuadResidue` as a conjunction of `IsUnit` and `IsSquare`. -/
@[simp, grind =]
lemma isQuadResidue_iff {m : ℕ} {x : ZMod m} : x.IsQuadResidue ↔ IsUnit x ∧ IsSquare x := by rfl

/-- Characterization of `ZMod.IsQuadNonresidue` as `IsUnit` and not `IsSquare`. -/
@[simp, grind =]
lemma isQuadNonresidue_iff {m : ℕ} {x : ZMod m} :
    x.IsQuadNonresidue ↔ IsUnit x ∧ ¬ IsSquare x := by rfl

/-- Every unit quadratic residue in $\mathbb{Z}/m\mathbb{Z}$ is a unit. -/
lemma IsQuadResidue.isUnit {m : ℕ} {x : ZMod m} (hx : x.IsQuadResidue) : IsUnit x := hx.1

/-- Every unit quadratic residue in $\mathbb{Z}/m\mathbb{Z}$ is a square. -/
lemma IsQuadResidue.isSquare {m : ℕ} {x : ZMod m} (hx : x.IsQuadResidue) : IsSquare x := hx.2

/-- Every unit quadratic nonresidue in $\mathbb{Z}/m\mathbb{Z}$ is a unit. -/
lemma IsQuadNonresidue.isUnit {m : ℕ} {x : ZMod m} (hx : x.IsQuadNonresidue) : IsUnit x := hx.1

/-- No unit quadratic nonresidue in $\mathbb{Z}/m\mathbb{Z}$ is a square. -/
lemma IsQuadNonresidue.not_isSquare {m : ℕ} {x : ZMod m} (hx : x.IsQuadNonresidue) :
    ¬ IsSquare x := hx.2

/-- A unit quadratic residue in $\mathbb{Z}/m\mathbb{Z}$ is not a unit quadratic nonresidue. -/
lemma IsQuadResidue.not_isQuadNonresidue {m : ℕ} {x : ZMod m} (hx : x.IsQuadResidue) :
    ¬ x.IsQuadNonresidue := fun h ↦ h.2 hx.2

/-- A unit quadratic nonresidue in $\mathbb{Z}/m\mathbb{Z}$ is not a unit quadratic residue. -/
lemma IsQuadNonresidue.not_isQuadResidue {m : ℕ} {x : ZMod m} (hx : x.IsQuadNonresidue) :
    ¬ x.IsQuadResidue := fun h ↦ hx.2 h.2

/-- An element of $\mathbb{Z}/m\mathbb{Z}$ is a unit if and only if it is either a unit quadratic
residue or a unit quadratic nonresidue. -/
theorem isUnit_iff_isQuadResidue_or_isQuadNonresidue {m : ℕ} {x : ZMod m} :
    IsUnit x ↔ x.IsQuadResidue ∨ x.IsQuadNonresidue := by
  simp only [isQuadResidue_iff, isQuadNonresidue_iff]; tauto

/-- In $\mathbb{Z}/m\mathbb{Z}$, $1$ is a unit quadratic residue. -/
@[grind .]
theorem isQuadResidue_one (m : ℕ) : (1 : ZMod m).IsQuadResidue := ⟨isUnit_one, IsSquare.one⟩

/-- In a nontrivial $\mathbb{Z}/m\mathbb{Z}$, $0$ is not a unit quadratic residue. -/
theorem not_isQuadResidue_zero {m : ℕ} [Nontrivial (ZMod m)] : ¬ (0 : ZMod m).IsQuadResidue :=
  fun h ↦ not_isUnit_zero h.1

/-- In a nontrivial $\mathbb{Z}/m\mathbb{Z}$, $0$ is not a unit quadratic nonresidue. -/
theorem not_isQuadNonresidue_zero {m : ℕ} [Nontrivial (ZMod m)] : ¬ (0 : ZMod m).IsQuadNonresidue :=
  fun h ↦ not_isUnit_zero h.1

/-- Unit quadratic residues in $\mathbb{Z}/m\mathbb{Z}$ are closed under multiplication. -/
theorem IsQuadResidue.mul {m : ℕ} {x y : ZMod m} (hx : x.IsQuadResidue) (hy : y.IsQuadResidue) :
    (x * y).IsQuadResidue := ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩

/-- Unit quadratic residues in $\mathbb{Z}/m\mathbb{Z}$ are closed under inversion. -/
theorem IsQuadResidue.inv {m : ℕ} {x : ZMod m} (hx : x.IsQuadResidue) : (x⁻¹).IsQuadResidue := by
  rcases hx with ⟨⟨u, rfl⟩, ⟨y, hy⟩⟩
  have hyu : IsUnit y := isUnit_of_mul_isUnit_left (hy ▸ u.isUnit)
  refine ⟨by rw [inv_coe_unit]; exact (u⁻¹).isUnit, ⟨y⁻¹, ?_⟩⟩
  rw [hy]
  refine ZMod.inv_eq_of_mul_eq_one m (y * y) (y⁻¹ * y⁻¹) ?_
  calc y * y * (y⁻¹ * y⁻¹) = (y * y⁻¹) * (y * y⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit y hyu, mul_one]

/-- Left multiplication by a unit quadratic residue preserves `ZMod.IsQuadResidue`. -/
theorem isQuadResidue_mul_iff_right {m : ℕ} {a x : ZMod m} (ha : a.IsQuadResidue) :
    (a * x).IsQuadResidue ↔ x.IsQuadResidue := by
  refine ⟨fun h ↦ ?_, ha.mul⟩
  have h' := ha.inv.mul h
  rwa [← mul_assoc, ZMod.inv_mul_of_unit a ha.isUnit, one_mul] at h'

/-- Left multiplication by a unit quadratic residue preserves `ZMod.IsQuadNonresidue`. -/
theorem isQuadNonresidue_mul_iff_right {m : ℕ} {a x : ZMod m} (ha : a.IsQuadResidue) :
    (a * x).IsQuadNonresidue ↔ x.IsQuadNonresidue := by
  simp only [isQuadNonresidue_iff]
  refine ⟨fun ⟨hu, hns⟩ ↦ ⟨?_, fun hs ↦ hns (ha.isSquare.mul hs)⟩,
    fun ⟨hu, hns⟩ ↦ ⟨ha.isUnit.mul hu, fun hs ↦ hns ?_⟩⟩
  · have h' : IsUnit (a⁻¹ * (a * x)) := ha.inv.isUnit.mul hu
    rwa [← mul_assoc, ZMod.inv_mul_of_unit a ha.isUnit, one_mul] at h'
  · exact ((isQuadResidue_mul_iff_right ha).mp ⟨ha.isUnit.mul hu, hs⟩).isSquare

private lemma isUnit_iff_val_coprime {m : ℕ} [NeZero m] (x : ZMod m) :
    IsUnit x ↔ x.val.Coprime m := by conv_lhs => rw [← x.natCast_zmod_val, isUnit_iff_coprime]

/-- Decidability of `ZMod.IsQuadResidue` for nonzero moduli. -/
instance instDecidableIsQuadResidue {m : ℕ} [NeZero m] (x : ZMod m) : Decidable x.IsQuadResidue :=
  decidable_of_iff (x.val.Coprime m ∧ ∃ y : ZMod m, x = y * y)
    (by rw [isQuadResidue_iff, isUnit_iff_val_coprime, IsSquare])

/-- Decidability of `ZMod.IsQuadNonresidue` for nonzero moduli. -/
instance instDecidableIsQuadNonresidue {m : ℕ} [NeZero m] (x : ZMod m) :
    Decidable x.IsQuadNonresidue :=
  decidable_of_iff (x.val.Coprime m ∧ ¬ ∃ y : ZMod m, x = y * y)
    (by rw [isQuadNonresidue_iff, isUnit_iff_val_coprime, IsSquare])

/-- In $\mathbb{Z}/3\mathbb{Z}$, $1$ is a unit quadratic residue. -/
theorem isQuadResidue_one_zmod_three : (1 : ZMod 3).IsQuadResidue := isQuadResidue_one 3

/-- In $\mathbb{Z}/3\mathbb{Z}$, $2$ is not a unit quadratic residue. -/
theorem not_isQuadResidue_two_zmod_three : ¬ (2 : ZMod 3).IsQuadResidue := by decide

/-- In $\mathbb{Z}/3\mathbb{Z}$, $2$ is a unit quadratic nonresidue. -/
theorem isQuadNonresidue_two_zmod_three : (2 : ZMod 3).IsQuadNonresidue := by decide

/-- In $\mathbb{Z}/3\mathbb{Z}$, $1$ is not a unit quadratic nonresidue. -/
theorem not_isQuadNonresidue_one_zmod_three : ¬ (1 : ZMod 3).IsQuadNonresidue :=
  (isQuadResidue_one 3).not_isQuadNonresidue

/-- Positive non-vacuity witness for `ZMod.IsQuadResidue` on a nontrivial carrier. -/
theorem exists_isQuadResidue_nontrivial :
    ∃ (m : ℕ) (_ : Nontrivial (ZMod m)) (x : ZMod m), x.IsQuadResidue :=
  ⟨3, inferInstance, 1, isQuadResidue_one_zmod_three⟩

/-- Negative non-tautology witness for `ZMod.IsQuadResidue` on a nontrivial carrier. -/
theorem exists_not_isQuadResidue_nontrivial :
    ∃ (m : ℕ) (_ : Nontrivial (ZMod m)) (x : ZMod m), ¬ x.IsQuadResidue :=
  ⟨3, inferInstance, 2, not_isQuadResidue_two_zmod_three⟩

/-- Positive non-vacuity witness for `ZMod.IsQuadNonresidue` on a nontrivial carrier. -/
theorem exists_isQuadNonresidue_nontrivial :
    ∃ (m : ℕ) (_ : Nontrivial (ZMod m)) (x : ZMod m), x.IsQuadNonresidue :=
  ⟨3, inferInstance, 2, isQuadNonresidue_two_zmod_three⟩

/-- Negative non-tautology witness for `ZMod.IsQuadNonresidue` on a nontrivial carrier. -/
theorem exists_not_isQuadNonresidue_nontrivial :
    ∃ (m : ℕ) (_ : Nontrivial (ZMod m)) (x : ZMod m), ¬ x.IsQuadNonresidue :=
  ⟨3, inferInstance, 1, not_isQuadNonresidue_one_zmod_three⟩

/-- The finset of units $(\mathbb{Z}/m\mathbb{Z})^\times$ inside $\mathbb{Z}/m\mathbb{Z}$ for a
nonzero modulus $m$. -/
def unitFinset (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun x : ZMod m ↦ x.val.Coprime m

/-- Definitional unfolding of `ZMod.unitFinset`. -/
lemma unitFinset_def (m : ℕ) [NeZero m] :
    unitFinset m = Finset.univ.filter (fun x : ZMod m ↦ x.val.Coprime m) := by rfl

/-- An element of $\mathbb{Z}/m\mathbb{Z}$ ($m \ne 0$) belongs to `ZMod.unitFinset m` iff it is
a unit. -/
@[simp, grind =]
lemma mem_unitFinset {m : ℕ} [NeZero m] {x : ZMod m} : x ∈ unitFinset m ↔ IsUnit x := by
  rw [unitFinset, Finset.mem_filter, isUnit_iff_val_coprime]; simp

/-- `ZMod.unitFinset m` coincides with filtering `Finset.univ` by `IsUnit`. -/
lemma unitFinset_eq_filter_isUnit (m : ℕ) [NeZero m] [DecidablePred (IsUnit : ZMod m → Prop)] :
    unitFinset m = Finset.univ.filter IsUnit := by ext x; simp

/-- The finset of units in $\mathbb{Z}/m\mathbb{Z}$ has cardinality $\varphi(m)$. -/
theorem card_unitFinset (m : ℕ) [NeZero m] : #(unitFinset m) = m.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ val_injective m h)
    (fun k hk ↦ ?_)
  · rw [mem_unitFinset, isUnit_iff_val_coprime] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, hx.symm⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨(k : ZMod m), mem_unitFinset.mpr ((isUnit_iff_coprime k m).mpr hk.2.symm),
      val_natCast_of_lt hk.1⟩

/-- The finset $R_m$ of unit quadratic residues in $\mathbb{Z}/m\mathbb{Z}$ ($m \ne 0$). -/
def quadResidues (m : ℕ) [NeZero m] : Finset (ZMod m) := Finset.univ.filter IsQuadResidue

/-- The finset $N_m$ of unit quadratic nonresidues in $\mathbb{Z}/m\mathbb{Z}$ ($m \ne 0$). -/
def quadNonresidues (m : ℕ) [NeZero m] : Finset (ZMod m) := Finset.univ.filter IsQuadNonresidue

/-- Definitional unfolding of `ZMod.quadResidues`. -/
lemma quadResidues_def (m : ℕ) [NeZero m] :
    quadResidues m = Finset.univ.filter IsQuadResidue := by rfl

/-- Definitional unfolding of `ZMod.quadNonresidues`. -/
lemma quadNonresidues_def (m : ℕ) [NeZero m] :
    quadNonresidues m = Finset.univ.filter IsQuadNonresidue := by rfl

/-- Membership in `ZMod.quadResidues m` ($m \ne 0$) is equivalent to `ZMod.IsQuadResidue`. -/
@[simp, grind =]
lemma mem_quadResidues {m : ℕ} [NeZero m] {x : ZMod m} :
    x ∈ quadResidues m ↔ x.IsQuadResidue := by simp [quadResidues]

/-- Membership in `ZMod.quadNonresidues m` ($m \ne 0$) is equivalent to
`ZMod.IsQuadNonresidue`. -/
@[simp, grind =]
lemma mem_quadNonresidues {m : ℕ} [NeZero m] {x : ZMod m} :
    x ∈ quadNonresidues m ↔ x.IsQuadNonresidue := by simp [quadNonresidues]

/-- Every unit quadratic residue modulo $m$ ($m \ne 0$) belongs to `ZMod.unitFinset m`. -/
lemma quadResidues_subset_unitFinset (m : ℕ) [NeZero m] :
    quadResidues m ⊆ unitFinset m := fun _ hx ↦ mem_unitFinset.mpr (mem_quadResidues.mp hx).isUnit

/-- Every unit quadratic nonresidue modulo $m$ ($m \ne 0$) belongs to `ZMod.unitFinset m`. -/
lemma quadNonresidues_subset_unitFinset (m : ℕ) [NeZero m] :
    quadNonresidues m ⊆ unitFinset m :=
  fun _ hx ↦ mem_unitFinset.mpr (mem_quadNonresidues.mp hx).isUnit

/-- Unit quadratic residues and nonresidues in $\mathbb{Z}/m\mathbb{Z}$ are disjoint. -/
theorem disjoint_quadResidues_quadNonresidues (m : ℕ) [NeZero m] :
    Disjoint (quadResidues m) (quadNonresidues m) :=
  Finset.disjoint_left.mpr fun _ hxR hxN ↦
    (mem_quadResidues.mp hxR).not_isQuadNonresidue (mem_quadNonresidues.mp hxN)

/-- The union of $R_m$ and $N_m$ equals $(\mathbb{Z}/m\mathbb{Z})^\times$. -/
theorem quadResidues_union_quadNonresidues (m : ℕ) [NeZero m] :
    quadResidues m ∪ quadNonresidues m = unitFinset m := by
  ext x
  simp only [Finset.mem_union, mem_quadResidues, mem_quadNonresidues, mem_unitFinset,
    isUnit_iff_isQuadResidue_or_isQuadNonresidue]

/-- The cardinalities of unit quadratic residues and nonresidues sum to $\varphi(m)$. -/
theorem card_quadResidues_add_card_quadNonresidues (m : ℕ) [NeZero m] :
    #(quadResidues m) + #(quadNonresidues m) = m.totient := by
  rw [← Finset.card_union_of_disjoint (disjoint_quadResidues_quadNonresidues m),
    quadResidues_union_quadNonresidues, card_unitFinset]

/-- In $\mathbb{Z}/3\mathbb{Z}$, the finset of unit quadratic residues is $R_3 = \{1\}$. -/
theorem quadResidues_three : quadResidues 3 = {1} := by decide

/-- In $\mathbb{Z}/3\mathbb{Z}$, the finset of unit quadratic nonresidues is $N_3 = \{2\}$. -/
theorem quadNonresidues_three : quadNonresidues 3 = {2} := by decide

end UnitQuadResidues

section EulerCriterion

private lemma sub_one_div_two_eq_div_two_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p - 1) / 2 = p / 2 := by
  rcases hp.eq_two_or_odd'.resolve_left hp2 with ⟨k, rfl⟩; omega

/-- **Euler's criterion**: for an odd prime $p$ and any $x \in \mathbb{Z}/p\mathbb{Z}$ (including
$x = 0$), $x \in R_p \iff x^{(p - 1)/2} = 1$. -/
theorem isQuadResidue_iff_pow_sub_one_div_two_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod p) : x.IsQuadResidue ↔ x ^ ((p - 1) / 2) = 1 := by
  have hp : p.Prime := Fact.out
  rw [sub_one_div_two_eq_div_two_of_ne_two hp hp2]
  rcases eq_or_ne x 0 with rfl | hx
  · have hpos : 0 < p / 2 := by have := hp.two_le; omega
    rw [zero_pow hpos.ne']
    exact ⟨fun h ↦ (not_isQuadResidue_zero h).elim, fun h ↦ (zero_ne_one h).elim⟩
  · rw [isQuadResidue_iff, and_iff_right (isUnit_iff_ne_zero.mpr hx), euler_criterion p hx]

/-- **Euler's criterion** via $\varphi(p)/2$: for an odd prime $p$ and any
$x \in \mathbb{Z}/p\mathbb{Z}$, $x \in R_p \iff x^{\varphi(p)/2} = 1$. -/
theorem isQuadResidue_iff_pow_totient_div_two_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod p) : x.IsQuadResidue ↔ x ^ (p.totient / 2) = 1 := by
  rw [Nat.totient_prime Fact.out]; exact isQuadResidue_iff_pow_sub_one_div_two_eq_one hp2 x

/-- **Euler's criterion** for nonresidues: for an odd prime $p$ and any
$x \in \mathbb{Z}/p\mathbb{Z}$, $x \in N_p \iff x^{(p - 1)/2} = -1$. -/
theorem isQuadNonresidue_iff_pow_sub_one_div_two_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod p) : x.IsQuadNonresidue ↔ x ^ ((p - 1) / 2) = -1 := by
  have hp : p.Prime := Fact.out
  rw [sub_one_div_two_eq_div_two_of_ne_two hp hp2]
  have hne : (-1 : ZMod p) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two ((ringChar_zmod_n p).substr hp2)
  rcases eq_or_ne x 0 with rfl | hx
  · have hpos : 0 < p / 2 := by have := hp.two_le; omega
    rw [zero_pow hpos.ne']
    have h0 : (0 : ZMod p) ≠ -1 := by simp
    exact ⟨fun h ↦ (not_isQuadNonresidue_zero h).elim, fun h ↦ (h0 h).elim⟩
  · rw [isQuadNonresidue_iff, and_iff_right (isUnit_iff_ne_zero.mpr hx), euler_criterion p hx]
    rcases pow_div_two_eq_neg_one_or_one p hx with h1 | hm1
    · simp [h1, hne.symm]
    · simp [hm1, hne]

/-- **Euler's criterion** for nonresidues via $\varphi(p)/2$: for an odd prime $p$ and any
$x \in \mathbb{Z}/p\mathbb{Z}$, $x \in N_p \iff x^{\varphi(p)/2} = -1$. -/
theorem isQuadNonresidue_iff_pow_totient_div_two_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod p) : x.IsQuadNonresidue ↔ x ^ (p.totient / 2) = -1 := by
  rw [Nat.totient_prime Fact.out]; exact isQuadNonresidue_iff_pow_sub_one_div_two_eq_neg_one hp2 x

/-- For prime $p$ and $a \in \mathbb{Z}$, $a \bmod p \in R_p \iff \left(\frac{a}{p}\right) = 1$. -/
theorem isQuadResidue_intCast_iff_legendreSym_eq_one {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ZMod p).IsQuadResidue ↔ legendreSym p a = 1 := by
  rcases eq_or_ne (a : ZMod p) 0 with ha | ha
  · rw [ha, (legendreSym.eq_zero_iff p a).mpr ha]
    exact ⟨fun h ↦ (not_isQuadResidue_zero h).elim, fun h ↦ absurd h (by decide)⟩
  · rw [isQuadResidue_iff, and_iff_right (isUnit_iff_ne_zero.mpr ha),
      (legendreSym.eq_one_iff p ha).symm]

/-- For prime $p$ and $n \in \mathbb{N}$, $n \bmod p \in R_p \iff \left(\frac{n}{p}\right) = 1$. -/
theorem isQuadResidue_natCast_iff_legendreSym_eq_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (n : ZMod p).IsQuadResidue ↔ legendreSym p n = 1 := by
  simpa using isQuadResidue_intCast_iff_legendreSym_eq_one (p := p) (n : ℤ)

/-- For prime $p$ and $a \in \mathbb{Z}$, $a \bmod p \in N_p \iff \left(\frac{a}{p}\right) = -1$. -/
theorem isQuadNonresidue_intCast_iff_legendreSym_eq_neg_one {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ZMod p).IsQuadNonresidue ↔ legendreSym p a = -1 := by
  rcases eq_or_ne (a : ZMod p) 0 with ha | ha
  · rw [ha, (legendreSym.eq_zero_iff p a).mpr ha]
    exact ⟨fun h ↦ (not_isQuadNonresidue_zero h).elim, fun h ↦ absurd h (by decide)⟩
  · rw [isQuadNonresidue_iff, and_iff_right (isUnit_iff_ne_zero.mpr ha), legendreSym.eq_neg_one_iff]

/-- For prime $p$ and $n \in \mathbb{N}$, $n \bmod p \in N_p \iff \left(\frac{n}{p}\right) = -1$. -/
theorem isQuadNonresidue_natCast_iff_legendreSym_eq_neg_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (n : ZMod p).IsQuadNonresidue ↔ legendreSym p n = -1 := by
  simpa using isQuadNonresidue_intCast_iff_legendreSym_eq_neg_one (p := p) (n : ℤ)

/-- At any prime $p$, $x \in R_p$ and $y \in N_p$ imply $x y \in N_p$. -/
theorem IsQuadResidue.mul_isQuadNonresidue {p : ℕ} [Fact p.Prime] {x y : ZMod p}
    (hx : x.IsQuadResidue) (hy : y.IsQuadNonresidue) : (x * y).IsQuadNonresidue := by
  have hp2 : p ≠ 2 := by rintro rfl; revert y hy; decide
  rw [isQuadResidue_iff_pow_totient_div_two_eq_one hp2] at hx
  rw [isQuadNonresidue_iff_pow_totient_div_two_eq_neg_one hp2] at hy ⊢
  rw [mul_pow, hx, hy, one_mul]

/-- At any prime $p$, $x \in N_p$ and $y \in R_p$ imply $x y \in N_p$. -/
theorem IsQuadNonresidue.mul_isQuadResidue {p : ℕ} [Fact p.Prime] {x y : ZMod p}
    (hx : x.IsQuadNonresidue) (hy : y.IsQuadResidue) : (x * y).IsQuadNonresidue :=
  mul_comm x y ▸ hy.mul_isQuadNonresidue hx

/-- At any prime $p$, $x, y \in N_p$ imply $x y \in R_p$. -/
theorem IsQuadNonresidue.mul_isQuadNonresidue {p : ℕ} [Fact p.Prime] {x y : ZMod p}
    (hx : x.IsQuadNonresidue) (hy : y.IsQuadNonresidue) : (x * y).IsQuadResidue := by
  have hp2 : p ≠ 2 := by rintro rfl; revert x hx; decide
  rw [isQuadNonresidue_iff_pow_totient_div_two_eq_neg_one hp2] at hx hy
  rw [isQuadResidue_iff_pow_totient_div_two_eq_one hp2, mul_pow, hx, hy, neg_mul_neg, one_mul]

/-- At any prime $p$, $x \in N_p$ implies $x^{-1} \in N_p$. -/
theorem IsQuadNonresidue.inv {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x.IsQuadNonresidue) :
    (x⁻¹).IsQuadNonresidue := by
  rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp hx.isUnit.inv with hR | hN
  · exfalso
    have h1 : (x * x⁻¹).IsQuadNonresidue := hx.mul_isQuadResidue hR
    rw [mul_inv_cancel₀ hx.isUnit.ne_zero] at h1
    exact (isQuadResidue_one p).not_isQuadNonresidue h1
  · exact hN

/-- For a prime $p \equiv 3 \pmod 4$, $-1 \in N_p$. -/
theorem isQuadNonresidue_neg_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (-1 : ZMod p).IsQuadNonresidue :=
  ⟨isUnit_one.neg, by rw [exists_sq_eq_neg_one_iff]; exact not_not.mpr hp4⟩

/-- When $p \equiv 3 \pmod 4$, $-x \in R_p \iff x \in N_p$ for $x \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem isQuadResidue_neg_iff_isQuadNonresidue {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (x : ZMod p) : (-x).IsQuadResidue ↔ x.IsQuadNonresidue := by
  have hm1 : (-1 : ZMod p).IsQuadNonresidue := isQuadNonresidue_neg_one_of_mod_four_eq_three hp4
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := hm1.mul_isQuadResidue h; rwa [neg_one_mul, neg_neg] at h'
  · have h' := hm1.mul_isQuadNonresidue h; rwa [neg_one_mul] at h'

/-- When $p \equiv 3 \pmod 4$, $-x \in N_p \iff x \in R_p$ for $x \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem isQuadNonresidue_neg_iff_isQuadResidue {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (x : ZMod p) : (-x).IsQuadNonresidue ↔ x.IsQuadResidue := by
  rw [← isQuadResidue_neg_iff_isQuadNonresidue hp4, neg_neg]

end EulerCriterion

section HenselAndCRT

/-- An element of $\mathbb{Z}/p^s\mathbb{Z}$ ($p$ prime, $s \ge 1$) is a unit if and only if its
canonical reduction modulo $p$ is a unit. -/
theorem isUnit_iff_castHom_prime_pow {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (x : ZMod (p ^ s)) :
    IsUnit x ↔ IsUnit (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  conv_lhs => rw [← x.natCast_zmod_val, isUnit_natCast_iff_not_dvd_pow hp (by omega)]
  have hcast : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x = (x.val : ZMod p) := by
    conv_lhs => rw [← x.natCast_zmod_val, map_natCast]
  have h1 : IsUnit (x.val : ZMod (p ^ 1)) ↔ ¬ p ∣ x.val :=
    isUnit_natCast_iff_not_dvd_pow hp zero_lt_one
  rw [pow_one] at h1
  exact hcast ▸ h1.symm

/-- **Hensel lifting of unit squares modulo $p^s$**: for an odd prime $p$, $s \ge 1$, and any
$x \in \mathbb{Z}/p^s\mathbb{Z}$, $x$ is a unit quadratic residue modulo $p^s$ if and only if its
canonical reduction modulo $p$ is a unit quadratic residue modulo $p$. -/
theorem isQuadResidue_iff_castHom_prime_pow {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (x : ZMod (p ^ s)) :
    x.IsQuadResidue ↔
      (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x).IsQuadResidue := by
  refine ⟨fun ⟨hu, hsx⟩ ↦ ⟨hu.map _, hsx.map _⟩, ?_⟩
  induction s, hs using Nat.le_induction with
  | base =>
    intro hx
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨(isUnit_iff_castHom_prime_pow hp le_rfl x).mpr hx.isUnit, ?_⟩
    obtain ⟨b, hb⟩ := hx.isSquare
    refine ⟨(b.val : ZMod (p ^ 1)), ?_⟩
    have hxcast : ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x = (x.val : ZMod p) := by
      conv_lhs => rw [← x.natCast_zmod_val, map_natCast]
    rw [hxcast, ← b.natCast_zmod_val, ← Nat.cast_mul, natCast_eq_natCast_iff] at hb
    rw [← x.natCast_zmod_val, ← Nat.cast_mul, natCast_eq_natCast_iff]
    rw [Nat.ModEq] at hb ⊢
    generalize x.val = xv at hb ⊢
    rwa [pow_one]
  | succ k hk ih =>
    intro hx
    have : Fact p.Prime := ⟨hp⟩
    let πk : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
    have hcomp :
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (πk x) =
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x := by
      rw [← RingHom.comp_apply, castHom_comp]
    obtain ⟨huk, ⟨b, hb⟩⟩ := ih (πk x) (hcomp ▸ hx)
    refine ⟨(isUnit_iff_castHom_prime_pow hp (by omega) x).mpr hx.isUnit, ?_⟩
    let d : ℤ := (x.val : ℤ) - (b.val : ℤ) * (b.val : ℤ)
    have hd_mod : (d : ZMod (p ^ k)) = 0 := by
      have hxval : (x.val : ZMod (p ^ k)) = πk x := by
        dsimp only [πk]; conv_rhs => rw [← x.natCast_zmod_val, map_natCast]
      push_cast [d]; rw [hxval, natCast_zmod_val, hb, sub_self]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ k)).mp hd_mod
    have hb_unit : IsUnit (b.val : ZMod p) := by
      have hub' := (isUnit_iff_castHom_prime_pow hp hk b).mp (isUnit_of_mul_isUnit_left (hb ▸ huk))
      conv at hub' => rw [← b.natCast_zmod_val, map_natCast]
      exact hub'
    have h2_unit : IsUnit (2 : ZMod p) :=
      (isUnit_prime_iff_not_dvd Nat.prime_two).mpr fun h2p ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    let t : ZMod p := (c : ZMod p) * ((2 : ZMod p) * (b.val : ZMod p))⁻¹
    have ht_eq : (2 : ZMod p) * (b.val : ZMod p) * t = (c : ZMod p) := by
      dsimp only [t]
      rw [mul_comm (c : ZMod p), ← mul_assoc, ZMod.mul_inv_of_unit _ (h2_unit.mul hb_unit), one_mul]
    obtain ⟨q, hq⟩ : (p : ℤ) ∣ c - 2 * (b.val : ℤ) * (t.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [natCast_zmod_val, ht_eq, sub_self]
    refine ⟨((b.val : ℤ) + (t.val : ℤ) * (p : ℤ) ^ k : ℤ), ?_⟩
    rw [← x.natCast_zmod_val]
    suffices hdiff : (((p ^ (k + 1) : ℕ) : ℤ) ∣
        ((b.val : ℤ) + (t.val : ℤ) * (p : ℤ) ^ k) *
          ((b.val : ℤ) + (t.val : ℤ) * (p : ℤ) ^ k) - (x.val : ℤ)) by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (k + 1))).mpr hdiff
      push_cast at hz ⊢; exact (eq_of_sub_eq_zero hz).symm
    obtain ⟨r, hr⟩ := pow_dvd_pow (p : ℤ) (show k + 1 ≤ 2 * k by omega)
    refine ⟨-q + (t.val : ℤ) ^ 2 * r, ?_⟩
    have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; rfl
    rw [hpk] at hc; push_cast
    calc ((b.val : ℤ) + (t.val : ℤ) * (p : ℤ) ^ k) *
          ((b.val : ℤ) + (t.val : ℤ) * (p : ℤ) ^ k) - (x.val : ℤ)
        = -d + 2 * (b.val : ℤ) * (t.val : ℤ) * (p : ℤ) ^ k +
            (t.val : ℤ) ^ 2 * (p : ℤ) ^ (2 * k) := by dsimp only [d]; ring
      _ = -(c - 2 * (b.val : ℤ) * (t.val : ℤ)) * (p : ℤ) ^ k +
            (t.val : ℤ) ^ 2 * (p : ℤ) ^ (2 * k) := by rw [hc]; ring
      _ = (p : ℤ) ^ (k + 1) * (-q + (t.val : ℤ) ^ 2 * r) := by rw [hq, hr]; ring

/-- **Hensel lifting of unit nonresidues modulo $p^s$**: for an odd prime $p$, $s \ge 1$, and any
$x \in \mathbb{Z}/p^s\mathbb{Z}$, $x$ is a unit quadratic nonresidue modulo $p^s$ if and only if
its canonical reduction modulo $p$ is a unit quadratic nonresidue modulo $p$. -/
theorem isQuadNonresidue_iff_castHom_prime_pow {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (x : ZMod (p ^ s)) :
    x.IsQuadNonresidue ↔
      (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x).IsQuadNonresidue := by
  have hu := isUnit_iff_castHom_prime_pow hp hs x
  have hR := isQuadResidue_iff_castHom_prime_pow hp hp2 hs x
  simp only [isQuadNonresidue_iff, isQuadResidue_iff] at hR ⊢; tauto

/-- For an odd prime $p$, $s \ge 1$, and $a \in \mathbb{Z}$,
$a \bmod p^s \in R_{p^s} \iff a \bmod p \in R_p$. -/
theorem isQuadResidue_intCast_prime_pow_iff {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (a : ℤ) : (a : ZMod (p ^ s)).IsQuadResidue ↔ (a : ZMod p).IsQuadResidue := by
  rw [isQuadResidue_iff_castHom_prime_pow hp hp2 hs, map_intCast]

/-- For an odd prime $p$, $s \ge 1$, and $a \in \mathbb{Z}$,
$a \bmod p^s \in N_{p^s} \iff a \bmod p \in N_p$. -/
theorem isQuadNonresidue_intCast_prime_pow_iff {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (a : ℤ) : (a : ZMod (p ^ s)).IsQuadNonresidue ↔ (a : ZMod p).IsQuadNonresidue := by
  rw [isQuadNonresidue_iff_castHom_prime_pow hp hp2 hs, map_intCast]

/-- For an odd prime $p$, $s \ge 1$, and $n \in \mathbb{N}$,
$n \bmod p^s \in R_{p^s} \iff n \bmod p \in R_p$. -/
theorem isQuadResidue_natCast_prime_pow_iff {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (n : ℕ) : (n : ZMod (p ^ s)).IsQuadResidue ↔ (n : ZMod p).IsQuadResidue := by
  simpa using isQuadResidue_intCast_prime_pow_iff hp hp2 hs (n : ℤ)

/-- For an odd prime $p$, $s \ge 1$, and $n \in \mathbb{N}$,
$n \bmod p^s \in N_{p^s} \iff n \bmod p \in N_p$. -/
theorem isQuadNonresidue_natCast_prime_pow_iff {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (n : ℕ) : (n : ZMod (p ^ s)).IsQuadNonresidue ↔ (n : ZMod p).IsQuadNonresidue := by
  simpa using isQuadNonresidue_intCast_prime_pow_iff hp hp2 hs (n : ℤ)

/-- Membership in `ZMod.quadResidues (p ^ s)` ($p$ odd prime, $s \ge 1$) is equivalent to membership
of the modulo-$p$ reduction in `ZMod.quadResidues p`. -/
theorem mem_quadResidues_iff_castHom_prime_pow {p s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (z : ZMod (p ^ s)) :
    z ∈ quadResidues (p ^ s) ↔
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ∈ quadResidues p := by
  simp only [mem_quadResidues]; exact isQuadResidue_iff_castHom_prime_pow Fact.out hp2 hs z

/-- Membership in `ZMod.quadNonresidues (p ^ s)` ($p$ odd prime, $s \ge 1$) is equivalent to
membership of the modulo-$p$ reduction in `ZMod.quadNonresidues p`. -/
theorem mem_quadNonresidues_iff_castHom_prime_pow {p s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs : 1 ≤ s) (z : ZMod (p ^ s)) :
    z ∈ quadNonresidues (p ^ s) ↔
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ∈ quadNonresidues p := by
  simp only [mem_quadNonresidues]; exact isQuadNonresidue_iff_castHom_prime_pow Fact.out hp2 hs z

private lemma add_mul_lt_prime_pow {p k lam : ℕ} [NeZero p] (hk : 1 ≤ k) (x : ZMod p)
    (hlam : lam < p ^ (k - 1)) : x.val + p * lam < p ^ k := by
  calc x.val + p * lam < p + p * lam := Nat.add_lt_add_right x.val_lt _
    _ = p * (lam + 1) := by ring
    _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p hlam
    _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]

/-- Injectivity of $(x, \lambda) \mapsto \widetilde{x} + p\lambda \bmod p^k$ on
$(\mathbb{Z}/p\mathbb{Z}) \times \{0, \dots, p^{k - 1} - 1\}$ ($p \ne 0$, $k \ge 1$). -/
theorem injOn_prime_pow_add_lift {p k : ℕ} [NeZero p] (hk : 1 ≤ k) :
    Set.InjOn (fun z : ZMod p × ℕ ↦ ((z.1.val + p * z.2 : ℕ) : ZMod (p ^ k)))
      (Finset.univ ×ˢ Finset.range (p ^ (k - 1)) : Set (ZMod p × ℕ)) := by
  rintro ⟨x₁, lam₁⟩ h₁ ⟨x₂, lam₂⟩ h₂ heq
  simp only [Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
    Set.mem_Iio, true_and] at h₁ h₂
  have hval : x₁.val + p * lam₁ = x₂.val + p * lam₂ := by
    have hv := congr_arg ZMod.val heq
    rwa [val_natCast_of_lt (add_mul_lt_prime_pow hk x₁ h₁),
      val_natCast_of_lt (add_mul_lt_prime_pow hk x₂ h₂)] at hv
  have hx : x₁.val = x₂.val := by
    have hm := congr_arg (· % p) hval
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt x₁.val_lt, Nat.mod_eq_of_lt x₂.val_lt] at hm
  ext
  · exact val_injective p hx
  · rw [hx] at hval
    exact Nat.mul_left_cancel (NeZero.pos p) (Nat.add_left_cancel hval)

/-- Injectivity of $(x, \lambda) \mapsto \widetilde{x} + p\lambda \bmod p^k$ on
$R_p \times \{0, \dots, p^{k - 1} - 1\}$ ($p \ne 0$, $k \ge 1$). -/
theorem injOn_quadResidues_prime_pow_lift {p k : ℕ} [NeZero p] (hk : 1 ≤ k) :
    Set.InjOn (fun ⟨x, lam⟩ ↦ ((x.val + p * lam : ℕ) : ZMod (p ^ k)))
      ((quadResidues p ×ˢ Finset.range (p ^ (k - 1)) : Finset (ZMod p × ℕ)) : Set (ZMod p × ℕ)) :=
  (injOn_prime_pow_add_lift hk).mono fun _ hz ↦ by
    simp only [Finset.mem_coe, Finset.mem_product] at hz ⊢; exact ⟨Finset.mem_univ _, hz.2⟩

/-- Injectivity of $(x, \lambda) \mapsto \widetilde{x} + p\lambda \bmod p^k$ on
$N_p \times \{0, \dots, p^{k - 1} - 1\}$ ($p \ne 0$, $k \ge 1$). -/
theorem injOn_quadNonresidues_prime_pow_lift {p k : ℕ} [NeZero p] (hk : 1 ≤ k) :
    Set.InjOn (fun ⟨x, lam⟩ ↦ ((x.val + p * lam : ℕ) : ZMod (p ^ k)))
      ((quadNonresidues p ×ˢ Finset.range (p ^ (k - 1)) : Finset (ZMod p × ℕ)) :
        Set (ZMod p × ℕ)) :=
  (injOn_prime_pow_add_lift hk).mono fun _ hz ↦ by
    simp only [Finset.mem_coe, Finset.mem_product] at hz ⊢; exact ⟨Finset.mem_univ _, hz.2⟩

private lemma exists_lift_decomp_prime_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (y : ZMod (p ^ k)) :
    let x : ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) y
    y.val / p < p ^ (k - 1) ∧ ((x.val + p * (y.val / p) : ℕ) : ZMod (p ^ k)) = y := by
  intro x
  have hxval : x.val = y.val % p := by
    have hx_eq : x = (y.val : ZMod p) := by
      dsimp only [x]; conv_lhs => rw [← y.natCast_zmod_val, map_natCast]
    rw [hx_eq, val_natCast]
  refine ⟨?_, by rw [hxval, Nat.mod_add_div, natCast_zmod_val]⟩
  have hpk : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  exact Nat.div_lt_of_lt_mul (hpk.symm ▸ y.val_lt)

/-- Additive lift decomposition of $R_{p^k}$ ($p$ odd prime, $k \ge 1$) into lifts
$\widetilde{x} + p\lambda \bmod p^k$ for $x \in R_p$ and $0 \le \lambda < p^{k - 1}$. -/
theorem quadResidues_prime_pow_eq_image {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    quadResidues (p ^ k) =
      (quadResidues p ×ˢ Finset.range (p ^ (k - 1))).image
        (fun ⟨x, lam⟩ ↦ ((x.val + p * lam : ℕ) : ZMod (p ^ k))) := by
  have hp : p.Prime := Fact.out
  ext y
  simp only [mem_quadResidues, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨hlt, heq⟩ := exists_lift_decomp_prime_pow hk y
    exact ⟨_, y.val / p, ⟨(isQuadResidue_iff_castHom_prime_pow hp hp2 hk y).mp hy, hlt⟩, heq⟩
  · rintro ⟨x, lam, ⟨hx, -⟩, rfl⟩
    rw [isQuadResidue_natCast_prime_pow_iff hp hp2 hk]
    simpa [natCast_zmod_val] using hx

/-- Additive lift decomposition of $N_{p^k}$ ($p$ odd prime, $k \ge 1$) into lifts
$\widetilde{x} + p\lambda \bmod p^k$ for $x \in N_p$ and $0 \le \lambda < p^{k - 1}$. -/
theorem quadNonresidues_prime_pow_eq_image {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    quadNonresidues (p ^ k) =
      (quadNonresidues p ×ˢ Finset.range (p ^ (k - 1))).image
        (fun ⟨x, lam⟩ ↦ ((x.val + p * lam : ℕ) : ZMod (p ^ k))) := by
  have hp : p.Prime := Fact.out
  ext y
  simp only [mem_quadNonresidues, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨hlt, heq⟩ := exists_lift_decomp_prime_pow hk y
    exact ⟨_, y.val / p, ⟨(isQuadNonresidue_iff_castHom_prime_pow hp hp2 hk y).mp hy, hlt⟩, heq⟩
  · rintro ⟨x, lam, ⟨hx, -⟩, rfl⟩
    rw [isQuadNonresidue_natCast_prime_pow_iff hp hp2 hk]
    simpa [natCast_zmod_val] using hx

/-- Every odd prime $p$ admits a unit quadratic nonresidue in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_isQuadNonresidue_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ g : ZMod p, g.IsQuadNonresidue := by
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare ((ringChar_zmod_n p).substr hp2)
  exact ⟨g, isUnit_iff_ne_zero.mpr (by rintro rfl; exact hg IsSquare.zero), hg⟩

/-- For an odd prime $p$, unit quadratic residues and nonresidues in $\mathbb{Z}/p\mathbb{Z}$ have
equal cardinality. -/
theorem card_quadResidues_eq_card_quadNonresidues_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #(quadResidues p) = #(quadNonresidues p) := by
  obtain ⟨g, hg⟩ := exists_isQuadNonresidue_prime (p := p) hp2
  refine Finset.card_bij (fun x _ ↦ g * x)
    (fun _ hx ↦ mem_quadNonresidues.mpr (hg.mul_isQuadResidue (mem_quadResidues.mp hx)))
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hg.isUnit.ne_zero h) fun y hy ↦ ?_
  refine ⟨g⁻¹ * y, mem_quadResidues.mpr (hg.inv.mul_isQuadNonresidue (mem_quadNonresidues.mp hy)),
    ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ hg.isUnit.ne_zero, one_mul]

/-- For an odd prime $p$, $|R_p| = (p - 1)/2$. -/
theorem card_quadResidues_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #(quadResidues p) = (p - 1) / 2 := by
  have hsum := card_quadResidues_add_card_quadNonresidues p
  rw [← card_quadResidues_eq_card_quadNonresidues_prime hp2, Nat.totient_prime Fact.out] at hsum
  omega

/-- For an odd prime $p$, $|N_p| = (p - 1)/2$. -/
theorem card_quadNonresidues_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #(quadNonresidues p) = (p - 1) / 2 := by
  rw [← card_quadResidues_eq_card_quadNonresidues_prime hp2, card_quadResidues_prime hp2]

/-- For an odd prime $p$ and $k \ge 1$, $|R_{p^k}| = \frac{p - 1}{2} p^{k - 1}$. -/
theorem card_quadResidues_prime_pow_eq_mul {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    #(quadResidues (p ^ k)) = (p - 1) / 2 * p ^ (k - 1) := by
  rw [quadResidues_prime_pow_eq_image hp2 hk,
    Finset.card_image_of_injOn (injOn_quadResidues_prime_pow_lift hk),
    Finset.card_product, Finset.card_range, card_quadResidues_prime hp2]

/-- For an odd prime $p$ and $k \ge 1$, $|R_{p^k}| = \varphi(p^k)/2$. -/
theorem card_quadResidues_prime_pow {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    #(quadResidues (p ^ k)) = (p ^ k).totient / 2 := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd'.resolve_left hp2 with ⟨m, rfl⟩
  rw [card_quadResidues_prime_pow_eq_mul hp2 hk, Nat.totient_prime_pow hp (by omega)]
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub, Nat.mul_div_cancel_left _ zero_lt_two, mul_comm ((2 * m + 1) ^ (k - 1)),
    mul_assoc, Nat.mul_div_cancel_left _ zero_lt_two]

/-- For an odd prime $p$ and $k \ge 1$, $|N_{p^k}| = \frac{p - 1}{2} p^{k - 1}$. -/
theorem card_quadNonresidues_prime_pow_eq_mul {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    #(quadNonresidues (p ^ k)) = (p - 1) / 2 * p ^ (k - 1) := by
  rw [quadNonresidues_prime_pow_eq_image hp2 hk,
    Finset.card_image_of_injOn (injOn_quadNonresidues_prime_pow_lift hk),
    Finset.card_product, Finset.card_range, card_quadNonresidues_prime hp2]

/-- For an odd prime $p$ and $k \ge 1$, $|N_{p^k}| = \varphi(p^k)/2$. -/
theorem card_quadNonresidues_prime_pow {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    #(quadNonresidues (p ^ k)) = (p ^ k).totient / 2 := by
  rw [← card_quadResidues_prime_pow hp2 hk, card_quadResidues_prime_pow_eq_mul hp2 hk,
    card_quadNonresidues_prime_pow_eq_mul hp2 hk]

/-- For a prime $p \equiv 3 \pmod 4$ and $s \ge 1$, $-1 \in N_{p^s}$. -/
theorem isQuadNonresidue_neg_one_prime_pow {p s : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hs : 1 ≤ s) : (-1 : ZMod (p ^ s)).IsQuadNonresidue := by
  rw [isQuadNonresidue_iff_castHom_prime_pow Fact.out (by omega) hs, map_neg, map_one]
  exact isQuadNonresidue_neg_one_of_mod_four_eq_three hp4

/-- For a prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $x \in \mathbb{Z}/p^s\mathbb{Z}$,
$-x \in R_{p^s} \iff x \in N_{p^s}$. -/
theorem isQuadResidue_neg_iff_isQuadNonresidue_prime_pow {p s : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hs : 1 ≤ s) (x : ZMod (p ^ s)) :
    (-x).IsQuadResidue ↔ x.IsQuadNonresidue := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  rw [isQuadResidue_iff_castHom_prime_pow hp hp2 hs, map_neg,
    isQuadResidue_neg_iff_isQuadNonresidue hp4,
    ← isQuadNonresidue_iff_castHom_prime_pow hp hp2 hs]

private lemma chineseRemainder_add_mul_val {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : m₁.Coprime m₂) (x : ZMod m₂) (y : ZMod m₁) :
    ZMod.chineseRemainder hcop (m₁ * x.val + m₂ * y.val : ZMod (m₁ * m₂)) =
      ((m₂ : ZMod m₁) * y, (m₁ : ZMod m₂) * x) := by
  rw [map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast]
  ext <;> simp

/-- Injectivity of the Chinese Remainder Theorem sum-set map
$(x, y) \mapsto m_1 \widetilde{x} + m_2 \widetilde{y} \bmod (m_1 m_2)$ on
$(\mathbb{Z}/m_2\mathbb{Z})^\times \times (\mathbb{Z}/m_1\mathbb{Z})^\times$ for coprime nonzero
moduli $m_1, m_2$. -/
theorem injOn_unitFinset_crt_sum {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂) :
    Set.InjOn (fun ⟨x, y⟩ ↦ (m₁ * x.val + m₂ * y.val : ZMod (m₁ * m₂)))
      ((unitFinset m₂ ×ˢ unitFinset m₁ : Finset (ZMod m₂ × ZMod m₁)) :
        Set (ZMod m₂ × ZMod m₁)) := by
  rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
  have hcr := congr_arg (ZMod.chineseRemainder hcop) heq
  rw [chineseRemainder_add_mul_val, chineseRemainder_add_mul_val, Prod.mk.injEq] at hcr
  ext
  · exact ((isUnit_iff_coprime m₁ m₂).mpr hcop).mul_left_cancel hcr.2
  · exact ((isUnit_iff_coprime m₂ m₁).mpr hcop.symm).mul_left_cancel hcr.1

/-- **Chinese Remainder Theorem reduced-residue sum-set**: for coprime nonzero moduli $m_1, m_2$,
as $x$ runs over $(\mathbb{Z}/m_2\mathbb{Z})^\times$ and $y$ runs over
$(\mathbb{Z}/m_1\mathbb{Z})^\times$, the residues $m_1 \widetilde{x} + m_2 \widetilde{y} \bmod
(m_1 m_2)$ form the entire unit group $(\mathbb{Z}/(m_1 m_2)\mathbb{Z})^\times$. -/
theorem unitFinset_mul_eq_image_add {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂) :
    (unitFinset m₂ ×ˢ unitFinset m₁).image
      (fun ⟨x, y⟩ ↦ (m₁ * x.val + m₂ * y.val : ZMod (m₁ * m₂))) =
        unitFinset (m₁ * m₂) := by
  have hu₁ : IsUnit (m₂ : ZMod m₁) := (isUnit_iff_coprime m₂ m₁).mpr hcop.symm
  have hu₂ : IsUnit (m₁ : ZMod m₂) := (isUnit_iff_coprime m₁ m₂).mpr hcop
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product, mem_unitFinset, mem_unitFinset] at hxy
    rw [mem_unitFinset, ← isUnit_map_iff (ZMod.chineseRemainder hcop),
      chineseRemainder_add_mul_val, Prod.isUnit_iff]
    exact ⟨hu₁.mul hxy.2, hu₂.mul hxy.1⟩
  · rw [Finset.card_image_of_injOn (injOn_unitFinset_crt_sum hcop), Finset.card_product,
      card_unitFinset, card_unitFinset, card_unitFinset, Nat.totient_mul hcop, mul_comm]

/-- For coprime nonzero moduli $m_1, m_2$, the Chinese Remainder Theorem reduced-residue sum-set
has cardinality $\varphi(m_1)\varphi(m_2)$. -/
theorem card_unitFinset_mul_image_add {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂) :
    #((unitFinset m₂ ×ˢ unitFinset m₁).image
      (fun ⟨x, y⟩ ↦ (m₁ * x.val + m₂ * y.val : ZMod (m₁ * m₂)))) =
        m₁.totient * m₂.totient := by
  rw [unitFinset_mul_eq_image_add hcop, card_unitFinset, Nat.totient_mul hcop]

end HenselAndCRT

section GaussianQuadraticPeriods

/-- The **Gaussian quadratic residue period** $\mathscr{R}(\beta) = \sum_{r \in R_p}
\beta^{\widetilde{r}}$ associated with an element $\beta \in K$ of a commutative ring $K$ and a
nonzero modulus $p$. -/
def quadPeriodRes {K : Type*} [CommRing K] (p : ℕ) [NeZero p] (β : K) : K :=
  ∑ r ∈ quadResidues p, β ^ r.val

/-- The **Gaussian quadratic nonresidue period** $\mathscr{N}(\beta) = \sum_{n \in N_p}
\beta^{\widetilde{n}}$ associated with $\beta \in K$ and a nonzero modulus $p$. -/
def quadPeriodNonres {K : Type*} [CommRing K] (p : ℕ) [NeZero p] (β : K) : K :=
  ∑ n ∈ quadNonresidues p, β ^ n.val

/-- Definitional unfolding of `ZMod.quadPeriodRes`. -/
lemma quadPeriodRes_def {K : Type*} [CommRing K] (p : ℕ) [NeZero p] (β : K) :
    quadPeriodRes p β = ∑ r ∈ quadResidues p, β ^ r.val := by rfl

/-- Definitional unfolding of `ZMod.quadPeriodNonres`. -/
lemma quadPeriodNonres_def {K : Type*} [CommRing K] (p : ℕ) [NeZero p] (β : K) :
    quadPeriodNonres p β = ∑ n ∈ quadNonresidues p, β ^ n.val := by rfl

/-- At $\beta = 0$, `ZMod.quadPeriodRes p 0 = 0` when $\mathbb{Z}/p\mathbb{Z}$ is nontrivial. -/
@[simp, grind =]
theorem quadPeriodRes_zero {K : Type*} [CommRing K] (p : ℕ) [NeZero p] [Nontrivial (ZMod p)] :
    quadPeriodRes p (0 : K) = 0 := by
  rw [quadPeriodRes_def]
  refine Finset.sum_eq_zero fun x hx ↦ zero_pow fun hval ↦ ?_
  exact not_isQuadResidue_zero
    ((by rw [← x.natCast_zmod_val, hval, Nat.cast_zero] : x = 0) ▸ mem_quadResidues.mp hx)

/-- At $\beta = 0$, `ZMod.quadPeriodNonres p 0 = 0` for any nonzero modulus $p$. -/
@[simp, grind =]
theorem quadPeriodNonres_zero {K : Type*} [CommRing K] (p : ℕ) [NeZero p] :
    quadPeriodNonres p (0 : K) = 0 := by
  rw [quadPeriodNonres_def]
  refine Finset.sum_eq_zero fun x hx ↦ zero_pow fun hval ↦ ?_
  exact (mem_quadNonresidues.mp hx).not_isSquare
    ((by rw [← x.natCast_zmod_val, hval, Nat.cast_zero] : x = 0) ▸ IsSquare.zero)

/-- At $\beta = 1$, `ZMod.quadPeriodRes p 1` equals the cast of `#(quadResidues p)`. -/
@[simp, grind =]
theorem quadPeriodRes_one {K : Type*} [CommRing K] (p : ℕ) [NeZero p] :
    quadPeriodRes p (1 : K) = (#(quadResidues p) : K) := by simp [quadPeriodRes_def]

/-- At $\beta = 1$, `ZMod.quadPeriodNonres p 1` equals the cast of `#(quadNonresidues p)`. -/
@[simp, grind =]
theorem quadPeriodNonres_one {K : Type*} [CommRing K] (p : ℕ) [NeZero p] :
    quadPeriodNonres p (1 : K) = (#(quadNonresidues p) : K) := by simp [quadPeriodNonres_def]

/-- Ring homomorphisms commute with `ZMod.quadPeriodRes`. -/
theorem map_quadPeriodRes {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (p : ℕ)
    [NeZero p] (β : K) : f (quadPeriodRes p β) = quadPeriodRes p (f β) := by
  simp only [quadPeriodRes_def, map_sum, map_pow]

/-- Ring homomorphisms commute with `ZMod.quadPeriodNonres`. -/
theorem map_quadPeriodNonres {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (p : ℕ)
    [NeZero p] (β : K) : f (quadPeriodNonres p β) = quadPeriodNonres p (f β) := by
  simp only [quadPeriodNonres_def, map_sum, map_pow]

/-- When $\beta^p = 1$ in a commutative monoid, raising $\beta$ to the canonical representative of
$n \bmod p$ agrees with $\beta^n$ for all $n \in \mathbb{N}$. -/
theorem pow_val_natCast_eq_pow {K : Type*} [CommMonoid K] {p : ℕ} {β : K} (hβ : β ^ p = 1)
    (n : ℕ) : β ^ (n : ZMod p).val = β ^ n := by
  rw [val_natCast]; conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hβ, one_pow, mul_one]

/-- When $\beta^p = 1$ ($p \ne 0$), $(\beta^{\widetilde{a}})^{\widetilde{x}} =
\beta^{\widetilde{ax}}$ for all $a, x \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem pow_val_pow_val_eq {K : Type*} [CommMonoid K] {p : ℕ} [NeZero p] {β : K} (hβ : β ^ p = 1)
    (a x : ZMod p) : (β ^ a.val) ^ x.val = β ^ (a * x).val := by
  rw [← pow_mul, ← pow_val_natCast_eq_pow hβ (a.val * x.val), Nat.cast_mul,
    natCast_zmod_val, natCast_zmod_val]

/-- When $\beta^p = 1$ ($p \ne 0$), $\beta^{\widetilde{x}} \beta^{\widetilde{y}} =
\beta^{\widetilde{x + y}}$ for all $x, y \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem pow_val_mul_pow_val_eq {K : Type*} [CommMonoid K] {p : ℕ} [NeZero p] {β : K}
    (hβ : β ^ p = 1) (x y : ZMod p) : β ^ x.val * β ^ y.val = β ^ (x + y).val := by
  rw [← pow_add, ← pow_val_natCast_eq_pow hβ (x.val + y.val), Nat.cast_add,
    natCast_zmod_val, natCast_zmod_val]

/-- For any prime $p$ and any primitive $p$-th root of unity $\beta$ in an integral domain $K$, the
sum of the Gaussian quadratic periods satisfies $\mathscr{R}(\beta) + \mathscr{N}(\beta) = -1$. -/
theorem quadPeriodRes_add_quadPeriodNonres {K : Type*} [CommRing K] [IsDomain K] {p : ℕ}
    [Fact p.Prime] {β : K} (hβ : IsPrimitiveRoot β p) :
    quadPeriodRes p β + quadPeriodNonres p β = -1 := by
  have hp : p.Prime := Fact.out
  rw [quadPeriodRes_def, quadPeriodNonres_def,
    ← Finset.sum_union (disjoint_quadResidues_quadNonresidues p),
    quadResidues_union_quadNonresidues]
  have hunit : unitFinset p = Finset.univ.erase 0 := by
    ext x
    simp only [mem_unitFinset, isUnit_iff_ne_zero, Finset.mem_erase, Finset.mem_univ, and_true]
  rw [hunit]
  have htot :
      β ^ (0 : ZMod p).val + ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, β ^ x.val =
        ∑ i ∈ Finset.range p, β ^ i := by
    rw [Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun x ↦ β ^ x.val) (Finset.mem_univ (0 : ZMod p))]
    refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun x₁ _ x₂ _ h ↦ val_injective p h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    exact ⟨(i : ZMod p), Finset.mem_univ _, val_natCast_of_lt (Finset.mem_range.mp hi)⟩
  rw [hβ.geom_sum_eq_zero hp.one_lt, val_zero, pow_zero] at htot
  linear_combination htot

private lemma sum_pow_val_pow_val_eq_of_isUnit {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {β : K} (hβ : β ^ p = 1) {a : ZMod p} (ha : IsUnit a) {S T : Finset (ZMod p)}
    (hST : ∀ x ∈ S, a * x ∈ T) (hTS : ∀ y ∈ T, a⁻¹ * y ∈ S) :
    ∑ x ∈ S, (β ^ a.val) ^ x.val = ∑ y ∈ T, β ^ y.val :=
  Finset.sum_bij (fun x _ ↦ a * x) hST
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne_zero h)
    (fun y hy ↦ ⟨a⁻¹ * y, hTS y hy, by rw [← mul_assoc, mul_inv_cancel₀ ha.ne_zero, one_mul]⟩)
    (fun x _ ↦ pow_val_pow_val_eq hβ a x)

/-- Galois invariance of $\mathscr{R}(\beta)$ under unit quadratic residue exponents: for any prime
$p$, any primitive $p$-th root of unity $\beta \in K$, and any $a \in R_p$,
$\mathscr{R}(\beta^{\widetilde{a}}) = \mathscr{R}(\beta)$. -/
theorem quadPeriodRes_pow_of_mem_quadResidues {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {β : K} (hβ : IsPrimitiveRoot β p) {a : ZMod p} (ha : a ∈ quadResidues p) :
    quadPeriodRes p (β ^ a.val) = quadPeriodRes p β := by
  rw [quadPeriodRes_def, quadPeriodRes_def]
  exact sum_pow_val_pow_val_eq_of_isUnit hβ.pow_eq_one (mem_quadResidues.mp ha).isUnit
    (fun _ hx ↦ mem_quadResidues.mpr ((mem_quadResidues.mp ha).mul (mem_quadResidues.mp hx)))
    (fun _ hy ↦ mem_quadResidues.mpr ((mem_quadResidues.mp ha).inv.mul (mem_quadResidues.mp hy)))

/-- Galois invariance of $\mathscr{N}(\beta)$ under unit quadratic residue exponents: for any prime
$p$, any primitive $p$-th root of unity $\beta \in K$, and any $a \in R_p$,
$\mathscr{N}(\beta^{\widetilde{a}}) = \mathscr{N}(\beta)$. -/
theorem quadPeriodNonres_pow_of_mem_quadResidues {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {β : K} (hβ : IsPrimitiveRoot β p) {a : ZMod p} (ha : a ∈ quadResidues p) :
    quadPeriodNonres p (β ^ a.val) = quadPeriodNonres p β := by
  rw [quadPeriodNonres_def, quadPeriodNonres_def]
  exact sum_pow_val_pow_val_eq_of_isUnit hβ.pow_eq_one (mem_quadResidues.mp ha).isUnit
    (fun _ hx ↦ mem_quadNonresidues.mpr
      ((isQuadNonresidue_mul_iff_right (mem_quadResidues.mp ha)).mpr
        (mem_quadNonresidues.mp hx)))
    (fun _ hy ↦ mem_quadNonresidues.mpr
      ((isQuadNonresidue_mul_iff_right (mem_quadResidues.mp ha).inv).mpr
        (mem_quadNonresidues.mp hy)))

/-- Galois transposition of $\mathscr{R}(\beta)$ under unit quadratic nonresidue exponents: for any
prime $p$, any primitive $p$-th root of unity $\beta \in K$, and any $a \in N_p$,
$\mathscr{R}(\beta^{\widetilde{a}}) = \mathscr{N}(\beta)$. -/
theorem quadPeriodRes_pow_of_mem_quadNonresidues {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {β : K} (hβ : IsPrimitiveRoot β p) {a : ZMod p} (ha : a ∈ quadNonresidues p) :
    quadPeriodRes p (β ^ a.val) = quadPeriodNonres p β := by
  rw [quadPeriodRes_def, quadPeriodNonres_def]
  exact sum_pow_val_pow_val_eq_of_isUnit hβ.pow_eq_one (mem_quadNonresidues.mp ha).isUnit
    (fun _ hx ↦ mem_quadNonresidues.mpr
      ((mem_quadNonresidues.mp ha).mul_isQuadResidue (mem_quadResidues.mp hx)))
    (fun _ hy ↦ mem_quadResidues.mpr
      ((mem_quadNonresidues.mp ha).inv.mul_isQuadNonresidue (mem_quadNonresidues.mp hy)))

/-- Galois transposition of $\mathscr{N}(\beta)$ under unit quadratic nonresidue exponents: for any
prime $p$, any primitive $p$-th root of unity $\beta \in K$, and any $a \in N_p$,
$\mathscr{N}(\beta^{\widetilde{a}}) = \mathscr{R}(\beta)$. -/
theorem quadPeriodNonres_pow_of_mem_quadNonresidues {K : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] {β : K} (hβ : IsPrimitiveRoot β p) {a : ZMod p}
    (ha : a ∈ quadNonresidues p) :
    quadPeriodNonres p (β ^ a.val) = quadPeriodRes p β := by
  rw [quadPeriodNonres_def, quadPeriodRes_def]
  exact sum_pow_val_pow_val_eq_of_isUnit hβ.pow_eq_one (mem_quadNonresidues.mp ha).isUnit
    (fun _ hx ↦ mem_quadResidues.mpr
      ((mem_quadNonresidues.mp ha).mul_isQuadNonresidue (mem_quadNonresidues.mp hx)))
    (fun _ hy ↦ mem_quadNonresidues.mpr
      ((mem_quadNonresidues.mp ha).inv.mul_isQuadResidue (mem_quadResidues.mp hy)))

end GaussianQuadraticPeriods

end ZMod
