module

public import PaperLib.Algebra.Algebra.FinitaryIncidence.Basic
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic

/-!
# Units of Finitary Incidence Algebras

Let $(X, \le)$ be an arbitrary partially ordered set and let $R$ be a semiring or associative
unital ring. This file develops the unit group $U(FI(X, R))$ of the finitary incidence algebra
`FinitaryIncidenceAlgebra R X`:

1. Over any semiring $R$, diagonal evaluation sends every unit $u \in U(FI(X, R))$ at $x \in X$ to
   a two-sided unit `unitDiag u x : Rˣ` with inverse entry `(↑u⁻¹) x x`, and `diagUnits` embeds
   `X → Rˣ` into `(FinitaryIncidenceAlgebra R X)ˣ`, characterizing invertible diagonal elements via
   `isUnit_diag_iff`.
2. Over any associative unital ring $R$, strict chains in $\mathrm{supp}_{<}(m; x, y)$ bound the
   nonvanishing powers of any zero-diagonal element $m \in FI(X, R)$ on $[x, y]$, yielding the
   **Khripchenko–Novikov unit criterion** (`isUnit_iff`): $f \in FI(X, R)$ is a two-sided unit if
   and only if $f(x, x)$ is a two-sided unit in $R$ for every $x \in X$.
3. On the non-locally-finite bounded poset `WithBot (WithTop (PaperLib.Order.AntichainPoset ℕ))`,
   the incidence space $I(X, \mathbb{Z})$ strictly contains $FI(X, \mathbb{Z})$ (`zeta ℤ` is not
   finitary) while $\delta + e_{\bot \top}$ is a two-sided unit in $FI(X, \mathbb{Z})$.

## Main declarations

- Diagonal units and inverse evaluation: `FinitaryIncidenceAlgebra.unitDiag`,
  `FinitaryIncidenceAlgebra.unitDiagMonoidHom`, `FinitaryIncidenceAlgebra.val_inv_units_apply_self`,
  `FinitaryIncidenceAlgebra.conj_units_apply_self`,
  `FinitaryIncidenceAlgebra.conj_units_apply_self_of_comm`,
  `FinitaryIncidenceAlgebra.diagUnits`, `FinitaryIncidenceAlgebra.diagUnitsMonoidHom`,
  `FinitaryIncidenceAlgebra.isUnit_diag_iff`.
- Local nilpotence and Khripchenko–Novikov unit criterion:
  `FinitaryIncidenceAlgebra.isUnit_one_sub_of_diag_eq_zero`,
  `FinitaryIncidenceAlgebra.isUnit_one_add_of_diag_eq_zero`,
  `FinitaryIncidenceAlgebra.isUnit_iff`.
- Non-locally-finite witness over `ℤ`:
  `FinitaryIncidenceAlgebra.infinite_Icc_bot_top_antichainPoset`,
  `FinitaryIncidenceAlgebra.not_locallyFiniteOrder_antichainPoset`,
  `FinitaryIncidenceAlgebra.exists_notMem_range_toIncidenceAlgebra_antichainPoset`,
  `FinitaryIncidenceAlgebra.not_surjective_toIncidenceAlgebra_antichainPoset`,
  `FinitaryIncidenceAlgebra.isUnit_one_add_stdUnit_bot_top_antichainPoset`.
-/

public section

open Function Set

namespace PaperLib

namespace FinitaryIncidenceAlgebra

/-! ### 1. Diagonal Units and Diagonal Inverse Evaluation -/

section UnitsSemiring

variable {R X : Type*} [Semiring R] [PartialOrder X]

/-- Right inverse relation for diagonal entries of a unit in `FinitaryIncidenceAlgebra R X`. -/
@[simp]
theorem val_units_mul_inv_apply_self (u : (FinitaryIncidenceAlgebra R X)ˣ) (x : X) :
    (u : FinitaryIncidenceAlgebra R X) x x * (↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x = 1 := by
  rw [← mul_apply_self, Units.mul_inv, one_apply_self]

/-- Left inverse relation for diagonal entries of a unit in `FinitaryIncidenceAlgebra R X`. -/
@[simp]
theorem val_inv_mul_units_apply_self (u : (FinitaryIncidenceAlgebra R X)ˣ) (x : X) :
    (↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x * (u : FinitaryIncidenceAlgebra R X) x x = 1 := by
  rw [← mul_apply_self, Units.inv_mul, one_apply_self]

/-- Pointwise diagonal unit $u(x, x) \in R^\times$ extracted from $u \in U(FI(X, R))$, with
inverse $(u^{-1})(x, x)$. -/
@[expose] noncomputable def unitDiag (u : (FinitaryIncidenceAlgebra R X)ˣ) (x : X) : Rˣ where
  val := (u : FinitaryIncidenceAlgebra R X) x x
  inv := (↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x
  val_inv := val_units_mul_inv_apply_self u x
  inv_val := val_inv_mul_units_apply_self u x

theorem unitDiag_def (u : (FinitaryIncidenceAlgebra R X)ˣ) (x : X) :
    unitDiag u x =
      ⟨(u : FinitaryIncidenceAlgebra R X) x x, (↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x,
        val_units_mul_inv_apply_self u x, val_inv_mul_units_apply_self u x⟩ := rfl

@[simp, grind =]
theorem val_unitDiag (u : (FinitaryIncidenceAlgebra R X)ˣ) (x : X) :
    (unitDiag u x : R) = (u : FinitaryIncidenceAlgebra R X) x x := rfl

@[simp, grind =]
theorem val_inv_unitDiag (u : (FinitaryIncidenceAlgebra R X)ˣ) (x : X) :
    (↑(unitDiag u x)⁻¹ : R) = (↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x := rfl

/-- Evaluation of a unit at a diagonal entry `(x, x)` bundled as a group homomorphism
`(FinitaryIncidenceAlgebra R X)ˣ →* Rˣ`. -/
@[expose] noncomputable def unitDiagMonoidHom (x : X) : (FinitaryIncidenceAlgebra R X)ˣ →* Rˣ where
  toFun u := unitDiag u x
  map_one' := Units.ext (one_apply_self x)
  map_mul' u v := Units.ext (mul_apply_self (u : FinitaryIncidenceAlgebra R X) v x)

theorem unitDiagMonoidHom_def (x : X) :
    (unitDiagMonoidHom x : (FinitaryIncidenceAlgebra R X)ˣ →* Rˣ) =
      { toFun := fun u ↦ unitDiag u x,
        map_one' := Units.ext (one_apply_self x),
        map_mul' := fun u v ↦ Units.ext (mul_apply_self (u : FinitaryIncidenceAlgebra R X) v x) } :=
  rfl

@[simp, grind =]
theorem unitDiagMonoidHom_apply (x : X) (u : (FinitaryIncidenceAlgebra R X)ˣ) :
    unitDiagMonoidHom x u = unitDiag u x := rfl

/-- Every diagonal entry `f x x` of a unit `f : FinitaryIncidenceAlgebra R X` is a unit in `R`. -/
theorem isUnit_apply_self {f : FinitaryIncidenceAlgebra R X} (hf : IsUnit f) (x : X) :
    IsUnit (f x x) := by
  rcases hf with ⟨u, rfl⟩
  exact (unitDiag u x).isUnit

/-- Over a division semiring (or field) `K`, the `(x, x)` entry of `u⁻¹` is `(u x x)⁻¹`. -/
@[simp]
theorem val_inv_units_apply_self {K : Type*} [DivisionSemiring K]
    (u : (FinitaryIncidenceAlgebra K X)ˣ) (x : X) :
    (↑u⁻¹ : FinitaryIncidenceAlgebra K X) x x = ((u : FinitaryIncidenceAlgebra K X) x x)⁻¹ :=
  Units.val_inv_eq_inv_val (unitDiag u x)

/-- Diagonal entry of a unit conjugate `u * f * u⁻¹` at `(x, x)`. -/
theorem conj_units_apply_self (u : (FinitaryIncidenceAlgebra R X)ˣ)
    (f : FinitaryIncidenceAlgebra R X) (x : X) :
    (↑u * f * ↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x =
      (u : FinitaryIncidenceAlgebra R X) x x * f x x *
        (↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x := by
  rw [mul_apply_self, mul_apply_self]

/-- Diagonal unit $\mathrm{diag}(d) \in U(FI(X, R))$ associated to a family of units
$d : X \to R^\times$. -/
@[expose] noncomputable def diagUnits (d : X → Rˣ) : (FinitaryIncidenceAlgebra R X)ˣ where
  val := diag fun x ↦ (d x : R)
  inv := diag fun x ↦ (↑(d x)⁻¹ : R)
  val_inv := by rw [diag_mul]; ext x y _; classical simp [one_def, diag_apply]
  inv_val := by rw [diag_mul]; ext x y _; classical simp [one_def, diag_apply]

theorem diagUnits_def (d : X → Rˣ) :
    diagUnits d =
      ⟨diag fun x ↦ (d x : R), diag fun x ↦ (↑(d x)⁻¹ : R),
        (diagUnits d).val_inv, (diagUnits d).inv_val⟩ := rfl

@[simp, grind =]
theorem val_diagUnits (d : X → Rˣ) :
    (diagUnits d : FinitaryIncidenceAlgebra R X) = diag fun x ↦ (d x : R) := rfl

@[simp, grind =]
theorem val_inv_diagUnits (d : X → Rˣ) :
    (↑(diagUnits d)⁻¹ : FinitaryIncidenceAlgebra R X) = diag fun x ↦ (↑(d x)⁻¹ : R) := rfl

/-- `diagUnits` bundled as a group homomorphism `(X → Rˣ) →* (FinitaryIncidenceAlgebra R X)ˣ`. -/
@[expose] noncomputable def diagUnitsMonoidHom : (X → Rˣ) →* (FinitaryIncidenceAlgebra R X)ˣ where
  toFun := diagUnits
  map_one' := Units.ext rfl
  map_mul' d₁ d₂ := Units.ext (diag_mul (fun x ↦ (d₁ x : R)) (fun x ↦ (d₂ x : R))).symm

theorem diagUnitsMonoidHom_def :
    (diagUnitsMonoidHom : (X → Rˣ) →* (FinitaryIncidenceAlgebra R X)ˣ) =
      { toFun := diagUnits, map_one' := Units.ext rfl,
        map_mul' := fun d₁ d₂ ↦
          Units.ext (diag_mul (fun x ↦ (d₁ x : R)) (fun x ↦ (d₂ x : R))).symm } := rfl

@[simp, grind =]
theorem diagUnitsMonoidHom_apply (d : X → Rˣ) :
    diagUnitsMonoidHom d = diagUnits d := rfl

/-- A diagonal element `diag d` is a unit in `FinitaryIncidenceAlgebra R X` iff `d x` is a unit
in `R` for every `x : X`. -/
@[grind =]
theorem isUnit_diag_iff {d : X → R} : IsUnit (diag d) ↔ ∀ x : X, IsUnit (d x) := by
  refine ⟨fun ⟨u, hu⟩ x ↦ ?_, fun h ↦ ?_⟩
  · have hux : (u : FinitaryIncidenceAlgebra R X) x x = d x := by
      simpa using congrArg (fun f : FinitaryIncidenceAlgebra R X ↦ f x x) hu
    exact hux ▸ (unitDiag u x).isUnit
  · refine ⟨diagUnits fun x ↦ (h x).unit, ?_⟩
    ext x y _
    classical simp [diag_apply]

end UnitsSemiring

/-- Over a commutative semiring, unit conjugation preserves every diagonal entry `(x, x)`. -/
theorem conj_units_apply_self_of_comm {R X : Type*} [CommSemiring R] [PartialOrder X]
    (u : (FinitaryIncidenceAlgebra R X)ˣ) (f : FinitaryIncidenceAlgebra R X) (x : X) :
    (↑u * f * ↑u⁻¹ : FinitaryIncidenceAlgebra R X) x x = f x x := by
  rw [conj_units_apply_self, mul_right_comm, val_units_mul_inv_apply_self, one_mul]

/-! ### 2. Local Nilpotence and the Khripchenko–Novikov Unit Criterion -/

section UnitsRing

variable {R X : Type*} [Ring R] [PartialOrder X]

private theorem exists_strictChain_of_pow_ne_zero {m : FinitaryIncidenceAlgebra R X}
    (hm : ∀ x : X, m x x = 0) :
    ∀ {k : ℕ} {u v : X}, (m ^ k) u v ≠ 0 →
      ∃ z : ℕ → X, z 0 = u ∧ z k = v ∧ ∀ i < k, z i < z (i + 1) ∧ m (z i) (z (i + 1)) ≠ 0
  | 0, u, v, hne => by
    have huv : u = v := by
      by_contra h
      exact hne (one_apply_of_ne h)
    exact ⟨fun _ ↦ u, rfl, huv, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, u, v, hne => by
    rw [pow_succ, mul_apply] at hne
    have hex : ∃ w : X, (m ^ k) u w * m w v ≠ 0 := by
      by_contra! hall
      exact hne (finsum_eq_zero_of_forall_eq_zero hall)
    obtain ⟨w, hmw⟩ := hex
    have hpow : (m ^ k) u w ≠ 0 := left_ne_zero_of_mul hmw
    have hstep : m w v ≠ 0 := right_ne_zero_of_mul hmw
    have hwv : w < v := lt_of_le_of_ne (m.le_of_ne_zero hstep) fun h ↦ hstep (h ▸ hm v)
    obtain ⟨z', hz0, hzk, hchain⟩ := exists_strictChain_of_pow_ne_zero hm hpow
    refine ⟨fun i ↦ if i ≤ k then z' i else v, by simp [hz0], by simp, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · simp only [hlt.le, ↓reduceIte, Nat.succ_le_of_lt hlt]
      exact hchain i hlt
    · simp only [le_rfl, ↓reduceIte, Nat.not_succ_le_self, hzk]
      exact ⟨hwv, hstep⟩

private theorem chain_lt_of_lt {z : ℕ → X} {k : ℕ} (h : ∀ i < k, z i < z (i + 1)) :
    ∀ {i j : ℕ}, i < j → j ≤ k → z i < z j := by
  intro i j hij hjk
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    have hstep : z j < z (j + 1) := h j (Nat.lt_of_succ_le hjk)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact (ih hlt (Nat.le_of_succ_le hjk)).trans hstep
    · exact hstep

private theorem chain_le_of_le {z : ℕ → X} {k : ℕ} (h : ∀ i < k, z i < z (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) : z i ≤ z j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (chain_lt_of_lt h hlt hjk).le

private theorem pow_eq_zero_and_mem_prod_of_diag_eq_zero {m : FinitaryIncidenceAlgebra R X}
    (hm : ∀ x : X, m x x = 0) {x y u v : X} (hxu : x ≤ u) (hvy : v ≤ y) {k : ℕ}
    (hne : (m ^ k) u v ≠ 0) :
    k ≤ (m.finite_offDiagSupport x y).toFinset.card ∧
      (1 ≤ k → (u, v) ∈ (Prod.fst '' m.offDiagSupport x y) ×ˢ
        (Prod.snd '' m.offDiagSupport x y)) := by
  classical
  obtain ⟨z, hz0, hzk, hchain⟩ := exists_strictChain_of_pow_ne_zero hm hne
  have hlt_chain : ∀ i < k, z i < z (i + 1) := fun i hi ↦ (hchain i hi).1
  have hmem : ∀ i : ℕ, (hi : i < k) → (z i, z (i + 1)) ∈ m.offDiagSupport x y := fun i hi ↦ by
    refine ⟨hxu.trans (hz0 ▸ chain_le_of_le hlt_chain (Nat.zero_le i) hi.le), (hchain i hi).1,
      (chain_le_of_le hlt_chain (Nat.succ_le_of_lt hi) le_rfl).trans (hzk ▸ hvy),
      (hchain i hi).2⟩
  let g : Fin k → (m.finite_offDiagSupport x y).toFinset :=
    fun i ↦ ⟨(z i.1, z (i.1 + 1)), (m.finite_offDiagSupport x y).mem_toFinset.mpr (hmem i.1 i.2)⟩
  have hinj : Injective g := by
    intro a b hab
    have hza : z a.1 = z b.1 := congrArg (fun p ↦ p.1.1) hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hza (chain_lt_of_lt hlt_chain hlt b.2.le).ne
    · exact Fin.ext heq
    · exact absurd hza.symm (chain_lt_of_lt hlt_chain hgt a.2.le).ne
  have hcard : k ≤ (m.finite_offDiagSupport x y).toFinset.card := by
    simpa using Fintype.card_le_of_injective g hinj
  refine ⟨hcard, fun hk ↦ ?_⟩
  have h0 : (u, z 1) ∈ m.offDiagSupport x y := hz0 ▸ hmem 0 hk
  have hlast : (z (k - 1), v) ∈ m.offDiagSupport x y := by
    have hk1 : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
    simpa [hsub, hzk] using hmem (k - 1) hk1
  exact ⟨⟨(u, z 1), h0, rfl⟩, ⟨(z (k - 1), v), hlast, rfl⟩⟩

private theorem one_sub_mul_geom_sum (m : FinitaryIncidenceAlgebra R X) :
    ∀ M : ℕ, (1 - m) * (∑ k ∈ Finset.range M, m ^ k) = 1 - m ^ M
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum m M, sub_mul, one_mul, ← pow_succ',
      sub_add_sub_cancel]

private theorem geom_sum_mul_one_sub (m : FinitaryIncidenceAlgebra R X) :
    ∀ M : ℕ, (∑ k ∈ Finset.range M, m ^ k) * (1 - m) = 1 - m ^ M
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub m M, mul_sub, mul_one, ← pow_succ,
      sub_add_sub_cancel]

private theorem sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → FinitaryIncidenceAlgebra R X) (u v : X) :
    (∑ i ∈ s, F i) u v = ∑ i ∈ s, F i u v :=
  map_sum (AddMonoidHom.mk' (fun f : FinitaryIncidenceAlgebra R X ↦ f u v) fun _ _ ↦ rfl) F s

/-- Every element `1 - m` with strictly zero diagonal (`∀ x, m x x = 0`) is a two-sided unit in
`FinitaryIncidenceAlgebra R X`, inverted on each interval by its terminating geometric series. -/
theorem isUnit_one_sub_of_diag_eq_zero {m : FinitaryIncidenceAlgebra R X}
    (hm : ∀ x : X, m x x = 0) : IsUnit (1 - m) := by
  let h : FinitaryIncidenceAlgebra R X :=
    { toFun x y := ∑ᶠ k : ℕ, (m ^ k) x y
      eq_zero_of_not_le' x y hxy :=
        finsum_eq_zero_of_forall_eq_zero fun k ↦ apply_eq_zero_of_not_le hxy (m ^ k)
      finite_offDiagSupport' x y := by
        refine (((m.finite_offDiagSupport x y).image Prod.fst).prod
          ((m.finite_offDiagSupport x y).image Prod.snd)).subset ?_
        rintro ⟨u, v⟩ ⟨hxu, huv, hvy, hne⟩
        have hne' : (∑ᶠ k : ℕ, (m ^ k) u v) ≠ 0 := hne
        have hex : ∃ k : ℕ, (m ^ k) u v ≠ 0 := by
          by_contra! hall
          exact hne' (finsum_eq_zero_of_forall_eq_zero hall)
        obtain ⟨k, hk⟩ := hex
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · exact absurd (one_apply_of_ne huv.ne) hk
          · exact Nat.succ_pos k
        exact (pow_eq_zero_and_mem_prod_of_diag_eq_zero hm hxu hvy hk).2 hk1 }
  have hh_eq : ∀ {x y u v : X}, x ≤ u → v ≤ y →
      h u v = ∑ k ∈ Finset.range ((m.finite_offDiagSupport x y).toFinset.card + 1),
        (m ^ k) u v := by
    intro x y u v hxu hvy
    change (∑ᶠ k : ℕ, (m ^ k) u v) = _
    refine finsum_eq_finsetSum_of_support_subset _ fun k hk ↦ ?_
    rw [mem_support] at hk
    rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
    exact (pow_eq_zero_and_mem_prod_of_diag_eq_zero hm hxu hvy hk).1
  refine ⟨⟨1 - m, h, ?_, ?_⟩, rfl⟩
  · ext x y _
    let N := (m.finite_offDiagSupport x y).toFinset.card
    let H : FinitaryIncidenceAlgebra R X := ∑ k ∈ Finset.range (N + 1), m ^ k
    have hmul : ((1 - m) * h) x y = ((1 - m) * H) x y := by
      simp only [mul_apply]
      refine finsum_congr fun z ↦ ?_
      by_cases hxz : x ≤ z
      · by_cases hzy : z ≤ y
        · rw [hh_eq hxz le_rfl, sum_apply]
        · simp [apply_eq_zero_of_not_le hzy h, apply_eq_zero_of_not_le hzy H]
      · simp [apply_eq_zero_of_not_le hxz (1 - m)]
    have hvanish : (m ^ (N + 1)) x y = 0 := by
      by_contra hne
      exact Nat.not_succ_le_self N
        (pow_eq_zero_and_mem_prod_of_diag_eq_zero hm le_rfl le_rfl hne).1
    rw [hmul, one_sub_mul_geom_sum, sub_apply, hvanish, sub_zero]
  · ext x y _
    let N := (m.finite_offDiagSupport x y).toFinset.card
    let H : FinitaryIncidenceAlgebra R X := ∑ k ∈ Finset.range (N + 1), m ^ k
    have hmul : (h * (1 - m)) x y = (H * (1 - m)) x y := by
      simp only [mul_apply]
      refine finsum_congr fun z ↦ ?_
      by_cases hxz : x ≤ z
      · by_cases hzy : z ≤ y
        · rw [hh_eq le_rfl hzy, sum_apply]
        · simp [apply_eq_zero_of_not_le hzy (1 - m)]
      · simp [apply_eq_zero_of_not_le hxz h, apply_eq_zero_of_not_le hxz H]
    have hvanish : (m ^ (N + 1)) x y = 0 := by
      by_contra hne
      exact Nat.not_succ_le_self N
        (pow_eq_zero_and_mem_prod_of_diag_eq_zero hm le_rfl le_rfl hne).1
    rw [hmul, geom_sum_mul_one_sub, sub_apply, hvanish, sub_zero]

/-- Every element `1 + m` with strictly zero diagonal (`∀ x, m x x = 0`) is a two-sided unit in
`FinitaryIncidenceAlgebra R X`. -/
theorem isUnit_one_add_of_diag_eq_zero {m : FinitaryIncidenceAlgebra R X}
    (hm : ∀ x : X, m x x = 0) : IsUnit (1 + m) := by
  have hsub : 1 + m = 1 - (-m) := (sub_neg_eq_add 1 m).symm
  rw [hsub]
  exact isUnit_one_sub_of_diag_eq_zero fun x ↦ by simp [hm x]

/-- **Khripchenko–Novikov Unit Criterion**: over any associative unital ring $R$ and any partially
ordered set $X$, an element $f \in FI(X, R)$ is a two-sided unit in $FI(X, R)$ if and only if
$f(x, x)$ is a two-sided unit in $R$ for every $x \in X$. -/
theorem isUnit_iff {f : FinitaryIncidenceAlgebra R X} :
    IsUnit f ↔ ∀ x : X, IsUnit (f x x) := by
  refine ⟨fun hf x ↦ isUnit_apply_self hf x, fun hf ↦ ?_⟩
  let u₀ : (FinitaryIncidenceAlgebra R X)ˣ := diagUnits fun x ↦ (hf x).unit
  let m : FinitaryIncidenceAlgebra R X := 1 - ↑u₀⁻¹ * f
  have hm_diag : ∀ x : X, m x x = 0 := fun x ↦ by
    simp only [m, sub_apply, one_apply_self]
    rw [val_inv_diagUnits, diag_mul_apply]
    have hinv : (↑(hf x).unit⁻¹ : R) * ((hf x).unit : R) = 1 := Units.inv_mul (hf x).unit
    rw [IsUnit.unit_spec (hf x)] at hinv
    rw [hinv, sub_self]
  have hfact : f = (u₀ : FinitaryIncidenceAlgebra R X) * (1 - m) := by
    have h1m : 1 - m = ↑u₀⁻¹ * f := sub_sub_cancel 1 _
    rw [h1m, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hfact]
  exact u₀.isUnit.mul (isUnit_one_sub_of_diag_eq_zero hm_diag)

end UnitsRing

/-! ### 3. Non-Locally-Finite Witness over `ℤ` -/

section NonLocallyFiniteWitness

/-- On the bounded poset `WithBot (WithTop (Order.AntichainPoset ℕ))`, the closed interval
`Set.Icc ⊥ ⊤` is infinite. -/
theorem infinite_Icc_bot_top_antichainPoset :
    (Set.Icc (⊥ : WithBot (WithTop (Order.AntichainPoset ℕ))) ⊤).Infinite := by
  let P := WithBot (WithTop (Order.AntichainPoset ℕ))
  let ι : ℕ → P := fun n ↦
    ((Order.AntichainPoset.ofDiscrete n : WithTop (Order.AntichainPoset ℕ)) : P)
  have hinj : Injective ι := fun a b hab ↦
    congrArg Order.AntichainPoset.toDiscrete (WithTop.coe_inj.mp (WithBot.coe_inj.mp hab))
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨_, rfl⟩
  exact ⟨bot_le, le_top⟩

/-- The bounded poset `WithBot (WithTop (Order.AntichainPoset ℕ))` is not locally finite. -/
theorem not_locallyFiniteOrder_antichainPoset :
    IsEmpty (LocallyFiniteOrder (WithBot (WithTop (Order.AntichainPoset ℕ)))) := by
  refine ⟨fun inst ↦ ?_⟩
  have hfin : (Set.Icc (⊥ : WithBot (WithTop (Order.AntichainPoset ℕ))) ⊤).Finite := by
    simpa only [Finset.coe_Icc] using (Finset.Icc ⊥ ⊤).finite_toSet
  exact infinite_Icc_bot_top_antichainPoset hfin

/-- On the non-locally-finite bounded poset `WithBot (WithTop (Order.AntichainPoset ℕ))`, the
incidence space $I(X, \mathbb{Z})$ strictly contains $FI(X, \mathbb{Z})$ (`toIncidenceAlgebra` is
not surjective). -/
theorem exists_notMem_range_toIncidenceAlgebra_antichainPoset :
    ∃ m : IncidenceAlgebra ℤ (WithBot (WithTop (Order.AntichainPoset ℕ))),
      m ∉ Set.range (toIncidenceAlgebra :
        FinitaryIncidenceAlgebra ℤ (WithBot (WithTop (Order.AntichainPoset ℕ))) →
          IncidenceAlgebra ℤ (WithBot (WithTop (Order.AntichainPoset ℕ)))) := by
  let P := WithBot (WithTop (Order.AntichainPoset ℕ))
  refine ⟨IncidenceAlgebra.zeta ℤ, ?_⟩
  rintro ⟨f, hf⟩
  let ι : ℕ → P × P := fun n ↦
    ((⊥ : P), ((Order.AntichainPoset.ofDiscrete n : WithTop (Order.AntichainPoset ℕ)) : P))
  have hinj : Injective ι := by
    intro a b hab
    have hcoe := congrArg Prod.snd hab
    have htop : (Order.AntichainPoset.ofDiscrete a : WithTop (Order.AntichainPoset ℕ)) =
        Order.AntichainPoset.ofDiscrete b := WithBot.coe_inj.mp hcoe
    have hdisc : Order.AntichainPoset.ofDiscrete a = Order.AntichainPoset.ofDiscrete b :=
      WithTop.coe_inj.mp htop
    exact congrArg Order.AntichainPoset.toDiscrete hdisc
  have hrange : Set.range ι ⊆ f.offDiagSupport ⊥ ⊤ := by
    rintro _ ⟨n, rfl⟩
    let xn : P := ((Order.AntichainPoset.ofDiscrete n : WithTop (Order.AntichainPoset ℕ)) : P)
    refine ⟨le_rfl, WithBot.bot_lt_coe _, le_top, ?_⟩
    have hval : f ⊥ xn = IncidenceAlgebra.zeta ℤ (⊥ : P) xn := by
      rw [← toIncidenceAlgebra_apply, hf]
    rw [hval, IncidenceAlgebra.zeta_of_le bot_le]
    exact one_ne_zero
  exact (Set.infinite_range_of_injective hinj).mono hrange (f.finite_offDiagSupport ⊥ ⊤)

/-- On `WithBot (WithTop (Order.AntichainPoset ℕ))`, `toIncidenceAlgebra` is not surjective over
`ℤ`. -/
theorem not_surjective_toIncidenceAlgebra_antichainPoset :
    ¬ Surjective (toIncidenceAlgebra :
      FinitaryIncidenceAlgebra ℤ (WithBot (WithTop (Order.AntichainPoset ℕ))) →
        IncidenceAlgebra ℤ (WithBot (WithTop (Order.AntichainPoset ℕ)))) := by
  intro hsurj
  obtain ⟨m, hm⟩ := exists_notMem_range_toIncidenceAlgebra_antichainPoset
  exact hm (hsurj m)

/-- On the non-locally-finite poset `WithBot (WithTop (Order.AntichainPoset ℕ))`, the element
$\delta + e_{\bot \top}$ is a two-sided unit in $FI(X, \mathbb{Z})$. -/
theorem isUnit_one_add_stdUnit_bot_top_antichainPoset :
    IsUnit (1 + stdUnit (⊥ : WithBot (WithTop (Order.AntichainPoset ℕ))) ⊤ :
      FinitaryIncidenceAlgebra ℤ (WithBot (WithTop (Order.AntichainPoset ℕ)))) := by
  let P := WithBot (WithTop (Order.AntichainPoset ℕ))
  rw [isUnit_iff]
  intro x
  have hbt : (⊥ : P) ≠ (⊤ : P) := WithBot.bot_ne_coe
  have hxx : (x, x) ≠ ((⊥ : P), (⊤ : P)) := by
    intro h
    exact hbt ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
  rw [add_apply, one_apply_self, stdUnit_apply_of_ne hxx, add_zero]
  exact isUnit_one

end NonLocallyFiniteWitness

end FinitaryIncidenceAlgebra

end PaperLib
