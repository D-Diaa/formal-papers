module

public import PaperLib.NumberTheory.Cyclotomic.QuadraticResidue

/-!
# Unit Root-of-Unity Sums, Prime-Power Period Trichotomies, and Coprime Factorization

For a nonzero modulus $m \in \mathbb{N}$ and an element $\zeta$ of a commutative ring $K$, this
module defines the unit root-of-unity sum
$\mathscr{U}_m(\zeta) = \sum_{y \in (\mathbb{Z}/m\mathbb{Z})^\times} \zeta^{\widetilde{y}}$ and
establishes:

1. **Prime-power unit sum difference and trichotomy**: for prime $q$ and $k \ge 1$,
   $\mathscr{U}_{q^k}(\zeta) = \sum_{y=0}^{q^k - 1} \zeta^y - \sum_{z=0}^{q^{k-1}-1} (\zeta^q)^z$,
   together with its three-way evaluation $(\varphi(q^k), -q^{k-1}, 0)$ over an integral domain when
   $\zeta^{q^k} = 1$ and divisibility criteria at powers $\zeta_0^u$ of a primitive $q^k$-th root.
2. **Prime-power Gaussian quadratic period factorization and trichotomies**: for an odd prime
   $p \ne 2$ and $k \ge 1$, $\mathscr{R}_{p^k}(\zeta) = \mathscr{R}_p(\zeta) \sum_{j=0}^{p^{k-1}-1}
   (\zeta^p)^j$ and $\mathscr{N}_{p^k}(\zeta) = \mathscr{N}_p(\zeta) \sum_{j=0}^{p^{k-1}-1}
   (\zeta^p)^j$, their integral-domain trichotomies when $\zeta^{p^k} = 1$, and Galois evaluations
   at $\zeta_0^{p^{k-1} w}$.
3. **Chinese Remainder Theorem sum-set factorization**: for coprime nonzero moduli $m_1, m_2$,
   $\Psi(x, y) = m_2 \widetilde{x} + m_1 \widetilde{y} \bmod (m_1 m_2)$ bijects $U_{m_1} \times
   U_{m_2}$ onto $U_{m_1 m_2}$, factoring
   $\sum_{z \in \Psi(S_1 \times S_2)} \alpha^{u\widetilde{z}}$
   and $\mathscr{U}_{m_1 m_2}(\alpha^u)$ whenever $\alpha^{m_1 m_2} = 1$.

## Main declarations

- `ZMod.unitRootSum`, `ZMod.unitRootSum_eq_quadPeriodRes_add_quadPeriodNonres`: unit root-of-unity
  sum $\mathscr{U}_m(\zeta)$ and its decomposition $\mathscr{R}_m(\zeta) + \mathscr{N}_m(\zeta)$.
- `ZMod.unitRootSum_prime_pow_eq_sub`, `ZMod.unitRootSum_prime_pow_eq_ite`,
  `ZMod.unitRootSum_prime_pow_pow_of_isPrimitiveRoot`: prime-power geometric difference, integral
  domain trichotomy, and primitive-root divisibility characterization.
- `ZMod.quadPeriodRes_prime_pow_eq_mul_geom_sum`,
  `ZMod.quadPeriodNonres_prime_pow_eq_mul_geom_sum`, `ZMod.quadPeriodRes_prime_pow_eq_ite`,
  `ZMod.quadPeriodNonres_prime_pow_eq_ite`,
  `ZMod.quadPeriodRes_prime_pow_of_isPrimitiveRoot_of_mem_quadResidues`,
  `ZMod.quadPeriodRes_prime_pow_of_isPrimitiveRoot_of_mem_quadNonresidues`: prime-power Gaussian
  period factorizations, trichotomies, and Galois evaluations.
- `ZMod.crtAddMap`, `ZMod.injOn_crtAddMap`, `ZMod.unitFinset_mul_eq_image_crtAddMap`,
  `ZMod.sum_image_crtAddMap_pow_mul_val`, `ZMod.unitRootSum_mul_pow`, `ZMod.unitRootSum_mul`:
  coprime Chinese Remainder map $\Psi$ and product factorizations.
-/

public section

open scoped Finset

namespace ZMod

section UnitRootSumDef

/-- The **unit root-of-unity sum** $\mathscr{U}_m(\zeta) =
\sum_{y \in (\mathbb{Z}/m\mathbb{Z})^\times} \zeta^{\widetilde{y}}$ associated with a nonzero
modulus $m \in \mathbb{N}$ and $\zeta \in K$ in a commutative ring $K$. -/
def unitRootSum {K : Type*} [CommRing K] (m : ℕ) [NeZero m] (ζ : K) : K :=
  ∑ y ∈ unitFinset m, ζ ^ y.val

/-- Unfolding identity for `ZMod.unitRootSum`. -/
lemma unitRootSum_def {K : Type*} [CommRing K] (m : ℕ) [NeZero m] (ζ : K) :
    unitRootSum m ζ = ∑ y ∈ unitFinset m, ζ ^ y.val := by rfl

/-- For $m \ne 0$ with nontrivial $\mathbb{Z}/m\mathbb{Z}$, $\mathscr{U}_m(0) = 0$. -/
@[simp, grind =]
theorem unitRootSum_zero {K : Type*} [CommRing K] (m : ℕ) [NeZero m] [Nontrivial (ZMod m)] :
    unitRootSum m (0 : K) = 0 := by
  rw [unitRootSum_def]
  refine Finset.sum_eq_zero fun y hy ↦ zero_pow fun hval ↦ ?_
  exact not_isUnit_zero
    ((by rw [← y.natCast_zmod_val, hval, Nat.cast_zero] : y = 0) ▸ mem_unitFinset.mp hy)

/-- Evaluating $\mathscr{U}_m$ at $1$ yields $\varphi(m)$. -/
@[simp, grind =]
theorem unitRootSum_one {K : Type*} [CommRing K] (m : ℕ) [NeZero m] :
    unitRootSum m (1 : K) = (m.totient : K) := by
  rw [unitRootSum_def, Finset.sum_congr rfl (fun _ _ ↦ one_pow _), Finset.sum_const,
    card_unitFinset, nsmul_eq_mul, mul_one]

/-- Ring homomorphisms commute with `ZMod.unitRootSum`. -/
theorem map_unitRootSum {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (m : ℕ) [NeZero m]
    (ζ : K) : f (unitRootSum m ζ) = unitRootSum m (f ζ) := by
  simp only [unitRootSum_def, map_sum, map_pow]

/-- For every nonzero modulus $m$ and $\zeta \in K$,
$\mathscr{U}_m(\zeta) = \mathscr{R}_m(\zeta) + \mathscr{N}_m(\zeta)$. -/
theorem unitRootSum_eq_quadPeriodRes_add_quadPeriodNonres {K : Type*} [CommRing K] (m : ℕ)
    [NeZero m] (ζ : K) :
    unitRootSum m ζ = quadPeriodRes m ζ + quadPeriodNonres m ζ := by
  rw [unitRootSum_def, quadPeriodRes_def, quadPeriodNonres_def,
    ← Finset.sum_union (disjoint_quadResidues_quadNonresidues m),
    quadResidues_union_quadNonresidues]

/-- Concrete witness in $\mathbb{Z}/7\mathbb{Z}$ at $m = 3$: $\mathscr{U}_3(2) = 2 + 4 = 6 = -1$. -/
theorem unitRootSum_three_zmod_seven_witness :
    unitRootSum 3 (2 : ZMod 7) = -1 := by
  have hu3 : unitFinset 3 = {1, 2} := by
    ext x
    rw [mem_unitFinset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x
    · exact ⟨fun h ↦ (not_isUnit_zero h).elim, fun h ↦ by rcases h with h | h <;> cases h⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isUnit_one⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ isQuadNonresidue_two_zmod_three.isUnit⟩
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rw [unitRootSum_def, hu3, Finset.sum_pair (by decide), val_one, hv2]
  decide

end UnitRootSumDef

section PrimePowerUnitRootSums

private lemma geom_sum_eq_ite_of_pow_eq_one {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    {ξ : K} (hξ : ξ ^ m = 1) [Decidable (ξ = 1)] :
    ∑ j ∈ Finset.range m, ξ ^ j = if ξ = 1 then (m : K) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · have hmul : (∑ j ∈ Finset.range m, ξ ^ j) * (ξ - 1) = 0 := by
      rw [geom_sum_mul, hξ, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

/-- For any prime $q$, integer $k \ge 1$, and $\zeta$ in a commutative ring $K$,
$\mathscr{U}_{q^k}(\zeta) = \sum_{y=0}^{q^k - 1} \zeta^y - \sum_{z=0}^{q^{k-1} - 1} (\zeta^q)^z$. -/
theorem unitRootSum_prime_pow_eq_sub {K : Type*} [CommRing K] {q k : ℕ} [NeZero (q ^ k)]
    (hq : q.Prime) (hk : 1 ≤ k) (ζ : K) :
    unitRootSum (q ^ k) ζ =
      (∑ y ∈ Finset.range (q ^ k), ζ ^ y) - ∑ z ∈ Finset.range (q ^ (k - 1)), (ζ ^ q) ^ z := by
  have hqk : q * q ^ (k - 1) = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let M : Finset ℕ := (Finset.range (q ^ (k - 1))).image (q * ·)
  let U : Finset ℕ := (Finset.range (q ^ k)).filter (fun y ↦ ¬ q ∣ y)
  have hdisj : Disjoint U M := by
    refine Finset.disjoint_left.mpr fun y hyU hyM ↦ ?_
    rcases Finset.mem_image.mp hyM with ⟨z, -, rfl⟩
    exact (Finset.mem_filter.mp hyU).2 (dvd_mul_right q z)
  have hunion : U ∪ M = Finset.range (q ^ k) := by
    ext y
    simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro (⟨hy, -⟩ | ⟨z, hz, rfl⟩)
      · exact hy
      · calc q * z < q * q ^ (k - 1) := Nat.mul_lt_mul_of_pos_left hz hq.pos
          _ = q ^ k := hqk
    · by_cases hdvd : q ∣ y
      · rcases hdvd with ⟨z, rfl⟩
        exact Or.inr ⟨z, Nat.lt_of_mul_lt_mul_left (hqk.symm ▸ hy), rfl⟩
      · exact Or.inl ⟨hy, hdvd⟩
  have hUsum : unitRootSum (q ^ k) ζ = ∑ y ∈ U, ζ ^ y := by
    rw [unitRootSum_def]
    refine Finset.sum_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ val_injective (q ^ k) h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_unitFinset] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩
      rw [← x.natCast_zmod_val, isUnit_natCast_iff_not_dvd_pow hq (by omega)] at hx
      exact hx
    · rcases Finset.mem_filter.mp hy with ⟨hy_lt, hndvd⟩
      have hlt : y < q ^ k := Finset.mem_range.mp hy_lt
      refine ⟨(y : ZMod (q ^ k)), mem_unitFinset.mpr ?_, val_natCast_of_lt hlt⟩
      exact (isUnit_natCast_iff_not_dvd_pow hq (by omega)).mpr hndvd
  have hMsum : ∑ y ∈ M, ζ ^ y = ∑ z ∈ Finset.range (q ^ (k - 1)), (ζ ^ q) ^ z := by
    rw [Finset.sum_image (fun z₁ _ z₂ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h)]
    exact Finset.sum_congr rfl fun z _ ↦ pow_mul ζ q z
  have htot : ∑ y ∈ U, ζ ^ y + ∑ y ∈ M, ζ ^ y = ∑ y ∈ Finset.range (q ^ k), ζ ^ y := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hUsum, ← hMsum]
  exact eq_sub_of_add_eq htot

/-- Over any commutative ring $K$, $\mathscr{U}_{q^k}(1) = \varphi(q^k)$. -/
theorem unitRootSum_prime_pow_of_eq_one {K : Type*} [CommRing K] {q k : ℕ} [NeZero (q ^ k)]
    {ζ : K} (h1 : ζ = 1) :
    unitRootSum (q ^ k) ζ = ((q ^ k).totient : K) := by
  subst h1
  exact unitRootSum_one (q ^ k)

/-- Over an integral domain $K$, for prime $q$ and $k \ge 1$, if $\zeta \ne 1$ and $\zeta^q = 1$,
then $\mathscr{U}_{q^k}(\zeta) = -q^{k - 1}$. -/
theorem unitRootSum_prime_pow_of_ne_one_of_pow_eq_one {K : Type*} [CommRing K] [IsDomain K]
    {q k : ℕ} [NeZero (q ^ k)] (hq : q.Prime) (hk : 1 ≤ k) {ζ : K} (hne1 : ζ ≠ 1)
    (hζq : ζ ^ q = 1) :
    unitRootSum (q ^ k) ζ = -((q ^ (k - 1) : ℕ) : K) := by
  classical
  have hζqk : ζ ^ (q ^ k) = 1 := by
    rw [← Nat.sub_add_cancel hk, pow_succ, pow_mul', hζq, one_pow]
  rw [unitRootSum_prime_pow_eq_sub hq hk ζ, geom_sum_eq_ite_of_pow_eq_one hζqk, hζq]
  simp [hne1]

/-- Over an integral domain $K$, for prime $q$ and $k \ge 1$, if $\zeta^{q^k} = 1$ and
$\zeta^q \ne 1$, then $\mathscr{U}_{q^k}(\zeta) = 0$. -/
theorem unitRootSum_prime_pow_of_pow_ne_one {K : Type*} [CommRing K] [IsDomain K]
    {q k : ℕ} [NeZero (q ^ k)] (hq : q.Prime) (hk : 1 ≤ k) {ζ : K} (hζqk : ζ ^ (q ^ k) = 1)
    (hζq : ζ ^ q ≠ 1) :
    unitRootSum (q ^ k) ζ = 0 := by
  classical
  have hne1 : ζ ≠ 1 := fun h1 ↦ hζq (by rw [h1, one_pow])
  have hpow : (ζ ^ q) ^ (q ^ (k - 1)) = 1 := by
    rwa [← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
  rw [unitRootSum_prime_pow_eq_sub hq hk ζ, geom_sum_eq_ite_of_pow_eq_one hζqk,
    geom_sum_eq_ite_of_pow_eq_one hpow]
  simp [hne1, hζq]

/-- **Prime-power unit root-of-unity sum trichotomy**: over an integral domain $K$, for prime $q$,
$k \ge 1$, and $\zeta \in K$ with $\zeta^{q^k} = 1$, $\mathscr{U}_{q^k}(\zeta)$ equals
$\varphi(q^k)$ if $\zeta = 1$, $-q^{k - 1}$ if $\zeta \ne 1$ and $\zeta^q = 1$, and $0$ if
$\zeta^q \ne 1$. -/
theorem unitRootSum_prime_pow_eq_ite {K : Type*} [CommRing K] [IsDomain K] {q k : ℕ}
    [NeZero (q ^ k)] (hq : q.Prime) (hk : 1 ≤ k) {ζ : K} (hζqk : ζ ^ (q ^ k) = 1)
    [Decidable (ζ = 1)] [Decidable (ζ ^ q = 1)] :
    unitRootSum (q ^ k) ζ =
      if ζ = 1 then ((q ^ k).totient : K)
      else if ζ ^ q = 1 then -((q ^ (k - 1) : ℕ) : K)
      else 0 := by
  split_ifs with h1 hq1
  · subst h1; exact unitRootSum_one (q ^ k)
  · exact unitRootSum_prime_pow_of_ne_one_of_pow_eq_one hq hk h1 hq1
  · exact unitRootSum_prime_pow_of_pow_ne_one hq hk hζqk hq1

private lemma pow_prime_eq_one_iff_dvd_pred {K : Type*} [CommMonoid K] {q k : ℕ} (hq : q.Prime)
    (hk : 1 ≤ k) {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ (q ^ k)) (u : ℕ) :
    (ζ₀ ^ u) ^ q = 1 ↔ q ^ (k - 1) ∣ u := by
  rw [← pow_mul, hζ₀.pow_eq_one_iff_dvd]
  have hqk : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hqk, mul_dvd_mul_iff_right hq.ne_zero]

/-- For a primitive $q^k$-th root of unity $\zeta_0$ and $q^k \mid u$,
$\mathscr{U}_{q^k}(\zeta_0^u) = \varphi(q^k)$. -/
theorem unitRootSum_prime_pow_pow_of_dvd {K : Type*} [CommRing K] {q k : ℕ} [NeZero (q ^ k)]
    {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ (q ^ k)) {u : ℕ} (hu : q ^ k ∣ u) :
    unitRootSum (q ^ k) (ζ₀ ^ u) = ((q ^ k).totient : K) := by
  rw [(hζ₀.pow_eq_one_iff_dvd u).mpr hu, unitRootSum_one]

/-- Over an integral domain $K$, for a primitive $q^k$-th root of unity $\zeta_0$ ($q$ prime,
$k \ge 1$) and $u \in \mathbb{N}$ with $q^{k - 1} \mid u$ and $q^k \nmid u$,
$\mathscr{U}_{q^k}(\zeta_0^u) = -q^{k - 1}$. -/
theorem unitRootSum_prime_pow_pow_of_dvd_pred_of_not_dvd {K : Type*} [CommRing K] [IsDomain K]
    {q k : ℕ} [NeZero (q ^ k)] (hq : q.Prime) (hk : 1 ≤ k) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (q ^ k)) {u : ℕ} (hu_pred : q ^ (k - 1) ∣ u) (hu : ¬ q ^ k ∣ u) :
    unitRootSum (q ^ k) (ζ₀ ^ u) = -((q ^ (k - 1) : ℕ) : K) :=
  unitRootSum_prime_pow_of_ne_one_of_pow_eq_one hq hk
    (mt (hζ₀.pow_eq_one_iff_dvd u).mp hu)
    ((pow_prime_eq_one_iff_dvd_pred hq hk hζ₀ u).mpr hu_pred)

/-- Over an integral domain $K$, for a primitive $q^k$-th root of unity $\zeta_0$ ($q$ prime,
$k \ge 1$) and $u \in \mathbb{N}$ with $q^{k - 1} \nmid u$, $\mathscr{U}_{q^k}(\zeta_0^u) = 0$. -/
theorem unitRootSum_prime_pow_pow_of_not_dvd_pred {K : Type*} [CommRing K] [IsDomain K]
    {q k : ℕ} [NeZero (q ^ k)] (hq : q.Prime) (hk : 1 ≤ k) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (q ^ k)) {u : ℕ} (hu_pred : ¬ q ^ (k - 1) ∣ u) :
    unitRootSum (q ^ k) (ζ₀ ^ u) = 0 :=
  unitRootSum_prime_pow_of_pow_ne_one hq hk
    (by rw [← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow])
    (mt (pow_prime_eq_one_iff_dvd_pred hq hk hζ₀ u).mp hu_pred)

/-- Divisibility trichotomy for $\mathscr{U}_{q^k}(\zeta_0^u)$ at powers of a primitive $q^k$-th
root of unity $\zeta_0$ over an integral domain. -/
theorem unitRootSum_prime_pow_pow_of_isPrimitiveRoot {K : Type*} [CommRing K] [IsDomain K]
    {q k : ℕ} [NeZero (q ^ k)] (hq : q.Prime) (hk : 1 ≤ k) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (q ^ k)) (u : ℕ) :
    unitRootSum (q ^ k) (ζ₀ ^ u) =
      if q ^ k ∣ u then ((q ^ k).totient : K)
      else if q ^ (k - 1) ∣ u then -((q ^ (k - 1) : ℕ) : K)
      else 0 := by
  split_ifs with h1 h2
  · exact unitRootSum_prime_pow_pow_of_dvd hζ₀ h1
  · exact unitRootSum_prime_pow_pow_of_dvd_pred_of_not_dvd hq hk hζ₀ h2 h1
  · exact unitRootSum_prime_pow_pow_of_not_dvd_pred hq hk hζ₀ h2

end PrimePowerUnitRootSums

section PrimePowerPeriodSums

private lemma add_mul_lt_prime_pow' {p k j : ℕ} [NeZero p] (hk : 1 ≤ k) (x : ZMod p)
    (hj : j < p ^ (k - 1)) : x.val + p * j < p ^ k := by
  calc x.val + p * j < p + p * j := Nat.add_lt_add_right x.val_lt _
    _ = p * (j + 1) := by ring
    _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p hj
    _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]

/-- For an odd prime $p \ne 2$, $k \ge 1$, and any $\zeta$ in a commutative ring $K$,
$\mathscr{R}_{p^k}(\zeta) = \mathscr{R}_p(\zeta) \sum_{j=0}^{p^{k - 1} - 1} (\zeta^p)^j$. -/
theorem quadPeriodRes_prime_pow_eq_mul_geom_sum {K : Type*} [CommRing K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) (ζ : K) :
    quadPeriodRes (p ^ k) ζ =
      quadPeriodRes p ζ * ∑ j ∈ Finset.range (p ^ (k - 1)), (ζ ^ p) ^ j := by
  rw [quadPeriodRes_def, quadResidues_prime_pow_eq_image hp2 hk,
    Finset.sum_image (injOn_quadResidues_prime_pow_lift hk), quadPeriodRes_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨x, j⟩ hxj ↦ ?_
  have hj : j < p ^ (k - 1) := Finset.mem_range.mp (Finset.mem_product.mp hxj).2
  rw [val_natCast_of_lt (add_mul_lt_prime_pow' hk x hj), pow_add, pow_mul]

/-- For an odd prime $p \ne 2$, $k \ge 1$, and any $\zeta$ in a commutative ring $K$,
$\mathscr{N}_{p^k}(\zeta) = \mathscr{N}_p(\zeta) \sum_{j=0}^{p^{k - 1} - 1} (\zeta^p)^j$. -/
theorem quadPeriodNonres_prime_pow_eq_mul_geom_sum {K : Type*} [CommRing K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) (ζ : K) :
    quadPeriodNonres (p ^ k) ζ =
      quadPeriodNonres p ζ * ∑ j ∈ Finset.range (p ^ (k - 1)), (ζ ^ p) ^ j := by
  rw [quadPeriodNonres_def, quadNonresidues_prime_pow_eq_image hp2 hk,
    Finset.sum_image (injOn_quadNonresidues_prime_pow_lift hk), quadPeriodNonres_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨x, j⟩ hxj ↦ ?_
  have hj : j < p ^ (k - 1) := Finset.mem_range.mp (Finset.mem_product.mp hxj).2
  rw [val_natCast_of_lt (add_mul_lt_prime_pow' hk x hj), pow_add, pow_mul]

/-- For an odd prime $p \ne 2$ and $k \ge 1$,
$\mathscr{R}_{p^k}(1) = (\varphi(p^k)/2) \cdot 1_K$. -/
theorem quadPeriodRes_prime_pow_of_eq_one {K : Type*} [CommRing K] {p k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (h1 : ζ = 1) :
    quadPeriodRes (p ^ k) ζ = (((p ^ k).totient / 2 : ℕ) : K) := by
  subst h1
  rw [quadPeriodRes_one, card_quadResidues_prime_pow hp2 hk]

/-- For an odd prime $p \ne 2$ and $k \ge 1$, if $\zeta^p = 1$, then
$\mathscr{R}_{p^k}(\zeta) = p^{k - 1} \mathscr{R}_p(\zeta)$. -/
theorem quadPeriodRes_prime_pow_of_ne_one_of_pow_eq_one {K : Type*} [CommRing K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (hζp : ζ ^ p = 1) :
    quadPeriodRes (p ^ k) ζ = ((p ^ (k - 1) : ℕ) : K) * quadPeriodRes p ζ := by
  rw [quadPeriodRes_prime_pow_eq_mul_geom_sum hp2 hk ζ, hζp]
  simp [mul_comm]

/-- Over an integral domain $K$, for an odd prime $p \ne 2$ and $k \ge 1$, if $\zeta^{p^k} = 1$
and $\zeta^p \ne 1$, then $\mathscr{R}_{p^k}(\zeta) = 0$. -/
theorem quadPeriodRes_prime_pow_of_pow_ne_one {K : Type*} [CommRing K] [IsDomain K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (hζpk : ζ ^ (p ^ k) = 1)
    (hζp : ζ ^ p ≠ 1) :
    quadPeriodRes (p ^ k) ζ = 0 := by
  classical
  have hpow : (ζ ^ p) ^ (p ^ (k - 1)) = 1 := by
    rwa [← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
  rw [quadPeriodRes_prime_pow_eq_mul_geom_sum hp2 hk ζ, geom_sum_eq_ite_of_pow_eq_one hpow]
  simp [hζp]

/-- **Prime-power Gaussian residue period trichotomy**: over an integral domain $K$, for an odd
prime $p \ne 2$, $k \ge 1$, and $\zeta \in K$ with $\zeta^{p^k} = 1$, $\mathscr{R}_{p^k}(\zeta)$
equals $\varphi(p^k)/2$ if $\zeta = 1$, $p^{k - 1}\mathscr{R}_p(\zeta)$ if $\zeta \ne 1$ and
$\zeta^p = 1$, and $0$ if $\zeta^p \ne 1$. -/
theorem quadPeriodRes_prime_pow_eq_ite {K : Type*} [CommRing K] [IsDomain K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (hζpk : ζ ^ (p ^ k) = 1)
    [Decidable (ζ = 1)] [Decidable (ζ ^ p = 1)] :
    quadPeriodRes (p ^ k) ζ =
      if ζ = 1 then (((p ^ k).totient / 2 : ℕ) : K)
      else if ζ ^ p = 1 then ((p ^ (k - 1) : ℕ) : K) * quadPeriodRes p ζ
      else 0 := by
  split_ifs with h1 hp1
  · exact quadPeriodRes_prime_pow_of_eq_one hp2 hk h1
  · exact quadPeriodRes_prime_pow_of_ne_one_of_pow_eq_one hp2 hk hp1
  · exact quadPeriodRes_prime_pow_of_pow_ne_one hp2 hk hζpk hp1

/-- For an odd prime $p \ne 2$ and $k \ge 1$,
$\mathscr{N}_{p^k}(1) = (\varphi(p^k)/2) \cdot 1_K$. -/
theorem quadPeriodNonres_prime_pow_of_eq_one {K : Type*} [CommRing K] {p k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (h1 : ζ = 1) :
    quadPeriodNonres (p ^ k) ζ = (((p ^ k).totient / 2 : ℕ) : K) := by
  subst h1
  rw [quadPeriodNonres_one, card_quadNonresidues_prime_pow hp2 hk]

/-- For an odd prime $p \ne 2$ and $k \ge 1$, if $\zeta^p = 1$, then
$\mathscr{N}_{p^k}(\zeta) = p^{k - 1} \mathscr{N}_p(\zeta)$. -/
theorem quadPeriodNonres_prime_pow_of_ne_one_of_pow_eq_one {K : Type*} [CommRing K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (hζp : ζ ^ p = 1) :
    quadPeriodNonres (p ^ k) ζ = ((p ^ (k - 1) : ℕ) : K) * quadPeriodNonres p ζ := by
  rw [quadPeriodNonres_prime_pow_eq_mul_geom_sum hp2 hk ζ, hζp]
  simp [mul_comm]

/-- Over an integral domain $K$, for an odd prime $p \ne 2$ and $k \ge 1$, if $\zeta^{p^k} = 1$
and $\zeta^p \ne 1$, then $\mathscr{N}_{p^k}(\zeta) = 0$. -/
theorem quadPeriodNonres_prime_pow_of_pow_ne_one {K : Type*} [CommRing K] [IsDomain K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (hζpk : ζ ^ (p ^ k) = 1)
    (hζp : ζ ^ p ≠ 1) :
    quadPeriodNonres (p ^ k) ζ = 0 := by
  classical
  have hpow : (ζ ^ p) ^ (p ^ (k - 1)) = 1 := by
    rwa [← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
  rw [quadPeriodNonres_prime_pow_eq_mul_geom_sum hp2 hk ζ, geom_sum_eq_ite_of_pow_eq_one hpow]
  simp [hζp]

/-- **Prime-power Gaussian nonresidue period trichotomy**: over an integral domain $K$, for an odd
prime $p \ne 2$, $k \ge 1$, and $\zeta \in K$ with $\zeta^{p^k} = 1$, $\mathscr{N}_{p^k}(\zeta)$
equals $\varphi(p^k)/2$ if $\zeta = 1$, $p^{k - 1}\mathscr{N}_p(\zeta)$ if $\zeta \ne 1$ and
$\zeta^p = 1$, and $0$ if $\zeta^p \ne 1$. -/
theorem quadPeriodNonres_prime_pow_eq_ite {K : Type*} [CommRing K] [IsDomain K] {p k : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ : K} (hζpk : ζ ^ (p ^ k) = 1)
    [Decidable (ζ = 1)] [Decidable (ζ ^ p = 1)] :
    quadPeriodNonres (p ^ k) ζ =
      if ζ = 1 then (((p ^ k).totient / 2 : ℕ) : K)
      else if ζ ^ p = 1 then ((p ^ (k - 1) : ℕ) : K) * quadPeriodNonres p ζ
      else 0 := by
  split_ifs with h1 hp1
  · exact quadPeriodNonres_prime_pow_of_eq_one hp2 hk h1
  · exact quadPeriodNonres_prime_pow_of_ne_one_of_pow_eq_one hp2 hk hp1
  · exact quadPeriodNonres_prime_pow_of_pow_ne_one hp2 hk hζpk hp1

private lemma isPrimitiveRoot_pow_prime_pow_pred {K : Type*} [CommMonoid K] {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ k)) :
    IsPrimitiveRoot (ζ₀ ^ (p ^ (k - 1))) p := by
  have hpk : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
  exact hζ₀.pow (pow_pos hp.pos k) hpk

/-- For an odd prime $p \ne 2$, $k \ge 1$, a primitive $p^k$-th root of unity $\zeta_0 \in K$, and
$w \in \mathbb{N}$ with $w \bmod p \in R_p$,
$\mathscr{R}_{p^k}(\zeta_0^{p^{k - 1} w}) = p^{k - 1}\mathscr{R}_p(\zeta_0^{p^{k - 1}})$. -/
theorem quadPeriodRes_prime_pow_of_isPrimitiveRoot_of_mem_quadResidues {K : Type*} [CommRing K]
    {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ k)) {w : ℕ} (hw : (w : ZMod p) ∈ quadResidues p) :
    quadPeriodRes (p ^ k) (ζ₀ ^ (p ^ (k - 1) * w)) =
      ((p ^ (k - 1) : ℕ) : K) * quadPeriodRes p (ζ₀ ^ (p ^ (k - 1))) := by
  have hβ : IsPrimitiveRoot (ζ₀ ^ (p ^ (k - 1))) p :=
    isPrimitiveRoot_pow_prime_pow_pred Fact.out hk hζ₀
  have hζp : (ζ₀ ^ (p ^ (k - 1) * w)) ^ p = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, hβ.pow_eq_one, one_pow]
  rw [quadPeriodRes_prime_pow_of_ne_one_of_pow_eq_one hp2 hk hζp, pow_mul,
    ← pow_val_natCast_eq_pow hβ.pow_eq_one w,
    quadPeriodRes_pow_of_mem_quadResidues hβ hw]

/-- For an odd prime $p \ne 2$, $k \ge 1$, a primitive $p^k$-th root of unity $\zeta_0 \in K$, and
$w \in \mathbb{N}$ with $w \bmod p \in N_p$,
$\mathscr{R}_{p^k}(\zeta_0^{p^{k - 1} w}) = p^{k - 1}\mathscr{N}_p(\zeta_0^{p^{k - 1}})$. -/
theorem quadPeriodRes_prime_pow_of_isPrimitiveRoot_of_mem_quadNonresidues {K : Type*} [CommRing K]
    {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ k)) {w : ℕ} (hw : (w : ZMod p) ∈ quadNonresidues p) :
    quadPeriodRes (p ^ k) (ζ₀ ^ (p ^ (k - 1) * w)) =
      ((p ^ (k - 1) : ℕ) : K) * quadPeriodNonres p (ζ₀ ^ (p ^ (k - 1))) := by
  have hβ : IsPrimitiveRoot (ζ₀ ^ (p ^ (k - 1))) p :=
    isPrimitiveRoot_pow_prime_pow_pred Fact.out hk hζ₀
  have hζp : (ζ₀ ^ (p ^ (k - 1) * w)) ^ p = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, hβ.pow_eq_one, one_pow]
  rw [quadPeriodRes_prime_pow_of_ne_one_of_pow_eq_one hp2 hk hζp, pow_mul,
    ← pow_val_natCast_eq_pow hβ.pow_eq_one w,
    quadPeriodRes_pow_of_mem_quadNonresidues hβ hw]

/-- For an odd prime $p \ne 2$, $k \ge 1$, a primitive $p^k$-th root of unity $\zeta_0 \in K$, and
$w \in \mathbb{N}$ with $w \bmod p \in R_p$,
$\mathscr{N}_{p^k}(\zeta_0^{p^{k - 1} w}) = p^{k - 1}\mathscr{N}_p(\zeta_0^{p^{k - 1}})$. -/
theorem quadPeriodNonres_prime_pow_of_isPrimitiveRoot_of_mem_quadResidues {K : Type*} [CommRing K]
    {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ k)) {w : ℕ} (hw : (w : ZMod p) ∈ quadResidues p) :
    quadPeriodNonres (p ^ k) (ζ₀ ^ (p ^ (k - 1) * w)) =
      ((p ^ (k - 1) : ℕ) : K) * quadPeriodNonres p (ζ₀ ^ (p ^ (k - 1))) := by
  have hβ : IsPrimitiveRoot (ζ₀ ^ (p ^ (k - 1))) p :=
    isPrimitiveRoot_pow_prime_pow_pred Fact.out hk hζ₀
  have hζp : (ζ₀ ^ (p ^ (k - 1) * w)) ^ p = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, hβ.pow_eq_one, one_pow]
  rw [quadPeriodNonres_prime_pow_of_ne_one_of_pow_eq_one hp2 hk hζp, pow_mul,
    ← pow_val_natCast_eq_pow hβ.pow_eq_one w,
    quadPeriodNonres_pow_of_mem_quadResidues hβ hw]

/-- For an odd prime $p \ne 2$, $k \ge 1$, a primitive $p^k$-th root of unity $\zeta_0 \in K$, and
$w \in \mathbb{N}$ with $w \bmod p \in N_p$,
$\mathscr{N}_{p^k}(\zeta_0^{p^{k - 1} w}) = p^{k - 1}\mathscr{R}_p(\zeta_0^{p^{k - 1}})$. -/
theorem quadPeriodNonres_prime_pow_of_isPrimitiveRoot_of_mem_quadNonresidues {K : Type*}
    [CommRing K] {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ k)) {w : ℕ} (hw : (w : ZMod p) ∈ quadNonresidues p) :
    quadPeriodNonres (p ^ k) (ζ₀ ^ (p ^ (k - 1) * w)) =
      ((p ^ (k - 1) : ℕ) : K) * quadPeriodRes p (ζ₀ ^ (p ^ (k - 1))) := by
  have hβ : IsPrimitiveRoot (ζ₀ ^ (p ^ (k - 1))) p :=
    isPrimitiveRoot_pow_prime_pow_pred Fact.out hk hζ₀
  have hζp : (ζ₀ ^ (p ^ (k - 1) * w)) ^ p = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, hβ.pow_eq_one, one_pow]
  rw [quadPeriodNonres_prime_pow_of_ne_one_of_pow_eq_one hp2 hk hζp, pow_mul,
    ← pow_val_natCast_eq_pow hβ.pow_eq_one w,
    quadPeriodNonres_pow_of_mem_quadNonresidues hβ hw]

end PrimePowerPeriodSums

section CoprimeFactorization

/-- The Chinese Remainder Theorem additive combination map
$\Psi_{m_1, m_2}(x, y) = m_2 \widetilde{x} + m_1 \widetilde{y} \bmod (m_1 m_2)$ on
$(\mathbb{Z}/m_1\mathbb{Z}) \times (\mathbb{Z}/m_2\mathbb{Z})$. -/
def crtAddMap (m₁ m₂ : ℕ) (xy : ZMod m₁ × ZMod m₂) : ZMod (m₁ * m₂) :=
  ((m₂ * xy.1.val + m₁ * xy.2.val : ℕ) : ZMod (m₁ * m₂))

/-- Unfolding identity for `ZMod.crtAddMap`. -/
lemma crtAddMap_def (m₁ m₂ : ℕ) (xy : ZMod m₁ × ZMod m₂) :
    crtAddMap m₁ m₂ xy = ((m₂ * xy.1.val + m₁ * xy.2.val : ℕ) : ZMod (m₁ * m₂)) := by rfl

/-- Evaluation of `ZMod.crtAddMap` on an explicit pair `(x, y)`. -/
@[simp, grind =]
lemma crtAddMap_apply (m₁ m₂ : ℕ) (x : ZMod m₁) (y : ZMod m₂) :
    crtAddMap m₁ m₂ (x, y) = ((m₂ * x.val + m₁ * y.val : ℕ) : ZMod (m₁ * m₂)) := by rfl

/-- Under `ZMod.chineseRemainder`, `ZMod.crtAddMap` sends `(x, y)` to `(m₂ * x, m₁ * y)`. -/
theorem chineseRemainder_crtAddMap {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : m₁.Coprime m₂) (x : ZMod m₁) (y : ZMod m₂) :
    ZMod.chineseRemainder hcop (crtAddMap m₁ m₂ (x, y)) =
      ((m₂ : ZMod m₁) * x, (m₁ : ZMod m₂) * y) := by
  rw [crtAddMap_apply, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  ext <;> simp

/-- For coprime nonzero moduli $m_1, m_2$, `ZMod.crtAddMap m₁ m₂` is globally injective on
$(\mathbb{Z}/m_1\mathbb{Z}) \times (\mathbb{Z}/m_2\mathbb{Z})$. -/
theorem injOn_crtAddMap {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂)
    (T : Set (ZMod m₁ × ZMod m₂)) :
    Set.InjOn (crtAddMap m₁ m₂) T := by
  rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
  have hcr := congr_arg (ZMod.chineseRemainder hcop) heq
  rw [chineseRemainder_crtAddMap, chineseRemainder_crtAddMap, Prod.mk.injEq] at hcr
  ext
  · exact ((isUnit_iff_coprime m₂ m₁).mpr hcop.symm).mul_left_cancel hcr.1
  · exact ((isUnit_iff_coprime m₁ m₂).mpr hcop).mul_left_cancel hcr.2

/-- Injectivity of `ZMod.crtAddMap m₁ m₂` on `ZMod.unitFinset m₁ ×ˢ ZMod.unitFinset m₂` for coprime
nonzero moduli $m_1, m_2$. -/
theorem injOn_unitFinset_crtAddMap {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂) :
    Set.InjOn (crtAddMap m₁ m₂)
      ((unitFinset m₁ ×ˢ unitFinset m₂ : Finset (ZMod m₁ × ZMod m₂)) :
        Set (ZMod m₁ × ZMod m₂)) :=
  injOn_crtAddMap hcop _

/-- For coprime nonzero moduli $m_1, m_2$, `ZMod.crtAddMap m₁ m₂` maps
`ZMod.unitFinset m₁ ×ˢ ZMod.unitFinset m₂` onto `ZMod.unitFinset (m₁ * m₂)`. -/
theorem unitFinset_mul_eq_image_crtAddMap {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : m₁.Coprime m₂) :
    (unitFinset m₁ ×ˢ unitFinset m₂).image (crtAddMap m₁ m₂) = unitFinset (m₁ * m₂) := by
  have hu₁ : IsUnit (m₂ : ZMod m₁) := (isUnit_iff_coprime m₂ m₁).mpr hcop.symm
  have hu₂ : IsUnit (m₁ : ZMod m₂) := (isUnit_iff_coprime m₁ m₂).mpr hcop
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product, mem_unitFinset, mem_unitFinset] at hxy
    rw [mem_unitFinset, ← isUnit_map_iff (ZMod.chineseRemainder hcop),
      chineseRemainder_crtAddMap, Prod.isUnit_iff]
    exact ⟨hu₁.mul hxy.1, hu₂.mul hxy.2⟩
  · rw [Finset.card_image_of_injOn (injOn_unitFinset_crtAddMap hcop), Finset.card_product,
      card_unitFinset, card_unitFinset, card_unitFinset, Nat.totient_mul hcop]

/-- **Chinese Remainder Theorem sum factorization**: for coprime nonzero moduli $m_1, m_2$, finite
sets $S_1 \subseteq \mathbb{Z}/m_1\mathbb{Z}$ and $S_2 \subseteq \mathbb{Z}/m_2\mathbb{Z}$,
$\alpha \in K$ with $\alpha^{m_1 m_2} = 1$, and $u \in \mathbb{N}$,
$\sum_{z \in \Psi(S_1 \times S_2)} \alpha^{u\widetilde{z}} =
\bigl(\sum_{x \in S_1} (\alpha^{u m_2})^{\widetilde{x}}\bigr)
\bigl(\sum_{y \in S_2} (\alpha^{u m_1})^{\widetilde{y}}\bigr)$. -/
theorem sum_image_crtAddMap_pow_mul_val {K : Type*} [CommRing K] {m₁ m₂ : ℕ} [NeZero m₁]
    [NeZero m₂] (hcop : m₁.Coprime m₂) (S₁ : Finset (ZMod m₁)) (S₂ : Finset (ZMod m₂))
    {α : K} (hα : α ^ (m₁ * m₂) = 1) (u : ℕ) :
    ∑ z ∈ (S₁ ×ˢ S₂).image (crtAddMap m₁ m₂), α ^ (u * z.val) =
      (∑ x ∈ S₁, (α ^ (u * m₂)) ^ x.val) * (∑ y ∈ S₂, (α ^ (u * m₁)) ^ y.val) := by
  rw [Finset.sum_image (injOn_crtAddMap hcop _), Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  have hpow : (α ^ u) ^ (m₁ * m₂) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα, one_pow]
  calc α ^ (u * (crtAddMap m₁ m₂ (x, y)).val)
      = (α ^ u) ^ (crtAddMap m₁ m₂ (x, y)).val := by rw [pow_mul]
    _ = (α ^ u) ^ (m₂ * x.val + m₁ * y.val) := pow_val_natCast_eq_pow hpow _
    _ = (α ^ (u * m₂)) ^ x.val * (α ^ (u * m₁)) ^ y.val := by
        rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2 <;> ring

/-- **Coprime factorization of `ZMod.unitRootSum`**: for coprime nonzero moduli $m_1, m_2$,
$\alpha \in K$ with $\alpha^{m_1 m_2} = 1$, and $u \in \mathbb{N}$,
$\mathscr{U}_{m_1 m_2}(\alpha^u) = \mathscr{U}_{m_1}(\alpha^{u m_2})\,
\mathscr{U}_{m_2}(\alpha^{u m_1})$. -/
theorem unitRootSum_mul_pow {K : Type*} [CommRing K] {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : m₁.Coprime m₂) {α : K} (hα : α ^ (m₁ * m₂) = 1) (u : ℕ) :
    unitRootSum (m₁ * m₂) (α ^ u) =
      unitRootSum m₁ (α ^ (u * m₂)) * unitRootSum m₂ (α ^ (u * m₁)) := by
  rw [unitRootSum_def, ← unitFinset_mul_eq_image_crtAddMap hcop]
  have hsum : ∑ z ∈ (unitFinset m₁ ×ˢ unitFinset m₂).image (crtAddMap m₁ m₂), (α ^ u) ^ z.val =
      ∑ z ∈ (unitFinset m₁ ×ˢ unitFinset m₂).image (crtAddMap m₁ m₂), α ^ (u * z.val) :=
    Finset.sum_congr rfl fun z _ ↦ (pow_mul α u z.val).symm
  rw [hsum, sum_image_crtAddMap_pow_mul_val hcop (unitFinset m₁) (unitFinset m₂) hα u,
    ← unitRootSum_def, ← unitRootSum_def]

/-- Specialization of `ZMod.unitRootSum_mul_pow` at $u = 1$: for coprime nonzero moduli $m_1, m_2$
and $\alpha \in K$ with $\alpha^{m_1 m_2} = 1$,
$\mathscr{U}_{m_1 m_2}(\alpha) = \mathscr{U}_{m_1}(\alpha^{m_2})
\mathscr{U}_{m_2}(\alpha^{m_1})$. -/
theorem unitRootSum_mul {K : Type*} [CommRing K] {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : m₁.Coprime m₂) {α : K} (hα : α ^ (m₁ * m₂) = 1) :
    unitRootSum (m₁ * m₂) α = unitRootSum m₁ (α ^ m₂) * unitRootSum m₂ (α ^ m₁) := by
  simpa using unitRootSum_mul_pow hcop hα 1

/-- Concrete prime-power witness in $\mathbb{Z}/19\mathbb{Z}$ at $q^k = 3^2 = 9$: $7 \in
\mathbb{Z}/19\mathbb{Z}$ satisfies $7^3 = 1$ and $7 \ne 1$, so $\mathscr{U}_9(7) = -3 = 16$. -/
theorem unitRootSum_nine_zmod_nineteen_witness :
    unitRootSum (3 ^ 2) (7 : ZMod 19) = -3 := by
  have hne1 : (7 : ZMod 19) ≠ 1 := by decide
  have hpow : (7 : ZMod 19) ^ 3 = 1 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact unitRootSum_prime_pow_of_ne_one_of_pow_eq_one Nat.prime_three (by decide) hne1 hpow

end CoprimeFactorization

end ZMod
