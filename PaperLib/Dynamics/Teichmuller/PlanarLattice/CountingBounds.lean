module

public import PaperLib.Dynamics.Teichmuller.PlanarLattice.Basic

/-!
# Nondegenerate Planar Lattice Decomposition and Covolume-One Counting Bounds

Building on `PaperLib.Dynamics.Teichmuller.PlanarLattice.Basic`, this module develops the
nondegenerate basis geometry (`planarBasisDet v₁ v₂ ≠ 0`), unique radial primitive decomposition,
systole lower bound, ball-intersection finiteness, covolume-$1$ short-vector collinearity and exact
primitive ball counts for radius $\varepsilon < 1$, the quantitative quadratic ball-count upper
bound for $R \ge 1$, and nontrivial Euclidean witnesses.

## Main declarations

- `Dynamics.planarLatticeVec_injective`, `Dynamics.zero_notMem_planarLatticePrim`,
  `Dynamics.planarLatticePrim_subset_planarLatticeAll`,
  `Dynamics.existsUnique_nat_smul_mem_planarLatticePrim`,
  `Dynamics.mem_planarLatticePrim_iff_forall_nat_smul`: coordinate injectivity, unique radial
  primitive factorization, and intrinsic divisor characterization of `Dynamics.planarLatticePrim`.
- `Dynamics.div_norm_add_norm_le_norm_of_mem_planarLatticeAll`,
  `Dynamics.norm_planarLatticeVec_sq_eq_add_div_sq`,
  `Dynamics.finite_planarLatticeSet_inter_closedBall`,
  `Dynamics.finite_planarLatticeAll_inter_closedBall`,
  `Dynamics.finite_planarLatticePrim_inter_closedBall`: explicit systole lower bound, orthogonal
  norm decomposition, and closed-ball finiteness.
- `Dynamics.eq_or_eq_neg_of_mem_planarLatticePrim_of_planarBasisDet_eq_zero`,
  `Dynamics.planarBasisDet_eq_zero_of_mem_planarLatticeSet_closedBall`,
  `Dynamics.ncard_planarLatticePrim_inter_closedBall_eq_two`,
  `Dynamics.ncard_planarLatticePrim_inter_closedBall_eq_zero`,
  `Dynamics.ncard_planarLatticePrim_inter_closedBall_of_lt_one`,
  `Dynamics.ncard_planarLatticeAll_inter_closedBall_le`: short-vector collinearity, exact primitive
  ball count `2` or `0` for `ε < 1`, and explicit quadratic upper bound
  `(4 + 2 * ‖v₁‖ + 2 / ‖v₁‖) * R ^ 2` for `R ≥ 1` on covolume-`1` bases.
- `Dynamics.exists_covolume_one_planarLattice_witness`,
  `Dynamics.exists_planarBasisDet_ne_one_witness`: nontrivial Euclidean witnesses.
-/

public section

open scoped RealInnerProductSpace

namespace Dynamics

/-! ### 1. Nondegenerate bases: injectivity, radial primitive decomposition, and ball finiteness -/

section NondegenerateBasis

variable {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}

/-- When `planarBasisDet v₁ v₂ ≠ 0`, the integer coordinate map `planarLatticeVec v₁ v₂` is
injective. -/
theorem planarLatticeVec_injective (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    Function.Injective (planarLatticeVec v₁ v₂) := fun _ _ hpq ↦ by
  rw [planarLatticeVec_def, planarLatticeVec_def] at hpq
  have h := (smul_add_smul_eq_iff_of_planarBasisDet_ne_zero hdet).mp hpq
  exact Prod.ext (Int.cast_injective h.1) (Int.cast_injective h.2)

/-- When `planarBasisDet v₁ v₂ ≠ 0`, `planarLatticeVec v₁ v₂ p = 0` holds if and only if
`p = (0, 0)`. -/
theorem planarLatticeVec_eq_zero_iff (hdet : planarBasisDet v₁ v₂ ≠ 0) {p : ℤ × ℤ} :
    planarLatticeVec v₁ v₂ p = 0 ↔ p = (0, 0) := by
  rw [← planarLatticeVec_zero_zero v₁ v₂]; exact (planarLatticeVec_injective hdet).eq_iff

/-- When `planarBasisDet v₁ v₂ ≠ 0`, `0` is not a primitive lattice vector. -/
theorem zero_notMem_planarLatticePrim (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ planarLatticePrim v₁ v₂ := fun hw ↦ by
  obtain ⟨p, hcop, hp⟩ := mem_planarLatticePrim_iff.mp hw
  rw [(planarLatticeVec_eq_zero_iff hdet).mp hp] at hcop; simp at hcop

/-- When `planarBasisDet v₁ v₂ ≠ 0`, every primitive lattice vector is a nonzero lattice vector. -/
theorem planarLatticePrim_subset_planarLatticeAll (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    planarLatticePrim v₁ v₂ ⊆ planarLatticeAll v₁ v₂ := fun _ hw ↦
  mem_planarLatticeAll_iff.mpr
    ⟨planarLatticePrim_subset_planarLatticeSet v₁ v₂ hw, fun h0 ↦
      zero_notMem_planarLatticePrim hdet (h0 ▸ hw)⟩

/-- When `planarBasisDet v₁ v₂ ≠ 0`, the first basis vector `v₁` belongs to
`planarLatticeAll v₁ v₂`. -/
theorem fst_mem_planarLatticeAll (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    v₁ ∈ planarLatticeAll v₁ v₂ :=
  planarLatticePrim_subset_planarLatticeAll hdet (fst_mem_planarLatticePrim v₁ v₂)

/-- When `planarBasisDet v₁ v₂ ≠ 0`, the second basis vector `v₂` belongs to
`planarLatticeAll v₁ v₂`. -/
theorem snd_mem_planarLatticeAll (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    v₂ ∈ planarLatticeAll v₁ v₂ :=
  planarLatticePrim_subset_planarLatticeAll hdet (snd_mem_planarLatticePrim v₁ v₂)

/-- Scaling a primitive lattice vector by a positive natural number `k ≥ 1` produces a nonzero
lattice vector when `planarBasisDet v₁ v₂ ≠ 0`. -/
theorem nat_smul_mem_planarLatticeAll_of_mem_planarLatticePrim
    (hdet : planarBasisDet v₁ v₂ ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ planarLatticePrim v₁ v₂) :
    (k : ℝ) • u ∈ planarLatticeAll v₁ v₂ := by
  obtain ⟨p, hcop, rfl⟩ := mem_planarLatticePrim_iff.mp hu
  rw [← planarLatticeVec_natCast_smul, mem_planarLatticeAll_iff]
  refine ⟨mem_planarLatticeSet_iff.mpr ⟨(k : ℤ) • p, rfl⟩, ?_⟩
  rw [ne_eq, planarLatticeVec_eq_zero_iff hdet]
  intro hzero
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hp0 : p = (0, 0) := Prod.ext
    ((mul_eq_zero.mp (congrArg Prod.fst hzero)).resolve_left hk0)
    ((mul_eq_zero.mp (congrArg Prod.snd hzero)).resolve_left hk0)
  rw [hp0] at hcop; simp at hcop

/-- Injectivity of radial scaling `(k, u) ↦ (k : ℝ) • u` on `{k ≥ 1} × planarLatticePrim v₁ v₂`
when `planarBasisDet v₁ v₂ ≠ 0`. -/
theorem nat_smul_planarLatticePrim_inj (hdet : planarBasisDet v₁ v₂ ≠ 0)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ planarLatticePrim v₁ v₂) (hu₂ : u₂ ∈ planarLatticePrim v₁ v₂)
    (heq : (k₁ : ℝ) • u₁ = (k₂ : ℝ) • u₂) :
    k₁ = k₂ ∧ u₁ = u₂ := by
  obtain ⟨p₁, hcop₁, hp₁_eq⟩ := mem_planarLatticePrim_iff.mp hu₁
  obtain ⟨p₂, hcop₂, hp₂_eq⟩ := mem_planarLatticePrim_iff.mp hu₂
  have hp : ((k₁ : ℤ) • p₁) = ((k₂ : ℤ) • p₂) := by
    apply planarLatticeVec_injective hdet
    rw [planarLatticeVec_natCast_smul, planarLatticeVec_natCast_smul, hp₁_eq, hp₂_eq, heq]
  have hp_fst : (k₁ : ℤ) * p₁.1 = (k₂ : ℤ) * p₂.1 := congrArg Prod.fst hp
  have hp_snd : (k₁ : ℤ) * p₁.2 = (k₂ : ℤ) * p₂.2 := congrArg Prod.snd hp
  have hgcd : k₁ = k₂ := by
    have hg1 : Int.gcd ((k₁ : ℤ) * p₁.1) ((k₁ : ℤ) * p₁.2) = k₁ := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast, hcop₁, mul_one]
    have hg2 : Int.gcd ((k₂ : ℤ) * p₂.1) ((k₂ : ℤ) * p₂.2) = k₂ := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast, hcop₂, mul_one]
    rw [← hg1, hp_fst, hp_snd, hg2]
  have hk2_ne : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  subst hgcd
  exact ⟨rfl, smul_right_injective _ hk2_ne heq⟩

/-- **Unique radial primitive decomposition**: when `planarBasisDet v₁ v₂ ≠ 0`, every nonzero
lattice vector `w ∈ planarLatticeAll v₁ v₂` factors uniquely as `(k : ℝ) • u` with `1 ≤ k`
(`k : ℕ`) and `u ∈ planarLatticePrim v₁ v₂`. -/
theorem existsUnique_nat_smul_mem_planarLatticePrim (hdet : planarBasisDet v₁ v₂ ≠ 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ planarLatticeAll v₁ v₂) :
    ∃! ku : ℕ × EuclideanSpace ℝ (Fin 2),
      (1 ≤ ku.1 ∧ ku.2 ∈ planarLatticePrim v₁ v₂) ∧ (ku.1 : ℝ) • ku.2 = w := by
  obtain ⟨hw_set, hw0⟩ := mem_planarLatticeAll_iff.mp hw
  obtain ⟨p, rfl⟩ := mem_planarLatticeSet_iff.mp hw_set
  have hp0 : p ≠ (0, 0) := fun hp ↦ hw0 (hp ▸ planarLatticeVec_zero_zero v₁ v₂)
  let k : ℕ := Int.gcd p.1 p.2
  have hk0 : k ≠ 0 := fun hk ↦
    hp0 (Prod.ext (Int.gcd_eq_zero_iff.mp hk).1 (Int.gcd_eq_zero_iff.mp hk).2)
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left p.1 p.2
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right p.1 p.2
  have hcop : Int.gcd a b = 1 := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) ?_
    calc
      k * Int.gcd a b = Int.gcd ((k : ℤ) * a) ((k : ℤ) * b) := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      _ = k * 1 := by rw [← ha, ← hb, mul_one]
  have hu : planarLatticeVec v₁ v₂ (a, b) ∈ planarLatticePrim v₁ v₂ :=
    mem_planarLatticePrim_iff.mpr ⟨(a, b), hcop, rfl⟩
  have hsmul : (k : ℝ) • planarLatticeVec v₁ v₂ (a, b) = planarLatticeVec v₁ v₂ p := by
    rw [← planarLatticeVec_natCast_smul]
    exact congrArg (planarLatticeVec v₁ v₂) (Prod.ext ha.symm hb.symm)
  refine ⟨(k, planarLatticeVec v₁ v₂ (a, b)), ⟨⟨hk1, hu⟩, hsmul⟩, ?_⟩
  rintro ⟨k', u'⟩ ⟨⟨hk', hu'⟩, hsmul'⟩
  obtain ⟨rfl, rfl⟩ :=
    nat_smul_planarLatticePrim_inj hdet hk' hk1 hu' hu (hsmul'.trans hsmul.symm)
  rfl

/-- Existential form of the radial primitive decomposition for `w ∈ planarLatticeAll v₁ v₂`. -/
theorem exists_nat_smul_mem_planarLatticePrim (hdet : planarBasisDet v₁ v₂ ≠ 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ planarLatticeAll v₁ v₂) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ u ∈ planarLatticePrim v₁ v₂, w = (k : ℝ) • u := by
  obtain ⟨⟨k, u⟩, ⟨⟨hk, hu⟩, hku⟩, -⟩ := existsUnique_nat_smul_mem_planarLatticePrim hdet hw
  exact ⟨k, hk, u, hu, hku.symm⟩

/-- Intrinsic lattice characterization of `planarLatticePrim` when `planarBasisDet v₁ v₂ ≠ 0`: a
vector is primitive if and only if it belongs to `planarLatticeAll v₁ v₂` and admits no proper
natural-number divisor inside `planarLatticeSet v₁ v₂`. -/
theorem mem_planarLatticePrim_iff_forall_nat_smul (hdet : planarBasisDet v₁ v₂ ≠ 0)
    {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ planarLatticePrim v₁ v₂ ↔
      w ∈ planarLatticeAll v₁ v₂ ∧
        ∀ (k : ℕ), ∀ u ∈ planarLatticeSet v₁ v₂, w = (k : ℝ) • u → k = 1 := by
  refine ⟨fun hw ↦ ⟨planarLatticePrim_subset_planarLatticeAll hdet hw, ?_⟩, fun ⟨hw, hdiv⟩ ↦ ?_⟩
  · intro k u hu hwk
    obtain ⟨q, rfl⟩ := mem_planarLatticeSet_iff.mp hu
    obtain ⟨p, hcop, rfl⟩ := mem_planarLatticePrim_iff.mp hw
    rw [← planarLatticeVec_natCast_smul] at hwk
    have hp := planarLatticeVec_injective hdet hwk
    have hk_dvd : k ∣ Int.gcd p.1 p.2 :=
      Int.dvd_gcd ⟨q.1, congrArg Prod.fst hp⟩ ⟨q.2, congrArg Prod.snd hp⟩
    rw [hcop] at hk_dvd
    exact Nat.dvd_one.mp hk_dvd
  · obtain ⟨k, _, u, hu, hwu⟩ := exists_nat_smul_mem_planarLatticePrim hdet hw
    have hk1 : k = 1 := hdiv k u (planarLatticePrim_subset_planarLatticeSet v₁ v₂ hu) hwu
    subst hk1; simpa [hwu] using hu

/-- Explicit systole lower bound: when `planarBasisDet v₁ v₂ ≠ 0`, every nonzero lattice vector
`w ∈ planarLatticeAll v₁ v₂` satisfies `|planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖) ≤ ‖w‖`. -/
theorem div_norm_add_norm_le_norm_of_mem_planarLatticeAll
    (hdet : planarBasisDet v₁ v₂ ≠ 0) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ planarLatticeAll v₁ v₂) :
    |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖) ≤ ‖w‖ := by
  have hv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr (ne_zero_left_of_planarBasisDet_ne_zero hdet)
  have hv₂ : 0 < ‖v₂‖ := norm_pos_iff.mpr (ne_zero_right_of_planarBasisDet_ne_zero hdet)
  rw [div_le_iff₀ (by positivity)]
  obtain ⟨hw_set, hw0⟩ := mem_planarLatticeAll_iff.mp hw
  obtain ⟨p, rfl⟩ := mem_planarLatticeSet_iff.mp hw_set
  have hp0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! hp
    have hpz : p = (0, 0) := Prod.ext hp.1 hp.2
    exact hw0 (hpz ▸ planarLatticeVec_zero_zero v₁ v₂)
  rcases hp0 with hp1 | hp2
  · have h1 : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hp1
    have hdet1 : |planarBasisDet v₁ v₂| ≤ ‖planarLatticeVec v₁ v₂ p‖ * ‖v₂‖ :=
      calc
        |planarBasisDet v₁ v₂| ≤ |(p.1 : ℝ)| * |planarBasisDet v₁ v₂| :=
          le_mul_of_one_le_left (abs_nonneg _) h1
        _ = |planarBasisDet (planarLatticeVec v₁ v₂ p) v₂| := by
          simp [planarLatticeVec_def, abs_mul]
        _ ≤ ‖planarLatticeVec v₁ v₂ p‖ * ‖v₂‖ := abs_planarBasisDet_le_mul_norm _ _
    nlinarith [norm_nonneg (planarLatticeVec v₁ v₂ p)]
  · have h2 : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hp2
    have hdet2 : |planarBasisDet v₁ v₂| ≤ ‖v₁‖ * ‖planarLatticeVec v₁ v₂ p‖ :=
      calc
        |planarBasisDet v₁ v₂| ≤ |(p.2 : ℝ)| * |planarBasisDet v₁ v₂| :=
          le_mul_of_one_le_left (abs_nonneg _) h2
        _ = |planarBasisDet v₁ (planarLatticeVec v₁ v₂ p)| := by
          simp [planarLatticeVec_def, abs_mul]
        _ ≤ ‖v₁‖ * ‖planarLatticeVec v₁ v₂ p‖ := abs_planarBasisDet_le_mul_norm _ _
    nlinarith [norm_nonneg (planarLatticeVec v₁ v₂ p)]

/-- Orthogonal norm decomposition of `planarLatticeVec v₁ v₂ p` along `v₁ ≠ 0`. -/
theorem norm_planarLatticeVec_sq_eq_add_div_sq (hv₁ : v₁ ≠ 0) (v₂ : EuclideanSpace ℝ (Fin 2))
    (p : ℤ × ℤ) :
    ‖planarLatticeVec v₁ v₂ p‖ ^ 2 =
      ((p.1 : ℝ) * ‖v₁‖ + (p.2 : ℝ) * (⟪v₁, v₂⟫ / ‖v₁‖)) ^ 2 +
        ((p.2 : ℝ) * planarBasisDet v₁ v₂ / ‖v₁‖) ^ 2 := by
  have hr : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.mpr hv₁
  have hlag := sq_planarBasisDet_add_sq_inner v₁ (planarLatticeVec v₁ v₂ p)
  have hdet : planarBasisDet v₁ (planarLatticeVec v₁ v₂ p) = (p.2 : ℝ) * planarBasisDet v₁ v₂ := by
    simp [planarLatticeVec_def]
  have hinner : ⟪v₁, planarLatticeVec v₁ v₂ p⟫ =
      (p.1 : ℝ) * ‖v₁‖ ^ 2 + (p.2 : ℝ) * ⟪v₁, v₂⟫ := by
    rw [planarLatticeVec_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [hdet, hinner] at hlag
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [← hlag]; field_simp [hr]; ring

private noncomputable def ballCoordFinset (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Finset (ℤ × ℤ) :=
  let N : ℕ := ⌊‖v₁‖ * R / |planarBasisDet v₁ v₂|⌋₊
  let M : ℕ := ⌊2 * R / ‖v₁‖⌋₊
  let c : ℤ → ℝ := fun n ↦ (n : ℝ) * ⟪v₁, v₂⟫ / ‖v₁‖ ^ 2
  let a : ℤ → ℤ := fun n ↦ ⌈-c n - R / ‖v₁‖⌉
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion fun n ↦
    (Finset.Icc (a n) (a n + (M : ℤ))).image fun m ↦ (m, n)

private theorem mem_ballCoordFinset_of_norm_le {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) {R : ℝ} (hR : 0 ≤ R) {p : ℤ × ℤ}
    (hnorm : ‖planarLatticeVec v₁ v₂ p‖ ≤ R) :
    p ∈ ballCoordFinset v₁ v₂ R := by
  rcases p with ⟨m, n⟩
  have hv₁ : v₁ ≠ 0 := ne_zero_left_of_planarBasisDet_ne_zero hdet
  have hr : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  have hd : 0 < |planarBasisDet v₁ v₂| := abs_pos.mpr hdet
  let N : ℕ := ⌊‖v₁‖ * R / |planarBasisDet v₁ v₂|⌋₊
  let M : ℕ := ⌊2 * R / ‖v₁‖⌋₊
  let c : ℤ → ℝ := fun k ↦ (k : ℝ) * ⟪v₁, v₂⟫ / ‖v₁‖ ^ 2
  let a : ℤ → ℤ := fun k ↦ ⌈-c k - R / ‖v₁‖⌉
  have hsq : ‖planarLatticeVec v₁ v₂ (m, n)‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [norm_planarLatticeVec_sq_eq_add_div_sq hv₁ v₂ (m, n)] at hsq
  have hn_sq : ((n : ℝ) * planarBasisDet v₁ v₂ / ‖v₁‖) ^ 2 ≤ R ^ 2 := by
    linarith [sq_nonneg ((m : ℝ) * ‖v₁‖ + (n : ℝ) * (⟪v₁, v₂⟫ / ‖v₁‖))]
  have hn_abs : |(n : ℝ)| ≤ ‖v₁‖ * R / |planarBasisDet v₁ v₂| := by
    have h1 : |(n : ℝ) * planarBasisDet v₁ v₂ / ‖v₁‖| ≤ R :=
      abs_le.mpr (abs_le_of_sq_le_sq' hn_sq hR)
    rw [abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr] at h1
    rwa [le_div_iff₀ hd, mul_comm ‖v₁‖ R]
  have hn_mem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    have hnat : n.natAbs ≤ N := Nat.le_floor <| by
      have hn_cast : (n.natAbs : ℝ) = |(n : ℝ)| := by simp [← Int.cast_abs]
      linarith
    have hint : |n| ≤ (N : ℤ) := by
      have : (n.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hnat
      rwa [Int.natCast_natAbs] at this
    exact Finset.mem_Icc.mpr (abs_le.mp hint)
  have hm_sq : ((m : ℝ) * ‖v₁‖ + (n : ℝ) * (⟪v₁, v₂⟫ / ‖v₁‖)) ^ 2 ≤ R ^ 2 := by
    linarith [sq_nonneg ((n : ℝ) * planarBasisDet v₁ v₂ / ‖v₁‖)]
  have hm_abs : |(m : ℝ) + c n| ≤ R / ‖v₁‖ := by
    have h1 : |(m : ℝ) * ‖v₁‖ + (n : ℝ) * (⟪v₁, v₂⟫ / ‖v₁‖)| ≤ R :=
      abs_le.mpr (abs_le_of_sq_le_sq' hm_sq hR)
    have h2 : ((m : ℝ) + c n) * ‖v₁‖ = (m : ℝ) * ‖v₁‖ + (n : ℝ) * (⟪v₁, v₂⟫ / ‖v₁‖) := by
      simp only [c]; field_simp [hr.ne']
    rw [← h2, abs_mul, abs_of_pos hr] at h1
    rwa [le_div_iff₀ hr]
  have hm_lo : -c n - R / ‖v₁‖ ≤ (m : ℝ) := by linarith [(abs_le.mp hm_abs).1]
  have hm_hi : (m : ℝ) ≤ -c n + R / ‖v₁‖ := by linarith [(abs_le.mp hm_abs).2]
  have ha_le : a n ≤ m := Int.ceil_le.mpr hm_lo
  have hm_sub : (m : ℝ) - (a n : ℝ) ≤ 2 * R / ‖v₁‖ := by
    have hceil : -c n - R / ‖v₁‖ ≤ (a n : ℝ) := Int.le_ceil (-c n - R / ‖v₁‖)
    have htwo : (-c n + R / ‖v₁‖) - (-c n - R / ‖v₁‖) = 2 * R / ‖v₁‖ := by ring
    linarith
  have hm_le : m ≤ a n + (M : ℤ) := by
    have hnonneg : 0 ≤ m - a n := sub_nonneg.mpr ha_le
    have hnat : (m - a n).natAbs ≤ M := Nat.le_floor <| by
      have h1 : ((m - a n).natAbs : ℤ) = m - a n := Int.ofNat_natAbs_of_nonneg hnonneg
      have habs : ((m - a n).natAbs : ℝ) = (m : ℝ) - (a n : ℝ) := by
        simpa using congrArg (Int.cast (R := ℝ)) h1
      linarith
    have hint : m - a n ≤ (M : ℤ) := by
      have : ((m - a n).natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hnat
      rwa [Int.ofNat_natAbs_of_nonneg hnonneg] at this
    omega
  simp only [ballCoordFinset, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨n, hn_mem, m, Finset.mem_Icc.mpr ⟨ha_le, hm_le⟩, rfl⟩

/-- When `planarBasisDet v₁ v₂ ≠ 0`, `planarLatticeSet v₁ v₂ ∩ Metric.closedBall 0 R` is finite for
every `R : ℝ`. -/
theorem finite_planarLatticeSet_inter_closedBall (hdet : planarBasisDet v₁ v₂ ≠ 0) (R : ℝ) :
    (planarLatticeSet v₁ v₂ ∩ Metric.closedBall 0 R).Finite := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Metric.closedBall_eq_empty.mpr hR]
  refine ((ballCoordFinset v₁ v₂ R).finite_toSet.image (planarLatticeVec v₁ v₂)).subset ?_
  intro w ⟨hw_set, hwR⟩
  obtain ⟨p, rfl⟩ := mem_planarLatticeSet_iff.mp hw_set
  exact ⟨p, mem_ballCoordFinset_of_norm_le hdet hR (by simpa using hwR), rfl⟩

/-- When `planarBasisDet v₁ v₂ ≠ 0`, `planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R` is finite for
every `R : ℝ`. -/
theorem finite_planarLatticeAll_inter_closedBall (hdet : planarBasisDet v₁ v₂ ≠ 0) (R : ℝ) :
    (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).Finite :=
  (finite_planarLatticeSet_inter_closedBall hdet R).subset <|
    Set.inter_subset_inter_left _ (planarLatticeAll_subset_planarLatticeSet v₁ v₂)

/-- When `planarBasisDet v₁ v₂ ≠ 0`, `planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 R` is finite
for every `R : ℝ`. -/
theorem finite_planarLatticePrim_inter_closedBall (hdet : planarBasisDet v₁ v₂ ≠ 0) (R : ℝ) :
    (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 R).Finite :=
  (finite_planarLatticeSet_inter_closedBall hdet R).subset <|
    Set.inter_subset_inter_left _ (planarLatticePrim_subset_planarLatticeSet v₁ v₂)

end NondegenerateBasis

/-! ### 2. Short-vector primitive count and quantitative ball-count bound for covolume `1` -/

section CovolumeOneBounds

variable {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}

private theorem int_prim_collinear {a b c d : ℤ} (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (h : a * d = b * c) : (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by
  have hac : a ∣ c := Int.dvd_of_dvd_mul_right_of_gcd_one ⟨d, by linarith⟩ hab
  have hca : c ∣ a := Int.dvd_of_dvd_mul_right_of_gcd_one ⟨b, by linarith⟩ hcd
  have hbd : b ∣ d :=
    Int.dvd_of_dvd_mul_right_of_gcd_one ⟨c, by linarith⟩ (Int.gcd_comm b a ▸ hab)
  have hdb : d ∣ b :=
    Int.dvd_of_dvd_mul_right_of_gcd_one ⟨a, by linarith⟩ (Int.gcd_comm d c ▸ hcd)
  have habs_ac : c.natAbs = a.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hca) (Int.natAbs_dvd_natAbs.mpr hac)
  have habs_bd : d.natAbs = b.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdb) (Int.natAbs_dvd_natAbs.mpr hbd)
  rcases Int.natAbs_eq_natAbs_iff.mp habs_ac with hca_eq | hca_neg
  · subst hca_eq
    rcases eq_or_ne c 0 with rfl | hc0
    · rcases Int.natAbs_eq_natAbs_iff.mp habs_bd with hdb_eq | hdb_neg
      · exact Or.inl ⟨rfl, hdb_eq⟩
      · exact Or.inr ⟨by simp, hdb_neg⟩
    · exact Or.inl ⟨rfl, mul_left_cancel₀ hc0 (h.trans (mul_comm b c))⟩
  · subst hca_neg
    rcases eq_or_ne a 0 with rfl | ha0
    · rcases Int.natAbs_eq_natAbs_iff.mp habs_bd with hdb_eq | hdb_neg
      · exact Or.inl ⟨by simp, hdb_eq⟩
      · exact Or.inr ⟨rfl, hdb_neg⟩
    · exact Or.inr ⟨rfl, mul_left_cancel₀ ha0 (by linarith)⟩

/-- Two collinear primitive vectors in a nondegenerate planar lattice agree up to sign. -/
theorem eq_or_eq_neg_of_mem_planarLatticePrim_of_planarBasisDet_eq_zero
    (hdet : planarBasisDet v₁ v₂ ≠ 0) {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ planarLatticePrim v₁ v₂) (hu₂ : u₂ ∈ planarLatticePrim v₁ v₂)
    (hcol : planarBasisDet u₁ u₂ = 0) :
    u₂ = u₁ ∨ u₂ = -u₁ := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_planarLatticePrim_iff.mp hu₁
  obtain ⟨⟨c, d⟩, hcd, rfl⟩ := mem_planarLatticePrim_iff.mp hu₂
  rw [planarBasisDet_planarLatticeVec, mul_eq_zero] at hcol
  have hint : a * d = b * c := sub_eq_zero.mp (Int.cast_eq_zero.mp (hcol.resolve_right hdet))
  rcases int_prim_collinear hab hcd hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (by rw [← planarLatticeVec_neg]; rfl)

/-- **Short-vector collinearity for covolume-`1` bases**: if `|planarBasisDet v₁ v₂| = 1` and
`0 < ε`, `ε < 1`, then any two lattice vectors `w₁, w₂ ∈ planarLatticeSet v₁ v₂` in the closed ball
`Metric.closedBall 0 ε` satisfy `planarBasisDet w₁ w₂ = 0`. -/
theorem planarBasisDet_eq_zero_of_mem_planarLatticeSet_closedBall
    (hdet : |planarBasisDet v₁ v₂| = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ planarLatticeSet v₁ v₂ ∩ Metric.closedBall 0 ε)
    (hw₂ : w₂ ∈ planarLatticeSet v₁ v₂ ∩ Metric.closedBall 0 ε) :
    planarBasisDet w₁ w₂ = 0 := by
  obtain ⟨p, rfl⟩ := mem_planarLatticeSet_iff.mp hw₁.1
  obtain ⟨q, rfl⟩ := mem_planarLatticeSet_iff.mp hw₂.1
  have hn1 : ‖planarLatticeVec v₁ v₂ p‖ ≤ ε := by simpa using hw₁.2
  have hn2 : ‖planarLatticeVec v₁ v₂ q‖ ≤ ε := by simpa using hw₂.2
  have habs : |((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ)| < 1 :=
    calc
      |((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ)|
          = |planarBasisDet (planarLatticeVec v₁ v₂ p) (planarLatticeVec v₁ v₂ q)| := by
            rw [planarBasisDet_planarLatticeVec, abs_mul, hdet, mul_one]
      _ ≤ ‖planarLatticeVec v₁ v₂ p‖ * ‖planarLatticeVec v₁ v₂ q‖ :=
            abs_planarBasisDet_le_mul_norm _ _
      _ ≤ ε * ε := mul_le_mul hn1 hn2 (norm_nonneg _) hε0.le
      _ < 1 * 1 := mul_lt_mul'' hε1 hε1 hε0.le hε0.le
      _ = 1 := one_mul 1
  have hint : p.1 * q.2 - p.2 * q.1 = 0 :=
    Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
  rw [planarBasisDet_planarLatticeVec, hint, Int.cast_zero, zero_mul]

/-- If a covolume-`1` planar lattice contains a nonzero vector of norm `≤ ε` with `0 < ε` and
`ε < 1`, then `planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε` has cardinality `2`. -/
theorem ncard_planarLatticePrim_inter_closedBall_eq_two
    (hdet : |planarBasisDet v₁ v₂| = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hex : ∃ w ∈ planarLatticeAll v₁ v₂, ‖w‖ ≤ ε) :
    (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε).ncard = 2 := by
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  obtain ⟨w, hw_all, hw_le⟩ := hex
  obtain ⟨k, hk1, u₀, hu₀, rfl⟩ := exists_nat_smul_mem_planarLatticePrim hdet_ne hw_all
  have hu₀_le : ‖u₀‖ ≤ ε := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hmul : ‖u₀‖ ≤ (k : ℝ) * ‖u₀‖ := le_mul_of_one_le_left (norm_nonneg u₀) hk_ge
    have hsmul_norm : ‖(k : ℝ) • u₀‖ = (k : ℝ) * ‖u₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hu₀_mem : u₀ ∈ planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε :=
    ⟨hu₀, by simpa using hu₀_le⟩
  have hset_eq : planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε = {u₀, -u₀} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu_prim, hu_ball⟩ ↦ ?_, ?_⟩
    · have hcol := planarBasisDet_eq_zero_of_mem_planarLatticeSet_closedBall hdet hε0 hε1
        ⟨planarLatticePrim_subset_planarLatticeSet v₁ v₂ hu₀, hu₀_mem.2⟩
        ⟨planarLatticePrim_subset_planarLatticeSet v₁ v₂ hu_prim, hu_ball⟩
      exact eq_or_eq_neg_of_mem_planarLatticePrim_of_planarBasisDet_eq_zero hdet_ne
        hu₀ hu_prim hcol
    · rintro (rfl | rfl)
      · exact hu₀_mem
      · exact ⟨neg_mem_planarLatticePrim_iff.mpr hu₀, by simpa using hu₀_le⟩
  have hne : u₀ ≠ -u₀ := fun hneg ↦ by
    have hu₀0 : u₀ = 0 := by
      ext i
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) hneg
      simp only [WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
      linarith
    exact zero_notMem_planarLatticePrim hdet_ne (hu₀0 ▸ hu₀)
  rw [hset_eq, Set.ncard_pair hne]

/-- If a nondegenerate planar lattice contains no nonzero vector of norm `≤ ε`, then
`planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε` has cardinality `0`. -/
theorem ncard_planarLatticePrim_inter_closedBall_eq_zero
    (hdet : planarBasisDet v₁ v₂ ≠ 0) {ε : ℝ}
    (hno : ¬ ∃ w ∈ planarLatticeAll v₁ v₂, ‖w‖ ≤ ε) :
    (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε).ncard = 0 := by
  push Not at hno
  have hempty : planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hu_prim
    exact not_le.mpr (hno u (planarLatticePrim_subset_planarLatticeAll hdet hu_prim))
  rw [hempty, Set.ncard_empty]

/-- **Short-vector primitive count for covolume-`1` bases**: if `|planarBasisDet v₁ v₂| = 1`,
`0 < ε`, and `ε < 1`, then `(planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε).ncard` equals `2`
if `∃ w ∈ planarLatticeAll v₁ v₂, ‖w‖ ≤ ε` and `0` otherwise. -/
theorem ncard_planarLatticePrim_inter_closedBall_of_lt_one
    (hdet : |planarBasisDet v₁ v₂| = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    [Decidable (∃ w ∈ planarLatticeAll v₁ v₂, ‖w‖ ≤ ε)] :
    (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 ε).ncard =
      if ∃ w ∈ planarLatticeAll v₁ v₂, ‖w‖ ≤ ε then 2 else 0 := by
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  split_ifs with hex
  · exact ncard_planarLatticePrim_inter_closedBall_eq_two hdet hε0 hε1 hex
  · exact ncard_planarLatticePrim_inter_closedBall_eq_zero hdet_ne hex

/-- **Quantitative ball-count upper bound**: for any covolume-`1` planar basis
(`|planarBasisDet v₁ v₂| = 1`) and any radius `R ≥ 1`,
`((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
  (4 + 2 * ‖v₁‖ + 2 / ‖v₁‖) * R ^ 2`. -/
theorem ncard_planarLatticeAll_inter_closedBall_le
    (hdet : |planarBasisDet v₁ v₂| = 1) {R : ℝ} (hR : 1 ≤ R) :
    ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
      (4 + 2 * ‖v₁‖ + 2 / ‖v₁‖) * R ^ 2 := by
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  have hv₁ : v₁ ≠ 0 := ne_zero_left_of_planarBasisDet_ne_zero hdet_ne
  have hr : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  have hR0 : 0 ≤ R := by linarith
  let N : ℕ := ⌊‖v₁‖ * R / |planarBasisDet v₁ v₂|⌋₊
  let M : ℕ := ⌊2 * R / ‖v₁‖⌋₊
  let c : ℤ → ℝ := fun n ↦ (n : ℝ) * ⟪v₁, v₂⟫ / ‖v₁‖ ^ 2
  let a : ℤ → ℤ := fun n ↦ ⌈-c n - R / ‖v₁‖⌉
  let S := ballCoordFinset v₁ v₂ R
  have h0_mem : ((0 : ℤ), (0 : ℤ)) ∈ S :=
    mem_ballCoordFinset_of_norm_le hdet_ne hR0 (by simpa using hR0)
  have hsub : planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R ⊆
      planarLatticeVec v₁ v₂ '' ((S.erase (0, 0) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro w ⟨hw_all, hw_ball⟩
    obtain ⟨hw_set, hw0⟩ := mem_planarLatticeAll_iff.mp hw_all
    obtain ⟨p, rfl⟩ := mem_planarLatticeSet_iff.mp hw_set
    have hpS : p ∈ S := mem_ballCoordFinset_of_norm_le hdet_ne hR0 (by simpa using hw_ball)
    have hp0 : p ≠ (0, 0) := fun hp ↦ hw0 (hp ▸ planarLatticeVec_zero_zero v₁ v₂)
    exact ⟨p, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hp0, hpS⟩), rfl⟩
  have hncard_nat : (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard ≤
      (2 * N + 1) * (M + 1) - 1 := by
    have h1 : (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard ≤
        (planarLatticeVec v₁ v₂ '' ((S.erase (0, 0) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).ncard :=
      Set.ncard_le_ncard hsub ((S.erase (0, 0)).finite_toSet.image _)
    have h2 :
        (planarLatticeVec v₁ v₂ '' ((S.erase (0, 0) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).ncard ≤
          (S.erase (0, 0)).card := by
      have himg := Set.ncard_image_le (f := planarLatticeVec v₁ v₂) (S.erase (0, 0)).finite_toSet
      rwa [Set.ncard_coe_finset] at himg
    have h3 : (S.erase (0, 0)).card = S.card - 1 := Finset.card_erase_of_mem h0_mem
    have hS_card : S.card ≤ (2 * N + 1) * (M + 1) := by
      dsimp only [S, ballCoordFinset]
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((Finset.Icc (a n) (a n + (M : ℤ))).image fun m ↦ (m, n)).card ≤ M + 1 := by
        intro n _
        refine Finset.card_image_le.trans ?_
        rw [Int.card_Icc]; omega
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
      have hcard_Icc : Int.toNat ((N : ℤ) + 1 - -(N : ℤ)) = 2 * N + 1 := by omega
      rw [hcard_Icc]
    omega
  have hpos_prod : 1 ≤ (2 * N + 1) * (M + 1) := by
    have : 1 ≤ 2 * N + 1 := by omega
    have : 1 ≤ M + 1 := by omega
    nlinarith
  have hcast_le : ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
      (2 * (N : ℝ) + 1) * ((M : ℝ) + 1) - 1 := by
    have hnat_real : (((2 * N + 1) * (M + 1) - 1 : ℕ) : ℝ) =
        (2 * (N : ℝ) + 1) * ((M : ℝ) + 1) - 1 := by
      rw [Nat.cast_sub hpos_prod]; push_cast; ring
    rw [← hnat_real]; exact_mod_cast hncard_nat
  have hN_le : (N : ℝ) ≤ ‖v₁‖ * R := by
    have hfl : (N : ℝ) ≤ ‖v₁‖ * R / |planarBasisDet v₁ v₂| := Nat.floor_le (by positivity)
    rwa [hdet, div_one] at hfl
  have hM_le : (M : ℝ) ≤ 2 * R / ‖v₁‖ := Nat.floor_le (by positivity)
  have hprod_le : (2 * (N : ℝ) + 1) * ((M : ℝ) + 1) - 1 ≤
      (2 * (‖v₁‖ * R) + 1) * (2 * R / ‖v₁‖ + 1) - 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) M]
  have hexpand : (2 * (‖v₁‖ * R) + 1) * (2 * R / ‖v₁‖ + 1) - 1 =
      4 * R ^ 2 + 2 * ‖v₁‖ * R + (2 / ‖v₁‖) * R := by
    field_simp [hr.ne']; ring
  have hR_sq : R ≤ R ^ 2 := by nlinarith
  have hdiv_nonneg : 0 ≤ 2 / ‖v₁‖ := by positivity
  calc
    ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ)
        ≤ (2 * (‖v₁‖ * R) + 1) * (2 * R / ‖v₁‖ + 1) - 1 := hcast_le.trans hprod_le
    _ = 4 * R ^ 2 + 2 * ‖v₁‖ * R + (2 / ‖v₁‖) * R := hexpand
    _ ≤ 4 * R ^ 2 + 2 * ‖v₁‖ * R ^ 2 + (2 / ‖v₁‖) * R ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hR_sq hr.le,
            mul_le_mul_of_nonneg_left hR_sq hdiv_nonneg]
    _ = (4 + 2 * ‖v₁‖ + 2 / ‖v₁‖) * R ^ 2 := by ring

end CovolumeOneBounds

/-! ### 3. Nontrivial Euclidean witnesses -/

section Witnesses

/-- Standard unit-square basis witness on `EuclideanSpace ℝ (Fin 2)` realizing covolume `1`, a
primitive lattice vector, and a non-primitive nonzero lattice vector. -/
theorem exists_covolume_one_planarLattice_witness :
    ∃ v₁ v₂ w_prim w_nonprim : EuclideanSpace ℝ (Fin 2),
      planarBasisDet v₁ v₂ = 1 ∧
      w_prim ∈ planarLatticePrim v₁ v₂ ∧
      w_nonprim ∈ planarLatticeAll v₁ v₂ ∧
      w_nonprim ∉ planarLatticePrim v₁ v₂ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hdet : planarBasisDet e₀ e₁ = 1 := by simp [planarBasisDet_def, e₀, e₁]
  have hdet_ne : planarBasisDet e₀ e₁ ≠ 0 := by rw [hdet]; exact one_ne_zero
  refine ⟨e₀, e₁, e₀, (2 : ℝ) • e₀, hdet, fst_mem_planarLatticePrim e₀ e₁,
    nat_smul_mem_planarLatticeAll_of_mem_planarLatticePrim hdet_ne (by norm_num)
      (fst_mem_planarLatticePrim e₀ e₁), ?_⟩
  intro hprim
  have hdiv := (mem_planarLatticePrim_iff_forall_nat_smul hdet_ne).mp hprim |>.2 2 e₀
    (fst_mem_planarLatticeSet e₀ e₁) (by norm_num)
  omega

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: nondegenerate planar basis whose unsigned
covolume is strictly greater than `1`. -/
theorem exists_planarBasisDet_ne_one_witness :
    ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      planarBasisDet v₁ v₂ ≠ 0 ∧ |planarBasisDet v₁ v₂| ≠ 1 := by
  refine ⟨(2 : ℝ) • EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_, ?_⟩
  · simp [planarBasisDet_def]
  · simp [planarBasisDet_def]

end Witnesses

end Dynamics
