module

public import PaperLib.Combinatorics.IntegerTiling.SaturatingSet
public import PaperLib.Combinatorics.IntegerTiling.ScaleFiber

import PaperLib.Combinatorics.IntegerTiling.ArrayCoord

/-!
# Periodic Integer Tilings: Missing Joints, Fiber Assignments, and Two-Direction Rigidity

This module establishes the No Missing Joints lemma, the `IsFiberAssignment` interface and
fiber-partition equivalence, three-direction divisor coverage, and the three-prime two-direction
rigidity theorem for periodic integer tilings in $\mathbb{Z}/M\mathbb{Z}$:

1. **No Missing Joints (`ZMod.IsTiling.mem_of_forall_prime_exists_gcd_eq_div`)**: if
   $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), $B$ has no non-maximal divisor divisible by
   $D(M)$, and $x$ has a neighbor $a_p \in A$ at $\gcd(\mathrm{val}(x - a_p), M) = M / p$ for
   every prime $p \mid M$, then $x \in A$.
2. **Fiber Assignment Interface (`ZMod.IsFiberAssignment`,
   `ZMod.exists_isFiberAssignment_iff_partition`)**: predicate assigning a prime direction
   $\kappa(a) \mid M$ to each $a \in S$ so that the $M$-fibers $a + F_{\kappa(a)}$ lie in $S$
   with $\kappa$ constant on each fiber, equivalent to partitioning $S$ into pairwise disjoint
   $M$-fibers, and implying $\Phi_M(X) \mid S(X)$.
3. **Three-Direction Divisor Coverage & Two-Direction Rigidity
   (`ZMod.divSet_subset_divSet_of_three_disjoint_fibers`,
   `ZMod.IsTiling.card_image_le_two_of_isFiberAssignment`,
   `ZMod.IsTiling.exists_two_primes_fiber_union_of_grid`)**: when $\omega(M) \le 3$, any three
   pairwise disjoint $M$-fibers in distinct prime directions inside $S \cap \Lambda(x_0, D(M))$
   cover every divisor of $M$ divisible by $D(M)$ inside $\mathrm{Div}(S \cap \Lambda(x_0, D(M)))$.
   Consequently, in a tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with $\omega(M) \le 3$, any
   fiber assignment on $A \cap \Lambda(x_0, D(M))$ takes at most two prime directions.
4. **Concrete Witnesses on `ZMod 12`, `ZMod 30`, and `ZMod 60`**: positive and sharpness
   witnesses for No Missing Joints, three-direction non-tiling obstruction, non-1-fibered
   two-direction fiber assignments, and a nontrivial two-direction tiling witness.

## Main declarations

* `ZMod.mem_grid_topGridStep_iff_forall_plane`, `ZMod.topGridStep_dvd_gcd_of_forall_plane`,
  `ZMod.IsTiling.mem_of_forall_prime_exists_gcd_eq_div`: top-grid plane characterization and
  No Missing Joints.
* `ZMod.IsFiberAssignment`, `ZMod.isFiberAssignment_def`, `ZMod.isFiberAssignment_iff`,
  `ZMod.isFiberAssignment_empty`, `ZMod.IsFiberAssignment.mem_primeFactors`,
  `ZMod.IsFiberAssignment.vadd_stdFiber_subset`,
  `ZMod.IsFiberAssignment.eq_of_mem_vadd_stdFiber`,
  `ZMod.IsFiberAssignment.vadd_stdFiber_eq_or_disjoint`,
  `ZMod.IsFiberAssignment.disjoint_vadd_stdFiber_of_ne`,
  `ZMod.IsFiberAssignment.subset_filter_eq`, `ZMod.IsFiberAssignment.isTopFibered_filter`,
  `ZMod.IsFiberAssignment.cyclotomic_dvd_setMaskPoly`,
  `ZMod.exists_isFiberAssignment_iff_partition`: fiber assignment API and partition equivalence.
* `ZMod.mem_divSet_of_three_disjoint_fibers`,
  `ZMod.divSet_subset_divSet_of_three_disjoint_fibers`,
  `ZMod.IsTiling.card_image_le_two_of_isFiberAssignment`,
  `ZMod.IsTiling.exists_two_primes_fiber_union_of_grid`,
  `ZMod.IsTiling.div_prime_notMem_divSet_right_of_isFiberAssignment`: three-direction divisor
  coverage and two-direction rigidity.
* `ZMod.noMissingJoints_witness_and_sharpness_zmod_twelve`,
  `ZMod.three_disjoint_fibers_not_isTiling_zmod_thirty`,
  `ZMod.two_direction_non_one_fibered_zmod_thirty`,
  `ZMod.two_direction_fiber_union_witness_zmod_sixty`: concrete witnesses.
-/

@[expose] public section

open scoped Pointwise

namespace ZMod

/-! ### Top-Grid Plane Characterization and No Missing Joints -/

section NoMissingJoints

variable {M : ℕ}

private lemma prod_nat_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hcop : (s : Set ℕ).Pairwise fun p q ↦ (f p).Coprime (f q))
    (hdvd : ∀ p ∈ s, f p ∣ n) : (∏ p ∈ s, f p) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ p ∈ s, f p) :=
      Nat.Coprime.prod_right fun p hp ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp) fun h ↦ ha (h ▸ hp)
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))

private lemma topGridStep_eq_prod_primeFactors [NeZero M] :
    topGridStep M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p - 1) := by
  set P : ℕ := ∏ p ∈ M.primeFactors, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hmul : (∏ p ∈ M.primeFactors, p ^ (M.factorization p - 1)) * P = M := by
    dsimp only [P]
    rw [← Finset.prod_mul_distrib]
    have hcongr : (∏ p ∈ M.primeFactors, p ^ (M.factorization p - 1) * p) =
        ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpos : 1 ≤ M.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
          (NeZero.ne M) (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [hcongr]
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (NeZero.ne M)
  rw [topGridStep_def]
  exact Nat.div_eq_of_eq_mul_left hP_pos hmul.symm

/-- For $M \ne 0$, membership in the top-level grid $\Lambda(x, D(M))$ holds if and only if
$z \in \Pi(x, p^{v_p(M) - 1})$ for every prime $p \mid M$. -/
theorem mem_grid_topGridStep_iff_forall_plane [NeZero M] {x z : ZMod M} :
    z ∈ grid x (topGridStep M) ↔
      ∀ p ∈ M.primeFactors, z ∈ plane p (M.factorization p - 1) x := by
  have htop_M : topGridStep M ∣ M := topGridStep_dvd M
  rw [mem_grid_iff_dvd_val_sub htop_M]
  refine ⟨fun hdvd p hp ↦ ?_, fun hall ↦ ?_⟩
  · have hp_dvd_top : p ^ (M.factorization p - 1) ∣ topGridStep M := by
      rw [topGridStep_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem _ hp
    have hp_M : p ^ (M.factorization p - 1) ∣ M := hp_dvd_top.trans htop_M
    rw [plane_def, mem_grid_iff_dvd_val_sub hp_M]
    exact hp_dvd_top.trans hdvd
  · rw [topGridStep_eq_prod_primeFactors]
    refine prod_nat_dvd_of_coprime ?_ fun p hp ↦ ?_
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    · have hp_M : p ^ (M.factorization p - 1) ∣ M :=
        (pow_dvd_pow p (Nat.sub_le _ _)).trans (Nat.ordProj_dvd M p)
      exact (mem_grid_iff_dvd_val_sub hp_M).mp (plane_def p (M.factorization p - 1) x ▸ hall p hp)

/-- If $z \in \Pi(x, p^{v_p(M) - 1})$ for every prime $p \mid M$, then
$D(M) \mid \gcd(\mathrm{val}(x - z), M)$. -/
theorem topGridStep_dvd_gcd_of_forall_plane [NeZero M] {x z : ZMod M}
    (hz : ∀ p ∈ M.primeFactors, z ∈ plane p (M.factorization p - 1) x) :
    topGridStep M ∣ Nat.gcd (x - z).val M :=
  Nat.dvd_gcd
    ((mem_grid_iff_dvd_val_sub (topGridStep_dvd M)).mp
      (mem_grid_topGridStep_iff_forall_plane.mpr hz))
    (topGridStep_dvd M)

private lemma pow_pred_dvd_div_prime [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M) :
    p ^ (M.factorization p - 1) ∣ M / p := by
  have hpos := Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne M) hpM
  have hpow : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
  rcases hpow with ⟨k, hk⟩
  have hk_div : M / p = p ^ (M.factorization p - 1) * k := by
    refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
    rw [Nat.mul_div_cancel' hpM, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hk]
  exact ⟨k, hk_div⟩

/-- **No Missing Joints**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), $B$ realizes no
proper divisor of $M$ divisible by $D(M)$, and $x \in \mathbb{Z}/M\mathbb{Z}$ admits a
neighbor $a \in A$ with $\gcd(\mathrm{val}(x - a), M) = M / p$ for every prime $p \mid M$, then
$x \in A$. -/
theorem IsTiling.mem_of_forall_prime_exists_gcd_eq_div [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {x : ZMod M}
    (hB : ∀ m : ℕ, topGridStep M ∣ m → m ∣ M → m ≠ M → m ∉ divSet B)
    (hA : ∀ p ∈ M.primeFactors, ∃ a ∈ A, Nat.gcd (x - a).val M = M / p) :
    x ∈ A := by
  by_contra hx
  obtain ⟨y, hyB⟩ := h.nonempty_right
  obtain ⟨z, hz⟩ := h.pairSaturatingSet_nonempty x y
  rcases mem_pairSaturatingSet_iff.mp hz with ⟨hzA, b, hbB, hgcd_eq⟩
  have hz_sat : z ∈ saturatingSet A B x := pairSaturatingSet_subset_saturatingSet hyB hz
  have hz_planes : ∀ p ∈ M.primeFactors, z ∈ plane p (M.factorization p - 1) x := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨a, haA, ha_gcd⟩ := hA p hp
    have hz_bi : z ∈ geomBispan x a :=
      h.saturatingSet_subset_geomBispan_of_notMem hx haA hz_sat
    rw [geomBispan_eq_union_plane_of_gcd_eq_div_prime hp_prime hpM ha_gcd,
      Finset.mem_union] at hz_bi
    have hpow_M : p ^ (M.factorization p - 1) ∣ M :=
      (pow_dvd_pow p (Nat.sub_le _ _)).trans (Nat.ordProj_dvd M p)
    have hpow_pred_M : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
    have ha_mem : a ∈ plane p (M.factorization p - 1) x := by
      rw [plane_def, mem_grid_iff_dvd_val_sub hpow_M]
      exact (pow_pred_dvd_div_prime hp_prime hpM).trans (ha_gcd ▸ Nat.gcd_dvd_left _ _)
    rcases hz_bi with hz_x | hz_a
    · rw [plane_def, mem_grid_iff_dvd_val_sub hpow_M]
      rw [plane_def, mem_grid_iff_dvd_val_sub hpow_pred_M] at hz_x
      exact (pow_dvd_pow p (Nat.sub_le _ _)).trans hz_x
    · have hz_a' : z ∈ plane p (M.factorization p - 1) a := by
        rw [plane_def, mem_grid_iff_dvd_val_sub hpow_M]
        rw [plane_def, mem_grid_iff_dvd_val_sub hpow_pred_M] at hz_a
        exact (pow_dvd_pow p (Nat.sub_le _ _)).trans hz_a
      rw [plane_def] at ha_mem hz_a' ⊢
      rwa [← grid_eq_of_mem hpow_M ha_mem]
  set m := Nat.gcd (x - z).val M
  have hm_top : topGridStep M ∣ m := topGridStep_dvd_gcd_of_forall_plane hz_planes
  have hm_M : m ∣ M := Nat.gcd_dvd_right _ _
  have hm_ne : m ≠ M := by
    intro hm_eq
    have hM_dvd : M ∣ (x - z).val := (dvd_of_eq hm_eq.symm).trans (Nat.gcd_dvd_left _ _)
    have hval0 : (x - z).val = 0 := Nat.eq_zero_of_dvd_of_lt hM_dvd (val_lt _)
    have hxz : x = z := sub_eq_zero.mp ((val_eq_zero _).mp hval0)
    exact hx (hxz ▸ hzA)
  have hm_B : m ∈ divSet B := hgcd_eq ▸ mem_divSet_iff.mpr ⟨y, hyB, b, hbB, rfl⟩
  exact hB m hm_top hm_M hm_ne hm_B

end NoMissingJoints

/-! ### Fiber Assignment Functions and Partition Equivalence -/

section FiberAssignmentAPI

/-- A *fiber assignment* on $S \subseteq \mathbb{Z}/M\mathbb{Z}$ is a map
$\kappa \colon \mathbb{Z}/M\mathbb{Z} \to \mathbb{N}$ sending each $a \in S$ to a prime factor
$\kappa(a) \mid M$ such that $a + F_{\kappa(a)} \subseteq S$ and $\kappa$ is constant along each
fiber $a + F_{\kappa(a)}$. -/
def IsFiberAssignment {M : ℕ} (S : Finset (ZMod M)) (κ : ZMod M → ℕ) : Prop :=
  (∀ a ∈ S, κ a ∈ M.primeFactors) ∧
    (∀ a ∈ S, a +ᵥ stdFiber (M := M) (κ a) ⊆ S) ∧
    (∀ a ∈ S, ∀ a' ∈ S, a' ∈ a +ᵥ stdFiber (M := M) (κ a) → κ a' = κ a)

theorem isFiberAssignment_def {M : ℕ} (S : Finset (ZMod M)) (κ : ZMod M → ℕ) :
    IsFiberAssignment S κ =
      ((∀ a ∈ S, κ a ∈ M.primeFactors) ∧
        (∀ a ∈ S, a +ᵥ stdFiber (M := M) (κ a) ⊆ S) ∧
        (∀ a ∈ S, ∀ a' ∈ S, a' ∈ a +ᵥ stdFiber (M := M) (κ a) → κ a' = κ a)) :=
  rfl

theorem isFiberAssignment_iff {M : ℕ} {S : Finset (ZMod M)} {κ : ZMod M → ℕ} :
    IsFiberAssignment S κ ↔
      (∀ a ∈ S, κ a ∈ M.primeFactors) ∧
        (∀ a ∈ S, a +ᵥ stdFiber (M := M) (κ a) ⊆ S) ∧
        (∀ a ∈ S, ∀ a' ∈ S, a' ∈ a +ᵥ stdFiber (M := M) (κ a) → κ a' = κ a) :=
  Iff.rfl

@[simp]
theorem isFiberAssignment_empty {M : ℕ} (κ : ZMod M → ℕ) :
    IsFiberAssignment (∅ : Finset (ZMod M)) κ :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

theorem IsFiberAssignment.mem_primeFactors {M : ℕ} {S : Finset (ZMod M)} {κ : ZMod M → ℕ}
    (hκ : IsFiberAssignment S κ) {a : ZMod M} (ha : a ∈ S) : κ a ∈ M.primeFactors :=
  hκ.1 a ha

theorem IsFiberAssignment.vadd_stdFiber_subset {M : ℕ} {S : Finset (ZMod M)} {κ : ZMod M → ℕ}
    (hκ : IsFiberAssignment S κ) {a : ZMod M} (ha : a ∈ S) :
    a +ᵥ stdFiber (M := M) (κ a) ⊆ S :=
  hκ.2.1 a ha

theorem IsFiberAssignment.eq_of_mem_vadd_stdFiber {M : ℕ} {S : Finset (ZMod M)} {κ : ZMod M → ℕ}
    (hκ : IsFiberAssignment S κ) {a a' : ZMod M} (ha : a ∈ S) (ha' : a' ∈ S)
    (hmem : a' ∈ a +ᵥ stdFiber (M := M) (κ a)) : κ a' = κ a :=
  hκ.2.2 a ha a' ha' hmem

private lemma vadd_stdFiber_eq_of_mem {M p : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M)
    {a b : ZMod M} (ha : a ∈ b +ᵥ stdFiber (M := M) p) :
    a +ᵥ stdFiber (M := M) p = b +ᵥ stdFiber (M := M) p := by
  simp_rw [vadd_stdFiber_eq_grid hp hpM] at ha ⊢
  exact grid_eq_of_mem (Nat.div_dvd_of_dvd hpM) ha

/-- Two assigned $M$-fibers at $a_1, a_2 \in S$ are either identical or disjoint. -/
theorem IsFiberAssignment.vadd_stdFiber_eq_or_disjoint {M : ℕ} [NeZero M]
    {S : Finset (ZMod M)} {κ : ZMod M → ℕ} (hκ : IsFiberAssignment S κ) {a₁ a₂ : ZMod M}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) :
    a₁ +ᵥ stdFiber (M := M) (κ a₁) = a₂ +ᵥ stdFiber (M := M) (κ a₂) ∨
      Disjoint (a₁ +ᵥ stdFiber (M := M) (κ a₁)) (a₂ +ᵥ stdFiber (M := M) (κ a₂)) := by
  by_cases hdisj : Disjoint (a₁ +ᵥ stdFiber (M := M) (κ a₁)) (a₂ +ᵥ stdFiber (M := M) (κ a₂))
  · exact Or.inr hdisj
  · left
    obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hdisj
    have hzS : z ∈ S := hκ.vadd_stdFiber_subset ha₁ hz₁
    have hκ_eq : κ a₁ = κ a₂ :=
      (hκ.eq_of_mem_vadd_stdFiber ha₁ hzS hz₁).symm.trans (hκ.eq_of_mem_vadd_stdFiber ha₂ hzS hz₂)
    have hp₁ := hκ.mem_primeFactors ha₁
    have hprime : (κ a₁).Prime := Nat.prime_of_mem_primeFactors hp₁
    have hpM : κ a₁ ∣ M := Nat.dvd_of_mem_primeFactors hp₁
    rw [← hκ_eq] at hz₂ ⊢
    exact (vadd_stdFiber_eq_of_mem hprime hpM hz₁).symm.trans
      (vadd_stdFiber_eq_of_mem hprime hpM hz₂)

/-- Assigned $M$-fibers at elements with distinct assigned directions are disjoint. -/
theorem IsFiberAssignment.disjoint_vadd_stdFiber_of_ne {M : ℕ} [NeZero M]
    {S : Finset (ZMod M)} {κ : ZMod M → ℕ} (hκ : IsFiberAssignment S κ) {a₁ a₂ : ZMod M}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hne : κ a₁ ≠ κ a₂) :
    Disjoint (a₁ +ᵥ stdFiber (M := M) (κ a₁)) (a₂ +ᵥ stdFiber (M := M) (κ a₂)) := by
  rcases hκ.vadd_stdFiber_eq_or_disjoint ha₁ ha₂ with heq | hdisj
  · exfalso
    have hp₂ := hκ.mem_primeFactors ha₂
    have ha₂_mem : a₂ ∈ a₂ +ᵥ stdFiber (M := M) (κ a₂) :=
      Finset.mem_vadd_finset.mpr
        ⟨0, mem_stdFiber_iff.mpr ⟨0, (Nat.prime_of_mem_primeFactors hp₂).pos, by simp⟩, by simp⟩
    exact hne (hκ.eq_of_mem_vadd_stdFiber ha₁ ha₂ (heq ▸ ha₂_mem)).symm
  · exact hdisj

theorem IsFiberAssignment.subset_filter_eq {M : ℕ} {S : Finset (ZMod M)} {κ : ZMod M → ℕ}
    (hκ : IsFiberAssignment S κ) {p : ℕ} {a : ZMod M} (ha : a ∈ S) (hκa : κ a = p) :
    a +ᵥ stdFiber (M := M) p ⊆ S.filter fun x ↦ κ x = p := by
  intro z hz
  have hza : z ∈ a +ᵥ stdFiber (M := M) (κ a) := hκa ▸ hz
  have hzS : z ∈ S := hκ.vadd_stdFiber_subset ha hza
  exact Finset.mem_filter.mpr ⟨hzS, (hκ.eq_of_mem_vadd_stdFiber ha hzS hza).trans hκa⟩

/-- Under a fiber assignment $\kappa$, each level set $\{x \in S : \kappa(x) = p\}$ is
top-fibered in direction $p$. -/
theorem IsFiberAssignment.isTopFibered_filter {M : ℕ} [NeZero M] {S : Finset (ZMod M)}
    {κ : ZMod M → ℕ} (hκ : IsFiberAssignment S κ) (p : ℕ) :
    IsTopFibered p (S.filter fun x ↦ κ x = p) := by
  rw [isTopFibered_iff]
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨haS, hκa⟩
  have hp : p ∈ M.primeFactors := hκa ▸ hκ.mem_primeFactors haS
  rw [← vadd_stdFiber_eq_grid (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  exact hκ.subset_filter_eq haS hκa

/-- Equivalence between the existence of a fiber assignment on $S \subseteq \mathbb{Z}/M\mathbb{Z}$
and the existence of a pairwise disjoint `Finset` partition of $S$ into $M$-fibers
$a + F_p$ ($p \mid M$ prime). -/
theorem exists_isFiberAssignment_iff_partition {M : ℕ} [NeZero M] (S : Finset (ZMod M)) :
    (∃ κ : ZMod M → ℕ, IsFiberAssignment S κ) ↔
      ∃ Fs : Finset (Finset (ZMod M)), (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
        (∀ F ∈ Fs, ∃ p ∈ M.primeFactors, ∃ a : ZMod M, F = a +ᵥ stdFiber (M := M) p) ∧
        S = Fs.biUnion id := by
  classical
  refine ⟨fun ⟨κ, hκ⟩ ↦ ?_, fun ⟨Fs, hdisj, hfib, hS⟩ ↦ ?_⟩
  · refine ⟨S.image fun a ↦ a +ᵥ stdFiber (M := M) (κ a), ?_, ?_, ?_⟩
    · intro F₁ hF₁ F₂ hF₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₁) with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₂) with ⟨a₂, ha₂, rfl⟩
      exact (hκ.vadd_stdFiber_eq_or_disjoint ha₁ ha₂).resolve_left hne
    · intro F hF
      rcases Finset.mem_image.mp hF with ⟨a, ha, rfl⟩
      exact ⟨κ a, hκ.mem_primeFactors ha, a, rfl⟩
    · refine Finset.Subset.antisymm (fun a ha ↦ Finset.mem_biUnion.mpr
          ⟨a +ᵥ stdFiber (M := M) (κ a), Finset.mem_image_of_mem _ ha, ?_⟩) ?_
      · have hp := (Nat.prime_of_mem_primeFactors (hκ.mem_primeFactors ha)).pos
        exact Finset.mem_vadd_finset.mpr ⟨0, mem_stdFiber_iff.mpr ⟨0, hp, by simp⟩, by simp⟩
      · exact Finset.biUnion_subset.mpr fun F hF ↦ by
          rcases Finset.mem_image.mp hF with ⟨a, ha, rfl⟩
          exact hκ.vadd_stdFiber_subset ha
  · let κ : ZMod M → ℕ := fun x ↦ (Fs.filter fun F ↦ x ∈ F).sum Finset.card
    have hcard_eq : ∀ {F : Finset (ZMod M)} {p : ℕ} {a : ZMod M},
        p ∈ M.primeFactors → F = a +ᵥ stdFiber (M := M) p → F.card = p := by
      rintro F p a hp rfl
      rw [Finset.card_vadd_finset]
      exact card_stdFiber (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hκ_eq : ∀ {F : Finset (ZMod M)}, F ∈ Fs → ∀ x ∈ F, κ x = F.card := by
      intro F hF x hxF
      have hfilt : (Fs.filter fun G ↦ x ∈ G) = {F} := by
        ext G
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hG, hxG⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨hF, hxF⟩⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hG hF hne) hxG hxF
      dsimp only [κ]
      rw [hfilt, Finset.sum_singleton]
    refine ⟨κ, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha a' ha' ha'mem ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp (hS ▸ ha) with ⟨F, hF, haF⟩
      rcases hfib F hF with ⟨p, hp, b, hb⟩
      rw [hκ_eq hF a haF, hcard_eq hp hb]
      exact hp
    · rcases Finset.mem_biUnion.mp (hS ▸ ha) with ⟨F, hF, haF⟩
      rcases hfib F hF with ⟨p, hp, b, hb⟩
      rw [hκ_eq hF a haF, hcard_eq hp hb,
        vadd_stdFiber_eq_of_mem (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) (hb ▸ haF), ← hb, hS]
      exact Finset.subset_biUnion_of_mem id hF
    · rcases Finset.mem_biUnion.mp (hS ▸ ha) with ⟨F, hF, haF⟩
      rcases hfib F hF with ⟨p, hp, b, hb⟩
      rw [hκ_eq hF a haF, hcard_eq hp hb,
        vadd_stdFiber_eq_of_mem (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) (hb ▸ haF), ← hb] at ha'mem
      rw [hκ_eq hF a' ha'mem, hκ_eq hF a haF]

/-- Any set admitting a fiber assignment in $\mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) has
$\Phi_M(X) \mid S(X)$. -/
theorem IsFiberAssignment.cyclotomic_dvd_setMaskPoly {M : ℕ} [NeZero M] {S : Finset (ZMod M)}
    {κ : ZMod M → ℕ} (hκ : IsFiberAssignment S κ) :
    Polynomial.cyclotomic M ℤ ∣ setMaskPoly S := by
  classical
  have hpart := (exists_isFiberAssignment_iff_partition S).mp ⟨κ, hκ⟩
  rcases hpart with ⟨Fs, hdisj, hfib, rfl⟩
  have hbi : setMaskPoly (Fs.biUnion id) = ∑ F ∈ Fs, setMaskPoly F := by
    clear hfib hκ
    induction Fs using Finset.induction with
    | empty => simp [setMaskPoly_empty]
    | insert F Fs hF ih =>
      have hdisj_F : Disjoint F (Fs.biUnion id) := Finset.disjoint_left.mpr fun x hx hbi ↦
        let ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hbi
        Finset.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self F Fs))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hG)) fun h ↦ hF (h ▸ hG)) hx hxG
      rw [Finset.biUnion_insert, id_eq, setMaskPoly_disjoint_union hdisj_F, Finset.sum_insert hF,
        ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert F Fs)))]
  rw [hbi]
  refine Finset.dvd_sum fun F hF ↦ ?_
  rcases hfib F hF with ⟨p, hp, a, rfl⟩
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpM := Nat.dvd_of_mem_primeFactors hp
  have hnfib : IsNFiber M p 1 (a +ᵥ stdFiber (M := M) p) := by
    refine ⟨a, Nat.one_pos, ?_⟩
    rw [Nat.cast_one, one_smul, natCast_zmod_val]
    ext z
    exact inducedWeight_self _ z
  exact hnfib.cyclotomic_dvd_setMaskPoly dvd_rfl hp_prime hpM

end FiberAssignmentAPI

/-! ### Three-Direction Divisor Coverage and Two-Direction Rigidity -/

section TwoDirectionRigidity

variable {M : ℕ}

private def topDigit (x : ZMod M) (p : ℕ) : ℕ :=
  arrayDigit x p (M.factorization p - 1)

private lemma topDigit_lt (x : ZMod M) {p : ℕ} (hp : p.Prime) : topDigit x p < p :=
  arrayDigit_lt x hp _

private lemma mem_grid_topGridStep_iff_forall_arrayDigit [NeZero M] {x₀ z : ZMod M} :
    z ∈ grid x₀ (topGridStep M) ↔
      ∀ q ∈ M.primeFactors, ∀ j < M.factorization q - 1, arrayDigit z q j = arrayDigit x₀ q j := by
  rw [mem_grid_topGridStep_iff_forall_plane]
  refine forall₂_congr fun q hq ↦ ?_
  have hq_prime := Nat.prime_of_mem_primeFactors hq
  rw [mem_plane_iff_arrayCoord_modEq hq_prime (Nat.sub_le _ _),
    arrayCoord_modEq_pow_iff_forall_arrayDigit_eq z x₀ hq_prime]

private lemma mem_vadd_stdFiber_iff_topDigit [NeZero M] {x₀ a z : ZMod M}
    (ha : a ∈ grid x₀ (topGridStep M)) {p : ℕ} (hp : p ∈ M.primeFactors) :
    z ∈ a +ᵥ stdFiber (M := M) p ↔
      z ∈ grid x₀ (topGridStep M) ∧
        ∀ q ∈ M.primeFactors, q ≠ p → topDigit z q = topDigit a q := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpM := Nat.dvd_of_mem_primeFactors hp
  have hdiv : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  have hdiv_ne : M / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp_prime.pos).ne'
  rw [vadd_stdFiber_eq_grid hp_prime hpM, mem_grid_iff_forall_arrayCoord_modEq hdiv,
    mem_grid_topGridStep_iff_forall_arrayDigit]
  have ha_dig := mem_grid_topGridStep_iff_forall_arrayDigit.mp ha
  have hfac_div : ∀ q, (M / p).factorization q =
      if q = p then M.factorization p - 1 else M.factorization q := fun q ↦ by
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hpM
    have hadd : M.factorization q = p.factorization q + (M / p).factorization q := by
      conv_lhs => rw [← hmul]
      rw [Nat.factorization_mul hp_prime.ne_zero hdiv_ne, Finsupp.add_apply]
    rw [hp_prime.factorization, Finsupp.single_apply] at hadd
    split_ifs with hqp
    · subst hqp; simp only [↓reduceIte] at hadd; omega
    · simp only [Ne.symm hqp, ↓reduceIte, zero_add] at hadd; omega
  refine ⟨fun hall ↦ ⟨fun q hq j hj ↦ ?_, fun q hq hqp ↦ ?_⟩, fun ⟨hz_dig, htop⟩ q hq ↦ ?_⟩
  · have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hmod := (arrayCoord_modEq_pow_iff_forall_arrayDigit_eq z a hq_prime _).mp (hall q hq)
    have hlt_fac : j < (M / p).factorization q := by
      rw [hfac_div q]; split_ifs with hqp
      · subst hqp; exact hj
      · exact hj.trans_le (Nat.sub_le _ _)
    exact (hmod j hlt_fac).trans (ha_dig q hq j hj)
  · have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hmod := (arrayCoord_modEq_pow_iff_forall_arrayDigit_eq z a hq_prime _).mp (hall q hq)
    simp only [hfac_div q, hqp, ↓reduceIte] at hmod
    have hpos := Nat.Prime.factorization_pos_of_dvd hq_prime (NeZero.ne M)
      (Nat.dvd_of_mem_primeFactors hq)
    exact hmod (M.factorization q - 1) (Nat.sub_lt hpos Nat.one_pos)
  · have hq_prime := Nat.prime_of_mem_primeFactors hq
    rw [arrayCoord_modEq_pow_iff_forall_arrayDigit_eq z a hq_prime, hfac_div q]
    split_ifs with hqp
    · subst hqp
      intro j hj
      exact (hz_dig q hq j hj).trans (ha_dig q hq j hj).symm
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_pred_of_lt hj) with hlt | heq
      · exact (hz_dig q hq j hlt).trans (ha_dig q hq j hlt).symm
      · rw [heq]
        exact htop q hq hqp

private def mkGridPoint (M : ℕ) (x₀ : ZMod M) (t : ℕ → ℕ) : ZMod M :=
  mkOfDigits M fun q j ↦ if j < M.factorization q - 1 then arrayDigit x₀ q j else t q

private lemma mkGridPoint_mem_grid [NeZero M] (x₀ : ZMod M) {t : ℕ → ℕ}
    (ht : ∀ q ∈ M.primeFactors, t q < q) :
    mkGridPoint M x₀ t ∈ grid x₀ (topGridStep M) := by
  have hd : ∀ q ∈ M.primeFactors, ∀ j < M.factorization q,
      (if j < M.factorization q - 1 then arrayDigit x₀ q j else t q) < q := by
    intro q hq j _
    split_ifs
    · exact arrayDigit_lt x₀ (Nat.prime_of_mem_primeFactors hq) j
    · exact ht q hq
  rw [mem_grid_topGridStep_iff_forall_arrayDigit]
  intro q hq j hj
  rw [mkGridPoint, arrayDigit_mkOfDigits hd hq (hj.trans_le (Nat.sub_le _ _))]
  simp only [hj, ↓reduceIte]

private lemma topDigit_mkGridPoint [NeZero M] (x₀ : ZMod M) {t : ℕ → ℕ}
    (ht : ∀ q ∈ M.primeFactors, t q < q) {q : ℕ} (hq : q ∈ M.primeFactors) :
    topDigit (mkGridPoint M x₀ t) q = t q := by
  have hd : ∀ r ∈ M.primeFactors, ∀ j < M.factorization r,
      (if j < M.factorization r - 1 then arrayDigit x₀ r j else t r) < r := by
    intro r hr j _
    split_ifs
    · exact arrayDigit_lt x₀ (Nat.prime_of_mem_primeFactors hr) j
    · exact ht r hr
  have hpos := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq)
    (NeZero.ne M) (Nat.dvd_of_mem_primeFactors hq)
  rw [topDigit, mkGridPoint, arrayDigit_mkOfDigits hd hq (Nat.sub_lt hpos Nat.one_pos)]
  simp only [lt_irrefl, ↓reduceIte]

private lemma exists_mem_vadd_stdFiber_topDigit_eq [NeZero M] {x₀ a : ZMod M}
    (ha : a ∈ grid x₀ (topGridStep M)) {p : ℕ} (hp : p ∈ M.primeFactors) {d : ℕ} (hd : d < p) :
    ∃ z ∈ a +ᵥ stdFiber (M := M) p, topDigit z p = d := by
  let t : ℕ → ℕ := fun q ↦ if q = p then d else topDigit a q
  have ht : ∀ q ∈ M.primeFactors, t q < q := fun q hq ↦ by
    dsimp only [t]; split_ifs with hqp
    · exact hqp ▸ hd
    · exact topDigit_lt a (Nat.prime_of_mem_primeFactors hq)
  refine ⟨mkGridPoint M x₀ t, (mem_vadd_stdFiber_iff_topDigit ha hp).mpr
    ⟨mkGridPoint_mem_grid x₀ ht, fun q hq hqp ↦ ?_⟩, ?_⟩
  · rw [topDigit_mkGridPoint x₀ ht hq]
    simp [t, hqp]
  · rw [topDigit_mkGridPoint x₀ ht hp]
    simp [t]

private lemma factorization_gcd_val_sub_of_grid [NeZero M] {x₀ u v : ZMod M}
    (hu : u ∈ grid x₀ (topGridStep M)) (hv : v ∈ grid x₀ (topGridStep M))
    {p : ℕ} (hp : p ∈ M.primeFactors) :
    (Nat.gcd (u - v).val M).factorization p =
      if topDigit u p = topDigit v p then M.factorization p else M.factorization p - 1 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpos := Nat.Prime.factorization_pos_of_dvd hp_prime (NeZero.ne M)
    (Nat.dvd_of_mem_primeFactors hp)
  have hu_dig := mem_grid_topGridStep_iff_forall_arrayDigit.mp hu p hp
  have hv_dig := mem_grid_topGridStep_iff_forall_arrayDigit.mp hv p hp
  split_ifs with htop
  · rw [factorization_gcd_val_sub_of_arrayCoord_eq hp_prime]
    rw [arrayCoord_eq_iff_forall_arrayDigit_eq u v hp_prime]
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt hj) with hlt | rfl
    · exact (hu_dig j hlt).trans (hv_dig j hlt).symm
    · exact htop
  · rw [factorization_gcd_val_sub_eq_iff hp_prime (Nat.sub_lt hpos Nat.one_pos)]
    exact ⟨fun j hj ↦ (hu_dig j hj).trans (hv_dig j hj).symm, htop⟩

private lemma gcd_val_sub_eq_of_grid [NeZero M] {x₀ u v : ZMod M}
    (hu : u ∈ grid x₀ (topGridStep M)) (hv : v ∈ grid x₀ (topGridStep M)) {m : ℕ}
    (hm_M : m ∣ M) (hm_ne : m ≠ 0)
    (hfac : ∀ p ∈ M.primeFactors,
      (if topDigit u p = topDigit v p then M.factorization p else M.factorization p - 1) =
        m.factorization p) :
    Nat.gcd (u - v).val M = m := by
  rw [gcd_val_sub_eq_prod_pow_factorization u v]
  have hm_prod : m = ∏ p ∈ M.primeFactors, p ^ m.factorization p := by
    have hself : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm_ne
    have hsub : (∏ p ∈ m.primeFactors, p ^ m.factorization p) =
        ∏ p ∈ M.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_subset (Nat.primeFactors_mono hm_M (NeZero.ne M)) fun p _ hpm ↦ ?_
      have hfac0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hfac0, pow_zero]
    exact (hsub.symm.trans hself).symm
  rw [hm_prod]
  refine Finset.prod_congr rfl fun p hp ↦ congrArg (p ^ ·) ?_
  rw [factorization_gcd_val_sub_of_grid hu hv hp, hfac p hp]

private lemma add_one_mod_ne {a p : ℕ} (ha : a < p) (hp : 2 ≤ p) : (a + 1) % p ≠ a := by
  by_cases h : a + 1 < p
  · rw [Nat.mod_eq_of_lt h]; omega
  · have heq : a + 1 = p := by omega
    rw [heq, Nat.mod_self]; omega

private lemma primeFactors_eq_triple {pᵢ pⱼ pₖ : ℕ} (hM3 : M.primeFactors.card ≤ 3)
    (hpᵢ : pᵢ ∈ M.primeFactors) (hpⱼ : pⱼ ∈ M.primeFactors) (hpₖ : pₖ ∈ M.primeFactors)
    (hij : pᵢ ≠ pⱼ) (hik : pᵢ ≠ pₖ) (hjk : pⱼ ≠ pₖ) :
    M.primeFactors = {pᵢ, pⱼ, pₖ} := by
  refine (Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (hM3.trans ?_)).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]

private lemma topDigit_ne_of_disjoint_fibers [NeZero M] {x₀ aᵢ aⱼ : ZMod M}
    (haᵢ : aᵢ ∈ grid x₀ (topGridStep M)) (haⱼ : aⱼ ∈ grid x₀ (topGridStep M))
    {pᵢ pⱼ pₖ : ℕ} (hpᵢ : pᵢ ∈ M.primeFactors) (hpⱼ : pⱼ ∈ M.primeFactors)
    (hpₖ : pₖ ∈ M.primeFactors) (hM3 : M.primeFactors.card ≤ 3)
    (hij : pᵢ ≠ pⱼ) (hik : pᵢ ≠ pₖ) (hjk : pⱼ ≠ pₖ)
    (hdisj : Disjoint (aᵢ +ᵥ stdFiber (M := M) pᵢ) (aⱼ +ᵥ stdFiber (M := M) pⱼ)) :
    topDigit aᵢ pₖ ≠ topDigit aⱼ pₖ := by
  intro heq
  have hpf_eq := primeFactors_eq_triple hM3 hpᵢ hpⱼ hpₖ hij hik hjk
  let t : ℕ → ℕ := fun q ↦
    if q = pᵢ then topDigit aⱼ pᵢ else if q = pⱼ then topDigit aᵢ pⱼ else topDigit aᵢ q
  have ht : ∀ q ∈ M.primeFactors, t q < q := fun q hq ↦ by
    dsimp only [t]
    split_ifs with h1 h2
    · subst h1; exact topDigit_lt aⱼ (Nat.prime_of_mem_primeFactors hpᵢ)
    · subst h2; exact topDigit_lt aᵢ (Nat.prime_of_mem_primeFactors hpⱼ)
    · exact topDigit_lt aᵢ (Nat.prime_of_mem_primeFactors hq)
  set w := mkGridPoint M x₀ t
  have hw_grid : w ∈ grid x₀ (topGridStep M) := mkGridPoint_mem_grid x₀ ht
  have hwᵢ : w ∈ aᵢ +ᵥ stdFiber (M := M) pᵢ := by
    refine (mem_vadd_stdFiber_iff_topDigit haᵢ hpᵢ).mpr ⟨hw_grid, fun q hq hqᵢ ↦ ?_⟩
    rw [topDigit_mkGridPoint x₀ ht hq]
    simp only [t, hqᵢ, ↓reduceIte]
    split_ifs with hqⱼ
    · rw [hqⱼ]
    · rfl
  have hwⱼ : w ∈ aⱼ +ᵥ stdFiber (M := M) pⱼ := by
    refine (mem_vadd_stdFiber_iff_topDigit haⱼ hpⱼ).mpr ⟨hw_grid, fun q hq hqⱼ ↦ ?_⟩
    rw [topDigit_mkGridPoint x₀ ht hq]
    rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [t]
    · exact absurd rfl hqⱼ
    · simp [t, hik.symm, hjk.symm, heq]
  exact Finset.disjoint_left.mp hdisj hwᵢ hwⱼ

/-- If $\omega(M) \le 3$ and three pairwise disjoint $M$-fibers in distinct prime directions
$p_1, p_2, p_3 \mid M$ lie in $S \cap \Lambda(x_0, D(M))$, then every divisor $m \mid M$ with
$D(M) \mid m$ belongs to $\mathrm{Div}(S \cap \Lambda(x_0, D(M)))$. -/
theorem mem_divSet_of_three_disjoint_fibers [NeZero M]
    (hM3 : M.primeFactors.card ≤ 3) {S : Finset (ZMod M)} {x₀ a₁ a₂ a₃ : ZMod M}
    {p₁ p₂ p₃ : ℕ} (hp₁ : p₁ ∈ M.primeFactors) (hp₂ : p₂ ∈ M.primeFactors)
    (hp₃ : p₃ ∈ M.primeFactors) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub₁ : a₁ +ᵥ stdFiber (M := M) p₁ ⊆ S ∩ grid x₀ (topGridStep M))
    (hsub₂ : a₂ +ᵥ stdFiber (M := M) p₂ ⊆ S ∩ grid x₀ (topGridStep M))
    (hsub₃ : a₃ +ᵥ stdFiber (M := M) p₃ ⊆ S ∩ grid x₀ (topGridStep M))
    (hdisj₁₂ : Disjoint (a₁ +ᵥ stdFiber (M := M) p₁) (a₂ +ᵥ stdFiber (M := M) p₂))
    (hdisj₁₃ : Disjoint (a₁ +ᵥ stdFiber (M := M) p₁) (a₃ +ᵥ stdFiber (M := M) p₃))
    (hdisj₂₃ : Disjoint (a₂ +ᵥ stdFiber (M := M) p₂) (a₃ +ᵥ stdFiber (M := M) p₃))
    {m : ℕ} (hm_top : topGridStep M ∣ m) (hm_M : m ∣ M) :
    m ∈ divSet (S ∩ grid x₀ (topGridStep M)) := by
  have hm_ne : m ≠ 0 := (Nat.pos_of_dvd_of_pos hm_M (NeZero.pos M)).ne'
  have hp₁_prime := Nat.prime_of_mem_primeFactors hp₁
  have hp₂_prime := Nat.prime_of_mem_primeFactors hp₂
  have hp₃_prime := Nat.prime_of_mem_primeFactors hp₃
  have hmem_self : ∀ {p : ℕ} (hp : p.Prime) (a : ZMod M), a ∈ a +ᵥ stdFiber (M := M) p :=
    fun hp a ↦ Finset.mem_vadd_finset.mpr
      ⟨0, mem_stdFiber_iff.mpr ⟨0, hp.pos, by simp⟩, by simp⟩
  have ha₁ : a₁ ∈ grid x₀ (topGridStep M) :=
    (Finset.mem_inter.mp (hsub₁ (hmem_self hp₁_prime a₁))).2
  have ha₂ : a₂ ∈ grid x₀ (topGridStep M) :=
    (Finset.mem_inter.mp (hsub₂ (hmem_self hp₂_prime a₂))).2
  have ha₃ : a₃ ∈ grid x₀ (topGridStep M) :=
    (Finset.mem_inter.mp (hsub₃ (hmem_self hp₃_prime a₃))).2
  have hpf_eq := primeFactors_eq_triple hM3 hp₁ hp₂ hp₃ h12 h13 h23
  have hm_fac : ∀ p ∈ M.primeFactors,
      m.factorization p = M.factorization p ∨ m.factorization p = M.factorization p - 1 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpow_top : p ^ (M.factorization p - 1) ∣ m := by
      refine dvd_trans ?_ hm_top
      rw [topGridStep_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem _ hp
    have hge := (hp_prime.pow_dvd_iff_le_factorization hm_ne).mp hpow_top
    have hle := (Nat.factorization_le_iff_dvd hm_ne (NeZero.ne M)).mpr hm_M p
    omega
  have hsingle : ∀ {pᵢ : ℕ} {aᵢ : ZMod M} (hpᵢ : pᵢ ∈ M.primeFactors)
      (haᵢ : aᵢ ∈ grid x₀ (topGridStep M))
      (hsubᵢ : aᵢ +ᵥ stdFiber (M := M) pᵢ ⊆ S ∩ grid x₀ (topGridStep M))
      (hm_p : m.factorization pᵢ = M.factorization pᵢ - 1)
      (hm_other : ∀ q ∈ M.primeFactors, q ≠ pᵢ → m.factorization q = M.factorization q),
      m ∈ divSet (S ∩ grid x₀ (topGridStep M)) := by
    intro pᵢ aᵢ hpᵢ haᵢ hsubᵢ hm_p hm_other
    have hpᵢ_prime := Nat.prime_of_mem_primeFactors hpᵢ
    let d := (topDigit aᵢ pᵢ + 1) % pᵢ
    have hd_lt : d < pᵢ := Nat.mod_lt _ hpᵢ_prime.pos
    have hd_ne : d ≠ topDigit aᵢ pᵢ := add_one_mod_ne (topDigit_lt aᵢ hpᵢ_prime) hpᵢ_prime.two_le
    obtain ⟨u, hu_mem, hu_dig⟩ := exists_mem_vadd_stdFiber_topDigit_eq haᵢ hpᵢ hd_lt
    have hu_grid := (Finset.mem_inter.mp (hsubᵢ hu_mem)).2
    have hu_other := ((mem_vadd_stdFiber_iff_topDigit haᵢ hpᵢ).mp hu_mem).2
    refine mem_divSet_iff.mpr ⟨u, hsubᵢ hu_mem, aᵢ, hsubᵢ (hmem_self hpᵢ_prime aᵢ), ?_⟩
    refine gcd_val_sub_eq_of_grid hu_grid haᵢ hm_M hm_ne fun q hq ↦ ?_
    by_cases hqp : q = pᵢ
    · subst hqp; simp only [hu_dig, hd_ne, ↓reduceIte]; exact hm_p.symm
    · simp only [hu_other q hq hqp, ↓reduceIte]; exact (hm_other q hq hqp).symm
  have hpair : ∀ {pᵢ pⱼ pₖ : ℕ} {aᵢ aⱼ : ZMod M}
      (hpᵢ : pᵢ ∈ M.primeFactors) (hpⱼ : pⱼ ∈ M.primeFactors) (hpₖ : pₖ ∈ M.primeFactors)
      (hij : pᵢ ≠ pⱼ) (hik : pᵢ ≠ pₖ) (hjk : pⱼ ≠ pₖ)
      (haᵢ : aᵢ ∈ grid x₀ (topGridStep M)) (haⱼ : aⱼ ∈ grid x₀ (topGridStep M))
      (hsubᵢ : aᵢ +ᵥ stdFiber (M := M) pᵢ ⊆ S ∩ grid x₀ (topGridStep M))
      (hsubⱼ : aⱼ +ᵥ stdFiber (M := M) pⱼ ⊆ S ∩ grid x₀ (topGridStep M))
      (hdisj : Disjoint (aᵢ +ᵥ stdFiber (M := M) pᵢ) (aⱼ +ᵥ stdFiber (M := M) pⱼ))
      (hm_k : m.factorization pₖ = M.factorization pₖ - 1),
      m ∈ divSet (S ∩ grid x₀ (topGridStep M)) := by
    intro pᵢ pⱼ pₖ aᵢ aⱼ hpᵢ hpⱼ hpₖ hij hik hjk haᵢ haⱼ hsubᵢ hsubⱼ hdisj hm_k
    have hpᵢ_prime := Nat.prime_of_mem_primeFactors hpᵢ
    have hpⱼ_prime := Nat.prime_of_mem_primeFactors hpⱼ
    have hc_ne := topDigit_ne_of_disjoint_fibers haᵢ haⱼ hpᵢ hpⱼ hpₖ hM3 hij hik hjk hdisj
    let di := if m.factorization pᵢ = M.factorization pᵢ then topDigit aⱼ pᵢ
      else (topDigit aⱼ pᵢ + 1) % pᵢ
    let dj := if m.factorization pⱼ = M.factorization pⱼ then topDigit aᵢ pⱼ
      else (topDigit aᵢ pⱼ + 1) % pⱼ
    have hdi_lt : di < pᵢ := by
      dsimp only [di]; split_ifs
      · exact topDigit_lt aⱼ hpᵢ_prime
      · exact Nat.mod_lt _ hpᵢ_prime.pos
    have hdj_lt : dj < pⱼ := by
      dsimp only [dj]; split_ifs
      · exact topDigit_lt aᵢ hpⱼ_prime
      · exact Nat.mod_lt _ hpⱼ_prime.pos
    obtain ⟨u, hu_mem, hu_dig⟩ := exists_mem_vadd_stdFiber_topDigit_eq haᵢ hpᵢ hdi_lt
    obtain ⟨v, hv_mem, hv_dig⟩ := exists_mem_vadd_stdFiber_topDigit_eq haⱼ hpⱼ hdj_lt
    have hu_grid := (Finset.mem_inter.mp (hsubᵢ hu_mem)).2
    have hv_grid := (Finset.mem_inter.mp (hsubⱼ hv_mem)).2
    have hu_other := ((mem_vadd_stdFiber_iff_topDigit haᵢ hpᵢ).mp hu_mem).2
    have hv_other := ((mem_vadd_stdFiber_iff_topDigit haⱼ hpⱼ).mp hv_mem).2
    refine mem_divSet_iff.mpr ⟨u, hsubᵢ hu_mem, v, hsubⱼ hv_mem, ?_⟩
    refine gcd_val_sub_eq_of_grid hu_grid hv_grid hm_M hm_ne fun q hq ↦ ?_
    have hq_tri : q = pᵢ ∨ q = pⱼ ∨ q = pₖ := by
      have hpf' := primeFactors_eq_triple hM3 hpᵢ hpⱼ hpₖ hij hik hjk
      rw [hpf', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
      exact hq
    rcases hq_tri with rfl | rfl | rfl
    · rw [hu_dig, hv_other q hq hij]
      by_cases hmq : m.factorization q = M.factorization q
      · simp [di, hmq]
      · have hne := add_one_mod_ne (topDigit_lt aⱼ hpᵢ_prime) hpᵢ_prime.two_le
        simp only [di, hmq, ↓reduceIte, hne]
        exact ((hm_fac q hq).resolve_left hmq).symm
    · rw [hu_other q hq hij.symm, hv_dig]
      by_cases hmq : m.factorization q = M.factorization q
      · simp [dj, hmq]
      · have hne := (add_one_mod_ne (topDigit_lt aᵢ hpⱼ_prime) hpⱼ_prime.two_le).symm
        simp only [dj, hmq, ↓reduceIte, hne]
        exact ((hm_fac q hq).resolve_left hmq).symm
    · rw [hu_other q hq hik.symm, hv_other q hq hjk.symm]
      simp [hc_ne, hm_k]
  rcases hm_fac p₁ hp₁ with h1 | h1 <;>
    rcases hm_fac p₂ hp₂ with h2 | h2 <;>
    rcases hm_fac p₃ hp₃ with h3 | h3
  · refine mem_divSet_iff.mpr ⟨a₁, hsub₁ (hmem_self hp₁_prime a₁),
      a₁, hsub₁ (hmem_self hp₁_prime a₁), gcd_val_sub_eq_of_grid ha₁ ha₁ hm_M hm_ne fun q hq ↦ ?_⟩
    simp only [↓reduceIte]
    rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [h1, h2, h3]
  · refine hsingle hp₃ ha₃ hsub₃ h3 fun q hq hq3 ↦ ?_
    rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact absurd rfl hq3
  · refine hsingle hp₂ ha₂ hsub₂ h2 fun q hq hq2 ↦ ?_
    rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact h1
    · exact absurd rfl hq2
    · exact h3
  · exact hpair hp₁ hp₂ hp₃ h12 h13 h23 ha₁ ha₂ hsub₁ hsub₂ hdisj₁₂ h3
  · refine hsingle hp₁ ha₁ hsub₁ h1 fun q hq hq1 ↦ ?_
    rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hq1
    · exact h2
    · exact h3
  · exact hpair hp₁ hp₂ hp₃ h12 h13 h23 ha₁ ha₂ hsub₁ hsub₂ hdisj₁₂ h3
  · exact hpair hp₂ hp₃ hp₁ h23 h12.symm h13.symm ha₂ ha₃ hsub₂ hsub₃ hdisj₂₃ h1
  · exact hpair hp₁ hp₂ hp₃ h12 h13 h23 ha₁ ha₂ hsub₁ hsub₂ hdisj₁₂ h3

/-- Divisor-set containment form of `mem_divSet_of_three_disjoint_fibers`:
$\mathrm{Div}(\Lambda(x_0, D(M))) \subseteq \mathrm{Div}(S \cap \Lambda(x_0, D(M)))$. -/
theorem divSet_subset_divSet_of_three_disjoint_fibers [NeZero M]
    (hM3 : M.primeFactors.card ≤ 3) {S : Finset (ZMod M)} {x₀ a₁ a₂ a₃ : ZMod M}
    {p₁ p₂ p₃ : ℕ} (hp₁ : p₁ ∈ M.primeFactors) (hp₂ : p₂ ∈ M.primeFactors)
    (hp₃ : p₃ ∈ M.primeFactors) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub₁ : a₁ +ᵥ stdFiber (M := M) p₁ ⊆ S ∩ grid x₀ (topGridStep M))
    (hsub₂ : a₂ +ᵥ stdFiber (M := M) p₂ ⊆ S ∩ grid x₀ (topGridStep M))
    (hsub₃ : a₃ +ᵥ stdFiber (M := M) p₃ ⊆ S ∩ grid x₀ (topGridStep M))
    (hdisj₁₂ : Disjoint (a₁ +ᵥ stdFiber (M := M) p₁) (a₂ +ᵥ stdFiber (M := M) p₂))
    (hdisj₁₃ : Disjoint (a₁ +ᵥ stdFiber (M := M) p₁) (a₃ +ᵥ stdFiber (M := M) p₃))
    (hdisj₂₃ : Disjoint (a₂ +ᵥ stdFiber (M := M) p₂) (a₃ +ᵥ stdFiber (M := M) p₃)) :
    divSet (grid x₀ (topGridStep M)) ⊆ divSet (S ∩ grid x₀ (topGridStep M)) := by
  intro m hm
  rcases mem_divSet_iff.mp hm with ⟨u, hu, v, hv, rfl⟩
  have htop_M := topGridStep_dvd M
  have huv : u ∈ grid v (topGridStep M) := by
    rw [grid_eq_of_mem htop_M hv]
    exact hu
  have htop_dvd : topGridStep M ∣ Nat.gcd (u - v).val M := by
    rw [gcd_val_sub_comm dvd_rfl u v]
    exact Nat.dvd_gcd ((mem_grid_iff_dvd_val_sub htop_M).mp huv) htop_M
  exact mem_divSet_of_three_disjoint_fibers hM3 hp₁ hp₂ hp₃ h12 h13 h23 hsub₁ hsub₂ hsub₃
    hdisj₁₂ hdisj₁₃ hdisj₂₃ htop_dvd (Nat.gcd_dvd_right _ _)

/-- **Two-Direction Fiber Theorem**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) with
$\omega(M) \le 3$ and $\kappa$ is a fiber assignment on $A \cap \Lambda(x_0, D(M))$, then
$\kappa$ takes at most $2$ distinct prime directions on $A \cap \Lambda(x_0, D(M))$. -/
theorem IsTiling.card_image_le_two_of_isFiberAssignment [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) (hM3 : M.primeFactors.card ≤ 3) (x₀ : ZMod M) {κ : ZMod M → ℕ}
    (hκ : IsFiberAssignment (A ∩ grid x₀ (topGridStep M)) κ) :
    ((A ∩ grid x₀ (topGridStep M)).image κ).card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ ((A ∩ grid x₀ (topGridStep M)).image κ).card := by omega
  have himg_sub : (A ∩ grid x₀ (topGridStep M)).image κ ⊆ M.primeFactors := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact hκ.mem_primeFactors ha
  have hcard_eq3 : ((A ∩ grid x₀ (topGridStep M)).image κ).card = 3 :=
    le_antisymm ((Finset.card_le_card himg_sub).trans hM3) hge3
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, himg_eq⟩ := Finset.card_eq_three.mp hcard_eq3
  have hp₁_img : p₁ ∈ (A ∩ grid x₀ (topGridStep M)).image κ := by rw [himg_eq]; simp
  have hp₂_img : p₂ ∈ (A ∩ grid x₀ (topGridStep M)).image κ := by rw [himg_eq]; simp
  have hp₃_img : p₃ ∈ (A ∩ grid x₀ (topGridStep M)).image κ := by rw [himg_eq]; simp
  obtain ⟨a₁, ha₁, hκa₁⟩ := Finset.mem_image.mp hp₁_img
  obtain ⟨a₂, ha₂, hκa₂⟩ := Finset.mem_image.mp hp₂_img
  obtain ⟨a₃, ha₃, hκa₃⟩ := Finset.mem_image.mp hp₃_img
  have hp₁ : p₁ ∈ M.primeFactors := himg_sub hp₁_img
  have hp₂ : p₂ ∈ M.primeFactors := himg_sub hp₂_img
  have hp₃ : p₃ ∈ M.primeFactors := himg_sub hp₃_img
  have hp₁_prime := Nat.prime_of_mem_primeFactors hp₁
  have hp₂_prime := Nat.prime_of_mem_primeFactors hp₂
  have hp₃_prime := Nat.prime_of_mem_primeFactors hp₃
  have hsub₁ : a₁ +ᵥ stdFiber (M := M) p₁ ⊆ A ∩ grid x₀ (topGridStep M) :=
    hκa₁ ▸ hκ.vadd_stdFiber_subset ha₁
  have hsub₂ : a₂ +ᵥ stdFiber (M := M) p₂ ⊆ A ∩ grid x₀ (topGridStep M) :=
    hκa₂ ▸ hκ.vadd_stdFiber_subset ha₂
  have hsub₃ : a₃ +ᵥ stdFiber (M := M) p₃ ⊆ A ∩ grid x₀ (topGridStep M) :=
    hκa₃ ▸ hκ.vadd_stdFiber_subset ha₃
  have hdisj₁₂ : Disjoint (a₁ +ᵥ stdFiber (M := M) p₁) (a₂ +ᵥ stdFiber (M := M) p₂) := by
    simpa only [hκa₁, hκa₂] using
      hκ.disjoint_vadd_stdFiber_of_ne ha₁ ha₂ (by rw [hκa₁, hκa₂]; exact h12)
  have hdisj₁₃ : Disjoint (a₁ +ᵥ stdFiber (M := M) p₁) (a₃ +ᵥ stdFiber (M := M) p₃) := by
    simpa only [hκa₁, hκa₃] using
      hκ.disjoint_vadd_stdFiber_of_ne ha₁ ha₃ (by rw [hκa₁, hκa₃]; exact h13)
  have hdisj₂₃ : Disjoint (a₂ +ᵥ stdFiber (M := M) p₂) (a₃ +ᵥ stdFiber (M := M) p₃) := by
    simpa only [hκa₂, hκa₃] using
      hκ.disjoint_vadd_stdFiber_of_ne ha₂ ha₃ (by rw [hκa₂, hκa₃]; exact h23)
  have hB : ∀ m : ℕ, topGridStep M ∣ m → m ∣ M → m ≠ M → m ∉ divSet B := by
    intro m hm_top hm_M hm_ne hm_B
    have hm_A : m ∈ divSet A := by
      have hm_inter := mem_divSet_of_three_disjoint_fibers hM3 hp₁ hp₂ hp₃ h12 h13 h23
        hsub₁ hsub₂ hsub₃ hdisj₁₂ hdisj₁₃ hdisj₂₃ hm_top hm_M
      rcases mem_divSet_iff.mp hm_inter with ⟨u, hu, v, hv, rfl⟩
      exact mem_divSet_iff.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩
    have hmem_inter : m ∈ divSet A ∩ divSet B := Finset.mem_inter.mpr ⟨hm_A, hm_B⟩
    rw [h.divSet_inter_eq_singleton, Finset.mem_singleton] at hmem_inter
    exact hm_ne hmem_inter
  have ha₁_grid := (Finset.mem_inter.mp ha₁).2
  have ha₂_grid := (Finset.mem_inter.mp ha₂).2
  have ha₃_grid := (Finset.mem_inter.mp ha₃).2
  have hpf_eq := primeFactors_eq_triple hM3 hp₁ hp₂ hp₃ h12 h13 h23
  let tStar : ℕ → ℕ := fun q ↦
    if q = p₁ then topDigit a₂ p₁ else if q = p₂ then topDigit a₃ p₂ else topDigit a₁ q
  have htStar : ∀ q ∈ M.primeFactors, tStar q < q := fun q hq ↦ by
    dsimp only [tStar]
    split_ifs with h1 h2
    · subst h1; exact topDigit_lt a₂ hp₁_prime
    · subst h2; exact topDigit_lt a₃ hp₂_prime
    · exact topDigit_lt a₁ (Nat.prime_of_mem_primeFactors hq)
  set xStar := mkGridPoint M x₀ tStar
  have hxStar_grid : xStar ∈ grid x₀ (topGridStep M) := mkGridPoint_mem_grid x₀ htStar
  have hxStar_p₁ : topDigit xStar p₁ = topDigit a₂ p₁ := by
    rw [topDigit_mkGridPoint x₀ htStar hp₁]; simp [tStar]
  have hxStar_p₂ : topDigit xStar p₂ = topDigit a₃ p₂ := by
    rw [topDigit_mkGridPoint x₀ htStar hp₂]; simp [tStar, h12.symm]
  have hxStar_p₃ : topDigit xStar p₃ = topDigit a₁ p₃ := by
    rw [topDigit_mkGridPoint x₀ htStar hp₃]; simp [tStar, h13.symm, h23.symm]
  have hxStar_not : xStar ∉ A := by
    intro hxA
    have hx_inter : xStar ∈ A ∩ grid x₀ (topGridStep M) := Finset.mem_inter.mpr ⟨hxA, hxStar_grid⟩
    have hκx_mem := hκ.mem_primeFactors hx_inter
    rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hκx_mem
    have hit_contra : ∀ {pᵢ pⱼ : ℕ} {aⱼ : ZMod M} (hpᵢ : pᵢ ∈ M.primeFactors)
        (hpⱼ : pⱼ ∈ M.primeFactors) (hij : pᵢ ≠ pⱼ) (haⱼ_mem : aⱼ ∈ A ∩ grid x₀ (topGridStep M))
        (hκaⱼ : κ aⱼ = pⱼ) (hsubⱼ : aⱼ +ᵥ stdFiber (M := M) pⱼ ⊆ A ∩ grid x₀ (topGridStep M))
        (hκx : κ xStar = pᵢ)
        (hother : ∀ q ∈ M.primeFactors, q ≠ pᵢ → q ≠ pⱼ → topDigit xStar q = topDigit aⱼ q),
        False := by
      intro pᵢ pⱼ aⱼ hpᵢ hpⱼ hij haⱼ_mem hκaⱼ hsubⱼ hκx hother
      let tw : ℕ → ℕ := fun q ↦ if q = pᵢ then topDigit aⱼ pᵢ else topDigit xStar q
      have htw : ∀ q ∈ M.primeFactors, tw q < q := fun q hq ↦ by
        dsimp only [tw]
        split_ifs with hqᵢ
        · subst hqᵢ; exact topDigit_lt aⱼ (Nat.prime_of_mem_primeFactors hpᵢ)
        · exact topDigit_lt xStar (Nat.prime_of_mem_primeFactors hq)
      set w := mkGridPoint M x₀ tw
      have hw_grid : w ∈ grid x₀ (topGridStep M) := mkGridPoint_mem_grid x₀ htw
      have hw_xStar : w ∈ xStar +ᵥ stdFiber (M := M) pᵢ := by
        refine (mem_vadd_stdFiber_iff_topDigit hxStar_grid hpᵢ).mpr ⟨hw_grid, fun q hq hqᵢ ↦ ?_⟩
        rw [topDigit_mkGridPoint x₀ htw hq]; simp [tw, hqᵢ]
      have hw_aⱼ : w ∈ aⱼ +ᵥ stdFiber (M := M) pⱼ := by
        refine (mem_vadd_stdFiber_iff_topDigit (Finset.mem_inter.mp haⱼ_mem).2 hpⱼ).mpr
          ⟨hw_grid, fun q hq hqⱼ ↦ ?_⟩
        rw [topDigit_mkGridPoint x₀ htw hq]; dsimp only [tw]
        split_ifs with hqᵢ
        · rw [hqᵢ]
        · exact hother q hq hqᵢ hqⱼ
      have hw_inter : w ∈ A ∩ grid x₀ (topGridStep M) := hsubⱼ hw_aⱼ
      have h1 : κ w = pᵢ :=
        (hκ.eq_of_mem_vadd_stdFiber hx_inter hw_inter (by rwa [hκx])).trans hκx
      have h2 : κ w = pⱼ :=
        (hκ.eq_of_mem_vadd_stdFiber haⱼ_mem hw_inter (by rwa [hκaⱼ])).trans hκaⱼ
      exact hij (h1.symm.trans h2)
    rcases hκx_mem with hκ1 | hκ2 | hκ3
    · refine hit_contra hp₁ hp₃ h13 ha₃ hκa₃ hsub₃ hκ1 fun q hq hq1 hq3 ↦ ?_
      rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd rfl hq1
      · exact hxStar_p₂
      · exact absurd rfl hq3
    · refine hit_contra hp₂ hp₁ h12.symm ha₁ hκa₁ hsub₁ hκ2 fun q hq hq2 hq1 ↦ ?_
      rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd rfl hq1
      · exact absurd rfl hq2
      · exact hxStar_p₃
    · refine hit_contra hp₃ hp₂ h23.symm ha₂ hκa₂ hsub₂ hκ3 fun q hq hq3 hq2 ↦ ?_
      rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact hxStar_p₁
      · exact absurd rfl hq2
      · exact absurd rfl hq3
  have hc12 : topDigit a₁ p₃ ≠ topDigit a₂ p₃ :=
    topDigit_ne_of_disjoint_fibers ha₁_grid ha₂_grid hp₁ hp₂ hp₃ hM3 h12 h13 h23 hdisj₁₂
  have hc13 : topDigit a₁ p₂ ≠ topDigit a₃ p₂ :=
    topDigit_ne_of_disjoint_fibers ha₁_grid ha₃_grid hp₁ hp₃ hp₂ hM3 h13 h12 h23.symm hdisj₁₃
  have hc23 : topDigit a₂ p₁ ≠ topDigit a₃ p₁ :=
    topDigit_ne_of_disjoint_fibers ha₂_grid ha₃_grid hp₂ hp₃ hp₁ hM3 h23 h12.symm h13.symm hdisj₂₃
  have hnb : ∀ {pᵢ pⱼ pₖ : ℕ} {aᵢ : ZMod M} (hpᵢ : pᵢ ∈ M.primeFactors) (hpⱼ : pⱼ ∈ M.primeFactors)
      (hpₖ : pₖ ∈ M.primeFactors) (hij : pᵢ ≠ pⱼ) (hik : pᵢ ≠ pₖ) (hjk : pⱼ ≠ pₖ)
      (haᵢ_grid : aᵢ ∈ grid x₀ (topGridStep M))
      (hsubᵢ : aᵢ +ᵥ stdFiber (M := M) pᵢ ⊆ A ∩ grid x₀ (topGridStep M))
      (hd_lt : topDigit xStar pᵢ < pᵢ) (hk_eq : topDigit xStar pₖ = topDigit aᵢ pₖ)
      (hj_ne : topDigit xStar pⱼ ≠ topDigit aᵢ pⱼ),
      ∃ w ∈ A, Nat.gcd (xStar - w).val M = M / pⱼ := by
    intro pᵢ pⱼ pₖ aᵢ hpᵢ hpⱼ hpₖ hij hik hjk haᵢ_grid hsubᵢ hd_lt hk_eq hj_ne
    have hpⱼ_prime := Nat.prime_of_mem_primeFactors hpⱼ
    have hpⱼ_M := Nat.dvd_of_mem_primeFactors hpⱼ
    obtain ⟨w, hw_mem, hw_dig⟩ :=
      exists_mem_vadd_stdFiber_topDigit_eq haᵢ_grid hpᵢ hd_lt
    have hw_inter := hsubᵢ hw_mem
    have hw_other := ((mem_vadd_stdFiber_iff_topDigit haᵢ_grid hpᵢ).mp hw_mem).2
    have hM_div_ne : M / pⱼ ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpⱼ_M) hpⱼ_prime.pos).ne'
    have hfac_div : ∀ q ∈ M.primeFactors,
        (if topDigit xStar q = topDigit w q then M.factorization q else M.factorization q - 1) =
          (M / pⱼ).factorization q := fun q hq ↦ by
      have hadd : M.factorization q = pⱼ.factorization q + (M / pⱼ).factorization q := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpⱼ_M]
        rw [Nat.factorization_mul hpⱼ_prime.ne_zero hM_div_ne, Finsupp.add_apply]
      rw [hpⱼ_prime.factorization, Finsupp.single_apply] at hadd
      have hpf' := primeFactors_eq_triple hM3 hpᵢ hpⱼ hpₖ hij hik hjk
      rw [hpf', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · simp only [hw_dig.symm, ↓reduceIte]; simp [hij.symm] at hadd; omega
      · rw [hw_other q hpⱼ hij.symm]; simp only [hj_ne, ↓reduceIte]; simp at hadd; omega
      · rw [hw_other q hpₖ hik.symm]; simp only [hk_eq, ↓reduceIte]; simp [hjk] at hadd; omega
    exact ⟨w, (Finset.mem_inter.mp hw_inter).1,
      gcd_val_sub_eq_of_grid hxStar_grid (Finset.mem_inter.mp hw_inter).2
        (Nat.div_dvd_of_dvd hpⱼ_M) hM_div_ne hfac_div⟩
  have hA : ∀ p ∈ M.primeFactors, ∃ a ∈ A, Nat.gcd (xStar - a).val M = M / p := by
    intro p hp
    rw [hpf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hnb hp₃ hp₁ hp₂ h13.symm h23.symm h12 ha₃_grid hsub₃
        (topDigit_lt xStar hp₃_prime) hxStar_p₂ (by rw [hxStar_p₁]; exact hc23)
    · exact hnb hp₁ hp₂ hp₃ h12 h13 h23 ha₁_grid hsub₁
        (topDigit_lt xStar hp₁_prime) hxStar_p₃ (by rw [hxStar_p₂]; exact hc13.symm)
    · exact hnb hp₂ hp₃ hp₁ h23 h12.symm h13.symm ha₂_grid hsub₂
        (topDigit_lt xStar hp₂_prime) hxStar_p₁ (by rw [hxStar_p₃]; exact hc12)
  exact hxStar_not (h.mem_of_forall_prime_exists_gcd_eq_div hB hA)

/-- Fiber-union formulation of the two-direction theorem: when $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
with $2 \le \omega(M) \le 3$ and $A \cap \Lambda(x_0, D(M))$ admits a fiber assignment, there exist
distinct primes $p, q \mid M$ and disjoint sets $A_1, A_2$ with
$A \cap \Lambda(x_0, D(M)) = A_1 \cup A_2$, each top-fibered (and $M$-fibered of multiplicity $1$)
in directions $p$ and $q$ respectively. -/
theorem IsTiling.exists_two_primes_fiber_union_of_grid [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) (hM2 : 2 ≤ M.primeFactors.card) (hM3 : M.primeFactors.card ≤ 3)
    (x₀ : ZMod M) {κ : ZMod M → ℕ}
    (hκ : IsFiberAssignment (A ∩ grid x₀ (topGridStep M)) κ) :
    ∃ p ∈ M.primeFactors, ∃ q ∈ M.primeFactors, p ≠ q ∧
      ∃ A₁ A₂ : Finset (ZMod M), Disjoint A₁ A₂ ∧
        A ∩ grid x₀ (topGridStep M) = A₁ ∪ A₂ ∧
        IsTopFibered p A₁ ∧ IsTopFibered q A₂ ∧
        IsNFiberedWithMult M p 1 A₁ ∧ IsNFiberedWithMult M q 1 A₂ := by
  classical
  set S := A ∩ grid x₀ (topGridStep M)
  have hle2 : (S.image κ).card ≤ 2 := h.card_image_le_two_of_isFiberAssignment hM3 x₀ hκ
  have himg_sub : S.image κ ⊆ M.primeFactors := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact hκ.mem_primeFactors ha
  have hex_pq : ∃ p ∈ M.primeFactors, ∃ q ∈ M.primeFactors, p ≠ q ∧ S.image κ ⊆ {p, q} := by
    by_cases h0 : (S.image κ).card = 0
    · rw [Finset.card_eq_zero] at h0
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < M.primeFactors.card)
      exact ⟨p, hp, q, hq, hpq, by rw [h0]; exact Finset.empty_subset _⟩
    · by_cases h1 : (S.image κ).card = 1
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hp : p ∈ M.primeFactors := himg_sub (hp_eq ▸ Finset.mem_singleton_self p)
        have hpos_erase : 0 < (M.primeFactors.erase p).card := by
          rw [Finset.card_erase_of_mem hp]; omega
        obtain ⟨q, hq_erase⟩ := Finset.card_pos.mp hpos_erase
        rcases Finset.mem_erase.mp hq_erase with ⟨hqp, hq⟩
        exact ⟨p, hp, q, hq, hqp.symm, by rw [hp_eq]; simp⟩
      · have h2 : (S.image κ).card = 2 := by omega
        obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
        exact ⟨p, himg_sub (hpq_eq ▸ by simp), q, himg_sub (hpq_eq ▸ by simp), hpq,
          by rw [hpq_eq]⟩
  obtain ⟨p, hp, q, hq, hpq, hsub⟩ := hex_pq
  let A₁ := S.filter fun a ↦ κ a = p
  let A₂ := S.filter fun a ↦ κ a = q
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
    hpq ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hunion : S = A₁ ∪ A₂ := by
    ext a
    simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ha.elim And.left And.left⟩
    have hmem : κ a ∈ ({p, q} : Finset ℕ) := hsub (Finset.mem_image_of_mem _ ha)
    rcases Finset.mem_insert.mp hmem with hκp | hκq
    · exact Or.inl ⟨ha, hκp⟩
    · exact Or.inr ⟨ha, Finset.mem_singleton.mp hκq⟩
  have htop₁ : IsTopFibered p A₁ := hκ.isTopFibered_filter p
  have htop₂ : IsTopFibered q A₂ := hκ.isTopFibered_filter q
  have hnfib₁ : IsNFiberedWithMult M p 1 A₁ :=
    (isNFiberedWithMult_self_one_iff_isTopFibered (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) A₁).mpr htop₁
  have hnfib₂ : IsNFiberedWithMult M q 1 A₂ :=
    (isNFiberedWithMult_self_one_iff_isTopFibered (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq) A₂).mpr htop₂
  exact ⟨p, hp, q, hq, hpq, A₁, A₂, hdisj, hunion, htop₁, htop₂, hnfib₁, hnfib₂⟩

/-- Every prime direction $p$ appearing in the image of a fiber assignment on
$A \cap \Lambda(x_0, D(M))$ forces $M / p \notin \mathrm{Div}(B)$ when
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.div_prime_notMem_divSet_right_of_isFiberAssignment [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {x₀ : ZMod M} {κ : ZMod M → ℕ}
    (hκ : IsFiberAssignment (A ∩ grid x₀ (topGridStep M)) κ) {p : ℕ}
    (hp_img : p ∈ (A ∩ grid x₀ (topGridStep M)).image κ) :
    M / p ∉ divSet B := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp_img
  have hp := hκ.mem_primeFactors ha
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpM := Nat.dvd_of_mem_primeFactors hp
  have h1_lt : 1 < κ a := hp_prime.one_lt
  have ha' : a + ((1 * (M / κ a) : ℕ) : ZMod M) ∈ A := by
    refine (Finset.mem_inter.mp (hκ.vadd_stdFiber_subset ha ?_)).1
    exact Finset.mem_vadd_finset.mpr ⟨_, mem_stdFiber_iff.mpr ⟨1, h1_lt, rfl⟩, rfl⟩
  have hdiv_lt : M / κ a < M := Nat.div_lt_self (NeZero.pos M) h1_lt
  have hgcd : Nat.gcd ((a + ((1 * (M / κ a) : ℕ) : ZMod M)) - a).val M = M / κ a := by
    rw [one_mul, add_sub_cancel_left, val_natCast_of_lt hdiv_lt]
    exact Nat.gcd_eq_left (Nat.div_dvd_of_dvd hpM)
  have hm_A : M / κ a ∈ divSet A :=
    mem_divSet_iff.mpr ⟨_, ha', a, (Finset.mem_inter.mp ha).1, hgcd⟩
  intro hm_B
  have hmem := h.divSet_inter_eq_singleton ▸ Finset.mem_inter.mpr ⟨hm_A, hm_B⟩
  rw [Finset.mem_singleton] at hmem
  exact hdiv_lt.ne hmem

end TwoDirectionRigidity

/-! ### Concrete Witnesses on `ZMod 12`, `ZMod 30`, and `ZMod 60` -/

section FiberAssignmentWitnesses

/-- Positive and sharpness witnesses on $\mathbb{Z}/12\mathbb{Z}$ for No Missing Joints
(`IsTiling.mem_of_forall_prime_exists_gcd_eq_div`):
1. With $A = \{0, 2, 4, 6, 8, 10\}$ and $B = \{0, 1\}$, $A \oplus B = \mathbb{Z}/12\mathbb{Z}$,
   $\mathrm{Div}(B) = \{1, 12\}$ excludes all proper divisors divisible by $D(12) = 2$, and
   $0$ has neighbors $6, 4 \in A$ at $12 / 2 = 6$ and $12 / 3 = 4$, giving $0 \in A$.
2. With $A' = \{0, 1, 2, 3\}$ and $B' = \{0, 4, 8\}$, $A' \oplus B' = \mathbb{Z}/12\mathbb{Z}$
   and $x = 6 \notin A'$ has neighbors $0, 2 \in A'$ at $12 / 2 = 6$ and $12 / 3 = 4$, showing
   the hypothesis on $\mathrm{Div}(B')$ cannot be omitted (here $4 \in \mathrm{Div}(B')$). -/
theorem noMissingJoints_witness_and_sharpness_zmod_twelve :
    (∃ A B : Finset (ZMod 12), IsTiling A B ∧
      (∀ m : ℕ, topGridStep 12 ∣ m → m ∣ 12 → m ≠ 12 → m ∉ divSet B) ∧
      (∀ p ∈ (12 : ℕ).primeFactors, ∃ a ∈ A, Nat.gcd ((0 : ZMod 12) - a).val 12 = 12 / p) ∧
      (0 : ZMod 12) ∈ A) ∧
    (∃ A' B' : Finset (ZMod 12), IsTiling A' B' ∧
      (6 : ZMod 12) ∉ A' ∧
      (∀ p ∈ (12 : ℕ).primeFactors, ∃ a ∈ A', Nat.gcd ((6 : ZMod 12) - a).val 12 = 12 / p) ∧
      (topGridStep 12 ∣ 4 ∧ 4 ∣ 12 ∧ 4 ≠ 12 ∧ 4 ∈ divSet B')) := by
  have hpf12 : (12 : ℕ).primeFactors = {2, 3} := by
    change (2 ^ 2 * 3 : ℕ).primeFactors = {2, 3}
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow 2 (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  refine ⟨?_, ?_⟩
  · let A : Finset (ZMod 12) := {0, 2, 4, 6, 8, 10}
    let B : Finset (ZMod 12) := {0, 1}
    have htil : IsTiling A B := by
      rw [isTiling_iff_weightConv_setWeight]; ext z; fin_cases z <;> decide
    have hdivB : divSet B = {1, 12} := by decide
    have hB : ∀ m : ℕ, topGridStep 12 ∣ m → m ∣ 12 → m ≠ 12 → m ∉ divSet B := by
      intro m htop hm hne hmB
      rw [hdivB, Finset.mem_insert, Finset.mem_singleton] at hmB
      rcases hmB with rfl | rfl
      · exact absurd htop (by rw [topGridStep_def, hpf12]; decide)
      · exact hne rfl
    have hA : ∀ p ∈ (12 : ℕ).primeFactors,
        ∃ a ∈ A, Nat.gcd ((0 : ZMod 12) - a).val 12 = 12 / p := by
      intro p hp
      rw [hpf12, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨6, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
    exact ⟨A, B, htil, hB, hA, htil.mem_of_forall_prime_exists_gcd_eq_div hB hA⟩
  · let A' : Finset (ZMod 12) := {0, 1, 2, 3}
    let B' : Finset (ZMod 12) := {0, 4, 8}
    have htil' : IsTiling A' B' := by
      rw [isTiling_iff_weightConv_setWeight]; ext z; fin_cases z <;> decide
    have hA' : ∀ p ∈ (12 : ℕ).primeFactors,
        ∃ a ∈ A', Nat.gcd ((6 : ZMod 12) - a).val 12 = 12 / p := by
      intro p hp
      rw [hpf12, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
    exact ⟨A', B', htil', by decide, hA',
      ⟨by rw [topGridStep_def, hpf12]; decide, by decide, by decide, by decide⟩⟩

private lemma primeFactors_thirty : (30 : ℕ).primeFactors = {2, 3, 5} := by
  change (2 * 3 * 5 : ℕ).primeFactors = {2, 3, 5}
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
    (by decide : Nat.Prime 5).primeFactors]
  rfl

/-- Non-tiling three-direction obstruction witness on $\mathbb{Z}/30\mathbb{Z}$ ($D(30) = 1$,
$\Lambda(0, 1) = \mathbb{Z}/30\mathbb{Z}$): the union
$S = \{0, 15\} \cup \{1, 11, 21\} \cup \{2, 8, 14, 20, 26\}$ of three disjoint fibers in
directions $2, 3, 5$ admits a $3$-direction fiber assignment, realizes every divisor of $30$
in $\mathrm{Div}(S)$ via `divSet_subset_divSet_of_three_disjoint_fibers`, and cannot tile
$\mathbb{Z}/30\mathbb{Z}$ with any complement $B$. -/
theorem three_disjoint_fibers_not_isTiling_zmod_thirty :
    ∃ S : Finset (ZMod 30), ∃ κ : ZMod 30 → ℕ,
      IsFiberAssignment (S ∩ grid 0 (topGridStep 30)) κ ∧
      ((S ∩ grid 0 (topGridStep 30)).image κ).card = 3 ∧
      divSet (grid (0 : ZMod 30) (topGridStep 30)) ⊆
        divSet (S ∩ grid 0 (topGridStep 30)) ∧
      ∀ B : Finset (ZMod 30), ¬ IsTiling S B := by
  let L₁ : Finset (ZMod 30) := {0, 15}
  let L₂ : Finset (ZMod 30) := {1, 11, 21}
  let L₃ : Finset (ZMod 30) := {2, 8, 14, 20, 26}
  let S : Finset (ZMod 30) := L₁ ∪ L₂ ∪ L₃
  let κ : ZMod 30 → ℕ := fun x ↦ if x ∈ L₁ then 2 else if x ∈ L₂ then 3 else 5
  have htop : topGridStep 30 = 1 := by rw [topGridStep_def, primeFactors_thirty]; decide
  have hgrid : grid (0 : ZMod 30) (topGridStep 30) = Finset.univ := by
    rw [htop]; ext z; simp [mem_grid_iff]
  have hinter : S ∩ grid 0 (topGridStep 30) = S := by rw [hgrid, Finset.inter_univ]
  have hL₁ : L₁ = (0 : ZMod 30) +ᵥ stdFiber (M := 30) 2 := by rw [stdFiber_def]; decide
  have hL₂ : L₂ = (1 : ZMod 30) +ᵥ stdFiber (M := 30) 3 := by rw [stdFiber_def]; decide
  have hL₃ : L₃ = (2 : ZMod 30) +ᵥ stdFiber (M := 30) 5 := by rw [stdFiber_def]; decide
  have hκ : IsFiberAssignment (S ∩ grid 0 (topGridStep 30)) κ := by
    rw [hinter, isFiberAssignment_iff]
    refine ⟨fun a _ ↦ ?_, fun a ha ↦ ?_, fun a ha a' _ ha'mem ↦ ?_⟩
    · rw [primeFactors_thirty]; dsimp only [κ]; split_ifs <;> decide
    · by_cases h1 : a ∈ L₁
      · simp only [κ, h1, ↓reduceIte]
        rw [vadd_stdFiber_eq_of_mem Nat.prime_two (by decide) (hL₁ ▸ h1), ← hL₁]
        exact Finset.subset_union_left.trans Finset.subset_union_left
      · by_cases h2 : a ∈ L₂
        · simp only [κ, h1, h2, ↓reduceIte]
          rw [vadd_stdFiber_eq_of_mem Nat.prime_three (by decide) (hL₂ ▸ h2), ← hL₂]
          exact Finset.subset_union_right.trans Finset.subset_union_left
        · have h3 : a ∈ L₃ := by simp only [S, Finset.mem_union] at ha; tauto
          simp only [κ, h1, h2, ↓reduceIte]
          rw [vadd_stdFiber_eq_of_mem (by decide : Nat.Prime 5) (by decide) (hL₃ ▸ h3), ← hL₃]
          exact Finset.subset_union_right
    · by_cases h1 : a ∈ L₁
      · simp only [κ, h1, ↓reduceIte] at ha'mem ⊢
        rw [vadd_stdFiber_eq_of_mem Nat.prime_two (by decide) (hL₁ ▸ h1), ← hL₁] at ha'mem
        simp only [ha'mem, ↓reduceIte]
      · by_cases h2 : a ∈ L₂
        · simp only [κ, h1, h2, ↓reduceIte] at ha'mem ⊢
          rw [vadd_stdFiber_eq_of_mem Nat.prime_three (by decide) (hL₂ ▸ h2), ← hL₂] at ha'mem
          have hnot1 : a' ∉ L₁ :=
            fun h ↦ Finset.disjoint_left.mp (by decide : Disjoint L₁ L₂) h ha'mem
          simp only [hnot1, ha'mem, ↓reduceIte]
        · have h3 : a ∈ L₃ := by simp only [S, Finset.mem_union] at ha; tauto
          simp only [κ, h1, h2, ↓reduceIte] at ha'mem ⊢
          rw [vadd_stdFiber_eq_of_mem (by decide : Nat.Prime 5) (by decide) (hL₃ ▸ h3), ← hL₃]
            at ha'mem
          have hnot1 : a' ∉ L₁ :=
            fun h ↦ Finset.disjoint_left.mp (by decide : Disjoint L₁ L₃) h ha'mem
          have hnot2 : a' ∉ L₂ :=
            fun h ↦ Finset.disjoint_left.mp (by decide : Disjoint L₂ L₃) h ha'mem
          simp only [hnot1, hnot2, ↓reduceIte]
  have himg : (S ∩ grid 0 (topGridStep 30)).image κ = {2, 3, 5} := by
    rw [hinter]; ext r; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨a, _, ha⟩ ↦ ?_, ?_⟩
    · dsimp only [κ] at ha; split_ifs at ha <;> simp [ha.symm]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
  have himg_card : ((S ∩ grid 0 (topGridStep 30)).image κ).card = 3 := by rw [himg]; decide
  have hM3 : (30 : ℕ).primeFactors.card ≤ 3 := by rw [primeFactors_thirty]; decide
  have hdiv : divSet (grid (0 : ZMod 30) (topGridStep 30)) ⊆
      divSet (S ∩ grid 0 (topGridStep 30)) := by
    refine divSet_subset_divSet_of_three_disjoint_fibers hM3 (a₁ := 0) (a₂ := 1) (a₃ := 2)
      (p₁ := 2) (p₂ := 3) (p₃ := 5) (by rw [primeFactors_thirty]; simp)
      (by rw [primeFactors_thirty]; simp) (by rw [primeFactors_thirty]; simp)
      (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hinter, ← hL₁]; exact Finset.subset_union_left.trans Finset.subset_union_left
    · rw [hinter, ← hL₂]; exact Finset.subset_union_right.trans Finset.subset_union_left
    · rw [hinter, ← hL₃]; exact Finset.subset_union_right
    · rw [← hL₁, ← hL₂]; decide
    · rw [← hL₁, ← hL₃]; decide
    · rw [← hL₂, ← hL₃]; decide
  refine ⟨S, κ, hκ, himg_card, hdiv, fun B htil ↦ ?_⟩
  have hle2 := htil.card_image_le_two_of_isFiberAssignment hM3 0 hκ
  omega

/-- Genuine two-direction non-1-fibered witness on $\mathbb{Z}/30\mathbb{Z}$:
$S_2 = \{0, 15\} \cup \{1, 11, 21\}$ admits a $2$-direction fiber assignment with image $\{2, 3\}$,
yet is not top-fibered in any single prime direction $p \mid 30$. -/
theorem two_direction_non_one_fibered_zmod_thirty :
    ∃ S : Finset (ZMod 30), ∃ κ : ZMod 30 → ℕ,
      IsFiberAssignment S κ ∧ (S.image κ).card = 2 ∧
      ∀ p ∈ (30 : ℕ).primeFactors, ¬ IsTopFibered p S := by
  let L₁ : Finset (ZMod 30) := {0, 15}
  let L₂ : Finset (ZMod 30) := {1, 11, 21}
  let S : Finset (ZMod 30) := L₁ ∪ L₂
  let κ : ZMod 30 → ℕ := fun x ↦ if x ∈ L₁ then 2 else 3
  have hL₁ : L₁ = (0 : ZMod 30) +ᵥ stdFiber (M := 30) 2 := by rw [stdFiber_def]; decide
  have hL₂ : L₂ = (1 : ZMod 30) +ᵥ stdFiber (M := 30) 3 := by rw [stdFiber_def]; decide
  have hκ : IsFiberAssignment S κ := by
    rw [isFiberAssignment_iff]
    refine ⟨fun a _ ↦ ?_, fun a ha ↦ ?_, fun a ha a' _ ha'mem ↦ ?_⟩
    · rw [primeFactors_thirty]; dsimp only [κ]; split_ifs <;> decide
    · by_cases h1 : a ∈ L₁
      · simp only [κ, h1, ↓reduceIte]
        rw [vadd_stdFiber_eq_of_mem Nat.prime_two (by decide) (hL₁ ▸ h1), ← hL₁]
        exact Finset.subset_union_left
      · have h2 : a ∈ L₂ := (Finset.mem_union.mp ha).resolve_left h1
        simp only [κ, h1, ↓reduceIte]
        rw [vadd_stdFiber_eq_of_mem Nat.prime_three (by decide) (hL₂ ▸ h2), ← hL₂]
        exact Finset.subset_union_right
    · by_cases h1 : a ∈ L₁
      · simp only [κ, h1, ↓reduceIte] at ha'mem ⊢
        rw [vadd_stdFiber_eq_of_mem Nat.prime_two (by decide) (hL₁ ▸ h1), ← hL₁] at ha'mem
        simp only [ha'mem, ↓reduceIte]
      · have h2 : a ∈ L₂ := (Finset.mem_union.mp ha).resolve_left h1
        simp only [κ, h1, ↓reduceIte] at ha'mem ⊢
        rw [vadd_stdFiber_eq_of_mem Nat.prime_three (by decide) (hL₂ ▸ h2), ← hL₂] at ha'mem
        have hnot1 : a' ∉ L₁ :=
          fun h ↦ Finset.disjoint_left.mp (by decide : Disjoint L₁ L₂) h ha'mem
        simp only [hnot1, ↓reduceIte]
  have himg : S.image κ = {2, 3} := by
    ext r; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨a, _, ha⟩ ↦ ?_, ?_⟩
    · dsimp only [κ] at ha; split_ifs at ha <;> simp [ha.symm]
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  refine ⟨S, κ, hκ, by rw [himg]; decide, fun p hp htop ↦ ?_⟩
  rw [primeFactors_thirty, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
  rw [isTopFibered_iff] at htop
  rcases hp with rfl | rfl | rfl
  · have h16 : (16 : ZMod 30) ∈ grid (1 : ZMod 30) (30 / 2) := mem_grid_iff.mpr ⟨1, by decide⟩
    exact absurd (htop 1 (by decide) h16) (by decide)
  · have h10 : (10 : ZMod 30) ∈ grid (0 : ZMod 30) (30 / 3) := mem_grid_iff.mpr ⟨1, by decide⟩
    exact absurd (htop 0 (by decide) h10) (by decide)
  · have h6 : (6 : ZMod 30) ∈ grid (0 : ZMod 30) (30 / 5) := mem_grid_iff.mpr ⟨1, by decide⟩
    exact absurd (htop 0 (by decide) h6) (by decide)

private lemma primeFactors_sixty : (60 : ℕ).primeFactors = {2, 3, 5} := by
  change (2 ^ 2 * 3 * 5 : ℕ).primeFactors = {2, 3, 5}
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors, (by decide : Nat.Prime 5).primeFactors]
  rfl

/-- Nontrivial two-direction tiling witness on $\mathbb{Z}/60\mathbb{Z}$
($60 = 2^2 \cdot 3 \cdot 5$, $D(60) = 2$):
$A = \{x \in \mathbb{Z}/60\mathbb{Z} : \widetilde{x} \bmod 10 \in \{0, 1, 2, 3, 9\}\}$
and $B = \{0, 5\}$ satisfy $A \oplus B = \mathbb{Z}/60\mathbb{Z}$ with $|A| = 30$, $|B| = 2$,
and $A \cap \Lambda(0, 2) = \{x : \widetilde{x} \bmod 10 = 0\} \sqcup
\{x : \widetilde{x} \bmod 10 = 2\}$ admits a genuine two-direction fiber assignment in
directions $2$ and $3$. -/
theorem two_direction_fiber_union_witness_zmod_sixty :
    ∃ A B : Finset (ZMod 60), IsTiling A B ∧ A.card = 30 ∧ B.card = 2 ∧
      ∃ κ : ZMod 60 → ℕ, IsFiberAssignment (A ∩ grid 0 (topGridStep 60)) κ ∧
        ((A ∩ grid 0 (topGridStep 60)).image κ).card = 2 ∧
        ∃ A₁ A₂ : Finset (ZMod 60), A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧
          A ∩ grid 0 (topGridStep 60) = A₁ ∪ A₂ ∧ IsTopFibered 2 A₁ ∧ IsTopFibered 3 A₂ := by
  let A : Finset (ZMod 60) :=
    Finset.univ.filter fun x : ZMod 60 ↦ x.val % 10 ∈ ({0, 1, 2, 3, 9} : Finset ℕ)
  let B : Finset (ZMod 60) := {0, 5}
  have hmemA : ∀ x : ZMod 60, x ∈ A ↔ x.val % 10 = 0 ∨ x.val % 10 = 1 ∨
      x.val % 10 = 2 ∨ x.val % 10 = 3 ∨ x.val % 10 = 9 := fun x ↦ by
    simp [A]
  have hadd5 : ∀ x : ZMod 60, (x + (5 : ZMod 60)).val % 10 = (x.val + 5) % 10 := fun x ↦ by
    rw [ZMod.val_add, show (5 : ZMod 60).val = 5 by decide,
      Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 60)]
  have hsub5 : ∀ x : ZMod 60, (x - (5 : ZMod 60)).val % 10 = (x.val + 5) % 10 := fun x ↦ by
    have heq : x - (5 : ZMod 60) = x + (55 : ZMod 60) := by
      rw [sub_eq_add_neg, show -(5 : ZMod 60) = 55 by decide]
    rw [heq, ZMod.val_add, show (55 : ZMod 60).val = 55 by decide,
      Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 60)]
    omega
  have htil : IsTiling A B := by
    rw [isTiling_iff_existsUnique]
    intro z
    by_cases hz : z ∈ A
    · refine ⟨(z, 0), ⟨Finset.mem_product.mpr ⟨hz, by simp [B]⟩, add_zero z⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨hab, habz⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · ext <;> simp_all
      · exfalso
        dsimp only at ha habz
        rw [hmemA] at ha hz
        rw [← habz, hadd5] at hz
        omega
    · refine ⟨(z - 5, 5), ⟨Finset.mem_product.mpr ⟨?_, by simp [B]⟩, sub_add_cancel z 5⟩, ?_⟩
      · rw [hmemA, hsub5]
        rw [hmemA] at hz
        omega
      · rintro ⟨a, b⟩ ⟨hab, habz⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exfalso; dsimp only at ha habz; rw [add_zero] at habz; exact hz (habz ▸ ha)
        · dsimp only at habz
          ext
          · exact eq_sub_of_add_eq habz
          · rfl
  have hcardB : B.card = 2 := by decide
  have hcardA : A.card = 30 := by
    have hmul := htil.card_mul_card
    rw [hcardB] at hmul
    omega
  have htop60 : topGridStep 60 = 2 := by rw [topGridStep_def, primeFactors_sixty]; decide
  have hgrid2 : ∀ x : ZMod 60, x ∈ grid (0 : ZMod 60) (topGridStep 60) ↔ x.val % 2 = 0 := fun x ↦ by
    rw [htop60, mem_grid_iff_mod_eq (by decide : 2 ∣ 60)]; simp
  let A₁ : Finset (ZMod 60) := Finset.univ.filter fun x : ZMod 60 ↦ x.val % 10 = 0
  let A₂ : Finset (ZMod 60) := Finset.univ.filter fun x : ZMod 60 ↦ x.val % 10 = 2
  have hinter : A ∩ grid 0 (topGridStep 60) = A₁ ∪ A₂ := by
    ext x
    simp only [A₁, A₂, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, hmemA, hgrid2]
    omega
  have hmod10_add : ∀ (x : ZMod 60) (k : ℕ),
      (x + ((k * 10 : ℕ) : ZMod 60)).val % 10 = x.val % 10 := fun x k ↦ by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 60)]
    omega
  let κ : ZMod 60 → ℕ := fun x ↦ if x.val % 10 = 0 then 2 else 3
  have hκ : IsFiberAssignment (A ∩ grid 0 (topGridStep 60)) κ := by
    rw [hinter, isFiberAssignment_iff]
    refine ⟨fun a _ ↦ ?_, fun a ha ↦ ?_, fun a ha a' _ ha'mem ↦ ?_⟩
    · rw [primeFactors_sixty]; dsimp only [κ]; split_ifs <;> decide
    · intro z hz
      rcases Finset.mem_vadd_finset.mp hz with ⟨f, hf, rfl⟩
      rcases mem_stdFiber_iff.mp hf with ⟨k, _, rfl⟩
      by_cases h0 : a.val % 10 = 0
      · simp only [κ, h0, ↓reduceIte]
        have hmod : (a + ((k * (60 / 2) : ℕ) : ZMod 60)).val % 10 = a.val % 10 := by
          simpa only [show k * (60 / 2) = (k * 3) * 10 by ring] using hmod10_add a (k * 3)
        rw [vadd_eq_add, Finset.mem_union]
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.trans h0⟩)
      · have h2 : a.val % 10 = 2 := by
          rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact absurd (Finset.mem_filter.mp ha1).2 h0
          · exact (Finset.mem_filter.mp ha2).2
        simp only [κ, h0, ↓reduceIte]
        have hmod : (a + ((k * (60 / 3) : ℕ) : ZMod 60)).val % 10 = a.val % 10 := by
          simpa only [show k * (60 / 3) = (k * 2) * 10 by ring] using hmod10_add a (k * 2)
        rw [vadd_eq_add, Finset.mem_union]
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.trans h2⟩)
    · rcases Finset.mem_vadd_finset.mp ha'mem with ⟨f, hf, ha'eq⟩
      rcases mem_stdFiber_iff.mp hf with ⟨k, _, rfl⟩
      by_cases h0 : a.val % 10 = 0
      · simp only [κ, h0, ↓reduceIte] at ha'eq ⊢
        have hmod : (a + ((k * (60 / 2) : ℕ) : ZMod 60)).val % 10 = a.val % 10 := by
          simpa only [show k * (60 / 2) = (k * 3) * 10 by ring] using hmod10_add a (k * 3)
        rw [← ha'eq, vadd_eq_add]
        simp only [hmod.trans h0, ↓reduceIte]
      · have h2 : a.val % 10 = 2 := by
          rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact absurd (Finset.mem_filter.mp ha1).2 h0
          · exact (Finset.mem_filter.mp ha2).2
        simp only [κ, h0, ↓reduceIte] at ha'eq ⊢
        have hmod : (a + ((k * (60 / 3) : ℕ) : ZMod 60)).val % 10 = a.val % 10 := by
          simpa only [show k * (60 / 3) = (k * 2) * 10 by ring] using hmod10_add a (k * 2)
        have hne : (a + ((k * (60 / 3) : ℕ) : ZMod 60)).val % 10 ≠ 0 := by rw [hmod, h2]; decide
        rw [← ha'eq, vadd_eq_add]
        simp only [hne, ↓reduceIte]
  have himg : (A ∩ grid 0 (topGridStep 60)).image κ = {2, 3} := by
    rw [hinter]; ext r
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨a, _, ha⟩ ↦ ?_, ?_⟩
    · dsimp only [κ] at ha; split_ifs at ha <;> simp [ha.symm]
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (by decide), by decide⟩
      · exact ⟨2, Or.inr (by decide), by decide⟩
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    omega
  have hA₁_eq : A₁ = (A ∩ grid 0 (topGridStep 60)).filter fun x ↦ κ x = 2 := by
    ext x
    simp only [hinter, Finset.mem_filter, Finset.mem_union, A₁, A₂, Finset.mem_univ, true_and, κ]
    split_ifs with h0 <;> omega
  have hA₂_eq : A₂ = (A ∩ grid 0 (topGridStep 60)).filter fun x ↦ κ x = 3 := by
    ext x
    simp only [hinter, Finset.mem_filter, Finset.mem_union, A₁, A₂, Finset.mem_univ, true_and, κ]
    split_ifs with h0 <;> omega
  have htop₁ : IsTopFibered 2 A₁ := hA₁_eq ▸ hκ.isTopFibered_filter 2
  have htop₂ : IsTopFibered 3 A₂ := hA₂_eq ▸ hκ.isTopFibered_filter 3
  exact ⟨A, B, htil, hcardA, hcardB, κ, hκ, by rw [himg]; decide,
    A₁, A₂, ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩,
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩,
    hdisj, hinter, htop₁, htop₂⟩

end FiberAssignmentWitnesses

end ZMod
