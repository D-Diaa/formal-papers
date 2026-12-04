module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.Kneser
import PaperLib.Combinatorics.Additive.NathansonSarkozy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Selmer's Frobenius Bound via Kneser Sumset Spanning

This module formalizes Selmer's upper bound on the Frobenius number of a numerical semigroup
via Kneser's addition theorem in finite cyclic groups (`Selmer 1977, Theorem 1`), together with
minimal-generator and gcd-scaling reductions and concrete sharpness witnesses.

## Main declarations

- `Finset.two_mul_card_div_nsmul_eq_univ`: for a generating subset `A` of a finite additive
  commutative group `G` with `0 ∈ A` and `2 ≤ #A`, `(2 * (Fintype.card G / #A)) • A = univ`.
- `ZMod.two_mul_div_nsmul_eq_univ`: specialization of Kneser spanning to `ZMod m` (`[NeZero m]`).
- `AddSubmonoid.mul_mem_closure_iff_mem_closure_div`: gcd-scaling invariance for membership in
  `AddSubmonoid.closure (S : Set ℕ)`.
- `AddSubmonoid.numericalMultiplicity_mem_minimalGenerators`,
  `AddSubmonoid.toFinset_minimalGenerators_nonempty`,
  `AddSubmonoid.two_le_card_toFinset_minimalGenerators`,
  `AddSubmonoid.min'_toFinset_minimalGenerators`,
  `AddSubmonoid.minimalGenerators_closure_finset_props`: minimal generator properties of a
  numerical semigroup and finite generating sets.
- `AddSubmonoid.selmerBound_mem_closure`, `AddSubmonoid.numericalFrobenius_le_selmerBound`,
  `AddSubmonoid.numericalFrobenius_le_selmerBound_of_isNumericalSemigroup`: Selmer's upper bound
  `F(S) ≤ 2 sₙ ⌊s₁ / n⌋ - s₁` for minimal generating sets.
- `AddSubmonoid.selmerBound_scaled_mem_closure_of_injOn`,
  `AddSubmonoid.one_mem_div_image_setGcd_iff`,
  `AddSubmonoid.mul_gcd_mem_closure_of_selmer_gt`, `AddSubmonoid.selmerBound_scaled_mem_closure`:
  scaled `gcd = g` versions for general finite subsets `S ⊆ ℕ₊`, including passing to the minimal
  generating subset when redundant generators are present.
- `AddSubmonoid.numericalFrobenius_two_five_gt_selmer_penultimate`,
  `AddSubmonoid.numericalFrobenius_two_three_four_gt_selmer_nonminimal`,
  `AddSubmonoid.numericalFrobenius_three_four_eq_selmerBound`,
  `AddSubmonoid.numericalFrobenius_three_five_seven_le_selmerBound`: sharpness and
  hypothesis-necessity witnesses.
-/

public section

open scoped Pointwise

namespace Finset

/-- **Finite abelian Kneser sumset spanning**: if `A` is a finite subset of a finite additive
commutative group `G` containing `0` with `2 ≤ #A` and `AddSubgroup.closure (A : Set G) = ⊤`,
then `(2 * (Fintype.card G / #A)) • A = Finset.univ`. -/
theorem two_mul_card_div_nsmul_eq_univ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) (hA : 2 ≤ #A)
    (hgen : AddSubgroup.closure (A : Set G) = ⊤) :
    (2 * (Fintype.card G / #A)) • A = Finset.univ := by
  set m := Fintype.card G
  set n := #A
  set q := m / n
  set t := 2 * q
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide) hA
  have hn_le : n ≤ m := card_le_univ A
  have hq_pos : 1 ≤ q := Nat.div_pos hn_le hn_pos
  have ht_ge : 2 ≤ t := by omega
  have ht_one : 1 ≤ t := by omega
  have hA_ne : A.Nonempty := ⟨0, h0⟩
  have htA_ne : (t • A).Nonempty := hA_ne.nsmul
  by_contra hne
  obtain ⟨x, hx_not⟩ : ∃ x : G, x ∉ t • A := by
    by_contra h_all; push Not at h_all; exact hne (eq_univ_iff_forall.mpr h_all)
  set H := (t • A).addStabilizer
  set Hsub := AddAction.stabilizer G (t • A)
  have hdisj : Disjoint (x +ᵥ H) (t • A) := by
    rw [disjoint_left]
    intro y hy_vadd hy_tA
    obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hy_vadd
    have hx_mem : x ∈ t • A + H := mem_add.mpr ⟨x +ᵥ h, hy_tA, -h,
      neg_mem_addStabilizer htA_ne hh, by rw [vadd_eq_add, add_neg_cancel_right]⟩
    exact hx_not (add_addStabilizer_eq_self htA_ne ▸ hx_mem)
  have hH_add_tA : #H + #(t • A) ≤ m := by
    rw [← card_vadd_finset x H, ← card_union_of_disjoint hdisj]; exact card_le_univ _
  have hH_le_m : #H ≤ m := by omega
  have hHsub_ne_top : Hsub ≠ ⊤ := by
    intro htop
    have hcard_eq : #H = m := by
      rw [card_addStabilizer_eq_natCard htA_ne]
      change Nat.card Hsub = m; rw [htop]
      exact (Nat.card_congr (AddSubgroup.topEquiv (G := G)).toEquiv).trans
        Nat.card_eq_fintype_card
    have htA_pos : 0 < #(t • A) := htA_ne.card_pos
    omega
  obtain ⟨a, haA, ha_not⟩ : ∃ a ∈ A, a ∉ Hsub := by
    by_contra h_all; push Not at h_all
    exact hHsub_ne_top (top_le_iff.mp (hgen ▸ (AddSubgroup.closure_le Hsub).mpr h_all))
  have hdisj_H : Disjoint H (a +ᵥ H) := by
    rw [disjoint_left]
    intro y hyH hy_vadd
    obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hy_vadd
    have ha_mem_H : a ∈ H := by
      simpa [vadd_eq_add, add_neg_cancel_right] using
        add_mem_addStabilizer htA_ne hyH (neg_mem_addStabilizer htA_ne hh)
    exact ha_not ((mem_addStabilizer_iff_mem_stabilizer htA_ne).mp ha_mem_H)
  have hH_sub_AH : H ⊆ A + H := fun h hh ↦ mem_add.mpr ⟨0, h0, h, hh, zero_add h⟩
  have haH_sub_AH : a +ᵥ H ⊆ A + H := fun y hy ↦ by
    obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hy; exact mem_add.mpr ⟨a, haA, h, hh, rfl⟩
  have h2H_le_AH : 2 * #H ≤ #(A + H) := by
    rw [show 2 * #H = #(H ∪ (a +ᵥ H)) by
      rw [card_union_of_disjoint hdisj_H, card_vadd_finset]; ring]
    exact card_le_card (union_subset hH_sub_AH haH_sub_AH)
  have hn_le_AH : n ≤ #(A + H) := card_le_card fun z hz ↦
    mem_add.mpr ⟨z, hz, 0, zero_mem_addStabilizer htA_ne, add_zero z⟩
  have h_kneser := card_nsmul_addStabilizer_le hA_ne t
  change t * #(A + H) ≤ #(t • A) + (t - 1) * #H at h_kneser
  have h_bound : t * #(A + H) ≤ m - #H + (t - 1) * #H := by omega
  have h_div : m < (q + 1) * n := by
    have hmod := Nat.div_add_mod m n; have hlt := Nat.mod_lt m hn_pos
    change n * q + m % n = m at hmod; nlinarith
  have h_contra : (q + 1) * n ≤ m := by
    have htq : (t : ℤ) = 2 * (q : ℤ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_pos
    by_cases hcmp : 2 * #H ≤ n
    · have h1 : t * n ≤ m - #H + (t - 1) * #H :=
        (Nat.mul_le_mul_left t hn_le_AH).trans h_bound
      zify [ht_one, hH_le_m] at h1 ⊢
      have hcmpZ : 2 * (#H : ℤ) ≤ (n : ℤ) := by exact_mod_cast hcmp
      nlinarith
    · have h1 : t * (2 * #H) ≤ m - #H + (t - 1) * #H :=
        (Nat.mul_le_mul_left t h2H_le_AH).trans h_bound
      zify [ht_one, hH_le_m] at h1 ⊢
      have hleZ : (n : ℤ) ≤ 2 * (#H : ℤ) := by exact_mod_cast (show n ≤ 2 * #H by omega)
      nlinarith
  omega

end Finset

namespace ZMod

/-- Cyclic-group specialization of `Finset.two_mul_card_div_nsmul_eq_univ`: for
`A : Finset (ZMod m)` with `[NeZero m]`, `0 ∈ A`, `2 ≤ A.card`, and
`AddSubgroup.closure (A : Set (ZMod m)) = ⊤`, `(2 * (m / A.card)) • A = Finset.univ`. -/
theorem two_mul_div_nsmul_eq_univ {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (h0 : (0 : ZMod m) ∈ A) (hA : 2 ≤ A.card)
    (hgen : AddSubgroup.closure (A : Set (ZMod m)) = ⊤) :
    (2 * (m / A.card)) • A = Finset.univ := by
  simpa only [ZMod.card] using Finset.two_mul_card_div_nsmul_eq_univ h0 hA hgen

end ZMod

namespace AddSubmonoid

section ScalingAndMinimalGenerators

private lemma zmod_closure_image_eq_top_of_setGcd_eq_one {m : ℕ} [NeZero m]
    {S : Finset ℕ} (hgcd : Nat.setGcd (S : Set ℕ) = 1) :
    AddSubgroup.closure
        ((S.image (Nat.cast : ℕ → ZMod m) : Finset (ZMod m)) : Set (ZMod m)) = ⊤ := by
  set T :=
    AddSubgroup.closure ((S.image (Nat.cast : ℕ → ZMod m) : Finset (ZMod m)) : Set (ZMod m))
  have hnum : (closure (S : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff (S : Set ℕ)).mpr hgcd
  set c := (closure (S : Set ℕ)).numericalConductor
  have hc0 : c ∈ closure (S : Set ℕ) := mem_of_numericalConductor_le hnum le_rfl
  have hc1 : c + 1 ∈ closure (S : Set ℕ) := mem_of_numericalConductor_le hnum (Nat.le_succ c)
  have hmap : ∀ n ∈ closure (S : Set ℕ), (n : ZMod m) ∈ T := by
    have hle : closure (S : Set ℕ) ≤ T.toAddSubmonoid.comap (Nat.castAddMonoidHom (ZMod m)) := by
      refine closure_le.mpr fun s hs ↦ ?_
      exact AddSubgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_coe.mp hs, rfl⟩))
    exact fun n hn ↦ hle hn
  have h1 : (1 : ZMod m) ∈ T := by
    have hsub : ((c + 1 : ℕ) : ZMod m) - (c : ZMod m) ∈ T :=
      T.sub_mem (hmap (c + 1) hc1) (hmap c hc0)
    simpa [Nat.cast_add] using hsub
  rw [eq_top_iff]
  intro x _
  have hx : x = x.val • (1 : ZMod m) := by
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  rw [hx]
  exact T.nsmul_mem h1 x.val

private lemma exists_closure_lift_of_mem_nsmul_image {m : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    ∀ k : ℕ, ∀ y ∈ k • S.image (Nat.cast : ℕ → ZMod m),
      ∃ w ∈ closure (S : Set ℕ), (w : ZMod m) = y ∧ w ≤ k * S.max' hS := by
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [zero_nsmul] at hy
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    exact ⟨0, zero_mem _, by simp, by simp⟩
  | succ k ih =>
    intro y hy
    rw [succ_nsmul] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨w₁, hw₁, hw₁_cast, hw₁_le⟩ := ih y₁ hy₁
    obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hy₂
    refine ⟨w₁ + s, add_mem hw₁ (subset_closure (Finset.mem_coe.mpr hsS)), ?_, ?_⟩
    · simp [hw₁_cast]
    · have hs_le : s ≤ S.max' hS := Finset.le_max' S s hsS
      calc w₁ + s ≤ k * S.max' hS + S.max' hS := Nat.add_le_add hw₁_le hs_le
        _ = (k + 1) * S.max' hS := by ring

/-- Gcd-scaling invariance for additive submonoid closure: if `0 < g` and `g ∣ s` for all
`s ∈ S`, then `k * g ∈ closure S ↔ k ∈ closure ((· / g) '' S)`. -/
theorem mul_mem_closure_iff_mem_closure_div {S : Finset ℕ} {g : ℕ} (hg : 0 < g)
    (hdvd : ∀ s ∈ S, g ∣ s) (k : ℕ) :
    k * g ∈ closure (S : Set ℕ) ↔ k ∈ closure ((fun s ↦ s / g) '' (S : Set ℕ)) := by
  constructor
  · intro hkg
    have hrec : ∀ n ∈ closure (S : Set ℕ),
        g ∣ n ∧ n / g ∈ closure ((fun s ↦ s / g) '' (S : Set ℕ)) := fun n hn ↦ by
      refine closure_induction (fun s hs ↦ ?_) ⟨dvd_zero g, by simp [zero_mem]⟩
        (fun a b _ _ ha_ih hb_ih ↦ ?_) hn
      · exact ⟨hdvd s (Finset.mem_coe.mp hs),
          subset_closure (Set.mem_image_of_mem (fun x ↦ x / g) hs)⟩
      · obtain ⟨ha_dvd, ha_cl⟩ := ha_ih
        obtain ⟨hb_dvd, hb_cl⟩ := hb_ih
        refine ⟨dvd_add ha_dvd hb_dvd, ?_⟩
        obtain ⟨u, rfl⟩ := ha_dvd
        obtain ⟨v, rfl⟩ := hb_dvd
        rw [Nat.mul_div_cancel_left u hg] at ha_cl
        rw [Nat.mul_div_cancel_left v hg] at hb_cl
        have hadd : g * u + g * v = g * (u + v) := by ring
        rw [hadd, Nat.mul_div_cancel_left _ hg]
        exact add_mem ha_cl hb_cl
    have hk := (hrec (k * g) hkg).2
    rwa [Nat.mul_div_cancel k hg] at hk
  · intro hk
    refine closure_induction (fun u hu ↦ ?_) (by simp [zero_mem])
      (fun a b _ _ ha_ih hb_ih ↦ ?_) hk
    · obtain ⟨s, hsS, rfl⟩ := hu
      have hdiv_mul : s / g * g = s := Nat.div_mul_cancel (hdvd s (Finset.mem_coe.mp hsS))
      rw [hdiv_mul]
      exact subset_closure hsS
    · rw [Nat.add_mul]
      exact add_mem ha_ih hb_ih

/-- The multiplicity of a numerical semigroup always belongs to its minimal generating set. -/
private theorem numericalMultiplicity_mem_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.numericalMultiplicity ∈ S.minimalGenerators := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨numericalMultiplicity_mem hS, numericalMultiplicity_pos hS,
    fun a ha b _ ha_pos hb_pos heq ↦ ?_⟩
  have hle : S.numericalMultiplicity ≤ a := numericalMultiplicity_le ha ha_pos
  omega

/-- The minimal generating set of a numerical semigroup as a `Finset` is always nonempty. -/
theorem toFinset_minimalGenerators_nonempty {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.finite_minimalGenerators.toFinset.Nonempty :=
  ⟨S.numericalMultiplicity,
    S.finite_minimalGenerators.mem_toFinset.mpr (numericalMultiplicity_mem_minimalGenerators hS)⟩

/-- A proper numerical semigroup has at least two minimal generators. -/
theorem two_le_card_toFinset_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    2 ≤ S.finite_minimalGenerators.toFinset.card := by
  set M := S.finite_minimalGenerators.toFinset
  have hM : M.Nonempty := toFinset_minimalGenerators_nonempty hS
  have hM_coe : (M : Set ℕ) = S.minimalGenerators := S.finite_minimalGenerators.coe_toFinset
  have hM_clos : closure (M : Set ℕ) = S := by rw [hM_coe, closure_minimalGenerators]
  by_contra hlt
  have hcard_pos : 0 < M.card := hM.card_pos
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
  have hg_clos : closure ({g} : Set ℕ) = S := by
    have hset : (M : Set ℕ) = ({g} : Set ℕ) := by rw [hg]; simp
    rw [← hM_clos, hset]
  have hg_gcd : Nat.setGcd ({g} : Set ℕ) = 1 :=
    (isNumericalSemigroup_closure_iff ({g} : Set ℕ)).mp (hg_clos ▸ hS)
  have hg_dvd : g ∣ 1 := hg_gcd ▸ Nat.dvd_setGcd_iff.mpr fun x hx ↦ by subst hx; exact dvd_rfl
  have hg_eq : g = 1 := Nat.dvd_one.mp hg_dvd
  subst hg_eq
  have h1_mem : (1 : ℕ) ∈ S := hg_clos ▸ subset_closure rfl
  exact hne (top_unique fun n _ ↦ by simpa only [smul_eq_mul, mul_one] using S.nsmul_mem h1_mem n)

/-- The smallest minimal generator of a numerical semigroup is its multiplicity. -/
theorem min'_toFinset_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.finite_minimalGenerators.toFinset.min' (toFinset_minimalGenerators_nonempty hS) =
      S.numericalMultiplicity := by
  set M := S.finite_minimalGenerators.toFinset
  set hM := toFinset_minimalGenerators_nonempty hS
  have hM_coe : (M : Set ℕ) = S.minimalGenerators := S.finite_minimalGenerators.coe_toFinset
  apply le_antisymm
  · exact Finset.min'_le M _ (S.finite_minimalGenerators.mem_toFinset.mpr
      (numericalMultiplicity_mem_minimalGenerators hS))
  · have hmin_mem : M.min' hM ∈ S.minimalGenerators := by
      rw [← hM_coe]
      exact Finset.mem_coe.mpr (Finset.min'_mem M hM)
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff] at hmin_mem
    exact numericalMultiplicity_le hmin_mem.1 hmin_mem.2.1

/-- Properties of the minimal generating `Finset` of `closure (S : Set ℕ)` when `S : Finset ℕ`
consists of positive integers with `Nat.setGcd (S : Set ℕ) = 1`. -/
theorem minimalGenerators_closure_finset_props {S : Finset ℕ}
    (hpos : ∀ s ∈ S, 0 < s) (hgcd : Nat.setGcd (S : Set ℕ) = 1) :
    let M := (closure (S : Set ℕ)).finite_minimalGenerators.toFinset
    ∃ hM : M.Nonempty,
      M ⊆ S ∧
      closure (M : Set ℕ) = closure (S : Set ℕ) ∧
      (∀ m ∈ M, 0 < m) ∧
      (closure (S : Set ℕ) ≠ ⊤ → 2 ≤ M.card) ∧
      M.min' hM = (closure (S : Set ℕ)).numericalMultiplicity ∧
      Set.InjOn (· % M.min' hM) (M : Set ℕ) := by
  intro M
  have hnum : (closure (S : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff (S : Set ℕ)).mpr hgcd
  have hM : M.Nonempty := toFinset_minimalGenerators_nonempty hnum
  have hM_coe : (M : Set ℕ) = (closure (S : Set ℕ)).minimalGenerators :=
    (closure (S : Set ℕ)).finite_minimalGenerators.coe_toFinset
  have hM_sub : M ⊆ S := fun m hm ↦ by
    have hm_set : m ∈ (M : Set ℕ) := Finset.mem_coe.mpr hm
    rw [hM_coe] at hm_set
    exact Finset.mem_coe.mp (minimalGenerators_subset_of_closure_eq rfl hm_set)
  have hM_clos : closure (M : Set ℕ) = closure (S : Set ℕ) := by
    rw [hM_coe, closure_minimalGenerators]
  have hM_min : M.min' hM = (closure (S : Set ℕ)).numericalMultiplicity :=
    min'_toFinset_minimalGenerators hnum
  have hM_inj : Set.InjOn (· % M.min' hM) (M : Set ℕ) := by
    rw [hM_min, hM_coe]
    exact injOn_mod_numericalMultiplicity_minimalGenerators hnum
  exact ⟨hM, hM_sub, hM_clos, fun m hm ↦ hpos m (hM_sub hm),
    fun hne ↦ two_le_card_toFinset_minimalGenerators hnum hne, hM_min, hM_inj⟩

end ScalingAndMinimalGenerators

section SelmerBound

/-- **Selmer's Theorem (1977, Theorem 1), elementwise form**: if `S : Finset ℕ` is nonempty with
positive elements, `2 ≤ S.card`, `Nat.setGcd (S : Set ℕ) = 1`, and distinct elements of `S` are
incongruent modulo `s₁ = S.min' hS`, then every `k : ℕ` exceeding `2 sₙ ⌊s₁ / n⌋ - s₁` belongs to
`AddSubmonoid.closure (S : Set ℕ)`. -/
theorem selmerBound_mem_closure {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hcard : 2 ≤ S.card) (hgcd : Nat.setGcd (S : Set ℕ) = 1)
    (hinj : Set.InjOn (· % S.min' hS) (S : Set ℕ)) {k : ℕ}
    (hk : 2 * (S.max' hS : ℤ) * ((S.min' hS / S.card : ℕ) : ℤ) - (S.min' hS : ℤ) < (k : ℤ)) :
    k ∈ closure (S : Set ℕ) := by
  set s₁ := S.min' hS
  set sₙ := S.max' hS
  have hs₁_mem : s₁ ∈ S := Finset.min'_mem S hS
  have hs₁_pos : 0 < s₁ := hpos s₁ hs₁_mem
  have hne0 : NeZero s₁ := ⟨hs₁_pos.ne'⟩
  set A := S.image (Nat.cast : ℕ → ZMod s₁)
  have h0A : (0 : ZMod s₁) ∈ A :=
    Finset.mem_image.mpr ⟨s₁, hs₁_mem, ZMod.natCast_self s₁⟩
  have hinj_cast : Set.InjOn (Nat.cast : ℕ → ZMod s₁) (S : Set ℕ) := by
    intro a ha b hb hab
    exact hinj ha hb ((ZMod.natCast_eq_natCast_iff a b s₁).mp hab)
  have hcardA : A.card = S.card := Finset.card_image_of_injOn hinj_cast
  have hgenA : AddSubgroup.closure (A : Set (ZMod s₁)) = ⊤ :=
    zmod_closure_image_eq_top_of_setGcd_eq_one hgcd
  have huniv := ZMod.two_mul_div_nsmul_eq_univ h0A (hcardA.symm ▸ hcard) hgenA
  rw [hcardA] at huniv
  have hk_mem : (k : ZMod s₁) ∈ (2 * (s₁ / S.card)) • A := by
    rw [huniv]; exact Finset.mem_univ _
  obtain ⟨w, hw_cl, hw_cast, hw_le⟩ :=
    exists_closure_lift_of_mem_nsmul_image hS (2 * (s₁ / S.card)) (k : ZMod s₁) hk_mem
  have hw_lt : w < k + s₁ := by
    have hw_le' : (w : ℤ) ≤ ((2 * (s₁ / S.card) : ℕ) : ℤ) * (sₙ : ℤ) := by exact_mod_cast hw_le
    have h2 : ((2 * (s₁ / S.card) : ℕ) : ℤ) = 2 * ((s₁ / S.card : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h2] at hw_le'
    linarith
  have hw_mod : w ≡ k [MOD s₁] := (ZMod.natCast_eq_natCast_iff w k s₁).mp hw_cast
  have hw_le_k : w ≤ k := by
    by_contra! hgt
    have hdvd : s₁ ∣ w - k := (Nat.modEq_iff_dvd' hgt.le).mp hw_mod.symm
    have hs₁_le : s₁ ≤ w - k := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
    omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hw_le_k).mp hw_mod
  have hk_eq : k = w + q * s₁ := by rw [mul_comm] at hq; omega
  rw [hk_eq]
  have hqs₁_cl : q * s₁ ∈ closure (S : Set ℕ) := by
    simpa only [smul_eq_mul] using
      (closure (S : Set ℕ)).nsmul_mem (subset_closure (Finset.mem_coe.mpr hs₁_mem)) q
  exact add_mem hw_cl hqs₁_cl

/-- **Selmer's Theorem (1977, Theorem 1), Frobenius bound form**: under the minimal-residue
hypotheses of `selmerBound_mem_closure`, the Frobenius number of `closure (S : Set ℕ)` satisfies
`F(⟨S⟩) ≤ 2 sₙ ⌊s₁ / n⌋ - s₁`. -/
theorem numericalFrobenius_le_selmerBound {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hcard : 2 ≤ S.card) (hgcd : Nat.setGcd (S : Set ℕ) = 1)
    (hinj : Set.InjOn (· % S.min' hS) (S : Set ℕ)) :
    (closure (S : Set ℕ)).numericalFrobenius ≤
      2 * (S.max' hS : ℤ) * ((S.min' hS / S.card : ℕ) : ℤ) - (S.min' hS : ℤ) := by
  set s₁ := S.min' hS
  set sₙ := S.max' hS
  have hs₁_pos : 0 < s₁ := hpos s₁ (Finset.min'_mem S hS)
  have hmaps : Set.MapsTo (· % s₁) (S : Set ℕ) (Finset.range s₁ : Set ℕ) :=
    fun s _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt s hs₁_pos))
  have hcard_le : S.card ≤ s₁ := by
    have hle := Set.ncard_le_ncard_of_injOn (· % s₁) hmaps hinj (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range] at hle
  have hdiv_ge : 1 ≤ s₁ / S.card := Nat.div_pos hcard_le (by omega)
  have hs₁_le_sₙ : s₁ ≤ sₙ := Finset.min'_le S sₙ (Finset.max'_mem S hS)
  set B : ℤ := 2 * (sₙ : ℤ) * ((s₁ / S.card : ℕ) : ℤ) - (s₁ : ℤ)
  have hB_nonneg : 0 ≤ B := by
    have h1 : (1 : ℤ) ≤ ((s₁ / S.card : ℕ) : ℤ) := by exact_mod_cast hdiv_ge
    have h2 : (s₁ : ℤ) ≤ (sₙ : ℤ) := by exact_mod_cast hs₁_le_sₙ
    have h3 : (0 : ℤ) < (s₁ : ℤ) := by exact_mod_cast hs₁_pos
    dsimp [B]; nlinarith
  have hB_toNat : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB_nonneg
  have hnum : (closure (S : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff (S : Set ℕ)).mpr hgcd
  have hcond : (closure (S : Set ℕ)).numericalConductor ≤ B.toNat + 1 := by
    rw [numericalConductor_le_iff hnum]
    intro n hn
    apply selmerBound_mem_closure hS hpos hcard hgcd hinj
    have hlt : B < (n : ℤ) := by omega
    exact hlt
  have hadd1 := numericalFrobenius_add_one (closure (S : Set ℕ))
  omega

/-- **Selmer's Theorem for proper numerical semigroups**: for any numerical semigroup `S ≠ ⊤` with
minimal generating finset `M`, `S.numericalFrobenius ≤ 2 sₙ ⌊m(S) / |M|⌋ - m(S)`. -/
theorem numericalFrobenius_le_selmerBound_of_isNumericalSemigroup
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    let M := S.finite_minimalGenerators.toFinset
    S.numericalFrobenius ≤
      2 * (M.max' (toFinset_minimalGenerators_nonempty hS) : ℤ) *
        ((S.numericalMultiplicity / M.card : ℕ) : ℤ) -
        (S.numericalMultiplicity : ℤ) := by
  intro M
  set hM : M.Nonempty := toFinset_minimalGenerators_nonempty hS
  have hM_coe : (M : Set ℕ) = S.minimalGenerators := S.finite_minimalGenerators.coe_toFinset
  have hM_clos : closure (M : Set ℕ) = S := by rw [hM_coe, closure_minimalGenerators]
  have hM_pos : ∀ m ∈ M, 0 < m := fun m hm ↦ by
    have hm_set : m ∈ (M : Set ℕ) := Finset.mem_coe.mpr hm
    rw [hM_coe, mem_minimalGenerators_iff, isMinimalGenerator_iff] at hm_set
    exact hm_set.2.1
  have hM_gcd : Nat.setGcd (M : Set ℕ) = 1 :=
    (isNumericalSemigroup_closure_iff (M : Set ℕ)).mp (hM_clos ▸ hS)
  have hM_min : M.min' hM = S.numericalMultiplicity := min'_toFinset_minimalGenerators hS
  have hM_card : 2 ≤ M.card := two_le_card_toFinset_minimalGenerators hS hne
  have hM_inj : Set.InjOn (· % M.min' hM) (M : Set ℕ) := by
    rw [hM_min, hM_coe]
    exact injOn_mod_numericalMultiplicity_minimalGenerators hS
  have hbound := numericalFrobenius_le_selmerBound hM hM_pos hM_card hM_gcd hM_inj
  rwa [hM_clos, hM_min] at hbound

end SelmerBound

section ScaledSelmerBound

private lemma setGcd_pos_of_nonempty_pos {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) : 0 < Nat.setGcd (S : Set ℕ) := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hgcd_ne : Nat.setGcd (S : Set ℕ) ≠ 0 := fun h0 ↦
    (hpos s₀ hs₀).ne' (Set.mem_singleton_iff.mp ((Nat.setGcd_eq_zero_iff.mp h0) hs₀))
  exact Nat.pos_of_ne_zero hgcd_ne

private lemma image_div_pos {S : Finset ℕ} (hpos : ∀ s ∈ S, 0 < s) {g : ℕ}
    (hg : 0 < g) (hdvd : ∀ s ∈ S, g ∣ s) : ∀ u ∈ S.image (· / g), 0 < u := by
  intro u hu
  obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, hq⟩ := hdvd s hsS
  have hs_pos := hpos s hsS
  rcases eq_or_ne q 0 with rfl | hq0
  · simp at hq; omega
  · rw [hq, Nat.mul_div_cancel_left q hg]; exact Nat.pos_of_ne_zero hq0

private lemma setGcd_image_div_eq_one {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) :
    Nat.setGcd ((S.image (· / Nat.setGcd (S : Set ℕ)) : Finset ℕ) : Set ℕ) = 1 := by
  set g := Nat.setGcd (S : Set ℕ)
  set S₀ := S.image (· / g)
  have hg_pos : 0 < g := setGcd_pos_of_nonempty_pos hS hpos
  have hdvd : ∀ s ∈ S, g ∣ s := fun s hs ↦ Nat.setGcd_dvd_of_mem (Finset.mem_coe.mpr hs)
  set d := Nat.setGcd (S₀ : Set ℕ)
  have hd_mul_dvd : d * g ∣ g := by
    refine Nat.dvd_setGcd_iff.mpr fun s hs ↦ ?_
    have hsS : s ∈ S := Finset.mem_coe.mp hs
    have hd_dvd : d ∣ s / g :=
      Nat.setGcd_dvd_of_mem (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsS))
    simpa only [Nat.div_mul_cancel (hdvd s hsS)] using Nat.mul_dvd_mul_right hd_dvd g
  have hd_ne0 : d ≠ 0 := fun h0 ↦ by
    have hmul0 : d * g = 0 := by simp [h0]
    rw [hmul0, zero_dvd_iff] at hd_mul_dvd; omega
  have hd_le : d * g ≤ g := Nat.le_of_dvd hg_pos hd_mul_dvd
  have hd_le1 : d ≤ 1 := by nlinarith
  omega

private lemma one_notMem_closure_of_two_le {T : Set ℕ} (h : ∀ x ∈ T, 2 ≤ x) :
    1 ∉ closure T := by
  have hrec : ∀ n ∈ closure T, n = 0 ∨ 2 ≤ n := fun n hn ↦ by
    refine closure_induction (fun x hx ↦ Or.inr (h x hx)) (Or.inl rfl)
      (fun a b _ _ ha hb ↦ ?_) hn
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega
  intro h1
  rcases hrec 1 h1 with h0 | h2 <;> omega

private lemma min'_image_div_mul {S : Finset ℕ} (hS : S.Nonempty) {g : ℕ}
    (hdvd : ∀ s ∈ S, g ∣ s) :
    (S.image (· / g)).min' (hS.image _) * g = S.min' hS := by
  set S₀ := S.image (· / g)
  set hS₀ := hS.image (· / g)
  apply le_antisymm
  · have hm_mem : S.min' hS / g ∈ S₀ := Finset.mem_image_of_mem _ (Finset.min'_mem S hS)
    have hle : S₀.min' hS₀ ≤ S.min' hS / g := Finset.min'_le S₀ _ hm_mem
    have hmul := Nat.mul_le_mul_right g hle
    rwa [Nat.div_mul_cancel (hdvd _ (Finset.min'_mem S hS))] at hmul
  · obtain ⟨s, hsS, hs_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S₀ hS₀)
    rw [← hs_eq, Nat.div_mul_cancel (hdvd s hsS)]
    exact Finset.min'_le S s hsS

private lemma max'_image_div_mul {S : Finset ℕ} (hS : S.Nonempty) {g : ℕ}
    (hdvd : ∀ s ∈ S, g ∣ s) :
    (S.image (· / g)).max' (hS.image _) * g = S.max' hS := by
  set S₀ := S.image (· / g)
  set hS₀ := hS.image (· / g)
  apply le_antisymm
  · obtain ⟨s, hsS, hs_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S₀ hS₀)
    rw [← hs_eq, Nat.div_mul_cancel (hdvd s hsS)]
    exact Finset.le_max' S s hsS
  · have hm_mem : S.max' hS / g ∈ S₀ := Finset.mem_image_of_mem _ (Finset.max'_mem S hS)
    have hle : S.max' hS / g ≤ S₀.max' hS₀ := Finset.le_max' S₀ _ hm_mem
    have hmul := Nat.mul_le_mul_right g hle
    rwa [Nat.div_mul_cancel (hdvd _ (Finset.max'_mem S hS))] at hmul

private lemma min'_closure_eq_numericalMultiplicity {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hgcd : Nat.setGcd (S : Set ℕ) = 1) :
    (closure (S : Set ℕ)).numericalMultiplicity = S.min' hS := by
  have hnum : (closure (S : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff (S : Set ℕ)).mpr hgcd
  apply le_antisymm
  · exact numericalMultiplicity_le (subset_closure (Finset.mem_coe.mpr (Finset.min'_mem S hS)))
      (hpos _ (Finset.min'_mem S hS))
  · have hrec : ∀ n ∈ closure (S : Set ℕ), n = 0 ∨ S.min' hS ≤ n := fun n hn ↦ by
      refine closure_induction (fun s hs ↦ Or.inr (Finset.min'_le S s (Finset.mem_coe.mp hs)))
        (Or.inl rfl) (fun a b _ _ ha hb ↦ ?_) hn
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega
    rcases hrec _ (numericalMultiplicity_mem hnum) with h0 | hle
    · exfalso; have hpos_m := numericalMultiplicity_pos hnum; omega
    · exact hle

/-- **Scaled Selmer bound (incongruent generators)**: for nonempty `S : Finset ℕ` with positive
elements, `2 ≤ S.card`, `g := Nat.setGcd (S : Set ℕ)`, and
`Set.InjOn (· % S.min' hS) (S : Set ℕ)`, any multiple `k * g` exceeding
`2 * S.max' hS * ⌊(S.min' hS / g) / S.card⌋ - S.min' hS` belongs to
`AddSubmonoid.closure (S : Set ℕ)`. -/
theorem selmerBound_scaled_mem_closure_of_injOn {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hcard : 2 ≤ S.card)
    (hinj : Set.InjOn (· % S.min' hS) (S : Set ℕ)) {k : ℕ}
    (hk : 2 * (S.max' hS : ℤ) *
        (((S.min' hS / Nat.setGcd (S : Set ℕ)) / S.card : ℕ) : ℤ) -
        (S.min' hS : ℤ) < (k * Nat.setGcd (S : Set ℕ) : ℤ)) :
    k * Nat.setGcd (S : Set ℕ) ∈ closure (S : Set ℕ) := by
  set g := Nat.setGcd (S : Set ℕ)
  have hg_pos : 0 < g := setGcd_pos_of_nonempty_pos hS hpos
  have hdvd : ∀ s ∈ S, g ∣ s := fun s hs ↦ Nat.setGcd_dvd_of_mem (Finset.mem_coe.mpr hs)
  set S₀ := S.image (· / g)
  have hS₀ : S₀.Nonempty := hS.image _
  have hinj_div : Set.InjOn (· / g) (S : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha_eq := Nat.div_mul_cancel (hdvd a (Finset.mem_coe.mp ha))
    have hb_eq := Nat.div_mul_cancel (hdvd b (Finset.mem_coe.mp hb))
    rw [← ha_eq, ← hb_eq, hab]
  have hS₀_card : S₀.card = S.card := Finset.card_image_of_injOn hinj_div
  have hS₀_pos : ∀ u ∈ S₀, 0 < u := image_div_pos hpos hg_pos hdvd
  have hS₀_gcd : Nat.setGcd (S₀ : Set ℕ) = 1 := setGcd_image_div_eq_one hS hpos
  have hmin_eq : S₀.min' hS₀ * g = S.min' hS := min'_image_div_mul hS hdvd
  have hmax_eq : S₀.max' hS₀ * g = S.max' hS := max'_image_div_mul hS hdvd
  have hS₀_min_eq : S₀.min' hS₀ = S.min' hS / g := by
    rw [← hmin_eq, Nat.mul_div_cancel _ hg_pos]
  have hS₀_inj : Set.InjOn (· % S₀.min' hS₀) (S₀ : Set ℕ) := by
    intro x hx y hy hmod
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    dsimp only at hmod
    have hmul_mod : a % S.min' hS = b % S.min' hS := by
      have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (hdvd a haS)).symm
      have hb_eq : b = g * (b / g) := (Nat.mul_div_cancel' (hdvd b hbS)).symm
      have hm_eq : S.min' hS = g * S₀.min' hS₀ := by rw [← hmin_eq, mul_comm]
      calc a % S.min' hS = (g * (a / g)) % (g * S₀.min' hS₀) := by rw [← ha_eq, ← hm_eq]
        _ = g * ((a / g) % S₀.min' hS₀) := Nat.mul_mod_mul_left g (a / g) (S₀.min' hS₀)
        _ = g * ((b / g) % S₀.min' hS₀) := by rw [hmod]
        _ = (g * (b / g)) % (g * S₀.min' hS₀) :=
            (Nat.mul_mod_mul_left g (b / g) (S₀.min' hS₀)).symm
        _ = b % S.min' hS := by rw [← hb_eq, ← hm_eq]
    rw [hinj (Finset.mem_coe.mpr haS) (Finset.mem_coe.mpr hbS) hmul_mod]
  have hk0 :
      2 * (S₀.max' hS₀ : ℤ) * ((S₀.min' hS₀ / S₀.card : ℕ) : ℤ) - (S₀.min' hS₀ : ℤ) <
        (k : ℤ) := by
    have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
    have hmaxZ : (S₀.max' hS₀ : ℤ) * (g : ℤ) = (S.max' hS : ℤ) := by exact_mod_cast hmax_eq
    have hminZ : (S₀.min' hS₀ : ℤ) * (g : ℤ) = (S.min' hS : ℤ) := by exact_mod_cast hmin_eq
    have hdiv_eq : S₀.min' hS₀ / S₀.card = (S.min' hS / g) / S.card := by
      rw [hS₀_min_eq, hS₀_card]
    have h_scaled :
        (2 * (S₀.max' hS₀ : ℤ) * ((S₀.min' hS₀ / S₀.card : ℕ) : ℤ) - (S₀.min' hS₀ : ℤ)) *
          (g : ℤ) < (k : ℤ) * (g : ℤ) := by
      calc (2 * (S₀.max' hS₀ : ℤ) * ((S₀.min' hS₀ / S₀.card : ℕ) : ℤ) - (S₀.min' hS₀ : ℤ)) *
            (g : ℤ)
          = 2 * ((S₀.max' hS₀ : ℤ) * (g : ℤ)) * ((S₀.min' hS₀ / S₀.card : ℕ) : ℤ) -
              (S₀.min' hS₀ : ℤ) * (g : ℤ) := by ring
        _ = 2 * (S.max' hS : ℤ) * (((S.min' hS / g) / S.card : ℕ) : ℤ) - (S.min' hS : ℤ) := by
            rw [hmaxZ, hminZ, hdiv_eq]
        _ < (k * g : ℤ) := by exact_mod_cast hk
    exact lt_of_mul_lt_mul_right h_scaled hgZ.le
  have hk_cl : k ∈ closure (S₀ : Set ℕ) :=
    selmerBound_mem_closure hS₀ hS₀_pos (hS₀_card.symm ▸ hcard) hS₀_gcd hS₀_inj hk0
  rw [Finset.coe_image] at hk_cl
  exact (mul_mem_closure_iff_mem_closure_div hg_pos hdvd k).mpr hk_cl

/-- Equivalence between `1 ∈ (· / g) '' S` and `g ∈ S` for nonempty positive `S : Finset ℕ`
with `g = Nat.setGcd (S : Set ℕ)`. -/
theorem one_mem_div_image_setGcd_iff {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) :
    1 ∈ (fun s ↦ s / Nat.setGcd (S : Set ℕ)) '' (S : Set ℕ) ↔
      Nat.setGcd (S : Set ℕ) ∈ S := by
  set g := Nat.setGcd (S : Set ℕ)
  have hg_pos : 0 < g := setGcd_pos_of_nonempty_pos hS hpos
  constructor
  · rintro ⟨s, hsS, hs_eq⟩
    dsimp only at hs_eq
    have hmul : s = s / g * g := (Nat.div_mul_cancel (Nat.setGcd_dvd_of_mem hsS)).symm
    rw [hs_eq, one_mul] at hmul
    exact hmul ▸ Finset.mem_coe.mp hsS
  · exact fun hg_mem ↦ ⟨g, Finset.mem_coe.mpr hg_mem, Nat.div_self hg_pos⟩

private lemma mul_gcd_minimal_generator_subset {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hg_not : Nat.setGcd (S : Set ℕ) ∉ S) :
    ∃ M : Finset ℕ, ∃ hM : M.Nonempty,
      M ⊆ S ∧ 2 ≤ M.card ∧ (∀ m ∈ M, 0 < m ∧ 0 < m / Nat.setGcd (S : Set ℕ)) ∧
      M.min' hM = S.min' hS ∧ M.max' hM ≤ S.max' hS ∧ M.min' hM < M.max' hM ∧
      (∀ k : ℕ,
        2 * (M.max' hM : ℤ) * (((M.min' hM / Nat.setGcd (S : Set ℕ)) / M.card : ℕ) : ℤ) -
          (M.min' hM : ℤ) < (k * Nat.setGcd (S : Set ℕ) : ℤ) →
        k * Nat.setGcd (S : Set ℕ) ∈ closure (S : Set ℕ)) := by
  set g := Nat.setGcd (S : Set ℕ)
  have hg_pos : 0 < g := setGcd_pos_of_nonempty_pos hS hpos
  have hdvd : ∀ s ∈ S, g ∣ s := fun s hs ↦ Nat.setGcd_dvd_of_mem (Finset.mem_coe.mpr hs)
  set S₀ := S.image (· / g)
  have hS₀ : S₀.Nonempty := hS.image _
  have hS₀_pos : ∀ u ∈ S₀, 0 < u := image_div_pos hpos hg_pos hdvd
  have hS₀_gcd : Nat.setGcd (S₀ : Set ℕ) = 1 := setGcd_image_div_eq_one hS hpos
  have h1_not_S₀ : 1 ∉ S₀ := by
    intro h1
    rw [← Finset.mem_coe, Finset.coe_image] at h1
    exact hg_not ((one_mem_div_image_setGcd_iff hS hpos).mp h1)
  have hS₀_ge2 : ∀ u ∈ (S₀ : Set ℕ), 2 ≤ u := fun u hu ↦ by
    have hu_pos := hS₀_pos u (Finset.mem_coe.mp hu)
    have hu_ne1 : u ≠ 1 := fun h1 ↦ h1_not_S₀ (h1 ▸ Finset.mem_coe.mp hu)
    omega
  have hS₀_ne_top : closure (S₀ : Set ℕ) ≠ ⊤ := fun htop ↦
    one_notMem_closure_of_two_le hS₀_ge2 (htop ▸ trivial)
  obtain ⟨hM₀, hM₀_sub, hM₀_clos, hM₀_pos, hM₀_card, hM₀_min, hM₀_inj⟩ :=
    minimalGenerators_closure_finset_props hS₀_pos hS₀_gcd
  set M₀ := (closure (S₀ : Set ℕ)).finite_minimalGenerators.toFinset
  set M := M₀.image (· * g)
  have hM : M.Nonempty := hM₀.image _
  have hM_sub : M ⊆ S := fun m hm ↦ by
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨s, hsS, hs_eq⟩ := Finset.mem_image.mp (hM₀_sub hm₀)
    rw [← hs_eq, Nat.div_mul_cancel (hdvd s hsS)]
    exact hsS
  have hM_2 : 2 ≤ M.card := by
    have hcard := Finset.card_image_of_injective M₀
      (fun a b hab ↦ Nat.eq_of_mul_eq_mul_right hg_pos hab)
    exact hcard ▸ hM₀_card hS₀_ne_top
  have hM_pos : ∀ m ∈ M, 0 < m ∧ 0 < m / g := fun m hm ↦ by
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
    rw [Nat.mul_div_cancel _ hg_pos]
    exact ⟨Nat.mul_pos (hM₀_pos m₀ hm₀) hg_pos, hM₀_pos m₀ hm₀⟩
  have hM_min_mul : M.min' hM = M₀.min' hM₀ * g := by
    apply le_antisymm
    · exact Finset.min'_le M _ (Finset.mem_image_of_mem _ (Finset.min'_mem M₀ hM₀))
    · obtain ⟨m₀, hm₀, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem M hM)
      exact hm_eq ▸ Nat.mul_le_mul_right g (Finset.min'_le M₀ m₀ hm₀)
  have hM_min_eq : M.min' hM = S.min' hS := by
    rw [hM_min_mul, hM₀_min, min'_closure_eq_numericalMultiplicity hS₀ hS₀_pos hS₀_gcd]
    exact min'_image_div_mul hS hdvd
  have hM_max_le : M.max' hM ≤ S.max' hS := Finset.le_max' S _ (hM_sub (Finset.max'_mem M hM))
  have hM_lt : M.min' hM < M.max' hM := by
    refine lt_of_le_of_ne (Finset.min'_le M _ (Finset.max'_mem M hM)) fun heq ↦ ?_
    have hsub1 : M ⊆ {M.min' hM} := fun x hx ↦ Finset.mem_singleton.mpr (by
      have := Finset.min'_le M x hx; have := Finset.le_max' M x hx; omega)
    have hc := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
    omega
  have hM_gcd : Nat.setGcd (M : Set ℕ) = g := by
    have hdvdM : ∀ m ∈ M, g ∣ m := fun m hm ↦ hdvd m (hM_sub hm)
    have hg_dvd_gM : g ∣ Nat.setGcd (M : Set ℕ) :=
      Nat.dvd_setGcd_iff.mpr fun m hm ↦ hdvdM m (Finset.mem_coe.mp hm)
    apply Nat.dvd_antisymm _ hg_dvd_gM
    have hM₀_gcd : Nat.setGcd (M₀ : Set ℕ) = 1 := by
      rw [← Nat.setGcd_closure, hM₀_clos, Nat.setGcd_closure]; exact hS₀_gcd
    set gM := Nat.setGcd (M : Set ℕ)
    have hgM_div_dvd : gM / g ∣ 1 := by
      rw [← hM₀_gcd]
      refine Nat.dvd_setGcd_iff.mpr fun u hu ↦ ?_
      have hdm := Nat.setGcd_dvd_of_mem
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem (· * g) (Finset.mem_coe.mp hu)))
      change gM ∣ u * g at hdm
      rw [← Nat.div_mul_cancel hg_dvd_gM] at hdm
      exact (Nat.mul_dvd_mul_iff_right hg_pos).mp hdm
    rw [Nat.dvd_one] at hgM_div_dvd
    have hmul1 : gM / g * g = g := by rw [hgM_div_dvd, one_mul]
    rw [Nat.div_mul_cancel hg_dvd_gM] at hmul1
    exact hmul1 ▸ dvd_rfl
  have hM_inj : Set.InjOn (· % M.min' hM) (M : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hmod_mul : (a₀ % M₀.min' hM₀) * g = (b₀ % M₀.min' hM₀) * g := by
      simpa only [hM_min_mul, Nat.mul_mod_mul_right] using hab
    rw [hM₀_inj (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀)
      (Nat.eq_of_mul_eq_mul_right hg_pos hmod_mul)]
  refine ⟨M, hM, hM_sub, hM_2, hM_pos, hM_min_eq, hM_max_le, hM_lt, fun k hk ↦ ?_⟩
  have hk' : 2 * (M.max' hM : ℤ) * (((M.min' hM / Nat.setGcd (M : Set ℕ)) / M.card : ℕ) : ℤ) -
      (M.min' hM : ℤ) < (k * Nat.setGcd (M : Set ℕ) : ℤ) := by
    simpa only [hM_gcd] using hk
  have hmemM := selmerBound_scaled_mem_closure_of_injOn hM
    (fun m hm ↦ (hM_pos m hm).1) hM_2 hM_inj hk'
  rw [hM_gcd] at hmemM
  exact closure_mono (Finset.coe_subset.mpr hM_sub) hmemM

/-- **Minimal-generator extraction for scaled Selmer bounds**: given nonempty positive
`S : Finset ℕ` with `g := Nat.setGcd (S : Set ℕ) ∉ S`, there exists a minimal generating subset
`M ⊆ S` with `2 ≤ M.card`, `M.max' ≤ S.max'`, `M.min' < M.max'`, and Selmer's closure bound
for multiples `k * g`. -/
theorem mul_gcd_mem_closure_of_selmer_gt {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hg_not : Nat.setGcd (S : Set ℕ) ∉ S) :
    ∃ M : Finset ℕ, ∃ hM : M.Nonempty,
      M ⊆ S ∧
      2 ≤ M.card ∧
      (∀ m ∈ M, 0 < m ∧ 0 < m / Nat.setGcd (S : Set ℕ)) ∧
      M.max' hM ≤ S.max' hS ∧
      M.min' hM < M.max' hM ∧
      (∀ k : ℕ,
        2 * (M.max' hM : ℤ) * (((M.min' hM / Nat.setGcd (S : Set ℕ)) / M.card : ℕ) : ℤ) -
          (M.min' hM : ℤ) < (k * Nat.setGcd (S : Set ℕ) : ℤ) →
        k * Nat.setGcd (S : Set ℕ) ∈ closure (S : Set ℕ)) := by
  obtain ⟨M, hM, hsub, hcard, hMpos, -, hmax, hlt, hbound⟩ :=
    mul_gcd_minimal_generator_subset hS hpos hg_not
  exact ⟨M, hM, hsub, hcard, hMpos, hmax, hlt, hbound⟩

/-- **Scaled Selmer bound (general positive finite generating set)**: for nonempty `S : Finset ℕ`
with positive elements and `g := Nat.setGcd (S : Set ℕ) ∉ S` (allowing redundant generators in
`S`), every multiple `k * g` exceeding `2 * S.max' hS * ⌊(S.min' hS / g) / 2⌋ - S.min' hS` belongs
to `AddSubmonoid.closure (S : Set ℕ)`. -/
theorem selmerBound_scaled_mem_closure {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 0 < s) (hg_not : Nat.setGcd (S : Set ℕ) ∉ S) {k : ℕ}
    (hk : 2 * (S.max' hS : ℤ) * (((S.min' hS / Nat.setGcd (S : Set ℕ)) / 2 : ℕ) : ℤ) -
        (S.min' hS : ℤ) < (k * Nat.setGcd (S : Set ℕ) : ℤ)) :
    k * Nat.setGcd (S : Set ℕ) ∈ closure (S : Set ℕ) := by
  obtain ⟨M, hM, _, hcard, _, hmin, hmax, _, hbound⟩ :=
    mul_gcd_minimal_generator_subset hS hpos hg_not
  set g := Nat.setGcd (S : Set ℕ)
  have hdiv_le : (M.min' hM / g) / M.card ≤ (S.min' hS / g) / 2 := by
    rw [hmin]; exact Nat.div_le_div_left hcard (by decide)
  have hbound_le :
      2 * (M.max' hM : ℤ) * (((M.min' hM / g) / M.card : ℕ) : ℤ) - (M.min' hM : ℤ) ≤
        2 * (S.max' hS : ℤ) * (((S.min' hS / g) / 2 : ℕ) : ℤ) - (S.min' hS : ℤ) := by
    have hmaxZ : (M.max' hM : ℤ) ≤ (S.max' hS : ℤ) := by exact_mod_cast hmax
    have hdivZ : (((M.min' hM / g) / M.card : ℕ) : ℤ) ≤ (((S.min' hS / g) / 2 : ℕ) : ℤ) := by
      exact_mod_cast hdiv_le
    have hminZ : (M.min' hM : ℤ) = (S.min' hS : ℤ) := by exact_mod_cast hmin
    have hdiv_nonneg : (0 : ℤ) ≤ (((M.min' hM / g) / M.card : ℕ) : ℤ) := Int.natCast_nonneg _
    have hSmax_nonneg : (0 : ℤ) ≤ (S.max' hS : ℤ) := Int.natCast_nonneg _
    rw [hminZ]; nlinarith
  exact hbound k (lt_of_le_of_lt hbound_le hk)

end ScaledSelmerBound

section Witnesses

private theorem numericalFrobenius_closure_pair_eq {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : Nat.Coprime a b) :
    (closure ({a, b} : Set ℕ)).numericalFrobenius = ((a * b - a - b : ℕ) : ℤ) := by
  rw [numericalFrobenius_eq_natCast_iff]
  exact frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha hb)

/-- Penultimate-generator failure witness: `F({2, 5}) = 3 > 2 * 2 * ⌊2 / 2⌋ - 2 = 2`, showing
that `sₙ` (and not `s_{n-1}`) is required in Selmer's bound. -/
theorem numericalFrobenius_two_five_gt_selmer_penultimate :
    (closure ({2, 5} : Set ℕ)).numericalFrobenius = 3 ∧
      2 * (2 : ℤ) * ((2 / 2 : ℕ) : ℤ) - 2 <
        (closure ({2, 5} : Set ℕ)).numericalFrobenius := by
  have hf : (closure ({2, 5} : Set ℕ)).numericalFrobenius = 3 := by
    simpa using numericalFrobenius_closure_pair_eq (a := 2) (b := 5)
      (by decide) (by decide) (by decide)
  exact ⟨hf, by rw [hf]; norm_num⟩

/-- Non-minimal-generator failure witness: `F({2, 3, 4}) = 1 > 2 * 4 * ⌊2 / 3⌋ - 2 = -2`, showing
that redundant generators congruent modulo `s₁` cannot be included in `n`. -/
theorem numericalFrobenius_two_three_four_gt_selmer_nonminimal :
    (closure ({2, 3, 4} : Set ℕ)).numericalFrobenius = 1 ∧
      2 * (4 : ℤ) * ((2 / 3 : ℕ) : ℤ) - 2 <
        (closure ({2, 3, 4} : Set ℕ)).numericalFrobenius := by
  have hclos : closure ({2, 3, 4} : Set ℕ) = closure ({2, 3} : Set ℕ) := by
    apply le_antisymm
    · refine closure_le.mpr ?_
      rintro x (rfl | rfl | rfl)
      · exact subset_closure (by simp)
      · exact subset_closure (by simp)
      · have h2 : (2 : ℕ) ∈ closure ({2, 3} : Set ℕ) := subset_closure (by simp)
        simpa using add_mem h2 h2
    · exact closure_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  have hf : (closure ({2, 3, 4} : Set ℕ)).numericalFrobenius = 1 := by
    rw [hclos]
    simpa using numericalFrobenius_closure_pair_eq (a := 2) (b := 3)
      (by decide) (by decide) (by decide)
  exact ⟨hf, by rw [hf]; norm_num⟩

/-- Sharpness witness: `F({3, 4}) = 5 = 2 * 4 * ⌊3 / 2⌋ - 3`, attaining exact equality in Selmer's
Frobenius bound. -/
theorem numericalFrobenius_three_four_eq_selmerBound :
    (closure ({3, 4} : Set ℕ)).numericalFrobenius = 5 ∧
      (closure ({3, 4} : Set ℕ)).numericalFrobenius =
        2 * (4 : ℤ) * ((3 / 2 : ℕ) : ℤ) - 3 := by
  have hf : (closure ({3, 4} : Set ℕ)).numericalFrobenius = 5 := by
    simpa using numericalFrobenius_closure_pair_eq (a := 3) (b := 4)
      (by decide) (by decide) (by decide)
  exact ⟨hf, by rw [hf]; norm_num⟩

/-- Three-generator positive witness: `F({3, 5, 7}) = 4 ≤ 2 * 7 * ⌊3 / 3⌋ - 3 = 11`. -/
theorem numericalFrobenius_three_five_seven_le_selmerBound :
    (closure ({3, 5, 7} : Set ℕ)).numericalFrobenius = 4 ∧
      (closure ({3, 5, 7} : Set ℕ)).numericalFrobenius ≤
        2 * (7 : ℤ) * ((3 / 3 : ℕ) : ℤ) - 3 := by
  have hmem_iff : ∀ k : ℕ, k ∈ closure ({3, 5, 7} : Set ℕ) ↔ k = 0 ∨ k = 3 ∨ 5 ≤ k := by
    intro k; constructor
    · intro hk
      refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl)
        (fun a b _ _ ha hb ↦ ?_) hk
      · rcases hx with rfl | rfl | rfl <;> omega
      · rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;> omega
    · rintro (rfl | rfl | hk5)
      · exact zero_mem _
      · exact subset_closure (by simp)
      · have h3 : (3 : ℕ) ∈ closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
        have h5 : (5 : ℕ) ∈ closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
        have h7 : (7 : ℕ) ∈ closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
        have hmul : ∀ q : ℕ, 3 * q ∈ closure ({3, 5, 7} : Set ℕ) := fun q ↦ by
          simpa only [smul_eq_mul, mul_comm] using (closure ({3, 5, 7} : Set ℕ)).nsmul_mem h3 q
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with hr | hr | hr
        · exact (show k = 3 * (k / 3) by omega) ▸ hmul (k / 3)
        · exact (show k = 7 + 3 * ((k - 7) / 3) by omega) ▸ add_mem h7 (hmul ((k - 7) / 3))
        · exact (show k = 5 + 3 * ((k - 5) / 3) by omega) ▸ add_mem h5 (hmul ((k - 5) / 3))
  have hf : (closure ({3, 5, 7} : Set ℕ)).numericalFrobenius = 4 := by
    apply (numericalFrobenius_eq_natCast_iff _ 4).mpr
    refine ⟨?_, fun k hk ↦ (hmem_iff k).mpr (Or.inr (Or.inr (by omega)))⟩
    rw [hmem_iff]; omega
  exact ⟨hf, by rw [hf]; norm_num⟩

end Witnesses

end AddSubmonoid
