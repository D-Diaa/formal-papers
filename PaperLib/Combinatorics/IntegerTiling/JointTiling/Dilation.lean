module

public import PaperLib.Combinatorics.IntegerTiling.JointTiling.AmenableSaturation
public import PaperLib.Combinatorics.IntegerTiling.JointTiling.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import PaperLib.Analysis.SequenceSpace.BanachLimit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dilation Lemma and Bounded-Rank Periodic Decomposition for Joint Co-tilings

This module proves the dilation invariance lemma for finite translational tilings over abelian
groups and derives the bounded-rank periodic decomposition for joint co-tiles of normalized
independent tile families in $\mathbb{Z}^d$.

## Main declarations

* **Modulo-prime dilation congruence**: `JointTiling.sum_dilation_modEq_prime`,
  `JointTiling.finConv_dilation_mod_prime`, `JointTiling.finConv_dilation_zmod_eq_one`.
* **Exact dilation invariance**: `JointTiling.dilation_invariance_of_sum`,
  `JointTiling.dilation_invariance_of_finConv_sum`,
  `JointTiling.dilation_invariance_of_finConv`,
  `JointTiling.dilation_invariance_of_finConv_mod_factorial`,
  `JointTiling.dilation_invariance_of_isJointCotile`,
  `JointTiling.dilation_invariance_of_isJointCotile_mod_factorial`,
  `JointTiling.exists_dilated_mem_of_finConv`, `JointTiling.exists_dilated_in_range`.
* **Bounded-rank decomposition**: `JointTiling.IsNormalizedIndependent.le_dim`,
  `JointTiling.exists_bounded_rank_decomp_of_finConv`,
  `JointTiling.exists_bounded_rank_decomp_of_isJointCotile`.
* **Witnesses**: `JointTiling.isJointCotile_dilation_checkerboard_three`,
  `JointTiling.not_dilation_invariance_even`,
  `JointTiling.bounded_rank_decomp_checkerboard`.
-/

open Filter Module
open scoped ENNReal

namespace JointTiling

@[expose] public section

/-! ### Section 1: Modulo-Prime Dilation Congruence -/

section DilationModPrime

private lemma sum_nat_iterated_conv {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (v : ι → G) (uNat : G → ℕ) (hconv : ∀ x, ∑ i : ι, uNat (x - v i) = 1) :
    ∀ (n : ℕ) (x : G),
      ∑ g : Fin (n + 1) → ι, uNat (x - ∑ i : Fin (n + 1), v (g i)) = (Fintype.card ι) ^ n
  | 0, x => by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) (fun g ↦ uNat (x - ∑ i : Fin 1, v (g i)))
      (fun i ↦ uNat (x - v i)) (fun g ↦ by simp)]
    simpa using hconv x
  | n + 1, x => by
    have ih := sum_nat_iterated_conv v uNat hconv n
    rw [Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 2) ↦ ι).symm
      (fun g : Fin (n + 2) → ι ↦ uNat (x - ∑ i : Fin (n + 2), v (g i)))
      (fun p : ι × (Fin (n + 1) → ι) ↦
        uNat ((x - v p.1) - ∑ i : Fin (n + 1), v (p.2 i)))
      (fun g ↦ by
        dsimp [Fin.consEquiv]
        rw [Fin.sum_univ_succ, sub_sub]
        rfl)]
    rw [Fintype.sum_prod_type]
    simp only [ih, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring

private structure CyclicSeq (p : ℕ) (ι : Type*) where
  fn : Fin p → ι

private instance instFintypeCyclicSeq (p : ℕ) (ι : Type*) [Fintype ι] :
    Fintype (CyclicSeq p ι) :=
  Fintype.ofEquiv (Fin p → ι) ⟨CyclicSeq.mk, CyclicSeq.fn, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instAddActionCyclicSeq (p : ℕ) (ι : Type*) [NeZero p] :
    AddAction (Fin p) (CyclicSeq p ι) where
  vadd a g := ⟨fun i ↦ g.fn (i + a)⟩
  zero_vadd g := by
    cases g
    change CyclicSeq.mk (fun i ↦ _) = _
    simp only [add_zero]
  add_vadd a b g := by
    cases g with
    | mk fn =>
      change CyclicSeq.mk (fun i ↦ fn (i + (a + b))) = CyclicSeq.mk (fun i ↦ fn ((i + a) + b))
      congr 1
      ext i
      rw [add_assoc]

private lemma sum_cyclic_orbit_modEq_prime {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (v : ι → G) (uNat : G → ℕ) {p : ℕ} (hp : p.Prime) (x : G) :
    (∑ g : Fin p → ι, uNat (x - ∑ i : Fin p, v (g i))) ≡
      ∑ j : ι, uNat (x - (p : ℕ) • v j) [MOD p] := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let φ : CyclicSeq p ι → ℕ := fun g ↦ uNat (x - ∑ i : Fin p, v (g.fn i))
  have hφ_inv : ∀ (a : Fin p) (g : CyclicSeq p ι), φ (a +ᵥ g) = φ g := fun a g ↦ by
    dsimp only [φ]
    congr 2
    exact Equiv.sum_comp (Equiv.addRight a) (fun i ↦ v (g.fn i))
  have hLHS : (∑ g : Fin p → ι, uNat (x - ∑ i : Fin p, v (g i))) = ∑ g : CyclicSeq p ι, φ g :=
    Fintype.sum_equiv ⟨CyclicSeq.mk, CyclicSeq.fn, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
  rw [hLHS, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  let Ω := Quotient (AddAction.orbitRel (Fin p) (CyclicSeq p ι))
  have hsum_orb :
      (∑ g : CyclicSeq p ι, (φ g : ZMod p)) =
        ∑ q : (Σ ω : Ω, AddAction.orbitRel.Quotient.orbit ω), (φ q.2.1 : ZMod p) :=
    Fintype.sum_equiv (AddAction.selfEquivSigmaOrbits' (Fin p) (CyclicSeq p ι)) _ _
      (fun _ ↦ rfl)
  rw [hsum_orb, Fintype.sum_sigma]
  have horb_const : ∀ (ω : Ω) (y : AddAction.orbitRel.Quotient.orbit ω),
      φ y.1 = φ ω.out := fun ω y ↦ by
    have hy : y.1 ∈ AddAction.orbit (Fin p) ω.out := by
      rw [← AddAction.orbitRel.Quotient.orbit_eq_orbit_out (G := Fin p) (α := CyclicSeq p ι)
        ω Quotient.out_eq']
      exact y.2
    obtain ⟨a, ha⟩ := hy
    rw [← ha, hφ_inv]
  have horb_sum : ∀ ω : Ω,
      (∑ y : AddAction.orbitRel.Quotient.orbit ω, (φ y.1 : ZMod p)) =
        (Fintype.card (AddAction.orbit (Fin p) ω.out) : ZMod p) * (φ ω.out : ZMod p) := by
    intro ω
    have hconst : ∀ y : AddAction.orbitRel.Quotient.orbit ω,
        (φ y.1 : ZMod p) = (φ ω.out : ZMod p) :=
      fun y ↦ congrArg Nat.cast (horb_const ω y)
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    rw [Fintype.card_congr (Set.equivOfEq (AddAction.orbitRel.Quotient.orbit_eq_orbit_out
      (G := Fin p) (α := CyclicSeq p ι) ω Quotient.out_eq'))]
  simp only [horb_sum]
  have hdvd : ∀ ω : Ω, Fintype.card (AddAction.orbit (Fin p) ω.out) ∣ p := fun ω ↦ by
    have h := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (Fin p) ω.out
    rw [Fintype.card_fin] at h
    exact ⟨_, h.symm⟩
  have hsplit : ∀ ω : Ω, Fintype.card (AddAction.orbit (Fin p) ω.out) = 1 ∨
      Fintype.card (AddAction.orbit (Fin p) ω.out) = p := fun ω ↦
    (Nat.dvd_prime hp).mp (hdvd ω)
  have hterm : ∀ ω : Ω,
      (Fintype.card (AddAction.orbit (Fin p) ω.out) : ZMod p) * (φ ω.out : ZMod p) =
        if Fintype.card (AddAction.orbit (Fin p) ω.out) = 1 then (φ ω.out : ZMod p) else 0 := by
    intro ω
    rcases hsplit ω with h1 | hp'
    · simp [h1]
    · simp [hp', hp.ne_one]
  simp only [hterm, ← Finset.sum_filter]
  let S₁ : Finset Ω := Finset.univ.filter fun ω : Ω ↦
    Fintype.card (AddAction.orbit (Fin p) ω.out) = 1
  let e₁ : ι → Ω := fun j ↦ Quotient.mk'' ⟨fun _ ↦ j⟩
  have he₁_out : ∀ j : ι, (e₁ j).out = ⟨fun _ ↦ j⟩ := fun j ↦ by
    have hout : (e₁ j).out ∈ AddAction.orbit (Fin p) ⟨fun _ ↦ j⟩ :=
      Quotient.exact' (Quotient.out_eq' (e₁ j))
    obtain ⟨a, ha⟩ := hout
    rw [← ha]
    rfl
  have he₁_mem : ∀ j : ι, e₁ j ∈ S₁ := fun j ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, he₁_out]
    have horb_sub : AddAction.orbit (Fin p) (⟨fun _ ↦ j⟩ : CyclicSeq p ι) = {⟨fun _ ↦ j⟩} := by
      ext g
      simp only [AddAction.mem_orbit_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨a, rfl⟩; rfl, by rintro rfl; exact ⟨0, rfl⟩⟩
    rw [Fintype.card_congr (Set.equivOfEq horb_sub)]
    simp
  have he₁_surj : ∀ ω ∈ S₁, ∃ j : ι, e₁ j = ω := fun ω hω ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hmul := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (Fin p) ω.out
    rw [hω, one_mul, Fintype.card_fin] at hmul
    have hstab : AddAction.stabilizer (Fin p) ω.out = ⊤ := by
      rw [← AddSubgroup.card_eq_iff_eq_top]
      simpa [Fintype.card_fin] using hmul
    have hfix : ∀ i : Fin p, ω.out.fn i = ω.out.fn 0 := fun i ↦ by
      have hi : i +ᵥ ω.out = ω.out := by rw [← AddAction.mem_stabilizer_iff, hstab]; trivial
      have heq := congrFun (congrArg CyclicSeq.fn hi) 0
      change ω.out.fn (0 + i) = ω.out.fn 0 at heq
      simpa using heq
    refine ⟨ω.out.fn 0, ?_⟩
    have hseq : (⟨fun _ ↦ ω.out.fn 0⟩ : CyclicSeq p ι) = ω.out :=
      congrArg CyclicSeq.mk (funext fun i ↦ (hfix i).symm)
    change Quotient.mk'' ⟨fun _ ↦ ω.out.fn 0⟩ = ω
    rw [hseq]
    exact Quotient.out_eq' ω
  have hS_eq : (∑ ω ∈ S₁, (φ ω.out : ZMod p)) = ∑ j : ι, (φ (e₁ j).out : ZMod p) := by
    symm
    refine Finset.sum_nbij' (fun j ↦ e₁ j) (fun ω ↦ ω.out.fn 0)
      (fun j _ ↦ he₁_mem j) (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ by rw [he₁_out]) (fun ω hω ↦ ?_) (fun j _ ↦ rfl)
    obtain ⟨j, rfl⟩ := he₁_surj ω hω
    rw [he₁_out]
  rw [hS_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he₁_out]
  simp [φ, Finset.sum_const]

/-- Modulo-prime dilation congruence for finite index-family sums of Boolean configurations:
if `∑ i : ι, u (x - v i) = 1` everywhere for a Boolean `u : G → ℝ`, then for any prime `p`,
`∑ i : ι, 1_{u = 1}(x - p • v i) ≡ |ι|^(p - 1) [MOD p]`. -/
theorem sum_dilation_modEq_prime {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (v : ι → G) {u : G → ℝ} (hu : IsBooleanConfig u)
    (hconv : ∀ x, ∑ i : ι, u (x - v i) = 1) {p : ℕ} (hp : p.Prime) (x : G) :
    (∑ i : ι, (if u (x - (p : ℕ) • v i) = 1 then 1 else 0)) ≡
      (Fintype.card ι) ^ (p - 1) [MOD p] := by
  classical
  let uNat : G → ℕ := fun y ↦ if u y = 1 then 1 else 0
  have hu_cast : ∀ y, (uNat y : ℝ) = u y := fun y ↦ by
    rcases hu y with h | h <;> simp [uNat, h]
  have hconvNat : ∀ y, ∑ i : ι, uNat (y - v i) = 1 := fun y ↦
    Nat.cast_injective (R := ℝ) (by simpa [hu_cast] using hconv y)
  have hiter := sum_nat_iterated_conv v uNat hconvNat (p - 1) x
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hp1] at hiter
  have hmod := (sum_cyclic_orbit_modEq_prime v uNat hp x).symm
  rwa [hiter] at hmod

/-- Modulo-prime dilation congruence in `ZMod p` for finite convolutions `finConv F u`. -/
theorem finConv_dilation_mod_prime {G : Type*} [AddCommGroup G] (F : Finset G)
    {u : G → ℝ} (hu : IsBooleanConfig u) (hconv : ∀ x, finConv F u x = 1)
    {p : ℕ} (hp : p.Prime) (x : G) :
    (∑ f ∈ F, (if u (x - (p : ℕ) • f) = 1 then (1 : ZMod p) else 0)) =
      (F.card : ZMod p) ^ (p - 1) := by
  classical
  have hconv' : ∀ y, ∑ f : F, u (y - f.1) = 1 := fun y ↦ by
    rw [Finset.sum_coe_sort F (fun f ↦ u (y - f))]
    exact hconv y
  have hmod := sum_dilation_modEq_prime (fun f : F ↦ f.1) hu hconv' hp x
  rw [← ZMod.natCast_eq_natCast_iff] at hmod
  push_cast at hmod
  rw [← Finset.sum_coe_sort F (fun f ↦ if u (x - (p : ℕ) • f) = 1 then (1 : ZMod p) else 0)]
  rw [hmod, Fintype.card_coe]

/-- When a prime `p` does not divide `F.card`, the dilated `ZMod p` sum equals `1`. -/
theorem finConv_dilation_zmod_eq_one {G : Type*} [AddCommGroup G] (F : Finset G)
    {u : G → ℝ} (hu : IsBooleanConfig u) (hconv : ∀ x, finConv F u x = 1)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ F.card) (x : G) :
    (∑ f ∈ F, (if u (x - (p : ℕ) • f) = 1 then (1 : ZMod p) else 0)) = 1 := by
  rw [finConv_dilation_mod_prime F hu hconv hp x]
  have hcop : F.card.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hflt := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  rw [← ZMod.natCast_eq_natCast_iff] at hflt
  simpa using hflt

end DilationModPrime

/-! ### Section 2: Exact Dilation Invariance and Range Witnesses -/

section DilationInvariance

private lemma dilation_invariance_of_sum_prime {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (v : ι → G) {u : G → ℝ} (hu : IsBooleanConfig u)
    (hconv : ∀ x, ∑ i : ι, u (x - v i) = 1) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ Fintype.card ι) :
    ∀ x, ∑ i : ι, u (x - (p : ℕ) • v i) = 1 := by
  classical
  let uNat : G → ℕ := fun y ↦ if u y = 1 then 1 else 0
  have hu_cast : ∀ y, (uNat y : ℝ) = u y := fun y ↦ by
    rcases hu y with h | h <;> simp [uNat, h]
  have hconvNat : ∀ y, ∑ i : ι, uNat (y - v i) = 1 := fun y ↦
    Nat.cast_injective (R := ℝ) (by simpa [hu_cast] using hconv y)
  let w : G → ℕ := fun y ↦ ∑ i : ι, uNat (y - (p : ℕ) • v i)
  have hw_mod : ∀ y, w y ≡ 1 [MOD p] := fun y ↦ by
    have hmod := sum_dilation_modEq_prime v hu hconv hp y
    have hflt := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hndvd).symm
    exact hmod.trans hflt
  have hw_pos : ∀ y, 1 ≤ w y := fun y ↦ by
    by_contra h0
    have hwy : w y = 0 := by omega
    have h1 := hw_mod y
    rw [hwy, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h1
    omega
  have hw_sum : ∀ z, ∑ i : ι, w (z - v i) = Fintype.card ι := fun z ↦ by
    simp only [w]
    rw [Finset.sum_comm]
    have hinner : ∀ j : ι, ∑ i : ι, uNat (z - v i - (p : ℕ) • v j) = 1 := fun j ↦ by
      simpa only [sub_right_comm] using hconvNat (z - (p : ℕ) • v j)
    simp [hinner]
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 := hconvNat 0
    simp at h0
  obtain ⟨i₀⟩ := hne
  intro x
  have hsum := hw_sum (x + v i₀)
  have hle : ∀ i ∈ (Finset.univ : Finset ι), 1 ≤ w (x + v i₀ - v i) := fun i _ ↦ hw_pos _
  have hwx : w x = 1 := by
    by_contra hne1
    have hlt_i0 : 1 < w (x + v i₀ - v i₀) := by
      have h1 := hw_pos x
      have hx_eq : x + v i₀ - v i₀ = x := add_sub_cancel_right x (v i₀)
      rw [hx_eq]
      omega
    have hstrict := Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hstrict
    omega
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hwx
  simpa [w, hu_cast] using hcast

/-- Exact dilation invariance for finite indexed sums of Boolean configurations:
if `∑ i : ι, u (x - v i) = 1` everywhere and `1 ≤ r` is coprime to `Fintype.card ι`,
then `∑ i : ι, u (x - (r : ℤ) • v i) = 1` everywhere. -/
theorem dilation_invariance_of_sum {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (v : ι → G) {u : G → ℝ} (hu : IsBooleanConfig u)
    (hconv : ∀ x, ∑ i : ι, u (x - v i) = 1) :
    ∀ (r : ℕ), 1 ≤ r → r.Coprime (Fintype.card ι) →
      ∀ x, ∑ i : ι, u (x - (r : ℤ) • v i) = 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hrcop x
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simpa using hconv x
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ r := Nat.minFac_dvd r
      let r' := r / p
      have hr_eq : r = p * r' := (Nat.mul_div_cancel' hpdvd).symm
      have hr'1 : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hr'lt : r' < r := Nat.div_lt_self (by omega) hp.one_lt
      have hcop_mul : (p * r').Coprime (Fintype.card ι) := by rwa [← hr_eq]
      have hpcop : p.Coprime (Fintype.card ι) := hcop_mul.coprime_dvd_left (dvd_mul_right p r')
      have hr'cop : r'.Coprime (Fintype.card ι) := hcop_mul.coprime_dvd_left (dvd_mul_left r' p)
      have hpndvd : ¬ p ∣ Fintype.card ι := hp.coprime_iff_not_dvd.mp hpcop
      have hih : ∀ y, ∑ i : ι, u (y - (r' : ℤ) • v i) = 1 := ih r' hr'lt hr'1 hr'cop
      have hprime := dilation_invariance_of_sum_prime (fun i ↦ (r' : ℤ) • v i) hu hih hp hpndvd x
      simpa only [natCast_zsmul, hr_eq, mul_smul] using hprime

/-- Dilation invariance for finite convolution sums `∑ f ∈ F, u (x - (r : ℤ) • f) = 1` over
any abelian group `G`. -/
theorem dilation_invariance_of_finConv_sum {G : Type*} [AddCommGroup G] (F : Finset G)
    {u : G → ℝ} (hu : IsBooleanConfig u) (hconv : ∀ x, finConv F u x = 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hrcop : r.Coprime F.card) (x : G) :
    ∑ f ∈ F, u (x - (r : ℤ) • f) = 1 := by
  have hconv' : ∀ y, ∑ f : F, u (y - f.1) = 1 := fun y ↦ by
    rw [Finset.sum_coe_sort F (fun f ↦ u (y - f))]
    exact hconv y
  have h := dilation_invariance_of_sum (fun f : F ↦ f.1) hu hconv' r hr1
    (by simpa [Fintype.card_coe] using hrcop) x
  rwa [Finset.sum_coe_sort F (fun f ↦ u (x - (r : ℤ) • f))] at h

/-- **Dilation invariance for finite convolutions**: in any `ℤ`-torsion-free abelian group `G`
(in particular `ℤ^d`), if `finConv F u = 1` for a Boolean `u`, then
`finConv (F.image ((r : ℤ) • ·)) u = 1` for every `1 ≤ r` coprime to `F.card`. -/
theorem dilation_invariance_of_finConv {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Module.IsTorsionFree ℤ G] (F : Finset G) {u : G → ℝ} (hu : IsBooleanConfig u)
    (hconv : ∀ x, finConv F u x = 1) {r : ℕ} (hr1 : 1 ≤ r) (hrcop : r.Coprime F.card)
    (x : G) :
    finConv (F.image ((r : ℤ) • ·)) u x = 1 := by
  have hinj : Function.Injective (fun f : G ↦ (r : ℤ) • f) :=
    smul_right_injective G (Int.natCast_ne_zero.mpr (by omega))
  rw [finConv_apply, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  exact dilation_invariance_of_finConv_sum F hu hconv hr1 hrcop x

private lemma coprime_of_modEq_factorial {K m r : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hr : r ≡ 1 [MOD Nat.factorial K]) :
    r.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd r m).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpdvd : p ∣ Nat.gcd r m := Nat.minFac_dvd _
  have hpr : p ∣ r := hpdvd.trans (Nat.gcd_dvd_left r m)
  have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_right r m)
  have hpK : p ≤ K := (Nat.le_of_dvd hm1 hpm).trans hmK
  have hpfac : p ∣ Nat.factorial K := Nat.dvd_factorial hp.pos hpK
  have hmod : p ∣ 1 := by
    have h1 : (Nat.factorial K : ℤ) ∣ 1 - (r : ℤ) := Nat.ModEq.dvd hr
    have h2 : (p : ℤ) ∣ 1 - (r : ℤ) := (Int.ofNat_dvd.mpr hpfac).trans h1
    have h3 : (p : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hpr
    exact Int.ofNat_dvd.mp (by simpa using dvd_add h2 h3)
  exact hp.not_dvd_one hmod

/-- Factorial-congruence form of dilation invariance for `finConv`: if `F.card ≤ K`, `1 ≤ r`,
and `r ≡ 1 [MOD K!]`, then `finConv (F.image ((r : ℤ) • ·)) u x = 1`. -/
theorem dilation_invariance_of_finConv_mod_factorial {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Module.IsTorsionFree ℤ G] (F : Finset G) {u : G → ℝ} (hu : IsBooleanConfig u)
    (hconv : ∀ x, finConv F u x = 1) {K r : ℕ} (hFK : F.card ≤ K) (hr1 : 1 ≤ r)
    (hr : r ≡ 1 [MOD Nat.factorial K]) (x : G) :
    finConv (F.image ((r : ℤ) • ·)) u x = 1 := by
  have hF_pos : 1 ≤ F.card := by
    by_contra h0
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    have h := hconv x
    simp [hF0] at h
  exact dilation_invariance_of_finConv F hu hconv hr1
    (coprime_of_modEq_factorial hF_pos hFK hr) x

/-- **Dilation invariance for joint co-tiles**: if `A` is a joint co-tile of `F : ι → Finset G`
in a torsion-free abelian group `G` and `1 ≤ r` is coprime to every `(F i).card`, then `A` is
also a joint co-tile of the `r`-dilated tile family `fun i ↦ (F i).image ((r : ℤ) • ·)`. -/
theorem dilation_invariance_of_isJointCotile {G ι : Type*} [AddCommGroup G] [DecidableEq G]
    [Module.IsTorsionFree ℤ G] {F : ι → Finset G} {A : Set G} (hA : IsJointCotile F A)
    {r : ℕ} (hr1 : 1 ≤ r) (hrcop : ∀ i, r.Coprime (F i).card) :
    IsJointCotile (fun i ↦ (F i).image ((r : ℤ) • ·)) A := by
  rw [isJointCotile_iff_finConv_indicator] at hA ⊢
  intro i x
  exact dilation_invariance_of_finConv (F i) (isBooleanConfig_indicator A) (hA i)
    hr1 (hrcop i) x

/-- Factorial-congruence version of `dilation_invariance_of_isJointCotile`: if `(F i).card ≤ K`
for all `i`, `1 ≤ r`, and `r ≡ 1 [MOD K!]`, then `A` is a joint co-tile of the `r`-dilated
tile family. -/
theorem dilation_invariance_of_isJointCotile_mod_factorial {G ι : Type*} [AddCommGroup G]
    [DecidableEq G] [Module.IsTorsionFree ℤ G] {F : ι → Finset G} {A : Set G}
    (hA : IsJointCotile F A) {K r : ℕ} (hFK : ∀ i, (F i).card ≤ K) (hr1 : 1 ≤ r)
    (hr : r ≡ 1 [MOD Nat.factorial K]) :
    IsJointCotile (fun i ↦ (F i).image ((r : ℤ) • ·)) A := by
  rw [isJointCotile_iff_finConv_indicator] at hA ⊢
  intro i x
  exact dilation_invariance_of_finConv_mod_factorial (F i) (isBooleanConfig_indicator A)
    (hA i) (hFK i) hr1 hr x

/-- For any `x : G`, some dilated translate `x - (r : ℤ) • f` (`f ∈ F`) hits the support
`{y | u y = 1}` whenever `1 ≤ r` and `r.Coprime F.card`. -/
theorem exists_dilated_mem_of_finConv {G : Type*} [AddCommGroup G] (F : Finset G)
    {u : G → ℝ} (hu : IsBooleanConfig u) (hconv : ∀ x, finConv F u x = 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hrcop : r.Coprime F.card) (x : G) :
    ∃ f ∈ F, u (x - (r : ℤ) • f) = 1 := by
  have hsum := dilation_invariance_of_finConv_sum F hu hconv hr1 hrcop x
  by_contra hcon
  push Not at hcon
  have h0 : ∀ f ∈ F, u (x - (r : ℤ) • f) = 0 := fun f hf ↦
    (hu _).resolve_right (hcon f hf)
  rw [Finset.sum_eq_zero h0] at hsum
  norm_num at hsum

/-- Range witness for dilated tiles: if `u x = 0`, then for every `1 ≤ r` coprime to `F.card`,
there exists a nonzero `f ∈ F` with `u (x - (r : ℤ) • f) = 1`. -/
theorem exists_dilated_in_range {G : Type*} [AddCommGroup G] (F : Finset G)
    {u : G → ℝ} (hu : IsBooleanConfig u) (hconv : ∀ x, finConv F u x = 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hrcop : r.Coprime F.card) {x : G} (hx : u x = 0) :
    ∃ f ∈ F, f ≠ 0 ∧ u (x - (r : ℤ) • f) = 1 := by
  obtain ⟨f, hf, huf⟩ := exists_dilated_mem_of_finConv F hu hconv hr1 hrcop x
  refine ⟨f, hf, ?_, huf⟩
  rintro rfl
  simp [hx] at huf

/-- Factorial-congruence form of `exists_dilated_in_range`. -/
theorem exists_dilated_in_range_mod_factorial {G : Type*} [AddCommGroup G] (F : Finset G)
    {u : G → ℝ} (hu : IsBooleanConfig u) (hconv : ∀ x, finConv F u x = 1)
    {K r : ℕ} (hFK : F.card ≤ K) (hr1 : 1 ≤ r) (hr : r ≡ 1 [MOD Nat.factorial K])
    {x : G} (hx : u x = 0) :
    ∃ f ∈ F, f ≠ 0 ∧ u (x - (r : ℤ) • f) = 1 := by
  have hF_pos : 1 ≤ F.card := by
    by_contra h0
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    have h := hconv x
    simp [hF0] at h
  exact exists_dilated_in_range F hu hconv hr1
    (coprime_of_modEq_factorial hF_pos hFK hr) hx

end DilationInvariance

/-! ### Section 3: Bounded-Rank Periodic Decomposition via Ray Averaging -/

section BoundedRankDecomp

/-- A normalized independent family of `k` tiles in `ℤ^d` each of cardinality at least `2`
satisfies `k ≤ d`. -/
theorem IsNormalizedIndependent.le_dim {d k : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (hF : IsNormalizedIndependent F) (hcard : ∀ i, 2 ≤ (F i).card) :
    k ≤ d := by
  have hv_ex : ∀ i : Fin k, ∃ v ∈ F i, v ≠ 0 := fun i ↦ by
    have h1 : 1 < (F i).card := lt_of_lt_of_le (by norm_num) (hcard i)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    by_cases ha0 : a = 0
    · exact ⟨b, hb, fun hb0 ↦ hab (ha0.trans hb0.symm)⟩
    · exact ⟨a, ha, ha0⟩
  choose v hv using hv_ex
  have hli : LinearIndependent ℤ v := hF.linearIndependent_int hv
  simpa using hli.fintype_card_le_finrank

private noncomputable def banachLimitFn :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  Classical.choose SequenceSpace.exists_isBanachLimit

private lemma banachLimitFn_spec : SequenceSpace.IsBanachLimit banachLimitFn :=
  Classical.choose_spec SequenceSpace.exists_isBanachLimit

private noncomputable def toLpSeq (a : ℕ → ℝ) (B : ℝ) (hB : ∀ m : ℕ, |a m| ≤ B) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨a, memℓp_infty ⟨B, by rintro _ ⟨m, rfl⟩; simpa [Real.norm_eq_abs] using hB m⟩⟩

private noncomputable def rayAvg {G : Type*} [AddCommGroup G] (v : G) (u : G → ℝ) (x : G) : ℝ :=
  @dite _ (∃ B : ℝ, ∀ m : ℕ, |u (x - (m : ℤ) • v)| ≤ B) (Classical.propDecidable _)
    (fun hf ↦ banachLimitFn (toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) hf.choose hf.choose_spec))
    (fun _ ↦ 0)

private lemma rayAvg_eq {G : Type*} [AddCommGroup G] (v : G) {u : G → ℝ} {x : G} {B : ℝ}
    (hB : ∀ m : ℕ, |u (x - (m : ℤ) • v)| ≤ B) :
    rayAvg v u x = banachLimitFn (toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) B hB) := by
  dsimp only [rayAvg]
  rw [dite_eq_left_of_eq_true (eq_true ⟨B, hB⟩)]
  congr 1

private lemma rayAvg_abs_le {G : Type*} [AddCommGroup G] (v : G) {u : G → ℝ} {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) (x : G) :
    |rayAvg v u x| ≤ B := by
  rw [rayAvg_eq v (fun m ↦ hB (x - (m : ℤ) • v))]
  have hnorm : ‖toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) B (fun m ↦ hB _)‖ ≤ B :=
    lp.norm_le_of_forall_le ((abs_nonneg (u x)).trans (hB x)) fun m ↦ by
      simpa [toLpSeq, Real.norm_eq_abs] using hB (x - (m : ℤ) • v)
  calc |banachLimitFn (toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) B _)|
      = ‖banachLimitFn (toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) B _)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖banachLimitFn‖ * ‖toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) B _‖ :=
        banachLimitFn.le_opNorm _
    _ = ‖toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) B _‖ := by
        rw [banachLimitFn_spec.norm_eq_one, one_mul]
    _ ≤ B := hnorm

private lemma rayAvg_const {G : Type*} [AddCommGroup G] (v : G) (c : ℝ) :
    rayAvg v (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [rayAvg_eq v (B := |c|) (fun _ ↦ le_rfl)]
  have h1 : toLpSeq (fun _ : ℕ ↦ c) |c| (fun _ ↦ le_rfl) = c • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by
    ext m; simp [toLpSeq]
  rw [h1, map_smul, banachLimitFn_spec.map_one, smul_eq_mul, mul_one]

private lemma rayAvg_sub {G : Type*} [AddCommGroup G] (v : G) {u₁ u₂ : G → ℝ} {B₁ B₂ : ℝ}
    (h₁ : ∀ x, |u₁ x| ≤ B₁) (h₂ : ∀ x, |u₂ x| ≤ B₂) :
    rayAvg v (u₁ - u₂) = rayAvg v u₁ - rayAvg v u₂ := by
  ext x
  have h₁₂ : ∀ m : ℕ, |(u₁ - u₂) (x - (m : ℤ) • v)| ≤ B₁ + B₂ := fun m ↦
    (abs_sub _ _).trans (add_le_add (h₁ _) (h₂ _))
  simp only [Pi.sub_apply]
  rw [rayAvg_eq v h₁₂, rayAvg_eq v (fun m ↦ h₁ _), rayAvg_eq v (fun m ↦ h₂ _)]
  have hseq : toLpSeq (fun m ↦ (u₁ - u₂) (x - (m : ℤ) • v)) (B₁ + B₂) h₁₂ =
      toLpSeq (fun m ↦ u₁ (x - (m : ℤ) • v)) B₁ (fun m ↦ h₁ _) -
        toLpSeq (fun m ↦ u₂ (x - (m : ℤ) • v)) B₂ (fun m ↦ h₂ _) := by
    ext m; rfl
  rw [hseq, map_sub]

private lemma rayAvg_sum {G ι : Type*} [AddCommGroup G] (v : G) (s : Finset ι)
    (u : ι → G → ℝ) {B : ℝ} (hB : ∀ i ∈ s, ∀ x, |u i x| ≤ B) :
    rayAvg v (∑ i ∈ s, u i) = ∑ i ∈ s, rayAvg v (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    change rayAvg v (fun _ ↦ (0 : ℝ)) x = 0
    simp [rayAvg_const]
  | @insert a s ha ih =>
    have hBs : ∀ i ∈ s, ∀ x, |u i x| ≤ B := fun i hi x ↦ hB i (Finset.mem_insert_of_mem hi) x
    have hBa : ∀ x, |u a x| ≤ B := hB a (Finset.mem_insert_self a s)
    have hBsum : ∀ x, |(∑ i ∈ s, u i) x| ≤ (s.card : ℝ) * B := fun x ↦ by
      simp only [Finset.sum_apply]
      calc |∑ i ∈ s, u i x| ≤ ∑ i ∈ s, |u i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ s, B := Finset.sum_le_sum fun i hi ↦ hBs i hi x
        _ = (s.card : ℝ) * B := by simp [nsmul_eq_mul]
    ext x
    rw [Finset.sum_insert ha]
    have h₁₂ : ∀ m : ℕ, |(u a + ∑ i ∈ s, u i) (x - (m : ℤ) • v)| ≤ B + (s.card : ℝ) * B :=
      fun m ↦ (abs_add_le _ _).trans (add_le_add (hBa _) (hBsum _))
    rw [rayAvg_eq v h₁₂, Finset.sum_apply, Finset.sum_insert ha]
    have hsum_ih : ∑ i ∈ s, rayAvg v (u i) x = rayAvg v (∑ i ∈ s, u i) x := by
      simpa [Finset.sum_apply] using congrFun (ih hBs).symm x
    rw [hsum_ih]
    rw [rayAvg_eq v (fun m ↦ hBa _), rayAvg_eq v (fun m ↦ hBsum _)]
    have hseq : toLpSeq (fun m ↦ (u a + ∑ i ∈ s, u i) (x - (m : ℤ) • v))
        (B + (s.card : ℝ) * B) h₁₂ =
        toLpSeq (fun m ↦ u a (x - (m : ℤ) • v)) B (fun m ↦ hBa _) +
          toLpSeq (fun m ↦ (∑ i ∈ s, u i) (x - (m : ℤ) • v)) ((s.card : ℝ) * B)
            (fun m ↦ hBsum _) := by
      ext m; rfl
    rw [hseq, map_add]

private lemma rayAvg_translate {G : Type*} [AddCommGroup G] (v : G) (u : G → ℝ) (z x : G) :
    rayAvg v (fun y ↦ u (y + z)) x = rayAvg v u (x + z) := by
  have heq : ∀ m : ℕ, x - (m : ℤ) • v + z = x + z - (m : ℤ) • v := fun m ↦
    (add_sub_right_comm x z ((m : ℤ) • v)).symm
  by_cases h1 : ∃ B : ℝ, ∀ m : ℕ, |u (x - (m : ℤ) • v + z)| ≤ B
  · obtain ⟨B, hB⟩ := h1
    have hB' : ∀ m : ℕ, |u (x + z - (m : ℤ) • v)| ≤ B := fun m ↦ by
      rw [← heq m]; exact hB m
    rw [rayAvg_eq v hB, rayAvg_eq v hB']
    congr 1
    ext m
    dsimp [toLpSeq]
    rw [heq m]
  · have h2 : ¬ ∃ B : ℝ, ∀ m : ℕ, |u (x + z - (m : ℤ) • v)| ≤ B := by
      rintro ⟨B, hB⟩
      refine h1 ⟨B, fun m ↦ ?_⟩
      rw [heq m]
      exact hB m
    dsimp only [rayAvg]
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

private lemma rayAvg_shift {G : Type*} [AddCommGroup G] (v : G) {u : G → ℝ} {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) (x : G) :
    rayAvg v u (x - v) = rayAvg v u x := by
  rw [rayAvg_eq v (fun m ↦ hB _), rayAvg_eq v (fun m ↦ hB _)]
  have hseq : toLpSeq (fun m ↦ u ((x - v) - (m : ℤ) • v)) B (fun m ↦ hB _) =
      SequenceSpace.lpShiftCLM (toLpSeq (fun m ↦ u (x - (m : ℤ) • v)) B (fun m ↦ hB _)) := by
    ext m
    simp only [toLpSeq, SequenceSpace.lpShiftCLM_apply]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_sub, add_comm v]
  rw [hseq, banachLimitFn_spec.map_shift]

private lemma hasPeriodSubgroup_rayAvg_zmultiples {G : Type*} [AddCommGroup G] (v : G)
    {u : G → ℝ} {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    HasPeriodSubgroup (rayAvg v u) (AddSubgroup.zmultiples v) := by
  have hadd : ∀ y : G, rayAvg v u (y + v) = rayAvg v u y := fun y ↦ by
    have := rayAvg_shift v hB (y + v)
    simpa [add_sub_cancel_right] using this.symm
  have hper : ∀ (c : ℤ) (x : G), rayAvg v u (x + c • v) = rayAvg v u x := fun c ↦ by
    induction c using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have hstep : x + ((n : ℤ) + 1) • v = (x + (n : ℤ) • v) + v := by
        rw [add_smul, one_smul, add_assoc]
      rw [hstep, hadd, ih]
    | pred n ih =>
      intro x
      have hstep : x + (-(n : ℤ) - 1) • v = (x + (-(n : ℤ)) • v) - v := by
        rw [sub_eq_add_neg, add_smul, neg_one_smul, ← sub_eq_add_neg, add_sub_assoc]
      rw [hstep, rayAvg_shift v hB, ih]
  intro x h hh
  obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  exact hper c x

private lemma hasPeriodSubgroup_rayAvg_sup {G : Type*} [AddCommGroup G] (v : G)
    {u : G → ℝ} {B : ℝ} (hB : ∀ x, |u x| ≤ B) {L : AddSubgroup G}
    (hu : HasPeriodSubgroup u L) :
    HasPeriodSubgroup (rayAvg v u) (AddSubgroup.zmultiples v ⊔ L) := by
  refine (hasPeriodSubgroup_rayAvg_zmultiples v hB).sup fun x h hh ↦ ?_
  rw [← rayAvg_translate]
  have hEq : (fun y ↦ u (y + h)) = u := funext fun y ↦ hu y h hh
  rw [hEq]

private noncomputable def iterRayAvg {G : Type*} [AddCommGroup G] (M : ℤ) :
    ∀ {j : ℕ}, (Fin j → G) → (G → ℝ) → (G → ℝ)
  | 0, _, w => w
  | j + 1, v, w => iterRayAvg M (Fin.init v) (rayAvg (M • v (Fin.last j)) w)

private lemma iterRayAvg_snoc {G : Type*} [AddCommGroup G] (M : ℤ) {j : ℕ}
    (v : Fin j → G) (f : G) (w : G → ℝ) :
    iterRayAvg M (Fin.snoc v f) w = iterRayAvg M v (rayAvg (M • f) w) := by
  simp only [iterRayAvg, Fin.init_snoc, Fin.snoc_last]

private lemma iterRayAvg_abs_le {G : Type*} [AddCommGroup G] (M : ℤ) :
    ∀ {j : ℕ} (v : Fin j → G) {w : G → ℝ} {B : ℝ} (_hB : ∀ x, |w x| ≤ B) (x : G),
      |iterRayAvg M v w x| ≤ B
  | 0, _, _, _, hB, x => hB x
  | _ + 1, v, _w, _B, hB, x =>
    iterRayAvg_abs_le M (Fin.init v) (rayAvg_abs_le (M • v (Fin.last _)) hB) x

private lemma iterRayAvg_const {G : Type*} [AddCommGroup G] (M : ℤ) :
    ∀ {j : ℕ} (v : Fin j → G) (c : ℝ), iterRayAvg M v (fun _ ↦ c) = fun _ ↦ c
  | 0, _, _ => rfl
  | _ + 1, v, c => by
    simp only [iterRayAvg, rayAvg_const]
    exact iterRayAvg_const M (Fin.init v) c

private lemma iterRayAvg_sub {G : Type*} [AddCommGroup G] (M : ℤ) :
    ∀ {j : ℕ} (v : Fin j → G) {w₁ w₂ : G → ℝ} {B₁ B₂ : ℝ}
      (_h₁ : ∀ x, |w₁ x| ≤ B₁) (_h₂ : ∀ x, |w₂ x| ≤ B₂),
      iterRayAvg M v (w₁ - w₂) = iterRayAvg M v w₁ - iterRayAvg M v w₂
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, v, _, _, _, _, h₁, h₂ => by
    simp only [iterRayAvg]
    rw [rayAvg_sub _ h₁ h₂]
    exact iterRayAvg_sub M (Fin.init v) (rayAvg_abs_le _ h₁) (rayAvg_abs_le _ h₂)

private lemma iterRayAvg_sum {G ι : Type*} [AddCommGroup G] (M : ℤ) :
    ∀ {j : ℕ} (v : Fin j → G) (s : Finset ι) (w : ι → G → ℝ) {B : ℝ}
      (_hB : ∀ i ∈ s, ∀ x, |w i x| ≤ B),
      iterRayAvg M v (∑ i ∈ s, w i) = ∑ i ∈ s, iterRayAvg M v (w i)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, v, s, w, _, hB => by
    simp only [iterRayAvg]
    rw [rayAvg_sum _ s w hB]
    exact iterRayAvg_sum M (Fin.init v) s _ fun i hi x ↦ rayAvg_abs_le _ (hB i hi) x

private lemma iterRayAvg_translate {G : Type*} [AddCommGroup G] (M : ℤ) :
    ∀ {j : ℕ} (v : Fin j → G) (w : G → ℝ) (z x : G),
      iterRayAvg M v (fun y ↦ w (y + z)) x = iterRayAvg M v w (x + z)
  | 0, _, _, _, _ => rfl
  | _ + 1, v, w, z, x => by
    simp only [iterRayAvg]
    have hEq : rayAvg (M • v (Fin.last _)) (fun y ↦ w (y + z)) =
        fun y ↦ rayAvg (M • v (Fin.last _)) w (y + z) := by
      ext y; exact rayAvg_translate _ w z y
    rw [hEq]
    exact iterRayAvg_translate M (Fin.init v) _ z x

private lemma hasPeriodSubgroup_iterRayAvg_preserve {G : Type*} [AddCommGroup G] (M : ℤ)
    {L : AddSubgroup G} :
    ∀ {m : ℕ} (u₀ : Fin m → G) {u' : G → ℝ} {B' : ℝ} (_hB' : ∀ x, |u' x| ≤ B'),
      HasPeriodSubgroup u' L → HasPeriodSubgroup (iterRayAvg M u₀ u') L
  | 0, _, _, _, _, hu' => hu'
  | _ + 1, u₀, _, _, hB', hu' =>
    hasPeriodSubgroup_iterRayAvg_preserve M (Fin.init u₀) (rayAvg_abs_le _ hB')
      ((hasPeriodSubgroup_rayAvg_sup _ hB' hu').mono le_sup_right)

private lemma hasPeriodSubgroup_iterRayAvg {G : Type*} [AddCommGroup G] (M : ℤ) :
    ∀ {j : ℕ} (v : Fin j → G) {w : G → ℝ} {B : ℝ} (_hB : ∀ x, |w x| ≤ B),
      HasPeriodSubgroup (iterRayAvg M v w) (⨆ i : Fin j, AddSubgroup.zmultiples (M • v i))
  | 0, _, _, _, _ => fun x h hh ↦ by
    simp only [iSup_of_empty, AddSubgroup.mem_bot] at hh
    rw [hh, add_zero]
  | j + 1, v, w, _B, hB => by
    have htail : HasPeriodSubgroup (rayAvg (M • v (Fin.last j)) w)
        (AddSubgroup.zmultiples (M • v (Fin.last j))) :=
      hasPeriodSubgroup_rayAvg_zmultiples _ hB
    have ih := hasPeriodSubgroup_iterRayAvg M (Fin.init v) (rayAvg_abs_le (M • v (Fin.last j)) hB)
    have hlast : HasPeriodSubgroup (iterRayAvg M v w)
        (AddSubgroup.zmultiples (M • v (Fin.last j))) :=
      hasPeriodSubgroup_iterRayAvg_preserve M (Fin.init v) (rayAvg_abs_le _ hB) htail
    have hsup : HasPeriodSubgroup (iterRayAvg M v w)
        ((⨆ i : Fin j, AddSubgroup.zmultiples (M • Fin.init v i)) ⊔
          AddSubgroup.zmultiples (M • v (Fin.last j))) := ih.sup hlast
    have hiSup : (⨆ i : Fin (j + 1), AddSubgroup.zmultiples (M • v i)) =
        (⨆ i : Fin j, AddSubgroup.zmultiples (M • Fin.init v i)) ⊔
          AddSubgroup.zmultiples (M • v (Fin.last j)) := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun i ↦ Fin.lastCases le_sup_right (fun k ↦ ?_) i
        exact (le_iSup (fun k : Fin j ↦ AddSubgroup.zmultiples (M • Fin.init v k)) k).trans
          le_sup_left
      · refine sup_le (iSup_le fun k ↦ ?_)
          (le_iSup (fun i : Fin (j + 1) ↦ AddSubgroup.zmultiples (M • v i)) (Fin.last j))
        exact le_iSup (fun i : Fin (j + 1) ↦ AddSubgroup.zmultiples (M • v i)) k.castSucc
    rwa [hiSup]

private noncomputable def nonZeroTupleFinset {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ))
    (j : ℕ) (hj : j ≤ k) : Finset (Fin j → (Fin d → ℤ)) :=
  Fintype.piFinset fun i : Fin j ↦ (F (Fin.castLE hj i)).erase 0

private lemma bounded_rank_induction_step {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ))
    (h0F : ∀ i, (0 : Fin d → ℤ) ∈ F i) {u : (Fin d → ℤ) → ℝ} (hu : IsBooleanConfig u)
    (hconv : ∀ i x, finConv (F i) u x = 1) (K : ℕ) (hFK : ∀ i, (F i).card ≤ K) :
    ∀ (j : ℕ) (hj : j ≤ k),
      ∃ c : ℤ, ∀ x : Fin d → ℤ,
        u x = (c : ℝ) + (-1 : ℝ) ^ j *
          ∑ v ∈ nonZeroTupleFinset F j hj,
            iterRayAvg (Nat.factorial K : ℤ) v u (x - ∑ i : Fin j, v i)
  | 0, hj => by
    refine ⟨0, fun x ↦ ?_⟩
    have hT0 : nonZeroTupleFinset F 0 hj = {default} := by
      ext v
      simp only [nonZeroTupleFinset, Finset.mem_singleton]
      refine ⟨fun _ ↦ Subsingleton.elim v default, fun hv ↦ ?_⟩
      subst hv
      rw [Fintype.mem_piFinset]
      intro i
      exact Fin.elim0 i
    rw [hT0]
    simp only [Finset.sum_singleton, pow_zero, one_mul, Int.cast_zero, zero_add]
    have h0 : (∑ i : Fin 0, (default : Fin 0 → Fin d → ℤ) i) = 0 := by simp
    rw [h0, sub_zero]
    rfl
  | j + 1, hj1 => by
    classical
    have hj : j ≤ k := Nat.le_of_succ_le hj1
    obtain ⟨c, hcj⟩ := bounded_rank_induction_step F h0F hu hconv K hFK j hj
    let M : ℤ := (Nat.factorial K : ℤ)
    let i_new : Fin k := ⟨j, hj1⟩
    let E : Finset (Fin d → ℤ) := (F i_new).erase 0
    have hstep_u : ∀ y : Fin d → ℤ,
        u y = 1 - ∑ f ∈ E, rayAvg (M • f) u (y - f) := by
      intro y
      have hdil : ∀ m : ℕ, u y + ∑ f ∈ E, u (y - f - (m : ℤ) • (M • f)) = 1 := fun m ↦ by
        let r : ℕ := 1 + m * Nat.factorial K
        have hr1 : 1 ≤ r := by omega
        have hr_mod : r ≡ 1 [MOD Nat.factorial K] := by
          rw [Nat.ModEq]
          simp [r, Nat.add_mod]
        have hsum := dilation_invariance_of_finConv_sum (F i_new) hu (hconv i_new)
          hr1 (coprime_of_modEq_factorial (Finset.one_le_card.mpr ⟨0, h0F i_new⟩)
            (hFK i_new) hr_mod) y
        rw [← Finset.insert_erase (h0F i_new), Finset.sum_insert (Finset.notMem_erase 0 _)] at hsum
        simp only [smul_zero, sub_zero] at hsum
        have hcongr : ∑ f ∈ E, u (y - (r : ℤ) • f) =
            ∑ f ∈ E, u (y - f - (m : ℤ) • (M • f)) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have heq : (r : ℤ) • f = f + (m : ℤ) • (M • f) := by
            simp only [r, M, Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_smul, one_smul,
              mul_smul]
          rw [heq, sub_add_eq_sub_sub]
        rwa [hcongr] at hsum
      have hseq_eq : ∀ m : ℕ, u y = 1 - ∑ f ∈ E, u ((y - f) - (m : ℤ) • (M • f)) := fun m ↦
        eq_sub_of_add_eq (hdil m)
      have hB1 : ∀ m : ℕ, |(fun _ : ℕ ↦ u y) m| ≤ 1 := fun _ ↦ hu.abs_le_one y
      have hB2 : ∀ m : ℕ, |1 - ∑ f ∈ E, u ((y - f) - (m : ℤ) • (M • f))| ≤
          1 + (E.card : ℝ) := fun m ↦ by
        have hs : |∑ f ∈ E, u ((y - f) - (m : ℤ) • (M • f))| ≤ (E.card : ℝ) := by
          calc |∑ f ∈ E, u ((y - f) - (m : ℤ) • (M • f))|
              ≤ ∑ f ∈ E, |u ((y - f) - (m : ℤ) • (M • f))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ E, (1 : ℝ) := Finset.sum_le_sum fun f _ ↦ hu.abs_le_one _
            _ = (E.card : ℝ) := by simp
        exact (abs_sub (1 : ℝ) _).trans (by rw [abs_one]; exact add_le_add le_rfl hs)
      have hLp_eq : toLpSeq (fun _ : ℕ ↦ u y) 1 hB1 =
          toLpSeq (fun m ↦ 1 - ∑ f ∈ E, u ((y - f) - (m : ℤ) • (M • f)))
            (1 + (E.card : ℝ)) hB2 := by
        ext m; exact hseq_eq m
      have hBL := congrArg banachLimitFn hLp_eq
      have hLHS : banachLimitFn (toLpSeq (fun _ : ℕ ↦ u y) 1 hB1) = u y := by
        have hc : toLpSeq (fun _ : ℕ ↦ u y) 1 hB1 = u y • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by
          ext m; simp [toLpSeq]
        rw [hc, map_smul, banachLimitFn_spec.map_one, smul_eq_mul, mul_one]
      have hRHS : banachLimitFn (toLpSeq (fun m ↦ 1 - ∑ f ∈ E, u ((y - f) - (m : ℤ) • (M • f)))
            (1 + (E.card : ℝ)) hB2) =
          1 - ∑ f ∈ E, rayAvg (M • f) u (y - f) := by
        let s1 : lp (fun _ : ℕ ↦ ℝ) ∞ := 1
        let sf : (Fin d → ℤ) → lp (fun _ : ℕ ↦ ℝ) ∞ := fun f ↦
          toLpSeq (fun m ↦ u ((y - f) - (m : ℤ) • (M • f))) 1 fun _ ↦ hu.abs_le_one _
        have hdecomp : toLpSeq (fun m ↦ 1 - ∑ f ∈ E, u ((y - f) - (m : ℤ) • (M • f)))
            (1 + (E.card : ℝ)) hB2 = s1 - ∑ f ∈ E, sf f := by
          ext m
          change 1 - ∑ f ∈ E, u (y - f - (m : ℤ) • (M • f)) = (s1 - ∑ f ∈ E, sf f) m
          have hsub_app : (s1 - ∑ f ∈ E, sf f) m = s1 m - (∑ f ∈ E, sf f) m := rfl
          have hsum_app : (∑ f ∈ E, sf f) m = ∑ f ∈ E, (sf f) m := by
            rw [lp.coeFn_sum, Finset.sum_apply]
          rw [hsub_app, hsum_app]
          rfl
        rw [hdecomp, map_sub, map_sum, banachLimitFn_spec.map_one]
        congr 1
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [rayAvg_eq (M • f) (fun m ↦ hu.abs_le_one _)]
      exact hLHS.symm.trans (hBL.trans hRHS)
    let g : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun f z ↦ rayAvg (M • f) u (z - f)
    have hg_bdd : ∀ f ∈ E, ∀ z, |g f z| ≤ 1 := fun f _ z ↦
      rayAvg_abs_le (M • f) hu.abs_le_one (z - f)
    have hsum_bdd : ∀ z, |(∑ f ∈ E, g f) z| ≤ (E.card : ℝ) := fun z ↦ by
      simp only [Finset.sum_apply]
      calc |∑ f ∈ E, g f z| ≤ ∑ f ∈ E, |g f z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ E, (1 : ℝ) := Finset.sum_le_sum fun f hf ↦ hg_bdd f hf z
        _ = (E.card : ℝ) := by simp
    have hu_fun : u = (fun _ ↦ (1 : ℝ)) - ∑ f ∈ E, g f := by
      ext y
      change u y = 1 - (∑ f ∈ E, g f) y
      rw [Finset.sum_apply]
      exact hstep_u y
    have hiter_expand : ∀ (v : Fin j → Fin d → ℤ) (y : Fin d → ℤ),
        iterRayAvg M v u y =
          1 - ∑ f ∈ E, iterRayAvg M (Fin.snoc v f) u (y - f) := fun v y ↦ by
      conv_lhs => rw [hu_fun]
      rw [iterRayAvg_sub M v (fun _ ↦ by norm_num : ∀ z, |(1 : ℝ)| ≤ 1) hsum_bdd]
      simp only [Pi.sub_apply, iterRayAvg_const, iterRayAvg_sum M v E g hg_bdd, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hg_tr : g f = fun z ↦ rayAvg (M • f) u (z + (-f)) := by
        ext z; simp [g, sub_eq_add_neg]
      rw [hg_tr, iterRayAvg_translate M v (rayAvg (M • f) u) (-f) y, ← sub_eq_add_neg,
        iterRayAvg_snoc]
    refine ⟨c + (-1 : ℤ) ^ j * ((nonZeroTupleFinset F j hj).card : ℤ), fun x ↦ ?_⟩
    rw [hcj x]
    have hsum_step :
        ∑ v ∈ nonZeroTupleFinset F j hj,
            iterRayAvg M v u (x - ∑ i : Fin j, v i) =
          ((nonZeroTupleFinset F j hj).card : ℝ) -
            ∑ v ∈ nonZeroTupleFinset F j hj, ∑ f ∈ E,
              iterRayAvg M (Fin.snoc v f) u (x - ∑ i : Fin (j + 1), Fin.snoc v f i) := by
      have hterm : ∀ v ∈ nonZeroTupleFinset F j hj,
          iterRayAvg M v u (x - ∑ i : Fin j, v i) =
            1 - ∑ f ∈ E,
              iterRayAvg M (Fin.snoc v f) u (x - ∑ i : Fin (j + 1), Fin.snoc v f i) := by
        intro v _
        rw [hiter_expand v (x - ∑ i : Fin j, v i)]
        congr 1
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hsum_snoc : ∑ i : Fin (j + 1), Fin.snoc v f i = (∑ i : Fin j, v i) + f := by
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsum_snoc, sub_add_eq_sub_sub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have hreidx :
        (∑ v ∈ nonZeroTupleFinset F j hj, ∑ f ∈ E,
            iterRayAvg M (Fin.snoc v f) u (x - ∑ i : Fin (j + 1), Fin.snoc v f i)) =
          ∑ w ∈ nonZeroTupleFinset F (j + 1) hj1,
            iterRayAvg M w u (x - ∑ i : Fin (j + 1), w i) := by
      rw [← Finset.sum_product']
      have hlast_idx : Fin.castLE hj1 (Fin.last j) = i_new := rfl
      refine Finset.sum_nbij' (fun p ↦ Fin.snoc p.1 p.2) (fun w ↦ (Fin.init w, w (Fin.last j)))
        (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p _ ↦ ?_) (fun w _ ↦ ?_) (fun _ _ ↦ rfl)
      · rcases Finset.mem_product.mp hp with ⟨hv, hf⟩
        simp only [nonZeroTupleFinset, Fintype.mem_piFinset] at hv ⊢
        refine Fin.forall_fin_succ'.mpr ⟨fun i ↦ ?_, ?_⟩
        · simpa [Fin.snoc_castSucc] using hv i
        · rw [hlast_idx]
          simpa [E, Fin.snoc_last] using hf
      · simp only [nonZeroTupleFinset, Fintype.mem_piFinset] at hw
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp only [nonZeroTupleFinset, Fintype.mem_piFinset]
          intro i
          simpa [Fin.init_def] using hw i.castSucc
        · dsimp only [E]
          rw [← hlast_idx]
          exact hw (Fin.last j)
      · ext i
        · simp [Fin.init_snoc]
        · simp [Fin.snoc_last]
      · exact Fin.snoc_init_self w
    rw [hsum_step, hreidx]
    push_cast
    rw [pow_succ]
    ring

/-- **Bounded-rank periodic decomposition** for Boolean functions `u : (Fin d → ℤ) → ℝ`
satisfying `finConv (F i) u = 1` for a normalized independent family
`F : Fin k → Finset (Fin d → ℤ)`: `u` is an integer constant plus a finite sum of bounded
`k`-periodic functions. -/
theorem exists_bounded_rank_decomp_of_finConv {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ))
    (hF : IsNormalizedIndependent F) {u : (Fin d → ℤ) → ℝ} (hu : IsBooleanConfig u)
    (hconv : ∀ i x, finConv (F i) u x = 1) :
    ∃ (c : ℤ) (r : ℕ) (φ : Fin r → (Fin d → ℤ) → ℝ),
      (∀ i, ∃ B : ℝ, ∀ x, |φ i x| ≤ B) ∧
        (∀ i, IsJPeriodic k (φ i)) ∧
        ∀ x, u x = (c : ℝ) + ∑ i, φ i x := by
  classical
  let K : ℕ := Finset.univ.sup fun i : Fin k ↦ (F i).card
  have hFK : ∀ i : Fin k, (F i).card ≤ K := fun i ↦
    Finset.le_sup (f := fun j : Fin k ↦ (F j).card) (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := bounded_rank_induction_step F hF.1 hu hconv K hFK k le_rfl
  let T := nonZeroTupleFinset F k le_rfl
  let r := T.card
  let e : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let M : ℤ := (Nat.factorial K : ℤ)
  let φ : Fin r → (Fin d → ℤ) → ℝ := fun idx x ↦
    (-1 : ℝ) ^ k * iterRayAvg M (e idx).1 u (x - ∑ i : Fin k, (e idx).1 i)
  refine ⟨c, r, φ, fun idx ↦ ⟨1, fun x ↦ ?_⟩, fun idx ↦ ?_, fun x ↦ ?_⟩
  · have hle := iterRayAvg_abs_le M (e idx).1 hu.abs_le_one (x - ∑ i, (e idx).1 i)
    simpa [φ, abs_mul, abs_pow] using hle
  · let v : Fin k → (Fin d → ℤ) := (e idx).1
    have hv : ∀ i, v i ∈ F i ∧ v i ≠ 0 := fun i ↦ by
      have hmem := (Fintype.mem_piFinset.mp (e idx).2) i
      exact ⟨Finset.mem_of_mem_erase hmem, Finset.ne_of_mem_erase hmem⟩
    have hv_li : LinearIndependent ℤ v := hF.linearIndependent_int hv
    have hM_ne : M ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero K)
    let w : Fin k → (Fin d → ℤ) := fun i ↦ M • v i
    have hw_li : LinearIndependent ℤ w := by
      rw [Fintype.linearIndependent_iff] at hv_li ⊢
      intro g hg i
      have hg' : ∑ j : Fin k, (M * g j) • v j = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_comm, mul_smul]
      have h0 := hv_li (fun j ↦ M * g j) hg' i
      exact (mul_eq_zero.mp h0).resolve_left hM_ne
    let L : Submodule ℤ (Fin d → ℤ) := Submodule.span ℤ (Set.range w)
    refine ⟨L, by simpa [L] using finrank_span_eq_card hw_li, ?_⟩
    have hL_eq : L.toAddSubgroup = ⨆ i : Fin k, AddSubgroup.zmultiples (w i) := by
      ext z
      rw [Submodule.mem_toAddSubgroup]
      constructor
      · intro hz
        induction hz using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          exact AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_zmultiples (w i))
        | zero => exact AddSubgroup.zero_mem _
        | add _ _ _ _ ih1 ih2 => exact AddSubgroup.add_mem _ ih1 ih2
        | smul a _ _ ih => exact zsmul_mem ih a
      · intro hz
        have hle : (⨆ i : Fin k, AddSubgroup.zmultiples (w i)) ≤ L.toAddSubgroup :=
          iSup_le fun i z hz' ↦ by
            obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz'
            exact L.smul_mem a (Submodule.subset_span ⟨i, rfl⟩)
        exact hle hz
    have hper_ray : HasPeriodSubgroup (iterRayAvg M v u) L.toAddSubgroup := by
      rw [hL_eq]
      exact hasPeriodSubgroup_iterRayAvg M v hu.abs_le_one
    have hper_shift : HasPeriodSubgroup
        (fun x ↦ iterRayAvg M v u (x - ∑ i : Fin k, v i)) L.toAddSubgroup := by
      simpa [sub_eq_add_neg] using hper_ray.translate (-∑ i : Fin k, v i)
    exact hper_shift.smul ((-1 : ℝ) ^ k)
  · rw [hc x]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_coe_sort T (fun v ↦ iterRayAvg M v u (x - ∑ i, v i))]
    exact Fintype.sum_equiv e.symm
      (fun v : T ↦ iterRayAvg M v.1 u (x - ∑ i, v.1 i))
      (fun idx : Fin r ↦ iterRayAvg M (e idx).1 u (x - ∑ i, (e idx).1 i))
      (fun v ↦ by simp)

/-- **Bounded-rank periodic decomposition for joint co-tiles**: for any normalized independent
tile family `F : Fin k → Finset (Fin d → ℤ)` and joint co-tile `A`, the indicator `1_A`
decomposes as `(c : ℝ) + ∑ i, φ i` where `c : ℤ` and each `φ i` is bounded and `k`-periodic. -/
theorem exists_bounded_rank_decomp_of_isJointCotile {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ))
    (hF : IsNormalizedIndependent F) {A : Set (Fin d → ℤ)} (hA : IsJointCotile F A) :
    ∃ (c : ℤ) (r : ℕ) (φ : Fin r → (Fin d → ℤ) → ℝ),
      (∀ i, ∃ B : ℝ, ∀ x, |φ i x| ≤ B) ∧
        (∀ i, IsJPeriodic k (φ i)) ∧
        ∀ x, Set.indicator A (fun _ ↦ (1 : ℝ)) x = (c : ℝ) + ∑ i, φ i x :=
  exists_bounded_rank_decomp_of_finConv F hF (isBooleanConfig_indicator A)
    ((isJointCotile_iff_finConv_indicator F A).mp hA)

end BoundedRankDecomp

/-! ### Section 4: Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `checkerboardSet` remains a joint co-tile of `checkerboardPair` dilated
by `3` (coprime to `2`). -/
theorem isJointCotile_dilation_checkerboard_three :
    IsJointCotile (fun i ↦ (checkerboardPair i).image ((3 : ℤ) • ·)) checkerboardSet :=
  dilation_invariance_of_isJointCotile isJointCotile_checkerboard (by norm_num) fun i ↦ by
    fin_cases i <;> decide

/-- Positive witness: the checkerboard indicator decomposes via
`exists_bounded_rank_decomp_of_isJointCotile` (with `k = 2`, hence full-rank `2`-periodic
summands). -/
theorem bounded_rank_decomp_checkerboard :
    ∃ (c : ℤ) (r : ℕ) (φ : Fin r → (Fin 2 → ℤ) → ℝ),
      (∀ i, ∃ B : ℝ, ∀ x, |φ i x| ≤ B) ∧
        (∀ i, IsJPeriodic 2 (φ i)) ∧
        ∀ x, Set.indicator checkerboardSet (fun _ ↦ (1 : ℝ)) x = (c : ℝ) + ∑ i, φ i x :=
  exists_bounded_rank_decomp_of_isJointCotile checkerboardPair
    isNormalizedIndependent_checkerboardPair isJointCotile_checkerboard

/-- Sharpness witness: dilation invariance fails when `r` shares a prime factor with `F.card`
(`r = 2`, `F = {0, e₀}` of cardinality `2`, `A = checkerboardSet`): `finConv (2 • F) 1_A 0 = 2`. -/
theorem not_dilation_invariance_even :
    let F : Finset (Fin 2 → ℤ) := {0, Pi.single (0 : Fin 2) (1 : ℤ)}
    AddSubgroup.IsComplement (F : Set (Fin 2 → ℤ)) checkerboardSet ∧
      finConv (F.image ((2 : ℤ) • ·)) (Set.indicator checkerboardSet (fun _ ↦ (1 : ℝ))) 0 = 2 := by
  intro F
  refine ⟨isJointCotile_checkerboard 0, ?_⟩
  have hneq : (0 : Fin 2 → ℤ) ≠ (2 : ℤ) • (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have him : F.image ((2 : ℤ) • ·) = {0, (2 : ℤ) • Pi.single (0 : Fin 2) (1 : ℤ)} := by
    ext x
    simp [F]
  rw [him, finConv_apply, Finset.sum_pair hneq]
  have h0_mem : (0 - (0 : Fin 2 → ℤ)) ∈ checkerboardSet := by
    rw [sub_zero, mem_checkerboardSet_iff]
    simp
  have h2_mem : (0 - (2 : ℤ) • (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ)) ∈
      checkerboardSet := by
    rw [mem_checkerboardSet_iff]
    simp
  classical
  rw [Set.indicator_of_mem h0_mem, Set.indicator_of_mem h2_mem]
  norm_num

end Witnesses

end

end JointTiling
