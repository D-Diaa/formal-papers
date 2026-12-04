module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MeasureLifting

import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Card

/-!
# Single Periodic Orbit Coding and Frobenius Primitive Reduction

This module provides two combinatorial reductions into `PaperLib.Dynamics.GeometricBowenCoding`:

1. **Single periodic orbit coding** (`Dynamics.singlePeriodicOrbit_geometricBowenCoding`): if a
   continuous flow `g` restricted to `Λ` is a single periodic orbit of minimal period `T₀ > 0`
   with local Lipschitz constant `Lf`, then `(FullRel (Fin 1), fun _ ↦ T₀, (w, s) ↦ g s x₀)` is a
   `GeometricBowenCoding` of `g` on `Λ`.
2. **Frobenius cyclic-class primitive reduction**
   (`Dynamics.exists_primitive_geometricBowenCoding_of_irreducible`): given an irreducible geometric
   Bowen coding `(T₀, roof₀, proj₀)` (`Dynamics.IrreducibleBowenCoding`) of a continuous flow `g`
   on `Λ`, factoring by the cyclic period `d ≥ 1` via length-`d` admissible block words starting in
   the zero Frobenius class yields a *primitive* `GeometricBowenCoding` with the same image `Λ`
   and the exact same fiber multiplicity bound `K₀`.

## Main declarations
- `Dynamics.IrreducibleBowenCoding`
- `Dynamics.singlePeriodicOrbit_geometricBowenCoding`
- `Dynamics.exists_primitive_geometricBowenCoding_of_irreducible`
-/

open Function MeasureTheory PaperLib.Dynamics Set
open scoped BigOperators

namespace Dynamics

/-! ### Irreducible Geometric Bowen Coding Structure and Hölder Helper -/

section IrreducibleStructure

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [MetricSpace M]

/-- Geometric Bowen coding data whose symbolic transition matrix is assumed irreducible rather
than primitive. -/
public structure IrreducibleBowenCoding (g : ℝ → M → M) (Λ : Set M) (T : ι → ι → Prop)
    (roof : TwoSidedMarkovSpace T → ℝ) (τMin τMax ρ₀ Cπ Lf : ℝ) (K : ℕ)
    (proj : TwoSidedMarkovSpace T × ℝ → M) : Prop where
  isIrreducible : (Matrix.transitionMatrix ℝ T).IsIrreducible
  nonempty : Nonempty (TwoSidedMarkovSpace T)
  τMin_pos : 0 < τMin
  τMin_le_τMax : τMin ≤ τMax
  roof_bounds : ∀ w, τMin ≤ roof w ∧ roof w ≤ τMax
  ρ₀_pos : 0 < ρ₀
  ρ₀_lt_one : ρ₀ < 1
  isTwoSidedHolder_roof : IsTwoSidedHolder ρ₀ roof
  continuous_proj : Continuous proj
  image_specialPhaseSpace : proj '' specialPhaseSpace roof = Λ
  K_pos : 0 < K
  fiber_encard_le : ∀ y ∈ Λ, Set.encard {p : TwoSidedMarkovSpace T × ℝ |
    p ∈ specialPhaseSpace roof ∧ proj p = y} ≤ K
  semiconj_specialSemiflow : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ specialPhaseSpace roof,
    proj (specialSemiflow (twoSidedMarkovShift T) roof t p) = g t (proj p)
  proj_eq_flow : ∀ w : TwoSidedMarkovSpace T, ∀ s ∈ Set.Icc (0 : ℝ) τMax,
    proj (w, s) = g s (proj (w, 0))
  Cπ_pos : 0 < Cπ
  dist_proj_zero_le : ∀ n : ℕ, ∀ w₁ w₂ : TwoSidedMarkovSpace T, TwoSidedAgreesUpTo n w₁ w₂ →
    dist (proj (w₁, 0)) (proj (w₂, 0)) ≤ Cπ * ρ₀ ^ n
  Lf_pos : 0 < Lf
  dist_flow_le : ∀ s ∈ Set.Icc (0 : ℝ) τMax, ∀ x ∈ Λ, ∀ y ∈ Λ,
    dist (g s x) (g s y) ≤ Lf * dist x y

end IrreducibleStructure

end Dynamics

section

open Dynamics

namespace PaperLib.Dynamics

/-- Every `GeometricBowenCoding` is in particular an `IrreducibleBowenCoding`. -/
public lemma GeometricBowenCoding.toIrreducibleBowenCoding
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [MetricSpace M]
    {g : ℝ → M → M} {Λ : Set M} {T : ι → ι → Prop}
    {roof : TwoSidedMarkovSpace T → ℝ} {τMin τMax ρ₀ Cπ Lf : ℝ} {K : ℕ}
    {proj : TwoSidedMarkovSpace T × ℝ → M}
    (h : GeometricBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj) :
    IrreducibleBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj :=
  ⟨h.isPrimitive.isIrreducible, h.nonempty, h.τMin_pos, h.τMin_le_τMax, h.roof_bounds, h.ρ₀_pos,
    h.ρ₀_lt_one, h.isTwoSidedHolder_roof, h.continuous_proj, h.image_specialPhaseSpace, h.K_pos,
    h.fiber_encard_le, h.semiconj_specialSemiflow, h.proj_eq_flow, h.Cπ_pos, h.dist_proj_zero_le,
    h.Lf_pos, h.dist_flow_le⟩

end PaperLib.Dynamics

end

namespace Dynamics

/-- Construct `IsTwoSidedHolder ρ f` from uniform sup and cylinder-variation bounds. -/
public lemma isTwoSidedHolder_of_bound {A : Type*} {T : A → A → Prop} {ρ : ℝ}
    {f : TwoSidedMarkovSpace T → ℝ} (hρ : 0 < ρ) {M C : ℝ}
    (hM : ∀ w, |f w| ≤ M) (hC : 0 ≤ C)
    (hvar : ∀ n : ℕ, ∀ w₁ w₂ : TwoSidedMarkovSpace T, TwoSidedAgreesUpTo n w₁ w₂ →
      |f w₁ - f w₂| ≤ C * ρ ^ n) :
    IsTwoSidedHolder ρ f := by
  refine ⟨hρ, ⟨M, by rintro _ ⟨w, rfl⟩; exact hM w⟩, ⟨C, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  rw [div_le_iff₀ (pow_pos hρ n)]
  refine Real.sSup_le ?_ (mul_nonneg hC (pow_nonneg hρ.le n))
  rintro _ ⟨w₁, w₂, hagree, rfl⟩
  exact hvar n w₁ w₂ hagree

/-- Constant-time projection `(w, s) ↦ g s x₀` for a single periodic orbit witness. -/
@[expose] public def singleOrbitProj {M : Type*} (g : ℝ → M → M) (x₀ : M)
    (p : TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ) : M :=
  g p.2 x₀

/-- Evaluation of `singleOrbitProj`. -/
@[simp] public lemma singleOrbitProj_apply {M : Type*} (g : ℝ → M → M) (x₀ : M)
    (p : TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ) :
    singleOrbitProj g x₀ p = g p.2 x₀ := rfl

/-! ### Single Periodic Orbit Geometric Bowen Coding -/

section SinglePeriodicOrbit

private lemma flow_mul_period {M : Type*} {g : ℝ → M → M}
    (hg_zero : ∀ x, g 0 x = x) (hg_add : ∀ s t x, g (s + t) x = g s (g t x))
    {x₀ : M} {T₀ : ℝ} (hper : g T₀ x₀ = x₀) (m : ℕ) :
    g ((m : ℝ) * T₀) x₀ = x₀ := by
  induction m with
  | zero => simpa using hg_zero x₀
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hg_add, hper, ih]

private lemma flow_sub_mul_period {M : Type*} {g : ℝ → M → M}
    (hg_zero : ∀ x, g 0 x = x) (hg_add : ∀ s t x, g (s + t) x = g s (g t x))
    {x₀ : M} {T₀ : ℝ} (hper : g T₀ x₀ = x₀) (s : ℝ) (m : ℕ) :
    g (s - (m : ℝ) * T₀) x₀ = g s x₀ := by
  have h := flow_mul_period hg_zero hg_add hper m
  have h1 : g ((s - (m : ℝ) * T₀) + (m : ℝ) * T₀) x₀ = g s x₀ := by
    rw [sub_add_cancel]
  rw [hg_add, h] at h1
  exact h1

/-- **Single Periodic Orbit Coding**: a continuous flow `g` restricted to a single periodic orbit
`Λ = {g s x₀ | s ∈ [0, T₀]}` of minimal period `T₀ > 0` admits a `1`-symbol constant-roof
`GeometricBowenCoding` with multiplicity `K = 1`. -/
public theorem singlePeriodicOrbit_geometricBowenCoding
    {M : Type*} [MetricSpace M]
    {g : ℝ → M → M} {Λ : Set M}
    (hg_joint : Continuous (fun p : ℝ × M ↦ g p.1 p.2))
    (hg_zero : ∀ x, g 0 x = x)
    (hg_add : ∀ s t x, g (s + t) x = g s (g t x))
    {x₀ : M} {T₀ Lf : ℝ} (hT₀_pos : 0 < T₀)
    (hper : g T₀ x₀ = x₀)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) T₀, g t x₀ ≠ x₀)
    (hΛ : Λ = (fun s ↦ g s x₀) '' Set.Icc (0 : ℝ) T₀)
    (hLf_pos : 0 < Lf)
    (hLf : ∀ s ∈ Set.Icc (0 : ℝ) T₀, ∀ x ∈ Λ, ∀ y ∈ Λ, dist (g s x) (g s y) ≤ Lf * dist x y) :
    GeometricBowenCoding g Λ (FullRel (Fin 1)) (fun _ ↦ T₀) T₀ T₀ (1 / 2) 1 Lf 1
      (singleOrbitProj g x₀) := by
  have hsub : ∀ u : TwoSidedMarkovSpace (FullRel (Fin 1)), u = constTwoSidedFull (0 : Fin 1) :=
    fun u ↦ Subtype.ext (funext fun k ↦ Subsingleton.elim (u.1 k) 0)
  refine ⟨isPrimitive_transitionMatrix_fullRel, ⟨constTwoSidedFull 0⟩, hT₀_pos, le_rfl,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, by norm_num, by norm_num, isTwoSidedHolder_const (by norm_num) T₀,
    hg_joint.comp (continuous_snd.prodMk continuous_const), ?_, Nat.one_pos, ?_, ?_, ?_,
    zero_lt_one, fun n w₁ w₂ _ ↦ by simp [singleOrbitProj_apply], hLf_pos, hLf⟩
  · rw [hΛ]
    ext y
    simp only [Set.mem_image, mem_specialPhaseSpace_iff, singleOrbitProj_apply, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, s⟩, ⟨hs0, hsT⟩, rfl⟩
      exact ⟨s, ⟨hs0, hsT.le⟩, rfl⟩
    · rintro ⟨s, ⟨hs0, hsT⟩, rfl⟩
      rcases lt_or_eq_of_le hsT with hlt | rfl
      · exact ⟨(constTwoSidedFull 0, s), ⟨hs0, hlt⟩, rfl⟩
      · exact ⟨(constTwoSidedFull 0, 0), ⟨le_rfl, hT₀_pos⟩, by rw [hg_zero, hper]⟩
  · intro y hy
    rw [hΛ] at hy
    obtain ⟨s₀, ⟨hs₀_lo, hs₀_hi⟩, rfl⟩ := hy
    let s₁ : ℝ := if s₀ < T₀ then s₀ else 0
    have hs₁_lo : 0 ≤ s₁ := by dsimp only [s₁]; split_ifs <;> [exact hs₀_lo; exact le_rfl]
    have hs₁_hi : s₁ < T₀ := by dsimp only [s₁]; split_ifs with h <;> [exact h; exact hT₀_pos]
    have hs₁_eq : g s₁ x₀ = g s₀ x₀ := by
      dsimp only [s₁]; split_ifs with h
      · rfl
      · have hs₀T : s₀ = T₀ := le_antisymm hs₀_hi (le_of_not_gt h)
        rw [hs₀T, hg_zero, hper]
    have hsub_sing : {p : TwoSidedMarkovSpace (FullRel (Fin 1)) × ℝ |
        p ∈ specialPhaseSpace (fun _ ↦ T₀) ∧ singleOrbitProj g x₀ p = g s₀ x₀} ⊆
        {(constTwoSidedFull 0, s₁)} := by
      rintro ⟨w, s⟩ ⟨⟨hs0, hsT⟩, heq⟩
      rw [Set.mem_singleton_iff]
      refine Prod.ext (hsub w) ?_
      rw [singleOrbitProj_apply, ← hs₁_eq] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : g (s₁ - s) x₀ = x₀ := by
          have h1 : g (-s) (g s x₀) = g (-s) (g s₁ x₀) := congrArg (g (-s)) heq
          rw [← hg_add, ← hg_add, neg_add_cancel, hg_zero, neg_add_eq_sub] at h1
          exact h1.symm
        exact hmin (s₁ - s) ⟨sub_pos.mpr hlt, by linarith⟩ hdiff
      · have hdiff : g (s - s₁) x₀ = x₀ := by
          have h1 : g (-s₁) (g s x₀) = g (-s₁) (g s₁ x₀) := congrArg (g (-s₁)) heq
          rw [← hg_add, ← hg_add, neg_add_cancel, hg_zero, neg_add_eq_sub] at h1
          exact h1
        exact hmin (s - s₁) ⟨sub_pos.mpr hgt, by linarith⟩ hdiff
    exact (Set.encard_le_encard hsub_sing).trans (by simp)
  · intro t _ p _
    simp only [singleOrbitProj_apply, specialSemiflow_snd]
    let m := lapCount (twoSidedMarkovShift (FullRel (Fin 1))) (fun _ ↦ T₀) p.1 (p.2 + t)
    rw [birkhoffSum_apply_of_comp_eq (φ := fun _ ↦ T₀) rfl m p.1, nsmul_eq_mul,
      flow_sub_mul_period hg_zero hg_add hper, add_comm p.2 t, hg_add]
  · intro w s _
    simp only [singleOrbitProj_apply, hg_zero]

end SinglePeriodicOrbit

/-! ### Schur's Additive Semigroup Lemma and Frobenius Cyclic Classes -/

section SchurAndFrobenius

private lemma nat_add_mem_of_closed {S : Set ℕ} (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    {a : ℕ} (ha : a ∈ S) : ∀ k : ℕ, 1 ≤ k → k * a ∈ S := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simpa using ha
    · rw [Nat.succ_mul]
      exact hadd _ (ih hkpos) _ ha

/-- Schur's theorem for additive subsemigroups of `ℕ`: any nonempty additive subsemigroup `S ⊆ ℕ`
of positive integers has a positive period `d` dividing every element of `S` such that all
sufficiently large multiples of `d` belong to `S`. -/
private lemma exists_period_and_schur_threshold {S : Set ℕ}
    (hne : S.Nonempty) (hpos : ∀ n ∈ S, 0 < n) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) :
    ∃ d : ℕ, 0 < d ∧ (∀ n ∈ S, d ∣ n) ∧ ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → k * d ∈ S := by
  classical
  obtain ⟨c, hcS⟩ := hne
  have hc_pos : 0 < c := hpos c hcS
  let H : AddSubgroup ℤ :=
    { carrier := {z : ℤ | ∃ p ∈ S, ∃ q ∈ S, z = (p : ℤ) - (q : ℤ)}
      zero_mem' := ⟨c, hcS, c, hcS, (sub_self _).symm⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ + p₂, hadd p₁ hp₁ p₂ hp₂, q₁ + q₂, hadd q₁ hq₁ q₂ hq₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact ⟨q, hq, p, hp, by ring⟩ }
  have hS_mem : ∀ n ∈ S, (n : ℤ) ∈ H := fun n hn ↦
    ⟨n + c, hadd n hn c hcS, c, hcS, by push_cast; ring⟩
  have hex : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ H := ⟨c, hc_pos, hS_mem c hcS⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_mem : (d : ℤ) ∈ H := (Nat.find_spec hex).2
  have hd_dvd : ∀ n ∈ S, d ∣ n := by
    intro n hn
    by_contra hndvd
    have hrem_pos : 0 < n % d := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : n % d < d := Nat.mod_lt n hd_pos
    have hrem_mem : ((n % d : ℕ) : ℤ) ∈ H := by
      have hdiv_eq : ((n % d : ℕ) : ℤ) = (n : ℤ) - ((n / d : ℕ) : ℤ) * (d : ℤ) := by
        have h1 : (n / d) * d + n % d = n := by rw [mul_comm]; exact Nat.div_add_mod n d
        have h2 : ((n / d : ℕ) : ℤ) * (d : ℤ) + ((n % d : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h1
        linarith
      rw [hdiv_eq]
      exact H.sub_mem (hS_mem n hn) (by simpa [zsmul_eq_mul] using H.zsmul_mem hd_mem (n / d : ℕ))
    exact Nat.find_min hex hrem_lt ⟨hrem_pos, hrem_mem⟩
  obtain ⟨p, hpS, q, hqS, hpq⟩ := hd_mem
  have hp_eq : p = q + d := by omega
  obtain ⟨r, hr_eq⟩ := hd_dvd q hqS
  have hr_pos : 0 < r := by
    have hq_pos : 0 < q := hpos q hqS
    by_contra hr0
    have : r = 0 := by omega
    rw [this, mul_zero] at hr_eq
    omega
  refine ⟨d, hd_pos, hd_dvd, r * r, fun k hk ↦ ?_⟩
  let a : ℕ := k / r
  let b : ℕ := k % r
  have hb_lt : b < r := Nat.mod_lt k hr_pos
  have ha_ge : r ≤ a := by
    rw [Nat.le_div_iff_mul_le hr_pos]
    exact hk
  have hab_eq : a * r + b = k := by
    have := Nat.div_add_mod k r
    dsimp only [a, b]
    linarith
  have hk_decomp : k * d = (a - b) * q + b * p := by
    rw [hp_eq, hr_eq]
    have : (a - b) * (d * r) + b * (d * r + d) = (a * r + b) * d := by
      have hle : b ≤ a := hb_lt.le.trans ha_ge
      zify [hle]
      ring
    rw [this, hab_eq]
  rw [hk_decomp]
  have hab_pos : 1 ≤ a - b := by omega
  rcases eq_or_lt_of_le (Nat.zero_le b) with hb0 | hbpos
  · rw [← hb0, zero_mul, add_zero]
    exact nat_add_mem_of_closed hadd hqS (a - 0) (by omega)
  · exact hadd _ (nat_add_mem_of_closed hadd hqS (a - b) hab_pos) _
      (nat_add_mem_of_closed hadd hpS b hbpos)

private def HasWalk {A : Type*} (T : A → A → Prop) (n : ℕ) (a b : A) : Prop :=
  ∃ v : Fin (n + 1) → A, IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last n) = b

private lemma hasWalk_zero {A : Type*} (T : A → A → Prop) (a : A) : HasWalk T 0 a a :=
  ⟨fun _ ↦ a, fun j ↦ Fin.elim0 j, rfl, rfl⟩

private lemma hasWalk_step {A : Type*} {T : A → A → Prop} {a b : A} (hab : T a b) :
    HasWalk T 1 a b :=
  ⟨fun j ↦ if j.1 = 0 then a else b, fun j ↦ by
    have hj : j.1 = 0 := by omega
    simpa [hj] using hab, rfl, rfl⟩

private lemma hasWalk_concat {A : Type*} {T : A → A → Prop} {m n : ℕ} {a b c : A}
    (h1 : HasWalk T m a b) (h2 : HasWalk T n b c) : HasWalk T (m + n) a c := by
  obtain ⟨v, hv, hv0, hvm⟩ := h1
  obtain ⟨w, hw, hw0, hwn⟩ := h2
  refine ⟨fun j ↦ if h : j.1 ≤ m then v ⟨j.1, Nat.lt_succ_of_le h⟩ else w ⟨j.1 - m, by omega⟩,
    fun j ↦ ?_, by simp [hv0], ?_⟩
  · by_cases hlt : j.1 < m
    · have h1' : j.1 ≤ m := hlt.le
      have h2' : j.1 + 1 ≤ m := hlt
      simp only [Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
      exact hv ⟨j.1, hlt⟩
    · by_cases heq : j.1 = m
      · have h1' : j.1 ≤ m := heq.le
        have h2' : ¬ (j.1 + 1 ≤ m) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
        have hv_last : v ⟨j.1, Nat.lt_succ_of_le h1'⟩ = w 0 := by
          have : (⟨j.1, Nat.lt_succ_of_le h1'⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
          rw [this, hvm, hw0]
        rw [hv_last]
        have hw1 : (⟨j.1 + 1 - m, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ :=
          Fin.ext (by dsimp; omega)
        rw [hw1]
        exact hw ⟨0, by omega⟩
      · have h1' : ¬ (j.1 ≤ m) := by omega
        have h2' : ¬ (j.1 + 1 ≤ m) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
        have hsub : (⟨j.1 + 1 - m, by omega⟩ : Fin (n + 1)) =
            (⟨j.1 - m, by omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
        rw [hsub]
        exact hw ⟨j.1 - m, by omega⟩
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.add_zero, Fin.val_last, le_rfl, ↓reduceDIte]
      have hwc : w 0 = c := hwn
      have hvl : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hvl, hvm, ← hw0, hwc]
    · have hgt : ¬ (m + n ≤ m) := by omega
      simp only [Fin.val_last, hgt, ↓reduceDIte]
      have hidx : (⟨m + n - m, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
      rw [hidx, hwn]

private lemma hasWalk_iff_pow_transitionMatrix_pos {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {n : ℕ} {a b : A} :
    HasWalk T n a b ↔ 0 < (Matrix.transitionMatrix ℝ T ^ n) a b := by
  classical
  have hcast : (((Matrix.transitionMatrix ℕ T ^ n) a b : ℕ) : ℝ) =
      (Matrix.transitionMatrix ℝ T ^ n) a b := by
    have hmap : (Nat.castRingHom ℝ).mapMatrix (Matrix.transitionMatrix ℕ T ^ n) =
        Matrix.transitionMatrix ℝ T ^ n := by
      rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
    exact congrFun (congrFun hmap a) b
  rw [← hcast, pow_transitionMatrix_nat_apply_eq_card, Nat.cast_pos]
  constructor
  · rintro ⟨v, hv, hv0, hvn⟩
    have _ : Nonempty {w : Fin (n + 1) → A | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} :=
      ⟨⟨v, hv, hv0, hvn⟩⟩
    exact Nat.card_pos
  · intro hcard
    by_contra hall
    have hemp : IsEmpty {w : Fin (n + 1) → A | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} :=
      ⟨fun ⟨w, hw⟩ ↦ hall ⟨w, hw.1, hw.2.1, hw.2.2⟩⟩
    rw [@Nat.card_of_isEmpty _ hemp] at hcard
    exact lt_irrefl 0 hcard

private lemma hasWalk_of_isIrreducible {A : Type*} [Finite A]
    {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a b : A) :
    ∃ n : ℕ, 0 < n ∧ HasWalk T n a b := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨n, hn, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ T)).mp hirr a b
  exact ⟨n, hn, hasWalk_iff_pow_transitionMatrix_pos.mpr hpos⟩

private lemma exists_word_of_isIrreducible {A : Type*} [Finite A]
    {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a : A) :
    ∀ n : ℕ, ∃ v : Fin (n + 1) → A, IsMarkovWord T v ∧ v 0 = a := by
  intro n
  induction n with
  | zero => exact ⟨fun _ ↦ a, fun j ↦ Fin.elim0 j, rfl⟩
  | succ n ih =>
    obtain ⟨v, hv, hv0⟩ := ih
    obtain ⟨m, hm, w, hw, hw0, _⟩ := hasWalk_of_isIrreducible hirr (v (Fin.last n)) a
    have hstep : T (v (Fin.last n)) (w ⟨1, by omega⟩) := by
      have := hw ⟨0, hm⟩
      simpa [hw0] using this
    obtain ⟨u, hu, hu0, _⟩ := hasWalk_concat ⟨v, hv, hv0, rfl⟩ (hasWalk_step hstep)
    exact ⟨u, hu, hu0⟩

/-- Helper lemma: transport a `d`-step transition matrix under a bijection `e : α ≃ Fin m`. -/
private lemma pow_transitionMatrix_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (T : α → α → Prop) :
    ∀ k : ℕ, ∀ i j : β,
      (Matrix.transitionMatrix ℝ (fun x y : β ↦ T (e.symm x) (e.symm y)) ^ k) i j =
        (Matrix.transitionMatrix ℝ T ^ k) (e.symm i) (e.symm j) := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp [Matrix.one_apply]
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hsum : ∑ x : β,
        (Matrix.transitionMatrix ℝ (fun u v : β ↦ T (e.symm u) (e.symm v)) ^ k) i x *
          Matrix.transitionMatrix ℝ (fun u v : β ↦ T (e.symm u) (e.symm v)) x j =
        ∑ x : β,
        (Matrix.transitionMatrix ℝ T ^ k) (e.symm i) (e.symm x) *
          Matrix.transitionMatrix ℝ T (e.symm x) (e.symm j) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ih i x]
      rfl
    rw [hsum]
    exact e.symm.sum_comp (fun y : α ↦
      (Matrix.transitionMatrix ℝ T ^ k) (e.symm i) y * Matrix.transitionMatrix ℝ T y (e.symm j))

end SchurAndFrobenius

/-! ### Frobenius Primitive Reduction for Irreducible Geometric Bowen Codings -/

section PrimitiveReductionMain

private lemma twoSidedMarkovShift_symm_iterate_coe_apply {A : Type*} [TopologicalSpace A]
    (T : A → A → Prop) (n : ℕ) (v : TwoSidedMarkovSpace T) (k : ℤ) :
    (((twoSidedMarkovShift T).symm)^[n] v).1 k = v.1 (k - (n : ℤ)) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    have hstep : (((twoSidedMarkovShift T).symm v).1) (k - (n : ℤ)) =
        v.1 ((k - (n : ℤ)) - 1) := by
      have h1 := congrFun (congrArg Subtype.val
        ((twoSidedMarkovShift T).apply_symm_apply v)) ((k - (n : ℤ)) - 1)
      rw [twoSidedMarkovShift_coe_apply, sub_add_cancel] at h1
      exact h1
    rw [hstep, Nat.cast_succ]
    exact congrArg v.1 (by ring)

private lemma dist_flow_le_iterate {M : Type*} [MetricSpace M]
    {g : ℝ → M → M} {Λ : Set M} {τMax₀ Lf₀ : ℝ}
    (hg_zero : ∀ x, g 0 x = x) (hg_add : ∀ s t x, g (s + t) x = g s (g t x))
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Λ, g t x ∈ Λ)
    (hτMax₀ : 0 ≤ τMax₀)
    (hLf : ∀ s ∈ Set.Icc (0 : ℝ) τMax₀, ∀ x ∈ Λ, ∀ y ∈ Λ, dist (g s x) (g s y) ≤ Lf₀ * dist x y) :
    ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) * τMax₀), ∀ x ∈ Λ, ∀ y ∈ Λ,
      dist (g s x) (g s y) ≤ (max 1 Lf₀) ^ k * dist x y := by
  intro k
  have hL1 : 1 ≤ max 1 Lf₀ := le_max_left 1 Lf₀
  have hL0 : Lf₀ ≤ max 1 Lf₀ := le_max_right 1 Lf₀
  induction k with
  | zero =>
    intro s ⟨hs0, hs1⟩ x _ y _
    have hs : s = 0 := le_antisymm (by simpa using hs1) hs0
    rw [hs, hg_zero, hg_zero, pow_zero, one_mul]
  | succ k ih =>
    intro s ⟨hs0, hs1⟩ x hx y hy
    by_cases hle : s ≤ (k : ℝ) * τMax₀
    · calc dist (g s x) (g s y)
          ≤ (max 1 Lf₀) ^ k * dist x y := ih s ⟨hs0, hle⟩ x hx y hy
        _ ≤ (max 1 Lf₀) ^ (k + 1) * dist x y := by
            gcongr
            exact Nat.le_succ k
    · have hgt : (k : ℝ) * τMax₀ < s := lt_of_not_ge hle
      set t₁ : ℝ := (k : ℝ) * τMax₀
      set t₂ : ℝ := s - t₁
      have ht₁_nn : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg k) hτMax₀
      have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) τMax₀ := by
        refine ⟨sub_nonneg.mpr hgt.le, ?_⟩
        push_cast at hs1
        linarith
      have hseq : s = t₂ + t₁ := (sub_add_cancel s t₁).symm
      rw [hseq, hg_add, hg_add]
      calc dist (g t₂ (g t₁ x)) (g t₂ (g t₁ y))
          ≤ Lf₀ * dist (g t₁ x) (g t₁ y) :=
            hLf t₂ ht₂_mem _ (hinv t₁ ht₁_nn x hx) _ (hinv t₁ ht₁_nn y hy)
        _ ≤ (max 1 Lf₀) * dist (g t₁ x) (g t₁ y) :=
            mul_le_mul_of_nonneg_right hL0 dist_nonneg
        _ ≤ (max 1 Lf₀) * ((max 1 Lf₀) ^ k * dist x y) :=
            mul_le_mul_of_nonneg_left (ih t₁ ⟨ht₁_nn, le_rfl⟩ x hx y hy)
              (zero_le_one.trans hL1)
        _ = (max 1 Lf₀) ^ (k + 1) * dist x y := by rw [pow_succ']; ring

/-- **Frobenius Cyclic-Class Primitive Reduction**: every irreducible geometric Bowen coding
(`IrreducibleBowenCoding`) of a continuous flow `g` on `Λ` reduces to a *primitive*
`GeometricBowenCoding` on `Λ` with the same fiber bound `K₀`. -/
public theorem exists_primitive_geometricBowenCoding_of_irreducible
    {m₀ : ℕ} {M : Type*} [MetricSpace M]
    {g : ℝ → M → M} {Λ : Set M} {T₀ : Fin m₀ → Fin m₀ → Prop}
    {roof₀ : TwoSidedMarkovSpace T₀ → ℝ} {τMin₀ τMax₀ ρ₀ Cπ₀ Lf₀ : ℝ} {K₀ : ℕ}
    {proj₀ : TwoSidedMarkovSpace T₀ × ℝ → M}
    (h : IrreducibleBowenCoding g Λ T₀ roof₀ τMin₀ τMax₀ ρ₀ Cπ₀ Lf₀ K₀ proj₀)
    (hg_joint : Continuous (fun p : ℝ × M ↦ g p.1 p.2))
    (hg_zero : ∀ x, g 0 x = x)
    (hg_add : ∀ s t x, g (s + t) x = g s (g t x)) :
    ∃ (m : ℕ) (T : Fin m → Fin m → Prop) (roof : TwoSidedMarkovSpace T → ℝ)
      (τMin τMax ρ Cπ Lf : ℝ) (K : ℕ) (proj : TwoSidedMarkovSpace T × ℝ → M),
      GeometricBowenCoding g Λ T roof τMin τMax ρ Cπ Lf K proj := by
  classical
  let σ₀ := twoSidedMarkovShift T₀
  have hlo₀ : ∀ v, τMin₀ ≤ roof₀ v := fun v ↦ (h.roof_bounds v).1
  have hpos₀ : ∀ v, 0 < roof₀ v := fun v ↦ h.τMin_pos.trans_le (hlo₀ v)
  have hnn₀ : ∀ v, 0 ≤ roof₀ v := fun v ↦ (hpos₀ v).le
  have hΛ_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Λ, g t x ∈ Λ := by
    intro t ht x hx
    rw [← h.image_specialPhaseSpace] at hx ⊢
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨specialSemiflow σ₀ roof₀ t p,
      specialSemiflow_mem_specialPhaseSpace σ₀ h.τMin_pos hlo₀ ht hp,
      h.semiconj_specialSemiflow t ht p hp⟩
  -- Pick base symbol `a₀ : Fin m₀` and extract the Frobenius period `d ≥ 1`.
  obtain ⟨v_init⟩ := h.nonempty
  let a₀ : Fin m₀ := v_init.1 0
  let Cyc : Set ℕ := {n : ℕ | 0 < n ∧ HasWalk T₀ n a₀ a₀}
  have hCyc_ne : Cyc.Nonempty := by
    obtain ⟨n, hn, hw⟩ := hasWalk_of_isIrreducible h.isIrreducible a₀ a₀
    exact ⟨n, hn, hw⟩
  have hCyc_add : ∀ a ∈ Cyc, ∀ b ∈ Cyc, a + b ∈ Cyc := fun a ha b hb ↦
    ⟨Nat.add_pos_left ha.1 b, hasWalk_concat ha.2 hb.2⟩
  obtain ⟨d, hd_pos, hd_dvd, K_schur, hSchur⟩ :=
    exists_period_and_schur_threshold hCyc_ne (fun _ hn ↦ hn.1) hCyc_add
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_posZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_pos
  -- Frobenius cyclic class `cls a ∈ {0, ..., d - 1}` for each symbol `a : Fin m₀`.
  let walkFrom : Fin m₀ → ℕ := fun a ↦ (hasWalk_of_isIrreducible h.isIrreducible a₀ a).choose
  have hwalkFrom : ∀ a, HasWalk T₀ (walkFrom a) a₀ a :=
    fun a ↦ (hasWalk_of_isIrreducible h.isIrreducible a₀ a).choose_spec.2
  let walkTo : Fin m₀ → ℕ := fun a ↦ (hasWalk_of_isIrreducible h.isIrreducible a a₀).choose
  have hwalkTo : ∀ a, 0 < walkTo a ∧ HasWalk T₀ (walkTo a) a a₀ :=
    fun a ↦ (hasWalk_of_isIrreducible h.isIrreducible a a₀).choose_spec
  let cls : Fin m₀ → ℕ := fun a ↦ walkFrom a % d
  have hcls_lt : ∀ a, cls a < d := fun a ↦ Nat.mod_lt _ hd_pos
  have hcls_a₀ : cls a₀ = 0 := by
    have hmem : walkFrom a₀ ∈ Cyc :=
      (hasWalk_of_isIrreducible h.isIrreducible a₀ a₀).choose_spec
    exact Nat.mod_eq_zero_of_dvd (hd_dvd _ hmem)
  have hcls_walk : ∀ {n : ℕ} {a b : Fin m₀}, HasWalk T₀ n a b → (cls a + n) % d = cls b := by
    intro n a b hab
    have h1 : walkFrom a + n + walkTo b ∈ Cyc :=
      ⟨by have := (hwalkTo b).1; omega,
        hasWalk_concat (hasWalk_concat (hwalkFrom a) hab) (hwalkTo b).2⟩
    have h2 : walkFrom b + walkTo b ∈ Cyc :=
      ⟨by have := (hwalkTo b).1; omega,
        hasWalk_concat (hwalkFrom b) (hwalkTo b).2⟩
    have hmod1 : walkFrom a + n + walkTo b ≡ 0 [MOD d] :=
      Nat.mod_eq_zero_of_dvd (hd_dvd _ h1)
    have hmod2 : walkFrom b + walkTo b ≡ 0 [MOD d] :=
      Nat.mod_eq_zero_of_dvd (hd_dvd _ h2)
    have hmod_eq : (walkFrom a + n) % d = walkFrom b % d :=
      Nat.ModEq.add_right_cancel' (walkTo b) (hmod1.trans hmod2.symm)
    dsimp only [cls]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hmod_eq
  have hcls_step : ∀ {a b : Fin m₀}, T₀ a b → (cls a + 1) % d = cls b := fun hab ↦
    hcls_walk (hasWalk_step hab)
  have hcls_shift : ∀ (v : TwoSidedMarkovSpace T₀) (k : ℕ),
      (cls (v.1 0) + k) % d = cls (v.1 (k : ℤ)) := by
    intro v k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt (hcls_lt _)]
    | succ k ih =>
      have hst : T₀ (v.1 (k : ℤ)) (v.1 ((k + 1 : ℕ) : ℤ)) := by
        simpa [Nat.cast_add, Nat.cast_one] using twoSidedMarkovSpace_step v (k : ℤ)
      have h1 := hcls_step hst
      rw [← ih] at h1
      rw [← h1, ← add_assoc]
      conv_lhs => rw [Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  -- Length-`d` admissible block alphabet anchored in class `0`.
  let Block := {u : Fin (d + 1) → Fin m₀ // IsMarkovWord T₀ u ∧ cls (u 0) = 0}
  let TBlock : Block → Block → Prop := fun u v ↦ u.1 (Fin.last d) = v.1 0
  have hBlock_last_cls : ∀ u : Block, cls (u.1 (Fin.last d)) = 0 := by
    intro u
    have h1 := hcls_walk (⟨u.1, u.2.1, rfl, rfl⟩ : HasWalk T₀ d (u.1 0) (u.1 (Fin.last d)))
    rw [u.2.2, zero_add, Nat.mod_self] at h1
    exact h1.symm
  have hBlock_ne : Nonempty Block := by
    obtain ⟨u, hu, hu0⟩ := exists_word_of_isIrreducible h.isIrreducible a₀ d
    exact ⟨⟨u, hu, hu0.symm ▸ hcls_a₀⟩⟩
  -- Prove `TBlock` is primitive using Schur's threshold.
  let maxPair : ℕ := Finset.univ.sup fun p : Fin m₀ × Fin m₀ ↦ walkTo p.1 + walkFrom p.2
  let Mpow : ℕ := maxPair + K_schur + 1
  have hTBlock_prim_pow : ∀ u v : Block,
      0 < (Matrix.transitionMatrix ℝ TBlock ^ (Mpow + 1)) u v := by
    intro u v
    rw [← hasWalk_iff_pow_transitionMatrix_pos]
    let a := u.1 (Fin.last d)
    let b := v.1 0
    have hca : cls a = 0 := hBlock_last_cls u
    have hcb : cls b = 0 := v.2.2
    have hta_dvd : d ∣ walkTo a := by
      have h1 := hcls_walk (hwalkTo a).2
      rw [hca, zero_add, hcls_a₀] at h1
      exact Nat.dvd_of_mod_eq_zero h1
    have hsb_dvd : d ∣ walkFrom b := Nat.dvd_of_mod_eq_zero hcb
    have hsum_le : walkTo a + walkFrom b ≤ maxPair :=
      Finset.le_sup (f := fun p : Fin m₀ × Fin m₀ ↦ walkTo p.1 + walkFrom p.2)
        (Finset.mem_univ (a, b))
    obtain ⟨qa, hqa⟩ := hta_dvd
    obtain ⟨qb, hqb⟩ := hsb_dvd
    have hqa_qb_le : qa + qb ≤ maxPair := by
      have h1 : d * (qa + qb) = walkTo a + walkFrom b := by rw [mul_add, ← hqa, ← hqb]
      have h2 : qa + qb ≤ d * (qa + qb) := Nat.le_mul_of_pos_left _ hd_pos
      exact h2.trans (h1.symm ▸ hsum_le)
    have hrem_ge : K_schur ≤ Mpow - (qa + qb) := by omega
    have hcyc_rem : (Mpow - (qa + qb)) * d ∈ Cyc := hSchur (Mpow - (qa + qb)) hrem_ge
    have hwalk_ab : HasWalk T₀ (Mpow * d) a b := by
      have hlen : walkTo a + (Mpow - (qa + qb)) * d + walkFrom b = Mpow * d := by
        rw [hqa, hqb]
        have hle : qa + qb ≤ Mpow := by omega
        zify [hle]
        ring
      have hw := hasWalk_concat (hasWalk_concat (hwalkTo a).2 hcyc_rem.2) (hwalkFrom b)
      rwa [hlen] at hw
    obtain ⟨wpath, hwpath, hwp0, hwpLast⟩ := hwalk_ab
    -- Slice `wpath` (length `Mpow * d`) into `Mpow` blocks between `u` and `v`.
    have hcls_path : ∀ i : ℕ, (hi : i ≤ Mpow) →
        cls (wpath ⟨i * d, by nlinarith⟩) = 0 := by
      intro i hi
      have hw_pref : HasWalk T₀ (i * d) a (wpath ⟨i * d, by nlinarith⟩) :=
        ⟨fun j ↦ wpath ⟨j.1, by have := j.2; nlinarith⟩,
          fun j ↦ hwpath ⟨j.1, by have := j.2; nlinarith⟩, hwp0, rfl⟩
      have hc := hcls_walk hw_pref
      rw [hca, zero_add, Nat.mul_mod_left] at hc
      exact hc.symm
    let midBlock : (i : ℕ) → i < Mpow → Block := fun i hi ↦
      ⟨fun j ↦ wpath ⟨i * d + j.1, by have := j.2; nlinarith⟩,
        fun j ↦ by
          have := hwpath ⟨i * d + j.1, by have := j.2; nlinarith⟩
          simpa [Nat.add_assoc] using this,
        by simpa using hcls_path i hi.le⟩
    refine ⟨fun k : Fin (Mpow + 2) ↦
        if h0 : k.1 = 0 then u
        else if hlt : k.1 ≤ Mpow then midBlock (k.1 - 1) (by omega)
        else v,
      fun k ↦ ?_, by simp, by simp⟩
    dsimp only [TBlock]
    by_cases hk0 : k.1 = 0
    · simp only [Fin.val_castSucc, Fin.val_succ, hk0, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte]
      dsimp only [midBlock]
      simp only [Nat.add_sub_cancel, zero_mul]
      exact hwp0.symm
    · by_cases hk_lt : k.1 < Mpow
      · have hk_le : k.1 ≤ Mpow := hk_lt.le
        have hk1_ne : k.1 + 1 ≠ 0 := by omega
        have hk1_le : k.1 + 1 ≤ Mpow := hk_lt
        simp only [Fin.val_castSucc, Fin.val_succ, hk0, hk_le, hk1_ne, hk1_le, ↓reduceDIte]
        dsimp only [midBlock]
        congr 1; ext; dsimp
        have : (k.1 - 1) * d + d = k.1 * d := by
          cases hkv : k.1 with
          | zero => exact absurd hkv hk0
          | succ m => simp [Nat.succ_mul]
        omega
      · have hk_eq : k.1 = Mpow := by omega
        have hk_le : k.1 ≤ Mpow := hk_eq.le
        have hk1_ne : k.1 + 1 ≠ 0 := by omega
        have hk1_gt : ¬ (k.1 + 1 ≤ Mpow) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hk0, hk_le, hk1_ne, hk1_gt, ↓reduceDIte]
        dsimp only [midBlock]
        have hmul_eq : (k.1 - 1) * d + d = Mpow * d := by
          rw [hk_eq]
          cases hM : Mpow with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        have hlast_eq : (⟨(k.1 - 1) * d + d, by omega⟩ : Fin (Mpow * d + 1)) =
            Fin.last (Mpow * d) := by
          ext; exact hmul_eq
        simpa [Fin.val_last, hlast_eq] using hwpLast
  -- Reindex `Block` to `Fin m` via `Fintype.equivFin Block`.
  let m : ℕ := Fintype.card Block
  let e : Block ≃ Fin m := Fintype.equivFin Block
  let T : Fin m → Fin m → Prop := fun i j ↦ TBlock (e.symm i) (e.symm j)
  have hT_prim : (Matrix.transitionMatrix ℝ T).IsPrimitive := by
    refine ⟨Matrix.transitionMatrix_nonneg ℝ T, Mpow + 1, Nat.succ_pos Mpow, fun i j ↦ ?_⟩
    rw [pow_transitionMatrix_reindex e TBlock (Mpow + 1) i j]
    exact hTBlock_prim_pow (e.symm i) (e.symm j)
  let σ := twoSidedMarkovShift T
  -- Embedding `embed : TwoSidedMarkovSpace T → TwoSidedMarkovSpace T₀`.
  let embed : TwoSidedMarkovSpace T → TwoSidedMarkovSpace T₀ := fun w ↦
    ⟨fun k : ℤ ↦ (e.symm (w.1 (k / (d : ℤ)))).1
        ⟨(k % (d : ℤ)).toNat, by
          have h1 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k hd_posZ.ne'
          have h2 : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k hd_posZ
          omega⟩,
      by
        rw [mem_twoSidedMarkovSet_iff, isTwoSidedMarkovAdmissible_iff]
        intro k
        set q := k / (d : ℤ)
        set r := k % (d : ℤ)
        have hr0 : 0 ≤ r := Int.emod_nonneg k hd_posZ.ne'
        have hrd : r < (d : ℤ) := Int.emod_lt_of_pos k hd_posZ
        have hk_eq : (d : ℤ) * q + r = k := Int.mul_ediv_add_emod k (d : ℤ)
        by_cases hlast : r + 1 < (d : ℤ)
        · have hq1 : (k + 1) / (d : ℤ) = q := by
            have : k + 1 = (d : ℤ) * q + (r + 1) := by linarith
            rw [this, Int.mul_add_ediv_left _ _ hd_posZ.ne',
              Int.ediv_eq_zero_of_lt (by omega) hlast, add_zero]
          have hr1 : (k + 1) % (d : ℤ) = r + 1 := by
            have : k + 1 = (d : ℤ) * q + (r + 1) := by linarith
            rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hlast]
          have hstep := (e.symm (w.1 q)).2.1 ⟨r.toNat, by omega⟩
          have hidx2 : (⟨((k + 1) % (d : ℤ)).toNat, by
              have := Int.emod_nonneg (k + 1) hd_posZ.ne'
              have := Int.emod_lt_of_pos (k + 1) hd_posZ; omega⟩ : Fin (d + 1)) =
              (⟨r.toNat, by omega⟩ : Fin d).succ := by
            ext; dsimp; rw [hr1]; omega
          rw [hq1, hidx2]
          exact hstep
        · have hreq : r = (d : ℤ) - 1 := by omega
          have hk1_eq : k + 1 = (d : ℤ) * (q + 1) := by linarith
          have hq1 : (k + 1) / (d : ℤ) = q + 1 := by
            rw [hk1_eq, Int.mul_ediv_cancel_left _ hd_posZ.ne']
          have hr1 : (k + 1) % (d : ℤ) = 0 := by
            rw [hk1_eq, Int.mul_emod_right]
          have hstep := (e.symm (w.1 q)).2.1 ⟨d - 1, by omega⟩
          have hadm : (e.symm (w.1 q)).1 (Fin.last d) = (e.symm (w.1 (q + 1))).1 0 :=
            twoSidedMarkovSpace_step w q
          have hidx1 : (⟨r.toNat, by omega⟩ : Fin (d + 1)) =
              (⟨d - 1, by omega⟩ : Fin d).castSucc := by ext; dsimp; omega
          have hsucc : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := by ext; dsimp; omega
          have hidx2 : (⟨((k + 1) % (d : ℤ)).toNat, by
              have := Int.emod_nonneg (k + 1) hd_posZ.ne'
              have := Int.emod_lt_of_pos (k + 1) hd_posZ; omega⟩ : Fin (d + 1)) = 0 := by
            ext; dsimp; rw [hr1]; rfl
          rw [hsucc, hadm] at hstep
          rw [hq1, hidx1, hidx2]
          exact hstep⟩
  have hembed_shift : ∀ w : TwoSidedMarkovSpace T,
      embed (σ w) = (⇑σ₀)^[d] (embed w) := by
    intro w
    apply Subtype.ext; funext k
    rw [twoSidedMarkovShift_iterate_coe_apply]
    dsimp only [embed]
    have hq : (k + (d : ℤ)) / (d : ℤ) = k / (d : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hd_posZ.ne']
    have hr : (k + (d : ℤ)) % (d : ℤ) = k % (d : ℤ) := Int.add_emod_right k (d : ℤ)
    simp only [σ, twoSidedMarkovShift_coe_apply, hq, hr]
  have hembed_cls0 : ∀ w : TwoSidedMarkovSpace T, cls ((embed w).1 0) = 0 := fun w ↦ by
    dsimp only [embed]
    simp only [Int.zero_ediv, Int.zero_emod, Int.toNat_zero]
    exact (e.symm (w.1 0)).2.2
  have hembed_agree : ∀ (n : ℕ) (w₁ w₂ : TwoSidedMarkovSpace T),
      TwoSidedAgreesUpTo n w₁ w₂ → TwoSidedAgreesUpTo (n * d) (embed w₁) (embed w₂) := by
    intro n w₁ w₂ hagree k hk
    have hkab := abs_le.mp hk
    have hq_lo : -(n : ℤ) ≤ k / (d : ℤ) := by
      have h1 : (-(n : ℤ)) * (d : ℤ) ≤ k := by push_cast at hkab; linarith
      exact (Int.le_ediv_iff_mul_le hd_posZ).mpr h1
    have hq_hi : k / (d : ℤ) ≤ (n : ℤ) := by
      have h1 : k < ((n : ℤ) + 1) * (d : ℤ) := by push_cast at hkab; nlinarith
      have h2 := (Int.ediv_lt_iff_lt_mul hd_posZ).mpr h1
      omega
    have hq_abs : |k / (d : ℤ)| ≤ (n : ℤ) := abs_le.mpr ⟨hq_lo, hq_hi⟩
    dsimp only [embed]
    rw [hagree (k / (d : ℤ)) hq_abs]
  have hembed_cont : Continuous embed := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    have hcoord : Continuous (fun w : TwoSidedMarkovSpace T ↦ w.1 (k / (d : ℤ))) :=
      (continuous_apply (k / (d : ℤ))).comp continuous_subtype_val
    have hidx : (k % (d : ℤ)).toNat < d + 1 := by
      have := Int.emod_nonneg k hd_posZ.ne'
      have := Int.emod_lt_of_pos k hd_posZ
      omega
    exact (continuous_of_discreteTopology
      (f := fun a : Fin m ↦ (e.symm a).1 ⟨(k % (d : ℤ)).toNat, hidx⟩)).comp hcoord
  have hembed_inj : Function.Injective embed := by
    intro w₁ w₂ heq
    apply Subtype.ext; funext q
    apply e.symm.injective
    apply Subtype.ext; funext j
    by_cases hj : j.1 < d
    · have hk := congrFun (congrArg Subtype.val heq) (q * (d : ℤ) + (j.1 : ℤ))
      dsimp only [embed] at hk
      have hq : (q * (d : ℤ) + (j.1 : ℤ)) / (d : ℤ) = q := by
        rw [mul_comm, Int.mul_add_ediv_left _ _ hd_posZ.ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hj), add_zero]
      have hr : (q * (d : ℤ) + (j.1 : ℤ)) % (d : ℤ) = (j.1 : ℤ) := by
        rw [mul_comm, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hj)]
      simpa [hq, hr] using hk
    · have hjeq : j = Fin.last d := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      rw [hjeq, twoSidedMarkovSpace_step w₁ q, twoSidedMarkovSpace_step w₂ q]
      have hk := congrFun (congrArg Subtype.val heq) ((q + 1) * (d : ℤ))
      dsimp only [embed] at hk
      have hq : ((q + 1) * (d : ℤ)) / (d : ℤ) = q + 1 := Int.mul_ediv_cancel _ hd_posZ.ne'
      have hr : ((q + 1) * (d : ℤ)) % (d : ℤ) = 0 := Int.mul_emod_left _ _
      simpa [hq, hr] using hk
  have hembed_surj_cls0 : ∀ v : TwoSidedMarkovSpace T₀, cls (v.1 0) = 0 →
      ∃ w : TwoSidedMarkovSpace T, embed w = v := by
    intro v hv0
    have hcls_mul : ∀ q : ℤ, cls (v.1 (q * (d : ℤ))) = 0 := by
      intro q
      rcases le_or_gt 0 q with hq0 | hqneg
      · lift q to ℕ using hq0
        have h1 := hcls_shift v (q * d)
        rw [hv0, zero_add, Nat.mul_mod_left] at h1
        simpa [Nat.cast_mul] using h1.symm
      · let n : ℕ := (-q).toNat
        have hqn : q = -(n : ℤ) := by omega
        let v' : TwoSidedMarkovSpace T₀ := (⇑σ₀.symm)^[n * d] v
        have h1 := hcls_shift v' (n * d)
        have hv'0 : v'.1 0 = v.1 (q * (d : ℤ)) := by
          dsimp only [v', σ₀]
          rw [twoSidedMarkovShift_symm_iterate_coe_apply, hqn]
          exact congrArg v.1 (by push_cast; ring)
        have hv'nd : v'.1 ((n * d : ℕ) : ℤ) = v.1 0 := by
          dsimp only [v', σ₀]
          rw [twoSidedMarkovShift_symm_iterate_coe_apply, sub_self]
        rw [hv'0, hv'nd, hv0, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt (hcls_lt _)] at h1
        exact h1
    let mkBlock : ℤ → Block := fun q ↦
      ⟨fun j : Fin (d + 1) ↦ v.1 (q * (d : ℤ) + (j.1 : ℤ)),
        fun j ↦ by
          have hst := twoSidedMarkovSpace_step v (q * (d : ℤ) + (j.1 : ℤ))
          simpa [Fin.val_castSucc, Fin.val_succ, add_assoc] using hst,
        by simpa using hcls_mul q⟩
    let w : TwoSidedMarkovSpace T :=
      ⟨fun q ↦ e (mkBlock q), by
        rw [mem_twoSidedMarkovSet_iff, isTwoSidedMarkovAdmissible_iff]
        intro q
        dsimp only [T, TBlock]
        simp only [Equiv.symm_apply_apply, mkBlock, Fin.val_last, Fin.val_zero, Nat.cast_zero,
          add_zero]
        exact congrArg v.1 (by ring)⟩
    refine ⟨w, Subtype.ext (funext fun k ↦ ?_)⟩
    dsimp only [embed, w, mkBlock]
    simp only [Equiv.symm_apply_apply]
    refine congrArg v.1 ?_
    have h1 := Int.mul_ediv_add_emod k (d : ℤ)
    have h2 : ((k % (d : ℤ)).toNat : ℤ) = k % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k hd_posZ.ne')
    linarith
  -- Define reduced roof, projection, and constants.
  let roof : TwoSidedMarkovSpace T → ℝ := fun w ↦ birkhoffSum σ₀ roof₀ d (embed w)
  let proj : TwoSidedMarkovSpace T × ℝ → M := fun p ↦ g p.2 (proj₀ (embed p.1, 0))
  let τMin : ℝ := (d : ℝ) * τMin₀
  let τMax : ℝ := (d : ℝ) * τMax₀
  let ρ : ℝ := ρ₀ ^ d
  let Lf : ℝ := (max 1 Lf₀) ^ d
  have hτMin_pos : 0 < τMin := mul_pos hd_posR h.τMin_pos
  have hτMin_le : τMin ≤ τMax := mul_le_mul_of_nonneg_left h.τMin_le_τMax hd_posR.le
  have hτMax_nn : 0 ≤ τMax := hτMin_pos.le.trans hτMin_le
  have hroof_bounds : ∀ w, τMin ≤ roof w ∧ roof w ≤ τMax := fun w ↦ by
    dsimp only [roof, τMin, τMax, birkhoffSum]
    constructor
    · calc (d : ℝ) * τMin₀ = ∑ _j ∈ Finset.range d, τMin₀ := by simp
        _ ≤ ∑ j ∈ Finset.range d, roof₀ ((⇑σ₀)^[j] (embed w)) :=
            Finset.sum_le_sum fun j _ ↦ (h.roof_bounds _).1
    · calc ∑ j ∈ Finset.range d, roof₀ ((⇑σ₀)^[j] (embed w))
          ≤ ∑ _j ∈ Finset.range d, τMax₀ := Finset.sum_le_sum fun j _ ↦ (h.roof_bounds _).2
        _ = (d : ℝ) * τMax₀ := by simp
  have hρ_pos : 0 < ρ := pow_pos h.ρ₀_pos d
  have hρ_lt_one : ρ < 1 := pow_lt_one₀ h.ρ₀_pos.le h.ρ₀_lt_one hd_pos.ne'
  have hroof_holder : IsTwoSidedHolder ρ roof := by
    let C₀ := twoSidedHolderSeminorm ρ₀ roof₀
    have hC₀_nn : 0 ≤ C₀ := twoSidedHolderSeminorm_nonneg h.ρ₀_pos roof₀
    let C' : ℝ := max (2 * τMax) ((d : ℝ) * C₀ / ρ)
    have hC'_nn : 0 ≤ C' := le_trans (by positivity) (le_max_left _ _)
    refine isTwoSidedHolder_of_bound hρ_pos (M := τMax) (C := C')
      (fun w ↦ by
        rw [abs_of_nonneg (hτMin_pos.le.trans (hroof_bounds w).1)]
        exact (hroof_bounds w).2) hC'_nn fun n w₁ w₂ hagree ↦ ?_
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      have h1 : |roof w₁| ≤ τMax := by
        rw [abs_of_nonneg (hτMin_pos.le.trans (hroof_bounds w₁).1)]; exact (hroof_bounds w₁).2
      have h2 : |roof w₂| ≤ τMax := by
        rw [abs_of_nonneg (hτMin_pos.le.trans (hroof_bounds w₂).1)]; exact (hroof_bounds w₂).2
      calc |roof w₁ - roof w₂| ≤ |roof w₁| + |roof w₂| := abs_sub _ _
        _ ≤ τMax + τMax := add_le_add h1 h2
        _ = 2 * τMax := by ring
        _ ≤ C' := le_max_left _ _
    | succ n =>
      have hag_e := hembed_agree (n + 1) w₁ w₂ hagree
      dsimp only [roof, birkhoffSum]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range d,
          |roof₀ ((⇑σ₀)^[j] (embed w₁)) - roof₀ ((⇑σ₀)^[j] (embed w₂))| ≤
            C₀ * ρ₀ ^ (n * d) := by
        intro j hj
        have hj_lt : j < d := Finset.mem_range.mp hj
        refine abs_sub_le_twoSidedHolderSeminorm_mul_pow h.isTwoSidedHolder_roof fun k hk ↦ ?_
        rw [twoSidedMarkovShift_iterate_coe_apply, twoSidedMarkovShift_iterate_coe_apply]
        refine hag_e (k + (j : ℤ)) ?_
        have hkab := abs_le.mp hk
        rw [abs_le]
        push_cast at hkab ⊢
        constructor <;> nlinarith
      calc |∑ j ∈ Finset.range d, (roof₀ ((⇑σ₀)^[j] (embed w₁)) - roof₀ ((⇑σ₀)^[j] (embed w₂)))|
          ≤ ∑ j ∈ Finset.range d,
              |roof₀ ((⇑σ₀)^[j] (embed w₁)) - roof₀ ((⇑σ₀)^[j] (embed w₂))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range d, (C₀ * ρ₀ ^ (n * d)) := Finset.sum_le_sum hterm
        _ = (d : ℝ) * C₀ * ρ ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_mul, mul_assoc]
            ring
        _ = ((d : ℝ) * C₀ / ρ) * ρ ^ (n + 1) := by
            rw [pow_succ]; field_simp [hρ_pos.ne']
        _ ≤ C' * ρ ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ_pos.le _)
  -- Bridge map `Ψ (w, s) = specialSemiflow σ₀ roof₀ s (embed w, 0)` on `specialPhaseSpace roof`.
  let Ψ : TwoSidedMarkovSpace T × ℝ → TwoSidedMarkovSpace T₀ × ℝ :=
    fun p ↦ specialSemiflow σ₀ roof₀ p.2 (embed p.1, 0)
  have hΨ_proj : ∀ p ∈ specialPhaseSpace roof, proj p = proj₀ (Ψ p) := fun p hp ↦ by
    dsimp only [proj, Ψ]
    exact (h.semiconj_specialSemiflow p.2 hp.1 (embed p.1, 0) ⟨le_rfl, hpos₀ _⟩).symm
  have hΨ_mem : ∀ p ∈ specialPhaseSpace roof, Ψ p ∈ specialPhaseSpace roof₀ := fun p hp ↦
    specialSemiflow_mem_specialPhaseSpace σ₀ h.τMin_pos hlo₀ hp.1 ⟨le_rfl, hpos₀ _⟩
  have hΨ_lap_lt : ∀ p ∈ specialPhaseSpace roof,
      lapCount σ₀ roof₀ (embed p.1) p.2 < d := by
    intro p hp
    by_contra hge
    have hdle : d ≤ lapCount σ₀ roof₀ (embed p.1) p.2 := le_of_not_gt hge
    have h1 := monotone_birkhoffSum_of_nonneg σ₀ hnn₀ (embed p.1) hdle
    have h2 := ((lapCount_eq_iff_birkhoffSum_bounds σ₀ h.τMin_pos hlo₀ (embed p.1) hp.1 _).mp rfl).1
    have h3 : p.2 < birkhoffSum σ₀ roof₀ d (embed p.1) := hp.2
    linarith
  have hΨ_bij : Set.BijOn Ψ (specialPhaseSpace roof) (specialPhaseSpace roof₀) := by
    refine ⟨hΨ_mem, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hr₁ := hΨ_lap_lt p₁ hp₁
      have hr₂ := hΨ_lap_lt p₂ hp₂
      set r₁ := lapCount σ₀ roof₀ (embed p₁.1) p₁.2
      set r₂ := lapCount σ₀ roof₀ (embed p₂.1) p₂.2
      have hfst : (⇑σ₀)^[r₁] (embed p₁.1) = (⇑σ₀)^[r₂] (embed p₂.1) := by
        have := congrArg Prod.fst heq
        simpa [Ψ, specialSemiflow_def] using this
      have hsnd : p₁.2 - birkhoffSum σ₀ roof₀ r₁ (embed p₁.1) =
          p₂.2 - birkhoffSum σ₀ roof₀ r₂ (embed p₂.1) := by
        have := congrArg Prod.snd heq
        simpa [Ψ, specialSemiflow_def] using this
      have hcr₁ : cls (((⇑σ₀)^[r₁] (embed p₁.1)).1 0) = r₁ := by
        have hc := hcls_shift (embed p₁.1) r₁
        rw [hembed_cls0, zero_add, Nat.mod_eq_of_lt hr₁] at hc
        simpa [σ₀, twoSidedMarkovShift_iterate_coe_apply, zero_add] using hc.symm
      have hcr₂ : cls (((⇑σ₀)^[r₂] (embed p₂.1)).1 0) = r₂ := by
        have hc := hcls_shift (embed p₂.1) r₂
        rw [hembed_cls0, zero_add, Nat.mod_eq_of_lt hr₂] at hc
        simpa [σ₀, twoSidedMarkovShift_iterate_coe_apply, zero_add] using hc.symm
      have hr_eq : r₁ = r₂ := by rw [← hcr₁, hfst, hcr₂]
      rw [hr_eq] at hfst hsnd
      have he_eq : embed p₁.1 = embed p₂.1 :=
        (σ₀.injective.iterate r₂) hfst
      have hw_eq : p₁.1 = p₂.1 := hembed_inj he_eq
      have hs_eq : p₁.2 = p₂.2 := by rw [hw_eq] at hsnd; linarith
      exact Prod.ext hw_eq hs_eq
    · rintro ⟨v, u⟩ ⟨hu0, hur⟩
      let r : ℕ := cls (v.1 0)
      have hr_lt : r < d := hcls_lt (v.1 0)
      let v' : TwoSidedMarkovSpace T₀ := (⇑σ₀.symm)^[r] v
      have hv'_shift : (⇑σ₀)^[r] v' = v := by
        apply Subtype.ext; funext k
        dsimp only [v', σ₀]
        rw [twoSidedMarkovShift_iterate_coe_apply, twoSidedMarkovShift_symm_iterate_coe_apply,
          add_sub_cancel_right]
      have hv'_cls0 : cls (v'.1 0) = 0 := by
        have hc := hcls_shift v' r
        have hv'r : v'.1 (r : ℤ) = v.1 0 := by
          have := congrFun (congrArg Subtype.val hv'_shift) 0
          simpa [σ₀, twoSidedMarkovShift_iterate_coe_apply, zero_add] using this
        rw [hv'r] at hc
        have hlt1 := hcls_lt (v'.1 0)
        rcases lt_or_ge (cls (v'.1 0) + r) d with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hc
          dsimp only [r] at hc
          omega
        · have hmod : (cls (v'.1 0) + r) % d = cls (v'.1 0) + r - d := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hc
          omega
      obtain ⟨w, hw⟩ := hembed_surj_cls0 v' hv'_cls0
      let s : ℝ := birkhoffSum σ₀ roof₀ r v' + u
      have hbs_nn : 0 ≤ birkhoffSum σ₀ roof₀ r v' := by
        simpa [birkhoffSum_zero_apply] using
          monotone_birkhoffSum_of_nonneg σ₀ hnn₀ v' (Nat.zero_le r)
      have hs_nn : 0 ≤ s := add_nonneg hbs_nn hu0
      have hs_lt_r1 : s < birkhoffSum σ₀ roof₀ (r + 1) v' := by
        dsimp only [s]
        rw [birkhoffSum_succ_apply, hv'_shift]
        linarith
      have hs_lt_d : s < roof w := by
        dsimp only [roof]; rw [hw]
        exact hs_lt_r1.trans_le (monotone_birkhoffSum_of_nonneg σ₀ hnn₀ v' hr_lt)
      refine ⟨(w, s), ⟨hs_nn, hs_lt_d⟩, ?_⟩
      have hlap : lapCount σ₀ roof₀ v' s = r :=
        (lapCount_eq_iff_birkhoffSum_bounds σ₀ h.τMin_pos hlo₀ v' hs_nn r).mpr
          ⟨by dsimp only [s]; linarith, hs_lt_r1⟩
      dsimp only [Ψ]
      rw [specialSemiflow_def, hw, zero_add, hlap, hv'_shift]
      exact Prod.ext rfl (by dsimp only [s]; ring)
  -- Helper: `g (birkhoffSum σ roof k w) (proj (w, 0)) = proj (σ^[k] w, 0)`.
  have hstep_proj : ∀ (k : ℕ) (w : TwoSidedMarkovSpace T),
      proj ((⇑σ)^[k] w, 0) = g (birkhoffSum σ roof k w) (proj (w, 0)) := by
    intro k
    induction k with
    | zero => intro w; simp [birkhoffSum_zero_apply, hg_zero]
    | succ k ih =>
      intro w
      have h1step : ∀ u : TwoSidedMarkovSpace T,
          proj (σ u, 0) = g (roof u) (proj (u, 0)) := by
        intro u
        have hlap : lapCount σ₀ roof₀ (embed u) (0 + roof u) = d := by
          rw [zero_add]
          refine (lapCount_eq_iff_birkhoffSum_bounds σ₀ h.τMin_pos hlo₀ (embed u)
            (hτMin_pos.le.trans (hroof_bounds u).1) d).mpr ⟨le_rfl, ?_⟩
          rw [birkhoffSum_succ_apply]
          linarith [hpos₀ ((⇑σ₀)^[d] (embed u))]
        have hsc := h.semiconj_specialSemiflow (roof u) (hτMin_pos.le.trans (hroof_bounds u).1)
          (embed u, 0) ⟨le_rfl, hpos₀ _⟩
        rw [specialSemiflow_def, hlap, zero_add, sub_self, ← hembed_shift u] at hsc
        simpa [proj, hg_zero] using hsc
      rw [Function.iterate_succ_apply', h1step, ih w, birkhoffSum_succ_apply, add_comm, hg_add]
  -- Assemble all 18 clauses of `GeometricBowenCoding`.
  refine ⟨m, T, roof, τMin, τMax, ρ, Cπ₀, Lf, K₀, proj, ?_⟩
  refine ⟨hT_prim, nonempty_twoSidedMarkovSpace_of_isPrimitive hT_prim, hτMin_pos, hτMin_le,
    hroof_bounds, hρ_pos, hρ_lt_one, hroof_holder, ?_, ?_, h.K_pos, ?_, ?_, ?_, h.Cπ_pos, ?_,
    by positivity, ?_⟩
  · exact hg_joint.comp (continuous_snd.prodMk
      (h.continuous_proj.comp ((hembed_cont.comp continuous_fst).prodMk continuous_const)))
  · rw [← h.image_specialPhaseSpace]
    have h1 : proj '' specialPhaseSpace roof = (proj₀ ∘ Ψ) '' specialPhaseSpace roof := by
      refine Set.image_congr fun p hp ↦ hΨ_proj p hp
    rw [h1, Set.image_comp, hΨ_bij.image_eq]
  · intro y hy
    have hsub : Ψ '' {p : TwoSidedMarkovSpace T × ℝ | p ∈ specialPhaseSpace roof ∧ proj p = y} ⊆
        {q : TwoSidedMarkovSpace T₀ × ℝ | q ∈ specialPhaseSpace roof₀ ∧ proj₀ q = y} := by
      rintro _ ⟨p, ⟨hp, hpy⟩, rfl⟩
      exact ⟨hΨ_mem p hp, (hΨ_proj p hp).symm.trans hpy⟩
    have hinj : Set.InjOn Ψ
        {p : TwoSidedMarkovSpace T × ℝ | p ∈ specialPhaseSpace roof ∧ proj p = y} :=
      hΨ_bij.injOn.mono fun _ hp ↦ hp.1
    rw [← hinj.encard_image]
    exact (Set.encard_le_encard hsub).trans (h.fiber_encard_le y hy)
  · intro t ht p hp
    set k := lapCount σ roof p.1 (p.2 + t)
    have hsf : specialSemiflow σ roof t p = ((⇑σ)^[k] p.1, p.2 + t - birkhoffSum σ roof k p.1) :=
      specialSemiflow_def σ roof t p
    rw [hsf]
    dsimp only [proj]
    have hbase : proj₀ (embed ((⇑σ)^[k] p.1), 0) =
        g (birkhoffSum σ roof k p.1) (proj₀ (embed p.1, 0)) := by
      have := hstep_proj k p.1
      simpa [proj, hg_zero] using this
    rw [hbase, ← hg_add, sub_add_cancel, add_comm p.2 t, hg_add]
  · intro w s _
    simp only [proj, hg_zero]
  · intro n w₁ w₂ hagree
    simp only [proj, hg_zero, ρ, ← pow_mul]
    rw [mul_comm d n]
    exact h.dist_proj_zero_le (n * d) (embed w₁) (embed w₂) (hembed_agree n w₁ w₂ hagree)
  · exact dist_flow_le_iterate hg_zero hg_add hΛ_inv (h.τMin_pos.le.trans h.τMin_le_τMax)
      h.dist_flow_le d

end PrimitiveReductionMain

end Dynamics
