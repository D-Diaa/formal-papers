module

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Group-Labeling Lights Out Game: Disjoint Toggles, Torsion Collapse, and Power-of-Two Orders

This module develops general structural theorems for the group-labeling lights out game on a
simple graph `G : SimpleGraph V`:

1. **Independent-neighborhood toggling over `ZMod 2`**:
   - `PaperLib.SimpleGraph.addGroupPlay_zmod_two_of_pairwise`: if a list of vertices `vs : List V`
     has pairwise disjoint closed neighborhoods and every vertex in `vs` starts with label `1` in
     `ZMod 2`, then playing `vs` adds `1` precisely on the union of the closed neighborhoods of
     `vs`.
2. **Collapse in `2`-torsion-free groups and odd cyclic groups**:
   - `PaperLib.SimpleGraph.eq_one_of_groupToggle_eq_one`,
     `PaperLib.SimpleGraph.eq_zero_of_addGroupToggle_eq_zero`: within any subgroup `S` (or additive
     group) having no element of order `2`, a single toggle can reach the identity labeling only
     from the identity labeling itself.
   - `PaperLib.SimpleGraph.isAddGroupWinnable_zmod_odd_iff`,
     `PaperLib.SimpleGraph.isAddGroupWinnable_int_iff`: over `ZMod d` for odd `d` and over `ℤ`,
     only the zero labeling is winnable.
3. **Finite group order necessity (`|H| = 2^k`)**:
   - `PaperLib.SimpleGraph.exists_card_eq_two_pow_of_isGroupAlwaysWinnable`: if `V` is nonempty and
     `G` is `H`-always winnable for a finite group `H`, then `Fintype.card H` is a power of `2`
     (proved via Cauchy's theorem on any odd prime divisor).
4. **Chinese Remainder Theorem splitting of `ZMod (a * d)` games**:
   - `PaperLib.SimpleGraph.isAddGroupWinnable_zmod_mul_iff_of_coprime_odd`: when `Nat.Coprime a d`
     and `Odd d`, a `ZMod (a * d)`-labeling is winnable if and only if its `ZMod d`-reduction
     vanishes and its `ZMod a`-reduction is winnable, yielding an explicit bijection
     `PaperLib.SimpleGraph.zmodMulWinnableEquiv`.
5. **Concrete witnesses on `pathGraph 1`**:
   - `PaperLib.SimpleGraph.isAddGroupAlwaysWinnable_pathGraph_one_zmod_two` and
     `PaperLib.SimpleGraph.not_isAddGroupAlwaysWinnable_pathGraph_one_zmod_three`.

## Main declarations

- `PaperLib.SimpleGraph.DisjointClosedNbr`
- `PaperLib.SimpleGraph.addGroupPlay_zmod_two_of_pairwise`
- `PaperLib.SimpleGraph.eq_one_of_groupToggle_eq_one`,
  `PaperLib.SimpleGraph.eq_zero_of_addGroupToggle_eq_zero`
- `PaperLib.SimpleGraph.eq_one_of_groupPlay_eq_one`,
  `PaperLib.SimpleGraph.eq_zero_of_addGroupPlay_eq_zero`
- `PaperLib.SimpleGraph.isAddGroupWinnable_zmod_odd_iff`,
  `PaperLib.SimpleGraph.isAddGroupWinnable_int_iff`
- `PaperLib.SimpleGraph.exists_card_eq_two_pow_of_isGroupAlwaysWinnable`
- `PaperLib.SimpleGraph.isAddGroupWinnable_zmod_mul_iff_of_coprime_odd`
- `PaperLib.SimpleGraph.zmodMulWinnableEquiv`
- `PaperLib.SimpleGraph.isAddGroupAlwaysWinnable_pathGraph_one_zmod_two`
- `PaperLib.SimpleGraph.not_isAddGroupAlwaysWinnable_pathGraph_one_zmod_three`

## References

* K. Sutner, *Linear cellular automata and the garden-of-eden*, Math. Intelligencer **11** (1989),
  49–53, doi:10.1007/BF03023823.
* M. Anderson and T. Feil, *Turning Lights Out with linear algebra*, Math. Mag. **71** (1998),
  300–303, doi:10.1080/0025570X.1998.11996658.
* A. T. Amin, L. H. Clark, and P. J. Slater, *Parity dimension for graphs*, Discrete Math. **187**
  (1998), 1–17, doi:10.1016/S0012-365X(97)00242-2.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DisjointNeighborhood

variable {V : Type*} (G : SimpleGraph V)

/-- Two vertices `u` and `v` have disjoint closed neighborhoods in `G` if no vertex `w` lies in
both closed neighborhoods `N[u]` and `N[v]`. -/
@[expose] def DisjointClosedNbr (u v : V) : Prop :=
  ∀ w : V, ¬ ((w = u ∨ G.Adj u w) ∧ (w = v ∨ G.Adj v w))

theorem disjointClosedNbr_def (u v : V) :
    DisjointClosedNbr G u v ↔ ∀ w : V, ¬ ((w = u ∨ G.Adj u w) ∧ (w = v ∨ G.Adj v w)) :=
  Iff.rfl

/-- If `u` and `v` have disjoint closed neighborhoods, then `u` is not in the closed neighborhood
of `v`. -/
theorem DisjointClosedNbr.not_mem_left {u v : V} (h : DisjointClosedNbr G u v) :
    ¬ (u = v ∨ G.Adj v u) :=
  fun hu ↦ h u ⟨Or.inl rfl, hu⟩

/-- Playing a sequence `vs` of vertices with pairwise disjoint closed neighborhoods, each initially
labeled `1` in `ZMod 2`, flips every vertex lying in the closed neighborhood of some vertex in `vs`
and preserves all other vertices. -/
theorem addGroupPlay_zmod_two_of_pairwise (vs : List V)
    (hpw : vs.Pairwise (DisjointClosedNbr G)) (lam : V → ZMod 2)
    (h1 : ∀ v ∈ vs, lam v = 1) (w : V) :
    addGroupPlay G vs lam w =
      @ite (ZMod 2) (∃ v ∈ vs, w = v ∨ G.Adj v w) (Classical.propDecidable _)
        (lam w + 1) (lam w) := by
  classical
  induction vs generalizing lam with
  | nil =>
      simp [addGroupPlay_nil]
  | cons v vs ih =>
      rw [List.pairwise_cons] at hpw
      have hv1 : lam v = 1 := h1 v List.mem_cons_self
      have hvs1 : ∀ u ∈ vs, addGroupToggle G v lam u = 1 := by
        intro u hu
        have hdisj : DisjointClosedNbr G v u := hpw.1 u hu
        have hnot : ¬ (u = v ∨ G.Adj v u) := fun h ↦ hdisj u ⟨h, Or.inl rfl⟩
        rw [addGroupToggle_def]
        simp [hnot, h1 u (List.mem_cons_of_mem v hu)]
      rw [addGroupPlay_cons, ih hpw.2 (addGroupToggle G v lam) hvs1]
      by_cases hmem : ∃ u ∈ vs, w = u ∨ G.Adj u w <;> by_cases hwv : w = v ∨ G.Adj v w
      · exfalso
        obtain ⟨u, hu, hwu⟩ := hmem
        exact hpw.1 u hu w ⟨hwv, hwu⟩
      · simp [addGroupToggle_def, hmem, hwv]
      · simp [addGroupToggle_def, hmem, hwv, hv1, add_comm]
      · simp [addGroupToggle_def, hmem, hwv]

end DisjointNeighborhood

section TorsionCollapse

variable {V H : Type*} (G : SimpleGraph V)

/-- If a subgroup `S : Subgroup H` has no element of order `2` and `lam` takes values in `S`,
then a single `groupToggle` equals `1` only when `lam = 1`. -/
@[to_additive /-- If an additive subgroup `S : AddSubgroup H` has no element of order `2` and `lam`
takes values in `S`, then a single `addGroupToggle` equals `0` only when `lam = 0`. -/]
theorem eq_one_of_groupToggle_eq_one [Group H] (S : Subgroup H)
    (h2 : ∀ x ∈ S, x * x = 1 → x = 1) {v : V} {lam : V → H}
    (hS : ∀ w, lam w ∈ S) (htog : groupToggle G v lam = 1) :
    lam = 1 := by
  have hv2 : lam v * lam v = 1 := by
    have h := congrFun htog v
    simpa [groupToggle_apply_self] using h
  have hv : lam v = 1 := h2 (lam v) (hS v) hv2
  ext w
  have hw := congrFun htog w
  by_cases hvw : w = v ∨ G.Adj v w
  · rcases hvw with rfl | hadj
    · exact hv
    · rw [groupToggle_apply_of_adj G hadj, hv, one_mul] at hw
      exact hw
  · push Not at hvw
    rw [groupToggle_apply_of_ne_of_not_adj G hvw.1 hvw.2] at hw
    exact hw

/-- Toggling preserves membership in any subgroup `S`. -/
@[to_additive /-- Toggling preserves membership in any additive subgroup `S`. -/]
theorem groupToggle_mem_of_mem [Group H] (S : Subgroup H) {v : V} {lam : V → H}
    (hS : ∀ w, lam w ∈ S) (w : V) :
    groupToggle G v lam w ∈ S := by
  classical
  rw [groupToggle_def]
  split_ifs
  · exact S.mul_mem (hS v) (hS w)
  · exact hS w

/-- If a subgroup `S : Subgroup H` has no element of order `2` and `lam` takes values in `S`,
then `groupPlay G vs lam = 1` implies `lam = 1`. -/
@[to_additive /-- If an additive subgroup `S : AddSubgroup H` has no element of order `2` and
`lam` takes values in `S`, then `addGroupPlay G vs lam = 0` implies `lam = 0`. -/]
theorem eq_one_of_groupPlay_eq_one [Group H] (S : Subgroup H)
    (h2 : ∀ x ∈ S, x * x = 1 → x = 1) (vs : List V) {lam : V → H}
    (hS : ∀ w, lam w ∈ S) (hplay : groupPlay G vs lam = 1) :
    lam = 1 := by
  induction vs generalizing lam with
  | nil => simpa [groupPlay_nil] using hplay
  | cons v vs ih =>
      rw [groupPlay_cons] at hplay
      have hsub := ih (groupToggle_mem_of_mem G S hS) hplay
      exact eq_one_of_groupToggle_eq_one G S h2 hS hsub

/-- For odd `d`, a `ZMod d`-labeling of `G` is additively winnable if and only if it is the zero
labeling. -/
theorem isAddGroupWinnable_zmod_odd_iff {d : ℕ} (hd : Odd d) (lam : V → ZMod d) :
    IsAddGroupWinnable G lam ↔ lam = 0 := by
  constructor
  · rintro ⟨vs, hvs⟩
    refine eq_zero_of_addGroupPlay_eq_zero G (⊤ : AddSubgroup (ZMod d)) (fun x _ hx ↦ ?_)
      vs (fun _ ↦ trivial) hvs
    have hcop : Nat.Coprime 2 d := hd.coprime_two_left
    have hunit : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr hcop
    have hmul : (2 : ZMod d) * x = 0 := by simpa [two_mul] using hx
    exact hunit.mul_right_eq_zero.mp hmul
  · rintro rfl
    exact isAddGroupWinnable_zero G

/-- Over `ℤ`, a labeling of `G` is additively winnable if and only if it is the zero labeling. -/
theorem isAddGroupWinnable_int_iff (lam : V → ℤ) :
    IsAddGroupWinnable G lam ↔ lam = 0 := by
  constructor
  · rintro ⟨vs, hvs⟩
    exact eq_zero_of_addGroupPlay_eq_zero G (⊤ : AddSubgroup ℤ) (fun x _ hx ↦ by omega)
      vs (fun _ ↦ trivial) hvs
  · rintro rfl
    exact isAddGroupWinnable_zero G

/-- If `V` is nonempty and `G` is `H`-always winnable for a finite group `H`, then `|H| = 2^k`
for some `k : ℕ`. -/
theorem exists_card_eq_two_pow_of_isGroupAlwaysWinnable [Nonempty V] [Group H] [Fintype H]
    (hG : IsGroupAlwaysWinnable G H) :
    ∃ k : ℕ, Fintype.card H = 2 ^ k := by
  have hprime : ∀ p ∈ (Fintype.card H).primeFactors, p = 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ Fintype.card H := Nat.dvd_of_mem_primeFactors hp
    by_contra hp2
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hp_dvd
    have hg_ne : g ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hg
      exact hp_prime.ne_one hg.symm
    let v₀ : V := Classical.arbitrary V
    let lam : V → H := by classical exact fun w ↦ if w = v₀ then g else 1
    obtain ⟨vs, hvs⟩ := hG lam
    have hS : ∀ w, lam w ∈ Subgroup.zpowers g := by
      intro w
      classical
      dsimp only [lam]
      split_ifs
      · exact Subgroup.mem_zpowers g
      · exact (Subgroup.zpowers g).one_mem
    have h2 : ∀ x ∈ Subgroup.zpowers g, x * x = 1 → x = 1 := by
      rintro x ⟨k, rfl⟩ hx
      have hord : orderOf (g ^ k) ∣ 2 := by
        rw [orderOf_dvd_iff_pow_eq_one]
        simpa [sq] using hx
      have hord_p : orderOf (g ^ k) ∣ p := by
        rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
          zpow_natCast, ← hg, pow_orderOf_eq_one, one_zpow]
      have hcop : Nat.Coprime 2 p := hp_odd.coprime_two_left
      have h1 : orderOf (g ^ k) ∣ 1 := by
        simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hord hord_p
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
    have hlam1 := eq_one_of_groupPlay_eq_one G (Subgroup.zpowers g) h2 vs hS hvs
    have hgv0 : lam v₀ = 1 := by simpa using congrFun hlam1 v₀
    have hv0 : lam v₀ = g := by classical simp [lam]
    exact hg_ne (hv0.symm.trans hgv0)
  have hne0 : Fintype.card H ≠ 0 := Fintype.card_ne_zero
  rw [← Nat.prod_primeFactorsList hne0]
  have hmem : ∀ p ∈ (Fintype.card H).primeFactorsList, p = 2 := fun p hp ↦
    hprime p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
      Nat.dvd_of_mem_primeFactorsList hp, hne0⟩)
  refine ⟨(Fintype.card H).primeFactorsList.length, ?_⟩
  rw [List.prod_eq_pow_length _ 2 hmem]

end TorsionCollapse

section CRTSplitting

variable {V : Type*} (G : SimpleGraph V)

/-- Chinese Remainder Theorem splitting for `ZMod (a * d)`-labeling winnability when
`Nat.Coprime a d` and `Odd d`: a `ZMod (a * d)`-labeling is winnable if and only if its
`ZMod d`-reduction vanishes identically and its `ZMod a`-reduction is winnable. -/
theorem isAddGroupWinnable_zmod_mul_iff_of_coprime_odd {a d : ℕ}
    (hcop : Nat.Coprime a d) (hd : Odd d) (lam : V → ZMod (a * d)) :
    IsAddGroupWinnable G lam ↔
      (ZMod.castHom (dvd_mul_left d a) (ZMod d) ∘ lam = 0) ∧
        IsAddGroupWinnable G (ZMod.castHom (dvd_mul_right a d) (ZMod a) ∘ lam) := by
  let f1 : ZMod (a * d) →+ ZMod a := (ZMod.castHom (dvd_mul_right a d) (ZMod a)).toAddMonoidHom
  let f2 : ZMod (a * d) →+ ZMod d := (ZMod.castHom (dvd_mul_left d a) (ZMod d)).toAddMonoidHom
  let e := ZMod.chineseRemainder hcop
  have he_fst : ∀ x : ZMod (a * d), (e x).1 = f1 x := by
    intro x
    change ((ZMod.castHom (show a.lcm d ∣ a * d by simp [Nat.lcm_dvd_iff])
      (ZMod a × ZMod d) x).1) = f1 x
    rw [ZMod.castHom_apply]
    simp [f1, ZMod.castHom_apply]
  have he_snd : ∀ x : ZMod (a * d), (e x).2 = f2 x := by
    intro x
    change ((ZMod.castHom (show a.lcm d ∣ a * d by simp [Nat.lcm_dvd_iff])
      (ZMod a × ZMod d) x).2) = f2 x
    rw [ZMod.castHom_apply]
    simp [f2, ZMod.castHom_apply]
  constructor
  · rintro ⟨vs, hvs⟩
    have h1 : addGroupPlay G vs (f1 ∘ lam) = 0 := by
      rw [addGroupPlay_map G f1, hvs]
      ext _; exact map_zero f1
    have h2 : addGroupPlay G vs (f2 ∘ lam) = 0 := by
      rw [addGroupPlay_map G f2, hvs]
      ext _; exact map_zero f2
    exact ⟨(isAddGroupWinnable_zmod_odd_iff G hd _).mp ⟨vs, h2⟩, ⟨vs, h1⟩⟩
  · rintro ⟨h2zero, ⟨vs, hvs1⟩⟩
    refine ⟨vs, ?_⟩
    ext w
    apply e.injective
    change e (addGroupPlay G vs lam w) = e 0
    rw [map_zero, Prod.ext_iff]
    constructor
    · change (e (addGroupPlay G vs lam w)).1 = 0
      rw [he_fst]
      exact congrFun ((addGroupPlay_map G f1 vs lam).symm.trans hvs1) w
    · change (e (addGroupPlay G vs lam w)).2 = 0
      rw [he_snd]
      have h2play : addGroupPlay G vs (f2 ∘ lam) = 0 := by
        change addGroupPlay G vs (ZMod.castHom (dvd_mul_left d a) (ZMod d) ∘ lam) = 0
        rw [h2zero, addGroupPlay_zero]
      exact congrFun ((addGroupPlay_map G f2 vs lam).symm.trans h2play) w

/-- Explicit bijection between `ZMod (a * d)`-winnable labelings of `G` and `ZMod a`-winnable
labelings of `G` whenever `Nat.Coprime a d` and `Odd d`. -/
@[expose] noncomputable def zmodMulWinnableEquiv {a d : ℕ} (hcop : Nat.Coprime a d)
    (hd : Odd d) :
    { lam : V → ZMod (a * d) // IsAddGroupWinnable G lam } ≃
      { μ : V → ZMod a // IsAddGroupWinnable G μ } where
  toFun lam :=
    ⟨ZMod.castHom (dvd_mul_right a d) (ZMod a) ∘ lam.1,
      ((isAddGroupWinnable_zmod_mul_iff_of_coprime_odd G hcop hd lam.1).mp lam.2).2⟩
  invFun μ :=
    ⟨fun v ↦ (ZMod.chineseRemainder hcop).symm (μ.1 v, 0), by
      rw [isAddGroupWinnable_zmod_mul_iff_of_coprime_odd G hcop hd]
      have hfst : ZMod.castHom (dvd_mul_right a d) (ZMod a) ∘
          (fun v ↦ (ZMod.chineseRemainder hcop).symm (μ.1 v, 0)) = μ.1 := by
        ext v
        have h1 := congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (μ.1 v, 0))
        simpa [ZMod.chineseRemainder, ZMod.castHom_apply] using h1
      have hsnd : ZMod.castHom (dvd_mul_left d a) (ZMod d) ∘
          (fun v ↦ (ZMod.chineseRemainder hcop).symm (μ.1 v, 0)) = 0 := by
        ext v
        have h2 := congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply (μ.1 v, 0))
        simpa [ZMod.chineseRemainder, ZMod.castHom_apply] using h2
      exact ⟨hsnd, hfst.symm ▸ μ.2⟩⟩
  left_inv lam := by
    ext v
    have h2 : ZMod.castHom (dvd_mul_left d a) (ZMod d) (lam.1 v) = 0 :=
      congrFun ((isAddGroupWinnable_zmod_mul_iff_of_coprime_odd G hcop hd lam.1).mp lam.2).1 v
    have heq : (ZMod.chineseRemainder hcop) (lam.1 v) =
        (ZMod.castHom (dvd_mul_right a d) (ZMod a) (lam.1 v), 0) := by
      ext
      · simp [ZMod.chineseRemainder, ZMod.castHom_apply]
      · simpa [ZMod.chineseRemainder, ZMod.castHom_apply] using h2
    calc
      (ZMod.chineseRemainder hcop).symm
          (ZMod.castHom (dvd_mul_right a d) (ZMod a) (lam.1 v), 0)
        = (ZMod.chineseRemainder hcop).symm ((ZMod.chineseRemainder hcop) (lam.1 v)) := by
            rw [← heq]
      _ = lam.1 v := (ZMod.chineseRemainder hcop).symm_apply_apply _
  right_inv μ := by
    ext v
    have h1 := congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (μ.1 v, 0))
    simpa [ZMod.chineseRemainder, ZMod.castHom_apply] using h1

@[simp]
theorem zmodMulWinnableEquiv_apply_coe {a d : ℕ} (hcop : Nat.Coprime a d) (hd : Odd d)
    (lam : { lam : V → ZMod (a * d) // IsAddGroupWinnable G lam }) (v : V) :
    (zmodMulWinnableEquiv G hcop hd lam).1 v =
      ZMod.castHom (dvd_mul_right a d) (ZMod a) (lam.1 v) :=
  rfl

@[simp]
theorem zmodMulWinnableEquiv_symm_apply_coe {a d : ℕ} (hcop : Nat.Coprime a d) (hd : Odd d)
    (μ : { μ : V → ZMod a // IsAddGroupWinnable G μ }) (v : V) :
    ((zmodMulWinnableEquiv G hcop hd).symm μ).1 v =
      (ZMod.chineseRemainder hcop).symm (μ.1 v, 0) :=
  rfl

end CRTSplitting

section Witnesses

/-- The `1`-vertex path graph `pathGraph 1` is `ZMod 2`-always winnable. -/
theorem isAddGroupAlwaysWinnable_pathGraph_one_zmod_two :
    IsAddGroupAlwaysWinnable (pathGraph 1) (ZMod 2) := by
  intro lam
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (lam 0) with h | h
  · refine ⟨[], ?_⟩
    ext i; fin_cases i; exact h
  · refine ⟨[0], ?_⟩
    ext i; fin_cases i
    simp only [addGroupPlay_cons, addGroupPlay_nil, addGroupToggle_apply_self, h, Fin.isValue,
      Fin.zero_eta, Pi.zero_apply]
    decide

/-- The `1`-vertex path graph `pathGraph 1` is not `ZMod 3`-always winnable. -/
theorem not_isAddGroupAlwaysWinnable_pathGraph_one_zmod_three :
    ¬ IsAddGroupAlwaysWinnable (pathGraph 1) (ZMod 3) := by
  intro h
  have hodd : Odd 3 := by decide
  have h0 := (isAddGroupWinnable_zmod_odd_iff (pathGraph 1) hodd
    (fun _ : Fin 1 ↦ (1 : ZMod 3))).mp (h (fun _ ↦ 1))
  have h1 : (1 : ZMod 3) = 0 := congrFun h0 0
  exact absurd h1 (by decide)

end Witnesses

end PaperLib.SimpleGraph
