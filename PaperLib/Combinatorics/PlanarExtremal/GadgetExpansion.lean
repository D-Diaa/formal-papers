module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.SigmaCongr
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Expanded Plane Graphs and Outer-Face Port Assignments for Gadget Substitution

Defines outer-face port assignments `SimpleGraph.OuterFacePorts` on families of plane gadgets
compatible with a base `SimpleGraph.PlanarRotation`, constructs them automatically from
triangular faces on `{2, 3}`-degree base graphs (`SimpleGraph.OuterFacePorts.ofTriangularFace`),
builds the expanded graph `SimpleGraph.gadgetExpGraph` on `Σ v, W v` with connector edges between
paired ports, equips it with an explicit genus-zero `SimpleGraph.PlanarRotation`
(`SimpleGraph.gadgetExpPlanarRotation`), and proves connectivity and map-planarity
(`SimpleGraph.connected_gadgetExpGraph`, `SimpleGraph.isMapPlanar_gadgetExpGraph`).

## Main declarations

* `SimpleGraph.OuterFacePorts`, `SimpleGraph.OuterFacePorts.port_fst_ne_of_ne`,
  `SimpleGraph.OuterFacePorts.port_inj`, `SimpleGraph.OuterFacePorts.ofTriangularFace`:
  outer-face port assignments on plane gadgets and automatic construction from a triangular face
  when all base vertices have degree `2` or `3`.
* `SimpleGraph.gadgetExpGraph`, `SimpleGraph.gadgetExpGraph_adj`,
  `SimpleGraph.gadgetExpGraph_adj_mk_same`, `SimpleGraph.gadgetExpGraph_adj_port`:
  disjoint-union-plus-connectors expanded graph on `Σ v, W v`.
* `SimpleGraph.gadgetExpDartEquiv`, `SimpleGraph.gadgetExpPlanarRotation`,
  `SimpleGraph.connected_gadgetExpGraph`, `SimpleGraph.isMapPlanar_gadgetExpGraph`:
  dart decomposition, explicit genus-zero planar rotation system, connectivity, and map-planarity
  of `SimpleGraph.gadgetExpGraph`.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

section OuterFacePorts

variable {V : Type*} {G : SimpleGraph V} {P : PlanarRotation G}
variable {W : V → Type*} {B : ∀ v : V, SimpleGraph (W v)} {PB : ∀ v : V, PlanarRotation (B v)}

/-- An assignment of outer-face port darts on a family of plane gadgets `B v` compatible with a
planar rotation system `P` on the base graph `G`.

At each vertex `v` of `G`, the reversed port darts `(port d).symm` for outgoing darts `d` at `v`
lie on a common face of `PB v` (the outer face of `B v`), have pairwise distinct port vertices
`(port d).fst`, and appear along that face in the cyclic order of `P.rot` around `v`: walking
from `(port d).symm` by `(PB v).facePerm` reaches `(PB v).facePerm⁻¹ ((port (P.rot d)).symm)`
in `arcLen d` steps without passing through any other port predecessor. -/
structure OuterFacePorts (G : SimpleGraph V) (P : PlanarRotation G)
    (W : V → Type*) (B : ∀ v : V, SimpleGraph (W v)) (PB : ∀ v : V, PlanarRotation (B v)) where
  /-- Outgoing dart in the gadget `B d.fst` marking the port vertex `(port d).fst` and the
  insertion slot for the connector dart `d`. -/
  port : ∀ d : G.Dart, (B d.fst).Dart
  /-- Distinct outgoing darts at the same base vertex `v` use distinct port vertices in `B v`. -/
  port_fst_inj : ∀ {d₁ d₂ : G.Dart},
    (⟨d₁.fst, (port d₁).fst⟩ : Σ v : V, W v) = ⟨d₂.fst, (port d₂).fst⟩ → d₁ = d₂
  /-- Number of `(PB d.fst).facePerm`-steps along the outer face from `(port d).symm` to the
  predecessor of `(port (P.rot d)).symm`. -/
  arcLen : G.Dart → ℕ
  /-- Stepping `arcLen d + 1` times along `(PB d.fst).facePerm` from `(port d).symm` lands at
  `(port (P.rot d)).symm`. -/
  facePerm_pow_arcLen : ∀ d : G.Dart,
    (⟨d.fst, ((PB d.fst).facePerm ^ (arcLen d + 1)) (port d).symm⟩ : Σ v : V, (B v).Dart) =
      ⟨(P.rot d).fst, (port (P.rot d)).symm⟩
  /-- No intermediate step `k < arcLen d` along the arc lands at a reversed port dart. -/
  arc_disjoint : ∀ (d : G.Dart) (k : ℕ), k < arcLen d → ∀ (d' : G.Dart),
    (⟨d.fst, ((PB d.fst).facePerm ^ (k + 1)) (port d).symm⟩ : Σ v : V, (B v).Dart) ≠
      ⟨d'.fst, (port d').symm⟩
  /-- Every vertex `v` of `G` has an outgoing dart (no isolated vertices). -/
  exists_dart : ∀ v : V, ∃ d : G.Dart, d.fst = v
  /-- Every dart on the outer face of `B d₀.fst` lies on one of the port arcs at `d₀.fst`. -/
  mem_outerFace_arc : ∀ {d₀ : G.Dart} {b : (B d₀.fst).Dart},
    (PB d₀.fst).facePerm.SameCycle (port d₀).symm b →
    ∃ (d : G.Dart) (k : ℕ), k ≤ arcLen d ∧
      (⟨d.fst, ((PB d.fst).facePerm ^ k) (port d).symm⟩ : Σ v : V, (B v).Dart) = ⟨d₀.fst, b⟩

/-- Distinct outgoing darts of `G` map to distinct port vertices in `Σ v, W v`. -/
theorem OuterFacePorts.port_fst_ne_of_ne (O : OuterFacePorts G P W B PB)
    {d₁ d₂ : G.Dart} (hne : d₁ ≠ d₂) :
    (⟨d₁.fst, (O.port d₁).fst⟩ : Σ v : V, W v) ≠ ⟨d₂.fst, (O.port d₂).fst⟩ :=
  fun heq ↦ hne (O.port_fst_inj heq)

/-- Distinct outgoing darts of `G` map to distinct port darts in `Σ v, (B v).Dart`. -/
theorem OuterFacePorts.port_inj (O : OuterFacePorts G P W B PB)
    {d₁ d₂ : G.Dart}
    (heq : (⟨d₁.fst, O.port d₁⟩ : Σ v : V, (B v).Dart) = ⟨d₂.fst, O.port d₂⟩) : d₁ = d₂ :=
  O.port_fst_inj (congrArg (fun x : Σ v : V, (B v).Dart ↦ (⟨x.1, x.2.fst⟩ : Σ v, W v)) heq)

private lemma rot_pow_card_neighborFinset [Fintype V] [DecidableRel G.Adj]
    (P : PlanarRotation G) (d : G.Dart) :
    (P.rot ^ G.degree d.fst) d = d ∧
      ∀ k : ℕ, 0 < k → k < G.degree d.fst → (P.rot ^ k) d ≠ d := by
  classical
  have hper : d ∈ Function.periodicPts P.rot := P.rot.injective.mem_periodicPts d
  set m := Function.minimalPeriod P.rot d
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let e : {x : G.Dart // x.fst = d.fst} ≃ G.neighborSet d.fst :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.snd, hx ▸ x.adj⟩
      invFun := fun y ↦ ⟨⟨(d.fst, y.1), y.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ha⟩ ↦ by cases ha; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hS_card : Fintype.card {x : G.Dart // x.fst = d.fst} = G.degree d.fst := by
    rw [Fintype.card_congr e, ← Set.toFinset_card]; congr 1
  have hm_eq : m = Fintype.card {x : G.Dart // x.fst = d.fst} := by
    let f : Fin m → {x : G.Dart // x.fst = d.fst} :=
      fun i ↦ ⟨(P.rot ^ i.1) d, by simpa only [zpow_natCast] using P.fst_rot_zpow i.1 d⟩
    have hf_bij : Function.Bijective f := ⟨
      fun i j hij ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
        (by simpa only [f, Perm.coe_pow] using congrArg Subtype.val hij)),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨k, hk⟩ := (P.sameCycle_of_fst_eq d x hx.symm).exists_nat_pow_eq
        refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, Subtype.ext ?_⟩
        change (P.rot ^ (k % m)) d = x
        rw [← hk]
        simpa only [Perm.coe_pow] using Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d)⟩
    simpa only [Fintype.card_fin] using Fintype.card_of_bijective hf_bij
  have hm_deg : m = G.degree d.fst := hm_eq.trans hS_card
  refine ⟨by rw [← hm_deg]; simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod,
    fun k hk0 hklt hfix ↦ ?_⟩
  have hper_k : Function.IsPeriodicPt P.rot k d := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hfix
  have hle := hper_k.minimalPeriod_le hk0
  omega

private lemma perm_zpow_eq_nat_mod {α : Type*} {σ : Perm α} {x : α} {n : ℕ}
    (hn : 0 < n) (hfix : (σ ^ n) x = x) (k : ℤ) :
    (σ ^ k) x = (σ ^ (k % (n : ℤ)).toNat) x := by
  have hmul : ∀ q : ℤ, (σ ^ ((n : ℤ) * q)) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show (n : ℤ) * (↑m + 1) = (n : ℤ) * ↑m + n by ring, zpow_add, Perm.mul_apply,
        zpow_natCast, hfix, ih]
    | pred m ih =>
      rw [show (n : ℤ) * (-↑m - 1) = (n : ℤ) * (-↑m) - n by ring, zpow_sub, Perm.mul_apply]
      have hinv : (σ ^ (n : ℤ))⁻¹ x = x :=
        (σ ^ (n : ℤ)).injective (by rw [Perm.inv_def, Equiv.apply_symm_apply, zpow_natCast, hfix])
      rw [hinv, ih]
  have hdiv : k = k % (n : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
    linarith [Int.emod_add_mul_ediv k (n : ℤ)]
  conv_lhs =>
    rw [hdiv, zpow_add, Perm.mul_apply, hmul,
      ← Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity)), zpow_natCast]

private lemma perm_pow_inj_lt {α : Type*} {σ : Perm α} {x : α} {n a b : ℕ}
    (hmin : ∀ k : ℕ, 0 < k → k < n → (σ ^ k) x ≠ x) (ha : a < n) (hb : b < n)
    (heq : (σ ^ a) x = (σ ^ b) x) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin (b - a) (by omega) (by omega) ((σ ^ a).injective
      (by rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), ← heq]))
  · exact hmin (a - b) (by omega) (by omega) ((σ ^ b).injective
      (by rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), heq]))

/-- Construct an `OuterFacePorts` assignment automatically whenever every vertex of `G` has
degree `2` or `3` and each gadget `B v` has a specified triangular face `d₀ v` whose third vertex
`((PB v).facePerm (d₀ v)).fst` is distinct from `(d₀ v).fst` and `(d₀ v).snd` (which are
automatically distinct by adjacency). -/
noncomputable def OuterFacePorts.ofTriangularFace
    [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3)
    (d₀ : ∀ v : V, (B v).Dart)
    (htri : ∀ v : V, ((PB v).facePerm ^ 3) (d₀ v) = d₀ v)
    (hne₂ : ∀ v : V, ((PB v).facePerm (d₀ v)).fst ≠ (d₀ v).fst)
    (hne₃ : ∀ v : V, ((PB v).facePerm (d₀ v)).fst ≠ (d₀ v).snd) :
    OuterFacePorts G P W B PB := by
  classical
  have hne₁ : ∀ v : V, (d₀ v).fst ≠ (d₀ v).snd := fun v ↦ (d₀ v).adj.ne
  have hex : ∀ v : V, ∃ d : G.Dart, d.fst = v := fun v ↦ by
    have hpos : 0 < G.degree v := by rcases hdeg v with h | h <;> omega
    rw [← G.card_neighborFinset_eq_degree] at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, rfl⟩
  let ref : ∀ v : V, G.Dart := fun v ↦ (hex v).choose
  have href : ∀ v : V, (ref v).fst = v := fun v ↦ (hex v).choose_spec
  let idx : G.Dart → ℕ := fun d ↦
    if d = ref d.fst then 0 else if d = P.rot (ref d.fst) then 1 else 2
  have href_deg : ∀ v : V, (P.rot ^ G.degree v) (ref v) = ref v ∧
      ∀ k : ℕ, 0 < k → k < G.degree v → (P.rot ^ k) (ref v) ≠ ref v := fun v ↦ by
    have h := rot_pow_card_neighborFinset P (ref v)
    rwa [href v] at h
  have hpow_eq : ∀ d : G.Dart, (P.rot ^ idx d) (ref d.fst) = d ∧ idx d < G.degree d.fst := by
    intro d
    obtain ⟨m, hm⟩ := (P.sameCycle_of_fst_eq (ref d.fst) d (href d.fst)).exists_nat_pow_eq
    have hgd : 0 < G.degree d.fst := by rcases hdeg d.fst with h | h <;> omega
    have hper : Function.IsPeriodicPt P.rot (G.degree d.fst) (ref d.fst) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact (href_deg d.fst).1
    have hmod : (P.rot ^ (m % G.degree d.fst)) (ref d.fst) = d :=
      (by simpa only [Perm.coe_pow] using hper.iterate_mod_apply m :
        (P.rot ^ (m % G.degree d.fst)) (ref d.fst) = (P.rot ^ m) (ref d.fst)).trans hm
    have hlt : m % G.degree d.fst < G.degree d.fst := Nat.mod_lt m hgd
    have hne01 : P.rot (ref d.fst) ≠ ref d.fst := by
      simpa only [pow_one] using
        (href_deg d.fst).2 1 (by omega) (by rcases hdeg d.fst with h | h <;> omega)
    have hcase0 : m % G.degree d.fst = 0 →
        (P.rot ^ idx d) (ref d.fst) = d ∧ idx d < G.degree d.fst := fun h0 ↦ by
      rw [h0, pow_zero, Perm.one_apply] at hmod
      have hidx : idx d = 0 := by dsimp only [idx]; exact ite_eq_left hmod.symm
      rw [hidx, pow_zero, Perm.one_apply]; exact ⟨hmod, by omega⟩
    have hcase1 : m % G.degree d.fst = 1 →
        (P.rot ^ idx d) (ref d.fst) = d ∧ idx d < G.degree d.fst := fun h1 ↦ by
      rw [h1, pow_one] at hmod
      have hidx : idx d = 1 := by
        dsimp only [idx]
        rw [ite_eq_right (fun heq ↦ hne01 (hmod.trans heq)), ite_eq_left hmod.symm]
      rw [hidx, pow_one]; exact ⟨hmod, by omega⟩
    rcases hdeg d.fst with hd2 | hd3
    · have : m % G.degree d.fst = 0 ∨ m % G.degree d.fst = 1 := by omega
      exact this.elim hcase0 hcase1
    · have : m % G.degree d.fst = 0 ∨ m % G.degree d.fst = 1 ∨ m % G.degree d.fst = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact hcase0 h0
      · exact hcase1 h1
      · rw [h2] at hmod
        have hne20 : (P.rot ^ 2) (ref d.fst) ≠ ref d.fst :=
          (href_deg d.fst).2 2 (by omega) (by omega)
        have hne21 : (P.rot ^ 2) (ref d.fst) ≠ P.rot (ref d.fst) := fun heq ↦
          hne01 (P.rot.injective (by simpa only [pow_two, Perm.mul_apply] using heq))
        have hidx : idx d = 2 := by
          dsimp only [idx]
          rw [ite_eq_right (fun heq ↦ hne20 (hmod.trans heq)),
            ite_eq_right (fun heq ↦ hne21 (hmod.trans heq))]
        rw [hidx]; exact ⟨hmod, by omega⟩
  have hidx_rot : ∀ d : G.Dart, idx (P.rot d) = (idx d + 1) % G.degree d.fst := by
    intro d
    have hfst : (P.rot d).fst = d.fst := P.fst_rot d
    have h1 := hpow_eq d; have h2 := hpow_eq (P.rot d)
    have hper : Function.IsPeriodicPt P.rot (G.degree d.fst) (ref d.fst) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact (href_deg d.fst).1
    have hmod_step : (P.rot ^ ((idx d + 1) % G.degree d.fst)) (ref d.fst) = P.rot d := by
      have hiter : (P.rot ^ ((idx d + 1) % G.degree d.fst)) (ref d.fst) =
          (P.rot ^ (idx d + 1)) (ref d.fst) := by
        simpa only [Perm.coe_pow] using hper.iterate_mod_apply (idx d + 1)
      exact hiter.trans (by rw [pow_succ', Perm.mul_apply, h1.1])
    refine perm_pow_inj_lt (href_deg d.fst).2
      (by have := h2.2; rwa [hfst] at this)
      (Nat.mod_lt _ (by rcases hdeg d.fst with h | h <;> omega)) ?_
    rw [hmod_step]; have := h2.1; rwa [hfst] at this
  let fdart : ∀ (v : V), ℕ → (B v).Dart := fun v k ↦ ((PB v).facePerm ^ k) (d₀ v)
  have hfdart_snd_ne : ∀ (v : V) {i j : ℕ}, i < 3 → j < 3 → i ≠ j →
      (fdart v i).snd ≠ (fdart v j).snd := by
    intro v i j hi hj hij
    have hs0 : (fdart v 0).snd = (d₀ v).snd := rfl
    have hs1 : (fdart v 1).snd = (d₀ v).fst := (PB v).facePerm_snd (d₀ v)
    have hs2 : (fdart v 2).snd = ((PB v).facePerm (d₀ v)).fst :=
      (PB v).facePerm_snd ((PB v).facePerm (d₀ v))
    interval_cases i <;> interval_cases j <;> simp_all [Ne.symm]
  have hfdart_mod : ∀ (v : V) (k : ℕ), fdart v (k % 3) = fdart v k := fun v k ↦ by
    have hper : Function.IsPeriodicPt (PB v).facePerm 3 (d₀ v) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact htri v
    simpa only [fdart, Perm.coe_pow] using hper.iterate_mod_apply k
  let portFn : ∀ d : G.Dart, (B d.fst).Dart := fun d ↦ (fdart d.fst (idx d)).symm
  let arcLenFn : G.Dart → ℕ := fun d ↦ if G.degree d.fst = 2 ∧ idx d = 1 then 1 else 0
  refine
    { port := portFn, arcLen := arcLenFn, exists_dart := hex
      port_fst_inj := fun {d₁ d₂} hpair ↦ ?_
      facePerm_pow_arcLen := fun d ↦ ?_
      arc_disjoint := fun d k hk d' heq ↦ ?_
      mem_outerFace_arc := fun {d₀g b} hsc ↦ ?_ }
  · have hfst : d₁.fst = d₂.fst := congrArg Sigma.fst hpair
    have h1 := hpow_eq d₁; have h2 := hpow_eq d₂
    have hi1 : idx d₁ < 3 := by rcases hdeg d₁.fst with h | h <;> omega
    have hi2 : idx d₂ < 3 := by rcases hdeg d₂.fst with h | h <;> omega
    have hsnd : (fdart d₁.fst (idx d₁)).snd = (fdart d₁.fst (idx d₂)).snd := by
      have heq_f : (⟨d₂.fst, (fdart d₂.fst (idx d₂)).snd⟩ : Σ v : V, W v) =
          ⟨d₁.fst, (fdart d₁.fst (idx d₂)).snd⟩ := by rw [hfst]
      exact eq_of_heq (Sigma.ext_iff.mp (hpair.trans heq_f)).2
    have hidx_eq : idx d₁ = idx d₂ := by
      by_contra hne; exact hfdart_snd_ne d₁.fst hi1 hi2 hne hsnd
    rw [← h1.1, ← h2.1, hfst, hidx_eq]
  · have hfst := P.fst_rot d; have h1 := hpow_eq d; have hr := hidx_rot d
    have hgoal : ((PB d.fst).facePerm ^ (arcLenFn d + 1)) (fdart d.fst (idx d)) =
        fdart d.fst (idx (P.rot d)) := by
      change ((PB d.fst).facePerm ^ (arcLenFn d + 1)) (((PB d.fst).facePerm ^ idx d) (d₀ d.fst)) =
        fdart d.fst (idx (P.rot d))
      rw [← Perm.mul_apply, ← pow_add, Nat.add_comm (arcLenFn d + 1) (idx d)]
      change fdart d.fst (idx d + (arcLenFn d + 1)) = fdart d.fst (idx (P.rot d))
      rw [← hfdart_mod d.fst (idx d + (arcLenFn d + 1)), hr]
      rcases hdeg d.fst with hd2 | hd3
      · rcases (by omega : idx d = 0 ∨ idx d = 1) with h | h <;> simp [arcLenFn, hd2, h]
      · rcases (by omega : idx d = 0 ∨ idx d = 1 ∨ idx d = 2) with h | h | h <;>
          simp [arcLenFn, hd3, h]
    have hsig : (⟨d.fst, fdart d.fst (idx (P.rot d))⟩ : Σ v : V, (B v).Dart) =
        ⟨(P.rot d).fst, fdart (P.rot d).fst (idx (P.rot d))⟩ := by rw [hfst]
    simpa only [portFn, Dart.symm_symm, hgoal] using hsig
  · have hcond : G.degree d.fst = 2 ∧ idx d = 1 ∧ k = 0 := by
      dsimp only [arcLenFn] at hk
      split_ifs at hk with hc
      · exact ⟨hc.1, hc.2, by omega⟩
      · omega
    rcases hcond with ⟨hd2, hi1, rfl⟩
    have hfst : d.fst = d'.fst := congrArg Sigma.fst heq
    have h1 : ((PB d.fst).facePerm ^ 1) (fdart d.fst 1) = fdart d.fst 2 := by
      change ((PB d.fst).facePerm ^ 1) (((PB d.fst).facePerm ^ 1) (d₀ d.fst)) = _
      rw [← Perm.mul_apply, ← pow_add]
    have hpair' : (⟨d.fst, fdart d.fst 2⟩ : Σ v : V, (B v).Dart) =
        ⟨d.fst, fdart d.fst (idx d')⟩ := by
      have heq1 : (⟨d.fst, fdart d.fst 2⟩ : Σ v : V, (B v).Dart) =
          ⟨d'.fst, fdart d'.fst (idx d')⟩ := by
        simpa only [portFn, Dart.symm_symm, hi1, h1] using heq
      exact heq1.trans (by rw [hfst])
    have hdart_eq : fdart d.fst 2 = fdart d.fst (idx d') := eq_of_heq (Sigma.ext_iff.mp hpair').2
    have hlt' : idx d' < 2 := by have := (hpow_eq d').2; rwa [← hfst, hd2] at this
    exact hfdart_snd_ne d.fst (by omega) (by omega) (by omega) (congrArg (·.snd) hdart_eq)
  · have hsc0 : (PB d₀g.fst).facePerm.SameCycle (d₀ d₀g.fst) b :=
      Perm.SameCycle.trans ⟨(idx d₀g : ℤ), by simp [portFn, fdart]⟩ hsc
    obtain ⟨m, rfl⟩ := hsc0
    rw [perm_zpow_eq_nat_mod (by omega) (htri d₀g.fst) m]
    simp only [Nat.cast_ofNat]
    have hdeg_v := hdeg d₀g.fst
    have hex_j : ∀ j : ℕ, j < G.degree d₀g.fst → ∃ d : G.Dart, d.fst = d₀g.fst ∧ idx d = j := by
      intro j hj
      let d := (P.rot ^ j) (ref d₀g.fst)
      have hd : d.fst = d₀g.fst := by
        simpa only [zpow_natCast, href d₀g.fst] using P.fst_rot_zpow (j : ℤ) (ref d₀g.fst)
      refine ⟨d, hd, perm_pow_inj_lt (href_deg d₀g.fst).2
        (by have := (hpow_eq d).2; rwa [hd] at this) hj
        (by have := (hpow_eq d).1; rwa [hd] at this)⟩
    have hm3 : (m % 3).toNat = 0 ∨ (m % 3).toNat = 1 ∨ (m % 3).toNat = 2 := by omega
    rcases hm3 with h0 | h1 | h2
    · obtain ⟨d, hd, hidx⟩ := hex_j 0 (by rcases hdeg_v with h | h <;> omega)
      refine ⟨d, 0, Nat.zero_le _, ?_⟩
      change _ = (⟨d₀g.fst, fdart d₀g.fst (m % 3).toNat⟩ : Σ v : V, (B v).Dart)
      simpa only [h0, portFn, Dart.symm_symm, hidx, pow_zero, Perm.one_apply] using
        (by rw [hd] : (⟨d.fst, fdart d.fst 0⟩ : Σ v : V, (B v).Dart) = ⟨d₀g.fst, fdart d₀g.fst 0⟩)
    · obtain ⟨d, hd, hidx⟩ := hex_j 1 (by rcases hdeg_v with h | h <;> omega)
      refine ⟨d, 0, Nat.zero_le _, ?_⟩
      change _ = (⟨d₀g.fst, fdart d₀g.fst (m % 3).toNat⟩ : Σ v : V, (B v).Dart)
      simpa only [h1, portFn, Dart.symm_symm, hidx, pow_zero, Perm.one_apply] using
        (by rw [hd] : (⟨d.fst, fdart d.fst 1⟩ : Σ v : V, (B v).Dart) = ⟨d₀g.fst, fdart d₀g.fst 1⟩)
    · rcases hdeg_v with hd2 | hd3
      · obtain ⟨d, hd, hidx⟩ := hex_j 1 (by omega)
        refine ⟨d, 1, by dsimp only [arcLenFn]; rw [hd, hd2, hidx]; simp, ?_⟩
        have hstep : ((PB d.fst).facePerm ^ 1) (fdart d.fst 1) = fdart d.fst 2 := by
          change ((PB d.fst).facePerm ^ 1) (((PB d.fst).facePerm ^ 1) (d₀ d.fst)) = _
          rw [← Perm.mul_apply, ← pow_add]
        change _ = (⟨d₀g.fst, fdart d₀g.fst (m % 3).toNat⟩ : Σ v : V, (B v).Dart)
        simpa only [h2, portFn, Dart.symm_symm, hidx, hstep] using
          (by rw [hd] : (⟨d.fst, fdart d.fst 2⟩ : Σ v : V, (B v).Dart) = ⟨d₀g.fst, fdart d₀g.fst 2⟩)
      · obtain ⟨d, hd, hidx⟩ := hex_j 2 (by omega)
        refine ⟨d, 0, Nat.zero_le _, ?_⟩
        change _ = (⟨d₀g.fst, fdart d₀g.fst (m % 3).toNat⟩ : Σ v : V, (B v).Dart)
        simpa only [h2, portFn, Dart.symm_symm, hidx, pow_zero, Perm.one_apply] using
          (by rw [hd] : (⟨d.fst, fdart d.fst 2⟩ : Σ v : V, (B v).Dart) = ⟨d₀g.fst, fdart d₀g.fst 2⟩)

end OuterFacePorts

section ExpandedGraph

variable {V : Type*} {G : SimpleGraph V} {P : PlanarRotation G}
variable {W : V → Type*} {B : ∀ v : V, SimpleGraph (W v)} {PB : ∀ v : V, PlanarRotation (B v)}

/-- The expanded graph $G^{\mathrm{exp}}$ on `Σ v : V, W v` obtained by taking the disjoint union
of the gadgets `B v` and adding one connector edge between `⟨d.fst, (O.port d).fst⟩` and
`⟨d.snd, (O.port d.symm).fst⟩` for each dart `d` of `G`. -/
@[expose]
def gadgetExpGraph (O : OuterFacePorts G P W B PB) : SimpleGraph (Σ v : V, W v) where
  Adj p q :=
    (∃ (v : V) (x y : W v), p = ⟨v, x⟩ ∧ q = ⟨v, y⟩ ∧ (B v).Adj x y) ∨
      (∃ d : G.Dart, p = ⟨d.fst, (O.port d).fst⟩ ∧ q = ⟨d.snd, (O.port d.symm).fst⟩)
  symm := ⟨fun _ _ hpq ↦ by
    rcases hpq with ⟨v, x, y, rfl, rfl, hxy⟩ | ⟨d, rfl, rfl⟩
    · exact Or.inl ⟨v, y, x, rfl, rfl, hxy.symm⟩
    · exact Or.inr ⟨d.symm, rfl, by
        have hss : d.symm.symm = d := Dart.symm_symm d
        exact congrArg (fun e : G.Dart ↦ (⟨e.fst, (O.port e).fst⟩ : Σ v : V, W v)) hss.symm⟩⟩
  loopless := ⟨fun p hp ↦ by
    rcases hp with ⟨v, x, y, h1, h2, hxy⟩ | ⟨d, h1, h2⟩
    · have hy : y = x := eq_of_heq (Sigma.ext_iff.mp (h2.symm.trans h1)).2
      exact (B v).loopless.irrefl x (hy ▸ hxy)
    · exact d.adj.ne (congrArg Sigma.fst (h1.symm.trans h2))⟩

/-- Definitional adjacency characterization for `SimpleGraph.gadgetExpGraph`. -/
@[grind =]
theorem gadgetExpGraph_adj (O : OuterFacePorts G P W B PB) (p q : Σ v : V, W v) :
    (gadgetExpGraph O).Adj p q ↔
      (∃ (v : V) (x y : W v), p = ⟨v, x⟩ ∧ q = ⟨v, y⟩ ∧ (B v).Adj x y) ∨
        (∃ d : G.Dart, p = ⟨d.fst, (O.port d).fst⟩ ∧ q = ⟨d.snd, (O.port d.symm).fst⟩) :=
  Iff.rfl

/-- Internal gadget adjacency inside `SimpleGraph.gadgetExpGraph`. -/
@[simp]
theorem gadgetExpGraph_adj_mk_same (O : OuterFacePorts G P W B PB) (v : V) (x y : W v) :
    (gadgetExpGraph O).Adj ⟨v, x⟩ ⟨v, y⟩ ↔ (B v).Adj x y := by
  constructor
  · rintro (⟨v', x', y', h1, h2, hadj⟩ | ⟨d, h1, h2⟩)
    · have hv : v = v' := congrArg Sigma.fst h1
      subst hv
      have hx : x = x' := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hy : y = y' := eq_of_heq (Sigma.ext_iff.mp h2).2
      rwa [hx, hy]
    · exfalso
      exact d.adj.ne ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))
  · exact fun hadj ↦ Or.inl ⟨v, x, y, rfl, rfl, hadj⟩

/-- Connector adjacency between paired port vertices in `SimpleGraph.gadgetExpGraph`. -/
theorem gadgetExpGraph_adj_port (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    (gadgetExpGraph O).Adj ⟨d.fst, (O.port d).fst⟩ ⟨d.snd, (O.port d.symm).fst⟩ :=
  Or.inr ⟨d, rfl, rfl⟩

/-- Explicit equivalence between darts of `SimpleGraph.gadgetExpGraph O` and the disjoint union
`(Σ v : V, (B v).Dart) ⊕ G.Dart` of internal gadget darts and base-graph connector darts. -/
noncomputable def gadgetExpDartEquiv (O : OuterFacePorts G P W B PB) :
    (gadgetExpGraph O).Dart ≃ (Σ v : V, (B v).Dart) ⊕ G.Dart := by
  classical
  let toFun : (gadgetExpGraph O).Dart → (Σ v : V, (B v).Dart) ⊕ G.Dart := fun e ↦
    if h : e.fst.1 = e.snd.1 then
      Sum.inl ⟨e.fst.1, ⟨(e.fst.2, h ▸ e.snd.2), by
        have hadj : (gadgetExpGraph O).Adj ⟨e.fst.1, e.fst.2⟩ ⟨e.fst.1, h ▸ e.snd.2⟩ := by
          have he2 : (⟨e.fst.1, h ▸ e.snd.2⟩ : Σ v : V, W v) = e.snd := by
            rcases e with ⟨⟨⟨v₁, x₁⟩, ⟨v₂, x₂⟩⟩, hadj⟩
            dsimp only at h ⊢
            subst h
            rfl
          rw [he2]
          exact e.adj
        exact (gadgetExpGraph_adj_mk_same O _ _ _).mp hadj⟩⟩
    else
      Sum.inr (by
        have hex : ∃ d : G.Dart, e.fst = ⟨d.fst, (O.port d).fst⟩ ∧
            e.snd = ⟨d.snd, (O.port d.symm).fst⟩ := by
          rcases e.adj with ⟨v, x, y, h1, h2, _⟩ | hconn
          · exfalso
            exact h ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm)
          · exact hconn
        exact hex.choose)
  let invFun : (Σ v : V, (B v).Dart) ⊕ G.Dart → (gadgetExpGraph O).Dart
    | Sum.inl ⟨v, b⟩ => ⟨(⟨v, b.fst⟩, ⟨v, b.snd⟩), (gadgetExpGraph_adj_mk_same O v _ _).mpr b.adj⟩
    | Sum.inr d => ⟨(⟨d.fst, (O.port d).fst⟩, ⟨d.snd, (O.port d.symm).fst⟩),
        gadgetExpGraph_adj_port O d⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun e ↦ ?_
      right_inv := fun s ↦ ?_ }
  · dsimp only [toFun]
    split_ifs with h
    · rcases e with ⟨⟨⟨v₁, x₁⟩, ⟨v₂, x₂⟩⟩, hadj⟩
      dsimp only at h ⊢
      subst h
      rfl
    · have hex : ∃ d : G.Dart, e.fst = ⟨d.fst, (O.port d).fst⟩ ∧
          e.snd = ⟨d.snd, (O.port d.symm).fst⟩ := by
        rcases e.adj with ⟨v, x, y, h1, h2, _⟩ | hconn
        · exact (h ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm)).elim
        · exact hconn
      obtain ⟨h1, h2⟩ := hex.choose_spec
      apply Dart.ext
      exact Prod.ext h1.symm h2.symm
  · rcases s with ⟨v, b⟩ | d
    · dsimp only [invFun, toFun]
      rw [dite_eq_left rfl]
    · dsimp only [invFun, toFun]
      have hne : d.fst ≠ d.snd := d.adj.ne
      rw [dite_eq_right hne]
      congr 1
      have hex : ∃ d' : G.Dart, (⟨d.fst, (O.port d).fst⟩ : Σ v : V, W v) =
            ⟨d'.fst, (O.port d').fst⟩ ∧
          (⟨d.snd, (O.port d.symm).fst⟩ : Σ v : V, W v) = ⟨d'.snd, (O.port d'.symm).fst⟩ :=
        ⟨d, rfl, rfl⟩
      have hspec := hex.choose_spec
      exact (O.port_fst_inj hspec.1).symm

/-- Inverse evaluation of `SimpleGraph.gadgetExpDartEquiv` on an internal gadget dart. -/
@[simp]
theorem gadgetExpDartEquiv_symm_inl (O : OuterFacePorts G P W B PB)
    (v : V) (b : (B v).Dart) :
    (gadgetExpDartEquiv O).symm (Sum.inl ⟨v, b⟩) =
      ⟨(⟨v, b.fst⟩, ⟨v, b.snd⟩), (gadgetExpGraph_adj_mk_same O v _ _).mpr b.adj⟩ := by
  rfl

/-- Inverse evaluation of `SimpleGraph.gadgetExpDartEquiv` on a connector dart. -/
@[simp]
theorem gadgetExpDartEquiv_symm_inr (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    (gadgetExpDartEquiv O).symm (Sum.inr d) =
      ⟨(⟨d.fst, (O.port d).fst⟩, ⟨d.snd, (O.port d.symm).fst⟩),
        gadgetExpGraph_adj_port O d⟩ := by
  rfl

/-- Forward evaluation of `SimpleGraph.gadgetExpDartEquiv` on an internal gadget dart. -/
@[simp]
theorem gadgetExpDartEquiv_inl (O : OuterFacePorts G P W B PB) (v : V) (b : (B v).Dart) :
    gadgetExpDartEquiv O
      ⟨(⟨v, b.fst⟩, ⟨v, b.snd⟩), (gadgetExpGraph_adj_mk_same O v _ _).mpr b.adj⟩ =
      Sum.inl ⟨v, b⟩ := by
  simpa only [gadgetExpDartEquiv_symm_inl] using
    (gadgetExpDartEquiv O).apply_symm_apply (Sum.inl ⟨v, b⟩)

/-- Forward evaluation of `SimpleGraph.gadgetExpDartEquiv` on a connector dart. -/
@[simp]
theorem gadgetExpDartEquiv_inr (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    gadgetExpDartEquiv O
      ⟨(⟨d.fst, (O.port d).fst⟩, ⟨d.snd, (O.port d.symm).fst⟩),
        gadgetExpGraph_adj_port O d⟩ = Sum.inr d := by
  simpa only [gadgetExpDartEquiv_symm_inr] using
    (gadgetExpDartEquiv O).apply_symm_apply (Sum.inr d)

private lemma finite_dart_of_finite {α : Type*} [Finite α] (H : SimpleGraph α) : Finite H.Dart :=
  Finite.of_injective (fun d : H.Dart ↦ d.toProd) (fun d₁ d₂ h ↦ Dart.ext d₁ d₂ h)

/-- The dart-reversal involution on `(Σ v, (B v).Dart) ⊕ G.Dart` corresponds to `dartRev` of
`SimpleGraph.gadgetExpGraph O` under `SimpleGraph.gadgetExpDartEquiv O`. -/
private lemma gadgetExpDartEquiv_permCongr_dartRev (O : OuterFacePorts G P W B PB) :
    (gadgetExpDartEquiv O).permCongr (dartRev (gadgetExpGraph O)) =
      Perm.sumCongr (Perm.sigmaCongrRight fun v ↦ dartRev (B v)) (dartRev G) := by
  ext s
  rcases s with ⟨v, b⟩ | d
  · simp only [Equiv.permCongr_apply, gadgetExpDartEquiv_symm_inl, dartRev_apply,
      Perm.sumCongr_apply, Sum.map_inl]
    have hsymm : (⟨(⟨v, b.fst⟩, ⟨v, b.snd⟩),
        (gadgetExpGraph_adj_mk_same O v _ _).mpr b.adj⟩ : (gadgetExpGraph O).Dart).symm =
        ⟨(⟨v, b.symm.fst⟩, ⟨v, b.symm.snd⟩),
          (gadgetExpGraph_adj_mk_same O v _ _).mpr b.symm.adj⟩ := rfl
    rw [hsymm, gadgetExpDartEquiv_inl]
    rfl
  · simp only [Equiv.permCongr_apply, gadgetExpDartEquiv_symm_inr, dartRev_apply,
      Perm.sumCongr_apply, Sum.map_inr]
    have hsymm : (⟨(⟨d.fst, (O.port d).fst⟩, ⟨d.snd, (O.port d.symm).fst⟩),
        gadgetExpGraph_adj_port O d⟩ : (gadgetExpGraph O).Dart).symm =
        ⟨(⟨d.symm.fst, (O.port d.symm).fst⟩, ⟨d.symm.snd, (O.port d.symm.symm).fst⟩),
          gadgetExpGraph_adj_port O d.symm⟩ := by
      apply Dart.ext
      apply Prod.ext
      · rfl
      · have hss : d.symm.symm = d := Dart.symm_symm d
        exact congrArg (fun e : G.Dart ↦ (⟨e.fst, (O.port e).fst⟩ : Σ v : V, W v)) hss.symm
    rw [hsymm, gadgetExpDartEquiv_inr]

/-- Product of disjoint transpositions swapping each port predecessor
`Sum.inl ⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩` with `Sum.inr d`. -/
private noncomputable def portSwapPerm (O : OuterFacePorts G P W B PB) :
    Perm ((Σ v : V, (B v).Dart) ⊕ G.Dart) := by
  classical
  let pred : G.Dart → (Σ v : V, (B v).Dart) :=
    fun d ↦ ⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩
  have hpred_inj : Function.Injective pred := fun d₁ d₂ h ↦ by
    have hfst : d₁.fst = d₂.fst := congrArg Sigma.fst h
    refine O.port_fst_inj (Sigma.ext hfst ?_)
    have hrot_fst : ∀ d : G.Dart,
        (⟨d.fst, ((PB d.fst).rot⁻¹ (O.port d)).fst⟩ : Σ v : V, W v) =
          ⟨d.fst, (O.port d).fst⟩ := fun d ↦ by
      rw [(PB d.fst).fst_rot_inv]
    have h1 := congrArg (fun x : Σ v : V, (B v).Dart ↦ (⟨x.1, x.2.fst⟩ : Σ v, W v)) h
    rw [hrot_fst d₁, hrot_fst d₂] at h1
    exact (Sigma.ext_iff.mp h1).2
  let f : (Σ v : V, (B v).Dart) ⊕ G.Dart → (Σ v : V, (B v).Dart) ⊕ G.Dart
    | Sum.inl x =>
        if h : ∃ d : G.Dart, pred d = x then Sum.inr h.choose else Sum.inl x
    | Sum.inr d => Sum.inl (pred d)
  have hf_inv : Function.Involutive f := by
    rintro (x | d)
    · dsimp only [f]
      split_ifs with h
      · exact congrArg Sum.inl h.choose_spec
      · dsimp only [f]; rw [dite_eq_right h]
    · dsimp only [f]
      have hex : ∃ d' : G.Dart, pred d' = pred d := ⟨d, rfl⟩
      rw [dite_eq_left hex]
      exact congrArg Sum.inr (hpred_inj hex.choose_spec)
  exact hf_inv.toPerm f

private lemma portSwapPerm_involutive (O : OuterFacePorts G P W B PB) :
    Function.Involutive (portSwapPerm O) := fun x ↦ by
  dsimp only [portSwapPerm]
  exact Function.Involutive.toPerm_involutive _ x

private lemma portSwapPerm_inr (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    portSwapPerm O (Sum.inr d) = Sum.inl ⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩ := rfl

private lemma portSwapPerm_inl_pred (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    portSwapPerm O (Sum.inl ⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩) = Sum.inr d := by
  have h := portSwapPerm_involutive O (Sum.inr d)
  rwa [portSwapPerm_inr] at h

private lemma portSwapPerm_inl_other (O : OuterFacePorts G P W B PB)
    {v : V} {b : (B v).Dart}
    (h : ∀ d : G.Dart, (⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩ : Σ u : V, (B u).Dart) ≠ ⟨v, b⟩) :
    portSwapPerm O (Sum.inl ⟨v, b⟩) = Sum.inl ⟨v, b⟩ := by
  dsimp only [portSwapPerm]
  exact dite_eq_right (by rintro ⟨d, hd⟩; exact h d hd)

/-- The rotation permutation on `(Σ v, (B v).Dart) ⊕ G.Dart` for `SimpleGraph.gadgetExpGraph O`,
splicing each connector dart `Sum.inr d` into `(PB d.fst).rot` immediately before
`Sum.inl ⟨d.fst, O.port d⟩`. -/
private noncomputable def gadgetExpRotSum (O : OuterFacePorts G P W B PB) :
    Perm ((Σ v : V, (B v).Dart) ⊕ G.Dart) :=
  Perm.sumCongr (Perm.sigmaCongrRight fun v ↦ (PB v).rot) (1 : Perm G.Dart) * portSwapPerm O

private lemma gadgetExpRotSum_inr (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    gadgetExpRotSum O (Sum.inr d) = Sum.inl ⟨d.fst, O.port d⟩ := by
  simp only [gadgetExpRotSum, Perm.mul_apply, portSwapPerm_inr, Perm.sumCongr_apply, Sum.map_inl]
  change Sum.inl (⟨d.fst, (PB d.fst).rot ((PB d.fst).rot⁻¹ (O.port d))⟩ :
      Σ u : V, (B u).Dart) = _
  rw [Perm.inv_def, Equiv.apply_symm_apply]

private lemma gadgetExpRotSum_inl_pred (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    gadgetExpRotSum O (Sum.inl ⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩) = Sum.inr d := by
  simp only [gadgetExpRotSum, Perm.mul_apply, portSwapPerm_inl_pred, Perm.sumCongr_apply,
    Sum.map_inr, Perm.one_apply]

private lemma gadgetExpRotSum_inl_other (O : OuterFacePorts G P W B PB)
    {v : V} {b : (B v).Dart}
    (h : ∀ d : G.Dart, (⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩ : Σ u : V, (B u).Dart) ≠ ⟨v, b⟩) :
    gadgetExpRotSum O (Sum.inl ⟨v, b⟩) = Sum.inl ⟨v, (PB v).rot b⟩ := by
  simp only [gadgetExpRotSum, Perm.mul_apply, portSwapPerm_inl_other O h, Perm.sumCongr_apply,
    Sum.map_inl]
  rfl

private lemma orbitCount_gadgetExpRotSum [Fintype V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB) :
    orbitCount (gadgetExpRotSum O) = ∑ v : V, orbitCount (PB v).rot := by
  classical
  have _ : Finite G.Dart := finite_dart_of_finite G
  have _ : ∀ v, Finite (B v).Dart := fun v ↦ finite_dart_of_finite (B v)
  let ρ₁ : Perm ((Σ v : V, (B v).Dart) ⊕ G.Dart) :=
    Perm.sumCongr (Perm.sigmaCongrRight fun v ↦ (PB v).rot) (1 : Perm G.Dart)
  let pred : G.Dart → (Σ v : V, (B v).Dart) :=
    fun d ↦ ⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩
  have hpred_inj : Function.Injective pred := fun d₁ d₂ h ↦ by
    have hfst : d₁.fst = d₂.fst := congrArg Sigma.fst h
    refine O.port_fst_inj (Sigma.ext hfst ?_)
    have hrot_fst : ∀ d : G.Dart,
        (⟨d.fst, ((PB d.fst).rot⁻¹ (O.port d)).fst⟩ : Σ v : V, W v) =
          ⟨d.fst, (O.port d).fst⟩ := fun d ↦ by
      rw [(PB d.fst).fst_rot_inv]
    have h1 := congrArg (fun x : Σ v : V, (B v).Dart ↦ (⟨x.1, x.2.fst⟩ : Σ v, W v)) h
    rw [hrot_fst d₁, hrot_fst d₂] at h1
    exact (Sigma.ext_iff.mp h1).2
  let l : List G.Dart := (Finset.univ : Finset G.Dart).toList
  have hl_nodup : l.Nodup := Finset.nodup_toList _
  have hl_mem : ∀ d : G.Dart, d ∈ l := fun d ↦ Finset.mem_toList.mpr (Finset.mem_univ d)
  let factors : List (((Σ v : V, (B v).Dart) ⊕ G.Dart) × ((Σ v : V, (B v).Dart) ⊕ G.Dart)) :=
    l.map (fun d ↦ (Sum.inl (pred d), Sum.inr d))
  have hprod_apply : ∀ (ds : List G.Dart), ds.Nodup →
      ∀ x : (Σ v : V, (B v).Dart) ⊕ G.Dart,
        (ds.map (fun d ↦ Equiv.swap (Sum.inl (pred d)) (Sum.inr d))).prod x =
          match x with
          | Sum.inr d => if d ∈ ds then Sum.inl (pred d) else Sum.inr d
          | Sum.inl y => if h : ∃ d ∈ ds, pred d = y then Sum.inr h.choose else Sum.inl y := by
    intro ds hnd
    induction ds with
    | nil =>
      intro x
      cases x <;> simp
    | cons d₀ ds ih =>
      rcases List.nodup_cons.mp hnd with ⟨hd₀, hnd'⟩
      intro x
      rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih hnd']
      rcases x with y | d
      · dsimp only
        by_cases htail : ∃ d ∈ ds, pred d = y
        · rw [dite_eq_left htail]
          have hchoose_mem : htail.choose ∈ ds := htail.choose_spec.1
          have hne_d0 : htail.choose ≠ d₀ := fun heq ↦ hd₀ (heq ▸ hchoose_mem)
          rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne_d0])]
          have hall : ∃ d ∈ d₀ :: ds, pred d = y :=
            ⟨htail.choose, List.mem_cons_of_mem _ hchoose_mem, htail.choose_spec.2⟩
          rw [dite_eq_left hall]
          congr 1
          exact hpred_inj (htail.choose_spec.2.trans hall.choose_spec.2.symm)
        · rw [dite_eq_right htail]
          by_cases heq : pred d₀ = y
          · subst heq
            rw [Equiv.swap_apply_left]
            have hall : ∃ d ∈ d₀ :: ds, pred d = pred d₀ := ⟨d₀, List.mem_cons_self .., rfl⟩
            rw [dite_eq_left hall]
            congr 1
            exact (hpred_inj hall.choose_spec.2).symm
          · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm heq]) (by simp)]
            have hall : ¬ ∃ d ∈ d₀ :: ds, pred d = y := by
              rintro ⟨d, hd, rfl⟩
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact heq rfl
              · exact htail ⟨d, hd', rfl⟩
            rw [dite_eq_right hall]
      · dsimp only
        by_cases hmem : d ∈ ds
        · rw [ite_eq_left hmem]
          have hne_pred : pred d ≠ pred d₀ := fun h ↦ hd₀ (hpred_inj h ▸ hmem)
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [hne_pred]) (by simp)]
          rw [ite_eq_left (List.mem_cons_of_mem _ hmem)]
        · rw [ite_eq_right hmem]
          by_cases heq : d = d₀
          · subst heq
            rw [Equiv.swap_apply_right, ite_eq_left (List.mem_cons_self ..)]
          · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [heq])]
            have hnot : d ∉ d₀ :: ds := by simp [heq, hmem]
            rw [ite_eq_right hnot]
  have hforest : ∀ (ds : List G.Dart), ds.Nodup →
      (ds.map (fun d ↦ (Sum.inl (pred d), Sum.inr d))).IsSwapForest := by
    intro ds hnd
    induction ds with
    | nil => simp
    | cons d₀ ds ih =>
      rcases List.nodup_cons.mp hnd with ⟨hd₀, hnd'⟩
      rw [List.map_cons, List.isSwapForest_cons]
      refine ⟨ih hnd', ?_, by simp⟩
      have hmap : ((ds.map (fun d ↦ (Sum.inl (pred d), Sum.inr d))).reverse.map
          (Function.uncurry Equiv.swap)) =
          ds.reverse.map (fun d ↦ Equiv.swap (Sum.inl (pred d)) (Sum.inr d)) := by
        rw [← List.map_reverse, List.map_map]; rfl
      rw [hmap, hprod_apply ds.reverse (List.nodup_reverse.mpr hnd')]
      dsimp only
      have hnot : d₀ ∉ ds.reverse := by simpa using hd₀
      rw [ite_eq_right hnot]
  have hswap_eq : portSwapPerm O =
      (factors.reverse.map (Function.uncurry Equiv.swap)).prod := by
    have hmap : (factors.reverse.map (Function.uncurry Equiv.swap)) =
        l.reverse.map (fun d ↦ Equiv.swap (Sum.inl (pred d)) (Sum.inr d)) := by
      rw [← List.map_reverse, List.map_map]; rfl
    rw [hmap]
    ext x
    rw [hprod_apply l.reverse (List.nodup_reverse.mpr hl_nodup)]
    rcases x with y | d
    · dsimp only
      by_cases hex : ∃ d : G.Dart, pred d = y
      · have hex' : ∃ d ∈ l.reverse, pred d = y := by
          obtain ⟨d, rfl⟩ := hex
          exact ⟨d, List.mem_reverse.mpr (hl_mem d), rfl⟩
        rw [dite_eq_left hex']
        set d' := hex'.choose
        have hch : pred d' = y := hex'.choose_spec.2
        rw [← hch]
        exact portSwapPerm_inl_pred O d'
      · have hno : ¬ ∃ d ∈ l.reverse, pred d = y := by
          rintro ⟨d, _, hd⟩; exact hex ⟨d, hd⟩
        rw [dite_eq_right hno]
        rcases y with ⟨v, b⟩
        exact portSwapPerm_inl_other O fun d hd ↦ hex ⟨d, hd⟩
    · dsimp only
      rw [ite_eq_left (List.mem_reverse.mpr (hl_mem d)), portSwapPerm_inr]
  have hcount := (hforest l hl_nodup).orbitCount_mul_add_length ρ₁ (by
    intro factor hf
    rcases List.mem_map.mp hf with ⟨d, _, rfl⟩
    rfl)
  change orbitCount (ρ₁ * (factors.reverse.map (Function.uncurry Equiv.swap)).prod) +
      factors.length = orbitCount ρ₁ at hcount
  rw [← hswap_eq] at hcount
  have hlen : factors.length = Nat.card G.Dart := by
    simp only [factors, l, List.length_map, Finset.length_toList, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hρ₁ : orbitCount ρ₁ = (∑ v : V, orbitCount (PB v).rot) + Nat.card G.Dart := by
    dsimp only [ρ₁]
    rw [Perm.orbitCount_sumCongr, Perm.orbitCount_sigmaCongrRight, orbitCount_one]
  change orbitCount (ρ₁ * portSwapPerm O) = _
  omega

/-- The face permutation on `(Σ v, (B v).Dart) ⊕ G.Dart` corresponding to
`dartRev (gadgetExpGraph O) * rot'`. -/
private noncomputable def gadgetExpFaceSum (O : OuterFacePorts G P W B PB) :
    Perm ((Σ v : V, (B v).Dart) ⊕ G.Dart) :=
  Perm.sumCongr (Perm.sigmaCongrRight fun v ↦ dartRev (B v)) (dartRev G) * gadgetExpRotSum O

private lemma gadgetExpFaceSum_inr (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    gadgetExpFaceSum O (Sum.inr d) = Sum.inl ⟨d.fst, (O.port d).symm⟩ := by
  simp only [gadgetExpFaceSum, Perm.mul_apply, gadgetExpRotSum_inr, Perm.sumCongr_apply,
    Sum.map_inl]
  rfl

private lemma facePerm_inv_port_symm (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    (PB d.fst).facePerm⁻¹ (O.port d).symm = (PB d.fst).rot⁻¹ (O.port d) := by
  apply (PB d.fst).facePerm.injective
  rw [Perm.inv_def, Equiv.apply_symm_apply, PlanarRotation.facePerm_apply,
    Perm.inv_def, Equiv.apply_symm_apply]

private lemma gadgetExpFaceSum_inl_pred (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    gadgetExpFaceSum O (Sum.inl ⟨d.fst, (PB d.fst).facePerm⁻¹ (O.port d).symm⟩) =
      Sum.inr d.symm := by
  rw [facePerm_inv_port_symm]
  simp only [gadgetExpFaceSum, Perm.mul_apply, gadgetExpRotSum_inl_pred, Perm.sumCongr_apply,
    Sum.map_inr, dartRev_apply]

private lemma gadgetExpFaceSum_inl_other (O : OuterFacePorts G P W B PB)
    {v : V} {b : (B v).Dart}
    (h : ∀ d : G.Dart, (⟨d.fst, (PB d.fst).facePerm⁻¹ (O.port d).symm⟩ :
        Σ u : V, (B u).Dart) ≠ ⟨v, b⟩) :
    gadgetExpFaceSum O (Sum.inl ⟨v, b⟩) = Sum.inl ⟨v, (PB v).facePerm b⟩ := by
  have h' : ∀ d : G.Dart, (⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩ :
      Σ u : V, (B u).Dart) ≠ ⟨v, b⟩ := fun d ↦ by
    rw [← facePerm_inv_port_symm]; exact h d
  simp only [gadgetExpFaceSum, Perm.mul_apply, gadgetExpRotSum_inl_other O h',
    Perm.sumCongr_apply, Sum.map_inl, PlanarRotation.facePerm_apply]
  rfl

/-- Stepping `k ≤ O.arcLen d` times along `gadgetExpFaceSum O` from
`Sum.inl ⟨d.fst, (O.port d).symm⟩` stays on the outer face arc of `B d.fst`. -/
private lemma gadgetExpFaceSum_pow_arc (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    ∀ k : ℕ, k ≤ O.arcLen d →
      ((gadgetExpFaceSum O) ^ k) (Sum.inl ⟨d.fst, (O.port d).symm⟩) =
        Sum.inl ⟨d.fst, ((PB d.fst).facePerm ^ k) (O.port d).symm⟩ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    have hnot : ∀ d' : G.Dart,
        (⟨d'.fst, (PB d'.fst).facePerm⁻¹ (O.port d').symm⟩ : Σ u : V, (B u).Dart) ≠
          ⟨d.fst, ((PB d.fst).facePerm ^ k) (O.port d).symm⟩ := by
      intro d' heq
      have happly := congrArg
        (fun x : Σ u : V, (B u).Dart ↦ (⟨x.1, (PB x.1).facePerm x.2⟩ : Σ u : V, (B u).Dart)) heq
      have hlhs : (⟨d'.fst, (PB d'.fst).facePerm ((PB d'.fst).facePerm⁻¹ (O.port d').symm)⟩ :
          Σ u : V, (B u).Dart) = ⟨d'.fst, (O.port d').symm⟩ := by
        congr 1; rw [Perm.inv_def, Equiv.apply_symm_apply]
      have hrhs : (⟨d.fst, (PB d.fst).facePerm (((PB d.fst).facePerm ^ k) (O.port d).symm)⟩ :
          Σ u : V, (B u).Dart) = ⟨d.fst, ((PB d.fst).facePerm ^ (k + 1)) (O.port d).symm⟩ := by
        rw [pow_succ', Perm.mul_apply]
      rw [hlhs, hrhs] at happly
      exact O.arc_disjoint d k (by omega) d' happly.symm
    rw [gadgetExpFaceSum_inl_other O hnot, pow_succ', Perm.mul_apply]

/-- Stepping `O.arcLen d + 2` times along `gadgetExpFaceSum O` from `Sum.inr d` lands at
`Sum.inr (P.facePerm d)`. -/
private lemma gadgetExpFaceSum_return (O : OuterFacePorts G P W B PB) (d : G.Dart) :
    ((gadgetExpFaceSum O) ^ (O.arcLen d + 2)) (Sum.inr d) = Sum.inr (P.facePerm d) := by
  have hstep1 : ((gadgetExpFaceSum O) ^ (O.arcLen d + 1)) (Sum.inr d) =
      Sum.inl ⟨d.fst, ((PB d.fst).facePerm ^ O.arcLen d) (O.port d).symm⟩ := by
    rw [pow_succ, Perm.mul_apply, gadgetExpFaceSum_inr,
      gadgetExpFaceSum_pow_arc O d (O.arcLen d) le_rfl]
  rw [pow_succ', Perm.mul_apply, hstep1]
  have hpred : (⟨d.fst, ((PB d.fst).facePerm ^ O.arcLen d) (O.port d).symm⟩ :
      Σ u : V, (B u).Dart) =
      ⟨(P.rot d).fst, (PB (P.rot d).fst).facePerm⁻¹ (O.port (P.rot d)).symm⟩ := by
    have hpow := O.facePerm_pow_arcLen d
    have hinv := congrArg
      (fun x : Σ u : V, (B u).Dart ↦ (⟨x.1, (PB x.1).facePerm⁻¹ x.2⟩ : Σ u : V, (B u).Dart)) hpow
    dsimp only at hinv
    have hlhs : (PB d.fst).facePerm⁻¹ (((PB d.fst).facePerm ^ (O.arcLen d + 1)) (O.port d).symm) =
        ((PB d.fst).facePerm ^ O.arcLen d) (O.port d).symm := by
      rw [pow_succ', Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    simpa only [hlhs] using hinv
  rw [hpred, gadgetExpFaceSum_inl_pred, PlanarRotation.facePerm_apply]

/-- Orbit count of `gadgetExpFaceSum O`: every inner face of each `B v` is preserved, while
the outer faces of the `B v` splice with `G.Dart` to form exactly `orbitCount P.facePerm`
orbits. -/
private lemma orbitCount_gadgetExpFaceSum [Fintype V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB) :
    orbitCount (gadgetExpFaceSum O) + Fintype.card V =
      (∑ v : V, orbitCount (PB v).facePerm) + orbitCount P.facePerm := by
  classical
  have _ : Finite G.Dart := finite_dart_of_finite G
  have _ : ∀ v, Finite (B v).Dart := fun v ↦ finite_dart_of_finite (B v)
  let φ := gadgetExpFaceSum O
  let ref : ∀ v : V, G.Dart := fun v ↦ (O.exists_dart v).choose
  have href : ∀ v : V, (ref v).fst = v := fun v ↦ (O.exists_dart v).choose_spec
  let outerFace : ∀ v : V, Quotient (SameCycle.setoid (PB v).facePerm) :=
    fun v ↦ Quotient.mk _ (href v ▸ (O.port (ref v)).symm)
  have houter_mk : ∀ v : V,
      (⟨(ref v).fst, Quotient.mk (SameCycle.setoid (PB (ref v).fst).facePerm)
          (O.port (ref v)).symm⟩ :
        Σ u : V, Quotient (SameCycle.setoid (PB u).facePerm)) = ⟨v, outerFace v⟩ := by
    intro v
    dsimp only [outerFace]
    have hEq : ∀ {u : V} (r : G.Dart) (h : r.fst = u),
        (⟨r.fst, Quotient.mk (SameCycle.setoid (PB r.fst).facePerm) (O.port r).symm⟩ :
          Σ w : V, Quotient (SameCycle.setoid (PB w).facePerm)) =
        ⟨u, Quotient.mk _ (h ▸ (O.port r).symm)⟩ := by
      rintro u r rfl; rfl
    exact hEq (ref v) (href v)
  have hport_outer : ∀ (d : G.Dart),
      (⟨d.fst, Quotient.mk (SameCycle.setoid (PB d.fst).facePerm) (O.port d).symm⟩ :
        Σ v : V, Quotient (SameCycle.setoid (PB v).facePerm)) = ⟨d.fst, outerFace d.fst⟩ := by
    intro d
    have hsc_rot : ∀ (k : ℕ) (d₀ : G.Dart),
        (⟨d₀.fst, Quotient.mk (SameCycle.setoid (PB d₀.fst).facePerm) (O.port d₀).symm⟩ :
          Σ v : V, Quotient (SameCycle.setoid (PB v).facePerm)) =
        ⟨((P.rot ^ k) d₀).fst, Quotient.mk _ (O.port ((P.rot ^ k) d₀)).symm⟩ := by
      intro k
      induction k with
      | zero => intro d₀; rw [pow_zero, Perm.one_apply]
      | succ k ih =>
        intro d₀
        refine (ih d₀).trans ?_
        set d₁ := (P.rot ^ k) d₀
        have hstep : (P.rot ^ (k + 1)) d₀ = P.rot d₁ := by rw [pow_succ', Perm.mul_apply]
        rw [hstep]
        have h1 := O.facePerm_pow_arcLen d₁
        have hq : (⟨d₁.fst, Quotient.mk (SameCycle.setoid (PB d₁.fst).facePerm)
            (((PB d₁.fst).facePerm ^ (O.arcLen d₁ + 1)) (O.port d₁).symm)⟩ :
            Σ v : V, Quotient (SameCycle.setoid (PB v).facePerm)) =
          ⟨(P.rot d₁).fst, Quotient.mk _ (O.port (P.rot d₁)).symm⟩ :=
          congrArg (fun x : Σ v : V, (B v).Dart ↦
            (⟨x.1, Quotient.mk (SameCycle.setoid (PB x.1).facePerm) x.2⟩ :
              Σ v : V, Quotient (SameCycle.setoid (PB v).facePerm))) h1
        refine Eq.trans ?_ hq
        congr 1
        exact Quotient.sound ⟨((O.arcLen d₁ + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    obtain ⟨m, hm⟩ := (P.sameCycle_of_fst_eq (ref d.fst) d (href d.fst)).exists_nat_pow_eq
    have h1 := hsc_rot m (ref d.fst)
    rw [hm] at h1
    exact h1.symm.trans (houter_mk d.fst)
  let Inner := {x : Σ v : V, Quotient (SameCycle.setoid (PB v).facePerm) // x.2 ≠ outerFace x.1}
  have hinner_step : ∀ {v : V} {b : (B v).Dart},
      Quotient.mk (SameCycle.setoid (PB v).facePerm) b ≠ outerFace v →
      φ (Sum.inl ⟨v, b⟩) = Sum.inl ⟨v, (PB v).facePerm b⟩ := by
    intro v b hne
    refine gadgetExpFaceSum_inl_other O fun d heq ↦ hne ?_
    have hfst : d.fst = v := congrArg Sigma.fst heq
    have hq1 : (⟨d.fst, Quotient.mk (SameCycle.setoid (PB d.fst).facePerm)
        ((PB d.fst).facePerm⁻¹ (O.port d).symm)⟩ :
        Σ u : V, Quotient (SameCycle.setoid (PB u).facePerm)) =
      ⟨v, Quotient.mk _ b⟩ :=
      congrArg (fun x : Σ u : V, (B u).Dart ↦
        (⟨x.1, Quotient.mk (SameCycle.setoid (PB x.1).facePerm) x.2⟩ :
          Σ u : V, Quotient (SameCycle.setoid (PB u).facePerm))) heq
    have hq2 : Quotient.mk (SameCycle.setoid (PB d.fst).facePerm)
        ((PB d.fst).facePerm⁻¹ (O.port d).symm) =
        Quotient.mk (SameCycle.setoid (PB d.fst).facePerm) (O.port d).symm :=
      Quotient.sound ⟨1, by simp [Perm.inv_def]⟩
    have hq3 : (⟨d.fst, outerFace d.fst⟩ :
        Σ u : V, Quotient (SameCycle.setoid (PB u).facePerm)) = ⟨v, Quotient.mk _ b⟩ := by
      rw [← hport_outer d, ← hq2, hq1]
    have hq4 : (⟨v, outerFace v⟩ :
        Σ u : V, Quotient (SameCycle.setoid (PB u).facePerm)) = ⟨v, Quotient.mk _ b⟩ := by
      rwa [hfst] at hq3
    exact (eq_of_heq (Sigma.ext_iff.mp hq4).2).symm
  have hinner_zpow : ∀ {v : V} {b : (B v).Dart},
      Quotient.mk (SameCycle.setoid (PB v).facePerm) b ≠ outerFace v →
      ∀ k : ℤ, (φ ^ k) (Sum.inl ⟨v, b⟩) = Sum.inl ⟨v, ((PB v).facePerm ^ k) b⟩ := by
    intro v b hne k
    have hne_z : ∀ m : ℤ,
        Quotient.mk (SameCycle.setoid (PB v).facePerm) (((PB v).facePerm ^ m) b) ≠ outerFace v := by
      intro m heq
      apply hne
      rw [← heq]
      exact Quotient.sound ⟨m, rfl⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have hz1 : (φ ^ ((m : ℤ) + 1)) (Sum.inl ⟨v, b⟩) = φ ((φ ^ (m : ℤ)) (Sum.inl ⟨v, b⟩)) := by
        rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      have hz2 : ((PB v).facePerm ^ ((m : ℤ) + 1)) b =
          (PB v).facePerm (((PB v).facePerm ^ (m : ℤ)) b) := by
        rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      rw [hz1, ih, hinner_step (hne_z m), hz2]
    | pred m ih =>
      have hz1 : (φ ^ (-(m : ℤ) - 1)) (Sum.inl ⟨v, b⟩) =
          φ⁻¹ ((φ ^ (-(m : ℤ))) (Sum.inl ⟨v, b⟩)) := by
        have h : -(m : ℤ) - 1 = -1 + -(m : ℤ) := by ring
        rw [h, zpow_add, Perm.mul_apply, zpow_neg_one]
      rw [hz1, ih]
      apply φ.injective
      rw [Perm.inv_def, Equiv.apply_symm_apply, hinner_step (hne_z (-↑m - 1))]
      congr 2
      have : (PB v).facePerm (((PB v).facePerm ^ (-(m : ℤ) - 1)) b) =
          (((PB v).facePerm ^ (1 + (-(m : ℤ) - 1))) b) := by
        rw [zpow_add, zpow_one, Perm.mul_apply]
      rw [this]
      ring_nf
  have houter_to_inr : ∀ {v : V} {b : (B v).Dart},
      Quotient.mk (SameCycle.setoid (PB v).facePerm) b = outerFace v →
      ∃ d : G.Dart, φ.SameCycle (Sum.inr d) (Sum.inl ⟨v, b⟩) := by
    intro v b heq
    have haux : ∀ {u : V} (r : G.Dart) (hr : r.fst = u) (b' : (B u).Dart),
        (⟨r.fst, Quotient.mk (SameCycle.setoid (PB r.fst).facePerm) (O.port r).symm⟩ :
          Σ w : V, Quotient (SameCycle.setoid (PB w).facePerm)) =
        ⟨u, Quotient.mk _ b'⟩ →
        ∃ d : G.Dart, φ.SameCycle (Sum.inr d) (Sum.inl ⟨u, b'⟩) := by
      rintro u r rfl b' hq
      have hsc : (PB r.fst).facePerm.SameCycle (O.port r).symm b' :=
        Quotient.exact (eq_of_heq (Sigma.ext_iff.mp hq).2)
      obtain ⟨d, k, hk, hdk⟩ := O.mem_outerFace_arc hsc
      refine ⟨d, ((k + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_succ, Perm.mul_apply, gadgetExpFaceSum_inr,
        gadgetExpFaceSum_pow_arc O d k hk, hdk]
    exact haux (ref v) (href v) b ((houter_mk v).trans (by rw [heq]))
  have hsameCycle_inr : ∀ d₁ d₂ : G.Dart,
      φ.SameCycle (Sum.inr d₁) (Sum.inr d₂) ↔ P.facePerm.SameCycle d₁ d₂ := by
    have hfwd : ∀ d : G.Dart, φ.SameCycle (Sum.inr d) (Sum.inr (P.facePerm d)) := fun d ↦
      ⟨((O.arcLen d + 2 : ℕ) : ℤ), by rw [zpow_natCast]; exact gadgetExpFaceSum_return O d⟩
    have hmp : ∀ d₁ d₂ : G.Dart, P.facePerm.SameCycle d₁ d₂ →
        φ.SameCycle (Sum.inr d₁) (Sum.inr d₂) := by
      intro d₁ d₂ h
      obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
      induction m with
      | zero => rw [pow_zero, Perm.one_apply]
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        exact (ih ⟨(m : ℤ), by rw [zpow_natCast]⟩).trans (hfwd ((P.facePerm ^ m) d₁))
    have hmpr : ∀ d₁ : G.Dart, ∀ n : ℕ,
        ∀ d₂ : G.Dart, (φ ^ n) (Sum.inr d₁) = Sum.inr d₂ →
          P.facePerm.SameCycle d₁ d₂ := by
      intro d₁ n
      induction n using Nat.strongRecOn generalizing d₁ with
      | ind n ih =>
        intro d₂ hn
        by_cases h0 : n = 0
        · subst h0
          simp only [pow_zero, Perm.one_apply, Sum.inr.injEq] at hn
          rw [hn]
        · have hle : O.arcLen d₁ + 2 ≤ n := by
            by_contra hlt
            push Not at hlt
            have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
            have hk : n - 1 ≤ O.arcLen d₁ := by omega
            have hpow : (φ ^ n) (Sum.inr d₁) = (φ ^ (n - 1)) (φ (Sum.inr d₁)) := by
              have : n = (n - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ, Perm.mul_apply]
            rw [hpow, gadgetExpFaceSum_inr, gadgetExpFaceSum_pow_arc O d₁ (n - 1) hk] at hn
            cases hn
          have hsub : n = (n - (O.arcLen d₁ + 2)) + (O.arcLen d₁ + 2) := by omega
          rw [hsub, pow_add, Perm.mul_apply, gadgetExpFaceSum_return O d₁] at hn
          have hrec := ih (n - (O.arcLen d₁ + 2)) (by omega) (P.facePerm d₁) d₂ hn
          have hstep : P.facePerm.SameCycle d₁ (P.facePerm d₁) := ⟨1, by rw [zpow_one]⟩
          exact hstep.trans hrec
    intro d₁ d₂
    refine ⟨fun h ↦ ?_, hmp d₁ d₂⟩
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact hmpr d₁ n d₂ hn
  let toQ : Inner ⊕ Quotient (SameCycle.setoid P.facePerm) → Quotient (SameCycle.setoid φ)
    | Sum.inl ⟨⟨v, q⟩, _⟩ => Quotient.mk (SameCycle.setoid φ) (Sum.inl ⟨v, q.out⟩)
    | Sum.inr q =>
        Quotient.liftOn q (fun d ↦ Quotient.mk (SameCycle.setoid φ) (Sum.inr d))
          (fun d₁ d₂ h ↦ Quotient.sound ((hsameCycle_inr d₁ d₂).mpr h))
  have hbij : Function.Bijective toQ := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨v₁, q₁⟩, hne₁⟩ | q₁) (⟨⟨v₂, q₂⟩, hne₂⟩ | q₂) heq
      · have hne₁' : Quotient.mk (SameCycle.setoid (PB v₁).facePerm) q₁.out ≠ outerFace v₁ := by
          rwa [Quotient.out_eq]
        obtain ⟨k, hk⟩ := Quotient.exact heq
        rw [hinner_zpow hne₁' k] at hk
        have hpair : (⟨v₁, ((PB v₁).facePerm ^ k) q₁.out⟩ : Σ v : V, (B v).Dart) = ⟨v₂, q₂.out⟩ :=
          Sum.inl.inj hk
        have hv : v₁ = v₂ := congrArg Sigma.fst hpair
        subst hv
        have hb : ((PB v₁).facePerm ^ k) q₁.out = q₂.out := eq_of_heq (Sigma.ext_iff.mp hpair).2
        have hqeq : q₁ = q₂ := by
          rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
          exact Quotient.sound ⟨k, hb⟩
        congr 1
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq hqeq))
      · have hne₁' : Quotient.mk (SameCycle.setoid (PB v₁).facePerm) q₁.out ≠ outerFace v₁ := by
          rwa [Quotient.out_eq]
        obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
        obtain ⟨k, hk⟩ := Quotient.exact heq
        rw [hinner_zpow hne₁' k] at hk
        cases hk
      · have hne₂' : Quotient.mk (SameCycle.setoid (PB v₂).facePerm) q₂.out ≠ outerFace v₂ := by
          rwa [Quotient.out_eq]
        obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨k, hk⟩ := (Quotient.exact heq).symm
        rw [hinner_zpow hne₂' k] at hk
        cases hk
      · obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
        exact congrArg Sum.inr (Quotient.sound ((hsameCycle_inr d₁ d₂).mp (Quotient.exact heq)))
    · intro q
      obtain ⟨s, rfl⟩ := Quotient.exists_rep q
      rcases s with ⟨v, b⟩ | d
      · by_cases houter : Quotient.mk (SameCycle.setoid (PB v).facePerm) b = outerFace v
        · obtain ⟨d, hd⟩ := houter_to_inr houter
          exact ⟨Sum.inr (Quotient.mk _ d), Quotient.sound hd⟩
        · refine ⟨Sum.inl ⟨⟨v, Quotient.mk _ b⟩, houter⟩, ?_⟩
          set b₀ := (Quotient.mk (SameCycle.setoid (PB v).facePerm) b).out
          have hsc_out : (PB v).facePerm.SameCycle b₀ b :=
            Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid (PB v).facePerm) b))
          obtain ⟨k, hk⟩ := hsc_out
          have hne_out : Quotient.mk (SameCycle.setoid (PB v).facePerm) b₀ ≠ outerFace v := by
            simpa only [b₀, Quotient.out_eq] using houter
          exact Quotient.sound ⟨k, by rw [hinner_zpow hne_out k, hk]⟩
      · exact ⟨Sum.inr (Quotient.mk _ d), rfl⟩
  have hcard_eq : Nat.card (Inner ⊕ Quotient (SameCycle.setoid P.facePerm)) =
      orbitCount φ := by
    rw [orbitCount_def]
    exact Nat.card_congr (Equiv.ofBijective toQ hbij)
  let eSplit : (Σ v : V, Quotient (SameCycle.setoid (PB v).facePerm)) ≃ Inner ⊕ V :=
    { toFun := fun x ↦
        if h : x.2 = outerFace x.1 then Sum.inr x.1 else Sum.inl ⟨x, h⟩
      invFun := fun
        | Sum.inl y => y.1
        | Sum.inr v => ⟨v, outerFace v⟩
      left_inv := fun x ↦ by
        dsimp only
        split_ifs with h
        · exact Sigma.ext rfl (heq_of_eq h.symm)
        · rfl
      right_inv := fun
        | Sum.inl ⟨x, hx⟩ => by dsimp only; exact dite_eq_right hx
        | Sum.inr v => by dsimp only; exact dite_eq_left rfl }
  let _ : ∀ v, Fintype (Quotient (SameCycle.setoid (PB v).facePerm)) :=
    fun v ↦ Fintype.ofFinite _
  let _ : Fintype Inner := Fintype.ofFinite _
  let _ : Fintype (Quotient (SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
  have hinner_add : Nat.card Inner + Fintype.card V = ∑ v : V, orbitCount (PB v).facePerm := by
    have h1 := Nat.card_congr eSplit
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := V)] at h1
    rw [← h1, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [orbitCount_def, Nat.card_eq_fintype_card]
  rw [Nat.card_sum, ← orbitCount_def] at hcard_eq
  change orbitCount φ + Fintype.card V = _
  omega

/-- Explicit genus-zero `PlanarRotation` on `SimpleGraph.gadgetExpGraph O` induced from `P`
and the gadget planar rotations `PB v`. -/
noncomputable def gadgetExpPlanarRotation [Fintype V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB) : PlanarRotation (gadgetExpGraph O) := by
  classical
  have _ : Finite G.Dart := finite_dart_of_finite G
  have _ : ∀ v, Finite (B v).Dart := fun v ↦ finite_dart_of_finite (B v)
  let e := gadgetExpDartEquiv O
  let rot' : Perm (gadgetExpGraph O).Dart := e.symm.permCongr (gadgetExpRotSum O)
  have hrot'_apply : ∀ s, rot' (e.symm s) = e.symm (gadgetExpRotSum O s) := fun s ↦ by
    simp [rot']
  have hfst_rot : ∀ x : (gadgetExpGraph O).Dart, (rot' x).fst = x.fst := by
    intro x
    obtain ⟨s, rfl⟩ := e.symm.surjective x
    rw [hrot'_apply]
    rcases s with ⟨v, b⟩ | d
    · by_cases hex : ∃ d : G.Dart,
          (⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩ : Σ u : V, (B u).Dart) = ⟨v, b⟩
      · obtain ⟨d, hd⟩ := hex
        rw [← hd, gadgetExpRotSum_inl_pred]
        change (⟨d.fst, (O.port d).fst⟩ : Σ u : V, W u) =
          ⟨d.fst, ((PB d.fst).rot⁻¹ (O.port d)).fst⟩
        rw [(PB d.fst).fst_rot_inv]
      · have hnot : ∀ d : G.Dart,
            (⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩ : Σ u : V, (B u).Dart) ≠ ⟨v, b⟩ :=
          fun d h ↦ hex ⟨d, h⟩
        rw [gadgetExpRotSum_inl_other O hnot]
        change (⟨v, ((PB v).rot b).fst⟩ : Σ u : V, W u) = ⟨v, b.fst⟩
        rw [(PB v).fst_rot]
    · rw [gadgetExpRotSum_inr]
      rfl
  have hsc_step : ∀ (v : V) (b : (B v).Dart),
      (gadgetExpRotSum O).SameCycle (Sum.inl ⟨v, b⟩) (Sum.inl ⟨v, (PB v).rot b⟩) := by
    intro v b
    by_cases hex : ∃ d : G.Dart,
        (⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩ : Σ u : V, (B u).Dart) = ⟨v, b⟩
    · obtain ⟨d, hd⟩ := hex
      have h1 : (gadgetExpRotSum O).SameCycle (Sum.inl ⟨d.fst, (PB d.fst).rot⁻¹ (O.port d)⟩)
          (Sum.inr d) := ⟨1, by simpa only [zpow_one] using gadgetExpRotSum_inl_pred O d⟩
      have h2 : (gadgetExpRotSum O).SameCycle (Sum.inr d) (Sum.inl ⟨d.fst, O.port d⟩) :=
        ⟨1, by simpa only [zpow_one] using gadgetExpRotSum_inr O d⟩
      have hrot_eq : (⟨d.fst, O.port d⟩ : Σ u : V, (B u).Dart) = ⟨v, (PB v).rot b⟩ := by
        have := congrArg
          (fun x : Σ u : V, (B u).Dart ↦ (⟨x.1, (PB x.1).rot x.2⟩ : Σ u : V, (B u).Dart)) hd
        dsimp only at this
        rwa [Perm.inv_def, Equiv.apply_symm_apply] at this
      rw [← hd, ← hrot_eq]
      exact h1.trans h2
    · exact ⟨1, by
        simpa only [zpow_one] using gadgetExpRotSum_inl_other O (fun d h ↦ hex ⟨d, h⟩)⟩
  have hsc_inl : ∀ (v : V) (b₁ b₂ : (B v).Dart), b₁.fst = b₂.fst →
      (gadgetExpRotSum O).SameCycle (Sum.inl ⟨v, b₁⟩) (Sum.inl ⟨v, b₂⟩) := by
    intro v b₁ b₂ hfst
    obtain ⟨m, rfl⟩ := ((PB v).sameCycle_of_fst_eq b₁ b₂ hfst).exists_nat_pow_eq
    induction m with
    | zero => rw [pow_zero, Perm.one_apply]
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (ih (by
        have := (PB v).fst_rot_zpow (m : ℤ) b₁
        rw [zpow_natCast] at this
        exact this.symm)).trans (hsc_step v (((PB v).rot ^ m) b₁))
  have hsame : ∀ x₁ x₂ : (gadgetExpGraph O).Dart, x₁.fst = x₂.fst → rot'.SameCycle x₁ x₂ := by
    intro x₁ x₂ hfst
    obtain ⟨s₁, rfl⟩ := e.symm.surjective x₁
    obtain ⟨s₂, rfl⟩ := e.symm.surjective x₂
    suffices h : (gadgetExpRotSum O).SameCycle s₁ s₂ by
      obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      have hz : e.symm.permCongr ((gadgetExpRotSum O) ^ k) = rot' ^ k := by
        simpa only [Equiv.permCongrHom_coe] using map_zpow e.symm.permCongrHom (gadgetExpRotSum O) k
      rw [← hz, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hk]
    rcases s₁ with ⟨v₁, b₁⟩ | d₁ <;> rcases s₂ with ⟨v₂, b₂⟩ | d₂
    · have hfst' : (⟨v₁, b₁.fst⟩ : Σ u : V, W u) = ⟨v₂, b₂.fst⟩ := hfst
      have hv : v₁ = v₂ := congrArg Sigma.fst hfst'
      subst hv
      exact hsc_inl v₁ b₁ b₂ (eq_of_heq (Sigma.ext_iff.mp hfst').2)
    · have hfst' : (⟨v₁, b₁.fst⟩ : Σ u : V, W u) = ⟨d₂.fst, (O.port d₂).fst⟩ := hfst
      have hv : v₁ = d₂.fst := congrArg Sigma.fst hfst'
      subst hv
      have hb : b₁.fst = (O.port d₂).fst := eq_of_heq (Sigma.ext_iff.mp hfst').2
      have h1 := hsc_inl d₂.fst b₁ (O.port d₂) hb
      have h2 : (gadgetExpRotSum O).SameCycle (Sum.inr d₂) (Sum.inl ⟨d₂.fst, O.port d₂⟩) :=
        ⟨1, by simpa only [zpow_one] using gadgetExpRotSum_inr O d₂⟩
      exact h1.trans h2.symm
    · have hfst' : (⟨d₁.fst, (O.port d₁).fst⟩ : Σ u : V, W u) = ⟨v₂, b₂.fst⟩ := hfst
      have hv : d₁.fst = v₂ := congrArg Sigma.fst hfst'
      subst hv
      have hb : (O.port d₁).fst = b₂.fst := eq_of_heq (Sigma.ext_iff.mp hfst').2
      have h1 : (gadgetExpRotSum O).SameCycle (Sum.inr d₁) (Sum.inl ⟨d₁.fst, O.port d₁⟩) :=
        ⟨1, by simpa only [zpow_one] using gadgetExpRotSum_inr O d₁⟩
      exact h1.trans (hsc_inl d₁.fst (O.port d₁) b₂ hb)
    · have hfst' : (⟨d₁.fst, (O.port d₁).fst⟩ : Σ u : V, W u) = ⟨d₂.fst, (O.port d₂).fst⟩ := hfst
      rw [O.port_fst_inj hfst']
  refine
    { rot := rot'
      fst_rot := hfst_rot
      sameCycle_of_fst_eq := hsame
      euler_eq_two := ?_ }
  have hrot_conj : e.permCongr rot' = gadgetExpRotSum O := by
    ext s; simp [rot']
  have hrev_conj := gadgetExpDartEquiv_permCongr_dartRev O
  have hface_conj : e.permCongr (dartRev (gadgetExpGraph O) * rot') = gadgetExpFaceSum O := by
    rw [Equiv.permCongr_mul, hrev_conj, hrot_conj]; rfl
  have h_rot : orbitCount rot' = ∑ v : V, orbitCount (PB v).rot := by
    rw [← Equiv.orbitCount_permCongr e, hrot_conj, orbitCount_gadgetExpRotSum O]
  have h_rev : orbitCount (dartRev (gadgetExpGraph O)) =
      (∑ v : V, orbitCount (dartRev (B v))) + orbitCount (dartRev G) := by
    rw [← Equiv.orbitCount_permCongr e, hrev_conj, Perm.orbitCount_sumCongr,
      Perm.orbitCount_sigmaCongrRight]
  have h_face : orbitCount (dartRev (gadgetExpGraph O) * rot') + Fintype.card V =
      (∑ v : V, orbitCount (PB v).facePerm) + orbitCount P.facePerm := by
    rw [← Equiv.orbitCount_permCongr e, hface_conj]
    exact orbitCount_gadgetExpFaceSum O
  let _ : ∀ v, Fintype (B v).Dart := fun v ↦ Fintype.ofFinite _
  have h_card : Nat.card (gadgetExpGraph O).Dart =
      (∑ v : V, Nat.card (B v).Dart) + Nat.card G.Dart := by
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  have h_G_rot : orbitCount P.rot = Fintype.card V :=
    P.orbitCount_rot_eq_card fun v ↦ by
      obtain ⟨d, hd⟩ := O.exists_dart v
      exact ⟨d.snd, hd ▸ d.adj⟩
  have h_G_eu := P.euler_eq_two
  change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
    (Nat.card G.Dart : ℤ) + 2 at h_G_eu
  rw [h_G_rot] at h_G_eu
  have h_B_sum :
      (∑ v : V, ((orbitCount (PB v).rot : ℤ) + orbitCount (dartRev (B v)) +
        orbitCount (PB v).facePerm)) =
      ∑ v : V, ((Nat.card (B v).Dart : ℤ) + 2) :=
    Finset.sum_congr rfl fun v _ ↦ (PB v).euler_eq_two
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_B_sum
  have h_rot_z : (orbitCount rot' : ℤ) = ∑ v : V, (orbitCount (PB v).rot : ℤ) := by
    rw [h_rot, Nat.cast_sum]
  have h_rev_z : (orbitCount (dartRev (gadgetExpGraph O)) : ℤ) =
      (∑ v : V, (orbitCount (dartRev (B v)) : ℤ)) + orbitCount (dartRev G) := by
    rw [h_rev, Nat.cast_add, Nat.cast_sum]
  have h_face_z : (orbitCount (dartRev (gadgetExpGraph O) * rot') : ℤ) + Fintype.card V =
      (∑ v : V, (orbitCount (PB v).facePerm : ℤ)) + orbitCount P.facePerm := by
    exact_mod_cast h_face
  have h_card_z : (Nat.card (gadgetExpGraph O).Dart : ℤ) =
      (∑ v : V, (Nat.card (B v).Dart : ℤ)) + Nat.card G.Dart := by
    rw [h_card, Nat.cast_add, Nat.cast_sum]
  linarith

/-- If `G` is connected and every gadget `B v` is connected, then the expanded graph
`SimpleGraph.gadgetExpGraph O` is connected. -/
theorem connected_gadgetExpGraph (O : OuterFacePorts G P W B PB)
    (hG : G.Connected) (hB : ∀ v : V, (B v).Connected) :
    (gadgetExpGraph O).Connected := by
  have _ : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have _ : Nonempty (W v₀) := (hB v₀).nonempty
  have _ : Nonempty (Σ v : V, W v) := ⟨⟨v₀, Classical.arbitrary (W v₀)⟩⟩
  refine Connected.mk fun p q ↦ ?_
  have hsame : ∀ (v : V) (x y : W v), (gadgetExpGraph O).Reachable ⟨v, x⟩ ⟨v, y⟩ := fun v x y ↦ by
    obtain ⟨w⟩ := (hB v).preconnected x y
    let f : (B v) →g gadgetExpGraph O :=
      { toFun := fun z ↦ ⟨v, z⟩
        map_rel' := fun hadj ↦ (gadgetExpGraph_adj_mk_same O v _ _).mpr hadj }
    exact ⟨w.map f⟩
  have hwalk : ∀ {u v : V}, G.Walk u v → ∀ (x : W u) (y : W v),
      (gadgetExpGraph O).Reachable ⟨u, x⟩ ⟨v, y⟩ := by
    intro u v w
    induction w with
    | nil => intro x y; exact hsame _ x y
    | @cons u v' w' huv _ ih =>
      intro x y
      let d : G.Dart := ⟨(u, v'), huv⟩
      have h1 : (gadgetExpGraph O).Reachable ⟨u, x⟩ ⟨d.fst, (O.port d).fst⟩ := hsame u x _
      have h2 : (gadgetExpGraph O).Reachable ⟨d.fst, (O.port d).fst⟩
          ⟨d.snd, (O.port d.symm).fst⟩ := (gadgetExpGraph_adj_port O d).reachable
      have h3 : (gadgetExpGraph O).Reachable ⟨d.snd, (O.port d.symm).fst⟩ ⟨w', y⟩ := ih _ y
      exact (h1.trans h2).trans h3
  rcases p with ⟨u, x⟩
  rcases q with ⟨v, y⟩
  obtain ⟨w⟩ := hG.preconnected u v
  exact hwalk w x y

/-- The expanded graph `SimpleGraph.gadgetExpGraph O` is map-planar whenever `G` and all gadgets
`B v` are finite and connected. -/
theorem isMapPlanar_gadgetExpGraph [Finite V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB)
    (hG : G.Connected) (hB : ∀ v : V, (B v).Connected) :
    (gadgetExpGraph O).IsMapPlanar := by
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨d₀, _⟩ := O.exists_dart v₀
  have hne : Nonempty (gadgetExpGraph O).Dart := ⟨(gadgetExpDartEquiv O).symm (Sum.inr d₀)⟩
  exact (gadgetExpPlanarRotation O).isMapPlanar (connected_gadgetExpGraph O hG hB) hne

end ExpandedGraph

end SimpleGraph
