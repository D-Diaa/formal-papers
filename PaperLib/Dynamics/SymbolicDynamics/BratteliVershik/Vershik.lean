module

public import PaperLib.Dynamics.SymbolicDynamics.BratteliVershik.Ordered

/-!
# The Vershik Transformation, Orbit-Tail Coincidence, Sweep, and Baire Genericity

This module builds the partial and two-sided Vershik transformations
`EdgeOrdering.vershikSuccEquiv`, `EdgeOrdering.vershikEquiv`, and
`EdgeOrdering.genericVershikEquiv`, guarded two-sided integer iterates `EdgeOrdering.iter`,
opposite-ordering inversion `EdgeOrdering.op_iter`, orbit-tail coincidence
`EdgeOrdering.range_iter_eq_tailOrbit`, local colexicographic block progression and full source-set
sweeps across bounded vertex visits, meagerness of eventually extremal orbits, comeagerness of
generic paths, and `[Nontrivial]` witnesses on `PaperLib.Dynamics.dyadicDiagram`.

## Main declarations

- `PaperLib.Dynamics.EdgeOrdering.vershikSuccEquiv`,
  `PaperLib.Dynamics.EdgeOrdering.vershikSuccHomeomorph`,
  `PaperLib.Dynamics.EdgeOrdering.vershikEquiv`,
  `PaperLib.Dynamics.EdgeOrdering.vershikHomeomorph`,
  `PaperLib.Dynamics.EdgeOrdering.genericVershikEquiv`, `PaperLib.Dynamics.EdgeOrdering.iter`,
  `PaperLib.Dynamics.EdgeOrdering.op_iter`,
  `PaperLib.Dynamics.EdgeOrdering.range_iter_eq_tailOrbit`: partial and two-sided Vershik
  bijections, homeomorphisms, guarded `ℤ`-iterates, opposite-ordering inversion, and coincidence of
  two-sided Vershik orbits with tail equivalence classes.
- `PaperLib.Dynamics.EdgeOrdering.iter_sub_lexEquiv_eq_replacePrefix`,
  `PaperLib.Dynamics.EdgeOrdering.lexEquiv_iter_add_one_mod`,
  `PaperLib.Dynamics.EdgeOrdering.exists_source_visit_of_minFinPath_and_exit`,
  `PaperLib.Dynamics.EdgeOrdering.exists_source_visit_of_bounded_stay`: colexicographic block
  progression, modular rank advance, and full source-set sweeps across vertex visits.
- `PaperLib.Dynamics.EdgeOrdering.isMeagre_evMinPaths`,
  `PaperLib.Dynamics.EdgeOrdering.isMeagre_evMaxPaths`,
  `PaperLib.Dynamics.EdgeOrdering.isMeagre_exceptionalMinMax`,
  `PaperLib.Dynamics.EdgeOrdering.genericPaths_mem_residual`, `PaperLib.Dynamics.dyadicOrdering`,
  `PaperLib.Dynamics.dyadicAltPath`: meagerness of extremal orbits, comeagerness of generic paths,
  and concrete `[Nontrivial]` witnesses on `dyadicDiagram`.
-/

public section

open Function MeasureTheory Set
open scoped Topology

universe u v

namespace PaperLib.Dynamics

namespace EdgeOrdering

section VershikMap

variable {B : BratteliDiagram.{u, v}}

private noncomputable def firstNonMaxLevel (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) : ℕ := by
  classical
  exact Nat.find (by simpa [mem_maxPaths_iff] using hx)

private lemma firstNonMaxLevel_spec (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) :
    ¬ ξ.IsMaxEdge (ξ.firstNonMaxLevel hx) (x.edge (ξ.firstNonMaxLevel hx)) := by
  classical
  exact Nat.find_spec (by simpa [mem_maxPaths_iff] using hx)

private lemma isMaxEdge_lt_firstNonMaxLevel (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) {j : ℕ} (hj : j < ξ.firstNonMaxLevel hx) :
    ξ.IsMaxEdge j (x.edge j) := by
  classical
  have hnot := Nat.find_min (by simpa [mem_maxPaths_iff] using hx) hj
  push Not at hnot
  exact hnot

private lemma lexEquiv_val_succ_lt_of_gt_firstNonMaxLevel (ξ : EdgeOrdering B)
    {x : B.PathSpace} (hx : x ∉ ξ.maxPaths) {n : ℕ} (hn : ξ.firstNonMaxLevel hx < n) :
    (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n) := by
  by_contra! hge
  have hle : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 ≤ B.dim n (x.vert n) :=
    (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).isLt
  have hmax := ξ.eq_maxFinPath_iff.1 (ξ.lexEquiv_val_succ_eq_dim_iff.1 (le_antisymm hle hge))
    ⟨ξ.firstNonMaxLevel hx, hn⟩
  exact ξ.firstNonMaxLevel_spec hx (by simpa using hmax)

private noncomputable def vershikSuccAtLevel (ξ : EdgeOrdering B) (x : B.PathSpace) (n : ℕ)
    (hlt : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n)) :
    B.PathSpace :=
  x.replacePrefix ((ξ.lexEquiv n (x.vert n)).symm
    ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1, hlt⟩)

private lemma lexEquiv_succ_succ_step (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1))
    (p q : B.FinPath (n + 1) w)
    (hpq : (ξ.lexEquiv (n + 1) w q).val = (ξ.lexEquiv (n + 1) w p).val + 1) :
    (((ξ.lexEquiv n (B.src n (p.1.edge (Fin.last n)))
        ⟨p.1.init, p.1.init_target⟩).val + 1 < B.dim n (B.src n (p.1.edge (Fin.last n)))) →
      q.1.edge (Fin.last n) = p.1.edge (Fin.last n) ∧
        (ξ.lexEquiv n (B.src n (q.1.edge (Fin.last n))) ⟨q.1.init, q.1.init_target⟩).val =
          (ξ.lexEquiv n (B.src n (p.1.edge (Fin.last n))) ⟨p.1.init, p.1.init_target⟩).val + 1) ∧
    ((ξ.lexEquiv n (B.src n (p.1.edge (Fin.last n)))
        ⟨p.1.init, p.1.init_target⟩).val + 1 = B.dim n (B.src n (p.1.edge (Fin.last n))) →
      (ξ.edgeRank (q.1.edge (Fin.last n))).val = (ξ.edgeRank (p.1.edge (Fin.last n))).val + 1 ∧
        q.1.init = (ξ.minFinPath n (B.src n (q.1.edge (Fin.last n)))).1) := by
  let ep := (B.finPathSuccEquiv n w p).1
  let eq := (B.finPathSuccEquiv n w q).1
  let rp := (B.finPathSuccEquiv n w p).2
  let rq := (B.finPathSuccEquiv n w q).2
  let ip := ξ.label n w ep
  let iq := ξ.label n w eq
  let d : Fin (B.inDeg n w) → ℕ := fun j ↦ B.dim n (B.src n ((ξ.label n w).symm j).1)
  have hsum_p := ξ.lexEquiv_succ_val n w p
  have hsum_q := ξ.lexEquiv_succ_val n w q
  have hdp : B.dim n (B.src n ep.1) = d ip := by
    dsimp only [d, ip]; rw [(ξ.label n w).symm_apply_apply]
  have hdq : B.dim n (B.src n eq.1) = d iq := by
    dsimp only [d, iq]; rw [(ξ.label n w).symm_apply_apply]
  have hrp_lt : (ξ.lexEquiv n (B.src n ep.1) rp).val < d ip :=
    hdp ▸ (ξ.lexEquiv n (B.src n ep.1) rp).isLt
  have hrq_lt : (ξ.lexEquiv n (B.src n eq.1) rq).val < d iq :=
    hdq ▸ (ξ.lexEquiv n (B.src n eq.1) rq).isLt
  have hsum_mono : ∀ {a b : Fin (B.inDeg n w)}, a < b →
      (∑ j ∈ Finset.Iio a, d j) + d a ≤ ∑ j ∈ Finset.Iio b, d j := by
    intro a b hab
    have hsub : insert a (Finset.Iio a) ⊆ Finset.Iio b := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact Finset.mem_Iio.2 hab
      · exact Finset.mem_Iio.2 ((Finset.mem_Iio.1 hj').trans hab)
    rw [add_comm, ← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset hsub
  have heq_edges : ip = iq ↔ eq.1 = ep.1 := by
    refine ⟨fun h ↦ congrArg Subtype.val ((ξ.label n w).injective h.symm), fun h ↦ ?_⟩
    exact congrArg (ξ.label n w) (Subtype.ext h.symm)
  constructor
  · intro hp_lt
    have hp_lt' : (ξ.lexEquiv n (B.src n ep.1) rp).val + 1 < d ip := hdp ▸ hp_lt
    have hi_eq : ip = iq := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := hsum_mono hlt
        change (∑ j ∈ Finset.Iio ip, d j) + d ip ≤ ∑ j ∈ Finset.Iio iq, d j at hm
        change (ξ.lexEquiv (n + 1) w q).val = (∑ j ∈ Finset.Iio iq, d j) +
          (ξ.lexEquiv n (B.src n eq.1) rq).val at hsum_q
        change (ξ.lexEquiv (n + 1) w p).val = (∑ j ∈ Finset.Iio ip, d j) +
          (ξ.lexEquiv n (B.src n ep.1) rp).val at hsum_p
        omega
      · have hm := hsum_mono hgt
        change (∑ j ∈ Finset.Iio iq, d j) + d iq ≤ ∑ j ∈ Finset.Iio ip, d j at hm
        change (ξ.lexEquiv (n + 1) w q).val = (∑ j ∈ Finset.Iio iq, d j) +
          (ξ.lexEquiv n (B.src n eq.1) rq).val at hsum_q
        change (ξ.lexEquiv (n + 1) w p).val = (∑ j ∈ Finset.Iio ip, d j) +
          (ξ.lexEquiv n (B.src n ep.1) rp).val at hsum_p
        omega
    have he_eq : eq.1 = ep.1 := heq_edges.1 hi_eq
    refine ⟨he_eq, ?_⟩
    have hsum_eq : (∑ j ∈ Finset.Iio iq, d j) = ∑ j ∈ Finset.Iio ip, d j := by rw [hi_eq]
    change (ξ.lexEquiv n (B.src n eq.1) rq).val = (ξ.lexEquiv n (B.src n ep.1) rp).val + 1
    change (ξ.lexEquiv (n + 1) w q).val = (∑ j ∈ Finset.Iio iq, d j) +
      (ξ.lexEquiv n (B.src n eq.1) rq).val at hsum_q
    change (ξ.lexEquiv (n + 1) w p).val = (∑ j ∈ Finset.Iio ip, d j) +
      (ξ.lexEquiv n (B.src n ep.1) rp).val at hsum_p
    omega
  · intro hp_max
    have hp_max' : (ξ.lexEquiv n (B.src n ep.1) rp).val + 1 = d ip := hdp ▸ hp_max
    have hlt_ip_iq : ip < iq := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hgt
      · have hsum_eq : (∑ j ∈ Finset.Iio iq, d j) = ∑ j ∈ Finset.Iio ip, d j := by rw [heq]
        change (ξ.lexEquiv (n + 1) w q).val = (∑ j ∈ Finset.Iio iq, d j) +
          (ξ.lexEquiv n (B.src n eq.1) rq).val at hsum_q
        change (ξ.lexEquiv (n + 1) w p).val = (∑ j ∈ Finset.Iio ip, d j) +
          (ξ.lexEquiv n (B.src n ep.1) rp).val at hsum_p
        have hrq_0 : (ξ.lexEquiv n (B.src n eq.1) rq).val < d iq := hrq_lt
        have hiq_eq : d iq = d ip := by rw [heq]
        omega
      · have hm := hsum_mono hgt
        change (∑ j ∈ Finset.Iio iq, d j) + d iq ≤ ∑ j ∈ Finset.Iio ip, d j at hm
        change (ξ.lexEquiv (n + 1) w q).val = (∑ j ∈ Finset.Iio iq, d j) +
          (ξ.lexEquiv n (B.src n eq.1) rq).val at hsum_q
        change (ξ.lexEquiv (n + 1) w p).val = (∑ j ∈ Finset.Iio ip, d j) +
          (ξ.lexEquiv n (B.src n ep.1) rp).val at hsum_p
        omega
    have hno_gap : iq.val ≤ ip.val + 1 := by
      by_contra hgt
      have hmid_lt : ip.val + 1 < B.inDeg n w := lt_of_lt_of_le (by omega) iq.isLt.le
      let k : Fin (B.inDeg n w) := ⟨ip.val + 1, hmid_lt⟩
      have h1 : ip < k := Fin.lt_def.2 (Nat.lt_succ_self ip.val)
      have h2 : k < iq := Fin.lt_def.2 (by dsimp only [k]; omega)
      have hdk_pos : 0 < d k := B.dim_pos n _
      have hm1 := hsum_mono h1
      have hm2 := hsum_mono h2
      change (∑ j ∈ Finset.Iio ip, d j) + d ip ≤ ∑ j ∈ Finset.Iio k, d j at hm1
      change (∑ j ∈ Finset.Iio k, d j) + d k ≤ ∑ j ∈ Finset.Iio iq, d j at hm2
      change (ξ.lexEquiv (n + 1) w q).val = (∑ j ∈ Finset.Iio iq, d j) +
        (ξ.lexEquiv n (B.src n eq.1) rq).val at hsum_q
      change (ξ.lexEquiv (n + 1) w p).val = (∑ j ∈ Finset.Iio ip, d j) +
        (ξ.lexEquiv n (B.src n ep.1) rp).val at hsum_p
      omega
    have hip_succ_le : ip.val + 1 ≤ iq.val := Fin.lt_def.1 hlt_ip_iq
    have hi_succ : iq.val = ip.val + 1 := le_antisymm hno_gap hip_succ_le
    have hsum_iq :
        (∑ j ∈ Finset.Iio iq, d j) = (∑ j ∈ Finset.Iio ip, d j) + d ip := by
      have hIio : Finset.Iio iq = insert ip (Finset.Iio ip) := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_insert, Fin.ext_iff, Fin.lt_def]
        omega
      rw [hIio, Finset.sum_insert (by simp), add_comm]
    have hrq_zero : (ξ.lexEquiv n (B.src n eq.1) rq).val = 0 := by
      change (ξ.lexEquiv (n + 1) w q).val = (∑ j ∈ Finset.Iio iq, d j) +
        (ξ.lexEquiv n (B.src n eq.1) rq).val at hsum_q
      change (ξ.lexEquiv (n + 1) w p).val = (∑ j ∈ Finset.Iio ip, d j) +
        (ξ.lexEquiv n (B.src n ep.1) rp).val at hsum_p
      omega
    refine ⟨?_, ?_⟩
    · change (ξ.edgeRank eq.1).val = (ξ.edgeRank ep.1).val + 1
      rw [ξ.edgeRank_val_of_tgt_eq eq, ξ.edgeRank_val_of_tgt_eq ep]
      exact hi_succ
    · exact congrArg Subtype.val (ξ.lexEquiv_val_eq_zero_iff.1 hrq_zero)

private lemma vershikSuccAtLevel_step (ξ : EdgeOrdering B) (x : B.PathSpace) (k : ℕ)
    (hk : (ξ.lexEquiv k (x.vert k) (x.finPrefix k)).val + 1 < B.dim k (x.vert k))
    (hk1 : (ξ.lexEquiv (k + 1) (x.vert (k + 1)) (x.finPrefix (k + 1))).val + 1 <
      B.dim (k + 1) (x.vert (k + 1))) :
    ξ.vershikSuccAtLevel x (k + 1) hk1 = ξ.vershikSuccAtLevel x k hk := by
  let w := x.vert (k + 1)
  let p : B.FinPath (k + 1) w := x.finPrefix (k + 1)
  let q : B.FinPath (k + 1) w :=
    (ξ.lexEquiv (k + 1) w).symm ⟨(ξ.lexEquiv (k + 1) w p).val + 1, hk1⟩
  have hpq : (ξ.lexEquiv (k + 1) w q).val = (ξ.lexEquiv (k + 1) w p).val + 1 := by
    dsimp only [q]; rw [(ξ.lexEquiv (k + 1) w).apply_symm_apply]
  have hs : B.src k (p.1.edge (Fin.last k)) = x.vert k := x.src_edge k
  have hp_rank :
      (ξ.lexEquiv k (B.src k (p.1.edge (Fin.last k))) ⟨p.1.init, p.1.init_target⟩).val =
        (ξ.lexEquiv k (x.vert k) (x.finPrefix k)).val :=
    ξ.lexEquiv_val_heq hs rfl
  have hpk :
      (ξ.lexEquiv k (B.src k (p.1.edge (Fin.last k))) ⟨p.1.init, p.1.init_target⟩).val + 1 <
        B.dim k (B.src k (p.1.edge (Fin.last k))) := by
    rw [hp_rank, hs]; exact hk
  obtain ⟨he_eq, hq_rank⟩ := (ξ.lexEquiv_succ_succ_step k w p q hpq).1 hpk
  have hq_edge : q.1.edge (Fin.last k) = x.edge k := by
    have hp_edge : p.1.edge (Fin.last k) = x.edge k := rfl
    exact he_eq.trans hp_edge
  have hqs : B.src k (q.1.edge (Fin.last k)) = x.vert k := by rw [hq_edge, x.src_edge]
  let qk : B.FinPath k (x.vert k) := ⟨q.1.init, q.1.init_target.trans hqs⟩
  have hqk_val : (ξ.lexEquiv k (x.vert k) qk).val =
      (ξ.lexEquiv k (x.vert k) (x.finPrefix k)).val + 1 := by
    rw [ξ.lexEquiv_val_heq hqs.symm (p₁ := qk) (p₂ := ⟨q.1.init, q.1.init_target⟩) rfl,
      hq_rank, hp_rank]
  have hqk_eq : qk = (ξ.lexEquiv k (x.vert k)).symm
      ⟨(ξ.lexEquiv k (x.vert k) (x.finPrefix k)).val + 1, hk⟩ := by
    apply (ξ.lexEquiv k (x.vert k)).injective
    ext
    rw [hqk_val, (ξ.lexEquiv k (x.vert k)).apply_symm_apply]
  refine BratteliDiagram.PathSpace.ext_edge fun j ↦ ?_
  dsimp only [vershikSuccAtLevel]
  by_cases hjk : j < k
  · have hjk1 : j < k + 1 := Nat.lt_succ_of_lt hjk
    rw [x.replacePrefix_edge_of_lt q hjk1, x.replacePrefix_edge_of_lt _ hjk]
    have hinit : q.1.edge ⟨j, hjk1⟩ = qk.1.edge ⟨j, hjk⟩ := rfl
    rw [hinit, hqk_eq]
  · rcases eq_or_lt_of_le (Nat.le_of_not_lt hjk) with rfl | hkj
    · rw [x.replacePrefix_edge_of_lt q (Nat.lt_succ_self k),
        x.replacePrefix_edge_of_ge _ le_rfl]
      exact hq_edge
    · rw [x.replacePrefix_edge_of_ge q hkj,
        x.replacePrefix_edge_of_ge _ (Nat.le_of_lt hkj)]

private lemma vershikSuccAtLevel_eq_of_le (ξ : EdgeOrdering B) (x : B.PathSpace) {m n : ℕ}
    (hmn : m ≤ n)
    (hm : (ξ.lexEquiv m (x.vert m) (x.finPrefix m)).val + 1 < B.dim m (x.vert m))
    (hn : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n)) :
    ξ.vershikSuccAtLevel x n hn = ξ.vershikSuccAtLevel x m hm := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    have hk : (ξ.lexEquiv k (x.vert k) (x.finPrefix k)).val + 1 < B.dim k (x.vert k) := by
      by_contra! hge
      have hle : (ξ.lexEquiv k (x.vert k) (x.finPrefix k)).val + 1 ≤ B.dim k (x.vert k) :=
        (ξ.lexEquiv k (x.vert k) (x.finPrefix k)).isLt
      have hmax := ξ.eq_maxFinPath_iff.1 (ξ.lexEquiv_val_succ_eq_dim_iff.1 (le_antisymm hle hge))
      have hm_max : x.finPrefix m = ξ.maxFinPath m (x.vert m) := by
        rw [ξ.eq_maxFinPath_iff]
        intro j
        simpa using hmax ⟨j.1, Nat.lt_of_lt_of_le j.2 hmk⟩
      rw [hm_max, ξ.lexEquiv_maxFinPath_val] at hm
      have hpos := B.dim_pos m (x.vert m)
      omega
    exact (ξ.vershikSuccAtLevel_step x k hk hn).trans (ih hk)

private noncomputable def vershikSuccFun (ξ : EdgeOrdering B) (x : B.PathSpace)
    (hx : x ∉ ξ.maxPaths) : B.PathSpace :=
  ξ.vershikSuccAtLevel x (ξ.firstNonMaxLevel hx + 1)
    (ξ.lexEquiv_val_succ_lt_of_gt_firstNonMaxLevel hx (Nat.lt_succ_self _))

private lemma vershikSuccFun_eq_vershikSuccAtLevel (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) {n : ℕ}
    (hn : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n)) :
    ξ.vershikSuccFun x hx = ξ.vershikSuccAtLevel x n hn := by
  have hm_lt : ξ.firstNonMaxLevel hx + 1 ≤ n := by
    by_contra! hle
    have hall : ∀ j : Fin n, ξ.IsMaxEdge j.1 ((x.finPrefix n).1.edge j) := fun j ↦
      ξ.isMaxEdge_lt_firstNonMaxLevel hx (Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ hle))
    have hmax := ξ.eq_maxFinPath_iff.2 hall
    rw [hmax, ξ.lexEquiv_maxFinPath_val] at hn
    have hpos := B.dim_pos n (x.vert n)
    omega
  exact (ξ.vershikSuccAtLevel_eq_of_le x hm_lt _ hn).symm

private lemma vershikSuccAtLevel_not_mem_minPaths (ξ : EdgeOrdering B) {x : B.PathSpace}
    (n : ℕ) (hn : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n)) :
    ξ.vershikSuccAtLevel x n hn ∉ ξ.minPaths := by
  intro hmin
  let y := ξ.vershikSuccAtLevel x n hn
  let q : B.FinPath n (x.vert n) :=
    (ξ.lexEquiv n (x.vert n)).symm ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1, hn⟩
  have hy_min : y.finPrefix n = ξ.minFinPath n (y.vert n) :=
    ξ.eq_minFinPath_iff.2 fun k ↦ by simpa using (mem_minPaths_iff.1 hmin) k.1
  have hy_val : (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val = 0 := by
    rw [hy_min, ξ.lexEquiv_minFinPath_val]
  have hy_vert : y.vert n = x.vert n := x.replacePrefix_vert_self q
  have hy_pre : (y.finPrefix n).1 = q.1 := x.replacePrefix_prefixPath q
  have h0 : (ξ.lexEquiv n (x.vert n) q).val = 0 := by
    rw [← hy_val]; exact ξ.lexEquiv_val_heq hy_vert.symm hy_pre.symm
  rw [(ξ.lexEquiv n (x.vert n)).apply_symm_apply] at h0
  exact Nat.succ_ne_zero _ h0

private lemma vershikSuccFun_not_mem_minPaths (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) : ξ.vershikSuccFun x hx ∉ ξ.minPaths :=
  ξ.vershikSuccAtLevel_not_mem_minPaths _ _

private lemma vershikSuccAtLevel_op_inv (ξ : EdgeOrdering B) (x : B.PathSpace) (n : ℕ)
    (hx_lt : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n)) :
    let y := ξ.vershikSuccAtLevel x n hx_lt
    ∃ hy_lt : (ξ.op.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1 < B.dim n (y.vert n),
      ξ.op.vershikSuccAtLevel y n hy_lt = x := by
  intro y
  let q : B.FinPath n (x.vert n) :=
    (ξ.lexEquiv n (x.vert n)).symm ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1, hx_lt⟩
  have hy_vert : y.vert n = x.vert n := x.replacePrefix_vert_self q
  have hy_pre : (y.finPrefix n).1 = q.1 := x.replacePrefix_prefixPath q
  have hy_val : (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val =
      (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 := by
    rw [ξ.lexEquiv_val_heq hy_vert hy_pre]
    dsimp only [q]; rw [(ξ.lexEquiv n (x.vert n)).apply_symm_apply]
  have hop_add := ξ.lexEquiv_op_val_add n (y.vert n) (y.finPrefix n)
  have hy_lt : (ξ.op.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1 < B.dim n (y.vert n) := by
    omega
  refine ⟨hy_lt, BratteliDiagram.PathSpace.ext_edge fun k ↦ ?_⟩
  by_cases hk : k < n
  · let qop : B.FinPath n (y.vert n) := (ξ.op.lexEquiv n (y.vert n)).symm
      ⟨(ξ.op.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1, hy_lt⟩
    have hqop_val : (ξ.lexEquiv n (y.vert n) qop).val =
        (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val := by
      have h1 := ξ.lexEquiv_op_val_add n (y.vert n) qop
      have h2 : (ξ.op.lexEquiv n (y.vert n) qop).val =
          (ξ.op.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1 := by
        dsimp only [qop]; rw [(ξ.op.lexEquiv n (y.vert n)).apply_symm_apply]
      omega
    have hqop_pre : qop.1 = (x.finPrefix n).1 := by
      let qop' : B.FinPath n (x.vert n) := ⟨qop.1, qop.2.trans hy_vert⟩
      have hq' : qop' = x.finPrefix n := by
        apply (ξ.lexEquiv n (x.vert n)).injective
        ext
        rw [ξ.lexEquiv_val_heq hy_vert.symm (p₁ := qop') (p₂ := qop) rfl, hqop_val]
      exact congrArg Subtype.val hq'
    change (y.replacePrefix qop).edge k = x.edge k
    rw [y.replacePrefix_edge_of_lt qop hk]
    exact congrArg (fun r : B.RootPath n ↦ r.edge ⟨k, hk⟩) hqop_pre
  · have hnk := Nat.le_of_not_lt hk
    change (y.replacePrefix _).edge k = x.edge k
    rw [y.replacePrefix_edge_of_ge _ hnk]
    exact x.replacePrefix_edge_of_ge q hnk

private lemma vershikSuccFun_op_left_inv (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) :
    ξ.op.vershikSuccFun (ξ.vershikSuccFun x hx)
      (by simpa [op_maxPaths] using ξ.vershikSuccFun_not_mem_minPaths hx) = x := by
  let n := ξ.firstNonMaxLevel hx + 1
  have hn : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n) :=
    ξ.lexEquiv_val_succ_lt_of_gt_firstNonMaxLevel hx (Nat.lt_succ_self _)
  obtain ⟨hy_lt, hinv⟩ := ξ.vershikSuccAtLevel_op_inv x n hn
  have h1 : ξ.vershikSuccFun x hx = ξ.vershikSuccAtLevel x n hn := rfl
  have hy_not_max : ξ.vershikSuccAtLevel x n hn ∉ ξ.op.maxPaths := by
    simpa [op_maxPaths, ← h1] using ξ.vershikSuccFun_not_mem_minPaths hx
  change ξ.op.vershikSuccFun (ξ.vershikSuccAtLevel x n hn) hy_not_max = x
  rw [ξ.op.vershikSuccFun_eq_vershikSuccAtLevel hy_not_max hy_lt]
  exact hinv

/-- Partial Vershik successor bijection `T_ξ` from `{x : B.PathSpace // x ∉ ξ.maxPaths}` onto
`{x : B.PathSpace // x ∉ ξ.minPaths}`. Its inverse is `ξ.op.vershikSuccEquiv`. -/
noncomputable def vershikSuccEquiv (ξ : EdgeOrdering B) :
    {x : B.PathSpace // x ∉ ξ.maxPaths} ≃ {x : B.PathSpace // x ∉ ξ.minPaths} where
  toFun x := ⟨ξ.vershikSuccFun x.1 x.2, ξ.vershikSuccFun_not_mem_minPaths x.2⟩
  invFun y := ⟨ξ.op.vershikSuccFun y.1 (by simpa [op_maxPaths] using y.2),
    by simpa [op_minPaths] using
      ξ.op.vershikSuccFun_not_mem_minPaths (by simpa [op_maxPaths] using y.2)⟩
  left_inv x := Subtype.ext (ξ.vershikSuccFun_op_left_inv x.2)
  right_inv y := by
    apply Subtype.ext
    simpa [op_op] using ξ.op.vershikSuccFun_op_left_inv (by simpa [op_maxPaths] using y.2)

@[simp]
theorem vershikSuccEquiv_op (ξ : EdgeOrdering B) :
    ξ.op.vershikSuccEquiv =
      (Equiv.subtypeEquivRight (by simp [op_maxPaths])).trans
        (ξ.vershikSuccEquiv.symm.trans (Equiv.subtypeEquivRight (by simp [op_minPaths]))) := by
  ext x; rfl

theorem vershikSuccEquiv_eq_replacePrefix (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) {n : ℕ}
    (hn : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n)) :
    (ξ.vershikSuccEquiv ⟨x, hx⟩).1 =
      x.replacePrefix ((ξ.lexEquiv n (x.vert n)).symm
        ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1, hn⟩) :=
  ξ.vershikSuccFun_eq_vershikSuccAtLevel hx hn

theorem vershikSuccEquiv_symm_eq_replacePrefix (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.minPaths) {n : ℕ}
    (hn : 0 < (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val) :
    (ξ.vershikSuccEquiv.symm ⟨x, hx⟩).1 =
      x.replacePrefix ((ξ.lexEquiv n (x.vert n)).symm
        ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).2⟩) := by
  have hlt : (ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n) := by
    have hop := ξ.lexEquiv_op_val_add n (x.vert n) (x.finPrefix n)
    omega
  change ξ.op.vershikSuccFun x (by simpa [op_maxPaths] using hx) = _
  rw [ξ.op.vershikSuccFun_eq_vershikSuccAtLevel _ hlt]
  dsimp only [vershikSuccAtLevel]
  congr 1
  apply (ξ.lexEquiv n (x.vert n)).injective
  ext
  have h1 := ξ.lexEquiv_op_val_add n (x.vert n)
    ((ξ.op.lexEquiv n (x.vert n)).symm
      ⟨(ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1, hlt⟩)
  have h2 : (ξ.op.lexEquiv n (x.vert n)
      ((ξ.op.lexEquiv n (x.vert n)).symm
        ⟨(ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1, hlt⟩)).val =
      (ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 := by
    rw [(ξ.op.lexEquiv n (x.vert n)).apply_symm_apply]
  have h3 := ξ.lexEquiv_op_val_add n (x.vert n) (x.finPrefix n)
  rw [(ξ.lexEquiv n (x.vert n)).apply_symm_apply]
  dsimp only
  omega

theorem continuous_vershikSuccEquiv (ξ : EdgeOrdering B) :
    Continuous (fun x : {x : B.PathSpace // x ∉ ξ.maxPaths} ↦ (ξ.vershikSuccEquiv x).1) := by
  rw [continuous_iff_continuousAt]
  intro x
  let n := ξ.firstNonMaxLevel x.2 + 1
  have hn : (ξ.lexEquiv n (x.1.vert n) (x.1.finPrefix n)).val + 1 < B.dim n (x.1.vert n) :=
    ξ.lexEquiv_val_succ_lt_of_gt_firstNonMaxLevel x.2 (Nat.lt_succ_self _)
  let q : B.FinPath n (x.1.vert n) :=
    (ξ.lexEquiv n (x.1.vert n)).symm ⟨(ξ.lexEquiv n (x.1.vert n) (x.1.finPrefix n)).val + 1, hn⟩
  let U : Set {z : B.PathSpace // z ∉ ξ.maxPaths} :=
    Subtype.val ⁻¹' B.cylinder (x.1.prefixPath n)
  have hU_open : IsOpen U :=
    (B.isClopen_cylinder (x.1.prefixPath n)).isOpen.preimage continuous_subtype_val
  have hxU : x ∈ U := BratteliDiagram.mem_cylinder_iff.2 rfl
  have heq : ∀ z ∈ U, (ξ.vershikSuccEquiv z).1 = B.swapPrefix q z.1 := by
    intro z hz
    have hzp : z.1.prefixPath n = x.1.prefixPath n := BratteliDiagram.mem_cylinder_iff.1 hz
    have hzv : z.1.vert n = x.1.vert n := by
      rw [← z.1.prefixPath_target n, hzp, x.1.prefixPath_target n]
    have hz_rank : (ξ.lexEquiv n (z.1.vert n) (z.1.finPrefix n)).val =
        (ξ.lexEquiv n (x.1.vert n) (x.1.finPrefix n)).val :=
      ξ.lexEquiv_val_heq hzv hzp
    have hdim_eq : B.dim n (z.1.vert n) = B.dim n (x.1.vert n) := congrArg (B.dim n) hzv
    have hz_lt : (ξ.lexEquiv n (z.1.vert n) (z.1.finPrefix n)).val + 1 < B.dim n (z.1.vert n) := by
      rw [hz_rank, hdim_eq]; exact hn
    rw [ξ.vershikSuccEquiv_eq_replacePrefix z.2 hz_lt, B.swapPrefix_of_vert_eq q hzv]
    congr 1
    apply (ξ.lexEquiv n (z.1.vert n)).injective
    ext
    rw [(ξ.lexEquiv n (z.1.vert n)).apply_symm_apply]
    have hq_val : (ξ.lexEquiv n (x.1.vert n) q).val =
        (ξ.lexEquiv n (x.1.vert n) (x.1.finPrefix n)).val + 1 := by
      dsimp only [q]; rw [(ξ.lexEquiv n (x.1.vert n)).apply_symm_apply]
    have hcast :
        (ξ.lexEquiv n (z.1.vert n) ⟨q.1, q.2.trans hzv.symm⟩).val =
          (ξ.lexEquiv n (x.1.vert n) q).val :=
      ξ.lexEquiv_val_heq hzv rfl
    change (ξ.lexEquiv n (z.1.vert n) (z.1.finPrefix n)).val + 1 = _
    rw [hcast, hq_val, hz_rank]
  exact ((B.continuous_swapPrefix q).comp continuous_subtype_val).continuousAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU_open.mem_nhds hxU) heq)

/-- Partial Vershik homeomorphism `{x : B.PathSpace // x ∉ ξ.maxPaths} ≃ₜ
{x : B.PathSpace // x ∉ ξ.minPaths}`. -/
noncomputable def vershikSuccHomeomorph (ξ : EdgeOrdering B) :
    {x : B.PathSpace // x ∉ ξ.maxPaths} ≃ₜ {x : B.PathSpace // x ∉ ξ.minPaths} where
  toEquiv := ξ.vershikSuccEquiv
  continuous_toFun := ξ.continuous_vershikSuccEquiv.subtype_mk _
  continuous_invFun := by
    have h := ξ.op.continuous_vershikSuccEquiv
    have hsub : Continuous (fun y : {x : B.PathSpace // x ∉ ξ.minPaths} ↦
        (⟨y.1, by simpa [op_maxPaths] using y.2⟩ : {x : B.PathSpace // x ∉ ξ.op.maxPaths})) :=
      continuous_subtype_val.subtype_mk _
    exact (h.comp hsub).subtype_mk _

/-- Subtype of paths outside the exceptional eventually extremal set `ξ.exceptionalMinMax`. -/
abbrev NonExtremal (ξ : EdgeOrdering B) : Type v :=
  {x : B.PathSpace // x ∉ ξ.exceptionalMinMax}

/-- Subtype of generic paths in `ξ.genericPaths`. -/
abbrev GenericPath (ξ : EdgeOrdering B) : Type v :=
  {x : B.PathSpace // x ∈ ξ.genericPaths}

theorem tailSetoid_vershikSuccEquiv (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.maxPaths) :
    B.tailSetoid x (ξ.vershikSuccEquiv ⟨x, hx⟩).1 := by
  let n := ξ.firstNonMaxLevel hx + 1
  have hn : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + 1 < B.dim n (x.vert n) :=
    ξ.lexEquiv_val_succ_lt_of_gt_firstNonMaxLevel hx (Nat.lt_succ_self _)
  rw [ξ.vershikSuccEquiv_eq_replacePrefix hx hn]
  exact B.tailSetoid_replacePrefix x _

/-- Two-sided Vershik bijection on `ξ.NonExtremal`. -/
noncomputable def vershikEquiv (ξ : EdgeOrdering B) : ξ.NonExtremal ≃ ξ.NonExtremal where
  toFun x := ⟨(ξ.vershikSuccEquiv ⟨x.1, fun hm ↦ x.2 (ξ.maxPaths_subset_exceptionalMinMax hm)⟩).1,
    fun hmem ↦ x.2 (ξ.isInvariantSet_exceptionalMinMax
      (B.tailSetoid.symm (ξ.tailSetoid_vershikSuccEquiv
        (fun hm ↦ x.2 (ξ.maxPaths_subset_exceptionalMinMax hm)))) hmem)⟩
  invFun y := ⟨(ξ.vershikSuccEquiv.symm
      ⟨y.1, fun hm ↦ y.2 (ξ.minPaths_subset_exceptionalMinMax hm)⟩).1,
    fun hmem ↦ y.2 (ξ.isInvariantSet_exceptionalMinMax
      (B.tailSetoid.symm (ξ.op.tailSetoid_vershikSuccEquiv (x := y.1)
        (by simpa [op_maxPaths] using fun hm ↦ y.2 (ξ.minPaths_subset_exceptionalMinMax hm))))
      hmem)⟩
  left_inv x := Subtype.ext <| by simp
  right_inv y := Subtype.ext <| by simp

/-- Two-sided Vershik homeomorphism on `ξ.NonExtremal`. -/
noncomputable def vershikHomeomorph (ξ : EdgeOrdering B) :
    ξ.NonExtremal ≃ₜ ξ.NonExtremal where
  toEquiv := ξ.vershikEquiv
  continuous_toFun :=
    (ξ.continuous_vershikSuccEquiv.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp ξ.vershikSuccHomeomorph.continuous_invFun).comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- Two-sided Vershik bijection on the generic locus `ξ.GenericPath`. -/
noncomputable def genericVershikEquiv (ξ : EdgeOrdering B) :
    ξ.GenericPath ≃ ξ.GenericPath where
  toFun x := ⟨(ξ.vershikEquiv ⟨x.1, (mem_genericPaths_iff.1 x.2).2⟩).1,
    ξ.isInvariantSet_genericPaths
      (ξ.tailSetoid_vershikSuccEquiv
        (fun hm ↦ (mem_genericPaths_iff.1 x.2).2 (ξ.maxPaths_subset_exceptionalMinMax hm)))
      x.2⟩
  invFun y := ⟨(ξ.vershikEquiv.symm ⟨y.1, (mem_genericPaths_iff.1 y.2).2⟩).1,
    ξ.isInvariantSet_genericPaths
      (ξ.op.tailSetoid_vershikSuccEquiv (by
        simpa [op_maxPaths] using
          fun hm ↦ (mem_genericPaths_iff.1 y.2).2 (ξ.minPaths_subset_exceptionalMinMax hm)))
      y.2⟩
  left_inv x := Subtype.ext <| by simp
  right_inv y := Subtype.ext <| by simp

/-- Guarded integer iterate `T_ξ^m x` for `x ∉ ξ.exceptionalMinMax` and `m : ℤ`. -/
noncomputable def iter (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax)
    (m : ℤ) : B.PathSpace :=
  ((ξ.vershikEquiv ^ m) ⟨x, hx⟩).1

theorem iter_def (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax)
    (m : ℤ) : ξ.iter hx m = ((ξ.vershikEquiv ^ m) ⟨x, hx⟩).1 := by rfl

theorem iter_not_mem_exceptionalMinMax (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (m : ℤ) : ξ.iter hx m ∉ ξ.exceptionalMinMax :=
  ((ξ.vershikEquiv ^ m) ⟨x, hx⟩).2

theorem tailSetoid_iter (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax)
    (m : ℤ) : B.tailSetoid x (ξ.iter hx m) := by
  have hnat : ∀ (k : ℕ) (z : ξ.NonExtremal),
      B.tailSetoid z.1 ((ξ.vershikEquiv ^ k) z).1 := by
    intro k
    induction k with
    | zero => intro z; exact B.tailSetoid.refl z.1
    | succ k ih =>
      intro z
      have hz : ((ξ.vershikEquiv ^ (k + 1)) z) = ξ.vershikEquiv ((ξ.vershikEquiv ^ k) z) := by
        rw [pow_succ']; rfl
      rw [hz]
      exact B.tailSetoid.trans (ih z)
        (ξ.tailSetoid_vershikSuccEquiv
          (fun hm ↦ ((ξ.vershikEquiv ^ k) z).2 (ξ.maxPaths_subset_exceptionalMinMax hm)))
  have hneg : ∀ (k : ℕ) (z : ξ.NonExtremal),
      B.tailSetoid z.1 ((ξ.vershikEquiv ^ (-(k : ℤ))) z).1 := by
    intro k
    induction k with
    | zero =>
      intro z
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
      exact B.tailSetoid.refl z.1
    | succ k ih =>
      intro z
      have hz : ((ξ.vershikEquiv ^ (-((k + 1 : ℕ) : ℤ))) z) =
          ξ.vershikEquiv.symm ((ξ.vershikEquiv ^ (-(k : ℤ))) z) := by
        have hneg_eq : -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(k : ℤ)) := by omega
        rw [hneg_eq, zpow_add, zpow_neg_one]
        rfl
      rw [hz]
      refine B.tailSetoid.trans (ih z) ?_
      exact ξ.op.tailSetoid_vershikSuccEquiv
        (by simpa [op_maxPaths] using fun hm ↦
          ((ξ.vershikEquiv ^ (-(k : ℤ))) z).2 (ξ.minPaths_subset_exceptionalMinMax hm))
  rcases m with k | k
  · simpa [iter] using hnat k ⟨x, hx⟩
  · simpa [iter, Int.negSucc_eq] using hneg (k + 1) ⟨x, hx⟩

theorem iter_mem_genericPaths (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∈ ξ.genericPaths)
    (m : ℤ) : ξ.iter (mem_genericPaths_iff.1 hx).2 m ∈ ξ.genericPaths :=
  ξ.isInvariantSet_genericPaths (ξ.tailSetoid_iter (mem_genericPaths_iff.1 hx).2 m) hx

@[simp, grind =]
theorem iter_zero (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax) :
    ξ.iter hx 0 = x := by simp [iter]

theorem iter_one (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax) :
    ξ.iter hx 1 = (ξ.vershikEquiv ⟨x, hx⟩).1 := by simp [iter]

theorem iter_neg_one (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax) :
    ξ.iter hx (-1) = (ξ.vershikEquiv.symm ⟨x, hx⟩).1 := by simp [iter]

theorem iter_add (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax)
    (m₁ m₂ : ℤ) :
    ξ.iter hx (m₁ + m₂) = ξ.iter (ξ.iter_not_mem_exceptionalMinMax hx m₁) m₂ := by
  dsimp only [iter]
  rw [add_comm m₁ m₂, zpow_add]
  rfl

theorem iter_injective (ξ : EdgeOrdering B) (m : ℤ) :
    Injective (fun x : ξ.NonExtremal ↦ ξ.iter x.2 m) := by
  intro x y hxy
  exact (ξ.vershikEquiv ^ m).injective (Subtype.ext hxy)

/-- Opposite-ordering inversion of integer Vershik iterates:
`(ξ.op).iter _ m = ξ.iter hx (-m)`. -/
theorem op_iter (ξ : EdgeOrdering B) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax)
    (hxop : x ∉ ξ.op.exceptionalMinMax := by rw [op_exceptionalMinMax]; exact hx) (m : ℤ) :
    ξ.op.iter hxop m = ξ.iter hx (-m) := by
  let h : ξ.op.NonExtremal ≃ ξ.NonExtremal :=
    { toFun := fun z ↦ ⟨z.1, by rw [← op_exceptionalMinMax]; exact z.2⟩
      invFun := fun z ↦ ⟨z.1, by rw [op_exceptionalMinMax]; exact z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconj : ∀ z : ξ.op.NonExtremal, h (ξ.op.vershikEquiv z) = ξ.vershikEquiv.symm (h z) :=
    fun z ↦ Subtype.ext rfl
  have hpow : ∀ (k : ℤ) (z : ξ.op.NonExtremal),
      h ((ξ.op.vershikEquiv ^ k) z) = (ξ.vershikEquiv ^ (-k)) (h z) := by
    have hnat : ∀ (n : ℕ) (z : ξ.op.NonExtremal),
        h ((ξ.op.vershikEquiv ^ (n : ℤ)) z) = (ξ.vershikEquiv ^ (-(n : ℤ))) (h z) := by
      intro n
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        have hstep1 : (ξ.op.vershikEquiv ^ ((n + 1 : ℕ) : ℤ)) z =
            ξ.op.vershikEquiv ((ξ.op.vershikEquiv ^ (n : ℤ)) z) := by
          rw [Nat.cast_succ, add_comm, zpow_add, zpow_one]; rfl
        have hstep2 : (ξ.vershikEquiv ^ (-((n + 1 : ℕ) : ℤ))) (h z) =
            ξ.vershikEquiv.symm ((ξ.vershikEquiv ^ (-(n : ℤ))) (h z)) := by
          have hneg_eq : -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(n : ℤ)) := by omega
          rw [hneg_eq, zpow_add, zpow_neg_one]; rfl
        rw [hstep1, hconj, ih, hstep2]
    intro k z
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk; exact hnat k z
    · have hkpos : 0 ≤ -k := by omega
      lift (-k) to ℕ using hkpos with n hn
      have hk_eq : k = -(n : ℤ) := by omega
      subst hk_eq
      have hsym := hnat n ((ξ.op.vershikEquiv ^ (-(n : ℤ))) z)
      have h1 : (ξ.op.vershikEquiv ^ (n : ℤ)) ((ξ.op.vershikEquiv ^ (-(n : ℤ))) z) = z := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
      rw [h1] at hsym
      have h2 := congrArg (ξ.vershikEquiv ^ (n : ℤ)) hsym
      have h3 : (ξ.vershikEquiv ^ (n : ℤ)) ((ξ.vershikEquiv ^ (-(n : ℤ)))
          (h ((ξ.op.vershikEquiv ^ (-(n : ℤ))) z))) =
          h ((ξ.op.vershikEquiv ^ (-(n : ℤ))) z) := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
      rw [h3] at h2
      simpa using h2.symm
  exact congrArg Subtype.val (hpow m ⟨x, hxop⟩)

end VershikMap

section BlockProgressionAndSweep

variable {B : BratteliDiagram.{u, v}}

private lemma iter_add_lexEquiv_nat (ξ : EdgeOrdering B) :
    ∀ (k : ℕ) {x : B.PathSpace} (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ)
      (hk : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + k < B.dim n (x.vert n)),
      ξ.iter hx (k : ℤ) = x.replacePrefix ((ξ.lexEquiv n (x.vert n)).symm
        ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + k, hk⟩)
  | 0, x, hx, n, _ => by
    simp only [Nat.cast_zero, iter_zero, Nat.add_zero]
    symm
    convert x.replacePrefix_finPrefix n
    rw [(ξ.lexEquiv n (x.vert n)).symm_apply_apply]
  | k + 1, x, hx, n, hk => by
    have hk_prev : (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + k < B.dim n (x.vert n) :=
      Nat.lt_of_succ_lt hk
    have hstep : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hstep, ξ.iter_add hx (k : ℤ) 1, ξ.iter_one]
    let y := ξ.iter hx (k : ℤ)
    have hy_not_max : y ∉ ξ.maxPaths :=
      fun hm ↦ ξ.iter_not_mem_exceptionalMinMax hx (k : ℤ) (ξ.maxPaths_subset_exceptionalMinMax hm)
    change (ξ.vershikSuccEquiv ⟨y, hy_not_max⟩).1 = _
    have hy_eq : y = x.replacePrefix ((ξ.lexEquiv n (x.vert n)).symm
        ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + k, hk_prev⟩) :=
      ξ.iter_add_lexEquiv_nat k hx n hk_prev
    let qk : B.FinPath n (x.vert n) :=
      (ξ.lexEquiv n (x.vert n)).symm ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + k, hk_prev⟩
    have hy_vert : y.vert n = x.vert n := hy_eq ▸ x.replacePrefix_vert_self qk
    have hy_pre : (y.finPrefix n).1 = qk.1 := hy_eq ▸ x.replacePrefix_prefixPath qk
    have hy_rank : (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val =
        (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + k := by
      rw [ξ.lexEquiv_val_heq hy_vert hy_pre]
      dsimp only [qk]; rw [(ξ.lexEquiv n (x.vert n)).apply_symm_apply]
    have hdim_eq : B.dim n (y.vert n) = B.dim n (x.vert n) := congrArg (B.dim n) hy_vert
    have hyn : (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1 < B.dim n (y.vert n) := by
      rw [hy_rank, hdim_eq]; exact hk
    rw [ξ.vershikSuccEquiv_eq_replacePrefix hy_not_max hyn]
    let qy : B.FinPath n (y.vert n) :=
      (ξ.lexEquiv n (y.vert n)).symm ⟨(ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1, hyn⟩
    have hy_rep : y.replacePrefix qy = x.replacePrefix ⟨qy.1, qy.2.trans hy_vert⟩ := by
      refine BratteliDiagram.PathSpace.ext_edge fun j ↦ ?_
      by_cases hj : j < n
      · rw [y.replacePrefix_edge_of_lt qy hj, x.replacePrefix_edge_of_lt ⟨qy.1, _⟩ hj]
      · rw [y.replacePrefix_edge_of_ge qy (Nat.le_of_not_lt hj),
          x.replacePrefix_edge_of_ge ⟨qy.1, _⟩ (Nat.le_of_not_lt hj),
          hy_eq, x.replacePrefix_edge_of_ge qk (Nat.le_of_not_lt hj)]
    rw [hy_rep]
    congr 1
    apply Subtype.ext
    have hsub :
        (⟨qy.1, qy.2.trans hy_vert⟩ : B.FinPath n (x.vert n)) =
          (ξ.lexEquiv n (x.vert n)).symm
            ⟨(ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val + (k + 1), hk⟩ := by
      apply (ξ.lexEquiv n (x.vert n)).injective
      ext
      rw [(ξ.lexEquiv n (x.vert n)).apply_symm_apply,
        ξ.lexEquiv_val_heq hy_vert.symm (p₁ := ⟨qy.1, qy.2.trans hy_vert⟩) (p₂ := qy) rfl]
      have hqy_val : (ξ.lexEquiv n (y.vert n) qy).val =
          (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1 := by
        dsimp only [qy]; rw [(ξ.lexEquiv n (y.vert n)).apply_symm_apply]
      rw [hqy_val, hy_rank]
      dsimp only
      omega
    exact congrArg Subtype.val hsub

/-- Master colexicographic block progression identity. -/
theorem iter_sub_lexEquiv_eq_replacePrefix (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (s : Fin (B.dim n (x.vert n))) :
    ξ.iter hx ((s : ℤ) - (ξ.lexEquiv n (x.vert n) (x.finPrefix n) : ℤ)) =
      x.replacePrefix ((ξ.lexEquiv n (x.vert n)).symm s) := by
  let r := (ξ.lexEquiv n (x.vert n) (x.finPrefix n)).val
  rcases le_or_gt r s.val with hrs | hsr
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hrs
    have hdiff : ((s : ℤ) - (r : ℤ)) = (k : ℤ) := by omega
    have hlt : r + k < B.dim n (x.vert n) := by rw [← hk]; exact s.2
    change ξ.iter hx ((s : ℤ) - (r : ℤ)) = _
    rw [hdiff, ξ.iter_add_lexEquiv_nat k hx n hlt]
    congr 2; ext; dsimp only; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hsr)
    have hdiff : ((s : ℤ) - (r : ℤ)) = -(k : ℤ) := by omega
    have hop_x : x ∉ ξ.op.exceptionalMinMax := by rwa [op_exceptionalMinMax]
    have hr_op : (ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + k < B.dim n (x.vert n) := by
      have h1 := ξ.lexEquiv_op_val_add n (x.vert n) (x.finPrefix n)
      change (ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + r + 1 = B.dim n (x.vert n) at h1
      omega
    change ξ.iter hx ((s : ℤ) - (r : ℤ)) = _
    rw [hdiff, ← ξ.op_iter hx hop_x (k : ℤ), ξ.op.iter_add_lexEquiv_nat k hop_x n hr_op]
    congr 1
    apply (ξ.lexEquiv n (x.vert n)).injective
    ext
    rw [(ξ.lexEquiv n (x.vert n)).apply_symm_apply]
    have h1 := ξ.lexEquiv_op_val_add n (x.vert n)
      ((ξ.op.lexEquiv n (x.vert n)).symm
        ⟨(ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + k, hr_op⟩)
    rw [(ξ.op.lexEquiv n (x.vert n)).apply_symm_apply] at h1
    have h2 := ξ.lexEquiv_op_val_add n (x.vert n) (x.finPrefix n)
    change (ξ.op.lexEquiv n (x.vert n) (x.finPrefix n)).val + r + 1 = B.dim n (x.vert n) at h2
    dsimp only at h1
    omega

/-- Every two-sided Vershik iterate on `ξ.NonExtremal` traces the entire tail equivalence orbit
`B.tailOrbit x`. -/
theorem range_iter_eq_tailOrbit (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) :
    Set.range (ξ.iter hx) = B.tailOrbit x := by
  ext y
  simp only [Set.mem_range, BratteliDiagram.mem_tailOrbit_iff, BratteliDiagram.tailSetoid_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ B.tailSetoid_iff.1 (hm ▸ ξ.tailSetoid_iter hx m), fun ⟨n, hn⟩ ↦ ?_⟩
  have hv : y.vert n = x.vert n := by rw [← y.src_edge n, ← hn n le_rfl, x.src_edge n]
  let py : B.FinPath n (x.vert n) := ⟨y.prefixPath n, (y.prefixPath_target n).trans hv⟩
  let s := ξ.lexEquiv n (x.vert n) py
  refine ⟨(s : ℤ) - (ξ.lexEquiv n (x.vert n) (x.finPrefix n) : ℤ), ?_⟩
  rw [ξ.iter_sub_lexEquiv_eq_replacePrefix hx n s, (ξ.lexEquiv n (x.vert n)).symm_apply_apply]
  refine BratteliDiagram.PathSpace.ext_edge fun k ↦ ?_
  by_cases hkn : k < n
  · exact x.replacePrefix_edge_of_lt py hkn
  · rw [x.replacePrefix_edge_of_ge py (Nat.le_of_not_lt hkn), hn k (Nat.le_of_not_lt hkn)]

theorem edge_iter_eq_of_mem_block (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (s : Fin (B.dim n (x.vert n)))
    {k : ℕ} (hk : n ≤ k) :
    (ξ.iter hx ((s : ℤ) - (ξ.lexEquiv n (x.vert n) (x.finPrefix n) : ℤ))).edge k = x.edge k := by
  rw [ξ.iter_sub_lexEquiv_eq_replacePrefix hx n s]
  exact x.replacePrefix_edge_of_ge _ hk

theorem vert_iter_eq_of_mem_block (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (s : Fin (B.dim n (x.vert n)))
    {k : ℕ} (hk : n ≤ k) :
    (ξ.iter hx ((s : ℤ) - (ξ.lexEquiv n (x.vert n) (x.finPrefix n) : ℤ))).vert k = x.vert k := by
  rw [ξ.iter_sub_lexEquiv_eq_replacePrefix hx n s]
  exact x.replacePrefix_vert_of_ge _ hk

theorem finPrefix_iter_eq_of_mem_block (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (s : Fin (B.dim n (x.vert n))) :
    (ξ.lexEquiv n ((ξ.iter hx ((s : ℤ) - (ξ.lexEquiv n (x.vert n) (x.finPrefix n) : ℤ))).vert n)
      ((ξ.iter hx ((s : ℤ) - (ξ.lexEquiv n (x.vert n) (x.finPrefix n) : ℤ))).finPrefix n)).val =
      s.val := by
  let t := (s : ℤ) - (ξ.lexEquiv n (x.vert n) (x.finPrefix n) : ℤ)
  have hv : (ξ.iter hx t).vert n = x.vert n := ξ.vert_iter_eq_of_mem_block hx n s le_rfl
  have hpre : ((ξ.iter hx t).finPrefix n).1 = ((ξ.lexEquiv n (x.vert n)).symm s).1 := by
    change (ξ.iter hx t).prefixPath n = ((ξ.lexEquiv n (x.vert n)).symm s).1
    rw [ξ.iter_sub_lexEquiv_eq_replacePrefix hx n s, x.replacePrefix_prefixPath]
  rw [ξ.lexEquiv_val_heq hv hpre, (ξ.lexEquiv n (x.vert n)).apply_symm_apply]

theorem finPrefix_eq_maxFinPath_of_vert_succ_ne (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (m : ℤ)
    (hne : (ξ.iter hx (m + 1)).vert n ≠ (ξ.iter hx m).vert n) :
    (ξ.iter hx m).finPrefix n = ξ.maxFinPath n ((ξ.iter hx m).vert n) := by
  let y := ξ.iter hx m
  have hy : y ∉ ξ.exceptionalMinMax := ξ.iter_not_mem_exceptionalMinMax hx m
  rw [← ξ.lexEquiv_val_succ_eq_dim_iff]
  by_contra hne_val
  have hlt : (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1 < B.dim n (y.vert n) :=
    lt_of_le_of_ne (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).isLt hne_val
  let s : Fin (B.dim n (y.vert n)) :=
    ⟨(ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val + 1, hlt⟩
  have hm1 : ξ.iter hx (m + 1) =
      ξ.iter hy ((s : ℤ) - (ξ.lexEquiv n (y.vert n) (y.finPrefix n) : ℤ)) := by
    have hs : (s : ℤ) - (ξ.lexEquiv n (y.vert n) (y.finPrefix n) : ℤ) = 1 := by
      dsimp only [s]; omega
    rw [hs, ξ.iter_add hx m 1]
  have hv := ξ.vert_iter_eq_of_mem_block hy n s le_rfl
  rw [← hm1] at hv
  exact hne hv

theorem isMaxEdge_of_vert_succ_ne (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (m : ℤ)
    (hne : (ξ.iter hx (m + 1)).vert (n + 1) ≠ (ξ.iter hx m).vert (n + 1)) :
    ξ.IsMaxEdge n ((ξ.iter hx m).edge n) := by
  have hmax := ξ.eq_maxFinPath_iff.1 (ξ.finPrefix_eq_maxFinPath_of_vert_succ_ne hx (n + 1) m hne)
    (Fin.last n)
  simpa using hmax

theorem finPrefix_eq_minFinPath_of_vert_pred_ne (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (m : ℤ)
    (hne : (ξ.iter hx (m - 1)).vert n ≠ (ξ.iter hx m).vert n) :
    (ξ.iter hx m).finPrefix n = ξ.minFinPath n ((ξ.iter hx m).vert n) := by
  have hop_x : x ∉ ξ.op.exceptionalMinMax := by rwa [op_exceptionalMinMax]
  have hne' : (ξ.op.iter hop_x (-m + 1)).vert n ≠ (ξ.op.iter hop_x (-m)).vert n := by
    rw [ξ.op_iter hx hop_x (-m), ξ.op_iter hx hop_x (-m + 1)]
    have h1 : -(-m + 1) = m - 1 := by omega
    have h2 : -(-m) = m := by omega
    rw [h1, h2]
    exact hne
  have hmax := ξ.op.finPrefix_eq_maxFinPath_of_vert_succ_ne hop_x n (-m) hne'
  rw [ξ.op_iter hx hop_x (-m), neg_neg] at hmax
  simpa [maxFinPath_op] using hmax

theorem isMinEdge_of_vert_pred_ne (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) (n : ℕ) (m : ℤ)
    (hne : (ξ.iter hx (m - 1)).vert (n + 1) ≠ (ξ.iter hx m).vert (n + 1)) :
    ξ.IsMinEdge n ((ξ.iter hx m).edge n) := by
  have hmin := ξ.eq_minFinPath_iff.1 (ξ.finPrefix_eq_minFinPath_of_vert_pred_ne hx (n + 1) m hne)
    (Fin.last n)
  simpa using hmin

theorem lexEquiv_iter_add_one_mod (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) {n : ℕ} {w : B.V n} {m : ℤ}
    (h₀ : (ξ.iter hx m).vert n = w) (h₁ : (ξ.iter hx (m + 1)).vert n = w) :
    (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) h₁) ((ξ.iter hx (m + 1)).finPrefix n))).val =
      ((ξ.lexEquiv n w (cast (congrArg (B.FinPath n) h₀) ((ξ.iter hx m).finPrefix n))).val + 1) %
        B.dim n w := by
  let y := ξ.iter hx m
  have hy : y ∉ ξ.exceptionalMinMax := ξ.iter_not_mem_exceptionalMinMax hx m
  let r := ξ.lexEquiv n (y.vert n) (y.finPrefix n)
  by_cases hlt : r.val + 1 < B.dim n (y.vert n)
  · let s : Fin (B.dim n (y.vert n)) := ⟨r.val + 1, hlt⟩
    have hm1 : ξ.iter hx (m + 1) =
        ξ.iter hy ((s : ℤ) - (ξ.lexEquiv n (y.vert n) (y.finPrefix n) : ℤ)) := by
      have hs : (s : ℤ) - (r : ℤ) = 1 := by dsimp only [s]; omega
      change ξ.iter hx (m + 1) = ξ.iter hy ((s : ℤ) - (r : ℤ))
      rw [hs, ξ.iter_add hx m 1]
    have hval := ξ.finPrefix_iter_eq_of_mem_block hy n s
    rw [← hm1] at hval
    have hval' :
        (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) h₁) ((ξ.iter hx (m + 1)).finPrefix n))).val =
          s.val := by
      cases h₁; exact hval
    have hr' :
        (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) h₀) (y.finPrefix n))).val = r.val := by
      cases h₀; rfl
    rw [hval', hr']
    have hlt_w : r.val + 1 < B.dim n w := by cases h₀; exact hlt
    exact (Nat.mod_eq_of_lt hlt_w).symm
  · have hmax_val : r.val + 1 = B.dim n (y.vert n) := le_antisymm r.isLt (not_lt.1 hlt)
    have hr' :
        (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) h₀) (y.finPrefix n))).val = r.val := by
      cases h₀; rfl
    have hdim_w : r.val + 1 = B.dim n w := by cases h₀; exact hmax_val
    rw [hr', hdim_w, Nat.mod_self]
    have hy_all_max : ∀ j : Fin n, ξ.IsMaxEdge j.1 (y.edge j.1) := by
      have hm := ξ.eq_maxFinPath_iff.1 (ξ.lexEquiv_val_succ_eq_dim_iff.1 hmax_val)
      intro j; simpa using hm j
    have hy_not_max : y ∉ ξ.maxPaths := fun hm ↦ hy (ξ.maxPaths_subset_exceptionalMinMax hm)
    have hn_ge : n ≤ ξ.firstNonMaxLevel hy_not_max := by
      by_contra! hk
      exact ξ.firstNonMaxLevel_spec hy_not_max (hy_all_max ⟨_, hk⟩)
    have hy1_eq : ξ.iter hx (m + 1) = (ξ.vershikSuccEquiv ⟨y, hy_not_max⟩).1 := by
      rw [ξ.iter_add hx m 1, ξ.iter_one]; rfl
    let M := ξ.firstNonMaxLevel hy_not_max + 1
    have hM_lt : (ξ.lexEquiv M (y.vert M) (y.finPrefix M)).val + 1 < B.dim M (y.vert M) :=
      ξ.lexEquiv_val_succ_lt_of_gt_firstNonMaxLevel hy_not_max (Nat.lt_succ_self _)
    have hy1_rep := ξ.vershikSuccEquiv_eq_replacePrefix hy_not_max hM_lt
    have hy1_min : ∀ j : ℕ, j < ξ.firstNonMaxLevel hy_not_max →
        ξ.IsMinEdge j ((ξ.iter hx (m + 1)).edge j) := by
      have hrec : ∀ (N : ℕ) (p q : B.FinPath (N + 1) (y.vert (N + 1))),
          (ξ.lexEquiv (N + 1) (y.vert (N + 1)) q).val =
            (ξ.lexEquiv (N + 1) (y.vert (N + 1)) p).val + 1 →
          (∀ j : Fin N, ξ.IsMaxEdge j.1 (p.1.edge j.castSucc)) →
          ∀ j : Fin N, ξ.IsMinEdge j.1 (q.1.edge j.castSucc) := by
        intro N p q hpq hpmax
        have hp_max : (ξ.lexEquiv N (B.src N (p.1.edge (Fin.last N)))
            ⟨p.1.init, p.1.init_target⟩).val + 1 = B.dim N (B.src N (p.1.edge (Fin.last N))) :=
          ξ.lexEquiv_val_succ_eq_dim_iff.2 (ξ.eq_maxFinPath_iff.2 fun j ↦ by simpa using hpmax j)
        have hinit := ((ξ.lexEquiv_succ_succ_step N (y.vert (N + 1)) p q hpq).2 hp_max).2
        intro j
        have hmin := ξ.isMinEdge_minFinPath_edge N (B.src N (q.1.edge (Fin.last N))) j
        have hqinit : q.1.edge j.castSucc = q.1.init.edge j := rfl
        rw [hqinit, hinit]
        exact hmin
      intro j hj
      let qM := (ξ.lexEquiv M (y.vert M)).symm
        ⟨(ξ.lexEquiv M (y.vert M) (y.finPrefix M)).val + 1, hM_lt⟩
      have hqM_val : (ξ.lexEquiv M (y.vert M) qM).val =
          (ξ.lexEquiv M (y.vert M) (y.finPrefix M)).val + 1 := by
        dsimp only [qM]; rw [(ξ.lexEquiv M (y.vert M)).apply_symm_apply]
      have hqM_min := hrec (ξ.firstNonMaxLevel hy_not_max) (y.finPrefix M) qM hqM_val
        (fun i ↦ ξ.isMaxEdge_lt_firstNonMaxLevel hy_not_max i.2) ⟨j, hj⟩
      have hjM : j < M := Nat.lt_succ_of_lt hj
      have he_eq : (ξ.iter hx (m + 1)).edge j = qM.1.edge ⟨j, hjM⟩ := by
        rw [hy1_eq, hy1_rep, y.replacePrefix_edge_of_lt qM hjM]
      rw [he_eq]
      exact hqM_min
    have hy1_fin_min : (ξ.iter hx (m + 1)).finPrefix n =
        ξ.minFinPath n ((ξ.iter hx (m + 1)).vert n) := by
      rw [ξ.eq_minFinPath_iff]
      intro j
      exact hy1_min j.1 (Nat.lt_of_lt_of_le j.2 hn_ge)
    have hval0 : (ξ.lexEquiv n ((ξ.iter hx (m + 1)).vert n)
        ((ξ.iter hx (m + 1)).finPrefix n)).val = 0 := by
      rw [hy1_fin_min, ξ.lexEquiv_minFinPath_val]
    cases h₁
    exact hval0

theorem lexEquiv_iter_add_nat_mod (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) {n : ℕ} {w : B.V n} {m : ℤ} (k : ℕ)
    (hstay : ∀ j : ℕ, j ≤ k → (ξ.iter hx (m + j)).vert n = w)
    (hm_w : (ξ.iter hx m).vert n = w := by simpa using hstay 0 (Nat.zero_le k)) :
    (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) (hstay k le_rfl))
      ((ξ.iter hx (m + k)).finPrefix n))).val % B.dim n w =
      ((ξ.lexEquiv n w (cast (congrArg (B.FinPath n) hm_w)
        ((ξ.iter hx m).finPrefix n))).val + k) % B.dim n w := by
  have hcast_id : ∀ (t : ℤ) (ht : (ξ.iter hx t).vert n = w),
      (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) ht) ((ξ.iter hx t).finPrefix n))).val =
        (ξ.lexEquiv n ((ξ.iter hx t).vert n) ((ξ.iter hx t).finPrefix n)).val := by
    intro t ht; cases ht; rfl
  have hm0 : m + ((0 : ℕ) : ℤ) = m := add_zero m
  induction k with
  | zero =>
    rw [hcast_id (m + ((0 : ℕ) : ℤ)) (hstay 0 le_rfl), hcast_id m hm_w, Nat.add_zero]
    have hval := ξ.lexEquiv_val_heq (w₁ := (ξ.iter hx (m + ((0 : ℕ) : ℤ))).vert n)
      (w₂ := (ξ.iter hx m).vert n) (p₁ := (ξ.iter hx (m + ((0 : ℕ) : ℤ))).finPrefix n)
      (p₂ := (ξ.iter hx m).finPrefix n) (by rw [hm0]) (by rw [hm0])
    rw [hval]
  | succ k ih =>
    have hstay' : ∀ j : ℕ, j ≤ k → (ξ.iter hx (m + j)).vert n = w :=
      fun j hj ↦ hstay j (Nat.le_succ_of_le hj)
    have hk0 : (ξ.iter hx (m + k)).vert n = w := hstay k (Nat.le_succ k)
    have hk1 : (ξ.iter hx (m + ((k + 1 : ℕ) : ℤ))).vert n = w := hstay (k + 1) le_rfl
    have heq : m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 := by omega
    have hk1' : (ξ.iter hx (m + k + 1)).vert n = w := heq ▸ hk1
    have hstep := ξ.lexEquiv_iter_add_one_mod hx hk0 hk1'
    have hih := ih hstay'
    have hcast_step :
        (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) hk1)
          ((ξ.iter hx (m + ((k + 1 : ℕ) : ℤ))).finPrefix n))).val =
          (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) hk1')
            ((ξ.iter hx (m + k + 1)).finPrefix n))).val := by
      rw [hcast_id (m + ((k + 1 : ℕ) : ℤ)) hk1, hcast_id (m + k + 1) hk1']
      exact ξ.lexEquiv_val_heq (by rw [heq]) (by rw [heq])
    have hmod_step :
        (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) hk1)
          ((ξ.iter hx (m + ((k + 1 : ℕ) : ℤ))).finPrefix n))).val % B.dim n w =
          ((ξ.lexEquiv n w (cast (congrArg (B.FinPath n) hk0)
            ((ξ.iter hx (m + k)).finPrefix n))).val + 1) % B.dim n w := by
      rw [hcast_step, hstep, Nat.mod_mod]
    change (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) hk1)
      ((ξ.iter hx (m + ((k + 1 : ℕ) : ℤ))).finPrefix n))).val % B.dim n w = _
    rw [hmod_step, Nat.add_mod, hih, ← Nat.add_mod, Nat.add_assoc]

/-- Full source-set sweep from an entry at `m₀` (with minimal length-`(n+1)` prefix) up to an
exit at `m₁ > m₀`. -/
theorem exists_source_visit_of_minFinPath_and_exit (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) {n : ℕ} {w : B.V (n + 1)} {m₀ m₁ : ℤ}
    (hm₀ : (ξ.iter hx m₀).vert (n + 1) = w)
    (hmin : (ξ.iter hx m₀).finPrefix (n + 1) =
      cast (congrArg (B.FinPath (n + 1)) hm₀.symm) (ξ.minFinPath (n + 1) w))
    (hlt : m₀ < m₁) (hm₁ : (ξ.iter hx m₁).vert (n + 1) ≠ w) :
    m₀ + (B.dim (n + 1) w : ℤ) ≤ m₁ ∧
      (∀ s : Fin (B.dim (n + 1) w), m₀ + (s : ℤ) ∈ Set.Ico m₀ m₁ ∧
        (ξ.iter hx (m₀ + (s : ℤ))).vert (n + 1) = w) ∧
      ∀ u ∈ B.sourceSet w, ∃ t ∈ Set.Ico m₀ m₁,
        (ξ.iter hx t).vert (n + 1) = w ∧ (ξ.iter hx t).vert n = u := by
  let y := ξ.iter hx m₀
  have hy : y ∉ ξ.exceptionalMinMax := ξ.iter_not_mem_exceptionalMinMax hx m₀
  have hy_rank : (ξ.lexEquiv (n + 1) (y.vert (n + 1)) (y.finPrefix (n + 1))).val = 0 := by
    have hpre : (y.finPrefix (n + 1)).1 = (ξ.minFinPath (n + 1) w).1 := by
      have hc := congrArg Subtype.val hmin
      have hcast :
          (cast (congrArg (B.FinPath (n + 1)) hm₀.symm) (ξ.minFinPath (n + 1) w)).1 =
            (ξ.minFinPath (n + 1) w).1 := by
        cases hm₀; rfl
      exact hc.trans hcast
    rw [ξ.lexEquiv_val_heq hm₀ hpre, ξ.lexEquiv_minFinPath_val]
  have hblock : ∀ s : Fin (B.dim (n + 1) w), (ξ.iter hx (m₀ + (s : ℤ))).vert (n + 1) = w := by
    intro s
    let s' : Fin (B.dim (n + 1) (y.vert (n + 1))) := ⟨s.1, hm₀.symm ▸ s.2⟩
    have hm_eq : ξ.iter hx (m₀ + (s : ℤ)) =
        ξ.iter hy ((s' : ℤ) - (ξ.lexEquiv (n + 1) (y.vert (n + 1)) (y.finPrefix (n + 1)) : ℤ)) := by
      have hs : (s' : ℤ) - (ξ.lexEquiv (n + 1) (y.vert (n + 1)) (y.finPrefix (n + 1)) : ℤ) =
          (s : ℤ) := by
        rw [hy_rank]; dsimp only [s']; omega
      rw [hs, ξ.iter_add hx m₀ (s : ℤ)]
    rw [hm_eq, ξ.vert_iter_eq_of_mem_block hy (n + 1) s' le_rfl]
    exact hm₀
  have hle : m₀ + (B.dim (n + 1) w : ℤ) ≤ m₁ := by
    by_contra! hgt
    have hm₁_ge : m₀ ≤ m₁ := le_of_lt hlt
    lift (m₁ - m₀) to ℕ using (sub_nonneg.2 hm₁_ge) with k hk
    have hk_lt : k < B.dim (n + 1) w := by omega
    have hm₁_eq : m₁ = m₀ + (k : ℤ) := by omega
    rw [hm₁_eq] at hm₁
    exact hm₁ (hblock ⟨k, hk_lt⟩)
  refine ⟨hle, fun s ↦ ⟨⟨by omega, lt_of_lt_of_le (by omega) hle⟩, hblock s⟩, fun u hu ↦ ?_⟩
  obtain ⟨p, hp_src⟩ := exists_finPath_src_last_eq B hu
  let s := ξ.lexEquiv (n + 1) w p
  refine ⟨m₀ + (s : ℤ), ⟨by omega, lt_of_lt_of_le (by omega) hle⟩, hblock s, ?_⟩
  let s' : Fin (B.dim (n + 1) (y.vert (n + 1))) := ⟨s.1, hm₀.symm ▸ s.2⟩
  have hm_eq : ξ.iter hx (m₀ + (s : ℤ)) =
      ξ.iter hy ((s' : ℤ) - (ξ.lexEquiv (n + 1) (y.vert (n + 1)) (y.finPrefix (n + 1)) : ℤ)) := by
    have hs : (s' : ℤ) - (ξ.lexEquiv (n + 1) (y.vert (n + 1)) (y.finPrefix (n + 1)) : ℤ) =
        (s : ℤ) := by
      rw [hy_rank]; dsimp only [s']; omega
    rw [hs, ξ.iter_add hx m₀ (s : ℤ)]
  have hp' : ((ξ.lexEquiv (n + 1) (y.vert (n + 1))).symm s').1 = p.1 := by
    have hsub :
        (⟨p.1, p.2.trans hm₀.symm⟩ : B.FinPath (n + 1) (y.vert (n + 1))) =
          (ξ.lexEquiv (n + 1) (y.vert (n + 1))).symm s' := by
      apply (ξ.lexEquiv (n + 1) (y.vert (n + 1))).injective
      ext
      rw [(ξ.lexEquiv (n + 1) (y.vert (n + 1))).apply_symm_apply]
      exact ξ.lexEquiv_val_heq hm₀ (p₁ := ⟨p.1, p.2.trans hm₀.symm⟩) (p₂ := p) rfl
    exact congrArg Subtype.val hsub.symm
  rw [hm_eq, ξ.iter_sub_lexEquiv_eq_replacePrefix hy (n + 1) s']
  rw [← (y.replacePrefix ((ξ.lexEquiv (n + 1) (y.vert (n + 1))).symm s')).src_edge n,
    y.replacePrefix_edge_of_lt _ (Nat.lt_succ_self n)]
  have he_eq :
      (((ξ.lexEquiv (n + 1) (y.vert (n + 1))).symm s').1.edge ⟨n, Nat.lt_succ_self n⟩) =
        p.1.edge (Fin.last n) :=
    congrArg (fun r : B.RootPath (n + 1) ↦ r.edge (Fin.last n)) hp'
  rw [he_eq]
  exact hp_src

/-- Full source-set sweep across any bounded stay `(m_prev, m_next)` at `w : B.V (n + 1)`. -/
theorem exists_source_visit_of_bounded_stay (ξ : EdgeOrdering B) {x : B.PathSpace}
    (hx : x ∉ ξ.exceptionalMinMax) {n : ℕ} {w : B.V (n + 1)}
    {m_prev m_mid m_next : ℤ} (h1 : m_prev < m_mid) (h2 : m_mid < m_next)
    (hp : (ξ.iter hx m_prev).vert (n + 1) ≠ w)
    (hm : (ξ.iter hx m_mid).vert (n + 1) = w)
    (hn : (ξ.iter hx m_next).vert (n + 1) ≠ w) :
    ∀ u ∈ B.sourceSet w, ∃ t ∈ Set.Ioo m_prev m_next,
      (ξ.iter hx t).vert (n + 1) = w ∧ (ξ.iter hx t).vert n = u := by
  classical
  let P : ℕ → Prop := fun d ↦ m_prev ≤ m_mid - d ∧ (ξ.iter hx (m_mid - d)).vert (n + 1) ≠ w
  have hex : ∃ d : ℕ, P d := by
    lift (m_mid - m_prev) to ℕ using (sub_nonneg.2 (le_of_lt h1)) with d hd
    refine ⟨d, by omega, ?_⟩
    have heq : m_mid - (d : ℤ) = m_prev := by omega
    rwa [heq]
  let d₀ := Nat.find hex
  have hd₀ : P d₀ := Nat.find_spec hex
  have hd₀_pos : 0 < d₀ := by
    by_contra hzero
    have hz : d₀ = 0 := Nat.eq_zero_of_not_pos hzero
    have hne0 : (ξ.iter hx (m_mid - (d₀ : ℤ))).vert (n + 1) ≠ w := hd₀.2
    rw [hz] at hne0
    simp only [Nat.cast_zero, sub_zero] at hne0
    exact hne0 hm
  let m₀ : ℤ := m_mid - ((d₀ - 1 : ℕ) : ℤ)
  have hm₀_eq : (ξ.iter hx m₀).vert (n + 1) = w := by
    by_contra hne
    have hlt_d : d₀ - 1 < d₀ := Nat.sub_lt hd₀_pos Nat.one_pos
    exact Nat.find_min hex hlt_d ⟨by omega, hne⟩
  have hm₀_pred_ne : (ξ.iter hx (m₀ - 1)).vert (n + 1) ≠ w := by
    have heq : m₀ - 1 = m_mid - (d₀ : ℤ) := by dsimp only [m₀]; omega
    rw [heq]
    exact hd₀.2
  have hmin : (ξ.iter hx m₀).finPrefix (n + 1) =
      cast (congrArg (B.FinPath (n + 1)) hm₀_eq.symm) (ξ.minFinPath (n + 1) w) := by
    have hfin := ξ.finPrefix_eq_minFinPath_of_vert_pred_ne hx (n + 1) m₀
      (by rw [hm₀_eq]; exact hm₀_pred_ne)
    apply Subtype.ext
    have h1 := congrArg Subtype.val hfin
    have h2 : ∀ {u : B.V (n + 1)} (hu : u = w),
        (cast (congrArg (B.FinPath (n + 1)) hu.symm) (ξ.minFinPath (n + 1) w)).1 =
          (ξ.minFinPath (n + 1) w).1 := by
      intro u hu; subst hu; rfl
    have h3 : ∀ {u : B.V (n + 1)} (hu : u = w),
        (ξ.minFinPath (n + 1) u).1 = (ξ.minFinPath (n + 1) w).1 := by
      intro u hu; subst hu; rfl
    exact h1.trans ((h3 hm₀_eq).trans (h2 hm₀_eq).symm)
  have hm₀_lt_m_next : m₀ < m_next := by
    have : m₀ ≤ m_mid := by dsimp only [m₀]; omega
    omega
  have hm_prev_lt_m₀ : m_prev < m₀ := by
    have hle : m_prev ≤ m_mid - (d₀ : ℤ) := hd₀.1
    dsimp only [m₀]; omega
  obtain ⟨_, _, hsweep⟩ :=
    ξ.exists_source_visit_of_minFinPath_and_exit hx hm₀_eq hmin hm₀_lt_m_next hn
  intro u hu
  obtain ⟨t, ht, htv1, htv0⟩ := hsweep u hu
  exact ⟨t, ⟨lt_of_lt_of_le hm_prev_lt_m₀ ht.1, ht.2⟩, htv1, htv0⟩

end BlockProgressionAndSweep

section BaireCategory

variable {B : BratteliDiagram.{u, v}}

private lemma exists_distinct_reaches_tgt_of_two_outDeg {B : BratteliDiagram.{u, v}}
    (hconn : B.IsConnected) (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v)
    (r : ℕ) (v : B.V r) :
    ∃ (k : ℕ) (_ : r ≤ k) (w : B.V (k + 1)) (f₁ f₂ : B.E k),
      f₁ ≠ f₂ ∧ B.tgt k f₁ = w ∧ B.tgt k f₂ = w ∧
      B.Reaches r k v (B.src k f₁) ∧ B.Reaches r k v (B.src k f₂) := by
  classical
  have h2 : 1 < @Fintype.card (B.outEdges r v) (Fintype.ofFinite (B.outEdges r v)) := by
    let _ : Fintype (B.outEdges r v) := Fintype.ofFinite (B.outEdges r v)
    rw [← Nat.card_eq_fintype_card, ← B.outDeg_def]
    exact hdeg r v
  let _ : Fintype (B.outEdges r v) := Fintype.ofFinite (B.outEdges r v)
  obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, he_ne⟩ := Fintype.one_lt_card_iff.1 h2
  have he12 : e₁ ≠ e₂ := fun h ↦ he_ne (Subtype.ext h)
  by_cases hsame : B.tgt r e₁ = B.tgt r e₂
  · refine ⟨r, le_rfl, B.tgt r e₁, e₁, e₂, he12, rfl, hsame.symm, ?_, ?_⟩
    · rw [he₁]; exact .refl v
    · rw [he₂]; exact .refl v
  · let P : ℕ → Prop := fun m ↦ r + 1 < m ∧
      ∃ w : B.V m, B.Reaches (r + 1) m (B.tgt r e₁) w ∧ B.Reaches (r + 1) m (B.tgt r e₂) w
    have hex : ∃ m : ℕ, P m :=
      (B.isConnected_iff.1 hconn) (r + 1) (B.tgt r e₁) (B.tgt r e₂)
    let m₀ := Nat.find hex
    have hm₀ : P m₀ := Nat.find_spec hex
    have hm₀_gt : r + 1 < m₀ := hm₀.1
    obtain ⟨k, hk_eq⟩ : ∃ k, m₀ = k + 1 := ⟨m₀ - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hrk : r + 1 ≤ k := by omega
    obtain ⟨w₀, hw₁₀, hw₂₀⟩ := hm₀.2
    let w : B.V (k + 1) := cast (congrArg B.V hk_eq) w₀
    have hw₁ : B.Reaches (r + 1) (k + 1) (B.tgt r e₁) w := by
      have hcast_reaches : ∀ (m' : ℕ) (hm' : m' = k + 1) (u : B.V m')
          (_ : B.Reaches (r + 1) m' (B.tgt r e₁) u),
          B.Reaches (r + 1) (k + 1) (B.tgt r e₁) (cast (congrArg B.V hm') u) := by
        intro m' hm' u hu; subst hm'; exact hu
      exact hcast_reaches m₀ hk_eq w₀ hw₁₀
    have hw₂ : B.Reaches (r + 1) (k + 1) (B.tgt r e₂) w := by
      have hcast_reaches : ∀ (m' : ℕ) (hm' : m' = k + 1) (u : B.V m')
          (_ : B.Reaches (r + 1) m' (B.tgt r e₂) u),
          B.Reaches (r + 1) (k + 1) (B.tgt r e₂) (cast (congrArg B.V hm') u) := by
        intro m' hm' u hu; subst hm'; exact hu
      exact hcast_reaches m₀ hk_eq w₀ hw₂₀
    have hsplit : ∀ {u : B.V (r + 1)}, B.Reaches (r + 1) (k + 1) u w →
        ∃ f : B.E k, B.tgt k f = w ∧ B.Reaches (r + 1) k u (B.src k f) := by
      intro u hu
      have haux : ∀ {n : ℕ} {w' : B.V n}, B.Reaches (r + 1) n u w' → n = k + 1 →
          ∃ f : B.E k, HEq (B.tgt k f) w' ∧
            B.Reaches (r + 1) k u (B.src k f) := by
        intro n w' h hn
        cases h with
        | refl => exact absurd hn (by omega)
        | @step m' u' _ h' f hf =>
          have hn' : m' = k := Nat.succ.inj hn
          subst hn'
          exact ⟨f, HEq.rfl, hf ▸ h'⟩
      obtain ⟨f, hfw, hrf⟩ := haux hu rfl
      exact ⟨f, eq_of_heq hfw, hrf⟩
    obtain ⟨f₁, hf₁_tgt, hf₁_reach⟩ := hsplit hw₁
    obtain ⟨f₂, hf₂_tgt, hf₂_reach⟩ := hsplit hw₂
    have hf12 : f₁ ≠ f₂ := by
      intro hfeq
      subst hfeq
      rcases eq_or_lt_of_le hrk with hrk_eq | hrk_lt
      · have hk1 : k = r + 1 := hrk_eq.symm
        subst hk1
        have h1 := B.reaches_self_iff.1 hf₁_reach
        have h2 := B.reaches_self_iff.1 hf₂_reach
        exact hsame (h1.trans h2.symm)
      · exact Nat.find_min hex (by omega : k < m₀)
          ⟨hrk_lt, B.src k f₁, hf₁_reach, hf₂_reach⟩
    have hr₁ : B.Reaches r (r + 1) v (B.tgt r e₁) := (BratteliDiagram.Reaches.refl v).step e₁ he₁
    have hr₂ : B.Reaches r (r + 1) v (B.tgt r e₂) := (BratteliDiagram.Reaches.refl v).step e₂ he₂
    exact ⟨k, Nat.le_of_succ_le hrk, w, f₁, f₂, hf12, hf₁_tgt, hf₂_tgt,
      hr₁.trans hf₁_reach, hr₂.trans hf₂_reach⟩

private lemma isNowhereDense_closed_level_tail_min (ξ : EdgeOrdering B) (hconn : B.IsConnected)
    (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v) (N : ℕ) :
    IsNowhereDense {x : B.PathSpace | ∀ k ≥ N, ξ.IsMinEdge k (x.edge k)} := by
  classical
  let F : Set B.PathSpace := {x | ∀ k ≥ N, ξ.IsMinEdge k (x.edge k)}
  have hFc : IsClosed F := by
    have heq : F = ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x : B.PathSpace | ξ.IsMinEdge k (x.edge k)} := by
      ext x; simp [F]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ ?_
    rw [← isOpen_compl_iff]
    exact isOpen_edge_prop B k (fun e ↦ ¬ ξ.IsMinEdge k e)
  rw [hFc.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro x hx_int
  obtain ⟨m, hm_sub⟩ := (B.isOpen_iff_forall_exists_cylinder.1 isOpen_interior) x hx_int
  have hsubF : B.cylinder (x.prefixPath m) ⊆ F := hm_sub.trans interior_subset
  let r := max m N
  let β : B.FinPath r (x.vert r) := x.finPrefix r
  obtain ⟨k, hrk, w, f₁, f₂, hf12, hf₁_tgt, hf₂_tgt, hr₁, hr₂⟩ :=
    exists_distinct_reaches_tgt_of_two_outDeg hconn hdeg r (x.vert r)
  have hf_nonmin : ¬ ξ.IsMinEdge k f₁ ∨ ¬ ξ.IsMinEdge k f₂ := by
    by_contra! hboth
    have h1 := ξ.isMinEdge_iff_eq_minEdge.1 hboth.1
    have h2 := ξ.isMinEdge_iff_eq_minEdge.1 hboth.2
    rw [hf₁_tgt] at h1
    rw [hf₂_tgt] at h2
    exact hf12 (h1.trans h2.symm)
  let pick : {f : B.E k // B.tgt k f = w ∧ B.Reaches r k (x.vert r) (B.src k f) ∧
      ¬ ξ.IsMinEdge k f} :=
    if h1 : ¬ ξ.IsMinEdge k f₁ then ⟨f₁, hf₁_tgt, hr₁, h1⟩
    else ⟨f₂, hf₂_tgt, hr₂, hf_nonmin.resolve_left h1⟩
  obtain ⟨q, hq_take⟩ := pick.2.2.1.exists_finPath_take_eq β
  let q' : B.RootPath (k + 1) := q.1.snoc pick.1 q.2
  let z := q'.extend
  have hz_q : z ∈ B.cylinder q.1 := by
    rw [BratteliDiagram.mem_cylinder_iff, ← z.prefixPath_take (Nat.le_succ k),
      q'.extend_prefixPath, BratteliDiagram.RootPath.take_snoc_of_le le_rfl q.1 pick.1 q.2,
      q.1.take_self]
  have hz_r : z ∈ B.cylinder (x.prefixPath r) := by
    have hz_take := B.cylinder_subset_cylinder_take hrk q.1 hz_q
    rwa [hq_take] at hz_take
  have hz_cyl : z ∈ B.cylinder (x.prefixPath m) := by
    have hz_take := B.cylinder_subset_cylinder_take (le_max_left m N) (x.prefixPath r) hz_r
    rw [x.prefixPath_take (le_max_left m N)] at hz_take
    exact hz_take
  have hzF : z ∈ F := hsubF hz_cyl
  have hzk_edge : z.edge k = pick.1 := by
    have he := congrArg (fun p : B.RootPath (k + 1) ↦ p.edge (Fin.last k)) q'.extend_prefixPath
    change (z.prefixPath (k + 1)).edge (Fin.last k) = _ at he
    simpa [q'] using he
  have hzk_min : ξ.IsMinEdge k (z.edge k) := hzF k ((le_max_right m N).trans hrk)
  rw [hzk_edge] at hzk_min
  exact pick.2.2.2 hzk_min

/-- Under `B.IsConnected` and out-degree `≥ 2` at every vertex, the closed set `ξ.minPaths` is
nowhere dense in `B.PathSpace`. -/
theorem isNowhereDense_minPaths (ξ : EdgeOrdering B) (hconn : B.IsConnected)
    (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v) : IsNowhereDense ξ.minPaths := by
  have hsub : ξ.minPaths ⊆ {x : B.PathSpace | ∀ k ≥ 0, ξ.IsMinEdge k (x.edge k)} := by
    intro x hx k _; exact (mem_minPaths_iff.1 hx) k
  exact (ξ.isNowhereDense_closed_level_tail_min hconn hdeg 0).mono hsub

/-- Under `B.IsConnected` and out-degree `≥ 2` at every vertex, the set `ξ.evMinPaths` of
eventually `ξ`-minimal paths is meagre in `B.PathSpace`. -/
theorem isMeagre_evMinPaths (ξ : EdgeOrdering B) (hconn : B.IsConnected)
    (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v) : IsMeagre ξ.evMinPaths := by
  have heq : ξ.evMinPaths = ⋃ N : ℕ, {x : B.PathSpace | ∀ k ≥ N, ξ.IsMinEdge k (x.edge k)} := by
    ext x; simp [mem_evMinPaths_iff]
  rw [heq]
  exact isMeagre_iUnion fun N ↦ (ξ.isNowhereDense_closed_level_tail_min hconn hdeg N).isMeagre

/-- Under `B.IsConnected` and out-degree `≥ 2` at every vertex, the set `ξ.evMaxPaths` of
eventually `ξ`-maximal paths is meagre in `B.PathSpace`. -/
theorem isMeagre_evMaxPaths (ξ : EdgeOrdering B) (hconn : B.IsConnected)
    (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v) : IsMeagre ξ.evMaxPaths := by
  rw [← ξ.op_evMinPaths]
  exact ξ.op.isMeagre_evMinPaths hconn hdeg

/-- Under `B.IsConnected` and out-degree `≥ 2` at every vertex, `ξ.exceptionalMinMax` is meagre
in `B.PathSpace`. -/
theorem isMeagre_exceptionalMinMax (ξ : EdgeOrdering B) (hconn : B.IsConnected)
    (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v) : IsMeagre ξ.exceptionalMinMax := by
  rw [exceptionalMinMax_def]
  exact (ξ.isMeagre_evMinPaths hconn hdeg).union (ξ.isMeagre_evMaxPaths hconn hdeg)

/-- Under `B.IsConnected` and out-degree `≥ 2` at every vertex, `ξ.genericPaths` is residual
(comeagre) in `B.PathSpace`. -/
theorem genericPaths_mem_residual (ξ : EdgeOrdering B) (hconn : B.IsConnected)
    (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v) :
    ξ.genericPaths ∈ residual B.PathSpace := by
  have hdense : {x : B.PathSpace | Dense (B.tailOrbit x)} ∈ residual B.PathSpace :=
    hconn.dense_tailOrbit_mem_residual
  have hcompl : ξ.exceptionalMinMaxᶜ ∈ residual B.PathSpace := by
    simpa [IsMeagre] using ξ.isMeagre_exceptionalMinMax hconn hdeg
  have heq : ξ.genericPaths = {x : B.PathSpace | Dense (B.tailOrbit x)} ∩ ξ.exceptionalMinMaxᶜ := by
    ext x; simp [mem_genericPaths_iff]
  rw [heq]
  exact Filter.inter_mem hdense hcompl

/-- Under `B.IsConnected` and out-degree `≥ 2` at every vertex, `ξ.genericPaths` is dense and
nonempty in `B.PathSpace`. -/
theorem nonempty_genericPaths (ξ : EdgeOrdering B) (hconn : B.IsConnected)
    (hdeg : ∀ (n : ℕ) (v : B.V n), 2 ≤ B.outDeg n v) : ξ.genericPaths.Nonempty :=
  (dense_of_mem_residual (ξ.genericPaths_mem_residual hconn hdeg)).nonempty

end BaireCategory

end EdgeOrdering

/-! ### 5. Concrete `[Nontrivial]` witnesses on `dyadicDiagram` -/

section Examples

private lemma dyadic_inDeg_eq_two (n : ℕ) (w : dyadicDiagram.V (n + 1)) :
    dyadicDiagram.inDeg n w = 2 := by
  rw [dyadicDiagram.inDeg_def]
  have heqv : dyadicDiagram.inEdges n w ≃ Bool :=
    { toFun := Subtype.val
      invFun := fun b ↦ ⟨b, rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv]
  simp

private lemma dyadic_outDeg_eq_two (n : ℕ) (v : dyadicDiagram.V n) :
    dyadicDiagram.outDeg n v = 2 := by
  rw [dyadicDiagram.outDeg_def]
  have heqv : dyadicDiagram.outEdges n v ≃ Bool :=
    { toFun := Subtype.val
      invFun := fun b ↦ ⟨b, rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv]
  simp

/-- Standard incoming-edge ordering on `dyadicDiagram`, mapping `false ↦ 0` and `true ↦ 1`. -/
noncomputable def dyadicOrdering : EdgeOrdering dyadicDiagram where
  label n w :=
    { toFun := fun e ↦ cond (e.1 : Bool) ⟨1, by rw [dyadic_inDeg_eq_two]; decide⟩
        ⟨0, dyadicDiagram.inDeg_pos n w⟩
      invFun := fun i ↦ ⟨decide (i.1 = 1), rfl⟩
      left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        have hi2 : i < 2 := by simpa [dyadic_inDeg_eq_two] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl }

@[simp]
theorem dyadicOrdering_isMinEdge_iff (n : ℕ) (b : dyadicDiagram.E n) :
    dyadicOrdering.IsMinEdge n b ↔ b = false := by
  rw [EdgeOrdering.isMinEdge_iff, EdgeOrdering.edgeRank_def]
  have hb : b = true ∨ b = false := Bool.eq_false_or_eq_true b
  rcases hb with rfl | rfl
  · change (cond true (1 : ℕ) 0) = 0 ↔ true = false; decide
  · change (cond false (1 : ℕ) 0) = 0 ↔ false = false; decide

@[simp]
theorem dyadicOrdering_isMaxEdge_iff (n : ℕ) (b : dyadicDiagram.E n) :
    dyadicOrdering.IsMaxEdge n b ↔ b = true := by
  rw [EdgeOrdering.isMaxEdge_iff, EdgeOrdering.edgeRank_def]
  have hd : dyadicDiagram.inDeg n (dyadicDiagram.tgt n b) = 2 := dyadic_inDeg_eq_two n _
  have hb : b = true ∨ b = false := Bool.eq_false_or_eq_true b
  rcases hb with rfl | rfl
  · change (cond true (1 : ℕ) 0) + 1 = dyadicDiagram.inDeg n (dyadicDiagram.tgt n true) ↔
      true = true
    rw [hd]; decide
  · change (cond false (1 : ℕ) 0) + 1 = dyadicDiagram.inDeg n (dyadicDiagram.tgt n false) ↔
      false = true
    rw [hd]; decide

/-- Positive witness: `dyadicConstPath false ∈ dyadicOrdering.minPaths` (hence in
`evMinPaths` and `exceptionalMinMax`). -/
theorem dyadicConstPath_false_mem_minPaths :
    dyadicConstPath false ∈ dyadicOrdering.minPaths := by
  rw [EdgeOrdering.mem_minPaths_iff]
  intro n
  rw [dyadicConstPath_edge]
  exact (dyadicOrdering_isMinEdge_iff n false).2 rfl

/-- Positive witness: `dyadicConstPath true ∈ dyadicOrdering.maxPaths` (hence in
`evMaxPaths` and `exceptionalMinMax`). -/
theorem dyadicConstPath_true_mem_maxPaths :
    dyadicConstPath true ∈ dyadicOrdering.maxPaths := by
  rw [EdgeOrdering.mem_maxPaths_iff]
  intro n
  rw [dyadicConstPath_edge]
  exact (dyadicOrdering_isMaxEdge_iff n true).2 rfl

/-- Alternating path `n ↦ decide (Even n)` in `dyadicDiagram.PathSpace`. -/
@[expose] def dyadicAltPath : dyadicDiagram.PathSpace where
  edge n := decide (Even n)
  tgt_eq_src _ := rfl

@[simp, grind =]
theorem dyadicAltPath_edge (n : ℕ) : dyadicAltPath.edge n = decide (Even n) := rfl

/-- Positive generic-path witness: `dyadicAltPath ∈ dyadicOrdering.genericPaths`. -/
theorem dyadicAltPath_mem_genericPaths :
    dyadicAltPath ∈ dyadicOrdering.genericPaths := by
  rw [EdgeOrdering.mem_genericPaths_iff]
  refine ⟨dense_tailOrbit_dyadicDiagram dyadicAltPath, ?_⟩
  rw [EdgeOrdering.mem_exceptionalMinMax_iff, EdgeOrdering.mem_evMinPaths_iff,
    EdgeOrdering.mem_evMaxPaths_iff]
  rintro (⟨N, hmin⟩ | ⟨N, hmax⟩)
  · have h := hmin (2 * N) (by omega)
    rw [dyadicAltPath_edge] at h
    have h' := (dyadicOrdering_isMinEdge_iff (2 * N) (decide (Even (2 * N)))).1 h
    have hev : Even (2 * N) := ⟨N, by omega⟩
    simp [hev] at h'
  · have h := hmax (2 * N + 1) (by omega)
    rw [dyadicAltPath_edge] at h
    have h' := (dyadicOrdering_isMaxEdge_iff (2 * N + 1) (decide (Even (2 * N + 1)))).1 h
    have hodd : ¬ Even (2 * N + 1) := fun ⟨k, hk⟩ ↦ by omega
    simp [hodd] at h'

/-- Negative witness: `dyadicConstPath false ∉ dyadicOrdering.genericPaths`. -/
theorem dyadicConstPath_false_not_mem_genericPaths :
    dyadicConstPath false ∉ dyadicOrdering.genericPaths :=
  fun hx ↦ (EdgeOrdering.mem_genericPaths_iff.1 hx).2
    (EdgeOrdering.minPaths_subset_exceptionalMinMax dyadicOrdering
      dyadicConstPath_false_mem_minPaths)

/-- Comeagerness witness on `dyadicDiagram`: `dyadicOrdering.genericPaths` is residual. -/
theorem dyadicOrdering_genericPaths_mem_residual :
    dyadicOrdering.genericPaths ∈ residual dyadicDiagram.PathSpace :=
  dyadicOrdering.genericPaths_mem_residual dyadicDiagram_isConnected
    fun n v ↦ by rw [dyadic_outDeg_eq_two]

end Examples

end PaperLib.Dynamics
