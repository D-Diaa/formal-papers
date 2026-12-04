module

public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Dynamics.Interval.Sharkovskii.Coppel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coppel's Convergence Theorem for Interval Self-Maps

This module establishes Coppel's 1955 convergence theorem for continuous self-maps of closed
intervals in densely ordered conditionally complete linear orders equipped with the order topology,
extending `PaperLib.Dynamics.coppel_tfae` from `PaperLib.Dynamics.Interval.Sharkovskii.Coppel`
with global orbit convergence under standard Lean axioms:

1. **Orbit limits are fixed points**: if the forward orbit $(f^{[n]}(x))_{n \ge 0}$ of a point
   $x \in [a, b]$ under a continuous self-map $f$ of $[a, b]$ converges to $p$, then
   $p \in \mathrm{Fix}(f) \cap [a, b]$ (`Dynamics.mem_fixedPoints_inter_Icc_of_tendsto_iterate`).
2. **Strict orbit separation**: when $\mathrm{Fix}(f^{[2]}) \cap [a, b] = \mathrm{Fix}(f) \cap
   [a, b]$, every $x \in [a, b]$ with $x < f(x)$ satisfies $x < f^{[n]}(x)$ for all $n \ge 1$
   (`Dynamics.lt_iterate_of_lt_apply_of_fixedPoints_sq_eq`), and dually $f(x) < x$ implies
   $f^{[n]}(x) < x$ for all $n \ge 1$
   (`Dynamics.iterate_lt_of_apply_lt_of_fixedPoints_sq_eq`).
3. **Coppel's convergence theorem and TFAE extension**: under the no-period-$2$ condition
   $\mathrm{Fix}(f^{[2]}) \cap [a, b] = \mathrm{Fix}(f) \cap [a, b]$, every forward orbit starting
   in $[a, b]$ converges to a fixed point in $[a, b]$
   (`Dynamics.tendsto_iterate_of_fixedPoints_sq_eq`), yielding both the equivalence
   `Dynamics.coppel_tendsto_iff_fixedPoints_sq_eq` and the extended five-way equivalence
   `Dynamics.coppel_convergence_tfae`.
4. **Concrete witnesses on $\mathbb{R}$**: convergence of every orbit in $[0, 1]$ for the
   oscillating affine contraction $x \mapsto (1 - x) / 2$
   (`Dynamics.tendsto_iterate_one_sub_div_two`) and the nonlinear logistic map $x \mapsto 2x(1 - x)$
   (`Dynamics.tendsto_iterate_logistic_two`), together with the sharpness involution
   $x \mapsto 1 - x$ (`Dynamics.not_tendsto_iterate_one_sub_zero`).

## Main declarations

- `Dynamics.mem_fixedPoints_inter_Icc_of_tendsto_iterate`
- `Dynamics.lt_iterate_of_lt_apply_of_fixedPoints_sq_eq`
- `Dynamics.iterate_lt_of_apply_lt_of_fixedPoints_sq_eq`
- `Dynamics.tendsto_iterate_of_fixedPoints_sq_eq`
- `Dynamics.coppel_tendsto_iff_fixedPoints_sq_eq`
- `Dynamics.coppel_convergence_tfae`
- `Dynamics.tendsto_iterate_one_sub_div_two`
- `Dynamics.tendsto_iterate_logistic_two`
- `Dynamics.not_tendsto_iterate_one_sub_zero`

## Source correspondence

- W. A. Coppel, *The solution of equations by iteration*, Math. Proc. Cambridge Philos. Soc.
  **51** (1955), 41–43.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter OrderDual
open scoped Topology

section OrbitLimits

/-- If the forward orbit of $x \in [a, b]$ under a continuous self-map $f$ of $[a, b]$ converges
to $p$, then $p \in \mathrm{Fix}(f) \cap [a, b]$. -/
theorem mem_fixedPoints_inter_Icc_of_tendsto_iterate {α : Type*} [Preorder α]
    [TopologicalSpace α] [OrderClosedTopology α] [T2Space α] {f : α → α} {a b x p : α}
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx : x ∈ Icc a b) (hp : Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)) :
    p ∈ fixedPoints f ∩ Icc a b := by
  have hp_mem : p ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto hp (Eventually.of_forall fun n ↦ hmaps.iterate n hx)
  have hp_within : Tendsto (fun n ↦ f^[n] x) atTop (𝓝[Icc a b] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
      (Eventually.of_forall fun n ↦ hmaps.iterate n hx)
  have hfp : Tendsto (fun n ↦ f (f^[n] x)) atTop (𝓝 (f p)) :=
    (hf p hp_mem).tendsto.comp hp_within
  have hshift : Tendsto (fun n ↦ f (f^[n] x)) atTop (𝓝 p) :=
    (hp.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ iterate_succ_apply' f n x
  exact ⟨tendsto_nhds_unique hfp hshift, hp_mem⟩

private lemma exists_transition_ge {S T : Set ℕ} (hcov : ∀ n, n ∈ S ∨ n ∈ T)
    (hS : S.Infinite) (hT : T.Infinite) (N : ℕ) :
    ∃ n ≥ N, n ∈ S ∧ n + 1 ∈ T := by
  classical
  obtain ⟨n₀, hn₀S, hNn₀⟩ := hS.exists_gt N
  obtain ⟨m₁, hm₁T, hn₀m₁⟩ := hT.exists_gt n₀
  have hex : ∃ m, n₀ < m ∧ m ∈ T := ⟨m₁, hn₀m₁, hm₁T⟩
  let m : ℕ := Nat.find hex
  have hm : n₀ < m ∧ m ∈ T := Nat.find_spec hex
  refine ⟨m - 1, by omega, ?_, by rw [Nat.sub_add_cancel (by omega)]; exact hm.2⟩
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hm.1) with heq | hlt
  · exact heq ▸ hn₀S
  · exact (hcov (m - 1)).resolve_right fun hT' ↦ Nat.find_min hex (by omega) ⟨hlt, hT'⟩

private lemma fixedPt_of_tendsto_iterate_sq {α : Type*} [TopologicalSpace α] [T2Space α]
    {f : α → α} {x p : α} (hfix2 : IsFixedPt (f^[2]) x)
    (hp : Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)) :
    IsFixedPt f x := by
  have heven_eq : ∀ n, f^[2 * n] x = x := fun n ↦ by
    rw [iterate_mul]
    exact hfix2.iterate n
  have hodd_eq : ∀ n, f^[2 * n + 1] x = f x := fun n ↦ by
    rw [iterate_succ_apply', heven_eq n]
  have h2_tendsto : Tendsto (fun n ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have h2s_tendsto : Tendsto (fun n ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hxp : x = p := tendsto_nhds_unique tendsto_const_nhds ((hp.comp h2_tendsto).congr heven_eq)
  have hfxp : f x = p :=
    tendsto_nhds_unique tendsto_const_nhds ((hp.comp h2s_tendsto).congr hodd_eq)
  exact hfxp.trans hxp.symm

private lemma apply_eq_of_tendsto_transitions {α : Type*} [Preorder α] [TopologicalSpace α]
    [T2Space α] {f : α → α} {a b x p' q' : α} {S T : Set ℕ}
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx : x ∈ Icc a b) (hp'_ab : p' ∈ Icc a b)
    (hS_tendsto : Tendsto (fun n ↦ f^[n] x) (atTop ⊓ 𝓟 S) (𝓝 p'))
    (hT_tendsto : Tendsto (fun n ↦ f^[n] x) (atTop ⊓ 𝓟 T) (𝓝 q'))
    (htrans : ∀ N, ∃ n ≥ N, n ∈ S ∧ n + 1 ∈ T) :
    f p' = q' := by
  let Trans : Set ℕ := {n | n ∈ S ∧ n + 1 ∈ T}
  let l : Filter ℕ := atTop ⊓ 𝓟 Trans
  have hl : l.NeBot := inf_principal_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hU
    obtain ⟨n, hnN, hnS, hnT⟩ := htrans N
    exact ⟨n, hN n hnN, hnS, hnT⟩
  have hu_l : Tendsto (fun n ↦ f^[n] x) l (𝓝[Icc a b] p') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hS_tendsto.mono_left (inf_le_inf_left _ (principal_mono.mpr fun _ h ↦ h.1)))
      (Eventually.of_forall fun n ↦ hmaps.iterate n hx)
  have hfp' : Tendsto (fun n ↦ f^[n + 1] x) l (𝓝 (f p')) :=
    ((hf p' hp'_ab).tendsto.comp hu_l).congr fun n ↦ (iterate_succ_apply' f n x).symm
  have hsucc : Tendsto (· + 1) l (atTop ⊓ 𝓟 T) :=
    tendsto_inf.mpr
      ⟨(tendsto_add_atTop_nat 1).mono_left inf_le_left,
       tendsto_principal.mpr (eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h.2))⟩
  exact tendsto_nhds_unique hfp' (hT_tendsto.comp hsucc)

end OrbitLimits

section CoppelConvergence

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

/-- **Coppel's strict orbit separation (ascending)**: if $f$ continuously maps $[a, b]$ ($a \le b$)
into itself with $\mathrm{Fix}(f^{[2]}) \cap [a, b] = \mathrm{Fix}(f) \cap [a, b]$, then every
$x \in [a, b]$ with $x < f(x)$ satisfies $x < f^{[n]}(x)$ for all $n \ge 1$. -/
theorem lt_iterate_of_lt_apply_of_fixedPoints_sq_eq {f : α → α} {a b x : α} {n : ℕ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b)
    (hx : x ∈ Icc a b) (hfx : x < f x) (hn : 1 ≤ n) :
    x < f^[n] x := by
  classical
  by_contra hle
  have hex : ∃ k, 1 ≤ k ∧ f^[k] x ≤ x := ⟨n, hn, le_of_not_gt hle⟩
  let N : ℕ := Nat.find hex
  have hN : 1 ≤ N ∧ f^[N] x ≤ x := Nat.find_spec hex
  have hN_min : ∀ k < N, 1 ≤ k → x < f^[k] x := fun k hk hk1 ↦ by
    by_contra hle'
    exact Nat.find_min hex hk ⟨hk1, le_of_not_gt hle'⟩
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt2
    have hN1 : N = 1 := by omega
    rw [hN1, iterate_one] at hN
    exact hfx.not_ge hN.2
  let v : α := f^[N - 1] x
  have hx_lt_v : x < v := hN_min (N - 1) (by omega) (by omega)
  have hfv_eq : f v = f^[N] x := by
    change f (f^[N - 1] x) = f^[N] x
    rw [← iterate_succ_apply' f (N - 1) x, show (N - 1).succ = N by omega]
  have hfv_le_x : f v ≤ x := hfv_eq ▸ hN.2
  have hm_ex : ∃ m, 1 ≤ m ∧ v ≤ f^[m] x := ⟨N - 1, by omega, le_rfl⟩
  let M : ℕ := Nat.find hm_ex
  have hM : 1 ≤ M ∧ v ≤ f^[M] x := Nat.find_spec hm_ex
  have hM_le : M ≤ N - 1 := Nat.find_min' hm_ex ⟨by omega, le_rfl⟩
  let u : α := f^[M - 1] x
  have hx_le_u : x ≤ u := by
    rcases eq_or_lt_of_le hM.1 with hM1 | hM_gt1
    · simp [u, ← hM1]
    · exact (hN_min (M - 1) (by omega) (by omega)).le
  have hu_lt_v : u < v := by
    rcases eq_or_lt_of_le hM.1 with hM1 | hM_gt1
    · simpa [u, ← hM1] using hx_lt_v
    · by_contra hle'
      exact Nat.find_min hm_ex (by omega) ⟨by omega, le_of_not_gt hle'⟩
  have hfu_ge_v : v ≤ f u := by
    have hfu_eq : f u = f^[M] x := by
      change f (f^[M - 1] x) = f^[M] x
      rw [← iterate_succ_apply' f (M - 1) x, show (M - 1).succ = M by omega]
    exact hfu_eq ▸ hM.2
  have hu_ab : u ∈ Icc a b := hmaps.iterate (M - 1) hx
  have hv_ab : v ∈ Icc a b := hmaps.iterate (N - 1) hx
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hu_lt_v.le
    (hf.mono (Icc_subset_Icc hu_ab.1 hv_ab.2)) ⟨hfv_le_x.trans hx_lt_v.le, hfu_ge_v⟩
  have hw_lt_v : w < v :=
    hw.2.lt_of_ne fun heq ↦ (hfv_le_x.trans_lt hx_lt_v).ne (heq ▸ hfw)
  have hw_ab : w ∈ Icc a b := ⟨hu_ab.1.trans hw.1, hw.2.trans hv_ab.2⟩
  have hstep :=
    ((PaperLib.Dynamics.fixedPoints_sq_inter_Icc_eq_iff_step hab hf hmaps).mp hfix2 w hw_ab).1
    (hfw.symm ▸ hw_lt_v)
  exact hstep.not_ge (hfw ▸ (hfv_le_x.trans hx_le_u).trans hw.1)

/-- **Coppel's strict orbit separation (descending)**: if $f$ continuously maps $[a, b]$ ($a \le b$)
into itself with $\mathrm{Fix}(f^{[2]}) \cap [a, b] = \mathrm{Fix}(f) \cap [a, b]$, then every
$x \in [a, b]$ with $f(x) < x$ satisfies $f^{[n]}(x) < x$ for all $n \ge 1$. -/
theorem iterate_lt_of_apply_lt_of_fixedPoints_sq_eq {f : α → α} {a b x : α} {n : ℕ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b)
    (hx : x ∈ Icc a b) (hfx : f x < x) (hn : 1 ≤ n) :
    f^[n] x < x := by
  let g : αᵒᵈ → αᵒᵈ := toDual ∘ f ∘ ofDual
  have hsemi : Function.Semiconj toDual f g := fun _ ↦ rfl
  have hcont_g : ContinuousOn g (Icc (toDual b) (toDual a)) := by
    rw [Icc_toDual]
    exact continuous_toDual.comp_continuousOn (hf.comp continuous_ofDual.continuousOn fun _ hz ↦ hz)
  have hmaps_g : MapsTo g (Icc (toDual b) (toDual a)) (Icc (toDual b) (toDual a)) := by
    intro z hz; rw [Icc_toDual] at hz ⊢; exact hmaps hz
  have hfix2_g : fixedPoints (g^[2]) ∩ Icc (toDual b) (toDual a) =
      fixedPoints g ∩ Icc (toDual b) (toDual a) := by
    ext z; rw [Icc_toDual]
    have hg2 : (g^[2]) z = toDual ((f^[2]) (ofDual z)) := rfl
    have hg1 : g z = toDual (f (ofDual z)) := rfl
    have hiff := Set.ext_iff.mp hfix2 (ofDual z)
    simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, hg2, hg1] at hiff ⊢
    exact hiff
  have hx_dual : toDual x ∈ Icc (toDual b) (toDual a) := by rw [Icc_toDual]; exact hx
  have hres := lt_iterate_of_lt_apply_of_fixedPoints_sq_eq (f := g) hab hcont_g hmaps_g hfix2_g
    hx_dual hfx hn
  exact toDual_lt_toDual.mp (by simpa only [← (hsemi.iterate_right n).eq x] using hres)

/-- **Coppel's convergence theorem** (1955): if $f$ continuously maps $[a, b]$ ($a \le b$) into
itself and satisfies $\mathrm{Fix}(f^{[2]}) \cap [a, b] = \mathrm{Fix}(f) \cap [a, b]$, then for
every $x \in [a, b]$ the forward orbit $(f^{[n]}(x))_{n \ge 0}$ converges to a fixed point of $f$
in $[a, b]$. -/
theorem tendsto_iterate_of_fixedPoints_sq_eq {f : α → α} {a b x : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b)
    (hx : x ∈ Icc a b) :
    ∃ p ∈ fixedPoints f ∩ Icc a b, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p) := by
  suffices ∃ p, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p) by
    obtain ⟨p, hp⟩ := this
    exact ⟨p, mem_fixedPoints_inter_Icc_of_tendsto_iterate hf hmaps hx hp, hp⟩
  let u : ℕ → α := fun n ↦ f^[n] x
  have hu_mem : ∀ n, u n ∈ Icc a b := fun n ↦ hmaps.iterate n hx
  by_cases hfix_orb : ∃ n, u (n + 1) = u n
  · obtain ⟨n, hn⟩ := hfix_orb
    have hfix : IsFixedPt f (u n) := by
      change f (f^[n] x) = f^[n] x
      rwa [← iterate_succ_apply' f n x]
    refine ⟨u n, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_⟩
    have heq : u m = f^[m - n] (u n) := by
      simp only [u, ← iterate_add_apply, Nat.sub_add_cancel hm]
    exact heq.trans (hfix.iterate (m - n))
  push Not at hfix_orb
  let Apos : Set ℕ := {n | u n < u (n + 1)}
  let Aneg : Set ℕ := {n | u (n + 1) < u n}
  have hcov : ∀ n, n ∈ Apos ∨ n ∈ Aneg := fun n ↦ lt_or_gt_of_ne (hfix_orb n).symm
  have hpos_lt : ∀ {n m}, n ∈ Apos → n < m → u n < u m := fun {n m} hn hnm ↦ by
    have hstep : u n < f (u n) := by
      change f^[n] x < f (f^[n] x)
      rwa [← iterate_succ_apply' f n x]
    have heq : u m = f^[m - n] (u n) := by
      simp only [u, ← iterate_add_apply, Nat.sub_add_cancel hnm.le]
    exact heq ▸ lt_iterate_of_lt_apply_of_fixedPoints_sq_eq hab hf hmaps hfix2
      (hu_mem n) hstep (by omega)
  have hneg_gt : ∀ {n m}, n ∈ Aneg → n < m → u m < u n := fun {n m} hn hnm ↦ by
    have hstep : f (u n) < u n := by
      change f (f^[n] x) < f^[n] x
      rwa [← iterate_succ_apply' f n x]
    have heq : u m = f^[m - n] (u n) := by
      simp only [u, ← iterate_add_apply, Nat.sub_add_cancel hnm.le]
    exact heq ▸ iterate_lt_of_apply_lt_of_fixedPoints_sq_eq hab hf hmaps hfix2
      (hu_mem n) hstep (by omega)
  by_cases hpos_fin : Apos.Finite
  · obtain ⟨B, hB⟩ := hpos_fin.bddAbove
    let N : ℕ := B + 1
    have hN_neg : ∀ k, k + N ∈ Aneg := fun k ↦
      (hcov (k + N)).resolve_left fun hk ↦ by have := hB hk; omega
    have hanti : Antitone (fun k ↦ u (k + N)) := fun k l hkl ↦ by
      rcases eq_or_lt_of_le hkl with rfl | hlt
      · exact le_rfl
      · exact (hneg_gt (hN_neg k) (by omega)).le
    have hbdd : BddBelow (range (fun k ↦ u (k + N))) :=
      ⟨a, by rintro _ ⟨k, rfl⟩; exact (hu_mem _).1⟩
    exact ⟨⨅ k, u (k + N), (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf hanti hbdd)⟩
  by_cases hneg_fin : Aneg.Finite
  · obtain ⟨B, hB⟩ := hneg_fin.bddAbove
    let N : ℕ := B + 1
    have hN_pos : ∀ k, k + N ∈ Apos := fun k ↦
      (hcov (k + N)).resolve_right fun hk ↦ by have := hB hk; omega
    have hmono : Monotone (fun k ↦ u (k + N)) := fun k l hkl ↦ by
      rcases eq_or_lt_of_le hkl with rfl | hlt
      · exact le_rfl
      · exact (hpos_lt (hN_pos k) (by omega)).le
    have hbdd : BddAbove (range (fun k ↦ u (k + N))) :=
      ⟨b, by rintro _ ⟨k, rfl⟩; exact (hu_mem _).2⟩
    exact ⟨⨆ k, u (k + N), (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup hmono hbdd)⟩
  have hpos_inf : Apos.Infinite := hpos_fin
  have hneg_inf : Aneg.Infinite := hneg_fin
  have hpos_ne : (u '' Apos).Nonempty := hpos_inf.nonempty.image u
  have hneg_ne : (u '' Aneg).Nonempty := hneg_inf.nonempty.image u
  have hpos_bdd : BddAbove (u '' Apos) := ⟨b, by rintro _ ⟨n, _, rfl⟩; exact (hu_mem n).2⟩
  have hneg_bdd : BddBelow (u '' Aneg) := ⟨a, by rintro _ ⟨n, _, rfl⟩; exact (hu_mem n).1⟩
  let p : α := sSup (u '' Apos)
  let q : α := sInf (u '' Aneg)
  have hp_ab : p ∈ Icc a b := by
    obtain ⟨n₀, hn₀⟩ := hpos_inf.nonempty
    exact ⟨(hu_mem n₀).1.trans (le_csSup hpos_bdd ⟨n₀, hn₀, rfl⟩),
      csSup_le hpos_ne fun _ ⟨n, _, hyn⟩ ↦ hyn ▸ (hu_mem n).2⟩
  have hq_ab : q ∈ Icc a b := by
    obtain ⟨m₀, hm₀⟩ := hneg_inf.nonempty
    exact ⟨le_csInf hneg_ne fun _ ⟨m, _, hym⟩ ↦ hym ▸ (hu_mem m).1,
      (csInf_le hneg_bdd ⟨m₀, hm₀, rfl⟩).trans (hu_mem m₀).2⟩
  have hlow : ∀ c < p, ∀ᶠ n in atTop, c < u n := fun c hc ↦ by
    obtain ⟨_, ⟨n₀, hn₀, rfl⟩, hc'⟩ := exists_lt_of_lt_csSup hpos_ne hc
    exact eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ hc'.trans (hpos_lt hn₀ (by omega))⟩
  have hhigh : ∀ d > q, ∀ᶠ n in atTop, u n < d := fun d hd ↦ by
    obtain ⟨_, ⟨m₀, hm₀, rfl⟩, hd'⟩ := exists_lt_of_csInf_lt hneg_ne hd
    exact eventually_atTop.mpr ⟨m₀ + 1, fun n hn ↦ (hneg_gt hm₀ (by omega)).trans hd'⟩
  have hpos_tendsto : Tendsto u (atTop ⊓ 𝓟 Apos) (𝓝 p) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ (hlow c hc).filter_mono inf_le_left, fun d hd ↦ ?_⟩
    exact eventually_inf_principal.mpr (Eventually.of_forall fun n hn ↦
      (le_csSup hpos_bdd ⟨n, hn, rfl⟩).trans_lt hd)
  have hneg_tendsto : Tendsto u (atTop ⊓ 𝓟 Aneg) (𝓝 q) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ ?_, fun d hd ↦ (hhigh d hd).filter_mono inf_le_left⟩
    exact eventually_inf_principal.mpr (Eventually.of_forall fun n hn ↦
      hc.trans_le (csInf_le hneg_bdd ⟨n, hn, rfl⟩))
  have hfp : f p = q := apply_eq_of_tendsto_transitions hf hmaps hx hp_ab
    hpos_tendsto hneg_tendsto (exists_transition_ge hcov hpos_inf hneg_inf)
  have hfq : f q = p := apply_eq_of_tendsto_transitions hf hmaps hx hq_ab
    hneg_tendsto hpos_tendsto
    (exists_transition_ge (fun n ↦ (hcov n).symm) hneg_inf hpos_inf)
  have hp_fix2 : p ∈ fixedPoints (f^[2]) ∩ Icc a b :=
    ⟨by change f (f p) = p; rw [hfp, hfq], hp_ab⟩
  rw [hfix2] at hp_fix2
  have hpq : q = p := hfp.symm.trans hp_fix2.1
  exact ⟨p, tendsto_order.mpr ⟨hlow, hpq ▸ hhigh⟩⟩

/-- **Coppel's convergence criterion**: for a continuous self-map $f$ of $[a, b]$ ($a \le b$),
every forward orbit in $[a, b]$ converges to a fixed point in $[a, b]$ if and only if
$\mathrm{Fix}(f^{[2]}) \cap [a, b] = \mathrm{Fix}(f) \cap [a, b]$. -/
theorem coppel_tendsto_iff_fixedPoints_sq_eq {f : α → α} {a b : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    (∀ x ∈ Icc a b, ∃ p ∈ fixedPoints f ∩ Icc a b, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)) ↔
      fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b := by
  refine ⟨fun hconv ↦ Subset.antisymm ?_ fun _ ⟨hfx, hx⟩ ↦ ⟨hfx.iterate 2, hx⟩,
    fun hfix2 _ hx ↦ tendsto_iterate_of_fixedPoints_sq_eq hab hf hmaps hfix2 hx⟩
  rintro x ⟨hfx2, hx⟩
  obtain ⟨p, _, hp⟩ := hconv x hx
  exact ⟨fixedPt_of_tendsto_iterate_sq hfx2 hp, hx⟩

/-- Extended **Coppel's theorem** (`List.TFAE` formulation) combining
`PaperLib.Dynamics.coppel_tfae` with global orbit convergence on $[a, b]$ ($a \le b$). -/
theorem coppel_convergence_tfae {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    List.TFAE
      [periodicPts f ∩ Icc a b = fixedPoints f ∩ Icc a b,
       fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b,
       ∀ x ∈ Icc a b, (x < f x → x < f (f x)) ∧ (f x < x → f (f x) < x),
       ∀ x ∈ Icc a b, ∃ p ∈ fixedPoints f ∩ Icc a b, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p),
       ∀ x ∈ Icc a b, ∃ p, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)] := by
  have h123 := PaperLib.Dynamics.coppel_tfae hab hf hmaps
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 4 ↔ 2 := coppel_tendsto_iff_fixedPoints_sq_eq hab hf hmaps
  tfae_have 4 → 5 := fun h x hx ↦ let ⟨p, _, hp⟩ := h x hx; ⟨p, hp⟩
  tfae_have 5 → 4 := fun h x hx ↦
    let ⟨p, hp⟩ := h x hx
    ⟨p, mem_fixedPoints_inter_Icc_of_tendsto_iterate hf hmaps hx hp, hp⟩
  tfae_finish

end CoppelConvergence

section ConcreteWitnesses

/-- Concrete oscillating positive witness on $[0, 1] \subseteq \mathbb{R}$: the affine contraction
$x \mapsto (1 - x) / 2$ has no period-$2$ points in $[0, 1]$, and by Coppel's convergence theorem
every forward orbit starting in $[0, 1]$ converges to $1 / 3$. -/
theorem tendsto_iterate_one_sub_div_two {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ (fun y : ℝ ↦ (1 - y) / 2)^[n] x) atTop (𝓝 (1 / 3 : ℝ)) := by
  let f : ℝ → ℝ := fun y ↦ (1 - y) / 2
  have hf : ContinuousOn f (Icc 0 1) :=
    ((continuous_const.sub continuous_id).div_const 2).continuousOn
  have hmaps : MapsTo f (Icc 0 1) (Icc 0 1) := by
    rintro y ⟨hy0, hy1⟩
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hfix2 : fixedPoints (f^[2]) ∩ Icc 0 1 = fixedPoints f ∩ Icc 0 1 := by
    ext y
    simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, iterate_succ_apply', iterate_zero,
      id_eq, f]
    constructor <;> rintro ⟨heq, hy⟩ <;> exact ⟨by linarith, hy⟩
  obtain ⟨p, ⟨hp_fix, _⟩, hp⟩ :=
    tendsto_iterate_of_fixedPoints_sq_eq (by norm_num) hf hmaps hfix2 hx
  have hp_eq : p = 1 / 3 := by
    change (1 - p) / 2 = p at hp_fix
    linarith
  exact hp_eq ▸ hp

/-- Concrete nonlinear positive witness on $[0, 1] \subseteq \mathbb{R}$: the logistic map
$x \mapsto 2x(1 - x)$ has no period-$2$ points in $[0, 1]$, so by Coppel's convergence theorem
every forward orbit starting in $[0, 1]$ converges to a fixed point in $\{0, 1 / 2\}$. -/
theorem tendsto_iterate_logistic_two {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ ({0, 1 / 2} : Set ℝ),
      Tendsto (fun n ↦ (fun y : ℝ ↦ 2 * y * (1 - y))^[n] x) atTop (𝓝 p) := by
  let f : ℝ → ℝ := fun y ↦ 2 * y * (1 - y)
  have hf : ContinuousOn f (Icc 0 1) :=
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
  have hmaps : MapsTo f (Icc 0 1) (Icc 0 1) := by
    rintro y ⟨hy0, hy1⟩
    refine ⟨by dsimp [f]; nlinarith, by dsimp [f]; nlinarith [sq_nonneg (y - 1 / 2)]⟩
  have hfix2 : fixedPoints (f^[2]) ∩ Icc 0 1 = fixedPoints f ∩ Icc 0 1 := by
    ext y
    simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, iterate_succ_apply', iterate_zero,
      id_eq, f]
    constructor
    · rintro ⟨heq, hy⟩
      have hfac : -y * (2 * y - 1) * ((2 * y - 3 / 2) ^ 2 + 3 / 4) = 0 := by linarith
      have hpos : 0 < (2 * y - 3 / 2) ^ 2 + 3 / 4 := by positivity
      have hprod : -y * (2 * y - 1) = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      exact ⟨by nlinarith, hy⟩
    · rintro ⟨heq, hy⟩
      exact ⟨by rw [heq, heq], hy⟩
  obtain ⟨p, ⟨hp_fix, _⟩, hp⟩ :=
    tendsto_iterate_of_fixedPoints_sq_eq (by norm_num) hf hmaps hfix2 hx
  have hp_mem : p ∈ ({0, 1 / 2} : Set ℝ) := by
    change 2 * p * (1 - p) = p at hp_fix
    have hprod : p * (2 * p - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by change p = 1 / 2; linarith)
  exact ⟨p, hp_mem, hp⟩

/-- Sharpness witness on $[0, 1] \subseteq \mathbb{R}$: the continuous involution $x \mapsto 1 - x$
maps $[0, 1]$ into itself, admits the $2$-cycle $\{0, 1\}$, and fails to converge along the forward
orbit of $0$. -/
theorem not_tendsto_iterate_one_sub_zero :
    fixedPoints ((fun x : ℝ ↦ 1 - x)^[2]) ∩ Icc (0 : ℝ) 1 ≠
      fixedPoints (fun x : ℝ ↦ 1 - x) ∩ Icc (0 : ℝ) 1 ∧
    ¬ ∃ p : ℝ, Tendsto (fun n ↦ (fun x : ℝ ↦ 1 - x)^[n] 0) atTop (𝓝 p) := by
  let g : ℝ → ℝ := fun x ↦ 1 - x
  have hfix2_zero : IsFixedPt (g^[2]) 0 := by
    change 1 - (1 - (0 : ℝ)) = 0
    norm_num
  have hnotfix_zero : ¬ IsFixedPt g 0 := by
    change 1 - (0 : ℝ) ≠ 0
    norm_num
  refine ⟨fun heq ↦ ?_, fun ⟨p, hp⟩ ↦ hnotfix_zero (fixedPt_of_tendsto_iterate_sq hfix2_zero hp)⟩
  have h0_mem : (0 : ℝ) ∈ fixedPoints (g^[2]) ∩ Icc 0 1 := ⟨hfix2_zero, by norm_num⟩
  rw [heq] at h0_mem
  exact hnotfix_zero h0_mem.1

end ConcreteWitnesses

end Dynamics
