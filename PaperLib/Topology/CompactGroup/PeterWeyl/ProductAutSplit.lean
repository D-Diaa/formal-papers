module

public import PaperLib.Topology.CompactGroup.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import PaperLib.Topology.CompactGroup.PeterWeyl.LeviMalcev
import PaperLib.Topology.CompactGroup.PeterWeyl.SimpleLiePinning
import PaperLib.Topology.CompactGroup.PeterWeyl.SimpleLieProduct
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Product Automorphism Splitting and Central-Intersection Closed Supplements

This module proves two structural reductions on the path to Lee's total disconnected supplement
theorem:

1. **Product automorphism splitting (`pi_simple_lie_birkhoffAut_split`)**: for any product
   `∀ i : I, S i` of compact, connected, center-free, abstractly simple finite-dimensional smooth
   real Lie groups, `BirkhoffAut (∀ i, S i)` contains a closed subgroup complementing
   `(BirkhoffAut.conjHom).range`.
2. **Pullback to a central-intersection supplement (`exists_closed_supplement_central_inf`)**:
   for every compact Hausdorff topological group `G`, pulling back along conjugation
   `G →ₜ* BirkhoffAut (G° / Z(G°)) ≃ₜ* BirkhoffAut (∀ i, S i)` produces a closed subgroup `H ≤ G`
   with `G° ⊔ H = ⊤` and `G° ⊓ H` central in `G°`.

## Main declarations

- `TopologicalGroup.pi_simple_lie_birkhoffAut_split`
- `TopologicalGroup.exists_closed_supplement_central_inf`
-/

@[expose] public section

noncomputable section

open Filter Function Set TopologicalSpace Topology
open TauCeti
open scoped ContDiff Pointwise commutatorElement

universe u

namespace TopologicalGroup

section Auxiliaries

private theorem exists_mul_eq_of_normal_sup_eq_top {G : Type*} [Group G] {N H : Subgroup G}
    [hN : N.Normal] (hNH : N ⊔ H = ⊤) (g : G) :
    ∃ n ∈ N, ∃ h ∈ H, n * h = g := by
  let M : Subgroup G :=
    { carrier := {x : G | ∃ n ∈ N, ∃ h ∈ H, n * h = x}
      one_mem' := ⟨1, N.one_mem, 1, H.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro a b ⟨n₁, hn₁, h₁, hh₁, rfl⟩ ⟨n₂, hn₂, h₂, hh₂, rfl⟩
        exact ⟨n₁ * (h₁ * n₂ * h₁⁻¹), N.mul_mem hn₁ (hN.conj_mem n₂ hn₂ h₁),
          h₁ * h₂, H.mul_mem hh₁ hh₂, by group⟩
      inv_mem' := by
        rintro a ⟨n, hn, h, hh, rfl⟩
        exact ⟨h⁻¹ * n⁻¹ * (h⁻¹)⁻¹, hN.conj_mem n⁻¹ (N.inv_mem hn) h⁻¹,
          h⁻¹, H.inv_mem hh, by group⟩ }
  have htop : (⊤ : Subgroup G) ≤ M :=
    hNH ▸ sup_le (fun n hn ↦ ⟨n, hn, 1, H.one_mem, mul_one n⟩)
      (fun h hh ↦ ⟨1, N.one_mem, h, hh, one_mul h⟩)
  exact htop (Subgroup.mem_top g)

private def continuousMulEquivOfBijectiveCompactT2 {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [T2Space B]
    (f : A →ₜ* B) (hf : Function.Bijective f) : A ≃ₜ* B :=
  let e : A ≃* B := MulEquiv.ofBijective f.toMonoidHom hf
  let h : A ≃ₜ B := f.continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with continuous_toFun := f.continuous, continuous_invFun := h.symm.continuous }

private def birkhoffAutCongr {A B : Type*} [Group A] [TopologicalSpace A]
    [LocallyCompactSpace A] [Group B] [TopologicalSpace B]
    (e : A ≃ₜ* B) : BirkhoffAut A →ₜ* BirkhoffAut B := by
  let fHom : BirkhoffAut A →* BirkhoffAut B :=
    { toFun := fun φ ↦
        ⟨(e.symm.trans φ.toContinuousMulEquiv).trans e⟩
      map_one' := BirkhoffAut.ext fun b ↦ e.apply_symm_apply b
      map_mul' := fun φ ψ ↦ BirkhoffAut.ext fun b ↦ by
        change e (φ (ψ (e.symm b))) = e (φ (e.symm (e (ψ (e.symm b)))))
        rw [e.symm_apply_apply] }
  have hf_cont : Continuous fHom := by
    refine BirkhoffAut.continuous_of_continuous_eval ?_
    have heval : Continuous (fun p : BirkhoffAut A × B ↦ e (p.1 (e.symm p.2))) :=
      e.continuous.comp (BirkhoffAut.continuous_eval.comp (continuous_id.prodMap e.symm.continuous))
    exact heval
  exact ⟨fHom, hf_cont⟩

private theorem birkhoffAutCongr_apply {A B : Type*} [Group A] [TopologicalSpace A]
    [LocallyCompactSpace A] [Group B] [TopologicalSpace B]
    (e : A ≃ₜ* B) (φ : BirkhoffAut A) (b : B) :
    birkhoffAutCongr e φ b = e (φ (e.symm b)) := rfl

end Auxiliaries

section ProductAutomorphismSplitting

private theorem exists_unique_coord_of_birkhoffAut_pi
    {I : Type u} [DecidableEq I] {S : I → Type u}
    [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, IsSimpleGroup (S i)]
    (hZ : ∀ i, Subgroup.center (S i) = ⊥)
    (Φ : BirkhoffAut (∀ i, S i)) (i : I) :
    ∃! j : I, ∀ s : S i, s ≠ 1 → Φ (Pi.mulSingle i s) j ≠ 1 := by
  obtain ⟨s₁, hs₁⟩ := exists_ne (1 : S i)
  have hne_single : Pi.mulSingle i s₁ ≠ (1 : ∀ k, S k) := fun h ↦
    hs₁ (by simpa using congrFun h i)
  have hne_img : Φ (Pi.mulSingle i s₁) ≠ 1 := fun h ↦
    hne_single (Φ.toContinuousMulEquiv.injective (h.trans (map_one Φ).symm))
  have hex_j : ∃ j : I, Φ (Pi.mulSingle i s₁) j ≠ 1 := by
    by_contra! hall
    exact hne_img (funext hall)
  obtain ⟨j, hj₁⟩ := hex_j
  let K₁ : Subgroup (S i) :=
    { carrier := {s : S i | Φ (Pi.mulSingle i s) j = 1}
      one_mem' := by simp [Pi.mulSingle_one, map_one]
      mul_mem' := fun {a b} ha hb ↦ by
        change Φ (Pi.mulSingle i (a * b)) j = 1
        rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change Φ (Pi.mulSingle i a⁻¹) j = 1
        rw [Pi.mulSingle_inv, map_inv, Pi.inv_apply, ha, inv_one] }
  have hK₁_norm : K₁.Normal :=
    { conj_mem := fun s hs u ↦ by
        change Φ (Pi.mulSingle i (u * s * u⁻¹)) j = 1
        rw [Pi.mulSingle_mul, Pi.mulSingle_mul, Pi.mulSingle_inv, map_mul, map_mul, map_inv,
          Pi.mul_apply, Pi.mul_apply, Pi.inv_apply]
        have hs' : Φ (Pi.mulSingle i s) j = 1 := hs
        rw [hs', mul_one, mul_inv_cancel] }
  have hK₁_ne_top : K₁ ≠ ⊤ := fun htop ↦ hj₁ (by
    change s₁ ∈ K₁
    rw [htop]
    exact Subgroup.mem_top s₁)
  have hK₁_bot : K₁ = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K₁).resolve_right hK₁_ne_top
  have hj_all : ∀ s : S i, s ≠ 1 → Φ (Pi.mulSingle i s) j ≠ 1 := fun s hs h0 ↦
    hs (Subgroup.mem_bot.mp (hK₁_bot ▸ (h0 : s ∈ K₁)))
  have hother_zero : ∀ (k : I), k ≠ j → ∀ s : S i, Φ (Pi.mulSingle i s) k = 1 := by
    intro k hkj s
    by_contra hnk
    have hnot_cent : Φ (Pi.mulSingle i s) k ∉ Subgroup.center (S k) := fun hc ↦
      hnk (Subgroup.mem_bot.mp (hZ k ▸ hc))
    have hex_t : ∃ t : S k, t * Φ (Pi.mulSingle i s) k ≠ Φ (Pi.mulSingle i s) k * t := by
      by_contra! hall
      exact hnot_cent (Subgroup.mem_center_iff.mpr hall)
    obtain ⟨t, ht⟩ := hex_t
    have hcomm_ne : ⁅Φ (Pi.mulSingle i s) k, t⁆ ≠ 1 := fun h1 ↦
      ht (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    let w : ∀ m, S m := Φ⁻¹ (Pi.mulSingle k t)
    have hΦw : Φ w = Pi.mulSingle k t := Φ.apply_inv_self _
    let c : S i := s * (w i * s⁻¹ * (w i)⁻¹)
    have hsingle_c : Pi.mulSingle i c =
        Pi.mulSingle i s * (w * Pi.mulSingle i s⁻¹ * w⁻¹) := by
      ext m
      by_cases hmi : m = i
      · subst hmi
        simp [c]
      · simp [hmi]
    have hΦc : Φ (Pi.mulSingle i c) =
        Φ (Pi.mulSingle i s) *
          (Pi.mulSingle k t * (Φ (Pi.mulSingle i s))⁻¹ * (Pi.mulSingle k t)⁻¹) := by
      rw [hsingle_c, map_mul, map_mul, map_mul, map_inv, Pi.mulSingle_inv, map_inv, hΦw]
    have hΦc_j : Φ (Pi.mulSingle i c) j = 1 := by
      rw [hΦc]
      simp [hkj.symm]
    have hc1 : c = 1 := Subgroup.mem_bot.mp (hK₁_bot ▸ (hΦc_j : c ∈ K₁))
    have hΦc_k : Φ (Pi.mulSingle i c) k = ⁅Φ (Pi.mulSingle i s) k, t⁆ := by
      rw [hΦc]
      simp [commutatorElement_def, mul_assoc]
    rw [hc1, Pi.mulSingle_one, map_one, Pi.one_apply] at hΦc_k
    exact hcomm_ne hΦc_k.symm
  refine ⟨j, hj_all, fun j' hj' ↦ by_contra fun hne ↦ ?_⟩
  exact hj' s₁ hs₁ (hother_zero j' hne s₁)

private theorem birkhoffAut_pi_apply_eq_single
    {I : Type u} [DecidableEq I] {S : I → Type u}
    [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, IsSimpleGroup (S i)]
    (hZ : ∀ i, Subgroup.center (S i) = ⊥)
    (Φ : BirkhoffAut (∀ i, S i)) (i j : I)
    (hj : ∀ s : S i, s ≠ 1 → Φ (Pi.mulSingle i s) j ≠ 1)
    (x : ∀ k, S k) :
    Φ x j = Φ (Pi.mulSingle i (x i)) j := by
  suffices hzero : ∀ y : ∀ k, S k, y i = 1 → Φ y j = 1 by
    let y : ∀ k, S k := (Pi.mulSingle i (x i))⁻¹ * x
    have hyi : y i = 1 := by simp [y]
    have hx_eq : x = Pi.mulSingle i (x i) * y := by simp [y]
    conv_lhs => rw [hx_eq]
    rw [map_mul, Pi.mul_apply, hzero y hyi, mul_one]
  intro y hyi
  obtain ⟨s₁, hs₁⟩ := exists_ne (1 : S i)
  have hinv_j : (∃ t : S j, t ≠ 1 ∧ Φ⁻¹ (Pi.mulSingle j t) i ≠ 1) := by
    let t₁ : S j := Φ (Pi.mulSingle i s₁) j
    have ht₁ : t₁ ≠ 1 := hj s₁ hs₁
    have hsingle_eq : Φ (Pi.mulSingle i s₁) = Pi.mulSingle j t₁ := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        exact (Pi.mulSingle_eq_same k t₁).symm
      · rw [Pi.mulSingle_eq_of_ne hkj]
        by_contra hnk
        have hnot_c : Φ (Pi.mulSingle i s₁) k ∉ Subgroup.center (S k) := fun hc ↦
          hnk (Subgroup.mem_bot.mp (hZ k ▸ hc))
        have hex_t : ∃ t : S k, t * Φ (Pi.mulSingle i s₁) k ≠ Φ (Pi.mulSingle i s₁) k * t := by
          by_contra! hall
          exact hnot_c (Subgroup.mem_center_iff.mpr hall)
        obtain ⟨t, ht⟩ := hex_t
        have hcomm_ne : ⁅Φ (Pi.mulSingle i s₁) k, t⁆ ≠ 1 := fun h1 ↦
          ht (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
        let w := Φ⁻¹ (Pi.mulSingle k t)
        have hΦw : Φ w = Pi.mulSingle k t := Φ.apply_inv_self _
        let c : S i := s₁ * (w i * s₁⁻¹ * (w i)⁻¹)
        have hsc : Pi.mulSingle i c = Pi.mulSingle i s₁ * (w * Pi.mulSingle i s₁⁻¹ * w⁻¹) := by
          ext m
          by_cases hmi : m = i
          · subst hmi
            simp [c]
          · simp [hmi]
        have hΦc : Φ (Pi.mulSingle i c) =
            Φ (Pi.mulSingle i s₁) *
              (Pi.mulSingle k t * (Φ (Pi.mulSingle i s₁))⁻¹ * (Pi.mulSingle k t)⁻¹) := by
          rw [hsc, map_mul, map_mul, map_mul, map_inv, Pi.mulSingle_inv, map_inv, hΦw]
        have hc_ne : c ≠ 1 := fun hc1 ↦ by
          have hk_val : Φ (Pi.mulSingle i c) k = ⁅Φ (Pi.mulSingle i s₁) k, t⁆ := by
            rw [hΦc]
            simp [commutatorElement_def, mul_assoc]
          rw [hc1, Pi.mulSingle_one, map_one, Pi.one_apply] at hk_val
          exact hcomm_ne hk_val.symm
        have hj_val : Φ (Pi.mulSingle i c) j = 1 := by
          rw [hΦc]
          simp [Ne.symm hkj]
        exact hj c hc_ne hj_val
    refine ⟨t₁, ht₁, ?_⟩
    rw [← hsingle_eq, Φ.inv_apply_self]
    simpa using hs₁
  obtain ⟨t₁, _, hinv_t₁⟩ := hinv_j
  obtain ⟨i₀, hi₀, _⟩ := exists_unique_coord_of_birkhoffAut_pi hZ Φ⁻¹ j
  have hi₀_eq : i₀ = i := by
    by_contra hne_i
    have hnot_c : Φ⁻¹ (Pi.mulSingle j t₁) i ∉ Subgroup.center (S i) := fun hc ↦
      hinv_t₁ (Subgroup.mem_bot.mp (hZ i ▸ hc))
    have hex_u : ∃ u : S i, u * Φ⁻¹ (Pi.mulSingle j t₁) i ≠ Φ⁻¹ (Pi.mulSingle j t₁) i * u := by
      by_contra! hall
      exact hnot_c (Subgroup.mem_center_iff.mpr hall)
    obtain ⟨u, hu⟩ := hex_u
    have hcomm_ne : ⁅Φ⁻¹ (Pi.mulSingle j t₁) i, u⁆ ≠ 1 := fun h1 ↦
      hu (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    let w := Φ (Pi.mulSingle i u)
    have hΦinv_w : Φ⁻¹ w = Pi.mulSingle i u := Φ.inv_apply_self _
    let c : S j := t₁ * (w j * t₁⁻¹ * (w j)⁻¹)
    have hsc : Pi.mulSingle j c = Pi.mulSingle j t₁ * (w * Pi.mulSingle j t₁⁻¹ * w⁻¹) := by
      ext m
      by_cases hmj : m = j
      · subst hmj
        simp [c]
      · simp [hmj]
    have hΦc : Φ⁻¹ (Pi.mulSingle j c) =
        Φ⁻¹ (Pi.mulSingle j t₁) *
          (Pi.mulSingle i u * (Φ⁻¹ (Pi.mulSingle j t₁))⁻¹ * (Pi.mulSingle i u)⁻¹) := by
      rw [hsc, map_mul, map_mul, map_mul, map_inv, Pi.mulSingle_inv, map_inv, hΦinv_w]
    have hc_ne : c ≠ 1 := fun hc1 ↦ by
      have hi_val : Φ⁻¹ (Pi.mulSingle j c) i = ⁅Φ⁻¹ (Pi.mulSingle j t₁) i, u⁆ := by
        rw [hΦc]
        simp [commutatorElement_def, mul_assoc]
      rw [hc1, Pi.mulSingle_one, map_one, Pi.one_apply] at hi_val
      exact hcomm_ne hi_val.symm
    have hi₀_val : Φ⁻¹ (Pi.mulSingle j c) i₀ = 1 := by
      rw [hΦc]
      simp [hne_i]
    exact hi₀ c hc_ne hi₀_val
  subst hi₀_eq
  by_contra hy_ne
  have hnot_c : Φ y j ∉ Subgroup.center (S j) := fun hc ↦
    hy_ne (Subgroup.mem_bot.mp (hZ j ▸ hc))
  have hex_t : ∃ t : S j, t * Φ y j ≠ Φ y j * t := by
    by_contra! hall
    exact hnot_c (Subgroup.mem_center_iff.mpr hall)
  obtain ⟨t, ht⟩ := hex_t
  have hsingle_inv : ∀ m : I, m ≠ i₀ → Φ⁻¹ (Pi.mulSingle j t) m = 1 := fun m hmi₀ ↦ by
    by_contra hnm
    have hnot_cm : Φ⁻¹ (Pi.mulSingle j t) m ∉ Subgroup.center (S m) := fun hc ↦
      hnm (Subgroup.mem_bot.mp (hZ m ▸ hc))
    have hex_u : ∃ u : S m, u * Φ⁻¹ (Pi.mulSingle j t) m ≠ Φ⁻¹ (Pi.mulSingle j t) m * u := by
      by_contra! hall
      exact hnot_cm (Subgroup.mem_center_iff.mpr hall)
    obtain ⟨u, hu⟩ := hex_u
    have hcomm_ne : ⁅Φ⁻¹ (Pi.mulSingle j t) m, u⁆ ≠ 1 := fun h1 ↦
      hu (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    let w := Φ (Pi.mulSingle m u)
    have hΦinv_w : Φ⁻¹ w = Pi.mulSingle m u := Φ.inv_apply_self _
    let c : S j := t * (w j * t⁻¹ * (w j)⁻¹)
    have hsc : Pi.mulSingle j c = Pi.mulSingle j t * (w * Pi.mulSingle j t⁻¹ * w⁻¹) := by
      ext r
      by_cases hrj : r = j
      · subst hrj
        simp [c]
      · simp [hrj]
    have hΦc : Φ⁻¹ (Pi.mulSingle j c) =
        Φ⁻¹ (Pi.mulSingle j t) *
          (Pi.mulSingle m u * (Φ⁻¹ (Pi.mulSingle j t))⁻¹ * (Pi.mulSingle m u)⁻¹) := by
      rw [hsc, map_mul, map_mul, map_mul, map_inv, Pi.mulSingle_inv, map_inv, hΦinv_w]
    have hc_ne : c ≠ 1 := fun hc1 ↦ by
      have hm_val : Φ⁻¹ (Pi.mulSingle j c) m = ⁅Φ⁻¹ (Pi.mulSingle j t) m, u⁆ := by
        rw [hΦc]
        simp [commutatorElement_def, mul_assoc]
      rw [hc1, Pi.mulSingle_one, map_one, Pi.one_apply] at hm_val
      exact hcomm_ne hm_val.symm
    have hi₀_val : Φ⁻¹ (Pi.mulSingle j c) i₀ = 1 := by
      rw [hΦc]
      simp [hmi₀.symm]
    exact hi₀ c hc_ne hi₀_val
  have hcomm_pre : Φ⁻¹ (Pi.mulSingle j t) * y = y * Φ⁻¹ (Pi.mulSingle j t) := by
    ext m
    by_cases hmi₀ : m = i₀
    · subst hmi₀
      simp [hyi]
    · simp [hsingle_inv m hmi₀]
  have hcomm_img := congrArg (fun z ↦ Φ z j) hcomm_pre
  rw [map_mul, map_mul, Φ.apply_inv_self, Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same]
    at hcomm_img
  exact ht hcomm_img

/-- **Splitting of `BirkhoffAut (∀ i, S i)`** for any product of compact, connected, center-free,
abstractly simple finite-dimensional smooth real Lie groups. -/
theorem pi_simple_lie_birkhoffAut_split {I : Type u} (S : I → Type u)
    [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, IsTopologicalGroup (S i)]
    [∀ i, CompactSpace (S i)] [∀ i, ConnectedSpace (S i)] [∀ i, IsSimpleGroup (S i)]
    (hLie : ∀ i, IsFiniteDimRealLieGroup (S i))
    (hZ : ∀ i, Subgroup.center (S i) = ⊥) :
    ∃ Γ : Subgroup (BirkhoffAut (∀ i, S i)),
      IsClosed (Γ : Set (BirkhoffAut (∀ i, S i))) ∧
      (BirkhoffAut.conjHom (G := ∀ i, S i)).toMonoidHom.range ⊔ Γ = ⊤ ∧
      (BirkhoffAut.conjHom (G := ∀ i, S i)).toMonoidHom.range ⊓ Γ = ⊥ := by
  classical
  have _ : ∀ i, T2Space (S i) := fun i ↦ (hLie i).t2Space
  have _ : ∀ i, LocallyCompactSpace (S i) := fun _ ↦ WeaklyLocallyCompactSpace.locallyCompactSpace
  have _ : LocallyCompactSpace (∀ i, S i) := WeaklyLocallyCompactSpace.locallyCompactSpace
  let idxOf : BirkhoffAut (∀ i, S i) → I → I := fun Φ i ↦
    (exists_unique_coord_of_birkhoffAut_pi hZ Φ i).choose
  have hidx_spec : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I) (s : S i),
      s ≠ 1 → Φ (Pi.mulSingle i s) (idxOf Φ i) ≠ 1 :=
    fun Φ i ↦ (exists_unique_coord_of_birkhoffAut_pi hZ Φ i).choose_spec.1
  have hidx_eq_of_ne_one : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i j : I) (s : S i),
      Φ (Pi.mulSingle i s) j ≠ 1 → j = idxOf Φ i := fun Φ i j s hne ↦ by
    by_contra hnj
    have hnot_c : Φ (Pi.mulSingle i s) j ∉ Subgroup.center (S j) := fun hc ↦
      hne (Subgroup.mem_bot.mp (hZ j ▸ hc))
    have hex_t : ∃ t : S j, t * Φ (Pi.mulSingle i s) j ≠ Φ (Pi.mulSingle i s) j * t := by
      by_contra! hcomm
      exact hnot_c (Subgroup.mem_center_iff.mpr hcomm)
    obtain ⟨t, ht⟩ := hex_t
    have hcomm_ne : ⁅Φ (Pi.mulSingle i s) j, t⁆ ≠ 1 := fun h1 ↦
      ht (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    let w : ∀ k, S k := Φ⁻¹ (Pi.mulSingle j t)
    have hΦw : Φ w = Pi.mulSingle j t := Φ.apply_inv_self _
    let c : S i := s * (w i * s⁻¹ * (w i)⁻¹)
    have hsc : Pi.mulSingle i c = Pi.mulSingle i s * (w * Pi.mulSingle i s⁻¹ * w⁻¹) := by
      ext m
      by_cases hmi : m = i
      · subst hmi
        simp [c]
      · simp [hmi]
    have hΦc : Φ (Pi.mulSingle i c) =
        Φ (Pi.mulSingle i s) *
          (Pi.mulSingle j t * (Φ (Pi.mulSingle i s))⁻¹ * (Pi.mulSingle j t)⁻¹) := by
      rw [hsc, map_mul, map_mul, map_mul, map_inv, Pi.mulSingle_inv, map_inv, hΦw]
    have hc_ne : c ≠ 1 := fun hc1 ↦ by
      have hj_val : Φ (Pi.mulSingle i c) j = ⁅Φ (Pi.mulSingle i s) j, t⁆ := by
        rw [hΦc]
        simp [commutatorElement_def, mul_assoc]
      rw [hc1, Pi.mulSingle_one, map_one, Pi.one_apply] at hj_val
      exact hcomm_ne hj_val.symm
    have hidx_val : Φ (Pi.mulSingle i c) (idxOf Φ i) = 1 := by
      rw [hΦc]
      simp [Ne.symm hnj]
    exact hidx_spec Φ i c hc_ne hidx_val
  have happly_eq : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I) (x : ∀ i, S i),
      Φ x (idxOf Φ i) = Φ (Pi.mulSingle i (x i)) (idxOf Φ i) :=
    fun Φ i x ↦ birkhoffAut_pi_apply_eq_single hZ Φ i (idxOf Φ i) (hidx_spec Φ i) x
  have hidx_one : ∀ i : I, idxOf 1 i = i := fun i ↦ by
    obtain ⟨s, hs⟩ := exists_ne (1 : S i)
    exact (hidx_eq_of_ne_one 1 i i s (by simpa using hs)).symm
  have hidx_mul : ∀ (Φ Ψ : BirkhoffAut (∀ i, S i)) (i : I),
      idxOf (Φ * Ψ) i = idxOf Φ (idxOf Ψ i) :=
    fun Φ Ψ i ↦ by
      obtain ⟨s, hs⟩ := exists_ne (1 : S i)
      let t := Ψ (Pi.mulSingle i s) (idxOf Ψ i)
      have ht : t ≠ 1 := hidx_spec Ψ i s hs
      have h1 : (Φ * Ψ) (Pi.mulSingle i s) (idxOf Φ (idxOf Ψ i)) =
          Φ (Pi.mulSingle (idxOf Ψ i) t) (idxOf Φ (idxOf Ψ i)) :=
        happly_eq Φ (idxOf Ψ i) (Ψ (Pi.mulSingle i s))
      exact (hidx_eq_of_ne_one (Φ * Ψ) i _ s (h1 ▸ hidx_spec Φ (idxOf Ψ i) t ht)).symm
  have hidx_inv_left : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I), idxOf Φ⁻¹ (idxOf Φ i) = i :=
    fun Φ i ↦ by
      rw [← hidx_mul, inv_mul_cancel, hidx_one]
  have hidx_conj : ∀ (g : ∀ i, S i) (i : I), idxOf (BirkhoffAut.conj g) i = i := fun g i ↦ by
    obtain ⟨s, hs⟩ := exists_ne (1 : S i)
    have hne : BirkhoffAut.conj g (Pi.mulSingle i s) i ≠ 1 := by
      rw [BirkhoffAut.conj_apply, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]
      intro h1
      apply hs
      calc
        s = (g i)⁻¹ * (g i * s * (g i)⁻¹) * g i := by group
        _ = (g i)⁻¹ * 1 * g i := by rw [h1]
        _ = 1 := by group
    exact (hidx_eq_of_ne_one (BirkhoffAut.conj g) i i s hne).symm
  let coordEquiv : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I), S i ≃ₜ* S (idxOf Φ i) := fun Φ i ↦
    { toFun := fun s ↦ Φ (Pi.mulSingle i s) (idxOf Φ i)
      invFun := fun t ↦ Φ⁻¹ (Pi.mulSingle (idxOf Φ i) t) i
      left_inv := fun s ↦ by
        have h := happly_eq Φ⁻¹ (idxOf Φ i) (Φ (Pi.mulSingle i s))
        rw [hidx_inv_left Φ i, Φ.inv_apply_self, Pi.mulSingle_eq_same] at h
        exact h.symm
      right_inv := fun t ↦ by
        have h := happly_eq Φ i (Φ⁻¹ (Pi.mulSingle (idxOf Φ i) t))
        rw [Φ.apply_inv_self, Pi.mulSingle_eq_same] at h
        exact h.symm
      map_mul' := fun a b ↦ by
        rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply]
      continuous_toFun :=
        (continuous_apply (idxOf Φ i)).comp
          (Φ.toContinuousMulEquiv.continuous.comp (continuous_mulSingle i))
      continuous_invFun :=
        (continuous_apply i).comp
          (Φ⁻¹.toContinuousMulEquiv.continuous.comp (continuous_mulSingle (idxOf Φ i))) }
  let isoSetoid : Setoid I :=
    { r := fun i j ↦ Nonempty (S i ≃ₜ* S j)
      iseqv :=
        { refl := fun i ↦ ⟨ContinuousMulEquiv.refl (S i)⟩
          symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ } }
  let rep : Quotient isoSetoid → I := Quotient.out
  choose Γ_rep hΓ_closed hΓ_sup hΓ_inf using fun c : Quotient isoSetoid ↦
    lie_center_eq_bot_birkhoffAut_split (hLie (rep c)) (hZ (rep c))
  have hrep_iso : ∀ i : I, Nonempty (S (rep (Quotient.mk isoSetoid i)) ≃ₜ* S i) :=
    fun i ↦ Quotient.mk_out (s := isoSetoid) i
  let α_iso : ∀ i : I, S (rep (Quotient.mk isoSetoid i)) ≃ₜ* S i :=
    fun i ↦ Classical.choice (hrep_iso i)
  have hclass_eq : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I),
      Quotient.mk isoSetoid (idxOf Φ i) = Quotient.mk isoSetoid i :=
    fun Φ i ↦ Quotient.sound ⟨(coordEquiv Φ i).symm⟩
  let eqEquiv : ∀ {r₁ r₂ : I}, r₁ = r₂ → (S r₁ ≃ₜ* S r₂) := fun {r₁ r₂} h ↦ by
    subst h
    exact ContinuousMulEquiv.refl _
  have hrep_eq : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I),
      rep (Quotient.mk isoSetoid (idxOf Φ i)) = rep (Quotient.mk isoSetoid i) :=
    fun Φ i ↦ congrArg rep (hclass_eq Φ i)
  let coordAut : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I),
      BirkhoffAut (S (rep (Quotient.mk isoSetoid i))) := fun Φ i ↦
    ⟨(((α_iso i).trans (coordEquiv Φ i)).trans (α_iso (idxOf Φ i)).symm).trans
      (eqEquiv (hrep_eq Φ i))⟩
  have hcoordAut_apply : ∀ (Φ : BirkhoffAut (∀ i, S i)) (i : I)
      (u : S (rep (Quotient.mk isoSetoid i))),
      coordAut Φ i u =
        eqEquiv (hrep_eq Φ i)
          ((α_iso (idxOf Φ i)).symm (Φ (Pi.mulSingle i (α_iso i u)) (idxOf Φ i))) :=
    fun _ _ _ ↦ rfl
  have hcoordAut_one : ∀ i : I, coordAut 1 i = 1 := fun i ↦ by
    refine BirkhoffAut.ext fun u ↦ ?_
    rw [hcoordAut_apply]
    have hj : idxOf 1 i = i := hidx_one i
    have hval : ∀ (k : I) (hk : k = i) (hr : rep (Quotient.mk isoSetoid k) =
        rep (Quotient.mk isoSetoid i)),
        eqEquiv hr
          ((α_iso k).symm ((1 : BirkhoffAut (∀ i, S i)) (Pi.mulSingle i (α_iso i u)) k)) =
          u := by
      rintro k rfl hr
      have hr' : hr = rfl := Subsingleton.elim _ _
      subst hr'
      simp [eqEquiv]
    exact hval (idxOf 1 i) hj (hrep_eq 1 i)
  have hcoordAut_mul : ∀ (Φ Ψ : BirkhoffAut (∀ i, S i)) (i : I),
      coordAut (Φ * Ψ) i =
        (⟨(eqEquiv (hrep_eq Ψ i)).symm.trans
            ((coordAut Φ (idxOf Ψ i)).toContinuousMulEquiv.trans
              (eqEquiv (hrep_eq Ψ i)))⟩ :
          BirkhoffAut (S (rep (Quotient.mk isoSetoid i)))) * coordAut Ψ i := by
    intro Φ Ψ i
    refine BirkhoffAut.ext fun u ↦ ?_
    let j := idxOf Ψ i
    let k := idxOf Φ j
    have hmul_idx : idxOf (Φ * Ψ) i = k := hidx_mul Φ Ψ i
    have hstep : ((Φ * Ψ) (Pi.mulSingle i (α_iso i u))) k =
        Φ (Pi.mulSingle j (Ψ (Pi.mulSingle i (α_iso i u)) j)) k :=
      happly_eq Φ j (Ψ (Pi.mulSingle i (α_iso i u)))
    have hgen : ∀ (k' : I) (hk' : k' = k)
        (hr_mul : rep (Quotient.mk isoSetoid k') = rep (Quotient.mk isoSetoid i))
        (hr_Φ : rep (Quotient.mk isoSetoid k) = rep (Quotient.mk isoSetoid j))
        (hr_Ψ : rep (Quotient.mk isoSetoid j) = rep (Quotient.mk isoSetoid i)),
        eqEquiv hr_mul ((α_iso k').symm (((Φ * Ψ) (Pi.mulSingle i (α_iso i u))) k')) =
          eqEquiv hr_Ψ (eqEquiv hr_Φ ((α_iso k).symm
            (Φ (Pi.mulSingle j (α_iso j ((eqEquiv hr_Ψ).symm (eqEquiv hr_Ψ
              ((α_iso j).symm (Ψ (Pi.mulSingle i (α_iso i u)) j)))))) k))) := by
      rintro k' rfl hr_mul hr_Φ hr_Ψ
      rw [(eqEquiv hr_Ψ).symm_apply_apply, (α_iso j).apply_symm_apply, hstep]
      have htrans : ∀ {a b c : I} (h₁ : a = b) (h₂ : b = c) (h₃ : a = c) (x : S a),
          eqEquiv h₃ x = eqEquiv h₂ (eqEquiv h₁ x) := by
        rintro a b c rfl rfl h₃ x
        have : h₃ = rfl := Subsingleton.elim _ _
        subst this
        rfl
      exact htrans hr_Φ hr_Ψ hr_mul _
    exact hgen (idxOf (Φ * Ψ) i) hmul_idx (hrep_eq (Φ * Ψ) i) (hrep_eq Φ j) (hrep_eq Ψ i)
  have hmem_trans : ∀ {c₁ c₂ : Quotient isoSetoid} (hc : c₁ = c₂)
      (γ : BirkhoffAut (S (rep c₁))),
      γ ∈ Γ_rep c₁ ↔
        (⟨(eqEquiv (congrArg rep hc)).symm.trans
            (γ.toContinuousMulEquiv.trans (eqEquiv (congrArg rep hc)))⟩ :
          BirkhoffAut (S (rep c₂))) ∈ Γ_rep c₂ := by
    rintro c₁ c₂ rfl γ
    have heq_γ : (⟨(eqEquiv (congrArg rep (rfl : c₁ = c₁))).symm.trans
        (γ.toContinuousMulEquiv.trans (eqEquiv (congrArg rep (rfl : c₁ = c₁))))⟩ :
        BirkhoffAut (S (rep c₁))) = γ :=
      BirkhoffAut.ext fun _ ↦ rfl
    rw [heq_γ]
  let Γ_P : Subgroup (BirkhoffAut (∀ i, S i)) :=
    { carrier := {Φ | ∀ i : I, coordAut Φ i ∈ Γ_rep (Quotient.mk isoSetoid i)}
      one_mem' := fun i ↦ by
        rw [hcoordAut_one i]
        exact (Γ_rep _).one_mem
      mul_mem' := fun {Φ Ψ} hΦ hΨ i ↦ by
        rw [hcoordAut_mul Φ Ψ i]
        refine (Γ_rep _).mul_mem ?_ (hΨ i)
        exact (hmem_trans (hclass_eq Ψ i) (coordAut Φ (idxOf Ψ i))).mp (hΦ (idxOf Ψ i))
      inv_mem' := fun {Φ} hΦ i ↦ by
        let j := idxOf Φ⁻¹ i
        have hij : idxOf Φ j = i := hidx_inv_left Φ⁻¹ i
        have h1 := hcoordAut_mul Φ⁻¹ Φ j
        rw [inv_mul_cancel, hcoordAut_one j] at h1
        have hinv_eq : (⟨(eqEquiv (hrep_eq Φ j)).symm.trans
            ((coordAut Φ⁻¹ (idxOf Φ j)).toContinuousMulEquiv.trans
              (eqEquiv (hrep_eq Φ j)))⟩ :
            BirkhoffAut (S (rep (Quotient.mk isoSetoid j)))) = (coordAut Φ j)⁻¹ :=
          mul_eq_one_iff_eq_inv.mp h1.symm
        have hmem_j : (⟨(eqEquiv (hrep_eq Φ j)).symm.trans
            ((coordAut Φ⁻¹ (idxOf Φ j)).toContinuousMulEquiv.trans
              (eqEquiv (hrep_eq Φ j)))⟩ :
            BirkhoffAut (S (rep (Quotient.mk isoSetoid j)))) ∈
            Γ_rep (Quotient.mk isoSetoid j) := by
          rw [hinv_eq]
          exact (Γ_rep _).inv_mem (hΦ j)
        have hmem_idx : coordAut Φ⁻¹ (idxOf Φ j) ∈
            Γ_rep (Quotient.mk isoSetoid (idxOf Φ j)) :=
          (hmem_trans (hclass_eq Φ j) _).mpr hmem_j
        exact hij ▸ hmem_idx }
  have hΓP_closed : IsClosed (Γ_P : Set (BirkhoffAut (∀ i, S i))) := by
    have heq_inter : (Γ_P : Set (BirkhoffAut (∀ i, S i))) =
        ⋂ i : I,
          {Φ : BirkhoffAut (∀ i, S i) | coordAut Φ i ∈ Γ_rep (Quotient.mk isoSetoid i)} := by
      ext Φ
      simp [Γ_P]
    rw [heq_inter]
    refine isClosed_iInter fun i ↦ ?_
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro Φ₀ hΦ₀
    obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S i)
    let j := idxOf Φ₀ i
    have hr₀ : rep (Quotient.mk isoSetoid j) = rep (Quotient.mk isoSetoid i) := hrep_eq Φ₀ i
    let W : Set (BirkhoffAut (∀ i, S i)) := {Ψ | Ψ (Pi.mulSingle i s₀) j ≠ 1}
    have hW_open : IsOpen W := by
      have hcont_ev : Continuous (fun Ψ : BirkhoffAut (∀ i, S i) ↦ Ψ (Pi.mulSingle i s₀) j) :=
        (continuous_apply j).comp
          (BirkhoffAut.continuous_eval.comp (continuous_id.prodMk continuous_const))
      exact isClosed_singleton.isOpen_compl.preimage hcont_ev
    have hΦ₀_W : Φ₀ ∈ W := hidx_spec Φ₀ i s₀ hs₀
    let R := S (rep (Quotient.mk isoSetoid i))
    let F_fwd : W → C(R, R) := fun Ψ ↦
      ⟨fun u ↦ eqEquiv hr₀ ((α_iso j).symm (Ψ.1 (Pi.mulSingle i (α_iso i u)) j)),
        (eqEquiv hr₀).continuous.comp ((α_iso j).symm.continuous.comp
          ((continuous_apply j).comp (Ψ.1.toContinuousMulEquiv.continuous.comp
            ((continuous_mulSingle i).comp (α_iso i).continuous))))⟩
    let F_inv : W → C(R, R) := fun Ψ ↦
      ⟨fun u ↦ (α_iso i).symm (Ψ.1⁻¹ (Pi.mulSingle j (α_iso j ((eqEquiv hr₀).symm u))) i),
        (α_iso i).symm.continuous.comp ((continuous_apply i).comp
          (Ψ.1⁻¹.toContinuousMulEquiv.continuous.comp ((continuous_mulSingle j).comp
            ((α_iso j).continuous.comp (eqEquiv hr₀).symm.continuous))))⟩
    have hF_fwd_cont : Continuous F_fwd := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (eqEquiv hr₀).continuous.comp ((α_iso j).symm.continuous.comp
        ((continuous_apply j).comp (BirkhoffAut.continuous_eval.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_mulSingle i).comp ((α_iso i).continuous.comp continuous_snd))))))
    have hF_inv_cont : Continuous F_inv := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (α_iso i).symm.continuous.comp ((continuous_apply i).comp
        (BirkhoffAut.continuous_eval.comp
          ((continuous_inv.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((continuous_mulSingle j).comp ((α_iso j).continuous.comp
              ((eqEquiv hr₀).symm.continuous.comp continuous_snd))))))
    have hΨ_eq : ∀ Ψ : W, idxOf Ψ.1 i = j :=
      fun Ψ ↦ (hidx_eq_of_ne_one Ψ.1 i j s₀ Ψ.2).symm
    have hcoord_on_W : Continuous (fun Ψ : W ↦ coordAut Ψ.1 i) := by
      rw [BirkhoffAut.continuous_iff]
      refine ⟨hF_fwd_cont.congr fun Ψ ↦ ?_, hF_inv_cont.congr fun Ψ ↦ ?_⟩
      · ext u
        have hjΨ := hΨ_eq Ψ
        have hgen : ∀ (k : I) (hk : k = j)
            (hr : rep (Quotient.mk isoSetoid k) = rep (Quotient.mk isoSetoid i)),
            eqEquiv hr₀ ((α_iso j).symm (Ψ.1 (Pi.mulSingle i (α_iso i u)) j)) =
              eqEquiv hr ((α_iso k).symm (Ψ.1 (Pi.mulSingle i (α_iso i u)) k)) := by
          rintro k rfl hr
          have : hr = hr₀ := Subsingleton.elim _ _
          subst this
          rfl
        exact hgen (idxOf Ψ.1 i) hjΨ (hrep_eq Ψ.1 i)
      · ext u
        have hjΨ := hΨ_eq Ψ
        have hgen : ∀ (k : I) (hk : k = j)
            (hr : rep (Quotient.mk isoSetoid k) = rep (Quotient.mk isoSetoid i)),
            (α_iso i).symm (Ψ.1⁻¹ (Pi.mulSingle j (α_iso j ((eqEquiv hr₀).symm u))) i) =
              (α_iso i).symm (Ψ.1⁻¹ (Pi.mulSingle k (α_iso k ((eqEquiv hr).symm u))) i) := by
          rintro k rfl hr
          have : hr = hr₀ := Subsingleton.elim _ _
          subst this
          rfl
        exact hgen (idxOf Ψ.1 i) hjΨ (hrep_eq Ψ.1 i)
    let U_sub : Set W :=
      (fun Ψ : W ↦ coordAut Ψ.1 i) ⁻¹' (Γ_rep (Quotient.mk isoSetoid i) : Set _)ᶜ
    have hU_open : IsOpen U_sub :=
      (hΓ_closed (Quotient.mk isoSetoid i)).isOpen_compl.preimage hcoord_on_W
    have hΦ₀_U : (⟨Φ₀, hΦ₀_W⟩ : W) ∈ U_sub := hΦ₀
    obtain ⟨V_open, hV_open, hUV⟩ := isOpen_induced_iff.mp hU_open
    have hΦ₀_VW : Φ₀ ∈ V_open ∩ W := ⟨by rwa [← hUV] at hΦ₀_U, hΦ₀_W⟩
    refine Filter.mem_of_superset ((hV_open.inter hW_open).mem_nhds hΦ₀_VW) ?_
    rintro Ψ ⟨hΨV, hΨW⟩
    have hmemU : (⟨Ψ, hΨW⟩ : W) ∈ U_sub := hUV ▸ hΨV
    exact hmemU
  have hcoordAut_conj : ∀ (g : ∀ i, S i) (i : I),
      coordAut (BirkhoffAut.conj g) i = BirkhoffAut.conj ((α_iso i).symm (g i)) := fun g i ↦ by
    refine BirkhoffAut.ext fun u ↦ ?_
    rw [hcoordAut_apply, BirkhoffAut.conj_apply ((α_iso i).symm (g i)) u]
    have hj : idxOf (BirkhoffAut.conj g) i = i := hidx_conj g i
    have hgen : ∀ (k : I) (hk : k = i)
        (hr : rep (Quotient.mk isoSetoid k) = rep (Quotient.mk isoSetoid i)),
        eqEquiv hr ((α_iso k).symm (BirkhoffAut.conj g (Pi.mulSingle i (α_iso i u)) k)) =
          (α_iso i).symm (g i) * u * ((α_iso i).symm (g i))⁻¹ := by
      rintro k rfl hr
      have : hr = rfl := Subsingleton.elim _ _
      subst this
      simp only [eqEquiv, ContinuousMulEquiv.refl_apply, BirkhoffAut.conj_apply,
        Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, map_mul, map_inv,
        ContinuousMulEquiv.symm_apply_apply]
    exact hgen _ hj (hrep_eq (BirkhoffAut.conj g) i)
  have hsup_top : (BirkhoffAut.conjHom (G := ∀ i, S i)).toMonoidHom.range ⊔ Γ_P = ⊤ := by
    rw [eq_top_iff]
    intro Φ _
    have hfac_i : ∀ i : I, ∃ r : S (rep (Quotient.mk isoSetoid i)),
        ∃ γ ∈ Γ_rep (Quotient.mk isoSetoid i),
          BirkhoffAut.conj r * γ = coordAut Φ i := fun i ↦ by
      have hnorm :
          ((BirkhoffAut.conjHom
            (G := S (rep (Quotient.mk isoSetoid i)))).toMonoidHom.range).Normal :=
        { conj_mem := fun _ ⟨r, hr⟩ ψ ↦ ⟨ψ r, BirkhoffAut.ext fun x ↦ by
            rw [← hr]
            change (BirkhoffAut.conjHom (ψ r)) x = ψ ((BirkhoffAut.conjHom r) (ψ⁻¹ x))
            rw [BirkhoffAut.conjHom_apply, BirkhoffAut.conjHom_apply,
              map_mul, map_mul, map_inv, ψ.apply_inv_self]⟩ }
      obtain ⟨u_conj, ⟨r, hr_eq⟩, γ, hγ, heq⟩ :=
        exists_mul_eq_of_normal_sup_eq_top (hΓ_sup (Quotient.mk isoSetoid i)) (coordAut Φ i)
      have hr_eq' : BirkhoffAut.conj r = u_conj := by
        refine BirkhoffAut.ext fun x ↦ ?_
        rw [← hr_eq]
        exact (BirkhoffAut.conj_apply r x).trans (BirkhoffAut.conjHom_apply r x).symm
      subst hr_eq'
      exact ⟨r, γ, hγ, heq⟩
    choose r_fn γ_fn hγ_mem hγ_eq using hfac_i
    let g : ∀ j, S j := fun j ↦
      α_iso j (eqEquiv (hrep_eq Φ⁻¹ j) (r_fn (idxOf Φ⁻¹ j)))
    let Ψ : BirkhoffAut (∀ i, S i) := (BirkhoffAut.conj g)⁻¹ * Φ
    have hΨ_mem : Ψ ∈ Γ_P := fun i ↦ by
      dsimp only [Ψ]
      rw [← map_inv BirkhoffAut.conj, hcoordAut_mul (BirkhoffAut.conj g⁻¹) Φ i,
        hcoordAut_conj g⁻¹ (idxOf Φ i)]
      let j := idxOf Φ i
      have hij : idxOf Φ⁻¹ j = i := hidx_inv_left Φ i
      have hgj : (α_iso j).symm (g⁻¹ j) = ((eqEquiv (hrep_eq Φ i)).symm (r_fn i))⁻¹ := by
        rw [Pi.inv_apply, map_inv]
        congr 1
        dsimp only [g]
        rw [(α_iso j).symm_apply_apply]
        have hgen : ∀ (m : I) (hm : m = i)
            (hr₁ : rep (Quotient.mk isoSetoid m) = rep (Quotient.mk isoSetoid j))
            (hr₂ : rep (Quotient.mk isoSetoid j) = rep (Quotient.mk isoSetoid i)),
            eqEquiv hr₁ (r_fn m) = (eqEquiv hr₂).symm (r_fn i) := by
          rintro m rfl hr₁ hr₂
          have hsymm : hr₁ = hr₂.symm := Subsingleton.elim _ _
          subst hsymm
          have hinv :
              ∀ {a b : I} (h : a = b) (x : S b), eqEquiv h.symm x = (eqEquiv h).symm x := by
            rintro a b rfl x
            rfl
          exact hinv hr₂ (r_fn m)
        exact hgen (idxOf Φ⁻¹ j) hij (hrep_eq Φ⁻¹ j) (hrep_eq Φ i)
      have hconj_eq : (⟨(eqEquiv (hrep_eq Φ i)).symm.trans
          ((BirkhoffAut.conj ((α_iso j).symm (g⁻¹ j))).toContinuousMulEquiv.trans
            (eqEquiv (hrep_eq Φ i)))⟩ :
          BirkhoffAut (S (rep (Quotient.mk isoSetoid i)))) = (BirkhoffAut.conj (r_fn i))⁻¹ := by
        refine BirkhoffAut.ext fun u ↦ ?_
        rw [hgj, BirkhoffAut.conj_inv_apply]
        change eqEquiv (hrep_eq Φ i)
          ((BirkhoffAut.conj (((eqEquiv (hrep_eq Φ i)).symm (r_fn i))⁻¹))
            ((eqEquiv (hrep_eq Φ i)).symm u)) =
          (r_fn i)⁻¹ * u * r_fn i
        rw [BirkhoffAut.conj_apply, inv_inv, map_mul, map_mul, map_inv,
          (eqEquiv (hrep_eq Φ i)).apply_symm_apply, (eqEquiv (hrep_eq Φ i)).apply_symm_apply]
      rw [hconj_eq, ← hγ_eq i, inv_mul_cancel_left]
      exact hγ_mem i
    have hΦ_eq : Φ = BirkhoffAut.conj g * Ψ := by simp [Ψ]
    rw [hΦ_eq]
    refine Subgroup.mul_mem_sup ⟨g, BirkhoffAut.ext fun x ↦ ?_⟩ hΨ_mem
    exact (BirkhoffAut.conjHom_apply g x).trans (BirkhoffAut.conj_apply g x).symm
  have hinf_bot : (BirkhoffAut.conjHom (G := ∀ i, S i)).toMonoidHom.range ⊓ Γ_P = ⊥ := by
    rw [eq_bot_iff]
    rintro Φ ⟨⟨g, hg_eq⟩, hΦ_mem⟩
    have hg_eq' : BirkhoffAut.conj g = Φ := by
      refine BirkhoffAut.ext fun x ↦ ?_
      rw [← hg_eq]
      exact (BirkhoffAut.conj_apply g x).trans (BirkhoffAut.conjHom_apply g x).symm
    subst hg_eq'
    change BirkhoffAut.conj g ∈ ⊥
    have hg1 : g = 1 := by
      funext i
      have hmem_i : BirkhoffAut.conj ((α_iso i).symm (g i)) ∈
          (BirkhoffAut.conjHom (G := S (rep (Quotient.mk isoSetoid i)))).toMonoidHom.range ⊓
            Γ_rep (Quotient.mk isoSetoid i) :=
        ⟨⟨(α_iso i).symm (g i), BirkhoffAut.ext fun x ↦
          (BirkhoffAut.conjHom_apply _ x).trans (BirkhoffAut.conj_apply _ x).symm⟩,
          hcoordAut_conj g i ▸ hΦ_mem i⟩
      rw [hΓ_inf (Quotient.mk isoSetoid i), Subgroup.mem_bot] at hmem_i
      have hcent : (α_iso i).symm (g i) ∈ Subgroup.center (S (rep (Quotient.mk isoSetoid i))) := by
        rw [← BirkhoffAut.ker_conj]
        exact hmem_i
      rw [hZ _, Subgroup.mem_bot] at hcent
      exact (α_iso i).symm.injective (hcent.trans (map_one _).symm)
    rw [hg1, map_one]
    exact Subgroup.one_mem _
  exact ⟨Γ_P, hΓP_closed, hsup_top, hinf_bot⟩

end ProductAutomorphismSplitting

section AmbientPullback

/-- **Central-intersection closed supplement**: every compact Hausdorff topological group `G`
admits a closed subgroup `H ≤ G` such that `Subgroup.connectedComponentOfOne G ⊔ H = ⊤` and
`Subgroup.connectedComponentOfOne G ⊓ H` is central in `Subgroup.connectedComponentOfOne G`. -/
theorem exists_closed_supplement_central_inf (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ H : Subgroup G,
      IsClosed (H : Set G) ∧
      Subgroup.connectedComponentOfOne G ⊔ H = ⊤ ∧
      ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ H,
        ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d := by
  classical
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  have hG₀_cl : IsClosed (G₀ : Set G) := Subgroup.isClosed_connectedComponentOfOne
  have _ : CompactSpace G₀ := isCompact_iff_compactSpace.mp hG₀_cl.isCompact
  have _ : ConnectedSpace G₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have _ : LocallyCompactSpace G₀ := WeaklyLocallyCompactSpace.locallyCompactSpace
  obtain ⟨hK_cl, hK_semi, hZK_sup, _⟩ := connected_compact_levi_malcev_proof G₀
  let K : Subgroup G₀ := commutator G₀
  let ZG₀ : Subgroup G₀ := Subgroup.center G₀
  have hZG₀_cl : IsClosed (ZG₀ : Set G₀) := Subgroup.isClosed_center
  have _ : CompactSpace K := hK_semi.compactSpace
  have hZK_eq : ZG₀.subgroupOf K = Subgroup.center K := by
    ext k
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    constructor
    · intro hk x
      exact Subtype.ext (hk x.1)
    · intro hk g
      obtain ⟨z, hz, c, hc, rfl⟩ := exists_mul_eq_of_normal_sup_eq_top hZK_sup g
      have hz_cent : z * k.1 = k.1 * z :=
        (Subgroup.mem_center_iff.mp (Subgroup.centerConnectedComponent_le_center G₀ hz) k.1).symm
      have hc_cent : c * k.1 = k.1 * c := congrArg Subtype.val (hk ⟨c, hc⟩)
      calc
        (z * c) * k.1 = z * (c * k.1) := by group
        _ = z * (k.1 * c) := by rw [hc_cent]
        _ = (z * k.1) * c := by group
        _ = (k.1 * z) * c := by rw [hz_cent]
        _ = k.1 * (z * c) := by group
  let f_KG : (K ⧸ Subgroup.center K) →* (G₀ ⧸ ZG₀) :=
    QuotientGroup.lift (Subgroup.center K) ((QuotientGroup.mk' ZG₀).comp K.subtype) fun k hk ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.mem_subgroupOf.mp (hZK_eq.symm ▸ hk)
  have hf_KG_cont : Continuous f_KG :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hf_KG_bij : Function.Bijective f_KG := by
    refine ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hker
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
      refine (QuotientGroup.eq_one_iff k).mpr ?_
      rw [← hZK_eq, Subgroup.mem_subgroupOf]
      exact (QuotientGroup.eq_one_iff k.1).mp (MonoidHom.mem_ker.mp hker)
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨z, hz, c, hc, rfl⟩ := exists_mul_eq_of_normal_sup_eq_top hZK_sup g
      refine ⟨QuotientGroup.mk ⟨c, hc⟩, ?_⟩
      change QuotientGroup.mk c = (QuotientGroup.mk (z * c) : G₀ ⧸ ZG₀)
      rw [QuotientGroup.eq]
      have hzZ : z ∈ ZG₀ := Subgroup.centerConnectedComponent_le_center G₀ hz
      have heq : c⁻¹ * (z * c) = z := by
        rw [← mul_assoc, Subgroup.mem_center_iff.mp hzZ c⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      rw [heq]
      exact hzZ
  have _ : CompactSpace (K ⧸ Subgroup.center K) := Quotient.compactSpace
  have _ : T2Space (G₀ ⧸ ZG₀) := inferInstance
  let e_KG : (G₀ ⧸ ZG₀) ≃ₜ* (K ⧸ Subgroup.center K) :=
    (continuousMulEquivOfBijectiveCompactT2 ⟨f_KG, hf_KG_cont⟩ hf_KG_bij).symm
  obtain ⟨_, I, S, iGrp, iTop, iTopGrp, iComp, iConn, iSimp, hLieS, hZS, ⟨e_S⟩⟩ :=
    semisimple_connected_compact_quotient_center_proof K hK_semi
  let _ := iGrp
  let _ := iTop
  let _ := iTopGrp
  let _ := iComp
  let _ := iConn
  let _ := iSimp
  have _ : ∀ i, T2Space (S i) := fun i ↦ (hLieS i).t2Space
  have _ : LocallyCompactSpace (G₀ ⧸ ZG₀) := WeaklyLocallyCompactSpace.locallyCompactSpace
  have _ : LocallyCompactSpace (∀ i, S i) := WeaklyLocallyCompactSpace.locallyCompactSpace
  let e_P : (G₀ ⧸ ZG₀) ≃ₜ* (∀ i, S i) := e_KG.trans e_S
  have hZ_inv : ∀ g : G, ∀ z ∈ ZG₀, BirkhoffAut.conjNormalHom G₀ g z ∈ ZG₀ := fun g z hz ↦ by
    have hchar : TauCeti.IsTopCharacteristic G₀ ZG₀ :=
      (inferInstance : ZG₀.Characteristic).isTopCharacteristic
    exact TauCeti.isTopCharacteristic_iff_map_le.mp hchar
      (BirkhoffAut.conjNormalHom G₀ g).toContinuousMulEquiv ⟨z, hz, rfl⟩
  let α_Q : G →ₜ* BirkhoffAut (G₀ ⧸ ZG₀) :=
    BirkhoffAut.quotientContinuousHom (BirkhoffAut.conjNormalHom G₀) ZG₀ hZ_inv
  let α_P : G →ₜ* BirkhoffAut (∀ i, S i) := (birkhoffAutCongr e_P).comp α_Q
  have hαP_G₀ : ∀ c : G₀, α_P c.1 = BirkhoffAut.conj (e_P (QuotientGroup.mk c)) := fun c ↦ by
    refine BirkhoffAut.ext fun p ↦ ?_
    obtain ⟨q, hq⟩ := e_P.surjective p
    subst hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change birkhoffAutCongr e_P (α_Q c.1) (e_P (QuotientGroup.mk x)) = _
    rw [birkhoffAutCongr_apply, e_P.symm_apply_apply, BirkhoffAut.conj_apply]
    have h1 : α_Q c.1 (QuotientGroup.mk x) =
        QuotientGroup.mk (BirkhoffAut.conjNormalHom G₀ c.1 x) :=
      BirkhoffAut.quotientContinuousHom_apply_mk _ _ _ c.1 x
    have h2 : BirkhoffAut.conjNormalHom G₀ c.1 x = c * x * c⁻¹ :=
      Subtype.ext (BirkhoffAut.conjNormalHom_apply G₀ c.1 x)
    rw [h1, h2, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      map_mul, map_mul, map_inv]
  obtain ⟨Γ_P, hΓP_cl, hΓP_sup, hΓP_inf⟩ := pi_simple_lie_birkhoffAut_split S hLieS hZS
  let H : Subgroup G := Γ_P.comap α_P.toMonoidHom
  have hH_cl : IsClosed (H : Set G) := hΓP_cl.preimage α_P.continuous
  have hGH_sup : G₀ ⊔ H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hnorm_inn : ((BirkhoffAut.conjHom (G := ∀ i, S i)).toMonoidHom.range).Normal :=
      { conj_mem := fun _ ⟨p, hp⟩ ψ ↦ ⟨ψ p, BirkhoffAut.ext fun x ↦ by
          rw [← hp]
          change (BirkhoffAut.conjHom (ψ p)) x = ψ ((BirkhoffAut.conjHom p) (ψ⁻¹ x))
          rw [BirkhoffAut.conjHom_apply, BirkhoffAut.conjHom_apply,
            map_mul, map_mul, map_inv, ψ.apply_inv_self]⟩ }
    obtain ⟨u_conj, ⟨p, hp_eq⟩, γ, hγ, heq⟩ :=
      exists_mul_eq_of_normal_sup_eq_top hΓP_sup (α_P g)
    have hp_eq' : BirkhoffAut.conj p = u_conj := by
      refine BirkhoffAut.ext fun x ↦ ?_
      rw [← hp_eq]
      exact (BirkhoffAut.conj_apply p x).trans (BirkhoffAut.conjHom_apply p x).symm
    subst hp_eq'
    obtain ⟨q, rfl⟩ := e_P.surjective p
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    have hαc : α_P c.1 = BirkhoffAut.conj (e_P (QuotientGroup.mk c)) := hαP_G₀ c
    have hmem_H : c.1⁻¹ * g ∈ H := by
      change α_P (c.1⁻¹ * g) ∈ Γ_P
      rw [map_mul, map_inv, hαc, ← heq, inv_mul_cancel_left]
      exact hγ
    have hg_eq : g = c.1 * (c.1⁻¹ * g) := by group
    rw [hg_eq]
    exact Subgroup.mul_mem_sup c.2 hmem_H
  have hGH_comm : ∀ d ∈ G₀ ⊓ H, ∀ g ∈ G₀, d * g = g * d := by
    rintro d ⟨hd₀, hdH⟩ g hg₀
    have hαd : α_P d ∈ (BirkhoffAut.conjHom (G := ∀ i, S i)).toMonoidHom.range ⊓ Γ_P :=
      ⟨⟨e_P (QuotientGroup.mk ⟨d, hd₀⟩), BirkhoffAut.ext fun x ↦ by
        rw [hαP_G₀ ⟨d, hd₀⟩]
        exact (BirkhoffAut.conjHom_apply _ x).trans (BirkhoffAut.conj_apply _ x).symm⟩, hdH⟩
    rw [hΓP_inf, Subgroup.mem_bot] at hαd
    have hconj1 : BirkhoffAut.conj (e_P (QuotientGroup.mk ⟨d, hd₀⟩)) = 1 :=
      (hαP_G₀ ⟨d, hd₀⟩).symm.trans hαd
    have hp_cent : e_P (QuotientGroup.mk ⟨d, hd₀⟩) ∈ Subgroup.center (∀ i, S i) := by
      rw [← BirkhoffAut.ker_conj]
      exact hconj1
    have hcent_i : ∀ i : I, e_P (QuotientGroup.mk ⟨d, hd₀⟩) i = 1 := fun i ↦ by
      have hi : e_P (QuotientGroup.mk ⟨d, hd₀⟩) i ∈ Subgroup.center (S i) := by
        rw [Subgroup.mem_center_iff]
        intro s
        have h := congrFun (Subgroup.mem_center_iff.mp hp_cent (Pi.mulSingle i s)) i
        simpa using h
      exact Subgroup.mem_bot.mp (hZS i ▸ hi)
    have hmk1 : (QuotientGroup.mk ⟨d, hd₀⟩ : G₀ ⧸ ZG₀) = 1 :=
      e_P.injective ((funext hcent_i).trans (map_one e_P).symm)
    have hdZ : (⟨d, hd₀⟩ : G₀) ∈ ZG₀ := (QuotientGroup.eq_one_iff _).mp hmk1
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hdZ ⟨g, hg₀⟩)).symm
  exact ⟨H, hH_cl, hGH_sup, hGH_comm⟩

end AmbientPullback

end TopologicalGroup
