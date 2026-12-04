/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerCompoundDiagonal
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle

/-!
# Simple Diagonal and Holomorph Simple Reduction to Isolated Involutions

This module reduces both the holomorph simple ($\mathrm{HS}$) and simple diagonal
($\mathrm{SD}$, $\ell \ge 2$) O'Nan–Scott cases for finite connected quasiprimitive
$(G, 2)$-arc-transitive graphs to the existence of an isolated involution in the nonabelian
simple socle factor $T$ (`PaperLib.PraegerSocle.HasIsolatedInvolution`), which is ruled out by
Glauberman's $Z^*$-Theorem.

## Main declarations

- `PaperLib.PraegerSocle.HasIsolatedInvolution`: existence of an involution
  $e \in P \in \mathrm{Syl}_2(T)$ with $e^T \cap P = \{e\}$.
- `PaperLib.PraegerSocle.exists_isolatedInvolution_of_fullDiag_stabilizer`: unified $9$-step
  reduction.
- `PaperLib.PraegerSocle.exists_isolatedInvolution_of_two_minNormal_simple`: $\mathrm{HS}$
  reduction.
- `PaperLib.PraegerSocle.exists_isolatedInvolution_of_single_minNormal_fullDiag`: $\mathrm{SD}$
  reduction.
-/

public section

open PraegerSocle

namespace PaperLib.PraegerSocle

/-- A group $T$ has an **isolated involution** if there exist a Sylow $2$-subgroup $P \le T$ and
an involution $e \in P$ ($e \neq 1$, $e^2 = 1$) whose $T$-conjugacy class meets $P$ only at $e$. -/
@[expose] def HasIsolatedInvolution (T : Type*) [Group T] : Prop :=
  ∃ (P : Sylow 2 T) (e : T), e ∈ P ∧ e ≠ 1 ∧ e * e = 1 ∧
    ∀ g : T, g * e * g⁻¹ ∈ P → g * e * g⁻¹ = e

section IsolatedInvolutionReduction

variable {V : Type*} [Finite V] {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}

omit [Finite V] in
private lemma autSub_smul_eq' (g : G) (v : V) : g • v = g.1 v := rfl

/-- **Burnside's regular nonabelian simple lemma**: a faithful $2$-transitive finite permutation
group $(X, \Delta)$ cannot contain a regular nonabelian simple normal subgroup. -/
private lemma not_regular_simple_normal_of_two_pretransitive {X Δ T : Type*} [Group X]
    [MulAction X Δ] [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (h2 : MulAction.IsMultiplyPretransitive X Δ 2)
    {ρ : T →* X} (hρ_inj : Function.Injective ρ) (hKnorm : ρ.range.Normal)
    (w : Δ) (hStab : ∀ t : T, ρ t • w = w → t = 1) : False := by
  obtain ⟨a, b, ha1, hb1, hab⟩ := exists_two_ne_orderOf_of_isNonabelianSimple (T := T)
  have hwa : ρ a • w ≠ w := fun h ↦ ha1 (hStab a h)
  have hwb : ρ b • w ≠ w := fun h ↦ hb1 (hStab b h)
  obtain ⟨g, hgw, hgab⟩ := (MulAction.is_two_pretransitive_iff.mp h2) hwa.symm hwb.symm
  have hconj_mem : g * ρ a * g⁻¹ ∈ ρ.range := hKnorm.conj_mem (ρ a) ⟨a, rfl⟩ g
  obtain ⟨c, hc⟩ := hconj_mem
  have hc_smul : ρ c • w = ρ b • w := by
    rw [hc]
    have hginv : g⁻¹ • w = w := by rw [inv_smul_eq_iff]; exact hgw.symm
    rw [mul_smul, mul_smul, hginv]; exact hgab
  have hcb : c = b := by
    have hinv : ρ (b⁻¹ * c) • w = w := by
      rw [map_mul, map_inv, mul_smul, hc_smul, inv_smul_smul]
    have h1 := hStab (b⁻¹ * c) hinv
    calc c = b * (b⁻¹ * c) := by group
      _ = b := by rw [h1, mul_one]
  have hord_a : orderOf a = orderOf (ρ a) := (orderOf_injective ρ hρ_inj a).symm
  have hord_c : orderOf c = orderOf (g * ρ a * g⁻¹) := by
    rw [← hc]; exact (orderOf_injective ρ hρ_inj c).symm
  rw [hcb] at hord_c
  have hord_conj : orderOf (g * ρ a * g⁻¹) = orderOf (ρ a) :=
    (MulAut.conj g).orderOf_eq (ρ a)
  exact hab (hord_a.trans (hord_conj.symm.trans hord_c.symm))

/-- **Unified 9-step reduction of $\mathrm{HS}$ and $\mathrm{SD}$ ($\ell \ge 2$)**: if
$N_0 \trianglelefteq G$ acts transitively on $V$ ($|V| \ge 3$, $\Gamma$ connected),
$e : N_0 \simeq^* (\mathrm{Fin}\,\ell \to T)$ ($\ell \ge 2$, $T$ finite nonabelian simple), and
$e(N_{0, v_0}) = \{\mathrm{const}_t \mid t \in T\}$ is the exact full diagonal, while the local
neighborhood group at $v_0$ is $2$-transitive, then $T$ contains an isolated involution. -/
theorem exists_isolatedInvolution_of_fullDiag_stabilizer (hconn : Γ.Connected)
    (hcard : 3 ≤ Nat.card V) (v₀ : V)
    (φ : MulAction.stabilizer G v₀ →* Equiv.Perm (Γ.neighborSet v₀))
    (hφ : ∀ (g : MulAction.stabilizer G v₀) (w : Γ.neighborSet v₀),
      (φ g w : V) = g.1 • w.1)
    (h2loc : MulAction.IsMultiplyPretransitive φ.range (Γ.neighborSet v₀) 2)
    {N₀ : Subgroup G} [hN₀norm : N₀.Normal] (hN₀trans : MulAction.IsPretransitive N₀ V)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {T : Type*} [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (e : N₀ ≃* (Fin ℓ → T))
    (hDiag : ∀ n : N₀, n.1 ∈ MulAction.stabilizer G v₀ ↔
      ∀ i : Fin ℓ, e n i = e n ⟨0, by omega⟩) :
    HasIsolatedInvolution T := by
  classical
  have _ : Finite G := Finite.of_injective (fun g : G ↦ (g.1 : V ≃ V))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ Equiv.congr_fun h v)
  have _ : MulAction.IsPretransitive G V := ⟨fun x y ↦ by
    obtain ⟨n, hn⟩ := hN₀trans.exists_smul_eq x y; exact ⟨n.1, hn⟩⟩
  have _ : Nontrivial (Γ.neighborSet v₀) :=
    nontrivial_neighborSet_of_connected (G := G) hconn hcard v₀
  let i0 : Fin ℓ := ⟨0, by omega⟩
  let i1 : Fin ℓ := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := Fin.ne_of_val_ne (by simp [i1, i0])
  -- Step 1: Regular complement M = {n ∈ N₀ | e n 0 = 1} and diagonal ι : T →* G_{v₀}.
  let M : Subgroup G :=
    { carrier := {x : G | ∃ hx : x ∈ N₀, e ⟨x, hx⟩ i0 = 1}
      one_mem' := ⟨N₀.one_mem, by change e 1 i0 = 1; rw [map_one]; rfl⟩
      mul_mem' := fun {a b} ⟨ha, ha0⟩ ⟨hb, hb0⟩ ↦ ⟨N₀.mul_mem ha hb, by
        change e (⟨a, ha⟩ * ⟨b, hb⟩) i0 = 1
        rw [map_mul, Pi.mul_apply, ha0, hb0, mul_one]⟩
      inv_mem' := fun {a} ⟨ha, ha0⟩ ↦ ⟨N₀.inv_mem ha, by
        change e (⟨a, ha⟩⁻¹) i0 = 1; rw [map_inv, Pi.inv_apply, ha0, inv_one]⟩ }
  have hMleN : M ≤ N₀ := fun _ h ↦ h.1
  let ιN : T →* N₀ :=
    { toFun := fun t ↦ e.symm (fun _ ↦ t)
      map_one' := by
        have h1 : (fun _ : Fin ℓ ↦ (1 : T)) = 1 := rfl
        rw [h1, map_one]
      map_mul' := fun a b ↦ by
        have hm : (fun _ : Fin ℓ ↦ a * b) = (fun _ ↦ a) * (fun _ ↦ b) := rfl
        rw [hm, map_mul] }
  have hιN_eval : ∀ (t : T) (j : Fin ℓ), e (ιN t) j = t := fun t j ↦
    congrFun (e.apply_symm_apply (fun _ ↦ t)) j
  have hιN_stab : ∀ t : T, (ιN t).1 ∈ MulAction.stabilizer G v₀ := fun t ↦
    (hDiag (ιN t)).mpr fun j ↦ by rw [hιN_eval, hιN_eval]
  let ι : T →* MulAction.stabilizer G v₀ :=
    { toFun := fun t ↦ ⟨(ιN t).1, hιN_stab t⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  have hMreg : MulAction.IsRegular M V := by
    refine ⟨⟨v₀⟩, ⟨fun v₁ v₂ ↦ ?_⟩, (MulAction.isSemiregular_iff_eq_one_of_smul_eq M V).mpr ?_⟩
    · obtain ⟨n₂, hn₂⟩ := hN₀trans.exists_smul_eq v₀ v₂
      obtain ⟨n₁, hn₁⟩ := hN₀trans.exists_smul_eq v₀ v₁
      let m₂ : M := ⟨(n₂ * (ιN (e n₂ i0))⁻¹).1, (n₂ * (ιN (e n₂ i0))⁻¹).2, by
        change e (n₂ * (ιN (e n₂ i0))⁻¹) i0 = 1
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hιN_eval, mul_inv_cancel]⟩
      let m₁ : M := ⟨(n₁ * (ιN (e n₁ i0))⁻¹).1, (n₁ * (ιN (e n₁ i0))⁻¹).2, by
        change e (n₁ * (ιN (e n₁ i0))⁻¹) i0 = 1
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hιN_eval, mul_inv_cancel]⟩
      refine ⟨m₂ * m₁⁻¹, ?_⟩
      have hm₂v : m₂.1 • v₀ = v₂ := by
        change (n₂.1 * (ιN (e n₂ i0)).1⁻¹) • v₀ = v₂
        have hinv : (ιN (e n₂ i0)).1⁻¹ • v₀ = v₀ := by
          rw [inv_smul_eq_iff]; exact (hιN_stab _).symm
        rw [mul_smul, hinv]; exact hn₂
      have hm₁v : m₁.1 • v₀ = v₁ := by
        change (n₁.1 * (ιN (e n₁ i0)).1⁻¹) • v₀ = v₁
        have hinv : (ιN (e n₁ i0)).1⁻¹ • v₀ = v₀ := by
          rw [inv_smul_eq_iff]; exact (hιN_stab _).symm
        rw [mul_smul, hinv]; exact hn₁
      change (m₂.1 * m₁.1⁻¹) • v₁ = v₂
      rw [mul_smul, ← hm₁v, inv_smul_smul, hm₂v]
    · intro m v hm
      obtain ⟨n, hn⟩ := hN₀trans.exists_smul_eq v₀ v
      have hNmem : n.1⁻¹ * m.1 * n.1 ∈ N₀ :=
        N₀.mul_mem (N₀.mul_mem (N₀.inv_mem n.2) (hMleN m.2)) n.2
      have h0 : e ⟨n.1⁻¹ * m.1 * n.1, hNmem⟩ i0 = 1 := by
        have hsub : (⟨n.1⁻¹ * m.1 * n.1, hNmem⟩ : N₀) =
            n⁻¹ * ⟨m.1, hMleN m.2⟩ * n := Subtype.ext rfl
        rw [hsub, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
          m.2.2, mul_one, inv_mul_cancel]
      have hstab : (⟨n.1⁻¹ * m.1 * n.1, hNmem⟩ : N₀).1 ∈
          MulAction.stabilizer G v₀ := by
        have hn' : n.1 • v₀ = v := hn
        have hm' : m.1 • v = v := hm
        change (n.1⁻¹ * m.1 * n.1) • v₀ = v₀
        rw [mul_smul, mul_smul, hn', hm', inv_smul_eq_iff, hn']
      have hall1 : e ⟨n.1⁻¹ * m.1 * n.1, hNmem⟩ = 1 := funext fun j ↦ by
        rw [(hDiag _).mp hstab j, h0]; rfl
      have h1 : n.1⁻¹ * m.1 * n.1 = 1 :=
        congrArg (Subtype.val : N₀ → G) (e.injective (hall1.trans (map_one e).symm))
      apply Subtype.ext
      calc m.1 = n.1 * (n.1⁻¹ * m.1 * n.1) * n.1⁻¹ := by group
        _ = 1 := by rw [h1]; group
  have hconjM : ∀ (t : T) (x : M), (ι t).1 * x.1 * (ι t).1⁻¹ ∈ M := fun t x ↦ by
    have hNmem : (ι t).1 * x.1 * (ι t).1⁻¹ ∈ N₀ :=
      N₀.mul_mem (N₀.mul_mem (ιN t).2 (hMleN x.2)) (N₀.inv_mem (ιN t).2)
    refine ⟨hNmem, ?_⟩
    have hsub : (⟨(ι t).1 * x.1 * (ι t).1⁻¹, hNmem⟩ : N₀) =
        ιN t * ⟨x.1, hMleN x.2⟩ * (ιN t)⁻¹ := Subtype.ext rfl
    rw [hsub, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
      x.2.2, mul_one, mul_inv_cancel]
  have hι_smul_M : ∀ (t : T) (x : M), (ι t).1 • (x.1 • v₀) =
      (⟨(ι t).1 * x.1 * (ι t).1⁻¹, hconjM t x⟩ : M).1 • v₀ := fun t x ↦ by
    have hinv : (ι t).1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact (hιN_stab t).symm
    change (ι t).1 • (x.1 • v₀) = ((ι t).1 * x.1 * (ι t).1⁻¹) • v₀
    rw [mul_smul, mul_smul, hinv]
  -- Step 2 & 3: ρ : T →* X := φ.range is injective, normal, and transitive on Γ(v₀).
  let X : Subgroup (Equiv.Perm (Γ.neighborSet v₀)) := φ.range
  let ρ : T →* X := (φ.rangeRestrict).comp ι
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]; intro t ht
    have hfixNbr : ∀ x : M, Γ.Adj v₀ (x.1 • v₀) →
        (ι t).1 * x.1 * (ι t).1⁻¹ = x.1 := fun x hx ↦ by
      have h1 : φ (ι t) ⟨x.1 • v₀, hx⟩ = ⟨x.1 • v₀, hx⟩ := by
        have hEq : φ (ι t) = 1 := congrArg Subtype.val ht
        rw [hEq]; rfl
      have h2 : (ι t).1 • (x.1 • v₀) = x.1 • v₀ := by
        have := congrArg Subtype.val h1; rwa [hφ] at this
      rw [hι_smul_M] at h2
      exact congrArg Subtype.val (hMreg.isSemiregular.smul_left_injective v₀ h2)
    have hcentM : ∀ x : M, (ι t).1 * x.1 * (ι t).1⁻¹ = x.1 := by
      have hcl := closure_cayley_neighborSet_eq_top hconn hMreg v₀
      intro x
      have hx : x ∈ Subgroup.closure {z : M | Γ.Adj v₀ (z.1 • v₀)} :=
        hcl ▸ Subgroup.mem_top x
      refine Subgroup.closure_induction (fun z hz ↦ hfixNbr z hz)
        (by rw [OneMemClass.coe_one]; group) ?_ ?_ hx
      · intro a b _ _ ha hb
        calc (ι t).1 * (a.1 * b.1) * (ι t).1⁻¹ =
            ((ι t).1 * a.1 * (ι t).1⁻¹) * ((ι t).1 * b.1 * (ι t).1⁻¹) := by group
          _ = a.1 * b.1 := by rw [ha, hb]
      · intro a _ ha
        calc (ι t).1 * a.1⁻¹ * (ι t).1⁻¹ = ((ι t).1 * a.1 * (ι t).1⁻¹)⁻¹ := by group
          _ = a.1⁻¹ := by rw [ha]
    have htZ : t ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun y ↦ by
      let xy : M :=
        ⟨coordHom e i1 y, coordSubgroup_le e i1 ⟨y, rfl⟩, eval_coordHom_ne e hi10.symm y⟩
      have hEq := hcentM xy
      have hNeq : ιN t * ⟨xy.1, hMleN xy.2⟩ = ⟨xy.1, hMleN xy.2⟩ * ιN t := by
        apply Subtype.ext; change (ι t).1 * xy.1 = xy.1 * (ι t).1
        calc (ι t).1 * xy.1 = ((ι t).1 * xy.1 * (ι t).1⁻¹) * (ι t).1 := by group
          _ = xy.1 * (ι t).1 := by rw [hEq]
      have hEv := congrFun (congrArg e hNeq) i1
      simp only [map_mul, Pi.mul_apply, hιN_eval] at hEv
      have hxy1 : e ⟨xy.1, hMleN xy.2⟩ i1 = y := eval_coordHom_self e i1 y
      rw [hxy1] at hEv; exact hEv.symm
    rwa [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at htZ
  have hKnorm : ρ.range.Normal := ⟨fun _ hk g ↦ by
    obtain ⟨t, rfl⟩ := hk
    obtain ⟨g₀, hg₀⟩ := g.2
    have hconjN : g₀.1 * (ιN t).1 * g₀.1⁻¹ ∈ N₀ :=
      hN₀norm.conj_mem (ιN t).1 (ιN t).2 g₀.1
    have hconjS : g₀.1 * (ιN t).1 * g₀.1⁻¹ ∈ MulAction.stabilizer G v₀ := by
      have hg0 : g₀.1 • v₀ = v₀ := g₀.2
      have hg0inv : g₀.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact hg0.symm
      change (g₀.1 * (ιN t).1 * g₀.1⁻¹) • v₀ = v₀
      rw [mul_smul, mul_smul, hg0inv, hιN_stab t, hg0]
    let t' : T := e ⟨g₀.1 * (ιN t).1 * g₀.1⁻¹, hconjN⟩ i0
    have ht'_eq : ιN t' = ⟨g₀.1 * (ιN t).1 * g₀.1⁻¹, hconjN⟩ :=
      e.injective (funext fun j ↦ by rw [hιN_eval, (hDiag _).mp hconjS j])
    refine ⟨t', Subtype.ext ?_⟩
    change φ (ι t') = g.1 * φ (ι t) * g.1⁻¹
    have hsub : ι t' = g₀ * ι t * g₀⁻¹ :=
      Subtype.ext (congrArg (Subtype.val : N₀ → G) ht'_eq)
    rw [hsub, map_mul, map_mul, map_inv, hg₀]⟩
  have hPrim : MulAction.IsPreprimitive X (Γ.neighborSet v₀) :=
    MulAction.isPreprimitive_of_is_two_pretransitive h2loc
  have hKne : ρ.range ≠ ⊥ := fun hbot ↦ by
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    exact ht (hρ_inj ((Subgroup.mem_bot.mp (hbot ▸ (⟨t, rfl⟩ : ρ t ∈ ρ.range))).trans
      (map_one ρ).symm))
  have hKtrans : MulAction.IsPretransitive ρ.range (Γ.neighborSet v₀) :=
    ((MulAction.isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot X
      (Γ.neighborSet v₀)).mp hPrim.isQuasiPreprimitive).2 ρ.range hKnorm hKne
  -- Step 4: Pick w = x₀ • v₀ ∈ Γ(v₀), define H = T_w, show H ≠ ⊥.
  obtain ⟨w⟩ := (inferInstance : Nontrivial (Γ.neighborSet v₀)).to_nonempty
  obtain ⟨x₀, hx₀⟩ := hMreg.isPretransitive.exists_smul_eq v₀ w.1
  let s : Fin ℓ → T := fun j ↦ e ⟨x₀.1, hMleN x₀.2⟩ j
  have hx₀_ne : x₀ ≠ 1 := fun h1 ↦
    w.2.ne (by rw [← hx₀, h1]; exact (one_smul M v₀).symm)
  have hex_i0 : ∃ j₀ : Fin ℓ, s j₀ ≠ 1 := by
    by_contra hAll; push Not at hAll
    have he1 : e ⟨x₀.1, hMleN x₀.2⟩ = 1 := funext hAll
    exact hx₀_ne (Subtype.ext (congrArg (Subtype.val : N₀ → G)
      (e.injective (he1.trans (map_one e).symm))))
  obtain ⟨j₀, hj₀⟩ := hex_i0
  let H : Subgroup T := (MulAction.stabilizer X w).comap ρ
  have hmemH_iff : ∀ t : T, t ∈ H ↔ ∀ j : Fin ℓ, t * s j = s j * t := fun t ↦ by
    change ρ t • w = w ↔ _
    have h1 : ρ t • w = w ↔ (ι t).1 • (x₀.1 • v₀) = x₀.1 • v₀ := by
      constructor
      · intro h; have := congrArg Subtype.val h; rwa [show (ρ t • w : Γ.neighborSet v₀).1 =
          (ι t).1 • w.1 from hφ (ι t) w, ← hx₀] at this
      · intro h; apply Subtype.ext; rw [show (ρ t • w : Γ.neighborSet v₀).1 =
          (ι t).1 • w.1 from hφ (ι t) w, ← hx₀]; exact h
    rw [h1, hι_smul_M]
    constructor
    · intro h j
      have hconj : (ι t).1 * x₀.1 * (ι t).1⁻¹ = x₀.1 :=
        congrArg Subtype.val (hMreg.isSemiregular.smul_left_injective v₀ h)
      have hNeq : ιN t * ⟨x₀.1, hMleN x₀.2⟩ = ⟨x₀.1, hMleN x₀.2⟩ * ιN t := by
        apply Subtype.ext; change (ι t).1 * x₀.1 = x₀.1 * (ι t).1
        calc (ι t).1 * x₀.1 = ((ι t).1 * x₀.1 * (ι t).1⁻¹) * (ι t).1 := by group
          _ = x₀.1 * (ι t).1 := by rw [hconj]
      have hEv := congrFun (congrArg e hNeq) j
      simpa only [map_mul, Pi.mul_apply, hιN_eval] using hEv
    · intro hcomm
      have hNeq : ιN t * ⟨x₀.1, hMleN x₀.2⟩ * (ιN t)⁻¹ = ⟨x₀.1, hMleN x₀.2⟩ :=
        e.injective (funext fun j ↦ by
          simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hιN_eval]
          calc t * s j * t⁻¹ = (s j * t) * t⁻¹ := by rw [hcomm j]
            _ = s j := by group)
      have hGeq : (ι t).1 * x₀.1 * (ι t).1⁻¹ = x₀.1 := congrArg Subtype.val hNeq
      change ((ι t).1 * x₀.1 * (ι t).1⁻¹) • v₀ = x₀.1 • v₀
      rw [hGeq]
  have hHne : H ≠ ⊥ := fun hbot ↦
    not_regular_simple_normal_of_two_pretransitive h2loc hρ_inj hKnorm w fun t ht ↦
      Subgroup.mem_bot.mp (hbot ▸ (ht : t ∈ H))
  -- Step 5: N_T(H) = H, hence every s j ∈ Z(H).
  let Kw : Subgroup X := H.map ρ
  have hKw_eq : Kw = ρ.range ⊓ MulAction.stabilizer X w := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, rfl⟩, ht⟩
    · rintro ⟨⟨t, rfl⟩, htw⟩; exact ⟨t, htw, rfl⟩
  have hXw_le_norm : MulAction.stabilizer X w ≤ Subgroup.normalizer (Kw : Set X) := fun g hg ↦ by
    rw [Subgroup.mem_normalizer_iff]; intro x
    change x ∈ Kw ↔ g * x * g⁻¹ ∈ Kw
    rw [hKw_eq, Subgroup.mem_inf, Subgroup.mem_inf]
    constructor
    · rintro ⟨hxK, hxw⟩
      refine ⟨hKnorm.conj_mem x hxK g, ?_⟩
      have hginv : g⁻¹ • w = w := by rw [inv_smul_eq_iff]; exact hg.symm
      change (g * x * g⁻¹) • w = w
      rw [mul_smul, mul_smul, hginv, hxw, hg]
    · rintro ⟨h1, h2⟩
      have hxK : x ∈ ρ.range := by
        have := hKnorm.conj_mem _ h1 g⁻¹
        simpa [mul_assoc] using this
      refine ⟨hxK, ?_⟩
      have hginv : g⁻¹ • w = w := by rw [inv_smul_eq_iff]; exact hg.symm
      change x • w = w
      calc x • w = g⁻¹ • ((g * x * g⁻¹) • (g • w)) := by
            rw [mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
        _ = g⁻¹ • ((g * x * g⁻¹) • w) := by rw [hg]
        _ = g⁻¹ • w := by rw [h2]
        _ = w := hginv
  have hXwMax : IsCoatom (MulAction.stabilizer X w) :=
    (MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer X w).mp hPrim |>.2
  have hNorm_ne_top : Subgroup.normalizer (Kw : Set X) ≠ ⊤ := fun htop ↦ by
    have hKwNorm : Kw.Normal := ⟨fun x hx g ↦
      (Subgroup.mem_normalizer_iff.mp (htop ▸ Subgroup.mem_top g) x).mp hx⟩
    have _ : H.Normal := ⟨fun h hh t ↦ by
      have hmem : ρ (t * h * t⁻¹) ∈ Kw := by
        rw [map_mul, map_mul, map_inv]; exact hKwNorm.conj_mem (ρ h) ⟨h, hh, rfl⟩ (ρ t)
      obtain ⟨h', hh', heq⟩ := hmem
      exact (hρ_inj heq) ▸ hh'⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htopH
    · exact hHne hbot
    · obtain ⟨w', hw'⟩ := exists_ne w
      obtain ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩ := hKtrans.exists_smul_eq w w'
      have htH : t ∈ H := htopH ▸ Subgroup.mem_top t
      exact hw' (ht.symm.trans htH)
  have hNormEq : Subgroup.normalizer (Kw : Set X) = MulAction.stabilizer X w := by
    rcases eq_or_lt_of_le hXw_le_norm with hEq | hLt
    · exact hEq.symm
    · exact False.elim (hNorm_ne_top (hXwMax.2 _ hLt))
  have hNTH : ∀ t : T, (∀ h ∈ H, t⁻¹ * h * t ∈ H) → t ∈ H := fun t ht ↦ by
    have ht_norm : ρ t ∈ Subgroup.normalizer (Kw : Set X) := by
      have hsub : Kw.map (MulAut.conj (ρ t)⁻¹).toMonoidHom ≤ Kw := by
        rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        refine ⟨t⁻¹ * h * t, ht h hh, ?_⟩
        simp
      have hcard_eq : Nat.card (Kw.map (MulAut.conj (ρ t)⁻¹).toMonoidHom) = Nat.card Kw :=
        Nat.card_congr ((MulEquiv.subgroupMap (MulAut.conj (ρ t)⁻¹) Kw).symm.toEquiv)
      have heq : Kw.map (MulAut.conj (ρ t)⁻¹).toMonoidHom = Kw :=
        Subgroup.eq_of_le_of_card_ge hsub hcard_eq.ge
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rw [← heq] at hx
        obtain ⟨y, hy, hyEq⟩ := hx
        have hxy : ρ t * x * (ρ t)⁻¹ = y := by
          have h1 : (ρ t)⁻¹ * y * ((ρ t)⁻¹)⁻¹ = x := hyEq
          calc ρ t * x * (ρ t)⁻¹
              = ρ t * ((ρ t)⁻¹ * y * ((ρ t)⁻¹)⁻¹) * (ρ t)⁻¹ := by rw [h1]
            _ = y := by group
        exact hxy ▸ hy
      · intro hconj
        have hmem : (ρ t)⁻¹ * (ρ t * x * (ρ t)⁻¹) * ((ρ t)⁻¹)⁻¹ ∈
            Kw.map (MulAut.conj (ρ t)⁻¹).toMonoidHom := ⟨ρ t * x * (ρ t)⁻¹, hconj, rfl⟩
        rw [heq] at hmem
        have : (ρ t)⁻¹ * (ρ t * x * (ρ t)⁻¹) * ((ρ t)⁻¹)⁻¹ = x := by group
        rwa [this] at hmem
    rw [hNormEq] at ht_norm
    exact ht_norm
  have hs_in_H : ∀ j : Fin ℓ, s j ∈ H := fun j ↦ hNTH (s j) fun h hh ↦ by
    have hcomm := (hmemH_iff h).mp hh j
    have heq : (s j)⁻¹ * h * s j = h := by
      calc (s j)⁻¹ * h * s j = (s j)⁻¹ * (s j * h) := by rw [← hcomm]; group
        _ = h := by group
    rwa [heq]
  -- Step 6: Undirectedness implies s j * s j = 1 for all j; let e₀ = s j₀.
  have hadj_inv : Γ.Adj v₀ (x₀.1⁻¹ • v₀) := by
    have h1 : Γ.Adj v₀ (x₀.1 • v₀) := hx₀ ▸ w.2
    have h2 := (x₀⁻¹).1.1.map_rel_iff.mpr h1
    have h3 : (x₀⁻¹).1.1 v₀ = x₀.1⁻¹ • v₀ := rfl
    have h4 : (x₀⁻¹).1.1 (x₀.1 • v₀) = v₀ := by
      rw [← autSub_smul_eq', Subgroup.coe_inv, inv_smul_smul]
    rw [h3, h4] at h2
    exact h2.symm
  let wStar : Γ.neighborSet v₀ := ⟨x₀.1⁻¹ • v₀, hadj_inv⟩
  obtain ⟨⟨_, ⟨tInv, rfl⟩⟩, htInv⟩ := hKtrans.exists_smul_eq w wStar
  have htInv_conj : ∀ j : Fin ℓ, tInv * s j * tInv⁻¹ = (s j)⁻¹ := by
    have h1 : (ι tInv).1 • (x₀.1 • v₀) = x₀.1⁻¹ • v₀ := by
      have htInv' : ρ tInv • w = wStar := htInv
      have := congrArg Subtype.val htInv'
      rwa [show (ρ tInv • w : Γ.neighborSet v₀).1 = (ι tInv).1 • w.1 from hφ (ι tInv) w,
        ← hx₀] at this
    rw [hι_smul_M] at h1
    have hM_eq : (⟨(ι tInv).1 * x₀.1 * (ι tInv).1⁻¹, hconjM tInv x₀⟩ : M) =
        x₀⁻¹ := hMreg.isSemiregular.smul_left_injective v₀ h1
    have hN_eq : ιN tInv * ⟨x₀.1, hMleN x₀.2⟩ * (ιN tInv)⁻¹ =
        ⟨x₀.1, hMleN x₀.2⟩⁻¹ := Subtype.ext (congrArg (Subtype.val : M → G) hM_eq)
    intro j
    have hEv := congrFun (congrArg e hN_eq) j
    simpa only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hιN_eval] using hEv
  have htInv_H : tInv ∈ H := hNTH tInv fun h hh ↦ (hmemH_iff _).mpr fun j ↦ by
    have hcomm_inv : h * (s j)⁻¹ = (s j)⁻¹ * h := by
      have hc := (hmemH_iff h).mp hh j
      calc h * (s j)⁻¹ = (s j)⁻¹ * (s j * h) * (s j)⁻¹ := by group
        _ = (s j)⁻¹ * (h * s j) * (s j)⁻¹ := by rw [← hc]
        _ = (s j)⁻¹ * h := by group
    have hc' : h * (tInv * s j * tInv⁻¹) = (tInv * s j * tInv⁻¹) * h := by
      rw [htInv_conj j]; exact hcomm_inv
    calc (tInv⁻¹ * h * tInv) * s j
        = tInv⁻¹ * (h * (tInv * s j * tInv⁻¹)) * tInv := by group
      _ = tInv⁻¹ * ((tInv * s j * tInv⁻¹) * h) * tInv := by rw [hc']
      _ = s j * (tInv⁻¹ * h * tInv) := by group
  have hs_sq : ∀ j : Fin ℓ, s j * s j = 1 := fun j ↦ by
    have hcomm := (hmemH_iff tInv).mp htInv_H j
    have h1 := htInv_conj j
    have h2 : s j = (s j)⁻¹ := by
      calc s j = (s j * tInv) * tInv⁻¹ := by group
        _ = (tInv * s j) * tInv⁻¹ := by rw [← hcomm]
        _ = (s j)⁻¹ := h1
    calc s j * s j = s j * (s j)⁻¹ := by nth_rw 2 [h2]
      _ = 1 := mul_inv_cancel (s j)
  let e₀ : T := s j₀
  have he₀_H : e₀ ∈ H := hs_in_H j₀
  have he₀_ne : e₀ ≠ 1 := hj₀
  have he₀_sq : e₀ * e₀ = 1 := hs_sq j₀
  -- Step 7: Elementary abelian 2-subgroup E = {z ∈ Z(H) | z^2 = 1} has Fix_Δ(ρ(E)) = {w}.
  let E : Subgroup T :=
    { carrier := {z : T | z ∈ H ∧ (∀ h ∈ H, z * h = h * z) ∧ z * z = 1}
      one_mem' := ⟨H.one_mem, fun _ _ ↦ by simp, mul_one 1⟩
      mul_mem' := fun {a b} ⟨haH, haZ, ha2⟩ ⟨hbH, hbZ, hb2⟩ ↦
        ⟨H.mul_mem haH hbH, fun h hh ↦ by
          calc (a * b) * h = a * (b * h) := mul_assoc a b h
            _ = a * (h * b) := by rw [hbZ h hh]
            _ = (a * h) * b := (mul_assoc a h b).symm
            _ = (h * a) * b := by rw [haZ h hh]
            _ = h * (a * b) := mul_assoc h a b,
          by
            calc (a * b) * (a * b) = a * (b * a) * b := by group
              _ = a * (a * b) * b := by rw [haZ b hbH]
              _ = (a * a) * (b * b) := by group
              _ = 1 := by rw [ha2, hb2, mul_one]⟩
      inv_mem' := fun {a} ⟨haH, haZ, ha2⟩ ↦ by
        have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
        rw [ha_inv]; exact ⟨haH, haZ, ha2⟩ }
  have he₀_E : e₀ ∈ E := ⟨he₀_H, fun h hh ↦ ((hmemH_iff h).mp hh j₀).symm, he₀_sq⟩
  have hEleH : E ≤ H := fun _ hz ↦ hz.1
  let EK : Subgroup X := E.map ρ
  have hEK_norm_Xw : ∀ (g : X), g ∈ MulAction.stabilizer X w →
      ∀ x ∈ EK, g * x * g⁻¹ ∈ EK := by
    rintro g hg _ ⟨z, hz, rfl⟩
    have hgxKw : g * ρ z * g⁻¹ ∈ Kw :=
      (Subgroup.mem_normalizer_iff.mp (hXw_le_norm hg) (ρ z)).mp ⟨z, hz.1, rfl⟩
    obtain ⟨z', hz'H, hz'eq⟩ := hgxKw
    refine ⟨z', ⟨hz'H, fun h hh ↦ ?_, ?_⟩, hz'eq⟩
    · have hconj_h : g⁻¹ * ρ h * g ∈ Kw := by
        have hginv : g⁻¹ ∈ MulAction.stabilizer X w := (MulAction.stabilizer X w).inv_mem hg
        have := (Subgroup.mem_normalizer_iff.mp (hXw_le_norm hginv) (ρ h)).mp ⟨h, hh, rfl⟩
        simpa using this
      obtain ⟨h₀, hh₀H, hh₀eq⟩ := hconj_h
      apply hρ_inj
      rw [map_mul, map_mul, hz'eq]
      have hcomm0 : ρ z * ρ h₀ = ρ h₀ * ρ z := by
        rw [← map_mul, ← map_mul, hz.2.1 h₀ hh₀H]
      have hrho_h : ρ h = g * ρ h₀ * g⁻¹ := by rw [hh₀eq]; group
      rw [hrho_h]
      calc (g * ρ z * g⁻¹) * (g * ρ h₀ * g⁻¹) = g * (ρ z * ρ h₀) * g⁻¹ := by group
        _ = g * (ρ h₀ * ρ z) * g⁻¹ := by rw [hcomm0]
        _ = (g * ρ h₀ * g⁻¹) * (g * ρ z * g⁻¹) := by group
    · apply hρ_inj
      rw [map_mul, map_one, hz'eq]
      calc (g * ρ z * g⁻¹) * (g * ρ z * g⁻¹) = g * (ρ z * ρ z) * g⁻¹ := by group
        _ = g * ρ (z * z) * g⁻¹ := by rw [map_mul]
        _ = g * 1 * g⁻¹ := by rw [hz.2.2, map_one]
        _ = 1 := by group
  have hFixE : ∀ u : Γ.neighborSet v₀,
      (∀ z ∈ E, ρ z • u = u) → u = w := fun u hu ↦ by
    by_contra hne
    have hfixAll : ∀ u' : Γ.neighborSet v₀, ρ e₀ • u' = u' := fun u' ↦ by
      by_cases hu' : u' = w
      · exact hu' ▸ he₀_H
      · obtain ⟨g, hgw, hgu⟩ :=
          (MulAction.is_two_pretransitive_iff.mp h2loc) (Ne.symm hne) (Ne.symm hu')
        have hginv : g⁻¹ ∈ MulAction.stabilizer X w := (MulAction.stabilizer X w).inv_mem hgw
        obtain ⟨z, hzE, hzEq⟩ := hEK_norm_Xw g⁻¹ hginv (ρ e₀) ⟨e₀, he₀_E, rfl⟩
        have h1 : (g⁻¹ * ρ e₀ * g) • u = u := by
          have : g⁻¹ * ρ e₀ * g = ρ z := by simpa using hzEq.symm
          rw [this]; exact hu z hzE
        calc ρ e₀ • u' = ρ e₀ • (g • u) := by rw [hgu]
          _ = g • ((g⁻¹ * ρ e₀ * g) • u) := by rw [mul_smul, mul_smul, smul_inv_smul]
          _ = g • u := by rw [h1]
          _ = u' := hgu
    have hρe1 : ρ e₀ = 1 :=
      eq_of_smul_eq_smul fun u' ↦ (hfixAll u').trans (one_smul X u').symm
    exact he₀_ne (hρ_inj (hρe1.trans (map_one ρ).symm))
  -- Step 8: |Δ| = [T : H] is odd (since E is a 2-group fixing only w on Δ).
  have hE2 : IsPGroup 2 E := fun z ↦
    ⟨1, Subtype.ext (by change z.1 ^ (2 ^ 1) = 1; rw [pow_one, sq]; exact z.2.2.2)⟩
  have hOddDelta : Odd (Nat.card (Γ.neighborSet v₀)) := by
    let _ : MulAction E (Γ.neighborSet v₀) :=
      MulAction.compHom (Γ.neighborSet v₀) (ρ.comp E.subtype)
    have hfixEq : MulAction.fixedPoints E (Γ.neighborSet v₀) = {w} := by
      ext u; simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
      exact ⟨fun hu ↦ hFixE u fun z hz ↦ hu ⟨z, hz⟩, fun hEq z ↦ hEq ▸ (hEleH z.2)⟩
    have hmod : Nat.card (Γ.neighborSet v₀) ≡
        Nat.card (MulAction.fixedPoints E (Γ.neighborSet v₀)) [MOD 2] :=
      IsPGroup.card_modEq_card_fixedPoints hE2 (Γ.neighborSet v₀)
    rw [hfixEq] at hmod
    have hcard1 : Nat.card ({w} : Set (Γ.neighborSet v₀)) = 1 := Nat.card_unique
    rw [hcard1] at hmod
    exact Nat.odd_iff.mpr hmod
  have hIdxOdd : Odd H.index := by
    have hOrb : Nat.card (Γ.neighborSet v₀) = H.index := by
      let _ : MulAction T (Γ.neighborSet v₀) := MulAction.compHom (Γ.neighborSet v₀) ρ
      have hTtrans : MulAction.IsPretransitive T (Γ.neighborSet v₀) := ⟨fun a b ↦ by
        obtain ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩ := hKtrans.exists_smul_eq a b; exact ⟨t, ht⟩⟩
      have hStabEq : MulAction.stabilizer T w = H := rfl
      have hEquiv : (T ⧸ H) ≃ Γ.neighborSet v₀ :=
        hStabEq ▸ (MulAction.orbitEquivQuotientStabilizer T w).symm.trans
          { toFun := fun x ↦ x.1
            invFun := fun x ↦ ⟨x, (MulAction.orbit_eq_univ T w).symm ▸ Set.mem_univ x⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [← Nat.card_congr hEquiv]; rfl
    rwa [← hOrb]
  -- Step 9: Pick P_H ∈ Syl_2(H), lift to P ∈ Syl_2(T), show e₀^T ∩ P = {e₀}.
  obtain ⟨PH⟩ := (inferInstance : Nonempty (Sylow 2 H))
  let Psub : Subgroup T := (PH : Subgroup H).map H.subtype
  have hP2 : IsPGroup 2 Psub := PH.isPGroup.map H.subtype
  have hP_card : Nat.card Psub = Nat.card (PH : Subgroup H) :=
    Nat.card_congr (Equiv.ofBijective (fun x : (PH : Subgroup H) ↦
      (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : Psub))
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
        fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩).symm
  have hP_idx_odd : ¬ 2 ∣ Psub.index := by
    have hPH_odd : ¬ 2 ∣ (PH : Subgroup H).index := PH.not_dvd_index
    have hmul : Psub.index = H.index * (PH : Subgroup H).index := by
      have h1 := Subgroup.card_mul_index Psub
      have h2 := Subgroup.card_mul_index H
      have h3 := Subgroup.card_mul_index (PH : Subgroup H)
      have hpos : 0 < Nat.card Psub := Nat.card_pos
      have h4 : Nat.card Psub * Psub.index =
          Nat.card Psub * (H.index * (PH : Subgroup H).index) := by
        calc Nat.card Psub * Psub.index = Nat.card T := h1
          _ = Nat.card H * H.index := h2.symm
          _ = (Nat.card (PH : Subgroup H) * (PH : Subgroup H).index) * H.index := by rw [← h3]
          _ = Nat.card Psub * (H.index * (PH : Subgroup H).index) := by rw [hP_card]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos h4
    rw [hmul, Nat.Prime.dvd_mul Nat.prime_two]; push Not
    exact ⟨Nat.odd_iff.mp hIdxOdd |> fun h hd ↦ by omega, hPH_odd⟩
  obtain ⟨P, hP_le⟩ := hP2.exists_le_sylow
  have hP_eq : (P : Subgroup T) = Psub := (Subgroup.eq_of_le_of_card_ge hP_le <| by
    have h1 := Subgroup.card_mul_index Psub
    have h2 := Subgroup.card_mul_index (P : Subgroup T)
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    obtain ⟨m, hm⟩ := hP2.exists_card_eq
    have hdiv : 2 ^ k ∣ 2 ^ m * Psub.index := by
      rw [← hm, h1, ← h2, hk]; exact dvd_mul_right _ _
    have hcop : Nat.Coprime (2 ^ k) Psub.index :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hP_idx_odd).pow_left k
    have hkm' : 2 ^ k ∣ 2 ^ m := hcop.dvd_of_dvd_mul_right hdiv
    have hle : k ≤ m := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hkm'
    rw [hk, hm]; exact Nat.pow_le_pow_right (by decide) hle).symm
  have hP_le_H : (P : Subgroup T) ≤ H := by
    rw [hP_eq]; rintro _ ⟨x, _, rfl⟩; exact x.2
  have hE_le_P : E ≤ (P : Subgroup T) := by
    let EH : Subgroup H := E.subgroupOf H
    have _ : EH.Normal := ⟨fun z hz h ↦ by
      change (h * z * h⁻¹).1 ∈ E
      have hcomm : z.1 * h.1 = h.1 * z.1 := hz.2.1 h.1 h.2
      have hEq : h.1 * z.1 * h.1⁻¹ = z.1 := by
        calc h.1 * z.1 * h.1⁻¹ = (z.1 * h.1) * h.1⁻¹ := by rw [← hcomm]
          _ = z.1 := by group
      rw [show (h * z * h⁻¹).1 = z.1 from hEq]; exact hz⟩
    have hEH2 : IsPGroup 2 EH := fun z ↦ by
      obtain ⟨k, hk⟩ := hE2 ⟨z.1.1, z.2⟩
      exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg (Subtype.val : E → T) hk))⟩
    have hEH_le : EH ≤ PH := hEH2.le_sylow_of_normal PH
    intro z hz
    rw [hP_eq]
    exact ⟨⟨z, hEleH hz⟩, hEH_le hz, rfl⟩
  refine ⟨P, e₀, hE_le_P he₀_E, he₀_ne, he₀_sq, fun g hgP ↦ ?_⟩
  let e' : T := g * e₀ * g⁻¹
  let C : Subgroup T := Subgroup.centralizer {e'}
  have hE_le_C : E ≤ C := fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact (hz.2.1 e' (hP_le_H hgP)).symm
  have hP_le_Ce0 : (P : Subgroup T) ≤ Subgroup.centralizer {e₀} := fun p hp ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact he₀_E.2.1 p (hP_le_H hp)
  let gPg : Subgroup T := (P : Subgroup T).map (MulAut.conj g).toMonoidHom
  have hgPg_le_C : gPg ≤ C := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Subgroup.mem_centralizer_iff]; intro y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    have hpe0 : e₀ * p = p * e₀ := Subgroup.mem_centralizer_iff.mp (hP_le_Ce0 hp) e₀ rfl
    change (g * e₀ * g⁻¹) * (g * p * g⁻¹) = (g * p * g⁻¹) * (g * e₀ * g⁻¹)
    calc (g * e₀ * g⁻¹) * (g * p * g⁻¹) = g * (e₀ * p) * g⁻¹ := by group
      _ = g * (p * e₀) * g⁻¹ := by rw [hpe0]
      _ = (g * p * g⁻¹) * (g * e₀ * g⁻¹) := by group
  let Q₁ : Subgroup C := gPg.subgroupOf C
  let Q₂ : Subgroup C := E.subgroupOf C
  have hQ₁2 : IsPGroup 2 Q₁ := fun x ↦ by
    have h1 : IsPGroup 2 gPg := P.isPGroup.map (MulAut.conj g).toMonoidHom
    obtain ⟨k, hk⟩ := h1 ⟨x.1.1, x.2⟩
    exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg (Subtype.val : gPg → T) hk))⟩
  have hQ₂2 : IsPGroup 2 Q₂ := fun x ↦ by
    obtain ⟨k, hk⟩ := hE2 ⟨x.1.1, x.2⟩
    exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg (Subtype.val : E → T) hk))⟩
  obtain ⟨S₁, hQ₁_le_S₁⟩ := hQ₁2.exists_le_sylow
  obtain ⟨S₂, hQ₂_le_S₂⟩ := hQ₂2.exists_le_sylow
  have hQ₁_eq_S₁ : (S₁ : Subgroup C) = Q₁ := (Subgroup.eq_of_le_of_card_ge hQ₁_le_S₁ <| by
    have hcard_Q₁ : Nat.card Q₁ = Nat.card (P : Subgroup T) := by
      have hcard_gPg : Nat.card gPg = Nat.card (P : Subgroup T) :=
        Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj g) (P : Subgroup T)).symm.toEquiv
      rw [← hcard_gPg]
      exact Nat.card_congr (Equiv.ofBijective (fun x : Q₁ ↦ (⟨x.1.1, x.2⟩ : gPg))
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
          fun ⟨y, hy⟩ ↦ ⟨⟨⟨y, hgPg_le_C hy⟩, hy⟩, rfl⟩⟩)
    have hS₁_le : Nat.card (S₁ : Subgroup C) ≤ Nat.card (P : Subgroup T) := by
      have hS₁T2 : IsPGroup 2 ((S₁ : Subgroup C).map C.subtype) := S₁.isPGroup.map C.subtype
      obtain ⟨P', hleP'⟩ := hS₁T2.exists_le_sylow
      have hcard_map : Nat.card ((S₁ : Subgroup C).map C.subtype) =
          Nat.card (S₁ : Subgroup C) :=
        Nat.card_congr (Equiv.ofBijective (fun x : (S₁ : Subgroup C) ↦
          (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : (S₁ : Subgroup C).map C.subtype))
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
            fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩).symm
      rw [← hcard_map]
      have hle1 : Nat.card ((S₁ : Subgroup C).map C.subtype) ≤ Nat.card (P' : Subgroup T) :=
        Subgroup.card_le_of_le hleP'
      obtain ⟨t, ht⟩ := MulAction.exists_smul_eq T P P'
      have hPcard : Nat.card (P' : Subgroup T) = Nat.card (P : Subgroup T) := by
        rw [← ht]
        exact Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj t) (P : Subgroup T)).symm.toEquiv
      exact hPcard ▸ hle1
    omega).symm
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C S₂ S₁
  have hc_conj : ∀ z ∈ E, c.1 * z * c.1⁻¹ ∈ gPg := fun z hz ↦ by
    have hzS₂ : (⟨z, hE_le_C hz⟩ : C) ∈ S₂ := hQ₂_le_S₂ hz
    have hmem : c * ⟨z, hE_le_C hz⟩ * c⁻¹ ∈ (S₁ : Subgroup C) := by
      rw [← hc]
      exact ⟨⟨z, hE_le_C hz⟩, hzS₂, rfl⟩
    rw [hQ₁_eq_S₁] at hmem
    exact hmem
  have hcg_fix : ∀ z ∈ E,
      ρ z • (ρ (c.1⁻¹ * g) • w) = ρ (c.1⁻¹ * g) • w := fun z hz ↦ by
    obtain ⟨p, hp, hpeq⟩ := hc_conj z hz
    have hconj_in_H : (c.1⁻¹ * g)⁻¹ * z * (c.1⁻¹ * g) ∈ H := by
      have heq : (c.1⁻¹ * g)⁻¹ * z * (c.1⁻¹ * g) = p := by
        have h1 : g * p * g⁻¹ = c.1 * z * c.1⁻¹ := hpeq
        calc (c.1⁻¹ * g)⁻¹ * z * (c.1⁻¹ * g)
            = g⁻¹ * (c.1 * z * c.1⁻¹) * g := by group
          _ = g⁻¹ * (g * p * g⁻¹) * g := by rw [← h1]
          _ = p := by group
      rw [heq]; exact hP_le_H hp
    have hact : ρ ((c.1⁻¹ * g)⁻¹ * z * (c.1⁻¹ * g)) • w = w := hconj_in_H
    calc ρ z • (ρ (c.1⁻¹ * g) • w)
        = ρ (c.1⁻¹ * g) • (ρ ((c.1⁻¹ * g)⁻¹ * z * (c.1⁻¹ * g)) • w) := by
          simp only [map_mul, map_inv, mul_smul, smul_inv_smul]
      _ = ρ (c.1⁻¹ * g) • w := by rw [hact]
  have hcg_H : c.1⁻¹ * g ∈ H := hFixE (ρ (c.1⁻¹ * g) • w) hcg_fix
  have hcg_comm : e₀ * (c.1⁻¹ * g) = (c.1⁻¹ * g) * e₀ := he₀_E.2.1 (c.1⁻¹ * g) hcg_H
  have hc_comm : e' * c.1 = c.1 * e' := Subgroup.mem_centralizer_iff.mp c.2 e' rfl
  calc e' = c.1⁻¹ * (c.1 * e') := by group
    _ = c.1⁻¹ * (e' * c.1) := by rw [← hc_comm]
    _ = (c.1⁻¹ * g) * e₀ * (c.1⁻¹ * g)⁻¹ := by dsimp only [e']; group
    _ = (e₀ * (c.1⁻¹ * g)) * (c.1⁻¹ * g)⁻¹ := by rw [← hcg_comm]
    _ = e₀ := by group

/-- **Holomorph simple ($\mathrm{HS}$) reduction**: two distinct minimal normal subgroups
$M \neq N$ with $M \simeq^* T$ ($T$ finite nonabelian simple) yield an isolated involution in $T$.
-/
theorem exists_isolatedInvolution_of_two_minNormal_simple (hconn : Γ.Connected)
    (hcard : 3 ≤ Nat.card V) [hQ : MulAction.IsQuasiPreprimitive G V] (v₀ : V)
    (φ : MulAction.stabilizer G v₀ →* Equiv.Perm (Γ.neighborSet v₀))
    (hφ : ∀ (g : MulAction.stabilizer G v₀) (w : Γ.neighborSet v₀),
      (φ g w : V) = g.1 • w.1)
    (h2loc : MulAction.IsMultiplyPretransitive φ.range (Γ.neighborSet v₀) 2)
    {M N : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N)
    {T : Type*} [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (eM : M ≃* T) : HasIsolatedInvolution T := by
  have _ : Finite G := Finite.of_injective (fun g : G ↦ (g.1 : V ≃ V))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ Equiv.congr_fun h v)
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hMreg : MulAction.IsRegular M V :=
    MulAction.isRegular_of_isMinimalNormal_of_ne (Ω := V) hM hN hne
  let ψ : M ≃* N := MulAction.minNormalMulEquiv hM hN hne v₀
  have hψ_smul : ∀ x : M, (ψ x : G) • v₀ = (x : G)⁻¹ • v₀ :=
    MulAction.minNormalMulEquiv_smul hM hN hne v₀
  let eSoc : Subgroup.socle G ≃* (Fin 2 → T) :=
    ((MulAction.prodMulEquivSocle V hM hN hne).symm.trans
      (MulEquiv.prodCongr eM (ψ.symm.trans eM))).trans
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
        map_mul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }
  have hSocTrans : MulAction.IsPretransitive (Subgroup.socle G) V :=
    ((MulAction.isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G V).mp hQ).2
      (Subgroup.socle G) inferInstance (MulAction.socle_ne_bot_of_isQuasiPreprimitive V)
  refine exists_isolatedInvolution_of_fullDiag_stabilizer hconn hcard v₀ φ hφ h2loc hSocTrans
    (le_refl 2) eSoc fun n ↦ ?_
  let p : M × N := (MulAction.prodMulEquivSocle V hM hN hne).symm n
  have hnp : n.1 = p.1.1 * p.2.1 := by
    have h := (MulAction.prodMulEquivSocle V hM hN hne).apply_symm_apply n
    exact (congrArg Subtype.val h).symm
  constructor
  · intro hstab i
    fin_cases i
    · rfl
    · change eM (ψ.symm p.2) = eM p.1
      congr 1
      have h1 : (p.1.1 * p.2.1) • v₀ = v₀ := hnp ▸ hstab
      have h2 : p.2.1 • v₀ = p.1.1⁻¹ • v₀ := by
        rw [mul_smul] at h1; exact (inv_smul_eq_iff.mpr h1.symm).symm
      have h3 : (ψ (ψ.symm p.2)).1 • v₀ = (ψ.symm p.2).1⁻¹ • v₀ :=
        hψ_smul (ψ.symm p.2)
      rw [ψ.apply_symm_apply, h2] at h3
      have h4 : (ψ.symm p.2)⁻¹ = p.1⁻¹ :=
        hMreg.isSemiregular.smul_left_injective v₀ h3.symm
      exact inv_inj.mp h4
  · intro hconst
    have h10 : eM (ψ.symm p.2) = eM p.1 := hconst 1
    have hp2 : p.2 = ψ p.1 :=
      ψ.symm.injective ((eM.injective h10).trans (ψ.symm_apply_apply p.1).symm)
    change n.1 • v₀ = v₀
    rw [hnp, hp2, mul_smul, hψ_smul, smul_inv_smul]

/-- **Simple diagonal ($\mathrm{SD}$, $\ell \ge 2$) reduction**: a single minimal normal subgroup
$N \simeq^* (\mathrm{Fin}\,\ell \to T)$ ($\ell \ge 2$) whose stabilizer $N_{v_0}$ is a full
diagonal subgroup ($|S| = 1$) yields an isolated involution in $T$. -/
theorem exists_isolatedInvolution_of_single_minNormal_fullDiag (hconn : Γ.Connected)
    (hcard : 3 ≤ Nat.card V) [hQ : MulAction.IsQuasiPreprimitive G V] (v₀ : V)
    (φ : MulAction.stabilizer G v₀ →* Equiv.Perm (Γ.neighborSet v₀))
    (hφ : ∀ (g : MulAction.stabilizer G v₀) (w : Γ.neighborSet v₀),
      (φ g w : V) = g.1 • w.1)
    (h2loc : MulAction.IsMultiplyPretransitive φ.range (Γ.neighborSet v₀) 2)
    {N : Subgroup G} (hNmin : PaperLib.Subgroup.IsMinimalNormal N)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {T : Type*} [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (e : N ≃* (Fin ℓ → T))
    (s₀ : Fin ℓ) (ψ : Fin ℓ → MulAut T)
    (hψ : ∀ (i : Fin ℓ) (n : N), n.1 ∈ MulAction.stabilizer G v₀ →
      e n i = ψ i (e n s₀))
    (hsurj_full : ∀ t : T, ∃ n : N, n.1 ∈ MulAction.stabilizer G v₀ ∧ e n s₀ = t) :
    HasIsolatedInvolution T := by
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : N.Normal := hNmin.normal
  have hNtrans : MulAction.IsPretransitive N V :=
    ((MulAction.isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G V).mp hQ).2
      N hNmin.normal hNmin.ne_bot
  let e' : N ≃* (Fin ℓ → T) := e.trans
    { toFun := fun f i ↦ (ψ i).symm (f i)
      invFun := fun f i ↦ ψ i (f i)
      left_inv := fun f ↦ funext fun i ↦ (ψ i).apply_symm_apply (f i)
      right_inv := fun f ↦ funext fun i ↦ (ψ i).symm_apply_apply (f i)
      map_mul' := fun _ _ ↦ funext fun i ↦ map_mul (ψ i).symm _ _ }
  refine exists_isolatedInvolution_of_fullDiag_stabilizer hconn hcard v₀ φ hφ h2loc hNtrans
    hℓ e' fun n ↦ ?_
  constructor
  · intro hn i
    change (ψ i).symm (e n i) = (ψ ⟨0, by omega⟩).symm (e n ⟨0, by omega⟩)
    rw [hψ i n hn, hψ ⟨0, by omega⟩ n hn, (ψ i).symm_apply_apply,
      (ψ ⟨0, by omega⟩).symm_apply_apply]
  · intro hconst
    let t : T := (ψ ⟨0, by omega⟩).symm (e n ⟨0, by omega⟩)
    obtain ⟨m, hm_stab, hm_s0⟩ := hsurj_full t
    have hEq : n = m := e'.injective (funext fun i ↦ by
      have hi := hconst i
      change (ψ i).symm (e n i) = (ψ i).symm (e m i)
      rw [hψ i m hm_stab, hm_s0, (ψ i).symm_apply_apply]; exact hi)
    exact hEq ▸ hm_stab

end IsolatedInvolutionReduction

end PaperLib.PraegerSocle
